//! Contains Rust functions working on types. All MeTTa
//! specific constants are exported as a part of [metta] module.
//!
//! To designate the atom `a` has a type `A` one need add to the space the
//! expression `(: a A)`. One can also assign a type to type, for example to
//! designate `A` is a type add `(: A Type)`. `->` is used to create a function
//! type, for example `(: foo (-> A B))`. Types can also be parameterized by
//! type or by value. For example list of numbers can be represented as
//! `(: ns (List Number))`.
//!
//! There are five special meta-types: `Atom`, `Symbol`, `Variable`, `Grounded`
//! and `Expression`. These types should not be assigned explicitly, but they
//! can be used in type expressions and will be checked. For example one can
//! define a function which accepts `Atom` as an argument: `(: bar (-> Atom A))`.
//! When such expression is interpreted the argument is accepted without
//! reduction (see [metta::interpreter] algorithm).
//!
//! When atom has no type assigned by user it has type `%Undefined%`. The value
//! of `%Undefined%` type can be matched with any type required.
//!
//! Types are dependent; `docs/metta.md` states the rules under "Typing":
//! - An argument position `(: $x T)` names the argument, so
//!   `(: Refl (-> (: $x $a) (Equal $x $x)))` gives `(Refl 42)` the type
//!   `(Equal 42 42)` (see [split_binder]).
//! - Types are equal up to deterministic evaluation with their variables held:
//!   `(Vec $t (+ 1 1))` matches `(Vec $t 2)` (see [match_types_conv]).
//! - A variable has one type wherever it occurs in an atom, tuples included
//!   (see [variable_type]), and a declared row types an expression only when
//!   the expression is an instance of the row's subject. A variable head is
//!   also read as an application of the function it may be bound to.
//! - An equation `(= pattern body)` is typed when the body has the pattern's
//!   type with the pattern's variables held fixed, and `let` is typed as the
//!   application of a function `(-> (: $x A) T)` to its value.
//! - While the interpreter checks the atoms it passes and returns, a free
//!   variable is an unknown atom without a type (see `ValueTyping`), as it is
//!   without dependent types.

use super::*;
use hyperon_atom::matcher::{Bindings, BindingsSet, apply_bindings_to_atom_move, atoms_are_equivalent};
use hyperon_space::DynSpace;

use std::fmt::{Display, Debug};
use std::collections::HashSet;
use itertools::Itertools;
use hyperon_atom::gnd::number::Number;
use std::cell::Cell;

/// Default bound on the depth of subtype derivations: 0, which means no bound. The search for
/// supertypes is bounded only when the user sets a bound, like the interpreter's stack depth.
pub const DEFAULT_TYPE_SEARCH_DEPTH: usize = 0;
thread_local! {
    static TYPE_SEARCH_DEPTH: Cell<usize> = const { Cell::new(DEFAULT_TYPE_SEARCH_DEPTH) };
}

pub(crate) struct TypeSearchScope(usize);
impl Drop for TypeSearchScope {
    fn drop(&mut self) { TYPE_SEARCH_DEPTH.with(|limit| limit.set(self.0)); }
}

pub(crate) fn type_search_depth() -> usize { TYPE_SEARCH_DEPTH.with(Cell::get) }

pub(crate) fn scoped_type_search_depth(depth: usize) -> TypeSearchScope {
    TypeSearchScope(TYPE_SEARCH_DEPTH.with(|limit| limit.replace(depth)))
}

fn type_search_limit_error(atom: Atom, depth: usize) -> Atom {
    Atom::expr([ERROR_SYMBOL, atom, Atom::expr([sym!("TypeSearchLimit"), Atom::gnd(Number::Integer(depth.min(i64::MAX as usize) as i64))])])
}

pub(crate) fn is_type_search_limit_error(error: &Atom) -> bool {
    match error {
        Atom::Expression(expr) => match expr.children() {
            [op, _, Atom::Expression(reason)] if *op == ERROR_SYMBOL =>
                reason.children().first() == Some(&sym!("TypeSearchLimit")),
            _ => false,
        },
        _ => false,
    }
}

fn typeof_query(atom: &Atom, typ: &Atom) -> Atom {
    Atom::expr(vec![HAS_TYPE_SYMBOL, atom.clone(), typ.clone()])
}

fn isa_query(sub_type: &Atom, super_type: &Atom) -> Atom {
    Atom::expr(vec![SUB_TYPE_SYMBOL, sub_type.clone(), super_type.clone()])
}

fn query_has_type(space: &DynSpace, sub_type: &Atom, super_type: &Atom) -> BindingsSet {
    space.borrow().query(&typeof_query(sub_type, super_type))
}

fn query_super_types(space: &DynSpace, sub_type: &Atom, context: Option<&TypingContext>) -> Vec<Atom> {
    // TODO: query should check that sub type is a type and not another typed symbol
    let var_x = VariableAtom::new("X").make_unique();
    let super_types = space.borrow().query(&isa_query(&sub_type, &Atom::Variable(var_x.clone())));
    let atom_x = Atom::Variable(var_x);
    super_types.into_iter()
        .filter(|bindings| context.map_or(true, |context| context.permits_tuple_heads(space, bindings)))
        .map(|bindings| apply_bindings_to_atom_move(atom_x.clone(), &bindings))
        .collect()
}

/// Lazily enumerates types followed by their supertypes.
///
/// The enumeration proceeds in rounds. A round adds each supertype of the types found by the
/// previous round, unless the supertype was known before the round started. Two equal
/// supertypes found by the same round are both kept. A round is computed only when all the
/// types found before are consumed, so a check can stop as soon as it finds a matching type,
/// while a complete enumeration returns the same types in the same order as an eager search.
///
/// A supertype which repeats one of its own ancestors up to renaming of variables is not
/// added. Such a supertype comes from a declaration which introduces a fresh variable on each
/// use, for example `(:< A $x)`: adding it would only produce the same ancestors again under
/// new variable names, without end.
struct TypeClosure<'a> {
    space: &'a DynSpace,
    types: Vec<Atom>,
    /// For each type the index of the type it was derived from
    parents: Vec<Option<usize>>,
    /// Contexts of seed types that were derived as open tuples.
    tuple_contexts: Vec<(usize, TypingContext)>,
    yielded: usize,
    /// Index of the first type found by the last round
    round_start: usize,
    /// Number of the rounds which added types
    depth: usize,
    /// Maximum number of such rounds, 0 means no limit
    limit: usize,
    finished: bool,
}

impl<'a> TypeClosure<'a> {
    fn new(space: &'a DynSpace, types: Vec<Atom>) -> Self {
        let parents = vec![None; types.len()];
        Self { space, types, parents, tuple_contexts: vec![], yielded: 0, round_start: 0, depth: 0,
            limit: type_search_depth(), finished: false }
    }

    fn tuple_context(&self, mut index: usize) -> Option<&TypingContext> {
        if self.tuple_contexts.is_empty() { return None; }
        while let Some(parent) = self.parents[index] {
            index = parent;
        }
        self.tuple_contexts.binary_search_by_key(&index, |(seed, _)| *seed).ok()
            .map(|index| &self.tuple_contexts[index].1)
    }

    fn repeats_ancestor(&self, index: usize, typ: &Atom) -> bool {
        let mut ancestor = Some(index);
        while let Some(index) = ancestor {
            if atoms_are_equivalent(&self.types[index], typ) {
                return true;
            }
            ancestor = self.parents[index];
        }
        false
    }
}

impl Iterator for TypeClosure<'_> {
    type Item = Result<Atom, usize>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.finished { return None; }
        if self.yielded == self.types.len() {
            let mut found = Vec::new();
            for index in self.round_start..self.types.len() {
                for super_type in query_super_types(self.space, &self.types[index], self.tuple_context(index)) {
                    if !self.types.contains(&super_type) && !self.repeats_ancestor(index, &super_type) {
                        found.push((super_type, index));
                    }
                }
            }
            if found.is_empty() {
                self.finished = true;
                return None;
            }
            if self.limit > 0 && self.depth == self.limit {
                self.finished = true;
                return Some(Err(self.limit));
            }
            self.round_start = self.types.len();
            for (super_type, parent) in found {
                self.types.push(super_type);
                self.parents.push(Some(parent));
            }
            self.depth += 1;
        }
        let typ = self.types[self.yielded].clone();
        self.yielded += 1;
        Some(Ok(typ))
    }
}

/// The type variable standing for the type of the term variable `var`. Every
/// occurrence of `var` in a typed atom has this one type, so an atom is typed
/// only if its variables' uses agree: `(= (f $x) $x)` with `(: f (-> A B))`
/// gives `$x` the type `A` on the left and needs `B` on the right.
pub fn variable_type(var: &VariableAtom) -> VariableAtom {
    let name = var.name();
    let (base, id) = match name.split_once('#') {
        Some((base, id)) => (base.to_string(), id.parse().unwrap_or(0)),
        None => (name, 0),
    };
    VariableAtom::new_id(format!("{}:type", base), id)
}

/// Splits an argument position of a function type into its binder and its
/// type. A dependent position `(: $x T)` names the argument: `$x` stands for
/// the argument itself in the positions after it and in the result type, so
/// `(-> (: $x T) (P $x))` is the dependent function type `Π (x : T). P x`.
pub fn split_binder(arg_type: &Atom) -> (Option<&VariableAtom>, &Atom) {
    if let Atom::Expression(expr) = arg_type {
        if let [colon, Atom::Variable(binder), typ] = expr.children() {
            if *colon == HAS_TYPE_SYMBOL {
                return (Some(binder), typ);
            }
        }
    }
    (None, arg_type)
}

fn contains_binder(atom: &Atom) -> bool {
    matches!(atom, Atom::Expression(expr)
        if split_binder(atom).0.is_some() || expr.children().iter().any(contains_binder))
}

/// Check and freshen the binders of a type. A domain sees the outer scope and
/// earlier binders of its telescope. A name belonging to a later binder is
/// not an implicit type parameter in that domain.
fn scope_type(typ: Atom) -> Result<Atom, (Atom, Atom)> {
    if !contains_binder(&typ) {
        return Ok(typ);
    }

    fn scope<'a>(atom: &'a Atom, bound: &mut Vec<(&'a VariableAtom, VariableAtom)>,
            pending: &mut Vec<&'a VariableAtom>) -> Result<Atom, Atom> {
        match atom {
            Atom::Variable(var) => {
                if let Some((_, fresh)) = bound.iter().rev().find(|(name, _)| *name == var) {
                    Ok(Atom::Variable(fresh.clone()))
                } else if pending.contains(&var) {
                    Err(Atom::expr([sym!("InvalidDependentScope"), atom.clone()]))
                } else {
                    Ok(atom.clone())
                }
            },
            Atom::Expression(expr) if is_func(atom) => {
                let [arrow, domains @ .., result] = expr.children() else { unreachable!() };
                let (bound_start, pending_start) = (bound.len(), pending.len());
                pending.extend(domains.iter().filter_map(|domain| split_binder(domain).0));
                let mut children = Vec::with_capacity(expr.children().len());
                children.push(arrow.clone());
                for formal in domains {
                    let (binder, domain) = split_binder(formal);
                    let domain = scope(domain, bound, pending)?;
                    children.push(match binder {
                        Some(binder) => {
                            let fresh = binder.clone().make_unique();
                            bound.push((binder, fresh.clone()));
                            Atom::expr([HAS_TYPE_SYMBOL, Atom::Variable(fresh), domain])
                        },
                        None => domain,
                    });
                }
                children.push(scope(result, bound, pending)?);
                bound.truncate(bound_start);
                pending.truncate(pending_start);
                Ok(Atom::expr(children))
            },
            Atom::Expression(expr) => expr.children().iter()
                .map(|part| scope(part, bound, pending)).collect::<Result<Vec<_>, _>>().map(Atom::expr),
            _ => Ok(atom.clone()),
        }
    }

    scope(&typ, &mut Vec::new(), &mut Vec::new())
        .map_err(|reason| (typ, reason))
}

pub(crate) fn declaration_scope_error(atom: &Atom) -> Option<Atom> {
    if let Atom::Expression(expr) = atom {
        if let [tag, _, typ] = expr.children() {
            if *tag == HAS_TYPE_SYMBOL {
                return scope_type(typ.clone()).err()
                    .map(|(typ, reason)| Atom::expr([ERROR_SYMBOL, typ, reason]));
            }
        }
    }
    None
}

fn check_arg_types(space: &DynSpace, args: &[Atom], actual: &[Vec<AtomType>], meta: &[Vec<Atom>], types: &mut Vec<AtomType>, expected: &[Atom], ret_typ: &Atom, atom: &Atom, fn_type_atom: &Atom, typed_vars: &[VariableAtom], context: TypingContext) -> () {
    if actual.len() != expected.len() {
        types.push(AtomType::error(fn_type_atom.clone(), Atom::expr([ERROR_SYMBOL, atom.clone(), INCORRECT_NUMBER_OF_ARGUMENTS_SYMBOL])));
    } else {
        check_arg_types_internal(space, args, actual, meta, expected, context, types, fn_type_atom, atom, ret_typ, actual.len(), typed_vars);
    }
}

fn check_arg_types_internal(space: &DynSpace, args: &[Atom], actual: &[Vec<AtomType>], meta: &[Vec<Atom>], expected: &[Atom], mut context: TypingContext, types: &mut Vec<AtomType>, fn_type_atom: &Atom, atom: &Atom, ret_typ: &Atom, start_len: usize, typed_vars: &[VariableAtom]) -> () {
    log::trace!("check_arg_types: actual: {}, expected: {}",
        actual.iter().format_with(", ", |v, f| f(&format_args!("{}", v.iter().format(", ")))),
        expected.iter().format(", "));

    match (args, actual, meta, expected) {
        ([arg, args_tail @ ..], [actual, actual_tail @ ..], [meta, meta_tail @ ..], [expected, expected_tail @ ..]) => {
            // A dependent position binds its variable to the argument itself.
            let (binder, expected) = split_binder(expected);
            if let Some(binder) = binder {
                let Ok(bindings) = context.bindings.add_var_binding(binder, arg) else { return };
                context.bindings = bindings;
            }
            let bindings = &context.bindings;
            // A meta-type asks for an atom's kind, which a variable has only
            // once it is bound: it leaves a variable argument unchecked, and
            // the variable keeps the type its other uses give it.
            let meta_parameter = meta.contains(expected)
                || (matches!(arg, Atom::Variable(_)) && is_meta_type(expected));
            let undefined_or_meta = actual.is_empty()
                || *expected == ATOM_TYPE_UNDEFINED
                || meta_parameter;
            // Error records carry the failing function's type, not a type of
            // the argument. Preserve errors when no valid type remains, while
            // leaving unchecked and matching meta-type parameters unchanged.
            if !undefined_or_meta && actual.iter().all(AtomType::is_error) {
                types.extend(actual.iter().cloned());
                return;
            }
            // An argument's typing brings the types it gave its variables, but
            // a meta-typed parameter takes its argument unevaluated, as data,
            // whose own typing constrains nothing.
            let matches: &mut dyn Iterator<Item=TypingContext> = if meta_parameter {
                &mut std::iter::once(context.clone())
            } else if undefined_or_meta {
                &mut unchecked_argument_contexts(space, actual, &context).into_iter()
            } else {
                &mut actual.into_iter()
                    .filter(|typ| typ.is_valid())
                    .flat_map(|typ| {
                        let context = &context;
                        match_types_conv(space, typ.as_atom(), expected, bindings).into_iter()
                            .flat_map(move |b| context.join(space, &typ.context, b))
                    })
            };
            let mut matches = matches.peekable();
            if matches.peek().is_none() {
                let idx = (start_len - actual_tail.len()) as i64;
                for typ in actual.iter().filter(|typ| typ.is_valid()) {
                    let expected = apply_bindings_to_atom_move(expected.clone(), bindings);
                    // A variable's type is reported as its uses so far determine it.
                    let actual = apply_bindings_to_atom_move(typ.as_atom().clone(), bindings);
                    let error = Atom::expr([ERROR_SYMBOL, atom.clone(), Atom::expr([BAD_ARG_TYPE_SYMBOL, Atom::gnd(Number::Integer(idx)), expected, actual])]);
                    types.push(AtomType::error(fn_type_atom.clone(), error));
                }
            } else {
                for context in matches {
                    check_arg_types_internal(space, args_tail, actual_tail, meta_tail, expected_tail, context, types, fn_type_atom, atom, ret_typ, start_len, typed_vars);
                }
            }
        },
        ([], [], [], []) => {
            if context.check_tuple_heads(space) {
                // A dependent result must keep the application's indices
                // in scope even when unification chose a fresh declaration
                // variable as their group's representative.
                if !context.bindings.is_empty() {
                    context.bindings.prefer_variable_representatives(
                        atom.iter().filter_type::<&VariableAtom>());
                }
                let typ = apply_bindings_to_atom_move(ret_typ.clone(), &context.bindings);
                types.push(AtomType::application(typ).with_context(context.project(typed_vars)));
            } else {
                types.push(conflicting_tuple_type(atom));
            }
        },
        _ => unreachable!(),
    };
    log::trace!("check_arg_types: actual: {}, expected: {}",
        actual.iter().format_with(", ", |v, f| f(&format_args!("{}", v.iter().format(", ")))),
        expected.iter().format(", "));
}

/// The types the bindings give the typed variables, each resolved, so that a
/// type shares its unknowns with the application's result type by name.
fn resolved_variable_types(bindings: &Bindings, typed_vars: &[VariableAtom]) -> Bindings {
    typed_vars.iter().fold(Bindings::new(), |result, var| {
        let typ = apply_bindings_to_atom_move(Atom::Variable(var.clone()), bindings);
        let typ = if typ == Atom::Variable(var.clone()) {
            // Keep a link to a declaration variable when one is present.
            // Otherwise this variable is already the root of the local
            // aliases. Giving it one of its own aliases would create a cycle.
            match bindings.vars().find(|other| !typed_vars.contains(*other)
                && apply_bindings_to_atom_move(Atom::Variable((*other).clone()), bindings) == typ) {
                Some(other) => Atom::Variable(other.clone()),
                None => return result,
            }
        } else { typ };
        result.clone().add_var_binding(var, typ).unwrap_or(result)
    })
}

/// The bindings an unchecked argument position passes on: the types its
/// typings gave its variables, once for each distinct way, and the current
/// bindings when a typing gave none or the argument has no valid typing.
fn unchecked_argument_contexts(space: &DynSpace, actual: &[AtomType], context: &TypingContext) -> Vec<TypingContext> {
    let mut result = Vec::new();
    for typ in actual.iter().filter(|typ| typ.is_valid() && !typ.context.is_empty()) {
        for joined in context.join(space, &typ.context, context.bindings.clone()) {
            if !result.contains(&joined) { result.push(joined); }
        }
    }
    let unconstrained = actual.iter().any(|typ| typ.is_valid() && typ.context.is_empty())
        || actual.iter().all(|typ| !typ.is_valid());
    if unconstrained && !result.contains(context) {
        result.push(context.clone());
    }
    result
}

/// Returns true if passed type is a type of function.
///
/// # Examples
///
/// ```
/// use hyperon_atom::expr;
/// use hyperon::metta::types::is_func;
///
/// assert!(is_func(&expr!("->" "A" "B")));
/// assert!(!is_func(&expr!("A")));
/// assert!(!is_func(&expr!(("->"))));
/// ```
#[inline]
pub fn is_func(typ: &Atom) -> bool {
    match typ {
        Atom::Expression(expr) => {
            (expr.children().first() == Some(&ARROW_SYMBOL)) && (expr.children().len() > 1)
        },
        _ => false,
    }
}

fn query_types_direct(space: &DynSpace, atom: &Atom) -> Vec<Atom> {
    let var_x = VariableAtom::new("X").make_unique();
    // A declared row `(: subject type)` types the atom only when the atom is
    // an instance of the subject, so the atom's own variables are held fixed:
    // otherwise `($u $v)` would take the type of any row such as
    // `(: (@kind function) DocKindFunction)`, by choosing its variables.
    let held = Held::all(atom);
    let types = query_has_type(space, &held.hold(atom), &Atom::Variable(var_x.clone()));
    let atom_x = Atom::Variable(var_x);
    types.into_iter().filter_map(|bindings| {
        let atom = held.release(apply_bindings_to_atom_move(atom_x.clone(), &bindings));
        if atom_x == atom || atom == ATOM_TYPE_UNDEFINED {
            None
        } else {
            Some(atom)
        }
    }).collect()
}

fn query_types(space: &DynSpace, atom: &Atom) -> Result<Vec<Atom>, usize> {
    TypeClosure::new(space, query_types_direct(space, atom)).collect()
}

/// Splits function type on array of argument types and return type.
fn get_arg_types<'a>(fn_typ: &'a AtomType) -> (&'a [Atom], &'a Atom) {
    match fn_typ.as_atom() {
        Atom::Expression(expr) => {
            let children = expr.children();
            match children {
                [op,  args @ .., res] if *op == ARROW_SYMBOL => (args, res),
                _ => panic!("Incorrect function type: {}", fn_typ)
            }
        },
        _ => panic!("Incorrect function type: {}", fn_typ)
    }
}

fn get_args(expr: &ExpressionAtom) -> &[Atom] {
    &expr.children()[1..]
}

#[derive(Clone, Debug, PartialEq)]
struct TypingContext {
    bindings: Bindings,
    // A tuple reading remains valid only while its head is data.
    tuple_heads: Vec<Atom>,
}

impl Default for TypingContext {
    fn default() -> Self {
        Self { bindings: Bindings::new(), tuple_heads: Vec::new() }
    }
}

impl TypingContext {
    fn is_empty(&self) -> bool {
        self.bindings.is_empty() && self.tuple_heads.is_empty()
    }

    fn join<'a>(&'a self, space: &'a DynSpace, other: &'a Self, bindings: Bindings)
        -> impl Iterator<Item = Self> + 'a {
        merge_type_contexts(space, bindings, &other.bindings).into_iter()
            .filter(|bindings| !bindings.has_loops())
            .filter_map(move |bindings| {
                let tuple_heads = self.tuple_heads.iter().chain(&other.tuple_heads).cloned().collect();
                let joined = Self { bindings, tuple_heads };
                joined.check_tuple_heads(space).then_some(joined)
            })
    }

    fn check_tuple_heads(&self, space: &DynSpace) -> bool {
        self.permits_tuple_heads(space, &self.bindings)
    }

    fn permits_tuple_heads(&self, space: &DynSpace, bindings: &Bindings) -> bool {
        self.tuple_heads.iter().all(|head| tuple_head_is_data(space, head, bindings))
    }

    fn project(mut self, typed_vars: &[VariableAtom]) -> Self {
        self.tuple_heads = self.tuple_heads.iter()
            .map(|head| instantiate_context_type(head, &self.bindings))
            .filter(has_type_variables).collect();
        self.bindings = resolved_variable_types(&self.bindings, typed_vars);
        self
    }
}

fn has_type_variables(atom: &Atom) -> bool {
    atom.iter().any(|part| matches!(part, Atom::Variable(_)))
}

fn tuple_head_is_data(space: &DynSpace, head: &Atom, bindings: &Bindings) -> bool {
    let resolved = instantiate_context_type(head, bindings);
    !is_func(&resolved)
        && (resolved == *head || !is_func(&type_normal_form(space, &resolved)))
}

fn conflicting_tuple_type(atom: &Atom) -> AtomType {
    AtomType::error(ATOM_TYPE_UNDEFINED, conflicting_variable_types_error(atom))
}

fn conflicting_variable_types_error(atom: &Atom) -> Atom {
    Atom::expr([ERROR_SYMBOL, atom.clone(), sym!("ConflictingVariableTypes")])
}

#[derive(Debug, Clone)]
pub struct AtomType {
    typ: Atom,
    is_function: bool,
    info: TypeInfo,
    context: TypingContext,
}

/// Two typings are equal when they give the same type the same way; how the
/// typed atom's variables were typed is not part of the type.
impl PartialEq for AtomType {
    fn eq(&self, other: &Self) -> bool {
        self.typ == other.typ && self.is_function == other.is_function && self.info == other.info
    }
}

#[derive(Debug, PartialEq, Clone)]
enum TypeInfo {
    Application,
    ApplicationError {
        error: Atom,
    },
    Value,
}

impl AtomType {

    #[inline]
    pub fn undefined() -> Self {
        Self {
            typ: ATOM_TYPE_UNDEFINED,
            is_function: false,
            info: TypeInfo::Value,
            context: TypingContext::default(),
        }
    }

    #[inline]
    pub fn value(typ: Atom) -> Self {
        let typ = match scope_type(typ) {
            Ok(typ) => typ,
            Err((typ, reason)) =>
                return Self::error(typ.clone(), Atom::expr([ERROR_SYMBOL, typ, reason])),
        };
        let is_function = is_func(&typ);
        Self {
            typ,
            is_function,
            info: TypeInfo::Value,
            context: TypingContext::default(),
        }
    }

    #[inline]
    pub fn application(typ: Atom) -> Self {
        let is_function = is_func(&typ);
        Self {
            typ,
            is_function,
            info: TypeInfo::Application,
            context: TypingContext::default(),
        }
    }

    #[inline]
    pub fn error(typ: Atom, error: Atom) -> Self {
        let is_function = is_func(&typ);
        Self {
            typ,
            is_function,
            info: TypeInfo::ApplicationError {
                error,
            },
            context: TypingContext::default(),
        }
    }

    fn with_context(mut self, context: TypingContext) -> Self {
        self.context = context;
        self
    }

    /// The types given to the typed atom's variables, as bindings of their
    /// type variables.
    pub fn variables(&self) -> &Bindings {
        &self.context.bindings
    }

    #[inline]
    pub fn is_error(&self) -> bool {
        matches!(self.info, TypeInfo::ApplicationError{..})
    }

    /// Whether this result reports an unfinished, depth-bounded type search.
    pub fn is_search_limit(&self) -> bool {
        self.get_error().map_or(false, is_type_search_limit_error)
    }

    fn search_limit(atom: &Atom, depth: usize) -> Self {
        Self::error(ATOM_TYPE_UNDEFINED, type_search_limit_error(atom.clone(), depth))
    }

    #[inline]
    pub fn is_valid(&self) -> bool {
        !self.is_error()
    }

    #[inline]
    pub fn is_function(&self) -> bool {
        self.is_function
    }
    #[inline]
    pub fn is_application(&self) -> bool {
        matches!(self.info, TypeInfo::Application)
    }

    #[inline]
    pub fn as_atom(&self) -> &Atom {
        &self.typ
    }

    #[inline]
    pub fn into_atom(self) -> Atom {
        self.typ
    }

    #[inline]
    pub fn get_error(&self) -> Option<&Atom> {
        match &self.info {
            TypeInfo::ApplicationError { error } => Some(error),
            _ => None,
        }
    }

    #[inline]
    pub fn into_error(self) -> Option<Atom> {
        match self.info {
            TypeInfo::ApplicationError { error } => Some(error),
            _ => None,
        }
    }

    #[inline]
    pub fn into_error_unchecked(self) -> Atom {
        match self.info {
            TypeInfo::ApplicationError { error } => error,
            _ => panic!("Unexpected state"),
        }
    }

    #[inline]
    pub fn into_atom_or_error(self) -> Result<Atom, Atom>  {
        match self.info {
            TypeInfo::ApplicationError { error } => Err(error),
            _ => Ok(self.typ),
        }
    }
}

impl Display for AtomType {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}(", self.typ)
            .and_then(|r| if self.is_application() { write!(f, "A") } else { Ok(r) })
            .and_then(|r| if self.is_error() { write!(f, "E") } else { Ok(r) })
            .and_then(|_| write!(f, ")"))
    }
}

/// Returns vector of the types for the given `atom` in context of the given
/// `space`. Returns [`%Undefined%`] if atom has no type assigned.
/// # Examples
///
/// ```
/// use hyperon_common::assert_eq_no_order;
/// use hyperon_atom::Atom;
/// use hyperon_macros::metta;
/// use hyperon_space::DynSpace;
/// use hyperon::space::grounding::GroundingSpace;
/// use hyperon::metta::types::{AtomType, get_atom_types};
///
/// let mut space = GroundingSpace::new();
/// space.add(metta!((: f (-> A B))));
/// space.add(metta!((: a A)));
/// space.add(metta!((: a B)));
/// space.add(metta!((: b B)));
///
/// let space = DynSpace::from(space);
/// assert_eq_no_order!(get_atom_types(&space, &metta!($x)), vec![AtomType::undefined()]);
/// assert_eq_no_order!(get_atom_types(&space, &metta!(1)), vec![AtomType::value(metta!(Number))]);
/// assert_eq_no_order!(get_atom_types(&space, &metta!(na)), vec![AtomType::undefined()]);
/// assert_eq_no_order!(get_atom_types(&space, &metta!(a)), vec![AtomType::value(metta!(A)), AtomType::value(metta!(B))]);
/// assert_eq_no_order!(get_atom_types(&space, &metta!((a b))), vec![AtomType::value(metta!((A B))), AtomType::value(metta!((B B)))]);
/// assert_eq_no_order!(get_atom_types(&space, &metta!((f a))), vec![AtomType::application(metta!(B))]);
/// assert_eq_no_order!(get_atom_types(&space, &metta!((f b))), vec![AtomType::error(metta!((-> A B)), metta!((Error (f b) (BadArgType 1 A B))))]);
/// ```
pub fn get_atom_types(space: &DynSpace, atom: &Atom) -> Vec<AtomType> {
    let atom_types = get_atom_types_internal(space, atom);
    if atom_types.is_empty() {
        vec![AtomType::undefined()]
    } else {
        atom_types
    }
}

/// Query complete type information with an explicit subtype-derivation bound.
/// An unfinished closure yields only a `TypeSearchLimit` error, never a partial type list.
pub fn get_atom_types_with_limit(space: &DynSpace, atom: &Atom, max_depth: usize) -> Vec<AtomType> {
    let _scope = scoped_type_search_depth(max_depth);
    get_atom_types(space, atom)
}

/// Lazy type search for existential checks. Consumers must propagate the final
/// error if they have not established a match.
pub(crate) fn iter_atom_types<'a>(space: &'a DynSpace, atom: &Atom) -> Box<dyn Iterator<Item = AtomType> + 'a> {
    iter_atom_types_internal(space, atom, true)
}

fn iter_atom_types_internal<'a>(space: &'a DynSpace, atom: &Atom, undefined_if_empty: bool) -> Box<dyn Iterator<Item = AtomType> + 'a> {
    match atom {
        Atom::Symbol(_) => {
            let seeds = query_types_direct(space, atom);
            if seeds.is_empty() {
                return if undefined_if_empty {
                    Box::new(std::iter::once(AtomType::undefined()))
                } else {
                    Box::new(std::iter::empty())
                };
            }
            let atom = atom.clone();
            Box::new(TypeClosure::new(space, seeds).map(move |typ| match typ {
                Ok(typ) => AtomType::value(typ),
                Err(depth) => AtomType::search_limit(&atom, depth),
            }))
        },
        Atom::Expression(expr) if expr.children().is_empty() =>
            if undefined_if_empty {
                Box::new(std::iter::once(AtomType::undefined()))
            } else {
                Box::new(std::iter::empty())
            },
        Atom::Expression(expr) => Box::new(ExpressionTypes::new(space, atom, expr, undefined_if_empty)),
        _ if undefined_if_empty => Box::new(get_atom_types(space, atom).into_iter()),
        _ => Box::new(get_atom_types_internal(space, atom).into_iter()),
    }
}

struct ExprTypeInfo {
    op_func_types: Vec<AtomType>,
    arg_types: Vec<Vec<AtomType>>,
}

fn get_atom_types_internal(space: &DynSpace, atom: &Atom) -> Vec<AtomType> {
    log::trace!("get_atom_types_internal: atom: {}", atom);
    let types = match atom {
        // A lone variable is of unknown type. Its uses as arguments share one
        // type variable, which application checking refines and each typing
        // carries in its variables' bindings (see `variable_type`).
        Atom::Variable(_) => vec![],
        Atom::Grounded(gnd) => {
            let typ = gnd.type_();
            if typ == ATOM_TYPE_UNDEFINED {
                vec![]
            } else {
                vec![AtomType::value(make_variables_unique(gnd.type_()))]
            }
        },
        Atom::Symbol(_) => match query_types(space, atom) {
            Ok(types) => types.into_iter().map(AtomType::value).collect(),
            Err(depth) => vec![AtomType::search_limit(atom, depth)],
        },
        // TODO: empty expression should have unit type (->), but type checking
        // code cannot handle functional type which doesn't return value
        Atom::Expression(expr) if expr.children().len() == 0 => vec![],
        Atom::Expression(expr) => ExpressionTypes::new(space, atom, expr, false).collect(),
    };
    log::debug!("get_atom_types_internal: return atom {} types {}", atom, types.iter().format(", "));
    if types.iter().any(AtomType::is_search_limit) {
        types.into_iter().filter(AtomType::is_search_limit).collect()
    } else { types }
}

/// The typings of a term in which a variable has its variable's type, so a
/// tuple of variables has the tuple of their types. While the interpreter
/// checks values, a variable has no type (see [ValueTyping]).
fn iter_term_types<'a>(space: &'a DynSpace, part: &Atom) -> Box<dyn Iterator<Item = AtomType> + 'a> {
    match part {
        Atom::Variable(var) if !typing_values() =>
            Box::new(std::iter::once(AtomType::value(Atom::Variable(variable_type(var))))),
        _ => iter_atom_types_internal(space, part, false),
    }
}

thread_local! {
    static VALUE_TYPING: Cell<bool> = Cell::new(false);
}

/// Typing of the values the interpreter passes and returns. A variable which
/// is still free when a value is checked stands for an unknown atom, not for
/// a variable of the program: it has no type, and its occurrences constrain
/// nothing, so `(if (== $x ($x $y)) ...)` compares a variable with a term
/// containing it. `get-type`, automatic type checking and the checks of
/// equations and `let` type a program's variables by their uses. The scope
/// lasts while the guard lives; the interpreter holds it while it consumes
/// the types of an expression's head and arguments, or of a result.
pub(crate) struct ValueTyping(bool);

impl ValueTyping {
    pub(crate) fn enter() -> Self {
        Self(VALUE_TYPING.with(|typing| typing.replace(true)))
    }
}

impl Drop for ValueTyping {
    fn drop(&mut self) {
        VALUE_TYPING.with(|typing| typing.set(self.0));
    }
}

fn typing_values() -> bool {
    VALUE_TYPING.with(Cell::get)
}

thread_local! {
    static PATTERN_TYPING: Cell<bool> = Cell::new(false);
}

/// Typing of an equation's or a let's pattern, which is matched rather than
/// evaluated: a variable-headed part of it is a tuple, not an application.
struct PatternTyping(bool);

impl PatternTyping {
    fn enter() -> Self {
        Self(PATTERN_TYPING.with(|typing| typing.replace(true)))
    }
}

impl Drop for PatternTyping {
    fn drop(&mut self) {
        PATTERN_TYPING.with(|typing| typing.set(self.0));
    }
}

fn typing_patterns() -> bool {
    PATTERN_TYPING.with(Cell::get)
}

fn pattern_types(space: &DynSpace, pattern: &Atom) -> Vec<AtomType> {
    let _patterns = PatternTyping::enter();
    term_types(space, pattern)
}

/// Builds expression type information while enumerating tuple types in the
/// original Cartesian-product order. Function types are cached for the later
/// application phase, but do not prevent nearby tuple types from being yielded.
struct ExprTypeInfoBuilder<'a> {
    op_types: Box<dyn Iterator<Item = AtomType> + 'a>,
    arg_type_iters: Vec<Box<dyn Iterator<Item = AtomType> + 'a>>,
    op_value_types: Vec<AtomType>,
    op_func_types: Vec<AtomType>,
    arg_types: Vec<Vec<AtomType>>,
    index: Vec<usize>,
    exhausted: Vec<bool>,
    started: bool,
    finished: bool,
}

impl<'a> ExprTypeInfoBuilder<'a> {
    fn new(space: &'a DynSpace, expr: &ExpressionAtom) -> Self {
        let (op, args) = expr.children().split_first().unwrap();
        let arg_type_iters: Vec<_> = args.iter()
            .map(|arg| iter_term_types(space, arg)).collect();
        let arity = args.len() + 1;
        Self {
            op_types: Box::new(iter_term_types(space, op).map(move |typ| head_type(space, typ))),
            arg_type_iters,
            op_value_types: vec![],
            op_func_types: vec![],
            arg_types: (0..args.len()).map(|_| vec![]).collect(),
            index: vec![0; arity],
            exhausted: vec![false; arity],
            started: false,
            finished: false,
        }
    }

    fn arity(&self) -> usize { self.index.len() }

    /// Find a context that satisfies every part of the current tuple typing.
    fn current_context(&self, space: &DynSpace, atom: &Atom) -> Result<TypingContext, AtomType> {
        let head = &self.op_value_types[self.index[0]];
        let parts = std::iter::once(head)
            .chain((1..self.arity()).map(|source| &self.arg_types[source - 1][self.index[source]]));
        let mut contexts: smallvec::SmallVec<[TypingContext; 1]> =
            smallvec::smallvec![TypingContext::default()];
        for part in parts {
            if part.is_error() { return Err(part.clone()); }
            if part.context.is_empty() { continue; }
            let mut joined = smallvec::SmallVec::<[TypingContext; 1]>::new();
            for context in contexts {
                joined.extend(context.join(space, &part.context, context.bindings.clone()));
            }
            contexts = joined;
            if contexts.is_empty() { return Err(conflicting_tuple_type(atom)); }
        }
        let mut contexts = contexts.into_iter();
        if !typing_patterns() && has_type_variables(head.as_atom()) {
            let Some(mut context) = contexts.find(|context|
                tuple_head_is_data(space, head.as_atom(), &context.bindings))
                else { return Err(conflicting_tuple_type(atom)); };
            context.tuple_heads.push(head.as_atom().clone());
            return Ok(context);
        }
        Ok(contexts.next().expect("compatible tuple context"))
    }

    fn next_value(&mut self, source: usize) -> Option<Result<AtomType, AtomType>> {
        loop {
            let typ = if source == 0 {
                self.op_types.next()
            } else {
                self.arg_type_iters[source - 1].next()
            };
            match typ {
                Some(typ) if typ.is_search_limit() => return Some(Err(typ)),
                Some(typ) if source == 0 && typ.is_function() => self.op_func_types.push(typ),
                Some(typ) => return Some(Ok(typ)),
                None => return None,
            }
        }
    }

    fn ensure_value(&mut self, source: usize, index: usize) -> Result<bool, AtomType> {
        let len = if source == 0 {
            self.op_value_types.len()
        } else {
            self.arg_types[source - 1].len()
        };
        if index < len { return Ok(true); }
        debug_assert_eq!(index, len);
        if self.exhausted[source] { return Ok(false); }
        match self.next_value(source) {
            Some(Ok(typ)) => {
                if source == 0 {
                    self.op_value_types.push(typ);
                } else {
                    self.arg_types[source - 1].push(typ);
                }
                Ok(true)
            },
            Some(Err(error)) => Err(error),
            None => {
                self.exhausted[source] = true;
                Ok(false)
            },
        }
    }

    fn next_tuple(&mut self) -> Option<Result<Atom, AtomType>> {
        if self.finished { return None; }
        let arity = self.arity();
        if !self.started {
            for source in 0..arity {
                match self.ensure_value(source, 0) {
                    Ok(true) => {},
                    Ok(false) => {
                        self.finished = true;
                        return None;
                    },
                    Err(error) => {
                        self.finished = true;
                        return Some(Err(error));
                    },
                }
            }
            self.started = true;
        } else {
            let mut source = arity;
            loop {
                if source == 0 {
                    self.finished = true;
                    return None;
                }
                source -= 1;
                let next = self.index[source] + 1;
                match self.ensure_value(source, next) {
                    Ok(true) => {
                        self.index[source] = next;
                        break;
                    },
                    Ok(false) => self.index[source] = 0,
                    Err(error) => {
                        self.finished = true;
                        return Some(Err(error));
                    },
                }
            }
        }
        let mut children = Vec::with_capacity(arity);
        children.push(self.op_value_types[self.index[0]].as_atom().clone());
        for source in 1..arity {
            children.push(self.arg_types[source - 1][self.index[source]].as_atom().clone());
        }
        Some(Ok(Atom::expr(children)))
    }

    fn finish(mut self) -> Result<ExprTypeInfo, Vec<AtomType>> {
        let mut errors = vec![];
        for source in 0..self.arity() {
            while let Some(typ) = self.next_value(source) {
                match typ {
                    Ok(typ) if source == 0 => self.op_value_types.push(typ),
                    Ok(typ) => self.arg_types[source - 1].push(typ),
                    Err(error) => errors.push(error),
                }
            }
        }
        if errors.is_empty() {
            Ok(ExprTypeInfo {
                op_func_types: self.op_func_types,
                arg_types: self.arg_types,
            })
        } else {
            Err(errors)
        }
    }
}

// TODO: Three cases here:
// 1. function call types are not found
// 2. function call type with correct arg types are found
// 3. only function call type with incorrect arg types are found
//
// In (1) we should return `vec![ Undefined ]` from `get_atom_types()` when no types found;
// In (2) we should return the type which function returns but types are never empty;
// In (3) we should return empty `Vec` when types are empty, because `validate_atom()` expects
// empty `Vec` when atom is incorrectly typed.
//
// Thus we divide these three cases in a return value of the function:
// - `None` corresponds to the first case
// - `Some(vec![...])` corresponds to the second case
// - `Some(vec![])` corresponds to the third case
//
// This is a tricky logic. To simplify it we could  separate tuple and
// function application using separate Atom types. Or use an embedded atom
// to designate function application.
fn get_application_types(space: &DynSpace, atom: &Atom, expr: &ExpressionAtom, type_info: ExprTypeInfo) -> Vec<AtomType> {
    match expr.children() {
        [op, pattern, body] if *op == EQUAL_SYMBOL =>
            return equation_types(space, atom, pattern, body, &type_info.op_func_types),
        [op, pattern, value, body] if is_symbol(op, "let") =>
            return let_types(space, atom, pattern, value, body),
        [op, Atom::Expression(binds), body] if is_symbol(op, "let*") =>
            return get_atom_types(space, &nested_lets(binds.children(), body)),
        _ => {},
    }
    let args = get_args(expr);
    let meta_arg_types: Vec<Vec<Atom>> = args.iter().map(|a| vec![get_meta_type(a), ATOM_TYPE_ATOM]).collect();
    let arg_types = type_info.arg_types;
    let typed_vars: Vec<VariableAtom> = atom.iter().filter_type::<&VariableAtom>()
        .map(variable_type).unique().collect();
    let mut types = Vec::with_capacity(type_info.op_func_types.len() + 1);
    for fn_type in type_info.op_func_types.into_iter() {
        if fn_type.is_error() {
            types.push(fn_type);
            continue;
        }
        let (expected, ret_typ) = get_arg_types(&fn_type);
        let fn_type_atom = fn_type.as_atom();
        check_arg_types(space, args, &arg_types, meta_arg_types.as_slice(), &mut types, expected, ret_typ, atom, fn_type_atom, &typed_vars, fn_type.context.clone());
    }
    // A variable head may be bound to a function: `($f $x)` is also the
    // application of `$f`, whose type is then an arrow from the arguments'
    // types to an unknown result. A type its other uses give `$f` decides
    // between the readings. A pattern is matched rather than evaluated, so
    // it has only the tuple reading.
    if let (Some(Atom::Variable(head)), false, false) = (expr.children().first(), typing_patterns(), typing_values()) {
        // A variable applied to itself would need a type containing itself,
        // which no type is: that application's result is simply unknown.
        if args.iter().any(|arg| arg.iter().filter_type::<&VariableAtom>().any(|var| var == head)) {
            types.push(AtomType::application(ATOM_TYPE_UNDEFINED));
            return types;
        }
        let unknown = |name: &str| Atom::Variable(VariableAtom::new(name).make_unique());
        let expected: Vec<Atom> = args.iter().map(|_| unknown("arg")).collect();
        let ret_typ = unknown("result");
        let mut arrow = vec![ARROW_SYMBOL];
        arrow.extend(expected.iter().cloned());
        arrow.push(ret_typ.clone());
        let fn_type_atom = Atom::expr(arrow);
        if let Ok(bindings) = Bindings::new().add_var_binding(variable_type(head), fn_type_atom.clone()) {
            let context = TypingContext { bindings, ..Default::default() };
            check_arg_types(space, args, &arg_types, meta_arg_types.as_slice(), &mut types, &expected, &ret_typ, atom, &fn_type_atom, &typed_vars, context);
        }
    }
    log::trace!("get_application_types: function application {} types {}", atom, types.iter().format(", "));
    types
}

/// A head's type, as a function type when it converts to one: with
/// `(= (Endo $t) (-> $t $t))`, a head declared `(Endo Nat)` applies as
/// `(-> Nat Nat)`. Only a reducible type which is not an arrow as written is
/// evaluated, so the usual heads cost nothing.
pub fn head_type(space: &DynSpace, typ: AtomType) -> AtomType {
    if !typ.is_valid() || typ.is_function() || !is_reducible_type(typ.as_atom()) {
        return typ;
    }
    let normal = type_normal_form(space, typ.as_atom());
    if is_func(&normal) {
        AtomType::value(normal).with_context(typ.context)
    } else {
        typ
    }
}

fn term_types(space: &DynSpace, term: &Atom) -> Vec<AtomType> {
    match term {
        Atom::Variable(_) => iter_term_types(space, term).collect(),
        _ => get_atom_types(space, term),
    }
}

fn distinct_variables(atom: &Atom) -> Vec<VariableAtom> {
    atom.iter().filter_type::<&VariableAtom>().cloned().unique().collect()
}

fn free_type_variables(typ: &Atom) -> Vec<VariableAtom> {
    fn visit<'a>(atom: &'a Atom, bound: &mut Vec<&'a VariableAtom>, free: &mut Vec<&'a VariableAtom>) {
        match atom {
            Atom::Variable(var) if !bound.contains(&var) => free.push(var),
            Atom::Expression(expr) if is_func(atom) => {
                let [_, domains @ .., result] = expr.children() else { unreachable!() };
                let start = bound.len();
                for formal in domains {
                    let (binder, domain) = split_binder(formal);
                    visit(domain, bound, free);
                    bound.extend(binder);
                }
                visit(result, bound, free);
                bound.truncate(start);
            },
            Atom::Expression(expr) => expr.children().iter().for_each(|part| visit(part, bound, free)),
            _ => {},
        }
    }

    if !contains_binder(typ) {
        return distinct_variables(typ);
    }
    let mut free = Vec::new();
    visit(typ, &mut Vec::new(), &mut free);
    free.into_iter().unique().cloned().collect()
}

fn instantiate_context_type(typ: &Atom, bindings: &Bindings) -> Atom {
    if bindings.is_empty() {
        return typ.clone();
    }
    if !contains_binder(typ) {
        return apply_bindings_to_atom_move(typ.clone(), bindings);
    }
    // The declared binders have fresh identities. Apply context bindings to
    // free variables before comparing, so an arrow reaches the rigid check
    // with its binders intact even if it was hidden behind a type variable.
    let values: Vec<_> = free_type_variables(typ).into_iter().filter_map(|var|
        bindings.resolve(&var).map(|value| (var, value))).collect();
    replace_variables(typ, &values)
}

/// For a diagnostic: the first of `type_vars` which `left` and `right` both
/// constrain, to types which do not match, with those two types.
fn conflicting_variable_type(space: &DynSpace, type_vars: &[VariableAtom], left: &Bindings, right: &Bindings,
        bindings: &Bindings, compared: impl Fn(&Atom) -> Atom) -> Option<(Atom, Atom)> {
    type_vars.iter().find_map(|type_var| {
        let unknown = Atom::Variable(type_var.clone());
        let in_left = apply_bindings_to_atom_move(unknown.clone(), left);
        let in_right = apply_bindings_to_atom_move(unknown.clone(), right);
        let conflict = in_left != unknown && in_right != unknown
            && match_types_conv(space, &compared(&in_left), &compared(&in_right), bindings).is_empty();
        conflict.then(|| (in_left, in_right))
    })
}

fn merge_type_contexts(space: &DynSpace, left: Bindings, right: &Bindings) -> BindingsSet {
    left.merge_with(right, |current, left, right|
        match_types_conv(space, left, right, current).into_iter().collect())
}

/// The types an equation's side gives its variables, each as a binding of
/// the variable's type variable, omitting variables it leaves unconstrained.
fn side_variable_types(vars: &[VariableAtom], typing: &AtomType) -> Vec<(VariableAtom, Atom)> {
    vars.iter().filter_map(|var| {
        let type_var = variable_type(var);
        let typ = apply_bindings_to_atom_move(Atom::Variable(type_var.clone()), typing.variables());
        if typ == Atom::Variable(type_var.clone()) { None } else { Some((type_var, typ)) }
    }).collect()
}

/// An equation `(= pattern body)` is typed, with the result type of `=`'s
/// declaration, when the body has the pattern's type. The pattern's
/// variables, and the type variables of the pattern's
/// typing, are held fixed while the body is checked: the body must work for every
/// value of them, as the declaration promises. So with
/// `(: notid (-> $t $t))` the equation `(= (notid $x) 5)` is not typed, and
/// with `(: bad (-> (: $x Nat) (Equal $x $x)))` neither is
/// `(= (bad $n) (Refl Z))`. Variables the pattern leaves untyped are gradual.
fn equation_types(space: &DynSpace, atom: &Atom, pattern: &Atom, body: &Atom, equality_types: &[AtomType]) -> Vec<AtomType> {
    let pattern_types = pattern_types(space, pattern);
    let body_types = term_types(space, body);
    let errors: Vec<AtomType> = pattern_types.iter().chain(body_types.iter())
        .filter(|typ| typ.is_error()).cloned().collect();
    if !pattern_types.iter().any(AtomType::is_valid) || !body_types.iter().any(AtomType::is_valid) {
        return errors;
    }
    let pattern_vars = distinct_variables(pattern);
    let body_vars = distinct_variables(body);
    // An equation defines a function on the patterns its declaration types.
    // A pattern typed only as data, a tuple or a declared expression, says
    // how data rewrites; with variables in it, it is not checked, as before
    // variables had types.
    let data_pattern = !pattern_vars.is_empty();
    for pattern_type in pattern_types.iter().filter(|typ| typ.is_valid() && !(data_pattern && !typ.is_application())) {
        let mut mismatches = Vec::new();
        let mut checked = false;
        let variable_types = side_variable_types(&pattern_vars, pattern_type);
        // The pattern's variables and the unknowns of its typing are held fixed.
        let type_vars: HashSet<VariableAtom> = pattern_vars.iter().map(variable_type).collect();
        let mut unknowns = pattern_vars.clone();
        for typ in std::iter::once(pattern_type.as_atom()).chain(variable_types.iter().map(|(_, typ)| typ)) {
            unknowns.extend(free_type_variables(typ).into_iter().filter(|var| !type_vars.contains(var)));
        }
        let held = Held::new(unknowns);
        let expected = held.hold(pattern_type.as_atom());
        let bind_types = |types: Vec<(VariableAtom, Atom)>| types.into_iter()
            .try_fold(Bindings::new(), |bindings, (var, typ)| bindings.add_var_binding(var, held.hold(&typ)));
        let fixed = bind_types(variable_types.clone());
        let Ok(fixed) = fixed else { continue };
        // A meta-typed result asks for the body's kind, as a meta-typed
        // parameter asks for its argument's.
        if is_meta_type(pattern_type.as_atom()) && check_meta_type(body, pattern_type.as_atom()) {
            checked = true;
        }
        for body_type in body_types.iter().filter(|typ| typ.is_valid() && !checked) {
            let body_variable_types = side_variable_types(&body_vars, body_type);
            let Ok(body_context) = bind_types(body_variable_types.clone()) else { continue };
            let actual = held.hold(body_type.as_atom());
            let contexts: Vec<Bindings> = merge_type_contexts(space, fixed.clone(), &body_context).into_iter().collect();
            let mut tuple_conflict = false;
            if contexts.iter().flat_map(|bindings| match_types_conv(space, &actual, &expected, bindings))
                .any(|bindings| {
                    let permit = body_type.context.tuple_heads.iter()
                        .all(|head| tuple_head_is_data(space, &held.hold(head), &bindings));
                    tuple_conflict |= !permit;
                    permit
                }) {
                checked = true;
                break;
            }
            if tuple_conflict {
                mismatches.push(conflicting_variable_types_error(atom));
                continue;
            }
            // Show a variable the body uses at another type than the pattern
            // gives it, or else the two sides' types as their join resolves
            // them, so a call's result type shows as the type it computes.
            let as_bindings = |types: &[(VariableAtom, Atom)]| types.iter()
                .try_fold(Bindings::new(), |bindings, (var, typ)| bindings.add_var_binding(var, typ));
            let conflict = if contexts.is_empty() {
                match (as_bindings(&variable_types), as_bindings(&body_variable_types)) {
                    (Ok(in_pattern), Ok(in_body)) => conflicting_variable_type(space,
                        &body_vars.iter().map(variable_type).collect::<Vec<_>>(),
                        &in_pattern, &in_body, &Bindings::new(), |typ| held.hold(typ)),
                    _ => None,
                }
            } else { None };
            let shown_context = as_bindings(&body_variable_types).ok()
                .and_then(|in_body| merge_type_contexts(space, pattern_type.variables().clone(), &in_body)
                    .into_iter().find(|bindings| !bindings.has_loops()))
                .unwrap_or_else(|| pattern_type.variables().clone());
            let (shown_expected, shown) = conflict.unwrap_or_else(|| (
                apply_bindings_to_atom_move(pattern_type.as_atom().clone(), &shown_context),
                apply_bindings_to_atom_move(body_type.as_atom().clone(), &shown_context)));
            mismatches.push(Atom::expr([ERROR_SYMBOL, atom.clone(), Atom::expr([BAD_ARG_TYPE_SYMBOL,
                Atom::gnd(Number::Integer(2)), shown_expected, shown])]));
        }
        // The equation is visible through every callable declaration of its
        // head. One successful overload cannot justify a failing one.
        if !checked {
            return mismatches.into_iter().map(|error| AtomType::error(ATOM_TYPE_UNDEFINED, error)).collect();
        }
    }
    let results: Vec<AtomType> = equality_types.iter()
        .map(|typ| AtomType::application(get_arg_types(typ).1.clone())).collect();
    if results.is_empty() { vec![AtomType::application(ATOM_TYPE_UNDEFINED)] } else { results }
}

fn is_symbol(atom: &Atom, name: &str) -> bool {
    matches!(atom, Atom::Symbol(symbol) if symbol.name() == name)
}

/// `(let* ((p1 v1) (p2 v2) ...) body)` is `(let p1 v1 (let p2 v2 ... body))`.
fn nested_lets(binds: &[Atom], body: &Atom) -> Atom {
    binds.iter().rev().fold(body.clone(), |inner, bind| match bind {
        Atom::Expression(pair) if pair.children().len() == 2 =>
            Atom::expr([Atom::sym("let"), pair.children()[0].clone(), pair.children()[1].clone(), inner]),
        _ => inner,
    })
}

/// `(let pattern value body)` is the application of a function
/// `(-> (: $x A) T)` to the value: the pattern has the value's type `A`, and
/// the let has the body's type `T`. A variable pattern stands for the value
/// in `T`, so `(let $x 42 (Refl $x))` has the type `(Equal 42 42)`. The
/// variables of another pattern stand for parts of the value's result, and
/// are unknown in `T`. And `(let $x a (needB $x))` with `(: a A)` and
/// `(: needB (-> B B))` has no type.
fn let_types(space: &DynSpace, atom: &Atom, pattern: &Atom, value: &Atom, body: &Atom) -> Vec<AtomType> {
    let typed_vars: Vec<VariableAtom> = atom.iter().filter_type::<&VariableAtom>()
        .map(variable_type).unique().collect();
    let pattern_values: Vec<(VariableAtom, Atom)> = match pattern {
        Atom::Variable(var) => vec![(var.clone(), value.clone())],
        _ => distinct_variables(pattern).into_iter().map(|var| (var, ATOM_TYPE_UNDEFINED)).collect(),
    };
    let value_types = term_types(space, value);
    let pattern_types = pattern_types(space, pattern);
    let body_types = term_types(space, body);
    let mut types = Vec::new();
    let mut mismatch = None;
    let mut tuple_conflict = false;
    for value_type in value_types.iter().filter(|typ| typ.is_valid()) {
        // A meta-typed value is known by its kind only, which says nothing of
        // its parts: a pattern of that kind fits it, and the pattern's
        // variables stay unknown.
        let by_kind = !matches!(pattern, Atom::Variable(_)) && is_meta_type(value_type.as_atom());
        let fits_kind = *value_type.as_atom() == ATOM_TYPE_ATOM || get_meta_type(pattern) == *value_type.as_atom();
        let unknown_parts: Vec<(VariableAtom, Atom)> = if by_kind {
            distinct_variables(pattern).iter().map(|var| (variable_type(var), ATOM_TYPE_UNDEFINED)).collect()
        } else {
            vec![]
        };
        for pattern_type in pattern_types.iter().filter(|typ| typ.is_valid()) {
            let bound = value_type.context.join(space, &pattern_type.context, value_type.variables().clone())
                .flat_map(|context| -> Vec<TypingContext> {
                    if by_kind {
                        return if fits_kind && context.check_tuple_heads(space) { vec![context] } else { vec![] };
                    }
                    match_types_conv(space, pattern_type.as_atom(), value_type.as_atom(), &context.bindings)
                        .into_iter().filter_map(|bindings| {
                            let bound = TypingContext { bindings, tuple_heads: context.tuple_heads.clone() };
                            bound.check_tuple_heads(space).then_some(bound)
                        }).collect()
                }).collect::<Vec<_>>();
            if bound.is_empty() {
                mismatch.get_or_insert_with(|| (1, pattern_type.as_atom().clone(), value_type.as_atom().clone()));
            }
            for context in bound {
                let b = &context.bindings;
                for body_type in body_types.iter().filter(|typ| typ.is_valid()) {
                    let merged: Vec<_> = context.join(space, &body_type.context, b.clone()).collect();
                    if merged.is_empty() && mismatch.is_none() {
                        // Report a pattern variable the body uses at another type.
                        mismatch = conflicting_variable_type(space,
                            &distinct_variables(pattern).iter().map(variable_type).collect::<Vec<_>>(),
                            b, body_type.variables(), b, Atom::clone)
                            .map(|(from_value, in_body)| (3, from_value, in_body));
                        tuple_conflict |= !context.tuple_heads.is_empty() || !body_type.context.tuple_heads.is_empty();
                    }
                    for context in merged {
                        let typ = replace_variables(&apply_bindings_to_atom_move(body_type.as_atom().clone(), &context.bindings), &pattern_values);
                        let typ = replace_variables(&typ, &unknown_parts);
                        let context = context.project(&typed_vars);
                        let typ = AtomType::application(typ).with_context(context);
                        if !types.iter().any(|other: &AtomType| *other == typ &&
                            ((other.context.tuple_heads.is_empty() && typ.context.tuple_heads.is_empty())
                             || other.context == typ.context)) {
                            types.push(typ);
                        }
                    }
                }
            }
        }
    }
    if !types.is_empty() {
        return types;
    }
    let errors: Vec<AtomType> = value_types.into_iter().chain(pattern_types).chain(body_types)
        .filter(AtomType::is_error).collect();
    match mismatch {
        Some((index, expected, actual)) if errors.is_empty() => vec![AtomType::error(ATOM_TYPE_UNDEFINED,
            Atom::expr([ERROR_SYMBOL, atom.clone(), Atom::expr([BAD_ARG_TYPE_SYMBOL, Atom::gnd(Number::Integer(index)), expected, actual])]))],
        None if errors.is_empty() && tuple_conflict => vec![conflicting_tuple_type(atom)],
        _ => errors,
    }
}

enum ExpressionTypeStage<'a> {
    Tuples,
    Declared(TypeClosure<'a>),
    Reseeded(TypeClosure<'a>),
    Applications(std::vec::IntoIter<AtomType>),
    Done,
}

/// Incremental expression type enumeration. Tuple combinations and the first
/// declared closure precede a second closure over all those types, exactly as in
/// the original eager implementation. The second closure's seed prefix is not
/// yielded twice. Application types come last.
struct ExpressionTypes<'a> {
    space: &'a DynSpace,
    atom: Atom,
    expr: ExpressionAtom,
    type_info: Option<ExprTypeInfoBuilder<'a>>,
    prefix: Vec<Atom>,
    tuple_contexts: Vec<(usize, TypingContext)>,
    stage: ExpressionTypeStage<'a>,
    tuple_failure: Option<AtomType>,
    yielded_any: bool,
    undefined_if_empty: bool,
}

impl<'a> ExpressionTypes<'a> {
    fn new(space: &'a DynSpace, atom: &Atom, expr: &ExpressionAtom, undefined_if_empty: bool) -> Self {
        Self {
            space,
            atom: atom.clone(),
            expr: expr.clone(),
            type_info: Some(ExprTypeInfoBuilder::new(space, expr)),
            prefix: vec![],
            tuple_contexts: vec![],
            stage: ExpressionTypeStage::Tuples,
            tuple_failure: None,
            yielded_any: false,
            undefined_if_empty,
        }
    }

    fn terminal(&mut self, typ: AtomType) -> AtomType {
        self.stage = ExpressionTypeStage::Done;
        self.yielded_any = true;
        typ
    }

    fn search_limit(&mut self, depth: usize) -> AtomType {
        let atom = self.atom.clone();
        self.terminal(AtomType::search_limit(&atom, depth))
    }
}

impl Iterator for ExpressionTypes<'_> {
    type Item = AtomType;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let stage = std::mem::replace(&mut self.stage, ExpressionTypeStage::Done);
            match stage {
                ExpressionTypeStage::Tuples => {
                    match self.type_info.as_mut().expect("expression type info").next_tuple() {
                        Some(Ok(typ)) => {
                            self.stage = ExpressionTypeStage::Tuples;
                            let context = match self.type_info.as_ref().expect("expression type info")
                                .current_context(self.space, &self.atom) {
                                Ok(context) => context,
                                Err(error) => {
                                    self.tuple_failure.get_or_insert(error);
                                    continue;
                                },
                            };
                            let typ = apply_bindings_to_atom_move(typ, &context.bindings);
                            self.yielded_any = true;
                            let typed_vars: Vec<VariableAtom> = self.atom.iter().filter_type::<&VariableAtom>()
        .map(variable_type).unique().collect();
                            let context = context.project(&typed_vars);
                            if !context.tuple_heads.is_empty() {
                                self.tuple_contexts.push((self.prefix.len(), context.clone()));
                            }
                            self.prefix.push(typ.clone());
                            return Some(AtomType::value(typ).with_context(context));
                        },
                        Some(Err(error)) => return Some(self.terminal(error)),
                        None => {
                            let seeds = query_types_direct(self.space, &self.atom);
                            self.stage = ExpressionTypeStage::Declared(TypeClosure::new(self.space, seeds));
                        },
                    }
                },
                ExpressionTypeStage::Declared(mut closure) => {
                    match closure.next() {
                        Some(Ok(typ)) => {
                            self.stage = ExpressionTypeStage::Declared(closure);
                            self.yielded_any = true;
                            return Some(AtomType::value(typ));
                        },
                        Some(Err(depth)) => return Some(self.search_limit(depth)),
                        None => {
                            let mut seeds = std::mem::take(&mut self.prefix);
                            seeds.extend(closure.types);
                            let seed_count = seeds.len();
                            let mut reseeded = TypeClosure::new(self.space, seeds);
                            reseeded.yielded = seed_count;
                            reseeded.tuple_contexts = std::mem::take(&mut self.tuple_contexts);
                            self.stage = ExpressionTypeStage::Reseeded(reseeded);
                        },
                    }
                },
                ExpressionTypeStage::Reseeded(mut closure) => {
                    match closure.next() {
                        Some(Ok(typ)) => {
                            let mut typ = AtomType::value(typ);
                            if let Some(context) = closure.tuple_context(closure.yielded - 1) {
                                typ = typ.with_context(context.clone());
                            }
                            self.stage = ExpressionTypeStage::Reseeded(closure);
                            self.yielded_any = true;
                            return Some(typ);
                        },
                        Some(Err(depth)) => return Some(self.search_limit(depth)),
                        None => {
                            let type_info = self.type_info.take().expect("expression type info");
                            match type_info.finish() {
                                Ok(type_info) => {
                                    let applications = get_application_types(self.space, &self.atom, &self.expr, type_info);
                                    self.stage = ExpressionTypeStage::Applications(applications.into_iter());
                                },
                                Err(errors) => {
                                    self.stage = ExpressionTypeStage::Applications(errors.into_iter());
                                },
                            }
                        },
                    }
                },
                ExpressionTypeStage::Applications(mut types) => {
                    if let Some(typ) = types.next() {
                        self.stage = ExpressionTypeStage::Applications(types);
                        self.yielded_any = true;
                        return Some(typ);
                    }
                    self.stage = ExpressionTypeStage::Done;
                },
                ExpressionTypeStage::Done => {
                    if !self.yielded_any {
                        // A failed tuple candidate matters only if search
                        // produced no other answer or error for this term.
                        if let Some(error) = self.tuple_failure.take() {
                            return Some(self.terminal(error));
                        }
                        if self.undefined_if_empty {
                            return Some(self.terminal(AtomType::undefined()));
                        }
                    }
                    return None;
                },
            }
        }
    }
}

/// Matches two types and returns an iterator over resulting bindings.
///
/// # Examples
///
/// ```
/// use hyperon_atom::{expr, bind};
/// use hyperon_atom::matcher::Bindings;
/// use hyperon::metta::types::match_reducted_types;
///
/// let bindings: Vec<Bindings> = match_reducted_types(&expr!("List" t), &expr!("List" "A")).collect();
///
/// assert_eq!(bindings, vec![ bind!{ t: expr!("A") } ]);
/// ```
pub fn match_reducted_types(left: &Atom, right: &Atom) -> matcher::MatchResultIter {
    if matches!((left, right), (Atom::Expression(_), Atom::Expression(_)))
        && (contains_binder(left) || contains_binder(right)) {
        let (left, right) = open_type_pair(left, right, &mut Vec::new(), &mut Vec::new());
        // An implicit type variable is outside the opened telescope. Its
        // solution cannot refer to a local index of that telescope.
        return Box::new(match_type_terms(&left, &right).filter(|bindings| bindings.iter()
            .all(|(_, value)| !value.iter().any(|part| part.as_gnd::<RigidTypeIndex>().is_some()))));
    }
    match_type_terms(left, right)
}

#[derive(Clone, Debug, PartialEq)]
struct RigidTypeIndex(VariableAtom);

/// Open corresponding arrow binders with the same rigid index. An arrow
/// matched as a whole by a variable keeps its binder syntax.
fn open_type_pair(left: &Atom, right: &Atom, left_values: &mut Vec<(VariableAtom, Atom)>,
        right_values: &mut Vec<(VariableAtom, Atom)>) -> (Atom, Atom) {
    if let (Atom::Expression(left_expr), Atom::Expression(right_expr)) = (left, right) {
        let left_items = left_expr.children();
        let right_items = right_expr.children();
        if left_items.len() == right_items.len() {
            if is_func(left) && is_func(right) {
                let (left_start, right_start) = (left_values.len(), right_values.len());
                let mut left_open = vec![ARROW_SYMBOL];
                let mut right_open = vec![ARROW_SYMBOL];
                let last = left_items.len() - 1;
                for (left, right) in left_items[1..last].iter().zip(&right_items[1..last]) {
                    let (left_binder, left_domain) = split_binder(left);
                    let (right_binder, right_domain) = split_binder(right);
                    let (left, right) = open_type_pair(left_domain, right_domain, left_values, right_values);
                    left_open.push(left);
                    right_open.push(right);
                    if left_binder.is_some() || right_binder.is_some() {
                        let index = Atom::value(RigidTypeIndex(VariableAtom::new("index").make_unique()));
                        left_values.extend(left_binder.map(|binder| (binder.clone(), index.clone())));
                        right_values.extend(right_binder.map(|binder| (binder.clone(), index)));
                    }
                }
                let (left, right) = open_type_pair(&left_items[last], &right_items[last], left_values, right_values);
                left_open.push(left);
                right_open.push(right);
                left_values.truncate(left_start);
                right_values.truncate(right_start);
                return (Atom::expr(left_open), Atom::expr(right_open));
            }
            let (left, right): (Vec<_>, Vec<_>) = left_items.iter().zip(right_items)
                .map(|(l, r)| open_type_pair(l, r, left_values, right_values)).unzip();
            return (Atom::expr(left), Atom::expr(right));
        }
    }
    (replace_variables(left, left_values), replace_variables(right, right_values))
}

fn match_type_terms(left: &Atom, right: &Atom) -> matcher::MatchResultIter {
    if !has_undefined_type(left) && !has_undefined_type(right) {
        return matcher::match_atoms(left, right);
    }
    // Each %Undefined% inside a type is an unknown type: it becomes a fresh
    // variable which matches any type without binding the other side to a
    // wildcard. Keep bindings of the types' own variables and the dependencies
    // needed to preserve their sharing; omit unrelated fresh variables.
    let vars: HashSet<VariableAtom> = left.iter().filter_type::<&VariableAtom>()
        .chain(right.iter().filter_type::<&VariableAtom>()).cloned().collect();
    let left = replace_undefined_types(left);
    let right = replace_undefined_types(right);
    Box::new(matcher::match_atoms(&left, &right)
        .map(move |bindings| bindings.narrow_vars(&vars)))
}

/// The interpreter steps one type may take to reach normal form.
const CONVERSION_STEPS: usize = 100_000;

thread_local! {
    static CONVERTING: Cell<bool> = Cell::new(false);
}

struct ConversionScope;

impl Drop for ConversionScope {
    fn drop(&mut self) { CONVERTING.with(|converting| converting.set(false)); }
}

/// Matches two types up to evaluation: the conversion rule. `bindings` are
/// applied to the types' free variables only, so a dependent arrow keeps its
/// binders even when the application bound them. Types which unify then
/// match as before. Otherwise both are brought to normal form in `space` and
/// matched again, so `(Vec $t (+ 1 1))` matches `(Vec $t 2)` and `(F True)`
/// matches `Nat` when `(= (F True) Nat)`. The type checks made while
/// normalizing compare types as written, so conversion does not recurse.
/// Each result already contains `bindings`.
pub fn match_types_conv(space: &DynSpace, left: &Atom, right: &Atom, bindings: &Bindings) -> Vec<Bindings> {
    let left = instantiate_context_type(left, bindings);
    let right = instantiate_context_type(right, bindings);
    // A value of type Atom is an atom of unknown type and kind: it matches
    // any type, as in the interpreter, but not a narrower meta-type.
    if (left == ATOM_TYPE_ATOM && !is_meta_type(&right)) || (right == ATOM_TYPE_ATOM && !is_meta_type(&left)) {
        return vec![bindings.clone()];
    }
    let matched: Vec<Bindings> = match_reducted_types(&left, &right)
        .flat_map(|b| b.merge(bindings)).filter(|b| !b.has_loops()).collect();
    if !matched.is_empty() || CONVERTING.with(Cell::get) {
        return matched;
    }
    if !is_reducible_type(&left) && !is_reducible_type(&right) {
        return matched;
    }
    let left = type_normal_form(space, &left);
    let right = type_normal_form(space, &right);
    match_reducted_types(&left, &right).flat_map(|b| b.merge(bindings)).filter(|b| !b.has_loops()).collect()
}

fn is_reducible_type(typ: &Atom) -> bool {
    matches!(typ, Atom::Expression(expr) if !expr.children().is_empty())
}

/// The normal form of a type: its result when evaluated in `space`.
/// Evaluation relates a type only to what it equals: its variables are held
/// fixed while it is evaluated, so `(F $b)` is not reduced by
/// `(= (F True) Nat)`, which holds only when `$b` is `True`. And only a
/// deterministic evaluation gives a normal form, so the two occurrences of
/// `(superpose (1 2))` in a type cannot become 1 and 2. A type whose
/// evaluation has no result, several results, only errors or exceeds the step
/// budget is its own normal form, as is a stuck subterm such as `(+ $n 1)`.
pub(crate) fn type_normal_form(space: &DynSpace, typ: &Atom) -> Atom {
    if !is_reducible_type(typ) || CONVERTING.with(|converting| converting.replace(true)) {
        return typ.clone();
    }
    let _scope = ConversionScope;
    let held = Held::all(typ);
    let evaluate = Atom::expr([METTA_SYMBOL, held.hold(typ), ATOM_TYPE_UNDEFINED, Atom::gnd(space.clone())]);
    let normal_forms = super::interpreter::interpret_conversion(space.clone(), &evaluate, CONVERSION_STEPS);
    match normal_forms.as_deref().unwrap_or_default() {
        [form] if *form != EMPTY_SYMBOL && !atom_is_error(form) => held.release(form.clone()),
        _ => typ.clone(),
    }
}

fn replace_variables(atom: &Atom, values: &[(VariableAtom, Atom)]) -> Atom {
    let mut atom = atom.clone();
    atom.iter_mut().for_each(|sub| if let Atom::Variable(var) = sub {
        if let Some((_, value)) = values.iter().rev().find(|(replaced, _)| replaced == var) {
            *sub = value.clone();
        }
    });
    atom
}

/// Variables held fixed: each stands for one unknown atom, which matching
/// and evaluation may not choose. A held variable is replaced by a fresh
/// symbol, and `release` puts the variable back.
struct Held(Vec<(VariableAtom, Atom)>);

impl Held {
    fn new(vars: impl IntoIterator<Item = VariableAtom>) -> Self {
        Self(vars.into_iter().unique().map(|var| {
            let symbol = Atom::sym(format!("held:{}", VariableAtom::new("v").make_unique().name()));
            (var, symbol)
        }).collect())
    }

    /// Holds every variable of `atom`.
    fn all(atom: &Atom) -> Self {
        Self::new(atom.iter().filter_type::<&VariableAtom>().cloned())
    }

    fn hold(&self, atom: &Atom) -> Atom {
        replace_variables(atom, &self.0)
    }

    fn release(&self, mut atom: Atom) -> Atom {
        atom.iter_mut().for_each(|sub| if let Some((var, _)) = self.0.iter().find(|(_, symbol)| symbol == sub) {
            *sub = Atom::Variable(var.clone());
        });
        atom
    }
}

fn has_undefined_type(atom: &Atom) -> bool {
    atom.iter().any(|atom| *atom == ATOM_TYPE_UNDEFINED)
}

fn replace_undefined_types(atom: &Atom) -> Atom {
    // Unresolved variables remain ordinary variables in inferred types and
    // diagnostics. Replacing them by independent %Undefined% occurrences
    // would erase equalities, and recognizing them by name could alter a
    // caller's own variables. Fresh identity, not spelling, ensures hygiene.
    let mut atom = atom.clone();
    atom.iter_mut().filter(|atom| **atom == ATOM_TYPE_UNDEFINED)
        .for_each(|atom| *atom = Atom::Variable(VariableAtom::new("unknown-type").make_unique()));
    atom
}

/// Checks if passed `atom` has the given `typ` in context of the given `space`.
/// This function can be used for a simple type check when there is no need
/// to know type parameters. It returns `false` when no match was established,
/// including an unfinished bounded search; use [`try_check_type`] to distinguish
/// that case from a completed negative result.
///
/// # Examples
///
/// ```
/// use hyperon_atom::expr;
/// use hyperon::metta::runner::*;
/// use hyperon::metta::text::SExprParser;
/// use hyperon::metta::types::check_type;
///
/// let metta = Metta::new(None);
/// metta.run(SExprParser::new("(: a A) (: a B)")).unwrap();
///
/// assert!(check_type(&metta.space(), &expr!("a"), &expr!("B")));
/// ```
pub fn check_type(space: &DynSpace, atom: &Atom, typ: &Atom) -> bool {
    try_check_type(space, atom, typ).unwrap_or(false)
}

/// Check a type without conflating exhausted search with a negative result.
/// The boolean `check_type` wrapper reports whether a type was established;
/// use this function when an indeterminate result needs to be distinguished.
pub fn try_check_type(space: &DynSpace, atom: &Atom, typ: &Atom) -> Result<bool, Atom> {
    if check_meta_type(atom, typ) { return Ok(true); }
    for actual in iter_atom_types(space, atom) {
        if actual.is_search_limit() { return Err(actual.into_error_unchecked()); }
        if actual.is_valid() && !match_types_conv(space, &make_variables_unique(actual.into_atom()), typ, &Bindings::new()).is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

pub fn get_meta_type(atom: &Atom) -> Atom {
    match atom {
        Atom::Symbol(_) => ATOM_TYPE_SYMBOL,
        Atom::Variable(_) => ATOM_TYPE_VARIABLE,
        Atom::Grounded(_) => ATOM_TYPE_GROUNDED,
        Atom::Expression(_) => ATOM_TYPE_EXPRESSION,
    }
}

pub(crate) fn is_meta_type(typ: &Atom) -> bool {
    [ATOM_TYPE_ATOM, ATOM_TYPE_SYMBOL, ATOM_TYPE_VARIABLE, ATOM_TYPE_GROUNDED, ATOM_TYPE_EXPRESSION].contains(typ)
}

fn check_meta_type(atom: &Atom, typ: &Atom) -> bool {
    *typ == ATOM_TYPE_ATOM || *typ == get_meta_type(atom)
}

/// Returns true if atom is typed correctly. For example it can be used to
/// check if function arguments have correct types. It returns `false` when
/// validity was not established, including an unfinished bounded search; use
/// [`try_validate_atom`] to distinguish that case from a completed rejection.
///
/// # Examples
///
/// ```
/// use hyperon_atom::expr;
/// use hyperon::metta::runner::*;
/// use hyperon::metta::text::SExprParser;
/// use hyperon::metta::types::validate_atom;
///
/// let metta = Metta::new(None);
/// metta.run(SExprParser::new("(: foo (-> A B)) (: a A) (: b B)")).unwrap();
///
/// let space = metta.space();
/// assert!(validate_atom(&space, &expr!("foo" "a")));
/// assert!(!validate_atom(&space, &expr!("foo" "b")));
/// ```
pub fn validate_atom(space: &DynSpace, atom: &Atom) -> bool {
    try_validate_atom(space, atom).unwrap_or(false)
}

/// Validate without treating an unfinished search as a refutation.
pub fn try_validate_atom(space: &DynSpace, atom: &Atom) -> Result<bool, Atom> {
    let types = get_atom_types_internal(space, atom);
    if let Some(error) = types.iter().find(|typ| typ.is_search_limit()) {
        return Err(error.get_error().unwrap().clone());
    }
    Ok(types.iter().all(AtomType::is_valid))
}

#[cfg(test)]
mod tests {
    use super::*;
    use hyperon_atom::matcher::atoms_are_equivalent;
    use crate::metta::runner::*;
    use crate::metta::text::SExprParser;
    use hyperon_common::assert_eq_no_order;
    use hyperon_macros::metta;

    macro_rules! typ {
        ($($typ:tt)*) => { AtomType::value(metta!($($typ)*)) }
    }
    macro_rules! typ_app {
        ($($typ:tt)*) => { AtomType::application(metta!($($typ)*)) }
    }
    macro_rules! typ_err {
        ($typ:tt , $err:tt) => { AtomType::error(metta!($typ), metta!($err)) }
    }

    fn metta_space(text: &str) -> DynSpace {
        let metta = Metta::new(Some(EnvBuilder::test_env()));
        let mut space = GroundingSpace::new();
        let mut parser = SExprParser::new(text);
        while let Some(atom) = parser.parse(&*metta.tokenizer().borrow()).unwrap() {
            space.add(atom);
        }
        space.into()
    }

    fn atom(atom_str: &str) -> Atom {
        let metta = Metta::new(Some(EnvBuilder::test_env()));
        let mut parser = SExprParser::new(atom_str);
        let atom = parser.parse(&*metta.tokenizer().borrow()).unwrap().expect("Single atom is expected");
        atom
    }

    fn grammar_space() -> DynSpace {
        let mut space = GroundingSpace::new();
        space.add(expr!(":" "answer" ("->" "Sent" "Sent")));
        space.add(expr!(":<" "Quest" "Sent"));
        space.add(expr!(":<" ("Aux" "Subj" "Verb" "Obj") "Quest"));
        space.add(expr!(":<" "Pron" "Subj"));
        space.add(expr!(":<" "NG" "Subj"));
        space.add(expr!(":<" "Pron" "Obj"));
        space.add(expr!(":<" "NG" "Obj"));
        space.add(expr!(":<" ("Det" "Noun") "NG"));
        space.add(expr!(":" "you" "Pron"));
        space.add(expr!(":" "do" "Aux"));
        space.add(expr!(":" "do" "Verb"));
        space.add(expr!(":" "like" "Verb"));
        space.add(expr!(":" "a" "Det"));
        space.add(expr!(":" "pizza" "Noun"));
        space.into()
    }

    #[test]
    fn test_check_type() {
        let mut space = GroundingSpace::new();
        space.add(expr!(":" "do" "Verb"));
        space.add(expr!(":" "do" "Aux"));
        let space = space.into();

        let aux = sym!("Aux");
        let verb = sym!("Verb");

        let nonsense = sym!("nonsense");
        assert!(check_type(&space, &nonsense, &ATOM_TYPE_UNDEFINED));
        assert!(check_type(&space, &nonsense, &aux));

        let _do = sym!("do");
        assert!(check_type(&space, &_do, &ATOM_TYPE_UNDEFINED));
        assert!(check_type(&space, &_do, &aux));
        assert!(check_type(&space, &_do, &verb));
        assert!(!check_type(&space, &_do, &sym!("Noun")));

    }

    #[test]
    fn test_check_expr_type() {
        let mut space = GroundingSpace::new();
        space.add(expr!(":" "i" "Pron"));
        space.add(expr!(":" "like" "Verb"));
        space.add(expr!(":" "music" "Noun"));
        space.add(expr!(":" ("do" "you" "like" "music") "Quest"));
        space.add(expr!(":<" ("Pron" "Verb" "Noun") "Statement"));
        let space = space.into();

        let i_like_music = expr!("i" "like" "music");
        assert!(check_type(&space, &i_like_music, &ATOM_TYPE_UNDEFINED));
        assert!(check_type(&space, &i_like_music, &expr!("Pron" "Verb" "Noun")));
        assert!(check_type(&space, &i_like_music, &sym!("Statement")));

        assert!(check_type(&space, &expr!("do" "you" "like" "music"), &sym!("Quest")));
    }

    #[test]
    fn nested_type() {
        let space = metta_space("
            (: a A)
            (:< A B)
            (:< B C)
            (:< C D)
        ");

        assert!(check_type(&space, &atom("a"), &atom("D")));
    }

    #[test]
    fn nested_loop_type() {
        let space = metta_space("
            (:< B A)
            (: a A)
            (:< A B)
            (:< B C)
        ");

        assert!(check_type(&space, &atom("a"), &atom("C")));
    }

    #[test]
    fn unbound_supertype_variable_is_not_reexpanded_by_its_fresh_name() {
        let space = metta_space("(: a A) (:< A $z)");
        let types = get_atom_types(&space, &sym!("a"));
        assert_eq!(types.len(), 2);
        assert!(types.contains(&AtomType::value(sym!("A"))));
        assert!(types.iter().any(|typ| matches!(typ.as_atom(), Atom::Variable(_))));
        assert!(check_type(&space, &sym!("a"), &sym!("B")));
    }

    #[test]
    fn supertype_search_keeps_order_and_multiplicity_of_the_eager_search() {
        // D is found twice by the same round, once through B and once through C
        let space = metta_space("(: a A) (:< A B) (:< A C) (:< B D) (:< C D) (:< D A)");
        assert_eq!(get_atom_types(&space, &sym!("a")),
            vec![typ!(A), typ!(B), typ!(C), typ!(D), typ!(D)]);
        let space = metta_space("(: a A) (:< A C) (:< A B) (:< C D) (:< B D)");
        assert_eq!(get_atom_types(&space, &sym!("a")),
            vec![typ!(A), typ!(C), typ!(B), typ!(D), typ!(D)]);
        // Types which differ only by names of variables are kept when they are not
        // derived from one another
        let space = metta_space("(: a A) (:< A (Pair $x $x)) (:< A (Pair $x $y))");
        assert_eq!(get_atom_types(&space, &sym!("a")).len(), 3);
        let space = metta_space("(: a A) (:< A (Box $y)) (:< A B) (:< B (Box $z))");
        assert_eq!(get_atom_types(&space, &sym!("a")).len(), 4);
    }

    #[test]
    fn long_subtype_chain_is_enumerated_without_a_limit() {
        let mut program = String::from("(: a T0)");
        for i in 0..300 {
            program.push_str(&format!(" (:< T{} T{})", i, i + 1));
        }
        let space = metta_space(&program);
        assert_eq!(get_atom_types(&space, &sym!("a")).len(), 301);
        assert!(check_type(&space, &sym!("a"), &sym!("T300")));
        assert_eq!(get_atom_types_with_limit(&space, &sym!("a"), 64), vec![AtomType::search_limit(&sym!("a"), 64)]);
    }

    #[test]
    fn incomplete_type_closure_is_not_a_partial_answer() {
        let space = metta_space("(: a (F x)) (:< (F $x) (F (F $x)))");
        let types = get_atom_types_with_limit(&space, &sym!("a"), 3);
        assert_eq!(types, vec![AtomType::search_limit(&sym!("a"), 3)]);
        let _scope = scoped_type_search_depth(3);
        assert_eq!(try_check_type(&space, &sym!("a"), &expr!("F" ("F" "x"))), Ok(true));
        assert!(is_type_search_limit_error(&try_check_type(&space, &sym!("a"), &sym!("Unreachable")).unwrap_err()));
    }

    #[test]
    fn expression_type_search_is_lazy_without_changing_finite_results() {
        let space = metta_space("(: (p) (F x)) (:< (F $x) (F (F $x)))");
        let atom = metta!((p));
        assert_eq!(try_check_type(&space, &atom, &expr!("F" ("F" "x"))), Ok(true));
        {
            let _scope = scoped_type_search_depth(3);
            assert!(is_type_search_limit_error(
                &try_check_type(&space, &atom, &sym!("Unreachable")).unwrap_err()
            ));
        }

        let space = metta_space("(: g (F x)) (:< (F $x) (F (F $x)))");
        assert_eq!(try_check_type(&space, &metta!((g)), &metta!(((F (F x))))), Ok(true));

        let space = metta_space("(: (p) A) (:< A $z)");
        let types = get_atom_types(&space, &metta!((p)));
        assert_eq!(types.len(), 3);
        assert_eq!(types[0], typ!(A));
        assert!(types[1..].iter().all(|typ| matches!(typ.as_atom(), Atom::Variable(_))));
        assert_ne!(types[1], types[2]);

        let space = metta_space("(: (d) A) (:< A B) (:< A C) (:< B D) (:< C D) (:< D A)");
        assert_eq!(get_atom_types(&space, &metta!((d))),
            vec![typ!(A), typ!(B), typ!(C), typ!(D), typ!(D)]);
    }

    #[test]
    fn depth_limit_distinguishes_completion_from_frontier_exhaustion() {
        let space = metta_space("(: a A) (:< A B) (:< A C) (:< B D) (:< C D) (:< D A)");
        assert_eq!(get_atom_types_with_limit(&space, &sym!("a"), 1), vec![AtomType::search_limit(&sym!("a"), 1)]);
        assert_eq_no_order!(get_atom_types_with_limit(&space, &sym!("a"), 2),
            vec![typ!(A), typ!(B), typ!(C), typ!(D), typ!(D)]);
        let reordered = metta_space("(: a A) (:< D A) (:< C D) (:< B D) (:< A C) (:< A B)");
        assert_eq!(get_atom_types_with_limit(&reordered, &sym!("a"), 1), vec![AtomType::search_limit(&sym!("a"), 1)]);
        assert_eq_no_order!(get_atom_types_with_limit(&reordered, &sym!("a"), 2),
            vec![typ!(A), typ!(B), typ!(C), typ!(D), typ!(D)]);
        assert_eq!(get_atom_types_with_limit(&metta_space("(: a A) (:< A A)"), &sym!("a"), 0), vec![typ!(A)]);
    }

    #[test]
    fn nested_type_search_scope_restores_outer_policy() {
        let before = type_search_depth();
        let outer = scoped_type_search_depth(7);
        assert_eq!(type_search_depth(), 7);
        {
            let _inner = scoped_type_search_depth(2);
            assert_eq!(type_search_depth(), 2);
        }
        assert_eq!(type_search_depth(), 7);
        drop(outer);
        assert_eq!(type_search_depth(), before);
    }

    #[test]
    fn test_validate_atom() {
        let space = grammar_space();
        let expr = expr!("answer" ("do" "you" "like" ("a" "pizza")));

        assert!(validate_atom(&space, &expr));
    }

    #[test]
    fn validate_symbol() {
        let space = DynSpace::new(GroundingSpace::new());
        assert!(validate_atom(&space, &sym!("a")));
    }

    #[test]
    fn simple_types() {
        let space = metta_space("
            (: blue Color)
            (: balloon Object)
        ");

        assert!(check_type(&space, &atom("(blue balloon)"),
            &atom("(Color Object)")));
    }

    #[test]
    fn arrow_type() {
        let space = metta_space("
            (: a (-> B A))
        ");

        assert!(check_type(&space, &atom("a"), &atom("(-> B A)")));
    }

    #[test]
    fn arrow_allows_specific_type() {
        let space = metta_space("
            (: a (-> B A))
            (: b B)
            (: c C)
        ");

        assert!(validate_atom(&space, &atom("(a b)")));
        assert!(check_type(&space, &atom("(a b)"), &ATOM_TYPE_UNDEFINED));
        assert!(!validate_atom(&space, &atom("(a c)")));
        assert!(!check_type(&space, &atom("(a c)"), &ATOM_TYPE_UNDEFINED));
    }

    #[test]
    fn validate_basic_expr() {
        let space = DynSpace::new(GroundingSpace::new());
        assert!(validate_atom(&space, &expr!({5})));
        assert!(validate_atom(&space, &expr!("+" {3} {5})));
        assert!(validate_atom(&space, &expr!("=" ("f" x) x)));
    }

    #[test]
    fn simple_dep_types() {
        let space = metta_space("
            (: = (-> $t $t Prop))
            (: Entity Prop)
            (: Human (-> Entity Prop))
            (: Socrates Entity)
            (: (Human Socrates) Prop)
            (: Plato Entity)
            (: Mortal (-> Entity Prop))
            (: HumansAreMortal (-> (Human $t) (Mortal $t)))
            (: Time NotEntity)
            (: SocratesIsHuman (Human Socrates))
            (: SocratesIsMortal (Mortal Socrates))
        ");
        let t = &atom("Prop");
        assert!(check_type(&space, &atom("(Human Socrates)"), t));
        assert!(check_type(&space, &atom("(Human Plato)"), t));
        assert!(!check_type(&space, &atom("(Human Time)"), t));
        assert!(!validate_atom(&space, &atom("(Human Time)")));
        assert!(!check_type(&space, &atom("(Human Time)"), &atom("((-> Entity Prop) NotEntity)")));
        assert!(check_type(&space, &atom("(= Socrates Socrates)"), t));
        assert!(check_type(&space, &atom("(= Socrates Plato)"), t));
        assert!(check_type(&space, &atom("(= Socrates Untyped)"), t));
        assert!(!check_type(&space, &atom("(= Socrates Time)"), t));

        assert!(validate_atom(&space, &atom("(HumansAreMortal SocratesIsHuman)")));
        assert!(!validate_atom(&space, &atom("(HumansAreMortal (Human Socrates))")));
        assert!(!validate_atom(&space, &atom("(HumansAreMortal (Human Plato))")));
        assert!(!validate_atom(&space, &atom("(HumansAreMortal (Human Time))")));
        assert!(!validate_atom(&space, &atom("(HumansAreMortal Human)")));
        assert!(!check_type(&space, &atom("(HumansAreMortal (Human Socrates))"),
                            &atom("(Mortal Socrates)")));
        assert!(check_type(&space, &atom("(HumansAreMortal SocratesIsHuman)"),
                           &atom("(Mortal Socrates)")));

        assert!(!validate_atom(&space, &atom("(= SocratesIsHuman (Human Socrates))")));
        assert!(!validate_atom(&space, &atom("(= SocratesIsHuman (Human Plato))")));
        assert!(!check_type(&space, &atom("(= SocratesIsHuman (Human Socrates))"), t));
        assert!(!validate_atom(&space, &atom("(= SocratesIsHuman (Human Time))")));
        assert!(validate_atom(&space, &atom("(= SocratesIsMortal (HumansAreMortal SocratesIsHuman))")));
        assert!(validate_atom(&space, &atom("(= (Mortal Socrates) (Mortal Plato))")));
    }

    #[test]
    fn dep_types_prop() {
        let space = metta_space("
            (: Sam Entity)
            (: Frog (-> Entity Prop))
            (: Green (-> Entity Prop))
            (: Croaks (-> Entity Prop))
            (: GreenAndCroaksIsFrog (-> (Green $t) (Croaks $t) (Frog $t)))
            (: SamIsGreen (Green Sam))
            (: SamCroaks (Croaks Sam))
        ");
        assert!(validate_atom(&space, &atom("(GreenAndCroaksIsFrog SamIsGreen SamCroaks)")));
        assert!(check_type(&space, &atom("(GreenAndCroaksIsFrog SamIsGreen SamCroaks)"),
                           &atom("(Frog Sam)")));
    }

    #[test]
    fn arrow_allows_undefined_type() {
        let space = metta_space("
            (: a (-> B A))
        ");

        assert!(validate_atom(&space, &atom("(a b)")));
    }

    #[test]
    fn arrow_has_type_of_returned_value() {
        let space = metta_space("
            (: a (-> B A))
            (: b B)
        ");

        assert!(check_type(&space, &atom("(a b)"), &atom("A")));
    }

    #[test]
    fn nested_arrow_type() {
        let space = metta_space("
            (: a (-> B A))
            (: h (-> (-> B A) C))
        ");

        assert!(validate_atom(&space, &atom("(h a)")));
    }

    #[test]
    fn nested_return_type() {
        let space = metta_space("
            (: a (-> B A))
            (: b B)
            (: h (-> A C))
        ");

        assert!(validate_atom(&space, &atom("(h (a b))")));
    }

    #[test]
    fn validate_non_functional_expression() {
        let space = metta_space("
            (: a A)
            (: b B)
        ");

        assert!(validate_atom(&space, &atom("(a b)")));
    }

    #[test]
    fn check_type_non_functional_expression() {
        let space = metta_space("
            (: a (-> C D))
            (: a A)
            (: b B)
        ");

        assert!(check_type(&space, &atom("(a b)"), &atom("(A B)")));
    }

    #[test]
    fn get_atom_types_symbol() {
        let space = metta_space("
            (: a A)
            (: a AA)
        ");
        assert_eq_no_order!(get_atom_types(&space, &atom("a")), vec![typ!(A), typ!(AA)]);
        assert_eq_no_order!(get_atom_types(&space, &atom("b")), vec![AtomType::undefined()]);
    }

    #[test]
    fn get_atom_types_variable() {
        let space = DynSpace::new(GroundingSpace::new());
        assert_eq!(get_atom_types(&space, &atom("$x")), vec![AtomType::undefined()]);
    }

    #[test]
    fn get_atom_types_grounded_atom() {
        let space = DynSpace::new(GroundingSpace::new());
        assert_eq!(get_atom_types(&space, &Atom::value(3)), vec![typ!(i32)]);
    }

    #[derive(Debug, Clone, PartialEq)]
    struct GroundedAtomWithParameterizedType(Atom);

    impl std::fmt::Display for GroundedAtomWithParameterizedType {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            write!(f, "GroundedAtomWithParameterizedType({})", self.0)
        }
    }

    impl Grounded for GroundedAtomWithParameterizedType {
        fn type_(&self) -> Atom {
            self.0.clone()
        }
    }

    #[test]
    fn get_atom_types_variables_are_substituted_for_grounded_atom_type() {
        let actual_type = Atom::var("t");
        let gnd = GroundedAtomWithParameterizedType(actual_type.clone());
        let resolved_type = get_atom_types(&GroundingSpace::new().into(), &Atom::gnd(gnd));
        assert_eq!(resolved_type.len(), 1);
        assert!(resolved_type[0].is_valid());
        assert_ne!(resolved_type[0].as_atom(), &actual_type);
        assert!(atoms_are_equivalent(resolved_type[0].as_atom(), &actual_type));
    }

    #[test]
    fn parameterized_atom_types_should_not_conflict() {
        let actual_type = Atom::expr([ARROW_SYMBOL, Atom::var("t"), Atom::var("t")]);
        let gnd_1 = GroundedAtomWithParameterizedType(actual_type.clone());
        let gnd_2 = GroundedAtomWithParameterizedType(actual_type.clone());
        let resolved_type_1 = get_atom_types(&GroundingSpace::new().into(), &Atom::gnd(gnd_1));
        let resolved_type_2 = get_atom_types(&GroundingSpace::new().into(), &Atom::gnd(gnd_2));

        //Types of gnd_1 and gnd_2 are different in the space
        assert_ne!(resolved_type_1, resolved_type_2);

        //But the types are still equivalent
        assert_eq!(resolved_type_1.len(), 1);
        assert_eq!(resolved_type_2.len(), 1);
        assert!(resolved_type_1[0].is_valid());
        assert!(resolved_type_2[0].is_valid());
        assert!(atoms_are_equivalent(resolved_type_1[0].as_atom(), &actual_type));
        assert!(atoms_are_equivalent(resolved_type_2[0].as_atom(), &actual_type));
        assert!(atoms_are_equivalent(resolved_type_1[0].as_atom(), resolved_type_2[0].as_atom()));
    }

    #[test]
    fn get_atom_types_tuple() {
        let space = metta_space("
            (: a A)
            (: a AA)
            (: b B)
            (: b BB)
        ");
        assert_eq_no_order!(get_atom_types(&space, &metta!((a b))),
            vec![typ!((A B)), typ!((AA B)), typ!((A BB)), typ!((AA BB))]);
        assert_eq_no_order!(get_atom_types(&space, &metta!((a c))),
            vec![AtomType::undefined()]);
        assert_eq_no_order!(get_atom_types(&space, &metta!((c d))), vec![AtomType::undefined()]);
    }

    #[test]
    fn get_atom_types_function_call_and_tuple() {
        let space = metta_space("
            (: a (-> B C))
            (: a A)
            (: b B)
        ");
        assert_eq!(get_atom_types(&space, &metta!((a b))), vec![typ!((A B)), typ_app!(C)]);
    }

    #[test]
    fn get_atom_types_empty_expression() {
        let space = DynSpace::new(GroundingSpace::new());
        assert_eq!(get_atom_types(&space, &Atom::expr([])), vec![AtomType::undefined()]);
    }

    #[test]
    fn get_atom_types_function_call_simple() {
        let space = metta_space("
            (: f (-> B C))
            (: b B)
        ");
        assert_eq!(get_atom_types(&space, &atom("(f b)")), vec![typ_app!(C)]);
        assert_eq!(get_atom_types(&space, &atom("(f a)")), vec![typ_app!(C)]);
    }

    #[test]
    fn get_atom_types_dependent_function_call() {
        let space = metta_space("
            (: Fact Type)
            (: fact Fact)
            (: other Fact)
            (: WitnessOf (-> $p Type))
            (: goodWitness (WitnessOf fact))
            (: otherWitness (WitnessOf other))
            (: remember (-> (: $p Fact) (WitnessOf $p)))
            (: use (-> (: $p Fact) (: $w (WitnessOf $p)) (Checked $p $w)))
            (: hold (-> (: $x Atom) (Held $x)))
        ");
        // The result type mentions the argument itself.
        assert_eq!(get_atom_types(&space, &atom("(remember fact)")), vec![typ_app!((WitnessOf fact))]);
        assert_eq!(get_atom_types(&space, &atom("(remember other)")), vec![typ_app!((WitnessOf other))]);
        // A later position is checked under the earlier positions' arguments.
        assert_eq!(get_atom_types(&space, &atom("(use fact goodWitness)")), vec![typ_app!((Checked fact goodWitness))]);
        assert!(get_atom_types(&space, &atom("(use fact otherWitness)")).iter().all(AtomType::is_error));
        // A meta-typed dependent position accepts any atom and still names it.
        assert_eq!(get_atom_types(&space, &atom("(hold (foo bar))")), vec![typ_app!((Held (foo bar)))]);
    }

    #[test]
    fn get_atom_types_up_to_conversion() {
        let space = metta_space("
            (: Nat Type) (: Z Nat)
            (: Bool Type) (: True Bool)
            (: F (-> Bool Type))
            (= (F True) Nat)
            (: h (-> (F True) Nat))
            (: VecN (-> $t Number Type))
            (: NilN (VecN $t 0))
            (: ConsN (-> $t (VecN $t $x) (VecN $t (+ $x 1))))
            (: needs2 (-> (VecN $t 2) Bool))
        ");
        // A declared argument type is compared after evaluating it.
        assert_eq!(get_atom_types(&space, &atom("(h Z)")), vec![typ_app!(Nat)]);
        // An index computed by a grounded operation is compared as its value.
        assert_eq!(get_atom_types(&space, &atom("(needs2 (ConsN 1 (ConsN 2 NilN)))")), vec![typ_app!(Bool)]);
        assert!(get_atom_types(&space, &atom("(needs2 (ConsN 1 NilN))")).iter().all(AtomType::is_error));
    }

    #[test]
    fn get_atom_types_variables_share_their_type() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: A Type) (: B Type)
            (: f (-> A B))
            (: g (-> A A))
            (: Nat Type) (: Z Nat) (: S (-> Nat Nat))
            (: Vec (-> $t Nat Type))
            (: Nil (Vec $t Z))
            (: Cons (-> $t (Vec $t $n) (Vec $t (S $n))))
            (: drop (-> (Vec $t (S $n)) (Vec $t $n)))
            (: keep (-> (Vec $t (S $n)) (Vec $t (S $n))))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // An equation's sides have one type, with each variable typed by its uses.
        assert!(!valid("(= (f $x) $x)"));
        assert!(valid("(= (g $x) $x)"));
        assert!(valid("(= (f $x) (f $x))"));
        // A constructor pattern refines the types of its variables.
        assert!(valid("(= (drop (Cons $h $tl)) $tl)"));
        assert!(!valid("(= (keep (Cons $h $tl)) $tl)"));
        // A lone variable is still of an unknown type.
        assert_eq!(get_atom_types(&space, &atom("$x")), vec![AtomType::undefined()]);
    }

    #[test]
    fn conversion_is_pure_and_deterministic() {
        let space = metta_space("
            (: Bool Type) (: True Bool) (: Nat Type) (: Z Nat)
            (: F (-> Bool Type))
            (= (F True) Nat)
            (: k (-> (F $b) Nat))
            (: Equal (-> $t $t Type))
            (: Refl (-> (: $x $a) (Equal $x $x)))
            (= (choice) 1)
            (= (choice) 2)
            (: wants12 (-> (Equal 1 2) Bool))
        ");
        // Conversion does not choose $b = True to make (F $b) reduce.
        assert!(get_atom_types(&space, &atom("(k Z)")).iter().all(AtomType::is_error));
        // A type with several results does not reduce, so (Equal 1 2) is not reached.
        assert!(get_atom_types(&space, &atom("(wants12 (Refl (choice)))")).iter().all(AtomType::is_error));
    }

    #[test]
    fn equations_hold_their_pattern_fixed() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Nat Type) (: Z Nat)
            (: Equal (-> $t $t Type))
            (: Refl (-> (: $x $a) (Equal $x $x)))
            (: dep (-> (: $x Nat) (Equal $x $x)))
            (: poly (-> $t $t))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // The body must hold for every value of the pattern's variables ...
        assert!(valid("(= (dep $n) (Refl $n))"));
        assert!(!valid("(= (dep $n) (Refl Z))"));
        // ... and for every instance of its declared type variables.
        assert!(valid("(= (poly $x) $x)"));
        assert!(!valid("(= (poly $x) 5)"));
    }

    #[test]
    fn telescopes_use_earlier_binders() {
        let space = metta_space("
            (: Z Nat) (: S (-> Nat Nat)) (: witness (Index Z))
            (: good (-> (: $n Nat) (Index $n) Bool))
            (: late (-> (Index $n) (: $n Nat) Bool))
            (: self (-> (: $n (Index $n)) Bool))
            (: circular (Index circular))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        assert_eq!(types("(good Z witness)"), vec![typ_app!(Bool)]);
        assert!(types("(good (S Z) witness)").iter().all(AtomType::is_error));
        assert!(types("(late witness Z)").iter().all(AtomType::is_error));
        assert!(types("(self circular)").iter().all(AtomType::is_error));
    }

    #[test]
    fn comparing_arrow_types_holds_their_indices_fixed() {
        let space = metta_space("
            (: Z Nat)
            (: Refl (-> (: $n Nat) (Equal $n $n)))
            (: indexed (-> (-> (: $m Nat) (Equal $m $m)) Bool))
            (: constant (-> (-> (: $m Nat) (Equal Z Z)) Bool))
            (: escaping (-> (-> Nat $t) $t))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        assert_eq!(types("(indexed Refl)"), vec![typ_app!(Bool)]);
        assert!(types("(constant Refl)").iter().all(AtomType::is_error));
        assert!(types("(escaping Refl)").iter().all(AtomType::is_error));
    }

    #[test]
    fn an_equation_checks_every_callable_overload() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: a A) (: b B)
            (: f (-> A A)) (: f (-> A B))
            (: disjoint (-> A A)) (: disjoint (-> B B))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        assert!(!valid("(= (f $x) $x)"));
        assert!(valid("(= (disjoint a) a)"));
        assert!(valid("(= (disjoint b) b)"));
    }

    #[test]
    fn equations_can_forward_dependent_functions() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat)
            (: Refl (-> (: $n Nat) (Equal $n $n)))
            (: identity (-> (-> (: $n Nat) (Equal $n $n)) (-> (: $m Nat) (Equal $m $m))))
            (: get-refl (-> (-> (: $m Nat) (Equal $m $m))))
            (: wrong (-> (-> (: $n Nat) (Equal $n $n)) (-> (: $m Nat) (Equal Z Z))))
            (: require-constant (-> (-> (: $m Nat) (Equal Z Z)) Bool))
            (: wrong-argument (-> (-> (: $n Nat) (Equal $n $n)) Bool))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        assert!(valid("(= (identity $f) $f)"));
        assert!(valid("(= (get-refl) Refl)"));
        assert!(!valid("(= (wrong $f) $f)"));
        assert!(!valid("(= (wrong-argument $f) (require-constant $f))"));
    }

    #[test]
    fn conversion_can_compare_indices_and_select_cases() {
        let runner = Metta::new(Some(EnvBuilder::test_env()));
        runner.run(SExprParser::new("
            (: zero Nat)
            (= (F-eq $n) (if (== $n 0) Nat Bool))
            (= (F-case $n) (case $n ((0 Nat) ($_ Bool))))
            (: want-eq (-> (F-eq 0) Accepted))
            (: want-case (-> (F-case 0) Accepted))
            (: wrong-branch (-> (F-eq 1) Accepted))
        ")).unwrap();
        let result = runner.run(SExprParser::new("
            !(get-type (want-eq zero))
            !(get-type (want-case zero))
            !(get-type (wrong-branch zero))
        "));
        assert_eq!(result, Ok(vec![vec![sym!("Accepted")], vec![sym!("Accepted")], vec![]]));
    }

    #[test]
    fn equation_and_let_contexts_agree_up_to_conversion() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (= (AliasNat) Nat)
            (: a-alias (AliasNat))
            (: idNat (-> Nat Nat))
            (: idBool (-> Bool Bool))
            (: conv-eq-fn (-> (AliasNat) Nat))
            (: wrong (-> (AliasNat) Bool))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        assert!(types("(= (conv-eq-fn $x) (idNat $x))").iter().any(AtomType::is_valid));
        assert_eq!(types("(let $v a-alias (idNat $v))"), vec![typ_app!(Nat)]);
        assert!(types("(= (wrong $x) (idBool $x))").iter().all(AtomType::is_error));
        assert!(types("(let $v a-alias (idBool $v))").iter().all(AtomType::is_error));
    }

    #[test]
    fn sibling_argument_contexts_agree_up_to_conversion() {
        let space = metta_space("
            (= (AliasNat) Nat)
            (: needAlias (-> (AliasNat) Nat))
            (: needNat (-> Nat Nat))
            (: needBool (-> Bool Nat))
            (: pair2 (-> Nat Nat Bool))
            (: unchecked (-> %Undefined% %Undefined% Bool))
        ");
        for head in ["pair2", "unchecked"] {
            let compatible = atom(&format!("({head} (needAlias $x) (needNat $x))"));
            assert_eq!(get_atom_types(&space, &compatible), vec![typ_app!(Bool)]);
            let conflict = atom(&format!("({head} (needNat $x) (needBool $x))"));
            assert!(get_atom_types(&space, &conflict).iter().all(AtomType::is_error));
        }
    }

    #[test]
    fn tuple_contexts_reconcile_or_report_a_type_error() {
        let space = metta_space("
            (= (AliasNat) Nat)
            (: needAlias (-> (AliasNat) Nat))
            (: needNat (-> Nat Nat))
            (: needBool (-> Bool Nat))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        assert_eq!(types("((needAlias $x) (needNat $x))"), vec![typ!((Nat Nat))]);
        for conflict in ["((needNat $x) (needBool $x))",
                          "((needNat $x) ((needNat $x) (needBool $x)))"] {
            let result = types(conflict);
            assert_eq!(result.len(), 1);
            assert!(result[0].is_error());
        }
        assert_eq!(types("(unknown-head unknown-argument)"), vec![AtomType::undefined()]);
    }

    #[test]
    fn a_variable_head_may_be_applied() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: A Type) (: B Type)
            (: M (-> Type Type))
            (: mkM (-> $T (M $T)))
            (: bind (-> (M $T) (-> $T $U) (M $U)))
            (: twice (-> (-> Number) Number))
            (: swap (-> ($a $b) ($b $a)))
            (: needA (-> A B))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // A function passed as a variable is applied in the body.
        assert!(valid("(= (bind (mkM $val) $func) (mkM ($func $val)))"));
        assert!(valid("(= (twice $f) (+ ($f) ($f)))"));
        // A variable whose type is a type variable held fixed is not a function.
        assert!(valid("(= (swap ($x $y)) ($y $x))"));
        assert!(!valid("(= (swap ($x $y)) ($x $y))"));
        // A non-function use refutes the application reading.
        assert!(!valid("(= (twice $f) (needA $f))"));
        // A variable applied to itself has an unknown result.
        assert!(valid("(= (twice $f) (+ ($f $f) 1))"));
    }

    #[test]
    fn meta_typed_results_and_atom_values_match_as_arguments_do() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat)
            (: pair (-> Expression))
            (: five (-> Expression))
            (: anything (-> Atom))
            (: needNat (-> Nat Bool))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // An expression is an Expression, and a number is not.
        assert!(valid("(= (pair) (1 2))"));
        assert!(!valid("(= (five) 5)"));
        // A value of type Atom matches any type.
        assert_eq!(get_atom_types(&space, &atom("(needNat (anything))")), vec![typ_app!(Bool)]);
    }

    #[test]
    fn an_equation_on_data_with_variables_is_not_checked() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: A Type) (: B Type) (: C Type)
            (: a A) (: b B) (: c C)
            (: M (-> Type Type))
            (: mkM (-> $T (M $T)))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // Applying data, as a monad's bind written as a tuple, rewrites data.
        assert!(valid("(= ((mkM $val) $func) (mkM ($func $val)))"));
        // A ground tuple is still checked.
        assert!(!valid("(= (a b) c)"));
    }

    #[test]
    fn data_passed_to_a_meta_typed_parameter_constrains_nothing() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: A Type) (: B Type)
            (: needA (-> A B))
            (: needB (-> B B))
            (: quoted (-> Atom Atom Bool))
            (: f (-> A Bool))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // Unevaluated arguments are data: their variables' uses do not meet.
        assert!(valid("(quoted (needA $x) (needB $x))"));
        assert!(valid("(quoted ($p $x $y) ($p $y))"));
        assert!(valid("(= (f $x) (quoted ($x $x) ($x)))"));
    }

    #[test]
    fn a_free_variable_in_a_checked_value_is_unknown() {
        // At run time a free variable is unknown data: comparing it with a
        // term which contains it is not a type error, as it is statically.
        let metta = Metta::new(Some(EnvBuilder::test_env()));
        let result = metta.run(SExprParser::new("
            (: f (-> A B C))
            (: g (-> C D))
            !(if (== $x ($x $y)) yes no)
            !(get-type (== $x ($x $y)))
            !(g (f $z $z))
        "));
        assert_eq!(result, Ok(vec![vec![sym!("no")], vec![], vec![expr!("g" ("f" z z))]]));
    }

    #[test]
    fn a_meta_type_parameter_leaves_a_variable_unchecked() {
        // A meta-type is a kind of atom, which a pattern variable has only
        // once it is bound: its use does not refute the variable's type.
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat)
            (: needNat (-> Nat Nat))
            (: takes-expression (-> Expression Nat))
            (: takes-grounded (-> Grounded Nat))
            (: f (-> Nat Nat))
            (: g (-> Nat Nat))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        assert!(valid("(= (f $x) (takes-expression $x))"));
        assert!(valid("(= (g $x) (needNat (takes-grounded $x)))"));
        // An argument which is not a variable keeps its kind check.
        assert!(!valid("(takes-expression Z)"));
    }

    #[test]
    fn an_equation_error_names_the_conflicting_variable_type() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat) (: S (-> Nat Nat))
            (: Equal (-> $t $t Type))
            (: Refl (-> (: $x $t) (Equal $x $x)))
            (: cong-S (-> (Equal $a $b) (Equal (S $a) (S $b))))
        ");
        // The declaration lets `$a` have any type, and the body needs `Nat`.
        let types = get_atom_types(&space, &atom("(= (cong-S (Refl $a)) (Refl (S $a)))"));
        assert_eq!(types.len(), 1);
        let error = types[0].clone().into_error_unchecked();
        let reason = &TryInto::<&ExpressionAtom>::try_into(&error).unwrap().children()[2];
        let [_, _, in_pattern, in_body] = TryInto::<&ExpressionAtom>::try_into(reason).unwrap().children() else { panic!() };
        assert!(matches!(in_pattern, Atom::Variable(_)));
        assert_eq!(in_body, &sym!("Nat"));
    }

    #[test]
    fn an_equation_error_shows_the_type_its_body_computes() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat)
            (: should-be-invalid (-> (-> Nat Nat) ((-> Nat Nat) Nat)))
        ");
        // The pattern gives `$f` the type `(-> Nat Nat)`, so the body
        // computes a `Nat`, the type the error shows.
        let reasons: Vec<Atom> = get_atom_types(&space, &atom("(= (should-be-invalid $f) ($f Z))"))
            .into_iter().filter(|typ| typ.is_error())
            .map(|typ| {
                let error = typ.into_error_unchecked();
                TryInto::<&ExpressionAtom>::try_into(&error).unwrap().children()[2].clone()
            })
            .collect();
        assert!(reasons.contains(&atom("(BadArgType 2 ((-> Nat Nat) Nat) Nat)")), "{:?}", reasons);
    }

    #[test]
    fn a_head_typed_by_a_dependent_alias_applies_and_runs() {
        let metta = Metta::new(Some(EnvBuilder::test_env()));
        let result = metta.run(SExprParser::new("
            !(pragma! type-check auto)
            (: Nat Type) (: Z Nat)
            (: Equal (-> Nat Nat Type))
            (: Refl (-> (: $x Nat) (Equal $x $x)))
            (= (DepEndo $t) (-> (: $x $t) (Equal $x $x)))
            (: dep-refl (DepEndo Nat))
            (= (dep-refl $x) (Refl $x))
            !(get-type (dep-refl Z))
            !(dep-refl Z)
        "));
        assert_eq!(result, Ok(vec![vec![Atom::expr([])], vec![expr!("Equal" "Z" "Z")], vec![expr!("Refl" "Z")]]));
    }

    #[test]
    fn a_head_applies_by_its_type_up_to_conversion() {
        let space = metta_space("
            (: Z Nat) (: S (-> Nat Nat))
            (= (Endo $t) (-> $t $t))
            (: succ (Endo Nat))
            (: wrapped (Box Nat))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        assert_eq!(types("(succ Z)"), vec![typ_app!(Nat)]);
        assert!(types("(succ succ)").iter().all(AtomType::is_error));
        // A type which does not convert to an arrow keeps its tuple reading.
        assert_eq!(types("(wrapped Z)"), vec![typ!(((Box Nat) Nat))]);
    }

    #[test]
    fn failed_tuple_context_keeps_other_typings_available() {
        let space = metta_space("
            (: needNat (-> Nat Nat))
            (: needBool (-> Bool Nat))
            (: either (-> Bool Nat))
            (: either (-> Nat Nat))
            (: ((needNat $p) (needBool $p)) Annotated)
            (: pick (-> Nat Marker))
            (: pick (-> Bool (-> Nat Done)))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        assert_eq!(types("((needNat $x) (either $x))"), vec![typ!((Nat Nat))]);
        assert_eq!(types("((needNat $x) (needBool $x))"), vec![typ!(Annotated)]);
        assert_eq!(types("((pick $x) (needBool $x))"), vec![typ_app!(Done)]);
    }

    #[test]
    fn let_types_its_pattern_by_its_value() {
        let space = metta_space("
            (: A Type) (: B Type)
            (: a A)
            (: needA (-> A B))
            (: needB (-> B B))
        ");
        // The pattern has the value's type, and the let has the body's type.
        assert_eq!(get_atom_types(&space, &atom("(let $x a (needA $x))")), vec![typ_app!(B)]);
        assert!(get_atom_types(&space, &atom("(let $x a (needB $x))")).iter().all(AtomType::is_error));
        assert_eq!(get_atom_types(&space, &atom("(let* (($x a) ($y (needA $x))) (needB $y))")), vec![typ_app!(B)]);
        assert!(get_atom_types(&space, &atom("(let* (($x a) ($y (needA $x))) (needA $y))")).iter().all(AtomType::is_error));

        // A meta-typed value fits a pattern of its kind, whose variables are unknown.
        let space = metta_space("
            (: A Type) (: B Type)
            (: a A)
            (: needA (-> A B))
            (: parts (-> A Expression))
            (: name (-> A Symbol))
        ");
        assert_eq!(get_atom_types(&space, &atom("(let ($u $v) (parts a) (needA $u))")), vec![typ_app!(B)]);
        assert!(get_atom_types(&space, &atom("(let ($u $v) (name a) (needA $u))")).iter().all(AtomType::is_error));
        assert_eq!(get_atom_types(&space, &atom("(let ($u $v) (parts a) $u)")).iter()
            .map(|typ| typ.as_atom().clone()).collect::<Vec<_>>(), vec![ATOM_TYPE_UNDEFINED]);
    }

    #[test]
    fn tuples_type_their_variables() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: A Type) (: B Type)
            (: a A) (: b B)
            (: needA (-> A B))
            (: needB (-> B B))
            (: swap (-> ($a $b) ($b $a)))
            (: (@kind function) DocKindFunction)
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // A declared row types an expression only when the expression is an instance of it.
        assert!(!get_atom_types(&space, &atom("($u $v)")).contains(&typ!(DocKindFunction)));
        // A tuple of variables has the tuple of their types, refined by their uses.
        assert_eq!(get_atom_types(&space, &atom("((needA $x) $x)")), vec![typ!((B A))]);
        assert!(valid("(swap ($x $y))"));
        assert!(valid("(= (swap ($x $y)) ($y $x))"));
        assert!(!valid("(= (swap ($x $y)) ($x $y))"));
        // A destructuring let types the pattern's parts by the value's.
        assert_eq!(get_atom_types(&space, &atom("(let ($u $v) (a b) (needA $u))")), vec![typ_app!(B)]);
        assert!(!valid("(let ($u $v) (a b) (needB $u))"));
        // A row types an expression only as an instance: ($u $v) is not ($a $a).
        let space = metta_space("(: ($a $a) Same)");
        assert!(!get_atom_types(&space, &atom("($u $v)")).contains(&typ!(Same)));
        assert!(get_atom_types(&space, &atom("($u $u)")).contains(&typ!(Same)));
    }

    #[test]
    fn a_known_callable_head_cannot_type_an_application_as_a_tuple() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat)
            (: identity (-> Nat Nat))
            (: tag Data)
            (: use-fn (-> (-> Nat Nat) Nat))
            (: use-data (-> Data (Data Nat)))
            (: bad (-> (-> Nat Nat) ((-> Nat Nat) Nat)))
            (: bad-nested (-> (-> Nat Nat) (((-> Nat Nat) Nat) Nat)))
            (: demand-tuple (-> ((-> Nat Nat) Nat) (-> Nat Nat) Done))
            (: alias-id (Endo Nat))
            (= (Endo $t) (-> $t $t))
        ");
        let types = |text: &str| get_atom_types(&space, &atom(text));
        let valid = |text: &str| types(text).iter().any(AtomType::is_valid);
        assert!(valid("(= (use-fn $f) ($f Z))"));
        assert!(valid("(= (use-data $f) ($f Z))"));
        assert!(!valid("(= (bad $f) ($f Z))"));
        assert!(!valid("(= (bad-nested $f) (($f Z) Z))"));
        assert!(!valid("(demand-tuple ($f Z) $f)"));
        assert_eq!(types("(let $f identity ($f Z))"), vec![typ_app!(Nat)]);
        assert_eq!(types("(let $f alias-id ($f Z))"), vec![typ_app!(Nat)]);
        assert_eq!(types("(let $f tag ($f Z))"), vec![typ_app!((Data Nat))]);
    }

    #[test]
    fn a_tuple_supertype_does_not_make_its_head_callable() {
        let space = metta_space("
            (: Z Nat)
            (:< ((-> Nat Nat) Nat) Impossible)
            (:< ($head Nat) GeneralPair)
        ");
        let types = get_atom_types(&space, &atom("($f Z)"));
        assert!(!types.contains(&typ!(Impossible)));
        assert!(types.contains(&typ!(GeneralPair)));
    }

    #[test]
    fn let_is_dependent() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Nat Type) (: Z Nat) (: S (-> Nat Nat))
            (: A Type) (: B Type) (: a A) (: b B)
            (: Refl (-> (: $x $a) (Equal $x $x)))
            (: dep (-> (: $x Nat) (Equal $x $x)))
        ");
        let valid = |text: &str| get_atom_types(&space, &atom(text)).iter().any(AtomType::is_valid);
        // A variable pattern stands for the value in the let's type.
        assert_eq!(get_atom_types(&space, &atom("(let $x Z (Refl $x))")), vec![typ_app!((Equal Z Z))]);
        // Another pattern's variables are unknown in it.
        assert_eq!(get_atom_types(&space, &atom("(let ($u $v) (a b) (Refl $u))")),
            vec![typ_app!((Equal %Undefined% %Undefined%))]);
        // So a let does not let an equation's body escape its declaration.
        assert!(valid("(= (dep $n) (let $m $n (Refl $m)))"));
        assert!(!valid("(= (dep $n) (let $m Z (Refl $m)))"));
    }

    #[test]
    fn get_atom_types_function_call_meta_types() {
        let space = metta_space("
            (: f_atom (-> Atom D))
            (: f_expr (-> Expression D))
            (: f_var (-> Variable D))
            (: f_sym (-> Symbol D))
            (: f_gnd (-> Grounded D))
            (: b B)
        ");
        assert_eq!(get_atom_types(&space, &metta!((f_atom b))), vec![typ_app!(D)]);
        assert_eq!(get_atom_types(&space, &metta!((f_sym b))), vec![typ_app!(D)]);
        assert_eq!(get_atom_types(&space, &metta!((f_expr b))), vec![typ_err!((-> Expression D) , (Error (f_expr b) (BadArgType 1 Expression B)))]);
        assert_eq!(get_atom_types(&space, &metta!((f_var b))), vec![typ_err!((-> Variable D) , (Error (f_var b) (BadArgType 1 Variable B)))]);
        assert_eq!(get_atom_types(&space, &metta!((f_gnd b))), vec![typ_err!((-> Grounded D) , (Error (f_gnd b) (BadArgType 1 Grounded B)))]);

        assert_eq!(get_atom_types(&space, &metta!((f_atom $b))), vec![typ_app!(D)]);
        //assert_eq!(get_atom_types(&space, &metta!((f_sym $b))), vec![]);
        //assert_eq!(get_atom_types(&space, &metta!((f_expr $b))), vec![]);
        assert_eq!(get_atom_types(&space, &metta!((f_var $b))), vec![typ_app!(D)]);
        //assert_eq!(get_atom_types(&space, &metta!((f_gnd $b))), vec![]);

        assert_eq!(get_atom_types(&space, &metta!((f_atom (b)))), vec![typ_app!(D)]);
        // Here and below: when interpreter cannot find a function type for
        // expression it evaluates it. Thus any argument expression without
        // a function type can potentially suit as a legal argument.
        assert_eq!(get_atom_types(&space, &metta!((f_sym (b)))), vec![typ_err!((-> Symbol D) , (Error (f_sym (b)) (BadArgType 1 Symbol (B))))]);
        assert_eq!(get_atom_types(&space, &metta!((f_expr (b)))), vec![typ_app!(D)]);
        assert_eq!(get_atom_types(&space, &metta!((f_var (b)))), vec![typ_err!((-> Variable D) , (Error (f_var (b)) (BadArgType 1 Variable (B))))]);
        assert_eq!(get_atom_types(&space, &metta!((f_gnd (b)))), vec![typ_err!((-> Grounded D) , (Error (f_gnd (b)) (BadArgType 1 Grounded (B))))]);

        assert_eq!(get_atom_types(&space, &metta!((f_atom 1))), vec![typ_app!(D)]);
        assert_eq!(get_atom_types(&space, &metta!((f_sym 1))), vec![typ_err!((-> Symbol D) , (Error (f_sym 1) (BadArgType 1 Symbol Number)))]);
        assert_eq!(get_atom_types(&space, &metta!((f_expr 1))), vec![typ_err!((-> Expression D) , (Error (f_expr 1) (BadArgType 1 Expression Number)))]);
        assert_eq!(get_atom_types(&space, &metta!((f_var 1))), vec![typ_err!((-> Variable D) , (Error (f_var 1) (BadArgType 1 Variable Number)))]);
        assert_eq!(get_atom_types(&space, &metta!((f_gnd 1))), vec![typ_app!(D)]);
    }

    #[test]
    fn get_atom_types_function_call_incorrect_arguments() {
        let space = metta_space("
            (: a (-> C D))
            (: b B)
        ");
        assert_eq!(get_atom_types(&space, &atom("(a b)")), vec![typ_err!((-> C D), (Error (a b) (BadArgType 1 C B)))]);
    }

    #[test]
    fn bad_argument_type_applies_previous_parameter_bindings() {
        let space = metta_space("
            (: same (-> $t $t Bool))
            (: Cons (-> $a (List $a) (List $a)))
            (: SL (List String))
        ");
        for (call, expected_error) in [
            ("(same 1 True)", "(Error (same 1 True) (BadArgType 2 Number Bool))"),
            ("(Cons 2 SL)", "(Error (Cons 2 SL) (BadArgType 2 (List Number) (List String)))"),
        ] {
            let errors: Vec<_> = get_atom_types(&space, &atom(call)).into_iter()
                .map(AtomType::into_atom_or_error).collect();
            assert_eq!(errors, vec![Err(atom(expected_error))]);
        }
        assert_eq!(get_atom_types(&space, &atom("(same 1 2)")), vec![typ_app!(Bool)]);
    }

    #[test]
    fn get_atom_types_badly_typed_argument_does_not_match_type_variable() {
        let space = metta_space("
            (: a (-> C D))
            (: b B)
            (: f (-> $t E))
            (: g (-> %Undefined% E))
            (: h (-> Atom E))
            (: expr (-> Expression E))
            (: sym (-> Symbol E))
            (: higher (-> (-> C D) E))
            (: u U)
        ");
        let inner_error = typ_err!((-> C D), (Error (a b) (BadArgType 1 C B)));
        // a badly typed argument is not an argument of unknown type
        assert_eq!(get_atom_types(&space, &atom("(f (a b))")), vec![inner_error.clone()]);
        assert_eq!(get_atom_types(&space, &atom("(f (f (a b)))")), vec![inner_error.clone()]);
        assert!(!validate_atom(&space, &atom("(f (a b))")));
        assert!(!check_type(&space, &atom("(f (a b))"), &atom("E")));
        // a concrete arrow must not match the failing function's type either
        assert_eq!(get_atom_types(&space, &atom("(higher (a b))")), vec![inner_error.clone()]);
        assert_eq!(get_atom_types(&space, &atom("(higher a)")), vec![typ_app!(E)]);
        // a parameter of type %Undefined% is not checked
        assert_eq!(get_atom_types(&space, &atom("(g (a b))")), vec![typ_app!(E)]);
        // matching meta-types take the argument without evaluating it
        assert_eq!(get_atom_types(&space, &atom("(h (a b))")), vec![typ_app!(E)]);
        assert_eq!(get_atom_types(&space, &atom("(expr (a b))")), vec![typ_app!(E)]);
        assert_eq!(get_atom_types(&space, &atom("(sym (a b))")), vec![inner_error]);
        // arguments without type information still match
        assert_eq!(get_atom_types(&space, &atom("(f c)")), vec![typ_app!(E)]);
        assert_eq!(get_atom_types(&space, &atom("(f $x)")), vec![typ_app!(E)]);
        assert_eq!(get_atom_types(&space, &atom("(f u)")), vec![typ_app!(E)]);
    }

    #[test]
    fn get_atom_types_mixed_argument_types_use_only_valid_alternatives() {
        let space = metta_space("
            (: a (-> B C))
            (: a (-> D E))
            (: a (-> B F))
            (: b B)
            (: id (-> $t $t))
            (: f (-> $t R))
            (: higher (-> (-> D E) R))
            (: same (-> $t $t $t))
            (: c C)
        ");
        assert_eq_no_order!(get_atom_types(&space, &atom("(a b)")), vec![
            typ_app!(C), typ_app!(F),
            typ_err!((-> D E), (Error (a b) (BadArgType 1 D B))),
        ]);
        assert_eq_no_order!(get_atom_types(&space, &atom("(id (a b))")),
            vec![typ_app!(C), typ_app!(F)]);
        // distinct valid alternatives retain their multiplicity
        assert_eq!(get_atom_types(&space, &atom("(f (a b))")),
            vec![typ_app!(R), typ_app!(R)]);
        assert_eq_no_order!(get_atom_types(&space, &atom("(higher (a b))")), vec![
            typ_err!((-> (-> D E) R), (Error (higher (a b)) (BadArgType 1 (-> D E) C))),
            typ_err!((-> (-> D E) R), (Error (higher (a b)) (BadArgType 1 (-> D E) F))),
        ]);
        // bindings from earlier or later arguments still constrain the choice
        assert_eq!(get_atom_types(&space, &atom("(same c (a b))")), vec![typ_app!(C)]);
        let types = get_atom_types(&space, &atom("(same (a b) c)"));
        assert_eq!(types.into_iter().filter(AtomType::is_valid).collect::<Vec<_>>(),
            vec![typ_app!(C)]);
    }

    #[test]
    fn get_atom_types_function_call_parameterized_types() {
        let space = metta_space("
            (: = (-> $t $t Type))
            (: Some (-> $p Type))
            (: foo (-> (Some P)))
            (: bar (-> $p (Some $p)))
            (: p X)
            (: p P)
        ");
        assert_eq!(get_atom_types(&space, &atom("(= (foo) (bar p))")),
            vec![typ_app!(Type)]);
    }

    #[test]
    fn check_type_parameterized_type_no_variable_bindings() {
        let space = metta_space("
            (: Pair (-> $a $b Type))
            (: A (Pair $c $d))
        ");

        assert!(check_type(&space, &atom("A"), &atom("(Pair $e $f)")));
        assert!(check_type(&space, &atom("A"), &atom("(Pair $f $f)")));
    }

    #[test]
    fn check_type_dependent_type_symbol_param() {
        let space = metta_space("
            (: === (-> $a $a Type))
            (: Refl (-> $x (=== $x $x)))

            (: TermSym A)
        ");

        assert!(check_type(&space, &atom("(Refl TermSym)"), &atom("(=== A A)")));
        assert!(!check_type(&space, &atom("(Refl TermSym)"), &atom("(=== A B)")));
        assert!(!check_type(&space, &atom("(Refl TermSym)"), &atom("(=== 42 A)")));
        assert!(!check_type(&space, &atom("(Refl TermSym)"), &atom("(=== A 42)")));
        assert!(check_type(&space, &atom("(Refl TermSym)"), &atom("(=== $a A)")));
        assert!(check_type(&space, &atom("(Refl TermSym)"), &atom("(=== A $a)")));
        assert!(check_type(&space, &atom("(Refl TermSym)"), &atom("(=== $a $a)")));
        assert!(check_type(&space, &atom("(Refl TermSym)"), &atom("(=== $a $b)")));
    }

    #[test]
    fn check_type_dependent_type_grounded_param() {
        let space = metta_space("
            (: === (-> $a $a Type))
            (: Refl (-> $x (=== $x $x)))

            (: TermGnd 42)
        ");

        assert!(check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== 42 42)")));
        assert!(!check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== 42 24)")));
        assert!(!check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== 42 A)")));
        assert!(!check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== A 42)")));
        assert!(check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== $a 42)")));
        assert!(check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== 42 $a)")));
        assert!(check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== $a $a)")));
        assert!(check_type(&space, &atom("(Refl TermGnd)"), &atom("(=== $a $b)")));
    }

    #[test]
    fn check_type_accept_meta_type() {
        let type_r = &atom("R");
        let space = metta_space("
            (: R Type)
            (: A Type)
            (: B Type)
            (: a A)
            (: b B)

            (: aF (-> A R))
            (: atomF (-> Atom R))
            (: exprF (-> Expression R))
            (: gndF (-> Grounded R))
            (: symF (-> Symbol R))
            (: varF (-> Variable R))
        ");

        assert!(check_type(&space, &atom("(aF a)"), type_r));
        assert!(!check_type(&space, &atom("(aF b)"), type_r));
        // TODO: (aF b) is incorrectly typed, but it is an Atom and check_type
        // returns True
        assert!(check_type(&space, &atom("(aF b)"), &ATOM_TYPE_ATOM));
        assert!(check_type(&space, &atom("(aF b)"), &ATOM_TYPE_EXPRESSION));
        assert!(!check_type(&space, &atom("(aF b)"), &ATOM_TYPE_SYMBOL));

        assert!(check_type(&space, &atom("(atomF a)"), type_r));
        assert!(check_type(&space, &atom("(atomF ())"), type_r));
        assert!(check_type(&space, &atom("(exprF ())"), type_r));
        assert!(!check_type(&space, &atom("(exprF a)"), type_r));
        assert!(check_type(&space, &atom("(gndF 1)"), type_r));
        assert!(!check_type(&space, &atom("(gndF a)"), type_r));
        assert!(check_type(&space, &atom("(symF a)"), type_r));
        assert!(!check_type(&space, &atom("(symF 1)"), type_r));
        assert!(check_type(&space, &atom("(varF $a)"), type_r));
        assert!(!check_type(&space, &atom("(varF a)"), type_r));
    }

    #[test]
    fn check_type_return_meta_type() {
        let type_r = &atom("R");
        let space = metta_space("
            (: R Type)
            (: A Type)
            (: B Type)
            (: a A)
            (: b B)

            (: atomR (-> A Atom))
            (: exprR (-> A Expression))
            (: gndR (-> A Grounded))
            (: symR (-> A Symbol))
            (: varR (-> A Variable))

            (: atomF (-> Atom R))
            (: exprF (-> Expression R))
            (: gndF (-> Grounded R))
            (: symF (-> Symbol R))
            (: varF (-> Variable R))
        ");

        assert!(check_type(&space, &atom("(atomF (atomR a))"), type_r));
        assert!(check_type(&space, &atom("(atomF (exprR a))"), type_r));
        assert!(check_type(&space, &atom("(atomF (gndR a))"), type_r));
        assert!(check_type(&space, &atom("(atomF (symR a))"), type_r));
        assert!(check_type(&space, &atom("(atomF (varR a))"), type_r));

        assert!(check_type(&space, &atom("(exprF (exprR a))"), type_r));
        // TODO: it is incorrectly typed, but (atomR a) is an Expression and
        // check_type returns True
        assert!(check_type(&space, &atom("(exprF (atomR a))"), type_r));

        assert!(check_type(&space, &atom("(gndF (gndR a))"), type_r));
        assert!(!check_type(&space, &atom("(gndF (atomR a))"), type_r));
        assert!(check_type(&space, &atom("(symF (symR a))"), type_r));
        assert!(!check_type(&space, &atom("(symF (atomR a))"), type_r));
        assert!(check_type(&space, &atom("(varF (varR a))"), type_r));
        assert!(!check_type(&space, &atom("(varF (atomR a))"), type_r));
    }

    #[test]
    fn validate_atom_accept_meta_type() {
        let space = metta_space("
            (: R Type)
            (: A Type)
            (: B Type)
            (: a A)
            (: b B)

            (: aF (-> A R))
            (: atomF (-> Atom R))
            (: exprF (-> Expression R))
            (: gndF (-> Grounded R))
            (: symF (-> Symbol R))
            (: varF (-> Variable R))
        ");

        assert!(validate_atom(&space, &atom("(aF a)")));
        assert!(!validate_atom(&space, &atom("(aF b)")));

        assert!(validate_atom(&space, &atom("(atomF a)")));
        assert!(validate_atom(&space, &atom("(atomF ())")));
        assert!(validate_atom(&space, &atom("(exprF ())")));
        assert!(!validate_atom(&space, &atom("(exprF a)")));
        assert!(validate_atom(&space, &atom("(gndF 1)")));
        assert!(!validate_atom(&space, &atom("(gndF a)")));
        assert!(validate_atom(&space, &atom("(symF a)")));
        assert!(!validate_atom(&space, &atom("(symF 1)")));
        assert!(validate_atom(&space, &atom("(varF $a)")));
        assert!(!validate_atom(&space, &atom("(varF a)")));
    }

    #[test]
    fn validate_atom_return_meta_type() {
        let space = metta_space("
            (: R Type)
            (: A Type)
            (: B Type)
            (: a A)
            (: b B)

            (: atomR (-> A Atom))
            (: exprR (-> A Expression))
            (: gndR (-> A Grounded))
            (: symR (-> A Symbol))
            (: varR (-> A Variable))

            (: atomF (-> Atom R))
            (: exprF (-> Expression R))
            (: gndF (-> Grounded R))
            (: symF (-> Symbol R))
            (: varF (-> Variable R))
        ");

        assert!(validate_atom(&space, &atom("(atomF (atomR a))")));
        assert!(validate_atom(&space, &atom("(atomF (exprR a))")));
        assert!(validate_atom(&space, &atom("(atomF (gndR a))")));
        assert!(validate_atom(&space, &atom("(atomF (symR a))")));
        assert!(validate_atom(&space, &atom("(atomF (varR a))")));

        assert!(validate_atom(&space, &atom("(exprF (exprR a))")));
        // TODO: (exprF (atomR a)) is incorrectly typed, but (atomR a)
        // is an Expression and validate_atom returns True
        assert!(validate_atom(&space, &atom("(exprF (atomR a))")));

        assert!(validate_atom(&space, &atom("(gndF (gndR a))")));
        assert!(!validate_atom(&space, &atom("(gndF (atomR a))")));
        assert!(validate_atom(&space, &atom("(symF (symR a))")));
        assert!(!validate_atom(&space, &atom("(symF (atomR a))")));
        assert!(validate_atom(&space, &atom("(varF (varR a))")));
        assert!(!validate_atom(&space, &atom("(varF (atomR a))")));
    }

    #[test]
    fn match_reducted_types_undefined_inside_type() {
        let matched: Vec<Bindings> = match_reducted_types(&atom("(List %Undefined%)"), &atom("(List A)")).collect();
        assert_eq!(matched, vec![Bindings::new()]);
        let matched: Vec<Bindings> = match_reducted_types(&atom("(-> %Undefined% %Undefined%)"), &atom("(-> A B)")).collect();
        assert_eq!(matched, vec![Bindings::new()]);
        let matched: Vec<Bindings> = match_reducted_types(&atom("(-> Atom Atom)"), &atom("(-> A A)")).collect();
        assert_eq!(matched, vec![]);
        let matched: Vec<Bindings> = match_reducted_types(&atom("(Pair %Undefined% %Undefined%)"), &atom("(Pair A B)")).collect();
        assert_eq!(matched, vec![Bindings::new()]);
    }

    #[test]
    fn match_reducted_types_undefined_does_not_bind_variable() {
        let matched: Vec<Bindings> = match_reducted_types(&atom("(Pair %Undefined% A)"), &atom("(Pair $a $a)")).collect();
        assert_eq!(matched, vec![bind!{ a: expr!("A") }]);
        let matched: Vec<Bindings> = match_reducted_types(&atom("(Pair A %Undefined%)"), &atom("(Pair $a $a)")).collect();
        assert_eq!(matched, vec![bind!{ a: expr!("A") }]);
    }

    #[test]
    fn undefined_inside_argument_type_is_independent_of_order() {
        let space = metta_space("
            (: Pair (-> Type Type Type))
            (: pu (Pair %Undefined% N))
            (: up (Pair N %Undefined%))
            (: n N)
            (: s S)
            (: same (-> (Pair $a $a) $a R))
            (: first (-> (Pair $a $a) $a))
        ");
        assert!(validate_atom(&space, &atom("(same pu n)")));
        assert!(validate_atom(&space, &atom("(same up n)")));
        assert!(!validate_atom(&space, &atom("(same pu s)")));
        assert!(!validate_atom(&space, &atom("(same up s)")));
        assert_eq!(get_atom_types(&space, &atom("(first pu)")), vec![AtomType::application(atom("N"))]);
        assert_eq!(get_atom_types(&space, &atom("(first up)")), vec![AtomType::application(atom("N"))]);
    }

    #[test]
    fn unresolved_undefined_inside_type_is_a_type_variable() {
        let space = metta_space("
            (: List (-> Type Type))
            (: x (List %Undefined%))
            (: id (-> $a $a))
        ");
        let types = get_atom_types(&space, &atom("(id x)"));
        assert_eq!(types.len(), 1);
        assert!(atoms_are_equivalent(types[0].as_atom(), &atom("(List $element)")));
    }

    #[test]
    fn unresolved_unknown_keeps_sharing_in_result_types() {
        let space = metta_space("
            (: x (List %Undefined%))
            (: dup (-> $a (Pair $a $a)))
        ");
        let types = get_atom_types(&space, &atom("(dup x)"));
        assert_eq!(types.len(), 1);
        assert!(match_reducted_types(types[0].as_atom(),
            &atom("(Pair (List Number) (List String))")).next().is_none());
        assert!(match_reducted_types(types[0].as_atom(),
            &atom("(Pair (List Number) (List Number))")).next().is_some());
    }

    #[test]
    fn user_undefined_named_variable_is_not_rewritten() {
        let space = metta_space("(: named (-> Number (List $%Undefined%)))");
        let types = get_atom_types(&space, &atom("(named 1)"));
        let expected = atom("(List $user)");
        assert!(atoms_are_equivalent(types[0].as_atom(), &expected));
    }

    #[test]
    fn tuple_with_undefined_member() {
        let space = metta_space("(: F %Undefined%)");
        assert_eq!(get_atom_types_internal(&space, &atom("(F arg)")), vec![]);

        let gnd = GroundedAtomWithParameterizedType(ATOM_TYPE_UNDEFINED);
        assert_eq!(get_atom_types_internal(&space, &expr!({gnd} "a")), vec![]);
    }

    #[test]
    fn nested_let_keeps_the_type_of_a_variable_alias() {
        let space = metta_space("(: a A) (: need-a (-> A Result))");
        let term = atom("(let $y a (let $r (let $x $y $x) (need-a $r)))");
        let types = get_atom_types(&space, &term);
        assert_eq!(types.iter().map(AtomType::as_atom).collect::<Vec<_>>(), vec![&atom("Result")]);
    }

    #[test]
    fn repeated_dependent_index_keeps_its_pattern_scope() {
        let space = metta_space("
            (: = (-> $t $t %Undefined%))
            (: Z Nat)
            (: Equal (-> Nat Nat Type))
            (: Refl (-> (: $x Nat) (Equal $x $x)))
            (: trans (-> (Equal $a $b) (Equal $b $c) (Equal $a $c)))
        ");
        let valid = atom("(= (trans (Refl $a) (Refl $a)) (Refl $a))");
        let invalid = atom("(= (trans (Refl $a) (Refl $a)) (Refl Z))");
        for _ in 0..24 {
            assert!(validate_atom(&space, &valid));
            assert!(!validate_atom(&space, &invalid));
        }
    }
}
