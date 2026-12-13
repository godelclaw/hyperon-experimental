# Dependent types in MeTTa: examples

These programs use the dependent type checker of [PR #1148](https://github.com/trueagi-io/hyperon-experimental/pull/1148). Each one stands alone and labels its answers, so its output reads without the source. Each also runs unchanged on [CeTTa](https://github.com/godelclaw/CeTTa/tree/509520a363dcdcaf63f46201d3f5fec6e16f4998) with `cetta --lang he --profile he-dtt FILE`.

From a checkout of this branch, after the [Rust build prerequisites](../../README.md):

```sh
cargo run --release --bin metta-repl -- examples/he-dtt/power-set.metta
```

## Reasoning the type checker certifies

- **[PLN with certified truth values](pln/README.md).** PLN rules from trueagi-io/chaining, made dependently typed.
  - *Does the cow see the rabbit?* A small chainer finds a two-step proof. The type checker certifies its truth value, (0.975859, 0.99), and rejects the same proof claimed with certainty.
  - *Can a deduction use premises that contradict each other?* Consistency is a premise the type checker computes. The consistent chain is accepted with the truth value the chaining repository's own test expects; an impossible one has no type.
  - *Can type checking prevent wasted proof search?* Checking each deduction as the search builds it finds the same two proofs after building 7 candidates instead of 16.
- **[A theorem library, every proof checked](library/README.md).** *Can search use a theorem before it has earned it?* Nil Geisweiller's curried chainer proves 12 set-theory statements, each from earlier lemmas only. The type checker certifies every proof and rejects 8 planted mistakes.

## Three small examples

### 1. Can a proof about one set pass as a proof about every set?

[power-set.metta](power-set.metta) proves that the empty set belongs to the power set of every set X. It assumes two lemmas:

- `power-intro`: if Y is a subset of X, then Y belongs to the power set of X.
- `empty-subset`: the empty set is a subset of every set.

A four-line search, which knows neither lemma by name, finds the proof:

```metta
(power-intro $x EmptySet (empty-subset $x))
```

This is the term Megalodon's library uses for the same theorem, [`fun X => PowerI X Empty (Subq_Empty X)`](https://github.com/ai4reason/Megalodon/blob/b3d6959865d4a3b89041425df71b0713052cf7fa/examples/form100/100thms_12.mg#L104-L114). The lemmas are 44 and 45 of [AI Mathematician's MeTTa port](https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/bc/lib_0.metta#L73-L78).

HE's type checker then judges four proposed proofs:

| Proposed proof | Verdict |
|---|---|
| the found proof, for every set X | ✅ accepted |
| the same proof written for a set A, as a proof about A | ✅ accepted |
| that proof about A, offered as the proof for every X | ❌ rejected |
| a proof about A that uses evidence about a different set B | ❌ rejected |

```
[(found-proof (power-intro $x EmptySet (empty-subset $x)))]
[(proof-for-every-X accepted)]
[(proof-for-A accepted)]
[(proof-about-A-offered-for-every-X rejected)]
[(evidence-about-B-in-a-proof-about-A rejected)]
[(Error (power-intro A EmptySet (empty-subset B)) (BadArgType 3 (Subset EmptySet A) (Subset EmptySet B)))]
```

The last line is HE's own error for the fourth attempt: argument 3 has to prove that the empty set is a subset of A, but it proves that it is a subset of B.

The search could be wrong; the type checker would catch it. What is trusted here is the type checker and the two assumed lemmas. The proof is not recursive, and HE does not check termination or coverage in general.

### 2. Three runners, two times: can a runner silently disappear?

[vectors.metta](vectors.metta) gives each vector its length in its type. `append` promises that the length of its result is the sum of the lengths, and `results` pairs names with times only when there are as many of each:

```metta
(: append (-> (Vec $a $n) (Vec $a $m) (Vec $a (plus $n $m))))
(: results (-> (Vec String $n) (Vec Number $n) (Vec Time $n)))
```

| Program | Verdict |
|---|---|
| append two names and one more, and pair the three with three times | ✅ three results |
| the same three names with only two times | ❌ rejected |
| the first element of a one-element vector | ✅ `"Iris"` |
| the first element of a vector built from two empty ones | ❌ rejected |
| a definition of `append` that drops the first element | ❌ rejected: it breaks the promised length |

```
[()]
[(Vec String (S (S (S Z))))]
[(Cons (Finish "Iris" 11) (Cons (Finish "Jo" 12) (Cons (Finish "Kai" 13) Nil)))]
[missing-time-rejected]
["Iris"]
[empty-head-rejected]
[dropped-runner-rejected]
```

The first line is the answer of `pragma!`. The second is the inferred type of the appended names: length three.

### 3. One renderer, two layouts: the layout decides the argument types

[format.metta](format.metta) computes, from a layout, both the text template and the types of the values that fill it:

```metta
(: render (-> (: $layout Layout) (Fields $layout) String))
```

| Program | Verdict |
|---|---|
| the result card with a name and a number | ✅ `"Iris finished in 11 s"` |
| the stopwatch with a number and a name | ✅ `"11 s - Iris"` |
| the stopwatch with the result card's values, name first | ❌ rejected |
| the result card without the time | ❌ rejected |
| the result card with the time written as the string `"11"` | ❌ rejected |

```
[()]
[(String Number)]
["{} finished in {} s"]
["Iris finished in 11 s"]
[(Number String)]
["{} s - {}"]
["11 s - Iris"]
[wrong-order-rejected]
[missing-time-rejected]
[quoted-time-rejected]
```
