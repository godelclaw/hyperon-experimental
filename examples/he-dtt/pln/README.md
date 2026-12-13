# PLN with truth values the type checker certifies

These two programs take PLN rules from [trueagi-io/chaining](https://github.com/trueagi-io/chaining/tree/45de84d76dcde57986a97c258b1a21104516aec9/experimental/pln/dependent-types) and make them dependently typed:

- every fact and rule is a type declaration;
- a general rule takes the individual it applies to as an argument;
- the truth value of a conclusion is part of the rule's type, so the type checker computes it;
- a small chainer finds the shape of a proof, and the type checker certifies it, truth value included.

```sh
cargo run --release --bin metta-repl -- examples/he-dtt/pln/cow-sees-rabbit.metta
cetta --lang he --profile he-dtt examples/he-dtt/pln/consistent-deduction.metta
```

## Does the cow see the rabbit?

[cow-sees-rabbit.metta](cow-sees-rabbit.metta) is the puzzle from the chaining repository. The cow is big. Every big animal chases the dog. If the cow chases the dog, then it sees the rabbit. Each fact has a truth value, and modus ponens computes the truth value of its conclusion:

```metta
(: big-animals-chase-dog
   (-> (: $x Animal) (≞ (→ (big $x) (chase $x dog)) (STV 0.99 0.99))))
(: modus-ponens (-> (≞ $a $atv) (≞ (→ $a $b) $abtv) (≞ $b (mp-tv $atv $abtv))))
```

The chainer finds the two-step proof and the type checker certifies its truth value:

```
(cow-sees-rabbit (modus-ponens (modus-ponens cow-is-big (big-animals-chase-dog cow)) cow-chasing-dog-sees-rabbit)
                 (certified (≞ (see cow rabbit) (STV 0.975859 0.99))))
```

| Claim | Verdict |
|---|---|
| that proof, with the truth value (0.975859, 0.99) | ✅ accepted |
| the same proof, claimed with certainty (1.0, 1.0) | ❌ rejected |
| the rule for every big animal applied to the rabbit, to conclude something about the cow | ❌ rejected |
| evidence that the rabbit is big, used for the cow | ❌ rejected |

The rabbit chases the dog twice over, as a stated fact (0.99, 0.99) and by the rule (0.9821, 0.99). The program shows both proofs with their certified truth values. Rust HE without dependent types cannot state the rule for every animal: its type names the animal it is applied to.

## Can a deduction use premises that contradict each other?

[consistent-deduction.metta](consistent-deduction.metta) uses PLN deduction: from P → Q and Q → R, conclude P → R, with a truth value computed from all five premises. The formula assumes the premises are consistent: the strength of P → Q must be possible given the strengths of P and Q. The chaining repository's formula answers "no information" when they are not. Here consistency is a premise the type checker computes:

```metta
(: deduction
   (-> (≞ $p $ptv) (≞ $q $qtv) (≞ $r $rtv) (≞ (→ $p $q) $pqtv) (≞ (→ $q $r) $qrtv)
       (IsTrue (consistent $ptv $qtv $rtv $pqtv $qrtv))
       (≞ (→ $p $r) (deduction-tv $ptv $qtv $rtv $pqtv $qrtv))))
```

Only `(IsTrue True)` has evidence, so a deduction from inconsistent premises has no type.

| Chain | Rust HE without dependent types | With dependent types |
|---|---|---|
| P → Q → R, from the chaining repository's deduction test | ❌ rejected: it cannot compute the condition | ✅ accepted, certified (0.8, 0.1), the value that test expects |
| X → Y → Z, where X → Y has strength 0.1 although X has 0.9 and Y 0.95 | ❌ rejected | ❌ rejected: the condition computes to False |

Without dependent types, both chains are rejected alike. With them, exactly the consistent one is accepted.

## Can type checking prevent wasted proof search?

[steered-search.metta](steered-search.metta) asks the type checker at different times during the same search. Four paths lead from Start through North, South, East or West to Hub, and three final links lead from Hub to Goal. Only the North path's first link is possible, given the strengths it joins, and two of the three final links are. The search uses the deduction rule above in both runs:

| Strategy | Candidates built | Type checks | Certified proofs |
|---|---:|---:|---:|
| check each complete proof | 16 | 12 | 2 |
| check each deduction as it is built | 7 | 7 | 2 |

Both certify the same two proofs, with truth values (0.75, 0.6) and (0.78125, 0.8). When every link is possible, checking during the search costs a little more (16 checks against 12): the gain comes from dropping an impossible prefix before it multiplies.

These examples trust the declared facts and rules and the type checker. They check that a conclusion and its truth value follow from those; they cannot check whether an observation is true. HE does not check termination or coverage.
