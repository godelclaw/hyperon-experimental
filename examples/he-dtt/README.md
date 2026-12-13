# Three examples of dependent types in MeTTa

Each program stands alone. To try one in the Rust REPL, open its source, click **Copy raw file** and paste it into a fresh `metta-repl` session built from this branch. To share the exact revision of a file, open it on GitHub and press `y`.

| Program | Try changing | Expected output |
|---|---|---|
| [A proof about the wrong set](power-set.metta) | Keep the goal about A and give evidence about B. | [Proof checks](power-set.expected) |
| [Three runners, two times](vectors.metta) | Remove a time or drop a runner from the implementation of append. | [Vector checks](vectors.expected) |
| [A layout chooses the types](format.metta) | Swap the name and the time, then quote the number. | [Format checks](format.expected) |

## Run from the repository root

These examples use the dependent type checker from [PR #1148](https://github.com/trueagi-io/hyperon-experimental/pull/1148). For a fresh checkout, follow the [Rust build prerequisites](../../README.md) and select the DTT branch.

```sh
git clone --branch dtt/dependent-types --single-branch https://github.com/godelclaw/hyperon-experimental.git
cd hyperon-experimental
```

```sh
cargo run --release --bin metta-repl -- examples/he-dtt/power-set.metta
cargo run --release --bin metta-repl -- examples/he-dtt/vectors.metta
cargo run --release --bin metta-repl -- examples/he-dtt/format.metta
```

If you saved one file and already have this branch’s REPL on your path, run it directly, for example `metta-repl power-set.metta`. The same files also run with [CeTTa experimental](https://github.com/godelclaw/CeTTa/tree/642890b38a0eb75ee2c504ef5d90adec07b59650) using `cetta --lang he --profile he-dtt power-set.metta`.

## 1. Which set did you prove it for?

```metta
(BadArgType 3 (Subset EmptySet A) (Subset EmptySet B))
```

This is the deliberate error in the last query. A and B are both sets. The third argument has to show that the empty set is a subset of **A**. A proof about B cannot do that.

Two nested matches search backwards from the goal and find this proof term.

```metta
(power-intro $x EmptySet (empty-subset $x))
```

It has the same structure as the body of [Megalodon’s proof](https://github.com/ai4reason/Megalodon/blob/b3d6959865d4a3b89041425df71b0713052cf7fa/examples/form100/100thms_12.mg#L104-L114) that the empty set belongs to every power set. We use lemmas 44 and 45 from [AI Mathematician’s MeTTa port](https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/bc/lib_0.metta#L73-L78) as assumptions to establish theorem 46.

Search can quietly bind `$x` to A. The example checks that the parameter is still a variable before asking HE to check the general equation. A proof specialized to A passes at A and fails when offered for every set. This example trusts the two declared lemmas and the type checker. Its proof is nonrecursive. HE does not check termination or coverage in general.

## 2. A length shared by three vectors

```metta
(: results (-> (Vec String $n) (Vec Number $n) (Vec Time $n)))
```

The same `$n` appears in all three types. Appending two names and one more computes a length of three. Pairing them with two times fails. The last query checks a proposed definition of append that loses the first element. HE catches the mistake in the definition itself.

## 3. One renderer, two argument orders

```metta
(: render (-> (: $layout Layout) (Fields $layout) String))
```

The first argument determines the second argument’s type. The result card expects `(String Number)` and prints `Iris finished in 11 s`. The stopwatch expects `(Number String)` and prints `11 s - Iris`. Reusing the first payload with the second layout fails even though both have two fields.

In the vector and format examples, `[()]` acknowledges that automatic checking was enabled. The examples use `case` to label queries for which `get-type` returns no type.

## More examples

The tutorial scripts cover [proofs by induction](../../python/tests/scripts/d6_proofs.metta), [indexed families](../../python/tests/scripts/d7_indexed_families.metta) and [proof search](../../python/tests/scripts/d8_proof_search.metta).
