# Can search use a theorem before it has earned it?

[Run the program](checked-search.metta) · [See the answers](checked-search.expected)

From the repository root, run either command in a fresh session.

```sh
cargo run --release --bin metta-repl -- examples/he-dtt/library/checked-search.metta
cetta --lang he --profile he-dtt examples/he-dtt/library/checked-search.metta
```

The first six lines reject proposed shortcuts. The next one shows a proof that the empty set belongs to every power set.

```metta
(Empty-In-Power (found ((power-I $x Null) (empty-sub $x))) certified)
```

The search uses two earlier declarations. It applies the rule for power sets to X and the empty set. This leaves an obligation to show that the empty set is a subset of X. The other lemma supplies that evidence.

## What changes with dependent types?

[Nil Geisweiller’s curried chainer](https://github.com/trueagi-io/chaining/blob/45de84d76dcde57986a97c258b1a21104516aec9/dtl/backward/curried.metta) uses unification to assemble a term one argument at a time. Here the leaves also instantiate dependent parameters. The declarations in the same space serve two purposes. Search reads them as rules. HE uses them as types when it checks the proof that search actually returned.

For the proof above, replace only the second X with a different set. The evidence now proves the wrong subset relation. Replace both with A and the proof is good for A alone. Unification can also identify X with Y. The program checks that the parameters of a general goal stayed free and distinct.

HE has gradual types. A missing premise may fit a known type. For this fragment the program separately checks the availability of the head of each proof step and rejects unfilled proof arguments. It compares the inferred type to the exact goal. The intersection inclusion and the fact that one is natural enter the space only after the preceding proof check succeeds. Try removing the declaration of `inter-max`. Both intersection results disappear.

## Results in library order

These are twelve selected first-order presentations of [Megalodon statements](https://github.com/ai4reason/Megalodon/blob/b3d6959865d4a3b89041425df71b0713052cf7fa/examples/form100/100thms_12.mg) numbered as in [AI Mathematician’s MeTTa port](https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/bc/lib_order.metta). Binary union and intersection operate on two sets. Separation takes a property as a parameter. Earlier lemmas are assumed. The proof search can make up to two curried applications per path.

| Library entries | Claim | Checked proofs |
|---|---|---:|
| 46, 80 | The empty set and X belong to the power set of X | 2 |
| 117 | Binary union commutes | 1 |
| 139 | Separation gives a member of the power set | 1 |
| 153, 154 | One inclusion and commutativity of intersection | 2 |
| 161 | Set difference belongs to the power set | 1 |
| 170 | A successor differs from zero | 1 |
| 172, 174 | Zero belongs to one and one belongs to two | 2 |
| 178, 179 | One and two are natural numbers | 3 |

All 12 claims have proofs. The last has two, one starting at zero and the other using the newly available lemma about one. All eight planted mistakes are rejected. The output shows checked proofs and explicit negative controls. Search may also explore discarded alternatives.

On Rust main at `3f76dc46` the first attempted positive proof stops at the binder in `power-I`. The two-step search and checking work on [the dependent-types implementation](https://github.com/trueagi-io/hyperon-experimental/pull/1148). This small example trusts the supplied declarations, the search vocabulary and the HE checker. It does not check termination or coverage. AI Mathematician uses its own [MeTTa kernel](https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/metta/kernel.metta) for the full library.
