# Verification record

The following results are from the original Lean 4.36.0 replay. The [module list](modules), [input hashes](SHA256SUMS) and [axiom inventory](AXIOMS.txt) identify the checked development. See the [current proof map](../papers/01-spectral-radii-in-every-degree/PROOF-AUDIT.md) for the revised manuscript.

## Kernel and axioms

The checked sources consist of 54 modules and 12,261 Lean lines. The [module inventory](modules) is in dependency order. The 1,740 theorem declarations include compiler-generated declarations, so this count does not measure independent results.

| Check | Outcome |
| --- | --- |
| Elaboration using Lean with warnings as errors | Passed for all modules |
| Per-module `leanchecker --verbose` against the imports | Passed for all modules |
| Combined `leanchecker --verbose --fresh Axioms` | Passed with exit status 0, including all imports |
| Transitive `Lean.collectAxioms` on every declaration from each local module | Only `propext`, `Classical.choice`, `Quot.sound` |
| Individual `#print axioms` on 24 selected statements | Each uses exactly those three axioms |
| Source and declaration checks for placeholders and extra assumptions | No `sorry`, `admit`, `sorryAx`, local axiom or native decision shortcut |

The run of `FRESH=1 ./verify.sh` ended with `replaying Axioms with --fresh` and status 0. A separate `./inspect.sh` run with the compiled local modules reproduced the file inventories, import closure, theorem counts and axiom output byte for byte. Both used the shared pinned Mathlib checkout. The archive omits build products. The initial dependency download on a separate machine was not part of this test.

The replay uses the Lean kernel shipped with the pinned toolchain. It checks proof terms, including imports in fresh mode. It does not provide a second implementation of the kernel. The axiom audit covers the transitive dependencies of all local declarations. No theorem about the paper's groups, norms, algorithms or Turing reductions is taken on trust. The names [`Criteria`](Interval.lean), [`Backend`](Backend.lean) and [`StrictRealization`](CodeMarking.lean) describe intermediate hypotheses. Their implementations are in [Relative](Relative.lean), [MachineSemantic](MachineSemantic.lean) and [Realization](Realization.lean).

[AXIOMS.txt](AXIOMS.txt) contains the module rows emitted by the checker and the named results. [SHA256SUMS](SHA256SUMS) identifies the Lean sources, replay scripts, inventories and pinned Lake files. See [the replay instructions](README.md#replay) for rebuilding the report. The historical draft, the written comparison with the literature, the later application at fixed girth and the finite tests are outside the Lean verification.

## External dependencies

The run used the Lean 4.36.0 Linux x86-64 release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All nine package checkouts were compared to [lake-manifest.json](lake-manifest.json). [mathlib-imports](mathlib-imports) gives the 35 direct Mathlib imports. [IMPORTS.txt](IMPORTS.txt) lists all 4,718 external modules loaded by importing the proofs, including 2,708 from Mathlib. The combined axiom checker also imports the Lean metaprogramming library. The pin includes tools and tactics even when a particular dependency supplies no theorem used in the final proof.

| Package | Git revision |
| --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| [plausible](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| [aesop](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| [Qq](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| [batteries](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| [Cli](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) | `50810f72af7618bee62fe9800dc26e806c188703` |

The essential library interfaces are counting-measure Hilbert spaces, normed operators and real limits, free and indexed product normal forms, HNN extensions, quotient groups and residual finiteness, the least common multiple bound, cardinal arithmetic, and primitive, partial and relative recursion in Mathlib. The proof uses no independent analytic or group-theoretic data download. There is no dependency on the earlier fixed-degree manuscripts or on the finite diagnostics.

## Exact finite diagnostics

[The earlier checker](../papers/01-spectral-radii-in-every-degree/experiments/all_degrees_check.py) enumerates all reduced paths on two generators for the three displayed length and cutting choices. It checks record routing, wreath multiplication, the interpolation cost, syllable cuts and the decoder. [The additional checker](adversarial.py) tests the alternative one-entry prefix construction, all partial injections on at most five points, dihedral endpoint markings through degree 32, the five rational slots and exact conjugation in finite regular actions.

```text
n,k,L (8, 2, 2) words, classes, shared classes, repeated pairs (8748, 4724, 2376, 7628)
n,k,L (9, 2, 3) words, classes, shared classes, repeated pairs (26244, 15072, 6760, 24580)
n,k,L (10, 3, 2) words, classes, shared classes, repeated pairs (78732, 63612, 12144, 76604)
Wreath products 26244 energy steps 1268
Syllable products and cuts (51648, 7) decoding choices 1356
marking types 287
doubled partial injections 1799
reduced paths and composite witnesses (1456, 4)
overlap tests (valid, invalid, equal orders but invalid) (57, 306, 270)
rational comparisons 3888
```

In particular, in the symmetric group on three letters take distinct transpositions $a,b$. The tuple $(a,a,b,a)$ has both overlap groups equal to the full group. Its shift would send the same input $a$ to both $a$ and $b$. This is one of the false positives of a check based only on orders. The isomorphism in the corollary rules out all of them. Repeated entries that respect the shift are allowed. The tests also encounter composite separating moduli. For a composite modulus the sufficient product test need not be necessary.
