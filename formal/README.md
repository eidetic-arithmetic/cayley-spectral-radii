# The Cayley spectral interval in every degree

[Paper](../papers/01-spectral-radii-in-every-degree/paper.tex) · [Proof map](../papers/01-spectral-radii-in-every-degree/PROOF-AUDIT.md) · [Verification report](REPORT.md)

## Start at the theorem

For nonnegative integers $a,b$ and $d=a+2b\ge 2$, [`Marking.all_degrees_exact`](Main.lean#L37) identifies the closed interval $[2\sqrt{d-1}/d,1]$ with the norms realized by infinite residually finite groups with exactly $a$ involutions, $b$ inverse pairs, and word problem of the least degree computing the norm. [`Marking.prescribed_degree`](Main.lean#L20) permits **any** total oracle degree computing the value strictly above the minimum, including at 1. The lower bound for arbitrary groups is [`Marking.universal`](Marking.lean). See [the named and module-wide axiom results](AXIOMS.txt) and [the verification report](REPORT.md).

| Question | Formal statement |
| --- | --- |
| What does a legal marking require? | [`Proper` and `Proper.fixed`](Marking.lean#L247) |
| What about both cubic and all three quartic types? | [`cubic` and `quartic`](Range.lean#L36) |
| Can we prescribe an actual symmetric set of cardinality $d$ and involution count $a$? | [`prescribed` and the union `kassabov_pak`](SpectralSet.lean#L82) |
| How many abstract isomorphism types occur at one value above the minimum? | [`Marking.continuum`](Isomorphism.lean#L100) |
| Which class of groups is used for the endpoints? | [`V.iff_virtual_quotient`](Virtual.lean#L96) for finitely generated groups, including arbitrary free bases |
| Is a single list sequence good for all matrix sizes? | [`Diagonal.strong`](Strong.lean#L198) with eventual injectivity on each finite set and uniform ambient tests |
| Are the ordered chain and residual conclusions separate? | [`middle_preserving`, `ordered_interval` and `norm_interval`](Relative.lean#L14) |
| Do rational laws admit exact degrees? | [`RationalLaw.prescribed` and `value_degree`](RationalLaw.lean#L416), using positive generating support, including repeated steps and zero weights |
| What does an exact finite window enforce? | [`Window.Exact`](HNNInterval.lean#L249), [`Data.interval`](HNNInterval.lean#L444), [`Data.prescribed` and `value_degree`](WindowDegree.lean) |

## Replay

From the repository root run 'bash scripts/verify.sh' on Linux with GNU coreutils, Git, elan and Python 3.10+. To reproduce only the Lean checks, run these commands from formal/ with network access for the initial downloads.

```bash
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get $(cat mathlib-imports)
chmod +x inspect.sh verify.sh
FRESH=1 ./inspect.sh
```

[inspect.sh](inspect.sh) checks every proof input against [SHA256SUMS](SHA256SUMS), checks the [module list](modules) against all local Lean files, runs [verify.sh](verify.sh), and reproduces [AXIOMS.txt](AXIOMS.txt) and the [complete proof import inventory](IMPORTS.txt). A successful run ends with `All sources and axiom reports match.` The default `./inspect.sh` skips only the additional fresh replay of the combined import closure. The script uses the cached shared project if present, otherwise the local Lake configuration. It does not update the lockfile.

The verifier uses warnings as errors, replaces compiled objects atomically, and checks source and direct import timestamps in dependency order. Each `.verified` stamp follows successful kernel replay of one module. For a completely clean build, use a new extraction with no `.build` directory. The final `--fresh` check uses a new kernel even if objects were already built. The aggregate checking module, logs and objects stay in `.build/`. Use `./verify.sh` during development when the recorded hashes intentionally no longer match.

For the independent finite tests use Python 3.10 or later with assertions enabled.

```bash
python3 -B adversarial.py
python3 -B ../papers/01-spectral-radii-in-every-degree/experiments/all_degrees_check.py
```

## Proof map

[Returns](Returns.lean) defines the even-return radius on normal quotients using a finite labelled law, proves monotonicity, stabilization and equality for increasing unions of kernels, and descends separating homomorphisms to prove Mathlib residual finiteness. Symmetry is needed for the mathematical identification of this radius with the regular operator norm. The return calculation itself works without it.

[Wreath](Wreath.lean) treats doubled partial bijections, right-action cocycles, the common translate, induced embeddings and free-product labels.

[Relative](Relative.lean) proves the relative interval theorem with no finite-list, mesh or detection assumption. The effective proof uses an additional search over concrete tables.

[Prefix](Prefix.lean) uses integral shears, a growth estimate and the lcm bound to separate free-word prefixes with a cubic modulus. [Convolution](Convolution.lean) proves the complex regular operator estimate on arbitrary indexed free products. [FreeBall](FreeBall.lean) and [Product](Product.lean) give free-group estimates and the transfer to finite Cartesian powers.

[ProductVector](ProductVector.lean) and [Interpolation](Interpolation.lean) check the cocycle product score and the interpolation cost. [HNN](HNN.lean) implements the overlap conjugation, permutation image and infinite cyclic coordinate.

[Interval](Interval.lean) proves `Criteria.residual_interval` on actual normal subgroups. Its hypotheses are listed at the top of that file. They include the mesh inequality, detection by finite quotients, closure and the existence of lists. It proves contraction, takes the limit and constructs finite detectors on the resulting quotient.

[Routing](Routing.lean), [RoutedScore](RoutedScore.lean) and [BridgeAssembly](BridgeAssembly.lean) construct the record partition, routes, normal-form labels and simultaneous generator tests. The L² coefficient bound on the labels is in `Routing.class_norm`. The common test for all generators of a record is in `Routing.simultaneous_tests`.

[Norm](Norm.lean) proves `Walk.radius_eq_norm` for symmetric laws, the mesh inequality on actual kernels, radius one for finite targets, quotient domination and equality on embedding in a larger group. [Ordered](Ordered.lean) gives a single ordered chain with both prescribed endpoints from the subdivision criterion.

[Powering](Powering.lean) proves the power identity for a projected walk from the source column. A bound on a ball containing the length-n words gives an explicit bound on the image radius. [Structure](Structure.lean) realizes the class of kernels by finite permutations with finite-rank free labels, and proves closure, finite detection and preservation under probe formation. [Diagonal](Diagonal.lean) constructs an actual finite family on a free group and proves a bound on every coefficient array in the ball. [Growth](Growth.lean) chooses k, L and n for the two error bounds. It uses n = k t and absorbs the whole exponential base without the square root by taking k sufficiently large.

[Extension](Extension.lean) transfers the bounds and simultaneous generator tests to finite permutation extensions. `Diagonal.criteria_of_growth` and `Diagonal.parameters` now give `Cayley.criteria` for every symmetric law. In [Relative](Relative.lean), `middle_preserving` ensures finite-set injectivity, `ordered_interval` gives the simultaneous chain, and `norm_interval` identifies the full closed interval of actual regular operator norms among residually finite intermediate quotients of a countable source with both endpoint kernels in V.

## Main specialization

[Range](Range.lean) proves `Cayley.Marking.all_degrees`, an unconditional iff for the regular operator norm with infinite residually finite witnesses, and `cubic` and `quartic` for both and all three admissible types respectively. [Marking](Marking.lean) defines `Proper` by injectivity, nonidentity, the exact inverse pairing, and generation. Its universal source lies in a free product of reflection groups. [Tree](Tree.lean) proves both bounds by radial super- and subsolutions. [Amenable](Amenable.lean) uses a common ambient group with quadratic growth for the upper endpoint.

[Coding](Coding.lean) gives a binary family above the minimum. Each step uses three cuts and two permanently protected probes. It decides membership of the enumerated element at its own stage, proves every bit is consumed, and reconstructs the stream from the kernel. A rational between the upper two cuts lets one use a lower-cut oracle. [Oracle](Oracle.lean) proves both reductions in Mathlib's Turing reducibility given a `Coding.Code` implementing finite-stage operations. [Realization](Realization.lean) supplies this interface for an actual computable enumeration of words on any symmetric generating alphabet.

[Matrix](Matrix.lean) proves the norm convergence criterion for complex rectangular matrices, including empty dimensions. [Strong](Strong.lean) proves `Diagonal.strong` with one sequence of lists for both parts of Theorem 1.2. Its first conjunct gives an eventual bound for every factor simultaneously, for each positive tolerance. AmbientTest bounds the squared displacement of one unit vector under every marked generator by the square of that tolerance. The other conjuncts give eventual injectivity on finite sets and convergence of every fixed matrix norm. [Isomorphism](Isomorphism.lean) proves pairwise nonisomorphism for continuum many infinite residually finite realizations. [SpectralSet](SpectralSet.lean) gives `Cayley.prescribed` with a finite generating set, its cardinality and its actual involution count, and `Cayley.kassabov_pak` for the union over degrees.

[HNNInterval](HNNInterval.lean) proves `Window.Data.interval` including faithfulness, the exact translated window, the minimum and the infinite residually finite witnesses. Its direct free-label construction proves virtual freeness without a formal Bass–Serre dependency. It also verifies primitive recursive word membership for each fixed virtual embedding. [Substitution](Substitution.lean) shows why searching only among single substitutions followed by intersection suffices for finding any open cut.

[Program](Program.lean) compiles a search that halts on valid arrows into both oracle reductions. [Cuts](Cuts.lean) derives upper and lower integer tests for strict comparisons of rational walks with rational thresholds. [Grid](Grid.lean) places five strict windows around the two endpoints and three internal groups, leaving a rational cut in the overlap. [Backend](Backend.lean) specifies exactly the primitive recursive operations required on descriptions of the finite actions.

## The complete degree argument

[Main](Main.lean) proves `Cayley.Marking.all_degrees_exact` and `Cayley.Marking.prescribed_degree`. [FastName](FastName.lean) proves that the degree used is the least degree of a fast dyadic name, and relates sets to total oracles via graphs. [CodeMarking](CodeMarking.lean) numbers words and proves endpoint computability. Out-of-range letter codes contribute identity steps. [HNNDegree](HNNDegree.lean) applies the same effective construction to the marked window.

[MachineWords](MachineWords.lean), [MachineMaps](MachineMaps.lean) and [MachineFinite](MachineFinite.lean) perform uniform word evaluation, substitution, intersection and finite protection. [MachineCuts](MachineCuts.lean) evaluates strict integer tests on tables. [MachineSemantic](MachineSemantic.lean) proves these algorithms model actual groups. [Search](Search.lean) and [SearchProgram](SearchProgram.lean) define the finite certificate and its partial recursive search. [Complete](Complete.lean) gives termination on every valid input. [Certified](Certified.lean) proves that every accepted result supplies all three successor arrows, their markings and the protected words. [Realization](Realization.lean) proves `Coding.strict`, discharging the hypothesis `StrictRealization` used by the intermediate marking and degree lemmas.
