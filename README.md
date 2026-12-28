# Spectral radii of Cayley graphs in every degree

**Jason Gray and Nick Etz** · Eidetic Arithmetic · December 27, 2026

[Paper](papers/01-spectral-radii-in-every-degree/Spectral-Radii-of-Cayley-Graphs-in-Every-Degree.pdf) · [LaTeX](papers/01-spectral-radii-in-every-degree/paper.tex) · [Proof map](papers/01-spectral-radii-in-every-degree/PROOF-AUDIT.md) · [Lean](formal/README.md) · [Written audit](proof-discovery/README.md) · [Citation](CITATION.cff)

Which return rates can a simple random walk have on a Cayley graph of degree $d$? For each $d\ge 2$, the paper gives the entire interval

$$
\left[\frac{2\sqrt{d-1}}{d},1\right].
$$

Even at degree three, both choices of marking give the full interval. One may use three involutions or an involution and an inverse pair. The witnesses can be infinite and residually finite. Taking the union over degrees answers Kassabov and Pak’s Open Problem 7.1.

For the cogrowth series counting words without probability weights, Corollary 1.4 gives the complete range of reciprocal convergence radii above or equal to $2\sqrt{2}$,

$$
[2\sqrt{2},3]\cup[2\sqrt{3},\infty).
$$

The gap follows from the degree bound and the tree bound. Filling both intervals uses Theorem 1.1. The corollary is a written consequence of that theorem.

| Question | Formal entry point |
|---|---|
| Which values occur at fixed degree and marking type? | [Main](formal/Main.lean) |
| How do nearly invariant factors recover the original norm together? | [Strong convergence](formal/Strong.lean) |
| Which intermediate quotients realize the interval? | [Relative theorem](formal/Relative.lean) |
| What does the union over degrees give? | [Spectral set](formal/SpectralSet.lean) |
| Can one prescribe a finite cubic window? | [Window degrees](formal/WindowDegree.lean) |

## Verification

The [source report](formal/REPORT.md) records a kernel replay of 54 modules with Lean 4.36.0 and the [axiom inventory](formal/AXIOMS.txt). The revised exposition and illustrative example are outside kernel checking. External review and priority remain separate.

On Linux with Bash, Python 3.10+, GNU coreutils and elan, run

~~~sh
bash scripts/verify.sh --checks-only
bash scripts/verify.sh
~~~

The first command checks the manifests, proof map, recorded axioms and finite examples without Lean. The second also downloads the pinned dependencies and replays the formalization. See the [formal guide](formal/README.md) for individual commands. Run pdfLaTeX twice on paper.tex from the paper directory. The figure is drawn in TikZ. The ten TeX files are the complete manuscript source.


## Provenance

Jason Gray and Nick Etz directed the research and take responsibility for the paper. Astra (OpenAI) developed the proof strategy and mathematical arguments and drafted the original manuscript. Codex (OpenAI) contributed to the reconstruction, literature review, Lean formalization and revision. The [author audit](proof-discovery/README.md) is supplementary. All files needed to compile the paper and run local verification are included here, apart from the listed software and its dependencies.

The upstream [MIT notice](LICENSE) is retained for code. The manuscript uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
