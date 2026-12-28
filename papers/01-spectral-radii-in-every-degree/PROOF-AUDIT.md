# Proof map

[Paper](paper.tex) · [Formal development](../../formal/README.md) · [Axiom report](../../formal/AXIOMS.txt)

Links identify proof entry points, including related intermediate lemmas. The informal and formal constructions can differ. In particular the formal coding protects one word at a time and the window proof uses explicit free labels. For coverage limits see [Section 8](sec-formal.tex).

| Paper statement | Lean source and local declaration |
|---|---|
| [t:range](sec-intro.tex#L57) | [Main.all_degrees_exact](../../formal/Main.lean#L37) · [Main.prescribed_degree](../../formal/Main.lean#L20) · [Isomorphism.continuum](../../formal/Isomorphism.lean#L100) |
| [t:diagonal](sec-intro.tex#L109) | [Strong.strong](../../formal/Strong.lean#L198) |
| [t:relative](sec-intro.tex#L152) | [Relative.middle_preserving](../../formal/Relative.lean#L14) · [Relative.ordered_interval](../../formal/Relative.lean#L33) · [Relative.norm_interval](../../formal/Relative.lean#L49) · [RationalLaw.prescribed](../../formal/RationalLaw.lean#L416) |
| [c:cogrowth](sec-intro.tex#L177) | Written deduction from [Theorem 1.1](../../formal/Main.lean). No separate Lean claim. |
| [l:syllables](sec-norm.tex#L29) | [Convolution.syllable_bound](../../formal/Convolution.lean#L441) |
| [l:prefix](sec-blocks.tex#L16) | [Prefix.prefix_separation](../../formal/Prefix.lean#L292) |
| [l:class](sec-blocks.tex#L114) | [BridgeAssembly.simultaneous_tests](../../formal/BridgeAssembly.lean#L155) |
| [l:graph](sec-blocks.tex#L150) | [Routing.functional](../../formal/Routing.lean#L123) · [Wreath.extend](../../formal/Wreath.lean#L41) |
| [l:labels](sec-blocks.tex#L205) | [Routing.class_norm](../../formal/Routing.lean#L946) · [Routing.Routed.label_bound](../../formal/Routing.lean#L981) |
| [l:vector](sec-blocks.tex#L241) | [RoutedScore.Realizes.product_test](../../formal/RoutedScore.lean#L209) |
| [l:product](sec-strong.tex#L32) | [Product.Bound.power](../../formal/Product.lean#L154) |
| [c:window](sec-markings.tex#L40) | [HNNInterval.interval](../../formal/HNNInterval.lean#L444) · [WindowDegree.prescribed](../../formal/WindowDegree.lean#L14) |
