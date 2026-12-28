from pathlib import Path
import re,sys
base=Path("papers/01-spectral-radii-in-every-degree")
index=base/"PROOF-AUDIT.md"
refs={
 "t:range":"Main.all_degrees_exact Main.prescribed_degree Isomorphism.continuum",
 "t:diagonal":"Strong.strong",
 "t:relative":"Relative.middle_preserving Relative.ordered_interval Relative.norm_interval RationalLaw.prescribed",
 "c:cogrowth":"",
 "l:syllables":"Convolution.syllable_bound",
 "l:prefix":"Prefix.prefix_separation",
 "l:class":"BridgeAssembly.simultaneous_tests",
 "l:graph":"Routing.functional Wreath.extend",
 "l:labels":"Routing.class_norm Routing.Routed.label_bound",
 "l:vector":"RoutedScore.Realizes.product_test",
 "l:product":"Product.Bound.power",
 "c:window":"HNNInterval.interval WindowDegree.prescribed"}
lines=["# Proof map","","[Paper](paper.tex) · [Formal development](../../formal/README.md) · [Axiom report](../../formal/AXIOMS.txt)","",
 "Links identify proof entry points, including related intermediate lemmas. The informal and formal constructions can differ. In particular the formal coding protects one word at a time and the window proof uses explicit free labels. For coverage limits see [Section 8](sec-formal.tex).","",
 "| Paper statement | Lean source and local declaration |","|---|---|"]
modules=Path('formal/modules').read_text().split()
found=[]
for name in re.findall(r"\\input\{([^}]+)\}",(base/"paper.tex").read_text(encoding="utf8")):
    tex=(base/(name+".tex")).read_text(encoding="utf8")
    for m in re.finditer(r"\\begin\{(?:theorem|lemma|corollary|proposition)\}",tex):
        label=re.match(r"\s*\\label\{([^}]+)\}",tex[m.end():]).group(1)
        found.append(label)
        line=tex.count("\n",0,m.start())+1
        links=[]
        for ref in refs[label].split():
            mod,th=ref.split(".",1)
            assert mod in modules
            path=Path("formal",mod+".lean")
            n=next(i for i,l in enumerate(path.read_text(encoding="utf8").splitlines(),1)
                   if re.match(r"^theorem "+re.escape(th)+r"(\s|$)",l))
            links.append(f"[{ref}](../../{path.as_posix()}#L{n})")
        if label=="c:cogrowth": links.append("Written deduction from [Theorem 1.1](../../formal/Main.lean). No separate Lean claim.")
        lines.append(f"| [{label}]({name}.tex#L{line}) | "+" · ".join(links)+" |")
assert sorted(found)==sorted(refs)
expected="\n".join(lines)+"\n"
if sys.argv[1:]==["--write"]:
    index.write_text(expected,encoding="utf8",newline="\n")
if index.read_text(encoding="utf8")!=expected:
    raise SystemExit("Proof map is stale. Review the sources and run with --write.")
print(len(found),"statements mapped")
