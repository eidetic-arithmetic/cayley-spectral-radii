import Realization
import FastName
import Isomorphism
import SpectralSet
import Strong

/-!
# The all-degree Cayley spectral radius theorem

The walk is normalized on a simple marking with a prescribed inverse
permutation. The word problem uses the same marking, numbered on finite
words. Oracles are arbitrary total functions on the naturals.
-/
noncomputable section
namespace Cayley.Marking
open Coding

/-- Above the tree endpoint any oracle degree computing the target
can be prescribed, including at the upper endpoint. -/
theorem prescribed_degree (a b : ℕ) (hd : 2 ≤ a + 2*b) (x : ℝ) (o : ℕ → ℕ)
    (ho : Computes o x) (hl : Tree.edge (↑(a+2*b : ℕ)) < x) (hr : x ≤ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Infinite H) (_ : Group.ResiduallyFinite H)
      (f : Label a b → H), Proper f ∧ norm hd f = x ∧
      Function.Surjective (enumerate (ordered f)) ∧
      degreeOf (wordProblem f) = degreeOf o := by
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨((edge_pos hd).trans hl).le,hr⟩
  have hc : cutOracle x (graphStream o) := by
    apply (computes_iff_cut hx).mp
    rw [computes_iff_le hx,graph_degree]
    exact (computes_iff_le hx).mp ho
  obtain ⟨H,g,inf,rf,f,p,r,s,d⟩ := exact_degree Coding.strict a b hd x (graphStream o) hc hl hr
  exact ⟨H,g,inf,rf,f,p,r,s,((degreeOf_eq _ _).mpr d).trans (graph_degree o)⟩

/-- Exact range with equality of Turing degrees at every point.
The degree of the real is the least degree of a fast name
(see Coding.least_name_degree). -/
theorem all_degrees_exact (a b : ℕ) (hd : 2 ≤ a + 2*b) (x : ℝ) :
    (∃ (H : Type) (_ : Group H) (_ : Infinite H) (_ : Group.ResiduallyFinite H)
      (f : Label a b → H), Proper f ∧ norm hd f = x ∧
      Function.Surjective (enumerate (ordered f)) ∧ degreeOf (wordProblem f) = realDegree x) ↔
    x ∈ Set.Icc (2 * Real.sqrt ((↑(a+2*b : ℕ) : ℝ)-1) / ↑(a+2*b : ℕ)) 1 := by
  constructor
  · rintro ⟨H,_,_,_,f,hf,rfl,_⟩
    exact universal hd hf
  · intro hx
    change x ∈ Set.Icc (Tree.edge (↑(a+2*b : ℕ))) 1 at hx
    rcases hx.1.eq_or_lt with e|l
    · subst x
      obtain ⟨H,g,inf,rf,f,p,r,s,d⟩ := edge_computable a b hd
      exact ⟨H,g,inf,rf,f,p,r,s,edge_degree _ hd d.to_comp⟩
    · have h : x ∈ Set.Icc (0:ℝ) 1 := ⟨((edge_pos hd).trans l).le,hx.2⟩
      exact prescribed_degree a b hd x (strictCut x) ((computes_iff_cut h).mpr Rel.oracle) l hx.2

end Cayley.Marking
