import HNNDegree
import RationalLaw

/-! The degree assertions for the actual three-letter marking,
including the case where the HNN radius is one. -/
noncomputable section
namespace Cayley.Window.Data
open Coding HNNExtension

variable {K : Type} [Group K] [Finite K] {A B : Subgroup K}
  {φ : A ≃* B} {m : ℕ} {s : ℕ → K} (d : Data φ m s)
include d

theorem prescribed (x : ℝ) (o : ℕ → ℕ) (ho : Computes o x)
    (hl : spectral (of (s 0) : HNNExtension K A B φ) t < x) (hr : x ≤ 1) :
    ∃ (J : Type) (_ : Group J) (_ : Infinite J) (_ : Group.ResiduallyFinite J)
      (e : K →* J) (u : J), Exact m s e u ∧ spectral (e (s 0)) u = x ∧
      Function.Surjective (enumerate (steps (e (s 0)) u)) ∧
      degreeOf (problem (steps (e (s 0)) u)) = degreeOf o := by
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨(d.radius_pos.trans hl).le,hr⟩
  have hz : cutOracle x (graphStream o) :=
    (degreeOf_le _ _).mp (show realDegree x ≤ degreeOf (bit (graphStream o)) by
      rw [graph_degree]; exact (computes_iff_le hx).mp ho)
  obtain ⟨H,g,inf,rf,e,u,a,b,c,l⟩ := d.exact_degree x _ hz hl hr
  exact ⟨H,g,inf,rf,e,u,a,b,c,((degreeOf_eq _ _).mpr l).trans (graph_degree o)⟩

theorem value_degree (x : ℝ)
    (hl : spectral (of (s 0) : HNNExtension K A B φ) t ≤ x) (hr : x ≤ 1) :
    ∃ (J : Type) (_ : Group J) (_ : Infinite J) (_ : Group.ResiduallyFinite J)
      (e : K →* J) (u : J), Exact m s e u ∧ spectral (e (s 0)) u = x ∧
      Function.Surjective (enumerate (steps (e (s 0)) u)) ∧
      degreeOf (problem (steps (e (s 0)) u)) = realDegree x := by
  rcases hl.eq_or_lt with h|h
  · obtain ⟨inf,rf,ex,onto,prim⟩ := d.minimum
    refine ⟨_,_,inf,rf,_,_,ex,h,onto,?_⟩
    let a := (of (s 0) : HNNExtension K A B φ)
    have rat : RationalLaw.Rational (cubic a t) := by
      intro i
      exact ⟨1,3,by decide,by simp [cubic,Tree.walk]⟩
    have cc : Computable (strictCut x) := by
      rw [← h, ← spectral_eq _ _ d.inv_of]
      exact RationalLaw.computable_cut (symmetric a t d.inv_of) rat (virtually_free φ).1
    exact le_antisymm ((degreeOf_le _ _).mpr (Rel.ordinary prim.to_comp))
      ((degreeOf_le _ _).mpr (Rel.ordinary cc))
  · have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨(d.radius_pos.trans h).le,hr⟩
    exact d.prescribed x (strictCut x) ((computes_iff_cut hx).mpr Rel.oracle) h hr

end Cayley.Window.Data
