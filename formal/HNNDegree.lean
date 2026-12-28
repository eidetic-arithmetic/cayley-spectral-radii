import Realization

/-!
# Degree and endpoint assertions for an exact finite HNN window

The input alphabet is always ordered as the initial involution, the
stable letter, and its inverse. Padded natural-number indices are
interpreted identically before and after the quotient.
-/

noncomputable section
open scoped Classical Computability
namespace Cayley.Window

open Coding HNNExtension

variable {K G H : Type} [Group K] [Group G] [Group H]
    {A B : Subgroup K} {φ : A ≃* B} {m : ℕ} {s : ℕ → K}

theorem steps_inverse (a u : G) (ha : a⁻¹ = a) (i : Fin 3) :
    steps a u (Equiv.swap 1 2 i) = (steps a u i)⁻¹ := by
  fin_cases i <;> simp [steps,Equiv.swap_apply_def,ha]

theorem map_steps (π : G →* H) (a u : G) :
    steps (π a) (π u) = π ∘ steps a u := by
  funext i
  fin_cases i <;> simp [steps]

theorem Exact.onto {e : K →* G} {u : G} (h : Exact m s e u) :
    Function.Surjective (enumerate (steps (e (s 0)) u)) :=
  Coding.onto _ h.generates _ (steps_inverse _ _ h.inverse)

/-- Positivity of the actual starting radius, including the one-site
window and tuples with repetitions. -/
theorem cubic_positive (a u : G) (ha : a⁻¹ = a) : 0 < (cubic a u).radius ⊥ := by
  have h := Tree.lower (steps a u) (Equiv.swap 1 2) (by intro i; simp)
    (steps_inverse a u ha) (by simp)
  rw [MonoidHom.ker_id] at h
  refine lt_of_lt_of_le ?_ h
  norm_num [Tree.edge]

namespace Data
variable (d : Data φ m s)
include d

theorem radius_pos :
    0 < spectral (of (s 0) : HNNExtension K A B φ) t := by
  rw [←spectral_eq _ _ d.inv_of]
  exact cubic_positive _ _ d.inv_of

variable [Finite K]

/-- At the minimum one may use the HNN source itself. The decision
function on padded words is primitive recursive. This still holds if
the two radii coincide. -/
theorem minimum :
    Infinite (HNNExtension K A B φ) ∧ Group.ResiduallyFinite (HNNExtension K A B φ) ∧
      Exact m s (of : K →* HNNExtension K A B φ) t ∧
      Function.Surjective (enumerate (steps (of (s 0) : HNNExtension K A B φ) t)) ∧
      Primrec (problem (steps (of (s 0) : HNNExtension K A B φ) t)) := by
  obtain ⟨inf,ex⟩ := d.source
  refine ⟨inf,source_residually_finite φ,ex,ex.onto,?_⟩
  let f := steps (of (s 0) : HNNExtension K A B φ) t
  exact (virtual_membership f (virtually_free φ).1).of_eq (fun i => by simp [word,problem,f])

/-- Every stream computing the cut can be recovered from the actual
three-letter word problem, and computes it, for the specified strict
target. The upper endpoint is included. -/
theorem exact_degree (x : ℝ) (z : Stream) (hz : cutOracle x z)
    (hl : spectral (of (s 0) : HNNExtension K A B φ) t < x) (hr : x ≤ 1) :
    ∃ (J : Type) (_ : Group J) (_ : Infinite J) (_ : Group.ResiduallyFinite J)
      (e : K →* J) (u : J), Exact m s e u ∧ spectral (e (s 0)) u = x ∧
      Function.Surjective (enumerate (steps (e (s 0)) u)) ∧
      total (problem (steps (e (s 0)) u)) ≡ᵀ total (bit z) := by
  obtain ⟨hs,v₀,lo,M,v,hi,marked⟩ := d.bracket
  let f := steps (of (s 0) : HNNExtension K A B φ) t
  obtain ⟨N,hn,_,le,eq,rf,deg⟩ := Coding.strict f (by simp) d.source.2.onto hs _ _ v₀ v
    bot_le x z hz (cubic_positive _ _ d.inv_of) (lo.trans_lt hl) (hr.trans hi.ge)
  obtain ⟨inf,ex,e⟩ := marked N le
  refine ⟨_,_,inf,rf,_,_,ex,e.trans eq,ex.onto,?_⟩
  rw [MonoidHom.comp_apply,map_steps,problem_quotient]
  exact deg

end Data
end Cayley.Window
