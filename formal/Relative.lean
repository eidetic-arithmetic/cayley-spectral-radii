import Growth
import Ordered

/-! Relative interval theorem for concrete normal quotients.
All inputs to the analytic subdivision have been discharged. -/
noncomputable section
open scoped Classical
namespace Cayley
variable {G I : Type} [Group G] [Fintype I] (μ : Walk G I)

theorem criteria (hs : μ.Symmetric) : Criteria μ V :=
  Diagonal.criteria_of_growth μ hs Diagonal.parameters

theorem middle_preserving (hs : μ.Symmetric) {A B : Subgroup G}
    (ha : V A) (hb : V B) (hab : A ≤ B) (h : μ.radius A < μ.radius B) (S : Finset G) :
    ∃ C, V C ∧ A ≤ C ∧ C ≤ B ∧
      (∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ C ↔ x * y⁻¹ ∈ A) ∧
      2*μ.radius A + μ.radius B < 3*μ.radius C ∧ 3*μ.radius C < μ.radius A + 2*μ.radius B := by
  obtain ⟨F,i,j,φ,k,v,inj⟩ := ha.separate S
  let := hb.normal
  have e : μ.radius (B ⊓ φ.ker) = μ.radius B := by
    apply le_antisymm (μ.radius_mono inf_le_left)
    linarith [μ.mesh hs B φ.ker,μ.radius_finite φ hs]
  obtain ⟨C,v',l,u,m,n⟩ := (criteria μ hs).middle ha (hb.meet v) (le_inf hab k)
    (by rwa [e])
  rw [e] at m n
  refine ⟨C,v',l,u.trans inf_le_left,?_,m,n⟩
  intro x hx y hy
  refine ⟨fun t => (inj x hx y hy).mp ?_,fun t => l t⟩
  have h' : φ (x * y⁻¹) = 1 := (u.trans inf_le_right) t
  rwa [map_mul,map_inv,mul_inv_eq_one] at h'

theorem ordered_interval (hs : μ.Symmetric) {A B : Subgroup G}
    (ha : V A) (hb : V B) (hab : A ≤ B) (h : μ.radius A < μ.radius B) :
    ∃ N : Set.Icc (μ.radius A) (μ.radius B) → Subgroup G, Monotone N ∧
      N ⟨_,le_rfl,h.le⟩ = A ∧ N ⟨_,h.le,le_rfl⟩ = B ∧
      ∀ x, (N x).Normal ∧ μ.radius (N x) = x.val :=
  (criteria μ hs).ordered ha hb hab h

theorem residual_interval [Countable G] (hs : μ.Symmetric) {A B : Subgroup G}
    (ha : V A) (hb : V B) (hab : A ≤ B) {x : ℝ}
    (hl : μ.radius A ≤ x) (hr : x ≤ μ.radius B) :
    ∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  exact (criteria μ hs).residual_interval f hf ha hb hab hl hr

/-- An operator-norm statement with the actual quotient maps and both endpoints. -/
theorem norm_interval [Countable G] (hs : μ.Symmetric) {A B : Subgroup G}
    [A.Normal] [B.Normal] (ha : V A) (hb : V B) (hab : A ≤ B) (x : ℝ) :
    (∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧
      ‖μ.op (QuotientGroup.mk' N)‖ = x ∧ Group.ResiduallyFinite (G ⧸ N)) ↔
      x ∈ Set.Icc ‖μ.op (QuotientGroup.mk' A)‖ ‖μ.op (QuotientGroup.mk' B)‖ := by
  simp only [← μ.radius_eq_norm _ hs,QuotientGroup.ker_mk',Set.mem_Icc]
  constructor
  · rintro ⟨N,_,l,u,rfl,_⟩
    exact ⟨μ.radius_mono l,μ.radius_mono u⟩
  · exact fun h => residual_interval μ hs ha hb hab h.1 h.2

end Cayley
