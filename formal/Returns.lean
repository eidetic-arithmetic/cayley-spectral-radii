import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Tactic.Linarith

/-! Even return probabilities on quotients, retaining multiplicities. -/
noncomputable section
open Filter Set
open scoped Classical
namespace Cayley
variable {G I : Type} [Group G] [Fintype I]

structure Walk (G I : Type) [Group G] [Fintype I] where
  step : I → G
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Walk
variable (μ : Walk G I)

def word {n : ℕ} (w : Fin n → I) : G := (List.ofFn fun j => μ.step (w j)).prod
def mass {n : ℕ} (w : Fin n → I) : ℝ := ∏ j, μ.p (w j)

lemma mass_pos {n : ℕ} (w : Fin n → I) : 0 ≤ μ.mass w :=
  Finset.prod_nonneg fun _ _ => μ.pos _

lemma mass_sum (n : ℕ) : ∑ w : Fin n → I, μ.mass w = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => I) (fun _ i => μ.p i)]
  simp [μ.total]

def ret (N : Subgroup G) (n : ℕ) : ℝ :=
  ∑ w : Fin n → I, if μ.word w ∈ N then μ.mass w else 0

lemma ret_pos (N : Subgroup G) (n : ℕ) : 0 ≤ μ.ret N n := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact μ.mass_pos w
  · exact le_rfl

lemma ret_le_one (N : Subgroup G) (n : ℕ) : μ.ret N n ≤ 1 := by
  rw [← μ.mass_sum n]
  exact Finset.sum_le_sum fun w _ => by split <;> first | exact le_rfl | exact μ.mass_pos w

lemma ret_mono {N M : Subgroup G} (h : N ≤ M) (n : ℕ) : μ.ret N n ≤ μ.ret M n := by
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : μ.word w ∈ N
  · simp [hw, h hw]
  · rw [ite_eq_right hw]
    split <;> first | exact le_rfl | exact μ.mass_pos w

lemma quotient_return (N : Subgroup G) [N.Normal] (n : ℕ) :
    μ.ret N n = ∑ w : Fin n → I,
      if QuotientGroup.mk' N (μ.word w) = 1 then μ.mass w else 0 := by
  simp [ret, QuotientGroup.eq_one_iff]

def test (N : Subgroup G) (n : ℕ) : ℝ :=
  μ.ret N (2*(n+1)) ^ ((2*((n:ℝ)+1))⁻¹ : ℝ)

/-- Cogrowth definition for a symmetric walk. -/
def radius (N : Subgroup G) : ℝ := ⨆ n : ℕ, μ.test N n

lemma test_le_one (N : Subgroup G) (n : ℕ) : μ.test N n ≤ 1 :=
  Real.rpow_le_one (μ.ret_pos _ _) (μ.ret_le_one _ _) (by positivity)

lemma test_le (N : Subgroup G) (n : ℕ) : μ.test N n ≤ μ.radius N :=
  le_ciSup (f := μ.test N) ⟨1, by rintro _ ⟨j,rfl⟩; exact μ.test_le_one _ j⟩ n

lemma radius_le_one (N : Subgroup G) : μ.radius N ≤ 1 :=
  ciSup_le (μ.test_le_one N)

lemma radius_mono : Monotone μ.radius := by
  intro N M h
  apply ciSup_le
  intro n
  exact le_trans (Real.rpow_le_rpow (μ.ret_pos _ _) (μ.ret_mono h _) (by positivity))
    (μ.test_le M n)

theorem stabilize {K : ℕ → Subgroup G} (h : Monotone K) (n : ℕ) :
    ∀ᶠ j in atTop, μ.ret (⨆ i, K i) n = μ.ret (K j) n := by
  have H : ∀ᶠ j in atTop, ∀ w : Fin n → I, μ.word w ∈ (⨆ i, K i) ↔ μ.word w ∈ K j := by
    rw [eventually_all]
    intro w
    by_cases hw : μ.word w ∈ (⨆ i, K i)
    · obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed h.directed_le).mp hw
      exact (eventually_ge_atTop i).mono fun j hj => iff_of_true hw (h hj hi)
    · exact Eventually.of_forall fun j => iff_of_false hw fun hm => hw (le_iSup K j hm)
  exact H.mono fun j hj => Finset.sum_congr rfl fun w _ => by simp only [hj w]

theorem directed_radius {K : ℕ → Subgroup G} (h : Monotone K) :
    μ.radius (⨆ i, K i) = ⨆ i, μ.radius (K i) := by
  have hb : BddAbove (range (fun i => μ.radius (K i))) :=
    ⟨1, by rintro _ ⟨i,rfl⟩; exact μ.radius_le_one _⟩
  apply le_antisymm
  · apply ciSup_le
    intro n
    obtain ⟨i,hi⟩ := (μ.stabilize h (2*(n+1))).exists
    have he : μ.test (⨆ i, K i) n = μ.test (K i) n := by unfold test; rw [hi]
    exact he.le.trans ((μ.test_le _ _).trans (le_ciSup hb i))
  · exact ciSup_le fun i => μ.radius_mono (le_iSup K i)

end Walk

theorem normal_union {K : ℕ → Subgroup G} (h : Monotone K) (hn : ∀ i, (K i).Normal) :
    (⨆ i, K i).Normal := by
  constructor
  intro x hx g
  obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed h.directed_le).mp hx
  exact le_iSup K i ((hn i).conj_mem _ hi g)

theorem rf_of_separation (N : Subgroup G) [N.Normal]
    (sep : ∀ x : G, x ∉ N → ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F),
      N ≤ φ.ker ∧ φ x ≠ 1) : Group.ResiduallyFinite (G ⧸ N) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro y
  induction y using QuotientGroup.induction_on with
  | _ x =>
    intro hx
    obtain ⟨F,g,f,φ,hk,hx'⟩ := sep x (mt (QuotientGroup.eq_one_iff x).mpr hx)
    exact ⟨F,g,f,QuotientGroup.lift N φ hk, by rw [QuotientGroup.lift_mk']; exact hx'⟩

end Cayley
