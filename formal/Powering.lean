import Norm

/-! Transfer of bounds on arbitrary source coefficients to the spectral radius. -/
noncomputable section
open Finset Filter
open scoped Classical InnerProductSpace Topology
namespace Cayley
open Convolution
variable {G H K I : Type} [Group G] [Group H] [Group K] [Fintype I]

theorem column_bound (x : Space H) (S : Finset H) :
    Real.sqrt (∑ g ∈ S, ‖x g⁻¹‖^2) ≤ ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  have h := lp.sum_rpow_le_norm_rpow (by simp) x (S.image Inv.inv)
  rw [sum_image inv_injective.injOn] at h
  simpa [Real.rpow_two] using h

theorem symmetric_norm_pow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (hs : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) {n : ℕ} (hn : n ≠ 0) :
    ‖T‖^n ≤ ‖T^n‖ := by
  have hp (k : ℕ) (x y : E) : ⟪(T^k) x,y⟫_ℂ = ⟪x,(T^k) y⟫_ℂ := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hs, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
  have hd (k : ℕ) : ‖T‖^(2^k : ℕ) ≤ ‖T^(2^k : ℕ)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul]
      refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih _).trans ?_
      let U := T^(2^k : ℕ)
      suffices ‖U‖ ≤ Real.sqrt ‖U^2‖ by
        exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (Real.sq_sqrt (norm_nonneg _)).le
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
      rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
      calc
        ‖U x‖ ^ 2 = ‖⟪U x,U x⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
            (norm_nonneg _)]
        _ = ‖⟪x,(U^2) x⟫_ℂ‖ := by rw [sq, mul_apply_eq_comp]; exact congrArg norm (hp _ _ _)
        _ ≤ ‖x‖ * (‖U^2‖ * ‖x‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((U^2).le_opNorm x) (norm_nonneg _))
        _ = _ := by ring
  by_cases h : ‖T‖ = 0
  · rw [h,zero_pow hn]; exact norm_nonneg _
  have hlt : n < 2^n := Nat.lt_two_pow_self
  apply le_of_mul_le_mul_right _ (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) (2^n-n))
  rw [← pow_add, Nat.add_sub_of_le hlt.le]
  refine (hd n).trans ?_
  calc
    _ = ‖T^n * T^(2^n-n)‖ := by rw [← pow_add,Nat.add_sub_of_le hlt.le]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_pow_le' _ (Nat.sub_pos_of_lt hlt)) (norm_nonneg _))

namespace Walk
variable (μ : Walk G I) (φ : G →* H) (π : H →* K)

theorem push_power {S : Finset H} {n : ℕ} (h : ∀ w : Fin n → I, φ (μ.word w) ∈ S) :
    μ.op (π.comp φ) ^ n =
      pushOp S π (fun g => (μ.op φ ^ n) (delta 1 1) g⁻¹) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext a
  rw [μ.op_pow_apply, pushOp_apply]
  simp only [μ.op_pow_apply, sum_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem _ (h w)]
  · simp [delta]
  · intro b _ hb
    simp [delta, lp.single_apply, inv_mul_eq_one, hb]

theorem power_bound (hs : μ.Symmetric) {S : Finset H} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ w : Fin n → I, φ (μ.word w) ∈ S)
    {D : ℝ} (hd : 0 ≤ D) (hb : Bound S π D) :
    μ.radius (π.comp φ).ker ^ n ≤ D * μ.radius φ.ker ^ n := by
  rw [μ.radius_eq_norm _ hs]
  refine (symmetric_norm_pow _ (μ.op_symm _ hs) hn).trans ?_
  rw [μ.push_power φ π h]
  refine (hb _).trans (mul_le_mul_of_nonneg_left ((column_bound _ S).trans ?_) hd)
  simpa using μ.delta_bound φ hs n 1 1

theorem radius_close (hs : μ.Symmetric) {S : Finset H} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ w : Fin n → I, φ (μ.word w) ∈ S)
    {D : ℝ} (hd : 0 ≤ D) (hb : Bound S π D) {ε : ℝ} (he : 0 < ε)
    (small : D ≤ (1 + ε/2)^n) :
    μ.radius (π.comp φ).ker < μ.radius φ.ker + ε := by
  have ht := μ.radius_nonneg φ.ker
  have hu := μ.radius_nonneg (π.comp φ).ker
  have hl := (μ.power_bound φ π hs hn h hd hb).trans
    (mul_le_mul_of_nonneg_right small (pow_nonneg ht _))
  rw [← mul_pow] at hl
  have h' := (pow_le_pow_iff_left₀ hu (by positivity) hn).mp hl
  nlinarith [μ.radius_le_one φ.ker]

end Walk
end Cayley
