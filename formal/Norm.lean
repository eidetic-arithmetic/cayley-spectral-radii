import Wreath
import Returns
import Product
import Mathlib.Algebra.BigOperators.Fin

/-!
# The regular norm, returns and quotient mesh

The step type indexes labelled steps. Distinct labels may project to the
same element or to the identity. All finite sums retain multiplicity.
-/

noncomputable section
open Finset Filter
open scoped Classical InnerProductSpace ComplexConjugate Topology
namespace Cayley.Walk
open Convolution
variable {G H I : Type} [Group G] [Group H] [Fintype I]
variable (μ : Walk G I)

/-- Symmetry of the pushforward law on the source, allowing repeated labels. -/
def Symmetric : Prop :=
  ∀ f : G → ℂ, (∑ i, (μ.p i : ℂ) * f (μ.step i)) =
    ∑ i, (μ.p i : ℂ) * f (μ.step i)⁻¹

theorem symmetric_of_perm (e : Equiv.Perm I)
    (he : ∀ i, μ.step (e i) = (μ.step i)⁻¹) (hp : ∀ i, μ.p (e i) = μ.p i) :
    μ.Symmetric := by
  intro f
  rw [← Equiv.sum_comp e (fun i => (μ.p i : ℂ) * f (μ.step i))]
  simp only [he, hp]

/-- The regular walk operator in any image group. Surjectivity is unnecessary. -/
def op (φ : G →* H) : Space H →L[ℂ] Space H :=
  pushOp univ (fun i => φ (μ.step i)) (fun i => μ.p i)

variable (φ : G →* H)

theorem op_apply (x : Space H) (a : H) :
    μ.op φ x a = ∑ i, (μ.p i : ℂ) * x (a * φ (μ.step i)) :=
  pushOp_apply _ _ _ _ _

private lemma shifted_inner (g : H) (x y : Space H) :
    ⟪rightRegular g x, y⟫_ℂ = ⟪x, rightRegular g⁻¹ y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (Equiv.mulRight g).tsum_eq (fun a => ⟪x a, rightRegular g⁻¹ y a⟫_ℂ)]
  simp

lemma op_inner (x y : Space H) :
    ⟪μ.op φ x, y⟫_ℂ = ∑ i, (μ.p i : ℂ) * ⟪rightRegular (φ (μ.step i)) x, y⟫_ℂ := by
  simp only [op, pushOp, sum_apply, smul_apply, sum_inner, inner_smul_left, Complex.conj_ofReal]

theorem op_symm (hs : μ.Symmetric) (x y : Space H) :
    ⟪μ.op φ x, y⟫_ℂ = ⟪x, μ.op φ y⟫_ℂ := by
  rw [μ.op_inner]
  simp only [shifted_inner]
  have hx := hs (fun g => ⟪x, rightRegular (φ g) y⟫_ℂ)
  simp only [map_inv] at hx
  rw [← hx]
  simp only [op, pushOp, sum_apply, smul_apply, inner_sum, inner_smul_right]



theorem pow_symm (hs : μ.Symmetric) (n : ℕ) (x y : Space H) :
    ⟪(μ.op φ ^ n) x, y⟫_ℂ = ⟪x, (μ.op φ ^ n) y⟫_ℂ := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, μ.op_symm φ hs, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']

lemma square_inner (hs : μ.Symmetric) (n : ℕ) (x : Space H) :
    ⟪x, (μ.op φ ^ (2*n)) x⟫_ℂ = (‖(μ.op φ ^ n) x‖ : ℂ)^2 := by
  rw [two_mul, pow_add, mul_apply_eq_comp, ← μ.pow_symm φ hs, inner_self_eq_norm_sq_to_K]
  rfl

theorem op_pow_apply (n : ℕ) (x : Space H) (a : H) :
    (μ.op φ ^ n) x a = ∑ w : Fin n → I, (μ.mass w : ℂ) * x (a * φ (μ.word w)) := by
  induction n generalizing a with
  | zero => simp [mass, word]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, μ.op_apply, ← Equiv.sum_comp
      (Fin.consEquiv (fun _ : Fin (n+1) => I)), Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp [word, mass, List.ofFn_succ, Fin.prod_univ_succ, Fin.consEquiv_apply, mul_assoc]

def delta (a : H) (c : ℂ) : Space H := lp.single 2 a c

omit [Group H] in
@[simp] lemma norm_delta (a : H) (c : ℂ) : ‖delta a c‖ = ‖c‖ :=
  lp.norm_single (E := fun _ : H => ℂ) (p := 2) (by simp) a c

lemma delta_return (n : ℕ) (a : H) (c : ℂ) :
    (μ.op φ ^ n) (delta a c) a = (μ.ret φ.ker n : ℂ) * c := by
  rw [μ.op_pow_apply, ret, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : φ (μ.word w) = 1
  · simp [MonoidHom.mem_ker, hw, delta]
  · simp [MonoidHom.mem_ker, hw, delta, lp.single_apply]

theorem delta_norm (hs : μ.Symmetric) (n : ℕ) (a : H) (c : ℂ) :
    ‖(μ.op φ ^ n) (delta a c)‖^2 = μ.ret φ.ker (2*n) * ‖c‖^2 := by
  have h := μ.square_inner φ hs n (delta a c)
  rw [show delta a c = lp.single (E := fun _ => ℂ) 2 a c from rfl] at h
  rw [lp.inner_single_left, RCLike.inner_apply] at h
  have e := μ.delta_return φ (2*n) a c
  unfold delta at e ⊢
  rw [e] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← h, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]



lemma test_pow (N : Subgroup G) (n : ℕ) :
    μ.test N n ^ (2*(n+1)) = μ.ret N (2*(n+1)) := by
  simpa [test] using Real.rpow_inv_natCast_pow (μ.ret_pos N (2*(n+1))) (by omega : 2*(n+1) ≠ 0)

lemma radius_nonneg (N : Subgroup G) : 0 ≤ μ.radius N :=
  (Real.rpow_nonneg (μ.ret_pos _ _) _).trans (μ.test_le N 0)

/-- The return side of the norm formula does not require symmetry. -/
theorem radius_le_norm : μ.radius φ.ker ≤ ‖μ.op φ‖ := by
  apply ciSup_le
  intro n
  have tn : 0 ≤ μ.test φ.ker n := Real.rpow_nonneg (μ.ret_pos _ _) _
  apply (pow_le_pow_iff_left₀ tn (norm_nonneg _) (by omega : 2*(n+1) ≠ 0)).mp
  rw [μ.test_pow]
  let z : Space H := delta 1 1
  have h := (lp.norm_apply_le_norm (by simp) ((μ.op φ ^ (2*(n+1))) z) 1).trans
    ((μ.op φ ^ (2*(n+1))).le_opNorm z)
  have e := μ.delta_return φ (2*(n+1)) 1 1
  unfold z at h
  rw [e, mul_one, Complex.norm_real, Real.norm_of_nonneg (μ.ret_pos _ _),
    norm_delta, norm_one, mul_one] at h
  exact h.trans (norm_pow_le' _ (by omega))

theorem delta_bound (hs : μ.Symmetric) (n : ℕ) (a : H) (c : ℂ) :
    ‖(μ.op φ ^ n) (delta a c)‖ ≤ μ.radius φ.ker ^ n * ‖c‖ := by
  have hr := μ.radius_nonneg φ.ker
  cases n with
  | zero => simp
  | succ n =>
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [μ.delta_norm φ hs, mul_pow, ← pow_mul, Nat.mul_comm (n+1) 2, ← μ.test_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg (μ.ret_pos _ _) _) (μ.test_le _ _) _)
      (sq_nonneg _)

private lemma dyadic_growth (hs : μ.Symmetric) (x : Space H) (hx : 0 < ‖x‖)
    (a : ℝ) (ha : 0 ≤ a) (h : a * ‖x‖ ≤ ‖μ.op φ x‖) (k : ℕ) :
    a ^ (2^k : ℕ) * ‖x‖ ≤ ‖(μ.op φ ^ (2^k : ℕ)) x‖ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ']
    apply le_of_mul_le_mul_left _ hx
    calc
      _ = (a ^ (2^k : ℕ) * ‖x‖)^2 := by rw [Nat.mul_comm 2, pow_mul, mul_pow]; ring
      _ ≤ ‖(μ.op φ ^ (2^k : ℕ)) x‖^2 := pow_le_pow_left₀ (by positivity) ih _
      _ = ‖⟪x, (μ.op φ ^ (2 * 2^k : ℕ)) x⟫_ℂ‖ := by
        rw [μ.square_inner φ hs, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := norm_inner_le_norm _ _

/-- Exponential growth on any one test would persist along dyadic powers. -/
theorem norm_le_of_orbit_bound (hs : μ.Symmetric) (x : Space H)
    (C : ℝ) (hc : ∀ n : ℕ, ‖(μ.op φ ^ n) x‖ ≤ μ.radius φ.ker ^ n * C) :
    ‖μ.op φ x‖ ≤ μ.radius φ.ker * ‖x‖ := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx := norm_pos_iff.mpr h0
  by_contra! h
  let a := ‖μ.op φ x‖ / ‖x‖
  have hr : μ.radius φ.ker < a := (lt_div_iff₀ hx).mpr h
  have hn := μ.radius_nonneg φ.ker
  have ha := hn.trans_lt hr
  have he : a * ‖x‖ ≤ ‖μ.op φ x‖ := (div_mul_cancel₀ _ hx.ne').le
  have bound : ∀ k : ℕ, ‖x‖ ≤ (μ.radius φ.ker / a) ^ (2^k : ℕ) * C := by
    intro k
    have h' := (μ.dyadic_growth φ hs x hx a ha.le he k).trans (hc (2^k))
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀' (pow_pos ha _)).mpr h'
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hn ha.le)
    ((div_lt_one ha).mpr hr)).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have le := ge_of_tendsto (ht.mul_const C) (Eventually.of_forall bound)
  rw [zero_mul] at le
  exact hx.not_ge le

/-- Return formula for the norm of regular convolution, uniformly valid
for arbitrary target groups, with multiplicities retained under projection. -/
theorem radius_eq_norm (hs : μ.Symmetric) : μ.radius φ.ker = ‖μ.op φ‖ := by
  refine le_antisymm (μ.radius_le_norm φ) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (μ.radius_nonneg _) fun x => ?_
  let y (s : Finset H) := ∑ a ∈ s, delta a (x a)
  have hy : Tendsto y atTop (𝓝 x) := lp.hasSum_single (by simp) x
  refine le_of_tendsto_of_tendsto (((μ.op φ).continuous.tendsto x).comp hy).norm
    (hy.norm.const_mul _) (Eventually.of_forall fun s => ?_)
  apply μ.norm_le_of_orbit_bound φ hs (y s) (∑ a ∈ s, ‖x a‖)
  intro n
  unfold y
  rw [map_sum, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => μ.delta_bound φ hs n a (x a))


/-- The equality for the quotient by a specified normal subgroup. -/
theorem radius_quotient (hs : μ.Symmetric) (N : Subgroup G) [N.Normal] :
    μ.radius N = ‖μ.op (QuotientGroup.mk' N)‖ := by
  simpa using μ.radius_eq_norm (QuotientGroup.mk' N) hs



section Mesh
variable {K : Type} [Group K]

omit [Group H] in
private lemma has_mass (x : Space H) :
    HasSum (fun a => ‖x a‖^2) (‖x‖^2) := by
  simpa [Real.rpow_two] using lp.hasSum_norm (by simp) x

/-- Elementary tensor in counting-measure ℓ². -/
def tensor (x : Space H) (y : Space K) : Space (H × K) :=
  ⟨fun z => x z.1 * y z.2, by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa [Real.rpow_two, norm_mul, mul_pow] using
      summable_mul_of_summable_norm (has_mass x).summable.norm (has_mass y).summable.norm⟩

omit [Group H] [Group K] in
theorem tensor_inner (x x' : Space H) (y y' : Space K) :
    ⟪tensor x y, tensor x' y'⟫_ℂ = ⟪x,x'⟫_ℂ * ⟪y,y'⟫_ℂ := by
  simp only [lp.inner_eq_tsum]
  rw [tsum_mul_tsum_of_summable_norm (lp.summable_inner (𝕜 := ℂ) x x').norm
    (lp.summable_inner (𝕜 := ℂ) y y').norm]
  refine tsum_congr fun z => ?_
  simp only [tensor, RCLike.inner_apply, map_mul]
  ring

omit [Group H] [Group K] in
theorem tensor_norm (x : Space H) (y : Space K) : ‖tensor x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := tensor_inner x x y y
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
  exact h

def barred (x : Space H) : Space H :=
  ⟨fun a => conj (x a), by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa using (memℓp_gen_iff (by simp)).mp (lp.memℓp x)⟩

omit [Group H] in
theorem barred_norm (x : Space H) : ‖barred x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (has_mass (barred x)).unique ?_
  simpa [barred] using has_mass x

theorem shifted_bar (x y : Space H) (g : H) :
    ⟪rightRegular g (barred x), barred y⟫_ℂ = conj ⟪rightRegular g x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.conj_tsum]
  simp [barred, RCLike.inner_apply]

theorem shifted_tensor (x x' : Space H) (y y' : Space K) (g : H) (h : K) :
    ⟪rightRegular (g,h) (tensor x y), tensor x' y'⟫_ℂ =
      ⟪rightRegular g x,x'⟫_ℂ * ⟪rightRegular h y,y'⟫_ℂ :=
  tensor_inner (rightRegular g x) x' (rightRegular h y) y'

theorem rightRegular_norm (x : Space H) (g : H) : ‖rightRegular g x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (has_mass (rightRegular g x)).tsum_eq, ← (has_mass x).tsum_eq]
  exact (Equiv.mulRight g).tsum_eq (fun a => ‖x a‖^2)

theorem score_le (x y : Space H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (g : H) :
    (⟪rightRegular g x,y⟫_ℂ).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [rightRegular_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

theorem op_score_le (x y : Space H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (⟪μ.op φ x,y⟫_ℂ).re ≤ ‖μ.op φ‖ := by
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans
    (((μ.op φ).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))

theorem near_score {r : ℝ} (hr : r < ‖μ.op φ‖) :
    ∃ x y : Space H, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r < (⟪μ.op φ x,y⟫_ℂ).re := by
  obtain ⟨x,hx,h⟩ := (μ.op φ).exists_lt_apply_of_lt_opNorm hr
  let z := μ.op φ x
  by_cases hz : z = 0
  · refine ⟨x,0,hx.le,by simp,?_⟩
    change r < ‖z‖ at h
    simpa [hz] using h
  have hn := norm_pos_iff.mpr hz
  refine ⟨x, ((‖z‖⁻¹ : ℝ) : ℂ) • z, hx.le, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  · change r < (⟪z, _⟫_ℂ).re
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change r < (((‖z‖⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ)^2).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, sq,
      ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    exact h


lemma op_score (x y : Space H) :
    (⟪μ.op φ x,y⟫_ℂ).re = ∑ i, μ.p i * (⟪rightRegular (φ (μ.step i)) x,y⟫_ℂ).re := by
  rw [μ.op_inner, Complex.re_sum]
  simp [Complex.mul_re]

private lemma pair_scores (a b : ℂ) (ha : a.re ≤ 1) (hb : b.re ≤ 1) :
    2 * (a.re + b.re - 1) ≤ (a*b).re + (a * conj b).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Two complex product tests suffice. Conjugating the second pair
cancels the imaginary cross terms, so positivity of the tests is unnecessary. -/
lemma tensor_scores (ψ : G →* K) (x y : Space H) (z t : Space K)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    (⟪μ.op φ x,y⟫_ℂ).re + (⟪μ.op ψ z,t⟫_ℂ).re - 1 ≤ ‖μ.op (φ.prod ψ)‖ := by
  have b₁ := μ.op_score_le (φ.prod ψ) (tensor x z) (tensor y t)
    (by rw [tensor_norm]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hz)
    (by rw [tensor_norm]; exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ht)
  have b₂ := μ.op_score_le (φ.prod ψ) (tensor x (barred z)) (tensor y (barred t))
    (by rw [tensor_norm, barred_norm]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hz)
    (by rw [tensor_norm, barred_norm]; exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ht)
  have hb : 2 * ((⟪μ.op φ x,y⟫_ℂ).re + (⟪μ.op ψ z,t⟫_ℂ).re - 1) ≤
      (⟪μ.op (φ.prod ψ) (tensor x z),tensor y t⟫_ℂ).re +
      (⟪μ.op (φ.prod ψ) (tensor x (barred z)),tensor y (barred t)⟫_ℂ).re := by
    simp only [μ.op_score, MonoidHom.prod_apply, shifted_tensor, shifted_bar]
    rw [← μ.total, ← sum_add_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have e := mul_le_mul_of_nonneg_left
      (pair_scores _ _ (score_le x y hx hy (φ (μ.step i))) (score_le z t hz ht (ψ (μ.step i))))
      (μ.pos i)
    linarith
  linarith

theorem norm_mesh (ψ : G →* K) :
    ‖μ.op φ‖ + ‖μ.op ψ‖ - 1 ≤ ‖μ.op (φ.prod ψ)‖ := by
  by_contra! h
  let ε := (‖μ.op φ‖ + ‖μ.op ψ‖ - 1 - ‖μ.op (φ.prod ψ)‖) / 3
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨x,y,hx,hy,e⟩ := μ.near_score φ (sub_lt_self _ hp)
  obtain ⟨z,t,hz,ht,d⟩ := μ.near_score ψ (sub_lt_self _ hp)
  have hb := μ.tensor_scores φ ψ x y z t hx hy hz ht
  unfold ε at *
  linarith

/-- Mesh inequality directly on the kernel lattice. -/
theorem mesh (hs : μ.Symmetric) (A B : Subgroup G) [A.Normal] [B.Normal] :
    μ.radius A - μ.radius (A ⊓ B) ≤ 1 - μ.radius B := by
  have h := μ.norm_mesh (QuotientGroup.mk' A) (QuotientGroup.mk' B)
  rw [← μ.radius_eq_norm _ hs, ← μ.radius_eq_norm _ hs, ← μ.radius_eq_norm _ hs,
    MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk'] at h
  linarith

end Mesh


/-- The ambient representation may contain arbitrary extra left cosets.
Any common unit test gives a lower bound on the image radius. -/
theorem radius_of_test (hs : μ.Symmetric) (x : Space H) (hx : ‖x‖ = 1)
    (r : ℝ) (ht : ∀ i, r ≤ (⟪rightRegular (φ (μ.step i)) x,x⟫_ℂ).re) :
    r ≤ μ.radius φ.ker := by
  rw [μ.radius_eq_norm φ hs]
  refine le_trans ?_ (μ.op_score_le φ x x hx.le hx.le)
  rw [μ.op_score]
  calc
    r = ∑ i, μ.p i * r := by rw [← sum_mul, μ.total, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (μ.pos i)

/-- Finite targets have norm one, regardless of projected step coincidences. -/
theorem radius_finite (hs : μ.Symmetric) [Finite H] : μ.radius φ.ker = 1 := by
  let _ := Fintype.ofFinite H
  let x : Space H := ⟨fun _ => 1, by
    apply (memℓp_gen_iff (by simp)).mpr
    exact (hasSum_fintype _).summable⟩
  have he : μ.op φ x = x := by
    apply lp.ext
    funext a
    rw [μ.op_apply]
    simp [x, ← Complex.ofReal_sum, μ.total]
  have hx : x ≠ 0 := by
    intro h
    have h' := congrArg (fun z : Space H => z 1) h
    exact one_ne_zero (show (1 : ℂ) = 0 from h')
  refine le_antisymm (μ.radius_le_one _) ?_
  rw [μ.radius_eq_norm φ hs]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [one_mul]
  exact (congrArg norm he).ge.trans ((μ.op φ).le_opNorm x)

/-- Appending any finite factor preserves the radius. -/
theorem finite_join (hs : μ.Symmetric) [Finite H] (A : Subgroup G) [A.Normal] :
    μ.radius (A ⊓ φ.ker) = μ.radius A := by
  have h := μ.mesh hs A φ.ker
  rw [μ.radius_finite φ hs] at h
  exact le_antisymm (μ.radius_mono inf_le_left) (by linarith)


end Cayley.Walk

namespace Cayley.Convolution
variable {G H J : Type} [Group G] [Group H]

/-- Restrict to one fiber of a map, without choosing a section. -/
abbrev Level {A B : Type} (q : A → B) (b : B) := {a : A // q a = b}

def restriction {A B : Type} (q : A → B) (b : B) :
    Space A →ₗ[ℂ] Space (Level q b) where
  toFun x := ⟨fun a => x a.1, by
    apply (memℓp_gen_iff (by simp)).mpr
    exact ((memℓp_gen_iff (by simp)).mp (lp.memℓp x)).comp_injective Subtype.val_injective⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem restriction_mass {A B : Type} (q : A → B) (x : Space A) :
    HasSum (fun b => ‖restriction q b x‖^2) (‖x‖^2) := by
  have h := (Walk.has_mass x).tsum_fiberwise q
  convert h using 1
  funext b
  exact (Walk.has_mass (restriction q b x)).tsum_eq.symm

/-- Collapse a vector by taking its Hilbert norm over every fiber. -/
def collapse {A B : Type} (q : A → B) (x : Space A) : Space B :=
  ⟨fun b => (‖restriction q b x‖ : ℂ), by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa [Real.rpow_two] using (restriction_mass q x).summable⟩

@[simp] theorem collapse_apply {A B : Type} (q : A → B) (x : Space A) (b : B) :
    collapse q x b = (‖restriction q b x‖ : ℂ) := rfl

@[simp] theorem collapse_norm {A B : Type} (q : A → B) (x : Space A) :
    ‖collapse q x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (Walk.has_mass _).unique ?_
  simpa using restriction_mass q x

variable (q : G →* H)

private def stepEquiv (b : H) (g : G) : Level q b ≃ Level q (b * q g) where
  toFun a := ⟨a.1 * g, by rw [map_mul, a.2]⟩
  invFun a := ⟨a.1 * g⁻¹, by rw [map_mul, map_inv, a.2]; simp⟩
  left_inv a := Subtype.ext (by simp)
  right_inv a := Subtype.ext (by simp)

private theorem restriction_shift (b : H) (g : G) (x : Space G) :
    ‖restriction q b (rightRegular g x)‖ = ‖restriction q (b*q g) x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (Walk.has_mass _).tsum_eq, ← (Walk.has_mass _).tsum_eq]
  exact (stepEquiv q b g).tsum_eq (fun a => ‖x a.1‖^2)

/-- Norm comparison for arbitrary complex coefficients against the
pushforward of their absolute values. No injectivity on the support,
surjectivity of q or symmetry of the law is assumed. -/
theorem quotient_bound (S : Finset J) (g : J → G) (f : J → ℂ) :
    ‖pushOp S g f‖ ≤ ‖pushOp S (q ∘ g) (fun j => (‖f j‖ : ℂ))‖ := by
  let T := pushOp S (q ∘ g) (fun j => (‖f j‖ : ℂ))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h : ∀ b : H, ‖collapse q (pushOp S g f x) b‖ ≤ ‖T (collapse q x) b‖ := by
    intro b
    have e : T (collapse q x) b =
        ((∑ j ∈ S, ‖f j‖ * ‖restriction q (b * q (g j)) x‖ : ℝ) : ℂ) := by
      simp [T]
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), collapse_apply,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    simp only [pushOp, sum_apply, smul_apply, map_sum, map_smul]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, restriction_shift]
    exact le_rfl
  have e := (lp.norm_mono (by simp) h).trans (T.le_opNorm (collapse q x))
  simpa only [collapse_norm] using e




private abbrev cosetProjection : H → H ⧸ q.range := QuotientGroup.mk

private def param (hq : Function.Injective q) (b : H ⧸ q.range) :
    G ≃ Level (cosetProjection q) b := by
  have out : cosetProjection q b.out = b := Quotient.out_eq' _
  let f : G → Level (cosetProjection q) b := fun g => ⟨b.out * q g, by
    refine Eq.trans ?_ out
    apply QuotientGroup.eq.mpr
    exact ⟨g⁻¹, by simp⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact hq (mul_left_cancel (show b.out * q x = b.out * q y from congrArg Subtype.val h))
  · intro y
    have e : cosetProjection q b.out = cosetProjection q y.1 := out.trans y.2.symm
    obtain ⟨g,hg⟩ := QuotientGroup.eq.mp e
    exact ⟨g,Subtype.ext (by change b.out * q g = _; rw [hg]; simp)⟩

private def pull (hq : Function.Injective q) (b : H ⧸ q.range) (x : Space H) : Space G :=
  ⟨fun g => x (b.out * q g), by
    apply (memℓp_gen_iff (by simp)).mpr
    exact ((memℓp_gen_iff (by simp)).mp (lp.memℓp x)).comp_injective
      ((mul_right_injective b.out).comp hq)⟩

private theorem norm_pull (hq : Function.Injective q) (b : H ⧸ q.range) (x : Space H) :
    ‖pull q hq b x‖ = ‖restriction (cosetProjection q) b x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  apply (Walk.has_mass _).unique
  exact (param q hq b).hasSum_iff.mpr (Walk.has_mass (restriction (cosetProjection q) b x))

private theorem pull_action (hq : Function.Injective q) (S : Finset J)
    (g : J → G) (f : J → ℂ) (b : H ⧸ q.range) (x : Space H) :
    pull q hq b (pushOp S (q ∘ g) f x) = pushOp S g f (pull q hq b x) := by
  apply lp.ext
  funext a
  change pushOp S (q ∘ g) f x (b.out * q a) = _
  rw [pushOp_apply, pushOp_apply]
  refine sum_congr rfl fun i _ => ?_
  change f i * x (b.out * q a * q (g i)) = f i * x (b.out * q (a * g i))
  rw [map_mul, mul_assoc]

theorem subgroup_upper (hq : Function.Injective q) (S : Finset J) (g : J → G) (f : J → ℂ) :
    ‖pushOp S (q ∘ g) f‖ ≤ ‖pushOp S g f‖ := by
  let T := pushOp S g f
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h : ∀ b, ‖collapse (cosetProjection q) (pushOp S (q ∘ g) f x) b‖ ≤
      ‖(((‖T‖ : ℂ) • collapse (cosetProjection q) x : Space (H ⧸ q.range)) b)‖ := by
    intro b
    change _ ≤ ‖(‖T‖ : ℂ) * collapse (cosetProjection q) x b‖
    simp only [collapse_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), ← norm_pull q hq, pull_action]
    exact T.le_opNorm _
  have hb := lp.norm_mono (by simp) h
  rw [collapse_norm, norm_smul, collapse_norm, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact hb

private lemma extend_mass (hq : Function.Injective q) (x : Space G) :
    HasSum (fun h => ‖Function.extend q x (fun _ => (0 : ℂ)) h‖^2) (‖x‖^2) := by
  refine (hq.hasSum_iff ?_).mp ?_
  · intro a ha
    simp [Function.extend_apply' _ _ a ha]
  · simpa [Function.comp_def, hq.extend_apply] using Walk.has_mass x

theorem subgroup_lower (hq : Function.Injective q) (S : Finset J) (g : J → G) (f : J → ℂ) :
    ‖pushOp S g f‖ ≤ ‖pushOp S (q ∘ g) f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : Space H := ⟨Function.extend q x (fun _ => 0), by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa [Real.rpow_two] using (extend_mass q hq x).summable⟩
  have hy : ‖y‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((Walk.has_mass y).unique (extend_mass q hq x))
  have act : ∀ a, pushOp S (q ∘ g) f y (q a) = pushOp S g f x a := by
    intro a
    rw [pushOp_apply, pushOp_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, ← map_mul]
    exact congrArg (f i * ·) (hq.extend_apply x (fun _ => 0) _)
  have lower : ‖pushOp S g f x‖ ≤ ‖pushOp S (q ∘ g) f y‖ := by
    refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg _) fun s => ?_
    have h := lp.sum_rpow_le_norm_rpow (by simp) (pushOp S (q ∘ g) f y) (s.image q)
    rw [sum_image hq.injOn] at h
    simpa only [act] using h
  exact lower.trans (hy ▸ (pushOp S (q ∘ g) f).le_opNorm y)

/-- Extension to an ambient group does not change the operator norm. -/
theorem subgroup_norm (hq : Function.Injective q) (S : Finset J) (g : J → G) (f : J → ℂ) :
    ‖pushOp S (q ∘ g) f‖ = ‖pushOp S g f‖ :=
  le_antisymm (subgroup_upper q hq S g f) (subgroup_lower q hq S g f)

end Cayley.Convolution

namespace Cayley.Convolution
variable {G J : Type} [Group G]

theorem pushOp_congr (S : Finset J) {g h : J → G} (f : J → ℂ)
    (he : ∀ i ∈ S, g i = h i) : pushOp S g f = pushOp S h f := by
  exact sum_congr rfl fun i hi => by rw [he i hi]

private theorem translate_le (S : Finset J) (g : J → G) (f : J → ℂ) (h : G) :
    ‖pushOp S (fun i => g i * h) f‖ ≤ ‖pushOp S g f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have e : pushOp S (fun i => g i * h) f x = pushOp S g f (rightRegular h x) := by
    apply lp.ext
    funext a
    simp only [pushOp_apply, rightRegular_apply, mul_assoc]
  rw [e, ← Walk.rightRegular_norm x h]
  exact (pushOp S g f).le_opNorm _

theorem translate_norm (S : Finset J) (g : J → G) (f : J → ℂ) (h : G) :
    ‖pushOp S (fun i => g i * h) f‖ = ‖pushOp S g f‖ := by
  refine le_antisymm (translate_le S g f h) ?_
  simpa only [mul_inv_cancel_right] using translate_le S (fun i => g i * h) f h⁻¹

/-- Pass to labels at a common starting vertex. We translate on the
right by an ambient permutation carrying the endpoint back to the start.
Its labels are all trivial, so there is no new syllable to remove. -/
theorem label_bound {X H J : Type} [Group H] (S : Finset J) (W : J → Wreath X H)
    (f : J → ℂ) (x y : X) (he : ∀ j ∈ S, (W j).perm x = y) :
    ‖pushOp S W f‖ ≤ ‖pushOp S (fun j => (W j).label x) (fun j => (‖f j‖ : ℂ))‖ := by
  let h : Wreath X H := ⟨Equiv.swap x y, fun _ => 1⟩
  have hp : h.perm x = y := Equiv.swap_apply_left _ _
  let U := Wreath.stabilizer (J := H) x
  let u : J → U := fun j => if hj : j ∈ S then
      Wreath.translate ((he j hj).trans hp.symm) else 1
  have e₁ : ∀ j ∈ S, (U.subtype ∘ u) j = W j * h⁻¹ := by
    intro j hj
    simp only [Function.comp_apply, u, dite_eq_left hj]
    rfl
  have e₂ : ∀ j ∈ S, (Wreath.evaluate x ∘ u) j = (W j).label x := by
    intro j hj
    simp only [Function.comp_apply, u, dite_eq_left hj, Wreath.evaluate_translate]
    simp [h]
  rw [← translate_norm S W f h⁻¹, ← pushOp_congr S f e₁,
    subgroup_norm U.subtype U.subtype_injective, ← pushOp_congr S _ e₂]
  exact quotient_bound (Wreath.evaluate x) S u f

end Cayley.Convolution
