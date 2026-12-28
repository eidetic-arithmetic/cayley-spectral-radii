import Tree
import FreeBall
import Diagonal
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Strict rational cuts by integer tests on finite wreath labels

The lower cut uses the even returns themselves. The upper cut uses the
same integers multiplied by the square of the ball norm constant. Both
tests retain all labelled words, including repetitions after projection.
-/

namespace Cayley.Cuts

open Finset Filter Convolution
open scoped Topology

variable {I G : Type} [Fintype I] [Group G] {q r : ℕ}

abbrev Target (q r : ℕ) := Wreath (Fin q) (FreeGroup (Fin r))

/-- Finite identity test for a tuple of reduced free words and a permutation. -/
def identity (g : Target q r) : Bool :=
  decide (∀ x, g.perm x = x ∧ g.label x = 1)

theorem identity_iff (g : Target q r) : identity g ↔ g = 1 := by
  simp only [identity,decide_eq_true_eq]
  constructor
  · exact fun h => Wreath.ext (fun x => (h x).1) (fun x => (h x).2)
  · rintro rfl
    simp

/-- This count only requires the finite tuple of projected steps. -/
def returns (s : I → Target q r) (t : ℕ) : ℕ :=
  (univ.filter fun w : Fin (2*t) → I => identity ((List.ofFn fun i => s (w i)).prod)).card

/-- Integer multiplicities can be counted without expanding a repeated-step
alphabet. In particular weight zero contributes no returning words. -/
def weightedReturns (s : I → Target q r) (w : I → ℕ) (t : ℕ) : ℕ :=
  ∑ z : Fin (2*t) → I, if identity ((List.ofFn fun i => s (z i)).prod) then
    ∏ i, w (z i) else 0

def loss (q K t : ℕ) := q.factorial * (K*t + 1) ^ (3*q)

noncomputable section
open scoped Classical

variable (μ : Walk G I) (π : G →* Target q r)

theorem probability (f : I → G) (hd : 2 ≤ Fintype.card I) (t : ℕ) :
    (Tree.walk f hd).ret π.ker (2*t) =
      (returns (π ∘ f) t : ℝ) / (Fintype.card I : ℝ) ^ (2*t) := by
  unfold Walk.ret
  rw [returns, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  simp [Walk.word, Walk.mass, Tree.walk, MonoidHom.mem_ker, identity_iff, map_list_prod,
    List.map_ofFn, Function.comp_def]

private theorem wreath_ball [NeZero q] (N : ℕ) (S : Finset (Target q r))
    (hS : ∀ v ∈ S, ∀ x, (v.label x).toWord.length ≤ N) :
    Bound S (MonoidHom.id _) (Real.sqrt (q.factorial : ℝ) *
      (((N : ℝ)+1) * Real.sqrt (N+1)) ^ q) := by
  let p := MonoidHom.id (FreeGroup (Fin r))
  have hb : ∀ B : Finset (FreeGroup (Fin r)), (∀ g ∈ B, g.toWord.length ≤ N) →
      Bound B p (((N:ℝ)+1) * Real.sqrt (N+1)) :=
    fun B h f => Convolution.Free.ball_bound B f N h
  have h := wreath_bound (ψ := p) (by positivity : 0 ≤ ((N:ℝ)+1) * Real.sqrt (N+1))
    (fun g => g.toWord.length ≤ N) hb S id Function.injective_id.injOn hS
  rw [Fintype.card_fin] at h
  exact h

/-- Rapid decay on the entire support of a power of the projected walk. -/
theorem rd (hs : μ.Symmetric) (hq : 0 < q) (K : ℕ)
    (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K) (t : ℕ) (ht : 0 < t) :
    μ.radius π.ker ^ (2*t) ≤ (loss q K t : ℝ) * μ.ret π.ker (2*t) := by
  have : NeZero q := ⟨hq.ne'⟩
  let S := univ.image (fun w : Fin t → I => π (μ.word w))
  have mem (w : Fin t → I) : π (μ.word w) ∈ S := mem_image_of_mem _ (mem_univ w)
  have len : ∀ v ∈ S, ∀ x, (v.label x).toWord.length ≤ K*t := by
    intro v hv x
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact Diagonal.word_length μ π hK w x
  let u := ((K*t : ℕ):ℝ) + 1
  let D := Real.sqrt (q.factorial : ℝ) * (u * Real.sqrt u)^q
  have hw : μ.radius π.ker ^ t ≤ D * ‖(μ.op π ^ t) (Walk.delta 1 1)‖ := by
    rw [μ.radius_eq_norm π hs]
    refine (symmetric_norm_pow _ (μ.op_symm _ hs) ht.ne').trans ?_
    have h := μ.push_power π (MonoidHom.id _) mem
    rw [MonoidHom.id_comp] at h
    conv_lhs => rw [h]
    refine (wreath_ball _ S len _).trans ?_
    exact mul_le_mul_of_nonneg_left (column_bound ((μ.op π ^ t) (Walk.delta 1 1)) S) (by positivity)
  have hd : D^2 = (loss q K t : ℝ) := by
    unfold D loss
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm q 2, pow_mul,
      mul_pow, Real.sq_sqrt (by unfold u; positivity)]
    unfold u
    push_cast
    rw [pow_mul]
    ring
  conv_lhs => rw [Nat.mul_comm 2 t, pow_mul]
  have b := pow_le_pow_left₀ (pow_nonneg (μ.radius_nonneg _) _) hw 2
  rw [mul_pow,hd,μ.delta_norm π hs,norm_one,one_pow,mul_one] at b
  exact b


theorem test_upper (N : Subgroup G) (t : ℕ) (ht : 0 < t) :
    μ.ret N (2*t) ≤ μ.radius N ^ (2*t) := by
  cases t with
  | zero => contradiction
  | succ n =>
    rw [← μ.test_pow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (μ.ret_pos _ _) _) (μ.test_le _ _) _

theorem lower_real (N : Subgroup G) {z : ℝ} (hz : 0 ≤ z) :
    z < μ.radius N ↔ ∃ t : ℕ, 0 < t ∧ z^(2*t) < μ.ret N (2*t) := by
  constructor
  · intro h
    by_contra! h'
    refine h.not_ge (ciSup_le fun n => ?_)
    have hn : 0 ≤ μ.test N n := Real.rpow_nonneg (μ.ret_pos _ _) _
    apply (pow_le_pow_iff_left₀ hn hz
      (by omega : 2*(n+1) ≠ 0)).mp
    rw [μ.test_pow]
    exact h' _ (by omega)
  · rintro ⟨t,ht,h⟩
    exact (pow_lt_pow_iff_left₀ hz (μ.radius_nonneg _) (by omega : 2*t ≠ 0)).mp
      (h.trans_le (test_upper μ N t ht))

/-- Exponential decay strictly dominates the loss even for K = 0. -/
private theorem loss_small (q K : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∀ᶠ t in atTop, (loss q K t : ℝ) * x^(2*t) < y^(2*t) := by
  let C := (q.factorial : ℝ) * (K + 1 : ℝ)^(3*q)
  have hy := hx.trans_lt h
  have h' : (x / y)^2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hy).mpr h) (by decide)
  have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one (3*q)
    (sq_nonneg _) h').const_mul C
  rw [mul_zero] at h0
  filter_upwards [eventually_ge_atTop 1, h0.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hb
  have hl : (loss q K t : ℝ) ≤ C * (t:ℝ)^(3*q) := by
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    unfold loss C
    push_cast
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by nlinarith) _) (by positivity)
  rw [← div_lt_one (by positivity : 0 < y^(2*t)), mul_div_assoc, ← div_pow, pow_mul]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_lt
    (by rw [mul_assoc]; exact hb)


theorem upper_real (hs : μ.Symmetric) (hq : 0 < q) (K : ℕ)
    (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K) {z : ℝ} (hz : 0 ≤ z) :
    μ.radius π.ker < z ↔
      ∃ t : ℕ, 0 < t ∧ (loss q K t : ℝ) * μ.ret π.ker (2*t) < z^(2*t) := by
  constructor
  · intro h
    obtain ⟨t,ht,hb⟩ := ((eventually_gt_atTop 0).and
      (loss_small q K (μ.radius_nonneg π.ker) h)).exists
    exact ⟨t,ht,(mul_le_mul_of_nonneg_left (test_upper μ π.ker t ht)
      (by positivity)).trans_lt hb⟩
  · rintro ⟨t,ht,h⟩
    exact (pow_lt_pow_iff_left₀ (μ.radius_nonneg _) hz (by omega : 2*t ≠ 0)).mp
      ((rd μ π hs hq K hK t ht).trans_lt h)

variable (f : I → G) (hd : 2 ≤ Fintype.card I) (a b : ℕ)

/-- Exact strict lower cut. This implication does not use symmetry,
as the radius was defined using even return probabilities. -/
theorem lower (hb : 0 < b) :
    (a:ℝ) / b < (Tree.walk f hd).radius π.ker ↔
      ∃ t : ℕ, 0 < t ∧ (Fintype.card I * a)^(2*t) < returns (π ∘ f) t * b^(2*t) := by
  have hd' : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [lower_real _ _ (by positivity)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [probability, div_pow, div_lt_div_iff₀ (by positivity) (by positivity),
    ← mul_pow,mul_comm (a:ℝ)]
  norm_cast

/-- Exact strict upper cut with the squared rapid-decay multiplier.
There is no exception at zero, one, or any other nonnegative rational. -/
theorem upper (hs : (Tree.walk f hd).Symmetric) (hq : 0 < q) (K : ℕ)
    (hK : ∀ i x, ((π (f i)).label x).toWord.length ≤ K) (hb : 0 < b) :
    (Tree.walk f hd).radius π.ker < (a:ℝ) / b ↔
      ∃ t : ℕ, 0 < t ∧ q.factorial * (K*t+1)^(3*q) * returns (π ∘ f) t * b^(2*t) <
        (Fintype.card I * a)^(2*t) := by
  have hd' : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [upper_real _ π hs hq K hK (by positivity)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [probability, ← mul_div_assoc, div_pow, div_lt_div_iff₀ (by positivity) (by positivity),
    ← mul_pow,mul_comm (a:ℝ)]
  unfold loss
  norm_cast


/-- Nonnegative rational transition weights admit integer multiplicities
with one denominator. -/
theorem common_denominator (hr : ∀ i, ∃ a b : ℕ, 0 < b ∧ μ.p i = (a:ℝ) / b) :
    ∃ (w : I → ℕ) (D : ℕ), 0 < D ∧ ∀ i, μ.p i = (w i : ℝ) / D := by
  choose a b hb hp using hr
  let D := ∏ i, b i
  have hD : 0 < D := Finset.prod_pos fun i _ => hb i
  refine ⟨fun i => a i * (D / b i), D, hD, fun i => ?_⟩
  rw [hp, div_eq_div_iff (Nat.cast_pos.mpr (hb i) : 0 < (b i:ℝ)).ne' (by positivity : 0 < (D:ℝ)).ne']
  norm_cast
  rw [mul_assoc, Nat.div_mul_cancel (dvd_prod_of_mem b (mem_univ i))]

variable (w : I → ℕ) (D : ℕ)

theorem weighted_probability (hp : ∀ i, μ.p i = (w i : ℝ) / D) (t : ℕ) :
    μ.ret π.ker (2*t) = (weightedReturns (π ∘ μ.step) w t : ℝ) / D^(2*t) := by
  unfold Walk.ret weightedReturns
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp [Walk.word, Walk.mass, MonoidHom.mem_ker, identity_iff, map_list_prod,
    List.map_ofFn, Function.comp_def, hp, prod_div_distrib, ite_div]

theorem weighted_lower (hp : ∀ i, μ.p i = (w i : ℝ) / D) (hD : 0 < D) (hb : 0 < b) :
    (a:ℝ) / b < μ.radius π.ker ↔
      ∃ t : ℕ, 0 < t ∧ (D * a)^(2*t) < weightedReturns (π ∘ μ.step) w t * b^(2*t) := by
  rw [lower_real _ _ (by positivity)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [weighted_probability μ π w D hp, div_pow, div_lt_div_iff₀ (by positivity) (by positivity),
    ← mul_pow,mul_comm (a:ℝ)]
  norm_cast

theorem weighted_upper (hs : μ.Symmetric) (hq : 0 < q) (K : ℕ)
    (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K)
    (hp : ∀ i, μ.p i = (w i : ℝ) / D) (hD : 0 < D) (hb : 0 < b) :
    μ.radius π.ker < (a:ℝ) / b ↔
      ∃ t : ℕ, 0 < t ∧ q.factorial * (K*t+1)^(3*q) *
        weightedReturns (π ∘ μ.step) w t * b^(2*t) < (D * a)^(2*t) := by
  rw [upper_real _ π hs hq K hK (by positivity)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [weighted_probability μ π w D hp, ← mul_div_assoc, div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity), ← mul_pow, mul_comm (a:ℝ)]
  unfold loss
  norm_cast


end
end Cayley.Cuts
