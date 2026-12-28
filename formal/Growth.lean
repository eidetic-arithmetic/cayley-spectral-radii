import Diagonal
import Mathlib.Analysis.SpecificLimits.Normed

/-! Choosing the cutting parameters and the size of the diagonal.
We use n = k t. This removes floors before estimating the exponential term.
No polynomial prefactor needs to be uniform in the cutting parameters. -/
noncomputable section
open Filter
open scoped Topology
namespace Cayley.Diagonal

private def Slow (f : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 1 < b → Tendsto (fun t => f t / b^t) atTop (𝓝 0)

private lemma Slow.const (c : ℝ) : Slow (fun _ => c) := by
  intro b hb
  simpa [div_eq_mul_inv] using (tendsto_pow_const_div_const_pow_of_one_lt 0 hb).const_mul c

private lemma Slow.index : Slow (fun t => (t : ℝ)) := by
  intro b hb
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hb

private lemma Slow.add {f g : ℕ → ℝ} (hf : Slow f) (hg : Slow g) :
    Slow fun t => f t + g t := by
  intro b hb
  simpa only [add_div,add_zero] using (hf b hb).add (hg b hb)

private lemma Slow.mul {f g : ℕ → ℝ} (hf : Slow f) (hg : Slow g) :
    Slow fun t => f t * g t := by
  intro b hb
  have hp : 1 < Real.sqrt b := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using hb
  have h := (hf _ hp).mul (hg _ hp)
  simpa only [div_mul_div_comm, ← mul_pow, Real.mul_self_sqrt (by linarith : 0 ≤ b),
    mul_zero] using h

private lemma Slow.pow {f : ℕ → ℝ} (hf : Slow f) (n : ℕ) :
    Slow fun t => f t ^ n := by
  induction n with
  | zero => simpa using Slow.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private def major (r N k L : ℕ) : ℝ :=
  ((N+1 : ℕ) : ℝ) * (((2*r : ℕ) : ℝ)^((k-1)*L+k) +
    count r N k L * ((k:ℝ) + 1 + k))

private lemma slow_major (r K k L : ℕ) : Slow (fun t => major r (K*(k*t)) k L) := by
  unfold major count
  push_cast
  have h := ((Slow.const K).mul ((Slow.const k).mul Slow.index)).add (Slow.const 1)
  exact h.mul ((Slow.const _).add ((((Slow.const _).mul (h.pow 3)).pow _).mul
    (Slow.const _) |>.mul (Slow.const _)))

private lemma major_bound (r K k L t : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    cost r (K*(k*t)) k L ≤ major r (K*(k*t)) k L * (((2*r:ℕ):ℝ)^K)^t := by
  let b : ℝ := ((2*r : ℕ):ℝ)
  have hb : 1 ≤ b := by unfold b; exact_mod_cast (by omega : 1 ≤ 2*r)
  have ht : 1 ≤ (b^K)^t := one_le_pow₀ (one_le_pow₀ hb)
  have root : Real.sqrt (↑((2*r)^(K*(k*t)/k) : ℕ)) ≤ (b^K)^t := by
    rw [show K*(k*t) = K*t*k by ring, Nat.mul_div_cancel _ (by omega : 0 < k),
      Nat.cast_pow, pow_mul]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by change (b^K)^t ≤ _; nlinarith⟩
  unfold cost width charge major
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,mul_assoc]
  refine add_le_add (le_mul_of_one_le_right (by positivity) ht) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) ht)
    (mul_le_mul_of_nonneg_left root (by positivity))


/-- The exponential loss in one ball estimate can simultaneously be made
arbitrarily small after roots and compatible with all individual tests.
The power n can be required to exceed any prescribed threshold. -/
theorem parameters (q r K M : ℕ) (hr : 2 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ k L n : ℕ, 2 ≤ k ∧ 2 ≤ L ∧ M < n ∧
      q * ((K:ℝ)^2 * (4 * ((k-1 : ℕ) : ℝ) / L)) < ε ∧
      Real.sqrt (q.factorial : ℝ) * cost r (K*n) k L ^ q ≤ (1+ε/2)^n := by
  let b : ℝ := (((2*r : ℕ) : ℝ)^K)^q
  have hpos : 0 < b := by unfold b; positivity
  have one : 1 < 1 + ε/2 := by linarith
  obtain ⟨k,hk,large⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_atTop_of_one_lt one).eventually (eventually_gt_atTop b))).exists
  obtain ⟨L,hL,far⟩ := ((eventually_ge_atTop 2).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((q:ℝ) * (K^2 * (4 * ((k-1 : ℕ):ℝ))) / ε)))).exists
  have hd : (q:ℝ) * (K^2 * (4 * ((k-1 : ℕ) : ℝ) / L)) < ε := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (L:ℝ)), mul_comm ε]
    exact (div_lt_iff₀ he).mp far
  have h := ((Slow.const (Real.sqrt (q.factorial : ℝ))).mul
    ((slow_major r K k L).pow q)) ((1+ε/2)^k / b) ((one_lt_div hpos).mpr large)
  obtain ⟨t,ht,small⟩ := ((eventually_gt_atTop M).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have ht' := (div_lt_one (pow_pos (div_pos (pow_pos (by linarith) k) hpos) t)).mp small
  rw [div_pow,lt_div_iff₀ (pow_pos hpos _),← pow_mul] at ht'
  refine ⟨k,L,k*t,hk,hL,ht.trans_le (Nat.le_mul_of_pos_left _ (by omega)),hd,?_⟩
  have hn : 0 ≤ cost r (K*(k*t)) k L := by unfold cost width charge; positivity
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn (major_bound r K k L t hk hr) q) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc, ← pow_mul, mul_comm t q, pow_mul]
  simp only [pow_mul] at ht' ⊢
  exact ht'.le

end Cayley.Diagonal
