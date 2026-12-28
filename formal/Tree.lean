import Norm

/-!
# Sharp tree bound on uniform inverse-labelled walks

Work directly with functions on the covering tree written as stacks of
uncancelled steps. A positive supersolution gives the upper bound for a tree.
Compactly supported radial subsolutions give the lower bound on every image.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Cayley.Tree
open Convolution

variable {I H : Type} [Fintype I] [Group H]

/-- A uniform walk on a nonempty finite label type. -/
def walk (f : I → H) (d : 2 ≤ Fintype.card I) : Walk H I where
  step := f
  p _ := (Fintype.card I : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have h : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [mul_inv_cancel₀ h.ne']

variable {f : I → H} {rev : Equiv.Perm I} {d : 2 ≤ Fintype.card I}

lemma symm (d : 2 ≤ Fintype.card I) (rev : Equiv.Perm I) (e : ∀ i, f (rev i) = (f i)⁻¹) :
    (walk f d).Symmetric := (walk f d).symmetric_of_perm rev e (fun _ => rfl)

def Reduced (rev : Equiv.Perm I) (l : List I) : Prop :=
  l.IsChain (fun a b => rev a ≠ b)

def point (f : I → H) (l : List I) := (l.map f).prod⁻¹

omit [Fintype I] in
lemma next (f : I → H) (rev : Equiv.Perm I) (e : ∀ i, f (rev i) = (f i)⁻¹)
    (l : List I) (i : I) : point f l * f i = point f (rev i :: l) := by
  simp [point,mul_inv_rev,e]

omit [Fintype I] in
lemma pop (f : I → H) (l : List I) (i : I) : point f (i :: l) * f i = point f l := by
  simp [point,mul_inv_rev,mul_assoc]

def stepRad (D : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 1
  | n+1 => (u n + (D-1) * u (n+2)) / D

def value (f : I → H) (d : 2 ≤ Fintype.card I) (x : Space H) (n : ℕ) (h : H) :=
  (((walk f d).op (MonoidHom.id H) ^ n) x h).re

lemma recurse (f : I → H) (d : 2 ≤ Fintype.card I) (x : Space H) (n : ℕ) (h : H) :
    value f d x (n+1) h = (∑ i, value f d x n (h * f i)) / (Fintype.card I : ℝ) := by
  unfold value
  rw [pow_succ', mul_apply_eq_comp, Walk.op_apply, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, walk, MonoidHom.id_apply, ← Finset.mul_sum, div_eq_mul_inv,
    mul_comm]

/-- Branching at a non-root vertex consists of one reverse step and all
the other labels. This identity handles the root separately. -/
lemma radial (rev : Equiv.Perm I) (hi : Function.Involutive rev)
    (e : ∀ i, f (rev i) = (f i)⁻¹) (d : 2 ≤ Fintype.card I)
    (g : H → ℝ) (u : ℕ → ℝ)
    (h : ∀ l : List I, Reduced rev l → u l.length ≤ g (point f l))
    (l : List I) (hl : Reduced rev l) :
    stepRad (Fintype.card I) u l.length ≤
      (∑ i, g (point f l * f i)) / (Fintype.card I : ℝ) := by
  have hd : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
  cases l with
  | nil =>
    rw [List.length_nil,stepRad,le_div_iff₀ hd,mul_comm,
      ← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => by rw [next f rev e]; exact h _ (List.isChain_singleton _))
  | cons j l =>
    have move (i : I) (hne : i ≠ j) : u (l.length+2) ≤ g (point f (j::l) * f i) := by
      rw [next f rev e]
      exact h _ (List.isChain_cons_cons.mpr ⟨by simpa only [hi i] using hne,hl⟩)
    rw [List.length_cons, stepRad,← Finset.add_sum_erase _ _ (Finset.mem_univ j),pop]
    apply div_le_div_of_nonneg_right _ hd.le
    apply add_le_add (h l (List.IsChain.tail hl))
    have ct : ((Finset.univ.erase j).card : ℝ) = (Fintype.card I : ℝ)-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Nat.cast_sub (by omega)]
      simp
    rw [← ct,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i h => move i (Finset.mem_erase.mp h).1

lemma linear (D a : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    stepRad D (fun j => a * u j) n = a * stepRad D u n := by
  cases n <;> simp only [stepRad]; ring

def edge (D : ℝ) := 2 * Real.sqrt (D-1) / D

lemma super (D : ℝ) (hd : 2 ≤ D) (k : ℕ) :
    stepRad D (fun j => 1 / Real.sqrt (D-1) ^ j) k ≤
      edge D * (1 / Real.sqrt (D-1) ^ k) := by
  let q := Real.sqrt (D-1)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have eq : q ^ 2 = D-1 := Real.sq_sqrt (by linarith)
  have hp : 0 < D := by linarith
  change stepRad D (fun j => 1 / q ^ j) k ≤ 2*q / D * (1 / q ^ k)
  cases k with
  | zero =>
    rw [stepRad,pow_zero,pow_one]
    field_simp
    nlinarith
  | succ k =>
    rw [stepRad,← eq,pow_add,pow_succ]
    field_simp
    rw [pow_succ]; linarith

theorem upper (f : I → H) (rev : Equiv.Perm I) (hi : Function.Involutive rev)
    (e : ∀ i, f (rev i) = (f i)⁻¹) (d : 2 ≤ Fintype.card I)
    (tree : ∀ l, Reduced rev l → l ≠ [] → point f l ≠ 1) :
    (walk f d).radius (MonoidHom.id H).ker ≤ edge (Fintype.card I) := by
  let D : ℝ := Fintype.card I
  have hd : 2 ≤ D := by unfold D; exact_mod_cast d
  have hD : 0 < D := by linarith
  have hp : 0 ≤ edge D := by unfold edge; positivity
  let u := fun j : ℕ => 1 / Real.sqrt (D-1) ^ j
  let x : Space H := Walk.delta 1 1
  have h (n : ℕ) (l : List I) (hl : Reduced rev l) :
      value f d x n (point f l) ≤ edge D ^ n * u l.length := by
    induction n generalizing l with
    | zero =>
      by_cases h0 : l = []
      · subst l
        simp [value,x,u,Walk.delta,point]
      · simp [value,x,u,Walk.delta,lp.single_apply,tree _ hl h0]
    | succ n ih =>
      have hm := radial rev hi e d (fun a => -value f d x n a)
        (fun j => -(edge D ^ n) * u j) (fun l hl => by
          rw [neg_mul]; exact neg_le_neg (ih l hl)) l hl
      rw [linear,neg_mul,Finset.sum_neg_distrib,neg_div,neg_le_neg_iff] at hm
      rw [recurse,pow_succ,mul_assoc]
      exact hm.trans (mul_le_mul_of_nonneg_left (super D hd _) (pow_nonneg hp _))
  apply ciSup_le
  intro n
  have hh := h (2*(n+1)) [] List.isChain_nil
  rw [show point f [] = 1 by simp [point]] at hh
  have hn : 0 ≤ (walk f d).test (MonoidHom.id H).ker n :=
    Real.rpow_nonneg ((walk f d).ret_pos _ _) _
  apply (pow_le_pow_iff_left₀ hn hp (by omega : 2*(n+1) ≠ 0)).mp
  rw [Walk.test_pow]
  simpa only [value,x,Walk.delta_return,mul_one,Complex.ofReal_re,u,List.length_nil,
    pow_zero,div_one] using hh

def bump (N : ℕ) (z : ℝ) : ℝ := (z + 1) * max ((N : ℝ) - z) 0

def cutoff (D : ℝ) (N k : ℕ) := bump N k / Real.sqrt (D-1) ^ k

def rate (D : ℝ) (N : ℕ) := edge D * (((N : ℝ)-1)/N)

lemma bump_lower (N k : ℕ) (hk : k+1 < N) :
    2 * (((N : ℝ)-1)/N) * bump N (k+1 : ℕ) ≤ bump N (k : ℝ) + bump N (k+2 : ℕ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : (k : ℝ) + 2 ≤ N := by exact_mod_cast (show k+2 ≤ N by omega)
  unfold bump
  push_cast
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ N - (k+1)),
      max_eq_left (by linarith : (0 : ℝ) ≤ N - k),
      max_eq_left (by linarith : (0 : ℝ) ≤ N - (k+2))]
  field_simp
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ k+1 by positivity)
    (show (0 : ℝ) ≤ (N : ℝ)-k-2 by linarith)]

lemma subsolution (D : ℝ) (hd : 2 ≤ D) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    rate D N * cutoff D N k ≤ stepRad D (cutoff D N) k := by
  let q := Real.sqrt (D-1)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have eq : q ^ 2 = D-1 := Real.sq_sqrt (by linarith)
  have hp : 0 < D := by linarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have pos (i : ℕ) : 0 ≤ cutoff D N i := by unfold cutoff bump; positivity
  cases k with
  | zero =>
    rw [stepRad]
    change 2*q / D * (((N:ℝ)-1)/N) * (bump N (0:ℕ) / q^0) ≤
      bump N (1:ℕ) / q^1
    simp only [bump, Nat.cast_zero,Nat.cast_one,zero_add,sub_zero,pow_zero,pow_one,
      max_eq_left hn'.le,max_eq_left (sub_nonneg.mpr hn)]
    field_simp
    nlinarith [congrArg (fun a : ℝ => a*(N-1)) eq]
  | succ k =>
    rw [stepRad]
    by_cases hk : k+1 < N
    · have c := bump_lower N k hk
      change 2*q/D * (((N : ℝ)-1)/N) * (bump N (k+1 : ℕ) / q^(k+1)) ≤
        (bump N k / q^k + (D-1) * (bump N (k+2 : ℕ) / q^(k+2))) / D
      rw [← eq,pow_add,pow_add]
      have cc := mul_le_mul_of_nonneg_right c (show 0 ≤ (q^k)⁻¹ / D by positivity)
      convert cc using 1 <;> field_simp
    · have he : cutoff D N (k+1) = 0 := by
        have h : (N : ℝ) ≤ ↑(k+1 : ℕ) := by exact_mod_cast (le_of_not_gt hk)
        rw [cutoff,bump,max_eq_right (sub_nonpos.mpr h),mul_zero,zero_div]
      rw [he,mul_zero]
      exact div_nonneg (add_nonneg (pos _) (mul_nonneg (by linarith) (pos _))) hp.le

def ball (f : I → H) : ℕ → Finset H
  | 0 => {1}
  | n+1 => insert 1 (((ball f n) ×ˢ (Finset.univ : Finset I)).image (fun z => z.1 * (f z.2)⁻¹))

lemma point_mem (f : I → H) (n : ℕ) (l : List I) (h : l.length ≤ n) :
    point f l ∈ ball f n := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,ball,point]
  | succ n ih =>
    cases l with
    | nil => simp [ball,point]
    | cons i l =>
      rw [ball]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨(point f l,i),Finset.mem_product.mpr ⟨ih l (Nat.le_of_succ_le_succ h),
        Finset.mem_univ _⟩,by simp [point,mul_inv_rev]⟩

def box (S : Finset H) (c : ℝ) : Space H := ∑ x ∈ S, Walk.delta x (c : ℂ)

omit [Group H] in
theorem box_apply (S : Finset H) (c : ℝ) (x : H) :
    box S c x = if x ∈ S then (c : ℂ) else 0 := by
  simp only [box,lp.coeFn_sum,Finset.sum_apply]
  simp [Walk.delta,lp.single_apply]

omit [Group H] in
theorem box_bound (S : Finset H) : ‖box S 1‖ ≤ (S.card : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp

lemma majorant (f : I → H) (D : ℝ) (N : ℕ) :
    ∃ x : Space H, ∀ l : List I, cutoff D N l.length ≤ (x (point f l)).re := by
  obtain ⟨C,hC⟩ := ((Finset.range (N+1)).finite_toSet.image (cutoff D N)).bddAbove
  refine ⟨box (ball f N) (max C 0),?_⟩
  intro l
  rw [box_apply]
  by_cases h : l.length ≤ N
  · rw [ite_eq_left (point_mem _ _ _ h),Complex.ofReal_re]
    exact (hC ⟨l.length,Finset.mem_range.mpr (by omega),rfl⟩).trans (le_max_left _ _)
  have e : (N : ℝ) ≤ l.length := by exact_mod_cast (by omega : N ≤ l.length)
  rw [cutoff,bump,max_eq_right (sub_nonpos.mpr e),mul_zero,zero_div]
  split <;> simp

theorem lower_rate (f : I → H) (rev : Equiv.Perm I) (hi : Function.Involutive rev)
    (e : ∀ i, f (rev i) = (f i)⁻¹) (d : 2 ≤ Fintype.card I) (N : ℕ) (hN : 1 ≤ N) :
    rate (Fintype.card I) N ≤ (walk f d).radius (MonoidHom.id H).ker := by
  let D : ℝ := Fintype.card I
  have hd : 2 ≤ D := by unfold D; exact_mod_cast d
  have hD : 0 < D := by linarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 ≤ rate D N := mul_nonneg (by unfold edge; positivity)
    (div_nonneg (sub_nonneg.mpr hn) (by positivity))
  obtain ⟨x,hx⟩ := majorant f D N
  have h (n : ℕ) (l : List I) (hl : Reduced rev l) :
      rate D N ^ n * cutoff D N l.length ≤ value f d x n (point f l) := by
    induction n generalizing l with
    | zero =>
      rw [pow_zero,one_mul]
      exact hx l
    | succ n ih =>
      have hm := radial rev hi e d (value f d x n)
        (fun j => rate D N ^ n * cutoff D N j) ih l hl
      rw [linear] at hm
      rw [recurse,pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (subsolution D hd hN _) (pow_nonneg hp _)).trans hm
  let ρ := (walk f d).radius (MonoidHom.id H).ker
  have hr : 0 ≤ ρ := Walk.radius_nonneg _ _
  by_contra! lt
  have ht : 0 < rate D N := hr.trans_lt lt
  have bound (n : ℕ) : 1 ≤ (ρ / rate D N)^n * ‖x‖ := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos ht _),one_mul]
    have hc := h n [] List.isChain_nil
    rw [List.length_nil,cutoff,bump,Nat.cast_zero,zero_add,sub_zero,
      max_eq_left (by positivity : (0:ℝ) ≤ N),one_mul,pow_zero,div_one] at hc
    apply (le_mul_of_one_le_right (pow_nonneg hp n) hn).trans
    apply hc.trans
    apply Complex.re_le_norm _ |>.trans
    apply (lp.norm_apply_le_norm (by simp) _ _).trans
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    unfold ρ
    rw [Walk.radius_eq_norm _ _ (symm d rev e)]
    cases n with
    | zero =>
      rw [pow_zero,pow_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simp
    | succ n => exact norm_pow_le' _ (by omega)
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr ht.le)
    ((div_lt_one ht).mpr lt)).mul_const ‖x‖
  have bad := ge_of_tendsto tend (Eventually.of_forall bound)
  norm_num at bad

theorem lower (f : I → H) (rev : Equiv.Perm I) (hi : Function.Involutive rev)
    (e : ∀ i, f (rev i) = (f i)⁻¹) (d : 2 ≤ Fintype.card I) :
    edge (Fintype.card I) ≤ (walk f d).radius (MonoidHom.id H).ker := by
  let D : ℝ := Fintype.card I
  have ht : Tendsto (fun n : ℕ => edge D * (1 - (n : ℝ)⁻¹)) atTop (𝓝 (edge D)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).const_mul (edge D)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simpa only [rate,sub_div,div_self ne,one_div,D] using lower_rate f rev hi e d n hn

end Cayley.Tree
