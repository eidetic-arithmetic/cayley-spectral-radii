import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The single-merge convolution estimate

We use a twofold Cauchy–Schwarz argument on arbitrary finite test supports.
For every fixed cut, the input and output separately determine the cancelled
suffix and surviving prefix of the multiplier. This also works when another
syllable merges, at the cost of the square root of its number of choices.
-/

noncomputable section
open Finset
namespace Cayley.Convolution
variable {G : Type*}

/-- Square mass of a test on a finite support. -/
def mass (s : Finset G) (f : G → ℝ) := ∑ x ∈ s, (f x)^2

theorem mass_nonneg (s : Finset G) (f : G → ℝ) : 0 ≤ mass s f :=
  sum_nonneg fun _ _ => sq_nonneg _

open scoped Classical in
private theorem mass_filter (s : Finset G) (f : G → ℝ)
    (r : Finset G) (h : r ⊆ s) :
    mass r f = ∑ x ∈ s, if x ∈ r then (f x)^2 else 0 := by
  rw [← sum_filter]
  have : s.filter (· ∈ r) = r := by ext x; simp [and_iff_right_of_imp (@h x)]
  rw [this]; rfl

/-- Count simultaneous incidences at a cut, allowing different witnesses
for the input and output membership. -/
private theorem mass_budget [DecidableEq G] (F V T : Finset G) (g h : G → ℝ)
    (S U : G → Finset G) (M : ℕ)
    (hs : ∀ w ∈ F, S w ⊆ V) (hu : ∀ w ∈ F, U w ⊆ T)
    (hc : ∀ v ∈ V, ∀ t ∈ T, (F.filter (fun w => v ∈ S w ∧ t ∈ U w)).card ≤ M) :
    ∑ w ∈ F, mass (S w) g * mass (U w) h ≤ (M : ℝ) * mass V g * mass T h := by
  calc
    _ = ∑ w ∈ F, ∑ v ∈ V, ∑ t ∈ T,
          if v ∈ S w ∧ t ∈ U w then (g v)^2 * (h t)^2 else 0 := by
      refine sum_congr rfl fun w hw => ?_
      rw [mass_filter V g (S w) (hs w hw), mass_filter T h (U w) (hu w hw), sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      by_cases hv : v ∈ S w <;> by_cases ht : t ∈ U w <;> simp [hv, ht]
    _ ≤ ∑ v ∈ V, ∑ t ∈ T, (M : ℝ) * ((g v)^2 * (h t)^2) := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc v hv t ht))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by simp only [mass, ← mul_sum, ← sum_mul, mul_assoc]

/-- The triangular estimate on one slice. No groups or choices of cuts
are hidden in a norm assumption. An exact cut uses M = 1. -/
theorem cut_bound [Group G] [DecidableEq G] (F V T : Finset G) (f g h : G → ℝ)
    (S : G → Finset G) (M : ℕ)
    (hs : ∀ w ∈ F, S w ⊆ V)
    (hu : ∀ w ∈ F, (S w).image (w * ·) ⊆ T)
    (hc : ∀ v ∈ V, ∀ t ∈ T, (F.filter (fun w =>
      v ∈ S w ∧ t ∈ (S w).image (w * ·))).card ≤ M) :
    (∑ w ∈ F, f w * ∑ v ∈ S w, g v * h (w*v)) ≤
      Real.sqrt M * (Real.sqrt (mass F f) * Real.sqrt (mass V g) * Real.sqrt (mass T h)) := by
  let z (w : G) := ∑ v ∈ S w, g v * h (w*v)
  have hz : ∑ w ∈ F, (z w)^2 ≤ (M : ℝ) * mass V g * mass T h := by
    refine le_trans ?_ (mass_budget F V T g h S (fun w => (S w).image (w * ·)) M hs hu hc)
    refine sum_le_sum fun w _ => ?_
    dsimp only [mass, z]
    rw [sum_image (fun _ _ _ _ he => mul_left_cancel he)]
    exact sum_mul_sq_le_sq_mul_sq _ g (fun v => h (w*v))
  refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt F f z) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) (Real.sqrt_nonneg _)) ?_
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg M) (mass_nonneg V g)),
    Real.sqrt_mul (Nat.cast_nonneg M)]
  unfold mass
  exact le_of_eq (by ring)


section NormalForm
open Monoid Monoid.CoprodI
variable {ι : Type*} {L : ι → Type*} [∀ i, Group (L i)]


/-- The product of a possibly empty list of syllables. -/
def eval (l : List (Σ i, L i)) : CoprodI L := (l.map fun x => of x.2).prod

@[simp] theorem eval_append (x y : List (Σ i, L i)) :
    eval (x ++ y) = eval x * eval y := by simp [eval]

@[simp] theorem eval_cons (a : Σ i, L i) (x : List (Σ i, L i)) :
    eval (a :: x) = of a.2 * eval x := by simp [eval]

variable [DecidableEq ι] [∀ i, DecidableEq (L i)]

/-- Normal form as a list in the disjoint union of the factors. -/
def letters (x : CoprodI L) := (Word.equiv x).toList

@[simp] theorem letters_prod (w : Word L) : letters w.prod = w.toList := by
  change ((Word.equiv (Word.equiv.symm w)) : Word L).toList = _
  rw [Equiv.apply_symm_apply]

@[simp] theorem eval_letters (x : CoprodI L) : eval (letters x) = x :=
  Word.equiv.symm_apply_apply x

private theorem push {i : ι} (a : L i) (ha : a ≠ 1) (u : Word L) :
    letters (of a * u.prod) = ⟨i, a⟩ :: u.toList ∨
      (Word.equiv (of a * u.prod)).fstIdx = some i ∨
      u.toList = ⟨i, a⁻¹⟩ :: letters (of a * u.prod) := by
  by_cases e : u.fstIdx ≠ some i
  · left
    rw [← Word.prod_cons i a u ha e, letters_prod]
    rfl
  push Not at e
  induction u using Word.consRecOn with
  | empty => simp [Word.fstIdx] at e
  | cons j b w hw hb _ =>
    simp only [Word.fstIdx_cons, Option.some.injEq] at e
    subst j
    rw [Word.prod_cons, ← mul_assoc, ← map_mul]
    by_cases hab : a * b = 1
    · right; right
      rw [hab, map_one, one_mul, letters_prod, Word.cons_toList, eq_inv_of_mul_eq_one_right hab]
    · right; left
      rw [← Word.prod_cons i (a*b) w hab hw]
      change (Word.equiv (Word.equiv.symm (Word.cons (a*b) w hw hab))).fstIdx = _
      rw [Equiv.apply_symm_apply, Word.fstIdx_cons]



private theorem full_suffix (w : Word L) (v : CoprodI L) (x : List (Σ i, L i))
    (hx : x.length = w.toList.length) (hv : letters v = x ++ letters (w.prod * v)) :
    eval (w.toList.drop 0) = (eval ((letters v).take w.toList.length))⁻¹ := by
  have e : v = eval x * (w.prod * v) := by
    calc
      _ = eval (letters v) := (eval_letters _).symm
      _ = _ := by rw [hv, eval_append, eval_letters]
  rw [← mul_assoc] at e
  have e' : eval x * w.prod = 1 := mul_right_cancel (b := v) (e.symm.trans (one_mul _).symm)
  rw [List.drop_zero, hv, ← hx, List.take_left]
  exact eq_inv_of_mul_eq_one_right e'

/-- Either all input multiplier syllables cancel, or the output still
starts in the same factor. There can be at most one merge. -/
private theorem decompose (w : Word L) (v : CoprodI L) :
    (∃ x : List (Σ i, L i), x.length = w.toList.length ∧
      letters v = x ++ letters (w.prod * v)) ∨
    ∃ p d : ℕ, d ≤ 1 ∧ 0 < p+d ∧ p+d ≤ w.toList.length ∧
      (Word.equiv (w.prod * v)).fstIdx = w.fstIdx ∧
      w.toList.take p = (letters (w.prod * v)).take p ∧
      eval (w.toList.drop (p+d)) =
        (eval ((letters v).take (w.toList.length - (p+d))))⁻¹ := by
  induction w using Word.consRecOn with
  | empty =>
    left
    exact ⟨[], rfl, by simp⟩
  | cons i a w hi ha ih =>
    rw [Word.cons_toList, Word.prod_cons, mul_assoc, Word.fstIdx_cons, List.length_cons]
    rcases ih with ⟨x, hx, hv⟩ | ⟨p, d, hd, hp, hlen, hhead, htake, hdrop⟩
    · have hdrop := full_suffix w v x hx hv
      have ps := push a ha (Word.equiv (w.prod * v))
      change letters (of a * eval (letters (w.prod * v))) = ⟨i, a⟩ :: letters (w.prod * v) ∨
        (Word.equiv (of a * eval (letters (w.prod * v)))).fstIdx = some i ∨
        letters (w.prod * v) = ⟨i, a⁻¹⟩ :: letters (of a * eval (letters (w.prod * v))) at ps
      rw [eval_letters] at ps
      rcases ps with e | e | e
      · right
        refine ⟨1, 0, by decide, by decide, by omega, ?_, ?_, ?_⟩
        · change (letters (of a * (w.prod * v))).head?.map Sigma.fst = some i
          rw [e]; rfl
        · rw [e]; rfl
        · simpa using hdrop
      · right
        refine ⟨0, 1, by decide, by decide, by omega, e, by simp, ?_⟩
        simpa using hdrop
      · left
        refine ⟨x ++ [⟨i, a⁻¹⟩], by simp [hx], ?_⟩
        simp [hv, e]
    · right
      have hg : (Word.equiv (w.prod * v)).fstIdx ≠ some i := hhead ▸ hi
      have z := letters_prod (Word.cons a (Word.equiv (w.prod * v)) hg ha)
      rw [Word.prod_cons, Word.cons_toList] at z
      change letters (of a * eval (letters (w.prod * v))) = ⟨i, a⟩ :: letters (w.prod * v) at z
      rw [eval_letters] at z
      refine ⟨p+1, d, hd, by omega, by omega, ?_, ?_, ?_⟩
      · change (letters (of a * (w.prod * v))).head?.map Sigma.fst = _
        rw [z]; rfl
      · rw [z]; simp [htake]
      · rw [show p + 1 + d = p + d + 1 by omega, List.drop_succ_cons, Nat.add_sub_add_right]
        exact hdrop


/-- A cut is indexed by the number of preserved syllables and an indicator
for the middle syllable. -/
def sites (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ {0}) ∪ (range k ×ˢ {1})

/-- The information about a cut needed for the Cauchy–Schwarz argument. -/
def fits (k : ℕ) (i : ℕ × ℕ) (w v : CoprodI L) : Prop :=
  (letters w).take i.1 = (letters (w*v)).take i.1 ∧
    eval ((letters w).drop (i.1+i.2)) =
      (eval ((letters v).take (k-(i.1+i.2))))⁻¹

theorem has_cut (k : ℕ) (w v : CoprodI L) (hw : (letters w).length = k) :
    ∃ i ∈ sites k, fits k i w v := by
  have h := decompose (Word.equiv w) v
  have hprod : (Word.equiv w).prod = w := eval_letters w
  rw [hprod] at h
  change (Word.equiv w).toList.length = k at hw
  rcases h with ⟨x, hx, hv⟩ | ⟨p, d, hd, _, hlen, _, htake, hdrop⟩
  · refine ⟨(0,0), by simp [sites], by simp, ?_⟩
    rw [← hprod] at hv
    have z := full_suffix (Word.equiv w) v x hx hv
    rw [hw] at z
    simpa [letters] using z
  · refine ⟨(p,d), ?_, htake, ?_⟩
    · simp [sites]; omega
    · rw [hw] at hdrop
      exact hdrop

/-- Value of the possibly empty middle list. -/
def middle (i : ℕ × ℕ) (w : CoprodI L) : CoprodI L :=
  eval (((letters w).drop i.1).take i.2)

open scoped Classical in
def slice (V : Finset (CoprodI L)) (k : ℕ) (i : ℕ × ℕ)
    (w : CoprodI L) := V.filter (fits k i w)

open scoped Classical in
private theorem mem_slice (V : Finset (CoprodI L)) (k : ℕ) (i : ℕ × ℕ)
    (w v : CoprodI L) : v ∈ slice V k i w ↔ v ∈ V ∧ fits k i w v := by
  simp [slice]

/-- The input v fixes the right factor, and the output t fixes the left
factor. The witnesses v and v' in the two tests need not coincide. -/
private theorem recover (V : Finset (CoprodI L)) (k : ℕ) (i : ℕ × ℕ)
    (w v t : CoprodI L) (hv : v ∈ slice V k i w)
    (ht : t ∈ (slice V k i w).image (w * ·)) :
    w = eval ((letters t).take i.1) * (middle i w *
        (eval ((letters v).take (k-(i.1+i.2))))⁻¹) := by
  obtain ⟨v', hv', rfl⟩ := mem_image.mp ht
  rw [← ((mem_slice ..).mp hv').2.1, ← ((mem_slice ..).mp hv).2.2]
  unfold middle
  rw [← List.drop_drop, ← eval_append, List.take_append_drop, ← eval_append,
    List.take_append_drop, eval_letters]

private theorem incidence (F V : Finset (CoprodI L)) (k : ℕ) (i : ℕ × ℕ)
    (v t : CoprodI L) :
    (F.filter fun w => v ∈ slice V k i w ∧ t ∈ (slice V k i w).image (w * ·)).card ≤
      (F.image (middle i)).card := by
  apply card_le_card_of_injOn (middle i)
  · intro w hw
    exact mem_image_of_mem _ (mem_filter.mp hw).1
  · intro w hw y hy he
    obtain ⟨_, hv, ht⟩ := mem_filter.mp hw
    obtain ⟨_, h'v, h't⟩ := mem_filter.mp hy
    calc
      w = _ := recover V k i w v t hv ht
      _ = y := by rw [he]; exact (recover V k i y v t h'v h't).symm

private theorem card_middle (F : Finset (CoprodI L)) (k M : ℕ)
    (hm : ∀ p < k, (F.image (middle (p,1))).card ≤ M)
    (i : ℕ × ℕ) (hi : i ∈ sites k) :
    (F.image (middle i)).card ≤ if i.2 = 0 then 1 else M := by
  rcases i with ⟨p,d⟩
  simp [sites] at hi
  rcases hi with ⟨_,rfl⟩ | ⟨hp,rfl⟩
  · simp only [ite_true]
    have h : F.image (middle (p,0)) ⊆ ({1} : Finset (CoprodI L)) := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      simp [middle, eval]
    exact (card_le_card h).trans_eq (card_singleton _)
  · exact hm p hp

private theorem total_budget (k M : ℕ) :
    (∑ i ∈ sites k, Real.sqrt (↑(if i.2 = 0 then 1 else M) : ℝ)) =
      (k : ℝ) + 1 + k * Real.sqrt M := by
  have dis : Disjoint (range (k+1) ×ˢ ({0} : Finset ℕ)) (range k ×ˢ {1}) := by
    simp [Finset.disjoint_left]
  rw [sites, sum_union dis, sum_product, sum_product]
  simp


/-- Lemma 2.1 in finite trilinear form, for arbitrary free products.
No assumption that the i-th syllable always lies in the same factor is
necessary. The number of possible i-th syllable values suffices. -/
theorem trilinear (F V T : Finset (CoprodI L)) (f g h : CoprodI L → ℝ)
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ v, 0 ≤ g v) (hh : ∀ t, 0 ≤ h t)
    (k M : ℕ) (hlen : ∀ w ∈ F, (letters w).length = k)
    (hm : ∀ p < k, (F.image (middle (p,1))).card ≤ M)
    (ht : ∀ w ∈ F, ∀ v ∈ V, w*v ∈ T) :
    (∑ w ∈ F, f w * ∑ v ∈ V, g v * h (w*v)) ≤
      (k + 1 + k * Real.sqrt M : ℝ) *
      (Real.sqrt (mass F f) * Real.sqrt (mass V g) * Real.sqrt (mass T h)) := by
  classical
  calc
    _ ≤ ∑ w ∈ F, f w * ∑ i ∈ sites k, ∑ v ∈ slice V k i w, g v * h (w*v) := by
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hf w)
      simp only [slice, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      obtain ⟨i, hi, hc⟩ := has_cut k w v (hlen w hw)
      have hnn : ∀ j ∈ sites k, (0 : ℝ) ≤ if fits k j w v then g v * h (w*v) else 0 := by
        intro j _
        split <;> [exact mul_nonneg (hg v) (hh _); exact le_rfl]
      exact le_trans (le_of_eq (ite_eq_left hc).symm) (single_le_sum hnn hi)
    _ = ∑ i ∈ sites k, ∑ w ∈ F, f w * ∑ v ∈ slice V k i w, g v * h (w*v) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ i ∈ sites k, Real.sqrt (↑(if i.2 = 0 then 1 else M) : ℝ) *
        (Real.sqrt (mass F f) * Real.sqrt (mass V g) * Real.sqrt (mass T h)) := by
      refine sum_le_sum fun i hi => cut_bound F V T f g h (slice V k i) _ ?_ ?_ ?_
      · exact fun _ _ _ hv => ((mem_slice ..).mp hv).1
      · intro w hw t hmem
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hmem
        exact ht w hw v ((mem_slice ..).mp hv).1
      · exact fun v _ t _ => (incidence F V k i v t).trans (card_middle F k M hm i hi)
    _ = _ := by rw [← sum_mul, total_budget]



end NormalForm

section Regular
variable [Group G]

/-- Complex square-summable functions with counting measure. -/
abbrev Space (G : Type*) := lp (fun _ : G => ℂ) 2

private def shift (w : G) : Space G →ₗ[ℂ] Space G where
  toFun x := ⟨fun v => x (v*w), by
    apply (memℓp_gen_iff (by simp)).mpr
    exact ((memℓp_gen_iff (by simp)).mp (lp.memℓp x)).comp_injective (mul_left_injective w)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Right translations in the convention R_w x(v) = x(vw). -/
def rightRegular (w : G) : Space G →L[ℂ] Space G :=
  (shift w).mkContinuous 1 <| by
    classical
    intro x
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg _) fun s => ?_
    have e := lp.sum_rpow_le_norm_rpow (by simp) x (s.image (· * w))
    rw [sum_image (mul_left_injective w).injOn] at e
    exact e

@[simp] theorem rightRegular_apply (w : G) (x : Space G) (v : G) :
    rightRegular w x v = x (v*w) := rfl

/-- The regular action of finite group-ring coefficients. -/
def convolution (F : Finset G) (f : G → ℂ) : Space G →L[ℂ] Space G :=
  ∑ w ∈ F, f w • rightRegular w

@[simp] theorem convolution_apply (F : Finset G) (f : G → ℂ) (x : Space G) (v : G) :
    convolution F f x v = ∑ w ∈ F, f w * x (v*w) := by
  simp [convolution, lp.coeFn_smul]
  exact Finset.sum_apply (M := fun _ : G => ℂ) v F (fun i u => f i * x (u*i))

private theorem mass_inv (x : Space G) (V : Finset G) :
    Real.sqrt (mass V (fun v => ‖x v⁻¹‖)) ≤ ‖x‖ := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  have h := lp.sum_rpow_le_norm_rpow (by simp) x (V.image Inv.inv)
  rw [sum_image inv_injective.injOn] at h
  simpa [mass, Real.rpow_two] using h



private theorem finite_pairing (F : Finset G) (f : G → ℂ)
    (x y : Space G) (s V : Finset G)
    (hv : ∀ w ∈ F, ∀ z ∈ s, (z*w)⁻¹ ∈ V) :
    ∑ z ∈ s, ‖convolution F f x z‖ * ‖y z‖ ≤
      ∑ w ∈ F, ‖f w‖ * ∑ v ∈ V, ‖x v⁻¹‖ * ‖y (w*v)⁻¹‖ := by
  classical
  calc
    _ ≤ ∑ z ∈ s, ∑ w ∈ F, ‖f w‖ * ‖x (z*w)‖ * ‖y z‖ := by
      refine sum_le_sum fun z _ => ?_
      rw [convolution_apply, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le F (fun w => f w * x (z*w))
    _ = ∑ w ∈ F, ‖f w‖ * ∑ z ∈ s, ‖x (z*w)‖ * ‖y z‖ := by
      rw [sum_comm]
      simp only [mul_sum, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have sub : s.image (fun z => (z*w)⁻¹) ⊆ V := by
        intro v h
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        exact hv w hw z hz
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
        (f := fun v => ‖x v⁻¹‖ * ‖y (w*v)⁻¹‖) (fun _ _ _ => by positivity))
      rw [sum_image (g := fun z => (z*w)⁻¹) (inv_injective.comp (mul_left_injective w)).injOn]
      simp [mul_inv_rev]

/-- Upgrade a nonnegative trilinear estimate on finite sets to an operator
norm bound for arbitrary complex coefficients on the whole Hilbert space. -/
theorem opNorm_le_of_trilinear (F : Finset G) (f : G → ℂ) (C : ℝ)
    (hC : 0 ≤ C)
    (bound : ∀ (V T : Finset G) (g h : G → ℝ), (∀ v, 0 ≤ g v) → (∀ t, 0 ≤ h t) →
      (∀ w ∈ F, ∀ v ∈ V, w*v ∈ T) →
      (∑ w ∈ F, ‖f w‖ * ∑ v ∈ V, g v * h (w*v)) ≤
        C * Real.sqrt (mass V g) * Real.sqrt (mass T h)) :
    ‖convolution F f‖ ≤ C := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  let y := convolution F f x
  by_cases hy : 0 < ‖y‖
  · apply le_of_mul_le_mul_right _ hy
    change ‖y‖ * ‖y‖ ≤ _
    have hs : HasSum (fun z => ‖y z‖ * ‖y z‖) (‖y‖ * ‖y‖) := by
      simpa [Real.rpow_two, sq] using lp.hasSum_norm (by simp) y
    rw [← hs.tsum_eq]
    refine hs.summable.tsum_le_of_sum_le fun s => ?_
    let V := (s ×ˢ F).image fun a => (a.1*a.2)⁻¹
    let T := (F ×ˢ V).image fun a => a.1*a.2
    have hv : ∀ w ∈ F, ∀ z ∈ s, (z*w)⁻¹ ∈ V := fun w hw z hz =>
      mem_image.mpr ⟨(z,w), mem_product.mpr ⟨hz,hw⟩, rfl⟩
    have ht : ∀ w ∈ F, ∀ v ∈ V, w*v ∈ T := fun w hw v hv' =>
      mem_image.mpr ⟨(w,v), mem_product.mpr ⟨hw,hv'⟩, rfl⟩
    refine (finite_pairing F f x y s V hv).trans ?_
    refine (bound V T (fun v => ‖x v⁻¹‖) (fun t => ‖y t⁻¹‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ht).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mass_inv x V) hC)
      (mass_inv y T) (Real.sqrt_nonneg _) (mul_nonneg hC (norm_nonneg _))
  · exact (le_of_not_gt hy).trans (mul_nonneg hC (norm_nonneg _))
end Regular

open Monoid
/-- The full one-merge operator norm inequality of Lemma 2.1, using the
complex right regular representation of the actual indexed free product. -/
theorem syllable_bound {ι : Type*} {L : ι → Type*} [∀ i, Group (L i)]
    [DecidableEq ι] [∀ i, DecidableEq (L i)]
    (F : Finset (CoprodI L)) (f : CoprodI L → ℂ)
    (k M : ℕ) (hlen : ∀ w ∈ F, (letters w).length = k)
    (hm : ∀ p < k, (F.image (middle (p,1))).card ≤ M) :
    ‖convolution F f‖ ≤
      (k + 1 + k * Real.sqrt M : ℝ) * Real.sqrt (∑ w ∈ F, ‖f w‖^2) := by
  refine opNorm_le_of_trilinear F f _ (by positivity) fun V T g h hg hh ht => ?_
  simpa only [mass, mul_assoc] using trilinear F V T (fun w => ‖f w‖) g h
    (fun _ => norm_nonneg _) hg hh k M hlen hm ht

end Cayley.Convolution
