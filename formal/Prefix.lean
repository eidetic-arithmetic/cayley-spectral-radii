import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A polynomial modulus for all prefixes

An alternative proof of the prefix lemma. Use conjugates of the lower
unipotent with entry 6 by distinct upper unipotents. On reduced paths the
absolute value of just the bottom left entry grows strictly.  We can thus
take a product of differences of this one entry at all pairs of times.
-/

open Finset

namespace Cayley.Prefix

/-- No positive integer at most 2^E is divisible by every modulus up to E + 7. -/
theorem small_nondivisor {D E : ℕ} (pos : 0 < D) (bound : D ≤ 2 ^ E) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ E + 7 ∧ ¬ m ∣ D := by
  by_contra! h
  have dv : Nat.lcmUpto (E + 7) ∣ D := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    change i ∣ D
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact one_dvd D
    exact h i lt up
  have hle := (Chebyshev.two_pow_le_lcmUpto (n := E + 7) (by omega)).trans
    ((Nat.le_of_dvd pos dv).trans bound)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : E < E + 7)).not_ge hle

/-- Separate all the entries of an injective integer family by one modulus.
The product uses ordered pairs to avoid imposing an order on the index. -/
theorem separate {I : Type*} [Fintype I] {E : ℕ} (x : I → ℤ)
    (hx : Function.Injective x) (b : ∀ i, (x i).natAbs ≤ 2 ^ E) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ (E + 1) * Fintype.card I ^ 2 + 7 ∧
      Function.Injective (fun i => x i % (m : ℤ)) := by
  classical
  let dif (p : I × I) : ℕ := if p.1 = p.2 then 1 else (x p.2 - x p.1).natAbs
  have pos : 0 < ∏ p, dif p := by
    apply prod_pos
    intro p _
    unfold dif
    split
    · exact Nat.one_pos
    · rename_i h
      exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
        (sub_ne_zero.mpr (fun e => h (hx e.symm))))
  have bound : ∏ p, dif p ≤ 2 ^ ((E + 1) * Fintype.card I ^ 2) := by
    calc
      _ ≤ ∏ _ : I × I, (2 : ℕ) ^ (E+1) := by
        apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro p _
        unfold dif
        split
        · exact Nat.one_le_pow _ _ (by decide)
        · rw [pow_succ]
          have d := Int.natAbs_sub_le (x p.2) (x p.1)
          have := b p.1
          have := b p.2
          omega
      _ = _ := by rw [prod_const, card_univ, Fintype.card_prod, ← pow_mul, sq]
  obtain ⟨m, lo, up, avoid⟩ := small_nondivisor pos bound
  refine ⟨m, lo, up, ?_⟩
  intro i j hij
  by_contra ne
  apply avoid
  apply dvd_trans _ (Finset.dvd_prod_of_mem dif (mem_univ (i,j)))
  simp only [dif, ite_eq_right ne]
  exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hij)


/-- Signed generators. Equal consecutive indices must have equal signs. -/
abbrev Letter (r : ℕ) := Fin r × Bool

variable {r : ℕ}

def slope (a : Letter r) : ℤ := a.1.val
def speed (a : Letter r) : ℤ := if a.2 then 6 else -6

/-- Matrices act on row vectors on the right. -/
def shear (a : Letter r) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1 - speed a * slope a, -slope a * slope a * speed a;
     speed a, 1 + slope a * speed a], by
     simp [Matrix.det_fin_two]
     ring⟩

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma mul_entry (A B : SL) (i j : Fin 2) :
    (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.val * B.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem shear_opposite (i : Fin r) (s : Bool) :
    shear (i,s) * shear (i,!s) = 1 := by
  ext k l
  rw [mul_entry]
  fin_cases k <;> fin_cases l <;> cases s <;>
    simp [shear, slope, speed] <;> ring

def off (a : Letter r) (x y : ℤ) : ℤ := y - slope a * x

def Good (a : Letter r) (x y : ℤ) : Prop :=
  2 * (off a x y).natAbs < x.natAbs ∧
  (x - speed a * off a x y).natAbs < x.natAbs

lemma grow_far (a : Letter r) (x z : ℤ) (hz : z ≠ 0)
    (h : x.natAbs ≤ 2 * z.natAbs) :
    x.natAbs < (x + speed a * z).natAbs ∧
      2 * z.natAbs < (x + speed a * z).natAbs := by
  unfold speed
  split <;> omega

lemma grow_same (x d : ℤ) (h : (x - d).natAbs < x.natAbs) :
    x.natAbs < (x + d).natAbs := by omega

lemma grow (a b : Letter r) (x y : ℤ) (h : Good a x y)
    (red : a.1 = b.1 → a.2 = b.2) :
    x.natAbs < (x + speed b * off b x y).natAbs ∧
    2 * (off b x y).natAbs < (x + speed b * off b x y).natAbs := by
  by_cases eq : a.1 = b.1
  · have ab : a = b := Prod.ext eq (red eq)
    subst b
    have step := grow_same x _ h.2
    exact ⟨step,h.1.trans step⟩
  have dif : slope a - slope b ≠ 0 := sub_ne_zero.mpr (by
    intro e
    apply eq
    apply Fin.ext
    exact Int.ofNat_inj.mp e)
  have le : x.natAbs ≤ (off b x y).natAbs + (off a x y).natAbs := by
    calc
      x.natAbs ≤ ((slope a - slope b)*x).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr dif))
      _ = (off b x y - off a x y).natAbs := by unfold off; congr 1; ring
      _ ≤ _ := Int.natAbs_sub_le _ _
  have := h.1
  exact grow_far b x _ (by omega) (by omega)




def x (M : SL) : ℤ := M 1 0
def y (M : SL) : ℤ := M 1 1

@[simp] lemma x_one : x 1 = 0 := by simp [x]
@[simp] lemma y_one : y 1 = 1 := by simp [y]

lemma x_mul (M : SL) (a : Letter r) :
    x (M * shear a) = x M + speed a * off a (x M) (y M) := by
  unfold x y
  rw [mul_entry]
  simp [off, shear]
  ring

lemma y_mul (M : SL) (a : Letter r) :
    y (M * shear a) = y M + slope a * (speed a * off a (x M) (y M)) := by
  unfold x y
  rw [mul_entry]
  simp [off, shear]
  ring

lemma advance (M : SL) (a : Letter r)
    (h : (x M).natAbs < (x M + speed a * off a (x M) (y M)).natAbs ∧
      2 * (off a (x M) (y M)).natAbs < (x M + speed a * off a (x M) (y M)).natAbs) :
    (x M).natAbs < (x (M * shear a)).natAbs ∧
      Good a (x (M * shear a)) (y (M * shear a)) := by
  have inv : off a (x (M * shear a)) (y (M * shear a)) = off a (x M) (y M) := by
    rw [x_mul,y_mul]
    unfold off
    ring
  unfold Good
  rw [inv, x_mul, add_sub_cancel_right]
  exact ⟨h.1,h.2,h.1⟩

def reprSL : FreeGroup (Fin r) →* SL := FreeGroup.lift fun i => shear (i,true)

@[simp] lemma repr_single (a : Letter r) : reprSL (FreeGroup.mk [a]) = shear a := by
  obtain ⟨i,s⟩ := a
  cases s
  · rw [FreeGroup.mk_eq_inv_of, map_inv]
    rw [reprSL, FreeGroup.lift_apply_of]
    exact inv_eq_of_mul_eq_one_right (shear_opposite i true)
  · rw [FreeGroup.mk_eq_of, reprSL, FreeGroup.lift_apply_of]

def read (w : List (Letter r)) := reprSL (FreeGroup.mk w)

@[simp] lemma read_nil : read ([] : List (Letter r)) = 1 := by
  change reprSL (1 : FreeGroup (Fin r)) = 1
  exact map_one _

@[simp] lemma read_append (w : List (Letter r)) (a : Letter r) :
    read (w ++ [a]) = read w * shear a := by
  rw [read, ← FreeGroup.mul_mk, map_mul, repr_single, read]

lemma read_advance (w : List (Letter r)) (a : Letter r)
    (h : FreeGroup.IsReduced (w ++ [a])) :
    (x (read w)).natAbs < (x (read (w ++ [a]))).natAbs ∧
      Good a (x (read (w ++ [a]))) (y (read (w ++ [a]))) := by
  induction w using List.reverseRecOn generalizing a with
  | nil =>
    rw [read_append, read_nil]
    apply advance
    apply grow_far <;> simp [off]
  | append_singleton w b ih =>
    obtain ⟨h₁, _, h₂⟩ := List.isChain_append.mp h
    have adj : b.1 = a.1 → b.2 = a.2 := h₂ b (by simp) a (by simp)
    have good := (ih b h₁).2
    rw [read_append (w ++ [b]) a]
    exact advance _ a (grow b a _ _ good adj)

lemma read_strict (w : List (Letter r)) (h : FreeGroup.IsReduced w) {j k : ℕ}
    (hj : j < k) (hk : k ≤ w.length) :
    (x (read (w.take j))).natAbs < (x (read (w.take k))).natAbs := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step : (x (read (w.take k))).natAbs < (x (read (w.take (k+1)))).natAbs := by
      have hp : FreeGroup.IsReduced (w.take (k+1)) :=
        h.infix (List.take_prefix _ _).isInfix
      rw [List.take_succ_eq_append_getElem (by omega : k < w.length)] at hp ⊢
      exact (read_advance _ _ hp).1
    by_cases eq : j = k
    · simpa [eq] using step
    exact (ih (by omega) (by omega)).trans step

lemma read_x_injective (w : List (Letter r)) (h : FreeGroup.IsReduced w) :
    Function.Injective (fun k : Fin (w.length+1) => x (read (w.take k.val))) := by
  intro i j e
  have ee := congrArg Int.natAbs e
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim ((read_strict w h lt (by omega)).ne ee)
  · exact Fin.ext eq
  · exact False.elim ((read_strict w h gt (by omega)).ne ee.symm)

theorem reprSL_injective : Function.Injective (reprSL (r := r)) := by
  have ker : ∀ g : FreeGroup (Fin r), reprSL g = 1 → g = 1 := by
    intro g h
    by_contra ng
    have ne := mt FreeGroup.toWord_eq_nil_iff.mp ng
    have pos : 0 < g.toWord.length := List.length_pos_of_ne_nil ne
    have lt := read_strict g.toWord FreeGroup.isReduced_toWord pos le_rfl
    rw [List.take_zero, List.take_length, read_nil, read, FreeGroup.mk_toWord, h] at lt
    exact (lt_irrefl _ lt)
  intro g h e
  exact mul_inv_eq_one.mp (ker _ (by rw [map_mul, map_inv, e, mul_inv_cancel]))

/-- A uniform exponent per letter. Its size depends only on the rank. -/
def bits (r : ℕ) : ℕ :=
  univ.sup (fun p : Letter r × Fin 2 × Fin 2 => (shear p.1 p.2.1 p.2.2).natAbs)

lemma bits_bound (a : Letter r) (i j : Fin 2) :
    (shear a i j).natAbs ≤ 2 ^ bits r := by
  unfold bits
  apply le_trans _ Nat.lt_two_pow_self.le
  have h := Finset.le_sup (f := fun p : Letter r × Fin 2 × Fin 2 =>
    (shear p.1 p.2.1 p.2.2).natAbs) (mem_univ (a,i,j))
  exact h

theorem entry_bound (w : List (Letter r)) (i j : Fin 2) :
    (read w i j).natAbs ≤ 2 ^ ((bits r + 1) * w.length) := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    rw [read_nil]
    fin_cases i <;> fin_cases j <;> simp
  | append_singleton w a ih =>
    rw [read_append, mul_entry]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul (ih i 0) (bits_bound a 0 j))
      (Nat.mul_le_mul (ih i 1) (bits_bound a 1 j))).trans
    rw [List.length_append, List.length_singleton, mul_add, mul_one, pow_add, pow_succ]
    exact le_of_eq (by ring)

/-- Entrywise reduction is a group homomorphism, including at composite moduli. -/
def project (m : ℕ) : FreeGroup (Fin r) →* Matrix.SpecialLinearGroup (Fin 2) (ZMod m) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom _)).comp reprSL

lemma project_entry (m : ℕ) (g : FreeGroup (Fin r)) (i j : Fin 2) :
    project m g i j = (reprSL g i j : ZMod m) := rfl

/-- The same integral embedding works for every reduced word. -/
theorem prefix_separation (w : List (Letter r)) (red : FreeGroup.IsReduced w) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ (bits r + 9) * (w.length + 1)^3 ∧
      Function.Injective (fun t : Fin (w.length+1) =>
        project m (FreeGroup.mk (w.take t.val))) := by
  have b (t : Fin (w.length+1)) :
      (x (read (w.take t.val))).natAbs ≤ 2 ^ ((bits r + 1) * w.length) :=
    (entry_bound _ 1 0).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      ((List.length_take_le _ _).trans (by omega))))
  obtain ⟨m, lo, up, inj⟩ := separate _ (read_x_injective w red) b
  rw [Fintype.card_fin] at up
  refine ⟨m, lo, up.trans ?_, ?_⟩
  · ring_nf
    omega
  · intro t u eq
    apply inj
    have ee := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) => M 1 0) eq
    dsimp only at ee
    rw [project_entry, project_entry] at ee
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).mp ee

/-- A larger finite image separates an entire ball, simultaneously. -/
theorem ball_separation (r n : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ Set.InjOn (project (r := r) m) {g | g.toWord.length ≤ n} := by
  let B := 2 ^ ((bits r + 1) * n)
  have bound (g : FreeGroup (Fin r)) (hg : g.toWord.length ≤ n) (i j : Fin 2) :
      (reprSL g i j).natAbs ≤ B := by
    have b := entry_bound g.toWord i j
    rw [read, FreeGroup.mk_toWord] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hg))
  have pos : 0 < B := Nat.pow_pos (by decide)
  refine ⟨2*B+1, by omega, ?_⟩
  intro g hg h hh eq
  apply reprSL_injective
  ext i j
  have ee := congrArg
    (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2*B+1)) => M i j) eq
  rw [project_entry, project_entry] at ee
  apply Eq.symm
  apply Int.eq_of_sub_eq_zero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ee)
  rw [Int.natAbs_natCast]
  exact (Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add (bound h hh i j)
    (bound g hg i j)).trans_lt (by omega))

theorem residue_count (m : ℕ) [NeZero m] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod m)) ≤ m^4 := by
  have h := Fintype.card_le_of_injective
    (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) =>
      (fun i : Fin 2 => fun j : Fin 2 => M i j))
    (by
      intro A B e
      ext i j
      exact congrFun (congrFun e i) j)
  simpa [Fintype.card_fun, ZMod.card, ← pow_mul] using h

/-- A block record contains one modulus (stored as its predecessor), the
2k block endpoints and the fixed letters on the connecting paths. -/
abbrev Record (r B k L : ℕ) :=
  Σ m : Fin B,
    (Fin (2*k) → Matrix.SpecialLinearGroup (Fin 2) (ZMod (m.val+1))) ×
    (Fin ((k-1)*L) → Letter r)

theorem record_count (r B k L : ℕ) :
    Fintype.card (Record r B k L) ≤ B^(8*k+1) * (2*r)^((k-1)*L) := by
  unfold Record
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin B, (B^4)^(2*k) * (2*r)^((k-1)*L) := by
      apply Finset.sum_le_sum
      intro m _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm r]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        ((residue_count (m.val+1)).trans (Nat.pow_le_pow_left m.isLt 4)) _)
    _ = _ := by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        ← pow_mul, show 4*(2*k) = 8*k by ring, pow_succ]
      ring

/-- Positions can be chosen by any fixed schedule of blocks. -/
abbrev Words (r n : ℕ) :=
  {w : List (Letter r) // w.length = n ∧ FreeGroup.IsReduced w}

def Records {n k L B : ℕ} (ends : Fin (2*k) → Fin (n+1))
    (links : Fin ((k-1)*L) → Fin n) (w : Words r n) (c : Record r B k L) : Prop :=
  2 ≤ c.1.val + 1 ∧
  Function.Injective (fun t : Fin (n+1) =>
    project (c.1.val+1) (FreeGroup.mk (w.val.take t.val))) ∧
  (∀ i, c.2.1 i = project (c.1.val+1) (FreeGroup.mk (w.val.take (ends i).val))) ∧
  (∀ i, c.2.2 i = w.val[(links i).val]'(by rw [w.property.1]; exact (links i).isLt))

/-- Assign every reduced word to a record. Within a fiber, prefixes of each
word are separated, chosen endpoints agree and the connecting letters agree.
No simultaneous separation of prefixes from different words is asserted. -/
theorem prefix_partition (r n k L : ℕ) (ends : Fin (2*k) → Fin (n+1))
    (links : Fin ((k-1)*L) → Fin n) :
    ∃ color : Words r n → Record r ((bits r + 9) * (n+1)^3) k L,
      ∀ w, Records ends links w (color w) := by
  have h : ∀ w : Words r n, ∃ c : Record r ((bits r + 9) * (n+1)^3) k L,
      Records ends links w c := by
    intro w
    obtain ⟨l, len, red⟩ := w
    subst n
    obtain ⟨m, lo, up, inj⟩ := prefix_separation l red
    cases m with
    | zero => omega
    | succ m =>
      refine ⟨⟨⟨m,up⟩, (fun i => project (m+1) (FreeGroup.mk (l.take (ends i).val))),
        fun i => l[(links i).val]⟩, lo, inj, fun _ => rfl, fun _ => rfl⟩
  exact ⟨fun w => (h w).choose, fun w => (h w).choose_spec⟩

end Cayley.Prefix
