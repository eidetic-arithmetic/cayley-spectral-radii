import Coding

/-!
# Rational windows for a protected fork

The lattice can use a much finer mesh than the separation between
adjacent windows. This keeps both endpoint tests strict even when an
endpoint lies on the rational lattice.
-/

namespace Cayley.Grid

def cut (p w m : ℕ) : ℚ := ((p + 53*w : ℕ) : ℚ) / m

noncomputable section

def point (p w m i : ℕ) : ℝ := ((p + i*w : ℕ) : ℝ) / m

def Inside (p w m i : ℕ) (x : ℝ) : Prop :=
  point p w m i < x ∧ x < point p w m (i+1)

variable {p w m i : ℕ} {r s A D C : ℝ}

lemma cut_eq (p w m : ℕ) : (cut p w m : ℝ) = point p w m 53 := by
  simp [cut,point]

lemma inside_iff (hm : 0 < m) :
    Inside p w m i r ↔ (p:ℝ) + i*w < r*m ∧ r*m < (p:ℝ) + ((i:ℝ)+1)*w := by
  unfold Inside point
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  push_cast
  rfl

/-- The first grid point is the predecessor of the floor at r.
Rounding down both p and w leaves an error under 102 mesh units at s. -/
theorem choose (hr : 0 < r) (hs : r < s) :
    ∃ p w m : ℕ, 0 < w ∧ 0 < m ∧ Inside p w m 0 r ∧ Inside p w m 100 s := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2/r) (10400/(s-r)))
  rw [max_lt_iff] at hm
  have h : 2 < r*m := (div_lt_iff₀' hr).mp hm.1
  have h' : 10400 < (s-r)*m := (div_lt_iff₀' (sub_pos.mpr hs)).mp hm.2
  have hm' : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < 2/r).trans hm.1)
  let n := ⌊r*m⌋₊
  let w := ⌊(s-r)*m/100⌋₊
  have hn : (n:ℝ) ≤ r*m := Nat.floor_le (by positivity)
  have hn' : r*m < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hw : (w:ℝ) ≤ (s-r)*m/100 := Nat.floor_le (by positivity)
  have hw' : (s-r)*m/100 < (w:ℝ) + 1 := Nat.lt_floor_add_one _
  have hnp : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  refine ⟨n-1,w,m,Nat.cast_pos.mp (by linarith : 0 < (w:ℝ)),hm',?_,?_⟩
  all_goals
    rw [inside_iff hm', Nat.cast_sub hnp]
    push_cast
    constructor <;> linarith

lemma point_eq (p w m i : ℕ) :
    point p w m i = (p:ℝ)/m + i * ((w:ℝ)/m) := by
  unfold point
  push_cast
  rw [add_div, mul_div_assoc]

theorem preselect (hw : 0 < w) (hm : 0 < m)
    (hr : Inside p w m 0 r) (hs : Inside p w m 100 s) :
    r < point p w m 28 ∧ point p w m 28 < point p w m 29 ∧
    point p w m 29 < point p w m 45 ∧ point p w m 45 < point p w m 46 ∧
    point p w m 46 < (cut p w m:ℝ) ∧ (cut p w m:ℝ) < point p w m 61 ∧
    point p w m 61 < point p w m 62 ∧ point p w m 62 < s := by
  have h : 0 < (w:ℝ)/m := by positivity
  simp only [Inside, cut_eq, point_eq] at hr hs ⊢
  push_cast at hr hs ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem sound (hw : 0 < w) (hm : 0 < m)
    (hr : Inside p w m 0 r) (hs : Inside p w m 100 s)
    (hA : Inside p w m 28 A) (hD : Inside p w m 45 D) (hC : Inside p w m 61 C) :
    r < A ∧ A < D ∧ D < (cut p w m:ℝ) ∧ (cut p w m:ℝ) < C ∧ C < s ∧
      C-r ≤ 3/4*(s-r) ∧ s-A ≤ 3/4*(s-r) ∧ s-D ≤ 3/4*(s-r) := by
  have h : 0 < (w:ℝ)/m := by positivity
  simp only [Inside, cut_eq, point_eq] at hr hs hA hD hC ⊢
  push_cast at hr hs hA hD hC ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end
end Cayley.Grid
