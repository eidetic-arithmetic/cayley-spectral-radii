import Wreath
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Product tests on the whole wreath group

The coefficient functions have a common finite support bound S in an arbitrary
group J. The sum over permutations and the finite box Sˣ includes every
nonzero term of every right-regular coefficient against the product vector.
-/

noncomputable section
namespace Cayley.Wreath

variable {X J : Type*} [Fintype X] [DecidableEq X] [Group J]

def normalizer (X : Type*) [Fintype X] [DecidableEq X] :=
  (Real.sqrt (Fintype.card (Equiv.Perm X) : ℝ))⁻¹

def vector (v : X → J → ℝ) (g : Wreath X J) : ℝ :=
  normalizer X * ∏ x, v (g.perm x) (g.label x)

def box (X : Type*) [Fintype X] [DecidableEq X] (S : Finset J) :=
  Fintype.piFinset (fun _ : X => S)

omit [Group J] in
theorem supported {v : X → J → ℝ} {S : Finset J}
    (hs : ∀ x a, a ∉ S → v x a = 0) {g : Wreath X J} (e : g.label ∉ box X S) :
    vector v g = 0 := by
  rw [box, Fintype.mem_piFinset] at e
  obtain ⟨x,hx⟩ := not_forall.mp e
  unfold vector
  rw [Finset.prod_eq_zero (Finset.mem_univ x) (hs _ _ hx), mul_zero]

def score (S : Finset J) (v : X → J → ℝ) (s : Wreath X J) : ℝ :=
  ∑ p : Equiv.Perm X, ∑ c ∈ box X S,
    vector v ⟨p,c⟩ * vector v (⟨p,c⟩ * s)

def entry (S : Finset J) (v : X → J → ℝ) (s : Wreath X J) (x : X) : ℝ :=
  ∑ a ∈ S, v x a * v (s.perm x) (a * s.label x)

theorem slice (S : Finset J) (v : X → J → ℝ) (s : Wreath X J) (p : Equiv.Perm X) :
    ∑ c ∈ box X S, vector v ⟨p,c⟩ * vector v (⟨p,c⟩ * s) =
      normalizer X ^ 2 * ∏ x, entry S v s x := by
  let u (x : X) (a : J) := v (p x) a * v (s.perm (p x)) (a * s.label (p x))
  calc
    _ = ∑ c ∈ box X S, normalizer X ^ 2 * ∏ x, u x (c x) := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [vector, perm_mul, cocycle, u, Finset.prod_mul_distrib, sq]
      exact mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [← Finset.mul_sum, box, Finset.sum_prod_piFinset S u,
        ← Equiv.prod_comp p (entry S v s)]
      rfl

theorem score_eq (S : Finset J) (v : X → J → ℝ) (s : Wreath X J) :
    score S v s = ∏ x, entry S v s x := by
  unfold score
  simp_rw [slice]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm X) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [normalizer, inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne', one_mul]

theorem unit (S : Finset J) (v : X → J → ℝ)
    (hv : ∀ x, ∑ a ∈ S, (v x a) ^ 2 = 1) :
    ∑ p : Equiv.Perm X, ∑ c ∈ box X S, (vector v ⟨p,c⟩) ^ 2 = 1 := by
  simpa [score, entry, ← sq, hv] using (score_eq S v 1)

omit [Group J] [Fintype X] in
/-- This form of the product bound needs no upper bound on the factors.
The costs are nonnegative upper bounds on the individual deficits. -/
theorem defect (e c : X → ℝ) (he : ∀ x, 0 ≤ e x) (hc : ∀ x, 0 ≤ c x)
    (h : ∀ x, 1 - e x ≤ c x) (s : Finset X) :
    1 - ∏ x ∈ s, e x ≤ ∑ x ∈ s, c x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    by_cases hs : (∑ z ∈ s, c z) ≤ 1
    · have hs0 := Finset.sum_nonneg (s := s) (fun z _ => hc z)
      have hm := mul_le_mul_of_nonneg_left ih (he x)
      have hn := mul_le_mul_of_nonneg_right (h x) (sub_nonneg.mpr hs)
      nlinarith [mul_nonneg (hc x) hs0]
    · have hp := mul_nonneg (he x) (Finset.prod_nonneg (s := s) (fun z _ => he z))
      linarith [hc x]

theorem near (S : Finset J) (v : X → J → ℝ) (s : Wreath X J)
    (hv : ∀ x a, 0 ≤ v x a) (bad : Finset X) (δ : ℝ) (hd : 0 ≤ δ)
    (good : ∀ x, x ∉ bad → entry S v s x = 1)
    (bridge : ∀ x ∈ bad, 1 - entry S v s x ≤ δ) :
    1 - score S v s ≤ bad.card * δ := by
  rw [score_eq]
  let c (x : X) := if x ∈ bad then δ else 0
  have hn (x : X) : 0 ≤ entry S v s x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (hv _ _) (hv _ _)
  have h0 (x : X) : 0 ≤ c x := by dsimp [c]; split <;> simp [hd]
  have h (x : X) : 1 - entry S v s x ≤ c x := by
    by_cases hx : x ∈ bad
    · simpa [c, hx] using bridge x hx
    · simp [good x hx, c, hx]
  apply (defect _ _ hn h0 h Finset.univ).trans
  simp [c]

end Cayley.Wreath
