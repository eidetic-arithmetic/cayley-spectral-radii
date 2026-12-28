import Convolution
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Free-group sphere and ball convolution bounds

Apply the simultaneous incidence estimate to exact letter cancellations.
On the ball we need only count the possible lengths of the multiplier
for each fixed number of surviving letters.
-/

noncomputable section
open Finset FreeGroup
namespace Cayley.Convolution.Free
variable {α : Type*} [DecidableEq α]

private theorem reduction (w v : List (α × Bool)) (hw : IsReduced w)
    (hv : IsReduced v) :
    ∃ u z y, w = u ++ z ∧ v = invRev z ++ y ∧ reduce (w ++ v) = u ++ y := by
  induction w with
  | nil => exact ⟨[], [], v, rfl, rfl, hv.reduce_eq⟩
  | cons a w ih =>
    obtain ⟨u,z,y,e,hv',out⟩ := ih (List.IsChain.tail hw)
    rw [List.cons_append, reduce.cons, out]
    cases u with
    | nil =>
      simp only [List.nil_append] at e ⊢
      subst w
      cases y with
      | nil => exact ⟨[a],z,[],rfl,hv',rfl⟩
      | cons b t =>
        by_cases h : a.1 = b.1 ∧ a.2 = !b.2
        · refine ⟨[],a :: z,t,rfl,?_,?_⟩
          · rw [hv', invRev_cons, List.append_assoc]
            have e : invRev [a] = [b] := by
              rcases a with ⟨i,x⟩
              rcases b with ⟨j,y⟩
              simp [invRev] at *
              grind
            rw [e]; rfl
          · simp [h]
        · exact ⟨[a],z,b::t,rfl,hv',by simp [h]⟩
    | cons b t =>
      rw [List.cons_append] at e
      subst w
      have h : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := by
        rintro ⟨h₁,h₂⟩
        have hh := (isReduced_cons_cons.mp hw).1 h₁
        simp [hh] at h₂
      exact ⟨a::b::t,z,y,rfl,hv',by simp [h]⟩

private def fits (p : ℕ) (w v : FreeGroup α) : Prop :=
  w.toWord.take p = (w*v).toWord.take p ∧
    w.toWord.drop p = invRev (v.toWord.take (w.toWord.length - p))

private theorem has_cut (w v : FreeGroup α) :
    ∃ p ≤ w.toWord.length, fits p w v := by
  obtain ⟨u,z,y,e,e',out⟩ := reduction w.toWord v.toWord isReduced_toWord isReduced_toWord
  refine ⟨u.length, by simp [e], ?_⟩
  unfold fits
  rw [toWord_mul, out, e, e', List.take_left, List.take_left, List.drop_left]
  simp only [List.length_append, Nat.add_sub_cancel_left]
  have h : List.take z.length (invRev z ++ y) = invRev z := by
    simpa only [invRev_length] using (List.take_left (l₁ := invRev z) (l₂ := y))
  rw [h, invRev_invRev]
  exact ⟨trivial, rfl⟩

open scoped Classical in
private def slice (V : Finset (FreeGroup α)) (p : ℕ) (w : FreeGroup α) :=
  V.filter (fits p w)

private theorem mem_slice (V : Finset (FreeGroup α)) (p : ℕ) (w v : FreeGroup α) :
    v ∈ slice V p w ↔ v ∈ V ∧ fits p w v := by
  classical
  simp [slice]

private theorem recover (V : Finset (FreeGroup α)) (p : ℕ)
    (w v t : FreeGroup α) (hv : v ∈ slice V p w) (ht : t ∈ (slice V p w).image (w * ·)) :
    w.toWord = t.toWord.take p ++ invRev (v.toWord.take (w.toWord.length - p)) := by
  obtain ⟨v',hv',rfl⟩ := mem_image.mp ht
  rw [← ((mem_slice ..).mp hv').2.1, ← ((mem_slice ..).mp hv).2.2, List.take_append_drop]


/-- A stronger bound for a ball intersected with any prescribed set of lengths. -/
theorem lengths_bound (F : Finset (FreeGroup α)) (f : FreeGroup α → ℂ)
    (n : ℕ) (D : Finset ℕ)
    (hlen : ∀ w ∈ F, w.toWord.length ≤ n) (hd : ∀ w ∈ F, w.toWord.length ∈ D) :
    ‖convolution F f‖ ≤
      (n + 1 : ℝ) * Real.sqrt D.card * Real.sqrt (∑ w ∈ F, ‖f w‖^2) := by
  classical
  refine opNorm_le_of_trilinear F f _ (by positivity) fun V T g h hg hh ht => ?_
  calc
    _ ≤ ∑ w ∈ F, ‖f w‖ * ∑ p ∈ range (n+1), ∑ v ∈ slice V p w, g v * h (w*v) := by
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [slice, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      obtain ⟨p,hp,hc⟩ := has_cut w v
      have hnn : ∀ j ∈ range (n+1), (0 : ℝ) ≤ if fits j w v then g v * h (w*v) else 0 := by
        intro j _
        split <;> [exact mul_nonneg (hg v) (hh _); exact le_rfl]
      exact le_trans (le_of_eq (ite_eq_left hc).symm)
        (single_le_sum hnn (mem_range.mpr (Nat.lt_succ_of_le (hp.trans (hlen w hw)))))
    _ = ∑ p ∈ range (n+1), ∑ w ∈ F, ‖f w‖ * ∑ v ∈ slice V p w, g v * h (w*v) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ range (n+1), Real.sqrt D.card *
        (Real.sqrt (mass F (fun w => ‖f w‖)) * Real.sqrt (mass V g) * Real.sqrt (mass T h)) := by
      refine sum_le_sum fun p _ => cut_bound F V T (fun w => ‖f w‖) g h (slice V p) _ ?_ ?_ ?_
      · exact fun _ _ _ hv => ((mem_slice ..).mp hv).1
      · intro w hw t hmem
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hmem
        exact ht w hw v ((mem_slice ..).mp hv).1
      · intro v _ t _
        apply card_le_card_of_injOn (fun w : FreeGroup α => w.toWord.length)
        · exact fun w hw => hd w (mem_filter.mp hw).1
        · intro w hw y hy he
          change w.toWord.length = y.toWord.length at he
          obtain ⟨_, hv, ht⟩ := mem_filter.mp hw
          obtain ⟨_, h'v, h't⟩ := mem_filter.mp hy
          apply toWord_injective
          calc
            w.toWord = _ := recover V p w v t hv ht
            _ = y.toWord := by rw [he]; exact (recover V p y v t h'v h't).symm
    _ = _ := by simp [mass, mul_assoc]

/-- Haagerup's sphere bound. -/
theorem sphere_bound (F : Finset (FreeGroup α)) (f : FreeGroup α → ℂ)
    (n : ℕ) (hlen : ∀ w ∈ F, w.toWord.length = n) :
    ‖convolution F f‖ ≤ (n + 1 : ℝ) * Real.sqrt (∑ w ∈ F, ‖f w‖^2) := by
  simpa using lengths_bound F f n {n} (fun w hw => (hlen w hw).le)
    (fun w hw => mem_singleton.mpr (hlen w hw))

/-- Haagerup's ball bound with the factor written as (n+1) times its square root. -/
theorem ball_bound (F : Finset (FreeGroup α)) (f : FreeGroup α → ℂ)
    (n : ℕ) (hlen : ∀ w ∈ F, w.toWord.length ≤ n) :
    ‖convolution F f‖ ≤
      (n + 1 : ℝ) * Real.sqrt (n+1) * Real.sqrt (∑ w ∈ F, ‖f w‖^2) := by
  simpa using lengths_bound F f n (range (n+1)) hlen
    (fun w hw => mem_range.mpr (Nat.lt_succ_of_le (hlen w hw)))

end Cayley.Convolution.Free
