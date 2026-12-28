import ProductVector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scores of the normalized interpolation on a connecting path

The polarization identity gives the sharper bound 2/L² per moving edge,
valid for any two nonnegative unit vectors supported on a common finite set.
-/

noncomputable section
namespace Cayley.Interpolation

variable {J : Type*}

def dot (S : Finset J) (u v : J → ℝ) : ℝ := ∑ a ∈ S, u a * v a

def mix (u v : J → ℝ) (t : ℝ) (a : J) : ℝ := (1 - t) * u a + t * v a

def gram (c t s : ℝ) : ℝ := (1-t)*(1-s) + t*s + ((1-t)*s + t*(1-s))*c

def scale (c t : ℝ) := Real.sqrt (gram c t t)

def path (S : Finset J) (u v : J → ℝ) (t : ℝ) (a : J) : ℝ :=
  mix u v t a / scale (dot S u v) t

variable {S : Finset J} {u v : J → ℝ} {t s c : ℝ}

theorem gram_eq (hu : dot S u u = 1) (hv : dot S v v = 1) (t s : ℝ) :
    dot S (mix u v t) (mix u v s) = gram (dot S u v) t s := by
  calc
    _ = ∑ a ∈ S, ((1-t)*(1-s)*(u a * u a) + t*s*(v a * v a) +
        ((1-t)*s + t*(1-s))*(u a * v a)) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold mix
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold dot at hu hv
      rw [hu,hv,mul_one,mul_one]
      rfl

theorem scale_sq (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scale c t ^ 2 = gram c t t ∧ 1 / 2 ≤ scale c t ^ 2 := by
  have hlo : 1 / 2 ≤ gram c t t := by
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') ht) hc
    unfold gram
    nlinarith [sq_nonneg (2*t-1)]
  rw [scale, Real.sq_sqrt (by linarith : 0 ≤ gram c t t)]
  exact ⟨rfl,hlo⟩

theorem path_dot (hu : dot S u u = 1) (hv : dot S v v = 1) (t s : ℝ) :
    dot S (path S u v t) (path S u v s) =
      gram (dot S u v) t s / (scale (dot S u v) t * scale (dot S u v) s) := by
  unfold dot path
  simp_rw [div_mul_div_comm, div_eq_mul_inv, ← Finset.sum_mul]
  exact congrArg (· * (scale (dot S u v) t * scale (dot S u v) s)⁻¹) (gram_eq hu hv t s)

theorem unit (hu : dot S u u = 1) (hv : dot S v v = 1)
    (hc : 0 ≤ dot S u v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dot S (path S u v t) (path S u v t) = 1 := by
  obtain ⟨h₁,h₂⟩ := scale_sq hc ht ht'
  rw [path_dot hu hv, ← sq, h₁, div_self]
  linarith

theorem nonneg (S : Finset J) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (a : J) :
    0 ≤ path S u v t a :=
  div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hu a)) (mul_nonneg ht (hv a)))
    (Real.sqrt_nonneg _)

theorem endpoints (S : Finset J) (u v : J → ℝ) :
    path S u v 0 = u ∧ path S u v 1 = v := by
  constructor <;> funext a <;> simp [path, mix, scale, gram]

theorem supported (hu : ∀ a ∉ S, u a = 0) (hv : ∀ a ∉ S, v a = 0)
    (t : ℝ) (a : J) (ha : a ∉ S) : path S u v t a = 0 := by
  simp [path, mix, hu a ha, hv a ha]

theorem deficit (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    1 - gram c t s / (scale c t * scale c s) ≤ 2 * (s-t)^2 := by
  obtain ⟨et,lt⟩ := scale_sq hc ht ht'
  obtain ⟨es,ls⟩ := scale_sq hc hs hs'
  have hn : 0 ≤ scale c t * scale c s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hlo : 1 / 2 ≤ scale c t * scale c s := by
    have h := mul_le_mul lt ls (by norm_num) (sq_nonneg _)
    rw [← mul_pow] at h
    nlinarith
  have he : scale c t ^ 2 + scale c s ^ 2 - 2 * gram c t s = 2 * (s-t)^2 * (1-c) := by
    rw [et,es]
    unfold gram
    ring
  rw [sub_le_comm, le_div_iff₀ (by linarith : 0 < scale c t * scale c s)]
  nlinarith [sq_nonneg (scale c t - scale c s), mul_nonneg (sq_nonneg (s-t)) hc,
    mul_le_mul_of_nonneg_left hlo (sq_nonneg (s-t))]

theorem bridge (hu : dot S u u = 1) (hv : dot S v v = 1)
    (hu' : ∀ a, 0 ≤ u a) (hv' : ∀ a, 0 ≤ v a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    1 - dot S (path S u v t) (path S u v s) ≤ 2 * (s-t)^2 := by
  rw [path_dot hu hv]
  exact deficit (Finset.sum_nonneg fun a _ => mul_nonneg (hu' a) (hv' a)) ht ht' hs hs'

/-- Two consecutive states on an interpolating path in either direction. -/
def Consecutive (S : Finset J) (L : ℕ) (f g : J → ℝ) : Prop :=
  ∃ (u v : J → ℝ) (t s : ℝ), dot S u u = 1 ∧ dot S v v = 1 ∧
    (∀ a, 0 ≤ u a) ∧ (∀ a, 0 ≤ v a) ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    |s-t| = 1 / (L : ℝ) ∧ f = path S u v t ∧ g = path S u v s

theorem Consecutive.bound {L : ℕ} {f g : J → ℝ} (h : Consecutive S L f g) :
    1 - dot S f g ≤ 2 * (1 / (L : ℝ)) ^ 2 := by
  obtain ⟨u,v,t,s,hu,hv,hu',hv',ht,ht',hs,hs',he,rfl,rfl⟩ := h
  rw [← he, sq_abs]
  exact bridge hu hv hu' hv' ht ht' hs hs'

/-- A product test on a doubled graph. With m joining paths of L
edges each, at most 2mL edges contribute to a single generator. -/
theorem wreath_score {X : Type*} [Fintype X] [DecidableEq X] [Group J]
    {L m : ℕ} (hL : 0 < L) (s : Wreath X J) (ξ : X → J → ℝ) (bad : Finset X)
    (hcard : bad.card ≤ 2 * m * L)
    (hξ : ∀ x, dot S (ξ x) (ξ x) = 1) (hpos : ∀ x a, 0 ≤ ξ x a)
    (hgood : ∀ x ∉ bad, ∀ a, ξ (s.perm x) (a * s.label x) = ξ x a)
    (hbad : ∀ x ∈ bad, s.label x = 1 ∧ Consecutive S L (ξ x) (ξ (s.perm x))) :
    1 - Wreath.score S ξ s ≤ 4 * (m : ℝ) / L := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hgood' (x : X) (hx : x ∉ bad) : Wreath.entry S ξ s x = 1 := by
    simp only [Wreath.entry, hgood x hx]
    exact hξ x
  have hbad' (x : X) (hx : x ∈ bad) :
      1 - Wreath.entry S ξ s x ≤ 2 * (1 / (L : ℝ)) ^ 2 := by
    obtain ⟨he,hc⟩ := hbad x hx
    simp only [Wreath.entry, he, mul_one]
    exact hc.bound
  refine (Wreath.near S ξ s hpos bad _ (by positivity) hgood' hbad').trans ?_
  have hcard' : (bad.card : ℝ) ≤ 2 * (m : ℝ) * L := by exact_mod_cast hcard
  apply (mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ 2 * (1 / (L : ℝ)) ^ 2)).trans
  apply le_of_eq
  field_simp
  ring

theorem Consecutive.symm {L : ℕ} {f g : J → ℝ} (h : Consecutive S L f g) :
    Consecutive S L g f := by
  obtain ⟨u,v,t,s,hu,hv,hu',hv',ht,ht',hs,hs',he,ef,eg⟩ := h
  exact ⟨u,v,s,t,hu,hv,hu',hv',hs,hs',ht,ht',(abs_sub_comm t s).trans he,eg,ef⟩

theorem consecutive_grid (hu : dot S u u = 1) (hv : dot S v v = 1)
    (hu' : ∀ a, 0 ≤ u a) (hv' : ∀ a, 0 ≤ v a) {j L : ℕ} (hj : j < L) :
    Consecutive S L (path S u v ((j : ℝ) / L)) (path S u v (((j : ℝ)+1) / L)) := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have h1 : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  refine ⟨u,v,_,_,hu,hv,hu',hv',by positivity,?_,by positivity,?_,?_,rfl,rfl⟩
  · rw [div_le_iff₀ hL]
    linarith
  · rw [div_le_iff₀ hL]
    linarith
  · rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]

section Blocks
variable [DecidableEq J]

/-- Normalized indicator of the finite subgroup at a block vertex. -/
def block (B : Finset J) (a : J) : ℝ :=
  if a ∈ B then (Real.sqrt (B.card : ℝ))⁻¹ else 0

theorem block_nonneg (B : Finset J) (a : J) : 0 ≤ block B a := by
  unfold block
  split <;> positivity

theorem block_supported {B : Finset J} (h : B ⊆ S) (a : J) (ha : a ∉ S) :
    block B a = 0 := by
  simp [block, show a ∉ B from fun hx => ha (h hx)]

theorem block_unit {B : Finset J} (h : B ⊆ S) (hne : B.Nonempty) :
    dot S (block B) (block B) = 1 := by
  have hp : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  unfold dot
  rw [← Finset.sum_subset h (fun x _ hx => by simp [block,hx])]
  calc
    _ = ∑ _ ∈ B, (Real.sqrt (B.card : ℝ))⁻¹ ^ 2 :=
      Finset.sum_congr rfl (fun x hx => by simp [block, hx, sq])
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']

theorem block_invariant [Group J] {B : Finset J} (H : Subgroup J)
    (h : ∀ a, a ∈ B ↔ a ∈ H) {g : J} (hg : g ∈ H) (a : J) :
    block B (a * g) = block B a := by
  have he : a * g ∈ B ↔ a ∈ B := (h _).trans ((H.mul_mem_cancel_right hg).trans (h _).symm)
  by_cases ha : a ∈ B
  · simp [block, ha, he.mpr ha]
  · simp [block, ha, mt he.mp ha]

end Blocks
end Cayley.Interpolation
