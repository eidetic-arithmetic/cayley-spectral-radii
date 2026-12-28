import Marking
import Coding

/-!
# Spectral radii for every marking type

A label type has a singleton sector of size a and b disjoint inverse pairs.
The operator norm is that of the normalized sum in the regular representation.
The upper and lower endpoints are included without a strictness hypothesis.
-/

noncomputable section
namespace Cayley.Marking

variable {a b : ℕ}

/-- Witnessed by an infinite residually finite group and a simple,
symmetric, generating marking of exactly the specified type. -/
def Realized (a b : ℕ) (hd : 2 ≤ a+2*b) (x : ℝ) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Infinite H) (_ : Group.ResiduallyFinite H)
    (f : Label a b → H), Proper f ∧ norm hd f = x

theorem all_degrees (a b : ℕ) (hd : 2 ≤ a+2*b) (x : ℝ) :
    Realized a b hd x ↔
      x ∈ Set.Icc (2 * Real.sqrt ((↑(a+2*b : ℕ) : ℝ)-1) / ↑(a+2*b : ℕ)) 1 := by
  constructor
  · rintro ⟨H,_,_,_,f,hf,rfl⟩
    exact universal hd hf
  · intro hx
    have : Countable (source (turn a b)) := source_countable a b
    obtain ⟨l,u,lo,hi⟩ := endpoints a b hd
    obtain ⟨N,hn,_,hB,hx',rf⟩ := residual_interval (law a b hd) (symmetric hd) l u
      bot_le (lo.le.trans hx.1) (hx.2.trans hi.ge)
    exact ⟨_,_,infinite hd hB,rf,down N,proper hB,(radius_down hd N).trans hx'⟩

theorem cubic (x : ℝ) :
    (Realized 3 0 (by decide) x ↔ x ∈ Set.Icc (2 * Real.sqrt 2 / 3) 1) ∧
    (Realized 1 1 (by decide) x ↔ x ∈ Set.Icc (2 * Real.sqrt 2 / 3) 1) := by
  constructor
  · simpa [show (3:ℝ)-1 = 2 by norm_num] using all_degrees 3 0 (by decide) x
  · simpa [show (3:ℝ)-1 = 2 by norm_num] using all_degrees 1 1 (by decide) x

theorem quartic (x : ℝ) :
    (Realized 4 0 (by decide) x ↔ x ∈ Set.Icc (2 * Real.sqrt 3 / 4) 1) ∧
    (Realized 2 1 (by decide) x ↔ x ∈ Set.Icc (2 * Real.sqrt 3 / 4) 1) ∧
    (Realized 0 2 (by decide) x ↔ x ∈ Set.Icc (2 * Real.sqrt 3 / 4) 1) := by
  refine ⟨?_,?_,?_⟩
  · simpa [show (4:ℝ)-1 = 3 by norm_num] using all_degrees 4 0 (by decide) x
  · simpa [show (4:ℝ)-1 = 3 by norm_num] using all_degrees 2 1 (by decide) x
  · simpa [show (4:ℝ)-1 = 3 by norm_num] using all_degrees 0 2 (by decide) x

/-- A single binary stream can be recovered from the marked kernel.
No computability claim is used here. -/
theorem many (hd : 2 ≤ a+2*b) {x : ℝ} (hl : Tree.edge (↑(a+2*b : ℕ)) < x) (hr : x ≤ 1) :
    ∃ N : (ℕ → Bool) → Subgroup (source (turn a b)), Function.Injective N ∧
      ∀ z, ∃ _ : (N z).Normal, Infinite (source (turn a b) ⧸ N z) ∧
        Group.ResiduallyFinite (source (turn a b) ⧸ N z) ∧
        Proper (down (N z)) ∧ norm hd (down (N z)) = x := by
  have : Countable (source (turn a b)) := source_countable a b
  obtain ⟨l,u,lo,hi⟩ := endpoints a b hd
  obtain ⟨N,inj,h⟩ := many_kernels (μ := law a b hd) (symmetric hd) l u bot_le
    (lo.le.trans_lt hl) (hr.trans hi.ge)
  refine ⟨N,inj,?_⟩
  intro z
  obtain ⟨hn,_,hB,hx,rf⟩ := h z
  exact ⟨hn,infinite hd hB,rf,proper hB,(radius_down hd _).trans hx⟩

end Cayley.Marking
