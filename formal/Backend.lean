import Program
import Grid

/-! Interface for the finite table operations and the two integer cut tests. -/
noncomputable section
open scoped Classical
namespace Cayley.Effective

structure Backend (T : Type) [Primcodable T] where
  meet : T → T → T
  sub : T → ℕ → T
  fin : T → ℕ → T
  kill : T → ℕ → ℕ
  below : T → ℕ → ℕ → ℕ → Prop
  above : T → ℕ → ℕ → ℕ → Prop
  meet_prim : Primrec₂ meet
  sub_prim : Primrec₂ sub
  fin_prim : Primrec₂ fin
  kill_prim : Primrec₂ kill
  below_prim : PrimrecPred (fun y : T × ℕ × ℕ × ℕ => below y.1 y.2.1 y.2.2.1 y.2.2.2)
  above_prim : PrimrecPred (fun y : T × ℕ × ℕ × ℕ => above y.1 y.2.1 y.2.2.1 y.2.2.2)

variable {T G I : Type} [Primcodable T] [Group G] [Fintype I]
def FiniteKernel (N : Subgroup G) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (φ : G →* H), N = φ.ker

structure Sound (D : Backend T) (μ : Walk G I) (enum : ℕ → G)
    (R : T → Subgroup G → Prop) : Prop where
  present : ∀ N, V N → ∃ a, R a N
  virtual : ∀ {a N}, R a N → V N
  meet : ∀ {a A b B}, R a A → R b B → R (D.meet a b) (A ⊓ B)
  sub : ∀ {a A}, R a A → ∀ j, ∃ P, R (D.sub a j) P ∧ A ≤ P
  fin : ∀ {a A}, R a A → ∀ j, ∃ P, R (D.fin a j) P ∧ A ≤ P ∧ FiniteKernel P
  detect : ∀ {a A}, R a A → ∀ g : G, ∃ j P, R (D.fin a j) P ∧ A ≤ P ∧ FiniteKernel P ∧ (g ∉ A → g ∉ P)
  cut : ∀ {a A}, R a A → ∀ {B : Subgroup G}, V B → A ≤ B → ∀ {l u : ℝ},
    μ.radius A ≤ l → l < u → u ≤ μ.radius B →
      ∃ j P, R (D.sub a j) P ∧ A ≤ P ∧ l < μ.radius (B ⊓ P) ∧ μ.radius (B ⊓ P) < u
  kill : ∀ {a A}, R a A → ∀ i, D.kill a i = Coding.truth (enum i ∈ A)
  below : ∀ {a A}, R a A → ∀ u v : ℕ, 0 < v →
    (μ.radius A < (u:ℝ)/v ↔ ∃ t, D.below a u v t)
  above : ∀ {a A}, R a A → ∀ u v : ℕ, 0 < v →
    ((u:ℝ)/v < μ.radius A ↔ ∃ t, D.above a u v t)

end Cayley.Effective
