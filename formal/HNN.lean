import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.Index

/-!
# The finite permutation image of the window HNN extension

Use the faithful right regular representation by inverse translations. Match
the left cosets of the overlap subgroups, keeping the prescribed shift on the
second coordinate. An independent integral coordinate records the exponent
sum of the stable letter.
-/

namespace Cayley.Window

variable {K : Type*} [Group K] {A B : Subgroup K}

def regular : K →* Equiv.Perm K where
  toFun g := ⟨fun x => x * g⁻¹, fun x => x * g, fun x => inv_mul_cancel_right x _,
    fun x => mul_inv_cancel_right x _⟩
  map_one' := by apply Equiv.ext; intro x; simp
  map_mul' g h := by apply Equiv.ext; intro x; simp [mul_inv_rev, mul_assoc]

theorem regular_injective : Function.Injective (regular (K := K)) := by
  intro g h e
  have hx : 1 * g⁻¹ = 1 * h⁻¹ := congrArg (fun p => p 1) e
  simpa using hx

noncomputable def chart (A : Subgroup K) : ((K ⧸ A) × A) ≃ K :=
  Equiv.ofBijective (fun z => z.1.out * ↑z.2) (by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ e
      change x.out * a = y.out * b at e
      have q := congrArg (fun g : K => (QuotientGroup.mk g : K ⧸ A)) e
      rw [QuotientGroup.mk_mul_of_mem _ a.property, QuotientGroup.mk_mul_of_mem _ b.property,
        QuotientGroup.out_eq', QuotientGroup.out_eq'] at q
      subst y
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    · intro k
      let x : K ⧸ A := QuotientGroup.mk k
      exact ⟨(x, ⟨x.out⁻¹ * k, QuotientGroup.eq.mp (QuotientGroup.out_eq' x)⟩),
        mul_inv_cancel_left _ _⟩)

theorem match_cosets [Finite K] (φ : A ≃* B) : Nonempty ((K ⧸ A) ≃ (K ⧸ B)) := by
  apply Finite.card_eq.mp
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := A))
  rw [← A.card_eq_card_quotient_mul_card_subgroup, Nat.card_congr φ.toEquiv,
    ← B.card_eq_card_quotient_mul_card_subgroup]

theorem implement [Finite K] (φ : A ≃* B) :
    ∃ p : Equiv.Perm K, ∀ a : A, p * regular (a : K) = regular (φ a : K) * p := by
  obtain ⟨e⟩ := match_cosets φ
  let p := (chart A).symm.trans ((Equiv.prodCongr e φ.toEquiv).trans (chart B))
  have hp (x : K ⧸ A) (a : A) : p (x.out * ↑a) = (e x).out * ↑(φ a) := by
    change p (chart A (x,a)) = _
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨p, ?_⟩
  intro a
  apply Equiv.ext
  intro k
  obtain ⟨⟨x,c⟩,rfl⟩ := (chart A).surjective k
  change p (x.out * ↑c * (a : K)⁻¹) = p (x.out * ↑c) * (φ a : K)⁻¹
  rw [mul_assoc, hp x c]
  change p (x.out * ↑(c * a⁻¹)) = _
  rw [hp, map_mul, map_inv]
  simp [mul_assoc]

theorem finite_image [Finite K] (φ : A ≃* B) :
    ∃ f : HNNExtension K A B φ →* Equiv.Perm K,
      Function.Injective (f.comp HNNExtension.of) ∧ f.ker.FiniteIndex := by
  obtain ⟨p,hp⟩ := implement φ
  refine ⟨HNNExtension.lift regular p hp, ?_, inferInstance⟩
  simpa only [MonoidHom.coe_comp, Function.comp_def, HNNExtension.lift_of] using
    (regular_injective (K := K))

open Multiplicative HNNExtension

def height (φ : A ≃* B) : HNNExtension K A B φ →* Multiplicative ℤ :=
  HNNExtension.lift 1 (ofAdd 1) (by intro a; simp)

@[simp] theorem height_of (φ : A ≃* B) (g : K) : height φ (of g) = 1 := by
  simp [height]

@[simp] theorem height_pow (φ : A ≃* B) (n : ℤ) :
    height φ (t ^ n) = ofAdd n := by
  simp [height, ← ofAdd_zsmul]

/-- A quotient into the product of a finite group and an infinite cyclic group.
The second projection surjects and has finite kernel on the image. -/
theorem infinite_image [Finite K] (φ : A ≃* B) :
    ∃ f : HNNExtension K A B φ →* Equiv.Perm K × Multiplicative ℤ,
      Function.Injective (f.comp of) ∧ (∀ g : K, (f (of g)).2 = 1) ∧
      (∀ n : ℤ, (f (t ^ n)).2 = ofAdd n) ∧
      Function.Surjective (fun z : f.range => z.val.2) ∧
      Finite {z : f.range // z.val.2 = 1} := by
  obtain ⟨u,hu,_⟩ := finite_image φ
  let f := u.prod (height φ)
  refine ⟨f, ?_, height_of φ, height_pow φ, ?_, ?_⟩
  · intro g h e
    exact hu (congrArg Prod.fst e)
  · intro n
    exact ⟨⟨f (t ^ n.toAdd), ⟨_,rfl⟩⟩, height_pow φ n.toAdd⟩
  · apply Finite.of_injective (fun z : {z : f.range // z.val.2 = 1} => z.val.val.1)
    intro z w e
    exact Subtype.ext (Subtype.ext (Prod.ext e (z.property.trans w.property.symm)))

/-- The overlap equations force the entire tuple of conjugates, including
repeated entries. The statement also admits the one-site window. -/
theorem conjugates (φ : A ≃* B) {m : ℕ} (s : ℕ → K)
    (hs : ∀ i, i + 1 < m → ∃ a : A, (a : K) = s i ∧ (φ a : K) = s (i+1))
    (i : ℕ) (hi : i < m) :
    (of (s i) : HNNExtension K A B φ) = t ^ i * of (s 0) * (t ^ i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,ha,ha'⟩ := hs i hi
    rw [← ha', HNNExtension.equiv_eq_conj, ha, ih (Nat.lt_of_succ_lt hi), pow_succ',
      mul_inv_rev]
    simp only [mul_assoc]

end Cayley.Window
