import Range
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Abstract isomorphism classes at fixed radius

A quotient of a finitely generated group is determined as a marked quotient
by the images of a fixed finite generating family. For each abstract type
this leaves only countably many kernels. No continuum hypothesis is needed.
-/

noncomputable section
open Cardinal
open scoped Classical
namespace Cayley.Marking

abbrev Stream := ℕ → Bool

namespace Abstract
variable {G I : Type} [Group G] [Countable G] [Finite I]
    (N : Stream → Subgroup G) [∀ x, (N x).Normal]

def same : Setoid Stream where
  r x y := Nonempty ((G ⧸ N x) ≃* (G ⧸ N y))
  iseqv := {
    refl := fun _ => ⟨MulEquiv.refl _⟩
    symm := fun e => ⟨e.some.symm⟩
    trans := fun e f => ⟨e.some.trans f.some⟩ }

abbrev Kinds := Quotient (same N)
abbrev kind := Quotient.mk (same N)

theorem countable_fiber (hin : Function.Injective N) (f : I → G)
    (hf : Subgroup.closure (Set.range f) = ⊤) (q : Kinds N) :
    Countable {x : Stream // kind N x = q} := by
  let F := {x : Stream // kind N x = q}
  have e (x : F) : Nonempty ((G ⧸ N x.val) ≃* (G ⧸ N q.out)) :=
    Quotient.exact (x.property.trans q.out_eq.symm)
  let h (x : F) := (e x).some.toMonoidHom.comp (QuotientGroup.mk' (N x.val))
  have ker (x : F) : (h x).ker = N x.val := by
    unfold h
    rw [MonoidHom.ker_comp_of_injective _ _ (e x).some.injective, QuotientGroup.ker_mk']
  have : Countable (G ⧸ N q.out) := (QuotientGroup.mk'_surjective (N q.out)).countable
  let names : F → I → G ⧸ N q.out := fun x i => h x (f i)
  have inj : Function.Injective names := by
    intro x y eq
    have hh : h x = h y := by
      apply MonoidHom.eq_of_eqOn_dense hf
      rintro _ ⟨i,rfl⟩
      exact congrFun eq i
    apply Subtype.ext
    apply hin
    rw [← ker,← ker,hh]
  exact inj.countable

theorem stream_card : #Stream = 𝔠 := by
  rw [show Stream = (ℕ → Bool) from rfl, mk_arrow, mk_nat, mk_bool]
  simp

theorem kinds_card (hin : Function.Injective N) (f : I → G)
    (hf : Subgroup.closure (Set.range f) = ⊤) : #(Kinds N) = 𝔠 := by
  have count (q : Kinds N) := countable_fiber N hin f hf q
  let fiber (q : Kinds N) := {x : Stream // kind N x = q}
  have exists_code (q : Kinds N) : ∃ c : fiber q → ℕ, Function.Injective c :=
    Countable.exists_injective_nat _
  choose c hc using exists_code
  let encode : (Σ q, fiber q) → Kinds N × ℕ := fun x => (x.1, c x.1 x.2)
  have inj : Function.Injective encode := by
    rintro ⟨q,x⟩ ⟨r,y⟩ e
    have hq : q = r := congrArg Prod.fst e
    subst r
    have hxy : x = y := hc q (congrArg Prod.snd e)
    subst y
    rfl
  have low : 𝔠 ≤ #(Kinds N) * ℵ₀ := by
    have bound := Cardinal.mk_le_of_injective inj
    rw [mk_prod,lift_id,lift_id,mk_nat] at bound
    rw [← stream_card,← mk_congr (Equiv.sigmaFiberEquiv (kind N))]
    exact bound
  have cmp := low.trans (mul_le_max_of_aleph0_le_right le_rfl)
  have hi : #(Kinds N) ≤ 𝔠 := mk_quotient_le.trans stream_card.le
  exact le_antisymm hi ((le_max_iff.mp cmp).resolve_right aleph0_lt_continuum.not_ge)

/-- Choose one representative per abstract isomorphism class. -/
theorem select (hin : Function.Injective N) (f : I → G)
    (hf : Subgroup.closure (Set.range f) = ⊤) :
    ∃ u : Stream → Stream, ∀ x y,
      Nonempty ((G ⧸ N (u x)) ≃* (G ⧸ N (u y))) → x = y := by
  obtain ⟨j⟩ := (Cardinal.le_def Stream (Kinds N)).mp
    (stream_card.le.trans (kinds_card N hin f hf).ge)
  refine ⟨fun x => (j x).out, ?_⟩
  intro x y e
  apply j.injective
  exact (j x).out_eq.symm.trans ((Quotient.sound (s := same N) e).trans (j y).out_eq)

end Abstract

/-- A continuum-indexed family of pairwise nonisomorphic infinite
residually finite groups. All have the same radius and marking type. -/
theorem continuum {a b : ℕ} (hd : 2 ≤ a+2*b) {x : ℝ}
    (hl : Tree.edge (↑(a+2*b : ℕ)) < x) (hr : x ≤ 1) :
    ∃ (N : Stream → Subgroup (source (turn a b))) (_ : ∀ z, (N z).Normal),
      (∀ z, Infinite (source (turn a b) ⧸ N z) ∧
        Group.ResiduallyFinite (source (turn a b) ⧸ N z) ∧
        Proper (down (N z)) ∧ norm hd (down (N z)) = x) ∧
      ∀ u v, Nonempty ((source (turn a b) ⧸ N u) ≃* (source (turn a b) ⧸ N v)) → u = v := by
  have : Countable (source (turn a b)) := source_countable a b
  obtain ⟨N,hin,h⟩ := many hd hl hr
  choose hn hh using h
  obtain ⟨u,e⟩ := Abstract.select N hin (step (turn a b)) (generates _)
  exact ⟨N ∘ u,fun z => hn (u z),fun z => hh (u z),e⟩

end Cayley.Marking
