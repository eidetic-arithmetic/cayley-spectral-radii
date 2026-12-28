import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.CoprodI
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Right permutation wreath products for the Cayley construction

The permutation is applied to the starting vertex first. Its vertex label is
attached to the directed edge leaving that vertex. The finite-state arguments
work for arbitrary vertex types, except where a finite index is used explicitly.
-/

namespace Cayley

namespace Completion

variable {X : Type*} {f b : X → Option X}

/-- First copy uses the existing forward arrows, second copy the backward
arrows. Missing arrows go to the twin. -/
def step (f b : X → Option X) : X ⊕ X → X ⊕ X
  | .inl x => (f x).elim (.inr x) Sum.inl
  | .inr x => (b x).elim (.inl x) Sum.inr

theorem step_inverse (h : ∀ x y, f x = some y ↔ b y = some x) :
    Function.LeftInverse (step b f) (step f b) := by
  rintro (x|x)
  · cases hx : f x with
    | none => simp [step, hx]
    | some y => simp [step, hx, (h x y).mp hx]
  · cases hx : b x with
    | none => simp [step, hx]
    | some y => simp [step, hx, (h y x).mpr hx]

def double (h : ∀ x y, f x = some y ↔ b y = some x) : Equiv.Perm (X ⊕ X) where
  toFun := step f b
  invFun := step b f
  left_inv := step_inverse h
  right_inv := step_inverse fun x y => (h y x).symm

theorem extend (E : X → X → Prop)
    (hout : ∀ x y z, E x y → E x z → y = z)
    (hin : ∀ x y z, E x z → E y z → x = y) :
    ∃ p : Equiv.Perm (X ⊕ X),
      (∀ x y, E x y → p (.inl x) = .inl y ∧ p (.inr y) = .inr x) ∧
      (∀ x, (¬∃ y, E x y) → p (.inl x) = .inr x) ∧
      (∀ y, (¬∃ x, E x y) → p (.inr y) = .inl y) := by
  classical
  let f (x : X) := if hx : ∃ y, E x y then some hx.choose else none
  let b (y : X) := if hy : ∃ x, E x y then some hy.choose else none
  have hf (x y : X) : f x = some y ↔ E x y := by
    dsimp [f]
    split
    · rename_i hx
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ hx.choose_spec, hout x _ _ hx.choose_spec⟩
    · rename_i hx
      simp [show ¬E x y from fun h => hx ⟨y,h⟩]
  have hb (x y : X) : b y = some x ↔ E x y := by
    dsimp [b]
    split
    · rename_i hy
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ hy.choose_spec, hin _ _ y hy.choose_spec⟩
    · rename_i hy
      simp [show ¬E x y from fun h => hy ⟨x,h⟩]
  refine ⟨double (f := f) (b := b) (fun x y => (hf x y).trans (hb x y).symm), ?_, ?_, ?_⟩
  · intro x y h
    change step f b (.inl x) = _ ∧ step f b (.inr y) = _
    simp [step, (hf x y).mpr h, (hb x y).mpr h]
  · intro x h
    change step f b (.inl x) = _
    simp [step, f, h]
  · intro y h
    change step f b (.inr y) = _
    simp [step, b, h]

end Completion

/-- An endpoint permutation and an output at each starting vertex. -/
structure Wreath (X J : Type*) where
  perm : Equiv.Perm X
  label : X → J

namespace Wreath

variable {X J : Type*} [Group J]

omit [Group J] in
@[ext] theorem ext {g h : Wreath X J} (p : ∀ x, g.perm x = h.perm x)
    (l : ∀ x, g.label x = h.label x) : g = h := by
  have e := Equiv.ext p
  have f := funext l
  cases g
  cases h
  cases e
  cases f
  rfl

instance : One (Wreath X J) := ⟨⟨Equiv.refl _, fun _ => 1⟩⟩
instance : Mul (Wreath X J) := ⟨fun g h =>
  ⟨g.perm.trans h.perm, fun x => g.label x * h.label (g.perm x)⟩⟩
instance : Inv (Wreath X J) := ⟨fun g =>
  ⟨g.perm.symm, fun x => (g.label (g.perm.symm x))⁻¹⟩⟩

@[simp] theorem perm_one (x : X) : (1 : Wreath X J).perm x = x := rfl
@[simp] theorem label_one (x : X) : (1 : Wreath X J).label x = 1 := rfl
@[simp] theorem perm_mul (g h : Wreath X J) (x : X) :
    (g * h).perm x = h.perm (g.perm x) := rfl
@[simp] theorem cocycle (g h : Wreath X J) (x : X) :
    (g * h).label x = g.label x * h.label (g.perm x) := rfl
@[simp] theorem perm_inv (g : Wreath X J) : (g⁻¹).perm = g.perm.symm := rfl
@[simp] theorem label_inv (g : Wreath X J) (x : X) :
    (g⁻¹).label x = (g.label (g.perm.symm x))⁻¹ := rfl

instance : Group (Wreath X J) where
  mul_assoc g h k := by ext x <;> simp [mul_assoc]
  one_mul g := by ext x <;> simp
  mul_one g := by ext x <;> simp
  inv_mul_cancel g := by ext x <;> simp

def stabilizer (x : X) : Subgroup (Wreath X J) where
  carrier := {g | g.perm x = x}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change g.perm x = x at hg
    change h.perm (g.perm x) = x
    rw [hg]
    exact hh
  inv_mem' {g} hg := by
    change g.perm.symm x = x
    exact g.perm.symm_apply_eq.mpr (Eq.symm hg)

def evaluate (x : X) : stabilizer (J := J) x →* J where
  toFun g := g.val.label x
  map_one' := rfl
  map_mul' g h := by
    change g.val.label x * h.val.label (g.val.perm x) = g.val.label x * h.val.label x
    rw [show g.val.perm x = x from g.property]

def translate {g h : Wreath X J} {x : X} (e : g.perm x = h.perm x) :
    stabilizer (J := J) x :=
  ⟨g * h⁻¹, by change (g * h⁻¹).perm x = x; simp [e]⟩

theorem evaluate_translate {g h : Wreath X J} {x : X} (e : g.perm x = h.perm x) :
    evaluate x (translate e) = g.label x * (h.label x)⁻¹ := by
  change (g * h⁻¹).label x = _
  simp [e]

section Induced

variable {G : Type*} [Group G] (H : Subgroup G)

/-- Identify a right coset with its inverse left coset in Mathlib. -/
noncomputable def schreier (g : G) (x : G ⧸ H) : H :=
  ⟨x.out⁻¹ * g * (g⁻¹ • x).out, by
    have heq : (QuotientGroup.mk (g⁻¹ * x.out) : G ⧸ H) =
        QuotientGroup.mk (g⁻¹ • x).out := by
      rw [QuotientGroup.out_eq']
      exact MulAction.Quotient.mk_smul_out H g⁻¹ x
    simpa only [mul_inv_rev, inv_inv] using QuotientGroup.eq.mp heq⟩

@[simp] theorem schreier_one (x : G ⧸ H) : schreier H 1 x = 1 := by
  apply Subtype.ext
  simp [schreier]

theorem schreier_mul (g h : G) (x : G ⧸ H) :
    schreier H (g * h) x = schreier H g x * schreier H h (g⁻¹ • x) := by
  apply Subtype.ext
  simp [schreier, mul_inv_rev, mul_smul, mul_assoc]

noncomputable def induce (π : H →* J) : G →* Wreath (G ⧸ H) J where
  toFun g := ⟨⟨fun x => g⁻¹ • x, fun x => g • x,
    fun x => smul_inv_smul g x, fun x => inv_smul_smul g x⟩,
    fun x => π (schreier H g x)⟩
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [mul_inv_rev, mul_smul, schreier_mul]

theorem induce_injective {π : H →* J} (hπ : Function.Injective π) :
    Function.Injective (induce H π) := by
  intro g h e
  let x : G ⧸ H := QuotientGroup.mk 1
  have hp : g⁻¹ • x = h⁻¹ • x := congrArg (fun w => w.perm x) e
  have hl : π (schreier H g x) = π (schreier H h x) :=
    congrArg (fun w => w.label x) e
  have ec := congrArg (fun a : H => a.val) (hπ hl)
  change x.out⁻¹ * g * (g⁻¹ • x).out = x.out⁻¹ * h * (h⁻¹ • x).out at ec
  rw [hp] at ec
  exact mul_left_cancel (mul_right_cancel ec)

end Induced

section Flatten

variable {Y L : Type*} [Group L]

def map (φ : J →* L) : Wreath X J →* Wreath X L where
  toFun g := ⟨g.perm, φ ∘ g.label⟩
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp

theorem map_injective {φ : J →* L} (hφ : Function.Injective φ) :
    Function.Injective (map (X := X) φ) := by
  intro g h e
  apply ext
  · intro x
    exact congrArg (fun z => z.perm x) e
  · intro x
    exact hφ (congrArg (fun z => z.label x) e)

/-- A tuple of labels is a wreath element with trivial permutation. -/
def base : (Y → J) →* Wreath Y J where
  toFun f := ⟨Equiv.refl _, f⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem base_injective : Function.Injective (base (Y := Y) (J := J)) :=
  fun _ _ h => congrArg label h

/-- Flatten the outer and inner permutations by permuting blocks. -/
def flatten : Wreath X (Wreath Y J) →* Wreath (X × Y) J where
  toFun g := ⟨⟨fun z => (g.perm z.1, (g.label z.1).perm z.2),
    fun z => (g.perm.symm z.1, (g.label (g.perm.symm z.1)).perm.symm z.2),
    fun z => by simp, fun z => by simp⟩, fun z => (g.label z.1).label z.2⟩
  map_one' := by apply ext <;> intro z <;> simp
  map_mul' g h := by apply ext <;> intro z <;> simp

theorem flatten_injective [Nonempty Y] :
    Function.Injective (flatten (X := X) (Y := Y) (J := J)) := by
  intro g h e
  apply ext
  · intro x
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact congrArg (fun z => (z.perm (x,y)).1) e
  · intro x
    apply ext
    · intro y
      exact congrArg (fun z => (z.perm (x,y)).2) e
    · intro y
      exact congrArg (fun z => z.label (x,y)) e

/-- Finite-index version of the ambient embedding, including flattening.
The index type can be padded with a dummy coordinate to make it nonempty. -/
theorem finite_extension {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    [Finite Y] [Nonempty Y] {π : H →* (Y → J)} (hπ : Function.Injective π) :
    Finite ((G ⧸ H) × Y) ∧
      ∃ φ : G →* Wreath ((G ⧸ H) × Y) J, Function.Injective φ :=
  ⟨inferInstance, flatten.comp (induce H (base.comp π)),
    flatten_injective.comp (induce_injective H (base_injective.comp hπ))⟩

end Flatten

end Wreath

namespace FactorLabels

open Monoid CoprodI

variable {ι Y : Type*} {L : ι → Type*} [∀ i, Group (L i)] [Group Y]
    (b : ∀ i, L i →* Y)

/-- Each factor acts on a common group by right multiplication.
The two free generators at the boundary of a product in that factor cancel. -/
def factor (i : ι) : L i →* Wreath Y (FreeGroup (ι × Y)) where
  toFun a := ⟨⟨fun y => y * b i a, fun y => y * (b i a)⁻¹,
    fun y => mul_inv_cancel_right y _, fun y => inv_mul_cancel_right y _⟩,
    fun y => FreeGroup.of (i,y) * (FreeGroup.of (i,y * b i a))⁻¹⟩
  map_one' := by apply Wreath.ext <;> intro y <;> simp
  map_mul' a c := by apply Wreath.ext <;> intro y <;> simp [mul_assoc]

def lift : CoprodI L →* Wreath Y (FreeGroup (ι × Y)) :=
  CoprodI.lift (factor b)

theorem labelled_cons (i : ι) (a : L i) (w : Word L)
    (hs : w.fstIdx ≠ some i) (ha : a ≠ 1) (y : Y) :
    (lift b (w.cons a hs ha).prod).label y =
      FreeGroup.of (i,y) * (FreeGroup.of (i,y * b i a))⁻¹ *
        (lift b w.prod).label (y * b i a) := by
  rw [Word.prod_cons, map_mul, Wreath.cocycle, lift, CoprodI.lift_of]
  rfl

/-- At every state a nonempty reduced syllable word has a nonempty reduced
free label, whose first generator records the first factor and state. -/
theorem reduced_label (hb : ∀ i, Function.Injective (b i)) (w : Word L) (y : Y) :
    w = Word.empty ∨ ∃ (i : ι) (t : List ((ι × Y) × Bool)), w.fstIdx = some i ∧
      (lift b w.prod).label y = FreeGroup.mk (((i,y),true) :: t) ∧
      FreeGroup.IsReduced (((i,y),true) :: t) := by
  induction w using Word.consRecOn generalizing y with
  | empty => exact .inl rfl
  | cons i a w hs ha ih =>
    have ne : (i,y) ≠ (i,y * b i a) := by
      intro e
      have h : y = y * b i a := congrArg Prod.snd e
      apply ha
      apply hb i
      rw [map_one]
      exact mul_left_cancel (show y * b i a = y * 1 by rw [mul_one, ← h])
    right
    rcases ih (y * b i a) with rfl | ⟨j,t,hj,heq,hr⟩
    · refine ⟨i, [((i,y * b i a),false)], rfl, ?_, ?_⟩
      · rw [labelled_cons, Word.prod_empty, map_one, Wreath.label_one, mul_one]
        rfl
      · exact FreeGroup.isReduced_cons_cons.mpr ⟨fun e => (ne e).elim, .singleton⟩
    · refine ⟨i, ((i,y * b i a),false) :: ((j,y * b i a),true) :: t, rfl, ?_, ?_⟩
      · rw [labelled_cons, heq]
        rfl
      · refine FreeGroup.isReduced_cons_cons.mpr ⟨fun e => (ne e).elim,
          FreeGroup.isReduced_cons_cons.mpr ⟨?_, hr⟩⟩
        intro e
        have hij : i = j := congrArg Prod.fst e
        exact (hs (hj.trans (congrArg some hij.symm))).elim

theorem label_detects (hb : ∀ i, Function.Injective (b i)) (g : CoprodI L)
    (y : Y) (e : (lift b g).label y = 1) : g = 1 := by
  classical
  let w := Word.equiv (M := L) g
  have hw : w.prod = g := Word.equiv.symm_apply_apply g
  rw [← hw] at e ⊢
  rcases reduced_label b hb w y with he | ⟨i,t,_,ht,hr⟩
  · rw [he, Word.prod_empty]
  rw [ht] at e
  change FreeGroup.mk _ = FreeGroup.mk [] at e
  obtain ⟨l,hl,h0⟩ := FreeGroup.Red.exact.mp e
  have h := (hr.red_iff_eq.mp hl).symm.trans (FreeGroup.IsReduced.nil.red_iff_eq.mp h0)
  contradiction

theorem lift_injective (hb : ∀ i, Function.Injective (b i)) :
    Function.Injective (lift b) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g e
  exact label_detects b hb g 1 (by rw [e]; rfl)

/-- The product of the groups themselves supplies a common finite action
when there are finitely many finite factors. -/
theorem product_embedding (L : ι → Type*) [∀ i, Group (L i)] [Finite ι] [∀ i, Finite (L i)] :
    Finite (ι × (∀ i, L i)) ∧
      ∃ φ : CoprodI L →* Wreath (∀ i, L i) (FreeGroup (ι × (∀ i, L i))),
        Function.Injective φ := by
  classical
  refine ⟨inferInstance, lift (MonoidHom.mulSingle L), lift_injective _ ?_⟩
  intro i a c e
  have h := congrArg (fun z : ∀ i, L i => z i) e
  simpa using h

end FactorLabels

namespace Wreath
variable {X J : Type*} [Group J]

/-- Mathlib composes permutations from right to left. -/
def action : Wreath X J →* Equiv.Perm X where
  toFun w := w.perm.symm
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fixed {g : Wreath X J} (e : action g = 1) (x : X) : g.perm x = x := by
  have ex : g.perm.symm x = x := congrArg (fun z => z x) e
  exact (g.perm.symm_apply_eq.mp ex).symm

variable {G : Type*} [Group G] (φ : G →* Wreath X J)

def coordinate (x : X) : (action.comp φ).ker →* J where
  toFun g := (φ g.val).label x
  map_one' := by change (φ 1).label _ = _; rw [map_one]; rfl
  map_mul' g h := by
    change (φ (g.val * h.val)).label x = (φ g.val).label x * (φ h.val).label x
    rw [map_mul, cocycle, fixed (show action (φ g.val) = 1 from g.property)]

def coordinates : (action.comp φ).ker →* (X → J) where
  toFun g x := coordinate φ x g
  map_one' := funext fun x => (coordinate φ x).map_one
  map_mul' g h := funext fun x => (coordinate φ x).map_mul g h

theorem virtual_embedding [Finite X] (hφ : Function.Injective φ) :
    (action.comp φ).ker.FiniteIndex ∧ Function.Injective (coordinates φ) := by
  refine ⟨inferInstance, ?_⟩
  intro g h he
  apply Subtype.ext
  apply hφ
  apply ext
  · intro x
    exact (fixed (show action (φ g.val) = 1 from g.property) x).trans
      (fixed (show action (φ h.val) = 1 from h.property) x).symm
  · intro x
    exact congrFun he x

end Wreath

end Cayley
