import Amenable

/-!
# Mixed inverse-pair and involution markings

The universal group sits inside the free product of one reflection group
per oriented label. A self-inverse label uses one reflection and an inverse
pair uses the corresponding two reflections in opposite orders.
-/

noncomputable section
open scoped Classical
open Monoid CoprodI
namespace Cayley.Marking

abbrev Two := Multiplicative (ZMod 2)
def bit : Two := Multiplicative.ofAdd 1
theorem bit_ne : bit ≠ 1 := by decide
theorem bit_inv : bit⁻¹ = bit := by decide

abbrev Universe (I : Type) := Routing.ProductGroup I Two
variable {I : Type}

def reflect (i : I) : Universe I := CoprodI.of (M := fun _ : I => Two) (i := i) bit
@[simp] lemma reflect_inv (i : I) : (reflect i)⁻¹ = reflect i := by
  unfold reflect
  rw [← map_inv,bit_inv]

def generator (rev : Equiv.Perm I) (i : I) : Universe I :=
  if rev i = i then reflect i else reflect i * reflect (rev i)

theorem generator_inv (rev : Equiv.Perm I) (hi : Function.Involutive rev) (i : I) :
    generator rev (rev i) = (generator rev i)⁻¹ := by
  by_cases h : rev i = i
  · simp [generator,h]
  simp [generator,h,hi i,Ne.symm h,mul_inv_rev]

abbrev Letters (I : Type) := Word (fun _ : I => Two)

/-- The first and last factors of an encoded letter are its own index
and its inverse's index. At a reduced cut these factors never coalesce. -/
theorem reduced (rev : Equiv.Perm I) (l : List I) (hl : Tree.Reduced rev l) :
    ∃ w : Letters I, w.prod = (l.map (generator rev)).prod ∧ w.fstIdx = l.head? := by
  induction l with
  | nil => exact ⟨Word.empty,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨w,hw,head⟩ := ih (List.IsChain.tail hl)
    have hn : w.fstIdx ≠ some (rev i) := by
      intro he
      have c := (List.isChain_cons.mp hl).1
      exact c (rev i) (head.symm.trans he) rfl
    by_cases e : rev i = i
    · rw [e] at hn
      refine ⟨Word.cons (i := i) bit w hn bit_ne,?_,rfl⟩
      simp [generator,e,hw,reflect]
    · let u := Word.cons (i := rev i) bit w hn bit_ne
      have h' : u.fstIdx ≠ some i := by simp [u,e]
      refine ⟨Word.cons (i := i) bit u h' bit_ne,?_,rfl⟩
      simp [u,generator,e,hw,reflect,mul_assoc]

theorem no_return (rev : Equiv.Perm I) (l : List I) (hl : Tree.Reduced rev l)
    (ne : l ≠ []) : (l.map (generator rev)).prod ≠ 1 := by
  obtain ⟨w,hw,hf⟩ := reduced rev l hl
  intro he
  have h : w = Word.empty := Word.equiv.symm.injective (hw.trans he)
  rw [h] at hf
  cases l with
  | nil => contradiction
  | cons i l => change none = some i at hf; contradiction

abbrev source (rev : Equiv.Perm I) := (FreeGroup.lift (generator rev)).range

def step (rev : Equiv.Perm I) (i : I) : source rev :=
  ⟨generator rev i, FreeGroup.of i, FreeGroup.lift_apply_of⟩

theorem step_inv (rev : Equiv.Perm I) (hi : Function.Involutive rev) (i : I) :
    step rev (rev i) = (step rev i)⁻¹ := Subtype.ext (generator_inv rev hi i)

theorem generates (rev : Equiv.Perm I) :
    Subgroup.closure (Set.range (step rev)) = ⊤ := by
  rw [← FreeGroup.range_lift_eq_closure]
  have eq : FreeGroup.lift (step rev) = (FreeGroup.lift (generator rev)).rangeRestrict := by
    ext i
    simp [step]
  rw [eq, MonoidHom.range_eq_top]
  exact MonoidHom.rangeRestrict_surjective _

theorem tree (rev : Equiv.Perm I) (l : List I) (hl : Tree.Reduced rev l) (ne : l ≠ []) :
    Tree.point (step rev) l ≠ 1 := by
  intro h
  have he := congrArg (source rev).subtype (inv_eq_one.mp h)
  rw [map_list_prod,List.map_map,map_one] at he
  exact no_return rev l hl ne he

variable [Fintype I]

theorem source_V (rev : Equiv.Perm I) : V (⊥ : Subgroup (source rev)) := by
  obtain ⟨_,φ,hφ⟩ := FactorLabels.product_embedding (fun _ : I => Two)
  have v := V.of_wreath (φ.comp (source rev).subtype)
  have hf : Function.Injective (φ.comp (source rev).subtype) :=
    fun _ _ h => Subtype.ext (hφ h)
  rwa [MonoidHom.ker_eq_bot _ hf] at v

theorem tree_radius (rev : Equiv.Perm I) (hi : Function.Involutive rev)
    (d : 2 ≤ Fintype.card I) :
    (Tree.walk (step rev) d).radius ⊥ = Tree.edge (Fintype.card I) := by
  have e := le_antisymm (Tree.upper _ _ hi (step_inv rev hi) d (tree rev))
    (Tree.lower _ _ hi (step_inv rev hi) d)
  simpa using e

section Reflection

open Multiplicative Upper

/-- All marked degree types use one dihedral upper group. Reflections
swap coordinates and translations preserve both coordinates. -/
def motion (z : ℤ) (swap : Bool) : Ambient where
  perm := if swap then ⟨not,not,Bool.not_not,Bool.not_not⟩ else Equiv.refl _
  label i := ofAdd (if i then z else -z)

theorem motion_eq {z w : ℤ} {a b : Bool} (e : motion z a = motion w b) :
    z = w ∧ a = b := by
  have h : z = w := congrArg (fun u => (u.label true).toAdd) e
  have hp := congrArg (fun u => u.perm false) e
  have pa (v : Bool) (x : ℤ) : (motion x v).perm false = v := by cases v <;> rfl
  rw [pa,pa] at hp
  exact ⟨h,hp⟩

theorem motion_zero : motion 0 false = 1 := by
  apply Wreath.ext
  · intro x; rfl
  · intro x
    cases x <;> simp [motion]

theorem motion_pair (z w : ℤ) : motion z true * motion w true = motion (z-w) false := by
  apply Wreath.ext
  · intro x; cases x <;> rfl
  · intro x
    apply toAdd.injective
    cases x <;> simp [motion] <;> omega

theorem motion_add (z w : ℤ) : motion z false * motion w false = motion (z+w) false := by
  apply Wreath.ext
  · intro x; rfl
  · intro x
    apply toAdd.injective
    cases x <;> simp [motion]; omega

theorem motion_pow (z : ℤ) (n : ℕ) : motion z false ^ n = motion (n*z) false := by
  induction n with
  | zero => simp [motion_zero]
  | succ n ih => rw [pow_succ,ih,motion_add,Nat.cast_succ,add_mul,one_mul]

theorem two_cases : ∀ u : Two, u = 1 ∨ u = bit := by decide

def reflectionHom (z : ℤ) : Two →* Ambient where
  toFun u := if u = 1 then 1 else motion z true
  map_one' := by simp
  map_mul' u v := by
    have sq : bit * bit = 1 := by decide
    rcases two_cases u with rfl|rfl <;> rcases two_cases v with rfl|rfl <;>
      simp [sq,bit_ne,motion_pair,motion_zero]

abbrev Label (a b : ℕ) := Fin a ⊕ (Fin b × Bool)

variable {a b : ℕ}

def turn (a b : ℕ) : Equiv.Perm (Label a b) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (⟨not,not,Bool.not_not,Bool.not_not⟩ : Equiv.Perm Bool))

theorem turn_twice (a b : ℕ) : Function.Involutive (turn a b) := by
  rintro (i|⟨i,s⟩)
  · rfl
  · cases s <;> rfl

theorem turn_fixed (i : Label a b) : turn a b i = i ↔ ∃ j, i = .inl j := by
  rcases i with i|⟨i,s⟩
  · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  · cases s <;> simp [turn]

theorem cardinal (a b : ℕ) : Fintype.card (Label a b) = a + 2*b := by
  simp [Label,mul_comm]

def offset : Label a b → ℤ
  | .inl i => i.val
  | .inr (i,true) => i.val+1
  | .inr (_,false) => 0

def image (a b : ℕ) : source (turn a b) →* Ambient :=
  (CoprodI.lift (M := fun _ : Label a b => Two)
    (fun i => reflectionHom (offset i))).comp (source (turn a b)).subtype

def direction : Label a b → ℤ × Bool
  | .inl i => (i.val,true)
  | .inr (i,true) => (i.val+1,false)
  | .inr (i,false) => (-(i.val+1),false)

lemma image_step (i : Label a b) :
    image a b (step (turn a b) i) = motion (direction i).1 (direction i).2 := by
  change CoprodI.lift (M := fun _ : Label a b => Two) (fun i => reflectionHom (offset i))
    (generator (turn a b) i) = _
  rcases i with i|⟨i,s⟩
  · simp [CoprodI.lift_of,generator,turn,reflect,reflectionHom,bit_ne,direction,offset]
  · cases s <;> simp [CoprodI.lift_of,generator,turn,reflect,reflectionHom,
      bit_ne,direction,offset,motion_pair]

lemma direction_injective : Function.Injective (direction (a := a) (b := b)) := by
  rintro (i|⟨i,_|_⟩) (j|⟨j,_|_⟩) h <;> simp [direction] at h ⊢ <;> omega

theorem image_injective : Function.Injective (fun i => image a b (step (turn a b) i)) := by
  intro i j h
  dsimp only at h
  rw [image_step,image_step] at h
  exact direction_injective (Prod.ext (motion_eq h).1 (motion_eq h).2)

theorem image_nontrivial (i : Label a b) : image a b (step (turn a b) i) ≠ 1 := by
  rw [image_step,← motion_zero]
  intro he
  have h := motion_eq he
  rcases i with i|⟨i,_|_⟩ <;> simp [direction] at h <;> omega

theorem shift (hd : 2 ≤ a + 2*b) : ∃ g, image a b g = motion 1 false := by
  by_cases h : 0 < b
  · exact ⟨step (turn a b) (.inr (⟨0,h⟩,true)), by simp [image_step,direction]⟩
  refine ⟨step (turn a b) (.inl ⟨1,by omega⟩) * step (turn a b) (.inl ⟨0,by omega⟩),?_⟩
  simp [map_mul,image_step,direction,motion_pair]

theorem source_countable (a b : ℕ) : Countable (source (turn a b)) := by
  have hi : Function.Injective (FreeGroup.toWord (α := Label a b)) := by
    intro x y h
    simpa only [FreeGroup.mk_toWord] using congrArg FreeGroup.mk h
  have : Countable (FreeGroup (Label a b)) := hi.countable
  exact (FreeGroup.lift (generator (turn a b))).rangeRestrict_surjective.countable

theorem infinite (hd : 2 ≤ a + 2*b) {N : Subgroup (source (turn a b))}
    [N.Normal] (hle : N ≤ (image a b).ker) : Infinite (source (turn a b) ⧸ N) := by
  obtain ⟨g,hg⟩ := shift hd
  apply Infinite.of_injective (fun n : ℕ => (QuotientGroup.mk' N) (g^n))
  intro i j he
  have h : image a b (g^i) = image a b (g^j) := congrArg (QuotientGroup.lift N (image a b) hle) he
  rw [map_pow,map_pow,hg,motion_pow,motion_pow] at h
  simpa using (motion_eq h).1

/-- A marking is indexed by the requested number of single labels and pairs,
with no repeated vertices, trivial steps, or additional self-inverse steps. -/
structure Proper {H : Type} [Group H] (f : Label a b → H) : Prop where
  distinct : Function.Injective f
  nontrivial : ∀ i, f i ≠ 1
  inverse : ∀ i, f (turn a b i) = (f i)⁻¹
  generate : Subgroup.closure (Set.range f) = ⊤

theorem Proper.fixed {H : Type} [Group H] {f : Label a b → H} (h : Proper f)
    (i : Label a b) : (f i)⁻¹ = f i ↔ ∃ j, i = .inl j := by
  rw [← h.inverse,h.distinct.eq_iff,turn_fixed]

def down (N : Subgroup (source (turn a b))) [N.Normal] :
    Label a b → source (turn a b) ⧸ N :=
  (QuotientGroup.mk' N) ∘ step (turn a b)

theorem proper {N : Subgroup (source (turn a b))} [N.Normal] (hle : N ≤ (image a b).ker) :
    Proper (down N) := by
  constructor
  · intro i j e
    exact image_injective (a := a) (b := b) (congrArg (QuotientGroup.lift N (image a b) hle) e)
  · intro i e
    exact image_nontrivial i ((congrArg (QuotientGroup.lift N (image a b) hle) e).trans
      (map_one _))
  · intro i
    simp only [down,Function.comp_apply,step_inv _ (turn_twice _ _),map_inv]
  · rw [down,Set.range_comp,← MonoidHom.map_closure,generates]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)

theorem extent (hd : 2 ≤ a + 2*b) :
    2 ≤ Fintype.card (Label a b) := by rwa [cardinal]

abbrev law (a b : ℕ) (hd : 2 ≤ a + 2*b) := Tree.walk (step (turn a b)) (extent hd)

theorem symmetric (hd : 2 ≤ a + 2*b) : (law a b hd).Symmetric :=
  Tree.symm _ _ (step_inv _ (turn_twice a b))

theorem endpoints (a b : ℕ) (hd : 2 ≤ a + 2*b) :
    V (⊥ : Subgroup (source (turn a b))) ∧ V (image a b).ker ∧
    (law a b hd).radius ⊥ = Tree.edge (↑(a+2*b : ℕ)) ∧
    (law a b hd).radius (image a b).ker = 1 :=
  ⟨source_V _,structural _,(tree_radius _ (turn_twice a b) (extent hd)).trans
    (by rw [cardinal]), Upper.radius _ _ (symmetric hd)⟩

def norm {H : Type} [Group H] (hd : 2 ≤ a+2*b) (f : Label a b → H) :=
  ‖(Tree.walk f (extent hd)).op (MonoidHom.id H)‖

theorem radius_down (hd : 2 ≤ a+2*b) (N : Subgroup (source (turn a b))) [N.Normal] :
    norm hd (down N) = (law a b hd).radius N := by
  rw [Walk.radius_quotient _ (symmetric hd)]
  rfl

theorem universal {H : Type} [Group H] {f : Label a b → H} (hd : 2 ≤ a+2*b)
    (h : Proper f) : norm hd f ∈ Set.Icc (Tree.edge (↑(a+2*b : ℕ))) 1 := by
  unfold norm
  rw [← Walk.radius_eq_norm _ _ (Tree.symm _ _ h.inverse)]
  exact ⟨by simpa only [cardinal] using Tree.lower f _ (turn_twice a b) h.inverse (extent hd),
    Walk.radius_le_one _ _⟩

end Reflection
end Cayley.Marking
