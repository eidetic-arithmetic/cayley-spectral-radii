import Routing

/-!
# Structural closure and finite detection for the quotient construction

A kernel in V has explicit finite permutation and finite-rank free-group
coordinates. Intersections are realized by disjoint blocks of coordinates.
Finite images separate an entire finite set by reducing *one* common free
ball. No multiplication of unrelated moduli is needed.
-/

namespace Cayley
namespace Wreath

variable {X Y J I K : Type*} [Group J]

instance [Finite X] [Finite J] : Finite (Wreath X J) :=
  Finite.of_injective (fun g => (g.perm, g.label)) (by
    intro g h e
    obtain ⟨p,l⟩ := Prod.mk.inj e
    exact ext (fun x => congrArg (fun u => u x) p) (congrFun l))

/-- Rename vertices and transport the output table along the same bijection. -/
def reindex (e : X ≃ Y) : Wreath X J →* Wreath Y J where
  toFun g := ⟨e.symm.trans (g.perm.trans e),fun y => g.label (e.symm y)⟩
  map_one' := by apply ext <;> intro y <;> simp
  map_mul' g h := by apply ext <;> intro y <;> simp

theorem reindex_injective (e : X ≃ Y) : Function.Injective (reindex (J := J) e) := by
  intro g h z
  apply ext
  · intro x
    have hp := congrArg (fun w => w.perm (e x)) z
    simpa [reindex] using hp
  · intro x
    have hl := congrArg (fun w => w.label (e x)) z
    simpa [reindex] using hl

/-- Combine unrelated permutations by acting independently on the summands. -/
def blocks : Wreath X J × Wreath Y J →* Wreath (X ⊕ Y) J where
  toFun g := ⟨Equiv.sumCongr g.1.perm g.2.perm, Sum.elim g.1.label g.2.label⟩
  map_one' := by apply ext <;> rintro (x|y) <;> rfl
  map_mul' g h := by apply ext <;> rintro (x|y) <;> rfl

theorem blocks_injective :
    Function.Injective (blocks (X := X) (Y := Y) (J := J)) := by
  intro g h z
  apply Prod.ext
  · apply ext
    · intro x
      exact Sum.inl.inj (congrArg (fun w => w.perm (.inl x)) z)
    · intro x
      exact congrArg (fun w => w.label (.inl x)) z
  · apply ext
    · intro y
      exact Sum.inr.inj (congrArg (fun w => w.perm (.inr y)) z)
    · intro y
      exact congrArg (fun w => w.label (.inr y)) z

def join : Wreath X (FreeGroup I) × Wreath Y (FreeGroup K) →*
    Wreath (X ⊕ Y) (FreeGroup (I ⊕ K)) :=
  blocks.comp ((map (FreeGroup.map Sum.inl)).prodMap (map (FreeGroup.map Sum.inr)))

theorem join_injective :
    Function.Injective (join (X := X) (Y := Y) (I := I) (K := K)) := by
  intro g h z
  apply Prod.ext
  · apply map_injective (X := X) (FreeGroup.map_injective
      (f := (Sum.inl : I → I ⊕ K)) Sum.inl_injective)
    exact congrArg Prod.fst (blocks_injective z)
  · apply map_injective (X := Y) (FreeGroup.map_injective
      (f := (Sum.inr : K → I ⊕ K)) Sum.inr_injective)
    exact congrArg Prod.snd (blocks_injective z)

/-- Right regular action with trivial labels. -/
def regular (K : Type*) [Group K] : K →* Wreath K (FreeGroup Bool) where
  toFun g := ⟨⟨fun x => x * g, fun x => x * g⁻¹,
    fun x => mul_inv_cancel_right _ _, fun x => inv_mul_cancel_right _ _⟩,fun _ => 1⟩
  map_one' := by apply ext <;> intro x <;> simp
  map_mul' g h := by apply ext <;> intro x <;> simp [mul_assoc]

theorem regular_injective (K : Type*) [Group K] : Function.Injective (regular K) := by
  intro g h e
  have h' : 1 * g = 1 * h := congrArg (fun w => w.perm 1) e
  exact mul_left_cancel h'

end Wreath

variable {G : Type*} [Group G]

/-- The class of quotient kernels with a finite ambient wreath embedding.
The padding makes the base rank and the number of coordinates nondegenerate. -/
def V (N : Subgroup G) : Prop :=
  ∃ q r : ℕ, 0 < q ∧ 2 ≤ r ∧
    ∃ φ : G →* Wreath (Fin q) (FreeGroup (Fin r)), φ.ker = N

namespace V
open Wreath

variable {N M : Subgroup G}

theorem normal (h : V N) : N.Normal := by
  obtain ⟨_,_,_,_,φ,rfl⟩ := h
  infer_instance

theorem of_wreath {X I : Type*} [Finite X] [Finite I]
    (φ : G →* Wreath X (FreeGroup I)) : V φ.ker := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let f := φ.prod (1 : G →* Wreath Unit (FreeGroup Bool))
  let e := Fintype.equivFin (X ⊕ Unit)
  let i := Fintype.equivFin (I ⊕ Bool)
  let g := (reindex e).comp (join.comp f)
  refine ⟨Fintype.card (X ⊕ Unit),Fintype.card (I ⊕ Bool),Fintype.card_pos,by simp,
    (map (FreeGroup.map i)).comp g,?_⟩
  rw [MonoidHom.ker_comp_of_injective _ _ (map_injective (FreeGroup.map_injective i.injective))]
  unfold g
  rw [MonoidHom.ker_comp_of_injective _ _ (reindex_injective e),
    MonoidHom.ker_comp_of_injective _ _ join_injective]
  simp [f,MonoidHom.ker_prod]

theorem meet (h : V N) (h' : V M) : V (N ⊓ M) := by
  obtain ⟨_,_,_,_,φ,rfl⟩ := h
  obtain ⟨_,_,_,_,ψ,rfl⟩ := h'
  have hz := of_wreath (join.comp (φ.prod ψ))
  rwa [MonoidHom.ker_comp_of_injective _ _ join_injective, MonoidHom.ker_prod] at hz

theorem of_finite {F : Type*} [Group F] [Finite F] (φ : G →* F) : V φ.ker := by
  have h := of_wreath ((regular F).comp φ)
  rwa [MonoidHom.ker_comp_of_injective _ _ (regular_injective F)] at h

theorem of_virtually {X I : Type*} [Finite X] [Nonempty X] [Finite I]
    (N : Subgroup G) [N.FiniteIndex] (π : N →* (X → FreeGroup I))
    (hπ : Function.Injective π) : V (⊥ : Subgroup G) := by
  obtain ⟨_,φ,hφ⟩ := finite_extension N hπ
  simpa only [MonoidHom.ker_eq_bot φ hφ] using of_wreath φ

theorem pullback {H : Type*} [Group H] {A : Subgroup H} (h : V A) (f : G →* H) :
    V (A.comap f) := by
  obtain ⟨_,_,_,_,φ,rfl⟩ := h
  exact ⟨_,_,by assumption,by assumption,φ.comp f,rfl⟩

/-- Coordinates of the ambient representation on a quotient have no
additional identifications. -/
theorem quotient (h : V N) [N.Normal] : V (⊥ : Subgroup (G ⧸ N)) := by
  obtain ⟨q,r,hq,hr,φ,e⟩ := h
  let ψ := QuotientGroup.lift N φ (le_of_eq e.symm)
  refine ⟨q,r,hq,hr,ψ, MonoidHom.ker_eq_bot ψ ?_⟩
  apply (injective_iff_map_eq_one ψ).mpr
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  intro hg
  exact (QuotientGroup.eq_one_iff g).mpr (e ▸ (show g ∈ φ.ker from hg))

theorem virtual_subgroup (h : V (⊥ : Subgroup G)) :
    ∃ (N : Subgroup G) (_ : N.FiniteIndex) (q r : ℕ)
      (π : N →* (Fin q → FreeGroup (Fin r))), Function.Injective π := by
  obtain ⟨q,r,_,_,φ,hφ⟩ := h
  obtain ⟨fi,hi⟩ := virtual_embedding φ (φ.ker_eq_bot_iff.mp hφ)
  exact ⟨_,fi,q,r,coordinates φ,hi⟩

theorem of_nested {X Y J : Type*} [Group J] [Finite X] [Finite Y] [Nonempty Y]
    (φ : G →* Wreath X (Wreath Y J))
    (h : ∀ ψ : G →* Wreath (X × Y) J, V ψ.ker) : V φ.ker := by
  have hv := h (flatten.comp φ)
  rwa [MonoidHom.ker_comp_of_injective _ _ flatten_injective] at hv

/-- For each free product of finite factors use the explicit telescoping
label embedding. Flatten it with the routing permutation. -/
theorem of_probe {X T A : Type*} [Finite X] [Finite T] [Group A] [Finite A]
    (φ : G →* Wreath X (Routing.ProductGroup T A)) : V φ.ker := by
  obtain ⟨_,π,hπ⟩ := FactorLabels.product_embedding (fun _ : T => A)
  have hv : V ((map π).comp φ).ker := of_nested _ of_wreath
  rwa [MonoidHom.ker_comp_of_injective _ _ (map_injective hπ)] at hv

theorem of_outer_probe {Y X T A : Type*} [Finite Y] [Finite X] [Nonempty X]
    [Finite T] [Group A] [Finite A]
    (φ : G →* Wreath Y (Wreath X (Routing.ProductGroup T A))) : V φ.ker :=
  of_nested φ of_probe

/-- Wreath maps preserve kernel containment without requiring the map on
labels to be injective. -/
theorem project_le {Y J H : Type*} [Group J] [Group H]
    (φ : G →* Wreath Y J) (π : J →* H) : φ.ker ≤ ((map π).comp φ).ker := by
  intro g hg
  change φ g = 1 at hg
  change map π (φ g) = 1
  rw [hg,map_one]

/-- One modulus separates the prescribed points simultaneously, up to
exactly the relations already present in the given quotient kernel. -/
theorem separate (h : V N) (s : Finset G) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F),
      N ≤ f.ker ∧ V f.ker ∧
      ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ x * y⁻¹ ∈ N := by
  obtain ⟨q,r,_,_,φ,rfl⟩ := h
  let size (x : G) (i : Fin q) := ((φ x).label i).toWord.length
  let b := s.sup (fun x => Finset.univ.sup (size x))
  have bound (x : G) (hx : x ∈ s) (i : Fin q) : size x i ≤ b :=
    (Finset.le_sup (f := size x) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun x => Finset.univ.sup (size x)) hx)
  obtain ⟨m,hm,inj⟩ := Prefix.ball_separation r b
  have : NeZero m := ⟨by omega⟩
  let π := Prefix.project (r := r) m
  let ψ := (map π).comp φ
  refine ⟨_,_,inferInstance,ψ,project_le φ π,of_finite ψ,?_⟩
  intro x hx y hy
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  constructor
  · intro he
    apply ext
    · intro i
      exact congrArg (fun z => z.perm i) he
    · intro i
      exact inj (bound x hx i) (bound y hy i) (congrArg (fun z => z.label i) he)
  · exact fun e => congrArg (map π) e

theorem detect (h : V N) (g : G) (hg : g ∉ N) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F),
      N ≤ f.ker ∧ f g ≠ 1 ∧ V f.ker := by
  classical
  obtain ⟨F,grp,fin,f,le,v,sep⟩ := h.separate {g,1}
  refine ⟨F,grp,fin,f,le,?_,v⟩
  intro e
  have hm := (sep g (by simp) 1 (by simp)).mp (e.trans (map_one f).symm)
  exact hg (by simpa using hm)

end V
end Cayley
