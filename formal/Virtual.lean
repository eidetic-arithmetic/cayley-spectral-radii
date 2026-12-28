import Structure
import Mathlib.GroupTheory.Finiteness

/-!
# Virtually a subgroup of a finite product of free groups

For finitely generated groups the finite-table hypothesis V is equivalent
to the usual subgroup condition. Neither the basis sets nor their ranks
need agree. Restrict the alphabet only after induction to the full group.
-/

namespace Cayley
namespace V
open Wreath

variable {G : Type*} [Group G]

/-- Only finitely many basis elements occur in the labels of generators.
Retraction to this alphabet preserves the kernel on the whole group. -/
theorem of_unbounded_wreath [Group.FG G] {X α : Type*} [Finite X]
    (φ : G →* Wreath X (FreeGroup α)) : V φ.ker := by
  classical
  rcases isEmpty_or_nonempty α with empty | non
  · exact of_wreath φ
  obtain ⟨z⟩ := non
  let _ := Fintype.ofFinite X
  obtain ⟨_,S,_,gen⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  let letters (g : G) (x : X) :=
    ((φ g).label x).toWord.toFinset.image Prod.fst
  let A := insert z (S.biUnion fun g => Finset.univ.biUnion (letters g))
  let trim : α → A := fun i => if h : i ∈ A then ⟨i,h⟩ else ⟨z,Finset.mem_insert_self _ _⟩
  let ψ := (Wreath.map (FreeGroup.map trim)).comp φ
  let ρ : Wreath X (FreeGroup A) →* Wreath X (FreeGroup α) :=
    Wreath.map (FreeGroup.map Subtype.val)
  have recover : ρ.comp ψ = φ := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro g hg
    refine Wreath.ext (fun _ => rfl) ?_
    intro x
    change FreeGroup.map Subtype.val (FreeGroup.map trim ((φ g).label x)) = (φ g).label x
    rw [FreeGroup.map.comp]
    let a := (φ g).label x
    have e : a.toWord.map (fun i => ((trim i.1).val,i.2)) = a.toWord := by
      refine (List.map_congr_left ?_).trans (List.map_id' _)
      intro i hi
      have h : i.1 ∈ A := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨g,hg,Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ x,
          Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi)⟩⟩)
      simp [trim,h]
    change FreeGroup.map (Subtype.val ∘ trim) a = a
    rw [← FreeGroup.mk_toWord (x := a),FreeGroup.map.mk]
    exact congrArg FreeGroup.mk e
  have eq : φ.ker = ψ.ker := by
    refine le_antisymm (project_le φ _) ?_
    intro g hg
    rw [← recover,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
  exact eq.symm ▸ of_wreath ψ


/-- Distinct alphabets inject into their disjoint union. An additional
trivial coordinate also covers the empty direct product. -/
theorem of_finite_product [Group.FG G] {ι : Type*} [Finite ι] {I : ι → Type*}
    (H : Subgroup G) [H.FiniteIndex]
    (π : H →* ((i : ι) → FreeGroup (I i))) (hin : Function.Injective π) :
    V (⊥ : Subgroup G) := by
  let coord : Option ι → H →* FreeGroup (Σ i, I i)
    | none => 1
    | some i => (FreeGroup.map (Sigma.mk i)).comp
        ((Pi.evalMonoidHom (fun j => FreeGroup (I j)) i).comp π)
  let ψ : H →* (Option ι → FreeGroup (Σ i, I i)) := MonoidHom.pi coord
  have inj : Function.Injective ψ := by
    intro g h e
    apply hin
    funext i
    exact (FreeGroup.map_injective (f := Sigma.mk i) sigma_mk_injective)
      (congrFun e (some i))
  obtain ⟨_,φ,hφ⟩ := finite_extension H inj
  simpa only [φ.ker_eq_bot_iff.mpr hφ] using of_unbounded_wreath φ

end V

/-- The basis types of the free factors may be arbitrary. -/
def VirtuallyInProductOfFreeGroups (G : Type*) [Group G] : Prop :=
  ∃ (H : Subgroup G) (_ : H.FiniteIndex) (ι : Type) (_ : Finite ι) (I : ι → Type)
    (π : H →* ((i : ι) → FreeGroup (I i))), Function.Injective π

theorem V.iff_virtual (G : Type*) [Group G] [Group.FG G] :
    V (⊥ : Subgroup G) ↔ VirtuallyInProductOfFreeGroups G := by
  constructor
  · intro h
    obtain ⟨H,idx,q,r,π,inj⟩ := h.virtual_subgroup
    exact ⟨H,idx,Fin q,inferInstance,fun _ => Fin r,π,inj⟩
  · rintro ⟨H,idx,ι,fin,I,π,hπ⟩
    exact V.of_finite_product H π hπ

theorem V.iff_virtual_quotient {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [N.Normal] :
    V N ↔ VirtuallyInProductOfFreeGroups (G ⧸ N) := by
  rw [← V.iff_virtual]
  refine ⟨fun h => h.quotient,?_⟩
  intro h
  have e := h.pullback (QuotientGroup.mk' N)
  simpa using e

end Cayley
