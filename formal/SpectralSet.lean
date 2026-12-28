import Range

/-!
# Finite symmetric generating sets and the union over degrees

State the result using an actual finite subset of the group and the norm
of the average of its right regular translations. The number of involutions
is the size of the fixed-point set of inversion.
-/

noncomputable section
open scoped Classical
open Finset
namespace Cayley
open Convolution Marking

variable {G : Type} [Group G]

structure Simple (S : Finset G) : Prop where
  no_loop : 1 ∉ S
  inv_closed : ∀ g ∈ S, g⁻¹ ∈ S
  generates : Subgroup.closure (S : Set G) = ⊤

def spectralRadius (S : Finset G) : ℝ :=
  ‖(S.card : ℂ)⁻¹ • ∑ g ∈ S, rightRegular g‖

def involutions (S : Finset G) := S.filter fun g => g⁻¹ = g

theorem spectral_bounds (S : Finset G) (hs : Simple S) (hd : 2 ≤ S.card) :
    spectralRadius S ∈ Set.Icc (Tree.edge (S.card : ℝ)) 1 := by
  let rev : Equiv.Perm S := {
    toFun := fun g => ⟨g.val⁻¹, hs.inv_closed _ g.property⟩
    invFun := fun g => ⟨g.val⁻¹, hs.inv_closed _ g.property⟩
    left_inv := fun g => Subtype.ext (inv_inv _)
    right_inv := fun g => Subtype.ext (inv_inv _) }
  let f : S → G := Subtype.val
  have hi : Function.Involutive rev := fun g => Subtype.ext (inv_inv _)
  have hinv : ∀ i, f (rev i) = (f i)⁻¹ := fun _ => rfl
  have dn : 2 ≤ Fintype.card S := by simpa using hd
  have eq : spectralRadius S = (Tree.walk f dn).radius (MonoidHom.id G).ker := by
    rw [Walk.radius_eq_norm _ _ (Tree.symm _ _ hinv)]
    unfold spectralRadius Walk.op pushOp
    rw [← Finset.sum_coe_sort,Finset.smul_sum]
    simp [Tree.walk,f]
  rw [eq]
  exact ⟨by simpa only [Fintype.card_coe] using Tree.lower f rev hi hinv dn,
    Walk.radius_le_one _ _⟩

theorem unlabel {a b : ℕ} (hd : 2 ≤ a+2*b) (f : Label a b → G) (hf : Proper f) :
    ∃ S : Finset G, Simple S ∧ S.card = a+2*b ∧ (involutions S).card = a ∧
      spectralRadius S = Marking.norm hd f := by
  let S := univ.image f
  have hmem (g : G) : g ∈ S ↔ ∃ i, f i = g := by simp [S]
  have card : S.card = a+2*b := by
    rw [show S = univ.image f from rfl,card_image_of_injective _ hf.distinct,card_univ,cardinal]
  have eq : involutions S = univ.image (fun j : Fin a => f (.inl j)) := by
    ext g
    rw [involutions,mem_filter,hmem]
    constructor
    · rintro ⟨⟨i,rfl⟩,he⟩
      obtain ⟨j,rfl⟩ := (hf.fixed i).mp he
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact ⟨⟨_,rfl⟩,(hf.fixed _).mpr ⟨j,rfl⟩⟩
  refine ⟨S,⟨?_,?_,?_⟩,card,?_,?_⟩
  · intro h
    obtain ⟨i,e⟩ := (hmem _).mp h
    exact hf.nontrivial i e
  · intro g h
    obtain ⟨i,rfl⟩ := (hmem _).mp h
    exact (hmem _).mpr ⟨_,hf.inverse i⟩
  · rw [show (S : Set G) = Set.range f from Set.ext hmem]
    exact hf.generate
  · rw [eq,card_image_of_injective _ (fun _ _ h => Sum.inl.inj (hf.distinct h)),card_univ,
      Fintype.card_fin]
  · unfold spectralRadius Marking.norm Walk.op pushOp
    rw [card,show S = univ.image f from rfl,sum_image hf.distinct.injOn,Finset.smul_sum]
    simp [Tree.walk,mul_comm]

/-- The fixed-degree theorem with actual finite sets. -/
theorem prescribed (d a : ℕ) (hd : 2 ≤ d) (ha : a ≤ d) (he : Even (d-a)) (x : ℝ) :
    (∃ (G : Type) (_ : Group G) (_ : Infinite G) (_ : Group.ResiduallyFinite G)
      (S : Finset G), Simple S ∧ S.card = d ∧ (involutions S).card = a ∧
        spectralRadius S = x) ↔ x ∈ Set.Icc (2 * Real.sqrt (d-1) / (d:ℝ)) 1 := by
  constructor
  · rintro ⟨G,_,_,_,S,hS,rfl,_,rfl⟩
    exact spectral_bounds S hS hd
  · intro hx
    obtain ⟨b,hb⟩ := he
    have eq : d = a+2*b := by omega
    subst d
    obtain ⟨G,g,inf,rf,f,hf,hx'⟩ := (all_degrees a b hd x).mpr hx
    obtain ⟨S,hS,c,t,r⟩ := unlabel hd f hf
    exact ⟨G,g,inf,rf,S,hS,c,t,r.trans hx'⟩

/-- Taking the union over degrees resolves the full interval (0,1]. -/
theorem kassabov_pak (x : ℝ) :
    (∃ (G : Type) (_ : Group G) (_ : Infinite G) (_ : Group.ResiduallyFinite G)
      (S : Finset G), Simple S ∧ 2 ≤ S.card ∧ spectralRadius S = x) ↔ x ∈ Set.Ioc 0 1 := by
  constructor
  · rintro ⟨G,_,_,_,S,hS,hd,rfl⟩
    obtain ⟨hl,hr⟩ := spectral_bounds S hS hd
    refine ⟨lt_of_lt_of_le ?_ hl,hr⟩
    have hd' : 2 ≤ (S.card : ℝ) := by exact_mod_cast hd
    have hp : 0 < (S.card:ℝ) - 1 := by linarith
    unfold Tree.edge
    positivity
  · rintro ⟨hx,hr⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / x)
    let N := n + 2
    have hN : 2 ≤ N := by omega
    have hd : 2 ≤ N^2 := by nlinarith
    have pos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hg : 2 ≤ (N : ℝ)*x := by
      apply (div_le_iff₀ hx).mp
      exact hn.le.trans (by exact_mod_cast (show n ≤ N by omega))
    have hs : 2 * Real.sqrt ((↑(N^2 : ℕ):ℝ)-1) / (↑(N^2 : ℕ):ℝ) ≤ x := by
      rw [Nat.cast_pow]
      apply (div_le_iff₀ (by positivity)).mpr
      have le : Real.sqrt ((N:ℝ)^2-1) ≤ (N:ℝ) :=
        Real.sqrt_le_iff.mpr ⟨pos.le,by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_right hg pos.le]
    obtain ⟨G,g,inf,rf,S,hS,e,_,h⟩ :=
      (prescribed (N^2) (N^2) hd le_rfl (by simp) x).mpr ⟨hs,hr⟩
    exact ⟨G,g,inf,rf,S,hS,e.symm ▸ hd,h⟩

end Cayley
