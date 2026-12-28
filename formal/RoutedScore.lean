import Interpolation
import Routing

/-!
# The path estimate on the actual doubled routing graph

The label and permutation come from the same free-group homomorphism.
Count changing edges by the signed letters of one representative word.
Both copies use the same vector field on tags.
-/

namespace Cayley.Routing
open Prefix Interpolation

variable {r n m L : ℕ} [NeZero r] {T D J : Type*} [Group D] [Group J]
    {π : FreeGroup (Fin r) →* D} {τ : ℕ → T} {C : Set (Words r n)}
    {μ : T → FreeGroup (Fin r) →* J} {φ : FreeGroup (Fin r) →* Wreath (Space T D) J}
    {S : Finset J} {v : T → J → ℝ} {z : Words r n}

def tag : Space T D → T
  | .inl x => x.1
  | .inr x => x.1

/-- The two places where a change in the sample word assigns a directed
positive-generator edge. A negative letter swaps the ends. -/
def slot (π : FreeGroup (Fin r) →* D) (τ : ℕ → T) (z : Words r n) (i : ℕ) :
    Bool → Space T D
  | true => .inl (site π τ z (if (letter z i).2 then i else i+1))
  | false => .inr (site π τ z (if (letter z i).2 then i+1 else i))

def Smooth (τ : ℕ → T) (S : Finset J) (v : T → J → ℝ) (n L : ℕ) : Prop :=
  ∀ i < n, τ i ≠ τ (i+1) → Consecutive S L (v (τ i)) (v (τ (i+1)))

omit [Group J] in
theorem Edge.positions {s : Fin r} {x y : T × D} (e : Edge π τ C (s,true) x y)
    (hc : Compatible π τ C) (hz : z ∈ C) (hs : Smooth τ S v n L) (hne : x.1 ≠ y.1) :
    Consecutive S L (v x.1) (v y.1) ∧
      ∃ i < n, τ i ≠ τ (i+1) ∧ slot π τ z i true = .inl x ∧ slot π τ z i false = .inr y := by
  obtain ⟨w,hw,p,q,f,rfl,rfl⟩ := e
  change τ p ≠ τ q at hne
  obtain ⟨a,fz⟩ := f.shared hc hw hz hne
  have b := (f.symm.shared hc hw hz hne.symm).1
  rw [show site π τ w p = site π τ z p from Prod.ext rfl a,
      show site π τ w q = site π τ z q from Prod.ext rfl b]
  rcases fz with ⟨hp,rfl,eq⟩|⟨hq,rfl,eq⟩
  · exact ⟨hs p hp hne,p,hp,hne,by simp [slot,eq],by simp [slot,eq]⟩
  · have eq' : letter z q = (s,false) := (flip_flip _).symm.trans (congrArg flip eq)
    exact ⟨(hs q hq hne.symm).symm,q,hq,hne.symm,by simp [slot,eq'],by simp [slot,eq']⟩

theorem Realizes.moving (R : Realizes π τ C μ φ) (hc : Compatible π τ C)
    (hz : z ∈ C) (hs : Smooth τ S v n L) (s : Fin r) (x : Space T D)
    (hne : tag x ≠ tag ((φ (FreeGroup.of s)).perm x)) :
    Consecutive S L (v (tag x)) (v (tag ((φ (FreeGroup.of s)).perm x))) ∧
      ∃ i < n, τ i ≠ τ (i+1) ∧ ∃ b, slot π τ z i b = x := by
  cases x with
  | inl x =>
    by_cases e : ∃ y, Edge π τ C (s,true) x y
    · obtain ⟨y,hy⟩ := e
      rw [(R.useEdge _ _ _ hy).1] at hne ⊢
      obtain ⟨h,i,hi,hd,hx,_⟩ := hy.positions hc hz hs hne
      exact ⟨h,i,hi,hd,true,hx⟩
    · rw [R.twinOut _ _ e] at hne
      exact (hne rfl).elim
  | inr y =>
    by_cases e : ∃ x, Edge π τ C (s,true) x y
    · obtain ⟨x,hx⟩ := e
      rw [(R.useEdge _ _ _ hx).2] at hne ⊢
      obtain ⟨h,i,hi,hd,_,hy⟩ := hx.positions hc hz hs hne.symm
      exact ⟨h.symm,i,hi,hd,false,hy⟩
    · rw [R.twinIn _ _ e] at hne
      exact (hne rfl).elim

omit [NeZero r] [Group D] in
lemma lab_change (μ : T → FreeGroup (Fin r) →* J) (s : Fin r)
    (x y : Space T D) (e : tag x ≠ tag y) : lab μ s x y = 1 := by
  classical
  cases x <;> cases y <;> simp [lab,output,tag] at e ⊢
  exact fun h => (e h).elim

/-- Only tags carrying a within-block step require subgroup invariance.
This condition is vacuous on fresh interior tags of a connecting path. -/
def Stationary (τ : ℕ → T) (n : ℕ) (t : T) : Prop :=
  ∃ i < n, τ i = t ∧ τ (i+1) = t

lemma Realizes.same (R : Realizes π τ C μ φ) (s : Fin r) (x : Space T D)
    (e : tag x = tag ((φ (FreeGroup.of s)).perm x))
    (hv : ∀ t, Stationary τ n t → ∀ a, v t (a * μ t (FreeGroup.of s)) = v t a) (a : J) :
    v (tag ((φ (FreeGroup.of s)).perm x)) (a * (φ (FreeGroup.of s)).label x) =
      v (tag x) a := by
  classical
  rw [R.labels, ← e]
  cases x with
  | inr y => cases (φ (FreeGroup.of s)).perm (.inr y) <;> simp [lab]
  | inl x =>
    by_cases h : ∃ y, Edge π τ C (s,true) x y
    · obtain ⟨y,hy⟩ := h
      rw [(R.useEdge _ _ _ hy).1] at e ⊢
      change x.1 = y.1 at e
      have hstat : Stationary τ n x.1 := by
        obtain ⟨w,_,p,q,f,rfl,rfl⟩ := hy
        change τ p = τ q at e
        rcases f with ⟨hp,rfl,_⟩ | ⟨hq,rfl,_⟩
        · exact ⟨p,hp,rfl,e.symm⟩
        · exact ⟨q,hq,e.symm,rfl⟩
      simpa [lab,output,tag,← e] using hv _ hstat a
    · rw [R.twinOut s x h]
      simp [lab]

variable [Fintype T] [Fintype D] [DecidableEq T] [DecidableEq D]

theorem Realizes.score (R : Realizes π τ C μ φ) (hc : Compatible π τ C)
    (hz : z ∈ C) (hs : Smooth τ S v n L) (s : Fin r)
    (hv : ∀ t, Stationary τ n t → ∀ a, v t (a * μ t (FreeGroup.of s)) = v t a)
    (hu : ∀ t, dot S (v t) (v t) = 1) (hp : ∀ t a, 0 ≤ v t a)
    (hL : 0 < L) (links : Fin (m * L) → Fin n)
    (hlinks : ∀ i < n, τ i ≠ τ (i+1) → ∃ l, (links l).val = i) :
    1 - Wreath.score S (v ∘ tag) (φ (FreeGroup.of s)) ≤ 4 * (m : ℝ) / L := by
  let g := φ (FreeGroup.of s)
  let bad := Finset.univ.filter (fun x => tag x ≠ tag (g.perm x))
  let index : Bool × Fin (m * L) → Space T D :=
    fun p => slot π τ z (links p.2).val p.1
  have cover : bad ⊆ Finset.univ.image index := by
    intro x hx
    obtain ⟨i,hi,hd,b,hb⟩ := (R.moving hc hz hs s x (Finset.mem_filter.mp hx).2).2
    obtain ⟨l,hl⟩ := hlinks i hi hd
    apply Finset.mem_image.mpr
    exact ⟨(b,l),Finset.mem_univ _,by simpa only [index,hl] using hb⟩
  have hcard : bad.card ≤ 2 * m * L := by
    apply (Finset.card_le_card cover).trans
    apply Finset.card_image_le.trans
    simp [mul_assoc]
  apply wreath_score hL g _ bad hcard (fun x => hu (tag x)) (fun x => hp (tag x))
  · intro x hx a
    have eq : tag x = tag (g.perm x) := by simpa [bad] using hx
    change v (tag (g.perm x)) (a * (φ (FreeGroup.of s)).label x) = v (tag x) a
    exact R.same s x eq hv a
  · intro x hx
    have ne := (Finset.mem_filter.mp hx).2
    refine ⟨?_,(R.moving hc hz hs s x ne).1⟩
    change (φ (FreeGroup.of s)).label x = 1
    rw [R.labels]
    exact lab_change μ s x _ ne

/-- A block, or an interior site with its two neighboring blocks and distance
from the left endpoint. The interval bounds are imposed on sites in use. -/
abbrev Place (T : Type*) := T ⊕ (T × T × ℕ)

def grid (L : ℕ) (a b : T) (j : ℕ) : Place T :=
  if j = 0 then .inl a else if j = L then .inl b else .inr (a,b,j)

structure BridgeLayout (τ : ℕ → T) (n L : ℕ) (loc : T → Place T) : Prop where
  valid : ∀ t a b j, loc t = .inr (a,b,j) → j ≤ L
  block : ∀ t, Stationary τ n t → loc t = .inl t
  link : ∀ i < n, τ i ≠ τ (i+1) → ∃ a b j, j < L ∧
    loc (τ i) = grid L a b j ∧ loc (τ (i+1)) = grid L a b (j+1)

variable [DecidableEq J]

noncomputable def atPlace (B : T → Finset J) (S : Finset J) (L : ℕ) : Place T → J → ℝ
  | .inl t => block (B t)
  | .inr (a,b,j) => path S (block (B a)) (block (B b)) ((j : ℝ) / L)

omit [Fintype T] [Group J] [DecidableEq T] in
lemma grid_value (B : T → Finset J) (S : Finset J) (_hL : 0 < L) (a b : T) (j : ℕ) :
    atPlace B S L (grid L a b j) = path S (block (B a)) (block (B b)) ((j : ℝ)/L) := by
  by_cases h0 : j = 0
  · simp [h0, grid, atPlace, (endpoints S (block (B a)) (block (B b))).1]
  by_cases he : j = L
  · subst j
    simp [grid, h0, atPlace, (endpoints S (block (B a)) (block (B b))).2]
  simp [grid, h0, he, atPlace]

omit [Fintype T] [Group J] [DecidableEq T] in
lemma BridgeLayout.smooth {loc : T → Place T} (h : BridgeLayout τ n L loc) (hL : 0 < L)
    (B : T → Finset J) (hB : ∀ t, B t ⊆ S) (hne : ∀ t, (B t).Nonempty) :
    Smooth τ S (atPlace B S L ∘ loc) n L := by
  intro i hi hd
  obtain ⟨a,b,j,hj,e,f⟩ := h.link i hi hd
  simp only [Function.comp_apply,e,f,grid_value B S hL,Nat.cast_add,Nat.cast_one]
  exact consecutive_grid (block_unit (hB a) (hne a)) (block_unit (hB b) (hne b))
    (block_nonneg _) (block_nonneg _) hj

omit [Fintype T] [Group J] [DecidableEq T] in
lemma BridgeLayout.vectors {loc : T → Place T} (h : BridgeLayout τ n L loc) (hL : 0 < L)
    (B : T → Finset J) (hB : ∀ t, B t ⊆ S) (hne : ∀ t, (B t).Nonempty) (t : T) :
    let w := atPlace B S L (loc t)
    dot S w w = 1 ∧ (∀ a, 0 ≤ w a) ∧ (∀ a ∉ S, w a = 0) := by
  dsimp only
  cases ht : loc t with
  | inl a =>
    exact ⟨block_unit (hB a) (hne a),block_nonneg _,block_supported (hB a)⟩
  | inr p =>
    obtain ⟨a,b,j⟩ := p
    have hl : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have h0 : (0 : ℝ) ≤ (j : ℝ) / L := by positivity
    have h1 : (j : ℝ) / L ≤ 1 := by
      rw [div_le_iff₀ hl, one_mul]
      exact_mod_cast h.valid _ _ _ _ ht
    have hc : 0 ≤ dot S (Interpolation.block (B a)) (Interpolation.block (B b)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (block_nonneg _ _) (block_nonneg _ _)
    exact ⟨Interpolation.unit (block_unit (hB a) (hne a)) (block_unit (hB b) (hne b)) hc h0 h1,
      Interpolation.nonneg S (block_nonneg _) (block_nonneg _) h0 h1,
      Interpolation.supported (block_supported (hB a)) (block_supported (hB b)) _⟩

omit [DecidableEq J] in
/-- Given the discrete class geometry and finite images for the syllable
labels, one and the same nonnegative unit vector tests every basis letter.
The finite box contains its entire support even when J is infinite. -/
theorem Realizes.product_test {loc : T → Place T} (R : Realizes π τ C μ φ)
    (hc : Compatible π τ C) (hne : C.Nonempty) (h : BridgeLayout τ n L loc) (hL : 0 < L)
    (links : Fin (m * L) → Fin n)
    (hlinks : ∀ i < n, τ i ≠ τ (i+1) → ∃ l, (links l).val = i)
    (hμ : ∀ t, Finite (μ t).range) :
    ∃ (S : Finset J) (ξ : Space T D → J → ℝ),
      (∀ g : Wreath (Space T D) J, 0 ≤ Wreath.vector ξ g) ∧
      (∀ g : Wreath (Space T D) J, g.label ∉ Wreath.box (Space T D) S → Wreath.vector ξ g = 0) ∧
      (∑ p : Equiv.Perm (Space T D), ∑ c ∈ Wreath.box (Space T D) S,
        (Wreath.vector ξ ⟨p,c⟩) ^ 2) = 1 ∧
      ∀ s : Fin r, 1 - Wreath.score S ξ (φ (FreeGroup.of s)) ≤ 4 * (m : ℝ) / L := by
  classical
  obtain ⟨z,hz⟩ := hne
  let B (t : T) := (Set.toFinite ((μ t).range : Set J)).toFinset
  have hb (t : T) (a : J) : a ∈ B t ↔ a ∈ (μ t).range := by simp [B]
  let S := Finset.univ.biUnion B
  have sub (t : T) : B t ⊆ S := Finset.subset_biUnion_of_mem B (Finset.mem_univ t)
  have pos (t : T) : (B t).Nonempty := ⟨1,(hb _ _).mpr (μ t).range.one_mem⟩
  let v := atPlace B S L ∘ loc
  have self (t : T) : dot S (v t) (v t) = 1 := (h.vectors hL B sub pos t).1
  have nonneg' (t : T) (a : J) : 0 ≤ v t a := (h.vectors hL B sub pos t).2.1 a
  refine ⟨S,v ∘ tag,?_,?_,?_,?_⟩
  · intro g
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.prod_nonneg fun _ _ => nonneg' _ _)
  · intro g he
    exact Wreath.supported (fun x => (h.vectors hL B sub pos (tag x)).2.2) he
  · apply Wreath.unit
    intro x
    simpa only [dot,sq,Function.comp_apply] using self (tag x)
  · intro s
    apply R.score hc hz (h.smooth hL B sub pos) s _ self nonneg' hL links hlinks
    intro t ht a
    rw [Function.comp_apply,h.block _ ht]
    exact block_invariant (μ t).range (hb t) ⟨_,rfl⟩ a

end Cayley.Routing
