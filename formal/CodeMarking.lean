import Oracle
import MachineWords
import HNNInterval
import Range

/-!
# The actual numbered word problem for each type of marking

A natural number decodes a list of indices. Indices outside the specified
finite alphabet act as identities. The same order and padding are used in
the quotient and in both reductions.
-/

noncomputable section
open scoped Classical Computability

namespace Cayley.Coding

open Effective

variable {G H : Type} [Group G] [Group H] {d : ℕ}

def enumerate (f : Fin d → G) (n : ℕ) : G :=
  (((Encodable.decode (α := List ℕ) n).getD []).map (padded f)).prod

def problem (f : Fin d → G) (n : ℕ) : ℕ := truth (enumerate f n = 1)

def cutOracle (x : ℝ) (z : Stream) : Prop :=
  Rel (bit z) (fun n => truth ((n.unpair.1 : ℝ) / n.unpair.2 < x))

/-- The remaining uniform realization statement at an arbitrary starting
arrow. This names a hypothesis, without introducing an axiom. -/
def StrictRealization : Prop :=
  ∀ {G : Type} [Group G] {d : ℕ} (f : Fin d → G)
    (hd : 2 ≤ Fintype.card (Fin d)), Function.Surjective (enumerate f) →
    (Tree.walk f hd).Symmetric →
    ∀ A B : Subgroup G, V A → V B → A ≤ B →
    ∀ (x : ℝ) (z : Stream), cutOracle x z →
    0 < (Tree.walk f hd).radius A → (Tree.walk f hd).radius A < x →
    x ≤ (Tree.walk f hd).radius B →
    ∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧ (Tree.walk f hd).radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) ∧ total (word (enumerate f) N) ≡ᵀ total (bit z)

theorem map_enumerate (f : Fin d → G) (φ : G →* H) (n : ℕ) :
    enumerate (φ ∘ f) n = φ (enumerate f n) := by
  rw [enumerate, enumerate, map_list_prod, List.map_map]
  have e : padded (φ ∘ f) = φ ∘ padded f := by
    funext i
    by_cases h : i < d <;> simp [padded,h]
  rw [e]

theorem problem_quotient (f : Fin d → G) (N : Subgroup G) [N.Normal] :
    problem (QuotientGroup.mk' N ∘ f) = word (enumerate f) N := by
  funext n
  rw [problem,word,map_enumerate]
  simp [QuotientGroup.eq_one_iff]

private def slot (f : Fin d → G) : Option (Fin d) → G
  | some i => f i
  | none => 1

private lemma slot_eq (f : Fin d → G) (i : ℕ) :
    slot f ((List.finRange d)[i]?) = padded f i := by
  by_cases h : i < d
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [slot,padded,h]
  · rw [List.getElem?_eq_none (by simpa using (le_of_not_gt h))]
    simp [slot,padded,h]

theorem virtual_membership (f : Fin d → G) {N : Subgroup G} (h : V N) :
    Primrec (word (enumerate f) N) := by
  open Primrec in
    have input : Primrec (fun n : ℕ => (Encodable.decode (α := List ℕ) n).getD []) :=
      option_getD.comp Primrec.decode (const [])
    have proj : Primrec (fun n : ℕ => (List.finRange d)[n]?) :=
      list_getElem?.comp (const _) Primrec.id
    have lookup : Primrec (fun n : ℕ => ((Encodable.decode (α := List ℕ) n).getD []).map
        (fun i => (List.finRange d)[i]?)) := list_map input (proj.comp snd).to₂
    have yes := (Window.Effective.virtual_word h (slot f)).comp lookup
    refine (Primrec.ite yes (const 1) (const 0)).of_eq ?_
    intro n
    simp [word,truth,enumerate,List.map_map,Function.comp_def,slot_eq]


/-- Every element has a code, and the codes use positive letters only.
The inverse letters already appear among the generators. -/
theorem onto (f : Fin d → G) (gen : Subgroup.closure (Set.range f) = ⊤)
    (rev : Fin d → Fin d) (hrev : ∀ i, f (rev i) = (f i)⁻¹) :
    Function.Surjective (enumerate f) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range f) := by rw [gen]; trivial
  have h : ∃ l : List (Fin d), (l.map f).prod = g := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨[i],by simp⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u++v,by simp⟩
    | inv x _ hx =>
      obtain ⟨l,rfl⟩ := hx
      exact ⟨(l.map rev).reverse,by
        rw [List.prod_inv_reverse]
        simp [List.map_map,Function.comp_def,hrev]⟩
  obtain ⟨l,rfl⟩ := h
  exact ⟨Encodable.encode (l.map Fin.val),by
    simp [enumerate,List.map_map,Function.comp_def]⟩

end Cayley.Coding

namespace Cayley.Marking

open Coding

variable {a b : ℕ} {H : Type} [Group H]

def number (a b : ℕ) : Fin (a+2*b) ≃ Label a b :=
  (Fintype.equivFinOfCardEq (cardinal a b)).symm

def ordered (f : Label a b → H) : Fin (a+2*b) → H := f ∘ number a b

def reverseIndex (a b : ℕ) : Equiv.Perm (Fin (a+2*b)) :=
  ((number a b).trans (turn a b)).trans (number a b).symm

lemma ordered_inverse (f : Label a b → H) (hf : ∀ i, f (turn a b i) = (f i)⁻¹)
    (i : Fin (a+2*b)) : ordered f (reverseIndex a b i) = (ordered f i)⁻¹ := by
  simp [ordered,reverseIndex,hf]

theorem ordered_onto (f : Label a b → H) (hgen : Subgroup.closure (Set.range f) = ⊤)
    (hf : ∀ i, f (turn a b i) = (f i)⁻¹) :
    Function.Surjective (enumerate (ordered f)) := by
  apply onto _ _ _ (ordered_inverse f hf)
  rwa [ordered,Set.range_comp,(number a b).surjective.range_eq,Set.image_univ]

theorem index_extent (hd : 2 ≤ a+2*b) : 2 ≤ Fintype.card (Fin (a+2*b)) := by simpa using hd

abbrev numbered (a b : ℕ) (hd : 2 ≤ a+2*b) :=
  Tree.walk (ordered (step (turn a b))) (index_extent hd)

theorem numbered_symm (hd : 2 ≤ a+2*b) : (numbered a b hd).Symmetric :=
  Tree.symm _ (reverseIndex a b) (ordered_inverse _ (step_inv _ (turn_twice a b)))

theorem numbered_onto (a b : ℕ) :
    Function.Surjective (enumerate (ordered (step (turn a b)))) :=
  ordered_onto _ (generates _) (step_inv _ (turn_twice _ _))

theorem numbered_radius (hd : 2 ≤ a+2*b) (N : Subgroup (source (turn a b))) [N.Normal] :
    (numbered a b hd).radius N = (law a b hd).radius N := by
  rw [Walk.radius_quotient _ (numbered_symm hd),Walk.radius_quotient _ (symmetric hd)]
  congr 1
  unfold Walk.op Convolution.pushOp
  change (∑ i : Fin (a+2*b),
    (((Fintype.card (Fin (a+2*b)) : ℝ)⁻¹ : ℝ) : ℂ) •
      Convolution.rightRegular ((QuotientGroup.mk' N) (step (turn a b) (number a b i)))) = _
  simp only [Fintype.card_fin, Tree.walk,cardinal]
  exact Equiv.sum_comp (number a b) (fun j : Label a b =>
    ((((↑(a+2*b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
      Convolution.rightRegular ((QuotientGroup.mk' N) (step (turn a b) j)))

/-- A numbered word asks whether the actual product of the listed
generators equals one, including invalid indices interpreted by padding. -/
def wordProblem (f : Label a b → H) := problem (ordered f)

lemma wordProblem_down (N : Subgroup (source (turn a b))) [N.Normal] :
    wordProblem (down N) = word (enumerate (ordered (step (turn a b)))) N :=
  problem_quotient _ N

theorem edge_pos (hd : 2 ≤ a+2*b) : 0 < Tree.edge (↑(a+2*b : ℕ)) := by
  have h : (2:ℝ) ≤ ↑(a+2*b : ℕ) := by exact_mod_cast hd
  unfold Tree.edge
  have h' : 0 < (↑(a+2*b : ℕ) : ℝ) - 1 := by linarith
  positivity


/-- Unconditional lower endpoint with a primitive recursive word problem.
This includes all degree two cases. -/
theorem edge_computable (a b : ℕ) (hd : 2 ≤ a+2*b) :
    ∃ (H : Type) (_ : Group H) (_ : Infinite H) (_ : Group.ResiduallyFinite H)
      (f : Label a b → H), Proper f ∧ norm hd f = Tree.edge (↑(a+2*b : ℕ)) ∧
      Function.Surjective (enumerate (ordered f)) ∧ Primrec (wordProblem f) := by
  let N : Subgroup (source (turn a b)) := ⊥
  have hn : N ≤ (image a b).ker := bot_le
  have hv : V N := source_V _
  have rf : Group.ResiduallyFinite (source (turn a b) ⧸ N) := by
    apply rf_of_separation
    intro x hx
    obtain ⟨F,g,h,φ,le,ne,_⟩ := hv.detect x hx
    exact ⟨F,g,h,φ,le,ne⟩
  have hf := proper hn
  refine ⟨_,_,infinite hd hn,rf,down N,hf,(radius_down hd N).trans
    (endpoints a b hd).2.2.1, ordered_onto _ hf.generate hf.inverse,?_⟩
  rw [wordProblem_down]
  exact virtual_membership _ hv

/-- The strict realization hypothesis is applied once, to the universal
marking ordered by the same finite alphabet used in the resulting
word-problem assertion. The upper endpoint is allowed. -/
theorem exact_degree (base : StrictRealization) (a b : ℕ) (hd : 2 ≤ a+2*b)
    (x : ℝ) (z : Stream) (hz : cutOracle x z)
    (hl : Tree.edge (↑(a+2*b : ℕ)) < x) (hr : x ≤ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Infinite H) (_ : Group.ResiduallyFinite H)
      (f : Label a b → H), Proper f ∧ norm hd f = x ∧
      Function.Surjective (enumerate (ordered f)) ∧
      total (wordProblem f) ≡ᵀ total (Coding.bit z) := by
  obtain ⟨l,u,lo,hi⟩ := endpoints a b hd
  have le := (numbered_radius hd ⊥).trans lo
  have he := (numbered_radius hd (image a b).ker).trans hi
  obtain ⟨N,hn,_,hB,hx,rf,deg⟩ := base _ (index_extent hd) (numbered_onto a b)
    (numbered_symm hd) _ _ l u bot_le x z hz ((edge_pos hd).trans_eq le.symm)
    (le.trans_lt hl) (hr.trans he.ge)
  have hf := proper hB
  refine ⟨_,_,infinite hd hB,rf,down N,hf,(radius_down hd N).trans
    ((numbered_radius hd N).symm.trans hx),ordered_onto _ hf.generate hf.inverse,?_⟩
  rw [wordProblem_down]
  exact deg

end Cayley.Marking
