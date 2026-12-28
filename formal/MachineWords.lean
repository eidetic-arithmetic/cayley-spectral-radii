import Wreath
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.BigOperators.Fin

/-!
# Uniform primitive recursive word problem for finite wreath tables

Both ranks, all permutations and all free-word labels are data. A table has
one row per letter of the walk, so an inverse step has its own row. Missing
cells act as identity steps. The recognizer and counting algorithm are total
also on malformed data. The correctness statements assume semantic agreement
at every vertex with the specified letters.
-/

namespace Cayley.Effective

open Primrec

abbrev Letters := List (ℕ × Bool)
abbrev Table := ℕ × List (List (ℕ × Letters))
abbrev Target (q r : ℕ) := Wreath (Fin q) (FreeGroup (Fin r))

def cell (T : Table) (i j : ℕ) : ℕ × Letters :=
  ((T.2[i]?.getD [])[j]?).getD (j,[])

def advance (T : Table) (a : ℕ × Letters) (i : ℕ) : ℕ × Letters :=
  let c := cell T i a.1
  (c.1,a.2 ++ c.2)

def raw (T : Table) (l : List ℕ) (j : ℕ) : ℕ × Letters :=
  l.foldl (advance T) (j,[])

def fixed (T : Table) (l : List ℕ) (j : ℕ) : Bool :=
  decide ((raw T l j).1 = j ∧ FreeGroup.reduce (raw T l j).2 = [])

def killed (T : Table) (l : List ℕ) : Bool := (List.range T.1).all (fixed T l)

section Primitive

variable {X : Type} [Primcodable X] {T : X → Table} {i j : X → ℕ}
  {l : X → List ℕ} {a : X → ℕ × Letters}

theorem cell_prim (hT : Primrec T) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => cell (T x) (i x) (j x)) :=
  option_getD.comp (list_getElem?.comp
    (option_getD.comp (list_getElem?.comp (snd.comp hT) hi) (const [])) hj) (hj.pair (const []))

theorem advance_prim (hT : Primrec T) (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun x => advance (T x) (a x) (i x)) := by
  have hc := cell_prim hT hi (fst.comp ha)
  exact (fst.comp hc).pair (list_append.comp (snd.comp ha) (snd.comp hc))

theorem raw_prim (hT : Primrec T) (hl : Primrec l) (hj : Primrec j) :
    Primrec (fun x => raw (T x) (l x) (j x)) :=
  list_foldl (h := fun x => Function.uncurry (advance (T x))) hl (hj.pair (const []))
    (advance_prim (hT.comp fst) (fst.comp snd) (snd.comp snd)).to₂

variable {α : Type} [DecidableEq α]

def push (a : α × Bool) (l : List (α × Bool)) : List (α × Bool) :=
  if l.head? = some (a.1,!a.2) then l.tail else a :: l

theorem reduce_push (w : List (α × Bool)) : w.foldr push [] = FreeGroup.reduce w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons,ih,FreeGroup.reduce.cons]
    cases FreeGroup.reduce l with
    | nil => simp [push]
    | cons b l' =>
      obtain ⟨i,u⟩ := a
      obtain ⟨j,v⟩ := b
      cases u <;> cases v <;> simp [push, eq_comm (a := j)]

theorem reduce_prim [Primcodable α] : Primrec (FreeGroup.reduce (α := α)) := by
  have flip : Primrec (fun a : α × Bool => some (a.1,!a.2)) :=
    option_some.comp (fst.pair (Primrec.not.comp snd))
  have step : Primrec₂ (push (α := α)) :=
    (Primrec.ite (Primrec.eq.comp (list_head?.comp snd) (flip.comp fst))
      (list_tail.comp snd) (list_cons.comp fst snd)).to₂
  exact (list_foldr (h := fun _ : List (α × Bool) => Function.uncurry push)
    Primrec.id (const []) (step.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq reduce_push

theorem fixed_prim (hT : Primrec T) (hl : Primrec l) (hj : Primrec j) :
    Primrec (fun x => fixed (T x) (l x) (j x)) := by
  have hr := raw_prim hT hl hj
  exact ((Primrec.eq.comp (fst.comp hr) hj).and
    (Primrec.eq.comp (reduce_prim.comp (snd.comp hr)) (const []))).decide

theorem killed_prim : Primrec₂ killed :=
  (list_all (p := fun a : Table × List ℕ => fixed a.1 a.2)
    (list_range.comp (fst.comp fst))
    (fixed_prim (fst.comp fst) (snd.comp fst) snd).to₂).to₂

end Primitive

variable {d q r : ℕ}

def Models (T : Table) (s : Fin d → Target q r) : Prop :=
  T.1 = q ∧ ∀ (i : Fin d) (j : Fin q),
    (cell T i.val j.val).1 = ((s i).perm j).val ∧
    FreeGroup.mk (cell T i.val j.val).2 = FreeGroup.map Fin.val ((s i).label j)

/-- Arbitrary natural numbers outside the alphabet represent identity steps. -/
def padded {G : Type} [One G] (s : Fin d → G) (i : ℕ) : G :=
  if h : i < d then s ⟨i,h⟩ else 1

@[simp] theorem padded_val {G : Type} [One G] (s : Fin d → G) (i : Fin d) :
    padded s i.val = s i := by simp [padded,i.isLt]

section Correct

variable {T : Table} {I : Type} {code : I → ℕ} {f : I → Target q r}

def Reads (T : Table) (code : I → ℕ) (f : I → Target q r) : Prop :=
  ∀ i j, (cell T (code i) j.val).1 = ((f i).perm j).val ∧
    FreeGroup.mk (cell T (code i) j.val).2 = FreeGroup.map Fin.val ((f i).label j)

theorem Reads.fold (h : Reads T code f) (l : List I) (j : Fin q) (w : Letters) :
    let a := (l.map code).foldl (advance T) (j.val,w)
    let g := (l.map f).prod
    a.1 = (g.perm j).val ∧ FreeGroup.mk a.2 = FreeGroup.mk w * FreeGroup.map Fin.val (g.label j) := by
  induction l generalizing j w with
  | nil => simp
  | cons i l ih =>
    obtain ⟨e,b⟩ := h i j
    simp only [List.map_cons,List.foldl_cons,advance,e,List.prod_cons,Wreath.perm_mul,
      Wreath.cocycle,map_mul]
    have H := ih ((f i).perm j) (w ++ (cell T (code i) j.val).2)
    simpa only [← FreeGroup.mul_mk,b,mul_assoc] using H

theorem Reads.raw (h : Reads T code f) (l : List I) (j : Fin q) :
    (raw T (l.map code) j.val).1 = ((l.map f).prod.perm j).val ∧
    FreeGroup.mk (raw T (l.map code) j.val).2 =
      FreeGroup.map Fin.val ((l.map f).prod.label j) := by
  simpa only [Effective.raw,(show FreeGroup.mk ([] : Letters) = 1 from rfl),one_mul] using h.fold l j []

theorem Reads.fixed_iff (h : Reads T code f) (l : List I) (j : Fin q) :
    fixed T (l.map code) j.val = true ↔
      (l.map f).prod.perm j = j ∧ (l.map f).prod.label j = 1 := by
  have hh := h.raw l j
  rw [fixed,decide_eq_true_eq,hh.1,← FreeGroup.toWord_mk,hh.2]
  have inj : Function.Injective (FreeGroup.map (@Fin.val r)) :=
    FreeGroup.map_injective Fin.val_injective
  rw [← Fin.ext_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he
    exact inj (FreeGroup.toWord_injective (by rw [map_one,FreeGroup.toWord_one]; exact he))
  · intro he
    rw [he,map_one,FreeGroup.toWord_one]

theorem Reads.killed_iff (h : Reads T code f) (hq : T.1 = q) (l : List I) :
    killed T (l.map code) = true ↔ (l.map f).prod = 1 := by
  simp only [killed,List.all_eq_true,List.mem_range,hq]
  constructor
  · intro he
    have H (j : Fin q) := (h.fixed_iff l j).mp (he j.val j.isLt)
    exact Wreath.ext (fun j => (H j).1) (fun j => (H j).2)
  · intro he j hj
    exact (h.fixed_iff l ⟨j,hj⟩).mpr (by simp [he])

variable {s : Fin d → Target q r}

theorem Models.killed_iff (h : Models T s) (l : List (Fin d)) :
    killed T (l.map Fin.val) = true ↔ (l.map s).prod = 1 :=
  Reads.killed_iff (f := s) h.2 h.1 l

theorem Models.padded_reads (h : Models T s) (hlen : T.2.length ≤ d) :
    Reads T id (padded s) := by
  intro i j
  by_cases b : i < d
  · simpa only [id_eq,padded,dite_eq_left b] using h.2 ⟨i,b⟩ j
  · have bn : T.2.length ≤ i := hlen.trans (le_of_not_gt b)
    simp [cell,padded,b,List.getElem?_eq_none bn]
    rfl

theorem Models.killed_raw_iff (h : Models T s) (hlen : T.2.length ≤ d) (l : List ℕ) :
    killed T l = true ↔ (l.map (padded s)).prod = 1 := by
  simpa only [List.map_id] using (h.padded_reads hlen).killed_iff h.1 l

end Correct

/-! Enumeration of all words retains multiplicity even when steps coincide. -/

def words (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range d).flatMap fun i => (words d n).map (List.cons i)

def returns (d : ℕ) (T : Table) (t : ℕ) : ℕ :=
  ((words d (2*t)).map fun l => if killed T l then 1 else 0).sum

theorem words_prim : Primrec₂ words := by
  have h : Primrec₂ (fun d : ℕ => fun x : ℕ × List (List ℕ) =>
      (List.range d).flatMap fun i => x.2.map (List.cons i)) :=
    (list_flatMap (list_range.comp fst)
      (list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  refine (nat_rec (const [[]]) h).of_eq ?_
  intro d n
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,ih]

theorem returns_prim : Primrec (fun z : ℕ × Table × ℕ => returns z.1 z.2.1 z.2.2) := by
  have h : Primrec₂ (fun z : ℕ × Table × ℕ => fun l : List ℕ =>
      if killed z.2.1 l then (1 : ℕ) else 0) :=
    (Primrec.ite (Primrec.eq.comp (killed_prim.comp (fst.comp (snd.comp fst)) snd)
      (const true)) (const 1) (const 0)).to₂
  exact list_sum (list_map (words_prim.comp fst (nat_mul.comp (const 2) (snd.comp snd))) h)

theorem killed_computable : Computable₂ killed := killed_prim.to_comp

theorem returns_computable : Computable (fun z : ℕ × Table × ℕ => returns z.1 z.2.1 z.2.2) :=
  returns_prim.to_comp

private theorem flat_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem words_sum (d n : ℕ) (g : List ℕ → ℕ) :
    ((words d n).map g).sum =
    ∑ w : Fin n → Fin d, g ((List.ofFn w).map Fin.val) := by
  induction n generalizing g with
  | zero => simp [words]
  | succ n ih =>
    rw [words,flat_sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_map,ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv_apply,List.ofFn_succ]

open scoped Classical in
theorem Models.returns_eq {T : Table} {s : Fin d → Target q r} (h : Models T s) (t : ℕ) :
    returns d T t =
      ∑ w : Fin (2*t) → Fin d, if (List.ofFn fun j => s (w j)).prod = 1 then 1 else 0 := by
  rw [returns,words_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [h.killed_iff]
  rw [List.map_ofFn,Function.comp_def]

open scoped Classical in
theorem Models.returns_card {T : Table} {s : Fin d → Target q r} (h : Models T s) (t : ℕ) :
    returns d T t = (Finset.univ.filter
      (fun w : Fin (2*t) → Fin d => (List.ofFn fun j => s (w j)).prod = 1)).card := by
  rw [h.returns_eq,Finset.card_filter]

end Cayley.Effective
