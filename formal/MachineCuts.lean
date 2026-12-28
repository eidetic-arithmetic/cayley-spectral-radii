import Cuts
import MachineWords

/-!
# Primitive recursive tests for strict rational cuts

A single finite table determines both the number of returning words and
a uniform length bound, without any rank or reducedness promise. Semantic
correctness only needs that the table models the projected steps.
-/

namespace Cayley.Effective

open Primrec

def lengthBound (T : Table) (d : ℕ) : ℕ :=
  ((List.range d).map fun i =>
    ((List.range T.1).map fun j => (cell T i j).2.length).sum).sum

def lower (T : Table) (d a b t : ℕ) : Prop :=
  0 < t ∧ (d*a)^(2*t) < returns d T t * b^(2*t)

def upper (T : Table) (d a b t : ℕ) : Prop :=
  0 < t ∧ T.1.factorial * (lengthBound T d * t + 1)^(3*T.1) *
    returns d T t * b^(2*t) < (d*a)^(2*t)

section Primitive

variable {X : Type} [Primcodable X] {T : X → Table} {d a b t : X → ℕ}

theorem lengthBound_prim (hT : Primrec T) (hd : Primrec d) :
    Primrec (fun x => lengthBound (T x) (d x)) := by
  have h : Primrec₂ (fun x : X => fun i : ℕ =>
      ((List.range (T x).1).map fun j => (cell (T x) i j).2.length).sum) :=
    (list_sum (list_map (list_range.comp (fst.comp (hT.comp fst)))
      (list_length.comp (snd.comp (cell_prim (hT.comp (fst.comp fst)) (snd.comp fst) snd))).to₂)).to₂
  exact list_sum (list_map (list_range.comp hd) h)

theorem factorial_prim : Primrec Nat.factorial := by
  have h : Primrec₂ (fun i a : ℕ => (i+1)*a) :=
    (nat_mul.comp (nat_add.comp fst (const 1)) snd).to₂
  apply (nat_rec₁ 1 h).of_eq
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.factorial_succ, ← ih]

theorem power_prim : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem lower_prim (hT : Primrec T) (hd : Primrec d) (ha : Primrec a)
    (hb : Primrec b) (ht : Primrec t) :
    PrimrecPred (fun x => lower (T x) (d x) (a x) (b x) (t x)) := by
  have h := nat_mul.comp (const 2) ht
  exact (nat_lt.comp (const 0) ht).and (nat_lt.comp
    (power_prim.comp (nat_mul.comp hd ha) h)
    (nat_mul.comp (returns_prim.comp (hd.pair (hT.pair ht))) (power_prim.comp hb h)))

theorem upper_prim (hT : Primrec T) (hd : Primrec d) (ha : Primrec a)
    (hb : Primrec b) (ht : Primrec t) :
    PrimrecPred (fun x => upper (T x) (d x) (a x) (b x) (t x)) := by
  have h := nat_mul.comp (const 2) ht
  have loss := nat_mul.comp (factorial_prim.comp (fst.comp hT))
    (power_prim.comp (nat_add.comp (nat_mul.comp (lengthBound_prim hT hd) ht) (const 1))
      (nat_mul.comp (const 3) (fst.comp hT)))
  exact (nat_lt.comp (const 0) ht).and (nat_lt.comp
    (nat_mul.comp (nat_mul.comp loss (returns_prim.comp (hd.pair (hT.pair ht))))
      (power_prim.comp hb h)) (power_prim.comp (nat_mul.comp hd ha) h))

end Primitive

variable {q r d : ℕ} {T : Table}

private theorem raw_length (l : Letters) (g : FreeGroup (Fin r))
    (e : FreeGroup.mk l = FreeGroup.map Fin.val g) : g.toWord.length ≤ l.length := by
  by_cases! h : IsEmpty (Fin r)
  · rw [Subsingleton.elim g 1, FreeGroup.toWord_one]
    exact Nat.zero_le _
  · let inv := Function.invFun (@Fin.val r)
    have he := congrArg (FreeGroup.map inv) e
    rw [FreeGroup.map.comp, FreeGroup.map.mk, show inv ∘ Fin.val = id from
      Function.invFun_comp Fin.val_injective, FreeGroup.map.id] at he
    rw [← he]
    exact FreeGroup.norm_mk_le.trans (by simp)

private lemma sum_upper (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons n l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Nat.le_add_right _ _
    · exact (ih hi).trans (Nat.le_add_left _ _)

theorem Models.length_le {s : Fin d → Target q r} (h : Models T s)
    (i : Fin d) (j : Fin q) : ((s i).label j).toWord.length ≤ lengthBound T d := by
  refine (raw_length _ _ (h.2 i j).2).trans ?_
  unfold lengthBound
  refine le_trans ?_ (sum_upper _ _ i.val (List.mem_range.mpr i.isLt))
  exact sum_upper _ (fun k => (cell T i k).2.length) j.val
    (List.mem_range.mpr (by rw [h.1]; exact j.isLt))

theorem Models.count {s : Fin d → Target q r} (h : Models T s) (t : ℕ) :
    returns d T t = Cuts.returns s t := by
  classical
  rw [h.returns_card, Cuts.returns]
  simp only [Cuts.identity_iff]


section Agreement

variable {G : Type} [Group G] {π : G →* Target q r} {f : Fin d → G}
    (hd : 2 ≤ Fintype.card (Fin d)) (a b : ℕ)

theorem Models.lower_iff (h : Models T (π ∘ f)) (hb : 0 < b) :
    (a:ℝ) / b < (Tree.walk f hd).radius π.ker ↔ ∃ t, lower T d a b t := by
  rw [Cuts.lower π f hd a b hb]
  simp only [lower,h.count,Fintype.card_fin]

theorem Models.upper_iff (h : Models T (π ∘ f)) (hs : (Tree.walk f hd).Symmetric)
    (hq : 0 < q) (hb : 0 < b) :
    (Tree.walk f hd).radius π.ker < (a:ℝ) / b ↔ ∃ t, upper T d a b t := by
  rw [Cuts.upper π f hd a b hs hq (lengthBound T d) h.length_le hb]
  simp only [upper,h.count,Fintype.card_fin,h.1]

end Agreement


instance (T : Table) (d a b t : ℕ) : Decidable (lower T d a b t) := by
  unfold lower
  infer_instance

instance (T : Table) (d a b t : ℕ) : Decidable (upper T d a b t) := by
  unfold upper
  infer_instance

abbrev Query := Table × ℕ × ℕ × ℕ

def lowerSearch (z : Query) : Part ℕ :=
  Nat.rfindOpt fun t => if lower z.1 z.2.1 z.2.2.1 z.2.2.2 t then some t else none

def upperSearch (z : Query) : Part ℕ :=
  Nat.rfindOpt fun t => if upper z.1 z.2.1 z.2.2.1 z.2.2.2 t then some t else none

theorem lowerSearch_partrec : Partrec lowerSearch := by
  apply Partrec.rfindOpt
  exact (Primrec.ite (lower_prim (fst.comp fst) (fst.comp (snd.comp fst))
    (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst))) snd)
    (option_some.comp snd) (const none)).to_comp.to₂

theorem upperSearch_partrec : Partrec upperSearch := by
  apply Partrec.rfindOpt
  exact (Primrec.ite (upper_prim (fst.comp fst) (fst.comp (snd.comp fst))
    (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst))) snd)
    (option_some.comp snd) (const none)).to_comp.to₂

variable {G : Type} [Group G] {π : G →* Target q r} {f : Fin d → G}
    (hd : 2 ≤ Fintype.card (Fin d)) (a b : ℕ)

theorem Models.lower_dom (h : Models T (π ∘ f)) (hb : 0 < b) :
    (lowerSearch (T,d,a,b)).Dom ↔ (a:ℝ) / b < (Tree.walk f hd).radius π.ker := by
  rw [h.lower_iff hd a b hb, lowerSearch, Nat.rfindOpt_dom]
  refine exists_congr fun t => ?_
  by_cases he : lower T d a b t <;> simp [he]

theorem Models.upper_dom (h : Models T (π ∘ f)) (hs : (Tree.walk f hd).Symmetric)
    (hq : 0 < q) (hb : 0 < b) :
    (upperSearch (T,d,a,b)).Dom ↔ (Tree.walk f hd).radius π.ker < (a:ℝ) / b := by
  rw [h.upper_iff hd a b hs hq hb, upperSearch, Nat.rfindOpt_dom]
  refine exists_congr fun t => ?_
  by_cases he : upper T d a b t <;> simp [he]

end Cayley.Effective
