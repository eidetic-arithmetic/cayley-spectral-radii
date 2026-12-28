import Coding
import Mathlib.Computability.TuringDegree

/-! Reductions between word membership and the stream.
The effective data at a finite stage are specified by a code interface below. -/
noncomputable section
open scoped Classical Computability
namespace Cayley.Coding

abbrev total (f : ℕ → ℕ) : ℕ →. ℕ := fun i => Part.some (f i)
def Rel (o f : ℕ → ℕ) := Nat.RecursiveIn {total o} (total f)

namespace Rel
variable {o f g : ℕ → ℕ}

theorem of_eq (h : Rel o f) (e : ∀ i, f i = g i) : Rel o g :=
  funext e ▸ h

theorem oracle : Rel o o := Nat.RecursiveIn.oracle _ (by simp)
theorem ordinary (h : Computable f) : Rel o f :=
  RecursiveIn.iff_nat.mp h.partrec.recursiveIn

theorem prim (h : Nat.Primrec f) : Rel o f := h.recursiveIn

theorem comp (h : Rel o f) (k : Rel o g) : Rel o (fun i => f (g i)) :=
  (Nat.RecursiveIn.comp h k).of_eq_tot (fun i => by simp [total])

theorem pair (h : Rel o f) (k : Rel o g) : Rel o (fun i => Nat.pair (f i) (g i)) :=
  (Nat.RecursiveIn.pair h k).of_eq_tot (fun i => by simp [total,Seq.seq])

theorem add (h : Rel o f) (k : Rel o g) : Rel o (fun i => f i + g i) :=
  ((prim Nat.Primrec.add).comp (h.pair k)).of_eq (by simp)

theorem sub (h : Rel o f) (k : Rel o g) : Rel o (fun i => f i - g i) :=
  ((prim Nat.Primrec.sub).comp (h.pair k)).of_eq (by simp)

/-- Total deterministic iteration via relative primitive recursion. -/
theorem trajectory (h : Rel o f) (e : ∀ i, f (g i) = g (i+1)) : Rel o g := by
  have j : Rel o (fun n => f (Nat.unpair (Nat.unpair n).2).2) :=
    h.comp ((prim .right).comp (prim .right))
  have u := (Nat.RecursiveIn.prec (O := {total o})
    (Nat.Primrec.const (g 0)).recursiveIn (show Nat.RecursiveIn _ _ from j)).comp
      (Nat.Primrec.zero.pair Nat.Primrec.id).recursiveIn
  apply u.of_eq_tot
  intro i
  simp [total]
  induction i with
  | zero => simp
  | succ i ih =>
    exact Part.mem_bind (g := fun j => Part.some (f j)) ih (by simp [e])

theorem search (h : Rel o f) (ex : ∀ j, ∃ i, f (Nat.pair j i) = 0) :
    ∃ pick, Rel o pick ∧ ∀ j, f (Nat.pair j (pick j)) = 0 := by
  let pick j := Nat.find (ex j)
  refine ⟨pick,?_,fun j => Nat.find_spec (ex j)⟩
  apply (Nat.RecursiveIn.rfind h).of_eq_tot
  intro j
  apply Nat.mem_rfind.mpr
  constructor
  · simp [total,pick,Nat.find_spec (ex j)]
  · intro m hm
    have ne : f (Nat.pair j m) ≠ 0 := Nat.find_min (ex j) hm
    simp [total,ne]

theorem partial_trajectory {p : ℕ →. ℕ} (hp : Partrec p) (h : Rel o f)
    (e : ∀ i, g (i+1) ∈ p (f (g i))) : Rel o g := by
  have j : Rel o (fun n => f (Nat.unpair (Nat.unpair n).2).2) :=
    h.comp ((prim .right).comp (prim .right))
  have k := (RecursiveIn.iff_nat.mp hp.recursiveIn).comp
    (show Nat.RecursiveIn {total o} _ from j)
  have u := (Nat.RecursiveIn.prec (O := {total o})
    (Nat.Primrec.const (g 0)).recursiveIn k).comp
      (Nat.Primrec.zero.pair Nat.Primrec.id).recursiveIn
  apply u.of_eq_tot
  intro i
  simp [total]
  induction i with
  | zero => simp
  | succ i ih =>
    exact Part.mem_bind (g := fun j => Part.some (f j) >>= p) ih (Part.mem_bind (g := p) (f := Part.some (f (g i))) (by simp) (e i))

end Rel


variable {G I : Type} [Group G] [Fintype I] {μ : Walk G I}
variable (F : Schedule μ) (enum : ℕ → G) (start : Node μ) (x : ℝ) (z : Stream)

def bit (z : Stream) (i : ℕ) := (z i).toNat
def truth (P : Prop) : ℕ := if P then 1 else 0
def word (N : Subgroup G) (i : ℕ) := truth (enum i ∈ N)
def tag (a b : ℕ) : Row := if a = 1 then some (decide (b = 1)) else none
def triple (s u v : ℕ) := Nat.pair s (Nat.pair u v)

def forkAt (i : ℕ) := F (run F enum start x z i).1 (enum i)

/-- Data to be implemented by a finite presentation of each stage.
The code may carry the complete finite history. Only the rational comparison
may consult z. The stage sequence itself has no computability assumption. -/
structure Code where
  stage : ℕ → ℕ
  src : ℕ → ℕ
  count : ℕ → ℕ
  first : ℕ → ℕ
  second : ℕ → ℕ
  move : ℕ →. ℕ
  side : ℕ → ℕ
  src_ok : Computable src
  count_ok : Computable count
  first_ok : Computable first
  second_ok : Computable second
  move_ok : Partrec move
  side_ok : Rel (bit z) side
  low : ∀ i, src (stage i) = truth (enum i ∈ (run F enum start x z i).1.lo)
  used : ∀ i, count (stage i) = (run F enum start x z i).2
  u : ∀ i, enum (first (stage i)) = (forkAt F enum start x z i).u
  v : ∀ i, enum (second (stage i)) = (forkAt F enum start x z i).v
  compare : ∀ i, side (stage i) = truth ((forkAt F enum start x z i).cut < x)
  transition : ∀ i a b, tag a b = row F enum start x z i →
    stage (i+1) ∈ move (triple (stage i) a b)

namespace Code
variable {F enum start x z}
variable (C : Code F enum start x z)
include C

theorem forward (h : start.Holds x) :
    Rel (bit z) (word enum (limit F enum start x z)) := by
  have hs : Rel (bit z) C.stage := by
    apply Rel.partial_trajectory C.move_ok ((Rel.prim Nat.Primrec.id).pair
      (C.side_ok.pair (Rel.oracle.comp (Rel.ordinary C.count_ok))))
    intro i
    apply C.transition
    rw [C.compare,C.used]
    unfold tag truth forkAt row selectRow bit
    split
    · rename_i hlt
      simp [not_le.mpr hlt]
    · rename_i he
      simp [le_of_not_gt he]
  refine ((Rel.ordinary C.src_ok).comp hs).of_eq fun i => ?_
  rw [C.low,word,decide_at_stage F enum start x z h]

local notation "W" => word enum (limit F enum start x z)

theorem observations (h : start.Holds x) (i : ℕ) :
    tag (W (C.first (C.stage i))) (W (C.second (C.stage i))) = row F enum start x z i := by
  rw [word,word,C.u,C.v,← certify F enum start x z h i]
  have te (p : Prop) : truth p = 1 ↔ p := by by_cases e : p <;> simp [truth,e]
  simp only [forkAt,tag,read,te]

theorem backward (h : start.Holds x) : Rel W (bit z) := by
  have hs : Rel W C.stage := by
    have a : Rel W (fun s => W (C.first s)) := Rel.oracle.comp (Rel.ordinary C.first_ok)
    have b : Rel W (fun s => W (C.second s)) := Rel.oracle.comp (Rel.ordinary C.second_ok)
    apply Rel.partial_trajectory C.move_ok ((Rel.prim Nat.Primrec.id).pair (a.pair b))
    intro i
    exact C.transition _ _ _ (C.observations h i)
  let A (i : ℕ) := W (C.first (C.stage i))
  let B (i : ℕ) := W (C.second (C.stage i))
  let n (i : ℕ) := C.count (C.stage i)
  have ha : Rel W A := Rel.oracle.comp ((Rel.ordinary C.first_ok).comp hs)
  have hb : Rel W B := Rel.oracle.comp ((Rel.ordinary C.second_ok).comp hs)
  have hn : Rel W n := (Rel.ordinary C.count_ok).comp hs
  let cmp (j i : ℕ) := (j - n i) + (n i - j) + (1 - A i)
  have test (j i : ℕ) : cmp j i = 0 ↔ n i = j ∧ A i = 1 := by
    have le : A i ≤ 1 := by unfold A word truth; split <;> simp
    unfold cmp
    omega
  have ht : Rel W (fun p => cmp p.unpair.1 p.unpair.2) := by
    have fst : Rel W (fun p => p.unpair.1) := Rel.prim .left
    have snd : Rel W (fun p => p.unpair.2) := Rel.prim .right
    exact ((fst.sub (hn.comp snd)).add ((hn.comp snd).sub fst)).add
      ((Rel.prim (.const 1)).sub (ha.comp snd))
  obtain ⟨pick,hp,found⟩ := ht.search (by
    intro j
    obtain ⟨i,hi,e⟩ := consumes F enum start x z h j
    have r : tag (A i) (B i) = some (z j) := (C.observations h i).trans e
    have a : A i = 1 := by unfold tag at r; split at r <;> first | assumption | contradiction
    exact ⟨i,by simpa only [Nat.unpair_pair] using (test j i).mpr ⟨(C.used i).trans hi,a⟩⟩)
  apply (hb.comp hp).of_eq
  intro j
  have he := found j
  simp only [Nat.unpair_pair] at he
  obtain ⟨cnt,yes⟩ := (test j _).mp he
  have obs : tag (A (pick j)) (B (pick j)) = row F enum start x z (pick j) :=
    C.observations h _
  have e : (run F enum start x z (pick j)).2 = j := (C.used _).symm.trans cnt
  rw [tag,ite_eq_left yes,row,selectRow,e] at obs
  have le : B (pick j) ≤ 1 := by unfold B word truth; split <;> simp
  unfold bit
  split at obs
  · contradiction
  · rw [← Option.some.inj obs]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with e|e <;> simp [e]

/-- Mathlib's Turing equivalence, assuming the finite stage operations
and rational-comparison oracle in Code. -/
theorem degree (h : start.Holds x) :
    total (word enum (limit F enum start x z)) ≡ᵀ total (bit z) :=
  ⟨RecursiveIn.iff_nat.mpr (C.forward h), RecursiveIn.iff_nat.mpr (C.backward h)⟩

end Code
end Cayley.Coding
