import Search

noncomputable section
open scoped Classical
open Primrec
namespace Cayley.Effective.Backend
variable {T : Type} [Primcodable T] [Inhabited T] (D : Backend T)

omit [Inhabited T] in
theorem valid_prim : PrimrecPred D.valid := by
  have g : Primrec (fun y : Box T => y.2.1.1) := fst.comp (fst.comp snd)
  have ts : Primrec (fun y : Box T => y.2.2.2) := snd.comp (snd.comp snd)
  have w := fst.comp (snd.comp g)
  have m := snd.comp (snd.comp g)
  have p := fst.comp g
  have check (i : ℕ) {a : Box T → T} {j : Box T → ℕ × ℕ} (ha : Primrec a)
      (hj : Primrec j) : PrimrecPred (fun y => D.window (a y) y.2.1.1 i (j y)) :=
    (D.above_prim.comp (ha.pair ((nat_add.comp p (nat_mul.comp (const i) w)).pair
      (m.pair (fst.comp hj))))).and
    (D.below_prim.comp (ha.pair ((nat_add.comp p (nat_mul.comp (const (i+1)) w)).pair
      (m.pair (snd.comp hj)))))
  obtain ⟨e,_,c,d,a,u',v'⟩ := D.tables
  have lo : Primrec (fun y : Box T => y.1.1.1) := fst.comp (fst.comp fst)
  have hi : Primrec (fun y : Box T => y.1.1.2) := snd.comp (fst.comp fst)
  have i : Primrec (fun y : Box T => y.1.2.1) := fst.comp (snd.comp fst)
  have x : Primrec (u (T := T)) := fst.comp (snd.comp (fst.comp (snd.comp snd)))
  have y : Primrec (v (T := T)) := snd.comp (snd.comp (fst.comp (snd.comp snd)))
  unfold valid
  refine (nat_lt.comp (const 0) w).and ((nat_lt.comp (const 0) m).and ?_)
  refine (check 0 lo (fst.comp ts)).and ((check 100 hi (fst.comp (snd.comp ts))).and ?_)
  have z := snd.comp (snd.comp ts)
  refine (check 61 c (fst.comp z)).and ((check 45 d (fst.comp (snd.comp z))).and ?_)
  refine (check 28 a (snd.comp (snd.comp z))).and ?_
  refine (Primrec.eq.comp (D.kill_prim.comp e i) (D.kill_prim.comp lo i)).and ?_
  refine (Primrec.eq.comp (D.kill_prim.comp a x) (const 1)).and ?_
  refine (Primrec.eq.comp (D.kill_prim.comp u' x) (const 0)).and ?_
  exact (Primrec.eq.comp (D.kill_prim.comp d y) (const 1)).and
    (Primrec.eq.comp (D.kill_prim.comp v' y) (const 0))

def decode (T : Type) [Primcodable T] [Inhabited T] (k : ℕ) : Box T :=
  (unpack _ k.unpair.1,unpack _ k.unpair.2)

lemma decode_prim : Primrec (decode T) :=
  (unpack_prim.comp (fst.comp unpair)).pair (unpack_prim.comp (snd.comp unpair))

def prepare (s : ℕ) : Part ℕ :=
  (Nat.rfind (fun j => Part.some (decide (D.valid (decode T (Nat.pair s j)))))).map (Nat.pair s)

lemma prepare_partrec : Partrec D.prepare := by
  have h : Primrec₂ (fun s j => decide (D.valid (decode T (Nat.pair s j)))) :=
    ((D.valid_prim.comp decode_prim).decide.comp (Primrec₂.natPair.comp fst snd)).to₂
  exact (Partrec.rfind h.to_comp.partrec₂).map Primrec₂.natPair.to_comp

theorem prepared {s : ℕ} (h : ∃ y, D.valid (unpack (Input T) s,y)) :
    ∃ n ∈ D.prepare s, (decode T n).1 = unpack (Input T) s ∧ D.valid (decode T n) := by
  obtain ⟨y,hy⟩ := h
  let p := fun j => decide (D.valid (decode T (Nat.pair s j)))
  have good : p (Encodable.encode y) := by simp [p,decode,hy]
  obtain ⟨j,hj,_⟩ := Nat.rfind_min' good
  exact ⟨_,Part.mem_map _ hj,by simp [decode],of_decide_eq_true
    (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm⟩

def next (k : ℕ) :=
  let y := decode T k.unpair.1
  Encodable.encode (D.successor y (Coding.tag k.unpair.2.unpair.1 k.unpair.2.unpair.2))

omit [Inhabited T] in
lemma successor_prim (j : Coding.Row) : Primrec (fun y => D.successor y j) := by
  obtain ⟨_,h,c,d,a,u',v'⟩ := D.tables
  have lo : Primrec (fun y : Box T => y.1.1.1) := fst.comp (fst.comp fst)
  have i : Primrec (fun y : Box T => y.1.2.1) := fst.comp (snd.comp fst)
  have n : Primrec (fun y : Box T => y.1.2.2) := snd.comp (snd.comp fst)
  rcases j with _|(_|_)
  · exact (lo.pair (D.meet_prim.comp c u')).pair ((succ.comp i).pair n)
  · exact (a.pair (D.meet_prim.comp h v')).pair ((succ.comp i).pair (succ.comp n))
  · exact (d.pair h).pair ((succ.comp i).pair (succ.comp n))

theorem next_prim : Primrec D.next := by
  have y := (decode_prim (T := T)).comp (fst.comp unpair)
  have z := unpair.comp (snd.comp unpair)
  have r := Primrec.ite (Primrec.eq.comp (fst.comp z) (const 1))
    (Primrec.ite (Primrec.eq.comp (snd.comp z) (const 1))
      ((D.successor_prim (some true)).comp y) ((D.successor_prim (some false)).comp y))
    ((D.successor_prim none).comp y)
  apply (Primrec.encode.comp r).of_eq
  intro k
  simp only [next,Coding.tag]
  split_ifs <;> simp_all

def ask (g : Triple) : ℕ := Nat.pair (g.1 + 53 * g.2.1) g.2.2

theorem ask_prim : Primrec ask :=
  Primrec₂.natPair.comp (nat_add.comp fst (nat_mul.comp (const 53) (fst.comp snd))) (snd.comp snd)

def question (T : Type) [Primcodable T] [Inhabited T] (k : ℕ) :=
  ask (decode T k).2.1.1

theorem question_prim : Primrec (question T) :=
  ask_prim.comp (fst.comp (fst.comp (snd.comp (decode_prim (T := T)))))

end Cayley.Effective.Backend
