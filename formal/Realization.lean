import SearchProgram
import Certified
import Complete
import MachineSemantic
import CodeMarking

/-! Effective realization with no algorithmic hypothesis on the
presentation of the starting group. Only finite starting tables are fixed. -/
noncomputable section
open scoped Classical Computability
open Primrec
namespace Cayley.Effective
open Coding
open Backend
variable {T G I : Type} [Primcodable T] [Inhabited T] [Group G] [Fintype I]
    {μ : Walk G I} {enum : ℕ → G} {R : T → Subgroup G → Prop} {D : Backend T}
    {x : ℝ} {z : Stream}

def Ready (R : T → Subgroup G → Prop) (s i j : ℕ) (b : Node μ) : Prop :=
  let a := unpack (Input T) s
  R a.1.1 b.lo ∧ R a.1.2 b.hi ∧ a.2.1 = i ∧ a.2.2 = j ∧ 0 < μ.radius b.lo

omit [Inhabited T] in
lemma first_prim : Primrec (Backend.u (T := T)) :=
  fst.comp (snd.comp (fst.comp (snd.comp snd)))

omit [Inhabited T] in
lemma second_prim : Primrec (Backend.v (T := T)) :=
  snd.comp (snd.comp (fst.comp (snd.comp snd)))

def Sound.program (h : Sound D μ enum R) (hs : μ.Symmetric)
    (cover : Function.Surjective enum) (hz : cutOracle x z) : Program μ enum x z where
  valid := Ready R
  prepare := D.prepare
  prep := D.prepare_partrec
  src k := D.kill (decode T k).1.1.1 (decode T k).1.2.1
  count k := (decode T k).1.2.2
  first k := Backend.u (decode T k)
  second k := Backend.v (decode T k)
  move := D.next
  side k := truth (((question T k).unpair.1 : ℝ) / (question T k).unpair.2 < x)
  src_ok := (D.kill_prim.comp (fst.comp (fst.comp (fst.comp decode_prim)))
    (fst.comp (snd.comp (fst.comp decode_prim)))).to_comp
  count_ok := (snd.comp (snd.comp (fst.comp decode_prim))).to_comp
  first_ok := ((first_prim (T := T)).comp decode_prim).to_comp
  second_ok := ((second_prim (T := T)).comp decode_prim).to_comp
  move_ok := D.next_prim.to_comp
  side_ok := Rel.comp hz (Rel.ordinary (question_prim (T := T)).to_comp)
  step := by
    intro s i j b state
    obtain ⟨l,r,ei,ej,pos⟩ := state
    obtain ⟨t,ht,eq,hv⟩ := D.prepared (h.complete hs cover (b := b) l r pos)
    let y := decode T t
    change y.1 = _ at eq
    rw [← eq] at l r ei ej
    subst i j
    obtain ⟨f,fu,fv,fc,child⟩ := h.certified hs hv (b := b) l r
    refine ⟨t,ht,f,h.kill l _,rfl,fu.symm,fv.symm,?_,fun a =>
      Encodable.encode (D.successor y a),?_,?_⟩
    · rw [fc]
      simp only [question,Backend.ask,Nat.unpair_pair,Grid.cut_eq,Grid.point]
    · intro a b
      simp only [Backend.next,Coding.triple,Nat.unpair_pair]
      rfl
    · intro a
      simp only [Ready,unpack_encode]
      refine ⟨(child a).1,(child a).2,rfl,rfl,?_⟩
      exact pos.trans_le (μ.radius_mono (f.inc a))

theorem Sound.realize (h : Sound D μ enum R) (hs : μ.Symmetric)
    (cover : Function.Surjective enum) (b : Node μ) (hx : b.Holds x)
    (pos : 0 < μ.radius b.lo) (hz : cutOracle x z) :
    ∃ (N : Subgroup G) (_ : N.Normal), b.lo ≤ N ∧ N ≤ b.hi ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) ∧ total (word enum N) ≡ᵀ total (bit z) := by
  obtain ⟨l,hl⟩ := h.present _ b.a
  obtain ⟨r,hr⟩ := h.present _ b.b
  let a : Input T := ((l,r),0,0)
  have e : Ready R (Encodable.encode a) 0 0 b := by
    simp only [Ready,unpack_encode]
    exact ⟨hl,hr,rfl,rfl,pos⟩
  exact (h.program hs cover hz).exact_degree b e hs cover hx

end Cayley.Effective

namespace Cayley.Coding

theorem strict : StrictRealization := by
  intro G _ d f hd cover hs A B ha hb hab x z hz pos hl hr
  obtain ⟨D,R,sound⟩ := Effective.backend f hd hs
  exact sound.realize hs cover ⟨A,B,ha,hb,hab,hl.trans_le hr⟩ ⟨hl,hr⟩ pos hz

end Cayley.Coding
