import Search

/-!
# Soundness of finite certificates for the three possible successors

Each accepted ticket fixes an actual fork, including the bit tests, the
cut and the tables for each child. The finite quotients added to the upper
endpoints preserve the corresponding radii.
-/

noncomputable section
open scoped Classical
namespace Cayley.Effective
open Coding

variable {T G I : Type} [Primcodable T] [Group G] [Fintype I]
    {μ : Walk G I} {enum : ℕ → G} {R : T → Subgroup G → Prop} {D : Backend T}

private theorem radius_meet_finite (hs : μ.Symmetric) {A B : Subgroup G}
    (a : V A) (b : FiniteKernel B) : μ.radius (A ⊓ B) = μ.radius A := by
  obtain ⟨F,grp,fin,φ,rfl⟩ := b
  let := a.normal
  exact μ.finite_join φ hs _

private theorem inside (h : Sound D μ enum R)
    {a : T} {A : Subgroup G} {g : Triple} {i : ℕ} {t : ℕ × ℕ}
    (ha : R a A) (hm : 0 < g.2.2) (ok : D.window a g i t) :
    Grid.Inside g.1 g.2.1 g.2.2 i (μ.radius A) :=
  ⟨(h.above ha _ _ hm).mpr ⟨_,ok.1⟩,(h.below ha _ _ hm).mpr ⟨_,ok.2⟩⟩

private theorem at_one (h : Sound D μ enum R) {a : T} {A : Subgroup G} {i : ℕ}
    (ha : R a A) : D.kill a i = 1 ↔ enum i ∈ A := by
  rw [h.kill ha]
  simp [truth]

private theorem at_zero (h : Sound D μ enum R) {a : T} {A : Subgroup G} {i : ℕ}
    (ha : R a A) : D.kill a i = 0 ↔ enum i ∉ A := by
  rw [h.kill ha]
  simp [truth]

theorem Sound.certified (h : Sound D μ enum R) (hs : μ.Symmetric)
    {y : Box T} (ok : D.valid y) {b : Coding.Node μ}
    (l : R y.1.1.1 b.lo) (r : R y.1.1.2 b.hi) :
    ∃ f : b.Fork (enum y.1.2.1),
      f.u = enum (Backend.u y) ∧ f.v = enum (Backend.v y) ∧
      f.cut = Grid.cut y.2.1.1.1 y.2.1.1.2.1 y.2.1.1.2.2 ∧
      ∀ j, R (D.successor y j).1.1 (f.child j).lo ∧
        R (D.successor y j).1.2 (f.child j).hi := by
  obtain ⟨hw,hm,wl,wr,wC,wM,wA,test,tu,nu,tv,nv⟩ := ok
  obtain ⟨E,hE,lE,fE⟩ := h.fin l y.2.1.2.1
  let H := b.hi ⊓ E
  have hH : R (D.H y) H := h.meet r hE
  have lH : b.lo ≤ H := le_inf b.le lE
  obtain ⟨P,p,lp⟩ := h.sub l y.2.1.2.2.1
  let C := H ⊓ P
  have hC : R (D.C y) C := h.meet hH p
  have lC : b.lo ≤ C := le_inf lH lp
  obtain ⟨Q,q,lq⟩ := h.sub l y.2.1.2.2.2
  let M := C ⊓ Q
  have hM : R (D.M y) M := h.meet hC q
  have lM : b.lo ≤ M := le_inf lC lq
  obtain ⟨L,a,la⟩ := h.sub l y.2.2.1.1.1
  let A := M ⊓ L
  have hA : R (D.A y) A := h.meet hM a
  have lA : b.lo ≤ A := le_inf lM la
  obtain ⟨U,hU,lU,fU⟩ := h.fin l y.2.2.1.1.2.1
  obtain ⟨W,hW,lW,fW⟩ := h.fin hA y.2.2.1.1.2.2
  have uA := (at_one h hA).mp tu
  have vM := (at_one h hM).mp tv
  have uU := (at_zero h hU).mp nu
  have vW := (at_zero h hW).mp nv
  have eH : μ.radius H = μ.radius b.hi := radius_meet_finite hs b.b fE
  have eU := radius_meet_finite hs (h.virtual hC) fU
  have eW := (radius_meet_finite hs (h.virtual hH) fW).trans eH
  obtain ⟨rA,AM,mc,cc,cs,w₁,w₂,w₃⟩ := Grid.sound hw hm
    (inside h l hm wl) (inside h r hm wr) (inside h hA hm wA)
    (inside h hM hm wM) (inside h hC hm wC)
  let cut := Grid.cut y.2.1.1.1 y.2.1.1.2.1 y.2.1.1.2.2
  have rM := rA.trans AM
  have rC := rM.trans (mc.trans cc)
  have mS := (mc.trans cc).trans cs
  have mh : M ≤ H := inf_le_left.trans inf_le_left
  have ah : A ≤ H := inf_le_left.trans mh
  let child : Row → Node μ
    | none => ⟨b.lo,C ⊓ U,b.a,h.virtual (h.meet hC hU),le_inf lC lU,rC.trans_le eU.ge⟩
    | some false => ⟨A,H ⊓ W,h.virtual hA,h.virtual (h.meet hH hW),le_inf ah lW,
        (AM.trans mS).trans_le eW.ge⟩
    | some true => ⟨M,H,h.virtual hM,h.virtual hH,mh,mS.trans_le eH.ge⟩
  have bound : ∀ j, (child j).hi ≤ H
    | none => inf_le_left.trans inf_le_left
    | some false => inf_le_left
    | some true => le_rfl
  refine ⟨⟨enum (Backend.u y),enum (Backend.v y),child,?_,fun j => (bound j).trans inf_le_left,
    ?_,rfl,cut,?_,?_,?_⟩,rfl,rfl,rfl,?_⟩
  · rintro (_|(_|_))
    · exact le_rfl
    · exact lA
    · exact lM
  · rintro (_|(_|_)) <;> simp only [child,Node.width]
    · rwa [eU]
    · rwa [eW]
    · rwa [eH]
  · intro x hx
    constructor
    · intro hle
      exact ⟨hx.1,(hle.trans cc.le).trans eU.ge⟩
    · intro hlt
      rintro (_|_)
      · exact ⟨(AM.trans mc).trans hlt,hx.2.trans eW.ge⟩
      · exact ⟨mc.trans hlt,hx.2.trans eH.ge⟩
  · rintro (_|(_|_)) N lo hi
    · have ne : enum (Backend.u y) ∉ N := fun m => uU (hi m).2
      simp [Coding.read,ne]
    · have ne : enum (Backend.v y) ∉ N := fun m => vW (hi m).2
      simp [Coding.read,lo uA,ne]
    · simp [Coding.read,lo uA.1,lo vM]
  · intro hg
    have ne : enum y.1.2.1 ∉ E := by
      intro e
      exact hg ((at_one h l).mp (test.symm.trans ((at_one h hE).mpr e)))
    obtain ⟨F,grp,fin,φ,eq⟩ := fE
    refine ⟨F,grp,fin,φ,fun j => (bound j).trans (inf_le_right.trans eq.le),?_⟩
    exact fun e => ne (eq.ge (show enum y.1.2.1 ∈ φ.ker from e))
  · rintro (_|(_|_))
    · exact ⟨l,h.meet hC hU⟩
    · exact ⟨hA,h.meet hH hW⟩
    · exact ⟨hM,hH⟩

end Cayley.Effective
