import Search

/-!
# Existence of a successful finite ticket

The protected upper endpoint has the original upper radius. Three cuts
on nested intervals then yield the new kernels in descending order.
The two strict increases provide distinct word tests. All five rational
windows are certified on exactly the tables used for the new kernels.
-/

namespace Cayley.Effective

variable {T G I : Type} [Primcodable T] [Group G] [Fintype I]
  {μ : Walk G I} {enum : ℕ → G} {R : T → Subgroup G → Prop} {D : Backend T}

private theorem Sound.times (h : Sound D μ enum R) {a : T} {A : Subgroup G}
    (ra : R a A) {p w m i : ℕ} (hm : 0 < m) (hi : Grid.Inside p w m i (μ.radius A)) :
    ∃ t, D.window a (p,w,m) i t := by
  obtain ⟨x,hx⟩ := (h.above ra (p+i*w) m hm).mp hi.1
  obtain ⟨y,hy⟩ := (h.below ra (p+(i+1)*w) m hm).mp hi.2
  exact ⟨(x,y),hx,hy⟩

private theorem Sound.fresh (h : Sound D μ enum R) (cover : Function.Surjective enum)
    {a b : T} {A B : Subgroup G} (ra : R a A) (rb : R b B)
    (le : A ≤ B) (gap : μ.radius A < μ.radius B) :
    ∃ i j, D.kill b i = 1 ∧ D.kill (D.fin a j) i = 0 := by
  have ex : ∃ g : G, g ∈ B ∧ g ∉ A := by
    by_contra! ne
    have e : A = B := le_antisymm le (fun _ hg => ne _ hg)
    exact gap.ne (congrArg μ.radius e)
  obtain ⟨g,hB,hA⟩ := ex
  obtain ⟨i,rfl⟩ := cover g
  obtain ⟨j,P,rp,_,_,det⟩ := h.detect ra (enum i)
  refine ⟨i,j,?_,?_⟩
  · simp [h.kill rb, Coding.truth,hB]
  · simp [h.kill rp, Coding.truth,det hA]

theorem Sound.complete (h : Sound D μ enum R) (hs : μ.Symmetric)
    (cover : Function.Surjective enum) {s : Input T} {b : Coding.Node μ}
    (l : R s.1.1 b.lo) (r : R s.1.2 b.hi) (pos : 0 < μ.radius b.lo) :
    ∃ t, D.valid (s,t) := by
  obtain ⟨p,w,m,hw,hm,hl,hr⟩ := Grid.choose pos b.gap
  obtain ⟨left,wa,am,wm,mc₁,mc₂,wc,right⟩ := Grid.preselect hw hm hl hr
  obtain ⟨e,E,re,le,fin,keep⟩ := h.detect l (enum s.2.1)
  have eq : μ.radius (b.hi ⊓ E) = μ.radius b.hi := by
    have := b.b.normal
    obtain ⟨F,grp,hf,π,hπ⟩ := fin
    rw [hπ]
    exact μ.finite_join π hs _
  have same : D.kill (D.fin s.1.1 e) s.2.1 = D.kill s.1.1 s.2.1 := by
    rw [h.kill re,h.kill l]
    have iff : enum s.2.1 ∈ E ↔ enum s.2.1 ∈ b.lo :=
      ⟨fun hx => by_contra fun hn => keep hn hx, fun hx => le hx⟩
    rw [iff]
  have rh := h.meet r re
  have lH := le_inf b.le le
  obtain ⟨c,P,rp,lp,c₁,c₂⟩ := h.cut l (h.virtual rh) lH
    (by linarith : μ.radius b.lo ≤ Grid.point p w m 61) wc (right.le.trans eq.ge)
  have rc := h.meet rh rp
  have lC := le_inf lH lp
  obtain ⟨k,Q,rq,lq,m₁,m₂⟩ := h.cut l (h.virtual rc) lC
    (by linarith : μ.radius b.lo ≤ Grid.point p w m 45) wm
    ((mc₁.trans mc₂).trans c₁).le
  have rm := h.meet rc rq
  have lM := le_inf lC lq
  obtain ⟨a,X,rx,lx,a₁,a₂⟩ := h.cut l (h.virtual rm) lM left.le wa (am.trans m₁).le
  have ra := h.meet rm rx
  obtain ⟨u,i,ua,ui⟩ := h.fresh cover l ra (le_inf lM lx) (left.trans a₁)
  obtain ⟨v,j,vm,vj⟩ := h.fresh cover ra rm inf_le_left ((a₂.trans am).trans m₁)
  obtain ⟨t₀,h₀⟩ := h.times l hm hl
  obtain ⟨t₁,h₁⟩ := h.times r hm hr
  obtain ⟨t₂,h₂⟩ := h.times rc hm (show Grid.Inside p w m 61 _ from ⟨c₁,c₂⟩)
  obtain ⟨t₃,h₃⟩ := h.times rm hm (show Grid.Inside p w m 45 _ from ⟨m₁,m₂⟩)
  obtain ⟨t₄,h₄⟩ := h.times ra hm (show Grid.Inside p w m 28 _ from ⟨a₁,a₂⟩)
  exact ⟨(((p,w,m),(e,c,k)), ((a,i,j),u,v), t₀,t₁,t₂,t₃,t₄),
    hw,hm,h₀,h₁,h₂,h₃,h₄,same,ua,ui,vm,vj⟩

end Cayley.Effective
