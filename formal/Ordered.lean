import Interval

/-! Simultaneous subdivision. The pivot depends on the two kernels only,
so trajectories for distinct targets can be compared at every depth. -/
noncomputable section
open scoped Classical
namespace Cayley.Criteria
variable {G I : Type} [Group G] [Fintype I] {μ : Walk G I}
variable {V : Subgroup G → Prop} (c : Criteria μ V)
include c

private theorem exists_cut (A B : Subgroup G) :
    ∃ C, V A → V B → A ≤ B → V C ∧ A ≤ C ∧ C ≤ B ∧
      2*μ.radius A + μ.radius B ≤ 3*μ.radius C ∧ 3*μ.radius C ≤ μ.radius A + 2*μ.radius B := by
  by_cases h : V A ∧ V B ∧ A ≤ B ∧ μ.radius A < μ.radius B
  · obtain ⟨C,v,u,w,l,r⟩ := c.middle h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨C,fun _ _ _ => ⟨v,u,w,l.le,r.le⟩⟩
  refine ⟨A,fun a b i => ⟨a,le_rfl,i,?_,?_⟩⟩
  · have ht : ¬ μ.radius A < μ.radius B := fun t => h ⟨a,b,i,t⟩
    linarith
  · linarith [μ.radius_mono i]

variable {x y : ℝ}
private def pivot (c : Criteria μ V) (A B : Subgroup G) :=
  (c.exists_cut A B).choose

private def bisect (c : Criteria μ V) (b : Bracket μ V x) : Bracket μ V x :=
  let spec := (c.exists_cut b.lo b.hi).choose_spec b.vlo b.vhi b.incl
  if h : x ≤ μ.radius (c.pivot b.lo b.hi) then
    ⟨_,_,b.vlo,spec.1,spec.2.1,b.left,h⟩
  else
    ⟨_,_,spec.1,b.vhi,spec.2.2.1,(lt_of_not_ge h).le,b.right⟩

private theorem shrink (b : Bracket μ V x) : b.Nested (c.bisect b) := by
  obtain ⟨_,u,w,l,r⟩ := (c.exists_cut b.lo b.hi).choose_spec b.vlo b.vhi b.incl
  unfold bisect
  dsimp only
  split
  · exact ⟨le_rfl,w,by simp only [Bracket.width]; linarith [μ.radius_mono b.incl]⟩
  · exact ⟨u,le_rfl,by simp only [Bracket.width]; linarith [μ.radius_mono b.incl]⟩

private def Before (b : Bracket μ V x) (d : Bracket μ V y) :=
  (b.lo = d.lo ∧ b.hi = d.hi) ∨ b.hi ≤ d.lo

private theorem preserve (b : Bracket μ V x) (d : Bracket μ V y) (h : x ≤ y)
    (hd : Before b d) : Before (c.bisect b) (c.bisect d) := by
  rcases hd with ⟨l,r⟩ | sep
  · have eq : c.pivot b.lo b.hi = c.pivot d.lo d.hi := by rw [l,r]
    unfold Before bisect
    dsimp only
    split <;> split
    · exact Or.inl ⟨l,eq⟩
    · exact Or.inr eq.le
    · rename_i hx hy
      exact (hx (h.trans (eq.symm ▸ hy))).elim
    · exact Or.inl ⟨eq,r⟩
  · exact Or.inr ((c.shrink b).2.1.trans (sep.trans (c.shrink d).1))

/-- A single nested family of normal kernels over the entire closed interval.
At the two endpoints the prescribed kernels themselves can be used. -/
theorem ordered {A B : Subgroup G} (ha : V A) (hb : V B) (hab : A ≤ B)
    (strict : μ.radius A < μ.radius B) :
    ∃ N : Set.Icc (μ.radius A) (μ.radius B) → Subgroup G, Monotone N ∧
      N ⟨_,le_rfl,strict.le⟩ = A ∧ N ⟨_,strict.le,le_rfl⟩ = B ∧
      ∀ x, (N x).Normal ∧ μ.radius (N x) = x.val := by
  let T := Set.Icc (μ.radius A) (μ.radius B)
  let b (x : T) : ℕ → Bracket μ V x.val :=
    Nat.rec ⟨A,B,ha,hb,hab,x.property.1,x.property.2⟩ (fun _ => c.bisect)
  have lim (x : T) := Bracket.limit (b x) (fun n => c.shrink (b x n))
  let M (x : T) := ⨆ i, (b x i).lo
  have am (x : T) : A ≤ M x := le_iSup (fun i => (b x i).lo) 0
  have mb (x : T) : M x ≤ B := (lim x).2.1 0
  have inc : Monotone M := by
    intro x y h
    have aux (i : ℕ) : Before (b x i) (b y i) := by
      induction i with
      | zero => exact Or.inl ⟨rfl,rfl⟩
      | succ i ih => exact c.preserve _ _ h ih
    apply iSup_mono
    intro i
    rcases aux i with ⟨l,_⟩|u
    · exact l.le
    · exact (b x i).incl.trans u
  let N (x : T) := if x.val = μ.radius A then A else if x.val = μ.radius B then B else M x
  refine ⟨N,?_,by simp [N],by simp [N,strict.ne'],?_⟩
  · intro x y h
    change x.val ≤ y.val at h
    simp only [N]
    split_ifs with l r s t u v <;>
      first | exact le_rfl | exact am _ | exact mb _ | exact hab | exact inc h |
        linarith! (config := { splitNe := true }) [x.property.1,y.property.2]
  · intro x
    simp only [N]
    split_ifs with l r
    · exact ⟨c.normal A ha,l.symm⟩
    · exact ⟨c.normal B hb,r.symm⟩
    · exact ⟨normal_union (lim x).1 (fun i => c.normal _ (b x i).vlo),(lim x).2.2⟩

end Cayley.Criteria
