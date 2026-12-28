import Returns

/-! Subdivision on the lattice of kernels of a fixed group.
Every lower kernel is a subgroup of the original source. -/
noncomputable section
open Filter
open scoped Classical
namespace Cayley
variable {G I : Type} [Group G] [Fintype I] {μ : Walk G I}
variable {V : Subgroup G → Prop}

/-- The structural and analytic inputs to subdivision. The list is selected
at the lower kernel A before the upper kernel is specified. -/
structure Criteria (μ : Walk G I) (V : Subgroup G → Prop) : Prop where
  normal : ∀ A, V A → A.Normal
  meet : ∀ A B, V A → V B → V (A ⊓ B)
  detect : ∀ A, V A → ∀ g : G, g ∉ A →
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F),
      A ≤ φ.ker ∧ φ g ≠ 1 ∧ V φ.ker ∧ μ.radius φ.ker = 1
  mesh : ∀ A B, V A → V B → μ.radius A - μ.radius (A ⊓ B) ≤ 1 - μ.radius B
  lists : ∀ A, V A → ∀ ε : ℝ, 0 < ε → ∃ l : List (Subgroup G),
    (∀ P ∈ l, V P ∧ A ≤ P ∧ 1 - μ.radius P < ε) ∧
      μ.radius (l.foldl (· ⊓ ·) ⊤) < μ.radius A + ε

namespace Criteria
variable (c : Criteria μ V)

private theorem fold_le (l : List (Subgroup G)) {B D : Subgroup G} (h : B ≤ D) :
    l.foldl (· ⊓ ·) B ≤ l.foldl (· ⊓ ·) D := by
  induction l generalizing B D with
  | nil => exact h
  | cons P l ih => exact ih (inf_le_inf h le_rfl)

include c
theorem cross {A B : Subgroup G} (hb : V B) (hab : A ≤ B)
    {ε t : ℝ} (l : List (Subgroup G)) (hl : ∀ P ∈ l, V P ∧ A ≤ P ∧ 1 - μ.radius P < ε)
    (ht : t ≤ μ.radius B) (he : μ.radius (l.foldl (· ⊓ ·) B) < t) :
    ∃ C, V C ∧ A ≤ C ∧ C ≤ B ∧ t - ε < μ.radius C ∧ μ.radius C < t := by
  induction l generalizing B with
  | nil => exact (not_lt_of_ge ht he).elim
  | cons P l ih =>
    obtain ⟨hp,ap,small⟩ := hl P (by simp)
    have hd := c.meet B P hb hp
    have ad := le_inf hab ap
    by_cases hc : μ.radius (B ⊓ P) < t
    · exact ⟨_,hd,ad,inf_le_left,by linarith [c.mesh _ _ hb hp],hc⟩
    · obtain ⟨C,v,u,w,r⟩ := ih hd ad (fun Q hq => hl Q (List.mem_cons_of_mem _ hq))
        (le_of_not_gt hc) he
      exact ⟨C,v,u,w.trans inf_le_left,r⟩

theorem middle {A B : Subgroup G} (ha : V A) (hb : V B)
    (hab : A ≤ B) (h : μ.radius A < μ.radius B) :
    ∃ C, V C ∧ A ≤ C ∧ C ≤ B ∧
      2*μ.radius A + μ.radius B < 3*μ.radius C ∧ 3*μ.radius C < μ.radius A + 2*μ.radius B := by
  obtain ⟨l,hl,he⟩ := c.lists A ha ((μ.radius B - μ.radius A)/7) (by linarith)
  have hle := μ.radius_mono (fold_le l (le_top : B ≤ ⊤))
  obtain ⟨C,v,u,w,r,s⟩ := c.cross hb hab (t := (μ.radius A + μ.radius B)/2)
      l hl (by linarith) (by linarith)
  exact ⟨C,v,u,w,by linarith,by linarith⟩

/-- Reserve a new finite image without changing the upper radius. -/
theorem reserve {A B : Subgroup G} (ha : V A) (hb : V B) (hab : A ≤ B) (g : G) :
    ∃ D, V D ∧ A ≤ D ∧ D ≤ B ∧ μ.radius D = μ.radius B ∧
    (g ∉ A → ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F),
      D ≤ φ.ker ∧ φ g ≠ 1) := by
  by_cases hg : g ∈ A
  · exact ⟨B,hb,hab,le_rfl,rfl,fun h => (h hg).elim⟩
  obtain ⟨F,u,f,φ,k,q,v,r⟩ := c.detect A ha g hg
  exact ⟨_,c.meet _ _ hb v,le_inf hab k,inf_le_left,
    le_antisymm (μ.radius_mono inf_le_left) (by linarith [c.mesh _ _ hb v]),
    fun _ => ⟨F,u,f,φ,inf_le_right,q⟩⟩

end Criteria

structure Bracket (μ : Walk G I) (V : Subgroup G → Prop) (x : ℝ) where
  lo : Subgroup G
  hi : Subgroup G
  vlo : V lo
  vhi : V hi
  incl : lo ≤ hi
  left : μ.radius lo ≤ x
  right : x ≤ μ.radius hi

namespace Bracket
variable {x : ℝ}

def width (b : Bracket μ V x) := μ.radius b.hi - μ.radius b.lo

def Nested (b d : Bracket μ V x) : Prop :=
  b.lo ≤ d.lo ∧ d.hi ≤ b.hi ∧ d.width ≤ (3/4) * b.width

def Protected (b d : Bracket μ V x) (g : G) : Prop :=
  g ∉ b.lo → ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F),
    d.hi ≤ φ.ker ∧ φ g ≠ 1

theorem advance (b : Bracket μ V x) (c : Criteria μ V) (g : G) :
    ∃ d, b.Nested d ∧ b.Protected d g := by
  obtain ⟨D,v,u,w,r,q⟩ := c.reserve b.vlo b.vhi b.incl g
  have l := b.left
  have t := b.right
  by_cases h : μ.radius b.lo < μ.radius D
  · obtain ⟨C,v',u',w',l',r'⟩ := c.middle b.vlo v u h
    by_cases hx : x ≤ μ.radius C
    · refine ⟨⟨_,_,b.vlo,v',u',l,hx⟩, ⟨le_rfl,w'.trans w,?_⟩,?_⟩
      · simp only [width]; linarith
      · intro hg
        obtain ⟨F,i,j,φ,k,a⟩ := q hg
        exact ⟨F,i,j,φ,w'.trans k,a⟩
    · refine ⟨⟨_,_,v',v,w',(not_le.mp hx).le,by linarith⟩, ⟨u',w,?_⟩,q⟩
      simp only [width]; linarith
  · refine ⟨⟨_,_,b.vlo,v,u,l,by linarith⟩, ⟨le_rfl,w,?_⟩,q⟩
    simp only [width]; linarith

theorem limit (b : ℕ → Bracket μ V x) (h : ∀ n, (b n).Nested (b (n+1))) :
    Monotone (fun i => (b i).lo) ∧
    (∀ n, (⨆ i, (b i).lo) ≤ (b n).hi) ∧
    μ.radius (⨆ i, (b i).lo) = x := by
  have inc : Monotone (fun i => (b i).lo) := monotone_nat_of_le_succ fun n => (h n).1
  have dec : Antitone (fun i => (b i).hi) := antitone_nat_of_succ_le fun n => (h n).2.1
  refine ⟨inc,fun n => iSup_le fun i => ?_,?_⟩
  · rcases le_total i n with hi|hi
    · exact (inc hi).trans (b n).incl
    · exact (b i).incl.trans (dec hi)
  apply le_antisymm
  · rw [μ.directed_radius inc]
    exact ciSup_le fun i => (b i).left
  have hw : ∀ n, (b n).width ≤ (3/4:ℝ)^n * (b 0).width := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (h n).2.2.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).mul_const (b 0).width).const_sub x
  rw [zero_mul,sub_zero] at ht
  apply le_of_tendsto ht
  exact Eventually.of_forall fun i => by
    have hm := μ.radius_mono (le_iSup (fun j => (b j).lo) i)
    have hi := hw i
    unfold width at hi ⊢
    linarith [(b i).right]

end Bracket

/-- All real targets, endpoints included. No effectiveness assumption.
The chain for one target remembers one new finite quotient at each step. -/
theorem Criteria.residual_interval (c : Criteria μ V) (enum : ℕ → G)
    (cover : Function.Surjective enum) {A B : Subgroup G} (ha : V A) (hb : V B)
    (hab : A ≤ B) {x : ℝ} (hl : μ.radius A ≤ x) (hr : x ≤ μ.radius B) :
    ∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) := by
  let b₀ : Bracket μ V x := ⟨A,B,ha,hb,hab,hl,hr⟩
  let step (n : ℕ) (b : Bracket μ V x) := (b.advance c (enum n)).choose
  let b : ℕ → Bracket μ V x := Nat.rec b₀ step
  have hs : ∀ n, (b n).Nested (b (n+1)) ∧ (b n).Protected (b (n+1)) (enum n) :=
    fun n => ((b n).advance c (enum n)).choose_spec
  obtain ⟨inc,bd,eq⟩ := Bracket.limit b (fun n => (hs n).1)
  have hn := normal_union inc (fun i => c.normal _ (b i).vlo)
  refine ⟨_,hn,le_iSup (fun i => (b i).lo) 0,bd 0,eq,?_⟩
  apply rf_of_separation
  intro g hg
  obtain ⟨n,rfl⟩ := cover g
  have h : enum n ∉ (b n).lo := fun t => hg (le_iSup (fun i => (b i).lo) n t)
  obtain ⟨F,i,j,φ,k,u⟩ := (hs n).2 h
  exact ⟨F,i,j,φ,(bd (n+1)).trans k,u⟩

end Cayley
