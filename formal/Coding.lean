import Relative

/-! Protected three-way subdivision and the stream it encodes.
Selections in this file are mathematical choices. -/
noncomputable section
open scoped Classical
namespace Cayley
variable {G I : Type} [Group G] [Fintype I] {μ : Walk G I}

theorem Criteria.slice (c : Criteria μ V) {A B : Subgroup G}
    (ha : V A) (hb : V B) (hab : A ≤ B) {s t : ℝ}
    (hl : μ.radius A ≤ s) (hu : s < t) (ht : t ≤ μ.radius B) :
    ∃ C, V C ∧ A ≤ C ∧ C ≤ B ∧ s < μ.radius C ∧ μ.radius C < t := by
  obtain ⟨l,h,e⟩ := c.lists A ha (t-s) (by linarith)
  have le (L : List (Subgroup G)) {U W : Subgroup G} (h : U ≤ W) :
      L.foldl (· ⊓ ·) U ≤ L.foldl (· ⊓ ·) W := by
    induction L generalizing U W with
    | nil => exact h
    | cons _ _ ih => exact ih (inf_le_inf h le_rfl)
  have r := μ.radius_mono (le l (le_top : B ≤ ⊤))
  obtain ⟨C,a,b,d,j,k⟩ := c.cross hb hab l h ht (by linarith)
  exact ⟨C,a,b,d,by linarith,k⟩

namespace Coding
abbrev Row := Option Bool
def read (u v : G) (N : Subgroup G) : Row :=
  if u ∈ N then some (decide (v ∈ N)) else none

structure Node (μ : Walk G I) where
  lo : Subgroup G
  hi : Subgroup G
  a : V lo
  b : V hi
  le : lo ≤ hi
  gap : μ.radius lo < μ.radius hi

namespace Node
def Holds (b : Node μ) (x : ℝ) := μ.radius b.lo < x ∧ x ≤ μ.radius b.hi
def width (b : Node μ) := μ.radius b.hi - μ.radius b.lo

structure Fork (b : Node μ) (g : G) where
  u : G
  v : G
  child : Row → Node μ
  inc : ∀ j, b.lo ≤ (child j).lo
  dec : ∀ j, (child j).hi ≤ b.hi
  shrink : ∀ j, (child j).width ≤ 3/4 * b.width
  stay : (child none).lo = b.lo
  cut : ℚ
  overlap : ∀ x, b.Holds x → (x ≤ cut → (child none).Holds x) ∧
    (cut < x → ∀ z, (child (some z)).Holds x)
  decode : ∀ j (N : Subgroup G), (child j).lo ≤ N → N ≤ (child j).hi → read u v N = j
  safe : g ∉ b.lo → ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F),
    (∀ j, (child j).hi ≤ φ.ker) ∧ φ g ≠ 1

private theorem probe {A B : Subgroup G} (h : A ≤ B) (r : μ.radius A < μ.radius B) :
    ∃ g, g ∈ B ∧ g ∉ A := by
  by_contra! e
  have : B ≤ A := fun _ hx => e _ hx
  exact r.ne (congrArg μ.radius (le_antisymm h this))

private theorem saved {g : G} {D : Subgroup G}
    (h : ∃ (F : Type) (_ : Group F) (_ : Finite F) (φ : G →* F),
      D ≤ φ.ker ∧ φ g ≠ 1) : g ∉ D := by
  obtain ⟨_,_,_,φ,l,r⟩ := h
  exact fun m => r (l m)

theorem fork_exists (b : Node μ) (c : Criteria μ V) (g : G) : Nonempty (Fork b g) := by
  let r := μ.radius b.lo
  let s := μ.radius b.hi
  have h : r < s := b.gap
  obtain ⟨B,bB,lB,uB,eq,safe⟩ := c.reserve b.a b.b b.le g
  change μ.radius B = s at eq
  obtain ⟨C,bC,lC,uC,rC,sC⟩ := c.slice b.a bB lB
    (s := (5*r + 7*s)/12) (t := (r + 2*s)/3) (by change r ≤ _; linarith)
    (by linarith) (by linarith)
  obtain ⟨D,bD,lD,uD,rD,sD⟩ := c.slice b.a bC lC
    (s := (7*r + 5*s)/12) (t := (r+s)/2) (by change r ≤ _; linarith)
    (by linarith) (by linarith)
  obtain ⟨A,bA,lA,uA,rA,sA⟩ := c.slice b.a bD lD
    (s := (3*r+s)/4) (t := (2*r+s)/3) (by change r ≤ _; linarith)
    (by linarith) (by linarith)
  obtain ⟨u,ua,ul⟩ := probe lA (μ := μ) (by change r < _; linarith)
  obtain ⟨v,vd,va⟩ := probe uA (μ := μ) (by linarith)
  obtain ⟨U,hU,lU,uU,eU,dU⟩ := c.reserve b.a bC lC u
  obtain ⟨W,hW,lW,uW,eW,dW⟩ := c.reserve bA bB (uA.trans (uD.trans uC)) v
  let child : Row → Node μ
    | none => ⟨_,_,b.a,hU,lU,by change r < _; linarith⟩
    | some false => ⟨_,_,bA,hW,lW,by linarith⟩
    | some true => ⟨_,_,bD,bB,uD.trans uC,by linarith⟩
  have upper : ∀ j, (child j).hi ≤ B
    | none => uU.trans uC
    | some false => uW
    | some true => le_rfl
  obtain ⟨cut,hd,hc⟩ := exists_rat_btwn (show μ.radius D < μ.radius C by linarith)
  refine ⟨⟨u,v,child,?_,fun j => (upper j).trans uB,?_,rfl,cut,?_,?_,?_⟩⟩
  · rintro (_|(_|_))
    · exact le_rfl
    · exact lA
    · exact lD
  · rintro (_|(_|_)) <;> simp only [child,width] <;> unfold r s at * <;> linarith
  · intro x hx
    change r < x ∧ x ≤ s at hx
    constructor
    · intro hx'
      exact ⟨hx.1,show x ≤ μ.radius U by linarith⟩
    intro hx'
    rintro (_|_) <;> simp only [child,Holds] <;> constructor <;> linarith
  · rintro (_|(_|_)) N l m
    · have : u ∉ N := fun hu => saved (dU ul) (m hu)
      simp [read,this]
    · have : v ∉ N := fun hv => saved (dW va) (m hv)
      simp [read,this,l ua]
    · simp [read,l (uA ua),l vd]
  · intro hg
    obtain ⟨F,i,j,φ,k,q⟩ := safe hg
    exact ⟨F,i,j,φ,fun a => (upper a).trans k,q⟩

end Node

abbrev Schedule (μ : Walk G I) := ∀ (b : Node μ) (g : G), b.Fork g

def schedule (hs : μ.Symmetric) : Schedule μ :=
  fun b g => Classical.choice (b.fork_exists (criteria μ hs) g)

abbrev State (μ : Walk G I) := Node μ × ℕ
abbrev Stream := ℕ → Bool

def consume (i : ℕ) (j : Row) := if j.isSome then i+1 else i

variable (F : Schedule μ) (enum : ℕ → G) (start : Node μ) (x : ℝ) (z : Stream)

def selectRow (i : ℕ) (s : State μ) : Row :=
  if x ≤ (F s.1 (enum i)).cut then none else some (z s.2)

def nextState (i : ℕ) (s : State μ) (j : Row) : State μ :=
  ⟨(F s.1 (enum i)).child j,consume s.2 j⟩

def run : ℕ → State μ :=
  Nat.rec (start,0) fun i s => nextState F enum i s (selectRow F enum x z i s)

def row (i : ℕ) := selectRow F enum x z i (run F enum start x z i)

def limit := ⨆ i, (run F enum start x z i).1.lo

def replay (N : Subgroup G) : ℕ → State μ :=
  Nat.rec (start,0) fun i s =>
    let f := F s.1 (enum i)
    nextState F enum i s (read f.u f.v N)

theorem run_holds (h : start.Holds x) (i : ℕ) : (run F enum start x z i).1.Holds x := by
  induction i with
  | zero => exact h
  | succ i ih =>
    let s := run F enum start x z i
    let f := F s.1 (enum i)
    change (f.child (selectRow F enum x z i s)).Holds x
    unfold selectRow
    split
    · exact (f.overlap x ih).1 (by assumption)
    · rename_i fail
      exact (f.overlap x ih).2 (lt_of_not_ge fail) _

theorem bounds (h : start.Holds x) :
    Monotone (fun i => (run F enum start x z i).1.lo) ∧
    (∀ n, limit F enum start x z ≤ (run F enum start x z n).1.hi) ∧
    μ.radius (limit F enum start x z) = x := by
  let b (i : ℕ) : Bracket μ V x :=
    let s := (run F enum start x z i).1
    let he := run_holds F enum start x z h i
    ⟨s.lo,s.hi,s.a,s.b,s.le,he.1.le,he.2⟩
  apply Bracket.limit b
  intro i
  let f := F (run F enum start x z i).1 (enum i)
  let j := row F enum start x z i
  exact ⟨f.inc j,f.dec j,f.shrink j⟩

theorem certify (h : start.Holds x) (i : ℕ) :
    let f := F (run F enum start x z i).1 (enum i)
    read f.u f.v (limit F enum start x z) = row F enum start x z i :=
  (F _ _).decode _ _ (le_iSup (fun n => (run F enum start x z n).1.lo) (i+1))
    ((bounds F enum start x z h).2.1 (i+1))

theorem replay_run (h : start.Holds x) (i : ℕ) :
    replay F enum start (limit F enum start x z) i = run F enum start x z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let s := replay F enum start (limit F enum start x z) i
    let f := F s.1 (enum i)
    change nextState F enum i s (read f.u f.v (limit F enum start x z)) = _
    unfold f s
    rw [ih,certify F enum start x z h]
    rfl

theorem protected_step (i : ℕ) (h : enum i ∉ (run F enum start x z i).1.lo) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (φ : G →* L),
      (run F enum start x z (i+1)).1.hi ≤ φ.ker ∧ φ (enum i) ≠ 1 := by
  obtain ⟨L,a,b,φ,u,v⟩ := (F _ _).safe h
  exact ⟨L,a,b,φ,u (row F enum start x z i),v⟩

theorem decide_at_stage (h : start.Holds x) (i : ℕ) :
    enum i ∈ limit F enum start x z ↔ enum i ∈ (run F enum start x z i).1.lo := by
  refine ⟨fun hi => ?_,fun hi => le_iSup (fun j => (run F enum start x z j).1.lo) i hi⟩
  by_contra fail
  obtain ⟨_,_,_,φ,u,v⟩ := protected_step F enum start x z i fail
  exact v (u ((bounds F enum start x z h).2.1 (i+1) hi))

/-- A constant lower kernel on a tail would give the wrong limiting radius. -/
theorem next_bit (h : start.Holds x) (n : ℕ) :
    ∃ m, (run F enum start x z m).2 = (run F enum start x z n).2 ∧
      row F enum start x z m = some (z (run F enum start x z n).2) := by
  let s := run F enum start x z
  by_contra! fail
  have fixed (m : ℕ) (hm : n ≤ m) : (s m).1.lo = (s n).1.lo ∧ (s m).2 = (s n).2 := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ m _ ih =>
      have j : row F enum start x z m = none := by
        unfold row selectRow
        split
        · rfl
        · rename_i he
          apply (fail m ih.2 ?_).elim
          simp only [row,selectRow,ite_eq_right he]
          exact congrArg (fun i => some (z i)) ih.2
      change ((F (s m).1 (enum m)).child (row F enum start x z m)).lo = _ ∧
        consume (s m).2 (row F enum start x z m) = _
      rw [j,Node.Fork.stay]
      exact ih
  obtain ⟨inc,_,eq⟩ := bounds F enum start x z h
  have le : limit F enum start x z ≤ (s n).1.lo := by
    apply iSup_le
    intro i
    rcases le_total i n with l | r
    · exact inc l
    · exact (fixed i r).1.le
  exact (run_holds F enum start x z h n).1.not_ge (eq.ge.trans (μ.radius_mono le))

theorem consumes (h : start.Holds x) (j : ℕ) :
    ∃ i, (run F enum start x z i).2 = j ∧ row F enum start x z i = some (z j) := by
  induction j with
  | zero => exact next_bit F enum start x z h 0
  | succ j ih =>
    obtain ⟨i,hi,hj⟩ := ih
    have e : (run F enum start x z (i+1)).2 = j + 1 := by
      change consume (run F enum start x z i).2 (row F enum start x z i) = _
      rw [hi,hj]; rfl
    simpa only [e] using next_bit F enum start x z h (i+1)

def output (N : Subgroup G) (i : ℕ) :=
  let s := replay F enum start N i
  let f := F s.1 (enum i)
  (s.2, read f.u f.v N)

/-- Decoding uses only the next word probes and the deterministic schedule.
The target radius and input stream are absent from the decoder. -/
theorem decode_bit (h : start.Holds x) (j : ℕ) (u : Bool) :
    (∃ i, output F enum start (limit F enum start x z) i = (j,some u)) ↔ z j = u := by
  have eq (i : ℕ) : output F enum start (limit F enum start x z) i =
      ((run F enum start x z i).2,row F enum start x z i) := by
    unfold output
    rw [replay_run F enum start x z h]
    exact congrArg (Prod.mk _) (certify F enum start x z h i)
  simp only [eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,rfl,hu⟩
    unfold row selectRow at hu
    split at hu
    · contradiction
    · exact Option.some.inj hu
  · rintro rfl
    exact consumes F enum start x z h j

theorem injective (h : start.Holds x) : Function.Injective (limit F enum start x) := by
  intro y z e
  funext j
  have h' := (decode_bit F enum start x y h j (y j)).mpr rfl
  rw [e] at h'
  exact ((decode_bit F enum start x z h j _).mp h').symm

theorem realization (cover : Function.Surjective enum) (h : start.Holds x) :
    let N := limit F enum start x z
    ∃ _ : N.Normal, start.lo ≤ N ∧ N ≤ start.hi ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) := by
  obtain ⟨inc,bd,eq⟩ := bounds F enum start x z h
  have hn : (limit F enum start x z).Normal := normal_union inc (fun i => (run F enum start x z i).1.a.normal)
  refine ⟨hn,le_iSup (fun j => (run F enum start x z j).1.lo) 0,bd 0,eq,?_⟩
  apply rf_of_separation
  intro g hg
  obtain ⟨i,rfl⟩ := cover g
  obtain ⟨L,a,b,φ,k,q⟩ := protected_step F enum start x z i
    (mt (decide_at_stage F enum start x z h i).mpr hg)
  exact ⟨L,a,b,φ,(bd (i+1)).trans k,q⟩

end Coding

theorem many_kernels [Countable G] (hs : μ.Symmetric) {A B : Subgroup G}
    (a : V A) (b : V B) (ab : A ≤ B) {x : ℝ} (hl : μ.radius A < x) (hr : x ≤ μ.radius B) :
    ∃ N : (ℕ → Bool) → Subgroup G, Function.Injective N ∧ ∀ z,
      ∃ _ : (N z).Normal, A ≤ N z ∧ N z ≤ B ∧ μ.radius (N z) = x ∧
      Group.ResiduallyFinite (G ⧸ N z) := by
  obtain ⟨enum,cover⟩ := exists_surjective_nat G
  let start : Coding.Node μ := ⟨A,B,a,b,ab,hl.trans_le hr⟩
  exact ⟨_, Coding.injective (Coding.schedule hs) enum start x ⟨hl,hr⟩,
    fun z => Coding.realization _ _ _ _ z cover ⟨hl,hr⟩⟩

end Cayley
