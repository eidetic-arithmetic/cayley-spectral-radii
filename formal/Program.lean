import Oracle

/-! Passage from a partial recursive search for local certificates to
a single oracle code for the entire path. Nothing needs to halt on
an invalid description of an arrow. -/
noncomputable section
open scoped Classical Computability
namespace Cayley.Coding
open Node
variable {G I : Type} [Group G] [Fintype I] {μ : Walk G I}
variable {enum : ℕ → G} {x : ℝ} {z : Stream}

def choice {b : Node μ} {g : G} (f : b.Fork g) (x : ℝ) (z : Stream) (j : ℕ) : Row :=
  if x ≤ f.cut then none else some (z j)

structure Program (μ : Walk G I) (enum : ℕ → G) (x : ℝ) (z : Stream) where
  valid : ℕ → ℕ → ℕ → Node μ → Prop
  prepare : ℕ →. ℕ
  prep : Partrec prepare
  src : ℕ → ℕ
  count : ℕ → ℕ
  first : ℕ → ℕ
  second : ℕ → ℕ
  move : ℕ → ℕ
  side : ℕ → ℕ
  src_ok : Computable src
  count_ok : Computable count
  first_ok : Computable first
  second_ok : Computable second
  move_ok : Computable move
  side_ok : Rel (bit z) side
  step : ∀ {s i j b}, valid s i j b →
    ∃ t ∈ prepare s, ∃ f : b.Fork (enum i),
      src t = truth (enum i ∈ b.lo) ∧ count t = j ∧ enum (first t) = f.u ∧
      enum (second t) = f.v ∧ side t = truth (f.cut < x) ∧
      ∃ next : Row → ℕ, (∀ a b, move (triple t a b) = next (tag a b)) ∧
        ∀ r, valid (next r) (i+1) (consume j r) (f.child r)

namespace Program
variable (P : Program μ enum x z)

structure Frame (i : ℕ) where
  s : ℕ
  j : ℕ
  b : Node μ
  valid : P.valid s i j b

variable {P} {i : ℕ}
def Frame.code (a : P.Frame i) := (P.step a.valid).choose
def Frame.fork (a : P.Frame i) := (P.step a.valid).choose_spec.2.choose
theorem Frame.ok (a : P.Frame i) :
    P.src a.code = truth (enum i ∈ a.b.lo) ∧ P.count a.code = a.j ∧
    enum (P.first a.code) = a.fork.u ∧ enum (P.second a.code) = a.fork.v ∧
    P.side a.code = truth (a.fork.cut < x) ∧
    ∃ next : Row → ℕ, (∀ m n, P.move (triple a.code m n) = next (tag m n)) ∧
      ∀ r, P.valid (next r) (i+1) (consume a.j r) (a.fork.child r) := (P.step a.valid).choose_spec.2.choose_spec
def Frame.r (a : P.Frame i) := choice a.fork x z a.j
def Frame.next (a : P.Frame i) : P.Frame (i+1) :=
  let h := a.ok.2.2.2.2.2
  ⟨h.choose a.r,consume a.j a.r,a.fork.child a.r,h.choose_spec.2 a.r⟩

variable (P) (b : Node μ) {s : ℕ} (h : P.valid s 0 0 b)
def path (h : P.valid s 0 0 b) : (n : ℕ) → P.Frame n :=
  Nat.rec ⟨s,0,b,h⟩ (fun _ a => a.next)

include h in
theorem different : Function.Injective (fun n => (P.path b h n).b) := by
  have ant : StrictAnti (fun n => (P.path b h n).b.width) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    let a := P.path b h i
    apply lt_of_le_of_lt (a.fork.shrink a.r)
    change 3/4 * a.b.width < a.b.width
    unfold Node.width
    linarith [a.b.gap]
  exact fun _ _ e => ant.injective (congrArg Node.width e)

def along (hs : μ.Symmetric) (h : P.valid s 0 0 b) : Schedule μ :=
  fun a g => if e : ∃ i, (P.path b h i).b = a ∧ enum i = g then
    cast (congrArg₂ (fun a g => Node.Fork (μ := μ) a g) e.choose_spec.1 e.choose_spec.2)
      (P.path b h e.choose).fork
  else schedule hs a g

variable (hs : μ.Symmetric)
include h hs

theorem along_path (n : ℕ) :
    P.along b hs h (P.path b h n).b (enum n) = (P.path b h n).fork := by
  unfold along
  split
  · rename_i e
    have d : e.choose = n := P.different b h e.choose_spec.1
    exact eq_of_heq ((cast_heq _ _).trans (by
      generalize e.choose = i at d ⊢
      subst i
      rfl))
  · rename_i e
    exact (e ⟨n,rfl,rfl⟩).elim

theorem trace_eq (n : ℕ) :
    run (P.along b hs h) enum b x z n = ((P.path b h n).b,(P.path b h n).j) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let F := P.along b hs h
    let a := run F enum b x z i
    change nextState F enum i a (selectRow F enum x z i a) = _
    unfold a F
    rw [ih]
    simp only [nextState,selectRow,P.along_path b h hs]
    rfl

def compile (hs : μ.Symmetric) (h : P.valid s 0 0 b) :
    Code (P.along b hs h) enum b x z where
  stage i := (P.path b h i).code
  src := P.src
  count := P.count
  first := P.first
  second := P.second
  move := fun n => P.prepare (P.move n)
  side := P.side
  src_ok := P.src_ok
  count_ok := P.count_ok
  first_ok := P.first_ok
  second_ok := P.second_ok
  move_ok := P.prep.comp P.move_ok
  side_ok := P.side_ok
  low i := by rw [P.trace_eq b h hs]; exact (P.path b h i).ok.1
  used i := by rw [P.trace_eq b h hs]; exact (P.path b h i).ok.2.1
  u i := by
    unfold forkAt; rw [P.trace_eq b h hs]; rw [P.along_path b h hs]
    exact (P.path b h i).ok.2.2.1
  v i := by
    unfold forkAt; rw [P.trace_eq b h hs]; rw [P.along_path b h hs]
    exact (P.path b h i).ok.2.2.2.1
  compare i := by
    unfold forkAt; rw [P.trace_eq b h hs]; rw [P.along_path b h hs]
    exact (P.path b h i).ok.2.2.2.2.1
  transition i m n e := by
    let a := P.path b h i
    have t := a.ok.2.2.2.2.2
    unfold row selectRow at e; rw [P.trace_eq b h hs] at e; rw [P.along_path b h hs] at e
    rw [t.choose_spec.1 m n,e]
    exact (P.step (P.path b h (i+1)).valid).choose_spec.1

theorem exact_degree (cover : Function.Surjective enum) (hx : b.Holds x) :
    ∃ (N : Subgroup G) (_ : N.Normal), b.lo ≤ N ∧ N ≤ b.hi ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) ∧ total (word enum N) ≡ᵀ total (bit z) := by
  let F := P.along b hs h
  obtain ⟨hn,l,u,e,r⟩ := realization F enum b x z cover hx
  exact ⟨_,hn,l,u,e,r,(P.compile b hs h).degree hx⟩

end Program
end Cayley.Coding
