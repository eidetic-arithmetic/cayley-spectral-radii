import Backend

/-! Exhaustive finite searches for one stage of the coding construction.
Each certificate supplies comparison times and finite detectors. -/
noncomputable section
open scoped Classical
open Primrec
namespace Cayley.Effective
variable {T : Type} [Primcodable T] [Inhabited T]

abbrev Input (T : Type) := (T × T) × ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ
abbrev Times := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
abbrev Ticket := (Triple × Triple) × (Triple × ℕ × ℕ) × Times
abbrev Box (T : Type) := Input T × Ticket

def unpack (T : Type) [Primcodable T] [Inhabited T] (n : ℕ) :=
  (Encodable.decode (α := T) n).getD default

theorem unpack_prim : Primrec (unpack T) :=
  option_getD.comp Primrec.decode (const _)

@[simp] theorem unpack_encode (a : T) : unpack T (Encodable.encode a) = a := by
  simp [unpack]

namespace Backend
variable (D : Backend T)

def E (y : Box T) := D.fin y.1.1.1 y.2.1.2.1
def H (y : Box T) := D.meet y.1.1.2 (D.E y)
def C (y : Box T) := D.meet (D.H y) (D.sub y.1.1.1 y.2.1.2.2.1)
def M (y : Box T) := D.meet (D.C y) (D.sub y.1.1.1 y.2.1.2.2.2)
def A (y : Box T) := D.meet (D.M y) (D.sub y.1.1.1 y.2.2.1.1.1)
def U (y : Box T) := D.fin y.1.1.1 y.2.2.1.1.2.1
def W (y : Box T) := D.fin (D.A y) y.2.2.1.1.2.2
def u (y : Box T) := y.2.2.1.2.1
def v (y : Box T) := y.2.2.1.2.2
def window (a : T) (g : Triple) (i : ℕ) (t : ℕ × ℕ) : Prop :=
  D.above a (g.1 + i * g.2.1) g.2.2 t.1 ∧
  D.below a (g.1 + (i+1) * g.2.1) g.2.2 t.2

def valid (y : Box T) : Prop :=
  0 < y.2.1.1.2.1 ∧ 0 < y.2.1.1.2.2 ∧
  D.window y.1.1.1 y.2.1.1 0 y.2.2.2.1 ∧
  D.window y.1.1.2 y.2.1.1 100 y.2.2.2.2.1 ∧
  D.window (D.C y) y.2.1.1 61 y.2.2.2.2.2.1 ∧
  D.window (D.M y) y.2.1.1 45 y.2.2.2.2.2.2.1 ∧
  D.window (D.A y) y.2.1.1 28 y.2.2.2.2.2.2.2 ∧
  D.kill (D.E y) y.1.2.1 = D.kill y.1.1.1 y.1.2.1 ∧
  D.kill (D.A y) (u y) = 1 ∧ D.kill (D.U y) (u y) = 0 ∧
  D.kill (D.M y) (v y) = 1 ∧ D.kill (D.W y) (v y) = 0

def successor (y : Box T) (j : Coding.Row) : Input T :=
  let l := y.1.1.1
  let pair := match j with
    | none => (l, D.meet (D.C y) (D.U y))
    | some false => (D.A y, D.meet (D.H y) (D.W y))
    | some true => (D.M y, D.H y)
  (pair,y.1.2.1+1,Coding.consume y.1.2.2 j)

omit [Inhabited T] in
theorem tables :
    Primrec D.E ∧ Primrec D.H ∧ Primrec D.C ∧ Primrec D.M ∧
    Primrec D.A ∧ Primrec D.U ∧ Primrec D.W := by
  have l : Primrec (fun y : Box T => y.1.1.1) := fst.comp (fst.comp fst)
  have e : Primrec D.E := D.fin_prim.comp l (fst.comp (snd.comp (fst.comp snd)))
  have h : Primrec D.H := D.meet_prim.comp (snd.comp (fst.comp fst)) e
  have b : Primrec (fun y : Box T => y.2.1.2.2) := snd.comp (snd.comp (fst.comp snd))
  have c : Primrec D.C := D.meet_prim.comp h (D.sub_prim.comp l (fst.comp b))
  have m : Primrec D.M := D.meet_prim.comp c (D.sub_prim.comp l (snd.comp b))
  have t : Primrec (fun y : Box T => y.2.2.1.1) := fst.comp (fst.comp (snd.comp snd))
  have a : Primrec D.A := D.meet_prim.comp m (D.sub_prim.comp l (fst.comp t))
  exact ⟨e,h,c,m,a,D.fin_prim.comp l (fst.comp (snd.comp t)),
    D.fin_prim.comp a (snd.comp (snd.comp t))⟩
