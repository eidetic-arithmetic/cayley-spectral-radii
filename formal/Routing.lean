import Prefix
import Wreath
import Product

/-!
# Simultaneous routing of one class through a labelled wreath product

States consist of a tag and a prefix residue. Tags are constant within each
long block and change on the connecting letters. Interior connector tags can
be chosen fresh. Only residues at starts of connectors need to be recorded.
In particular, interior intersections of two different block paths are allowed.
-/

namespace Cayley.Routing

open Prefix

section Paths

variable {r n : ℕ} [NeZero r] {T D J : Type*} [Group D] [Group J]

def letter (w : Words r n) (i : ℕ) : Letter r := w.val[i]?.getD default

lemma letter_eq (w : Words r n) {i : ℕ} (h : i < n) :
    letter w i = w.val[i]'(by rw [w.property.1]; exact h) := by
  simp [letter, List.getElem?_eq_getElem (show i < w.val.length by rwa [w.property.1])]

def flip (a : Letter r) : Letter r := (a.1,!a.2)

omit [NeZero r] in
@[simp] lemma flip_flip (a : Letter r) : flip (flip a) = a := by simp [flip]

lemma no_backtrack (w : Words r n) {i : ℕ} (h : i + 1 < n) :
    flip (letter w i) ≠ letter w (i+1) := by
  have hi : i + 1 < w.val.length := by rwa [w.property.1]
  have chain : (letter w i).1 = (letter w (i+1)).1 →
      (letter w i).2 = (letter w (i+1)).2 := by
    rw [letter_eq w (by omega : i < n), letter_eq w h]
    exact List.isChain_iff_getElem.mp w.property.2 i hi
  intro e
  have s : (letter w i).2 = (letter w (i+1)).2 := chain (show (flip (letter w i)).1 = (letter w (i+1)).1 from congrArg Prod.fst e)
  have ne : (!(letter w i).2) = (letter w (i+1)).2 := congrArg Prod.snd e
  rw [← s] at ne
  simp at ne

def Flight (w : Words r n) (p q : ℕ) (a : Letter r) : Prop :=
  (p < n ∧ q = p + 1 ∧ letter w p = a) ∨
  (q < n ∧ p = q + 1 ∧ flip (letter w q) = a)

variable {w z : Words r n} {i j p q : ℕ} {a : Letter r}

lemma Flight.symm (h : Flight w p q a) : Flight w q p (flip a) := by
  rcases h with ⟨ht, hp, rfl⟩ | ⟨ht, hp, rfl⟩
  · exact .inr ⟨ht, hp, rfl⟩
  · exact .inl ⟨ht, hp, (flip_flip _).symm⟩

lemma Flight.le (h : Flight w p q a) : p ≤ n := by
  rcases h with ⟨ht, hp, _⟩ | ⟨ht, hp, _⟩ <;> omega

lemma Flight.unique (h : Flight w p q a) (h' : Flight w p j a) : q = j := by
  rcases h with ⟨h₁, e₁, rfl⟩ | ⟨h₁, e₁, rfl⟩ <;>
    rcases h' with ⟨h₂,e₂,e⟩ | ⟨h₂,e₂,e⟩
  · omega
  · subst p
    exact (no_backtrack w h₁ e).elim
  · subst p
    exact (no_backtrack w h₂ e.symm).elim
  · omega

variable (π : FreeGroup (Fin r) →* D) (τ : ℕ → T)

def residue (w : Words r n) (i : ℕ) := π (FreeGroup.mk (w.val.take i))
def site (w : Words r n) (i : ℕ) := (τ i, residue π w i)

lemma residue_next (w : Words r n) {i : ℕ} (hi : i < n) :
    residue π w (i+1) = residue π w i * π (FreeGroup.mk [letter w i]) := by
  unfold residue
  rw [List.take_succ_eq_append_getElem (by rwa [w.property.1] : i < w.val.length),
    ← FreeGroup.mul_mk, map_mul, letter_eq w hi]

omit [NeZero r] in
lemma mk_flip (a : Letter r) : FreeGroup.mk [flip a] = (FreeGroup.mk [a])⁻¹ := by
  obtain ⟨b,s⟩ := a
  cases s <;> simp [flip, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]

lemma Flight.transport (h : Flight w p q a) :
    residue π w q = residue π w p * π (FreeGroup.mk [a]) := by
  rcases h with ⟨ht, rfl, rfl⟩ | ⟨ht, rfl, rfl⟩
  · exact residue_next π w ht
  · rw [mk_flip, map_inv, residue_next π w ht, mul_inv_cancel_right]

/-- These two conditions concern actual words and finite group elements.
The fixed-residue condition is imposed on the first end of a connector edge.
The other end follows by multiplication. -/
structure Compatible (C : Set (Words r n)) : Prop where
  separate : ∀ w ∈ C, Function.Injective
    (fun t : Fin (n+1) => residue π w t.val)
  fixed : ∀ w ∈ C, ∀ z ∈ C, ∀ i < n, τ i ≠ τ (i+1) →
    residue π w i = residue π z i ∧ letter w i = letter z i

variable {C : Set (Words r n)} {π τ}

lemma Flight.shared (h : Flight w p q a) (hc : Compatible π τ C)
    (hw : w ∈ C) (hz : z ∈ C) (change : τ p ≠ τ q) :
    residue π w p = residue π z p ∧ Flight z p q a := by
  rcases h with ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
  · obtain ⟨e,d⟩ := hc.fixed _ hw _ hz _ hi change
    exact ⟨e, .inl ⟨hi,rfl,d.symm⟩⟩
  · obtain ⟨e,d⟩ := hc.fixed _ hw _ hz _ hi change.symm
    refine ⟨?_, .inr ⟨hi,rfl,congrArg flip d.symm⟩⟩
    rw [residue_next π _ hi, residue_next π z hi, e, d]

lemma Flight.align (h : Flight w p q a) (h' : Flight z i j a)
    (hc : Compatible π τ C) (hw : w ∈ C) (hz : z ∈ C)
    (src : site π τ w p = site π τ z i) (change : τ p ≠ τ q) : p = i ∧ q = j := by
  obtain ⟨e,f⟩ := h.shared hc hw hz change
  have eq : (⟨p, Nat.lt_succ_of_le h.le⟩ : Fin (n+1)) = ⟨i, Nat.lt_succ_of_le h'.le⟩ :=
    hc.separate z hz (e.symm.trans (congrArg Prod.snd src))
  have pi : p = i := congrArg Fin.val eq
  subst i
  exact ⟨rfl,f.unique h'⟩

theorem functional (hc : Compatible π τ C) (hw : w ∈ C) (hz : z ∈ C)
    (src : site π τ w p = site π τ z i) (h : Flight w p q a) (h' : Flight z i j a) :
    site π τ w q = site π τ z j := by
  refine Prod.ext ?_ ?_
  · change τ q = τ j
    by_cases e : τ p = τ q
    · by_cases d : τ i = τ j
      · exact e.symm.trans ((congrArg Prod.fst src).trans d)
      · exact congrArg τ (h'.align h hc hz hw src.symm d).2.symm
    · exact congrArg τ (h.align h' hc hw hz src e).2
  · change residue π w q = residue π z j
    rw [h.transport π, h'.transport π, show residue π w p = residue π z i from congrArg Prod.snd src]

def Edge (π : FreeGroup (Fin r) →* D) (τ : ℕ → T) (C : Set (Words r n))
    (a : Letter r) (x y : T × D) : Prop :=
  ∃ w ∈ C, ∃ p q, Flight w p q a ∧ site π τ w p = x ∧ site π τ w q = y

variable {u v t : T × D}

lemma Edge.reverse (h : Edge π τ C a u v) : Edge π τ C (flip a) v u := by
  obtain ⟨w,hw,p,q,f,rfl,rfl⟩ := h
  exact ⟨w,hw,q,p,f.symm,rfl,rfl⟩

lemma Edge.out (hc : Compatible π τ C) (e : Edge π τ C a u v) (e' : Edge π τ C a u t) :
    v = t := by
  obtain ⟨w,hw,p,q,f,rfl,rfl⟩ := e
  obtain ⟨z,hz,i,j,g,s,rfl⟩ := e'
  exact functional hc hw hz s.symm f g

lemma Edge.incoming (hc : Compatible π τ C) (e : Edge π τ C a v u) (e' : Edge π τ C a t u) :
    v = t := e.reverse.out hc e'.reverse

abbrev Space (T D : Type*) := (T × D) ⊕ (T × D)

/-- If a tag changes, emit the identity. All second-copy edges and twin
edges are silent as well. -/
noncomputable def output (μ : T → FreeGroup (Fin r) →* J)
    (g : FreeGroup (Fin r)) (x y : T) : J := by
  classical
  exact if x = y then μ x g else 1

noncomputable def lab (μ : T → FreeGroup (Fin r) →* J) (s : Fin r) :
    Space T D → Space T D → J
  | .inl x, .inl y => output μ (FreeGroup.of s) x.1 y.1
  | _, _ => 1

structure Realizes (π : FreeGroup (Fin r) →* D) (τ : ℕ → T) (C : Set (Words r n))
    (μ : T → FreeGroup (Fin r) →* J) (φ : FreeGroup (Fin r) →* Wreath (Space T D) J) : Prop where
  useEdge : ∀ (s : Fin r) (x y : T × D), Edge π τ C (s,true) x y →
    (φ (FreeGroup.of s)).perm (.inl x) = .inl y ∧
    (φ (FreeGroup.of s)).perm (.inr y) = .inr x
  twinOut : ∀ (s : Fin r) (x : T × D), (¬∃ y, Edge π τ C (s,true) x y) →
    (φ (FreeGroup.of s)).perm (.inl x) = .inr x
  twinIn : ∀ (s : Fin r) (y : T × D), (¬∃ x, Edge π τ C (s,true) x y) →
    (φ (FreeGroup.of s)).perm (.inr y) = .inl y
  labels : ∀ (s : Fin r) (x : Space T D), (φ (FreeGroup.of s)).label x =
    lab μ s x ((φ (FreeGroup.of s)).perm x)

variable {μ : T → FreeGroup (Fin r) →* J} {φ : FreeGroup (Fin r) →* Wreath (Space T D) J}

theorem realize (hc : Compatible π τ C) (μ : T → FreeGroup (Fin r) →* J) :
    ∃ φ, Realizes π τ C μ φ := by
  have extn (s : Fin r) := Completion.extend (Edge π τ C (s,true))
    (fun _ _ _ => Edge.out hc) (fun _ _ _ => Edge.incoming hc)
  let gen (s : Fin r) : Wreath (Space T D) J :=
    ⟨(extn s).choose, fun x => lab μ s x ((extn s).choose x)⟩
  refine ⟨FreeGroup.lift gen, ?_, ?_, ?_, ?_⟩
  · intro s x y h
    rw [FreeGroup.lift_apply_of]
    exact (extn s).choose_spec.1 _ _ h
  · intro s x h
    rw [FreeGroup.lift_apply_of]
    exact (extn s).choose_spec.2.1 _ h
  · intro s y h
    rw [FreeGroup.lift_apply_of]
    exact (extn s).choose_spec.2.2 _ h
  · intro s x
    rw [FreeGroup.lift_apply_of]

lemma Realizes.step (R : Realizes π τ C μ φ) (e : Edge π τ C a u v) :
    (φ (FreeGroup.mk [a])).perm (.inl u) = .inl v ∧
    (φ (FreeGroup.mk [a])).label (.inl u) = output μ (FreeGroup.mk [a]) u.1 v.1 := by
  classical
  obtain ⟨s,b⟩ := a
  cases b
  · have h := (R.useEdge s v u e.reverse).1
    have back := (φ (FreeGroup.of s)).perm.symm_apply_eq.mpr h.symm
    rw [FreeGroup.mk_eq_inv_of, map_inv, Wreath.perm_inv, Wreath.label_inv, back,
      R.labels, h]
    refine ⟨rfl, ?_⟩
    by_cases eq : u.1 = v.1
    · simp [lab,output,eq]
    · simp [lab,output,eq,Ne.symm eq]
  · have h := (R.useEdge s u v e).1
    rw [FreeGroup.mk_eq_of, R.labels, h]
    exact ⟨rfl,rfl⟩


/-- A frame is either a run of steps in one block, or a run of connectors.
The length is the number of letters, not the number of visited vertices. -/
abbrev Frame (T : Type*) := Option T × ℕ

def Sound (τ : ℕ → T) (p : ℕ) (f : Frame T) : Prop :=
  ∀ i < f.2, match f.1 with
    | none => τ (p+i) ≠ τ (p+i+1)
    | some t => τ (p+i) = t ∧ τ (p+i+1) = t

def Plan (τ : ℕ → T) : ℕ → List (Frame T) → Prop
  | _,[] => True
  | p,f::fs => Sound τ p f ∧ Plan τ (p+f.2) fs

def stop : ℕ → List (Frame T) → ℕ
  | p,[] => p
  | p,f::fs => stop (p+f.2) fs

lemma le_stop (p : ℕ) (fs : List (Frame T)) : p ≤ stop p fs := by
  induction fs generalizing p with
  | nil => exact le_rfl
  | cons f fs ih => exact (Nat.le_add_right _ _).trans (ih (p+f.2))

def part (w : Words r n) (p l : ℕ) := FreeGroup.mk ((w.val.drop p).take l)

lemma part_succ (w : Words r n) {p l : ℕ} (h : p + l < n) :
    part w p (l+1) = part w p l * FreeGroup.mk [letter w (p+l)] := by
  have hi : l < (w.val.drop p).length := by rw [List.length_drop,w.property.1]; omega
  unfold part
  rw [List.take_succ_eq_append_getElem hi, ← FreeGroup.mul_mk, letter_eq w h, List.getElem_drop]

def emit (μ : T → FreeGroup (Fin r) →* J) : Option T → FreeGroup (Fin r) →* J
  | none => 1
  | some t => μ t

def encode (μ : T → FreeGroup (Fin r) →* J) (w : Words r n) :
    ℕ → List (Frame T) → J
  | _,[] => 1
  | p,f::fs => emit μ f.1 (part w p f.2) * encode μ w (p + f.2) fs

def origin (τ : ℕ → T) : Space T D := .inl (τ 0,1)

def acc (φ : FreeGroup (Fin r) →* Wreath (Space T D) J)
    (τ : ℕ → T) (w : Words r n) (p : ℕ) :=
  (φ (FreeGroup.mk (w.val.take p))).label (origin τ)

lemma Realizes.position (R : Realizes π τ C μ φ) (hw : w ∈ C) (hp : p ≤ n) :
    (φ (FreeGroup.mk (w.val.take p))).perm (origin τ) = .inl (site π τ w p) := by
  induction p with
  | zero =>
    rw [List.take_zero]
    change (φ 1).perm _ = .inl (τ 0, π 1)
    rw [map_one,map_one]
    rfl
  | succ p ih =>
    have lt : p < n := hp
    have e : Edge π τ C (letter w p) (site π τ w p) (site π τ w (p+1)) :=
      ⟨w,hw,p,p+1,.inl ⟨lt,rfl,rfl⟩,rfl,rfl⟩
    rw [List.take_succ_eq_append_getElem (by rwa [w.property.1] : p < w.val.length),
        ← FreeGroup.mul_mk, map_mul, Wreath.perm_mul, ih (by omega), ← letter_eq w lt]
    exact (R.step e).1

lemma Realizes.next (R : Realizes π τ C μ φ) (hw : w ∈ C) (hp : p < n) :
    acc φ τ w (p+1) = acc φ τ w p *
      output μ (FreeGroup.mk [letter w p]) (τ p) (τ (p+1)) := by
  have e : Edge π τ C (letter w p) (site π τ w p) (site π τ w (p+1)) :=
    ⟨w,hw,p,p+1,.inl ⟨hp,rfl,rfl⟩,rfl,rfl⟩
  unfold acc
  rw [List.take_succ_eq_append_getElem (by rwa [w.property.1] : p < w.val.length),
    ← FreeGroup.mul_mk, map_mul, Wreath.cocycle, R.position hw hp.le, ← letter_eq w hp,
    (R.step e).2]
  rfl

omit [NeZero r] in
lemma Sound.out {f : Frame T} (s : Sound τ p f) (h : i < f.2)
    (μ : T → FreeGroup (Fin r) →* J) (g : FreeGroup (Fin r)) :
    output μ g (τ (p+i)) (τ (p+i+1)) = emit μ f.1 g := by
  classical
  obtain ⟨o,l⟩ := f
  cases o with
  | none =>
    have e : τ (p+i) ≠ τ (p+i+1) := s i h
    simp [output,emit,e]
  | some t =>
    have e : τ (p+i) = t ∧ τ (p+i+1) = t := s i h
    simp [output,emit,e.1,e.2]

lemma Realizes.frame (R : Realizes π τ C μ φ) (hw : w ∈ C) {f : Frame T}
    (s : Sound τ p f) (bound : p + f.2 ≤ n) :
    acc φ τ w (p + f.2) = acc φ τ w p * emit μ f.1 (part w p f.2) := by
  suffices ∀ l ≤ f.2, acc φ τ w (p + l) = acc φ τ w p * emit μ f.1 (part w p l) from
    this _ le_rfl
  intro l hl
  induction l with
  | zero =>
    have e : part w p 0 = 1 := by rw [part, List.take_zero]; rfl
    rw [e,map_one,mul_one,add_zero]
  | succ l ih =>
    have lt : p + l < n := by omega
    rw [← add_assoc, R.next hw lt, ih (by omega), s.out hl μ _, part_succ w lt,
      map_mul, mul_assoc]

theorem Realizes.plan (R : Realizes π τ C μ φ) (hw : w ∈ C) {fs : List (Frame T)}
    (s : Plan τ p fs) (bound : stop p fs ≤ n) :
    acc φ τ w (stop p fs) = acc φ τ w p * encode μ w p fs := by
  induction fs generalizing p with
  | nil => simp [stop,encode]
  | cons f fs ih =>
    rw [stop, ih s.2 bound, R.frame hw s.1 ((le_stop _ fs).trans bound), encode, mul_assoc]

theorem Realizes.read (R : Realizes π τ C μ φ) (hw : w ∈ C) {fs : List (Frame T)}
    (s : Plan τ 0 fs) (bound : stop 0 fs = n) :
    (φ (FreeGroup.mk w.val)).perm (origin τ) = .inl (site π τ w n) ∧
    (φ (FreeGroup.mk w.val)).label (origin τ) = encode μ w 0 fs := by
  have en : w.val.take n = w.val := List.take_of_length_le w.property.1.le
  have h := R.plan hw s bound.le
  have e0 : acc φ τ w 0 = 1 := by
    unfold acc
    rw [List.take_zero]
    change (φ 1).label _ = 1
    rw [map_one,Wreath.label_one]
  rw [bound,e0,one_mul,acc,en] at h
  exact ⟨by simpa only [en] using R.position hw le_rfl, h⟩

section Schedules

variable {k L B : ℕ}
    {ends : Fin (2*k) → Fin (n+1)} {links : Fin ((k-1)*L) → Fin n}

/-- The schedule records every change-letter, the beginning of every run
of changes, and the terminal prefix. The tag may recur away from changes. -/
structure Covered (τ : ℕ → T) (ends : Fin (2*k) → Fin (n+1))
    (links : Fin ((k-1)*L) → Fin n) : Prop where
  letters : ∀ p < n, τ p ≠ τ (p+1) → ∃ l, (links l).val = p
  starts : ∀ p < n, τ p ≠ τ (p+1) →
    (∃ b, (ends b).val = p) ∨ (0 < p ∧ τ (p-1) ≠ τ p)
  last : ∃ b, (ends b).val = n

variable {c : Prefix.Record r B k L}

def imageMap (c : Prefix.Record r B k L) := project (r := r) (c.1.val+1)

omit [NeZero r] in
lemma same_end (hw : Records ends links w c) (hz : Records ends links z c)
    (h : ∃ b, (ends b).val = p) :
    residue (imageMap c) w p = residue (imageMap c) z p := by
  obtain ⟨b,rfl⟩ := h
  exact (hw.2.2.1 b).symm.trans (hz.2.2.1 b)

lemma same_letter (hw : Records ends links w c) (hz : Records ends links z c)
    (h : ∃ l, (links l).val = p) : letter w p = letter z p := by
  obtain ⟨l,rfl⟩ := h
  rw [letter_eq w (links l).isLt,letter_eq z (links l).isLt]
  exact (hw.2.2.2 l).symm.trans (hz.2.2.2 l)

theorem Covered.compatible (h : Covered τ ends links)
    (recorded : ∀ w ∈ C, Records ends links w c) : Compatible (imageMap c) τ C := by
  refine ⟨fun w hw => (recorded w hw).2.1, ?_⟩
  intro w hw z hz i hi diff
  have hw' := recorded w hw
  have hz' := recorded z hz
  constructor
  · induction i with
    | zero =>
      rcases h.starts 0 hi diff with e|⟨e,_⟩
      · exact same_end hw' hz' e
      · omega
    | succ i ih =>
      rcases h.starts (i+1) hi diff with e|⟨_,d⟩
      · exact same_end hw' hz' e
      · have lt : i < n := by omega
        have l := same_letter hw' hz' (h.letters i lt d)
        rw [residue_next _ w lt, residue_next _ z lt, ih lt d, l]
  · exact same_letter hw' hz' (h.letters i hi diff)

/-- The common endpoint needed before translating to the stabilizer. -/
theorem Covered.common (h : Covered τ ends links) (recorded : ∀ w ∈ C, Records ends links w c)
    {fs : List (Frame T)} (s : Plan τ 0 fs) (bound : stop 0 fs = n)
    (μ : T → FreeGroup (Fin r) →* J) (hne : C.Nonempty) :
    ∃ φ y, Realizes (imageMap c) τ C μ φ ∧
      ∀ w ∈ C, (φ (FreeGroup.mk w.val)).perm (origin τ) = y ∧
        (φ (FreeGroup.mk w.val)).label (origin τ) = encode μ w 0 fs := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨φ,R⟩ := realize (h.compatible recorded) μ
  refine ⟨φ,.inl (site (imageMap c) τ z n),R, ?_⟩
  intro w hw
  have e : site (imageMap c) τ w n = site (imageMap c) τ z n :=
    Prod.ext rfl (same_end (recorded w hw) (recorded z hz) h.last)
  rw [← e]
  exact R.read hw s bound

end Schedules

section Detection

open Monoid

variable {A : Type*} [Group A]

abbrev ProductGroup (T A : Type*) [Group A] := CoprodI (fun _ : T => A)

/-- Each block uses its own finite group copy. -/
def intoFactor (β : FreeGroup (Fin r) →* A) (t : T) :
    FreeGroup (Fin r) →* ProductGroup T A :=
  (CoprodI.of (M := fun _ : T => A) (i := t)).comp β

noncomputable def readBack (t : T) : ProductGroup T A →* A := by
  classical
  exact CoprodI.lift (M := fun _ : T => A)
    (fun u => if u = t then MonoidHom.id A else 1)

variable {β : FreeGroup (Fin r) →* A}

omit [NeZero r] in
lemma readBack_eq (t : T) (g : FreeGroup (Fin r)) :
    readBack t (intoFactor β t g) = β g := by
  simp [readBack,intoFactor,CoprodI.lift_of]

omit [NeZero r] in
lemma readBack_ne {s t : T} (ne : s ≠ t) (g : FreeGroup (Fin r)) :
    readBack t (intoFactor β s g) = 1 := by
  simp [readBack,intoFactor,CoprodI.lift_of,ne]

omit [NeZero r] in
lemma readBack_absent (β : FreeGroup (Fin r) →* A) (t : T) (w : Words r n)
    (p : ℕ) (fs : List (Frame T)) (absent : t ∉ fs.filterMap Prod.fst) :
    readBack t (encode (intoFactor β) w p fs) = 1 := by
  induction fs generalizing p with
  | nil => simp [encode]
  | cons f fs ih =>
    rw [encode,map_mul]
    obtain ⟨o,l⟩ := f
    cases o with
    | none =>
      have h : t ∉ fs.filterMap Prod.fst := by simpa using absent
      simp [emit, ih _ h]
    | some s =>
      have h : t ≠ s ∧ t ∉ fs.filterMap Prod.fst := by simpa using absent
      simp [emit, ih _ h.2, readBack_ne h.1.symm]

omit [NeZero r] in
lemma part_bound (w : Words r n) (p l : ℕ) (h : p + l ≤ n) :
    (part w p l).toWord.length ≤ n := by
  exact (FreeGroup.norm_mk_le (L₁ := (w.val.drop p).take l)).trans
    ((List.length_take_le _ _).trans (by omega))

omit [NeZero r] in
lemma readBack_frame {t : T} {l : ℕ} {fs : List (Frame T)}
    (absent : t ∉ fs.filterMap Prod.fst) (β : FreeGroup (Fin r) →* A) :
    readBack t (encode (intoFactor β) w p ((some t,l)::fs)) = β (part w p l) := by
  rw [encode,map_mul,readBack_absent _ _ _ _ _ absent,mul_one]
  exact readBack_eq t _

lemma same_connector (hc : Compatible π τ C) (hw : w ∈ C) (hz : z ∈ C) {l : ℕ}
    (s : Sound τ p (none,l)) (bound : p + l ≤ n) : part w p l = part z p l := by
  induction l with
  | zero => simp [part]
  | succ l ih =>
    have lt : p + l < n := by omega
    have e := (hc.fixed w hw z hz _ lt (s l (Nat.lt_succ_self _))).2
    have first : Sound τ p (none,l) := fun i h => s i (Nat.lt_succ_of_lt h)
    rw [part_succ w lt, part_succ z lt, e, ih first (by omega)]

/-- Project off a block by killing all other free factors. The connectors are
known from the record. This recovery does not require a choice of normal form
for the product group. -/
lemma recover (hc : Compatible π τ C) (hw : w ∈ C) (hz : z ∈ C)
    (inj : Set.InjOn β {g | g.toWord.length ≤ n}) {fs : List (Frame T)}
    (s : Plan τ p fs) (bound : stop p fs ≤ n) (unique : (fs.filterMap Prod.fst).Nodup)
    (eq : encode (intoFactor β) w p fs = encode (intoFactor β) z p fs)
    (start : FreeGroup.mk (w.val.take p) = FreeGroup.mk (z.val.take p)) :
    FreeGroup.mk (w.val.take (stop p fs)) = FreeGroup.mk (z.val.take (stop p fs)) := by
  induction fs generalizing p with
  | nil => exact start
  | cons f fs ih =>
    have h := (le_stop (p+f.2) fs).trans bound
    have joint : part w p f.2 = part z p f.2 ∧ (fs.filterMap Prod.fst).Nodup := by
      obtain ⟨o,l⟩ := f
      cases o with
      | none => exact ⟨same_connector hc hw hz s.1 h, by simpa using unique⟩
      | some t =>
        have ne : t ∉ fs.filterMap Prod.fst ∧ (fs.filterMap Prod.fst).Nodup :=
          by simpa using unique
        have a := congrArg (readBack t) eq
        rw [readBack_frame ne.1, readBack_frame ne.1] at a
        exact ⟨inj (part_bound w p _ h) (part_bound z p _ h) a, ne.2⟩
    rw [encode,encode,joint.1] at eq
    apply ih s.2 bound joint.2 (mul_left_cancel eq)
    rw [List.take_add,List.take_add,← FreeGroup.mul_mk,← FreeGroup.mul_mk,start]
    exact congrArg _ joint.1

theorem encode_injective (hc : Compatible π τ C)
    (inj : Set.InjOn β {g | g.toWord.length ≤ n}) {fs : List (Frame T)}
    (s : Plan τ 0 fs) (bound : stop 0 fs = n) (unique : (fs.filterMap Prod.fst).Nodup) :
    Set.InjOn (fun w => encode (intoFactor β) w 0 fs) C := by
  intro w hw z hz eq
  have e := recover hc hw hz inj s bound.le unique eq (by simp)
  rw [bound, List.take_of_length_le w.property.1.le, List.take_of_length_le z.property.1.le] at e
  have h := congrArg FreeGroup.toWord e
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk,w.property.2.reduce_eq,z.property.2.reduce_eq] at h
  exact Subtype.ext h

omit [NeZero r] in
theorem syllable_ne_one (inj : Set.InjOn β {g | g.toWord.length ≤ n})
    (w : Words r n) {p l : ℕ} (bound : p+l ≤ n) (nonempty : 0 < l) :
    β (part w p l) ≠ 1 := by
  intro h
  have e := inj (part_bound w p l bound) (show (1 : FreeGroup (Fin r)).toWord.length ≤ n by simp)
    (h.trans (map_one _).symm)
  have red := w.property.2.infix
    ((List.take_prefix l (w.val.drop p)).isInfix.trans (List.drop_suffix p w.val).isInfix)
  have len := congrArg (fun g : FreeGroup (Fin r) => g.toWord.length) e
  simp only [part, FreeGroup.toWord_mk, red.reduce_eq, List.length_take, List.length_drop,
    w.property.1, FreeGroup.toWord_one, List.length_nil] at len
  omega

end Detection

end Paths

section Synthesis

variable {T : Type*} {τ : ℕ → T} {p n : ℕ}

variable {k L : ℕ}

lemma plan_congr {σ : ℕ → T} {fs : List (Frame T)} (s : Plan τ p fs)
    (e : ∀ i ≥ p, σ i = τ i) : Plan σ p fs := by
  induction fs generalizing p with
  | nil => trivial
  | cons f fs ih =>
    refine ⟨?_,ih s.2 (fun i hi => e i (by omega))⟩
    intro i hi
    rw [e (p+i) (by omega), e (p+i+1) (by omega)]
    exact s.1 i hi

/-- Lengths of the actual blocks, ignoring connectors. -/
def lengths (fs : List (Frame T)) := (fs.filter (fun f => f.1.isSome)).map Prod.snd

def span (L : ℕ) (ds : List ℕ) := ds.sum + (ds.length - 1) * L

/-- An auxiliary schedule on the suffix beginning at p. The tag of a block
is its starting time, and each interior connector tag is its own time. -/
structure Layout (n p L : ℕ) (ds : List ℕ) where
  tag : ℕ → Fin (n+1)
  frames : List (Frame (Fin (n+1)))
  ends : List (Fin (n+1))
  links : List (Fin n)
  first : (tag p).val = p
  sound : Plan tag p frames
  finish : stop p frames = n
  shape : lengths frames = ds
  once : (frames.filterMap Prod.fst).Nodup
  tail : ∀ t ∈ frames.filterMap Prod.fst, p ≤ t.val
  endCount : ends.length = 2 * ds.length
  linkCount : links.length = (ds.length - 1) * L
  last : ∃ b ∈ ends, b.val = n
  starts : ∀ i ≥ p, i < n → tag i ≠ tag (i+1) →
    (∃ b ∈ ends, b.val = i) ∨ (0 < i ∧ tag (i-1) ≠ tag i)
  letters : ∀ i ≥ p, i < n → tag i ≠ tag (i+1) → ∃ b ∈ links, b.val = i

def single (n p d L : ℕ) (h : p + d = n) : Layout n p L [d] where
  tag := fun _ => ⟨p,by omega⟩
  frames := [(some ⟨p,by omega⟩,d)]
  ends := [⟨p,by omega⟩,⟨n,by omega⟩]
  links := []
  first := rfl
  sound := ⟨fun _ _ => ⟨rfl,rfl⟩,trivial⟩
  finish := h
  shape := rfl
  once := by simp
  tail := by simp
  endCount := by simp
  linkCount := by simp
  last := by simp
  starts := fun _ _ _ h => (h rfl).elim
  letters := fun _ _ _ h => (h rfl).elim

/-- Prepend one block and its joining path to an existing schedule. -/
def prepend {d : ℕ} {ds : List ℕ} (hl : 0 < L) (hds : ds ≠ [])
    (s : Layout n (p+d+L) L ds) : Layout n p L (d::ds) := by
  have en : p+d+L ≤ n := (le_stop _ _).trans s.finish.le
  let b : Fin (n+1) := ⟨p,by omega⟩
  let t (i : ℕ) : Fin (n+1) :=
    if i ≤ p+d then b else if h : i < p+d+L then ⟨i,by omega⟩ else s.tag i
  have early (i : ℕ) (hi : i ≤ p+d) : t i = b := by simp [t,hi]
  have late (i : ℕ) (hi : p+d+L ≤ i) : t i = s.tag i := by
    simp [t,show ¬i ≤ p+d by omega,not_lt.mpr hi]
  have mid (i : ℕ) (lo : p+d < i) (up : i ≤ p+d+L) : (t i).val = i := by
    rcases eq_or_lt_of_le up with eq|lt
    · subst i
      rw [late _ le_rfl,s.first]
    · simp [t,not_le.mpr lo,lt]
  have change (i : ℕ) (lo : p+d ≤ i) (up : i < p+d+L) : t i ≠ t (i+1) := by
    intro e
    have ev := congrArg Fin.val e
    rw [mid (i+1) (by omega) up] at ev
    rcases eq_or_lt_of_le lo with eq|lt
    · rw [early i eq.ge] at ev
      change p = i+1 at ev
      omega
    · rw [mid i lt up.le] at ev
      omega
  let path := List.ofFn fun j : Fin L => (⟨p+d+j.val,by omega⟩ : Fin n)
  refine {
    tag := t
    frames := (some b,d)::(none,L)::s.frames
    ends := b::⟨p+d,by omega⟩::s.ends
    links := path ++ s.links
    first := by rw [early p (by omega)]
    sound := ?_
    finish := s.finish
    shape := ?_
    once := ?_
    tail := ?_
    endCount := ?_
    linkCount := ?_
    last := ?_
    starts := ?_
    letters := ?_ }
  · refine ⟨?_,?_, plan_congr s.sound late⟩
    · intro i hi
      change i < d at hi
      exact ⟨early _ (by omega),early _ (by omega)⟩
    · intro i hi
      change i < L at hi
      exact change _ (by omega) (by omega)
  · simpa [lengths] using congrArg (List.cons d) s.shape
  · have ne : b ∉ s.frames.filterMap Prod.fst := by
      intro h
      have := s.tail b h
      change p+d+L ≤ p at this
      omega
    simpa using And.intro ne s.once
  · intro a ha
    simp only [List.filterMap_cons, List.mem_cons] at ha
    rcases ha with rfl|hm
    · exact le_rfl
    · exact (show p ≤ p+d+L by omega).trans (s.tail _ hm)
  · simp only [List.length_cons,s.endCount]
    omega
  · have hp : 0 < ds.length := List.length_pos_of_ne_nil hds
    simp only [path,List.length_append,List.length_ofFn,s.linkCount,List.length_cons,
      Nat.add_sub_cancel]
    have eq : ds.length * L = (ds.length - 1 + 1) * L := by
      congr 1
      omega
    rw [eq, Nat.add_mul, one_mul, add_comm]
  · obtain ⟨a,ha,e⟩ := s.last
    exact ⟨a,by simp [ha],e⟩
  · intro i hi hn h
    by_cases t0 : p+d+L ≤ i
    · rw [late i t0,late (i+1) (by omega)] at h
      rcases s.starts i t0 hn h with ⟨a,ha,e⟩|⟨hp,ne⟩
      · exact .inl ⟨a,by simp [ha],e⟩
      by_cases eq : p+d+L = i
      · exact .inr ⟨hp, by
          simpa [show i-1+1 = i by omega] using change (i-1) (by omega) (by omega)⟩
      · exact .inr ⟨hp,by rw [late (i-1) (by omega),late i t0]; exact ne⟩
    have lo : p+d ≤ i := by
      by_contra! lt
      exact h ((early i lt.le).trans (early (i+1) lt).symm)
    rcases eq_or_lt_of_le lo with eq|lt
    · exact .inl ⟨⟨p+d,by omega⟩,by simp,eq⟩
    · exact .inr ⟨by omega, by
        simpa [show i-1+1 = i by omega] using change (i-1) (by omega) (by omega)⟩
  · intro i hi hn h
    by_cases t0 : p+d+L ≤ i
    · rw [late i t0,late (i+1) (by omega)] at h
      obtain ⟨a,ha,e⟩ := s.letters i t0 hn h
      exact ⟨a,List.mem_append_right _ ha,e⟩
    have lo : p+d ≤ i := by
      by_contra! lt
      exact h ((early i lt.le).trans (early (i+1) lt).symm)
    let j : Fin L := ⟨i-(p+d),by omega⟩
    exact ⟨⟨p+d+j.val,by omega⟩, List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩),
      show p+d+(i-(p+d)) = i by omega⟩

lemma span_cons (d : ℕ) {ds : List ℕ} (h : ds ≠ []) : span L (d::ds) = d + L + span L ds := by
  have hp := List.length_pos_of_ne_nil h
  simp only [span,List.sum_cons,List.length_cons,Nat.add_sub_cancel]
  rw [show ds.length * L = (ds.length-1)*L + L by
        rw [← Nat.succ_mul]; congr 1; omega]
  omega

theorem build (n p L : ℕ) (ds : List ℕ) (h : ds ≠ []) (hl : 0 < L)
    (total : p + span L ds = n) : Nonempty (Layout n p L ds) := by
  induction ds generalizing p with
  | nil => contradiction
  | cons d ds ih =>
    by_cases ne : ds = []
    · subst ds
      exact ⟨single n p d L (by simpa [span] using total)⟩
    · rw [span_cons d ne] at total
      obtain ⟨s⟩ := ih (p+d+L) ne (by omega)
      exact ⟨prepend hl ne s⟩

theorem Layout.cover {ds : List ℕ} (s : Layout n 0 L ds) (len : ds.length = k) :
    ∃ (ends : Fin (2*k) → Fin (n+1)) (links : Fin ((k-1)*L) → Fin n),
      Covered s.tag ends links := by
  subst k
  let ends := fun i => s.ends.get (Fin.cast s.endCount.symm i)
  let links := fun i => s.links.get (Fin.cast s.linkCount.symm i)
  have endpoint {p : ℕ} (e : ∃ b ∈ s.ends, b.val = p) : ∃ i, (ends i).val = p := by
    obtain ⟨b,hb,rfl⟩ := e
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨Fin.cast s.endCount j,rfl⟩
  refine ⟨ends,links,?_,?_,endpoint s.last⟩
  · intro i hi d
    obtain ⟨a,ha,rfl⟩ := s.letters i (Nat.zero_le _) hi d
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨Fin.cast s.linkCount j,rfl⟩
  · intro i hi d
    exact (s.starts i (Nat.zero_le _) hi d).imp_left endpoint

/-- The hypotheses used in the block lemma allow even the floor of n/k as
an upper bound on each block length. -/
lemma balanced (hk : 2 ≤ k) (hl : 2 ≤ L) (h : (k-1)*L+k ≤ n) :
    ∃ ds : List ℕ, ds.length = k ∧ span L ds = n ∧
      (∀ d ∈ ds, 1 ≤ d ∧ d ≤ n/k) ∧
      (∀ d ∈ ds, ∀ e ∈ ds, d ≤ e+1) := by
  let b := n - (k-1)*L
  have hp : 0 < k := by omega
  have hb : k ≤ b := by unfold b; omega
  have rem := Nat.mod_lt b hp
  have pad : k ≤ (k-1)*L := by
    have := Nat.mul_le_mul_left (k-1) hl
    omega
  have top : b/k+1 ≤ n/k := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self b k
    unfold b at *
    omega
  let ds := List.replicate (b%k) (b/k+1) ++ List.replicate (k-b%k) (b/k)
  have count : ds.length = k := by simp only [ds,List.length_append,List.length_replicate]; omega
  have alt (d) (hd : d ∈ ds) : d = b/k ∨ d = b/k+1 := by
    simp only [ds,List.mem_append,List.mem_replicate] at hd
    tauto
  refine ⟨ds, count, ?_, ?_, ?_⟩
  · have sum : ds.sum = b := by
      simp only [ds,List.sum_append,List.sum_replicate,smul_eq_mul]
      rw [Nat.sub_mul,Nat.mul_add,mul_one]
      have := Nat.mul_le_mul_right (b/k) rem.le
      have := Nat.div_add_mod b k
      omega
    rw [span,count,sum]
    exact Nat.sub_add_cancel (by omega)
  · intro d hd
    have := Nat.div_pos hb hp
    rcases alt d hd with rfl|rfl <;> omega
  · intro d hd e he
    rcases alt d hd with rfl|rfl <;> rcases alt e he with rfl|rfl <;> omega

end Synthesis

section Package

variable {r n k L B : ℕ} [NeZero r]

abbrev Residues (m : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod m)
abbrev Vertices (n : ℕ) (c : Prefix.Record r B k L) :=
  Space (Fin (n+1)) (Residues (c.1.val+1))

/-- All the conclusions refer to the same permutation and label assignment.
The projection used for the syllables may be much larger than the projection
used for routing. It is fixed before a class is selected. -/
structure Routed {m : ℕ} (c : Prefix.Record r B k L) {ds : List ℕ}
    (s : Layout n 0 L ds) (C : Set (Words r n)) (β : FreeGroup (Fin r) →* Residues m) where
  finite_vertices : Finite (Vertices n c)
  finite_factors : Finite (Residues m)
  compatible : Compatible (imageMap c) s.tag C
  φ : FreeGroup (Fin r) →* Wreath (Vertices n c) (ProductGroup (Fin (n+1)) (Residues m))
  perm_label : Realizes (imageMap c) s.tag C (intoFactor β) φ
  terminal : Vertices n c
  common : ∀ w ∈ C, (φ (FreeGroup.mk w.val)).perm (origin s.tag) = terminal
  extraction : ∀ w ∈ C,
    (φ (FreeGroup.mk w.val)).label (origin s.tag) = encode (intoFactor β) w 0 s.frames
  injective : Set.InjOn (fun w : Words r n =>
    (φ (FreeGroup.mk w.val)).label (origin s.tag)) C
  syllables : ∀ w ∈ C, ∀ p l : ℕ, p+l ≤ n → 0 < l → β (part w p l) ≠ 1

/-- Simultaneous routing through finite labelled permutations for every
nonempty class in one polynomial-size partition. The same schedule and
ball-separating homomorphism work for all the classes. -/
theorem simultaneous (r n k L : ℕ) [NeZero r] (hk : 2 ≤ k) (hl : 2 ≤ L)
    (hn : (k-1)*L+k ≤ n) :
    ∃ (m : ℕ) (ds : List ℕ) (s : Layout n 0 L ds)
      (color : Words r n → Prefix.Record r ((bits r+9)*(n+1)^3) k L),
      2 ≤ m ∧ Set.InjOn (project (r := r) m) {g | g.toWord.length ≤ n} ∧
      ds.length = k ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ n/k) ∧
      (∀ d ∈ ds, ∀ e ∈ ds, d ≤ e+1) ∧
      ∀ c, {w | color w = c}.Nonempty →
        Nonempty (Routed c s {w | color w = c} (project m)) := by
  obtain ⟨m, hm, inj⟩ := ball_separation r n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨ds,len,total,sizes,spread⟩ := balanced hk hl hn
  have ne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨s⟩ := build n 0 L ds ne (by omega) (by omega)
  obtain ⟨ends,links,cov⟩ := s.cover len
  obtain ⟨color,recorded⟩ := prefix_partition r n k L ends links
  refine ⟨m,ds,s,color,hm,inj,len,sizes,spread,?_⟩
  intro c hne
  let C := {w | color w = c}
  have recd (w) (hw : w ∈ C) : Records ends links w c := by
    rw [← show color w = c from hw]
    exact recorded w
  have hc := cov.compatible recd
  obtain ⟨φ,y,R,readAll⟩ := cov.common recd s.sound s.finish (intoFactor (project m)) hne
  refine ⟨⟨inferInstance,inferInstance,hc,φ,R,y,
    fun w hw => (readAll w hw).1,fun w hw => (readAll w hw).2,?_,
    fun w _ _ _ h h' => syllable_ne_one inj w h h'⟩⟩
  intro w hw z hz e
  exact encode_injective hc inj s.sound s.finish s.once hw hz
    ((readAll w hw).2.symm.trans (e.trans (readAll z hz).2))

end Package



section Norm

open Monoid CoprodI Cayley.Convolution

variable {r n p k M : ℕ} {T A : Type*} [Group A]
    {β : FreeGroup (Fin r) →* A} {fs : List (Frame T)}

def cuts (β : FreeGroup (Fin r) →* A) (w : Words r n) :
    ℕ → List (Frame T) → List (Σ _ : T, A)
  | _, [] => []
  | p, (none,l)::fs => cuts β w (p+l) fs
  | p, (some t,l)::fs => ⟨t,β (part w p l)⟩ :: cuts β w (p+l) fs

lemma cuts_fst (β : FreeGroup (Fin r) →* A) (w : Words r n) (p : ℕ) (fs : List (Frame T)) :
    (cuts β w p fs).map Sigma.fst = fs.filterMap Prod.fst := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨_|t,l⟩ := f <;> simp [cuts,ih]

lemma cuts_length (β : FreeGroup (Fin r) →* A) (w : Words r n) (p : ℕ) (fs : List (Frame T)) :
    (cuts β w p fs).length = (lengths fs).length := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨_|t,l⟩ := f <;> simp [cuts,ih,lengths]

variable [DecidableEq T] [DecidableEq A]

lemma normal (inj : Set.InjOn β {g | g.toWord.length ≤ n}) (w : Words r n)
    (bound : stop p fs ≤ n) (unique : (fs.filterMap Prod.fst).Nodup)
    (pos : ∀ l ∈ lengths fs, 0 < l) :
    letters (encode (intoFactor β) w p fs) = cuts β w p fs := by
  induction fs generalizing p with
  | nil =>
    exact letters_prod (Word.empty (M := fun _ : T => A))
  | cons f fs ih =>
    obtain ⟨o,l⟩ := f
    cases o with
    | none =>
      have e := ih (p := p+l) bound (by simpa using unique)
        (by simpa [lengths] using pos)
      simpa [encode,cuts,emit] using e
    | some t =>
      have ne : t ∉ fs.filterMap Prod.fst ∧ (fs.filterMap Prod.fst).Nodup := by
        simpa using unique
      have pos' : 0 < l ∧ ∀ d ∈ lengths fs, 0 < d := by simpa [lengths] using pos
      have b : p+l ≤ n := (le_stop (p+l) fs).trans bound
      have sub := ih (p := p+l) bound ne.2 pos'.2
      let u := Word.equiv (encode (intoFactor β) w (p+l) fs)
      have hu : u.toList = cuts β w (p+l) fs := sub
      have a : u.fstIdx ≠ some t := by
        rw [Word.fstIdx_ne_iff]
        intro z hz e
        apply ne.1
        rw [← cuts_fst β w (p+l), ← hu,e]
        exact List.mem_map.mpr ⟨z,List.mem_of_mem_head? hz,rfl⟩
      have ee : u.prod = encode (intoFactor β) w (p+l) fs := Word.equiv.symm_apply_apply _
      change letters (of (M := fun _ : T => A) (i := t) (β (part w p l)) *
        encode (intoFactor β) w (p+l) fs) = ⟨t,β (part w p l)⟩ :: cuts β w (p+l) fs
      rw [← ee,← Word.prod_cons t _ _ (syllable_ne_one inj w b pos'.1) a,letters_prod,
          Word.cons_toList, hu]

private lemma asArray {l : ℕ} (x : List (Letter r)) (e : x.length = l) :
    ∃ f : Fin l → Letter r, x = List.ofFn f := by
  subst l
  exact ⟨x.get,(List.ofFn_get _).symm⟩

omit [DecidableEq T] [DecidableEq A] in
/-- One selected position in all the reduced outputs depends on a single
input block. This is the cardinal bound required by the one-merge estimate. -/
theorem cut_support [NeZero r] (β : FreeGroup (Fin r) →* A) (bound : stop p fs ≤ n)
    (sizes : ∀ d ∈ lengths fs, d ≤ M) (q : ℕ) (hq : q < (lengths fs).length) :
    ∃ S : Finset (ProductGroup T A), S.card ≤ (2*r)^M ∧
      ∀ w : Words r n, Convolution.eval (((cuts β w p fs).drop q).take 1) ∈ S := by
  classical
  induction fs generalizing p q with
  | nil => exact (Nat.not_lt_zero _ hq).elim
  | cons f fs ih =>
    obtain ⟨o,l⟩ := f
    cases o with
    | none =>
      exact ih (p := p+l) bound (by simpa [lengths] using sizes) q
        (by simpa [lengths] using hq)
    | some t =>
      have size : l ≤ M ∧ ∀ d ∈ lengths fs, d ≤ M := by simpa [lengths] using sizes
      cases q with
      | succ q =>
        exact ih (p := p+l) bound size.2 q (by simpa [lengths] using hq)
      | zero =>
        let produce (f : Fin l → Letter r) := intoFactor β t (FreeGroup.mk (List.ofFn f))
        refine ⟨Finset.univ.image produce,Finset.card_image_le.trans ?_,?_⟩
        · rw [Finset.card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
              Fintype.card_fin,Fintype.card_bool,mul_comm r]
          exact Nat.pow_le_pow_right (by
            have := NeZero.ne r
            omega) size.1
        · intro w
          have b : p + l ≤ n := (le_stop (p+l) fs).trans bound
          obtain ⟨f,e⟩ := asArray (l := l) ((w.val.drop p).take l)
            (List.length_take_of_le (by rw [List.length_drop,w.property.1];omega))
          apply Finset.mem_image.mpr
          refine ⟨f, Finset.mem_univ _, ?_⟩
          rw [show produce f = intoFactor β t (part w p l) by unfold produce part; rw [e]]
          simp [cuts, Convolution.eval,intoFactor]

theorem class_norm [NeZero r] (inj : Set.InjOn β {g | g.toWord.length ≤ n})
    (bound : stop p fs ≤ n) (unique : (fs.filterMap Prod.fst).Nodup)
    (sizes : ∀ d ∈ lengths fs, 1 ≤ d ∧ d ≤ M) (count : (lengths fs).length = k)
    (F : Finset (ProductGroup T A)) (f : ProductGroup T A → ℂ)
    (supp : ∀ y ∈ F, ∃ w : Words r n, encode (intoFactor β) w p fs = y) :
    ‖convolution F f‖ ≤ (k + 1 + k * Real.sqrt (((2*r)^M : ℕ) : ℝ) : ℝ) *
      Real.sqrt (∑ y ∈ F, ‖f y‖^2) := by
  have pos : ∀ d ∈ lengths fs, 0 < d := fun d h => (sizes d h).1
  apply syllable_bound F f k ((2*r)^M)
  · intro y hy
    obtain ⟨w,rfl⟩ := supp y hy
    rw [normal inj w bound unique pos,cuts_length,count]
  · intro q hq
    obtain ⟨S,b,h⟩ := cut_support β bound (M := M) (fun d hd => (sizes d hd).2) q
      (by rwa [count])
    apply le_trans _ b
    apply Finset.card_le_card
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,rfl⟩ := supp v hv
    rw [middle,normal inj w bound unique pos]
    exact h w

end Norm

section LabelBound

open Cayley.Convolution

variable {r n k L B m : ℕ} [NeZero r]
    {ds : List ℕ} {s : Layout n 0 L ds} {C : Set (Words r n)}
    {c : Prefix.Record r B k L} {β : FreeGroup (Fin r) →* Residues m}

/-- The actual extracted labels on a class of reduced words satisfy the
one-block norm bound with the coefficient mass on the original words. -/
theorem Routed.label_bound (R : Routed c s C β)
    (inj : Set.InjOn β {g | g.toWord.length ≤ n}) (len : ds.length = k)
    (sizes : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ n/k)
    (S : Finset (Words r n)) (sub : ∀ w ∈ S, w ∈ C) :
    Bound S (fun w => (R.φ (FreeGroup.mk w.val)).label (origin s.tag))
      (k + 1 + k * Real.sqrt (((2*r)^(n/k) : ℕ) : ℝ)) := by
  classical
  intro f
  let g (w : Words r n) := (R.φ (FreeGroup.mk w.val)).label (origin s.tag)
  have one : Set.InjOn g S := fun _ hx _ hy => R.injective (sub _ hx) (sub _ hy)
  let F := S.image g
  let coeff (y : ProductGroup (Fin (n+1)) (Residues m)) :=
    if h : ∃ w ∈ S, g w = y then f h.choose else 0
  have val (w) (hw : w ∈ S) : coeff (g w) = f w := by
    let h : ∃ z ∈ S, g z = g w := ⟨w,hw,rfl⟩
    dsimp [coeff]
    rw [dite_eq_left h]
    exact congrArg f (one h.choose_spec.1 hw h.choose_spec.2)
  have mass : (∑ y ∈ F, ‖coeff y‖^2) = ∑ w ∈ S, ‖f w‖^2 := by
    rw [Finset.sum_image one]
    exact Finset.sum_congr rfl fun w hw => by rw [val w hw]
  have op : convolution F coeff = pushOp S g f := by
    unfold convolution pushOp
    rw [Finset.sum_image one]
    exact Finset.sum_congr rfl fun w hw => by rw [val w hw]
  have h := class_norm inj s.finish.le s.once (M := n/k) (k := k)
    (by rwa [s.shape]) (by rwa [s.shape]) F coeff (by
      intro y hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨w,(R.extraction w (sub _ hw)).symm⟩)
  rw [mass,op] at h
  exact h

end LabelBound

end Cayley.Routing
