import MachineFinite
import Substitution
import MachineCuts
import Backend

/-!
# Semantics of the table operations

A certificate carries a genuine homomorphism on the whole source group.
The algorithms only inspect the finite tables. Projection and joining are
sound for arbitrary codes, and the diagonal subdivision theorem provides
codes witnessing all strict intermediate cuts.
-/

namespace Cayley.Effective

open Transform

variable {G : Type} [Group G] {d q r : ℕ}

def R (f : Fin d → G) (T : Table) (N : Subgroup G) : Prop :=
  ∃ q r, 0 < q ∧ 2 ≤ r ∧ ∃ π : G →* Target q r,
    Models T (π ∘ f) ∧ N = π.ker ∧ T.2.length ≤ d

namespace R

variable {f : Fin d → G} {T U : Table} {A B : Subgroup G}

theorem present (f : Fin d → G) (N : Subgroup G) (h : V N) : ∃ T, R f T N := by
  obtain ⟨q,r,hq,hr,π,rfl⟩ := h
  obtain ⟨T,len,hT⟩ := realize π f
  exact ⟨T,q,r,hq,hr,π,hT,rfl,len⟩

theorem virtual (h : R f T A) : V A := by
  obtain ⟨q,r,hq,hr,π,_,rfl,_⟩ := h
  exact ⟨q,r,hq,hr,π,rfl⟩

/-- A padded free rank does not change a single entry of the table. -/
theorem mk (π : G →* Target q r) (hq : 0 < q)
    (h : Models T (π ∘ f)) (len : T.2.length ≤ d) : R f T π.ker := by
  let e := le_max_left r 2
  refine ⟨q,max r 2,hq,le_max_right _ _,(extend q e).comp π,?_,?_,len⟩
  · refine ⟨h.1,?_⟩
    intro i j
    refine ⟨(h.2 i j).1,?_⟩
    exact (h.2 i j).2.trans (extend_label e (π (f i)) j).symm
  · exact (MonoidHom.ker_comp_of_injective _ _ (extend_injective q e)).symm

theorem join (h : R f T A) (k : R f U B) :
    R f (Transform.join d T U) (A ⊓ B) := by
  obtain ⟨q,r,hq,_,π,hπ,rfl,_⟩ := h
  obtain ⟨n,m,_,_,ρ,hρ,rfl,_⟩ := k
  rw [←join_kernel]
  exact mk _ (by omega) (join_models hπ hρ) (by simp [Transform.join,tabulate])

theorem project (h : R f T A) (c : Recipe) :
    ∃ P, R f (Transform.project d T c) P ∧ A ≤ P := by
  obtain ⟨q,r,hq,_,π,hπ,rfl,_⟩ := h
  refine ⟨((projection c q r).comp π).ker,?_,?_⟩
  · exact mk _ (Nat.mul_pos hq (Nat.succ_pos _)) (project_models hπ c)
      (by simp [Transform.project,tabulate])
  · exact fun x hx => (congrArg (projection c q r) (show π x = 1 from hx)).trans (map_one _)

theorem compile (π : G →* Target q r) (hq : 0 < q) (h : Models T (π ∘ f))
    (a : Diagonal.Substitution π A) :
    ∃ c : Recipe, R f (Transform.project d T c) A := by
  obtain ⟨n,m,hn,hm,ρ,rfl⟩ := a
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨codes,eq⟩ := complete ρ
      let c : Recipe := (n,m,codes)
      have e : ((projection c q r).comp π).ker = (Diagonal.outer π ρ).ker := by
        rw [project_kernel,show morphism c r = ρ from eq]
        rfl
      rw [←e]
      exact ⟨c,mk _ (Nat.mul_pos hq (Nat.succ_pos _)) (project_models h c)
        (by simp [Transform.project,tabulate])⟩

theorem slice {μ : Walk G (Fin d)} (hs : μ.Symmetric)
    (h : R f T A) (k : V B) (le : A ≤ B) {a b : ℝ}
    (ha : μ.radius A ≤ a) (hab : a < b) (hb : b ≤ μ.radius B) :
    ∃ (c : Recipe) (P : Subgroup G), R f (Transform.project d T c) P ∧ A ≤ P ∧
      a < μ.radius (B ⊓ P) ∧ μ.radius (B ⊓ P) < b := by
  obtain ⟨q,r,hq,hr,π,hπ,rfl,_⟩ := h
  obtain ⟨P,sub,l,u⟩ := Diagonal.substitution_slice π hs hq hr k le ha hab hb
  obtain ⟨c,v⟩ := compile π hq hπ sub
  exact ⟨c,P,v,(sub.info π).2,l,u⟩

theorem finite (π : G →* Target q r) (hq : 0 < q)
    (h : Models T (π ∘ f)) (c : Recipe) :
    let P := ((shield c q r).comp π).ker
    R f (protect d T c) P ∧ π.ker ≤ P ∧ FiniteKernel P := by
  let ρ := (shield c q r).comp π
  refine ⟨mk ρ (Nat.mul_pos hq (Nat.succ_pos _)) (h.protect c) (protect_length d T c).le,
    shield_le π c,ρ.range,inferInstance,shield_finite π c,ρ.rangeRestrict,?_⟩
  exact (MonoidHom.ker_rangeRestrict ρ).symm

theorem kill (h : R f T A) (l : List ℕ) : killed T l = true ↔ (l.map (padded f)).prod ∈ A := by
  obtain ⟨_,_,_,_,π,model,rfl,len⟩ := h
  have e : padded (π ∘ f) = π ∘ padded f := by
    funext i
    unfold padded
    by_cases h : i < d <;> simp [h]
  rw [model.killed_raw_iff len,e,MonoidHom.mem_ker,map_list_prod,List.map_map]

end R

open Primrec

def assignment (i : ℕ) : Recipe := (Encodable.decode i).getD (0,0,[])
def rawWord (i : ℕ) : List ℕ := (Encodable.decode i).getD []
def tableEnumeration (f : Fin d → G) (i : ℕ) : G := ((rawWord i).map (padded f)).prod

theorem assignment_prim : Primrec assignment := option_getD.comp Primrec.decode (const _)
theorem rawWord_prim : Primrec rawWord := option_getD.comp Primrec.decode (const _)

@[simp] theorem assignment_encode (c : Recipe) : assignment (Encodable.encode c) = c := by
  simp [assignment]

@[simp] theorem rawWord_encode (l : List ℕ) : rawWord (Encodable.encode l) = l := by
  simp [rawWord]

/-- Only the alphabet size is needed to run the operations. -/
def tableBackend (d : ℕ) : Backend Table where
  meet := Transform.join d
  sub t i := project d t (assignment i)
  fin t i := protect d t (assignment i)
  kill t i := if killed t (rawWord i) then 1 else 0
  below t := upper t d
  above t := lower t d
  meet_prim := (join_prim (const d) fst snd).to₂
  sub_prim := (project_prim (const d) fst (assignment_prim.comp snd)).to₂
  fin_prim := (protect_prim (const d) fst (assignment_prim.comp snd)).to₂
  kill_prim := (Primrec.ite (Primrec.eq.comp (killed_prim.comp fst (rawWord_prim.comp snd))
    (const true)) (const 1) (const 0)).to₂
  below_prim := upper_prim fst (const d) (fst.comp snd) (fst.comp (snd.comp snd))
    (snd.comp (snd.comp snd))
  above_prim := lower_prim fst (const d) (fst.comp snd) (fst.comp (snd.comp snd))
    (snd.comp (snd.comp snd))

theorem table_sound (f : Fin d → G) (hd : 2 ≤ Fintype.card (Fin d))
    (hs : (Tree.walk f hd).Symmetric) :
    Sound (tableBackend d) (Tree.walk f hd) (tableEnumeration f) (R f) where
  present := R.present f
  virtual := R.virtual
  meet := R.join
  sub h i := R.project h (assignment i)
  fin := by
    intro t a h i
    obtain ⟨q,r,hq,_,π,hπ,rfl,_⟩ := h
    exact ⟨_,R.finite π hq hπ (assignment i)⟩
  detect := by
    intro t a h g
    obtain ⟨q,r,hq,_,π,hπ,rfl,_⟩ := h
    obtain ⟨c,e⟩ := shield_separate π {g}
    obtain ⟨v,l,r⟩ := R.finite π hq hπ c
    refine ⟨Encodable.encode c,_,?_,l,r,mt (e g (Finset.mem_singleton_self g)).mp⟩
    change R f (protect d t (assignment (Encodable.encode c))) _
    rwa [assignment_encode]
  cut := by
    intro t a h B v le l u lo mid hi
    obtain ⟨c,P,k,w,e⟩ := R.slice hs h v le lo mid hi
    refine ⟨Encodable.encode c,P,?_,w,e⟩
    change R f (project d t (assignment (Encodable.encode c))) P
    rwa [assignment_encode]
  kill := by
    intro t a h i
    change (if killed t (rawWord i) then 1 else 0) = _
    unfold Coding.truth tableEnumeration
    split
    · rename_i e
      rw [ite_eq_left ((R.kill h _).mp e)]
    · rename_i e
      rw [ite_eq_right (mt (R.kill h _).mpr e)]
  below := by
    intro t a h u v hv
    obtain ⟨q,r,hq,_,π,hπ,rfl,_⟩ := h
    exact hπ.upper_iff hd u v hs hq hv
  above := by
    intro t a h u v hv
    obtain ⟨q,r,_,_,π,hπ,rfl,_⟩ := h
    exact hπ.lower_iff hd u v hv

theorem backend (f : Fin d → G) (hd : 2 ≤ Fintype.card (Fin d))
    (hs : (Tree.walk f hd).Symmetric) :
    ∃ (D : Backend Table) (P : Table → Subgroup G → Prop),
      Sound D (Tree.walk f hd) (fun n : ℕ =>
        (((Encodable.decode (α := List ℕ) n).getD []).map (padded f)).prod) P :=
  ⟨_,_,table_sound f hd hs⟩

end Cayley.Effective
