import Structure
import MachineWords
import Mathlib.GroupTheory.Perm.Sign

/-!
# Uniform transformations on finite permutation and free-word tables

A generator assignment is given by a list of transpositions and a finite
label table. Indices are read modulo the (positive) declared size. This
gives an actual homomorphism on every input, without a test of kernel
containment. Every homomorphism to the declared wreath product occurs.
-/

namespace Cayley.Effective.Transform

open Primrec
abbrev Swaps := List (ℕ × ℕ)
abbrev Entry := Swaps × List Letters
abbrev Recipe := ℕ × ℕ × List Entry

variable {n m q r d : ℕ}

def value (n a : ℕ) : Fin (n+1) := ⟨a % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

@[simp] theorem value_val (x : Fin (n+1)) : value n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

def perm (n : ℕ) (sw : Swaps) : Equiv.Perm (Fin (n+1)) :=
  (sw.map (fun z => Equiv.swap (value n z.1) (value n z.2))).prod

def swapStep (n : ℕ) (z : ℕ × ℕ) (x : ℕ) : ℕ :=
  if x = z.1 % (n+1) then z.2 % (n+1)
  else if x = z.2 % (n+1) then z.1 % (n+1) else x

def act (n : ℕ) (sw : Swaps) (x : ℕ) : ℕ := sw.foldr (swapStep n) x

theorem act_val (sw : Swaps) (x : Fin (n+1)) :
    act n sw x.val = (perm n sw x).val := by
  induction sw with
  | nil => rfl
  | cons z a ih =>
    change swapStep n z (act n a x.val) = _
    rw [ih]
    change swapStep n z (perm n a x).val =
      (Equiv.swap (value n z.1) (value n z.2) (perm n a x)).val
    simp only [swapStep,Equiv.swap_apply_def,Fin.ext_iff,value]
    split_ifs <;> rfl

theorem perm_rev (sw : Swaps) : perm n sw.reverse = (perm n sw)⁻¹ := by
  induction sw with
  | nil => simp [perm]
  | cons z a ih =>
    simp only [perm,List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,mul_inv_rev] at *
    rw [ih]
    rfl

theorem perm_surjective (n : ℕ) : Function.Surjective (perm n) := by
  intro p
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[],rfl⟩
  | swap_mul p i j _ ih =>
    obtain ⟨sw,rfl⟩ := ih
    exact ⟨(i.val,j.val)::sw, by simp [perm]⟩

def letters (e : Entry) (m x : ℕ) : Letters :=
  (e.2.getD x []).map fun z => (z.1 % (m+1),z.2)

def element (n m : ℕ) (e : Entry) : Target (n+1) (m+1) :=
  ⟨perm n e.1,fun x => FreeGroup.map (value m) (FreeGroup.mk (e.2.getD x.val []))⟩

theorem letters_spec (e : Entry) (x : Fin (n+1)) :
    FreeGroup.mk (letters e m x.val) = FreeGroup.map Fin.val ((element n m e).label x) := by
  simp [letters,element,List.map_map,Function.comp_def,value]

theorem element_surjective (n m : ℕ) : Function.Surjective (element n m) := by
  intro g
  obtain ⟨sw,hsw⟩ := perm_surjective n g.perm
  let out (x : Fin (n+1)) := (FreeGroup.map Fin.val (g.label x)).toWord
  refine ⟨(sw,List.ofFn out),Wreath.ext (fun x => congrArg (fun f => f x) hsw) ?_⟩
  intro x
  have e : value m ∘ (Fin.val : Fin (m+1) → ℕ) = id := funext value_val
  have get {k : ℕ} (f : Fin k → Letters) (x : Fin k) :
      (List.ofFn f).getD x.val [] = f x := by simp [List.getD]
  change FreeGroup.map (value m) (FreeGroup.mk ((List.ofFn out).getD x.val [])) = g.label x
  rw [get]
  unfold out
  rw [FreeGroup.mk_toWord,FreeGroup.map.comp,e,FreeGroup.map.id]

def generator (c : Recipe) (i : ℕ) : Target (c.1+1) (c.2.1+1) :=
  element c.1 c.2.1 (c.2.2.getD i ([],[]))

def morphism (c : Recipe) (r : ℕ) : FreeGroup (Fin r) →* Target (c.1+1) (c.2.1+1) :=
  (FreeGroup.lift (generator c)).comp (FreeGroup.map Fin.val)

/-- The raw second-stage parameters cover every homomorphism on the free
coordinates. The two natural number sizes are stored minus one. -/
theorem complete (f : FreeGroup (Fin r) →* Target (n+1) (m+1)) :
    ∃ codes : List Entry, morphism (n,m,codes) r = f := by
  choose a ha using fun i : Fin r => element_surjective n m (f (FreeGroup.of i))
  refine ⟨List.ofFn a,?_⟩
  apply FreeGroup.ext_hom
  intro i
  simp [morphism,generator,List.getD,ha]


def step (c : Recipe) (a : ℕ × Bool) (j : ℕ) : ℕ × Letters :=
  let e := c.2.2.getD a.1 ([],[])
  if a.2 then (act c.1 e.1 j,letters e c.2.1 j)
  else
    let x := act c.1 e.1.reverse j
    (x,FreeGroup.invRev (letters e c.2.1 x))

def signed (c : Recipe) (a : ℕ × Bool) : Target (c.1+1) (c.2.1+1) :=
  bif a.2 then generator c a.1 else (generator c a.1)⁻¹

theorem step_spec (c : Recipe) (a : ℕ × Bool) (j : Fin (c.1+1)) :
    (step c a j.val).1 = ((signed c a).perm j).val ∧
    FreeGroup.mk (step c a j.val).2 = FreeGroup.map Fin.val ((signed c a).label j) := by
  obtain ⟨i,b⟩ := a
  cases b
  · simp only [step,signed,Bool.false_eq_true,ite_false,Bool.cond_false,act_val,perm_rev,
      Wreath.perm_inv,Wreath.label_inv,map_inv,←FreeGroup.inv_mk]
    exact ⟨rfl,congrArg Inv.inv (letters_spec _ _)⟩
  · simp only [step,signed,ite_true,Bool.cond_true]
    exact ⟨act_val _ _,letters_spec _ _⟩

def appendStep (c : Recipe) (z : ℕ × Letters) (a : ℕ × Bool) : ℕ × Letters :=
  let e := step c a z.1
  (e.1,z.2 ++ e.2)

def run (c : Recipe) (w : Letters) (j : ℕ) : ℕ × Letters :=
  w.foldl (appendStep c) (j,[])

theorem fold_spec (c : Recipe) (w : Letters) (j : Fin (c.1+1)) (l : Letters) :
    let z := w.foldl (appendStep c) (j.val,l)
    let g := (w.map (signed c)).prod
    z.1 = (g.perm j).val ∧ FreeGroup.mk z.2 =
      FreeGroup.mk l * FreeGroup.map Fin.val (g.label j) := by
  induction w generalizing j l with
  | nil => simp
  | cons a w ih =>
    obtain ⟨p,e⟩ := step_spec c a j
    simp only [List.map_cons,List.foldl_cons,appendStep,p,List.prod_cons,Wreath.perm_mul,
      Wreath.cocycle,map_mul]
    have h := ih ((signed c a).perm j) (l ++ (step c a j.val).2)
    simpa only [← FreeGroup.mul_mk,e,mul_assoc] using h

theorem run_spec (c : Recipe) (w : Letters) (j : Fin (c.1+1)) :
    let g := FreeGroup.lift (generator c) (FreeGroup.mk w)
    (run c w j.val).1 = (g.perm j).val ∧
      FreeGroup.mk (run c w j.val).2 = FreeGroup.map Fin.val (g.label j) := by
  rw [FreeGroup.lift_mk]
  have H := fold_spec c w j []
  simp only [show FreeGroup.mk ([] : Letters) = 1 from rfl,one_mul] at H
  exact H

section Primitive
variable {X : Type} [Primcodable X] {a b i j : X → ℕ} {sw : X → Swaps}
    {e : X → Entry} {w : X → Letters} {z : X → ℕ × Bool} {c : X → Recipe}

theorem swapStep_prim {u : X → ℕ × ℕ} (ha : Primrec a) (hu : Primrec u) (hj : Primrec j) :
    Primrec fun x => swapStep (a x) (u x) (j x) := by
  have l := nat_mod.comp (fst.comp hu) (succ.comp ha)
  have r := nat_mod.comp (snd.comp hu) (succ.comp ha)
  exact Primrec.ite (Primrec.eq.comp hj l) r (Primrec.ite (Primrec.eq.comp hj r) l hj)

theorem act_prim (ha : Primrec a) (hs : Primrec sw) (hj : Primrec j) :
    Primrec fun x => act (a x) (sw x) (j x) :=
  list_foldr (h := fun x => Function.uncurry (swapStep (a x))) hs hj
    (swapStep_prim (ha.comp fst) (fst.comp snd) (snd.comp snd)).to₂

theorem letters_prim (he : Primrec e) (hb : Primrec b) (hj : Primrec j) :
    Primrec fun x => letters (e x) (b x) (j x) :=
  list_map (g := fun x (z : ℕ × Bool) => (z.1 % (b x+1),z.2))
    ((list_getD []).comp (snd.comp he) hj)
    ((nat_mod.comp (fst.comp snd) (succ.comp (hb.comp fst))).pair (snd.comp snd)).to₂

theorem invRev_prim : Primrec (FreeGroup.invRev (α := ℕ)) :=
  list_reverse.comp (list_map (g := fun _ (z : ℕ × Bool) => (z.1,!z.2)) Primrec.id
    ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂)

theorem step_prim (hc : Primrec c) (hz : Primrec z) (hj : Primrec j) :
    Primrec fun x => step (c x) (z x) (j x) := by
  have he := (list_getD (([],[]) : Entry)).comp (snd.comp (snd.comp hc)) (fst.comp hz)
  have hn := fst.comp hc
  have hm := fst.comp (snd.comp hc)
  have forward := act_prim hn (fst.comp he) hj
  have back := act_prim hn (list_reverse.comp (fst.comp he)) hj
  exact Primrec.ite (Primrec.eq.comp (snd.comp hz) (const true))
    (forward.pair (letters_prim he hm hj))
    (back.pair (invRev_prim.comp (letters_prim he hm back)))

theorem appendStep_prim {l : X → ℕ × Letters}
    (hc : Primrec c) (hl : Primrec l) (hz : Primrec z) :
    Primrec fun x => appendStep (c x) (l x) (z x) := by
  have e := step_prim hc hz (fst.comp hl)
  exact (fst.comp e).pair (list_append.comp (snd.comp hl) (snd.comp e))

theorem run_prim (hc : Primrec c) (hw : Primrec w) (hj : Primrec j) :
    Primrec fun x => run (c x) (w x) (j x) :=
  list_foldl (h := fun x => Function.uncurry (appendStep (c x))) hw (hj.pair (const []))
    (appendStep_prim (hc.comp fst) (fst.comp snd) (snd.comp snd)).to₂

end Primitive

/-- Build a rectangular table in increasing row and vertex order. -/
def tabulate (d q : ℕ) (f : ℕ → ℕ → ℕ × Letters) : Table :=
  (q,(List.range d).map fun i => (List.range q).map (f i))

theorem tabulate_cell (f : ℕ → ℕ → ℕ × Letters) {i j : ℕ} (hi : i < d) (hj : j < q) :
    cell (tabulate d q f) i j = f i j := by
  simp [cell,tabulate,hi,hj]

theorem tabulate_prim {X : Type} [Primcodable X] {d q : X → ℕ}
    {f : X → ℕ → ℕ → ℕ × Letters} (hd : Primrec d) (hq : Primrec q)
    (hf : Primrec (fun z : X × ℕ × ℕ => f z.1 z.2.1 z.2.2)) :
    Primrec (fun x => tabulate (d x) (q x) (f x)) := by
  refine hq.pair (list_map (g := fun x i => (List.range (q x)).map (f x i))
    (list_range.comp hd) ?_)
  exact (list_map (g := fun y : X × ℕ => f y.1 y.2)
    (list_range.comp (hq.comp fst))
    (hf.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂).to₂


def projectCell (t : Table) (c : Recipe) (i j : ℕ) : ℕ × Letters :=
  let n := c.1 + 1
  let a := cell t i (j / n)
  let b := run c a.2 (j % n)
  (b.1 + n * a.1,b.2)

def project (d : ℕ) (t : Table) (c : Recipe) : Table :=
  tabulate d (t.1 * (c.1 + 1)) (projectCell t c)

theorem projectCell_prim {X : Type} [Primcodable X]
    {t : X → Table} {c : X → Recipe} {i j : X → ℕ}
    (ht : Primrec t) (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => projectCell (t x) (c x) (i x) (j x)) := by
  have hn := succ.comp (fst.comp hc)
  have a := cell_prim ht hi (nat_div.comp hj hn)
  have b := run_prim hc (snd.comp a) (nat_mod.comp hj hn)
  exact (nat_add.comp (fst.comp b) (nat_mul.comp hn (fst.comp a))).pair (snd.comp b)

theorem project_prim {X : Type} [Primcodable X] {d : X → ℕ} {t : X → Table} {c : X → Recipe}
    (hd : Primrec d) (ht : Primrec t) (hc : Primrec c) :
    Primrec (fun x => project (d x) (t x) (c x)) :=
  tabulate_prim (f := fun x => projectCell (t x) (c x))
    hd (nat_mul.comp (fst.comp ht) (succ.comp (fst.comp hc)))
    (projectCell_prim (ht.comp fst) (hc.comp fst) (fst.comp snd) (snd.comp snd))

def projection (c : Recipe) (q r : ℕ) : Target q r →* Target (q * (c.1+1)) (c.2.1+1) :=
  (Wreath.reindex finProdFinEquiv).comp (Wreath.flatten.comp (Wreath.map (morphism c r)))

theorem reindex_perm {X Y H : Type} [Group H] (e : X ≃ Y) (g : Wreath X H) (x : X) :
    ((Wreath.reindex e) g).perm (e x) = e (g.perm x) := by
  change e (g.perm (e.symm (e x))) = _
  rw [Equiv.symm_apply_apply]

theorem reindex_label {X Y H : Type} [Group H] (e : X ≃ Y) (g : Wreath X H) (x : X) :
    ((Wreath.reindex e) g).label (e x) = g.label x := by
  change g.label (e.symm (e x)) = _
  rw [Equiv.symm_apply_apply]

theorem project_models {t : Table} {s : Fin d → Target q r}
    (h : Models t s) (c : Recipe) :
    Models (project d t c) (fun i => projection c q r (s i)) := by
  refine ⟨congrArg (· * (c.1+1)) h.1,?_⟩
  intro i j
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
  have lt : (finProdFinEquiv (x,y)).val < t.1 * (c.1+1) := h.1.symm ▸ (finProdFinEquiv (x,y)).isLt
  rw [project,tabulate_cell _ i.isLt lt]
  have div : (finProdFinEquiv (x,y)).val / (c.1+1) = x.val :=
    congrArg (fun p => p.1.val) (finProdFinEquiv.symm_apply_apply (x,y))
  have mod : (finProdFinEquiv (x,y)).val % (c.1+1) = y.val :=
    congrArg (fun p => p.2.val) (finProdFinEquiv.symm_apply_apply (x,y))
  obtain ⟨p,l⟩ := h.2 i x
  have hl := run_spec c (cell t i.val x.val).2 y
  rw [l] at hl
  obtain ⟨u,v⟩ := hl
  simp only [projectCell,div,mod,p,u,v,projection,MonoidHom.comp_apply,
    reindex_perm,reindex_label]
  exact ⟨rfl,rfl⟩

theorem project_kernel {G : Type} [Group G] (π : G →* Target q r) (c : Recipe) :
    ((projection c q r).comp π).ker = ((Wreath.map (morphism c r)).comp π).ker := by
  unfold projection
  rw [MonoidHom.comp_assoc, MonoidHom.ker_comp_of_injective _ _ (Wreath.reindex_injective _),
    MonoidHom.comp_assoc,MonoidHom.ker_comp_of_injective _ _ Wreath.flatten_injective]


/-- Disjoint blocks realize intersection. The free alphabets can reuse
indices since a vertex in one block never enters the other. -/
def joinCell (t u : Table) (i j : ℕ) : ℕ × Letters :=
  if j < t.1 then cell t i j
  else
    let b := cell u i (j - t.1)
    (t.1 + b.1,b.2)

def join (d : ℕ) (t u : Table) : Table :=
  tabulate d (t.1 + u.1) (joinCell t u)

theorem joinCell_prim {X : Type} [Primcodable X]
    {t u : X → Table} {i j : X → ℕ}
    (ht : Primrec t) (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => joinCell (t x) (u x) (i x) (j x)) := by
  have b := cell_prim hu hi (nat_sub.comp hj (fst.comp ht))
  exact Primrec.ite (nat_lt.comp hj (fst.comp ht)) (cell_prim ht hi hj)
    ((nat_add.comp (fst.comp ht) (fst.comp b)).pair (snd.comp b))

theorem join_prim {X : Type} [Primcodable X] {d : X → ℕ} {t u : X → Table}
    (hd : Primrec d) (ht : Primrec t) (hu : Primrec u) :
    Primrec (fun x => join (d x) (t x) (u x)) :=
  tabulate_prim (f := fun x => joinCell (t x) (u x))
    hd (nat_add.comp (fst.comp ht) (fst.comp hu))
    (joinCell_prim (ht.comp fst) (hu.comp fst) (fst.comp snd) (snd.comp snd))

def extend (q : ℕ) (e : r ≤ m) : Target q r →* Target q m :=
  Wreath.map (FreeGroup.map (Fin.castLE e))

theorem extend_injective (q : ℕ) (e : r ≤ m) : Function.Injective (extend q e) :=
  Wreath.map_injective (FreeGroup.map_injective (fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)))

theorem extend_label (e : r ≤ m) (g : Target q r) (x : Fin q) :
    FreeGroup.map Fin.val ((extend q e g).label x) = FreeGroup.map Fin.val (g.label x) := by
  change FreeGroup.map Fin.val (FreeGroup.map (Fin.castLE e) (g.label x)) = _
  rw [FreeGroup.map.comp]
  rfl

def combine (q r n m : ℕ) :
    Target q r × Target n m →* Target (q+n) (max r m) :=
  (Wreath.reindex finSumFinEquiv).comp (Wreath.blocks.comp
    ((extend q (le_max_left r m)).prodMap (extend n (le_max_right r m))))

theorem combine_injective : Function.Injective (combine q r n m) := by
  intro a b e
  have h := Wreath.blocks_injective (Wreath.reindex_injective finSumFinEquiv e)
  exact Prod.ext (extend_injective _ (le_max_left r m) (congrArg Prod.fst h))
    (extend_injective _ (le_max_right r m) (congrArg Prod.snd h))

theorem join_models {t u : Table} {s : Fin d → Target q r} {w : Fin d → Target n m}
    (ht : Models t s) (hu : Models u w) :
    Models (join d t u) (fun i => combine q r n m (s i,w i)) := by
  refine ⟨congrArg₂ Nat.add ht.1 hu.1,?_⟩
  intro i j
  have lt : j.val < t.1 + u.1 := by rw [ht.1,hu.1]; exact j.isLt
  rw [join,tabulate_cell _ i.isLt lt]
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective j
  simp only [combine,MonoidHom.comp_apply,reindex_perm,reindex_label]
  cases x with
  | inl x =>
    change (joinCell t u i.val x.val).1 = ((s i).perm x).val ∧
      FreeGroup.mk (joinCell t u i.val x.val).2 =
        FreeGroup.map Fin.val ((extend q (le_max_left r m) (s i)).label x)
    rw [joinCell,ht.1,ite_eq_left x.isLt,extend_label]
    exact ht.2 i x
  | inr x =>
    change (joinCell t u i.val (q+x.val)).1 = q + ((w i).perm x).val ∧
      FreeGroup.mk (joinCell t u i.val (q+x.val)).2 =
        FreeGroup.map Fin.val ((extend n (le_max_right r m) (w i)).label x)
    rw [joinCell,ht.1,ite_eq_right (by omega),Nat.add_sub_cancel_left,extend_label]
    exact ⟨congrArg (q + ·) (hu.2 i x).1,(hu.2 i x).2⟩

theorem join_kernel {G : Type} [Group G] (π : G →* Target q r) (ρ : G →* Target n m) :
    ((combine q r n m).comp (π.prod ρ)).ker = π.ker ⊓ ρ.ker := by
  rw [MonoidHom.ker_comp_of_injective _ _ combine_injective, MonoidHom.ker_prod]

end Cayley.Effective.Transform
