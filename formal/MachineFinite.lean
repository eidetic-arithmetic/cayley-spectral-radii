import MachineMaps

/-!
# Initial tables and finite protections

Every marking in the finite wreath model has a table. Erasing every output
leaves the permutation action, hence a finite quotient. Applying this to
the flattened action after a suitable substitution separates any element
that survived in the input model.
-/

namespace Cayley.Effective
open Primrec Transform

variable {d q r : ℕ} {G : Type} [Group G]

/-- Encode the finitely many permutations and free labels without any
computability assumption on the ambient group. -/
def table (s : Fin d → Target q r) : Table :=
  (q, List.ofFn fun i => List.ofFn fun j =>
    (((s i).perm j).val,(FreeGroup.map Fin.val ((s i).label j)).toWord))

@[simp] theorem table_length (s : Fin d → Target q r) : (table s).2.length = d := by
  simp [table]

theorem table_models (s : Fin d → Target q r) : Models (table s) s := by
  refine ⟨rfl,?_⟩
  intro i j
  simp [cell,table,FreeGroup.mk_toWord]

theorem realize (π : G →* Target q r) (s : Fin d → G) :
    ∃ T : Table, T.2.length ≤ d ∧ Models T (π ∘ s) :=
  ⟨table (π ∘ s), (table_length _).le, table_models _⟩

/-- The action on vertices after deleting all free labels. -/
def erase (q r : ℕ) : Target q r →* Target q r :=
  Wreath.map (1 : FreeGroup (Fin r) →* FreeGroup (Fin r))

def wipe (T : Table) : Table :=
  (T.1, T.2.map (fun row => row.map fun c => (c.1, [])))

@[simp] theorem wipe_length (T : Table) : (wipe T).2.length = T.2.length := by simp [wipe]

theorem wipe_prim : Primrec wipe :=
  fst.pair (list_map (g := fun _ (row : List (ℕ × Letters)) => row.map fun c => (c.1,[]))
    snd (list_map (g := fun _ (c : ℕ × Letters) => (c.1, ([] : Letters)))
      snd ((fst.comp snd).pair (const [])).to₂).to₂)

theorem cell_wipe (T : Table) (i j : ℕ) :
    cell (wipe T) i j = ((cell T i j).1,[]) := by
  simp only [cell,wipe,List.getElem?_map]
  cases T.2[i]? with
  | none => simp
  | some row => simp only [Option.map_some,Option.getD_some,List.getElem?_map]; cases row[j]? <;> rfl

theorem Models.wipe {T : Table} {s : Fin d → Target q r} (h : Models T s) :
    Models (Effective.wipe T) (fun i => erase q r (s i)) := by
  refine ⟨h.1,?_⟩
  intro i j
  rw [cell_wipe]
  refine ⟨(h.2 i j).1,?_⟩
  change 1 = FreeGroup.map Fin.val (1 : FreeGroup (Fin r))
  rw [map_one]

theorem erase_finite (π : G →* Target q r) :
    Finite ((erase q r).comp π).range := by
  refine Finite.of_injective (fun x : ((erase q r).comp π).range => x.val.perm) ?_
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ e
  exact Subtype.ext (Wreath.ext (fun i => congrArg (fun p => p i) e) (fun _ => rfl))

theorem erase_index (π : G →* Target q r) : ((erase q r).comp π).ker.FiniteIndex := by
  have := erase_finite π
  infer_instance

private theorem free_virtual (r : ℕ) : V (⊥ : Subgroup (FreeGroup (Fin r))) := by
  let f : FreeGroup (Fin r) →* Wreath Unit (FreeGroup (Fin r)) :=
    Wreath.base.comp (MonoidHom.pi (fun _ : Unit => MonoidHom.id (FreeGroup (Fin r))))
  have inj : Function.Injective f := fun _ _ h => congrArg (fun u => u.label ()) h
  simpa only [f.ker_eq_bot_iff.mpr inj] using V.of_wreath f


/-- A finite quotient of the free coordinates can be expressed by a recipe
whose permutations record all of its information. -/
theorem permutation_recipe {F : Type} [Group F] [Finite F] (f : FreeGroup (Fin r) →* F) :
    ∃ c : Recipe, ∀ a, (morphism c r a).perm = 1 ↔ f a = 1 := by
  classical
  let _ := Fintype.ofFinite F
  let n := Fintype.card F - 1
  have pos : 0 < Fintype.card F := Fintype.card_pos
  let e : F ≃ Fin (n+1) := (Fintype.equivFin F).trans
    (finCongr (show Fintype.card F = n+1 by omega))
  let ρ : F →* Target (n+1) (1+1) := (Wreath.reindex e).comp
    ((Wreath.map (1 : FreeGroup Bool →* FreeGroup (Fin (1+1)))).comp (Wreath.regular F))
  obtain ⟨u,hu⟩ := complete (ρ.comp f)
  refine ⟨(n,1,u),?_⟩
  intro a
  rw [hu,MonoidHom.comp_apply]
  constructor
  · intro hp
    have he : (ρ (f a)).perm (e 1) = e 1 := congrArg (fun p => p (e 1)) hp
    simpa [ρ,Wreath.reindex,Wreath.map,Wreath.regular] using he
  · intro ha
    rw [ha,map_one]
    rfl

def shield (c : Recipe) (q r : ℕ) : Target q r →* Target (q * (c.1+1)) (c.2.1+1) :=
  (erase _ _).comp (projection c q r)

theorem shield_iff (c : Recipe) (g : Target q r) :
    shield c q r g = 1 ↔ (∀ x, g.perm x = x) ∧ ∀ x, (morphism c r (g.label x)).perm = 1 := by
  have step (x : Fin q) (y : Fin (c.1+1)) :
      (shield c q r g).perm (finProdFinEquiv (x,y)) =
        finProdFinEquiv (g.perm x,(morphism c r (g.label x)).perm y) := by
    simp [shield,erase,projection,Wreath.map,Wreath.reindex,Wreath.flatten]
  constructor
  · intro he
    have h (x : Fin q) (y : Fin (c.1+1)) :
        g.perm x = x ∧ (morphism c r (g.label x)).perm y = y := by
      have eq := step x y
      rw [he,Wreath.perm_one] at eq
      exact Prod.mk.inj (finProdFinEquiv.injective eq.symm)
    exact ⟨fun x => (h x 0).1,fun x => Equiv.ext (fun y => (h x y).2)⟩
  · rintro ⟨hp,h⟩
    apply Wreath.ext
    · intro z
      obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective z
      rw [step,hp,h]
      rfl
    · intro z
      rfl

theorem shield_finite (π : G →* Target q r) (c : Recipe) :
    Finite ((shield c q r).comp π).range :=
  erase_finite ((projection c q r).comp π)

theorem shield_index (π : G →* Target q r) (c : Recipe) :
    ((shield c q r).comp π).ker.FiniteIndex :=
  erase_index ((projection c q r).comp π)

theorem shield_le (π : G →* Target q r) (c : Recipe) :
    π.ker ≤ ((shield c q r).comp π).ker := by
  intro x hx
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]

/-- A single finite permutation quotient preserves the word tests on
an arbitrary finite set. All points use the same substitution. -/
theorem shield_separate (π : G →* Target q r) (S : Finset G) :
    ∃ c : Recipe, ∀ g ∈ S, g ∈ ((shield c q r).comp π).ker ↔ g ∈ π.ker := by
  classical
  let A := insert 1 (S.biUnion fun g => Finset.univ.image (π g).label)
  obtain ⟨F,grp,fin,f,_,_,sep⟩ := (free_virtual r).separate A
  obtain ⟨c,hc⟩ := permutation_recipe f
  refine ⟨c,fun g hg => ⟨?_,fun h => shield_le π c h⟩⟩
  intro h
  obtain ⟨p,l⟩ := (shield_iff c (π g)).mp h
  apply Wreath.ext p
  intro x
  have hx : (π g).label x ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
  have e := (hc _).mp (l x)
  have he := (sep _ hx 1 (by simp [A])).mp (e.trans (map_one f).symm)
  simpa using he

theorem shield_detect (π : G →* Target q r) (g : G) (hg : g ∉ π.ker) :
    ∃ c : Recipe, g ∉ ((shield c q r).comp π).ker := by
  obtain ⟨c,hc⟩ := shield_separate π {g}
  exact ⟨c,mt (hc _ (Finset.mem_singleton_self g)).mp hg⟩

def protect (d : ℕ) (T : Table) (c : Recipe) : Table :=
  wipe (project d T c)

@[simp] theorem protect_length (d : ℕ) (T : Table) (c : Recipe) :
    (protect d T c).2.length = d := by simp [protect,project,tabulate]

theorem protect_prim {X : Type} [Primcodable X] {d : X → ℕ} {T : X → Table} {c : X → Recipe}
    (hd : Primrec d) (hT : Primrec T) (hc : Primrec c) :
    Primrec (fun x => protect (d x) (T x) (c x)) :=
  wipe_prim.comp (project_prim hd hT hc)

theorem Models.protect {T : Table} {s : Fin d → Target q r} (h : Models T s) (c : Recipe) :
    Models (Effective.protect d T c) (fun i => shield c q r (s i)) :=
  (project_models h c).wipe

end Cayley.Effective
