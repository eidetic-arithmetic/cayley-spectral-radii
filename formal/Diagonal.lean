import BridgeAssembly
import Norm
import Structure
import Powering
import Extension
import Interval

/-!
# A finite list of near-invariant probes with a diagonal ball bound

All lengths through N are included in the list before any coefficients
are chosen. A class is charged by projection to just its own coordinate.
A final finite coordinate separates the entire ball.
-/

noncomputable section

namespace Cayley.Diagonal

open Prefix Routing Convolution Finset
open scoped Classical

abbrev Free (r : ℕ) := FreeGroup (Fin r)

/-- The probe retains its actual ambient regular test. -/
structure Probe (r k L : ℕ) where
  n : ℕ
  m : ℕ
  b : ℕ
  posM : 0 < m
  posB : 0 < b
  φ : Free r →* Wreath (Routing.Space (Fin (n+1)) (Residues b))
    (ProductGroup (Fin (n+1)) (Residues m))
  test : HasTest φ k L

variable {r n N k L : ℕ}

abbrev Probe.Target (P : Probe r k L) :=
  Wreath (Routing.Space (Fin (P.n+1)) (Residues P.b))
    (ProductGroup (Fin (P.n+1)) (Residues P.m))

abbrev Colors (r n k L : ℕ) := Prefix.Record r ((bits r+9)*(n+1)^3) k L

def charge (r n k : ℕ) : ℝ := k + 1 + k * Real.sqrt (((2*r)^(n/k) : ℕ) : ℝ)

/-- The tests and their whole-support estimates for a fixed sphere. -/
structure Layer (r n k L : ℕ) where
  color : Words r n → Colors r n k L
  probe : ∀ c, (∃ w, color w = c) → Probe r k L
  bound : ∀ c h (S : Finset (Words r n)), (∀ w ∈ S, color w = c) →
    Bound S (fun w => (probe c h).φ (FreeGroup.mk w.val)) (charge r n k)

theorem layer_exists (r n k L : ℕ) [NeZero r] (hk : 2 ≤ k) (hl : 2 ≤ L)
    (hn : (k-1)*L+k ≤ n) : Nonempty (Layer r n k L) := by
  obtain ⟨m,ds,s,color,hm,inj,len,sizes,_,each⟩ := simultaneous_tests r n k L hk hl hn
  let data (c : Colors r n k L) (h : ∃ w, color w = c) := (each c h).choose
  let probe (c : Colors r n k L) (h : ∃ w, color w = c) : Probe r k L :=
    ⟨n,m,c.1.val+1,by omega,Nat.succ_pos _,(data c h).φ,(each c h).choose_spec⟩
  refine ⟨⟨color,probe,?_⟩⟩
  intro c h S sub f
  let R := data c h
  refine (Convolution.label_bound S (fun w => R.φ (FreeGroup.mk w.val)) f
    (origin s.tag) R.terminal (fun w hw => R.common w (sub w hw))).trans ?_
  have b := R.label_bound inj len sizes S sub (fun w => (‖f w‖ : ℂ))
  simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), charge] using b

section Support

variable {A B G H : Type} [Group G] [Group H] {S : Finset A} {D E : ℝ}

lemma raise_bound {g : A → G} (h : Bound S g D) (de : D ≤ E) : Bound S g E :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right de (Real.sqrt_nonneg _))

lemma bound_empty (g : A → G) (D : ℝ) : Bound ∅ g D := by
  intro f
  simp [pushOp]

/-- Pull a whole-support estimate back along a projection, even when
several group elements project to the same group element. -/
theorem projection (q : G →* H) (g : A → G) (h : Bound S (q ∘ g) D) :
    Bound S g D := by
  intro f
  refine (quotient_bound q S g f).trans ?_
  simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    using h (fun i => (‖f i‖ : ℂ))

/-- Reindex by the reduced words themselves. Injectivity is only required
on the finite coefficient support. -/
lemma reindex [DecidableEq B] (g : A → G) (h : B → G) (j : A → B)
    (one : Set.InjOn j S) (eq : ∀ a ∈ S, h (j a) = g a)
    (b : Bound (S.image j) h D) : Bound S g D := by
  intro f
  let c (y : B) := if hy : ∃ a ∈ S, j a = y then f hy.choose else 0
  have val (a) (ha : a ∈ S) : c (j a) = f a := by
    let hc : ∃ z ∈ S, j z = j a := ⟨a,ha,rfl⟩
    dsimp [c]
    rw [dite_eq_left hc]
    exact congrArg f (one hc.choose_spec.1 ha hc.choose_spec.2)
  have op : pushOp (S.image j) h c = pushOp S g f := by
    unfold pushOp
    rw [Finset.sum_image one]
    exact Finset.sum_congr rfl fun w hw => by rw [val w hw,eq w hw]
  have mass : (∑ y ∈ S.image j, ‖c y‖^2) = ∑ a ∈ S, ‖f a‖^2 := by
    rw [Finset.sum_image one]
    exact Finset.sum_congr rfl fun w hw => by rw [val w hw]
  simpa only [op,mass] using b c

/-- Charge each fiber separately. No bound is required on the sizes of the
fibers. The elementary triangle inequality suffices for polynomial loss. -/
lemma partition_bound [Fintype B] [DecidableEq B] (g : A → G) (tag : A → B)
    (hD : 0 ≤ D) (bound : ∀ i, Bound (S.filter fun a => tag a = i) g D) :
    Bound S g (Fintype.card B * D) := by
  intro f
  let sub (i : B) := S.filter fun a => tag a = i
  have e : pushOp S g f = ∑ i, pushOp (sub i) g f :=
    (Finset.sum_fiberwise S tag (fun a => f a • rightRegular (g a))).symm
  rw [e]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : B, D * Real.sqrt (∑ a ∈ S, ‖f a‖^2) := by
      apply sum_le_sum
      intro i _
      apply (bound i f).trans
      apply mul_le_mul_of_nonneg_left _ hD
      exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sq_nonneg _))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma elementary (S : Finset A) (g : A → G) : Bound S g S.card := by
  intro f
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ S, Real.sqrt (∑ a ∈ S, ‖f a‖^2) := by
      apply sum_le_sum
      intro i hi
      have hn : ‖rightRegular (g i)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x
        rw [Walk.rightRegular_norm,one_mul]
      rw [norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) hn).trans ?_
      exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun a => ‖f a‖^2)
        (fun _ _ => sq_nonneg _) hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Support


section Spheres

variable {I : Type} (ps : I → Probe r k L) (m : ℕ)

abbrev Ambient := Residues m × (∀ i, (ps i).Target)

/-- The last finite coordinate is written first to simplify projections. -/
def joint : Free r →* Ambient ps m :=
  (project m).prod (MonoidHom.pi fun i => (ps i).φ)

def coordinate (i : I) : Ambient ps m →* (ps i).Target :=
  (Pi.evalMonoidHom (fun i => (ps i).Target) i).comp (MonoidHom.snd _ _)

@[simp] lemma joint_apply (i : I) (g : Free r) :
    coordinate ps m i (joint ps m g) = (ps i).φ g := rfl

lemma coordinate_bound (i : I) (S : Finset (Words r n))
    (b : Bound S (fun w => (ps i).φ (FreeGroup.mk w.val)) (charge r n k)) :
    Bound S (fun w => joint ps m (FreeGroup.mk w.val)) (charge r n k) :=
  projection (coordinate ps m i) _ b

def count (r n k L : ℕ) := ((bits r+9)*(n+1)^3)^(8*k+1) * (2*r)^((k-1)*L)

def width (r N k L : ℕ) : ℝ :=
  ((2*r : ℕ) : ℝ)^((k-1)*L+k) + count r N k L * charge r N k

def cost (r N k L : ℕ) : ℝ := ((N+1 : ℕ) : ℝ) * width r N k L

theorem count_le (h : n ≤ N) :
    Fintype.card (Colors r n k L) ≤ count r N k L := by
  apply (record_count _ _ _ _).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)) _)

theorem charge_le [NeZero r] (h : n ≤ N) : charge r n k ≤ charge r N k := by
  unfold charge
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right
    (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne _))) (Nat.div_le_div_right h))

/-- A class member points to its test in a larger list. Equality of the
bundled tests transports the estimate including its dependent target. -/
lemma included (P Q : Probe r k L) (h : P = Q) (S : Finset (Words r n))
    (b : Bound S (fun w => Q.φ (FreeGroup.mk w.val)) (charge r n k)) :
    Bound S (fun w => P.φ (FreeGroup.mk w.val)) (charge r n k) := by
  subst P
  exact b

lemma layer_bound (A : Layer r n k L)
    (inside : ∀ c h, ∃ i, ps i = A.probe c h) (S : Finset (Words r n)) :
    Bound S (fun w => joint ps m (FreeGroup.mk w.val))
      (Fintype.card (Colors r n k L) * charge r n k) := by
  apply partition_bound _ A.color (by unfold charge; positivity)
  intro c
  by_cases h : ∃ w, A.color w = c
  · obtain ⟨i,e⟩ := inside c h
    apply coordinate_bound ps m i
    apply included _ _ e
    exact A.bound c h _ (fun _ hw => (mem_filter.mp hw).2)
  · rw [show S.filter (fun w => A.color w = c) = ∅ by
          exact filter_eq_empty_iff.mpr (fun w _ hw => h ⟨w,hw⟩)]
    exact bound_empty _ _

/-- Convert the homogeneous coefficient support to reduced words of one
fixed length without requiring an inhabitant for an empty sphere. -/
lemma word_index {S : Finset (Free r)} (hne : S.Nonempty)
    (h : ∀ g ∈ S, g.toWord.length = n) :
    ∃ j : Free r → Words r n, Set.InjOn j S ∧ ∀ g ∈ S, FreeGroup.mk (j g).val = g := by
  obtain ⟨g,hg⟩ := hne
  let z : Words r n := ⟨g.toWord,h _ hg,FreeGroup.isReduced_toWord⟩
  let j (a : Free r) : Words r n :=
    if ha : a ∈ S then ⟨a.toWord,h a ha,FreeGroup.isReduced_toWord⟩ else z
  have eq (a) (ha : a ∈ S) : FreeGroup.mk (j a).val = a := by
    unfold j
    rw [dite_eq_left ha]
    exact FreeGroup.mk_toWord
  refine ⟨j,?_,eq⟩
  intro a ha b hb e
  exact (eq a ha).symm.trans ((congrArg (fun w : Words r n =>
    FreeGroup.mk w.val) e).trans (eq b hb))

lemma sphere_card {S : Finset (Free r)} (h : ∀ g ∈ S, g.toWord.length = n) :
    S.card ≤ (2*r)^n := by
  rcases S.eq_empty_or_nonempty with e|hne
  · simp [e]
  obtain ⟨j,one,_⟩ := word_index hne h
  let array (w : Words r n) : Fin n → Letter r :=
    fun i => w.val.get (Fin.cast w.property.1.symm i)
  have left (w : Words r n) : List.ofFn (array w) = w.val := by
    obtain ⟨w,e,_⟩ := w
    apply List.ext_getElem
    · simp [e]
    · intro i hi hi'
      simp [array]
  have e : S.card ≤ (univ : Finset (Fin n → Letter r)).card := by
    apply card_le_card_of_injOn (array ∘ j) (fun _ _ => mem_univ _)
    intro a ha b hb ee
    apply one ha hb
    apply Subtype.ext
    exact (left (j a)).symm.trans ((congrArg List.ofFn ee).trans (left (j b)))
  simpa [Fintype.card_fun,Letter,mul_comm r] using e

lemma sphere_bound [NeZero r] (hn : n ≤ N)
    (layers : (k-1)*L+k ≤ n → ∃ A : Layer r n k L,
      ∀ c h, ∃ i, ps i = A.probe c h)
    (S : Finset (Free r)) (h : ∀ g ∈ S, g.toWord.length = n) :
    Bound S (joint ps m) (width r N k L) := by
  rcases S.eq_empty_or_nonempty with e|hne
  · rw [e]; exact bound_empty _ _
  by_cases big : (k-1)*L+k ≤ n
  · obtain ⟨A,inside⟩ := layers big
    obtain ⟨j,one,eq⟩ := word_index hne h
    have b := layer_bound ps m A inside (S.image j)
    have bigBound := reindex (joint ps m) (fun w : Words r n => joint ps m (FreeGroup.mk w.val))
      j one (fun g hg => congrArg (joint ps m) (eq g hg)) b
    exact raise_bound bigBound (by
      unfold width
      apply le_add_of_nonneg_of_le (by positivity)
      exact mul_le_mul (Nat.cast_le.mpr (count_le hn)) (charge_le hn)
        (by unfold charge; positivity) (by positivity))
  · refine raise_bound (elementary S (joint ps m)) ?_
    unfold width
    apply le_add_of_le_of_nonneg _ (by unfold charge; positivity)
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr ((sphere_card h).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne _))) (by omega)))

end Spheres

lemma probe_list [NeZero r] (hk : 2 ≤ k) (hl : 2 ≤ L) (N : ℕ) :
    ∃ (I : Type) (ps : I → Probe r k L), Finite I ∧
      ∀ n ≤ N, (k-1)*L+k ≤ n → ∃ A : Layer r n k L,
        ∀ c h, ∃ i, ps i = A.probe c h := by
  let Long := {n : Fin (N+1) // (k-1)*L+k ≤ n.val}
  let A (i : Long) : Layer r i.val.val k L :=
    Classical.choice (layer_exists _ _ _ _ hk hl i.property)
  let I := Σ i : Long, {c : Colors r i.val.val k L // ∃ w, (A i).color w = c}
  let ps (x : I) := (A x.1).probe x.2.val x.2.property
  refine ⟨I,ps,inferInstance,?_⟩
  intro n hi big
  let i : Long := ⟨⟨n, Nat.lt_succ_of_le hi⟩, big⟩
  exact ⟨A i,fun c h => ⟨⟨i,⟨c,h⟩⟩,rfl⟩⟩

theorem Probe.virtual (P : Probe r k L) : V P.φ.ker := by
  have : NeZero P.b := ⟨P.posB.ne'⟩
  have : NeZero P.m := ⟨P.posM.ne'⟩
  exact V.of_probe P.φ

/-- Free-group diagonal estimate on the entire radius-N ball. Each test
is part of the probe's data. The extra projection is finite and injective
on the ball. None of the choices depends on the input coefficients. -/
theorem ball (r k L N : ℕ) [NeZero r] (hk : 2 ≤ k) (hl : 2 ≤ L) :
    ∃ (I : Type) (ps : I → Probe r k L) (m : ℕ),
      Finite I ∧ 2 ≤ m ∧ Set.InjOn (project (r := r) m) {g | g.toWord.length ≤ N} ∧
      ∀ (S : Finset (Free r)), (∀ g ∈ S, g.toWord.length ≤ N) →
        Bound S (joint ps m) (cost r N k L) := by
  obtain ⟨I,ps,fin,layers⟩ := probe_list (r := r) hk hl N
  obtain ⟨m,hm,inj⟩ := ball_separation r N
  refine ⟨I,ps,m,fin,hm,inj,?_⟩
  intro S h
  let len (g : Free r) : Fin (N+1) :=
    ⟨min g.toWord.length N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  rw [cost,← Fintype.card_fin (N+1)]
  apply partition_bound _ len (by unfold width charge; positivity)
  intro i
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  apply sphere_bound ps m hi (layers i.val hi)
  intro g hg
  obtain ⟨mem,eq⟩ := mem_filter.mp hg
  exact (min_eq_left (h g mem)).symm.trans (congrArg Fin.val eq)


section Outer
variable {G I J : Type} [Group G] [Fintype I] {q K : ℕ}
    (μ : Walk G I) (π : G →* Wreath (Fin q) (Free r))

/-- The outer permutation selects the next label. In particular none of
the labels of an n-step product can grow by more than n times the one-step
bound, even when permutations move every coordinate. -/
theorem word_length (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K)
    (w : Fin n → I) (x : Fin q) :
    ((π (μ.word w)).label x).toWord.length ≤ K * n := by
  induction n generalizing x with
  | zero => simp [Walk.word]
  | succ n ih =>
    have e : μ.word w = μ.step (w 0) * μ.word (fun i : Fin n => w i.succ) := by
      simp [Walk.word,List.ofFn_succ]
    rw [e,map_mul,Wreath.cocycle,Nat.mul_succ,add_comm (K*n)]
    apply (FreeGroup.toWord_mul_sublist _ _).length_le.trans
    rw [List.length_append]
    exact Nat.add_le_add (hK _ _) (ih _ _)

variable (ps : J → Probe r k L) (m : ℕ)

def outer {A : Type} [Group A] (ψ : Free r →* A) :=
  (Wreath.map ψ).comp π

lemma outer_mem {A : Type} [Group A] (ψ : Free r →* A) (g : G) :
    g ∈ (outer π ψ).ker ↔
      (∀ x, (π g).perm x = x) ∧ (∀ x, ψ ((π g).label x) = 1) := by
  constructor
  · intro h
    change outer π ψ g = 1 at h
    exact ⟨fun x => congrArg (fun y => y.perm x) h,
      fun x => congrArg (fun y => y.label x) h⟩
  · rintro ⟨a,b⟩
    apply Wreath.ext
    · exact a
    · exact b

theorem joint_mem (g : G) :
    g ∈ (outer π (joint ps m)).ker ↔
      g ∈ (outer π (project m)).ker ∧ ∀ i, g ∈ (outer π (ps i).φ).ker := by
  simp only [outer_mem]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨⟨p,fun x => congrArg Prod.fst (h x)⟩,fun i =>
      ⟨p,fun x => congrArg (fun y => y.2 i) (h x)⟩⟩
  · rintro ⟨⟨p,h⟩,f⟩
    exact ⟨p,fun x => Prod.ext (h x) (funext fun i => (f i).2 x)⟩

lemma fold_mem (l : List (Subgroup G)) (A : Subgroup G) (g : G) :
    g ∈ l.foldl (· ⊓ ·) A ↔ g ∈ A ∧ ∀ P ∈ l, g ∈ P := by
  induction l generalizing A with
  | nil => simp
  | cons P l ih => simp [ih,and_assoc]

variable [Fintype J]

def kernels : List (Subgroup G) :=
  (outer π (project m)).ker ::
    (univ : Finset J).toList.map fun i => (outer π (ps i).φ).ker

lemma kernels_mem (P : Subgroup G) :
    P ∈ kernels π ps m ↔ P = (outer π (project m)).ker ∨
      ∃ i, (outer π (ps i).φ).ker = P := by
  simp [kernels]

/-- This is the actual intersection of the individual tested kernels. -/
theorem kernels_fold :
    (kernels π ps m).foldl (· ⊓ ·) ⊤ = (outer π (joint ps m)).ker := by
  ext g
  rw [fold_mem,joint_mem]
  simp [kernels]

theorem Probe.outer_virtual (P : Probe r k L) : V (outer π P.φ).ker := by
  have : NeZero P.b := ⟨P.posB.ne'⟩
  have : NeZero P.m := ⟨P.posM.ne'⟩
  exact V.of_outer_probe _

theorem cost_nonneg (r N k L : ℕ) : 0 ≤ cost r N k L := by
  unfold cost width charge
  positivity

omit [Fintype J] in
theorem outer_close (hs : μ.Symmetric) (hq : 0 < q) (hn : 0 < n)
    (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K)
    (hb : ∀ S : Finset (Free r), (∀ g ∈ S, g.toWord.length ≤ K*n) →
      Bound S (joint ps m) (cost r (K*n) k L))
    {ε : ℝ} (he : 0 < ε)
    (small : Real.sqrt (q.factorial : ℝ) * cost r (K*n) k L ^ q ≤ (1 + ε/2)^n) :
    μ.radius (outer π (joint ps m)).ker < μ.radius π.ker + ε := by
  have : NeZero q := ⟨hq.ne'⟩
  let S := univ.image (fun w : Fin n → I => π (μ.word w))
  have mem (w : Fin n → I) : π (μ.word w) ∈ S := mem_image_of_mem _ (mem_univ w)
  have len : ∀ v ∈ S, ∀ x, (v.label x).toWord.length ≤ K*n := by
    intro v hv x
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact word_length μ π hK w x
  have h := Convolution.wreath_bound (ψ := joint ps m) (cost_nonneg _ _ _ _)
    (fun g => g.toWord.length ≤ K*n) hb S id (Function.injective_id.injOn) len
  rw [Fintype.card_fin] at h
  exact μ.radius_close π (Wreath.map (joint ps m)) hs hn.ne' mem
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (cost_nonneg _ _ _ _) _)) h he small


/-- The individual estimates and the estimate for the final kernel are
applied to the very same family. -/
theorem lists_of_tests (hs : μ.Symmetric) (hq : 0 < q) (hr : 2 ≤ r)
    (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K)
    (hk : 2 ≤ k) (hl : 2 ≤ L) (hn : 0 < n) {ε : ℝ} (he : 0 < ε)
    (near : ∀ P : Probe r k L, 1 - μ.radius (outer π P.φ).ker < ε)
    (small : Real.sqrt (q.factorial : ℝ) * cost r (K*n) k L ^ q ≤ (1 + ε/2)^n) :
    ∃ l : List (Subgroup G),
      (∀ P ∈ l, V P ∧ π.ker ≤ P ∧ 1 - μ.radius P < ε) ∧
        μ.radius (l.foldl (· ⊓ ·) ⊤) < μ.radius π.ker + ε := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨I',tests,a,hfin,ha,_,hb⟩ := ball r k L (K*n) hk hl
  let _ := Fintype.ofFinite I'
  have : NeZero a := ⟨by omega⟩
  refine ⟨kernels π tests a,?_,?_⟩
  · intro P hP
    rcases (kernels_mem π tests a P).mp hP with rfl|⟨i,rfl⟩
    · refine ⟨V.of_finite _,V.project_le _ _,?_⟩
      rw [μ.radius_finite _ hs, sub_self]
      exact he
    · exact ⟨(tests i).outer_virtual π,V.project_le _ _,near (tests i)⟩
  · rw [kernels_fold]
    exact outer_close μ π tests a hs hq hn hK hb he small

theorem step_bound :
    ∃ K : ℕ, ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K := by
  let weight (p : I × Fin q) := ((π (μ.step p.1)).label p.2).toWord.length
  exact ⟨univ.sup weight,fun i x => Finset.le_sup (f := weight) (mem_univ (i,x))⟩


/-- Finite-mesh input on an arbitrary virtual permutation representation.
Only the two numerical inequalities depend on parameter selection. -/
theorem lists (hs : μ.Symmetric) (hq : 0 < q) (hr : 2 ≤ r)
    (hK : ∀ i x, ((π (μ.step i)).label x).toWord.length ≤ K)
    (hk : 2 ≤ k) (hl : 2 ≤ L) (hn : 0 < n) {ε : ℝ} (he : 0 < ε)
    (near : (q:ℝ) * ((K:ℝ)^2 * (4 * ((k-1 : ℕ) : ℝ) / L)) < ε)
    (small : Real.sqrt (q.factorial : ℝ) * cost r (K*n) k L ^ q ≤ (1 + ε/2)^n) :
    ∃ l : List (Subgroup G),
      (∀ P ∈ l, V P ∧ π.ker ≤ P ∧ 1 - μ.radius P < ε) ∧
        μ.radius (l.foldl (· ⊓ ·) ⊤) < μ.radius π.ker + ε := by
  refine lists_of_tests μ π hs hq hr hK hk hl hn he ?_ small
  intro P
  have b := P.test.radius μ hs π K hK
  rw [Fintype.card_fin] at b
  exact b.trans_lt near

/-- Apply the parameter theorem separately to each new source. This
interface avoids a circular import between the count and its asymptotics. -/
theorem criteria_of_growth (hs : μ.Symmetric)
    (growth : ∀ (q r K M : ℕ), 2 ≤ r → ∀ {ε : ℝ}, 0 < ε →
      ∃ k L n : ℕ, 2 ≤ k ∧ 2 ≤ L ∧ M < n ∧
        q * ((K:ℝ)^2 * (4 * ((k-1 : ℕ) : ℝ) / L)) < ε ∧
        Real.sqrt (q.factorial : ℝ) * cost r (K*n) k L ^ q ≤ (1+ε/2)^n) :
    Criteria μ V := by
  refine ⟨fun _ h => h.normal, fun _ _ => V.meet, ?_, ?_, ?_⟩
  · intro A ha g hg
    obtain ⟨F,grp,fin,f,le,ne,hf⟩ := ha.detect g hg
    exact ⟨F,grp,fin,f,le,ne,hf,μ.radius_finite f hs⟩
  · intro A B ha hb
    have := ha.normal
    have := hb.normal
    exact μ.mesh hs A B
  · intro A ha ε he
    obtain ⟨q,r,hq,hr,φ,rfl⟩ := ha
    obtain ⟨K,hK⟩ := step_bound μ φ
    obtain ⟨k,L,n,hk,hl,hn,near,small⟩ := growth q r K 0 hr he
    exact lists μ φ hs hq hr hK hk hl hn he near small

end Outer
end Cayley.Diagonal
