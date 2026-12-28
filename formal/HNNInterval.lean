import HNN
import Coding
import Amenable
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The finite-window interval

We prove virtual freeness directly. On a finite permutation image faithful on
the base, choose origins on the base cosets. Record the change of origins made
by a stable letter as a free generator. Evaluating the free labels back in
the HNN extension reconstructs the original element from the label and the
endpoint. This avoids an additional Bass–Serre theorem in the formal proof.
-/

noncomputable section
open scoped Classical
namespace Cayley.Window

open HNNExtension Multiplicative

variable {K : Type} [Group K] {A B : Subgroup K}

section Cover
variable {D H : Type} [Group D] [Group H]

/-- A choice of coordinates on right-multiplication orbits of the base. -/
theorem coset_coordinates (f : K →* D) (inj : Function.Injective f) :
    ∃ u : D → K, ∀ x g, u (x * f g) = u x * g := by
  let origin (x : D) := (QuotientGroup.mk x : D ⧸ f.range).out
  have rep (x : D) : ∃ g, f g = (origin x)⁻¹ * x :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x : D ⧸ f.range))
  let u := fun x => (rep x).choose
  refine ⟨u,fun x g => inj ?_⟩
  have eq : origin (x * f g) = origin x := by
    unfold origin
    rw [QuotientGroup.mk_mul_of_mem _ (show f g ∈ f.range from ⟨g,rfl⟩)]
  rw [map_mul,show f (u x) = _ from (rep x).choose_spec,
      show f (u (x*f g)) = _ from (rep _).choose_spec,eq,mul_assoc]

/-- Coordinates on the state space form a cocycle. -/
def trace (f : H →* D) (v : D → H) : H →* Wreath D H where
  toFun g := ⟨⟨fun x => x * f g, fun x => x * (f g)⁻¹,
    fun _ => mul_inv_cancel_right _ _,fun _ => inv_mul_cancel_right _ _⟩,
    fun x => v x * g * (v (x * f g))⁻¹⟩
  map_one' := by apply Wreath.ext <;> intro x <;> simp
  map_mul' g h := by apply Wreath.ext <;> intro x <;> simp [mul_assoc]

theorem trace_injective (f : H →* D) (v : D → H) : Function.Injective (trace f v) := by
  intro g h e
  have hp : 1 * f g = 1 * f h := congrArg (fun w => w.perm 1) e
  have hl : v 1 * g * (v (1 * f g))⁻¹ = v 1 * h * (v (1 * f h))⁻¹ :=
    congrArg (fun w => w.label 1) e
  rw [hp] at hl
  exact mul_left_cancel (mul_right_cancel hl)

variable {φ : A ≃* B}

omit [Group D] in
/-- If the cocycle is trivial on the base, its stable-letter labels are
constant on the orbits of the target subgroup of the overlap. -/
theorem free_recode (ρ : HNNExtension K A B φ →* Wreath D (HNNExtension K A B φ))
    (base : ∀ g x, (ρ (of g)).label x = 1) :
    ∃ ψ : HNNExtension K A B φ →* Wreath D (FreeGroup (Set.range (ρ t).label)),
      (Wreath.map (FreeGroup.lift Subtype.val)).comp ψ = ρ ∧
      ∀ g, (ψ g).perm = (ρ g).perm := by
  let E := Set.range (ρ t).label
  let u : K →* Wreath D (FreeGroup E) :=
    (Wreath.map (1 : HNNExtension K A B φ →* FreeGroup E)).comp (ρ.comp of)
  let s : Wreath D (FreeGroup E) :=
    ⟨(ρ t).perm,fun x => FreeGroup.of ⟨(ρ t).label x,x,rfl⟩⟩
  have rel (a : A) : s * u a = u (φ a) * s := by
    have e : ρ t * ρ (of (a : K)) = ρ (of (φ a : K)) * ρ t := by
      rw [← map_mul,← map_mul,t_mul_of]
    apply Wreath.ext
    · intro x
      exact congrArg (fun w => w.perm x) e
    · intro x
      have he := congrArg (fun w => w.label x) e
      simp only [Wreath.cocycle,base,mul_one,one_mul] at he
      rw [Wreath.cocycle,Wreath.cocycle]
      change s.label x * 1 = 1 * s.label ((ρ (of (φ a : K))).perm x)
      rw [mul_one,one_mul]
      exact congrArg FreeGroup.of (Subtype.ext he)
  let ψ := HNNExtension.lift u s rel
  have recover : (Wreath.map (FreeGroup.lift (Subtype.val : E → HNNExtension K A B φ))).comp ψ = ρ := by
    apply HNNExtension.hom_ext
    · apply MonoidHom.ext
      intro g
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply]
      unfold ψ
      rw [HNNExtension.lift_of]
      apply Wreath.ext
      · exact fun _ => rfl
      · intro x
        rw [base]
        exact map_one (FreeGroup.lift (Subtype.val : E → HNNExtension K A B φ))
    · rw [MonoidHom.comp_apply]
      unfold ψ
      rw [HNNExtension.lift_t]
      apply Wreath.ext
      · exact fun _ => rfl
      · intro x
        change FreeGroup.lift (Subtype.val : E → HNNExtension K A B φ) (FreeGroup.of _) = _
        rw [FreeGroup.lift_apply_of]
  refine ⟨ψ,recover,?_⟩
  intro g
  exact congrArg (fun f : HNNExtension K A B φ →* Wreath D (HNNExtension K A B φ) =>
    (f g).perm) recover

/-- An explicit free labelling over any finite group faithful on the base. -/
theorem cover [Finite D] (f : HNNExtension K A B φ →* D)
    (inj : Function.Injective (f.comp of)) :
    V (⊥ : Subgroup (HNNExtension K A B φ)) ∧ IsFreeGroup f.ker := by
  obtain ⟨u,hu⟩ := coset_coordinates _ inj
  let v : D → HNNExtension K A B φ := fun x => of (u x)
  let ρ := trace f v
  have base (g : K) (x : D) : (ρ (of g)).label x = 1 := by
    change of (u x) * (of g : HNNExtension K A B φ) * (of (u (x * (f.comp of) g)))⁻¹ = 1
    rw [hu,map_mul,mul_inv_cancel]
  obtain ⟨ψ,ev,pm⟩ := free_recode ρ base
  have pi : Function.Injective ψ := by
    intro a b e
    apply trace_injective f v
    change ρ a = ρ b
    rw [←ev,MonoidHom.comp_apply,MonoidHom.comp_apply,e]
  let E := Set.range (ρ t).label
  let : Finite E := Set.finite_range _
  constructor
  · simpa only [MonoidHom.ker_eq_bot ψ pi] using V.of_wreath ψ
  have fix (g : f.ker) : (ψ g.val).perm 1 = 1 := by
    rw [pm]
    change 1 * f g.val = 1
    rw [show f g.val = 1 from g.property, one_mul]
  let l : f.ker →* FreeGroup E := {
    toFun g := (ψ g.val).label 1
    map_one' := by simp
    map_mul' g h := by
      change (ψ (g.val * h.val)).label 1 = _
      rw [map_mul, Wreath.cocycle, fix]
  }
  have recover (g : f.ker) :
      FreeGroup.lift (Subtype.val : E → HNNExtension K A B φ) (l g) = v 1 * g.val * (v 1)⁻¹ := by
    have e : FreeGroup.lift (Subtype.val : E → HNNExtension K A B φ) (l g) =
        v 1 * g.val * (v (1 * f g.val))⁻¹ :=
      congrArg (fun F : HNNExtension K A B φ →* Wreath D (HNNExtension K A B φ) =>
        (F g.val).label 1) ev
    rwa [show f g.val = 1 from g.property,one_mul] at e
  have hl : Function.Injective l := by
    intro g h e
    have eq := recover g
    rw [e,recover] at eq
    exact Subtype.ext (mul_left_cancel (mul_right_cancel eq.symm))
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hl).symm

end Cover

theorem virtually_free [Finite K] (φ : A ≃* B) :
    V (⊥ : Subgroup (HNNExtension K A B φ)) ∧
      ∃ N : Subgroup (HNNExtension K A B φ), N.Normal ∧ N.FiniteIndex ∧ IsFreeGroup N := by
  obtain ⟨f,hf,hfi⟩ := finite_image φ
  exact ⟨(cover f hf).1,f.ker,inferInstance,hfi,(cover f hf).2⟩


/-- The virtual free-coordinate representation itself gives a countable model. -/
theorem countable [Finite K] (φ : A ≃* B) : Countable (HNNExtension K A B φ) := by
  obtain ⟨q,r,_,_,f,ker⟩ := (virtually_free φ).1
  let e (g : HNNExtension K A B φ) :=
    ((f g).perm, fun i => ((f g).label i).toWord)
  have he : Function.Injective e := by
    intro g h eq
    apply (MonoidHom.ker_eq_bot_iff _).mp ker
    obtain ⟨hp,hl⟩ := Prod.mk.inj eq
    exact Wreath.ext (fun i => congrArg (fun p => p i) hp)
      (fun i => FreeGroup.toWord_injective (congrFun hl i))
  exact he.countable

section Endpoints
variable {I : Type} [Fintype I] (φ : A ≃* B)
variable (μ : Walk (HNNExtension K A B φ) I)

theorem cyclic_endpoint (hs : μ.Symmetric) :
    V (height φ).ker ∧ μ.radius (height φ).ker = 1 := by
  let i : Multiplicative ℤ →* Upper.Ambient :=
    Wreath.base.comp (MonoidHom.pi fun _ : Bool => MonoidHom.id _)
  have hi : Function.Injective i := by
    intro a b h
    exact congrArg (fun w => w.label false) h
  have h := And.intro (Upper.structural (i.comp (height φ))) (Upper.radius μ (i.comp (height φ)) hs)
  rwa [MonoidHom.ker_comp_of_injective _ _ hi] at h

/-- This upper kernel preserves the entire base and the integral height.
Both conditions survive in each intermediate quotient. -/
theorem endpoints [Finite K] (hs : μ.Symmetric) :
    ∃ M : Subgroup (HNNExtension K A B φ),
      V M ∧ μ.radius M = 1 ∧ M ≤ (height φ).ker ∧
      ∀ k : K, of k ∈ M → k = 1 := by
  obtain ⟨f,hf,_⟩ := finite_image φ
  obtain ⟨v,e⟩ := cyclic_endpoint φ μ hs
  refine ⟨(height φ).ker ⊓ f.ker,v.meet (V.of_finite f),
    (μ.finite_join f hs _).trans e,inf_le_left,?_⟩
  intro k hk
  exact hf (hk.2.trans (map_one (f.comp of)).symm)

end Endpoints

/-- A marked cubic walk with one involution and one inverse pair. -/
def steps {G : Type} [Group G] (a u : G) : Fin 3 → G := ![a,u,u⁻¹]

def cubic {G : Type} [Group G] (a u : G) : Walk G (Fin 3) :=
  Tree.walk (steps a u) (by simp)

theorem symmetric {G : Type} [Group G] (a u : G) (ha : a⁻¹ = a) :
    (cubic a u).Symmetric := by
  apply Tree.symm _ (Equiv.swap 1 2)
  intro i
  fin_cases i <;> simp [steps,Equiv.swap_apply_def,ha]


/-- The operator norm of the simple walk in its ambient marked group. -/
def spectral {G : Type} [Group G] (a u : G) : ℝ :=
  ‖(cubic a u).op (MonoidHom.id G)‖

theorem spectral_image {H G : Type} [Group H] [Group G] (a u : H) (ha : a⁻¹ = a)
    (f : H →* G) : (cubic a u).radius f.ker = spectral (f a) (f u) := by
  have he : (fun i => f ((cubic a u).step i)) = steps (f a) (f u) := by
    funext i
    fin_cases i <;> simp [cubic,Tree.walk,steps]
  rw [Walk.radius_eq_norm _ _ (symmetric a u ha),Walk.op,he]
  rfl

theorem spectral_eq {G : Type} [Group G] (a u : G) (ha : a⁻¹ = a) :
    (cubic a u).radius ⊥ = spectral a u := by
  simpa using spectral_image a u ha (MonoidHom.id G)

/-- Ordered windows allow repetitions. The initial overlap is generated
by the first m−1 entries, so its isomorphism has exactly the requested
action, including when the initial overlap is empty. -/
structure Data (φ : A ≃* B) (m : ℕ) (s : ℕ → K) : Prop where
  pos : 0 < m
  nontrivial : ∀ i, i < m → s i ≠ 1
  inv : ∀ i, i < m → (s i)⁻¹ = s i
  generates : Subgroup.closure (s '' Set.Iio m) = ⊤
  shift : ∀ i, i + 1 < m → ∃ a : A, (a : K) = s i ∧ (φ a : K) = s (i+1)
  initial : Subgroup.closure {a : A | ∃ i, i + 1 < m ∧ (a : K) = s i} = ⊤

/-- Exactness is an embedding of the prescribed marked window itself.
The other conditions ensure that the Cayley graph is simple, cubic and connected. -/
structure Exact {G : Type} [Group G] (m : ℕ) (s : ℕ → K) (e : K →* G) (u : G) : Prop where
  faithful : Function.Injective e
  tuple : ∀ i, i < m → e (s i) = u ^ i * e (s 0) * (u ^ i)⁻¹
  inverse : (e (s 0))⁻¹ = e (s 0)
  distinct : Function.Injective (steps (e (s 0)) u)
  loopless : ∀ i, steps (e (s 0)) u i ≠ 1
  generates : Subgroup.closure (Set.range (steps (e (s 0)) u)) = ⊤

variable {φ : A ≃* B} {m : ℕ} {s : ℕ → K}

namespace Data
/-- Use the usual description of the overlap as a subgroup of K.
The final overlap is then forced by surjectivity of the isomorphism. -/
theorem of_shift (hm : 0 < m) (hn : ∀ i, i < m → s i ≠ 1)
    (hi : ∀ i, i < m → (s i)⁻¹ = s i)
    (gen : Subgroup.closure (s '' Set.Iio m) = ⊤)
    (hA : Subgroup.closure (s '' Set.Iio (m-1)) = A)
    (h : ∀ i, i + 1 < m → ∃ a : A, (a : K) = s i ∧ (φ a : K) = s (i+1)) :
    Data φ m s := by
  refine ⟨hm,hn,hi,gen,h,?_⟩
  apply Subgroup.map_injective A.subtype_injective
  rw [Subgroup.map_top,Subgroup.range_subtype]
  refine le_antisymm (Subgroup.map_subtype_le _) ?_
  apply hA.ge.trans
  rw [Subgroup.closure_le]
  rintro _ ⟨i,hi,rfl⟩
  change i < m-1 at hi
  obtain ⟨a,ha,_⟩ := h i (by omega)
  exact ⟨a,Subgroup.subset_closure ⟨i,by omega,ha⟩,ha⟩

variable (d : Data φ m s)
include d

theorem last : Subgroup.closure ((fun i => s (i+1)) '' Set.Iio (m-1)) = B := by
  let C := Subgroup.closure ((fun i => s (i+1)) '' Set.Iio (m-1))
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i,hi,rfl⟩
    change i < m-1 at hi
    obtain ⟨a,_,e⟩ := d.shift i (by omega)
    change s (i+1) ∈ B
    rw [←e]
    exact (φ a).property
  · have h : ⊤ ≤ C.comap (B.subtype.comp φ.toMonoidHom) := by
      rw [←d.initial,Subgroup.closure_le]
      rintro a ⟨i,hi,ha⟩
      obtain ⟨a',ha',hb⟩ := d.shift i hi
      have ee : a' = a := Subtype.ext (ha'.trans ha.symm)
      subst a'
      exact Subgroup.subset_closure ⟨i,show i < m-1 by omega,hb.symm⟩
    intro k hk
    obtain ⟨a,e⟩ := φ.surjective ⟨k,hk⟩
    have hc : (φ a : K) ∈ C := h (Subgroup.mem_top a)
    rwa [e] at hc

theorem inv_of : (of (s 0) : HNNExtension K A B φ)⁻¹ = of (s 0) := by
  rw [← map_inv,d.inv 0 d.pos]

theorem generated {G : Type} [Group G] (f : HNNExtension K A B φ →* G)
    (hf : Function.Surjective f) :
    Subgroup.closure (Set.range (steps (f (of (s 0))) (f t))) = ⊤ := by
  let S := Subgroup.closure (Set.range (steps (f (of (s 0))) (f t)))
  have ha : f (of (s 0)) ∈ S := Subgroup.subset_closure ⟨0,rfl⟩
  have ht : f t ∈ S := Subgroup.subset_closure ⟨1,rfl⟩
  have hbase : ⊤ ≤ S.comap (f.comp of) := by
    rw [←d.generates,Subgroup.closure_le]
    rintro _ ⟨i,hi,rfl⟩
    change f (of (s i)) ∈ S
    rw [conjugates φ s d.shift i hi,map_mul,map_mul,map_inv,map_pow]
    exact S.mul_mem (S.mul_mem (S.pow_mem ht _) ha) (S.inv_mem (S.pow_mem ht _))
  apply (Subgroup.eq_top_iff' S).mpr
  intro x
  obtain ⟨g,rfl⟩ := hf x
  induction g using HNNExtension.induction_on with
  | of k => exact hbase (Subgroup.mem_top k)
  | t => exact ht
  | mul x y hx hy => rw [map_mul]; exact S.mul_mem hx hy
  | inv x hx => rw [map_inv]; exact S.inv_mem hx

/-- Universality from the tuple alone. In particular no extra relation
on the overlap is assumed of competing marked groups. -/
theorem lift {G : Type} [Group G] (e : K →* G) (u : G)
    (h : ∀ i, i < m → e (s i) = u ^ i * e (s 0) * (u ^ i)⁻¹) :
    ∃ f : HNNExtension K A B φ →* G, f.comp of = e ∧ f t = u := by
  have he : (MulAut.conj u).toMonoidHom.comp (e.comp A.subtype) =
      e.comp (B.subtype.comp φ.toMonoidHom) := by
    apply MonoidHom.eq_of_eqOn_dense d.initial
    rintro a ⟨i,hi,ha⟩
    obtain ⟨a',ha',hb⟩ := d.shift i hi
    have ee : a' = a := Subtype.ext (ha'.trans ha.symm)
    subst a'
    change u * e (a : K) * u⁻¹ = e (φ a : K)
    rw [ha,hb,h _ (Nat.lt_of_succ_lt hi),h _ hi,pow_succ',mul_inv_rev]
    simp only [mul_assoc]
  have rel (a : A) : u * e a = e (φ a) * u :=
    mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun he a)
  exact ⟨HNNExtension.lift e u rel,MonoidHom.ext fun _ => HNNExtension.lift_of e u rel _,
    HNNExtension.lift_t e u rel⟩

/-- The lower endpoint is a bound for every exact realization,
with no residual finiteness or infinitude assumption. -/
theorem necessary {G : Type} [Group G] (e : K →* G) (u : G) (h : Exact m s e u) :
    spectral (e (s 0)) u ∈ Set.Icc (spectral (of (s 0) : HNNExtension K A B φ) t) 1 := by
  obtain ⟨f,hf,rfl⟩ := d.lift e u h.tuple
  subst e
  change spectral (f (of (s 0))) (f t) ∈ _
  rw [←spectral_image _ _ d.inv_of,←spectral_eq _ _ d.inv_of]
  exact ⟨Walk.radius_mono _ bot_le,Walk.radius_le_one _ _⟩

/-- A factor retaining the base and height is automatically infinite and
has the desired connected simple cubic marking. -/
theorem exact_image {G : Type} [Group G] (f : HNNExtension K A B φ →* G)
    (hf : Function.Surjective f) (inj : Function.Injective (f.comp of))
    (h : G →* Multiplicative ℤ) (he : ∀ g, h (f g) = height φ g) :
    Infinite G ∧ Exact m s (f.comp of) (f t) := by
  have hs : Function.Surjective h := by
    intro n
    exact ⟨f (t ^ n.toAdd),(he _).trans (height_pow φ n.toAdd)⟩
  have ht : h (f t) = ofAdd 1 := by rw [he]; simp [height]
  have ha : h (f (of (s 0))) = 1 := by rw [he,height_of]
  have coords : ∀ i, (h (steps (f (of (s 0))) (f t) i)).toAdd =
      (![0,1,-1] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i <;> simp [steps,ht,ha]
  refine ⟨Infinite.of_surjective h hs,inj,?_,?_,?_,?_,d.generated f hf⟩
  · intro i hi
    simp only [MonoidHom.comp_apply,conjugates φ s d.shift i hi,map_mul,map_inv,map_pow]
  · rw [← map_inv,d.inv 0 d.pos]
  · intro i j eq
    have hi : Function.Injective (![0,1,-1] : Fin 3 → ℤ) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    exact hi ((coords i).symm.trans
      ((congrArg (fun z => (h z).toAdd) eq).trans (coords j)))
  · intro i eq
    have heq : (![0,1,-1] : Fin 3 → ℤ) i = 0 := by
      rw [←coords]
      change (h (steps ((f.comp of) (s 0)) (f t) i)).toAdd = _
      rw [eq,map_one]
      rfl
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · norm_num at heq
      · norm_num at heq
    subst i
    exact d.nontrivial _ d.pos (inj (eq.trans (map_one (f.comp of)).symm))

theorem source : Infinite (HNNExtension K A B φ) ∧
    Exact m s (of : K →* HNNExtension K A B φ) t :=
  d.exact_image (MonoidHom.id _) Function.surjective_id
    (HNNExtension.of_injective φ) (height φ) (fun _ => rfl)

theorem exact_quotient (N : Subgroup (HNNExtension K A B φ)) [N.Normal]
    (le : N ≤ (height φ).ker) (faithful : ∀ k : K, of k ∈ N → k = 1) :
    Infinite (HNNExtension K A B φ ⧸ N) ∧
      Exact m s ((QuotientGroup.mk' N).comp of) (QuotientGroup.mk' N t) := by
  refine d.exact_image _ (QuotientGroup.mk'_surjective N) ?_
    (QuotientGroup.lift N (height φ) le) (QuotientGroup.lift_mk' N le)
  apply (injective_iff_map_eq_one _).mpr
  exact fun k hk => faithful k ((QuotientGroup.eq_one_iff _).mp hk)


variable [Finite K]

omit d in
theorem source_residually_finite (φ : A ≃* B) :
    Group.ResiduallyFinite (HNNExtension K A B φ) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  obtain ⟨F,g,f,π,_,ne,_⟩ := (virtually_free φ).1.detect x hx
  exact ⟨F,g,f,π,ne⟩

/-- A single choice of upper kernel works for the whole interval.
The lower endpoint is computed in the HNN group and the upper endpoint
has radius one, also in the case where these numbers coincide. -/
theorem bracket :
    let H := HNNExtension K A B φ
    let μ := cubic (of (s 0) : H) t
    μ.Symmetric ∧ V (⊥ : Subgroup H) ∧ μ.radius ⊥ = spectral (of (s 0) : H) t ∧
      ∃ M : Subgroup H, V M ∧ μ.radius M = 1 ∧
        ∀ (N : Subgroup H) [N.Normal], N ≤ M →
          Infinite (H ⧸ N) ∧
          Exact m s ((QuotientGroup.mk' N).comp of) (QuotientGroup.mk' N t) ∧
          spectral (QuotientGroup.mk' N (of (s 0))) (QuotientGroup.mk' N t) = μ.radius N := by
  have hs := symmetric _ t d.inv_of
  obtain ⟨M,v,e,le,faithful⟩ := endpoints φ _ hs
  refine ⟨hs,(virtually_free φ).1,spectral_eq _ _ d.inv_of,M,v,e,?_⟩
  intro N hn hnM
  obtain ⟨inf,exactness⟩ := d.exact_quotient N (hnM.trans le) (fun k h => faithful k (hnM h))
  refine ⟨inf,exactness,?_⟩
  rw [←spectral_image _ _ d.inv_of,QuotientGroup.ker_mk']

/-- The exact finite-window corollary, in actual regular operator norms. -/
theorem interval (x : ℝ) :
    (∃ (G : Type) (_ : Group G) (e : K →* G) (u : G), Infinite G ∧
      Group.ResiduallyFinite G ∧ Exact m s e u ∧ spectral (e (s 0)) u = x) ↔
    x ∈ Set.Icc (spectral (of (s 0) : HNNExtension K A B φ) t) 1 := by
  constructor
  · rintro ⟨G,_,e,u,_,_,h,rfl⟩
    exact d.necessary e u h
  · intro hx
    let := countable φ
    obtain ⟨hs,v₀,lo,M,v,hi,marked⟩ := d.bracket
    obtain ⟨N,hn,_,le,eq,rf⟩ := residual_interval _ hs v₀ v bot_le
      (lo.le.trans hx.1) (hx.2.trans hi.ge)
    obtain ⟨inf,ex,e⟩ := marked N le
    exact ⟨_,_,_,_,inf,rf,ex,e.trans eq⟩

/-- Distinct kernels at every target strictly above the minimum,
including radius one. -/
theorem many {x : ℝ} (hl : spectral (of (s 0) : HNNExtension K A B φ) t < x)
    (hu : x ≤ 1) :
    ∃ N : (ℕ → Bool) → Subgroup (HNNExtension K A B φ), Function.Injective N ∧
      ∀ z, ∃ _ : (N z).Normal, Infinite (HNNExtension K A B φ ⧸ N z) ∧
        Group.ResiduallyFinite (HNNExtension K A B φ ⧸ N z) ∧
        Exact m s ((QuotientGroup.mk' (N z)).comp of) (QuotientGroup.mk' (N z) t) ∧
        spectral (QuotientGroup.mk' (N z) (of (s 0))) (QuotientGroup.mk' (N z) t) = x := by
  let := countable φ
  obtain ⟨hs,v₀,lo,M,v,hi,marked⟩ := d.bracket
  obtain ⟨N,inj,realized⟩ := many_kernels hs v₀ v bot_le (lo.le.trans_lt hl) (hu.trans hi.ge)
  refine ⟨N,inj,fun z => ?_⟩
  obtain ⟨hn,_,le,eq,rf⟩ := realized z
  obtain ⟨inf,ex,e⟩ := marked (N z) le
  exact ⟨hn,inf,rf,ex,e.trans eq⟩

end Data
end Cayley.Window

namespace Cayley.Window.Effective

open Primrec
variable {q r : ℕ}

abbrev Word (r : ℕ) := List (Fin r × Bool)

def push (a : Fin r × Bool) (l : Word r) : Word r :=
  if l.head? = some (a.1,!a.2) then l.tail else a :: l

theorem reduce_push (w : Word r) : w.foldr push [] = FreeGroup.reduce w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons,ih,FreeGroup.reduce.cons]
    cases he : FreeGroup.reduce l with
    | nil => simp [push]
    | cons b l' =>
      obtain ⟨i,u⟩ := a
      obtain ⟨j,v⟩ := b
      cases u <;> cases v <;> simp [push, eq_comm (a := j)]

theorem reduce_prim : Primrec (FreeGroup.reduce (α := Fin r)) := by
  have flip : Primrec (fun a : Fin r × Bool => some (a.1,!a.2)) := dom_finite _
  have step : Primrec₂ (push (r := r)) :=
    (Primrec.ite (Primrec.eq.comp (list_head?.comp snd) (flip.comp fst))
      (list_tail.comp snd) (list_cons.comp fst snd)).to₂
  exact (list_foldr (h := fun _ : Word r => Function.uncurry push)
    Primrec.id (const []) (step.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq reduce_push


abbrev State (q r : ℕ) := Fin q × Word r
abbrev Target (q r : ℕ) := Wreath (Fin q) (FreeGroup (Fin r))

def atPoint (g : Target q r) (x : Fin q) : State q r :=
  (g.perm x,(g.label x).toWord)

variable {I : Type} (f : I → Target q r)

def next (s : State q r) (i : I) : State q r :=
  ((f i).perm s.1,FreeGroup.reduce (s.2 ++ ((f i).label s.1).toWord))

theorem next_at (g : Target q r) (x : Fin q) (i : I) :
    next f (atPoint g x) i = atPoint (g * f i) x := by
  simp [next,atPoint,FreeGroup.toWord_mul]

theorem evaluate (g : Target q r) (x : Fin q) (l : List I) :
    l.foldl (next f) (atPoint g x) = atPoint (g * (l.map f).prod) x := by
  induction l generalizing g with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons,next_at,ih,List.map_cons,List.prod_cons,mul_assoc]

variable [Finite I] [Primcodable I]

theorem next_prim : Primrec₂ (next f) := by
  have perm : Primrec (fun z : Fin q × I => (f z.2).perm z.1) := dom_finite _
  have out : Primrec (fun z : Fin q × I => ((f z.2).label z.1).toWord) := dom_finite _
  have ix : Primrec (fun z : State q r × I => (z.1.1,z.2)) := (fst.comp fst).pair snd
  exact ((perm.comp ix).pair (reduce_prim.comp
    (list_append.comp (snd.comp fst) (out.comp ix)))).to₂

theorem eval_prim (x : Fin q) :
    Primrec (fun l : List I => atPoint (l.map f).prod x) := by
  refine (list_foldl (h := fun _ : List I => Function.uncurry (next f))
    Primrec.id (const (atPoint 1 x)) ((next_prim f).comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro l
  change l.foldl (next f) (atPoint 1 x) = _
  rw [evaluate,one_mul]

theorem test_prim :
    PrimrecPred (fun l : List I => (l.map f).prod = 1) := by
  have h (S : Finset (Fin q)) : PrimrecPred (fun l : List I =>
      ∀ x ∈ S, atPoint (l.map f).prod x = atPoint 1 x) := by
    induction S using Finset.induction_on with
    | empty =>
      exact (Primrec.eq.comp (const (0 : ℕ)) (const 0)).of_eq (by simp)
    | @insert a S h ih =>
      exact ((Primrec.eq.comp (eval_prim f a) (const (atPoint 1 a))).and ih).of_eq
        (by simp)
  apply (h Finset.univ).of_eq
  intro l
  constructor
  · intro he
    apply Wreath.ext
    · exact fun x => congrArg Prod.fst (he x (Finset.mem_univ x))
    · exact fun x => FreeGroup.toWord_injective (congrArg Prod.snd (he x (Finset.mem_univ x)))
  · intro he x _
    rw [he]

/-- For every virtual free-coordinate quotient the word problem on
any fixed finite alphabet is primitive recursive, with actual list input.
No decision procedure on the source group is required. -/
theorem virtual_word {G : Type} [Group G] {N : Subgroup G}
    (h : V N) (step : I → G) :
    PrimrecPred (fun l : List I => (l.map step).prod ∈ N) := by
  obtain ⟨_,_,_,_,π,rfl⟩ := h
  exact (test_prim (π ∘ step)).of_eq (by simp [MonoidHom.mem_ker,map_list_prod,List.map_map])

/-- The HNN source in particular has a primitive recursive word problem. -/
theorem hnn_word {K : Type} [Group K] [Finite K] {A B : Subgroup K} (φ : A ≃* B)
    (step : I → HNNExtension K A B φ) :
    PrimrecPred (fun l : List I => (l.map step).prod = 1) := by
  simpa using virtual_word (virtually_free φ).1 step

end Cayley.Window.Effective
