import Convolution
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cartesian products of finite-ball convolution estimates

The maps into the two target groups need not be injective. Collisions
are summed by the operator, while the coefficient norm stays upstairs.
-/

noncomputable section
open Finset
namespace Cayley.Convolution
variable {G H I J : Type*}

/-- Restriction of an ℓ² vector to the fiber of the first projection. -/
def fiber (x : Space (G × H)) (a : G) : Space H :=
  ⟨fun b => x (a,b), by
    apply (memℓp_gen_iff (by simp)).mpr
    have hinj : Function.Injective (fun b : H => (a,b)) := fun _ _ e => congrArg Prod.snd e
    exact ((memℓp_gen_iff (by simp)).mp (lp.memℓp x)).comp_injective hinj⟩

private theorem hasSum_fibers (x : Space (G × H)) :
    HasSum (fun a => ‖fiber x a‖ ^ (2 : ℕ)) (‖x‖ ^ (2 : ℕ)) := by
  have h : HasSum (fun s : G × H => ‖x s‖ ^ (2 : ℕ)) (‖x‖ ^ (2 : ℕ)) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by simp) x
  have r : ∀ a, HasSum (fun b => ‖x (a,b)‖ ^ (2 : ℕ)) (‖fiber x a‖ ^ (2 : ℕ)) := by
    intro a
    simpa [Real.rpow_two, fiber] using lp.hasSum_norm (by simp) (fiber x a)
  exact h.prod_fiberwise r

/-- The ℓ² function of fiber norms. -/
def fiberNorm (x : Space (G × H)) : Space G :=
  ⟨fun a => (‖fiber x a‖ : ℂ), by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa [Real.rpow_two] using (hasSum_fibers x).summable⟩

@[simp] theorem fiberNorm_apply (x : Space (G × H)) (a : G) :
    fiberNorm x a = (‖fiber x a‖ : ℂ) := rfl

@[simp] theorem norm_fiberNorm (x : Space (G × H)) : ‖fiberNorm x‖ = ‖x‖ := by
  have h : HasSum (fun a => ‖fiber x a‖ ^ (2 : ℕ)) (‖fiberNorm x‖ ^ (2 : ℕ)) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by simp) (fiberNorm x)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.unique (hasSum_fibers x))

variable [Group G] [Group H]

/-- Pushforward of a finite coefficient list followed by right convolution. -/
def pushOp (S : Finset I) (φ : I → G) (f : I → ℂ) : Space G →L[ℂ] Space G :=
  ∑ i ∈ S, f i • rightRegular (φ i)

@[simp] theorem pushOp_apply (S : Finset I) (φ : I → G) (f : I → ℂ)
    (x : Space G) (v : G) : pushOp S φ f x v = ∑ i ∈ S, f i * x (v * φ i) := by
  simp [pushOp, lp.coeFn_smul]
  exact Finset.sum_apply (M := fun _ : G => ℂ) v S (fun i u => f i * x (u * φ i))

theorem fiber_action (S : Finset I) (T : Finset J) (φ : I → G) (ψ : J → H)
    (f : I × J → ℂ) (x : Space (G × H)) (a : G) :
    fiber (pushOp (S ×ˢ T) (Prod.map φ ψ) f x) a =
      ∑ i ∈ S, pushOp T ψ (fun j => f (i,j)) (fiber x (a * φ i)) := by
  apply lp.ext
  funext b
  rw [lp.coeFn_sum]
  change pushOp (S ×ˢ T) (Prod.map φ ψ) f x (a,b) = _
  rw [pushOp_apply, sum_product]
  refine Eq.trans ?_ (Finset.sum_apply (M := fun _ : H => ℂ) b S
    (fun i u => pushOp T ψ (fun j => f (i,j)) (fiber x (a * φ i)) u)).symm
  simp only [pushOp_apply]
  rfl



/-- Domination by an ordinary scalar convolution in the first variable.
This is an operator inequality before powers or limits are taken. -/
theorem scalar_domination (S : Finset I) (T : Finset J) (φ : I → G) (ψ : J → H)
    (f : I × J → ℂ) :
    ‖pushOp (S ×ˢ T) (Prod.map φ ψ) f‖ ≤
      ‖pushOp S φ (fun i => (‖pushOp T ψ (fun j => f (i,j))‖ : ℂ))‖ := by
  let A (i : I) := pushOp T ψ (fun j => f (i,j))
  let B := pushOp S φ (fun i => (‖A i‖ : ℂ))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h : ∀ a : G, ‖fiberNorm (pushOp (S ×ˢ T) (Prod.map φ ψ) f x) a‖ ≤
      ‖B (fiberNorm x) a‖ := by
    intro a
    rw [fiberNorm_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), fiber_action]
    have e : B (fiberNorm x) a = ((∑ i ∈ S, ‖A i‖ * ‖fiber x (a * φ i)‖ : ℝ) : ℂ) := by
      simp [B]
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (A i).le_opNorm _)
  have h' := (lp.norm_mono (by simp) h).trans (B.le_opNorm (fiberNorm x))
  simpa only [norm_fiberNorm] using h'

/-- Whole-support estimate for a pushforward, with the coefficient norm
calculated on the original index set. -/
def Bound (S : Finset I) (φ : I → G) (D : ℝ) : Prop :=
  ∀ f : I → ℂ, ‖pushOp S φ f‖ ≤ D * Real.sqrt (∑ i ∈ S, ‖f i‖^2)

/-- Lemma 4.1, binary induction step. It applies to distinct finite balls
and distinct maps as well as to Cartesian powers of a single ball. -/
theorem Bound.prod {S : Finset I} {T : Finset J} {φ : I → G} {ψ : J → H}
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hs : Bound S φ D) (ht : Bound T ψ E) :
    Bound (S ×ˢ T) (Prod.map φ ψ) (D * E) := by
  intro f
  refine (scalar_domination S T φ ψ f).trans ((hs _).trans ?_)
  rw [mul_assoc, sum_product]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [← Real.sqrt_sq hE, ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have b := pow_le_pow_left₀ (norm_nonneg _) (ht (fun j => f (i,j))) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at b
  exact b


/-- Restrict the source support while retaining the same constant. -/
theorem Bound.restrict {S T : Finset I} {φ : I → G} {D : ℝ}
    (hs : Bound S φ D) (ht : T ⊆ S) :
    Bound T φ D := by
  classical
  intro f
  have b := hs (fun i => if i ∈ T then f i else 0)
  have eq : S.filter (· ∈ T) = T := by ext i; simp [and_iff_right_of_imp (@ht i)]
  have hzero (i : I) : (0 : ℂ) • rightRegular (φ i) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact zero_smul ℂ (rightRegular (φ i) x)
  simp only [pushOp, ite_smul, hzero, apply_ite norm, norm_zero, ite_pow,
    zero_pow (by decide : 2 ≠ 0), ← sum_filter, eq] at b
  exact b

universe u
/-- Nested Cartesian power with q + 1 factors. -/
def Power (X : Type u) : ℕ → Type u
  | 0 => X
  | q + 1 => X × Power X q

instance powerGroup (X : Type u) [Group X] : (q : ℕ) → Group (Power X q)
  | 0 => inferInstanceAs (Group X)
  | q + 1 =>
    let _ := powerGroup X q
    inferInstanceAs (Group (X × Power X q))

def powerSet (S : Finset I) : (q : ℕ) → Finset (Power I q)
  | 0 => S
  | q + 1 => S ×ˢ powerSet S q

def powerMap (φ : I → G) : (q : ℕ) → Power I q → Power G q
  | 0 => φ
  | q + 1 => Prod.map φ (powerMap φ q)

/-- The Cartesian power estimate with one common constant per factor. -/
theorem Bound.power {S : Finset I} {φ : I → G} {D : ℝ}
    (hD : 0 ≤ D) (hs : Bound S φ D) (q : ℕ) :
    Bound (powerSet S q) (powerMap φ q) (D ^ (q+1)) := by
  induction q with
  | zero =>
    rw [pow_one]
    exact hs
  | succ q ih =>
    rw [pow_succ']
    exact Bound.prod hD (pow_nonneg hD _) hs ih

end Cayley.Convolution
