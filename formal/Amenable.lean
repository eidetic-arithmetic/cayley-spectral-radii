import Tree
import Structure
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A common upper ambient group for every marking type

Every finite walk inside the permutation wreath product ℤ² ⋊ Sym(2) has
quadratic support growth. Constant tests on finite coordinate boxes show
that the radius of each symmetric walk is one.
-/

noncomputable section
open Finset Filter Multiplicative
open scoped Classical Topology
namespace Cayley.Upper

abbrev Z := Multiplicative ℤ
abbrev Ambient := Wreath Bool Z

variable {I G : Type} [Fintype I] [Group G]

theorem structural (φ : G →* Ambient) : V φ.ker := by
  let f := zpowersHom (FreeGroup Unit) (FreeGroup.of ())
  have hi : Function.Injective f := by
    intro x y e
    exact toAdd.injective (FreeGroup.freeGroupUnitEquivInt.symm.injective e)
  have hv := V.of_wreath ((Wreath.map f).comp φ)
  rwa [MonoidHom.ker_comp_of_injective _ _ (Wreath.map_injective hi)] at hv

def coord (g : Ambient) (i : Bool) : ℤ := (g.label i).toAdd

@[simp] lemma coord_mul (g h : Ambient) (i : Bool) :
    coord (g*h) i = coord g i + coord h (g.perm i) := rfl

def states (R : ℕ) : Finset Ambient :=
  let S := Finset.Icc (-(R : ℤ)) R
  ((univ : Finset (Equiv.Perm Bool)) ×ˢ S ×ˢ S).image
    (fun z => ⟨z.1,fun i => ofAdd (if i then z.2.1 else z.2.2)⟩)

lemma mem_states {R : ℕ} {g : Ambient} (h : ∀ i, (coord g i).natAbs ≤ R) :
    g ∈ states R := by
  have box (i : Bool) : coord g i ∈ Finset.Icc (-(R : ℤ)) R := by
    have e := h i
    rw [Finset.mem_Icc]
    omega
  refine Finset.mem_image.mpr ⟨(g.perm, coord g true, coord g false),
    Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨box _,box _⟩⟩,?_⟩
  exact Wreath.ext (fun _ => rfl) (fun i => by cases i <;> rfl)

lemma states_card (R : ℕ) :
    (states R).card ≤ (Fintype.card (Equiv.Perm Bool)) * ((2*R+1)^2) := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_product,Finset.card_univ,Int.card_Icc,
    show ((R : ℤ)+1-(-R)).toNat = 2*R+1 by omega,sq]

lemma growth (μ : Walk G I) (φ : G →* Ambient) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ w : Fin n → I, φ (μ.word w) ∈ states (n*K) := by
  let size (z : I × Bool) := (coord (φ (μ.step z.1)) z.2).natAbs
  let K := Finset.univ.sup size
  have bound (i : I) (b : Bool) : (coord (φ (μ.step i)) b).natAbs ≤ K :=
    Finset.le_sup (f := size) (Finset.mem_univ (i,b))
  refine ⟨K,?_⟩
  intro n w
  apply mem_states
  induction n with
  | zero => simp [Walk.word,coord]
  | succ n ih =>
    intro b
    have hw : μ.word w = μ.step (w 0) * μ.word (fun i => w i.succ) := by
      rw [Walk.word,List.ofFn_succ,List.prod_cons]
      rfl
    rw [hw,map_mul,coord_mul,Nat.succ_mul,add_comm (n*K)]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (bound _ b) (ih _ _))

lemma one_le (μ : Walk G I) (φ : G →* Ambient) (hs : μ.Symmetric)
    (n : ℕ) (hn : n ≠ 0) (S : Finset Ambient)
    (h : ∀ w : Fin n → I, φ (μ.word w) ∈ S) : 1 ≤ μ.radius φ.ker ^ n * (S.card : ℝ) := by
  let x := Tree.box S 1
  have he : (μ.op φ ^ n) x 1 = 1 := by
    rw [μ.op_pow_apply]
    simpa [x, Tree.box_apply, h, ← Complex.ofReal_sum] using
      congrArg Complex.ofReal (μ.mass_sum n)
  have hl := (lp.norm_apply_le_norm (by simp) ((μ.op φ ^ n) x) 1).trans
    ((μ.op φ ^ n).le_opNorm x)
  rw [he, norm_one] at hl
  rw [μ.radius_eq_norm φ hs]
  exact hl.trans (mul_le_mul (norm_pow_le' _ (Nat.pos_of_ne_zero hn)) (Tree.box_bound S)
    (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
theorem radius (μ : Walk G I) (φ : G →* Ambient) (hs : μ.Symmetric) :
    μ.radius φ.ker = 1 := by
  apply le_antisymm (μ.radius_le_one _)
  by_contra! hl
  obtain ⟨K,hK⟩ := growth μ φ
  let C := Fintype.card (Equiv.Perm Bool) * (2*K+1)^2
  have tend := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (μ.radius_nonneg φ.ker) hl).mul_const (C : ℝ)
  suffices 1 ≤ (0:ℝ) * C by norm_num at this
  apply ge_of_tendsto tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : (states (n*K)).card ≤ n^2 * C := by
    have h : 2*(n*K)+1 ≤ n*(2*K+1) := by nlinarith
    refine (states_card _).trans ?_
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans
    unfold C
    apply le_of_eq
    ring
  apply (one_le μ φ hs n (by omega) _ (hK n)).trans
  have hcard' : ((states (n*K)).card : ℝ) ≤ (n:ℝ)^2 * C := by exact_mod_cast hcard
  apply (mul_le_mul_of_nonneg_left hcard' (pow_nonneg (μ.radius_nonneg _) n)).trans
  apply le_of_eq
  ring

end Cayley.Upper
