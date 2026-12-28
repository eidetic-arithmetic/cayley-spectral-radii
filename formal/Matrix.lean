import Powering

/-!
# Matrix-valued norm convergence

A rectangular group-ring matrix is specified by a finite set of labels
and a complex matrix for each label. Repeated group elements are allowed.
The represented operator acts between the actual counting-measure Hilbert
spaces. A scalar whole-ball estimate is applied to the individual entries
of a power of the matrix, before taking roots.
-/

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace Cayley
open Convolution

structure RingMatrix (I J G : Type) where
  L : Type
  [labels : Fintype L]
  step : L → G
  coeff : I → J → L → ℂ

attribute [instance] RingMatrix.labels

namespace RingMatrix
variable {I J K G H : Type}

private theorem norm_fiber_le (x : Space (I × G)) (i : I) :
    ‖fiber x i‖ ≤ ‖x‖ := by
  have h := lp.norm_apply_le_norm (by simp) (fiberNorm x) i
  rwa [fiberNorm_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    norm_fiberNorm] at h

def project (i : I) : Space (I × G) →L[ℂ] Space G :=
  LinearMap.mkContinuous
    { toFun := fun x => fiber x i
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by intro x; rw [one_mul]; exact norm_fiber_le x i)

private theorem mass_sum {A : Type} (x : Space A) :
    HasSum (fun a => ‖x a‖^2) (‖x‖^2) := by
  simpa [Real.rpow_two] using lp.hasSum_norm (by simp) x

private theorem row_mass (x : Space G) (i : I) :
    HasSum (fun p : I × G => ‖if i = p.1 then x p.2 else (0 : ℂ)‖^2) (‖x‖^2) := by
  refine (show Function.Injective (fun a : G => (i,a)) from
    fun _ _ h => congrArg Prod.snd h).hasSum_iff ?_ |>.mp ?_
  · rintro ⟨j,a⟩ h
    have ne : i ≠ j := by rintro rfl; exact h ⟨a,rfl⟩
    simp [ne]
  · simpa [Function.comp_def] using mass_sum x

def row (i : I) (x : Space G) : Space (I × G) :=
  ⟨fun p => if i = p.1 then x p.2 else 0, by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa [Real.rpow_two] using (row_mass x i).summable⟩

@[simp] theorem norm_row (i : I) (x : Space G) : ‖row i x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((mass_sum _).unique (row_mass x i))

def insertRow (i : I) : Space G →L[ℂ] Space (I × G) :=
  LinearMap.mkContinuous
    { toFun := row i
      map_add' := by
        intro x y
        apply lp.ext
        funext a
        change (if i = a.1 then x a.2 + y a.2 else 0) = _ + _
        by_cases h : i = a.1 <;> simp [row, h]
      map_smul' := by
        intro c x
        apply lp.ext
        funext a
        change (if i = a.1 then c * x a.2 else 0) = c * (row i x a)
        by_cases h : i = a.1 <;> simp [row, h] }
    1 (by intro x; rw [one_mul]; exact (norm_row i x).le)

@[simp] theorem insertRow_apply (i : I) (x : Space G) (p : I × G) :
    insertRow i x p = if i = p.1 then x p.2 else 0 := rfl

theorem inner_row (i : I) (x : Space G) (y : Space (I × G)) :
    ⟪insertRow i x, y⟫_ℂ = ⟪x, project i y⟫_ℂ := by
  refine (lp.hasSum_inner _ _).unique ?_
  refine (show Function.Injective (fun a : G => (i,a)) from
    fun _ _ h => congrArg Prod.snd h).hasSum_iff ?_ |>.mp ?_
  · rintro ⟨j,a⟩ h
    have ne : i ≠ j := by rintro rfl; exact h ⟨a,rfl⟩
    simp [ne]
  · simpa [Function.comp_def, project, fiber] using lp.hasSum_inner (𝕜 := ℂ) x (project i y)

variable [Fintype I] [Fintype J] [Fintype K] [Group G] [Group H]

def op (M : RingMatrix I J G) (φ : G →* H) :
    Space (J × H) →L[ℂ] Space (I × H) :=
  ∑ i, ∑ j, (insertRow i).comp ((pushOp univ (φ ∘ M.step) (M.coeff i j)).comp (project j))

theorem op_apply (M : RingMatrix I J G) (φ : G →* H) (x : Space (J × H)) (i : I) (a : H) :
    M.op φ x (i,a) = ∑ j, ∑ l, M.coeff i j l * x (j,a * φ (M.step l)) := by
  simp only [op, sum_apply, ContinuousLinearMap.comp_apply, lp.coeFn_sum]
  rw [Finset.sum_apply]
  refine Eq.trans (sum_eq_single i ?_ ?_) ?_
  · intro u _ hu
    rw [Finset.sum_apply]
    simp [hu]
  · simp
  · rw [Finset.sum_apply]
    simp [project, fiber]


/-- Matrix product, retaining every convolution term as a separate label. -/
def mul (A : RingMatrix I J G) (B : RingMatrix J K G) : RingMatrix I K G where
  L := J × A.L × B.L
  step a := A.step a.2.1 * B.step a.2.2
  coeff i k a := A.coeff i a.1 a.2.1 * B.coeff a.1 k a.2.2

def star (M : RingMatrix I J G) : RingMatrix J I G where
  L := M.L
  step a := (M.step a)⁻¹
  coeff j i a := conj (M.coeff i j a)

def ident (I G : Type) [Group G] : RingMatrix I I G where
  L := Unit
  step _ := 1
  coeff i j _ := if i = j then 1 else 0

def power (A : RingMatrix I I G) : ℕ → RingMatrix I I G
  | 0 => ident I G
  | n+1 => A.mul (A.power n)

theorem op_mul (A : RingMatrix I J G) (B : RingMatrix J K G) (φ : G →* H) :
    (A.mul B).op φ = (A.op φ).comp (B.op φ) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ⟨i,a⟩
  simp only [ContinuousLinearMap.comp_apply, op_apply, mul, Fintype.sum_prod_type,
    mul_sum, map_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

theorem op_ident (φ : G →* H) : (ident I G).op φ = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ⟨i,a⟩
  simp [op_apply, ident]

theorem op_power (M : RingMatrix I I G) (φ : G →* H) (m : ℕ) :
    (M.power m).op φ = (M.op φ)^m := by
  induction m with
  | zero => rw [power, op_ident, pow_zero]
  | succ m ih =>
    rw [power, op_mul, ih, pow_succ']
    rfl

omit [Group G] in
private theorem shifted_inner (g : H) (x y : Space H) :
    ⟪rightRegular g x, y⟫_ℂ = ⟪x, rightRegular g⁻¹ y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (Equiv.mulRight g).tsum_eq (fun a => ⟪x a, rightRegular g⁻¹ y a⟫_ℂ)]
  simp

omit [Fintype I] [Group G] in
private theorem inner_row' (i : I) (x : Space G) (y : Space (I × G)) :
    ⟪y,insertRow i x⟫_ℂ = ⟪project i y,x⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (inner_row i x y)

theorem op_star (M : RingMatrix I J G) (φ : G →* H)
    (x : Space (J × H)) (y : Space (I × H)) :
    ⟪M.op φ x, y⟫_ℂ = ⟪x, M.star.op φ y⟫_ℂ := by
  simp only [op, sum_apply, sum_inner, inner_sum, ContinuousLinearMap.comp_apply,
    inner_row, inner_row']
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [pushOp, sum_apply, smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, star, Function.comp_apply, map_inv, shifted_inner]
  rfl

theorem square_symm (M : RingMatrix I J G) (φ : G →* H)
    (x y : Space (J × H)) :
    ⟪(M.star.mul M).op φ x,y⟫_ℂ = ⟪x,(M.star.mul M).op φ y⟫_ℂ := by
  rw [op_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← op_star]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (M.op_star φ y (M.op φ x)).symm

theorem norm_square (M : RingMatrix I J G) (φ : G →* H) :
    ‖(M.star.mul M).op φ‖ = ‖M.op φ‖^2 := by
  rw [op_mul]
  apply le_antisymm
  · have hs : ‖M.star.op φ‖ ≤ ‖M.op φ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      by_cases h : M.star.op φ y = 0
      · rw [h,norm_zero]; positivity
      let x := M.star.op φ y
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
      calc
        _ = ‖⟪x,x⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _), sq]
        _ = ‖⟪M.op φ x,y⟫_ℂ‖ := by rw [M.op_star φ x y]
        _ ≤ ‖M.op φ‖ * ‖x‖ * ‖y‖ := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((M.op φ).le_opNorm _) (norm_nonneg _))
        _ = _ := by unfold x; ring
    rw [sq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · apply (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mp
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    calc
      _ = ‖⟪M.op φ x, M.op φ x⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ = ‖⟪x,(M.star.op φ).comp (M.op φ) x⟫_ℂ‖ := by rw [op_star]; rfl
      _ ≤ ‖x‖ * (‖(M.star.op φ).comp (M.op φ)‖ * ‖x‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = _ := by ring



/-- One column of the source regular matrix, restricted to a fixed
output coordinate. -/
def column (M : RingMatrix I J G) (i : I) (j : J) : Space G :=
  fiber (M.op (MonoidHom.id G) (insertRow j (Walk.delta 1 1))) i

theorem column_apply (M : RingMatrix I J G) (i : I) (j : J) (g : G) :
    M.column i j g = ∑ l, M.coeff i j l * Walk.delta (1 : G) 1 (g * M.step l) := by
  change M.op (MonoidHom.id G) (insertRow j (Walk.delta 1 1)) (i,g) = _
  rw [op_apply, sum_eq_single j]
  · simp
  · intro j' _ ne
    simp [Ne.symm ne]
  · simp

theorem norm_column (M : RingMatrix I J G) (i : I) (j : J) :
    ‖M.column i j‖ ≤ ‖M.op (MonoidHom.id G)‖ := by
  refine (norm_fiber_le _ _).trans (((M.op _).le_opNorm _).trans ?_)
  change ‖M.op (MonoidHom.id G)‖ * ‖row j (Walk.delta (1 : G) 1)‖ ≤ _
  simp

/-- Coefficients are recovered at the source before projecting.
Several labels with the same source value are automatically combined. -/
theorem column_push (M : RingMatrix I J G) (φ : G →* H) (i : I) (j : J)
    (S : Finset G) (hs : ∀ l, M.step l ∈ S) :
    pushOp univ (φ ∘ M.step) (M.coeff i j) =
      pushOp S φ (fun g => M.column i j g⁻¹) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext a
  rw [pushOp_apply, pushOp_apply]
  simp only [column_apply, sum_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single_of_mem _ (hs l)]
  · simp [Walk.delta]
  · intro g _ hg
    simp [Walk.delta, lp.single_apply, inv_mul_eq_one, hg]

omit [Fintype I] [Fintype J] [Group H] in
private lemma block_norm (i : I) (j : J) (A : Space H →L[ℂ] Space H) :
    ‖(insertRow i).comp (A.comp (project j))‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖row i (A (fiber x j))‖ ≤ _
  rw [norm_row]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fiber_le _ _) (norm_nonneg _))

/-- Uniform matrix estimate for a finite support. The rectangular
dimension factor is harmless on taking roots. -/
theorem transfer (M : RingMatrix I J G) (φ : G →* H) (S : Finset G)
    (hs : ∀ l, M.step l ∈ S) {D : ℝ} (hd : 0 ≤ D) (hb : Bound S φ D) :
    ‖M.op φ‖ ≤ (Fintype.card I : ℝ) * Fintype.card J * D * ‖M.op (MonoidHom.id G)‖ := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : J, D * ‖M.op (MonoidHom.id G)‖ := by
      unfold op
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      refine (block_norm i j _).trans ?_
      rw [M.column_push φ i j S hs]
      exact (hb _).trans (mul_le_mul_of_nonneg_left
        ((column_bound _ S).trans (M.norm_column i j)) hd)
    _ = _ := by simp [mul_assoc]

/-- A subadditive length, with no properness or generating-set assumption. -/
structure Length (G : Type) [Group G] where
  size : G → ℕ
  one : size 1 = 0
  inv : ∀ g, size g⁻¹ = size g
  mul : ∀ g h, size (g*h) ≤ size g + size h

def Within (M : RingMatrix I J G) (d : Length G) (r : ℕ) : Prop :=
  ∀ l, d.size (M.step l) ≤ r

variable {d : Length G} {r s : ℕ}

omit [Fintype I] [Fintype K] in
theorem Within.mul {A : RingMatrix I J G} {B : RingMatrix J K G}
    (hA : A.Within d r) (hB : B.Within d s) :
    (A.mul B).Within d (r+s) := fun a =>
  (d.mul _ _).trans (Nat.add_le_add (hA a.2.1) (hB a.2.2))

omit [Fintype I] [Fintype J] in
theorem Within.star {M : RingMatrix I J G} (h : M.Within d r) : M.star.Within d r := by
  intro l
  change d.size (M.step l)⁻¹ ≤ r
  rw [d.inv]; exact h l

theorem Within.power {M : RingMatrix I I G} (h : M.Within d r) (n : ℕ) :
    (M.power n).Within d (n*r) := by
  induction n with
  | zero =>
    intro l
    change d.size 1 ≤ _
    rw [d.one]; exact Nat.zero_le _
  | succ n ih =>
    rw [RingMatrix.power, Nat.succ_mul, Nat.add_comm]
    exact h.mul ih

/-- The operator step of the root argument with all parameters exposed. -/
theorem transfer_power (M : RingMatrix I J G) (φ : G →* H) {R m : ℕ} (hm : m ≠ 0)
    (hM : M.Within d r) (hr : 2*m*r ≤ R) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ S : Finset G, (∀ g ∈ S, d.size g ≤ R) → Bound S φ D) :
    ‖M.op φ‖ ^ (2*m) ≤ ((Fintype.card J : ℝ)^2 * D) * ‖M.op (MonoidHom.id G)‖ ^ (2*m) := by
  let B := M.star.mul M
  let S := univ.image (B.power m).step
  have hS : ∀ l, (B.power m).step l ∈ S := fun l => mem_image_of_mem _ (mem_univ _)
  have hR : ∀ g ∈ S, d.size g ≤ R := by
    intro g hg
    obtain ⟨l,_,rfl⟩ := mem_image.mp hg
    exact (((hM.star.mul hM).power m) l).trans (by convert hr using 1; ring)
  rw [pow_mul, pow_mul, ← norm_square, ← norm_square]
  refine (symmetric_norm_pow _ (M.square_symm φ) hm).trans ?_
  have b := (B.power m).transfer φ S hS hd (hb S hR)
  rw [op_power, op_power, ← sq] at b
  exact b.trans (mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hm)) (by positivity))


/-- Transfer any prescribed finite portion of a Hilbert vector. Values
outside the finite subset never have to be supplied in the image. -/
private theorem copy {A B : Type} (x : Space A) (U : Finset A) (a : A → B)
    (hi : Set.InjOn a U) :
    ∃ y : Space B, ‖y‖ ≤ ‖x‖ ∧ ∀ u ∈ U, y (a u) = x u := by
  let c : B → ℂ := fun b => if e : ∃ u ∈ U, a u = b then x e.choose else 0
  have ec : ∀ u ∈ U, c (a u) = x u := by
    intro u hu
    have h : ∃ v ∈ U, a v = a u := ⟨u, hu, rfl⟩
    simp only [c, dite_eq_left h]
    rw [hi h.choose_spec.1 hu h.choose_spec.2]
  let y : Space B := ∑ b ∈ U.image a, lp.single (E := fun _ : B => ℂ) 2 b (c b)
  refine ⟨y, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    have e : ‖y‖^2 = ∑ b ∈ U.image a, ‖c b‖^2 := by
      simpa [Real.rpow_two] using lp.norm_sum_single (E := fun _ : B => ℂ) (p := 2)
        (by simp) c (U.image a)
    rw [e, sum_image hi]
    refine le_trans (le_of_eq (sum_congr rfl fun u hu =>
        congrArg (fun z : ℂ => ‖z‖^2) (ec u hu))) ?_
    simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by simp) x U
  · intro u hu
    unfold y
    rw [lp.coeFn_sum, Finset.sum_apply, sum_eq_single_of_mem (a u) (mem_image_of_mem a hu)]
    · rw [lp.single_apply_self, ec u hu]
    · intro b _ hb
      rw [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hb)]

/-- For finite output coordinates, include all the required input
coordinates in the injectivity test. -/
private def window (M : RingMatrix I J G) (S : Finset (I × G)) : Finset G :=
  (S.image Prod.snd) ∪ S.biUnion fun p => univ.image fun l => p.2 * M.step l

private theorem copy_test (M : RingMatrix I J G) (φ : G →* H)
    (S : Finset (I × G)) (hφ : Set.InjOn φ (M.window S)) (x : Space (J × G)) :
    ∃ y : Space (J × H), ‖y‖ ≤ ‖x‖ ∧
      ∀ p ∈ S, M.op φ y (p.1,φ p.2) = M.op (MonoidHom.id G) x p := by
  let U := (univ : Finset J) ×ˢ M.window S
  let a : J × G → J × H := fun p => (p.1,φ p.2)
  have hi : Set.InjOn a U := by
    intro p hp z hz he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    exact Prod.ext e₁ (hφ (mem_product.mp hp).2 (mem_product.mp hz).2 e₂)
  obtain ⟨y,hy,he⟩ := copy x U a hi
  refine ⟨y,hy,?_⟩
  rintro ⟨i,g⟩ hp
  rw [op_apply, op_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [MonoidHom.id_apply, ← map_mul]
  have hu : (j,g * M.step l) ∈ U := by
    refine mem_product.mpr ⟨mem_univ _,mem_union_right _ ?_⟩
    exact mem_biUnion.mpr ⟨(i,g),hp,mem_image_of_mem _ (mem_univ l)⟩
  exact congrArg (M.coeff i j l * ·) (he _ hu)

private theorem finite_lower (M : RingMatrix I J G) (φ : G →* H)
    (S : Finset (I × G)) (hφ : Set.InjOn φ (M.window S)) (x : Space (J × G)) :
    ∑ p ∈ S, ‖M.op (MonoidHom.id G) x p‖^2 ≤ (‖M.op φ‖ * ‖x‖)^2 := by
  obtain ⟨y,hy,he⟩ := M.copy_test φ S hφ x
  let a : I × G → I × H := fun p => (p.1,φ p.2)
  have hi : Set.InjOn a S := by
    intro p hp z hz e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (hφ (mem_union_left _ (mem_image_of_mem _ hp))
      (mem_union_left _ (mem_image_of_mem _ hz)) e₂)
  have h : ∑ b ∈ S.image a, ‖M.op φ y b‖^2 ≤ ‖M.op φ y‖^2 := by
    simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by simp) (M.op φ y) (S.image a)
  rw [sum_image hi] at h
  refine le_trans ?_ (h.trans (pow_le_pow_left₀ (norm_nonneg _)
    (((M.op φ).le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) _))
  exact le_of_eq (sum_congr rfl fun p hp => congrArg (fun z : ℂ => ‖z‖^2) (he p hp).symm)

variable {T : ℕ → Type} [∀ n, Group (T n)] (π : ∀ n, G →* T n)

/-- Eventual injectivity alone gives the lower norm limit. -/
theorem lower (M : RingMatrix I J G)
    (hinj : ∀ S : Finset G, ∀ᶠ n in atTop, Set.InjOn (π n) S)
    {b : ℝ} (hb : b < ‖M.op (MonoidHom.id G)‖) :
    ∀ᶠ n in atTop, b < ‖M.op (π n)‖ := by
  by_contra! h
  obtain ⟨k,hk⟩ := h.exists
  have hn := le_trans (norm_nonneg _) hk
  apply hb.not_ge
  refine ContinuousLinearMap.opNorm_le_bound _ hn fun x => ?_
  refine lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hn (norm_nonneg _)) fun S => ?_
  obtain ⟨n, hn', hi⟩ := (h.and_eventually (hinj (M.window S))).exists
  simpa [Real.rpow_two] using (M.finite_lower (π n) S hi x).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hn' (norm_nonneg _)) 2)




/-- This formulation of subexponential loss does not require logarithms
or exclude zero values of the bound. -/
def Subexponential (D : ℕ → ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ n in atTop, D n ≤ a ^ (R n)

private theorem absorb {R : ℕ → ℕ} {D : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hd : Subexponential D R) (A : ℝ) (hA : 0 ≤ A)
    {t : ℝ} (ht : 1 < t) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ m : ℕ, m ≠ 0 ∧ 2*m*r ≤ R n ∧ A * D n ≤ t ^ (2*m) := by
  let a := t ^ ((↑(4*r : ℕ) : ℝ)⁻¹ : ℝ)
  have e : a ^ (4*r) = t := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have ha : 1 < a := by
    by_contra! h
    have h' := pow_le_one₀ (show 0 ≤ a by unfold a; positivity) h (n := 4*r)
    exact ht.not_ge (e ▸ h')
  have large := (tendsto_pow_atTop_atTop_of_one_lt ha).comp hR
  filter_upwards [hR.eventually (eventually_ge_atTop (2*r)), hd _ ha,
    large.eventually (eventually_ge_atTop A)] with n hN hD h
  let m := R n / (2*r)
  have hm : 0 < m := Nat.div_pos hN (by omega)
  refine ⟨m, hm.ne', ?_, ?_⟩
  · rw [show 2*m*r = m*(2*r) by ring]
    exact Nat.div_mul_le_self _ _
  · have h' : R n < 2*r*(m+1) := Nat.lt_mul_div_succ _ (by omega)
    have bound : R n + R n ≤ 4*r*(2*m) := by
      have k := Nat.mul_le_mul_left (2*r) (show m+1 ≤ 2*m by omega)
      calc
        _ ≤ 2*r*(2*m) + 2*r*(2*m) := Nat.add_le_add (h'.le.trans k) (h'.le.trans k)
        _ = _ := by ring
    calc
      _ ≤ A * a ^ R n := mul_le_mul_of_nonneg_left hD hA
      _ ≤ a ^ R n * a ^ R n := mul_le_mul_of_nonneg_right h (by positivity)
      _ = a ^ (R n + R n) := (pow_add _ _ _).symm
      _ ≤ a ^ (4*r*(2*m)) := pow_le_pow_right₀ ha.le bound
      _ = _ := by rw [pow_mul, e]

theorem upper (M : RingMatrix I J G) {R : ℕ → ℕ} {D : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hD : Subexponential D R)
    (hb : ∀ᶠ n in atTop, 0 ≤ D n ∧
      ∀ S : Finset G, (∀ g ∈ S, d.size g ≤ R n) → Bound S (π n) (D n))
    {b : ℝ} (hb' : ‖M.op (MonoidHom.id G)‖ < b) :
    ∀ᶠ n in atTop, ‖M.op (π n)‖ < b := by
  let u := ‖M.op (MonoidHom.id G)‖
  have hu : 0 ≤ u := norm_nonneg _
  let a := (b-u) / (u+1)
  have ha : 0 < a := div_pos (sub_pos.mpr hb') (by positivity)
  have hsmall : (1+a) * u < b := by
    have e : a*(u+1) = b-u := div_mul_cancel₀ _ (by positivity)
    linarith
  let r := (univ.sup fun l => d.size (M.step l)) + 1
  have hr : M.Within d r := fun l =>
    (le_sup (f := fun j => d.size (M.step j)) (mem_univ l)).trans (Nat.le_succ _)
  filter_upwards [hb, absorb hR hD ((Fintype.card J : ℝ)^2) (sq_nonneg _)
    (lt_add_of_pos_right 1 ha) (show 0 < r from Nat.succ_pos _)] with n hn h
  obtain ⟨m,hm,hR',ha'⟩ := h
  refine lt_of_le_of_lt ?_ hsmall
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by omega : 2*m ≠ 0)).mp
  rw [mul_pow]
  exact (M.transfer_power _ hm hr hR' hn.1 hn.2).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))

/-- The fixed matrix may be rectangular, including empty dimensions.
No convergence of tensor powers of a representation is assumed. -/
theorem strong_convergence {R : ℕ → ℕ} {D : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hD : Subexponential D R)
    (hb : ∀ᶠ n in atTop, 0 ≤ D n ∧
      ∀ S : Finset G, (∀ g ∈ S, d.size g ≤ R n) → Bound S (π n) (D n))
    (hinj : ∀ S : Finset G, ∀ᶠ n in atTop, Set.InjOn (π n) S)
    (M : RingMatrix I J G) :
    Tendsto (fun n => ‖M.op (π n)‖) atTop (𝓝 ‖M.op (MonoidHom.id G)‖) :=
  tendsto_order.mpr ⟨fun _ h => M.lower π hinj h, fun _ h => M.upper π hR hD hb h⟩

end RingMatrix
end Cayley
