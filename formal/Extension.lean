import Norm
import BridgeAssembly

/-!
# From finite balls in one coordinate to permutation extensions

A column tuple determines a source element when the permutation is fixed.
The cost of putting the slices back together is the square root of the
number of permutations. No injectivity of the target map is needed.
-/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace Cayley.Convolution
variable {I J X F H : Type} [Group F] [Group H]

/-- Reindex a finite-support convolution estimate along an injection
on the specified subset. -/
theorem Bound.reindex {S : Finset I} {B : Finset J} {φ : J → H} {D : ℝ}
    (hb : Bound B φ D) (a : I → J) (h : ∀ i ∈ S, a i ∈ B) (hi : Set.InjOn a S) :
    Bound S (φ ∘ a) D := by
  intro f
  let c : J → ℂ := fun j => if he : ∃ i ∈ S, a i = j then f he.choose else 0
  have e : ∀ i ∈ S, c (a i) = f i := by
    intro i hi'
    have he : ∃ j ∈ S, a j = a i := ⟨i, hi', rfl⟩
    rw [show c (a i) = f he.choose by simp only [c, dite_eq_left he]]
    exact congrArg f (hi he.choose_spec.1 hi' he.choose_spec.2)
  have sub : S.image a ⊆ B := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    exact h i hi'
  have b := hb.restrict sub c
  unfold pushOp at *
  rw [sum_image hi, sum_image hi] at b
  have eq : ∑ i ∈ S, c (a i) • rightRegular (φ (a i)) =
      ∑ i ∈ S, f i • rightRegular ((φ ∘ a) i) :=
    sum_congr rfl fun i hi' => by rw [e i hi']; rfl
  have ee : ∑ i ∈ S, ‖c (a i)‖^2 = ∑ i ∈ S, ‖f i‖^2 :=
    sum_congr rfl fun i hi' => by rw [e i hi']
  rwa [eq, ee] at b

/-- Record all coordinates in the nested Cartesian product of Product.lean. -/
def pack {A : Type} : (n : ℕ) → (Fin (n+1) → A) → Power A n
  | 0, v => v 0
  | n+1, v => (v 0, pack n (fun i => v i.succ))

theorem pack_injective {A : Type} (n : ℕ) : Function.Injective (pack (A := A) n) := by
  intro u v h
  induction n with
  | zero =>
    funext i
    rw [show i = 0 by omega]
    exact h
  | succ n ih =>
    have eh := Prod.mk.inj (show (u 0, pack n fun i => u i.succ) = (v 0, pack n fun i => v i.succ) from h)
    funext i
    exact Fin.cases eh.1 (fun j => congrFun (ih eh.2) j) i

theorem pack_mem {A : Type} {B : Finset A} (n : ℕ) (v : Fin (n+1) → A)
    (hv : ∀ i, v i ∈ B) : pack n v ∈ powerSet B n := by
  induction n with
  | zero => exact hv 0
  | succ n ih => exact mem_product.mpr ⟨hv 0, ih _ (fun i => hv i.succ)⟩

omit [Group F] [Group H] in
theorem pack_map (ψ : F → H) (n : ℕ) (v : Fin (n+1) → F) :
    powerMap ψ n (pack n v) = pack n (fun i => ψ (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih (fun i => v i.succ))

def packHom (H : Type) [Group H] (n : ℕ) : (Fin (n+1) → H) →* Power H n where
  toFun := pack n
  map_one' := by
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext rfl ih
  map_mul' v w := by
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext rfl (ih (fun i => v i.succ) (fun i => w i.succ))



/-- A coordinate enumeration yields a faithful homomorphism into the
recursive product without changing any coordinate lengths. -/
def enumerate (e : Fin (n+1) ≃ X) : (X → H) →* Power H n where
  toFun v := pack n (v ∘ e)
  map_one' := (packHom H n).map_one
  map_mul' v w := (packHom H n).map_mul (v ∘ e) (w ∘ e)

theorem enumerate_injective (e : Fin (n+1) ≃ X) :
    Function.Injective (enumerate (H := H) e) := by
  intro u v h
  have h' : u ∘ e = v ∘ e := pack_injective n h
  exact e.surjective.injective_comp_right h'

theorem Bound.tuples [Fintype X] [Nonempty X] {B : Finset F} {ψ : F → H}
    {D : ℝ} (hD : 0 ≤ D) (hB : Bound B ψ D) (S : Finset I) (a : I → X → F)
    (hi : Set.InjOn a S) (ha : ∀ i ∈ S, ∀ x, a i x ∈ B) :
    Bound S (fun i x => ψ (a i x)) (D ^ Fintype.card X) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := X)).ne'
  change Fintype.card X = n + 1 at hn
  let e := (Fintype.equivFinOfCardEq hn).symm
  let g : I → X → H := fun i x => ψ (a i x)
  let r : I → Power F n := fun i => pack n (a i ∘ e)
  have hr : Set.InjOn r S := by
    intro i hi' j hj h
    exact hi hi' hj (enumerate_injective e h)
  have hc : ∀ i ∈ S, r i ∈ powerSet B n :=
    fun i hi' => pack_mem n (a i ∘ e) (fun j => ha i hi' (e j))
  intro f
  have b := (hB.power hD n).reindex r hc hr f
  have he : powerMap ψ n ∘ r = enumerate e ∘ g := by
    funext i
    exact pack_map ψ n (a i ∘ e)
  rwa [he, subgroup_norm (enumerate e) (enumerate_injective e) S g f, ← hn] at b

theorem Bound.fixed_perm [Fintype X] [Nonempty X] {B : Finset F} {ψ : F →* H}
    {D : ℝ} (hD : 0 ≤ D) (hB : Bound B ψ D) (S : Finset I) (a : I → Wreath X F)
    (hi : Set.InjOn a S) (ha : ∀ i ∈ S, ∀ x, (a i).label x ∈ B)
    (p : Equiv.Perm X) (hp : ∀ i ∈ S, (a i).perm = p) :
    Bound S (Wreath.map ψ ∘ a) (D ^ Fintype.card X) := by
  have inj : Set.InjOn (fun i => (a i).label) S := by
    intro i hi' j hj he
    exact hi hi' hj (Wreath.ext (fun x => by rw [hp i hi', hp j hj]) (congrFun he))
  let h : Wreath X H := ⟨p.symm, fun _ => 1⟩
  let g (i : I) (x : X) := ψ ((a i).label x)
  have e : ∀ i ∈ S, ((Wreath.map ψ ∘ a) i) * h = Wreath.base (g i) := by
    intro i hi'
    apply Wreath.ext
    · intro x
      change p.symm ((a i).perm x) = x
      rw [hp i hi', Equiv.symm_apply_apply]
    · intro x
      exact mul_one _
  intro f
  change ‖pushOp S (Wreath.map ψ ∘ a) f‖ ≤ _
  rw [← translate_norm S _ f h, pushOp_congr S (h := Wreath.base ∘ g) f e,
    subgroup_norm Wreath.base Wreath.base_injective S g f]
  exact hB.tuples hD S (fun i => (a i).label) inj ha f

/-- Orthogonal bookkeeping for finite support partitions. -/
theorem Bound.partition [Fintype J] [DecidableEq J] {S : Finset I} {a : I → H}
    {D : ℝ} (hD : 0 ≤ D) (color : I → J)
    (hs : ∀ j, Bound (S.filter (fun i => color i = j)) a D) :
    Bound S a (Real.sqrt (Fintype.card J) * D) := by
  intro f
  let U (j : J) := S.filter (fun i => color i = j)
  let b (j : J) := Real.sqrt (∑ i ∈ U j, ‖f i‖^2)
  have hm : ∑ j, (b j)^2 = ∑ i ∈ S, ‖f i‖^2 := by
    refine Eq.trans (sum_congr rfl fun j _ => Real.sq_sqrt (show 0 ≤ ∑ i ∈ U j, ‖f i‖^2 by positivity)) ?_
    exact sum_fiberwise S color _
  have e : pushOp S a f = ∑ j, pushOp (U j) a f :=
    (sum_fiberwise S color _).symm
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hs j f).trans ?_)
  rw [← mul_sum, mul_comm (Real.sqrt _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  have z := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : J => 1) b
  rw [hm] at z
  simpa using z

/-- Global estimate for the actual permutation extension. The source
only needs to be injectively labelled on this finite support. -/
theorem Bound.wreath [Fintype X] [Nonempty X] {B : Finset F} {ψ : F →* H}
    {D : ℝ} (hD : 0 ≤ D) (hB : Bound B ψ D) (S : Finset I) (a : I → Wreath X F)
    (hi : Set.InjOn a S) (ha : ∀ i ∈ S, ∀ x, (a i).label x ∈ B) :
    Bound S (Wreath.map ψ ∘ a)
      (Real.sqrt ((Fintype.card X).factorial : ℝ) * D ^ Fintype.card X) := by
  rw [← Fintype.card_perm]
  apply Bound.partition (by positivity) (fun i => (a i).perm)
  intro p
  refine hB.fixed_perm hD _ a (hi.mono (filter_subset _ _)) ?_ p ?_
  · exact fun i hi' => ha i (mem_filter.mp hi').1
  · exact fun _ hi' => (mem_filter.mp hi').2


/-- Specialization for the free-ball theorem, where the domain group is
already represented by a finite permutation extension. -/
theorem wreath_bound [Fintype X] [Nonempty X] {ψ : F →* H}
    {D : ℝ} (hD : 0 ≤ D) (P : F → Prop)
    (hb : ∀ B : Finset F, (∀ b ∈ B, P b) → Bound B ψ D)
    (S : Finset I) (a : I → Wreath X F) (hi : Set.InjOn a S)
    (ha : ∀ i ∈ S, ∀ x, P ((a i).label x)) :
    Bound S (Wreath.map ψ ∘ a)
      (Real.sqrt ((Fintype.card X).factorial : ℝ) * D ^ Fintype.card X) := by
  let B := S.biUnion fun i => univ.image (a i).label
  have he : ∀ b ∈ B, P b := by
    intro b h
    obtain ⟨i,hi',h'⟩ := mem_biUnion.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h'
    exact ha i hi' x
  refine (hb B he).wreath hD S a hi ?_
  intro i hi' x
  exact mem_biUnion.mpr ⟨i, hi', mem_image_of_mem _ (mem_univ _)⟩

end Cayley.Convolution


namespace Cayley

/-- A nonnegative finite test on a group of any cardinality. -/
structure Table (H : Type) where
  S : Finset H
  v : H → ℝ
  nn : ∀ a, 0 ≤ v a
  supported : ∀ a ∉ S, v a = 0
  unit : ∑ a ∈ S, (v a)^2 = 1

namespace Table
open Convolution
variable {H X : Type} [Group H] (t : Table H)

def score (g : H) : ℝ := ∑ a ∈ t.S, t.v a * t.v (a*g)

lemma score_nonneg (g : H) : 0 ≤ t.score g :=
  sum_nonneg fun a _ => mul_nonneg (t.nn a) (t.nn _)

omit [Group H] in
private lemma hasSum_table : HasSum (fun a => ‖(t.v a : ℂ)‖^2) 1 := by
  have h : HasSum (fun a => (t.v a)^2) 1 := by
    rw [← t.unit]
    exact hasSum_sum_of_ne_finset_zero (fun a ha => by simp [t.supported a ha])
  simpa using h

def test : Space H :=
  ⟨fun a => t.v a, by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using t.hasSum_table.summable⟩

omit [Group H] in
@[simp] lemma test_norm : ‖t.test‖ = 1 := by
  have e : HasSum (fun a => ‖t.test a‖^2) (‖t.test‖^2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by simp) t.test
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((e.unique t.hasSum_table).trans (one_pow _).symm)

lemma score_eq (g : H) : (⟪rightRegular g t.test,t.test⟫_ℂ).re = t.score g := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := t.S)]
  · simp [score, Complex.re_sum, test, RCLike.inner_apply]
  · intro a ha
    simp [test, t.supported a ha]

section Wreath
variable [Fintype X] [DecidableEq X]

def pairsEquiv : Equiv.Perm X × (X → H) ≃ Wreath X H where
  toFun a := ⟨a.1, a.2⟩
  invFun a := (a.perm, a.label)
  left_inv _ := rfl
  right_inv _ := rfl

def boxSet (X : Type) [Fintype X] [DecidableEq X] (S : Finset H) :=
  (univ ×ˢ Wreath.box X S).map (pairsEquiv (H := H)).toEmbedding

omit [Group H] in
lemma sum_box (S : Finset H) (f : Wreath X H → ℝ) :
    ∑ g ∈ boxSet X S, f g = ∑ p : Equiv.Perm X, ∑ c ∈ Wreath.box X S, f ⟨p,c⟩ := by
  rw [boxSet, sum_map, sum_product]
  rfl

def ofVector (S : Finset H) (ξ : X → H → ℝ)
    (hn : ∀ g : Wreath X H, 0 ≤ Wreath.vector ξ g)
    (hs : ∀ g : Wreath X H, g.label ∉ Wreath.box X S → Wreath.vector ξ g = 0)
    (hu : (∑ p : Equiv.Perm X, ∑ c ∈ Wreath.box X S, (Wreath.vector ξ ⟨p,c⟩)^2) = 1) :
    Table (Wreath X H) where
  S := boxSet X S
  v := Wreath.vector ξ
  nn := hn
  supported g hg := hs g fun hm => hg (mem_map.mpr ⟨(g.perm,g.label),
    mem_product.mpr ⟨mem_univ _,hm⟩,rfl⟩)
  unit := by rw [sum_box]; exact hu

lemma ofVector_score (S : Finset H) (ξ : X → H → ℝ)
    (hn : ∀ g : Wreath X H, 0 ≤ Wreath.vector ξ g)
    (hs : ∀ g : Wreath X H, g.label ∉ Wreath.box X S → Wreath.vector ξ g = 0)
    (hu : (∑ p : Equiv.Perm X, ∑ c ∈ Wreath.box X S, (Wreath.vector ξ ⟨p,c⟩)^2) = 1)
    (g : Wreath X H) : (ofVector S ξ hn hs hu).score g = Wreath.score S ξ g := by
  unfold score
  exact sum_box S (fun a => Wreath.vector ξ a * Wreath.vector ξ (a*g))

/-- The same finite test in every coordinate, with uniform permutation weight. -/
def repeatTest (X : Type) [Fintype X] [DecidableEq X] : Table (Wreath X H) :=
  ofVector t.S (fun _ => t.v)
    (fun _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (prod_nonneg fun _ _ => t.nn _))
    (fun _ => Wreath.supported (fun _ => t.supported))
    (Wreath.unit t.S _ (fun _ => t.unit))

theorem repeat_score (g : Wreath X H) :
    (t.repeatTest X).score g = ∏ x, t.score (g.label x) := by
  calc
    _ = Wreath.score t.S (fun _ : X => t.v) g :=
      sum_box t.S (fun a => Wreath.vector (fun _ : X => t.v) a * Wreath.vector (fun _ : X => t.v) (a*g))
    _ = _ := Wreath.score_eq _ _ _

theorem repeat_defect (g : Wreath X H) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, 1 - t.score (g.label x) ≤ δ) :
    1 - (t.repeatTest X).score g ≤ Fintype.card X * δ := by
  rw [repeat_score]
  simpa using Wreath.defect (fun x => t.score (g.label x)) (fun _ => δ)
    (fun _ => t.score_nonneg _) (fun _ => hd) h univ

end Wreath


/-- Squared displacement and scalar deficit differ exactly by a factor of two. -/
theorem defect_sq (g : H) :
    ‖rightRegular g t.test - t.test‖^2 = 2 * (1 - t.score g) := by
  rw [norm_sub_sq (𝕜 := ℂ), Walk.rightRegular_norm, test_norm]
  change (1 : ℝ)^2 - 2 * (⟪rightRegular g t.test,t.test⟫_ℂ).re + 1^2 = _
  rw [score_eq]
  ring

private lemma regular_mul (g h : H) (x : Space H) :
    rightRegular (g*h) x = rightRegular g (rightRegular h x) := by
  apply lp.ext
  funext a
  simp [mul_assoc]

private lemma regular_one (x : Space H) : rightRegular 1 x = x := by
  apply lp.ext
  funext a
  simp

lemma disp_inv (g : H) :
    ‖rightRegular g⁻¹ t.test - t.test‖ = ‖rightRegular g t.test - t.test‖ := by
  rw [← Walk.rightRegular_norm (rightRegular g⁻¹ t.test - t.test) g, map_sub,
    ← regular_mul, mul_inv_cancel, regular_one, norm_sub_rev]

lemma disp_mul (g h : H) :
    ‖rightRegular (g*h) t.test - t.test‖ ≤
      ‖rightRegular g t.test - t.test‖ + ‖rightRegular h t.test - t.test‖ := by
  calc
    _ ≤ ‖rightRegular (g*h) t.test - rightRegular g t.test‖ +
        ‖rightRegular g t.test - t.test‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [regular_mul, ← map_sub, Walk.rightRegular_norm, add_comm]

variable {r : ℕ} (ψ : FreeGroup (Fin r) →* H)

theorem word_displacement {δ : ℝ} (h : ∀ s : Fin r, 1 - t.score (ψ (FreeGroup.of s)) ≤ δ)
    (l : List (Fin r × Bool)) :
    ‖rightRegular (ψ (FreeGroup.mk l)) t.test - t.test‖ ≤
      l.length * Real.sqrt (2 * δ) := by
  induction l with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin r × Bool)) = 1 from rfl, map_one, regular_one]
    simp
  | cons b l ih =>
    have letter (s : Fin r) :
        ‖rightRegular (ψ (FreeGroup.of s)) t.test - t.test‖ ≤ Real.sqrt (2 * δ) := by
      apply Real.le_sqrt_of_sq_le
      rw [defect_sq]
      linarith [h s]
    have bnd : ‖rightRegular (ψ (FreeGroup.mk [b])) t.test - t.test‖ ≤ Real.sqrt (2 * δ) := by
      rcases b with ⟨s, _ | _⟩
      · rw [show FreeGroup.mk [(s,false)] = (FreeGroup.of s)⁻¹ from rfl, map_inv, disp_inv]
        exact letter s
      · exact letter s
    rw [show FreeGroup.mk (b :: l) = FreeGroup.mk [b] * FreeGroup.mk l from rfl, map_mul,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (t.disp_mul _ _).trans (add_le_add bnd ih)

/-- Every word in a fixed ball has deficit at most K² times the
basis-letter deficit. -/
theorem word_defect {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ s : Fin r, 1 - t.score (ψ (FreeGroup.of s)) ≤ δ)
    {K : ℕ} (w : FreeGroup (Fin r)) (hw : w.toWord.length ≤ K) :
    1 - t.score (ψ w) ≤ (K : ℝ)^2 * δ := by
  have b := t.word_displacement ψ h w.toWord
  rw [FreeGroup.mk_toWord] at b
  have e := pow_le_pow_left₀ (norm_nonneg _) (b.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (Real.sqrt_nonneg _))) 2
  rw [defect_sq, mul_pow, Real.sq_sqrt (by positivity)] at e
  linarith

end Table

namespace Routing

variable {G I X Y J : Type} [Group G] [Fintype I] [Fintype X] [Group J]
    {r k L : ℕ} {ψ : FreeGroup (Fin r) →* Wreath Y J}

/-- Quantitative individual-image assertion on the exact same wreath map
used in the finite-ball bound. The walk can have projected repetitions. -/
theorem HasTest.radius (ht : HasTest ψ k L) (μ : Walk G I) (hs : μ.Symmetric)
    (a : G →* Wreath X (FreeGroup (Fin r))) (K : ℕ)
    (hK : ∀ i x, ((a (μ.step i)).label x).toWord.length ≤ K) :
    1 - μ.radius ((Wreath.map ψ).comp a).ker ≤
      Fintype.card X * ((K:ℝ)^2 * (4 * ((k-1:ℕ):ℝ) / L)) := by
  obtain ⟨fy,dy,S,ξ,hn,hsupp,hu,hb⟩ := ht
  let t := Table.ofVector S ξ hn hsupp hu
  let δ : ℝ := 4 * ((k-1:ℕ):ℝ) / L
  have b : ∀ s : Fin r, 1 - t.score (ψ (FreeGroup.of s)) ≤ δ := by
    intro s
    rw [show t = _ from rfl, Table.ofVector_score]
    exact hb s
  let T := t.repeatTest X
  rw [sub_le_comm]
  apply μ.radius_of_test _ hs T.test T.test_norm
  intro i
  rw [Table.score_eq, sub_le_comm]
  apply t.repeat_defect _ (by positivity)
  intro x
  exact t.word_defect ψ (by unfold δ; positivity) b _ (hK i x)

end Routing
end Cayley
