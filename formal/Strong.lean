import Matrix
import Growth

/-!
# Simultaneous strong convergence and individual near invariance

All diagonal images are the canonical quotient groups by intersections of the
displayed kernels. The same list for each index works for every matrix.
-/

noncomputable section
namespace Cayley.Diagonal

open Prefix Convolution Finset Filter
open scoped Classical Topology

variable {G I : Type} [Group G] {q r k L : ℕ}

def AmbientTest (s : I → G) (N : Subgroup G) (ε : ℝ) : Prop :=
  ∃ (H : Type) (_ : Group H) (p : G →* H), p.ker = N ∧
    ∃ x : Space H, ‖x‖ = 1 ∧ ∀ i, ‖rightRegular (p (s i)) x - x‖ ^ 2 ≤ ε

theorem finite_test (s : I → G) {H : Type} [Group H] [Finite H] (p : G →* H)
    {ε : ℝ} (hε : 0 ≤ ε) : AmbientTest s p.ker ε := by
  let _ := Fintype.ofFinite H
  let x : Space H := ⟨fun _ => 1, by
    apply (memℓp_gen_iff (by simp)).mpr
    exact (hasSum_fintype _).summable⟩
  have hx : x ≠ 0 := by
    intro h
    have h' := congrArg (fun z : Space H => z 1) h
    exact one_ne_zero (show (1 : ℂ) = 0 from h')
  refine ⟨H, inferInstance, p, rfl, ‖x‖⁻¹ • x, ?_, fun i => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hx
  · have he : rightRegular (p (s i)) x = x := by apply lp.ext; rfl
    simpa [map_smul,he] using hε

variable (π : G →* Wreath (Fin q) (Free r))

theorem probe_test (s : I → G) (K : ℕ)
    (hK : ∀ i x, ((π (s i)).label x).toWord.length ≤ K)
    (P : Probe r k L) :
    AmbientTest s (outer π P.φ).ker
      (2 * (q * ((K : ℝ)^2 * (4 * ((k-1:ℕ):ℝ) / L)))) := by
  obtain ⟨fy,dy,S,ξ,hn,hsupp,hu,hb⟩ := P.test
  let t := Table.ofVector S ξ hn hsupp hu
  let δ : ℝ := 4 * ((k-1:ℕ):ℝ) / L
  have b : ∀ i : Fin r, 1 - t.score (P.φ (FreeGroup.of i)) ≤ δ := by
    intro i
    rw [show t = _ from rfl, Table.ofVector_score]
    exact hb i
  let T := t.repeatTest (Fin q)
  refine ⟨_,inferInstance,outer π P.φ,rfl,T.test,T.test_norm,fun i => ?_⟩
  rw [Table.defect_sq]
  have h := t.repeat_defect (outer π P.φ (s i))
    (show 0 ≤ (K : ℝ)^2 * δ by unfold δ; positivity)
    (fun x => t.word_defect P.φ (by unfold δ; positivity) b _ (hK i x))
  rw [Fintype.card_fin] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

def spread (g : G) : ℕ := univ.sup fun x => ((π g).label x).toWord.length

lemma label_le (g : G) (x : Fin q) :
    ((π g).label x).toWord.length ≤ spread π g :=
  le_sup (f := fun x => ((π g).label x).toWord.length) (mem_univ _)

private lemma spread_inv (g : G) : spread π g⁻¹ ≤ spread π g := by
  unfold spread
  apply Finset.sup_le
  intro x _
  rw [map_inv, Wreath.label_inv, FreeGroup.toWord_inv, FreeGroup.invRev_length]
  exact label_le π _ _

def length : RingMatrix.Length G where
  size := spread π
  one := by simp [spread, FreeGroup.toWord_one]
  inv g := le_antisymm (spread_inv π g) (by simpa using spread_inv π g⁻¹)
  mul g h := by
    apply Finset.sup_le
    intro x _
    rw [map_mul, Wreath.cocycle]
    apply (FreeGroup.toWord_mul_sublist _ _).length_le.trans
    rw [List.length_append]
    exact Nat.add_le_add (label_le π _ _) (label_le π _ _)


structure Family (G : Type) [Group G] where
  factors : List (Subgroup G)
  virt : ∀ P ∈ factors, V P

namespace Family

variable (A : Family G)

def diag : Subgroup G := A.factors.foldl (· ⊓ ·) ⊤

private lemma meet_list (l : List (Subgroup G)) (hv : ∀ P ∈ l, V P)
    (N : Subgroup G) (hn : V N) : V (l.foldl (· ⊓ ·) N) := by
  induction l generalizing N with
  | nil => exact hn
  | cons P l ih =>
    exact ih (fun _ h => hv _ (List.mem_cons_of_mem _ h)) _
      (hn.meet (hv _ List.mem_cons_self))

theorem diag_virtual : V A.diag := by
  apply meet_list A.factors A.virt
  simpa using V.of_finite (1 : G →* Unit)

instance : A.diag.Normal := A.diag_virtual.normal

def projection : G →* G ⧸ A.diag := QuotientGroup.mk' A.diag

end Family

private lemma canonical_bound {H : Type} [Group H] (φ : G →* H)
    (N : Subgroup G) [N.Normal] (h : N = φ.ker) {S : Finset G} {D : ℝ}
    (hb : Bound S φ D) : Bound S (QuotientGroup.mk' N) D := by
  subst N
  intro f
  rw [← subgroup_norm (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)]
  exact hb f

private lemma canonical_inj {H : Type} [Group H] (φ : G →* H)
    (N : Subgroup G) [N.Normal] (h : N = φ.ker) {S : Set G}
    (hi : Set.InjOn φ S) : Set.InjOn (QuotientGroup.mk' N) S := by
  subst N
  intro g hg h hh e
  exact hi hg hh (congrArg (QuotientGroup.kerLift φ) e)

private lemma joint_inj (hπ : Function.Injective π)
    {I' : Type} (ps : I' → Probe r k L) {m B : ℕ}
    (hi : Set.InjOn (project (r:=r) m) {w | w.toWord.length ≤ B}) :
    Set.InjOn (outer π (joint ps m)) {g | (length π).size g ≤ B} := by
  intro g hg h hh e
  apply hπ
  apply Wreath.ext
  · exact fun x => congrArg (fun w => w.perm x) e
  · intro x
    exact hi ((label_le π g x).trans hg) ((label_le π h x).trans hh)
      (congrArg (fun w => (w.label x).1) e)

private lemma AmbientTest.mono {s : I → G} {N : Subgroup G} {ε η : ℝ}
    (h : AmbientTest s N ε) (he : ε ≤ η) : AmbientTest s N η := by
  obtain ⟨H,g,p,h,x,hx,ht⟩ := h
  exact ⟨H,g,p,h,x,hx,fun i => (ht i).trans he⟩


variable [Fintype I]

/-- One family, one ball and one common estimate for all scalar coefficients
on that ball. Every listed image has an ambient unit test for all steps. -/
theorem stage (hπ : Function.Injective π) (hq : 0 < q) (hr : 2 ≤ r)
    (s : I → G) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (A : Family G) (R : ℕ), j < R ∧
      (∀ P ∈ A.factors, AmbientTest s P (2 * ε)) ∧
      Set.InjOn A.projection {g | (length π).size g ≤ R} ∧
      (∀ S : Finset G, (∀ g ∈ S, (length π).size g ≤ R) →
        Bound S A.projection ((1+ε/2)^R)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨by omega⟩
  let K := (univ.sup fun i => spread π (s i)) + 1
  have hK : ∀ i x, ((π (s i)).label x).toWord.length ≤ K :=
    fun i x => (label_le π _ x).trans
      ((le_sup (f := fun i => spread π (s i)) (mem_univ i)).trans (Nat.le_succ _))
  obtain ⟨k,L,n,hk,hL,hn,near,small⟩ := parameters q r K j hr he
  obtain ⟨J,ps,m,hJ,hm,hinj,hb⟩ := ball r k L (K*n) hk hL
  let _ := Fintype.ofFinite J
  have : NeZero m := ⟨by omega⟩
  have hv : ∀ P ∈ kernels π ps m, V P ∧ AmbientTest s P (2 * ε) := by
    intro P hP
    rcases (kernels_mem π ps m P).mp hP with rfl|⟨i,rfl⟩
    · exact ⟨V.of_finite _, finite_test s _ (by positivity)⟩
    · exact ⟨(ps i).outer_virtual π, (probe_test π s K hK (ps i)).mono
        (mul_le_mul_of_nonneg_left near.le (by norm_num))⟩
  let A : Family G := ⟨kernels π ps m, fun P hP => (hv P hP).1⟩
  let φ := outer π (joint ps m)
  have hφ : A.diag = φ.ker := kernels_fold π ps m
  have hN : n ≤ K*n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨A,n,hn,fun P hP => (hv P hP).2,?_,?_⟩
  · exact canonical_inj φ _ hφ ((joint_inj π hπ ps hinj).mono fun g hg =>
      (show (length π).size g ≤ n from hg).trans hN)
  · intro S hS
    apply canonical_bound φ _ hφ
    have h := wreath_bound (ψ := joint ps m) (cost_nonneg _ _ _ _)
      (fun g => g.toWord.length ≤ K*n) hb S π hπ.injOn
      (fun g hg x => (label_le π g x).trans ((hS g hg).trans hN))
    rw [Fintype.card_fin] at h
    exact fun f => (h f).trans (mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg _))


/-- The diagonal theorem for arbitrary finite lists of prescribed steps.
The first assertion bounds the squared displacements uniformly over every
factor. Neither symmetry nor generation is needed for this assertion.
The second works on any finite subset, hence on any fixed finite ball.
The last quantifies over all finite matrices after the families have
already been chosen. -/
theorem strong (hG : V (⊥ : Subgroup G)) (s : I → G) :
    ∃ A : ℕ → Family G,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ P ∈ (A j).factors, AmbientTest s P (ε^2)) ∧
      (∀ S : Finset G, ∀ᶠ j in atTop, Set.InjOn (A j).projection S) ∧
      (∀ (B C : Type) [Fintype B] [Fintype C] (M : RingMatrix B C G),
        Tendsto (fun j => ‖M.op (A j).projection‖) atTop (𝓝 ‖M.op (MonoidHom.id G)‖)) := by
  obtain ⟨q,r,hq,hr,π,hπ⟩ := hG
  let a : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (j) : 0 < a j := by unfold a; positivity
  choose A R h using fun j => stage π ((MonoidHom.ker_eq_bot_iff π).mp hπ) hq hr s j (pos j)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => (h j).1.le) tendsto_id
  have hi (S : Finset G) : ∀ᶠ j in atTop, Set.InjOn (A j).projection S := by
    filter_upwards [hR.eventually (eventually_ge_atTop (S.sup (length π).size))] with j hj
    exact (h j).2.2.1.mono fun g hg => (le_sup (f := (length π).size) hg).trans hj
  refine ⟨A,?_,hi,?_⟩
  · intro ε he
    have hx : Tendsto (fun j => 2 * a j) atTop (𝓝 0) := by
      simpa using (ha.const_mul (2:ℝ))
    filter_upwards [hx.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with j hj
    exact fun P hp => ((h j).2.1 P hp).mono (le_of_lt hj)
  · intro B C _ _ M
    let D := fun j => (1 + a j / 2) ^ R j
    have hs : RingMatrix.Subexponential D R := by
      intro b hb
      have hx : Tendsto (fun j => 1 + a j / 2) atTop (𝓝 1) := by
        simpa using (ha.div_const 2).const_add 1
      filter_upwards [hx.eventually (gt_mem_nhds hb)] with j hj
      have := pos j
      exact pow_le_pow_left₀ (by positivity) (le_of_lt hj) (R j)
    apply RingMatrix.strong_convergence (d := length π) (fun j => (A j).projection)
      hR hs _ hi M
    exact Eventually.of_forall fun j => ⟨by have := pos j; unfold D; positivity,(h j).2.2.2⟩

end Cayley.Diagonal
