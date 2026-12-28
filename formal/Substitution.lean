import Relative

/-! Searching only for certified quotient operations suffices.
Instead of checking kernel containment between arbitrary presentations,
use a single substitution on the lower free labels and meet the upper
kernel. Permutations with no labels suffice for the finite protections. -/
noncomputable section
open scoped Classical
open Finset
namespace Cayley.Diagonal
open Prefix
variable {G I : Type} [Group G] [Fintype I] {μ : Walk G I} {q r : ℕ}
variable (π : G →* Wreath (Fin q) (Free r))

def Substitution (P : Subgroup G) : Prop :=
  ∃ p s : ℕ, 0 < p ∧ 2 ≤ s ∧
    ∃ f : Free r →* Wreath (Fin p) (Free s), P = (outer π f).ker

theorem subst_of_virtual {H : Type} [Group H] (φ : Free r →* H) (hv : V φ.ker) :
    Substitution π (outer π φ).ker := by
  obtain ⟨p,s,l,u,f,e⟩ := hv
  refine ⟨p,s,l,u,f,?_⟩
  ext g
  simp only [outer_mem,← MonoidHom.mem_ker,e]

theorem Substitution.meet {P Q : Subgroup G} (h : Substitution π P)
    (j : Substitution π Q) : Substitution π (P ⊓ Q) := by
  obtain ⟨_,_,_,_,f,rfl⟩ := h
  obtain ⟨_,_,_,_,g,rfl⟩ := j
  have hv : V (f.prod g).ker := by
    rw [MonoidHom.ker_prod]
    exact (V.of_wreath f).meet (V.of_wreath g)
  have e : (outer π (f.prod g)).ker = (outer π f).ker ⊓ (outer π g).ker := by
    ext x
    simp only [Subgroup.mem_inf,outer_mem,MonoidHom.prod_apply,Prod.mk_eq_one,forall_and]
    tauto
  rw [← e]
  exact subst_of_virtual π _ hv

theorem Substitution.info {P : Subgroup G} (h : Substitution π P) : V P ∧ π.ker ≤ P := by
  obtain ⟨p,s,hp,_,f,rfl⟩ := h
  have : NeZero p := ⟨hp.ne'⟩
  exact ⟨V.of_nested _ V.of_wreath,V.project_le _ _⟩

/-- Each cut can be found by searching through just one new table.
Arbitrary containment of two recursively given kernels is never tested. -/
theorem substitution_slice (hs : μ.Symmetric) (hq : 0 < q) (hr : 2 ≤ r)
    {B : Subgroup G} (v : V B) (le : π.ker ≤ B) {a b : ℝ}
    (ha : μ.radius π.ker ≤ a) (hab : a < b) (hb : b ≤ μ.radius B) :
    ∃ P, Substitution π P ∧ a < μ.radius (B ⊓ P) ∧ μ.radius (B ⊓ P) < b := by
  obtain ⟨K,hK⟩ := step_bound μ π
  have he : 0 < b - a := by linarith
  obtain ⟨k,L,n,hk,hL,hn,near,small⟩ := parameters q r K 0 hr he
  have : NeZero r := ⟨by omega⟩
  obtain ⟨J,ps,m,hJ,hm,_,bd⟩ := ball r k L (K*n) hk hL
  let _ := Fintype.ofFinite J
  have : NeZero m := ⟨by omega⟩
  have hl : ∀ P ∈ kernels π ps m, Substitution π P ∧ 1 - μ.radius P < b-a := by
    intro P h
    rcases (kernels_mem π ps m P).mp h with rfl|⟨i,rfl⟩
    · refine ⟨subst_of_virtual π _ (V.of_finite _),?_⟩
      rwa [μ.radius_finite _ hs, sub_self]
    · have t := (ps i).test.radius μ hs π K hK
      rw [Fintype.card_fin] at t
      exact ⟨subst_of_virtual π _ (ps i).virtual,t.trans_lt near⟩
  have last := outer_close μ π ps m hs hq hn hK bd he small
  have hlast : μ.radius ((kernels π ps m).foldl (· ⊓ ·) B) < b := by
    rw [← kernels_fold] at last
    have u : (kernels π ps m).foldl (· ⊓ ·) B ≤ (kernels π ps m).foldl (· ⊓ ·) ⊤ := by
      intro g hg
      simp only [fold_mem] at hg ⊢
      exact ⟨Subgroup.mem_top _,hg.2⟩
    linarith [μ.radius_mono u]
  generalize kernels π ps m = l at hl hlast
  induction l generalizing B with
  | nil => exact (hb.not_gt hlast).elim
  | cons P l ih =>
    obtain ⟨h,t⟩ := hl P (by simp)
    obtain ⟨w,d⟩ := h.info π
    by_cases e : μ.radius (B ⊓ P) < b
    · exact ⟨P,h, by linarith [(criteria μ hs).mesh _ _ v w], e⟩
    obtain ⟨Q,hQ,s,u⟩ := ih (v.meet w) (le_inf le d) (le_of_not_gt e)
      (fun R m => hl _ (List.mem_cons_of_mem _ m)) hlast
    rw [inf_assoc] at s u
    exact ⟨_,h.meet π hQ,s,u⟩

end Cayley.Diagonal
