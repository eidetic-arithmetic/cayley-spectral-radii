import Realization
import CodeMarking
import Cuts
import FastName
import MachineSemantic

/-!
# Rational walks and the degree of the original marked word problem

The sigma type of copies discards zero weights. Doubling each multiplicity
lets a deterministic walk use the same uniform-walk theorem. A substitution
of finite lists translates words back and forth, also for letters of weight
zero, and does so simultaneously in every quotient.
-/

noncomputable section
open scoped Classical Computability
open Finset

namespace Cayley.Coding

open Effective

variable {G : Type} [Group G] {d e : ℕ}

theorem onto_monoid (f : Fin d → G) (gen : Submonoid.closure (Set.range f) = ⊤) :
    Function.Surjective (enumerate f) := by
  intro g
  have hg : g ∈ Submonoid.closure (Set.range f) := by rw [gen]; trivial
  have h : ∃ l : List (Fin d), (l.map f).prod = g := by
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨[i],by simp⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u++v,by simp⟩
  obtain ⟨l,rfl⟩ := h
  exact ⟨Encodable.encode (l.map Fin.val), by
    simp [enumerate,List.map_map,Function.comp_def]⟩

private def readList (n : ℕ) := (Encodable.decode (α := List ℕ) n).getD []

private def replace (T : List (List ℕ)) (i : ℕ) := (T[i]?).getD []

private def compile (T : List (List ℕ)) (n : ℕ) :=
  Encodable.encode ((readList n).flatMap (replace T))

open Primrec in
private lemma compile_prim (T : List (List ℕ)) : Primrec (compile T) := by
  have h : Primrec readList := option_getD.comp Primrec.decode (const [])
  have e : Primrec (replace T) := option_getD.comp
    (list_getElem?.comp (const _) Primrec.id) (const [])
  exact Primrec.encode.comp (list_flatMap h (e.comp snd).to₂)

private lemma replace_word (f : Fin d → G) (g : Fin e → G) (T : List (List ℕ))
    (he : ∀ i, ((replace T i).map (padded g)).prod = padded f i) (l : List ℕ) :
    ((l.flatMap (replace T)).map (padded g)).prod = (l.map (padded f)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,he,ih,List.map_cons,List.prod_cons]

/-- The chosen table of replacement words is finite. Once that table
is fixed, the code translation is primitive recursive on every input. -/
theorem recode (f : Fin d → G) (g : Fin e → G) (hg : Function.Surjective (enumerate g)) :
    ∃ c : ℕ → ℕ, Primrec c ∧ ∀ n, enumerate f n = enumerate g (c n) := by
  choose w hw using fun i => hg (f i)
  let T := List.ofFn fun i => readList (w i)
  have he (i : ℕ) : ((replace T i).map (padded g)).prod = padded f i := by
    unfold replace T
    by_cases hi : i < d
    · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
      rw [show padded f i = f ⟨i,hi⟩ from padded_val f ⟨i,hi⟩]
      exact hw ⟨i,hi⟩
    · rw [List.getElem?_eq_none (by simpa using le_of_not_gt hi)]
      simp [padded,hi]
  refine ⟨compile T,compile_prim T,fun n => ?_⟩
  rw [enumerate,enumerate,compile,Encodable.encodek]
  exact (replace_word f g T he (readList n)).symm

theorem recode_le (f : Fin d → G) (g : Fin e → G) (hg : Function.Surjective (enumerate g))
    (N : Subgroup G) :
    total (word (enumerate f) N) ≤ᵀ total (word (enumerate g) N) := by
  obtain ⟨c,hc,he⟩ := recode f g hg
  apply RecursiveIn.iff_nat.mpr
  exact ((Rel.oracle (o := word (enumerate g) N)).comp
    (Rel.ordinary hc.to_comp)).of_eq fun n => by rw [word, word, he n]

theorem equivalent (f : Fin d → G) (g : Fin e → G)
    (hf : Function.Surjective (enumerate f)) (hg : Function.Surjective (enumerate g))
    (N : Subgroup G) :
    total (word (enumerate f) N) ≡ᵀ total (word (enumerate g) N) :=
  ⟨recode_le f g hg N,recode_le g f hf N⟩

end Cayley.Coding

namespace Cayley.RationalLaw

open Coding

variable {G I J : Type} [Group G] [Fintype I] [Fintype J]

def Rational (μ : Walk G I) : Prop :=
  ∀ i, ∃ a b : ℕ, 0 < b ∧ μ.p i = (a:ℝ) / b

def Generates (μ : Walk G I) : Prop :=
  Submonoid.closure (μ.step '' {i | 0 < μ.p i}) = ⊤

def SameLaw (μ : Walk G I) (ν : Walk G J) : Prop :=
  ∀ F : G → ℂ, ∑ i, (μ.p i : ℂ) * F (μ.step i) = ∑ j, (ν.p j : ℂ) * F (ν.step j)

variable {μ : Walk G I} {ν : Walk G J}

theorem SameLaw.symmetric (h : SameLaw μ ν) (hs : μ.Symmetric) : ν.Symmetric := by
  intro F
  exact (h F).symm.trans ((hs F).trans (h (fun g => F g⁻¹)))

theorem SameLaw.op (h : SameLaw μ ν) {H : Type} [Group H] (π : G →* H) :
    μ.op π = ν.op π := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext g
  rw [Walk.op_apply, Walk.op_apply]
  exact h (fun a => x (g * π a))

theorem SameLaw.radius (h : SameLaw μ ν) (hs : μ.Symmetric) (N : Subgroup G) [N.Normal] :
    μ.radius N = ν.radius N := by
  rw [μ.radius_quotient hs N, ν.radius_quotient (h.symmetric hs) N, h.op]

theorem positive (hs : μ.Symmetric) (N : Subgroup G) [N.Normal] : 0 < μ.radius N := by
  rw [μ.radius_quotient hs]
  apply norm_pos_iff.mpr
  let π := QuotientGroup.mk' N
  let S := univ.image (π ∘ μ.step)
  have he : μ.op π (Tree.box S 1) 1 = 1 := by
    rw [μ.op_apply]
    have hv (i : I) : Tree.box S 1 (1 * π (μ.step i)) = 1 := by
      have hmem : π (μ.step i) ∈ S := mem_image_of_mem (π ∘ μ.step) (mem_univ i)
      rw [one_mul,Tree.box_apply,ite_eq_left hmem]
      simp
    simp [hv, ← Complex.ofReal_sum, μ.total]
  intro eq
  change μ.op π = 0 at eq
  rw [eq] at he
  exact zero_ne_one he


structure Copies (μ : Walk G I) where
  d : ℕ
  hd : 2 ≤ Fintype.card (Fin d)
  f : Fin d → G
  law : SameLaw μ (Tree.walk f hd)
  support : Set.range f = μ.step '' {i | 0 < μ.p i}

private lemma weight_sum (w : I → ℕ) (D : ℕ) (hD : 0 < D)
    (hp : ∀ i, μ.p i = (w i : ℝ) / D) : (∑ i, w i) = D := by
  have h := μ.total
  simp only [hp, ← sum_div] at h
  have h' := (div_eq_iff (Nat.cast_ne_zero.mpr hD.ne')).mp h
  rw [one_mul] at h'
  exact_mod_cast h'

/-- Replace each step of mass w/D by exactly 2w labels in an
alphabet of size 2D. Zero-mass steps do not occur among the copies. -/
theorem copies (hr : Rational μ) : Nonempty (Copies μ) := by
  obtain ⟨w,D,hD,hp⟩ := Cuts.common_denominator μ hr
  let A := Σ i, Fin (2*w i)
  have hc : Fintype.card A = 2*D := by
    simp [A,Fintype.card_sigma,← Finset.mul_sum, weight_sum w D hD hp]
  let e : Fin (2*D) ≃ A := (Fintype.equivFinOfCardEq hc).symm
  let f := fun j => μ.step (e j).1
  have hd : 2 ≤ Fintype.card (Fin (2*D)) := by rw [Fintype.card_fin]; omega
  refine ⟨2*D,hd,f,?_,?_⟩
  · intro F
    let k := fun i : A => ((((2*D : ℕ):ℝ)⁻¹ : ℝ) : ℂ) * F (μ.step i.1)
    simp only [Tree.walk,Fintype.card_fin]
    refine Eq.trans ?_ (e.sum_comp k).symm
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [k]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hp]
    push_cast
    have hn : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  · ext g
    constructor
    · rintro ⟨j,rfl⟩
      have hlt : 0 < 2*w (e j).1 := (e j).2.pos
      refine ⟨(e j).1,?_,rfl⟩
      change 0 < μ.p (e j).1
      rw [hp]
      exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hD)
    · rintro ⟨i,hi,rfl⟩
      change 0 < μ.p i at hi
      have hw : 0 < w i := by
        by_contra! h
        rw [hp,Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_div] at hi
        exact lt_irrefl _ hi
      let j : A := ⟨i,⟨0,by omega⟩⟩
      exact ⟨e.symm j,by simp [f,j]⟩


def numbered (μ : Walk G I) : Fin (Fintype.card I) → G :=
  μ.step ∘ (Fintype.equivFin I).symm

theorem Generates.onto (hg : Generates μ) :
    Function.Surjective (enumerate (numbered μ)) := by
  apply onto_monoid
  refine top_unique ?_
  rw [← (show Submonoid.closure (μ.step '' {i | 0 < μ.p i}) = ⊤ from hg)]
  apply Submonoid.closure_mono
  rintro _ ⟨i,_,rfl⟩
  exact ⟨Fintype.equivFin I i, by simp [numbered]⟩

theorem Copies.onto (c : Copies μ) (hg : Generates μ) :
    Function.Surjective (enumerate c.f) :=
  onto_monoid c.f (by rw [c.support]; exact hg)

/-- The degree statement refers to the original, possibly redundant
marking in the actual quotient. -/
def problem (μ : Walk G I) (N : Subgroup G) [N.Normal] : ℕ → ℕ :=
  Coding.problem (QuotientGroup.mk' N ∘ numbered μ)

theorem Copies.equivalent (c : Copies μ) (hg : Generates μ)
    (N : Subgroup G) [N.Normal] :
    total (problem μ N) ≡ᵀ total (Coding.problem (QuotientGroup.mk' N ∘ c.f)) := by
  rw [problem, problem_quotient,problem_quotient]
  exact Coding.equivalent _ _ hg.onto (c.onto hg) N

/-- The lower endpoint uses the given source itself. The marking need
not have rational weights for this computability assertion. -/
theorem endpoint (μ : Walk G I) {A : Subgroup G} [A.Normal] (ha : V A) :
    Group.ResiduallyFinite (G ⧸ A) ∧ Primrec (problem μ A) := by
  constructor
  · apply rf_of_separation
    intro g hg
    obtain ⟨F,grp,fin,φ,le,ne,_⟩ := ha.detect g hg
    exact ⟨F,grp,fin,φ,le,ne⟩
  · rw [problem, problem_quotient]
    exact virtual_membership _ ha

/-- Relative version with arbitrary nonnegative rational probabilities,
including zero weights and repeated projected labels. -/
theorem exact_degree (hs : μ.Symmetric)
    (hr : Rational μ) (hg : Generates μ)
    {A B : Subgroup G} (ha : V A) (hb : V B) (hab : A ≤ B)
    {x : ℝ} (z : Stream) (hz : cutOracle x z)
    (hl : μ.radius A < x) (hu : x ≤ μ.radius B) :
    ∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) ∧ total (problem μ N) ≡ᵀ total (bit z) := by
  have := ha.normal
  have := hb.normal
  obtain ⟨c⟩ := copies hr
  have ea := c.law.radius hs A
  have eb := c.law.radius hs B
  obtain ⟨N,hn,l,u,hx,rf,deg⟩ := Coding.strict c.f c.hd (c.onto hg) (c.law.symmetric hs)
    A B ha hb hab x z hz ((positive hs A).trans_eq ea) (ea.symm.trans_lt hl) (hu.trans eb.le)
  refine ⟨N,hn,l,u,(c.law.radius hs N).trans hx,rf,?_⟩
  have he := c.equivalent hg N
  rw [problem_quotient] at he
  exact TuringEquivalent.trans _ _ _ he deg


section Approximation

open Effective Primrec

abbrev Request := Effective.Table × ℕ × ℕ

/-- The query consists of a finite table, the alphabet size and a precision.
The search index carries a grid point and two independent return times. -/
def trial (z : Request) (n : ℕ) : Option ℕ :=
  let a := n.unpair.1
  let t := n.unpair.2.unpair.1
  let u := n.unpair.2.unpair.2
  if lower z.1 z.2.1 a (2^z.2.2) t ∧ upper z.1 z.2.1 (a+2) (2^z.2.2) u
    then some (a+1) else none

theorem trial_prim : Primrec₂ trial := by
  have hT : Primrec (fun z : Request × ℕ => z.1.1) := fst.comp fst
  have hd : Primrec (fun z : Request × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
  have hb : Primrec (fun z : Request × ℕ => 2^z.1.2.2) :=
    power_prim.comp (const 2) (snd.comp (snd.comp fst))
  have ha : Primrec (fun z : Request × ℕ => z.2.unpair.1) := fst.comp (unpair.comp snd)
  have h : Primrec (fun z : Request × ℕ => z.2.unpair.2.unpair) :=
    unpair.comp (snd.comp (unpair.comp snd))
  have L := lower_prim hT hd ha hb (fst.comp h)
  have U := upper_prim hT hd (nat_add.comp ha (const 2)) hb (snd.comp h)
  exact (Primrec.ite (L.and U) (option_some.comp (nat_add.comp ha (const 1))) (const none)).to₂

def approximate (z : Request) : Part ℕ := Nat.rfindOpt (trial z)

theorem approximate_partrec : Partrec approximate := Partrec.rfindOpt trial_prim.to_comp

variable {d : ℕ} {f : Fin d → G} {N : Subgroup G} {T : Effective.Table}
    (hd : 2 ≤ Fintype.card (Fin d))

private lemma grid {x : ℝ} (hx : 0 < x) : ∃ a : ℕ, (a:ℝ) < x ∧ x < (a:ℝ)+2 := by
  let n := ⌊x⌋₊
  have h : (n:ℝ) ≤ x := Nat.floor_le hx.le
  have h' : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  refine ⟨n-1,?_,?_⟩
  · by_cases hn : n = 0
    · simpa [hn] using hx
    · exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : n-1 < n)) h
  · exact h'.trans_le (by exact_mod_cast (show n+1 ≤ n-1+2 by omega))

private lemma trials (hs : (Tree.walk f hd).Symmetric) (h : R f T N) (n a : ℕ) :
    (∃ t u, lower T d a (2^n) t ∧ upper T d (a+2) (2^n) u) ↔
      (a:ℝ) < (Tree.walk f hd).radius N * 2^n ∧
      (Tree.walk f hd).radius N * 2^n < (a:ℝ) + 2 := by
  obtain ⟨q,r,hq,_,π,hm,rfl,_⟩ := h
  rw [show (∃ t u, lower T d a (2^n) t ∧ upper T d (a+2) (2^n) u) ↔
      (∃ t, lower T d a (2^n) t) ∧ ∃ u, upper T d (a+2) (2^n) u by
        exact ⟨fun ⟨t,u,l,v⟩ => ⟨⟨t,l⟩,u,v⟩,fun ⟨⟨t,l⟩,u,v⟩ => ⟨t,u,l,v⟩⟩,
    ← hm.lower_iff hd _ _ (by positivity), ← hm.upper_iff hd _ _ hs hq (by positivity)]
  push_cast
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]

/-- On every correctly represented walk the search terminates and the
output numerator is within one unit of the scaled radius. -/
theorem approximate_ok (hs : (Tree.walk f hd).Symmetric) (h : R f T N) (n : ℕ) :
    ∃ k ∈ approximate (T,d,n), |(Tree.walk f hd).radius N * 2^n - (k:ℝ)| ≤ 1 := by
  have hn := h.virtual.normal
  obtain ⟨a,ha⟩ := grid (mul_pos (positive hs N) (by positivity : 0 < (2:ℝ)^n))
  obtain ⟨t,u,h₁,h₂⟩ := (trials hd hs h n a).mpr ha
  have hit : (approximate (T,d,n)).Dom := by
    rw [approximate,Nat.rfindOpt_dom]
    exact ⟨Nat.pair a (Nat.pair t u),a+1,by simp [trial,h₁,h₂]⟩
  obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp hit
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec hk
  refine ⟨k,hk,?_⟩
  simp only [trial] at hi
  split at hi
  · rename_i htest
    have b := (trials hd hs h n i.unpair.1).mp ⟨_,_,htest⟩
    simp only [Option.mem_def,Option.some.injEq] at hi
    rw [← hi, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr (by constructor <;> linarith)
  · simp at hi


/-- For a valid table this is a total algorithm in the precision. -/
theorem fast (hs : (Tree.walk f hd).Symmetric) (h : R f T N) :
    ∃ F : ℕ → ℕ, Computable F ∧ FastName ((Tree.walk f hd).radius N) F := by
  choose F hF using approximate_ok hd hs h
  refine ⟨F,?_,FastName.scaled.mpr (fun n => (hF n).2)⟩
  have u : Primrec (fun n : ℕ => (T,d,n)) := (const _).pair ((const _).pair Primrec.id)
  exact (approximate_partrec.comp u.to_comp).of_eq fun n => Part.eq_some_iff.mpr (hF n).1

end Approximation

/-- No oracle is needed to compute the source radius. The common
denominator and the target embedding determine a single finite table. -/
theorem computable_name (hs : μ.Symmetric) (hr : Rational μ) {N : Subgroup G} (h : V N) :
    ∃ F : ℕ → ℕ, Computable F ∧ FastName (μ.radius N) F := by
  have := h.normal
  obtain ⟨c⟩ := copies hr
  obtain ⟨T,ht⟩ := Effective.R.present c.f N h
  rw [c.law.radius hs]
  exact fast c.hd (c.law.symmetric hs) ht

theorem computable_cut (hs : μ.Symmetric) (hr : Rational μ) {N : Subgroup G} (h : V N) :
    Computable (strictCut (μ.radius N)) :=
  (computable_iff_cut ⟨μ.radius_nonneg _,μ.radius_le_one _⟩).mp (computable_name hs hr h)


/-- Symmetry of the law implies symmetry of its support even if the given
labels do not come in inverse pairs, or different labels coincide. -/
theorem support_inverse (hs : μ.Symmetric) {g : G}
    (hg : g ∈ μ.step '' {i | 0 < μ.p i}) : g⁻¹ ∈ μ.step '' {i | 0 < μ.p i} := by
  obtain ⟨i,hi,rfl⟩ := hg
  change 0 < μ.p i at hi
  let F : G → ℂ := fun g => if g = μ.step i then 1 else 0
  have e := congrArg Complex.re (hs F)
  rw [Complex.re_sum, Complex.re_sum] at e
  have hpos : 0 < ∑ j, ((μ.p j : ℂ) * F (μ.step j)).re := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · unfold F
      split <;> simp [μ.pos]
    · simpa [F] using hi
  by_contra h
  rw [e] at hpos
  refine hpos.not_ge (sum_nonpos fun j _ => ?_)
  by_cases hj : 0 < μ.p j
  · have ne : (μ.step j)⁻¹ ≠ μ.step i :=
      fun he => h ⟨j,hj,(by rw [← he,inv_inv])⟩
    simp [F,ne]
  · rw [le_antisymm (le_of_not_gt hj) (μ.pos j)]
    simp

/-- Group generation suffices for the monoid generation hypothesis. -/
theorem generates (hs : μ.Symmetric)
    (hg : Subgroup.closure (μ.step '' {i | 0 < μ.p i}) = ⊤) : Generates μ := by
  let S := μ.step '' {i | 0 < μ.p i}
  have both (x : G) (hx : x ∈ Subgroup.closure S) :
      x ∈ Submonoid.closure S ∧ x⁻¹ ∈ Submonoid.closure S := by
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨Submonoid.subset_closure hx,
        Submonoid.subset_closure (support_inverse hs hx)⟩
    | one => simp
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev]
      exact ⟨mul_mem hx.1 hy.1,mul_mem hy.2 hx.2⟩
    | inv x _ hx => exact ⟨hx.2,by simpa using hx.1⟩
  exact top_unique fun x _ => (both x (by unfold S; rw [hg]; trivial)).1

variable {A B : Subgroup G} {x : ℝ}

/-- Any total oracle supplying a fast name has a matching intermediate
word-problem degree, including at the upper endpoint. -/
theorem prescribed (hs : μ.Symmetric) (hr : Rational μ) (hg : Generates μ)
    (ha : V A) (hb : V B) (hab : A ≤ B)
    (hl : μ.radius A < x) (hu : x ≤ μ.radius B) (o : ℕ → ℕ) (ho : Computes o x) :
    ∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) ∧ degreeOf (problem μ N) = degreeOf o := by
  have hx : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(μ.radius_nonneg A).trans hl.le,hu.trans (μ.radius_le_one B)⟩
  have hz : cutOracle x (graphStream o) := by
    exact (degreeOf_le _ _).mp (show realDegree x ≤ degreeOf (bit (graphStream o)) by
      rw [graph_degree]; exact (computes_iff_le hx).mp ho)
  obtain ⟨N,hn,l,u,e,rf,h⟩ := exact_degree hs hr hg ha hb hab (graphStream o) hz hl hu
  exact ⟨N,hn,l,u,e,rf,((degreeOf_eq _ _).mpr h).trans (graph_degree o)⟩

theorem endpoint_degree (hs : μ.Symmetric) (hr : Rational μ) [A.Normal] (ha : V A) :
    degreeOf (problem μ A) = realDegree (μ.radius A) :=
  le_antisymm ((degreeOf_le _ _).mpr (Rel.ordinary (endpoint μ ha).2.to_comp))
    ((degreeOf_le _ _).mpr (Rel.ordinary (computable_cut hs hr ha)))

/-- Relative degree theorem for the entire closed interval, also
when the two endpoints coincide. -/
theorem value_degree (hs : μ.Symmetric) (hr : Rational μ) (hg : Generates μ)
    (ha : V A) (hb : V B) (hab : A ≤ B)
    (hl : μ.radius A ≤ x) (hu : x ≤ μ.radius B) :
    ∃ (N : Subgroup G) (_ : N.Normal), A ≤ N ∧ N ≤ B ∧ μ.radius N = x ∧
      Group.ResiduallyFinite (G ⧸ N) ∧ degreeOf (problem μ N) = realDegree x := by
  rcases hl.eq_or_lt with e|h
  · have := ha.normal
    subst x
    exact ⟨A,ha.normal,le_rfl,hab,rfl,(endpoint μ ha).1,endpoint_degree hs hr ha⟩
  · have hx : x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(μ.radius_nonneg A).trans hl,hu.trans (μ.radius_le_one B)⟩
    exact prescribed hs hr hg ha hb hab h hu (strictCut x)
      ((computes_iff_cut hx).mpr Rel.oracle)

end Cayley.RationalLaw
