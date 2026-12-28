import Oracle

/-!
# Fast dyadic names and strict rational cuts

The oracle input for a comparison is a pair of naturals. Division by zero
has Lean's usual value zero. A dyadic name is allowed an error of one unit
in its last place. The reduction from a name to the strict cut is
nonuniform in the real. At a rational point it uses a fixed representation
of that point, since the strict tests for separation cannot decide equality.
-/

noncomputable section
open scoped Classical Computability

namespace Cayley.Coding

/-- The nth integer represents the numerator at denominator 2^n. -/
def FastName (x : ℝ) (f : ℕ → ℕ) : Prop :=
  ∀ n, |x - (f n : ℝ) / 2^n| ≤ 1 / 2^n

def Computes (o : ℕ → ℕ) (x : ℝ) : Prop :=
  ∃ f, Rel o f ∧ FastName x f

def strictCut (x : ℝ) (n : ℕ) : ℕ :=
  truth ((n.unpair.1 : ℝ) / n.unpair.2 < x)

def degreeOf (f : ℕ → ℕ) : TuringDegree :=
  toAntisymmetrization TuringReducible (total f)

def realDegree (x : ℝ) : TuringDegree := degreeOf (strictCut x)

theorem degreeOf_le (f g : ℕ → ℕ) : degreeOf f ≤ degreeOf g ↔ Rel g f :=
  RecursiveIn.iff_nat

theorem degreeOf_eq (f g : ℕ → ℕ) : degreeOf f = degreeOf g ↔ total f ≡ᵀ total g :=
  toAntisymmetrization_eq TuringReducible (total f) (total g)

namespace Rel

variable {o f g : ℕ → ℕ}

theorem mul (hf : Rel o f) (hg : Rel o g) : Rel o (fun i => f i * g i) :=
  ((prim Nat.Primrec.mul).comp (hf.pair hg)).of_eq (by simp)

theorem scale (hf : Rel o f) : Rel o (fun i => 2 ^ f i) :=
  ((prim Nat.Primrec.pow).comp ((prim (.const 2)).pair hf)).of_eq (by simp)

theorem compare (hf : Rel o f) (hg : Rel o g) :
    Rel o (fun i => truth (f i < g i)) := by
  have h : Rel o (fun _ => 1) := prim (.const 1)
  refine (h.sub (h.sub (hg.sub hf))).of_eq fun i => ?_
  unfold truth
  split <;> omega

/-- Relative search returning the first successful index. -/
theorem first_zero (h : Rel o f) (ex : ∀ j, ∃ i, f (Nat.pair j i) = 0) :
    Rel o (fun j => Nat.find (ex j)) := by
  apply (Nat.RecursiveIn.rfind h).of_eq_tot
  intro i
  apply Nat.mem_rfind.mpr
  constructor
  · simp [total,Nat.find_spec (ex i)]
  · intro m hm
    have ne : f (Nat.pair i m) ≠ 0 := Nat.find_min (ex i) hm
    simp [total,ne]

end Rel

namespace FastName
variable {x : ℝ} {f o : ℕ → ℕ}

theorem scaled : FastName x f ↔ ∀ n, |x * 2^n - (f n : ℝ)| ≤ 1 := by
  unfold FastName
  refine forall_congr' fun n => ?_
  have pos : 0 < (2:ℝ)^n := by positivity
  conv_lhs => lhs; arg 1; lhs; rw [← mul_div_cancel_right₀ x pos.ne']
  rw [← sub_div,abs_div,abs_of_pos pos,div_le_div_iff_of_pos_right pos]

/-- Search stops at the first upper endpoint of a dyadic cell containing x.
The witness 2^n bounds the search, even at x = 1. -/
theorem of_cut (hx : x ∈ Set.Icc (0:ℝ) 1) (h : Rel o (strictCut x)) :
    Computes o x := by
  let test (p : ℕ) := strictCut x (Nat.pair p.unpair.2 (2 ^ p.unpair.1))
  have ht : Rel o test := h.comp ((Rel.prim .right).pair (Rel.prim .left).scale)
  have spec (n j : ℕ) : test (Nat.pair n j) = 0 ↔ x * 2^n ≤ (j : ℝ) := by
    have pos : 0 < (2:ℝ)^n := by positivity
    simp [test,strictCut,truth,div_lt_iff₀ pos]
  have ex (n : ℕ) : ∃ j, test (Nat.pair n j) = 0 := by
    refine ⟨2^n,(spec n _).mpr ?_⟩
    push_cast
    exact mul_le_of_le_one_left (by positivity) hx.2
  refine ⟨_,ht.first_zero ex,scaled.mpr ?_⟩
  intro n
  have le := (spec n _).mp (Nat.find_spec (ex n))
  apply abs_le.mpr
  constructor
  · by_cases hz : Nat.find (ex n) = 0
    · rw [hz,Nat.cast_zero,sub_zero]
      exact le_trans (by norm_num) (mul_nonneg hx.1 (by positivity))
    · have t : Nat.find (ex n) - 1 < Nat.find (ex n) := by omega
      have b := lt_of_not_ge (mt (spec _ _).mpr (Nat.find_min (ex n) t))
      rw [Nat.cast_sub (by omega),Nat.cast_one] at b
      linarith
  · linarith

/-- Positive denominator encoding for arithmetic tests, including the
formal zero denominators sent to zero by the strict-cut convention. -/
private def num (n : ℕ) := if n.unpair.2 = 0 then 0 else n.unpair.1
private def den (n : ℕ) := if n.unpair.2 = 0 then 1 else n.unpair.2
private def rat (n : ℕ) : ℝ := (num n:ℝ) / (den n:ℝ)

private theorem den_pos (n : ℕ) : 0 < (den n : ℝ) := by
  unfold den
  split
  · norm_num
  · exact_mod_cast Nat.pos_of_ne_zero (by assumption : n.unpair.2 ≠ 0)

private theorem rat_eq (n : ℕ) : rat n = (n.unpair.1:ℝ) / n.unpair.2 := by
  by_cases e : n.unpair.2 = 0 <;> simp [rat,num,den,e]

private theorem num_rel (o : ℕ → ℕ) : Rel o num :=
  Rel.ordinary (Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
    (Primrec.const 0) (Primrec.fst.comp Primrec.unpair)).to_comp

private theorem den_rel (o : ℕ → ℕ) : Rel o den :=
  Rel.ordinary (Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
    (Primrec.const 1) (Primrec.snd.comp Primrec.unpair)).to_comp

private theorem rational (j : ℕ) : Rel o (strictCut (rat j)) := by
  have h := ((num_rel o).mul (Rel.prim (.const (den j)))).compare
    ((Rel.prim (.const (num j))).mul (den_rel o))
  refine h.of_eq fun i => ?_
  rw [strictCut,← rat_eq,rat,rat,div_lt_div_iff₀ (den_pos i) (den_pos j)]
  congr 1
  exact propext (by norm_cast)

private def below (f : ℕ → ℕ) (i t : ℕ) : Prop :=
  num i * 2^t + den i < f t * den i

private def above (f : ℕ → ℕ) (i t : ℕ) : Prop :=
  (f t + 1) * den i < num i * 2^t

private theorem below_iff (f : ℕ → ℕ) (i t : ℕ) :
    below f i t ↔ rat i * 2^t + 1 < (f t:ℝ) := by
  rw [rat,div_mul_eq_mul_div,div_add_one (den_pos i).ne',div_lt_iff₀ (den_pos i)]
  unfold below
  norm_cast

private theorem above_iff (f : ℕ → ℕ) (i t : ℕ) :
    above f i t ↔ (f t:ℝ) + 1 < rat i * 2^t := by
  rw [rat,div_mul_eq_mul_div,lt_div_iff₀ (den_pos i)]
  unfold above
  norm_cast

private theorem separate (hn : FastName x f) (i t : ℕ) (h : below f i t ∨ above f i t) :
    below f i t ↔ rat i < x := by
  rw [below_iff,above_iff] at h
  rw [below_iff]
  have b := abs_le.mp (scaled.mp hn t)
  have pos : 0 < (2:ℝ)^t := by positivity
  constructor
  · intro lo
    exact (mul_lt_mul_iff_left₀ pos).mp (by linarith)
  · intro lo
    exact h.resolve_right (by linarith [mul_lt_mul_of_pos_right lo pos])

private theorem found (hn : FastName x f) (i : ℕ) (h : rat i ≠ x) :
    ∃ t, below f i t ∨ above f i t := by
  rcases lt_or_gt_of_ne h with lo|hi
  · obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (2 / (x - rat i)) (by norm_num : (1:ℝ) < 2)
    refine ⟨t,Or.inl ((below_iff _ _ _).mpr ?_)⟩
    linarith [abs_le.mp (scaled.mp hn t),(div_lt_iff₀ (sub_pos.mpr lo)).mp ht]
  · obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (2 / (rat i - x)) (by norm_num : (1:ℝ) < 2)
    refine ⟨t,Or.inr ((above_iff _ _ _).mpr ?_)⟩
    linarith [abs_le.mp (scaled.mp hn t),(div_lt_iff₀ (sub_pos.mpr hi)).mp ht]

/-- At a nonrational point, look simultaneously for a certified lower
or upper comparison. For a rational real, hard-code its rational value. -/
theorem to_cut (hn : FastName x f) (h : Rel o f) : Rel o (strictCut x) := by
  by_cases hr : ∃ j, rat j = x
  · obtain ⟨j,rfl⟩ := hr
    exact rational j
  push Not at hr
  have l : Rel o (fun p => p.unpair.1) := Rel.prim .left
  have r : Rel o (fun p => p.unpair.2) := Rel.prim .right
  have a := (num_rel o).comp l
  have b := (den_rel o).comp l
  have t := h.comp r
  have c : Rel o (fun _ => 1) := Rel.prim (.const 1)
  have lo : Rel o (fun p => truth (below f p.unpair.1 p.unpair.2)) :=
    ((a.mul r.scale).add b).compare (t.mul b)
  have hi : Rel o (fun p => truth (above f p.unpair.1 p.unpair.2)) :=
    ((t.add c).mul b).compare (a.mul r.scale)
  let test (p : ℕ) := 1 - (truth (below f p.unpair.1 p.unpair.2) +
    truth (above f p.unpair.1 p.unpair.2))
  have ht : Rel o test := c.sub (lo.add hi)
  have spec (i t : ℕ) : test (Nat.pair i t) = 0 ↔ below f i t ∨ above f i t := by
    simp only [test,Nat.unpair_pair,truth]
    split_ifs <;> simp_all only [or_true,or_false,
      Nat.reduceAdd,Nat.reduceSub]
  obtain ⟨pick,hp,e⟩ := ht.search (by
    intro i
    obtain ⟨t,b⟩ := found hn i (hr i)
    exact ⟨t,(spec _ _).mpr b⟩)
  refine (lo.comp ((Rel.prim .id).pair hp)).of_eq fun i => ?_
  simp only [Nat.unpair_pair,id_eq,separate hn i (pick i) ((spec _ _).mp (e i)),strictCut,rat_eq]

end FastName

variable {x : ℝ} {o : ℕ → ℕ}

theorem computes_iff_cut (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Computes o x ↔ Rel o (strictCut x) := by
  refine ⟨?_,FastName.of_cut hx⟩
  rintro ⟨f,hf,hn⟩
  exact hn.to_cut hf

theorem computes_iff_le (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Computes o x ↔ realDegree x ≤ degreeOf o :=
  (computes_iff_cut hx).trans (degreeOf_le _ _).symm

theorem stream_computes_iff_cut (z : Stream) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∃ f, Rel (bit z) f ∧ FastName x f) ↔
    Rel (bit z) (fun n => truth ((n.unpair.1 : ℝ) / n.unpair.2 < x)) :=
  computes_iff_cut hx

/-- The least Turing degree of a fast name is attained, even for
nondyadic rationals and for the two endpoints. -/
theorem least_name_degree (hx : x ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {a : TuringDegree | ∃ f, FastName x f ∧ degreeOf f = a} (realDegree x) := by
  have low (f) (hn : FastName x f) : realDegree x ≤ degreeOf f :=
    (degreeOf_le _ _).mpr (hn.to_cut Rel.oracle)
  constructor
  · obtain ⟨f,hf,hn⟩ := FastName.of_cut hx Rel.oracle
    exact ⟨f,hn,le_antisymm ((degreeOf_le _ _).mpr hf) (low f hn)⟩
  · rintro _ ⟨f,hn,rfl⟩
    exact low f hn

def cutStream (x : ℝ) : Stream :=
  fun n => decide ((n.unpair.1 : ℝ) / n.unpair.2 < x)

theorem bit_cutStream (x : ℝ) : bit (cutStream x) = strictCut x := by
  funext i
  unfold bit cutStream strictCut truth
  split <;> simp_all

theorem least_stream_degree (hx : x ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {a : TuringDegree | ∃ z : Stream, Computes (bit z) x ∧ degreeOf (bit z) = a}
      (realDegree x) := by
  constructor
  · refine ⟨cutStream x,?_,?_⟩
    · rw [bit_cutStream,computes_iff_cut hx]
      exact Rel.oracle
    · rw [bit_cutStream]
      rfl
  · rintro _ ⟨z,hz,rfl⟩
    exact (computes_iff_le hx).mp hz

theorem computable_iff_cut (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∃ f, Computable f ∧ FastName x f) ↔ Computable (strictCut x) := by
  have eq (f : ℕ → ℕ) : Rel (fun _ => 0) f ↔ Computable f := by
    refine ⟨?_,Rel.ordinary⟩
    intro h
    exact TuringReducible.partrec_of_const (RecursiveIn.iff_nat.mpr h)
  simp only [← eq]
  exact computes_iff_cut hx

namespace FastName

/-- At the universal tree endpoint the cut test is an exact integer
comparison, including equality and d = 2. -/
theorem edge_cut_computable (d : ℕ) (hd : 2 ≤ d) :
    Computable (strictCut (2 * Real.sqrt ((d : ℝ) - 1) / d)) := by
  let o : ℕ → ℕ := fun _ => 0
  have h₁ := (num_rel o).mul (Rel.prim (.const d))
  have h₂ := (den_rel o).mul (den_rel o)
  have cmp := (h₁.mul h₁).compare ((Rel.prim (.const (4 * (d-1)))).mul h₂)
  have hc : Rel o (strictCut (2 * Real.sqrt ((d : ℝ) - 1) / d)) := by
    refine cmp.of_eq fun i => ?_
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [strictCut,← rat_eq,rat,div_lt_div_iff₀ (den_pos i) (by linarith)]
    congr 1
    apply propext
    have hsq := Real.sq_sqrt (show 0 ≤ (d:ℝ) - 1 by linarith)
    rw [← sq_lt_sq₀ (by positivity : 0 ≤ (num i : ℝ) * d) (by positivity),
      mul_pow (2 * Real.sqrt ((d : ℝ) - 1)),mul_pow 2,hsq,sq,sq (den i:ℝ)]
    norm_num
    rw [show (d:ℝ) - 1 = ((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]]
    norm_cast
  exact TuringReducible.partrec_of_const (s := Part.some 0) (RecursiveIn.iff_nat.mpr hc)

end FastName

theorem edge_degree (d : ℕ) (hd : 2 ≤ d) {f : ℕ → ℕ} (hf : Computable f) :
    degreeOf f = realDegree (2 * Real.sqrt ((d : ℝ) - 1) / d) :=
  le_antisymm ((degreeOf_le _ _).mpr (Rel.ordinary hf))
    ((degreeOf_le _ _).mpr (Rel.ordinary (FastName.edge_cut_computable d hd)))

/-- A stream and an arbitrary total oracle can represent the same degree.
The stream records the graph in natural-pair order. -/
def graphStream (f : ℕ → ℕ) : Stream :=
  fun p => decide (f p.unpair.1 = p.unpair.2)

theorem graph_degree (f : ℕ → ℕ) : degreeOf (bit (graphStream f)) = degreeOf f := by
  have eq (p : ℕ) : bit (graphStream f) p = truth (f p.unpair.1 = p.unpair.2) := by
    unfold bit graphStream truth
    split <;> simp_all
  apply le_antisymm
  · apply (degreeOf_le _ _).mpr
    have a : Rel f (fun p => f p.unpair.1) := Rel.oracle.comp (Rel.prim .left)
    have b : Rel f (fun p => p.unpair.2) := Rel.prim .right
    refine ((Rel.prim (.const 1)).sub ((a.sub b).add (b.sub a))).of_eq fun p => ?_
    rw [eq,truth]
    split <;> omega
  · apply (degreeOf_le _ _).mpr
    let g := bit (graphStream f)
    have search : Rel g (fun n => 1 - g n) := (Rel.prim (.const 1)).sub Rel.oracle
    have spec (i k : ℕ) : 1 - g (Nat.pair i k) = 0 ↔ f i = k := by
      by_cases h : f i = k <;> simp [g,eq,truth,h]
    obtain ⟨pick,hp,e⟩ := search.search (fun i => ⟨f i,(spec i _).mpr rfl⟩)
    exact hp.of_eq fun i => ((spec i _).mp (e i)).symm

end Cayley.Coding
