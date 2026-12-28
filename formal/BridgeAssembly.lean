import RoutedScore

/-!
# Compatible finite layouts with normalized interpolation data

Keep the tags of a suffix fixed while prepending the new block and bridge.
The interpolation at distance zero or L agrees with the neighboring block.
-/

namespace Cayley.Routing

variable {n p L d : ℕ} {ds : List ℕ}

structure Located (s : Layout n p L ds) (loc : Fin (n+1) → Place (Fin (n+1))) : Prop where
  valid : ∀ t a b j, loc t = .inr (a,b,j) → j ≤ L
  active : ∀ i ≥ p, i ≤ n → p ≤ (s.tag i).val
  first : loc (s.tag p) = .inl (s.tag p)
  fixed : ∀ i ≥ p, i < n → s.tag i = s.tag (i+1) → loc (s.tag i) = .inl (s.tag i)
  link : ∀ i ≥ p, i < n → s.tag i ≠ s.tag (i+1) → ∃ a b j, j < L ∧
    loc (s.tag i) = grid L a b j ∧ loc (s.tag (i+1)) = grid L a b (j+1)

theorem located_prepend (hl : 0 < L) (hne : ds ≠ []) (s : Layout n (p+d+L) L ds)
    {loc : Fin (n+1) → Place (Fin (n+1))} (h : Located s loc) :
    ∃ f, Located (prepend hl hne s : Layout n p L (d::ds)) f := by
  have en : p+d+L ≤ n := (le_stop _ _).trans s.finish.le
  let b : Fin (n+1) := ⟨p, by omega⟩
  let c := s.tag (p+d+L)
  let f (x : Fin (n+1)) : Place (Fin (n+1)) :=
    if p+d+L ≤ x.val then loc x
    else if x.val ≤ p+d then .inl x else .inr (b,c,x.val-(p+d))
  let u := (prepend hl hne s : Layout n p L (d::ds))
  have early (i : ℕ) (hi : i ≤ p+d) : u.tag i = b := by simp [u,prepend,hi,b]
  have late (i : ℕ) (hi : p+d+L ≤ i) : u.tag i = s.tag i := by
    simp [u,prepend,show ¬ i ≤ p+d by omega,not_lt.mpr hi]
  have mid (i : ℕ) (lo : p+d < i) (hi : i < p+d+L) : (u.tag i).val = i := by
    simp [u,prepend,not_le.mpr lo,hi]
  have fb : f b = .inl b := by simp [f,b,show ¬ p+d+L ≤ p by omega]
  have flate (i : ℕ) (lo : p+d+L ≤ i) (hi : i ≤ n) : f (s.tag i) = loc (s.tag i) := by
    simp [f,h.active i lo hi]
  have fg (j : ℕ) (hj : j ≤ L) : f (u.tag (p+d+j)) = grid L b c j := by
    by_cases e : j = 0
    · simp [e, early _ le_rfl, fb, grid]
    by_cases g : j = L
    · subst j
      rw [late _ le_rfl, flate _ le_rfl en,h.first]
      simp [grid,c,e]
    have hm := mid (p+d+j) (by omega) (by omega)
    simp [f,grid,hm,e,g,show ¬p+d+L ≤ p+d+j by omega,show ¬p+d+j ≤ p+d by omega]
  have change (i : ℕ) (lo : p+d ≤ i) (hi : i < p+d+L) : u.tag i ≠ u.tag (i+1) := by
    intro he
    have e := congrArg Fin.val he
    have next : (u.tag (i+1)).val = i+1 := by
      by_cases eq : i+1 = p+d+L
      · rw [eq,late _ le_rfl,s.first]
      · exact mid _ (by omega) (by omega)
    rw [next] at e
    rcases eq_or_lt_of_le lo with eq|lt
    · rw [early i eq.ge] at e
      change p = i+1 at e
      omega
    · rw [mid _ lt hi] at e
      omega
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro x a b' j e
    dsimp [f] at e
    split at e
    · exact h.valid _ _ _ _ e
    split at e
    · contradiction
    obtain ⟨_,_,hj⟩ := Prod.mk.inj (Sum.inr.inj e) |>.imp_right Prod.mk.inj
    omega
  · intro i lo hi
    change p ≤ (u.tag i).val
    by_cases e : i ≤ p+d
    · rw [early i e]
    by_cases g : p+d+L ≤ i
    · rw [late i g]; exact (show p ≤ p+d+L by omega).trans (h.active _ g hi)
    rw [mid i (by omega) (by omega)]
    exact lo
  · change f (u.tag p) = .inl (u.tag p)
    rw [early _ (by omega),fb]
  · intro i lo hi e
    change f (u.tag i) = .inl (u.tag i)
    by_cases g : p+d+L ≤ i
    · change u.tag i = u.tag (i+1) at e
      rw [late i g,late (i+1) (by omega)] at e
      rw [late i g, flate i g hi.le]
      exact h.fixed i g hi e
    have hle : i ≤ p+d := by
      by_contra! hgt
      exact change i hgt.le (by omega) e
    rw [early i hle,fb]
  · intro i lo hi e
    change u.tag i ≠ u.tag (i+1) at e
    by_cases g : p+d+L ≤ i
    · rw [late i g,late (i+1) (by omega)] at e
      obtain ⟨a,b',j,hj,e₁,e₂⟩ := h.link i g hi e
      refine ⟨a,b',j,hj,?_,?_⟩
      · exact (congrArg f (late i g)).trans ((flate i g hi.le).trans e₁)
      · exact (congrArg f (late (i+1) (by omega))).trans ((flate _ (by omega) hi).trans e₂)
    have hle : p+d ≤ i := by
      by_contra! hlt
      exact e ((early _ hlt.le).trans (early _ hlt).symm)
    refine ⟨b,c,i-(p+d),by omega,?_,?_⟩
    · simpa only [Nat.add_sub_of_le hle] using fg (i-(p+d)) (by omega)
    · simpa only [← Nat.add_assoc,Nat.add_sub_of_le hle] using fg (i-(p+d)+1) (by omega)

theorem build_located (n p L : ℕ) (ds : List ℕ) (h : ds ≠ []) (hl : 0 < L)
    (total : p + span L ds = n) : ∃ (s : Layout n p L ds), ∃ loc, Located s loc := by
  induction ds generalizing p with
  | nil => contradiction
  | cons d ds ih =>
    by_cases ne : ds = []
    · subst ds
      have e : p + d = n := by simpa [span] using total
      refine ⟨single n p d L e,Sum.inl,?_,?_,rfl,?_,?_⟩
      · intro t a b j h'
        contradiction
      · exact fun _ _ _ => le_rfl
      · exact fun _ _ _ _ => rfl
      · exact fun _ _ _ h' => (h' rfl).elim
    · rw [span_cons d ne] at total
      obtain ⟨s,_,hs⟩ := ih (p+d+L) ne (by omega)
      exact ⟨prepend hl ne s,located_prepend hl ne s hs⟩

theorem Located.bridge {s : Layout n 0 L ds} {loc : Fin (n+1) → Place (Fin (n+1))}
    (h : Located s loc) : BridgeLayout s.tag n L loc := by
  refine ⟨h.valid, ?_, fun i => h.link i (Nat.zero_le _)⟩
  rintro t ⟨i,hi,rfl,e⟩
  exact h.fixed i (Nat.zero_le _) hi e.symm

variable {r k B : ℕ} [NeZero r]
open Prefix

omit [NeZero r] in
theorem finite_factor_range {A T : Type*} [Group A] [Finite A]
    (β : FreeGroup (Fin r) →* A) (t : T) : Finite (intoFactor β t).range := by
  apply Finite.of_injective (fun z : (intoFactor β t).range => readBack t z.val)
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ e
  simp only [readBack_eq] at e
  apply Subtype.ext
  simp [intoFactor,e]

def HasTest {X J : Type*} [Group J] (φ : FreeGroup (Fin r) →* Wreath X J)
    (k L : ℕ) : Prop :=
  ∃ (_ : Fintype X) (_ : DecidableEq X) (S : Finset J) (ξ : X → J → ℝ),
      (∀ g : Wreath X J, 0 ≤ Wreath.vector ξ g) ∧
      (∀ g : Wreath X J, g.label ∉ Wreath.box X S → Wreath.vector ξ g = 0) ∧
      (∑ p : Equiv.Perm X, ∑ c ∈ Wreath.box X S, (Wreath.vector ξ ⟨p,c⟩) ^ 2) = 1 ∧
      ∀ s : Fin r, 1 - Wreath.score S ξ (φ (FreeGroup.of s)) ≤ 4 * ((k-1 : ℕ) : ℝ) / L

/-- The full construction of the near-invariant product tests from a word
length, rank and two subdivision parameters. The homomorphism being tested
is precisely the one which injectively encodes the words of the class. -/
theorem simultaneous_tests (r n k L : ℕ) [NeZero r] (hk : 2 ≤ k) (hl : 2 ≤ L)
    (hn : (k-1)*L+k ≤ n) :
    ∃ (m : ℕ) (ds : List ℕ) (s : Layout n 0 L ds)
      (color : Words r n → Prefix.Record r ((bits r+9)*(n+1)^3) k L),
      2 ≤ m ∧ Set.InjOn (project (r := r) m) {g | g.toWord.length ≤ n} ∧
      ds.length = k ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ n/k) ∧
      (∀ d ∈ ds, ∀ e ∈ ds, d ≤ e+1) ∧
      ∀ c, {w | color w = c}.Nonempty →
        ∃ R : Routed c s {w | color w = c} (project m), HasTest R.φ k L := by
  obtain ⟨m, hm, inj⟩ := ball_separation r n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨ds,len,total,sizes,spread⟩ := balanced hk hl hn
  have ne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨s,loc,placed⟩ := build_located n 0 L ds ne (by omega) (by omega)
  obtain ⟨ends,links,cov⟩ := s.cover len
  obtain ⟨color,recorded⟩ := prefix_partition r n k L ends links
  refine ⟨m,ds,s,color,hm,inj,len,sizes,spread,?_⟩
  intro c hne
  let C := {w | color w = c}
  have recd (w) (hw : w ∈ C) : Records ends links w c := by
    rw [← show color w = c from hw]
    exact recorded w
  have hc := cov.compatible recd
  obtain ⟨φ,y,R,readAll⟩ := cov.common recd s.sound s.finish (intoFactor (project m)) hne
  refine ⟨⟨inferInstance,inferInstance,hc,φ,R,y,
    fun w hw => (readAll w hw).1,fun w hw => (readAll w hw).2,?_,
    fun w _ _ _ h h' => syllable_ne_one inj w h h'⟩,?_⟩
  · intro w hw z hz e
    exact encode_injective hc inj s.sound s.finish s.once hw hz
      ((readAll w hw).2.symm.trans (e.trans (readAll z hz).2))
  · classical
    let : Fintype (Residues (c.1.val+1)) := Fintype.ofFinite _
    refine ⟨inferInstance,inferInstance,?_⟩
    exact R.product_test hc hne placed.bridge (by omega) links cov.letters
      (finite_factor_range (project m))

end Cayley.Routing
