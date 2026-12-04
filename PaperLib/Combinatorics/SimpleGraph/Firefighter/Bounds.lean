/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.Retainment
public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.Basic

/-!
# Fire-Spread Bounds, Polynomial Containment, Bi-Lipschitz Invariance, and Witnesses

Quantitative bounds, structural containment/retainment theorems, and concrete witnesses for the
firefighter game on simple graphs (`SimpleGraph V`), building on
`PaperLib.Combinatorics.SimpleGraph.Firefighter.Retainment` and proved unconditionally under
standard Lean axioms.

## Main declarations

* Walk suffixes & causality paths: `PaperLib.SimpleGraph.edist_getVert_right_le`,
  `PaperLib.SimpleGraph.exists_walk_suffix_of_length_le`,
  `PaperLib.SimpleGraph.IsAllowedStrategy.exists_walk_fireBurnt_sdiff`.
* Fire-spread lemma: `PaperLib.SimpleGraph.fireBurnt_mono_init`,
  `PaperLib.SimpleGraph.fireTotalBurnt_mono_init`,
  `PaperLib.SimpleGraph.not_hasFireContainment_of_subset`,
  `PaperLib.SimpleGraph.not_hasFireContainmentReal_of_subset`,
  `PaperLib.SimpleGraph.exists_fireBurnt_ncard_ge_of_not_hasFireContainment`,
  `PaperLib.SimpleGraph.exists_large_fireBurnt_ncard_ge_of_not_hasFireContainment`,
  `PaperLib.SimpleGraph.exists_fireBurnt_ncard_ge_of_not_hasFireContainmentReal`.
* Dyer–Martínez-Pedroza–Thorne upper bound & sharpness:
  `PaperLib.SimpleGraph.hasFireContainment_floor_of_ballGrowth_le`,
  `PaperLib.SimpleGraph.hasPolynomialContainment_of_ballGrowth_le`,
  `PaperLib.SimpleGraph.hasFireContainment_one_step_of_ballGrowth_le`,
  `PaperLib.SimpleGraph.hasPolynomialContainment_neg_one_of_ballGrowth_le`,
  `PaperLib.SimpleGraph.hasFireContainment_zero_of_finite`,
  `PaperLib.SimpleGraph.finite_of_ballGrowth_le_sublinear`,
  `PaperLib.SimpleGraph.hasFireContainment_zero_of_ballGrowth_le_sublinear`,
  `PaperLib.SimpleGraph.hasFireContainment_ceil_of_ballGrowth_le`,
  `PaperLib.SimpleGraph.hasPolynomialContainment_max_of_ballGrowth_le`,
  `PaperLib.SimpleGraph.exists_ballGrowth_le_not_hasPolynomialContainment_floor`.
* Bi-Lipschitz invariance: `PaperLib.SimpleGraph.HasFireRetainment.of_biLipschitz`,
  `PaperLib.SimpleGraph.HasFireRetainmentReal.of_biLipschitz`,
  `PaperLib.SimpleGraph.HasFireRetainment.of_biLipschitz_eventually_zero`,
  `PaperLib.SimpleGraph.HasPolynomialRetainment.of_biLipschitz`.
* Concrete witnesses: `PaperLib.SimpleGraph.hasFireContainment_zero_top_fin_two`,
  `PaperLib.SimpleGraph.not_hasFireRetainment_top_fin_two`,
  `PaperLib.SimpleGraph.hasFireContainment_one_intLineGraph`,
  `PaperLib.SimpleGraph.hasStrongFireRetainment_one_intLineGraph`,
  `PaperLib.SimpleGraph.hasFireRetainment_one_intLineGraph`,
  `PaperLib.SimpleGraph.not_hasFireContainment_zero_intLineGraph`,
  `PaperLib.SimpleGraph.not_hasFireContainment_const_top_nat`.

## References

* A. Bonato and R. J. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical
  Library, Vol. 61, American Mathematical Society, Providence, RI, 2011. DOI: `10.1090/stml/061`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer-Verlag, Berlin, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
* S. Finbow, A. King, G. MacGillivray, and R. Rizzi, *The firefighter problem for graphs of maximum
  degree three*, Discrete Mathematics (2006). DOI: `10.1016/j.disc.2005.12.053`.
* M. Develin and S. G. Hartke, *Fire containment in grids of dimension three and higher*, Discrete
  Applied Mathematics (2007). DOI: `10.1016/j.dam.2007.06.002`.
* L. Cai and W. Wang, *The Surviving Rate of a Graph for the Firefighter Problem*, SIAM Journal on
  Discrete Mathematics (2009). DOI: `10.1137/070700395`.

## Tags

firefighter problem, fire containment, fire retainment, ball growth, bi-Lipschitz invariance
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Walk Suffixes and Causality Paths -/

section WalkBlockingAndCausality

variable {V : Type*}

/-- Extended distance from `p.getVert j` (`j ≤ p.length`) to endpoint `v` is `≤ p.length - j`. -/
theorem edist_getVert_right_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {j : ℕ}
    (hj : j ≤ p.length) : G.edist (p.getVert j) v ≤ (p.length - j : ℕ) := by
  have hadd : (p.drop j).length + j = p.length := by rw [Walk.drop_length, Nat.sub_add_cancel hj]
  exact (p.drop j).edist_le.trans (Nat.cast_le.mpr (Nat.le_sub_of_add_le hadd.le))

/-- Suffix walk extraction: if `p : G.Walk u v` has `R ≤ p.length`, there exist
`w ∈ G.vertexMetricBall R u` and a walk `q : G.Walk w v` of length `p.length - R`. -/
theorem exists_walk_suffix_of_length_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {R : ℕ}
    (hR : R ≤ p.length) :
    ∃ w ∈ G.vertexMetricBall R u, ∃ q : G.Walk w v, q.length = p.length - R := by
  refine ⟨p.getVert R, mem_vertexMetricBall.mpr ?_, p.drop R, Walk.drop_length p R⟩
  rw [G.edist_comm]
  have htake : (p.take R).length = R := by rw [Walk.take_length, min_eq_left hR]
  exact (p.take R).edist_le.trans_eq (congrArg Nat.cast htake)

private lemma walk_concat_getVert_le {G : SimpleGraph V} {u v w : V} (p : G.Walk u v)
    (hadj : G.Adj v w) : ∀ {k : ℕ}, k ≤ p.length → (p.concat hadj).getVert k = p.getVert k := by
  induction p with
  | nil => intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | @cons a b c hab q ih =>
    intro k hk; cases k with
    | zero => simp
    | succ k =>
      simp only [Walk.concat_cons, Walk.getVert_cons_succ]
      exact ih hadj (by simpa only [Walk.length_cons, Nat.add_le_add_iff_right] using hk)

private lemma exists_walk_fireBurnt_sdiff_aux {G : SimpleGraph V} {W : ℕ → Finset V} {F₀ : Set V}
    (hprot : ∀ m n : ℕ, Disjoint (fireBurnt G W F₀ m) (fireProtected W n)) :
    ∀ (m : ℕ) (z : V), z ∈ fireBurnt G W F₀ (m + 1) \ fireBurnt G W F₀ m →
      ∃ (x₀ : V) (p : G.Walk x₀ z), x₀ ∈ F₀ ∧ p.length = m + 1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
          p.getVert k ∈ fireBurnt G W F₀ k \ fireBurnt G W F₀ (k - 1)
  | 0, z, hz => by
    have hz1 := hz.1; rw [fireBurnt_succ, fireBurnt_zero] at hz1
    rcases hz1 with hz0 | ⟨hbd, _⟩
    · exact (hz.2 hz0).elim
    · obtain ⟨_, x₀, hx₀, hxz⟩ := mem_outerVertexBoundary_iff.mp hbd
      refine ⟨x₀, Walk.cons hxz .nil, hx₀, rfl, fun k hk1 hkle ↦ ?_⟩
      obtain rfl : k = 1 := by omega
      simpa only [Walk.getVert_cons_succ, Walk.getVert_zero] using hz
  | m + 1, z, hz => by
    have hz2 := hz.1; rw [fireBurnt_succ] at hz2
    rcases hz2 with hz1 | ⟨hbd, hz_notp⟩
    · exact (hz.2 hz1).elim
    · obtain ⟨_, y, hy1, hyz⟩ := mem_outerVertexBoundary_iff.mp hbd
      have hy_not0 : y ∉ fireBurnt G W F₀ m := fun hym ↦ by
        have hz_not0 : z ∉ fireBurnt G W F₀ m :=
          fun hzm ↦ hz.2 (fireBurnt_mono G W F₀ (Nat.le_succ m) hzm)
        rcases outerVertexBoundary_fireBurnt_subset G W F₀ m
            (mem_outerVertexBoundary_iff.mpr ⟨hz_not0, y, hym, hyz⟩) with hmem | hpm
        · exact hz.2 hmem.1
        · exact hz_notp (fireProtected_mono W (Nat.le_succ (m + 1)) hpm)
      obtain ⟨x₀, q, hx₀, hqlen, hqmem⟩ :=
        exists_walk_fireBurnt_sdiff_aux hprot m y ⟨hy1, hy_not0⟩
      let p : G.Walk x₀ z := q.concat hyz
      have hplen : p.length = m + 2 := by simp [p, hqlen]
      refine ⟨x₀, p, hx₀, hplen, fun k hk1 hkle ↦ ?_⟩
      rcases lt_or_eq_of_le hkle with hlt | rfl
      · rw [walk_concat_getVert_le q hyz (by omega)]; exact hqmem k hk1 (by omega)
      · have hget : p.getVert (m + 2) = z := by rw [← hplen]; exact p.getVert_length
        rw [hget]; simpa only [Nat.add_sub_cancel] using hz

/-- Backward fire-causality paths: under an allowed strategy `W`, every newly burnt vertex
`z ∈ fireBurnt G W F₀ t \ fireBurnt G W F₀ (t - 1)` (`1 ≤ t`) is reached from some `x₀ ∈ F₀`
by a walk of length `t` whose `k`-th vertex (`1 ≤ k ≤ t`) first burns at time `k`. -/
theorem IsAllowedStrategy.exists_walk_fireBurnt_sdiff {G : SimpleGraph V} {f : ℕ → ℕ}
    {F₀ : Set V} {W : ℕ → Finset V} (hW : IsAllowedStrategy G f F₀ W) {t : ℕ} (ht : 1 ≤ t)
    {z : V} (hz : z ∈ fireBurnt G W F₀ t \ fireBurnt G W F₀ (t - 1)) :
    ∃ (x₀ : V) (p : G.Walk x₀ z), x₀ ∈ F₀ ∧ p.length = t ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ t →
        p.getVert k ∈ fireBurnt G W F₀ k \ fireBurnt G W F₀ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact exists_walk_fireBurnt_sdiff_aux hW.disjoint_fireBurnt_fireProtected m z hz

end WalkBlockingAndCausality

/-! ### 2. The General Fire-Spread Lemma -/

section FireSpread

variable {V : Type*}

/-- Monotonicity of `PaperLib.SimpleGraph.fireBurnt` in the initial burnt set `F₀ ⊆ F₀'`. -/
theorem fireBurnt_mono_init (G : SimpleGraph V) (W : ℕ → Finset V) {F₀ F₀' : Set V}
    (hsub : F₀ ⊆ F₀') (n : ℕ) : fireBurnt G W F₀ n ⊆ fireBurnt G W F₀' n := by
  induction n with
  | zero => simpa only [fireBurnt_zero] using hsub
  | succ n ih =>
    intro x hx; rw [fireBurnt_succ] at hx ⊢
    rcases hx with hxn | ⟨⟨_, y, hy, hyx⟩, hxp⟩
    · exact Or.inl (ih hxn)
    · by_cases hx' : x ∈ fireBurnt G W F₀' n
      · exact Or.inl hx'
      · exact Or.inr ⟨mem_outerVertexBoundary_iff.mpr ⟨hx', y, ih hy, hyx⟩, hxp⟩

/-- Monotonicity of `PaperLib.SimpleGraph.fireTotalBurnt` in the initial burnt set `F₀ ⊆ F₀'`. -/
theorem fireTotalBurnt_mono_init (G : SimpleGraph V) (W : ℕ → Finset V) {F₀ F₀' : Set V}
    (hsub : F₀ ⊆ F₀') : fireTotalBurnt G W F₀ ⊆ fireTotalBurnt G W F₀' := fun _ hx ↦ by
  obtain ⟨n, hn⟩ := mem_fireTotalBurnt_iff.mp hx
  exact mem_fireTotalBurnt_iff.mpr ⟨n, fireBurnt_mono_init G W hsub n hn⟩

/-- Enlarging the initial fire preserves non-containment for `ℕ`-valued budgets. -/
theorem not_hasFireContainment_of_subset {G : SimpleGraph V} {g : ℕ → ℕ} {F₀ F₀' : Set V}
    (hsub : F₀ ⊆ F₀')
    (hnot : ¬ ∃ W : ℕ → Finset V, IsAllowedStrategy G g F₀ W ∧ (fireTotalBurnt G W F₀).Finite) :
    ¬ ∃ W : ℕ → Finset V, IsAllowedStrategy G g F₀' W ∧ (fireTotalBurnt G W F₀').Finite := by
  rintro ⟨W, hW, hfin⟩
  exact hnot ⟨W, ⟨hW.1, fun n hn ↦ (hW.2 n hn).mono_right
    (fireBurnt_mono_init G W hsub (n - 1))⟩, hfin.subset (fireTotalBurnt_mono_init G W hsub)⟩

/-- Enlarging the initial fire preserves non-containment for `ℝ`-valued budgets. -/
theorem not_hasFireContainmentReal_of_subset {G : SimpleGraph V} {g : ℕ → ℝ} {F₀ F₀' : Set V}
    (hsub : F₀ ⊆ F₀')
    (hnot : ¬ ∃ W : ℕ → Finset V,
      IsAllowedStrategyReal G g F₀ W ∧ (fireTotalBurnt G W F₀).Finite) :
    ¬ ∃ W : ℕ → Finset V,
      IsAllowedStrategyReal G g F₀' W ∧ (fireTotalBurnt G W F₀').Finite := by
  rintro ⟨W, hW, hfin⟩
  exact hnot ⟨W, ⟨hW.1, fun n hn ↦ (hW.2 n hn).mono_right
    (fireBurnt_mono_init G W hsub (n - 1))⟩, hfin.subset (fireTotalBurnt_mono_init G W hsub)⟩

private lemma fireBurnt_sdiff_eq_outerVertexBoundary_sdiff (G : SimpleGraph V) (W : ℕ → Finset V)
    (F₀ : Set V) (m : ℕ) :
    fireBurnt G W F₀ (m + 1) \ fireBurnt G W F₀ m =
      (outerVertexBoundary G (fireBurnt G W F₀ m) \ fireProtected W m) \ (W (m + 1) : Set V) := by
  ext x
  simp only [fireBurnt_succ, Set.mem_sdiff, Set.mem_union, fireProtected_succ, Finset.mem_coe]
  exact ⟨fun ⟨hx, hnm⟩ ↦ hx.elim (fun h ↦ (hnm h).elim)
      fun ⟨hbd, hnp⟩ ↦ ⟨⟨hbd, fun hm ↦ hnp (Or.inl hm)⟩, fun hw ↦ hnp (Or.inr hw)⟩,
    fun ⟨⟨hbd, hnm⟩, hnw⟩ ↦ ⟨Or.inr ⟨hbd, fun hp ↦ hp.elim hnm hnw⟩, hbd.1⟩⟩

private lemma finite_outerVertexBoundary {G : SimpleGraph V} [G.LocallyFinite] {A : Set V}
    (hA : A.Finite) : (outerVertexBoundary G A).Finite :=
  (hA.biUnion fun y _ ↦ by
    simpa only [coe_neighborFinset] using (G.neighborFinset y).finite_toSet).subset
    fun _ hx ↦ let ⟨y, hy, hyx⟩ := (mem_outerVertexBoundary_iff.mp hx).2; Set.mem_biUnion hy hyx

private lemma fireBurnt_ncard_ge_of_uncontainable {G : SimpleGraph V} [G.LocallyFinite]
    {f g : ℕ → ℕ} (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) {F₀ : Set V} (hF₀ : F₀.Finite)
    (huncont : ¬ ∃ W : ℕ → Finset V, IsAllowedStrategy G g F₀ W ∧ (fireTotalBurnt G W F₀).Finite)
    {W : ℕ → Finset V} (hW : IsAllowedStrategy G f F₀ W) :
    ∀ n : ℕ, F₀.ncard + ∑ k ∈ Finset.Icc 1 n, (g k - f k + 1) ≤ (fireBurnt G W F₀ n).ncard := by
  classical
  have hstep : ∀ k : ℕ, 1 ≤ k →
      g k - f k + 1 ≤ (fireBurnt G W F₀ k \ fireBurnt G W F₀ (k - 1)).ncard := by
    intro k hk1; by_contra! hlt
    have hle_diff : (fireBurnt G W F₀ k \ fireBurnt G W F₀ (k - 1)).ncard ≤ g k - f k :=
      Nat.lt_succ_iff.mp hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp only [Nat.add_sub_cancel] at hle_diff ⊢
    have hFm_fin := finite_fireBurnt G W hF₀ m
    have hbd_fin : (outerVertexBoundary G (fireBurnt G W F₀ m) \ fireProtected W m).Finite :=
      (finite_outerVertexBoundary hFm_fin).sdiff
    let A : Finset V := hbd_fin.toFinset
    have hA_coe : (A : Set V) = outerVertexBoundary G (fireBurnt G W F₀ m) \ fireProtected W m :=
      hbd_fin.coe_toFinset
    have hcov : (A : Set V) ⊆
        (fireBurnt G W F₀ (m + 1) \ fireBurnt G W F₀ m) ∪ (W (m + 1) : Set V) := fun x hx ↦ by
      rw [hA_coe] at hx; by_cases hxw : x ∈ (W (m + 1) : Set V)
      · exact Or.inr hxw
      · exact Or.inl ((fireBurnt_sdiff_eq_outerVertexBoundary_sdiff G W F₀ m).symm ▸ ⟨hx, hxw⟩)
    have hA_card : A.card ≤ g (m + 1) := by
      have hnc := (Set.ncard_le_ncard hcov (((finite_fireBurnt G W hF₀ (m + 1)).sdiff).union
        (W (m + 1)).finite_toSet)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hnc
      have hfk := hfg (m + 1) hk1; have hWcard := hW.1 (m + 1) hk1; omega
    let W' : ℕ → Finset V := fun j ↦ if j ≤ m then W j else if j = m + 1 then A else ∅
    have hagree : ∀ j : ℕ, j ≤ m →
        fireProtected W' j = fireProtected W j ∧ fireBurnt G W' F₀ j = fireBurnt G W F₀ j := by
      intro j hj; induction j with
      | zero => simp
      | succ j ih =>
        have ih' := ih (Nat.le_of_succ_le hj)
        have hp : fireProtected W' (j + 1) = fireProtected W (j + 1) := by
          have hWj : W' (j + 1) = W (j + 1) := by simp [W', hj]
          rw [fireProtected_succ, fireProtected_succ, ih'.1, hWj]
        exact ⟨hp, by rw [fireBurnt_succ, fireBurnt_succ, ih'.2, hp]⟩
    have hW'_allowed : IsAllowedStrategy G g F₀ W' := by
      refine isAllowedStrategy_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · dsimp only [W']; split_ifs with hjm hjeq
        · exact (hW.1 j hj).trans (hfg j hj)
        · exact hjeq ▸ hA_card
        · exact Nat.zero_le _
      · dsimp only [W']; split_ifs with hjm hjeq
        · rw [(hagree (j - 1) (by omega)).2]; exact hW.2 j hj
        · rw [show j - 1 = m by omega, (hagree m le_rfl).2, hA_coe]
          exact (disjoint_outerVertexBoundary G _).symm.mono_left Set.sdiff_subset
        · simp
    have hprot_all : outerVertexBoundary G (fireBurnt G W F₀ m) ⊆ fireProtected W' (m + 1) := by
      intro x hx; rw [fireProtected_succ, (hagree m le_rfl).1]
      by_cases hxm : x ∈ fireProtected W m
      · exact Or.inl hxm
      · exact Or.inr (by rw [show W' (m + 1) = A by simp [W'], hA_coe]; exact ⟨hx, hxm⟩)
    have hconst : ∀ d : ℕ, fireBurnt G W' F₀ (m + d) = fireBurnt G W F₀ m := fun d ↦ by
      induction d with
      | zero => simpa using (hagree m le_rfl).2
      | succ d ih =>
        rw [← Nat.add_assoc, fireBurnt_succ, ih, show outerVertexBoundary G (fireBurnt G W F₀ m) \
          fireProtected W' (m + d + 1) = ∅ from Set.sdiff_eq_empty.mpr fun _ hx ↦
          fireProtected_mono W' (by omega : m + 1 ≤ m + d + 1) (hprot_all hx), Set.union_empty]
    have htot_sub : fireTotalBurnt G W' F₀ ⊆ fireBurnt G W F₀ m := fun x hx ↦ by
      obtain ⟨n, hn⟩ := mem_fireTotalBurnt_iff.mp hx
      rcases le_total n m with hnm | hmn
      · exact (hagree m le_rfl).2 ▸ fireBurnt_mono G W' F₀ hnm hn
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact hconst d ▸ hn
    exact huncont ⟨W', hW'_allowed, hFm_fin.subset htot_sub⟩
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hdisj : Disjoint (fireBurnt G W F₀ n) (fireBurnt G W F₀ (n + 1) \ fireBurnt G W F₀ n) :=
      Set.disjoint_left.mpr fun _ hx h ↦ h.2 hx
    have hncard_eq : (fireBurnt G W F₀ (n + 1)).ncard =
        (fireBurnt G W F₀ n).ncard + (fireBurnt G W F₀ (n + 1) \ fireBurnt G W F₀ n).ncard := by
      conv_lhs => rw [← Set.union_sdiff_cancel (fireBurnt_mono G W F₀ (Nat.le_succ n))]
      exact Set.ncard_union_eq hdisj (finite_fireBurnt G W hF₀ n)
        (finite_fireBurnt G W hF₀ (n + 1)).sdiff
    have hsum : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hncard_eq, hsum, Finset.sum_insert (by simp)]
    have hstep_n := hstep (n + 1) (Nat.le_add_left 1 n)
    simp only [Nat.add_sub_cancel] at hstep_n; omega

/-- **Fire-spread lemma**: if `G` is locally finite, `∀ n ≥ 1, f n ≤ g n`, and `G` fails
`{g}`-fire containment, then some finite initial fire `F₀` forces
`F₀.ncard + ∑ k ∈ Finset.Icc 1 n, (g k - f k + 1) ≤ (fireBurnt G W F₀ n).ncard` for every
`f`-allowed strategy `W` and every `n : ℕ`. -/
theorem exists_fireBurnt_ncard_ge_of_not_hasFireContainment {G : SimpleGraph V} [G.LocallyFinite]
    {f g : ℕ → ℕ} (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) (hnot : ¬ HasFireContainment G g) :
    ∃ F₀ : Set V, F₀.Finite ∧ ∀ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W →
      ∀ n : ℕ, F₀.ncard + ∑ k ∈ Finset.Icc 1 n, (g k - f k + 1) ≤
        (fireBurnt G W F₀ n).ncard := by
  rw [hasFireContainment_iff, not_forall] at hnot
  obtain ⟨F₀, hnotF⟩ := hnot; obtain ⟨hF₀, huncont⟩ := not_imp.mp hnotF
  exact ⟨F₀, hF₀, fun W hW n ↦ fireBurnt_ncard_ge_of_uncontainable hfg hF₀ huncont hW n⟩

/-- Large-seed fire-spread lemma on infinite locally finite graphs: the uncontainable finite
initial set `F₀` may additionally be chosen with `M ≤ F₀.ncard` for any `M : ℕ`. -/
theorem exists_large_fireBurnt_ncard_ge_of_not_hasFireContainment [Infinite V]
    {G : SimpleGraph V} [G.LocallyFinite] {f g : ℕ → ℕ} (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n)
    (hnot : ¬ HasFireContainment G g) (M : ℕ) :
    ∃ F₀ : Set V, F₀.Finite ∧ M ≤ F₀.ncard ∧
      ∀ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W →
        ∀ n : ℕ, F₀.ncard + ∑ k ∈ Finset.Icc 1 n, (g k - f k + 1) ≤
          (fireBurnt G W F₀ n).ncard := by
  classical
  rw [hasFireContainment_iff, not_forall] at hnot
  obtain ⟨F₀_star, hnotF⟩ := hnot; obtain ⟨hF₀_star, huncont_star⟩ := not_imp.mp hnotF
  let extra : Finset V := (Finset.range M).map (Infinite.natEmbedding V)
  let F₀_fin : Finset V := hF₀_star.toFinset ∪ extra
  let F₀ : Set V := (F₀_fin : Set V)
  have hsub : F₀_star ⊆ F₀ := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left extra (hF₀_star.mem_toFinset.mpr hx))
  have hM : M ≤ F₀.ncard := by
    rw [Set.ncard_coe_finset]
    have hextra : M = extra.card := by simp [extra]
    exact hextra.le.trans (Finset.card_le_card Finset.subset_union_right)
  have huncont := not_hasFireContainment_of_subset hsub huncont_star
  exact ⟨F₀, F₀_fin.finite_toSet, hM,
    fun W hW n ↦ fireBurnt_ncard_ge_of_uncontainable hfg F₀_fin.finite_toSet huncont hW n⟩

/-- Real-budget fire-spread lemma: if `G` is locally finite, `∀ n ≥ 1, f n ≤ g n`, and `G` fails
real-budget `{g}`-fire containment, then some finite initial fire `F₀` forces
`(F₀.ncard : ℝ) + ∑ k ∈ Finset.Icc 1 n, (g k - f k) ≤ ((fireBurnt G W F₀ n).ncard : ℝ)` for
every real-budget `f`-allowed strategy `W` and every `n : ℕ`. -/
theorem exists_fireBurnt_ncard_ge_of_not_hasFireContainmentReal {G : SimpleGraph V}
    [G.LocallyFinite] {f g : ℕ → ℝ} (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n)
    (hnot : ¬ HasFireContainmentReal G g) :
    ∃ F₀ : Set V, F₀.Finite ∧ ∀ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W →
      ∀ n : ℕ, (F₀.ncard : ℝ) + ∑ k ∈ Finset.Icc 1 n, (g k - f k) ≤
        ((fireBurnt G W F₀ n).ncard : ℝ) := by
  by_cases hneg : ∃ n : ℕ, 1 ≤ n ∧ f n < 0
  · obtain ⟨n₀, hn₀, hlt⟩ := hneg
    refine ⟨∅, Set.finite_empty, fun W hW _ ↦ ?_⟩
    exfalso; have := hW.1 n₀ hn₀; have : (0 : ℝ) ≤ ((W n₀).card : ℝ) := Nat.cast_nonneg _; linarith
  · push Not at hneg
    let f' : ℕ → ℕ := fun n ↦ Nat.floor (f n)
    let g' : ℕ → ℕ := fun n ↦ Nat.floor (g n)
    have hfg' : ∀ n : ℕ, 1 ≤ n → f' n ≤ g' n := fun n hn ↦ Nat.floor_mono (hfg n hn)
    have hnot' : ¬ HasFireContainment G g' := fun hcont ↦ hnot <|
      (hasFireContainmentReal_natCast_iff.mpr hcont).mono fun n hn ↦
        Nat.floor_le ((hneg n hn).trans (hfg n hn))
    obtain ⟨F₀, hF₀, hspread⟩ := exists_fireBurnt_ncard_ge_of_not_hasFireContainment hfg' hnot'
    refine ⟨F₀, hF₀, fun W hW n ↦ ?_⟩
    have hW' : IsAllowedStrategy G f' F₀ W :=
      isAllowedStrategy_iff.mpr ⟨fun k hk ↦ Nat.le_floor (hW.1 k hk), hW.2⟩
    have hbound : ((F₀.ncard + ∑ k ∈ Finset.Icc 1 n, (g' k - f' k + 1) : ℕ) : ℝ) ≤
        ((fireBurnt G W F₀ n).ncard : ℝ) := by exact_mod_cast hspread W hW' n
    push_cast at hbound; refine le_trans ?_ hbound
    gcongr with k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hgk : g k < (g' k : ℝ) + 1 := Nat.lt_floor_add_one (g k)
    have hfk : (f' k : ℝ) ≤ f k := Nat.floor_le (hneg k hk1)
    rw [Nat.cast_sub (hfg' k hk1)]; linarith

end FireSpread

/-! ### 3. Dyer–Martínez-Pedroza–Thorne Polynomial Containment Bound -/

section DMTPolynomialContainment

variable {V : Type*}

private lemma mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (a : ℝ) : x * x ^ (a - 1) = x ^ a := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx, add_sub_cancel]

private lemma exists_nat_lt_rpow {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ C < (n : ℝ) ^ α := by
  let k : ℕ := Nat.ceil (1 / α)
  have hk_mul : 1 ≤ (k : ℝ) * α := calc (1 : ℝ) = (1 / α) * α := (one_div_mul_cancel hα.ne').symm
    _ ≤ (k : ℝ) * α := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hα.le
  let m : ℕ := Nat.ceil (max C 0) + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_gt : C < (m : ℝ) := (le_max_left C 0).trans_lt (Nat.lt_floor_add_one _ |>.trans_le <| by
    exact_mod_cast Nat.add_le_add_right (Nat.floor_le_ceil (max C 0)) 1)
  refine ⟨m ^ k, Nat.one_le_pow k m hm1, hm_gt.trans_le ?_⟩
  calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (m : ℝ) ^ ((k : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hm_real hk_mul
    _ = ((m : ℝ) ^ (k : ℝ)) ^ α := Real.rpow_mul (Nat.cast_nonneg m) (k : ℝ) α
    _ = ((m ^ k : ℕ) : ℝ) ^ α := by rw [Real.rpow_natCast, Nat.cast_pow]

private lemma finite_vertexMetricBall_loc (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ) (x : V) :
    (G.vertexMetricBall r x).Finite := by
  convert G.finite_edist_le x r using 1; ext y; simp [mem_vertexMetricBall, G.edist_comm]

private lemma ball_contain_via_sphere {G : SimpleGraph V} [G.LocallyFinite] {x₀ : V} {R₀ rStar : ℕ}
    {F₀ : Set V} (hF₀_ball : F₀ ⊆ G.vertexMetricBall R₀ x₀) (hr : R₀ < rStar)
    {S : Finset V} (hS : (S : Set V) = {y : V | G.edist y x₀ = rStar})
    {f : ℕ → ℕ} (hf_sum : S.card ≤ ∑ n ∈ Finset.Icc 1 (rStar - R₀), f n) :
    ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite := by
  classical
  let m : ℕ := rStar - R₀
  let s : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, f i
  let e : ↥S ≃ Fin S.card := S.equivFin
  let W : ℕ → Finset V := fun k ↦ if 1 ≤ k ∧ k ≤ m then
    ((Finset.univ : Finset (Fin S.card)).filter
      (fun i ↦ s (k - 1) ≤ i.val ∧ i.val < s k)).image (fun i ↦ (e.symm i).1) else ∅
  have hW_sub : ∀ k : ℕ, (W k : Set V) ⊆ (S : Set V) := fun k y hy ↦ by
    dsimp only [W] at hy; split_ifs at hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (e.symm i).2
    · simp at hy
  have hW_card : ∀ k : ℕ, 1 ≤ k → (W k).card ≤ f k := fun k hk ↦ by
    dsimp only [W]; split_ifs
    · refine Finset.card_image_le.trans ?_
      let I := (Finset.univ : Finset (Fin S.card)).filter (fun i ↦ s (k - 1) ≤ i.val ∧ i.val < s k)
      have hinj : Set.InjOn Fin.val (I : Set (Fin S.card)) := fun _ _ _ _ h ↦ Fin.ext h
      have himg : I.image Fin.val ⊆ Finset.Ico (s (k - 1)) (s k) := fun a ha ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr hi.2
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card himg).trans ?_
      rw [Nat.card_Ico]
      have hs_eq : s k = s (k - 1) + f k := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [s, Nat.add_sub_cancel]
        rw [show Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), add_comm]
      omega
    · simp
  have hS_cov : (S : Set V) ⊆ fireProtected W m := fun y hy ↦ by
    let i := e ⟨y, hy⟩
    have hex : ∃ k : ℕ, i.val < s k := ⟨m, lt_of_lt_of_le i.isLt hf_sum⟩
    let k : ℕ := Nat.find hex
    have hk_lt : i.val < s k := Nat.find_spec hex
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hsk : s k = 0 := by simp [s, hk0]
      omega
    have hkm : k ≤ m := Nat.find_min' hex (lt_of_lt_of_le i.isLt hf_sum)
    have hk_prev : s (k - 1) ≤ i.val := by
      by_contra hlt; exact Nat.find_min hex (by omega : k - 1 < k) (by omega)
    refine mem_fireProtected_iff.mpr ⟨k, hk1, hkm, ?_⟩
    simp only [W, hk1, hkm, and_self, ↓reduceIte, Finset.mem_image]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk_prev, hk_lt⟩, by simp [i]⟩
  have hW_disj : ∀ k : ℕ, 1 ≤ k → Disjoint (W k : Set V) (fireBurnt G W F₀ (k - 1)) := by
    intro k hk; by_cases hkm : k ≤ m
    · rw [Set.disjoint_left]; intro y hyW hyB
      have hyS : G.edist y x₀ = rStar := by simpa [hS] using hW_sub k hyW
      have hy_le :=
        mem_vertexMetricBall.mp (fireBurnt_subset_vertexMetricBall G W hF₀_ball (k - 1) hyB)
      rw [hyS, ENat.natCast_le_natCast] at hy_le; omega
    · simp [show W k = ∅ by simp [W, hkm]]
  have hburnt_sub : ∀ k : ℕ, fireBurnt G W F₀ k ⊆ G.vertexMetricBall (rStar - 1) x₀ := fun k ↦ by
    induction k with
    | zero =>
      rw [fireBurnt_zero]
      exact fun y hy ↦ (mem_vertexMetricBall.mp (hF₀_ball hy)).trans (Nat.cast_le.mpr (by omega))
    | succ k ih =>
      intro z hz; rw [fireBurnt_succ] at hz
      rcases hz with hzk | ⟨hbd, hzp⟩
      · exact ih hzk
      · by_cases hkm : k + 1 < m
        · exact (mem_vertexMetricBall.mp (fireBurnt_subset_vertexMetricBall G W hF₀_ball (k + 1)
            (by rw [fireBurnt_succ]; exact Or.inr ⟨hbd, hzp⟩))).trans (Nat.cast_le.mpr (by omega))
        · obtain ⟨_, y, hy, hyz⟩ := mem_outerVertexBoundary_iff.mp hbd
          have hz_le : G.edist z x₀ ≤ (rStar : ℕ∞) := by
            calc G.edist z x₀ ≤ G.edist z y + G.edist y x₀ := G.edist_triangle
              _ ≤ 1 + ((rStar - 1 : ℕ) : ℕ∞) :=
                add_le_add (edist_eq_one_iff_adj.mpr hyz.symm).le (mem_vertexMetricBall.mp (ih hy))
              _ = (rStar : ℕ∞) := by
                rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
          rw [mem_vertexMetricBall]
          rcases lt_or_eq_of_le hz_le with hlt | heq
          · generalize G.edist z x₀ = e at hlt ⊢
            cases e with
            | top => simp at hlt
            | coe d => simp only [ENat.natCast_lt_natCast, ENat.natCast_le_natCast] at hlt ⊢; omega
          · exfalso; exact hzp (fireProtected_mono W (by omega : m ≤ k + 1)
              (hS_cov (by simpa [hS] using heq)))
  exact ⟨W, isAllowedStrategy_iff.mpr ⟨hW_card, hW_disj⟩,
    (finite_vertexMetricBall_loc G (rStar - 1) x₀).subset fun z hz ↦ by
      obtain ⟨k, hk⟩ := mem_fireTotalBurnt_iff.mp hz; exact hburnt_sub k hk⟩

private lemma exists_sphere_lt_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ}
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d)
    {F₀ : Set V} (hF₀ : F₀.Finite) :
    ∃ (R₀ N rStar : ℕ) (S : Finset V),
      F₀ ⊆ G.vertexMetricBall R₀ x₀ ∧ N = 2 * R₀ + 2 ∧ N ≤ rStar ∧ rStar ≤ 2 * N ∧
      (S : Set V) = {y : V | G.edist y x₀ = rStar} ∧
      ((S.card : ℝ) < C * (2 : ℝ) ^ d * (N : ℝ) ^ (d - 1)) ∧ 1 ≤ C := by
  classical
  let R₀ : ℕ := hF₀.toFinset.sup fun y ↦ G.dist y x₀
  have hF₀_ball : F₀ ⊆ G.vertexMetricBall R₀ x₀ := fun y hy ↦ by
    rw [mem_vertexMetricBall, ← (hconn y x₀).coe_dist_eq_edist, ENat.natCast_le_natCast]
    exact Finset.le_sup (f := fun z ↦ G.dist z x₀) (hF₀.mem_toFinset.mpr hy)
  let N : ℕ := 2 * R₀ + 2
  let S_fn : ℕ → Finset V := fun r ↦
    ((finite_vertexMetricBall_loc G r x₀).subset
      (show {y : V | G.edist y x₀ = r} ⊆ G.vertexMetricBall r x₀ from
        fun _ hy ↦ mem_vertexMetricBall.mpr hy.le)).toFinset
  have hS_coe : ∀ r : ℕ, (S_fn r : Set V) = {y : V | G.edist y x₀ = r} := fun r ↦ by simp [S_fn]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc N (2 * N) : Set ℕ) S_fn := by
    intro r₁ _ r₂ _ hne; change Disjoint (S_fn r₁) (S_fn r₂); rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h1 : G.edist y x₀ = r₁ := by simpa [S_fn] using hy₁
    have h2 : G.edist y x₀ = r₂ := by simpa [S_fn] using hy₂
    exact hne (Nat.cast_injective (h1.symm.trans h2))
  have hsub_ball : ((Finset.Icc N (2 * N)).biUnion S_fn : Set V) ⊆
      G.vertexMetricBall (2 * N) x₀ := fun y hy ↦ by
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_Icc, Set.mem_iUnion,
      exists_prop] at hy
    obtain ⟨r, ⟨_, hr2⟩, hyr⟩ := hy
    exact mem_vertexMetricBall.mpr ((by simpa [S_fn] using hyr : G.edist y x₀ = r) ▸
      Nat.cast_le.mpr hr2)
  have hsum_le : ∑ r ∈ Finset.Icc N (2 * N), (S_fn r).card ≤ ballGrowth G x₀ (2 * N) := by
    rw [← Finset.card_biUnion hdisj, ballGrowth_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub_ball (finite_vertexMetricBall_loc G (2 * N) x₀)
  have hex_r : ∃ r ∈ Finset.Icc N (2 * N),
      (N + 1) * (S_fn r).card ≤ ballGrowth G x₀ (2 * N) := by
    by_contra! hall
    have hcard_Icc : (Finset.Icc N (2 * N)).card = N + 1 := by rw [Nat.card_Icc]; omega
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ hall
    rw [Finset.sum_const, hcard_Icc, smul_eq_mul, ← Finset.mul_sum] at hlt
    have hle := Nat.mul_le_mul_left (N + 1) hsum_le; omega
  obtain ⟨rStar, hrStar_mem, hrStar_le⟩ := hex_r
  have hrStar_bounds := Finset.mem_Icc.mp hrStar_mem
  have hC1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ (ballGrowth G x₀ 1 : ℝ) := by exact_mod_cast one_le_ballGrowth G x₀ 1
    have h2 := hgrowth 1 le_rfl; simp only [Nat.cast_one, Real.one_rpow, mul_one] at h2
    exact h1.trans h2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul_le : ((S_fn rStar).card : ℝ) * ((N : ℝ) + 1) ≤ C * ((2 * N : ℕ) : ℝ) ^ d := by
    have h1 : (((N + 1) * (S_fn rStar).card : ℕ) : ℝ) ≤ (ballGrowth G x₀ (2 * N) : ℝ) :=
      by exact_mod_cast hrStar_le
    have h2 := hgrowth (2 * N) (by omega); push_cast at h1; linarith
  have hpow_eq : ((2 * N : ℕ) : ℝ) ^ d = (2 : ℝ) ^ d * ((N : ℝ) ^ (d - 1) * (N : ℝ)) := by
    push_cast; rw [Real.mul_rpow (by positivity) hN_pos.le, mul_comm ((N : ℝ) ^ (d - 1)),
      mul_rpow_sub_one hN_pos d]
  have hlt_mul : ((S_fn rStar).card : ℝ) * ((N : ℝ) + 1) <
      (C * (2 : ℝ) ^ d * (N : ℝ) ^ (d - 1)) * ((N : ℝ) + 1) := by
    calc ((S_fn rStar).card : ℝ) * ((N : ℝ) + 1) ≤ C * ((2 * N : ℕ) : ℝ) ^ d := hmul_le
      _ = (C * (2 : ℝ) ^ d * (N : ℝ) ^ (d - 1)) * (N : ℝ) := by rw [hpow_eq]; ring
      _ < (C * (2 : ℝ) ^ d * (N : ℝ) ^ (d - 1)) * ((N : ℝ) + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one (N : ℝ)) (by positivity)
  exact ⟨R₀, N, rStar, S_fn rStar, hF₀_ball, rfl, hrStar_bounds.1, hrStar_bounds.2,
    hS_coe rStar, lt_of_mul_lt_mul_right hlt_mul (by linarith), hC1⟩

/-- **Dyer–Martínez-Pedroza–Thorne containment bound (`d ≥ 2`)**: if a connected locally finite
graph `G` has ball growth `ballGrowth G x₀ n ≤ C * n ^ d` (`2 ≤ d`) for all `n ≥ 1`, then `G`
satisfies `{n ↦ Nat.floor (K * n ^ (d - 2))}`-fire containment for
`K = max 2 (C * 2 ^ (3 * d - 1))`. -/
theorem hasFireContainment_floor_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ} (hd : 2 ≤ d)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) :
    HasFireContainment G
      (fun n ↦ Nat.floor (max 2 (C * (2 : ℝ) ^ (3 * d - 1)) * (n : ℝ) ^ (d - 2))) := by
  let K : ℝ := max 2 (C * (2 : ℝ) ^ (3 * d - 1))
  refine hasFireContainment_iff.mpr fun F₀ hF₀ ↦ ?_
  obtain ⟨R₀, N, rStar, S, hF₀_ball, hN_eq, hNr, _, hS_coe, hcard_lt, _⟩ :=
    exists_sphere_lt_of_ballGrowth_le hconn hgrowth hF₀
  let m : ℕ := rStar - R₀; let a : ℕ := (m + 1) / 2
  have ha1 : 1 ≤ a := by omega
  let I : Finset ℕ := Finset.Icc a m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4_card : (N : ℝ) / 4 ≤ (I.card : ℝ) := by
    have hcard_I : I.card = m + 1 - a := by rw [Nat.card_Icc]
    have h4r : (N : ℝ) ≤ 4 * (I.card : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * I.card)
    linarith
  have hterm : ∀ n ∈ I, (1 / 2 : ℝ) * K * ((N : ℝ) / 4) ^ (d - 2) ≤
      (Nat.floor (K * (n : ℝ) ^ (d - 2)) : ℝ) := fun n hn ↦ by
    have h1n : 1 ≤ n := ha1.trans (Finset.mem_Icc.mp hn).1
    have hN4_le : (N : ℝ) / 4 ≤ (n : ℝ) := by
      have : (N : ℝ) ≤ 4 * (n : ℝ) :=
        by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : N ≤ 4 * n)
      linarith
    have hKn2 : 2 ≤ K * (n : ℝ) ^ (d - 2) := by
      have hK2 : (2 : ℝ) ≤ K := le_max_left _ _
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (d - 2) :=
        Real.one_le_rpow (by exact_mod_cast h1n) (by linarith)
      nlinarith
    have hrpow_mono : ((N : ℝ) / 4) ^ (d - 2) ≤ (n : ℝ) ^ (d - 2) :=
      Real.rpow_le_rpow (by positivity) hN4_le (by linarith)
    calc (1 / 2 : ℝ) * K * ((N : ℝ) / 4) ^ (d - 2)
        ≤ (1 / 2 : ℝ) * K * (n : ℝ) ^ (d - 2) := by gcongr
      _ ≤ (Nat.floor (K * (n : ℝ) ^ (d - 2)) : ℝ) := by
          have hlt := Nat.sub_one_lt_floor (K * (n : ℝ) ^ (d - 2)); linarith
  have hN4_pos : 0 < (N : ℝ) / 4 := by positivity
  have hpow_comb : ((N : ℝ) / 4) * ((N : ℝ) / 4) ^ (d - 2) =
      (N : ℝ) ^ (d - 1) / (2 : ℝ) ^ (2 * d - 2) := by
    rw [show d - 2 = (d - 1) - 1 by ring, mul_rpow_sub_one hN4_pos (d - 1),
      Real.div_rpow hN_pos.le (by positivity : (0 : ℝ) ≤ 4)]
    congr 1; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    ring_nf
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2_mul : 2 * (2 : ℝ) ^ (2 * d - 2) = (2 : ℝ) ^ (2 * d - 1) := by
    rw [show (2 : ℝ) ^ (2 * d - 2) = (2 : ℝ) ^ ((2 * d - 1) - 1) by ring_nf,
      mul_rpow_sub_one h2pos (2 * d - 1)]
  have h2_split : (2 : ℝ) ^ (3 * d - 1) = (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 1) := by
    rw [← Real.rpow_add h2pos]; ring_nf
  have hK_ge : C * (2 : ℝ) ^ (3 * d - 1) ≤ K := le_max_right _ _
  have hsum_real : (S.card : ℝ) <
      ((∑ n ∈ Finset.Icc 1 m, Nat.floor (K * (n : ℝ) ^ (d - 2)) : ℕ) : ℝ) := by
    calc (S.card : ℝ) < C * (2 : ℝ) ^ d * (N : ℝ) ^ (d - 1) := hcard_lt
      _ = (C * (2 : ℝ) ^ (3 * d - 1)) * ((N : ℝ) ^ (d - 1) / (2 : ℝ) ^ (2 * d - 1)) := by
          rw [h2_split]; field_simp
      _ ≤ K * ((N : ℝ) ^ (d - 1) / (2 : ℝ) ^ (2 * d - 1)) := by gcongr
      _ = ((N : ℝ) / 4) * ((1 / 2 : ℝ) * K * ((N : ℝ) / 4) ^ (d - 2)) := by
          rw [← h2_mul, show (N : ℝ) ^ (d - 1) / (2 * (2 : ℝ) ^ (2 * d - 2)) =
            (1 / 2 : ℝ) * (((N : ℝ) / 4) * ((N : ℝ) / 4) ^ (d - 2)) by rw [hpow_comb]; ring]
          ring
      _ ≤ (I.card : ℝ) * ((1 / 2 : ℝ) * K * ((N : ℝ) / 4) ^ (d - 2)) := by gcongr
      _ ≤ ∑ n ∈ I, (Nat.floor (K * (n : ℝ) ^ (d - 2)) : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
      _ ≤ ((∑ n ∈ Finset.Icc 1 m, Nat.floor (K * (n : ℝ) ^ (d - 2)) : ℕ) : ℝ) := by
          exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left ha1)
            fun _ _ _ ↦ Nat.zero_le _
  exact ball_contain_via_sphere hF₀_ball (by omega) hS_coe
    (Nat.le_of_lt (by exact_mod_cast hsum_real))

/-- **Dyer–Martínez-Pedroza–Thorne polynomial containment (`d ≥ 2`)**: if a connected locally
finite graph `G` satisfies `ballGrowth G x₀ n ≤ C * n ^ d` (`2 ≤ d`) for all `n ≥ 1`, then
`HasPolynomialContainment G (d - 2)`. -/
theorem hasPolynomialContainment_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ} (hd : 2 ≤ d)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) :
    HasPolynomialContainment G (d - 2) :=
  hasPolynomialContainment_iff.mpr ⟨max 2 (C * (2 : ℝ) ^ (3 * d - 1)),
    by positivity, (hasFireContainmentReal_natCast_iff.mpr
      (hasFireContainment_floor_of_ballGrowth_le hconn hd hgrowth)).mono fun _ _ ↦
      Nat.floor_le (by positivity)⟩

/-- **One-step containment under linear ball growth (`d = 1`)**: if a connected locally finite
graph `G` satisfies `ballGrowth G x₀ n ≤ C * n` for all `n ≥ 1`, then `G` admits one-step fire
containment with budget `n ↦ if n = 1 then Nat.floor (2 * C) else 0`. -/
theorem hasFireContainment_one_step_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C : ℝ}
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ)) :
    HasFireContainment G (fun n ↦ if n = 1 then Nat.floor (2 * C) else 0) := by
  have hgrowth1 : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ (1 : ℝ) :=
    fun n hn ↦ by simpa only [Real.rpow_one] using hgrowth n hn
  refine hasFireContainment_iff.mpr fun F₀ hF₀ ↦ ?_
  obtain ⟨R₀, _, rStar, S, hF₀_ball, _, _, _, hS_coe, hcard_lt, _⟩ :=
    exists_sphere_lt_of_ballGrowth_le hconn hgrowth1 hF₀
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at hcard_lt
  have hsum : S.card ≤ ∑ n ∈ Finset.Icc 1 (rStar - R₀),
      (if n = 1 then Nat.floor (2 * C) else 0) := by
    calc S.card ≤ Nat.floor (2 * C) :=
          Nat.le_floor (by rw [mul_comm C 2] at hcard_lt; exact hcard_lt.le)
      _ = ∑ n ∈ Finset.Icc (1 : ℕ) 1, (if n = 1 then Nat.floor (2 * C) else 0) := by simp
      _ ≤ ∑ n ∈ Finset.Icc 1 (rStar - R₀), (if n = 1 then Nat.floor (2 * C) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun _ _ _ ↦ Nat.zero_le _
  exact ball_contain_via_sphere hF₀_ball (by omega) hS_coe hsum

/-- Polynomial containment of degree `-1` under linear ball growth `ballGrowth G x₀ n ≤ C * n`. -/
theorem hasPolynomialContainment_neg_one_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ)) :
    HasPolynomialContainment G (-1) := by
  refine hasPolynomialContainment_iff.mpr ⟨2 * C, by linarith,
    (hasFireContainmentReal_natCast_iff.mpr
      (hasFireContainment_one_step_of_ballGrowth_le hconn hgrowth)).mono fun n _ ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1; simpa using Nat.floor_le (by linarith : 0 ≤ 2 * C)
  · simp only [hn1, ↓reduceIte, Nat.cast_zero]; positivity

/-- Every graph with `(Set.univ : Set V).Finite` satisfies `{0}`-fire containment. -/
theorem hasFireContainment_zero_of_finite (G : SimpleGraph V) (hfin : (Set.univ : Set V).Finite) :
    HasFireContainment G (fun _ ↦ 0) :=
  hasFireContainment_iff.mpr fun _ _ ↦
    ⟨fun _ ↦ ∅, isAllowedStrategy_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩,
      hfin.subset (Set.subset_univ _)⟩

/-- **Sublinear ball growth forces finiteness (`d < 1`)**: if a connected locally finite graph
`G` satisfies `ballGrowth G x₀ n ≤ C * n ^ d` with `d < 1`, then `V` is finite. -/
theorem finite_of_ballGrowth_le_sublinear {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ} (hd1 : d < 1)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) :
    (Set.univ : Set V).Finite := by
  by_contra hinf
  obtain ⟨n, hn1, hCn⟩ := exists_nat_lt_rpow (sub_pos.mpr hd1) C
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : C * (n : ℝ) ^ d < (n : ℝ) ^ (1 - d) * (n : ℝ) ^ d :=
    mul_lt_mul_of_pos_right hCn (Real.rpow_pos_of_pos hn_pos d)
  have hrpow : (n : ℝ) ^ (1 - d) * (n : ℝ) ^ d = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hadd : (n : ℝ) + 1 ≤ (ballGrowth G x₀ n : ℝ) := by
    exact_mod_cast @add_one_le_ballGrowth V (Set.infinite_univ_iff.mp hinf) G _ hconn x₀ n
  have hgr := hgrowth n hn1; linarith

/-- Sublinear ball growth (`d < 1`) yields `{0}`-fire containment. -/
theorem hasFireContainment_zero_of_ballGrowth_le_sublinear {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ} (hd1 : d < 1)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) :
    HasFireContainment G (fun _ ↦ 0) :=
  hasFireContainment_zero_of_finite G (finite_of_ballGrowth_le_sublinear hconn hd1 hgrowth)

/-- **Dyer–Martínez-Pedroza–Thorne ceiling containment (`d : ℝ`)**: if a connected locally finite
graph `G` satisfies `ballGrowth G x₀ n ≤ C * n ^ d` for all `n ≥ 1`, then there exists `K > 0`
such that `G` satisfies `{n ↦ Nat.ceil (K * n ^ (d - 2))}`-fire containment. -/
theorem hasFireContainment_ceil_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ}
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) :
    ∃ K : ℝ, 0 < K ∧ HasFireContainment G (fun n ↦ Nat.ceil (K * (n : ℝ) ^ (d - 2))) := by
  by_cases hd2 : 2 ≤ d
  · exact ⟨max 2 (C * (2 : ℝ) ^ (3 * d - 1)), by positivity,
      (hasFireContainment_floor_of_ballGrowth_le hconn hd2 hgrowth).mono fun _ _ ↦
        Nat.floor_le_ceil _⟩
  · push Not at hd2
    by_cases hd1 : d < 1
    · exact ⟨1, zero_lt_one, (hasFireContainment_zero_of_ballGrowth_le_sublinear hconn hd1
        hgrowth).mono fun _ _ ↦ Nat.zero_le _⟩
    · push Not at hd1
      let N₀ : ℕ := Nat.ceil ((C * (2 : ℝ) ^ (d + 1)) ^ (1 / (2 - d)))
      let K : ℝ := max 1 (C * (2 : ℝ) ^ d * (max N₀ 1 : ℝ) ^ (d - 1))
      refine ⟨K, by positivity, hasFireContainment_iff.mpr fun F₀ hF₀ ↦ ?_⟩
      obtain ⟨R₀, N, rStar, S, hF₀_ball, hN_eq, hNr, _, hS_coe, hcard_lt, hC1⟩ :=
        exists_sphere_lt_of_ballGrowth_le hconn hgrowth hF₀
      let m : ℕ := rStar - R₀
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hm1 : 1 ≤ m := by omega
      have hsum : S.card ≤ ∑ n ∈ Finset.Icc 1 m, Nat.ceil (K * (n : ℝ) ^ (d - 2)) := by
        by_cases hN_small : N ≤ max N₀ 1
        · have hS_lt_K : (S.card : ℝ) < K := by
            have hpow_le : (N : ℝ) ^ (d - 1) ≤ (max N₀ 1 : ℝ) ^ (d - 1) :=
              Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_small) (sub_nonneg.mpr hd1)
            calc (S.card : ℝ) < C * (2 : ℝ) ^ d * (N : ℝ) ^ (d - 1) := hcard_lt
              _ ≤ C * (2 : ℝ) ^ d * (max N₀ 1 : ℝ) ^ (d - 1) := by gcongr
              _ ≤ K := le_max_right _ _
          have hS_le_ceil1 : S.card ≤ Nat.ceil (K * ((1 : ℕ) : ℝ) ^ (d - 2)) := by
            rw [Nat.cast_one, Real.one_rpow, mul_one]
            exact Nat.le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hS_lt_K))
          calc S.card ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 1, Nat.ceil (K * (n : ℝ) ^ (d - 2)) := by
                simpa using hS_le_ceil1
            _ ≤ ∑ n ∈ Finset.Icc 1 m, Nat.ceil (K * (n : ℝ) ^ (d - 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm1)
                fun _ _ _ ↦ Nat.zero_le _
        · push Not at hN_small
          have h2d_pos : 0 < 2 - d := sub_pos.mpr hd2
          have hbase_nn : 0 ≤ C * (2 : ℝ) ^ (d + 1) := by positivity
          have hpow_ge : C * (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (2 - d) := by
            calc C * (2 : ℝ) ^ (d + 1)
                = ((C * (2 : ℝ) ^ (d + 1)) ^ (1 / (2 - d))) ^ (2 - d) := by
                  rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel h2d_pos.ne', Real.rpow_one]
              _ ≤ (N : ℝ) ^ (2 - d) := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
                  ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left N₀ 1).trans hN_small.le))
                  h2d_pos.le
          have hmul := mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_pos_of_pos hN_pos (d - 1)).le
          rw [← Real.rpow_add hN_pos, show (2 - d) + (d - 1) = 1 by ring, Real.rpow_one,
            show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by
              rw [Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_one]; ring] at hmul
          have hm_gt : (N : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : N < 2 * m)
          have hS_lt_m : (S.card : ℝ) < (m : ℝ) :=
            (hcard_lt.trans_le (by linarith)).trans (by linarith : (N : ℝ) / 2 < (m : ℝ))
          calc S.card ≤ m := Nat.le_of_lt (by exact_mod_cast hS_lt_m)
            _ = ∑ _n ∈ Finset.Icc 1 m, 1 := by simp [Nat.card_Icc]
            _ ≤ ∑ n ∈ Finset.Icc 1 m, Nat.ceil (K * (n : ℝ) ^ (d - 2)) :=
              Finset.sum_le_sum fun n hn ↦ by
                have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                have hK0 : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
                exact Nat.lt_ceil.mpr
                  (by rw [Nat.cast_zero]; exact mul_pos hK0 (Real.rpow_pos_of_pos hn1 _))
      exact ball_contain_via_sphere hF₀_ball (by omega) hS_coe hsum

/-- **Global polynomial containment degree bound**: if a connected locally finite graph `G`
satisfies `ballGrowth G x₀ n ≤ C * n ^ d` for all `n ≥ 1`, then
`HasPolynomialContainment G (max (d - 2) 0)`. -/
theorem hasPolynomialContainment_max_of_ballGrowth_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {x₀ : V} {C d : ℝ}
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) :
    HasPolynomialContainment G (max (d - 2) 0) := by
  by_cases hd2 : 2 ≤ d
  · rw [max_eq_left (sub_nonneg.mpr hd2)]
    exact hasPolynomialContainment_of_ballGrowth_le hconn hd2 hgrowth
  · push Not at hd2
    rw [max_eq_right (by linarith : d - 2 ≤ 0)]
    obtain ⟨K, hK_pos, hceil⟩ := hasFireContainment_ceil_of_ballGrowth_le hconn hgrowth
    refine hasPolynomialContainment_iff.mpr ⟨(Nat.ceil K : ℝ), Nat.cast_nonneg _, ?_⟩
    refine (hasFireContainmentReal_natCast_iff.mpr hceil).mono fun n hn ↦ ?_
    have hle_K : K * (n : ℝ) ^ (d - 2) ≤ K := mul_le_of_le_one_right hK_pos.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith))
    simpa only [Real.rpow_zero, mul_one] using (Nat.cast_le (α := ℝ)).mpr (Nat.ceil_mono hle_K)

section CeilingSharpness

private noncomputable def layerSize (d : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (((k + 1 : ℕ) : ℝ) ^ (d - 1)) + 1

private lemma one_le_layerSize (d : ℝ) (k : ℕ) : 1 ≤ layerSize d k := Nat.le_add_left 1 _

private lemma layerSize_mono {d : ℝ} (hd1 : 1 < d) : Monotone (layerSize d) := fun _ _ hab ↦ by
  simp only [layerSize, Nat.add_le_add_iff_right]
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hab 1) (by linarith))

private def layerCliqueGraph (d : ℝ) : SimpleGraph (Σ k : ℕ, Fin (layerSize d k)) where
  Adj u v := (u.1 = v.1 ∧ u.2.val ≠ v.2.val) ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨by rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ (⟨rfl, hne⟩ | h1 | h2) <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro ⟨k, i⟩ (⟨_, hne⟩ | h1 | h2) <;> omega⟩

private instance instInfiniteLayerCliqueGraph (d : ℝ) :
    Infinite (Σ k : ℕ, Fin (layerSize d k)) :=
  Infinite.of_injective (fun k ↦ ⟨k, ⟨0, one_le_layerSize d k⟩⟩) fun _ _ h ↦
    congrArg Sigma.fst h

private noncomputable instance instLocallyFiniteLayerCliqueGraph (d : ℝ) :
    (layerCliqueGraph d).LocallyFinite := fun v ↦ by
  classical
  let B : Finset (Σ k : ℕ, Fin (layerSize d k)) :=
    (Finset.Iic (v.1 + 1)).sigma fun _ ↦ Finset.univ
  refine Fintype.ofFinset (B.filter fun w ↦ (layerCliqueGraph d).Adj v w) fun w ↦ ?_
  simp only [B, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_univ, and_true,
    mem_neighborSet, and_iff_right_iff_imp]
  rintro (⟨h, _⟩ | h | h) <;> omega

private lemma connected_layerCliqueGraph (d : ℝ) : (layerCliqueGraph d).Connected := by
  have hreach_zero : ∀ u : Σ k : ℕ, Fin (layerSize d k),
      (layerCliqueGraph d).Reachable ⟨0, ⟨0, one_le_layerSize d 0⟩⟩ u := by
    rintro ⟨k, i⟩; induction k with
    | zero =>
      by_cases hi : i.val = 0
      · obtain rfl : i = ⟨0, one_le_layerSize d 0⟩ := Fin.ext hi; exact Reachable.refl _
      · exact Adj.reachable (Or.inl ⟨rfl, fun h ↦ hi h.symm⟩)
    | succ k ih =>
      exact (ih ⟨0, one_le_layerSize d k⟩).trans
        (Adj.reachable (Or.inr (Or.inl rfl) :
          (layerCliqueGraph d).Adj ⟨k, ⟨0, one_le_layerSize d k⟩⟩ ⟨k + 1, i⟩))
  exact Connected.mk fun u v ↦ (hreach_zero u).symm.trans (hreach_zero v)

private lemma walk_fst_diff_le_length {d : ℝ} {u v : Σ k : ℕ, Fin (layerSize d k)}
    (p : (layerCliqueGraph d).Walk u v) : u.1 ≤ v.1 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [Walk.length_cons]
    rcases hab with ⟨h1, _⟩ | h1 | h1 <;> omega

private lemma vertexMetricBall_layerCliqueGraph {d : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (layerCliqueGraph d).vertexMetricBall n ⟨0, ⟨0, one_le_layerSize d 0⟩⟩ =
      {v : Σ k : ℕ, Fin (layerSize d k) | v.1 ≤ n} := by
  ext ⟨k, i⟩; simp only [mem_vertexMetricBall, Set.mem_ofPred_eq]; constructor
  · intro hed
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hed)
    exact (walk_fst_diff_le_length p).trans
      (by simpa using (Nat.cast_le.mp (hp.symm ▸ hed) : p.length ≤ n))
  · intro hk; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · by_cases hi : i.val = 0
      · obtain rfl : i = ⟨0, one_le_layerSize d 0⟩ := Fin.ext hi; simp
      · exact (edist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, hi⟩)).le.trans (Nat.cast_le.mpr hn)
    · have hex : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin (layerSize d m),
          ∃ q : (layerCliqueGraph d).Walk ⟨0, ⟨0, one_le_layerSize d 0⟩⟩ ⟨m, j⟩,
            q.length = m := by
        intro m hm; induction m with
        | zero => omega
        | succ m ihm =>
          intro j; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · exact ⟨Walk.cons (Or.inr (Or.inl rfl)) .nil, rfl⟩
          · obtain ⟨q, hq⟩ := ihm hm_pos ⟨0, one_le_layerSize d m⟩
            have hadj : (layerCliqueGraph d).Adj ⟨m, ⟨0, one_le_layerSize d m⟩⟩ ⟨m + 1, j⟩ :=
              Or.inr (Or.inl rfl)
            exact ⟨q.concat hadj, by simp only [Walk.length_concat, hq]⟩
      obtain ⟨q, hq⟩ := hex k hk_pos i; rw [edist_comm]
      exact q.edist_le.trans (Nat.cast_le.mpr (hq.symm ▸ hk))

/-- **Sharpness of ceiling rounding (`1 < d < 2`)**: for every `1 < d < 2`, there exists an
infinite connected locally finite graph `G` with `ballGrowth G x₀ n ≤ C * n ^ d` for all `n ≥ 1`
that fails `HasPolynomialContainment G (d - 2)`. -/
theorem exists_ballGrowth_le_not_hasPolynomialContainment_floor {d : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) :
    ∃ (V : Type) (G : SimpleGraph V),
      Infinite V ∧ Nonempty G.LocallyFinite ∧ G.Connected ∧
        ∃ (x₀ : V) (C : ℝ), 0 ≤ C ∧
          (∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) ∧
          ¬ HasPolynomialContainment G (d - 2) := by
  classical
  let V := Σ k : ℕ, Fin (layerSize d k); let G := layerCliqueGraph d
  let x₀ : V := ⟨0, ⟨0, one_le_layerSize d 0⟩⟩
  let C : ℝ := 2 * ((2 : ℝ) ^ (d - 1) + 1)
  refine ⟨V, G, inferInstance, ⟨inferInstance⟩, connected_layerCliqueGraph d, x₀, C,
    by positivity, ?_, ?_⟩
  · intro n hn
    have hball_eq : G.vertexMetricBall n x₀ =
        (((Finset.range (n + 1)).sigma fun _ ↦ Finset.univ : Finset V) : Set V) := by
      rw [vertexMetricBall_layerCliqueGraph hn]; ext ⟨k, i⟩; simp
    rw [ballGrowth_def, hball_eq, Set.ncard_coe_finset, Finset.card_sigma]
    simp only [Finset.card_fin]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (layerSize d k : ℝ) ≤ ((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfloor_le : (Nat.floor (((k + 1 : ℕ) : ℝ) ^ (d - 1)) : ℝ) ≤
          (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) :=
        (Nat.floor_le (by positivity)).trans <|
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * n))
            (by linarith)).trans_eq (Real.mul_rpow (by positivity) hn_pos.le)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (d - 1) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
      dsimp only [layerSize]; rw [Nat.cast_add, Nat.cast_one]
      calc (Nat.floor (((k + 1 : ℕ) : ℝ) ^ (d - 1)) : ℝ) + 1
          ≤ (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) + (n : ℝ) ^ (d - 1) :=
            add_le_add hfloor_le h1_le
        _ = ((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1) := by ring
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) :=
      by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    calc ((∑ k ∈ Finset.range (n + 1), layerSize d k : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (n + 1), (layerSize d k : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1)) :=
          Finset.sum_le_sum hterm
      _ = ((n + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1)) := by
          simp [Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1)) := by gcongr
      _ = C * (n : ℝ) ^ d := by
          dsimp [C]; rw [mul_assoc 2, ← mul_rpow_sub_one hn_pos d]; ring
  · intro hpoly; obtain ⟨K, _, hcont⟩ := hasPolynomialContainment_iff.mp hpoly
    have h2d : 0 < 2 - d := sub_pos.mpr hd2
    obtain ⟨N₀, hN₀_1, hN₀_gt⟩ := exists_nat_lt_rpow h2d K
    let M : ℕ := ∑ k ∈ Finset.Icc 1 N₀, Nat.floor (K * (k : ℝ) ^ (d - 2))
    obtain ⟨R₀, hR₀_1, hR₀_gt⟩ := exists_nat_lt_rpow (sub_pos.mpr hd1) (M : ℝ)
    have hM_lt_layer : ∀ r : ℕ, R₀ ≤ r → M < layerSize d r := fun r hr ↦ by
      have hlt_floor : (M : ℝ) < (Nat.floor ((R₀ : ℝ) ^ (d - 1)) : ℝ) + 1 :=
        hR₀_gt.trans (Nat.lt_floor_add_one _)
      have hr1 : (R₀ : ℝ) ^ (d - 1) ≤ ((R₀ + 1 : ℕ) : ℝ) ^ (d - 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ R₀) (by linarith)
      exact ((by exact_mod_cast hlt_floor : M < Nat.floor ((R₀ : ℝ) ^ (d - 1)) + 1).trans_le
        (Nat.add_le_add_right (Nat.floor_mono hr1) 1)).trans_le (layerSize_mono hd1 hr)
    let F₀ : Set V := G.vertexMetricBall R₀ x₀
    obtain ⟨W, hW, hfin⟩ :=
      hasFireContainmentReal_iff.mp hcont F₀ (finite_vertexMetricBall_loc G R₀ x₀)
    have hW_zero : ∀ n : ℕ, N₀ ≤ n → W n = ∅ := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hK_lt : K < (n : ℝ) ^ (2 - d) := hN₀_gt.trans_le
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) h2d.le)
      have hprod_eq : (n : ℝ) ^ (2 - d) * (n : ℝ) ^ (d - 2) = 1 := by
        rw [← Real.rpow_add hn_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      have hcard_lt : ((W n).card : ℝ) < 1 := (hW.1 n (hN₀_1.trans hn)).trans_lt
        ((mul_lt_mul_of_pos_right hK_lt (Real.rpow_pos_of_pos hn_pos (d - 2))).trans_eq hprod_eq)
      exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hcard_lt))
    have hprot_le_M : ∀ n : ℕ, (fireProtected W n).ncard ≤ M := fun n ↦ by
      have hsub : fireProtected W n ⊆ fireProtected W N₀ := fun x hx ↦ by
        obtain ⟨k, hk1, _, hxk⟩ := mem_fireProtected_iff.mp hx
        have hkN₀ : k ≤ N₀ := by
          by_contra! hgt; rw [hW_zero k hgt.le] at hxk; simp at hxk
        exact mem_fireProtected_iff.mpr ⟨k, hk1, hkN₀, hxk⟩
      exact ((Set.ncard_le_ncard hsub (finite_fireProtected W N₀)).trans
        (ncard_fireProtected_le_sum W N₀)).trans
        (Finset.sum_le_sum fun k hk ↦ Nat.le_floor (hW.1 k (Finset.mem_Icc.mp hk).1))
    have hlayer_burnt : ∀ n : ℕ, ∃ i : Fin (layerSize d (R₀ + n)),
        (⟨R₀ + n, i⟩ : V) ∈ fireBurnt G W F₀ n := fun n ↦ by
      induction n with
      | zero =>
        refine ⟨⟨0, one_le_layerSize d R₀⟩, ?_⟩
        rw [fireBurnt_zero, show F₀ = G.vertexMetricBall R₀ x₀ from rfl,
          vertexMetricBall_layerCliqueGraph hR₀_1]; simp
      | succ n ih =>
        obtain ⟨i, hi⟩ := ih
        let L_set : Set V :=
          Set.range (fun j : Fin (layerSize d (R₀ + (n + 1))) ↦ ⟨R₀ + (n + 1), j⟩)
        have hinj : Function.Injective
            (fun j : Fin (layerSize d (R₀ + (n + 1))) ↦ (⟨R₀ + (n + 1), j⟩ : V)) :=
          fun _ _ h ↦ by cases h; rfl
        have hL_card : L_set.ncard = layerSize d (R₀ + (n + 1)) := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
        have hnot_sub : ¬ L_set ⊆ fireProtected W (n + 1) := fun hsub ↦ by
          have hle := (Set.ncard_le_ncard hsub (finite_fireProtected W (n + 1))).trans
            (hprot_le_M (n + 1))
          have hlt := hM_lt_layer (R₀ + (n + 1)) (Nat.le_add_right R₀ (n + 1)); omega
        obtain ⟨_, ⟨j, rfl⟩, hzp⟩ := Set.not_subset.mp hnot_sub
        refine ⟨j, ?_⟩; rw [fireBurnt_succ]
        by_cases hzn : (⟨R₀ + (n + 1), j⟩ : V) ∈ fireBurnt G W F₀ n
        · exact Or.inl hzn
        · exact Or.inr ⟨mem_outerVertexBoundary_iff.mpr ⟨hzn, ⟨R₀ + n, i⟩, hi,
            Or.inr (Or.inl (by ring))⟩, hzp⟩
    choose f_idx hf_idx using hlayer_burnt
    have hemb_inj : Function.Injective (fun n ↦ (⟨R₀ + n, f_idx n⟩ : V)) := fun _ _ h ↦ by
      have hfst := congrArg Sigma.fst h; dsimp at hfst; omega
    exact (Set.infinite_range_of_injective hemb_inj).mono
      (by rintro _ ⟨n, rfl⟩; exact fireBurnt_subset_fireTotalBurnt G W F₀ n (hf_idx n)) hfin

end CeilingSharpness

end DMTPolynomialContainment

/-! ### 4. Bi-Lipschitz Invariance of Monotone and Polynomial Retainment -/

section BiLipschitzInvariance

variable {V₁ V₂ : Type*}

private lemma biLipschitz_walk_blocked {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (e : V₁ ≃ V₂) {L : ℕ} (hL : 1 ≤ L)
    (hbilip : ∀ x y : V₁,
      G₁.dist x y ≤ L * G₂.dist (e x) (e y) ∧ G₂.dist (e x) (e y) ≤ L * G₁.dist x y)
    {F₀₁ : Set V₁} {W₁ : ℕ → Finset V₁} {W₂ : ℕ → Finset V₂}
    (hprot₁ : ∀ m n : ℕ, Disjoint (fireBurnt G₁ W₁ F₀₁ m) (fireProtected W₁ n))
    (hcausal : ∀ {t : ℕ}, 1 ≤ t → ∀ {z : V₁},
      z ∈ fireBurnt G₁ W₁ F₀₁ t \ fireBurnt G₁ W₁ F₀₁ (t - 1) →
        ∃ (x₀ : V₁) (p : G₁.Walk x₀ z), x₀ ∈ F₀₁ ∧ p.length = t ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ t →
            p.getVert k ∈ fireBurnt G₁ W₁ F₀₁ k \ fireBurnt G₁ W₁ F₀₁ (k - 1))
    (hcover : ∀ m : ℕ, 1 ≤ m → ∀ w ∈ W₂ m, ∃ n : ℕ, 1 ≤ n ∧ L * (n - 1) + 1 ≤ m ∧
      G₁.vertexMetricBall (L * (L - 1)) (e.symm w) \ fireBurnt G₁ W₁ F₀₁ (n - 1) ⊆
        (W₁ n : Set V₁)) :
    e.symm '' fireNeverBurnt G₂ W₂ (e '' F₀₁) ⊆ fireNeverBurnt G₁ W₁ F₀₁ := by
  classical
  rintro z ⟨y, hyU₂, rfl⟩; rw [mem_fireNeverBurnt_iff]; intro t hzt
  have hy_eq : e (e.symm y) = y := e.apply_symm_apply y
  have hnot_F₀ : e.symm y ∉ F₀₁ := fun hmem ↦
    (mem_fireNeverBurnt_iff.mp hyU₂ 0) (by rw [fireBurnt_zero]; exact ⟨e.symm y, hmem, hy_eq⟩)
  have hmin : ∃ s : ℕ, e.symm y ∈ fireBurnt G₁ W₁ F₀₁ s := ⟨t, hzt⟩
  let s₀ : ℕ := Nat.find hmin
  have hs₀_mem : e.symm y ∈ fireBurnt G₁ W₁ F₀₁ s₀ := Nat.find_spec hmin
  have hs₀_pos : 1 ≤ s₀ := by
    by_contra h0; have hs₀0 : s₀ = 0 := by omega
    rw [hs₀0] at hs₀_mem; exact hnot_F₀ hs₀_mem
  have hs₀_prev : e.symm y ∉ fireBurnt G₁ W₁ F₀₁ (s₀ - 1) :=
    Nat.find_min hmin (by omega : s₀ - 1 < s₀)
  obtain ⟨x₀, p, hx₀, hplen, hp_mem⟩ := hcausal hs₀_pos ⟨hs₀_mem, hs₀_prev⟩
  have hstep_burnt : ∀ k : ℕ, k ≤ s₀ → e (p.getVert k) ∈ fireBurnt G₂ W₂ (e '' F₀₁) (L * k) := by
    intro k hk; induction k with
    | zero => simp only [Nat.mul_zero, Walk.getVert_zero, fireBurnt_zero]; exact ⟨x₀, hx₀, rfl⟩
    | succ k ih =>
      have ihk := ih ((Nat.le_succ k).trans hk)
      have hadj₁ : G₁.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
      have hdist₂ : G₂.dist (e (p.getVert k)) (e (p.getVert (k + 1))) ≤ L := by
        simpa only [dist_eq_one_iff_adj.mpr hadj₁, mul_one] using
          (hbilip (p.getVert k) (p.getVert (k + 1))).2
      obtain ⟨q, hqlen⟩ := hconn₂.exists_walk_length_eq_dist
        (e (p.getVert k)) (e (p.getVert (k + 1)))
      by_contra hnot_burnt
      have hnot_len :
          e (p.getVert (k + 1)) ∉ fireBurnt G₂ W₂ (e '' F₀₁) (L * k + q.length) := fun hmem ↦
        hnot_burnt (fireBurnt_mono G₂ W₂ (e '' F₀₁)
          (by rw [Nat.mul_add, Nat.mul_one]; omega) hmem)
      obtain ⟨j, hj1, hjq, hw_prot⟩ := walk_getVert_mem_fireProtected ihk q hnot_len
      obtain ⟨m, hm1, hmj, hwm⟩ := mem_fireProtected_iff.mp hw_prot
      have hdist₂_tail : G₂.dist (q.getVert j) (e (p.getVert (k + 1))) ≤ L - 1 := by
        rw [← ENat.natCast_le_natCast, (hconn₂ _ _).coe_dist_eq_edist]
        exact (edist_getVert_right_le q hjq).trans (Nat.cast_le.mpr (by omega))
      have hdist₁_tail : G₁.dist (e.symm (q.getVert j)) (p.getVert (k + 1)) ≤ L * (L - 1) := by
        have hb := (hbilip (e.symm (q.getVert j)) (p.getVert (k + 1))).1
        rw [e.apply_symm_apply] at hb; exact hb.trans (Nat.mul_le_mul_left L hdist₂_tail)
      have hv_ball : p.getVert (k + 1) ∈
          G₁.vertexMetricBall (L * (L - 1)) (e.symm (q.getVert j)) := by
        rw [mem_vertexMetricBall, ← (hconn₁ _ _).coe_dist_eq_edist, ENat.natCast_le_natCast,
          dist_comm]
        exact hdist₁_tail
      obtain ⟨n, hn1, hmn, hsub_W⟩ := hcover m hm1 (q.getVert j) hwm
      have hnk : n ≤ k + 1 := by
        have hlt_mul : L * (n - 1) < L * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hlt_sub := Nat.lt_of_mul_lt_mul_left hlt_mul; omega
      have hv_diff := hp_mem (k + 1) (Nat.le_add_left 1 k) hk
      have hv_not_prev : p.getVert (k + 1) ∉ fireBurnt G₁ W₁ F₀₁ (n - 1) := fun hmem ↦
        hv_diff.2 (fireBurnt_mono G₁ W₁ F₀₁ (by omega : n - 1 ≤ k + 1 - 1) hmem)
      exact Set.disjoint_left.mp (hprot₁ (k + 1) (k + 1)) hv_diff.1
        (mem_fireProtected_iff.mpr ⟨n, hn1, hnk, hsub_W ⟨hv_ball, hv_not_prev⟩⟩)
  have hs₀_burnt := hstep_burnt s₀ le_rfl
  have hp_end : p.getVert s₀ = e.symm y := by rw [← hplen, p.getVert_length]
  rw [hp_end, hy_eq] at hs₀_burnt
  exact (mem_fireNeverBurnt_iff.mp hyU₂ (L * s₀)) hs₀_burnt

private lemma growthEquiv_of_biLipschitz_subset {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (e : V₁ ≃ V₂) {L : ℕ} (hL : 1 ≤ L)
    (hbilip : ∀ x y : V₁,
      G₁.dist x y ≤ L * G₂.dist (e x) (e y) ∧ G₂.dist (e x) (e y) ≤ L * G₁.dist x y)
    {U₁ : Set V₁} {U₂ : Set V₂} (hU_sub : e.symm '' U₂ ⊆ U₁)
    (hgr₂ : ∀ y₀ : V₂, Group.GrowthEquiv (subsetBallGrowth G₂ U₂ y₀) (ballGrowth G₂ y₀)) :
    ∀ x₀ : V₁, Group.GrowthEquiv (subsetBallGrowth G₁ U₁ x₀) (ballGrowth G₁ x₀) := fun x₀ ↦ by
  rw [growthEquiv_subsetBallGrowth_iff_growthLe (G := G₁)]
  obtain ⟨C, hC1, hC_le⟩ := Group.growthLe_iff.mp (Group.growthEquiv_iff.mp (hgr₂ (e x₀))).2
  refine Group.growthLe_iff.mpr ⟨C * L * L, Nat.mul_pos (Nat.mul_pos hC1 hL) hL, fun n hn ↦ ?_⟩
  have hball_sub : e '' G₁.vertexMetricBall n x₀ ⊆ G₂.vertexMetricBall (L * n) (e x₀) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_vertexMetricBall, ← (hconn₂ _ _).coe_dist_eq_edist, ENat.natCast_le_natCast]
    rw [mem_vertexMetricBall, ← (hconn₁ _ _).coe_dist_eq_edist, ENat.natCast_le_natCast] at hx
    exact (hbilip x x₀).2.trans (Nat.mul_le_mul_left L hx)
  have hball_le : ballGrowth G₁ x₀ n ≤ ballGrowth G₂ (e x₀) (L * n) := by
    rw [ballGrowth_def, ballGrowth_def, ← Set.ncard_image_of_injective _ e.injective]
    exact Set.ncard_le_ncard hball_sub (finite_vertexMetricBall_loc G₂ (L * n) (e x₀))
  have hsub_ball : ∀ r : ℕ,
      e.symm '' (U₂ ∩ G₂.vertexMetricBall r (e x₀)) ⊆ U₁ ∩ G₁.vertexMetricBall (L * r) x₀ := by
    rintro r _ ⟨y, ⟨hyU, hyB⟩, rfl⟩
    refine ⟨hU_sub ⟨y, hyU, rfl⟩, ?_⟩
    rw [mem_vertexMetricBall, ← (hconn₁ _ _).coe_dist_eq_edist, ENat.natCast_le_natCast]
    rw [mem_vertexMetricBall, ← (hconn₂ _ _).coe_dist_eq_edist, ENat.natCast_le_natCast] at hyB
    have hb := (hbilip (e.symm y) x₀).1; rw [e.apply_symm_apply] at hb
    exact hb.trans (Nat.mul_le_mul_left L hyB)
  have hsub_le : ∀ r : ℕ,
      subsetBallGrowth G₂ U₂ (e x₀) r ≤ subsetBallGrowth G₁ U₁ x₀ (L * r) := fun r ↦ by
    rw [subsetBallGrowth_def, subsetBallGrowth_def,
      ← Set.ncard_image_of_injective _ e.symm.injective]
    exact Set.ncard_le_ncard (hsub_ball r)
      ((finite_vertexMetricBall_loc G₁ (L * r) x₀).subset Set.inter_subset_right)
  have hC_le_CLL : C ≤ C * L * L :=
    (by ring : C = C * 1 * 1).le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C hL) hL)
  calc ballGrowth G₁ x₀ n ≤ ballGrowth G₂ (e x₀) (L * n) := hball_le
    _ ≤ C * subsetBallGrowth G₂ U₂ (e x₀) (C * (L * n)) := hC_le (L * n) (Nat.mul_pos hL hn)
    _ ≤ C * subsetBallGrowth G₁ U₁ x₀ (L * (C * (L * n))) :=
      Nat.mul_le_mul_left C (hsub_le (C * (L * n)))
    _ ≤ (C * L * L) * subsetBallGrowth G₁ U₁ x₀ ((C * L * L) * n) := by
      rw [show L * (C * (L * n)) = C * L * L * n by ring]
      exact Nat.mul_le_mul_right _ hC_le_CLL

private lemma card_biUnion_ballFin_le {G₁ : SimpleGraph V₁} [DecidableEq V₁] {Δ₁ R : ℕ}
    (hΔ₁ : G₁.HasBoundedDegree Δ₁) (e : V₁ ≃ V₂) (W₂ : ℕ → Finset V₂) (I : Finset ℕ) :
    (I.biUnion fun m ↦ (W₂ m).biUnion fun w ↦
      (hΔ₁.finite_vertexMetricBall R (e.symm w)).toFinset).card ≤
      ∑ m ∈ I, (W₂ m).card * (Δ₁ + 1) ^ R := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ ↦ Finset.card_biUnion_le.trans ?_)
  have hcard : ∀ w : V₂, (hΔ₁.finite_vertexMetricBall R (e.symm w)).toFinset.card ≤ (Δ₁ + 1) ^ R :=
    fun w ↦ by
      rw [← Set.ncard_coe_finset, (hΔ₁.finite_vertexMetricBall R (e.symm w)).coe_toFinset]
      exact hΔ₁.ncard_vertexMetricBall_le_pow R (e.symm w)
  exact (Finset.sum_le_sum fun w _ ↦ hcard w).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

private def biLipState {V₁ : Type*} [DecidableEq V₁] (G₁ : SimpleGraph V₁) [G₁.LocallyFinite]
    (Wtilde : ℕ → Finset V₁) (F₀_fin : Finset V₁) : ℕ → Finset V₁ × Finset V₁ × Finset V₁
  | 0 => (∅, ∅, F₀_fin)
  | n + 1 =>
    let prev := biLipState G₁ Wtilde F₀_fin n
    let Wn := Wtilde (n + 1) \ prev.2.2
    let Pn := prev.2.1 ∪ Wn
    let bd := (prev.2.2.biUnion fun y ↦ G₁.neighborFinset y) \ prev.2.2
    (Wn, Pn, prev.2.2 ∪ (bd \ Pn))

private lemma biLipState_spec {V₁ : Type*} [DecidableEq V₁] (G₁ : SimpleGraph V₁) [G₁.LocallyFinite]
    (Wtilde : ℕ → Finset V₁) {F₀ : Set V₁} (hF₀ : F₀.Finite) :
    let W₁ := fun n ↦ (biLipState G₁ Wtilde hF₀.toFinset n).1
    ∀ n : ℕ, ((biLipState G₁ Wtilde hF₀.toFinset n).2.1 : Set V₁) = fireProtected W₁ n ∧
      ((biLipState G₁ Wtilde hF₀.toFinset n).2.2 : Set V₁) = fireBurnt G₁ W₁ F₀ n := by
  intro W₁ n; induction n with
  | zero => simp [biLipState, hF₀.coe_toFinset]
  | succ n ih =>
    have hP : ((biLipState G₁ Wtilde hF₀.toFinset (n + 1)).2.1 : Set V₁) =
        fireProtected W₁ (n + 1) := by
      simp only [biLipState, fireProtected_succ]; rw [Finset.coe_union, ih.1]; rfl
    refine ⟨hP, ?_⟩
    change (((biLipState G₁ Wtilde hF₀.toFinset n).2.2 ∪
      (((biLipState G₁ Wtilde hF₀.toFinset n).2.2.biUnion fun y ↦ G₁.neighborFinset y) \
        (biLipState G₁ Wtilde hF₀.toFinset n).2.2) \
      (biLipState G₁ Wtilde hF₀.toFinset (n + 1)).2.1 : Finset V₁) : Set V₁) =
      fireBurnt G₁ W₁ F₀ (n + 1)
    rw [Finset.coe_union, Finset.coe_sdiff, Finset.coe_sdiff, Finset.coe_biUnion, hP, ih.2,
      fireBurnt_succ]
    congr 2; ext x
    simp only [mem_outerVertexBoundary_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_coe,
      mem_neighborFinset]
    tauto

/-- **Bi-Lipschitz invariance of monotone fire retainment**: if `e : V₁ ≃ V₂` is an `L`-bi-Lipschitz
bijection between connected locally finite graphs (`1 ≤ L`), `G₁` has bounded degree `Δ₁`,
and `f : ℕ → ℕ` is monotone, then `HasFireRetainment G₂ f` implies
`HasFireRetainment G₁ (fun n ↦ (L * (Δ₁ + 1) ^ (L * (L - 1))) * f (L * n))`. -/
theorem HasFireRetainment.of_biLipschitz
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    {Δ₁ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (e : V₁ ≃ V₂) {L : ℕ} (hL : 1 ≤ L)
    (hbilip : ∀ x y : V₁,
      G₁.dist x y ≤ L * G₂.dist (e x) (e y) ∧ G₂.dist (e x) (e y) ≤ L * G₁.dist x y)
    {f : ℕ → ℕ} (hf : Monotone f) (hret : HasFireRetainment G₂ f) :
    HasFireRetainment G₁ (fun n ↦ (L * (Δ₁ + 1) ^ (L * (L - 1))) * f (L * n)) := by
  classical
  refine hasFireRetainment_iff_of_locallyFinite.mpr fun F₀₁ hF₀₁ ↦ ?_
  obtain ⟨W₂, hW₂, hgr₂⟩ :=
    (hasFireRetainment_iff_of_locallyFinite.mp hret) (e '' F₀₁) (hF₀₁.image e)
  let ballFin : V₁ → Finset V₁ := fun z ↦ (hΔ₁.finite_vertexMetricBall (L * (L - 1)) z).toFinset
  let Wtilde : ℕ → Finset V₁ := fun n ↦
    (Finset.Icc (L * (n - 1) + 1) (L * n)).biUnion fun m ↦ (W₂ m).biUnion fun w ↦ ballFin (e.symm w)
  let W₁ : ℕ → Finset V₁ := fun n ↦ (biLipState G₁ Wtilde hF₀₁.toFinset n).1
  have hspec := biLipState_spec G₁ Wtilde hF₀₁
  have hW₁_def : ∀ n : ℕ, 1 ≤ n →
      (W₁ n : Set V₁) = (Wtilde n : Set V₁) \ fireBurnt G₁ W₁ F₀₁ (n - 1) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]; rw [← (hspec k).2]
    change ((Wtilde (k + 1) \ (biLipState G₁ Wtilde hF₀₁.toFinset k).2.2 : Finset V₁) : Set V₁) = _
    rw [Finset.coe_sdiff]
  have hW₁_allowed : IsAllowedStrategy G₁
      (fun n ↦ (L * (Δ₁ + 1) ^ (L * (L - 1))) * f (L * n)) F₀₁ W₁ := by
    refine isAllowedStrategy_iff.mpr ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have hsub_W : W₁ n ⊆ Wtilde n := fun x hx ↦ ((hW₁_def n hn) ▸ Finset.mem_coe.mpr hx).1
      have hcard_Icc : (Finset.Icc (L * (n - 1) + 1) (L * n)).card = L := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega
      calc (W₁ n).card ≤ (Wtilde n).card := Finset.card_le_card hsub_W
        _ ≤ ∑ m ∈ Finset.Icc (L * (n - 1) + 1) (L * n), (W₂ m).card * (Δ₁ + 1) ^ (L * (L - 1)) :=
            card_biUnion_ballFin_le hΔ₁ e W₂ _
        _ ≤ ∑ _m ∈ Finset.Icc (L * (n - 1) + 1) (L * n), f (L * n) * (Δ₁ + 1) ^ (L * (L - 1)) := by
            refine Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_right _ ?_
            have hb := Finset.mem_Icc.mp hm
            exact (hW₂.1 m (le_trans (by omega) hb.1)).trans (hf hb.2)
        _ = (L * (Δ₁ + 1) ^ (L * (L - 1))) * f (L * n) := by
            rw [Finset.sum_const, hcard_Icc, smul_eq_mul]; ring
    · rw [Set.disjoint_left]; intro x hxW; rw [hW₁_def n hn] at hxW; exact hxW.2
  have hU_sub : e.symm '' fireNeverBurnt G₂ W₂ (e '' F₀₁) ⊆ fireNeverBurnt G₁ W₁ F₀₁ := by
    refine biLipschitz_walk_blocked hconn₁ hconn₂ e hL hbilip
      hW₁_allowed.disjoint_fireBurnt_fireProtected
      (fun {t} ht {z} hz ↦ hW₁_allowed.exists_walk_fireBurnt_sdiff ht hz)
      fun m hm1 w hw ↦ ?_
    let n : ℕ := (m - 1) / L + 1
    have hdiv := Nat.div_mul_le_self (m - 1) L
    have hlt := Nat.lt_mul_div_succ (m - 1) hL
    rw [mul_comm] at hdiv
    refine ⟨n, Nat.le_add_left 1 _, by rw [Nat.add_sub_cancel]; omega, fun z ⟨hzB, hzF⟩ ↦ ?_⟩
    rw [hW₁_def n (Nat.le_add_left 1 _)]
    refine ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_biUnion.mpr ⟨w, hw, by simpa [ballFin] using hzB⟩⟩), hzF⟩
    · rw [Nat.add_sub_cancel]; omega
    · rw [show n = (m - 1) / L + 1 from rfl]; omega
  exact ⟨W₁, hW₁_allowed, growthEquiv_of_biLipschitz_subset hconn₁ hconn₂ e hL hbilip hU_sub hgr₂⟩

/-- Real-budget bi-Lipschitz invariance of monotone fire retainment. -/
theorem HasFireRetainmentReal.of_biLipschitz
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    {Δ₁ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (e : V₁ ≃ V₂) {L : ℕ} (hL : 1 ≤ L)
    (hbilip : ∀ x y : V₁,
      G₁.dist x y ≤ L * G₂.dist (e x) (e y) ∧ G₂.dist (e x) (e y) ≤ L * G₁.dist x y)
    {f : ℕ → ℝ} (hf : Monotone f) (hret : HasFireRetainmentReal G₂ f) :
    HasFireRetainmentReal G₁ (fun n ↦ ((L * (Δ₁ + 1) ^ (L * (L - 1)) : ℕ) : ℝ) * f (L * n)) := by
  obtain ⟨W₀, hW₀, _⟩ :=
    (hasFireRetainmentReal_iff_of_locallyFinite.mp hret) ∅ Set.finite_empty
  have hf_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n := fun n hn ↦
    (Nat.cast_nonneg (W₀ n).card).trans (hW₀.1 n hn)
  let g : ℕ → ℕ := fun n ↦ Nat.floor (f n)
  have hret_g : HasFireRetainment G₂ g :=
    hasFireRetainment_iff_of_locallyFinite.mpr fun F₀ hF₀ ↦ by
      obtain ⟨W, hW, hgr⟩ := (hasFireRetainmentReal_iff_of_locallyFinite.mp hret) F₀ hF₀
      exact ⟨W, isAllowedStrategy_iff.mpr ⟨fun n hn ↦ Nat.le_floor (hW.1 n hn), hW.2⟩, hgr⟩
  have hret₁ := HasFireRetainment.of_biLipschitz hconn₁ hconn₂ hΔ₁ e hL hbilip
    (fun _ _ hab ↦ Nat.floor_mono (hf hab)) hret_g
  refine (hasFireRetainmentReal_natCast_iff.mpr hret₁).mono fun n hn ↦ ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (hf_nn (L * n) (Nat.mul_pos hL hn))) (by positivity)

/-- Bi-Lipschitz transfer of eventually-zero fire retainment to one-step fire retainment. -/
theorem HasFireRetainment.of_biLipschitz_eventually_zero
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    {Δ₁ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (e : V₁ ≃ V₂) {L : ℕ} (hL : 1 ≤ L)
    (hbilip : ∀ x y : V₁,
      G₁.dist x y ≤ L * G₂.dist (e x) (e y) ∧ G₂.dist (e x) (e y) ≤ L * G₁.dist x y)
    {f : ℕ → ℕ} (hf_ev : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n = 0)
    (hret : HasFireRetainment G₂ f) :
    ∃ M : ℕ, HasFireRetainment G₁ (fun n ↦ if n = 1 then M else 0) := by
  classical
  obtain ⟨N₀, hN₀⟩ := hf_ev
  let M : ℕ := (∑ m ∈ Finset.Icc 1 N₀, f m) * (Δ₁ + 1) ^ (L * (L - 1))
  refine ⟨M, hasFireRetainment_iff_of_locallyFinite.mpr fun F₀₁ hF₀₁ ↦ ?_⟩
  obtain ⟨W₂, hW₂, hgr₂⟩ :=
    (hasFireRetainment_iff_of_locallyFinite.mp hret) (e '' F₀₁) (hF₀₁.image e)
  let ballFin : V₁ → Finset V₁ := fun z ↦ (hΔ₁.finite_vertexMetricBall (L * (L - 1)) z).toFinset
  let A : Finset V₁ :=
    ((Finset.Icc 1 N₀).biUnion fun m ↦ (W₂ m).biUnion fun w ↦ ballFin (e.symm w)) \ hF₀₁.toFinset
  let W₁ : ℕ → Finset V₁ := fun n ↦ if n = 1 then A else ∅
  have hW₁_allowed : IsAllowedStrategy G₁ (fun n ↦ if n = 1 then M else 0) F₀₁ W₁ := by
    refine isAllowedStrategy_iff.mpr ⟨fun n _ ↦ ?_, fun n _ ↦ ?_⟩
    · dsimp only [W₁]; split_ifs with hn1
      · calc A.card ≤ ((Finset.Icc 1 N₀).biUnion fun m ↦
              (W₂ m).biUnion fun w ↦ ballFin (e.symm w)).card :=
              Finset.card_le_card Finset.sdiff_subset
          _ ≤ ∑ m ∈ Finset.Icc 1 N₀, (W₂ m).card * (Δ₁ + 1) ^ (L * (L - 1)) :=
              card_biUnion_ballFin_le hΔ₁ e W₂ _
          _ ≤ ∑ m ∈ Finset.Icc 1 N₀, f m * (Δ₁ + 1) ^ (L * (L - 1)) :=
              Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_right _ (hW₂.1 m (Finset.mem_Icc.mp hm).1)
          _ = M := by rw [← Finset.sum_mul]
      · simp
    · dsimp only [W₁]; split_ifs with hn1
      · subst hn1; simp only [Nat.sub_self, fireBurnt_zero, A, Finset.coe_sdiff, hF₀₁.coe_toFinset]
        exact Set.disjoint_sdiff_left
      · simp
  have hU_sub : e.symm '' fireNeverBurnt G₂ W₂ (e '' F₀₁) ⊆ fireNeverBurnt G₁ W₁ F₀₁ := by
    refine biLipschitz_walk_blocked hconn₁ hconn₂ e hL hbilip
      hW₁_allowed.disjoint_fireBurnt_fireProtected
      (fun {t} ht {z} hz ↦ hW₁_allowed.exists_walk_fireBurnt_sdiff ht hz)
      fun m hm1 w hw ↦ ?_
    have hm_lt : m < N₀ := by
      by_contra! hge
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp ((hW₂.1 m hm1).trans_eq (hN₀ m hge)))] at hw
      simp at hw
    refine ⟨1, le_rfl, by simpa using hm1, fun z ⟨hzB, hzF⟩ ↦ ?_⟩
    simp only [W₁, ↓reduceIte, A, Finset.coe_sdiff, hF₀₁.coe_toFinset, Set.mem_sdiff,
      Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨⟨m, ⟨hm1, hm_lt.le⟩, w, hw, by simpa [ballFin] using hzB⟩, hzF⟩
  exact ⟨W₁, hW₁_allowed, growthEquiv_of_biLipschitz_subset hconn₁ hconn₂ e hL hbilip hU_sub hgr₂⟩

/-- **Bi-Lipschitz invariance of polynomial retainment (`0 ≤ d`)**: under an `L`-bi-Lipschitz
bijection `e : V₁ ≃ V₂` between connected locally finite graphs (`1 ≤ L`) with `G₁` of
bounded degree, `HasPolynomialRetainment G₂ d` implies `HasPolynomialRetainment G₁ d`. -/
theorem HasPolynomialRetainment.of_biLipschitz
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    {Δ₁ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (e : V₁ ≃ V₂) {L : ℕ} (hL : 1 ≤ L)
    (hbilip : ∀ x y : V₁,
      G₁.dist x y ≤ L * G₂.dist (e x) (e y) ∧ G₂.dist (e x) (e y) ≤ L * G₁.dist x y)
    {d : ℝ} (hd : 0 ≤ d) (hret : HasPolynomialRetainment G₂ d) :
    HasPolynomialRetainment G₁ d := by
  obtain ⟨K, hK, hret₂⟩ := hasPolynomialRetainment_iff.mp hret
  have hf_mono : Monotone (fun n : ℕ ↦ K * (n : ℝ) ^ d) := fun a b hab ↦ by
    dsimp only; rcases eq_or_lt_of_le hd with rfl | _
    · simp
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) hd) hK
  have hret₁ := HasFireRetainmentReal.of_biLipschitz hconn₁ hconn₂ hΔ₁ e hL hbilip hf_mono hret₂
  let M : ℝ := ((L * (Δ₁ + 1) ^ (L * (L - 1)) : ℕ) : ℝ)
  refine hasPolynomialRetainment_iff.mpr ⟨M * K * (L : ℝ) ^ d, by positivity, ?_⟩
  refine hret₁.mono fun n _ ↦ ?_
  dsimp only [M]
  rw [Nat.cast_mul L n, Real.mul_rpow (Nat.cast_nonneg L) (Nat.cast_nonneg n)]
  ring_nf; exact le_rfl

end BiLipschitzInvariance

/-! ### 5. Concrete Firefighter Witnesses -/

section FirefighterWitnesses

/-- Every finite graph satisfies `{0}`-fire containment; in particular `⊤ : SimpleGraph (Fin 2)`
satisfies `{0}`-fire containment. -/
theorem hasFireContainment_zero_top_fin_two :
    HasFireContainment (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) :=
  hasFireContainment_zero_of_finite (⊤ : SimpleGraph (Fin 2)) Set.finite_univ

/-- Every nonempty finite graph fails `{f}`-fire retainment for every budget `f : ℕ → ℕ`; in
particular `⊤ : SimpleGraph (Fin 2)` fails `{f}`-fire retainment. -/
theorem not_hasFireRetainment_top_fin_two (f : ℕ → ℕ) :
    ¬ HasFireRetainment (⊤ : SimpleGraph (Fin 2)) f := by
  intro hret
  obtain ⟨W, _, hgr⟩ :=
    (hasFireRetainment_iff_of_locallyFinite.mp hret) (Set.univ : Set (Fin 2)) Set.finite_univ
  have hU_emp : fireNeverBurnt (⊤ : SimpleGraph (Fin 2)) W Set.univ = ∅ := by
    ext x; simp only [mem_fireNeverBurnt_iff, Set.mem_empty_iff_false, iff_false, not_forall,
      not_not]
    exact ⟨0, by simp⟩
  obtain ⟨C, _, hC⟩ := Group.growthLe_iff.mp (Group.growthEquiv_iff.mp (hU_emp ▸ hgr 0)).2
  have h1 := hC 1 le_rfl
  have hball1 : 1 ≤ ballGrowth (⊤ : SimpleGraph (Fin 2)) 0 1 := one_le_ballGrowth _ 0 1
  have hsub0 : subsetBallGrowth (⊤ : SimpleGraph (Fin 2)) ∅ 0 (C * 1) = 0 := by
    simp [subsetBallGrowth_def]
  rw [hsub0, mul_zero] at h1; omega

/-- The integer line graph `SimpleGraph.intLineGraph` satisfies `{1}`-fire containment. -/
theorem hasFireContainment_one_intLineGraph :
    HasFireContainment intLineGraph (fun _ ↦ 1) := by
  classical
  refine hasFireContainment_iff.mpr fun F₀ hF₀ ↦ ?_
  by_cases hne : F₀.Nonempty
  · let S : Finset ℤ := hF₀.toFinset
    have hSne : S.Nonempty := by simpa [S] using hne
    let a : ℤ := S.min' hSne; let b : ℤ := S.max' hSne
    have hF₀_bounds : ∀ x ∈ F₀, a ≤ x ∧ x ≤ b := fun x hx ↦
      ⟨S.min'_le x (hF₀.mem_toFinset.mpr hx), S.le_max' x (hF₀.mem_toFinset.mpr hx)⟩
    let W : ℕ → Finset ℤ := fun n ↦ if n = 1 then {b + 1} else if n = 2 then {a - 2} else ∅
    have hstep_bd : ∀ {A : Set ℤ}, (∀ y ∈ A, a - 1 ≤ y ∧ y ≤ b) → ∀ {x : ℤ},
        x ∈ outerVertexBoundary intLineGraph A → x ≠ b + 1 → x ≠ a - 2 → a - 1 ≤ x ∧ x ≤ b :=
      fun hA _ hx hxb hxa ↦ by
        obtain ⟨_, y, hy, hyx⟩ := mem_outerVertexBoundary_iff.mp hx
        have := hA y hy; rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hyx; omega
    have hF₁_bounds : ∀ x ∈ fireBurnt intLineGraph W F₀ 1, a - 1 ≤ x ∧ x ≤ b := fun x hx ↦ by
      rw [fireBurnt_succ, fireBurnt_zero] at hx
      rcases hx with hx0 | ⟨hbd, hxp⟩
      · have := hF₀_bounds x hx0; omega
      · obtain ⟨_, y, hy, hyx⟩ := mem_outerVertexBoundary_iff.mp hbd
        have := hF₀_bounds y hy; rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hyx
        have hxb : x ≠ b + 1 := fun h ↦ hxp (mem_fireProtected_iff.mpr
          ⟨1, le_rfl, le_rfl, by simp [W, h]⟩)
        omega
    have hW_allowed : IsAllowedStrategy intLineGraph (fun _ ↦ 1) F₀ W := by
      refine isAllowedStrategy_iff.mpr ⟨fun n _ ↦ by dsimp only [W]; split_ifs <;> simp,
        fun n _ ↦ ?_⟩
      dsimp only [W]; split_ifs with hn1 hn2
      · subst hn1; simp only [Nat.sub_self, fireBurnt_zero, Finset.coe_singleton,
          Set.disjoint_singleton_left]
        exact fun hmem ↦ by have := (hF₀_bounds (b + 1) hmem).2; omega
      · subst hn2; simp only [Finset.coe_singleton, Set.disjoint_singleton_left]
        exact fun hmem ↦ by have := (hF₁_bounds (a - 2) hmem).1; omega
      · simp
    have hFn_bounds : ∀ n : ℕ, 1 ≤ n →
        ∀ x ∈ fireBurnt intLineGraph W F₀ n, a - 1 ≤ x ∧ x ≤ b := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => exact hF₁_bounds
        | succ m =>
          intro x hx; rw [fireBurnt_succ] at hx
          rcases hx with hxn | ⟨hbd, hxp⟩
          · exact ih (Nat.le_add_left 1 m) x hxn
          · exact hstep_bd (ih (Nat.le_add_left 1 m)) hbd
              (fun h ↦ hxp (mem_fireProtected_iff.mpr ⟨1, le_rfl, by omega, by simp [W, h]⟩))
              (fun h ↦ hxp (mem_fireProtected_iff.mpr ⟨2, by decide, by omega, by simp [W, h]⟩))
    refine ⟨W, hW_allowed, (Set.finite_Icc (a - 1) b).subset fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_fireTotalBurnt_iff.mp hx
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have := hF₀_bounds x hn; exact ⟨by omega, by omega⟩
    · exact hFn_bounds n hn_pos x hn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    have hburnt_emp : ∀ n : ℕ, fireBurnt intLineGraph (fun _ ↦ ∅) ∅ n = ∅ := fun n ↦ by
      induction n with | zero => simp | succ n ih => simp [fireBurnt_succ, ih]
    exact ⟨fun _ ↦ ∅, isAllowedStrategy_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, by
      rw [show fireTotalBurnt intLineGraph (fun _ ↦ ∅) ∅ = ∅ by
        ext x; simp [mem_fireTotalBurnt_iff, hburnt_emp]]
      exact Set.finite_empty⟩

/-- The integer line graph `SimpleGraph.intLineGraph` satisfies strong `{1}`-fire retainment. -/
theorem hasStrongFireRetainment_one_intLineGraph :
    HasStrongFireRetainment intLineGraph (fun _ ↦ 1) :=
  hasFireContainment_one_intLineGraph.hasStrongFireRetainment connected_intLineGraph

/-- The integer line graph `SimpleGraph.intLineGraph` satisfies `{1}`-fire retainment. -/
theorem hasFireRetainment_one_intLineGraph :
    HasFireRetainment intLineGraph (fun _ ↦ 1) :=
  hasFireContainment_one_intLineGraph.hasFireRetainment connected_intLineGraph

/-- The integer line graph `SimpleGraph.intLineGraph` fails `{0}`-fire containment. -/
theorem not_hasFireContainment_zero_intLineGraph :
    ¬ HasFireContainment intLineGraph (fun _ ↦ 0) := by
  intro hcont
  obtain ⟨W, hW, hfin⟩ := (hasFireContainment_iff.mp hcont) ({0} : Set ℤ) (Set.finite_singleton 0)
  have hprot_emp : ∀ n : ℕ, fireProtected W n = ∅ := fun n ↦ by
    ext x; simp only [mem_fireProtected_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro k hk1 _; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hW.1 k hk1))]; simp
  have hburnt_nat : ∀ n : ℕ, (n : ℤ) ∈ fireBurnt intLineGraph W {0} n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [fireBurnt_succ, hprot_emp (n + 1), Set.sdiff_empty]
      by_cases hmem : ((n + 1 : ℕ) : ℤ) ∈ fireBurnt intLineGraph W {0} n
      · exact Or.inl hmem
      · refine Or.inr (mem_outerVertexBoundary_iff.mpr ⟨hmem, (n : ℤ), ih, ?_⟩)
        rw [intLineGraph_adj, show (n : ℤ) - ((n + 1 : ℕ) : ℤ) = -1 by push_cast; ring]; norm_num
  have hsub : Set.range (fun n : ℕ ↦ (n : ℤ)) ⊆ fireTotalBurnt intLineGraph W {0} := by
    rintro _ ⟨n, rfl⟩; exact fireBurnt_subset_fireTotalBurnt intLineGraph W {0} n (hburnt_nat n)
  exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub hfin

/-- The complete graph `⊤ : SimpleGraph ℕ` fails `{C}`-fire containment for every `C : ℕ`. -/
theorem not_hasFireContainment_const_top_nat (C : ℕ) :
    ¬ HasFireContainment (⊤ : SimpleGraph ℕ) (fun _ ↦ C) := by
  intro hcont
  obtain ⟨W, _, hfin⟩ := (hasFireContainment_iff.mp hcont) ({0} : Set ℕ) (Set.finite_singleton 0)
  have hsub : ({0}ᶜ \ (W 1 : Set ℕ)) ⊆ fireTotalBurnt (⊤ : SimpleGraph ℕ) W {0} := fun x hx ↦ by
    refine fireBurnt_subset_fireTotalBurnt (⊤ : SimpleGraph ℕ) W {0} 1 ?_
    rw [fireBurnt_succ, fireBurnt_zero]
    refine Or.inr ⟨mem_outerVertexBoundary_iff.mpr ⟨hx.1, 0, rfl, fun h ↦ hx.1 h.symm⟩, ?_⟩
    intro hxp; obtain ⟨k, hk1, hkle, hxk⟩ := mem_fireProtected_iff.mp hxp
    obtain rfl : k = 1 := by omega
    exact hx.2 hxk
  have hinf : ({0}ᶜ \ (W 1 : Set ℕ)).Infinite :=
    ((Set.finite_singleton 0).infinite_compl).sdiff (W 1).finite_toSet
  exact (hinf.mono hsub) hfin

end FirefighterWitnesses

end PaperLib.SimpleGraph
