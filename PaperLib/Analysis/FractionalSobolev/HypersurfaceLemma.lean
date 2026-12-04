module

public import PaperLib.Analysis.FractionalSobolev.NonlocalMeanCurvature

import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter

/-!
# Cabré–Cozzi–Csató Hypersurface Level-Set Lemma

This module establishes the dyadic level-set decomposition on hypersurfaces
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))` and the Cabré–Cozzi–Csató nonlocal mean-curvature / Gagliardo
energy lower bound for dyadic superlevel measures on boundaries of open convex sets. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.MeasureTheory.dyadicSuperlevel`, `PaperLib.MeasureTheory.dyadicLayer`,
  `PaperLib.MeasureTheory.dyadicSuperlevelMeasure`, `PaperLib.MeasureTheory.dyadicLayerMeasure`:
  dyadic superlevel sets `{x ∈ M | 2 ^ i < u x}`, dyadic layers
  `{x ∈ M | 2 ^ i < u x ∧ u x ≤ 2 ^ (i + 1)}`, and their `μHE[n]` measures.
* `PaperLib.MeasureTheory.dyadicLayer_pairwiseDisjoint`,
  `PaperLib.MeasureTheory.iUnion_dyadicLayer_eq_pos`,
  `PaperLib.MeasureTheory.iUnion_ge_dyadicLayer_eq_dyadicSuperlevel`,
  `PaperLib.MeasureTheory.dyadicSuperlevelMeasure_eq_tsum_dyadicLayerMeasure`:
  decomposition and measurability APIs for dyadic level sets.
* `PaperLib.MeasureTheory.dyadicSuperlevelMeasure_eq_zero_of_le`,
  `PaperLib.MeasureTheory.dyadicSuperlevelMeasure_lt_top_of_bounded`:
  finiteness and upper cutoff vanishing on convex boundaries.
* `PaperLib.MeasureTheory.cabreCozziCsato_lemma4_3`,
  `PaperLib.MeasureTheory.tsum_two_pow_mul_dyadicSuperlevelMeasure_le_energy`:
  Cabré–Cozzi–Csató hypersurface level-set inequality and its critical-exponent consequence.

## References

* X. Cabré, M. Cozzi, and G. Csató (hypersurface dyadic level-set energy lemma); cf.
  X. Cabré and M. Cozzi, *A gradient estimate for nonlocal minimal graphs*, Duke Math. J. **168**
  (2019), no. 11, `doi:10.1215/00127094-2018-0052`.
* L. Caffarelli, J.-M. Roquejoffre, and O. Savin, *Nonlocal minimal surfaces*, Comm. Pure Appl.
  Math. (2010), `doi:10.1002/cpa.20331`.
* L. Caffarelli and E. Valdinoci, *Uniform estimates and limiting arguments for nonlocal minimal
  surfaces*, Calc. Var. Partial Differential Equations (2010), `doi:10.1007/s00526-010-0359-6`.
* R. L. Frank and R. Seiringer, *Non-linear ground state representations and sharp Hardy
  inequalities*, J. Funct. Anal. (2008), `doi:10.1016/j.jfa.2008.05.015`.
* V. Maz'ya, *Sobolev Spaces*, Springer (2011), `doi:10.1007/978-3-642-15564-2`.
-/

public section

noncomputable section

open Filter Metric Module Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-! ### 1. Dyadic level sets and their Hausdorff measures -/

section DyadicLevelSets

variable {E : Type*}

/-- The `i`-th dyadic superlevel set `{x ∈ M | (2 : ℝ) ^ i < u x}` of `u : E → ℝ` on `M`. -/
def dyadicSuperlevel (M : Set E) (u : E → ℝ) (i : ℤ) : Set E :=
  {x ∈ M | (2 : ℝ) ^ i < u x}

/-- Unfolding lemma for `dyadicSuperlevel`. -/
theorem dyadicSuperlevel_def (M : Set E) (u : E → ℝ) (i : ℤ) :
    dyadicSuperlevel M u i = {x ∈ M | (2 : ℝ) ^ i < u x} := by
  rw [dyadicSuperlevel]

@[simp, grind =]
theorem mem_dyadicSuperlevel {M : Set E} {u : E → ℝ} {i : ℤ} {x : E} :
    x ∈ dyadicSuperlevel M u i ↔ x ∈ M ∧ (2 : ℝ) ^ i < u x := by
  rw [dyadicSuperlevel_def, mem_ofPred_eq]

/-- The `i`-th dyadic layer `{x ∈ M | (2 : ℝ) ^ i < u x ∧ u x ≤ (2 : ℝ) ^ (i + 1)}`
of `u` on `M`. -/
def dyadicLayer (M : Set E) (u : E → ℝ) (i : ℤ) : Set E :=
  {x ∈ M | (2 : ℝ) ^ i < u x ∧ u x ≤ (2 : ℝ) ^ (i + 1)}

/-- Unfolding lemma for `dyadicLayer`. -/
theorem dyadicLayer_def (M : Set E) (u : E → ℝ) (i : ℤ) :
    dyadicLayer M u i = {x ∈ M | (2 : ℝ) ^ i < u x ∧ u x ≤ (2 : ℝ) ^ (i + 1)} := by
  rw [dyadicLayer]

@[simp, grind =]
theorem mem_dyadicLayer {M : Set E} {u : E → ℝ} {i : ℤ} {x : E} :
    x ∈ dyadicLayer M u i ↔ x ∈ M ∧ (2 : ℝ) ^ i < u x ∧ u x ≤ (2 : ℝ) ^ (i + 1) := by
  rw [dyadicLayer_def, mem_ofPred_eq]

/-- Every dyadic superlevel set `dyadicSuperlevel M u i` is a subset of `M`. -/
theorem dyadicSuperlevel_subset (M : Set E) (u : E → ℝ) (i : ℤ) :
    dyadicSuperlevel M u i ⊆ M :=
  fun _ hx ↦ (mem_dyadicSuperlevel.mp hx).1

/-- Every dyadic layer `dyadicLayer M u i` is a subset of `M`. -/
theorem dyadicLayer_subset (M : Set E) (u : E → ℝ) (i : ℤ) :
    dyadicLayer M u i ⊆ M :=
  fun _ hx ↦ (mem_dyadicLayer.mp hx).1

/-- Every dyadic layer `dyadicLayer M u i` is contained in `dyadicSuperlevel M u i`. -/
theorem dyadicLayer_subset_dyadicSuperlevel (M : Set E) (u : E → ℝ) (i : ℤ) :
    dyadicLayer M u i ⊆ dyadicSuperlevel M u i :=
  fun _ hx ↦ let h := mem_dyadicLayer.mp hx; mem_dyadicSuperlevel.mpr ⟨h.1, h.2.1⟩

/-- The `i`-th dyadic layer is the set difference of consecutive dyadic superlevel sets. -/
theorem dyadicLayer_eq_sdiff (M : Set E) (u : E → ℝ) (i : ℤ) :
    dyadicLayer M u i = dyadicSuperlevel M u i \ dyadicSuperlevel M u (i + 1) := by
  ext x
  simp only [mem_dyadicLayer, Set.mem_sdiff, mem_dyadicSuperlevel, not_and, not_lt]
  exact ⟨fun ⟨hxM, h1, h2⟩ ↦ ⟨⟨hxM, h1⟩, fun _ ↦ h2⟩,
    fun ⟨⟨hxM, h1⟩, h2⟩ ↦ ⟨hxM, h1, h2 hxM⟩⟩

/-- Dyadic superlevel sets decrease monotonically in the level index `i : ℤ`. -/
theorem dyadicSuperlevel_antitone (M : Set E) (u : E → ℝ) :
    Antitone (dyadicSuperlevel M u) := by
  intro i j hij x hx
  rw [mem_dyadicSuperlevel] at hx ⊢
  refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
  exact zpow_le_zpow_right₀ one_le_two hij

/-- Distinct dyadic layers `dyadicLayer M u i` are pairwise disjoint. -/
theorem dyadicLayer_pairwiseDisjoint (M : Set E) (u : E → ℝ) :
    Pairwise (Function.onFun Disjoint (dyadicLayer M u)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [mem_dyadicLayer] at hxi hxj
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hxi.2.2, hxj.2.1]
  · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hxj.2.2, hxi.2.1]

private lemma exists_zpow_two_lt_le {t : ℝ} (ht : 0 < t) :
    ∃ i : ℤ, (2 : ℝ) ^ i < t ∧ t ≤ (2 : ℝ) ^ (i + 1) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt t⁻¹ one_lt_two
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt t one_lt_two
  have hlow : (2 : ℝ) ^ (-(N : ℤ)) < t := by
    rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (pow_pos two_pos N) ht]
    exact hN
  have hhigh : t < (2 : ℝ) ^ (M : ℤ) := by
    rw [zpow_natCast]
    exact hM
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) M).filter fun i ↦ (2 : ℝ) ^ i < t
  have hSne : S.Nonempty := ⟨-(N : ℤ), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlow⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
  by_contra hgt
  push Not at hgt
  set m : ℤ := S.max' hSne
  have hm_mem : m ∈ Finset.Icc (-(N : ℤ)) M :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
  have hm1_le : m + 1 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hMle : M ≤ m := by omega
    have : t < (2 : ℝ) ^ m := hhigh.trans_le (zpow_le_zpow_right₀ one_le_two hMle)
    linarith [(Finset.mem_filter.mp (Finset.max'_mem S hSne)).2]
  have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hm_mem).1], hm1_le⟩, hgt⟩
  have := Finset.le_max' S (m + 1) hm1_mem
  omega

/-- The union of all dyadic layers equals the strict positivity locus `{x ∈ M | 0 < u x}`. -/
theorem iUnion_dyadicLayer_eq_pos (M : Set E) (u : E → ℝ) :
    (⋃ i : ℤ, dyadicLayer M u i) = {x ∈ M | 0 < u x} := by
  ext x
  simp only [mem_iUnion, mem_dyadicLayer, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hxM, h1, _⟩
    exact ⟨hxM, (zpow_pos two_pos i).trans h1⟩
  · rintro ⟨hxM, hpos⟩
    obtain ⟨i, h1, h2⟩ := exists_zpow_two_lt_le hpos
    exact ⟨i, hxM, h1, h2⟩

/-- The union of all dyadic layers from level `i` upward equals `dyadicSuperlevel M u i`. -/
theorem iUnion_ge_dyadicLayer_eq_dyadicSuperlevel (M : Set E) (u : E → ℝ) (i : ℤ) :
    (⋃ k ≥ i, dyadicLayer M u k) = dyadicSuperlevel M u i := by
  ext x
  simp only [mem_iUnion, mem_dyadicLayer, mem_dyadicSuperlevel, exists_prop]
  constructor
  · rintro ⟨k, hik, hxM, h1, _⟩
    refine ⟨hxM, lt_of_le_of_lt ?_ h1⟩
    exact zpow_le_zpow_right₀ one_le_two hik
  · rintro ⟨hxM, hlt⟩
    obtain ⟨k, h1, h2⟩ := exists_zpow_two_lt_le ((zpow_pos two_pos i).trans hlt)
    refine ⟨k, ?_, hxM, h1, h2⟩
    by_contra hki
    push Not at hki
    have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ i :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith

/-- If `u ≤ 2 ^ N` on `M`, every dyadic superlevel set at index `i ≥ N` is empty. -/
theorem dyadicSuperlevel_eq_empty_of_le (M : Set E) (u : E → ℝ) {N : ℤ}
    (hbound : ∀ x ∈ M, u x ≤ (2 : ℝ) ^ N) {i : ℤ} (hi : N ≤ i) :
    dyadicSuperlevel M u i = ∅ := by
  ext x
  simp only [mem_dyadicSuperlevel, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hxM
  exact (hbound x hxM).trans (zpow_le_zpow_right₀ one_le_two hi)

end DyadicLevelSets

section DyadicLevelSetMeasures

/-- The `n`-dimensional Euclidean Hausdorff measure `μHE[n]` of the `i`-th dyadic superlevel set
`dyadicSuperlevel M u i`. -/
def dyadicSuperlevelMeasure (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (i : ℤ) : ℝ≥0∞ :=
  μHE[n] (dyadicSuperlevel M u i)

/-- Unfolding lemma for `dyadicSuperlevelMeasure`. -/
theorem dyadicSuperlevelMeasure_def (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (i : ℤ) :
    dyadicSuperlevelMeasure n M u i = μHE[n] (dyadicSuperlevel M u i) := by
  rw [dyadicSuperlevelMeasure]

/-- The `n`-dimensional Euclidean Hausdorff measure `μHE[n]` of the `i`-th dyadic layer
`dyadicLayer M u i`. -/
def dyadicLayerMeasure (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (i : ℤ) : ℝ≥0∞ :=
  μHE[n] (dyadicLayer M u i)

/-- Unfolding lemma for `dyadicLayerMeasure`. -/
theorem dyadicLayerMeasure_def (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (i : ℤ) :
    dyadicLayerMeasure n M u i = μHE[n] (dyadicLayer M u i) := by
  rw [dyadicLayerMeasure]

/-- Dyadic superlevel measures `dyadicSuperlevelMeasure n M u` are antitone in `i : ℤ`. -/
theorem dyadicSuperlevelMeasure_antitone (n : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    Antitone (dyadicSuperlevelMeasure n M u) :=
  fun _ _ hij ↦ measure_mono (dyadicSuperlevel_antitone M u hij)

/-- The measure of each dyadic layer is bounded above by the corresponding superlevel measure. -/
theorem dyadicLayerMeasure_le_dyadicSuperlevelMeasure (n : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (i : ℤ) :
    dyadicLayerMeasure n M u i ≤ dyadicSuperlevelMeasure n M u i :=
  measure_mono (dyadicLayer_subset_dyadicSuperlevel M u i)

private lemma ae_eq_of_aemeasurable {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) :
    ∃ u' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Measurable u' ∧
      μHE[n] {x ∈ M | u x ≠ u' x} = 0 := by
  obtain ⟨u', hu'_meas, hu_ae⟩ := hu
  refine ⟨u', hu'_meas, ?_⟩
  rw [EventuallyEq, ae_iff] at hu_ae
  have heq : {x ∈ M | u x ≠ u' x} = {x | ¬ u x = u' x} ∩ M := by ext x; simp [and_comm]
  rwa [heq, ← Measure.restrict_apply' hM]

private lemma nullMeasurableSet_dyadicSuperlevel {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) (i : ℤ) :
    NullMeasurableSet (dyadicSuperlevel M u i) μHE[n] := by
  obtain ⟨u', hu'_meas, hnull⟩ := ae_eq_of_aemeasurable hM hu
  have hS' : MeasurableSet (dyadicSuperlevel M u' i) := by
    rw [dyadicSuperlevel_def]
    exact hM.inter (hu'_meas measurableSet_Ioi)
  refine hS'.nullMeasurableSet.congr ?_
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
    rw [mem_dyadicSuperlevel] at hx1 hx2
    refine ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
    rw [mem_dyadicSuperlevel] at hx1 hx2
    refine ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩

private lemma nullMeasurableSet_dyadicLayer {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) (i : ℤ) :
    NullMeasurableSet (dyadicLayer M u i) μHE[n] := by
  rw [dyadicLayer_eq_sdiff]
  exact (nullMeasurableSet_dyadicSuperlevel hM hu i).diff
    (nullMeasurableSet_dyadicSuperlevel hM hu (i + 1))

/-- Decomposition of `dyadicSuperlevelMeasure n M u i` as the countable sum of
`dyadicLayerMeasure n M u k` over `k ≥ i`. -/
theorem dyadicSuperlevelMeasure_eq_tsum_dyadicLayerMeasure {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) (i : ℤ) :
    dyadicSuperlevelMeasure n M u i =
      ∑' k : ℤ, if i ≤ k then dyadicLayerMeasure n M u k else 0 := by
  rw [dyadicSuperlevelMeasure_def, ← iUnion_ge_dyadicLayer_eq_dyadicSuperlevel]
  have hsub :
      (⋃ k ≥ i, dyadicLayer M u k) = ⋃ k ∈ Set.Ici i, dyadicLayer M u k := rfl
  rw [hsub, measure_biUnion₀ (Set.to_countable _)
    (fun k _ l _ hkl ↦ (dyadicLayer_pairwiseDisjoint M u hkl).aedisjoint)
    (fun k _ ↦ nullMeasurableSet_dyadicLayer hM hu k)]
  simp_rw [← dyadicLayerMeasure_def]
  rw [tsum_subtype (Set.Ici i) (dyadicLayerMeasure n M u)]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : i ≤ k
  · simp [Set.mem_Ici.mpr hk, hk]
  · simp [hk]

/-- Vanishing of `dyadicSuperlevelMeasure` above an `a.e.` upper bound `2 ^ N`. -/
theorem dyadicSuperlevelMeasure_eq_zero_of_le {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {N : ℤ}
    (hbound : ∀ᵐ x ∂(μHE[n].restrict M), u x ≤ (2 : ℝ) ^ N) {i : ℤ} (hi : N ≤ i) :
    dyadicSuperlevelMeasure n M u i = 0 := by
  rw [dyadicSuperlevelMeasure_def]
  rw [ae_iff] at hbound
  rw [Measure.restrict_apply' hM] at hbound
  refine measure_mono_null (t := {x | ¬ u x ≤ (2 : ℝ) ^ N} ∩ M) (fun x hx ↦ ?_) hbound
  rw [mem_dyadicSuperlevel] at hx
  exact ⟨not_le.mpr ((zpow_le_zpow_right₀ one_le_two hi).trans_lt hx.2), hx.1⟩

/-- Finiteness of `dyadicSuperlevelMeasure` on the frontier of an open convex set when
`frontier Ω ∩ {x | 0 < u x}` is bounded. -/
theorem dyadicSuperlevelMeasure_lt_top_of_bounded {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : Bornology.IsBounded (frontier Ω ∩ {x | 0 < u x})) (i : ℤ) :
    dyadicSuperlevelMeasure n (frontier Ω) u i < ⊤ := by
  obtain ⟨r, hr⟩ := hsupp.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hsub : dyadicSuperlevel (frontier Ω) u i ⊆ frontier Ω ∩ Metric.ball 0 r := by
    intro x hx
    rw [mem_dyadicSuperlevel] at hx
    exact ⟨hx.1, hr ⟨hx.1, (zpow_pos two_pos i).trans hx.2⟩⟩
  rw [dyadicSuperlevelMeasure_def]
  refine (measure_mono hsub).trans_lt ?_
  simpa [finrank_euclideanSpace_fin] using
    hΩ_conv.euclideanHausdorffMeasure_frontier_inter_ball_lt_top hΩ_open 0 r

/-- Compact support of `u` implies boundedness of `frontier Ω ∩ {x | 0 < u x}`. -/
theorem isBounded_frontier_inter_pos_of_hasCompactSupport {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : HasCompactSupport u) :
    Bornology.IsBounded (frontier Ω ∩ {x | 0 < u x}) :=
  hu.isBounded.subset fun _ hx ↦ subset_tsupport u (ne_of_gt hx.2)

end DyadicLevelSetMeasures

/-! ### 2. Cabré–Cozzi–Csató hypersurface level-set lemma -/

section CabreCozziCsatoLemma

private lemma ofReal_two_zpow_mul (p : ℝ) (k : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) = (2 : ℝ≥0∞) ^ (p * (k : ℝ)) := by
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma two_rpow_neg_tsum_ne_top {p : ℝ} (hp : 0 < p) :
    (∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  have hlt1 : (2 : ℝ≥0∞) ^ (-p) < 1 :=
    (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top
      (neg_lt_zero.mpr hp)).trans_eq ENNReal.rpow_zero
  exact (tsub_pos_of_lt hlt1).ne'

private lemma sum_two_rpow_le_ge (p : ℝ) (k : ℤ) :
    (∑' i : ℤ, if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) =
      ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ k - (m.1 : ℤ)) ?_ ?_ ?_
  · intro m₁ m₂ h; exact Subtype.ext (by dsimp only at h; omega)
  · intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    refine ⟨⟨(k - i).toNat, ?_⟩, by dsimp only; omega⟩
    simp only [Function.mem_support, ne_eq]
    exact pow_ne_zero _ (ENNReal.rpow_pos (by positivity) ENNReal.ofNat_ne_top).ne'
  · intro m
    have hle : k - (m.1 : ℤ) ≤ k := by omega
    simp only [hle, ↓reduceIte, sub_sub_cancel, Int.cast_natCast]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

private noncomputable def unitBallVolReal (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal

private lemma unitBallVolReal_pos (n : ℕ) : 0 < unitBallVolReal n :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

private lemma ofReal_unitBallVolReal (n : ℕ) :
    ENNReal.ofReal (unitBallVolReal n) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ENNReal.ofReal_toReal measure_ball_lt_top.ne

private noncomputable def cabreConst₁ (n : ℕ) (α s p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (α / 4) * ENNReal.ofReal (unitBallVolReal n)) ^ (s * p / α) *
    (ENNReal.ofReal (8 / unitBallVolReal n)) ^ (-(s * p) / (n : ℝ))

private noncomputable def cabreConst₂ (n : ℕ) (s p : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (-p) *
    (ENNReal.ofReal (8 / unitBallVolReal n)) ^ (-(((n : ℝ) + s * p) / (n : ℝ)))

private lemma cabreConst₁_pos_ne_top {n : ℕ} {α s p : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hp : 0 < p) : 0 < cabreConst₁ n α s p ∧ cabreConst₁ n α s p ≠ ⊤ := by
  have hω := unitBallVolReal_pos n
  have h1 : ENNReal.ofReal (α / 4) * ENNReal.ofReal (unitBallVolReal n) ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr hω).ne').ne'
  have h2 : ENNReal.ofReal (α / 4) * ENNReal.ofReal (unitBallVolReal n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h3 : ENNReal.ofReal (8 / unitBallVolReal n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h1) h2).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h3) ENNReal.ofReal_ne_top).ne',
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) h2)
      (ENNReal.rpow_ne_top_of_ne_zero h3 ENNReal.ofReal_ne_top)⟩

private lemma cabreConst₂_pos_ne_top {n : ℕ} {p : ℝ} (s : ℝ) :
    0 < cabreConst₂ n s p ∧ cabreConst₂ n s p ≠ ⊤ := by
  have hω := unitBallVolReal_pos n
  have h3 : ENNReal.ofReal (8 / unitBallVolReal n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h3) ENNReal.ofReal_ne_top).ne',
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
      (ENNReal.rpow_ne_top_of_ne_zero h3 ENNReal.ofReal_ne_top)⟩

private lemma pointwise_dyadic_level_bound {n : ℕ} (hn : 0 < n) {α s p : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hp : 0 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict (frontier Ω)))
    (hsupp : Bornology.IsBounded (frontier Ω ∩ {x | 0 < u x}))
    {k i : ℤ} (hik : i ≤ k)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ dyadicLayer (frontier Ω) u k)
    (ha_ne : dyadicSuperlevelMeasure n (frontier Ω) u (i - 1) ≠ 0) :
    let C : ℝ≥0∞ := max (cabreConst₁ n α s p)⁻¹ (cabreConst₂ n s p)⁻¹
    ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
        (dyadicSuperlevelMeasure n (frontier Ω) u (i - 1)) ^ (-(s * p) / (n : ℝ)) ≤
      C * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) *
        ((∫⁻ y in frontier Ω,
          (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
          ∂μHE[n]) +
          (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p) := by
  intro C
  set ω : ℝ := unitBallVolReal n
  set c₁ : ℝ≥0∞ := cabreConst₁ n α s p
  set c₂ : ℝ≥0∞ := cabreConst₂ n s p
  set a : ℤ → ℝ≥0∞ := dyadicSuperlevelMeasure n (frontier Ω) u
  have hω_pos : 0 < ω := unitBallVolReal_pos n
  have hω_eq : ENNReal.ofReal ω = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ofReal_unitBallVolReal n
  have ha_lt : a (i - 1) < ⊤ := dyadicSuperlevelMeasure_lt_top_of_bounded hΩ_open hΩ_conv hsupp _
  have ha_pos : 0 < (a (i - 1)).toReal := ENNReal.toReal_pos ha_ne ha_lt.ne
  have ha_eq : ENNReal.ofReal (a (i - 1)).toReal = a (i - 1) := ENNReal.ofReal_toReal ha_lt.ne
  set r : ℝ := (8 * (a (i - 1)).toReal / ω) ^ (1 / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_rpow (t : ℝ) : (ENNReal.ofReal r) ^ t =
      (ENNReal.ofReal (8 / ω)) ^ (t / (n : ℝ)) * (a (i - 1)) ^ (t / (n : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hr_pos]
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      show 8 * (a (i - 1)).toReal / ω = (8 / ω) * (a (i - 1)).toReal by ring,
      Real.mul_rpow (by positivity) ha_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_pos ha_pos, ha_eq]
  have hball_vol :
      (1 / 4 : ℝ≥0∞) * volume (Metric.ball x r) = ENNReal.ofReal r * (2 * a (i - 1)) := by
    have hrn : (ENNReal.ofReal r) ^ n = ENNReal.ofReal (8 * (a (i - 1)).toReal / ω) := by
      rw [← ENNReal.rpow_natCast, ENNReal.ofReal_rpow_of_pos hr_pos]
      congr 1; dsimp only [r]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have h8a : ENNReal.ofReal (8 * (a (i - 1)).toReal / ω) * ENNReal.ofReal ω = 8 * a (i - 1) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hω_pos.ne',
        ENNReal.ofReal_mul (by positivity), ha_eq]
      norm_num
    have h148 : (1 / 4 : ℝ≥0∞) * 8 = 2 := by
      rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ← mul_assoc, ENNReal.div_mul_cancel (by simp)
        (by simp), one_mul]
    rw [Measure.addHaar_ball volume x hr_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr_pos.le, ← hω_eq, pow_succ', hrn, mul_assoc, h8a]
    calc (1 / 4 : ℝ≥0∞) * (ENNReal.ofReal r * (8 * a (i - 1)))
        = ENNReal.ofReal r * (((1 / 4 : ℝ≥0∞) * 8) * a (i - 1)) := by ring
      _ = ENNReal.ofReal r * (2 * a (i - 1)) := by rw [h148]
  rw [mem_dyadicLayer] at hx
  have hpowk : ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) ≤ (ENNReal.ofReal (u x)) ^ p := by
    have h1 : (2 : ℝ) ^ (p * (k : ℝ)) = ((2 : ℝ) ^ k) ^ p := by
      rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm]
    rw [h1, ← ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos k)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.2.1.le) hp.le
  let F_x := ∫⁻ y in frontier Ω,
    (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n]
  let G_x := (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p
  have hk_bound : ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) ≤
      C * (F_x + G_x) := by
    by_cases hvol : volume (Ω ∩ Metric.ball x r) ≤ (1 / 4 : ℝ≥0∞) * volume (Metric.ball x r)
    · obtain ⟨hc1_pos, hc1_top⟩ := cabreConst₁_pos_ne_top (n := n) hα hs hp
      have hcurv := nonlocalMeanCurvature_ge_of_volume_inter_ball_le
        hΩ_open hΩ_conv hα hr_pos hx.1 hvol
      rw [← hω_eq] at hcurv
      have hrpow := ENNReal.rpow_le_rpow hcurv (show 0 ≤ s * p / α by positivity)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos hr_pos _), ← Real.rpow_mul hr_pos.le,
        show -α * (s * p / α) = -(s * p) by field_simp [hα.ne'],
        ← ENNReal.ofReal_rpow_of_pos hr_pos, hr_rpow (-(s * p)), ← mul_assoc] at hrpow
      have hprod : c₁ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
          (a (i - 1)) ^ (-(s * p) / (n : ℝ))) ≤ G_x := by
        calc c₁ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
            = (c₁ * (a (i - 1)) ^ (-(s * p) / (n : ℝ))) *
                ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) := by ring
          _ ≤ G_x := mul_le_mul' hrpow hpowk
      calc ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          = c₁⁻¹ * (c₁ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
              (a (i - 1)) ^ (-(s * p) / (n : ℝ)))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc1_pos.ne' hc1_top, one_mul]
        _ ≤ C * (F_x + G_x) := mul_le_mul' (le_max_left _ _) (hprod.trans le_add_self)
    · obtain ⟨hc2_pos, hc2_top⟩ := cabreConst₂_pos_ne_top (n := n) (p := p) s
      have hgt : ENNReal.ofReal r * (2 * a (i - 1)) < volume (Ω ∩ Metric.ball x r) := by
        rw [← hball_vol]; exact lt_of_not_ge hvol
      have hmul_le := hgt.le.trans
        (volume_inter_ball_le_mul_hausdorffMeasure_frontier_inter_ball hΩ_open hΩ_conv hx.1 r)
      have hfront_ge : 2 * a (i - 1) ≤ μHE[n] (frontier Ω ∩ Metric.ball x r) :=
        (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr_pos).ne'
          ENNReal.ofReal_ne_top).mp hmul_le
      set T : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        (frontier Ω \ dyadicSuperlevel (frontier Ω) u (i - 1)) ∩ Metric.ball x r
      have hcov : frontier Ω ∩ Metric.ball x r ⊆ T ∪ dyadicSuperlevel (frontier Ω) u (i - 1) := by
        intro y hy
        by_cases hyA : y ∈ dyadicSuperlevel (frontier Ω) u (i - 1)
        · exact Or.inr hyA
        · exact Or.inl ⟨⟨hy.1, hyA⟩, hy.2⟩
      have hsum : a (i - 1) + a (i - 1) ≤ μHE[n] T + a (i - 1) := by
        calc a (i - 1) + a (i - 1) = 2 * a (i - 1) := (two_mul _).symm
          _ ≤ μHE[n] (frontier Ω ∩ Metric.ball x r) := hfront_ge
          _ ≤ μHE[n] (T ∪ dyadicSuperlevel (frontier Ω) u (i - 1)) := measure_mono hcov
          _ ≤ μHE[n] T + a (i - 1) := measure_union_le _ _
      have hT_ge : a (i - 1) ≤ μHE[n] T := (ENNReal.add_le_add_iff_right ha_lt.ne).mp hsum
      have hT_null : NullMeasurableSet T μHE[n] :=
        (isClosed_frontier.measurableSet.nullMeasurableSet.diff
          (nullMeasurableSet_dyadicSuperlevel isClosed_frontier.measurableSet hu (i - 1))).inter
          measurableSet_ball.nullMeasurableSet
      set B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
        (ENNReal.ofReal r) ^ (-((n : ℝ) + s * p))
      have hpt_T : ∀ y ∈ T, B ≤ (ENNReal.ofReal |u x - u y|) ^ p /
          (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) := by
        intro y hy
        have hy_le : u y ≤ (2 : ℝ) ^ (i - 1) := by
          have hyA := hy.1.2
          rw [mem_dyadicSuperlevel] at hyA; push Not at hyA; exact hyA hy.1.1
        have hi1_le : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ (k - 1) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        have h2k1 : (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
          rw [← two_mul]
          conv_lhs => arg 1; rw [← zpow_one (2 : ℝ)]
          rw [← zpow_add₀ two_ne_zero]; congr 1; ring
        have hdiff : (2 : ℝ) ^ (k - 1) ≤ |u x - u y| :=
          (show (2 : ℝ) ^ (k - 1) ≤ u x - u y by linarith [hx.2.1, hy_le, hi1_le]).trans
            (le_abs_self _)
        have hnum : (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) ≤
            (ENNReal.ofReal |u x - u y|) ^ p := by
          have hpow_eq : (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) =
              (ENNReal.ofReal ((2 : ℝ) ^ (k - 1))) ^ p := by
            rw [ofReal_two_zpow_mul, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
              ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast (2 : ℝ) (k - 1),
              ← Real.rpow_mul zero_le_two, ← ENNReal.ofReal_rpow_of_pos two_pos,
              ENNReal.ofReal_ofNat]
            congr 1; push_cast; ring
          rw [hpow_eq]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiff) hp.le
        have hdist : ‖x - y‖ ≤ r := by
          have hball := hy.2; rw [mem_ball, dist_comm, dist_eq_norm] at hball; exact hball.le
        have hden : (ENNReal.ofReal r) ^ (-((n : ℝ) + s * p)) ≤
            ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))⁻¹ := by
          rw [ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist) (by positivity))
        rw [div_eq_mul_inv]
        exact mul_le_mul' hnum hden
      have hint_ge : B * a (i - 1) ≤ F_x := by
        calc B * a (i - 1) ≤ B * μHE[n] T := by gcongr
          _ = ∫⁻ _ in T, B ∂μHE[n] := (setLIntegral_const T B).symm
          _ ≤ ∫⁻ y in T, (ENNReal.ofReal |u x - u y|) ^ p /
                (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n] := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem₀ hT_null] with y hy
              exact hpt_T y hy
          _ ≤ F_x := lintegral_mono_set (fun _ hy ↦ hy.1.1)
      have ha_comb : (a (i - 1)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) * a (i - 1) =
          (a (i - 1)) ^ (-(s * p) / (n : ℝ)) := by
        conv_lhs => rhs; rw [← ENNReal.rpow_one (a (i - 1))]
        rw [← ENNReal.rpow_add _ _ ha_ne ha_lt.ne]
        congr 1; field_simp [hn_pos.ne']; ring
      have hBa : B * a (i - 1) = c₂ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
          (a (i - 1)) ^ (-(s * p) / (n : ℝ))) := by
        dsimp only [B, c₂]
        rw [hr_rpow (-((n : ℝ) + s * p))]
        have hneg : -((n : ℝ) + s * p) / (n : ℝ) = -(((n : ℝ) + s * p) / (n : ℝ)) := by ring
        rw [hneg]
        calc _ = (2 : ℝ≥0∞) ^ (-p) *
              (ENNReal.ofReal (8 / ω)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) *
              (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
                ((a (i - 1)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) * a (i - 1))) := by ring
          _ = _ := by rw [ha_comb]; rfl
      rw [hBa] at hint_ge
      calc ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          = c₂⁻¹ * (c₂ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
              (a (i - 1)) ^ (-(s * p) / (n : ℝ)))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc2_pos.ne' hc2_top, one_mul]
        _ ≤ C * (F_x + G_x) := mul_le_mul' (le_max_right _ _) (hint_ge.trans le_self_add)
  have hsplit : (2 : ℝ≥0∞) ^ (p * (i : ℝ)) =
      (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (2 : ℝ≥0∞) ^ (p * (k : ℝ)) := by
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    congr 1; push_cast; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
      = (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))) := by
        rw [ofReal_two_zpow_mul, hsplit, mul_assoc, ofReal_two_zpow_mul]
    _ ≤ (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (C * (F_x + G_x)) := by gcongr
    _ = C * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (F_x + G_x) := by ring

/-- **Cabré–Cozzi–Csató hypersurface level-set lemma.** For `n ≥ 1`, `α > 0`, `s > 0`, `p > 0`,
there exists a universal constant `c > 0` depending only on `n`, `α`, `s`, `p` such that for any
open convex set `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` and any a.e. measurable function `u` on
`frontier Ω` whose positive set `frontier Ω ∩ {x | 0 < u x}` is bounded, the dyadic superlevel
measures `a i := dyadicSuperlevelMeasure n (frontier Ω) u i` satisfy
`c * ∑' i : ℤ, (if a (i - 1) ≠ 0 then 2 ^ (p * i) * (a (i - 1)) ^ (-(s * p) / n) * a i else 0)
  ≤ (1 / 2) * gagliardoEnergy n (frontier Ω) s p u
    + ∫⁻ x in frontier Ω, (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p`.
-/
theorem cabreCozziCsato_lemma4_3 {n : ℕ} (hn : 0 < n) {α s p : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hp : 0 < p) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          AEMeasurable u (μHE[n].restrict (frontier Ω)) →
          Bornology.IsBounded (frontier Ω ∩ {x | 0 < u x}) →
          let a := dyadicSuperlevelMeasure n (frontier Ω) u
          c * (∑' i : ℤ, if a (i - 1) ≠ 0 then
                ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
              else 0) ≤
            (1 / 2 : ℝ≥0∞) * gagliardoEnergy n (frontier Ω) s p u +
              ∫⁻ x in frontier Ω,
                (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p
                ∂μHE[n] := by
  obtain ⟨hc1_pos, hc1_top⟩ := cabreConst₁_pos_ne_top (n := n) hα hs hp
  obtain ⟨hc2_pos, hc2_top⟩ := cabreConst₂_pos_ne_top (n := n) (p := p) s
  let C : ℝ≥0∞ := max (cabreConst₁ n α s p)⁻¹ (cabreConst₂ n s p)⁻¹
  let S : ℝ≥0∞ := ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m
  let c : ℝ≥0∞ := (2 * C * S)⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le (ENNReal.inv_pos.mpr hc1_top) (le_max_left _ _)
  have hC_top : C ≠ ⊤ := max_lt (ENNReal.inv_lt_top.mpr hc1_pos)
    (ENNReal.inv_lt_top.mpr hc2_pos) |>.ne
  have hS_pos : 0 < S :=
    lt_of_lt_of_le zero_lt_one ((pow_zero _).symm.trans_le
      (le_tsum (fun m : ℕ ↦ ((2 : ℝ≥0∞) ^ (-p)) ^ m) 0))
  have hS_top : S ≠ ⊤ := two_rpow_neg_tsum_ne_top hp
  have hc_pos : 0 < c := ENNReal.inv_pos.mpr
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC_top) hS_top)
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.mul_pos (ENNReal.mul_pos (by norm_num) hC_pos.ne').ne' hS_pos.ne').ne'
  refine ⟨c, hc_pos, hc_top, fun Ω hΩ_open hΩ_conv u hu hsupp ↦ ?_⟩
  dsimp only
  set a : ℤ → ℝ≥0∞ := dyadicSuperlevelMeasure n (frontier Ω) u
  set d : ℤ → ℝ≥0∞ := dyadicLayerMeasure n (frontier Ω) u
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x ↦
    ∫⁻ y in frontier Ω,
      (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n]
  let G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x ↦
    (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p
  have hlayer_bound : ∀ k : ℤ,
      d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        else 0) ≤
        C * S * (∫⁻ x in dyadicLayer (frontier Ω) u k, F x ∂μHE[n] +
          ∫⁻ x in dyadicLayer (frontier Ω) u k, G x ∂μHE[n]) := by
    intro k
    have hpt_sum : ∀ x ∈ dyadicLayer (frontier Ω) u k,
        (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ≤ C * S * (F x + G x) := by
      intro x hx
      have hterm : ∀ i : ℤ,
          (if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ≤
          (if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
            (C * (F x + G x)) := by
        intro i
        by_cases hik : i ≤ k
        · by_cases ha_ne : a (i - 1) ≠ 0
          · simp only [hik, eq_true ha_ne, and_self, ite_true]
            have hpt := pointwise_dyadic_level_bound hn hα hs hp hΩ_open hΩ_conv hu hsupp
              hik hx ha_ne
            change _ ≤ C * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (F x + G x) at hpt
            exact hpt.trans_eq (by rw [mul_comm C, mul_assoc])
          · simp [hik, ha_ne]
        · simp [hik]
      calc _ ≤ ∑' i : ℤ, (if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
              (C * (F x + G x)) := tsum_le_tsum hterm
        _ = (∑' i : ℤ, if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
              (C * (F x + G x)) := ENNReal.tsum_mul_right
        _ = C * S * (F x + G x) := by
            rw [sum_two_rpow_le_ge p k]
            change S * (C * (F x + G x)) = C * S * (F x + G x); ring
    have hDk_null : NullMeasurableSet (dyadicLayer (frontier Ω) u k) μHE[n] :=
      nullMeasurableSet_dyadicLayer isClosed_frontier.measurableSet hu k
    have hint : ∫⁻ x in dyadicLayer (frontier Ω) u k,
        (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ∂μHE[n] ≤
        ∫⁻ x in dyadicLayer (frontier Ω) u k, C * S * (F x + G x) ∂μHE[n] := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem₀ hDk_null] with x hx
      exact hpt_sum x hx
    rw [setLIntegral_const, ← dyadicLayerMeasure_def, mul_comm _ (d k), lintegral_const_mul' _ _
      (ENNReal.mul_ne_top hC_top hS_top), lintegral_add_right'] at hint
    · exact hint
    · refine ((measurable_nonlocalMeanCurvatureSymm hΩ_open.measurableSet α).pow_const
        (s * p / α) |>.aemeasurable.congr ?_).mul ?_
      · filter_upwards [ae_restrict_mem₀ hDk_null] with x hx
        rw [nonlocalMeanCurvature_eq_symm_of_convex hΩ_open hΩ_conv hα (mem_dyadicLayer.mp hx).1]
      · exact ((hu.mono_measure (Measure.restrict_mono (dyadicLayer_subset _ _ k)
          le_rfl)).ennreal_ofReal).pow_const p
  have hlhs_eq :
      (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0) =
      ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        else 0) := by
    calc (∑' i : ℤ, if a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
          else 0)
        = ∑' i : ℤ, ∑' k : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            d k * (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
          else 0 := by
          refine tsum_congr fun i ↦ ?_
          by_cases ha_ne : a (i - 1) ≠ 0
          · simp only [eq_true ha_ne, ite_true, and_true]
            have ha_tsum := dyadicSuperlevelMeasure_eq_tsum_dyadicLayerMeasure
              isClosed_frontier.measurableSet hu i
            change a i = ∑' k : ℤ, if i ≤ k then d k else 0 at ha_tsum
            rw [ha_tsum, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            by_cases hik : i ≤ k <;> simp [hik, mul_comm]
          · simp [ha_ne]
      _ = ∑' k : ℤ, ∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            d k * (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
          else 0 := tsum_comm
      _ = ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) := by
          refine tsum_congr fun k ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i ↦ ?_
          split_ifs <;> [rfl; exact (mul_zero _).symm]
  obtain ⟨u', hu'_meas, hnull⟩ := ae_eq_of_aemeasurable isClosed_frontier.measurableSet hu
  have hD_ae : ∀ k : ℤ, dyadicLayer (frontier Ω) u k =ᵐ[μHE[n]]
      dyadicLayer (frontier Ω) u' k := by
    intro k; rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
      rw [mem_dyadicLayer] at hx1 hx2
      exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
      rw [mem_dyadicLayer] at hx1 hx2
      exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩
  have hD'_meas : ∀ k : ℤ, MeasurableSet (dyadicLayer (frontier Ω) u' k) := fun k ↦ by
    rw [dyadicLayer_def]
    exact isClosed_frontier.measurableSet.inter
      ((hu'_meas measurableSet_Ioi).inter (hu'_meas measurableSet_Iic))
  have hsum_set (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
      (∑' k : ℤ, ∫⁻ x in dyadicLayer (frontier Ω) u k, φ x ∂μHE[n]) ≤
        ∫⁻ x in frontier Ω, φ x ∂μHE[n] := by
    calc (∑' k : ℤ, ∫⁻ x in dyadicLayer (frontier Ω) u k, φ x ∂μHE[n])
        = ∑' k : ℤ, ∫⁻ x in dyadicLayer (frontier Ω) u' k, φ x ∂μHE[n] :=
          tsum_congr fun k ↦ setLIntegral_congr (hD_ae k)
      _ = ∫⁻ x in ⋃ k : ℤ, dyadicLayer (frontier Ω) u' k, φ x ∂μHE[n] :=
          (lintegral_iUnion hD'_meas (dyadicLayer_pairwiseDisjoint _ _) φ).symm
      _ ≤ ∫⁻ x in frontier Ω, φ x ∂μHE[n] :=
          lintegral_mono_set (iUnion_subset fun k ↦ dyadicLayer_subset _ _ k)
  have hsum_k :
      (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0) ≤
        C * S * (gagliardoEnergy n (frontier Ω) s p u + ∫⁻ x in frontier Ω, G x ∂μHE[n]) := by
    calc _ = ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
            else 0) := hlhs_eq
      _ ≤ ∑' k : ℤ, C * S * (∫⁻ x in dyadicLayer (frontier Ω) u k, F x ∂μHE[n] +
            ∫⁻ x in dyadicLayer (frontier Ω) u k, G x ∂μHE[n]) := tsum_le_tsum hlayer_bound
      _ = C * S * ((∑' k : ℤ, ∫⁻ x in dyadicLayer (frontier Ω) u k, F x ∂μHE[n]) +
            ∑' k : ℤ, ∫⁻ x in dyadicLayer (frontier Ω) u k, G x ∂μHE[n]) := by
          rw [ENNReal.tsum_mul_left, tsum_add]
      _ ≤ C * S * (gagliardoEnergy n (frontier Ω) s p u +
            ∫⁻ x in frontier Ω, G x ∂μHE[n]) := by
          have hF : (∑' k : ℤ, ∫⁻ x in dyadicLayer (frontier Ω) u k, F x ∂μHE[n]) ≤
              gagliardoEnergy n (frontier Ω) s p u :=
            (hsum_set F).trans_eq (gagliardoEnergy_def _ _ _ _ _).symm
          have hG := hsum_set G
          gcongr
  have hcCS : c * (C * S) = 1 / 2 := by
    dsimp only [c]
    rw [show 2 * C * S = 2 * (C * S) by ring,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.mul_pos hC_pos.ne' hS_pos.ne').ne'
        (ENNReal.mul_ne_top hC_top hS_top), mul_one, one_div]
  calc c * (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0)
      ≤ c * (C * S * (gagliardoEnergy n (frontier Ω) s p u +
          ∫⁻ x in frontier Ω, G x ∂μHE[n])) := by gcongr
    _ = (1 / 2 : ℝ≥0∞) * gagliardoEnergy n (frontier Ω) s p u +
          (1 / 2 : ℝ≥0∞) * ∫⁻ x in frontier Ω, G x ∂μHE[n] := by
        rw [← mul_assoc, hcCS, mul_add]
    _ ≤ (1 / 2 : ℝ≥0∞) * gagliardoEnergy n (frontier Ω) s p u +
          ∫⁻ x in frontier Ω, G x ∂μHE[n] := by
        gcongr
        calc (1 / 2 : ℝ≥0∞) * ∫⁻ x in frontier Ω, G x ∂μHE[n]
            ≤ 1 * ∫⁻ x in frontier Ω, G x ∂μHE[n] := by gcongr; norm_num
          _ = ∫⁻ x in frontier Ω, G x ∂μHE[n] := one_mul _

/-- **Critical-exponent dyadic level-set energy bound** combining
`PaperLib.MeasureTheory.cabreCozziCsato_lemma4_3` with
`PaperLib.ENNReal.tsum_two_pow_mul_rpow_le_prev`. For `α > 0`, `s > 0`, `p > 0` with `s * p < n`,
there exists a universal constant `c > 0` depending only on `n`, `α`, `s`, `p` such that for any
open convex `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` and any `a.e.` measurable function `u` on
`frontier Ω` bounded above a.e. with bounded positive set `frontier Ω ∩ {x | 0 < u x}`,
`c * ∑' i : ℤ, ENNReal.ofReal (2 ^ (p * i)) * a_i ^ ((n - s * p) / n)`
(with `a_i = dyadicSuperlevelMeasure n (frontier Ω) u i`) is bounded by
`(1 / 2) * gagliardoEnergy n (frontier Ω) s p u + ∫⁻ x in frontier Ω, H_α(x)^(sp/α) * u(x)^p`. -/
theorem tsum_two_pow_mul_dyadicSuperlevelMeasure_le_energy {n : ℕ} {α s p : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          AEMeasurable u (μHE[n].restrict (frontier Ω)) →
          (∃ K : ℝ, ∀ᵐ x ∂(μHE[n].restrict (frontier Ω)), u x ≤ K) →
          Bornology.IsBounded (frontier Ω ∩ {x | 0 < u x}) →
          c * (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
                (dyadicSuperlevelMeasure n (frontier Ω) u i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ≤
            (1 / 2 : ℝ≥0∞) * gagliardoEnergy n (frontier Ω) s p u +
              ∫⁻ x in frontier Ω,
                (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p
                ∂μHE[n] := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; norm_num at hsp
    linarith [_root_.mul_pos hs hp]
  obtain ⟨c₀, hc₀_pos, hc₀_top, hc₀⟩ := cabreCozziCsato_lemma4_3 hn hα hs hp
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (Real.fractionalSobolevExp n s p - p))
  have hB_pos : 0 < B := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  have hB_top : B ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c₀ * B⁻¹, ENNReal.mul_pos hc₀_pos.ne' (ENNReal.inv_ne_zero.mpr hB_top),
    ENNReal.mul_ne_top hc₀_top (ENNReal.inv_ne_top.mpr hB_pos.ne'), ?_⟩
  intro Ω hΩ_open hΩ_conv u hu ⟨K, hK⟩ hsupp
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (max K 1) one_lt_two
  have hK_le : ∀ᵐ x ∂(μHE[n].restrict (frontier Ω)), u x ≤ (2 : ℝ) ^ (N₀ : ℤ) := by
    filter_upwards [hK] with x hx
    exact hx.trans ((le_max_left K 1).trans (hN₀.le.trans_eq (zpow_natCast (2 : ℝ) N₀).symm))
  have hzero : ∀ i ≥ (N₀ : ℤ), dyadicSuperlevelMeasure n (frontier Ω) u i = 0 := fun i hi ↦
    dyadicSuperlevelMeasure_eq_zero_of_le isClosed_frontier.measurableSet hK_le hi
  obtain ⟨R, hR⟩ := hsupp.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hM : ∃ M < ⊤, ∀ i : ℤ, dyadicSuperlevelMeasure n (frontier Ω) u i ≤ M := by
    refine ⟨μHE[n] (frontier Ω ∩ Metric.ball 0 R), ?_, fun i ↦ ?_⟩
    · simpa [finrank_euclideanSpace_fin] using
        hΩ_conv.euclideanHausdorffMeasure_frontier_inter_ball_lt_top hΩ_open 0 R
    · rw [dyadicSuperlevelMeasure_def]
      refine measure_mono fun x hx ↦ ?_
      rw [mem_dyadicSuperlevel] at hx
      exact ⟨hx.1, hR ⟨hx.1, (zpow_pos two_pos i).trans hx.2⟩⟩
  have hprev := ENNReal.tsum_two_pow_mul_rpow_le_prev hs hp hsp hM
    (dyadicSuperlevelMeasure_antitone n (frontier Ω) u) hzero
  calc (c₀ * B⁻¹) * (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
          (dyadicSuperlevelMeasure n (frontier Ω) u i) ^ (((n : ℝ) - s * p) / (n : ℝ)))
      ≤ (c₀ * B⁻¹) * (B * ∑' i : ℤ,
          if dyadicSuperlevelMeasure n (frontier Ω) u (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n (frontier Ω) u (i - 1)) ^ (-(s * p) / (n : ℝ)) *
              dyadicSuperlevelMeasure n (frontier Ω) u i
          else 0) := by gcongr
    _ = c₀ * ∑' i : ℤ,
          if dyadicSuperlevelMeasure n (frontier Ω) u (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n (frontier Ω) u (i - 1)) ^ (-(s * p) / (n : ℝ)) *
              dyadicSuperlevelMeasure n (frontier Ω) u i
          else 0 := by
          rw [← mul_assoc, mul_assoc c₀ B⁻¹ B, ENNReal.inv_mul_cancel hB_pos.ne' hB_top, mul_one]
    _ ≤ (1 / 2 : ℝ≥0∞) * gagliardoEnergy n (frontier Ω) s p u +
          ∫⁻ x in frontier Ω,
            (nonlocalMeanCurvature Ω α x) ^ (s * p / α) * (ENNReal.ofReal (u x)) ^ p ∂μHE[n] :=
          hc₀ Ω hΩ_open hΩ_conv u hu hsupp

end CabreCozziCsatoLemma

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for `dyadicSuperlevelMeasure` and
`dyadicLayerMeasure` on the unit circle `frontier (Metric.ball 0 1)`: for `u = fun _ ↦ 1`,
`dyadicSuperlevelMeasure 1 (frontier (ball 0 1)) u (-1) = ENNReal.ofReal (2 * Real.pi)` and
`dyadicSuperlevelMeasure 1 (frontier (ball 0 1)) u 0 = 0`. -/
private theorem dyadicSuperlevelMeasure_sphere_witness_euclideanFinTwo :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    dyadicSuperlevelMeasure 1 (frontier Ω) u (-1) = ENNReal.ofReal (2 * Real.pi) ∧
      dyadicSuperlevelMeasure 1 (frontier Ω) u 0 = 0 ∧
      dyadicLayerMeasure 1 (frontier Ω) u (-1) = ENNReal.ofReal (2 * Real.pi) := by
  intro Ω u
  have hS : dyadicSuperlevel (frontier Ω) u (-1) = frontier Ω := by
    ext x; simp [u, mem_dyadicSuperlevel]; norm_num
  have hL : dyadicLayer (frontier Ω) u (-1) = frontier Ω := by
    ext x; simp [u, mem_dyadicLayer]; norm_num
  have hS0 : dyadicSuperlevel (frontier Ω) u 0 = ∅ := by
    ext x; simp [u, mem_dyadicSuperlevel]
  have hcirc :=
    Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1
  rw [dyadicSuperlevelMeasure_def, dyadicSuperlevelMeasure_def, dyadicLayerMeasure_def,
    hS, hS0, hL, measure_empty]
  exact ⟨hcirc, rfl, hcirc⟩

/-- Non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for `cabreCozziCsato_lemma4_3`:
for `Ω = Metric.ball 0 1`, `α = 1`, `s = 1 / 2`, `p = 1`, and `u = fun _ ↦ 1`, the universal
constant `c` satisfies `0 < c < ⊤`, the dyadic superlevel series on `frontier Ω` is strictly
positive, and the Cabré–Cozzi–Csató inequality holds nontrivially. -/
private theorem cabreCozziCsato_lemma4_3_witness_euclideanFinTwo :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
      let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
      let a := dyadicSuperlevelMeasure 1 (frontier Ω) u
      0 < c * (∑' i : ℤ, if a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) * (i : ℝ))) *
              (a (i - 1)) ^ (-((1 / 2 : ℝ) * 1) / (1 : ℝ)) * a i
          else 0) ∧
        c * (∑' i : ℤ, if a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) * (i : ℝ))) *
              (a (i - 1)) ^ (-((1 / 2 : ℝ) * 1) / (1 : ℝ)) * a i
          else 0) ≤
          (1 / 2 : ℝ≥0∞) * gagliardoEnergy 1 (frontier Ω) (1 / 2) 1 u +
            ∫⁻ x in frontier Ω,
              (nonlocalMeanCurvature Ω 1 x) ^ ((1 / 2 : ℝ) * 1 / 1) *
                (ENNReal.ofReal (u x)) ^ (1 : ℝ) ∂μHE[1] := by
  obtain ⟨c, hc_pos, hc_top, hc⟩ :=
    cabreCozziCsato_lemma4_3 (n := 1) (α := 1) (s := 1 / 2) (p := 1)
      Nat.one_pos one_pos (by norm_num) one_pos
  refine ⟨c, hc_pos, hc_top, ?_⟩
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  set a := dyadicSuperlevelMeasure 1 (frontier Ω) u
  have hsupp : Bornology.IsBounded (frontier Ω ∩ {x | 0 < u x}) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact isBounded_sphere.subset inter_subset_left
  have hineq := hc Ω isOpen_ball (convex_ball 0 1) u aemeasurable_const hsupp
  dsimp only at hineq
  rw [Nat.cast_one] at hineq
  refine ⟨?_, hineq⟩
  have hpos_i : ∀ i < (0 : ℤ), a i = ENNReal.ofReal (2 * Real.pi) := by
    intro i hi
    have hS : dyadicSuperlevel (frontier Ω) u i = frontier Ω := by
      ext x
      simp only [u, mem_dyadicSuperlevel, and_iff_left_iff_imp]
      intro _
      have hi1 : i ≤ -1 := by omega
      have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi1
      norm_num at h2
      linarith
    change dyadicSuperlevelMeasure 1 (frontier Ω) u i = ENNReal.ofReal (2 * Real.pi)
    rw [dyadicSuperlevelMeasure_def, hS]
    exact Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1
  have ha1 : a (-1) = ENNReal.ofReal (2 * Real.pi) := hpos_i (-1) (by omega)
  have ha2 : a (-2) = ENNReal.ofReal (2 * Real.pi) := hpos_i (-2) (by omega)
  have ha2_ne : a (-2) ≠ 0 := by
    rw [ha2]; exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hneg2 : (-1 : ℤ) - 1 = -2 := by norm_num
  have hterm_pos : 0 < (if a (-1 - 1 : ℤ) ≠ 0 then
      ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) * ((-1 : ℤ) : ℝ))) *
        (a (-1 - 1 : ℤ)) ^ (-((1 / 2 : ℝ) * 1) / (1 : ℝ)) * a (-1) else 0) := by
    rw [hneg2]
    split_ifs
    rw [ha1, ha2]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.mul_pos
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)))
      (ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr Real.two_pi_pos) ENNReal.ofReal_ne_top))))
      (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))
  exact ENNReal.mul_pos (ne_of_gt hc_pos) (ne_of_gt (lt_of_lt_of_le hterm_pos (le_tsum
    (fun i : ℤ ↦ if a (i - 1) ≠ 0 then
      ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) * (i : ℝ))) *
        (a (i - 1)) ^ (-((1 / 2 : ℝ) * 1) / (1 : ℝ)) * a i else 0) (-1))))

end Witnesses

end PaperLib.MeasureTheory

end
