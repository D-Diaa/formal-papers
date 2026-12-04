module

public import PaperLib.Combinatorics.SimpleGraph.MeasurableUnitDistance.Defs

import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Completion of Weakly Proper Partitions and Explicit 15-Coloring of 3-Space

This module establishes two core completion and upper-bound theorems in Lean with standard axioms
for measurable unit-distance colorings on Euclidean spaces `EuclideanSpace ℝ (Fin d)`:

1. **Completion of weakly proper measurable partitions**:
   Given any weakly proper measurable `k`-partition (`d ≥ 1`, `k ≥ 1`), passing to a Borel
   representative and using translation continuity of finite-ball overlap measures together with the
   full topological support of `TauCeti.Probability.uniformSphereMeasure` forces every color part
   to vanish in measure along all unit translates (`volume (B i ∩ ((· + u) ⁻¹' B i)) = 0`).
   Restricting to sequential Lebesgue metric density-one loci
   (`PaperLib.MeasureTheory.metricDensityOneSet`) yields a conull family of pairwise disjoint,
   unit-distance-avoiding Borel kernels
   (`PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.exists_conull_indep_borel`), and
   finite-subgraph translation shifting combined with Tychonoff compactness upgrades the partition
   to a genuine Lebesgue-measurable proper `k`-coloring
   (`PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.admitsLebesgueProperUnitColoring`).
   As a corollary, the planar weak-transfer property forces `χ(ℝ²) = χ_m(ℝ²)`
   (`PaperLib.MeasureTheory.PlanarWeakTransfer.chromaticNumber_eq_measurableUnitChromaticNumber`).
2. **Explicit Borel polytope 15-coloring of `ℝ³`**:
   Using the stretched body-centered cubic (BCC) lattice
   `PaperLib.MeasureTheory.stretchedBCCLatticeVec` with parameters `c = 19 / 20`, `s = 9 / 20`, the
   14-facet Voronoi-bounding polytope `PaperLib.MeasureTheory.stretchedBCCPolytope`, and the
   modulo-`15` coset coloring `PaperLib.MeasureTheory.threeSpaceFifteenColoring`, we prove Borel
   measurability and strict unit-distance properness in `ℝ³`, yielding `χ(ℝ³) ≤ χ_m(ℝ³) ≤ 15`
   (`PaperLib.MeasureTheory.admitsLebesgueProperUnitColoring_three_fifteen`,
   `PaperLib.MeasureTheory.measurableUnitChromaticNumber_three_le_fifteen`,
   `PaperLib.MeasureTheory.chromaticNumber_unitDistGraph_three_le_fifteen`).

## Main declarations

- `PaperLib.MeasureTheory.metricDensityOneSet`,
  `PaperLib.MeasureTheory.measurableSet_metricDensityOneSet`,
  `PaperLib.MeasureTheory.metricDensityOneSet_ae_eq`,
  `PaperLib.MeasureTheory.metricDensityOneSet_congr_ae`
- `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.volume_inter_add_eq_zero`,
  `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.exists_conull_indep_borel`,
  `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.admitsLebesgueProperUnitColoring`,
  `PaperLib.MeasureTheory.PlanarWeakTransfer.chromaticNumber_eq_measurableUnitChromaticNumber`
- `PaperLib.MeasureTheory.stretchedBCCLatticeVec`,
  `PaperLib.MeasureTheory.stretchedBCCPolytope`,
  `PaperLib.MeasureTheory.norm_sq_le_of_mem_stretchedBCCPolytope`,
  `PaperLib.MeasureTheory.exists_sub_stretchedBCCLatticeVec_mem_stretchedBCCPolytope`
- `PaperLib.MeasureTheory.threeSpaceTileIndex`,
  `PaperLib.MeasureTheory.threeSpaceFifteenColoring`,
  `PaperLib.MeasureTheory.measurable_threeSpaceFifteenColoring`,
  `PaperLib.MeasureTheory.isLebesgueProperUnitColoring_threeSpaceFifteenColoring`,
  `PaperLib.MeasureTheory.admitsLebesgueProperUnitColoring_three_fifteen`,
  `PaperLib.MeasureTheory.measurableUnitChromaticNumber_three_le_fifteen`,
  `PaperLib.MeasureTheory.chromaticNumber_unitDistGraph_three_le_fifteen`
-/

public section

open MeasureTheory
open scoped ENNReal Function InnerProductSpace Topology symmDiff

namespace PaperLib.MeasureTheory

/-! ### 1. Metric density-one Borel kernels and completion of weakly proper partitions -/

section WeakCompletion

/-- The sequential Lebesgue metric density-one locus of a subset `S ⊆ ℝ^d`: the points `x` at
which `vol(S ∩ B(x, 1 / (n + 1))) / vol(B(x, 1 / (n + 1)))` tends to `1` as `n → ∞`. -/
def metricDensityOneSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Filter.Tendsto
    (fun n : ℕ ↦ (volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
      (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal)
    Filter.atTop (nhds 1)}

/-- Definitional expansion of `PaperLib.MeasureTheory.metricDensityOneSet`. -/
theorem metricDensityOneSet_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    metricDensityOneSet S =
      {x | Filter.Tendsto
        (fun n : ℕ ↦ (volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
          (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal)
        Filter.atTop (nhds 1)} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.metricDensityOneSet`. -/
@[simp, grind =]
theorem mem_metricDensityOneSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ metricDensityOneSet S ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
          (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal)
        Filter.atTop (nhds 1) := Iff.rfl

private theorem volume_ball_lt_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume (Metric.ball x r) < ⊤ :=
  lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (ProperSpace.isCompact_closedBall x r).measure_lt_top

private theorem volume_ball_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball x r) :=
  Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩

private theorem volume_ball_eq_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume (Metric.ball x r) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hpre : Metric.ball x r =
      (fun y ↦ y + (-x)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right]

private theorem abs_toReal_inter_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S A B : Set α) (hA : μ A < ⊤) (hB : μ B < ⊤) :
    |(μ (S ∩ A)).toReal - (μ (S ∩ B)).toReal| ≤ (μ (A ∆ B)).toReal := by
  have hSA_fin : μ (S ∩ A) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt hA).ne
  have hSB_fin : μ (S ∩ B) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt hB).ne
  have hAB_fin : μ (A ∆ B) ≠ ⊤ := by
    have hsub : A ∆ B ⊆ A ∪ B := by
      rintro x (⟨hxA, _⟩ | ⟨hxB, _⟩)
      · exact Or.inl hxA
      · exact Or.inr hxB
    exact ((measure_mono hsub).trans_lt
      ((measure_union_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hB⟩))).ne
  have h1 : S ∩ A ⊆ (S ∩ B) ∪ (A ∆ B) := by
    intro y ⟨hyS, hyA⟩
    by_cases hyB : y ∈ B
    · exact Or.inl ⟨hyS, hyB⟩
    · exact Or.inr (Or.inl ⟨hyA, hyB⟩)
  have h2 : S ∩ B ⊆ (S ∩ A) ∪ (A ∆ B) := by
    intro y ⟨hyS, hyB⟩
    by_cases hyA : y ∈ A
    · exact Or.inl ⟨hyS, hyA⟩
    · exact Or.inr (Or.inr ⟨hyB, hyA⟩)
  have hm1 : μ (S ∩ A) ≤ μ (S ∩ B) + μ (A ∆ B) :=
    (measure_mono h1).trans (measure_union_le _ _)
  have hm2 : μ (S ∩ B) ≤ μ (S ∩ A) + μ (A ∆ B) :=
    (measure_mono h2).trans (measure_union_le _ _)
  have hr1 : (μ (S ∩ A)).toReal ≤ (μ (S ∩ B)).toReal + (μ (A ∆ B)).toReal := by
    calc
      (μ (S ∩ A)).toReal ≤ (μ (S ∩ B) + μ (A ∆ B)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSB_fin, hAB_fin⟩) hm1
      _ = (μ (S ∩ B)).toReal + (μ (A ∆ B)).toReal := ENNReal.toReal_add hSB_fin hAB_fin
  have hr2 : (μ (S ∩ B)).toReal ≤ (μ (S ∩ A)).toReal + (μ (A ∆ B)).toReal := by
    calc
      (μ (S ∩ B)).toReal ≤ (μ (S ∩ A) + μ (A ∆ B)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSA_fin, hAB_fin⟩) hm2
      _ = (μ (S ∩ A)).toReal + (μ (A ∆ B)).toReal := ENNReal.toReal_add hSA_fin hAB_fin
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem continuous_volume_inter_ball {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (volume (S ∩ Metric.ball x r)).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : C(E, C(E, E)) :=
    (ContinuousMap.mk (fun p : E × E ↦ p.2 + (-p.1))
      (continuous_snd.add continuous_fst.neg)).curry
  have hpre : ∀ x : E, (Φ x) ⁻¹' Metric.ball (0 : E) r = Metric.ball x r := by
    intro x
    ext y
    change y + (-x) ∈ Metric.ball (0 : E) r ↔ y ∈ Metric.ball x r
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsymm : Filter.Tendsto
      (fun x : E ↦
        volume ((Φ x ⁻¹' Metric.ball (0 : E) r) ∆ (Φ x₀ ⁻¹' Metric.ball (0 : E) r)))
      (𝓝 x₀) (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero (Φ.continuous.tendsto x₀)
      (Filter.Eventually.of_forall fun x ↦ measurePreserving_add_right volume (-x))
      (measurePreserving_add_right volume (-x₀))
      measurableSet_ball.nullMeasurableSet (volume_ball_lt_top (0 : E) r).ne
  have hsymm_real : Filter.Tendsto
      (fun x : E ↦ (volume ((Metric.ball x r) ∆ (Metric.ball x₀ r))).toReal)
      (𝓝 x₀) (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsymm
    simpa [Function.comp_def, hpre] using ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsymm_real
  rw [Real.norm_eq_abs]
  exact abs_toReal_inter_sub_le S (Metric.ball x r) (Metric.ball x₀ r)
    (volume_ball_lt_top x r) (volume_ball_lt_top x₀ r)

/-- For every subset `S ⊆ ℝ^d`, its sequential metric density-one locus `metricDensityOneSet S` is
Borel measurable. -/
theorem measurableSet_metricDensityOneSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet (metricDensityOneSet S) := by
  refine measurableSet_tendsto (𝓝 (1 : ℝ)) fun n ↦ ?_
  have hnum : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal :=
    (continuous_volume_inter_ball S (1 / ((n : ℝ) + 1))).measurable
  have hden : ∀ x : EuclideanSpace ℝ (Fin d),
      (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1)))).toReal :=
    fun x ↦ by rw [volume_ball_eq_zero]
  simp_rw [hden]
  exact hnum.div_const _

/-- Null-modification invariance of `metricDensityOneSet`: if `S₁ =ᵐ[volume] S₂`, then their metric
density-one loci coincide identically. -/
theorem metricDensityOneSet_congr_ae {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : S₁ =ᵐ[volume] S₂) :
    metricDensityOneSet S₁ = metricDensityOneSet S₂ := by
  ext x
  simp only [mem_metricDensityOneSet_iff]
  have heq : ∀ n : ℕ,
      volume (S₁ ∩ Metric.ball x (1 / ((n : ℝ) + 1))) =
        volume (S₂ ∩ Metric.ball x (1 / ((n : ℝ) + 1))) :=
    fun n ↦ measure_congr (h.inter Filter.EventuallyEqSet.rfl)
  simp_rw [heq]

/-- Lebesgue density theorem: for every Borel measurable set `S ⊆ ℝ^d`, `metricDensityOneSet S`
agrees with `S` almost everywhere with respect to Lebesgue measure. -/
theorem metricDensityOneSet_ae_eq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    metricDensityOneSet S =ᵐ[volume] S := by
  let E := EuclideanSpace ℝ (Fin d)
  have hM : ∀ M : ℕ, ∀ᵐ x ∂volume,
      x ∈ Metric.ball (0 : E) M → (x ∈ metricDensityOneSet S ↔ x ∈ S) := by
    intro M
    let fM : E → ℝ≥0∞ := (S ∩ Metric.ball (0 : E) ((M : ℝ) + 1)).indicator 1
    have hfM_meas : Measurable fM :=
      measurable_const.indicator (hS.inter measurableSet_ball)
    have hfM_fin : ∫⁻ x, fM x ∂volume ≠ ∞ := by
      rw [lintegral_indicator (hS.inter measurableSet_ball)]
      simp only [Pi.one_apply, setLIntegral_const, one_mul]
      exact ((measure_mono Set.inter_subset_right).trans_lt
        (volume_ball_lt_top (0 : E) ((M : ℝ) + 1))).ne
    filter_upwards [Measure.ae_tendsto_setLAverage_ball volume hfM_meas.aemeasurable hfM_fin]
      with x hx hxM
    have hxM1 : x ∈ Metric.ball (0 : E) ((M : ℝ) + 1) := by
      simp only [Metric.mem_ball] at hxM ⊢
      linarith
    have hrad : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun n ↦ ?_⟩
      exact div_pos one_pos (by positivity)
    have hx_seq : Filter.Tendsto
        (fun n : ℕ ↦ ⨍⁻ y in Metric.ball x (1 / ((n : ℝ) + 1)), fM y ∂volume)
        Filter.atTop (𝓝 (fM x)) := hx.comp hrad
    have hball_eq : ∀ n : ℕ,
        ⨍⁻ y in Metric.ball x (1 / ((n : ℝ) + 1)), fM y ∂volume =
          volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1))) /
            volume (Metric.ball x (1 / ((n : ℝ) + 1))) := by
      intro n
      have hsub : Metric.ball x (1 / ((n : ℝ) + 1)) ⊆ Metric.ball (0 : E) ((M : ℝ) + 1) := by
        intro y hy
        simp only [Metric.mem_ball] at hxM hy ⊢
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        calc
          dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          _ < 1 / ((n : ℝ) + 1) + M := by linarith
          _ ≤ (M : ℝ) + 1 := by linarith
      rw [setLAverage_eq]
      have hint : ∫⁻ y in Metric.ball x (1 / ((n : ℝ) + 1)), fM y ∂volume =
          volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1))) := by
        have hind : Set.EqOn fM (S.indicator 1) (Metric.ball x (1 / ((n : ℝ) + 1))) := by
          intro y hy
          have hyM := hsub hy
          by_cases hyS : y ∈ S <;> simp [fM, hyS, hyM]
        rw [setLIntegral_congr_fun measurableSet_ball hind,
          setLIntegral_indicator hS]
        simp
      rw [hint, ENNReal.div_eq_inv_mul, mul_comm]
    have hx_seq' : Filter.Tendsto
        (fun n : ℕ ↦ (volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
          (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal)
        Filter.atTop (𝓝 (fM x).toReal) := by
      have hreal := (ENNReal.tendsto_toReal (by
        by_cases hxS : x ∈ S <;> simp [fM, hxS, hxM1])).comp hx_seq
      refine hreal.congr fun n ↦ ?_
      simp only [Function.comp_apply, hball_eq n, ENNReal.toReal_div]
    by_cases hxS : x ∈ S
    · have hfMx : (fM x).toReal = 1 := by simp [fM, hxS, hxM1]
      rw [hfMx] at hx_seq'
      exact iff_of_true hx_seq' hxS
    · have hfMx : (fM x).toReal = 0 := by simp [fM, hxS, hxM1]
      rw [hfMx] at hx_seq'
      refine iff_of_false (fun hmem ↦ ?_) hxS
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hx_seq' hmem
      norm_num at h01
  have hall : ∀ᵐ x ∂volume, ∀ M : ℕ,
      x ∈ Metric.ball (0 : E) M → (x ∈ metricDensityOneSet S ↔ x ∈ S) :=
    ae_all_iff.mpr hM
  have hiff : ∀ᵐ x ∂volume, x ∈ metricDensityOneSet S ↔ x ∈ S := by
    filter_upwards [hall] with x hx
    obtain ⟨M, hMx⟩ := exists_nat_gt ‖x‖
    exact hx M (by simpa [Metric.mem_ball, dist_zero_right] using hMx)
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have h1 : ∀ᵐ x ∂volume, ¬ (x ∈ metricDensityOneSet S \ S) :=
      hiff.mono fun x hx ⟨h1, h2⟩ ↦ h2 (hx.mp h1)
    exact measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp h1)
  · have h2 : ∀ᵐ x ∂volume, ¬ (x ∈ S \ metricDensityOneSet S) :=
      hiff.mono fun x hx ⟨h1, h2⟩ ↦ h2 (hx.mpr h1)
    exact measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp h2)

/-- If `B` is a weakly proper measurable `k`-partition of `ℝ^d` (`1 ≤ d`), then for every color
`i : Fin k` and every unit vector `u ∈ S^{d-1}`, the overlap `B i ∩ (B i - u)` has Lebesgue
measure zero. -/
theorem IsWeaklyProperUnitPartition.volume_inter_add_eq_zero {d k : ℕ} (hd : 1 ≤ d)
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hB : IsWeaklyProperUnitPartition d B)
    (i : Fin k) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    volume (B i ∩ ((fun x ↦ x + (u : EuclideanSpace ℝ (Fin d))) ⁻¹' B i)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hk : 0 < k := Fin.pos i
  obtain ⟨B', hB'_part, hB'_ae⟩ :=
    (isWeaklyProperUnitPartition_iff.mp hB).1.exists_isBorelPartition_ae_eq hk
  have hB'_wp : IsWeaklyProperUnitPartition d B' :=
    hB.congr_ae (hB'_part.isLebesguePartition _) hB'_ae
  have hae_prod := (isWeaklyProperUnitPartition_iff_ae_prod_compl hd hB'_part).mp hB'_wp i
  have hR_zero : ∀ R : ℕ, ∀ w : Metric.sphere (0 : E) 1,
      volume ((B' i ∩ Metric.ball 0 R) ∩
        ((fun x ↦ x + (w : E)) ⁻¹' (B' i ∩ Metric.ball 0 R))) = 0 := by
    intro R w
    let SR : Set E := B' i ∩ Metric.ball (0 : E) R
    have hSR_meas : MeasurableSet SR :=
      ((isBorelPartition_iff.mp hB'_part).1 i).inter measurableSet_ball
    have hSR_fin : volume SR < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (volume_ball_lt_top (0 : E) R)
    let T : Set (E × Metric.sphere (0 : E) 1) :=
      {p | p.1 ∈ SR ∧ p.1 + (p.2 : E) ∈ SR}
    have hT_meas : MeasurableSet T :=
      (measurable_fst hSR_meas).inter
        ((continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable hSR_meas)
    have hT_sub : T ⊆ {p : E × Metric.sphere (0 : E) 1 | p.1 ∈ B' i ∧ p.1 + (p.2 : E) ∈ B' i} :=
      fun p hp ↦ ⟨hp.1.1, hp.2.1⟩
    have hT_null : (volume.prod σ) T = 0 :=
      measure_mono_null hT_sub (by simpa [ae_iff] using hae_prod)
    have hT_swap : (σ.prod volume) (Prod.swap ⁻¹' T) = 0 := by
      rwa [← Measure.prod_swap, Measure.map_apply measurable_swap hT_meas] at hT_null
    have hae_u : ∀ᵐ v : Metric.sphere (0 : E) 1 ∂σ,
        volume (SR ∩ ((fun x ↦ x + (v : E)) ⁻¹' SR)) = 0 := by
      have hm := (Measure.measure_prod_null (measurable_swap hT_meas)).mp hT_swap
      filter_upwards [hm] with v hv
      exact hv
    let Φ : C(E, C(E, E)) :=
      (ContinuousMap.mk (fun p : E × E ↦ p.2 + p.1) (continuous_snd.add continuous_fst)).curry
    let G : E → ℝ := fun v ↦ (volume (SR ∩ ((fun x ↦ x + v) ⁻¹' SR))).toReal
    have hG_cont : Continuous G := by
      rw [continuous_iff_continuousAt]
      intro v₀
      have hsymm : Filter.Tendsto
          (fun v : E ↦ volume ((Φ v ⁻¹' SR) ∆ (Φ v₀ ⁻¹' SR))) (𝓝 v₀) (𝓝 0) :=
        tendsto_measure_symmDiff_preimage_nhds_zero (Φ.continuous.tendsto v₀)
          (Filter.Eventually.of_forall fun v ↦ measurePreserving_add_right volume v)
          (measurePreserving_add_right volume v₀)
          hSR_meas.nullMeasurableSet hSR_fin.ne
      have hsymm_real : Filter.Tendsto
          (fun v : E ↦ (volume ((Φ v ⁻¹' SR) ∆ (Φ v₀ ⁻¹' SR))).toReal) (𝓝 v₀) (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsymm
        simpa [Function.comp_def] using ht
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) hsymm_real
      rw [Real.norm_eq_abs]
      have hfin_v : volume (Φ v ⁻¹' SR) < ⊤ := by
        change volume ((fun x ↦ x + v) ⁻¹' SR) < ⊤
        rwa [measure_preimage_add_right]
      have hfin_v₀ : volume (Φ v₀ ⁻¹' SR) < ⊤ := by
        change volume ((fun x ↦ x + v₀) ⁻¹' SR) < ⊤
        rwa [measure_preimage_add_right]
      exact abs_toReal_inter_sub_le SR (Φ v ⁻¹' SR) (Φ v₀ ⁻¹' SR) hfin_v hfin_v₀
    let U : Set (Metric.sphere (0 : E) 1) := {v | G (v : E) ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne.preimage (hG_cont.comp continuous_subtype_val)
    have hU_null : σ U = 0 := by
      rw [← ae_iff]
      filter_upwards [hae_u] with v hv
      simp [G, hv]
    have hG_zero : G (w : E) = 0 := by
      by_contra hne
      have hw_supp : w ∈ σ.support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]
        trivial
      have hpos : 0 < σ U := (Measure.mem_support_iff_forall w).mp hw_supp U (hU_open.mem_nhds hne)
      exact hpos.ne' hU_null
    have hfin : volume (SR ∩ ((fun x ↦ x + (w : E)) ⁻¹' SR)) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hSR_fin).ne
    exact (ENNReal.toReal_eq_zero_iff _).mp hG_zero |>.resolve_right hfin
  have hB'_zero : volume (B' i ∩ ((fun x ↦ x + (u : E)) ⁻¹' B' i)) = 0 := by
    have hcov : B' i ∩ ((fun x ↦ x + (u : E)) ⁻¹' B' i) =
        ⋃ R : ℕ, (B' i ∩ Metric.ball 0 R) ∩
          ((fun x ↦ x + (u : E)) ⁻¹' (B' i ∩ Metric.ball 0 R)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball,
        dist_zero_right]
      refine ⟨fun ⟨hx, hxu⟩ ↦ ?_, fun ⟨_, ⟨hx, _⟩, ⟨hxu, _⟩⟩ ↦ ⟨hx, hxu⟩⟩
      obtain ⟨R, hR⟩ := exists_nat_gt (max ‖x‖ ‖x + (u : E)‖)
      exact ⟨R, ⟨hx, (le_max_left _ _).trans_lt hR⟩, ⟨hxu, (le_max_right _ _).trans_lt hR⟩⟩
    rw [hcov]
    exact measure_iUnion_null fun R ↦ hR_zero R u
  have hshift_ae : ((fun x ↦ x + (u : E)) ⁻¹' B' i) =ᵐ[volume]
      ((fun x ↦ x + (u : E)) ⁻¹' B i) :=
    (measurePreserving_add_right volume (u : E)).quasiMeasurePreserving.preimage_ae_eq (hB'_ae i)
  rw [← measure_congr ((hB'_ae i).inter hshift_ae)]
  exact hB'_zero

private theorem disjoint_metricDensityOneSet {d : ℕ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) :
    Disjoint (metricDensityOneSet S₁) (metricDensityOneSet S₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : ∀ᶠ n : ℕ in Filter.atTop,
      (2 / 3 : ℝ) < (volume (S₁ ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
        (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal :=
    hx₁.eventually (Ioi_mem_nhds (by norm_num))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      (2 / 3 : ℝ) < (volume (S₂ ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
        (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal :=
    hx₂.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  let B := Metric.ball x (1 / ((n : ℝ) + 1))
  have hB_pos : 0 < volume B := volume_ball_pos x (by positivity)
  have hB_fin : volume B < ⊤ := volume_ball_lt_top x (1 / ((n : ℝ) + 1))
  have hB_real_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  have hS1_fin : volume (S₁ ∩ B) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt hB_fin).ne
  have hS2_fin : volume (S₂ ∩ B) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt hB_fin).ne
  have hadd_le : volume (S₁ ∩ B) + volume (S₂ ∩ B) ≤ volume B := by
    have hdisj_B : Disjoint (S₁ ∩ B) (S₂ ∩ B) :=
      hdisj.mono Set.inter_subset_left Set.inter_subset_left
    rw [← measure_union hdisj_B (hS₂.inter measurableSet_ball)]
    exact measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
  have hadd_real : (volume (S₁ ∩ B)).toReal + (volume (S₂ ∩ B)).toReal ≤ (volume B).toReal := by
    calc
      (volume (S₁ ∩ B)).toReal + (volume (S₂ ∩ B)).toReal =
          (volume (S₁ ∩ B) + volume (S₂ ∩ B)).toReal := (ENNReal.toReal_add hS1_fin hS2_fin).symm
      _ ≤ (volume B).toReal := ENNReal.toReal_mono hB_fin.ne hadd_le
  have hm1 : (2 / 3 : ℝ) * (volume B).toReal < (volume (S₁ ∩ B)).toReal :=
    (lt_div_iff₀ hB_real_pos).mp hn1
  have hm2 : (2 / 3 : ℝ) * (volume B).toReal < (volume (S₂ ∩ B)).toReal :=
    (lt_div_iff₀ hB_real_pos).mp hn2
  linarith

private theorem mem_metricDensityOneSet_inter_add_eq_zero_absurd {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ metricDensityOneSet S)
    (hy : y ∈ metricDensityOneSet S) :
    volume (S ∩ ((fun z ↦ z + (y - x)) ⁻¹' S)) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E := y - x
  have hshift_vol : ∀ n : ℕ,
      volume (((fun z ↦ z + u) ⁻¹' S) ∩ Metric.ball x (1 / ((n : ℝ) + 1))) =
        volume (S ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := by
    intro n
    have hpre : ((fun z ↦ z + u) ⁻¹' S) ∩ Metric.ball x (1 / ((n : ℝ) + 1)) =
        (fun z ↦ z + u) ⁻¹' (S ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, u]
      have heq : z + (y - x) - y = z - x := by abel
      rw [heq]
    rw [hpre, measure_preimage_add_right]
  have hy_shift : Filter.Tendsto
      (fun n : ℕ ↦ (volume (((fun z ↦ z + u) ⁻¹' S) ∩
          Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
        (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal)
      Filter.atTop (nhds 1) := by
    have hball_y : ∀ n : ℕ,
        volume (Metric.ball x (1 / ((n : ℝ) + 1))) =
          volume (Metric.ball y (1 / ((n : ℝ) + 1))) := by
      intro n
      rw [volume_ball_eq_zero x, volume_ball_eq_zero y]
    refine hy.congr fun n ↦ ?_
    rw [hshift_vol n, hball_y n]
  have h1 : ∀ᶠ n : ℕ in Filter.atTop,
      (2 / 3 : ℝ) < (volume (S ∩ Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
        (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal :=
    hx.eventually (Ioi_mem_nhds (by norm_num))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      (2 / 3 : ℝ) < (volume (((fun z ↦ z + u) ⁻¹' S) ∩
          Metric.ball x (1 / ((n : ℝ) + 1)))).toReal /
        (volume (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal :=
    hy_shift.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  let B := Metric.ball x (1 / ((n : ℝ) + 1))
  have hB_pos : 0 < volume B := volume_ball_pos x (by positivity)
  have hB_fin : volume B < ⊤ := volume_ball_lt_top x (1 / ((n : ℝ) + 1))
  have hB_real_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  intro hzero
  have hsub_null : volume ((S ∩ B) ∩ (((fun z ↦ z + u) ⁻¹' S) ∩ B)) = 0 := by
    refine measure_mono_null ?_ hzero
    intro z hz
    exact ⟨hz.1.1, hz.2.1⟩
  have hunion_le : volume ((S ∩ B) ∪ (((fun z ↦ z + u) ⁻¹' S) ∩ B)) ≤ volume B :=
    measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
  have hS_fin : volume (S ∩ B) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt hB_fin).ne
  have hSu_fin : volume (((fun z ↦ z + u) ⁻¹' S) ∩ B) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt hB_fin).ne
  have hSu_meas : MeasurableSet (((fun z ↦ z + u) ⁻¹' S) ∩ B) :=
    ((continuous_id.add continuous_const).measurable hS).inter measurableSet_ball
  have hadd_le : volume (S ∩ B) + volume (((fun z ↦ z + u) ⁻¹' S) ∩ B) ≤ volume B := by
    have hinc := measure_union_add_inter (μ := volume) (s := S ∩ B)
      (t := ((fun z ↦ z + u) ⁻¹' S) ∩ B) hSu_meas
    rw [hsub_null, add_zero] at hinc
    exact hinc.symm.trans_le hunion_le
  have hadd_real : (volume (S ∩ B)).toReal +
      (volume (((fun z ↦ z + u) ⁻¹' S) ∩ B)).toReal ≤ (volume B).toReal := by
    calc
      (volume (S ∩ B)).toReal + (volume (((fun z ↦ z + u) ⁻¹' S) ∩ B)).toReal =
          (volume (S ∩ B) + volume (((fun z ↦ z + u) ⁻¹' S) ∩ B)).toReal :=
        (ENNReal.toReal_add hS_fin hSu_fin).symm
      _ ≤ (volume B).toReal := ENNReal.toReal_mono hB_fin.ne hadd_le
  have hm1 : (2 / 3 : ℝ) * (volume B).toReal < (volume (S ∩ B)).toReal :=
    (lt_div_iff₀ hB_real_pos).mp hn1
  have hm2 : (2 / 3 : ℝ) * (volume B).toReal < (volume (((fun z ↦ z + u) ⁻¹' S) ∩ B)).toReal :=
    (lt_div_iff₀ hB_real_pos).mp hn2
  linarith

private theorem exists_conull_indep_borel_dense {d k : ℕ} (hd : 1 ≤ d) (hk : 0 < k)
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hB : IsWeaklyProperUnitPartition d B) :
    ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, MeasurableSet (C i)) ∧
      Pairwise (Disjoint on C) ∧
      volume (⋃ i, C i)ᶜ = 0 ∧
      (∀ i, C i =ᵐ[volume] B i) ∧
      (∀ i, (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet (C i)) ∧
      (∀ i, C i ⊆ metricDensityOneSet (C i)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨B', hB'_part, hB'_ae⟩ :=
    (isWeaklyProperUnitPartition_iff.mp hB).1.exists_isBorelPartition_ae_eq hk
  obtain ⟨hB'_meas, hB'_disj, hB'_univ⟩ := isBorelPartition_iff.mp hB'_part
  let C : Fin k → Set E := fun i ↦ metricDensityOneSet (B' i)
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ measurableSet_metricDensityOneSet (B' i)
  · intro i j hij
    exact disjoint_metricDensityOneSet (hB'_meas j) (hB'_disj hij)
  · have hsub : (⋃ i, C i)ᶜ ⊆ ⋃ i, B' i \ C i := by
      intro x hx
      have hxU : x ∈ ⋃ i, B' i := hB'_univ.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, hxi, fun hxC ↦ hx (Set.mem_iUnion.mpr ⟨i, hxC⟩)⟩
    refine nonpos_iff_eq_zero.mp ?_
    calc
      volume (⋃ i, C i)ᶜ ≤ volume (⋃ i, B' i \ C i) := measure_mono hsub
      _ ≤ ∑ i : Fin k, volume (B' i \ C i) := measure_iUnion_fintype_le volume _
      _ = 0 := Finset.sum_eq_zero fun i _ ↦
        ae_subset.mp (metricDensityOneSet_ae_eq (hB'_meas i)).symm.subset
  · exact fun i ↦ (metricDensityOneSet_ae_eq (hB'_meas i)).trans (hB'_ae i)
  · intro i x hx y hy _ hadj
    have hdist : dist x y = 1 := SimpleGraph.unitDistGraph_adj.mp hadj
    let u : Metric.sphere (0 : E) 1 :=
      ⟨y - x, mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm, dist_comm]; exact hdist)⟩
    have hzero : volume (B' i ∩ ((fun z ↦ z + (u : E)) ⁻¹' B' i)) = 0 := by
      have hB'_wp : IsWeaklyProperUnitPartition d B' :=
        hB.congr_ae (hB'_part.isLebesguePartition _) hB'_ae
      exact hB'_wp.volume_inter_add_eq_zero hd i u
    exact absurd hzero (mem_metricDensityOneSet_inter_add_eq_zero_absurd (hB'_meas i) hx hy)
  · intro i
    rw [metricDensityOneSet_congr_ae (metricDensityOneSet_ae_eq (hB'_meas i))]

/-- Given a weakly proper measurable `k`-partition `B` of `ℝ^d` (`1 ≤ d`, `0 < k`), the metric
density-one loci of a Borel representative form a family `C : Fin k → Set (ℝ^d)` of pairwise
disjoint Borel sets that are conull, agree `volume`-a.e. with `B`, and are unit-distance-avoiding
(`IsIndepSet`). -/
theorem IsWeaklyProperUnitPartition.exists_conull_indep_borel {d k : ℕ} (hd : 1 ≤ d) (hk : 0 < k)
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hB : IsWeaklyProperUnitPartition d B) :
    ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, MeasurableSet (C i)) ∧
      Pairwise (Disjoint on C) ∧
      volume (⋃ i, C i)ᶜ = 0 ∧
      (∀ i, C i =ᵐ[volume] B i) ∧
      ∀ i, (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet (C i) := by
  obtain ⟨C, h1, h2, h3, h4, h5, _⟩ := exists_conull_indep_borel_dense hd hk hB
  exact ⟨C, h1, h2, h3, h4, h5⟩

private theorem exists_finset_shift_coloring {d k : ℕ} (hk : 0 < k)
    {C : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hC_meas : ∀ i, MeasurableSet (C i))
    (hC_disj : Pairwise (Disjoint on C))
    (hC_univ : volume (⋃ i, C i)ᶜ = 0)
    (hC_indep : ∀ i, (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet (C i))
    (hC_dens : ∀ i, C i ⊆ metricDensityOneSet (C i))
    (V : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin k,
      (∀ x ∈ V, ∀ i : Fin k, x ∈ C i → c x = i) ∧
      (∀ x ∈ V, ∀ y ∈ V, dist x y = 1 → c x ≠ c y) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let iOf : E → Fin k := fun x ↦
    if hx : ∃ i : Fin k, x ∈ C i then Classical.choose hx else ⟨0, hk⟩
  have hiOf_mem : ∀ {x : E}, x ∈ ⋃ i, C i → x ∈ C (iOf x) := by
    intro x hx
    have hex : ∃ i : Fin k, x ∈ C i := Set.mem_iUnion.mp hx
    simpa [iOf, hex] using Classical.choose_spec hex
  have hiOf_eq : ∀ {x : E} {i : Fin k}, x ∈ C i → iOf x = i := by
    intro x i hxi
    have hxU : x ∈ ⋃ j, C j := Set.mem_iUnion.mpr ⟨i, hxi⟩
    by_contra hne
    exact Set.disjoint_left.mp (hC_disj hne) (hiOf_mem hxU) hxi
  have hev_x : ∀ x : V, ∀ᶠ n : ℕ in Filter.atTop,
      x.1 ∈ ⋃ i, C i →
        1 - 1 / ((V.card : ℝ) + 1) <
          (volume (C (iOf x.1) ∩ Metric.ball x.1 (1 / ((n : ℝ) + 1)))).toReal /
            (volume (Metric.ball x.1 (1 / ((n : ℝ) + 1)))).toReal := by
    intro x
    by_cases hxU : x.1 ∈ ⋃ i, C i
    · have hdens := hC_dens (iOf x.1) (hiOf_mem hxU)
      have hlt : (1 - 1 / ((V.card : ℝ) + 1) : ℝ) < 1 := by
        have hpos : (0 : ℝ) < 1 / ((V.card : ℝ) + 1) := by positivity
        linarith
      filter_upwards [hdens.eventually (Ioi_mem_nhds hlt)] with n hn _
      exact hn
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hxU
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hev_x).exists
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let B₀ : Set E := Metric.ball (0 : E) r
  have hB₀_pos : 0 < volume B₀ := volume_ball_pos 0 hr_pos
  have hB₀_fin : volume B₀ < ⊤ := volume_ball_lt_top 0 r
  have hB₀_real_pos : 0 < (volume B₀).toReal := ENNReal.toReal_pos hB₀_pos.ne' hB₀_fin.ne
  let Bad₁ : Set E := ⋃ x ∈ V, (fun t ↦ x + t) ⁻¹' (⋃ i, C i)ᶜ
  have hBad₁_null : volume Bad₁ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      volume Bad₁ ≤ ∑ x ∈ V, volume ((fun t ↦ x + t) ⁻¹' (⋃ i, C i)ᶜ) :=
        measure_biUnion_finset_le V _
      _ = 0 := Finset.sum_eq_zero fun x _ ↦ by rw [measure_preimage_add, hC_univ]
  let UV : Finset E := V.filter (· ∈ ⋃ i, C i)
  let Bad₂ : Set E := ⋃ x ∈ UV, B₀ \ (fun t ↦ x + t) ⁻¹' C (iOf x)
  have hBad₂_lt : ∀ x ∈ UV,
      (volume (B₀ \ (fun t ↦ x + t) ⁻¹' C (iOf x))).toReal <
        (volume B₀).toReal / ((V.card : ℝ) + 1) := by
    intro x hxUV
    have hxV : x ∈ V := (Finset.mem_filter.mp hxUV).1
    have hxU : x ∈ ⋃ i, C i := (Finset.mem_filter.mp hxUV).2
    let Sx : Set E := (fun t ↦ x + t) ⁻¹' C (iOf x)
    have hSx_meas : MeasurableSet Sx :=
      (continuous_const.add continuous_id).measurable (hC_meas (iOf x))
    have hshift : volume (C (iOf x) ∩ Metric.ball x r) = volume (B₀ ∩ Sx) := by
      have hpre : (fun t ↦ x + t) ⁻¹' (C (iOf x) ∩ Metric.ball x r) = B₀ ∩ Sx := by
        ext t
        simp only [Set.mem_preimage, Set.mem_inter_iff, B₀, Sx, Metric.mem_ball, dist_eq_norm,
          sub_zero, add_sub_cancel_left, and_comm]
      rw [← hpre, measure_preimage_add]
    have hball_x : volume (Metric.ball x r) = volume B₀ := volume_ball_eq_zero x r
    have hgt := hn ⟨x, hxV⟩ hxU
    dsimp only at hgt
    change 1 - 1 / ((V.card : ℝ) + 1) <
        (volume (C (iOf x) ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal at hgt
    rw [hshift, hball_x] at hgt
    have hpart : volume (B₀ ∩ Sx) + volume (B₀ \ Sx) = volume B₀ :=
      measure_inter_add_sdiff B₀ hSx_meas
    have hfin1 : volume (B₀ ∩ Sx) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hB₀_fin).ne
    have hfin2 : volume (B₀ \ Sx) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt hB₀_fin).ne
    have hpart_real :
        (volume (B₀ ∩ Sx)).toReal + (volume (B₀ \ Sx)).toReal = (volume B₀).toReal := by
      rw [← ENNReal.toReal_add hfin1 hfin2, hpart]
    have hm : (1 - 1 / ((V.card : ℝ) + 1)) * (volume B₀).toReal < (volume (B₀ ∩ Sx)).toReal :=
      (lt_div_iff₀ hB₀_real_pos).mp hgt
    have hrew : (1 - 1 / ((V.card : ℝ) + 1)) * (volume B₀).toReal =
        (volume B₀).toReal - (volume B₀).toReal / ((V.card : ℝ) + 1) := by ring
    linarith
  have hBad_lt : volume (B₀ ∩ (Bad₁ ∪ Bad₂)) < volume B₀ := by
    have hsub : B₀ ∩ (Bad₁ ∪ Bad₂) ⊆ (B₀ ∩ Bad₁) ∪ Bad₂ := by
      rintro t ⟨htB, ht1 | ht2⟩
      · exact Or.inl ⟨htB, ht1⟩
      · exact Or.inr ht2
    have hB₁_null : volume (B₀ ∩ Bad₁) = 0 := measure_mono_null Set.inter_subset_right hBad₁_null
    have hBad₂_fin : volume Bad₂ ≠ ⊤ := by
      have hsub2 : Bad₂ ⊆ B₀ := by
        intro t ht
        rcases Set.mem_iUnion₂.mp ht with ⟨_, _, htB, _⟩
        exact htB
      exact ((measure_mono hsub2).trans_lt hB₀_fin).ne
    have hU_fin : volume ((B₀ ∩ Bad₁) ∪ Bad₂) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨by simp [hB₁_null], hBad₂_fin.lt_top⟩)).ne
    have hBad_real : (volume (B₀ ∩ (Bad₁ ∪ Bad₂))).toReal < (volume B₀).toReal := by
      calc
        (volume (B₀ ∩ (Bad₁ ∪ Bad₂))).toReal ≤ (volume ((B₀ ∩ Bad₁) ∪ Bad₂)).toReal :=
          ENNReal.toReal_mono hU_fin (measure_mono hsub)
        _ ≤ (volume (B₀ ∩ Bad₁) + volume Bad₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨by simp [hB₁_null], hBad₂_fin⟩)
            (measure_union_le _ _)
        _ = (volume Bad₂).toReal := by rw [hB₁_null, zero_add]
        _ ≤ (∑ x ∈ UV, volume (B₀ \ (fun t ↦ x + t) ⁻¹' C (iOf x))).toReal := by
          refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun x _ ↦
            ((measure_mono Set.sdiff_subset).trans_lt hB₀_fin).ne) ?_
          exact measure_biUnion_finset_le UV _
        _ = ∑ x ∈ UV, (volume (B₀ \ (fun t ↦ x + t) ⁻¹' C (iOf x))).toReal :=
          ENNReal.toReal_sum fun x _ ↦ ((measure_mono Set.sdiff_subset).trans_lt hB₀_fin).ne
        _ < (volume B₀).toReal := by
          rcases UV.eq_empty_or_nonempty with hUV | hUV
          · simp [hUV, hB₀_real_pos]
          · calc
              ∑ x ∈ UV, (volume (B₀ \ (fun t ↦ x + t) ⁻¹' C (iOf x))).toReal <
                  ∑ _x ∈ UV, ((volume B₀).toReal / ((V.card : ℝ) + 1)) :=
                Finset.sum_lt_sum_of_nonempty hUV fun x hx ↦ hBad₂_lt x hx
              _ = (UV.card : ℝ) * ((volume B₀).toReal / ((V.card : ℝ) + 1)) := by simp
              _ ≤ (V.card : ℝ) * ((volume B₀).toReal / ((V.card : ℝ) + 1)) := by
                gcongr
                exact Finset.filter_subset (· ∈ ⋃ i, C i) V
              _ < (volume B₀).toReal := by
                have hden : (0 : ℝ) < (V.card : ℝ) + 1 := by positivity
                rw [mul_div_assoc', div_lt_iff₀ hden]
                nlinarith
    exact (ENNReal.toReal_lt_toReal
      ((measure_mono Set.inter_subset_left).trans_lt hB₀_fin).ne hB₀_fin.ne).mp hBad_real
  have hGood_ne : (B₀ \ (Bad₁ ∪ Bad₂)).Nonempty := by
    by_contra hmt
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hmt
    have hle : volume B₀ ≤ volume (B₀ ∩ (Bad₁ ∪ Bad₂)) :=
      measure_mono (Set.subset_inter Set.Subset.rfl hmt)
    exact not_lt_of_ge hle hBad_lt
  obtain ⟨t, htB, htBad⟩ := hGood_ne
  let c : E → Fin k := fun x ↦
    if hx : ∃ i : Fin k, x + t ∈ C i then Classical.choose hx else ⟨0, hk⟩
  have hc_mem : ∀ {x : E}, x + t ∈ ⋃ i, C i → x + t ∈ C (c x) := by
    intro x hx
    have hex : ∃ i : Fin k, x + t ∈ C i := Set.mem_iUnion.mp hx
    dsimp only [c]
    split_ifs
    exact Classical.choose_spec ‹_›
  refine ⟨c, ?_, ?_⟩
  · intro x hxV i hxi
    have hxU : x ∈ ⋃ j, C j := Set.mem_iUnion.mpr ⟨i, hxi⟩
    have hxUV : x ∈ UV := Finset.mem_filter.mpr ⟨hxV, hxU⟩
    have hxt_C : x + t ∈ C (iOf x) := by
      by_contra hnot
      exact htBad (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxUV, htB, hnot⟩))
    rw [hiOf_eq hxi] at hxt_C
    have hxtU : x + t ∈ ⋃ j, C j := Set.mem_iUnion.mpr ⟨i, hxt_C⟩
    by_contra hne
    exact Set.disjoint_left.mp (hC_disj hne) (hc_mem hxtU) hxt_C
  · intro x hxV y hyV hdist heq
    have hxtU : x + t ∈ ⋃ j, C j := by
      by_contra hnot
      exact htBad (Or.inl (Set.mem_iUnion₂.mpr ⟨x, hxV, hnot⟩))
    have hytU : y + t ∈ ⋃ j, C j := by
      by_contra hnot
      exact htBad (Or.inl (Set.mem_iUnion₂.mpr ⟨y, hyV, hnot⟩))
    have hxt_C : x + t ∈ C (c x) := hc_mem hxtU
    have hyt_C : y + t ∈ C (c x) := heq ▸ hc_mem hytU
    have hadj : (SimpleGraph.unitDistGraph E).Adj (x + t) (y + t) := by
      rw [SimpleGraph.unitDistGraph_adj, dist_add_right]
      exact hdist
    exact hC_indep (c x) hxt_C hyt_C hadj.ne hadj

/-- Every weakly proper measurable `k`-partition of `ℝ^d` (`1 ≤ d`, `0 < k`) can be upgraded to a
genuine everywhere-proper Lebesgue-measurable `k`-coloring of `ℝ^d`. -/
theorem IsWeaklyProperUnitPartition.admitsLebesgueProperUnitColoring {d k : ℕ} (hd : 1 ≤ d)
    (hk : 0 < k) {B : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsWeaklyProperUnitPartition d B) :
    AdmitsLebesgueProperUnitColoring d k := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C, hC_meas, hC_disj, hC_univ, _, hC_indep, hC_dens⟩ :=
    exists_conull_indep_borel_dense hd hk hB
  let ι := {p : E × Fin k // p.1 ∈ C p.2} ⊕ {p : E × E // dist p.1 p.2 = 1}
  let K : ι → Set (E → Fin k) := fun j ↦ match j with
    | .inl a => {f | f a.1.1 = a.1.2}
    | .inr b => {f | f b.1.1 ≠ f b.1.2}
  have hK_closed : ∀ j : ι, IsClosed (K j) := by
    rintro (a | b)
    · exact isClosed_singleton.preimage (continuous_apply a.1.1)
    · have hcont : Continuous (fun f : E → Fin k ↦ (f b.1.1, f b.1.2)) :=
        (continuous_apply b.1.1).prodMk (continuous_apply b.1.2)
      exact (isClosed_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage hcont
  have hFIP : ∀ s : Finset ι, (⋂ j ∈ s, K j).Nonempty := by
    intro s
    let V : Finset E := s.biUnion fun j ↦ match j with
      | .inl a => {a.1.1}
      | .inr b => {b.1.1, b.1.2}
    obtain ⟨c, hc_mem, hc_prop⟩ :=
      exists_finset_shift_coloring hk hC_meas hC_disj hC_univ hC_indep hC_dens V
    refine ⟨c, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    rcases j with a | b
    · have haV : a.1.1 ∈ V := Finset.mem_biUnion.mpr ⟨.inl a, hj, Finset.mem_singleton_self _⟩
      exact hc_mem a.1.1 haV a.1.2 a.2
    · have hb1V : b.1.1 ∈ V := Finset.mem_biUnion.mpr ⟨.inr b, hj, by simp⟩
      have hb2V : b.1.2 ∈ V := Finset.mem_biUnion.mpr ⟨.inr b, hj, by simp⟩
      exact hc_prop b.1.1 hb1V b.1.2 hb2V b.2
  obtain ⟨c₀, hc₀⟩ := CompactSpace.iInter_nonempty hK_closed hFIP
  rw [Set.mem_iInter] at hc₀
  rw [admitsLebesgueProperUnitColoring_iff]
  refine ⟨c₀, isLebesgueProperUnitColoring_iff.mpr
    ⟨fun x y hxy ↦ hc₀ (.inr ⟨(x, y), hxy⟩), fun i ↦ ?_⟩⟩
  have hsub : C i ⊆ c₀ ⁻¹' {i} := fun x hx ↦ hc₀ (.inl ⟨(x, i), hx⟩)
  have hdiff : c₀ ⁻¹' {i} \ C i ⊆ (⋃ j, C j)ᶜ := by
    intro x ⟨hcx, hnot⟩ hxU
    rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
    have hcj : c₀ x = j := hc₀ (.inl ⟨(x, j), hxj⟩)
    have hij : j = i := hcj.symm.trans hcx
    exact hnot (hij ▸ hxj)
  have hae : c₀ ⁻¹' {i} =ᵐ[volume] C i := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ hdiff hx) hC_univ, ?_⟩
    have hemt : C i \ c₀ ⁻¹' {i} = ∅ := Set.sdiff_eq_empty.mpr hsub
    simp [hemt]
  exact (hC_meas i).nullMeasurableSet.congr hae.symm

/-- If the planar weak-transfer property holds, then `χ(ℝ²) = χ_m(ℝ²)`. -/
theorem PlanarWeakTransfer.chromaticNumber_eq_measurableUnitChromaticNumber
    (h : PlanarWeakTransfer) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber =
      measurableUnitChromaticNumber 2 := by
  refine measurableUnitChromaticNumber_eq_chromaticNumber_of_forall_imp fun k hk hcol ↦ ?_
  obtain ⟨B, hB⟩ := (planarWeakTransfer_iff.mp h) hk hcol
  exact hB.admitsLebesgueProperUnitColoring (by omega) hk

end WeakCompletion

/-! ### 2. Explicit Borel polytope 15-coloring of `ℝ³` -/

section ThreeSpaceFifteen

/-- Stretched body-centered cubic (BCC) lattice vector indexed by `n = (n₁, n₂, n₃) ∈ ℤ³`:
`v(n₁, n₂, n₃) = (9 / 20) * (2n₁ + n₃, n₃, (19 / 20) * (2n₂ + n₃))`. -/
noncomputable def stretchedBCCLatticeVec (n : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(9 / 20 : ℝ) * (2 * (n.1 : ℝ) + n.2.2),
    (9 / 20 : ℝ) * (n.2.2 : ℝ),
    (9 / 20 : ℝ) * ((19 / 20 : ℝ) * (2 * (n.2.1 : ℝ) + n.2.2))]

/-- Definitional expansion of `PaperLib.MeasureTheory.stretchedBCCLatticeVec`. -/
theorem stretchedBCCLatticeVec_def (n : ℤ × ℤ × ℤ) :
    stretchedBCCLatticeVec n =
      !₂[(9 / 20 : ℝ) * (2 * (n.1 : ℝ) + n.2.2),
        (9 / 20 : ℝ) * (n.2.2 : ℝ),
        (9 / 20 : ℝ) * ((19 / 20 : ℝ) * (2 * (n.2.1 : ℝ) + n.2.2))] := by rfl

@[simp]
private theorem stretchedBCCLatticeVec_apply_zero (n : ℤ × ℤ × ℤ) :
    stretchedBCCLatticeVec n 0 = (9 / 20 : ℝ) * (2 * (n.1 : ℝ) + n.2.2) := rfl

@[simp]
private theorem stretchedBCCLatticeVec_apply_one (n : ℤ × ℤ × ℤ) :
    stretchedBCCLatticeVec n 1 = (9 / 20 : ℝ) * (n.2.2 : ℝ) := rfl

@[simp]
private theorem stretchedBCCLatticeVec_apply_two (n : ℤ × ℤ × ℤ) :
    stretchedBCCLatticeVec n 2 =
      (9 / 20 : ℝ) * ((19 / 20 : ℝ) * (2 * (n.2.1 : ℝ) + n.2.2)) := rfl

@[simp]
private theorem stretchedBCCLatticeVec_zero :
    stretchedBCCLatticeVec (0, 0, 0) = 0 := by
  ext j
  fin_cases j <;> simp

private theorem stretchedBCCLatticeVec_add (m n : ℤ × ℤ × ℤ) :
    stretchedBCCLatticeVec (m + n) =
      stretchedBCCLatticeVec m + stretchedBCCLatticeVec n := by
  ext j
  fin_cases j <;> simp [Int.cast_add] <;> ring

private theorem stretchedBCCLatticeVec_sub (m n : ℤ × ℤ × ℤ) :
    stretchedBCCLatticeVec (m - n) =
      stretchedBCCLatticeVec m - stretchedBCCLatticeVec n := by
  ext j
  fin_cases j <;> simp [Int.cast_sub] <;> ring

/-- The 14-facet symmetric convex polytope containing the Voronoi fundamental cell of the
stretched BCC lattice `stretchedBCCLatticeVec`. -/
def stretchedBCCPolytope : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | |z 0| ≤ 9 / 20 ∧ |z 1| ≤ 9 / 20 ∧ |z 2| ≤ 171 / 400 ∧
    |z 0| + |z 1| + (19 / 20 : ℝ) * |z 2| ≤ 10449 / 16000}

/-- Definitional expansion of `PaperLib.MeasureTheory.stretchedBCCPolytope`. -/
theorem stretchedBCCPolytope_def :
    stretchedBCCPolytope =
      {z : EuclideanSpace ℝ (Fin 3) |
        |z 0| ≤ 9 / 20 ∧ |z 1| ≤ 9 / 20 ∧ |z 2| ≤ 171 / 400 ∧
          |z 0| + |z 1| + (19 / 20 : ℝ) * |z 2| ≤ 10449 / 16000} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.stretchedBCCPolytope`. -/
@[grind =]
theorem mem_stretchedBCCPolytope_iff {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ stretchedBCCPolytope ↔
      |z 0| ≤ 9 / 20 ∧ |z 1| ≤ 9 / 20 ∧ |z 2| ≤ 171 / 400 ∧
        |z 0| + |z 1| + (19 / 20 : ℝ) * |z 2| ≤ 10449 / 16000 := Iff.rfl

/-- `stretchedBCCPolytope` is closed and hence Borel measurable. -/
theorem isClosed_stretchedBCCPolytope : IsClosed stretchedBCCPolytope := by
  have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ |z 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
  have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ |z 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 1)
  have hc2 : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ |z 2| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 2)
  have heq : stretchedBCCPolytope =
      {z | |z 0| ≤ 9 / 20} ∩ {z | |z 1| ≤ 9 / 20} ∩ {z | |z 2| ≤ 171 / 400} ∩
        {z | |z 0| + |z 1| + (19 / 20 : ℝ) * |z 2| ≤ 10449 / 16000} := by
    ext z
    simp only [mem_stretchedBCCPolytope_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (((isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)).inter
    (isClosed_le hc2 continuous_const)).inter
    (isClosed_le ((hc0.add hc1).add (continuous_const.mul hc2)) continuous_const)

/-- `stretchedBCCPolytope` is Borel measurable. -/
theorem measurableSet_stretchedBCCPolytope : MeasurableSet stretchedBCCPolytope :=
  isClosed_stretchedBCCPolytope.measurableSet

/-- Every point `z ∈ stretchedBCCPolytope` satisfies `‖z‖² ≤ 158841 / 640000 < 1 / 4`. -/
theorem norm_sq_le_of_mem_stretchedBCCPolytope {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ stretchedBCCPolytope) :
    ‖z‖ ^ 2 ≤ 158841 / 640000 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [← sq_abs (z 0), ← sq_abs (z 1), ← sq_abs (z 2)]
  set u0 : ℝ := |z 0|
  set u1 : ℝ := |z 1|
  set u2 : ℝ := |z 2|
  have hu0_nn : 0 ≤ u0 := abs_nonneg _
  have hu1_nn : 0 ≤ u1 := abs_nonneg _
  have hu2_nn : 0 ≤ u2 := abs_nonneg _
  obtain ⟨h0, h1, h2, hsum⟩ := hz
  change u0 ≤ 9 / 20 at h0
  change u1 ≤ 9 / 20 at h1
  change u2 ≤ 171 / 400 at h2
  change u0 + u1 + (19 / 20 : ℝ) * u2 ≤ 10449 / 16000 at hsum
  by_cases hs : u0 + u1 ≤ 9 / 20
  · by_cases hu2 : u2 ≤ 171 / 800
    · nlinarith
    · push Not at hu2
      nlinarith
  · push Not at hs
    have hprod : 0 ≤ (9 / 20 - u0) * (9 / 20 - u1) := mul_nonneg (by linarith) (by linarith)
    nlinarith

private theorem norm_lt_half_of_mem_stretchedBCCPolytope {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ stretchedBCCPolytope) :
    ‖z‖ < 1 / 2 := by
  have hsq := norm_sq_le_of_mem_stretchedBCCPolytope hz
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- Every point of `ℝ³` lies in `stretchedBCCLatticeVec n + stretchedBCCPolytope` for some
`n ∈ ℤ³`. -/
theorem exists_sub_stretchedBCCLatticeVec_mem_stretchedBCCPolytope
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ n : ℤ × ℤ × ℤ, x - stretchedBCCLatticeVec n ∈ stretchedBCCPolytope := by
  let B : ℤ := Nat.ceil (3 * (2 * ‖x‖ + 1))
  have hB_nn : (0 : ℤ) ≤ B := Int.natCast_nonneg _
  have hB_real : 3 * (2 * ‖x‖ + 1) ≤ (B : ℝ) := Nat.le_ceil _
  let I : Finset ℤ := Finset.Icc (-B) B
  let box : Finset (ℤ × ℤ × ℤ) := I ×ˢ (I ×ˢ I)
  have h0_mem : (0, 0, 0) ∈ box := by
    simp [box, I, hB_nn]
  have hbox_ne : box.Nonempty := ⟨(0, 0, 0), h0_mem⟩
  have hmin_out : ∀ m : ℤ × ℤ × ℤ, m ∉ box →
      ‖x - stretchedBCCLatticeVec (0, 0, 0)‖ < ‖x - stretchedBCCLatticeVec m‖ := by
    intro m hm
    rw [stretchedBCCLatticeVec_zero, sub_zero]
    have hcoord_le : ∀ (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
        |v j| - ‖x‖ ≤ ‖x - v‖ := by
      intro j v
      have h1 : |(x - v) j| ≤ ‖x - v‖ := PiLp.norm_apply_le (x - v) j
      have h2 : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
      have h3 : |v j| - |x j| ≤ |(x - v) j| := by
        have := abs_sub_abs_le_abs_sub (v j) (x j)
        rw [abs_sub_comm] at this
        simpa [PiLp.sub_apply] using this
      linarith
    have hB_gt : ∀ r : ℝ, (171 / 400 : ℝ) * (B : ℝ) < r → ‖x‖ < r - ‖x‖ := by
      intro r hr
      linarith [norm_nonneg x]
    have hout : B < |m.1| ∨ B < |m.2.1| ∨ B < |m.2.2| := by
      simp only [box, Finset.mem_product, I, Finset.mem_Icc, not_and_or, not_le] at hm
      simp only [lt_abs]
      rcases hm with (h | h) | (h | h) | (h | h)
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inr (by omega)))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl h))
    rcases hout with h1 | h2 | h3
    · by_cases h3' : B < |m.2.2|
      · have h3_real : (B : ℝ) < |(m.2.2 : ℝ)| := by exact_mod_cast h3'
        have hB_nn_r : (0 : ℝ) ≤ (B : ℝ) := Int.cast_nonneg hB_nn
        have hcomp : (171 / 400 : ℝ) * (B : ℝ) < |stretchedBCCLatticeVec m 1| := by
          rw [stretchedBCCLatticeVec_apply_one, abs_mul, abs_of_nonneg (by norm_num)]
          linarith
        exact (hB_gt _ hcomp).trans_le (hcoord_le 1 _)
      · push Not at h3'
        rw [lt_abs] at h1
        rw [abs_le] at h3'
        have h1_int : B < |2 * m.1 + m.2.2| := by
          rw [lt_abs]
          omega
        have h1_real : (B : ℝ) < |(2 * (m.1 : ℝ) + m.2.2)| := by exact_mod_cast h1_int
        have hB_nn_r : (0 : ℝ) ≤ (B : ℝ) := Int.cast_nonneg hB_nn
        have hcomp : (171 / 400 : ℝ) * (B : ℝ) < |stretchedBCCLatticeVec m 0| := by
          rw [stretchedBCCLatticeVec_apply_zero, abs_mul, abs_of_nonneg (by norm_num)]
          linarith
        exact (hB_gt _ hcomp).trans_le (hcoord_le 0 _)
    · by_cases h3' : B < |m.2.2|
      · have h3_real : (B : ℝ) < |(m.2.2 : ℝ)| := by exact_mod_cast h3'
        have hB_nn_r : (0 : ℝ) ≤ (B : ℝ) := Int.cast_nonneg hB_nn
        have hcomp : (171 / 400 : ℝ) * (B : ℝ) < |stretchedBCCLatticeVec m 1| := by
          rw [stretchedBCCLatticeVec_apply_one, abs_mul, abs_of_nonneg (by norm_num)]
          linarith
        exact (hB_gt _ hcomp).trans_le (hcoord_le 1 _)
      · push Not at h3'
        rw [lt_abs] at h2
        rw [abs_le] at h3'
        have h2_int : B < |2 * m.2.1 + m.2.2| := by
          rw [lt_abs]
          omega
        have h2_real : (B : ℝ) < |(2 * (m.2.1 : ℝ) + m.2.2)| := by exact_mod_cast h2_int
        have : (0 : ℝ) ≤ (B : ℝ) := Int.cast_nonneg hB_nn
        have hcomp : (171 / 400 : ℝ) * (B : ℝ) < |stretchedBCCLatticeVec m 2| := by
          rw [stretchedBCCLatticeVec_apply_two, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
            abs_of_nonneg (by norm_num)]
          linarith
        exact (hB_gt _ hcomp).trans_le (hcoord_le 2 _)
    · have h3_real : (B : ℝ) < |(m.2.2 : ℝ)| := by exact_mod_cast h3
      have hB_nn_r : (0 : ℝ) ≤ (B : ℝ) := Int.cast_nonneg hB_nn
      have hcomp : (171 / 400 : ℝ) * (B : ℝ) < |stretchedBCCLatticeVec m 1| := by
        rw [stretchedBCCLatticeVec_apply_one, abs_mul, abs_of_nonneg (by norm_num)]
        linarith
      exact (hB_gt _ hcomp).trans_le (hcoord_le 1 _)
  obtain ⟨n, _, hn_min⟩ :=
    Finset.exists_min_image box (fun m ↦ ‖x - stretchedBCCLatticeVec m‖ ^ 2) hbox_ne
  have hglobal : ∀ m : ℤ × ℤ × ℤ,
      ‖x - stretchedBCCLatticeVec n‖ ^ 2 ≤ ‖x - stretchedBCCLatticeVec m‖ ^ 2 := by
    intro m
    by_cases hm : m ∈ box
    · exact hn_min m hm
    · have h0 := hn_min (0, 0, 0) h0_mem
      have hlt := hmin_out m hm
      have hsq : ‖x - stretchedBCCLatticeVec (0, 0, 0)‖ ^ 2 ≤
          ‖x - stretchedBCCLatticeVec m‖ ^ 2 := by
        nlinarith [norm_nonneg (x - stretchedBCCLatticeVec (0, 0, 0)),
          norm_nonneg (x - stretchedBCCLatticeVec m)]
      exact h0.trans hsq
  let z : EuclideanSpace ℝ (Fin 3) := x - stretchedBCCLatticeVec n
  have hvor : ∀ δ : ℤ × ℤ × ℤ,
      2 * ⟪z, stretchedBCCLatticeVec δ⟫_ℝ ≤ ‖stretchedBCCLatticeVec δ‖ ^ 2 := by
    intro δ
    have hle := hglobal (n + δ)
    have hsub : x - stretchedBCCLatticeVec (n + δ) = z - stretchedBCCLatticeVec δ := by
      rw [stretchedBCCLatticeVec_add, sub_add_eq_sub_sub]
    change ‖z‖ ^ 2 ≤ ‖x - stretchedBCCLatticeVec (n + δ)‖ ^ 2 at hle
    rw [hsub, norm_sub_sq_real z (stretchedBCCLatticeVec δ)] at hle
    linarith
  have hz0 : |z 0| ≤ 9 / 20 := by
    have hpos := hvor (1, 0, 0)
    have hneg := hvor (-1, 0, 0)
    rw [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] at hpos hneg
    simp only [stretchedBCCLatticeVec_apply_zero, stretchedBCCLatticeVec_apply_one,
      stretchedBCCLatticeVec_apply_two, RCLike.inner_apply, conj_trivial, Int.cast_one,
      Int.cast_zero, Int.cast_neg] at hpos hneg
    rw [abs_le]
    constructor <;> linarith
  have hz1 : |z 1| ≤ 9 / 20 := by
    have hpos := hvor (-1, -1, 2)
    have hneg := hvor (1, 1, -2)
    rw [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] at hpos hneg
    simp only [stretchedBCCLatticeVec_apply_zero, stretchedBCCLatticeVec_apply_one,
      stretchedBCCLatticeVec_apply_two, RCLike.inner_apply, conj_trivial, Int.cast_one,
      Int.cast_neg, Int.cast_ofNat] at hpos hneg
    rw [abs_le]
    constructor <;> linarith
  have hz2 : |z 2| ≤ 171 / 400 := by
    have hpos := hvor (0, 1, 0)
    have hneg := hvor (0, -1, 0)
    rw [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] at hpos hneg
    simp only [stretchedBCCLatticeVec_apply_zero, stretchedBCCLatticeVec_apply_one,
      stretchedBCCLatticeVec_apply_two, RCLike.inner_apply, conj_trivial, Int.cast_one,
      Int.cast_zero, Int.cast_neg] at hpos hneg
    rw [abs_le]
    constructor <;> linarith
  have hzsum : |z 0| + |z 1| + (19 / 20 : ℝ) * |z 2| ≤ 10449 / 16000 := by
    have hcorner : ∀ (e0 e1 e2 : ℤ), (e0 = 1 ∨ e0 = -1) → (e1 = 1 ∨ e1 = -1) →
        (e2 = 1 ∨ e2 = -1) →
        (e0 : ℝ) * z 0 + (e1 : ℝ) * z 1 + (19 / 20 : ℝ) * (e2 : ℝ) * z 2 ≤
          10449 / 16000 := by
      intro e0 e1 e2 he0 he1 he2
      have hv := hvor ((e0 - e1) / 2, (e2 - e1) / 2, e1)
      rw [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three] at hv
      simp only [stretchedBCCLatticeVec_apply_zero, stretchedBCCLatticeVec_apply_one,
        stretchedBCCLatticeVec_apply_two, RCLike.inner_apply, conj_trivial] at hv
      rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
        norm_num at hv ⊢ <;> linarith
    rcases le_total 0 (z 0) with hz0' | hz0' <;>
      rcases le_total 0 (z 1) with hz1' | hz1' <;>
      rcases le_total 0 (z 2) with hz2' | hz2'
    · simpa [abs_of_nonneg hz0', abs_of_nonneg hz1', abs_of_nonneg hz2'] using
        hcorner 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · simpa [abs_of_nonneg hz0', abs_of_nonneg hz1', abs_of_nonpos hz2', mul_neg] using
        hcorner 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    · simpa [abs_of_nonneg hz0', abs_of_nonpos hz1', abs_of_nonneg hz2'] using
        hcorner 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    · simpa [abs_of_nonneg hz0', abs_of_nonpos hz1', abs_of_nonpos hz2', mul_neg] using
        hcorner 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    · simpa [abs_of_nonpos hz0', abs_of_nonneg hz1', abs_of_nonneg hz2'] using
        hcorner (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    · simpa [abs_of_nonpos hz0', abs_of_nonneg hz1', abs_of_nonpos hz2', mul_neg] using
        hcorner (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    · simpa [abs_of_nonpos hz0', abs_of_nonpos hz1', abs_of_nonneg hz2'] using
        hcorner (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    · simpa [abs_of_nonpos hz0', abs_of_nonpos hz1', abs_of_nonpos hz2', mul_neg] using
        hcorner (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  exact ⟨n, hz0, hz1, hz2, hzsum⟩

/-- Every point `x ∈ ℝ³` lies in `stretchedBCCLatticeVec n + stretchedBCCPolytope` for some
decoded natural-number lattice index `k : ℕ`. -/
theorem exists_nat_sub_stretchedBCCLatticeVec_mem (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ k : ℕ, x - stretchedBCCLatticeVec
      ((Encodable.decode k : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)) ∈ stretchedBCCPolytope := by
  obtain ⟨n, hn⟩ := exists_sub_stretchedBCCLatticeVec_mem_stretchedBCCPolytope x
  refine ⟨Encodable.encode n, ?_⟩
  rw [Encodable.encodek]
  exact hn

/-- Index of the first enumerated stretched-BCC tile containing `x ∈ ℝ³`. -/
noncomputable def threeSpaceTileIndex (x : EuclideanSpace ℝ (Fin 3)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_nat_sub_stretchedBCCLatticeVec_mem x)

/-- Definitional expansion of `PaperLib.MeasureTheory.threeSpaceTileIndex`. -/
theorem threeSpaceTileIndex_def (x : EuclideanSpace ℝ (Fin 3)) :
    threeSpaceTileIndex x =
      @Nat.find _ (Classical.decPred _) (exists_nat_sub_stretchedBCCLatticeVec_mem x) := by rfl

/-- Explicit Borel-measurable proper `15`-coloring of `ℝ³`, assigning to `x` the modulo-`15`
coset `(3 n₁ + 5 n₂ + n₃) mod 15` of the first enumerated stretched-BCC tile containing `x`. -/
noncomputable def threeSpaceFifteenColoring (x : EuclideanSpace ℝ (Fin 3)) : Fin 15 :=
  let n := (Encodable.decode (threeSpaceTileIndex x) : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)
  ⟨((3 * n.1 + 5 * n.2.1 + n.2.2) % 15).toNat, by omega⟩

/-- Definitional expansion of `PaperLib.MeasureTheory.threeSpaceFifteenColoring`. -/
theorem threeSpaceFifteenColoring_def (x : EuclideanSpace ℝ (Fin 3)) :
    threeSpaceFifteenColoring x =
      let n := (Encodable.decode (threeSpaceTileIndex x) : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)
      ⟨((3 * n.1 + 5 * n.2.1 + n.2.2) % 15).toNat, by omega⟩ := by rfl

/-- `threeSpaceFifteenColoring` is Borel measurable on `ℝ³`. -/
theorem measurable_threeSpaceFifteenColoring : Measurable threeSpaceFifteenColoring := by
  classical
  have htile : Measurable threeSpaceTileIndex := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : threeSpaceTileIndex ⁻¹' {k} =
        {x : EuclideanSpace ℝ (Fin 3) |
          x - stretchedBCCLatticeVec
            ((Encodable.decode k : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)) ∈
              stretchedBCCPolytope} ∩
          ⋂ j ∈ Finset.range k,
            {x : EuclideanSpace ℝ (Fin 3) |
              x - stretchedBCCLatticeVec
                ((Encodable.decode j : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)) ∈
                  stretchedBCCPolytope}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, threeSpaceTileIndex]
      exact Nat.find_eq_iff (exists_nat_sub_stretchedBCCLatticeVec_mem x)
    have hmeas_tile : ∀ j : ℕ, MeasurableSet
        {x : EuclideanSpace ℝ (Fin 3) |
          x - stretchedBCCLatticeVec
            ((Encodable.decode j : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)) ∈
              stretchedBCCPolytope} := by
      intro j
      exact (continuous_id.sub continuous_const).measurable measurableSet_stretchedBCCPolytope
    rw [hpre]
    exact (hmeas_tile k).inter
      (MeasurableSet.biInter (Set.toFinite _).countable fun j _ ↦ (hmeas_tile j).compl)
  let colOfIdx : ℕ → Fin 15 := fun k ↦
    let n := (Encodable.decode k : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)
    ⟨((3 * n.1 + 5 * n.2.1 + n.2.2) % 15).toNat, by omega⟩
  have hcomp : threeSpaceFifteenColoring = colOfIdx ∘ threeSpaceTileIndex := rfl
  rw [hcomp]
  exact (measurable_of_countable colOfIdx).comp htile

private theorem lattice_diff_bound {m1 m2 m3 : ℤ}
    (hne : ¬ (m1 = 0 ∧ m2 = 0 ∧ m3 = 0))
    (hp12 : m1 % 2 = m2 % 2) (hp23 : m2 % 2 = m3 % 2)
    (hmod : (3 * m1 - 6 * m2 + 5 * m3) % 30 = 0)
    (hlt : 81 * (400 * m1 ^ 2 + 400 * m2 ^ 2 + 361 * m3 ^ 2) < 640000) :
    (|m1| + |m2| = 4 ∧ |m3| = 3) := by
  have hm1_bd : -4 ≤ m1 ∧ m1 ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg m2, sq_nonneg m3]
  have hm2_bd : -4 ≤ m2 ∧ m2 ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg m1, sq_nonneg m3]
  have hm3_bd : -4 ≤ m3 ∧ m3 ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg m1, sq_nonneg m2]
  have hpar := Int.emod_two_eq_zero_or_one m2
  rcases hpar with hm2_even | hm2_odd
  · have : m1 % 2 = 0 := hp12.trans hm2_even
    have : m3 % 2 = 0 := hp23.symm.trans hm2_even
    let k1 : ℤ := m1 / 2
    let k2 : ℤ := m2 / 2
    let k3 : ℤ := m3 / 2
    have hm1_eq : m1 = 2 * k1 := by omega
    have hm2_eq : m2 = 2 * k2 := by omega
    have hm3_eq : m3 = 2 * k3 := by omega
    have hk3_zero : k3 = 0 := by omega
    have hk12_ne : ¬ (k1 = 0 ∧ k2 = 0) := by omega
    have hk_mod : (k1 - 2 * k2) % 5 = 0 := by omega
    have hk1_lo : -2 ≤ k1 := by omega
    have hk1_hi : k1 ≤ 2 := by omega
    have hk2_lo : -2 ≤ k2 := by omega
    have hk2_hi : k2 ≤ 2 := by omega
    have hk_sq : 5 ≤ k1 ^ 2 + k2 ^ 2 := by
      interval_cases k1 <;> interval_cases k2 <;> omega
    rw [hm1_eq, hm2_eq, hm3_eq, hk3_zero] at hlt
    nlinarith
  · have hm1_val : m1 = -3 ∨ m1 = -1 ∨ m1 = 1 ∨ m1 = 3 := by omega
    have hm2_val : m2 = -3 ∨ m2 = -1 ∨ m2 = 1 ∨ m2 = 3 := by omega
    have hm3_val : m3 = -3 ∨ m3 = 3 := by omega
    rcases hm1_val with rfl | rfl | rfl | rfl <;>
      rcases hm2_val with rfl | rfl | rfl | rfl <;>
      rcases hm3_val with rfl | rfl <;>
      norm_num at hmod
    all_goals norm_num

/-- `threeSpaceFifteenColoring` is a Lebesgue-measurable proper `15`-coloring of `ℝ³`. -/
theorem isLebesgueProperUnitColoring_threeSpaceFifteenColoring :
    IsLebesgueProperUnitColoring 3 15 threeSpaceFifteenColoring := by
  refine isLebesgueProperUnitColoring_iff_nullMeasurable.mpr
    ⟨?_, measurable_threeSpaceFifteenColoring.nullMeasurable⟩
  intro x y hdist heq
  let n : ℤ × ℤ × ℤ :=
    (Encodable.decode (threeSpaceTileIndex x) : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)
  let n' : ℤ × ℤ × ℤ :=
    (Encodable.decode (threeSpaceTileIndex y) : Option (ℤ × ℤ × ℤ)).getD (0, 0, 0)
  let z1 : EuclideanSpace ℝ (Fin 3) := x - stretchedBCCLatticeVec n
  let z2 : EuclideanSpace ℝ (Fin 3) := y - stretchedBCCLatticeVec n'
  have hz1 : z1 ∈ stretchedBCCPolytope :=
    @Nat.find_spec _ (Classical.decPred _) (exists_nat_sub_stretchedBCCLatticeVec_mem x)
  have hz2 : z2 ∈ stretchedBCCPolytope :=
    @Nat.find_spec _ (Classical.decPred _) (exists_nat_sub_stretchedBCCLatticeVec_mem y)
  have hz1_half : ‖z1‖ < 1 / 2 := norm_lt_half_of_mem_stretchedBCCPolytope hz1
  have hz2_half : ‖z2‖ < 1 / 2 := norm_lt_half_of_mem_stretchedBCCPolytope hz2
  let d : ℤ × ℤ × ℤ := n' - n
  let w : EuclideanSpace ℝ (Fin 3) := stretchedBCCLatticeVec d
  have hyx_eq : y - x = w + (z2 - z1) := by
    simp only [w, z1, z2, d, stretchedBCCLatticeVec_sub]
    abel
  have hnorm_yx : ‖y - x‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hdist
  have hcongr : (3 * d.1 + 5 * d.2.1 + d.2.2) % 15 = 0 := by
    have hval : (threeSpaceFifteenColoring x).val = (threeSpaceFifteenColoring y).val :=
      congrArg Fin.val heq
    dsimp only [threeSpaceFifteenColoring] at hval
    change ((3 * n.1 + 5 * n.2.1 + n.2.2) % 15).toNat =
      ((3 * n'.1 + 5 * n'.2.1 + n'.2.2) % 15).toNat at hval
    have hd1 : d.1 = n'.1 - n.1 := rfl
    have hd2 : d.2.1 = n'.2.1 - n.2.1 := rfl
    have hd3 : d.2.2 = n'.2.2 - n.2.2 := rfl
    omega
  by_cases hd0 : d = (0, 0, 0)
  · have hw0 : w = 0 := by simp [w, hd0]
    rw [hw0, zero_add] at hyx_eq
    have hle : ‖y - x‖ ≤ ‖z2‖ + ‖z1‖ := hyx_eq ▸ norm_sub_le z2 z1
    linarith
  · by_cases hw2 : 2 ≤ ‖w‖
    · have hle : ‖w‖ - ‖z1 - z2‖ ≤ ‖w - (z1 - z2)‖ := norm_sub_norm_le w (z1 - z2)
      rw [show w - (z1 - z2) = w + (z2 - z1) by abel, ← hyx_eq, norm_sub_rev z1 z2] at hle
      have htri : ‖z2 - z1‖ ≤ ‖z2‖ + ‖z1‖ := norm_sub_le z2 z1
      linarith
    · push Not at hw2
      have hw_sq : ‖w‖ ^ 2 < 4 := by
        nlinarith [norm_nonneg w]
      let m1 : ℤ := 2 * d.1 + d.2.2
      let m2 : ℤ := d.2.2
      let m3 : ℤ := 2 * d.2.1 + d.2.2
      have hm_ne : ¬ (m1 = 0 ∧ m2 = 0 ∧ m3 = 0) := by
        intro ⟨h1, h2, h3⟩
        apply hd0
        rw [Prod.ext_iff, Prod.ext_iff]
        dsimp only
        exact ⟨by omega, by omega, by omega⟩
      have hp12 : m1 % 2 = m2 % 2 := by omega
      have hp23 : m2 % 2 = m3 % 2 := by omega
      have hmod30 : (3 * m1 - 6 * m2 + 5 * m3) % 30 = 0 := by omega
      have hw_sq_eq : ‖w‖ ^ 2 =
          (81 / 160000 : ℝ) * (400 * (m1 : ℝ) ^ 2 + 400 * (m2 : ℝ) ^ 2 + 361 * (m3 : ℝ) ^ 2) := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [w, stretchedBCCLatticeVec_apply_zero, stretchedBCCLatticeVec_apply_one,
          stretchedBCCLatticeVec_apply_two, m1, m2, m3, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat]
        ring
      have hlt_real : (81 * (400 * m1 ^ 2 + 400 * m2 ^ 2 + 361 * m3 ^ 2) : ℝ) < 640000 := by
        linarith
      have hlt_int : 81 * (400 * m1 ^ 2 + 400 * m2 ^ 2 + 361 * m3 ^ 2) < 640000 := by
        exact_mod_cast hlt_real
      obtain ⟨hm12, hm3⟩ := lattice_diff_bound hm_ne hp12 hp23 hmod30 hlt_int
      let e1 : ℝ := if 0 ≤ m1 then 1 else -1
      let e2 : ℝ := if 0 ≤ m2 then 1 else -1
      let e3 : ℝ := if 0 ≤ m3 then 1 else -1
      let a : EuclideanSpace ℝ (Fin 3) := !₂[e1, e2, (19 / 20 : ℝ) * e3]
      have ha0 : a 0 = e1 := rfl
      have ha1 : a 1 = e2 := rfl
      have ha2 : a 2 = (19 / 20 : ℝ) * e3 := rfl
      have ha_norm : ‖a‖ ^ 2 = 1161 / 400 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ha0, ha1, ha2]
        have he1 : e1 ^ 2 = 1 := by dsimp [e1]; split_ifs <;> norm_num
        have he2 : e2 ^ 2 = 1 := by dsimp [e2]; split_ifs <;> norm_num
        have he3 : e3 ^ 2 = 1 := by dsimp [e3]; split_ifs <;> norm_num
        nlinarith
      have he_abs : e1 * (m1 : ℝ) = |(m1 : ℝ)| ∧ e2 * (m2 : ℝ) = |(m2 : ℝ)| ∧
          e3 * (m3 : ℝ) = |(m3 : ℝ)| := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [e1]; split_ifs with h
          · rw [one_mul, abs_of_nonneg (Int.cast_nonneg h)]
          · rw [neg_one_mul, abs_of_neg (Int.cast_lt_zero.mpr (lt_of_not_ge h))]
        · dsimp [e2]; split_ifs with h
          · rw [one_mul, abs_of_nonneg (Int.cast_nonneg h)]
          · rw [neg_one_mul, abs_of_neg (Int.cast_lt_zero.mpr (lt_of_not_ge h))]
        · dsimp [e3]; split_ifs with h
          · rw [one_mul, abs_of_nonneg (Int.cast_nonneg h)]
          · rw [neg_one_mul, abs_of_neg (Int.cast_lt_zero.mpr (lt_of_not_ge h))]
      have ha_w : ⟪a, w⟫_ℝ = 24147 / 8000 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three, ha0, ha1, ha2]
        simp only [w, stretchedBCCLatticeVec_apply_zero, stretchedBCCLatticeVec_apply_one,
          stretchedBCCLatticeVec_apply_two, RCLike.inner_apply, conj_trivial]
        have hm12_real : |(m1 : ℝ)| + |(m2 : ℝ)| = 4 := by exact_mod_cast hm12
        have hm3_real : |(m3 : ℝ)| = 3 := by exact_mod_cast hm3
        have hm1_def : (2 * (d.1 : ℝ) + (d.2.2 : ℝ)) = (m1 : ℝ) := by
          simp [m1, Int.cast_add, Int.cast_mul]
        have hm2_def : (d.2.2 : ℝ) = (m2 : ℝ) := rfl
        have hm3_def : (2 * (d.2.1 : ℝ) + (d.2.2 : ℝ)) = (m3 : ℝ) := by
          simp [m3, Int.cast_add, Int.cast_mul]
        rw [hm1_def, hm2_def, hm3_def]
        have heq1 : ((9 / 20 : ℝ) * (m1 : ℝ)) * e1 = (9 / 20 : ℝ) * |(m1 : ℝ)| := by
          linarith [he_abs.1]
        have heq2 : ((9 / 20 : ℝ) * (m2 : ℝ)) * e2 = (9 / 20 : ℝ) * |(m2 : ℝ)| := by
          linarith [he_abs.2.1]
        have heq3 : ((9 / 20 : ℝ) * ((19 / 20 : ℝ) * (m3 : ℝ))) * ((19 / 20 : ℝ) * e3) =
            (9 / 20 : ℝ) * ((361 / 400 : ℝ) * |(m3 : ℝ)|) := by
          linarith [he_abs.2.2]
        rw [heq1, heq2, heq3]
        linarith
      have ha_poly : ∀ z ∈ stretchedBCCPolytope, |⟪a, z⟫_ℝ| ≤ 10449 / 16000 := by
        intro z hz
        rw [PiLp.inner_apply, Fin.sum_univ_three, ha0, ha1, ha2]
        simp only [RCLike.inner_apply, conj_trivial]
        have htri : |z 0 * e1 + z 1 * e2 + z 2 * ((19 / 20 : ℝ) * e3)| ≤
            |z 0 * e1| + |z 1 * e2| + |z 2 * ((19 / 20 : ℝ) * e3)| :=
          (abs_add_le (z 0 * e1 + z 1 * e2) (z 2 * ((19 / 20 : ℝ) * e3))).trans
            (add_le_add (abs_add_le (z 0 * e1) (z 1 * e2)) le_rfl)
        have ha1' : |e1| = 1 := by dsimp [e1]; split_ifs <;> norm_num
        have ha2' : |e2| = 1 := by dsimp [e2]; split_ifs <;> norm_num
        have ha3' : |e3| = 1 := by dsimp [e3]; split_ifs <;> norm_num
        have ha19 : |(19 / 20 : ℝ)| = 19 / 20 := abs_of_nonneg (by norm_num)
        rw [abs_mul, ha1', mul_one, abs_mul, ha2', mul_one, abs_mul, abs_mul,
          ha19, ha3', mul_one, mul_comm (|z 2|)] at htri
        exact htri.trans hz.2.2.2
      have ha_z1 := ha_poly z1 hz1
      have ha_z2 := ha_poly z2 hz2
      have ha_yx : 6849 / 4000 ≤ ⟪a, y - x⟫_ℝ := by
        rw [hyx_eq, inner_add_right, inner_sub_right, ha_w]
        rw [abs_le] at ha_z1 ha_z2
        linarith
      have hcs : ⟪a, y - x⟫_ℝ ≤ ‖a‖ * ‖y - x‖ := real_inner_le_norm a (y - x)
      rw [hnorm_yx, mul_one] at hcs
      have hsq : (6849 / 4000 : ℝ) ^ 2 ≤ ‖a‖ ^ 2 := by
        nlinarith [norm_nonneg a]
      rw [ha_norm] at hsq
      norm_num at hsq

/-- Three-dimensional Euclidean space `ℝ³` admits a Lebesgue-measurable proper `15`-coloring. -/
theorem admitsLebesgueProperUnitColoring_three_fifteen :
    AdmitsLebesgueProperUnitColoring 3 15 :=
  admitsLebesgueProperUnitColoring_iff.mpr
    ⟨threeSpaceFifteenColoring, isLebesgueProperUnitColoring_threeSpaceFifteenColoring⟩

/-- Measurable chromatic upper bound in `ℝ³`: `χ_m(ℝ³) ≤ 15`. -/
theorem measurableUnitChromaticNumber_three_le_fifteen :
    measurableUnitChromaticNumber 3 ≤ 15 :=
  measurableUnitChromaticNumber_le_iff.mpr admitsLebesgueProperUnitColoring_three_fifteen

/-- Ordinary chromatic upper bound in `ℝ³`: `χ(ℝ³) ≤ 15`. -/
theorem chromaticNumber_unitDistGraph_three_le_fifteen :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).chromaticNumber ≤ 15 :=
  (chromaticNumber_unitDistGraph_le_measurableUnitChromaticNumber 3).trans
    measurableUnitChromaticNumber_three_le_fifteen

end ThreeSpaceFifteen

end PaperLib.MeasureTheory
