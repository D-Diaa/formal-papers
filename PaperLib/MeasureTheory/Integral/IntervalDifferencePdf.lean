module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# One-Dimensional Interval Difference Densities and Cube Distance CDFs

This module develops explicit probability density functions for one-dimensional interval
coordinate differences and three-dimensional ball-integral representations of pairwise Euclidean
distance cumulative distribution functions on adjacent half-cubes and on the unit cube, proved
under standard Lean axioms:

1. **One-dimensional interval difference PDFs**:
   * `MeasureTheory.unitIntervalDiffPdf`: triangular density `2 - 2 * x` on `[0, 1]` for
     `|X - Y|` with independent `X, Y ~ Uniform([0, 1])`
     (`MeasureTheory.map_abs_sub_uniformUnitInterval`).
   * `MeasureTheory.halfIntervalDiffPdf`: tent density `4 * x` on `[0, 1 / 2]` and `4 - 4 * x` on
     `(1 / 2, 1]` for `|X - Y|` with independent `X ~ Uniform([0, 1 / 2])` and
     `Y ~ Uniform([1 / 2, 1])` (`MeasureTheory.map_abs_sub_uniformHalfIntervals`).
2. **Three-dimensional half-cube and unit-cube distance CDFs**:
   * `MeasureTheory.halfCubeDistanceCdf` and `MeasureTheory.halfCubeDistanceCdf_eq_measureReal`:
     exact three-dimensional ball-integral representation of the probability `dist p.1 p.2 ≤ r`
     for independent uniform points `p.1 ∈ [0, 1 / 2] × [0, 1]^2` and
     `p.2 ∈ [1 / 2, 1] × [0, 1]^2`.
   * `MeasureTheory.unitCubeDistanceCdf` and `MeasureTheory.unitCubeDistanceCdf_eq_measureReal`:
     exact three-dimensional ball-integral representation of the probability `dist p.1 p.2 ≤ r`
     for independent uniform points in `[0, 1]^3`.

## Main declarations

* `MeasureTheory.unitIntervalDiffPdf`, `MeasureTheory.unitIntervalDiffPdf_def`,
  `MeasureTheory.unitIntervalDiffPdf_of_mem`, `MeasureTheory.unitIntervalDiffPdf_of_not_mem`,
  `MeasureTheory.unitIntervalDiffPdf_nonneg`, `MeasureTheory.measurable_unitIntervalDiffPdf`,
  `MeasureTheory.integral_unitIntervalDiffPdf`, `MeasureTheory.map_abs_sub_uniformUnitInterval`
* `MeasureTheory.halfIntervalDiffPdf`, `MeasureTheory.halfIntervalDiffPdf_def`,
  `MeasureTheory.halfIntervalDiffPdf_of_mem_left`,
  `MeasureTheory.halfIntervalDiffPdf_of_mem_right`,
  `MeasureTheory.halfIntervalDiffPdf_of_not_mem`, `MeasureTheory.halfIntervalDiffPdf_nonneg`,
  `MeasureTheory.measurable_halfIntervalDiffPdf`, `MeasureTheory.integral_halfIntervalDiffPdf`,
  `MeasureTheory.map_abs_sub_uniformHalfIntervals`
* `MeasureTheory.halfCubeDistanceCdf`, `MeasureTheory.halfCubeDistanceCdf_def`,
  `MeasureTheory.halfCubeDistanceCdf_of_neg`, `MeasureTheory.halfCubeDistanceCdf_eq_measureReal`
* `MeasureTheory.unitCubeDistanceCdf`, `MeasureTheory.unitCubeDistanceCdf_def`,
  `MeasureTheory.unitCubeDistanceCdf_of_neg`, `MeasureTheory.unitCubeDistanceCdf_eq_measureReal`
-/

public section

open scoped ENNReal Real Topology
open MeasureTheory Set

noncomputable section

namespace MeasureTheory

/-! ### 1. One-Dimensional Interval Difference Distance PDFs -/

/-- Probability density function of `|X - Y|` for independent uniform random variables `X, Y` on
`[0, 1]`, given by `2 - 2 * x` on `[0, 1]` and `0` elsewhere. -/
def unitIntervalDiffPdf (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then 2 - 2 * x else 0

theorem unitIntervalDiffPdf_def (x : ℝ) :
    unitIntervalDiffPdf x = if 0 ≤ x ∧ x ≤ 1 then 2 - 2 * x else 0 := by rfl

@[simp]
theorem unitIntervalDiffPdf_of_mem {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    unitIntervalDiffPdf x = 2 - 2 * x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem unitIntervalDiffPdf_of_not_mem {x : ℝ} (hx : ¬ (0 ≤ x ∧ x ≤ 1)) :
    unitIntervalDiffPdf x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Nonnegativity of `unitIntervalDiffPdf` on `ℝ`. -/
@[simp]
theorem unitIntervalDiffPdf_nonneg (x : ℝ) : 0 ≤ unitIntervalDiffPdf x := by
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · rw [unitIntervalDiffPdf_of_mem hx]; linarith
  · rw [unitIntervalDiffPdf_of_not_mem hx]

/-- Borel measurability of `unitIntervalDiffPdf`. -/
@[fun_prop]
theorem measurable_unitIntervalDiffPdf : Measurable unitIntervalDiffPdf := by
  refine Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) ?_ measurable_const
  fun_prop

private lemma intervalIntegral_linear_eq {a b c d : ℝ} (hc : c ≠ 0) :
    ∫ x in a..b, (c * x + d) =
      (c * b + d) ^ 2 / (2 * c) - (c * a + d) ^ 2 / (2 * c) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ (c * x + d) ^ 2 / (2 * c)) (f' := fun x : ℝ ↦ c * x + d)
    (a := a) (b := b)
    (fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t + d) c x := by
        simpa using ((hasDerivAt_id' x).const_mul c).add_const d
      exact ((hlin.fun_pow 2).div_const (2 * c)).congr_deriv (by field_simp; ring))
    ((by fun_prop : Continuous (fun x : ℝ ↦ c * x + d)).intervalIntegrable a b)

private lemma intervalIntegral_unitIntervalDiffPdf_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..c, unitIntervalDiffPdf x = 2 * c - c ^ 2 := by
  have hcongr : Set.EqOn unitIntervalDiffPdf (fun x : ℝ ↦ (-2) * x + 2) (Set.uIcc 0 c) := by
    intro x hx; rw [Set.uIcc_of_le hc0] at hx
    dsimp only; rw [unitIntervalDiffPdf_of_mem ⟨hx.1, hx.2.trans hc1⟩]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_linear_eq (by norm_num)]; ring

/-- Total integral of `unitIntervalDiffPdf` over `ℝ` equals `1`. -/
theorem integral_unitIntervalDiffPdf : ∫ x, unitIntervalDiffPdf x ∂volume = 1 := by
  have h_ind : unitIntervalDiffPdf = (Set.Icc (0 : ℝ) 1).indicator unitIntervalDiffPdf := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx]
    · simp [hx, unitIntervalDiffPdf_of_not_mem (by simpa [Set.mem_Icc] using hx)]
  rw [h_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_unitIntervalDiffPdf_eq zero_le_one le_rfl]
  norm_num

private lemma integral_min_one_add_sub_max_zero_sub {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..1, (min 1 (x + c) - max 0 (x - c)) = 2 * c - c ^ 2 := by
  have hcont1 : Continuous (fun x : ℝ ↦ min 1 (x + c)) := by fun_prop
  have hcont2 : Continuous (fun x : ℝ ↦ max 0 (x - c)) := by fun_prop
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
    (hcont2.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..1, min 1 (x + c) = (1 - c ^ 2) / 2 + c := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := 1 - c) (hcont1.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _)]
    have ha : ∫ x in (0 : ℝ)..(1 - c), min 1 (x + c) = (1 - c ^ 2) / 2 := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ min 1 (x + c)) (fun x : ℝ ↦ 1 * x + c)
          (Set.uIcc 0 (1 - c)) := fun x hx ↦ by
        rw [Set.uIcc_of_le (sub_nonneg.mpr hc1)] at hx
        dsimp only; rw [one_mul, min_eq_right (by linarith [hx.2])]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_linear_eq one_ne_zero]; ring
    have hb : ∫ x in (1 - c)..1, min 1 (x + c) = c := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ min 1 (x + c)) (fun _ : ℝ ↦ (1 : ℝ))
          (Set.uIcc (1 - c) 1) := fun x hx ↦ by
        rw [Set.uIcc_of_le (sub_le_self 1 hc0)] at hx; exact min_eq_left (by linarith [hx.1])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [ha, hb]
  have h2 : ∫ x in (0 : ℝ)..1, max 0 (x - c) = (1 - c) ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := c) (hcont2.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have ha : ∫ x in (0 : ℝ)..c, max 0 (x - c) = 0 := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ max 0 (x - c)) (fun _ : ℝ ↦ (0 : ℝ))
          (Set.uIcc 0 c) := fun x hx ↦ by
        rw [Set.uIcc_of_le hc0] at hx; exact max_eq_left (by linarith [hx.2])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hb : ∫ x in c..1, max 0 (x - c) = (1 - c) ^ 2 / 2 := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ max 0 (x - c)) (fun x : ℝ ↦ 1 * x + (-c))
          (Set.uIcc c 1) := fun x hx ↦ by
        rw [Set.uIcc_of_le hc1] at hx
        dsimp only; rw [one_mul, ← sub_eq_add_neg, max_eq_right (by linarith [hx.1])]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_linear_eq one_ne_zero]; ring
    rw [ha, hb, zero_add]
  rw [h1, h2]; ring

private lemma setLIntegral_abs_sub_neg (w : ℝ≥0∞) {s t : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ} (ha : a < 0) :
    ∫⁻ x in s, w * volume (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩ t) =
      0 := by
  refine setLIntegral_eq_zero hs fun x _ ↦ ?_
  have hempty : (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩ t) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨h1, _⟩
    change |x - y| ≤ a at h1
    linarith [abs_nonneg (x - y)]
  simp [hempty]

private lemma map_abs_sub_eq_withDensity_of_Iic
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {pdf : ℝ → ℝ} (hmeas : Measurable pdf) (hnn : ∀ x, 0 ≤ pdf x)
    (hsupp : ∀ x, ¬ (0 ≤ x ∧ x ≤ 1) → pdf x = 0)
    {C : ℝ} (hbound : ∀ x, ‖pdf x‖ ≤ C)
    (hneg : ∀ a < 0, ∫⁻ x, ν (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a) ∂μ = 0)
    (hpos : ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x, ν (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a) ∂μ =
        ENNReal.ofReal (∫ x in (0 : ℝ)..(min a 1), pdf x)) :
    (μ.prod ν).map (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (pdf x)) := by
  have hmeas_sub : Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) := by fun_prop
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hmeas_sub measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic,
    Measure.prod_apply (measurableSet_Iic.preimage hmeas_sub)]
  by_cases ha : a < 0
  · rw [hneg a ha]
    symm
    refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
    have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := fun ⟨h0, _⟩ ↦ by linarith [Set.mem_Iic.mp hx]
    simp [hsupp x hnot]
  · push Not at ha
    rw [hpos a ha]
    set c : ℝ := min a 1
    have hc0 : 0 ≤ c := le_min ha zero_le_one
    have hsplit : ∫⁻ x in Set.Iic a, ENNReal.ofReal (pdf x) =
        ∫⁻ x in Set.Icc 0 c, ENNReal.ofReal (pdf x) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Set.Icc 0 c
      · simp [hx, Set.mem_Iic.mpr (hx.2.trans (min_le_left a 1))]
      · by_cases hxa : x ∈ Set.Iic a
        · have hnot01 : ¬ (0 ≤ x ∧ x ≤ 1) := fun ⟨h0, h1⟩ ↦ hx ⟨h0, le_min hxa h1⟩
          simp [hx, hxa, hsupp x hnot01]
        · simp [hx, hxa]
    rw [hsplit]
    have hint : IntegrableOn pdf (Set.Icc 0 c) :=
      IntegrableOn.of_bound (μ := volume) measure_Icc_lt_top hmeas.aestronglyMeasurable C
        (ae_of_all _ hbound)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc0]

/-- Pushforward of the product of independent uniform distributions on `[0, 1]` under
`(x, y) ↦ |x - y|` has Lebesgue density `unitIntervalDiffPdf`. -/
theorem map_abs_sub_uniformUnitInterval :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))).map
      (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =
    volume.withDensity (fun x ↦ ENNReal.ofReal (unitIntervalDiffPdf x)) := by
  set μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin0 : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  refine map_abs_sub_eq_withDensity_of_Iic measurable_unitIntervalDiffPdf
    unitIntervalDiffPdf_nonneg (fun _ h ↦ unitIntervalDiffPdf_of_not_mem h) (C := 2)
    (fun x ↦ by
      by_cases hx : 0 ≤ x ∧ x ≤ 1
      · rw [unitIntervalDiffPdf_of_mem hx, Real.norm_of_nonneg (by linarith)]; linarith
      · rw [unitIntervalDiffPdf_of_not_mem hx]; norm_num) ?_ ?_
  · intro a ha
    simp_rw [μ₀, Measure.restrict_apply' measurableSet_Icc]
    simpa using setLIntegral_abs_sub_neg 1 measurableSet_Icc ha
  · intro a ha
    set c : ℝ := min a 1
    have hc0 : 0 ≤ c := le_min ha zero_le_one
    have hc1 : c ≤ 1 := min_le_right a 1
    simp_rw [μ₀, Measure.restrict_apply' measurableSet_Icc]
    have hcongr : ∫⁻ x in Set.Icc (0 : ℝ) 1,
        volume (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩
          Set.Icc (0 : ℝ) 1) =
        ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (min 1 (x + c) - max 0 (x - c)) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hset : (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩
          Set.Icc (0 : ℝ) 1) =
          Set.Icc (max 0 (x - c)) (min 1 (x + c)) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
          le_min_iff, max_le_iff]
        constructor
        · rintro ⟨hxy, hy0, hy1⟩
          have hle1 : |x - y| ≤ 1 :=
            abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          rcases abs_sub_le_iff.mp (le_min hxy hle1) with ⟨hA, hB⟩
          exact ⟨⟨hy0, by linarith⟩, ⟨hy1, by linarith⟩⟩
        · rintro ⟨⟨hy0, hxc⟩, ⟨hy1, hyc⟩⟩
          have hlec : |x - y| ≤ c := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          exact ⟨hlec.trans (min_le_left a 1), hy0, hy1⟩
      rw [hset, Real.volume_Icc]
    rw [hcongr]
    have hint : IntegrableOn (fun x : ℝ ↦ min 1 (x + c) - max 0 (x - c)) (Set.Icc 0 1) :=
      (by fun_prop : Continuous (fun x : ℝ ↦ min 1 (x + c) - max 0 (x - c))).integrableOn_Icc
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        0 ≤ min 1 (x + c) - max 0 (x - c) := by
      refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
      rcases hx with ⟨hx0, hx1⟩
      simp only [sub_nonneg, max_le_iff, le_min_iff]
      exact ⟨⟨zero_le_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_min_one_add_sub_max_zero_sub hc0 hc1,
      intervalIntegral_unitIntervalDiffPdf_eq hc0 hc1]

/-- Probability density function of `|X - Y|` for independent uniform random variables `X` on
`[0, 1 / 2]` and `Y` on `[1 / 2, 1]`, given by `4 * x` on `[0, 1 / 2]`, `4 - 4 * x` on
`(1 / 2, 1]`, and `0` elsewhere. -/
def halfIntervalDiffPdf (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 / 2 then 4 * x
  else if 1 / 2 < x ∧ x ≤ 1 then 4 - 4 * x
  else 0

theorem halfIntervalDiffPdf_def (x : ℝ) :
    halfIntervalDiffPdf x =
      if 0 ≤ x ∧ x ≤ 1 / 2 then 4 * x
      else if 1 / 2 < x ∧ x ≤ 1 then 4 - 4 * x
      else 0 := by rfl

/-- Evaluation of `halfIntervalDiffPdf` on `[0, 1 / 2]`. -/
theorem halfIntervalDiffPdf_of_mem_left {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1 / 2) :
    halfIntervalDiffPdf x = 4 * x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `halfIntervalDiffPdf` on `(1 / 2, 1]`. -/
theorem halfIntervalDiffPdf_of_mem_right {x : ℝ} (hx : 1 / 2 < x ∧ x ≤ 1) :
    halfIntervalDiffPdf x = 4 - 4 * x := by
  have hnot : ¬ (0 ≤ x ∧ x ≤ 1 / 2) := by intro ⟨_, h1⟩; linarith [hx.1]
  rw [halfIntervalDiffPdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

@[simp]
theorem halfIntervalDiffPdf_of_not_mem {x : ℝ} (hx : ¬ (0 ≤ x ∧ x ≤ 1)) :
    halfIntervalDiffPdf x = 0 := by
  have h1 : ¬ (0 ≤ x ∧ x ≤ 1 / 2) := fun ⟨a, b⟩ ↦ hx ⟨a, by linarith⟩
  have h2 : ¬ (1 / 2 < x ∧ x ≤ 1) := fun ⟨a, b⟩ ↦ hx ⟨by linarith, b⟩
  rw [halfIntervalDiffPdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

/-- Nonnegativity of `halfIntervalDiffPdf` on `ℝ`. -/
@[simp]
theorem halfIntervalDiffPdf_nonneg (x : ℝ) : 0 ≤ halfIntervalDiffPdf x := by
  by_cases h1 : 0 ≤ x ∧ x ≤ 1 / 2
  · rw [halfIntervalDiffPdf_of_mem_left h1]; linarith
  · by_cases h2 : 1 / 2 < x ∧ x ≤ 1
    · rw [halfIntervalDiffPdf_of_mem_right h2]; linarith
    · have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := fun ⟨ha, hb⟩ ↦
        (le_or_gt x (1 / 2)).elim (fun hle ↦ h1 ⟨ha, hle⟩) (fun hgt ↦ h2 ⟨hgt, hb⟩)
      rw [halfIntervalDiffPdf_of_not_mem hnot]

/-- Borel measurability of `halfIntervalDiffPdf`. -/
@[fun_prop]
theorem measurable_halfIntervalDiffPdf : Measurable halfIntervalDiffPdf := by
  refine Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) (by fun_prop) measurable_const

private lemma norm_halfIntervalDiffPdf_le (x : ℝ) : ‖halfIntervalDiffPdf x‖ ≤ 4 := by
  by_cases h1 : 0 ≤ x ∧ x ≤ 1 / 2
  · rw [halfIntervalDiffPdf_of_mem_left h1, Real.norm_of_nonneg (by linarith)]; linarith
  · by_cases h2 : 1 / 2 < x ∧ x ≤ 1
    · rw [halfIntervalDiffPdf_of_mem_right h2, Real.norm_of_nonneg (by linarith)]; linarith
    · have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := fun ⟨ha, hb⟩ ↦
        (le_or_gt x (1 / 2)).elim (fun hle ↦ h1 ⟨ha, hle⟩) (fun hgt ↦ h2 ⟨hgt, hb⟩)
      rw [halfIntervalDiffPdf_of_not_mem hnot]; norm_num

private lemma intervalIntegral_halfIntervalDiffPdf_of_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..c, halfIntervalDiffPdf x = 2 * c ^ 2 := by
  have hcongr : Set.EqOn halfIntervalDiffPdf (fun x : ℝ ↦ 4 * x + 0) (Set.uIcc 0 c) := by
    intro x hx; rw [Set.uIcc_of_le hc0] at hx
    dsimp only; rw [add_zero]; exact halfIntervalDiffPdf_of_mem_left ⟨hx.1, hx.2.trans hc1⟩
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_linear_eq (by norm_num)]; ring

private lemma intervalIntegral_halfIntervalDiffPdf_of_gt {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..c, halfIntervalDiffPdf x = 1 - 2 * (1 - c) ^ 2 := by
  have hint_on : IntegrableOn halfIntervalDiffPdf (Set.uIcc 0 c) volume := by
    rw [Set.uIcc_of_le (by linarith)]
    exact IntegrableOn.of_bound (μ := volume) measure_Icc_lt_top
      measurable_halfIntervalDiffPdf.aestronglyMeasurable 4
      (ae_of_all _ norm_halfIntervalDiffPdf_le)
  have hint : IntervalIntegrable halfIntervalDiffPdf volume 0 c := hint_on.intervalIntegrable
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc 0 c := Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, hc0⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := 1 / 2) (hint.mono_set (Set.uIcc_subset_uIcc_left hmem))
    (hint.mono_set (Set.uIcc_subset_uIcc_right hmem)),
    intervalIntegral_halfIntervalDiffPdf_of_le (by norm_num) le_rfl]
  have hcongr : Set.EqOn halfIntervalDiffPdf (fun x : ℝ ↦ (-4) * x + 4) (Set.Ioc (1 / 2) c) := by
    intro x hx; dsimp only; rw [halfIntervalDiffPdf_of_mem_right ⟨hx.1, hx.2.trans hc1⟩]; ring
  have h2 : ∫ x in (1 / 2 : ℝ)..c, halfIntervalDiffPdf x =
      ∫ x in (1 / 2 : ℝ)..c, ((-4 : ℝ) * x + 4) := by
    rw [intervalIntegral.integral_of_le hc0, intervalIntegral.integral_of_le hc0]
    exact setIntegral_congr_fun measurableSet_Ioc hcongr
  rw [h2, intervalIntegral_linear_eq (by norm_num)]; ring

/-- Total integral of `halfIntervalDiffPdf` over `ℝ` equals `1`. -/
theorem integral_halfIntervalDiffPdf : ∫ x, halfIntervalDiffPdf x ∂volume = 1 := by
  have h_ind : halfIntervalDiffPdf = (Set.Icc (0 : ℝ) 1).indicator halfIntervalDiffPdf := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx]
    · simp [hx, halfIntervalDiffPdf_of_not_mem (by simpa [Set.mem_Icc] using hx)]
  rw [h_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_halfIntervalDiffPdf_of_gt (by norm_num) le_rfl]
  norm_num

/-- Pushforward of the product of independent uniform distributions on `[0, 1 / 2]` and
`[1 / 2, 1]` under `(x, y) ↦ |x - y|` has Lebesgue density `halfIntervalDiffPdf`. -/
theorem map_abs_sub_uniformHalfIntervals :
    (((2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))).prod
        ((2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1))).map
      (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =
    volume.withDensity (fun x ↦ ENNReal.ofReal (halfIntervalDiffPdf x)) := by
  set μ₁ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))
  set μ₂ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)
  have hfin1 : IsFiniteMeasure μ₁ :=
    ⟨by simp only [μ₁, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
        exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hfin2 : IsFiniteMeasure μ₂ :=
    ⟨by simp only [μ₂, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
        exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  refine map_abs_sub_eq_withDensity_of_Iic measurable_halfIntervalDiffPdf
    halfIntervalDiffPdf_nonneg (fun _ h ↦ halfIntervalDiffPdf_of_not_mem h) (C := 4)
    norm_halfIntervalDiffPdf_le ?_ ?_
  · intro a ha
    simp only [μ₁, μ₂, smul_apply, lintegral_smul_measure,
      Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]
    rw [setLIntegral_abs_sub_neg 2 measurableSet_Icc ha, mul_zero]
  · intro a ha
    set c : ℝ := min a 1
    have hc0 : 0 ≤ c := le_min ha zero_le_one
    have hc1 : c ≤ 1 := min_le_right a 1
    simp only [μ₁, μ₂, smul_apply, lintegral_smul_measure,
      Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]
    have hset_fn : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩ Set.Icc (1 / 2 : ℝ) 1) =
          Set.Icc (1 / 2 : ℝ) (min 1 (x + c)) := by
      intro x hx
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      constructor
      · rintro ⟨hxy, hy0, hy1⟩
        have hle1 : |x - y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rcases abs_sub_le_iff.mp (le_min hxy hle1) with ⟨_, hB⟩
        exact ⟨hy0, hy1, by linarith⟩
      · rintro ⟨hy0, hy1, hyc⟩
        have hxy_eq : |x - y| = y - x := by
          rw [abs_of_nonpos (by linarith [hx.2, hy0]), neg_sub]
        have hlec : |x - y| ≤ c := by linarith
        exact ⟨hlec.trans (min_le_left a 1), hy0, hy1⟩
    have hlhs : ∫⁻ x in Set.Icc (0 : ℝ) (1 / 2),
        (2 : ℝ≥0∞) * volume (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩
          Set.Icc (1 / 2 : ℝ) 1) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..(1 / 2), 2 * max 0 (min 1 (x + c) - 1 / 2)) := by
      have hcongr : ∫⁻ x in Set.Icc (0 : ℝ) (1 / 2),
          (2 : ℝ≥0∞) * volume (Prod.mk x ⁻¹' (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic a ∩
            Set.Icc (1 / 2 : ℝ) 1) =
          ∫⁻ x in Set.Icc (0 : ℝ) (1 / 2),
            ENNReal.ofReal (2 * max 0 (min 1 (x + c) - 1 / 2)) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [hset_fn x hx, Real.volume_Icc,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        rcases le_or_gt (1 / 2 : ℝ) (min 1 (x + c)) with hle | hgt
        · rw [max_eq_right (by linarith)]
        · rw [max_eq_left (by linarith), mul_zero, ENNReal.ofReal_of_nonpos (by linarith),
            ENNReal.ofReal_zero]
      rw [hcongr]
      have hcont : Continuous (fun x : ℝ ↦ 2 * max 0 (min 1 (x + c) - 1 / 2)) := by fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
        (ae_of_all _ fun x ↦ mul_nonneg (by norm_num) (le_max_left 0 _)),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [hlhs, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    have hcont : Continuous (fun x : ℝ ↦ 2 * max 0 (min 1 (x + c) - 1 / 2)) := by fun_prop
    rcases le_or_gt c (1 / 2) with hc_le | hc_gt
    · have hsplit : ∫ x in (0 : ℝ)..(1 / 2), 2 * max 0 (min 1 (x + c) - 1 / 2) = c ^ 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := 1 / 2 - c) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
        have ha' : ∫ x in (0 : ℝ)..(1 / 2 - c), 2 * max 0 (min 1 (x + c) - 1 / 2) = 0 := by
          have hcongr' : Set.EqOn (fun x : ℝ ↦ 2 * max 0 (min 1 (x + c) - 1 / 2))
              (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc (0 : ℝ) (1 / 2 - c)) := fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith [hc_le])] at hx; dsimp only
            rw [min_eq_right (by linarith [hx.2, hc_le]),
              max_eq_left (by linarith [hx.2]), mul_zero]
          rw [intervalIntegral.integral_congr hcongr', intervalIntegral.integral_zero]
        have hb' : ∫ x in (1 / 2 - c)..(1 / 2), 2 * max 0 (min 1 (x + c) - 1 / 2) = c ^ 2 := by
          have hcongr' : Set.EqOn (fun x : ℝ ↦ 2 * max 0 (min 1 (x + c) - 1 / 2))
              (fun x : ℝ ↦ 2 * x + (2 * c - 1))
              (Set.uIcc (1 / 2 - c) (1 / 2 : ℝ)) := fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith [hc0])] at hx; dsimp only
            rw [min_eq_right (by linarith [hx.2, hc_le]), max_eq_right (by linarith [hx.1])]; ring
          rw [intervalIntegral.integral_congr hcongr', intervalIntegral_linear_eq (by norm_num)]
          ring
        rw [ha', hb', zero_add]
      rw [hsplit, intervalIntegral_halfIntervalDiffPdf_of_le hc0 hc_le]
    · have hsplit : ∫ x in (0 : ℝ)..(1 / 2), 2 * max 0 (min 1 (x + c) - 1 / 2) =
          (1 - 2 * (1 - c) ^ 2) / 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := 1 - c) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
        have ha' : ∫ x in (0 : ℝ)..(1 - c), 2 * max 0 (min 1 (x + c) - 1 / 2) = c - c ^ 2 := by
          have hcongr' : Set.EqOn (fun x : ℝ ↦ 2 * max 0 (min 1 (x + c) - 1 / 2))
              (fun x : ℝ ↦ 2 * x + (2 * c - 1)) (Set.uIcc (0 : ℝ) (1 - c)) := fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith [hc1])] at hx; dsimp only
            rw [min_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hx.1, hc_gt])]; ring
          rw [intervalIntegral.integral_congr hcongr', intervalIntegral_linear_eq (by norm_num)]
          ring
        have hb' : ∫ x in (1 - c)..(1 / 2), 2 * max 0 (min 1 (x + c) - 1 / 2) = c - 1 / 2 := by
          have hcongr' : Set.EqOn (fun x : ℝ ↦ 2 * max 0 (min 1 (x + c) - 1 / 2))
              (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIcc (1 - c) (1 / 2 : ℝ)) := fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith [hc_gt])] at hx; dsimp only
            rw [min_eq_left (by linarith [hx.1]), max_eq_right (by norm_num)]; norm_num
          rw [intervalIntegral.integral_congr hcongr',
            intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [ha', hb']; ring
      rw [hsplit, intervalIntegral_halfIntervalDiffPdf_of_gt hc_gt.le hc1]
      congr 1; ring

/-! ### 2. Three-Dimensional Half-Cube and Unit-Cube Distance CDFs -/

/-- Cumulative distribution function for the Euclidean distance between two independent uniform
points in the adjacent half-cubes `[0, 1 / 2] × [0, 1]^2` and `[1 / 2, 1] × [0, 1]^2`,
expressed as a three-dimensional ball integral over relative coordinate differences. -/
def halfCubeDistanceCdf (r : ℝ) : ℝ :=
  ∫ x in {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r},
    unitIntervalDiffPdf (x 0) * unitIntervalDiffPdf (x 1) * halfIntervalDiffPdf (x 2) ∂volume

theorem halfCubeDistanceCdf_def (r : ℝ) :
    halfCubeDistanceCdf r =
      ∫ x in {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r},
        unitIntervalDiffPdf (x 0) * unitIntervalDiffPdf (x 1) *
          halfIntervalDiffPdf (x 2) ∂volume := by rfl

/-- Vanishing of `halfCubeDistanceCdf` at negative radii. -/
@[simp]
theorem halfCubeDistanceCdf_of_neg {r : ℝ} (hr : r < 0) : halfCubeDistanceCdf r = 0 := by
  have hempty : {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hle; rw [Set.mem_ofPred_eq] at hle
    linarith [Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)]
  rw [halfCubeDistanceCdf_def, hempty, setIntegral_empty]

/-- Cumulative distribution function for the Euclidean distance between two independent uniform
points in the unit cube `[0, 1]^3`, expressed as a three-dimensional ball integral over relative
coordinate differences. -/
def unitCubeDistanceCdf (r : ℝ) : ℝ :=
  ∫ x in {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r},
    unitIntervalDiffPdf (x 0) * unitIntervalDiffPdf (x 1) * unitIntervalDiffPdf (x 2) ∂volume

theorem unitCubeDistanceCdf_def (r : ℝ) :
    unitCubeDistanceCdf r =
      ∫ x in {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r},
        unitIntervalDiffPdf (x 0) * unitIntervalDiffPdf (x 1) *
          unitIntervalDiffPdf (x 2) ∂volume := by rfl

/-- Vanishing of `unitCubeDistanceCdf` at negative radii. -/
@[simp]
theorem unitCubeDistanceCdf_of_neg {r : ℝ} (hr : r < 0) : unitCubeDistanceCdf r = 0 := by
  have hempty : {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hle; rw [Set.mem_ofPred_eq] at hle
    linarith [Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)]
  rw [unitCubeDistanceCdf_def, hempty, setIntegral_empty]

private def equivFin3Prod : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun z := (z 0, (z 1, z 2))
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, ⟨b, c⟩⟩; rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

private lemma volume_preserving_equivFin3Prod :
    MeasurePreserving equivFin3Prod volume volume := by
  have he1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume volume := volume_preserving_piFinSuccAbove _ 0
  have he2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0)
      volume volume := volume_preserving_piFinSuccAbove _ 0
  have he3 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have h23 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
      volume volume :=
    (MeasurePreserving.id (μ := volume)).prod he3
  have h123 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))
      volume volume :=
    (MeasurePreserving.id (μ := volume)).prod (he2.trans h23)
  exact he1.trans h123

private def equivEuclidSplit : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (equivFin3Prod.trans MeasurableEquiv.prodComm)

private lemma volume_preserving_equivEuclidSplit :
    MeasurePreserving equivEuclidSplit volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).trans
    (volume_preserving_equivFin3Prod.trans
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)))

private lemma map_restrict_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {t : Set β} (ht : MeasurableSet t) :
    (μ.restrict (e ⁻¹' t)).map e = ν.restrict t := by
  ext u hu
  rw [Measure.map_apply e.measurable hu, Measure.restrict_apply (e.measurable hu),
    Measure.restrict_apply hu, ← Set.preimage_inter,
    ← Measure.map_apply e.measurable (hu.inter ht), he.map_eq]

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {g : β → ℝ≥0∞} :
    (μ.withDensity (fun x ↦ g (e x))).map e = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    ← he.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ s <;> simp [hx]

private lemma restrict_euclidBox_eq_map (s₀ s₁ s₂ : Set ℝ)
    (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    volume.restrict {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ s₀ ∧ x 1 ∈ s₁ ∧ x 2 ∈ s₂} =
      (((volume.restrict s₁).prod (volume.restrict s₂)).prod
        (volume.restrict s₀)).map equivEuclidSplit.symm := by
  have hpre : equivEuclidSplit.symm ⁻¹'
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ s₀ ∧ x 1 ∈ s₁ ∧ x 2 ∈ s₂} =
      (s₁ ×ˢ s₂) ×ˢ s₀ := by
    ext ⟨⟨a, b⟩, c⟩
    have h0 : equivEuclidSplit.symm ((a, b), c) 0 = c := rfl
    have h1 : equivEuclidSplit.symm ((a, b), c) 1 = a := rfl
    have h2 : equivEuclidSplit.symm ((a, b), c) 2 = b := rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, h0, h1, h2]
    tauto
  have hcoord : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  have hbox : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ s₀ ∧ x 1 ∈ s₁ ∧ x 2 ∈ s₂} :=
    (hs₀.preimage (hcoord 0).measurable).inter
      ((hs₁.preimage (hcoord 1).measurable).inter (hs₂.preimage (hcoord 2).measurable))
  rw [← map_restrict_equiv equivEuclidSplit.symm volume_preserving_equivEuclidSplit.symm hbox,
    hpre, Measure.volume_eq_prod, Measure.volume_eq_prod,
    Measure.prod_restrict, Measure.prod_restrict]

private def equivSwapMiddle (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl α).prodCongr
      ((MeasurableEquiv.prodAssoc.symm).trans
        (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl δ)).trans
          MeasurableEquiv.prodAssoc))).trans
      MeasurableEquiv.prodAssoc.symm)

private lemma measurePreserving_equivSwapMiddle {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (equivSwapMiddle α β γ δ)
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  refine (measurePreserving_prodAssoc μa μb (μc.prod μd)).trans ?_
  refine ((MeasurePreserving.id (μ := μa)).prod ?_).trans
    (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  refine (measurePreserving_prodAssoc μb μc μd).symm.trans ?_
  refine (Measure.measurePreserving_swap.prod (MeasurePreserving.id (μ := μd))).trans ?_
  exact measurePreserving_prodAssoc μc μb μd

private lemma map_coordAbsSub_prod_real
    {μ₀ ν₀ μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀]
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    {f₀ f₁ f₂ : ℝ → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hmap₀ : (μ₀.prod ν₀).map (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hmap₁ : (μ₁.prod ν₁).map (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hmap₂ : (μ₂.prod ν₂).map (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)))
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hP₁ : P₁ = ((μ₁.prod μ₂).prod μ₀).map equivEuclidSplit.symm)
    (hP₂ : P₂ = ((ν₁.prod ν₂).prod ν₀).map equivEuclidSplit.symm)
    (r : ℝ) :
    ((P₁.prod P₂) {p | dist p.1 p.2 ≤ r}).toReal =
      ∫ x in {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r},
        f₁ (x 0) * f₂ (x 1) * f₀ (x 2) ∂volume := by
  let diff : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
  have hdiff_meas : Measurable diff := by fun_prop
  have hcoord : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  let Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ :=
    fun p ↦ equivFin3Prod.symm (diff (p.1 1, p.2 1), (diff (p.1 2, p.2 2), diff (p.1 0, p.2 0)))
  have hΦ_meas : Measurable Φ :=
    equivFin3Prod.symm.measurable.comp
      ((hdiff_meas.comp ((hcoord 1).comp continuous_fst |>.prodMk
        ((hcoord 1).comp continuous_snd)).measurable).prodMk
      ((hdiff_meas.comp ((hcoord 2).comp continuous_fst |>.prodMk
        ((hcoord 2).comp continuous_snd)).measurable).prodMk
       (hdiff_meas.comp ((hcoord 0).comp continuous_fst |>.prodMk
        ((hcoord 0).comp continuous_snd)).measurable)))
  let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r}
  have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hpre : {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | dist p.1 p.2 ≤ r} =
      Φ ⁻¹' S := by
    ext ⟨u, v⟩
    change dist u v ≤ r ↔ √(|u 1 - v 1| ^ 2 + |u 2 - v 2| ^ 2 + |u 0 - v 0| ^ 2) ≤ r
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
    ring_nf
  have hpush : (P₁.prod P₂).map Φ =
      volume.withDensity
        (fun x : Fin 3 → ℝ ↦ ENNReal.ofReal (f₁ (x 0) * f₂ (x 1) * f₀ (x 2))) := by
    rw [hP₁, hP₂, Measure.map_prod_map ((μ₁.prod μ₂).prod μ₀) ((ν₁.prod ν₂).prod ν₀)
      equivEuclidSplit.symm.measurable equivEuclidSplit.symm.measurable,
      Measure.map_map hΦ_meas
      (equivEuclidSplit.symm.measurable.prodMap equivEuclidSplit.symm.measurable)]
    let eR := (equivSwapMiddle (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ).trans
      (((equivSwapMiddle ℝ ℝ ℝ ℝ).prodCongr (MeasurableEquiv.refl (ℝ × ℝ))).trans
        (MeasurableEquiv.prodAssoc))
    have heR : MeasurePreserving eR
        (((μ₁.prod μ₂).prod μ₀).prod ((ν₁.prod ν₂).prod ν₀))
        ((μ₁.prod ν₁).prod ((μ₂.prod ν₂).prod (μ₀.prod ν₀))) :=
      (measurePreserving_equivSwapMiddle (μ₁.prod μ₂) μ₀ (ν₁.prod ν₂) ν₀).trans
        (((measurePreserving_equivSwapMiddle μ₁ μ₂ ν₁ ν₂).prod
          (MeasurePreserving.id (μ := μ₀.prod ν₀))).trans
          (measurePreserving_prodAssoc (μ₁.prod ν₁) (μ₂.prod ν₂) (μ₀.prod ν₀)))
    have hcomp_eq : (Φ ∘ Prod.map equivEuclidSplit.symm equivEuclidSplit.symm) =
        (equivFin3Prod.symm ∘ Prod.map diff (Prod.map diff diff)) ∘ eR := by
      ext ⟨⟨⟨a₁, b₁⟩, c₁⟩, ⟨⟨a₂, b₂⟩, c₂⟩⟩; rfl
    have hm₀ : Measurable (fun x ↦ ENNReal.ofReal (f₀ x)) :=
      ENNReal.measurable_ofReal.comp hf₀_meas
    have hm₁ : Measurable (fun x ↦ ENNReal.ofReal (f₁ x)) :=
      ENNReal.measurable_ofReal.comp hf₁_meas
    have hm₂ : Measurable (fun x ↦ ENNReal.ofReal (f₂ x)) :=
      ENNReal.measurable_ofReal.comp hf₂_meas
    have hm₂₀ :
        Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f₂ p.1) * ENNReal.ofReal (f₀ p.2)) :=
      (hm₂.comp measurable_fst).mul (hm₀.comp measurable_snd)
    rw [hcomp_eq, ← Measure.map_map
      (equivFin3Prod.symm.measurable.comp (hdiff_meas.prodMap (hdiff_meas.prodMap hdiff_meas)))
      eR.measurable, heR.map_eq, ← Measure.map_map equivFin3Prod.symm.measurable
      (hdiff_meas.prodMap (hdiff_meas.prodMap hdiff_meas)),
      ← Measure.map_prod_map (μ₁.prod ν₁) ((μ₂.prod ν₂).prod (μ₀.prod ν₀))
        hdiff_meas (hdiff_meas.prodMap hdiff_meas),
      ← Measure.map_prod_map (μ₂.prod ν₂) (μ₀.prod ν₀) hdiff_meas hdiff_meas,
      hmap₁, hmap₂, hmap₀, prod_withDensity hm₂ hm₀, prod_withDensity hm₁ hm₂₀,
      ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
    have hdens :
        (fun t : ℝ × (ℝ × ℝ) ↦
          ENNReal.ofReal (f₁ t.1) * (ENNReal.ofReal (f₂ t.2.1) * ENNReal.ofReal (f₀ t.2.2))) =
        fun t : ℝ × (ℝ × ℝ) ↦
          ENNReal.ofReal (f₁ (equivFin3Prod.symm t 0) * f₂ (equivFin3Prod.symm t 1) *
            f₀ (equivFin3Prod.symm t 2)) := by
      ext ⟨a, b, c⟩
      have h0 : equivFin3Prod.symm (a, b, c) 0 = a := rfl
      have h1 : equivFin3Prod.symm (a, b, c) 1 = b := rfl
      have h2 : equivFin3Prod.symm (a, b, c) 2 = c := rfl
      dsimp only
      rw [h0, h1, h2, ← ENNReal.ofReal_mul (hf₂_nn b), ← ENNReal.ofReal_mul (hf₁_nn a), mul_assoc]
    rw [hdens]
    exact map_withDensity_equiv (μ := volume) (ν := volume)
      (g := fun x : Fin 3 → ℝ ↦ ENNReal.ofReal (f₁ (x 0) * f₂ (x 1) * f₀ (x 2)))
      equivFin3Prod.symm volume_preserving_equivFin3Prod.symm
  have hmeas_eq : (P₁.prod P₂) {p | dist p.1 p.2 ≤ r} =
      ∫⁻ x in S, ENNReal.ofReal (f₁ (x 0) * f₂ (x 1) * f₀ (x 2)) := by
    rw [hpre, ← Measure.map_apply hΦ_meas hS_meas, hpush, withDensity_apply _ hS_meas]
  have hfinP₁ : IsFiniteMeasure P₁ := by rw [hP₁]; infer_instance
  have hfinP₂ : IsFiniteMeasure P₂ := by rw [hP₂]; infer_instance
  have hlt_top : (∫⁻ x in S, ENNReal.ofReal (f₁ (x 0) * f₂ (x 1) * f₀ (x 2))) < ⊤ := by
    rw [← hmeas_eq]; exact measure_lt_top (P₁.prod P₂) _
  have hint : IntegrableOn (fun x : Fin 3 → ℝ ↦ f₁ (x 0) * f₂ (x 1) * f₀ (x 2)) S := by
    refine ⟨(by fun_prop : Measurable (fun x : Fin 3 → ℝ ↦
      f₁ (x 0) * f₂ (x 1) * f₀ (x 2))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_eq : (fun x : Fin 3 → ℝ ↦ ‖f₁ (x 0) * f₂ (x 1) * f₀ (x 2)‖ₑ) =
        fun x : Fin 3 → ℝ ↦ ENNReal.ofReal (f₁ (x 0) * f₂ (x 1) * f₀ (x 2)) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (hf₁_nn _) (hf₂_nn _)) (hf₀_nn _))]
    rw [h_eq]; exact hlt_top
  have hnn : ∀ᵐ x ∂(volume.restrict S), 0 ≤ f₁ (x 0) * f₂ (x 1) * f₀ (x 2) :=
    ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg (hf₁_nn _) (hf₂_nn _)) (hf₀_nn _)
  rw [hmeas_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (hf₁_nn _) (hf₂_nn _)) (hf₀_nn _))]

/-- Probability identity for `halfCubeDistanceCdf`: for independent uniform points `p.1` in
`[0, 1 / 2] × [0, 1]^2` and `p.2` in `[1 / 2, 1] × [0, 1]^2`, `halfCubeDistanceCdf r` equals
the probability of `dist p.1 p.2 ≤ r`. -/
theorem halfCubeDistanceCdf_eq_measureReal (r : ℝ) :
    halfCubeDistanceCdf r =
      (((2 : ℝ≥0∞) • volume.restrict
          {x : EuclideanSpace ℝ (Fin 3) |
            x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
            x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            x 2 ∈ Set.Icc (0 : ℝ) 1}).prod
        ((2 : ℝ≥0∞) • volume.restrict
          {y : EuclideanSpace ℝ (Fin 3) |
            y 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
            y 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            y 2 ∈ Set.Icc (0 : ℝ) 1})
        {p | dist p.1 p.2 ≤ r}).toReal := by
  set μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  set μ0h : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))
  set μh1 : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)
  have hfin01 : IsFiniteMeasure μ01 := ⟨by simp [μ01, Real.volume_Icc]⟩
  have hfin0h : IsFiniteMeasure μ0h :=
    ⟨by simp only [μ0h, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
        exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hfinh1 : IsFiniteMeasure μh1 :=
    ⟨by simp only [μh1, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
        exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hP₁ : (2 : ℝ≥0∞) • volume.restrict {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧ x 2 ∈ Set.Icc (0 : ℝ) 1} =
      ((μ01.prod μ01).prod μ0h).map equivEuclidSplit.symm := by
    rw [restrict_euclidBox_eq_map _ _ _ measurableSet_Icc measurableSet_Icc measurableSet_Icc,
      ← Measure.map_smul _ equivEuclidSplit.symm.measurable.aemeasurable,
      ← Measure.prod_smul_right]
  have hP₂ : (2 : ℝ≥0∞) • volume.restrict {y : EuclideanSpace ℝ (Fin 3) |
        y 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1 ∧ y 2 ∈ Set.Icc (0 : ℝ) 1} =
      ((μ01.prod μ01).prod μh1).map equivEuclidSplit.symm := by
    rw [restrict_euclidBox_eq_map _ _ _ measurableSet_Icc measurableSet_Icc measurableSet_Icc,
      ← Measure.map_smul _ equivEuclidSplit.symm.measurable.aemeasurable,
      ← Measure.prod_smul_right]
  exact (map_coordAbsSub_prod_real
    halfIntervalDiffPdf_nonneg unitIntervalDiffPdf_nonneg unitIntervalDiffPdf_nonneg
    measurable_halfIntervalDiffPdf measurable_unitIntervalDiffPdf measurable_unitIntervalDiffPdf
    map_abs_sub_uniformHalfIntervals map_abs_sub_uniformUnitInterval
    map_abs_sub_uniformUnitInterval hP₁ hP₂ r).symm

/-- Probability identity for `unitCubeDistanceCdf`: for independent uniform points `p.1, p.2` in
`[0, 1]^3`, `unitCubeDistanceCdf r` equals the probability of `dist p.1 p.2 ≤ r`. -/
theorem unitCubeDistanceCdf_eq_measureReal (r : ℝ) :
    unitCubeDistanceCdf r =
      ((volume.restrict
          {x : EuclideanSpace ℝ (Fin 3) |
            x 0 ∈ Set.Icc (0 : ℝ) 1 ∧
            x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            x 2 ∈ Set.Icc (0 : ℝ) 1}).prod
        (volume.restrict
          {y : EuclideanSpace ℝ (Fin 3) |
            y 0 ∈ Set.Icc (0 : ℝ) 1 ∧
            y 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            y 2 ∈ Set.Icc (0 : ℝ) 1})
        {p | dist p.1 p.2 ≤ r}).toReal := by
  set μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin01 : IsFiniteMeasure μ01 := ⟨by simp [μ01, Real.volume_Icc]⟩
  have hP₁ : volume.restrict {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧ x 2 ∈ Set.Icc (0 : ℝ) 1} =
      ((μ01.prod μ01).prod μ01).map equivEuclidSplit.symm :=
    restrict_euclidBox_eq_map _ _ _ measurableSet_Icc measurableSet_Icc measurableSet_Icc
  exact (map_coordAbsSub_prod_real
    unitIntervalDiffPdf_nonneg unitIntervalDiffPdf_nonneg unitIntervalDiffPdf_nonneg
    measurable_unitIntervalDiffPdf measurable_unitIntervalDiffPdf measurable_unitIntervalDiffPdf
    map_abs_sub_uniformUnitInterval map_abs_sub_uniformUnitInterval
    map_abs_sub_uniformUnitInterval hP₁ hP₁ r).symm

end MeasureTheory

end
