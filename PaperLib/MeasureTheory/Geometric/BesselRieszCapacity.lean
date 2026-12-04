module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Bessel–Riesz Kernels, Potential Energy, and Capacity on Metric Spaces

Potential theory on metric spaces associates to each exponent `β : ℝ` a radial kernel
`besselRieszKernel β`, a mutual energy functional `besselRieszEnergy β μ` on measures, and a
Choquet-type capacity `besselRieszCapacity β E` defined as the reciprocal of the minimal energy
among probability measures supported on `E` (Landkof, *Foundations of Modern Potential Theory*,
1972, p. 78; Mörters and Peres, *Brownian Motion*, 2010, Chapter 4; Falconer, *Fractal Geometry*,
1990). The radial kernel unifies the Riesz power regime `r ^ (-β)` (`β > 0`), the logarithmic
regime `log (e / min r 1)` (`β = 0`), and the bounded constant regime `1` (`β < 0`).

This module develops the radial Bessel–Riesz kernel, energy, and capacity under standard Lean
axioms on universe-polymorphic pseudometric and metric spaces:

1. **Radial Bessel–Riesz kernel** (`MeasureTheory.besselRieszKernelReal`,
   `MeasureTheory.besselRieszKernel`): positivity, monotonicity, continuity on `[0, ∞)`, Borel
   measurability, and joint continuity and lower semicontinuity of
   `(x, y) ↦ besselRieszKernel β (dist x y)`.
2. **Bessel–Riesz energy and capacity** (`MeasureTheory.besselRieszEnergy`,
   `MeasureTheory.besselRieszCapacity`): monotonicity, probability-measure lower bounds,
   near-minimizing probability measures, positivity characterization, countable union positivity
   transfer, and lower-Lipschitz pushforward comparison.
3. **Frostman measures and Hausdorff dimension**
   (`MeasureTheory.IsFrostmanMeasure.besselRieszEnergy_lt_top`,
   `MeasureTheory.ofReal_le_dimH_of_besselRieszCapacity_pos`): finiteness of `α`-energy for every
   `κ`-Frostman probability measure when `α < κ`, and the lower bound
   `ENNReal.ofReal β ≤ dimH E` whenever `0 ≤ β` and `0 < besselRieszCapacity β E`.
4. **Truncated Riesz kernel integrals**
   (`MeasureTheory.lintegral_max_dist_rpow_le_besselRieszKernelReal`,
   `MeasureTheory.integral_max_dist_rpow_le_besselRieszKernelReal`): uniform bounds on
   `∬ (max (dist u v) r) ^ (-θ) dμ dμ` in terms of `besselRieszKernelReal (θ - κ) r` across all
   three regimes `θ > κ`, `θ = κ`, and `θ < κ`.
5. **Weak lower semicontinuity and concrete benchmarks**
   (`MeasureTheory.besselRieszEnergy_le_liminf_of_tendsto`,
   `MeasureTheory.besselRieszCapacity_singleton_eq_zero`,
   `MeasureTheory.besselRieszCapacity_Icc_zero_one_pos`): sequential weak lower semicontinuity of
   `besselRieszEnergy` for probability measures, vanishing capacity of singletons for `β ≥ 0`
   (contrasted with unit capacity for `β < 0`), and positive `(1/2)`-capacity of `[0, 1] ⊆ ℝ`.

## Main declarations

- `MeasureTheory.besselRieszKernelReal`, `MeasureTheory.besselRieszKernel`: real-valued and
  `ℝ≥0∞`-valued radial Bessel–Riesz kernels across `β > 0`, `β = 0`, and `β < 0`.
- `MeasureTheory.measurable_besselRieszKernel`, `MeasureTheory.antitoneOn_besselRieszKernel`,
  `MeasureTheory.continuousOn_besselRieszKernel`,
  `MeasureTheory.lowerSemicontinuous_besselRieszKernel_dist`: regularity and monotonicity of the
  radial and metric Bessel–Riesz kernels.
- `MeasureTheory.besselRieszEnergy`, `MeasureTheory.besselRieszCapacity`: mutual `β`-energy of a
  measure and `β`-capacity of a subset.
- `MeasureTheory.besselRieszCapacity_mono`, `MeasureTheory.besselRieszCapacity_pos_iff`,
  `MeasureTheory.exists_isProbabilityMeasure_besselRieszEnergy_lt`,
  `MeasureTheory.exists_isProbabilityMeasure_besselRieszEnergy_le_two_div`,
  `MeasureTheory.exists_besselRieszCapacity_pos_of_iUnion`: variational and countable-cover
  properties of Bessel–Riesz capacity.
- `MeasureTheory.besselRieszEnergy_map_eq`,
  `MeasureTheory.mul_besselRieszCapacity_le_besselRieszCapacity_image_of_pos`,
  `MeasureTheory.besselRieszCapacity_le_mul_besselRieszCapacity_image`: pushforward energy and
  lower-Lipschitz image capacity inequalities.
- `MeasureTheory.IsFrostmanMeasure.besselRieszEnergy_lt_top`,
  `MeasureTheory.IsFrostmanMeasure.besselRieszCapacity_pos`,
  `MeasureTheory.ofReal_le_dimH_of_besselRieszCapacity_pos`: Frostman energy finiteness and the
  energy-capacity lower bound on Hausdorff dimension.
- `MeasureTheory.lintegral_max_dist_rpow_le_besselRieszKernelReal`,
  `MeasureTheory.integral_max_dist_rpow_le_besselRieszKernelReal`: truncated Riesz kernel double
  integral bounds under Frostman ball growth.
- `MeasureTheory.besselRieszEnergy_le_liminf_of_tendsto`: weak lower semicontinuity of
  `besselRieszEnergy` along weakly convergent sequences of probability measures.
- `MeasureTheory.besselRieszCapacity_singleton_eq_zero`,
  `MeasureTheory.besselRieszCapacity_singleton_of_neg`,
  `MeasureTheory.besselRieszCapacity_Icc_zero_one_pos`: singleton vanishing/non-vanishing
  sharpness and unit-interval positivity benchmarks.

## Source correspondence

- `\label{sec:bessel-riesz-capacity}`:
  `MeasureTheory.besselRieszKernel`, `MeasureTheory.besselRieszEnergy`,
  `MeasureTheory.besselRieszCapacity`
- `\label{def:bessel-riesz-kernel}`:
  `MeasureTheory.besselRieszKernelReal`, `MeasureTheory.besselRieszKernelReal_def`,
  `MeasureTheory.besselRieszKernel`, `MeasureTheory.besselRieszKernel_def`
- `\label{prop:bessel-riesz-kernel-regularity}`:
  `MeasureTheory.besselRieszKernelReal_nonneg`, `MeasureTheory.besselRieszKernelReal_pos`,
  `MeasureTheory.besselRieszKernelReal_antitoneOn`, `MeasureTheory.measurable_besselRieszKernel`,
  `MeasureTheory.antitoneOn_besselRieszKernel`, `MeasureTheory.continuousOn_besselRieszKernel`,
  `MeasureTheory.continuous_besselRieszKernel_dist`,
  `MeasureTheory.lowerSemicontinuous_besselRieszKernel_dist`
- `\label{def:bessel-riesz-energy-capacity}`:
  `MeasureTheory.besselRieszEnergy`, `MeasureTheory.besselRieszEnergy_def`,
  `MeasureTheory.besselRieszCapacity`, `MeasureTheory.besselRieszCapacity_def`
- `\label{thm:bessel-riesz-capacity-variational}`:
  `MeasureTheory.besselRieszCapacity_empty`, `MeasureTheory.besselRieszCapacity_mono`,
  `MeasureTheory.le_besselRieszCapacity_of_isProbabilityMeasure`,
  `MeasureTheory.exists_isProbabilityMeasure_besselRieszEnergy_lt`,
  `MeasureTheory.exists_isProbabilityMeasure_besselRieszEnergy_le_two_div`,
  `MeasureTheory.besselRieszCapacity_pos_iff`,
  `MeasureTheory.exists_besselRieszCapacity_pos_of_iUnion`
- `\label{prop:bessel-riesz-lipschitz}`:
  `MeasureTheory.besselRieszEnergy_map_eq`, `MeasureTheory.besselRieszEnergy_map_le_of_pos`,
  `MeasureTheory.besselRieszEnergy_map_le`,
  `MeasureTheory.mul_besselRieszCapacity_le_besselRieszCapacity_image_of_pos`,
  `MeasureTheory.besselRieszCapacity_le_mul_besselRieszCapacity_image`,
  `MeasureTheory.besselRieszCapacity_image_pos`
- `\label{thm:bessel-riesz-frostman-hausdorff}`:
  `MeasureTheory.IsFrostmanMeasure.besselRieszEnergy_lt_top`,
  `MeasureTheory.IsFrostmanMeasure.besselRieszCapacity_pos`,
  `MeasureTheory.ofReal_le_dimH_of_besselRieszCapacity_pos`
- `\label{thm:bessel-riesz-truncated-integral}`:
  `MeasureTheory.lintegral_max_dist_rpow_le_besselRieszKernelReal`,
  `MeasureTheory.integral_max_dist_rpow_le_besselRieszKernelReal`,
  `MeasureTheory.integral_max_dist_rpow_le_besselRieszKernelReal_Ioo`,
  `MeasureTheory.integral_max_dist_rpow_le_besselRieszKernelReal_Ioo_one`
- `\label{thm:bessel-riesz-weak-lsc}`:
  `MeasureTheory.besselRieszEnergy_le_liminf_of_tendsto`
- `\label{prop:bessel-riesz-benchmarks}`:
  `MeasureTheory.besselRieszCapacity_singleton_eq_zero`,
  `MeasureTheory.besselRieszCapacity_singleton_of_neg`,
  `MeasureTheory.besselRieszCapacity_Icc_zero_one_pos`
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### 1. Radial Bessel–Riesz kernel -/

/-- Real-valued radial Bessel–Riesz kernel of order `β : ℝ` at radius `r : ℝ`: equal to `0` for
`r ≤ 0`, `r ^ (-β)` for `β > 0` and `r > 0`, `log (exp 1 / min r 1)` for `β = 0` and `r > 0`,
and `1` for `β < 0` and `r > 0`. -/
noncomputable def besselRieszKernelReal (β r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if 0 < β then r ^ (-β)
  else if β = 0 then Real.log (Real.exp 1 / min r 1)
  else 1

/-- Definitional unfolding of `MeasureTheory.besselRieszKernelReal`. -/
theorem besselRieszKernelReal_def (β r : ℝ) :
    besselRieszKernelReal β r =
      if r ≤ 0 then 0
      else if 0 < β then r ^ (-β)
      else if β = 0 then Real.log (Real.exp 1 / min r 1)
      else 1 := by
  rfl

@[simp]
theorem besselRieszKernelReal_of_nonpos (β : ℝ) {r : ℝ} (hr : r ≤ 0) :
    besselRieszKernelReal β r = 0 := by
  rw [besselRieszKernelReal_def, ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]

theorem besselRieszKernelReal_zero_right (β : ℝ) :
    besselRieszKernelReal β 0 = 0 :=
  besselRieszKernelReal_of_nonpos β le_rfl

theorem besselRieszKernelReal_of_pos_of_pos {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    besselRieszKernelReal β r = r ^ (-β) := by
  rw [besselRieszKernelReal_def, ite_eq_right_iff.mpr (fun h ↦ (hr.not_ge h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hβ).elim)]

theorem besselRieszKernelReal_of_zero_of_pos {r : ℝ} (hr : 0 < r) :
    besselRieszKernelReal 0 r = Real.log (Real.exp 1 / min r 1) := by
  rw [besselRieszKernelReal_def, ite_eq_right_iff.mpr (fun h ↦ (hr.not_ge h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl 0 h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

theorem besselRieszKernelReal_of_neg_of_pos {β r : ℝ} (hβ : β < 0) (hr : 0 < r) :
    besselRieszKernelReal β r = 1 := by
  rw [besselRieszKernelReal_def, ite_eq_right_iff.mpr (fun h ↦ (hr.not_ge h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_gt hβ h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hβ.ne h).elim)]

private lemma one_le_log_exp_one_div_min {r : ℝ} (hr : 0 < r) :
    1 ≤ Real.log (Real.exp 1 / min r 1) := by
  have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
  have hmin_le : min r 1 ≤ 1 := min_le_right r 1
  have hdiv : Real.exp 1 ≤ Real.exp 1 / min r 1 := by
    simpa using div_le_div_of_nonneg_left (Real.exp_pos 1).le hmin_pos hmin_le
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 / min r 1) := Real.log_le_log (Real.exp_pos 1) hdiv

/-- For every `β : ℝ` and `r > 0`, `besselRieszKernelReal β r` is strictly positive. -/
theorem besselRieszKernelReal_pos {β r : ℝ} (hr : 0 < r) :
    0 < besselRieszKernelReal β r := by
  rcases lt_trichotomy 0 β with hβ | rfl | hβ
  · rw [besselRieszKernelReal_of_pos_of_pos hβ hr]
    exact Real.rpow_pos_of_pos hr (-β)
  · rw [besselRieszKernelReal_of_zero_of_pos hr]
    exact zero_lt_one.trans_le (one_le_log_exp_one_div_min hr)
  · rw [besselRieszKernelReal_of_neg_of_pos hβ hr]
    exact zero_lt_one

/-- `besselRieszKernelReal β r` is nonnegative for all `β, r : ℝ`. -/
theorem besselRieszKernelReal_nonneg (β r : ℝ) :
    0 ≤ besselRieszKernelReal β r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [hr]
  · exact (besselRieszKernelReal_pos hr).le

/-- On `(0, ∞)`, `r ↦ besselRieszKernelReal β r` is antitone for every `β : ℝ`. -/
theorem besselRieszKernelReal_antitoneOn (β : ℝ) :
    AntitoneOn (besselRieszKernelReal β) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases lt_trichotomy 0 β with hβ | rfl | hβ
  · rw [besselRieszKernelReal_of_pos_of_pos hβ hr₁,
      besselRieszKernelReal_of_pos_of_pos hβ hr₂]
    exact Real.rpow_le_rpow_of_nonpos hr₁ hr₁₂ (neg_nonpos.mpr hβ.le)
  · rw [besselRieszKernelReal_of_zero_of_pos hr₁, besselRieszKernelReal_of_zero_of_pos hr₂]
    have hmin₁ : 0 < min r₁ 1 := lt_min hr₁ zero_lt_one
    have hmin₂ : 0 < min r₂ 1 := lt_min hr₂ zero_lt_one
    have hmin_le : min r₁ 1 ≤ min r₂ 1 := min_le_min_right 1 hr₁₂
    have hdiv_pos : 0 < Real.exp 1 / min r₂ 1 := div_pos (Real.exp_pos 1) hmin₂
    exact Real.log_le_log hdiv_pos
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le hmin₁ hmin_le)
  · rw [besselRieszKernelReal_of_neg_of_pos hβ hr₁,
      besselRieszKernelReal_of_neg_of_pos hβ hr₂]

private lemma continuousAt_besselRieszKernelReal {β r : ℝ} (hr : 0 < r) :
    ContinuousAt (besselRieszKernelReal β) r := by
  have h_eq : besselRieszKernelReal β =ᶠ[𝓝 r]
      fun s ↦ if 0 < β then s ^ (-β)
        else if β = 0 then Real.log (Real.exp 1 / min s 1) else 1 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs_pos : 0 < s := hs
    rw [besselRieszKernelReal_def, ite_eq_right_iff.mpr (fun h ↦ (hs_pos.not_ge h).elim)]
  refine ContinuousAt.congr ?_ h_eq.symm
  split_ifs with hβ hβ0
  · exact Real.continuousAt_rpow_const r (-β) (Or.inl hr.ne')
  · have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
    have hcont_min : ContinuousAt (fun s : ℝ ↦ min s 1) r :=
      continuousAt_id.min continuousAt_const
    have hcont_div : ContinuousAt (fun s : ℝ ↦ Real.exp 1 / min s 1) r :=
      continuousAt_const.div hcont_min hmin_pos.ne'
    have hdiv_ne : Real.exp 1 / min r 1 ≠ 0 := (div_pos (Real.exp_pos 1) hmin_pos).ne'
    exact ContinuousAt.comp (g := Real.log) (f := fun s : ℝ ↦ Real.exp 1 / min s 1)
      (Real.continuousAt_log hdiv_ne) hcont_div
  · exact continuousAt_const

/-- Extended-nonnegative-real radial Bessel–Riesz kernel of order `β : ℝ` at radius `r : ℝ`:
equal to `⊤` at `r ≤ 0` when `0 ≤ β`, `1` at `r ≤ 0` when `β < 0`, and
`ENNReal.ofReal (besselRieszKernelReal β r)` for `r > 0`. -/
noncomputable def besselRieszKernel (β r : ℝ) : ℝ≥0∞ :=
  if r ≤ 0 then (if β < 0 then 1 else ⊤)
  else ENNReal.ofReal (besselRieszKernelReal β r)

/-- Definitional unfolding of `MeasureTheory.besselRieszKernel`. -/
theorem besselRieszKernel_def (β r : ℝ) :
    besselRieszKernel β r =
      if r ≤ 0 then (if β < 0 then 1 else ⊤)
      else ENNReal.ofReal (besselRieszKernelReal β r) := by
  rfl

theorem besselRieszKernel_of_pos {β r : ℝ} (hr : 0 < r) :
    besselRieszKernel β r = ENNReal.ofReal (besselRieszKernelReal β r) := by
  rw [besselRieszKernel_def, ite_eq_right_iff.mpr (fun h ↦ (hr.not_ge h).elim)]

theorem besselRieszKernel_zero_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    besselRieszKernel β 0 = ⊤ := by
  rw [besselRieszKernel_def]
  simp [not_lt_of_ge hβ]

theorem besselRieszKernel_zero_of_neg {β : ℝ} (hβ : β < 0) :
    besselRieszKernel β 0 = 1 := by
  rw [besselRieszKernel_def]
  simp [hβ]

/-- When `β < 0`, `besselRieszKernel β r = 1` for every `r : ℝ`. -/
theorem besselRieszKernel_of_neg {β : ℝ} (hβ : β < 0) (r : ℝ) :
    besselRieszKernel β r = 1 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [besselRieszKernel_def, ite_eq_left_iff.mpr (fun h ↦ (h hr).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hβ).elim)]
  · rw [besselRieszKernel_of_pos hr, besselRieszKernelReal_of_neg_of_pos hβ hr,
      ENNReal.ofReal_one]

/-- When `0 < β`, `besselRieszKernel β (dist x y)` coincides identically with the Riesz power
`edist x y ^ (-β)` on any pseudometric space (including on the zero-distance diagonal). -/
theorem besselRieszKernel_dist_eq_edist_rpow {X : Type*} [PseudoMetricSpace X]
    {β : ℝ} (hβ : 0 < β) (x y : X) :
    besselRieszKernel β (dist x y) = edist x y ^ (-β) := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · rw [← h0, besselRieszKernel_zero_of_nonneg hβ.le, edist_dist, ← h0, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ)]
  · rw [besselRieszKernel_of_pos hpos, besselRieszKernelReal_of_pos_of_pos hβ hpos,
      edist_dist, ENNReal.ofReal_rpow_of_pos hpos]

/-- On `[0, ∞)`, `r ↦ besselRieszKernel β r` is antitone for every `β : ℝ`. -/
theorem antitoneOn_besselRieszKernel (β : ℝ) :
    AntitoneOn (besselRieszKernel β) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases lt_or_ge β 0 with hβ | hβ
  · simp [besselRieszKernel_of_neg hβ]
  · rcases eq_or_lt_of_le (show 0 ≤ r₁ from hr₁) with rfl | hr₁_pos
    · rw [besselRieszKernel_zero_of_nonneg hβ]
      exact le_top
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁₂
      rw [besselRieszKernel_of_pos hr₁_pos, besselRieszKernel_of_pos hr₂_pos]
      exact ENNReal.ofReal_le_ofReal (besselRieszKernelReal_antitoneOn β hr₁_pos hr₂_pos hr₁₂)

/-- The radial kernel `r ↦ besselRieszKernel β r` is continuous on `[0, ∞)` into `ℝ≥0∞`. -/
theorem continuousOn_besselRieszKernel (β : ℝ) :
    ContinuousOn (besselRieszKernel β) (Ici 0) := by
  rcases lt_trichotomy 0 β with hβ | rfl | hβ
  · intro r hr
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with rfl | hr_pos
    · rw [ContinuousWithinAt, besselRieszKernel_zero_of_nonneg hβ.le,
        ENNReal.tendsto_nhds_top_iff_nnreal]
      intro c
      let M : ℝ := (c : ℝ) + 1
      have hM_pos : 0 < M := by positivity
      let δ : ℝ := M ^ (-1 / β)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hM_pos _
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos), self_mem_nhdsWithin]
        with s hs_lt hs_nn
      rcases eq_or_lt_of_le (show 0 ≤ s from hs_nn) with rfl | hs_pos
      · rw [besselRieszKernel_zero_of_nonneg hβ.le]
        exact ENNReal.coe_lt_top
      · rw [besselRieszKernel_of_pos hs_pos, besselRieszKernelReal_of_pos_of_pos hβ hs_pos]
        have hlt_real : (c : ℝ) < s ^ (-β) := by
          have h1 : δ ^ (-β) < s ^ (-β) :=
            Real.rpow_lt_rpow_of_neg hs_pos hs_lt (neg_lt_zero.mpr hβ)
          have h2 : δ ^ (-β) = M := by
            dsimp [δ]
            rw [← Real.rpow_mul hM_pos.le]
            have hmul : (-1 / β) * (-β) = 1 := by field_simp [hβ.ne']
            rw [hmul, Real.rpow_one]
          have hM_gt : (c : ℝ) < M := lt_add_one (c : ℝ)
          linarith [h1, h2, hM_gt]
        exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_lt_ofReal_iff
          (Real.rpow_pos_of_pos hs_pos (-β))).mpr hlt_real
    · refine ContinuousAt.continuousWithinAt ?_
      have h_eq : besselRieszKernel β =ᶠ[𝓝 r]
          fun s ↦ ENNReal.ofReal (besselRieszKernelReal β s) := by
        filter_upwards [Ioi_mem_nhds hr_pos] with s hs
        exact besselRieszKernel_of_pos hs
      exact (ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_besselRieszKernelReal hr_pos)).congr h_eq.symm
  · intro r hr
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with rfl | hr_pos
    · rw [ContinuousWithinAt, besselRieszKernel_zero_of_nonneg le_rfl,
        ENNReal.tendsto_nhds_top_iff_nnreal]
      intro c
      let δ : ℝ := min (1 / 2) (Real.exp (-(c : ℝ)))
      have hδ_pos : 0 < δ := lt_min (by positivity) (Real.exp_pos _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos), self_mem_nhdsWithin]
        with s hs_lt hs_nn
      rcases eq_or_lt_of_le (show 0 ≤ s from hs_nn) with rfl | hs_pos
      · rw [besselRieszKernel_zero_of_nonneg le_rfl]
        exact ENNReal.coe_lt_top
      · rw [besselRieszKernel_of_pos hs_pos, besselRieszKernelReal_of_zero_of_pos hs_pos]
        have hs_lt_half : s < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
        have hs_lt_one : s < 1 := by linarith
        have hs_lt_exp : s < Real.exp (-(c : ℝ)) := lt_of_lt_of_le hs_lt (min_le_right _ _)
        have hmin_eq : min s 1 = s := min_eq_left hs_lt_one.le
        have hdiv_gt : Real.exp (1 + (c : ℝ)) < Real.exp 1 / min s 1 := by
          rw [hmin_eq, Real.exp_add]
          calc Real.exp 1 * Real.exp (c : ℝ)
              = Real.exp 1 / Real.exp (-(c : ℝ)) := by rw [Real.exp_neg, div_inv_eq_mul]
            _ < Real.exp 1 / s :=
              div_lt_div_of_pos_left (Real.exp_pos 1) hs_pos hs_lt_exp
        have hlog_gt : (c : ℝ) < Real.log (Real.exp 1 / min s 1) := by
          have h1 := Real.log_lt_log (Real.exp_pos _) hdiv_gt
          rw [Real.log_exp] at h1
          linarith
        exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_lt_ofReal_iff
          (zero_lt_one.trans_le (one_le_log_exp_one_div_min hs_pos))).mpr hlog_gt
    · refine ContinuousAt.continuousWithinAt ?_
      have h_eq : besselRieszKernel 0 =ᶠ[𝓝 r]
          fun s ↦ ENNReal.ofReal (besselRieszKernelReal 0 s) := by
        filter_upwards [Ioi_mem_nhds hr_pos] with s hs
        exact besselRieszKernel_of_pos hs
      exact (ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_besselRieszKernelReal hr_pos)).congr h_eq.symm
  · have h_eq : besselRieszKernel β = fun _ ↦ 1 := funext (besselRieszKernel_of_neg hβ)
    rw [h_eq]
    exact continuousOn_const

/-- The radial Bessel–Riesz kernel `r ↦ besselRieszKernel β r` is Borel measurable on `ℝ`. -/
theorem measurable_besselRieszKernel (β : ℝ) :
    Measurable (besselRieszKernel β) := by
  have h_eq : besselRieszKernel β =
      fun r ↦ if r < 0 then (if β < 0 then 1 else ⊤) else besselRieszKernel β (max r 0) := by
    ext r
    rcases lt_or_ge r 0 with hr | hr
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hr).elim), besselRieszKernel_def,
        ite_eq_left_iff.mpr (fun h ↦ (h hr.le).elim)]
    · simp [not_lt_of_ge hr, max_eq_left hr]
  rw [h_eq]
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  have hcont : Continuous (fun r : ℝ ↦ besselRieszKernel β (max r 0)) :=
    (continuousOn_besselRieszKernel β).comp_continuous
      (continuous_id.max continuous_const) (fun r ↦ le_max_right r 0)
  exact hcont.measurable

/-- On any pseudometric space `X`, the two-point kernel `(x, y) ↦ besselRieszKernel β (dist x y)`
is continuous into `ℝ≥0∞`. -/
theorem continuous_besselRieszKernel_dist {X : Type*} [PseudoMetricSpace X] (β : ℝ) :
    Continuous (fun p : X × X ↦ besselRieszKernel β (dist p.1 p.2)) :=
  (continuousOn_besselRieszKernel β).comp_continuous continuous_dist (fun _ ↦ dist_nonneg)

/-- On any pseudometric space `X`, the two-point kernel `(x, y) ↦ besselRieszKernel β (dist x y)`
is lower semicontinuous into `ℝ≥0∞`. -/
theorem lowerSemicontinuous_besselRieszKernel_dist {X : Type*} [PseudoMetricSpace X] (β : ℝ) :
    LowerSemicontinuous (fun p : X × X ↦ besselRieszKernel β (dist p.1 p.2)) :=
  (continuous_besselRieszKernel_dist β).lowerSemicontinuous

/-! ### 2. Bessel–Riesz energy and capacity -/

section EnergyAndCapacity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Mutual Bessel–Riesz `β`-energy of a measure `μ` on a pseudometric measurable space `X`. -/
noncomputable def besselRieszEnergy (β : ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, besselRieszKernel β (dist x y) ∂μ ∂μ

/-- Definitional unfolding of `MeasureTheory.besselRieszEnergy`. -/
theorem besselRieszEnergy_def (β : ℝ) (μ : Measure X) :
    besselRieszEnergy β μ = ∫⁻ x, ∫⁻ y, besselRieszKernel β (dist x y) ∂μ ∂μ := by
  rfl

/-- Bessel–Riesz `β`-capacity of a set `E ⊆ X`, defined as the reciprocal of the infimum of
`besselRieszEnergy β μ` over all probability measures `μ` on `X` satisfying `μ Eᶜ = 0`. -/
noncomputable def besselRieszCapacity (β : ℝ) (E : Set X) : ℝ≥0∞ :=
  (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), besselRieszEnergy β μ)⁻¹

/-- Definitional unfolding of `MeasureTheory.besselRieszCapacity`. -/
theorem besselRieszCapacity_def (β : ℝ) (E : Set X) :
    besselRieszCapacity β E =
      (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0),
        besselRieszEnergy β μ)⁻¹ := by
  rfl

/-- The Bessel–Riesz capacity of the empty set is `0` for every exponent `β : ℝ`. -/
@[simp]
theorem besselRieszCapacity_empty (β : ℝ) :
    besselRieszCapacity β (∅ : Set X) = 0 := by
  rw [besselRieszCapacity_def]
  have htop : (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ (∅ : Set X)ᶜ = 0),
      besselRieszEnergy β μ) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hnull ↦ ?_)
    exfalso
    rw [compl_empty, hprob.measure_univ] at hnull
    exact one_ne_zero hnull
  rw [htop, ENNReal.inv_top]

/-- Bessel–Riesz capacity is monotone under set inclusion. -/
theorem besselRieszCapacity_mono {β : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    besselRieszCapacity β E ≤ besselRieszCapacity β F := by
  rw [besselRieszCapacity_def, besselRieszCapacity_def, ENNReal.inv_le_inv]
  refine le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hE ↦ ?_
  have hF : μ Fᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hEF) hE
  exact iInf_le_of_le μ (iInf_le_of_le hprob (iInf_le_of_le hF le_rfl))

/-- Any probability measure `μ` supported on `E` (`μ Eᶜ = 0`) bounds `besselRieszCapacity β E`
from below by `(besselRieszEnergy β μ)⁻¹`. -/
theorem le_besselRieszCapacity_of_isProbabilityMeasure {β : ℝ} {E : Set X} {μ : Measure X}
    (hμ : IsProbabilityMeasure μ) (hE : μ Eᶜ = 0) :
    (besselRieszEnergy β μ)⁻¹ ≤ besselRieszCapacity β E := by
  rw [besselRieszCapacity_def, ENNReal.inv_le_inv]
  exact iInf_le_of_le μ (iInf_le_of_le hμ (iInf_le_of_le hE le_rfl))

/-- Whenever `c > (besselRieszCapacity β E)⁻¹`, there exists a probability measure `μ` supported
on `E` whose Bessel–Riesz `β`-energy is strictly less than `c`. -/
theorem exists_isProbabilityMeasure_besselRieszEnergy_lt {β : ℝ} {E : Set X} {c : ℝ≥0∞}
    (hc : (besselRieszCapacity β E)⁻¹ < c) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ besselRieszEnergy β μ < c := by
  rw [besselRieszCapacity_def, inv_inv] at hc
  rcases iInf_lt_iff.mp hc with ⟨μ, h1⟩
  rcases iInf_lt_iff.mp h1 with ⟨hprob, h2⟩
  rcases iInf_lt_iff.mp h2 with ⟨hsupp, hlt⟩
  exact ⟨μ, hprob, hsupp, hlt⟩

/-- When `0 < besselRieszCapacity β E < ⊤`, there exists a probability measure `μ` supported on
`E` with `besselRieszEnergy β μ ≤ 2 / besselRieszCapacity β E`. -/
theorem exists_isProbabilityMeasure_besselRieszEnergy_le_two_div {β : ℝ} {E : Set X}
    (hpos : 0 < besselRieszCapacity β E) (htop : besselRieszCapacity β E < ⊤) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      besselRieszEnergy β μ ≤ 2 / besselRieszCapacity β E := by
  have hinv_pos : 0 < (besselRieszCapacity β E)⁻¹ := ENNReal.inv_pos.mpr htop.ne
  have hinv_ne_top : (besselRieszCapacity β E)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hpos.ne'
  have hlt : (besselRieszCapacity β E)⁻¹ < 2 / besselRieszCapacity β E := by
    rw [div_eq_mul_inv]
    calc (besselRieszCapacity β E)⁻¹
        = 1 * (besselRieszCapacity β E)⁻¹ := (one_mul _).symm
      _ < 2 * (besselRieszCapacity β E)⁻¹ :=
        ENNReal.mul_lt_mul_left hinv_pos.ne' hinv_ne_top ENNReal.one_lt_two
  obtain ⟨μ, hprob, hsupp, hμ⟩ := exists_isProbabilityMeasure_besselRieszEnergy_lt hlt
  exact ⟨μ, hprob, hsupp, hμ.le⟩

/-- `besselRieszCapacity β E` is strictly positive if and only if `E` supports a probability
measure of finite Bessel–Riesz `β`-energy. -/
theorem besselRieszCapacity_pos_iff {β : ℝ} {E : Set X} :
    0 < besselRieszCapacity β E ↔
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ besselRieszEnergy β μ < ⊤ := by
  constructor
  · intro hpos
    have hlt : (besselRieszCapacity β E)⁻¹ < ⊤ :=
      lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hpos.ne')
    exact exists_isProbabilityMeasure_besselRieszEnergy_lt hlt
  · rintro ⟨μ, hprob, hsupp, hlt⟩
    exact (ENNReal.inv_pos.mpr hlt.ne).trans_le
      (le_besselRieszCapacity_of_isProbabilityMeasure hprob hsupp)

/-- Countable subadditivity of capacity positivity: if `E` is covered by countably many
measurable sets `F n` and `0 < besselRieszCapacity β E`, then `0 < besselRieszCapacity β (F n)`
for at least one `n : ℕ`. -/
theorem exists_besselRieszCapacity_pos_of_iUnion {β : ℝ} {E : Set X} {F : ℕ → Set X}
    (hEF : E ⊆ ⋃ n : ℕ, F n) (hF : ∀ n : ℕ, MeasurableSet (F n))
    (hpos : 0 < besselRieszCapacity β E) :
    ∃ n : ℕ, 0 < besselRieszCapacity β (F n) := by
  obtain ⟨μ, hprob, hsupp, hEnergy⟩ := besselRieszCapacity_pos_iff.mp hpos
  have hne : ∃ n : ℕ, μ (F n) ≠ 0 := by
    by_contra! hall
    have huniv_le : μ univ ≤ 0 := by
      calc μ univ = μ (E ∪ Eᶜ) := by rw [union_compl_self]
        _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
        _ = μ E := by rw [hsupp, add_zero]
        _ ≤ μ (⋃ n : ℕ, F n) := measure_mono hEF
        _ ≤ ∑' n : ℕ, μ (F n) := measure_iUnion_le F
        _ = 0 := by simp [hall]
    exact one_ne_zero (hprob.measure_univ.symm.trans (nonpos_iff_eq_zero.mp huniv_le))
  obtain ⟨n, hn0⟩ := hne
  let _ := hprob
  have hntop : μ (F n) ≠ ⊤ := measure_ne_top μ (F n)
  let c : ℝ≥0∞ := (μ (F n))⁻¹
  have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hn0
  let ν : Measure X := c • μ.restrict (F n)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, c, ENNReal.inv_mul_cancel hn0 hntop]
  have hν_supp : ν (F n)ᶜ = 0 := by
    simp [ν, Measure.restrict_apply (hF n).compl]
  have hν_energy : besselRieszEnergy β ν < ⊤ := by
    have hinner : ∀ x : X, ∫⁻ y, besselRieszKernel β (dist x y) ∂ν ≤
        c * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ := by
      intro x
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) c
    have houter : besselRieszEnergy β ν ≤ c * (c * besselRieszEnergy β μ) := by
      rw [besselRieszEnergy_def]
      calc ∫⁻ x, ∫⁻ y, besselRieszKernel β (dist x y) ∂ν ∂ν
          ≤ ∫⁻ x, c * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ ∂ν := lintegral_mono hinner
        _ = c * ∫⁻ x, c * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ ∂(μ.restrict (F n)) := by
          rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ c * ∫⁻ x, c * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ ∂μ :=
          mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) c
        _ = c * (c * besselRieszEnergy β μ) := by
          rw [lintegral_const_mul' c _ hc_ne_top, besselRieszEnergy_def]
    exact houter.trans_lt (ENNReal.mul_lt_top hc_ne_top.lt_top
      (ENNReal.mul_lt_top hc_ne_top.lt_top hEnergy))
  exact ⟨n, besselRieszCapacity_pos_iff.mpr ⟨ν, hν_prob, hν_supp, hν_energy⟩⟩

end EnergyAndCapacity

/-! ### 3. Pushforward energy and lower-Lipschitz capacity comparison -/

private lemma measurable_lintegral_besselRieszKernel_comp {X Y : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (β : ℝ) (μ : Measure X)
    {f : X → Y} (hf : Measurable f) :
    Measurable (fun u : Y ↦ ∫⁻ y, besselRieszKernel β (dist u (f y)) ∂μ) := by
  have hlsc : LowerSemicontinuous
      (fun u : Y ↦ ∫⁻ y, besselRieszKernel β (dist u (f y)) ∂μ) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    refine IsSeqClosed.isClosed fun useq u hmem hu ↦ ?_
    have hmeas_n : ∀ n : ℕ,
        Measurable (fun y : X ↦ besselRieszKernel β (dist (useq n) (f y))) :=
      fun n ↦ (measurable_besselRieszKernel β).comp
        ((continuous_const.dist continuous_id).measurable.comp hf)
    have hpt : ∀ y : X, besselRieszKernel β (dist u (f y)) ≤
        liminf (fun n : ℕ ↦ besselRieszKernel β (dist (useq n) (f y))) atTop := by
      intro y
      have hcont : Continuous (fun z : Y ↦ besselRieszKernel β (dist z (f y))) :=
        (continuous_besselRieszKernel_dist β).comp (continuous_id.prodMk continuous_const)
      exact (Tendsto.liminf_eq (hcont.continuousAt.tendsto.comp hu)).ge
    calc ∫⁻ y, besselRieszKernel β (dist u (f y)) ∂μ
        ≤ ∫⁻ y, liminf (fun n : ℕ ↦ besselRieszKernel β (dist (useq n) (f y))) atTop ∂μ :=
          lintegral_mono hpt
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ y, besselRieszKernel β (dist (useq n) (f y)) ∂μ) atTop :=
          lintegral_liminf_le hmeas_n
      _ ≤ a := liminf_le_of_frequently_le' (Frequently.of_forall hmem)
  exact hlsc.measurable

/-- Pushforward formula for Bessel–Riesz energy along any measurable map `f : X → Y`. -/
theorem besselRieszEnergy_map_eq {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (β : ℝ) (μ : Measure X) {f : X → Y}
    (hf : Measurable f) :
    besselRieszEnergy β (μ.map f) =
      ∫⁻ x, ∫⁻ y, besselRieszKernel β (dist (f x) (f y)) ∂μ ∂μ := by
  rw [besselRieszEnergy_def]
  have hinner : ∀ u : Y, ∫⁻ v, besselRieszKernel β (dist u v) ∂(μ.map f) =
      ∫⁻ y, besselRieszKernel β (dist u (f y)) ∂μ := fun u ↦ lintegral_map
    ((measurable_besselRieszKernel β).comp (continuous_const.dist continuous_id).measurable) hf
  simp_rw [hinner]
  exact lintegral_map (measurable_lintegral_besselRieszKernel_comp β μ hf) hf

section LipschitzComparison

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

private noncomputable def besselRieszScaleConst (β c₁ : ℝ) : ℝ :=
  if 0 < β then c₁ ^ (-β)
  else if β = 0 then 1 + Real.log (1 / min c₁ 1)
  else 1

private lemma besselRieszScaleConst_pos (β : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    0 < besselRieszScaleConst β c₁ := by
  dsimp [besselRieszScaleConst]
  split_ifs with hβ hβ0
  · exact Real.rpow_pos_of_pos hc₁ (-β)
  · have hmin_pos : 0 < min c₁ 1 := lt_min hc₁ zero_lt_one
    have hlog_nn : 0 ≤ Real.log (1 / min c₁ 1) :=
      Real.log_nonneg ((one_le_div hmin_pos).mpr (min_le_right c₁ 1))
    linarith
  · exact zero_lt_one

private lemma besselRieszKernel_mul_le (β : ℝ) {c₁ r : ℝ} (hc₁ : 0 < c₁) (hr : 0 ≤ r) :
    besselRieszKernel β (c₁ * r) ≤
      ENNReal.ofReal (besselRieszScaleConst β c₁) * besselRieszKernel β r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [mul_zero]
    rcases lt_or_ge β 0 with hβ | hβ
    · have hc : besselRieszScaleConst β c₁ = 1 := by
        simp [besselRieszScaleConst, not_lt_of_gt hβ, hβ.ne]
      simp [hc, besselRieszKernel_zero_of_neg hβ]
    · rw [besselRieszKernel_zero_of_nonneg hβ, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr (besselRieszScaleConst_pos β hc₁)).ne'
  · have hcr_pos : 0 < c₁ * r := mul_pos hc₁ hr_pos
    rw [besselRieszKernel_of_pos hcr_pos, besselRieszKernel_of_pos hr_pos,
      ← ENNReal.ofReal_mul (besselRieszScaleConst_pos β hc₁).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases lt_trichotomy 0 β with hβ | rfl | hβ
    · have hc : besselRieszScaleConst β c₁ = c₁ ^ (-β) := by simp [besselRieszScaleConst, hβ]
      rw [hc, besselRieszKernelReal_of_pos_of_pos hβ hcr_pos,
        besselRieszKernelReal_of_pos_of_pos hβ hr_pos, Real.mul_rpow hc₁.le hr_pos.le]
    · have hc : besselRieszScaleConst 0 c₁ = 1 + Real.log (1 / min c₁ 1) := by
        simp [besselRieszScaleConst]
      rw [hc, besselRieszKernelReal_of_zero_of_pos hcr_pos,
        besselRieszKernelReal_of_zero_of_pos hr_pos]
      have hmin_c : 0 < min c₁ 1 := lt_min hc₁ zero_lt_one
      have hmin_r : 0 < min r 1 := lt_min hr_pos zero_lt_one
      have hmin_cr : 0 < min (c₁ * r) 1 := lt_min hcr_pos zero_lt_one
      have hprod_le : min c₁ 1 * min r 1 ≤ min (c₁ * r) 1 :=
        le_min (mul_le_mul (min_le_left c₁ 1) (min_le_left r 1) hmin_r.le hc₁.le)
          ((mul_le_mul (min_le_right c₁ 1) (min_le_right r 1) hmin_r.le zero_le_one).trans_eq
            (mul_one 1))
      have hdiv_le : Real.exp 1 / min (c₁ * r) 1 ≤
          (Real.exp 1 / min r 1) * (1 / min c₁ 1) := by
        rw [div_mul_div_comm, mul_one, mul_comm (min r 1) (min c₁ 1)]
        exact div_le_div_of_nonneg_left (Real.exp_pos 1).le
          (mul_pos hmin_c hmin_r) hprod_le
      have hlog_le : Real.log (Real.exp 1 / min (c₁ * r) 1) ≤
          Real.log (Real.exp 1 / min r 1) + Real.log (1 / min c₁ 1) :=
        (Real.log_le_log (div_pos (Real.exp_pos 1) hmin_cr) hdiv_le).trans_eq
          (Real.log_mul (div_pos (Real.exp_pos 1) hmin_r).ne'
            (div_pos zero_lt_one hmin_c).ne')
      have h_one_le : 1 ≤ Real.log (Real.exp 1 / min r 1) :=
        one_le_log_exp_one_div_min hr_pos
      have hlog_c_nn : 0 ≤ Real.log (1 / min c₁ 1) :=
        Real.log_nonneg ((one_le_div hmin_c).mpr (min_le_right c₁ 1))
      nlinarith
    · have hc : besselRieszScaleConst β c₁ = 1 := by
        simp [besselRieszScaleConst, not_lt_of_gt hβ, hβ.ne]
      rw [hc, besselRieszKernelReal_of_neg_of_pos hβ hcr_pos,
        besselRieszKernelReal_of_neg_of_pos hβ hr_pos, one_mul]

private lemma besselRieszEnergy_map_le_scaleConst (β : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁)
    {E : Set X} {μ : Measure X} (hμE : μ Eᶜ = 0) {f : X → Y} (hf : Measurable f)
    (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y)) :
    besselRieszEnergy β (μ.map f) ≤
      ENNReal.ofReal (besselRieszScaleConst β c₁) * besselRieszEnergy β μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr hμE
  rw [besselRieszEnergy_map_eq β μ hf, besselRieszEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with y hy
  exact (antitoneOn_besselRieszKernel β (mul_nonneg hc₁.le dist_nonneg) dist_nonneg
    (hlip x hx y hy)).trans (besselRieszKernel_mul_le β hc₁ dist_nonneg)

/-- Lower-Lipschitz pushforward energy inequality in the Riesz power regime `0 < β`: if `f`
expands distances on `E` by at least `c₁ > 0` and `μ Eᶜ = 0`, then
`besselRieszEnergy β (μ.map f) ≤ ENNReal.ofReal (c₁ ^ (-β)) * besselRieszEnergy β μ`. -/
theorem besselRieszEnergy_map_le_of_pos {β c₁ : ℝ} (hβ : 0 < β) (hc₁ : 0 < c₁)
    {E : Set X} {μ : Measure X} (hμE : μ Eᶜ = 0) {f : X → Y} (hf : Measurable f)
    (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y)) :
    besselRieszEnergy β (μ.map f) ≤
      ENNReal.ofReal (c₁ ^ (-β)) * besselRieszEnergy β μ := by
  have hc : besselRieszScaleConst β c₁ = c₁ ^ (-β) := by simp [besselRieszScaleConst, hβ]
  simpa [hc] using besselRieszEnergy_map_le_scaleConst β hc₁ hμE hf hlip

/-- Lower-Lipschitz pushforward energy inequality for arbitrary `β : ℝ`: there is a positive
constant `C > 0` depending only on `(β, c₁)` such that any measure `μ` with `μ Eᶜ = 0` satisfies
`besselRieszEnergy β (μ.map f) ≤ ENNReal.ofReal C * besselRieszEnergy β μ`. -/
theorem besselRieszEnergy_map_le (β : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) {E : Set X} {f : X → Y}
    (hf : Measurable f) (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y)) :
    ∃ C > 0, ∀ μ : Measure X, μ Eᶜ = 0 →
      besselRieszEnergy β (μ.map f) ≤ ENNReal.ofReal C * besselRieszEnergy β μ :=
  ⟨besselRieszScaleConst β c₁, besselRieszScaleConst_pos β hc₁,
    fun _ hμE ↦ besselRieszEnergy_map_le_scaleConst β hc₁ hμE hf hlip⟩

private lemma besselRieszCapacity_le_scaleConst_mul_image (β : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁)
    {E : Set X} {f : X → Y} (hf : Measurable f) (hIm : MeasurableSet (f '' E))
    (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y)) :
    (ENNReal.ofReal (besselRieszScaleConst β c₁))⁻¹ * besselRieszCapacity β E ≤
      besselRieszCapacity β (f '' E) := by
  let K : ℝ≥0∞ := ENNReal.ofReal (besselRieszScaleConst β c₁)
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (besselRieszScaleConst_pos β hc₁)).ne'
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  let I_E : ℝ≥0∞ :=
    ⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), besselRieszEnergy β μ
  let I_Im : ℝ≥0∞ :=
    ⨅ (ν : Measure Y) (_ : IsProbabilityMeasure ν) (_ : ν (f '' E)ᶜ = 0),
      besselRieszEnergy β ν
  have hI : K⁻¹ * I_Im ≤ I_E := by
    refine le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hμE ↦ ?_
    let _ := hprob
    have hmap_prob : IsProbabilityMeasure (μ.map f) :=
      ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hmap_supp : (μ.map f) (f '' E)ᶜ = 0 := by
      rw [Measure.map_apply hf hIm.compl]
      have hsub : f ⁻¹' (f '' E)ᶜ ⊆ Eᶜ := fun x hx hxE ↦ hx ⟨x, hxE, rfl⟩
      exact measure_mono_null hsub hμE
    have hle : I_Im ≤ K * besselRieszEnergy β μ :=
      (iInf_le_of_le (μ.map f) (iInf_le_of_le hmap_prob (iInf_le_of_le hmap_supp le_rfl))).trans
        (besselRieszEnergy_map_le_scaleConst β hc₁ hμE hf hlip)
    calc K⁻¹ * I_Im ≤ K⁻¹ * (K * besselRieszEnergy β μ) := mul_le_mul_right hle K⁻¹
      _ = besselRieszEnergy β μ := ENNReal.inv_mul_cancel_left hK0 hKtop
  have hI' : I_Im ≤ K * I_E := by
    calc I_Im = K * (K⁻¹ * I_Im) := (ENNReal.mul_inv_cancel_left hK0 hKtop).symm
      _ ≤ K * I_E := mul_le_mul_right hI K
  rw [besselRieszCapacity_def, besselRieszCapacity_def]
  change K⁻¹ * I_E⁻¹ ≤ I_Im⁻¹
  rw [← ENNReal.mul_inv (Or.inl hK0) (Or.inl hKtop), ENNReal.inv_le_inv]
  exact hI'

/-- Lower-Lipschitz image capacity bound in the Riesz power regime `0 < β`: if `f` is measurable,
`f '' E` is measurable, and `c₁ * dist x y ≤ dist (f x) (f y)` on `E` with `0 < c₁`, then
`ENNReal.ofReal (c₁ ^ β) * besselRieszCapacity β E ≤ besselRieszCapacity β (f '' E)`. -/
theorem mul_besselRieszCapacity_le_besselRieszCapacity_image_of_pos {β c₁ : ℝ}
    (hβ : 0 < β) (hc₁ : 0 < c₁) {E : Set X} {f : X → Y} (hf : Measurable f)
    (hIm : MeasurableSet (f '' E))
    (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y)) :
    ENNReal.ofReal (c₁ ^ β) * besselRieszCapacity β E ≤ besselRieszCapacity β (f '' E) := by
  have h1 := besselRieszCapacity_le_scaleConst_mul_image β hc₁ hf hIm hlip
  have hc : besselRieszScaleConst β c₁ = c₁ ^ (-β) := by simp [besselRieszScaleConst, hβ]
  have hinv : (ENNReal.ofReal (c₁ ^ (-β)))⁻¹ = ENNReal.ofReal (c₁ ^ β) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hc₁ (-β)),
      Real.rpow_neg hc₁.le, inv_inv]
  rwa [hc, hinv] at h1

/-- Lower-Lipschitz image capacity comparison for arbitrary `β : ℝ`: there exists `C > 0` such
that `besselRieszCapacity β E ≤ ENNReal.ofReal C * besselRieszCapacity β (f '' E)`. -/
theorem besselRieszCapacity_le_mul_besselRieszCapacity_image (β : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁)
    {E : Set X} {f : X → Y} (hf : Measurable f) (hIm : MeasurableSet (f '' E))
    (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y)) :
    ∃ C > 0, besselRieszCapacity β E ≤ ENNReal.ofReal C * besselRieszCapacity β (f '' E) := by
  refine ⟨besselRieszScaleConst β c₁, besselRieszScaleConst_pos β hc₁, ?_⟩
  let K : ℝ≥0∞ := ENNReal.ofReal (besselRieszScaleConst β c₁)
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (besselRieszScaleConst_pos β hc₁)).ne'
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := besselRieszCapacity_le_scaleConst_mul_image β hc₁ hf hIm hlip
  calc besselRieszCapacity β E
      = K * (K⁻¹ * besselRieszCapacity β E) := (ENNReal.mul_inv_cancel_left hK0 hKtop).symm
    _ ≤ K * besselRieszCapacity β (f '' E) := mul_le_mul_right h1 K

/-- Positivity of Bessel–Riesz capacity is preserved under measurable lower-Lipschitz images. -/
theorem besselRieszCapacity_image_pos {β c₁ : ℝ} (hc₁ : 0 < c₁) {E : Set X} {f : X → Y}
    (hf : Measurable f) (hIm : MeasurableSet (f '' E))
    (hlip : ∀ x ∈ E, ∀ y ∈ E, c₁ * dist x y ≤ dist (f x) (f y))
    (hpos : 0 < besselRieszCapacity β E) :
    0 < besselRieszCapacity β (f '' E) := by
  obtain ⟨C, _, hle⟩ := besselRieszCapacity_le_mul_besselRieszCapacity_image β hc₁ hf hIm hlip
  by_contra! hzero
  have h0 : besselRieszCapacity β (f '' E) = 0 := nonpos_iff_eq_zero.mp hzero
  rw [h0, mul_zero] at hle
  exact hpos.not_ge hle

end LipschitzComparison

/-! ### 4. Frostman energy finiteness and Hausdorff dimension lower bound -/

section FrostmanAndHausdorffDim

private lemma ae_dist_pos_of_frostman {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {κ : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ κ C r₀) (hκ : 0 < κ)
    (x : X) :
    ∀ᵐ y ∂μ, 0 < dist x y := by
  rw [ae_iff]
  have hsub : {y : X | ¬ 0 < dist x y} ⊆ Metric.closedEBall x 0 := by
    intro y hy
    have hd0 : dist y x = 0 := le_antisymm (dist_comm y x ▸ not_lt.mp hy) dist_nonneg
    simp [Metric.closedEBall, edist_dist, hd0]
  have hball : μ (Metric.closedEBall x 0) ≤ 0 := by
    calc μ (Metric.closedEBall x 0) ≤ C * (0 : ℝ≥0∞) ^ κ :=
          hμ.measure_closedEBall_le x zero_le
      _ = 0 := by rw [ENNReal.zero_rpow_of_pos hκ, mul_zero]
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hball)

private lemma frostman_besselRieszEnergy_lt_top_of_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {κ α : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ κ C r₀) (hκ : 0 < κ)
    (hα0 : 0 < α) (hακ : α < κ) :
    besselRieszEnergy α μ < ⊤ := by
  have hr₀_min_pos : 0 < min 1 r₀ := lt_min zero_lt_one hμ.r₀_pos
  have hr₀_min_lt : min 1 r₀ < ⊤ := (min_le_left 1 r₀).trans_lt ENNReal.one_lt_top
  let ρ : ℝ := (min 1 r₀).toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hr₀_min_pos.ne' hr₀_min_lt.ne
  have hρ_le : ENNReal.ofReal ρ ≤ r₀ := by
    rw [ENNReal.ofReal_toReal hr₀_min_lt.ne]
    exact min_le_right 1 r₀
  let T₀ : ℝ := max 1 (ρ ^ (-α))
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_left 1 _)
  have hexp_lt : -κ / α < -1 := by
    rw [div_lt_iff₀ hα0]
    linarith
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-κ / α)) (Ioi T₀) :=
    integrableOn_Ioi_rpow_of_lt hexp_lt hT₀_pos
  let M : ℝ≥0∞ := ENNReal.ofReal T₀ +
    C * ∫⁻ t in Ioi T₀, ENNReal.ofReal (t ^ (-κ / α))
  have hM_lt_top : M < ⊤ := by
    refine ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top hμ.const_ne_top.lt_top ?_⟩
    have hlint := hint.hasFiniteIntegral
    unfold HasFiniteIntegral at hlint
    refine (lintegral_mono fun t ↦ ?_).trans_lt hlint
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hslice : ∀ x : X, ∫⁻ y, besselRieszKernel α (dist x y) ∂μ ≤ M := by
    intro x
    let g : X → ℝ := fun y ↦ if dist x y ≤ 0 then 0 else (dist x y) ^ (-α)
    have hg_nn : ∀ y : X, 0 ≤ g y := fun y ↦ by
      dsimp [g]; split_ifs; exacts [le_rfl, Real.rpow_nonneg dist_nonneg (-α)]
    have hg_meas : Measurable g :=
      Measurable.ite
        (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet
        measurable_const ((continuous_const.dist continuous_id).measurable.pow_const (-α))
    have hae_eq : (fun y : X ↦ besselRieszKernel α (dist x y)) =ᵐ[μ]
        fun y : X ↦ ENNReal.ofReal (g y) := by
      filter_upwards [ae_dist_pos_of_frostman hμ hκ x] with y hd_pos
      rw [besselRieszKernel_of_pos hd_pos, besselRieszKernelReal_of_pos_of_pos hα0 hd_pos]
      simp [g, not_le.mpr hd_pos]
    rw [lintegral_congr_ae hae_eq,
      lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hg_nn) hg_meas.aemeasurable]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 T₀ ∪ Ioi T₀ := (Ioc_union_Ioi_eq_Ioi hT₀_pos.le).symm
    rw [hsplit]
    have hhead : ∫⁻ t in Ioc (0 : ℝ) T₀, μ {y : X | t < g y} ≤
        ∫⁻ _ in Ioc (0 : ℝ) T₀, (1 : ℝ≥0∞) :=
      lintegral_mono fun _ ↦ prob_le_one
    have htail : ∫⁻ t in Ioi T₀, μ {y : X | t < g y} ≤
        ∫⁻ t in Ioi T₀, C * ENNReal.ofReal (t ^ (-κ / α)) := by
      refine setLIntegral_mono
        ((measurable_id.pow_const (-κ / α)).ennreal_ofReal.const_mul C) fun t ht ↦ ?_
      have ht_gt : T₀ < t := ht
      have ht_pos : 0 < t := hT₀_pos.trans ht_gt
      have ht_rho : ρ ^ (-α) < t := (le_max_right 1 (ρ ^ (-α))).trans_lt ht_gt
      have hrad_le_rho : t ^ (-1 / α) ≤ ρ := by
        have h1 : t ^ (-1 / α) < (ρ ^ (-α)) ^ (-1 / α) :=
          Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hρ_pos (-α)) ht_rho
            (div_neg_of_neg_of_pos neg_one_lt_zero hα0)
        have h2 : (ρ ^ (-α)) ^ (-1 / α) = ρ := by
          rw [← Real.rpow_mul hρ_pos.le]
          have hmul : -α * (-1 / α) = 1 := by field_simp [hα0.ne']
          rw [hmul, Real.rpow_one]
        exact (h1.trans_eq h2).le
      have hrad_le_r₀ : ENNReal.ofReal (t ^ (-1 / α)) ≤ r₀ :=
        (ENNReal.ofReal_le_ofReal hrad_le_rho).trans hρ_le
      have hsub : {y : X | t < g y} ⊆
          Metric.closedEBall x (ENNReal.ofReal (t ^ (-1 / α))) := by
        intro y hy
        dsimp [g] at hy
        split_ifs at hy with hd_le
        · exact (ht_pos.not_ge hy.le).elim
        · have hd_pos : 0 < dist x y := not_le.mp hd_le
          have hd_lt : dist x y < t ^ (-1 / α) := by
            have h1 : ((dist x y) ^ (-α)) ^ (-1 / α) < t ^ (-1 / α) :=
              Real.rpow_lt_rpow_of_neg ht_pos hy
                (div_neg_of_neg_of_pos neg_one_lt_zero hα0)
            have h2 : ((dist x y) ^ (-α)) ^ (-1 / α) = dist x y := by
              rw [← Real.rpow_mul hd_pos.le]
              have hmul : -α * (-1 / α) = 1 := by field_simp [hα0.ne']
              rw [hmul, Real.rpow_one]
            exact h2 ▸ h1
          rw [Metric.mem_closedEBall, edist_dist, dist_comm]
          exact ENNReal.ofReal_le_ofReal hd_lt.le
      calc μ {y : X | t < g y}
          ≤ μ (Metric.closedEBall x (ENNReal.ofReal (t ^ (-1 / α)))) := measure_mono hsub
        _ ≤ C * (ENNReal.ofReal (t ^ (-1 / α))) ^ κ := hμ.measure_closedEBall_le x hrad_le_r₀
        _ = C * ENNReal.ofReal (t ^ (-κ / α)) := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht_pos _),
              ← Real.rpow_mul ht_pos.le]
            congr 1; ring
    calc ∫⁻ t in Ioc 0 T₀ ∪ Ioi T₀, μ {y : X | t < g y}
        ≤ (∫⁻ t in Ioc 0 T₀, μ {y : X | t < g y}) +
            ∫⁻ t in Ioi T₀, μ {y : X | t < g y} := lintegral_union_le _ _ _
      _ ≤ (∫⁻ _ in Ioc (0 : ℝ) T₀, (1 : ℝ≥0∞)) +
            ∫⁻ t in Ioi T₀, C * ENNReal.ofReal (t ^ (-κ / α)) := add_le_add hhead htail
      _ = M := by
          dsimp [M]; congr 1
          · simp [Real.volume_Ioc, sub_zero]
          · exact lintegral_const_mul C ((measurable_id.pow_const (-κ / α)).ennreal_ofReal)
  calc besselRieszEnergy α μ ≤ ∫⁻ _, M ∂μ := lintegral_mono hslice
    _ = M := by simp
    _ < ⊤ := hM_lt_top

/-- **Frostman energy finiteness**: every `(κ, C, r₀)`-Frostman probability measure (`0 < κ`) on
a pseudometric space with measurable open sets has finite Bessel–Riesz `α`-energy for all
`α < κ`. -/
theorem IsFrostmanMeasure.besselRieszEnergy_lt_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {κ α : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ κ C r₀) (hκ : 0 < κ) (hα : α < κ) :
    besselRieszEnergy α μ < ⊤ := by
  rcases lt_trichotomy 0 α with hα0 | rfl | hα_neg
  · exact frostman_besselRieszEnergy_lt_top_of_pos hμ hκ hα0 hα
  · let β : ℝ := κ / 2
    have hβ0 : 0 < β := half_pos hκ
    have hEβ : besselRieszEnergy β μ < ⊤ :=
      frostman_besselRieszEnergy_lt_top_of_pos hμ hκ hβ0 (half_lt_self hκ)
    let K : ℝ≥0∞ := ENNReal.ofReal (1 / β)
    have hinner : ∀ x : X, ∫⁻ y, besselRieszKernel 0 (dist x y) ∂μ ≤
        1 + K * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ := by
      intro x
      have hae : ∀ᵐ y ∂μ, besselRieszKernel 0 (dist x y) ≤
          1 + K * besselRieszKernel β (dist x y) := by
        filter_upwards [ae_dist_pos_of_frostman hμ hκ x] with y hd
        rw [besselRieszKernel_of_pos hd, besselRieszKernel_of_pos hd,
          besselRieszKernelReal_of_zero_of_pos hd, besselRieszKernelReal_of_pos_of_pos hβ0 hd]
        have hle_real : Real.log (Real.exp 1 / min (dist x y) 1) ≤
            1 + (1 / β) * (dist x y) ^ (-β) := by
          rcases le_or_gt 1 (dist x y) with hd1 | hd1
          · rw [min_eq_right hd1, div_one, Real.log_exp]
            have hnn : 0 ≤ (1 / β) * (dist x y) ^ (-β) := by positivity
            linarith
          · rw [min_eq_left hd1.le, Real.log_div (Real.exp_pos 1).ne' hd.ne', Real.log_exp]
            have h1 : Real.log ((dist x y) ^ (-β)) ≤ (dist x y) ^ (-β) - 1 :=
              Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd (-β))
            rw [Real.log_rpow hd] at h1
            have h2 : -β * Real.log (dist x y) ≤ (dist x y) ^ (-β) := by linarith
            have hlog : -Real.log (dist x y) ≤ (1 / β) * (dist x y) ^ (-β) :=
              ((by field_simp [hβ0.ne'] : -Real.log (dist x y) =
                (1 / β) * (-β * Real.log (dist x y))) ▸
                mul_le_mul_of_nonneg_left h2 (by positivity))
            linarith
        calc ENNReal.ofReal (Real.log (Real.exp 1 / min (dist x y) 1))
            ≤ ENNReal.ofReal (1 + (1 / β) * (dist x y) ^ (-β)) :=
              ENNReal.ofReal_le_ofReal hle_real
          _ = 1 + K * ENNReal.ofReal ((dist x y) ^ (-β)) := by
              rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_mul (by positivity)]
      calc ∫⁻ y, besselRieszKernel 0 (dist x y) ∂μ
          ≤ ∫⁻ y, (1 + K * besselRieszKernel β (dist x y)) ∂μ := lintegral_mono_ae hae
        _ = (∫⁻ _, (1 : ℝ≥0∞) ∂μ) + ∫⁻ y, K * besselRieszKernel β (dist x y) ∂μ :=
            lintegral_add_left measurable_const _
        _ = 1 + K * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ := by
            rw [lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
    calc besselRieszEnergy 0 μ
        ≤ ∫⁻ x, (1 + K * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ) ∂μ := lintegral_mono hinner
      _ = (∫⁻ _, (1 : ℝ≥0∞) ∂μ) + ∫⁻ x, K * ∫⁻ y, besselRieszKernel β (dist x y) ∂μ ∂μ :=
          lintegral_add_left measurable_const _
      _ = 1 + K * besselRieszEnergy β μ := by
          rw [lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' K _ ENNReal.ofReal_ne_top, besselRieszEnergy_def]
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEβ⟩
  · have h1 : besselRieszEnergy α μ = 1 := by
      simp [besselRieszEnergy_def, besselRieszKernel_of_neg hα_neg]
    rw [h1]; exact ENNReal.one_lt_top

/-- Any set `E` supporting a `(κ, C, r₀)`-Frostman probability measure (`0 < κ`) has strictly
positive Bessel–Riesz `α`-capacity for every `α < κ`. -/
theorem IsFrostmanMeasure.besselRieszCapacity_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [hprob : IsProbabilityMeasure μ]
    {E : Set X} (hμE : μ Eᶜ = 0) {κ α : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ κ C r₀) (hκ : 0 < κ) (hα : α < κ) :
    0 < besselRieszCapacity α E :=
  besselRieszCapacity_pos_iff.mpr ⟨μ, hprob, hμE, hμ.besselRieszEnergy_lt_top hκ hα⟩

/-- **Bessel–Riesz capacity lower bound on Hausdorff dimension**: on a Borel metric space `X`,
if `0 ≤ β`, `E` is Borel measurable, and `0 < besselRieszCapacity β E`, then
`ENNReal.ofReal β ≤ dimH E`. -/
theorem ofReal_le_dimH_of_besselRieszCapacity_pos {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {β : ℝ} (hβ : 0 ≤ β) {E : Set X}
    (hE : MeasurableSet E) (hpos : 0 < besselRieszCapacity β E) :
    ENNReal.ofReal β ≤ dimH E := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp
  · obtain ⟨μ, hprob, hsupp, hEnergy⟩ := besselRieszCapacity_pos_iff.mp hpos
    let _ := hprob
    have hμE_eq : μ E = 1 := (prob_compl_eq_zero_iff hE).mp hsupp
    have hμ0 : μ E ≠ 0 := hμE_eq ▸ one_ne_zero
    have hI : ∫⁻ x in E, ∫⁻ y in E, edist x y ^ (-β) ∂μ ∂μ < ⊤ := by
      have h_eq : ∀ x y : X, edist x y ^ (-β) = besselRieszKernel β (dist x y) :=
        fun x y ↦ (besselRieszKernel_dist_eq_edist_rpow hβ_pos x y).symm
      simp_rw [h_eq]
      refine (le_trans ?_ le_rfl).trans_lt hEnergy
      rw [besselRieszEnergy_def]
      exact (lintegral_mono fun _ ↦ lintegral_mono' Measure.restrict_le_self le_rfl).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
    exact ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hβ_pos.le hE hμ0 (measure_ne_top μ E) hI

end FrostmanAndHausdorffDim

/-! ### 5. Truncated Riesz kernel integral bounds under Frostman ball growth -/

section TruncatedRieszIntegral

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private noncomputable def truncatedRieszConst (C₁ κ θ : ℝ) : ℝ :=
  if 0 < θ - κ then 1 + C₁ * θ / (θ - κ)
  else if θ - κ = 0 then max 1 (C₁ * θ)
  else 1 + C₁ * θ / (κ - θ)

private lemma one_le_truncatedRieszConst {C₁ κ θ : ℝ} (hC₁ : 0 < C₁) (hθ : 0 < θ) :
    1 ≤ truncatedRieszConst C₁ κ θ := by
  dsimp [truncatedRieszConst]
  split_ifs with hpos hzero
  · linarith [div_nonneg (mul_pos hC₁ hθ).le hpos.le]
  · exact le_max_left 1 (C₁ * θ)
  · have hlt : θ - κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
    linarith [div_nonneg (mul_pos hC₁ hθ).le (sub_pos.mpr (sub_neg.mp hlt)).le]

private lemma intervalIntegral_rpow_bound {C₁ κ θ r : ℝ} (hC₁ : 0 < C₁) (hθ : 0 < θ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    1 + C₁ * (∫ t in (1 : ℝ)..(r ^ (-θ)), t ^ (-κ / θ)) ≤
      truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r := by
  let B : ℝ := r ^ (-θ)
  have hB_gt : 1 < B :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr0 hr1 (neg_lt_zero.mpr hθ)
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt
  rcases lt_trichotomy 0 (θ - κ) with hdiff | hdiff | hdiff
  · have hp : -1 < -κ / θ := by rw [lt_div_iff₀ hθ]; linarith
    have hexp_eq : -κ / θ + 1 = (θ - κ) / θ := by field_simp [hθ.ne']; ring
    have hB_pow : B ^ (-κ / θ + 1) = r ^ (-(θ - κ)) := by
      dsimp [B]; rw [hexp_eq, ← Real.rpow_mul hr0.le]; congr 1; field_simp [hθ.ne']
    have hI_le : ∫ t in (1 : ℝ)..B, t ^ (-κ / θ) ≤ (θ / (θ - κ)) * r ^ (-(θ - κ)) := by
      rw [integral_rpow (Or.inl hp), Real.one_rpow, hB_pow, hexp_eq]
      calc (r ^ (-(θ - κ)) - 1) / ((θ - κ) / θ)
          ≤ r ^ (-(θ - κ)) / ((θ - κ) / θ) :=
            div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (div_pos hdiff hθ).le
        _ = (θ / (θ - κ)) * r ^ (-(θ - κ)) := by field_simp [hθ.ne', hdiff.ne']
    have h_one_le : 1 ≤ r ^ (-(θ - κ)) :=
      (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr0 hr1 (neg_lt_zero.mpr hdiff)).le
    have hc_eq : truncatedRieszConst C₁ κ θ = 1 + C₁ * θ / (θ - κ) := by
      simp [truncatedRieszConst, hdiff]
    rw [hc_eq, besselRieszKernelReal_of_pos_of_pos hdiff hr0]
    have hmul_le : C₁ * (∫ t in (1 : ℝ)..B, t ^ (-κ / θ)) ≤
        (C₁ * θ / (θ - κ)) * r ^ (-(θ - κ)) :=
      (mul_le_mul_of_nonneg_left hI_le hC₁.le).trans_eq (by ring)
    linarith
  · have hκ_eq : κ = θ := by linarith
    rw [hκ_eq, sub_self]
    have hexp_neg_one : -θ / θ = -1 := by field_simp [hθ.ne']
    have h_int : ∫ t in (1 : ℝ)..B, t ^ (-θ / θ) = -θ * Real.log r := by
      rw [hexp_neg_one, intervalIntegral.integral_congr fun t _ ↦ Real.rpow_neg_one t,
        integral_inv_of_pos zero_lt_one hB_pos, div_one]
      exact Real.log_rpow hr0 (-θ)
    have hc_eq : truncatedRieszConst C₁ θ θ = max 1 (C₁ * θ) := by simp [truncatedRieszConst]
    rw [hc_eq, besselRieszKernelReal_of_zero_of_pos hr0, min_eq_left hr1.le,
      Real.log_div (Real.exp_pos 1).ne' hr0.ne', Real.log_exp, h_int]
    have hlog_neg : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)
    nlinarith [le_max_left 1 (C₁ * θ), le_max_right 1 (C₁ * θ)]
  · have hκθ_pos : 0 < κ - θ := by linarith
    have hp_ne : -κ / θ ≠ -1 := fun heq ↦ by
      have := (div_eq_iff hθ.ne').mp heq; linarith
    have h0_not_mem : (0 : ℝ) ∉ uIcc 1 B := by
      rw [uIcc_of_le hB_gt.le]; exact fun hmem ↦ by linarith [hmem.1]
    have h_int : ∫ t in (1 : ℝ)..B, t ^ (-κ / θ) =
        (1 - B ^ (-κ / θ + 1)) / ((κ - θ) / θ) := by
      rw [integral_rpow (Or.inr ⟨hp_ne, h0_not_mem⟩), Real.one_rpow]
      have hd_ne : -κ / θ + 1 ≠ 0 := fun hz ↦ hp_ne (by linarith)
      have hne2 : -κ + θ ≠ 0 := by linarith
      field_simp [hθ.ne', hκθ_pos.ne', hd_ne, hne2]; ring
    have hI_le : ∫ t in (1 : ℝ)..B, t ^ (-κ / θ) ≤ θ / (κ - θ) := by
      rw [h_int]
      calc (1 - B ^ (-κ / θ + 1)) / ((κ - θ) / θ)
          ≤ 1 / ((κ - θ) / θ) := div_le_div_of_nonneg_right
            (sub_le_self 1 (Real.rpow_pos_of_pos hB_pos _).le) (div_pos hκθ_pos hθ).le
        _ = θ / (κ - θ) := by field_simp [hθ.ne', hκθ_pos.ne']
    have hc_eq : truncatedRieszConst C₁ κ θ = 1 + C₁ * θ / (κ - θ) := by
      simp [truncatedRieszConst, not_lt_of_gt hdiff, hdiff.ne]
    rw [hc_eq, besselRieszKernelReal_of_neg_of_pos hdiff hr0, mul_one]
    have hmul_le := (mul_le_mul_of_nonneg_left hI_le hC₁.le).trans_eq
      (by ring : C₁ * (θ / (κ - θ)) = C₁ * θ / (κ - θ))
    linarith

private lemma lintegral_slice_max_dist_rpow_le {S : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] {C₁ κ θ : ℝ} (hC₁ : 0 < C₁) (hκ : 0 < κ) (hθ : 0 < θ)
    (hball : ∀ u ∈ S, ∀ r > 0, μ (Metric.closedBall u r) ≤ ENNReal.ofReal (C₁ * r ^ κ))
    {u : X} (hu : u ∈ S) {r : ℝ} (hr : 0 < r) :
    ∫⁻ v, ENNReal.ofReal ((max (dist u v) r) ^ (-θ)) ∂μ ≤
      ENNReal.ofReal (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) := by
  have hC₂_ge_one : 1 ≤ truncatedRieszConst C₁ κ θ := one_le_truncatedRieszConst hC₁ hθ
  rcases le_or_gt 1 r with hr1 | hr1
  · have hpt : ∀ v : X, (max (dist u v) r) ^ (-θ) ≤
        truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r := by
      intro v
      have hmax : (max (dist u v) r) ^ (-θ) ≤ r ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (neg_nonpos.mpr hθ.le)
      have hr_le_ker : r ^ (-θ) ≤ besselRieszKernelReal (θ - κ) r := by
        rcases lt_trichotomy 0 (θ - κ) with hdiff | hdiff | hdiff
        · rw [besselRieszKernelReal_of_pos_of_pos hdiff hr]
          exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        · rw [← hdiff, besselRieszKernelReal_of_zero_of_pos hr, min_eq_right hr1, div_one,
            Real.log_exp]
          exact Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr hθ.le)
        · rw [besselRieszKernelReal_of_neg_of_pos hdiff hr]
          exact Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr hθ.le)
      calc (max (dist u v) r) ^ (-θ)
          ≤ r ^ (-θ) := hmax
        _ ≤ 1 * besselRieszKernelReal (θ - κ) r := by rw [one_mul]; exact hr_le_ker
        _ ≤ truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r :=
          mul_le_mul_of_nonneg_right hC₂_ge_one (besselRieszKernelReal_nonneg _ _)
    calc ∫⁻ v, ENNReal.ofReal ((max (dist u v) r) ^ (-θ)) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal
            (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) ∂μ :=
          lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal (hpt v)
      _ = ENNReal.ofReal (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) := by
          simp
  · let g : X → ℝ := fun v ↦ (max (dist u v) r) ^ (-θ)
    have hg_nn : ∀ v : X, 0 ≤ g v := fun _ ↦
      Real.rpow_nonneg (hr.le.trans (le_max_right _ _)) (-θ)
    have hg_cont : Continuous g :=
      Continuous.rpow_const ((continuous_const.dist continuous_id).max continuous_const)
        fun _ ↦ Or.inl (hr.trans_le (le_max_right _ _)).ne'
    rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hg_nn)
      hg_cont.measurable.aemeasurable]
    let B : ℝ := r ^ (-θ)
    have hB_gt : 1 < B :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr1 (neg_lt_zero.mpr hθ)
    have h_empty : ∀ t ≥ B, μ {v : X | t < g v} = 0 := by
      intro t ht
      have hemp : {v : X | t < g v} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _)
          (neg_nonpos.mpr hθ.le)).trans ht
      simp [hemp]
    have hsplit1 : Ioi (0 : ℝ) = Ioc 0 B ∪ Ioi B :=
      (Ioc_union_Ioi_eq_Ioi (zero_lt_one.trans hB_gt).le).symm
    have hsplit2 : Ioc (0 : ℝ) B = Ioc 0 1 ∪ Ioc 1 B :=
      (Ioc_union_Ioc_eq_Ioc zero_le_one hB_gt.le).symm
    have htail_zero : ∫⁻ t in Ioi B, μ {v : X | t < g v} ≤ 0 := by
      calc ∫⁻ t in Ioi B, μ {v : X | t < g v}
          ≤ ∫⁻ _ in Ioi B, (0 : ℝ≥0∞) :=
            setLIntegral_mono measurable_const fun t ht ↦ by
              have ht_gt : B < t := ht; simp [h_empty t ht_gt.le]
        _ = 0 := by simp
    have hmeas_ball : ∀ t ∈ Ioc (1 : ℝ) B,
        μ {v : X | t < g v} ≤ ENNReal.ofReal (C₁ * t ^ (-κ / θ)) := by
      intro t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht.1
      have hs_pos : 0 < t ^ (-1 / θ) := Real.rpow_pos_of_pos ht_pos _
      have hsub : {v : X | t < g v} ⊆ Metric.closedBall u (t ^ (-1 / θ)) := by
        intro v hv
        simp only [mem_ofPred_eq, g] at hv
        have h1 : ((max (dist u v) r) ^ (-θ)) ^ (-1 / θ) < t ^ (-1 / θ) :=
          Real.rpow_lt_rpow_of_neg ht_pos hv (div_neg_of_neg_of_pos neg_one_lt_zero hθ)
        have hmax_pos : 0 < max (dist u v) r := hr.trans_le (le_max_right _ _)
        have h2 : ((max (dist u v) r) ^ (-θ)) ^ (-1 / θ) = max (dist u v) r := by
          rw [← Real.rpow_mul hmax_pos.le]
          have hmul : -θ * (-1 / θ) = 1 := by field_simp [hθ.ne']
          rw [hmul, Real.rpow_one]
        exact Metric.mem_closedBall.mpr
          (dist_comm v u ▸ (le_max_left _ r).trans (h2 ▸ h1).le)
      calc μ {v : X | t < g v}
          ≤ μ (Metric.closedBall u (t ^ (-1 / θ))) := measure_mono hsub
        _ ≤ ENNReal.ofReal (C₁ * (t ^ (-1 / θ)) ^ κ) := hball u hu (t ^ (-1 / θ)) hs_pos
        _ = ENNReal.ofReal (C₁ * t ^ (-κ / θ)) := by
            rw [← Real.rpow_mul ht_pos.le]; congr 2; ring
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ C₁ * t ^ (-κ / θ)) (Icc 1 B) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun _ ht ↦ Or.inl (zero_lt_one.trans_le ht.1).ne')
    have hint_Ioc : IntegrableOn (fun t : ℝ ↦ C₁ * t ^ (-κ / θ)) (Ioc 1 B) :=
      hcont_pow.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc 1 B)] fun t : ℝ ↦ C₁ * t ^ (-κ / θ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg hC₁.le (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _)
    have hlint_eq_int : ∫⁻ t in Ioc 1 B, ENNReal.ofReal (C₁ * t ^ (-κ / θ)) =
        ENNReal.ofReal (C₁ * ∫ t in (1 : ℝ)..B, t ^ (-κ / θ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hae_nn,
        ← intervalIntegral.integral_of_le hB_gt.le, intervalIntegral.integral_const_mul]
    have hint_pow_nn : 0 ≤ C₁ * ∫ t in (1 : ℝ)..B, t ^ (-κ / θ) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hB_gt.le]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        mul_nonneg hC₁.le (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _)
    have hhead_le : ∫⁻ t in Ioc (0 : ℝ) 1, μ {v : X | t < g v} ≤ ENNReal.ofReal 1 := by
      calc ∫⁻ t in Ioc (0 : ℝ) 1, μ {v : X | t < g v}
          ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun _ ↦ prob_le_one
        _ = ENNReal.ofReal 1 := by simp [Real.volume_Ioc]
    have hmid_le : ∫⁻ t in Ioc (1 : ℝ) B, μ {v : X | t < g v} ≤
        ENNReal.ofReal (C₁ * ∫ t in (1 : ℝ)..B, t ^ (-κ / θ)) :=
      (setLIntegral_mono ((measurable_id.pow_const (-κ / θ)).const_mul C₁).ennreal_ofReal
        hmeas_ball).trans_eq hlint_eq_int
    rw [hsplit1]
    calc ∫⁻ t in Ioc 0 B ∪ Ioi B, μ {v : X | t < g v}
        ≤ (∫⁻ t in Ioc 0 B, μ {v : X | t < g v}) +
            ∫⁻ t in Ioi B, μ {v : X | t < g v} := lintegral_union_le _ _ _
      _ ≤ (∫⁻ t in Ioc 0 1 ∪ Ioc 1 B, μ {v : X | t < g v}) + 0 := by
          rw [← hsplit2]; exact add_le_add le_rfl htail_zero
      _ ≤ (∫⁻ t in Ioc 0 1, μ {v : X | t < g v}) +
            ∫⁻ t in Ioc 1 B, μ {v : X | t < g v} := by
          rw [add_zero]; exact lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (C₁ * ∫ t in (1 : ℝ)..B, t ^ (-κ / θ)) :=
          add_le_add hhead_le hmid_le
      _ = ENNReal.ofReal (1 + C₁ * ∫ t in (1 : ℝ)..B, t ^ (-κ / θ)) :=
          (ENNReal.ofReal_add zero_le_one hint_pow_nn).symm
      _ ≤ ENNReal.ofReal (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) :=
          ENNReal.ofReal_le_ofReal (intervalIntegral_rpow_bound hC₁ hθ hr hr1)

/-- **Truncated Riesz kernel Lebesgue integral bound**: if a probability measure `μ` supported on
`S` satisfies `μ (closedBall u r) ≤ ENNReal.ofReal (C₁ * r ^ κ)` for all `u ∈ S` and `r > 0`
(`C₁ > 0`, `κ > 0`), then for every `θ > 0` there exists `C₂ > 0` such that
`∬ ENNReal.ofReal ((max (dist u v) r) ^ (-θ)) dμ dμ ≤ ENNReal.ofReal (C₂ * K_{θ - κ}(r))` for
all `r > 0`. -/
theorem lintegral_max_dist_rpow_le_besselRieszKernelReal {S : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) {C₁ κ : ℝ} (hC₁ : 0 < C₁) (hκ : 0 < κ)
    (hball : ∀ u ∈ S, ∀ r > 0, μ (Metric.closedBall u r) ≤ ENNReal.ofReal (C₁ * r ^ κ))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₂ > 0, ∀ r > 0,
      ∫⁻ u, ∫⁻ v, ENNReal.ofReal ((max (dist u v) r) ^ (-θ)) ∂μ ∂μ ≤
        ENNReal.ofReal (C₂ * besselRieszKernelReal (θ - κ) r) := by
  refine ⟨truncatedRieszConst C₁ κ θ,
    zero_lt_one.trans_le (one_le_truncatedRieszConst hC₁ hθ), fun r hr ↦ ?_⟩
  have hae : ∀ᵐ u ∂μ, ∫⁻ v, ENNReal.ofReal ((max (dist u v) r) ^ (-θ)) ∂μ ≤
      ENNReal.ofReal (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) := by
    filter_upwards [ae_iff.mpr hμS] with u hu
    exact lintegral_slice_max_dist_rpow_le hC₁ hκ hθ hball hu hr
  calc ∫⁻ u, ∫⁻ v, ENNReal.ofReal ((max (dist u v) r) ^ (-θ)) ∂μ ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal
          (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) ∂μ :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (truncatedRieszConst C₁ κ θ * besselRieszKernelReal (θ - κ) r) := by
        simp

/-- **Truncated Riesz kernel Bochner integral bound**: under the Frostman ball-growth hypotheses
of `lintegral_max_dist_rpow_le_besselRieszKernelReal`, for every `θ > 0` there exists `C₂ > 0`
such that `∬ (max (dist u v) r) ^ (-θ) dμ dμ ≤ C₂ * besselRieszKernelReal (θ - κ) r` for all
`r > 0`. -/
theorem integral_max_dist_rpow_le_besselRieszKernelReal {S : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) {C₁ κ : ℝ} (hC₁ : 0 < C₁) (hκ : 0 < κ)
    (hball : ∀ u ∈ S, ∀ r > 0, μ (Metric.closedBall u r) ≤ ENNReal.ofReal (C₁ * r ^ κ))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₂ > 0, ∀ r > 0,
      ∫ u, ∫ v, (max (dist u v) r) ^ (-θ) ∂μ ∂μ ≤
        C₂ * besselRieszKernelReal (θ - κ) r := by
  obtain ⟨C₂, hC₂_pos, hlint⟩ :=
    lintegral_max_dist_rpow_le_besselRieszKernelReal hμS hC₁ hκ hball hθ
  refine ⟨C₂, hC₂_pos, fun r hr ↦ ?_⟩
  let g : X → X → ℝ := fun u v ↦ (max (dist u v) r) ^ (-θ)
  have hg_nn : ∀ u v : X, 0 ≤ g u v := fun _ _ ↦
    Real.rpow_nonneg (hr.le.trans (le_max_right _ _)) (-θ)
  have hg_le : ∀ u v : X, g u v ≤ r ^ (-θ) := fun _ _ ↦
    Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (neg_nonpos.mpr hθ.le)
  have hg_cont_v : ∀ u : X, Continuous (g u) := fun u ↦
    Continuous.rpow_const ((continuous_const.dist continuous_id).max continuous_const)
      fun _ ↦ Or.inl (hr.trans_le (le_max_right _ _)).ne'
  have hg_cont_u : ∀ v : X, Continuous (fun u : X ↦ g u v) := fun v ↦
    Continuous.rpow_const ((continuous_id.dist continuous_const).max continuous_const)
      fun _ ↦ Or.inl (hr.trans_le (le_max_right _ _)).ne'
  have hg_int : ∀ u : X, Integrable (g u) μ := fun u ↦
    Integrable.of_mem_Icc 0 (r ^ (-θ)) (hg_cont_v u).measurable.aemeasurable
      (Eventually.of_forall fun v ↦ ⟨hg_nn u v, hg_le u v⟩)
  let F : X → ℝ := fun u ↦ ∫ v, g u v ∂μ
  have hF_nn : ∀ u : X, 0 ≤ F u := fun u ↦ integral_nonneg (hg_nn u)
  have hF_le : ∀ u : X, F u ≤ r ^ (-θ) := fun u ↦ by
    calc ∫ v, g u v ∂μ ≤ ∫ _, r ^ (-θ) ∂μ :=
          integral_mono (hg_int u) (integrable_const _) (hg_le u)
      _ = r ^ (-θ) := by simp
  have hF_cont : Continuous F := by
    refine continuous_of_dominated (fun u ↦ (hg_cont_v u).measurable.aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun v ↦ ?_) (integrable_const (r ^ (-θ)))
      (Eventually.of_forall hg_cont_u)
    rw [Real.norm_of_nonneg (hg_nn u v)]
    exact hg_le u v
  have hF_int : Integrable F μ :=
    Integrable.of_mem_Icc 0 (r ^ (-θ)) hF_cont.measurable.aemeasurable
      (Eventually.of_forall fun u ↦ ⟨hF_nn u, hF_le u⟩)
  have hF_ofReal : ∀ u : X, ENNReal.ofReal (F u) = ∫⁻ v, ENNReal.ofReal (g u v) ∂μ := fun u ↦
    ofReal_integral_eq_lintegral_ofReal (hg_int u) (Eventually.of_forall (hg_nn u))
  have hRHS_nn : 0 ≤ C₂ * besselRieszKernelReal (θ - κ) r :=
    mul_nonneg hC₂_pos.le (besselRieszKernelReal_nonneg _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn)
    hF_int.aestronglyMeasurable]
  simp_rw [hF_ofReal]
  calc (∫⁻ u, ∫⁻ v, ENNReal.ofReal (g u v) ∂μ ∂μ).toReal
      ≤ (ENNReal.ofReal (C₂ * besselRieszKernelReal (θ - κ) r)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint r hr)
    _ = C₂ * besselRieszKernelReal (θ - κ) r := ENNReal.toReal_ofReal hRHS_nn

/-- Specialization of `integral_max_dist_rpow_le_besselRieszKernelReal` to bounded truncation
intervals `r ∈ Set.Ioo (0 : ℝ) R`. -/
theorem integral_max_dist_rpow_le_besselRieszKernelReal_Ioo {S : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) {C₁ κ : ℝ} (hC₁ : 0 < C₁) (hκ : 0 < κ)
    (hball : ∀ u ∈ S, ∀ r > 0, μ (Metric.closedBall u r) ≤ ENNReal.ofReal (C₁ * r ^ κ))
    {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    ∃ C₂ > 0, ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ u, ∫ v, (max (dist u v) r) ^ (-θ) ∂μ ∂μ ≤
        C₂ * besselRieszKernelReal (θ - κ) r := by
  obtain ⟨C₂, hC₂_pos, hbound⟩ :=
    integral_max_dist_rpow_le_besselRieszKernelReal hμS hC₁ hκ hball hθ
  exact ⟨C₂, hC₂_pos, fun r hr ↦ hbound r hr.1⟩

/-- Specialization of `integral_max_dist_rpow_le_besselRieszKernelReal` to `r ∈ (0, 1)`. -/
theorem integral_max_dist_rpow_le_besselRieszKernelReal_Ioo_one {S : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) {C₁ κ : ℝ} (hC₁ : 0 < C₁) (hκ : 0 < κ)
    (hball : ∀ u ∈ S, ∀ r > 0, μ (Metric.closedBall u r) ≤ ENNReal.ofReal (C₁ * r ^ κ))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₂ > 0, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ u, ∫ v, (max (dist u v) r) ^ (-θ) ∂μ ∂μ ≤
        C₂ * besselRieszKernelReal (θ - κ) r :=
  integral_max_dist_rpow_le_besselRieszKernelReal_Ioo hμS hC₁ hκ hball hθ 1

end TruncatedRieszIntegral

/-! ### 6. Weak lower semicontinuity and concrete benchmarks -/

/-- **Sequential weak lower semicontinuity of Bessel–Riesz energy**: on any second-countable
pseudometric space with measurable open sets (in particular, any compact Borel metric space), if
a sequence of probability measures `ν n` converges weakly to `ν₀`, then
`besselRieszEnergy β ν₀ ≤ liminf_{n → ∞} besselRieszEnergy β (ν n)`. -/
theorem besselRieszEnergy_le_liminf_of_tendsto {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (β : ℝ)
    {ν : ℕ → ProbabilityMeasure X} {ν₀ : ProbabilityMeasure X}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    besselRieszEnergy β (ν₀ : Measure X) ≤
      liminf (fun n ↦ besselRieszEnergy β (ν n : Measure X)) atTop := by
  let K : X × X → ℝ≥0∞ := fun p ↦ besselRieszKernel β (dist p.1 p.2)
  have hK_cont : Continuous K := continuous_besselRieszKernel_dist β
  have hK_meas : Measurable K := hK_cont.measurable
  have hprod_eq : ∀ μ : ProbabilityMeasure X,
      besselRieszEnergy β (μ : Measure X) =
        ∫⁻ p, K p ∂((μ.prod μ) : Measure (X × X)) := by
    intro μ
    rw [besselRieszEnergy_def, ProbabilityMeasure.toMeasure_prod,
      lintegral_prod K hK_meas.aemeasurable]
  let π : ℕ → ProbabilityMeasure (X × X) := fun n ↦ (ν n).prod (ν n)
  let π₀ : ProbabilityMeasure (X × X) := ν₀.prod ν₀
  have hπ : Tendsto π atTop (𝓝 π₀) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hν.prodMk_nhds hν)
  have hopens : ∀ G : Set (X × X), IsOpen G →
      (π₀ : Measure (X × X)) G ≤ liminf (fun n ↦ (π n : Measure (X × X)) G) atTop :=
    fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ hG
  have htrunc : ∀ M : ℕ, ∫⁻ p, min (K p) (M : ℝ≥0∞) ∂(π₀ : Measure (X × X)) ≤
      liminf (fun n ↦ besselRieszEnergy β (ν n : Measure X)) atTop := by
    intro M
    let fM : X × X → ℝ := fun p ↦ (min (K p) (M : ℝ≥0∞)).toReal
    have hfM_cont : Continuous fM := by
      rw [continuous_iff_continuousAt]
      intro p
      have hne : min (K p) (M : ℝ≥0∞) ≠ ⊤ :=
        ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
      exact ContinuousAt.comp (g := ENNReal.toReal)
        (f := fun q : X × X ↦ min (K q) (M : ℝ≥0∞))
        (ENNReal.continuousAt_toReal hne) (hK_cont.min continuous_const).continuousAt
    have hfM_nn : 0 ≤ fM := fun _ ↦ ENNReal.toReal_nonneg
    have hfM_ofReal : ∀ p : X × X, ENNReal.ofReal (fM p) = min (K p) (M : ℝ≥0∞) := fun p ↦
      ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
    have hport := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hfM_cont hfM_nn hopens
    simp_rw [hfM_ofReal] at hport
    refine hport.trans (liminf_le_liminf ?_ ?_)
    · exact Eventually.of_forall fun n ↦ by
        rw [hprod_eq (ν n)]
        exact lintegral_mono fun p ↦ min_le_left (K p) (M : ℝ≥0∞)
    · exact ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩
  rw [hprod_eq ν₀]
  have hiSup_K : ∀ p : X × X, (⨆ M : ℕ, min (K p) (M : ℝ≥0∞)) = K p := by
    intro p
    refine le_antisymm (iSup_le fun M ↦ min_le_left _ _) ?_
    rcases eq_or_ne (K p) ⊤ with hp | hp
    · simp [hp, ENNReal.iSup_natCast]
    · obtain ⟨M, hM⟩ := exists_nat_ge (K p).toReal
      have hle : K p ≤ (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hp]
        exact (ENNReal.ofReal_le_ofReal hM).trans_eq (ENNReal.ofReal_natCast M)
      exact le_iSup_of_le M (min_eq_left hle).ge
  have hmono_M : Monotone (fun (M : ℕ) (p : X × X) ↦ min (K p) (M : ℝ≥0∞)) :=
    fun _ _ hMN _ ↦ min_le_min_left _ (Nat.cast_le.mpr hMN)
  have hmeas_M : ∀ M : ℕ, Measurable (fun p : X × X ↦ min (K p) (M : ℝ≥0∞)) :=
    fun _ ↦ hK_meas.min measurable_const
  calc ∫⁻ p, K p ∂(π₀ : Measure (X × X))
      = ∫⁻ p, (⨆ M : ℕ, min (K p) (M : ℝ≥0∞)) ∂(π₀ : Measure (X × X)) := by simp_rw [hiSup_K]
    _ = ⨆ M : ℕ, ∫⁻ p, min (K p) (M : ℝ≥0∞) ∂(π₀ : Measure (X × X)) :=
          lintegral_iSup hmeas_M hmono_M
    _ ≤ liminf (fun n ↦ besselRieszEnergy β (ν n : Measure X)) atTop := iSup_le htrunc

/-- For every `β ≥ 0`, every singleton in a pseudometric measurable space has Bessel–Riesz
capacity `0`. -/
theorem besselRieszCapacity_singleton_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {β : ℝ} (hβ : 0 ≤ β) (x : X) :
    besselRieszCapacity β ({x} : Set X) = 0 := by
  rw [besselRieszCapacity_def]
  have htop : (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ ({x} : Set X)ᶜ = 0),
      besselRieszEnergy β μ) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hsupp ↦ ?_)
    let _ := hprob
    have hae : ∀ᵐ y ∂μ, y = x := by
      filter_upwards [ae_iff.mpr hsupp] with y hy using mem_singleton_iff.mp hy
    have hinner : ∀ᵐ y ∂μ, ∫⁻ z, besselRieszKernel β (dist y z) ∂μ = ⊤ := by
      filter_upwards [hae] with y hy
      subst hy
      have hz : (fun z : X ↦ besselRieszKernel β (dist y z)) =ᵐ[μ] fun _ ↦ (⊤ : ℝ≥0∞) := by
        filter_upwards [hae] with z hz using by simp [hz, besselRieszKernel_zero_of_nonneg hβ]
      rw [lintegral_congr_ae hz, lintegral_const, measure_univ, ENNReal.top_mul one_ne_zero]
    rw [besselRieszEnergy_def, lintegral_congr_ae hinner, lintegral_const, measure_univ,
      ENNReal.top_mul one_ne_zero]
  rw [htop, ENNReal.inv_top]

/-- Sharpness of `0 ≤ β` in `besselRieszCapacity_singleton_eq_zero`: when `β < 0`, every
measurable singleton in a pseudometric measurable space has Bessel–Riesz capacity `1`. -/
theorem besselRieszCapacity_singleton_of_neg {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {β : ℝ} (hβ : β < 0) (x : X) :
    besselRieszCapacity β ({x} : Set X) = 1 := by
  rw [besselRieszCapacity_def]
  have h_one : (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ ({x} : Set X)ᶜ = 0),
      besselRieszEnergy β μ) = 1 := by
    refine le_antisymm ?_ (le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun _ ↦ ?_)
    · have hprob_dirac : IsProbabilityMeasure (Measure.dirac x) := inferInstance
      have hsupp_dirac : (Measure.dirac x) ({x} : Set X)ᶜ = 0 := by simp
      have henergy_dirac : besselRieszEnergy β (Measure.dirac x) = 1 := by
        simp [besselRieszEnergy_def, besselRieszKernel_of_neg hβ]
      exact (iInf_le_of_le (Measure.dirac x)
        (iInf_le_of_le hprob_dirac (iInf_le_of_le hsupp_dirac le_rfl))).trans_eq henergy_dirac
    · let _ := hprob
      simp [besselRieszEnergy_def, besselRieszKernel_of_neg hβ]
  rw [h_one, inv_one]

/-- Non-vacuity benchmark on `ℝ`: the unit interval `[0, 1] ⊆ ℝ` has strictly positive
Bessel–Riesz `(1 / 2)`-capacity. -/
theorem besselRieszCapacity_Icc_zero_one_pos :
    0 < besselRieszCapacity (1 / 2) (Icc (0 : ℝ) 1) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [μ, Measure.restrict_apply isClosed_Icc.measurableSet.compl]
  exact @IsFrostmanMeasure.besselRieszCapacity_pos ℝ _ _ _ μ hprob (Icc 0 1) hsupp 1 (1 / 2) 2 1
    isFrostmanMeasure_volume_restrict_Icc zero_lt_one (by norm_num)

end MeasureTheory
