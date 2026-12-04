/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Energy of Measures on Metric Spaces, ℝ, and ℂ

Extended-real logarithmic energy $\mathfrak{E}(\mu) = I_+(\mu) - I_-(\mu)$, Bochner and
extended nonnegative second moments, external-field and quadratically penalized logarithmic
energies on metric spaces, $\mathbb{R}$, and $\mathbb{C}$, extended collision mass,
second-moment integrability of the negative part, bounded-density finiteness and Bochner integral
representation on $\mathbb{R}$ and $\mathbb{C}$, a cluster lower bound on pairwise disjoint
complex disks, and concrete finite-energy and heavy-tailed witnesses.

## Main declarations

* `PaperLib.MeasureTheory.logInvKernel`, `PaperLib.MeasureTheory.logPosKernel`,
  `PaperLib.MeasureTheory.logEnergyPos`, `PaperLib.MeasureTheory.logEnergyNeg`,
  `PaperLib.MeasureTheory.logEnergyEReal`, `PaperLib.MeasureTheory.logEnergyReal`
* `PaperLib.MeasureTheory.secondMoment`, `PaperLib.MeasureTheory.secondMomentENNReal`,
  `PaperLib.MeasureTheory.externalFieldLogEnergy`,
  `PaperLib.MeasureTheory.externalFieldLogEnergyReal`,
  `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergy`,
  `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergyReal`,
  `PaperLib.MeasureTheory.penalizedLogEnergyR`, `PaperLib.MeasureTheory.penalizedLogEnergyC`,
  `PaperLib.MeasureTheory.penalizedLogEnergyRReal`,
  `PaperLib.MeasureTheory.penalizedLogEnergyCReal`,
  `PaperLib.MeasureTheory.collisionMass`, `PaperLib.MeasureTheory.collisionMassReal`
* `PaperLib.Real.posLog_le_half_sq`, `PaperLib.MeasureTheory.posLog_dist_le_sq_add_sq`,
  `PaperLib.MeasureTheory.posLog_dist_le_half_log_two_add`,
  `PaperLib.MeasureTheory.logEnergyNeg_le_of_integrable_norm_sq`,
  `PaperLib.MeasureTheory.logEnergyNeg_le_half_log_two_add_of_integrable_norm_sq`
* `PaperLib.MeasureTheory.le_ofReal_smul_volume_of_withDensity`,
  `PaperLib.MeasureTheory.lintegral_logInvKernel_real_ball`,
  `PaperLib.MeasureTheory.lintegral_logInvKernel_complex_ball`,
  `PaperLib.MeasureTheory.logEnergyEReal_ne_top_of_le_smul_volume_real`,
  `PaperLib.MeasureTheory.logEnergyEReal_ne_top_of_le_smul_volume_complex`
* `PaperLib.MeasureTheory.le_logEnergyEReal_of_pairwise_disjoint_ball`,
  `PaperLib.MeasureTheory.le_logEnergyReal_of_pairwise_disjoint_ball`
* `PaperLib.MeasureTheory.logEnergyEReal_volume_restrict_Icc_eq_integral`,
  `PaperLib.MeasureTheory.logEnergyReal_volume_restrict_Icc_pos`,
  `PaperLib.MeasureTheory.collisionMass_count`,
  `PaperLib.MeasureTheory.collisionMass_top_smul_dirac`

## References

* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2009.
* G. Ben Arous and A. Guionnet, *Large deviations for Wigner's law and Voiculescu's
  non-commutative entropy*, Probab. Theory Relat. Fields 108 (1997), 517–542.
* D. Chafaï, N. Gozlan, and P.-A. Zitt, *First-order global asymptotics for confined particles
  with singular pair repulsion*, Ann. Appl. Probab. 24 (2014), 2371–2413.
* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972.
* E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Springer, 1997.
* T. Tao, V. Vu, and M. Krishnapur, *Random matrices: Universality of ESDs and the circular law*,
  Ann. Probab. 38 (2010), 2023–2065.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.MeasureTheory

/-! ### Part 1: Logarithmic kernels, energies, second moments, and collision mass -/

/-- The positive logarithmic kernel $\log^+ d(x, y)^{-1}$ on a metric space, taking the value
$\top$ on the diagonal $x = y$. -/
noncomputable def logInvKernel {E : Type*} [MetricSpace E] (x y : E) : ℝ≥0∞ :=
  by classical exact if x = y then ⊤ else ENNReal.ofReal (Real.posLog (dist x y)⁻¹)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logInvKernel`. -/
theorem logInvKernel_def {E : Type*} [MetricSpace E] (x y : E) :
    logInvKernel x y =
      by classical exact if x = y then ⊤ else ENNReal.ofReal (Real.posLog (dist x y)⁻¹) := by
  rfl

/-- On the diagonal, `PaperLib.MeasureTheory.logInvKernel` equals `⊤`. -/
@[simp, grind =]
theorem logInvKernel_self {E : Type*} [MetricSpace E] (x : E) : logInvKernel x x = ⊤ := by
  classical simp [logInvKernel_def]

/-- Off the diagonal `x ≠ y`, `logInvKernel x y = ENNReal.ofReal (Real.posLog (dist x y)⁻¹)`. -/
@[simp, grind =]
theorem logInvKernel_of_ne {E : Type*} [MetricSpace E] {x y : E} (h : x ≠ y) :
    logInvKernel x y = ENNReal.ofReal (Real.posLog (dist x y)⁻¹) := by
  classical simp [logInvKernel_def, h]

/-- Symmetry of `PaperLib.MeasureTheory.logInvKernel`: `logInvKernel x y = logInvKernel y x`. -/
theorem logInvKernel_symm {E : Type*} [MetricSpace E] (x y : E) :
    logInvKernel x y = logInvKernel y x := by
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h, dist_comm]

/-- When `1 ≤ dist x y`, `PaperLib.MeasureTheory.logInvKernel x y` vanishes. -/
theorem logInvKernel_eq_zero_of_one_le_dist {E : Type*} [MetricSpace E] {x y : E}
    (h : 1 ≤ dist x y) : logInvKernel x y = 0 := by
  have hne : x ≠ y := by intro hxy; subst hxy; simp at h; linarith
  rw [logInvKernel_of_ne hne, ENNReal.ofReal_eq_zero,
    (Real.posLog_eq_zero_iff (dist x y)⁻¹).mpr ?_]
  rw [abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
  exact inv_le_one_of_one_le₀ h

/-- Measurability of `PaperLib.MeasureTheory.logInvKernel x` in the second variable. -/
@[fun_prop]
theorem measurable_logInvKernel_right {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (x : E) : Measurable (fun y : E ↦ logInvKernel x y) := by
  classical
  have hsing : MeasurableSet ({x} : Set E) :=
    (isClosed_singleton : IsClosed ({x} : Set E)).measurableSet
  have hfun : (fun y : E ↦ logInvKernel x y) = ({x} : Set E).piecewise (fun _ ↦ ⊤)
      (fun y ↦ ENNReal.ofReal (Real.posLog (dist x y)⁻¹)) := by
    ext y; by_cases hy : y = x <;> simp [hy, Ne.symm, Set.piecewise]
  rw [hfun]
  exact Measurable.piecewise hsing measurable_const (ENNReal.measurable_ofReal.comp
    (Real.continuous_posLog.measurable.comp (continuous_const.dist continuous_id).measurable.inv))

/-- Measurability of `PaperLib.MeasureTheory.logInvKernel` on the product `E × E`. -/
@[fun_prop]
theorem measurable_logInvKernel {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : Measurable (fun p : E × E ↦ logInvKernel p.1 p.2) := by
  classical
  have hdiag : MeasurableSet {p : E × E | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hfun : (fun p : E × E ↦ logInvKernel p.1 p.2) =
      {p : E × E | p.1 = p.2}.piecewise (fun _ ↦ ⊤)
        (fun p ↦ ENNReal.ofReal (Real.posLog (dist p.1 p.2)⁻¹)) := by
    ext p; by_cases hp : p.1 = p.2 <;> simp [hp, Set.piecewise]
  rw [hfun]
  exact Measurable.piecewise hdiag measurable_const (ENNReal.measurable_ofReal.comp
    (Real.continuous_posLog.measurable.comp continuous_dist.measurable.inv))

/-- The negative logarithmic kernel $\log^+ d(x, y)$ on a pseudometric space. -/
noncomputable def logPosKernel {E : Type*} [PseudoMetricSpace E] (x y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.posLog (dist x y))

/-- Definitional unfolding of `PaperLib.MeasureTheory.logPosKernel`. -/
theorem logPosKernel_def {E : Type*} [PseudoMetricSpace E] (x y : E) :
    logPosKernel x y = ENNReal.ofReal (Real.posLog (dist x y)) := by rfl

/-- On the diagonal, `PaperLib.MeasureTheory.logPosKernel` vanishes. -/
@[simp, grind =]
theorem logPosKernel_self {E : Type*} [PseudoMetricSpace E] (x : E) :
    logPosKernel x x = 0 := by simp [logPosKernel_def]

/-- Symmetry of `PaperLib.MeasureTheory.logPosKernel`: `logPosKernel x y = logPosKernel y x`. -/
theorem logPosKernel_symm {E : Type*} [PseudoMetricSpace E] (x y : E) :
    logPosKernel x y = logPosKernel y x := by simp [logPosKernel_def, dist_comm]

/-- Measurability of `PaperLib.MeasureTheory.logPosKernel` on the product `E × E`. -/
@[fun_prop]
theorem measurable_logPosKernel {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ logPosKernel p.1 p.2) := by
  have hfun : (fun p : E × E ↦ logPosKernel p.1 p.2) =
      fun p : E × E ↦ ENNReal.ofReal (Real.posLog (dist p.1 p.2)) := by
    ext p; exact logPosKernel_def p.1 p.2
  rw [hfun]
  exact ENNReal.measurable_ofReal.comp (Real.continuous_posLog.comp continuous_dist).measurable

/-- The positive part $I_+(\mu) = \iint \log^+ d(x, y)^{-1}\, d\mu(x)\, d\mu(y)$ of `μ`. -/
noncomputable def logEnergyPos {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    ℝ≥0∞ := ∫⁻ p : E × E, logInvKernel p.1 p.2 ∂(μ.prod μ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logEnergyPos`. -/
theorem logEnergyPos_def {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    logEnergyPos μ = ∫⁻ p : E × E, logInvKernel p.1 p.2 ∂(μ.prod μ) := by rfl

/-- The negative part $I_-(\mu) = \iint \log^+ d(x, y)\, d\mu(x)\, d\mu(y)$ of `μ`. -/
noncomputable def logEnergyNeg {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) : ℝ≥0∞ := ∫⁻ p : E × E, logPosKernel p.1 p.2 ∂(μ.prod μ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logEnergyNeg`. -/
theorem logEnergyNeg_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    logEnergyNeg μ = ∫⁻ p : E × E, logPosKernel p.1 p.2 ∂(μ.prod μ) := by rfl

/-- The extended-real logarithmic energy $\mathfrak{E}(\mu) = I_+(\mu) - I_-(\mu)$. -/
noncomputable def logEnergyEReal {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    EReal := (logEnergyPos μ : EReal) - (logEnergyNeg μ : EReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logEnergyEReal`. -/
theorem logEnergyEReal_def {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    logEnergyEReal μ = (logEnergyPos μ : EReal) - (logEnergyNeg μ : EReal) := by rfl

/-- The real-valued logarithmic energy $\mathfrak{E}(\mu).\mathrm{toReal}$. -/
noncomputable def logEnergyReal {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    ℝ := (logEnergyEReal μ).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.logEnergyReal`. -/
theorem logEnergyReal_def {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    logEnergyReal μ = (logEnergyEReal μ).toReal := by rfl

/-- `PaperLib.MeasureTheory.logEnergyPos` of the zero measure vanishes. -/
@[simp, grind =] theorem logEnergyPos_zero {E : Type*} [MetricSpace E] [MeasurableSpace E] :
    logEnergyPos (0 : Measure E) = 0 := by simp [logEnergyPos_def]

/-- `PaperLib.MeasureTheory.logEnergyNeg` of the zero measure vanishes. -/
@[simp, grind =] theorem logEnergyNeg_zero {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] :
    logEnergyNeg (0 : Measure E) = 0 := by simp [logEnergyNeg_def]

/-- `PaperLib.MeasureTheory.logEnergyEReal` of the zero measure vanishes. -/
@[simp, grind =] theorem logEnergyEReal_zero {E : Type*} [MetricSpace E] [MeasurableSpace E] :
    logEnergyEReal (0 : Measure E) = 0 := by simp [logEnergyEReal_def]

/-- `PaperLib.MeasureTheory.logEnergyReal` of the zero measure vanishes. -/
@[simp, grind =] theorem logEnergyReal_zero {E : Type*} [MetricSpace E] [MeasurableSpace E] :
    logEnergyReal (0 : Measure E) = 0 := by simp [logEnergyReal_def]

/-- `PaperLib.MeasureTheory.logEnergyPos` of a Dirac mass $\delta_a$ equals $\top$. -/
@[simp, grind =] theorem logEnergyPos_dirac {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (a : E) : logEnergyPos (Measure.dirac a) = ⊤ := by
  rw [logEnergyPos_def, Measure.dirac_prod_dirac, lintegral_dirac, logInvKernel_self]

/-- `PaperLib.MeasureTheory.logEnergyNeg` of a Dirac mass $\delta_a$ vanishes. -/
@[simp, grind =] theorem logEnergyNeg_dirac {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (a : E) : logEnergyNeg (Measure.dirac a) = 0 := by
  rw [logEnergyNeg_def, Measure.dirac_prod_dirac, lintegral_dirac, logPosKernel_self]

/-- `PaperLib.MeasureTheory.logEnergyEReal` of a Dirac mass $\delta_a$ equals $\top$. -/
@[simp, grind =] theorem logEnergyEReal_dirac {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (a : E) : logEnergyEReal (Measure.dirac a) = ⊤ := by
  simp [logEnergyEReal_def]

/-- `PaperLib.MeasureTheory.logEnergyReal` of a Dirac mass $\delta_a$ defaults to $0$. -/
@[simp, grind =] theorem logEnergyReal_dirac {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (a : E) : logEnergyReal (Measure.dirac a) = 0 := by
  simp [logEnergyReal_def]

/-- The Bochner second moment $m_2(\mu) = \int \|x\|^2\, d\mu(x)$ of a measure $\mu$. -/
noncomputable def secondMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : ℝ := ∫ x : E, ‖x‖ ^ 2 ∂μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.secondMoment`. -/
theorem secondMoment_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) :
    secondMoment μ = ∫ x : E, ‖x‖ ^ 2 ∂μ := by rfl

/-- The second moment of any measure is nonnegative. -/
theorem secondMoment_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : 0 ≤ secondMoment μ := integral_nonneg fun _ ↦ sq_nonneg _

/-- The second moment of the zero measure vanishes. -/
@[simp, grind =] theorem secondMoment_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] :
    secondMoment (0 : Measure E) = 0 := by simp [secondMoment_def]

/-- The second moment of a Dirac mass $\delta_a$ equals $\|a\|^2$. -/
@[simp, grind =] theorem secondMoment_dirac {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (a : E) : secondMoment (Measure.dirac a) = ‖a‖ ^ 2 := by
  simp [secondMoment_def]

/-- The extended nonnegative second moment
$m_{2,\infty}(\mu) = \int \|x\|^2\, d\mu(x) \in [0, \infty]$ of a measure $\mu$. -/
noncomputable def secondMomentENNReal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : ℝ≥0∞ := ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2) ∂μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.secondMomentENNReal`. -/
theorem secondMomentENNReal_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : secondMomentENNReal μ = ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2) ∂μ := by rfl

/-- `PaperLib.MeasureTheory.secondMomentENNReal` of the zero measure vanishes. -/
@[simp, grind =] theorem secondMomentENNReal_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] : secondMomentENNReal (0 : Measure E) = 0 := by
  simp [secondMomentENNReal_def]

/-- `PaperLib.MeasureTheory.secondMomentENNReal` of a Dirac mass $\delta_a$ equals
`ENNReal.ofReal (‖a‖ ^ 2)`. -/
@[simp, grind =] theorem secondMomentENNReal_dirac {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (a : E) :
    secondMomentENNReal (Measure.dirac a) = ENNReal.ofReal (‖a‖ ^ 2) := by
  simp [secondMomentENNReal_def]

/-- Monotonicity of `PaperLib.MeasureTheory.secondMomentENNReal` in the measure argument. -/
theorem secondMomentENNReal_mono {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ ν : Measure E} (h : μ ≤ ν) : secondMomentENNReal μ ≤ secondMomentENNReal ν :=
  lintegral_mono' h le_rfl

/-- Additivity of `PaperLib.MeasureTheory.secondMomentENNReal` in the measure argument. -/
theorem secondMomentENNReal_add {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) :
    secondMomentENNReal (μ + ν) = secondMomentENNReal μ + secondMomentENNReal ν := by
  simp [secondMomentENNReal_def, lintegral_add_measure]

/-- Scalar homogeneity of `PaperLib.MeasureTheory.secondMomentENNReal`. -/
theorem secondMomentENNReal_smul {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (c : ℝ≥0∞) (μ : Measure E) :
    secondMomentENNReal (c • μ) = c * secondMomentENNReal μ := by
  simp [secondMomentENNReal_def, lintegral_smul_measure]

/-- Under finite second moment, `secondMomentENNReal μ` equals `ENNReal.ofReal (secondMoment μ)`. -/
theorem secondMomentENNReal_eq_ofReal_secondMoment {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    secondMomentENNReal μ = ENNReal.ofReal (secondMoment μ) := by
  rw [secondMomentENNReal_def, secondMoment_def,
    ← ofReal_integral_eq_lintegral_ofReal hm2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- For a measure on an open-measurable normed group, `secondMomentENNReal μ < ⊤` holds if and
only if `x ↦ ‖x‖ ^ 2` is `μ`-integrable. -/
theorem secondMomentENNReal_lt_top_iff_integrable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} :
    secondMomentENNReal μ < ⊤ ↔ Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  have hlint : secondMomentENNReal μ = ∫⁻ x : E, ‖‖x‖ ^ 2‖ₑ ∂μ := by
    rw [secondMomentENNReal_def]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  exact ⟨fun hlt ↦ ⟨(continuous_norm.pow 2).aestronglyMeasurable,
      show ∫⁻ x : E, ‖‖x‖ ^ 2‖ₑ ∂μ < ⊤ from hlint ▸ hlt⟩,
    fun hint ↦ hlint ▸ hint.2⟩

/-- Characterization of `secondMomentENNReal μ ≠ ⊤` as `Integrable (fun x ↦ ‖x‖ ^ 2) μ`. -/
theorem secondMomentENNReal_ne_top_iff_integrable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} :
    secondMomentENNReal μ ≠ ⊤ ↔ Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  rw [← lt_top_iff_ne_top, secondMomentENNReal_lt_top_iff_integrable]

/-- Under finite second moment, `(secondMomentENNReal μ).toReal = secondMoment μ`. -/
theorem secondMomentENNReal_toReal_eq_secondMoment {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    (secondMomentENNReal μ).toReal = secondMoment μ := by
  rw [secondMomentENNReal_eq_ofReal_secondMoment hm2,
    ENNReal.toReal_ofReal (secondMoment_nonneg μ)]

/-- Under finite second moment, `(secondMomentENNReal μ : EReal) = (secondMoment μ : EReal)`. -/
theorem coe_secondMomentENNReal_eq_secondMoment {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    (secondMomentENNReal μ : EReal) = ((secondMoment μ : ℝ) : EReal) := by
  rw [secondMomentENNReal_eq_ofReal_secondMoment hm2,
    EReal.coe_ennreal_ofReal, max_eq_left (secondMoment_nonneg μ)]

/-- The extended-real external-field logarithmic energy
$\mathfrak{F}_V(\mu) = \int_E V_+(x)\,d\mu(x) - \int_E V_-(x)\,d\mu(x) + \mathfrak{E}(\mu)$. -/
noncomputable def externalFieldLogEnergy {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (V : E → ℝ) (μ : Measure E) : EReal :=
  ((∫⁻ x : E, ENNReal.ofReal (V x) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x : E, ENNReal.ofReal (-V x) ∂μ : ℝ≥0∞) : EReal) + logEnergyEReal μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.externalFieldLogEnergy`. -/
theorem externalFieldLogEnergy_def {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (V : E → ℝ) (μ : Measure E) :
    externalFieldLogEnergy V μ = ((∫⁻ x : E, ENNReal.ofReal (V x) ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ x : E, ENNReal.ofReal (-V x) ∂μ : ℝ≥0∞) : EReal) + logEnergyEReal μ := by rfl

/-- The real-valued external-field logarithmic energy `(externalFieldLogEnergy V μ).toReal`. -/
noncomputable def externalFieldLogEnergyReal {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (V : E → ℝ) (μ : Measure E) : ℝ := (externalFieldLogEnergy V μ).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.externalFieldLogEnergyReal`. -/
theorem externalFieldLogEnergyReal_def {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (V : E → ℝ) (μ : Measure E) :
    externalFieldLogEnergyReal V μ = (externalFieldLogEnergy V μ).toReal := by rfl

/-- `PaperLib.MeasureTheory.externalFieldLogEnergy` of the zero measure vanishes. -/
@[simp, grind =] theorem externalFieldLogEnergy_zero {E : Type*} [MetricSpace E]
    [MeasurableSpace E] (V : E → ℝ) : externalFieldLogEnergy V (0 : Measure E) = 0 := by
  simp [externalFieldLogEnergy_def]

/-- `PaperLib.MeasureTheory.externalFieldLogEnergyReal` of the zero measure vanishes. -/
@[simp, grind =] theorem externalFieldLogEnergyReal_zero {E : Type*} [MetricSpace E]
    [MeasurableSpace E] (V : E → ℝ) : externalFieldLogEnergyReal V (0 : Measure E) = 0 := by
  simp [externalFieldLogEnergyReal_def]

/-- `PaperLib.MeasureTheory.externalFieldLogEnergy` of a Dirac mass $\delta_a$ equals $\top$. -/
@[simp, grind =] theorem externalFieldLogEnergy_dirac {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (V : E → ℝ) (a : E) :
    externalFieldLogEnergy V (Measure.dirac a) = ⊤ := by
  rw [externalFieldLogEnergy_def, lintegral_dirac, lintegral_dirac, logEnergyEReal_dirac,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
  have hne : ((max (V a) 0 : ℝ) : EReal) - ((max (-V a) 0 : ℝ) : EReal) ≠ ⊥ := by
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  exact EReal.add_top_of_ne_bot hne

/-- `PaperLib.MeasureTheory.externalFieldLogEnergyReal` of a Dirac mass $\delta_a$ defaults to
`0`. -/
@[simp, grind =] theorem externalFieldLogEnergyReal_dirac {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (V : E → ℝ) (a : E) :
    externalFieldLogEnergyReal V (Measure.dirac a) = 0 := by
  simp [externalFieldLogEnergyReal_def]

/-- When `V` is `μ`-integrable, `externalFieldLogEnergy V μ` equals
`((∫ x, V x ∂μ : ℝ) : EReal) + logEnergyEReal μ`. -/
theorem externalFieldLogEnergy_eq_add_of_integrable {E : Type*} [MetricSpace E]
    [MeasurableSpace E] {V : E → ℝ} {μ : Measure E} (hV : Integrable V μ) :
    externalFieldLogEnergy V μ = ((∫ x : E, V x ∂μ : ℝ) : EReal) + logEnergyEReal μ := by
  have hVp : Integrable (fun x : E ↦ max (V x) 0) μ := hV.pos_part
  have hVn : Integrable (fun x : E ↦ max (-V x) 0) μ := hV.neg_part
  have hpart : ∀ (g : E → ℝ), Integrable (fun x : E ↦ max (g x) 0) μ →
      ∫⁻ x : E, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal (∫ x : E, max (g x) 0 ∂μ) := by
    intro g hg
    rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 ≤ g x
    · simp [max_eq_left hx]
    · have hle : g x ≤ 0 := (not_le.mp hx).le
      simp [max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
  have hsub : (∫ x : E, max (V x) 0 ∂μ) - (∫ x : E, max (-V x) 0 ∂μ) = ∫ x : E, V x ∂μ := by
    rw [← integral_sub hVp hVn]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ max_zero_sub_eq_self (V x))
  have hp_nn : 0 ≤ ∫ x : E, max (V x) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  have hn_nn : 0 ≤ ∫ x : E, max (-V x) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  rw [externalFieldLogEnergy_def, hpart V hVp, hpart (fun x ↦ -V x) hVn, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left hp_nn, max_eq_left hn_nn, ← EReal.coe_sub, hsub]

/-- When `V` is `μ`-integrable and `logEnergyEReal μ` is finite (`≠ ⊤` and `≠ ⊥`),
`externalFieldLogEnergyReal V μ = (∫ x, V x ∂μ) + logEnergyReal μ`. -/
theorem externalFieldLogEnergyReal_eq_add {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {V : E → ℝ} {μ : Measure E} (hV : Integrable V μ) (htop : logEnergyEReal μ ≠ ⊤)
    (hbot : logEnergyEReal μ ≠ ⊥) :
    externalFieldLogEnergyReal V μ = (∫ x : E, V x ∂μ) + logEnergyReal μ := by
  rw [externalFieldLogEnergyReal_def, externalFieldLogEnergy_eq_add_of_integrable hV,
    logEnergyReal_def, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) htop hbot,
    EReal.toReal_coe]

/-- The quadratically penalized extended-real logarithmic energy
$\mathfrak{F}_{c,\|\cdot\|^2}(\mu) = \mathfrak{F}_{c\|\cdot\|^2}(\mu)$, which equals
$(c\,m_{2,\infty}(\mu) : \overline{\mathbb{R}}) + \mathfrak{E}(\mu)$ for $c \ge 0$. -/
noncomputable abbrev quadraticallyPenalizedLogEnergy {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) (μ : Measure E) : EReal :=
  externalFieldLogEnergy (fun x : E ↦ c * ‖x‖ ^ 2) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergy`. -/
theorem quadraticallyPenalizedLogEnergy_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) (μ : Measure E) :
    quadraticallyPenalizedLogEnergy c μ = externalFieldLogEnergy (fun x : E ↦ c * ‖x‖ ^ 2) μ := by
  rfl

/-- For `0 ≤ c`, `quadraticallyPenalizedLogEnergy c μ` reduces to
`((ENNReal.ofReal c * secondMomentENNReal μ : ℝ≥0∞) : EReal) + logEnergyEReal μ`. -/
theorem quadraticallyPenalizedLogEnergy_eq_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {c : ℝ} (hc : 0 ≤ c) (μ : Measure E) :
    quadraticallyPenalizedLogEnergy c μ =
      ((ENNReal.ofReal c * secondMomentENNReal μ : ℝ≥0∞) : EReal) + logEnergyEReal μ := by
  have hneg : ∫⁻ x : E, ENNReal.ofReal (-(c * ‖x‖ ^ 2)) ∂μ = 0 := by
    simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (mul_nonneg hc (sq_nonneg _)))]
  have hpos : ∫⁻ x : E, ENNReal.ofReal (c * ‖x‖ ^ 2) ∂μ =
      ENNReal.ofReal c * secondMomentENNReal μ := by
    rw [secondMomentENNReal_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul hc]
  rw [quadraticallyPenalizedLogEnergy_def, externalFieldLogEnergy_def, hpos, hneg,
    EReal.coe_ennreal_zero, sub_zero]

/-- The real-valued quadratically penalized logarithmic energy. -/
noncomputable abbrev quadraticallyPenalizedLogEnergyReal {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) (μ : Measure E) : ℝ :=
  externalFieldLogEnergyReal (fun x : E ↦ c * ‖x‖ ^ 2) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergyReal`. -/
theorem quadraticallyPenalizedLogEnergyReal_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) (μ : Measure E) :
    quadraticallyPenalizedLogEnergyReal c μ = (quadraticallyPenalizedLogEnergy c μ).toReal := by rfl

/-- `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergy` of the zero measure vanishes. -/
theorem quadraticallyPenalizedLogEnergy_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) :
    quadraticallyPenalizedLogEnergy c (0 : Measure E) = 0 := by simp

/-- `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergyReal` of the zero measure vanishes. -/
theorem quadraticallyPenalizedLogEnergyReal_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) :
    quadraticallyPenalizedLogEnergyReal c (0 : Measure E) = 0 := by simp

/-- `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergy` of a Dirac mass equals `⊤`. -/
theorem quadraticallyPenalizedLogEnergy_dirac {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (c : ℝ) (a : E) :
    quadraticallyPenalizedLogEnergy c (Measure.dirac a) = ⊤ := by simp

/-- `PaperLib.MeasureTheory.quadraticallyPenalizedLogEnergyReal` of a Dirac mass defaults to
`0`. -/
theorem quadraticallyPenalizedLogEnergyReal_dirac {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (c : ℝ) (a : E) :
    quadraticallyPenalizedLogEnergyReal c (Measure.dirac a) = 0 := by simp

/-- Characterization of `quadraticallyPenalizedLogEnergy c μ = ⊥` for `0 ≤ c`. -/
theorem quadraticallyPenalizedLogEnergy_eq_bot_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {c : ℝ} (hc : 0 ≤ c) (μ : Measure E) :
    quadraticallyPenalizedLogEnergy c μ = ⊥ ↔ logEnergyEReal μ = ⊥ := by
  rw [quadraticallyPenalizedLogEnergy_eq_of_nonneg hc, EReal.add_eq_bot_iff,
    or_iff_right (EReal.coe_ennreal_ne_bot _)]

/-- Characterization of `quadraticallyPenalizedLogEnergy c μ = ⊤` for `0 < c`. -/
theorem quadraticallyPenalizedLogEnergy_eq_top_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {c : ℝ} (hc : 0 < c) (μ : Measure E) :
    quadraticallyPenalizedLogEnergy c μ = ⊤ ↔
      (secondMomentENNReal μ = ⊤ ∧ logEnergyEReal μ ≠ ⊥) ∨ logEnergyEReal μ = ⊤ := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [quadraticallyPenalizedLogEnergy_eq_of_nonneg hc.le, EReal.add_eq_top_iff,
    EReal.coe_ennreal_eq_top_iff, ENNReal.mul_eq_top]
  simp only [hc0, ENNReal.ofReal_ne_top, EReal.coe_ennreal_ne_bot, ne_eq, not_false_eq_true,
    true_and, false_and, or_false]

/-- Under `logEnergyEReal μ ≠ ⊥` and `0 < c`, `quadraticallyPenalizedLogEnergy c μ = ⊤` holds
if and only if `secondMomentENNReal μ = ⊤ ∨ logEnergyEReal μ = ⊤`. -/
theorem quadraticallyPenalizedLogEnergy_eq_top_iff_of_ne_bot {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {c : ℝ} (hc : 0 < c) {μ : Measure E} (hbot : logEnergyEReal μ ≠ ⊥) :
    quadraticallyPenalizedLogEnergy c μ = ⊤ ↔
      secondMomentENNReal μ = ⊤ ∨ logEnergyEReal μ = ⊤ := by
  rw [quadraticallyPenalizedLogEnergy_eq_top_iff hc, and_iff_left hbot]

/-- Under finite second moment and `0 ≤ c`, `quadraticallyPenalizedLogEnergy c μ = ⊤` holds if
and only if `logEnergyEReal μ = ⊤`. -/
theorem quadraticallyPenalizedLogEnergy_eq_top_iff_of_integrable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {c : ℝ} (hc : 0 ≤ c) {μ : Measure E}
    (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    quadraticallyPenalizedLogEnergy c μ = ⊤ ↔ logEnergyEReal μ = ⊤ := by
  have hfin : ((ENNReal.ofReal c * secondMomentENNReal μ : ℝ≥0∞) : EReal) ≠ ⊤ := by
    rw [secondMomentENNReal_eq_ofReal_secondMoment hm2, ne_eq, EReal.coe_ennreal_eq_top_iff]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [quadraticallyPenalizedLogEnergy_eq_of_nonneg hc, EReal.add_eq_top_iff,
    or_iff_right (fun h ↦ hfin h.1), and_iff_right (EReal.coe_ennreal_ne_bot _)]

/-- Under finite second moment, `quadraticallyPenalizedLogEnergy c μ` equals
`((c * secondMoment μ : ℝ) : EReal) + logEnergyEReal μ`. -/
theorem quadraticallyPenalizedLogEnergy_eq_add_of_integrable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) {μ : Measure E} (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    quadraticallyPenalizedLogEnergy c μ =
      ((c * secondMoment μ : ℝ) : EReal) + logEnergyEReal μ := by
  rw [quadraticallyPenalizedLogEnergy_def,
    externalFieldLogEnergy_eq_add_of_integrable (hm2.const_mul c), integral_const_mul,
    secondMoment_def]

/-- Under finite second moment and finite `logEnergyEReal μ`,
`quadraticallyPenalizedLogEnergyReal c μ = c * secondMoment μ + logEnergyReal μ`. -/
theorem quadraticallyPenalizedLogEnergyReal_eq_add {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) {μ : Measure E} (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    (htop : logEnergyEReal μ ≠ ⊤) (hbot : logEnergyEReal μ ≠ ⊥) :
    quadraticallyPenalizedLogEnergyReal c μ = c * secondMoment μ + logEnergyReal μ := by
  rw [quadraticallyPenalizedLogEnergyReal_def,
    quadraticallyPenalizedLogEnergy_eq_add_of_integrable c hm2, logEnergyReal_def,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) htop hbot, EReal.toReal_coe]

/-- The quadratically penalized logarithmic energy on $\mathbb{R}$,
$\mathfrak{F}_{\mathbb{R}}(\mu) = \tfrac{1}{2} m_{2,\infty}(\mu) + \mathfrak{E}(\mu)$. -/
noncomputable abbrev penalizedLogEnergyR (μ : Measure ℝ) : EReal :=
  quadraticallyPenalizedLogEnergy (2⁻¹ : ℝ) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.penalizedLogEnergyR`. -/
theorem penalizedLogEnergyR_def (μ : Measure ℝ) :
    penalizedLogEnergyR μ = ((2⁻¹ * secondMomentENNReal μ : ℝ≥0∞) : EReal) + logEnergyEReal μ := by
  dsimp only [penalizedLogEnergyR]
  rw [quadraticallyPenalizedLogEnergy_eq_of_nonneg (by norm_num),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- The quadratically penalized logarithmic energy on $\mathbb{C}$,
$\mathfrak{F}_{\mathbb{C}}(\mu) = m_{2,\infty}(\mu) + \mathfrak{E}(\mu)$. -/
noncomputable abbrev penalizedLogEnergyC (μ : Measure ℂ) : EReal :=
  quadraticallyPenalizedLogEnergy (1 : ℝ) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.penalizedLogEnergyC`. -/
theorem penalizedLogEnergyC_def (μ : Measure ℂ) :
    penalizedLogEnergyC μ = (secondMomentENNReal μ : EReal) + logEnergyEReal μ := by
  dsimp only [penalizedLogEnergyC]
  rw [quadraticallyPenalizedLogEnergy_eq_of_nonneg zero_le_one, ENNReal.ofReal_one, one_mul]

/-- The real-valued quadratically penalized logarithmic energy on $\mathbb{R}$. -/
noncomputable abbrev penalizedLogEnergyRReal (μ : Measure ℝ) : ℝ :=
  quadraticallyPenalizedLogEnergyReal (2⁻¹ : ℝ) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.penalizedLogEnergyRReal`. -/
theorem penalizedLogEnergyRReal_def (μ : Measure ℝ) :
    penalizedLogEnergyRReal μ = (penalizedLogEnergyR μ).toReal := by rfl

/-- The real-valued quadratically penalized logarithmic energy on $\mathbb{C}$. -/
noncomputable abbrev penalizedLogEnergyCReal (μ : Measure ℂ) : ℝ :=
  quadraticallyPenalizedLogEnergyReal (1 : ℝ) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.penalizedLogEnergyCReal`. -/
theorem penalizedLogEnergyCReal_def (μ : Measure ℂ) :
    penalizedLogEnergyCReal μ = (penalizedLogEnergyC μ).toReal := by rfl

/-- `PaperLib.MeasureTheory.penalizedLogEnergyR` of the zero measure vanishes. -/
theorem penalizedLogEnergyR_zero : penalizedLogEnergyR (0 : Measure ℝ) = 0 := by simp

/-- `PaperLib.MeasureTheory.penalizedLogEnergyC` of the zero measure vanishes. -/
theorem penalizedLogEnergyC_zero : penalizedLogEnergyC (0 : Measure ℂ) = 0 := by simp

/-- `PaperLib.MeasureTheory.penalizedLogEnergyRReal` of the zero measure vanishes. -/
theorem penalizedLogEnergyRReal_zero : penalizedLogEnergyRReal (0 : Measure ℝ) = 0 := by simp

/-- `PaperLib.MeasureTheory.penalizedLogEnergyCReal` of the zero measure vanishes. -/
theorem penalizedLogEnergyCReal_zero : penalizedLogEnergyCReal (0 : Measure ℂ) = 0 := by simp

/-- `PaperLib.MeasureTheory.penalizedLogEnergyR` of a Dirac mass $\delta_a$ equals $\top$. -/
theorem penalizedLogEnergyR_dirac (a : ℝ) : penalizedLogEnergyR (Measure.dirac a) = ⊤ := by simp

/-- `PaperLib.MeasureTheory.penalizedLogEnergyC` of a Dirac mass $\delta_a$ equals $\top$. -/
theorem penalizedLogEnergyC_dirac (a : ℂ) : penalizedLogEnergyC (Measure.dirac a) = ⊤ := by simp

/-- Characterization of `penalizedLogEnergyR μ = ⊤`. -/
theorem penalizedLogEnergyR_eq_top_iff (μ : Measure ℝ) :
    penalizedLogEnergyR μ = ⊤ ↔
      (secondMomentENNReal μ = ⊤ ∧ logEnergyEReal μ ≠ ⊥) ∨ logEnergyEReal μ = ⊤ :=
  quadraticallyPenalizedLogEnergy_eq_top_iff (by norm_num) μ

/-- Under `logEnergyEReal μ ≠ ⊥`, characterization of `penalizedLogEnergyR μ = ⊤` via
`secondMomentENNReal μ = ⊤ ∨ logEnergyEReal μ = ⊤`. -/
theorem penalizedLogEnergyR_eq_top_iff_of_ne_bot {μ : Measure ℝ} (hbot : logEnergyEReal μ ≠ ⊥) :
    penalizedLogEnergyR μ = ⊤ ↔ secondMomentENNReal μ = ⊤ ∨ logEnergyEReal μ = ⊤ :=
  quadraticallyPenalizedLogEnergy_eq_top_iff_of_ne_bot (by norm_num) hbot

/-- Under finite second moment, `penalizedLogEnergyR μ = ⊤ ↔ logEnergyEReal μ = ⊤`. -/
theorem penalizedLogEnergyR_eq_top_iff_of_integrable {μ : Measure ℝ}
    (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    penalizedLogEnergyR μ = ⊤ ↔ logEnergyEReal μ = ⊤ :=
  quadraticallyPenalizedLogEnergy_eq_top_iff_of_integrable (by norm_num)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hm2)

/-- Characterization of `penalizedLogEnergyR μ = ⊥` via `logEnergyEReal μ = ⊥`. -/
theorem penalizedLogEnergyR_eq_bot_iff (μ : Measure ℝ) :
    penalizedLogEnergyR μ = ⊥ ↔ logEnergyEReal μ = ⊥ :=
  quadraticallyPenalizedLogEnergy_eq_bot_iff (by norm_num) μ

/-- Characterization of `penalizedLogEnergyC μ = ⊤`. -/
theorem penalizedLogEnergyC_eq_top_iff (μ : Measure ℂ) :
    penalizedLogEnergyC μ = ⊤ ↔
      (secondMomentENNReal μ = ⊤ ∧ logEnergyEReal μ ≠ ⊥) ∨ logEnergyEReal μ = ⊤ :=
  quadraticallyPenalizedLogEnergy_eq_top_iff zero_lt_one μ

/-- Under `logEnergyEReal μ ≠ ⊥`, characterization of `penalizedLogEnergyC μ = ⊤` via
`secondMomentENNReal μ = ⊤ ∨ logEnergyEReal μ = ⊤`. -/
theorem penalizedLogEnergyC_eq_top_iff_of_ne_bot {μ : Measure ℂ} (hbot : logEnergyEReal μ ≠ ⊥) :
    penalizedLogEnergyC μ = ⊤ ↔ secondMomentENNReal μ = ⊤ ∨ logEnergyEReal μ = ⊤ :=
  quadraticallyPenalizedLogEnergy_eq_top_iff_of_ne_bot zero_lt_one hbot

/-- Under finite second moment, `penalizedLogEnergyC μ = ⊤ ↔ logEnergyEReal μ = ⊤`. -/
theorem penalizedLogEnergyC_eq_top_iff_of_integrable {μ : Measure ℂ}
    (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    penalizedLogEnergyC μ = ⊤ ↔ logEnergyEReal μ = ⊤ :=
  quadraticallyPenalizedLogEnergy_eq_top_iff_of_integrable zero_le_one hm2

/-- Characterization of `penalizedLogEnergyC μ = ⊥` via `logEnergyEReal μ = ⊥`. -/
theorem penalizedLogEnergyC_eq_bot_iff (μ : Measure ℂ) :
    penalizedLogEnergyC μ = ⊥ ↔ logEnergyEReal μ = ⊥ :=
  quadraticallyPenalizedLogEnergy_eq_bot_iff zero_le_one μ

/-- Under finite second moment on `ℝ`, `penalizedLogEnergyR μ` equals
`((2⁻¹ * secondMoment μ : ℝ) : EReal) + logEnergyEReal μ`. -/
theorem penalizedLogEnergyR_eq_add_of_integrable {μ : Measure ℝ}
    (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    penalizedLogEnergyR μ = ((2⁻¹ * secondMoment μ : ℝ) : EReal) + logEnergyEReal μ :=
  quadraticallyPenalizedLogEnergy_eq_add_of_integrable (2⁻¹ : ℝ)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hm2)

/-- Under finite second moment on `ℂ`, `penalizedLogEnergyC μ` equals
`((secondMoment μ : ℝ) : EReal) + logEnergyEReal μ`. -/
theorem penalizedLogEnergyC_eq_add_of_integrable {μ : Measure ℂ}
    (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    penalizedLogEnergyC μ = ((secondMoment μ : ℝ) : EReal) + logEnergyEReal μ := by
  simpa only [one_mul] using quadraticallyPenalizedLogEnergy_eq_add_of_integrable (1 : ℝ) hm2

/-- `PaperLib.MeasureTheory.penalizedLogEnergyRReal μ` equals `(penalizedLogEnergyR μ).toReal`. -/
theorem penalizedLogEnergyRReal_eq_toReal (μ : Measure ℝ) :
    penalizedLogEnergyRReal μ = (penalizedLogEnergyR μ).toReal := by rfl

/-- `PaperLib.MeasureTheory.penalizedLogEnergyCReal μ` equals `(penalizedLogEnergyC μ).toReal`. -/
theorem penalizedLogEnergyCReal_eq_toReal (μ : Measure ℂ) :
    penalizedLogEnergyCReal μ = (penalizedLogEnergyC μ).toReal := by rfl

/-- Under finite second moment and finite `logEnergyEReal μ` on `ℝ`,
`penalizedLogEnergyRReal μ = 2⁻¹ * secondMoment μ + logEnergyReal μ`. -/
theorem penalizedLogEnergyRReal_eq_add {μ : Measure ℝ} (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (htop : logEnergyEReal μ ≠ ⊤) (hbot : logEnergyEReal μ ≠ ⊥) :
    penalizedLogEnergyRReal μ = 2⁻¹ * secondMoment μ + logEnergyReal μ :=
  quadraticallyPenalizedLogEnergyReal_eq_add (2⁻¹ : ℝ)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hm2) htop hbot

/-- Under finite second moment and finite `logEnergyEReal μ` on `ℂ`,
`penalizedLogEnergyCReal μ = secondMoment μ + logEnergyReal μ`. -/
theorem penalizedLogEnergyCReal_eq_add {μ : Measure ℂ} (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ)
    (htop : logEnergyEReal μ ≠ ⊤) (hbot : logEnergyEReal μ ≠ ⊥) :
    penalizedLogEnergyCReal μ = secondMoment μ + logEnergyReal μ := by
  simpa only [one_mul] using quadraticallyPenalizedLogEnergyReal_eq_add (1 : ℝ) hm2 htop hbot

/-- The extended collision mass $\mathrm{Col}(\mu) = \sum_{a \in \alpha} \mu(\{a\})^2$ of a
measure $\mu$ in $[0, \infty]$. -/
noncomputable def collisionMass {α : Type*} [MeasurableSpace α] (μ : Measure α) : ℝ≥0∞ :=
  ∑' a : α, (μ {a}) ^ 2

/-- Definitional unfolding of `PaperLib.MeasureTheory.collisionMass`. -/
theorem collisionMass_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    collisionMass μ = ∑' a : α, (μ {a}) ^ 2 := by rfl

/-- The real-valued coercion `(collisionMass μ).toReal`. -/
noncomputable def collisionMassReal {α : Type*} [MeasurableSpace α] (μ : Measure α) : ℝ :=
  (collisionMass μ).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.collisionMassReal`. -/
theorem collisionMassReal_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    collisionMassReal μ = (collisionMass μ).toReal := by rfl

/-- The collision mass of the zero measure vanishes. -/
@[simp, grind =] theorem collisionMass_zero {α : Type*} [MeasurableSpace α] :
    collisionMass (0 : Measure α) = 0 := by simp [collisionMass_def]

/-- The real collision mass of the zero measure vanishes. -/
@[simp, grind =] theorem collisionMassReal_zero {α : Type*} [MeasurableSpace α] :
    collisionMassReal (0 : Measure α) = 0 := by simp [collisionMassReal_def]

/-- The real collision mass of any measure is nonnegative. -/
theorem collisionMassReal_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    0 ≤ collisionMassReal μ := ENNReal.toReal_nonneg

/-- The collision mass of a Dirac mass $\delta_a$ equals $1$. -/
@[simp, grind =] theorem collisionMass_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) : collisionMass (Measure.dirac a) = 1 := by
  classical
  rw [collisionMass_def, tsum_eq_single a]
  · simp
  · intro b hb; simp [hb]

/-- The real collision mass of a Dirac mass $\delta_a$ equals $1$. -/
@[simp, grind =] theorem collisionMassReal_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) : collisionMassReal (Measure.dirac a) = 1 := by
  simp [collisionMassReal_def]

/-- Upper bound `collisionMass μ ≤ (μ Set.univ) ^ 2` when singletons are measurable. -/
theorem collisionMass_le_sq_univ {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) : collisionMass μ ≤ (μ Set.univ) ^ 2 := by
  classical
  rw [collisionMass_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hsum_sq : ∑ a ∈ s, (μ {a}) ^ 2 ≤ (∑ a ∈ s, μ {a}) ^ 2 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      calc (μ {a}) ^ 2 + ∑ x ∈ s, (μ {x}) ^ 2
          ≤ (μ {a}) ^ 2 + (∑ x ∈ s, μ {x}) ^ 2 := add_le_add le_rfl ih
        _ ≤ (μ {a}) ^ 2 + 2 * μ {a} * (∑ x ∈ s, μ {x}) + (∑ x ∈ s, μ {x}) ^ 2 := by
            rw [add_assoc]; exact add_le_add le_rfl le_add_self
  have hsum_le : ∑ a ∈ s, μ {a} ≤ μ Set.univ := by
    calc ∑ a ∈ s, μ {a} = μ (⋃ a ∈ s, ({a} : Set α)) := by
          rw [measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
            fun _ _ ↦ measurableSet_singleton _]
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  exact hsum_sq.trans (pow_le_pow_left' hsum_le 2)

/-- For a finite measure with measurable singletons, `collisionMass μ ≠ ⊤`. -/
theorem collisionMass_ne_top {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] : collisionMass μ ≠ ⊤ :=
  ((collisionMass_le_sq_univ μ).trans_lt (ENNReal.pow_lt_top (measure_lt_top μ Set.univ))).ne

/-- For a finite measure with measurable singletons, `collisionMass μ < ⊤`. -/
theorem collisionMass_lt_top {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] : collisionMass μ < ⊤ := (collisionMass_ne_top μ).lt_top

/-- When `μ (s : Set α)ᶜ = 0` for a finite set `s : Finset α`,
`PaperLib.MeasureTheory.collisionMass μ` reduces to `∑ a ∈ s, (μ {a}) ^ 2`. -/
theorem collisionMass_eq_sum_of_compl_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset α} (hμ : μ (s : Set α)ᶜ = 0) : collisionMass μ = ∑ a ∈ s, (μ {a}) ^ 2 := by
  rw [collisionMass_def]
  exact tsum_eq_sum fun a ha ↦ by simp [measure_mono_null (Set.singleton_subset_iff.mpr ha) hμ]

/-- When `μ (s : Set α)ᶜ = 0` for a finite set `s : Finset α` and `μ` is finite,
`PaperLib.MeasureTheory.collisionMassReal μ` reduces to `∑ a ∈ s, (μ.real {a}) ^ 2`. -/
theorem collisionMassReal_eq_sum_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Finset α} (hμ : μ (s : Set α)ᶜ = 0) :
    collisionMassReal μ = ∑ a ∈ s, (μ.real {a}) ^ 2 := by
  rw [collisionMassReal_def, collisionMass_eq_sum_of_compl_eq_zero hμ,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.pow_ne_top (measure_ne_top μ {a})]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [Measure.real, ENNReal.toReal_pow]

/-- For a finite measure with measurable singletons, `a ↦ (μ.real {a}) ^ 2` is summable. -/
theorem summable_measureReal_sq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] : Summable (fun a : α ↦ (μ.real {a}) ^ 2) := by
  simpa only [Measure.real, ENNReal.toReal_pow] using
    ENNReal.summable_toReal (collisionMass_ne_top μ)

/-- For a finite measure with measurable singletons, `collisionMassReal μ` equals
`∑' a : α, (μ.real {a}) ^ 2`. -/
theorem collisionMassReal_eq_tsum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    collisionMassReal μ = ∑' a : α, (μ.real {a}) ^ 2 := by
  rw [collisionMassReal_def, collisionMass_def, ENNReal.tsum_toReal_eq fun a ↦
    ne_top_of_tsum_ne_top (collisionMass_ne_top μ) a]
  exact tsum_congr fun a ↦ by simp [Measure.real, ENNReal.toReal_pow]

/-- On any infinite type, the counting measure has infinite collision mass `⊤`. -/
theorem collisionMass_count {α : Type*} [Infinite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : collisionMass (Measure.count : Measure α) = ⊤ := by
  rw [collisionMass_def]; refine top_le_iff.mp ?_; rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n ↦ ?_
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α n
  calc (n : ℝ≥0∞) = ∑ _a ∈ s, (1 : ℝ≥0∞) := by simp [hs]
    _ = ∑ a ∈ s, ((Measure.count : Measure α) {a}) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by simp
    _ ≤ ∑' a : α, ((Measure.count : Measure α) {a}) ^ 2 := sum_le_tsum s

/-- An infinite-mass atom yields collision mass `⊤`. -/
theorem collisionMass_top_smul_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) : collisionMass ((⊤ : ℝ≥0∞) • Measure.dirac a) = ⊤ := by
  rw [collisionMass_def]; refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = (((⊤ : ℝ≥0∞) • Measure.dirac a) {a}) ^ 2 := by simp
    _ ≤ ∑' x : α, (((⊤ : ℝ≥0∞) • Measure.dirac a) {x}) ^ 2 :=
        le_tsum (fun x ↦ (((⊤ : ℝ≥0∞) • Measure.dirac a) {x}) ^ 2) a

/-! ### Part 2: Second-moment bound on the negative part -/

end PaperLib.MeasureTheory

namespace PaperLib.Real

/-- For every `r ≥ 0`, `Real.posLog r ≤ r ^ 2 / 2`. -/
theorem posLog_le_half_sq (r : ℝ) (hr : 0 ≤ r) : Real.posLog r ≤ r ^ 2 / 2 := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [(Real.posLog_eq_zero_iff r).mpr (by rwa [abs_of_nonneg hr])]
    positivity
  · rw [Real.posLog_eq_log (by rw [abs_of_nonneg hr]; exact hr1.le)]
    have hlog_sq : 2 * Real.log r ≤ r ^ 2 - 1 := by
      simpa [Real.log_pow] using Real.log_le_sub_one_of_pos (sq_pos_of_pos (zero_lt_one.trans hr1))
    linarith

end PaperLib.Real

namespace PaperLib.MeasureTheory

private lemma dist_sq_le_two_mul_sq_add_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    (dist x y) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hd : dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le x y
  have hsq1 : (dist x y) ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  have hsq2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact hsq1.trans hsq2

/-- Pointwise quadratic upper bound `Real.posLog (dist x y) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem posLog_dist_le_sq_add_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    Real.posLog (dist x y) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 : Real.posLog (dist x y) ≤ (dist x y) ^ 2 / 2 :=
    PaperLib.Real.posLog_le_half_sq (dist x y) dist_nonneg
  linarith [dist_sq_le_two_mul_sq_add_sq x y]

/-- Pointwise bound `Real.posLog (dist x y) ≤ (1 / 2) * Real.log 2 + (1 / 2) * ‖x‖ ^ 2 +
(1 / 2) * ‖y‖ ^ 2`. -/
theorem posLog_dist_le_half_log_two_add {E : Type*} [NormedAddCommGroup E] (x y : E) :
    Real.posLog (dist x y) ≤ (1 / 2) * Real.log 2 + (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 := by
  have hsq : (dist x y) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := dist_sq_le_two_mul_sq_add_sq x y
  have h2pos : 2 * Real.posLog (dist x y) = Real.posLog ((dist x y) ^ 2) := by simp
  have hle1 : Real.posLog ((dist x y) ^ 2) ≤ Real.posLog (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
    Real.posLog_le_posLog (by linarith [sq_nonneg (dist x y)]) hsq
  have hle2 : Real.posLog (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ≤
      Real.posLog 2 + Real.posLog (‖x‖ ^ 2 + ‖y‖ ^ 2) := Real.posLog_mul
  have hlog2 : Real.posLog 2 = Real.log 2 := Real.posLog_eq_log (by norm_num)
  have hle3 : Real.posLog (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
    (Real.posLog_le_abs _).trans_eq (abs_of_nonneg (by positivity))
  linarith

private lemma logEnergyNeg_le_of_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpt : ∀ x y : E, Real.posLog (dist x y) ≤ a + b * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) :
    logEnergyNeg μ ≤ ENNReal.ofReal (a + 2 * b * secondMoment μ) := by
  let g : E × E → ℝ := fun p ↦ a + b * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2
  have hg_int : Integrable g (μ.prod μ) :=
    ((integrable_const a).add ((hm2.comp_fst μ).const_mul b)).add ((hm2.comp_snd μ).const_mul b)
  have hg_nn : 0 ≤ᵐ[μ.prod μ] g := Eventually.of_forall fun _ ↦ by positivity
  have hint_eq : ∫ p : E × E, g p ∂(μ.prod μ) = a + 2 * b * secondMoment μ := by
    rw [integral_prod g hg_int]
    have hinner : ∀ x : E, ∫ y : E, g (x, y) ∂μ = a + b * ‖x‖ ^ 2 + b * secondMoment μ := fun x ↦ by
      dsimp only [g]
      rw [integral_add (integrable_const _) (hm2.const_mul b), integral_const, integral_const_mul]
      simp [Measure.real, secondMoment_def]
    simp_rw [hinner]
    have h1 : Integrable (fun x : E ↦ a + b * ‖x‖ ^ 2) μ :=
      (integrable_const a).add (hm2.const_mul b)
    rw [integral_add h1 (integrable_const _), integral_add (integrable_const a) (hm2.const_mul b),
      integral_const, integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, secondMoment_def]
    ring
  rw [logEnergyNeg_def, ← hint_eq, ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  refine lintegral_mono fun p ↦ ?_
  rw [logPosKernel_def]
  exact ENNReal.ofReal_le_ofReal (hpt p.1 p.2)

/-- For a probability measure `μ` with finite second moment on a second-countable normed group,
`logEnergyNeg μ ≤ ENNReal.ofReal (2 * secondMoment μ)`. -/
theorem logEnergyNeg_le_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    logEnergyNeg μ ≤ ENNReal.ofReal (2 * secondMoment μ) := by
  simpa using logEnergyNeg_le_of_bound μ hm2 (a := 0) (b := 1) le_rfl zero_le_one
    (fun x y ↦ by simpa using posLog_dist_le_sq_add_sq x y)

/-- For a probability measure `μ` with finite second moment on a second-countable normed group,
`logEnergyNeg μ ≤ ENNReal.ofReal ((1 / 2) * Real.log 2 + secondMoment μ)`. -/
theorem logEnergyNeg_le_half_log_two_add_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    logEnergyNeg μ ≤ ENNReal.ofReal ((1 / 2) * Real.log 2 + secondMoment μ) := by
  have hlog2 : 0 ≤ (1 / 2 : ℝ) * Real.log 2 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  simpa using logEnergyNeg_le_of_bound μ hm2 hlog2 (by norm_num) posLog_dist_le_half_log_two_add

/-- Under finite second moment, `PaperLib.MeasureTheory.logEnergyNeg μ` is finite (`< ⊤`). -/
theorem logEnergyNeg_lt_top_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    logEnergyNeg μ < ⊤ :=
  (logEnergyNeg_le_of_integrable_norm_sq μ hm2).trans_lt ENNReal.ofReal_lt_top

/-- Whenever `PaperLib.MeasureTheory.logEnergyNeg μ ≠ ⊤`,
`PaperLib.MeasureTheory.logEnergyEReal μ ≠ ⊥`. -/
theorem logEnergyEReal_ne_bot_of_logEnergyNeg_ne_top {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} (hneg : logEnergyNeg μ ≠ ⊤) : logEnergyEReal μ ≠ ⊥ := by
  rw [logEnergyEReal_def, sub_eq_add_neg, ne_eq, EReal.add_eq_bot_iff, EReal.neg_eq_bot_iff,
    EReal.coe_ennreal_eq_top_iff]
  push Not
  exact ⟨EReal.coe_ennreal_ne_bot _, hneg⟩

private lemma logEnergyEReal_ne_top_of_logEnergyPos_ne_top {E : Type*} [MetricSpace E]
    [MeasurableSpace E] {μ : Measure E} (hpos : logEnergyPos μ ≠ ⊤) : logEnergyEReal μ ≠ ⊤ := by
  rw [logEnergyEReal_def, sub_eq_add_neg, ne_eq, EReal.add_eq_top_iff]
  push Not
  exact ⟨fun h ↦ absurd (EReal.coe_ennreal_eq_top_iff.mp h) hpos,
    fun _ h ↦ absurd (EReal.neg_eq_top_iff.mp h) (EReal.coe_ennreal_ne_bot _)⟩

/-- Under finite second moment, `PaperLib.MeasureTheory.logEnergyEReal μ` never equals `⊥`. -/
theorem logEnergyEReal_ne_bot_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    logEnergyEReal μ ≠ ⊥ :=
  logEnergyEReal_ne_bot_of_logEnergyNeg_ne_top (logEnergyNeg_lt_top_of_integrable_norm_sq μ hm2).ne

/-! ### Part 3: Bounded-density finiteness and integral representation -/

/-- If `μ` has density `ENNReal.ofReal (f x)` with respect to `volume` and `f ≤ M` almost
everywhere, then `μ ≤ ENNReal.ofReal M • volume`. -/
theorem le_ofReal_smul_volume_of_withDensity {E : Type*} [MeasureSpace E] {μ : Measure E}
    {f : E → ℝ} {M : ℝ} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : ∀ᵐ x ∂volume, f x ≤ M) : μ ≤ ENNReal.ofReal M • volume := by
  rw [hμ, ← withDensity_const (ENNReal.ofReal M)]
  exact withDensity_mono (hf.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

/-- The Lebesgue integral of `logInvKernel 0` over the unit interval `Metric.ball (0 : ℝ) 1`
equals `ENNReal.ofReal 2`. -/
theorem lintegral_logInvKernel_real_ball :
    ∫⁻ u in Metric.ball (0 : ℝ) 1, logInvKernel (0 : ℝ) u = ENNReal.ofReal 2 := by
  have hball : Metric.ball (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by ext u; simp [abs_lt]
  have hint_eq : ∫ u in Set.Ioo (-1 : ℝ) 1, -Real.log u = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_neg, integral_log]
    norm_num
  have hint_on : IntegrableOn (fun u : ℝ ↦ -Real.log u) (Set.Ioo (-1 : ℝ) 1) volume :=
    (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).neg.1.mono_set
      Set.Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (fun u : ℝ ↦ -Real.log u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [← Real.log_abs]
    exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩))
  rw [hball, ← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_on hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ne _ 0] with u hu hu0
  have h1lt : 1 < |u|⁻¹ := (one_lt_inv₀ (abs_pos.mpr hu0)).mpr (abs_lt.mpr hu)
  rw [logInvKernel_of_ne hu0.symm, Real.dist_eq, zero_sub, abs_neg,
    Real.posLog_eq_log (by rw [abs_of_nonneg (inv_nonneg.mpr (abs_nonneg u))]; exact h1lt.le),
    Real.log_inv, Real.log_abs]

/-- The Lebesgue integral of `logInvKernel 0` over the complex unit disk `Metric.ball (0 : ℂ) 1`
equals `ENNReal.ofReal (Real.pi / 2)`. -/
theorem lintegral_logInvKernel_complex_ball :
    ∫⁻ u in Metric.ball (0 : ℂ) 1, logInvKernel (0 : ℂ) u = ENNReal.ofReal (Real.pi / 2) := by
  let F : ℝ → ℝ := fun r ↦ r ^ 2 / 4 - r ^ 2 * Real.log r / 2
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (-(r * Real.log r)) r := fun r ↦ by
    by_cases hr : r = 0
    · subst hr; rw [hasDerivAt_iff_tendsto_slope_zero]
      have hslope : (fun t : ℝ ↦ t⁻¹ • (F (0 + t) - F 0)) =
          fun t : ℝ ↦ t / 4 - t * Real.log t / 2 := by
        ext t; by_cases ht : t = 0
        · simp [ht, F]
        · rw [zero_add, smul_eq_mul]; dsimp only [F]; field_simp [ht]; ring
      rw [hslope]
      have hcont : Continuous fun t : ℝ ↦ t / 4 - t * Real.log t / 2 :=
        (continuous_id.div_const 4).sub (Real.continuous_mul_log.div_const 2)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      convert (hpow.div_const 4).sub ((hpow.mul (Real.hasDerivAt_log hr)).div_const 2) using 1
      field_simp [hr]; ring
  have hlint_r : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-(r * Real.log r)) =
      ENNReal.ofReal (1 / 4) := by
    have h_ioo : ∫ r in Set.Ioo (0 : ℝ) 1, -(r * Real.log r) = 1 / 4 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF_deriv r)
          (Real.continuous_mul_log.neg.intervalIntegrable 0 1)]
      simp only [F]; norm_num
    have h_int : IntegrableOn (fun r : ℝ ↦ -(r * Real.log r)) (Set.Ioo (0 : ℝ) 1) volume :=
      Real.continuous_mul_log.neg.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun r : ℝ ↦ -(r * Real.log r)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1.le (Real.log_nonpos hr.1.le hr.2.le))
    rw [← h_ioo, ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  have h_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (Metric.ball (0 : ℂ) 1).indicator (logInvKernel (0 : ℂ)) (Complex.polarCoord.symm p))
      (B.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (-(p.1 * Real.log p.1)))
      polarCoord.target := by
    intro p hp; dsimp only
    have hp1_pos : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos]
    have hne : (0 : ℂ) ≠ Complex.polarCoord.symm p := fun h0 ↦ by
      have hzn : ‖Complex.polarCoord.symm p‖ = 0 := by rw [← h0, norm_zero]
      linarith
    by_cases hp1 : p.1 < 1
    · have hpB : p ∈ B := ⟨⟨hp1_pos, hp1⟩, hp.2⟩
      have hpball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hp1
      rw [Set.indicator_of_mem hpball, Set.indicator_of_mem hpB,
        logInvKernel_of_ne hne, dist_zero_left, hnorm, smul_eq_mul, Real.posLog_eq_log (by
          rw [abs_of_nonneg (inv_nonneg.mpr hp1_pos.le)]
          exact ((one_lt_inv₀ hp1_pos).mpr hp1).le),
        Real.log_inv, ← ENNReal.ofReal_mul hp1_pos.le]
      congr 1; ring
    · push Not at hp1
      have hpball : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hnorm, not_lt]; exact hp1
      rw [Set.indicator_of_notMem hpball,
        Set.indicator_of_notMem (fun h : p ∈ B ↦ hp1.not_gt h.1.2), smul_zero]
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hB_sub : B ⊆ polarCoord.target := fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  have hmeas_int : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (-(p.1 * Real.log p.1))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_mul_log.neg.comp continuous_fst).measurable
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun htarget_meas h_eq,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_left.mpr hB_sub, Measure.volume_eq_prod]
  dsimp only [B]
  rw [setLIntegral_prod _ hmeas_int.aemeasurable]
  simp_rw [setLIntegral_const, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hlint_r, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma lintegral_logInvKernel_eq_ball {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddLeftInvariant]
    (x : E) :
    ∫⁻ y : E, logInvKernel x y = ∫⁻ u in Metric.ball (0 : E) 1, logInvKernel (0 : E) u := by
  rw [← lintegral_add_left_eq_self (fun y : E ↦ logInvKernel x y) x]
  have hcongr : (fun u : E ↦ logInvKernel x (x + u)) = fun u : E ↦ logInvKernel (0 : E) u := by
    ext u
    by_cases hu : u = 0
    · subst hu; simp
    · have hne : x ≠ x + u := fun h ↦ hu (by simpa using h.symm)
      rw [logInvKernel_of_ne hne, logInvKernel_of_ne (Ne.symm hu), dist_eq_norm, dist_eq_norm,
        sub_add_cancel_left, zero_sub, norm_neg]
  rw [hcongr, ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Metric.ball (0 : E) 1
  · simp [Set.indicator_of_mem hu]
  · simp only [Set.indicator_of_notMem hu, Metric.mem_ball, dist_zero_right, not_lt] at hu ⊢
    exact logInvKernel_eq_zero_of_one_le_dist (by simpa [dist_zero_right] using hu)

private lemma ae_ne_prod_of_nullSingletonClass {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) [SFinite μ]
    [NullSingletonClass μ] : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
  have hdiag : (μ.prod μ) {p : E × E | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left
        (isClosed_eq continuous_fst continuous_snd).measurableSet)]
    refine Eventually.of_forall fun x ↦ ?_
    change μ (Prod.mk x ⁻¹' {p : E × E | p.1 = p.2}) = 0
    rw [show Prod.mk x ⁻¹' {p : E × E | p.1 = p.2} = {x} from by ext y; simp [eq_comm],
      measure_singleton]
  exact mem_ae_iff.mpr (by simpa [Set.compl_def])

private lemma logEnergyEReal_eq_integral_of_finite {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : logEnergyPos μ < ⊤) (hneg : logEnergyNeg μ < ⊤) :
    Integrable (fun p : E × E ↦ -Real.log (dist p.1 p.2)) (μ.prod μ) ∧
      logEnergyEReal μ = ((∫ p : E × E, -Real.log (dist p.1 p.2) ∂(μ.prod μ) : ℝ) : EReal) := by
  have hae_ne : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := ae_ne_prod_of_nullSingletonClass μ
  let fPos : E × E → ℝ := fun p ↦ Real.posLog (dist p.1 p.2)⁻¹
  let fNeg : E × E → ℝ := fun p ↦ Real.posLog (dist p.1 p.2)
  have hae_pos : (fun p : E × E ↦ logInvKernel p.1 p.2) =ᵐ[μ.prod μ]
      fun p : E × E ↦ ENNReal.ofReal (fPos p) := hae_ne.mono fun _ hp ↦ logInvKernel_of_ne hp
  have hfPos_int : Integrable fPos (μ.prod μ) :=
    ⟨(Real.continuous_posLog.measurable.comp
      continuous_dist.measurable.inv).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.posLog_nonneg),
        ← lintegral_congr_ae hae_pos]⟩
  have hfNeg_int : Integrable fNeg (μ.prod μ) :=
    ⟨(Real.continuous_posLog.measurable.comp continuous_dist.measurable).aestronglyMeasurable,
      by rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)]⟩
  have hsub_pt : ∀ p : E × E, fPos p - fNeg p = -Real.log (dist p.1 p.2) := fun p ↦ by
    dsimp only [fPos, fNeg]
    calc Real.posLog (dist p.1 p.2)⁻¹ - Real.posLog (dist p.1 p.2)
        = Real.posLog (dist p.1 p.2)⁻¹ - Real.posLog (dist p.1 p.2)⁻¹⁻¹ := by rw [inv_inv]
      _ = -Real.log (dist p.1 p.2) := by rw [Real.posLog_sub_posLog_inv, Real.log_inv]
  refine ⟨by rw [show (fun p : E × E ↦ -Real.log (dist p.1 p.2)) = fPos - fNeg from
      funext fun p ↦ (hsub_pt p).symm]; exact hfPos_int.sub hfNeg_int, ?_⟩
  have hpos_eq : (logEnergyPos μ).toReal = ∫ p : E × E, fPos p ∂(μ.prod μ) := by
    rw [logEnergyPos_def, lintegral_congr_ae hae_pos,
      ← ofReal_integral_eq_lintegral_ofReal hfPos_int (Eventually.of_forall fun _ ↦
        Real.posLog_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.posLog_nonneg)]
  have hneg_eq : (logEnergyNeg μ).toReal = ∫ p : E × E, fNeg p ∂(μ.prod μ) := by
    rw [logEnergyNeg_def]; simp_rw [logPosKernel_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hfNeg_int (Eventually.of_forall fun _ ↦
        Real.posLog_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.posLog_nonneg)]
  rw [logEnergyEReal_def, ← EReal.coe_ennreal_toReal hpos.ne, ← EReal.coe_ennreal_toReal hneg.ne,
    ← EReal.coe_sub, hpos_eq, hneg_eq, ← integral_sub hfPos_int hfNeg_int]
  simp_rw [hsub_pt]

private lemma logEnergyPos_le_of_le_smul_volume_ball {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [(volume : Measure E).IsAddLeftInvariant] {μ : Measure E} [IsProbabilityMeasure μ]
    {M c : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hball : ∫⁻ u in Metric.ball (0 : E) 1, logInvKernel (0 : E) u = ENNReal.ofReal c) :
    logEnergyPos μ ≤ ENNReal.ofReal (c * M) := by
  rw [logEnergyPos_def, lintegral_prod _ measurable_logInvKernel.aemeasurable]
  calc ∫⁻ x : E, ∫⁻ y : E, logInvKernel x y ∂μ ∂μ
      ≤ ∫⁻ x : E, ∫⁻ y : E, logInvKernel x y ∂(ENNReal.ofReal M • volume) ∂μ :=
        lintegral_mono fun _ ↦ lintegral_mono' hμ le_rfl
    _ = ∫⁻ _x : E, ENNReal.ofReal (c * M) ∂μ := lintegral_congr fun x ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_logInvKernel_eq_ball, hball,
          ← ENNReal.ofReal_mul hM, mul_comm M c]
    _ = ENNReal.ofReal (c * M) := by simp

private lemma logEnergyEReal_eq_integral_of_le_smul_volume_ball {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [(volume : Measure E).IsAddLeftInvariant] [NullSingletonClass (volume : Measure E)]
    {μ : Measure E} [IsProbabilityMeasure μ] {M c : ℝ} (hM : 0 ≤ M)
    (hμ : μ ≤ ENNReal.ofReal M • volume) (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    (hball : ∫⁻ u in Metric.ball (0 : E) 1, logInvKernel (0 : E) u = ENNReal.ofReal c) :
    Integrable (fun p : E × E ↦ -Real.log (dist p.1 p.2)) (μ.prod μ) ∧
      logEnergyEReal μ = ((∫ p : E × E, -Real.log (dist p.1 p.2) ∂(μ.prod μ) : ℝ) : EReal) := by
  have hna : NullSingletonClass μ := ⟨fun x ↦ le_antisymm ((hμ {x}).trans_eq (by simp)) bot_le⟩
  have hpos : logEnergyPos μ < ⊤ :=
    (logEnergyPos_le_of_le_smul_volume_ball hM hμ hball).trans_lt ENNReal.ofReal_lt_top
  exact logEnergyEReal_eq_integral_of_finite hpos (logEnergyNeg_lt_top_of_integrable_norm_sq μ hm2)

/-- For a Borel probability measure `μ` on `ℝ` bounded by `ENNReal.ofReal M • volume`,
`logEnergyPos μ ≤ ENNReal.ofReal (2 * M)`. -/
theorem logEnergyPos_le_of_le_smul_volume_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) :
    logEnergyPos μ ≤ ENNReal.ofReal (2 * M) :=
  logEnergyPos_le_of_le_smul_volume_ball hM hμ lintegral_logInvKernel_real_ball

/-- For a Borel probability measure `μ` on `ℝ` bounded by `ENNReal.ofReal M • volume`,
`logEnergyEReal μ ≠ ⊤`. -/
theorem logEnergyEReal_ne_top_of_le_smul_volume_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) : logEnergyEReal μ ≠ ⊤ :=
  logEnergyEReal_ne_top_of_logEnergyPos_ne_top
    ((logEnergyPos_le_of_le_smul_volume_real hM hμ).trans_lt ENNReal.ofReal_lt_top).ne

/-- For a Borel probability measure `μ` on `ℝ` with finite second moment,
`logEnergyEReal μ ≠ ⊥`. -/
theorem logEnergyEReal_ne_bot_of_integrable_sq_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) : logEnergyEReal μ ≠ ⊥ :=
  logEnergyEReal_ne_bot_of_integrable_norm_sq μ (by simpa only [Real.norm_eq_abs, sq_abs] using hm2)

/-- For a Borel probability measure `μ` on `ℝ` bounded by `ENNReal.ofReal M • volume` with finite
second moment, `(x, y) ↦ -Real.log |x - y|` is integrable with respect to `μ.prod μ`. -/
theorem integrable_neg_log_abs_sub_of_le_smul_volume_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ.prod μ) := by
  simpa only [Real.dist_eq] using
    (logEnergyEReal_eq_integral_of_le_smul_volume_ball hM hμ
      (by simpa only [Real.norm_eq_abs, sq_abs] using hm2) lintegral_logInvKernel_real_ball).1

/-- For a Borel probability measure `μ` on `ℝ` bounded by `ENNReal.ofReal M • volume` with finite
second moment, `logEnergyEReal μ` equals the Bochner integral
`∫ p, -Real.log |p.1 - p.2| ∂(μ.prod μ)` coerced to `EReal`. -/
theorem logEnergyEReal_eq_integral_of_le_smul_volume_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    logEnergyEReal μ = ((∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ) : ℝ) : EReal) := by
  simpa only [Real.dist_eq] using
    (logEnergyEReal_eq_integral_of_le_smul_volume_ball hM hμ
      (by simpa only [Real.norm_eq_abs, sq_abs] using hm2) lintegral_logInvKernel_real_ball).2

/-- Real-valued version of
`PaperLib.MeasureTheory.logEnergyEReal_eq_integral_of_le_smul_volume_real`. -/
theorem logEnergyReal_eq_integral_of_le_smul_volume_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    logEnergyReal μ = ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ) := by
  rw [logEnergyReal_def, logEnergyEReal_eq_integral_of_le_smul_volume_real hM hμ hm2,
    EReal.toReal_coe]

/-- For a Borel probability measure `μ` on `ℂ` bounded by `ENNReal.ofReal M • volume`,
`logEnergyPos μ ≤ ENNReal.ofReal (Real.pi / 2 * M)`. -/
theorem logEnergyPos_le_of_le_smul_volume_complex {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) :
    logEnergyPos μ ≤ ENNReal.ofReal (Real.pi / 2 * M) :=
  logEnergyPos_le_of_le_smul_volume_ball hM hμ lintegral_logInvKernel_complex_ball

/-- For a Borel probability measure `μ` on `ℂ` bounded by `ENNReal.ofReal M • volume`,
`logEnergyEReal μ ≠ ⊤`. -/
theorem logEnergyEReal_ne_top_of_le_smul_volume_complex {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) : logEnergyEReal μ ≠ ⊤ :=
  logEnergyEReal_ne_top_of_logEnergyPos_ne_top
    ((logEnergyPos_le_of_le_smul_volume_complex hM hμ).trans_lt ENNReal.ofReal_lt_top).ne

/-- For a Borel probability measure `μ` on `ℂ` bounded by `ENNReal.ofReal M • volume` with finite
second moment, `(z, w) ↦ -Real.log ‖z - w‖` is integrable with respect to `μ.prod μ`. -/
theorem integrable_neg_log_norm_sub_of_le_smul_volume_complex {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    Integrable (fun p : ℂ × ℂ ↦ -Real.log ‖p.1 - p.2‖) (μ.prod μ) := by
  simpa only [Complex.dist_eq] using
    (logEnergyEReal_eq_integral_of_le_smul_volume_ball
      hM hμ hm2 lintegral_logInvKernel_complex_ball).1

/-- For a Borel probability measure `μ` on `ℂ` bounded by `ENNReal.ofReal M • volume` with finite
second moment, `logEnergyEReal μ` equals the Bochner integral
`∫ p, -Real.log ‖p.1 - p.2‖ ∂(μ.prod μ)` coerced to `EReal`. -/
theorem logEnergyEReal_eq_integral_of_le_smul_volume_complex {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    logEnergyEReal μ = ((∫ p : ℂ × ℂ, -Real.log ‖p.1 - p.2‖ ∂(μ.prod μ) : ℝ) : EReal) := by
  simpa only [Complex.dist_eq] using
    (logEnergyEReal_eq_integral_of_le_smul_volume_ball
      hM hμ hm2 lintegral_logInvKernel_complex_ball).2

/-- Real-valued version of
`PaperLib.MeasureTheory.logEnergyEReal_eq_integral_of_le_smul_volume_complex`. -/
theorem logEnergyReal_eq_integral_of_le_smul_volume_complex {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume)
    (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    logEnergyReal μ = ∫ p : ℂ × ℂ, -Real.log ‖p.1 - p.2‖ ∂(μ.prod μ) := by
  rw [logEnergyReal_def, logEnergyEReal_eq_integral_of_le_smul_volume_complex hM hμ hm2,
    EReal.toReal_coe]

/-! ### Part 4: Cluster lower bound -/

/-- **Cluster lower bound**: if `μ` is a Borel probability measure on `ℂ` with `secondMoment μ ≤ C`
and `Metric.ball (c j) r` (`0 < r < 1 / 2`) are pairwise disjoint disks, then
`logEnergyEReal μ ≥ (∑ j, μ.real (ball (c j) r) ^ 2) * log (1 / (2 * r)) - (1 / 2) * log 2 - C`.
-/
theorem le_logEnergyEReal_of_pairwise_disjoint_ball {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C r : ℝ} (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) (hC : secondMoment μ ≤ C)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) {k : ℕ} {c : Fin k → ℂ}
    (hdisj : Pairwise (Disjoint on fun j ↦ Metric.ball (c j) r)) :
    (((∑ j : Fin k, (μ.real (Metric.ball (c j) r)) ^ 2) * Real.log (1 / (2 * r)) -
      (1 / 2) * Real.log 2 - C : ℝ) : EReal) ≤ logEnergyEReal μ := by
  have h2r_pos : 0 < 2 * r := by positivity
  have hinv_gt : 1 < 1 / (2 * r) := by rw [one_div, one_lt_inv₀ h2r_pos]; linarith
  have hlog_pos : 0 ≤ Real.log (1 / (2 * r)) := (Real.log_pos hinv_gt).le
  let S : Fin k → Set (ℂ × ℂ) := fun j ↦ Metric.ball (c j) r ×ˢ Metric.ball (c j) r
  have hS_meas : ∀ j : Fin k, MeasurableSet (S j) := fun _ ↦
    measurableSet_ball.prod measurableSet_ball
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp (hdisj hij) hp1.1 hp2.1
  have hpos_ge : ENNReal.ofReal
      ((∑ j : Fin k, (μ.real (Metric.ball (c j) r)) ^ 2) * Real.log (1 / (2 * r))) ≤
      logEnergyPos μ := by
    rw [logEnergyPos_def]
    calc ENNReal.ofReal
          ((∑ j : Fin k, (μ.real (Metric.ball (c j) r)) ^ 2) * Real.log (1 / (2 * r)))
        = ∑ j : Fin k, ENNReal.ofReal
            ((μ.real (Metric.ball (c j) r)) ^ 2 * Real.log (1 / (2 * r))) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
      _ = ∑ j : Fin k, ENNReal.ofReal (Real.log (1 / (2 * r))) * (μ.prod μ) (S j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm, ENNReal.ofReal_mul hlog_pos, sq, ENNReal.ofReal_mul measureReal_nonneg,
            ofReal_measureReal, Measure.prod_prod]
      _ ≤ ∑ j : Fin k, ∫⁻ p in S j, logInvKernel p.1 p.2 ∂(μ.prod μ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← setLIntegral_const (S j) (ENNReal.ofReal (Real.log (1 / (2 * r))))]
          refine setLIntegral_mono_ae measurable_logInvKernel.aemeasurable
            (ae_of_all _ fun p hp ↦ ?_)
          by_cases heq : p.1 = p.2
          · rw [heq, logInvKernel_self]; exact le_top
          · have hdist_pos : 0 < dist p.1 p.2 := dist_pos.mpr heq
            have hdist_lt : dist p.1 p.2 < 2 * r := by
              have h1 := dist_triangle p.1 (c j) p.2; rw [dist_comm (c j) p.2] at h1
              linarith [Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2]
            have hinv_le : 1 / (2 * r) ≤ (dist p.1 p.2)⁻¹ :=
              (one_div (2 * r)).symm ▸ inv_anti₀ hdist_pos hdist_lt.le
            rw [logInvKernel_of_ne heq, Real.posLog_eq_log
              (by rw [abs_of_nonneg (inv_nonneg.mpr hdist_pos.le)]; exact hinv_gt.le.trans hinv_le)]
            exact ENNReal.ofReal_le_ofReal (Real.log_le_log (one_div_pos.mpr h2r_pos) hinv_le)
      _ = ∫⁻ p in ⋃ j ∈ (Finset.univ : Finset (Fin k)), S j, logInvKernel p.1 p.2 ∂(μ.prod μ) :=
          (lintegral_biUnion_finset hS_disj (fun j _ ↦ hS_meas j) _).symm
      _ ≤ ∫⁻ p : ℂ × ℂ, logInvKernel p.1 p.2 ∂(μ.prod μ) := setLIntegral_le_lintegral _ _
  have hneg_le : logEnergyNeg μ ≤ ENNReal.ofReal ((1 / 2) * Real.log 2 + C) :=
    (logEnergyNeg_le_half_log_two_add_of_integrable_norm_sq μ hm2).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hA_nn : 0 ≤ (∑ j : Fin k, (μ.real (Metric.ball (c j) r)) ^ 2) *
      Real.log (1 / (2 * r)) := by positivity
  have hB_nn : 0 ≤ (1 / 2) * Real.log 2 + C := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), secondMoment_nonneg μ]
  have hpos_ereal : (((∑ j : Fin k, (μ.real (Metric.ball (c j) r)) ^ 2) *
      Real.log (1 / (2 * r)) : ℝ) : EReal) ≤ (logEnergyPos μ : EReal) := by
    rwa [← max_eq_left hA_nn, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hneg_ereal : (logEnergyNeg μ : EReal) ≤ (((1 / 2) * Real.log 2 + C : ℝ) : EReal) := by
    rwa [← max_eq_left hB_nn, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hsub := EReal.sub_le_sub hpos_ereal hneg_ereal
  rw [← EReal.coe_sub] at hsub; simpa only [sub_add_eq_sub_sub, logEnergyEReal_def] using hsub

/-- Real-valued corollary of `PaperLib.MeasureTheory.le_logEnergyEReal_of_pairwise_disjoint_ball`
when `PaperLib.MeasureTheory.logEnergyEReal μ ≠ ⊤`. -/
theorem le_logEnergyReal_of_pairwise_disjoint_ball {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C r : ℝ} (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) (hC : secondMoment μ ≤ C)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) {k : ℕ} {c : Fin k → ℂ}
    (hdisj : Pairwise (Disjoint on fun j ↦ Metric.ball (c j) r)) (htop : logEnergyEReal μ ≠ ⊤) :
    (∑ j : Fin k, (μ.real (Metric.ball (c j) r)) ^ 2) * Real.log (1 / (2 * r)) -
      (1 / 2) * Real.log 2 - C ≤ logEnergyReal μ := by
  have hbot : logEnergyEReal μ ≠ ⊥ := logEnergyEReal_ne_bot_of_integrable_norm_sq μ hm2
  have h := le_logEnergyEReal_of_pairwise_disjoint_ball hm2 hC hr0 hr1 hdisj
  rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff, ← logEnergyReal_def] at h

/-! ### Part 5: Concrete witnesses -/

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma volume_restrict_Icc_le :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal 1 • volume := by
  rw [ENNReal.ofReal_one, one_smul]; exact Measure.restrict_le_self

/-- The uniform probability measure on `[0, 1]` has `logEnergyEReal ≠ ⊤`. -/
theorem logEnergyEReal_volume_restrict_Icc_ne_top :
    logEnergyEReal ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ≠ ⊤ :=
  have := isProbabilityMeasure_volume_restrict_Icc
  logEnergyEReal_ne_top_of_le_smul_volume_real zero_le_one volume_restrict_Icc_le

/-- The uniform probability measure on `[0, 1]` has `logEnergyEReal ≠ ⊥`. -/
theorem logEnergyEReal_volume_restrict_Icc_ne_bot :
    logEnergyEReal ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ≠ ⊥ :=
  have := isProbabilityMeasure_volume_restrict_Icc
  logEnergyEReal_ne_bot_of_integrable_sq_real (continuous_pow 2).continuousOn.integrableOn_Icc

/-- The logarithmic energy of the uniform measure on `[0, 1]` equals the Bochner integral of
`-Real.log |x - y|`. -/
theorem logEnergyEReal_volume_restrict_Icc_eq_integral :
    logEnergyEReal ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
      ((∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂
        (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) : ℝ) : EReal) := by
  have := isProbabilityMeasure_volume_restrict_Icc
  exact logEnergyEReal_eq_integral_of_le_smul_volume_real zero_le_one volume_restrict_Icc_le
    (continuous_pow 2).continuousOn.integrableOn_Icc

/-- The logarithmic energy of the uniform measure on `[0, 1]` is strictly positive. -/
theorem logEnergyReal_volume_restrict_Icc_pos :
    0 < logEnergyReal ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_volume_restrict_Icc
  have hint : Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ.prod μ) :=
    integrable_neg_log_abs_sub_of_le_smul_volume_real zero_le_one volume_restrict_Icc_le
      (continuous_pow 2).continuousOn.integrableOn_Icc
  rw [logEnergyReal_eq_integral_of_le_smul_volume_real zero_le_one volume_restrict_Icc_le
    (continuous_pow 2).continuousOn.integrableOn_Icc]
  let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hprod_ae : ∀ᵐ p ∂(μ.prod μ), p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦
      (ae_restrict_mem measurableSet_Icc).mono fun _ hy ↦ ⟨hx, hy⟩
  have hna : NullSingletonClass μ :=
    ⟨fun x ↦ le_antisymm ((volume_restrict_Icc_le {x}).trans_eq (by simp)) bot_le⟩
  have hbound : B.indicator (fun _ ↦ Real.log 2) ≤ᵐ[μ.prod μ]
      fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2| := by
    filter_upwards [hprod_ae, ae_ne_prod_of_nullSingletonClass μ] with p hp hne
    have habs_pos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB]
      have hlog : Real.log |p.1 - p.2| ≤ Real.log (1 / 2) := Real.log_le_log habs_pos
        (abs_le.mpr ⟨by linarith [hpB.1.1, hpB.2.2], by linarith [hpB.1.2, hpB.2.1]⟩)
      rw [one_div, Real.log_inv] at hlog; linarith
    · rw [Set.indicator_of_notMem hpB]
      exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩))
  have hμB : (μ.prod μ).real B = 1 / 4 := by
    rw [Measure.real, Measure.prod_prod, show μ (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2)
      from by rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr
        (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc, sub_zero],
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc 0 < (1 / 4 : ℝ) * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    _ = ∫ p : ℝ × ℝ, B.indicator (fun _ ↦ Real.log 2) p ∂(μ.prod μ) := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, hμB]
    _ ≤ ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ) :=
        integral_mono_ae ((integrable_const (Real.log 2)).indicator hB_meas) hint hbound

/-- A heavy-tailed probability measure (`x⁻² 1_{[1, ∞)} dx`) has finite logarithmic energy
`logEnergyEReal μ ∈ ℝ`, yet infinite `secondMomentENNReal μ = ⊤`, so `penalizedLogEnergyR μ = ⊤`. -/
example :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ logEnergyEReal μ ≠ ⊤ ∧ logEnergyEReal μ ≠ ⊥ ∧
      secondMomentENNReal μ = ⊤ ∧ penalizedLogEnergyR μ = ⊤ := by
  let f : ℝ → ℝ := fun x ↦ if 1 ≤ x then (x ^ 2)⁻¹ else 0
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ici (measurable_id.pow_const 2).inv measurable_const
  have hrpow2 : ∀ {x : ℝ}, 0 < x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun hx ↦ by
    rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hwd : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      ∫⁻ x : ℝ, g x ∂μ = ∫⁻ x : ℝ, ENNReal.ofReal (f x) * g x ∂volume := fun g hg ↦
    lintegral_withDensity_eq_lintegral_mul volume (ENNReal.measurable_ofReal.comp hf_meas) hg
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hint_inv : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
        (fun x hx ↦ hrpow2 (by linarith [Set.mem_Ioi.mp hx])) measurableSet_Ioi
    have hae : (fun x : ℝ ↦ ENNReal.ofReal (f x)) =ᵐ[volume]
        (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)⁻¹) := by
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1
      by_cases hx : 1 < x
      · simp [f, hx.le, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
      · simp [f, show ¬(1 ≤ x) from fun h ↦ hx (lt_of_le_of_ne h hx1.symm),
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx)]
    have hint_eq : ∫ x in Set.Ioi (1 : ℝ), (x ^ 2)⁻¹ = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          (hrpow2 (by linarith [Set.mem_Ioi.mp hx])).symm,
        integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_congr_ae hae,
      lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint_inv
        (Eventually.of_forall fun _ ↦ by positivity), hint_eq, ENNReal.ofReal_one]
  have hne_top : logEnergyEReal μ ≠ ⊤ :=
    logEnergyEReal_ne_top_of_le_smul_volume_real zero_le_one
      (le_ofReal_smul_volume_of_withDensity rfl (Eventually.of_forall fun x ↦ by
        dsimp only [f]; split_ifs with hx
        · exact inv_le_one_of_one_le₀ (by nlinarith)
        · exact zero_le_one))
  have hlog_lt : ∫⁻ x : ℝ, ENNReal.ofReal (Real.posLog |x|) ∂μ < ⊤ := by
    have h_ioi : IntegrableOn (fun x : ℝ ↦ Real.log x * (x ^ 2)⁻¹) (Set.Ioi 1) volume := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
        zero_lt_one).const_mul 2).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hx_pos] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (Set.mem_Ioi.mp hx).le) (by positivity)),
        show 2 * x ^ (-3 / 2 : ℝ) = (2 * x ^ (1 / 2 : ℝ)) * (x ^ 2)⁻¹ by
          rw [mul_assoc, ← hrpow2 hx_pos, ← Real.rpow_add hx_pos]; norm_num]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hae : (fun x : ℝ ↦ ENNReal.ofReal (f x) * ENNReal.ofReal (Real.posLog |x|)) =ᵐ[volume]
        (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ ENNReal.ofReal (Real.log x * (x ^ 2)⁻¹)) := by
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1
      by_cases hx : 1 < x
      · simp only [f, hx.le, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
        rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by linarith),
          Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hx.le), mul_comm]
      · simp [f, show ¬(1 ≤ x) from fun h ↦ hx (lt_of_le_of_ne h hx1.symm),
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx)]
    rw [hwd _ (by fun_prop), lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi]
    calc ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (Real.log x * (x ^ 2)⁻¹) ∂volume
        ≤ ∫⁻ x in Set.Ioi (1 : ℝ), ‖Real.log x * (x ^ 2)⁻¹‖ₑ ∂volume :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun _ _ ↦ by
            rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      _ < ⊤ := h_ioi.2
  have hneg_lt : logEnergyNeg μ < ⊤ := by
    rw [logEnergyNeg_def]
    have hpt : ∀ p : ℝ × ℝ, logPosKernel p.1 p.2 ≤ ENNReal.ofReal (Real.log 2) +
        ENNReal.ofReal (Real.posLog |p.1|) + ENNReal.ofReal (Real.posLog |p.2|) := fun p ↦ by
      rw [logPosKernel_def, Real.dist_eq]
      have h12 : Real.posLog |p.1 - p.2| ≤ Real.log 2 + Real.posLog |p.1| + Real.posLog |p.2| :=
        (Real.posLog_le_posLog (by linarith [abs_nonneg (p.1 - p.2)]) (abs_sub p.1 p.2)).trans
          Real.posLog_add
      refine (ENNReal.ofReal_le_ofReal h12).trans_eq ?_
      rw [ENNReal.ofReal_add (add_nonneg (Real.log_nonneg (by norm_num)) Real.posLog_nonneg)
          Real.posLog_nonneg, ENNReal.ofReal_add (Real.log_nonneg (by norm_num)) Real.posLog_nonneg]
    calc ∫⁻ p : ℝ × ℝ, logPosKernel p.1 p.2 ∂(μ.prod μ)
        ≤ ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (Real.posLog |p.1|) +
            ENNReal.ofReal (Real.posLog |p.2|)) ∂(μ.prod μ) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.log 2) + (∫⁻ x : ℝ, ENNReal.ofReal (Real.posLog |x|) ∂μ) +
            (∫⁻ y : ℝ, ENNReal.ofReal (Real.posLog |y|) ∂μ) := by
          rw [lintegral_add_right _ (by fun_prop), lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one, lintegral_prod _ (by fun_prop),
            lintegral_prod _ (by fun_prop)]; simp
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hlog_lt⟩,
          hlog_lt⟩
  have hne_bot : logEnergyEReal μ ≠ ⊥ := logEnergyEReal_ne_bot_of_logEnergyNeg_ne_top hneg_lt.ne
  have hm2_top : secondMomentENNReal μ = ⊤ := by
    rw [secondMomentENNReal_def, hwd _ (by fun_prop)]; refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _x in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_one, Real.volume_Ioi]
      _ ≤ ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (f x) * ENNReal.ofReal (‖x‖ ^ 2) ∂volume := by
          refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun x hx ↦ ?_)
          have hx1 : (1 : ℝ) < x := hx; have hx0 : x ^ 2 ≠ 0 := by positivity
          simp only [f, hx1.le, ↓reduceIte, Real.norm_eq_abs, sq_abs]
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hx0, ENNReal.ofReal_one]
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (f x) * ENNReal.ofReal (‖x‖ ^ 2) ∂volume :=
          setLIntegral_le_lintegral _ _
  exact ⟨μ, hprob, hne_top, hne_bot, hm2_top,
    (penalizedLogEnergyR_eq_top_iff_of_ne_bot hne_bot).mpr (Or.inl hm2_top)⟩

end PaperLib.MeasureTheory
