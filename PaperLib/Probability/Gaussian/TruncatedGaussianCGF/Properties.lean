/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Norm
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Truncated Isotropic Gaussians: Definitions, Tilting, Smoothness, and Derivatives

This module defines the isotropic Gaussian measure, ball-truncated isotropic Gaussian measure, its
moment and cumulant generating functions, its Fenchel--Legendre conjugate, and its exponential
tilting on an arbitrary finite-dimensional real inner product space `E`, and establishes
non-degeneracy, negation invariance, Cameron--Martin shifting, `C^∞` smoothness, convexity,
gradient/variance identities, and a second-order Taylor integral formula, proved under standard
Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.isotropicGaussianVar`: isotropic centered Gaussian measure
  `γ_{E, v} := (z ↦ √v • z)_# γ_E`.
* `PaperLib.ProbabilityTheory.truncatedGaussianBall`: ball-truncated isotropic Gaussian measure
  `γ̃_{E, v, R} := γ_{E, v}[· | closedBall 0 R]`.
* `PaperLib.ProbabilityTheory.truncatedGaussianMGF`,
  `PaperLib.ProbabilityTheory.truncatedGaussianCGF`: moment generating function and cumulant
  generating function of `truncatedGaussianBall E v R`.
* `PaperLib.ProbabilityTheory.truncatedGaussianConjugate`: Fenchel--Legendre conjugate
  `H^*` of `truncatedGaussianCGF E v R`.
* `PaperLib.ProbabilityTheory.truncatedGaussianTilted`: exponentially tilted measure
  `γ̃_{E, v, R}^{(q)}`.
* `PaperLib.ProbabilityTheory.truncatedGaussianError`: relative truncation error rate
  `ε(v, R) = exp (-R^2 / (16 * v)) * 2 ^ (d + 3) * (d + 1)`.

## Main results

* `PaperLib.ProbabilityTheory.isotropicGaussianVar_closedBall_pos`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_truncatedGaussianBall`,
  `PaperLib.ProbabilityTheory.map_neg_truncatedGaussianBall`: ball positivity, probability-measure
  and support properties, and negation invariance.
* `PaperLib.ProbabilityTheory.integral_exp_inner_sub_stdGaussian`,
  `PaperLib.ProbabilityTheory.truncatedGaussianTilted_eq_map_cond`: Cameron--Martin shift and
  exponential tilting representation.
* `PaperLib.ProbabilityTheory.contDiff_truncatedGaussianCGF`,
  `PaperLib.ProbabilityTheory.convexOn_truncatedGaussianCGF`,
  `PaperLib.ProbabilityTheory.hasGradientAt_truncatedGaussianCGF`,
  `PaperLib.ProbabilityTheory.secondDeriv_truncatedGaussianCGF_slice`,
  `PaperLib.ProbabilityTheory.truncatedGaussianCGF_eq_integral_secondDeriv`: smoothness,
  convexity, gradient, tilted-variance second derivative, and Taylor integral formula.

## References

* W. Azizian, F. Iutzeler, J. Malick, and P. Mertikopoulos, *The Rate of Convergence of
  Differentially Private Stochastic Gradient Methods*, ICML 2024, Lemma F.2.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
* V. I. Bogachev, *Gaussian Measures*, American Mathematical Society, 1998,
  doi:10.1090/surv/062.

## Tags

Gaussian measure, truncated Gaussian, cumulant generating function, Cameron--Martin shift
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definitions and Basic Structural Properties -/

section Definitions

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The isotropic centered Gaussian measure of variance `v` on `E`, defined as the pushforward of
`stdGaussian E` under `z ↦ √v • z`. -/
def isotropicGaussianVar (v : ℝ) : Measure E :=
  (stdGaussian E).map (fun z : E ↦ Real.sqrt v • z)

/-- Definitional formula for `PaperLib.ProbabilityTheory.isotropicGaussianVar`. -/
theorem isotropicGaussianVar_def (v : ℝ) :
    isotropicGaussianVar E v = (stdGaussian E).map (fun z : E ↦ Real.sqrt v • z) := by
  unfold isotropicGaussianVar; rfl

/-- The ball-truncated isotropic Gaussian measure on `E`, obtained by conditioning
`isotropicGaussianVar E v` on `Metric.closedBall (0 : E) R`. -/
def truncatedGaussianBall (v R : ℝ) : Measure E :=
  (isotropicGaussianVar E v)[|Metric.closedBall (0 : E) R]

/-- Definitional formula for `PaperLib.ProbabilityTheory.truncatedGaussianBall`. -/
theorem truncatedGaussianBall_def (v R : ℝ) :
    truncatedGaussianBall E v R =
      (isotropicGaussianVar E v)[|Metric.closedBall (0 : E) R] := by
  unfold truncatedGaussianBall; rfl

/-- The moment generating function of `truncatedGaussianBall E v R`. -/
def truncatedGaussianMGF (v R : ℝ) (p : E) : ℝ :=
  ∫ w : E, Real.exp ⟪p, w⟫_ℝ ∂(truncatedGaussianBall E v R)

/-- Definitional formula for `PaperLib.ProbabilityTheory.truncatedGaussianMGF`. -/
theorem truncatedGaussianMGF_def (v R : ℝ) (p : E) :
    truncatedGaussianMGF E v R p =
      ∫ w : E, Real.exp ⟪p, w⟫_ℝ ∂(truncatedGaussianBall E v R) := by
  unfold truncatedGaussianMGF; rfl

/-- The cumulant generating function of `truncatedGaussianBall E v R`. -/
def truncatedGaussianCGF (v R : ℝ) (p : E) : ℝ :=
  Real.log (truncatedGaussianMGF E v R p)

/-- Definitional formula for `PaperLib.ProbabilityTheory.truncatedGaussianCGF`. -/
theorem truncatedGaussianCGF_def (v R : ℝ) (p : E) :
    truncatedGaussianCGF E v R p =
      Real.log (∫ w : E, Real.exp ⟪p, w⟫_ℝ ∂(truncatedGaussianBall E v R)) := by
  unfold truncatedGaussianCGF truncatedGaussianMGF; rfl

/-- The Fenchel--Legendre conjugate of `truncatedGaussianCGF E v R`, valued in `EReal`. -/
def truncatedGaussianConjugate (v R : ℝ) (u : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (truncatedGaussianCGF E v R p : EReal)) u

/-- Definitional formula for `PaperLib.ProbabilityTheory.truncatedGaussianConjugate`. -/
theorem truncatedGaussianConjugate_def (v R : ℝ) (u : E) :
    truncatedGaussianConjugate E v R u =
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (truncatedGaussianCGF E v R p : EReal)) u := by
  unfold truncatedGaussianConjugate; rfl

/-- Expansion of `PaperLib.ProbabilityTheory.truncatedGaussianConjugate` as an extended-real
supremum over `p : E`. -/
theorem truncatedGaussianConjugate_eq_iSup (v R : ℝ) (u : E) :
    truncatedGaussianConjugate E v R u =
      ⨆ p : E, ((⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p : ℝ) : EReal) := by
  rw [truncatedGaussianConjugate_def, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun p ↦ ?_
  simp [innerₗ_apply_apply, EReal.coe_sub]

/-- The exponentially tilted measure `truncatedGaussianTilted E v R q` with density
`exp (⟪q, w⟫ - H q)` relative to `truncatedGaussianBall E v R`. -/
def truncatedGaussianTilted (v R : ℝ) (q : E) : Measure E :=
  (truncatedGaussianBall E v R).withDensity
    (fun w : E ↦ ENNReal.ofReal (Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q)))

/-- Definitional formula for `PaperLib.ProbabilityTheory.truncatedGaussianTilted`. -/
theorem truncatedGaussianTilted_def (v R : ℝ) (q : E) :
    truncatedGaussianTilted E v R q =
      (truncatedGaussianBall E v R).withDensity
        (fun w : E ↦ ENNReal.ofReal (Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q))) := by
  unfold truncatedGaussianTilted; rfl

end Definitions

section ErrorDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The relative truncation error `exp (-R^2 / (16 * v)) * 2 ^ (d + 3) * (d + 1)`, where
`d = Module.finrank ℝ E`. -/
def truncatedGaussianError (v R : ℝ) : ℝ :=
  Real.exp (-R ^ 2 / (16 * v)) * (2 : ℝ) ^ (Module.finrank ℝ E + 3) *
    ((Module.finrank ℝ E : ℝ) + 1)

/-- Definitional formula for `PaperLib.ProbabilityTheory.truncatedGaussianError`. -/
theorem truncatedGaussianError_def (v R : ℝ) :
    truncatedGaussianError E v R =
      Real.exp (-R ^ 2 / (16 * v)) * (2 : ℝ) ^ (Module.finrank ℝ E + 3) *
        ((Module.finrank ℝ E : ℝ) + 1) := by
  unfold truncatedGaussianError; rfl

/-- `truncatedGaussianError E v R` is strictly positive for all `v, R : ℝ`. -/
theorem truncatedGaussianError_pos (v R : ℝ) : 0 < truncatedGaussianError E v R := by
  unfold truncatedGaussianError
  positivity

end ErrorDef

section NonDegeneracyAndSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `isotropicGaussianVar E v` is a Borel probability measure for every `v : ℝ`. -/
theorem isProbabilityMeasure_isotropicGaussianVar (v : ℝ) :
    IsProbabilityMeasure (isotropicGaussianVar E v) := by
  rw [isotropicGaussianVar_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul (Real.sqrt v)).measurable.aemeasurable).2 inferInstance

private lemma stdGaussian_closedBall_pos {r : ℝ} (hr : 0 < r) :
    0 < stdGaussian E (Metric.closedBall (0 : E) r) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let δ : ℝ := c * Real.exp (-r ^ 2 / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hδ_pos : 0 < δ := mul_pos hc_pos (Real.exp_pos _)
  have hball_pos : 0 < (volume : Measure E) (Metric.ball (0 : E) r) :=
    isOpen_ball.measure_pos (volume : Measure E) (Metric.nonempty_ball.mpr hr)
  have hsub : Metric.ball (0 : E) r ⊆ Metric.closedBall (0 : E) r := Metric.ball_subset_closedBall
  have hle : ENNReal.ofReal δ * (volume : Measure E) (Metric.ball (0 : E) r) ≤
      stdGaussian E (Metric.closedBall (0 : E) r) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      withDensity_apply _ measurableSet_closedBall]
    calc
      ENNReal.ofReal δ * (volume : Measure E) (Metric.ball (0 : E) r)
          = ∫⁻ _ in Metric.ball (0 : E) r, ENNReal.ofReal δ ∂volume := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball (0 : E) r,
            ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) ∂volume := by
              refine setLIntegral_mono_ae (by fun_prop) (.of_forall fun x hx ↦ ?_)
              refine ENNReal.ofReal_le_ofReal ?_
              have hx_norm : ‖x‖ ^ 2 ≤ r ^ 2 := by
                have hx' : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
                nlinarith [norm_nonneg x]
              have hexp : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-‖x‖ ^ 2 / 2) :=
                Real.exp_le_exp.mpr (by linarith)
              exact mul_le_mul_of_nonneg_left hexp hc_pos.le
      _ ≤ ∫⁻ x in Metric.closedBall (0 : E) r,
            ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) ∂volume :=
              lintegral_mono_set hsub
  have hmul_pos : 0 < ENNReal.ofReal δ * (volume : Measure E) (Metric.ball (0 : E) r) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne' hball_pos.ne'
  exact hmul_pos.trans_le hle

/-- For `0 < v` and `0 < R`, the closed ball `Metric.closedBall (0 : E) R` has strictly positive
probability at most `1` under `isotropicGaussianVar E v`. -/
theorem isotropicGaussianVar_closedBall_pos {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    0 < isotropicGaussianVar E v (Metric.closedBall (0 : E) R) ∧
      isotropicGaussianVar E v (Metric.closedBall (0 : E) R) ≤ 1 := by
  have : IsProbabilityMeasure (isotropicGaussianVar E v) :=
    isProbabilityMeasure_isotropicGaussianVar v
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hpre : (fun z : E ↦ Real.sqrt v • z) ⁻¹' Metric.closedBall (0 : E) R =
      Metric.closedBall (0 : E) (R / Real.sqrt v) := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact (le_div_iff₀' hs).symm
  rw [isotropicGaussianVar_def, Measure.map_apply (continuous_const_smul (Real.sqrt v)).measurable
    measurableSet_closedBall, hpre]
  refine ⟨stdGaussian_closedBall_pos (div_pos hR hs), ?_⟩
  exact (measure_mono (Set.subset_univ _)).trans (by simp)

/-- For `0 < v` and `0 < R`, `truncatedGaussianBall E v R` is a Borel probability measure. -/
theorem isProbabilityMeasure_truncatedGaussianBall {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    IsProbabilityMeasure (truncatedGaussianBall E v R) := by
  have : IsProbabilityMeasure (isotropicGaussianVar E v) :=
    isProbabilityMeasure_isotropicGaussianVar v
  rw [truncatedGaussianBall_def]
  exact cond_isProbabilityMeasure (isotropicGaussianVar_closedBall_pos hv hR).1.ne'

/-- `truncatedGaussianBall E v R` is concentrated on `Metric.closedBall (0 : E) R`. -/
@[simp]
theorem truncatedGaussianBall_compl_closedBall_eq_zero (v R : ℝ) :
    truncatedGaussianBall E v R (Metric.closedBall (0 : E) R)ᶜ = 0 := by
  rw [truncatedGaussianBall_def, cond_apply' measurableSet_closedBall.compl]
  simp

/-- `stdGaussian E` is invariant under negation `z ↦ -z`. -/
theorem map_neg_stdGaussian :
    (stdGaussian E).map (fun z : E ↦ -z) = stdGaussian E :=
  IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian

/-- `isotropicGaussianVar E v` is invariant under negation `w ↦ -w`. -/
@[simp]
theorem map_neg_isotropicGaussianVar (v : ℝ) :
    (isotropicGaussianVar E v).map (fun w : E ↦ -w) = isotropicGaussianVar E v := by
  rw [isotropicGaussianVar_def, Measure.map_map measurable_neg (continuous_const_smul _).measurable]
  have hcomp : (fun w : E ↦ -w) ∘ (fun z : E ↦ Real.sqrt v • z) =
      (fun z : E ↦ Real.sqrt v • z) ∘ (fun z : E ↦ -z) := by
    ext z; simp [smul_neg]
  rw [hcomp, ← Measure.map_map (continuous_const_smul _).measurable measurable_neg,
    map_neg_stdGaussian]

/-- `truncatedGaussianBall E v R` is invariant under negation `w ↦ -w`. -/
@[simp]
theorem map_neg_truncatedGaussianBall (v R : ℝ) :
    (truncatedGaussianBall E v R).map (fun w : E ↦ -w) = truncatedGaussianBall E v R := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, truncatedGaussianBall_def,
    cond_apply measurableSet_closedBall, cond_apply measurableSet_closedBall]
  have hball : (fun w : E ↦ -w) ⁻¹' Metric.closedBall (0 : E) R =
      Metric.closedBall (0 : E) R := by
    ext w; simp [Metric.mem_closedBall, dist_zero_right]
  have hinter : (fun w : E ↦ -w) ⁻¹' (Metric.closedBall (0 : E) R ∩ s) =
      Metric.closedBall (0 : E) R ∩ (fun w : E ↦ -w) ⁻¹' s := by
    rw [Set.preimage_inter, hball]
  have hmeas_ball :
      (isotropicGaussianVar E v) (Metric.closedBall (0 : E) R ∩ (fun w : E ↦ -w) ⁻¹' s) =
      (isotropicGaussianVar E v) (Metric.closedBall (0 : E) R ∩ s) := by
    conv_rhs => rw [← map_neg_isotropicGaussianVar (E := E) v]
    rw [Measure.map_apply measurable_neg (measurableSet_closedBall.inter hs), hinter]
  rw [hmeas_ball]

end NonDegeneracyAndSymmetry

/-! ### 2. Cameron--Martin Shift and Exponential Tilting -/

section CameronMartinAndTilting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measure-level Cameron--Martin shift identity for `stdGaussian E`: tilting `stdGaussian E` by
`exp (⟪a, z⟫ - ‖a‖^2 / 2)` yields the pushforward of `stdGaussian E` under `z ↦ z + a`. -/
theorem withDensity_cameronMartin_stdGaussian_eq_map_add (a : E) :
    (stdGaussian E).withDensity
        (fun z : E ↦ ENNReal.ofReal (Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2))) =
      (stdGaussian E).map (fun z : E ↦ z + a) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let φ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c * Real.exp (-‖z‖ ^ 2 / 2))
  let ψ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2))
  have hφ_meas : Measurable φ := by fun_prop
  have hψ_meas : Measurable ψ := by fun_prop
  ext s hs
  rw [withDensity_apply _ hs,
    Measure.map_apply (measurable_add_const a) hs,
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hφ_meas hψ_meas hs,
    withDensity_apply _ (hs.preimage (measurable_add_const a))]
  have hchg : ∫⁻ y in (fun z : E ↦ z + a) ⁻¹' s, φ y ∂volume =
      ∫⁻ z in s, φ (z - a) ∂volume := by
    have h := (measurePreserving_add_right (volume : Measure E) a).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight a) (fun z : E ↦ φ (z - a)) s
    simpa only [add_sub_cancel_right] using h
  rw [hchg]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  dsimp only [φ, ψ]
  rw [Pi.mul_apply,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))]
  congr 1
  have hsq : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪a, z⟫_ℝ + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [mul_assoc, ← Real.exp_add, show -‖z‖ ^ 2 / 2 + (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2) = -‖z - a‖ ^ 2 / 2 by
    rw [hsq]; ring]

/-- Nonnegative Cameron--Martin shift identity on `stdGaussian E`. -/
theorem lintegral_exp_inner_sub_stdGaussian (a : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : E, f z * ENNReal.ofReal (Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)) ∂(stdGaussian E) =
      ∫⁻ z : E, f (z + a) ∂(stdGaussian E) := by
  let ψ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2))
  have hψ_meas : Measurable ψ := by fun_prop
  have hcomm : (fun z : E ↦ f z * ψ z) = (ψ * f) := by ext z; exact mul_comm _ _
  change ∫⁻ z : E, f z * ψ z ∂(stdGaussian E) = _
  rw [hcomm, ← lintegral_withDensity_eq_lintegral_mul _ hψ_meas hf,
    withDensity_cameronMartin_stdGaussian_eq_map_add a,
    lintegral_map hf (measurable_add_const a)]

/-- Bounded measurable Cameron--Martin shift identity on `stdGaussian E`. -/
theorem integral_exp_inner_sub_stdGaussian (a : E) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ z : E, |f z| ≤ C) :
    Integrable (fun z : E ↦ f z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)) (stdGaussian E) ∧
      ∫ z : E, f z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2) ∂(stdGaussian E) =
        ∫ z : E, f (z + a) ∂(stdGaussian E) := by
  let ψ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2))
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_lt_top : ∀ᵐ z ∂stdGaussian E, ψ z < (∞ : ℝ≥0∞) :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hf_int_shift : Integrable (fun z : E ↦ f (z + a)) (stdGaussian E) :=
    Integrable.of_bound (hf.comp (measurable_add_const a)).aestronglyMeasurable C
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbdd (z + a))
  have hf_int_map : Integrable f ((stdGaussian E).map (fun z : E ↦ z + a)) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (measurable_add_const a).aemeasurable).2 hf_int_shift
  rw [← withDensity_cameronMartin_stdGaussian_eq_map_add a] at hf_int_map
  have hint : Integrable (fun z : E ↦ f z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)) (stdGaussian E) := by
    have h := (integrable_withDensity_iff hψ_meas hψ_lt_top).1 hf_int_map
    refine h.congr (.of_forall fun z ↦ ?_)
    simp [ψ, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  refine ⟨hint, ?_⟩
  have heq_int : ∫ z : E, f z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2) ∂(stdGaussian E) =
      ∫ z : E, f z ∂((stdGaussian E).withDensity ψ) := by
    rw [integral_withDensity_eq_integral_toReal_smul hψ_meas hψ_lt_top]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [ψ, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]
  rw [heq_int, withDensity_cameronMartin_stdGaussian_eq_map_add a,
    integral_map (measurable_add_const a).aemeasurable hf.aestronglyMeasurable]

private lemma ae_mem_closedBall_truncatedGaussianBall (v R : ℝ) :
    ∀ᵐ w ∂truncatedGaussianBall E v R, w ∈ Metric.closedBall (0 : E) R :=
  ae_iff.2 (truncatedGaussianBall_compl_closedBall_eq_zero v R)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_inner_le_of_mem_closedBall {q w : E} {R : ℝ}
    (hw : w ∈ Metric.closedBall (0 : E) R) :
    |⟪q, w⟫_ℝ| ≤ R * ‖q‖ := by
  have hwr : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  calc
    |⟪q, w⟫_ℝ| ≤ ‖q‖ * ‖w‖ := abs_real_inner_le_norm q w
    _ ≤ ‖q‖ * R := mul_le_mul_of_nonneg_left hwr (norm_nonneg q)
    _ = R * ‖q‖ := mul_comm _ _

/-- For `0 < v`, `0 < R`, and any `q : E`, `w ↦ exp ⟪q, w⟫` is integrable under
`truncatedGaussianBall E v R`. -/
theorem integrable_exp_inner_truncatedGaussianBall {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    Integrable (fun w : E ↦ Real.exp ⟪q, w⟫_ℝ) (truncatedGaussianBall E v R) := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  refine Integrable.of_bound (by fun_prop) (Real.exp (R * ‖q‖)) ?_
  filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_inner_le_of_mem_closedBall hw))

/-- For `0 < v`, `0 < R`, and `q : E`, `truncatedGaussianMGF E v R q` lies in
`[exp (-R * ‖q‖), exp (R * ‖q‖)]`, and in particular is strictly positive. -/
theorem truncatedGaussianMGF_bounds {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    Real.exp (-R * ‖q‖) ≤ truncatedGaussianMGF E v R q ∧
      truncatedGaussianMGF E v R q ≤ Real.exp (R * ‖q‖) := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  have hint := integrable_exp_inner_truncatedGaussianBall hv hR q
  rw [truncatedGaussianMGF_def]
  constructor
  · have hlow : ∫ _ : E, Real.exp (-R * ‖q‖) ∂(truncatedGaussianBall E v R) ≤
        ∫ w : E, Real.exp ⟪q, w⟫_ℝ ∂(truncatedGaussianBall E v R) := by
      refine integral_mono_ae (integrable_const _) hint ?_
      filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
      refine Real.exp_le_exp.mpr ?_
      have habs := abs_inner_le_of_mem_closedBall (q := q) hw
      linarith [(neg_abs_le ⟪q, w⟫_ℝ)]
    simpa using hlow
  · have hhigh : ∫ w : E, Real.exp ⟪q, w⟫_ℝ ∂(truncatedGaussianBall E v R) ≤
        ∫ _ : E, Real.exp (R * ‖q‖) ∂(truncatedGaussianBall E v R) := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_inner_le_of_mem_closedBall hw))
    simpa using hhigh

/-- Strict positivity of `truncatedGaussianMGF E v R q` for `0 < v` and `0 < R`. -/
theorem truncatedGaussianMGF_pos {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    0 < truncatedGaussianMGF E v R q :=
  (Real.exp_pos _).trans_le (truncatedGaussianMGF_bounds hv hR q).1

/-- Exponential identity `exp (truncatedGaussianCGF E v R q) = truncatedGaussianMGF E v R q`. -/
theorem exp_truncatedGaussianCGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    Real.exp (truncatedGaussianCGF E v R q) = truncatedGaussianMGF E v R q := by
  unfold truncatedGaussianCGF
  exact Real.exp_log (truncatedGaussianMGF_pos hv hR q)

/-- `truncatedGaussianTilted E v R q` is a Borel probability measure concentrated on
`Metric.closedBall (0 : E) R`. -/
theorem isProbabilityMeasure_truncatedGaussianTilted {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    IsProbabilityMeasure (truncatedGaussianTilted E v R q) := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  refine ⟨?_⟩
  rw [truncatedGaussianTilted_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun w : E ↦ Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q))
      (truncatedGaussianBall E v R) := by
    have heq : (fun w : E ↦ Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q)) =
        fun w : E ↦ Real.exp (-truncatedGaussianCGF E v R q) * Real.exp ⟪q, w⟫_ℝ := by
      ext w; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_inner_truncatedGaussianBall hv hR q).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hint_eq : ∫ w : E, Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q)
      ∂(truncatedGaussianBall E v R) = 1 := by
    have heq : (fun w : E ↦ Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q)) =
        fun w : E ↦ (truncatedGaussianMGF E v R q)⁻¹ * Real.exp ⟪q, w⟫_ℝ := by
      ext w
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, exp_truncatedGaussianCGF hv hR q, mul_comm]
    rw [heq, integral_const_mul, ← truncatedGaussianMGF_def,
      inv_mul_cancel₀ (truncatedGaussianMGF_pos hv hR q).ne']
  rw [hint_eq, ENNReal.ofReal_one]

/-- `truncatedGaussianTilted E v R q` assigns zero mass to `(Metric.closedBall (0 : E) R)ᶜ`. -/
@[simp]
theorem truncatedGaussianTilted_compl_closedBall_eq_zero (v R : ℝ) (q : E) :
    truncatedGaussianTilted E v R q (Metric.closedBall (0 : E) R)ᶜ = 0 := by
  rw [truncatedGaussianTilted_def, withDensity_apply _ measurableSet_closedBall.compl]
  exact setLIntegral_measure_zero _ _ (truncatedGaussianBall_compl_closedBall_eq_zero v R)

private lemma integral_closedBall_mul_exp_isotropicGaussianVar {v R : ℝ} (hv : 0 < v)
    (q : E) {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hbdd : ∀ w : E, |g w| ≤ C) :
    ∫ w in Metric.closedBall (0 : E) R, g w * Real.exp ⟪q, w⟫_ℝ ∂(isotropicGaussianVar E v) =
      Real.exp (v * ‖q‖ ^ 2 / 2) *
        ∫ z in {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R},
          g (v • q + Real.sqrt v • z) ∂(stdGaussian E) := by
  let a : E := Real.sqrt v • q
  let B : Set E := Metric.closedBall (0 : E) R
  let A : Set E := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
  have hB : MeasurableSet B := measurableSet_closedBall
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
      measurable_const
  have ha_norm : ‖a‖ ^ 2 / 2 = v * ‖q‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v), mul_pow, Real.sq_sqrt hv.le]
  have ha_inner : ∀ z : E, ⟪a, z⟫_ℝ = ⟪q, Real.sqrt v • z⟫_ℝ := fun z ↦ by
    simp [a, real_inner_smul_left, real_inner_smul_right]
  have hscale : ∀ z : E, Real.sqrt v • (z + a) = v • q + Real.sqrt v • z := fun z ↦ by
    simp [a, smul_add, smul_smul, Real.mul_self_sqrt hv.le, add_comm]
  have hpre : (fun z : E ↦ Real.sqrt v • (z + a)) ⁻¹' B = A := by
    ext z
    simp only [Set.mem_preimage, B, A, Metric.mem_closedBall, dist_zero_right, hscale z,
      Set.mem_ofPred_eq]
  have hmap_eq : ∫ w in B, g w * Real.exp ⟪q, w⟫_ℝ ∂(isotropicGaussianVar E v) =
      ∫ z : E, B.indicator (fun w ↦ g w * Real.exp ⟪q, w⟫_ℝ) (Real.sqrt v • z)
        ∂(stdGaussian E) := by
    rw [← integral_indicator hB, isotropicGaussianVar_def]
    exact integral_map (φ := fun z : E ↦ Real.sqrt v • z)
      (continuous_const_smul (Real.sqrt v)).measurable.aemeasurable
      ((hg.mul (Real.continuous_exp.comp
        (continuous_const.inner continuous_id)).measurable).indicator hB).aestronglyMeasurable
  rw [hmap_eq]
  let F : E → ℝ := fun z ↦ B.indicator g (Real.sqrt v • z)
  have hF_meas : Measurable F :=
    (hg.indicator hB).comp (continuous_const_smul (Real.sqrt v)).measurable
  have hF_bdd : ∀ z : E, |F z| ≤ max C 0 := fun z ↦ by
    dsimp only [F]
    by_cases hz : Real.sqrt v • z ∈ B
    · simp only [Set.indicator_of_mem hz]
      exact (hbdd _).trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem hz, abs_zero, le_max_iff, le_refl, or_true]
  have hrewrite : (fun z : E ↦ B.indicator (fun w ↦ g w * Real.exp ⟪q, w⟫_ℝ) (Real.sqrt v • z)) =
      fun z : E ↦ Real.exp (v * ‖q‖ ^ 2 / 2) *
        (F z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)) := by
    ext z
    dsimp only [F]
    by_cases hz : Real.sqrt v • z ∈ B
    · simp only [Set.indicator_of_mem hz]
      calc
        g (Real.sqrt v • z) * Real.exp ⟪q, Real.sqrt v • z⟫_ℝ
            = g (Real.sqrt v • z) *
                (Real.exp (v * ‖q‖ ^ 2 / 2) * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)) := by
                rw [← Real.exp_add, ha_norm, ha_inner z]
                ring_nf
        _ = Real.exp (v * ‖q‖ ^ 2 / 2) *
              (g (Real.sqrt v • z) * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)) := by ring
    · simp [Set.indicator_of_notMem hz]
  rw [hrewrite, integral_const_mul, (integral_exp_inner_sub_stdGaussian a hF_meas hF_bdd).2]
  congr 1
  rw [← integral_indicator hA]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [F]
  by_cases hz : z ∈ A
  · have hzb : Real.sqrt v • (z + a) ∈ B := by simpa [← hpre] using hz
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzb, hscale z]
  · have hzb : Real.sqrt v • (z + a) ∉ B := by simpa [← hpre] using hz
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzb]

/-- For `0 < v`, `0 < R`, and `q : E`, the shifted ball event
`A_q := {z : E | ‖v • q + √v • z‖ ≤ R}` has strictly positive `stdGaussian E`-measure, and
`exp (H q) = exp (v * ‖q‖^2 / 2) * γ_E(A_q) / γ_{E, v}(B(0, R))`. -/
theorem stdGaussian_shiftedBallEvent_pos {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    0 < stdGaussian E {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R} ∧
      truncatedGaussianMGF E v R q *
          (isotropicGaussianVar E v (Metric.closedBall (0 : E) R)).toReal =
        Real.exp (v * ‖q‖ ^ 2 / 2) *
          (stdGaussian E {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}).toReal := by
  have : IsProbabilityMeasure (isotropicGaussianVar E v) :=
    isProbabilityMeasure_isotropicGaussianVar v
  let B : Set E := Metric.closedBall (0 : E) R
  let A : Set E := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
  have hB_pos : 0 < isotropicGaussianVar E v B := (isotropicGaussianVar_closedBall_pos hv hR).1
  have hB_ne_top : isotropicGaussianVar E v B ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have hB_real_pos : 0 < (isotropicGaussianVar E v B).toReal :=
    ENNReal.toReal_pos hB_pos.ne' hB_ne_top
  have hMGF_eq : truncatedGaussianMGF E v R q =
      ((isotropicGaussianVar E v B).toReal)⁻¹ *
        ∫ w in B, Real.exp ⟪q, w⟫_ℝ ∂(isotropicGaussianVar E v) := by
    rw [truncatedGaussianMGF_def, truncatedGaussianBall_def, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have hid := integral_closedBall_mul_exp_isotropicGaussianVar (E := E) (R := R) hv q
    (g := fun _ ↦ (1 : ℝ)) measurable_const (C := 1) fun _ ↦ by norm_num
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at hid
  have hmul : truncatedGaussianMGF E v R q * (isotropicGaussianVar E v B).toReal =
      Real.exp (v * ‖q‖ ^ 2 / 2) * (stdGaussian E A).toReal := by
    rw [hMGF_eq, mul_comm ((isotropicGaussianVar E v B).toReal)⁻¹, mul_assoc,
      inv_mul_cancel₀ hB_real_pos.ne', mul_one, hid]
    simp [Measure.real, A]
  have hpos_lhs : 0 < truncatedGaussianMGF E v R q * (isotropicGaussianVar E v B).toReal :=
    mul_pos (truncatedGaussianMGF_pos hv hR q) hB_real_pos
  have hA_real_pos : 0 < (stdGaussian E A).toReal := by
    nlinarith [Real.exp_pos (v * ‖q‖ ^ 2 / 2)]
  have hA_pos : 0 < stdGaussian E A := by
    by_contra hle
    have h0 : stdGaussian E A = 0 := le_antisymm (not_lt.mp hle) bot_le
    simp [h0] at hA_real_pos
  exact ⟨hA_pos, hmul⟩

/-- Representation of the tilted measure `truncatedGaussianTilted E v R q` as the pushforward of
`stdGaussian E` conditioned on `A_q := {z : E | ‖v • q + √v • z‖ ≤ R}` under `z ↦ v • q + √v • z`.
-/
theorem truncatedGaussianTilted_eq_map_cond {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    truncatedGaussianTilted E v R q =
      ((stdGaussian E)[|{z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}]).map
        (fun z : E ↦ v • q + Real.sqrt v • z) := by
  have : IsProbabilityMeasure (isotropicGaussianVar E v) :=
    isProbabilityMeasure_isotropicGaussianVar v
  let B : Set E := Metric.closedBall (0 : E) R
  let A : Set E := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
  let T : E → E := fun z ↦ v • q + Real.sqrt v • z
  have hT_meas : Measurable T := (continuous_const.add (continuous_const_smul _)).measurable
  have hB : MeasurableSet B := measurableSet_closedBall
  have hA : MeasurableSet A := measurableSet_le hT_meas.norm measurable_const
  have hB_pos : 0 < isotropicGaussianVar E v B := (isotropicGaussianVar_closedBall_pos hv hR).1
  have hB_ne_top : isotropicGaussianVar E v B ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have hB_real_pos : 0 < (isotropicGaussianVar E v B).toReal :=
    ENNReal.toReal_pos hB_pos.ne' hB_ne_top
  obtain ⟨hA_pos, hMGF_mul⟩ := stdGaussian_shiftedBallEvent_pos (E := E) hv hR q
  have hA_eq : A = {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R} := rfl
  rw [← hA_eq] at hMGF_mul
  have hA_ne_top : stdGaussian E A ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have hA_real_pos : 0 < (stdGaussian E A).toReal := ENNReal.toReal_pos hA_pos.ne' hA_ne_top
  have : IsProbabilityMeasure (truncatedGaussianTilted E v R q) :=
    isProbabilityMeasure_truncatedGaussianTilted hv hR q
  have : IsProbabilityMeasure ((stdGaussian E)[|A]) := cond_isProbabilityMeasure hA_pos.ne'
  have : IsProbabilityMeasure (((stdGaussian E)[|A]).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).2 inferInstance
  ext s hs
  have hg_meas : Measurable (s.indicator (1 : E → ℝ)) := measurable_const.indicator hs
  have hid := integral_closedBall_mul_exp_isotropicGaussianVar (E := E) (R := R) hv q hg_meas
    (C := 1) fun w ↦ by
      by_cases hw : w ∈ s <;> simp [hw]
  have h_lhs : (truncatedGaussianTilted E v R q s).toReal =
      (truncatedGaussianMGF E v R q * (isotropicGaussianVar E v B).toReal)⁻¹ *
        ∫ w in B, (s.indicator (1 : E → ℝ)) w * Real.exp ⟪q, w⟫_ℝ
          ∂(isotropicGaussianVar E v) := by
    let d : E → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (Real.exp (⟪q, w⟫_ℝ - truncatedGaussianCGF E v R q))
    have hd_meas : Measurable d := by fun_prop
    have hd_lt : ∀ᵐ w ∂truncatedGaussianBall E v R, d w < (∞ : ℝ≥0∞) :=
      .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [← Measure.real_def, ← integral_indicator_one hs, truncatedGaussianTilted_def,
      integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
    have h_integrand : (fun w : E ↦ (d w).toReal • (s.indicator (1 : E → ℝ)) w) =
        fun w : E ↦ (truncatedGaussianMGF E v R q)⁻¹ *
          ((s.indicator (1 : E → ℝ)) w * Real.exp ⟪q, w⟫_ℝ) := by
      ext w
      have hdw : (d w).toReal = Real.exp ⟪q, w⟫_ℝ * (truncatedGaussianMGF E v R q)⁻¹ := by
        dsimp only [d]
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add,
          Real.exp_neg, exp_truncatedGaussianCGF hv hR q]
      rw [smul_eq_mul, hdw]
      ring
    rw [h_integrand, integral_const_mul, truncatedGaussianBall_def, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    simp only [B]
    ring
  have h_rhs : ((((stdGaussian E)[|A]).map T) s).toReal =
      ((stdGaussian E A).toReal)⁻¹ *
        ∫ z in A, (s.indicator (1 : E → ℝ)) (T z) ∂(stdGaussian E) := by
    rw [← Measure.real_def, ← integral_indicator_one hs,
      integral_map hT_meas.aemeasurable hg_meas.aestronglyMeasurable, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have h_toReal : (truncatedGaussianTilted E v R q s).toReal =
      ((((stdGaussian E)[|A]).map T) s).toReal := by
    dsimp only [T] at h_rhs
    rw [h_lhs, h_rhs, hid, hMGF_mul, ← hA_eq]
    field_simp [hA_real_pos.ne', (Real.exp_pos (v * ‖q‖ ^ 2 / 2)).ne']
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h_toReal

/-- Shifted-ball conditioning identity: `truncatedGaussianTilted E v R q` equals the shifted
isotropic Gaussian `(stdGaussian E).map (z ↦ v • q + √v • z)` conditioned on
`Metric.closedBall (0 : E) R`. -/
theorem truncatedGaussianTilted_eq_cond_shifted {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    truncatedGaussianTilted E v R q =
      ((stdGaussian E).map (fun z : E ↦ v • q + Real.sqrt v • z))[|
        Metric.closedBall (0 : E) R] := by
  let T : E → E := fun z ↦ v • q + Real.sqrt v • z
  let B : Set E := Metric.closedBall (0 : E) R
  let A : Set E := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
  have hT_meas : Measurable T := (continuous_const.add (continuous_const_smul _)).measurable
  have hB : MeasurableSet B := measurableSet_closedBall
  have hA : MeasurableSet A := measurableSet_le hT_meas.norm measurable_const
  have hpre : T ⁻¹' B = A := by ext z; simp [T, B, A, Metric.mem_closedBall, dist_zero_right]
  rw [truncatedGaussianTilted_eq_map_cond hv hR q]
  ext s hs
  rw [Measure.map_apply hT_meas hs, cond_apply hA, cond_apply hB,
    Measure.map_apply hT_meas hB, Measure.map_apply hT_meas (hB.inter hs),
    Set.preimage_inter, hpre]

end CameronMartinAndTilting

/-! ### 3. Smoothness, Convexity, Derivatives, and Variance of `H` -/

section SmoothnessAndDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `truncatedGaussianMGF E v R` is `C^∞` on `E` for `0 < v` and `0 < R`. -/
theorem contDiff_truncatedGaussianMGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    ContDiff ℝ (∞ : ℕ∞ω) (truncatedGaussianMGF E v R) := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  let K : Set E := Metric.closedBall (0 : E) R
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let μK : Measure K := Measure.comap Subtype.val (truncatedGaussianBall E v R)
  have hμK_fin : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    have h := (MeasurableEmbedding.subtype_coe hK_meas).comap_apply
      (truncatedGaussianBall E v R) (Set.univ : Set K)
    dsimp only [μK]
    rw [h]
    exact measure_lt_top _ _
  let F : E × E → ℝ := fun pw ↦ Real.exp ⟪pw.1, pw.2⟫_ℝ
  have hF_cd : ContDiff ℝ (∞ : ℕ∞ω) F :=
    (contDiff_inner.comp (contDiff_fst.prodMk contDiff_snd)).exp
  have hcd_on : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : E ↦ ∫ y : K, (1 : ℝ) • F (p, (y : E)) ∂μK) Set.univ :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) (integrable_const (1 : ℝ))
      continuous_subtype_val isOpen_univ hF_cd.contDiffOn fun _ _ _ ↦ Set.mem_univ _
  refine contDiffOn_univ.1 (hcd_on.congr fun p _ ↦ ?_)
  rw [truncatedGaussianMGF_def]
  have h_eq : ∫ y : K, (1 : ℝ) • F (p, (y : E)) ∂μK =
      ∫ w in K, Real.exp ⟪p, w⟫_ℝ ∂(truncatedGaussianBall E v R) := by
    simp only [one_smul, F]
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    exact MeasureTheory.integral_subtype_comap hK_meas (fun w ↦ Real.exp ⟪p, w⟫_ℝ)
  rw [h_eq,
    setIntegral_congr_set (ae_eq_univ.2 (truncatedGaussianBall_compl_closedBall_eq_zero v R)),
    setIntegral_univ]

/-- `truncatedGaussianCGF E v R` is `C^∞` on `E` for `0 < v` and `0 < R`. -/
theorem contDiff_truncatedGaussianCGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    ContDiff ℝ (∞ : ℕ∞ω) (truncatedGaussianCGF E v R) :=
  (contDiff_truncatedGaussianMGF (E := E) hv hR).log
    fun p ↦ (truncatedGaussianMGF_pos hv hR p).ne'

/-- `truncatedGaussianCGF E v R` is convex on `Set.univ` for `0 < v` and `0 < R`. -/
theorem convexOn_truncatedGaussianCGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    ConvexOn ℝ Set.univ (truncatedGaussianCGF E v R) := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  let r₁ : ℝ := a⁻¹
  let r₂ : ℝ := b⁻¹
  have hr : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, by simp [r₁, r₂, hab]⟩
    have ha1 : a < 1 := by linarith
    exact (one_lt_inv₀ ha).2 ha1
  have hfa_lp : MemLp (fun w : E ↦ (Real.exp ⟪p, w⟫_ℝ) ^ a) (ENNReal.ofReal r₁)
      (truncatedGaussianBall E v R) := by
    refine MemLp.of_bound (by fun_prop) (Real.exp (R * ‖p‖) ^ a) ?_
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _)]
    exact Real.rpow_le_rpow (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_inner_le_of_mem_closedBall hw))) ha.le
  have hgb_lp : MemLp (fun w : E ↦ (Real.exp ⟪q, w⟫_ℝ) ^ b) (ENNReal.ofReal r₂)
      (truncatedGaussianBall E v R) := by
    refine MemLp.of_bound (by fun_prop) (Real.exp (R * ‖q‖) ^ b) ?_
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _)]
    exact Real.rpow_le_rpow (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_inner_le_of_mem_closedBall hw))) hb.le
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hr
    (.of_forall fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _)
    (.of_forall fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _) hfa_lp hgb_lp
  have heq_lhs : (fun w : E ↦ Real.exp ⟪a • p + b • q, w⟫_ℝ) =
      fun w : E ↦ (Real.exp ⟪p, w⟫_ℝ) ^ a * (Real.exp ⟪q, w⟫_ℝ) ^ b := by
    ext w
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← Real.exp_mul,
      ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hpow1 : (fun w : E ↦ ((Real.exp ⟪p, w⟫_ℝ) ^ a) ^ r₁) =
      fun w : E ↦ Real.exp ⟪p, w⟫_ℝ := by
    ext w
    rw [← Real.rpow_mul (Real.exp_nonneg _), mul_inv_cancel₀ ha.ne', Real.rpow_one]
  have hpow2 : (fun w : E ↦ ((Real.exp ⟪q, w⟫_ℝ) ^ b) ^ r₂) =
      fun w : E ↦ Real.exp ⟪q, w⟫_ℝ := by
    ext w
    rw [← Real.rpow_mul (Real.exp_nonneg _), mul_inv_cancel₀ hb.ne', Real.rpow_one]
  have hmgf_le : truncatedGaussianMGF E v R (a • p + b • q) ≤
      truncatedGaussianMGF E v R p ^ a * truncatedGaussianMGF E v R q ^ b := by
    rw [truncatedGaussianMGF_def, heq_lhs]
    refine hholder.trans_eq ?_
    rw [hpow1, hpow2, ← truncatedGaussianMGF_def, ← truncatedGaussianMGF_def]
    simp [r₁, r₂]
  have hlog_le := Real.log_le_log (truncatedGaussianMGF_pos hv hR (a • p + b • q)) hmgf_le
  have hp_pos : 0 < truncatedGaussianMGF E v R p := truncatedGaussianMGF_pos hv hR p
  have hq_pos : 0 < truncatedGaussianMGF E v R q := truncatedGaussianMGF_pos hv hR q
  rw [Real.log_mul (Real.rpow_pos_of_pos hp_pos a).ne' (Real.rpow_pos_of_pos hq_pos b).ne',
    Real.log_rpow hp_pos, Real.log_rpow hq_pos] at hlog_le
  simpa [truncatedGaussianCGF, smul_eq_mul] using hlog_le

/-- `truncatedGaussianCGF E v R 0 = 0` for `0 < v` and `0 < R`. -/
theorem truncatedGaussianCGF_zero {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    truncatedGaussianCGF E v R 0 = 0 := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  simp [truncatedGaussianCGF, truncatedGaussianMGF]

/-- `0 ≤ truncatedGaussianCGF E v R p` for all `p : E` when `0 < v` and `0 < R`. -/
theorem truncatedGaussianCGF_nonneg {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    0 ≤ truncatedGaussianCGF E v R p := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  have hint_id : Integrable (fun w : E ↦ w) (truncatedGaussianBall E v R) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (max R 0) ?_
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
    have hwr : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact hwr.trans (le_max_left _ _)
  have hint_zero : ∫ w : E, w ∂(truncatedGaussianBall E v R) = 0 := by
    have hsym : ∫ w : E, w ∂(truncatedGaussianBall E v R) =
        ∫ w : E, -w ∂(truncatedGaussianBall E v R) := by
      conv_lhs => rw [← map_neg_truncatedGaussianBall (E := E) v R]
      exact integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
    rw [integral_neg] at hsym
    have h2 : (2 : ℝ) • ∫ w : E, w ∂(truncatedGaussianBall E v R) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsym
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hlin_int : Integrable (fun w : E ↦ ⟪p, w⟫_ℝ) (truncatedGaussianBall E v R) := by
    refine Integrable.of_bound (by fun_prop) (R * ‖p‖) ?_
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
    exact abs_inner_le_of_mem_closedBall hw
  have hlin_zero : ∫ w : E, ⟪p, w⟫_ℝ ∂(truncatedGaussianBall E v R) = 0 := by
    rw [integral_inner hint_id p, hint_zero, inner_zero_right]
  have hone_le : 1 ≤ truncatedGaussianMGF E v R p := by
    rw [truncatedGaussianMGF_def]
    calc
      (1 : ℝ) = ∫ w : E, (⟪p, w⟫_ℝ + 1) ∂(truncatedGaussianBall E v R) := by
        rw [integral_add hlin_int (integrable_const _), hlin_zero, zero_add]
        simp
      _ ≤ ∫ w : E, Real.exp ⟪p, w⟫_ℝ ∂(truncatedGaussianBall E v R) := by
        refine integral_mono (hlin_int.add (integrable_const _))
          (integrable_exp_inner_truncatedGaussianBall hv hR p) fun w ↦ Real.add_one_le_exp _
  unfold truncatedGaussianCGF
  exact Real.log_nonneg hone_le

private lemma integrable_exp_inner_smul_truncatedGaussianBall {v R : ℝ} (hv : 0 < v) (hR : 0 < R)
    (q : E) :
    Integrable (fun w : E ↦ Real.exp ⟪q, w⟫_ℝ • w) (truncatedGaussianBall E v R) := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  refine Integrable.of_bound (by fun_prop) (Real.exp (R * ‖q‖) * max R 0) ?_
  filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
  have hwr : ‖w‖ ≤ max R 0 := by
    have h : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact h.trans (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_inner_le_of_mem_closedBall hw)))
    hwr (norm_nonneg w) (Real.exp_nonneg _)

/-- Fr\'echet derivative of `truncatedGaussianMGF E v R` at any `p : E`. -/
theorem hasFDerivAt_truncatedGaussianMGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    HasFDerivAt (truncatedGaussianMGF E v R)
      (innerSL ℝ (∫ w : E, Real.exp ⟪p, w⟫_ℝ • w ∂(truncatedGaussianBall E v R))) p := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  let μ := truncatedGaussianBall E v R
  let F : E → E → ℝ := fun q w ↦ Real.exp ⟪q, w⟫_ℝ
  let F' : E → E → E →L[ℝ] ℝ := fun q w ↦ Real.exp ⟪q, w⟫_ℝ • (innerSL ℝ w)
  have hdiff : ∀ᵐ w ∂μ, ∀ q ∈ Metric.ball p 1,
      HasFDerivAt (fun x ↦ F x w) (F' q w) q := .of_forall fun w q _ ↦ by
    have hlin : HasFDerivAt (fun x : E ↦ ⟪x, w⟫_ℝ) (innerSL ℝ w) q := by
      have h := (innerSL ℝ w).hasFDerivAt (x := q)
      simpa [real_inner_comm] using h
    simpa [F, F'] using hlin.exp
  have hbound : ∀ᵐ w ∂μ, ∀ q ∈ Metric.ball p 1,
      ‖F' q w‖ ≤ Real.exp (R * (‖p‖ + 1)) * max R 0 := by
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw q hq
    have hqp : ‖q‖ ≤ ‖p‖ + 1 := by
      have hdist : ‖q - p‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
      calc
        ‖q‖ = ‖p + (q - p)‖ := by abel_nf
        _ ≤ ‖p‖ + ‖q - p‖ := norm_add_le _ _
        _ ≤ ‖p‖ + 1 := by linarith
    have hwr : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hexp : Real.exp ⟪q, w⟫_ℝ ≤ Real.exp (R * (‖p‖ + 1)) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      exact (abs_inner_le_of_mem_closedBall hw).trans
        (mul_le_mul_of_nonneg_left hqp hR.le)
    dsimp only [F']
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), innerSL_apply_norm]
    exact mul_le_mul hexp (hwr.trans (le_max_left _ _)) (norm_nonneg w) (Real.exp_nonneg _)
  have hF_meas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (F q) μ :=
    .of_forall fun q ↦ (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' p) μ := by
    refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul
      (InnerProductSpace.toDual ℝ E).continuous
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p zero_lt_one)
    hF_meas (integrable_exp_inner_truncatedGaussianBall hv hR p) hF'_meas hbound
    (integrable_const _) hdiff
  have hint_eq : (∫ w : E, F' p w ∂μ) =
      innerSL ℝ (∫ w : E, Real.exp ⟪p, w⟫_ℝ • w ∂μ) := by
    ext h
    have hint_vec := integrable_exp_inner_smul_truncatedGaussianBall (E := E) hv hR p
    have hint_F' : Integrable (F' p) μ := by
      refine Integrable.of_bound hF'_meas (Real.exp (R * (‖p‖ + 1)) * max R 0) ?_
      filter_upwards [hbound] with w hw
      exact hw p (Metric.mem_ball_self zero_lt_one)
    have heval := ContinuousLinearMap.integral_apply hint_F' h
    rw [heval, innerSL_apply_apply ℝ, real_inner_comm, ← integral_inner hint_vec h]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F']
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply ℝ, real_inner_smul_right,
      real_inner_comm w h]
  rw [hint_eq] at hfd
  exact hfd

/-- Gradient of `truncatedGaussianMGF E v R` at any `p : E`. -/
theorem hasGradientAt_truncatedGaussianMGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    HasGradientAt (truncatedGaussianMGF E v R)
      (∫ w : E, Real.exp ⟪p, w⟫_ℝ • w ∂(truncatedGaussianBall E v R)) p :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_truncatedGaussianMGF hv hR p)

/-- Explicit formula for `∇ (truncatedGaussianMGF E v R) p`. -/
theorem gradient_truncatedGaussianMGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    ∇ (truncatedGaussianMGF E v R) p =
      ∫ w : E, Real.exp ⟪p, w⟫_ℝ • w ∂(truncatedGaussianBall E v R) :=
  (hasGradientAt_truncatedGaussianMGF hv hR p).gradient

/-- Gradient of `truncatedGaussianCGF E v R` at any `p : E`, expressed as the expectation under the
tilted measure `truncatedGaussianTilted E v R p`. -/
theorem hasGradientAt_truncatedGaussianCGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    HasGradientAt (truncatedGaussianCGF E v R)
      (∫ w : E, w ∂(truncatedGaussianTilted E v R p)) p := by
  have hM_pos : 0 < truncatedGaussianMGF E v R p := truncatedGaussianMGF_pos hv hR p
  have hlog : HasFDerivAt (fun q ↦ Real.log (truncatedGaussianMGF E v R q))
      ((truncatedGaussianMGF E v R p)⁻¹ •
        innerSL ℝ (∫ w : E, Real.exp ⟪p, w⟫_ℝ • w ∂(truncatedGaussianBall E v R))) p :=
    (hasFDerivAt_truncatedGaussianMGF hv hR p).log hM_pos.ne'
  have hgrad_eq : (truncatedGaussianMGF E v R p)⁻¹ •
      ∫ w : E, Real.exp ⟪p, w⟫_ℝ • w ∂(truncatedGaussianBall E v R) =
      ∫ w : E, w ∂(truncatedGaussianTilted E v R p) := by
    let d : E → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (Real.exp (⟪p, w⟫_ℝ - truncatedGaussianCGF E v R p))
    have hd_meas : Measurable d := by fun_prop
    have hd_lt : ∀ᵐ w ∂truncatedGaussianBall E v R, d w < (∞ : ℝ≥0∞) :=
      .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [truncatedGaussianTilted_def,
      integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt, ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hdw : (d w).toReal = (truncatedGaussianMGF E v R p)⁻¹ * Real.exp ⟪p, w⟫_ℝ := by
      dsimp only [d]
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add, Real.exp_neg,
        exp_truncatedGaussianCGF hv hR p, mul_comm]
    dsimp only
    rw [hdw, smul_smul]
  rw [hasGradientAt_iff_hasFDerivAt, ← hgrad_eq, map_smul]
  exact hlog

/-- Explicit formula for `∇ (truncatedGaussianCGF E v R) p`. -/
theorem gradient_truncatedGaussianCGF {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    ∇ (truncatedGaussianCGF E v R) p =
      ∫ w : E, w ∂(truncatedGaussianTilted E v R p) :=
  (hasGradientAt_truncatedGaussianCGF hv hR p).gradient

/-- `∇ (truncatedGaussianCGF E v R) 0 = 0` for `0 < v` and `0 < R`. -/
theorem gradient_truncatedGaussianCGF_zero {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    ∇ (truncatedGaussianCGF E v R) 0 = 0 := by
  have : IsProbabilityMeasure (truncatedGaussianBall E v R) :=
    isProbabilityMeasure_truncatedGaussianBall hv hR
  have hint_id : Integrable (fun w : E ↦ w) (truncatedGaussianBall E v R) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (max R 0) ?_
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
    have hwr : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact hwr.trans (le_max_left _ _)
  have hsym : ∫ w : E, w ∂(truncatedGaussianBall E v R) =
      ∫ w : E, -w ∂(truncatedGaussianBall E v R) := by
    conv_lhs => rw [← map_neg_truncatedGaussianBall (E := E) v R]
    exact integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
  have h0 : ∫ w : E, w ∂(truncatedGaussianBall E v R) = 0 := by
    rw [integral_neg] at hsym
    have h2 : (2 : ℝ) • ∫ w : E, w ∂(truncatedGaussianBall E v R) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hsym
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [gradient_truncatedGaussianCGF hv hR 0, truncatedGaussianTilted_def]
  simp [truncatedGaussianCGF_zero hv hR, h0]

/-- For fixed `p : E`, the scalar slice `t ↦ truncatedGaussianCGF E v R (t • p)` is `C^2`. -/
theorem contDiff_truncatedGaussianCGF_slice {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    ContDiff ℝ 2 (fun t : ℝ ↦ truncatedGaussianCGF E v R (t • p)) :=
  ((contDiff_truncatedGaussianCGF (E := E) hv hR).of_le (by simp)).comp
    (contDiff_id.smul contDiff_const)

private lemma integrable_id_truncatedGaussianTilted {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (q : E) :
    Integrable (fun w : E ↦ w) (truncatedGaussianTilted E v R q) := by
  have : IsProbabilityMeasure (truncatedGaussianTilted E v R q) :=
    isProbabilityMeasure_truncatedGaussianTilted hv hR q
  refine Integrable.of_bound measurable_id.aestronglyMeasurable (max R 0) ?_
  filter_upwards [ae_iff.2 (truncatedGaussianTilted_compl_closedBall_eq_zero v R q)] with w hw
  have hwr : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  exact hwr.trans (le_max_left _ _)

/-- First derivative of the scalar slice `t ↦ truncatedGaussianCGF E v R (t • p)`. -/
theorem hasDerivAt_truncatedGaussianCGF_slice {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p))
      (∫ w : E, ⟪p, w⟫_ℝ ∂(truncatedGaussianTilted E v R (t • p))) t := by
  have hfd : HasFDerivAt (truncatedGaussianCGF E v R)
      (innerSL ℝ (∫ w : E, w ∂(truncatedGaussianTilted E v R (t • p)))) (t • p) :=
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_truncatedGaussianCGF hv hR (t • p))
  have hline : HasDerivAt (fun s : ℝ ↦ s • p) p t := by
    simpa using (hasDerivAt_id t).smul_const p
  have hcomp := hfd.comp_hasDerivAt t hline
  have h_eq : (innerSL ℝ (∫ w : E, w ∂(truncatedGaussianTilted E v R (t • p)))) p =
      ∫ w : E, ⟪p, w⟫_ℝ ∂(truncatedGaussianTilted E v R (t • p)) := by
    rw [innerSL_apply_apply ℝ, real_inner_comm,
      ← integral_inner (integrable_id_truncatedGaussianTilted (E := E) hv hR (t • p)) p]
  rw [h_eq] at hcomp
  exact hcomp

/-- At `t = 0`, the derivative of `t ↦ truncatedGaussianCGF E v R (t • p)` vanishes. -/
theorem deriv_truncatedGaussianCGF_slice_zero {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : E) :
    deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p)) 0 = 0 := by
  rw [(hasDerivAt_truncatedGaussianCGF_slice (E := E) hv hR p 0).deriv, zero_smul]
  have hint := integrable_id_truncatedGaussianTilted (E := E) hv hR (0 : E)
  have h0 : ∫ w : E, w ∂(truncatedGaussianTilted E v R 0) = 0 := by
    rw [← gradient_truncatedGaussianCGF hv hR 0]
    exact gradient_truncatedGaussianCGF_zero hv hR
  rw [integral_inner hint p, h0, inner_zero_right]

/-- Second derivative of the scalar slice `t ↦ truncatedGaussianCGF E v R (t • p)` equals the
variance of `w ↦ ⟪p, w⟫` under the tilted measure `truncatedGaussianTilted E v R (t • p)`. -/
theorem hasDerivAt_deriv_truncatedGaussianCGF_slice {v R : ℝ} (hv : 0 < v) (hR : 0 < R)
    (p : E) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p)))
      (Var[fun w : E ↦ ⟪p, w⟫_ℝ; truncatedGaussianTilted E v R (t • p)]) t := by
  let μ := truncatedGaussianBall E v R
  have : IsProbabilityMeasure μ := isProbabilityMeasure_truncatedGaussianBall hv hR
  have hprob_tilt : IsProbabilityMeasure (truncatedGaussianTilted E v R (t • p)) :=
    isProbabilityMeasure_truncatedGaussianTilted hv hR (t • p)
  let m₀ : ℝ → ℝ := fun s ↦ truncatedGaussianMGF E v R (s • p)
  let m₁ : ℝ → ℝ := fun s ↦ ∫ w : E, ⟪p, w⟫_ℝ * Real.exp (s * ⟪p, w⟫_ℝ) ∂μ
  let m₂ : ℝ → ℝ := fun s ↦ ∫ w : E, ⟪p, w⟫_ℝ ^ 2 * Real.exp (s * ⟪p, w⟫_ℝ) ∂μ
  have hm₀_diff : HasDerivAt m₀ (m₁ t) t := by
    have hfd := (hasFDerivAt_truncatedGaussianMGF (E := E) hv hR (t • p)).comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const p)
    have hint_vec := integrable_exp_inner_smul_truncatedGaussianBall (E := E) hv hR (t • p)
    have h_eq : (innerSL ℝ (∫ w : E, Real.exp ⟪t • p, w⟫_ℝ • w ∂μ)) p = m₁ t := by
      rw [innerSL_apply_apply ℝ, real_inner_comm, ← integral_inner hint_vec p]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp [real_inner_smul_right, real_inner_smul_left, mul_comm]
    rw [h_eq] at hfd
    exact hfd
  let F : ℝ → E → ℝ := fun s w ↦ ⟪p, w⟫_ℝ * Real.exp (s * ⟪p, w⟫_ℝ)
  let F' : ℝ → E → ℝ := fun s w ↦ ⟪p, w⟫_ℝ ^ 2 * Real.exp (s * ⟪p, w⟫_ℝ)
  have hm₁_int : ∀ s : ℝ, Integrable (F s) μ := fun s ↦ by
    refine Integrable.of_bound (by fun_prop) (R * ‖p‖ * Real.exp (R * (|s| * ‖p‖))) ?_
    filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw
    have habs : |⟪p, w⟫_ℝ| ≤ R * ‖p‖ := abs_inner_le_of_mem_closedBall hw
    have hpow : Real.exp (s * ⟪p, w⟫_ℝ) ≤ Real.exp (R * (|s| * ‖p‖)) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        s * ⟪p, w⟫_ℝ ≤ |s * ⟪p, w⟫_ℝ| := le_abs_self _
        _ = |s| * |⟪p, w⟫_ℝ| := abs_mul _ _
        _ ≤ |s| * (R * ‖p‖) := mul_le_mul_of_nonneg_left habs (abs_nonneg s)
        _ = R * (|s| * ‖p‖) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul habs hpow (Real.exp_nonneg _) (mul_nonneg hR.le (norm_nonneg p))
  have hm₁_diff : HasDerivAt m₁ (m₂ t) t := by
    have hdiff : ∀ᵐ w ∂μ, ∀ s ∈ Metric.ball t 1, HasDerivAt (fun x ↦ F x w) (F' s w) s :=
      .of_forall fun w s _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ x * ⟪p, w⟫_ℝ) ⟪p, w⟫_ℝ s := by
          simpa using (hasDerivAt_id s).mul_const ⟪p, w⟫_ℝ
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x * ⟪p, w⟫_ℝ))
            (Real.exp (s * ⟪p, w⟫_ℝ) * ⟪p, w⟫_ℝ) s := hlin.exp
        simpa [F, F', sq, mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul ⟪p, w⟫_ℝ
    let B₁ : ℝ := (R * ‖p‖) ^ 2 * Real.exp (R * ((|t| + 1) * ‖p‖))
    have hbound : ∀ᵐ w ∂μ, ∀ s ∈ Metric.ball t 1, ‖F' s w‖ ≤ B₁ := by
      filter_upwards [ae_mem_closedBall_truncatedGaussianBall (E := E) v R] with w hw s hs
      have habs : |⟪p, w⟫_ℝ| ≤ R * ‖p‖ := abs_inner_le_of_mem_closedBall hw
      have hs_abs : |s| ≤ |t| + 1 := by
        have hst : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have h := abs_sub_abs_le_abs_sub s t
        linarith
      have hsq : ⟪p, w⟫_ℝ ^ 2 ≤ (R * ‖p‖) ^ 2 := by nlinarith [abs_nonneg ⟪p, w⟫_ℝ, sq_abs ⟪p, w⟫_ℝ]
      have hexp : Real.exp (s * ⟪p, w⟫_ℝ) ≤ Real.exp (R * ((|t| + 1) * ‖p‖)) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          s * ⟪p, w⟫_ℝ ≤ |s| * |⟪p, w⟫_ℝ| := (le_abs_self _).trans (by rw [abs_mul])
          _ ≤ (|t| + 1) * (R * ‖p‖) :=
            mul_le_mul hs_abs habs (abs_nonneg _) (by positivity)
          _ = R * ((|t| + 1) * ‖p‖) := by ring
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul hsq hexp (Real.exp_nonneg _) (by positivity)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      (.of_forall fun s ↦ (hm₁_int s).aestronglyMeasurable) (hm₁_int t)
      (by fun_prop) hbound (integrable_const B₁) hdiff).2
  have hderiv_eq : deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p)) =
      fun s ↦ m₁ s * (m₀ s)⁻¹ := by
    ext s
    rw [(hasDerivAt_truncatedGaussianCGF_slice (E := E) hv hR p s).deriv]
    let d : E → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (Real.exp (⟪s • p, w⟫_ℝ - truncatedGaussianCGF E v R (s • p)))
    have hd_meas : Measurable d := by fun_prop
    have hd_lt : ∀ᵐ w ∂μ, d w < (∞ : ℝ≥0∞) := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [truncatedGaussianTilted_def, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
    have h_eq : (fun w : E ↦ (d w).toReal • ⟪p, w⟫_ℝ) =
        fun w : E ↦ (m₀ s)⁻¹ * (⟪p, w⟫_ℝ * Real.exp (s * ⟪p, w⟫_ℝ)) := by
      ext w
      have hdw : (d w).toReal = (m₀ s)⁻¹ * Real.exp (s * ⟪p, w⟫_ℝ) := by
        dsimp only [d, m₀]
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add, Real.exp_neg,
          exp_truncatedGaussianCGF hv hR (s • p), real_inner_smul_left, mul_comm]
      rw [smul_eq_mul, hdw]
      ring
    rw [h_eq, integral_const_mul, mul_comm]
  have hm₀_ne : m₀ t ≠ 0 := (truncatedGaussianMGF_pos hv hR (t • p)).ne'
  have hquot : HasDerivAt (fun s ↦ m₁ s * (m₀ s)⁻¹)
      (m₂ t * (m₀ t)⁻¹ + m₁ t * (-m₁ t / (m₀ t) ^ 2)) t :=
    hm₁_diff.mul (hm₀_diff.inv hm₀_ne)
  rw [hderiv_eq]
  have hmemLp : MemLp (fun w : E ↦ ⟪p, w⟫_ℝ) 2 (truncatedGaussianTilted E v R (t • p)) := by
    refine MemLp.of_bound (by fun_prop) (R * ‖p‖) ?_
    filter_upwards [ae_iff.2 (truncatedGaussianTilted_compl_closedBall_eq_zero v R (t • p))]
      with w hw
    exact abs_inner_le_of_mem_closedBall hw
  rw [variance_eq_sub hmemLp]
  let d : E → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (Real.exp (⟪t • p, w⟫_ℝ - truncatedGaussianCGF E v R (t • p)))
  have hd_meas : Measurable d := by fun_prop
  have hd_lt : ∀ᵐ w ∂μ, d w < (∞ : ℝ≥0∞) := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hE1 : ∫ w : E, ⟪p, w⟫_ℝ ∂(truncatedGaussianTilted E v R (t • p)) = m₁ t * (m₀ t)⁻¹ := by
    have h := congrFun hderiv_eq t
    rw [(hasDerivAt_truncatedGaussianCGF_slice (E := E) hv hR p t).deriv] at h
    exact h
  have hE2 : ∫ w : E, ((fun w : E ↦ ⟪p, w⟫_ℝ) ^ 2) w ∂(truncatedGaussianTilted E v R (t • p)) =
      m₂ t * (m₀ t)⁻¹ := by
    rw [truncatedGaussianTilted_def, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
    have h_eq : (fun w : E ↦ (d w).toReal • ⟪p, w⟫_ℝ ^ 2) =
        fun w : E ↦ (m₀ t)⁻¹ * (⟪p, w⟫_ℝ ^ 2 * Real.exp (t * ⟪p, w⟫_ℝ)) := by
      ext w
      have hdw : (d w).toReal = (m₀ t)⁻¹ * Real.exp (t * ⟪p, w⟫_ℝ) := by
        dsimp only [d, m₀]
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add, Real.exp_neg,
          exp_truncatedGaussianCGF hv hR (t • p), real_inner_smul_left, mul_comm]
      rw [smul_eq_mul, hdw]
      ring
    simp only [Pi.pow_apply, h_eq, integral_const_mul, m₂]
    ring
  rw [hE1, hE2]
  have hval : m₂ t * (m₀ t)⁻¹ + m₁ t * (-m₁ t / (m₀ t) ^ 2) =
      m₂ t * (m₀ t)⁻¹ - (m₁ t * (m₀ t)⁻¹) ^ 2 := by
    field_simp [hm₀_ne]
    ring
  rw [← hval]
  exact hquot

/-- Exact formula `deriv (deriv g_p) t = Var[w ↦ ⟪p, w⟫; truncatedGaussianTilted E v R (t • p)]`.
-/
theorem secondDeriv_truncatedGaussianCGF_slice {v R : ℝ} (hv : 0 < v) (hR : 0 < R)
    (p : E) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p))) t =
      Var[fun w : E ↦ ⟪p, w⟫_ℝ; truncatedGaussianTilted E v R (t • p)] :=
  (hasDerivAt_deriv_truncatedGaussianCGF_slice hv hR p t).deriv

/-- Second-order Taylor integral representation `H p = ∫_0^1 (1 - t) g_p''(t) dt`. -/
theorem truncatedGaussianCGF_eq_integral_secondDeriv {v R : ℝ} (hv : 0 < v) (hR : 0 < R)
    (p : E) :
    truncatedGaussianCGF E v R p =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * deriv (deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p))) t := by
  let g : ℝ → ℝ := fun s ↦ truncatedGaussianCGF E v R (s • p)
  let F : ℝ → ℝ := fun t ↦ (1 - t) * deriv g t + g t
  have hcd : ContDiff ℝ 2 g := contDiff_truncatedGaussianCGF_slice (E := E) hv hR p
  have hderiv1 : ∀ t : ℝ, HasDerivAt g (deriv g t) t := fun t ↦
    hasDerivAt_truncatedGaussianCGF_slice (E := E) hv hR p t |>.congr_deriv
      (hasDerivAt_truncatedGaussianCGF_slice (E := E) hv hR p t).deriv.symm
  have hderiv2 : ∀ t : ℝ, HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t ↦
    hasDerivAt_deriv_truncatedGaussianCGF_slice (E := E) hv hR p t |>.congr_deriv
      (hasDerivAt_deriv_truncatedGaussianCGF_slice (E := E) hv hR p t).deriv.symm
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * deriv (deriv g) t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      exact hsub.congr_deriv (by norm_num)
    have hprod := h1.mul (hderiv2 t)
    have hsum := hprod.add (hderiv1 t)
    exact hsum.congr_deriv (by ring)
  have hcd1 : ContDiff ℝ 1 (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hcd).2.2
  have hcont_g'' : Continuous (deriv (deriv g)) := hcd1.continuous_deriv le_rfl
  have hF'_cont : Continuous (fun t : ℝ ↦ (1 - t) * deriv (deriv g) t) :=
    (continuous_const.sub continuous_id).mul hcont_g''
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    hF'_cont.continuousOn.intervalIntegrable
  rw [hftc]
  simp [F, g, truncatedGaussianCGF_zero hv hR, deriv_truncatedGaussianCGF_slice_zero hv hR p]

end SmoothnessAndDerivatives

end PaperLib.ProbabilityTheory
