/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Rectified Flow Linear Interpolation Channel, Posterior, and Tweedie Identities

Foundational probabilistic and differential-analytic framework for the linear interpolation
(rectified flow) coupling $X_t = t X_1 + (1 - t) X_0$ between an arbitrary target probability
measure $P$ on a finite-dimensional real inner product space $E$ ($X_1 \sim P$) and an independent
standard Gaussian source $X_0 \sim \mathrm{stdGaussian}\ E$:

1. **Scale reparametrization and Ornstein--Uhlenbeck reduction**:
   $\sigma_t = \sqrt{t^2 + (1 - t)^2} > 0$ (`PaperLib.ProbabilityTheory.rectifiedFlowScale`) and
   $\tilde{\sigma}_t = (1 - t) / \sigma_t$ (`PaperLib.ProbabilityTheory.rectifiedFlowOUSigma`)
   reduce `PaperLib.ProbabilityTheory.rectifiedFlowInterp` to a rescaled Ornstein--Uhlenbeck
   channel.
2. **Marginal law, Lebesgue density, and reverse conditional kernel**:
   `PaperLib.ProbabilityTheory.rectifiedFlowLaw`, `PaperLib.ProbabilityTheory.rectifiedFlowPDF`,
   `PaperLib.ProbabilityTheory.rectifiedFlowPosterior`, and
   `PaperLib.ProbabilityTheory.rectifiedFlowPosteriorKernel`, with Lebesgue density representation,
   strict positivity, smoothness, and `condDistrib` disintegration.
3. **Posterior mean, posterior covariance matrix, true velocity, and score**:
   `PaperLib.ProbabilityTheory.rectifiedFlowCondMean`,
   `PaperLib.ProbabilityTheory.rectifiedFlowCondCov`,
   `PaperLib.ProbabilityTheory.rectifiedFlowVelocity`, and
   `PaperLib.ProbabilityTheory.rectifiedFlowScore`.
4. **First- and second-order Tweedie identities and smoothness**:
   affine bridges between $\mu_{1|t}(x)$, $v_t(x)$, and $s_t(x)$ for $t \in (0, 1)$, Fr\'echet
   derivative formulas expressing $D\mu_{1|t}(x)$, $Dv_t(x)$, and $Ds_t(x)$ via
   $\mathrm{Cov}_{1|t}(x)$, and $C^2$ regularity.
5. **Non-vacuity witnesses**:
   exact closed-form evaluations for $P = \mathrm{stdGaussian}$ and $P = \delta_0$.

## Main declarations

- `PaperLib.ProbabilityTheory.rectifiedFlowScale`,
  `PaperLib.ProbabilityTheory.rectifiedFlowOUSigma`,
  `PaperLib.ProbabilityTheory.rectifiedFlowInterp`,
  `PaperLib.ProbabilityTheory.rectifiedFlowInterp_eq_smul_ouPerturb`.
- `PaperLib.ProbabilityTheory.rectifiedFlowLaw`, `PaperLib.ProbabilityTheory.rectifiedFlowPDF`,
  `PaperLib.ProbabilityTheory.rectifiedFlowLaw_eq_withDensity`,
  `PaperLib.ProbabilityTheory.rectifiedFlowPDF_pos`,
  `PaperLib.ProbabilityTheory.contDiff_rectifiedFlowPDF`.
- `PaperLib.ProbabilityTheory.rectifiedFlowPosterior`,
  `PaperLib.ProbabilityTheory.rectifiedFlowPosteriorKernel`,
  `PaperLib.ProbabilityTheory.rectifiedFlowPosterior_eq_expQuadLinearTilt`,
  `PaperLib.ProbabilityTheory.rectifiedFlowPosterior_zero`,
  `PaperLib.ProbabilityTheory.condDistrib_fst_rectifiedFlowInterp_ae_eq`.
- `PaperLib.ProbabilityTheory.rectifiedFlowCondMean`,
  `PaperLib.ProbabilityTheory.rectifiedFlowCondCov`,
  `PaperLib.ProbabilityTheory.rectifiedFlowVelocity`,
  `PaperLib.ProbabilityTheory.rectifiedFlowScore`,
  `PaperLib.ProbabilityTheory.posSemidef_rectifiedFlowCondCov`,
  `PaperLib.ProbabilityTheory.isHermitian_rectifiedFlowCondCov`.
- `PaperLib.ProbabilityTheory.rectifiedFlowCondMean_eq_score`,
  `PaperLib.ProbabilityTheory.rectifiedFlowVelocity_eq_score`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_rectifiedFlowCondMean`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_rectifiedFlowVelocity`,
  `PaperLib.ProbabilityTheory.fderiv_rectifiedFlowVelocity`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_rectifiedFlowScore`,
  `PaperLib.ProbabilityTheory.fderiv_rectifiedFlowScore`,
  `PaperLib.ProbabilityTheory.contDiff_rectifiedFlowCondMean`,
  `PaperLib.ProbabilityTheory.contDiff_rectifiedFlowVelocity`,
  `PaperLib.ProbabilityTheory.contDiff_rectifiedFlowScore`.
-/

public section

noncomputable section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open MeasureTheory Matrix Real InnerProductSpace
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

section ScalingAndInterp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean scale factor $\sigma_t = \sqrt{t^2 + (1 - t)^2}$ of $t X_1 + (1 - t) X_0$. -/
def rectifiedFlowScale (t : ℝ) : ℝ := √(t ^ 2 + (1 - t) ^ 2)

/-- Defining formula for `rectifiedFlowScale`. -/
theorem rectifiedFlowScale_def (t : ℝ) : rectifiedFlowScale t = √(t ^ 2 + (1 - t) ^ 2) := by rfl

private lemma sq_add_one_sub_sq_pos (t : ℝ) : 0 < t ^ 2 + (1 - t) ^ 2 := by
  nlinarith [sq_nonneg (2 * t - 1)]

/-- Strict positivity of `rectifiedFlowScale t` for all $t \in \mathbb{R}$. -/
theorem rectifiedFlowScale_pos (t : ℝ) : 0 < rectifiedFlowScale t :=
  Real.sqrt_pos.mpr (sq_add_one_sub_sq_pos t)

/-- Nonnegativity of `rectifiedFlowScale t` for all $t \in \mathbb{R}$. -/
theorem rectifiedFlowScale_nonneg (t : ℝ) : 0 ≤ rectifiedFlowScale t :=
  (rectifiedFlowScale_pos t).le

/-- Nonvanishing of `rectifiedFlowScale t` for all $t \in \mathbb{R}$. -/
theorem rectifiedFlowScale_ne_zero (t : ℝ) : rectifiedFlowScale t ≠ 0 :=
  (rectifiedFlowScale_pos t).ne'

/-- Square identity $(\sigma_t)^2 = t^2 + (1 - t)^2$. -/
theorem sq_rectifiedFlowScale (t : ℝ) : rectifiedFlowScale t ^ 2 = t ^ 2 + (1 - t) ^ 2 :=
  Real.sq_sqrt (sq_add_one_sub_sq_pos t).le

/-- At $t = 0$, `rectifiedFlowScale 0 = 1`. -/
@[simp] theorem rectifiedFlowScale_zero : rectifiedFlowScale 0 = 1 := by simp [rectifiedFlowScale]

/-- At $t = 1$, `rectifiedFlowScale 1 = 1`. -/
@[simp] theorem rectifiedFlowScale_one : rectifiedFlowScale 1 = 1 := by simp [rectifiedFlowScale]

/-- Smoothness of `rectifiedFlowScale` of arbitrary order. -/
theorem contDiff_rectifiedFlowScale {n : WithTop ℕ∞} : ContDiff ℝ n rectifiedFlowScale :=
  ((contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2)).sqrt
    fun t ↦ (sq_add_one_sub_sq_pos t).ne'

/-- Continuity of `rectifiedFlowScale`. -/
@[fun_prop] theorem continuous_rectifiedFlowScale : Continuous rectifiedFlowScale :=
  (contDiff_rectifiedFlowScale (n := 1)).continuous

/-- Effective Ornstein--Uhlenbeck noise parameter $\tilde{\sigma}_t = (1 - t) / \sigma_t$. -/
def rectifiedFlowOUSigma (t : ℝ) : ℝ := (1 - t) / rectifiedFlowScale t

/-- Defining formula for `rectifiedFlowOUSigma`. -/
theorem rectifiedFlowOUSigma_def (t : ℝ) :
    rectifiedFlowOUSigma t = (1 - t) / rectifiedFlowScale t := by rfl

/-- At $t = 0$, `rectifiedFlowOUSigma 0 = 1`. -/
@[simp] theorem rectifiedFlowOUSigma_zero : rectifiedFlowOUSigma 0 = 1 := by
  simp [rectifiedFlowOUSigma]

/-- At $t = 1$, `rectifiedFlowOUSigma 1 = 0`. -/
@[simp] theorem rectifiedFlowOUSigma_one : rectifiedFlowOUSigma 1 = 0 := by
  simp [rectifiedFlowOUSigma]

/-- Strict positivity of `rectifiedFlowOUSigma t` for $t < 1$. -/
theorem rectifiedFlowOUSigma_pos {t : ℝ} (ht : t < 1) : 0 < rectifiedFlowOUSigma t :=
  div_pos (sub_pos.mpr ht) (rectifiedFlowScale_pos t)

/-- Nonnegativity of `rectifiedFlowOUSigma t` for $t \le 1$. -/
theorem rectifiedFlowOUSigma_nonneg {t : ℝ} (ht : t ≤ 1) : 0 ≤ rectifiedFlowOUSigma t :=
  div_nonneg (sub_nonneg.mpr ht) (rectifiedFlowScale_nonneg t)

/-- Upper bound `rectifiedFlowOUSigma t ≤ 1` for $0 \le t$. -/
theorem rectifiedFlowOUSigma_le_one {t : ℝ} (ht : 0 ≤ t) : rectifiedFlowOUSigma t ≤ 1 := by
  rw [rectifiedFlowOUSigma_def, div_le_one (rectifiedFlowScale_pos t)]
  rcases le_or_gt 1 t with _ | _
  · linarith [rectifiedFlowScale_pos t]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (rectifiedFlowScale_nonneg t) ?_
    rw [sq_rectifiedFlowScale]; linarith [pow_nonneg ht 2]

/-- Algebraic identity $1 - \tilde{\sigma}_t^2 = t^2 / (t^2 + (1 - t)^2)$. -/
theorem one_sub_rectifiedFlowOUSigma_sq (t : ℝ) :
    1 - rectifiedFlowOUSigma t ^ 2 = t ^ 2 / (t ^ 2 + (1 - t) ^ 2) := by
  rw [rectifiedFlowOUSigma_def, div_pow, sq_rectifiedFlowScale]
  field_simp [(sq_add_one_sub_sq_pos t).ne']; ring

/-- Signal coefficient identity $\sqrt{1 - \tilde{\sigma}_t^2} = t / \sigma_t$ for $0 \le t$. -/
theorem sqrt_one_sub_rectifiedFlowOUSigma_sq {t : ℝ} (ht : 0 ≤ t) :
    √(1 - rectifiedFlowOUSigma t ^ 2) = t / rectifiedFlowScale t := by
  rw [one_sub_rectifiedFlowOUSigma_sq, ← sq_rectifiedFlowScale, Real.sqrt_div (sq_nonneg t),
    Real.sqrt_sq ht, Real.sqrt_sq (rectifiedFlowScale_nonneg t)]

/-- Quadratic tilt parameter identity
$(1 - \tilde{\sigma}_t^2) / \tilde{\sigma}_t^2 = t^2 / (1 - t)^2$ for $t \ne 1$. -/
theorem one_sub_rectifiedFlowOUSigma_sq_div_sq {t : ℝ} (ht : t ≠ 1) :
    (1 - rectifiedFlowOUSigma t ^ 2) / rectifiedFlowOUSigma t ^ 2 = t ^ 2 / (1 - t) ^ 2 := by
  rw [one_sub_rectifiedFlowOUSigma_sq, rectifiedFlowOUSigma_def, div_pow, sq_rectifiedFlowScale]
  field_simp [sub_ne_zero.mpr ht.symm, rectifiedFlowScale_ne_zero t]

/-- Linear tilt parameter identity
$(\sqrt{1 - \tilde{\sigma}_t^2} / \tilde{\sigma}_t^2) \cdot (\sigma_t^{-1} x) =
(t / (1 - t)^2) x$ for $0 \le t$ and $t \ne 1$. -/
theorem sqrt_one_sub_rectifiedFlowOUSigma_sq_div_sq_smul {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≠ 1)
    (x : E) :
    (√(1 - rectifiedFlowOUSigma t ^ 2) / rectifiedFlowOUSigma t ^ 2) •
        ((rectifiedFlowScale t)⁻¹ • x) = (t / (1 - t) ^ 2) • x := by
  rw [sqrt_one_sub_rectifiedFlowOUSigma_sq ht₀, rectifiedFlowOUSigma_def, div_pow, smul_smul]
  congr 1; field_simp [sub_ne_zero.mpr ht₁.symm, rectifiedFlowScale_ne_zero t]

/-- Linear interpolation map $(x_1, x_0) \mapsto t x_1 + (1 - t) x_0$. -/
def rectifiedFlowInterp (t : ℝ) (p : E × E) : E := t • p.1 + (1 - t) • p.2

/-- Defining formula for `rectifiedFlowInterp`. -/
theorem rectifiedFlowInterp_def (t : ℝ) (p : E × E) :
    rectifiedFlowInterp t p = t • p.1 + (1 - t) • p.2 := by rfl

/-- At $t = 0$, `rectifiedFlowInterp 0` reduces to the second projection. -/
@[simp] theorem rectifiedFlowInterp_zero (p : E × E) : rectifiedFlowInterp 0 p = p.2 := by
  simp [rectifiedFlowInterp]

/-- At $t = 1$, `rectifiedFlowInterp 1` reduces to the first projection. -/
@[simp] theorem rectifiedFlowInterp_one (p : E × E) : rectifiedFlowInterp 1 p = p.1 := by
  simp [rectifiedFlowInterp]

/-- Joint continuity of `rectifiedFlowInterp t` in $(x_1, x_0)$. -/
@[fun_prop] theorem continuous_rectifiedFlowInterp (t : ℝ) :
    Continuous (rectifiedFlowInterp (E := E) t) := by unfold rectifiedFlowInterp; fun_prop

/-- Joint measurability of `rectifiedFlowInterp t`. -/
@[fun_prop] theorem measurable_rectifiedFlowInterp [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (t : ℝ) : Measurable (rectifiedFlowInterp (E := E) t) :=
  (continuous_rectifiedFlowInterp t).measurable

/-- Exact reduction of `rectifiedFlowInterp` to a rescaled Ornstein--Uhlenbeck
perturbation for $0 \le t$. -/
theorem rectifiedFlowInterp_eq_smul_ouPerturb {t : ℝ} (ht₀ : 0 ≤ t) (p : E × E) :
    rectifiedFlowInterp t p = rectifiedFlowScale t • ouPerturb (rectifiedFlowOUSigma t) p := by
  have hr_ne : rectifiedFlowScale t ≠ 0 := rectifiedFlowScale_ne_zero t
  rw [rectifiedFlowInterp_def, ouPerturb_def, smul_add, smul_smul, smul_smul,
    sqrt_one_sub_rectifiedFlowOUSigma_sq ht₀, rectifiedFlowOUSigma_def,
    mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne]

end ScalingAndInterp

section MarginalPDF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Lebesgue density $p_t(x) = \sigma_t^{-d}\,q_P(\sigma_t^{-1} x, \tilde{\sigma}_t)$ of
`rectifiedFlowLaw P t` for $t < 1$. -/
def rectifiedFlowPDF (P : Measure E) (t : ℝ) (x : E) : ℝ :=
  (rectifiedFlowScale t) ^ (-(Module.finrank ℝ E : ℝ)) *
    ouSmoothedPDF P (rectifiedFlowOUSigma t) ((rectifiedFlowScale t)⁻¹ • x)

/-- Defining formula for `rectifiedFlowPDF`. -/
theorem rectifiedFlowPDF_def (P : Measure E) (t : ℝ) (x : E) :
    rectifiedFlowPDF P t x =
      (rectifiedFlowScale t) ^ (-(Module.finrank ℝ E : ℝ)) *
        ouSmoothedPDF P (rectifiedFlowOUSigma t) ((rectifiedFlowScale t)⁻¹ • x) := by rfl

/-- Nonnegativity of `rectifiedFlowPDF P t x` everywhere. -/
theorem rectifiedFlowPDF_nonneg (P : Measure E) (t : ℝ) (x : E) : 0 ≤ rectifiedFlowPDF P t x :=
  mul_nonneg (Real.rpow_nonneg (rectifiedFlowScale_nonneg t) _) (ouSmoothedPDF_nonneg P _ _)

/-- At $t = 0$, `rectifiedFlowPDF P 0` is the standard Gaussian density. -/
@[simp] theorem rectifiedFlowPDF_zero (P : Measure E) [IsProbabilityMeasure P] (x : E) :
    rectifiedFlowPDF P 0 x =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2) := by
  simp [rectifiedFlowPDF_def]

/-- For $1 \le t$, `rectifiedFlowPDF P t` vanishes identically. -/
theorem rectifiedFlowPDF_of_one_le (P : Measure E) {t : ℝ} (ht : 1 ≤ t) (x : E) :
    rectifiedFlowPDF P t x = 0 := by
  have hσ : rectifiedFlowOUSigma t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (rectifiedFlowScale_nonneg t)
  simp [rectifiedFlowPDF_def, ouSmoothedPDF_of_nonpos P hσ]

/-- Strict positivity of `rectifiedFlowPDF P t x` for $t < 1$. -/
theorem rectifiedFlowPDF_pos [OpensMeasurableSpace E] (P : Measure E) [IsFiniteMeasure P]
    [NeZero P] {t : ℝ} (ht : t < 1) (x : E) : 0 < rectifiedFlowPDF P t x :=
  mul_pos (Real.rpow_pos_of_pos (rectifiedFlowScale_pos t) _)
    (ouSmoothedPDF_pos P (rectifiedFlowOUSigma_pos ht) _)

/-- Continuity of `rectifiedFlowPDF P t` for any finite measure `P`. -/
@[fun_prop] theorem continuous_rectifiedFlowPDF [OpensMeasurableSpace E] (P : Measure E)
    [IsFiniteMeasure P] (t : ℝ) : Continuous (rectifiedFlowPDF P t) := by
  unfold rectifiedFlowPDF
  exact continuous_const.mul
    ((continuous_ouSmoothedPDF P (rectifiedFlowOUSigma t)).comp (continuous_const_smul _))

/-- Measurability of `rectifiedFlowPDF P t` for any finite measure `P`. -/
@[fun_prop] theorem measurable_rectifiedFlowPDF [OpensMeasurableSpace E] (P : Measure E)
    [IsFiniteMeasure P] (t : ℝ) : Measurable (rectifiedFlowPDF P t) :=
  (continuous_rectifiedFlowPDF P t).measurable

/-- Exponential-quadratic-linear partition factorization of `rectifiedFlowPDF`
for $0 \le t < 1$. -/
theorem rectifiedFlowPDF_eq_mul_expQuadPartition (P : Measure E) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t < 1) (x : E) :
    rectifiedFlowPDF P t x =
      (2 * π * (1 - t) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-‖x‖ ^ 2 / (2 * (1 - t) ^ 2)) *
        expQuadPartition P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) := by
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := rectifiedFlowScale t
  let σ : ℝ := rectifiedFlowOUSigma t
  have hr_pos : 0 < r := rectifiedFlowScale_pos t
  have hσ₀ : 0 < σ := rectifiedFlowOUSigma_pos ht₁
  have hrσ : r * σ = 1 - t := mul_div_cancel₀ _ hr_pos.ne'
  rw [rectifiedFlowPDF_def,
    ouSmoothedPDF_eq_mul_expQuadPartition P hσ₀ (rectifiedFlowOUSigma_le_one ht₀) (r⁻¹ • x),
    sqrt_one_sub_rectifiedFlowOUSigma_sq_div_sq_smul ht₀ ht₁.ne x,
    one_sub_rectifiedFlowOUSigma_sq_div_sq ht₁.ne]
  have hpref : r ^ (-(d : ℝ)) * (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) =
      (2 * π * (1 - t) ^ 2) ^ (-(d : ℝ) / 2) := by
    have hr_pow : r ^ (-(d : ℝ)) = (r ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    rw [hr_pow, ← mul_rpow (by positivity) (by positivity)]
    congr 1; calc r ^ 2 * (2 * π * σ ^ 2) = 2 * π * (r * σ) ^ 2 := by ring
      _ = 2 * π * (1 - t) ^ 2 := by rw [hrσ]
  have hexp : exp (-‖r⁻¹ • x‖ ^ 2 / (2 * σ ^ 2)) = exp (-‖x‖ ^ 2 / (2 * (1 - t) ^ 2)) := by
    congr 1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, ← hrσ]
    field_simp [hr_pos.ne', hσ₀.ne']
  calc r ^ (-(d : ℝ)) *
          ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * exp (-‖r⁻¹ • x‖ ^ 2 / (2 * σ ^ 2)) *
            expQuadPartition P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))
      = (r ^ (-(d : ℝ)) * (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) *
          exp (-‖r⁻¹ • x‖ ^ 2 / (2 * σ ^ 2)) *
          expQuadPartition P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) := by ring
    _ = _ := by rw [hpref, hexp]

end MarginalPDF

section MarginalLawAndPosterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Marginal law of $X_t = t X_1 + (1 - t) X_0$ under
$(X_1, X_0) \sim P \otimes \mathrm{stdGaussian}\ E$. -/
def rectifiedFlowLaw (P : Measure E) (t : ℝ) : Measure E :=
  (P.prod (stdGaussian E)).map (rectifiedFlowInterp t)

/-- Defining formula for `rectifiedFlowLaw`. -/
theorem rectifiedFlowLaw_def (P : Measure E) (t : ℝ) :
    rectifiedFlowLaw P t = (P.prod (stdGaussian E)).map (rectifiedFlowInterp t) := by rfl

/-- `rectifiedFlowLaw P t` is a probability measure whenever `P` is. -/
instance isProbabilityMeasure_rectifiedFlowLaw (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (rectifiedFlowLaw P t) := by rw [rectifiedFlowLaw_def]; infer_instance

/-- At $t = 0$, `rectifiedFlowLaw P 0` equals `stdGaussian E`. -/
@[simp] theorem rectifiedFlowLaw_zero (P : Measure E) [IsProbabilityMeasure P] :
    rectifiedFlowLaw P 0 = stdGaussian E := by
  have hfun : (rectifiedFlowInterp (E := E) 0) = Prod.snd := funext rectifiedFlowInterp_zero
  rw [rectifiedFlowLaw_def, hfun, Measure.map_snd_prod, measure_univ, one_smul]

/-- At $t = 1$, `rectifiedFlowLaw P 1` recovers `P`. -/
@[simp] theorem rectifiedFlowLaw_one (P : Measure E) : rectifiedFlowLaw P 1 = P := by
  have hfun : (rectifiedFlowInterp (E := E) 1) = Prod.fst := funext rectifiedFlowInterp_one
  rw [rectifiedFlowLaw_def, hfun, Measure.map_fst_prod, measure_univ, one_smul]

/-- Pushforward relation `rectifiedFlowLaw P t = (ouLaw P (rectifiedFlowOUSigma t)).map (σ_t • ·)`
for $0 \le t$. -/
theorem rectifiedFlowLaw_eq_map_smul_ouLaw [BorelSpace E] (P : Measure E) {t : ℝ} (ht₀ : 0 ≤ t) :
    rectifiedFlowLaw P t =
      (ouLaw P (rectifiedFlowOUSigma t)).map (fun u ↦ rectifiedFlowScale t • u) := by
  have hcomp : (rectifiedFlowInterp (E := E) t) =
      (fun u : E ↦ rectifiedFlowScale t • u) ∘ ouPerturb (rectifiedFlowOUSigma t) :=
    funext (rectifiedFlowInterp_eq_smul_ouPerturb ht₀)
  rw [rectifiedFlowLaw_def, ouLaw_def, hcomp,
    ← Measure.map_map (by fun_prop) (measurable_ouPerturb _)]

section BorelPosterior

variable [BorelSpace E]

/-- Lebesgue density representation `rectifiedFlowLaw P t = volume.withDensity (ofReal ∘ p_t)`
for $0 \le t < 1$ and any probability measure `P`. -/
theorem rectifiedFlowLaw_eq_withDensity (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    rectifiedFlowLaw P t =
      volume.withDensity fun x ↦ ENNReal.ofReal (rectifiedFlowPDF P t x) := by
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := rectifiedFlowScale t
  have hr_pos : 0 < r := rectifiedFlowScale_pos t
  let e := (Homeomorph.smulOfNeZero (α := E) r hr_pos.ne').toMeasurableEquiv
  have he : (e : E → E) = fun u ↦ r • u := rfl
  have he_symm : (e.symm : E → E) = fun x ↦ r⁻¹ • x := by ext x; simp [e]
  rw [rectifiedFlowLaw_eq_map_smul_ouLaw P ht₀,
    ouLaw_eq_withDensity P (rectifiedFlowOUSigma_pos ht₁), ← he,
    MeasurableEquiv.map_withDensity, he, he_symm,
    Measure.map_addHaar_smul (volume : Measure E) hr_pos.ne', withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), rectifiedFlowPDF_def,
    abs_of_pos (inv_pos.mpr (pow_pos hr_pos d)), ← Real.rpow_natCast r d,
    ← Real.rpow_neg hr_pos.le]

/-- Lebesgue integrability of `rectifiedFlowPDF P t` for $0 \le t < 1$. -/
theorem integrable_rectifiedFlowPDF (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) : Integrable (rectifiedFlowPDF P t) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity (rectifiedFlowLaw_eq_withDensity P ht₀ ht₁)
    (measurable_rectifiedFlowPDF P t).aemeasurable (ae_of_all _ (rectifiedFlowPDF_nonneg P t))

/-- Total integral normalization $\int_E p_t(x)\,\mathrm{d}x = 1$ for $0 \le t < 1$. -/
theorem integral_rectifiedFlowPDF_eq_one (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) : ∫ x, rectifiedFlowPDF P t x = 1 := by
  have h := TauCeti.Probability.integral_withDensity_ofReal
    (measurable_rectifiedFlowPDF P t).aemeasurable
    (ae_of_all (volume : Measure E) (rectifiedFlowPDF_nonneg P t)) (fun _ : E ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← rectifiedFlowLaw_eq_withDensity P ht₀ ht₁, integral_const,
    probReal_univ] at h
  exact h.symm

/-- Posterior conditional distribution of $X_1$ given $X_t = x$:
`ouReverseKernel P (rectifiedFlowOUSigma t) ((rectifiedFlowScale t)⁻¹ • x)` for $t < 1$, and
`Measure.dirac x` for $1 \le t$. -/
def rectifiedFlowPosterior (P : Measure E) (t : ℝ) (x : E) : Measure E :=
  if t < 1 then
    ouReverseKernel P (rectifiedFlowOUSigma t) ((rectifiedFlowScale t)⁻¹ • x)
  else Measure.dirac x

/-- Defining formula for `rectifiedFlowPosterior`. -/
theorem rectifiedFlowPosterior_def (P : Measure E) (t : ℝ) (x : E) :
    rectifiedFlowPosterior P t x =
      if t < 1 then
        ouReverseKernel P (rectifiedFlowOUSigma t) ((rectifiedFlowScale t)⁻¹ • x)
      else Measure.dirac x := by rfl

/-- Evaluation of `rectifiedFlowPosterior P t x` for $t < 1$. -/
theorem rectifiedFlowPosterior_of_lt_one (P : Measure E) {t : ℝ} (ht : t < 1) (x : E) :
    rectifiedFlowPosterior P t x =
      ouReverseKernel P (rectifiedFlowOUSigma t) ((rectifiedFlowScale t)⁻¹ • x) := by
  simp [rectifiedFlowPosterior_def, ht]

/-- Evaluation of `rectifiedFlowPosterior P t x` for $1 \le t$. -/
@[simp] theorem rectifiedFlowPosterior_of_one_le (P : Measure E) {t : ℝ} (ht : 1 ≤ t) (x : E) :
    rectifiedFlowPosterior P t x = Measure.dirac x := by
  simp [rectifiedFlowPosterior_def, not_lt.mpr ht]

/-- At $t = 0$, `rectifiedFlowPosterior P 0 x` recovers `P`. -/
@[simp] theorem rectifiedFlowPosterior_zero (P : Measure E) [IsProbabilityMeasure P] (x : E) :
    rectifiedFlowPosterior P 0 x = P := by
  rw [rectifiedFlowPosterior_of_lt_one P zero_lt_one x]; simp

/-- At $t = 1$, `rectifiedFlowPosterior P 1 x` equals `Measure.dirac x`. -/
theorem rectifiedFlowPosterior_one (P : Measure E) (x : E) :
    rectifiedFlowPosterior P 1 x = Measure.dirac x :=
  rectifiedFlowPosterior_of_one_le P le_rfl x

/-- Exponential-quadratic-linear tilt representation of `rectifiedFlowPosterior`
for $0 < t < 1$. -/
theorem rectifiedFlowPosterior_eq_expQuadLinearTilt (P : Measure E) {t : ℝ} (ht₀ : 0 < t)
    (ht₁ : t < 1) (x : E) :
    rectifiedFlowPosterior P t x =
      expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) := by
  rw [rectifiedFlowPosterior_of_lt_one P ht₁ x,
    ouReverseKernel_apply_of_mem_Ioc P (rectifiedFlowOUSigma_pos ht₁)
      (rectifiedFlowOUSigma_le_one ht₀.le) ((rectifiedFlowScale t)⁻¹ • x),
    sqrt_one_sub_rectifiedFlowOUSigma_sq_div_sq_smul ht₀.le ht₁.ne x,
    one_sub_rectifiedFlowOUSigma_sq_div_sq ht₁.ne]

/-- `rectifiedFlowPosterior P t x` is a probability measure whenever `P` is. -/
instance isProbabilityMeasure_rectifiedFlowPosterior (P : Measure E) [IsProbabilityMeasure P]
    (t : ℝ) (x : E) : IsProbabilityMeasure (rectifiedFlowPosterior P t x) := by
  unfold rectifiedFlowPosterior; split_ifs <;> infer_instance

/-- Markov kernel packaging `rectifiedFlowPosterior P t`. -/
def rectifiedFlowPosteriorKernel (P : Measure E) (t : ℝ) : Kernel E E where
  toFun := rectifiedFlowPosterior P t
  measurable' := by
    unfold rectifiedFlowPosterior; split_ifs
    · exact (ouReverseKernel P (rectifiedFlowOUSigma t)).measurable.comp
        (measurable_const_smul _)
    · exact Measure.measurable_dirac

/-- Evaluation of `rectifiedFlowPosteriorKernel P t` at `x`. -/
@[simp] theorem rectifiedFlowPosteriorKernel_apply (P : Measure E) (t : ℝ) (x : E) :
    rectifiedFlowPosteriorKernel P t x = rectifiedFlowPosterior P t x := by rfl

/-- `rectifiedFlowPosteriorKernel P t` is a Markov kernel whenever `P` is. -/
instance isMarkovKernel_rectifiedFlowPosteriorKernel (P : Measure E) [IsProbabilityMeasure P]
    (t : ℝ) : IsMarkovKernel (rectifiedFlowPosteriorKernel P t) :=
  ⟨fun x ↦ isProbabilityMeasure_rectifiedFlowPosterior P t x⟩

/-- Joint disintegration `(rectifiedFlowLaw P t) ⊗ₘ (rectifiedFlowPosteriorKernel P t)` equals
the pushforward of `P.prod (stdGaussian E)` under `(x, z) ↦ (rectifiedFlowInterp t (x, z), x)`
for $0 \le t \le 1$. -/
theorem compProd_rectifiedFlowLaw_rectifiedFlowPosteriorKernel_eq (P : Measure E)
    [IsProbabilityMeasure P] {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (rectifiedFlowLaw P t) ⊗ₘ (rectifiedFlowPosteriorKernel P t) =
      (P.prod (stdGaussian E)).map (fun p : E × E ↦ (rectifiedFlowInterp t p, p.1)) := by
  rcases ht₁.eq_or_lt with rfl | ht₁
  · have hker : rectifiedFlowPosteriorKernel P 1 = Kernel.id := by
      ext x s hs; rw [Kernel.id_apply, Measure.dirac_apply' x hs]; simp
    have hfun : (fun p : E × E ↦ (rectifiedFlowInterp 1 p, p.1)) = Function.diag ∘ Prod.fst := by
      ext p <;> simp [Function.diag]
    rw [rectifiedFlowLaw_one, hker, Measure.compProd_id, hfun,
      ← Measure.map_map measurable_diag measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  · let r : ℝ := rectifiedFlowScale t
    let σ : ℝ := rectifiedFlowOUSigma t
    refine Measure.ext fun A hA ↦ ?_
    have hm_map : Measurable (fun p : E × E ↦ (rectifiedFlowInterp t p, p.1)) :=
      (measurable_rectifiedFlowInterp t).prodMk measurable_fst
    have hm_ou : Measurable (fun p : E × E ↦ (ouPerturb σ p, p.1)) :=
      (measurable_ouPerturb σ).prodMk measurable_fst
    rw [Measure.compProd_apply hA, rectifiedFlowLaw_eq_map_smul_ouLaw P ht₀,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) (measurable_const_smul r)]
    have hslice :
        (fun u : E ↦ (rectifiedFlowPosteriorKernel P t (r • u)) (Prod.mk (r • u) ⁻¹' A)) =
        fun u : E ↦
          (ouReverseKernel P σ u) (Prod.mk u ⁻¹' ((fun q : E × E ↦ (r • q.1, q.2)) ⁻¹' A)) := by
      ext u
      rw [rectifiedFlowPosteriorKernel_apply, rectifiedFlowPosterior_of_lt_one P ht₁,
        inv_smul_smul₀ (rectifiedFlowScale_ne_zero t)]
      rfl
    have hA_pre : MeasurableSet ((fun q : E × E ↦ (r • q.1, q.2)) ⁻¹' A) :=
      hA.preimage (((measurable_const_smul r).comp measurable_fst).prodMk measurable_snd)
    rw [hslice, ← Measure.compProd_apply hA_pre,
      compProd_ouLaw_ouReverseKernel_eq P (rectifiedFlowOUSigma_nonneg ht₁.le)
        (rectifiedFlowOUSigma_le_one ht₀),
      Measure.map_apply hm_ou hA_pre, Measure.map_apply hm_map hA]
    congr 1; ext ⟨x, z⟩; simp [rectifiedFlowInterp_eq_smul_ouPerturb ht₀, r, σ]

/-- Regular conditional distribution identification for $0 \le t < 1$:
`condDistrib Prod.fst (rectifiedFlowInterp t) (P.prod (stdGaussian E))` equals
`rectifiedFlowPosterior P t` almost everywhere under `rectifiedFlowLaw P t`. -/
theorem condDistrib_fst_rectifiedFlowInterp_ae_eq (P : Measure E) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    condDistrib Prod.fst (rectifiedFlowInterp t) (P.prod (stdGaussian E)) =ᵐ[rectifiedFlowLaw P t]
      rectifiedFlowPosterior P t := by
  change (condDistrib Prod.fst (rectifiedFlowInterp t) (P.prod (stdGaussian E)) :
      E → Measure E) =ᵐ[_] (rectifiedFlowPosteriorKernel P t : E → Measure E)
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_rectifiedFlowInterp t)
    measurable_fst ?_
  rw [← rectifiedFlowLaw_def,
    compProd_rectifiedFlowLaw_rectifiedFlowPosteriorKernel_eq P ht₀ ht₁.le]

end BorelPosterior

end MarginalLawAndPosterior

section PosteriorMomentsVelocityScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Posterior conditional expectation $\mu_{1|t}(x) = \int_E y\,\mathrm{d}P_{1|t}(y \mid x)$ of
$X_1$ given $X_t = x$. -/
def rectifiedFlowCondMean (P : Measure E) (t : ℝ) (x : E) : E :=
  ∫ y, y ∂(rectifiedFlowPosterior P t x)

/-- Defining formula for `rectifiedFlowCondMean`. -/
theorem rectifiedFlowCondMean_def (P : Measure E) (t : ℝ) (x : E) :
    rectifiedFlowCondMean P t x = ∫ y, y ∂(rectifiedFlowPosterior P t x) := by rfl

/-- At $t = 0$, `rectifiedFlowCondMean P 0 x` equals $\int_E y\,\mathrm{d}P(y)$.
-/
@[simp] theorem rectifiedFlowCondMean_zero (P : Measure E) [IsProbabilityMeasure P] (x : E) :
    rectifiedFlowCondMean P 0 x = ∫ y, y ∂P := by
  rw [rectifiedFlowCondMean_def, rectifiedFlowPosterior_zero]

/-- At $t = 1$, `rectifiedFlowCondMean P 1 x` equals `x`. -/
@[simp] theorem rectifiedFlowCondMean_one (P : Measure E) (x : E) :
    rectifiedFlowCondMean P 1 x = x := by
  rw [rectifiedFlowCondMean_def, rectifiedFlowPosterior_one, integral_dirac]

/-- Normalized ratio formula for `rectifiedFlowCondMean P t x` ($0 < t < 1$). -/
theorem rectifiedFlowCondMean_eq_div (P : Measure E) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (x : E) :
    rectifiedFlowCondMean P t x =
      (expQuadPartition P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))⁻¹ •
        ∫ y, exp (expQuadLinearWeight ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) y) • y ∂P := by
  rw [rectifiedFlowCondMean_def, rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ x,
    integral_expQuadLinearTilt_eq_div]

/-- Posterior conditional covariance matrix $\mathrm{Cov}_{1|t}(x)$ on `EuclideanSpace ℝ (Fin d)`.
-/
def rectifiedFlowCondCov {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix (rectifiedFlowPosterior P t x)

/-- Defining formula for `rectifiedFlowCondCov`. -/
theorem rectifiedFlowCondCov_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rectifiedFlowCondCov P t x = TauCeti.covMatrix (rectifiedFlowPosterior P t x) := by rfl

/-- Entrywise covariance formula for `rectifiedFlowCondCov`. -/
@[simp, grind =] theorem rectifiedFlowCondCov_apply {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    rectifiedFlowCondCov P t x i j =
      cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z i, fun z ↦ z j; rectifiedFlowPosterior P t x] :=
  TauCeti.covMatrix_apply (rectifiedFlowPosterior P t x) i j

/-- At $t = 0$, `rectifiedFlowCondCov P 0 x` equals `TauCeti.covMatrix P`. -/
@[simp] theorem rectifiedFlowCondCov_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (x : EuclideanSpace ℝ (Fin d)) :
    rectifiedFlowCondCov P 0 x = TauCeti.covMatrix P := by
  rw [rectifiedFlowCondCov_def, rectifiedFlowPosterior_zero]

/-- At $t = 1$, `rectifiedFlowCondCov P 1 x` vanishes. -/
@[simp] theorem rectifiedFlowCondCov_one {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : rectifiedFlowCondCov P 1 x = 0 := by
  ext i j; simp [rectifiedFlowCondCov_apply, covariance]

/-- Symmetry (Hermitian property over `ℝ`) of `rectifiedFlowCondCov P t x`. -/
theorem isHermitian_rectifiedFlowCondCov {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (rectifiedFlowCondCov P t x).IsHermitian :=
  TauCeti.isHermitian_covMatrix (rectifiedFlowPosterior P t x)

/-- Second-moment `MemLp` integrability of the identity under `rectifiedFlowPosterior P t x`
for $0 < t < 1$. -/
theorem memLp_id_rectifiedFlowPosterior {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (rectifiedFlowPosterior P t x) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id,
    rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ x]
  have hs : 0 < t ^ 2 / (1 - t) ^ 2 := div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos (sub_pos.mpr ht₁))
  exact integrable_norm_pow_expQuadLinearTilt P _ hs 2

/-- Positive semidefiniteness of `rectifiedFlowCondCov P t x` for $0 < t < 1$. -/
theorem posSemidef_rectifiedFlowCondCov {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) : (rectifiedFlowCondCov P t x).PosSemidef :=
  TauCeti.posSemidef_covMatrix (rectifiedFlowPosterior P t x)
    (memLp_id_rectifiedFlowPosterior P ht₀ ht₁ x)

/-- True rectified flow velocity field $v_t(x) = (1 - t)^{-1} (\mu_{1|t}(x) - x)$. -/
def rectifiedFlowVelocity (P : Measure E) (t : ℝ) (x : E) : E :=
  (1 - t)⁻¹ • (rectifiedFlowCondMean P t x - x)

/-- Defining formula for `rectifiedFlowVelocity`. -/
theorem rectifiedFlowVelocity_def (P : Measure E) (t : ℝ) (x : E) :
    rectifiedFlowVelocity P t x = (1 - t)⁻¹ • (rectifiedFlowCondMean P t x - x) := by rfl

/-- At $t = 0$, `rectifiedFlowVelocity P 0 x = (∫ y, y ∂P) - x`. -/
theorem rectifiedFlowVelocity_zero (P : Measure E) [IsProbabilityMeasure P] (x : E) :
    rectifiedFlowVelocity P 0 x = (∫ y, y ∂P) - x := by simp [rectifiedFlowVelocity_def]

/-- At $t = 1$, `rectifiedFlowVelocity P 1 x` vanishes. -/
@[simp] theorem rectifiedFlowVelocity_one (P : Measure E) (x : E) :
    rectifiedFlowVelocity P 1 x = 0 := by simp [rectifiedFlowVelocity_def]

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of
`rectifiedFlowVelocity P 0` at $t = 0$. -/
theorem contDiff_rectifiedFlowVelocity_zero (P : Measure E) [IsProbabilityMeasure P] :
    ContDiff ℝ 2 (rectifiedFlowVelocity P 0) := by
  rw [show rectifiedFlowVelocity P 0 = fun x : E ↦ (∫ y, y ∂P) - x from
    funext (rectifiedFlowVelocity_zero P)]
  exact contDiff_const.sub contDiff_id

end PosteriorMomentsVelocityScore

section ScoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Marginal score function $s_t(x) = \nabla \log p_t(x)$ of `rectifiedFlowPDF`.
-/
def rectifiedFlowScore (P : Measure E) (t : ℝ) (x : E) : E :=
  ∇ (fun y ↦ Real.log (rectifiedFlowPDF P t y)) x

/-- Defining formula for `rectifiedFlowScore`. -/
theorem rectifiedFlowScore_def (P : Measure E) (t : ℝ) (x : E) :
    rectifiedFlowScore P t x = ∇ (fun y ↦ Real.log (rectifiedFlowPDF P t y)) x := by rfl

/-- At $t = 0$, `rectifiedFlowScore P 0 x = -x` for any probability measure `P`.
-/
@[simp] theorem rectifiedFlowScore_zero (P : Measure E) [IsProbabilityMeasure P] (x : E) :
    rectifiedFlowScore P 0 x = -x := by
  let c : ℝ := Real.log ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hfun : (fun y : E ↦ Real.log (rectifiedFlowPDF P 0 y)) =
      fun y ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + c := by
    ext y
    rw [rectifiedFlowPDF_zero P y, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
    simp only [c]; ring
  rw [rectifiedFlowScore_def, hfun, TauCeti.gradient_mul_norm_sq_add (-1) c x, neg_one_smul]

/-- Chain-rule relation expressing `rectifiedFlowScore P t x` via the Ornstein--Uhlenbeck score
for $t < 1$. -/
theorem rectifiedFlowScore_eq_inv_scale_smul_gradient_ouSmoothedPDF [BorelSpace E] (P : Measure E)
    [IsFiniteMeasure P] [NeZero P] {t : ℝ} (ht : t < 1) (x : E) :
    rectifiedFlowScore P t x =
      (rectifiedFlowScale t)⁻¹ •
        ∇ (fun u ↦ Real.log (ouSmoothedPDF P (rectifiedFlowOUSigma t) u))
          ((rectifiedFlowScale t)⁻¹ • x) := by
  let r : ℝ := rectifiedFlowScale t
  let σ : ℝ := rectifiedFlowOUSigma t
  let c : ℝ := Real.log (r ^ (-(Module.finrank ℝ E : ℝ)))
  have hσ_pos : 0 < σ := rectifiedFlowOUSigma_pos ht
  have hfun : (fun y : E ↦ Real.log (rectifiedFlowPDF P t y)) =
      fun y ↦ c + Real.log (ouSmoothedPDF P σ (r⁻¹ • y)) := by
    ext y
    rw [rectifiedFlowPDF_def,
      Real.log_mul (Real.rpow_pos_of_pos (rectifiedFlowScale_pos t) _).ne'
        (ouSmoothedPDF_pos P hσ_pos _).ne']
  let g : E → ℝ := fun u ↦ Real.log (ouSmoothedPDF P σ u)
  have hg : HasGradientAt g (∇ g (r⁻¹ • x)) (r⁻¹ • x) := by
    have h0 := hasGradientAt_log_ouSmoothedPDF P hσ_pos (r⁻¹ • x)
    exact h0.gradient ▸ h0
  have hcomp : HasGradientAt (fun y : E ↦ c + g (r⁻¹ • y)) (r⁻¹ • ∇ g (r⁻¹ • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    refine ((hg.comp x ((hasFDerivAt_id x).const_smul r⁻¹)).const_add c).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_smul_right]
  rw [rectifiedFlowScore_def, hfun]; exact hcomp.gradient

end ScoreDefs

section SmoothnessAndTweedie

private lemma contDiff_expQuadLinearWeight_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) :
    ContDiff ℝ ∞ (fun p : E × E ↦ expQuadLinearWeight p.1 s p.2) := by
  simp_rw [expQuadLinearWeight_def]
  exact (contDiff_inner.comp (contDiff_fst.prodMk contDiff_snd)).sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))

private lemma norm_innerSL_le_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) : ‖innerSL ℝ y‖ ≤ ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun z ↦ by
    simpa using abs_real_inner_le_norm y z

private lemma norm_pow_mul_expQuadLinearWeight_ball_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w y : E) {s : ℝ} (hs : 0 < s) (hw : w ∈ Metric.ball v 1)
    (k : ℕ) :
    ‖y‖ ^ k * exp (expQuadLinearWeight w s y) ≤
      exp ((‖v‖ + 1) ^ 2 / s) * (1 + (k.factorial : ℝ) / (s / 4) ^ k) := by
  have hw_norm : ‖w‖ ≤ ‖v‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hw; linarith [norm_sub_norm_le w v]
  have hexp_le : exp (‖w‖ ^ 2 / s) ≤ exp ((‖v‖ + 1) ^ 2 / s) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) hs.le)
  exact (norm_pow_mul_expQuadLinearWeight_le w hs k y).trans
    (mul_le_mul_of_nonneg_right hexp_le (by positivity))

private lemma hasFDerivAt_exp_expQuadLinearWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) (s : ℝ) (y : E) :
    HasFDerivAt (fun z : E ↦ exp (expQuadLinearWeight z s y))
      (exp (expQuadLinearWeight w s y) • innerSL ℝ y) w := by
  have heq : (fun z : E ↦ expQuadLinearWeight z s y) =
      fun z : E ↦ innerSL ℝ y z - (s / 2) * ‖y‖ ^ 2 := by
    ext z; simp [expQuadLinearWeight_def, real_inner_comm]
  exact (Real.hasDerivAt_exp (expQuadLinearWeight w s y)).comp_hasFDerivAt w
    (heq ▸ (innerSL ℝ y).hasFDerivAt.sub_const _)

private lemma norm_iteratedFDeriv_exp_expQuadLinearWeight_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (s : ℝ) (k : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ k (fun w : E ↦ exp (expQuadLinearWeight w s y)) v‖ ≤
      ‖y‖ ^ k * exp (expQuadLinearWeight v s y) := by
  let c : ℝ := exp (-(s / 2) * ‖y‖ ^ 2)
  let L : E →L[ℝ] ℝ := innerSL ℝ y
  have hfun : (fun w : E ↦ exp (expQuadLinearWeight w s y)) = fun w ↦ c • (exp ∘ L) w := by
    ext w; simp only [Function.comp_apply, c, L, innerSL_apply_apply, expQuadLinearWeight_def,
      smul_eq_mul, ← exp_add]; congr 1; rw [real_inner_comm]; ring
  have hexpL : ContDiff ℝ ∞ (exp ∘ L) := contDiff_exp.comp L.contDiff
  have hexpL_at : ContDiffAt ℝ k (exp ∘ L) v :=
    (hexpL.contDiffAt (x := v) : ContDiffAt ℝ ∞ (exp ∘ L) v).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hiter :
      iteratedFDeriv ℝ k (fun w : E ↦ exp (expQuadLinearWeight w s y)) v =
        c • (iteratedFDeriv ℝ k exp (L v)).compContinuousLinearMap (fun _ ↦ L) := by
    rw [hfun, iteratedFDeriv_const_smul_apply' hexpL_at,
      L.iteratedFDeriv_comp_right contDiff_exp v (WithTop.coe_le_coe.mpr le_top)]
  have hexp_norm : ‖iteratedFDeriv ℝ k exp (L v)‖ = exp (L v) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
      Real.norm_of_nonneg (exp_pos _).le]
  rw [hiter, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  calc c * ‖(iteratedFDeriv ℝ k exp (L v)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ c * (‖iteratedFDeriv ℝ k exp (L v)‖ * ∏ _ : Fin k, ‖L‖) := by
        gcongr; exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ c * (exp (L v) * ∏ _ : Fin k, ‖y‖) := by
        rw [hexp_norm]; gcongr; exact norm_innerSL_le_self y
    _ = ‖y‖ ^ k * exp (expQuadLinearWeight v s y) := by
        rw [Finset.prod_const, Finset.card_fin]
        simp only [c, L, innerSL_apply_apply, expQuadLinearWeight_def]
        rw [← mul_assoc, ← exp_add, mul_comm, real_inner_comm]; ring_nf

private lemma contDiff_integral_expQuadLinearWeight_smul_poly
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : Measure E) [IsFiniteMeasure P] {s : ℝ} (hs : 0 < s)
    {g : E → G} (hg_cd : ContDiff ℝ ∞ g) {m : ℕ} (hg_bound : ∀ y : E, ‖g y‖ ≤ 1 + ‖y‖ ^ m) :
    ContDiff ℝ ∞ (fun v : E ↦ ∫ y, exp (expQuadLinearWeight v s y) • g y ∂P) := by
  rw [contDiff_iff_contDiffAt]; intro v₀
  let H : E × E → G := fun p ↦ exp (expQuadLinearWeight p.1 s p.2) • g p.2
  have hH_cd : ContDiff ℝ ∞ H :=
    (contDiff_exp.comp (contDiff_expQuadLinearWeight_uncurry s)).smul (hg_cd.comp contDiff_snd)
  let ι : E → E →ᴬ[ℝ] E × E := fun y ↦
    { toFun := fun w ↦ (w, y), linear := LinearMap.inl ℝ E E,
      map_vadd' := fun _ _ ↦ by simp, cont := by fun_prop }
  let p : E → E → FormalMultilinearSeries ℝ E G := fun w y k ↦
    (ftaylorSeries ℝ H (w, y) k).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ E E)
  let C : ℕ → ℝ := fun k ↦
    exp ((‖v₀‖ + 1) ^ 2 / s) * (1 + (k.factorial : ℝ) / (s / 4) ^ k) +
      exp ((‖v₀‖ + 1) ^ 2 / s) * (1 + ((k + m).factorial : ℝ) / (s / 4) ^ (k + m))
  have h_diff_univ : ∀ y : E, HasFTaylorSeriesUpToOn ∞ (fun w ↦ H (w, y)) (p · y) Set.univ :=
    fun y ↦ (hH_cd.ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ).comp_continuousAffineMap (ι y)
  have hp_eq : ∀ w y k, p w y k = iteratedFDeriv ℝ k (fun z : E ↦ H (z, y)) w := by
    intro w y k
    have heq := (h_diff_univ y).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
      uniqueDiffOn_univ (Set.mem_univ w)
    rwa [iteratedFDerivWithin_univ] at heq
  have h_taylor : HasFTaylorSeriesUpToOn ∞ (fun w ↦ ∫ y, H (w, y) ∂P)
      (fun w k ↦ ∫ y, p w y k ∂P) (Metric.ball v₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound Metric.isOpen_ball ?_ ?_
      (fun k _ ↦ integrable_const (C k))
      (ae_of_all P fun y ↦ (h_diff_univ y).mono (Set.subset_univ _))
    · intro w _ k _
      have hcont_k : Continuous (fun q : E × E ↦ ftaylorSeries ℝ H q k) := by
        have hft : (fun q : E × E ↦ ftaylorSeries ℝ H q k) = iteratedFDeriv ℝ k H := by
          ext q x; simp [ftaylorSeries]
        rw [hft]; exact hH_cd.continuous_iteratedFDeriv (by simp)
      exact ((isBoundedLinearMap_continuousMultilinearMap_comp_linear
        (ContinuousLinearMap.inl ℝ E E)).continuous.comp
          (hcont_k.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine ae_of_all P fun y w hw k _ ↦ ?_
      rw [hp_eq]
      let f_y : E → ℝ := fun z ↦ exp (expQuadLinearWeight z s y)
      have hf_cd : ContDiff ℝ ∞ f_y :=
        contDiff_exp.comp ((contDiff_expQuadLinearWeight_uncurry s).comp
          (contDiff_id.prodMk contDiff_const))
      have hf_at : ContDiffAt ℝ k f_y w :=
        (hf_cd.contDiffAt (x := w) : ContDiffAt ℝ ∞ f_y w).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hsmul : iteratedFDeriv ℝ k (fun z : E ↦ H (z, y)) w =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (g y)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ k f_y w) := by
        change iteratedFDeriv ℝ k (fun z : E ↦ f_y z • g y) w = _
        exact iteratedFDeriv_smul_const_apply hf_at
      have hT_norm : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (g y)‖ ≤ ‖g y‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r ↦ by
          simp [norm_smul, mul_comm]
      rw [hsmul]
      calc ‖((ContinuousLinearMap.id ℝ ℝ).smulRight (g y)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k f_y w)‖
          ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (g y)‖ * ‖iteratedFDeriv ℝ k f_y w‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ ‖g y‖ * (‖y‖ ^ k * exp (expQuadLinearWeight w s y)) :=
            mul_le_mul hT_norm (norm_iteratedFDeriv_exp_expQuadLinearWeight_le w s k y)
              (norm_nonneg _) (norm_nonneg _)
        _ ≤ (1 + ‖y‖ ^ m) * (‖y‖ ^ k * exp (expQuadLinearWeight w s y)) :=
            mul_le_mul_of_nonneg_right (hg_bound y) (by positivity)
        _ = ‖y‖ ^ k * exp (expQuadLinearWeight w s y) +
              ‖y‖ ^ (k + m) * exp (expQuadLinearWeight w s y) := by rw [pow_add]; ring
        _ ≤ C k := add_le_add (norm_pow_mul_expQuadLinearWeight_ball_le v₀ w y hs hw k)
            (norm_pow_mul_expQuadLinearWeight_ball_le v₀ w y hs hw (k + m))
  exact h_taylor.contDiffOn.contDiffAt (Metric.ball_mem_nhds v₀ zero_lt_one)

/-- Smoothness (`ContDiff ℝ n` for every `n : ℕ∞`) of `v ↦ expQuadPartition P v s` when $s > 0$.
-/
theorem contDiff_expQuadPartition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsFiniteMeasure P] {s : ℝ} (hs : 0 < s) {n : ℕ∞} :
    ContDiff ℝ n (fun v : E ↦ expQuadPartition P v s) := by
  have h := contDiff_integral_expQuadLinearWeight_smul_poly P hs
    (g := fun _ : E ↦ (1 : ℝ)) contDiff_const (m := 0) (fun y ↦ by simp)
  rw [show (fun v : E ↦ ∫ y, exp (expQuadLinearWeight v s y) • (1 : ℝ) ∂P) =
      fun v ↦ expQuadPartition P v s from funext fun v ↦ by simp [expQuadPartition_def]] at h
  exact h.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Smoothness (`ContDiff ℝ n` for every `n : ℕ∞`) of
$v \mapsto \int_E \exp(\psi_{v, s}(y))\,y\,\mathrm{d}P(y)$ when $s > 0$. -/
theorem contDiff_integral_expQuadLinearWeight_smul_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsFiniteMeasure P] {s : ℝ} (hs : 0 < s) {n : ℕ∞} :
    ContDiff ℝ n (fun v : E ↦ ∫ y, exp (expQuadLinearWeight v s y) • y ∂P) :=
  (contDiff_integral_expQuadLinearWeight_smul_poly P hs (g := id) contDiff_id (m := 1)
    (fun y ↦ by simp [le_add_of_nonneg_left zero_le_one])).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Smoothness (`ContDiff ℝ n` for every `n : ℕ∞`) of `rectifiedFlowPDF P t`
for $0 \le t < 1$. -/
theorem contDiff_rectifiedFlowPDF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsFiniteMeasure P] {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) {n : ℕ∞} :
    ContDiff ℝ n (rectifiedFlowPDF P t) := by
  rw [show rectifiedFlowPDF P t = fun x : E ↦
      (2 * π * (1 - t) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-‖x‖ ^ 2 / (2 * (1 - t) ^ 2)) *
        expQuadPartition P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) from
    funext (rectifiedFlowPDF_eq_mul_expQuadPartition P ht₀ ht₁)]
  have hpref : ContDiff ℝ n (fun x : E ↦
      (2 * π * (1 - t) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-‖x‖ ^ 2 / (2 * (1 - t) ^ 2))) :=
    contDiff_const.mul (contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const _))
  rcases ht₀.eq_or_lt with rfl | hpos
  · simp only [zero_div, zero_smul]; exact hpref.mul contDiff_const
  · exact hpref.mul ((contDiff_expQuadPartition P
      (div_pos (sq_pos_of_pos hpos) (sq_pos_of_pos (sub_pos.mpr ht₁)))).comp
        (contDiff_id.const_smul _))

private lemma norm_exp_mul_innerSL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w y : E) {s : ℝ} (hs : 0 < s) (hw : w ∈ Metric.ball v 1) :
    ‖exp (expQuadLinearWeight w s y) • innerSL ℝ y‖ ≤
      exp ((‖v‖ + 1) ^ 2 / s) * (1 + (1 : ℝ) / (s / 4)) := by
  have hb := norm_pow_mul_expQuadLinearWeight_ball_le v w y hs hw 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hb
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
  exact (mul_le_mul_of_nonneg_right (norm_innerSL_le_self y) (exp_pos _).le).trans hb

private lemma norm_smulRight_innerSL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w y : E) {s : ℝ} (hs : 0 < s) (hw : w ∈ Metric.ball v 1) :
    ‖(exp (expQuadLinearWeight w s y) • innerSL ℝ y).smulRight y‖ ≤
      exp ((‖v‖ + 1) ^ 2 / s) * (1 + (2 : ℝ) / (s / 4) ^ 2) := by
  have hb := norm_pow_mul_expQuadLinearWeight_ball_le v w y hs hw 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hb
  have hL := norm_innerSL_le_self y
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  calc exp (expQuadLinearWeight w s y) * ‖innerSL ℝ y‖ * ‖y‖
      ≤ exp (expQuadLinearWeight w s y) * ‖y‖ * ‖y‖ := by gcongr
    _ = ‖y‖ ^ 2 * exp (expQuadLinearWeight w s y) := by ring
    _ ≤ _ := hb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Differentiability under the integral sign for `v ↦ expQuadPartition P v s` when $s > 0$. -/
theorem hasFDerivAt_expQuadPartition (P : Measure E) [IsFiniteMeasure P] (v : E) {s : ℝ}
    (hs : 0 < s) :
    HasFDerivAt (fun w : E ↦ expQuadPartition P w s)
      (innerSL ℝ (∫ y, exp (expQuadLinearWeight v s y) • y ∂P)) v := by
  let F' : E → E → (E →L[ℝ] ℝ) := fun w y ↦ exp (expQuadLinearWeight w s y) • innerSL ℝ y
  let C : ℝ := exp ((‖v‖ + 1) ^ 2 / s) * (1 + (1 : ℝ) / (s / 4))
  have hm_int : Integrable (fun y : E ↦ exp (expQuadLinearWeight v s y) • y) P := by
    refine (integrable_norm_pow_mul_expQuadLinearWeight P v hs 1).mono'
      ((continuous_exp.comp (continuous_expQuadLinearWeight v s)).smul
        continuous_id).aestronglyMeasurable (ae_of_all P fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, pow_one, mul_comm]
  have hF'_meas : AEStronglyMeasurable (F' v) P :=
    ((continuous_exp.comp (continuous_expQuadLinearWeight v s)).smul
      (innerSL ℝ).continuous).aestronglyMeasurable
  have hF'_int : Integrable (F' v) P := (integrable_const C).mono' hF'_meas
    (ae_of_all P fun y ↦ norm_exp_mul_innerSL_le v v y hs (Metric.mem_ball_self zero_lt_one))
  simp_rw [expQuadPartition_def]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds v zero_lt_one)
    (Filter.Eventually.of_forall fun w ↦
      (continuous_exp.comp (continuous_expQuadLinearWeight w s)).aestronglyMeasurable)
    (integrable_expQuadLinearWeight P v hs) hF'_meas
    (ae_of_all P fun y w hw ↦ norm_exp_mul_innerSL_le v w y hs hw) (integrable_const C)
    (ae_of_all P fun y w _ ↦ hasFDerivAt_exp_expQuadLinearWeight w s y)).congr_fderiv ?_
  ext w
  rw [ContinuousLinearMap.integral_apply hF'_int, innerSL_apply_apply, real_inner_comm,
    ← integral_inner hm_int w]
  exact integral_congr_ae (ae_of_all P fun y ↦ by simp [F', real_inner_smul_right, real_inner_comm])

private lemma integrable_smulRight_innerSL (P : Measure E) [IsFiniteMeasure P] (v : E) {s : ℝ}
    (hs : 0 < s) :
    Integrable (fun y : E ↦ (exp (expQuadLinearWeight v s y) • innerSL ℝ y).smulRight y) P := by
  let C : ℝ := exp ((‖v‖ + 1) ^ 2 / s) * (1 + (2 : ℝ) / (s / 4) ^ 2)
  have hbil := (ContinuousLinearMap.smulRightL ℝ E E).isBoundedBilinearMap.continuous
  have h1 := (continuous_exp.comp (continuous_expQuadLinearWeight v s)).smul (innerSL ℝ).continuous
  exact (integrable_const C).mono' (hbil.comp (h1.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all P fun y ↦ norm_smulRight_innerSL_le v v y hs (Metric.mem_ball_self zero_lt_one))

/-- Differentiability under the integral sign for
$v \mapsto \int_E \exp(\psi_{v, s}(y))\,y\,\mathrm{d}P(y)$ when $s > 0$. -/
theorem hasFDerivAt_integral_expQuadLinearWeight_smul_id (P : Measure E) [IsFiniteMeasure P]
    (v : E) {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (fun w : E ↦ ∫ y, exp (expQuadLinearWeight w s y) • y ∂P)
      (∫ y, (exp (expQuadLinearWeight v s y) • innerSL ℝ y).smulRight y ∂P) v := by
  let C : ℝ := exp ((‖v‖ + 1) ^ 2 / s) * (1 + (2 : ℝ) / (s / 4) ^ 2)
  have hF_int : Integrable (fun y : E ↦ exp (expQuadLinearWeight v s y) • y) P := by
    refine (integrable_norm_pow_mul_expQuadLinearWeight P v hs 1).mono'
      ((continuous_exp.comp (continuous_expQuadLinearWeight v s)).smul
        continuous_id).aestronglyMeasurable (ae_of_all P fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, pow_one, mul_comm]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds v zero_lt_one)
    (Filter.Eventually.of_forall fun w ↦
      ((continuous_exp.comp (continuous_expQuadLinearWeight w s)).smul
        continuous_id).aestronglyMeasurable)
    hF_int (integrable_smulRight_innerSL P v hs).aestronglyMeasurable
    (ae_of_all P fun y w hw ↦ norm_smulRight_innerSL_le v w y hs hw) (integrable_const C)
    (ae_of_all P fun y w _ ↦ (hasFDerivAt_exp_expQuadLinearWeight w s y).smul_const y)

/-- Fr\'echet differentiability of $v \mapsto \int_y y\,\mathrm{d}P_{v, s}(y)$ on
`EuclideanSpace ℝ (Fin d)` for $s > 0$, with derivative equal to
`(TauCeti.covMatrix (expQuadLinearTilt P v s)).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_integral_id_expQuadLinearTilt {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [NeZero P]
    (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ∫ y, y ∂(expQuadLinearTilt P w s))
      (TauCeti.covMatrix (expQuadLinearTilt P v s)).toEuclideanLin.toContinuousLinearMap v := by
  let E_d := EuclideanSpace ℝ (Fin d)
  let Z : E_d → ℝ := fun w ↦ expQuadPartition P w s
  let M : E_d → E_d := fun w ↦ ∫ y, exp (expQuadLinearWeight w s y) • y ∂P
  let Z' : E_d →L[ℝ] ℝ := innerSL ℝ (M v)
  let M' : E_d →L[ℝ] E_d := ∫ y, (exp (expQuadLinearWeight v s y) • innerSL ℝ y).smulRight y ∂P
  have hZ_inv : HasFDerivAt (fun w ↦ (Z w)⁻¹) ((-(Z v ^ 2)⁻¹) • Z') v :=
    (hasDerivAt_inv (expQuadPartition_pos P v hs).ne').comp_hasFDerivAt v
      (hasFDerivAt_expQuadPartition P v hs)
  have hquot : HasFDerivAt (fun w ↦ (Z w)⁻¹ • M w)
      (((-(Z v ^ 2)⁻¹) • Z').smulRight (M v) + (Z v)⁻¹ • M') v := by
    have hs_mul := hZ_inv.smul (hasFDerivAt_integral_expQuadLinearWeight_smul_id P v hs)
    rwa [add_comm] at hs_mul
  have hfun : (fun w : E_d ↦ ∫ y, y ∂(expQuadLinearTilt P w s)) = fun w ↦ (Z w)⁻¹ • M w :=
    funext fun w ↦ integral_expQuadLinearTilt_eq_div P w s id
  have hprob : IsProbabilityMeasure (expQuadLinearTilt P v s) :=
    isProbabilityMeasure_expQuadLinearTilt P v hs
  have hmem : MemLp (id : E_d → E_d) 2 (expQuadLinearTilt P v s) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      (integrable_norm_pow_expQuadLinearTilt P v hs 2)
  have hcoord : ∀ i : Fin d, MemLp (fun z : E_d ↦ z.ofLp i) 2 (expQuadLinearTilt P v s) :=
    fun i ↦ hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  let m : E_d := ∫ y, y ∂(expQuadLinearTilt P v s)
  have hm_eq : m = (Z v)⁻¹ • M v := integral_expQuadLinearTilt_eq_div P v s id
  have hm_coord : ∀ i : Fin d, m.ofLp i = ∫ y, y.ofLp i ∂(expQuadLinearTilt P v s) := fun i ↦ by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (integrable_id_expQuadLinearTilt P v hs)).symm
  rw [hfun]; refine hquot.congr_fderiv ?_; ext w i
  change ((((-(Z v ^ 2)⁻¹) • Z').smulRight (M v) + (Z v)⁻¹ • M') w).ofLp i =
    ((TauCeti.covMatrix (expQuadLinearTilt P v s)).toEuclideanLin w).ofLp i
  have hM'_app : M' w = ∫ y, exp (expQuadLinearWeight v s y) • (⟪y, w⟫ • y) ∂P := by
    rw [ContinuousLinearMap.integral_apply (integrable_smulRight_innerSL P v hs)]
    exact integral_congr_ae (ae_of_all P fun y ↦ by simp [smul_smul, mul_comm])
  have hlhs_w : (((-(Z v ^ 2)⁻¹) • Z').smulRight (M v) + (Z v)⁻¹ • M') w =
      (-(Z v ^ 2)⁻¹ * ⟪M v, w⟫) • M v +
        (Z v)⁻¹ • ∫ y, exp (expQuadLinearWeight v s y) • (⟪y, w⟫ • y) ∂P := by
    rw [← hM'_app]; rfl
  rw [hlhs_w, ← integral_expQuadLinearTilt_eq_div P v s (fun y : E_d ↦ ⟪y, w⟫ • y),
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply]
  have hint_yw : Integrable (fun y : E_d ↦ ⟪y, w⟫ • y) (expQuadLinearTilt P v s) := by
    refine ((integrable_norm_pow_expQuadLinearTilt P v hs 2).const_mul ‖w‖).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪y, w⟫| * ‖y‖ ≤ (‖y‖ * ‖w‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y w) (norm_nonneg y)
      _ = ‖w‖ * ‖y‖ ^ 2 := by ring
  have heval_i : (∫ y : E_d, ⟪y, w⟫ • y ∂(expQuadLinearTilt P v s)).ofLp i =
      ∫ y : E_d, ⟪y, w⟫ * y.ofLp i ∂(expQuadLinearTilt P v s) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_yw).symm
  have hinner_expand : ∀ u : E_d, ⟪u, w⟫ * u.ofLp i =
      ∑ j : Fin d, (u.ofLp i * u.ofLp j) * w.ofLp j := fun u ↦ by
    rw [PiLp.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  have hint_ij : ∀ j : Fin d,
      Integrable (fun y : E_d ↦ y.ofLp i * y.ofLp j * w.ofLp j) (expQuadLinearTilt P v s) :=
    fun j ↦ ((hcoord i).integrable_mul (hcoord j)).mul_const (w.ofLp j)
  have hsum_int :
      (∫ y : E_d, ⟪y, w⟫ * y.ofLp i ∂(expQuadLinearTilt P v s)) =
        ∑ j : Fin d, (∫ y : E_d, y.ofLp i * y.ofLp j ∂(expQuadLinearTilt P v s)) * w.ofLp j := by
    simp_rw [hinner_expand]
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const (w.ofLp j) _
  have hm_inner : (-((Z v) ^ 2)⁻¹ * ⟪M v, w⟫) • (M v).ofLp i +
      ∑ j : Fin d, (∫ y : E_d, y.ofLp i * y.ofLp j ∂(expQuadLinearTilt P v s)) * w.ofLp j =
      -(⟪m, w⟫ * m.ofLp i) +
        ∑ j : Fin d, (∫ y : E_d, y.ofLp i * y.ofLp j ∂(expQuadLinearTilt P v s)) * w.ofLp j := by
    have h1 : (-((Z v) ^ 2)⁻¹ * ⟪M v, w⟫) • (M v).ofLp i =
        -(⟪(Z v)⁻¹ • M v, w⟫ * ((Z v)⁻¹ • M v).ofLp i) := by
      rw [real_inner_smul_left, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sq,
        mul_inv]; ring
    rw [h1, ← hm_eq]
  have hrhs : ((TauCeti.covMatrix (expQuadLinearTilt P v s)).toEuclideanLin w).ofLp i =
      ∑ j : Fin d, TauCeti.covMatrix (expQuadLinearTilt P v s) i j * w.ofLp j := rfl
  rw [heval_i, hsum_int, hm_inner, hrhs, hinner_expand m, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord i) (hcoord j), ← hm_coord i, ← hm_coord j]
  simp only [Pi.mul_apply]; ring

/-- First-order Tweedie score identity in terms of the posterior mean for $0 < t < 1$:
$s_t(x) = -(1 - t)^{-2} x + \frac{t}{(1 - t)^2} \mu_{1|t}(x)$. -/
theorem rectifiedFlowScore_eq_condMean (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowScore P t x =
      -((1 - t) ^ 2)⁻¹ • x + (t / (1 - t) ^ 2) • rectifiedFlowCondMean P t x := by
  let r : ℝ := rectifiedFlowScale t
  let σ : ℝ := rectifiedFlowOUSigma t
  have hr_pos : 0 < r := rectifiedFlowScale_pos t
  have hσ₀ : 0 < σ := rectifiedFlowOUSigma_pos ht₁
  have hrσ : r * σ = 1 - t := mul_div_cancel₀ _ hr_pos.ne'
  rw [rectifiedFlowScore_eq_inv_scale_smul_gradient_ouSmoothedPDF P ht₁ x,
    gradient_log_ouSmoothedPDF_eq_ouReverseKernel P hσ₀ (rectifiedFlowOUSigma_le_one ht₀.le)
      (r⁻¹ • x),
    smul_add, smul_smul, smul_smul, smul_smul, ← rectifiedFlowPosterior_of_lt_one P ht₁ x,
    ← rectifiedFlowCondMean_def]
  congr 1
  · congr 1; change r⁻¹ * -(σ ^ 2)⁻¹ * r⁻¹ = -((1 - t) ^ 2)⁻¹
    rw [← hrσ]; field_simp [hr_pos.ne', hσ₀.ne']
  · congr 1; rw [sqrt_one_sub_rectifiedFlowOUSigma_sq ht₀.le]
    change r⁻¹ * ((t / r) / σ ^ 2) = t / (1 - t) ^ 2
    rw [← hrσ]; field_simp [hr_pos.ne', hσ₀.ne']

/-- First-order Tweedie posterior-mean identity for $0 < t < 1$:
$\mu_{1|t}(x) = t^{-1} x + \frac{(1 - t)^2}{t} s_t(x)$. -/
theorem rectifiedFlowCondMean_eq_score (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowCondMean P t x =
      t⁻¹ • x + ((1 - t) ^ 2 / t) • rectifiedFlowScore P t x := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  rw [rectifiedFlowScore_eq_condMean P ht₀ ht₁ x, smul_add, smul_smul, smul_smul, ← add_assoc,
    ← add_smul]
  have hc1 : t⁻¹ + ((1 - t) ^ 2 / t) * -((1 - t) ^ 2)⁻¹ = 0 := by
    field_simp [ht₀.ne', h1t_pos.ne']; ring
  have hc2 : ((1 - t) ^ 2 / t) * (t / (1 - t) ^ 2) = 1 := by field_simp [ht₀.ne', h1t_pos.ne']
  rw [hc1, zero_smul, zero_add, hc2, one_smul]

/-- First-order Tweedie velocity-score identity for $0 < t < 1$:
$v_t(x) = t^{-1} x + \frac{1 - t}{t} s_t(x)$. -/
theorem rectifiedFlowVelocity_eq_score (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowVelocity P t x =
      t⁻¹ • x + ((1 - t) / t) • rectifiedFlowScore P t x := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  rw [rectifiedFlowVelocity_def, rectifiedFlowCondMean_eq_score P ht₀ ht₁ x]
  have hvec : (1 - t)⁻¹ • (t⁻¹ • x + ((1 - t) ^ 2 / t) • rectifiedFlowScore P t x - x) =
      ((1 - t)⁻¹ * t⁻¹ - (1 - t)⁻¹) • x +
        ((1 - t)⁻¹ * ((1 - t) ^ 2 / t)) • rectifiedFlowScore P t x := by
    rw [smul_sub, smul_add, sub_smul, smul_smul, smul_smul]; abel
  rw [hvec]; congr 2
  · field_simp [ht₀.ne', h1t_pos.ne']
  · field_simp [ht₀.ne', h1t_pos.ne']

/-- First-order Tweedie score-velocity identity for $0 < t < 1$:
$s_t(x) = -(1 - t)^{-1} x + \frac{t}{1 - t} v_t(x)$. -/
theorem rectifiedFlowScore_eq_velocity (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowScore P t x =
      -(1 - t)⁻¹ • x + (t / (1 - t)) • rectifiedFlowVelocity P t x := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  rw [rectifiedFlowVelocity_eq_score P ht₀ ht₁ x, smul_add, smul_smul, smul_smul, ← add_assoc,
    ← add_smul]
  have hc1 : -(1 - t)⁻¹ + (t / (1 - t)) * t⁻¹ = 0 := by
    field_simp [ht₀.ne', h1t_pos.ne']; ring
  have hc2 : (t / (1 - t)) * ((1 - t) / t) = 1 := by field_simp [ht₀.ne', h1t_pos.ne']
  rw [hc1, zero_smul, zero_add, hc2, one_smul]

/-- Fr\'echet differentiability of the posterior mean $x \mapsto \mu_{1|t}(x)$ on
`EuclideanSpace ℝ (Fin d)` for $0 < t < 1$:
$D\mu_{1|t}(x) = \frac{t}{(1 - t)^2} \mathrm{Cov}_{1|t}(x)$. -/
theorem hasFDerivAt_rectifiedFlowCondMean {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rectifiedFlowCondMean P t)
      ((t / (1 - t) ^ 2) •
        (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap) x := by
  let E_d := EuclideanSpace ℝ (Fin d)
  let c : ℝ := t / (1 - t) ^ 2
  let s : ℝ := t ^ 2 / (1 - t) ^ 2
  have hs : 0 < s := div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos (sub_pos.mpr ht₁))
  have htilt := hasFDerivAt_integral_id_expQuadLinearTilt P (c • x) hs
  have hlin : HasFDerivAt (fun y : E_d ↦ c • y) (c • ContinuousLinearMap.id ℝ E_d) x :=
    (hasFDerivAt_id x).const_smul c
  have hfun : rectifiedFlowCondMean P t =
      (fun v : E_d ↦ ∫ y, y ∂(expQuadLinearTilt P v s)) ∘ (fun y : E_d ↦ c • y) :=
    funext fun y ↦ by
      rw [Function.comp_apply, rectifiedFlowCondMean_def,
        rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ y]
  have hcov : TauCeti.covMatrix (expQuadLinearTilt P (c • x) s) = rectifiedFlowCondCov P t x := by
    rw [rectifiedFlowCondCov_def, rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ x]
  rw [hfun]; refine (htilt.comp x hlin).congr_fderiv ?_; rw [hcov]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change (rectifiedFlowCondCov P t x).toEuclideanLin (c • w) =
    c • (rectifiedFlowCondCov P t x).toEuclideanLin w
  exact map_smul _ c w

/-- Fr\'echet derivative of `rectifiedFlowCondMean P t` at `x` for $0 < t < 1$. -/
theorem fderiv_rectifiedFlowCondMean {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rectifiedFlowCondMean P t) x =
      (t / (1 - t) ^ 2) • (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_rectifiedFlowCondMean P ht₀ ht₁ x).fderiv

/-- Second-order Tweedie Fr\'echet derivative of `rectifiedFlowVelocity P t` for $0 < t < 1$:
$Dv_t(x) = -(1 - t)^{-1} I + \frac{t}{(1 - t)^3} \mathrm{Cov}_{1|t}(x)$. -/
theorem hasFDerivAt_rectifiedFlowVelocity {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rectifiedFlowVelocity P t)
      (-(1 - t)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (t / (1 - t) ^ 3) •
          (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap) x := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  have hsub : HasFDerivAt (fun y : E_d ↦ rectifiedFlowCondMean P t y - y)
      ((t / (1 - t) ^ 2) • (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E_d) x :=
    (hasFDerivAt_rectifiedFlowCondMean P ht₀ ht₁ x).sub (hasFDerivAt_id x)
  change HasFDerivAt (fun y : E_d ↦ (1 - t)⁻¹ • (rectifiedFlowCondMean P t y - y)) _ x
  refine (hsub.const_smul (1 - t)⁻¹).congr_fderiv ?_
  rw [smul_sub, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
  congr 2; field_simp [h1t_pos.ne']

/-- Fr\'echet derivative of `rectifiedFlowVelocity P t` at `x` for $0 < t < 1$. -/
theorem fderiv_rectifiedFlowVelocity {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rectifiedFlowVelocity P t) x =
      -(1 - t)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (t / (1 - t) ^ 3) • (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_rectifiedFlowVelocity P ht₀ ht₁ x).fderiv

/-- Second-order Tweedie Fr\'echet derivative of `rectifiedFlowScore P t` for $0 < t < 1$:
$Ds_t(x) = -(1 - t)^{-2} I + \frac{t^2}{(1 - t)^4} \mathrm{Cov}_{1|t}(x)$. -/
theorem hasFDerivAt_rectifiedFlowScore {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rectifiedFlowScore P t)
      (-((1 - t) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (t ^ 2 / (1 - t) ^ 4) •
          (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap) x := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  rw [show rectifiedFlowScore P t = fun y : E_d ↦
      -((1 - t) ^ 2)⁻¹ • y + (t / (1 - t) ^ 2) • rectifiedFlowCondMean P t y from
    funext (rectifiedFlowScore_eq_condMean P ht₀ ht₁)]
  have h1 : HasFDerivAt (fun y : E_d ↦ -((1 - t) ^ 2)⁻¹ • y)
      (-((1 - t) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E_d) x :=
    (hasFDerivAt_id x).const_smul (-((1 - t) ^ 2)⁻¹)
  have h2 := (hasFDerivAt_rectifiedFlowCondMean P ht₀ ht₁ x).const_smul (t / (1 - t) ^ 2)
  refine (h1.add h2).congr_fderiv ?_
  rw [smul_smul]; congr 2; field_simp [h1t_pos.ne']

/-- Fr\'echet derivative of `rectifiedFlowScore P t` at `x` for $0 < t < 1$. -/
theorem fderiv_rectifiedFlowScore {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rectifiedFlowScore P t) x =
      -((1 - t) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (t ^ 2 / (1 - t) ^ 4) •
          (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_rectifiedFlowScore P ht₀ ht₁ x).fderiv

/-- Second-order Tweedie covariance identity expressing the conditional covariance operator
in terms of the score Jacobian for $0 < t < 1$. -/
theorem toEuclideanLin_rectifiedFlowCondCov_eq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    (rectifiedFlowCondCov P t x).toEuclideanLin.toContinuousLinearMap =
      ((1 - t) ^ 2 / t ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((1 - t) ^ 4 / t ^ 2) • fderiv ℝ (rectifiedFlowScore P t) x := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  have hc1 : (1 - t) ^ 2 / t ^ 2 + ((1 - t) ^ 4 / t ^ 2) * -((1 - t) ^ 2)⁻¹ = 0 := by
    field_simp [ht₀.ne', h1t_pos.ne']; ring
  have hc2 : ((1 - t) ^ 4 / t ^ 2) * (t ^ 2 / (1 - t) ^ 4) = 1 := by
    field_simp [ht₀.ne', h1t_pos.ne']
  rw [fderiv_rectifiedFlowScore P ht₀ ht₁ x]
  ext v i
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  calc ((rectifiedFlowCondCov P t x).toEuclideanLin v).ofLp i
      = 0 * v.ofLp i +
          1 * ((rectifiedFlowCondCov P t x).toEuclideanLin v).ofLp i := by ring
    _ = ((1 - t) ^ 2 / t ^ 2 + ((1 - t) ^ 4 / t ^ 2) * -((1 - t) ^ 2)⁻¹) * v.ofLp i +
          ((1 - t) ^ 4 / t ^ 2 * (t ^ 2 / (1 - t) ^ 4)) *
            ((rectifiedFlowCondCov P t x).toEuclideanLin v).ofLp i := by rw [hc1, hc2]
    _ = (1 - t) ^ 2 / t ^ 2 * v.ofLp i +
          (1 - t) ^ 4 / t ^ 2 *
            (-((1 - t) ^ 2)⁻¹ * v.ofLp i +
              t ^ 2 / (1 - t) ^ 4 *
                ((rectifiedFlowCondCov P t x).toEuclideanLin v).ofLp i) := by ring

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of
`rectifiedFlowCondMean P t` for $0 < t < 1$. -/
theorem contDiff_rectifiedFlowCondMean (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) : ContDiff ℝ 2 (rectifiedFlowCondMean P t) := by
  let c : ℝ := t / (1 - t) ^ 2
  let s : ℝ := t ^ 2 / (1 - t) ^ 2
  have hs : 0 < s := div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos (sub_pos.mpr ht₁))
  rw [show rectifiedFlowCondMean P t = fun x : E ↦
      (expQuadPartition P (c • x) s)⁻¹ • ∫ y, exp (expQuadLinearWeight (c • x) s y) • y ∂P from
    funext (rectifiedFlowCondMean_eq_div P ht₀ ht₁)]
  have hlin : ContDiff ℝ 2 (fun x : E ↦ c • x) := contDiff_id.const_smul c
  exact ((contDiff_expQuadPartition P hs).comp hlin |>.inv
    fun x ↦ (expQuadPartition_pos P (c • x) hs).ne').smul
    ((contDiff_integral_expQuadLinearWeight_smul_id P hs).comp hlin)

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of
`rectifiedFlowVelocity P t` for $0 < t < 1$. -/
theorem contDiff_rectifiedFlowVelocity (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) : ContDiff ℝ 2 (rectifiedFlowVelocity P t) :=
  ((contDiff_rectifiedFlowCondMean P ht₀ ht₁).sub contDiff_id).const_smul (1 - t)⁻¹

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of
`rectifiedFlowScore P t` for $0 < t < 1$. -/
theorem contDiff_rectifiedFlowScore (P : Measure E) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) : ContDiff ℝ 2 (rectifiedFlowScore P t) :=
  ((contDiff_rectifiedFlowPDF P ht₀.le ht₁ (n := 3)).log
    fun y ↦ (rectifiedFlowPDF_pos P ht₁ y).ne').gradient_right (by norm_num)

end SmoothnessAndTweedie

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact marginal law of `stdGaussian E` under `rectifiedFlowLaw` for all $t \in \mathbb{R}$. -/
theorem rectifiedFlowLaw_stdGaussian (t : ℝ) :
    rectifiedFlowLaw (stdGaussian E) t =
      (stdGaussian E).map (fun u : E ↦ rectifiedFlowScale t • u) := by
  let T : E × E →L[ℝ] E :=
    t • ContinuousLinearMap.fst ℝ E E + (1 - t) • ContinuousLinearMap.snd ℝ E E
  have hT_fun : (T : E × E → E) = rectifiedFlowInterp t := by
    ext ⟨x, z⟩; simp [T, rectifiedFlowInterp_def]
  let S : E →L[ℝ] E := rectifiedFlowScale t • ContinuousLinearMap.id ℝ E
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [rectifiedFlowLaw_def, ← hT_fun, show (fun u : E ↦ rectifiedFlowScale t • u) = S from rfl,
    charFunDual_map, charFunDual_prod, charFunDual_map]
  have hL1 : (L.comp T).comp (.inl ℝ E E) = t • L := by ext x; simp [T]
  have hL2 : (L.comp T).comp (.inr ℝ E E) = (1 - t) • L := by ext z; simp [T]
  have hLS : L.comp S = rectifiedFlowScale t • L := by ext u; simp [S]
  rw [hL1, hL2, hLS, charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (rectifiedFlowScale_pos t)]
  have hre : -((|t| * ‖L‖) ^ 2) / 2 + -((|1 - t| * ‖L‖) ^ 2) / 2 =
      -(rectifiedFlowScale t * ‖L‖) ^ 2 / 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_rectifiedFlowScale]; ring
  exact_mod_cast hre

/-- Closed-form marginal density of `stdGaussian E` for $0 \le t < 1$. -/
theorem rectifiedFlowPDF_stdGaussian {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowPDF (stdGaussian E) t x =
      (2 * π * (t ^ 2 + (1 - t) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-‖x‖ ^ 2 / (2 * (t ^ 2 + (1 - t) ^ 2))) := by
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := rectifiedFlowScale t
  have hr_pos : 0 < r := rectifiedFlowScale_pos t
  rw [rectifiedFlowPDF_def,
    ouSmoothedPDF_stdGaussian (rectifiedFlowOUSigma_pos ht₁) (rectifiedFlowOUSigma_le_one ht₀)
      (r⁻¹ • x)]
  have hr_pow : r ^ (-(d : ℝ)) * (2 * π) ^ (-(d : ℝ) / 2) =
      (2 * π * (t ^ 2 + (1 - t) ^ 2)) ^ (-(d : ℝ) / 2) := by
    have h1 : r ^ (-(d : ℝ)) = (r ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    rw [h1, mul_comm, ← mul_rpow (by positivity) (by positivity), sq_rectifiedFlowScale]
  have hnorm : -‖r⁻¹ • x‖ ^ 2 / 2 = -‖x‖ ^ 2 / (2 * (t ^ 2 + (1 - t) ^ 2)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow,
      sq_rectifiedFlowScale]
    field_simp [(sq_add_one_sub_sq_pos t).ne']
  rw [← mul_assoc, hr_pow, hnorm]

/-- Exact marginal score of `stdGaussian E` for $0 \le t < 1$. -/
theorem rectifiedFlowScore_stdGaussian {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowScore (stdGaussian E) t x = -(t ^ 2 + (1 - t) ^ 2)⁻¹ • x := by
  let c : ℝ := Real.log ((2 * π * (t ^ 2 + (1 - t) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hfun : (fun y : E ↦ Real.log (rectifiedFlowPDF (stdGaussian E) t y)) =
      fun y ↦ (-(t ^ 2 + (1 - t) ^ 2)⁻¹) / 2 * ‖y‖ ^ 2 + c := by
    ext y
    rw [rectifiedFlowPDF_stdGaussian ht₀ ht₁ y,
      Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
    simp only [c, div_eq_mul_inv, mul_inv]; ring
  rw [rectifiedFlowScore_def, hfun, TauCeti.gradient_mul_norm_sq_add (-(t ^ 2 + (1 - t) ^ 2)⁻¹) c x]

/-- Exact posterior mean of `stdGaussian E` for $0 \le t \le 1$. -/
theorem rectifiedFlowCondMean_stdGaussian {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : E) :
    rectifiedFlowCondMean (stdGaussian E) t x = (t / (t ^ 2 + (1 - t) ^ 2)) • x := by
  rcases ht₁.eq_or_lt with rfl | ht₁
  · simp
  · rw [rectifiedFlowCondMean_def, rectifiedFlowPosterior_of_lt_one _ ht₁ x,
      integral_id_ouReverseKernel_stdGaussian (rectifiedFlowOUSigma_pos ht₁)
        (rectifiedFlowOUSigma_le_one ht₀) ((rectifiedFlowScale t)⁻¹ • x),
      sqrt_one_sub_rectifiedFlowOUSigma_sq ht₀, smul_smul]
    congr 1; rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, sq_rectifiedFlowScale, div_eq_mul_inv]

/-- Exact true velocity of `stdGaussian E` for $0 \le t < 1$. -/
theorem rectifiedFlowVelocity_stdGaussian {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowVelocity (stdGaussian E) t x = ((2 * t - 1) / (t ^ 2 + (1 - t) ^ 2)) • x := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht₁).ne'
  have hpos : 0 < t ^ 2 + (1 - t) ^ 2 := sq_add_one_sub_sq_pos t
  have hsub : (t / (t ^ 2 + (1 - t) ^ 2)) • x - x = (t / (t ^ 2 + (1 - t) ^ 2) - 1) • x := by
    rw [sub_smul, one_smul]
  rw [rectifiedFlowVelocity_def, rectifiedFlowCondMean_stdGaussian ht₀ ht₁.le x, hsub, smul_smul]
  congr 1; field_simp [h1t, hpos.ne']; ring

/-- Exact posterior covariance matrix of `stdGaussian (EuclideanSpace ℝ (Fin d))` for
$0 \le t \le 1$. -/
theorem rectifiedFlowCondCov_stdGaussian {d : ℕ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    rectifiedFlowCondCov (stdGaussian (EuclideanSpace ℝ (Fin d))) t x =
      ((1 - t) ^ 2 / (t ^ 2 + (1 - t) ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · rw [rectifiedFlowCondCov_zero, ← multivariateGaussian_zero_one]
    simpa using @TauCeti.Probability.covMatrix_multivariateGaussian (Fin d) _ _ 0
      (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one
  · rcases ht₁.eq_or_lt with rfl | ht₁
    · simp
    · let E_d := EuclideanSpace ℝ (Fin d)
      let α : ℝ := t / (t ^ 2 + (1 - t) ^ 2)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
      have hpos : 0 < t ^ 2 + (1 - t) ^ 2 := sq_add_one_sub_sq_pos t
      have hfd1 : HasFDerivAt (rectifiedFlowCondMean (stdGaussian E_d) t)
          (α • ContinuousLinearMap.id ℝ E_d) x := by
        rw [show rectifiedFlowCondMean (stdGaussian E_d) t = fun y : E_d ↦ α • y from
          funext (rectifiedFlowCondMean_stdGaussian ht₀.le ht₁.le)]
        exact (hasFDerivAt_id x).const_smul α
      have heq : (t / (1 - t) ^ 2) •
          (rectifiedFlowCondCov (stdGaussian E_d) t x).toEuclideanLin.toContinuousLinearMap =
          α • ContinuousLinearMap.id ℝ E_d :=
        (hasFDerivAt_rectifiedFlowCondMean (stdGaussian E_d) ht₀ ht₁ x).unique hfd1
      have hc_ne : t / (1 - t) ^ 2 ≠ 0 := div_ne_zero ht₀.ne' (pow_ne_zero 2 h1t_pos.ne')
      ext i j
      let e_j : E_d := WithLp.toLp 2 (Pi.single j 1)
      have happ := congrArg (fun L : E_d →L[ℝ] E_d ↦ (L e_j).ofLp i) heq
      rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, WithLp.ofLp_smul,
        WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.id_apply] at happ
      have hmul : ((rectifiedFlowCondCov (stdGaussian E_d) t x).toEuclideanLin e_j).ofLp i =
          rectifiedFlowCondCov (stdGaussian E_d) t x i j := by
        change ((rectifiedFlowCondCov (stdGaussian E_d) t x) *ᵥ Pi.single j 1) i = _
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
      have hej_i : e_j.ofLp i = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        simp [e_j, Pi.single_apply, Matrix.one_apply]
      rw [hmul, hej_i] at happ
      rw [Matrix.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ hc_ne
        (rectifiedFlowCondCov (stdGaussian E_d) t x i j), happ, ← mul_assoc]
      congr 1; dsimp only [α]; field_simp [ht₀.ne', h1t_pos.ne', hpos.ne']

/-- Partition integral of `Measure.dirac 0` equals `1`. -/
@[simp] theorem expQuadPartition_dirac_zero (v : E) (s : ℝ) :
    expQuadPartition (Measure.dirac (0 : E)) v s = 1 := by
  simp [expQuadPartition_def, expQuadLinearWeight_def]

/-- Exponential-quadratic-linear tilt of `Measure.dirac 0` equals `Measure.dirac 0`. -/
@[simp] theorem expQuadLinearTilt_dirac_zero (v : E) (s : ℝ) :
    expQuadLinearTilt (Measure.dirac (0 : E)) v s = Measure.dirac 0 := by
  rw [expQuadLinearTilt_def]
  exact TauCeti.tilted_dirac 0 (expQuadLinearWeight v s)

/-- Marginal law of `Measure.dirac 0` under `rectifiedFlowLaw`. -/
theorem rectifiedFlowLaw_dirac_zero (t : ℝ) :
    rectifiedFlowLaw (Measure.dirac (0 : E)) t = (stdGaussian E).map (fun z : E ↦ (1 - t) • z) := by
  have hfun : rectifiedFlowInterp t ∘ Prod.mk 0 = fun z : E ↦ (1 - t) • z :=
    funext fun z ↦ by simp [rectifiedFlowInterp_def]
  rw [rectifiedFlowLaw_def, Measure.dirac_prod,
    Measure.map_map (measurable_rectifiedFlowInterp t) measurable_prodMk_left, hfun]

/-- Closed-form marginal density of `Measure.dirac 0` for $0 \le t < 1$. -/
theorem rectifiedFlowPDF_dirac_zero {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowPDF (Measure.dirac (0 : E)) t x =
      (2 * π * (1 - t) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-‖x‖ ^ 2 / (2 * (1 - t) ^ 2)) := by
  rw [rectifiedFlowPDF_eq_mul_expQuadPartition (Measure.dirac 0) ht₀ ht₁ x,
    expQuadPartition_dirac_zero, mul_one]

/-- Posterior distribution for `Measure.dirac 0` equals `Measure.dirac 0` for $0 \le t < 1$. -/
theorem rectifiedFlowPosterior_dirac_zero_of_lt_one {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowPosterior (Measure.dirac (0 : E)) t x = Measure.dirac 0 := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · exact rectifiedFlowPosterior_zero (Measure.dirac 0) x
  · rw [rectifiedFlowPosterior_eq_expQuadLinearTilt (Measure.dirac 0) ht₀ ht₁ x,
      expQuadLinearTilt_dirac_zero]

/-- Posterior mean for `Measure.dirac 0` vanishes for $0 \le t < 1$. -/
theorem rectifiedFlowCondMean_dirac_zero {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowCondMean (Measure.dirac (0 : E)) t x = 0 := by
  rw [rectifiedFlowCondMean_def, rectifiedFlowPosterior_dirac_zero_of_lt_one ht₀ ht₁ x,
    integral_dirac]

/-- Exact true velocity for `Measure.dirac 0` when $0 \le t < 1$: $v_t(x) = -(1 - t)^{-1} x$. -/
theorem rectifiedFlowVelocity_dirac_zero {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowVelocity (Measure.dirac (0 : E)) t x = -(1 - t)⁻¹ • x := by
  rw [rectifiedFlowVelocity_def, rectifiedFlowCondMean_dirac_zero ht₀ ht₁ x,
    zero_sub, smul_neg, neg_smul]

/-- Exact marginal score for `Measure.dirac 0` when $0 \le t < 1$: $s_t(x) = -(1 - t)^{-2} x$. -/
theorem rectifiedFlowScore_dirac_zero {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x : E) :
    rectifiedFlowScore (Measure.dirac (0 : E)) t x = -((1 - t) ^ 2)⁻¹ • x := by
  let c : ℝ := Real.log ((2 * π * (1 - t) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hfun : (fun y : E ↦ Real.log (rectifiedFlowPDF (Measure.dirac 0) t y)) =
      fun y ↦ (-((1 - t) ^ 2)⁻¹) / 2 * ‖y‖ ^ 2 + c := by
    ext y; rw [rectifiedFlowPDF_dirac_zero ht₀ ht₁ y,
      Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
    simp only [c, div_eq_mul_inv, mul_inv]; ring
  rw [rectifiedFlowScore_def, hfun, TauCeti.gradient_mul_norm_sq_add (-((1 - t) ^ 2)⁻¹) c x]

private lemma covMatrix_dirac {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.covMatrix (Measure.dirac z) = 0 := by
  ext i j; simp [TauCeti.covMatrix_apply, covariance]

/-- Exact posterior covariance matrix for `Measure.dirac 0` vanishes for all $t \in \mathbb{R}$. -/
@[simp] theorem rectifiedFlowCondCov_dirac_zero {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rectifiedFlowCondCov (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) t x = 0 := by
  by_cases ht : t < 1
  · rw [rectifiedFlowCondCov_def, rectifiedFlowPosterior_of_lt_one _ ht x]
    by_cases hσ : 0 < rectifiedFlowOUSigma t ∧ rectifiedFlowOUSigma t ≤ 1
    · rw [ouReverseKernel_apply_of_mem_Ioc _ hσ.1 hσ.2, expQuadLinearTilt_dirac_zero,
        covMatrix_dirac]
    · have hker : ouReverseKernel (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
          (rectifiedFlowOUSigma t) = Kernel.id := by simp [ouReverseKernel_def, hσ]
      rw [hker, Kernel.id_apply, covMatrix_dirac]
  · rw [rectifiedFlowCondCov_def, rectifiedFlowPosterior_of_one_le _ (not_lt.mp ht),
      covMatrix_dirac]

end Witnesses

end PaperLib.ProbabilityTheory
