/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import PaperLib.Analysis.PDE.VortexRing.AxisymmetricFiveDim
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kaufmann–Scully Vortex Profile, Liouville PDE, and Linearized Kernel Modes

The classical Kaufmann–Scully (Liouville) planar vortex profile
$U_0(y) = 8 / (1 + y_1^2 + y_2^2)^2$ and its logarithmic stream function
$\Gamma_0(y) = \log U_0(y)$ on $\mathbb{R}^2$: positivity, radial and reflection symmetries,
$C^\infty$ smoothness, polynomial decay bounds, exact first and second partial derivatives, the
Liouville equation $-\Delta \Gamma_0 = U_0$, the stationary 2D Euler identity
$\nabla^\perp \Gamma_0 \cdot \nabla U_0 = 0$, integrability and total circulation
$\int_{\mathbb{R}^2} U_0 = 8\pi$, together with the linearized Liouville operator
$L_0 \varphi = \Delta \varphi + U_0 \varphi$, its three explicit scaling and translation kernel
modes $Z_0, Z_1, Z_2$, their linear independence, and explicit point-evaluation witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `VortexRing.kaufmannScullyVorticity`, `VortexRing.kaufmannScullyStream`,
  `VortexRing.exp_kaufmannScullyStream`, `VortexRing.kaufmannScullyStream_eq_log_sub`,
  `VortexRing.contDiff_kaufmannScullyVorticity`, `VortexRing.contDiff_kaufmannScullyStream`.
* `VortexRing.partialRho_kaufmannScullyStream`, `VortexRing.partialZ_kaufmannScullyStream`,
  `VortexRing.partialRho_partialRho_kaufmannScullyStream`,
  `VortexRing.partialZ_partialZ_kaufmannScullyStream`,
  `VortexRing.planarLaplacian_kaufmannScullyStream`,
  `VortexRing.neg_planarLaplacian_kaufmannScullyStream`,
  `VortexRing.perpGradDot_kaufmannScully`.
* `VortexRing.integrable_kaufmannScullyVorticity`,
  `VortexRing.integral_kaufmannScullyVorticity`.
* `VortexRing.liouvilleLinearOp`, `VortexRing.liouvilleLinearOp_zero`,
  `VortexRing.liouvilleLinearOp_neg`, `VortexRing.liouvilleLinearOp_smul`,
  `VortexRing.liouvilleLinearOp_add`, `VortexRing.liouvilleLinearOp_sub`.
* `VortexRing.kaufmannScullyKernelZero`, `VortexRing.kaufmannScullyKernelOne`,
  `VortexRing.kaufmannScullyKernelTwo`, `VortexRing.liouvilleLinearOp_kaufmannScullyKernelZero`,
  `VortexRing.liouvilleLinearOp_kaufmannScullyKernelOne`,
  `VortexRing.liouvilleLinearOp_kaufmannScullyKernelTwo`,
  `VortexRing.liouvilleLinearOp_kernelLinearComb`, and explicit evaluation witnesses.
-/

public section

noncomputable section

namespace VortexRing

open Filter MeasureTheory Set TauCeti.PDE Topology
open scoped ContDiff ENNReal

/-! ### 1. Kaufmann–Scully vorticity profile and stream function -/

private lemma one_add_sq_add_sq_pos (y : ℝ × ℝ) : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity

private lemma one_add_sq_add_sq_ne_zero (y : ℝ × ℝ) : 1 + y.1 ^ 2 + y.2 ^ 2 ≠ 0 :=
  (one_add_sq_add_sq_pos y).ne'

private lemma one_le_one_add_sq_add_sq (y : ℝ × ℝ) : 1 ≤ 1 + y.1 ^ 2 + y.2 ^ 2 := by
  nlinarith [sq_nonneg y.1, sq_nonneg y.2]

private lemma contDiff_one_add_sq_add_sq :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ ↦ 1 + y.1 ^ 2 + y.2 ^ 2) :=
  (contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)

private lemma hasDerivAt_rho_denom (y : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2 + y.2 ^ 2) (2 * y.1) y.1 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * y.1) y.1 := by simpa using hasDerivAt_pow 2 y.1
  simpa using (h1.const_add 1).add_const (y.2 ^ 2)

private lemma hasDerivAt_z_denom (y : ℝ × ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 + y.1 ^ 2 + z ^ 2) (2 * y.2) y.2 := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y.2) y.2 := by simpa using hasDerivAt_pow 2 y.2
  simpa using h1.const_add (1 + y.1 ^ 2)

private lemma partialZ_swap (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    partialZ (fun p ↦ f (p.2, p.1)) y = partialRho f (y.2, y.1) := rfl

private lemma planarLaplacian_swap (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    planarLaplacian (fun p ↦ f (p.2, p.1)) y = planarLaplacian f (y.2, y.1) := by
  rw [planarLaplacian_def, planarLaplacian_def]; exact add_comm _ _

/-- The Kaufmann–Scully (Liouville) planar vortex profile
$U_0(y) = 8 / (1 + y_1^2 + y_2^2)^2$ on $\mathbb{R}^2$. -/
def kaufmannScullyVorticity (y : ℝ × ℝ) : ℝ :=
  8 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2

theorem kaufmannScullyVorticity_def :
    kaufmannScullyVorticity = fun y ↦ 8 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by rfl

@[simp] theorem kaufmannScullyVorticity_apply (y : ℝ × ℝ) :
    kaufmannScullyVorticity y = 8 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by rfl

theorem kaufmannScullyVorticity_pos (y : ℝ × ℝ) : 0 < kaufmannScullyVorticity y := by
  rw [kaufmannScullyVorticity_apply]; positivity

theorem kaufmannScullyVorticity_nonneg (y : ℝ × ℝ) : 0 ≤ kaufmannScullyVorticity y :=
  (kaufmannScullyVorticity_pos y).le

theorem kaufmannScullyVorticity_le_eight (y : ℝ × ℝ) : kaufmannScullyVorticity y ≤ 8 := by
  rw [kaufmannScullyVorticity_apply]
  exact div_le_self (by norm_num) (by nlinarith [one_le_one_add_sq_add_sq y])

theorem kaufmannScullyVorticity_eq_meridionalRadius (y : ℝ × ℝ) :
    kaufmannScullyVorticity y = 8 / (1 + meridionalRadius y ^ 2) ^ 2 := by
  rw [kaufmannScullyVorticity_apply, meridionalRadius_sq]; ring_nf

theorem kaufmannScullyVorticity_le_norm_decay (y : ℝ × ℝ) :
    kaufmannScullyVorticity y ≤ 8 / (1 + ‖y‖ ^ 2) ^ 2 := by
  rw [kaufmannScullyVorticity_apply]
  have hnorm_sq : ‖y‖ ^ 2 ≤ y.1 ^ 2 + y.2 ^ 2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖y.1‖ ‖y.2‖ with h | h <;>
      rw [h, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg ‖y‖])

theorem kaufmannScullyVorticity_neg (y : ℝ × ℝ) :
    kaufmannScullyVorticity (-y) = kaufmannScullyVorticity y := by
  simp [kaufmannScullyVorticity_apply]

theorem kaufmannScullyVorticity_reflect_fst (y : ℝ × ℝ) :
    kaufmannScullyVorticity (-y.1, y.2) = kaufmannScullyVorticity y := by
  simp [kaufmannScullyVorticity_apply]

theorem kaufmannScullyVorticity_reflect_snd (y : ℝ × ℝ) :
    kaufmannScullyVorticity (y.1, -y.2) = kaufmannScullyVorticity y := by
  simp [kaufmannScullyVorticity_apply]

theorem kaufmannScullyVorticity_swap (y : ℝ × ℝ) :
    kaufmannScullyVorticity (y.2, y.1) = kaufmannScullyVorticity y := by
  simp only [kaufmannScullyVorticity_apply]; ring_nf

theorem kaufmannScullyVorticity_perpVec (y : ℝ × ℝ) :
    kaufmannScullyVorticity (perpVec y) = kaufmannScullyVorticity y := by
  simp only [kaufmannScullyVorticity_apply, perpVec_fst, perpVec_snd]; ring_nf

theorem contDiff_kaufmannScullyVorticity : ContDiff ℝ ∞ kaufmannScullyVorticity := by
  rw [kaufmannScullyVorticity_def]
  exact contDiff_const.div (contDiff_one_add_sq_add_sq.pow 2)
    fun y ↦ pow_ne_zero 2 (one_add_sq_add_sq_ne_zero y)

theorem continuous_kaufmannScullyVorticity : Continuous kaufmannScullyVorticity :=
  contDiff_kaufmannScullyVorticity.continuous

/-- The Kaufmann–Scully logarithmic stream function $\Gamma_0(y) = \log U_0(y)$. -/
def kaufmannScullyStream (y : ℝ × ℝ) : ℝ :=
  Real.log (kaufmannScullyVorticity y)

theorem kaufmannScullyStream_def :
    kaufmannScullyStream = fun y ↦ Real.log (kaufmannScullyVorticity y) := by rfl

@[simp] theorem kaufmannScullyStream_apply (y : ℝ × ℝ) :
    kaufmannScullyStream y = Real.log (kaufmannScullyVorticity y) := by rfl

theorem exp_kaufmannScullyStream (y : ℝ × ℝ) :
    Real.exp (kaufmannScullyStream y) = kaufmannScullyVorticity y :=
  Real.exp_log (kaufmannScullyVorticity_pos y)

theorem kaufmannScullyStream_eq_log_sub (y : ℝ × ℝ) :
    kaufmannScullyStream y = Real.log 8 - 2 * Real.log (1 + y.1 ^ 2 + y.2 ^ 2) := by
  rw [kaufmannScullyStream_apply, kaufmannScullyVorticity_apply,
    Real.log_div (by norm_num) (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero y)), Real.log_pow]; ring

theorem contDiff_kaufmannScullyStream : ContDiff ℝ ∞ kaufmannScullyStream := by
  rw [kaufmannScullyStream_def]
  exact contDiff_kaufmannScullyVorticity.log fun y ↦ (kaufmannScullyVorticity_pos y).ne'

theorem kaufmannScullyStream_neg (y : ℝ × ℝ) :
    kaufmannScullyStream (-y) = kaufmannScullyStream y := by
  rw [kaufmannScullyStream_apply, kaufmannScullyVorticity_neg, kaufmannScullyStream_apply]

theorem kaufmannScullyStream_swap (y : ℝ × ℝ) :
    kaufmannScullyStream (y.2, y.1) = kaufmannScullyStream y := by
  rw [kaufmannScullyStream_apply, kaufmannScullyVorticity_swap, kaufmannScullyStream_apply]

/-! ### 2. Exact partial derivatives, Liouville PDE, and stationary 2D Euler identity -/

theorem partialRho_kaufmannScullyStream (y : ℝ × ℝ) :
    partialRho kaufmannScullyStream y = -4 * y.1 / (1 + y.1 ^ 2 + y.2 ^ 2) := by
  have heq : (fun r ↦ kaufmannScullyStream (r, y.2)) =
      fun r ↦ Real.log 8 - 2 * Real.log (1 + r ^ 2 + y.2 ^ 2) :=
    funext fun r ↦ kaufmannScullyStream_eq_log_sub (r, y.2)
  rw [partialRho_def, heq]
  have hd : HasDerivAt (fun r ↦ Real.log 8 - 2 * Real.log (1 + r ^ 2 + y.2 ^ 2))
      (-4 * y.1 / (1 + y.1 ^ 2 + y.2 ^ 2)) y.1 := by
    have hlog := (hasDerivAt_rho_denom y).log (one_add_sq_add_sq_ne_zero y)
    convert (hasDerivAt_const y.1 (Real.log 8)).sub (hlog.const_mul 2) using 1; ring
  exact hd.deriv

theorem partialZ_kaufmannScullyStream (y : ℝ × ℝ) :
    partialZ kaufmannScullyStream y = -4 * y.2 / (1 + y.1 ^ 2 + y.2 ^ 2) := by
  have hswap : kaufmannScullyStream = fun p ↦ kaufmannScullyStream (p.2, p.1) :=
    funext fun p ↦ (kaufmannScullyStream_swap p).symm
  conv_lhs => rw [hswap]
  rw [partialZ_swap, partialRho_kaufmannScullyStream]; ring_nf

theorem partialRho_partialRho_kaufmannScullyStream (y : ℝ × ℝ) :
    partialRho (partialRho kaufmannScullyStream) y =
      4 * (y.1 ^ 2 - y.2 ^ 2 - 1) / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
  have heq : (fun r ↦ partialRho kaufmannScullyStream (r, y.2)) =
      fun r ↦ -4 * r / (1 + r ^ 2 + y.2 ^ 2) :=
    funext fun r ↦ partialRho_kaufmannScullyStream (r, y.2)
  rw [partialRho_def, heq]
  have hnum : HasDerivAt (fun r : ℝ ↦ -4 * r) (-4) y.1 := by
    simpa using (hasDerivAt_id y.1).const_mul (-4 : ℝ)
  rw [(hnum.fun_div (hasDerivAt_rho_denom y) (one_add_sq_add_sq_ne_zero y)).deriv]; ring

theorem partialZ_partialZ_kaufmannScullyStream (y : ℝ × ℝ) :
    partialZ (partialZ kaufmannScullyStream) y =
      4 * (y.2 ^ 2 - y.1 ^ 2 - 1) / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
  have hswap : kaufmannScullyStream = fun p ↦ kaufmannScullyStream (p.2, p.1) :=
    funext fun p ↦ (kaufmannScullyStream_swap p).symm
  conv_lhs => rw [hswap]
  have h1 : partialZ (partialZ (fun p ↦ kaufmannScullyStream (p.2, p.1))) y =
      partialRho (partialRho kaufmannScullyStream) (y.2, y.1) := rfl
  rw [h1, partialRho_partialRho_kaufmannScullyStream]; ring_nf

/-- The Kaufmann–Scully stream function solves the Liouville PDE $\Delta \Gamma_0 = -U_0$. -/
theorem planarLaplacian_kaufmannScullyStream (y : ℝ × ℝ) :
    planarLaplacian kaufmannScullyStream y = -kaufmannScullyVorticity y := by
  rw [planarLaplacian_def, partialRho_partialRho_kaufmannScullyStream,
    partialZ_partialZ_kaufmannScullyStream, kaufmannScullyVorticity_apply]; ring

/-- Equivalently, $-\Delta \Gamma_0 = U_0 = e^{\Gamma_0}$ everywhere on $\mathbb{R}^2$. -/
theorem neg_planarLaplacian_kaufmannScullyStream (y : ℝ × ℝ) :
    -planarLaplacian kaufmannScullyStream y = kaufmannScullyVorticity y := by
  rw [planarLaplacian_kaufmannScullyStream, neg_neg]

/-- The pair $(\Gamma_0, U_0)$ satisfies the stationary 2D Euler transport identity
$\nabla^\perp \Gamma_0 \cdot \nabla U_0 = 0$. -/
theorem perpGradDot_kaufmannScully (y : ℝ × ℝ) :
    perpGradDot kaufmannScullyStream kaufmannScullyVorticity y = 0 := by
  have hcomp : kaufmannScullyVorticity = Real.exp ∘ kaufmannScullyStream :=
    funext fun p ↦ (exp_kaufmannScullyStream p).symm
  rw [hcomp]
  exact perpGradDot_comp_right
    (contDiff_kaufmannScullyStream.differentiable (by simp) y) Real.differentiableAt_exp

/-! ### 3. Total circulation and integrability on `ℝ × ℝ` -/

private lemma polarCoord_symm_sq_sum (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
  calc
    (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
      = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = p.1 ^ 2 := mul_one _

private lemma kaufmannScullyVorticity_polarCoord_symm (p : ℝ × ℝ) :
    kaufmannScullyVorticity (polarCoord.symm p) = 8 / (1 + p.1 ^ 2) ^ 2 := by
  rw [kaufmannScullyVorticity_apply, add_assoc, polarCoord_symm_sq_sum]

private lemma hasDerivAt_radial_antideriv (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -4 / (1 + t ^ 2)) (8 * r / (1 + r ^ 2) ^ 2) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  convert (hasDerivAt_const r (-4 : ℝ)).fun_div hd hden using 1; ring

private lemma tendsto_radial_antideriv :
    Tendsto (fun t : ℝ ↦ -4 / (1 + t ^ 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <|
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

private lemma integrableOn_radial_profile :
    IntegrableOn (fun r : ℝ ↦ 8 * r / (1 + r ^ 2) ^ 2) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (a := 0) (l := 0)
    (fun r _ ↦ hasDerivAt_radial_antideriv r)
    (fun r (hr : 0 < r) ↦ by positivity) tendsto_radial_antideriv

private lemma integral_radial_profile :
    ∫ r in Set.Ioi (0 : ℝ), 8 * r / (1 + r ^ 2) ^ 2 = 4 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (l := 0)
    (fun r _ ↦ hasDerivAt_radial_antideriv r)
    (fun r (hr : 0 < r) ↦ by positivity) tendsto_radial_antideriv
  norm_num at h; exact h

/-- The Kaufmann–Scully vorticity profile is Lebesgue integrable on $\mathbb{R}^2$. -/
theorem integrable_kaufmannScullyVorticity :
    Integrable kaufmannScullyVorticity (volume : Measure (ℝ × ℝ)) := by
  refine ⟨continuous_kaufmannScullyVorticity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall kaufmannScullyVorticity_nonneg)]
  have hl :
      ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (kaufmannScullyVorticity y) =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 * ENNReal.ofReal (kaufmannScullyVorticity (polarCoord.symm p)) := by
    simpa [smul_eq_mul] using
      (lintegral_comp_polarCoord_symm (fun y ↦ ENNReal.ofReal (kaufmannScullyVorticity y))).symm
  rw [hl]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hcongr :
      (∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal p.1 * ENNReal.ofReal (kaufmannScullyVorticity (polarCoord.symm p))
          ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (8 * p.1 / (1 + p.1 ^ 2) ^ 2) * (1 : ℝ≥0∞)
          ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    refine lintegral_congr_ae ?_
    have hfst : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)), 0 < p.1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Eventually.of_forall fun _ ↦ hr
    filter_upwards [hfst] with p hp
    rw [kaufmannScullyVorticity_polarCoord_symm, mul_one, ← ENNReal.ofReal_mul hp.le]
    congr 1; ring
  rw [hcongr]
  have hrc : Continuous fun r : ℝ ↦ 8 * r / (1 + r ^ 2) ^ 2 :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun r ↦ by positivity
  have hm : AEMeasurable (fun r : ℝ ↦ ENNReal.ofReal (8 * r / (1 + r ^ 2) ^ 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ENNReal.continuous_ofReal.comp hrc).measurable.aemeasurable
  rw [lintegral_prod_mul hm aemeasurable_const]
  have hrad_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun r : ℝ ↦ 8 * r / (1 + r ^ 2) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r); positivity
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_radial_profile hrad_nn,
    integral_radial_profile]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Total circulation (mass normalization) of the Kaufmann–Scully profile:
$\int_{\mathbb{R}^2} U_0(y)\,dy = 8\pi$. -/
theorem integral_kaufmannScullyVorticity :
    ∫ y : ℝ × ℝ, kaufmannScullyVorticity y = 8 * Real.pi := by
  rw [← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hcongr :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 • kaufmannScullyVorticity (polarCoord.symm p) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (8 * p.1 / (1 + p.1 ^ 2) ^ 2) * (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    rw [kaufmannScullyVorticity_polarCoord_symm, smul_eq_mul]; ring
  rw [hcongr, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ ↦ 8 * r / (1 + r ^ 2) ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_radial_profile]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_Ioo, Measure.real_def]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring

/-! ### 4. Linearized Liouville operator and explicit kernel modes -/

/-- The linearized Liouville operator at the Kaufmann–Scully vortex profile,
$L_0 \varphi(y) = \Delta \varphi(y) + U_0(y)\,\varphi(y)$. -/
def liouvilleLinearOp (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  planarLaplacian φ y + kaufmannScullyVorticity y * φ y

theorem liouvilleLinearOp_def :
    liouvilleLinearOp = fun φ y ↦ planarLaplacian φ y + kaufmannScullyVorticity y * φ y := by rfl

theorem liouvilleLinearOp_apply (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    liouvilleLinearOp φ y = planarLaplacian φ y + kaufmannScullyVorticity y * φ y := by rfl

@[simp] theorem liouvilleLinearOp_zero (y : ℝ × ℝ) : liouvilleLinearOp 0 y = 0 := by
  rw [liouvilleLinearOp_apply]
  have h0 : (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 := rfl
  rw [h0, planarLaplacian_const]; ring

theorem liouvilleLinearOp_neg (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    liouvilleLinearOp (-φ) y = -liouvilleLinearOp φ y := by
  rw [liouvilleLinearOp_apply, planarLaplacian_neg, Pi.neg_apply, liouvilleLinearOp_apply]; ring

theorem liouvilleLinearOp_smul (c : ℝ) (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    liouvilleLinearOp (c • φ) y = c * liouvilleLinearOp φ y := by
  rw [liouvilleLinearOp_apply, planarLaplacian_smul, Pi.smul_apply, smul_eq_mul,
    liouvilleLinearOp_apply]; ring

theorem liouvilleLinearOp_add {φ ψ : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ y) (hψ : ContDiffAt ℝ 2 ψ y) :
    liouvilleLinearOp (φ + ψ) y = liouvilleLinearOp φ y + liouvilleLinearOp ψ y := by
  rw [liouvilleLinearOp_apply, planarLaplacian_add hφ hψ, Pi.add_apply,
    liouvilleLinearOp_apply, liouvilleLinearOp_apply]; ring

theorem liouvilleLinearOp_sub {φ ψ : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ y) (hψ : ContDiffAt ℝ 2 ψ y) :
    liouvilleLinearOp (φ - ψ) y = liouvilleLinearOp φ y - liouvilleLinearOp ψ y := by
  rw [liouvilleLinearOp_apply, planarLaplacian_sub hφ hψ, Pi.sub_apply,
    liouvilleLinearOp_apply, liouvilleLinearOp_apply]; ring

/-- Scaling kernel mode $Z_0(y) = (1 - (y_1^2 + y_2^2)) / (1 + y_1^2 + y_2^2)$ of $L_0$. -/
def kaufmannScullyKernelZero (y : ℝ × ℝ) : ℝ :=
  (1 - (y.1 ^ 2 + y.2 ^ 2)) / (1 + y.1 ^ 2 + y.2 ^ 2)

theorem kaufmannScullyKernelZero_def :
    kaufmannScullyKernelZero = fun y ↦ (1 - (y.1 ^ 2 + y.2 ^ 2)) / (1 + y.1 ^ 2 + y.2 ^ 2) := by rfl

@[simp] theorem kaufmannScullyKernelZero_apply (y : ℝ × ℝ) :
    kaufmannScullyKernelZero y = (1 - (y.1 ^ 2 + y.2 ^ 2)) / (1 + y.1 ^ 2 + y.2 ^ 2) := by rfl

theorem contDiff_kaufmannScullyKernelZero : ContDiff ℝ ∞ kaufmannScullyKernelZero := by
  rw [kaufmannScullyKernelZero_def]
  exact (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div
    contDiff_one_add_sq_add_sq one_add_sq_add_sq_ne_zero

theorem abs_kaufmannScullyKernelZero_le_one (y : ℝ × ℝ) :
    |kaufmannScullyKernelZero y| ≤ 1 := by
  rw [kaufmannScullyKernelZero_apply, abs_div, abs_of_pos (one_add_sq_add_sq_pos y),
    div_le_one (one_add_sq_add_sq_pos y), abs_le]
  constructor <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2]

/-- First translation kernel mode $Z_1(y) = -4 y_1 / (1 + y_1^2 + y_2^2) = \partial_1 \Gamma_0(y)$
of $L_0$. -/
def kaufmannScullyKernelOne (y : ℝ × ℝ) : ℝ :=
  -4 * y.1 / (1 + y.1 ^ 2 + y.2 ^ 2)

theorem kaufmannScullyKernelOne_def :
    kaufmannScullyKernelOne = fun y ↦ -4 * y.1 / (1 + y.1 ^ 2 + y.2 ^ 2) := by rfl

@[simp] theorem kaufmannScullyKernelOne_apply (y : ℝ × ℝ) :
    kaufmannScullyKernelOne y = -4 * y.1 / (1 + y.1 ^ 2 + y.2 ^ 2) := by rfl

theorem kaufmannScullyKernelOne_eq_partialRho :
    kaufmannScullyKernelOne = partialRho kaufmannScullyStream :=
  funext fun y ↦ (partialRho_kaufmannScullyStream y).symm

theorem contDiff_kaufmannScullyKernelOne : ContDiff ℝ ∞ kaufmannScullyKernelOne := by
  rw [kaufmannScullyKernelOne_def]
  exact (contDiff_const.mul contDiff_fst).div
    contDiff_one_add_sq_add_sq one_add_sq_add_sq_ne_zero

theorem abs_kaufmannScullyKernelOne_le_two (y : ℝ × ℝ) :
    |kaufmannScullyKernelOne y| ≤ 2 := by
  rw [kaufmannScullyKernelOne_apply, abs_div, abs_of_pos (one_add_sq_add_sq_pos y),
    div_le_iff₀ (one_add_sq_add_sq_pos y), abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  nlinarith [sq_nonneg (|y.1| - 1), sq_abs y.1, sq_nonneg y.2]

theorem abs_kaufmannScullyKernelOne_le_decay (y : ℝ × ℝ) :
    |kaufmannScullyKernelOne y| ≤ 4 * meridionalRadius y / (1 + meridionalRadius y ^ 2) := by
  rw [kaufmannScullyKernelOne_apply, abs_div, abs_of_pos (one_add_sq_add_sq_pos y),
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), meridionalRadius_sq, add_assoc]
  have h1 : |y.1| ≤ meridionalRadius y := by
    rw [← Real.sqrt_sq_eq_abs, meridionalRadius_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y.2))
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Second translation kernel mode $Z_2(y) = -4 y_2 / (1 + y_1^2 + y_2^2) = \partial_2 \Gamma_0(y)$
of $L_0$. -/
def kaufmannScullyKernelTwo (y : ℝ × ℝ) : ℝ :=
  -4 * y.2 / (1 + y.1 ^ 2 + y.2 ^ 2)

theorem kaufmannScullyKernelTwo_def :
    kaufmannScullyKernelTwo = fun y ↦ -4 * y.2 / (1 + y.1 ^ 2 + y.2 ^ 2) := by rfl

@[simp] theorem kaufmannScullyKernelTwo_apply (y : ℝ × ℝ) :
    kaufmannScullyKernelTwo y = -4 * y.2 / (1 + y.1 ^ 2 + y.2 ^ 2) := by rfl

theorem kaufmannScullyKernelTwo_eq_partialZ :
    kaufmannScullyKernelTwo = partialZ kaufmannScullyStream :=
  funext fun y ↦ (partialZ_kaufmannScullyStream y).symm

theorem contDiff_kaufmannScullyKernelTwo : ContDiff ℝ ∞ kaufmannScullyKernelTwo := by
  rw [kaufmannScullyKernelTwo_def]
  exact (contDiff_const.mul contDiff_snd).div
    contDiff_one_add_sq_add_sq one_add_sq_add_sq_ne_zero

theorem abs_kaufmannScullyKernelTwo_le_two (y : ℝ × ℝ) :
    |kaufmannScullyKernelTwo y| ≤ 2 := by
  have heq : kaufmannScullyKernelTwo y = kaufmannScullyKernelOne (y.2, y.1) := by
    simp only [kaufmannScullyKernelTwo_apply, kaufmannScullyKernelOne_apply]; ring_nf
  rw [heq]; exact abs_kaufmannScullyKernelOne_le_two (y.2, y.1)

theorem abs_kaufmannScullyKernelTwo_le_decay (y : ℝ × ℝ) :
    |kaufmannScullyKernelTwo y| ≤ 4 * meridionalRadius y / (1 + meridionalRadius y ^ 2) := by
  have heq : kaufmannScullyKernelTwo y = kaufmannScullyKernelOne (y.2, y.1) := by
    simp only [kaufmannScullyKernelTwo_apply, kaufmannScullyKernelOne_apply]; ring_nf
  have hr : meridionalRadius (y.2, y.1) = meridionalRadius y := by
    rw [meridionalRadius_def, meridionalRadius_def, add_comm]
  rw [heq, ← hr]; exact abs_kaufmannScullyKernelOne_le_decay (y.2, y.1)

/-! ### 5. Exact kernel equations for `L₀` and non-vacuity witnesses -/

private lemma partialRho_kernelZero (y : ℝ × ℝ) :
    partialRho kaufmannScullyKernelZero y = -4 * y.1 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
  rw [partialRho_def]
  have hnum : HasDerivAt (fun r : ℝ ↦ 1 - (r ^ 2 + y.2 ^ 2)) (-2 * y.1) y.1 := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * y.1) y.1 := by simpa using hasDerivAt_pow 2 y.1
    convert (hasDerivAt_const y.1 (1 : ℝ)).sub (hsq.add_const (y.2 ^ 2)) using 1; ring
  rw [show (fun r ↦ kaufmannScullyKernelZero (r, y.2)) =
      fun r ↦ (1 - (r ^ 2 + y.2 ^ 2)) / (1 + r ^ 2 + y.2 ^ 2) from rfl,
    (hnum.fun_div (hasDerivAt_rho_denom y) (one_add_sq_add_sq_ne_zero y)).deriv]; ring

private lemma partialRho_partialRho_kernelZero (y : ℝ × ℝ) :
    partialRho (partialRho kaufmannScullyKernelZero) y =
      (12 * y.1 ^ 2 - 4 * y.2 ^ 2 - 4) / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 3 := by
  have heq : (fun r ↦ partialRho kaufmannScullyKernelZero (r, y.2)) =
      fun r ↦ -4 * r / (1 + r ^ 2 + y.2 ^ 2) ^ 2 :=
    funext fun r ↦ partialRho_kernelZero (r, y.2)
  rw [partialRho_def, heq]
  have hnum : HasDerivAt (fun r : ℝ ↦ -4 * r) (-4) y.1 := by
    simpa using (hasDerivAt_id y.1).const_mul (-4 : ℝ)
  have hden : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2 + y.2 ^ 2) ^ 2)
      (4 * y.1 * (1 + y.1 ^ 2 + y.2 ^ 2)) y.1 := by
    convert (hasDerivAt_rho_denom y).pow 2 using 1; ring
  rw [(hnum.fun_div hden (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero y))).deriv]
  have hne := one_add_sq_add_sq_ne_zero y
  field_simp; ring

/-- The scaling mode $Z_0$ lies in the kernel of the linearized Liouville operator:
$L_0 Z_0 = 0$. -/
theorem liouvilleLinearOp_kaufmannScullyKernelZero (y : ℝ × ℝ) :
    liouvilleLinearOp kaufmannScullyKernelZero y = 0 := by
  have hswap : kaufmannScullyKernelZero = fun p ↦ kaufmannScullyKernelZero (p.2, p.1) := by
    funext p; simp only [kaufmannScullyKernelZero_apply]; ring_nf
  have hzz : partialZ (partialZ kaufmannScullyKernelZero) y =
      (12 * y.2 ^ 2 - 4 * y.1 ^ 2 - 4) / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 3 := by
    conv_lhs => rw [hswap]
    have h1 : partialZ (partialZ (fun p ↦ kaufmannScullyKernelZero (p.2, p.1))) y =
        partialRho (partialRho kaufmannScullyKernelZero) (y.2, y.1) := rfl
    rw [h1, partialRho_partialRho_kernelZero]; ring_nf
  rw [liouvilleLinearOp_apply, planarLaplacian_def, partialRho_partialRho_kernelZero, hzz,
    kaufmannScullyVorticity_apply, kaufmannScullyKernelZero_apply]
  have hne := one_add_sq_add_sq_ne_zero y
  field_simp; ring

private lemma partialZ_kernelOne (y : ℝ × ℝ) :
    partialZ kaufmannScullyKernelOne y =
      8 * y.1 * y.2 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
  rw [partialZ_def,
    show (fun z ↦ kaufmannScullyKernelOne (y.1, z)) =
      fun z ↦ -4 * y.1 / (1 + y.1 ^ 2 + z ^ 2) from rfl,
    ((hasDerivAt_const y.2 (-4 * y.1)).fun_div
      (hasDerivAt_z_denom y) (one_add_sq_add_sq_ne_zero y)).deriv]; ring

private lemma partialRho_partialRho_kernelOne (y : ℝ × ℝ) :
    partialRho (partialRho kaufmannScullyKernelOne) y =
      8 * y.1 * (3 - y.1 ^ 2 + 3 * y.2 ^ 2) / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 3 := by
  have heq : (fun r ↦ partialRho kaufmannScullyKernelOne (r, y.2)) =
      fun r ↦ 4 * (r ^ 2 - y.2 ^ 2 - 1) / (1 + r ^ 2 + y.2 ^ 2) ^ 2 :=
    funext fun r ↦ by
      rw [kaufmannScullyKernelOne_eq_partialRho]; exact partialRho_partialRho_kaufmannScullyStream _
  rw [partialRho_def, heq]
  have hnum : HasDerivAt (fun r : ℝ ↦ 4 * (r ^ 2 - y.2 ^ 2 - 1)) (8 * y.1) y.1 := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * y.1) y.1 := by simpa using hasDerivAt_pow 2 y.1
    convert (((hsq.sub_const (y.2 ^ 2)).sub_const 1).const_mul 4) using 1; ring
  have hden : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2 + y.2 ^ 2) ^ 2)
      (4 * y.1 * (1 + y.1 ^ 2 + y.2 ^ 2)) y.1 := by
    convert (hasDerivAt_rho_denom y).pow 2 using 1; ring
  rw [(hnum.fun_div hden (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero y))).deriv]
  have hne := one_add_sq_add_sq_ne_zero y
  field_simp; ring

private lemma partialZ_partialZ_kernelOne (y : ℝ × ℝ) :
    partialZ (partialZ kaufmannScullyKernelOne) y =
      8 * y.1 * (1 + y.1 ^ 2 - 3 * y.2 ^ 2) / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 3 := by
  have heq : (fun z ↦ partialZ kaufmannScullyKernelOne (y.1, z)) =
      fun z ↦ 8 * y.1 * z / (1 + y.1 ^ 2 + z ^ 2) ^ 2 :=
    funext fun z ↦ partialZ_kernelOne (y.1, z)
  rw [partialZ_def, heq]
  have hnum : HasDerivAt (fun z : ℝ ↦ 8 * y.1 * z) (8 * y.1) y.2 := by
    simpa using (hasDerivAt_id y.2).const_mul (8 * y.1)
  have hden : HasDerivAt (fun z : ℝ ↦ (1 + y.1 ^ 2 + z ^ 2) ^ 2)
      (4 * y.2 * (1 + y.1 ^ 2 + y.2 ^ 2)) y.2 := by
    convert (hasDerivAt_z_denom y).pow 2 using 1; ring
  rw [(hnum.fun_div hden (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero y))).deriv]
  have hne := one_add_sq_add_sq_ne_zero y
  field_simp; ring

/-- The first translation mode $Z_1 = \partial_1 \Gamma_0$ lies in the kernel of $L_0$:
$L_0 Z_1 = 0$. -/
theorem liouvilleLinearOp_kaufmannScullyKernelOne (y : ℝ × ℝ) :
    liouvilleLinearOp kaufmannScullyKernelOne y = 0 := by
  rw [liouvilleLinearOp_apply, planarLaplacian_def, partialRho_partialRho_kernelOne,
    partialZ_partialZ_kernelOne, kaufmannScullyVorticity_apply, kaufmannScullyKernelOne_apply]
  have hne := one_add_sq_add_sq_ne_zero y
  field_simp; ring

/-- The second translation mode $Z_2 = \partial_2 \Gamma_0$ lies in the kernel of $L_0$:
$L_0 Z_2 = 0$. -/
theorem liouvilleLinearOp_kaufmannScullyKernelTwo (y : ℝ × ℝ) :
    liouvilleLinearOp kaufmannScullyKernelTwo y = 0 := by
  have hswap : kaufmannScullyKernelTwo = fun p ↦ kaufmannScullyKernelOne (p.2, p.1) := by
    funext p; simp only [kaufmannScullyKernelTwo_apply, kaufmannScullyKernelOne_apply]; ring_nf
  rw [liouvilleLinearOp_apply, hswap, planarLaplacian_swap, ← kaufmannScullyVorticity_swap]
  exact liouvilleLinearOp_kaufmannScullyKernelOne (y.2, y.1)

/-- Every linear combination $c_0 Z_0 + c_1 Z_1 + c_2 Z_2$ lies in the kernel of $L_0$. -/
theorem liouvilleLinearOp_kernelLinearComb (c₀ c₁ c₂ : ℝ) (y : ℝ × ℝ) :
    liouvilleLinearOp
      (c₀ • kaufmannScullyKernelZero + c₁ • kaufmannScullyKernelOne +
        c₂ • kaufmannScullyKernelTwo) y = 0 := by
  have h0 : ContDiffAt ℝ 2 (c₀ • kaufmannScullyKernelZero) y :=
    ((contDiff_kaufmannScullyKernelZero.of_le (by simp)).const_smul c₀).contDiffAt
  have h1 : ContDiffAt ℝ 2 (c₁ • kaufmannScullyKernelOne) y :=
    ((contDiff_kaufmannScullyKernelOne.of_le (by simp)).const_smul c₁).contDiffAt
  have h2 : ContDiffAt ℝ 2 (c₂ • kaufmannScullyKernelTwo) y :=
    ((contDiff_kaufmannScullyKernelTwo.of_le (by simp)).const_smul c₂).contDiffAt
  have h01 : ContDiffAt ℝ 2 (c₀ • kaufmannScullyKernelZero + c₁ • kaufmannScullyKernelOne) y :=
    h0.add h1
  rw [liouvilleLinearOp_add h01 h2, liouvilleLinearOp_add h0 h1,
    liouvilleLinearOp_smul, liouvilleLinearOp_smul, liouvilleLinearOp_smul,
    liouvilleLinearOp_kaufmannScullyKernelZero, liouvilleLinearOp_kaufmannScullyKernelOne,
    liouvilleLinearOp_kaufmannScullyKernelTwo]; ring

/-! ### 6. Explicit point-evaluation witnesses and linear independence -/

theorem kaufmannScullyVorticity_zero : kaufmannScullyVorticity 0 = 8 := by
  norm_num [kaufmannScullyVorticity_apply]

theorem kaufmannScullyVorticity_one_zero : kaufmannScullyVorticity (1, 0) = 2 := by
  norm_num [kaufmannScullyVorticity_apply]

theorem kaufmannScullyStream_zero : kaufmannScullyStream 0 = Real.log 8 := by
  rw [kaufmannScullyStream_apply, kaufmannScullyVorticity_zero]

theorem kaufmannScullyStream_one_zero : kaufmannScullyStream (1, 0) = Real.log 2 := by
  rw [kaufmannScullyStream_apply, kaufmannScullyVorticity_one_zero]

theorem kaufmannScullyKernelZero_zero : kaufmannScullyKernelZero 0 = 1 := by
  norm_num [kaufmannScullyKernelZero_apply]

theorem kaufmannScullyKernelZero_one_zero : kaufmannScullyKernelZero (1, 0) = 0 := by
  norm_num [kaufmannScullyKernelZero_apply]

theorem kaufmannScullyKernelOne_zero : kaufmannScullyKernelOne 0 = 0 := by
  norm_num [kaufmannScullyKernelOne_apply]

theorem kaufmannScullyKernelOne_one_zero : kaufmannScullyKernelOne (1, 0) = -2 := by
  norm_num [kaufmannScullyKernelOne_apply]

theorem kaufmannScullyKernelTwo_zero : kaufmannScullyKernelTwo 0 = 0 := by
  norm_num [kaufmannScullyKernelTwo_apply]

theorem kaufmannScullyKernelTwo_one_zero : kaufmannScullyKernelTwo (1, 0) = 0 := by
  norm_num [kaufmannScullyKernelTwo_apply]

theorem kaufmannScullyKernelTwo_zero_one : kaufmannScullyKernelTwo (0, 1) = -2 := by
  norm_num [kaufmannScullyKernelTwo_apply]

/-- The three explicit kernel modes $Z_0, Z_1, Z_2$ are linearly independent over $\mathbb{R}$. -/
theorem kaufmannScullyKernels_linear_indep {c₀ c₁ c₂ : ℝ}
    (h : ∀ y : ℝ × ℝ,
      c₀ * kaufmannScullyKernelZero y + c₁ * kaufmannScullyKernelOne y +
        c₂ * kaufmannScullyKernelTwo y = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h0 := h 0; have h1 := h (1, 0); have h2 := h (0, 1)
  norm_num [kaufmannScullyKernelZero_apply, kaufmannScullyKernelOne_apply,
    kaufmannScullyKernelTwo_apply] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

end VortexRing

end

end
