/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# One-Dimensional Smooth Mollifiers and Friedrichs Commutator Estimates

This module develops 1D symmetric smooth mollifiers `mollify1D ε f` and Friedrichs commutators
`friedrichsComm1D ε b w = b * mollify1D ε w - mollify1D ε (b * w)` on `ℝ` with Lebesgue measure,
providing the uniform and `L²` commutator convergence needed for 1D transport and energy estimates
under standard Lean axioms.

## Main declarations

* `CamassaHolm.mollifyBaseBump`, `CamassaHolm.mollifyKernel1D`, `CamassaHolm.mollify1D`:
  canonical symmetric `C^∞` mollifier kernel at scale `ε > 0` and spatial mollification.
* `CamassaHolm.mollifyKernel1D_nonneg`, `CamassaHolm.mollifyKernel1D_neg`,
  `CamassaHolm.mollifyKernel1D_eq_zero_of_le_abs`, `CamassaHolm.mollifyKernel1D_integral`,
  `CamassaHolm.mollifyKernel1D_integral_deriv`, `CamassaHolm.mollifyKernel1D_integral_mul_deriv`,
  `CamassaHolm.mollifyKernel1D_integral_abs_mul_abs_deriv`: kernel normalization and moments.
* `CamassaHolm.mollify1D_contDiff`, `CamassaHolm.mollify1D_hasDerivAt`,
  `CamassaHolm.mollify1D_hasDerivAt_of_hasDerivAt`, `CamassaHolm.mollify1D_hasDerivWithinAt_time`:
  smoothness and commutation with spatial and temporal derivatives.
* `CamassaHolm.mollify1D_memLp`, `CamassaHolm.mollify1D_integral_sq_le`,
  `CamassaHolm.mollify1D_integral_mul_comm`, `CamassaHolm.mollify1D_tendsto_integral_sq_sub`:
  `L²` contraction, symmetry, and `L²` convergence.
* `CamassaHolm.uniformContinuousOn_of_continuousOn_of_decay`,
  `CamassaHolm.mollify1D_tendsto_uniform_on_Icc`: uniform continuity from spatial decay and
  uniform mollifier approximation on `[0, T₀] × ℝ`.
* `CamassaHolm.friedrichsComm1D`, `CamassaHolm.friedrichsComm1D_abs_le`,
  `CamassaHolm.friedrichsComm1D_integral_sq_le`, `CamassaHolm.friedrichsComm1D_hasDerivAt`,
  `CamassaHolm.friedrichsComm1D_abs_deriv_le`,
  `CamassaHolm.friedrichsComm1D_deriv_tendsto_uniform_on_Icc`,
  `CamassaHolm.friedrichsComm1D_tendsto_integral_sq_deriv`: Friedrichs commutator bounds and
  uniform/`L²` convergence of spatial commutator derivatives.
-/

public section

noncomputable section

namespace CamassaHolm

open Filter Function MeasureTheory Metric Set
open scoped Convolution ENNReal Topology

section Kernel

/-- Canonical unit smooth bump on `ℝ` with inner radius `1 / 2` and outer radius `1`. -/
def mollifyBaseBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Inner radius of `CamassaHolm.mollifyBaseBump`. -/
@[simp] theorem mollifyBaseBump_rIn : mollifyBaseBump.rIn = 1 / 2 := by rw [mollifyBaseBump]

/-- Outer radius of `CamassaHolm.mollifyBaseBump`. -/
@[simp] theorem mollifyBaseBump_rOut : mollifyBaseBump.rOut = 1 := by rw [mollifyBaseBump]

private def mollifyBump {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

private lemma mollifyBump_apply {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    mollifyBump hε x = mollifyBaseBump (x / ε) := by
  simp only [ContDiffBump.apply, sub_zero, smul_eq_mul]
  have h1 : (mollifyBump hε).rOut / (mollifyBump hε).rIn =
      mollifyBaseBump.rOut / mollifyBaseBump.rIn := by
    simp only [mollifyBump, mollifyBaseBump_rIn, mollifyBaseBump_rOut]; field_simp
  have h2 : (mollifyBump hε).rIn⁻¹ * x = mollifyBaseBump.rIn⁻¹ * (x / ε) := by
    simp only [mollifyBump, mollifyBaseBump_rIn]; field_simp
  rw [h1, h2]

/-- Rescaled symmetric smooth mollifier kernel `mollifyKernel1D ε x` on `ℝ`, normalized to have
integral `1` and support in `(-ε, ε)` for `ε > 0`, and identically `0` for `ε ≤ 0`. -/
def mollifyKernel1D (ε x : ℝ) : ℝ :=
  if 0 < ε then ε⁻¹ * mollifyBaseBump.normed volume (x / ε) else 0

/-- Definitional unfolding of `CamassaHolm.mollifyKernel1D`. -/
theorem mollifyKernel1D_def (ε x : ℝ) :
    mollifyKernel1D ε x =
      if 0 < ε then ε⁻¹ * mollifyBaseBump.normed volume (x / ε) else 0 := by
  rw [mollifyKernel1D]

private lemma mollifyKernel1D_eq_normed_bump {ε : ℝ} (hε : 0 < ε) :
    mollifyKernel1D ε = (mollifyBump hε).normed volume := by
  have hint : ∫ t : ℝ, mollifyBump hε t = ε * ∫ s : ℝ, mollifyBaseBump s := by
    rw [show (fun t : ℝ ↦ mollifyBump hε t) = fun t : ℝ ↦ mollifyBaseBump (t / ε) from
      funext (mollifyBump_apply hε), Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε]
  ext x
  rw [mollifyKernel1D_def, ite_eq_left_iff.mpr (fun hn ↦ (hn hε).elim), ContDiffBump.normed_def,
    ContDiffBump.normed_def, mollifyBump_apply hε, hint]
  field_simp

/-- Evaluation of `mollifyKernel1D` for nonpositive scale `ε ≤ 0`. -/
@[simp] theorem mollifyKernel1D_nonpos {ε : ℝ} (hε : ε ≤ 0) (x : ℝ) :
    mollifyKernel1D ε x = 0 := by
  rw [mollifyKernel1D_def, ite_eq_right_iff.mpr (fun hp ↦ (not_lt.mpr hε hp).elim)]

/-- Nonnegativity of `mollifyKernel1D`. -/
theorem mollifyKernel1D_nonneg (ε x : ℝ) : 0 ≤ mollifyKernel1D ε x := by
  by_cases hε : 0 < ε
  · rw [mollifyKernel1D_eq_normed_bump hε]; exact (mollifyBump hε).nonneg_normed x
  · rw [mollifyKernel1D_nonpos (not_lt.mp hε)]

/-- Evenness of `mollifyKernel1D` in the spatial variable. -/
theorem mollifyKernel1D_neg (ε x : ℝ) : mollifyKernel1D ε (-x) = mollifyKernel1D ε x := by
  by_cases hε : 0 < ε
  · rw [mollifyKernel1D_eq_normed_bump hε]; exact (mollifyBump hε).normed_neg x
  · simp [mollifyKernel1D_nonpos (not_lt.mp hε)]

/-- Scaling identity `mollifyKernel1D ε x = ε⁻¹ * mollifyKernel1D 1 (x / ε)` for `ε > 0`. -/
theorem mollifyKernel1D_rescale {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    mollifyKernel1D ε x = ε⁻¹ * mollifyKernel1D 1 (x / ε) := by simp [mollifyKernel1D_def, hε]

/-- Compact support vanishing: `mollifyKernel1D ε x = 0` whenever `0 ≤ ε` and `ε ≤ |x|`. -/
theorem mollifyKernel1D_eq_zero_of_le_abs {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) (hx : ε ≤ |x|) :
    mollifyKernel1D ε x = 0 := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact mollifyKernel1D_nonpos le_rfl x
  · rw [mollifyKernel1D_eq_normed_bump hε_pos, ContDiffBump.normed_def,
      (mollifyBump hε_pos).zero_of_le_dist (by simpa [mollifyBump, Real.dist_eq] using hx),
      zero_div]

/-- Infinitely smooth regularity of `mollifyKernel1D ε`. -/
theorem mollifyKernel1D_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel1D ε) := by
  by_cases hε : 0 < ε
  · rw [mollifyKernel1D_eq_normed_bump hε]; exact (mollifyBump hε).contDiff_normed
  · rw [show mollifyKernel1D ε = 0 from funext fun x ↦ mollifyKernel1D_nonpos (not_lt.mp hε) x]
    exact contDiff_const

/-- Compact support of `mollifyKernel1D ε`. -/
theorem mollifyKernel1D_hasCompactSupport (ε : ℝ) : HasCompactSupport (mollifyKernel1D ε) := by
  by_cases hε : 0 < ε
  · rw [mollifyKernel1D_eq_normed_bump hε]; exact (mollifyBump hε).hasCompactSupport_normed
  · rw [show mollifyKernel1D ε = 0 from funext fun x ↦ mollifyKernel1D_nonpos (not_lt.mp hε) x]
    exact HasCompactSupport.zero

private lemma deriv_mollifyKernel1D_eq_zero_of_lt_abs {ε z : ℝ} (hε : 0 ≤ ε) (hz : ε < |z|) :
    deriv (mollifyKernel1D ε) z = 0 :=
  HasDerivAt.deriv <| (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz] with y hy
    exact mollifyKernel1D_eq_zero_of_le_abs hε y (le_of_lt hy)

/-- Integrability of `mollifyKernel1D ε` on `ℝ`. -/
theorem mollifyKernel1D_integrable (ε : ℝ) : Integrable (mollifyKernel1D ε) :=
  (mollifyKernel1D_contDiff ε).continuous.integrable_of_hasCompactSupport
    (mollifyKernel1D_hasCompactSupport ε)

/-- Unit mass normalization `∫ z, mollifyKernel1D ε z = 1` for `ε > 0`. -/
theorem mollifyKernel1D_integral {ε : ℝ} (hε : 0 < ε) : ∫ z : ℝ, mollifyKernel1D ε z = 1 := by
  rw [mollifyKernel1D_eq_normed_bump hε]; exact (mollifyBump hε).integral_normed

/-- Zero integral of the spatial derivative of `mollifyKernel1D ε`. -/
theorem mollifyKernel1D_integral_deriv (ε : ℝ) : ∫ z : ℝ, deriv (mollifyKernel1D ε) z = 0 := by
  have hcd := (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  have hcs := (mollifyKernel1D_hasCompactSupport ε).deriv
  simpa using MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun _ ↦ (1 : ℝ)) (u' := fun _ ↦ (0 : ℝ))
    (v := mollifyKernel1D ε) (v' := deriv (mollifyKernel1D ε))
    (fun z _ ↦ hasDerivAt_const z (1 : ℝ))
    (fun z _ ↦ ((mollifyKernel1D_contDiff ε).differentiable (by simp)).differentiableAt.hasDerivAt)
    (by simpa only [Pi.mul_def, one_mul] using
      hcd.integrable_of_hasCompactSupport (μ := volume) hcs)
    ((integrable_zero ℝ ℝ volume).congr (Eventually.of_forall fun _ ↦ (zero_mul _).symm))
    (by simpa only [Pi.mul_def, one_mul] using mollifyKernel1D_integrable ε)

/-- First derivative moment identity `∫ z, z * deriv (mollifyKernel1D ε) z = -1` for `ε > 0`. -/
theorem mollifyKernel1D_integral_mul_deriv {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ, z * deriv (mollifyKernel1D ε) z = -1 := by
  have hcd := (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  have hcs := (mollifyKernel1D_hasCompactSupport ε).deriv
  simpa [mollifyKernel1D_integral hε] using
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := mollifyKernel1D ε)
      (v' := deriv (mollifyKernel1D ε)) (fun z _ ↦ hasDerivAt_id z)
      (fun z _ ↦
        ((mollifyKernel1D_contDiff ε).differentiable (by simp)).differentiableAt.hasDerivAt)
      ((continuous_id.mul hcd).integrable_of_hasCompactSupport (μ := volume) hcs.mul_left)
      (by simpa only [Pi.mul_def, one_mul] using mollifyKernel1D_integrable ε)
      ((continuous_id.mul (mollifyKernel1D_contDiff ε).continuous).integrable_of_hasCompactSupport
        (μ := volume) (mollifyKernel1D_hasCompactSupport ε).mul_left)

/-- Integrability of `|z| * |deriv (mollifyKernel1D ε) z|`. -/
theorem mollifyKernel1D_integrable_abs_mul_abs_deriv (ε : ℝ) :
    Integrable (fun z : ℝ ↦ |z| * |deriv (mollifyKernel1D ε) z|) :=
  (continuous_abs.mul ((mollifyKernel1D_contDiff ε).continuous_deriv (by simp)).abs)
    |>.integrable_of_hasCompactSupport (mollifyKernel1D_hasCompactSupport ε).deriv.norm.mul_left

/-- Scale invariance of the `L¹` first derivative moment of `mollifyKernel1D`. -/
theorem mollifyKernel1D_integral_abs_mul_abs_deriv {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ, |z| * |deriv (mollifyKernel1D ε) z| =
      ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u| := by
  have hresc : ∀ z : ℝ,
      deriv (mollifyKernel1D ε) z = ε⁻¹ * (deriv (mollifyKernel1D 1) (z / ε) * (1 / ε)) :=
    fun z ↦ by
      have hd1 := ((mollifyKernel1D_contDiff 1).differentiable (by simp))
        |>.differentiableAt (x := z / ε) |>.hasDerivAt
      rw [show mollifyKernel1D ε = fun t ↦ ε⁻¹ * mollifyKernel1D 1 (t / ε) from
        funext (mollifyKernel1D_rescale hε)]
      exact ((hd1.comp z ((hasDerivAt_id z).div_const ε)).const_mul ε⁻¹).deriv
  let g : ℝ → ℝ := fun u ↦ |u| * |deriv (mollifyKernel1D 1) u|
  have h_eq : (fun z : ℝ ↦ |z| * |deriv (mollifyKernel1D ε) z|) =
      fun z : ℝ ↦ ε⁻¹ * g (z / ε) := by
    ext z; simp only [g, hresc z, one_div, abs_mul, abs_div, abs_inv, abs_of_pos hε]; field_simp
  rw [h_eq, integral_const_mul]
  change ε⁻¹ * ∫ z : ℝ, g (z / ε) = ∫ u : ℝ, g u
  rw [Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε, ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul]

end Kernel

section Mollify1D

/-- Spatial 1D mollification `mollify1D ε f x = ∫ y, mollifyKernel1D ε (x - y) * f y`. -/
def mollify1D (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, mollifyKernel1D ε (x - y) * f y

/-- Unapplied definitional unfolding of `CamassaHolm.mollify1D`. -/
theorem mollify1D_def (ε : ℝ) (f : ℝ → ℝ) :
    mollify1D ε f = fun x ↦ ∫ y : ℝ, mollifyKernel1D ε (x - y) * f y := by ext x; rw [mollify1D]

/-- Pointwise evaluation formula for `CamassaHolm.mollify1D`. -/
@[simp] theorem mollify1D_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mollify1D ε f x = ∫ y : ℝ, mollifyKernel1D ε (x - y) * f y := by rw [mollify1D]

private lemma mollify1D_eq_convolution (ε : ℝ) (f : ℝ → ℝ) :
    mollify1D ε f = mollifyKernel1D ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  ext x; rw [mollify1D_apply, MeasureTheory.convolution_eq_swap]; rfl

private lemma mollify1D_eq_normed_convolution {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    mollify1D ε f =
      (mollifyBump hε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  rw [mollify1D_eq_convolution, mollifyKernel1D_eq_normed_bump hε]

/-- Shift-variable formula `mollify1D ε f x = ∫ z, mollifyKernel1D ε z * f (x - z)`. -/
theorem mollify1D_eq_integral_sub (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mollify1D ε f x = ∫ z : ℝ, mollifyKernel1D ε z * f (x - z) := by
  rw [mollify1D_eq_convolution, convolution_def]; rfl

/-- Evaluation of `mollify1D` for nonpositive scale `ε ≤ 0`. -/
theorem mollify1D_nonpos {ε : ℝ} (hε : ε ≤ 0) (f : ℝ → ℝ) (x : ℝ) :
    mollify1D ε f x = 0 := by simp [mollify1D_apply, mollifyKernel1D_nonpos hε]

private lemma integrable_kernel_mul {k g : ℝ → ℝ} (hk : Continuous k)
    (hcs : HasCompactSupport k) (hg : LocallyIntegrable g volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ k (x - y) * g y) :=
  ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    (measurableEmbedding_subLeft x) (g := fun y ↦ k (x - y) * g y)).mp <| by
    simpa only [Function.comp_def, sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      using (hcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hg x).integrable

private lemma integrable_kernel_mul_sub {k g : ℝ → ℝ} (hk : Continuous k)
    (hcs : HasCompactSupport k) (hg : LocallyIntegrable g volume) (x : ℝ) :
    Integrable (fun z : ℝ ↦ k z * g (x - z)) :=
  (hcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hg x).integrable

/-- Additivity of `mollify1D` for locally integrable functions. -/
theorem mollify1D_add {ε : ℝ} {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : ℝ) :
    mollify1D ε (fun y ↦ f y + g y) x = mollify1D ε f x + mollify1D ε g x := by
  simp only [mollify1D_apply, mul_add]
  exact integral_add
    (integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hf x)
    (integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hg x)

/-- Linearity of `mollify1D` under subtraction for locally integrable functions. -/
theorem mollify1D_sub {ε : ℝ} {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : ℝ) :
    mollify1D ε (fun y ↦ f y - g y) x = mollify1D ε f x - mollify1D ε g x := by
  simp only [mollify1D_apply, mul_sub]
  exact integral_sub
    (integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hf x)
    (integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hg x)

/-- Scalar homogeneity of `mollify1D`. -/
theorem mollify1D_smul (ε c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mollify1D ε (fun y ↦ c * f y) x = c * mollify1D ε f x := by
  simp only [mollify1D_apply, ← integral_const_mul]; congr 1; ext y; ring

/-- Negation invariance of `mollify1D`. -/
theorem mollify1D_neg (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mollify1D ε (fun y ↦ -f y) x = -mollify1D ε f x := by
  simp only [mollify1D_apply, mul_neg, integral_neg]

/-- Mollification preserves constants for `ε > 0`. -/
theorem mollify1D_const {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    mollify1D ε (fun _ ↦ c) x = c := by
  rw [mollify1D_eq_integral_sub]; simp [integral_mul_const, mollifyKernel1D_integral hε]

/-- Monotonicity of `mollify1D` for locally integrable functions. -/
theorem mollify1D_mono {ε : ℝ} {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfg : ∀ y, f y ≤ g y) (x : ℝ) :
    mollify1D ε f x ≤ mollify1D ε g x :=
  integral_mono
    (integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hf x)
    (integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hg x)
    fun y ↦ mul_le_mul_of_nonneg_left (hfg y) (mollifyKernel1D_nonneg ε (x - y))

/-- Uniform `L^∞` bound: `|mollify1D ε f x| ≤ M` whenever `|f y| ≤ M` everywhere. -/
theorem mollify1D_abs_le {ε M : ℝ} {f : ℝ → ℝ} (hfM : ∀ y, |f y| ≤ M) (x : ℝ) :
    |mollify1D ε f x| ≤ M := by
  by_cases hε : 0 < ε
  · rw [mollify1D_eq_normed_convolution hε]
    simpa [Real.norm_eq_abs] using (mollifyBump hε).norm_normed_convolution_le (μ := volume)
      (g := f) (fun y ↦ by simpa [Real.norm_eq_abs] using hfM y) x
  · rw [mollify1D_nonpos (not_lt.mp hε), abs_zero]; exact (abs_nonneg (f 0)).trans (hfM 0)

/-- Infinitely smooth regularity of `mollify1D ε f` for locally integrable `f`. -/
theorem mollify1D_contDiff {ε : ℝ} {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify1D ε f) := by
  rw [mollify1D_eq_convolution]
  exact (mollifyKernel1D_hasCompactSupport ε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifyKernel1D_contDiff ε) hf

/-- Spatial differentiation under the integral sign for `mollify1D ε f`. -/
theorem mollify1D_hasDerivAt (ε : ℝ) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x : ℝ) :
    HasDerivAt (mollify1D ε f) (∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * f y) x := by
  rw [mollify1D_eq_convolution]
  have hd := (mollifyKernel1D_hasCompactSupport ε).hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((mollifyKernel1D_contDiff ε).of_le (by simp)) hf x
  rwa [MeasureTheory.convolution_eq_swap] at hd

/-- Commutation of `mollify1D` with spatial differentiation for differentiable `f` with locally
integrable derivative `f'`. -/
theorem mollify1D_hasDerivAt_of_hasDerivAt {ε : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : LocallyIntegrable f' volume) (x : ℝ) :
    HasDerivAt (mollify1D ε f) (mollify1D ε f' x) x := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  let v : ℝ → ℝ := fun y ↦ mollifyKernel1D ε (x - y)
  let v' : ℝ → ℝ := fun y ↦ -deriv (mollifyKernel1D ε) (x - y)
  have hv_cs := (mollifyKernel1D_hasCompactSupport ε).comp_homeomorph (Homeomorph.subLeft x)
  have hv'_cs := ((mollifyKernel1D_hasCompactSupport ε).deriv.comp_homeomorph
    (Homeomorph.subLeft x)).neg
  have hv_deriv : ∀ y, HasDerivAt v (v' y) y := fun y ↦
    ((((mollifyKernel1D_contDiff ε).differentiable (by simp)).differentiableAt
      (x := x - y)).hasDerivAt.comp y
      ((hasDerivAt_const y x).fun_sub (hasDerivAt_id y))).congr_deriv (by simp [v'])
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := v) (v' := v') (fun y _ ↦ hf y) (fun y _ ↦ hv_deriv y)
    ((hf_cont.mul ((((mollifyKernel1D_contDiff ε).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).neg)).integrable_of_hasCompactSupport
      (μ := volume) hv'_cs.mul_left)
    ((integrable_kernel_mul (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hf' x).congr
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply, v]; ring))
    ((hf_cont.mul ((mollifyKernel1D_contDiff ε).continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (μ := volume) hv_cs.mul_left)
  refine (mollify1D_hasDerivAt ε (hf_cont.locallyIntegrable (μ := volume)) x).congr_deriv ?_
  rw [show (∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * f y) = -∫ y : ℝ, f y * v' y from by
    rw [← integral_neg]; congr 1; ext y; simp only [v']; ring, hibp, neg_neg, mollify1D_apply]
  exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)

private lemma mollify1D_eq_setIntegral_Icc {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (x : ℝ) :
    mollify1D ε f x = ∫ y in Icc (x - ε) (x + ε), mollifyKernel1D ε (x - y) * f y := by
  rw [mollify1D_apply]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  have habs : ε ≤ |x - y| := by
    rcases hy with h | h
    · linarith [le_abs_self (x - y)]
    · rw [abs_sub_comm]; linarith [le_abs_self (y - x)]
  rw [mollifyKernel1D_eq_zero_of_le_abs hε.le _ habs, zero_mul]

private lemma continuousOn_mollify1D_of_continuousOn {T₀ : ℝ} (ε : ℝ) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T₀ ×ˢ univ)) (x : ℝ) :
    ContinuousOn (fun τ ↦ mollify1D ε (g τ) x) (Icc 0 T₀) := by
  by_cases hε : 0 < ε
  · have hg_sub : ContinuousOn (Function.uncurry g) (Icc 0 T₀ ×ˢ Icc (x - ε) (x + ε)) :=
      hg.mono (prod_mono_right (subset_univ _))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_sub
    have hρ_cont : Continuous (fun y ↦ mollifyKernel1D ε (x - y)) :=
      (mollifyKernel1D_contDiff ε).continuous.comp (continuous_const.sub continuous_id)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (x - ε) (x + ε)) hρ_cont.continuousOn
    refine (ContinuousOn.congr ?_ fun τ _ ↦ mollify1D_eq_setIntegral_Icc hε (g τ) x)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨τ₀, _⟩ ↦
      continuousAt_of_dominated (μ := volume.restrict (Icc (x - ε) (x + ε)))
        (bound := fun _ ↦ max C 0 * max M 0) ?_ ?_ (integrableOn_const (hs := by simp)) ?_
    · exact Eventually.of_forall fun ⟨τ, hτ⟩ ↦
        (hρ_cont.mul (hg.comp_continuous (Continuous.prodMk_right τ) fun y ↦
          ⟨hτ, mem_univ y⟩)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · refine Eventually.of_forall fun ⟨τ, hτ⟩ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hC y hy).trans (le_max_left _ _))
        ((hM (τ, y) ⟨hτ, hy⟩).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
      exact continuousAt_const.mul (hg.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun τ ↦ ⟨τ.2, mem_univ y⟩).continuousAt
  · rw [show (fun τ ↦ mollify1D ε (g τ) x) = fun _ ↦ 0 from
      funext fun τ ↦ mollify1D_nonpos (not_lt.mp hε) (g τ) x]
    exact continuousOn_const

/-- Commutation of `mollify1D` with time differentiation on `[0, T₀]`. -/
theorem mollify1D_hasDerivWithinAt_time {T₀ ε : ℝ} {u ut : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T₀ ×ˢ univ))
    (hut : ContinuousOn (Function.uncurry ut) (Icc 0 T₀ ×ˢ univ))
    (hderiv : ∀ x, ∀ t ∈ Icc 0 T₀, HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Icc 0 T₀) t) :
    ∀ x, ∀ t ∈ Icc 0 T₀,
      HasDerivWithinAt (fun τ ↦ mollify1D ε (u τ) x) (mollify1D ε (ut t) x) (Icc 0 T₀) t := by
  intro x t ht
  by_cases hε : 0 < ε
  · have hut_cont := continuousOn_mollify1D_of_continuousOn ε hut x
    have hut_int : IntervalIntegrable (fun τ ↦ mollify1D ε (ut τ) x) volume 0 t :=
      (hut_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hftc : ∀ s ∈ Icc 0 T₀,
        mollify1D ε (u s) x - mollify1D ε (u 0) x = ∫ τ in (0 : ℝ)..s, mollify1D ε (ut τ) x := by
      intro s hs
      have hu_sub : ∀ y : ℝ, u s y - u 0 y = ∫ τ in (0 : ℝ)..s, ut τ y := fun y ↦ by
        have hcont_y : ContinuousOn (fun τ ↦ u τ y) (Icc 0 s) :=
          (hu.mono (prod_mono_left (Icc_subset_Icc_right hs.2)) :
            ContinuousOn (Function.uncurry u) (Icc 0 s ×ˢ univ)).comp
            (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, mem_univ y⟩
        have hut_y : IntervalIntegrable (fun τ ↦ ut τ y) volume 0 s :=
          ((hut.mono (prod_mono_left (Icc_subset_Icc_right hs.2)) :
            ContinuousOn (Function.uncurry ut) (Icc 0 s ×ˢ univ)).comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun τ hτ ↦ ⟨hτ, mem_univ y⟩).intervalIntegrable_of_Icc hs.1
        have hder_y : ∀ τ ∈ Ioo (min 0 s) (max 0 s),
            HasDerivWithinAt (fun r ↦ u r y) (ut τ y) (Ioi τ) τ := fun τ hτ ↦ by
          rw [min_eq_left hs.1, max_eq_right hs.1] at hτ
          exact ((hderiv y τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).hasDerivAt
            (Icc_mem_nhds hτ.1 (hτ.2.trans_le hs.2))).hasDerivWithinAt
        exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (by rwa [uIcc_of_le hs.1]) hder_y hut_y).symm
      have hus : LocallyIntegrable (u s) volume := (hu.comp_continuous (Continuous.prodMk_right s)
        fun y ↦ ⟨hs, mem_univ y⟩).locallyIntegrable
      have hu0 : LocallyIntegrable (u 0) volume := (hu.comp_continuous (Continuous.prodMk_right 0)
        fun y ↦ ⟨⟨le_rfl, hs.1.trans hs.2⟩, mem_univ y⟩).locallyIntegrable
      have hprod_cont : ContinuousOn
          (Function.uncurry fun y τ ↦ mollifyKernel1D ε (x - y) * ut τ y)
          (Icc (x - ε) (x + ε) ×ˢ Icc 0 s) :=
        (((mollifyKernel1D_contDiff ε).continuous.comp
          (continuous_const.sub continuous_fst)).continuousOn).mul
          (hut.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦
            ⟨⟨hp.2.1, hp.2.2.trans hs.2⟩, mem_univ p.1⟩)
      have hint_prod : Integrable (Function.uncurry fun y τ ↦ mollifyKernel1D ε (x - y) * ut τ y)
          ((volume.restrict (Icc (x - ε) (x + ε))).prod (volume.restrict (Icc 0 s))) := by
        rw [Measure.prod_restrict]
        exact hprod_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hlhs : mollify1D ε (u s) x - mollify1D ε (u 0) x =
          ∫ y in Icc (x - ε) (x + ε), ∫ τ in Icc 0 s, mollifyKernel1D ε (x - y) * ut τ y := by
        rw [← mollify1D_sub hus hu0 x, mollify1D_eq_setIntegral_Icc hε]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
        rw [hu_sub y, intervalIntegral.integral_of_le hs.1,
          Measure.restrict_congr_set Ioc_ae_eq_Icc, integral_const_mul]
      rw [hlhs, MeasureTheory.integral_integral_swap hint_prod,
        intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦
        (mollify1D_eq_setIntegral_Icc hε (ut τ) x).symm
    have _ : Fact (t ∈ Icc 0 T₀) := ⟨ht⟩
    have hd_int : HasDerivWithinAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, mollify1D ε (ut r) x)
        (mollify1D ε (ut t) x) (Icc 0 T₀) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hut_int
        (hut_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hut_cont.continuousWithinAt ht)
    have h_eqOn : Set.EqOn (fun τ ↦ mollify1D ε (u τ) x)
        (fun τ ↦ mollify1D ε (u 0) x + ∫ r in (0 : ℝ)..τ, mollify1D ε (ut r) x) (Icc 0 T₀) :=
      fun s hs ↦ by linarith [hftc s hs]
    exact (hd_int.const_add (mollify1D ε (u 0) x)).congr h_eqOn (h_eqOn ht)
  · rw [show (fun τ ↦ mollify1D ε (u τ) x) = fun _ ↦ 0 from
      funext fun τ ↦ mollify1D_nonpos (not_lt.mp hε) (u τ) x, mollify1D_nonpos (not_lt.mp hε)]
    exact hasDerivWithinAt_const t (Icc 0 T₀) 0

end Mollify1D

section MollifyL2AndUniform

private lemma memLp_two_sq_eq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun x : ℝ ↦ (f x) ^ 2) ∧
      (eLpNorm f 2 volume).toReal ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  have hint : Integrable (fun x : ℝ ↦ (f x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  refine ⟨hint, ?_⟩
  have hlin : eLpNorm f 2 volume ^ 2 = ENNReal.ofReal (∫ x : ℝ, (f x) ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
      ← ENNReal.rpow_mul]
    norm_num
    exact (lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]).trans
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [← ENNReal.toReal_pow, hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma integral_sq_le_of_abs_le_conv {F k g : ℝ → ℝ}
    (hFm : AEStronglyMeasurable F volume) (hk0 : ∀ z, 0 ≤ k z) (hkc : Continuous k)
    (hkcs : HasCompactSupport k) (hg : MemLp g 2 volume)
    (hpt_abs : ∀ x : ℝ, |F x| ≤ ∫ z : ℝ, k z * ‖g (x - z)‖) :
    Integrable (fun x : ℝ ↦ (F x) ^ 2) ∧
      ∫ x : ℝ, (F x) ^ 2 ≤ (∫ z : ℝ, k z) ^ 2 * ∫ x : ℝ, (g x) ^ 2 := by
  let K : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (k z)
  let G : ℝ → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ
  have hg2 := (memLp_two_sq_eq hg).1
  have hpt : ∀ x : ℝ, ENNReal.ofReal (F x ^ 2) ≤ (K ⋆ₗ[volume] G) x ^ 2 := fun x ↦ by
    rw [← sq_abs (F x), ENNReal.ofReal_pow (abs_nonneg _) 2]
    refine pow_le_pow_left' ((ENNReal.ofReal_le_ofReal (hpt_abs x)).trans ?_) 2
    rw [lconvolution_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_kernel_mul_sub hkc hkcs (hg.norm.locallyIntegrable (by norm_num)) x)
      (Eventually.of_forall fun z ↦ mul_nonneg (hk0 z) (norm_nonneg _))]
    refine lintegral_mono fun z ↦ ?_
    dsimp only [K, G]
    rw [ENNReal.ofReal_mul (hk0 z), show -z + x = x - z by ring, Real.eNorm_eq_ofReal_abs,
      Real.norm_eq_abs]
  have hlin : ∫⁻ x : ℝ, ENNReal.ofReal (F x ^ 2) ≤
      ENNReal.ofReal ((∫ z : ℝ, k z) ^ 2 * ∫ x : ℝ, (g x) ^ 2) := by
    have hk_en := (ofReal_integral_eq_lintegral_ofReal
      (hkc.integrable_of_hasCompactSupport (μ := volume) hkcs) (Eventually.of_forall hk0)).symm
    have hg_en : ∫⁻ x : ℝ, G x ^ 2 = ENNReal.ofReal (∫ x : ℝ, (g x) ^ 2) :=
      (lintegral_congr fun x ↦ by
        simp only [G, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
          sq_abs]).trans
        (ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    calc ∫⁻ x : ℝ, ENNReal.ofReal (F x ^ 2)
        ≤ ∫⁻ x : ℝ, (K ⋆ₗ[volume] G) x ^ 2 := lintegral_mono hpt
      _ ≤ (∫⁻ z : ℝ, K z) ^ 2 * ∫⁻ x : ℝ, G x ^ 2 :=
          MeasureTheory.lintegral_lconvolution_sq_le hkc.aemeasurable.ennreal_ofReal
            hg.aestronglyMeasurable.eNorm
      _ = ENNReal.ofReal ((∫ z : ℝ, k z) ^ 2 * ∫ x : ℝ, (g x) ^ 2) := by
          rw [hk_en, hg_en, ← ENNReal.ofReal_pow (integral_nonneg hk0) 2,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hi : Integrable (fun x : ℝ ↦ (F x) ^ 2) :=
    ⟨hFm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin

/-- `mollify1D ε` preserves `MemLp _ 2 volume`. -/
theorem mollify1D_memLp {ε : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mollify1D ε f) 2 volume := by
  by_cases hε : 0 < ε
  · rw [mollify1D_eq_normed_convolution hε]
    exact (TauCeti.eLpNorm_normed_convolution_le (mu := volume) (by simp)
      (mollifyBump hε) hf).trans_lt hf.eLpNorm_lt_top
  · rw [show mollify1D ε f = 0 from funext fun x ↦ mollify1D_nonpos (not_lt.mp hε) f x]
    exact MemLp.zero

/-- `L²` contraction bound `∫ x, (mollify1D ε f x) ^ 2 ≤ ∫ x, (f x) ^ 2`. -/
theorem mollify1D_integral_sq_le {ε : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun x : ℝ ↦ (mollify1D ε f x) ^ 2) ∧
      ∫ x : ℝ, (mollify1D ε f x) ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 := by
  have hm := mollify1D_memLp (ε := ε) hf
  refine ⟨(memLp_two_sq_eq hm).1, ?_⟩
  rw [← (memLp_two_sq_eq hm).2, ← (memLp_two_sq_eq hf).2]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ?_) 2
  by_cases hε : 0 < ε
  · rw [mollify1D_eq_normed_convolution hε]
    exact TauCeti.eLpNorm_normed_convolution_le (mu := volume) (by simp) (mollifyBump hε) hf
  · rw [show mollify1D ε f = 0 from funext fun x ↦ mollify1D_nonpos (not_lt.mp hε) f x]; simp

/-- `L²` symmetry of `mollify1D ε`: `∫ x, g x * mollify1D ε f x = ∫ x, mollify1D ε g x * f x`. -/
theorem mollify1D_integral_mul_comm (ε : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : ℝ, g x * mollify1D ε f x = ∫ x : ℝ, mollify1D ε g x * f x := by
  by_cases hε : 0 < ε
  · have hf2 := (memLp_two_sq_eq hf).1
    have hg2 := (memLp_two_sq_eq hg).1
    have hm_ker : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ mollifyKernel1D ε (p.1 - p.2))
        (volume.prod volume) :=
      ((mollifyKernel1D_contDiff ε).continuous.comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hint_g2 : Integrable (fun p : ℝ × ℝ ↦ mollifyKernel1D ε (p.1 - p.2) * (g p.1) ^ 2)
        (volume.prod volume) :=
      (integrable_prod_iff (hm_ker.mul hg2.aestronglyMeasurable.comp_fst)).mpr
        ⟨Eventually.of_forall fun x ↦
          ((mollifyKernel1D_integrable ε).comp_sub_left x).mul_const ((g x) ^ 2),
         hg2.norm.congr (Eventually.of_forall fun x ↦ by
           dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]
           calc (g x) ^ 2
               = (∫ y : ℝ, mollifyKernel1D ε (x - y)) * (g x) ^ 2 := by
                 rw [integral_sub_left_eq_self, mollifyKernel1D_integral hε, one_mul]
             _ = ∫ y : ℝ, ‖mollifyKernel1D ε (x - y) * (g x) ^ 2‖ := by
                 rw [← integral_mul_const]
                 exact integral_congr_ae (ae_of_all _ fun y ↦
                   (Real.norm_of_nonneg
                     (mul_nonneg (mollifyKernel1D_nonneg ε _) (sq_nonneg _))).symm))⟩
    have hint_f2 : Integrable (fun p : ℝ × ℝ ↦ mollifyKernel1D ε (p.1 - p.2) * (f p.2) ^ 2)
        (volume.prod volume) :=
      (integrable_prod_iff' (hm_ker.mul hf2.aestronglyMeasurable.comp_snd)).mpr
        ⟨Eventually.of_forall fun y ↦
          ((mollifyKernel1D_integrable ε).comp_sub_right y).mul_const ((f y) ^ 2),
         hf2.norm.congr (Eventually.of_forall fun y ↦ by
           dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]
           calc (f y) ^ 2
               = (∫ x : ℝ, mollifyKernel1D ε (x - y)) * (f y) ^ 2 := by
                 rw [integral_sub_right_eq_self, mollifyKernel1D_integral hε, one_mul]
             _ = ∫ x : ℝ, ‖mollifyKernel1D ε (x - y) * (f y) ^ 2‖ := by
                 rw [← integral_mul_const]
                 exact integral_congr_ae (ae_of_all _ fun x ↦
                   (Real.norm_of_nonneg
                     (mul_nonneg (mollifyKernel1D_nonneg ε _) (sq_nonneg _))).symm))⟩
    have hint_fg : Integrable (fun p : ℝ × ℝ ↦ g p.1 * (mollifyKernel1D ε (p.1 - p.2) * f p.2))
        (volume.prod volume) :=
      (hint_g2.add hint_f2).mono'
        (hg.aestronglyMeasurable.comp_fst.mul (hm_ker.mul hf.aestronglyMeasurable.comp_snd))
        (Eventually.of_forall fun p ↦ by
          have hρ0 := mollifyKernel1D_nonneg ε (p.1 - p.2)
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρ0]
          nlinarith [sq_nonneg (|g p.1| - |f p.2|), sq_abs (g p.1), sq_abs (f p.2)])
    calc ∫ x : ℝ, g x * mollify1D ε f x
        = ∫ x : ℝ, ∫ y : ℝ, g x * (mollifyKernel1D ε (x - y) * f y) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [mollify1D_apply, integral_const_mul])
      _ = ∫ y : ℝ, ∫ x : ℝ, g x * (mollifyKernel1D ε (x - y) * f y) :=
          MeasureTheory.integral_integral_swap hint_fg
      _ = ∫ y : ℝ, mollify1D ε g y * f y :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [mollify1D_apply, ← integral_mul_const]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [show x - y = -(y - x) by ring, mollifyKernel1D_neg]; ring))
  · simp_rw [mollify1D_nonpos (not_lt.mp hε), mul_zero, zero_mul]

/-- `L²` convergence `∫ x, (mollify1D ε f x - f x) ^ 2 → 0` as `ε → 0⁺` for `f ∈ L²(ℝ)`. -/
theorem mollify1D_tendsto_integral_sq_sub {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (mollify1D ε f x - f x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let φ : ℝ → ContDiffBump (0 : ℝ) :=
    fun ε ↦ if hε : 0 < ε then mollifyBump hε else mollifyBaseBump
  have hφ : Tendsto (fun ε : ℝ ↦ (φ ε).rOut) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); simp [φ, hε, mollifyBump]
  have htend := TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) (by simp) hφ hf
  have htend_sq : Tendsto (fun ε : ℝ ↦ (eLpNorm ((φ ε).normed volume ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) 2 volume).toReal ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend).pow 2
  refine htend_sq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hconv : (φ ε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f =
      mollify1D ε f - f := by
    ext x; dsimp only [Pi.sub_apply, φ]
    split_ifs
    rw [← mollify1D_eq_normed_convolution hε]
  rw [hconv, (memLp_two_sq_eq ((mollify1D_memLp hf).sub hf)).2]; rfl

/-- Uniform continuity on `Icc 0 T₀ ×ˢ univ` from continuity and uniform spatial decay at `±∞`. -/
theorem uniformContinuousOn_of_continuousOn_of_decay {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T₀ ×ˢ univ))
    (hdec : ∀ δ > 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, R ≤ |x| → |f t x| < δ) :
    UniformContinuousOn (Function.uncurry f) (Icc 0 T₀ ×ˢ univ) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hdec (ε / 4) (by positivity)
  let R : ℝ := max R₀ 0
  have hK_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hf.mono (prod_mono_right (subset_univ _)) : ContinuousOn (Function.uncurry f)
      (Icc 0 T₀ ×ˢ Icc (-(R + 1)) (R + 1)))
  obtain ⟨δ₀, hδ₀, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hK_unif ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun ⟨t₁, x₁⟩ hp ⟨t₂, x₂⟩ hq hpq ↦ ?_⟩
  have hxd : |x₁ - x₂| < 1 := by
    have h1 : dist x₁ x₂ ≤ dist (t₁, x₁) (t₂, x₂) := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [← Real.dist_eq]
    exact (h1.trans_lt hpq).trans_le (min_le_right _ _)
  by_cases hp_in : |x₁| ≤ R + 1
  · by_cases hq_in : |x₂| ≤ R + 1
    · exact hδ_unif (t₁, x₁) ⟨hp.1, abs_le.mp hp_in⟩ (t₂, x₂) ⟨hq.1, abs_le.mp hq_in⟩
        (hpq.trans_le (min_le_left _ _))
    · have hp_out : R ≤ |x₁| := by
        linarith [abs_sub_abs_le_abs_sub x₂ x₁, abs_sub_comm x₁ x₂, not_le.mp hq_in]
      have hp_s := hR₀ t₁ hp.1 x₁ ((le_max_left R₀ 0).trans hp_out)
      have hq_s := hR₀ t₂ hq.1 x₂ ((le_max_left R₀ 0).trans (by linarith [not_le.mp hq_in]))
      rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair, abs_lt]
      exact ⟨by linarith [abs_lt.mp hp_s, abs_lt.mp hq_s],
        by linarith [abs_lt.mp hp_s, abs_lt.mp hq_s]⟩
  · have hq_out : R ≤ |x₂| := by linarith [abs_sub_abs_le_abs_sub x₁ x₂, not_le.mp hp_in]
    have hp_s := hR₀ t₁ hp.1 x₁ ((le_max_left R₀ 0).trans (by linarith [not_le.mp hp_in]))
    have hq_s := hR₀ t₂ hq.1 x₂ ((le_max_left R₀ 0).trans hq_out)
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair, abs_lt]
    exact ⟨by linarith [abs_lt.mp hp_s, abs_lt.mp hq_s],
      by linarith [abs_lt.mp hp_s, abs_lt.mp hq_s]⟩

/-- Uniform convergence `mollify1D ε (f t) x → f t x` on `Icc 0 T₀ ×ˢ univ` when `f` is
uniformly continuous on `Icc 0 T₀ ×ˢ univ`. -/
theorem mollify1D_tendsto_uniform_on_Icc {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : UniformContinuousOn (Function.uncurry f) (Icc 0 T₀ ×ˢ univ)) :
    ∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |mollify1D ε (f t) x - f t x| < η := by
  intro η hη
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 hf (η / 2) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hδ), self_mem_nhdsWithin]
    with ε (hεδ : ε < δ) (hε : 0 < ε) t ht x
  have hcont_t : Continuous (f t) :=
    hf.continuousOn.comp_continuous (Continuous.prodMk_right t) fun y ↦ ⟨ht, mem_univ y⟩
  rw [mollify1D_eq_normed_convolution hε]
  have hdist := (mollifyBump hε).dist_normed_convolution_le (μ := volume) (x₀ := x)
    (ε := η / 2) hcont_t.aestronglyMeasurable fun y hy ↦ ?_
  · rw [Real.dist_eq] at hdist; exact hdist.trans_lt (half_lt_self hη)
  · have hyx : dist y x < δ := (mem_ball.mp hy).trans (by simpa [mollifyBump] using hεδ)
    exact (hfδ (t, y) ⟨ht, mem_univ y⟩ (t, x) ⟨ht, mem_univ x⟩
      (by simpa [Prod.dist_eq] using hyx)).le

end MollifyL2AndUniform

section FriedrichsCommutator

/-- 1D Friedrichs commutator `b x * mollify1D ε w x - mollify1D ε (fun y ↦ b y * w y) x`. -/
def friedrichsComm1D (ε : ℝ) (b w : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * mollify1D ε w x - mollify1D ε (fun y ↦ b y * w y) x

/-- Unapplied definitional unfolding of `CamassaHolm.friedrichsComm1D`. -/
theorem friedrichsComm1D_def (ε : ℝ) (b w : ℝ → ℝ) :
    friedrichsComm1D ε b w =
      fun x ↦ b x * mollify1D ε w x - mollify1D ε (fun y ↦ b y * w y) x := by
  ext x; rw [friedrichsComm1D]

/-- Pointwise evaluation formula for `CamassaHolm.friedrichsComm1D`. -/
@[simp] theorem friedrichsComm1D_apply (ε : ℝ) (b w : ℝ → ℝ) (x : ℝ) :
    friedrichsComm1D ε b w x = b x * mollify1D ε w x - mollify1D ε (fun y ↦ b y * w y) x := by
  rw [friedrichsComm1D]

/-- Evaluation of `friedrichsComm1D` for nonpositive scale `ε ≤ 0`. -/
theorem friedrichsComm1D_nonpos {ε : ℝ} (hε : ε ≤ 0) (b w : ℝ → ℝ) (x : ℝ) :
    friedrichsComm1D ε b w x = 0 := by
  rw [friedrichsComm1D_apply, mollify1D_nonpos hε, mollify1D_nonpos hε, mul_zero, sub_zero]

/-- Integral representation of `friedrichsComm1D` against the difference `b x - b y`. -/
theorem friedrichsComm1D_eq_integral {ε : ℝ} {b w : ℝ → ℝ}
    (hb : Continuous b) (hw : LocallyIntegrable w volume) (x : ℝ) :
    friedrichsComm1D ε b w x = ∫ y : ℝ, mollifyKernel1D ε (x - y) * ((b x - b y) * w y) := by
  have hk := (mollifyKernel1D_contDiff ε).continuous
  have hcs := mollifyKernel1D_hasCompactSupport ε
  rw [friedrichsComm1D_apply, mollify1D_apply, mollify1D_apply, ← integral_const_mul,
    ← integral_sub ((integrable_kernel_mul hk hcs hw x).const_mul (b x))
      (integrable_kernel_mul hk hcs (hw.continuous_mul hb) x)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)

/-- Shift-variable integral representation of `friedrichsComm1D`. -/
theorem friedrichsComm1D_eq_integral_sub {ε : ℝ} {b w : ℝ → ℝ}
    (hb : Continuous b) (hw : LocallyIntegrable w volume) (x : ℝ) :
    friedrichsComm1D ε b w x =
      ∫ z : ℝ, mollifyKernel1D ε z * ((b x - b (x - z)) * w (x - z)) := by
  rw [friedrichsComm1D_eq_integral hb hw x, ← integral_sub_left_eq_self
    (fun z : ℝ ↦ mollifyKernel1D ε z * ((b x - b (x - z)) * w (x - z))) volume x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel])

private lemma continuous_of_abs_sub_le {L : ℝ} {b : ℝ → ℝ}
    (hbl : ∀ x y : ℝ, |b x - b y| ≤ L * |x - y|) : Continuous b := by
  have hL0 : 0 ≤ L := by simpa using (abs_nonneg (b 0 - b 1)).trans (hbl 0 1)
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦
    ⟨δ / (L + 1), by positivity, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |b y - b x₀| ≤ (L + 1) * |y - x₀| :=
        (hbl y x₀).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = δ := by field_simp

private lemma abs_integral_kernel_le {ε B : ℝ} {k f : ℝ → ℝ} (hk : Continuous k)
    (hcs : HasCompactSupport k) (hk0 : ∀ z, ε < |z| → k z = 0)
    (hf : Integrable (fun z ↦ k z * f z)) (hB : ∀ z, |z| ≤ ε → |f z| ≤ B) :
    |∫ z : ℝ, k z * f z| ≤ B * ∫ z : ℝ, |k z| := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hf.norm
    ((hk.abs.integrable_of_hasCompactSupport hcs.norm).const_mul B) fun z ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul]
  by_cases hz : |z| ≤ ε
  · calc |k z| * |f z| ≤ |k z| * B := mul_le_mul_of_nonneg_left (hB z hz) (abs_nonneg _)
      _ = B * |k z| := mul_comm _ _
  · rw [hk0 z (not_le.mp hz), abs_zero, zero_mul, mul_zero]

/-- Uniform pointwise Friedrichs commutator estimate `|friedrichsComm1D ε b w x| ≤ L * M * ε`. -/
theorem friedrichsComm1D_abs_le {ε L M : ℝ} {b w : ℝ → ℝ} (hε : 0 ≤ ε)
    (hbl : ∀ x y : ℝ, |b x - b y| ≤ L * |x - y|) (hw : AEStronglyMeasurable w volume)
    (hwM : ∀ y : ℝ, |w y| ≤ M) (x : ℝ) :
    |friedrichsComm1D ε b w x| ≤ L * M * ε := by
  have hL0 : 0 ≤ L := by simpa using (abs_nonneg (b 0 - b 1)).trans (hbl 0 1)
  have hM0 : 0 ≤ M := (abs_nonneg (w 0)).trans (hwM 0)
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · have hbc := continuous_of_abs_sub_le hbl
    have hwl : LocallyIntegrable w volume := locallyIntegrable_iff.mpr fun _ hk ↦
      IntegrableOn.of_bound hk.measure_lt_top (hw.mono_measure Measure.restrict_le_self) M
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hwM y)
    rw [friedrichsComm1D_eq_integral_sub hbc hwl x]
    have hbd := abs_integral_kernel_le (B := L * M * ε) (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε)
      (fun z hz ↦ mollifyKernel1D_eq_zero_of_le_abs hε_pos.le z hz.le)
      ((integrable_kernel_mul_sub (mollifyKernel1D_contDiff ε).continuous
        (mollifyKernel1D_hasCompactSupport ε)
        (hwl.continuous_mul (continuous_const.sub hbc)) x).congr (Eventually.of_forall fun _ ↦ rfl))
      fun z hz ↦ by
        rw [abs_mul]
        calc |b x - b (x - z)| * |w (x - z)|
            ≤ (L * |z|) * M := mul_le_mul (by simpa [sub_sub_cancel] using hbl x (x - z))
                (hwM (x - z)) (abs_nonneg _) (mul_nonneg hL0 (abs_nonneg _))
          _ ≤ (L * ε) * M := by gcongr
          _ = L * M * ε := by ring
    rwa [integral_congr_ae (ae_of_all _ fun z ↦ abs_of_nonneg (mollifyKernel1D_nonneg ε z)),
      mollifyKernel1D_integral hε_pos, mul_one] at hbd

/-- `L²` Friedrichs commutator estimate `∫ x, (friedrichsComm1D ε b w x)^2 ≤ (L * ε)^2 * ∫ w^2`. -/
theorem friedrichsComm1D_integral_sq_le {ε L : ℝ} {b w : ℝ → ℝ} (hε : 0 ≤ ε)
    (hbl : ∀ x y : ℝ, |b x - b y| ≤ L * |x - y|) (hw : MemLp w 2 volume) :
    Integrable (fun x : ℝ ↦ (friedrichsComm1D ε b w x) ^ 2) ∧
      ∫ x : ℝ, (friedrichsComm1D ε b w x) ^ 2 ≤ (L * ε) ^ 2 * ∫ y : ℝ, (w y) ^ 2 := by
  have hL0 : 0 ≤ L := by simpa using (abs_nonneg (b 0 - b 1)).trans (hbl 0 1)
  have hbc := continuous_of_abs_sub_le hbl
  have hwl : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have hm_c : AEStronglyMeasurable (friedrichsComm1D ε b w) volume := by
    rw [friedrichsComm1D_def ε b w]
    exact (hbc.aestronglyMeasurable.mul
      (mollify1D_contDiff (ε := ε) hwl).continuous.aestronglyMeasurable).sub
      (mollify1D_contDiff (ε := ε) (hwl.continuous_mul hbc)).continuous.aestronglyMeasurable
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [show friedrichsComm1D 0 b w = 0 from funext fun x ↦ friedrichsComm1D_nonpos le_rfl b w x]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, zero_mul]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  · have hcs_k : HasCompactSupport (fun z ↦ L * ε * mollifyKernel1D ε z) :=
      (mollifyKernel1D_hasCompactSupport ε).mul_left
    obtain ⟨hi, hle⟩ := integral_sq_le_of_abs_le_conv hm_c
      (fun z ↦ mul_nonneg (mul_nonneg hL0 hε_pos.le) (mollifyKernel1D_nonneg ε z))
      ((mollifyKernel1D_contDiff ε).continuous.const_mul (L * ε)) hcs_k hw fun x ↦ by
        rw [friedrichsComm1D_eq_integral_sub hbc hwl x, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (integral_mono
          ((integrable_kernel_mul_sub (mollifyKernel1D_contDiff ε).continuous
            (mollifyKernel1D_hasCompactSupport ε)
            (hwl.continuous_mul (continuous_const.sub hbc)) x).norm)
          (integrable_kernel_mul_sub ((mollifyKernel1D_contDiff ε).continuous.const_mul (L * ε))
            hcs_k (hw.norm.locallyIntegrable (by norm_num)) x) fun z ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mollifyKernel1D_nonneg ε z)]
        by_cases hz : |z| < ε
        · have hb_bd : |b x - b (x - z)| ≤ L * ε :=
            (show |b x - b (x - z)| ≤ L * |z| by simpa [sub_sub_cancel] using hbl x (x - z)).trans
              (mul_le_mul_of_nonneg_left hz.le hL0)
          calc mollifyKernel1D ε z * (|b x - b (x - z)| * |w (x - z)|)
              ≤ mollifyKernel1D ε z * ((L * ε) * |w (x - z)|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hb_bd (abs_nonneg _))
                  (mollifyKernel1D_nonneg ε z)
            _ = (L * ε * mollifyKernel1D ε z) * |w (x - z)| := by ring
        · rw [mollifyKernel1D_eq_zero_of_le_abs hε_pos.le z (not_lt.mp hz), zero_mul, mul_zero,
            zero_mul]
    rw [integral_const_mul, mollifyKernel1D_integral hε_pos, mul_one] at hle
    exact ⟨hi, hle⟩

/-- Spatial derivative of `friedrichsComm1D ε b w` when `b` is differentiable. -/
theorem friedrichsComm1D_hasDerivAt {ε : ℝ} {b bx w : ℝ → ℝ}
    (hb : ∀ x, HasDerivAt b (bx x) x) (hw : LocallyIntegrable w volume) (x : ℝ) :
    HasDerivAt (friedrichsComm1D ε b w)
      (bx x * mollify1D ε w x + ∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * (b x - b y) * w y)
      x := by
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun y ↦ (hb y).continuousAt
  have hd_sub : HasDerivAt (friedrichsComm1D ε b w)
      ((bx x * mollify1D ε w x + b x * ∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * w y) -
        ∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * (b y * w y)) x := by
    rw [friedrichsComm1D_def ε b w]
    exact ((hb x).mul (mollify1D_hasDerivAt ε hw x)).fun_sub
      (mollify1D_hasDerivAt ε (hw.continuous_mul hbc) x)
  have hcd := (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  have hcs := (mollifyKernel1D_hasCompactSupport ε).deriv
  refine hd_sub.congr_deriv ?_
  rw [add_sub_assoc, ← integral_const_mul,
    ← integral_sub ((integrable_kernel_mul hcd hcs hw x).const_mul (b x))
      (integrable_kernel_mul hcd hcs (hw.continuous_mul hbc) x)]
  exact congrArg (bx x * mollify1D ε w x + ·)
    (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring))

private lemma abs_sub_sub_mul_le_of_hasDerivAt {b bx : ℝ → ℝ} (hb : ∀ y, HasDerivAt b (bx y) y)
    {x z ε δb : ℝ} (hz : |z| ≤ ε) (hbx : ∀ y : ℝ, |x - y| ≤ ε → |bx x - bx y| ≤ δb) :
    |b x - b (x - z) - bx x * z| ≤ δb * |z| := by
  let g : ℝ → ℝ := fun y ↦ b y - bx x * y
  have hd_id : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id
  have hmvt := (convex_closedBall x ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun y ↦ bx y - bx x)
    (fun y _ ↦ (((hb y).fun_sub ((hd_id y).const_mul (bx x))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hbx y (by simpa [mem_closedBall, Real.dist_eq, abs_sub_comm] using hy))
    (mem_closedBall_self ((abs_nonneg z).trans hz))
    (by rw [mem_closedBall, Real.dist_eq, show x - z - x = -z by ring, abs_neg]; exact hz)
  have h1 : ‖g (x - z) - g x‖ = |b x - b (x - z) - bx x * z| := by
    rw [Real.norm_eq_abs, abs_sub_comm]; congr 1; simp only [g]; ring
  have h2 : ‖(x - z) - x‖ = |z| := by rw [Real.norm_eq_abs, show x - z - x = -z by ring, abs_neg]
  simpa only [h1, h2] using hmvt

private lemma friedrichsComm1D_deriv_decomp {ε : ℝ} (hε : 0 < ε) {b bx w : ℝ → ℝ}
    (hb : ∀ y, HasDerivAt b (bx y) y) (hw : LocallyIntegrable w volume) (x : ℝ) :
    deriv (friedrichsComm1D ε b w) x = bx x * (mollify1D ε w x - w x) +
      bx x * (∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * (w (x - z) - w x)) +
      ∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z) := by
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun y ↦ (hb y).continuousAt
  rw [(friedrichsComm1D_hasDerivAt hb hw x).deriv]
  have hcd := (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  have hcs := (mollifyKernel1D_hasCompactSupport ε).deriv
  have hswap : ∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * (b x - b y) * w y =
      ∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z)) * w (x - z) := by
    rw [← integral_sub_left_eq_self
      (fun z ↦ deriv (mollifyKernel1D ε) z * (b x - b (x - z)) * w (x - z)) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel])
  have hi_zw : Integrable (fun z : ℝ ↦ z * deriv (mollifyKernel1D ε) z * w (x - z)) :=
    integrable_kernel_mul_sub (continuous_id.mul hcd) hcs.mul_left hw x
  have hi_zc : Integrable (fun z : ℝ ↦ z * deriv (mollifyKernel1D ε) z * w x) :=
    ((continuous_id.mul hcd).integrable_of_hasCompactSupport hcs.mul_left).mul_const (w x)
  have hloc : LocallyIntegrable (fun y ↦ (b x - b y - bx x * (x - y)) * w y) volume :=
    hw.continuous_mul ((continuous_const.sub hbc).sub
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hi_rem : Integrable
      (fun z : ℝ ↦ deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z)) :=
    (integrable_kernel_mul_sub hcd hcs hloc x).congr
      (Eventually.of_forall fun z ↦ by dsimp only; simp only [sub_sub_cancel]; ring)
  have hsplit_2 : ∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * (w (x - z) - w x) =
      (∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * w (x - z)) + w x := by
    rw [show (fun z : ℝ ↦ z * deriv (mollifyKernel1D ε) z * (w (x - z) - w x)) =
      fun z ↦ z * deriv (mollifyKernel1D ε) z * w (x - z) -
        z * deriv (mollifyKernel1D ε) z * w x from funext fun z ↦ by ring,
      integral_sub hi_zw hi_zc, integral_mul_const, mollifyKernel1D_integral_mul_deriv hε]
    ring
  have hsplit_3 : ∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z)) * w (x - z) =
      bx x * (∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * w (x - z)) +
        ∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z) := by
    rw [← integral_const_mul, ← integral_add (hi_zw.const_mul (bx x)) hi_rem]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
  rw [hswap, hsplit_3, hsplit_2]; ring

/-- Quantitative pointwise bound on `|deriv (friedrichsComm1D ε b w) x|` in terms of the local
oscillations of `bx` and `w` on `[x - ε, x + ε]`. -/
theorem friedrichsComm1D_abs_deriv_le {ε B₁ M δb δw : ℝ} (hε : 0 < ε)
    {b bx w : ℝ → ℝ} (hb : ∀ y, HasDerivAt b (bx y) y) (hw : LocallyIntegrable w volume)
    {x : ℝ} (hbx_x : |bx x| ≤ B₁) (hw_bd : ∀ y, |w y| ≤ M)
    (hbx_osc : ∀ y, |x - y| ≤ ε → |bx x - bx y| ≤ δb)
    (hw_osc : ∀ y, |x - y| ≤ ε → |w x - w y| ≤ δw) :
    |deriv (friedrichsComm1D ε b w) x| ≤
      B₁ * δw * (1 + ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u|) +
        δb * M * ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u| := by
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans hbx_x
  have hδb : 0 ≤ δb := (abs_nonneg _).trans (hbx_osc x (by simpa using hε.le))
  have hmom := mollifyKernel1D_integral_abs_mul_abs_deriv hε
  have hcd := (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  have hcs := (mollifyKernel1D_hasCompactSupport ε).deriv
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun y ↦ (hb y).continuousAt
  have h1 : |bx x * (mollify1D ε w x - w x)| ≤ B₁ * δw := by
    have hiw := integrable_kernel_mul_sub (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε) hw x
    have hic := (mollifyKernel1D_integrable ε).mul_const (w x)
    have h1_eq : mollify1D ε w x - w x = ∫ z : ℝ, mollifyKernel1D ε z * (w (x - z) - w x) := by
      calc mollify1D ε w x - w x
          = (∫ z : ℝ, mollifyKernel1D ε z * w (x - z)) -
              ∫ z : ℝ, mollifyKernel1D ε z * w x := by
            rw [mollify1D_eq_integral_sub, integral_mul_const, mollifyKernel1D_integral hε, one_mul]
        _ = ∫ z : ℝ, mollifyKernel1D ε z * (w (x - z) - w x) := by
            rw [← integral_sub hiw hic]
            exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
    have hmw := abs_integral_kernel_le (B := δw) (k := mollifyKernel1D ε)
      (f := fun z ↦ w (x - z) - w x) (mollifyKernel1D_contDiff ε).continuous
      (mollifyKernel1D_hasCompactSupport ε)
      (fun z hz ↦ mollifyKernel1D_eq_zero_of_le_abs hε.le z hz.le)
      ((hiw.sub hic).congr (Eventually.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; ring))
      fun z hz ↦ by simpa [abs_sub_comm] using hw_osc (x - z) (by simpa using hz)
    rw [integral_congr_ae (ae_of_all _ fun z ↦ abs_of_nonneg (mollifyKernel1D_nonneg ε z)),
      mollifyKernel1D_integral hε, mul_one, ← h1_eq] at hmw
    rw [abs_mul]; exact mul_le_mul hbx_x hmw (abs_nonneg _) hB1
  have h2 : |bx x * ∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * (w (x - z) - w x)| ≤
      B₁ * (δw * ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u|) := by
    have hi1 := integrable_kernel_mul_sub (continuous_id.mul hcd) hcs.mul_left hw x
    have hi2 : Integrable (fun z : ℝ ↦ z * deriv (mollifyKernel1D ε) z * w x) :=
      ((continuous_id.mul hcd).integrable_of_hasCompactSupport hcs.mul_left).mul_const (w x)
    have hb2 := abs_integral_kernel_le (B := δw) (k := fun z ↦ z * deriv (mollifyKernel1D ε) z)
      (f := fun z ↦ w (x - z) - w x) (continuous_id.mul hcd) hcs.mul_left
      (fun z hz ↦ by simp [deriv_mollifyKernel1D_eq_zero_of_lt_abs hε.le hz])
      ((hi1.sub hi2).congr (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring))
      fun z hz ↦ by simpa [abs_sub_comm] using hw_osc (x - z) (by simpa using hz)
    simp_rw [abs_mul, hmom] at hb2
    rw [abs_mul]; exact mul_le_mul hbx_x hb2 (abs_nonneg _) hB1
  have h3 : |∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z)| ≤
      δb * M * ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u| := by
    have hloc : LocallyIntegrable (fun y ↦ (b x - b y - bx x * (x - y)) * w y) volume :=
      hw.continuous_mul ((continuous_const.sub hbc).sub
        (continuous_const.mul (continuous_const.sub continuous_id)))
    have hi_rem : Integrable
        (fun z : ℝ ↦ deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z)) :=
      (integrable_kernel_mul_sub hcd hcs hloc x).congr
        (Eventually.of_forall fun z ↦ by dsimp only; simp only [sub_sub_cancel]; ring)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hi_rem.norm
      ((mollifyKernel1D_integrable_abs_mul_abs_deriv ε).const_mul (δb * M)) fun z ↦ ?_).trans_eq
      (by rw [integral_const_mul, hmom]))
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hz : |z| ≤ ε
    · calc |deriv (mollifyKernel1D ε) z| * |b x - b (x - z) - bx x * z| * |w (x - z)|
          ≤ |deriv (mollifyKernel1D ε) z| * (δb * |z|) * M := by
            gcongr
            · exact abs_sub_sub_mul_le_of_hasDerivAt hb hz hbx_osc
            · exact hw_bd (x - z)
        _ = δb * M * (|z| * |deriv (mollifyKernel1D ε) z|) := by ring
    · rw [deriv_mollifyKernel1D_eq_zero_of_lt_abs hε.le (not_le.mp hz), abs_zero, zero_mul,
        zero_mul, mul_zero, mul_zero]
  rw [friedrichsComm1D_deriv_decomp hε hb hw x]
  set A₁ := bx x * (mollify1D ε w x - w x)
  set A₂ := bx x * ∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * (w (x - z) - w x)
  set A₃ := ∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z)
  linarith [abs_add_le (A₁ + A₂) A₃, abs_add_le A₁ A₂]

/-- Uniform convergence to `0` of `deriv (friedrichsComm1D ε (b t) (w t)) x` on `Icc 0 T₀ ×ˢ univ`
when `bx` and `w` are uniformly continuous and bounded on `Icc 0 T₀ ×ˢ univ`. -/
theorem friedrichsComm1D_deriv_tendsto_uniform_on_Icc {T₀ B₁ M : ℝ} {b bx w : ℝ → ℝ → ℝ}
    (hb : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (b t) (bx t x) x)
    (hbx_unif : UniformContinuousOn (Function.uncurry bx) (Icc 0 T₀ ×ˢ univ))
    (hw_unif : UniformContinuousOn (Function.uncurry w) (Icc 0 T₀ ×ˢ univ))
    (hbx_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |bx t x| ≤ B₁)
    (hw_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |w t x| ≤ M) :
    ∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 T₀, ∀ x : ℝ,
      |deriv (friedrichsComm1D ε (b t) (w t)) x| < η := by
  intro η hη
  let C₁ : ℝ := ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u|
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let denom : ℝ := max B₁ 0 * (1 + C₁) + max M 0 * C₁ + 1
  have hdenom : 0 < denom := by positivity
  let δ_val : ℝ := η / (2 * denom)
  obtain ⟨r₁, hr₁, hbx_r⟩ := Metric.uniformContinuousOn_iff.1 hbx_unif δ_val (by positivity)
  obtain ⟨r₂, hr₂, hw_r⟩ := Metric.uniformContinuousOn_iff.1 hw_unif δ_val (by positivity)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (lt_min hr₁ hr₂)), self_mem_nhdsWithin]
    with ε (hεr : ε < min r₁ r₂) (hε : 0 < ε) t ht x
  have hwt_cont : Continuous (w t) :=
    hw_unif.continuousOn.comp_continuous (Continuous.prodMk_right t) fun y ↦ ⟨ht, mem_univ y⟩
  have hbd := friedrichsComm1D_abs_deriv_le (B₁ := max B₁ 0) (M := max M 0)
    (δb := δ_val) (δw := δ_val) hε (hb t ht) (hwt_cont.locallyIntegrable (μ := volume))
    ((hbx_bdd t ht x).trans (le_max_left _ _)) (fun y ↦ (hw_bdd t ht y).trans (le_max_left _ _))
    (fun y hy ↦ (hbx_r (t, x) ⟨ht, mem_univ x⟩ (t, y) ⟨ht, mem_univ y⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using
        hy.trans_lt (hεr.trans_le (min_le_left _ _)))).le)
    (fun y hy ↦ (hw_r (t, x) ⟨ht, mem_univ x⟩ (t, y) ⟨ht, mem_univ y⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using
        hy.trans_lt (hεr.trans_le (min_le_right _ _)))).le)
  have hle : max B₁ 0 * δ_val * (1 + C₁) + δ_val * max M 0 * C₁ ≤ η / 2 := by
    rw [show max B₁ 0 * δ_val * (1 + C₁) + δ_val * max M 0 * C₁ =
      δ_val * (max B₁ 0 * (1 + C₁) + max M 0 * C₁) by ring,
      show δ_val = η / (2 * denom) from rfl, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hle1 : max B₁ 0 * (1 + C₁) + max M 0 * C₁ ≤ denom := by simp [denom]
    nlinarith
  exact hbd.trans_lt (hle.trans_lt (half_lt_self hη))

/-- `L²` convergence `∫ x, (deriv (friedrichsComm1D ε b w) x) ^ 2 → 0` as `ε → 0⁺` for
differentiable `b` with uniformly continuous bounded derivative and `w ∈ L²(ℝ)`. -/
theorem friedrichsComm1D_tendsto_integral_sq_deriv {B₁ : ℝ} {b bx w : ℝ → ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (bx x) x) (hbx_unif : UniformContinuous bx)
    (hbx_bdd : ∀ x : ℝ, |bx x| ≤ B₁) (hw : MemLp w 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (deriv (friedrichsComm1D ε b w) x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans (hbx_bdd 0)
  let C₁ : ℝ := ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u|
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let W2 : ℝ := ∫ x : ℝ, (w x) ^ 2
  have hW2 : 0 ≤ W2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro η hη
  have ht1 := mollify1D_tendsto_integral_sq_sub hw
  have htr := hw.tendsto_eLpNorm_comp_add_sub (by norm_num) (by simp)
  have htr_sq : Tendsto (fun z : ℝ ↦ (eLpNorm (fun x : ℝ ↦ w (x + z) - w x) 2 volume).toReal ^ 2)
      (𝓝 0) (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htr).pow 2
  let D : ℝ := 3 * (B₁ ^ 2 + B₁ ^ 2 * C₁ ^ 2 + C₁ ^ 2 * W2 + 1)
  have hD : 0 < D := by positivity
  obtain ⟨r₁, hr₁, hbx_r⟩ := Metric.uniformContinuous_iff.1 hbx_unif (Real.sqrt (η / (2 * D)))
    (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨r₂, hr₂, hw_tr⟩ := Metric.tendsto_nhds_nhds.1 htr_sq (η / (2 * D)) (by positivity)
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ x : ℝ, (mollify1D ε w x - w x) ^ 2 < η / (2 * D) :=
    (Metric.tendsto_nhds.1 ht1 (η / (2 * D)) (by positivity)).mono fun ε h ↦ by
      have h0 : 0 ≤ ∫ x : ℝ, (mollify1D ε w x - w x) ^ 2 :=
        integral_nonneg fun x ↦ sq_nonneg (mollify1D ε w x - w x)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0] at h
  filter_upwards [hev1, nhdsWithin_le_nhds (gt_mem_nhds (lt_min hr₁ hr₂)), self_mem_nhdsWithin]
    with ε hT1 (hεr : ε < min r₁ r₂) (hε : 0 < ε)
  have hwl : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  let ν : ℝ → ℝ := fun z ↦ |z * deriv (mollifyKernel1D ε) z|
  have hν0 : ∀ z, 0 ≤ ν z := fun _ ↦ abs_nonneg _
  have hν_int : ∫ z : ℝ, ν z = C₁ := by
    simpa [ν, abs_mul] using mollifyKernel1D_integral_abs_mul_abs_deriv hε
  have hν_cont : Continuous ν :=
    (continuous_id.mul ((mollifyKernel1D_contDiff ε).continuous_deriv (by simp))).abs
  have hν_cs : HasCompactSupport ν := (mollifyKernel1D_hasCompactSupport ε).deriv.mul_left.norm
  have hν_en : ∫⁻ z : ℝ, ENNReal.ofReal (ν z) = ENNReal.ofReal C₁ := by
    rw [← hν_int, ← ofReal_integral_eq_lintegral_ofReal
      (hν_cont.integrable_of_hasCompactSupport (μ := volume) hν_cs) (Eventually.of_forall hν0)]
  let T₁ : ℝ → ℝ := fun x ↦ bx x * (mollify1D ε w x - w x)
  let T₂ : ℝ → ℝ := fun x ↦ bx x * ∫ z : ℝ, z * deriv (mollifyKernel1D ε) z * (w (x - z) - w x)
  let T₃ : ℝ → ℝ := fun x ↦
    ∫ z : ℝ, deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z)
  have hdecomp : ∀ x : ℝ, deriv (friedrichsComm1D ε b w) x = T₁ x + T₂ x + T₃ x :=
    friedrichsComm1D_deriv_decomp hε hb hwl
  have hm_deriv : AEStronglyMeasurable (deriv (friedrichsComm1D ε b w)) volume := by
    have hbc : Continuous b := continuous_iff_continuousAt.mpr fun y ↦ (hb y).continuousAt
    have hb1 : ContDiff ℝ 1 b := contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hb x).differentiableAt, (funext fun x ↦ (hb x).deriv) ▸ hbx_unif.continuous⟩
    have hfc : ContDiff ℝ 1 (friedrichsComm1D ε b w) := by
      rw [friedrichsComm1D_def ε b w]
      exact (hb1.mul ((mollify1D_contDiff hwl).of_le (by simp))).sub
        ((mollify1D_contDiff (hwl.continuous_mul hbc)).of_le (by simp))
    exact (hfc.continuous_deriv le_rfl).aestronglyMeasurable
  have hdiff_m := (mollify1D_memLp (ε := ε) hw).sub hw
  have hm_T1 : MemLp T₁ 2 volume :=
    hdiff_m.of_le_mul (hbx_unif.continuous.aestronglyMeasurable.mul hdiff_m.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbx_bdd x) (abs_nonneg _))
  have hi_T1 := (memLp_two_sq_eq hm_T1).1
  have hT1_le : ∫ x : ℝ, (T₁ x) ^ 2 ≤ B₁ ^ 2 * (η / (2 * D)) :=
    (integral_mono hi_T1 ((memLp_two_sq_eq hdiff_m).1.const_mul (B₁ ^ 2)) fun x ↦ by
      dsimp only [T₁]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbx_bdd x) 2)
        (sq_nonneg _)).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hT1.le (sq_nonneg _)))
  have hm_T2 : AEStronglyMeasurable T₂ volume := by
    let k0 : ℝ → ℝ := fun z ↦ z * deriv (mollifyKernel1D ε) z
    have hk0c : Continuous k0 :=
      continuous_id.mul ((mollifyKernel1D_contDiff ε).continuous_deriv (by simp))
    have hk0cs : HasCompactSupport k0 := (mollifyKernel1D_hasCompactSupport ε).deriv.mul_left
    have h_eq : T₂ = fun x ↦ bx x * ((k0 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x + w x) := by
      ext x; dsimp only [T₂]
      rw [show (fun z : ℝ ↦ k0 z * (w (x - z) - w x)) =
          fun z ↦ k0 z * w (x - z) - k0 z * w x from funext fun z ↦ by ring,
        integral_sub (integrable_kernel_mul_sub hk0c hk0cs hwl x)
          ((hk0c.integrable_of_hasCompactSupport hk0cs).mul_const (w x)),
        integral_mul_const, show ∫ z : ℝ, k0 z = -1 from mollifyKernel1D_integral_mul_deriv hε]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring
    rw [h_eq]
    exact hbx_unif.continuous.aestronglyMeasurable.mul
      ((hk0c.aestronglyMeasurable.convolution _ hw.aestronglyMeasurable).add
        hw.aestronglyMeasurable)
  have hT2_lin : ∫⁻ x : ℝ, ENNReal.ofReal ((T₂ x) ^ 2) ≤
      ENNReal.ofReal (B₁ ^ 2 * C₁ ^ 2 * (η / (2 * D))) := by
    let fν : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ν z)
    have hfν : AEMeasurable fν volume := hν_cont.aemeasurable.ennreal_ofReal
    have hpt : ∀ x : ℝ, ENNReal.ofReal ((T₂ x) ^ 2) ≤ ENNReal.ofReal (B₁ ^ 2) *
        (ENNReal.ofReal C₁ * ∫⁻ z : ℝ, fν z * ‖w (x - z) - w x‖ₑ ^ 2) := fun x ↦ by
      have hsub_m := (hw.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
        (aestronglyMeasurable_const (b := w x))
      have hi_int : Integrable (fun z : ℝ ↦ ν z * ‖w (x - z) - w x‖) :=
        ((integrable_kernel_mul_sub hν_cont hν_cs (hw.norm.locallyIntegrable (by norm_num)) x).add
          ((hν_cont.integrable_of_hasCompactSupport hν_cs).mul_const ‖w x‖)).mono'
          (hν_cont.aestronglyMeasurable.mul hsub_m.norm)
          (Eventually.of_forall fun z ↦ by
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (mul_nonneg (hν0 z) (norm_nonneg _))]
            calc ν z * ‖w (x - z) - w x‖ ≤ ν z * (‖w (x - z)‖ + ‖w x‖) :=
                  mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hν0 z)
              _ = ν z * ‖w (x - z)‖ + ν z * ‖w x‖ := by ring)
      have h_abs : |T₂ x| ≤ B₁ * ∫ z : ℝ, ν z * ‖w (x - z) - w x‖ := by
        dsimp only [T₂]; rw [abs_mul]
        refine mul_le_mul (hbx_bdd x) ?_ (abs_nonneg _) hB1
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [norm_mul, Real.norm_eq_abs (z * _)]))
      have h_ofR : ENNReal.ofReal ((T₂ x) ^ 2) ≤ ENNReal.ofReal (B₁ ^ 2) *
          (∫⁻ z : ℝ, fν z * ‖w (x - z) - w x‖ₑ) ^ 2 := by
        rw [← sq_abs (T₂ x), ENNReal.ofReal_pow (abs_nonneg _) 2, ENNReal.ofReal_pow hB1 2,
          ← mul_pow]
        refine pow_le_pow_left' ((ENNReal.ofReal_le_ofReal h_abs).trans ?_) 2
        rw [ENNReal.ofReal_mul hB1, ofReal_integral_eq_lintegral_ofReal hi_int
          (Eventually.of_forall fun _ ↦ mul_nonneg (hν0 _) (norm_nonneg _))]
        refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
        rw [ENNReal.ofReal_mul (hν0 z), ofReal_norm]
      refine h_ofR.trans (mul_le_mul_right ?_ _)
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.withDensity fν)
        Real.HolderConjugate.two_two (f := fun _ ↦ 1) aemeasurable_const
        (hsub_m.eNorm.mono_ac (withDensity_absolutelyContinuous _ _))
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow] at hcs
      rw [lintegral_withDensity_eq_lintegral_mul₀ hfν hsub_m.eNorm, lintegral_one,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_withDensity_eq_lintegral_mul₀ hfν (hsub_m.eNorm.pow_const 2)] at hcs
      calc (∫⁻ z : ℝ, fν z * ‖w (x - z) - w x‖ₑ) ^ 2
          ≤ ((∫⁻ z : ℝ, fν z) ^ (1 / 2 : ℝ) *
              (∫⁻ z : ℝ, fν z * ‖w (x - z) - w x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left' hcs 2
        _ = ENNReal.ofReal C₁ * ∫⁻ z : ℝ, fν z * ‖w (x - z) - w x‖ₑ ^ 2 := by
            rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, hν_en]
            norm_num
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun x z : ℝ ↦ fν z * ‖w (x - z) - w x‖ₑ ^ 2)
        (volume.prod volume) :=
      hfν.comp_snd.mul (((hw.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.quasiMeasurePreserving_sub_of_right_invariant volume volume)).sub
        hw.aestronglyMeasurable.comp_fst).eNorm.pow_const 2)
    have hz_bd : ∀ z : ℝ, fν z * ∫⁻ x : ℝ, ‖w (x - z) - w x‖ₑ ^ 2 ≤
        fν z * ENNReal.ofReal (η / (2 * D)) := fun z ↦ by
      by_cases hz : |z| ≤ ε
      · refine mul_le_mul_right ?_ _
        have hzd : dist (-z) 0 < r₂ := by
          simpa [Real.dist_eq] using hz.trans_lt (hεr.trans_le (min_le_right _ _))
        have hlt := (hw_tr hzd).le
        have hwz : MemLp (fun x : ℝ ↦ w (x + -z) - w x) 2 volume :=
          (hw.comp_measurePreserving
            (MeasureTheory.measurePreserving_add_right volume (-z))).sub hw
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), (memLp_two_sq_eq hwz).2] at hlt
        have hi_wz := (memLp_two_sq_eq hwz).1
        rw [show (fun x : ℝ ↦ ‖w (x - z) - w x‖ₑ ^ 2) =
            fun x ↦ ENNReal.ofReal ((w (x + -z) - w x) ^ 2) from funext fun x ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs,
                show x - z = x + -z from sub_eq_add_neg x z],
          ← ofReal_integral_eq_lintegral_ofReal hi_wz (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hlt
      · have hνz : ν z = 0 := by
          simp [ν, deriv_mollifyKernel1D_eq_zero_of_lt_abs hε.le (not_le.mp hz)]
        simp [fν, hνz]
    calc ∫⁻ x : ℝ, ENNReal.ofReal ((T₂ x) ^ 2)
        ≤ ENNReal.ofReal (B₁ ^ 2) * (ENNReal.ofReal C₁ *
            ∫⁻ x : ℝ, ∫⁻ z : ℝ, fν z * ‖w (x - z) - w x‖ₑ ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt
      _ = ENNReal.ofReal (B₁ ^ 2) * (ENNReal.ofReal C₁ *
            ∫⁻ z : ℝ, fν z * ∫⁻ x : ℝ, ‖w (x - z) - w x‖ₑ ^ 2) := by
          rw [lintegral_lintegral_swap hmeas_prod]
          congr 2; exact lintegral_congr fun z ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B₁ ^ 2) * (ENNReal.ofReal C₁ *
            ∫⁻ z : ℝ, fν z * ENNReal.ofReal (η / (2 * D))) :=
          mul_le_mul_right (mul_le_mul_right (lintegral_mono hz_bd) _) _
      _ = ENNReal.ofReal (B₁ ^ 2 * C₁ ^ 2 * (η / (2 * D))) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hν_en,
            ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul (sq_nonneg B₁)]
          congr 1; ring
  have hi_T2 : Integrable (fun x : ℝ ↦ (T₂ x) ^ 2) :=
    ⟨hm_T2.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hT2_lin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hT2_le : ∫ x : ℝ, (T₂ x) ^ 2 ≤ B₁ ^ 2 * C₁ ^ 2 * (η / (2 * D)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hi_T2.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (r := B₁ ^ 2 * C₁ ^ 2 * (η / (2 * D))) (by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hT2_lin
  have hm_T3 : AEStronglyMeasurable T₃ volume := by
    rw [show T₃ = fun x ↦ deriv (friedrichsComm1D ε b w) x - T₁ x - T₂ x from
      funext fun x ↦ by linarith [hdecomp x]]
    exact (hm_deriv.sub hm_T1.aestronglyMeasurable).sub hm_T2
  let δb : ℝ := Real.sqrt (η / (2 * D))
  have hcs_δν : HasCompactSupport (fun z ↦ δb * ν z) := hν_cs.mul_left
  obtain ⟨hi_T3, hT3_raw⟩ := integral_sq_le_of_abs_le_conv hm_T3
    (fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (hν0 z)) (hν_cont.const_mul δb) hcs_δν hw fun x ↦ by
      dsimp only [T₃]; rw [← Real.norm_eq_abs]
      have hbc := continuous_iff_continuousAt.mpr fun y ↦ (hb y).continuousAt
      have hloc : LocallyIntegrable (fun y ↦ (b x - b y - bx x * (x - y)) * w y) volume :=
        hwl.continuous_mul ((continuous_const.sub hbc).sub
          (continuous_const.mul (continuous_const.sub continuous_id)))
      have hi_rem : Integrable
          (fun z : ℝ ↦ deriv (mollifyKernel1D ε) z * (b x - b (x - z) - bx x * z) * w (x - z)) :=
        (integrable_kernel_mul_sub ((mollifyKernel1D_contDiff ε).continuous_deriv (by simp))
          (mollifyKernel1D_hasCompactSupport ε).deriv hloc x).congr
          (Eventually.of_forall fun z ↦ by dsimp only; simp only [sub_sub_cancel]; ring)
      refine (norm_integral_le_integral_norm _).trans (integral_mono hi_rem.norm
        (integrable_kernel_mul_sub (hν_cont.const_mul δb) hcs_δν
          (hw.norm.locallyIntegrable (by norm_num)) x) fun z ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hz : |z| ≤ ε
      · calc |deriv (mollifyKernel1D ε) z| * |b x - b (x - z) - bx x * z| * |w (x - z)|
            ≤ |deriv (mollifyKernel1D ε) z| * (δb * |z|) * |w (x - z)| := by
              gcongr
              exact abs_sub_sub_mul_le_of_hasDerivAt hb hz fun y hxy ↦
                (hbx_r (by simpa [Real.dist_eq] using
                  hxy.trans_lt (hεr.trans_le (min_le_left _ _)))).le
          _ = (δb * ν z) * |w (x - z)| := by simp only [ν, abs_mul]; ring
      · rw [deriv_mollifyKernel1D_eq_zero_of_lt_abs hε.le (not_le.mp hz), abs_zero, zero_mul,
          zero_mul]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hν0 z)) (abs_nonneg _)
  have hT3_le : ∫ x : ℝ, (T₃ x) ^ 2 ≤ C₁ ^ 2 * W2 * (η / (2 * D)) := by
    rw [integral_const_mul, hν_int, mul_pow, Real.sq_sqrt (by positivity)] at hT3_raw
    exact hT3_raw.trans_eq (by ring)
  have hi_12 : Integrable (fun x : ℝ ↦ (T₁ x) ^ 2 + (T₂ x) ^ 2) := hi_T1.add hi_T2
  have hi_123 : Integrable (fun x : ℝ ↦ ((T₁ x) ^ 2 + (T₂ x) ^ 2) + (T₃ x) ^ 2) :=
    hi_12.add hi_T3
  have hi_tot : Integrable (fun x : ℝ ↦ (deriv (friedrichsComm1D ε b w) x) ^ 2) :=
    (hi_123.const_mul 3).mono' (hm_deriv.pow 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), hdecomp x]
      nlinarith [sq_nonneg (T₁ x - T₂ x), sq_nonneg (T₂ x - T₃ x), sq_nonneg (T₃ x - T₁ x)])
  have h_tot_le : ∫ x : ℝ, (deriv (friedrichsComm1D ε b w) x) ^ 2 ≤
      3 * ((∫ x : ℝ, (T₁ x) ^ 2) + (∫ x : ℝ, (T₂ x) ^ 2) + ∫ x : ℝ, (T₃ x) ^ 2) := by
    calc ∫ x : ℝ, (deriv (friedrichsComm1D ε b w) x) ^ 2
        ≤ ∫ x : ℝ, 3 * (((T₁ x) ^ 2 + (T₂ x) ^ 2) + (T₃ x) ^ 2) :=
          integral_mono hi_tot (hi_123.const_mul 3) fun x ↦ by
            rw [hdecomp x]
            nlinarith [sq_nonneg (T₁ x - T₂ x), sq_nonneg (T₂ x - T₃ x), sq_nonneg (T₃ x - T₁ x)]
      _ = 3 * ((∫ x : ℝ, (T₁ x) ^ 2) + (∫ x : ℝ, (T₂ x) ^ 2) + ∫ x : ℝ, (T₃ x) ^ 2) := by
          rw [integral_const_mul, integral_add hi_12 hi_T3, integral_add hi_T1 hi_T2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  calc ∫ x : ℝ, (deriv (friedrichsComm1D ε b w) x) ^ 2
      ≤ 3 * (B₁ ^ 2 * (η / (2 * D)) + B₁ ^ 2 * C₁ ^ 2 * (η / (2 * D)) +
          C₁ ^ 2 * W2 * (η / (2 * D))) := by linarith
    _ ≤ 3 * (B₁ ^ 2 + B₁ ^ 2 * C₁ ^ 2 + C₁ ^ 2 * W2 + 1) * (η / (2 * D)) := by
        nlinarith [show 0 ≤ η / (2 * D) by positivity]
    _ = η / 2 := by dsimp only [D]; field_simp
    _ < η := half_lt_self hη

end FriedrichsCommutator

end CamassaHolm
