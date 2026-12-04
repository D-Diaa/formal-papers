/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ScreenedFractional.Defs
public import PaperLib.Analysis.Sobolev.ScreenedFractional.MorreyTrace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Scale-Adaptive Boundary Mollifier Extension and Vertical Hardy Difference Bound

This module develops admissible boundary mollifier kernels `Sobolev.IsBoundaryMollifierKernel`,
their canonical smooth construction `Sobolev.canonicalBoundaryMollifier`, the scale-adaptive
boundary mollifier extension `Sobolev.scaleMollifierExt` to the open upper half-space
`{x : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp x).2}`, its interior continuity and lateral and vertical
derivatives, Jensen difference inequality, almost-everywhere Lebesgue boundary trace, lateral
increment and vertical derivative bounds, and the one-dimensional weighted Hardy fractional
difference bound.

## Main declarations

* `Sobolev.IsBoundaryMollifierKernel`, `Sobolev.exists_isBoundaryMollifierKernel`,
  `Sobolev.canonicalBoundaryMollifier`: admissible `C¹` compactly supported probability kernels
  supported in `closedBall 0 (1 / 2)` and their canonical smooth construction.
* `Sobolev.scaleMollifierExt`, `Sobolev.scaleMollifierExt_eq_div_integral`: scale-adaptive
  boundary mollifier extension, algebraic linearity/a.e. invariance API, and change-of-variables
  convolution representation.
* `Sobolev.scaleMollifierExt_continuousOn_upperHalfSpace`,
  `Sobolev.memLpLoc_stripDomain_scaleMollifierExt`,
  `Sobolev.scaleMollifierExt_hasDerivAt_lateral`,
  `Sobolev.scaleMollifierExt_hasDerivAt_vertical`,
  `Sobolev.enorm_scaleMollifierExt_sub_rpow_le`,
  `Sobolev.tendsto_scaleMollifierExt_nhdsGT_ae`,
  `Sobolev.stripTraceLower_scaleMollifierExt_ae`: interior regularity, directional and vertical
  derivatives with zero-mean compactly supported kernels, Jensen difference inequality, and
  almost-everywhere boundary trace recovery.
* `Sobolev.exists_enorm_scaleMollifierExt_lateral_rpow_le`,
  `Sobolev.exists_enorm_deriv_scaleMollifierExt_rpow_le`: `L^p` lateral increment and vertical
  derivative bounds controlled by local oscillations of the boundary datum.
* `Sobolev.exists_lintegral_Ioo_sub_rpow_div_le_deriv`,
  `Sobolev.gagliardoEnergy_Ioo_le_deriv`: 1D vertical fractional difference bound via
  weighted Hardy's inequality and its symmetric Gagliardo energy corollary on `(0, b)`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Sobolev

/-! ### Admissible Boundary Mollifier Kernels -/

section MollifierKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Predicate expressing that `φ : E → ℝ` is an admissible `C¹` boundary mollifier kernel:
`φ ∈ C_c¹(E)`, `φ ≥ 0`, `tsupport φ ⊆ closedBall 0 (1 / 2)`, and `∫ w, φ w = 1`. -/
def IsBoundaryMollifierKernel (φ : E → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ w, 0 ≤ φ w) ∧
    tsupport φ ⊆ Metric.closedBall 0 (1 / 2) ∧ ∫ w, φ w = 1

/-- Unfolding lemma for `Sobolev.IsBoundaryMollifierKernel`. -/
theorem isBoundaryMollifierKernel_def (φ : E → ℝ) :
    IsBoundaryMollifierKernel φ ↔
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ w, 0 ≤ φ w) ∧
        tsupport φ ⊆ Metric.closedBall 0 (1 / 2) ∧ ∫ w, φ w = 1 :=
  Iff.rfl

/-- Characterization of `Sobolev.IsBoundaryMollifierKernel`. -/
theorem isBoundaryMollifierKernel_iff (φ : E → ℝ) :
    IsBoundaryMollifierKernel φ ↔
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ w, 0 ≤ φ w) ∧
        tsupport φ ⊆ Metric.closedBall 0 (1 / 2) ∧ ∫ w, φ w = 1 :=
  Iff.rfl

theorem IsBoundaryMollifierKernel.contDiff {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) :
    ContDiff ℝ 1 φ := hφ.1

theorem IsBoundaryMollifierKernel.hasCompactSupport {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) :
    HasCompactSupport φ := hφ.2.1

theorem IsBoundaryMollifierKernel.nonneg {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) (w : E) :
    0 ≤ φ w := hφ.2.2.1 w

theorem IsBoundaryMollifierKernel.tsupport_subset {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) :
    tsupport φ ⊆ Metric.closedBall 0 (1 / 2) := hφ.2.2.2.1

theorem IsBoundaryMollifierKernel.integral_eq_one {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) :
    ∫ w, φ w = 1 := hφ.2.2.2.2

theorem IsBoundaryMollifierKernel.continuous {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) :
    Continuous φ := hφ.contDiff.continuous

theorem IsBoundaryMollifierKernel.integrable {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) :
    Integrable φ volume :=
  hφ.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport

theorem IsBoundaryMollifierKernel.eq_zero_of_norm_gt_half {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) {w : E} (hw : 1 / 2 < ‖w‖) : φ w = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hle : ‖w‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using hφ.tsupport_subset hmem
  linarith

end MollifierKernel

section CanonicalMollifier

/-- Every finite-dimensional real inner product space admits an admissible boundary mollifier
kernel (in fact smooth), constructed by normalizing a radial bump supported in
`closedBall 0 (1 / 2)`. -/
theorem exists_isBoundaryMollifierKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ φ : E → ℝ, IsBoundaryMollifierKernel φ := by
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    by rw [b.tsupport_normed_eq], b.integral_normed⟩

/-- Canonical admissible boundary mollifier kernel on a finite-dimensional real inner product
space `E`. -/
def canonicalBoundaryMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : E → ℝ :=
  (exists_isBoundaryMollifierKernel E).choose

/-- `Sobolev.canonicalBoundaryMollifier E` satisfies `Sobolev.IsBoundaryMollifierKernel`. -/
theorem canonicalBoundaryMollifier_spec (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsBoundaryMollifierKernel (canonicalBoundaryMollifier E) :=
  (exists_isBoundaryMollifierKernel E).choose_spec

end CanonicalMollifier

/-! ### Scale-Adaptive Boundary Mollifier Extension and Algebraic API -/

section ScaleMollifierExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scale-adaptive boundary mollifier extension of `g : E → ℝ` using kernel `φ : E → ℝ` to
`WithLp 2 (E × ℝ)`: `(x', t) ↦ ∫ w', φ w' * g (x' + t • w')`. -/
def scaleMollifierExt (φ g : E → ℝ) (x : WithLp 2 (E × ℝ)) : ℝ :=
  ∫ w' : E, φ w' * g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w')

/-- Unfolding lemma for `Sobolev.scaleMollifierExt`. -/
theorem scaleMollifierExt_def (φ g : E → ℝ) (x : WithLp 2 (E × ℝ)) :
    scaleMollifierExt φ g x =
      ∫ w' : E, φ w' * g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w') := rfl

/-- Evaluation of `Sobolev.scaleMollifierExt` at `WithLp.toLp 2 (x', t)`. -/
@[simp, grind =]
theorem scaleMollifierExt_apply (φ g : E → ℝ) (x' : E) (t : ℝ) :
    scaleMollifierExt φ g (WithLp.toLp 2 (x', t)) = ∫ w' : E, φ w' * g (x' + t • w') := rfl

/-- `Sobolev.scaleMollifierExt` vanishes on the zero boundary datum. -/
@[simp]
theorem scaleMollifierExt_zero (φ : E → ℝ) : scaleMollifierExt φ 0 = 0 := by
  ext x; simp [scaleMollifierExt_def]

/-- `Sobolev.scaleMollifierExt` reproduces constants whenever `∫ w', φ w' = 1`. -/
theorem scaleMollifierExt_const {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ) (c : ℝ)
    (x : WithLp 2 (E × ℝ)) : scaleMollifierExt φ (fun _ ↦ c) x = c := by
  rw [scaleMollifierExt_def, integral_mul_const, hφ.integral_eq_one, one_mul]

/-- Scalar homogeneity of `Sobolev.scaleMollifierExt`. -/
theorem scaleMollifierExt_smul (φ : E → ℝ) (c : ℝ) (g : E → ℝ) (x : WithLp 2 (E × ℝ)) :
    scaleMollifierExt φ (c • g) x = c * scaleMollifierExt φ g x := by
  rw [scaleMollifierExt_def, scaleMollifierExt_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w' ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- Negation equivariance of `Sobolev.scaleMollifierExt`. -/
theorem scaleMollifierExt_neg (φ g : E → ℝ) (x : WithLp 2 (E × ℝ)) :
    scaleMollifierExt φ (-g) x = -scaleMollifierExt φ g x := by
  simpa using scaleMollifierExt_smul φ (-1) g x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sub_le_half_of_inv_smul_mem {x' y' : E} {t : ℝ} (ht : 0 < t)
    (hmem : t⁻¹ • (y' - x') ∈ Metric.closedBall (0 : E) (1 / 2)) : ‖y' - x'‖ ≤ t / 2 := by
  have hle : ‖t⁻¹ • (y' - x')‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hle
  calc ‖y' - x'‖ = t * (t⁻¹ * ‖y' - x'‖) := by field_simp [ht.ne']
    _ ≤ t * (1 / 2) := by gcongr
    _ = t / 2 := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_global_bound_of_tsupport_subset_half {F : Type*} [NormedAddCommGroup F]
    {ψ : E → F} (hψc : Continuous ψ) (hψs : tsupport ψ ⊆ Metric.closedBall (0 : E) (1 / 2)) :
    ∃ M ≥ (0 : ℝ), ∀ w : E, ‖ψ w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_bound_of_continuousOn
    hψc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨M, hM0, fun w ↦ ?_⟩
  by_cases hw : w ∈ Metric.closedBall (0 : E) (1 / 2)
  · exact hM w hw
  · have h0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hw (hψs h)
    simpa [h0] using hM0

private lemma integrable_indicator_closedBall_norm_const_mul {g : E → ℝ}
    (hg : LocallyIntegrable g volume) (c : E) (r M : ℝ) :
    Integrable (Set.indicator (Metric.closedBall c r) fun y' ↦ M * ‖g y'‖) volume :=
  (integrable_indicator_iff measurableSet_closedBall).2
    ((hg.integrableOn_isCompact (isCompact_closedBall c r)).norm.const_mul M)

private lemma integrable_kernel_mul_comp {ψ g : E → ℝ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 2)) (hg : LocallyIntegrable g volume)
    (x' : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y' : E ↦ ψ (t⁻¹ • (y' - x')) * g y') volume := by
  obtain ⟨M, hM0, hM⟩ := exists_global_bound_of_tsupport_subset_half hψ hψs
  refine (integrable_indicator_closedBall_norm_const_mul hg x' (t / 2) M).mono'
    ((hψ.comp (continuous_const.smul (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (.of_forall fun y' ↦ ?_)
  by_cases hmem : t⁻¹ • (y' - x') ∈ Metric.closedBall (0 : E) (1 / 2)
  · have hy' : y' ∈ Metric.closedBall x' (t / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_le_half_of_inv_smul_mem ht hmem
    rw [Set.indicator_of_mem hy', norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hmem (hψs h), zero_mul, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hM0 (norm_nonneg _)) _

/-- Integrability of the mollifier integrand `w' ↦ φ w' * g (x' + t • w')` for `t > 0`. -/
theorem integrable_scaleMollifierExt_integrand {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) (x' : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun w' : E ↦ φ w' * g (x' + t • w')) volume :=
  (((integrable_kernel_mul_comp hφ.continuous hφ.tsupport_subset hg x' ht).comp_add_left
    x').comp_smul ht.ne').congr
    (.of_forall fun w' ↦ by simp [add_sub_cancel_left, inv_smul_smul₀ ht.ne'])

/-- Change-of-variables representation of `Sobolev.scaleMollifierExt` in the upper half-space
`0 < (WithLp.ofLp x).2`:
`scaleMollifierExt φ g x = (t ^ d)⁻¹ * ∫ y', φ (t⁻¹ • (y' - x')) * g y'`. -/
theorem scaleMollifierExt_eq_div_integral {φ g : E → ℝ} {x : WithLp 2 (E × ℝ)}
    (ht : 0 < (WithLp.ofLp x).2) :
    scaleMollifierExt φ g x =
      ((WithLp.ofLp x).2 ^ finrank ℝ E)⁻¹ *
        ∫ y' : E, φ ((WithLp.ofLp x).2⁻¹ • (y' - (WithLp.ofLp x).1)) * g y' := by
  set x' : E := (WithLp.ofLp x).1; set t : ℝ := (WithLp.ofLp x).2
  rw [scaleMollifierExt_def]
  have hsub : (fun w' : E ↦ φ w' * g (x' + t • w')) =
      fun w' : E ↦ (fun y' : E ↦ φ (t⁻¹ • (y' - x')) * g y') (x' + t • w') := by
    ext w'; simp [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  rw [hsub]
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun z : E ↦ (fun y' : E ↦ φ (t⁻¹ • (y' - x')) * g y') (x' + z)) t (hR := ht.le)
  rw [smul_eq_mul] at h1
  rw [h1, integral_add_left_eq_self (μ := (volume : Measure E))
    (fun y' : E ↦ φ (t⁻¹ • (y' - x')) * g y') x']

/-- Additivity of `Sobolev.scaleMollifierExt` on locally integrable boundary data in `{t > 0}`. -/
theorem scaleMollifierExt_add {φ g₁ g₂ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume)
    {x : WithLp 2 (E × ℝ)} (ht : 0 < (WithLp.ofLp x).2) :
    scaleMollifierExt φ (g₁ + g₂) x = scaleMollifierExt φ g₁ x + scaleMollifierExt φ g₂ x := by
  rw [scaleMollifierExt_def, scaleMollifierExt_def, scaleMollifierExt_def,
    ← integral_add (integrable_scaleMollifierExt_integrand hφ hg₁ _ ht)
      (integrable_scaleMollifierExt_integrand hφ hg₂ _ ht)]
  exact integral_congr_ae (.of_forall fun w' ↦ by simp [Pi.add_apply, mul_add])

/-- Subtraction equivariance of `Sobolev.scaleMollifierExt` on locally integrable data in
`{t > 0}`. -/
theorem scaleMollifierExt_sub {φ g₁ g₂ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume)
    {x : WithLp 2 (E × ℝ)} (ht : 0 < (WithLp.ofLp x).2) :
    scaleMollifierExt φ (g₁ - g₂) x = scaleMollifierExt φ g₁ x - scaleMollifierExt φ g₂ x := by
  simpa [sub_eq_add_neg, scaleMollifierExt_neg] using scaleMollifierExt_add hφ hg₁ hg₂.neg ht

/-- Almost-everywhere invariance of `Sobolev.scaleMollifierExt` at points in `{t > 0}`. -/
theorem scaleMollifierExt_congr_ae {φ g₁ g₂ : E → ℝ} (hg : g₁ =ᵐ[volume] g₂)
    {x : WithLp 2 (E × ℝ)} (ht : 0 < (WithLp.ofLp x).2) :
    scaleMollifierExt φ g₁ x = scaleMollifierExt φ g₂ x := by
  rw [scaleMollifierExt_eq_div_integral ht, scaleMollifierExt_eq_div_integral ht]
  congr 1; exact integral_congr_ae (hg.mono fun _ hy' ↦ by dsimp only; rw [hy'])

end ScaleMollifierExt

/-! ### Interior Continuity, Derivatives, Jensen Inequality, and Lebesgue Boundary Trace -/

section VerticalKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vertical derivative kernel `Φ(w') = d • φ(w') + Dφ(w')(w') = div(w' φ(w'))` associated with
a `C¹` kernel `φ : E → ℝ`. -/
def verticalMollifierKernel (φ : E → ℝ) (w' : E) : ℝ :=
  (finrank ℝ E : ℝ) * φ w' + fderiv ℝ φ w' w'

/-- Unfolding lemma for `Sobolev.verticalMollifierKernel`. -/
theorem verticalMollifierKernel_def (φ : E → ℝ) (w' : E) :
    verticalMollifierKernel φ w' = (finrank ℝ E : ℝ) * φ w' + fderiv ℝ φ w' w' := rfl

/-- Evaluation of `Sobolev.verticalMollifierKernel`. -/
theorem verticalMollifierKernel_apply (φ : E → ℝ) (w' : E) :
    verticalMollifierKernel φ w' = (finrank ℝ E : ℝ) * φ w' + fderiv ℝ φ w' w' := rfl

end VerticalKernel

section RegularityAndTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Sobolev.verticalMollifierKernel φ` is continuous whenever `φ` is `C¹`. -/
theorem IsBoundaryMollifierKernel.continuous_verticalMollifierKernel {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) : Continuous (verticalMollifierKernel φ) :=
  (continuous_const.mul hφ.continuous).add
    ((hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_id)

/-- `tsupport (verticalMollifierKernel φ) ⊆ closedBall 0 (1 / 2)` for an admissible kernel `φ`. -/
theorem IsBoundaryMollifierKernel.tsupport_verticalMollifierKernel_subset {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) :
    tsupport (verticalMollifierKernel φ) ⊆ Metric.closedBall 0 (1 / 2) := by
  refine closure_minimal (fun w' hw' ↦ ?_) isClosed_closedBall
  by_contra hnot
  have hnot_ts : w' ∉ tsupport φ := fun h ↦ hnot (hφ.tsupport_subset h)
  exact hw' (by
    simp [verticalMollifierKernel_def, image_eq_zero_of_notMem_tsupport hnot_ts,
      fderiv_of_notMem_tsupport ℝ hnot_ts])

/-- `Sobolev.verticalMollifierKernel φ` has compact support for an admissible kernel `φ`. -/
theorem IsBoundaryMollifierKernel.hasCompactSupport_verticalMollifierKernel {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) : HasCompactSupport (verticalMollifierKernel φ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (1 / 2))
    ((subset_tsupport _).trans hφ.tsupport_verticalMollifierKernel_subset)

/-- Directional derivatives of an admissible boundary mollifier kernel have integral zero. -/
theorem IsBoundaryMollifierKernel.integral_fderiv_apply_eq_zero {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) (e' : E) : ∫ w' : E, fderiv ℝ φ w' e' = 0 :=
  integral_fderiv_apply_eq_zero_of_hasCompactSupport hφ.contDiff hφ.hasCompactSupport e'

/-- The vertical derivative kernel `w' ↦ d * φ w' + fderiv ℝ φ w' w'` has integral zero. -/
theorem IsBoundaryMollifierKernel.integral_verticalMollifierKernel_eq_zero {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) : ∫ w' : E, verticalMollifierKernel φ w' = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i : Fin (finrank ℝ E),
      ∫ w' : E, (φ w' + inner ℝ (b i) w' * fderiv ℝ φ w' (b i)) = 0 := fun i ↦ by
    let ψ : E → ℝ := fun w' ↦ inner ℝ (b i) w' * φ w'
    have hψ_cd : ContDiff ℝ 1 ψ :=
      ((contDiff_const (c := b i)).inner ℝ contDiff_id).mul hφ.contDiff
    have hderiv : ∀ w' : E, fderiv ℝ ψ w' (b i) =
        φ w' + inner ℝ (b i) w' * fderiv ℝ φ w' (b i) := fun w' ↦ by
      have hmul : HasFDerivAt ψ
          (inner ℝ (b i) w' • fderiv ℝ φ w' + φ w' • innerSL ℝ (b i)) w' :=
        (innerSL ℝ (b i)).hasFDerivAt.mul (hφ.contDiff.differentiable one_ne_zero w').hasFDerivAt
      rw [hmul.fderiv]; simp [b.orthonormal.1 i, add_comm]
    simpa only [hderiv] using integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hψ_cd hφ.hasCompactSupport.mul_left (b i)
  have hint_i : ∀ i : Fin (finrank ℝ E),
      Integrable (fun w' : E ↦ φ w' + inner ℝ (b i) w' * fderiv ℝ φ w' (b i)) volume := fun i ↦
    hφ.integrable.add (Continuous.integrable_of_hasCompactSupport
      ((continuous_const.inner continuous_id).mul
        ((hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      ((hφ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).mul_left))
  have hsum : ∀ w' : E, verticalMollifierKernel φ w' =
      ∑ i : Fin (finrank ℝ E), (φ w' + inner ℝ (b i) w' * fderiv ℝ φ w' (b i)) := fun w' ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      verticalMollifierKernel_def]
    congr 1
    have hmap : fderiv ℝ φ w' (∑ i : Fin (finrank ℝ E), inner ℝ (b i) w' • b i) =
        ∑ i : Fin (finrank ℝ E), inner ℝ (b i) w' * fderiv ℝ φ w' (b i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    rw [← hmap, b.sum_repr' w']
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ ↦ hint_i i]
  exact Finset.sum_eq_zero fun i _ ↦ hcoord i

/-- Continuity of `Sobolev.scaleMollifierExt φ g` on the open upper half-space
`{x : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp x).2}`. -/
theorem scaleMollifierExt_continuousOn_upperHalfSpace {φ g : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) (hg : LocallyIntegrable g volume) :
    ContinuousOn (scaleMollifierExt φ g) {x : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp x).2} := by
  have hc1 : Continuous (fun x : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp x).1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ)
  have hc2 : Continuous (fun x : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp x).2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E ℝ)
  rw [(isOpen_lt continuous_const hc2).continuousOn_iff]
  intro x₀ hx₀
  set x₀' : E := (WithLp.ofLp x₀).1; set t₀ : ℝ := (WithLp.ofLp x₀).2
  have ht₀ : 0 < t₀ := hx₀
  let s : Set (WithLp 2 (E × ℝ)) :=
    {x | ‖(WithLp.ofLp x).1 - x₀'‖ < t₀ / 2 ∧ t₀ / 2 < (WithLp.ofLp x).2 ∧
      (WithLp.ofLp x).2 < 3 * t₀ / 2}
  have hs_nhds : s ∈ 𝓝 x₀ :=
    ((isOpen_lt (hc1.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))).mem_nhds
      ⟨by simp [ht₀], show t₀ / 2 < t₀ by linarith, show t₀ < 3 * t₀ / 2 by linarith⟩
  obtain ⟨M, hM0, hM⟩ := exists_global_bound_of_tsupport_subset_half hφ.continuous
    hφ.tsupport_subset
  let F : WithLp 2 (E × ℝ) → E → ℝ := fun x y' ↦
    ((WithLp.ofLp x).2 ^ finrank ℝ E)⁻¹ * φ ((WithLp.ofLp x).2⁻¹ • (y' - (WithLp.ofLp x).1)) * g y'
  have hEq : scaleMollifierExt φ g =ᶠ[𝓝 x₀] fun x ↦ ∫ y', F x y' := by
    filter_upwards [hs_nhds] with x hx
    rw [scaleMollifierExt_eq_div_integral (by linarith [hx.2.1]), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y' ↦ by simp [F, mul_assoc])
  rw [continuousAt_congr hEq]
  refine continuousAt_of_dominated
    (bound := Set.indicator (Metric.closedBall x₀' (5 * t₀ / 4))
      fun y' ↦ ((t₀ / 2) ^ finrank ℝ E)⁻¹ * M * ‖g y'‖) ?_ ?_
    (integrable_indicator_closedBall_norm_const_mul hg x₀' (5 * t₀ / 4) _) ?_
  · filter_upwards [hs_nhds] with x _
    exact (continuous_const.mul (hφ.continuous.comp
      (continuous_const.smul (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [hs_nhds] with x hx
    refine .of_forall fun y' ↦ ?_
    have ht : 0 < (WithLp.ofLp x).2 := by linarith [hx.2.1]
    by_cases hmem : (WithLp.ofLp x).2⁻¹ • (y' - (WithLp.ofLp x).1) ∈
        Metric.closedBall (0 : E) (1 / 2)
    · have hy'K₀ : y' ∈ Metric.closedBall x₀' (5 * t₀ / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖y' - x₀'‖ ≤ ‖y' - (WithLp.ofLp x).1‖ + ‖(WithLp.ofLp x).1 - x₀'‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (y' - (WithLp.ofLp x).1) ((WithLp.ofLp x).1 - x₀')
        linarith [norm_sub_le_half_of_inv_smul_mem ht hmem, hx.1, hx.2.2]
      have hpow : ((WithLp.ofLp x).2 ^ finrank ℝ E)⁻¹ ≤ ((t₀ / 2) ^ finrank ℝ E)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hx.2.1.le _)
      rw [Set.indicator_of_mem hy'K₀]
      dsimp only [F]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpow (hM _) (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith) _)))
        (norm_nonneg _)
    · have h0 : φ ((WithLp.ofLp x).2⁻¹ • (y' - (WithLp.ofLp x).1)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hmem (hφ.tsupport_subset h)
      have hF0 : F x y' = 0 := by dsimp only [F]; rw [h0, mul_zero, zero_mul]
      rw [hF0, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  · exact .of_forall fun y' ↦ (((hc2.continuousAt.pow _).inv₀ (pow_pos ht₀ _).ne').mul
      (hφ.continuous.continuousAt.comp ((hc2.continuousAt.inv₀ ht₀.ne').smul
        (continuousAt_const.sub hc1.continuousAt)))).mul continuousAt_const

/-- On any strip domain with nonnegative lower graph `0 ≤ η₁`, `Sobolev.scaleMollifierExt φ g`
belongs to `Sobolev.MemLpLoc p (stripDomain η₁ η₂)` for every exponent `p : ℝ≥0∞`. -/
theorem memLpLoc_stripDomain_scaleMollifierExt {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁) (hη₂ : Measurable η₂)
    (hη₁_nn : ∀ x', 0 ≤ η₁ x') (p : ℝ≥0∞) :
    MemLpLoc p (stripDomain η₁ η₂) (scaleMollifierExt φ g) :=
  memLpLoc_of_continuousOn (measurableSet_stripDomain hη₁ hη₂).nullMeasurableSet
    ((scaleMollifierExt_continuousOn_upperHalfSpace hφ hg).mono fun x hx ↦
      lt_of_le_of_lt (hη₁_nn (WithLp.ofLp x).1) hx.1)

/-- Lateral directional derivative of `Sobolev.scaleMollifierExt φ g` in direction `e' ∈ E` at
`(x', t)` with `t > 0`:
`d/dr|_{r = 0} u(x' + r e', t) = - t^{-(d + 1)} ∫ Dφ((y' - x') / t)(e') g(y') dy'`. -/
theorem scaleMollifierExt_hasDerivAt_lateral {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) (x' e' : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x' + r • e', t)))
      (-(t ^ (finrank ℝ E + 1))⁻¹ *
        ∫ y' : E, fderiv ℝ φ (t⁻¹ • (y' - x')) e' * g y') 0 := by
  let F : ℝ → E → ℝ := fun r y' ↦
    (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (y' - (x' + r • e'))) * g y'
  let F' : ℝ → E → ℝ := fun r y' ↦
    (-(t ^ (finrank ℝ E + 1))⁻¹ * fderiv ℝ φ (t⁻¹ • (y' - (x' + r • e'))) e') * g y'
  have hEq : (fun r : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x' + r • e', t))) =
      fun r : ℝ ↦ ∫ y' : E, F r y' := by
    ext r; rw [scaleMollifierExt_eq_div_integral (x := WithLp.toLp 2 (x' + r • e', t)) ht,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y' ↦ by simp [F, mul_assoc])
  have htarget : -(t ^ (finrank ℝ E + 1))⁻¹ * ∫ y' : E, fderiv ℝ φ (t⁻¹ • (y' - x')) e' * g y' =
      ∫ y' : E, F' 0 y' := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y' ↦ by simp [F', mul_assoc])
  rw [hEq, htarget]
  have hDF_cont : Continuous (fun w : E ↦ fderiv ℝ φ w e') :=
    (hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDF_supp : tsupport (fun w : E ↦ fderiv ℝ φ w e') ⊆ Metric.closedBall (0 : E) (1 / 2) :=
    closure_minimal (fun w hw ↦ by
      by_contra hnot
      exact hw (by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hnot (hφ.tsupport_subset h)]))
      isClosed_closedBall
  obtain ⟨M, hM0, hM⟩ := exists_global_bound_of_tsupport_subset_half hDF_cont hDF_supp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := Set.indicator (Metric.closedBall x' (t / 2 + ‖e'‖))
      fun y' ↦ (t ^ (finrank ℝ E + 1))⁻¹ * M * ‖g y'‖)
    (Metric.ball_mem_nhds 0 one_pos) ?_ ?_ ?_ ?_
    (integrable_indicator_closedBall_norm_const_mul hg x' (t / 2 + ‖e'‖) _) ?_).2
  · exact .of_forall fun r ↦ (continuous_const.mul (hφ.continuous.comp
      (continuous_const.smul (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · exact ((integrable_kernel_mul_comp hφ.continuous hφ.tsupport_subset hg x' ht).const_mul
      (t ^ finrank ℝ E)⁻¹).congr (.of_forall fun y' ↦ by simp [F, mul_assoc])
  · exact (continuous_const.mul (hDF_cont.comp
      (continuous_const.smul (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · refine .of_forall fun y' r hr ↦ ?_
    have hr1 : |r| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    by_cases hmem : t⁻¹ • (y' - (x' + r • e')) ∈ Metric.closedBall (0 : E) (1 / 2)
    · have hy'K₀ : y' ∈ Metric.closedBall x' (t / 2 + ‖e'‖) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖y' - x'‖ ≤ ‖y' - (x' + r • e')‖ + ‖r • e'‖ := by
          simpa [sub_add_eq_sub_sub, sub_add_cancel] using
            norm_add_le (y' - (x' + r • e')) (r • e')
        have hre : ‖r • e'‖ ≤ ‖e'‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hr1.le
        linarith [norm_sub_le_half_of_inv_smul_mem ht hmem]
      rw [Set.indicator_of_mem hy'K₀]
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr (pow_nonneg ht.le _))) (norm_nonneg _)
    · have h0 : fderiv ℝ φ (t⁻¹ • (y' - (x' + r • e'))) = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h ↦ hmem (hφ.tsupport_subset h)
      have hF0 : F' r y' = 0 := by simp [F', h0]
      rw [hF0, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  · refine .of_forall fun y' r _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ t⁻¹ • (y' - (x' + τ • e'))) (-(t⁻¹ • e')) r := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ • e') e' r := by
        simpa using (hasDerivAt_id r).smul_const e'
      have h2 : HasDerivAt (fun τ : ℝ ↦ y' - (x' + τ • e')) (-e') r := by
        simpa [Pi.sub_def, Pi.add_def] using
          (hasDerivAt_const r y').sub ((hasDerivAt_const r x').add h1)
      simpa [Pi.smul_def, smul_neg] using h2.const_smul t⁻¹
    have hcomp : HasDerivAt (fun τ : ℝ ↦ φ (t⁻¹ • (y' - (x' + τ • e'))))
        (fderiv ℝ φ (t⁻¹ • (y' - (x' + r • e'))) (-(t⁻¹ • e'))) r :=
      ((hφ.contDiff.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hlin
    convert (hcomp.const_mul (t ^ finrank ℝ E)⁻¹).mul_const (g y') using 1
    simp only [F', map_neg, map_smul, smul_eq_mul, pow_succ, mul_inv]; ring

/-- Vertical derivative of `Sobolev.scaleMollifierExt φ g` at `(x', t₀)` with `t₀ > 0`:
`d/dt|_{t = t₀} u(x', t) = - t₀^{-(d + 1)} ∫ Φ((y' - x') / t₀) g(y') dy'`. -/
theorem scaleMollifierExt_hasDerivAt_vertical {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) (x' : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x', t)))
      (-(t₀ ^ (finrank ℝ E + 1))⁻¹ *
        ∫ y' : E, verticalMollifierKernel φ (t₀⁻¹ • (y' - x')) * g y') t₀ := by
  let F : ℝ → E → ℝ := fun t y' ↦ (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (y' - x')) * g y'
  let F' : ℝ → E → ℝ := fun t y' ↦
    (-(t ^ (finrank ℝ E + 1))⁻¹ * verticalMollifierKernel φ (t⁻¹ • (y' - x'))) * g y'
  have hs : Set.Ioo (t₀ / 2) (3 * t₀ / 2) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hEq : (fun t : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x', t))) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ ∫ y' : E, F t y' := by
    filter_upwards [hs] with t ht
    rw [scaleMollifierExt_eq_div_integral (x := WithLp.toLp 2 (x', t)) (by linarith [ht.1]),
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y' ↦ by simp [F, mul_assoc])
  have htarget : -(t₀ ^ (finrank ℝ E + 1))⁻¹ *
        ∫ y' : E, verticalMollifierKernel φ (t₀⁻¹ • (y' - x')) * g y' =
      ∫ y' : E, F' t₀ y' := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y' ↦ by simp [F', mul_assoc])
  rw [htarget]
  obtain ⟨M, hM0, hM⟩ := exists_global_bound_of_tsupport_subset_half
    hφ.continuous_verticalMollifierKernel hφ.tsupport_verticalMollifierKernel_subset
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := Set.indicator (Metric.closedBall x' (3 * t₀ / 4))
      fun y' ↦ ((t₀ / 2) ^ (finrank ℝ E + 1))⁻¹ * M * ‖g y'‖)
    hs ?_ ?_ ?_ ?_ (integrable_indicator_closedBall_norm_const_mul hg x' (3 * t₀ / 4) _)
    ?_).2).congr_of_eventuallyEq hEq
  · filter_upwards [hs] with t _
    exact (continuous_const.mul (hφ.continuous.comp
      (continuous_const.smul (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · exact ((integrable_kernel_mul_comp hφ.continuous hφ.tsupport_subset hg x' ht₀).const_mul
      (t₀ ^ finrank ℝ E)⁻¹).congr (.of_forall fun y' ↦ by simp [F, mul_assoc])
  · exact (continuous_const.mul (hφ.continuous_verticalMollifierKernel.comp
      (continuous_const.smul (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · refine .of_forall fun y' t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    by_cases hmem : t⁻¹ • (y' - x') ∈ Metric.closedBall (0 : E) (1 / 2)
    · have hy'K₀ : y' ∈ Metric.closedBall x' (3 * t₀ / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le_half_of_inv_smul_mem ht_pos hmem, ht.2]
      have hpow : (t ^ (finrank ℝ E + 1))⁻¹ ≤ ((t₀ / 2) ^ (finrank ℝ E + 1))⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) ht.1.le _)
      rw [Set.indicator_of_mem hy'K₀]
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos ht_pos _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpow (hM _) (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith) _)))
        (norm_nonneg _)
    · have h0 : verticalMollifierKernel φ (t⁻¹ • (y' - x')) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hmem (hφ.tsupport_verticalMollifierKernel_subset h)
      have hF0 : F' t y' = 0 := by dsimp only [F']; rw [h0, mul_zero, zero_mul]
      rw [hF0, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  · refine .of_forall fun y' t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hpow : HasDerivAt (fun τ : ℝ ↦ (τ ^ finrank ℝ E)⁻¹)
        (-((finrank ℝ E : ℝ) * (t ^ (finrank ℝ E + 1))⁻¹)) t := by
      convert (hasDerivAt_pow (finrank ℝ E) t).inv (pow_pos ht_pos _).ne' using 1
      rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
      · simp [hd]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
        rw [hk, Nat.succ_sub_one]; simp only [Nat.cast_succ, pow_succ]; field_simp [ht_pos.ne']
    have hinv : HasDerivAt (fun τ : ℝ ↦ τ⁻¹ • (y' - x')) (-(t ^ 2)⁻¹ • (y' - x')) t := by
      simpa [neg_smul] using (hasDerivAt_inv ht_pos.ne').smul_const (y' - x')
    have hφc : HasDerivAt (fun τ : ℝ ↦ φ (τ⁻¹ • (y' - x')))
        (fderiv ℝ φ (t⁻¹ • (y' - x')) (-(t ^ 2)⁻¹ • (y' - x'))) t :=
      ((hφ.contDiff.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hinv
    convert (hpow.mul hφc).mul_const (g y') using 1
    have hvec : -(t ^ 2)⁻¹ • (y' - x') = (-t⁻¹) • (t⁻¹ • (y' - x')) := by
      rw [smul_smul]; congr 1; field_simp [ht_pos.ne']
    rw [hvec, map_smul, smul_eq_mul]
    simp only [F', verticalMollifierKernel_def, pow_succ, mul_inv]; ring

/-- Jensen difference inequality for `Sobolev.scaleMollifierExt`: for `1 ≤ p` and `0 < x.2`,
`0 < y.2`, `‖u(x) - u(y)‖ₑ ^ p ≤
  ∫⁻ w', ENNReal.ofReal (φ w') * ‖g(x' + t w') - g(y' + s w')‖ₑ ^ p`. -/
theorem enorm_scaleMollifierExt_sub_rpow_le {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) {p : ℝ} (hp : 1 ≤ p) {x y : WithLp 2 (E × ℝ)}
    (hx : 0 < (WithLp.ofLp x).2) (hy : 0 < (WithLp.ofLp y).2) :
    ‖scaleMollifierExt φ g x - scaleMollifierExt φ g y‖ₑ ^ p ≤
      ∫⁻ w' : E, ENNReal.ofReal (φ w') *
        ‖g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w') -
          g ((WithLp.ofLp y).1 + (WithLp.ofLp y).2 • w')‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set μ : Measure E := volume.withDensity (fun w' ↦ ENNReal.ofReal (φ w'))
  have hφm : Measurable (fun w' : E ↦ ENNReal.ofReal (φ w')) :=
    hφ.continuous.measurable.ennreal_ofReal
  have hφ_lt : ∀ᵐ w' : E ∂volume, ENNReal.ofReal (φ w') < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hμ_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφ.integrable (.of_forall hφ.nonneg),
      hφ.integral_eq_one, ENNReal.ofReal_one]
  have hdiff_eq : scaleMollifierExt φ g x - scaleMollifierExt φ g y =
      ∫ w' : E, φ w' *
        (g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w') -
          g ((WithLp.ofLp y).1 + (WithLp.ofLp y).2 • w')) := by
    rw [scaleMollifierExt_def, scaleMollifierExt_def,
      ← integral_sub (integrable_scaleMollifierExt_integrand hφ hg _ hx)
        (integrable_scaleMollifierExt_integrand hφ hg _ hy)]
    exact integral_congr_ae (.of_forall fun w' ↦ by ring)
  set F : E → ℝ≥0∞ := fun w' ↦
    ‖g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w') -
      g ((WithLp.ofLp y).1 + (WithLp.ofLp y).2 • w')‖ₑ
  have h1 : ‖scaleMollifierExt φ g x - scaleMollifierExt φ g y‖ₑ ≤ ∫⁻ w' : E, F w' ∂μ := by
    rw [hdiff_eq]
    calc ‖∫ w' : E, φ w' *
            (g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w') -
              g ((WithLp.ofLp y).1 + (WithLp.ofLp y).2 • w'))‖ₑ
        ≤ ∫⁻ w' : E, ‖φ w' *
            (g ((WithLp.ofLp x).1 + (WithLp.ofLp x).2 • w') -
              g ((WithLp.ofLp y).1 + (WithLp.ofLp y).2 • w'))‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ w' : E, ENNReal.ofReal (φ w') * F w' :=
          lintegral_congr fun w' ↦ by rw [eNorm_mul, Real.eNorm_eq_ofReal (hφ.nonneg w')]
      _ = ∫⁻ w' : E, F w' ∂μ :=
          (lintegral_withDensity_eq_lintegral_mul_non_measurable volume hφm hφ_lt F).symm
  have h2 := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ) (u := F) hp
  rw [hμ_univ, ENNReal.one_rpow, one_mul,
    lintegral_withDensity_eq_lintegral_mul_non_measurable volume hφm hφ_lt
      (fun w' ↦ F w' ^ p)] at h2
  exact (ENNReal.rpow_le_rpow h1 hp0.le).trans h2

/-- Pointwise convergence of `Sobolev.scaleMollifierExt φ g` to `g x'` as `t → 0⁺` at every
Lebesgue point `x'` of `g`, and hence for Lebesgue-almost every `x' ∈ E`. -/
theorem tendsto_scaleMollifierExt_nhdsGT_ae {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) :
    ∀ᵐ x' : E ∂volume,
      Tendsto (fun t : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x', t)))
        (𝓝[>] 0) (𝓝 (g x')) := by
  obtain ⟨M, _, hM⟩ := exists_global_bound_of_tsupport_subset_half hφ.continuous hφ.tsupport_subset
  set ω : ℝ := volume.real (Metric.closedBall (0 : E) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : E) one_pos).ne' measure_closedBall_lt_top.ne
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure E)).ae_tendsto_average_norm_sub hg]
    with x' hx'
  have hball : Tendsto (fun t : ℝ ↦ ⨍ y' in Metric.closedBall x' t, ‖g y' - g x'‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := hx'.comp (Besicovitch.tendsto_filterAt (volume : Measure E) x')
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ (M * ω) *
      ⨍ y' in Metric.closedBall x' t, ‖g y' - g x'‖ ∂volume) ?_ (by simpa using hball.const_mul _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hsub : scaleMollifierExt φ g (WithLp.toLp 2 (x', t)) - g x' =
      (t ^ finrank ℝ E)⁻¹ * ∫ y' in Metric.closedBall x' t,
        φ (t⁻¹ • (y' - x')) * (g y' - g x') := by
    have hsub1 : scaleMollifierExt φ g (WithLp.toLp 2 (x', t)) - g x' =
        scaleMollifierExt φ (g - fun _ ↦ g x') (WithLp.toLp 2 (x', t)) := by
      rw [scaleMollifierExt_sub hφ hg (locallyIntegrable_const (g x')) ht,
        scaleMollifierExt_const hφ (g x')]
    rw [hsub1, scaleMollifierExt_eq_div_integral (x := WithLp.toLp 2 (x', t)) ht]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' ↦ ?_).symm
    have hgt : 1 / 2 < ‖t⁻¹ • (y' - x')‖ := by
      have hdist : t < ‖y' - x'‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_lt] using hy'
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have h1 : 1 < t⁻¹ * ‖y' - x'‖ := by
        calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
          _ < t⁻¹ * ‖y' - x'‖ := mul_lt_mul_of_pos_left hdist (inv_pos.mpr ht)
      linarith
    simp [hφ.eq_zero_of_norm_gt_half hgt]
  rw [norm_norm, hsub, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _))]
  have hint_ball : IntegrableOn (fun y' : E ↦ ‖g y' - g x'‖) (Metric.closedBall x' t) volume :=
    ((hg.integrableOn_isCompact (isCompact_closedBall _ _)).sub
      (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hvol_eq : volume.real (Metric.closedBall x' t) = t ^ finrank ℝ E * ω := by
    simp only [measureReal_def, Measure.addHaar_closedBall' (volume : Measure E) x' ht.le, ω,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have hnorm_le : ‖∫ y' in Metric.closedBall x' t, φ (t⁻¹ • (y' - x')) * (g y' - g x')‖ ≤
      M * ∫ y' in Metric.closedBall x' t, ‖g y' - g x'‖ := by
    calc ‖∫ y' in Metric.closedBall x' t, φ (t⁻¹ • (y' - x')) * (g y' - g x')‖
        ≤ ∫ y' in Metric.closedBall x' t, ‖φ (t⁻¹ • (y' - x')) * (g y' - g x')‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y' in Metric.closedBall x' t, M * ‖g y' - g x'‖ := by
          refine setIntegral_mono_on
            (integrable_kernel_mul_comp hφ.continuous hφ.tsupport_subset
              (hg.sub (locallyIntegrable_const (g x'))) x' ht).integrableOn.norm
            (hint_ball.const_mul M) measurableSet_closedBall fun y' _ ↦ ?_
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      _ = M * ∫ y' in Metric.closedBall x' t, ‖g y' - g x'‖ := integral_const_mul _ _
  have havg_eq : (t ^ finrank ℝ E)⁻¹ * (M * ∫ y' in Metric.closedBall x' t, ‖g y' - g x'‖) =
      M * ω * ⨍ y' in Metric.closedBall x' t, ‖g y' - g x'‖ ∂volume := by
    rw [setAverage_eq, smul_eq_mul, hvol_eq]; field_simp [ht.ne', hω_pos.ne']
  exact (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (pow_nonneg ht.le _))).trans_eq havg_eq

/-- Lower boundary trace recovery for vertically scaled `Sobolev.scaleMollifierExt`: for any
`c > 0` and any positive `η : E → ℝ`, the lower strip trace on `stripDomain 0 η` of
`(x', t) ↦ scaleMollifierExt φ g (x', c * t)` equals `g` almost everywhere. -/
theorem stripTraceLower_scaleMollifierExt_mul_ae {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) {c : ℝ} (hc : 0 < c) {η : E → ℝ} (hη : ∀ x', 0 < η x') :
    stripTraceLower (fun _ ↦ 0) η
        (fun x ↦ scaleMollifierExt φ g (WithLp.toLp 2 ((WithLp.ofLp x).1, c * (WithLp.ofLp x).2)))
      =ᵐ[volume] g := by
  filter_upwards [tendsto_scaleMollifierExt_nhdsGT_ae hφ hg] with x' hx'
  rw [stripTraceLower_def]
  let f : ℝ → ℝ := fun t ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x', c * t))
  let fExt : ℝ → ℝ := fun t ↦ if t ≤ 0 then g x' else f t
  have htend : Tendsto f (𝓝[>] 0) (𝓝 (g x')) := hx'.comp (tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [mul_zero] using ((continuous_const_mul c).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
    by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hc ht⟩)
  have hcont_ext : ContinuousOn fExt (Set.Icc 0 (η x')) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt, show fExt 0 = g x' by simp [fExt]]
      have hnhds : 𝓝[Set.Icc (0 : ℝ) (η x')] 0 ≤ pure (0 : ℝ) ⊔ 𝓝[Set.Ioi 0] 0 :=
        (nhdsWithin_mono (s := Set.Icc (0 : ℝ) (η x')) (t := insert 0 (Set.Ioi 0)) 0
          fun _ hy ↦ (eq_or_lt_of_le hy.1).imp Eq.symm id).trans_eq (nhdsWithin_insert 0 _)
      refine Tendsto.mono_left (tendsto_sup.mpr ⟨tendsto_pure_left.mpr fun _ hs ↦ by
        simp [fExt, mem_of_mem_nhds hs], htend.congr' ?_⟩) hnhds
      filter_upwards [self_mem_nhdsWithin] with s hs; simp [fExt, not_le.mpr hs]
    · have hEq : fExt =ᶠ[𝓝 t] f := by
        filter_upwards [isOpen_Ioi.mem_nhds ht0] with s hs; simp [fExt, not_le.mpr hs]
      have hopen : IsOpen {x : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp x).2} :=
        isOpen_lt continuous_const (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E ℝ))
      have hcont_at : ContinuousAt f t :=
        ((scaleMollifierExt_continuousOn_upperHalfSpace hφ hg).continuousAt
          (hopen.mem_nhds (mul_pos hc ht0))).comp
          ((WithLp.prod_continuous_toLp 2 E ℝ).comp
            (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousAt
      exact (hcont_at.congr hEq.symm).continuousWithinAt
  have hae : f =ᵐ[volume.restrict (Set.Ioo 0 (η x'))] fExt :=
    (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ by simp [fExt, not_le.mpr ht.1])
  exact (intervalTraceLeft_eq_of_continuousOn (hη x') hae hcont_ext).trans (by simp [fExt])

/-- Lower boundary trace recovery for `Sobolev.scaleMollifierExt φ g` on any lower-flat strip
`stripDomain 0 η` with `∀ x', 0 < η x'`. -/
theorem stripTraceLower_scaleMollifierExt_ae {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) {η : E → ℝ} (hη : ∀ x', 0 < η x') :
    stripTraceLower (fun _ ↦ 0) η (scaleMollifierExt φ g) =ᵐ[volume] g := by
  have h := stripTraceLower_scaleMollifierExt_mul_ae hφ hg one_pos hη
  simpa only [one_mul, Prod.mk.eta, WithLp.toLp_ofLp] using h

end RegularityAndTrace

/-! ### Lateral Increment and Vertical Derivative `L^p` Bounds -/

section LateralAndVerticalBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma zero_mean_kernel_enorm_le {ψ g : E → ℝ} (hψc : Continuous ψ)
    (hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 2)) (hψ0 : ∫ w' : E, ψ w' = 0)
    {M : ℝ} (hM : ∀ w' : E, ‖ψ w'‖ ≤ M) (hg : LocallyIntegrable g volume)
    (z' : E) {t : ℝ} (ht : 0 < t) :
    ‖∫ y' : E, ψ (t⁻¹ • (y' - z')) * g y'‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ y' in Metric.ball z' t, ‖g y' - g z'‖ₑ := by
  have hzero : ∫ y' : E, ψ (t⁻¹ • (y' - z')) * g z' = 0 := by
    rw [integral_mul_const, ← integral_add_left_eq_self (μ := (volume : Measure E))
      (fun y' : E ↦ ψ (t⁻¹ • (y' - z'))) z']
    have hsc := Measure.integral_comp_inv_smul (volume : Measure E) ψ t
    simp only [add_sub_cancel_left, smul_eq_mul] at hsc ⊢
    rw [hsc, hψ0, mul_zero, zero_mul]
  have hsub : ∫ y' : E, ψ (t⁻¹ • (y' - z')) * g y' =
      ∫ y' in Metric.ball z' t, ψ (t⁻¹ • (y' - z')) * (g y' - g z') := by
    have h1 : ∫ y' : E, ψ (t⁻¹ • (y' - z')) * g y' =
        ∫ y' : E, ψ (t⁻¹ • (y' - z')) * (g y' - g z') := by
      rw [← sub_zero (∫ y', ψ (t⁻¹ • (y' - z')) * g y'), ← hzero,
        ← integral_sub (integrable_kernel_mul_comp hψc hψs hg z' ht)
          (integrable_kernel_mul_comp hψc hψs (locallyIntegrable_const (g z')) z' ht)]
      exact integral_congr_ae (.of_forall fun y' ↦ by ring)
    rw [h1]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' ↦ ?_).symm
    have hle : t ≤ ‖y' - z'‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy'
    have hgt : 1 / 2 < ‖t⁻¹ • (y' - z')‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have h1' : 1 ≤ t⁻¹ * ‖y' - z'‖ := by
        calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
          _ ≤ t⁻¹ * ‖y' - z'‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
      linarith
    have h0 : ψ (t⁻¹ • (y' - z')) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have hle' : ‖t⁻¹ • (y' - z')‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using hψs h
      linarith
    rw [h0, zero_mul]
  rw [hsub]
  calc ‖∫ y' in Metric.ball z' t, ψ (t⁻¹ • (y' - z')) * (g y' - g z')‖ₑ
      ≤ ∫⁻ y' in Metric.ball z' t, ‖ψ (t⁻¹ • (y' - z')) * (g y' - g z')‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y' in Metric.ball z' t, ENNReal.ofReal M * ‖g y' - g z'‖ₑ :=
        lintegral_mono fun y' ↦ by
          rw [eNorm_mul]; refine mul_le_mul_left ?_ _
          rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hM _)
    _ = ENNReal.ofReal M * ∫⁻ y' in Metric.ball z' t, ‖g y' - g z'‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma volume_ball_eq_ofReal (z' : E) {t : ℝ} (ht : 0 < t) :
    volume (Metric.ball z' t) =
      ENNReal.ofReal (t ^ finrank ℝ E * volume.real (Metric.ball (0 : E) 1)) := by
  rw [Measure.addHaar_ball_of_pos volume z' ht, ENNReal.ofReal_mul (pow_nonneg ht.le _),
    measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma scaling_coeff_le {t M ω p : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hω : 0 < ω)
    (hp : 0 < p) (d : ℕ) :
    ENNReal.ofReal ((t ^ (d + 1))⁻¹ * M) ^ p * ENNReal.ofReal (t ^ d * ω) ^ (p - 1) ≤
      ENNReal.ofReal (M ^ p * ω ^ (p - 1) + 1) / ENNReal.ofReal t ^ (p + (d : ℝ)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos ht _) hω),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have halg : ((t ^ (d + 1))⁻¹ * M) ^ p * (t ^ d * ω) ^ (p - 1) =
      (M ^ p * ω ^ (p - 1)) / t ^ (p + (d : ℝ)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg ht.le _)) hM,
      Real.inv_rpow (pow_nonneg ht.le _), Real.mul_rpow (pow_nonneg ht.le _) hω.le,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le]
    have hexp : -(((d + 1 : ℕ) : ℝ) * p) + (d : ℝ) * (p - 1) = -(p + (d : ℝ)) := by
      push_cast; ring
    calc t ^ (-(((d + 1 : ℕ) : ℝ) * p)) * M ^ p * (t ^ ((d : ℝ) * (p - 1)) * ω ^ (p - 1))
        = (t ^ (-(((d + 1 : ℕ) : ℝ) * p)) * t ^ ((d : ℝ) * (p - 1))) * (M ^ p * ω ^ (p - 1)) := by
          ring
      _ = t ^ (-(p + (d : ℝ))) * (M ^ p * ω ^ (p - 1)) := by rw [← Real.rpow_add ht, hexp]
      _ = M ^ p * ω ^ (p - 1) * t ^ (-(p + (d : ℝ))) := mul_comm _ _
  rw [halg]
  exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos ht _).le

/-- `L^p` vertical derivative bound for `Sobolev.scaleMollifierExt`: there exists `C > 0`
(depending only on `d`, `p`, and `φ`) such that for all `g ∈ L¹_loc(E)`, `x' ∈ E`, and `t > 0`,
`‖∂_t u(x', t)‖ₑ ^ p ≤ (C / t ^ (p + d)) * ∫⁻ y' in ball x' t, ‖g y' - g x'‖ₑ ^ p`. -/
theorem exists_enorm_deriv_scaleMollifierExt_rpow_le {φ : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ {g : E → ℝ}, LocallyIntegrable g volume → ∀ (x' : E) {t : ℝ}, 0 < t →
      ‖deriv (fun τ : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x', τ))) t‖ₑ ^ p ≤
        (ENNReal.ofReal C / ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) *
          ∫⁻ y' in Metric.ball x' t, ‖g y' - g x'‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨M, hM0, hM⟩ := exists_global_bound_of_tsupport_subset_half
    hφ.continuous_verticalMollifierKernel hφ.tsupport_verticalMollifierKernel_subset
  set ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  refine ⟨M ^ p * ω ^ (p - 1) + 1, by positivity, fun {g} hg x' {t} ht ↦ ?_⟩
  rw [(scaleMollifierExt_hasDerivAt_vertical hφ hg x' ht).deriv, eNorm_mul, eNorm_neg,
    Real.eNorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg ht.le _))]
  have h1 := zero_mean_kernel_enorm_le hφ.continuous_verticalMollifierKernel
    hφ.tsupport_verticalMollifierKernel_subset hφ.integral_verticalMollifierKernel_eq_zero
    hM hg x' ht
  have hholder := rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Metric.ball x' t)) (u := fun y' ↦ ‖g y' - g x'‖ₑ) hp
  rw [Measure.restrict_apply_univ, volume_ball_eq_ofReal x' ht] at hholder
  calc (ENNReal.ofReal (t ^ (finrank ℝ E + 1))⁻¹ *
          ‖∫ y' : E, verticalMollifierKernel φ (t⁻¹ • (y' - x')) * g y'‖ₑ) ^ p
      ≤ ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
          (∫⁻ y' in Metric.ball x' t, ‖g y' - g x'‖ₑ) ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ht.le _)), mul_assoc]
        exact ENNReal.rpow_le_rpow (mul_le_mul_right h1 _) hp0.le
    _ ≤ (ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
          ENNReal.ofReal (t ^ finrank ℝ E * ω) ^ (p - 1)) *
          ∫⁻ y' in Metric.ball x' t, ‖g y' - g x'‖ₑ ^ p :=
        (mul_le_mul_right hholder _).trans_eq (by ring)
    _ ≤ (ENNReal.ofReal (M ^ p * ω ^ (p - 1) + 1) /
          ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) *
          ∫⁻ y' in Metric.ball x' t, ‖g y' - g x'‖ₑ ^ p :=
        mul_le_mul_left (scaling_coeff_le ht hM0 hω_pos hp0 (finrank ℝ E)) _

private lemma continuous_lateral_deriv_line {φ g : E → ℝ} (hφ : IsBoundaryMollifierKernel φ)
    (hg : LocallyIntegrable g volume) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w : E, ‖fderiv ℝ φ w‖ ≤ M)
    (x' hhat : E) (hhhat : ‖hhat‖ = 1) {t : ℝ} (ht : 0 < t) :
    Continuous (fun r : ℝ ↦ -(t ^ (finrank ℝ E + 1))⁻¹ *
      ∫ y' : E, fderiv ℝ φ (t⁻¹ • (y' - (x' + r • hhat))) hhat * g y') := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun r₀ ↦ ?_)
  refine continuousAt_of_dominated
    (bound := Set.indicator (Metric.closedBall (x' + r₀ • hhat) (t / 2 + 1)) fun y' ↦ M * ‖g y'‖)
    ?_ ?_ (integrable_indicator_closedBall_norm_const_mul hg (x' + r₀ • hhat) (t / 2 + 1) M) ?_
  · exact .of_forall fun r ↦ (((hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp (continuous_const.smul
        (continuous_id.sub continuous_const))).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds r₀ one_pos] with r hr
    refine .of_forall fun y' ↦ ?_
    have hr1 : |r - r₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    by_cases hmem : t⁻¹ • (y' - (x' + r • hhat)) ∈ Metric.closedBall (0 : E) (1 / 2)
    · have hy'K₀ : y' ∈ Metric.closedBall (x' + r₀ • hhat) (t / 2 + 1) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖y' - (x' + r₀ • hhat)‖ ≤ ‖y' - (x' + r • hhat)‖ + ‖(r - r₀) • hhat‖ := by
          have heq : y' - (x' + r₀ • hhat) = (y' - (x' + r • hhat)) + (r - r₀) • hhat := by
            rw [sub_smul]; abel_nf
          rw [heq]; exact norm_add_le _ _
        have hdiff : ‖(r - r₀) • hhat‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, hhhat, mul_one]; exact hr1
        linarith [norm_sub_le_half_of_inv_smul_mem ht hmem]
      rw [Set.indicator_of_mem hy'K₀, norm_mul]
      exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [hhhat, mul_one]; exact hM _)) (norm_nonneg _)
    · rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hmem (hφ.tsupport_subset h),
        zero_apply, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  · exact .of_forall fun y' ↦ ((((hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp (continuous_const.smul (continuous_const.sub
        (continuous_const.add (continuous_id.smul continuous_const))))).mul
      continuous_const).continuousAt

/-- `L^p` lateral increment bound for `Sobolev.scaleMollifierExt`: there exists `C > 0` (depending
only on `d`, `p`, and `φ`) such that for all `g ∈ L¹_loc(E)`, `x', h' ∈ E`, and `t > 0`,
`‖u(x' + h', t) - u(x', t)‖ₑ ^ p ≤ C * (‖h'‖ₑ ^ (p - 1) / t ^ (p + d)) *
  ∫⁻ r in Ioo 0 ‖h'‖, ∫⁻ y' in ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ ^ p`,
where `hhat = ‖h'‖⁻¹ • h'`. -/
theorem exists_enorm_scaleMollifierExt_lateral_rpow_le {φ : E → ℝ}
    (hφ : IsBoundaryMollifierKernel φ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ {g : E → ℝ}, LocallyIntegrable g volume → ∀ (x' h' : E) {t : ℝ}, 0 < t →
      ‖scaleMollifierExt φ g (WithLp.toLp 2 (x' + h', t)) -
          scaleMollifierExt φ g (WithLp.toLp 2 (x', t))‖ₑ ^ p ≤
        ENNReal.ofReal C *
          (‖h'‖ₑ ^ (p - 1) / ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) *
          ∫⁻ r in Set.Ioo 0 ‖h'‖,
            ∫⁻ y' in Metric.ball (x' + r • (‖h'‖⁻¹ • h')) t,
              ‖g y' - g (x' + r • (‖h'‖⁻¹ • h'))‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfderiv_supp : tsupport (fderiv ℝ φ) ⊆ Metric.closedBall (0 : E) (1 / 2) :=
    closure_minimal (fun w hw ↦ by
      by_contra hnot; exact hw (fderiv_of_notMem_tsupport ℝ fun h ↦ hnot (hφ.tsupport_subset h)))
      isClosed_closedBall
  obtain ⟨M, hM0, hM⟩ := exists_global_bound_of_tsupport_subset_half
    (hφ.contDiff.continuous_fderiv one_ne_zero) hfderiv_supp
  set ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  refine ⟨M ^ p * ω ^ (p - 1) + 1, by positivity, fun {g} hg x' h' {t} ht ↦ ?_⟩
  rcases eq_or_ne h' 0 with rfl | hh'
  · simp [ENNReal.zero_rpow_of_pos hp0]
  have hnorm_pos : 0 < ‖h'‖ := norm_pos_iff.mpr hh'
  set hhat : E := ‖h'‖⁻¹ • h'
  have hhhat_norm : ‖hhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  let γ : ℝ → ℝ := fun r ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x' + r • hhat, t))
  let γ' : ℝ → ℝ := fun r ↦ -(t ^ (finrank ℝ E + 1))⁻¹ *
    ∫ y' : E, fderiv ℝ φ (t⁻¹ • (y' - (x' + r • hhat))) hhat * g y'
  have hderiv : ∀ r : ℝ, HasDerivAt γ (γ' r) r := fun r ↦ by
    have h0 := scaleMollifierExt_hasDerivAt_lateral hφ hg (x' + r • hhat) hhat ht
    have hcomp := (show HasDerivAt
      (fun τ : ℝ ↦ scaleMollifierExt φ g (WithLp.toLp 2 (x' + r • hhat + τ • hhat, t)))
      (γ' r) (r - r) by dsimp only [γ']; simpa [sub_self] using h0).comp_sub_const r r
    convert hcomp using 1
    ext τ; dsimp [γ]; congr 3; rw [sub_smul]; abel_nf
  have hftc : scaleMollifierExt φ g (WithLp.toLp 2 (x' + h', t)) -
      scaleMollifierExt φ g (WithLp.toLp 2 (x', t)) = ∫ r in Set.Ioo 0 ‖h'‖, γ' r := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := γ) (f' := γ')
      (a := 0) (b := ‖h'‖) (fun r _ ↦ hderiv r)
      ((continuous_lateral_deriv_line hφ hg hM0 hM x' hhat hhhat_norm ht).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hnorm_pos.le, integral_Ioc_eq_integral_Ioo] at h1
    have hγh : γ ‖h'‖ = scaleMollifierExt φ g (WithLp.toLp 2 (x' + h', t)) := by
      simp [γ, hhat, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hγ0 : γ 0 = scaleMollifierExt φ g (WithLp.toLp 2 (x', t)) := by simp [γ]
    rw [← hγh, ← hγ0, h1]
  have hDF_cont : Continuous (fun w' : E ↦ fderiv ℝ φ w' hhat) :=
    (hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDF_supp : tsupport (fun w' : E ↦ fderiv ℝ φ w' hhat) ⊆ Metric.closedBall 0 (1 / 2) :=
    closure_minimal (fun w' hw' ↦ by
      by_contra hnot
      exact hw' (by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hnot (hφ.tsupport_subset h)]))
      isClosed_closedBall
  have hDF_bound : ∀ w' : E, ‖fderiv ℝ φ w' hhat‖ ≤ M := fun w' ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hhhat_norm, mul_one]; exact hM _)
  have hlin_le : ‖scaleMollifierExt φ g (WithLp.toLp 2 (x' + h', t)) -
        scaleMollifierExt φ g (WithLp.toLp 2 (x', t))‖ₑ ≤
      ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) *
        ∫⁻ r in Set.Ioo 0 ‖h'‖,
          ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ := by
    rw [hftc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun r ↦ ?_)
    dsimp only [γ']
    rw [eNorm_mul, eNorm_neg, Real.eNorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg ht.le _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ht.le _)), mul_assoc]
    exact mul_le_mul_right (zero_mean_kernel_enorm_le hDF_cont hDF_supp
      (hφ.integral_fderiv_apply_eq_zero hhat) hDF_bound hg (x' + r • hhat) ht) _
  have hr_holder := rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Set.Ioo 0 ‖h'‖))
    (u := fun r ↦ ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ) hp
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ← Real.eNorm_eq_ofReal (norm_nonneg h'), eNorm_norm] at hr_holder
  have hdouble : (∫⁻ r in Set.Ioo 0 ‖h'‖,
        ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ) ^ p ≤
      ‖h'‖ₑ ^ (p - 1) * ENNReal.ofReal (t ^ finrank ℝ E * ω) ^ (p - 1) *
        ∫⁻ r in Set.Ioo 0 ‖h'‖,
          ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ ^ p := by
    refine hr_holder.trans ?_
    rw [mul_assoc, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
    refine mul_le_mul_right (lintegral_mono fun r ↦ ?_) _
    have hh := rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict (Metric.ball (x' + r • hhat) t))
      (u := fun y' ↦ ‖g y' - g (x' + r • hhat)‖ₑ) hp
    rwa [Measure.restrict_apply_univ, volume_ball_eq_ofReal _ ht] at hh
  have hcoeff : ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
        (‖h'‖ₑ ^ (p - 1) * ENNReal.ofReal (t ^ finrank ℝ E * ω) ^ (p - 1)) ≤
      ENNReal.ofReal (M ^ p * ω ^ (p - 1) + 1) *
        (‖h'‖ₑ ^ (p - 1) / ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) := by
    calc ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
            (‖h'‖ₑ ^ (p - 1) * ENNReal.ofReal (t ^ finrank ℝ E * ω) ^ (p - 1))
        = (ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
            ENNReal.ofReal (t ^ finrank ℝ E * ω) ^ (p - 1)) * ‖h'‖ₑ ^ (p - 1) := by ring
      _ ≤ (ENNReal.ofReal (M ^ p * ω ^ (p - 1) + 1) /
            ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) * ‖h'‖ₑ ^ (p - 1) :=
          mul_le_mul_left (scaling_coeff_le ht hM0 hω_pos hp0 (finrank ℝ E)) _
      _ = ENNReal.ofReal (M ^ p * ω ^ (p - 1) + 1) *
            (‖h'‖ₑ ^ (p - 1) / ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  calc ‖scaleMollifierExt φ g (WithLp.toLp 2 (x' + h', t)) -
          scaleMollifierExt φ g (WithLp.toLp 2 (x', t))‖ₑ ^ p
      ≤ ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
          (∫⁻ r in Set.Ioo 0 ‖h'‖,
            ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ) ^ p :=
        (ENNReal.rpow_le_rpow hlin_le hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
    _ ≤ (ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) ^ p *
          (‖h'‖ₑ ^ (p - 1) * ENNReal.ofReal (t ^ finrank ℝ E * ω) ^ (p - 1))) *
          ∫⁻ r in Set.Ioo 0 ‖h'‖,
            ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ ^ p :=
        (mul_le_mul_right hdouble _).trans_eq (by ring)
    _ ≤ ENNReal.ofReal (M ^ p * ω ^ (p - 1) + 1) *
          (‖h'‖ₑ ^ (p - 1) / ENNReal.ofReal t ^ (p + (finrank ℝ E : ℝ))) *
          ∫⁻ r in Set.Ioo 0 ‖h'‖,
            ∫⁻ y' in Metric.ball (x' + r • hhat) t, ‖g y' - g (x' + r • hhat)‖ₑ ^ p :=
        mul_le_mul_left hcoeff _

end LateralAndVerticalBounds

/-! ### 1D Vertical Fractional Difference Bound via Weighted Hardy's Inequality -/

section VerticalHardy

private lemma lintegral_Ioo_rpow_eq {a α : ℝ} (ha : 0 < a) (hα : -1 < α) :
    ∫⁻ r in Set.Ioo 0 a, ENNReal.ofReal r ^ α = ENNReal.ofReal (a ^ (α + 1) / (α + 1)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ α) (Set.Ioc 0 a) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hα).1
  have h1 : ∫⁻ r in Set.Ioo 0 a, ENNReal.ofReal r ^ α =
      ∫⁻ r in Set.Ioc 0 a, ENNReal.ofReal (r ^ α) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_rpow_of_pos hr.1
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ Real.rpow_nonneg hr.1.le _)),
    ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hα),
    Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ioo_rpow_le_Ioi {r b α : ℝ} (hr : 0 < r) (hα : α < -1) :
    ∫⁻ t in Set.Ioo r b, ENNReal.ofReal t ^ α ≤
      ENNReal.ofReal (r ^ (α + 1) / (-(α + 1))) := by
  calc ∫⁻ t in Set.Ioo r b, ENNReal.ofReal t ^ α
      ≤ ∫⁻ t in Set.Ioi r, ENNReal.ofReal t ^ α := lintegral_mono_set fun _ ht ↦ ht.1
    _ = ∫⁻ t in Set.Ioi r, ENNReal.ofReal (t ^ α) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_rpow_of_pos (hr.trans ht)
    _ = ENNReal.ofReal (∫ t in Set.Ioi r, t ^ α) :=
        (ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hα hr)
          ((ae_restrict_iff' measurableSet_Ioi).2
            (.of_forall fun t ht ↦ Real.rpow_nonneg (hr.trans ht).le _))).symm
    _ = ENNReal.ofReal (r ^ (α + 1) / (-(α + 1))) := by
        rw [integral_Ioi_rpow_of_lt hα hr, div_neg, neg_div]

private lemma tonelli_triangle_Ioo {b : ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ t in Set.Ioo 0 b, f t * ∫⁻ r in Set.Ioo 0 t, g r =
      ∫⁻ r in Set.Ioo 0 b, (∫⁻ t in Set.Ioo r b, f t) * g r := by
  have hl : ∫⁻ t in Set.Ioo 0 b, f t * ∫⁻ r in Set.Ioo 0 t, g r =
      ∫⁻ t in Set.Ioo 0 b, ∫⁻ r in Set.Ioo 0 b, if r < t then f t * g r else 0 := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← lintegral_const_mul _ hg, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r ↦ ?_
    by_cases hrt : r < t
    · by_cases hr0 : 0 < r
      · simp [Set.indicator_of_mem, Set.mem_Ioo, hr0, hrt, hrt.trans ht.2]
      · simp [Set.mem_Ioo, hr0, hrt]
    · by_cases hr : r ∈ Set.Ioo 0 b <;> simp [Set.mem_Ioo, hrt, hr]
  rw [hl]
  have hmeas : Measurable (Function.uncurry fun t r : ℝ ↦ if r < t then f t * g r else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [← lintegral_mul_const _ hf, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases hrt : r < t
  · by_cases htb : t < b
    · simp [Set.mem_Ioo, hr.1.trans hrt, hrt, htb]
    · simp [Set.mem_Ioo, hrt, htb]
  · by_cases ht : t ∈ Set.Ioo 0 b <;> simp [Set.mem_Ioo, hrt, ht]

private lemma lintegral_Ioo_hardy_step {b s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t in Set.Ioo 0 b, (∫⁻ r in Set.Ioo 0 t, h r) ^ p / ENNReal.ofReal t ^ (1 + s * p) ≤
      ENNReal.ofReal ((2 / s) ^ p) *
        ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * h r ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hrew : ∫⁻ t in Set.Ioo 0 b, (∫⁻ r in Set.Ioo 0 t, h r) ^ (1 : ℝ) /
          ENNReal.ofReal t ^ (1 + s * 1) =
        ∫⁻ t in Set.Ioo 0 b, ENNReal.ofReal t ^ (-(1 + s)) * ∫⁻ r in Set.Ioo 0 t, h r :=
      setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [ENNReal.rpow_one, mul_one, div_eq_mul_inv, mul_comm, ENNReal.rpow_neg]
    rw [hrew, tonelli_triangle_Ioo ((ENNReal.measurable_ofReal).pow_const _) hh]
    simp only [mul_one, sub_self, zero_sub, ENNReal.rpow_one]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun r hr ↦ ?_)
    rw [← mul_assoc]; refine mul_le_mul_left ?_ _
    have hbnd := lintegral_Ioo_rpow_le_Ioi (b := b) hr.1 (α := -(1 + s)) (by linarith)
    rw [show -(1 + s) + 1 = -s by ring, neg_neg] at hbnd
    refine hbnd.trans ?_
    rw [ENNReal.ofReal_rpow_of_pos hr.1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one, div_eq_mul_inv, mul_comm (r ^ (-s)), ← one_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hs.le)
      (Real.rpow_nonneg hr.1.le _)
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']; ring⟩
    have hq_pos : 0 < q := hpq.symm.pos
    have hq_ge : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
    set γ : ℝ := 1 / q - s / 2
    have h1_sub : 1 - γ * q = s * q / 2 := by dsimp [γ]; field_simp [hq_pos.ne']; ring
    have hγq_lt : -1 < -(γ * q) := by linarith [show 0 < s * q / 2 by positivity]
    have hqp_eq : 1 / q * p = p - 1 := by dsimp [q]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    have hγp : γ * p = p - 1 - s * p / 2 := by dsimp [γ]; linarith
    have hholder_t : ∀ t ∈ Set.Ioo 0 b,
        (∫⁻ r in Set.Ioo 0 t, h r) ^ p ≤
          ENNReal.ofReal ((2 / (s * q)) ^ (p - 1)) * ENNReal.ofReal t ^ (s * p / 2) *
            ∫⁻ r in Set.Ioo 0 t, ENNReal.ofReal r ^ (p - 1 - s * p / 2) * h r ^ p := by
      intro t ht
      have hfactor : ∫⁻ r in Set.Ioo 0 t, h r =
          ∫⁻ r in Set.Ioo 0 t, (ENNReal.ofReal r ^ (-γ)) * (ENNReal.ofReal r ^ γ * h r) :=
        setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr.1).ne'
            ENNReal.ofReal_ne_top, neg_add_cancel, ENNReal.rpow_zero, one_mul]
      rw [hfactor]
      have hpow_hol := ENNReal.rpow_le_rpow
        (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo 0 t)) hpq.symm
          ((ENNReal.measurable_ofReal).pow_const (-γ)).aemeasurable
          (((ENNReal.measurable_ofReal).pow_const γ).mul hh).aemeasurable) hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow_hol
      have h1 : (∫⁻ r in Set.Ioo 0 t, (ENNReal.ofReal r ^ (-γ)) ^ q) ^ (1 / q * p) =
          ENNReal.ofReal ((2 / (s * q)) ^ (p - 1)) * ENNReal.ofReal t ^ (s * p / 2) := by
        have hint_r : ∫⁻ r in Set.Ioo 0 t, (ENNReal.ofReal r ^ (-γ)) ^ q =
            ENNReal.ofReal (t ^ (s * q / 2) / (s * q / 2)) := by
          rw [setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              rw [← ENNReal.rpow_mul, neg_mul],
            lintegral_Ioo_rpow_eq ht.1 hγq_lt, show -(γ * q) + 1 = s * q / 2 by linarith]
        have hpos_div : 0 < t ^ (s * q / 2) / (s * q / 2) :=
          div_pos (Real.rpow_pos_of_pos ht.1 _) (by positivity)
        rw [hint_r, hqp_eq, ENNReal.ofReal_rpow_of_pos hpos_div,
          ENNReal.ofReal_rpow_of_pos ht.1, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (by positivity),
          ← Real.rpow_mul ht.1.le, mul_comm,
          show (s * q / 2)⁻¹ = 2 / (s * q) by field_simp,
          show s * q / 2 * (p - 1) = s * p / 2 by dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']]
      have h2 : ∫⁻ r in Set.Ioo 0 t, (((fun x ↦ ENNReal.ofReal x ^ γ) * h) r) ^ p =
          ∫⁻ r in Set.Ioo 0 t, ENNReal.ofReal r ^ (p - 1 - s * p / 2) * h r ^ p :=
        setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          simp only [Pi.mul_apply]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hγp]
      simpa only [Pi.mul_apply] using hpow_hol.trans_eq (by rw [h1, h2])
    have hstep1 : ∫⁻ t in Set.Ioo 0 b,
          (∫⁻ r in Set.Ioo 0 t, h r) ^ p / ENNReal.ofReal t ^ (1 + s * p) ≤
        ENNReal.ofReal ((2 / (s * q)) ^ (p - 1)) *
          ∫⁻ t in Set.Ioo 0 b, ENNReal.ofReal t ^ (-(1 + s * p / 2)) *
            ∫⁻ r in Set.Ioo 0 t, ENNReal.ofReal r ^ (p - 1 - s * p / 2) * h r ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
      refine (ENNReal.div_le_div_right (hholder_t t ht) _).trans_eq ?_
      have hcombine : ENNReal.ofReal t ^ (s * p / 2) * (ENNReal.ofReal t ^ (1 + s * p))⁻¹ =
          ENNReal.ofReal t ^ (-(1 + s * p / 2)) := by
        rw [← ENNReal.rpow_neg,
          ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht.1).ne' ENNReal.ofReal_ne_top]
        congr 1; ring
      rw [div_eq_mul_inv, ← hcombine]; ring
    have htonelli := tonelli_triangle_Ioo (b := b)
      (f := fun t : ℝ ↦ ENNReal.ofReal t ^ (-(1 + s * p / 2)))
      (g := fun r : ℝ ↦ ENNReal.ofReal r ^ (p - 1 - s * p / 2) * h r ^ p)
      ((ENNReal.measurable_ofReal).pow_const _)
      (((ENNReal.measurable_ofReal).pow_const _).mul (hh.pow_const _))
    have hstep2 : ∫⁻ r in Set.Ioo 0 b,
          (∫⁻ t in Set.Ioo r b, ENNReal.ofReal t ^ (-(1 + s * p / 2))) *
            (ENNReal.ofReal r ^ (p - 1 - s * p / 2) * h r ^ p) ≤
        ENNReal.ofReal (2 / (s * p)) *
          ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * h r ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun r hr ↦ ?_)
      have hsp2 : 0 < s * p / 2 := by positivity
      have hbnd := lintegral_Ioo_rpow_le_Ioi (b := b) hr.1 (α := -(1 + s * p / 2)) (by linarith)
      rw [show -(1 + s * p / 2) + 1 = -(s * p / 2) by ring, neg_neg] at hbnd
      refine (mul_le_mul_left hbnd _).trans_eq ?_
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _),
        ← ENNReal.ofReal_rpow_of_pos hr.1, show (s * p / 2)⁻¹ = 2 / (s * p) by field_simp,
        mul_comm (ENNReal.ofReal r ^ _), mul_assoc, ← mul_assoc (ENNReal.ofReal r ^ _),
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr.1).ne' ENNReal.ofReal_ne_top]
      congr 2; congr 1; ring
    have hconst : (2 / (s * q)) ^ (p - 1) * (2 / (s * p)) ≤ (2 / s) ^ p := by
      have h1 : 2 / (s * q) ≤ 2 / s :=
        div_le_div_of_nonneg_left zero_le_two hs (le_mul_of_one_le_right hs.le hq_ge)
      have h2 : 2 / (s * p) ≤ 2 / s :=
        div_le_div_of_nonneg_left zero_le_two hs (le_mul_of_one_le_right hs.le hp)
      calc (2 / (s * q)) ^ (p - 1) * (2 / (s * p))
          ≤ (2 / s) ^ (p - 1) * (2 / s) :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) h1 (by linarith)) h2
              (by positivity) (by positivity)
        _ = (2 / s) ^ p := by
            conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by positivity),
              Real.rpow_one]
    calc ∫⁻ t in Set.Ioo 0 b, (∫⁻ r in Set.Ioo 0 t, h r) ^ p / ENNReal.ofReal t ^ (1 + s * p)
        ≤ ENNReal.ofReal ((2 / (s * q)) ^ (p - 1) * (2 / (s * p))) *
            ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * h r ^ p := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          exact hstep1.trans (by rw [htonelli]; exact mul_le_mul_right hstep2 _)
      _ ≤ ENNReal.ofReal ((2 / s) ^ p) *
            ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * h r ^ p :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _

/-- **1D vertical fractional difference bound via weighted Hardy's inequality**: for `0 < s < 1`
and `1 ≤ p`, there exists `C > 0` depending only on `s` and `p` (independent of `b > 0`) such
that for every `b > 0` and every `C¹` function `f` on `(0, 2 * b)`,
`∫⁻ x in Ioo 0 b, ∫⁻ t in Ioo 0 b, ‖f (x + t) - f x‖ₑ ^ p / t ^ (1 + s * p) ≤
  C * ∫⁻ y in Ioo 0 (2 * b), y ^ (p - s * p) * ‖deriv f y‖ₑ ^ p`. -/
theorem exists_lintegral_Ioo_sub_rpow_div_le_deriv {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ {b : ℝ}, 0 < b → ∀ {f : ℝ → ℝ},
      (∀ t ∈ Set.Ioo 0 (2 * b), HasDerivAt f (deriv f t) t) →
      ContinuousOn (deriv f) (Set.Ioo 0 (2 * b)) →
      ∫⁻ x in Set.Ioo 0 b, ∫⁻ t in Set.Ioo 0 b,
          ‖f (x + t) - f x‖ₑ ^ p / ENNReal.ofReal t ^ (1 + s * p) ≤
        ENNReal.ofReal C *
          ∫⁻ y in Set.Ioo 0 (2 * b), ENNReal.ofReal y ^ (p - s * p) * ‖deriv f y‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  refine ⟨(2 / s) ^ p / (p * (1 - s)), by positivity, fun {b} hb {f} hderiv hcont ↦ ?_⟩
  let g : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioo 0 (2 * b)) fun y ↦ ‖deriv f y‖ₑ
  have hg_meas : Measurable g := by
    classical
    have hpw : g = Set.piecewise (Set.Ioo 0 (2 * b)) (fun y ↦ ‖deriv f y‖ₑ) 0 := by
      ext y; by_cases hy : y ∈ Set.Ioo 0 (2 * b) <;> simp [g, Set.piecewise, hy]
    rw [hpw]
    exact ContinuousOn.measurable_piecewise (continuous_eNorm.comp_continuousOn hcont)
      continuousOn_const measurableSet_Ioo
  have hftc : ∀ x ∈ Set.Ioo 0 b, ∀ t ∈ Set.Ioo 0 b,
      ‖f (x + t) - f x‖ₑ ≤ ∫⁻ r in Set.Ioo 0 t, g (x + r) := by
    intro x hx t ht
    have hsub : Set.uIcc x (x + t) ⊆ Set.Ioo 0 (2 * b) := by
      rw [Set.uIcc_of_le (by linarith [ht.1])]
      intro y hy; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, ht.2, hy.2]⟩
    have hftc_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := deriv f)
      (a := x) (b := x + t) (fun y hy ↦ hderiv y (hsub hy)) ((hcont.mono hsub).intervalIntegrable)
    rw [intervalIntegral.integral_of_le (by linarith [ht.1]), integral_Ioc_eq_integral_Ioo]
      at hftc_eq
    rw [← hftc_eq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_left_eq_self (μ := volume) _ x]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ Set.Ioo 0 t
    · have hxr1 : x + r ∈ Set.Ioo x (x + t) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hxr2 : x + r ∈ Set.Ioo 0 (2 * b) :=
        ⟨by linarith [hx.1, hr.1], by linarith [hx.2, ht.2, hr.2]⟩
      simp [g, Set.indicator_of_mem hr, Set.indicator_of_mem hxr1, Set.indicator_of_mem hxr2]
    · have hxr1 : x + r ∉ Set.Ioo x (x + t) := fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hxr1]
  have houter : ∫⁻ x in Set.Ioo 0 b, ∫⁻ t in Set.Ioo 0 b,
        ‖f (x + t) - f x‖ₑ ^ p / ENNReal.ofReal t ^ (1 + s * p) ≤
      ENNReal.ofReal ((2 / s) ^ p) * ∫⁻ x in Set.Ioo 0 b,
        ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * g (x + r) ^ p := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun x hx ↦ ?_)
    have h1 : ∫⁻ t in Set.Ioo 0 b, ‖f (x + t) - f x‖ₑ ^ p / ENNReal.ofReal t ^ (1 + s * p) ≤
        ∫⁻ t in Set.Ioo 0 b,
          (∫⁻ r in Set.Ioo 0 t, g (x + r)) ^ p / ENNReal.ofReal t ^ (1 + s * p) :=
      setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦
        ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (hftc x hx t ht) hp0.le) _)
    exact h1.trans (lintegral_Ioo_hardy_step hs0 hp (hg_meas.comp (measurable_const_add x)))
  have hsub_y : ∫⁻ x in Set.Ioo 0 b,
        ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * g (x + r) ^ p ≤
      ∫⁻ y in Set.Ioo 0 (2 * b),
        (∫⁻ x in Set.Ioo 0 y, ENNReal.ofReal (y - x) ^ (p - 1 - s * p)) * g y ^ p := by
    have hl : ∀ x ∈ Set.Ioo 0 b,
        ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * g (x + r) ^ p ≤
          ∫⁻ y in Set.Ioo 0 (2 * b),
            if x < y then ENNReal.ofReal (y - x) ^ (p - 1 - s * p) * g y ^ p else 0 := by
      intro x hx
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      conv_rhs => rw [← lintegral_add_left_eq_self (μ := volume) _ x]
      refine lintegral_mono fun r ↦ ?_
      by_cases hr : r ∈ Set.Ioo 0 b
      · have hxr : x + r ∈ Set.Ioo 0 (2 * b) :=
          ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩
        simp [Set.indicator_of_mem hr, Set.indicator_of_mem hxr, hr.1]
      · simp [Set.indicator_of_notMem hr]
    have hmeas : Measurable (Function.uncurry fun x y : ℝ ↦
        if x < y then ENNReal.ofReal (y - x) ^ (p - 1 - s * p) * g y ^ p else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((((measurable_snd.sub measurable_fst).ennreal_ofReal).pow_const _).mul
          ((hg_meas.comp measurable_snd).pow_const _)) measurable_const
    calc ∫⁻ x in Set.Ioo 0 b,
            ∫⁻ r in Set.Ioo 0 b, ENNReal.ofReal r ^ (p - 1 - s * p) * g (x + r) ^ p
        ≤ ∫⁻ x in Set.Ioo 0 b, ∫⁻ y in Set.Ioo 0 (2 * b),
            if x < y then ENNReal.ofReal (y - x) ^ (p - 1 - s * p) * g y ^ p else 0 :=
          setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hl)
      _ = ∫⁻ y in Set.Ioo 0 (2 * b), ∫⁻ x in Set.Ioo 0 b,
            if x < y then ENNReal.ofReal (y - x) ^ (p - 1 - s * p) * g y ^ p else 0 :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ y in Set.Ioo 0 (2 * b),
            (∫⁻ x in Set.Ioo 0 y, ENNReal.ofReal (y - x) ^ (p - 1 - s * p)) * g y ^ p := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun y hy ↦ ?_)
          have hmf : Measurable (fun x : ℝ ↦ ENNReal.ofReal (y - x) ^ (p - 1 - s * p)) :=
            ((measurable_const.sub measurable_id).ennreal_ofReal).pow_const _
          rw [← lintegral_mul_const _ hmf, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Set.Ioo 0 b
          · by_cases hxy : x < y
            · have hxy_mem : x ∈ Set.Ioo 0 y := ⟨hx.1, hxy⟩
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxy_mem,
                ite_eq_left_iff.mpr (by tauto)]
            · simp [Set.indicator_of_mem hx, hxy]
          · simp [Set.indicator_of_notMem hx]
  have hinner_y : ∀ y ∈ Set.Ioo 0 (2 * b),
      ∫⁻ x in Set.Ioo 0 y, ENNReal.ofReal (y - x) ^ (p - 1 - s * p) =
        ENNReal.ofReal (1 / (p * (1 - s))) * ENNReal.ofReal y ^ (p - s * p) := by
    intro y hy
    have hrev : ∫⁻ x in Set.Ioo 0 y, ENNReal.ofReal (y - x) ^ (p - 1 - s * p) =
        ∫⁻ u in Set.Ioo 0 y, ENNReal.ofReal u ^ (p - 1 - s * p) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_sub_left_eq_self (μ := volume) _ y]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo 0 y
      · have hyu : y - u ∈ Set.Ioo 0 y := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hyu]
      · have hyu : y - u ∉ Set.Ioo 0 y := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hyu]
    have hgt : -1 < p - 1 - s * p := by nlinarith
    rw [hrev, lintegral_Ioo_rpow_eq hy.1 hgt,
      show p - 1 - s * p + 1 = p - s * p by ring,
      show p - s * p = p * (1 - s) by ring, div_eq_mul_inv, mul_comm,
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hy.1, one_div]
  calc ∫⁻ x in Set.Ioo 0 b, ∫⁻ t in Set.Ioo 0 b,
          ‖f (x + t) - f x‖ₑ ^ p / ENNReal.ofReal t ^ (1 + s * p)
      ≤ ENNReal.ofReal ((2 / s) ^ p) * ∫⁻ y in Set.Ioo 0 (2 * b),
          (∫⁻ x in Set.Ioo 0 y, ENNReal.ofReal (y - x) ^ (p - 1 - s * p)) * g y ^ p :=
        houter.trans (mul_le_mul_right hsub_y _)
    _ = ENNReal.ofReal ((2 / s) ^ p) * ∫⁻ y in Set.Ioo 0 (2 * b),
          ENNReal.ofReal (1 / (p * (1 - s))) *
            (ENNReal.ofReal y ^ (p - s * p) * ‖deriv f y‖ₑ ^ p) := by
        congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        rw [hinner_y y hy, mul_assoc]; simp [g, Set.indicator_of_mem hy]
    _ = ENNReal.ofReal ((2 / s) ^ p / (p * (1 - s))) *
          ∫⁻ y in Set.Ioo 0 (2 * b), ENNReal.ofReal y ^ (p - s * p) * ‖deriv f y‖ₑ ^ p := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_one_div]

/-- Symmetric Gagliardo energy corollary of the 1D vertical weighted Hardy difference bound on
`(0, b)`: for `0 < s < 1` and `1 ≤ p`, there exists `C > 0` depending only on `s` and `p`
(independent of `b > 0`) such that for every `b > 0` and every `C¹` function `f` on `(0, 2 * b)`,
`gagliardoEnergy p s (Ioo 0 b) f ≤`
`C * ∫⁻ y in Ioo 0 (2 * b), y ^ (p - s * p) * ‖deriv f y‖ₑ ^ p`. -/
theorem gagliardoEnergy_Ioo_le_deriv {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ {b : ℝ}, 0 < b → ∀ {f : ℝ → ℝ},
      (∀ t ∈ Set.Ioo 0 (2 * b), HasDerivAt f (deriv f t) t) →
      ContinuousOn (deriv f) (Set.Ioo 0 (2 * b)) →
      gagliardoEnergy p s (Set.Ioo 0 b) f ≤
        ENNReal.ofReal C *
          ∫⁻ y in Set.Ioo 0 (2 * b), ENNReal.ofReal y ^ (p - s * p) * ‖deriv f y‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₀, hC₀, hbound⟩ := exists_lintegral_Ioo_sub_rpow_div_le_deriv hs0 hs1 hp
  refine ⟨2 * C₀, by positivity, fun {b} hb {f} hderiv hcont ↦ ?_⟩
  let f₀ : ℝ → ℝ := Set.indicator (Set.Ioo 0 b) f
  have hf₀_meas : Measurable f₀ := by
    classical
    have hcont_f : ContinuousOn f (Set.Ioo 0 b) :=
      fun t ht ↦ (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    have hpw : f₀ = Set.piecewise (Set.Ioo 0 b) f 0 := by
      ext y; by_cases hy : y ∈ Set.Ioo 0 b <;> simp [f₀, Set.piecewise, hy]
    rw [hpw]; exact ContinuousOn.measurable_piecewise hcont_f continuousOn_const measurableSet_Ioo
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ‖f₀ x - f₀ y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s)
  have hK_symm : ∀ x y : ℝ, K x y = K y x := fun x y ↦ by simp only [K, eNorm_sub_rev]
  have hK_meas : Measurable (Function.uncurry K) :=
    ((((hf₀_meas.comp measurable_fst).sub (hf₀_meas.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hU_meas : Measurable (Function.uncurry fun x y : ℝ ↦ if x < y then K x y else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hK_meas measurable_const
  have hL_meas : Measurable (Function.uncurry fun x y : ℝ ↦ if y < x then K x y else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hK_meas measurable_const
  have hsplit : gagliardoEnergy p s (Set.Ioo 0 b) f =
      (∫⁻ x in Set.Ioo 0 b, ∫⁻ y in Set.Ioo 0 b, if x < y then K x y else 0) +
      (∫⁻ x in Set.Ioo 0 b, ∫⁻ y in Set.Ioo 0 b, if y < x then K x y else 0) := by
    rw [gagliardoEnergy_def]
    have hpt : ∀ x ∈ Set.Ioo 0 b,
        ∫⁻ y in Set.Ioo 0 b, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ ((finrank ℝ ℝ : ℝ) + p * s) =
          (∫⁻ y in Set.Ioo 0 b, if x < y then K x y else 0) +
          (∫⁻ y in Set.Ioo 0 b, if y < x then K x y else 0) := by
      intro x hx
      have hmx : Measurable (fun y : ℝ ↦ if x < y then K x y else 0) :=
        hU_meas.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_add_left hmx]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp only [Module.finrank_self, Nat.cast_one]
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [K, f₀, Set.indicator_of_mem hx, Set.indicator_of_mem hy, hlt, hlt.not_gt]
      · simp [K, ENNReal.zero_rpow_of_pos hp0]
      · simp [K, f₀, Set.indicator_of_mem hx, Set.indicator_of_mem hy, hgt, hgt.not_gt]
    have hm_outer : Measurable (fun x : ℝ ↦ ∫⁻ y in Set.Ioo 0 b, if x < y then K x y else 0) :=
      hU_meas.lintegral_prod_right'
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_add_left hm_outer]
  have hlower : ∫⁻ x in Set.Ioo 0 b, ∫⁻ y in Set.Ioo 0 b, (if y < x then K x y else 0) =
      ∫⁻ x in Set.Ioo 0 b, ∫⁻ y in Set.Ioo 0 b, (if x < y then K x y else 0) := by
    rw [lintegral_lintegral_swap hL_meas.aemeasurable]
    exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
      by_cases h : y < x <;> simp [h, hK_symm]
  have hupper : ∫⁻ x in Set.Ioo 0 b, ∫⁻ y in Set.Ioo 0 b, (if x < y then K x y else 0) ≤
      ∫⁻ x in Set.Ioo 0 b, ∫⁻ t in Set.Ioo 0 b,
        ‖f (x + t) - f x‖ₑ ^ p / ENNReal.ofReal t ^ (1 + s * p) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun x hx ↦ ?_)
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_left_eq_self (μ := volume) _ x]
    refine lintegral_mono fun t ↦ ?_
    by_cases hxt : x + t ∈ Set.Ioo 0 b
    · by_cases ht0 : 0 < t
      · have ht_mem : t ∈ Set.Ioo 0 b := ⟨ht0, by linarith [hx.1, hxt.2]⟩
        have hnorm : ‖x - (x + t)‖ₑ = ENNReal.ofReal t := by
          rw [sub_add_cancel_left, eNorm_neg, Real.eNorm_eq_ofReal ht0.le]
        rw [Set.indicator_of_mem hxt, Set.indicator_of_mem ht_mem,
          ite_eq_left_iff.mpr fun h ↦ absurd ((lt_add_iff_pos_right x).mpr ht0) h]
        simp only [K, f₀, Set.indicator_of_mem hx, Set.indicator_of_mem hxt, hnorm,
          eNorm_sub_rev (f x), mul_comm p s, le_rfl]
      · simp [Set.indicator_of_mem hxt, lt_add_iff_pos_right, ht0]
    · simp [Set.indicator_of_notMem hxt]
  rw [hsplit, hlower, ← two_mul, ENNReal.ofReal_mul zero_le_two, mul_assoc]
  simpa using mul_le_mul_right (hupper.trans (hbound hb hderiv hcont)) (2 : ℝ≥0∞)

end VerticalHardy

end Sobolev
