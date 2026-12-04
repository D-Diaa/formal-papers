module

public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.Analysis.FunctionalSpaces.DifferenceBesov.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Quantitative Besov Mollifier Bounds and the Quadratic $C^2$ Commutator Estimate

This module develops smooth unit-ball mollification on finite-dimensional real inner product spaces
$E$ equipped with an additive Haar measure $\mu$, quantitative $B^{\alpha,\infty}_q$ mollifier
approximation and gradient estimates, and the Constantin–E–Titi /
Feireisl–Gwiazda–Gwiazda–Wiedemann quadratic $C^2$ commutator estimate for nonlinear compositions
$\mathbb{B} \circ w$.

## Main declarations

- `MeasureTheory.IsUnitBallMollifier`: predicate for smooth nonnegative unit-ball mollifiers
  $\zeta \in C^\infty(E, \mathbb{R})$ with $\mathrm{supp}(\zeta) \subseteq B_1(0)$ and
  $\int_E \zeta\,d\mu = 1$.
- `MeasureTheory.unitBallRadialMollifier`,
  `MeasureTheory.isUnitBallMollifier_unitBallRadialMollifier`,
  `MeasureTheory.not_isUnitBallMollifier_zero`: canonical smooth radial unit-ball mollifier for any
  additive Haar measure $\mu$ (built from `MeasureTheory.radialSmoothBump`) and witnesses.
- `MeasureTheory.mollifierScale`, `MeasureTheory.mollify`, `MeasureTheory.mollify_eq_integral_sub`,
  `MeasureTheory.contDiffAt_mollify`, `MeasureTheory.fderiv_mollify_eq_integral_sub`,
  `MeasureTheory.mollify_mem_of_convex`: rescaled kernels, local smoothing, centered Fréchet
  derivative, and preservation of closed or open convex ranges.
- `MeasureTheory.eLpNorm_mollify_sub_le`, `MeasureTheory.eLpNorm_mollify_sub_le_besov`:
  quantitative Besov approximation bound
  $\|g_\varepsilon - g\|_{L^q(D, \mu)} \le \varepsilon^\alpha
  |g|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$.
- `MeasureTheory.eLpNorm_fderiv_mollify_le`, `MeasureTheory.eLpNorm_fderiv_mollify_le_besov`:
  sharp Besov gradient bound
  $\|D(g_\varepsilon)\|_{L^q(D, \mu)} \le (\int \|D\zeta\|\,d\mu)\,\varepsilon^{\alpha - 1}
  |g|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$.
- `MeasureTheory.eLpNorm_fderiv_mollify_comp_sub_le`,
  `MeasureTheory.eLpNorm_fderiv_mollify_comp_sub_le_besov`,
  `MeasureTheory.toReal_eLpNorm_fderiv_mollify_comp_sub_le_besov`,
  `MeasureTheory.toReal_eLpNorm_fderiv_mollify_comp_sub_le_one_add_sq`,
  `MeasureTheory.exists_pos_forall_fderiv_mollify_comp_sub_le_of_isCompact_closure`,
  `MeasureTheory.fderiv_mollify_comp_sub_eq_zero_of_iteratedFDeriv_two_eq_zero`,
  `MeasureTheory.tendsto_eLpNorm_fderiv_mollify_comp_sub_zero`:
  quadratic $C^2$ commutator estimates (homogeneous, inhomogeneous $(1 + |w|^2)$, compact-closure,
  affine vanishing, and $\alpha > 1/2$ asymptotic vanishing).
-/

@[expose] public section

namespace MeasureTheory

open Set Filter Metric Topology ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Convolution

section MollifierDefinitions

variable {E F : Type*} [NormedAddCommGroup E]

/-- Canonical smooth radial unit-ball mollifier normalized against a measure $\mu$, built directly
from `MeasureTheory.radialSmoothBump`. -/
noncomputable def unitBallRadialMollifier [MeasurableSpace E] (μ : Measure E) (x : E) : ℝ :=
  (∫ y : E, radialSmoothBump y ∂μ)⁻¹ * radialSmoothBump x

/-- Definitional formula for `MeasureTheory.unitBallRadialMollifier`. -/
theorem unitBallRadialMollifier_def [MeasurableSpace E] (μ : Measure E) :
    unitBallRadialMollifier μ = fun x ↦ (∫ y : E, radialSmoothBump y ∂μ)⁻¹ * radialSmoothBump x :=
  rfl

@[simp, grind =]
theorem unitBallRadialMollifier_apply [MeasurableSpace E] (μ : Measure E) (x : E) :
    unitBallRadialMollifier μ x = (∫ y : E, radialSmoothBump y ∂μ)⁻¹ * radialSmoothBump x := rfl

/-- On canonical Haar `volume`, `unitBallRadialMollifier` coincides with `normalizedRadialBump`. -/
theorem unitBallRadialMollifier_volume [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    unitBallRadialMollifier (volume : Measure E) = (normalizedRadialBump : E → ℝ) := by
  ext x; rw [unitBallRadialMollifier_apply, normalizedRadialBump_apply]

variable [InnerProductSpace ℝ E]

/-- Predicate characterizing a smooth nonnegative unit-ball mollifier $\zeta : E \to \mathbb{R}$
normalized with respect to the measure $\mu$. -/
def IsUnitBallMollifier [MeasurableSpace E] (μ : Measure E) (ζ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x) ∧ Function.support ζ ⊆ Metric.ball 0 1 ∧ ∫ x, ζ x ∂μ = 1

/-- Definitional equivalence for `MeasureTheory.IsUnitBallMollifier`. -/
theorem isUnitBallMollifier_iff [MeasurableSpace E] (μ : Measure E) (ζ : E → ℝ) :
    IsUnitBallMollifier μ ζ ↔
      ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x) ∧ Function.support ζ ⊆ Metric.ball 0 1 ∧
        ∫ x, ζ x ∂μ = 1 := Iff.rfl

/-- Negative witness: the zero function is not a unit-ball mollifier. -/
theorem not_isUnitBallMollifier_zero [MeasurableSpace E] (μ : Measure E) :
    ¬ IsUnitBallMollifier μ (0 : E → ℝ) := fun h ↦ by
  have h1 := h.2.2.2
  simp at h1

/-- Haar-rescaled mollifier kernel
$\zeta_\varepsilon(x) = \varepsilon^{-\dim E} \zeta(\varepsilon^{-1} x)$
(reusing `MeasureTheory.rescaledMollifier`). -/
noncomputable def mollifierScale (ζ : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  rescaledMollifier ζ ε x

/-- Definitional formula for `MeasureTheory.mollifierScale`. -/
theorem mollifierScale_def (ζ : E → ℝ) (ε : ℝ) :
    mollifierScale ζ ε = rescaledMollifier ζ ε := rfl

@[simp, grind =]
theorem mollifierScale_apply (ζ : E → ℝ) (ε : ℝ) (x : E) :
    mollifierScale ζ ε x = ε ^ (-(Module.finrank ℝ E : ℝ)) * ζ (ε⁻¹ • x) :=
  rescaledMollifier_apply ζ ε x

/-- Convolution mollification
$g_\varepsilon(x) = \int_E \zeta_\varepsilon(x - y) \cdot g(y)\,d\mu(y)$
valued in a real normed space $F$. -/
noncomputable def mollify [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (ζ : E → ℝ) (ε : ℝ) (g : E → F) (x : E) : F :=
  ∫ y, mollifierScale ζ ε (x - y) • g y ∂μ

/-- Definitional formula for `MeasureTheory.mollify`. -/
theorem mollify_def [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E)
    (ζ : E → ℝ) (ε : ℝ) (g : E → F) :
    mollify μ ζ ε g = fun x ↦ ∫ y, mollifierScale ζ ε (x - y) • g y ∂μ := rfl

@[simp, grind =]
theorem mollify_apply [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E)
    (ζ : E → ℝ) (ε : ℝ) (g : E → F) (x : E) :
    mollify μ ζ ε g x = ∫ y, mollifierScale ζ ε (x - y) • g y ∂μ := rfl

/-- Every unit-ball mollifier vanishes outside $B_1(0)$. -/
theorem IsUnitBallMollifier.eq_zero_of_one_le_norm [MeasurableSpace E] {μ : Measure E} {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {x : E} (hx : 1 ≤ ‖x‖) : ζ x = 0 := by
  by_contra hne
  have hb := hζ.2.2.1 (Function.mem_support.mpr hne)
  rw [Metric.mem_ball, dist_zero_right] at hb
  linarith

/-- Smoothness of `MeasureTheory.mollifierScale` for a unit-ball mollifier. -/
theorem IsUnitBallMollifier.contDiff_mollifierScale [MeasurableSpace E] {μ : Measure E} {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) (ε : ℝ) : ContDiff ℝ ∞ (mollifierScale ζ ε) :=
  contDiff_rescaledMollifier ε hζ.1

/-- Nonnegativity of `MeasureTheory.mollifierScale` for $\varepsilon \ge 0$. -/
theorem IsUnitBallMollifier.nonneg_mollifierScale [MeasurableSpace E] {μ : Measure E} {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    0 ≤ mollifierScale ζ ε x :=
  rescaledMollifier_nonneg hε hζ.2.1 x

/-- Support containment $\mathrm{supp}(\zeta_\varepsilon) \subseteq B_\varepsilon(0)$ for
$\varepsilon > 0$. -/
theorem IsUnitBallMollifier.support_mollifierScale_subset [MeasurableSpace E] {μ : Measure E}
    {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (mollifierScale ζ ε) ⊆ Metric.ball 0 ε :=
  support_rescaledMollifier_subset_ball hε fun _ hx ↦ hζ.eq_zero_of_one_le_norm hx

/-- Derivative scaling identity
$D(\zeta_\varepsilon)(z) = \varepsilon^{-\dim E - 1} D\zeta(\varepsilon^{-1} z)$. -/
theorem IsUnitBallMollifier.fderiv_mollifierScale [MeasurableSpace E] {μ : Measure E} {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) (ε : ℝ) (z : E) :
    fderiv ℝ (mollifierScale ζ ε) z =
      (ε ^ (-(Module.finrank ℝ E : ℝ)) * ε⁻¹) • fderiv ℝ ζ (ε⁻¹ • z) := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ ζ (ε⁻¹ • y)) z :=
    (hζ.1.differentiable (by simp) _).comp z (differentiableAt_id.const_smul ε⁻¹)
  have h1 : fderiv ℝ (mollifierScale ζ ε) z =
      ε ^ (-(Module.finrank ℝ E : ℝ)) • fderiv ℝ (fun y : E ↦ ζ (ε⁻¹ • y)) z := by
    rw [mollifierScale_def, rescaledMollifier_def]
    exact fderiv_const_mul hdiff _
  have hlin : HasFDerivAt (fun y : E ↦ ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hcomp : HasFDerivAt (fun y : E ↦ ζ (ε⁻¹ • y))
      ((fderiv ℝ ζ (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E)) z :=
    (hζ.1.differentiable (by simp) _).hasFDerivAt.comp z hlin
  rw [h1, hcomp.fderiv, comp_smul, comp_id, smul_smul]

/-- Support of $D(\zeta_\varepsilon)$ is contained in $B_\varepsilon(0)$. -/
theorem IsUnitBallMollifier.support_fderiv_mollifierScale_subset [MeasurableSpace E] {μ : Measure E}
    {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (fderiv ℝ (mollifierScale ζ ε)) ⊆ Metric.ball 0 ε := by
  intro z hz
  rw [Function.mem_support, hζ.fderiv_mollifierScale ε z] at hz
  have hdz : fderiv ℝ ζ (ε⁻¹ • z) ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hlt1 : ‖ε⁻¹ • z‖ < 1 := by
    by_contra! hge
    have hmin : IsLocalMin ζ (ε⁻¹ • z) :=
      Eventually.of_forall fun w ↦ by
        rw [hζ.eq_zero_of_one_le_norm hge]
        exact hζ.2.1 w
    exact hdz hmin.fderiv_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hlt1
  rw [Metric.mem_ball, dist_zero_right]
  exact ((inv_mul_lt_iff₀ hε).mp hlt1).trans_eq (mul_one ε)

/-- Compact support of a unit-ball mollifier on finite-dimensional $E$. -/
theorem IsUnitBallMollifier.hasCompactSupport [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure E} {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) :
    HasCompactSupport ζ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    (hζ.2.2.1.trans Metric.ball_subset_closedBall)

/-- Compact support of `MeasureTheory.mollifierScale` for $\varepsilon > 0$. -/
theorem IsUnitBallMollifier.hasCompactSupport_mollifierScale [FiniteDimensional ℝ E]
    [MeasurableSpace E] {μ : Measure E} {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (mollifierScale ζ ε) :=
  hasCompactSupport_rescaledMollifier hε fun _ hx ↦ hζ.eq_zero_of_one_le_norm hx

end MollifierDefinitions

section MollifierProperties

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- `MeasureTheory.unitBallRadialMollifier` satisfies `IsUnitBallMollifier` for every additive
Haar measure $\mu$. -/
theorem isUnitBallMollifier_unitBallRadialMollifier (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsUnitBallMollifier μ (unitBallRadialMollifier μ) := by
  have hpos : 0 < ∫ y : E, radialSmoothBump y ∂μ :=
    (contDiff_radialSmoothBump (n := 0)).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hasCompactSupport_radialSmoothBump radialSmoothBump_nonneg
      (radialSmoothBump_pos_at_zero (E := E)).ne'
  refine ⟨contDiff_const.mul contDiff_radialSmoothBump,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (radialSmoothBump_nonneg x), fun x hx ↦ ?_, ?_⟩
  · rw [Function.mem_support, unitBallRadialMollifier_apply] at hx
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! hge
    exact hx (by rw [radialSmoothBump_eq_zero_of_one_le_norm hge, mul_zero])
  · simp_rw [unitBallRadialMollifier_apply]
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Haar mass conservation $\int_E \zeta_\varepsilon\,d\mu = 1$ for $\varepsilon > 0$. -/
theorem IsUnitBallMollifier.integral_mollifierScale {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {ε : ℝ} (hε : 0 < ε) : ∫ x, mollifierScale ζ ε x ∂μ = 1 := by
  simp_rw [mollifierScale_apply]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ ζ hε.le, smul_eq_mul,
    ← mul_assoc, Real.rpow_neg hε.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero (Module.finrank ℝ E) hε.ne'), one_mul, hζ.2.2.2]

/-- $L^1$ gradient scaling identity
$\int_E \|D(\zeta_\varepsilon)(z)\|\,d\mu(z) = \varepsilon^{-1} \int_E \|D\zeta(z)\|\,d\mu(z)$. -/
theorem IsUnitBallMollifier.integral_norm_fderiv_mollifierScale {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, ‖fderiv ℝ (mollifierScale ζ ε) z‖ ∂μ = ε⁻¹ * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ := by
  have hpt : ∀ z, ‖fderiv ℝ (mollifierScale ζ ε) z‖ =
      (ε ^ (-(Module.finrank ℝ E : ℝ)) * ε⁻¹) * ‖fderiv ℝ ζ (ε⁻¹ • z)‖ := fun z ↦ by
    rw [hζ.fderiv_mollifierScale ε z, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hε.le _) (inv_nonneg.mpr hε.le))]
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ (fun z ↦ ‖fderiv ℝ ζ z‖) hε.le,
    smul_eq_mul, Real.rpow_neg hε.le, Real.rpow_natCast]
  have hne : ε ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero (Module.finrank ℝ E) hε.ne'
  calc ((ε ^ Module.finrank ℝ E)⁻¹ * ε⁻¹) * (ε ^ Module.finrank ℝ E * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ)
      = ((ε ^ Module.finrank ℝ E)⁻¹ * ε ^ Module.finrank ℝ E) *
          (ε⁻¹ * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ) := by ring
    _ = ε⁻¹ * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Change-of-variables formula
$g_\varepsilon(x) = \int_E \zeta_\varepsilon(z) \cdot g(x - z)\,d\mu(z)$. -/
theorem mollify_eq_integral_sub [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ : E → ℝ) (ε : ℝ)
    (g : E → F) (x : E) :
    mollify μ ζ ε g x = ∫ z, mollifierScale ζ ε z • g (x - z) ∂μ := by
  rw [mollify_apply]
  have h := integral_sub_left_eq_self (fun y ↦ mollifierScale ζ ε (x - y) • g y) μ x
  simpa [sub_sub_cancel] using h.symm

/-- Bridge identifying `MeasureTheory.mollify` with Mathlib's `MeasureTheory.convolution`. -/
theorem mollify_eq_convolution [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ : E → ℝ) (ε : ℝ)
    (g : E → F) :
    mollify μ ζ ε g = mollifierScale ζ ε ⋆[lsmul ℝ ℝ, μ] g := by
  ext x; rw [mollify_eq_integral_sub, convolution_lsmul]

/-- Replacing $g$ by its indicator on any set containing $B_\varepsilon(x)$ leaves
$g_\varepsilon(x)$ unchanged. -/
theorem mollify_indicator_eq_of_ball_subset [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) (g : E → F) {S : Set E}
    {x : E} (hS : Metric.ball x ε ⊆ S) :
    mollify μ ζ ε (S.indicator g) x = mollify μ ζ ε g x := by
  rw [mollify_eq_convolution, mollify_eq_convolution]
  refine convolution_indicator_eq_of_forall_sub_mem (lsmul ℝ ℝ) fun z hz ↦ hS ?_
  have hb := hζ.support_mollifierScale_subset hε hz
  simpa [Metric.mem_ball, dist_eq_norm] using hb

private lemma closedBall_add_subset_of_closedBall_subset_open {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [ProperSpace E'] {U : Set E'} (hU : IsOpen U) {x : E'} {ε : ℝ} (hε : 0 < ε)
    (hx : Metric.closedBall x ε ⊆ U) :
    ∃ δ > 0, Metric.closedBall x (ε + δ) ⊆ U := by
  obtain ⟨r, hr, hth⟩ := (isCompact_closedBall x ε).exists_thickening_subset_open hU hx
  refine ⟨r / 2, half_pos hr, fun y hy ↦ hth <| Metric.mem_thickening_iff.mpr ?_⟩
  by_cases hyx : dist y x ≤ ε
  · exact ⟨y, hyx, by simpa using hr⟩
  · push Not at hyx
    have hy_le : ‖y - x‖ ≤ ε + r / 2 := by simpa [dist_eq_norm] using hy
    have hpos : 0 < ‖y - x‖ := by linarith [dist_eq_norm y x]
    let p : E' := x + (ε / ‖y - x‖) • (y - x)
    refine ⟨p, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hε.le hpos.le), div_mul_cancel₀ _ hpos.ne']
    · have hsub : y - p = (1 - ε / ‖y - x‖) • (y - x) := by
        dsimp only [p]; rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hpos]; linarith [dist_eq_norm y x]),
        sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      linarith

private lemma mollify_eventuallyEq_indicator {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (g : E → F') {x : E} :
    mollify μ ζ ε g =ᶠ[𝓝 x] mollify μ ζ ε ((Metric.closedBall x (ε + δ)).indicator g) := by
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  symm; refine mollify_indicator_eq_of_ball_subset hζ hε g fun z hz ↦ ?_
  rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hy hz
  exact ((dist_triangle z y x).trans_lt (add_lt_add hz hy)).le

omit [μ.IsAddHaarMeasure] in
private lemma locallyIntegrable_closedBall_indicator {F' : Type*} [NormedAddCommGroup F']
    {U : Set E} {g : E → F'} (hg : LocallyIntegrableOn g U μ) {x : E}
    {R : ℝ} (hRU : Metric.closedBall x R ⊆ U) :
    LocallyIntegrable ((Metric.closedBall x R).indicator g) μ :=
  ((hg.integrableOn_compact_subset hRU (isCompact_closedBall x R)).integrable_indicator
    isClosed_closedBall.measurableSet).locallyIntegrable

/-- Pointwise smoothness of $g_\varepsilon$ at $x$ when $g \in L^1_{\mathrm{loc}}(U, \mu)$ on an
open set $U$ containing $\overline{B_\varepsilon(x)}$. -/
theorem contDiffAt_mollify [NormedAddCommGroup F] [NormedSpace ℝ F] {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : LocallyIntegrableOn g U μ) {x : E} (hx : Metric.closedBall x ε ⊆ U) :
    ContDiffAt ℝ ∞ (mollify μ ζ ε g) x := by
  obtain ⟨δ, hδ, hKU⟩ := closedBall_add_subset_of_closedBall_subset_open hU hε hx
  have hind_loc := locallyIntegrable_closedBall_indicator hg hKU
  have hcd_ind : ContDiff ℝ ∞ (mollify μ ζ ε ((Metric.closedBall x (ε + δ)).indicator g)) := by
    rw [mollify_eq_convolution]
    exact (hζ.hasCompactSupport_mollifierScale hε).contDiff_convolution_left (lsmul ℝ ℝ)
      (hζ.contDiff_mollifierScale ε) hind_loc
  exact hcd_ind.contDiffAt.congr_of_eventuallyEq (mollify_eventuallyEq_indicator hζ hε hδ g)

/-- Local integrability of $z \mapsto \zeta_\varepsilon(z) \cdot g(x - z)$ when
$g \in L^1_{\mathrm{loc}}(U, \mu)$ and $\overline{B_\varepsilon(x)} \subseteq U$. -/
theorem integrable_mollifierScale_smul_sub [NormedAddCommGroup F] [NormedSpace ℝ F] {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) {U : Set E}
    {g : E → F} (hg : LocallyIntegrableOn g U μ) {x : E} (hx : Metric.closedBall x ε ⊆ U) :
    Integrable (fun z ↦ mollifierScale ζ ε z • g (x - z)) μ := by
  have hint := (hζ.hasCompactSupport_mollifierScale hε).convolutionExists_left (lsmul ℝ ℝ)
    (hζ.contDiff_mollifierScale ε).continuous (locallyIntegrable_closedBall_indicator hg hx) x
  refine hint.integrable.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [lsmul_apply]
  by_cases hz : mollifierScale ζ ε z = 0
  · rw [hz, zero_smul, zero_smul]
  · have hb := hζ.support_mollifierScale_subset hε (Function.mem_support.mpr hz)
    have hmem : x - z ∈ Metric.closedBall x ε := by
      have hzlt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hb
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzlt.le
    rw [Set.indicator_of_mem hmem]

private lemma integrable_fderiv_mollifierScale_smulRight_sub [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε)
    {U : Set E} {g : E → F} (hg : LocallyIntegrableOn g U μ) {x : E}
    (hx : Metric.closedBall x ε ⊆ U) :
    Integrable (fun z ↦ (fderiv ℝ (mollifierScale ζ ε) z).smulRight (g (x - z))) μ := by
  refine (((hζ.hasCompactSupport_mollifierScale hε).fderiv ℝ).convolutionExists_left
    ((lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E)
    ((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp))
    (locallyIntegrable_closedBall_indicator hg hx) x).integrable.congr
    (Eventually.of_forall fun z ↦ ?_)
  by_cases hdz : fderiv ℝ (mollifierScale ζ ε) z = 0
  · ext v; simp [hdz]
  · have hb := hζ.support_fderiv_mollifierScale_subset hε (Function.mem_support.mpr hdz)
    have hzlt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hb
    have hmem : x - z ∈ Metric.closedBall x ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzlt.le
    ext v; simp [Set.indicator_of_mem hmem]

private lemma integral_fderiv_mollifierScale_smulRight_const [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ}
    (hε : 0 < ε) (c : F) :
    ∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight c ∂μ = 0 := by
  have hint_df : Integrable (fderiv ℝ (mollifierScale ζ ε)) μ :=
    ((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((hζ.hasCompactSupport_mollifierScale hε).fderiv ℝ)
  let R : StrongDual ℝ E →L[ℝ] (E →L[ℝ] F) := (ContinuousLinearMap.smulRightL ℝ E F).flip c
  have h0 : ∫ z, fderiv ℝ (mollifierScale ζ ε) z ∂μ = 0 :=
    (hζ.hasCompactSupport_mollifierScale hε).integral_fderiv_eq_zero
      ((hζ.contDiff_mollifierScale ε).of_le (by simp))
  simpa [R, h0] using R.integral_comp_comm hint_df

/-- Uncentered Fréchet derivative formula
$D(g_\varepsilon)(x) = \int_E (D\zeta_\varepsilon)(z) \otimes g(x - z)\,d\mu(z)$
when $g \in L^1_{\mathrm{loc}}(U, \mu)$ on open $U \supseteq \overline{B_\varepsilon(x)}$. -/
theorem fderiv_mollify_eq_integral [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : LocallyIntegrableOn g U μ) {x : E} (hx : Metric.closedBall x ε ⊆ U) :
    fderiv ℝ (mollify μ ζ ε g) x =
      ∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight (g (x - z)) ∂μ := by
  obtain ⟨δ, hδ, hKU⟩ := closedBall_add_subset_of_closedBall_subset_open hU hε hx
  have h_hd := (hζ.hasCompactSupport_mollifierScale hε).hasFDerivAt_convolution_left
    (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) ((hζ.contDiff_mollifierScale ε).of_le (by simp))
    (locallyIntegrable_closedBall_indicator hg hKU) x
  rw [(mollify_eventuallyEq_indicator hζ hε hδ g).fderiv_eq, mollify_eq_convolution,
    h_hd.fderiv, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hdz : fderiv ℝ (mollifierScale ζ ε) z = 0
  · ext v; simp [hdz]
  · have hb := hζ.support_fderiv_mollifierScale_subset hε (Function.mem_support.mpr hdz)
    have hle : ‖z‖ < ε := by simpa [Metric.mem_ball] using hb
    have hx_in : x - z ∈ Metric.closedBall x (ε + δ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    ext v; simp [Set.indicator_of_mem hx_in]

/-- Centered Fréchet derivative formula
$D(g_\varepsilon)(x) = \int_E (D\zeta_\varepsilon)(z) \otimes (g(x - z) - g(x))\,d\mu(z)$
when $g \in L^1_{\mathrm{loc}}(U, \mu)$ on open $U \supseteq \overline{B_\varepsilon(x)}$. -/
theorem fderiv_mollify_eq_integral_sub [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : LocallyIntegrableOn g U μ) {x : E} (hx : Metric.closedBall x ε ⊆ U) :
    fderiv ℝ (mollify μ ζ ε g) x =
      ∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight (g (x - z) - g x) ∂μ := by
  have hint_df : Integrable (fderiv ℝ (mollifierScale ζ ε)) μ :=
    ((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((hζ.hasCompactSupport_mollifierScale hε).fderiv ℝ)
  have hint_c : Integrable (fun z ↦ (fderiv ℝ (mollifierScale ζ ε) z).smulRight (g x)) μ :=
    ((ContinuousLinearMap.smulRightL ℝ E F).flip (g x)).integrable_comp hint_df
  have hint_g := integrable_fderiv_mollifierScale_smulRight_sub hζ hε hg hx
  rw [fderiv_mollify_eq_integral hζ hε hU hg hx,
    ← sub_zero (∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight (g (x - z)) ∂μ),
    ← integral_fderiv_mollifierScale_smulRight_const hζ hε (g x), ← integral_sub hint_g hint_c]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  ext v; simp [smul_sub]

/-- Convex-range preservation under mollification: if $K \subseteq F$ is closed or open and convex,
$g \in L^1_{\mathrm{loc}}(U, \mu)$ on $U \supseteq \overline{B_\varepsilon(x)}$, and
$g(y) \in K$ for $\mu$-a.e. $y \in B_\varepsilon(x)$, then $g_\varepsilon(x) \in K$. -/
theorem mollify_mem_of_convex [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) {U : Set E}
    {g : E → F} (hg : LocallyIntegrableOn g U μ) {x : E} (hx : Metric.closedBall x ε ⊆ U)
    {K : Set F} (hK : IsClosed K ∨ IsOpen K) (hKconv : Convex ℝ K)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.ball x ε), g y ∈ K) :
    mollify μ ζ ε g x ∈ K := by
  let ρ : E → ℝ≥0 := fun z ↦ ⟨mollifierScale ζ ε z, hζ.nonneg_mollifierScale hε.le z⟩
  have hρ_meas : Measurable ρ :=
    (hζ.contDiff_mollifierScale ε).continuous.measurable.subtype_mk
  let ν : Measure E := μ.withDensity (fun z ↦ (ρ z : ℝ≥0∞))
  have hρ_int : Integrable (mollifierScale ζ ε) μ :=
    (hζ.contDiff_mollifierScale ε).continuous.integrable_of_hasCompactSupport
      (hζ.hasCompactSupport_mollifierScale hε)
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlin := ofReal_integral_eq_lintegral_ofReal hρ_int
      (Eventually.of_forall fun z ↦ hζ.nonneg_mollifierScale hε.le z)
    have hcoe : (fun z ↦ (ρ z : ℝ≥0∞)) = fun z ↦ ENNReal.ofReal (mollifierScale ζ ε z) := by
      ext z; exact (ENNReal.ofReal_eq_coe_nnreal (hζ.nonneg_mollifierScale hε.le z)).symm
    rw [hcoe, ← hlin, hζ.integral_mollifierScale hε, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hmoll_eq : mollify μ ζ ε g x = ∫ z, g (x - z) ∂ν := by
    rw [mollify_eq_integral_sub, integral_withDensity_eq_integral_smul hρ_meas]; rfl
  have hsub_ae : ∀ᵐ z ∂μ.restrict (Metric.ball 0 ε), g (x - z) ∈ K := by
    have hmp := (Measure.measurePreserving_sub_left μ x).restrict_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (Metric.ball x ε)
    have hpre : (fun z ↦ x - z) ⁻¹' Metric.ball x ε = Metric.ball 0 ε := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre] at hmp
    exact hmp.quasiMeasurePreserving.ae hmem
  have hν_ae : ∀ᵐ z ∂ν, g (x - z) ∈ K := by
    rw [ae_withDensity_iff hρ_meas.coe_nnreal_ennreal]
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hsub_ae
    filter_upwards [hsub_ae] with z hz hρz
    have hne : mollifierScale ζ ε z ≠ 0 := fun h0 ↦ hρz (by exact_mod_cast Subtype.ext h0)
    exact hz (hζ.support_mollifierScale_subset hε (Function.mem_support.mpr hne))
  have hint_ν : Integrable (fun z ↦ g (x - z)) ν := by
    rw [integrable_withDensity_iff_integrable_smul hρ_meas]
    exact integrable_mollifierScale_smul_sub hζ hε hg hx
  rw [hmoll_eq]
  rcases hK with hKcl | hKop
  · exact hKconv.integral_mem hKcl hν_ae hint_ν
  · by_contra hnot
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hKconv hKop hnot
    have hφ_int : Integrable (fun z ↦ φ (g (x - z))) ν := φ.integrable_comp hint_ν
    have hφ_pos : 0 < ∫ z, (φ (∫ w, g (x - w) ∂ν) - φ (g (x - z))) ∂ν := by
      have hnn : 0 ≤ᵐ[ν] fun z ↦ φ (∫ w, g (x - w) ∂ν) - φ (g (x - z)) :=
        hν_ae.mono fun z hz ↦ sub_nonneg.mpr (hφ (g (x - z)) hz).le
      rw [integral_pos_iff_support_of_nonneg_ae hnn ((integrable_const _).sub hφ_int)]
      have hsupp : ∀ᵐ z ∂ν,
          z ∈ Function.support (fun z ↦ φ (∫ w, g (x - w) ∂ν) - φ (g (x - z))) :=
        hν_ae.mono fun z hz ↦ sub_ne_zero.mpr (hφ (g (x - z)) hz).ne'
      have hmeas_eq :
          ν (Function.support (fun z ↦ φ (∫ w, g (x - w) ∂ν) - φ (g (x - z)))) = 1 := by
        rw [← hν_univ]; exact measure_congr (ae_eq_univ.mpr hsupp)
      simp [hmeas_eq]
    have hφ_zero : ∫ z, (φ (∫ w, g (x - w) ∂ν) - φ (g (x - z))) ∂ν = 0 := by
      rw [integral_sub (integrable_const _) hφ_int, integral_const, measureReal_def, hν_univ,
        ENNReal.toReal_one, one_smul, φ.integral_comp_comm hint_ν, sub_self]
    linarith

end MollifierProperties

section BesovMollifierBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma closedBall_subset_thickening_of_lt {E' : Type*} [PseudoMetricSpace E'] {D : Set E'}
    {ε r : ℝ} (hεr : ε < r) {x : E'} (hx : x ∈ D) :
    Metric.closedBall x ε ⊆ Metric.thickening r D := fun _ hy ↦
  Metric.mem_thickening_iff.mpr ⟨x, hx, (Metric.mem_closedBall.mp hy).trans_lt hεr⟩

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Shared Minkowski integral reduction for weighted $B^{\alpha,\infty}_q$ difference bounds. -/
private lemma eLpNorm_le_lintegral_weight_mul_besov {H : Type*} [NormedAddCommGroup H]
    {D : Set E} (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) {α : ℝ} (hα : 0 ≤ α)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {g : E → F}
    (hg : LocallyIntegrableOn g (Metric.thickening r D) μ) {ρ : E → ℝ≥0∞} (hρ_meas : Measurable ρ)
    (hρ_fin : ∀ z, ρ z ≠ ⊤) (hρ_supp : ∀ z, ρ z ≠ 0 → z ∈ Metric.ball 0 ε)
    {T : E → H} (hT_meas : AEStronglyMeasurable T (μ.restrict D))
    (hpt : ∀ x ∈ D, ‖T x‖ₑ ≤ ∫⁻ z, ρ z * ‖g (x - z) - g x‖ₑ ∂μ) :
    eLpNorm T q (μ.restrict D) ≤
      (∫⁻ z, ρ z ∂μ) * (ENNReal.ofReal (ε ^ α) * ambientBesovESeminorm α q D r μ g) := by
  have hr : 0 < r := hε.trans hεr
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq1_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  let gT : E → F := (Metric.thickening r D).indicator g
  have hgT_meas : AEStronglyMeasurable gT μ :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_thickening.measurableSet).mpr
      hg.aestronglyMeasurable
  let K_ker : E → E → ℝ≥0∞ := fun x z ↦ ρ z * ‖gT (x - z) - gT x‖ₑ
  have hK_aem : AEMeasurable (Function.uncurry K_ker) ((μ.restrict D).prod μ) := by
    have hqmp_sub : QuasiMeasurePreserving (fun p : E × E ↦ p.1 - p.2) (μ.prod μ) μ :=
      MeasureTheory.quasiMeasurePreserving_sub (μ := μ) (ν := μ)
    have h1 : AEStronglyMeasurable (fun p : E × E ↦ gT (p.1 - p.2)) ((μ.restrict D).prod μ) :=
      (hgT_meas.comp_quasiMeasurePreserving hqmp_sub).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have h2 : AEStronglyMeasurable (fun p : E × E ↦ gT p.1) ((μ.restrict D).prod μ) :=
      (hgT_meas.comp_fst (ν := μ)).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact (hρ_meas.comp measurable_snd).aemeasurable.mul (h1.sub h2).eNorm
  have hpt_T : ∀ x ∈ D, ‖T x‖ₑ ≤ ∫⁻ z, K_ker x z ∂μ := fun x hx ↦
    (hpt x hx).trans <| lintegral_mono fun z ↦ by
      by_cases hz : ρ z = 0
      · dsimp only [K_ker]; rw [hz, zero_mul, zero_mul]
      · have hzlt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hρ_supp z hz
        have hx_th := Metric.self_subset_thickening hr D hx
        have hxz_th : x - z ∈ Metric.thickening r D :=
          closedBall_subset_thickening_of_lt hεr hx
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzlt.le)
        simp only [K_ker, gT, Set.indicator_of_mem hx_th, Set.indicator_of_mem hxz_th, le_rfl]
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ.restrict D) (ν := μ) hK_aem hq1_real
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hT_meas]
  calc (∫⁻ x in D, ‖T x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)
      ≤ (∫⁻ x in D, (∫⁻ z, K_ker x z ∂μ) ^ q.toReal ∂μ) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow
          (lintegral_mono_ae ((ae_restrict_mem hD.measurableSet).mono fun x hx ↦
            ENNReal.rpow_le_rpow (hpt_T x hx) hq_pos.le))
          (one_div_pos.mpr hq_pos).le
    _ ≤ ∫⁻ z, (∫⁻ x in D, K_ker x z ^ q.toReal ∂μ) ^ (1 / q.toReal) ∂μ := hmink
    _ ≤ ∫⁻ z, ρ z * (ENNReal.ofReal (ε ^ α) * ambientBesovESeminorm α q D r μ g) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : ρ z = 0
        · dsimp only [K_ker]; simp [hz, hq_pos]
        · have hzlt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hρ_supp z hz
          have hsec : (∫⁻ x in D, K_ker x z ^ q.toReal ∂μ) ^ (1 / q.toReal) =
              ρ z * (∫⁻ x in D, ‖gT (x - z) - gT x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
            have hmul : ∀ x, K_ker x z ^ q.toReal =
                ρ z ^ q.toReal * ‖gT (x - z) - gT x‖ₑ ^ q.toReal := fun x ↦
              ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
            simp_rw [hmul]
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (hρ_fin z)),
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq_pos).le, ← ENNReal.rpow_mul,
              mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
          rw [hsec]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hcongr : ∀ᵐ x ∂μ.restrict D, gT (x - z) - gT x = fwdDiff (-z) g x :=
            (ae_restrict_mem hD.measurableSet).mono fun x hx ↦ by
              have hx_th := Metric.self_subset_thickening hr D hx
              have hxz_th : x - z ∈ Metric.thickening r D :=
                closedBall_subset_thickening_of_lt hεr hx
                  (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzlt.le)
              rw [fwdDiff_apply, ← sub_eq_add_neg]
              simp only [gT, Set.indicator_of_mem hx_th, Set.indicator_of_mem hxz_th]
          have hfd_meas : AEStronglyMeasurable (fwdDiff (-z) g) (μ.restrict D) :=
            (((hgT_meas.comp_quasiMeasurePreserving
              (measurePreserving_sub_right μ z).quasiMeasurePreserving).mono_measure
              Measure.restrict_le_self).sub
              (hgT_meas.mono_measure Measure.restrict_le_self)).congr hcongr
          have heq_lp : (∫⁻ x in D, ‖gT (x - z) - gT x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) =
              eLpNorm (fwdDiff (-z) g) q (μ.restrict D) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hfd_meas]
            congr 1
            exact lintegral_congr_ae (hcongr.mono fun x hx ↦ by dsimp only; rw [hx])
          rw [heq_lp]
          by_cases hz0 : z = 0
          · subst hz0; simp
          · have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
            have hnzr : ‖-z‖ < r := by rw [norm_neg]; exact hzlt.trans hεr
            refine (eLpNorm_fwdDiff_le_ambientBesovESeminorm (α := α) (q := q) (r := r) g hnz0
              hnzr).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
            rw [norm_neg]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg z) hzlt.le hα)
    _ = (∫⁻ z, ρ z ∂μ) * (ENNReal.ofReal (ε ^ α) * ambientBesovESeminorm α q D r μ g) :=
        lintegral_mul_const _ hρ_meas

/-- Extended-norm Besov mollifier approximation bound (fixed-radius form): for
$0 < \varepsilon < r$, open $D$, $\alpha \ge 0$, $1 \le q < \infty$, and
$g \in L^1_{\mathrm{loc}}(N_r(D), \mu)$,
$\|g_\varepsilon - g\|_{L^q(D, \mu)} \le \varepsilon^\alpha
|g|_{B^{\alpha,\infty}_q(D, r, \mu)}$. -/
theorem eLpNorm_mollify_sub_le {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {D : Set E}
    (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {g : E → F}
    (hg : LocallyIntegrableOn g (Metric.thickening r D) μ) :
    eLpNorm (fun x ↦ mollify μ ζ ε g x - g x) q (μ.restrict D) ≤
      ENNReal.ofReal (ε ^ α) * ambientBesovESeminorm α q D r μ g := by
  have hr : 0 < r := hε.trans hεr
  have hgm_D : AEStronglyMeasurable g (μ.restrict D) :=
    hg.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set μ (Metric.self_subset_thickening hr D))
  have hcont_moll : ContinuousOn (mollify μ ζ ε g) D := fun x hx ↦
    (contDiffAt_mollify hζ hε Metric.isOpen_thickening hg
      (closedBall_subset_thickening_of_lt hεr hx)).continuousAt.continuousWithinAt
  have hm_err : AEStronglyMeasurable (fun x ↦ mollify μ ζ ε g x - g x) (μ.restrict D) :=
    (hcont_moll.aestronglyMeasurable hD.measurableSet).sub hgm_D
  have hρ_int : Integrable (mollifierScale ζ ε) μ :=
    (hζ.contDiff_mollifierScale ε).continuous.integrable_of_hasCompactSupport
      (hζ.hasCompactSupport_mollifierScale hε)
  have hpt : ∀ x ∈ D, ‖mollify μ ζ ε g x - g x‖ₑ ≤
      ∫⁻ z, ‖mollifierScale ζ ε z‖ₑ * ‖g (x - z) - g x‖ₑ ∂μ := fun x hx ↦ by
    have hcb := closedBall_subset_thickening_of_lt hεr hx
    have hint1 := integrable_mollifierScale_smul_sub hζ hε hg hcb
    have hint2 : Integrable (fun z ↦ mollifierScale ζ ε z • g x) μ := hρ_int.smul_const (g x)
    have hdiff : mollify μ ζ ε g x - g x = ∫ z, mollifierScale ζ ε z • (g (x - z) - g x) ∂μ := by
      rw [mollify_eq_integral_sub]
      have hgx : g x = ∫ z, mollifierScale ζ ε z • g x ∂μ := by
        rw [integral_smul_const, hζ.integral_mollifierScale hε, one_smul]
      nth_rw 1 [hgx]
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
    rw [hdiff]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    rw [eNorm_smul]
  have hbound := eLpNorm_le_lintegral_weight_mul_besov hD hε hεr hα hq1 hq_top hg
    (ρ := fun z ↦ ‖mollifierScale ζ ε z‖ₑ)
    (hζ.contDiff_mollifierScale ε).continuous.eNorm.measurable
    (fun _ ↦ eNorm_ne_top)
    (fun z hz ↦ hζ.support_mollifierScale_subset hε (Function.mem_support.mpr (by simpa using hz)))
    hm_err hpt
  have hlin : ∫⁻ z, ‖mollifierScale ζ ε z‖ₑ ∂μ = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hρ_int
      (Eventually.of_forall fun z ↦ hζ.nonneg_mollifierScale hε.le z)
    have hcoe : (fun z ↦ ‖mollifierScale ζ ε z‖ₑ) =
        fun z ↦ ENNReal.ofReal (mollifierScale ζ ε z) := by
      ext z; rw [Real.eNorm_eq_ofReal (hζ.nonneg_mollifierScale hε.le z)]
    rw [hcoe, ← h1, hζ.integral_mollifierScale hε, ENNReal.ofReal_one]
  rw [hlin, one_mul] at hbound
  exact hbound

/-- Real-valued Besov mollifier approximation bound: for $0 < \varepsilon < r$ with
$N_r(D) \subseteq D_1$, open $D$, $\alpha \ge 0$, $1 \le q < \infty$, and
$g \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$,
$\|g_\varepsilon - g\|_{L^q(D, \mu)} \le \varepsilon^\alpha
|g|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$. -/
theorem eLpNorm_mollify_sub_le_besov {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {D D₁ : Set E}
    (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hsep : Metric.thickening r D ⊆ D₁)
    {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {g : E → F}
    (hg : MemAmbientPairBesov α q D D₁ μ g) :
    (eLpNorm (fun x ↦ mollify μ ζ ε g x - g x) q (μ.restrict D)).toReal ≤
      ε ^ α * ambientPairBesovSeminorm α q D D₁ μ g := by
  have hest : eLpNorm (fun x ↦ mollify μ ζ ε g x - g x) q (μ.restrict D) ≤
      ENNReal.ofReal (ε ^ α) * ambientPairBesovESeminorm α q D D₁ μ g :=
    (eLpNorm_mollify_sub_le hζ hD hε hεr hα hq1 hq_top
      (hg.locallyIntegrableOn_thickening hD hq1 (hε.trans hεr) hsep)).trans
      (mul_le_mul_of_nonneg_left (ambientBesovESeminorm_le_ambientPairBesovESeminorm α q hsep μ g)
        zero_le)
  have hrhs_lt : ENNReal.ofReal (ε ^ α) * ambientPairBesovESeminorm α q D D₁ μ g < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2
  have htr := ENNReal.toReal_mono hrhs_lt.ne hest
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le α),
    ← ambientPairBesovSeminorm_def] at htr

private lemma lintegral_enorm_fderiv_mollifierScale {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z, ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ ∂μ =
      ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ) := by
  have hint_n : Integrable (fun z ↦ ‖fderiv ℝ (mollifierScale ζ ε) z‖) μ :=
    ((hζ.contDiff_mollifierScale ε).continuous_fderiv
      (by simp)).norm.integrable_of_hasCompactSupport
      ((hζ.hasCompactSupport_mollifierScale hε).fderiv ℝ).norm
  rw [← hζ.integral_norm_fderiv_mollifierScale hε,
    ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr fun z ↦ (ofReal_norm _).symm

/-- Extended-norm sharp Besov mollifier gradient bound (fixed-radius form): for
$0 < \varepsilon < r$, open $D$, $\alpha \ge 0$, $1 \le q < \infty$, and
$g \in L^1_{\mathrm{loc}}(N_r(D), \mu)$,
$\|D(g_\varepsilon)\|_{L^q(D, \mu)} \le
(\int_E \|D\zeta\|\,d\mu)\,\varepsilon^{\alpha - 1}\,|g|_{B^{\alpha,\infty}_q(D, r, \mu)}$. -/
theorem eLpNorm_fderiv_mollify_le {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {D : Set E}
    (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {g : E → F}
    (hg : LocallyIntegrableOn g (Metric.thickening r D) μ) :
    eLpNorm (fderiv ℝ (mollify μ ζ ε g)) q (μ.restrict D) ≤
      ENNReal.ofReal ((∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * ε ^ (α - 1)) *
        ambientBesovESeminorm α q D r μ g := by
  have hcd_D : ContDiffOn ℝ 1 (mollify μ ζ ε g) D := fun x hx ↦
    ((contDiffAt_mollify hζ hε Metric.isOpen_thickening hg
      (closedBall_subset_thickening_of_lt hεr hx)).of_le (by simp)).contDiffWithinAt
  have hm_fd : AEStronglyMeasurable (fderiv ℝ (mollify μ ζ ε g)) (μ.restrict D) :=
    (hcd_D.continuousOn_fderiv_of_isOpen hD le_rfl).aestronglyMeasurable hD.measurableSet
  have hpt : ∀ x ∈ D, ‖fderiv ℝ (mollify μ ζ ε g) x‖ₑ ≤
      ∫⁻ z, ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ * ‖g (x - z) - g x‖ₑ ∂μ := fun x hx ↦ by
    rw [fderiv_mollify_eq_integral_sub hζ hε Metric.isOpen_thickening hg
      (closedBall_subset_thickening_of_lt hεr hx)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    simp only [eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_smulRight_apply, ENNReal.coe_mul, le_rfl]
  have hbound := eLpNorm_le_lintegral_weight_mul_besov hD hε hεr hα hq1 hq_top hg
    (ρ := fun z ↦ ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ)
    ((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp)).eNorm.measurable
    (fun _ ↦ eNorm_ne_top)
    (fun z hz ↦ hζ.support_fderiv_mollifierScale_subset hε
      (Function.mem_support.mpr (eNorm_eq_zero.not.mp hz)))
    hm_fd hpt
  refine hbound.trans_eq ?_
  have hnn : 0 ≤ ε⁻¹ * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ :=
    mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [← mul_assoc, lintegral_enorm_fderiv_mollifierScale hζ hε, ← ENNReal.ofReal_mul hnn]
  congr 2
  rw [Real.rpow_sub hε, Real.rpow_one, div_eq_mul_inv]
  ring

/-- Real-valued sharp Besov mollifier gradient bound: for $0 < \varepsilon < r$ with
$N_r(D) \subseteq D_1$, open $D$, $\alpha \ge 0$, $1 \le q < \infty$, and
$g \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$,
$\|D(g_\varepsilon)\|_{L^q(D, \mu)} \le
(\int_E \|D\zeta\|\,d\mu)\,\varepsilon^{\alpha - 1}\,|g|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$. -/
theorem eLpNorm_fderiv_mollify_le_besov {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ) {D D₁ : Set E}
    (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hsep : Metric.thickening r D ⊆ D₁)
    {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {g : E → F}
    (hg : MemAmbientPairBesov α q D D₁ μ g) :
    (eLpNorm (fderiv ℝ (mollify μ ζ ε g)) q (μ.restrict D)).toReal ≤
      (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * ε ^ (α - 1) * ambientPairBesovSeminorm α q D D₁ μ g := by
  have hest : eLpNorm (fderiv ℝ (mollify μ ζ ε g)) q (μ.restrict D) ≤
      ENNReal.ofReal ((∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * ε ^ (α - 1)) *
        ambientPairBesovESeminorm α q D D₁ μ g :=
    (eLpNorm_fderiv_mollify_le hζ hD hε hεr hα hq1 hq_top
      (hg.locallyIntegrableOn_thickening hD hq1 (hε.trans hεr) hsep)).trans
      (mul_le_mul_of_nonneg_left (ambientBesovESeminorm_le_ambientPairBesovESeminorm α q hsep μ g)
        zero_le)
  have hrhs_lt : ENNReal.ofReal ((∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * ε ^ (α - 1)) *
      ambientPairBesovESeminorm α q D D₁ μ g < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2
  have htr := ENNReal.toReal_mono hrhs_lt.ne hest
  have hnn : 0 ≤ (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * ε ^ (α - 1) :=
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.rpow_nonneg hε.le (α - 1))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← ambientPairBesovSeminorm_def] at htr

end BesovMollifierBounds

section TaylorAndMeasurabilityHelpers

private lemma norm_taylor_rem_le_half_of_iteratedFDeriv_two_le {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {K U : Set F} (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U)
    {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U) {M_𝔹 : ℝ}
    (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {a b : F} (ha : a ∈ K) (hb : b ∈ K) :
    ‖𝔹 b - 𝔹 a - fderiv ℝ 𝔹 a (b - a)‖ ≤ (M_𝔹 / 2) * ‖b - a‖ ^ 2 := by
  have h𝔹1 : ContDiffOn ℝ 1 (fderiv ℝ 𝔹) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp h𝔹).2.2
  have hdiff_𝔹 : ∀ u ∈ K, DifferentiableAt ℝ 𝔹 u := fun u hu ↦
    (h𝔹.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hKU hu))
  have hdiff_f𝔹 : ∀ u ∈ K, DifferentiableAt ℝ (fderiv ℝ 𝔹) u := fun u hu ↦
    (h𝔹1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hKU hu))
  have hbound_f𝔹 : ∀ u ∈ K, ‖fderiv ℝ (fderiv ℝ 𝔹) u‖ ≤ M_𝔹 := fun u hu ↦ by
    have hnorm := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := 𝔹) (n := 1) (x := u)
    rw [norm_iteratedFDeriv_one] at hnorm; simpa [hnorm] using hM u hu
  have hlip : ∀ u ∈ K, ‖fderiv ℝ 𝔹 u - fderiv ℝ 𝔹 a‖ ≤ M_𝔹 * ‖u - a‖ := fun u hu ↦
    hKconv.norm_image_sub_le_of_norm_fderiv_le hdiff_f𝔹 hbound_f𝔹 ha hu
  let γ : ℝ → F := fun t ↦ a + t • (b - a)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun t ht ↦ by
    have heq : γ t = (1 - t) • a + t • b := by dsimp only [γ]; module
    rw [heq]; exact hKconv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let h : ℝ → G := fun t ↦ 𝔹 (γ t) - 𝔹 a - t • fderiv ℝ 𝔹 a (b - a)
  let h' : ℝ → G := fun t ↦ (fderiv ℝ 𝔹 (γ t) - fderiv ℝ 𝔹 a) (b - a)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγ_d : HasDerivAt γ (b - a) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • (b - a)) ((1 : ℝ) • (b - a)) t :=
        (hasDerivAt_id t).smul_const (b - a)
      rw [one_smul] at h1; exact h1.const_add a
    have h1 : HasDerivAt (fun s ↦ 𝔹 (γ s)) (fderiv ℝ 𝔹 (γ t) (b - a)) t :=
      (hdiff_𝔹 (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t hγ_d
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ 𝔹 a (b - a)) (fderiv ℝ 𝔹 a (b - a)) t := by
      simpa [one_smul] using (hasDerivAt_id t).smul_const (fderiv ℝ 𝔹 a (b - a))
    have h3 : HasDerivAt (fun s ↦ 𝔹 (γ s) - 𝔹 a - s • fderiv ℝ 𝔹 a (b - a))
        (fderiv ℝ 𝔹 (γ t) (b - a) - fderiv ℝ 𝔹 a (b - a)) t := (h1.sub_const (𝔹 a)).sub h2
    simpa [h, h', sub_apply] using h3
  have hcont_h' : ContinuousOn h' (Icc 0 1) := by
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have h1 : ContinuousOn (fun t ↦ fderiv ℝ 𝔹 (γ t)) (Icc 0 1) :=
      h𝔹1.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hKU (hγ_mem t ht)
    exact (ContinuousLinearMap.apply ℝ G (b - a)).continuous.comp_continuousOn
      (h1.sub continuousOn_const)
  have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_h'.intervalIntegrable_of_Icc zero_le_one)
  have hh1 : h 1 - h 0 = 𝔹 b - 𝔹 a - fderiv ℝ 𝔹 a (b - a) := by simp [h, γ]
  rw [← hh1, ← hftc]
  have hbound_h' : ∀ t ∈ Icc (0 : ℝ) 1, ‖h' t‖ ≤ M_𝔹 * ‖b - a‖ ^ 2 * t := fun t ht ↦ by
    have h1 := (fderiv ℝ 𝔹 (γ t) - fderiv ℝ 𝔹 a).le_opNorm (b - a)
    have h2 := hlip (γ t) (hγ_mem t ht)
    have h3 : ‖γ t - a‖ = t * ‖b - a‖ := by simp [γ, norm_smul, Real.norm_of_nonneg ht.1]
    calc ‖h' t‖ ≤ (M_𝔹 * (t * ‖b - a‖)) * ‖b - a‖ :=
          h1.trans (mul_le_mul_of_nonneg_right (h2.trans_eq (by rw [h3])) (norm_nonneg _))
      _ = M_𝔹 * ‖b - a‖ ^ 2 * t := by ring
  have hmono : ∫ t in (0 : ℝ)..1, ‖h' t‖ ≤ ∫ t in (0 : ℝ)..1, M_𝔹 * ‖b - a‖ ^ 2 * t :=
    intervalIntegral.integral_mono_on zero_le_one
      (hcont_h'.norm.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hbound_h'
  have hint_t : ∫ t in (0 : ℝ)..1, M_𝔹 * ‖b - a‖ ^ 2 * t = (M_𝔹 / 2) * ‖b - a‖ ^ 2 := by
    have h1 : ∫ t in (0 : ℝ)..1, (t : ℝ) = 1 / 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable 0 1)]; norm_num
    rw [intervalIntegral.integral_const_mul, h1]; ring
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (hmono.trans_eq hint_t)

private lemma aestronglyMeasurable_comp_of_continuousOn_open {E F G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {ν : Measure E} {U : Set F} (hU : IsOpen U)
    {𝔹 : F → G} (h𝔹 : ContinuousOn 𝔹 U) {w : E → F} (hw : AEStronglyMeasurable w ν)
    (hmem : ∀ᵐ y ∂ν, w y ∈ U) (hne : U.Nonempty) :
    AEStronglyMeasurable (𝔹 ∘ w) ν := by
  borelize F
  obtain ⟨g, hg_sm, hg_mem, hwg⟩ :=
    hw.exists_stronglyMeasurable_range_subset hU.measurableSet hne hmem
  let gU : E → U := fun y ↦ ⟨g y, hg_mem y⟩
  have hgU_sm : StronglyMeasurable gU := by
    borelize G
    rw [stronglyMeasurable_iff_measurable_separable]
    exact ⟨hg_sm.measurable.subtype_mk,
      (IsInducing.subtypeVal.isSeparable_preimage hg_sm.isSeparable_range).mono
        (fun u hu ↦ by rcases hu with ⟨y, rfl⟩; exact ⟨y, rfl⟩)⟩
  have hcomp_sm : StronglyMeasurable ((U.domRestrict 𝔹) ∘ gU) :=
    (continuousOn_iff_continuous_domRestrict.mp h𝔹).comp_stronglyMeasurable hgU_sm
  exact ⟨(U.domRestrict 𝔹) ∘ gU, hcomp_sm, hwg.mono fun y hy ↦ by simp [gU, hy, Set.domRestrict]⟩

private lemma integrableOn_comp_of_memLp_of_measure_lt_top {E F G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {μ : Measure E} {S : Set E} (hS : μ S < ⊤) {K U : Set F}
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {M_𝔹 : ℝ} (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    {w : E → F} (hw : MemLp w q (μ.restrict S)) (hmem : ∀ᵐ y ∂μ.restrict S, w y ∈ K) :
    IntegrableOn (𝔹 ∘ w) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS⟩
  by_cases hS0 : μ S = 0
  · have hμ0 : μ.restrict S = 0 := Measure.restrict_eq_zero.mpr hS0; simp [IntegrableOn, hμ0]
  · have hne : NeZero (μ.restrict S) := ⟨fun h0 ↦ hS0 (Measure.restrict_eq_zero.mp h0)⟩
    obtain ⟨y₀, hy₀⟩ := hmem.exists
    set a : F := w y₀
    have hmeas : AEStronglyMeasurable (𝔹 ∘ w) (μ.restrict S) :=
      aestronglyMeasurable_comp_of_continuousOn_open hU h𝔹.continuousOn hw.aestronglyMeasurable
        (hmem.mono fun _ hy ↦ hKU hy) ⟨a, hKU hy₀⟩
    have hw2 : MemLp w 2 (μ.restrict S) := hw.mono_exponent hq2
    have hsq_int : Integrable (fun y ↦ ‖w y - a‖ ^ 2) (μ.restrict S) :=
      (hw2.sub (memLp_const a)).integrable_norm_pow (by norm_num)
    have hlin_int : Integrable (fun y ↦ ‖w y - a‖) (μ.restrict S) :=
      ((hw2.sub (memLp_const a)).integrable one_le_two).norm
    have hdom_int : Integrable
        (fun y ↦ ‖𝔹 a‖ + ‖fderiv ℝ 𝔹 a‖ * ‖w y - a‖ + (M_𝔹 / 2) * ‖w y - a‖ ^ 2) (μ.restrict S) :=
      ((integrable_const ‖𝔹 a‖).add (hlin_int.const_mul _)).add (hsq_int.const_mul _)
    refine hdom_int.mono' hmeas (hmem.mono fun y hy ↦ ?_)
    have htay := norm_taylor_rem_le_half_of_iteratedFDeriv_two_le hKconv hU hKU h𝔹 hM hy₀ hy
    have hsplit : 𝔹 (w y) = 𝔹 a + fderiv ℝ 𝔹 a (w y - a) +
        (𝔹 (w y) - 𝔹 a - fderiv ℝ 𝔹 a (w y - a)) := by abel
    calc ‖(𝔹 ∘ w) y‖
        = ‖𝔹 a + fderiv ℝ 𝔹 a (w y - a) + (𝔹 (w y) - 𝔹 a - fderiv ℝ 𝔹 a (w y - a))‖ := by
          rw [Function.comp_apply, ← hsplit]
      _ ≤ ‖𝔹 a‖ + ‖fderiv ℝ 𝔹 a‖ * ‖w y - a‖ + (M_𝔹 / 2) * ‖w y - a‖ ^ 2 :=
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) htay)).trans
            (add_le_add (add_le_add le_rfl ((fderiv ℝ 𝔹 a).le_opNorm _)) le_rfl)

end TaylorAndMeasurabilityHelpers

section QuadraticCommutator

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace F] in
/-- Automatic local integrability of $\mathbb{B} \circ w$ on the open $r$-thickening $N_r(D)$ for
every $w \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$ ($2 \le q \le \infty$) taking values almost
everywhere in a convex set $K \subseteq U$ on which $\|D^2\mathbb{B}\| \le M_{\mathbb{B}}$. -/
theorem MemAmbientPairBesov.locallyIntegrableOn_comp_thickening {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E}
    (hD : IsOpen D) {r : ℝ} (hr : 0 < r) (hsep : Metric.thickening r D ⊆ D₁) {K U : Set F}
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {M_𝔹 : ℝ} (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) (hq2 : 2 ≤ q) {w : E → F}
    (hw : MemAmbientPairBesov α q D D₁ μ w)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    LocallyIntegrableOn (𝔹 ∘ w) (Metric.thickening r D) μ := by
  have hq1 : 1 ≤ q := (one_le_two : (1 : ℝ≥0∞) ≤ 2).trans hq2
  refine locallyIntegrableOn_thickening_of_forall_shift_integrableOn hD hr hsep
    fun {C} hCc hCth {ξ} hξ ↦ integrableOn_comp_of_memLp_of_measure_lt_top
      ((measure_mono inter_subset_left).trans_lt hCc.measure_lt_top) hKconv hU hKU h𝔹 hM hq2
      ((memLp_shift_preimage_of_memAmbientPairBesov hq1 hw hξ).mono_measure
        (Measure.restrict_mono_set μ inter_subset_right))
      (ae_mono (Measure.restrict_mono_set μ (inter_subset_left.trans hCth)) hmem)

/-- Pointwise quadratic remainder identity for the Fréchet derivative of the $C^2$ mollifier
commutator: for $x \in D$,
$D((\mathbb{B} \circ w)_\varepsilon)(x) - D(\mathbb{B} \circ w_\varepsilon)(x) =
\int_E (D\zeta_\varepsilon)(z) \otimes
\bigl(\mathbb{B}(w(x - z)) - \mathbb{B}(w_\varepsilon(x)) -
D\mathbb{B}(w_\varepsilon(x))(w(x - z) - w_\varepsilon(x))\bigr)\,d\mu(z)$. -/
theorem fderiv_mollify_comp_sub_eq_integral {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {ε : ℝ} (hε : 0 < ε) {V : Set E} (hV : IsOpen V) {K U : Set F} (hK : IsClosed K ∨ IsOpen K)
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {w : E → F} (hw : LocallyIntegrableOn w V μ) (h𝔹w : LocallyIntegrableOn (𝔹 ∘ w) V μ) {x : E}
    (hx : Metric.closedBall x ε ⊆ V) (hmem : ∀ᵐ y ∂μ.restrict (Metric.ball x ε), w y ∈ K) :
    fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) x - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) x =
      ∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight
        (𝔹 (w (x - z)) - 𝔹 (mollify μ ζ ε w x) -
          fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z) - mollify μ ζ ε w x)) ∂μ := by
  have hwx_K : mollify μ ζ ε w x ∈ K := mollify_mem_of_convex hζ hε hw hx hK hKconv hmem
  have hchain : fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) x =
      (fderiv ℝ 𝔹 (mollify μ ζ ε w x)).comp (fderiv ℝ (mollify μ ζ ε w) x) :=
    fderiv_comp x ((h𝔹.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hKU hwx_K)))
      ((contDiffAt_mollify hζ hε hV hw hx).differentiableAt (by simp))
  have hint_df : Integrable (fderiv ℝ (mollifierScale ζ ε)) μ :=
    ((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((hζ.hasCompactSupport_mollifierScale hε).fderiv ℝ)
  have hint_c : ∀ c : G, Integrable (fun z ↦ (fderiv ℝ (mollifierScale ζ ε) z).smulRight c) μ :=
    fun c ↦ ((ContinuousLinearMap.smulRightL ℝ E G).flip c).integrable_comp hint_df
  have hint_𝔹w := integrable_fderiv_mollifierScale_smulRight_sub hζ hε h𝔹w hx
  have hint_w := integrable_fderiv_mollifierScale_smulRight_sub hζ hε hw hx
  let L : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
    ContinuousLinearMap.compL ℝ E F G (fderiv ℝ 𝔹 (mollify μ ζ ε w x))
  have hcomp_int : (fderiv ℝ 𝔹 (mollify μ ζ ε w x)).comp (fderiv ℝ (mollify μ ζ ε w) x) =
      ∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight
        (fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z))) ∂μ := by
    rw [fderiv_mollify_eq_integral hζ hε hV hw hx]
    have hL : (fderiv ℝ 𝔹 (mollify μ ζ ε w x)).comp
        (∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight (w (x - z)) ∂μ) =
        L (∫ z, (fderiv ℝ (mollifierScale ζ ε) z).smulRight (w (x - z)) ∂μ) := rfl
    rw [hL, ← L.integral_comp_comm hint_w]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ext v; simp [L])
  have hint_Lw : Integrable (fun z ↦ (fderiv ℝ (mollifierScale ζ ε) z).smulRight
      (fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z)))) μ :=
    (L.integrable_comp hint_w).congr (Eventually.of_forall fun z ↦ by ext v; simp [L])
  set c₀ : G := 𝔹 (mollify μ ζ ε w x) - fderiv ℝ 𝔹 (mollify μ ζ ε w x) (mollify μ ζ ε w x)
  have hsub1 := (integral_sub hint_𝔹w hint_Lw).symm
  have hsub2 := (integral_sub (hint_𝔹w.sub hint_Lw) (hint_c c₀)).symm
  dsimp only [Pi.sub_apply] at hsub1 hsub2
  rw [hchain, fderiv_mollify_eq_integral hζ hε hV h𝔹w hx, hcomp_int, hsub1, ← sub_zero (∫ z, _ ∂μ),
    ← integral_fderiv_mollifierScale_smulRight_const hζ hε c₀, hsub2]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  ext v; simp only [sub_apply, smulRight_apply, Function.comp_apply, map_sub, c₀, smul_sub]; abel

/-- Affine-map zero-commutator lemma: if $D^2\mathbb{B} = 0$ on a closed or open convex set
$K \subseteq U$, then
$D((\mathbb{B} \circ w)_\varepsilon)(x) = D(\mathbb{B} \circ w_\varepsilon)(x)$
for every $x$ with $\overline{B_\varepsilon(x)} \subseteq V$. -/
theorem fderiv_mollify_comp_sub_eq_zero_of_iteratedFDeriv_two_eq_zero {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {ε : ℝ} (hε : 0 < ε) {V : Set E} (hV : IsOpen V) {K U : Set F}
    (hK : IsClosed K ∨ IsOpen K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G}
    (h𝔹 : ContDiffOn ℝ 2 𝔹 U) (hD2 : ∀ u ∈ K, iteratedFDeriv ℝ 2 𝔹 u = 0) {w : E → F}
    (hw : LocallyIntegrableOn w V μ) (h𝔹w : LocallyIntegrableOn (𝔹 ∘ w) V μ) {x : E}
    (hx : Metric.closedBall x ε ⊆ V) (hmem : ∀ᵐ y ∂μ.restrict (Metric.ball x ε), w y ∈ K) :
    fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) x - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) x = 0 := by
  rw [fderiv_mollify_comp_sub_eq_integral hζ hε hV hK hKconv hU hKU h𝔹 hw h𝔹w hx hmem]
  have hwx_K : mollify μ ζ ε w x ∈ K := mollify_mem_of_convex hζ hε hw hx hK hKconv hmem
  have hsub_ae : ∀ᵐ z ∂μ.restrict (Metric.ball 0 ε), w (x - z) ∈ K := by
    have hmp := (Measure.measurePreserving_sub_left μ x).restrict_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (Metric.ball x ε)
    have hpre : (fun z ↦ x - z) ⁻¹' Metric.ball x ε = Metric.ball 0 ε := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre] at hmp; exact hmp.quasiMeasurePreserving.ae hmem
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hsub_ae
  refine integral_eq_zero_of_ae (hsub_ae.mono fun z hz ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hdz : fderiv ℝ (mollifierScale ζ ε) z = 0
  · simp [hdz]
  · have hb := hζ.support_fderiv_mollifierScale_subset hε (Function.mem_support.mpr hdz)
    have htay := norm_taylor_rem_le_half_of_iteratedFDeriv_two_le hKconv hU hKU h𝔹
      (M_𝔹 := 0) (fun u hu ↦ by simp [hD2 u hu]) hwx_K (hz hb)
    simp only [zero_div, zero_mul, norm_le_zero_iff] at htay
    rw [htay, ContinuousLinearMap.smulRight_zero]

/-- **Constantin–E–Titi / FGGW Quadratic $C^2$ Commutator Estimate** (fixed-radius extended-norm
form): for $0 < \varepsilon < r$, open $D$, closed or open convex $K \subseteq U$,
$\mathbb{B} \in C^2(U; G)$ with $\|D^2\mathbb{B}\| \le M_{\mathbb{B}}$ on $K$, $\alpha \ge 0$,
$2 \le q < \infty$, and $w, \mathbb{B} \circ w \in L^1_{\mathrm{loc}}(N_r(D), \mu)$ with
$w \in K$ a.e. on $N_r(D)$,
$\|D((\mathbb{B} \circ w)_\varepsilon) - D(\mathbb{B} \circ w_\varepsilon)\|_{L^{q/2}(D, \mu)}
\le 2 (\int_E \|D\zeta\|\,d\mu)\,M_{\mathbb{B}}\,\varepsilon^{2\alpha - 1}\,
|w|_{B^{\alpha,\infty}_q(D, r, \mu)}^2$. -/
theorem eLpNorm_fderiv_mollify_comp_sub_le {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {D : Set E} (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) {K U : Set F}
    (hK : IsClosed K ∨ IsOpen K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U)
    {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U) {M_𝔹 : ℝ} (hM0 : 0 ≤ M_𝔹)
    (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {w : E → F}
    (hw : LocallyIntegrableOn w (Metric.thickening r D) μ)
    (h𝔹w : LocallyIntegrableOn (𝔹 ∘ w) (Metric.thickening r D) μ)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
        (q / 2) (μ.restrict D) ≤
      ENNReal.ofReal (2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1)) *
        ambientBesovESeminorm α q D r μ w ^ 2 := by
  have hr : 0 < r := hε.trans hεr
  have hq1 : 1 ≤ q := (one_le_two : (1 : ℝ≥0∞) ≤ 2).trans hq2
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hp1 : 1 ≤ q / 2 := (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero)
    (Or.inl ENNReal.ofNat_ne_top)).mpr (by simpa using hq2)
  have hp0 : q / 2 ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : q / 2 ≠ ⊤ := ENNReal.div_ne_top hq_top two_ne_zero
  have hp_pos : 0 < (q / 2).toReal := ENNReal.toReal_pos hp0 hp_top
  have hp1_real : 1 ≤ (q / 2).toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_eq : (q / 2).toReal = q.toReal / 2 := by rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hmem_ball : ∀ x ∈ D, ∀ᵐ y ∂μ.restrict (Metric.ball x ε), w y ∈ K := fun x hx ↦
    ae_mono (Measure.restrict_mono_set μ (Metric.ball_subset_closedBall.trans
      (closedBall_subset_thickening_of_lt hεr hx))) hmem
  have hcd_𝔹w : ContDiffOn ℝ 1 (mollify μ ζ ε (𝔹 ∘ w)) D := fun x hx ↦
    ((contDiffAt_mollify hζ hε Metric.isOpen_thickening h𝔹w
      (closedBall_subset_thickening_of_lt hεr hx)).of_le (by simp)).contDiffWithinAt
  have hcd_w : ContDiffOn ℝ 1 (mollify μ ζ ε w) D := fun x hx ↦
    ((contDiffAt_mollify hζ hε Metric.isOpen_thickening hw
      (closedBall_subset_thickening_of_lt hεr hx)).of_le (by simp)).contDiffWithinAt
  have hcd_comp : ContDiffOn ℝ 1 (𝔹 ∘ mollify μ ζ ε w) D :=
    (h𝔹.of_le one_le_two).comp hcd_w fun x hx ↦
      hKU (mollify_mem_of_convex hζ hε hw (closedBall_subset_thickening_of_lt hεr hx) hK hKconv
        (hmem_ball x hx))
  have hm_comm : AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
      (μ.restrict D) :=
    ((hcd_𝔹w.continuousOn_fderiv_of_isOpen hD le_rfl).sub
      (hcd_comp.continuousOn_fderiv_of_isOpen hD le_rfl)).aestronglyMeasurable hD.measurableSet
  let wT : E → F := (Metric.thickening r D).indicator w
  have hwT_meas : AEStronglyMeasurable wT μ :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_thickening.measurableSet).mpr
      hw.aestronglyMeasurable
  let K₁ : E → E → ℝ≥0∞ := fun x z ↦
    ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ * ‖wT (x - z) - wT x‖ₑ ^ 2
  let K₂ : E → E → ℝ≥0∞ := fun x z ↦
    ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ * ‖mollify μ ζ ε w x - wT x‖ₑ ^ 2
  have hmeas_df : Measurable (fun p : E × E ↦ ‖fderiv ℝ (mollifierScale ζ ε) p.2‖ₑ) :=
    (((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp)).comp
      continuous_snd).eNorm.measurable
  have hwT_sub_meas :
      AEStronglyMeasurable (fun p : E × E ↦ wT (p.1 - p.2)) ((μ.restrict D).prod μ) :=
    (hwT_meas.comp_quasiMeasurePreserving (MeasureTheory.quasiMeasurePreserving_sub (μ := μ)
      (ν := μ))).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hwT_fst_meas : AEStronglyMeasurable (fun p : E × E ↦ wT p.1) ((μ.restrict D).prod μ) :=
    (hwT_meas.comp_fst (ν := μ)).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmoll_fst_meas : AEStronglyMeasurable (fun p : E × E ↦ mollify μ ζ ε w p.1)
      ((μ.restrict D).prod μ) :=
    (hcd_w.continuousOn.aestronglyMeasurable hD.measurableSet).comp_fst (ν := μ)
  have hK_aem : AEMeasurable (Function.uncurry fun x z ↦ K₁ x z + K₂ x z)
      ((μ.restrict D).prod μ) :=
    (hmeas_df.aemeasurable.mul ((hwT_sub_meas.sub hwT_fst_meas).eNorm.pow_const 2)).add
      (hmeas_df.aemeasurable.mul ((hmoll_fst_meas.sub hwT_fst_meas).eNorm.pow_const 2))
  have hpt : ∀ x ∈ D,
      ‖fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) x - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) x‖ₑ ≤
        ENNReal.ofReal M_𝔹 * ∫⁻ z, (K₁ x z + K₂ x z) ∂μ := fun x hx ↦ by
    have hcb := closedBall_subset_thickening_of_lt hεr hx
    rw [fderiv_mollify_comp_sub_eq_integral hζ hε Metric.isOpen_thickening hK hKconv hU hKU h𝔹
      hw h𝔹w hcb (hmem_ball x hx)]
    have hwx_K : mollify μ ζ ε w x ∈ K :=
      mollify_mem_of_convex hζ hε hw hcb hK hKconv (hmem_ball x hx)
    have hsub_ae : ∀ᵐ z ∂μ.restrict (Metric.ball 0 ε), w (x - z) ∈ K := by
      have hmp := (Measure.measurePreserving_sub_left μ x).restrict_preimage_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding (Metric.ball x ε)
      have hpre : (fun z ↦ x - z) ⁻¹' Metric.ball x ε = Metric.ball 0 ε := by
        ext z; simp [Metric.mem_ball, dist_eq_norm]
      rw [hpre] at hmp; exact hmp.quasiMeasurePreserving.ae (hmem_ball x hx)
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hsub_ae
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hsub_ae.mono fun z hz ↦ ?_)
    have hnorm : ‖(fderiv ℝ (mollifierScale ζ ε) z).smulRight
        (𝔹 (w (x - z)) - 𝔹 (mollify μ ζ ε w x) -
          fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z) - mollify μ ζ ε w x))‖ₑ =
        ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ *
          ‖𝔹 (w (x - z)) - 𝔹 (mollify μ ζ ε w x) -
            fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z) - mollify μ ζ ε w x)‖ₑ := by
      simp only [eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_smulRight_apply, ENNReal.coe_mul]
    rw [hnorm]
    by_cases hdz : fderiv ℝ (mollifierScale ζ ε) z = 0
    · simp only [K₁, K₂, hdz, eNorm_zero, zero_mul, add_zero, mul_zero, le_rfl]
    · have hb := hζ.support_fderiv_mollifierScale_subset hε (Function.mem_support.mpr hdz)
      have hzlt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hb
      have hx_th := Metric.self_subset_thickening hr D hx
      have hxz_th : x - z ∈ Metric.thickening r D :=
        hcb (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzlt.le)
      have htay := norm_taylor_rem_le_half_of_iteratedFDeriv_two_le hKconv hU hKU h𝔹 hM hwx_K
        (hz hb)
      have htri : ‖w (x - z) - mollify μ ζ ε w x‖ ^ 2 ≤
          2 * (‖w (x - z) - w x‖ ^ 2 + ‖mollify μ ζ ε w x - w x‖ ^ 2) := by
        have h1 : ‖w (x - z) - mollify μ ζ ε w x‖ ≤
            ‖w (x - z) - w x‖ + ‖mollify μ ζ ε w x - w x‖ := by
          have heq : w (x - z) - mollify μ ζ ε w x =
              (w (x - z) - w x) - (mollify μ ζ ε w x - w x) := by abel
          rw [heq]; exact norm_sub_le _ _
        have h2 : 0 ≤ (‖w (x - z) - w x‖ - ‖mollify μ ζ ε w x - w x‖) ^ 2 := sq_nonneg _
        nlinarith [norm_nonneg (w (x - z) - mollify μ ζ ε w x), norm_nonneg (w (x - z) - w x),
          norm_nonneg (mollify μ ζ ε w x - w x)]
      have hcomb : ‖𝔹 (w (x - z)) - 𝔹 (mollify μ ζ ε w x) -
            fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z) - mollify μ ζ ε w x)‖ ≤
          M_𝔹 * (‖w (x - z) - w x‖ ^ 2 + ‖mollify μ ζ ε w x - w x‖ ^ 2) :=
        htay.trans (by nlinarith)
      have hen : ‖𝔹 (w (x - z)) - 𝔹 (mollify μ ζ ε w x) -
            fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z) - mollify μ ζ ε w x)‖ₑ ≤
          ENNReal.ofReal M_𝔹 * (‖w (x - z) - w x‖ₑ ^ 2 + ‖mollify μ ζ ε w x - w x‖ₑ ^ 2) := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hcomb).trans ?_
        rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ofReal_norm]
      calc ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ *
              ‖𝔹 (w (x - z)) - 𝔹 (mollify μ ζ ε w x) -
                fderiv ℝ 𝔹 (mollify μ ζ ε w x) (w (x - z) - mollify μ ζ ε w x)‖ₑ
          ≤ ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ *
              (ENNReal.ofReal M_𝔹 *
                (‖w (x - z) - w x‖ₑ ^ 2 + ‖mollify μ ζ ε w x - w x‖ₑ ^ 2)) :=
            mul_le_mul_of_nonneg_left hen zero_le
        _ = ENNReal.ofReal M_𝔹 * (K₁ x z + K₂ x z) := by
            simp only [K₁, K₂, wT, Set.indicator_of_mem hx_th, Set.indicator_of_mem hxz_th]; ring
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ.restrict D) (ν := μ) hK_aem hp1_real
  have hI_le : ∀ z, (∫⁻ x in D, (K₁ x z + K₂ x z) ^ (q / 2).toReal ∂μ) ^ (1 / (q / 2).toReal) ≤
      ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ *
        (2 * ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2) := fun z ↦ by
    by_cases hdz : fderiv ℝ (mollifierScale ζ ε) z = 0
    · simp only [K₁, K₂, hdz, eNorm_zero, zero_mul, add_zero, ENNReal.zero_rpow_of_pos hp_pos,
        lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos), le_rfl]
    · have hb := hζ.support_fderiv_mollifierScale_subset hε (Function.mem_support.mpr hdz)
      have hzlt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hb
      have hfactor : ∀ x, (K₁ x z + K₂ x z) ^ (q / 2).toReal =
          ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ ^ (q / 2).toReal *
            (‖wT (x - z) - wT x‖ₑ ^ 2 + ‖mollify μ ζ ε w x - wT x‖ₑ ^ 2) ^ (q / 2).toReal :=
        fun x ↦ by dsimp only [K₁, K₂]; rw [← mul_add, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hcongr1 : (fun x ↦ wT (x - z) - wT x) =ᵐ[μ.restrict D] fwdDiff (-z) w :=
        (ae_restrict_mem hD.measurableSet).mono fun x hx ↦ by
          have hx_th := Metric.self_subset_thickening hr D hx
          have hxz_th : x - z ∈ Metric.thickening r D :=
            closedBall_subset_thickening_of_lt hεr hx
              (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzlt.le)
          rw [fwdDiff_apply, ← sub_eq_add_neg]
          simp only [wT, Set.indicator_of_mem hx_th, Set.indicator_of_mem hxz_th]
      have hcongr2 : (fun x ↦ mollify μ ζ ε w x - wT x) =ᵐ[μ.restrict D]
          fun x ↦ mollify μ ζ ε w x - w x :=
        (ae_restrict_mem hD.measurableSet).mono fun x hx ↦ by
          simp only [wT, Set.indicator_of_mem (Metric.self_subset_thickening hr D hx)]
      have hm1_raw : AEStronglyMeasurable (fun x ↦ wT (x - z) - wT x) (μ.restrict D) :=
        ((hwT_meas.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ z).quasiMeasurePreserving).mono_measure
          Measure.restrict_le_self).sub (hwT_meas.mono_measure Measure.restrict_le_self)
      have hm2_raw : AEStronglyMeasurable (fun x ↦ mollify μ ζ ε w x - wT x) (μ.restrict D) :=
        (hcd_w.continuousOn.aestronglyMeasurable hD.measurableSet).sub
          (hwT_meas.mono_measure Measure.restrict_le_self)
      have htri_lp := ENNReal.lintegral_Lp_add_le (μ := μ.restrict D) (hp1 := hp1_real)
        (hm1_raw.eNorm.pow_const 2) (hm2_raw.eNorm.pow_const 2)
      have hsq_eq : ∀ {f : E → F}, AEStronglyMeasurable f (μ.restrict D) →
          (∫⁻ x in D, (‖f x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^ (1 / (q / 2).toReal) =
            eLpNorm f q (μ.restrict D) ^ 2 := fun {f} hf ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf]
        have hexp1 : ∀ x, (‖f x‖ₑ ^ 2) ^ (q / 2).toReal = ‖f x‖ₑ ^ q.toReal := fun x ↦ by
          rw [← ENNReal.rpow_natCast ‖f x‖ₑ 2, ← ENNReal.rpow_mul, hp_eq]
          simp [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
        simp_rw [hexp1]
        rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, hp_eq]
        congr 1; simp only [Nat.cast_ofNat]; field_simp
      have hsq_rpow : (ENNReal.ofReal (ε ^ α) * ambientBesovESeminorm α q D r μ w) ^ 2 =
          ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hε.le α),
          ← Real.rpow_natCast (ε ^ α) 2, ← Real.rpow_mul hε.le]; ring_nf
      have hterm1 : (∫⁻ x in D, (‖wT (x - z) - wT x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^
            (1 / (q / 2).toReal) ≤
          ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2 := by
        have hceq : (∫⁻ x in D, (‖wT (x - z) - wT x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^
            (1 / (q / 2).toReal) = eLpNorm (fwdDiff (-z) w) q (μ.restrict D) ^ 2 := by
          rw [← hsq_eq (hm1_raw.congr hcongr1)]; congr 1
          exact lintegral_congr_ae (hcongr1.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
        rw [hceq]
        by_cases hz0 : z = 0
        · subst hz0; simp
        · have hrpow_le : ENNReal.ofReal (‖-z‖ ^ α) ≤ ENNReal.ofReal (ε ^ α) := by
            rw [norm_neg]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg z) hzlt.le hα)
          have h1 := (eLpNorm_fwdDiff_le_ambientBesovESeminorm (α := α) (q := q) (D := D) (r := r)
            (μ := μ) w (neg_ne_zero.mpr hz0)
            (by rw [norm_neg]; exact hzlt.trans hεr)).trans
            (mul_le_mul_of_nonneg_right hrpow_le zero_le)
          exact (pow_le_pow_left' h1 2).trans_eq hsq_rpow
      have hterm2 : (∫⁻ x in D, (‖mollify μ ζ ε w x - wT x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^
            (1 / (q / 2).toReal) ≤
          ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2 := by
        have hceq : (∫⁻ x in D, (‖mollify μ ζ ε w x - wT x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^
            (1 / (q / 2).toReal) =
            eLpNorm (fun x ↦ mollify μ ζ ε w x - w x) q (μ.restrict D) ^ 2 := by
          rw [← hsq_eq (hm2_raw.congr hcongr2)]; congr 1
          exact lintegral_congr_ae (hcongr2.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
        rw [hceq]
        exact (pow_le_pow_left' (eLpNorm_mollify_sub_le hζ hD hε hεr hα hq1 hq_top hw) 2).trans_eq
          hsq_rpow
      calc (∫⁻ x in D, (‖wT (x - z) - wT x‖ₑ ^ 2 + ‖mollify μ ζ ε w x - wT x‖ₑ ^ 2) ^
              (q / 2).toReal ∂μ) ^ (1 / (q / 2).toReal)
          ≤ (∫⁻ x in D, (‖wT (x - z) - wT x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^ (1 / (q / 2).toReal) +
            (∫⁻ x in D, (‖mollify μ ζ ε w x - wT x‖ₑ ^ 2) ^ (q / 2).toReal ∂μ) ^
              (1 / (q / 2).toReal) := by
            dsimp only [Pi.add_apply] at htri_lp; exact htri_lp
        _ ≤ ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2 +
            ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2 :=
            add_le_add hterm1 hterm2
        _ = 2 * ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2 := by ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_comm]
  calc (∫⁻ x in D, ‖fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) x - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) x‖ₑ ^
          (q / 2).toReal ∂μ) ^ (1 / (q / 2).toReal)
      ≤ (∫⁻ x in D, (ENNReal.ofReal M_𝔹 * ∫⁻ z, (K₁ x z + K₂ x z) ∂μ) ^ (q / 2).toReal ∂μ) ^
          (1 / (q / 2).toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_restrict_mem hD.measurableSet).mono fun x hx ↦
          ENNReal.rpow_le_rpow (hpt x hx) hp_pos.le)) (one_div_pos.mpr hp_pos).le
    _ = ENNReal.ofReal M_𝔹 * (∫⁻ x in D, (∫⁻ z, (K₁ x z + K₂ x z) ∂μ) ^ (q / 2).toReal ∂μ) ^
          (1 / (q / 2).toReal) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal M_𝔹 *
          ∫⁻ z, (∫⁻ x in D, (K₁ x z + K₂ x z) ^ (q / 2).toReal ∂μ) ^ (1 / (q / 2).toReal) ∂μ :=
        mul_le_mul_of_nonneg_left hmink zero_le
    _ ≤ ENNReal.ofReal M_𝔹 *
          ∫⁻ z, ‖fderiv ℝ (mollifierScale ζ ε) z‖ₑ *
            (2 * ENNReal.ofReal (ε ^ (2 * α)) * ambientBesovESeminorm α q D r μ w ^ 2) ∂μ :=
        mul_le_mul_of_nonneg_left (lintegral_mono hI_le) zero_le
    _ = ENNReal.ofReal (2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1)) *
          ambientBesovESeminorm α q D r μ w ^ 2 := by
        rw [lintegral_mul_const _
          ((hζ.contDiff_mollifierScale ε).continuous_fderiv (by simp)).eNorm.measurable,
          lintegral_enorm_fderiv_mollifierScale hζ hε]
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h2]
        have hnn1 : 0 ≤ ε⁻¹ * ∫ z, ‖fderiv ℝ ζ z‖ ∂μ :=
          mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ ↦ norm_nonneg _)
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hM0,
          ← ENNReal.ofReal_mul (mul_nonneg hM0 hnn1),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM0 hnn1) zero_le_two)]
        congr 2; rw [Real.rpow_sub hε, Real.rpow_one, div_eq_mul_inv]; ring

/-- Extended-norm homogeneous quadratic $C^2$ commutator bound for ambient-pair Besov functions
$w \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$ valued a.e. in a closed or open convex $K \subseteq U$,
requiring zero auxiliary integrability assumptions on $\mathbb{B} \circ w$. -/
theorem eLpNorm_fderiv_mollify_comp_sub_le_besov {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {D D₁ : Set E} (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hsep : Metric.thickening r D ⊆ D₁) {K U : Set F} (hK : IsClosed K ∨ IsOpen K)
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {M_𝔹 : ℝ} (hM0 : 0 ≤ M_𝔹) (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {α : ℝ}
    (hα : 0 ≤ α) {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {w : E → F}
    (hw : MemAmbientPairBesov α q D D₁ μ w)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
        (q / 2) (μ.restrict D) ≤
      ENNReal.ofReal (2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1)) *
        ambientPairBesovESeminorm α q D D₁ μ w ^ 2 := by
  have hq1 : 1 ≤ q := (one_le_two : (1 : ℝ≥0∞) ≤ 2).trans hq2
  have hr : 0 < r := hε.trans hεr
  have hw_loc := hw.locallyIntegrableOn_thickening hD hq1 hr hsep
  have h𝔹w_loc := hw.locallyIntegrableOn_comp_thickening hD hr hsep hKconv hU hKU h𝔹 hM hq2 hmem
  exact (eLpNorm_fderiv_mollify_comp_sub_le hζ hD hε hεr hK hKconv hU hKU h𝔹 hM0 hM hα hq2 hq_top
    hw_loc h𝔹w_loc hmem).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (ambientBesovESeminorm_le_ambientPairBesovESeminorm α q hsep μ w) 2)
      zero_le)

/-- Real-valued homogeneous quadratic $C^2$ commutator bound for
$w \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$. -/
theorem toReal_eLpNorm_fderiv_mollify_comp_sub_le_besov {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {D D₁ : Set E} (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hsep : Metric.thickening r D ⊆ D₁) {K U : Set F} (hK : IsClosed K ∨ IsOpen K)
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {M_𝔹 : ℝ} (hM0 : 0 ≤ M_𝔹) (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {α : ℝ}
    (hα : 0 ≤ α) {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {w : E → F}
    (hw : MemAmbientPairBesov α q D D₁ μ w)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    (eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
        (q / 2) (μ.restrict D)).toReal ≤
      2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1) *
        ambientPairBesovSeminorm α q D D₁ μ w ^ 2 := by
  have hest := eLpNorm_fderiv_mollify_comp_sub_le_besov hζ hD hε hεr hsep hK hKconv hU hKU h𝔹 hM0
    hM hα hq2 hq_top hw hmem
  have hrhs_lt : ENNReal.ofReal (2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1)) *
      ambientPairBesovESeminorm α q D D₁ μ w ^ 2 < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hw.2)
  have htr := ENNReal.toReal_mono hrhs_lt.ne hest
  have hc_nn : 0 ≤ 2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)) hM0)
      (Real.rpow_nonneg hε.le _)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, ENNReal.toReal_pow,
    ← ambientPairBesovSeminorm_def] at htr

/-- Real-valued inhomogeneous $(1 + |w|_{B^{\alpha,\infty}_q(D; D_1, \mu)}^2)$ quadratic $C^2$
commutator bound. -/
theorem toReal_eLpNorm_fderiv_mollify_comp_sub_le_one_add_sq {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {D D₁ : Set E} (hD : IsOpen D) {ε r : ℝ} (hε : 0 < ε)
    (hεr : ε < r) (hsep : Metric.thickening r D ⊆ D₁) {K U : Set F} (hK : IsClosed K ∨ IsOpen K)
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {M_𝔹 : ℝ} (hM0 : 0 ≤ M_𝔹) (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {α : ℝ}
    (hα : 0 ≤ α) {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {w : E → F}
    (hw : MemAmbientPairBesov α q D D₁ μ w)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    (eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
        (q / 2) (μ.restrict D)).toReal ≤
      2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1) *
        (1 + ambientPairBesovSeminorm α q D D₁ μ w ^ 2) := by
  have htr := toReal_eLpNorm_fderiv_mollify_comp_sub_le_besov hζ hD hε hεr hsep hK hKconv hU hKU
    h𝔹 hM0 hM hα hq2 hq_top hw hmem
  have hc_nn : 0 ≤ 2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹 * ε ^ (2 * α - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)) hM0)
      (Real.rpow_nonneg hε.le _)
  exact htr.trans (mul_le_mul_of_nonneg_left (by linarith) hc_nn)

/-- Mazur compact convex hull separation: every compact subset $C_0 \subseteq K$ of an open convex
subset $K$ of a Banach space $F$ is contained in a compact closed convex subset $K_1 \subseteq K$.
-/
theorem exists_isCompact_isClosed_convex_subset_of_isCompact {C₀ K : Set F} (hC₀ : IsCompact C₀)
    (hK : IsOpen K) (hKconv : Convex ℝ K) (hC₀K : C₀ ⊆ K) :
    ∃ K₁ : Set F, IsCompact K₁ ∧ IsClosed K₁ ∧ Convex ℝ K₁ ∧ C₀ ⊆ K₁ ∧ K₁ ⊆ K := by
  let K₁ : Set F := closure (convexHull ℝ C₀)
  have hK₁_comp : IsCompact K₁ := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨((isCompact_iff_totallyBounded_isComplete.mp hC₀).1.convexHull).closure,
      isClosed_closure.isComplete⟩
  refine ⟨K₁, hK₁_comp, isClosed_closure, (convex_convexHull ℝ C₀).closure,
    (subset_convexHull ℝ C₀).trans subset_closure, ?_⟩
  obtain ⟨δ, hδ, hth⟩ := hC₀.exists_thickening_subset_open hK hC₀K
  intro w hw
  obtain ⟨u, hu, hwu⟩ := Metric.mem_closure_iff.mp hw δ hδ
  let z : F := w - u
  have hpre_conv : Convex ℝ ((fun x : F ↦ x + z) ⁻¹' K) := by
    intro x hx y hy a b ha hb hab
    have heq : a • x + b • y + z = a • (x + z) + b • (y + z) := by
      calc a • x + b • y + z = a • x + b • y + (a + b) • z := by rw [hab, one_smul]
        _ = a • (x + z) + b • (y + z) := by module
    rw [mem_preimage, heq]; exact hKconv hx hy ha hb hab
  have hC₀_pre : C₀ ⊆ (fun x : F ↦ x + z) ⁻¹' K := fun c hc ↦
    hth (Metric.mem_thickening_iff.mpr ⟨c, hc, by simpa [z, dist_eq_norm] using hwu⟩)
  simpa [z] using convexHull_min hC₀_pre hpre_conv hu

omit [CompleteSpace F] [CompleteSpace G] in
private lemma exists_iteratedFDeriv_two_bound_on_isCompact {K₁ K : Set F} (hK : IsOpen K)
    {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 K) (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ K) :
    ∃ M_𝔹 ≥ 0, ∀ w ∈ K₁, ‖iteratedFDeriv ℝ 2 𝔹 w‖ ≤ M_𝔹 := by
  have h𝔹' : ContDiffOn ℝ 1 (fderiv ℝ 𝔹) K :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hK).mp h𝔹).2.2
  have h𝔹'' : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ 𝔹)) K :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hK).mp h𝔹').2.2
  have hcont : ContinuousOn (fun w ↦ ‖iteratedFDeriv ℝ 2 𝔹 w‖) K₁ :=
    (ContinuousOn.norm h𝔹''.continuousOn |>.mono hK₁K).congr fun w _ ↦ by
      dsimp only; rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  obtain ⟨C, hC⟩ := hK₁.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right C 0, fun w hw ↦ ?_⟩
  have hle := hC w hw
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
  exact hle.trans (le_max_left C 0)

/-- Compact-closure quadratic $C^2$ commutator theorem: on a bounded open domain $D \subset E$ with
open $D_1 \supset \overline{D}$, if $K \subseteq F$ is open convex, $\mathbb{B} \in C^2(K; G)$,
$w \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$ ($\alpha \ge 0$, $2 \le q < \infty$), and
$\overline{w(D_1)}$ is a compact subset of $K$, then there exist $r > 0$ ($N_r(D) \subseteq D_1$)
and $C \ge 0$ such that for every $\varepsilon \in (0, r)$, both the homogeneous $|w|^2$ and
inhomogeneous $(1 + |w|^2)$ $L^{q/2}(D, \mu)$ commutator bounds hold. -/
theorem exists_pos_forall_fderiv_mollify_comp_sub_le_of_isCompact_closure {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {D D₁ : Set E} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hD₁ : IsOpen D₁) (hcl : closure D ⊆ D₁) {K : Set F} (hK : IsOpen K) (hKconv : Convex ℝ K)
    {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 K) {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    (hq_top : q ≠ ⊤) {w : E → F} (hw : MemAmbientPairBesov α q D D₁ μ w)
    (himg_comp : IsCompact (closure (w '' D₁))) (himg_sub : closure (w '' D₁) ⊆ K) :
    ∃ r > 0, ∃ C ≥ 0, Metric.thickening r D ⊆ D₁ ∧ ∀ ε ∈ Ioo (0 : ℝ) r,
      (eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
          (q / 2) (μ.restrict D)).toReal ≤
        C * ε ^ (2 * α - 1) * ambientPairBesovSeminorm α q D D₁ μ w ^ 2 ∧
      (eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
          (q / 2) (μ.restrict D)).toReal ≤
        C * ε ^ (2 * α - 1) * (1 + ambientPairBesovSeminorm α q D D₁ μ w ^ 2) := by
  obtain ⟨r, hr, hr_cl⟩ := hbdd.isCompact_closure.exists_thickening_subset_open hD₁ hcl
  have hsep : Metric.thickening r D ⊆ D₁ :=
    (Metric.thickening_subset_of_subset r subset_closure).trans hr_cl
  obtain ⟨K₁, hK₁_comp, hK₁_cl, hK₁_conv, hC₀_K₁, hK₁_K⟩ :=
    exists_isCompact_isClosed_convex_subset_of_isCompact himg_comp hK hKconv himg_sub
  obtain ⟨M_𝔹, hM0, hM⟩ := exists_iteratedFDeriv_two_bound_on_isCompact hK h𝔹 hK₁_comp hK₁_K
  have hmem_K₁ : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K₁ :=
    (ae_restrict_mem Metric.isOpen_thickening.measurableSet).mono fun y hy ↦
      hC₀_K₁ (subset_closure (mem_image_of_mem w (hsep hy)))
  let C : ℝ := 2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)) hM0
  refine ⟨r, hr, C, hC_nn, hsep, fun ε hε ↦ ?_⟩
  exact ⟨toReal_eLpNorm_fderiv_mollify_comp_sub_le_besov hζ hD hε.1 hε.2 hsep (Or.inl hK₁_cl)
      hK₁_conv hK hK₁_K h𝔹 hM0 hM hα hq2 hq_top hw hmem_K₁,
    toReal_eLpNorm_fderiv_mollify_comp_sub_le_one_add_sq hζ hD hε.1 hε.2 hsep (Or.inl hK₁_cl)
      hK₁_conv hK hK₁_K h𝔹 hM0 hM hα hq2 hq_top hw hmem_K₁⟩

/-- Supercritical Onsager–Besov commutator vanishing ($\alpha > 1/2$): as $\varepsilon \to 0^+$,
$\|D((\mathbb{B} \circ w)_\varepsilon) - D(\mathbb{B} \circ w_\varepsilon)\|_{L^{q/2}(D, \mu)}
\to 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_eLpNorm_fderiv_mollify_comp_sub_zero {ζ : E → ℝ} (hζ : IsUnitBallMollifier μ ζ)
    {D D₁ : Set E} (hD : IsOpen D) {r : ℝ} (hr : 0 < r) (hsep : Metric.thickening r D ⊆ D₁)
    {K U : Set F} (hK : IsClosed K ∨ IsOpen K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U)
    {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U) {M_𝔹 : ℝ} (hM0 : 0 ≤ M_𝔹)
    (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {α : ℝ} (hα : 1 / 2 < α) {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {w : E → F} (hw : MemAmbientPairBesov α q D D₁ μ w)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    Tendsto (fun ε : ℝ ↦
      eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
        (q / 2) (μ.restrict D)) (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := 2 * (∫ z, ‖fderiv ℝ ζ z‖ ∂μ) * M_𝔹
  have hp_pos : 0 < 2 * α - 1 := by linarith
  have hα0 : 0 ≤ α := by linarith
  have hrpow : Tendsto (fun ε : ℝ ↦ C * ε ^ (2 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 * α - 1)) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        |>.trans (by rw [Real.zero_rpow hp_pos.ne'])
    simpa [mul_zero] using h0.const_mul C
  have htop : Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal (C * ε ^ (2 * α - 1)) * ambientPairBesovESeminorm α q D D₁ μ w ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (C * ε ^ (2 * α - 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.pow_lt_top hw.2).ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  exact eLpNorm_fderiv_mollify_comp_sub_le_besov hζ hD hε.1 hε.2 hsep hK hKconv hU hKU h𝔹 hM0 hM
    hα0 hq2 hq_top hw hmem

/-- Supercritical Onsager–Besov commutator vanishing ($\alpha > 1/2$) in $\mathbb{R}$. -/
theorem tendsto_toReal_eLpNorm_fderiv_mollify_comp_sub_zero {ζ : E → ℝ}
    (hζ : IsUnitBallMollifier μ ζ) {D D₁ : Set E} (hD : IsOpen D) {r : ℝ} (hr : 0 < r)
    (hsep : Metric.thickening r D ⊆ D₁) {K U : Set F} (hK : IsClosed K ∨ IsOpen K)
    (hKconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {𝔹 : F → G} (h𝔹 : ContDiffOn ℝ 2 𝔹 U)
    {M_𝔹 : ℝ} (hM0 : 0 ≤ M_𝔹) (hM : ∀ u ∈ K, ‖iteratedFDeriv ℝ 2 𝔹 u‖ ≤ M_𝔹) {α : ℝ}
    (hα : 1 / 2 < α) {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {w : E → F}
    (hw : MemAmbientPairBesov α q D D₁ μ w)
    (hmem : ∀ᵐ y ∂μ.restrict (Metric.thickening r D), w y ∈ K) :
    Tendsto (fun ε : ℝ ↦
      (eLpNorm (fun y ↦ fderiv ℝ (mollify μ ζ ε (𝔹 ∘ w)) y - fderiv ℝ (𝔹 ∘ mollify μ ζ ε w) y)
        (q / 2) (μ.restrict D)).toReal) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
      (tendsto_eLpNorm_fderiv_mollify_comp_sub_zero hζ hD hr hsep hK hKconv hU hKU h𝔹 hM0 hM
        hα hq2 hq_top hw hmem)

end QuadraticCommutator

end MeasureTheory
