/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.FourierDecoupling.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Spatial Localization and Global-to-Local Hypersurface Extension Decoupling

This module develops reusable spatial localization and global-to-local decoupling infrastructure
for hypersurface Fourier extension operators `graphExtension ψ Q g` on
`EuclideanSpace ℝ (Fin (d + 1))`, building on
`PaperLib.Analysis.HarmonicAnalysis.FourierDecoupling.Basic`:

* **Ball-adapted Schwartz spatial localizers**: `envRadialBump`, `envRadialSchwartz`,
  `ballEnvelopeFreq`, and `ballEnvelope d hR x₀`, constructed as the inverse Fourier transform of a
  frequency-localized smooth radial bump supported in `Metric.closedBall 0 (1 / (8 * R))`,
  satisfying `1 ≤ ‖ballEnvelope d hR x₀ x‖` on `Metric.ball x₀ R` and rapid decay
  `‖ballEnvelope d hR x₀ x‖ ≤ ballEnvelopeConst d * ballWeight (d + 1) x₀ R x` globally.
* **Spatial `L^p` comparison**: `eLpNorm_restrict_ball_le_ballEnvelope` bounding the restricted ball
  `L^p` norm by the global `L^p` norm after multiplying by `ballEnvelope`, and
  `eLpNorm_ballEnvelope_mul_le_ballWeightMeasure` bounding the global localized `L^p` norm (`1 ≤ p`)
  by the `ballWeightMeasure (d + 1) x₀ R`-weighted `L^p` norm.
* **Temperate growth and Schwartz localization of `graphExtension`**:
  `contDiff_graphExtension`, `graphExtension_hasTemperateGrowth`, and `graphExtensionSchwartz`,
  together with finite a.e.-disjoint additivity `graphExtensionSchwartz_biUnion_aeDisjoint`,
  the exact Fubini frequency formula `fourier_graphExtensionSchwartz`, and the frequency support
  inclusions `tsupport_fourier_graphExtensionSchwartz_subset` and
  `tsupport_fourier_graphExtensionSchwartz_ballEnvelope_subset`.
* **Global-to-local decoupling bridge & non-vacuity witnesses**:
  `eLpNorm_graphExtension_ball_le_of_schwartz_decoupling` converting a global `ℓ²(L^p)` decoupling
  inequality for spatially localized Schwartz extension pieces into a local ball-to-weighted-ball
  `ℓ²(L^p)` decoupling inequality for `graphExtension`, unconditionally instantiated via trivial
  decoupling in `eLpNorm_graphExtension_ball_le_sqrt_card_mul_l2`, together with concrete unit-ball
  and unit-cube witnesses `one_le_norm_ballEnvelope_unitBall` and
  `exists_nonzero_graphExtensionSchwartz_unitCube`.

## Main declarations

* `PaperLib.MeasureTheory.envRadialBump`, `PaperLib.MeasureTheory.envRadialSchwartz`: canonical
  radial bump and complex Schwartz cutoff on `EuclideanSpace ℝ (Fin n)` with `rIn = 1 / 4` and
  `rOut = 1 / 2`.
* `PaperLib.MeasureTheory.ballEnvelopeFreq`, `PaperLib.MeasureTheory.ballEnvelope`,
  `PaperLib.MeasureTheory.ballEnvelopeConst`: compactly supported frequency bump, Schwartz spatial
  localizer adapted to `Metric.ball x₀ R` (`0 < R`), and its dimension-dependent rapid-decay
  constant.
* `PaperLib.MeasureTheory.ballEnvelope_fourier_apply`,
  `PaperLib.MeasureTheory.ballEnvelope_fourier_tsupport`,
  `PaperLib.MeasureTheory.one_le_norm_ballEnvelope`,
  `PaperLib.MeasureTheory.norm_ballEnvelope_le_ballWeight`,
  `PaperLib.MeasureTheory.eLpNorm_restrict_ball_le_ballEnvelope`,
  `PaperLib.MeasureTheory.eLpNorm_ballEnvelope_mul_le_ballWeightMeasure`: Fourier support, lower
  bound, polynomial ball-weight decay, and `L^p` localization bounds for `ballEnvelope`.
* `PaperLib.MeasureTheory.contDiff_graphExtension`,
  `PaperLib.MeasureTheory.graphExtension_hasTemperateGrowth`,
  `PaperLib.MeasureTheory.graphExtensionSchwartz`: smoothness, temperate growth, and Schwartz
  spatial localization of `graphExtension`.
* `PaperLib.MeasureTheory.graphExtensionSchwartz_biUnion_aeDisjoint`,
  `PaperLib.MeasureTheory.fourier_graphExtensionSchwartz`,
  `PaperLib.MeasureTheory.tsupport_fourier_graphExtensionSchwartz_subset`,
  `PaperLib.MeasureTheory.tsupport_fourier_graphExtensionSchwartz_ballEnvelope_subset`: finite
  additivity and Fourier support localization near the graph of `ψ`.
* `PaperLib.MeasureTheory.eLpNorm_graphExtension_ball_le_of_schwartz_decoupling`,
  `PaperLib.MeasureTheory.eLpNorm_graphExtension_ball_le_of_schwartz_decoupling_of_forall`,
  `PaperLib.MeasureTheory.eLpNorm_graphExtension_ball_le_sqrt_card_mul_l2`,
  `PaperLib.MeasureTheory.one_le_norm_ballEnvelope_unitBall`,
  `PaperLib.MeasureTheory.exists_nonzero_graphExtensionSchwartz_unitCube`: global-to-local
  decoupling bridge and non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal Real BigOperators FourierTransform SchwartzMap RealInnerProductSpace
  ContDiff

namespace PaperLib.MeasureTheory

/-! ### Canonical ball-adapted Schwartz spatial localizer -/

section BallEnvelope

/-- Canonical radial smooth bump function on `EuclideanSpace ℝ (Fin n)` equal to `1` on
`Metric.closedBall 0 (1 / 4)` and supported on `Metric.ball 0 (1 / 2)`. -/
def envRadialBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by norm_num

theorem envRadialBump_def (n : ℕ) :
    envRadialBump n = ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩ := by
  rfl

@[simp, grind =]
theorem envRadialBump_rIn (n : ℕ) : (envRadialBump n).rIn = 1 / 4 := by
  rfl

@[simp, grind =]
theorem envRadialBump_rOut (n : ℕ) : (envRadialBump n).rOut = 1 / 2 := by
  rfl

/-- Complex-valued Schwartz function wrapping `envRadialBump n` on `EuclideanSpace ℝ (Fin n)`. -/
def envRadialSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((envRadialBump n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (envRadialBump n).contDiff)

theorem envRadialSchwartz_def (n : ℕ) :
    envRadialSchwartz n =
      ((envRadialBump n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (envRadialBump n).contDiff) := by
  rfl

@[simp, grind =]
theorem envRadialSchwartz_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    envRadialSchwartz n ξ = (envRadialBump n ξ : ℂ) := by
  rfl

@[grind =]
theorem envRadialSchwartz_re (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (envRadialSchwartz n ξ).re = envRadialBump n ξ := by
  rfl

/-- Strict positivity of the real integral `∫ u, (envRadialSchwartz n u).re`. -/
theorem integral_envRadialSchwartz_re_pos (n : ℕ) :
    0 < ∫ u : EuclideanSpace ℝ (Fin n), (envRadialSchwartz n u).re := by
  simpa only [envRadialSchwartz_re] using (envRadialBump n).integral_pos (μ := volume)

/-- Smooth compactly supported frequency profile on `EuclideanSpace ℝ (Fin (d + 1))` given by
`ξ ↦ ((2 / I₀) * (4 * R) ^ (d + 1)) * 𝐞 (-⟪x₀, ξ⟫) * envRadialSchwartz (d + 1) ((4 * R) • ξ)`,
where `I₀ = ∫ u, (envRadialSchwartz (d + 1) u).re`. -/
def ballEnvelopeFreq (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (((2 / ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re) *
          (4 * R) ^ (d + 1) : ℝ) : ℂ) *
        (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ))
    (by
      have h4R : (4 * R : ℝ) ≠ 0 := by positivity
      have hcs : HasCompactSupport
          (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ envRadialSchwartz (d + 1) ((4 * R) • ξ)) :=
        ((envRadialBump (d + 1)).hasCompactSupport.comp_left Complex.ofReal_zero).comp_smul h4R
      exact hcs.mul_left)
    (by
      have hchar : ContDiff ℝ ∞
          (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ)) := by
        have heq :
            (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ)) =
              fun ξ ↦ Complex.exp (((-(2 * π * ⟪x₀, ξ⟫) : ℝ) : ℂ) * Complex.I) := by
          ext ξ
          simp [Real.fourierChar_apply]
        rw [heq]
        have hlin : ContDiff ℝ ∞
            (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ -(2 * π * ⟪x₀, ξ⟫)) :=
          (contDiff_const.mul (innerSL ℝ x₀).contDiff).neg
        exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const)
      have hbump : ContDiff ℝ ∞
          (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ envRadialSchwartz (d + 1) ((4 * R) • ξ)) :=
        ((envRadialSchwartz (d + 1)).smooth ⊤).comp (contDiff_const_smul (4 * R))
      exact (contDiff_const.mul hchar).mul hbump)

@[simp, grind =]
theorem ballEnvelopeFreq_apply (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ballEnvelopeFreq d hR x₀ ξ =
      (((2 / ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re) *
          (4 * R) ^ (d + 1) : ℝ) : ℂ) *
        (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ) := by
  rfl

/-- Ball-adapted Schwartz spatial localizer on `EuclideanSpace ℝ (Fin (d + 1))` centered at `x₀`
at scale `R > 0`, defined as the inverse Fourier transform `𝓕⁻ (ballEnvelopeFreq d hR x₀)`. -/
def ballEnvelope (d : ℕ) {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  𝓕⁻ (ballEnvelopeFreq d hR x₀)

theorem ballEnvelope_def (d : ℕ) {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    ballEnvelope d hR x₀ = 𝓕⁻ (ballEnvelopeFreq d hR x₀) := by
  rfl

@[simp, grind =]
theorem ballEnvelope_fourier_apply (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕 (ballEnvelope d hR x₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ξ =
      (((2 / ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re) *
          (4 * R) ^ (d + 1) : ℝ) : ℂ) *
        (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ) := by
  change (𝓕 (ballEnvelope d hR x₀)) ξ = _
  rw [ballEnvelope_def, FourierTransform.fourier_fourierInv_eq, ballEnvelopeFreq_apply]

/-- Explicit spatial representation of `ballEnvelope` as a translated and `(4 * R)`-rescaled
inverse Fourier transform of `envRadialSchwartz (d + 1)`. -/
theorem ballEnvelope_apply_eq (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ x : EuclideanSpace ℝ (Fin (d + 1))) :
    ballEnvelope d hR x₀ x =
      ((2 / ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re : ℝ) : ℂ) *
        𝓕⁻ (envRadialSchwartz (d + 1) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          ((4 * R)⁻¹ • (x - x₀)) := by
  let I₀ : ℝ := ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re
  let φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := ballEnvelopeFreq d hR x₀
  rw [ballEnvelope_def]
  have hcoe : (𝓕⁻ φ) x = 𝓕⁻ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x := by
    rw [← SchwartzMap.fourierInv_coe]
  rw [hcoe, Real.fourierInv_eq]
  have hrew : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      Real.fourierChar ⟪ξ, x⟫ • (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ξ =
        (((2 / I₀) * (4 * R) ^ (d + 1) : ℝ) : ℂ) *
          (Real.fourierChar ⟪ξ, x - x₀⟫ • envRadialSchwartz (d + 1) ((4 * R) • ξ)) := by
    intro ξ
    have hinner : ⟪ξ, x⟫ + -⟪x₀, ξ⟫ = ⟪ξ, x - x₀⟫ := by
      rw [inner_sub_right, real_inner_comm x₀ ξ, sub_eq_add_neg]
    have hchar : (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ) =
        (Real.fourierChar ⟪ξ, x - x₀⟫ : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, hinner]
    change (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
        ((((2 / I₀) * (4 * R) ^ (d + 1) : ℝ) : ℂ) *
          (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ)) =
      (((2 / I₀) * (4 * R) ^ (d + 1) : ℝ) : ℂ) *
        ((Real.fourierChar ⟪ξ, x - x₀⟫ : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ))
    calc (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
          ((((2 / I₀) * (4 * R) ^ (d + 1) : ℝ) : ℂ) *
            (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ))
        = (((2 / I₀) * (4 * R) ^ (d + 1) : ℝ) : ℂ) *
            ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.fourierChar (-⟪x₀, ξ⟫) : ℂ)) *
            envRadialSchwartz (d + 1) ((4 * R) • ξ) := by ring
      _ = (((2 / I₀) * (4 * R) ^ (d + 1) : ℝ) : ℂ) *
            ((Real.fourierChar ⟪ξ, x - x₀⟫ : ℂ) * envRadialSchwartz (d + 1) ((4 * R) • ξ)) := by
            rw [hchar]; ring
  simp_rw [hrew]
  rw [integral_const_mul, ← Real.fourierInv_eq
    (fun ξ ↦ envRadialSchwartz (d + 1) ((4 * R) • ξ)) (x - x₀),
    TauCeti.fourierInv_comp_smul (envRadialSchwartz (d + 1) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      (4 * R) (x - x₀)]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  have hpos : 0 < (4 * R) ^ (d + 1) := by positivity
  rw [hfin, abs_of_pos hpos, Complex.real_smul]
  push_cast
  have hne : ((4 : ℂ) * (R : ℂ)) ^ (d + 1) ≠ 0 := by
    exact_mod_cast hpos.ne'
  field_simp [hne]
  rfl

/-- The closed frequency support of `ballEnvelope d hR x₀` is contained in
`Metric.closedBall 0 (1 / (8 * R))`. -/
theorem ballEnvelope_fourier_tsupport (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    tsupport (𝓕 (ballEnvelope d hR x₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      Metric.closedBall 0 (1 / (8 * R)) := by
  have hsupp : Function.support (𝓕 (ballEnvelope d hR x₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      Metric.closedBall 0 (1 / (8 * R)) := by
    intro ξ hξ
    rw [Function.mem_support, ballEnvelope_fourier_apply] at hξ
    have hbump_ne : envRadialBump (d + 1) ((4 * R) • ξ) ≠ 0 := by
      intro h0
      apply hξ
      simp [h0]
    have hmem : (4 * R) • ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 / 2) := by
      have hmem' : (4 * R) • ξ ∈ Function.support (envRadialBump (d + 1)) := hbump_ne
      rwa [(envRadialBump (d + 1)).support_eq, envRadialBump_rOut] at hmem'
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖ξ‖ ≤ (1 / 2) / (4 * R) := (le_div_iff₀' (by positivity)).2 hmem.le
    refine hle.trans_eq ?_
    ring
  exact closure_minimal hsupp Metric.isClosed_closedBall

/-- The closed frequency support of `ballEnvelope d hR x₀` is contained in the open ball
`Metric.ball 0 (1 / (4 * R))`. -/
theorem ballEnvelope_fourier_tsupport_subset_ball (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    tsupport (𝓕 (ballEnvelope d hR x₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      Metric.ball 0 (1 / (4 * R)) := by
  refine (ballEnvelope_fourier_tsupport d hR x₀).trans
    (Metric.closedBall_subset_ball ?_)
  exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)

/-- Lower bound `1 ≤ ‖ballEnvelope d hR x₀ x‖` at every point `x ∈ Metric.ball x₀ R`. -/
theorem one_le_norm_ballEnvelope (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ Metric.ball x₀ R) :
    1 ≤ ‖ballEnvelope d hR x₀ x‖ := by
  let I₀ : ℝ := ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re
  have hI₀_pos : 0 < I₀ := integral_envRadialSchwartz_re_pos (d + 1)
  let y : EuclideanSpace ℝ (Fin (d + 1)) := (4 * R)⁻¹ • (x - x₀)
  have hy_norm : ‖y‖ < 1 / 4 := by
    have hx_norm : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (4 * R)⁻¹ * ‖x - x₀‖ < (4 * R)⁻¹ * R := by gcongr
      _ = 1 / 4 := by field_simp
  have hint_in : Integrable
      (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.fourierChar ⟪u, y⟫ • (envRadialSchwartz (d + 1) u)) volume := by
    refine (envRadialSchwartz (d + 1)).integrable.norm.mono' ?_
      (ae_of_all _ fun u ↦ by simp [Circle.norm_smul])
    exact ((Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const)).smul
        (envRadialSchwartz (d + 1)).continuous).aestronglyMeasurable
  have hre_int : (𝓕⁻ (envRadialSchwartz (d + 1) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) y).re =
      ∫ u : EuclideanSpace ℝ (Fin (d + 1)),
        Real.cos (2 * π * ⟪u, y⟫) * envRadialBump (d + 1) u := by
    rw [Real.fourierInv_eq]
    have hcomm := (Complex.reCLM.integral_comp_comm hint_in).symm
    refine hcomm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
    change ((Real.fourierChar ⟪u, y⟫ : ℂ) * (envRadialBump (d + 1) u : ℂ)).re =
      Real.cos (2 * π * ⟪u, y⟫) * envRadialBump (d + 1) u
    rw [Real.fourierChar_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp
  have hpt : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
      (1 / 2 : ℝ) * envRadialBump (d + 1) u ≤
        Real.cos (2 * π * ⟪u, y⟫) * envRadialBump (d + 1) u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 / 2)
    · have hu_norm : ‖u‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hinner : |⟪u, y⟫| ≤ 1 / 8 := by
        calc |⟪u, y⟫| ≤ ‖u‖ * ‖y‖ := abs_real_inner_le_norm u y
          _ ≤ (1 / 2) * (1 / 4) :=
              mul_le_mul hu_norm.le hy_norm.le (norm_nonneg _) (by positivity)
          _ = 1 / 8 := by norm_num
      have hang : |2 * π * ⟪u, y⟫| ≤ π / 3 := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * π * ⟪u, y⟫) := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hang
      exact mul_le_mul_of_nonneg_right hcos (envRadialBump (d + 1)).nonneg
    · have hzero : envRadialBump (d + 1) u = 0 := by
        apply (envRadialBump (d + 1)).zero_of_le_dist
        rw [envRadialBump_rOut]
        simpa [Metric.mem_ball] using hu
      simp [hzero]
  have hbump_int : Integrable (envRadialBump (d + 1)) volume := by
    simpa only [Function.comp_def, Complex.reCLM_apply, envRadialSchwartz_re] using
      Complex.reCLM.integrable_comp (envRadialSchwartz (d + 1)).integrable
  have hint_cos : Integrable
      (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.cos (2 * π * ⟪u, y⟫) * envRadialBump (d + 1) u) volume := by
    refine hbump_int.mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_id.inner continuous_const))).mul
          (envRadialBump (d + 1)).continuous).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (envRadialBump (d + 1)).nonneg]
      exact mul_le_of_le_one_left (envRadialBump (d + 1)).nonneg (Real.abs_cos_le_one _)
  have hre_ge : (1 / 2 : ℝ) * I₀ ≤
      (𝓕⁻ (envRadialSchwartz (d + 1) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) y).re := by
    rw [hre_int]
    have hmono := integral_mono (hbump_int.const_mul (1 / 2)) hint_cos hpt
    simpa only [integral_const_mul, I₀, envRadialSchwartz_re] using hmono
  have hre_env : 1 ≤ (ballEnvelope d hR x₀ x).re := by
    rw [ballEnvelope_apply_eq d hR x₀ x]
    change 1 ≤ (((2 / I₀ : ℝ) : ℂ) *
      𝓕⁻ (envRadialSchwartz (d + 1) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) y).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc (1 : ℝ) = (2 / I₀) * ((1 / 2) * I₀) := by field_simp [hI₀_pos.ne']
      _ ≤ (2 / I₀) *
          (𝓕⁻ (envRadialSchwartz (d + 1) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) y).re :=
        mul_le_mul_of_nonneg_left hre_ge (by positivity)
  exact hre_env.trans (Complex.re_le_norm _)

/-- Dimension-dependent rapid-decay constant dominating `ballEnvelope d` against
`ballWeight (d + 1)`. -/
def ballEnvelopeConst (d : ℕ) : ℝ :=
  (2 / ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re) *
    ((8 : ℝ) ^ (100 * ((d + 1 : ℕ) : ℝ)) *
      (((𝓕⁻ (envRadialSchwartz (d + 1)) :
          𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)).decay 0 0).choose +
        ((𝓕⁻ (envRadialSchwartz (d + 1)) :
          𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)).decay (100 * (d + 1)) 0).choose))

theorem ballEnvelopeConst_def (d : ℕ) :
    ballEnvelopeConst d =
      (2 / ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re) *
        ((8 : ℝ) ^ (100 * ((d + 1 : ℕ) : ℝ)) *
          (((𝓕⁻ (envRadialSchwartz (d + 1)) :
              𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)).decay 0 0).choose +
            ((𝓕⁻ (envRadialSchwartz (d + 1)) :
              𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)).decay (100 * (d + 1)) 0).choose)) := by
  rfl

/-- Strict positivity of `ballEnvelopeConst d`. -/
theorem ballEnvelopeConst_pos (d : ℕ) : 0 < ballEnvelopeConst d := by
  have hI₀ : 0 < ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re :=
    integral_envRadialSchwartz_re_pos (d + 1)
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := 𝓕⁻ (envRadialSchwartz (d + 1))
  have hC₀ : 0 < (Ψ.decay 0 0).choose := (Ψ.decay 0 0).choose_spec.1
  have hCN : 0 < (Ψ.decay (100 * (d + 1)) 0).choose :=
    (Ψ.decay (100 * (d + 1)) 0).choose_spec.1
  have hpow : 0 < (8 : ℝ) ^ (100 * ((d + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [ballEnvelopeConst_def]
  exact mul_pos (div_pos zero_lt_two hI₀) (mul_pos hpow (add_pos hC₀ hCN))

/-- Rapid polynomial decay of `ballEnvelope d hR x₀` controlled globally by `ballWeight (d + 1)`. -/
theorem norm_ballEnvelope_le_ballWeight (d : ℕ) {R : ℝ} (hR : 0 < R)
    (x₀ x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖ballEnvelope d hR x₀ x‖ ≤ ballEnvelopeConst d * ballWeight (d + 1) x₀ R x := by
  let N : ℕ := 100 * (d + 1)
  let α : ℝ := 100 * ((d + 1 : ℕ) : ℝ)
  have hαN : α = (N : ℝ) := by
    dsimp only [α, N]
    push_cast
    ring
  have hα_nn : 0 ≤ α := by positivity
  let I₀ : ℝ := ∫ u : EuclideanSpace ℝ (Fin (d + 1)), (envRadialSchwartz (d + 1) u).re
  have hI₀ : 0 < I₀ := integral_envRadialSchwartz_re_pos (d + 1)
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := 𝓕⁻ (envRadialSchwartz (d + 1))
  let h0 := Ψ.decay 0 0
  let hN := Ψ.decay N 0
  let C₀ : ℝ := h0.choose
  let CN : ℝ := hN.choose
  have hC₀_pos : 0 < C₀ := h0.choose_spec.1
  have hCN_pos : 0 < CN := hN.choose_spec.1
  have hC₀_bd : ∀ z, ‖Ψ z‖ ≤ C₀ := fun z ↦ by
    have h := h0.choose_spec.2 z
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hCN_bd : ∀ z, ‖z‖ ^ N * ‖Ψ z‖ ≤ CN := fun z ↦ by
    have h := hN.choose_spec.2 z
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  let y : EuclideanSpace ℝ (Fin (d + 1)) := (4 * R)⁻¹ • (x - x₀)
  have hdecay : (1 + ‖y‖) ^ α * ‖Ψ y‖ ≤ (2 : ℝ) ^ α * (C₀ + CN) := by
    rcases le_total ‖y‖ 1 with hy1 | hy1
    · have h1y : 1 + ‖y‖ ≤ 2 := by linarith
      calc (1 + ‖y‖) ^ α * ‖Ψ y‖
          ≤ (2 : ℝ) ^ α * C₀ :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) h1y hα_nn) (hC₀_bd y)
              (norm_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ α * (C₀ + CN) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h1y : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
      have hy_pow : ‖y‖ ^ α = ‖y‖ ^ N := by rw [hαN, Real.rpow_natCast]
      calc (1 + ‖y‖) ^ α * ‖Ψ y‖
          ≤ (2 * ‖y‖) ^ α * ‖Ψ y‖ :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h1y hα_nn)
              (norm_nonneg _)
        _ = (2 : ℝ) ^ α * (‖y‖ ^ N * ‖Ψ y‖) := by
            rw [Real.mul_rpow zero_le_two (norm_nonneg _), hy_pow, mul_assoc]
        _ ≤ (2 : ℝ) ^ α * CN :=
            mul_le_mul_of_nonneg_left (hCN_bd y) (by positivity)
        _ ≤ (2 : ℝ) ^ α * (C₀ + CN) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hy_eq : ‖y‖ = (‖x - x₀‖ / R) / 4 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hbase_le : 1 + ‖x - x₀‖ / R ≤ 4 * (1 + ‖y‖) := by
    rw [hy_eq]
    linarith [div_nonneg (norm_nonneg (x - x₀)) hR.le]
  have hbase_pos : 0 < 1 + ‖x - x₀‖ / R := by positivity
  have hpow_mul : ‖Ψ y‖ * (1 + ‖x - x₀‖ / R) ^ α ≤ (8 : ℝ) ^ α * (C₀ + CN) := by
    rw [mul_comm]
    calc (1 + ‖x - x₀‖ / R) ^ α * ‖Ψ y‖
        ≤ (4 * (1 + ‖y‖)) ^ α * ‖Ψ y‖ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hbase_pos.le hbase_le hα_nn) (norm_nonneg _)
      _ = (4 : ℝ) ^ α * ((1 + ‖y‖) ^ α * ‖Ψ y‖) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ ≤ (4 : ℝ) ^ α * ((2 : ℝ) ^ α * (C₀ + CN)) :=
          mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = ((4 : ℝ) * 2) ^ α * (C₀ + CN) := by
          rw [← mul_assoc, ← Real.mul_rpow (by norm_num) zero_le_two]
      _ = (8 : ℝ) ^ α * (C₀ + CN) := by
          rw [show (4 : ℝ) * 2 = 8 by norm_num]
  have hnorm_eq : ‖ballEnvelope d hR x₀ x‖ = (2 / I₀) * ‖Ψ y‖ := by
    rw [ballEnvelope_apply_eq d hR x₀ x, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← SchwartzMap.fourierInv_coe]
  have hbw_eq : ballWeight (d + 1) x₀ R x = ((1 + ‖x - x₀‖ / R) ^ α)⁻¹ := by
    rw [ballWeight_apply, Real.rpow_neg hbase_pos.le]
  rw [hnorm_eq, ballEnvelopeConst_def, hbw_eq]
  change (2 / I₀) * ‖Ψ y‖ ≤ (2 / I₀) * ((8 : ℝ) ^ α * (C₀ + CN)) * ((1 + ‖x - x₀‖ / R) ^ α)⁻¹
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hbase_pos α)).2 hpow_mul

/-- Bounding the restricted `L^p` norm on `Metric.ball x₀ R` by the global `L^p` norm after
multiplying by `ballEnvelope d hR x₀`. -/
theorem eLpNorm_restrict_ball_le_ballEnvelope {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (p : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :
    eLpNorm F p (volume.restrict (Metric.ball x₀ R)) ≤
      eLpNorm (fun x ↦ ballEnvelope d hR x₀ x * F x) p volume := by
  by_cases hm : AEStronglyMeasurable (fun x ↦ ballEnvelope d hR x₀ x * F x) volume
  · let μB : Measure (EuclideanSpace ℝ (Fin (d + 1))) := volume.restrict (Metric.ball x₀ R)
    have hmB : AEStronglyMeasurable (fun x ↦ ballEnvelope d hR x₀ x * F x) μB :=
      hm.mono_measure Measure.restrict_le_self
    have hinv_cont : ContinuousOn (fun x ↦ (ballEnvelope d hR x₀ x)⁻¹) (Metric.ball x₀ R) :=
      (ballEnvelope d hR x₀).continuous.continuousOn.inv₀ fun x hx h0 ↦ by
        have h1 := one_le_norm_ballEnvelope d hR x₀ hx
        rw [h0, norm_zero] at h1
        linarith
    have hinv_meas : AEStronglyMeasurable (fun x ↦ (ballEnvelope d hR x₀ x)⁻¹) μB :=
      hinv_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have hF_meas : AEStronglyMeasurable F μB := by
      refine (hinv_meas.mul hmB).congr ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hne : ballEnvelope d hR x₀ x ≠ 0 := by
        intro h0
        have h1 := one_le_norm_ballEnvelope d hR x₀ hx
        rw [h0, norm_zero] at h1
        linarith
      exact inv_mul_cancel_left₀ hne (F x)
    have hmono1 : eLpNorm F p μB ≤
        eLpNorm (fun x ↦ ballEnvelope d hR x₀ x * F x) p μB := by
      refine eLpNorm_mono_ae hF_meas ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_ballEnvelope d hR x₀ hx)
    exact hmono1.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]
    exact le_top

/-- Bounding the global `L^p` norm (`1 ≤ p`) of `ballEnvelope d hR x₀ * F` by `ballEnvelopeConst d`
times the `ballWeightMeasure (d + 1) x₀ R`-weighted `L^p` norm of `F`. -/
theorem eLpNorm_ballEnvelope_mul_le_ballWeightMeasure {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin (d + 1)))
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hF : AEStronglyMeasurable F volume) :
    eLpNorm (fun x ↦ ballEnvelope d hR x₀ x * F x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (ballEnvelopeConst d) *
        eLpNorm F (ENNReal.ofReal p) (ballWeightMeasure (d + 1) x₀ R) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hm_prod : AEStronglyMeasurable (fun x ↦ ballEnvelope d hR x₀ x * F x) volume :=
    (ballEnvelope d hR x₀).continuous.aestronglyMeasurable.mul hF
  have hm_wt : AEStronglyMeasurable F (ballWeightMeasure (d + 1) x₀ R) := by
    rw [ballWeightMeasure_def]
    exact hF.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_prod,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_wt, htoReal]
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (ballWeight (d + 1) x₀ R x)) := by
    simpa only [ballWeight_def] using (measurable_ballDecayWeight _ x₀ hR.le).ennreal_ofReal
  rw [ballWeightMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable (hF.eNorm.pow_const p)]
  let C : ℝ≥0∞ := ENNReal.ofReal (ballEnvelopeConst d)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖ballEnvelope d hR x₀ x * F x‖ₑ ^ p ≤
        C ^ p * (ENNReal.ofReal (ballWeight (d + 1) x₀ R x) * ‖F x‖ₑ ^ p) := by
    intro x
    have hw_pos : 0 < ballWeight (d + 1) x₀ R x := ballWeight_pos (d + 1) x₀ hR.le x
    have hw_le1 : ballWeight (d + 1) x₀ R x ≤ 1 := ballWeight_le_one (d + 1) x₀ hR.le x
    have hle_norm : ‖ballEnvelope d hR x₀ x * F x‖ₑ ≤
        C * ENNReal.ofReal (ballWeight (d + 1) x₀ R x) * ‖F x‖ₑ := by
      rw [eNorm_mul]
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (ballEnvelopeConst_pos d).le]
      exact ENNReal.ofReal_le_ofReal (norm_ballEnvelope_le_ballWeight d hR x₀ x)
    have hpow := ENNReal.rpow_le_rpow hle_norm hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hpow
    refine hpow.trans ?_
    rw [mul_assoc]
    gcongr
    rw [ENNReal.ofReal_rpow_of_pos hw_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ballWeight (d + 1) x₀ R x ^ p
        ≤ ballWeight (d + 1) x₀ R x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le1 hp
      _ = ballWeight (d + 1) x₀ R x := Real.rpow_one _
  have hint_le : ∫⁻ x, ‖ballEnvelope d hR x₀ x * F x‖ₑ ^ p ∂volume ≤
      C ^ p * ∫⁻ x, ENNReal.ofReal (ballWeight (d + 1) x₀ R x) * ‖F x‖ₑ ^ p ∂volume := by
    rw [← lintegral_const_mul'']
    · exact lintegral_mono hpt
    · exact hw_meas.aemeasurable.mul (hF.eNorm.pow_const p)
  have hrpow := ENNReal.rpow_le_rpow hint_le (one_div_pos.2 hp_pos).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp_pos).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
  exact hrpow

end BallEnvelope

/-! ### Temperate growth and Schwartz spatial localization of `graphExtension` -/

attribute [local instance 101] secondCountableTopologyEither_of_left

section GraphExtensionSchwartz

variable {d : ℕ}

private lemma inner_joinLast_eq (x : EuclideanSpace ℝ (Fin (d + 1)))
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⟪x, joinLast ξ t⟫ = ∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * t := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp only [Pi.star_apply, RCLike.star_def, conj_trivial, joinLast_castSucc, joinLast_last]
  have hsum : ∑ i : Fin d, ξ i * x i.castSucc = ∑ i : Fin d, x i.castSucc * ξ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  change (∑ i : Fin d, ξ i * x i.castSucc) + t * x (Fin.last d) =
    (∑ i : Fin d, x i.castSucc * ξ i) + x (Fin.last d) * t
  rw [hsum, mul_comm t]

private lemma aestronglyMeasurable_joinLast_comp {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hψ : AEMeasurable ψ (volume.restrict Q)) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ joinLast ξ (ψ ξ))
      (volume.restrict Q) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ joinLast p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ joinLast p.1 p.2) =
        (splitLastLI (d := d)).symm ∘ WithLp.toLp 2 := by
      funext p
      exact (splitLastLI_symm_apply (WithLp.toLp 2 p)).symm
    rw [heq]
    exact (splitLastLI (d := d)).symm.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.continuous
  exact hcont.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk hψ.aestronglyMeasurable)

private lemma hasFDerivAt_fourierChar_pos_inner {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v x : EuclideanSpace ℝ (Fin (d + 1))) (w₀ : E) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (Real.fourierChar ⟪y, v⟫ : ℂ) • w₀)
      ((Real.fourierChar ⟪x, v⟫ : ℂ) •
        (innerSL ℝ v).smulRight ((2 * π * Complex.I : ℂ) • w₀)) x := by
  have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪y, v⟫) (innerSL ℝ v) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪y, v⟫) = fun y ↦ innerSL ℝ v y := by
      ext y
      simp [real_inner_comm]
    rw [heq]
    exact (innerSL ℝ v).hasFDerivAt
  have hexp : HasDerivAt (fun t : ℝ ↦ (Real.fourierChar t : ℂ))
      (Complex.exp (((2 * π * ⟪x, v⟫ : ℝ) : ℂ) * Complex.I) *
        ((((2 * π) * 1 : ℝ) : ℂ) * Complex.I)) ⟪x, v⟫ := by
    have hfun : (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) =
        fun t : ℝ ↦ Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) :=
      funext Real.fourierChar_apply
    rw [hfun]
    exact (((hasDerivAt_id ⟪x, v⟫).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp
  refine ((hexp.hasFDerivAt.comp x ha).smul_const w₀).congr_fderiv ?_
  ext u
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Real.fourierChar_apply, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, smul_smul, smul_eq_mul]
  congr 1
  push_cast
  ring

private lemma aestronglyMeasurable_fourierChar_smul {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Q : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hγ_m : AEStronglyMeasurable γ (volume.restrict Q))
    (x : EuclideanSpace ℝ (Fin (d + 1)))
    {w : EuclideanSpace ℝ (Fin d) → E} (hw : AEStronglyMeasurable w (volume.restrict Q)) :
    AEStronglyMeasurable (fun ξ ↦ (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ) (volume.restrict Q) := by
  have hchar : AEStronglyMeasurable
      (fun ξ ↦ (Real.fourierChar ⟪x, γ ξ⟫ : ℂ)) (volume.restrict Q) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id))).comp_aestronglyMeasurable hγ_m
  exact hchar.fun_smul hw

private lemma contDiff_and_bound_oscIntegral
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_m : MeasurableSet Q)
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hγ_m : AEStronglyMeasurable γ (volume.restrict Q))
    {B : ℝ} (hB : 0 ≤ B) (hγ_bdd : ∀ ξ ∈ Q, ‖γ ξ‖ ≤ B) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (w : EuclideanSpace ℝ (Fin d) → E),
      IntegrableOn w Q volume →
      ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ) ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖iteratedFDeriv ℝ n (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ∫ ξ in Q, (Real.fourierChar ⟪y, γ ξ⟫ : ℂ) • w ξ) x‖ ≤
          (2 * π * B) ^ n * ∫ ξ in Q, ‖w ξ‖ := by
  induction n with
  | zero =>
    intro E _ _ _ w hw
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ) := by
      refine continuous_of_dominated
        (fun x ↦ aestronglyMeasurable_fourierChar_smul hγ_m x hw.aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun ξ ↦ by simp [norm_smul]) hw.norm (ae_of_all _ fun ξ ↦ ?_)
      exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).smul continuous_const
    refine ⟨contDiff_zero.2 hcont, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    calc ‖∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ‖
        ≤ ∫ ξ in Q, ‖(Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ in Q, ‖w ξ‖ := by simp [norm_smul]
  | succ n ih =>
    intro E _ _ _ w hw
    let w₁ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E) := fun ξ ↦
      (innerSL ℝ (γ ξ)).smulRight ((2 * π * Complex.I : ℂ) • w ξ)
    have hw₁_meas : AEStronglyMeasurable w₁ (volume.restrict Q) := by
      have hcont₂ : Continuous
          (fun p : (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) × E ↦ p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (d + 1))) E).continuous₂
      have hpair : AEStronglyMeasurable
          (fun ξ ↦ (innerSL ℝ (γ ξ), (2 * π * Complex.I : ℂ) • w ξ)) (volume.restrict Q) :=
        ((innerSL ℝ).continuous.comp_aestronglyMeasurable hγ_m).prodMk
          (hw.aestronglyMeasurable.const_smul (2 * π * Complex.I : ℂ))
      exact (hcont₂.comp_aestronglyMeasurable hpair :)
    have hw₁_norm : ∀ ξ ∈ Q, ‖w₁ ξ‖ ≤ (2 * π * B) * ‖w ξ‖ := by
      intro ξ hξ
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      dsimp only [w₁]
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, norm_smul,
        Real.norm_eq_abs]
      have hc : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
        simp [abs_of_pos Real.pi_pos]
      rw [hc]
      calc |⟪γ ξ, u⟫| * (2 * π * ‖w ξ‖)
          ≤ (‖γ ξ‖ * ‖u‖) * (2 * π * ‖w ξ‖) := by
              gcongr
              exact abs_real_inner_le_norm (γ ξ) u
        _ ≤ (B * ‖u‖) * (2 * π * ‖w ξ‖) := by
              gcongr
              exact hγ_bdd ξ hξ
        _ = (2 * π * B) * ‖w ξ‖ * ‖u‖ := by ring
    have hw₁_int : IntegrableOn w₁ Q volume := by
      refine (hw.norm.const_mul (2 * π * B)).mono' hw₁_meas ?_
      filter_upwards [ae_restrict_mem hQ_m] with ξ hξ
      exact hw₁_norm ξ hξ
    have hhas : ∀ x₀ : EuclideanSpace ℝ (Fin (d + 1)),
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
            ∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ)
          (∫ ξ in Q, (Real.fourierChar ⟪x₀, γ ξ⟫ : ℂ) • w₁ ξ) x₀ := by
      intro x₀
      let F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → E :=
        fun x ξ ↦ (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ
      let F' : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E) :=
        fun x ξ ↦ (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w₁ ξ
      have hF_int : ∀ x, Integrable (F x) (volume.restrict Q) := fun x ↦
        hw.norm.mono' (aestronglyMeasurable_fourierChar_smul hγ_m x hw.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by simp [F, norm_smul])
      have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict Q) :=
        aestronglyMeasurable_fourierChar_smul hγ_m x₀ hw₁_meas
      have h_bound : ∀ᵐ ξ ∂(volume.restrict Q), ∀ x ∈ Metric.ball x₀ 1,
          ‖F' x ξ‖ ≤ (2 * π * B) * ‖w ξ‖ := by
        filter_upwards [ae_restrict_mem hQ_m] with ξ hξ x _
        simpa only [F', norm_smul, Circle.norm_coe, one_mul] using hw₁_norm ξ hξ
      have h_diff : ∀ᵐ ξ ∂(volume.restrict Q), ∀ x ∈ Metric.ball x₀ 1,
          HasFDerivAt (F · ξ) (F' x ξ) x :=
        ae_of_all _ fun ξ x _ ↦ hasFDerivAt_fourierChar_pos_inner (γ ξ) x (w ξ)
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
        (Eventually.of_forall fun x ↦ (hF_int x).aestronglyMeasurable)
        (hF_int x₀) hF'_meas h_bound (hw.norm.const_mul (2 * π * B)) h_diff
    have hfderiv_eq : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ) =
        fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w₁ ξ :=
      funext fun x ↦ (hhas x).fderiv
    have hdiff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∫ ξ in Q, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • w ξ) :=
      fun x ↦ (hhas x).differentiableAt
    obtain ⟨hcd₁, hbd₁⟩ := ih w₁ hw₁_int
    refine ⟨contDiff_succ_iff_fderiv.2 ⟨hdiff, by simp, hfderiv_eq.symm ▸ hcd₁⟩, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
    have hint_w₁_le : ∫ ξ in Q, ‖w₁ ξ‖ ≤ (2 * π * B) * ∫ ξ in Q, ‖w ξ‖ := by
      rw [← integral_const_mul]
      refine integral_mono_ae hw₁_int.norm (hw.norm.const_mul (2 * π * B)) ?_
      filter_upwards [ae_restrict_mem hQ_m] with ξ hξ
      exact hw₁_norm ξ hξ
    calc ‖iteratedFDeriv ℝ n
          (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
            ∫ ξ in Q, (Real.fourierChar ⟪y, γ ξ⟫ : ℂ) • w₁ ξ) x‖
        ≤ (2 * π * B) ^ n * ∫ ξ in Q, ‖w₁ ξ‖ := hbd₁ x
      _ ≤ (2 * π * B) ^ n * ((2 * π * B) * ∫ ξ in Q, ‖w ξ‖) :=
          mul_le_mul_of_nonneg_left hint_w₁_le (by positivity)
      _ = (2 * π * B) ^ (n + 1) * ∫ ξ in Q, ‖w ξ‖ := by rw [pow_succ]; ring

private lemma exists_norm_joinLast_le_of_isBounded {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_bdd : Bornology.IsBounded Q) (hψ_bdd : Bornology.IsBounded (ψ '' Q)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Q, ‖joinLast ξ (ψ ξ)‖ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := isBounded_iff_forall_norm_le.1 hQ_bdd
  obtain ⟨B₂, hB₂⟩ := isBounded_iff_forall_norm_le.1 hψ_bdd
  let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0
  refine ⟨M₁ + M₂, by positivity, fun ξ hξ ↦ ?_⟩
  have h1 : ‖ξ‖ ≤ M₁ := (hB₁ ξ hξ).trans (le_max_left _ _)
  have h2 : |ψ ξ| ≤ M₂ := by
    have hmem : ψ ξ ∈ ψ '' Q := ⟨ξ, hξ, rfl⟩
    simpa only [Real.norm_eq_abs] using (hB₂ (ψ ξ) hmem).trans (le_max_left _ _)
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_joinLast]
  have hsq1 : ‖ξ‖ ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ψ ξ ^ 2 ≤ M₂ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

/-- Smoothness (`C^∞`) of `graphExtension ψ Q g` when `Q` and `ψ '' Q` are bounded, `Q` is
measurable, `ψ` is a.e. measurable on `Q`, and `g` is integrable on `Q`. -/
theorem contDiff_graphExtension {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume) :
    ContDiff ℝ ∞ (graphExtension ψ Q g) := by
  obtain ⟨B, hB, hγ_bdd⟩ := exists_norm_joinLast_le_of_isBounded hQ_bdd hψ_bdd
  have hfn : graphExtension ψ Q g =
      fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∫ ξ in Q, (Real.fourierChar ⟪x, joinLast ξ (ψ ξ)⟫ : ℂ) • g ξ := by
    ext x
    simp_rw [graphExtension_def, inner_joinLast_eq, Circle.smul_def]
  rw [hfn, contDiff_infty]
  intro n
  exact (contDiff_and_bound_oscIntegral hQ_m (aestronglyMeasurable_joinLast_comp hψ_m) hB hγ_bdd n
    g hg).1

/-- Temperate growth of `graphExtension ψ Q g` when `Q` and `ψ '' Q` are bounded, `Q` is
measurable, `ψ` is a.e. measurable on `Q`, and `g` is integrable on `Q`: every iterated derivative
of `graphExtension ψ Q g` is globally bounded on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem graphExtension_hasTemperateGrowth {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume) :
    Function.HasTemperateGrowth (graphExtension ψ Q g) := by
  obtain ⟨B, hB, hγ_bdd⟩ := exists_norm_joinLast_le_of_isBounded hQ_bdd hψ_bdd
  have hfn : graphExtension ψ Q g =
      fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∫ ξ in Q, (Real.fourierChar ⟪x, joinLast ξ (ψ ξ)⟫ : ℂ) • g ξ := by
    ext x
    simp_rw [graphExtension_def, inner_joinLast_eq, Circle.smul_def]
  refine ⟨contDiff_graphExtension hQ_bdd hQ_m hψ_bdd hψ_m hg, fun n ↦ ?_⟩
  refine ⟨0, (2 * π * B) ^ n * ∫ ξ in Q, ‖g ξ‖, fun x ↦ ?_⟩
  rw [hfn, pow_zero, mul_one]
  exact (contDiff_and_bound_oscIntegral hQ_m (aestronglyMeasurable_joinLast_comp hψ_m) hB hγ_bdd n
    g hg).2 x

/-- Spatial localization of `graphExtension ψ Q g` by a Schwartz envelope
`η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)`, bundled as an element of
`𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)`. -/
def graphExtensionSchwartz (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume) :
    𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ).flip
    (graphExtension_hasTemperateGrowth hQ_bdd hQ_m hψ_bdd hψ_m hg) η

theorem graphExtensionSchwartz_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume) :
    graphExtensionSchwartz ψ Q g η hQ_bdd hQ_m hψ_bdd hψ_m hg =
      SchwartzMap.smulLeftCLM ℂ (graphExtension ψ Q g) η := by
  ext x
  have htemp := graphExtension_hasTemperateGrowth hQ_bdd hQ_m hψ_bdd hψ_m hg
  simp [graphExtensionSchwartz, SchwartzMap.smulLeftCLM, htemp]

@[simp, grind =]
theorem graphExtensionSchwartz_apply (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtensionSchwartz ψ Q g η hQ_bdd hQ_m hψ_bdd hψ_m hg x =
      graphExtension ψ Q g x * η x := by
  rfl

/-- Finite additivity of `graphExtensionSchwartz` over a finite family of bounded measurable
frequency pieces with pairwise null intersections. -/
theorem graphExtensionSchwartz_biUnion_aeDisjoint {ι : Type*} (S : Finset ι)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Q : ι → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hQ_bdd : ∀ i ∈ S, Bornology.IsBounded (Q i))
    (hQ_m : ∀ i ∈ S, MeasurableSet (Q i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → volume (Q i ∩ Q j) = 0)
    (hψ_bdd : ∀ i ∈ S, Bornology.IsBounded (ψ '' Q i))
    (hψ_m : ∀ i ∈ S, AEMeasurable ψ (volume.restrict (Q i)))
    (hg : ∀ i ∈ S, IntegrableOn g (Q i) volume)
    {hU_bdd : Bornology.IsBounded (⋃ i ∈ S, Q i)}
    {hU_m : MeasurableSet (⋃ i ∈ S, Q i)}
    {hψU_bdd : Bornology.IsBounded (ψ '' ⋃ i ∈ S, Q i)}
    {hψU_m : AEMeasurable ψ (volume.restrict (⋃ i ∈ S, Q i))}
    {hgU : IntegrableOn g (⋃ i ∈ S, Q i) volume} :
    graphExtensionSchwartz ψ (⋃ i ∈ S, Q i) g η hU_bdd hU_m hψU_bdd hψU_m hgU =
      ∑ i ∈ S.attach,
        graphExtensionSchwartz ψ (Q i.1) g η (hQ_bdd i.1 i.2) (hQ_m i.1 i.2)
          (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2) := by
  ext x
  rw [graphExtensionSchwartz_apply, sum_apply]
  simp only [graphExtensionSchwartz_apply]
  rw [graphExtension_biUnion_aeDisjoint S hQ_m hdisj hψ_m hg x, Finset.sum_mul,
    ← Finset.sum_attach S (fun i ↦ graphExtension ψ (Q i) g x * η x)]

/-- Exact Fubini frequency formula for `graphExtensionSchwartz`:
`𝓕 (graphExtensionSchwartz ψ Q g η ...) ζ = ∫ ξ in Q, g ξ * 𝓕 η (ζ - joinLast ξ (ψ ξ))`. -/
theorem fourier_graphExtensionSchwartz (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume)
    (ζ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕 (graphExtensionSchwartz ψ Q g η hQ_bdd hQ_m hψ_bdd hψ_m hg :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ζ =
      ∫ ξ in Q, g ξ * 𝓕 (η : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ζ - joinLast ξ (ψ ξ)) := by
  let μQ := volume.restrict Q
  let γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun ξ ↦ joinLast ξ (ψ ξ)
  have hγ_m : AEStronglyMeasurable γ μQ := aestronglyMeasurable_joinLast_comp hψ_m
  let H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℂ := fun x ξ ↦
    (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) * g ξ * η x
  have hH_prod : Integrable (Function.uncurry H)
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).prod μQ) := by
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦ ‖η p.1‖ * ‖g p.2‖)
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).prod μQ) :=
      (η.integrable (μ := volume)).norm.mul_prod hg.norm
    have hchar1 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦
          (Real.fourierChar (-⟪p.1, ζ⟫) : ℂ))
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).prod μQ) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_const).neg)).aestronglyMeasurable
    have hchar2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦
          (Real.fourierChar ⟪p.1, γ p.2⟫ : ℂ))
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).prod μQ) := by
      have hp : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦ (p.1, γ p.2))
          ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).prod μQ) :=
        continuous_fst.aestronglyMeasurable.prodMk hγ_m.comp_snd
      exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        continuous_inner)).comp_aestronglyMeasurable hp
    have hmeas : AEStronglyMeasurable (Function.uncurry H)
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).prod μQ) :=
      ((hchar1.mul hchar2).mul hg.aestronglyMeasurable.comp_snd).mul
        η.continuous.aestronglyMeasurable.comp_fst
    refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, mul_comm]
  rw [Real.fourier_eq]
  have hlhs : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      Real.fourierChar (-⟪x, ζ⟫) •
        (graphExtensionSchwartz ψ Q g η hQ_bdd hQ_m hψ_bdd hψ_m hg :
          EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x =
      ∫ ξ, H x ξ ∂μQ := by
    intro x
    rw [graphExtensionSchwartz_apply, graphExtension_def]
    simp_rw [← inner_joinLast_eq, Circle.smul_def]
    have hint_ξ : Integrable (fun ξ ↦ (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • g ξ) μQ :=
      hg.norm.mono' (aestronglyMeasurable_fourierChar_smul hγ_m x hg.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by simp)
    change (Real.fourierChar (-⟪x, ζ⟫) : ℂ) *
        ((∫ ξ, (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) • g ξ ∂μQ) * η x) =
      ∫ ξ, H x ξ ∂μQ
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [H]
    simp only [smul_eq_mul]
    ring
  simp_rw [hlhs]
  rw [integral_integral_swap hH_prod]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hrhs : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      H x ξ = g ξ *
        (Real.fourierChar (-⟪x, ζ - γ ξ⟫) • (η : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x) := by
    intro x
    have hinner : -⟪x, ζ⟫ + ⟪x, γ ξ⟫ = -⟪x, ζ - γ ξ⟫ := by
      rw [inner_sub_right]
      ring
    have hchar : (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) =
        (Real.fourierChar (-⟪x, ζ - γ ξ⟫) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, hinner]
    dsimp only [H]
    simp only [Circle.smul_def, smul_eq_mul]
    calc (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * (Real.fourierChar ⟪x, γ ξ⟫ : ℂ) * g ξ * η x
        = g ξ * (((Real.fourierChar (-⟪x, ζ⟫) : ℂ) * (Real.fourierChar ⟪x, γ ξ⟫ : ℂ)) * η x) := by
            ring
      _ = g ξ * ((Real.fourierChar (-⟪x, ζ - γ ξ⟫) : ℂ) * η x) := by rw [hchar]
  simp_rw [hrhs]
  rw [integral_const_mul, ← Real.fourier_eq]

/-- If `tsupport (𝓕 η) ⊆ Metric.closedBall 0 r`, then the open frequency support of
`graphExtensionSchwartz ψ Q g η` is contained in the closed `r`-neighborhood of the graph of `ψ`
over `Q`. -/
theorem support_fourier_graphExtensionSchwartz_subset {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume)
    {r : ℝ} (hη : tsupport (𝓕 (η : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆ Metric.closedBall 0 r) :
    Function.support
        (𝓕 (graphExtensionSchwartz ψ Q g η hQ_bdd hQ_m hψ_bdd hψ_m hg :
          EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      {ζ | ∃ ξ ∈ Q, ‖ζ - joinLast ξ (ψ ξ)‖ ≤ r} := by
  intro ζ hζ
  rw [Function.mem_support, fourier_graphExtensionSchwartz] at hζ
  simp only [Set.mem_ofPred_eq]
  by_contra! hfar
  apply hζ
  refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
  have hnot_ball : ζ - joinLast ξ (ψ ξ) ∉ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    exact hfar ξ hξ
  have hzero : 𝓕 (η : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ζ - joinLast ξ (ψ ξ)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot_ball (hη hmem)
  simp [hzero]

/-- If `0 < r` and `tsupport (𝓕 η) ⊆ Metric.closedBall 0 r`, then the closed frequency support of
`graphExtensionSchwartz ψ Q g η` is contained in `{ζ | ∃ ξ ∈ Q, ‖ζ - joinLast ξ (ψ ξ)‖ < 2 * r}`. -/
theorem tsupport_fourier_graphExtensionSchwartz_subset {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume)
    {r : ℝ} (hr : 0 < r)
    (hη : tsupport (𝓕 (η : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆ Metric.closedBall 0 r) :
    tsupport
        (𝓕 (graphExtensionSchwartz ψ Q g η hQ_bdd hQ_m hψ_bdd hψ_m hg :
          EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      {ζ | ∃ ξ ∈ Q, ‖ζ - joinLast ξ (ψ ξ)‖ < 2 * r} := by
  intro ζ₀ hζ₀
  rw [tsupport, Metric.mem_closure_iff] at hζ₀
  obtain ⟨ζ₁, hζ₁_supp, hdist⟩ := hζ₀ r hr
  obtain ⟨ξ, hξQ, hζ₁_le⟩ :=
    support_fourier_graphExtensionSchwartz_subset hQ_bdd hQ_m hψ_bdd hψ_m hg hη hζ₁_supp
  refine ⟨ξ, hξQ, ?_⟩
  rw [dist_eq_norm] at hdist
  calc ‖ζ₀ - joinLast ξ (ψ ξ)‖
      = ‖(ζ₀ - ζ₁) + (ζ₁ - joinLast ξ (ψ ξ))‖ := by abel_nf
    _ ≤ ‖ζ₀ - ζ₁‖ + ‖ζ₁ - joinLast ξ (ψ ξ)‖ := norm_add_le _ _
    _ < r + r := add_lt_add_of_lt_of_le hdist hζ₁_le
    _ = 2 * r := by ring

/-- Specializing `tsupport_fourier_graphExtensionSchwartz_subset` to `η = ballEnvelope d hR x₀`:
the closed frequency support of `graphExtensionSchwartz ψ Q g (ballEnvelope d hR x₀)` lies in the
open `(1 / (4 * R))`-neighborhood of the graph of `ψ` over `Q`. -/
theorem tsupport_fourier_graphExtensionSchwartz_ballEnvelope_subset
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hQ_bdd : Bornology.IsBounded Q) (hQ_m : MeasurableSet Q)
    (hψ_bdd : Bornology.IsBounded (ψ '' Q))
    (hψ_m : AEMeasurable ψ (volume.restrict Q))
    (hg : IntegrableOn g Q volume) :
    tsupport
        (𝓕 (graphExtensionSchwartz ψ Q g (ballEnvelope d hR x₀) hQ_bdd hQ_m hψ_bdd hψ_m hg :
          EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      {ζ | ∃ ξ ∈ Q, ‖ζ - joinLast ξ (ψ ξ)‖ < 1 / (4 * R)} := by
  refine (tsupport_fourier_graphExtensionSchwartz_subset hQ_bdd hQ_m hψ_bdd hψ_m hg
    (r := 1 / (8 * R)) (by positivity) (ballEnvelope_fourier_tsupport d hR x₀)).trans ?_
  rintro ζ ⟨ξ, hξ, hlt⟩
  refine ⟨ξ, hξ, hlt.trans_eq ?_⟩
  ring

end GraphExtensionSchwartz

/-! ### Global-to-local decoupling bridge and non-vacuity witnesses -/

section GlobalToLocalDecoupling

variable {d : ℕ}

/-- **Global-to-local `graphExtension` decoupling bridge**: if the spatially localized Schwartz
pieces `graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)` over a finite pairwise
a.e.-disjoint family `{Q i}_{i ∈ S}` satisfy global `ℓ²(L^p)` decoupling (`1 ≤ p`) with constant
`D ≥ 0`, then `graphExtension ψ (⋃ i ∈ S, Q i) g` satisfies local `ℓ²(L^p)` decoupling from
`Metric.ball x₀ R` to `ballWeightMeasure (d + 1) x₀ R` with constant `ballEnvelopeConst d * D`. -/
theorem eLpNorm_graphExtension_ball_le_of_schwartz_decoupling {ι : Type*} (S : Finset ι)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Q : ι → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ_bdd : ∀ i ∈ S, Bornology.IsBounded (Q i))
    (hQ_m : ∀ i ∈ S, MeasurableSet (Q i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → volume (Q i ∩ Q j) = 0)
    (hψ_bdd : ∀ i ∈ S, Bornology.IsBounded (ψ '' Q i))
    (hψ_m : ∀ i ∈ S, AEMeasurable ψ (volume.restrict (Q i)))
    (hg : ∀ i ∈ S, IntegrableOn g (Q i) volume)
    {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {D : ℝ} (hD : 0 ≤ D)
    (hdec :
      eLpNorm
          (fun x ↦ ∑ i ∈ S.attach,
            graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
              (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2) x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal D *
          (∑ i ∈ S.attach,
            eLpNorm
                (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
                  (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2))
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
    eLpNorm (graphExtension ψ (⋃ i ∈ S, Q i) g) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal (ballEnvelopeConst d * D) *
        (∑ i ∈ S,
          eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
            (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hstep1 := eLpNorm_restrict_ball_le_ballEnvelope hR x₀ (ENNReal.ofReal p)
    (graphExtension ψ (⋃ i ∈ S, Q i) g)
  have hsum_eq : (fun x ↦ ballEnvelope d hR x₀ x * graphExtension ψ (⋃ i ∈ S, Q i) g x) =
      fun x ↦ ∑ i ∈ S.attach,
        graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
          (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2) x := by
    ext x
    rw [graphExtension_biUnion_aeDisjoint S hQ_m hdisj hψ_m hg x, Finset.mul_sum,
      ← Finset.sum_attach S (fun i ↦ ballEnvelope d hR x₀ x * graphExtension ψ (Q i) g x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [graphExtensionSchwartz_apply, mul_comm]
  rw [hsum_eq] at hstep1
  refine (hstep1.trans hdec).trans ?_
  have hpiece : ∀ i : {i // i ∈ S},
      eLpNorm
          (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
            (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2))
          (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (ballEnvelopeConst d) ^ (2 : ℝ) *
          eLpNorm (graphExtension ψ (Q i.1) g) (ENNReal.ofReal p)
            (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ) := by
    intro i
    have hmeas_i : AEStronglyMeasurable (graphExtension ψ (Q i.1) g) volume :=
      (contDiff_graphExtension (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2)
        (hψ_m i.1 i.2) (hg i.1 i.2)).continuous.aestronglyMeasurable
    have hcomm_fn :
        (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
          (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2) :
            EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
        fun x ↦ ballEnvelope d hR x₀ x * graphExtension ψ (Q i.1) g x := by
      ext x
      rw [graphExtensionSchwartz_apply, mul_comm]
    rw [hcomm_fn]
    have hb := eLpNorm_ballEnvelope_mul_le_ballWeightMeasure hp hR x₀ hmeas_i
    exact (ENNReal.rpow_le_rpow hb zero_le_two).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ zero_le_two)
  have hsum_le :
      ∑ i ∈ S.attach,
        eLpNorm
            (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
              (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2))
            (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
      ENNReal.ofReal (ballEnvelopeConst d) ^ (2 : ℝ) *
        ∑ i ∈ S,
          eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
            (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ) := by
    refine (Finset.sum_le_sum fun i _ ↦ hpiece i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_attach S
      (fun i ↦ eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
        (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ))]
  calc ENNReal.ofReal D *
        (∑ i ∈ S.attach,
          eLpNorm
              (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
                (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2))
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal D *
          (ENNReal.ofReal (ballEnvelopeConst d) ^ (2 : ℝ) *
            ∑ i ∈ S,
              eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
                (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          gcongr
    _ = (ENNReal.ofReal D * ENNReal.ofReal (ballEnvelopeConst d)) *
          (∑ i ∈ S,
            eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
              (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one, mul_assoc]
    _ = ENNReal.ofReal (ballEnvelopeConst d * D) *
          (∑ i ∈ S,
            eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
              (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← ENNReal.ofReal_mul hD, mul_comm D]

/-- Convenience specialization of `eLpNorm_graphExtension_ball_le_of_schwartz_decoupling` when the
piecewise regularity and boundedness hypotheses hold for every index `i : ι` (eliminating
`Finset.attach`). -/
theorem eLpNorm_graphExtension_ball_le_of_schwartz_decoupling_of_forall {ι : Type*} (S : Finset ι)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Q : ι → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ_bdd : ∀ i, Bornology.IsBounded (Q i))
    (hQ_m : ∀ i, MeasurableSet (Q i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → volume (Q i ∩ Q j) = 0)
    (hψ_bdd : ∀ i, Bornology.IsBounded (ψ '' Q i))
    (hψ_m : ∀ i, AEMeasurable ψ (volume.restrict (Q i)))
    (hg : ∀ i, IntegrableOn g (Q i) volume)
    {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {D : ℝ} (hD : 0 ≤ D)
    (hdec :
      eLpNorm
          (fun x ↦ ∑ i ∈ S,
            graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)
              (hQ_bdd i) (hQ_m i) (hψ_bdd i) (hψ_m i) (hg i) x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal D *
          (∑ i ∈ S,
            eLpNorm
                (graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)
                  (hQ_bdd i) (hQ_m i) (hψ_bdd i) (hψ_m i) (hg i))
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
    eLpNorm (graphExtension ψ (⋃ i ∈ S, Q i) g) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal (ballEnvelopeConst d * D) *
        (∑ i ∈ S,
          eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
            (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  refine eLpNorm_graphExtension_ball_le_of_schwartz_decoupling S
    (fun i _ ↦ hQ_bdd i) (fun i _ ↦ hQ_m i) hdisj (fun i _ ↦ hψ_bdd i)
    (fun i _ ↦ hψ_m i) (fun i _ ↦ hg i) hp hR x₀ hD ?_
  have hfn :
      (fun x ↦ ∑ i ∈ S.attach,
        graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
          (hQ_bdd i.1) (hQ_m i.1) (hψ_bdd i.1) (hψ_m i.1) (hg i.1) x) =
      fun x ↦ ∑ i ∈ S,
        graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)
          (hQ_bdd i) (hQ_m i) (hψ_bdd i) (hψ_m i) (hg i) x := by
    ext x
    exact Finset.sum_attach S fun i ↦
      graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)
        (hQ_bdd i) (hQ_m i) (hψ_bdd i) (hψ_m i) (hg i) x
  have hsum :
      ∑ i ∈ S.attach,
        eLpNorm
            (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
              (hQ_bdd i.1) (hQ_m i.1) (hψ_bdd i.1) (hψ_m i.1) (hg i.1))
            (ENNReal.ofReal p) volume ^ (2 : ℝ) =
      ∑ i ∈ S,
        eLpNorm
            (graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)
              (hQ_bdd i) (hQ_m i) (hψ_bdd i) (hψ_m i) (hg i))
            (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
    Finset.sum_attach S fun i ↦
      eLpNorm
        (graphExtensionSchwartz ψ (Q i) g (ballEnvelope d hR x₀)
          (hQ_bdd i) (hQ_m i) (hψ_bdd i) (hψ_m i) (hg i))
        (ENNReal.ofReal p) volume ^ (2 : ℝ)
  rw [hfn, hsum]
  exact hdec

/-- Unconditional local `ℓ²(L^p)` Cauchy–Schwarz bound for `graphExtension` obtained by combining
`eLpNorm_graphExtension_ball_le_of_schwartz_decoupling` with
`eLpNorm_finset_sum_le_sqrt_card_mul_l2` (`D = √(#S)`), witnessing joint non-vacuity of the
global-to-local decoupling bridge. -/
theorem eLpNorm_graphExtension_ball_le_sqrt_card_mul_l2 {ι : Type*} (S : Finset ι)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Q : ι → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ_bdd : ∀ i ∈ S, Bornology.IsBounded (Q i))
    (hQ_m : ∀ i ∈ S, MeasurableSet (Q i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → volume (Q i ∩ Q j) = 0)
    (hψ_bdd : ∀ i ∈ S, Bornology.IsBounded (ψ '' Q i))
    (hψ_m : ∀ i ∈ S, AEMeasurable ψ (volume.restrict (Q i)))
    (hg : ∀ i ∈ S, IntegrableOn g (Q i) volume)
    {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    eLpNorm (graphExtension ψ (⋃ i ∈ S, Q i) g) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal (ballEnvelopeConst d * Real.sqrt (S.card : ℝ)) *
        (∑ i ∈ S,
          eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
            (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  refine eLpNorm_graphExtension_ball_le_of_schwartz_decoupling S hQ_bdd hQ_m hdisj hψ_bdd hψ_m hg
    hp hR x₀ (Real.sqrt_nonneg _) ?_
  have htriv := eLpNorm_finset_sum_le_sqrt_card_mul_l2 (μ := volume) hp_enn S.attach
    (fun i : {i // i ∈ S} ↦
      (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope d hR x₀)
        (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2) :
          EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
  simpa only [Finset.card_attach] using htriv

/-- Concrete unit-ball witness: on `Metric.ball 0 1`, `ballEnvelope d zero_lt_one 0` has norm at
least `1` everywhere (in particular at the origin). -/
theorem one_le_norm_ballEnvelope_unitBall (d : ℕ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ Metric.ball 0 1) :
    1 ≤ ‖ballEnvelope d zero_lt_one 0 x‖ :=
  one_le_norm_ballEnvelope d zero_lt_one 0 hx

/-- Concrete unit-cube non-vacuity witness for `graphExtensionSchwartz`: on the unit cube
`[0, 1]^d` with constant amplitude `1` and any continuous phase `ψ`, the spatially localized
Schwartz extension `graphExtensionSchwartz ψ [0, 1]^d 1 (ballEnvelope d zero_lt_one 0)` is
well-defined and satisfies `1 ≤ ‖... 0‖` (in particular is nonzero at `0`). -/
theorem exists_nonzero_graphExtensionSchwartz_unitCube (d : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContinuousOn ψ
      ((WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1))) :
    let Q₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      (WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
    ∃ (hQ_bdd : Bornology.IsBounded Q₀) (hQ_m : MeasurableSet Q₀)
      (hψ_bdd : Bornology.IsBounded (ψ '' Q₀))
      (hψ_m : AEMeasurable ψ (volume.restrict Q₀))
      (hg : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) Q₀ volume),
      graphExtensionSchwartz ψ Q₀ (fun _ ↦ (1 : ℂ)) (ballEnvelope d zero_lt_one 0)
          hQ_bdd hQ_m hψ_bdd hψ_m hg 0 ≠ 0 ∧
        1 ≤ ‖graphExtensionSchwartz ψ Q₀ (fun _ ↦ (1 : ℂ)) (ballEnvelope d zero_lt_one 0)
          hQ_bdd hQ_m hψ_bdd hψ_m hg 0‖ := by
  dsimp only
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) := (WithLp.toLp 2) '' S
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have htoLp_cont : Continuous (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous
  have hQ_comp : IsCompact Q₀ := hS_comp.image htoLp_cont
  have hQ_bdd : Bornology.IsBounded Q₀ := hQ_comp.isBounded
  have hQ_m : MeasurableSet Q₀ := hQ_comp.isClosed.measurableSet
  have hψ_bdd : Bornology.IsBounded (ψ '' Q₀) := (hQ_comp.image_of_continuousOn hψ).isBounded
  have hψ_m : AEMeasurable ψ (volume.restrict Q₀) := hψ.aemeasurable hQ_m
  have hg : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) Q₀ volume :=
    integrableOn_const hQ_bdd.measure_lt_top.ne
  have hge : 1 ≤ ‖graphExtensionSchwartz ψ Q₀ (fun _ ↦ (1 : ℂ)) (ballEnvelope d zero_lt_one 0)
      hQ_bdd hQ_m hψ_bdd hψ_m hg 0‖ := by
    rw [graphExtensionSchwartz_apply, graphExtension_unitCube_one_zero ψ, one_mul]
    exact one_le_norm_ballEnvelope_unitBall d (Metric.mem_ball_self zero_lt_one)
  refine ⟨hQ_bdd, hQ_m, hψ_bdd, hψ_m, hg, ?_, hge⟩
  intro h0
  rw [h0, norm_zero] at hge
  linarith

end GlobalToLocalDecoupling

end PaperLib.MeasureTheory
