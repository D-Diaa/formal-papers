/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyContinuum
public import PaperLib.Analysis.CoronaCauchyBeltrami.GehringReverseHolder
public import PaperLib.Analysis.Complex.GehringReverseHolder
public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesWeight
public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbAnnulus
public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbDifferentiability

import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyRegularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Pompeiu.Lp
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Contour Cauchy Integrals, Gehring–Whitney Cubes, and 1D Area Identities

This module provides (under standard Lean axioms) planar analysis estimates for Cauchy transforms,
Gehring–Whitney cubes, oriented contour Cauchy integrals, and 1D area identities along real-axis
quasiconformal curves:

1. **Cauchy transform continuity**:
   `PaperLib.Complex.continuousAt_cauchyTransform_of_integrable_of_memLp_ball`.
2. **Whitney–Gehring cube and outer-region estimates**:
   `PaperLib.Complex.infDist_qcRealCurve_bounds`,
   `PaperLib.Complex.volume_real_image_axisSquare_le_of_radial`,
   `PaperLib.Complex.volume_real_image_whitneySquare_le`,
   `PaperLib.Complex.setIntegral_planarWirtingerDeriv_axisSquare_le`,
   `PaperLib.Complex.exists_gehring_whitney_cube_bound`, and
   `PaperLib.Complex.lintegral_outer_le_five_mul_real`.
3. **Oriented contour Cauchy integral and off-curve derivative bounds**:
   `PaperLib.Complex.unitCurveTangent`, `PaperLib.Complex.contourCauchyIntegral`,
   `PaperLib.Complex.norm_deriv_le_div_infDist_of_isBoundedOn_compl`,
   `PaperLib.Complex.integral_inv_sq_curveArcLengthMeasure_le`, and
   `PaperLib.Complex.norm_deriv_contourCauchyIntegral_le`.
4. **1D Hausdorff area formula along `ℝ → ρ(ℝ)`**:
   `PaperLib.Complex.norm_deriv_rho_ofReal_bounds`,
   `PaperLib.Complex.map_withDensity_norm_deriv_ofReal_eq_curveArcLengthMeasure`,
   `PaperLib.Complex.integrable_curveArcLengthMeasure_iff_real`,
   `PaperLib.Complex.integral_curveArcLengthMeasure_eq_real_setIntegral`,
   `PaperLib.Complex.ae_curveArcLengthMeasure_preimage_iff`,
   `PaperLib.Complex.integrable_comp_curveArcLengthMeasure_iff`,
   `PaperLib.Complex.eLpNormEssSup_comp_curveArcLengthMeasure`,
   `PaperLib.Complex.memLp_top_comp_curveArcLengthMeasure_iff`,
   `PaperLib.Complex.eLpNorm_top_comp_curveArcLengthMeasure`,
   `PaperLib.Complex.contourCauchyIntegral_eq_real_setIntegral`, and
   `PaperLib.Complex.offCurveCauchyIntegral_ofReal_eq_real_setIntegral`.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real Topology MeasureTheory

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Cauchy Transform Continuity -/

section PlanarMeasureAndCauchyTransform

/-- Continuity of `TauCeti.cauchyTransform h` at `w₀` when `h ∈ L¹(ℂ)` and `‖h‖^(2p)` is
integrable on `closedBall w₀ r` for some `r > 0` and `p > 1`. -/
theorem continuousAt_cauchyTransform_of_integrable_of_memLp_ball {h : ℂ → ℂ} {w₀ : ℂ} {r p : ℝ}
    (hh_int : Integrable h volume) (hr : 0 < r) (hp : 1 < p)
    (hh_ball : IntegrableOn (fun z : ℂ ↦ ‖h z‖ ^ (2 * p)) (Metric.closedBall w₀ r) volume) :
    ContinuousAt (TauCeti.cauchyTransform h) w₀ := by
  let B : Set ℂ := Metric.closedBall w₀ r
  let h₁ : ℂ → ℂ := B.indicator h
  let h₂ : ℂ → ℂ := Bᶜ.indicator h
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have h2p_pos : 0 < 2 * p := by linarith
  let p_nn : ℝ≥0 := ⟨2 * p, h2p_pos.le⟩
  have hp2_nn : (2 : ℝ≥0) < p_nn := by exact_mod_cast (by linarith : (2 : ℝ) < 2 * p)
  have hp1_le : (1 : ℝ≥0∞) ≤ (p_nn : ℝ≥0∞) := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * p)
  have _ : Fact ((1 : ℝ≥0∞) ≤ (p_nn : ℝ≥0∞)) := ⟨hp1_le⟩
  have hp2 : (2 : ℝ≥0∞) < (p_nn : ℝ≥0∞) := by exact_mod_cast hp2_nn
  have hp_top : (p_nn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hh₁_memLp : MemLp h₁ (p_nn : ℝ≥0∞) volume := by
    have hsm : AEStronglyMeasurable h₁ volume :=
      hh_int.aestronglyMeasurable.indicator hB_meas
    have hp_ne0 : (p_nn : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]
      exact h2p_pos.ne'
    refine (integrable_norm_rpow_iff hsm hp_ne0 hp_top).mp ?_
    have hto : (p_nn : ℝ≥0∞).toReal = 2 * p := rfl
    rw [hto]
    rw [← integrable_indicator_iff hB_meas] at hh_ball
    refine hh_ball.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ B
    · simp [h₁, hz]
    · simp [h₁, hz, Real.zero_rpow h2p_pos.ne']
  have hh₁_supp : Function.support h₁ ⊆ Metric.closedBall 0 (‖w₀‖ + r) := by
    intro z hz
    have hzB : z ∈ B := by
      by_contra hnot
      exact hz (Set.indicator_of_notMem hnot h)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzw : ‖z - w₀‖ ≤ r := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hzB
    calc ‖z‖ = ‖(z - w₀) + w₀‖ := by ring_nf
      _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ ‖w₀‖ + r := by linarith
  have hcont₁ : ContinuousAt (TauCeti.cauchyTransform h₁) w₀ :=
    (continuous_cauchyTransform_of_memLp hp2_nn hh₁_memLp hh₁_supp).continuousAt
  have hh₁_int : Integrable h₁ volume := hh_int.indicator hB_meas
  have hh₂_int : Integrable h₂ volume := hh_int.indicator hB_meas.compl
  have hker₁ : ∀ w : ℂ, Integrable (fun z : ℂ ↦ (w - z)⁻¹ • h₁ z) volume := by
    intro w
    have hconj := ENNReal.HolderConjugate.conjExponent hp1_le
    have hq2 : (p_nn : ℝ≥0∞).conjExponent < 2 := by
      have h1 : (p_nn : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 hp2
      by_contra hge
      push Not at hge
      have h2 : (p_nn : ℝ≥0∞).conjExponent⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hge
      have hsum : (p_nn : ℝ≥0∞)⁻¹ + (p_nn : ℝ≥0∞).conjExponent⁻¹ <
          (2 : ℝ≥0∞)⁻¹ + 2⁻¹ :=
        ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.2 (by positivity)) h1 h2
      rw [hconj.inv_add_inv_eq_one, ENNReal.inv_two_add_inv_two] at hsum
      exact lt_irrefl 1 hsum
    exact TauCeti.integrable_sub_inv_smul_of_memLp hq2 hh₁_memLp hh₁_supp w
  have hker₂ : ∀ w ∈ Metric.ball w₀ (r / 2),
      Integrable (fun z : ℂ ↦ (w - z)⁻¹ • h₂ z) volume := by
    intro w hw
    have hw_dist : ‖w - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    refine (hh₂_int.norm.const_mul (2 / r)).mono'
      (((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul
        hh₂_int.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ B
    · simp [h₂, hz]
    · have hz_gt : r < ‖z - w₀‖ := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz
      have hzw : r / 2 < ‖w - z‖ := by
        have htri : ‖z - w₀‖ ≤ ‖w - z‖ + ‖w - w₀‖ := by
          calc ‖z - w₀‖ = ‖(w - w₀) - (w - z)‖ := by ring_nf
            _ ≤ ‖w - w₀‖ + ‖w - z‖ := norm_sub_le _ _
            _ = ‖w - z‖ + ‖w - w₀‖ := add_comm _ _
        linarith
      rw [norm_smul, norm_inv]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : (2 / r) * (r / 2) = 1 := by field_simp [hr.ne']
      nlinarith
  have hcont₂_int : ContinuousAt (fun w : ℂ ↦ ∫ z : ℂ, (w - z)⁻¹ • h₂ z) w₀ := by
    refine continuousAt_of_dominated (F := fun w z ↦ (w - z)⁻¹ • h₂ z)
      (bound := fun z ↦ (2 / r) * ‖h₂ z‖) ?_ ?_ (hh₂_int.norm.const_mul (2 / r)) ?_
    · filter_upwards [Metric.ball_mem_nhds w₀ (half_pos hr)] with w hw
      exact (hker₂ w hw).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds w₀ (half_pos hr)] with w hw
      have hw_dist : ‖w - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ B
      · simp [h₂, hz]
      · have hz_gt : r < ‖z - w₀‖ := by
          simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz
        have hzw : r / 2 < ‖w - z‖ := by
          have htri : ‖z - w₀‖ ≤ ‖w - z‖ + ‖w - w₀‖ := by
            calc ‖z - w₀‖ = ‖(w - w₀) - (w - z)‖ := by ring_nf
              _ ≤ ‖w - w₀‖ + ‖w - z‖ := norm_sub_le _ _
              _ = ‖w - z‖ + ‖w - w₀‖ := add_comm _ _
          linarith
        rw [norm_smul, norm_inv]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have : (2 / r) * (r / 2) = 1 := by field_simp [hr.ne']
        nlinarith
    · filter_upwards with z
      by_cases hz : z ∈ B
      · have hz_eq : h₂ z = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz) h
        simp [hz_eq, continuousAt_const]
      · have hne : w₀ - z ≠ 0 := by
          intro h0
          apply hz
          have : z = w₀ := (sub_eq_zero.mp h0).symm
          subst this
          exact Metric.mem_closedBall_self hr.le
        exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).smul continuousAt_const
  have hcont₂ : ContinuousAt (TauCeti.cauchyTransform h₂) w₀ := by
    have heq2 : TauCeti.cauchyTransform h₂ = fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z : ℂ, (w - z)⁻¹ • h₂ z :=
      funext (TauCeti.cauchyTransform_apply h₂)
    rw [heq2]
    exact hcont₂_int.const_smul (Real.pi : ℂ)⁻¹
  have heq : TauCeti.cauchyTransform h =ᶠ[𝓝 w₀]
      fun w ↦ TauCeti.cauchyTransform h₁ w + TauCeti.cauchyTransform h₂ w := by
    filter_upwards [Metric.ball_mem_nhds w₀ (half_pos hr)] with w hw
    rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
      TauCeti.cauchyTransform_apply, ← smul_add, ← integral_add (hker₁ w) (hker₂ w hw)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ B <;> simp [h₁, h₂, hz]
  exact (hcont₁.add hcont₂).congr heq.symm

end PlanarMeasureAndCauchyTransform

/-! ### 2. Whitney–Gehring Cube and Outer-Region Estimates -/

section WhitneyGehringAndOuterRegion

/-- Two-sided distance estimate from `ρ(z)` to the real curve `ρ(ℝ)` under uniform radial
bi-Lipschitz bounds along `ℝ`. -/
theorem infDist_qcRealCurve_bounds {ρ : ℂ → ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hrad : ∀ (t : ℝ) (z : ℂ),
      c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ (t : ℂ)‖ ∧ ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    (z : ℂ) :
    c₁ * |z.im| ≤ Metric.infDist (ρ z) (ρ '' (Complex.ofReal '' Set.univ)) ∧
      Metric.infDist (ρ z) (ρ '' (Complex.ofReal '' Set.univ)) ≤ c₂ * |z.im| := by
  let Γ : Set ℂ := ρ '' (Complex.ofReal '' Set.univ)
  have hΓ_ne : Γ.Nonempty := ⟨ρ 0, ⟨0, ⟨0, trivial, rfl⟩, rfl⟩⟩
  constructor
  · rw [Metric.infDist_eq_iInf]
    refine le_ciInf ?_
    rintro ⟨w, ⟨_, ⟨t, -, rfl⟩, rfl⟩⟩
    rw [dist_eq_norm]
    have him : |z.im| ≤ ‖z - (t : ℂ)‖ := by
      have h := Complex.abs_im_le_norm (z - (t : ℂ))
      simpa using h
    exact (mul_le_mul_of_nonneg_left him hc₁).trans (hrad t z).1
  · have hz_re : ρ (z.re : ℂ) ∈ Γ := ⟨(z.re : ℂ), ⟨z.re, trivial, rfl⟩, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := ρ z) hz_re
    rw [dist_eq_norm] at hle
    have hnorm : ‖z - (z.re : ℂ)‖ = |z.im| := by
      have heq : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hle.trans (by simpa only [hnorm] using (hrad z.re z).2)

/-- Image area bound for an axis-parallel square `axisSquare z₀ ℓ` under a map radially
Lipschitz from `(z₀.re : ℂ)`. -/
theorem volume_real_image_axisSquare_le_of_radial {ρ : ℂ → ℂ} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (z₀ : ℂ) (hrad : ∀ z : ℂ, ‖ρ z - ρ (z₀.re : ℂ)‖ ≤ c₂ * ‖z - (z₀.re : ℂ)‖)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume.real (ρ '' axisSquare z₀ ℓ) ≤
      Real.pi * (c₂ * (ℓ / 2 + (ℓ / 2 + |z₀.im|))) ^ 2 := by
  set R : ℝ := c₂ * (ℓ / 2 + (ℓ / 2 + |z₀.im|))
  have hR_nn : 0 ≤ R := by positivity
  have hsub : ρ '' axisSquare z₀ ℓ ⊆ Metric.closedBall (ρ (z₀.re : ℂ)) R := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [mem_axisSquare_iff] at hz
    have hre : |z.re - z₀.re| ≤ ℓ / 2 := by simpa using hz.1
    have him : |z.im| ≤ ℓ / 2 + |z₀.im| := by
      have him0 : |z.im - z₀.im| ≤ ℓ / 2 := by simpa using hz.2
      calc |z.im| = |(z.im - z₀.im) + z₀.im| := by ring_nf
        _ ≤ |z.im - z₀.im| + |z₀.im| := abs_add_le _ _
        _ ≤ ℓ / 2 + |z₀.im| := by linarith
    have hz_norm : ‖z - (z₀.re : ℂ)‖ ≤ ℓ / 2 + (ℓ / 2 + |z₀.im|) := by
      calc ‖z - (z₀.re : ℂ)‖
          ≤ |(z - (z₀.re : ℂ)).re| + |(z - (z₀.re : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - z₀.re| + |z.im| := by simp
        _ ≤ ℓ / 2 + (ℓ / 2 + |z₀.im|) := add_le_add hre him
    exact (hrad z).trans (mul_le_mul_of_nonneg_left hz_norm hc₂)
  have hvol_le : volume (ρ '' axisSquare z₀ ℓ) ≤ volume (Metric.closedBall (ρ (z₀.re : ℂ)) R) :=
    measure_mono hsub
  have hball_vol : volume (Metric.closedBall (ρ (z₀.re : ℂ)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR_nn, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono (by rw [hball_vol]; exact ENNReal.ofReal_ne_top) hvol_le).trans_eq
    (by rw [hball_vol, ENNReal.toReal_ofReal (by positivity)])

/-- Image area bound for the Whitney square `axisSquare z₀ (|z₀.im| / 2)` via radial Lipschitz
growth from `(z₀.re : ℂ)`. -/
theorem volume_real_image_whitneySquare_le {ρ : ℂ → ℂ} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (z₀ : ℂ) (hrad : ∀ z : ℂ, ‖ρ z - ρ (z₀.re : ℂ)‖ ≤ c₂ * ‖z - (z₀.re : ℂ)‖) :
    volume.real (ρ '' axisSquare z₀ (|z₀.im| / 2)) ≤
      9 * Real.pi * c₂ ^ 2 / 4 * |z₀.im| ^ 2 := by
  have h := volume_real_image_axisSquare_le_of_radial hc₂ z₀ hrad (by positivity : 0 ≤ |z₀.im| / 2)
  have heq : Real.pi * (c₂ * (|z₀.im| / 2 / 2 + (|z₀.im| / 2 / 2 + |z₀.im|))) ^ 2 =
      9 * Real.pi * c₂ ^ 2 / 4 * |z₀.im| ^ 2 := by ring
  linarith

/-- Square-root Cauchy–Schwarz bound for the $L^1$ integral of `‖planarWirtingerDeriv ρ‖` over
an axis-parallel square `axisSquare z₀ ℓ` (`ℓ > 0`) for any compactly supported $k$-Beltrami
solution. -/
theorem setIntegral_planarWirtingerDeriv_axisSquare_le {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ≤
      (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * ℓ *
        Real.sqrt (volume.real (ρ '' axisSquare z₀ ℓ)) := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have h1mk2_pos : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  set Q : Set ℂ := axisSquare z₀ ℓ
  have hQ_comp : IsCompact Q := isCompact_axisSquare z₀ ℓ
  have hQ_meas : MeasurableSet Q := measurableSet_axisSquare z₀ ℓ
  have hQ_fin : volume Q ≠ ∞ := hQ_comp.measure_lt_top.ne
  have hqc := hρ.isQuasiconformalHomeomorphOn
  have hDf2_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2) Q volume :=
    hqc.integrableOn_norm_fderiv_sq_of_isCompact hQ_comp (Set.subset_univ _)
  have hw_meas : Measurable (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖) :=
    continuous_norm.measurable.comp (measurable_planarWirtingerDeriv ρ)
  have hpt_Df : ∀ z : ℂ, ‖planarWirtingerDeriv ρ z‖ ≤ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ := by
    intro z
    rw [planarWirtingerDeriv_eq_fderiv, norm_mul, norm_inv, Complex.norm_ofNat]
    have htri : ‖fderiv ℝ (ρ : ℂ → ℂ) z 1 - Complex.I * fderiv ℝ (ρ : ℂ → ℂ) z Complex.I‖ ≤
        2 * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ := by
      calc ‖fderiv ℝ (ρ : ℂ → ℂ) z 1 - Complex.I * fderiv ℝ (ρ : ℂ → ℂ) z Complex.I‖
          ≤ ‖fderiv ℝ (ρ : ℂ → ℂ) z 1‖ + ‖Complex.I * fderiv ℝ (ρ : ℂ → ℂ) z Complex.I‖ :=
            norm_sub_le _ _
        _ = ‖fderiv ℝ (ρ : ℂ → ℂ) z 1‖ + ‖fderiv ℝ (ρ : ℂ → ℂ) z Complex.I‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖(1 : ℂ)‖ +
              ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖Complex.I‖ :=
            add_le_add ((fderiv ℝ (ρ : ℂ → ℂ) z).le_opNorm 1)
              ((fderiv ℝ (ρ : ℂ → ℂ) z).le_opNorm Complex.I)
        _ = 2 * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ := by rw [norm_one, Complex.norm_I]; ring
    linarith
  have hw2_int : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ ^ 2) Q volume := by
    refine hDf2_int.mono' (hw_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt_Df z) 2
  have hw_int : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖) Q volume := by
    have h1 : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) Q volume := integrableOn_const hQ_fin
    refine (hw2_int.add h1).mono' hw_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖planarWirtingerDeriv ρ z‖ ≤ ‖planarWirtingerDeriv ρ z‖ ^ 2 + 1
    nlinarith [sq_nonneg (‖planarWirtingerDeriv ρ z‖ - 1)]
  have hcs := sq_setIntegral_le_volume_real_mul_setIntegral_sq hQ_fin hw_int hw2_int
  have hJ_ae : ∀ᵐ z : ℂ ∂volume.restrict Q,
      ‖planarWirtingerDeriv ρ z‖ ^ 2 ≤ (1 - k ^ 2)⁻¹ * complexJacobian ρ z := by
    filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
      ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
    have hbar_le : ‖planarWirtingerDerivBar ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ := by
      rw [hbel, norm_mul]
      exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    have hbar_sq : ‖planarWirtingerDerivBar ρ z‖ ^ 2 ≤ k ^ 2 * ‖planarWirtingerDeriv ρ z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hbar_le 2).trans_eq (mul_pow _ _ 2)
    have hJ_ge : (1 - k ^ 2) * ‖planarWirtingerDeriv ρ z‖ ^ 2 ≤ complexJacobian ρ z := by
      rw [complexJacobian_apply]
      linarith
    exact (le_inv_mul_iff₀ h1mk2_pos).mpr hJ_ge
  have hJ_int : IntegrableOn (complexJacobian ρ) Q volume :=
    hqc.integrableOn_complexJacobian_of_isCompact hQ_comp (Set.subset_univ _)
  have hw2_le : ∫ z in Q, ‖planarWirtingerDeriv ρ z‖ ^ 2 ≤
      (1 - k ^ 2)⁻¹ * volume.real (ρ '' Q) := by
    calc ∫ z in Q, ‖planarWirtingerDeriv ρ z‖ ^ 2
        ≤ ∫ z in Q, (1 - k ^ 2)⁻¹ * complexJacobian ρ z :=
          integral_mono_ae hw2_int (hJ_int.const_mul _) hJ_ae
      _ = (1 - k ^ 2)⁻¹ * ∫ z in Q, complexJacobian ρ z := integral_const_mul _ _
      _ = (1 - k ^ 2)⁻¹ * volume.real (ρ '' Q) := by
          rw [hqc.integral_complexJacobian_eq_volume_real_image isOpen_univ hQ_comp
            (Set.subset_univ _)]
  have hvolQ : volume.real Q = ℓ ^ 2 := by
    rw [volume_real_axisSquare, max_eq_left hℓ.le]
  have hsq_le : (∫ z in Q, ‖planarWirtingerDeriv ρ z‖) ^ 2 ≤
      ((1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * ℓ * Real.sqrt (volume.real (ρ '' Q))) ^ 2 := by
    have hpow : ((1 - k ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - k ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1mk2_pos.le, Nat.cast_ofNat]
      norm_num [Real.rpow_neg_one]
    have hvol_nn : 0 ≤ volume.real (ρ '' Q) := by rw [Measure.real_def]; exact ENNReal.toReal_nonneg
    calc (∫ z in Q, ‖planarWirtingerDeriv ρ z‖) ^ 2
        ≤ volume.real Q * ∫ z in Q, ‖planarWirtingerDeriv ρ z‖ ^ 2 := hcs
      _ ≤ ℓ ^ 2 * ((1 - k ^ 2)⁻¹ * volume.real (ρ '' Q)) := by
          rw [hvolQ]
          exact mul_le_mul_of_nonneg_left hw2_le (sq_nonneg ℓ)
      _ = ((1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * ℓ * Real.sqrt (volume.real (ρ '' Q))) ^ 2 := by
          rw [mul_pow, mul_pow, hpow, Real.sq_sqrt hvol_nn]
          ring
  have hI_nn : 0 ≤ ∫ z in Q, ‖planarWirtingerDeriv ρ z‖ :=
    setIntegral_nonneg hQ_meas fun _ _ ↦ norm_nonneg _
  have hrhs_nn : 0 ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * ℓ * Real.sqrt (volume.real (ρ '' Q)) := by
    positivity
  nlinarith [sq_abs (∫ z in Q, ‖planarWirtingerDeriv ρ z‖)]

private lemma integral_norm_sub_rpow_axisSquare_le (z₀ : ℂ) {ℓ s : ℝ} (hℓ : 0 < ℓ)
    (hs : -2 < s) :
    IntegrableOn (fun z : ℂ ↦ ‖z - z₀‖ ^ s) (axisSquare z₀ ℓ) volume ∧
      ∫ z in axisSquare z₀ ℓ, ‖z - z₀‖ ^ s ≤
        2 * Real.pi * (ℓ ^ (2 + s) / (2 + s)) := by
  have hsub : axisSquare z₀ ℓ ⊆ Metric.ball z₀ ℓ := by
    intro z hz
    rw [mem_axisSquare_iff] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - z₀‖ ^ 2 < ℓ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h1 : (z - z₀).re * (z - z₀).re ≤ (ℓ / 2) ^ 2 := by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
      have h2 : (z - z₀).im * (z - z₀).im ≤ (ℓ / 2) ^ 2 := by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
      nlinarith [sq_pos_of_pos hℓ]
    nlinarith [norm_nonneg (z - z₀)]
  have hs' : -(Module.finrank ℝ ℂ : ℝ) < s := by
    simpa [Complex.finrank_real_complex] using hs
  have hint_ball : IntegrableOn (fun z : ℂ ↦ ‖z - z₀‖ ^ s) (Metric.ball z₀ ℓ) volume := by
    simpa only [norm_sub_rev] using
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs' z₀ (R := ℓ)
  have hint_Q : IntegrableOn (fun z : ℂ ↦ ‖z - z₀‖ ^ s) (axisSquare z₀ ℓ) volume :=
    hint_ball.mono_set hsub
  refine ⟨hint_Q, ?_⟩
  have hmono : ∫ z in axisSquare z₀ ℓ, ‖z - z₀‖ ^ s ≤
      ∫ z in Metric.ball z₀ ℓ, ‖z - z₀‖ ^ s :=
    setIntegral_mono_set hint_ball (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsub.eventuallySubset
  have hball_val := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs' hℓ.le z₀
  have hvol1 : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real_def, Complex.volume_ball]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat, hvol1] at hball_val
  have hball_eq : ∫ z in Metric.ball z₀ ℓ, ‖z - z₀‖ ^ s = ∫ y in Metric.ball z₀ ℓ, ‖z₀ - y‖ ^ s :=
    setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [norm_sub_rev]
  rw [hball_eq, hball_val] at hmono
  exact hmono

/-- Uniform Gehring–Whitney cube bound: for `IsBeltramiCoeff k` and `0 < c₂`, there exists `C_G > 0`
such that for any compactly supported `k`-Beltrami solution `ρ` with `‖ρ z - ρ t‖ ≤ c₂ * ‖z - t‖`
for all `t ∈ ℝ, z ∈ ℂ` and any `z₀ : ℂ` with `z₀.im ≠ 0`, `‖∂_z ρ(z)‖ / (‖z - z₀‖ * |z.im|)` is
integrable on the Whitney square `Q₀ = axisSquare z₀ (|z₀.im| / 2)` with integral at most
`C_G`. -/
theorem exists_gehring_whitney_cube_bound {k c₂ : ℝ} (hk : IsBeltramiCoeff k) (hc₂ : 0 < c₂) :
    ∃ C_G : ℝ, 0 < C_G ∧
      ∀ (μ : ℂ → ℂ) (ρ : ℂ ≃ₜ ℂ), IsCompactBeltramiSolution k μ ρ →
        (∀ (t : ℝ) (z : ℂ), ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖) →
        ∀ z₀ : ℂ, z₀.im ≠ 0 →
          IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|))
            (axisSquare z₀ (|z₀.im| / 2)) volume ∧
            ∫ z in axisSquare z₀ (|z₀.im| / 2),
              ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|) ≤ C_G := by
  obtain ⟨p, C_geh, hp, hC_geh, hG⟩ :=
    gehring_quasiconformal_higherIntegrability_proved (one_le_maximalDilatation hk)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2p_gt2 : 2 < 2 * p := by linarith
  let q : ℝ := (2 * p) / (2 * p - 1)
  have h2p_conj : (2 * p).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp only [q]
    field_simp [(by linarith : 2 * p - 1 ≠ 0)]
    ring
  have hq_lt2 : q < 2 := by
    dsimp only [q]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hneg_q : -2 < -q := by linarith
  have h2mq_pos : 0 < 2 - q := by linarith
  have h1mk2_pos : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  let A_rad : ℝ := Real.sqrt (9 * Real.pi * c₂ ^ 2 / 4)
  have hA_rad_pos : 0 < A_rad := Real.sqrt_pos.mpr (by positivity)
  let B_w : ℝ := (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_geh ^ (1 / 2 : ℝ) * 2 ^ (1 - 1 / p) * A_rad
  let B_k : ℝ := (2 * Real.pi / (2 - q)) ^ (1 / q) * (1 / 2 : ℝ) ^ (2 / q - 1)
  let C_G : ℝ := 2 * B_w * B_k + 1
  have hC_G_pos : 0 < C_G := by positivity
  refine ⟨C_G, hC_G_pos, fun μ ρ hρ hrad z₀ hz₀ ↦ ?_⟩
  set y : ℝ := |z₀.im|
  have hy : 0 < y := abs_pos.mpr hz₀
  set ℓ : ℝ := y / 2
  have hℓ : 0 < ℓ := half_pos hy
  set Q₀ : Set ℂ := axisSquare z₀ ℓ
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_axisSquare z₀ ℓ
  have hG_univ : SatisfiesGehringReverseHolder p C_geh ρ Set.univ :=
    hG Set.univ Set.univ isOpen_univ ρ hρ.isQuasiconformalHomeomorphOn
  have harea : ∫ z in Q₀, complexJacobian ρ z ≤ volume.real (ρ '' Q₀) := by
    rw [hρ.isQuasiconformalHomeomorphOn.integral_complexJacobian_eq_volume_real_image
      isOpen_univ (isCompact_axisSquare z₀ ℓ) (Set.subset_univ _)]
  have hw_rpow := rpow_integral_planarWirtingerDeriv_le_of_satisfiesGehringReverseHolder
    hρ hG_univ hℓ harea
  have hw_memLp : MemLp (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖)
      (ENNReal.ofReal (2 * p)) (volume.restrict Q₀) := by
    have hint_rpow := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder
      hρ hG_univ z₀ ℓ
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖)
        (volume.restrict Q₀) :=
      (continuous_norm.measurable.comp (measurable_planarWirtingerDeriv ρ)).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact hint_rpow.congr_fun (fun z _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]) hQ₀_meas
  obtain ⟨hk_int, hk_bound⟩ := integral_norm_sub_rpow_axisSquare_le z₀ hℓ hneg_q
  have hk_memLp : MemLp (fun z : ℂ ↦ ‖z - z₀‖⁻¹)
      (ENNReal.ofReal q) (volume.restrict Q₀) := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - z₀‖⁻¹) (volume.restrict Q₀) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv
        |>.aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr h2p_conj.symm.pos)
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal h2p_conj.symm.nonneg]
    refine hk_int.congr_fun (fun z _ ↦ ?_) hQ₀_meas
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.inv_rpow (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _)]
  have hprod_int : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹)
      Q₀ volume := by
    have hsm : AEStronglyMeasurable (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹)
        (volume.restrict Q₀) :=
      hw_memLp.aestronglyMeasurable.mul hk_memLp.aestronglyMeasurable
    let _ : ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal q) 1 := by
      refine ⟨?_⟩
      rw [inv_one, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_inv_of_pos h2p_conj.symm.pos,
        ← ENNReal.ofReal_add (by positivity) h2p_conj.symm.inv_nonneg,
        h2p_conj.inv_add_inv_eq_one, ENNReal.ofReal_one]
    have hmem1 : MemLp (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) 1
        (volume.restrict Q₀) := by
      have hle := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume.restrict Q₀)
        (p := ENNReal.ofReal (2 * p)) (q := ENNReal.ofReal q) (r := 1)
        (· * ·) 1 continuous_mul hw_memLp.aestronglyMeasurable hk_memLp.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [nnNorm_mul])
      have hlt : eLpNorm (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) 1
          (volume.restrict Q₀) < ⊤ := by
        have hmul_lt := ENNReal.mul_lt_top hw_memLp.eLpNorm_lt_top hk_memLp.eLpNorm_lt_top
        exact hle.trans_lt (by simpa only [ENNReal.coe_one, one_mul] using hmul_lt)
      exact memLp_iff.mpr hlt
    exact memLp_one_iff_integrable.mp hmem1
  have him_lb : ∀ z ∈ Q₀, y / 2 ≤ |z.im| := by
    intro z hz
    rw [mem_axisSquare_iff] at hz
    have him0 : |z.im - z₀.im| ≤ y / 4 := by
      have h2 := hz.2
      simp only [sub_im] at h2
      have hdiv : ℓ / 2 = y / 4 := by simp only [ℓ]; ring
      linarith
    have htri : |z₀.im| ≤ |z.im| + |z.im - z₀.im| := by
      calc |z₀.im| = |z.im - (z.im - z₀.im)| := by ring_nf
        _ ≤ |z.im| + |z.im - z₀.im| := abs_sub _ _
    linarith
  have hmain_int : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|))
      Q₀ volume := by
    have hsm : AEStronglyMeasurable
        (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|))
        (volume.restrict Q₀) :=
      ((continuous_norm.measurable.comp (measurable_planarWirtingerDeriv ρ)).div
        (((continuous_id.sub continuous_const).norm.mul
          (continuous_abs.comp Complex.continuous_im)).measurable)).aestronglyMeasurable
    refine (hprod_int.const_mul (2 / y)).mono' hsm ?_
    filter_upwards [ae_restrict_mem hQ₀_meas] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    have himz : y / 2 ≤ |z.im| := him_lb z hz
    have himz_pos : 0 < |z.im| := (by positivity : 0 < y / 2).trans_le himz
    calc ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)
        = |z.im|⁻¹ * (‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (y / 2)⁻¹ * (‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) := by
          gcongr
      _ = (2 / y) * (‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) := by
          rw [inv_div]
  refine ⟨hmain_int, ?_⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg h2p_conj
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
    hw_memLp hk_memLp
  have hk_rpow_eq : (∫ z in Q₀, (‖z - z₀‖⁻¹) ^ q) = ∫ z in Q₀, ‖z - z₀‖ ^ (-q) := by
    refine setIntegral_congr_fun hQ₀_meas fun z _ ↦ ?_
    rw [Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  have hw_rpow_eq : (∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
      B_w * y ^ (1 / p) := by
    have hvol_img := volume_real_image_whitneySquare_le hc₂.le z₀ (fun z ↦ hrad z₀.re z)
    have hsqrt_le : (volume.real (ρ '' Q₀)) ^ (1 / 2 : ℝ) ≤ A_rad * y := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (volume.real (ρ '' Q₀))
          ≤ Real.sqrt (9 * Real.pi * c₂ ^ 2 / 4 * y ^ 2) := Real.sqrt_le_sqrt hvol_img
        _ = Real.sqrt (9 * Real.pi * c₂ ^ 2 / 4) * Real.sqrt (y ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = A_rad * y := by rw [Real.sqrt_sq hy.le]
    have hℓ_pow : ℓ ^ (1 / p - 1) = 2 ^ (1 - 1 / p) * y ^ (1 / p - 1) := by
      rw [show ℓ = y * 2⁻¹ by simp only [ℓ, div_eq_mul_inv]]
      rw [Real.mul_rpow hy.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_sub, mul_comm]
    have hy_pow : y ^ (1 / p - 1) * y = y ^ (1 / p) := by
      conv_rhs => rw [show (1 / p : ℝ) = (1 / p - 1) + 1 by ring]
      rw [Real.rpow_add hy, Real.rpow_one]
    calc (∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p))
        ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_geh ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
            (volume.real (ρ '' Q₀)) ^ (1 / 2 : ℝ) := hw_rpow
      _ ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_geh ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
            (A_rad * y) := by gcongr
      _ = B_w * (y ^ (1 / p - 1) * y) := by
          dsimp only [B_w]
          rw [hℓ_pow]
          ring
      _ = B_w * y ^ (1 / p) := by rw [hy_pow]
  have hk_rpow_le : (∫ z in Q₀, (‖z - z₀‖⁻¹) ^ q) ^ (1 / q) ≤ B_k * y ^ (2 / q - 1) := by
    rw [hk_rpow_eq]
    have hI_nn : 0 ≤ ∫ z in Q₀, ‖z - z₀‖ ^ (-q) :=
      setIntegral_nonneg hQ₀_meas fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hk_bound' : ∫ z in Q₀, ‖z - z₀‖ ^ (-q) ≤
        (2 * Real.pi / (2 - q)) * (1 / 2 : ℝ) ^ (2 - q) * y ^ (2 - q) := by
      refine hk_bound.trans_eq ?_
      have hdiv : ℓ ^ (2 + -q) = (1 / 2 : ℝ) ^ (2 - q) * y ^ (2 - q) := by
        have h1 : ℓ = (1 / 2 : ℝ) * y := by simp only [ℓ]; ring
        rw [h1, Real.mul_rpow (by positivity) hy.le, show 2 + -q = 2 - q by ring]
      rw [hdiv]
      ring
    have hrpow := Real.rpow_le_rpow hI_nn hk_bound' (div_nonneg zero_le_one h2p_conj.symm.pos.le)
    have h1 : 0 ≤ 2 * Real.pi / (2 - q) := by positivity
    have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ (2 - q) := Real.rpow_nonneg hhalf_nn (2 - q)
    have h3 : 0 ≤ y ^ (2 - q) := Real.rpow_nonneg hy.le (2 - q)
    have hhalf_rpow : ((1 / 2 : ℝ) ^ (2 - q)) ^ (1 / q) = (1 / 2 : ℝ) ^ ((2 - q) * (1 / q)) :=
      (Real.rpow_mul hhalf_nn (2 - q) (1 / q)).symm
    have hy_rpow : (y ^ (2 - q)) ^ (1 / q) = y ^ ((2 - q) * (1 / q)) :=
      (Real.rpow_mul hy.le (2 - q) (1 / q)).symm
    have hmul1 : ((2 * Real.pi / (2 - q)) * (1 / 2 : ℝ) ^ (2 - q) * y ^ (2 - q)) ^ (1 / q) =
        (2 * Real.pi / (2 - q)) ^ (1 / q) * ((1 / 2 : ℝ) ^ (2 - q)) ^ (1 / q) *
          (y ^ (2 - q)) ^ (1 / q) := by
      rw [Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2]
    have he1 : (2 - q) * (1 / q) = 2 / q - 1 := by field_simp [h2p_conj.symm.pos.ne']
    have hsplit : ((2 * Real.pi / (2 - q)) * (1 / 2 : ℝ) ^ (2 - q) * y ^ (2 - q)) ^ (1 / q) =
        B_k * y ^ (2 / q - 1) := by
      rw [hmul1, hhalf_rpow, hy_rpow, he1]
    exact hrpow.trans_eq hsplit
  have hprod_le : ∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹ ≤ B_w * B_k * y := by
    have hsum_exp : 1 / p + (2 / q - 1) = 1 := by
      have hinv : (2 * p)⁻¹ + q⁻¹ = 1 := h2p_conj.inv_add_inv_eq_one
      have h1 : 1 / p = 2 * (2 * p)⁻¹ := by field_simp [hp_pos.ne']
      have h2 : 2 / q = 2 * q⁻¹ := by ring
      linarith
    have hpow_y : y ^ (1 / p) * y ^ (2 / q - 1) = y := by
      rw [← Real.rpow_add hy, hsum_exp, Real.rpow_one]
    have hq_nn : 0 ≤ (∫ z in Q₀, (‖z - z₀‖⁻¹) ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (setIntegral_nonneg hQ₀_meas fun _ _ ↦
        Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _) _
    calc ∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹
        ≤ (∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) *
            (∫ z in Q₀, (‖z - z₀‖⁻¹) ^ q) ^ (1 / q) := hholder
      _ ≤ (B_w * y ^ (1 / p)) * (B_k * y ^ (2 / q - 1)) :=
          mul_le_mul hw_rpow_eq hk_rpow_le hq_nn (by positivity)
      _ = B_w * B_k * (y ^ (1 / p) * y ^ (2 / q - 1)) := by ring
      _ = B_w * B_k * y := by rw [hpow_y]
  have hint_le : ∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|) ≤
      (2 / y) * ∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hmain_int (hprod_int.const_mul (2 / y)) ?_
    filter_upwards [ae_restrict_mem hQ₀_meas] with z hz
    have himz : y / 2 ≤ |z.im| := him_lb z hz
    have himz_pos : 0 < |z.im| := (by positivity : 0 < y / 2).trans_le himz
    calc ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)
        = |z.im|⁻¹ * (‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (y / 2)⁻¹ * (‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) := by gcongr
      _ = (2 / y) * (‖planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹) := by rw [inv_div]
  calc ∫ z in Q₀, ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)
      ≤ (2 / y) * (B_w * B_k * y) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
    _ = 2 * B_w * B_k := by field_simp [hy.ne']
    _ ≤ C_G := by dsimp only [C_G]; linarith

/-- Outside the Whitney square `Q₀ = axisSquare z₀ (|z₀.im| / 2)`, `‖z - z₀.re‖ ≤ 5 * ‖z - z₀‖`,
yielding the outer-region `lintegral` bound against the real-axis singular integral. -/
theorem lintegral_outer_le_five_mul_real (S : Set ℂ) (z₀ : ℂ) (f : ℂ → ℝ) :
    ∫⁻ z in S \ axisSquare z₀ (|z₀.im| / 2), ENNReal.ofReal (f z / (‖z - z₀‖ * |z.im|)) ≤
      ENNReal.ofReal 5 *
        ∫⁻ z in S, ENNReal.ofReal (f z / (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
  set Q₀ : Set ℂ := axisSquare z₀ (|z₀.im| / 2)
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_axisSquare z₀ (|z₀.im| / 2)
  have hpt : ∀ z ∈ Q₀ᶜ,
      ENNReal.ofReal (f z / (‖z - z₀‖ * |z.im|)) ≤
        ENNReal.ofReal 5 * ENNReal.ofReal (f z / (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
    intro z hz
    by_cases hf : f z ≤ 0
    · have h1 : f z / (‖z - z₀‖ * |z.im|) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hf (by positivity)
      rw [ENNReal.ofReal_of_nonpos h1]
      exact zero_le
    push Not at hf
    have hnot : ¬ (|(z - z₀).re| ≤ |z₀.im| / 4 ∧ |(z - z₀).im| ≤ |z₀.im| / 4) := by
      simpa [Q₀, mem_axisSquare_iff, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hz
    have hz_ge : |z₀.im| / 4 ≤ ‖z - z₀‖ := by
      rcases not_and_or.mp hnot with hre | him
      · exact (not_le.mp hre).le.trans (Complex.abs_re_le_norm (z - z₀))
      · exact (not_le.mp him).le.trans (Complex.abs_im_le_norm (z - z₀))
    have hfive : ‖z - (z₀.re : ℂ)‖ ≤ 5 * ‖z - z₀‖ := by
      have hdiff : z - (z₀.re : ℂ) = (z - z₀) + (z₀.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have htri : ‖z - (z₀.re : ℂ)‖ ≤ ‖z - z₀‖ + |z₀.im| := by
        calc ‖z - (z₀.re : ℂ)‖
            ≤ ‖z - z₀‖ + ‖(z₀.im : ℂ) * Complex.I‖ := by rw [hdiff]; exact norm_add_le _ _
          _ = ‖z - z₀‖ + |z₀.im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases him0 : z.im = 0
    · simp [him0]
    by_cases hz0 : z = z₀
    · exfalso
      apply hnot
      subst hz0
      simp only [sub_self, zero_re, zero_im, abs_zero]
      exact ⟨by positivity, by positivity⟩
    have hz_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
    have him_pos : 0 < |z.im| := abs_pos.mpr him0
    have hzr_pos : 0 < ‖z - (z₀.re : ℂ)‖ := him_pos.trans_le (by
      have h := Complex.abs_im_le_norm (z - (z₀.re : ℂ))
      simpa using h)
    calc f z / (‖z - z₀‖ * |z.im|)
        = 5 * (f z / ((5 * ‖z - z₀‖) * |z.im|)) := by ring
      _ ≤ 5 * (f z / (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
          gcongr
  calc ∫⁻ z in S \ Q₀, ENNReal.ofReal (f z / (‖z - z₀‖ * |z.im|))
      ≤ ∫⁻ z in S \ Q₀, ENNReal.ofReal 5 * ENNReal.ofReal (f z / (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
        refine lintegral_mono_ae ?_
        have hsub : S \ Q₀ ⊆ Q₀ᶜ := fun _ hz ↦ hz.2
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
          (ae_restrict_mem hQ₀_meas.compl)] with z hz
        exact hpt z hz
    _ = ENNReal.ofReal 5 * ∫⁻ z in S \ Q₀, ENNReal.ofReal (f z / (‖z - (z₀.re : ℂ)‖ * |z.im|)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 5 * ∫⁻ z in S, ENNReal.ofReal (f z / (‖z - (z₀.re : ℂ)‖ * |z.im|)) :=
        mul_le_mul_right (lintegral_mono_set Set.sdiff_subset) _

end WhitneyGehringAndOuterRegion

/-! ### 3. Oriented Contour Cauchy Integral and Off-Curve Derivative Bounds -/

section ContourCauchyAndDerivBounds

/-- Unit tangent vector `(ρ ∘ ofReal)'(x) / ‖(ρ ∘ ofReal)'(x)‖` along the real-axis curve `t ↦ ρ(t)`
at `x : ℝ`. -/
@[expose] noncomputable def unitCurveTangent (ρ : ℂ → ℂ) (x : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ ρ (t : ℂ)) x / (‖deriv (fun t : ℝ ↦ ρ (t : ℂ)) x‖ : ℂ)

/-- Explicit function-level formula for `PaperLib.Complex.unitCurveTangent`. -/
lemma unitCurveTangent_def (ρ : ℂ → ℂ) :
    unitCurveTangent ρ =
      fun x : ℝ ↦ deriv (fun t : ℝ ↦ ρ (t : ℂ)) x / (‖deriv (fun t : ℝ ↦ ρ (t : ℂ)) x‖ : ℂ) := rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.unitCurveTangent`. -/
@[simp, grind =]
lemma unitCurveTangent_apply (ρ : ℂ → ℂ) (x : ℝ) :
    unitCurveTangent ρ x =
      deriv (fun t : ℝ ↦ ρ (t : ℂ)) x / (‖deriv (fun t : ℝ ↦ ρ (t : ℂ)) x‖ : ℂ) := rfl

/-- Unit-norm identity `‖unitCurveTangent ρ x‖ = 1` whenever the real-axis derivative is nonzero. -/
lemma norm_unitCurveTangent {ρ : ℂ → ℂ} {x : ℝ}
    (hx : deriv (fun t : ℝ ↦ ρ (t : ℂ)) x ≠ 0) :
    ‖unitCurveTangent ρ x‖ = 1 := by
  rw [unitCurveTangent_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hx)]

/-- Oriented contour Cauchy integral over `E ⊆ ρ(ℝ)`:
`(2πi)⁻¹ * ∫_E (φ(ζ) * (ρ'(t) / ‖ρ'(t)‖)) / (ζ - z) dσ_E(ζ)`, where `t = (ρ⁻¹ ζ).re`. -/
@[expose] noncomputable def contourCauchyIntegral (ρ : ℂ ≃ₜ ℂ) (E : Set ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    ℂ :=
  offCurveCauchyIntegral E (fun ζ ↦ φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) z

/-- Explicit function-level formula for `PaperLib.Complex.contourCauchyIntegral`. -/
lemma contourCauchyIntegral_def (ρ : ℂ ≃ₜ ℂ) (E : Set ℂ) (φ : ℂ → ℂ) :
    contourCauchyIntegral ρ E φ =
      offCurveCauchyIntegral E (fun ζ ↦ φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) := rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.contourCauchyIntegral`. -/
@[simp, grind =]
lemma contourCauchyIntegral_apply (ρ : ℂ ≃ₜ ℂ) (E : Set ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    contourCauchyIntegral ρ E φ z =
      offCurveCauchyIntegral E (fun ζ ↦ φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) z := rfl

/-- Pointwise norm bound on the derivative of a bounded holomorphic function on `Kᶜ` via
Cauchy's estimate on the largest ball `ball z₀ R ⊆ Kᶜ`:
`‖deriv F z₀‖ ≤ B / Metric.infDist z₀ K` whenever `K.Nonempty` and `z₀ ∉ K`. -/
theorem norm_deriv_le_div_infDist_of_isBoundedOn_compl {K : Set ℂ} {F : ℂ → ℂ} {B : ℝ}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (hF_diff : DifferentiableOn ℂ F Kᶜ)
    (hB : 0 ≤ B) (hF_bdd : ∀ z ∈ Kᶜ, ‖F z‖ ≤ B) {z₀ : ℂ} (hz₀ : z₀ ∉ K) :
    ‖deriv F z₀‖ ≤ B / Metric.infDist z₀ K := by
  set d : ℝ := Metric.infDist z₀ K
  have hd_pos : 0 < d :=
    (Metric.infDist_pos_iff_notMem_closure hK_ne).mp (by rwa [hK_closed.closure_eq])
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : B / d < B / d + ε := by linarith
  obtain ⟨r, hr_pos', hr_lt_d, hdiv_lt⟩ :
      ∃ r : ℝ, 0 < r ∧ r < d ∧ B / r < B / d + ε := by
    rcases hB.eq_or_lt with rfl | _
    · refine ⟨d / 2, half_pos hd_pos, half_lt_self hd_pos, ?_⟩
      simp [hε]
    have htend : Tendsto (fun r : ℝ ↦ B / r) (𝓝[<] d) (𝓝 (B / d)) :=
      (tendsto_const_nhds.div tendsto_id hd_pos.ne').mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] d, 0 < r ∧ B / r < B / d + ε :=
      (htend.eventually (gt_mem_nhds hlt)).and
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hd_pos))
        |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    obtain ⟨r, ⟨hr_pos', hr_div⟩, hr_lt⟩ := (hev.and (Ioo_mem_nhdsLT hd_pos)).exists
    exact ⟨r, hr_pos', hr_lt.2, hr_div⟩
  have hball_sub : Metric.closedBall z₀ r ⊆ Kᶜ := by
    intro w hw hwk
    have hdw : d ≤ dist z₀ w := Metric.infDist_le_dist_of_mem hwk
    rw [Metric.mem_closedBall, dist_comm] at hw
    linarith
  have hdiff : DiffContOnCl ℂ F (Metric.ball z₀ r) := by
    refine ⟨hF_diff.mono (Metric.ball_subset_closedBall.trans hball_sub), ?_⟩
    exact (hF_diff.mono hball_sub).continuousOn.mono closure_ball_subset_closedBall
  have hsphere : ∀ z ∈ Metric.sphere z₀ r, ‖F z‖ ≤ B := fun z hz ↦
    hF_bdd z (hball_sub (Metric.sphere_subset_closedBall hz))
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos' hdiff hsphere).trans_lt hdiv_lt

/-- Universal Ahlfors–David bound on `∫_{ζ ∈ Γ} ‖ζ - w‖⁻² dσ_Γ(ζ)`: for every `(1, D)`-AD-regular
planar set `Γ` and every `w ∉ Γ` with `d = Metric.infDist w Γ > 0`,
`∫ ζ, ‖ζ - w‖⁻² ∂curveArcLengthMeasure Γ ≤ 512 * D / d`. -/
theorem integral_inv_sq_curveArcLengthMeasure_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {w : ℂ} (hw : 0 < Metric.infDist w Γ) :
    Integrable (fun ζ : ℂ ↦ ‖ζ - w‖⁻¹ ^ 2) (curveArcLengthMeasure Γ) ∧
      ∫ ζ : ℂ, ‖ζ - w‖⁻¹ ^ 2 ∂curveArcLengthMeasure Γ ≤
        512 * D / Metric.infDist w Γ := by
  have hΓ_ad : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ_ad.pos_constant
  set d : ℝ := Metric.infDist w Γ
  have hdist_ge : ∀ ζ ∈ Γ, d ≤ ‖ζ - w‖ := fun ζ hζ ↦ by
    simpa only [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem (x := w) hζ
  have hmeas_fn : AEStronglyMeasurable (fun ζ : ℂ ↦ ‖ζ - w‖⁻¹ ^ 2) (curveArcLengthMeasure Γ) :=
    (((continuous_norm.measurable.comp (measurable_id.sub measurable_const)).inv).pow_const
      2).aestronglyMeasurable
  have hmeas_Γ : ∀ᵐ ζ ∂curveArcLengthMeasure Γ, ζ ∈ Γ := by
    rw [curveArcLengthMeasure_def]
    exact ae_restrict_mem hΓ_ad.1.measurableSet
  have hsplit : ∀ᵐ ζ ∂curveArcLengthMeasure Γ,
      ‖(‖ζ - w‖⁻¹ ^ 2)‖ₑ ≤ ∑' n : ℕ, (Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)).indicator
        (fun _ ↦ ENNReal.ofReal ((2 ^ n * d)⁻¹ ^ 2)) ζ := by
    filter_upwards [hmeas_Γ] with ζ hζ
    have hζ_ge : d ≤ ‖ζ - w‖ := hdist_ge ζ hζ
    have hpow_unbounded : ∃ n : ℕ, ‖ζ - w‖ ≤ (2 : ℝ) ^ (n + 1) * d := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖ζ - w‖ / d) one_lt_two
      refine ⟨n, ?_⟩
      have h1 : ‖ζ - w‖ < (2 : ℝ) ^ n * d := (div_lt_iff₀ hw).mp hn
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      nlinarith
    let n₀ : ℕ := Nat.find hpow_unbounded
    have hn₀_spec : ‖ζ - w‖ ≤ (2 : ℝ) ^ (n₀ + 1) * d := Nat.find_spec hpow_unbounded
    have hn₀_lb : (2 : ℝ) ^ n₀ * d ≤ ‖ζ - w‖ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
      · simpa [h0] using hζ_ge
      · have hm : ¬ ‖ζ - w‖ ≤ (2 : ℝ) ^ ((n₀ - 1) + 1) * d :=
          Nat.find_min hpow_unbounded (Nat.sub_lt hpos zero_lt_one)
        rw [Nat.sub_add_cancel hpos] at hm
        exact (not_le.mp hm).le
    have hle_term : ‖(‖ζ - w‖⁻¹ ^ 2)‖ₑ ≤
        (Metric.closedBall w ((2 : ℝ) ^ (n₀ + 1) * d)).indicator
          (fun _ ↦ ENNReal.ofReal ((2 ^ n₀ * d)⁻¹ ^ 2)) ζ := by
      have hmem : ζ ∈ Metric.closedBall w ((2 : ℝ) ^ (n₀ + 1) * d) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hn₀_spec
      rw [Set.indicator_of_mem hmem, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : ‖ζ - w‖⁻¹ ≤ ((2 : ℝ) ^ n₀ * d)⁻¹ :=
        inv_anti₀ (by positivity) hn₀_lb
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
    exact hle_term.trans (le_tsum (f := fun n ↦
      (Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)).indicator
        (fun _ ↦ ENNReal.ofReal ((2 ^ n * d)⁻¹ ^ 2)) ζ) n₀)
  have htsum_bound :
      (∫⁻ ζ, ∑' n : ℕ, (Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)).indicator
        (fun _ ↦ ENNReal.ofReal ((2 ^ n * d)⁻¹ ^ 2)) ζ ∂curveArcLengthMeasure Γ) ≤
        ENNReal.ofReal (512 * D / d) := by
    have hmeas_term : ∀ n : ℕ, Measurable
        ((Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)).indicator
          (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ n * d)⁻¹ ^ 2))) := fun n ↦
      measurable_const.indicator measurableSet_closedBall
    rw [lintegral_tsum (fun n ↦ (hmeas_term n).aemeasurable)]
    have hterm_le : ∀ n : ℕ,
        (∫⁻ ζ, (Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)).indicator
          (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ n * d)⁻¹ ^ 2)) ζ ∂curveArcLengthMeasure Γ) ≤
          ENNReal.ofReal (256 * D / d) * ((1 / 2 : ℝ≥0∞) ^ n) := by
      intro n
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      have hcb := curveArcLengthMeasure_closedBall_le hΓ w
        (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1) * d)
      have hval_le : ENNReal.ofReal (((2 : ℝ) ^ n * d)⁻¹ ^ 2) *
          curveArcLengthMeasure Γ (Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)) ≤
          ENNReal.ofReal (((2 : ℝ) ^ n * d)⁻¹ ^ 2) *
            ENNReal.ofReal (128 * D * ((2 : ℝ) ^ (n + 1) * d)) :=
        mul_le_mul_right hcb _
      refine hval_le.trans_eq ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      have hreal : ((2 : ℝ) ^ n * d)⁻¹ ^ 2 * (128 * D * ((2 : ℝ) ^ (n + 1) * d)) =
          (256 * D / d) * (1 / 2 : ℝ) ^ n := by
        have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        rw [sq, pow_succ (2 : ℝ) n, one_div, inv_pow]
        field_simp [hw.ne', h2n]
        ring
      rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      congr 1
      have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        norm_num [ENNReal.ofReal_div_of_pos]
      rw [hhalf_eq]
    have hsum_le : (∑' n : ℕ, ∫⁻ ζ, (Metric.closedBall w ((2 : ℝ) ^ (n + 1) * d)).indicator
        (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ n * d)⁻¹ ^ 2)) ζ ∂curveArcLengthMeasure Γ) ≤
        ∑' n : ℕ, ENNReal.ofReal (256 * D / d) * (1 / 2 : ℝ≥0∞) ^ n :=
      tsum_le_tsum hterm_le
    refine hsum_le.trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hhalf : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
      rw [show (1 / 2 : ℝ≥0∞) = 2⁻¹ by simp [one_div], ENNReal.one_sub_inv_two, inv_inv]
    rw [hhalf, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hfin : (∫⁻ ζ, ‖(‖ζ - w‖⁻¹ ^ 2)‖ₑ ∂curveArcLengthMeasure Γ) ≤ ENNReal.ofReal (512 * D / d) :=
    (lintegral_mono_ae hsplit).trans htsum_bound
  have hint : Integrable (fun ζ : ℂ ↦ ‖ζ - w‖⁻¹ ^ 2) (curveArcLengthMeasure Γ) :=
    ⟨hmeas_fn, hfin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hofReal : ∫⁻ ζ, ‖(‖ζ - w‖⁻¹ ^ 2)‖ₑ ∂curveArcLengthMeasure Γ =
      ENNReal.ofReal (∫ ζ, ‖ζ - w‖⁻¹ ^ 2 ∂curveArcLengthMeasure Γ) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [hofReal] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin

/-- Derivative bound for `contourCauchyIntegral`: if `Γ` is `(1, D)`-AD-regular and closed,
`E ⊆ Γ` is Borel measurable, `‖φ‖ ≤ M` `σ_E`-a.e. with `φ ∈ L¹(σ_E)`, and `z₀ ∉ E` with
`d = Metric.infDist z₀ Γ > 0`, then
`‖deriv (contourCauchyIntegral ρ E φ) z₀‖ ≤ 256 * D * M / (π * d)`. -/
theorem norm_deriv_contourCauchyIntegral_le {D M : ℝ} {Γ E : Set ℂ} {ρ : ℂ ≃ₜ ℂ} {φ : ℂ → ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (hE_closed : IsClosed E) (hE_sub : E ⊆ Γ)
    (hM : 0 ≤ M) (hφ_int : Integrable (fun ζ ↦ φ ζ * unitCurveTangent ρ (ρ.symm ζ).re)
      (curveArcLengthMeasure E))
    (hφ_le : ∀ᵐ ζ ∂curveArcLengthMeasure E,
      ‖φ ζ * unitCurveTangent ρ (ρ.symm ζ).re‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∉ E) (hd : 0 < Metric.infDist z₀ Γ) :
    ‖deriv (contourCauchyIntegral ρ E φ) z₀‖ ≤
      256 * D * M / (Real.pi * Metric.infDist z₀ Γ) := by
  have hderiv := hasDerivAt_offCurveCauchyIntegral_of_isClosed hE_closed hφ_int hz₀
  change HasDerivAt (contourCauchyIntegral ρ E φ) _ z₀ at hderiv
  rw [hderiv.deriv, norm_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
  obtain ⟨hker_int, hker_le⟩ := integral_inv_sq_curveArcLengthMeasure_le hΓ hd
  have hμ_le : curveArcLengthMeasure E ≤ curveArcLengthMeasure Γ :=
    Measure.restrict_mono hE_sub le_rfl
  have hker_intE : Integrable (fun ζ : ℂ ↦ ‖ζ - z₀‖⁻¹ ^ 2) (curveArcLengthMeasure E) :=
    hker_int.mono_measure hμ_le
  have hker_leE : ∫ ζ, ‖ζ - z₀‖⁻¹ ^ 2 ∂curveArcLengthMeasure E ≤
      ∫ ζ, ‖ζ - z₀‖⁻¹ ^ 2 ∂curveArcLengthMeasure Γ := by
    refine integral_mono_measure hμ_le (Eventually.of_forall fun _ ↦ sq_nonneg _) hker_int
  have hdom : Integrable (fun ζ : ℂ ↦ M * ‖ζ - z₀‖⁻¹ ^ 2) (curveArcLengthMeasure E) :=
    hker_intE.const_mul M
  have hpt_ae : ∀ᵐ ζ ∂curveArcLengthMeasure E,
      ‖(φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) / (ζ - z₀) ^ 2‖ ≤ M * ‖ζ - z₀‖⁻¹ ^ 2 := by
    filter_upwards [hφ_le] with ζ hζ
    rw [norm_div, norm_pow, div_eq_mul_inv, inv_pow]
    exact mul_le_mul_of_nonneg_right hζ (inv_nonneg.mpr (sq_nonneg _))
  have hint_norm : ‖∫ ζ, (φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) / (ζ - z₀) ^ 2
      ∂curveArcLengthMeasure E‖ ≤ M * (512 * D / Metric.infDist z₀ Γ) := by
    have hi_div : Integrable (fun ζ : ℂ ↦
        (φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) / (ζ - z₀) ^ 2) (curveArcLengthMeasure E) := by
      refine hdom.mono' ?_ hpt_ae
      have hm_inv : Measurable (fun ζ : ℂ ↦ ((ζ - z₀) ^ 2)⁻¹) :=
        ((measurable_id.sub measurable_const).pow_const 2).inv
      exact (hφ_int.aestronglyMeasurable.mul hm_inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun ζ ↦ (div_eq_mul_inv _ _).symm)
    calc ‖∫ ζ, (φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) / (ζ - z₀) ^ 2
            ∂curveArcLengthMeasure E‖
        ≤ ∫ ζ, ‖(φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) / (ζ - z₀) ^ 2‖
            ∂curveArcLengthMeasure E := norm_integral_le_integral_norm _
      _ ≤ ∫ ζ, M * ‖ζ - z₀‖⁻¹ ^ 2 ∂curveArcLengthMeasure E :=
          integral_mono_ae hi_div.norm hdom hpt_ae
      _ = M * ∫ ζ, ‖ζ - z₀‖⁻¹ ^ 2 ∂curveArcLengthMeasure E := integral_const_mul _ _
      _ ≤ M * ∫ ζ, ‖ζ - z₀‖⁻¹ ^ 2 ∂curveArcLengthMeasure Γ :=
          mul_le_mul_of_nonneg_left hker_leE hM
      _ ≤ M * (512 * D / Metric.infDist z₀ Γ) :=
          mul_le_mul_of_nonneg_left hker_le hM
  calc (2 * Real.pi)⁻¹ *
        ‖∫ ζ, (φ ζ * unitCurveTangent ρ (ρ.symm ζ).re) / (ζ - z₀) ^ 2
          ∂curveArcLengthMeasure E‖
      ≤ (2 * Real.pi)⁻¹ * (M * (512 * D / Metric.infDist z₀ Γ)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = 256 * D * M / (Real.pi * Metric.infDist z₀ Γ) := by ring

end ContourCauchyAndDerivBounds

/-! ### 4. 1D Hausdorff Area Formula along `ℝ → ρ(ℝ)` -/

section RealCurveAreaFormula

/-- Two-sided derivative norm bounds for `t ↦ ρ (t : ℂ)` under uniform radial bi-Lipschitz
estimates along `ℝ`. -/
theorem norm_deriv_rho_ofReal_bounds {ρ : ℂ → ℂ} {c₁ c₂ : ℝ}
    (hrad : ∀ (t : ℝ) (z : ℂ),
      c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ (t : ℂ)‖ ∧ ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t) (t : ℝ) :
    c₁ ≤ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ∧
      ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ≤ c₂ := by
  let f : ℝ → ℂ := fun u ↦ ρ (u : ℂ)
  have hf : HasDerivAt f (deriv f t) t := (hdiff t).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hnorm_tend : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (f (t + h) - f t)‖) (𝓝[≠] (0 : ℝ))
      (𝓝 ‖deriv f t‖) :=
    continuous_norm.continuousAt.tendsto.comp hslope
  have h_ev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
      c₁ ≤ ‖h⁻¹ • (f (t + h) - f t)‖ ∧ ‖h⁻¹ • (f (t + h) - f t)‖ ≤ c₂ := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
    have habs : 0 < |h| := abs_pos.mpr hh
    have hbi := hrad t ((t + h : ℝ) : ℂ)
    have hnorm_diff : ‖((t + h : ℝ) : ℂ) - (t : ℂ)‖ = |h| := by
      rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_diff] at hbi
    have hval : ‖h⁻¹ • (f (t + h) - f t)‖ = |h|⁻¹ * ‖ρ ((t + h : ℝ) : ℂ) - ρ (t : ℂ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
    rw [hval]
    exact ⟨by calc c₁ = |h|⁻¹ * (c₁ * |h|) := by field_simp [habs.ne']
        _ ≤ |h|⁻¹ * ‖ρ ((t + h : ℝ) : ℂ) - ρ (t : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hbi.1 (inv_nonneg.mpr habs.le),
      by calc |h|⁻¹ * ‖ρ ((t + h : ℝ) : ℂ) - ρ (t : ℂ)‖
          ≤ |h|⁻¹ * (c₂ * |h|) := mul_le_mul_of_nonneg_left hbi.2 (inv_nonneg.mpr habs.le)
        _ = c₂ := by field_simp [habs.ne']⟩
  exact ⟨ge_of_tendsto hnorm_tend (h_ev.mono fun _ h ↦ h.1),
    le_of_tendsto hnorm_tend (h_ev.mono fun _ h ↦ h.2)⟩

private lemma real_ofReal_area_setup {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ}
    (hinj : ∀ t ∈ s, deriv (fun u : ℝ ↦ ρ (u : ℂ)) t ≠ 0) :
    InjOn (fun u : ℝ ↦ ρ (u : ℂ)) s ∧
      (∀ t ∈ s, Function.Injective (fderiv ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)) ∧
      (∀ u : ℝ, (fderiv ℝ (fun t : ℝ ↦ ρ (t : ℂ)) u).normDet =
        ‖deriv (fun t : ℝ ↦ ρ (t : ℂ)) u‖) ∧
      (fun u : ℝ ↦ ρ (u : ℂ)) '' s = ρ '' (Complex.ofReal '' s) := by
  refine ⟨fun t₁ _ t₂ _ ht ↦ Complex.ofReal_injective (ρ.injective ht), fun t ht ↦ ?_,
    fun u ↦ ?_, ?_⟩
  · have hker : LinearMap.ker (fderiv ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t : ℝ →ₗ[ℝ] ℂ) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have h1 : x • fderiv ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t 1 = 0 := by simpa [← map_smul] using hx
      have hfderiv_1 : fderiv ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t 1 =
          deriv (fun u : ℝ ↦ ρ (u : ℂ)) t := rfl
      rw [hfderiv_1] at h1
      exact (smul_eq_zero.mp h1).resolve_right (hinj t ht)
    exact LinearMap.ker_eq_bot.mp hker
  · rw [LinearMap.normDet_eq_norm_apply_one]; rfl
  · ext w
    exact ⟨fun ⟨t, ht, hft⟩ ↦ ⟨(t : ℂ), ⟨t, ht, rfl⟩, hft⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hft⟩ ↦ ⟨t, ht, hft⟩⟩

/-- Measure-pushforward identity for `curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))`:
for any measurable set `s ⊆ ℝ`, pushing forward `‖(ρ ∘ ofReal)'‖ · volume.restrict s` along
`t ↦ ρ (t : ℂ)` yields `curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))`. -/
theorem map_withDensity_norm_deriv_ofReal_eq_curveArcLengthMeasure {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hinj : ∀ t ∈ s, deriv (fun u : ℝ ↦ ρ (u : ℂ)) t ≠ 0) :
    Measure.map (s.domRestrict (fun u : ℝ ↦ ρ (u : ℂ)))
        (Measure.comap (↑)
          (volume.withDensity fun u : ℝ ↦ ENNReal.ofReal ‖deriv (fun t : ℝ ↦ ρ (t : ℂ)) u‖)) =
      curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)) := by
  obtain ⟨hf_inj, hf_df_inj, hnormDet_eq, himg_eq⟩ := real_ofReal_area_setup hinj
  have harea := TauCeti.restrict_map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure
    hs hdiff hf_df_inj hf_inj
  rw [Module.finrank_self, Measure.euclideanHausdorffMeasure_one, himg_eq,
    ← curveArcLengthMeasure_def] at harea
  have hd_eq : (fun u : ℝ ↦ ENNReal.ofReal ‖deriv (fun t : ℝ ↦ ρ (t : ℂ)) u‖) =
      fun x : ℝ ↦ ENNReal.ofReal (fderiv ℝ (fun u : ℝ ↦ ρ (u : ℂ)) x).normDet := by
    ext u
    rw [hnormDet_eq]
  rw [hd_eq]
  exact harea

/-- Integrability equivalence on `E = ρ '' (Complex.ofReal '' s)` under `curveArcLengthMeasure E`:
`g ∈ L¹(σ_E)` iff `t ↦ ‖(ρ ∘ ofReal)'(t)‖ • g (ρ t)` is integrable on `s`. -/
theorem integrable_curveArcLengthMeasure_iff_real {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hinj : ∀ t ∈ s, deriv (fun u : ℝ ↦ ρ (u : ℂ)) t ≠ 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F) :
    Integrable g (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) ↔
      IntegrableOn (fun t : ℝ ↦ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ • g (ρ (t : ℂ))) s volume := by
  obtain ⟨hf_inj, hf_df_inj, hnormDet_eq, himg_eq⟩ := real_ofReal_area_setup hinj
  have hiff := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    hs hdiff hf_df_inj hf_inj g
  rw [Module.finrank_self, Measure.euclideanHausdorffMeasure_one, himg_eq] at hiff
  rw [curveArcLengthMeasure_def]
  change Integrable g ((μH[1] : Measure ℂ).restrict (ρ '' (Complex.ofReal '' s))) ↔ _
  change IntegrableOn g (ρ '' (Complex.ofReal '' s)) μH[1] ↔ _ at hiff
  rw [IntegrableOn] at hiff
  rw [hiff]
  simp_rw [hnormDet_eq]

/-- Exact 1D area integral formula along `ℝ → ρ(ℝ)`:
`∫ ζ, g ζ ∂curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)) =
∫ t in s, ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ • g (ρ (t : ℂ))`. -/
theorem integral_curveArcLengthMeasure_eq_real_setIntegral {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hinj : ∀ t ∈ s, deriv (fun u : ℝ ↦ ρ (u : ℂ)) t ≠ 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F) :
    ∫ ζ, g ζ ∂curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)) =
      ∫ t in s, ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ • g (ρ (t : ℂ)) := by
  obtain ⟨hf_inj, hf_df_inj, hnormDet_eq, himg_eq⟩ := real_ofReal_area_setup hinj
  have hint := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    hs hdiff hf_df_inj hf_inj g
  rw [Module.finrank_self, Measure.euclideanHausdorffMeasure_one, himg_eq,
    ← curveArcLengthMeasure_def] at hint
  change ∫ ζ, g ζ ∂curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)) = _ at hint
  rw [hint]
  congr 1
  ext u
  rw [hnormDet_eq]

/-- Almost-everywhere equivalence between `curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))` and
Lebesgue measure restricted to `s ⊆ ℝ` when `c₁ ≤ ‖(ρ ∘ ofReal)'(t)‖ ≤ c₂` (`0 < c₁`). -/
theorem ae_curveArcLengthMeasure_preimage_iff {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ} {c₁ c₂ : ℝ}
    (hs : MeasurableSet s) (hc₁ : 0 < c₁)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hderiv_bd : ∀ t ∈ s, c₁ ≤ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ∧
      ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ≤ c₂)
    (P : ℂ → Prop) :
    (∀ᵐ ζ ∂curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)), P ζ) ↔
      ∀ᵐ t : ℝ ∂volume.restrict s, P (ρ (t : ℂ)) := by
  let f : ℝ → ℂ := fun u ↦ ρ (u : ℂ)
  have hf_cont : Continuous f := ρ.continuous.comp Complex.continuous_ofReal
  have hf_inj : InjOn f s := fun t₁ _ t₂ _ ht ↦
    Complex.ofReal_injective (ρ.injective ht)
  have hemb := hf_cont.continuousOn.measurableEmbedding hs hf_inj
  have hinj : ∀ t ∈ s, deriv f t ≠ 0 := fun t ht h0 ↦ by
    have h1 := (hderiv_bd t ht).1
    rw [h0, norm_zero] at h1
    linarith
  have hmap := map_withDensity_norm_deriv_ofReal_eq_curveArcLengthMeasure hs hdiff hinj
  rw [← hmap, hemb.ae_map_iff]
  have hc := MeasurableEmbedding.subtype_coe hs
  have hcomap : (∀ᵐ x : s ∂Measure.comap (↑)
      (volume.withDensity fun u : ℝ ↦ ENNReal.ofReal ‖deriv f u‖), P (s.domRestrict f x)) ↔
      ∀ᵐ t : ℝ ∂(volume.restrict s).withDensity
        (fun u : ℝ ↦ ENNReal.ofReal ‖deriv f u‖), P (f t) := by
    have hfun : (fun x : s ↦ P (s.domRestrict f x)) = fun x : s ↦ P (f x.1) := rfl
    rw [hfun, ← hc.ae_map_iff (p := fun t : ℝ ↦ P (f t)),
      map_comap_subtype_coe hs, restrict_withDensity hs]
  rw [hcomap]
  have hdens_pos : ∀ᵐ t : ℝ ∂volume.restrict s,
      ENNReal.ofReal ‖deriv f t‖ ≠ 0 ∧ ENNReal.ofReal ‖deriv f t‖ ≠ ∞ := by
    filter_upwards [ae_restrict_mem hs] with t ht
    refine ⟨?_, ENNReal.ofReal_ne_top⟩
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hc₁.trans_le (hderiv_bd t ht).1
  have hdens_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal ‖deriv f u‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (measurable_deriv f))
  rw [ae_withDensity_iff hdens_meas]
  constructor
  · intro h
    filter_upwards [h, hdens_pos] with t ht hpos
    exact ht hpos.1
  · intro h
    filter_upwards [h] with t ht _
    exact ht

/-- Preimage integrability equivalence for `ζ ↦ φ (ρ.symm ζ).re` on `E = ρ '' (ofReal '' s)`. -/
theorem integrable_comp_curveArcLengthMeasure_iff {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ} {c₁ c₂ : ℝ}
    (hs : MeasurableSet s) (hc₁ : 0 < c₁)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hderiv_bd : ∀ t ∈ s, c₁ ≤ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ∧
      ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ≤ c₂)
    (φ : ℝ → ℂ) :
    Integrable (fun ζ : ℂ ↦ φ (ρ.symm ζ).re) (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) ↔
      IntegrableOn φ s volume := by
  have hinj : ∀ t ∈ s, deriv (fun u : ℝ ↦ ρ (u : ℂ)) t ≠ 0 := fun t ht h0 ↦ by
    have h1 := (hderiv_bd t ht).1
    rw [h0, norm_zero] at h1
    linarith
  rw [integrable_curveArcLengthMeasure_iff_real hs hdiff hinj]
  have hsimp : (fun t : ℝ ↦ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ • φ (ρ.symm (ρ (t : ℂ))).re) =
      fun t : ℝ ↦ (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ) * φ t := by
    ext t
    simp [Complex.real_smul]
  rw [hsimp]
  have hmeas_d : Measurable (fun t : ℝ ↦ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖) :=
    continuous_norm.measurable.comp (measurable_deriv _)
  constructor
  · intro h
    have hsm : AEStronglyMeasurable φ (volume.restrict s) := by
      have h1 : AEStronglyMeasurable
          (fun t : ℝ ↦ (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ)⁻¹ *
            ((‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ) * φ t)) (volume.restrict s) :=
        ((Complex.continuous_ofReal.measurable.comp hmeas_d).inv.aestronglyMeasurable).mul
          h.aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      have hd_ne : (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.mpr (hinj t ht))
      rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    refine (h.norm.const_mul c₁⁻¹).mono' hsm ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg _)]
    calc ‖φ t‖ = c₁⁻¹ * (c₁ * ‖φ t‖) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ * ‖φ t‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hderiv_bd t ht).1 (norm_nonneg _))
            (inv_nonneg.mpr hc₁.le)
  · intro h
    have hsm : AEStronglyMeasurable
        (fun t : ℝ ↦ (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ) * φ t) (volume.restrict s) :=
      (Complex.continuous_ofReal.measurable.comp hmeas_d).aestronglyMeasurable.mul
        h.aestronglyMeasurable
    refine (h.norm.const_mul (max c₂ 0)).mono' hsm ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hderiv_bd t ht).2.trans (le_max_left c₂ 0)) (norm_nonneg _)

/-- Exact `eLpNormEssSup` invariance for `ζ ↦ φ (ρ.symm ζ).re` on `E = ρ '' (ofReal '' s)`. -/
theorem eLpNormEssSup_comp_curveArcLengthMeasure {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ} {c₁ c₂ : ℝ}
    (hs : MeasurableSet s) (hc₁ : 0 < c₁)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hderiv_bd : ∀ t ∈ s, c₁ ≤ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ∧
      ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ≤ c₂)
    (φ : ℝ → ℂ) :
    eLpNormEssSup (fun ζ : ℂ ↦ φ (ρ.symm ζ).re)
        (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) =
      eLpNormEssSup φ (volume.restrict s) := by
  simp_rw [eLpNormEssSup_eq_essSup_eNorm, essSup_eq_sInf]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  have hiff := ae_curveArcLengthMeasure_preimage_iff hs hc₁ hdiff hderiv_bd
    (fun ζ ↦ ‖φ (ρ.symm ζ).re‖ₑ ≤ a)
  simpa only [ae_iff, not_le, Homeomorph.symm_apply_apply, Complex.ofReal_re] using hiff

/-- `MemLp _ ⊤` equivalence for `ζ ↦ φ (ρ.symm ζ).re` on `E = ρ '' (ofReal '' s)`. -/
theorem memLp_top_comp_curveArcLengthMeasure_iff {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ} {c₁ c₂ : ℝ}
    (hs : MeasurableSet s) (hc₁ : 0 < c₁)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hderiv_bd : ∀ t ∈ s, c₁ ≤ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ∧
      ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ≤ c₂)
    (φ : ℝ → ℂ) :
    MemLp (fun ζ : ℂ ↦ φ (ρ.symm ζ).re) ⊤ (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) ↔
      MemLp φ ⊤ (volume.restrict s) := by
  have hmeas_iff :
      AEStronglyMeasurable (fun ζ : ℂ ↦ φ (ρ.symm ζ).re)
        (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) ↔
      AEStronglyMeasurable φ (volume.restrict s) := by
    let g_real : ℂ → ℝ := fun ζ ↦ (ρ.symm ζ).re
    have hg_meas : Measurable g_real :=
      Complex.continuous_re.measurable.comp ρ.symm.continuous.measurable
    constructor
    · intro hm
      let f : ℝ → ℂ := fun u ↦ ρ (u : ℂ)
      have hf_cont : Continuous f := ρ.continuous.comp Complex.continuous_ofReal
      rcases hm with ⟨g', hg'_meas, hg'_ae⟩
      have hg'_ae' := (ae_curveArcLengthMeasure_preimage_iff hs hc₁ hdiff hderiv_bd
        (fun ζ ↦ φ (ρ.symm ζ).re = g' ζ)).mp hg'_ae
      refine ⟨fun t ↦ g' (f t), hg'_meas.comp_measurable hf_cont.measurable, ?_⟩
      filter_upwards [hg'_ae'] with t ht
      simpa [f] using ht
    · intro hm
      rcases hm with ⟨g', hg'_meas, hg'_ae⟩
      refine ⟨fun ζ ↦ g' (g_real ζ), hg'_meas.comp_measurable hg_meas, ?_⟩
      refine (ae_curveArcLengthMeasure_preimage_iff hs hc₁ hdiff hderiv_bd
        (fun ζ ↦ φ (ρ.symm ζ).re = g' (g_real ζ))).mpr ?_
      filter_upwards [hg'_ae] with t ht
      simpa [g_real] using ht
  rw [memLp_iff, memLp_iff]
  by_cases hm1 : AEStronglyMeasurable (fun ζ : ℂ ↦ φ (ρ.symm ζ).re)
      (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)))
  · have hm2 : AEStronglyMeasurable φ (volume.restrict s) := hmeas_iff.mp hm1
    rw [eLpNorm_exponent_top hm1, eLpNorm_exponent_top hm2,
      eLpNormEssSup_comp_curveArcLengthMeasure hs hc₁ hdiff hderiv_bd]
  · have hm2 : ¬ AEStronglyMeasurable φ (volume.restrict s) := fun h ↦ hm1 (hmeas_iff.mpr h)
    rw [eLpNorm_of_not_aestronglyMeasurable hm1, eLpNorm_of_not_aestronglyMeasurable hm2]

/-- Exact `eLpNorm _ ⊤` invariance for `ζ ↦ φ (ρ.symm ζ).re` on `E = ρ '' (ofReal '' s)`. -/
theorem eLpNorm_top_comp_curveArcLengthMeasure {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ} {c₁ c₂ : ℝ}
    (hs : MeasurableSet s) (hc₁ : 0 < c₁)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hderiv_bd : ∀ t ∈ s, c₁ ≤ ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ∧
      ‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ ≤ c₂)
    (φ : ℝ → ℂ) :
    eLpNorm (fun ζ : ℂ ↦ φ (ρ.symm ζ).re) ⊤
        (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) =
      eLpNorm φ ⊤ (volume.restrict s) := by
  have hmeas_iff :
      AEStronglyMeasurable (fun ζ : ℂ ↦ φ (ρ.symm ζ).re)
        (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s))) ↔
      AEStronglyMeasurable φ (volume.restrict s) := by
    let g_real : ℂ → ℝ := fun ζ ↦ (ρ.symm ζ).re
    have hg_meas : Measurable g_real :=
      Complex.continuous_re.measurable.comp ρ.symm.continuous.measurable
    constructor
    · intro hm
      let f : ℝ → ℂ := fun u ↦ ρ (u : ℂ)
      have hf_cont : Continuous f := ρ.continuous.comp Complex.continuous_ofReal
      rcases hm with ⟨g', hg'_meas, hg'_ae⟩
      have hg'_ae' := (ae_curveArcLengthMeasure_preimage_iff hs hc₁ hdiff hderiv_bd
        (fun ζ ↦ φ (ρ.symm ζ).re = g' ζ)).mp hg'_ae
      refine ⟨fun t ↦ g' (f t), hg'_meas.comp_measurable hf_cont.measurable, ?_⟩
      filter_upwards [hg'_ae'] with t ht
      simpa [f] using ht
    · intro hm
      rcases hm with ⟨g', hg'_meas, hg'_ae⟩
      refine ⟨fun ζ ↦ g' (g_real ζ), hg'_meas.comp_measurable hg_meas, ?_⟩
      refine (ae_curveArcLengthMeasure_preimage_iff hs hc₁ hdiff hderiv_bd
        (fun ζ ↦ φ (ρ.symm ζ).re = g' (g_real ζ))).mpr ?_
      filter_upwards [hg'_ae] with t ht
      simpa [g_real] using ht
  by_cases hm1 : AEStronglyMeasurable (fun ζ : ℂ ↦ φ (ρ.symm ζ).re)
      (curveArcLengthMeasure (ρ '' (Complex.ofReal '' s)))
  · have hm2 : AEStronglyMeasurable φ (volume.restrict s) := hmeas_iff.mp hm1
    rw [eLpNorm_exponent_top hm1, eLpNorm_exponent_top hm2]
    exact eLpNormEssSup_comp_curveArcLengthMeasure hs hc₁ hdiff hderiv_bd φ
  · have hm2 : ¬ AEStronglyMeasurable φ (volume.restrict s) := fun h ↦ hm1 (hmeas_iff.mpr h)
    rw [eLpNorm_of_not_aestronglyMeasurable hm1, eLpNorm_of_not_aestronglyMeasurable hm2]

/-- Real-coordinate formula for `contourCauchyIntegral ρ (ρ '' (ofReal '' s)) φ`:
`contourCauchyIntegral ρ (ρ '' (ofReal '' s)) φ w =
(2πi)⁻¹ * ∫ t in s, (φ (ρ t) * deriv (fun u : ℝ ↦ ρ u) t) / (ρ t - w)`. -/
theorem contourCauchyIntegral_eq_real_setIntegral {ρ : ℂ ≃ₜ ℂ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ ρ (u : ℂ)) t)
    (hinj : ∀ t ∈ s, deriv (fun u : ℝ ↦ ρ (u : ℂ)) t ≠ 0)
    (φ : ℂ → ℂ) (w : ℂ) :
    contourCauchyIntegral ρ (ρ '' (Complex.ofReal '' s)) φ w =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in s, (φ (ρ (t : ℂ)) * deriv (fun u : ℝ ↦ ρ (u : ℂ)) t) / (ρ (t : ℂ) - w) := by
  rw [contourCauchyIntegral_apply, offCurveCauchyIntegral_apply,
    integral_curveArcLengthMeasure_eq_real_setIntegral hs hdiff hinj]
  congr 1
  refine setIntegral_congr_fun hs fun t ht ↦ ?_
  have hd_ne : (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (hinj t ht))
  simp only [unitCurveTangent_apply, Complex.real_smul, Homeomorph.symm_apply_apply,
    Complex.ofReal_re]
  calc (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ) *
        (φ (ρ (t : ℂ)) *
          (deriv (fun u : ℝ ↦ ρ (u : ℂ)) t / (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ)) /
          (ρ (t : ℂ) - w))
      = φ (ρ (t : ℂ)) *
          ((deriv (fun u : ℝ ↦ ρ (u : ℂ)) t * (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ)) /
            (‖deriv (fun u : ℝ ↦ ρ (u : ℂ)) t‖ : ℂ)) / (ρ (t : ℂ) - w) := by ring
    _ = (φ (ρ (t : ℂ)) * deriv (fun u : ℝ ↦ ρ (u : ℂ)) t) / (ρ (t : ℂ) - w) := by
        rw [mul_div_cancel_right₀ _ hd_ne]

/-- Real-coordinate formula for `offCurveCauchyIntegral (Complex.ofReal '' s) ψ w`:
`offCurveCauchyIntegral (Complex.ofReal '' s) ψ w = (2πi)⁻¹ * ∫ t in s, ψ t / (t - w)`. -/
theorem offCurveCauchyIntegral_ofReal_eq_real_setIntegral {s : Set ℝ} (hs : MeasurableSet s)
    (ψ : ℂ → ℂ) (w : ℂ) :
    offCurveCauchyIntegral (Complex.ofReal '' s) ψ w =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t in s, ψ (t : ℂ) / ((t : ℂ) - w) := by
  rw [offCurveCauchyIntegral_apply, ← curveArcLengthMeasure_ofReal_image hs,
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integral_map]

end RealCurveAreaFormula

end PaperLib.Complex

