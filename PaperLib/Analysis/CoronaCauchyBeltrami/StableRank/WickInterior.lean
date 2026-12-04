/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickWolff

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Interior $L^\infty$ Bounds for Carleson $\bar\partial$-Solutions

This module establishes the interior $L^\infty$ estimate
`exists_bdd_dbar_solution_of_carleson` for $\bar\partial b = \mu$ on the unit disc $B(0, 1)$
when $\mu$ satisfies the pointwise Carleson-gradient bound $(1 - \|z\|)\|\mu(z)\| \le B_1$ and
the disc Carleson measure bound $\|\mu(z)\|\,dA(z) \le B_2$:

- Polar-coordinate integrability and evaluation of $\int_{B(0, r)} \|u\|^{-1}\,dA(u) = 2\pi r$.
- Poisson-kernel bounds and continuity on `UnitAddCircle`.
- Local Cauchy-transform splitting $b = b_{\mathrm{loc}} + g$, Green–Stokes Poisson
  representation of $g(z_0)$ via `dslope g z₀`, radial limit $r \to 1^-$, and area-term control
  via `carleson_L2_integral`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal Pointwise

namespace Complex.WickInterior

open Complex.WickDbar Complex.WickCarleson Complex.WickWolff

/-- On `ball (0 : ℂ) r`, `u ↦ ‖u‖⁻¹` is integrable with respect to Lebesgue measure. -/
lemma integrableOn_inv_norm_ball (r : ℝ) :
    IntegrableOn (fun u : ℂ ↦ ‖u‖⁻¹) (ball (0 : ℂ) r) := by
  refine ⟨(continuous_norm.measurable.inv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpt : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (ball (0 : ℂ) r).indicator (fun z : ℂ ↦ ‖‖z‖⁻¹‖ₑ) (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p)
      polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hρ_pos : 0 < ρ := hρ
    have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
    by_cases hlt : ρ < r
    · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm]; exact hlt
      have hmem2 : (ρ, θ) ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hρ_pos, hlt⟩, hθ⟩
      simp only [indicator_of_mem hmem1, indicator_of_mem hmem2, smul_eq_mul, hnorm]
      rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hρ_pos.le),
        ← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one]
    · have hnot1 : Complex.polarCoord.symm (ρ, θ) ∉ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm]; exact hlt
      have hnot2 : (ρ, θ) ∉ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hlt h.1.2
      simp only [indicator_of_notMem hnot1, indicator_of_notMem hnot2, smul_zero]
  have hmeas_t : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun hmeas_t hpt,
    lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) ∩ polarCoord.target =
      Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target, inter_eq_left]
    rintro ⟨ρ, θ⟩ ⟨⟨hρ0, _⟩, hθ⟩; exact ⟨hρ0, hθ⟩
  rw [hinter, setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The integral of `‖u‖⁻¹` over `ball (0 : ℂ) r` (`0 < r`) equals `2 * Real.pi * r`. -/
lemma integral_inv_norm_ball {r : ℝ} (hr : 0 < r) :
    ∫ u in ball (0 : ℂ) r, ‖u‖⁻¹ = 2 * Real.pi * r := by
  have h1 : (∫ u in ball (0 : ℂ) r, ‖u‖⁻¹) =
      ∫ u : ℂ, (ball (0 : ℂ) r).indicator (fun z : ℂ ↦ ‖z‖⁻¹) u :=
    (integral_indicator measurableSet_ball).symm
  rw [h1, ← Complex.integral_comp_polarCoord_symm]
  have hpt : EqOn (fun p : ℝ × ℝ ↦
        p.1 • (ball (0 : ℂ) r).indicator (fun z : ℂ ↦ ‖z‖⁻¹) (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ (1 : ℝ)) p)
      polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hρ_pos : 0 < ρ := hρ
    have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
    by_cases hlt : ρ < r
    · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm]; exact hlt
      have hmem2 : (ρ, θ) ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hρ_pos, hlt⟩, hθ⟩
      simp only [indicator_of_mem hmem1, indicator_of_mem hmem2, smul_eq_mul, hnorm,
        mul_inv_cancel₀ hρ_pos.ne']
    · have hnot1 : Complex.polarCoord.symm (ρ, θ) ∉ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm]; exact hlt
      have hnot2 : (ρ, θ) ∉ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hlt h.1.2
      simp only [indicator_of_notMem hnot1, indicator_of_notMem hnot2, smul_zero]
  have hmeas_t : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  rw [setIntegral_congr_fun hmeas_t hpt,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : polarCoord.target ∩ (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target, inter_eq_right]
    rintro ⟨ρ, θ⟩ ⟨⟨hρ0, _⟩, hθ⟩; exact ⟨hρ0, hθ⟩
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.volume_eq_prod, Measure.real_def,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_neg_eq_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- Helper: continuity of `t ↦ (AddCircle.toCircle t : ℂ)` with explicit `ℂ`-valued type. -/
private lemma continuous_toCircle_val :
    Continuous fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ) :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

/-- Helper: for `w ∈ ball 0 1`, the Poisson kernel integrates to `1` on `UnitAddCircle`. -/
private lemma integral_poissonKernel_unitAddCircle {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ t : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle t : ℂ) ∂μT = 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]
  exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

/-- Helper: for `‖w‖ < 1`, `t ↦ poissonKernel 0 w (toCircle t)` is continuous on `UnitAddCircle`. -/
private lemma continuous_poissonKernel_toCircle {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun t : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle t : ℂ) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    hw.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
    continuous_toCircle_val fun t ↦ by
      rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _

/-- Helper: uniform upper and lower bounds on `poissonKernel 0 w ζ` when `δ₀ ≤ 1 - ‖w‖`. -/
private lemma poissonKernel_nonneg_le {w ζ : ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hζ : ‖ζ‖ = 1)
    (hw : δ₀ ≤ 1 - ‖w‖) :
    0 ≤ poissonKernel 0 w ζ ∧ poissonKernel 0 w ζ ≤ 2 / δ₀ := by
  have hw_lt : ‖w‖ < 1 := by linarith
  refine ⟨TauCeti.poissonKernel_nonneg (by simp [hζ, hw_lt.le]), ?_⟩
  rw [poissonKernel_def]
  simp only [sub_zero, hζ, one_pow]
  have hsub : 1 - ‖w‖ ≤ ‖ζ - w‖ := by have := norm_sub_norm_le ζ w; linarith
  have hpos1 : 0 < 1 - ‖w‖ := by linarith
  have hnum : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
  calc (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2
      ≤ (2 * (1 - ‖w‖)) / (1 - ‖w‖) ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hpos1) (by nlinarith)
    _ = 2 / (1 - ‖w‖) := by field_simp [hpos1.ne']
    _ ≤ 2 / δ₀ := div_le_div_of_nonneg_left (by norm_num) hδ₀ hw

/-- Helper: `conjWirtingerDeriv` of a real-rescaled map `w ↦ F (r * w)`. -/
private lemma conjWirtingerDeriv_comp_real_mul {F : ℂ → ℂ} {r : ℝ} {w : ℂ}
    (hF : DifferentiableAt ℝ F ((r : ℂ) * w)) :
    TauCeti.conjWirtingerDeriv (fun u : ℂ ↦ F ((r : ℂ) * u)) w 1 =
      (r : ℂ) * TauCeti.conjWirtingerDeriv F ((r : ℂ) * w) 1 := by
  let L : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ
  have hL_apply : ∀ u : ℂ, L u = (r : ℂ) * u := fun u ↦ by
    simp [L, Complex.real_smul]
  have hcomp : (fun u : ℂ ↦ F ((r : ℂ) * u)) = F ∘ L := by
    ext u; simp [hL_apply]
  have hfd : HasFDerivAt (fun u : ℂ ↦ F ((r : ℂ) * u)) ((fderiv ℝ F ((r : ℂ) * w)).comp L) w := by
    rw [hcomp]
    have hF' : HasFDerivAt F (fderiv ℝ F ((r : ℂ) * w)) (L w) := by
      rw [hL_apply]; exact hF.hasFDerivAt
    exact hF'.comp w L.hasFDerivAt
  have hfdeq : fderiv ℝ (fun u : ℂ ↦ F ((r : ℂ) * u)) w = (fderiv ℝ F ((r : ℂ) * w)).comp L :=
    hfd.fderiv
  have h1 : fderiv ℝ F ((r : ℂ) * w) (L 1) = (r : ℂ) * fderiv ℝ F ((r : ℂ) * w) 1 := by
    rw [show L 1 = r • (1 : ℂ) by simp [L], map_smul, Complex.real_smul]
  have hI : fderiv ℝ F ((r : ℂ) * w) (L Complex.I) =
      (r : ℂ) * fderiv ℝ F ((r : ℂ) * w) Complex.I := by
    rw [show L Complex.I = r • Complex.I by simp [L], map_smul, Complex.real_smul]
  simp only [TauCeti.conjWirtingerDeriv_apply, hfdeq, ContinuousLinearMap.comp_apply,
    smul_eq_mul, mul_one, h1, hI]
  ring

/-- Helper (Step 4): Green–Stokes Poisson representation of `g z₀` on `ball 0 r`
(`‖z₀‖ < r < 1`). -/
private lemma poisson_green_rep_radius {g μ : ℂ → ℂ} {z₀ : ℂ} {δ₀ r : ℝ} {χ : ContDiffBump z₀}
    (hδ₀_pos : 0 < δ₀) (hr_pos : 0 < r) (hz0_lt_r : ‖z₀‖ < r) (hr_lt_one : r < 1)
    (hg_c1 : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1))
    (hg_dbar : ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.conjWirtingerDeriv g w 1 = (1 - (χ w : ℂ)) * μ w)
    (hdslope_holo : DifferentiableOn ℂ (dslope g z₀) (ball z₀ (δ₀ / 2)))
    (hdslope_c1 : ContDiffOn ℝ 1 (dslope g z₀) (ball (0 : ℂ) 1)) :
    g z₀ = (∫ t : UnitAddCircle,
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
          g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT) -
      (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) r \ ball z₀ (δ₀ / 2),
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z))) := by
  have hzr_ball : z₀ / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_lt_one hr_pos]
    exact hz0_lt_r
  let R_r : ℝ := if z₀ = 0 then (r + 1) / 2 else min ((r + 1) / 2) ((r + r ^ 2 / ‖z₀‖) / 2)
  have hRr_gt : r < R_r := by
    dsimp only [R_r]
    split_ifs with h0
    · linarith
    · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr h0
      have hlt : r < r ^ 2 / ‖z₀‖ := by rw [lt_div_iff₀ hpos]; nlinarith
      exact lt_min (by linarith) (by linarith)
  have hRr_le : R_r ≤ 1 := by
    dsimp only [R_r]
    split_ifs
    · linarith
    · exact (min_le_left _ _).trans (by linarith)
  have hden_ne : ∀ z ∈ ball (0 : ℂ) R_r, (r : ℂ) ^ 2 - conj z₀ * z ≠ 0 := by
    intro z hz h0
    have heq : conj z₀ * z = (r : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖z₀‖ * ‖z‖ = r ^ 2 := by
      have := congrArg norm heq
      simpa [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le] using this
    dsimp only [R_r] at hz
    split_ifs at hz with h0'
    · simp [h0'] at hnorm; nlinarith
    · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr h0'
      have hz_lt : ‖z‖ < r ^ 2 / ‖z₀‖ := by
        have := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
        have hlt : r < r ^ 2 / ‖z₀‖ := by rw [lt_div_iff₀ hpos]; nlinarith
        linarith
      have : ‖z₀‖ * ‖z‖ < r ^ 2 := by
        calc ‖z₀‖ * ‖z‖ < ‖z₀‖ * (r ^ 2 / ‖z₀‖) := mul_lt_mul_of_pos_left hz_lt hpos
          _ = r ^ 2 := mul_div_cancel₀ _ hpos.ne'
      linarith
  let F_r : ℂ → ℂ := fun z ↦
    dslope g z₀ z * (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2 - conj z₀ * z))
  let G_r : ℂ → ℂ := fun w ↦ (r : ℂ) * F_r ((r : ℂ) * w)
  have hFr_c1 : ContDiffOn ℝ 1 F_r (ball (0 : ℂ) R_r) := by
    have hrat_h : DifferentiableOn ℂ
        (fun z : ℂ ↦ (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2 - conj z₀ * z)))
        (ball (0 : ℂ) R_r) :=
      (differentiableOn_const _).div
        ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
        hden_ne
    exact (hdslope_c1.mono (ball_subset_ball hRr_le)).mul
      ((hrat_h.contDiffOn isOpen_ball).restrict_scalars ℝ)
  have hGr_c1 : ContDiffOn ℝ 1 G_r (ball (0 : ℂ) (R_r / r)) := by
    have hmaps : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (ball (0 : ℂ) (R_r / r)) (ball (0 : ℂ) R_r) := by
      intro w hw
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have := (lt_div_iff₀ hr_pos).mp (mem_ball_zero_iff.mp hw)
      linarith
    exact contDiffOn_const.mul (hFr_c1.comp (contDiffOn_const.mul contDiffOn_id) hmaps)
  have hgreen := green_ball_conjWirtinger ((one_lt_div hr_pos).mpr hRr_gt) hGr_c1
  let h_r : ℂ → ℂ := fun ζ ↦
    (poissonKernel 0 (z₀ / (r : ℂ)) ζ : ℝ) • (g ((r : ℂ) * ζ) - g z₀)
  have hbd_pt : ∀ θ : ℝ, deriv (circleMap 0 1) θ * G_r (circleMap 0 1 θ) =
      Complex.I * h_r (circleMap 0 1 θ) := by
    intro θ
    set ζ : ℂ := circleMap 0 1 θ
    have hζ1 : ‖ζ‖ = 1 := by simp [ζ]
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ1]; exact one_ne_zero)
    have hrζ_ne : (r : ℂ) * ζ - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := congrArg norm h
      simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ1] at this
      linarith
    have hζc : ζ * conj ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]; norm_num
    have hden_fac : (r : ℂ) ^ 2 - conj z₀ * ((r : ℂ) * ζ) =
        (r : ℂ) * ζ * conj ((r : ℂ) * ζ - z₀) := by
      simp only [map_sub, map_mul, Complex.conj_ofReal]
      linear_combination -(r : ℂ) ^ 2 * hζc
    have hpk_eq : ((poissonKernel 0 (z₀ / (r : ℂ)) ζ : ℝ) : ℂ) =
        (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) /
          (((r : ℂ) * ζ - z₀) * conj ((r : ℂ) * ζ - z₀)) := by
      have hpk_real : poissonKernel 0 (z₀ / (r : ℂ)) ζ =
          (r ^ 2 - ‖z₀‖ ^ 2) / ‖(r : ℂ) * ζ - z₀‖ ^ 2 := by
        rw [poissonKernel_def]
        simp only [sub_zero, hζ1, one_pow, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        have hsub_norm : ‖ζ - z₀ / (r : ℂ)‖ = ‖(r : ℂ) * ζ - z₀‖ / r := by
          have h1 : (r : ℂ) * (ζ - z₀ / (r : ℂ)) = (r : ℂ) * ζ - z₀ := by
            field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
          have h2 := congrArg norm h1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h2
          rw [eq_div_iff hr_pos.ne']; linarith
        rw [hsub_norm, div_pow, div_pow]
        have hnz : ‖(r : ℂ) * ζ - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hrζ_ne
        field_simp [hr_pos.ne', hnz]
      rw [hpk_real, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hconj_ne : conj ((r : ℂ) * ζ - z₀) ≠ 0 :=
      (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hrζ_ne
    rw [deriv_circleMap]
    change (ζ * Complex.I) * ((r : ℂ) * (dslope g z₀ ((r : ℂ) * ζ) *
      (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2 - conj z₀ * ((r : ℂ) * ζ))))) =
      Complex.I * (((poissonKernel 0 (z₀ / (r : ℂ)) ζ : ℝ) : ℂ) * (g ((r : ℂ) * ζ) - g z₀))
    rw [dslope_of_ne _ (sub_ne_zero.mp hrζ_ne), slope_def_field, hden_fac, hpk_eq]
    field_simp [hr_c_ne, hζ_ne, hrζ_ne, hconj_ne]
  have hbd_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 1) θ * G_r (circleMap 0 1 θ)) =
      (2 * Real.pi * Complex.I) *
        ((∫ t : UnitAddCircle,
            (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
              g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT) - g z₀) := by
    rw [intervalIntegral.integral_congr fun θ _ ↦ hbd_pt θ, intervalIntegral.integral_const_mul]
    have havg := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) h_r 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at havg
    rw [Real.circleAverage_def, Complex.real_smul] at havg
    have hcirc : (∫ θ in (0 : ℝ)..(2 * Real.pi), h_r (circleMap 0 1 θ)) =
        ((2 * Real.pi : ℝ) : ℂ) * ∫ t : UnitAddCircle, h_r (AddCircle.toCircle t : ℂ) ∂μT := by
      rw [havg]
      push_cast; field_simp [Real.pi_ne_zero]
    rw [hcirc]
    have hP_c : Continuous fun t : UnitAddCircle ↦
        poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) :=
      continuous_poissonKernel_toCircle (mem_ball_zero_iff.mp hzr_ball)
    have hg_c : Continuous fun t : UnitAddCircle ↦ g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      hg_c1.continuousOn.comp_continuous (continuous_const.mul continuous_toCircle_val) fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Circle.norm_coe, mul_one]
        exact hr_lt_one
    have hint1 : Integrable (fun t : UnitAddCircle ↦
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
          g ((r : ℂ) * (AddCircle.toCircle t : ℂ))) μT :=
      (hP_c.smul hg_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun t : UnitAddCircle ↦
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) • g z₀) μT :=
      (hP_c.smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (∫ t : UnitAddCircle, h_r (AddCircle.toCircle t : ℂ) ∂μT) =
        (∫ t : UnitAddCircle,
            (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
              g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT) - g z₀ := by
      have hsub : (fun t : UnitAddCircle ↦ h_r (AddCircle.toCircle t : ℂ)) =
          fun t ↦ (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
            g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) • g z₀ := by
        ext t; simp [h_r, smul_sub]
      rw [hsub, integral_sub hint1 hint2, integral_smul_const,
        integral_poissonKernel_unitAddCircle hzr_ball, one_smul]
    rw [hsplit]; push_cast; ring
  have harea_eq : (∫ w in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv G_r w 1) =
      ∫ z in ball (0 : ℂ) r \ ball z₀ (δ₀ / 2),
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z))) := by
    have hGr_dbar : EqOn (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv G_r w 1)
        (fun w : ℂ ↦ (r : ℂ) ^ 2 * TauCeti.conjWirtingerDeriv F_r ((r : ℂ) * w) 1)
        (ball (0 : ℂ) 1) := by
      intro w hw
      have hrw : (r : ℂ) * w ∈ ball (0 : ℂ) R_r := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have := mem_ball_zero_iff.mp hw; nlinarith
      have hFr_d : DifferentiableAt ℝ F_r ((r : ℂ) * w) :=
        ((hFr_c1 _ hrw).contDiffAt (isOpen_ball.mem_nhds hrw)).differentiableAt one_ne_zero
      change TauCeti.conjWirtingerDeriv (fun u ↦ (r : ℂ) * F_r ((r : ℂ) * u)) w 1 = _
      rw [show (fun u : ℂ ↦ (r : ℂ) * F_r ((r : ℂ) * u)) =
          (r : ℂ) • (fun u : ℂ ↦ F_r ((r : ℂ) * u)) from rfl,
        TauCeti.conjWirtingerDeriv_const_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        conjWirtingerDeriv_comp_real_mul hFr_d]
      ring
    rw [setIntegral_congr_fun measurableSet_ball hGr_dbar, integral_const_mul]
    have hsmul_ball : r • ball (0 : ℂ) 1 = ball (0 : ℂ) r := by
      ext z
      simp only [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      rw [inv_mul_lt_iff₀ hr_pos, mul_one]
    have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv F_r z 1) (ball (0 : ℂ) 1) hr_pos
    simp only [Complex.finrank_real_complex, Complex.real_smul, hsmul_ball] at hscale
    rw [hscale, ← mul_assoc,
      show (r : ℂ) ^ 2 * ((r ^ 2)⁻¹ : ℝ) = 1 by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne'], one_mul]
    have hFr_dbar_pt : EqOn (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv F_r z 1)
        ((ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)).indicator fun z : ℂ ↦
          (1 - (χ z : ℂ)) * μ z *
            (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
              ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) (ball (0 : ℂ) r) := by
      intro z hz
      have hzRr : z ∈ ball (0 : ℂ) R_r := ball_subset_ball hRr_gt.le hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr_lt_one.le hz
      by_cases hloc : z ∈ ball z₀ (δ₀ / 2)
      · have hnot : z ∉ ball (0 : ℂ) r \ ball z₀ (δ₀ / 2) := fun h ↦ h.2 hloc
        rw [indicator_of_notMem hnot]
        have hrat_h : DifferentiableAt ℂ
            (fun u : ℂ ↦ (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2 - conj z₀ * u))) z :=
          (differentiableAt_const _).div
            ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
            (hden_ne z hzRr)
        have hFr_h : DifferentiableAt ℂ F_r z :=
          (hdslope_holo.differentiableAt (isOpen_ball.mem_nhds hloc)).mul hrat_h
        exact congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hFr_h.conjWirtingerDeriv_eq_zero
      · have hmem : z ∈ ball (0 : ℂ) r \ ball z₀ (δ₀ / 2) := ⟨hz, hloc⟩
        rw [indicator_of_mem hmem]
        have hne : z ≠ z₀ := fun heq ↦ hloc (heq ▸ mem_ball_self (by linarith))
        let K_r : ℂ → ℂ := fun u ↦
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((u - z₀) * ((r : ℂ) ^ 2 - conj z₀ * u)))
        have hev : F_r =ᶠ[𝓝 z] fun u ↦ (g u - g z₀) * K_r u := by
          filter_upwards [isOpen_ne.mem_nhds hne] with u hu
          simp only [F_r, K_r, dslope_of_ne _ hu, slope_def_field, div_eq_mul_inv, mul_inv]
          ring
        have hKr_h : DifferentiableAt ℂ K_r z :=
          (differentiableAt_const _).div
            ((differentiableAt_id.sub (differentiableAt_const _)).mul
              ((differentiableAt_const _).sub
                ((differentiableAt_const _).mul differentiableAt_id)))
            (mul_ne_zero (sub_ne_zero.mpr hne) (hden_ne z hzRr))
        have hgs_d : DifferentiableAt ℝ (fun u : ℂ ↦ g u - g z₀) z :=
          (((hg_c1 z hz1).contDiffAt (isOpen_ball.mem_nhds hz1)).differentiableAt
            one_ne_zero).sub (differentiableAt_const _)
        have hgs_dbar : TauCeti.conjWirtingerDeriv (fun u : ℂ ↦ g u - g z₀) z 1 =
            TauCeti.conjWirtingerDeriv g z 1 := by
          have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
            (TauCeti.conjWirtingerDeriv_sub
              (((hg_c1 z hz1).contDiffAt (isOpen_ball.mem_nhds hz1)).differentiableAt one_ne_zero)
              (differentiableAt_const (c := g z₀)))
          change TauCeti.conjWirtingerDeriv (g - fun _ ↦ g z₀) z 1 = _
          simpa using h1
        have hfd_eq : fderiv ℝ F_r z = fderiv ℝ (fun u ↦ (g u - g z₀) * K_r u) z :=
          hev.fderiv_eq
        have hcw_eq : TauCeti.conjWirtingerDeriv F_r z 1 =
            TauCeti.conjWirtingerDeriv (fun u ↦ (g u - g z₀) * K_r u) z 1 := by
          simp only [TauCeti.conjWirtingerDeriv_apply, hfd_eq]
        dsimp only
        rw [hcw_eq, congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
            (TauCeti.conjWirtingerDeriv_fun_mul hgs_d (hKr_h.restrictScalars ℝ)),
          add_apply, smul_apply, smul_apply,
          congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hKr_h.conjWirtingerDeriv_eq_zero,
          zero_apply, smul_zero, zero_add, hgs_dbar, hg_dbar z hz1,
          smul_eq_mul, mul_comm (K_r z)]
    rw [setIntegral_congr_fun measurableSet_ball hFr_dbar_pt,
      setIntegral_indicator (measurableSet_ball.diff measurableSet_ball),
      inter_eq_right.mpr sdiff_subset]
  rw [hbd_eq, harea_eq] at hgreen
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hdiv := congrArg (fun w : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * w) hgreen
  simp only [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul] at hdiv
  have hcoeff : (2 * Real.pi * Complex.I : ℂ)⁻¹ * 2 * Complex.I = (Real.pi : ℂ)⁻¹ := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  rw [hcoeff] at hdiv
  linear_combination -hdiv

/-- Helper (Step 5a): radial limit and bound for the boundary Poisson integral of
`g = b - b_loc`. -/
private lemma poisson_boundary_tendsto {b b_loc : ℂ → ℂ} {φ : Lp ℂ 2 μT} {z₀ : ℂ} {M₀ B₁ : ℝ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hb_c1 : ContDiffOn ℝ 1 b (ball (0 : ℂ) 1)) (hb_loc_c1 : ContDiff ℝ 1 b_loc)
    (hφ_bd : ∀ᵐ t ∂μT, ‖φ t‖ ≤ M₀) (hb_loc_bdry : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖b_loc ζ‖ ≤ B₁)
    (hb_rad : Tendsto (fun r : ℝ ↦ eLpNorm
      (fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦
      ∫ t : UnitAddCircle,
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
          (b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
            b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ))) ∂μT)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ t : UnitAddCircle,
        (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) •
          (φ t - b_loc (AddCircle.toCircle t : ℂ)) ∂μT)) ∧
    ‖∫ t : UnitAddCircle,
        (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) •
          (φ t - b_loc (AddCircle.toCircle t : ℂ)) ∂μT‖ ≤ M₀ + B₁ := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set δ₀ : ℝ := (1 - ‖z₀‖) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  set rStar : ℝ := max ((1 + ‖z₀‖) / 2) (1 / 2)
  have hrStar_lt : rStar < 1 := max_lt (by linarith) (by norm_num)
  let g : ℂ → ℂ := fun w ↦ b w - b_loc w
  have hg_c1 : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1) := hb_c1.sub hb_loc_c1.contDiffOn
  let ψ_g : UnitAddCircle → ℂ := fun t ↦ φ t - b_loc (AddCircle.toCircle t : ℂ)
  have hψ_g_bd : ∀ᵐ t ∂μT, ‖ψ_g t‖ ≤ M₀ + B₁ := by
    filter_upwards [hφ_bd] with t ht
    refine (norm_sub_le _ _).trans (add_le_add ht ?_)
    exact hb_loc_bdry (AddCircle.toCircle t : ℂ) (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
  have hP0_bd : ∀ t : UnitAddCircle,
      0 ≤ poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) ∧
      poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) ≤ 2 / δ₀ := fun t ↦
    poissonKernel_nonneg_le hδ₀_pos (Circle.norm_coe _) (by dsimp only [δ₀]; linarith)
  have hP_unif_bd : ∀ r ∈ Ioo rStar 1, ∀ t : UnitAddCircle,
      0 ≤ poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) ∧
      poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) ≤ 2 / δ₀ := by
    intro r hr t
    have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < 1 / 2)
      ((le_max_right _ _).trans_lt hr.1)
    have hr_half : (1 + ‖z₀‖) / 2 < r := (le_max_left _ _).trans_lt hr.1
    have hnorm_zr : ‖z₀ / (r : ℂ)‖ < 1 - δ₀ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_iff₀ hr_pos]
      dsimp only [δ₀]; nlinarith [norm_nonneg z₀]
    exact poissonKernel_nonneg_le hδ₀_pos (Circle.norm_coe _) (by linarith)
  have hP0_c : Continuous fun t : UnitAddCircle ↦ poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) :=
    continuous_poissonKernel_toCircle hz₀_lt
  have hψ_m : AEStronglyMeasurable ψ_g μT :=
    (Lp.aestronglyMeasurable φ).sub
      (hb_loc_c1.continuous.comp continuous_toCircle_val).aestronglyMeasurable
  have h4 : (4 : ℝ) / δ₀ = 2 / δ₀ + 2 / δ₀ := by ring
  have h2_pos : (0 : ℝ) < 2 / δ₀ := by positivity
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    have hA_lim : Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
        |poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
          poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| * ‖ψ_g t‖ ∂μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : UnitAddCircle, (0 : ℝ) ∂μT := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ (4 / δ₀) * (M₀ + B₁)) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsLT hrStar_lt] with r hr
        have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < 1 / 2)
          ((le_max_right _ _).trans_lt hr.1)
        have hzr : ‖z₀ / (r : ℂ)‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
          have : (1 + ‖z₀‖) / 2 < r := (le_max_left _ _).trans_lt hr.1; linarith
        exact ((continuous_poissonKernel_toCircle hzr).sub hP0_c).abs.aestronglyMeasurable.mul
          hψ_m.norm
      · filter_upwards [Ioo_mem_nhdsLT hrStar_lt] with r hr
        filter_upwards [hψ_g_bd] with t ht
        have hPr_bd := hP_unif_bd r hr t
        have h0_bd := hP0_bd t
        have habs : |poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
            poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| ≤ 4 / δ₀ := by
          rw [abs_le]; constructor <;> linarith [hPr_bd.1, hPr_bd.2, h0_bd.1, h0_bd.2, h4, h2_pos]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact mul_le_mul habs ht (norm_nonneg _) (by positivity)
      · refine .of_forall fun t ↦ ?_
        set ζ : ℂ := (AddCircle.toCircle t : ℂ)
        have hζ1 : ‖ζ‖ = 1 := Circle.norm_coe _
        have hζz0 : ζ - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hζ1; linarith
        have hzr_lim : Tendsto (fun r : ℝ ↦ z₀ / (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
          have hr_c : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
            simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
          have hdiv : Tendsto (fun r : ℝ ↦ z₀ * ((r : ℂ))⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 (z₀ * (1 : ℂ)⁻¹)) :=
            tendsto_const_nhds.mul (hr_c.inv₀ one_ne_zero)
          simpa [div_eq_mul_inv] using hdiv
        have hpk_lim : Tendsto (fun r : ℝ ↦ poissonKernel 0 (z₀ / (r : ℂ)) ζ)
            (𝓝[<] (1 : ℝ)) (𝓝 (poissonKernel 0 z₀ ζ)) := by
          simp only [poissonKernel_def, sub_zero]
          exact (tendsto_const_nhds.sub (hzr_lim.norm.pow 2)).div
            ((tendsto_const_nhds.sub hzr_lim).norm.pow 2)
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hζz0))
        simpa using
          ((hpk_lim.sub (tendsto_const_nhds (x := poissonKernel 0 z₀ ζ))).abs).mul_const ‖ψ_g t‖
    have hB1_lim : Tendsto (fun r : ℝ ↦
        ∫ t : UnitAddCircle, ‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖ ∂μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have htoReal : Tendsto (fun r : ℝ ↦
          (eLpNorm (fun t : UnitAddCircle ↦
            b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT).toReal)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hb_rad
      refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ htoReal
      filter_upwards [Ioo_mem_nhdsLT hrStar_lt,
          hb_rad.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))] with r hr hfin
      have hb_m : AEStronglyMeasurable
          (fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) μT := by
        have hrc : Continuous fun t : UnitAddCircle ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ) :=
          continuous_const.mul continuous_toCircle_val
        refine (hb_c1.continuousOn.comp_continuous hrc fun t ↦ ?_).aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable φ)
        have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < 1 / 2)
          ((le_max_right _ _).trans_lt hr.1)
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Circle.norm_coe, mul_one]
        exact hr.2
      rw [integral_norm_eq_lintegral_eNorm hb_m, ← eLpNorm_one_eq_lintegral_eNorm hb_m]
      refine ENNReal.toReal_mono hfin.ne ?_
      calc eLpNorm (fun t : UnitAddCircle ↦
              b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 1 μT
          ≤ eLpNorm (fun t : UnitAddCircle ↦
              b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT *
              μT Set.univ ^ (1 / (1 : ℝ) - 1 / 2) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hb_m
        _ = eLpNorm (fun t : UnitAddCircle ↦
              b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT := by simp [measure_univ]
    obtain ⟨Mloc, hMloc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hb_loc_c1.continuous.continuousOn
    have hB2_lim : Tendsto (fun r : ℝ ↦
        ∫ t : UnitAddCircle,
          ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
            b_loc (AddCircle.toCircle t : ℂ)‖ ∂μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : UnitAddCircle, (0 : ℝ) ∂μT := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ 2 * max Mloc 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        exact ((hb_loc_c1.continuous.comp (continuous_const.mul continuous_toCircle_val)).sub
          (hb_loc_c1.continuous.comp continuous_toCircle_val)).norm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine .of_forall fun t ↦ ?_
        have hrt : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            Circle.norm_coe, mul_one]; exact hr.2.le
        have h1t : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, Circle.norm_coe]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have h1 := (hMloc _ hrt).trans (le_max_left Mloc 0)
        have h2 := (hMloc _ h1t).trans (le_max_left Mloc 0)
        exact (norm_sub_le _ _).trans (by linarith)
      · refine .of_forall fun t ↦ ?_
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ))
            (𝓝[<] (1 : ℝ)) (𝓝 (AddCircle.toCircle t : ℂ)) := by
          simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul_const (AddCircle.toCircle t : ℂ)
        simpa using
          (((hb_loc_c1.continuous.tendsto _).comp h1).sub
            (tendsto_const_nhds (x := b_loc (AddCircle.toCircle t : ℂ)))).norm
    have hsum_lim : Tendsto (fun r : ℝ ↦
        (∫ t : UnitAddCircle,
          |poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
            poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| * ‖ψ_g t‖ ∂μT) +
        (2 / δ₀) * ((∫ t : UnitAddCircle,
            ‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖ ∂μT) +
          (∫ t : UnitAddCircle,
            ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              b_loc (AddCircle.toCircle t : ℂ)‖ ∂μT)))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hA_lim.add (tendsto_const_nhds.mul (hB1_lim.add hB2_lim))
    filter_upwards [Ioo_mem_nhdsLT hrStar_lt, hsum_lim.eventually (gt_mem_nhds hη),
      hb_rad.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))] with r hr hsmall hfin
    rw [dist_eq_norm]
    have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < 1 / 2)
      ((le_max_right _ _).trans_lt hr.1)
    have hzr : ‖z₀ / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
      have : (1 + ‖z₀‖) / 2 < r := (le_max_left _ _).trans_lt hr.1; linarith
    have hPr_c := continuous_poissonKernel_toCircle hzr
    have hrc : Continuous fun t : UnitAddCircle ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ) :=
      continuous_const.mul continuous_toCircle_val
    have hg_c : Continuous fun t : UnitAddCircle ↦ g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      hg_c1.continuousOn.comp_continuous hrc fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Circle.norm_coe, mul_one]; exact hr.2
    have hint_g : Integrable (fun t : UnitAddCircle ↦
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
          g ((r : ℂ) * (AddCircle.toCircle t : ℂ))) μT :=
      (hPr_c.smul hg_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_ψ : Integrable (fun t : UnitAddCircle ↦
        (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) • ψ_g t) μT :=
      Integrable.mono' (integrable_const ((2 / δ₀) * (M₀ + B₁)))
        (hP0_c.aestronglyMeasurable.smul hψ_m)
        (by
          filter_upwards [hψ_g_bd] with t ht
          have h0_bd := hP0_bd t
          rw [norm_smul, Real.norm_of_nonneg h0_bd.1]
          exact mul_le_mul h0_bd.2 ht (norm_nonneg _) (by positivity))
    have hint_A : Integrable (fun t : UnitAddCircle ↦
        |poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
          poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| * ‖ψ_g t‖) μT :=
      Integrable.mono' (integrable_const ((4 / δ₀) * (M₀ + B₁)))
        ((hPr_c.sub hP0_c).abs.aestronglyMeasurable.mul hψ_m.norm)
        (by
          filter_upwards [hψ_g_bd] with t ht
          have hPr_bd := hP_unif_bd r hr t
          have h0_bd := hP0_bd t
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
          exact mul_le_mul
            (abs_le.mpr ⟨by linarith [hPr_bd.1, hPr_bd.2, h0_bd.1, h0_bd.2, h4, h2_pos],
              by linarith [hPr_bd.1, hPr_bd.2, h0_bd.1, h0_bd.2, h4, h2_pos]⟩)
            ht (norm_nonneg _) (by positivity))
    have hint_B1 : Integrable (fun t : UnitAddCircle ↦
        ‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖) μT := by
      have hmem2 : MemLp (fun t : UnitAddCircle ↦
          b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT := hfin
      exact (hmem2.integrable one_le_two).norm
    have hint_B2 : Integrable (fun t : UnitAddCircle ↦
        ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          b_loc (AddCircle.toCircle t : ℂ)‖) μT :=
      ((hb_loc_c1.continuous.comp hrc).sub
        (hb_loc_c1.continuous.comp continuous_toCircle_val)).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_B : Integrable (fun t : UnitAddCircle ↦
        (2 / δ₀) * (‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖ +
          ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
            b_loc (AddCircle.toCircle t : ℂ)‖)) μT :=
      (hint_B1.add hint_B2).const_mul (2 / δ₀)
    have hsplit_maj :
        (∫ t : UnitAddCircle,
          (|poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
              poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| * ‖ψ_g t‖ +
            (2 / δ₀) * (‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖ +
              ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
                b_loc (AddCircle.toCircle t : ℂ)‖)) ∂μT) =
        (∫ t : UnitAddCircle,
          |poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
            poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| * ‖ψ_g t‖ ∂μT) +
        (2 / δ₀) * ((∫ t : UnitAddCircle,
            ‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖ ∂μT) +
          (∫ t : UnitAddCircle,
            ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              b_loc (AddCircle.toCircle t : ℂ)‖ ∂μT)) := by
      rw [integral_add hint_A hint_B, integral_const_mul, integral_add hint_B1 hint_B2]
    rw [← integral_sub hint_g hint_ψ]
    have hmaj : ‖∫ t : UnitAddCircle,
        ((poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
          g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
        (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) • ψ_g t) ∂μT‖ ≤
      ∫ t : UnitAddCircle,
        (|poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
            poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)| * ‖ψ_g t‖ +
          (2 / δ₀) * (‖b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t‖ +
            ‖b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              b_loc (AddCircle.toCircle t : ℂ)‖)) ∂μT := by
      refine norm_integral_le_of_norm_le (hint_A.add hint_B) (.of_forall fun t ↦ ?_)
      have hPr_bd := hP_unif_bd r hr t
      have hdecomp : (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
            g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) • ψ_g t =
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) -
            poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ)) • ψ_g t +
        (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
          ((b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) -
            (b_loc ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              b_loc (AddCircle.toCircle t : ℂ))) := by
        simp only [g, ψ_g, sub_smul, smul_sub]; abel
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_of_nonneg hPr_bd.1]
        exact mul_le_mul hPr_bd.2 (norm_sub_le _ _) (norm_nonneg _) (by positivity)
    exact (hmaj.trans_eq hsplit_maj).trans_lt hsmall
  · have hP0_int : Integrable (fun t : UnitAddCircle ↦
        poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) * (M₀ + B₁)) μT :=
      (hP0_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ‖∫ t : UnitAddCircle,
            (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) • ψ_g t ∂μT‖
        ≤ ∫ t : UnitAddCircle,
            poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) * (M₀ + B₁) ∂μT := by
          refine norm_integral_le_of_norm_le hP0_int ?_
          filter_upwards [hψ_g_bd] with t ht
          have hnn := (hP0_bd t).1
          rw [norm_smul, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left ht hnn
      _ = (∫ t : UnitAddCircle, poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) ∂μT) * (M₀ + B₁) :=
          integral_mul_const _ _
      _ = M₀ + B₁ := by rw [integral_poissonKernel_unitAddCircle hz₀, one_mul]

/-- Helper (Step 5b): dominated convergence for the Green–Stokes area integral as `r → 1⁻`. -/
private lemma area_integral_tendsto {μ : ℂ → ℂ} {z₀ : ℂ} {δ₀ : ℝ} {χ : ContDiffBump z₀}
    (hz₀_lt : ‖z₀‖ < 1) (hδ₀_pos : 0 < δ₀) (hμ_cl : ContinuousOn μ (closedBall (0 : ℂ) 1)) :
    Tendsto (fun r : ℝ ↦
      ∫ z in ball (0 : ℂ) r \ ball z₀ (δ₀ / 2),
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
        (1 - (χ z : ℂ)) * μ z *
          (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * (1 - conj z₀ * z))))) := by
  set rStar : ℝ := max ((1 + ‖z₀‖) / 2) (1 / 2)
  have hrStar_lt : rStar < 1 := max_lt (by linarith) (by norm_num)
  obtain ⟨Mμ, hMμ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hμ_cl
  let D : Set ℂ := ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2)
  have hD_meas : MeasurableSet D := measurableSet_ball.diff measurableSet_ball
  have hrew : ∀ r ∈ Ioo rStar 1,
      (∫ z in ball (0 : ℂ) r \ ball z₀ (δ₀ / 2),
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) =
      ∫ z in D, (ball (0 : ℂ) r).indicator (fun z : ℂ ↦
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) z := by
    intro r hr
    rw [setIntegral_indicator measurableSet_ball]
    have heq : D ∩ ball (0 : ℂ) r = ball (0 : ℂ) r \ ball z₀ (δ₀ / 2) := by
      ext z; simp only [D, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨ball_subset_ball hr.2.le h1, h2⟩, h1⟩⟩
    rw [heq]
  refine Filter.Tendsto.congr'
    (by filter_upwards [Ioo_mem_nhdsLT hrStar_lt] with r hr; exact (hrew r hr).symm) ?_
  set Cden : ℝ := rStar * (rStar - ‖z₀‖)
  have hCden_pos : 0 < Cden := by
    have h1 : (1 / 2 : ℝ) ≤ rStar := le_max_right _ _
    have h2 : (1 + ‖z₀‖) / 2 ≤ rStar := le_max_left _ _
    dsimp only [Cden]; nlinarith
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ max Mμ 0 / ((δ₀ / 2) * Cden)) ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hrStar_lt] with r hr
    have hcont : ContinuousOn (fun z : ℂ ↦
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) (ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)) := by
      have h1 : ContinuousOn (fun z : ℂ ↦ 1 - (χ z : ℂ)) (ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)) :=
        (continuous_const.sub (Complex.continuous_ofReal.comp χ.continuous)).continuousOn
      have h2 : ContinuousOn μ (ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)) :=
        hμ_cl.mono (sdiff_subset.trans (ball_subset_ball hr.2.le |>.trans ball_subset_closedBall))
      have h3 : ContinuousOn (fun z : ℂ ↦ (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
          ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) (ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)) := by
        refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))) ?_
        intro z ⟨hzr, hznot⟩
        refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ hznot (h ▸ mem_ball_self (by linarith))) ?_
        intro h0
        have heq : conj z₀ * z = (r : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
        have hnorm := congrArg norm heq
        have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < 1 / 2)
          ((le_max_right _ _).trans_lt hr.1)
        simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le] at hnorm
        have hzr' : ‖z‖ < r := mem_ball_zero_iff.mp hzr
        have hz0_lt_r : ‖z₀‖ < r := by
          have : (1 + ‖z₀‖) / 2 ≤ rStar := le_max_left _ _; linarith [hr.1]
        nlinarith [norm_nonneg z₀, norm_nonneg z]
      exact (h1.mul h2).mul h3
    have hmeas : MeasurableSet (ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)) :=
      measurableSet_ball.diff measurableSet_ball
    have hae : AEStronglyMeasurable ((ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)).indicator fun z : ℂ ↦
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) volume :=
      (aestronglyMeasurable_indicator_iff hmeas).mpr (hcont.aestronglyMeasurable hmeas)
    have heq_ind : ∀ z ∈ D,
        (ball (0 : ℂ) r).indicator (fun z : ℂ ↦
          (1 - (χ z : ℂ)) * μ z *
            (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
              ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) z =
        (ball (0 : ℂ) r \ ball z₀ (δ₀ / 2)).indicator (fun z : ℂ ↦
          (1 - (χ z : ℂ)) * μ z *
            (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
              ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) z := by
      intro z ⟨_, hznot⟩
      by_cases hzr : z ∈ ball (0 : ℂ) r
      · rw [indicator_of_mem hzr, indicator_of_mem ((Set.mem_sdiff z).mpr ⟨hzr, hznot⟩)]
      · rw [indicator_of_notMem hzr, indicator_of_notMem (fun h ↦ hzr ((Set.mem_sdiff z).mp h).1)]
    exact hae.restrict.congr (ae_restrict_of_forall_mem hD_meas fun z hz ↦ (heq_ind z hz).symm)
  · filter_upwards [Ioo_mem_nhdsLT hrStar_lt] with r hr
    refine ae_restrict_of_forall_mem hD_meas fun z ⟨hz1, hznot⟩ ↦ ?_
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hzr, norm_mul, norm_mul, norm_div, norm_mul]
      have hχ1 : ‖(1 : ℂ) - (χ z : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - (χ z : ℂ) = ((1 - χ z : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
        linarith [χ.nonneg (x := z)]
      have hμz : ‖μ z‖ ≤ max Mμ 0 := (hMμ z (ball_subset_closedBall hz1)).trans (le_max_left _ _)
      have hnum : ‖(((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
        have hz0_lt_r : ‖z₀‖ < r := by
          have : (1 + ‖z₀‖) / 2 ≤ rStar := le_max_left _ _; linarith [hr.1]
        rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hz0_lt_r, norm_nonneg z₀])]
        nlinarith [hr.2, norm_nonneg z₀]
      have hzz0 : δ₀ / 2 ≤ ‖z - z₀‖ := by simpa [mem_ball, dist_eq_norm] using hznot
      have hden2 : Cden ≤ ‖(r : ℂ) ^ 2 - conj z₀ * z‖ := by
        have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < 1 / 2)
          ((le_max_right _ _).trans_lt hr.1)
        have htri := norm_sub_norm_le ((r : ℂ) ^ 2) (conj z₀ * z)
        simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          norm_mul, Complex.norm_conj] at htri
        have hzr' : ‖z‖ < r := mem_ball_zero_iff.mp hzr
        have h1 : (1 / 2 : ℝ) ≤ rStar := le_max_right _ _
        have h2 : (1 + ‖z₀‖) / 2 ≤ rStar := le_max_left _ _
        dsimp only [Cden]
        nlinarith [hr.1, norm_nonneg z₀, norm_nonneg z]
      have hdiv : ‖(((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ))‖ / (‖z - z₀‖ * ‖(r : ℂ) ^ 2 - conj z₀ * z‖) ≤
          1 / ((δ₀ / 2) * Cden) :=
        div_le_div₀ zero_le_one hnum (by positivity)
          (mul_le_mul hzz0 hden2 hCden_pos.le (by positivity))
      calc ‖(1 : ℂ) - (χ z : ℂ)‖ * ‖μ z‖ *
            (‖(((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ))‖ / (‖z - z₀‖ * ‖(r : ℂ) ^ 2 - conj z₀ * z‖))
          ≤ (1 * max Mμ 0) * (1 / ((δ₀ / 2) * Cden)) :=
            mul_le_mul (mul_le_mul hχ1 hμz (norm_nonneg _) zero_le_one) hdiv
              (by positivity) (by positivity)
        _ = max Mμ 0 / ((δ₀ / 2) * Cden) := by ring
    · rw [indicator_of_notMem hzr, norm_zero]; positivity
  · exact integrableOn_const
      ((measure_mono sdiff_subset).trans_lt (measure_ball_lt_top (x := (0 : ℂ)) (r := 1))).ne
  · refine ae_restrict_of_forall_mem hD_meas fun z ⟨hz1, hznot⟩ ↦ ?_
    have hzz0_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hznot (h ▸ mem_ball_self (by linarith))
    have hden1_ne : 1 - conj z₀ * z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := congrArg norm h
      simp only [norm_one, norm_mul, Complex.norm_conj] at this
      have : ‖z₀‖ * ‖z‖ < 1 := by
        nlinarith [mem_ball_zero_iff.mp hz1, norm_nonneg z₀, norm_nonneg z]
      linarith
    have hev_ind : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        (ball (0 : ℂ) r).indicator (fun z : ℂ ↦
          (1 - (χ z : ℂ)) * μ z *
            (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
              ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z)))) z =
        (1 - (χ z : ℂ)) * μ z *
          (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
            ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z))) := by
      filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz1)] with r hr
      exact indicator_of_mem (mem_ball_zero_iff.mpr hr.1) _
    refine Tendsto.congr' (hev_ind.mono fun _ h ↦ h.symm) ?_
    have hr_lim : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hnum_lim : Tendsto (fun r : ℝ ↦ (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ))) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ 2 - ‖z₀‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 - ‖z₀‖ ^ 2)) := by
        simpa using ((continuous_id.pow 2).tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds).sub
          tendsto_const_nhds
      exact (Complex.continuous_ofReal.tendsto _).comp h1
    have hden_lim : Tendsto (fun r : ℝ ↦ (z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z))
        (𝓝[<] (1 : ℝ)) (𝓝 ((z - z₀) * (1 - conj z₀ * z))) := by
      simpa using tendsto_const_nhds.mul ((hr_lim.pow 2).sub tendsto_const_nhds)
    exact tendsto_const_nhds.mul (hnum_lim.div hden_lim (mul_ne_zero hzz0_ne hden1_ne))

/-- Helper (Step 6): Carleson $L^2$-embedding bound on the limit area integral. -/
private lemma area_integral_carleson_bound {B₂ : ℝ≥0} {μ : ℂ → ℂ} {z₀ : ℂ} {δ₀ : ℝ}
    {χ : ContDiffBump z₀} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hδ₀_def : δ₀ = (1 - ‖z₀‖) / 2)
    (hμ_cl : ContinuousOn μ (closedBall (0 : ℂ) 1))
    (hcarl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖))) :
    ‖(Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
      (1 - (χ z : ℂ)) * μ z *
        (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z)))‖ ≤
      (9 / Real.pi) * (B₂ : ℝ) * carlesonConstReal := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_def]; linarith
  let R_h : ℝ := if z₀ = 0 then 2 else (1 + ‖z₀‖⁻¹) / 2
  have hRh_gt : 1 < R_h := by
    dsimp only [R_h]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr h0
      have : 1 < ‖z₀‖⁻¹ := (one_lt_inv₀ hpos).mpr hz₀_lt
      linarith
  have hden_h : ∀ z ∈ ball (0 : ℂ) R_h, 1 - conj z₀ * z ≠ 0 := by
    intro z hz h0
    have heq : conj z₀ * z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖z₀‖ * ‖z‖ = 1 := by
      have := congrArg norm heq; simpa [norm_mul, Complex.norm_conj] using this
    dsimp only [R_h] at hz
    split_ifs at hz with h0'
    · simp [h0'] at hnorm
    · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr h0'
      have h1 : 1 < ‖z₀‖⁻¹ := (one_lt_inv₀ hpos).mpr hz₀_lt
      have hz_lt : ‖z‖ < ‖z₀‖⁻¹ := (mem_ball_zero_iff.mp hz).trans (by linarith)
      have : ‖z₀‖ * ‖z‖ < 1 := by
        calc ‖z₀‖ * ‖z‖ < ‖z₀‖ * ‖z₀‖⁻¹ := mul_lt_mul_of_pos_left hz_lt hpos
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      linarith
  let h : ℂ → ℂ := fun z ↦ ((Real.sqrt (1 - ‖z₀‖ ^ 2) : ℝ) : ℂ) / (1 - conj z₀ * z)
  have hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) R_h) :=
    (differentiableOn_const _).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      hden_h
  have hcarl_h := carleson_L2_integral hμ_cl.norm (fun _ _ ↦ norm_nonneg _) hcarl hRh_gt hh_holo
  have hh_bdry : ∫ t : UnitAddCircle, ‖h (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT = 1 := by
    have hcongr : (∫ t : UnitAddCircle, ‖h (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT) =
        ∫ t : UnitAddCircle, poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) ∂μT := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      set ζ : ℂ := (AddCircle.toCircle t : ℂ)
      have hζ1 : ‖ζ‖ = 1 := Circle.norm_coe _
      have hden_norm : ‖1 - conj z₀ * ζ‖ = ‖ζ - z₀‖ := by
        have hζc : ζ * conj ζ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]; norm_num
        calc ‖1 - conj z₀ * ζ‖ = ‖conj (1 - conj z₀ * ζ)‖ := (Complex.norm_conj _).symm
          _ = ‖1 - z₀ * conj ζ‖ := by simp [map_sub, map_mul]
          _ = ‖ζ * conj ζ - z₀ * conj ζ‖ := by rw [hζc]
          _ = ‖(ζ - z₀) * conj ζ‖ := by rw [sub_mul]
          _ = ‖ζ - z₀‖ := by rw [norm_mul, Complex.norm_conj, hζ1, mul_one]
      dsimp only [h]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by nlinarith [norm_nonneg z₀]), hden_norm, poissonKernel_def]
      simp only [sub_zero]
      rw [show (AddCircle.toCircle t : ℂ) = ζ from rfl, hζ1, one_pow]
    exact hcongr.trans (integral_poissonKernel_unitAddCircle hz₀)
  rw [hh_bdry, mul_one] at hcarl_h
  have hint_h : IntegrableOn (fun z : ℂ ↦ 9 * (‖h z‖ ^ 2 * ‖μ z‖)) (ball (0 : ℂ) 1) :=
    ((((hh_holo.continuousOn.mono (closedBall_subset_ball hRh_gt)).norm.pow 2).mul
      hμ_cl.norm).const_mul 9 |>.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hpt_le : ∀ z ∈ ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
      ‖(1 - (χ z : ℂ)) * μ z *
        (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z)))‖ ≤
      9 * (‖h z‖ ^ 2 * ‖μ z‖) := by
    intro z ⟨hz1, hznot⟩
    have hzz0 : δ₀ / 2 ≤ ‖z - z₀‖ := by simpa [mem_ball, dist_eq_norm] using hznot
    have hzz0_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le (by linarith) hzz0
    have hden_pos : 0 < ‖1 - conj z₀ * z‖ :=
      norm_pos_iff.mpr (hden_h z (ball_subset_ball hRh_gt.le hz1))
    have h9 : ‖1 - conj z₀ * z‖ ≤ 9 * ‖z - z₀‖ := by
      have hrew : (1 : ℂ) - conj z₀ * z = (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) + conj z₀ * (z₀ - z) := by
        have hzz : conj z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast at hzz ⊢
        linear_combination -hzz
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg z₀]),
        norm_mul, Complex.norm_conj, norm_sub_rev]
      have h1 : 1 - ‖z₀‖ ^ 2 ≤ 4 * δ₀ := by rw [hδ₀_def]; nlinarith [norm_nonneg z₀]
      have h2 : ‖z₀‖ * ‖z - z₀‖ ≤ ‖z - z₀‖ := by nlinarith [norm_nonneg z₀]
      linarith
    have hχ1 : ‖(1 : ℂ) - (χ z : ℂ)‖ ≤ 1 := by
      rw [show (1 : ℂ) - (χ z : ℂ) = ((1 - χ z : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
      linarith [χ.nonneg (x := z)]
    have hhz : ‖h z‖ ^ 2 = (1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * z‖ ^ 2 := by
      dsimp only [h]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by nlinarith [norm_nonneg z₀])]
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg z₀]), hhz]
    have hfrac : (1 - ‖z₀‖ ^ 2) / (‖z - z₀‖ * ‖1 - conj z₀ * z‖) ≤
        9 * ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * z‖ ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hzz0_pos hden_pos) (sq_pos_of_pos hden_pos)]
      have hnn : 0 ≤ (1 - ‖z₀‖ ^ 2) * ‖1 - conj z₀ * z‖ :=
        mul_nonneg (by nlinarith [norm_nonneg z₀]) hden_pos.le
      have := mul_le_mul_of_nonneg_left h9 hnn
      nlinarith
    calc ‖(1 : ℂ) - (χ z : ℂ)‖ * ‖μ z‖ * ((1 - ‖z₀‖ ^ 2) / (‖z - z₀‖ * ‖1 - conj z₀ * z‖))
        ≤ (1 * ‖μ z‖) * (9 * ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * z‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)) hfrac
            (div_nonneg (by nlinarith [norm_nonneg z₀]) (mul_nonneg hzz0_pos.le hden_pos.le))
            (mul_nonneg zero_le_one (norm_nonneg _))
      _ = 9 * ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * z‖ ^ 2 * ‖μ z‖) := by ring
  have hnorm_area : ‖∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
      (1 - (χ z : ℂ)) * μ z *
        (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z)))‖ ≤
      9 * ((B₂ : ℝ) * carlesonConstReal) := by
    calc ‖∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
            (1 - (χ z : ℂ)) * μ z *
              (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z)))‖
        ≤ ∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2), 9 * (‖h z‖ ^ 2 * ‖μ z‖) :=
          norm_integral_le_of_norm_le (hint_h.mono_set sdiff_subset)
            (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) hpt_le)
      _ ≤ ∫ z in ball (0 : ℂ) 1, 9 * (‖h z‖ ^ 2 * ‖μ z‖) :=
          setIntegral_mono_set hint_h
            (ae_restrict_of_forall_mem measurableSet_ball fun _ _ ↦ by positivity)
            sdiff_subset.eventuallySubset
      _ = 9 * ∫ z in ball (0 : ℂ) 1, ‖h z‖ ^ 2 * ‖μ z‖ := integral_const_mul _ _
      _ ≤ 9 * ((B₂ : ℝ) * carlesonConstReal) :=
          mul_le_mul_of_nonneg_left hcarl_h (by norm_num)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi⁻¹ * ‖∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
          (1 - (χ z : ℂ)) * μ z *
            (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z)))‖
      ≤ Real.pi⁻¹ * (9 * ((B₂ : ℝ) * carlesonConstReal)) :=
        mul_le_mul_of_nonneg_left hnorm_area (inv_nonneg.mpr Real.pi_pos.le)
    _ = (9 / Real.pi) * (B₂ : ℝ) * carlesonConstReal := by ring

/-- **Interior $L^\infty$ Carleson $\bar\partial$-bound**: given `μ` of class `C¹` on `ball 0 R`
(`1 < R`) such that `(1 - ‖z‖) * ‖μ z‖ ≤ B₁` on `ball 0 1` and `‖μ z‖` is Carleson with constant
`B₂`, there exists a `C¹` solution `b` to `∂̄ b = μ` on `ball 0 1` satisfying the uniform interior
bound `‖b z‖ ≤ 3 * B₁ + (10 / Real.pi) * (B₂ : ℝ) * carlesonConstReal`. -/
theorem exists_bdd_dbar_solution_of_carleson {R B₁ : ℝ} (hR : 1 < R)
    {B₂ : ℝ≥0} {μ : ℂ → ℂ} (hμ : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R))
    (hpt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖μ z‖ ≤ B₁)
    (hcarl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖))) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b z 1 = μ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ‖b z‖ ≤ 3 * B₁ + (10 / Real.pi) * (B₂ : ℝ) * carlesonConstReal) := by
  have hμ_cl : ContinuousOn μ (closedBall (0 : ℂ) 1) :=
    hμ.continuousOn.mono (closedBall_subset_ball hR)
  set M₀ : ℝ := (B₂ : ℝ) * carlesonConstReal / Real.pi
  have hM₀ : 0 ≤ M₀ := by
    dsimp only [M₀]; exact div_nonneg (mul_nonneg B₂.2 carlesonConstReal_nonneg) Real.pi_pos.le
  have hpoly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
        Real.pi * M₀ * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
    intro s c
    have h1 := carleson_poly_L1_bound hμ_cl hcarl s c
    rwa [show Real.pi * M₀ = (B₂ : ℝ) * carlesonConstReal by
      dsimp only [M₀]; field_simp [Real.pi_ne_zero]]
  obtain ⟨b, φ, hb_c1, hb_dbar, hφ_bd, hb_rad⟩ :=
    exists_dbar_solution_of_poly_bound_raw hR hM₀ hμ hpoly
  refine ⟨b, hb_c1, hb_dbar, ?_⟩
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set δ₀ : ℝ := (1 - ‖z₀‖) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hball_sub : closedBall z₀ δ₀ ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hdist : ‖w - z₀‖ ≤ δ₀ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
    dsimp only [δ₀] at hdist ⊢; linarith
  have hμ_loc_bd : ∀ w ∈ closedBall z₀ δ₀, ‖μ w‖ ≤ B₁ / δ₀ := by
    intro w hw
    have hw1 : w ∈ ball (0 : ℂ) 1 := hball_sub hw
    have hdist : ‖w - z₀‖ ≤ δ₀ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
    have h1w : δ₀ ≤ 1 - ‖w‖ := by dsimp only [δ₀] at hdist ⊢; linarith
    rw [le_div_iff₀ hδ₀_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right h1w (norm_nonneg _)).trans (hpt w hw1)
  let χ : ContDiffBump z₀ := ⟨δ₀ / 2, δ₀, by linarith, by linarith⟩
  let μ_loc : ℂ → ℂ := fun w ↦ (χ w : ℂ) * μ w
  have hsupp_sub : support μ_loc ⊆ ball z₀ δ₀ := by
    intro w hw
    by_contra hnot
    have hle : δ₀ ≤ dist w z₀ := not_lt.mp (by simpa [mem_ball] using hnot)
    exact hw (by simp [μ_loc, χ.zero_of_le_dist hle])
  have hμ_loc_cs : HasCompactSupport μ_loc :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ δ₀)
      (hsupp_sub.trans ball_subset_closedBall)
  have hμ_loc_c1 : ContDiff ℝ 1 μ_loc := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · have hχ_at : ContDiffAt ℝ 1 (fun u : ℂ ↦ (χ u : ℂ)) w :=
        (Complex.ofRealCLM.contDiff.contDiffAt).comp w (χ.contDiff (n := 1)).contDiffAt
      have hμ_at : ContDiffAt ℝ 1 μ w :=
        (hμ w (ball_subset_ball hR.le hw)).contDiffAt
          (isOpen_ball.mem_nhds (ball_subset_ball hR.le hw))
      exact hχ_at.mul hμ_at
    · have hw_out : w ∈ (closedBall z₀ δ₀)ᶜ := fun h ↦ hw (hball_sub h)
      have hev : μ_loc =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw_out] with u hu
        by_contra hne
        exact hu (ball_subset_closedBall (hsupp_sub hne))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  let b_loc : ℂ → ℂ := TauCeti.cauchyTransform μ_loc
  let g : ℂ → ℂ := fun w ↦ b w - b_loc w
  have hb_loc_c1 : ContDiff ℝ 1 b_loc := hμ_loc_cs.contDiff_cauchyTransform hμ_loc_c1
  have hb_loc_dbar : ∀ w : ℂ, TauCeti.conjWirtingerDeriv b_loc w 1 = μ_loc w :=
    hμ_loc_cs.conjWirtingerDeriv_cauchyTransform hμ_loc_c1
  have hg_c1 : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1) := hb_c1.sub hb_loc_c1.contDiffOn
  have hb_loc_z0 : ‖b_loc z₀‖ ≤ 2 * B₁ := by
    have hball_int : b_loc z₀ =
        (Real.pi : ℂ)⁻¹ * ∫ w in ball z₀ δ₀, (z₀ - w)⁻¹ * μ_loc w := by
      rw [show b_loc z₀ = TauCeti.cauchyTransform μ_loc z₀ from rfl,
        TauCeti.cauchyTransform_apply, smul_eq_mul]
      congr 1
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp [smul_eq_mul]
      · intro w hw
        have h0 : μ_loc w = 0 := by by_contra hne; exact hw (hsupp_sub hne)
        simp [h0]
    have hint_inv : IntegrableOn (fun w : ℂ ↦ ‖z₀ - w‖⁻¹) (ball z₀ δ₀) := by
      have h1 : Integrable ((ball (0 : ℂ) δ₀).indicator fun w : ℂ ↦ ‖w‖⁻¹) :=
        (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_inv_norm_ball δ₀)
      have h2 := h1.comp_sub_left z₀
      have hcongr : (fun w : ℂ ↦ (ball (0 : ℂ) δ₀).indicator (fun u : ℂ ↦ ‖u‖⁻¹) (z₀ - w)) =
          (ball z₀ δ₀).indicator (fun w : ℂ ↦ ‖z₀ - w‖⁻¹) := by
        ext w
        by_cases hw : w ∈ ball z₀ δ₀
        · have hw' : z₀ - w ∈ ball (0 : ℂ) δ₀ := by
            rw [mem_ball_zero_iff, norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hw
          simp [indicator_of_mem hw, indicator_of_mem hw']
        · have hw' : z₀ - w ∉ ball (0 : ℂ) δ₀ := by
            rw [mem_ball_zero_iff, norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hw
          simp [indicator_of_notMem hw, indicator_of_notMem hw']
      exact (integrable_indicator_iff measurableSet_ball).mp (hcongr ▸ h2)
    have hval_inv : ∫ w in ball z₀ δ₀, ‖z₀ - w‖⁻¹ = 2 * Real.pi * δ₀ := by
      have h1 : (∫ w in ball z₀ δ₀, ‖z₀ - w‖⁻¹) =
          ∫ w : ℂ, (ball z₀ δ₀).indicator (fun u : ℂ ↦ ‖z₀ - u‖⁻¹) w :=
        (integral_indicator measurableSet_ball).symm
      rw [h1, ← integral_sub_left_eq_self
        (fun w : ℂ ↦ (ball z₀ δ₀).indicator (fun u : ℂ ↦ ‖z₀ - u‖⁻¹) w) volume z₀]
      have hcongr : (fun w : ℂ ↦ (ball z₀ δ₀).indicator (fun u : ℂ ↦ ‖z₀ - u‖⁻¹) (z₀ - w)) =
          (ball (0 : ℂ) δ₀).indicator (fun w : ℂ ↦ ‖w‖⁻¹) := by
        ext w
        by_cases hw : w ∈ ball (0 : ℂ) δ₀
        · have hw' : z₀ - w ∈ ball z₀ δ₀ := by
            rw [mem_ball, dist_eq_norm]; simpa [mem_ball_zero_iff] using hw
          simp [indicator_of_mem hw, indicator_of_mem hw']
        · have hw' : z₀ - w ∉ ball z₀ δ₀ := by
            rw [mem_ball, dist_eq_norm]; simpa [mem_ball_zero_iff] using hw
          simp [indicator_of_notMem hw, indicator_of_notMem hw']
      rw [hcongr, integral_indicator measurableSet_ball, integral_inv_norm_ball hδ₀_pos]
    have hle_int : ‖∫ w in ball z₀ δ₀, (z₀ - w)⁻¹ * μ_loc w‖ ≤
        (B₁ / δ₀) * (2 * Real.pi * δ₀) := by
      rw [← hval_inv, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint_inv.const_mul (B₁ / δ₀))
        (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
      rw [norm_mul, norm_inv, mul_comm (B₁ / δ₀)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
      have hχle : ‖(χ w : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      calc ‖μ_loc w‖ = ‖(χ w : ℂ)‖ * ‖μ w‖ := norm_mul _ _
        _ ≤ 1 * (B₁ / δ₀) := mul_le_mul hχle (hμ_loc_bd w (ball_subset_closedBall hw))
            (norm_nonneg _) zero_le_one
        _ = B₁ / δ₀ := one_mul _
    rw [hball_int, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc Real.pi⁻¹ * ‖∫ w in ball z₀ δ₀, (z₀ - w)⁻¹ * μ_loc w‖
        ≤ Real.pi⁻¹ * ((B₁ / δ₀) * (2 * Real.pi * δ₀)) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.pi_pos.le)
      _ = 2 * B₁ := by field_simp [Real.pi_ne_zero, hδ₀_pos.ne']
  have hb_loc_bdry : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖b_loc ζ‖ ≤ B₁ := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hball_int : b_loc ζ =
        (Real.pi : ℂ)⁻¹ * ∫ w in ball z₀ δ₀, (ζ - w)⁻¹ * μ_loc w := by
      rw [show b_loc ζ = TauCeti.cauchyTransform μ_loc ζ from rfl,
        TauCeti.cauchyTransform_apply, smul_eq_mul]
      congr 1
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp [smul_eq_mul]
      · intro w hw
        have h0 : μ_loc w = 0 := by by_contra hne; exact hw (hsupp_sub hne)
        simp [h0]
    have hvol : (volume (ball z₀ δ₀)).toReal = Real.pi * δ₀ ^ 2 := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hδ₀_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
    have hle_int : ‖∫ w in ball z₀ δ₀, (ζ - w)⁻¹ * μ_loc w‖ ≤
        (B₁ / δ₀ ^ 2) * (Real.pi * δ₀ ^ 2) := by
      have hint_c : IntegrableOn (fun _ : ℂ ↦ B₁ / δ₀ ^ 2) (ball z₀ δ₀) :=
        integrableOn_const (measure_ball_lt_top (x := z₀) (r := δ₀)).ne
      have h1 : ‖∫ w in ball z₀ δ₀, (ζ - w)⁻¹ * μ_loc w‖ ≤
          ∫ _ in ball z₀ δ₀, B₁ / δ₀ ^ 2 := by
        refine norm_integral_le_of_norm_le hint_c
          (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
        have hdist : ‖w - z₀‖ < δ₀ := by simpa [dist_eq_norm] using mem_ball.mp hw
        have hw_le : ‖w‖ ≤ 1 - δ₀ := by
          have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
          dsimp only [δ₀] at hdist ⊢; linarith
        have hζw : δ₀ ≤ ‖ζ - w‖ := by have := norm_sub_norm_le ζ w; linarith
        have hinv : ‖ζ - w‖⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ₀_pos hζw
        have hχle : ‖(χ w : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
        have hμw : ‖μ_loc w‖ ≤ B₁ / δ₀ := by
          calc ‖μ_loc w‖ = ‖(χ w : ℂ)‖ * ‖μ w‖ := norm_mul _ _
            _ ≤ 1 * (B₁ / δ₀) := mul_le_mul hχle (hμ_loc_bd w (ball_subset_closedBall hw))
                (norm_nonneg _) zero_le_one
            _ = B₁ / δ₀ := one_mul _
        rw [norm_mul, norm_inv]
        calc ‖ζ - w‖⁻¹ * ‖μ_loc w‖ ≤ δ₀⁻¹ * (B₁ / δ₀) :=
              mul_le_mul hinv hμw (norm_nonneg _) (inv_nonneg.mpr hδ₀_pos.le)
          _ = B₁ / δ₀ ^ 2 := by field_simp [hδ₀_pos.ne']
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, mul_comm] at h1
      exact h1
    rw [hball_int, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc Real.pi⁻¹ * ‖∫ w in ball z₀ δ₀, (ζ - w)⁻¹ * μ_loc w‖
        ≤ Real.pi⁻¹ * ((B₁ / δ₀ ^ 2) * (Real.pi * δ₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.pi_pos.le)
      _ = B₁ := by field_simp [Real.pi_ne_zero, hδ₀_pos.ne']
  have hg_dbar : ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.conjWirtingerDeriv g w 1 = (1 - (χ w : ℂ)) * μ w := by
    intro w hw
    have hb_d : DifferentiableAt ℝ b w :=
      ((hb_c1 w hw).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
    have hbl_d : DifferentiableAt ℝ b_loc w := hb_loc_c1.differentiable one_ne_zero w
    have hsub := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_sub hb_d hbl_d)
    change TauCeti.conjWirtingerDeriv (b - b_loc) w 1 = _
    rw [hsub, sub_apply, hb_dbar w hw, hb_loc_dbar w]
    simp only [μ_loc]; ring
  have hg_holo_loc : DifferentiableOn ℂ g (ball z₀ (δ₀ / 2)) := by
    intro w hw
    have hw1 : w ∈ ball (0 : ℂ) 1 :=
      hball_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    have hg_d : DifferentiableAt ℝ g w :=
      ((hg_c1 w hw1).contDiffAt (isOpen_ball.mem_nhds hw1)).differentiableAt one_ne_zero
    have hχ1 : χ w = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hw)
    have h0 : TauCeti.conjWirtingerDeriv g w 1 = 0 := by rw [hg_dbar w hw1, hχ1]; simp
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hg_d).mpr
      h0).differentiableWithinAt
  have hdslope_holo : DifferentiableOn ℂ (dslope g z₀) (ball z₀ (δ₀ / 2)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).mpr
      hg_holo_loc
  have hdslope_c1 : ContDiffOn ℝ 1 (dslope g z₀) (ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hloc : w ∈ ball z₀ (δ₀ / 2)
    · have h1 : ContDiffAt ℂ 1 (dslope g z₀) w :=
        (hdslope_holo.contDiffOn isOpen_ball w hloc).contDiffAt (isOpen_ball.mem_nhds hloc)
      exact (h1.restrict_scalars ℝ).contDiffWithinAt
    · have hne : w ≠ z₀ := fun heq ↦ hloc (heq ▸ mem_ball_self (by linarith))
      have hev : dslope g z₀ =ᶠ[𝓝 w] fun u ↦ (u - z₀)⁻¹ * (g u - g z₀) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu
        simp [dslope_of_ne _ hu, slope_def_field, div_eq_inv_mul]
      have hinv : ContDiffAt ℝ 1 (fun u : ℂ ↦ (u - z₀)⁻¹) w :=
        (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hne)
      have hsub : ContDiffAt ℝ 1 (fun u : ℂ ↦ g u - g z₀) w :=
        ((hg_c1 w hw).contDiffAt (isOpen_ball.mem_nhds hw)).sub contDiffAt_const
      exact ((hinv.mul hsub).congr_of_eventuallyEq hev).contDiffWithinAt
  set rStar : ℝ := max ((1 + ‖z₀‖) / 2) (1 / 2)
  have hrStar_lt : rStar < 1 := max_lt (by linarith) (by norm_num)
  have hrep_r : ∀ r ∈ Ioo rStar 1,
      g z₀ = (∫ t : UnitAddCircle,
          (poissonKernel 0 (z₀ / (r : ℂ)) (AddCircle.toCircle t : ℂ) : ℝ) •
            g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT) -
        (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) r \ ball z₀ (δ₀ / 2),
          (1 - (χ z : ℂ)) * μ z *
            (((r ^ 2 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
              ((z - z₀) * ((r : ℂ) ^ 2 - conj z₀ * z))) := fun r hr ↦
    poisson_green_rep_radius hδ₀_pos
      (lt_trans (by positivity : (0 : ℝ) < 1 / 2) ((le_max_right _ _).trans_lt hr.1))
      (by have : (1 + ‖z₀‖) / 2 ≤ rStar := le_max_left _ _; linarith [hr.1])
      hr.2 hg_c1 hg_dbar hdslope_holo hdslope_c1
  obtain ⟨hbd_lim, hbd_lim_norm⟩ :=
    poisson_boundary_tendsto hz₀ hb_c1 hb_loc_c1 hφ_bd hb_loc_bdry hb_rad
  have harea_lim := area_integral_tendsto (χ := χ) hz₀_lt hδ₀_pos hμ_cl
  have harea_lim_norm := area_integral_carleson_bound (χ := χ) hz₀ rfl hμ_cl hcarl
  have hg_eq_lim : g z₀ =
      (∫ t : UnitAddCircle,
        (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) •
          (φ t - b_loc (AddCircle.toCircle t : ℂ)) ∂μT) -
      (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
        (1 - (χ z : ℂ)) * μ z *
          (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z))) := by
    have hlim : Tendsto (fun _ : ℝ ↦ g z₀) (𝓝[<] (1 : ℝ))
        (𝓝 ((∫ t : UnitAddCircle,
          (poissonKernel 0 z₀ (AddCircle.toCircle t : ℂ) : ℝ) •
            (φ t - b_loc (AddCircle.toCircle t : ℂ)) ∂μT) -
        (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1 \ ball z₀ (δ₀ / 2),
          (1 - (χ z : ℂ)) * μ z *
            (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((z - z₀) * (1 - conj z₀ * z))))) :=
      (hbd_lim.sub (tendsto_const_nhds.mul harea_lim)).congr'
        (by filter_upwards [Ioo_mem_nhdsLT hrStar_lt] with r hr; exact (hrep_r r hr).symm)
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hg_z0 : ‖g z₀‖ ≤ B₁ + (10 / Real.pi) * (B₂ : ℝ) * carlesonConstReal := by
    rw [hg_eq_lim]
    refine (norm_sub_le _ _).trans ?_
    have hcomb : M₀ + (9 / Real.pi) * (B₂ : ℝ) * carlesonConstReal =
        (10 / Real.pi) * (B₂ : ℝ) * carlesonConstReal := by dsimp only [M₀]; ring
    linarith [hbd_lim_norm, harea_lim_norm, hcomb]
  have hb_eq : b z₀ = g z₀ + b_loc z₀ := by simp [g]
  rw [hb_eq]
  exact (norm_add_le _ _).trans (by linarith)

end Complex.WickInterior
