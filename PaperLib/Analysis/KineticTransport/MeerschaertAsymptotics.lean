/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.MeerschaertGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Boundary-Layer Normal Stretching and Classical `α → 2⁻` Limit of the Meerschaert Gradient

Curved radial and half-space normal-tangential boundary-layer stretching identities, sharp
quantitative $O(\delta^{\alpha - 1})$ tangential remainder estimates, and classical $\alpha \to 2^-$
convergence of `directionalFracDeriv` and `meerschaertGrad` to the local directional derivative and
`(sphereArea n / n) • ∇ u`.

## Main declarations

- Curved spherical normal stretching: `directionalFracDeriv_stretched_radial`,
  `tendsto_directionalFracDeriv_stretched`.
- Half-space normal-tangential stretching: `directionalFracDeriv_halfSpace_stretched`,
  `abs_directionalFracDeriv_halfSpace_stretched_sub_le`,
  `tendsto_directionalFracDeriv_halfSpace_stretched`.
- Classical `α → 2⁻` limit: `tendsto_directionalFracDeriv_nhdsLT_two`,
  `tendsto_meerschaertGrad_nhdsLT_two`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace KineticTransport

private theorem integrable_sphere_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitSphere n → E} (hf : Continuous f) : Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem lipschitz_of_contDiff_two {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {M₁ M₂ : ℝ} (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) :
    Differentiable ℝ u ∧ Continuous (fderiv ℝ u) ∧
      LipschitzWith (Real.toNNReal M₁) u ∧
      LipschitzWith (Real.toNNReal M₂) (fderiv ℝ u) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu'_diff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine ⟨hu_diff, hu.continuous_fderiv (by norm_num),
    lipschitzWith_of_nnNorm_fderiv_le hu_diff fun y ↦ ?_,
    lipschitzWith_of_nnNorm_fderiv_le hu'_diff fun y ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hb₁ y).trans (le_max_left _ _)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hb₂ y).trans (le_max_left _ _)

/-! ### 1. Curved Radial Boundary-Layer Normal Stretching -/

/-- **Exact radial normal-stretching identity**: for a radial profile `u(y) = U(‖y‖)` stretched by
`ε⁻¹` around radius `R` (`u_ε(y) = U((‖y‖ - R) / ε)`), `0 < ε`,
`ε ^ (α - 1) * directionalFracDeriv α v u_ε (R • e + ε • (Z • e + y_⊥))`
equals a scaled Marchaud integral with exact chord-difference argument. -/
theorem directionalFracDeriv_stretched_radial {n : ℕ} (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (R Z : ℝ) (e y_perp v : EuclideanSpace ℝ (Fin n))
    (U : ℝ → ℝ) :
    ε ^ (α - 1) *
        directionalFracDeriv α v (fun y ↦ U ((‖y‖ - R) / ε))
          (R • e + ε • (Z • e + y_perp)) =
      ((α - 1) / Real.Gamma (2 - α)) *
        ∫ σ in Set.Ioi (0 : ℝ),
          (U (‖(R / ε + Z) • e + y_perp‖ - R / ε) -
            U (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e +
              (y_perp - σ • (v - ⟪v, e⟫_ℝ • e))‖ - R / ε)) / σ ^ α := by
  rw [directionalFracDeriv_def]
  set x : EuclideanSpace ℝ (Fin n) := R • e + ε • (Z • e + y_perp)
  have hx_eq : x = ε • ((R / ε + Z) • e + y_perp) := by
    dsimp only [x]
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_add, mul_div_cancel₀ R hε.ne',
      ← add_assoc, add_smul]
  have hnorm_scale : ∀ w : EuclideanSpace ℝ (Fin n),
      (‖ε • w‖ - R) / ε = ‖w‖ - R / ε := fun w ↦ by
    rw [norm_smul, Real.norm_of_nonneg hε.le, sub_div, mul_div_cancel_left₀ _ hε.ne']
  have hcomp' := integral_comp_mul_left_Ioi
    (fun σ ↦ directionalFracIntegrand α v (fun y ↦ U ((‖y‖ - R) / ε)) x (ε * σ)) 0
    (inv_pos.mpr hε)
  rw [mul_zero, inv_inv, smul_eq_mul] at hcomp'
  have hsimp_int : (∫ s in Set.Ioi (0 : ℝ),
      directionalFracIntegrand α v (fun y ↦ U ((‖y‖ - R) / ε)) x (ε * (ε⁻¹ * s))) =
      ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v (fun y ↦ U ((‖y‖ - R) / ε)) x s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [hsimp_int] at hcomp'
  rw [hcomp']
  have hpow : ε ^ (α - 1) * (((α - 1) / Real.Gamma (2 - α)) *
      (ε * ∫ σ in Set.Ioi (0 : ℝ),
        directionalFracIntegrand α v (fun y ↦ U ((‖y‖ - R) / ε)) x (ε * σ))) =
      ((α - 1) / Real.Gamma (2 - α)) * (ε ^ α * ∫ σ in Set.Ioi (0 : ℝ),
        directionalFracIntegrand α v (fun y ↦ U ((‖y‖ - R) / ε)) x (ε * σ)) := by
    have hp : ε ^ (α - 1) * ε = ε ^ α := by
      rw [← Real.rpow_add_one hε.ne', sub_add_cancel]
    linear_combination ((α - 1) / Real.Gamma (2 - α)) *
      (∫ σ in Set.Ioi (0 : ℝ),
        directionalFracIntegrand α v (fun y ↦ U ((‖y‖ - R) / ε)) x (ε * σ)) * hp
  rw [hpow, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
  rw [directionalFracIntegrand_def, Real.mul_rpow hε.le hσ.le]
  have hcancel : ε ^ α * ((U ((‖x‖ - R) / ε) - U ((‖x - (ε * σ) • v‖ - R) / ε)) /
      (ε ^ α * σ ^ α)) =
      (U ((‖x‖ - R) / ε) - U ((‖x - (ε * σ) • v‖ - R) / ε)) / σ ^ α := by
    field_simp [(Real.rpow_pos_of_pos hε α).ne']
  rw [hcancel, hx_eq, hnorm_scale]
  have hshift_eq : ε • ((R / ε + Z) • e + y_perp) - (ε * σ) • v =
      ε • (((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • (v - ⟪v, e⟫_ℝ • e))) := by
    rw [mul_smul, ← smul_sub]
    congr 1; module
  rw [hshift_eq, hnorm_scale]

/-- **Asymptotic normal-stretching limit (`ε → 0⁺`)**: around any curved sphere radius `R > 0`,
for bounded Lipschitz `U : ℝ → ℝ`, unit normal `e` (`‖e‖ = 1`), and tangential offset `y_perp`
(`⟪y_perp, e⟫ = 0`), the rescaled spatial directional fractional derivative converges to the 1D
normal directional fractional derivative `directionalFracDeriv1D α ⟪v, e⟫_ℝ U Z`. -/
theorem tendsto_directionalFracDeriv_stretched {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {R : ℝ} (hR : 0 < R) (Z : ℝ) {e y_perp : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hy : ⟪y_perp, e⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin n))
    {U : ℝ → ℝ} {L : ℝ≥0} {M : ℝ} (hlip : LipschitzWith L U) (hbdd : ∀ t, |U t| ≤ M) :
    Tendsto (fun ε : ℝ ↦ ε ^ (α - 1) *
        directionalFracDeriv α v (fun y ↦ U ((‖y‖ - R) / ε))
          (R • e + ε • (Z • e + y_perp)))
      (𝓝[>] 0) (𝓝 (directionalFracDeriv1D α ⟪v, e⟫_ℝ U Z)) := by
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set v_perp : EuclideanSpace ℝ (Fin n) := v - ⟪v, e⟫_ℝ • e
  have hvp_orth : ⟪v_perp, e⟫_ℝ = 0 := by
    dsimp only [v_perp]; rw [inner_sub_left, inner_smul_left, he_inner]; simp
  have hchord_lim : ∀ (a : ℝ) (w_perp : EuclideanSpace ℝ (Fin n)), ⟪w_perp, e⟫_ℝ = 0 →
      Tendsto (fun ε : ℝ ↦ ‖(R / ε + a) • e + w_perp‖ - R / ε) (𝓝[>] 0) (𝓝 a) := by
    intro a w_perp hwp
    have h_atTop : Tendsto (fun ε : ℝ ↦ R / ε + a) (𝓝[>] 0) atTop :=
      (Tendsto.const_mul_atTop hR tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds
    have h_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < R / ε + a := h_atTop.eventually_gt_atTop 0
    have h_orth_norm : ∀ t : ℝ, ‖t • e + w_perp‖ = Real.sqrt (t ^ 2 + ‖w_perp‖ ^ 2) := fun t ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_left, real_inner_comm w_perp e, hwp, mul_zero, mul_zero, add_zero]
    have h_diff : Tendsto (fun ε : ℝ ↦ ‖(R / ε + a) • e + w_perp‖ - (R / ε + a))
        (𝓝[>] 0) (𝓝 0) := by
      have h_zero : Tendsto (fun ε : ℝ ↦ ‖w_perp‖ ^ 2 * (R / ε + a)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_inv_atTop_zero.comp h_atTop).const_mul (‖w_perp‖ ^ 2)
      refine squeeze_zero_norm' ?_ h_zero
      filter_upwards [h_ev] with ε hpos
      rw [h_orth_norm (R / ε + a)]
      set T := R / ε + a
      have hge : T ≤ Real.sqrt (T ^ 2 + ‖w_perp‖ ^ 2) :=
        (Real.sqrt_sq hpos.le).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hge)]
      have hconj : (Real.sqrt (T ^ 2 + ‖w_perp‖ ^ 2) - T) *
          (Real.sqrt (T ^ 2 + ‖w_perp‖ ^ 2) + T) = ‖w_perp‖ ^ 2 := by
        nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg T) (sq_nonneg ‖w_perp‖))]
      have hden_pos : 0 < Real.sqrt (T ^ 2 + ‖w_perp‖ ^ 2) + T := by linarith
      calc Real.sqrt (T ^ 2 + ‖w_perp‖ ^ 2) - T
          = ‖w_perp‖ ^ 2 / (Real.sqrt (T ^ 2 + ‖w_perp‖ ^ 2) + T) := by
              rw [eq_div_iff hden_pos.ne']; exact hconj
        _ ≤ ‖w_perp‖ ^ 2 / T :=
              div_le_div_of_nonneg_left (sq_nonneg _) hpos
                (by linarith [Real.sqrt_nonneg (T ^ 2 + ‖w_perp‖ ^ 2)])
        _ = ‖w_perp‖ ^ 2 * T⁻¹ := div_eq_mul_inv _ _
    have h_add := h_diff.add_const a
    rw [zero_add] at h_add
    exact h_add.congr fun ε ↦ by ring
  let F_ε : ℝ → ℝ → ℝ := fun ε σ ↦
    (U (‖(R / ε + Z) • e + y_perp‖ - R / ε) -
      U (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖ - R / ε)) / σ ^ α
  have hF_dom : ∀ {ε : ℝ}, 0 < ε → ∀ σ : ℝ, 0 < σ →
      ‖F_ε ε σ‖ ≤ marchaudDomEnvelope α ((L : ℝ) * ‖v‖) (2 * M) σ := fun {ε} _ σ hσ ↦ by
    dsimp only [F_ε]
    refine norm_div_rpow_le_marchaudDomEnvelope h1 hσ ?_ ?_
    · calc |U (‖(R / ε + Z) • e + y_perp‖ - R / ε) -
              U (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖ - R / ε)|
          = dist (U (‖(R / ε + Z) • e + y_perp‖ - R / ε))
              (U (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖ - R / ε)) :=
            (Real.dist_eq _ _).symm
        _ ≤ (L : ℝ) * dist (‖(R / ε + Z) • e + y_perp‖ - R / ε)
              (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖ - R / ε) :=
            hlip.dist_le_mul _ _
        _ = (L : ℝ) * |‖(R / ε + Z) • e + y_perp‖ -
              ‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖| := by
            rw [Real.dist_eq]; ring_nf
        _ ≤ (L : ℝ) * ‖((R / ε + Z) • e + y_perp) -
              (((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp))‖ :=
            mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (NNReal.coe_nonneg L)
        _ = ((L : ℝ) * ‖v‖) * σ := by
            have hvec : ((R / ε + Z) • e + y_perp) -
                (((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)) = σ • v := by
              dsimp only [v_perp]; module
            rw [hvec, norm_smul, Real.norm_of_nonneg hσ.le]; ring
    · linarith [abs_sub (U (‖(R / ε + Z) • e + y_perp‖ - R / ε))
        (U (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖ - R / ε)),
        hbdd (‖(R / ε + Z) • e + y_perp‖ - R / ε),
        hbdd (‖((R / ε + Z) - σ * ⟪v, e⟫_ℝ) • e + (y_perp - σ • v_perp)‖ - R / ε)]
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F_ε ε) (volume.restrict (Set.Ioi 0)) := fun ε ↦
    (((continuous_const.sub (hlip.continuous.comp
      (((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const |>.add
        (continuous_const.sub (continuous_id.smul continuous_const))).norm.sub
          continuous_const))).measurable).div
            (measurable_id.pow_const α)).aestronglyMeasurable
  have hdct : Tendsto (fun ε : ℝ ↦ ∫ σ in Set.Ioi (0 : ℝ), F_ε ε σ) (𝓝[>] 0)
      (𝓝 (∫ σ in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α ⟪v, e⟫_ℝ U Z σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (marchaudDomEnvelope α ((L : ℝ) * ‖v‖) (2 * M))
      (Eventually.of_forall hF_meas)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        (ae_restrict_mem measurableSet_Ioi).mono fun σ hσ ↦ hF_dom hε σ hσ)
      (integrableOn_marchaudDomEnvelope h1 h2 ((L : ℝ) * ‖v‖) (2 * M))
      ((ae_restrict_mem measurableSet_Ioi).mono fun σ _ ↦ ?_)
    dsimp only [F_ε]
    rw [directionalFracIntegrand1D_def]
    have hwp : ⟪y_perp - σ • v_perp, e⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_smul_left, hy, hvp_orth]; simp
    exact ((hlip.continuous.tendsto _ |>.comp (hchord_lim Z y_perp hy)).sub
      (hlip.continuous.tendsto _ |>.comp
        (hchord_lim (Z - σ * ⟪v, e⟫_ℝ) (y_perp - σ • v_perp) hwp |>.congr fun ε ↦ by
          congr 2; rw [add_sub_assoc]))).div_const (σ ^ α)
  refine (hdct.const_mul ((α - 1) / Real.Gamma (2 - α))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (directionalFracDeriv_stretched_radial α hε R Z e y_perp v U).symm

/-! ### 2. Half-Space Normal-Tangential Boundary-Layer Stretching -/

/-- **Exact half-space normal-tangential stretching identity**: for unit normal `‖ν‖ = 1`,
tangential basepoint `⟪x₀, ν⟫_ℝ = 0`, stretching scale `δ > 0`, and profile
`F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ`, the rescaled directional fractional derivative
`δ ^ (α - 1) * directionalFracDeriv α v (fun y ↦ F (⟪y, ν⟫ / δ) (y - ⟪y, ν⟫ • ν))` at
`x₀ + (r * δ) • ν` equals the Marchaud integral with tangential drift
`-(δ * σ) • (v - ⟪v, ν⟫ • ν)`. -/
theorem directionalFracDeriv_halfSpace_stretched {n : ℕ} (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (r : ℝ) {ν x₀ : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (hx₀ : ⟪x₀, ν⟫_ℝ = 0)
    (v : EuclideanSpace ℝ (Fin n)) (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    δ ^ (α - 1) *
        directionalFracDeriv α v (fun y ↦ F (⟪y, ν⟫_ℝ / δ) (y - ⟪y, ν⟫_ℝ • ν))
          (x₀ + (r * δ) • ν) =
      ((α - 1) / Real.Gamma (2 - α)) *
        ∫ σ in Set.Ioi (0 : ℝ),
          (F r x₀ -
            F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • (v - ⟪v, ν⟫_ℝ • ν))) / σ ^ α := by
  have hν_inner : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [directionalFracDeriv_def]
  set x : EuclideanSpace ℝ (Fin n) := x₀ + (r * δ) • ν
  set u_δ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ F (⟪y, ν⟫_ℝ / δ) (y - ⟪y, ν⟫_ℝ • ν)
  have hcomp' := integral_comp_mul_left_Ioi
    (fun σ ↦ directionalFracIntegrand α v u_δ x (δ * σ)) 0 (inv_pos.mpr hδ)
  rw [mul_zero, inv_inv, smul_eq_mul] at hcomp'
  have hsimp_int : (∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u_δ x (δ * (δ⁻¹ * s))) =
      ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u_δ x s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  rw [hsimp_int] at hcomp'
  rw [hcomp']
  have hpow : δ ^ (α - 1) * (((α - 1) / Real.Gamma (2 - α)) *
      (δ * ∫ σ in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u_δ x (δ * σ))) =
      ((α - 1) / Real.Gamma (2 - α)) *
        (δ ^ α * ∫ σ in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u_δ x (δ * σ)) := by
    have hp : δ ^ (α - 1) * δ = δ ^ α := by rw [← Real.rpow_add_one hδ.ne', sub_add_cancel]
    linear_combination ((α - 1) / Real.Gamma (2 - α)) *
      (∫ σ in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u_δ x (δ * σ)) * hp
  rw [hpow, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
  rw [directionalFracIntegrand_def, Real.mul_rpow hδ.le hσ.le]
  have hcancel : δ ^ α * ((u_δ x - u_δ (x - (δ * σ) • v)) / (δ ^ α * σ ^ α)) =
      (u_δ x - u_δ (x - (δ * σ) • v)) / σ ^ α := by
    field_simp [(Real.rpow_pos_of_pos hδ α).ne']
  rw [hcancel]
  have hx_in : ⟪x, ν⟫_ℝ = r * δ := by
    dsimp only [x]; rw [inner_add_left, hx₀, inner_smul_left, hν_inner]; simp
  have hx_val : u_δ x = F r x₀ := by
    dsimp only [u_δ]; rw [hx_in, mul_div_cancel_right₀ r hδ.ne']; dsimp only [x]
    congr 1; abel
  have hshift_in : ⟪x - (δ * σ) • v, ν⟫_ℝ = (r - σ * ⟪v, ν⟫_ℝ) * δ := by
    rw [inner_sub_left, hx_in, inner_smul_left, RCLike.conj_to_real]; ring
  have hshift_val : u_δ (x - (δ * σ) • v) =
      F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • (v - ⟪v, ν⟫_ℝ • ν)) := by
    dsimp only [u_δ]
    rw [hshift_in, mul_div_cancel_right₀ _ hδ.ne']
    congr 1; dsimp only [x]; module
  rw [hx_val, hshift_val]

/-- **Sharp quantitative $O(\delta^{\alpha - 1})$ half-space normal-tangential stretching bound**:
for bounded `(L_r, L_ξ)`-bi-Lipschitz `F` and `α ∈ (1, 2)`, the difference between the rescaled
spatial directional fractional derivative at scale `δ > 0` and the 1D normal directional fractional
derivative `directionalFracDeriv1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r` is bounded by
`C * δ ^ (α - 1)`. -/
theorem abs_directionalFracDeriv_halfSpace_stretched_sub_le {n : ℕ} {α : ℝ}
    (h1 : 1 < α) (h2 : α < 2) {δ : ℝ} (hδ : 0 < δ) (r : ℝ)
    {ν x₀ : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (hx₀ : ⟪x₀, ν⟫_ℝ = 0)
    (v : EuclideanSpace ℝ (Fin n)) {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_r L_ξ : ℝ≥0} {M : ℝ}
    (hlip_r : ∀ ξ, LipschitzWith L_r (fun z ↦ F z ξ))
    (hlip_ξ : ∀ z, LipschitzWith L_ξ (F z))
    (hbdd : ∀ z ξ, |F z ξ| ≤ M) :
    |δ ^ (α - 1) *
          directionalFracDeriv α v (fun y ↦ F (⟪y, ν⟫_ℝ / δ) (y - ⟪y, ν⟫_ℝ • ν))
            (x₀ + (r * δ) • ν) -
        directionalFracDeriv1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r| ≤
      ((α - 1) / Real.Gamma (2 - α)) *
        ((L_ξ : ℝ) * ‖v - ⟪v, ν⟫_ℝ • ν‖ / (2 - α) + 2 * max M 0 / (α - 1)) *
        δ ^ (α - 1) := by
  set v_perp : EuclideanSpace ℝ (Fin n) := v - ⟪v, ν⟫_ℝ • ν
  set cα : ℝ := (α - 1) / Real.Gamma (2 - α)
  have hcα_pos : 0 < cα := div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))
  rw [directionalFracDeriv_halfSpace_stretched α hδ r hν hx₀ v F, directionalFracDeriv1D_def,
    ← mul_sub, abs_mul, abs_of_pos hcα_pos]
  let g₁ : ℝ → ℝ := fun σ ↦ (F r x₀ - F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)) / σ ^ α
  let g₂ : ℝ → ℝ := directionalFracIntegrand1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r
  have hg₂_int : IntegrableOn g₂ (Set.Ioi 0) :=
    integrableOn_directionalFracIntegrand1D h1 h2 ⟪v, ν⟫_ℝ (hlip_r x₀) (fun z ↦ hbdd z x₀) r
  have hg_ray_cont : Continuous (fun σ : ℝ ↦ F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)) := by
    refine continuous_iff_continuousAt.mpr fun σ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    set K : ℝ := (L_r : ℝ) * |⟪v, ν⟫_ℝ| + (L_ξ : ℝ) * δ * ‖v_perp‖ + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun σ hσ ↦ ?_⟩
    rw [Real.dist_eq] at hσ ⊢
    have h1_d : |F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp) -
          F (r - σ₀ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)| ≤
        (L_r : ℝ) * |⟪v, ν⟫_ℝ| * |σ - σ₀| := by
      rw [← Real.dist_eq]
      exact ((hlip_r _).dist_le_mul _ _).trans_eq (by
        rw [Real.dist_eq, show (r - σ * ⟪v, ν⟫_ℝ) - (r - σ₀ * ⟪v, ν⟫_ℝ) =
          -(σ - σ₀) * ⟪v, ν⟫_ℝ by ring, abs_mul, abs_neg]; ring)
    have h2_d : |F (r - σ₀ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp) -
          F (r - σ₀ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ₀) • v_perp)| ≤
        (L_ξ : ℝ) * δ * ‖v_perp‖ * |σ - σ₀| := by
      rw [← Real.dist_eq]
      exact ((hlip_ξ _).dist_le_mul _ _).trans_eq (by
        rw [dist_eq_norm,
          show (x₀ - (δ * σ) • v_perp) - (x₀ - (δ * σ₀) • v_perp) = (-(δ * (σ - σ₀))) • v_perp by
            module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hδ]; ring)
    have hsum_d : |F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp) -
          F (r - σ₀ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ₀) • v_perp)| ≤
        ((L_r : ℝ) * |⟪v, ν⟫_ℝ| + (L_ξ : ℝ) * δ * ‖v_perp‖) * |σ - σ₀| := by
      linarith [abs_sub_le (F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp))
        (F (r - σ₀ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp))
        (F (r - σ₀ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ₀) • v_perp))]
    have hlt_K : ((L_r : ℝ) * |⟪v, ν⟫_ℝ| + (L_ξ : ℝ) * δ * ‖v_perp‖) * |σ - σ₀| <
        K * (ε / K) := by
      have hle1 : ((L_r : ℝ) * |⟪v, ν⟫_ℝ| + (L_ξ : ℝ) * δ * ‖v_perp‖) * |σ - σ₀| ≤
          K * |σ - σ₀| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
      exact hle1.trans_lt (mul_lt_mul_of_pos_left hσ hK_pos)
    rw [mul_div_cancel₀ _ hK_pos.ne'] at hlt_K
    exact hsum_d.trans_lt hlt_K
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) :=
    (integrableOn_marchaudDomEnvelope h1 h2
      ((L_r : ℝ) * |⟪v, ν⟫_ℝ| + (L_ξ : ℝ) * δ * ‖v_perp‖) (2 * M)).mono'
      (((continuous_const.sub hg_ray_cont).measurable.div
        (measurable_id.pow_const α)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun σ (hσ : 0 < σ) ↦
        norm_div_rpow_le_marchaudDomEnvelope h1 hσ
          (by
            have h1_d : |F r x₀ - F (r - σ * ⟪v, ν⟫_ℝ) x₀| ≤ (L_r : ℝ) * |⟪v, ν⟫_ℝ| * σ := by
              rw [← Real.dist_eq]
              exact ((hlip_r x₀).dist_le_mul _ _).trans_eq (by
                rw [Real.dist_eq, sub_sub_cancel, abs_mul, abs_of_pos hσ]; ring)
            have h2_d : |F (r - σ * ⟪v, ν⟫_ℝ) x₀ -
                  F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)| ≤
                (L_ξ : ℝ) * δ * ‖v_perp‖ * σ := by
              rw [← Real.dist_eq]
              exact ((hlip_ξ _).dist_le_mul _ _).trans_eq (by
                rw [dist_eq_norm, sub_sub_cancel, norm_smul,
                  Real.norm_of_nonneg (mul_pos hδ hσ).le]; ring)
            linarith [abs_sub_le (F r x₀) (F (r - σ * ⟪v, ν⟫_ℝ) x₀)
              (F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp))])
          (by linarith [abs_sub (F r x₀) (F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)),
            hbdd r x₀, hbdd (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)]))
  rw [show (∫ σ in Set.Ioi (0 : ℝ),
        (F r x₀ - F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)) / σ ^ α) -
      ∫ s in Set.Ioi (0 : ℝ), g₂ s = ∫ σ in Set.Ioi (0 : ℝ), (g₁ σ - g₂ σ) from
    (integral_sub hg₁_int hg₂_int).symm]
  have hd_inv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hsplit : ∫ σ in Set.Ioi (0 : ℝ), (g₁ σ - g₂ σ) =
      (∫ σ in Set.Ioc (0 : ℝ) δ⁻¹, (g₁ σ - g₂ σ)) +
        ∫ σ in Set.Ioi δ⁻¹, (g₁ σ - g₂ σ) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hd_inv_pos.le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hg₁_int.sub hg₂_int).mono_set Set.Ioc_subset_Ioi_self)
      ((hg₁_int.sub hg₂_int).mono_set (Set.Ioi_subset_Ioi hd_inv_pos.le))
  have hdiff_pt : ∀ σ : ℝ, g₁ σ - g₂ σ =
      (F (r - σ * ⟪v, ν⟫_ℝ) x₀ - F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)) / σ ^ α :=
    fun σ ↦ by dsimp only [g₁, g₂]; rw [directionalFracIntegrand1D_def]; ring
  have h_ioc : |∫ σ in Set.Ioc (0 : ℝ) δ⁻¹, (g₁ σ - g₂ σ)| ≤
      ((L_ξ : ℝ) * ‖v_perp‖ / (2 - α)) * δ ^ (α - 1) := by
    have hdom_int : IntegrableOn
        (fun σ : ℝ ↦ ((L_ξ : ℝ) * ‖v_perp‖ * δ) * σ ^ (1 - α)) (Set.Ioc 0 δ⁻¹) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ⁻¹)
        (by linarith : -1 < 1 - α)).1).const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hdom_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)).trans_eq ?_
    · have hσ0 : 0 < σ := hσ.1
      rw [hdiff_pt σ, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hσ0 α)]
      have hnum : |F (r - σ * ⟪v, ν⟫_ℝ) x₀ - F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)| ≤
          ((L_ξ : ℝ) * ‖v_perp‖ * δ) * σ := by
        rw [← Real.dist_eq]
        exact ((hlip_ξ _).dist_le_mul _ _).trans_eq (by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (mul_pos hδ hσ0).le]
          ring)
      calc |F (r - σ * ⟪v, ν⟫_ℝ) x₀ - F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)| / σ ^ α
          ≤ (((L_ξ : ℝ) * ‖v_perp‖ * δ) * σ) / σ ^ α :=
            div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hσ0 α).le
        _ = ((L_ξ : ℝ) * ‖v_perp‖ * δ) * σ ^ (1 - α) := by
            rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hσ0.le,
              ← Real.rpow_one_add' hσ0.le (by linarith : (1 : ℝ) + -α ≠ 0), sub_eq_add_neg]
    · rw [← intervalIntegral.integral_of_le hd_inv_pos.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith : (1 : ℝ) - α + 1 ≠ 0), sub_zero,
        show (1 : ℝ) - α + 1 = 2 - α by ring, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
      have hp : δ * δ ^ (-(2 - α)) = δ ^ (α - 1) := by
        rw [← Real.rpow_one_add' hδ.le (by linarith : (1 : ℝ) + -(2 - α) ≠ 0)]
        congr 1; ring
      field_simp [show 2 - α ≠ 0 by linarith]
      linear_combination (L_ξ : ℝ) * ‖v_perp‖ * hp
  have h_ioi : |∫ σ in Set.Ioi δ⁻¹, (g₁ σ - g₂ σ)| ≤
      (2 * max M 0 / (α - 1)) * δ ^ (α - 1) := by
    have hdom_int : IntegrableOn (fun σ : ℝ ↦ (2 * max M 0) * σ ^ (-α)) (Set.Ioi δ⁻¹) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hd_inv_pos).const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hdom_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun σ (hσ : δ⁻¹ < σ) ↦ ?_)).trans_eq ?_
    · have hσ0 : 0 < σ := hd_inv_pos.trans hσ
      rw [hdiff_pt σ, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hσ0 α),
        div_eq_mul_inv, ← Real.rpow_neg hσ0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hσ0 _).le
      linarith [abs_sub (F (r - σ * ⟪v, ν⟫_ℝ) x₀)
        (F (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)),
        (hbdd (r - σ * ⟪v, ν⟫_ℝ) x₀).trans (le_max_left M 0),
        (hbdd (r - σ * ⟪v, ν⟫_ℝ) (x₀ - (δ * σ) • v_perp)).trans (le_max_left M 0)]
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) hd_inv_pos,
        Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le, show -(-α + 1) = α - 1 by ring]
      field_simp [show α - 1 ≠ 0 by linarith, show -α + 1 ≠ 0 by linarith]; ring
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((abs_add_le _ _).trans (add_le_add h_ioc h_ioi)).trans_eq (by ring)) hcα_pos.le

/-- **Half-space normal-tangential stretching limit (`δ → 0⁺`)**: for bounded `(L_r, L_ξ)`-Lipschitz
`F` and `α ∈ (1, 2)`, as `δ → 0⁺`, the stretched fractional derivative
`δ ^ (α - 1) * directionalFracDeriv α v (fun y ↦ F (⟪y, ν⟫ / δ) (y - ⟪y, ν⟫ • ν))` at
`x₀ + (r * δ) • ν` converges to `directionalFracDeriv1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r`. -/
theorem tendsto_directionalFracDeriv_halfSpace_stretched {n : ℕ} {α : ℝ}
    (h1 : 1 < α) (h2 : α < 2) (r : ℝ)
    {ν x₀ : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (hx₀ : ⟪x₀, ν⟫_ℝ = 0)
    (v : EuclideanSpace ℝ (Fin n)) {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_r L_ξ : ℝ≥0} {M : ℝ}
    (hlip_r : ∀ ξ, LipschitzWith L_r (fun z ↦ F z ξ))
    (hlip_ξ : ∀ z, LipschitzWith L_ξ (F z))
    (hbdd : ∀ z ξ, |F z ξ| ≤ M) :
    Tendsto (fun δ : ℝ ↦ δ ^ (α - 1) *
        directionalFracDeriv α v (fun y ↦ F (⟪y, ν⟫_ℝ / δ) (y - ⟪y, ν⟫_ℝ • ν))
          (x₀ + (r * δ) • ν))
      (𝓝[>] 0) (𝓝 (directionalFracDeriv1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r)) := by
  set C : ℝ := ((α - 1) / Real.Gamma (2 - α)) *
    ((L_ξ : ℝ) * ‖v - ⟪v, ν⟫_ℝ • ν‖ / (2 - α) + 2 * max M 0 / (α - 1))
  have hlim0 : Tendsto (fun δ : ℝ ↦ C * δ ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (α - 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul C
  have hsub : Tendsto (fun δ : ℝ ↦ δ ^ (α - 1) *
        directionalFracDeriv α v (fun y ↦ F (⟪y, ν⟫_ℝ / δ) (y - ⟪y, ν⟫_ℝ • ν))
          (x₀ + (r * δ) • ν) -
        directionalFracDeriv1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [Real.norm_eq_abs]
    exact abs_directionalFracDeriv_halfSpace_stretched_sub_le h1 h2 hδ r hν hx₀ v hlip_r hlip_ξ
      hbdd
  simpa using hsub.add_const (directionalFracDeriv1D α ⟪v, ν⟫_ℝ (fun z ↦ F z x₀) r)

/-! ### 3. Classical `α → 2⁻` Limit -/

/-- Quantitative Taylor-Marchaud approximation bound for `directionalFracDeriv α v u x` as
`α → 2⁻`, uniform over directions `v`. -/
private theorem directionalFracDeriv_sub_fderiv_le {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (v : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    |directionalFracDeriv α v u x -
        ((α - 1) / Real.Gamma (3 - α)) * fderiv ℝ u x v| ≤
      ((2 - α) * ((α - 1) / Real.Gamma (3 - α))) *
        ((1 / (2 * (3 - α))) * (max M₂ 0 * ‖v‖ ^ 2) +
          (1 / (α - 1)) * (2 * max M₀ 0)) := by
  obtain ⟨hu_diff, hdu_c, hlip_u, hlip_du⟩ := lipschitz_of_contDiff_two hu hb₁ hb₂
  have hint := integrableOn_directionalFracIntegrand h1 h2 v hlip_u hb₀ x
  have hsplit : (∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u x s) =
      (∫ s in Set.Ioc (0 : ℝ) 1, directionalFracIntegrand α v u x s) +
        ∫ s in Set.Ioi (1 : ℝ), directionalFracIntegrand α v u x s := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  have hpow_ioc : ∫ s in Set.Ioc (0 : ℝ) 1, s ^ (1 - α) = 1 / (2 - α) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow (by linarith : (1 : ℝ) - α + 1 ≠ 0), sub_zero]
    congr 1; ring
  have hpow_int_ioc : IntegrableOn (fun s : ℝ ↦ s ^ (1 - α)) (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).1
  have htaylor : ∀ s : ℝ, 0 ≤ s →
      |(u x - u (x - s • v)) - s * fderiv ℝ u x v| ≤ (max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ 2 := by
    intro s hs
    let ρ : ℝ → ℝ := fun t ↦ (u x - u (x - t • v)) - t * fderiv ℝ u x v
    have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ ((fderiv ℝ u (x - t • v) - fderiv ℝ u x) v) t :=
      fun t ↦ by
        have h2 : HasDerivAt (fun r : ℝ ↦ u (x - r • v)) (-fderiv ℝ u (x - t • v) v) t :=
          (((hu_diff (x - t • v)).hasFDerivAt.comp_hasDerivAt t
            (by simpa using ((hasDerivAt_id t).smul_const v).const_sub x)).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [map_neg])
        have h3 : HasDerivAt (fun r : ℝ ↦ r * fderiv ℝ u x v) (fderiv ℝ u x v) t := by
          simpa using (hasDerivAt_id t).mul_const (fderiv ℝ u x v)
        exact (((h2.const_sub (u x)).fun_sub h3).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [sub_apply])
    have hcont_d : Continuous (fun t : ℝ ↦ (fderiv ℝ u (x - t • v) - fderiv ℝ u x) v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((hdu_c.comp (continuous_const.sub (continuous_id.smul continuous_const))).sub
          continuous_const)
    have hftc : ∫ t in (0 : ℝ)..s, (fderiv ℝ u (x - t • v) - fderiv ℝ u x) v = ρ s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hρ_deriv t)
        (hcont_d.intervalIntegrable 0 s), show ρ 0 = 0 by simp [ρ], sub_zero]
    rw [show (u x - u (x - s • v)) - s * fderiv ℝ u x v = ρ s from rfl, ← hftc, ← Real.norm_eq_abs]
    have h_lin_int : IntervalIntegrable (fun t : ℝ ↦ (max M₂ 0 * ‖v‖ ^ 2) * t) volume 0 s :=
      (by fun_prop : Continuous fun t : ℝ ↦ (max M₂ 0 * ‖v‖ ^ 2) * t).intervalIntegrable 0 s
    calc ‖∫ t in (0 : ℝ)..s, (fderiv ℝ u (x - t • v) - fderiv ℝ u x) v‖
        ≤ ∫ t in (0 : ℝ)..s, (max M₂ 0 * ‖v‖ ^ 2) * t :=
          intervalIntegral.norm_integral_le_of_norm_le hs (ae_of_all _ fun t ht ↦ by
            calc ‖(fderiv ℝ u (x - t • v) - fderiv ℝ u x) v‖
                ≤ dist (fderiv ℝ u (x - t • v)) (fderiv ℝ u x) * ‖v‖ := by
                  rw [dist_eq_norm]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ (max M₂ 0 * dist (x - t • v) x) * ‖v‖ :=
                  mul_le_mul_of_nonneg_right (hlip_du.dist_le_mul _ _) (norm_nonneg _)
              _ = (max M₂ 0 * ‖v‖ ^ 2) * t := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                    Real.norm_of_nonneg ht.1.le]; ring) h_lin_int
      _ = (max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ 2 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
            ((hasDerivAt_pow 2 t).const_mul (max M₂ 0 * ‖v‖ ^ 2 / 2)).congr_deriv (by ring))
              h_lin_int]; simp
  have h_near : |(∫ s in Set.Ioc (0 : ℝ) 1, directionalFracIntegrand α v u x s) -
      (1 / (2 - α)) * fderiv ℝ u x v| ≤ (1 / (2 * (3 - α))) * (max M₂ 0 * ‖v‖ ^ 2) := by
    have hfderiv_int : (1 / (2 - α)) * fderiv ℝ u x v =
        ∫ s in Set.Ioc (0 : ℝ) 1, fderiv ℝ u x v * s ^ (1 - α) := by
      rw [integral_const_mul, hpow_ioc, mul_comm]
    rw [hfderiv_int, ← integral_sub (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hpow_int_ioc.const_mul _)]
    have hrem_int : IntegrableOn (fun s : ℝ ↦ (max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ (2 - α))
        (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 - α)).1).const_mul _
    have hrem_val : ∫ s in Set.Ioc (0 : ℝ) 1, (max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ (2 - α) =
        (max M₂ 0 * ‖v‖ ^ 2 / 2) / (3 - α) := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith : (2 : ℝ) - α + 1 ≠ 0), sub_zero,
        show (2 : ℝ) - α + 1 = 3 - α by ring]; ring
    calc |∫ s in Set.Ioc (0 : ℝ) 1,
            directionalFracIntegrand α v u x s - fderiv ℝ u x v * s ^ (1 - α)|
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ (2 - α) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hrem_int
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
          have hs0 : 0 < s := hs.1
          rw [directionalFracIntegrand_def, show fderiv ℝ u x v * s ^ (1 - α) =
              (s * fderiv ℝ u x v) / s ^ α by
            rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, mul_comm s, mul_assoc,
              ← Real.rpow_one_add' hs0.le (by linarith : (1 : ℝ) + -α ≠ 0), sub_eq_add_neg],
            ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 α)]
          calc |(u x - u (x - s • v)) - s * fderiv ℝ u x v| / s ^ α
              ≤ ((max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ 2) / s ^ α :=
                div_le_div_of_nonneg_right (htaylor s hs0.le) (Real.rpow_pos_of_pos hs0 α).le
            _ = (max M₂ 0 * ‖v‖ ^ 2 / 2) * s ^ (2 - α) := by
                rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast s 2, Nat.cast_ofNat,
                  ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0, sub_eq_add_neg]
      _ = (1 / (2 * (3 - α))) * (max M₂ 0 * ‖v‖ ^ 2) := by
          rw [hrem_val]; field_simp [show 3 - α ≠ 0 by linarith]
  have h_far : |∫ s in Set.Ioi (1 : ℝ), directionalFracIntegrand α v u x s| ≤
      (1 / (α - 1)) * (2 * max M₀ 0) := by
    have htail_int : IntegrableOn (fun s : ℝ ↦ (2 * max M₀ 0) * s ^ (-α)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul _
    have htail_val : ∫ s in Set.Ioi (1 : ℝ), (2 * max M₀ 0) * s ^ (-α) =
        (2 * max M₀ 0) / (α - 1) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one,
        Real.one_rpow]
      field_simp [show α - 1 ≠ 0 by linarith, show -α + 1 ≠ 0 by linarith]; ring
    calc |∫ s in Set.Ioi (1 : ℝ), directionalFracIntegrand α v u x s|
        ≤ ∫ s in Set.Ioi (1 : ℝ), (2 * max M₀ 0) * s ^ (-α) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le htail_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 1 < s) ↦ ?_)
          have hs0 : 0 < s := zero_lt_one.trans hs
          rw [directionalFracIntegrand_def, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hs0 α), div_eq_mul_inv, ← Real.rpow_neg hs0.le]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hs0 _).le
          linarith [abs_sub (u x) (u (x - s • v)), (hb₀ x).trans (le_max_left M₀ 0),
            (hb₀ (x - s • v)).trans (le_max_left M₀ 0)]
      _ = (1 / (α - 1)) * (2 * max M₀ 0) := by rw [htail_val]; ring
  have hGamma3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG3_pos : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpref : (α - 1) / Real.Gamma (2 - α) = (2 - α) * ((α - 1) / Real.Gamma (3 - α)) := by
    rw [hGamma3]; field_simp [hG2_pos.ne', show 2 - α ≠ 0 by linarith]
  rw [directionalFracDeriv_def, hsplit]
  have hlhs_eq : ((α - 1) / Real.Gamma (2 - α)) *
      ((∫ s in Set.Ioc (0 : ℝ) 1, directionalFracIntegrand α v u x s) +
        ∫ s in Set.Ioi (1 : ℝ), directionalFracIntegrand α v u x s) -
      ((α - 1) / Real.Gamma (3 - α)) * fderiv ℝ u x v =
      ((α - 1) / Real.Gamma (2 - α)) *
        (((∫ s in Set.Ioc (0 : ℝ) 1, directionalFracIntegrand α v u x s) -
          (1 / (2 - α)) * fderiv ℝ u x v) +
          ∫ s in Set.Ioi (1 : ℝ), directionalFracIntegrand α v u x s) := by
    rw [hpref]; field_simp [hG3_pos.ne', show 2 - α ≠ 0 by linarith]; ring
  rw [hlhs_eq, abs_mul, abs_of_pos (div_pos (by linarith) hG2_pos), hpref]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h_near h_far))
    (mul_pos (by linarith) (div_pos (by linarith) hG3_pos)).le

private theorem tendsto_alpha_sub_one_div_gamma_three_sub :
    Tendsto (fun α : ℝ ↦ (α - 1) / Real.Gamma (3 - α)) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
  have hΓ1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[<] (2 : ℝ)) (𝓝 (2 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hid.sub_const (1 : ℝ)
  have hden : Tendsto (fun α : ℝ ↦ Real.Gamma (3 - α)) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun α : ℝ ↦ (3 : ℝ) - α) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
      simpa [show (3 : ℝ) - 2 = 1 by norm_num] using (tendsto_const_nhds (x := (3 : ℝ))).sub hid
    simpa [Function.comp_def, Real.Gamma_one] using hΓ1.tendsto.comp h1
  have hdiv := Filter.Tendsto.div hnum hden one_ne_zero
  rwa [div_one] at hdiv

private theorem tendsto_alpha_two_err (A B : ℝ) :
    Tendsto (fun α : ℝ ↦
      ((2 - α) * ((α - 1) / Real.Gamma (3 - α))) *
        ((1 / (2 * (3 - α))) * A + (1 / (α - 1)) * B)) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[<] (2 : ℝ)) (𝓝 (2 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2_sub : Tendsto (fun α : ℝ ↦ (2 : ℝ) - α) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hid
  have h3_sub : Tendsto (fun α : ℝ ↦ 2 * ((3 : ℝ) - α)) (𝓝[<] (2 : ℝ)) (𝓝 2) := by
    simpa [show 2 * ((3 : ℝ) - 2) = 2 by norm_num] using
      ((tendsto_const_nhds (x := (3 : ℝ))).sub hid).const_mul 2
  have ha_sub : Tendsto (fun α : ℝ ↦ α - (1 : ℝ)) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hid.sub_const (1 : ℝ)
  have hbracket : Tendsto (fun α : ℝ ↦ (1 / (2 * (3 - α))) * A + (1 / (α - 1)) * B) (𝓝[<] (2 : ℝ))
      (𝓝 ((1 / 2) * A + (1 / 1) * B)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).div h3_sub two_ne_zero).mul_const A).add
      (((tendsto_const_nhds (x := (1 : ℝ))).div ha_sub one_ne_zero).mul_const B)
  simpa using (h2_sub.mul tendsto_alpha_sub_one_div_gamma_three_sub).mul hbracket

/-- **Classical `α → 2⁻` limit for `directionalFracDeriv`**: for bounded `C²` `u` with bounded
first and second derivatives, as `α → 2⁻`,
`directionalFracDeriv α v u x → ⟪∇ u x, v⟫_ℝ`. -/
theorem tendsto_directionalFracDeriv_nhdsLT_two {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun α : ℝ ↦ directionalFracDeriv α v u x)
      (𝓝[<] (2 : ℝ)) (𝓝 ⟪∇ u x, v⟫_ℝ) := by
  have hu_diff : DifferentiableAt ℝ u x := (hu.differentiable (by norm_num)) x
  have hgrad : fderiv ℝ u x v = ⟪∇ u x, v⟫_ℝ := by
    rw [hu_diff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  rw [← hgrad]
  have hdiff_zero : Tendsto (fun α : ℝ ↦ directionalFracDeriv α v u x -
      ((α - 1) / Real.Gamma (3 - α)) * fderiv ℝ u x v) (𝓝[<] 2) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_alpha_two_err (max M₂ 0 * ‖v‖ ^ 2) (2 * max M₀ 0))
    have h_ioo : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[<] (2 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_lt_two)) self_mem_nhdsWithin
    filter_upwards [h_ioo] with α ⟨h1, h2⟩
    rw [Real.norm_eq_abs]
    exact directionalFracDeriv_sub_fderiv_le h1 h2 v hu hb₀ hb₁ hb₂ x
  have hmain := hdiff_zero.add
    (tendsto_alpha_sub_one_div_gamma_three_sub.mul_const (fderiv ℝ u x v))
  rw [zero_add, one_mul] at hmain
  exact hmain.congr fun α ↦ sub_add_cancel _ _

/-- **Classical `α → 2⁻` limit for `meerschaertGrad`**: for `1 ≤ n` and bounded `C²` `u` with
bounded first and second derivatives, as `α → 2⁻`,
`meerschaertGrad α u x → (sphereArea n / n) • ∇ u x`. -/
theorem tendsto_meerschaertGrad_nhdsLT_two {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun α : ℝ ↦ meerschaertGrad α u x)
      (𝓝[<] (2 : ℝ)) (𝓝 ((sphereArea n / (n : ℝ)) • ∇ u x)) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  set K₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right _ _⟩
  have hlip_u : LipschitzWith K₁ u :=
    lipschitzWith_of_nnNorm_fderiv_le hu_diff fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hb₁ y).trans (le_max_left _ _)
  have htarget_eq : ((sphereArea n / (n : ℝ)) • ∇ u x) =
      sphereFirstMoment (fun v : UnitSphere n ↦ ⟪∇ u x, v.1⟫_ℝ) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hint_lin : Integrable (fun v : UnitSphere n ↦ ⟪∇ u x, v.1⟫_ℝ) (sphereMeasure n) :=
      integrable_sphere_of_continuous (continuous_const.inner continuous_subtype_val)
    rw [inner_sphereFirstMoment hint_lin w, inner_smul_left, RCLike.conj_to_real]
    have hcongr : (∫ v : UnitSphere n, ⟪∇ u x, v.1⟫_ℝ * ⟪v.1, w⟫_ℝ ∂sphereMeasure n) =
        ∫ v : UnitSphere n, ⟪v.1, ∇ u x⟫_ℝ * ⟪v.1, w⟫_ℝ ∂sphereMeasure n :=
      integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [real_inner_comm])
    rw [hcongr, integral_sphere_inner_mul_inner hn (∇ u x) w]
  let V : EuclideanSpace ℝ (Fin n) := (sphereArea n / (n : ℝ)) • ∇ u x
  have herr : Tendsto (fun α : ℝ ↦
      sphereArea n * (((2 - α) * ((α - 1) / Real.Gamma (3 - α))) *
        ((1 / (2 * (3 - α))) * (max M₂ 0 * 1 ^ 2) +
          (1 / (α - 1)) * (2 * max M₀ 0)))) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    have h0 := (tendsto_alpha_two_err (max M₂ 0 * 1 ^ 2) (2 * max M₀ 0)).const_mul (sphereArea n)
    rwa [mul_zero] at h0
  have hdiff_zero : Tendsto (fun α : ℝ ↦
      meerschaertGrad α u x - ((α - 1) / Real.Gamma (3 - α)) • V) (𝓝[<] 2) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    have h_ioo : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[<] (2 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_lt_two)) self_mem_nhdsWithin
    filter_upwards [h_ioo] with α ⟨h1, h2⟩
    have hfderiv_grad : ∀ v : UnitSphere n, fderiv ℝ u x v.1 = ⟪∇ u x, v.1⟫_ℝ := fun v ↦ by
      rw [(hu_diff x).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    have hV_eq : ((α - 1) / Real.Gamma (3 - α)) • V =
        ∫ v : UnitSphere n, (((α - 1) / Real.Gamma (3 - α)) * fderiv ℝ u x v.1) • v.1
          ∂sphereMeasure n := by
      dsimp only [V]
      rw [htarget_eq, sphereFirstMoment_def, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [smul_smul, hfderiv_grad v]
    have hint1 : Integrable (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 u x • v.1)
        (sphereMeasure n) :=
      integrable_sphere_of_continuous
        ((continuous_directionalFracDeriv_sphere h1 h2 hlip_u hb₀ x).smul continuous_subtype_val)
    have hint2 : Integrable (fun v : UnitSphere n ↦
        (((α - 1) / Real.Gamma (3 - α)) * fderiv ℝ u x v.1) • v.1) (sphereMeasure n) :=
      integrable_sphere_of_continuous
        (((continuous_const.mul ((fderiv ℝ u x).continuous.comp continuous_subtype_val))).smul
          continuous_subtype_val)
    rw [meerschaertGrad_def, sphereFirstMoment_def, hV_eq, ← integral_sub hint1 hint2]
    set E_α : ℝ := ((2 - α) * ((α - 1) / Real.Gamma (3 - α))) *
      ((1 / (2 * (3 - α))) * (max M₂ 0 * 1 ^ 2) + (1 / (α - 1)) * (2 * max M₀ 0))
    calc ‖∫ v : UnitSphere n,
            (directionalFracDeriv α v.1 u x • v.1 -
              (((α - 1) / Real.Gamma (3 - α)) * fderiv ℝ u x v.1) • v.1) ∂sphereMeasure n‖
        ≤ ∫ _ : UnitSphere n, E_α ∂sphereMeasure n := by
          refine norm_integral_le_of_norm_le (integrable_const E_α) (ae_of_all _ fun v ↦ ?_)
          rw [← sub_smul, norm_smul, mem_sphere_zero_iff_norm.mp v.2, mul_one, Real.norm_eq_abs]
          have hle := directionalFracDeriv_sub_fderiv_le h1 h2 v.1 hu hb₀ hb₁ hb₂ x
          rwa [mem_sphere_zero_iff_norm.mp v.2] at hle
      _ = sphereArea n * E_α := by
          rw [integral_const, smul_eq_mul, ← sphereArea_def]
  have hmain := hdiff_zero.add (tendsto_alpha_sub_one_div_gamma_three_sub.smul_const V)
  rw [zero_add, one_smul] at hmain
  exact hmain.congr fun α ↦ sub_add_cancel _ _

end KineticTransport
