/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.DiffuseLebesgue

import PaperLib.Analysis.NonlinearPotentialPDE.CapacityCutoffs
import PaperLib.Analysis.NonlinearPotentialPDE.EssentialLiminf

/-!
# Diffuse Quasi-Everywhere Identification and Essential Lower Semicontinuity

This module proves that every nonnegative renormalized $p$-Laplace solution ($1 < p \le N$) on a
bounded open domain $\Omega \subseteq \mathbb{R}^N$ agrees $\sigma$-almost everywhere on $\Omega$
with its essential lower-semicontinuous representative `Ω.indicator (essLiminfOn Ω v)` for every
finite $p$-capacity diffuse measure $\sigma$ on $\Omega$, yielding quasi-everywhere invariance of
`IsRenormalizedPLaplaceSol` and essential lower semicontinuity of the representative.

## Main declarations

* `TauCeti.PDE.ae_eq_essLiminfOn_of_isPCapDiffuseOn`: $\sigma$-a.e. identification
  `v =ᵐ[σ.restrict Ω] Ω.indicator (essLiminfOn Ω v)` for nonnegative renormalized $p$-Laplace
  solutions ($1 < p \le N$).
* `TauCeti.PDE.isRenormalizedPLaplaceSol_essLiminfOn_of_sol`: renormalized solution invariance
  when replacing `v` by `Ω.indicator (essLiminfOn Ω v)`.
* `TauCeti.PDE.isEssLowerSemicontinuousOn_indicator_essLiminfOn`: essential lower semicontinuity
  on $\Omega$ of `Ω.indicator (essLiminfOn Ω v)`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Subsolution Moser Estimate and Diffuse Quasi-Everywhere Identification -/

section DiffuseQuasiEverywhere

variable {N : ℕ}

private lemma ofReal_setAverage_ball_eq {x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : IntegrableOn F (Metric.ball x r) volume)
    (hFnn : ∀ y, 0 ≤ F y) :
    ENNReal.ofReal (⨍ y in Metric.ball x r, F y ∂volume) =
      ⨍⁻ y in Metric.ball x r, ‖F y‖ₑ ∂volume := by
  rw [setAverage_eq, smul_eq_mul, Measure.real,
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos
      (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hFnn),
    setLAverage_eq, ENNReal.div_eq_inv_mul]
  congr 1; exact lintegral_congr fun y ↦ (Real.eNorm_eq_ofReal (hFnn y)).symm

private lemma symmTruncEReal_nonneg_of_nonneg {m : ℝ} (hm : 0 ≤ m) {z : EReal}
    (hz : (0 : EReal) ≤ z) : 0 ≤ symmTruncEReal m z := by
  cases z with
  | bot => exact absurd hz (not_le.mpr (EReal.bot_lt_coe 0))
  | top => simpa using hm
  | coe s =>
    simp only [symmTruncEReal_coe, symmTrunc_def]
    exact (le_min hm (EReal.coe_nonneg.mp hz)).trans (le_max_right _ _)

private lemma symmTruncEReal_coe_le_self {m : ℝ} (hm : 0 ≤ m) {z : EReal}
    (hz : (0 : EReal) ≤ z) : (symmTruncEReal m z : EReal) ≤ z := by
  cases z with
  | bot => exact absurd hz (not_le.mpr (EReal.bot_lt_coe 0))
  | top => exact le_top
  | coe s =>
    simp only [symmTruncEReal_coe, symmTrunc_def, EReal.coe_le_coe_iff]
    exact max_le (by linarith [EReal.coe_nonneg.mp hz]) (min_le_right m s)

/-- Subsolution Caccioppoli inequality for `f = max (M - T_m(u)) 0` against `η ^ Nat.ceil p`. -/
private theorem subsolution_caccioppoli_local {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {m M α : ℝ} (hm : 0 < m) (hM : 0 < M) (hα : 1 < α)
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ₂ : ℝ} (hBΩ : Metric.ball x₀ ρ₂ ⊆ Ω)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball x₀ ρ₂) :
    let n := Nat.ceil p
    ∫ x in Metric.ball x₀ ρ₂,
        η x ^ n * (max (M - symmTruncEReal m (u x)) 0) ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume ≤
      (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) *
        ∫ x in Metric.ball x₀ ρ₂,
          (max (M - symmTruncEReal m (u x)) 0) ^ (α - 1 + p) * ‖gradient η x‖ ^ p ∂volume := by
  intro n
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hn1 : 1 < n := by exact_mod_cast hp1.trans_le (Nat.le_ceil p)
  have hn_ne : n ≠ 0 := by omega
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal m (u x)
  set gw := gradTrunc m
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (M - w x) 0
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ ρ₂ := (tsupport_pow_le hn_ne).trans hηB
  set Φ := subPosPow M α
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ηn x * Φ (w x)
  set gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (ηn x * deriv Φ (w x)) • gw x + Φ (w x) • gradient ηn x
  have hφ_wdg : HasWeakDirichletGrad p Ω φ gφ := by
    simpa only [gφ, smul_smul] using
      (hsol.gradTrunc_wdg m hm).mul_comp_contDiff_of_tsupport hp1.le hΩ.measurableSet
        (hη.pow n) (hasCompactSupport_pow_of_ne_zero hηc hn_ne) (hηn_B.trans hBΩ)
        (contDiff_subPosPow hM hα) (by positivity) (abs_deriv_subPosPow_le hM hα)
  have hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C := ⟨M ^ α + α * M ^ (α - 1) * m, fun x ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hη01 x).1 n), abs_of_nonneg (subPosPow_nonneg hM hα _)]
    exact (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
      (subPosPow_le_of_abs_le hM hα hm.le (abs_symmTruncEReal_le hm.le (u x)))
      (subPosPow_nonneg hM hα _) zero_le_one).trans_eq (one_mul _)⟩
  have hsup_B : 0 ≤ ∫ x in Metric.ball x₀ ρ₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume := by
    have hsup := hsol.supersol m hm φ gφ hφ_wdg hφ_bdd fun x _ ↦
      mul_nonneg (pow_nonneg (hη01 x).1 n) (subPosPow_nonneg hM hα (w x))
    have heq : ∫ x in Ω, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume =
        ∫ x in Metric.ball x₀ ρ₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume := by
      rw [← inter_eq_right.mpr hBΩ, ← setIntegral_indicator measurableSet_ball]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
      by_cases hxB : x ∈ Metric.ball x₀ ρ₂
      · rw [indicator_of_mem hxB]
      · rw [indicator_of_notMem hxB]
        have hnot : x ∉ tsupport ηn := fun h ↦ hxB (hηn_B h)
        have h1 : ηn x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have h2 : gradient ηn x = 0 := by
          rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h),
            map_zero]
        simp [gφ, indicator_of_mem hxΩ, h1, h2]
    linarith
  have hgw_int : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) (Metric.ball x₀ ρ₂) volume :=
    (show IntegrableOn (fun x ↦ ‖gw x‖ ^ p) Ω volume by
      change Integrable _ (volume.restrict Ω)
      simpa [ENNReal.toReal_ofReal hp0.le] using
        (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg m hm)).2.2.1.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mono_set hBΩ
  have hf_m : Measurable f :=
    (measurable_const.sub ((continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas)).max
      measurable_const
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hu_nn_B : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), (0 : EReal) ≤ u x :=
    ae_mono (Measure.restrict_mono hBΩ le_rfl) hsol.u_nonneg_vol
  have hf_bdd_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), 0 ≤ w x ∧ f x ≤ M :=
    hu_nn_B.mono fun x hx0 ↦
      ⟨symmTruncEReal_nonneg_of_nonneg hm.le hx0,
        max_le (by linarith [symmTruncEReal_nonneg_of_nonneg hm.le hx0]) hM.le⟩
  have hLHS_int : IntegrableOn (fun x ↦ η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)
      (Metric.ball x₀ ρ₂) volume :=
    (hgw_int.const_mul (M ^ (α - 1))).mono'
      ((((hη.continuous.pow n).measurable.mul (hf_m.pow_const (α - 1))).aestronglyMeasurable
        |>.restrict).mul hgw_int.aestronglyMeasurable) (hf_bdd_ae.mono fun x ⟨_, hfx⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
          (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (norm_nonneg _) p))]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
          (Real.rpow_le_rpow (le_max_right _ _) hfx (sub_pos.mpr hα).le)
          (Real.rpow_nonneg (le_max_right _ _) _) zero_le_one).trans_eq (one_mul _))
          (Real.rpow_nonneg (norm_nonneg _) p))
  have hRHS_int : IntegrableOn (fun x ↦ f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)
      (Metric.ball x₀ ρ₂) volume := by
    obtain ⟨M₁, hM₁⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
    refine (integrableOn_const (C := M ^ (α - 1 + p) * (max M₁ 0) ^ p)
      measure_ball_lt_top.ne).mono'
      (((hf_m.pow_const (α - 1 + p)).mul
        (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable.restrict)
      (hf_bdd_ae.mono fun x ⟨_, hfx⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
          (Real.rpow_nonneg (norm_nonneg _) p))]
        exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hfx (by linarith))
          (Real.rpow_le_rpow (norm_nonneg _) ((hM₁ x).trans (le_max_left M₁ 0)) hp0.le)
          (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hM.le _))
  have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)),
      ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ≤
        -((α / 2) * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)) +
          (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
            (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p) := by
    filter_upwards [hf_bdd_ae, ae_restrict_mem measurableSet_ball] with x ⟨hw0, _⟩ hxB
    have hsplit : ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ =
        -(α * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)) +
          ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * ⟪pLaplaceVec p (gw x), gradient η x⟫_ℝ := by
      simp only [gφ, indicator_of_mem (hBΩ hxB), inner_add_right, real_inner_smul_right,
        inner_pLaplaceVec_self hp1, subPosPow_eq_of_nonneg hα hw0,
        (hasDerivAt_subPosPow hM hα (w x)).deriv, subPosPowDeriv_eq_of_nonneg hα hw0,
        gradient_pow_apply hη n x, smul_smul, ηn, Φ]; ring
    have hcs : ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * ⟪pLaplaceVec p (gw x), gradient η x⟫_ℝ ≤
        ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) :=
      mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by rw [norm_pLaplaceVec hp1])))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1)))
          (Real.rpow_nonneg (le_max_right _ _) α))
    set A := η x ^ ((n : ℝ) / p) * f x ^ ((α - 1) / p) * ‖gw x‖
    set B := ((n : ℝ) / p) * f x ^ ((α - 1 + p) / p) * ‖gradient η x‖
    have hY := young_p_absorb hp1
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _))
        (norm_nonneg _)) hα0 (A := A) (B := B)
    have hAB : ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) ≤
        p * A ^ (p - 1) * B := by
      have hf_eq : f x ^ ((α - 1) * (p - 1) / p) * f x ^ ((α - 1 + p) / p) = f x ^ α := by
        rcases eq_or_lt_of_le (le_max_right (M - w x) 0) with hf0 | hfpos
        · change 0 = f x at hf0
          rw [← hf0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
            Real.zero_rpow hα0.ne', mul_zero]
        · change 0 < f x at hfpos
          rw [← Real.rpow_add hfpos]; congr 1; field_simp [hp0.ne']; ring
      have hprod : p * A ^ (p - 1) * B =
          ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) * f x ^ α) *
            (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by
        dsimp only [A, B]
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
            (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg (le_max_right _ _) _),
          ← Real.rpow_mul (le_max_right _ _),
          show (α - 1) / p * (p - 1) = (α - 1) * (p - 1) / p by ring]
        calc p * ((η x ^ ((n : ℝ) / p)) ^ (p - 1) * f x ^ ((α - 1) * (p - 1) / p) *
                ‖gw x‖ ^ (p - 1)) * (((n : ℝ) / p) * f x ^ ((α - 1 + p) / p) * ‖gradient η x‖)
            = (n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
                (f x ^ ((α - 1) * (p - 1) / p) * f x ^ ((α - 1 + p) / p)) *
                (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by field_simp [hp0.ne']
          _ = _ := by rw [hf_eq]
      rw [hprod]; have := rpow_nat_pred_le_ceil_div hp1 (hη01 x).1 (hη01 x).2; gcongr
    have hApow : A ^ p = η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p := by
      dsimp only [A]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
          (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg (le_max_right _ _) _),
        ← Real.rpow_mul (hη01 x).1, ← Real.rpow_mul (le_max_right _ _),
        div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    have hBpow : B ^ p = ((n : ℝ) / p) ^ p * (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p) := by
      dsimp only [B]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _))
          (norm_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_max_right _ _) _),
        ← Real.rpow_mul (le_max_right _ _), div_mul_cancel₀ _ hp0.ne']; ring
    rw [hApow, hBpow] at hY; linarith
  have hL1 : IntegrableOn (fun x ↦ -((α / 2) * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)))
      (Metric.ball x₀ ρ₂) volume := (hLHS_int.const_mul (α / 2)).neg
  have hR1 : IntegrableOn (fun x ↦ (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
      (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)) (Metric.ball x₀ ρ₂) volume :=
    hRHS_int.const_mul _
  have hrhs_int : IntegrableOn (fun x ↦ -((α / 2) * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)) +
      (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
        (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)) (Metric.ball x₀ ρ₂) volume := hL1.add hR1
  have hint_le := integral_mono_ae
    ((integrableOn_inner_pLaplace_wdg hp1 (hsol.gradTrunc_wdg m hm) hφ_wdg).mono_set hBΩ)
    hrhs_int hpt
  rw [integral_add hL1 hR1, integral_neg, integral_const_mul, integral_const_mul] at hint_le
  have hconst : (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p / (α / 2) =
      2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p := by
    rw [Real.div_rpow (by positivity) hα0.le, Real.mul_rpow zero_le_two (sub_pos.mpr hp1).le]
    have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
      rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
    have hαp : α ^ (p - 1) * α = α ^ p := by
      rw [← Real.rpow_add_one hα0.ne']; congr 1; ring
    field_simp [hα0.ne', (Real.rpow_pos_of_pos hα0 (p - 1)).ne']; rw [← h2p, ← hαp]; ring
  calc ∫ x in Metric.ball x₀ ρ₂, η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p ∂volume
      ≤ ((2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
          ∫ x in Metric.ball x₀ ρ₂, f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p ∂volume) / (α / 2) :=
        (le_div_iff₀' (half_pos hα0)).mpr (by linarith)
    _ = _ := by rw [← hconst]; ring

/-- Subsolution Moser `L^{2p} → L^∞` estimate for `max (M - T_m(u)) 0` on balls `B(x₀, 2r) ⊆ Ω`.
-/
private theorem exists_subsolution_moser_const_local [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {m M : ℝ}, 0 < m → 0 < M →
            ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
              Metric.ball x₀ (2 * r) ⊆ Ω →
              ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)),
                ENNReal.ofReal (max (M - symmTruncEReal m (u y)) 0) ≤
                  ENNReal.ofReal C *
                    (⨍⁻ z in Metric.ball x₀ (2 * r),
                      ENNReal.ofReal (max (M - symmTruncEReal m (u z)) 0) ^ (2 * p) ∂volume) ^
                        (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ := sobolevGain N p; have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  obtain ⟨c_η, hc_η, hcutoff⟩ := exists_smooth_radial_cutoff N
  obtain ⟨C_S, hC_S, hsob⟩ := sobolev_ball_mul_comp (N := N) hp1 hpN
  set n : ℕ := Nat.ceil p
  have hn1 : 1 < n := by exact_mod_cast hp1.trans_le (Nat.le_ceil p)
  have hn_ne : n ≠ 0 := by omega
  set C_cac : ℝ := 2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * (2 / p) ^ p
  set A₀ : ℝ := max 1 (2 ^ ((N : ℝ) / (κ * p)) * C_S * 2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * c_η)
  refine ⟨(A₀ * 4) ^ (p * κ / ((2 * p) * (κ - 1))) * 2 ^ (p * κ / ((2 * p) * (κ - 1) ^ 2)),
    by positivity, ?_⟩
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol m M hm hM x₀ r hr hB2Ω
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal m (u x)
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (M - w x) 0
  set F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hf_m : Measurable f :=
    (measurable_const.sub ((continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas)).max
      measurable_const
  have hstep : ∀ {ρ₁ ρ₂ γ : ℝ}, (2 * r) / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 2 * r → 2 * p ≤ γ →
      (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * γ)) ≤
        ENNReal.ofReal ((A₀ * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / γ) :=
      fun {ρ₁ ρ₂ γ} hlo h12 hhi hγ ↦ by
    have hρ₁ : 0 < ρ₁ := by linarith
    have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
    have hγ0 : 0 < γ := by linarith
    have hB₂Ω : Metric.ball x₀ ρ₂ ⊆ Ω := (Metric.ball_subset_ball hhi).trans hB2Ω
    set q : ℝ := γ / p
    have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp0]; linarith
    have hq0 : 0 < q := zero_lt_one.trans hq1
    set α : ℝ := γ - p + 1
    have hα1 : 1 < α := by dsimp only [α]; linarith
    have hα0 : 0 < α := zero_lt_one.trans hα1
    obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ := hcutoff x₀ hρ₁.le h12
    have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
    set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
    have hηn_B : tsupport ηn ⊆ Metric.ball x₀ ρ₂ := (tsupport_pow_le hn_ne).trans hηB
    have hsob_q := hsob hΩ.measurableSet hρ₂ (hsol.gradTrunc_wdg m hm) (hη_cd.pow n)
      (hasCompactSupport_pow_of_ne_zero hηc hn_ne) hηn_B (hηn_B.trans hB₂Ω)
      (contDiff_subPosPow hM hq1) (by positivity) (abs_deriv_subPosPow_le hM hq1)
    have hcac : ∫ x in Metric.ball x₀ ρ₂, η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume ≤
        (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) *
          ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume := by
      have hc := subsolution_caccioppoli_local hp1 hΩ hsol hm hM hα1 hB₂Ω hη_cd hηc hη01 hηB
      simpa only [show α - 1 + p = γ by dsimp only [α]; ring] using hc
    have hu_nn_B2 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), (0 : EReal) ≤ u x :=
      ae_mono (Measure.restrict_mono hB₂Ω le_rfl) hsol.u_nonneg_vol
    have hw_nn_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), 0 ≤ w x :=
      hu_nn_B2.mono fun _ ↦ symmTruncEReal_nonneg_of_nonneg hm.le
    have h1_le : (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume) ^
            (1 / (κ * p)) := by
      have havg_eq : ⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume =
          ⨍⁻ x in Metric.ball x₀ ρ₁, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume := by
        rw [setLAverage_eq, setLAverage_eq]; congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Metric.ball_subset_ball h12.le) le_rfl)
          hw_nn_ae, ae_restrict_mem measurableSet_ball] with x hw0 hx1
        rw [show ηn x = 1 by simp [ηn, hη_one x (Metric.ball_subset_closedBall hx1)], one_mul,
          subPosPow_eq_of_nonneg hq1 hw0,
          Real.eNorm_eq_ofReal (Real.rpow_nonneg (le_max_right _ _) q),
          ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hq0.le, ← ENNReal.rpow_mul,
          show q * (κ * p) = κ * γ by dsimp only [q]; field_simp [hp0.ne']]
      rw [havg_eq]
      refine (ENNReal.rpow_le_rpow (setLAverage_ball_mono_radius (x₀ := x₀) hρ₁ h12.le _)
        (by positivity)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_natCast (ρ₂ / ρ₁) N, ← Real.rpow_mul (by positivity), mul_one_div]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
        (by rw [div_le_iff₀ hρ₁]; linarith) (by positivity))) le_rfl
    have hgrad_le : ∫⁻ x in Metric.ball x₀ ρ₂,
        ‖Ω.indicator (fun x ↦ (ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x +
          subPosPow M q (w x) • gradient ηn x) x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
          ∫⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume := by
      have hpt_g : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)),
          ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
            subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ≤
          ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
            (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p))) := by
        filter_upwards [hw_nn_ae, ae_restrict_mem measurableSet_ball] with x hw0 hx2
        rw [indicator_of_mem (hB₂Ω hx2), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        refine ENNReal.ofReal_le_ofReal (((Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
          hp0.le).trans (rpow_add_le_two_rpow hp0.le (norm_nonneg _) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg zero_le_two p)))
        · have hf0 : 0 ≤ f x := le_max_right _ _
          have hd : |deriv (subPosPow M q) (w x)| = q * f x ^ (q - 1) := by
            rw [(hasDerivAt_subPosPow hM hq1 (w x)).deriv, subPosPowDeriv_eq_of_nonneg hq1 hw0,
              abs_neg, abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hf0 _))]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hη01 x).1 n), hd,
            Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 n)
              (mul_nonneg hq0.le (Real.rpow_nonneg hf0 _))) (norm_nonneg _),
            Real.mul_rpow (pow_nonneg (hη01 x).1 n)
              (mul_nonneg hq0.le (Real.rpow_nonneg hf0 _)),
            Real.mul_rpow hq0.le (Real.rpow_nonneg hf0 _),
            ← Real.rpow_mul hf0,
            show (q - 1) * p = α - 1 by dsimp only [q, α]; field_simp [hp0.ne']; ring]
          have hηnp : (η x ^ n) ^ p ≤ η x ^ n := by
            rcases eq_or_lt_of_le (pow_nonneg (hη01 x).1 n) with h0 | hpos
            · rw [← h0, Real.zero_rpow hp0.ne']
            · exact (Real.rpow_le_rpow_of_exponent_ge hpos
                (pow_le_one₀ (hη01 x).1 (hη01 x).2) hp1.le).trans_eq (Real.rpow_one _)
          calc (η x ^ n) ^ p * (q ^ p * f x ^ (α - 1)) * ‖gradTrunc m x‖ ^ p
              ≤ η x ^ n * (q ^ p * f x ^ (α - 1)) * ‖gradTrunc m x‖ ^ p :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hηnp
                    (mul_nonneg (Real.rpow_nonneg hq0.le p) (Real.rpow_nonneg hf0 (α - 1))))
                  (Real.rpow_nonneg (norm_nonneg (gradTrunc m x)) p)
            _ = q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) := by ring
        · have hf0 : 0 ≤ f x := le_max_right _ _
          rw [subPosPow_eq_of_nonneg hq1 hw0, gradient_pow_apply hη_cd n x, smul_smul, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hf0 q)
              (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))]
          have hle1 : η x ^ (n - 1) ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
          have hnorm_le : f x ^ q * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖ ≤
              (n : ℝ) * f x ^ q * ‖gradient η x‖ := by
            nlinarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hf0 q)
              (Nat.cast_nonneg n)) (norm_nonneg (gradient η x))]
          refine (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hf0 q)
            (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1)))) (norm_nonneg _))
            hnorm_le hp0.le).trans_eq ?_
          rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg n)
              (Real.rpow_nonneg hf0 q)) (norm_nonneg _),
            Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hf0 q),
            ← Real.rpow_mul hf0,
            show q * p = γ by dsimp only [q]; field_simp [hp0.ne']]; ring
      have hgw_int : IntegrableOn (fun x ↦ ‖gradTrunc m x‖ ^ p) (Metric.ball x₀ ρ₂) volume :=
        (show IntegrableOn (fun x ↦ ‖gradTrunc m x‖ ^ p) Ω volume by
          change Integrable _ (volume.restrict Ω)
          simpa [ENNReal.toReal_ofReal hp0.le] using
            (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg m hm)).2.2.1.integrable_norm_rpow
              (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mono_set hB₂Ω
      have hf_le_M : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), f x ≤ M :=
        hw_nn_ae.mono fun _ hx ↦ max_le (by linarith) hM.le
      have hI1_int : IntegrableOn (fun x ↦ η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p)
          (Metric.ball x₀ ρ₂) volume :=
        (hgw_int.const_mul (M ^ (α - 1))).mono'
          ((((hη_cd.continuous.pow n).measurable.mul (hf_m.pow_const (α - 1))).aestronglyMeasurable
            |>.restrict).mul hgw_int.aestronglyMeasurable) (hf_le_M.mono fun x hfx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
              (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (norm_nonneg _) p))]
            exact mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
              (Real.rpow_le_rpow (le_max_right _ _) hfx (sub_pos.mpr hα1).le)
              (Real.rpow_nonneg (le_max_right _ _) _) zero_le_one).trans_eq (one_mul _))
              (Real.rpow_nonneg (norm_nonneg _) p))
      have hgη_cont : Continuous (gradient η) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv one_ne_zero)
      have hI2_int : IntegrableOn (fun x ↦ f x ^ γ * ‖gradient η x‖ ^ p)
          (Metric.ball x₀ ρ₂) volume :=
        (integrableOn_const (C := M ^ γ * (c_η / (ρ₂ - ρ₁)) ^ p) measure_ball_lt_top.ne).mono'
          (((hf_m.pow_const γ).mul (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable
            |>.restrict) (hf_le_M.mono fun x hfx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
              (Real.rpow_nonneg (norm_nonneg _) p))]
            exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hfx hγ0.le)
              (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
              (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hM.le _))
      have hFγ_int : IntegrableOn (fun x ↦ f x ^ γ) (Metric.ball x₀ ρ₂) volume :=
        (integrableOn_const (C := M ^ γ) measure_ball_lt_top.ne).mono'
          (hf_m.pow_const γ).aestronglyMeasurable.restrict (hf_le_M.mono fun x hfx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
            exact Real.rpow_le_rpow (le_max_right _ _) hfx hγ0.le)
      have hI2_le : ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume ≤
          (c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume := by
        rw [← integral_const_mul]
        exact integral_mono hI2_int (hFγ_int.const_mul _) fun x ↦ by
          rw [mul_comm ((c_η / (ρ₂ - ρ₁)) ^ p)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
            (Real.rpow_nonneg (le_max_right _ _) γ)
      have hq_cac : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) ≤ C_cac := by
        have hqp_le : (q / α) ^ p ≤ (2 / p) ^ p := Real.rpow_le_rpow (by positivity)
          (by dsimp only [q, α]; rw [div_div, div_le_div_iff₀ (mul_pos hp0 hα0) hp0]; nlinarith)
          hp0.le
        rw [Real.div_rpow hq0.le hα0.le] at hqp_le; dsimp only [C_cac]
        rw [show q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) =
          2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * (q ^ p / α ^ p) by ring]
        exact mul_le_mul_of_nonneg_left hqp_le (by positivity)
      have hsum_real : ∫ x in Metric.ball x₀ ρ₂,
          2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
            (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p)) ∂volume ≤
          2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
            ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume := by
        rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
          integral_const_mul, integral_const_mul]
        have hI2_nn : 0 ≤ ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume :=
          integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (le_max_right _ _) γ)
            (Real.rpow_nonneg (norm_nonneg _) p)
        have h1 : q ^ p * ∫ x in Metric.ball x₀ ρ₂,
              η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume ≤
            C_cac * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume :=
          (mul_le_mul_of_nonneg_left hcac (by positivity)).trans
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq_cac hI2_nn)
        have h2 : 2 ^ p * (q ^ p * ∫ x in Metric.ball x₀ ρ₂,
            η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume +
            (n : ℝ) ^ p * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume) ≤
            2 ^ p * (C_cac + (n : ℝ) ^ p) *
              ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume := by
          nlinarith [Real.rpow_nonneg zero_le_two p]
        exact h2.trans ((mul_le_mul_of_nonneg_left hI2_le (by positivity)).trans_eq (by ring))
      have htot_int : IntegrableOn (fun x ↦
          2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
            (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p))) (Metric.ball x₀ ρ₂) volume :=
        ((hI1_int.const_mul _).add (hI2_int.const_mul _)).const_mul _
      have htot_nn : ∀ x, 0 ≤ 2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) *
          ‖gradTrunc m x‖ ^ p) + (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p)) := fun x ↦
        mul_nonneg (Real.rpow_nonneg zero_le_two p) (add_nonneg
          (mul_nonneg (Real.rpow_nonneg hq0.le p) (mul_nonneg (mul_nonneg
            (pow_nonneg (hη01 x).1 n) (Real.rpow_nonneg (le_max_right _ _) (α - 1)))
            (Real.rpow_nonneg (norm_nonneg _) p)))
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
            (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) γ)
              (Real.rpow_nonneg (norm_nonneg _) p))))
      refine (lintegral_mono_ae hpt_g).trans ((ofReal_integral_eq_lintegral_ofReal htot_int
        (Eventually.of_forall htot_nn)).symm.le.trans
        ((ENNReal.ofReal_le_ofReal hsum_real).trans_eq ?_))
      rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hFγ_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) γ)]
      congr 1; exact lintegral_congr fun x ↦
        (ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hγ0.le).symm
    have havg_grad : (⨍⁻ x in Metric.ball x₀ ρ₂,
        ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
          subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
        ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
      have h1 : ⨍⁻ x in Metric.ball x₀ ρ₂,
          ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
            subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
            ⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          mul_left_comm]
        exact mul_le_mul' le_rfl hgrad_le
      refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 2
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul (div_nonneg hc_η.le (sub_pos.mpr h12).le),
        mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
    have hcomb : (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal (A₀ * (ρ₂ / (ρ₂ - ρ₁))) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
      refine ((h1_le.trans (mul_le_mul' le_rfl (hsob_q.trans (mul_le_mul' le_rfl havg_grad)))
        ).trans_eq (by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 _)
          (div_nonneg hρ₂.le (sub_pos.mpr h12).le))) le_rfl)
    have hpow := ENNReal.rpow_le_rpow hcomb (show 0 ≤ p / γ by positivity)
    rwa [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      show 1 / (κ * p) * (p / γ) = 1 / (κ * γ) by field_simp [hp0.ne', hκ0.ne', hγ0.ne'],
      show 1 / p * (p / γ) = 1 / γ by field_simp [hp0.ne', hγ0.ne']] at hpow
  have hmoser := moser_iteration hκ1 hp0 (by positivity : 0 < 2 * p) (le_max_left 1 _)
    (by positivity : 0 < 2 * r) (ENNReal.continuous_ofReal.measurable.comp hf_m).aemeasurable hstep
  rwa [show 2 * r / 2 = r by ring] at hmoser

/-- Pointwise identification `u x = essLiminfOn Ω u x` at any finite nonnegative point `x ∈ Ω`
that is an `L^1`-Lebesgue point of every integer truncation `T_{k+1}(u)`. -/
private lemma eq_essLiminfOn_of_forall_trunc_lebesgue [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx0 : (0 : EReal) ≤ u x)
    (hxfin : u x ≠ ⊥ ∧ u x ≠ ⊤)
    (hleb : ∀ k : ℕ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r,
      |symmTruncEReal ((k : ℝ) + 1) (u y) - symmTruncEReal ((k : ℝ) + 1) (u x)| ∂volume)
      (𝓝[>] 0) (𝓝 0)) :
    u x = essLiminfOn Ω u x := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  cases hux : u x with
  | bot => exact absurd hux hxfin.1
  | top => exact absurd hux hxfin.2
  | coe s =>
    rw [hux] at hx0; have hs0 : 0 ≤ s := EReal.coe_nonneg.mp hx0
    refine le_antisymm ?_ ?_
    · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · exact essLiminfOn_nonneg_of_ae hsol.u_nonneg_vol x
      · obtain ⟨C_sub, hC_sub, hmoser⟩ := exists_subsolution_moser_const_local (N := N) hp1 hpN
        obtain ⟨k, hk⟩ := exists_nat_gt s
        set m : ℝ := (k : ℝ) + 1; have hm : 0 < m := by positivity
        set w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ symmTruncEReal m (u y)
        have hwx : w x = s := by
          rw [show w x = symmTruncEReal m (s : EReal) by simp [w, hux], symmTruncEReal_coe,
            symmTrunc_eq_self (abs_le.mpr ⟨by linarith, by dsimp only [m]; linarith⟩)]
        have hle_sub : ∀ ε : ℝ, 0 < ε → ((s - ε : ℝ) : EReal) ≤ essLiminfOn Ω u x := fun ε hε ↦ by
          obtain ⟨R₀, hR₀, hBR₀⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
          have hleb_s : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x (2 * r), |w y - s| ∂volume)
              (𝓝[>] 0) (𝓝 0) := by
            have h2_lim : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
              simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
                nhdsWithin_le_nhds).const_mul (2 : ℝ)
            have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
              tendsto_nhdsWithin_iff.mpr
                ⟨h2_lim, eventually_nhdsWithin_of_forall fun r hr ↦ by
                  simp only [mem_Ioi] at hr ⊢; positivity⟩
            simpa only [Function.comp_def, w, m, hwx] using (hleb k).comp h2
          have hsmall : Tendsto (fun r : ℝ ↦ C_sub * (s ^ (2 * p - 1) *
              ⨍ y in Metric.ball x (2 * r), |w y - s| ∂volume) ^ (1 / (2 * p)))
              (𝓝[>] 0) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (2 * p))).continuousAt
              (x := (0 : ℝ)).tendsto
            rw [Real.zero_rpow (by positivity)] at hc
            simpa [Function.comp_def] using tendsto_const_nhds.mul
              (hc.comp (by simpa using tendsto_const_nhds.mul hleb_s))
          have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (R₀ / 2) ∧
              C_sub * (s ^ (2 * p - 1) * ⨍ y in Metric.ball x (2 * r), |w y - s| ∂volume) ^
                (1 / (2 * p)) < ε :=
            Filter.Eventually.and (Ioo_mem_nhdsGT (half_pos hR₀))
              (hsmall.eventually (gt_mem_nhds hε))
          obtain ⟨r, ⟨hr0, hrR⟩, hr_sm⟩ := hmem.exists
          have hB2Ω : Metric.ball x (2 * r) ⊆ Ω :=
            (Metric.ball_subset_ball (by linarith)).trans hBR₀
          have hmos := hmoser hΩ hsol hm hs_pos hr0 hB2Ω
          have hl1_le : ⨍⁻ z in Metric.ball x (2 * r),
              ENNReal.ofReal (max (s - w z) 0) ^ (2 * p) ∂volume ≤
              ENNReal.ofReal (s ^ (2 * p - 1) *
                ⨍ z in Metric.ball x (2 * r), |w z - s| ∂volume) := by
            have hu_nn_2 : ∀ᵐ z ∂(volume.restrict (Metric.ball x (2 * r))), (0 : EReal) ≤ u z :=
              ae_mono (Measure.restrict_mono hB2Ω le_rfl) hsol.u_nonneg_vol
            have hpt_l1 : ∀ᵐ z ∂(volume.restrict (Metric.ball x (2 * r))),
                ENNReal.ofReal (max (s - w z) 0) ^ (2 * p) ≤
                  ENNReal.ofReal (s ^ (2 * p - 1) * |w z - s|) := hu_nn_2.mono fun z hz0 ↦ by
              have hwz_nn : 0 ≤ w z := symmTruncEReal_nonneg_of_nonneg hm.le hz0
              rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right (s - w z) 0) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hleS : max (s - w z) 0 ≤ s := max_le (by linarith) hs_pos.le
              have hleN : max (s - w z) 0 ≤ |w z - s| :=
                max_le (by linarith [neg_le_abs (w z - s)]) (abs_nonneg _)
              calc max (s - w z) 0 ^ (2 * p)
                  = max (s - w z) 0 ^ (2 * p - 1) * max (s - w z) 0 := by
                    rcases eq_or_lt_of_le (le_max_right (s - w z) 0) with h0 | hpos
                    · rw [← h0, Real.zero_rpow (by positivity), mul_zero]
                    · rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
                _ ≤ s ^ (2 * p - 1) * |w z - s| :=
                    mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hleS (by linarith))
                      hleN (le_max_right _ _) (by positivity)
            have hw_m : Measurable w :=
              (continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas
            have hint_b : IntegrableOn (fun z ↦ |w z - s|) (Metric.ball x (2 * r)) volume :=
              (integrableOn_const (C := m + s) measure_ball_lt_top.ne).mono'
                (continuous_abs.measurable.comp (hw_m.sub measurable_const)
                  ).aestronglyMeasurable.restrict
                (Eventually.of_forall fun y ↦ by
                  rw [Real.norm_eq_abs, abs_abs]
                  exact (abs_sub _ _).trans (add_le_add (abs_symmTruncEReal_le hm.le _)
                    (by rw [abs_of_pos hs_pos])))
            have havg_eq := ofReal_setAverage_ball_eq (by positivity : 0 < 2 * r) hint_b
              (fun _ ↦ abs_nonneg _)
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _), havg_eq, setLAverage_eq,
              setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
            refine mul_le_mul' le_rfl ((lintegral_mono_ae hpt_l1).trans_eq ?_)
            simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _),
              Real.eNorm_eq_ofReal (abs_nonneg _)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          rw [essLiminfOn_def]; refine le_sSup ⟨r, hr0, ?_⟩
          rw [inter_eq_left.mpr ((Metric.ball_subset_ball (by linarith)).trans hB2Ω)]
          filter_upwards [hmos, ae_mono (Measure.restrict_mono
            ((Metric.ball_subset_ball (by linarith)).trans hB2Ω) le_rfl) hsol.u_nonneg_vol]
            with y hy hy0
          have havg_nn : 0 ≤ ⨍ z in Metric.ball x (2 * r), |w z - s| ∂volume := by
            rw [setAverage_eq, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
              (integral_nonneg fun _ ↦ abs_nonneg _)
          have hy_le : ENNReal.ofReal (max (s - w y) 0) ≤ ENNReal.ofReal ε :=
            (hy.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hl1_le (by positivity)))).trans
              (by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                    ← ENNReal.ofReal_mul hC_sub.le]
                  exact ENNReal.ofReal_le_ofReal hr_sm.le)
          have hMw : s - w y ≤ ε := by
            linarith [(ENNReal.ofReal_le_ofReal_iff hε.le).mp hy_le, le_max_left (s - w y) 0]
          exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
            (symmTruncEReal_coe_le_self hm.le hy0)
        refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
        cases a with
        | bot => exact bot_le
        | top => exact absurd ha (not_lt_of_ge le_top)
        | coe t => simpa using hle_sub (s - t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha))
    · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      cases a with
      | bot => exact bot_le
      | top => exact absurd ha (not_lt_of_ge le_top)
      | coe r =>
        obtain ⟨b, ⟨r₀, hr₀, hb⟩, hrb⟩ := lt_sSup_iff.mp (essLiminfOn_def Ω u x ▸ ha)
        obtain ⟨R₁, hR₁, hBR₁⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
        set r₁ : ℝ := min r₀ R₁; have hr₁ : 0 < r₁ := lt_min hr₀ hR₁
        obtain ⟨k, hk⟩ := exists_nat_gt (max |r| |s|)
        set m : ℝ := (k : ℝ) + 1; have hm : 0 < m := by positivity
        have hrm : |r| ≤ m := ((le_max_left |r| |s|).trans_lt hk).le.trans (by linarith)
        have hsm : |s| ≤ m := ((le_max_right |r| |s|).trans_lt hk).le.trans (by linarith)
        set w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ symmTruncEReal m (u y)
        have hwx : w x = s := by
          rw [show w x = symmTruncEReal m (s : EReal) by simp [w, hux], symmTruncEReal_coe,
            symmTrunc_eq_self hsm]
        have hle_avg : ∀ ρ ∈ Ioo (0 : ℝ) r₁, r - s ≤ ⨍ y in Metric.ball x ρ, |w y - s| ∂volume :=
          fun ρ ⟨hρ0, hρ1⟩ ↦ by
            have hBρ_sub : Metric.ball x ρ ⊆ Metric.ball x r₀ ∩ Ω := fun y hy ↦
              ⟨Metric.ball_subset_ball (hρ1.le.trans (min_le_left _ _)) hy,
                hBR₁ (Metric.ball_subset_ball (hρ1.le.trans (min_le_right _ _)) hy)⟩
            have hb_ρ : ∀ᵐ y ∂(volume.restrict (Metric.ball x ρ)), b ≤ u y :=
              ae_mono (Measure.restrict_mono hBρ_sub le_rfl) hb
            have hae_r : ∀ᵐ y ∂(volume.restrict (Metric.ball x ρ)), r - s ≤ |w y - s| :=
              hb_ρ.mono fun y hby ↦ by
                have hmono := symmTruncEReal_mono hm.le (hrb.le.trans hby)
                rw [symmTruncEReal_coe, symmTrunc_eq_self hrm] at hmono
                linarith [le_abs_self (w y - s)]
            have hw_m : Measurable w :=
              (continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas
            have hint : IntegrableOn (fun y ↦ |w y - s|) (Metric.ball x ρ) volume :=
              (integrableOn_const (C := m + |s|) measure_ball_lt_top.ne).mono'
                (continuous_abs.measurable.comp (hw_m.sub measurable_const)
                  ).aestronglyMeasurable.restrict
                (Eventually.of_forall fun y ↦ by
                  rw [Real.norm_eq_abs, abs_abs]
                  exact (abs_sub _ _).trans (add_le_add (abs_symmTruncEReal_le hm.le _) le_rfl))
            have hpos : 0 < (volume (Metric.ball x ρ)).toReal :=
              ENNReal.toReal_pos (measure_ball_pos volume x hρ0).ne' measure_ball_lt_top.ne
            have havg_c : ⨍ _ in Metric.ball x ρ, (r - s) ∂volume = r - s := by
              rw [setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real]
              field_simp [hpos.ne']
            rw [← havg_c, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left
              (integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hint hae_r)
              (inv_nonneg.mpr ENNReal.toReal_nonneg)
        have hrs : r - s ≤ 0 := ge_of_tendsto (by simpa only [w, m, hwx] using hleb k)
          (by filter_upwards [Ioo_mem_nhdsGT hr₁] with ρ hρ; exact hle_avg ρ hρ)
        exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- **Diffuse quasi-everywhere identification**: for `1 < p ≤ N`, bounded open `Ω ⊆ ℝ^N`, and any
nonnegative renormalized `p`-Laplace solution `v` of `-Δ_p v = ν` in `Ω`, `v` agrees `σ`-almost
everywhere on `Ω` with its essential lower-semicontinuous representative
`Ω.indicator (essLiminfOn Ω v)` for every finite `p`-capacity diffuse measure `σ`. -/
theorem ae_eq_essLiminfOn_of_isPCapDiffuseOn [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EReal}
    (hv : IsRenormalizedPLaplaceSol p Ω ν v)
    (σ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure (σ.restrict Ω)]
    (hσ : IsPCapDiffuseOn p Ω σ) :
    v =ᵐ[σ.restrict Ω] Ω.indicator (essLiminfOn Ω v) := by
  obtain ⟨μ₀, μs, gradU, gradTrunc, lamPos, hclean⟩ :=
    exists_cleanRenormalizedSol hp1 hpN hΩ hΩb hv
  rcases isRenormalizedPLaplaceSol_iff.mp hv with ⟨μ₀', μs', f, g, _, hsigned⟩
  have hfin_σ : ∀ᵐ x ∂(σ.restrict Ω), v x ≠ ⊥ ∧ v x ≠ ⊤ :=
    PaperLib.Analysis.NonlinearPotentialPDE.ae_ne_bot_and_top hsigned hp1 hΩ hΩb hσ
  have hnn_σ : ∀ᵐ x ∂(σ.restrict Ω), (0 : EReal) ≤ v x := hclean.u_nonneg σ ‹_› hσ
  have hleb_all : ∀ᵐ x ∂(σ.restrict Ω), ∀ k : ℕ,
      Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r,
        |symmTruncEReal ((k : ℝ) + 1) (v y) - symmTruncEReal ((k : ℝ) + 1) (v x)| ∂volume)
        (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.mpr fun k ↦
      ae_tendsto_average_abs_sub_of_hasWeakDirichletGrad hp1 hΩ hΩb
        (hclean.gradTrunc_wdg ((k : ℝ) + 1) (by positivity)) σ hσ
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hnn_σ, hfin_σ, hleb_all] with
    x hxΩ hx0 hxfin hxleb
  rw [indicator_of_mem hxΩ]
  exact eq_essLiminfOn_of_forall_trunc_lebesgue hp1 hpN hΩ hclean hxΩ hx0 hxfin hxleb

/-- Replacing a nonnegative renormalized `p`-Laplace solution `v` (`1 < p ≤ N`) by its essential
lower-semicontinuous representative `Ω.indicator (essLiminfOn Ω v)` preserves
`IsRenormalizedPLaplaceSol p Ω ν`. -/
theorem isRenormalizedPLaplaceSol_essLiminfOn_of_sol [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EReal}
    (hv : IsRenormalizedPLaplaceSol p Ω ν v) :
    IsRenormalizedPLaplaceSol p Ω ν (Ω.indicator (essLiminfOn Ω v)) :=
  isRenormalizedPLaplaceSol_congr_qe hp1.le hΩ.measurableSet hΩb
    ((measurable_essLiminfOn Ω v).indicator hΩ.measurableSet)
    (fun _ hx ↦ indicator_of_notMem hx _)
    (fun σ _ hσ ↦ ae_eq_essLiminfOn_of_isPCapDiffuseOn hp1 hpN hΩ hΩb hv σ hσ) hv

/-- For any nonnegative renormalized `p`-Laplace solution `v` (`1 < p ≤ N`) on a bounded open set
`Ω`, the representative `Ω.indicator (essLiminfOn Ω v)` is essentially lower semicontinuous on `Ω`.
-/
theorem isEssLowerSemicontinuousOn_indicator_essLiminfOn [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EReal}
    (hv : IsRenormalizedPLaplaceSol p Ω ν v) :
    IsEssLowerSemicontinuousOn Ω (Ω.indicator (essLiminfOn Ω v)) := by
  obtain ⟨μ₀, μs, gradU, gradTrunc, lamPos, hclean⟩ :=
    exists_cleanRenormalizedSol hp1 hpN hΩ hΩb hv
  have hae : v =ᵐ[volume.restrict Ω] Ω.indicator (essLiminfOn Ω v) := by
    filter_upwards [ae_eq_essLiminfOn_of_cleanRenormalizedSol hp1 hpN hΩ hclean,
      ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    rwa [indicator_of_mem hxΩ]
  refine isEssLowerSemicontinuousOn_iff.mpr fun x hxΩ ↦ ?_
  rw [indicator_of_mem hxΩ]
  exact essLiminfOn_congr_ae hae x

end DiffuseQuasiEverywhere

end TauCeti.PDE
