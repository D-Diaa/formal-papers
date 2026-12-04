module

public import PaperLib.Analysis.ParabolicDirichlet.LeviVolterraSeries
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Spatial Hölder Regularity and Local-Agreement Stability of `leviResolvent`

Spatial `(1 / 2)`-Hölder estimates and local-agreement terminal stability for the Levi Volterra
resolvent `leviResolvent`.

## Main declarations

* `TauCeti.PDE.exists_abs_leviResolvent_sub_space_le`,
  `TauCeti.PDE.exists_holderWith_leviResolvent_on_Icc`.
* `TauCeti.PDE.exists_abs_leviResolvent_sub_le_of_eqOn`.
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Module
  ProbabilityTheory Real Set Topology
open scoped Convolution ContDiff ENNReal NNReal Interval

namespace TauCeti.PDE

/-! ### 1. Spatial `(1 / 2)`-Hölder Regularity of `leviSeed` and `leviResolvent` -/

section SpatialHolder

private theorem exists_abs_leviSeed_sub_space_le {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ∃ C_H > 0, ∀ ⦃s r : ℝ⦄, s < r → ∀ ⦃z₁ z₂ : EuclideanSpace ℝ ι⦄, ‖z₁ - z₂‖ ≤ 1 →
      ∀ w : EuclideanSpace ℝ ι,
        |leviSeed b V s z₁ r w - leviSeed b V s z₂ r w| ≤
          C_H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
            (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
              TauCeti.heatKernel (2 * (r - s)) (w - z₂)) := by
  obtain ⟨A, hA, hseed0⟩ :=
    exists_abs_leviSeed_le ι M K_V hbV.drift_bound_nonneg hbV.pot_bound_nonneg
  have hseed := hseed0 hbV.norm_drift_le hbV.abs_pot_le
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel
      (E := EuclideanSpace ℝ ι) 1
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel
      (E := EuclideanSpace ℝ ι) 2
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hL0 := hbV.lip_nonneg
  have hM0 := hbV.drift_bound_nonneg
  have hKV0 := hbV.pot_bound_nonneg
  set C_lip : ℝ := (C₁ * √2 + 2 ^ (d / 2)) * L * 2 ^ (d / 2)
  set C_mvt : ℝ := (2 * C₂ * M + C₁ * √2 * K_V) * (2 ^ (d / 2) * exp (1 / 4))
  set C_H : ℝ := A * 2 ^ (d / 2) + C_lip + C_mvt + 1
  refine ⟨C_H, by positivity, fun s r hsr z₁ z₂ hz12 w ↦ ?_⟩
  set δ : ℝ := ‖z₁ - z₂‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  rcases hδ0.eq_or_lt with hδ_zero | hδ_pos
  · have hz_eq : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hδ_zero.symm)
    subst hz_eq
    simp [δ]
  have hτ_pos : 0 < r - s := sub_pos.mpr hsr
  have hhalf_pos : 0 < (r - s) / 2 := half_pos hτ_pos
  have hK_step : ∀ ξ : EuclideanSpace ℝ ι,
      TauCeti.heatKernel (r - s) ξ ≤ 2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) ξ := by
    intro ξ
    have hc := TauCeti.heatKernel_le_mul_heatKernel hτ_pos (by linarith : r - s ≤ 2 * (r - s)) ξ
    rwa [mul_div_cancel_right₀ 2 hτ_pos.ne'] at hc
  have hK1_nn : 0 ≤ TauCeti.heatKernel (2 * (r - s)) (w - z₁) :=
    (TauCeti.heatKernel_pos (by positivity) _).le
  have hK2_nn : 0 ≤ TauCeti.heatKernel (2 * (r - s)) (w - z₂) :=
    (TauCeti.heatKernel_pos (by positivity) _).le
  have hCl_nn : 0 ≤ C_lip := by positivity
  have hCm_nn : 0 ≤ C_mvt := by positivity
  rcases le_or_gt (r - s) (δ ^ 2) with hsmall_t | hbig_t
  · have hpow_t : (r - s) ^ (-1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) * (r - s) ^ (-3 / 4 : ℝ) := by
      have h1 : (r - s) ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
        refine (rpow_le_rpow hτ_pos.le hsmall_t (by norm_num)).trans_eq ?_
        rw [← rpow_natCast δ 2, ← rpow_mul hδ0]
        norm_num
      have hsplit_t : (r - s) ^ (-1 / 2 : ℝ) = (r - s) ^ (1 / 4 : ℝ) * (r - s) ^ (-3 / 4 : ℝ) := by
        rw [← rpow_add hτ_pos]
        norm_num
      rw [hsplit_t]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hk_sum : TauCeti.heatKernel (r - s) (w - z₁) + TauCeti.heatKernel (r - s) (w - z₂) ≤
        2 ^ (d / 2) * (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
          TauCeti.heatKernel (2 * (r - s)) (w - z₂)) := by
      linarith [hK_step (w - z₁), hK_step (w - z₂)]
    calc |leviSeed b V s z₁ r w - leviSeed b V s z₂ r w|
        ≤ A * exp (r - s) * (r - s) ^ (-1 / 2 : ℝ) *
            (TauCeti.heatKernel (r - s) (w - z₁) + TauCeti.heatKernel (r - s) (w - z₂)) := by
          refine (abs_sub _ _).trans ?_
          linarith [hseed hsr z₁ w, hseed hsr z₂ w]
      _ ≤ A * exp (2 * (r - s)) * (δ ^ (1 / 2 : ℝ) * (r - s) ^ (-3 / 4 : ℝ)) *
            (2 ^ (d / 2) * (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
              TauCeti.heatKernel (2 * (r - s)) (w - z₂))) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA.le)
              hpow_t (by positivity) (by positivity))
            hk_sum (add_nonneg (TauCeti.heatKernel_pos hτ_pos _).le
              (TauCeti.heatKernel_pos hτ_pos _).le) (by positivity)
      _ ≤ C_H * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
            (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
              TauCeti.heatKernel (2 * (r - s)) (w - z₂)) := by
          have hfac : 0 ≤ δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
              (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
                TauCeti.heatKernel (2 * (r - s)) (w - z₂)) := by positivity
          simp only [C_H]
          nlinarith
  have hδ_le_rpow : δ ≤ δ ^ (1 / 2 : ℝ) :=
    (rpow_one δ).symm.trans_le (rpow_le_rpow_of_exponent_ge hδ_pos hz12 (by norm_num))
  have hδ_sqrt_t : δ ≤ δ ^ (1 / 2 : ℝ) * (r - s) ^ (1 / 4 : ℝ) := by
    have h2 : (δ ^ 2) ^ (1 / 4 : ℝ) = δ ^ (1 / 2 : ℝ) := by
      rw [← rpow_natCast δ 2, ← rpow_mul hδ0]
      norm_num
    have h1 : δ ^ (1 / 2 : ℝ) ≤ (r - s) ^ (1 / 4 : ℝ) :=
      h2 ▸ rpow_le_rpow (by positivity) hbig_t.le (by norm_num)
    have hδ_eq : δ = δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
      rw [← rpow_add hδ_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one]
    calc δ = δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := hδ_eq
      _ ≤ δ ^ (1 / 2 : ℝ) * (r - s) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hrpow_quarter_le : (r - s) ^ (-1 / 2 : ℝ) ≤
      exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) := by
    rcases le_or_gt (r - s) 1 with ht1 | ht1
    · exact ((rpow_le_rpow_of_exponent_ge hτ_pos ht1 (by norm_num)).trans_eq (one_mul _).symm)
        |>.trans (mul_le_mul_of_nonneg_right (one_le_exp (by linarith)) (by positivity))
    · have hq : (r - s) ^ (1 / 4 : ℝ) ≤ exp (2 * (r - s)) :=
        ((rpow_le_rpow_of_exponent_le ht1.le (by norm_num)).trans_eq (rpow_one _)).trans
          ((by linarith : r - s ≤ 2 * (r - s) + 1).trans (add_one_le_exp _))
      have hsplit_t : (r - s) ^ (-1 / 2 : ℝ) = (r - s) ^ (1 / 4 : ℝ) * (r - s) ^ (-3 / 4 : ℝ) := by
        rw [← rpow_add hτ_pos]
        norm_num
      rw [hsplit_t]
      exact mul_le_mul_of_nonneg_right hq (by positivity)
  have h1_le : (1 : ℝ) ≤ exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) := by
    rcases le_or_gt (r - s) 1 with ht1 | ht1
    · exact ((rpow_zero (r - s)).symm.trans_le
        (rpow_le_rpow_of_exponent_ge hτ_pos ht1 (by norm_num))).trans
        ((one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right (one_le_exp (by linarith)) (by positivity)))
    · have h34 : (r - s) ^ (3 / 4 : ℝ) ≤ exp (2 * (r - s)) :=
        ((rpow_le_rpow_of_exponent_le ht1.le (by norm_num)).trans_eq (rpow_one _)).trans
          ((by linarith : r - s ≤ 2 * (r - s) + 1).trans (add_one_le_exp _))
      have hprod : (r - s) ^ (3 / 4 : ℝ) * (r - s) ^ (-3 / 4 : ℝ) = 1 := by
        rw [← rpow_add hτ_pos, show (3 / 4 : ℝ) + (-3 / 4) = 0 by norm_num, rpow_zero]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right h34 (by positivity)
  rw [leviSeed_of_lt hsr, leviSeed_of_lt hsr, fderiv_heatKernel_sub_eq, fderiv_heatKernel_sub_eq]
  set gK : EuclideanSpace ℝ ι → ℝ := TauCeti.heatKernel ((r - s) / 2)
  have hdecomp :
      (fderiv ℝ gK (z₁ - w) (b s z₁) - V s z₁ * gK (w - z₁)) -
        (fderiv ℝ gK (z₂ - w) (b s z₂) - V s z₂ * gK (w - z₂)) =
        (fderiv ℝ gK (z₁ - w) (b s z₁ - b s z₂) - (V s z₁ - V s z₂) * gK (w - z₁)) +
          ((fderiv ℝ gK (z₁ - w) (b s z₂) - fderiv ℝ gK (z₂ - w) (b s z₂)) -
            V s z₂ * (gK (w - z₁) - gK (w - z₂))) := by
    rw [map_sub]
    ring
  rw [hdecomp]
  have hpow_half1 : ((r - s) / 2) ^ (-(1 : ℕ) / 2 : ℝ) = √2 * (r - s) ^ (-1 / 2 : ℝ) := by
    rw [Nat.cast_one, div_eq_mul_inv, mul_rpow hτ_pos.le (by positivity),
      inv_rpow (by norm_num), ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    ring
  have hpartA :
      |fderiv ℝ gK (z₁ - w) (b s z₁ - b s z₂) - (V s z₁ - V s z₂) * gK (w - z₁)| ≤
        C_lip * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁) := by
    have hn1 := hC₁ ((r - s) / 2) hhalf_pos (z₁ - w)
    rw [norm_iteratedFDeriv_one] at hn1
    have hop1 := (fderiv ℝ gK (z₁ - w)).le_of_opNorm_le hn1 (b s z₁ - b s z₂)
    rw [Real.norm_eq_abs, hpow_half1, show 2 * ((r - s) / 2) = r - s by ring,
      ← TauCeti.heatKernel_neg (r - s) (z₁ - w), neg_sub] at hop1
    have hb_lip : ‖b s z₁ - b s z₂‖ ≤ L * δ ^ (1 / 2 : ℝ) :=
      (hbV.norm_drift_sub_space_le s z₁ z₂).trans (mul_le_mul_of_nonneg_left hδ_le_rpow hL0)
    have hV_lip : |V s z₁ - V s z₂| ≤ L * δ ^ (1 / 2 : ℝ) :=
      (hbV.abs_pot_sub_space_le s z₁ z₂).trans (mul_le_mul_of_nonneg_left hδ_le_rpow hL0)
    have hK_half : gK (w - z₁) ≤ 2 ^ (d / 2) * TauCeti.heatKernel (r - s) (w - z₁) := by
      have hc := TauCeti.heatKernel_le_mul_heatKernel hhalf_pos
        (by linarith : (r - s) / 2 ≤ r - s) (w - z₁)
      have hdiv2 : (r - s) / ((r - s) / 2) = 2 := by field_simp [hτ_pos.ne']
      rwa [hdiv2] at hc
    have hK_rs1 : 0 ≤ TauCeti.heatKernel (r - s) (w - z₁) :=
      (TauCeti.heatKernel_pos hτ_pos (w - z₁)).le
    have hA1 : |fderiv ℝ gK (z₁ - w) (b s z₁ - b s z₂)| ≤
        C₁ * √2 * L * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          (2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) (w - z₁)) := by
      calc |fderiv ℝ gK (z₁ - w) (b s z₁ - b s z₂)|
          ≤ C₁ * (√2 * (r - s) ^ (-1 / 2 : ℝ)) * TauCeti.heatKernel (r - s) (w - z₁) *
              (L * δ ^ (1 / 2 : ℝ)) :=
            hop1.trans (mul_le_mul_of_nonneg_left hb_lip (by positivity))
        _ = C₁ * √2 * L * δ ^ (1 / 2 : ℝ) * (r - s) ^ (-1 / 2 : ℝ) *
              TauCeti.heatKernel (r - s) (w - z₁) := by ring
        _ ≤ C₁ * √2 * L * δ ^ (1 / 2 : ℝ) * (exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ)) *
              (2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) (w - z₁)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_quarter_le (by positivity))
              (hK_step (w - z₁)) hK_rs1 (by positivity)
        _ = C₁ * √2 * L * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
              (2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) (w - z₁)) := by ring
    have hA2 : |(V s z₁ - V s z₂) * gK (w - z₁)| ≤
        2 ^ (d / 2) * L * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          (2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) (w - z₁)) := by
      rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hhalf_pos _)]
      calc |V s z₁ - V s z₂| * gK (w - z₁)
          ≤ (L * δ ^ (1 / 2 : ℝ)) * (2 ^ (d / 2) * TauCeti.heatKernel (r - s) (w - z₁)) :=
            mul_le_mul hV_lip hK_half (TauCeti.heatKernel_pos hhalf_pos _).le (by positivity)
        _ = 2 ^ (d / 2) * L * δ ^ (1 / 2 : ℝ) * 1 * TauCeti.heatKernel (r - s) (w - z₁) := by ring
        _ ≤ 2 ^ (d / 2) * L * δ ^ (1 / 2 : ℝ) * (exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ)) *
              (2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) (w - z₁)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1_le (by positivity))
              (hK_step (w - z₁)) hK_rs1 (by positivity)
        _ = 2 ^ (d / 2) * L * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
              (2 ^ (d / 2) * TauCeti.heatKernel (2 * (r - s)) (w - z₁)) := by ring
    refine (abs_sub _ _).trans ((add_le_add hA1 hA2).trans_eq ?_)
    simp only [C_lip]
    ring
  have hseg_K : ∀ ζ ∈ segment ℝ z₂ z₁,
      TauCeti.heatKernel (r - s) (w - ζ) ≤
        2 ^ (d / 2) * exp (1 / 4) * TauCeti.heatKernel (2 * (r - s)) (w - z₁) := by
    rintro ζ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    have hdiff_ζ : z₁ - (a₁ • z₂ + b₁ • z₁) = a₁ • (z₁ - z₂) := by
      calc z₁ - (a₁ • z₂ + b₁ • z₁)
          = (a₁ + b₁) • z₁ - (a₁ • z₂ + b₁ • z₁) := by rw [hab₁, one_smul]
        _ = a₁ • (z₁ - z₂) := by module
    have hnorm_ζ : ‖z₁ - (a₁ • z₂ + b₁ • z₁)‖ ^ 2 ≤ r - s := by
      rw [hdiff_ζ, norm_smul, Real.norm_of_nonneg ha₁, mul_pow]
      exact (mul_le_mul_of_nonneg_right (by nlinarith : a₁ ^ 2 ≤ 1) (sq_nonneg _)).trans
        ((one_mul _).trans_le hbig_t.le)
    rw [show w - (a₁ • z₂ + b₁ • z₁) = (w - z₁) + (z₁ - (a₁ • z₂ + b₁ • z₁)) by abel]
    refine (TauCeti.heatKernel_add_le hτ_pos (w - z₁) _).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (by positivity)) hK1_nn
    exact (div_le_div_of_nonneg_right hnorm_ζ (by positivity)).trans_eq
      (by field_simp [hτ_pos.ne'])
  have hmvt1 :
      |fderiv ℝ gK (z₁ - w) (b s z₂) - fderiv ℝ gK (z₂ - w) (b s z₂)| ≤
        (2 * C₂ * M) * (2 ^ (d / 2) * exp (1 / 4)) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁) * ((r - s) ^ (-1 : ℝ) * δ) := by
    let φ₁ : EuclideanSpace ℝ ι → ℝ := fun ζ ↦ fderiv ℝ gK (ζ - w) (b s z₂)
    have hcd_gK : ContDiff ℝ 3 gK := TauCeti.contDiff_heatKernel _
    have hdiff_φ₁ : ∀ ζ ∈ segment ℝ z₂ z₁, DifferentiableAt ℝ φ₁ ζ := fun ζ _ ↦
      (((hcd_gK.fderiv_right (by norm_num)).differentiable one_ne_zero (ζ - w)).comp ζ
        (differentiableAt_id.sub_const w)).clm_apply (differentiableAt_const _)
    have hbd_φ₁ : ∀ ζ ∈ segment ℝ z₂ z₁,
        ‖fderiv ℝ φ₁ ζ‖ ≤
          (2 * C₂ * M) * (2 ^ (d / 2) * exp (1 / 4)) *
            TauCeti.heatKernel (2 * (r - s)) (w - z₁) * (r - s) ^ (-1 : ℝ) := by
      intro ζ hζ
      have hd2 : HasFDerivAt (fderiv ℝ gK) (fderiv ℝ (fderiv ℝ gK) (ζ - w)) (ζ - w) :=
        ((hcd_gK.fderiv_right (by norm_num)).differentiable one_ne_zero (ζ - w)).hasFDerivAt
      have hφ_d : HasFDerivAt φ₁ _ ζ :=
        (hd2.comp ζ ((hasFDerivAt_id ζ).sub_const w)).clm_apply (hasFDerivAt_const (b s z₂) ζ)
      rw [hφ_d.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [add_apply, zero_apply, map_zero, zero_add, comp_apply, flip_apply, id_apply,
        Real.norm_eq_abs]
      have hc2 := hC₂ ((r - s) / 2) hhalf_pos (ζ - w)
      have hpow2 : ((r - s) / 2) ^ (-(2 : ℕ) / 2 : ℝ) = 2 * (r - s) ^ (-1 : ℝ) := by
        rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, rpow_neg_one, rpow_neg_one]
        field_simp [hτ_pos.ne']
      rw [hpow2, show 2 * ((r - s) / 2) = r - s by ring,
        ← TauCeti.heatKernel_neg (r - s) (ζ - w), neg_sub] at hc2
      have hnorm2 : ‖fderiv ℝ (fderiv ℝ gK) (ζ - w)‖ ≤
          2 * C₂ * (r - s) ^ (-1 : ℝ) * TauCeti.heatKernel (r - s) (w - ζ) := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hc2.trans_eq (by ring)
      have hop_v := (fderiv ℝ (fderiv ℝ gK) (ζ - w) v).le_of_opNorm_le
        ((fderiv ℝ (fderiv ℝ gK) (ζ - w)).le_of_opNorm_le hnorm2 v) (b s z₂)
      rw [Real.norm_eq_abs] at hop_v
      refine hop_v.trans ((mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hseg_K ζ hζ) (by positivity)) (norm_nonneg v))
        (hbV.norm_drift_le s z₂) (norm_nonneg _) (by positivity)).trans_eq ?_)
      ring
    have hmvt := (convex_segment z₂ z₁).norm_image_sub_le_of_norm_fderiv_le
      hdiff_φ₁ hbd_φ₁ (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by ring)
  have hmvt2 :
      |V s z₂ * (gK (w - z₁) - gK (w - z₂))| ≤
        (C₁ * √2 * K_V) * (2 ^ (d / 2) * exp (1 / 4)) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁) * ((r - s) ^ (-1 / 2 : ℝ) * δ) := by
    let φ₂ : EuclideanSpace ℝ ι → ℝ := fun ζ ↦ gK (w - ζ)
    have hcd_gK : ContDiff ℝ 1 gK := TauCeti.contDiff_heatKernel _
    have hdiff_φ₂ : ∀ ζ ∈ segment ℝ z₂ z₁, DifferentiableAt ℝ φ₂ ζ := fun ζ _ ↦
      (hcd_gK.differentiable one_ne_zero (w - ζ)).comp ζ
        ((differentiableAt_const w).sub differentiableAt_id)
    have hbd_φ₂ : ∀ ζ ∈ segment ℝ z₂ z₁,
        ‖fderiv ℝ φ₂ ζ‖ ≤
          (C₁ * √2) * (2 ^ (d / 2) * exp (1 / 4)) *
            TauCeti.heatKernel (2 * (r - s)) (w - z₁) * (r - s) ^ (-1 / 2 : ℝ) := by
      intro ζ hζ
      change ‖fderiv ℝ (fun x ↦ TauCeti.heatKernel ((r - s) / 2) (w - x)) ζ‖ ≤ _
      rw [fderiv_heatKernel_sub_eq, ← norm_iteratedFDeriv_one]
      have hc1 := hC₁ ((r - s) / 2) hhalf_pos (ζ - w)
      rw [hpow_half1, show 2 * ((r - s) / 2) = r - s by ring,
        ← TauCeti.heatKernel_neg (r - s) (ζ - w), neg_sub] at hc1
      refine (hc1.trans (mul_le_mul_of_nonneg_left (hseg_K ζ hζ) (by positivity))).trans_eq ?_
      ring
    have hmvt := (convex_segment z₂ z₁).norm_image_sub_le_of_norm_fderiv_le
      hdiff_φ₂ hbd_φ₂ (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
    rw [Real.norm_eq_abs] at hmvt
    rw [abs_mul]
    exact (mul_le_mul (hbV.abs_pot_le s z₂) hmvt (abs_nonneg _) hKV0).trans_eq (by ring)
  have hp1 : (r - s) ^ (-1 : ℝ) * δ ≤
      δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) := by
    have hadd : (r - s) ^ (-1 : ℝ) * (r - s) ^ (1 / 4 : ℝ) = (r - s) ^ (-3 / 4 : ℝ) := by
      rw [← rpow_add hτ_pos]
      norm_num
    calc (r - s) ^ (-1 : ℝ) * δ
        ≤ (r - s) ^ (-1 : ℝ) * (δ ^ (1 / 2 : ℝ) * (r - s) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ_sqrt_t (by positivity)
      _ = δ ^ (1 / 2 : ℝ) * ((r - s) ^ (-1 : ℝ) * (r - s) ^ (1 / 4 : ℝ)) * 1 := by ring
      _ = (δ ^ (1 / 2 : ℝ) * (r - s) ^ (-3 / 4 : ℝ)) * 1 := by rw [hadd]
      _ ≤ (δ ^ (1 / 2 : ℝ) * (r - s) ^ (-3 / 4 : ℝ)) * exp (2 * (r - s)) :=
          mul_le_mul_of_nonneg_left (one_le_exp (by linarith)) (by positivity)
      _ = δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) := by ring
  have hp2 : (r - s) ^ (-1 / 2 : ℝ) * δ ≤
      δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) :=
    (mul_le_mul hrpow_quarter_le hδ_le_rpow hδ0 (by positivity)).trans_eq (by ring)
  have hpartB :
      |(fderiv ℝ gK (z₁ - w) (b s z₂) - fderiv ℝ gK (z₂ - w) (b s z₂)) -
          V s z₂ * (gK (w - z₁) - gK (w - z₂))| ≤
        C_mvt * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁) := by
    refine (abs_sub _ _).trans ((add_le_add
      (hmvt1.trans (mul_le_mul_of_nonneg_left hp1 (by positivity)))
      (hmvt2.trans (mul_le_mul_of_nonneg_left hp2 (by positivity)))).trans_eq ?_)
    simp only [C_mvt]
    ring
  refine ((abs_add_le _ _).trans (add_le_add hpartA hpartB)).trans ?_
  have hfac1 : 0 ≤ δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) := by positivity
  have hCH_le : C_lip + C_mvt ≤ C_H := by
    simp only [C_H]
    nlinarith [rpow_pos_of_pos (zero_lt_two' ℝ) (d / 2)]
  calc C_lip * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
        C_mvt * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁)
      = (C_lip + C_mvt) * (δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ)) *
          TauCeti.heatKernel (2 * (r - s)) (w - z₁) := by ring
    _ ≤ C_H * (δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ)) *
          (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
            TauCeti.heatKernel (2 * (r - s)) (w - z₂)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCH_le hfac1) (by linarith) hK1_nn (by positivity)
    _ = C_H * δ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) * (r - s) ^ (-3 / 4 : ℝ) *
          (TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
            TauCeti.heatKernel (2 * (r - s)) (w - z₂)) := by ring

/-- Uniform Gaussian-weighted spatial `(1 / 2)`-Hölder bound on `leviResolvent` over any compact
time interval `[t₀, t₁]` strictly below `u` (`t₁ < u`). -/
theorem exists_abs_leviResolvent_sub_space_le {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t₀ t₁ u : ℝ} (ht₁u : t₁ < u) :
    ∃ H > 0, ∀ ⦃s : ℝ⦄, s ∈ Icc t₀ t₁ → ∀ z₁ z₂ y : EuclideanSpace ℝ ι,
      |leviResolvent b V s z₁ u y - leviResolvent b V s z₂ u y| ≤
        H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) *
          (TauCeti.heatKernel (2 * (u - s)) (y - z₁) +
            TauCeti.heatKernel (2 * (u - s)) (y - z₂)) := by
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  obtain ⟨C_H, hCH, hseed_sub⟩ := exists_abs_leviSeed_sub_space_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  set δ₀ : ℝ := u - t₁
  have hδ₀ : 0 < δ₀ := sub_pos.mpr ht₁u
  set T₀ : ℝ := max (u - t₀) 1
  have hT₀ : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb_pos1 := beta_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
  have hb_pos2 := beta_pos (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one
  set H_far : ℝ := C_Φ * (δ₀ ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * T₀) * 2 ^ (d / 2)
  set H_seed : ℝ := C_H * exp (2 * T₀) * δ₀ ^ (-3 / 4 : ℝ)
  set H_int : ℝ := C_H * C_Φ * exp ((2 + C_Φ) * T₀) * 2 ^ (d / 2) *
    (δ₀ ^ (-1 / 4 : ℝ) * beta (1 / 4) (1 / 2) + T₀ ^ (1 / 4 : ℝ) * beta (1 / 4) 1)
  set H : ℝ := H_far + H_seed + H_int + 1
  have hH : 0 < H := by positivity
  refine ⟨H, hH, fun s hs z₁ z₂ y ↦ ?_⟩
  have hsu : s < u := hs.2.trans_lt ht₁u
  have hus_pos : 0 < u - s := sub_pos.mpr hsu
  have hus_ge : δ₀ ≤ u - s := by
    simp only [δ₀]
    linarith [hs.2]
  have hus_le : u - s ≤ T₀ := (sub_le_sub_left hs.1 u).trans (le_max_left _ _)
  have hK_step : ∀ ξ : EuclideanSpace ℝ ι,
      TauCeti.heatKernel (u - s) ξ ≤ 2 ^ (d / 2) * TauCeti.heatKernel (2 * (u - s)) ξ := by
    intro ξ
    have hc := TauCeti.heatKernel_le_mul_heatKernel hus_pos (by linarith : u - s ≤ 2 * (u - s)) ξ
    rwa [mul_div_cancel_right₀ 2 hus_pos.ne'] at hc
  set K_sum : ℝ := TauCeti.heatKernel (2 * (u - s)) (y - z₁) +
    TauCeti.heatKernel (2 * (u - s)) (y - z₂)
  have hK2_nn : 0 ≤ K_sum := add_nonneg (TauCeti.heatKernel_pos (by positivity) _).le
    (TauCeti.heatKernel_pos (by positivity) _).le
  have hHf : 0 ≤ H_far := by positivity
  have hHs : 0 ≤ H_seed := by positivity
  have hHi : 0 ≤ H_int := by positivity
  rcases lt_or_ge 1 ‖z₁ - z₂‖ with hfar | hnear
  · have hsingle : ∀ z : EuclideanSpace ℝ ι,
        |leviResolvent b V s z u y| ≤ H_far * TauCeti.heatKernel (2 * (u - s)) (y - z) := by
      intro z
      refine (hΦ_bd hsu z y).trans ((mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add_left (rpow_le_rpow_of_nonpos hδ₀ hus_ge (by norm_num)) 1) hCΦ.le)
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le))
          (by positivity) (by positivity))
        (hK_step (y - z)) (TauCeti.heatKernel_pos hus_pos _).le (by positivity)).trans_eq ?_)
      simp only [H_far]
      ring
    calc |leviResolvent b V s z₁ u y - leviResolvent b V s z₂ u y|
        ≤ H_far * 1 * K_sum := by
          refine (abs_sub _ _).trans ?_
          dsimp only [K_sum]
          linarith [hsingle z₁, hsingle z₂]
      _ ≤ H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * K_sum := by
          have hH_le : H_far ≤ H := by
            simp only [H]
            linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hH_le (one_le_rpow hfar.le (by norm_num)) zero_le_one hH.le) hK2_nn
  rw [leviResolvent_eq_add_integral hbV hsu z₁ y, leviResolvent_eq_add_integral hbV hsu z₂ y,
    show (leviSeed b V s z₁ u y + ∫ r in Ioo s u, ∫ w, leviSeed b V s z₁ r w *
        leviResolvent b V r w u y) -
      (leviSeed b V s z₂ u y + ∫ r in Ioo s u, ∫ w, leviSeed b V s z₂ r w *
        leviResolvent b V r w u y) =
      (leviSeed b V s z₁ u y - leviSeed b V s z₂ u y) +
        ((∫ r in Ioo s u, ∫ w, leviSeed b V s z₁ r w * leviResolvent b V r w u y) -
          (∫ r in Ioo s u, ∫ w, leviSeed b V s z₂ r w * leviResolvent b V r w u y)) by ring]
  have hpart1 : |leviSeed b V s z₁ u y - leviSeed b V s z₂ u y| ≤
      H_seed * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * K_sum := by
    have hex_le : exp (2 * (u - s)) ≤ exp (2 * T₀) := exp_le_exp.mpr (by linarith)
    refine (hseed_sub hsu hnear y).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hex_le (by positivity))
        (rpow_le_rpow_of_nonpos hδ₀ hus_ge (by norm_num)) (by positivity) (by positivity))
      hK2_nn).trans_eq ?_)
    simp only [H_seed, K_sum]
    ring
  obtain ⟨A, hA, hseedA0⟩ :=
    exists_abs_leviSeed_le ι M K_V hbV.drift_bound_nonneg hbV.pot_bound_nonneg
  have hseedA := hseedA0 hbV.norm_drift_le hbV.abs_pot_le
  have hm_seed := measurable_leviSeed hbV.continuous_drift hbV.continuous_pot
  have hm_res := measurable_leviResolvent hbV
  have hint_both : ∀ z : EuclideanSpace ℝ ι,
      (∀ ⦃r : ℝ⦄, r ∈ Ioo s u →
        Integrable (fun w ↦ leviSeed b V s z r w * leviResolvent b V r w u y)) ∧
      IntegrableOn (fun r ↦ ∫ w, leviSeed b V s z r w * leviResolvent b V r w u y) (Ioo s u) := by
    intro z
    have hw_all : ∀ ⦃r : ℝ⦄, r ∈ Ioo s u →
        Integrable (fun w ↦ leviSeed b V s z r w * leviResolvent b V r w u y) ∧
        ‖∫ w, leviSeed b V s z r w * leviResolvent b V r w u y‖ ≤
          (A * C_Φ * exp ((1 + C_Φ) * (u - s)) * TauCeti.heatKernel (u - s) (y - z)) *
            ((r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
              (r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ)) := by
      intro r hr
      have hsr_pos : 0 < r - s := sub_pos.mpr hr.1
      have hru_pos : 0 < u - r := sub_pos.mpr hr.2
      set c_z : ℝ := (A * exp (r - s) * (r - s) ^ (-1 / 2 : ℝ)) *
        (C_Φ * ((u - r) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - r)))
      have hz_dom := (integrable_heatKernel_mul_heatKernel hsr_pos hru_pos z y).const_mul c_z
      have hpt : ∀ w, ‖leviSeed b V s z r w * leviResolvent b V r w u y‖ ≤
          c_z * (TauCeti.heatKernel (r - s) (w - z) * TauCeti.heatKernel (u - r) (y - w)) := by
        intro w
        rw [Real.norm_eq_abs, abs_mul]
        have hKw : 0 ≤ TauCeti.heatKernel (r - s) (w - z) :=
          (TauCeti.heatKernel_pos hsr_pos _).le
        refine (mul_le_mul (hseedA hr.1 z w) (hΦ_bd hr.2 w y) (abs_nonneg _)
          (by positivity)).trans_eq ?_
        simp only [c_z]
        ring
      have hm1 : Measurable (fun w : EuclideanSpace ℝ ι ↦ ((s, z), (r, w))) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun w : EuclideanSpace ℝ ι ↦ ((r, w), (u, y))) :=
        (measurable_const.prodMk measurable_id).prodMk measurable_const
      refine ⟨hz_dom.mono' ((hm_seed.comp hm1).mul (hm_res.comp hm2)).aestronglyMeasurable
        (ae_of_all _ hpt), ?_⟩
      refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ hpt)).trans ?_
      rw [integral_const_mul, integral_heatKernel_mul_heatKernel hsr_pos hru_pos z y,
        show (r - s) + (u - r) = u - s by ring]
      have hexp_le : exp (r - s) * exp (C_Φ * (u - r)) ≤ exp ((1 + C_Φ) * (u - s)) := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by nlinarith [hsr_pos, hru_pos, hCΦ])
      have hr_eq : (r - s) ^ (-1 / 2 : ℝ) * ((u - r) ^ (-1 / 2 : ℝ) + 1) =
          (r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
            (r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ) := by
        rw [sub_self, rpow_zero, show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
        ring
      calc c_z * TauCeti.heatKernel (u - s) (y - z)
          = A * C_Φ * (exp (r - s) * exp (C_Φ * (u - r))) *
              ((r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
                (r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ)) *
              TauCeti.heatKernel (u - s) (y - z) := by
              rw [← hr_eq]
              simp only [c_z]
              ring
        _ ≤ (A * C_Φ * exp ((1 + C_Φ) * (u - s)) * TauCeti.heatKernel (u - s) (y - z)) *
              ((r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
                (r - s) ^ (1 / 2 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ)) := by
            refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (by positivity)) (TauCeti.heatKernel_pos hus_pos _).le).trans_eq ?_
            ring
    refine ⟨fun r hr ↦ (hw_all hr).1, ?_⟩
    have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((s, z), p)) :=
      measurable_const.prodMk measurable_id
    have hm2 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) :=
      measurable_id.prodMk measurable_const
    have hsm : StronglyMeasurable (fun r : ℝ ↦
        ∫ w, leviSeed b V s z r w * leviResolvent b V r w u y) :=
      ((hm_seed.comp hm1).mul (hm_res.comp hm2)).stronglyMeasurable.integral_prod_right'
    refine (((integrableOn_Ioo_sub_rpow_mul_sub_rpow hsu
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).add
      (integrableOn_Ioo_sub_rpow_mul_sub_rpow hsu
        (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one)).const_mul
      (A * C_Φ * exp ((1 + C_Φ) * (u - s)) * TauCeti.heatKernel (u - s) (y - z))).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hw_all hr).2
  have hpart2 :
      |(∫ r in Ioo s u, ∫ w, leviSeed b V s z₁ r w * leviResolvent b V r w u y) -
          (∫ r in Ioo s u, ∫ w, leviSeed b V s z₂ r w * leviResolvent b V r w u y)| ≤
        H_int * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * K_sum := by
    rw [← integral_sub (hint_both z₁).2 (hint_both z₂).2, ← Real.norm_eq_abs]
    set C_dom : ℝ := C_H * C_Φ * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * exp ((2 + C_Φ) * T₀) *
      2 ^ (d / 2) * K_sum
    have hCd_nn : 0 ≤ C_dom := by positivity
    have hi1 := integrableOn_Ioo_sub_rpow_mul_sub_rpow hsu
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
    have hi2 := integrableOn_Ioo_sub_rpow_mul_sub_rpow hsu
      (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one
    have hg_int : IntegrableOn (fun r : ℝ ↦ C_dom *
        ((r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
          (r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ))) (Ioo s u) :=
      (hi1.add hi2).const_mul C_dom
    refine (norm_integral_le_of_norm_le hg_int ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hsr_pos : 0 < r - s := sub_pos.mpr hr.1
      have hru_pos : 0 < u - r := sub_pos.mpr hr.2
      have h2sr_pos : 0 < 2 * (r - s) := by positivity
      have h2ru_pos : 0 < 2 * (u - r) := by positivity
      rw [← integral_sub ((hint_both z₁).1 hr) ((hint_both z₂).1 hr)]
      set c_rw : ℝ := (C_H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * exp (2 * (r - s)) *
        (r - s) ^ (-3 / 4 : ℝ)) *
        (C_Φ * ((u - r) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - r)) * 2 ^ (d / 2))
      have hw1 := integrable_heatKernel_mul_heatKernel h2sr_pos h2ru_pos z₁ y
      have hw2 := integrable_heatKernel_mul_heatKernel h2sr_pos h2ru_pos z₂ y
      have hw_int : Integrable (fun w : EuclideanSpace ℝ ι ↦ c_rw *
          (TauCeti.heatKernel (2 * (r - s)) (w - z₁) *
              TauCeti.heatKernel (2 * (u - r)) (y - w) +
            TauCeti.heatKernel (2 * (r - s)) (w - z₂) *
              TauCeti.heatKernel (2 * (u - r)) (y - w))) :=
        (hw1.add hw2).const_mul c_rw
      refine (norm_integral_le_of_norm_le hw_int (ae_of_all _ fun w ↦ ?_)).trans ?_
      · rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        have hK_ru : TauCeti.heatKernel (u - r) (y - w) ≤
            2 ^ (d / 2) * TauCeti.heatKernel (2 * (u - r)) (y - w) := by
          have hc := TauCeti.heatKernel_le_mul_heatKernel hru_pos
            (by linarith : u - r ≤ 2 * (u - r)) (y - w)
          rwa [mul_div_cancel_right₀ 2 hru_pos.ne'] at hc
        have hΦ_w : |leviResolvent b V r w u y| ≤
            C_Φ * ((u - r) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - r)) * 2 ^ (d / 2) *
              TauCeti.heatKernel (2 * (u - r)) (y - w) := by
          refine ((hΦ_bd hr.2 w y).trans
            (mul_le_mul_of_nonneg_left hK_ru (by positivity))).trans_eq ?_
          ring
        have hKw_nn : 0 ≤ TauCeti.heatKernel (2 * (r - s)) (w - z₁) +
            TauCeti.heatKernel (2 * (r - s)) (w - z₂) :=
          add_nonneg (TauCeti.heatKernel_pos h2sr_pos _).le (TauCeti.heatKernel_pos h2sr_pos _).le
        refine (mul_le_mul (hseed_sub hr.1 hnear w) hΦ_w (abs_nonneg _)
          (by positivity)).trans_eq ?_
        simp only [c_rw]
        ring
      · rw [integral_const_mul, integral_add hw1 hw2,
          integral_heatKernel_mul_heatKernel h2sr_pos h2ru_pos z₁ y,
          integral_heatKernel_mul_heatKernel h2sr_pos h2ru_pos z₂ y,
          show 2 * (r - s) + 2 * (u - r) = 2 * (u - s) by ring]
        have hexp_le : exp (2 * (r - s)) * exp (C_Φ * (u - r)) ≤ exp ((2 + C_Φ) * T₀) := by
          rw [← exp_add]
          refine exp_le_exp.mpr ?_
          have h2 : C_Φ * (u - r) ≤ C_Φ * (u - s) :=
            mul_le_mul_of_nonneg_left (by linarith) hCΦ.le
          have h3 : (2 + C_Φ) * (u - s) ≤ (2 + C_Φ) * T₀ :=
            mul_le_mul_of_nonneg_left hus_le (by positivity)
          linarith
        have hr_eq : (r - s) ^ (-3 / 4 : ℝ) * ((u - r) ^ (-1 / 2 : ℝ) + 1) =
            (r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
              (r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ) := by
          rw [sub_self, rpow_zero, show (1 / 4 - 1 : ℝ) = -3 / 4 by norm_num,
            show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
          ring
        calc c_rw * K_sum
            = C_H * C_Φ * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) *
                (exp (2 * (r - s)) * exp (C_Φ * (u - r))) * 2 ^ (d / 2) * K_sum *
                ((r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
                  (r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ)) := by
                rw [← hr_eq]
                simp only [c_rw]
                ring
          _ ≤ C_dom * ((r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 / 2 - 1 : ℝ) +
                (r - s) ^ (1 / 4 - 1 : ℝ) * (u - r) ^ (1 - 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                    (by positivity)) hK2_nn)
                (by positivity)
    · rw [integral_const_mul, integral_add hi1 hi2,
        integral_Ioo_sub_rpow_mul_sub_rpow hsu (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (0 : ℝ) < 1 / 2),
        integral_Ioo_sub_rpow_mul_sub_rpow hsu (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one,
        show (1 : ℝ) / 4 + 1 / 2 - 1 = -1 / 4 by norm_num,
        show (1 : ℝ) / 4 + 1 - 1 = 1 / 4 by norm_num]
      have hsum_b :
          (u - s) ^ (-1 / 4 : ℝ) * beta (1 / 4) (1 / 2) +
            (u - s) ^ (1 / 4 : ℝ) * beta (1 / 4) 1 ≤
          δ₀ ^ (-1 / 4 : ℝ) * beta (1 / 4) (1 / 2) + T₀ ^ (1 / 4 : ℝ) * beta (1 / 4) 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hδ₀ hus_ge (by norm_num)) hb_pos1.le)
          (mul_le_mul_of_nonneg_right (rpow_le_rpow hus_pos.le hus_le (by norm_num)) hb_pos2.le)
      refine (mul_le_mul_of_nonneg_left hsum_b hCd_nn).trans_eq ?_
      simp only [C_dom, H_int]
      ring
  calc |(leviSeed b V s z₁ u y - leviSeed b V s z₂ u y) +
          ((∫ r in Ioo s u, ∫ w, leviSeed b V s z₁ r w * leviResolvent b V r w u y) -
            (∫ r in Ioo s u, ∫ w, leviSeed b V s z₂ r w * leviResolvent b V r w u y))|
      ≤ (H_seed + H_int) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * K_sum := by
        refine (abs_add_le _ _).trans ?_
        linarith [hpart1, hpart2]
    _ ≤ H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * K_sum := by
        have hH_le : H_seed + H_int ≤ H := by
          simp only [H]
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hH_le (by positivity)) hK2_nn

/-- Uniform sup and `(1 / 2)`-Hölder bounds on `z ↦ leviResolvent b V s z u y` over `s ∈ [t₀, t₁]`
with `t₁ < u`. -/
theorem exists_holderWith_leviResolvent_on_Icc {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t₀ t₁ u : ℝ} (ht₁u : t₁ < u) :
    ∃ (B : ℝ) (H : ℝ≥0), 0 ≤ B ∧
      (∀ s ∈ Icc t₀ t₁, ∀ z y, |leviResolvent b V s z u y| ≤ B) ∧
      (∀ s ∈ Icc t₀ t₁, ∀ y,
        HolderWith H (1 / 2 : ℝ≥0) (fun z ↦ leviResolvent b V s z u y)) := by
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  obtain ⟨H₀, hH₀, hΦ_sub⟩ := exists_abs_leviResolvent_sub_space_le hbV (t₀ := t₀) ht₁u
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  set δ₀ : ℝ := u - t₁
  have hδ₀ : 0 < δ₀ := sub_pos.mpr ht₁u
  set T₀ : ℝ := max (u - t₀) 1
  have hT₀ : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set B : ℝ := C_Φ * (δ₀ ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * T₀) * (4 * π * δ₀) ^ (-d / 2)
  set H_r : ℝ := 2 * H₀ * (8 * π * δ₀) ^ (-d / 2)
  have hB_nn : 0 ≤ B := by positivity
  have hHr_nn : 0 ≤ H_r := by positivity
  set H_nn : ℝ≥0 := ⟨H_r, hHr_nn⟩
  refine ⟨B, H_nn, hB_nn, fun s hs z y ↦ ?_, fun s hs y ↦ ?_⟩
  · have hsu : s < u := hs.2.trans_lt ht₁u
    have hus_ge : δ₀ ≤ u - s := by
      simp only [δ₀]
      linarith [hs.2]
    have hus_le : u - s ≤ T₀ := (sub_le_sub_left hs.1 u).trans (le_max_left _ _)
    have hpeak : TauCeti.heatKernel (u - s) (y - z) ≤ (4 * π * δ₀) ^ (-d / 2) :=
      (TauCeti.heatKernel_le (sub_pos.mpr hsu) _).trans
        (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)))
    exact (hΦ_bd hsu z y).trans (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add_left (rpow_le_rpow_of_nonpos hδ₀ hus_ge (by norm_num)) 1) hCΦ.le)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le))
        (by positivity) (by positivity))
      hpeak (TauCeti.heatKernel_pos (sub_pos.mpr hsu) _).le (by positivity))
  · intro z₁ z₂
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (1 / 2 : ℝ≥0).coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul H_nn.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsu : s < u := hs.2.trans_lt ht₁u
    have hus_ge : δ₀ ≤ u - s := by
      simp only [δ₀]
      linarith [hs.2]
    have hpeak2 : ∀ ξ : EuclideanSpace ℝ ι,
        TauCeti.heatKernel (2 * (u - s)) ξ ≤ (8 * π * δ₀) ^ (-d / 2) := fun ξ ↦
      (TauCeti.heatKernel_le (by linarith [sub_pos.mpr hsu]) ξ).trans
        (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)))
    rw [Real.dist_eq, dist_eq_norm]
    simp only [H_nn, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc |leviResolvent b V s z₁ u y - leviResolvent b V s z₂ u y|
        ≤ H₀ * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) *
            (TauCeti.heatKernel (2 * (u - s)) (y - z₁) +
              TauCeti.heatKernel (2 * (u - s)) (y - z₂)) := hΦ_sub hs z₁ z₂ y
      _ ≤ H₀ * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) * (2 * (8 * π * δ₀) ^ (-d / 2)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hpeak2 (y - z₁), hpeak2 (y - z₂)]) (by positivity)
      _ = H_r * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
          simp only [H_r]
          ring

end SpatialHolder

/-! ### 2. Local-Agreement Uniform Boundedness of `leviResolvent` -/

section LocalAgreement

/-- Local-agreement uniform boundedness of `leviResolvent b₁ V₁ - leviResolvent b₂ V₂` near the
terminal time `u`: when `(b₁, V₁)` and `(b₂, V₂)` agree on `Icc (u - δ) u ×ˢ ball y₀ r` and
`y ∈ ball y₀ (r / 2)`, there exist `0 < τ₁ ≤ δ` and `K_Φ ≥ 0` such that
`|leviResolvent b₁ V₁ σ ξ u y - leviResolvent b₂ V₂ σ ξ u y| ≤ K_Φ` for all `σ ∈ Ioo (u - τ₁) u`
and all `ξ`. -/
theorem exists_abs_leviResolvent_sub_le_of_eqOn {ι : Type*} [Fintype ι]
    {α M L₁ K₁ L₂ K₂ : ℝ}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V₁ V₂ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV₁ : IsGlobalDriftPot α M L₁ K₁ b₁ V₁)
    (hbV₂ : IsGlobalDriftPot α M L₂ K₂ b₂ V₂)
    {u δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    {y₀ y : EuclideanSpace ℝ ι} (hy : y ∈ Metric.ball y₀ (r / 2))
    (heq : ∀ s ∈ Icc (u - δ) u, ∀ z ∈ Metric.ball y₀ r, b₁ s z = b₂ s z ∧ V₁ s z = V₂ s z) :
    ∃ τ₁ > 0, τ₁ ≤ δ ∧ ∃ K_Φ ≥ 0, ∀ ⦃σ : ℝ⦄, σ ∈ Ioo (u - τ₁) u → ∀ ξ : EuclideanSpace ℝ ι,
      |leviResolvent b₁ V₁ σ ξ u y - leviResolvent b₂ V₂ σ ξ u y| ≤ K_Φ := by
  obtain ⟨A₁, c₁, hA₁, hc₁_nn, hc₁_sum, hseed1, hiter1, hsum_it1⟩ :=
    exists_leviIter_gaussian_bound hbV₁
  obtain ⟨A₂, c₂, hA₂, hc₂_nn, hc₂_sum, hseed2, hiter2, hsum_it2⟩ :=
    exists_leviIter_gaussian_bound hbV₂
  obtain ⟨C_off, hCoff, hoff_bd⟩ :=
    exists_heatKernel_le_mul_of_norm_ge ι (ρ := r / 4) (by positivity)
  set τ₁ : ℝ := min (min δ 1) ((4 * A₁ * exp 1 + 1)⁻¹ ^ 2)
  have hτ₁_pos : 0 < τ₁ := lt_min (lt_min hδ zero_lt_one) (by positivity)
  have hτ₁_le_δ : τ₁ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ₁_le_one : τ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall_step : 2 * A₁ * exp 1 * √τ₁ ≤ 1 / 2 := by
    have hsqrt_le : √τ₁ ≤ (4 * A₁ * exp 1 + 1)⁻¹ :=
      (sqrt_le_sqrt (min_le_right _ _)).trans_eq (sqrt_sq (by positivity))
    refine (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [exp_pos (1 : ℝ)]
  let B₃ : Set (EuclideanSpace ℝ ι) := Metric.ball y₀ (3 * r / 4)
  have hB₃_sub : B₃ ⊆ Metric.ball y₀ r := Metric.ball_subset_ball (by linarith)
  have hout_dist : ∀ ⦃ξ : EuclideanSpace ℝ ι⦄, ξ ∉ B₃ → r / 4 ≤ ‖y - ξ‖ := by
    intro ξ hξ
    have hge : 3 * r / 4 ≤ dist ξ y₀ := not_lt.mp (by simpa [B₃, Metric.mem_ball] using hξ)
    have hlt : dist y y₀ < r / 2 := hy
    have htri : dist ξ y₀ ≤ dist y ξ + dist y y₀ := by
      rw [dist_comm y ξ]
      exact dist_triangle ξ y y₀
    rw [← dist_eq_norm]
    linarith
  let dSeq : ℕ → ℝ := fun n ↦ exp 1 * C_off * (c₁ n + c₂ n)
  have hd_nn : ∀ n, 0 ≤ dSeq n := fun n ↦ by
    have h1 := hc₁_nn n
    have h2 := hc₂_nn n
    dsimp only [dSeq]
    positivity
  have hd_sum : Summable dSeq := (hc₁_sum.add hc₂_sum).mul_left _
  have hout_iter : ∀ n ⦃σ : ℝ⦄, σ ∈ Ioo (u - τ₁) u → ∀ ⦃ξ : EuclideanSpace ℝ ι⦄, ξ ∉ B₃ →
      |leviIter b₁ V₁ n σ ξ u y - leviIter b₂ V₂ n σ ξ u y| ≤ dSeq n := by
    intro n σ hσ ξ hξ
    have huσ_pos : 0 < u - σ := sub_pos.mpr hσ.2
    have huσ_le1 : u - σ ≤ 1 := (by linarith [hσ.1] : u - σ ≤ τ₁).trans hτ₁_le_one
    have hrpow_off :
        (u - σ) ^ (((n : ℝ) - 1) / 2) * TauCeti.heatKernel (u - σ) (y - ξ) ≤ C_off := by
      calc (u - σ) ^ (((n : ℝ) - 1) / 2) * TauCeti.heatKernel (u - σ) (y - ξ)
          ≤ (u - σ) ^ (((n : ℝ) - 1) / 2) * (C_off * (u - σ)) :=
            mul_le_mul_of_nonneg_left (hoff_bd huσ_pos huσ_le1 (hout_dist hξ)) (by positivity)
        _ = C_off * (u - σ) ^ (((n : ℝ) + 1) / 2) := by
            have h1 : C_off * (u - σ) = C_off * (u - σ) ^ (1 : ℝ) := by rw [rpow_one]
            rw [h1, mul_left_comm, ← rpow_add huσ_pos]
            congr 2
            ring
        _ ≤ C_off * (u - σ) ^ (0 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_exponent_ge huσ_pos huσ_le1 (by positivity)) hCoff.le
        _ = C_off := by rw [rpow_zero, mul_one]
    have hex_le : exp (u - σ) ≤ exp 1 := exp_le_exp.mpr huσ_le1
    have hK_nn : 0 ≤ (u - σ) ^ (((n : ℝ) - 1) / 2) * TauCeti.heatKernel (u - σ) (y - ξ) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos huσ_pos _).le
    have hb1' : |leviIter b₁ V₁ n σ ξ u y| ≤ exp 1 * C_off * c₁ n := by
      have hc := hc₁_nn n
      calc |leviIter b₁ V₁ n σ ξ u y|
          ≤ (c₁ n * exp (u - σ)) *
              ((u - σ) ^ (((n : ℝ) - 1) / 2) * TauCeti.heatKernel (u - σ) (y - ξ)) := by
            refine (hiter1 n hσ.2 ξ y).trans_eq ?_
            ring
        _ ≤ (c₁ n * exp 1) * C_off :=
            mul_le_mul (mul_le_mul_of_nonneg_left hex_le hc) hrpow_off hK_nn (by positivity)
        _ = exp 1 * C_off * c₁ n := by ring
    have hb2' : |leviIter b₂ V₂ n σ ξ u y| ≤ exp 1 * C_off * c₂ n := by
      have hc := hc₂_nn n
      calc |leviIter b₂ V₂ n σ ξ u y|
          ≤ (c₂ n * exp (u - σ)) *
              ((u - σ) ^ (((n : ℝ) - 1) / 2) * TauCeti.heatKernel (u - σ) (y - ξ)) := by
            refine (hiter2 n hσ.2 ξ y).trans_eq ?_
            ring
        _ ≤ (c₂ n * exp 1) * C_off :=
            mul_le_mul (mul_le_mul_of_nonneg_left hex_le hc) hrpow_off hK_nn (by positivity)
        _ = exp 1 * C_off * c₂ n := by ring
    refine (abs_sub _ _).trans ((add_le_add hb1' hb2').trans_eq ?_)
    simp only [dSeq]
    ring
  let cSeq : ℕ → ℝ := Nat.rec 0 fun n cn ↦ (1 / 2 : ℝ) * (cn + dSeq n)
  have hc_nn : ∀ n, 0 ≤ cSeq n := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ m ih =>
        change 0 ≤ (1 / 2 : ℝ) * (cSeq m + dSeq m)
        linarith [hd_nn m]
  have hc_sum : Summable cSeq := by
    refine summable_of_sum_range_le hc_nn (c := ∑' n, dSeq n) fun N ↦ ?_
    have hrec_sum : ∑ n ∈ Finset.range (N + 1), cSeq n =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, cSeq n +
          (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, dSeq n := by
      rw [Finset.sum_range_succ']
      change (∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (cSeq k + dSeq k)) + 0 = _
      rw [add_zero, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    have hmon : ∑ n ∈ Finset.range N, cSeq n ≤ ∑ n ∈ Finset.range (N + 1), cSeq n := by
      rw [Finset.sum_range_succ]
      linarith [hc_nn N]
    exact (by linarith : ∑ n ∈ Finset.range N, cSeq n ≤ ∑ n ∈ Finset.range N, dSeq n).trans
      (hd_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hd_nn k)
  have hm_s1 := measurable_leviSeed hbV₁.continuous_drift hbV₁.continuous_pot
  have hint_pair : ∀ {b' : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {V' : ℝ → EuclideanSpace ℝ ι → ℝ} {c' : ℕ → ℝ} (m : ℕ),
      0 ≤ c' m →
      Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        leviIter b' V' m q.1.1 q.1.2 q.2.1 q.2.2) →
      (∀ ⦃t' u' : ℝ⦄, t' < u' → ∀ x' y',
        |leviIter b' V' m t' x' u' y'| ≤
          c' m * exp (u' - t') * (u' - t') ^ (((m : ℝ) - 1) / 2) *
            TauCeti.heatKernel (u' - t') (y' - x')) →
      ∀ ⦃s : ℝ⦄, s < u → ∀ z : EuclideanSpace ℝ ι,
      (∀ ⦃σ : ℝ⦄, σ ∈ Ioo s u →
        Integrable (fun ξ ↦ leviSeed b₁ V₁ s z σ ξ * leviIter b' V' m σ ξ u y)) ∧
      IntegrableOn (fun σ ↦ ∫ ξ, leviSeed b₁ V₁ s z σ ξ * leviIter b' V' m σ ξ u y) (Ioo s u) := by
    intro b' V' c' m hcm_nn hm_m hbd_m s hsu z
    have hinner : ∀ ⦃σ : ℝ⦄, σ ∈ Ioo s u →
        Integrable (fun ξ ↦ leviSeed b₁ V₁ s z σ ξ * leviIter b' V' m σ ξ u y) ∧
        ‖∫ ξ, leviSeed b₁ V₁ s z σ ξ * leviIter b' V' m σ ξ u y‖ ≤
          (A₁ * c' m * exp (u - s) * TauCeti.heatKernel (u - s) (y - z)) *
            ((σ - s) ^ (1 / 2 - 1 : ℝ) * (u - σ) ^ (((m : ℝ) + 1) / 2 - 1)) := by
      intro σ hσ
      have hsσ_pos : 0 < σ - s := sub_pos.mpr hσ.1
      have huσ_pos : 0 < u - σ := sub_pos.mpr hσ.2
      set c_ξ : ℝ := (A₁ * exp (σ - s) * (σ - s) ^ (-1 / 2 : ℝ)) *
        (c' m * exp (u - σ) * (u - σ) ^ (((m : ℝ) - 1) / 2))
      have hξ_dom := (integrable_heatKernel_mul_heatKernel hsσ_pos huσ_pos z y).const_mul c_ξ
      have hpt : ∀ ξ, ‖leviSeed b₁ V₁ s z σ ξ * leviIter b' V' m σ ξ u y‖ ≤
          c_ξ * (TauCeti.heatKernel (σ - s) (ξ - z) * TauCeti.heatKernel (u - σ) (y - ξ)) := by
        intro ξ
        rw [Real.norm_eq_abs, abs_mul]
        have hKξ : 0 ≤ TauCeti.heatKernel (σ - s) (ξ - z) :=
          (TauCeti.heatKernel_pos hsσ_pos _).le
        refine (mul_le_mul (hseed1 hσ.1 z ξ) (hbd_m hσ.2 ξ y) (abs_nonneg _)
          (by positivity)).trans_eq ?_
        simp only [c_ξ]
        ring
      have hm1 : Measurable (fun ξ : EuclideanSpace ℝ ι ↦ ((s, z), (σ, ξ))) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun ξ : EuclideanSpace ℝ ι ↦ ((σ, ξ), (u, y))) :=
        (measurable_const.prodMk measurable_id).prodMk measurable_const
      refine ⟨hξ_dom.mono' ((hm_s1.comp hm1).mul (hm_m.comp hm2)).aestronglyMeasurable
        (ae_of_all _ hpt), ?_⟩
      refine (norm_integral_le_of_norm_le hξ_dom (ae_of_all _ hpt)).trans_eq ?_
      rw [integral_const_mul, integral_heatKernel_mul_heatKernel hsσ_pos huσ_pos z y,
        show (σ - s) + (u - σ) = u - s by ring]
      have hexp_mul : exp (σ - s) * exp (u - σ) = exp (u - s) := by
        rw [← exp_add]
        congr 1
        ring
      simp only [c_ξ, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
        show ((m : ℝ) - 1) / 2 = ((m : ℝ) + 1) / 2 - 1 by ring]
      linear_combination
        A₁ * c' m * ((σ - s) ^ (1 / 2 - 1 : ℝ) *
          (u - σ) ^ (((m : ℝ) + 1) / 2 - 1)) * TauCeti.heatKernel (u - s) (y - z) * hexp_mul
    refine ⟨fun σ hσ ↦ (hinner hσ).1, ?_⟩
    have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((s, z), p)) :=
      measurable_const.prodMk measurable_id
    have hm2 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) :=
      measurable_id.prodMk measurable_const
    have hsm : StronglyMeasurable (fun σ : ℝ ↦
        ∫ ξ, leviSeed b₁ V₁ s z σ ξ * leviIter b' V' m σ ξ u y) :=
      ((hm_s1.comp hm1).mul (hm_m.comp hm2)).stronglyMeasurable.integral_prod_right'
    refine ((integrableOn_Ioo_sub_rpow_mul_sub_rpow hsu
      (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 2)).const_mul
      (A₁ * c' m * exp (u - s) * TauCeti.heatKernel (u - s) (y - z))).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    exact (hinner hσ).2
  have hin_iter : ∀ n ⦃s : ℝ⦄, s ∈ Ioo (u - τ₁) u → ∀ ⦃z : EuclideanSpace ℝ ι⦄, z ∈ B₃ →
      |leviIter b₁ V₁ n s z u y - leviIter b₂ V₂ n s z u y| ≤ cSeq n := by
    intro n
    induction n with
    | zero =>
        intro s hs z hz
        obtain ⟨hb_eq, hV_eq⟩ := heq s ⟨by linarith [hs.1, hτ₁_le_δ], hs.2.le⟩ z (hB₃_sub hz)
        rw [leviIter_zero, leviIter_zero, leviSeed_congr_left hb_eq hV_eq, sub_self, abs_zero]
        exact le_rfl
    | succ m ih =>
        intro s hs z hz
        have hsu : s < u := hs.2
        obtain ⟨hb_eq, hV_eq⟩ := heq s ⟨by linarith [hs.1, hτ₁_le_δ], hs.2.le⟩ z (hB₃_sub hz)
        simp only [leviIter_succ, hsu, ↓reduceIte]
        have hp1 := hint_pair m (hc₁_nn m) (measurable_leviIter hbV₁ m) (hiter1 m) hsu z
        have hp2 := hint_pair m (hc₂_nn m) (measurable_leviIter hbV₂ m) (hiter2 m) hsu z
        have hcongr_seed :
            (∫ σ in Ioo s u, ∫ ξ, leviSeed b₂ V₂ s z σ ξ * leviIter b₂ V₂ m σ ξ u y) =
              ∫ σ in Ioo s u, ∫ ξ, leviSeed b₁ V₁ s z σ ξ * leviIter b₂ V₂ m σ ξ u y :=
          setIntegral_congr_fun measurableSet_Ioo fun σ _ ↦
            integral_congr_ae (ae_of_all _ fun ξ ↦ by
              dsimp only
              rw [leviSeed_congr_left hb_eq hV_eq])
        rw [hcongr_seed, ← integral_sub hp1.2 hp2.2, ← Real.norm_eq_abs]
        have hcm_nn : 0 ≤ cSeq m + dSeq m := add_nonneg (hc_nn m) (hd_nn m)
        have hdom_σ : IntegrableOn
            (fun σ : ℝ ↦ (A₁ * exp 1 * (cSeq m + dSeq m)) *
              ((σ - s) ^ (1 / 2 - 1 : ℝ) * (u - σ) ^ (1 - 1 : ℝ)))
            (Ioo s u) :=
          (integrableOn_Ioo_sub_rpow_mul_sub_rpow hsu (by norm_num : (0 : ℝ) < 1 / 2)
            zero_lt_one).const_mul _
        refine (norm_integral_le_of_norm_le hdom_σ ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          have hσ_mem : σ ∈ Ioo (u - τ₁) u := ⟨hs.1.trans hσ.1, hσ.2⟩
          have hsσ_pos : 0 < σ - s := sub_pos.mpr hσ.1
          have hsσ_le1 : σ - s ≤ 1 := (by linarith [hs.1, hσ.2] : σ - s ≤ τ₁).trans hτ₁_le_one
          rw [← integral_sub (hp1.1 hσ) (hp2.1 hσ)]
          have hK_int := TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) hsσ_pos
          have hξ_int := (hK_int.comp_sub_right z).const_mul
            (A₁ * exp 1 * (σ - s) ^ (-1 / 2 : ℝ) * (cSeq m + dSeq m))
          refine (norm_integral_le_of_norm_le hξ_int (ae_of_all _ fun ξ ↦ ?_)).trans_eq ?_
          · rw [← mul_sub, Real.norm_eq_abs, abs_mul]
            have hdiff_ξ : |leviIter b₁ V₁ m σ ξ u y - leviIter b₂ V₂ m σ ξ u y| ≤
                cSeq m + dSeq m := by
              by_cases hξB : ξ ∈ B₃
              · linarith [ih hσ_mem hξB, hd_nn m]
              · linarith [hout_iter m hσ_mem hξB, hc_nn m]
            have hseed_ξ : |leviSeed b₁ V₁ s z σ ξ| ≤
                A₁ * exp 1 * (σ - s) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (σ - s) (ξ - z) :=
              (hseed1 hσ.1 z ξ).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsσ_le1) hA₁.le)
                  (by positivity))
                (TauCeti.heatKernel_pos hsσ_pos _).le)
            have hKξ_nn : 0 ≤ TauCeti.heatKernel (σ - s) (ξ - z) :=
              (TauCeti.heatKernel_pos hsσ_pos _).le
            refine (mul_le_mul hseed_ξ hdiff_ξ (abs_nonneg _) (by positivity)).trans_eq ?_
            ring
          · rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel (σ - s)) z,
              TauCeti.integral_heatKernel hsσ_pos, mul_one, sub_self, rpow_zero, mul_one,
              show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]
            ring
        · rw [integral_const_mul, integral_Ioo_sub_rpow_mul_sub_rpow hsu
            (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
          have hb_val : beta (1 / 2) 1 = 2 := by
            rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0)]
            field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
          rw [hb_val, show (1 : ℝ) / 2 + 1 - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
          have hsqrt_le : √(u - s) ≤ √τ₁ := sqrt_le_sqrt (by linarith [hs.1])
          calc A₁ * exp 1 * (cSeq m + dSeq m) * (√(u - s) * 2)
              = (2 * A₁ * exp 1 * √(u - s)) * (cSeq m + dSeq m) := by ring
            _ ≤ (2 * A₁ * exp 1 * √τ₁) * (cSeq m + dSeq m) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hcm_nn
            _ ≤ (1 / 2 : ℝ) * (cSeq m + dSeq m) := mul_le_mul_of_nonneg_right hsmall_step hcm_nn
            _ = cSeq (m + 1) := rfl
  set K_Φ : ℝ := max (∑' n, cSeq n) (∑' n, dSeq n)
  refine ⟨τ₁, hτ₁_pos, hτ₁_le_δ, K_Φ, (tsum_nonneg hc_nn).trans (le_max_left _ _), fun σ hσ ξ ↦ ?_⟩
  rw [leviResolvent_def, leviResolvent_def, ← (hsum_it1 hσ.2 ξ y).tsum_sub (hsum_it2 hσ.2 ξ y),
    ← Real.norm_eq_abs]
  have hsum_diff : Summable (fun n ↦ ‖leviIter b₁ V₁ n σ ξ u y - leviIter b₂ V₂ n σ ξ u y‖) := by
    by_cases hξB : ξ ∈ B₃
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hin_iter n hσ hξB) hc_sum
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hout_iter n hσ hξB) hd_sum
  refine (norm_tsum_le_tsum_norm hsum_diff).trans ?_
  by_cases hξB : ξ ∈ B₃
  · exact (hsum_diff.tsum_le_tsum
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hin_iter n hσ hξB) hc_sum).trans
      (le_max_left _ _)
  · exact (hsum_diff.tsum_le_tsum
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hout_iter n hσ hξB) hd_sum).trans
      (le_max_right _ _)

end LocalAgreement

end TauCeti.PDE
