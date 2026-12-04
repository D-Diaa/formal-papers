module

public import PaperLib.Probability.ParabolicSPDE.BesselGradMajorant

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Distributional Bessel Duality (Scalar)

This module establishes the pointwise Bessel duality identities, local integrability extraction
from compact smooth test pairings, and scalar distributional Bessel duality for
`besselPotentialOp s` (`0 < s < 2`, `s = 1`, and `s = 2`).

## Main Results

* `besselKernel_conv_besselDualityKernel_conv_two_sub_laplacian`: pointwise inversion
  `G_s ⋆ (R_s ⋆ (2 φ - Δ φ)) = φ` for `0 < s < 2` and `φ ∈ C_c²`.
* `besselDualityKernel_one_conv_two_sub_laplacian`: pointwise identity
  `R_1 ⋆ (2 φ - Δ φ) = G_1 ⋆ (φ - Δ φ)`.
* `besselDualityKernel_conv_heatKernel_two_sub_laplacian_det`: pointwise identity
  `R_{1 + δ} ⋆ (K_u ⋆ (2 ψ - Δ ψ)) = G_{1 - δ} ⋆ (K_u ⋆ (ψ - Δ ψ))`.
* `fderiv_besselKernel_conv_eq`: `∫ u, fderiv (G_s) u v * ψ (y - u) = fderiv (G_s ⋆ ψ) y v`
  for `s > 1`.
* `integral_besselPotentialOp_mul_besselDualityKernel_conv`,
  `integral_besselPotentialOp_one_mul_besselKernel_one_conv`,
  `integral_besselPotentialOp_two_mul_sub_laplacian`: scalar distributional Bessel duality.
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Real ENNReal Convolution FourierTransform RealInnerProductSpace Laplacian Gradient
open scoped ContDiff

namespace ProbabilityTheory

section PointwiseIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise Bessel duality inversion for `0 < s < 2` and `φ ∈ C_c²(E)`:
`G_s ⋆ (R_s ⋆ (2 φ - Δ φ)) = φ`. -/
theorem besselKernel_conv_besselDualityKernel_conv_two_sub_laplacian {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∀ x : E,
      (besselKernel s ⋆ (besselDualityKernel s ⋆ fun y => 2 * φ y - Δ φ y)) x = φ x := by
  set ψ₂ : E → ℝ := fun y => 2 * φ y - Δ φ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hφ.continuous).sub hφ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have hR := integrable_besselDualityKernel (E := E) hs0 hs2
  have hG := integrable_besselKernel (E := E) hs0
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hae : (besselKernel s ⋆ (besselDualityKernel s ⋆ ψ₂)) =ᵐ[volume] φ := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hG (integrable_convolution_real hR hψ₂_int)) hφ_int fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = φ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hφ hc x
      rw [convolution_lsmul_swap]
      simpa [ψ₂] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (φ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2
    rw [fourier_convolution_real hG (integrable_convolution_real hR hψ₂_int),
      fourier_convolution_real hR hψ₂_int,
      fourier_besselKernel hs0, fourier_besselDualityKernel hs0 hs2]
    have hcancel : (1 + c) ^ (-(s / 2)) * ((1 + c) ^ (s / 2) / (2 + c)) = (2 + c)⁻¹ := by
      rw [mul_div_assoc', ← Real.rpow_add h1c, neg_add_cancel, Real.rpow_zero, one_div]
    calc (((1 + c) ^ (-(s / 2)) : ℝ) : ℂ) *
            ((((1 + c) ^ (s / 2) / (2 + c) : ℝ) : ℂ) * 𝓕 (fun x => (ψ₂ x : ℂ)) ξ)
        = ((((1 + c) ^ (-(s / 2)) * ((1 + c) ^ (s / 2) / (2 + c)) : ℝ) : ℂ)) *
            𝓕 (fun x => (ψ₂ x : ℂ)) ξ := by rw [← mul_assoc, ← Complex.ofReal_mul]
      _ = (((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₂ x : ℂ)) ξ := by rw [hcancel]
      _ = 𝓕 (fun x => (φ x : ℂ)) ξ := hf2
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  have hM₂' : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hRψ₂_cont := continuous_convolution_of_integrable_of_bdd_continuous hR hψ₂_cont M₂ hM₂'
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hG hRψ₂_cont _
    (abs_convolution_le_of_bdd hR hψ₂_cont hM₂')
  exact fun x => congr_fun (hcL.ae_eq_iff_eq volume hφ.continuous |>.1 hae) x

/-- Pointwise endpoint identity at `s = 1` for `φ ∈ C_c²(E)`:
`R_1 ⋆ (2 φ - Δ φ) = G_1 ⋆ (φ - Δ φ)`. -/
theorem besselDualityKernel_one_conv_two_sub_laplacian
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∀ x : E,
      (besselDualityKernel 1 ⋆ fun y => 2 * φ y - Δ φ y) x =
        (besselKernel 1 ⋆ fun y => φ y - Δ φ y) x := by
  set ψ₂ : E → ℝ := fun y => 2 * φ y - Δ φ y
  set ψ₁ : E → ℝ := fun y => φ y - Δ φ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hφ.continuous).sub hφ.continuous_laplacian
  have hψ₁_cont : Continuous ψ₁ := hφ.continuous.sub hφ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  have hψ₁_cs : HasCompactSupport ψ₁ := hc.sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hψ₁_int : Integrable ψ₁ volume := hψ₁_cont.integrable_of_hasCompactSupport hψ₁_cs
  have hR := integrable_besselDualityKernel (E := E) zero_lt_one one_lt_two
  have hG := integrable_besselKernel (E := E) zero_lt_one
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hG2_1 := integrable_shiftedBesselKernel (E := E) zero_lt_one zero_lt_two
  have hae : (besselDualityKernel 1 ⋆ ψ₂) =ᵐ[volume] (besselKernel 1 ⋆ ψ₁) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hR hψ₂_int) (integrable_convolution_real hG hψ₁_int) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = φ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hφ hc x
      rw [convolution_lsmul_swap]; simpa [ψ₂] using h
    have h1 : shiftedBesselKernel 1 2 ⋆ ψ₁ = φ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_one hφ hc x
      rw [convolution_lsmul_swap]; simpa [ψ₁] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (φ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    have hf1 : 𝓕 (fun x : E => (shiftedBesselKernel 1 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ = 𝓕 (fun x : E => (φ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_1 hψ₁_int, h1]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    rw [fourier_shiftedBesselKernel zero_lt_one zero_lt_two] at hf1
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2 hf1
    have hrel : (((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₂ x : ℂ)) ξ =
        (((1 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₁ x : ℂ)) ξ := hf2.trans hf1.symm
    rw [fourier_convolution_real hR hψ₂_int, fourier_convolution_real hG hψ₁_int,
      fourier_besselDualityKernel zero_lt_one one_lt_two, fourier_besselKernel zero_lt_one]
    have hsplit : (((1 + c) ^ ((1 : ℝ) / 2) / (2 + c) : ℝ) : ℂ) =
        (((1 + c) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hsplit, mul_assoc, hrel, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1c]
    congr 1; ring
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  obtain ⟨M₁, hM₁⟩ := hψ₁_cont.bounded_above_of_compact_support hψ₁_cs
  have hM₂' : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₁' : ∀ x : E, |ψ₁ x| ≤ M₁ := fun x => by simpa [Real.norm_eq_abs] using hM₁ x
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hψ₂_cont M₂ hM₂'
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hG hψ₁_cont M₁ hM₁'
  exact fun x => congr_fun (hcL.ae_eq_iff_eq volume hcR |>.1 hae) x

/-- Pointwise deterministic duality identity for `0 < δ < 1`, `u > 0`, and `ψ ∈ C_c²(E)`:
`R_{1 + δ} ⋆ (K_u ⋆ (2 ψ - Δ ψ)) = G_{1 - δ} ⋆ (K_u ⋆ (ψ - Δ ψ))`. -/
theorem besselDualityKernel_conv_heatKernel_two_sub_laplacian_det {δ u : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : 0 < u)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∀ x : E,
      (besselDualityKernel (1 + δ) ⋆ (heatKernel u ⋆ fun y => 2 * ψ y - Δ ψ y)) x =
        (besselKernel (1 - δ) ⋆ (heatKernel u ⋆ fun y => ψ y - Δ ψ y)) x := by
  set ψ₂ : E → ℝ := fun y => 2 * ψ y - Δ ψ y
  set ψ₁ : E → ℝ := fun y => ψ y - Δ ψ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hψ.continuous).sub hψ.continuous_laplacian
  have hψ₁_cont : Continuous ψ₁ := hψ.continuous.sub hψ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  have hψ₁_cs : HasCompactSupport ψ₁ := hc.sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hψ₁_int : Integrable ψ₁ volume := hψ₁_cont.integrable_of_hasCompactSupport hψ₁_cs
  have hR := integrable_besselDualityKernel (E := E) (by linarith : 0 < 1 + δ) (by linarith)
  have hG := integrable_besselKernel (E := E) (sub_pos.2 hδ1)
  have hK := integrable_heatKernel (E := E) hu
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hG2_1 := integrable_shiftedBesselKernel (E := E) zero_lt_one zero_lt_two
  have hae : (besselDualityKernel (1 + δ) ⋆ (heatKernel u ⋆ ψ₂)) =ᵐ[volume]
      (besselKernel (1 - δ) ⋆ (heatKernel u ⋆ ψ₁)) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hR (integrable_convolution_real hK hψ₂_int))
      (integrable_convolution_real hG (integrable_convolution_real hK hψ₁_int)) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = ψ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hψ hc x
      rw [convolution_lsmul_swap]; simpa [ψ₂] using h
    have h1 : shiftedBesselKernel 1 2 ⋆ ψ₁ = ψ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_one hψ hc x
      rw [convolution_lsmul_swap]; simpa [ψ₁] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (ψ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    have hf1 : 𝓕 (fun x : E => (shiftedBesselKernel 1 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ = 𝓕 (fun x : E => (ψ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_1 hψ₁_int, h1]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    rw [fourier_shiftedBesselKernel zero_lt_one zero_lt_two] at hf1
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2 hf1
    have hrel : (((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₂ x : ℂ)) ξ =
        (((1 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₁ x : ℂ)) ξ := hf2.trans hf1.symm
    rw [fourier_convolution_real hR (integrable_convolution_real hK hψ₂_int),
      fourier_convolution_real hK hψ₂_int,
      fourier_convolution_real hG (integrable_convolution_real hK hψ₁_int),
      fourier_convolution_real hK hψ₁_int,
      fourier_besselDualityKernel (by linarith) (by linarith),
      fourier_besselKernel (sub_pos.2 hδ1)]
    have hsplit : (((1 + c) ^ ((1 + δ) / 2) / (2 + c) : ℝ) : ℂ) =
        (((1 + c) ^ ((1 + δ) / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hsplit]
    calc (((1 + c) ^ ((1 + δ) / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) *
            (𝓕 (fun x : E => (heatKernel u x : ℂ)) ξ * 𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ)
        = (((1 + c) ^ ((1 + δ) / 2) : ℝ) : ℂ) * 𝓕 (fun x : E => (heatKernel u x : ℂ)) ξ *
            ((((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ) := by ring
      _ = (((1 + c) ^ ((1 + δ) / 2) : ℝ) : ℂ) * 𝓕 (fun x : E => (heatKernel u x : ℂ)) ξ *
            ((((1 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ) := by rw [hrel]
      _ = ((((1 + c) ^ ((1 + δ) / 2) * (1 + c)⁻¹ : ℝ) : ℂ)) *
            (𝓕 (fun x : E => (heatKernel u x : ℂ)) ξ * 𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ) := by
          rw [Complex.ofReal_mul]; ring
      _ = (((1 + c) ^ (-((1 - δ) / 2)) : ℝ) : ℂ) *
            (𝓕 (fun x : E => (heatKernel u x : ℂ)) ξ * 𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ) := by
          congr 2
          rw [← Real.rpow_neg_one, ← Real.rpow_add h1c]
          congr 1; ring
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  obtain ⟨M₁, hM₁⟩ := hψ₁_cont.bounded_above_of_compact_support hψ₁_cs
  have hM₂' : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₁' : ∀ x : E, |ψ₁ x| ≤ M₁ := fun x => by simpa [Real.norm_eq_abs] using hM₁ x
  have hKψ₂_cont := continuous_convolution_of_integrable_of_bdd_continuous hK hψ₂_cont M₂ hM₂'
  have hKψ₁_cont := continuous_convolution_of_integrable_of_bdd_continuous hK hψ₁_cont M₁ hM₁'
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hKψ₂_cont _
    (abs_convolution_le_of_bdd hK hψ₂_cont hM₂')
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hG hKψ₁_cont _
    (abs_convolution_le_of_bdd hK hψ₁_cont hM₁')
  exact fun x => congr_fun (hcL.ae_eq_iff_eq volume hcR |>.1 hae) x

/-- Differentiating `k ⋆ ψ` under the integral sign for `k ∈ L¹(E)` and `C¹` bounded `ψ` with
bounded continuous Fréchet derivative `ψ'`. -/
theorem hasFDerivAt_convolution_of_integrable_of_bdd {k ψ : E → ℝ} {ψ' : E → E →L[ℝ] ℝ}
    (hk : Integrable k volume) (hψ : ∀ z : E, HasFDerivAt ψ (ψ' z) z)
    (hψ_cont : Continuous ψ) (hψ'_cont : Continuous ψ')
    {M₀ M₁ : ℝ} (hM₀ : ∀ z : E, |ψ z| ≤ M₀) (hM₁ : ∀ z : E, ‖ψ' z‖ ≤ M₁) :
    (∀ y : E, HasFDerivAt (k ⋆ ψ) (∫ u : E, k u • ψ' (y - u)) y) ∧
    Continuous (fun y : E => ∫ u : E, k u • ψ' (y - u)) ∧
    ∀ y : E, ‖∫ u : E, k u • ψ' (y - u)‖ ≤ M₁ * ∫ u : E, |k u| := by
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (ψ' 0)).trans (hM₁ 0)
  have hconv_eq : (k ⋆ ψ) = fun z => ∫ u : E, k u * ψ (z - u) := by
    ext z; simp [convolution_def]
  have hfderiv : ∀ y : E, HasFDerivAt (k ⋆ ψ) (∫ u : E, k u • ψ' (y - u)) y := fun y => by
    rw [hconv_eq]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
      (F := fun z u => k u * ψ (z - u)) (F' := fun z u => k u • ψ' (z - u))
      (bound := fun u => |k u| * M₁) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        hk.aestronglyMeasurable.mul
          (hψ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · refine (hk.norm.const_mul (max M₀ 0)).mono'
        (hk.aestronglyMeasurable.mul
          (hψ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (max M₀ 0)]
      exact mul_le_mul_of_nonneg_left ((hM₀ (y - u)).trans (le_max_left _ _)) (abs_nonneg _)
    · exact hk.aestronglyMeasurable.smul
        (hψ'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun u z _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM₁ (z - u)) (abs_nonneg _)
    · exact hk.norm.mul_const M₁
    · exact Eventually.of_forall fun u z _ => by
        simpa using ((hψ (z - u)).comp z ((hasFDerivAt_id z).sub_const u)).const_mul (k u)
  have hcont : Continuous (fun y : E => ∫ u : E, k u • ψ' (y - u)) := by
    refine MeasureTheory.continuous_of_dominated
      (F := fun y u => k u • ψ' (y - u)) (bound := fun u => |k u| * M₁) ?_ ?_ ?_ ?_
    · intro y
      exact hk.aestronglyMeasurable.smul
        (hψ'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro y
      exact Eventually.of_forall fun u => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM₁ (y - u)) (abs_nonneg _)
    · exact hk.norm.mul_const M₁
    · exact Eventually.of_forall fun u =>
        (hψ'_cont.comp (continuous_id.sub continuous_const)).const_smul (k u)
  refine ⟨hfderiv, hcont, fun y => ?_⟩
  calc ‖∫ u : E, k u • ψ' (y - u)‖
      ≤ ∫ u : E, ‖k u • ψ' (y - u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : E, M₁ * |k u| := by
        refine integral_mono ((hk.norm.const_mul M₁).mono'
          (hk.aestronglyMeasurable.smul
            (hψ'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm
          (Eventually.of_forall fun u => ?_)) (hk.norm.const_mul M₁) fun u => ?_
        · rw [norm_norm, norm_smul, Real.norm_eq_abs, mul_comm M₁]
          exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, mul_comm M₁]
          exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _)
    _ = M₁ * ∫ u : E, |k u| := integral_const_mul _ _

/-- Heat-kernel integration by parts: for `t > 0` and bounded `C¹` function `ψ` with bounded
continuous derivative `ψ'`, `∫ u, fderiv (K_t) u v * ψ (y - u) = ∫ u, K_t u * ψ' (y - u) v`. -/
theorem integral_fderiv_heatKernel_mul {t : ℝ} (ht : 0 < t)
    {ψ : E → ℝ} {ψ' : E → E →L[ℝ] ℝ}
    (hψ : ∀ z : E, HasFDerivAt ψ (ψ' z) z)
    (hψ_cont : Continuous ψ) (hψ'_cont : Continuous ψ')
    {M₀ M₁ : ℝ} (hM₀ : ∀ z : E, |ψ z| ≤ M₀) (hM₁ : ∀ z : E, ‖ψ' z‖ ≤ M₁)
    (y v : E) :
    ∫ u : E, fderiv ℝ (heatKernel t : E → ℝ) u v * ψ (y - u) =
      ∫ u : E, heatKernel t u * ψ' (y - u) v := by
  have hK := integrable_heatKernel (E := E) ht
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (ψ 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (ψ' 0)).trans (hM₁ 0)
  set G : ℝ → ℝ := fun h => (heatKernel t ⋆ ψ) (y + h • v)
  have hconv_fd := (hasFDerivAt_convolution_of_integrable_of_bdd hK hψ hψ_cont hψ'_cont hM₀ hM₁).1 y
  have hconv_fd' : HasFDerivAt (heatKernel t ⋆ ψ) (∫ u : E, heatKernel t u • ψ' (y - u))
      (y + (0 : ℝ) • v) := by simpa using hconv_fd
  have hline : HasDerivAt (fun h : ℝ => y + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hG1 : HasDerivAt G ((∫ u : E, heatKernel t u • ψ' (y - u)) v) 0 := by
    change HasDerivAt ((heatKernel t ⋆ ψ) ∘ fun h : ℝ => y + h • v) _ 0
    exact hconv_fd'.comp_hasDerivAt (0 : ℝ) hline
  have hG1_val : (∫ u : E, heatKernel t u • ψ' (y - u)) v =
      ∫ u : E, heatKernel t u * ψ' (y - u) v := by
    have hint : Integrable (fun u : E => heatKernel t u • ψ' (y - u)) volume := by
      refine (hK.norm.mul_const M₁).mono'
        (hK.aestronglyMeasurable.smul
          (hψ'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht u)]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (heatKernel_pos ht u).le
    rw [ContinuousLinearMap.integral_apply hint v]
    simp only [smul_apply, smul_eq_mul]
  rw [hG1_val] at hG1
  have hG_swap : G = fun h => ∫ w : E, heatKernel t (y + h • v - w) * ψ w := by
    ext h; dsimp only [G]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
  set C_t : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (‖v‖ ^ 2 / (4 * t))
  have hC_t : 0 ≤ C_t := by dsimp only [C_t]; positivity
  set B_t : ℝ := ‖v‖ * (2 * t)⁻¹ * M₀ * C_t
  have hB_t : 0 ≤ B_t := by dsimp only [B_t]; positivity
  have hheat_dom : ∀ (h : ℝ) (w : E), |h| < 1 →
      heatKernel t (y + h • v - w) ≤ C_t * heatKernel (2 * t) (y - w) := fun h w hh => by
    rw [heatKernel_apply, heatKernel_apply]
    set z : E := y + h • v - w
    have hz_tri : ‖y - w‖ ≤ ‖z‖ + ‖v‖ := by
      have heq : y - w = z - h • v := by dsimp only [z]; abel
      rw [heq]
      calc ‖z - h • v‖ ≤ ‖z‖ + ‖h • v‖ := norm_sub_le _ _
        _ = ‖z‖ + |h| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖z‖ + 1 * ‖v‖ := by gcongr
        _ = ‖z‖ + ‖v‖ := by rw [one_mul]
    have hsq : ‖y - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have h1 : ‖y - w‖ ^ 2 ≤ (‖z‖ + ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz_tri 2
      nlinarith [sq_nonneg (‖z‖ - ‖v‖)]
    have hexp : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤
        Real.exp (‖v‖ ^ 2 / (4 * t)) * Real.exp (-‖y - w‖ ^ 2 / (4 * (2 * t))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h8t : 0 < 8 * t := by positivity
      have hnum : -(2 * ‖z‖ ^ 2) ≤ 2 * ‖v‖ ^ 2 - ‖y - w‖ ^ 2 := by linarith
      calc -‖z‖ ^ 2 / (4 * t) = -(2 * ‖z‖ ^ 2) / (8 * t) := by ring
        _ ≤ (2 * ‖v‖ ^ 2 - ‖y - w‖ ^ 2) / (8 * t) := div_le_div_of_nonneg_right hnum h8t.le
        _ = ‖v‖ ^ 2 / (4 * t) + -‖y - w‖ ^ 2 / (4 * (2 * t)) := by ring
    have hpre : (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (4 * π * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      rw [show 4 * π * (2 * t) = 2 * (4 * π * t) by ring,
        Real.mul_rpow zero_le_two (by positivity), ← mul_assoc,
        ← Real.rpow_add zero_lt_two,
        show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [hpre]
    calc (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (4 * π * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))
        ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (4 * π * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (Real.exp (‖v‖ ^ 2 / (4 * t)) * Real.exp (-‖y - w‖ ^ 2 / (4 * (2 * t)))) := by gcongr
      _ = C_t * ((4 * π * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖y - w‖ ^ 2 / (4 * (2 * t)))) := by dsimp only [C_t]; ring
  have hbound_int : Integrable (fun w : E => B_t * ((‖y - w‖ + ‖v‖) * heatKernel (2 * t) (y - w)))
      volume := by
    have h1 : Integrable (fun u : E => ‖u‖ * heatKernel (2 * t) u) volume :=
      integrable_norm_mul_heatKernel (E := E) (by positivity : 0 < 2 * t)
    have h2 : Integrable (fun u : E => ‖v‖ * heatKernel (2 * t) u) volume :=
      (integrable_heatKernel (E := E) (by positivity : 0 < 2 * t)).const_mul ‖v‖
    have h12 : Integrable (fun u : E => (‖u‖ + ‖v‖) * heatKernel (2 * t) u) volume :=
      (h1.add h2).congr (Eventually.of_forall fun u => by simp only [Pi.add_apply, add_mul])
    exact (h12.comp_sub_left y).const_mul B_t
  have hG2 : HasDerivAt G (∫ w : E, fderiv ℝ (heatKernel t : E → ℝ) (y - w) v * ψ w) 0 := by
    rw [hG_swap]
    have hG2_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (F := fun (h : ℝ) (w : E) => heatKernel t (y + h • v - w) * ψ w)
      (F' := fun (h : ℝ) (w : E) => fderiv ℝ (heatKernel t : E → ℝ) (y + h • v - w) v * ψ w)
      (bound := fun w => B_t * ((‖y - w‖ + ‖v‖) * heatKernel (2 * t) (y - w)))
      ?_ ?_ ?_ ?_ hbound_int ?_).2
    · simpa only [zero_smul, add_zero] using hG2_raw
    · exact Eventually.of_forall fun h =>
        (((contDiff_heatKernel (E := E) (k := 0) t).continuous.comp
          (continuous_const.sub continuous_id)).mul hψ_cont).aestronglyMeasurable
    · refine ((hK.comp_sub_left y).norm.const_mul M₀).mono'
        ((((contDiff_heatKernel (E := E) (k := 0) t).continuous.comp
          (continuous_const.sub continuous_id)).mul hψ_cont).aestronglyMeasurable)
        (Eventually.of_forall fun w => ?_)
      simp only [zero_smul, add_zero, norm_mul, Real.norm_eq_abs,
        abs_of_pos (heatKernel_pos ht (y - w)), mul_comm M₀]
      exact mul_le_mul_of_nonneg_left (hM₀ w) (heatKernel_pos ht (y - w)).le
    · have hcont_fd : Continuous (fun w : E =>
          fderiv ℝ (heatKernel t : E → ℝ) (y + (0 : ℝ) • v - w) v * ψ w) := by
        have heq : (fun w : E => fderiv ℝ (heatKernel t : E → ℝ) (y + (0 : ℝ) • v - w) v * ψ w) =
            fun w => (-⟪y - w, v⟫ * ((2 * t)⁻¹ * heatKernel t (y - w))) * ψ w := by
          ext w; simp only [zero_smul, add_zero, fderiv_heatKernel ht]
        rw [heq]
        exact (((continuous_inner.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)).neg.mul
          (continuous_const.mul ((contDiff_heatKernel (E := E) (k := 0) t).continuous.comp
            (continuous_const.sub continuous_id)))).mul hψ_cont)
      exact hcont_fd.aestronglyMeasurable
    · refine Eventually.of_forall fun w h hh => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      rw [fderiv_heatKernel ht, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul,
        abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * t)), abs_of_pos (heatKernel_pos ht _)]
      have hcs : |⟪y + h • v - w, v⟫| ≤ ‖y + h • v - w‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have hnorm : ‖y + h • v - w‖ ≤ ‖y - w‖ + ‖v‖ := by
        have heq : y + h • v - w = (y - w) + h • v := by abel
        rw [heq]
        calc ‖(y - w) + h • v‖ ≤ ‖y - w‖ + ‖h • v‖ := norm_add_le _ _
          _ = ‖y - w‖ + |h| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖y - w‖ + 1 * ‖v‖ := by gcongr
          _ = ‖y - w‖ + ‖v‖ := by rw [one_mul]
      have hKt_nn : 0 ≤ heatKernel t (y + h • v - w) := (heatKernel_pos ht _).le
      have hK_nn : 0 ≤ heatKernel (2 * t) (y - w) := (heatKernel_pos (by positivity) _).le
      have hψ_le := hM₀ w
      have hhd := hheat_dom h w hh
      calc |⟪y + h • v - w, v⟫| * ((2 * t)⁻¹ * heatKernel t (y + h • v - w)) * |ψ w|
          ≤ (‖y + h • v - w‖ * ‖v‖) *
              ((2 * t)⁻¹ * (C_t * heatKernel (2 * t) (y - w))) * M₀ := by gcongr
        _ ≤ ((‖y - w‖ + ‖v‖) * ‖v‖) *
              ((2 * t)⁻¹ * (C_t * heatKernel (2 * t) (y - w))) * M₀ := by gcongr
        _ = B_t * ((‖y - w‖ + ‖v‖) * heatKernel (2 * t) (y - w)) := by dsimp only [B_t]; ring
    · refine Eventually.of_forall fun w h _ => ?_
      have haff : HasDerivAt (fun r : ℝ => y + r • v - w) v h := by
        simpa using (((hasDerivAt_id h).smul_const v).const_add y).sub_const w
      have hK_fd := hasFDerivAt_heatKernel (E := E) ht (y + h • v - w)
      have hcomp := (hK_fd.comp_hasDerivAt h haff).mul_const (ψ w)
      rwa [← hK_fd.fderiv] at hcomp
  have heq := hG2.unique hG1
  have hchg : ∫ w : E, fderiv ℝ (heatKernel t : E → ℝ) (y - w) v * ψ w =
      ∫ u : E, fderiv ℝ (heatKernel t : E → ℝ) u v * ψ (y - u) := by
    have h := integral_sub_left_eq_self
      (fun u : E => fderiv ℝ (heatKernel t : E → ℝ) u v * ψ (y - u)) volume y
    simpa only [sub_sub_cancel] using h
  exact hchg.symm.trans heq

/-- For `s > 1` and bounded `C¹` function `ψ` with bounded continuous derivative `ψ'`,
`∫ u, fderiv (G_s) u v * ψ (y - u) = fderiv (G_s ⋆ ψ) y v`. -/
theorem fderiv_besselKernel_conv_eq {s : ℝ} (hs1 : 1 < s)
    {ψ : E → ℝ} {ψ' : E → E →L[ℝ] ℝ}
    (hψ : ∀ z : E, HasFDerivAt ψ (ψ' z) z)
    (hψ_cont : Continuous ψ) (hψ'_cont : Continuous ψ')
    {M₀ M₁ : ℝ} (hM₀ : ∀ z : E, |ψ z| ≤ M₀) (hM₁ : ∀ z : E, ‖ψ' z‖ ≤ M₁)
    (y v : E) :
    ∫ u : E, fderiv ℝ (besselKernel s : E → ℝ) u v * ψ (y - u) =
      fderiv ℝ (besselKernel s ⋆ ψ) y v := by
  have hs0 : 0 < s := by linarith
  have hG_int := integrable_besselKernel (E := E) hs0
  have hG_pos : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (ψ 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (ψ' 0)).trans (hM₁ 0)
  have hfd_conv := (hasFDerivAt_convolution_of_integrable_of_bdd hG_int hψ hψ_cont hψ'_cont
    hM₀ hM₁).1 y
  have hrhs_eq : fderiv ℝ (besselKernel s ⋆ ψ) y v =
      ∫ u : E, besselKernel s u * ψ' (y - u) v := by
    rw [hfd_conv.fderiv]
    have hint : Integrable (fun u : E => besselKernel s u • ψ' (y - u)) volume := by
      refine (hG_int.norm.mul_const M₁).mono'
        (hG_int.aestronglyMeasurable.smul
          (hψ'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel_nonneg hs0 u)]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (besselKernel_nonneg hs0 u)
    rw [ContinuousLinearMap.integral_apply hint v]
    simp only [smul_apply, smul_eq_mul]
  rw [hrhs_eq]
  set Ginv : ℝ := (Real.Gamma (s / 2))⁻¹
  set F₁ : ℝ × E → ℝ := fun p =>
    Ginv * (p.1 ^ (s / 2 - 1) * Real.exp (-p.1) *
      (-⟪p.2, v⟫ * ((2 * p.1)⁻¹ * heatKernel p.1 p.2)) * ψ (y - p.2))
  set F₂ : ℝ × E → ℝ := fun p =>
    Ginv * (p.1 ^ (s / 2 - 1) * Real.exp (-p.1) * heatKernel p.1 p.2 * ψ' (y - p.2) v)
  have hmK := measurable_heatKernel_prod E
  have hF₁_meas : Measurable F₁ :=
    measurable_const.mul ((((measurable_fst.pow_const _).mul
      (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul
      (((continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg.measurable).mul
        ((measurable_const.mul measurable_fst).inv.mul hmK))).mul
      (hψ_cont.comp (continuous_const.sub continuous_snd)).measurable)
  have hF₂_meas : Measurable F₂ :=
    measurable_const.mul ((((measurable_fst.pow_const _).mul
      (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul hmK).mul
      ((hψ'_cont.comp (continuous_const.sub continuous_snd)).clm_apply continuous_const).measurable)
  set M_heat : ℝ := ∫ u : E, ‖u‖ * heatKernel 1 u
  have hM_heat_nn : 0 ≤ M_heat :=
    integral_nonneg fun u => mul_nonneg (norm_nonneg u) (heatKernel_pos zero_lt_one u).le
  have hF₁_prod : Integrable F₁ ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    rw [integrable_prod_iff hF₁_meas.aestronglyMeasurable]
    have hsec : ∀ t : ℝ, 0 < t → Integrable (fun u : E => F₁ (t, u)) volume := fun t ht => by
      have hmom : Integrable (fun u : E => ‖u‖ * heatKernel t u) volume :=
        integrable_norm_mul_heatKernel (E := E) ht
      set c_t : ℝ := Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) * ((2 * t)⁻¹ * ‖v‖) * M₀)
      refine (hmom.const_mul c_t).mono'
        (hF₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      dsimp only [F₁, c_t]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul,
        abs_of_pos (inv_pos.2 hG_pos), abs_of_pos (Real.rpow_pos_of_pos ht _),
        abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * t)),
        abs_of_pos (heatKernel_pos ht u)]
      have hcs : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have hψ_le := hM₀ (y - u)
      have hK_nn : 0 ≤ heatKernel t u := (heatKernel_pos ht u).le
      calc Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) *
              (|⟪u, v⟫| * ((2 * t)⁻¹ * heatKernel t u)) * |ψ (y - u)|)
          ≤ Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) *
              ((‖u‖ * ‖v‖) * ((2 * t)⁻¹ * heatKernel t u)) * M₀) := by gcongr
        _ = Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) * ((2 * t)⁻¹ * ‖v‖) * M₀) *
              (‖u‖ * heatKernel t u) := by ring
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono hsec, ?_⟩
    set C₁ : ℝ := Ginv * (2 : ℝ)⁻¹ * ‖v‖ * M₀ * M_heat
    have hdom := (integrableOn_Ioi_rpow_mul_exp_neg_mul (α := (s - 1) / 2) (c := 1)
      (by linarith) zero_lt_one).const_mul C₁
    refine hdom.mono' hF₁_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hmom : Integrable (fun u : E => ‖u‖ * heatKernel t u) volume :=
      integrable_norm_mul_heatKernel (E := E) ht
    set c_t : ℝ := Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) * ((2 * t)⁻¹ * ‖v‖) * M₀)
    have hc_t_nn : 0 ≤ c_t := by dsimp only [c_t, Ginv]; positivity
    have hle : ∫ u : E, ‖F₁ (t, u)‖ ≤ c_t * (Real.sqrt t * M_heat) := by
      calc ∫ u : E, ‖F₁ (t, u)‖
          ≤ ∫ u : E, c_t * (‖u‖ * heatKernel t u) := by
            refine integral_mono (hsec t ht).norm (hmom.const_mul c_t) fun u => ?_
            dsimp only [F₁, c_t]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul,
              abs_of_pos (inv_pos.2 hG_pos), abs_of_pos (Real.rpow_pos_of_pos ht _),
              abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * t)),
              abs_of_pos (heatKernel_pos ht u)]
            have hcs : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
            have hψ_le := hM₀ (y - u)
            have hK_nn : 0 ≤ heatKernel t u := (heatKernel_pos ht u).le
            calc Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) *
                    (|⟪u, v⟫| * ((2 * t)⁻¹ * heatKernel t u)) * |ψ (y - u)|)
                ≤ Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) *
                    ((‖u‖ * ‖v‖) * ((2 * t)⁻¹ * heatKernel t u)) * M₀) := by gcongr
              _ = Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) * ((2 * t)⁻¹ * ‖v‖) * M₀) *
                    (‖u‖ * heatKernel t u) := by ring
        _ = c_t * ∫ u : E, ‖u‖ * heatKernel t u := integral_const_mul _ _
        _ = c_t * (Real.sqrt t * M_heat) := by rw [integral_norm_mul_heatKernel (E := E) ht]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), one_mul]
    refine hle.trans_eq ?_
    dsimp only [c_t, C₁]
    have hpow : t ^ (s / 2 - 1) * t⁻¹ * Real.sqrt t = t ^ ((s - 1) / 2 - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; ring
    rw [mul_inv]
    calc Ginv * (t ^ (s / 2 - 1) * Real.exp (-t) * (2⁻¹ * t⁻¹ * ‖v‖) * M₀) *
            (Real.sqrt t * M_heat)
        = Ginv * 2⁻¹ * ‖v‖ * M₀ * M_heat *
            ((t ^ (s / 2 - 1) * t⁻¹ * Real.sqrt t) * Real.exp (-t)) := by ring
      _ = Ginv * 2⁻¹ * ‖v‖ * M₀ * M_heat * (t ^ ((s - 1) / 2 - 1) * Real.exp (-t)) := by rw [hpow]
  have hF₂_prod : Integrable F₂ ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    have hbase := integrable_shiftedBesselSubordinate_prod (E := E) zero_lt_one hs0
    refine (hbase.const_mul (Ginv * (M₁ * ‖v‖))).mono' hF₂_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hp : 0 < p.1)
    dsimp only [F₂]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 hG_pos), abs_of_pos (Real.rpow_pos_of_pos hp _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (heatKernel_pos hp p.2), one_mul]
    have hbd : |ψ' (y - p.2) v| ≤ M₁ * ‖v‖ := by
      calc |ψ' (y - p.2) v| = ‖ψ' (y - p.2) v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ' (y - p.2)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * ‖v‖ := mul_le_mul_of_nonneg_right (hM₁ _) (norm_nonneg v)
    have hK_nn : 0 ≤ heatKernel p.1 p.2 := (heatKernel_pos hp p.2).le
    calc Ginv * (p.1 ^ (s / 2 - 1) * Real.exp (-p.1) * heatKernel p.1 p.2 * |ψ' (y - p.2) v|)
        ≤ Ginv * (p.1 ^ (s / 2 - 1) * Real.exp (-p.1) * heatKernel p.1 p.2 * (M₁ * ‖v‖)) := by
          gcongr
      _ = Ginv * (M₁ * ‖v‖) * (p.1 ^ (s / 2 - 1) * Real.exp (-p.1) * heatKernel p.1 p.2) := by ring
  have hswap1 := integral_integral_swap (f := fun (t : ℝ) (u : E) => F₁ (t, u)) hF₁_prod
  have hswap2 := integral_integral_swap (f := fun (t : ℝ) (u : E) => F₂ (t, u)) hF₂_prod
  have hmid : ∫ t in Ioi (0 : ℝ), ∫ u : E, F₁ (t, u) =
      ∫ t in Ioi (0 : ℝ), ∫ u : E, F₂ (t, u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h1 : (fun u : E => F₁ (t, u)) = fun u =>
        (Ginv * (t ^ (s / 2 - 1) * Real.exp (-t))) *
          (fderiv ℝ (heatKernel t : E → ℝ) u v * ψ (y - u)) := by
      ext u; dsimp only [F₁]; rw [fderiv_heatKernel ht]; ring
    have h2 : (fun u : E => F₂ (t, u)) = fun u =>
        (Ginv * (t ^ (s / 2 - 1) * Real.exp (-t))) *
          (heatKernel t u * ψ' (y - u) v) := by
      ext u; dsimp only [F₂]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul,
      integral_fderiv_heatKernel_mul ht hψ hψ_cont hψ'_cont hM₀ hM₁ y v]
  have hlhs : ∫ u : E, ∫ t in Ioi (0 : ℝ), F₁ (t, u) =
      ∫ u : E, fderiv ℝ (besselKernel s : E → ℝ) u v * ψ (y - u) := by
    by_cases hd0 : Module.finrank ℝ E = 0
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd0
      have hv0 : v = 0 := hsub.elim v 0
      subst hv0
      simp [F₁]
    · have hne0 : ∀ᵐ u : E ∂volume, u ≠ 0 := by
        have hzero : (volume : Measure E) {(0 : E)} = 0 := by
          have hnt : Nontrivial E := Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hd0)
          exact measure_singleton 0
        rw [ae_iff]; simpa using hzero
      refine integral_congr_ae (hne0.mono fun u hu => ?_)
      dsimp only
      rw [fderiv_besselKernel₁ s (Or.inl hu) v, besselRadGrad_def]
      have hpull : (fun t : ℝ => F₁ (t, u)) = fun t =>
          (-⟪u, v⟫ * ψ (y - u) * Ginv) *
            (t ^ (s / 2 - 1) * Real.exp (-(1 * t)) * ((2 * t)⁻¹ * heatKernel t u)) := by
        ext t; dsimp only [F₁]; rw [one_mul]; ring
      rw [hpull, integral_const_mul]
      dsimp only [Ginv]; ring
  have hrhs : ∫ u : E, ∫ t in Ioi (0 : ℝ), F₂ (t, u) =
      ∫ u : E, besselKernel s u * ψ' (y - u) v := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [besselKernel_def]
    have hpull : (fun t : ℝ => F₂ (t, u)) = fun t =>
        (Ginv * ψ' (y - u) v) * (t ^ (s / 2 - 1) * Real.exp (-t) * heatKernel t u) := by
      ext t; dsimp only [F₂]; ring
    rw [hpull, integral_const_mul]
    dsimp only [Ginv]; ring
  rw [← hlhs, ← hswap1, hmid, hswap2, hrhs]

/-- The Fréchet derivative of `besselKernel s` is odd away from `0` (and everywhere if `d = 0`). -/
theorem fderiv_besselKernel_neg₁ (s : ℝ) {x : E} (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) (v : E) :
    fderiv ℝ (besselKernel s : E → ℝ) (-x) v = -fderiv ℝ (besselKernel s : E → ℝ) x v := by
  have hx' : -x ≠ 0 ∨ Module.finrank ℝ E = 0 := hx.imp neg_ne_zero.mpr id
  rw [fderiv_besselKernel₁ s hx' v, fderiv_besselKernel₁ s hx v, besselRadGrad_neg, inner_neg_left]
  ring

end PointwiseIdentities

section LocalIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem aestronglyMeasurable_of_integrableOn_closedBall {F : Type*}
    [NormedAddCommGroup F] {g : E → F}
    (hball : ∀ R : ℝ, IntegrableOn g (Metric.closedBall (0 : E) R) volume) :
    AEStronglyMeasurable g volume := by
  have hloc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall (0 : E)
    exact (hball R).mono_set hR
  exact hloc.aestronglyMeasurable

/-- Any scalar function `g : E → ℝ` whose product with every `φ ∈ C_c^∞(E)` is integrable is
integrable on every closed ball and `AEStronglyMeasurable` on `E`. -/
theorem locallyIntegrable_and_aestronglyMeasurable_of_integrable_mul_compactSmooth
    {g : E → ℝ}
    (hg : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => g x * φ x) volume) :
    (∀ R : ℝ, IntegrableOn g (Metric.closedBall (0 : E) R) volume) ∧
      AEStronglyMeasurable g volume := by
  have hball : ∀ R : ℝ, IntegrableOn g (Metric.closedBall (0 : E) R) volume := fun R => by
    set R' : ℝ := max R 1
    have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let b : ContDiffBump (0 : E) := ⟨R', R' + 1, hR', by linarith⟩
    have hint := hg b b.contDiff b.hasCompactSupport
    have hsub : Metric.closedBall (0 : E) R ⊆ Metric.closedBall (0 : E) R' :=
      Metric.closedBall_subset_closedBall (le_max_left R 1)
    refine (hint.integrableOn.mono_set hsub).congr_fun (fun x hx => ?_) measurableSet_closedBall
    dsimp only
    rw [b.one_of_mem_closedBall (hsub hx), mul_one]
  exact ⟨hball, aestronglyMeasurable_of_integrableOn_closedBall hball⟩

/-- Any vector field `f : E → E` such that `x ↦ fderiv ℝ φ x (f x)` is integrable for every
`φ ∈ C_c^∞(E)` is integrable on every closed ball and `AEStronglyMeasurable` on `E`. -/
theorem locallyIntegrable_and_aestronglyMeasurable_of_integrable_fderiv_compactSmooth
    {f : E → E}
    (hf : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => fderiv ℝ φ x (f x)) volume) :
    (∀ R : ℝ, IntegrableOn f (Metric.closedBall (0 : E) R) volume) ∧
      AEStronglyMeasurable f volume := by
  let e := stdOrthonormalBasis ℝ E
  have hball : ∀ R : ℝ, IntegrableOn f (Metric.closedBall (0 : E) R) volume := fun R => by
    set R' : ℝ := max R 1
    have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let b : ContDiffBump (0 : E) := ⟨R' + 1, R' + 2, by linarith, by linarith⟩
    have hcoord : ∀ i : Fin (Module.finrank ℝ E),
        IntegrableOn (fun x : E => ⟪e i, f x⟫ • e i) (Metric.closedBall (0 : E) R) volume := by
      intro i
      let φ : E → ℝ := fun x => b x * ⟪e i, x⟫
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
        b.contDiff.mul (innerSL ℝ (e i)).contDiff
      have hφ_cs : HasCompactSupport φ := b.hasCompactSupport.mul_right
      have hint := hf φ hφ_cd hφ_cs
      have hsub : Metric.closedBall (0 : E) R ⊆ Metric.ball (0 : E) (R' + 1) :=
        Metric.closedBall_subset_ball (by linarith [le_max_left R 1])
      have hscal : IntegrableOn (fun x : E => ⟪e i, f x⟫) (Metric.closedBall (0 : E) R) volume := by
        refine (hint.integrableOn).congr_fun (fun x hx => ?_) measurableSet_closedBall
        dsimp only
        have hev : φ =ᶠ[𝓝 x] fun y : E => ⟪e i, y⟫ := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (hsub hx)] with y hy
          dsimp only [φ]
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
        rw [hev.fderiv_eq]
        simpa using congrArg (fun L : E →L[ℝ] ℝ => L (f x)) (innerSL ℝ (e i)).fderiv
      exact hscal.smul_const (e i)
    have hsum := integrable_finsetSum Finset.univ fun i _ => hcoord i
    exact hsum.congr (Eventually.of_forall fun x => e.sum_repr' (f x))
  exact ⟨hball, aestronglyMeasurable_of_integrableOn_closedBall hball⟩

end LocalIntegrability

section DistributionalDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- `besselKernel s` is measurable on `E`. -/
theorem measurable_besselKernel₁ (s : ℝ) :
    Measurable (besselKernel (E := E) s) := by
  have hmK := measurable_heatKernel_prod E
  have hsub : Measurable (fun p : E × ℝ =>
      p.2 ^ (s / 2 - 1) * Real.exp (-p.2) * heatKernel p.2 p.1) :=
    ((measurable_snd.pow_const _).mul
      (Real.continuous_exp.measurable.comp measurable_snd.neg)).mul
        (hmK.comp (measurable_snd.prodMk measurable_fst))
  have heq : (besselKernel (E := E) s) = fun u =>
      (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * Real.exp (-t) * heatKernel t u :=
    funext fun u => besselKernel_def s u
  rw [heq]
  exact (hsub.stronglyMeasurable.integral_prod_right.const_mul _).measurable

omit [FiniteDimensional ℝ E] in
/-- `besselRadGrad 1 s` is measurable on `E`. -/
theorem measurable_besselRadGrad (s : ℝ) :
    Measurable (besselRadGrad (E := E) 1 s) := by
  have hmK := measurable_heatKernel_prod E
  have hsub : Measurable (fun p : E × ℝ =>
      p.2 ^ (s / 2 - 1) * Real.exp (-(1 * p.2)) * ((2 * p.2)⁻¹ * heatKernel p.2 p.1)) :=
    (((measurable_snd.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd).neg)).mul
        ((measurable_const.mul measurable_snd).inv.mul
          (hmK.comp (measurable_snd.prodMk measurable_fst))))
  have heq : (besselRadGrad (E := E) 1 s) = fun u =>
      (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * Real.exp (-(1 * t)) * ((2 * t)⁻¹ * heatKernel t u) :=
    funext fun u => besselRadGrad_def 1 s u
  rw [heq]
  exact (hsub.stronglyMeasurable.integral_prod_right.const_mul _).measurable

/-- On a nonzero-dimensional space `E`, `p.1 ≠ p.2` holds a.e. on `E × E`. -/
theorem ae_fst_ne_snd_prod (hd : Module.finrank ℝ E ≠ 0) :
    ∀ᵐ p : E × E ∂((volume : Measure E).prod (volume : Measure E)), p.1 ≠ p.2 := by
  have hnt : Nontrivial E := Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hd)
  rw [ae_iff]
  have hset : {p : E × E | ¬p.1 ≠ p.2} = {p : E × E | p.1 = p.2} := by ext p; simp
  rw [hset]
  have hm : MeasurableSet {p : E × E | p.1 = p.2} := isClosed_diagonal.measurableSet
  rw [Measure.prod_apply hm]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hm) |>.2
    (Eventually.of_forall fun x => ?_)
  dsimp only
  have hpre : Prod.mk x ⁻¹' {p : E × E | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  rw [hpre]
  exact measure_singleton x

/-- **Scalar distributional Bessel duality for `0 < s < 2`**: for any `κ : E → ℝ` pairing
integrably with `C_c^∞(E)` whose order-`s` Bessel convolution integrand is integrable a.e., and
every `φ ∈ C_c^∞(E)`, setting `η := R_s ⋆ (2 φ - Δ φ)` gives
`∫ x, besselPotentialOp s κ x * η x = ∫ y, κ y * φ y`. -/
theorem integral_besselPotentialOp_mul_besselDualityKernel_conv
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) {κ : E → ℝ}
    (hκ_loc : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => κ x * φ x) volume)
    (hκ_ae : ∀ᵐ x : E ∂volume, Integrable (fun y : E => besselKernel s (x - y) * κ y) volume)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : E => besselPotentialOp s κ x *
      (besselDualityKernel s ⋆ fun y => 2 * φ y - Δ φ y) x) volume ∧
    ∫ x : E, besselPotentialOp s κ x *
        (besselDualityKernel s ⋆ fun y => 2 * φ y - Δ φ y) x =
      ∫ y : E, κ y * φ y := by
  obtain ⟨hκ_ball, hκ_meas⟩ :=
    locallyIntegrable_and_aestronglyMeasurable_of_integrable_mul_compactSmooth hκ_loc
  obtain ⟨x₀, hx₀⟩ := hκ_ae.exists
  set ψ₂ : E → ℝ := fun y => 2 * φ y - Δ φ y
  set η : E → ℝ := besselDualityKernel s ⋆ ψ₂
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hφ.continuous).sub hφ2.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  obtain ⟨M, hM⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  have hM' : ∀ z : E, |ψ₂ z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  have hM_nn : 0 ≤ M := (abs_nonneg (ψ₂ 0)).trans (hM' 0)
  obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hψ₂_cs.isBounded
  set A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right A₀ 1)
  have hsupp_A : ∀ z : E, z ∉ Metric.closedBall (0 : E) A → ψ₂ z = 0 := fun z hz => by
    by_contra hne
    exact hz (Metric.closedBall_subset_closedBall (le_max_left A₀ 1) (hA₀ (subset_tsupport _ hne)))
  have hR_int := integrable_besselDualityKernel (E := E) hs0 hs2
  have hG_int := integrable_besselKernel (E := E) hs0
  have hη_cont : Continuous η :=
    continuous_convolution_of_integrable_of_bdd_continuous hR_int hψ₂_cont M hM'
  set M_η : ℝ := M * ∫ z : E, |besselDualityKernel s z|
  have hη_bd : ∀ x : E, |η x| ≤ M_η := fun x => abs_convolution_le_of_bdd hR_int hψ₂_cont hM' x
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hη_bd 0)
  set R : ℝ := A + ‖x₀‖
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_besselKernel_conv_abs_besselDualityKernel_le E hs0 hs2
  obtain ⟨C_H, hC_H, hH⟩ :=
    PaperLib.ProbabilityTheory.exists_besselKernel_shift_le E hs0 hR_pos.le
      (by linarith : R < 4 * R)
  set F : E × E → ℝ := fun p => besselKernel s (p.1 - p.2) * κ p.2 * η p.1
  have hF_meas : AEStronglyMeasurable F ((volume : Measure E).prod volume) :=
    (((measurable_besselKernel₁ s).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (hκ_meas.comp_snd)).mul (hη_cont.comp continuous_fst).aestronglyMeasurable
  have hF_sec : ∀ y : E, Integrable (fun x : E => F (x, y)) volume := fun y => by
    refine ((hG_int.comp_sub_right y).const_mul (|κ y| * M_η)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · dsimp only [F]
      exact ((((measurable_besselKernel₁ s).comp (measurable_id.sub measurable_const))
        |>.aestronglyMeasurable.mul aestronglyMeasurable_const).mul hη_cont.aestronglyMeasurable)
    · dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg hs0 _)]
      calc besselKernel s (x - y) * |κ y| * |η x|
          ≤ besselKernel s (x - y) * |κ y| * M_η :=
            mul_le_mul_of_nonneg_left (hη_bd x)
              (mul_nonneg (besselKernel_nonneg hs0 _) (abs_nonneg _))
        _ = |κ y| * M_η * besselKernel s (x - y) := by ring
  have hF_prod : Integrable F ((volume : Measure E).prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall hF_sec, ?_⟩
    set B : Set E := Metric.closedBall x₀ (4 * R)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have h_on_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) B volume := by
      have hκ_B : IntegrableOn κ B volume := by
        refine (hκ_ball (‖x₀‖ + 4 * R)).mono_set fun y hy => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ 4 * R + ‖x₀‖ := by linarith
          _ = ‖x₀‖ + 4 * R := by ring
      refine (hκ_B.norm.const_mul M_η).mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas] with y _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs]
      calc ∫ x : E, ‖F (x, y)‖
          ≤ ∫ x : E, (M_η * |κ y|) * besselKernel s (x - y) := by
            refine integral_mono (hF_sec y).norm
              ((hG_int.comp_sub_right y).const_mul (M_η * |κ y|)) fun x => ?_
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg hs0 _)]
            calc besselKernel s (x - y) * |κ y| * |η x|
                ≤ besselKernel s (x - y) * |κ y| * M_η :=
                  mul_le_mul_of_nonneg_left (hη_bd x)
                    (mul_nonneg (besselKernel_nonneg hs0 _) (abs_nonneg _))
              _ = M_η * |κ y| * besselKernel s (x - y) := by ring
        _ = (M_η * |κ y|) * ∫ x : E, besselKernel s (x - y) := integral_const_mul _ _
        _ = M_η * |κ y| := by
            rw [integral_sub_right_eq_self (besselKernel s) y, integral_besselKernel hs0, mul_one]
    have h_off_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) Bᶜ volume := by
      set C_tail : ℝ := M * (volume.real (Metric.closedBall (0 : E) A)) * C_conv * C_H
      have hC_tail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
      refine (hx₀.norm.const_mul C_tail).integrableOn.mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with y hy
      have hy_ge : 4 * R ≤ ‖x₀ - y‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
        exact le_of_not_ge hy
      have hη_le : ∀ x : E, ENNReal.ofReal |η x| ≤
          ∫⁻ z : E, ENNReal.ofReal (|besselDualityKernel s (x - z)| * |ψ₂ z|) := fun x => by
        have hconv_eq : η x = ∫ z : E, besselDualityKernel s (x - z) * ψ₂ z := by
          dsimp only [η]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
        have hint_z : Integrable (fun z : E => besselDualityKernel s (x - z) * ψ₂ z) volume := by
          refine ((hR_int.comp_sub_left x).norm.const_mul M).mono'
            (((hR_int.comp_sub_left x).aestronglyMeasurable).mul hψ₂_cont.aestronglyMeasurable)
            (Eventually.of_forall fun z => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM' z) (abs_nonneg _)
        rw [hconv_eq, ← ofReal_integral_eq_lintegral_ofReal
          (hint_z.norm.congr (Eventually.of_forall fun z => by
            dsimp only; rw [Real.norm_eq_abs, abs_mul]))
          (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |∫ z : E, besselDualityKernel s (x - z) * ψ₂ z|
            = ‖∫ z : E, besselDualityKernel s (x - z) * ψ₂ z‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z : E, ‖besselDualityKernel s (x - z) * ψ₂ z‖ := norm_integral_le_integral_norm _
          _ = ∫ z : E, |besselDualityKernel s (x - z)| * |ψ₂ z| :=
              integral_congr_ae (Eventually.of_forall fun z => by
                dsimp only; rw [Real.norm_eq_abs, abs_mul])
      have hlint : ∫⁻ x : E, ENNReal.ofReal (besselKernel s (x - y) * |η x|) ≤
          ENNReal.ofReal (C_tail * besselKernel s (x₀ - y)) := by
        have h1 : ∫⁻ x : E, ENNReal.ofReal (besselKernel s (x - y) * |η x|) ≤
            ∫⁻ x : E, ∫⁻ z : E, ENNReal.ofReal (besselKernel s (x - y) *
              (|besselDualityKernel s (x - z)| * |ψ₂ z|)) := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_mul (besselKernel_nonneg hs0 _)]
          calc ENNReal.ofReal (besselKernel s (x - y)) * ENNReal.ofReal |η x|
              ≤ ENNReal.ofReal (besselKernel s (x - y)) *
                  ∫⁻ z : E, ENNReal.ofReal (|besselDualityKernel s (x - z)| * |ψ₂ z|) := by
                gcongr; exact hη_le x
            _ = ∫⁻ z : E, ENNReal.ofReal (besselKernel s (x - y)) *
                  ENNReal.ofReal (|besselDualityKernel s (x - z)| * |ψ₂ z|) :=
                (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            _ = ∫⁻ z : E, ENNReal.ofReal (besselKernel s (x - y) *
                  (|besselDualityKernel s (x - z)| * |ψ₂ z|)) :=
                lintegral_congr fun z => (ENNReal.ofReal_mul (besselKernel_nonneg hs0 _)).symm
        have hm_xz : AEMeasurable (Function.uncurry fun x z : E =>
            ENNReal.ofReal (besselKernel s (x - y) *
              (|besselDualityKernel s (x - z)| * |ψ₂ z|)))
            ((volume : Measure E).prod volume) := by
          have hR_sub : AEStronglyMeasurable (fun p : E × E => besselDualityKernel s (p.1 - p.2))
              ((volume : Measure E).prod volume) :=
            hR_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E) volume)
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            ((((measurable_besselKernel₁ s).comp (measurable_fst.sub measurable_const))
              |>.aemeasurable.mul
              ((continuous_abs.comp_aestronglyMeasurable hR_sub).aemeasurable.mul
                (hψ₂_cont.abs.measurable.comp measurable_snd).aemeasurable)))
        have hswap := lintegral_lintegral_swap hm_xz
        refine h1.trans (hswap.trans_le ?_)
        have hinner : ∀ z : E,
            ∫⁻ x : E, ENNReal.ofReal (besselKernel s (x - y) *
                (|besselDualityKernel s (x - z)| * |ψ₂ z|)) ≤
              (Metric.closedBall (0 : E) A).indicator
                (fun _ => ENNReal.ofReal (M * C_conv * C_H * besselKernel s (x₀ - y))) z := by
          intro z
          by_cases hz : z ∈ Metric.closedBall (0 : E) A
          · rw [Set.indicator_of_mem hz]
            have hz_norm : ‖z‖ ≤ A := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
            have hzx0 : ‖x₀ - z‖ ≤ R := by
              calc ‖x₀ - z‖ ≤ ‖x₀‖ + ‖z‖ := norm_sub_le _ _
                _ ≤ ‖x₀‖ + A := by linarith
                _ = R := by dsimp only [R]; ring
            have hzy_ne : z - y ≠ 0 := by
              intro h0
              have hzy_eq : z = y := sub_eq_zero.1 h0
              subst hzy_eq
              linarith [hzx0, hR_pos]
            obtain ⟨hint_u, hbd_u⟩ := hconv (z - y) (Or.inl hzy_ne)
            have hshift_bd : besselKernel s (z - y) ≤ C_H * besselKernel s (x₀ - y) := by
              have heq : z - y = (x₀ - y) - (x₀ - z) := by abel
              rw [heq]
              exact hH (x₀ - y) (x₀ - z) hzx0 hy_ge
            have hpull : ∀ x : E, ENNReal.ofReal (besselKernel s (x - y) *
                  (|besselDualityKernel s (x - z)| * |ψ₂ z|)) =
                ENNReal.ofReal |ψ₂ z| *
                  ENNReal.ofReal (besselKernel s (x - y) * |besselDualityKernel s (x - z)|) := by
              intro x
              rw [← ENNReal.ofReal_mul (abs_nonneg _)]
              congr 1; ring
            simp_rw [hpull]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hchg_lint : ∫⁻ x : E, ENNReal.ofReal (besselKernel s (x - y) *
                  |besselDualityKernel s (x - z)|) =
                ∫⁻ u : E, ENNReal.ofReal (besselKernel s u *
                  |besselDualityKernel s ((z - y) - u)|) := by
              have h1 := lintegral_sub_right_eq_self
                (fun u : E => ENNReal.ofReal (besselKernel s u *
                  |besselDualityKernel s (u + y - z)|)) (μ := (volume : Measure E)) y
              have hl : (fun x : E => ENNReal.ofReal (besselKernel s (x - y) *
                    |besselDualityKernel s (x - z)|)) =
                  fun x => ENNReal.ofReal (besselKernel s (x - y) *
                    |besselDualityKernel s (x - y + y - z)|) := by
                ext x; rw [sub_add_cancel]
              rw [hl, h1]
              refine lintegral_congr fun u => ?_
              have heq : (z - y) - u = -(u + y - z) := by abel
              rw [heq, besselDualityKernel_neg]
            rw [hchg_lint, ← ofReal_integral_eq_lintegral_ofReal hint_u
              (Eventually.of_forall fun u => mul_nonneg (besselKernel_nonneg hs0 u) (abs_nonneg _)),
              ← ENNReal.ofReal_mul (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc |ψ₂ z| * ∫ u : E, besselKernel s u * |besselDualityKernel s ((z - y) - u)|
                ≤ M * (C_conv * besselKernel s (z - y)) :=
                  mul_le_mul (hM' z) hbd_u
                    (integral_nonneg fun u => mul_nonneg (besselKernel_nonneg hs0 u) (abs_nonneg _))
                    hM_nn
              _ ≤ M * (C_conv * (C_H * besselKernel s (x₀ - y))) := by gcongr
              _ = M * C_conv * C_H * besselKernel s (x₀ - y) := by ring
          · rw [Set.indicator_of_notMem hz, hsupp_A z hz, abs_zero]
            simp_rw [mul_zero, ENNReal.ofReal_zero, lintegral_zero]
            exact le_rfl
        calc ∫⁻ z : E, ∫⁻ x : E, ENNReal.ofReal (besselKernel s (x - y) *
                (|besselDualityKernel s (x - z)| * |ψ₂ z|))
            ≤ ∫⁻ z : E, (Metric.closedBall (0 : E) A).indicator
                (fun _ => ENNReal.ofReal (M * C_conv * C_H * besselKernel s (x₀ - y))) z :=
              lintegral_mono hinner
          _ = ENNReal.ofReal (M * C_conv * C_H * besselKernel s (x₀ - y)) *
                volume (Metric.closedBall (0 : E) A) :=
              lintegral_indicator_const measurableSet_closedBall _
          _ = ENNReal.ofReal (C_tail * besselKernel s (x₀ - y)) := by
              rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne),
                ← ENNReal.ofReal_mul (by
                  have := besselKernel_nonneg hs0 (x₀ - y); positivity)]
              congr 1; dsimp only [C_tail, Measure.real]; ring
      have hreal : ∫ x : E, besselKernel s (x - y) * |η x| ≤ C_tail * besselKernel s (x₀ - y) := by
        have hint_x : Integrable (fun x : E => besselKernel s (x - y) * |η x|) volume := by
          refine ((hG_int.comp_sub_right y).const_mul M_η).mono'
            (((measurable_besselKernel₁ s).comp (measurable_id.sub measurable_const))
              |>.aestronglyMeasurable.mul hη_cont.abs.aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (besselKernel_nonneg hs0 _),
            mul_comm M_η]
          exact mul_le_mul_of_nonneg_left (hη_bd x) (besselKernel_nonneg hs0 _)
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_tail_nn (besselKernel_nonneg hs0 _)),
          ofReal_integral_eq_lintegral_ofReal hint_x
            (Eventually.of_forall fun x => mul_nonneg (besselKernel_nonneg hs0 _) (abs_nonneg _))]
        exact hlint
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (besselKernel_nonneg hs0 _)]
      have hpull_y : ∫ x : E, ‖F (x, y)‖ = |κ y| * ∫ x : E, besselKernel s (x - y) * |η x| := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg hs0 _)]
        ring
      rw [hpull_y]
      calc |κ y| * ∫ x : E, besselKernel s (x - y) * |η x|
          ≤ |κ y| * (C_tail * besselKernel s (x₀ - y)) :=
            mul_le_mul_of_nonneg_left hreal (abs_nonneg _)
        _ = C_tail * (besselKernel s (x₀ - y) * |κ y|) := by ring
    have hunion := h_on_B.union h_off_B
    rw [union_compl_self, integrableOn_univ] at hunion
    exact hunion
  have hlhs_eq : (fun x : E => ∫ y : E, F (x, y)) =
      fun x : E => besselPotentialOp s κ x * η x := by
    ext x; dsimp only [F]; rw [integral_mul_const, besselPotentialOp_def]
  have hint_lhs : Integrable (fun x : E => besselPotentialOp s κ x * η x) volume := by
    rw [← hlhs_eq]; exact hF_prod.integral_prod_left
  refine ⟨hint_lhs, ?_⟩
  rw [← hlhs_eq, integral_integral_swap hF_prod]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hpull : (fun x : E => F (x, y)) = fun x => κ y * (besselKernel s (y - x) * η x) := by
    ext x; dsimp only [F]
    have hneg : besselKernel s (x - y) = besselKernel s (y - x) := by
      rw [← besselKernel_neg, neg_sub]
    rw [hneg]; ring
  rw [hpull, integral_const_mul]
  have hconv_val : ∫ x : E, besselKernel s (y - x) * η x = φ y := by
    have h := besselKernel_conv_besselDualityKernel_conv_two_sub_laplacian hs0 hs2 hφ2 hc y
    rw [convolution_lsmul_swap] at h
    simpa only [smul_eq_mul, η, ψ₂] using h
  rw [hconv_val]

/-- **Endpoint scalar distributional Bessel duality at `s = 1`**: for `κ : E → ℝ` pairing
integrably with `C_c^∞(E)` whose order-`1` Bessel convolution integrand is integrable a.e., and
every `φ ∈ C_c^∞(E)`,
`∫ x, besselPotentialOp 1 κ x * (G_1 ⋆ (φ - Δ φ)) x = ∫ y, κ y * φ y`. -/
theorem integral_besselPotentialOp_one_mul_besselKernel_one_conv {κ : E → ℝ}
    (hκ_loc : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => κ x * φ x) volume)
    (hκ_ae : ∀ᵐ x : E ∂volume, Integrable (fun y : E => besselKernel 1 (x - y) * κ y) volume)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : E => besselPotentialOp 1 κ x *
      (besselKernel 1 ⋆ fun y => φ y - Δ φ y) x) volume ∧
    ∫ x : E, besselPotentialOp 1 κ x * (besselKernel 1 ⋆ fun y => φ y - Δ φ y) x =
      ∫ y : E, κ y * φ y := by
  have heq : (besselKernel 1 ⋆ fun y : E => φ y - Δ φ y) =
      (besselDualityKernel 1 ⋆ fun y : E => 2 * φ y - Δ φ y) := by
    ext x; exact (besselDualityKernel_one_conv_two_sub_laplacian (hφ.of_le (by simp)) hc x).symm
  rw [heq]
  exact integral_besselPotentialOp_mul_besselDualityKernel_conv zero_lt_one one_lt_two
    hκ_loc hκ_ae hφ hc

/-- **Endpoint scalar distributional Bessel duality at `s = 2`**: for `κ : E → ℝ` pairing
integrably with `C_c^∞(E)` whose order-`2` Bessel convolution integrand is integrable a.e., and
every `φ ∈ C_c^∞(E)`,
`∫ x, besselPotentialOp 2 κ x * (φ x - Δ φ x) = ∫ y, κ y * φ y`. -/
theorem integral_besselPotentialOp_two_mul_sub_laplacian {κ : E → ℝ}
    (hκ_loc : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => κ x * φ x) volume)
    (hκ_ae : ∀ᵐ x : E ∂volume, Integrable (fun y : E => besselKernel 2 (x - y) * κ y) volume)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : E => besselPotentialOp 2 κ x * (φ x - Δ φ x)) volume ∧
    ∫ x : E, besselPotentialOp 2 κ x * (φ x - Δ φ x) = ∫ y : E, κ y * φ y := by
  obtain ⟨hκ_ball, hκ_meas⟩ :=
    locallyIntegrable_and_aestronglyMeasurable_of_integrable_mul_compactSmooth hκ_loc
  obtain ⟨x₀, hx₀⟩ := hκ_ae.exists
  set η : E → ℝ := fun y => φ y - Δ φ y
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hη_cont : Continuous η := hφ.continuous.sub hφ2.continuous_laplacian
  have hη_cs : HasCompactSupport η := hc.sub hc.laplacian
  obtain ⟨M, hM⟩ := hη_cont.bounded_above_of_compact_support hη_cs
  have hM' : ∀ z : E, |η z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  have hM_nn : 0 ≤ M := (abs_nonneg (η 0)).trans (hM' 0)
  obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hη_cs.isBounded
  set A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right A₀ 1)
  have hsupp_A : ∀ z : E, z ∉ Metric.closedBall (0 : E) A → η z = 0 := fun z hz => by
    by_contra hne
    exact hz (Metric.closedBall_subset_closedBall (le_max_left A₀ 1) (hA₀ (subset_tsupport _ hne)))
  have hG_int := integrable_besselKernel (E := E) zero_lt_two
  set R : ℝ := A + ‖x₀‖
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨C_H, hC_H, hH⟩ :=
    PaperLib.ProbabilityTheory.exists_besselKernel_shift_le E zero_lt_two hR_pos.le
      (by linarith : R < 4 * R)
  set F : E × E → ℝ := fun p => besselKernel 2 (p.1 - p.2) * κ p.2 * η p.1
  have hF_meas : AEStronglyMeasurable F ((volume : Measure E).prod volume) :=
    (((measurable_besselKernel₁ 2).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (hκ_meas.comp_snd)).mul (hη_cont.comp continuous_fst).aestronglyMeasurable
  have hF_sec : ∀ y : E, Integrable (fun x : E => F (x, y)) volume := fun y => by
    refine ((hG_int.comp_sub_right y).const_mul (|κ y| * M)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · dsimp only [F]
      exact ((((measurable_besselKernel₁ 2).comp (measurable_id.sub measurable_const))
        |>.aestronglyMeasurable.mul aestronglyMeasurable_const).mul hη_cont.aestronglyMeasurable)
    · dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg zero_lt_two _)]
      calc besselKernel 2 (x - y) * |κ y| * |η x|
          ≤ besselKernel 2 (x - y) * |κ y| * M :=
            mul_le_mul_of_nonneg_left (hM' x)
              (mul_nonneg (besselKernel_nonneg zero_lt_two _) (abs_nonneg _))
        _ = |κ y| * M * besselKernel 2 (x - y) := by ring
  have hF_prod : Integrable F ((volume : Measure E).prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall hF_sec, ?_⟩
    set B : Set E := Metric.closedBall x₀ (4 * R)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have h_on_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) B volume := by
      have hκ_B : IntegrableOn κ B volume := by
        refine (hκ_ball (‖x₀‖ + 4 * R)).mono_set fun y hy => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ 4 * R + ‖x₀‖ := by linarith
          _ = ‖x₀‖ + 4 * R := by ring
      refine (hκ_B.norm.const_mul M).mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas] with y _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs]
      calc ∫ x : E, ‖F (x, y)‖
          ≤ ∫ x : E, (M * |κ y|) * besselKernel 2 (x - y) := by
            refine integral_mono (hF_sec y).norm
              ((hG_int.comp_sub_right y).const_mul (M * |κ y|)) fun x => ?_
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (besselKernel_nonneg zero_lt_two _)]
            calc besselKernel 2 (x - y) * |κ y| * |η x|
                ≤ besselKernel 2 (x - y) * |κ y| * M :=
                  mul_le_mul_of_nonneg_left (hM' x)
                    (mul_nonneg (besselKernel_nonneg zero_lt_two _) (abs_nonneg _))
              _ = M * |κ y| * besselKernel 2 (x - y) := by ring
        _ = (M * |κ y|) * ∫ x : E, besselKernel 2 (x - y) := integral_const_mul _ _
        _ = M * |κ y| := by
            rw [integral_sub_right_eq_self (besselKernel 2) y,
              integral_besselKernel zero_lt_two, mul_one]
    have h_off_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) Bᶜ volume := by
      set C_tail : ℝ := M * (volume.real (Metric.closedBall (0 : E) A)) * C_H
      refine (hx₀.norm.const_mul C_tail).integrableOn.mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with y hy
      have hy_ge : 4 * R ≤ ‖x₀ - y‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
        exact le_of_not_ge hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (besselKernel_nonneg zero_lt_two _)]
      have hdom_x : ∀ x : E, ‖F (x, y)‖ ≤
          (Metric.closedBall (0 : E) A).indicator
            (fun _ => M * C_H * besselKernel 2 (x₀ - y) * |κ y|) x := fun x => by
        by_cases hx : x ∈ Metric.closedBall (0 : E) A
        · rw [Set.indicator_of_mem hx]
          have hx_norm : ‖x‖ ≤ A := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          have hxx0 : ‖x₀ - x‖ ≤ R := by
            calc ‖x₀ - x‖ ≤ ‖x₀‖ + ‖x‖ := norm_sub_le _ _
              _ ≤ ‖x₀‖ + A := by linarith
              _ = R := by dsimp only [R]; ring
          have hshift : besselKernel 2 (x - y) ≤ C_H * besselKernel 2 (x₀ - y) := by
            have heq : x - y = (x₀ - y) - (x₀ - x) := by abel
            rw [heq]; exact hH (x₀ - y) (x₀ - x) hxx0 hy_ge
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (besselKernel_nonneg zero_lt_two _)]
          have hG2_nn : 0 ≤ besselKernel 2 (x₀ - y) := besselKernel_nonneg zero_lt_two _
          calc besselKernel 2 (x - y) * |κ y| * |η x|
              ≤ (C_H * besselKernel 2 (x₀ - y)) * |κ y| * M :=
                mul_le_mul (mul_le_mul_of_nonneg_right hshift (abs_nonneg _)) (hM' x)
                  (abs_nonneg _) (by positivity)
            _ = M * C_H * besselKernel 2 (x₀ - y) * |κ y| := by ring
        · rw [Set.indicator_of_notMem hx]
          dsimp only [F]; rw [hsupp_A x hx, mul_zero, norm_zero]
      calc ∫ x : E, ‖F (x, y)‖
          ≤ ∫ x : E, (Metric.closedBall (0 : E) A).indicator
              (fun _ => M * C_H * besselKernel 2 (x₀ - y) * |κ y|) x :=
            integral_mono (hF_sec y).norm
              ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall)
              hdom_x
        _ = volume.real (Metric.closedBall (0 : E) A) *
              (M * C_H * besselKernel 2 (x₀ - y) * |κ y|) := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
        _ = C_tail * (besselKernel 2 (x₀ - y) * |κ y|) := by dsimp only [C_tail]; ring
    have hunion := h_on_B.union h_off_B
    rw [union_compl_self, integrableOn_univ] at hunion
    exact hunion
  have hlhs_eq : (fun x : E => ∫ y : E, F (x, y)) =
      fun x : E => besselPotentialOp 2 κ x * η x := by
    ext x; dsimp only [F]; rw [integral_mul_const, besselPotentialOp_def]
  have hint_lhs : Integrable (fun x : E => besselPotentialOp 2 κ x * η x) volume := by
    rw [← hlhs_eq]; exact hF_prod.integral_prod_left
  refine ⟨hint_lhs, ?_⟩
  rw [← hlhs_eq, integral_integral_swap hF_prod]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hpull : (fun x : E => F (x, y)) = fun x => κ y * (besselKernel 2 (y - x) * η x) := by
    ext x; dsimp only [F]
    have hneg : besselKernel 2 (x - y) = besselKernel 2 (y - x) := by
      rw [← besselKernel_neg, neg_sub]
    rw [hneg]; ring
  rw [hpull, integral_const_mul]
  have hconv_val : ∫ x : E, besselKernel 2 (y - x) * η x = φ y := by
    have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_one hφ2 hc y
    simpa only [shiftedBesselKernel_one, one_mul, η] using h
  rw [hconv_val]

end DistributionalDuality

end ProbabilityTheory
