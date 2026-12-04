/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev

import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Homogeneous Sobolev Interpolation, Dilation Scaling, and Kato–Ponce Product Estimates

On any finite-dimensional real inner product space `E` equipped with Lebesgue measure (`volume`),
this module extends the homogeneous `L²` Sobolev space API (`MeasureTheory.Lp.MemHomSobolev` and
`MeasureTheory.Lp.homSobolevNorm`) with three core analytic tools:

1. **Multiplicative log-convex interpolation**: for `0 ≤ θ ≤ 1` and `s = (1 - θ) s₁ + θ s₂`,
   `f ∈ \dot{H}^{s₁} ∩ \dot{H}^{s₂}` implies `f ∈ \dot{H}^s` and
   `‖f‖_{\dot{H}^s} ≤ ‖f‖_{\dot{H}^{s₁}}^{1 - θ} ‖f‖_{\dot{H}^{s₂}}^θ` (for nonnegative orders
   `s₁, s₂ ≥ 0` unconditionally, and for arbitrary real orders whenever `0 < finrank ℝ E`),
   yielding the consecutive-order square bound
   `‖f‖_{\dot{H}^k}^2 ≤ ‖f‖_{\dot{H}^{k-1}} ‖f‖_{\dot{H}^{k+1}}`.
2. **Dilation scaling on `L²` and `\dot{H}^s`**: the `L²` Fourier transform intertwines the unitary
   dilation `dilateLinearIsometryEquiv E F c hc` with its inverse dilation `c⁻¹`, so
   `‖dilateLinearIsometryEquiv E F c hc f‖_{\dot{H}^s} = |c|^s ‖f‖_{\dot{H}^s}`, and the
   unnormalized spatial dilation `compSmul c hc f` representing `x ↦ f (c • x)` scales as
   `‖compSmul c hc f‖_{\dot{H}^s} = |c|^{s - d/2} ‖f‖_{\dot{H}^s}`.
3. **Homogeneous Kato–Ponce / Moser product estimate**: combining the inhomogeneous Bessel-potential
   product estimate (`TauCeti.katoPonce_product_euclidean`), the two-sided norm comparison between
   `H^s` and `L² ∩ \dot{H}^s`, and the `r → ∞` dilation scaling limit gives, for every `s > 0`,
   a constant `C > 0` depending only on `E` and `s` such that
   `‖f · g‖_{\dot{H}^s} ≤ C (‖f‖_{L^∞} ‖g‖_{\dot{H}^s} + ‖f‖_{\dot{H}^s} ‖g‖_{L^∞})`,
   together with its real-valued specialization and a non-vacuity Gaussian witness.

## Main declarations

* `MeasureTheory.Lp.memHomSobolev_of_le_of_le`,
  `MeasureTheory.Lp.memHomSobolev_of_le_of_le_of_finrank_pos`: intermediate-order `\dot{H}^s`
  membership from endpoint orders.
* `MeasureTheory.Lp.homSobolevNorm_le_rpow_mul_rpow`,
  `MeasureTheory.Lp.homSobolevNorm_le_rpow_mul_rpow_of_finrank_pos`,
  `MeasureTheory.Lp.homSobolevNorm_sq_le_pred_mul_succ`,
  `MeasureTheory.Lp.homSobolevNorm_sq_le_sub_one_mul_add_one`: log-convex and consecutive-order
  homogeneous Sobolev interpolation inequalities.
* `MeasureTheory.Lp.fourier_dilateLinearIsometryEquiv`,
  `MeasureTheory.Lp.memHomSobolev_dilateLinearIsometryEquiv_iff`,
  `MeasureTheory.Lp.homSobolevNorm_dilateLinearIsometryEquiv`: Fourier intertwining and `\dot{H}^s`
  scaling of unitary `L²` dilations.
* `MeasureTheory.Lp.compSmul`, `MeasureTheory.Lp.compSmul_def`, `MeasureTheory.Lp.coeFn_compSmul`,
  `MeasureTheory.Lp.norm_compSmul`, `MeasureTheory.Lp.memHomSobolev_compSmul_iff`,
  `MeasureTheory.Lp.homSobolevNorm_compSmul`, `MeasureTheory.Lp.homSobolevNorm_compSmul_of_pos`,
  `MeasureTheory.Lp.ae_norm_compSmul_le`: spatial dilation `x ↦ f (c • x)` on `L²` and `\dot{H}^s`.
* `MeasureTheory.Lp.exists_homSobolevNorm_mul_le`,
  `MeasureTheory.Lp.exists_homSobolevNorm_mul_real_le`: homogeneous Kato–Ponce / Moser product
  estimates in `\dot{H}^s(E, ℂ)` and for real-valued `L² ∩ L^∞ ∩ \dot{H}^s` functions (`s > 0`).
* `MeasureTheory.Lp.exists_gaussian_homSobolev_katoPonce_witness`,
  `MeasureTheory.Lp.gaussian_homSobolev_katoPonce_witness_vec3`: non-vacuity Gaussian witnesses.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Real TemperedDistribution Topology
open scoped BesselPotentialSpace ENNReal NNReal Real SchwartzMap

namespace MeasureTheory.Lp

/-! ### 1. Homogeneous Sobolev Multiplicative Interpolation -/

section Interpolation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma ae_ne_zero_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) :
    ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  exact compl_mem_ae_iff.2 (measure_singleton (0 : E))

private lemma rpow_le_rpow_add_rpow_of_pos {x s₁ s s₂ : ℝ} (hx : 0 < x)
    (h1 : s₁ ≤ s) (h2 : s ≤ s₂) : x ^ s ≤ x ^ s₁ + x ^ s₂ := by
  rcases le_total x 1 with hle | hge
  · have h : x ^ s ≤ x ^ s₁ := Real.rpow_le_rpow_of_exponent_ge hx hle h1
    linarith [Real.rpow_nonneg hx.le s₂]
  · have h : x ^ s ≤ x ^ s₂ := Real.rpow_le_rpow_of_exponent_le hge h2
    linarith [Real.rpow_nonneg hx.le s₁]

private lemma rpow_le_rpow_add_rpow_of_nonneg {x s₁ s s₂ : ℝ} (hx : 0 ≤ x)
    (hs₁ : 0 ≤ s₁) (h1 : s₁ ≤ s) (h2 : s ≤ s₂) : x ^ s ≤ x ^ s₁ + x ^ s₂ := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · by_cases hs : s = 0
    · have hs₁0 : s₁ = 0 := le_antisymm (hs ▸ h1) hs₁
      rw [hs, hs₁0, Real.rpow_zero]
      linarith [Real.rpow_nonneg le_rfl s₂]
    · rw [Real.zero_rpow hs]
      linarith [Real.rpow_nonneg le_rfl s₁, Real.rpow_nonneg le_rfl s₂]
  · exact rpow_le_rpow_add_rpow_of_pos hpos h1 h2

private lemma aestronglyMeasurable_homWeight_sq (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable
      (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2)
      (volume : Measure E) := by
  have hw : Measurable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    (continuous_const.mul continuous_norm).measurable.pow_const (2 * s)
  exact hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (𝓕 f)).norm.pow 2)

/-- **Intermediate-order `\dot{H}^s` membership (nonnegative orders).** If `0 ≤ s₁ ≤ s ≤ s₂` and
`f ∈ \dot{H}^{s₁}(E, F) ∩ \dot{H}^{s₂}(E, F)`, then `f ∈ \dot{H}^s(E, F)`. -/
theorem memHomSobolev_of_le_of_le {s₁ s s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h1 : s₁ ≤ s) (h2 : s ≤ s₂)
    {f : Lp F 2 (volume : Measure E)} (hf₁ : MemHomSobolev s₁ f) (hf₂ : MemHomSobolev s₂ f) :
    MemHomSobolev s f := by
  rw [memHomSobolev_iff] at hf₁ hf₂ ⊢
  refine (hf₁.add hf₂).mono' (aestronglyMeasurable_homWeight_sq s f)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hnonneg : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_add_rpow_of_nonneg (by positivity) (by linarith) (by linarith) (by linarith))
    (sq_nonneg _)

/-- **Intermediate-order `\dot{H}^s` membership (arbitrary real orders).** On any
positive-dimensional space `E`, if `s₁ ≤ s ≤ s₂` and `f ∈ \dot{H}^{s₁}(E, F) ∩ \dot{H}^{s₂}(E, F)`,
then `f ∈ \dot{H}^s(E, F)`. -/
theorem memHomSobolev_of_le_of_le_of_finrank_pos (hdim : 0 < Module.finrank ℝ E)
    {s₁ s s₂ : ℝ} (h1 : s₁ ≤ s) (h2 : s ≤ s₂) {f : Lp F 2 (volume : Measure E)}
    (hf₁ : MemHomSobolev s₁ f) (hf₂ : MemHomSobolev s₂ f) :
    MemHomSobolev s f := by
  rw [memHomSobolev_iff] at hf₁ hf₂ ⊢
  refine (hf₁.add hf₂).mono' (aestronglyMeasurable_homWeight_sq s f) ?_
  filter_upwards [ae_ne_zero_of_finrank_pos hdim] with ξ hξ
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hξ)
  have hnonneg : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hpos.le _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_add_rpow_of_pos hpos (by linarith) (by linarith)) (sq_nonneg _)

private lemma memLp_rpow_of_integrable_nonneg {g : E → ℝ} (hg : Integrable g (volume : Measure E))
    (hgnn : ∀ ξ, 0 ≤ g ξ) {α : ℝ} (hα : 0 < α) :
    MemLp (fun ξ ↦ g ξ ^ α) (ENNReal.ofReal α⁻¹) (volume : Measure E) := by
  have hp_pos : 0 < α⁻¹ := inv_pos.2 hα
  have hp_ne0 : ENNReal.ofReal α⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hp_netop : ENNReal.ofReal α⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun ξ ↦ g ξ ^ α) (volume : Measure E) :=
    (hg.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable
  refine memLp_iff.2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hmeas,
    ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hlint : ∫⁻ ξ, ‖g ξ ^ α‖ₑ ^ α⁻¹ = ∫⁻ ξ, ‖g ξ‖ₑ := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hgnn ξ) α),
      Real.eNorm_eq_ofReal (hgnn ξ),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hgnn ξ) α) hp_pos.le,
      ← Real.rpow_mul (hgnn ξ), mul_inv_cancel₀ hα.ne', Real.rpow_one]
  rw [hlint]
  exact hg.2.ne

private lemma homSobolevNorm_le_rpow_mul_rpow_aux {s₁ s₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Lp F 2 (volume : Measure E)} (hf₁ : MemHomSobolev s₁ f) (hf₂ : MemHomSobolev s₂ f)
    (hfactor : ∀ᵐ ξ ∂(volume : Measure E),
      (2 * Real.pi * ‖ξ‖) ^ (2 * ((1 - θ) * s₁ + θ * s₂)) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 =
        ((2 * Real.pi * ‖ξ‖) ^ (2 * s₁) *
            ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
          ((2 * Real.pi * ‖ξ‖) ^ (2 * s₂) *
            ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ)
    (hfs : MemHomSobolev ((1 - θ) * s₁ + θ * s₂) f) :
    homSobolevNorm ((1 - θ) * s₁ + θ * s₂) f ≤
      homSobolevNorm s₁ f ^ (1 - θ) * homSobolevNorm s₂ f ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp [Real.rpow_one, Real.rpow_zero]
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · simp [Real.rpow_one, Real.rpow_zero]
  let g₁ : E → ℝ := fun ξ ↦
    (2 * Real.pi * ‖ξ‖) ^ (2 * s₁) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2
  let g₂ : E → ℝ := fun ξ ↦
    (2 * Real.pi * ‖ξ‖) ^ (2 * s₂) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2
  have hg₁_int : Integrable g₁ (volume : Measure E) := memHomSobolev_iff.1 hf₁
  have hg₂_int : Integrable g₂ (volume : Measure E) := memHomSobolev_iff.1 hf₂
  have hg₁_nn : ∀ ξ, 0 ≤ g₁ ξ := fun ξ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have hg₂_nn : ∀ ξ, 0 ≤ g₂ ξ := fun ξ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt1
  have h1mθ_lt1 : 1 - θ < 1 := by linarith
  have hpq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨one_lt_inv_iff₀.2 ⟨h1mθ_pos, h1mθ_lt1⟩, by simp⟩
  have hu_mem : MemLp (fun ξ ↦ g₁ ξ ^ (1 - θ)) (ENNReal.ofReal (1 - θ)⁻¹) (volume : Measure E) :=
    memLp_rpow_of_integrable_nonneg hg₁_int hg₁_nn h1mθ_pos
  have hv_mem : MemLp (fun ξ ↦ g₂ ξ ^ θ) (ENNReal.ofReal θ⁻¹) (volume : Measure E) :=
    memLp_rpow_of_integrable_nonneg hg₂_int hg₂_nn hθ_pos
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun ξ ↦ Real.rpow_nonneg (hg₁_nn ξ) (1 - θ))
    (Eventually.of_forall fun ξ ↦ Real.rpow_nonneg (hg₂_nn ξ) θ) hu_mem hv_mem
  have hpow₁ : ∫ ξ, (g₁ ξ ^ (1 - θ)) ^ (1 - θ)⁻¹ = homSobolevNorm s₁ f ^ 2 := by
    rw [homSobolevNorm_sq_eq_integral hf₁]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hg₁_nn ξ), mul_inv_cancel₀ h1mθ_pos.ne', Real.rpow_one]
  have hpow₂ : ∫ ξ, (g₂ ξ ^ θ) ^ θ⁻¹ = homSobolevNorm s₂ f ^ 2 := by
    rw [homSobolevNorm_sq_eq_integral hf₂]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hg₂_nn ξ), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
  have hsq : homSobolevNorm ((1 - θ) * s₁ + θ * s₂) f ^ 2 ≤
      (homSobolevNorm s₁ f ^ (1 - θ) * homSobolevNorm s₂ f ^ θ) ^ 2 := by
    rw [homSobolevNorm_sq_eq_integral hfs, integral_congr_ae hfactor]
    refine hholder.trans_eq ?_
    rw [hpow₁, hpow₂, div_inv_eq_mul, one_mul, div_inv_eq_mul, one_mul, mul_pow,
      ← Real.rpow_two (homSobolevNorm s₁ f), ← Real.rpow_two (homSobolevNorm s₂ f),
      ← Real.rpow_two (homSobolevNorm s₁ f ^ (1 - θ)),
      ← Real.rpow_two (homSobolevNorm s₂ f ^ θ),
      ← Real.rpow_mul (homSobolevNorm_nonneg s₁ f), ← Real.rpow_mul (homSobolevNorm_nonneg s₂ f),
      ← Real.rpow_mul (homSobolevNorm_nonneg s₁ f), ← Real.rpow_mul (homSobolevNorm_nonneg s₂ f),
      mul_comm (2 : ℝ) (1 - θ), mul_comm (2 : ℝ) θ]
  have hnn_rhs : 0 ≤ homSobolevNorm s₁ f ^ (1 - θ) * homSobolevNorm s₂ f ^ θ :=
    mul_nonneg (Real.rpow_nonneg (homSobolevNorm_nonneg _ _) _)
      (Real.rpow_nonneg (homSobolevNorm_nonneg _ _) _)
  nlinarith [homSobolevNorm_nonneg ((1 - θ) * s₁ + θ * s₂) f, hnn_rhs]

/-- **General homogeneous Sobolev multiplicative interpolation (nonnegative orders).** For
`0 ≤ s₁`, `0 ≤ s₂`, `0 ≤ θ ≤ 1`, and `f ∈ \dot{H}^{s₁}(E, F) ∩ \dot{H}^{s₂}(E, F)`,
`‖f‖_{\dot{H}^{(1-θ)s₁ + θ s₂}} ≤ ‖f‖_{\dot{H}^{s₁}}^{1-θ} ‖f‖_{\dot{H}^{s₂}}^θ`. -/
theorem homSobolevNorm_le_rpow_mul_rpow {s₁ s₂ θ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {f : Lp F 2 (volume : Measure E)}
    (hf₁ : MemHomSobolev s₁ f) (hf₂ : MemHomSobolev s₂ f) :
    homSobolevNorm ((1 - θ) * s₁ + θ * s₂) f ≤
      homSobolevNorm s₁ f ^ (1 - θ) * homSobolevNorm s₂ f ^ θ := by
  have hfs : MemHomSobolev ((1 - θ) * s₁ + θ * s₂) f := by
    rcases le_total s₁ s₂ with hle | hle
    · exact memHomSobolev_of_le_of_le hs₁ (by nlinarith) (by nlinarith) hf₁ hf₂
    · exact memHomSobolev_of_le_of_le hs₂ (by nlinarith) (by nlinarith) hf₂ hf₁
  refine homSobolevNorm_le_rpow_mul_rpow_aux hθ0 hθ1 hf₁ hf₂ (Eventually.of_forall fun ξ ↦ ?_) hfs
  have hw_nn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  have hF_nn : 0 ≤ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := sq_nonneg _
  rw [Real.mul_rpow (Real.rpow_nonneg hw_nn _) hF_nn,
    Real.mul_rpow (Real.rpow_nonneg hw_nn _) hF_nn,
    ← Real.rpow_mul hw_nn, ← Real.rpow_mul hw_nn]
  have hF_comb :
      (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
        (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ =
      ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rcases eq_or_lt_of_le hF_nn with h0 | hpos
    · rw [← h0]
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp
      · rw [Real.zero_rpow hθ_pos.ne', mul_zero]
    · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have hw_comb :
      (2 * Real.pi * ‖ξ‖) ^ (2 * s₁ * (1 - θ)) * (2 * Real.pi * ‖ξ‖) ^ (2 * s₂ * θ) =
      (2 * Real.pi * ‖ξ‖) ^ (2 * ((1 - θ) * s₁ + θ * s₂)) := by
    rcases eq_or_lt_of_le hw_nn with h0 | hpos
    · rw [← h0]
      by_cases hcomb : 2 * ((1 - θ) * s₁ + θ * s₂) = 0
      · have h10 : 2 * s₁ * (1 - θ) = 0 := by nlinarith
        have h20 : 2 * s₂ * θ = 0 := by nlinarith
        rw [hcomb, h10, h20, Real.rpow_zero, mul_one]
      · rw [Real.zero_rpow hcomb]
        by_cases h10 : 2 * s₁ * (1 - θ) = 0
        · have h20 : 2 * s₂ * θ ≠ 0 := by intro h; exact hcomb (by linarith)
          rw [Real.zero_rpow h20, mul_zero]
        · rw [Real.zero_rpow h10, zero_mul]
    · rw [← Real.rpow_add hpos]
      congr 1
      ring
  calc (2 * Real.pi * ‖ξ‖) ^ (2 * ((1 - θ) * s₁ + θ * s₂)) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2
      = ((2 * Real.pi * ‖ξ‖) ^ (2 * s₁ * (1 - θ)) * (2 * Real.pi * ‖ξ‖) ^ (2 * s₂ * θ)) *
        ((‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
          (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ) := by rw [hw_comb, hF_comb]
    _ = (2 * Real.pi * ‖ξ‖) ^ (2 * s₁ * (1 - θ)) *
          (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
          ((2 * Real.pi * ‖ξ‖) ^ (2 * s₂ * θ) *
            (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ) := by ring

/-- **General homogeneous Sobolev multiplicative interpolation (arbitrary real orders).** On any
positive-dimensional space `E`, for any `s₁, s₂ : ℝ`, `0 ≤ θ ≤ 1`, and
`f ∈ \dot{H}^{s₁}(E, F) ∩ \dot{H}^{s₂}(E, F)`,
`‖f‖_{\dot{H}^{(1-θ)s₁ + θ s₂}} ≤ ‖f‖_{\dot{H}^{s₁}}^{1-θ} ‖f‖_{\dot{H}^{s₂}}^θ`. -/
theorem homSobolevNorm_le_rpow_mul_rpow_of_finrank_pos (hdim : 0 < Module.finrank ℝ E)
    {s₁ s₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {f : Lp F 2 (volume : Measure E)}
    (hf₁ : MemHomSobolev s₁ f) (hf₂ : MemHomSobolev s₂ f) :
    homSobolevNorm ((1 - θ) * s₁ + θ * s₂) f ≤
      homSobolevNorm s₁ f ^ (1 - θ) * homSobolevNorm s₂ f ^ θ := by
  have hfs : MemHomSobolev ((1 - θ) * s₁ + θ * s₂) f := by
    rcases le_total s₁ s₂ with hle | hle
    · exact memHomSobolev_of_le_of_le_of_finrank_pos hdim (by nlinarith) (by nlinarith) hf₁ hf₂
    · exact memHomSobolev_of_le_of_le_of_finrank_pos hdim (by nlinarith) (by nlinarith) hf₂ hf₁
  refine homSobolevNorm_le_rpow_mul_rpow_aux hθ0 hθ1 hf₁ hf₂ ?_ hfs
  filter_upwards [ae_ne_zero_of_finrank_pos hdim] with ξ hξ
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hξ)
  have hF_nn : 0 ≤ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := sq_nonneg _
  rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) hF_nn,
    Real.mul_rpow (Real.rpow_nonneg hpos.le _) hF_nn,
    ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le]
  have hF_comb :
      (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
        (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ =
      ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rcases eq_or_lt_of_le hF_nn with h0 | hFpos
    · rw [← h0]
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp
      · rw [Real.zero_rpow hθ_pos.ne', mul_zero]
    · rw [← Real.rpow_add hFpos, sub_add_cancel, Real.rpow_one]
  have hw_comb :
      (2 * Real.pi * ‖ξ‖) ^ (2 * s₁ * (1 - θ)) * (2 * Real.pi * ‖ξ‖) ^ (2 * s₂ * θ) =
      (2 * Real.pi * ‖ξ‖) ^ (2 * ((1 - θ) * s₁ + θ * s₂)) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  calc (2 * Real.pi * ‖ξ‖) ^ (2 * ((1 - θ) * s₁ + θ * s₂)) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2
      = ((2 * Real.pi * ‖ξ‖) ^ (2 * s₁ * (1 - θ)) * (2 * Real.pi * ‖ξ‖) ^ (2 * s₂ * θ)) *
        ((‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
          (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ) := by rw [hw_comb, hF_comb]
    _ = (2 * Real.pi * ‖ξ‖) ^ (2 * s₁ * (1 - θ)) *
          (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ (1 - θ) *
          ((2 * Real.pi * ‖ξ‖) ^ (2 * s₂ * θ) *
            (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ^ θ) := by ring

/-- **Consecutive integer-order homogeneous Sobolev interpolation.** For any `k ≥ 1` and
`f ∈ \dot{H}^{k-1}(E, F) ∩ \dot{H}^{k+1}(E, F)`,
`‖f‖_{\dot{H}^k}² ≤ ‖f‖_{\dot{H}^{k-1}} ‖f‖_{\dot{H}^{k+1}}`. -/
theorem homSobolevNorm_sq_le_pred_mul_succ {k : ℕ} (hk : 1 ≤ k)
    {f : Lp F 2 (volume : Measure E)} (hf_pred : MemHomSobolev ((k - 1 : ℕ) : ℝ) f)
    (hf_succ : MemHomSobolev ((k + 1 : ℕ) : ℝ) f) :
    homSobolevNorm (k : ℝ) f ^ 2 ≤
      homSobolevNorm ((k - 1 : ℕ) : ℝ) f * homSobolevNorm ((k + 1 : ℕ) : ℝ) f := by
  have hmid :
      (1 - (1 / 2 : ℝ)) * ((k - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    ring
  have h := homSobolevNorm_le_rpow_mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hf_pred hf_succ
  rw [hmid] at h
  have hsq : homSobolevNorm (k : ℝ) f ^ 2 ≤
      (homSobolevNorm ((k - 1 : ℕ) : ℝ) f ^ (1 - (1 / 2 : ℝ)) *
        homSobolevNorm ((k + 1 : ℕ) : ℝ) f ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (homSobolevNorm_nonneg _ _) h 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two,
    ← Real.rpow_mul (homSobolevNorm_nonneg _ _), ← Real.rpow_mul (homSobolevNorm_nonneg _ _)]
  norm_num

/-- **Consecutive real-order homogeneous Sobolev interpolation.** On any positive-dimensional
space `E`, for any `s : ℝ` and `f ∈ \dot{H}^{s-1}(E, F) ∩ \dot{H}^{s+1}(E, F)`,
`‖f‖_{\dot{H}^s}² ≤ ‖f‖_{\dot{H}^{s-1}} ‖f‖_{\dot{H}^{s+1}}`. -/
theorem homSobolevNorm_sq_le_sub_one_mul_add_one (hdim : 0 < Module.finrank ℝ E) {s : ℝ}
    {f : Lp F 2 (volume : Measure E)} (hf_sub : MemHomSobolev (s - 1) f)
    (hf_add : MemHomSobolev (s + 1) f) :
    homSobolevNorm s f ^ 2 ≤ homSobolevNorm (s - 1) f * homSobolevNorm (s + 1) f := by
  have hmid : (1 - (1 / 2 : ℝ)) * (s - 1) + (1 / 2 : ℝ) * (s + 1) = s := by ring
  have h := homSobolevNorm_le_rpow_mul_rpow_of_finrank_pos hdim
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hf_sub hf_add
  rw [hmid] at h
  have hsq : homSobolevNorm s f ^ 2 ≤
      (homSobolevNorm (s - 1) f ^ (1 - (1 / 2 : ℝ)) * homSobolevNorm (s + 1) f ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (homSobolevNorm_nonneg _ _) h 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two,
    ← Real.rpow_mul (homSobolevNorm_nonneg _ _), ← Real.rpow_mul (homSobolevNorm_nonneg _ _)]
  norm_num

end Interpolation

/-! ### 2. Dilation Scaling of the Fourier Transform and `\dot{H}^s` Norm -/

section Dilation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Fourier intertwining of unitary `L²` dilations.** For any nonzero real scalar `c`,
`𝓕 (dilateLinearIsometryEquiv E F c hc f)` equals
`dilateLinearIsometryEquiv E F c⁻¹ (inv_ne_zero hc) (𝓕 f)`. -/
theorem fourier_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    (𝓕 (dilateLinearIsometryEquiv E F c hc f) : Lp F 2 (volume : Measure E)) =
      dilateLinearIsometryEquiv E F c⁻¹ (inv_ne_zero hc) (𝓕 f) := by
  change Lp.fourierTransformₗᵢ E F (dilateLinearIsometryEquiv E F c hc f) =
    dilateLinearIsometryEquiv E F c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ E F f)
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top) f
    (isClosed_eq
      ((Lp.fourierTransformₗᵢ E F).continuous.comp (dilateLinearIsometryEquiv E F c hc).continuous)
      ((dilateLinearIsometryEquiv E F c⁻¹ (inv_ne_zero hc)).continuous.comp
        (Lp.fourierTransformₗᵢ E F).continuous)) fun φ ↦ ?_
  change Lp.fourierTransformₗᵢ E F (dilateLinearIsometryEquiv E F c hc (φ.toLp 2 volume)) =
    dilateLinearIsometryEquiv E F c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ E F (φ.toLp 2 volume))
  set a : ℝ := |c| ^ ((Module.finrank ℝ E : ℝ) / 2)
  let g : E → F := fun x ↦ a • φ (c • x)
  have hg_int : Integrable g (volume : Measure E) :=
    ((φ.integrable (μ := volume)).comp_smul hc).smul a
  have hg_mem : MemLp g 2 (volume : Measure E) := (φ.memLp 2 volume).unitaryDilate hc
  have hqmp_c : QuasiMeasurePreserving (fun x : E ↦ c • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hqmp_inv : QuasiMeasurePreserving (fun ξ : E ↦ c⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)
  have hUg : dilateLinearIsometryEquiv E F c hc (φ.toLp 2 volume) = hg_mem.toLp g := by
    apply Lp.ext
    filter_upwards [coeFn_dilateLinearIsometryEquiv c hc (φ.toLp 2 volume),
      hqmp_c.ae_eq_comp (φ.coeFn_toLp 2 volume), hg_mem.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
  have hFg_pt : ∀ ξ : E, 𝓕 g ξ = (|c⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕 φ (c⁻¹ • ξ) := by
    intro ξ
    have hsmul : 𝓕 g ξ = a • 𝓕 (fun x : E ↦ φ (c • x)) ξ := by
      simp only [g, Real.fourier_eq]
      have hcomm : (fun x : E ↦ 𝐞 (-inner ℝ x ξ) • (a • φ (c • x))) =
          fun x : E ↦ a • (𝐞 (-inner ℝ x ξ) • φ (c • x)) := funext fun x ↦ smul_comm _ a _
      rw [hcomm, integral_smul]
    rw [hsmul, TauCeti.fourier_comp_smul (φ : E → F) c ξ, smul_smul, SchwartzMap.fourier_coe]
    congr 1
    have habs : 0 < |c| := abs_pos.2 hc
    rw [abs_pow, abs_inv, Real.inv_rpow habs.le, ← Real.rpow_natCast |c|,
      ← Real.rpow_neg habs.le, ← Real.rpow_add habs, ← Real.rpow_neg habs.le]
    congr 1
    ring
  rw [hUg]
  apply Lp.ext
  have hF_toLp : (Lp.fourierTransformₗᵢ E F (hg_mem.toLp g) : E → F) =ᵐ[volume] 𝓕 g :=
    hg_int.coeFn_fourier_toLp hg_mem
  have hF_sch :
      (Lp.fourierTransformₗᵢ E F (φ.toLp 2 volume) : E → F) =ᵐ[volume] (𝓕 φ : 𝓢(E, F)) := by
    have heq : Lp.fourierTransformₗᵢ E F (φ.toLp 2 volume) = (𝓕 φ : 𝓢(E, F)).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq φ
    rw [heq]
    exact (𝓕 φ : 𝓢(E, F)).coeFn_toLp 2 volume
  filter_upwards [hF_toLp,
    coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
      (Lp.fourierTransformₗᵢ E F (φ.toLp 2 volume)),
    hqmp_inv.ae_eq_comp hF_sch] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3, hFg_pt ξ]

private lemma eLpNorm_homSobolevWeighted_dilateLinearIsometryEquiv (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 (dilateLinearIsometryEquiv E F c hc f) : Lp F 2 (volume : Measure E)) ξ) 2 volume =
      ENNReal.ofReal (|c| ^ s) *
        eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
          (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  let w : E → F := fun ξ ↦
    (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ
  have hw_meas : AEStronglyMeasurable w (volume : Measure E) :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_const.mul continuous_norm).measurable.pow_const s)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (𝓕 f))
  have hae : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 (dilateLinearIsometryEquiv E F c hc f) : Lp F 2 (volume : Measure E)) ξ) =ᵐ[volume]
      (|c| ^ s : ℝ) •
        (fun ξ : E ↦ (|c⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • w (c⁻¹ • ξ)) := by
    rw [fourier_dilateLinearIsometryEquiv hc f]
    filter_upwards [coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc) (𝓕 f)] with ξ hξ
    rw [hξ, Pi.smul_apply]
    simp only [w]
    have hnorm : 2 * Real.pi * ‖ξ‖ = |c| * (2 * Real.pi * ‖c⁻¹ • ξ‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      have habs : |c| ≠ 0 := abs_ne_zero.2 hc
      field_simp [habs]
    rw [hnorm, Real.mul_rpow (abs_nonneg c) (by positivity), Complex.ofReal_mul,
      ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
    simp only [smul_smul]
    congr 1
    ring
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul,
    eLpNorm_unitaryDilate_two hw_meas (inv_ne_zero hc),
    Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg c) s)]

/-- Unitary `L²` dilation preserves `\dot{H}^s(E, F)` membership for every real order `s`. -/
theorem memHomSobolev_dilateLinearIsometryEquiv_iff (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    MemHomSobolev s (dilateLinearIsometryEquiv E F c hc f) ↔ MemHomSobolev s f := by
  have hpos : 0 < |c| ^ s := Real.rpow_pos_of_pos (abs_pos.2 hc) s
  have hne0 : ENNReal.ofReal (|c| ^ s) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have hnetop : ENNReal.ofReal (|c| ^ s) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [memHomSobolev_def, memHomSobolev_def, memLp_iff, memLp_iff,
    eLpNorm_homSobolevWeighted_dilateLinearIsometryEquiv s hc f]
  constructor
  · intro hlt
    exact lt_top_iff_ne_top.2 fun htop ↦
      (lt_top_iff_ne_top.1 hlt) (by rw [htop, ENNReal.mul_top hne0])
  · intro hlt
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hnetop) hlt

/-- **Homogeneous Sobolev scaling under unitary `L²` dilation**:
`‖dilateLinearIsometryEquiv E F c hc f‖_{\dot{H}^s} = |c|^s ‖f‖_{\dot{H}^s}`. -/
theorem homSobolevNorm_dilateLinearIsometryEquiv (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm s (dilateLinearIsometryEquiv E F c hc f) = |c| ^ s * homSobolevNorm s f := by
  rw [homSobolevNorm_def, homSobolevNorm_def,
    eLpNorm_homSobolevWeighted_dilateLinearIsometryEquiv s hc f,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg c) s)]

omit [CompleteSpace F] in
/-- Unnormalized spatial dilation on `L²(E, F)` representing `x ↦ f (c • x)` for nonzero `c : ℝ`. -/
def compSmul (c : ℝ) (hc : c ≠ 0) (f : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E) :=
  ((|c| ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) • dilateLinearIsometryEquiv E F c hc f

omit [CompleteSpace F] in
/-- Definitional unfolding of `MeasureTheory.Lp.compSmul`. -/
theorem compSmul_def (c : ℝ) (hc : c ≠ 0) (f : Lp F 2 (volume : Measure E)) :
    compSmul c hc f =
      ((|c| ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) • dilateLinearIsometryEquiv E F c hc f := by
  unfold compSmul
  rfl

omit [CompleteSpace F] in
/-- Almost-everywhere evaluation formula for `compSmul`: `(compSmul c hc f) x = f (c • x)`. -/
theorem coeFn_compSmul (c : ℝ) (hc : c ≠ 0) (f : Lp F 2 (volume : Measure E)) :
    (⇑(compSmul c hc f) : E → F) =ᵐ[volume] fun x : E ↦ f (c • x) := by
  rw [compSmul_def]
  filter_upwards [Lp.coeFn_smul (((|c| ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ))
      (dilateLinearIsometryEquiv E F c hc f),
    coeFn_dilateLinearIsometryEquiv c hc f] with x h1 h2
  rw [h1, Pi.smul_apply, h2, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (abs_pos.2 hc)]
  have hexp : -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_smul]

omit [CompleteSpace F] in
/-- `L²` norm scaling of spatial dilation: `‖compSmul c hc f‖ = |c|^{-d/2} ‖f‖`. -/
theorem norm_compSmul (c : ℝ) (hc : c ≠ 0) (f : Lp F 2 (volume : Measure E)) :
    ‖compSmul c hc f‖ = |c| ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖f‖ := by
  rw [compSmul_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg c) _),
    LinearIsometryEquiv.norm_map]

omit [CompleteSpace F] in
/-- Spatial dilation preserves almost-everywhere `L^∞` bounds. -/
theorem ae_norm_compSmul_le (c : ℝ) (hc : c ≠ 0) {f : Lp F 2 (volume : Measure E)} {M : ℝ}
    (hf : ∀ᵐ x ∂(volume : Measure E), ‖f x‖ ≤ M) :
    ∀ᵐ x ∂(volume : Measure E), ‖compSmul c hc f x‖ ≤ M := by
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ c • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  filter_upwards [coeFn_compSmul c hc f, hqmp.ae hf] with x hx hM
  rw [hx]
  exact hM

/-- Spatial dilation preserves `\dot{H}^s(E, F)` membership for every real order `s`. -/
theorem memHomSobolev_compSmul_iff (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    MemHomSobolev s (compSmul c hc f) ↔ MemHomSobolev s f := by
  rw [compSmul_def]
  have hne : (((|c| ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 hc) _).ne'
  constructor
  · intro h
    have h' := h.smul ((((|c| ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ))⁻¹)
    rw [inv_smul_smul₀ hne] at h'
    exact (memHomSobolev_dilateLinearIsometryEquiv_iff s hc f).1 h'
  · intro h
    exact ((memHomSobolev_dilateLinearIsometryEquiv_iff s hc f).2 h).smul _

/-- **Homogeneous Sobolev scaling under spatial dilation**:
`‖compSmul c hc f‖_{\dot{H}^s} = |c|^{s - d/2} ‖f‖_{\dot{H}^s}`. -/
theorem homSobolevNorm_compSmul (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm s (compSmul c hc f) =
      |c| ^ (s - (Module.finrank ℝ E : ℝ) / 2) * homSobolevNorm s f := by
  rw [compSmul_def, homSobolevNorm_smul, homSobolevNorm_dilateLinearIsometryEquiv s hc f,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg c) _),
    ← mul_assoc, ← Real.rpow_add (abs_pos.2 hc)]
  congr 2
  ring

/-- **Positive spatial dilation scaling**: for `r > 0`,
`‖compSmul r hr.ne' f‖_{\dot{H}^s} = r^{s - d/2} ‖f‖_{\dot{H}^s}`. -/
theorem homSobolevNorm_compSmul_of_pos (s : ℝ) {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm s (compSmul r hr.ne' f) =
      r ^ (s - (Module.finrank ℝ E : ℝ) / 2) * homSobolevNorm s f := by
  rw [homSobolevNorm_compSmul s hr.ne' f, abs_of_pos hr]

end Dilation

/-! ### 3. Homogeneous Kato–Ponce / Moser Product Estimate -/

section KatoPonce

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma toLp_inclusion_toBesselPotentialSpace {s : ℝ} (hs : 0 ≤ s)
    {f : Lp ℂ 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    (BesselPotentialSpace.inclusion hs (toBesselPotentialSpace hs hf)).toLp = f := by
  set u : Lp ℂ 2 (volume : Measure E) :=
    (BesselPotentialSpace.inclusion hs (toBesselPotentialSpace hs hf)).toLp
  have hdu : (u : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ)) := by
    rw [← (BesselPotentialSpace.inclusion hs (toBesselPotentialSpace hs hf)).bessel_toDistr_eq_toLp,
      besselPotential_zero, ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion,
      toDistr_toBesselPotentialSpace]
  exact Lp.ext (Lp.ae_eq_of_toTemperedDistribution_apply_eq u
    ((Lp.memLp f).locallyIntegrable one_le_two) fun φ ↦ by
      rw [hdu, Lp.toTemperedDistribution_apply])

/-- **Homogeneous Kato–Ponce / Moser product estimate.** On any finite-dimensional real inner
product space `E` and for any `s > 0`, there exists a constant `C > 0` depending only on `E` and
`s` such that for all `f, g ∈ L²(E, ℂ) ∩ \dot{H}^s(E, ℂ)` with a.e. `L^∞` bounds `M_f, M_g ≥ 0`,
their pointwise product belongs to `L²(E, ℂ) ∩ \dot{H}^s(E, ℂ)` and satisfies
`‖f · g‖_{\dot{H}^s} ≤ C (M_f ‖g‖_{\dot{H}^s} + ‖f‖_{\dot{H}^s} M_g)`. -/
theorem exists_homSobolevNorm_mul_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (M_f M_g : ℝ),
        0 ≤ M_f → 0 ≤ M_g →
        (∀ᵐ x ∂(volume : Measure E), ‖f x‖ ≤ M_f) →
        (∀ᵐ x ∂(volume : Measure E), ‖g x‖ ≤ M_g) →
        MemHomSobolev s f → MemHomSobolev s g →
        ∃ hfg : MemLp (fun x ↦ f x * g x) 2 (volume : Measure E),
          MemHomSobolev s (hfg.toLp _) ∧
          homSobolevNorm s (hfg.toLp _) ≤
            C * (M_f * homSobolevNorm s g + homSobolevNorm s f * M_g) := by
  obtain ⟨C_prod, hC_prod, hKP⟩ := TauCeti.katoPonce_product_euclidean (E := E) hs
  set C : ℝ := (2 * Real.pi) ^ s * 2 ^ (s / 2) * C_prod
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f g M_f M_g hMf hMg hf_le hg_le hf_sob hg_sob ↦ ?_⟩
  have hfg : MemLp (fun x ↦ f x * g x) 2 (volume : Measure E) :=
    (Lp.memLp g).of_le_mul (c := M_f)
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g))
      (hf_le.mono fun x hx ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  set w : Lp ℂ 2 (volume : Measure E) := hfg.toLp _
  have hstep : ∀ {r : ℝ}, 0 < r →
      MemHomSobolev s w ∧
      homSobolevNorm s w ≤
        C * (M_f * (r ^ (-s) * ‖g‖ + homSobolevNorm s g) +
          (r ^ (-s) * ‖f‖ + homSobolevNorm s f) * M_g) := by
    intro r hr
    set fr := compSmul r hr.ne' f
    set gr := compSmul r hr.ne' g
    set wr := compSmul r hr.ne' w
    have hfr_sob : MemHomSobolev s fr := (memHomSobolev_compSmul_iff s hr.ne' f).2 hf_sob
    have hgr_sob : MemHomSobolev s gr := (memHomSobolev_compSmul_iff s hr.ne' g).2 hg_sob
    set Fr : H^{s}(E, ℂ) := toBesselPotentialSpace hs.le hfr_sob
    set Gr : H^{s}(E, ℂ) := toBesselPotentialSpace hs.le hgr_sob
    have hFr_ae : ((BesselPotentialSpace.inclusion hs.le Fr).toLp : E → ℂ) =ᵐ[volume] fr := by
      rw [toLp_inclusion_toBesselPotentialSpace hs.le hfr_sob]
    have hGr_ae : ((BesselPotentialSpace.inclusion hs.le Gr).toLp : E → ℂ) =ᵐ[volume] gr := by
      rw [toLp_inclusion_toBesselPotentialSpace hs.le hgr_sob]
    obtain ⟨Wr, hWr_ae, hWr_le⟩ := hKP Fr Gr fr gr M_f M_g hMf hMg
      (ae_norm_compSmul_le r hr.ne' hf_le) (ae_norm_compSmul_le r hr.ne' hg_le) hFr_ae hGr_ae
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ r • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hr.ne'
    have hwr_eq : (BesselPotentialSpace.inclusion hs.le Wr).toLp = wr := by
      apply Lp.ext
      filter_upwards [hWr_ae, coeFn_compSmul r hr.ne' w, hqmp.ae_eq_comp hfg.coeFn_toLp,
        coeFn_compSmul r hr.ne' f, coeFn_compSmul r hr.ne' g] with x h1 h2 h3 h4 h5
      dsimp only [Function.comp_apply] at h3
      rw [h1, h2, h3, h4, h5]
    have hwr_distr : (wr : 𝓢'(E, ℂ)) = Wr.toDistr := by
      rw [← hwr_eq, ← (BesselPotentialSpace.inclusion hs.le Wr).bessel_toDistr_eq_toLp,
        besselPotential_zero, ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
    have hwr_sob : MemHomSobolev s wr := by
      rw [memHomSobolev_iff_memSobolev hs.le, hwr_distr]
      exact Wr.memSobolev_toDistr
    have hw_sob : MemHomSobolev s w := (memHomSobolev_compSmul_iff s hr.ne' w).1 hwr_sob
    have hWr_eq : toBesselPotentialSpace hs.le hwr_sob = Wr :=
      BesselPotentialSpace.ext (by rw [toDistr_toBesselPotentialSpace, hwr_distr])
    have hbound_wr : homSobolevNorm s wr ≤
        C * (M_f * (‖gr‖ + homSobolevNorm s gr) + (‖fr‖ + homSobolevNorm s fr) * M_g) := by
      have h1 : homSobolevNorm s wr ≤ (2 * Real.pi) ^ s * ‖Wr‖ := by
        rw [← hWr_eq]
        exact homSobolevNorm_le_mul_norm_toBesselPotentialSpace hs.le hwr_sob
      have hF_bd : ‖Fr‖ ≤ 2 ^ (s / 2) * (‖fr‖ + homSobolevNorm s fr) :=
        norm_toBesselPotentialSpace_le hs.le hfr_sob
      have hG_bd : ‖Gr‖ ≤ 2 ^ (s / 2) * (‖gr‖ + homSobolevNorm s gr) :=
        norm_toBesselPotentialSpace_le hs.le hgr_sob
      calc homSobolevNorm s wr
          ≤ (2 * Real.pi) ^ s * ‖Wr‖ := h1
        _ ≤ (2 * Real.pi) ^ s * (C_prod * (M_f * ‖Gr‖ + ‖Fr‖ * M_g)) :=
            mul_le_mul_of_nonneg_left hWr_le (by positivity)
        _ ≤ (2 * Real.pi) ^ s *
              (C_prod * (M_f * (2 ^ (s / 2) * (‖gr‖ + homSobolevNorm s gr)) +
                (2 ^ (s / 2) * (‖fr‖ + homSobolevNorm s fr)) * M_g)) := by gcongr
        _ = C * (M_f * (‖gr‖ + homSobolevNorm s gr) + (‖fr‖ + homSobolevNorm s fr) * M_g) := by
            dsimp only [C]; ring
    set d : ℝ := (Module.finrank ℝ E : ℝ)
    have hscale_pos : 0 < r ^ (s - d / 2) := Real.rpow_pos_of_pos hr _
    have hinv_r : r ^ (-(d / 2)) = r ^ (s - d / 2) * r ^ (-s) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hneg_d : -(d : ℝ) / 2 = -(d / 2) := neg_div 2 d
    have hfr_n : ‖fr‖ = r ^ (s - d / 2) * (r ^ (-s) * ‖f‖) := by
      rw [norm_compSmul r hr.ne' f, abs_of_pos hr, hneg_d, hinv_r, mul_assoc]
    have hgr_n : ‖gr‖ = r ^ (s - d / 2) * (r ^ (-s) * ‖g‖) := by
      rw [norm_compSmul r hr.ne' g, abs_of_pos hr, hneg_d, hinv_r, mul_assoc]
    rw [homSobolevNorm_compSmul_of_pos s hr w, homSobolevNorm_compSmul_of_pos s hr f,
      homSobolevNorm_compSmul_of_pos s hr g, hfr_n, hgr_n] at hbound_wr
    have hfactor :
        C * (M_f * (r ^ (s - d / 2) * (r ^ (-s) * ‖g‖) + r ^ (s - d / 2) * homSobolevNorm s g) +
          (r ^ (s - d / 2) * (r ^ (-s) * ‖f‖) + r ^ (s - d / 2) * homSobolevNorm s f) * M_g) =
        r ^ (s - d / 2) *
          (C * (M_f * (r ^ (-s) * ‖g‖ + homSobolevNorm s g) +
            (r ^ (-s) * ‖f‖ + homSobolevNorm s f) * M_g)) := by ring
    rw [hfactor] at hbound_wr
    exact ⟨hw_sob, le_of_mul_le_mul_left hbound_wr hscale_pos⟩
  refine ⟨hfg, (hstep one_pos).1, ?_⟩
  have htend_r : Tendsto (fun r : ℝ ↦ r ^ (-s)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hs
  have htend_rhs :
      Tendsto (fun r : ℝ ↦
        C * (M_f * (r ^ (-s) * ‖g‖ + homSobolevNorm s g) +
          (r ^ (-s) * ‖f‖ + homSobolevNorm s f) * M_g))
        atTop (𝓝 (C * (M_f * homSobolevNorm s g + homSobolevNorm s f * M_g))) := by
    have hlim : C * (M_f * (0 * ‖g‖ + homSobolevNorm s g) + (0 * ‖f‖ + homSobolevNorm s f) * M_g) =
        C * (M_f * homSobolevNorm s g + homSobolevNorm s f * M_g) := by ring
    rw [← hlim]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul ((htend_r.mul tendsto_const_nhds).add tendsto_const_nhds)).add
        (((htend_r.mul tendsto_const_nhds).add tendsto_const_nhds).mul tendsto_const_nhds))
  exact ge_of_tendsto htend_rhs
    (eventually_atTop.2 ⟨(1 : ℝ), fun r hr ↦ (hstep (by linarith)).2⟩)

/-- **Real-valued homogeneous Kato–Ponce / Moser product estimate.** Specialization of
`MeasureTheory.Lp.exists_homSobolevNorm_mul_le` to real-valued functions embedded in `L²(E, ℂ)`
via `Complex.ofRealCLM.compLp`. -/
theorem exists_homSobolevNorm_mul_real_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f g : E → ℝ} (hf : MemLp f 2 (volume : Measure E))
        (hg : MemLp g 2 (volume : Measure E)) (M_f M_g : ℝ),
        0 ≤ M_f → 0 ≤ M_g →
        (∀ᵐ x ∂(volume : Measure E), |f x| ≤ M_f) →
        (∀ᵐ x ∂(volume : Measure E), |g x| ≤ M_g) →
        MemHomSobolev s (Complex.ofRealCLM.compLp (hf.toLp f)) →
        MemHomSobolev s (Complex.ofRealCLM.compLp (hg.toLp g)) →
        ∃ hfg : MemLp (fun x ↦ f x * g x) 2 (volume : Measure E),
          MemHomSobolev s (Complex.ofRealCLM.compLp (hfg.toLp _)) ∧
          homSobolevNorm s (Complex.ofRealCLM.compLp (hfg.toLp _)) ≤
            C * (M_f * homSobolevNorm s (Complex.ofRealCLM.compLp (hg.toLp g)) +
              homSobolevNorm s (Complex.ofRealCLM.compLp (hf.toLp f)) * M_g) := by
  obtain ⟨C, hC_pos, hKP⟩ := exists_homSobolevNorm_mul_le (E := E) hs
  refine ⟨C, hC_pos, fun {f g} hf hg M_f M_g hMf hMg hf_le hg_le hf_sob hg_sob ↦ ?_⟩
  set fc : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (hf.toLp f)
  set gc : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (hg.toLp g)
  have hfc_ae : (fc : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf.toLp f), hf.coeFn_toLp] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2]
  have hgc_ae : (gc : E → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg.toLp g), hg.coeFn_toLp] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2]
  have hfc_le : ∀ᵐ x ∂(volume : Measure E), ‖fc x‖ ≤ M_f := by
    filter_upwards [hfc_ae, hf_le] with x h1 h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact h2
  have hgc_le : ∀ᵐ x ∂(volume : Measure E), ‖gc x‖ ≤ M_g := by
    filter_upwards [hgc_ae, hg_le] with x h1 h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact h2
  obtain ⟨hfg_c, hsob_c, hle_c⟩ := hKP fc gc M_f M_g hMf hMg hfc_le hgc_le hf_sob hg_sob
  have hfg : MemLp (fun x ↦ f x * g x) 2 (volume : Measure E) :=
    hg.of_le_mul (c := M_f) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (hf_le.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have heq : Complex.ofRealCLM.compLp (hfg.toLp _) = hfg_c.toLp _ := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hfg.toLp _), hfg.coeFn_toLp,
      hfg_c.coeFn_toLp, hfc_ae, hgc_ae] with x h1 h2 h3 h4 h5
    rw [h1, Complex.ofRealCLM_apply, h2, h3, h4, h5, Complex.ofReal_mul]
  refine ⟨hfg, ?_⟩
  rw [heq]
  exact ⟨hsob_c, hle_c⟩

end KatoPonce

/-! ### 4. Non-Vacuity Gaussian Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian non-vacuity witness** on any positive-dimensional real inner product space `E`:
the standard Gaussian `g(x) = exp(-π ‖x‖²)` lies in `L² ∩ L^∞` (with `‖g‖_∞ ≤ 1`) and `\dot{H}^s`
for every `s ≥ 0`, has strictly positive `\dot{H}^s` norm, satisfies exact dilation scaling,
consecutive-order interpolation at `k = 1`, and yields a strictly positive product norm in
`exists_homSobolevNorm_mul_le`. -/
theorem exists_gaussian_homSobolev_katoPonce_witness (hdim : 0 < Module.finrank ℝ E)
    {s : ℝ} (hs : 0 < s) :
    ∃ g : Lp ℂ 2 (volume : Measure E),
      (∀ᵐ x ∂(volume : Measure E), ‖g x‖ ≤ 1) ∧
      MemHomSobolev s g ∧ 0 < homSobolevNorm s g ∧
      homSobolevNorm 1 g ^ 2 ≤ homSobolevNorm 0 g * homSobolevNorm 2 g ∧
      homSobolevNorm s (compSmul 2 two_ne_zero g) =
        (2 : ℝ) ^ (s - (Module.finrank ℝ E : ℝ) / 2) * homSobolevNorm s g ∧
      ∃ hgg : MemLp (fun x ↦ g x * g x) 2 (volume : Measure E),
        MemHomSobolev s (hgg.toLp _) ∧ 0 < homSobolevNorm s (hgg.toLp _) := by
  let φ : 𝓢(E, ℂ) := SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  set g : Lp ℂ 2 (volume : Measure E) := φ.toLp 2 volume
  have hφ_eval : ∀ x : E, φ x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ)) := fun x ↦ by
    simp [φ]
  have hle1 : ∀ᵐ x ∂(volume : Measure E), ‖g x‖ ≤ 1 := by
    filter_upwards [φ.coeFn_toLp 2 volume] with x hx
    rw [hx, hφ_eval x, Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ)).re = -Real.pi * ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])
  have hg_ne : g ≠ 0 := by
    intro h0
    have hae := (φ.coeFn_toLp 2 volume).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E))
    have heq := congrFun ((φ.continuous.ae_eq_iff_eq (volume : Measure E) continuous_zero).1 hae) 0
    have h1 : φ 0 = 1 := by simp [hφ_eval 0]
    rw [h1, Pi.zero_apply] at heq
    exact one_ne_zero heq
  have hmem_s : MemHomSobolev s g := SchwartzMap.memHomSobolev_of_nonneg hs.le φ
  have hpos_s : 0 < homSobolevNorm s g :=
    lt_of_le_of_ne (homSobolevNorm_nonneg s g)
      (Ne.symm (mt (homSobolevNorm_eq_zero_iff hdim hmem_s).1 hg_ne))
  have hinterp : homSobolevNorm 1 g ^ 2 ≤ homSobolevNorm 0 g * homSobolevNorm 2 g := by
    simpa using homSobolevNorm_sq_le_pred_mul_succ (k := 1) le_rfl
      (SchwartzMap.memHomSobolev_of_nonneg (by norm_num) φ)
      (SchwartzMap.memHomSobolev_of_nonneg (by norm_num) φ)
  have hscale : homSobolevNorm s (compSmul 2 two_ne_zero g) =
      (2 : ℝ) ^ (s - (Module.finrank ℝ E : ℝ) / 2) * homSobolevNorm s g :=
    homSobolevNorm_compSmul_of_pos s two_pos g
  obtain ⟨_, _, hKP⟩ := exists_homSobolevNorm_mul_le (E := E) hs
  obtain ⟨hgg, hgg_sob, _⟩ := hKP g g 1 1 zero_le_one zero_le_one hle1 hle1 hmem_s hmem_s
  have hgg_ne : hgg.toLp _ ≠ 0 := by
    intro h0
    have hae : (fun x : E ↦ φ x * φ x) =ᵐ[volume] (0 : E → ℂ) := by
      filter_upwards [φ.coeFn_toLp 2 volume, hgg.coeFn_toLp,
        h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h2 h3
      rw [← h1, ← h2, h3]
    have heq := congrFun (((φ.continuous.mul φ.continuous).ae_eq_iff_eq
      (volume : Measure E) continuous_zero).1 hae) 0
    have h1 : φ 0 = 1 := by simp [hφ_eval 0]
    simp [h1] at heq
  have hgg_pos : 0 < homSobolevNorm s (hgg.toLp _) :=
    lt_of_le_of_ne (homSobolevNorm_nonneg s _)
      (Ne.symm (mt (homSobolevNorm_eq_zero_iff hdim hgg_sob).1 hgg_ne))
  exact ⟨g, hle1, hmem_s, hpos_s, hinterp, hscale, hgg, hgg_sob, hgg_pos⟩

/-- **Three-dimensional Gaussian witness** for homogeneous Sobolev interpolation, dilation scaling,
and the Kato–Ponce product estimate on `EuclideanSpace ℝ (Fin 3)`. -/
theorem gaussian_homSobolev_katoPonce_witness_vec3 {s : ℝ} (hs : 0 < s) :
    ∃ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), ‖g x‖ ≤ 1) ∧
      MemHomSobolev s g ∧ 0 < homSobolevNorm s g ∧
      homSobolevNorm 1 g ^ 2 ≤ homSobolevNorm 0 g * homSobolevNorm 2 g ∧
      homSobolevNorm s (compSmul 2 two_ne_zero g) =
        (2 : ℝ) ^ (s - 3 / 2 : ℝ) * homSobolevNorm s g ∧
      ∃ hgg : MemLp (fun x ↦ g x * g x) 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
        MemHomSobolev s (hgg.toLp _) ∧ 0 < homSobolevNorm s (hgg.toLp _) := by
  simpa [finrank_euclideanSpace_fin] using
    exists_gaussian_homSobolev_katoPonce_witness (E := EuclideanSpace ℝ (Fin 3)) (by simp) hs

end Witnesses

end MeasureTheory.Lp
