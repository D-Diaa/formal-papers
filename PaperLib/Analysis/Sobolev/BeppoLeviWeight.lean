/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BeppoLeviSpace

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Beppo-Levi Weights, Geometric-Mean Interpolation, and Gaussian Non-Vacuity

This module defines the homogeneous Beppo-Levi weight `beppoLeviWeight` and the half-order
Beppo-Levi weight `halfOrderBeppoLeviWeight` on a normed space `E`, establishes their basic
positivity, evenness, continuity, almost-everywhere nonvanishing, and pointwise relations to
`BeppoLevi.angBesselWeight`, proves a general geometric-mean weighted `L²` Cauchy-Schwarz
interpolation theorem (deriving `MemLp` for the intermediate weight automatically), and provides
polynomial growth bounds, Schwartz-space embeddings into `WeightedFourierSpace`, and universal
Gaussian non-vacuity in `RealWeightedFourierSpace`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.Sobolev.beppoLeviWeight`: the Beppo-Levi weight
  `(1 + (2π‖ξ‖)^2)^{s/2} (2π‖ξ‖)`.
* `PaperLib.Analysis.Sobolev.halfOrderBeppoLeviWeight`: the half-order Beppo-Levi weight
  `(1 + (2π‖ξ‖)^2)^{s/2} √(2π‖ξ‖)`.
* `PaperLib.Analysis.Sobolev.schwartzToWeightedFourier`: canonical embedding of `𝓢(E, F)` into
  `WeightedFourierSpace E F w` via the Fourier transform whenever `w` is a.e. strongly measurable
  with polynomial growth.

## Main results

* `PaperLib.Analysis.Sobolev.beppoLeviWeight_sub_half_le_halfOrderBeppoLeviWeight`,
  `PaperLib.Analysis.Sobolev.halfOrderBeppoLeviWeight_sq_eq_angBesselWeight_mul_beppoLeviWeight`:
  pointwise order comparisons and geometric-mean identity.
* `PaperLib.Analysis.Sobolev.memLp_fourierWeightMeasure_of_sq_le_mul`,
  `PaperLib.Analysis.Sobolev.norm_sq_le_mul_of_sq_le_mul`,
  `PaperLib.Analysis.Sobolev.memLp_halfOrderBeppoLeviWeight_of_memLp`,
  `PaperLib.Analysis.Sobolev.norm_halfOrderBeppoLevi_sq_le_ang_mul_beppoLevi`: general
  geometric-mean weighted `L²` membership and Cauchy-Schwarz interpolation.
* `PaperLib.Analysis.Sobolev.angBesselWeight_le_poly`,
  `PaperLib.Analysis.Sobolev.beppoLeviWeight_le_poly`,
  `PaperLib.Analysis.Sobolev.halfOrderBeppoLeviWeight_le_poly`,
  `PaperLib.Analysis.Sobolev.schwartz_memLp_fourierWeight`,
  `PaperLib.Analysis.Sobolev.exists_gaussian_mem_realWeightedFourierSpace`,
  `PaperLib.Analysis.Sobolev.exists_schwartz_mem_realWeightedFourierSpace`: polynomial growth,
  Schwartz membership, and Gaussian non-vacuity in `RealWeightedFourierSpace`.

## References

* Jacques Deny and Jacques-Louis Lions, *Les espaces du type de Beppo Levi*,
  Ann. Inst. Fourier 5 (1954), 305-370, DOI `10.5802/aif.55`.
* Hajer Bahouri, Jean-Yves Chemin, and Raphaël Danchin, *Fourier Analysis and Nonlinear Partial
  Differential Equations*, Springer, 2011, DOI `10.1007/978-3-642-16830-7`.
* Felipe Linares and Gustavo Ponce, *Introduction to Nonlinear Dispersive Equations*,
  Springer, 2014, DOI `10.1007/978-1-4939-2181-2`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open BeppoLevi Filter FourierTransform MeasureTheory Set
open scoped ENNReal SchwartzMap

section ConcreteWeights

variable {E : Type*} [NormedAddCommGroup E]

/-- The Beppo-Levi weight `(1 + (2π‖ξ‖)^2)^{s/2} (2π‖ξ‖)`. -/
@[expose] def beppoLeviWeight (s : ℝ) (ξ : E) : ℝ :=
  (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (2 * Real.pi * ‖ξ‖)

/-- Defining formula for `beppoLeviWeight`. -/
theorem beppoLeviWeight_def (s : ℝ) (ξ : E) :
    beppoLeviWeight s ξ = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (2 * Real.pi * ‖ξ‖) := rfl

/-- The half-order Beppo-Levi weight `(1 + (2π‖ξ‖)^2)^{s/2} √(2π‖ξ‖)`. -/
@[expose] def halfOrderBeppoLeviWeight (s : ℝ) (ξ : E) : ℝ :=
  (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * Real.sqrt (2 * Real.pi * ‖ξ‖)

/-- Defining formula for `halfOrderBeppoLeviWeight`. -/
theorem halfOrderBeppoLeviWeight_def (s : ℝ) (ξ : E) :
    halfOrderBeppoLeviWeight s ξ =
      (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * Real.sqrt (2 * Real.pi * ‖ξ‖) := rfl

/-- Nonnegativity of `beppoLeviWeight`. -/
theorem beppoLeviWeight_nonneg (s : ℝ) (ξ : E) : 0 ≤ beppoLeviWeight s ξ := by
  rw [beppoLeviWeight_def]; positivity

/-- Nonnegativity of `halfOrderBeppoLeviWeight`. -/
theorem halfOrderBeppoLeviWeight_nonneg (s : ℝ) (ξ : E) : 0 ≤ halfOrderBeppoLeviWeight s ξ := by
  rw [halfOrderBeppoLeviWeight_def]; positivity

/-- Evenness of `beppoLeviWeight` in `ξ`. -/
@[simp] theorem beppoLeviWeight_neg (s : ℝ) (ξ : E) :
    beppoLeviWeight s (-ξ) = beppoLeviWeight s ξ := by
  simp [beppoLeviWeight_def]

/-- Evenness of `halfOrderBeppoLeviWeight` in `ξ`. -/
@[simp] theorem halfOrderBeppoLeviWeight_neg (s : ℝ) (ξ : E) :
    halfOrderBeppoLeviWeight s (-ξ) = halfOrderBeppoLeviWeight s ξ := by
  simp [halfOrderBeppoLeviWeight_def]

/-- Continuity of `beppoLeviWeight s`. -/
theorem continuous_beppoLeviWeight (s : ℝ) : Continuous (beppoLeviWeight (E := E) s) := by
  rw [show beppoLeviWeight (E := E) s = fun ξ ↦ angBesselWeight s ξ * (2 * Real.pi * ‖ξ‖) from
    funext fun ξ ↦ by rw [beppoLeviWeight_def, angBesselWeight_def]]
  exact (continuous_angBesselWeight (E := E) s).mul (by fun_prop)

/-- Continuity of `halfOrderBeppoLeviWeight s`. -/
theorem continuous_halfOrderBeppoLeviWeight (s : ℝ) :
    Continuous (halfOrderBeppoLeviWeight (E := E) s) := by
  rw [show halfOrderBeppoLeviWeight (E := E) s =
      fun ξ ↦ angBesselWeight s ξ * Real.sqrt (2 * Real.pi * ‖ξ‖) from
    funext fun ξ ↦ by rw [halfOrderBeppoLeviWeight_def, angBesselWeight_def]]
  exact (continuous_angBesselWeight (E := E) s).mul
    ((by fun_prop : Continuous fun ξ : E ↦ 2 * Real.pi * ‖ξ‖).sqrt)

/-- Pointwise domination `beppoLeviWeight (s - 1/2) ξ ≤ halfOrderBeppoLeviWeight s ξ`. -/
theorem beppoLeviWeight_sub_half_le_halfOrderBeppoLeviWeight (s : ℝ) (ξ : E) :
    beppoLeviWeight (s - 1 / 2) ξ ≤ halfOrderBeppoLeviWeight s ξ := by
  rw [beppoLeviWeight_def, halfOrderBeppoLeviWeight_def]
  set r : ℝ := 2 * Real.pi * ‖ξ‖
  have hr : 0 ≤ r := by positivity
  have hexp : (1 + r ^ 2) ^ ((s - 1 / 2) / 2) =
      (1 + r ^ 2) ^ (s / 2) * (1 + r ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [hexp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases hr.eq_or_lt with hr0 | hr_pos
  · simp [← hr0]
  · have hle : r ^ 2 ≤ 1 + r ^ 2 := by linarith
    have hpow : Real.sqrt r ≤ (1 + r ^ 2) ^ (1 / 4 : ℝ) := by
      have h1 : r ^ (1 / 2 : ℝ) ≤ (r ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_num
      exact (Real.sqrt_eq_rpow r).symm ▸ h1.trans (Real.rpow_le_rpow (sq_nonneg _) hle
        (by positivity))
    have hmul : r ≤ Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) := by
      calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr).symm
        _ ≤ Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) := by gcongr
    have hpos : (0 : ℝ) < (1 + r ^ 2) ^ (1 / 4 : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hpos]
    exact hmul

/-- Geometric-mean product identity
`(halfOrderBeppoLeviWeight s ξ)² = angBesselWeight s ξ * beppoLeviWeight s ξ`. -/
theorem halfOrderBeppoLeviWeight_sq_eq_angBesselWeight_mul_beppoLeviWeight (s : ℝ) (ξ : E) :
    halfOrderBeppoLeviWeight s ξ ^ 2 = angBesselWeight s ξ * beppoLeviWeight s ξ := by
  have hexp : (Real.sqrt (2 * Real.pi * ‖ξ‖)) ^ 2 = 2 * Real.pi * ‖ξ‖ :=
    Real.sq_sqrt (by positivity)
  have hadd : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) *
      (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [halfOrderBeppoLeviWeight_def, angBesselWeight_def, beppoLeviWeight_def,
    mul_pow ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)), hexp, sq ((1 + _ ^ 2) ^ (s / 2))]
  calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) *
        (2 * Real.pi * ‖ξ‖)
      = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s * (2 * Real.pi * ‖ξ‖) := by rw [hadd]
    _ = _ := by rw [← hadd]; ring

end ConcreteWeights

section ConcreteWeightsAE

/-- In any positive-dimensional finite-dimensional real inner product space, `beppoLeviWeight s`
is nonzero almost everywhere with respect to Lebesgue measure. -/
theorem beppoLeviWeight_ae_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) (s : ℝ) :
    ∀ᵐ ξ : E ∂volume, beppoLeviWeight s ξ ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  have hae_ne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : E))
  filter_upwards [hae_ne] with ξ hξ
  rw [beppoLeviWeight_def]
  exact mul_ne_zero (by positivity) (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hξ))

/-- In any positive-dimensional finite-dimensional real inner product space,
`halfOrderBeppoLeviWeight s` is nonzero almost everywhere with respect to Lebesgue measure. -/
theorem halfOrderBeppoLeviWeight_ae_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) (s : ℝ) :
    ∀ᵐ ξ : E ∂volume, halfOrderBeppoLeviWeight s ξ ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  have hae_ne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : E))
  filter_upwards [hae_ne] with ξ hξ
  rw [halfOrderBeppoLeviWeight_def]
  exact mul_ne_zero (by positivity)
    (Real.sqrt_ne_zero'.2 (mul_pos (by positivity) (norm_pos_iff.2 hξ)))

end ConcreteWeightsAE

section GeometricMeanInterpolation

private lemma norm_abs_mul_weight_eq_weighted_norm {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {w : E → ℝ} (hw : AEMeasurable w volume)
    {f : E → F} (hf_vol : AEStronglyMeasurable f volume)
    (hf_w : MemLp f 2 (fourierWeightMeasure E w)) :
    MemLp (fun ξ : E ↦ |w ξ| * ‖f ξ‖) (ENNReal.ofReal 2) volume ∧
      (∫ ξ : E, (|w ξ| * ‖f ξ‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖hf_w.toLp f‖ := by
  have hw_abs : AEMeasurable (fun ξ : E ↦ |w ξ|) volume :=
    continuous_abs.measurable.comp_aemeasurable hw
  have hu_meas : AEStronglyMeasurable (fun ξ : E ↦ |w ξ| * ‖f ξ‖) volume :=
    hw_abs.aestronglyMeasurable.mul hf_vol.norm
  have h_eLp : eLpNorm (fun ξ : E ↦ |w ξ| * ‖f ξ‖) 2 volume =
      eLpNorm f 2 (fourierWeightMeasure E w) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_meas,
      ENNReal.toReal_ofNat, one_div,
      eLpNorm_weighted_eq_lintegral hw hf_w.aestronglyMeasurable]
    congr 1
    · refine lintegral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        Real.eNorm_eq_ofReal (abs_nonneg _), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          zero_le_two,
        Real.rpow_two, sq_abs, eNorm_norm]
    · norm_num
  have hmem : MemLp (fun ξ : E ↦ |w ξ| * ‖f ξ‖) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_iff, h_eLp]
    exact hf_w.eLpNorm_lt_top
  refine ⟨hmem, ?_⟩
  have hnorm_eq : (∫ ξ : E, (|w ξ| * ‖f ξ‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      (eLpNorm (fun ξ : E ↦ |w ξ| * ‖f ξ‖) 2 volume).toReal := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simp) ENNReal.ofNat_ne_top
        (by simpa [ENNReal.ofReal_ofNat] using hmem),
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    · refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    · rw [ENNReal.toReal_ofNat, one_div]
  rw [hnorm_eq, h_eLp, ← Lp.norm_toLp f hf_w]

/-- Automatic `MemLp` derivation for geometric-mean weighted `L²` spaces: if `wMid² ≤ w₁ * w₂`
a.e. for measurable weights, then `f ∈ L²(w₁)` and `f ∈ L²(w₂)` imply `f ∈ L²(wMid)`. -/
theorem memLp_fourierWeightMeasure_of_sq_le_mul {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {w₁ w₂ wMid : E → ℝ} (hw₁ : AEMeasurable w₁ volume)
    (hw₂ : AEMeasurable w₂ volume) (hwMid : AEMeasurable wMid volume)
    (hsq : ∀ᵐ ξ ∂volume, wMid ξ ^ 2 ≤ w₁ ξ * w₂ ξ) {f : E → F}
    (hf_vol : AEStronglyMeasurable f volume)
    (hf₁ : MemLp f 2 (fourierWeightMeasure E w₁))
    (hf₂ : MemLp f 2 (fourierWeightMeasure E w₂)) :
    MemLp f 2 (fourierWeightMeasure E wMid) := by
  have hf_mid_meas : AEStronglyMeasurable f (fourierWeightMeasure E wMid) :=
    hf_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [MemLp, eLpNorm_weighted_eq_lintegral hwMid hf_mid_meas]
  have hI₁ : (∫⁻ ξ : E, ENNReal.ofReal (w₁ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ := by
    have hlt := hf₁.eLpNorm_lt_top
    rw [eLpNorm_weighted_eq_lintegral hw₁ hf₁.aestronglyMeasurable, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hlt
  have hI₂ : (∫⁻ ξ : E, ENNReal.ofReal (w₂ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ := by
    have hlt := hf₂.eLpNorm_lt_top
    rw [eLpNorm_weighted_eq_lintegral hw₂ hf₂.aestronglyMeasurable, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hlt
  have hm₁ : AEMeasurable (fun ξ : E ↦ ENNReal.ofReal (w₁ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ)) volume :=
    (hw₁.pow_const 2).ennreal_ofReal.mul (hf_vol.eNorm.pow_const 2)
  have hle :
      (∫⁻ ξ : E, ENNReal.ofReal (wMid ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) ≤
        (∫⁻ ξ : E, ENNReal.ofReal (w₁ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) +
          (∫⁻ ξ : E, ENNReal.ofReal (w₂ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) := by
    rw [← lintegral_add_left' hm₁]
    refine lintegral_mono_ae ?_
    filter_upwards [hsq] with ξ hξ
    have hprod : w₁ ξ * w₂ ξ ≤ w₁ ξ ^ 2 + w₂ ξ ^ 2 := by
      nlinarith [sq_nonneg (w₁ ξ - w₂ ξ), sq_nonneg (w₁ ξ), sq_nonneg (w₂ ξ)]
    have hsq_sum : wMid ξ ^ 2 ≤ w₁ ξ ^ 2 + w₂ ξ ^ 2 := hξ.trans hprod
    calc ENNReal.ofReal (wMid ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (w₁ ξ ^ 2 + w₂ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) := by gcongr
      _ = (ENNReal.ofReal (w₁ ξ ^ 2) + ENNReal.ofReal (w₂ ξ ^ 2)) * ‖f ξ‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      _ = ENNReal.ofReal (w₁ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal (w₂ ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) := add_mul _ _ _
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (hle.trans_lt (ENNReal.add_lt_top.2 ⟨hI₁, hI₂⟩)).ne

/-- General geometric-mean weighted `L²` Cauchy-Schwarz interpolation: if `wMid² ≤ w₁ * w₂` a.e.
for measurable weights, then `‖f‖_{L²(wMid)}² ≤ ‖f‖_{L²(w₁)} * ‖f‖_{L²(w₂)}`. -/
theorem norm_sq_le_mul_of_sq_le_mul {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    {w₁ w₂ wMid : E → ℝ} (hw₁ : AEMeasurable w₁ volume) (hw₂ : AEMeasurable w₂ volume)
    (hwMid : AEMeasurable wMid volume) (hsq : ∀ᵐ ξ ∂volume, wMid ξ ^ 2 ≤ w₁ ξ * w₂ ξ) {f : E → F}
    (hf_vol : AEStronglyMeasurable f volume)
    (hf₁ : MemLp f 2 (fourierWeightMeasure E w₁))
    (hf₂ : MemLp f 2 (fourierWeightMeasure E w₂)) :
    ‖(memLp_fourierWeightMeasure_of_sq_le_mul hw₁ hw₂ hwMid hsq hf_vol hf₁ hf₂).toLp f‖ ^ 2 ≤
      ‖hf₁.toLp f‖ * ‖hf₂.toLp f‖ := by
  have hf_mid := memLp_fourierWeightMeasure_of_sq_le_mul hw₁ hw₂ hwMid hsq hf_vol hf₁ hf₂
  obtain ⟨hu_mem, hu_norm⟩ := norm_abs_mul_weight_eq_weighted_norm hw₁ hf_vol hf₁
  obtain ⟨hv_mem, hv_norm⟩ := norm_abs_mul_weight_eq_weighted_norm hw₂ hf_vol hf₂
  obtain ⟨hm_mem, hm_norm⟩ := norm_abs_mul_weight_eq_weighted_norm hwMid hf_vol hf_mid
  have hsq_norm : ‖hf_mid.toLp f‖ ^ 2 = ∫ ξ : E, (|wMid ξ| * ‖f ξ‖) ^ 2 := by
    rw [← hm_norm, ← Real.rpow_two,
      ← Real.rpow_mul (integral_nonneg fun ξ ↦
        Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) _)]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun ξ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (Eventually.of_forall fun ξ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
    hu_mem hv_mem
  have hm_mem2 : MemLp (fun ξ : E ↦ |wMid ξ| * ‖f ξ‖) 2 volume := by
    rwa [ENNReal.ofReal_ofNat] at hm_mem
  have hu_mem2 : MemLp (fun ξ : E ↦ |w₁ ξ| * ‖f ξ‖) 2 volume := by
    rwa [ENNReal.ofReal_ofNat] at hu_mem
  have hv_mem2 : MemLp (fun ξ : E ↦ |w₂ ξ| * ‖f ξ‖) 2 volume := by
    rwa [ENNReal.ofReal_ofNat] at hv_mem
  have hm_sq_int : Integrable (fun ξ : E ↦ (|wMid ξ| * ‖f ξ‖) ^ 2) volume :=
    hm_mem2.integrable_sq
  have hprod_int : Integrable (fun ξ : E ↦ (|w₁ ξ| * ‖f ξ‖) * (|w₂ ξ| * ‖f ξ‖)) volume :=
    hu_mem2.integrable_mul hv_mem2
  have hmono : (∫ ξ : E, (|wMid ξ| * ‖f ξ‖) ^ 2) ≤
      ∫ ξ : E, (|w₁ ξ| * ‖f ξ‖) * (|w₂ ξ| * ‖f ξ‖) := by
    refine integral_mono_ae hm_sq_int hprod_int ?_
    filter_upwards [hsq] with ξ hξ
    have habs : w₁ ξ * w₂ ξ ≤ |w₁ ξ| * |w₂ ξ| := by
      rw [← abs_mul]; exact le_abs_self _
    calc (|wMid ξ| * ‖f ξ‖) ^ 2 = wMid ξ ^ 2 * ‖f ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (|w₁ ξ| * |w₂ ξ|) * ‖f ξ‖ ^ 2 := by gcongr; exact hξ.trans habs
      _ = (|w₁ ξ| * ‖f ξ‖) * (|w₂ ξ| * ‖f ξ‖) := by ring
  rw [hsq_norm, ← hu_norm, ← hv_norm]
  exact hmono.trans hcs

/-- Weighted `L²` membership for `halfOrderBeppoLeviWeight s` derived automatically from
`angBesselWeight s` and `beppoLeviWeight s`. -/
theorem memLp_halfOrderBeppoLeviWeight_of_memLp {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] (s : ℝ) {f : E → F}
    (hf_ang : MemLp f 2 (fourierWeightMeasure E (angBesselWeight s)))
    (hf_bl : MemLp f 2 (fourierWeightMeasure E (beppoLeviWeight s))) :
    MemLp f 2 (fourierWeightMeasure E (halfOrderBeppoLeviWeight s)) := by
  have hw_ang := (continuous_angBesselWeight (E := E) s).aemeasurable (μ := volume)
  have hw_bl := (continuous_beppoLeviWeight (E := E) s).aemeasurable (μ := volume)
  have hw_half := (continuous_halfOrderBeppoLeviWeight (E := E) s).aemeasurable (μ := volume)
  have hac : (volume : Measure E) ≪ fourierWeightMeasure E (angBesselWeight s) :=
    volume_ac_fourierWeightMeasure_of_ae_ne_zero hw_ang
      (.of_forall fun ξ ↦ (angBesselWeight_pos s ξ).ne')
  have hf_vol : AEStronglyMeasurable f volume := hf_ang.aestronglyMeasurable.mono_ac hac
  exact memLp_fourierWeightMeasure_of_sq_le_mul hw_ang hw_bl hw_half
    (.of_forall fun ξ ↦
      (halfOrderBeppoLeviWeight_sq_eq_angBesselWeight_mul_beppoLeviWeight s ξ).le)
    hf_vol hf_ang hf_bl

/-- Weighted `L²` Cauchy-Schwarz interpolation for `halfOrderBeppoLeviWeight s` between
`angBesselWeight s` and `beppoLeviWeight s`, requiring no redundant `MemLp` hypothesis on
`halfOrderBeppoLeviWeight s`. -/
theorem norm_halfOrderBeppoLevi_sq_le_ang_mul_beppoLevi {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] (s : ℝ) {f : E → F}
    (hf_ang : MemLp f 2 (fourierWeightMeasure E (angBesselWeight s)))
    (hf_bl : MemLp f 2 (fourierWeightMeasure E (beppoLeviWeight s))) :
    ‖(memLp_halfOrderBeppoLeviWeight_of_memLp s hf_ang hf_bl).toLp f‖ ^ 2 ≤
      ‖hf_ang.toLp f‖ * ‖hf_bl.toLp f‖ := by
  have hw_ang := (continuous_angBesselWeight (E := E) s).aemeasurable (μ := volume)
  have hw_bl := (continuous_beppoLeviWeight (E := E) s).aemeasurable (μ := volume)
  have hw_half := (continuous_halfOrderBeppoLeviWeight (E := E) s).aemeasurable (μ := volume)
  have hac : (volume : Measure E) ≪ fourierWeightMeasure E (angBesselWeight s) :=
    volume_ac_fourierWeightMeasure_of_ae_ne_zero hw_ang
      (.of_forall fun ξ ↦ (angBesselWeight_pos s ξ).ne')
  have hf_vol : AEStronglyMeasurable f volume := hf_ang.aestronglyMeasurable.mono_ac hac
  exact norm_sq_le_mul_of_sq_le_mul hw_ang hw_bl hw_half
    (.of_forall fun ξ ↦
      (halfOrderBeppoLeviWeight_sq_eq_angBesselWeight_mul_beppoLeviWeight s ξ).le)
    hf_vol hf_ang hf_bl

end GeometricMeanInterpolation

section SchwartzWeighted

/-- Polynomial growth bound for `angBesselWeight s`. -/
theorem angBesselWeight_le_poly {E : Type*} [NormedAddCommGroup E] (s : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ ξ : E, |angBesselWeight s ξ| ≤ C * (1 + ‖ξ‖) ^ k := by
  by_cases hs : s ≤ 0
  · refine ⟨1, 0, zero_le_one, fun ξ ↦ ?_⟩
    rw [abs_of_nonneg (angBesselWeight_nonneg s ξ), pow_zero, mul_one, angBesselWeight_def]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (2 * Real.pi * ‖ξ‖)])
      (by linarith)
  · push Not at hs
    refine ⟨(2 * Real.pi) ^ s, Nat.ceil s, by positivity, fun ξ ↦ ?_⟩
    rw [abs_of_nonneg (angBesselWeight_nonneg s ξ), angBesselWeight_def]
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h1 : 1 + (2 * Real.pi * ‖ξ‖) ^ 2 ≤ ((2 * Real.pi) * (1 + ‖ξ‖)) ^ 2 := by
      have hsq : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ h2pi
      rw [mul_pow, mul_pow]
      nlinarith [norm_nonneg ξ]
    have h2 : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) ≤ (2 * Real.pi * (1 + ‖ξ‖)) ^ s := by
      have hle := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ s / 2)
      rwa [← Real.rpow_natCast (2 * Real.pi * (1 + ‖ξ‖)) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (s / 2) = s by ring] at hle
    have hceil : (1 + ‖ξ‖) ^ s ≤ (1 + ‖ξ‖) ^ (Nat.ceil s : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (Nat.le_ceil s)
    calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)
        ≤ (2 * Real.pi * (1 + ‖ξ‖)) ^ s := h2
      _ = (2 * Real.pi) ^ s * (1 + ‖ξ‖) ^ s := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 * Real.pi) ^ s * (1 + ‖ξ‖) ^ (Nat.ceil s : ℝ) := by gcongr
      _ = (2 * Real.pi) ^ s * (1 + ‖ξ‖) ^ Nat.ceil s := by rw [Real.rpow_natCast]

/-- Polynomial growth bound for `beppoLeviWeight s`. -/
theorem beppoLeviWeight_le_poly {E : Type*} [NormedAddCommGroup E] (s : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ ξ : E, |beppoLeviWeight s ξ| ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC, h⟩ := angBesselWeight_le_poly (E := E) s
  refine ⟨C * (2 * Real.pi), k + 1, by positivity, fun ξ ↦ ?_⟩
  rw [abs_of_nonneg (beppoLeviWeight_nonneg s ξ), beppoLeviWeight_def]
  have h1 : |angBesselWeight s ξ| ≤ C * (1 + ‖ξ‖) ^ k := h ξ
  rw [abs_of_nonneg (angBesselWeight_nonneg s ξ), angBesselWeight_def] at h1
  have h2 : 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * (1 + ‖ξ‖) := by gcongr; linarith
  calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (2 * Real.pi * ‖ξ‖)
      ≤ (C * (1 + ‖ξ‖) ^ k) * (2 * Real.pi * (1 + ‖ξ‖)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = C * (2 * Real.pi) * (1 + ‖ξ‖) ^ (k + 1) := by rw [pow_succ]; ring

/-- Polynomial growth bound for `halfOrderBeppoLeviWeight s`. -/
theorem halfOrderBeppoLeviWeight_le_poly {E : Type*} [NormedAddCommGroup E] (s : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ ξ : E, |halfOrderBeppoLeviWeight s ξ| ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC, h⟩ := angBesselWeight_le_poly (E := E) s
  refine ⟨C * (1 + 2 * Real.pi), k + 1, by positivity, fun ξ ↦ ?_⟩
  rw [abs_of_nonneg (halfOrderBeppoLeviWeight_nonneg s ξ), halfOrderBeppoLeviWeight_def]
  have h1 : |angBesselWeight s ξ| ≤ C * (1 + ‖ξ‖) ^ k := h ξ
  rw [abs_of_nonneg (angBesselWeight_nonneg s ξ), angBesselWeight_def] at h1
  have hsq : Real.sqrt (2 * Real.pi * ‖ξ‖) ≤ 1 + 2 * Real.pi * ‖ξ‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.pi_pos, norm_nonneg ξ]
  have h2 : Real.sqrt (2 * Real.pi * ‖ξ‖) ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) := by
    calc Real.sqrt (2 * Real.pi * ‖ξ‖) ≤ 1 + 2 * Real.pi * ‖ξ‖ := hsq
      _ ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) := by nlinarith [Real.pi_pos, norm_nonneg ξ]
  calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * Real.sqrt (2 * Real.pi * ‖ξ‖)
      ≤ (C * (1 + ‖ξ‖) ^ k) * ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = C * (1 + 2 * Real.pi) * (1 + ‖ξ‖) ^ (k + 1) := by rw [pow_succ]; ring

/-- Any Schwartz function `φ : 𝓢(E, F)` has Fourier transform `𝓕 φ` in
`WeightedFourierSpace E F w` whenever `w` is a.e. strongly measurable with polynomial growth. -/
theorem schwartz_memLp_fourierWeight {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {w : E → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ ξ : E, |w ξ| ≤ C * (1 + ‖ξ‖) ^ k) (φ : 𝓢(E, F)) :
    MemLp (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E w) := by
  obtain ⟨C, k, hbound⟩ := hpoly
  have hC : 0 ≤ |C| := abs_nonneg C
  have hmeas_w : AEStronglyMeasurable (⇑(𝓕 φ : 𝓢(E, F))) (fourierWeightMeasure E w) :=
    (𝓕 φ : 𝓢(E, F)).continuous.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmem_ref : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ ξ)
      2 volume :=
    SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (k : ℝ) φ 2
  have hle : eLpNorm (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E w) ≤
      ENNReal.ofReal (|C| * 2 ^ ((k : ℝ) / 2)) *
        eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ ξ) 2 volume := by
    rw [eLpNorm_weighted_eq_lintegral hw.aemeasurable hmeas_w,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem_ref.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    have hscale : ENNReal.ofReal (|C| * 2 ^ ((k : ℝ) / 2)) *
          (∫⁻ ξ : E, ENNReal.ofReal ((1 : ℝ) ^ 2) *
            ‖(((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
            (1 / 2 : ℝ) =
        (∫⁻ ξ : E, ENNReal.ofReal ((|C| * 2 ^ ((k : ℝ) / 2)) ^ 2 * (1 : ℝ) ^ 2) *
          ‖(((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) :=
      eLpNorm_scale_weighted (w := fun _ : E ↦ (1 : ℝ)) (C := |C| * 2 ^ ((k : ℝ) / 2))
        (by positivity) (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ ξ)
    simp only [one_pow, ENNReal.ofReal_one, one_mul, mul_one, one_div] at hscale
    rw [hscale]
    gcongr 1
    refine lintegral_mono fun ξ ↦ ?_
    have hnorm_r :
        ‖(((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← mul_assoc, hnorm_r,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h1 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ξ‖)]
    have h2 : (1 + ‖ξ‖) ^ k ≤ 2 ^ ((k : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
      rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = k by ring, Real.rpow_natCast,
        Real.mul_rpow (by positivity) (by positivity)] at hpow
      exact hpow
    have h3 : |w ξ| ≤ |C| * 2 ^ ((k : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      calc |w ξ| ≤ C * (1 + ‖ξ‖) ^ k := hbound ξ
        _ ≤ |C| * (1 + ‖ξ‖) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (2 ^ ((k : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) := by gcongr
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
    simpa [mul_pow, sq_abs] using hsq
  rw [MemLp]
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_ref.eLpNorm_lt_top)

/-- Embed a Schwartz function `φ : 𝓢(E, F)` into `WeightedFourierSpace E F w` via `𝓕 φ`. -/
@[expose] def schwartzToWeightedFourier {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {w : E → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ ξ : E, |w ξ| ≤ C * (1 + ‖ξ‖) ^ k) (φ : 𝓢(E, F)) :
    WeightedFourierSpace E F w :=
  (schwartz_memLp_fourierWeight hw hpoly φ).toLp (⇑(𝓕 φ : 𝓢(E, F)))

/-- Identification of `schwartzToWeightedFourier` with `MemLp.toLp`. -/
theorem schwartzToWeightedFourier_eq_toLp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {w : E → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ ξ : E, |w ξ| ≤ C * (1 + ‖ξ‖) ^ k) (φ : 𝓢(E, F)) :
    schwartzToWeightedFourier hw hpoly φ =
      (schwartz_memLp_fourierWeight hw hpoly φ).toLp (⇑(𝓕 φ : 𝓢(E, F))) := rfl

/-- Pointwise `fourierWeightMeasure E w`-a.e. equality for `schwartzToWeightedFourier`. -/
theorem coeFn_schwartzToWeightedFourier {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {w : E → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ ξ : E, |w ξ| ≤ C * (1 + ‖ξ‖) ^ k) (φ : 𝓢(E, F)) :
    (schwartzToWeightedFourier hw hpoly φ : E → F) =ᵐ[fourierWeightMeasure E w]
      ⇑(𝓕 φ : 𝓢(E, F)) :=
  (schwartz_memLp_fourierWeight hw hpoly φ).coeFn_toLp

/-- Schwartz Fourier transforms lie in `L²` for `angBesselWeight s`. -/
theorem schwartz_memLp_angBesselWeight {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : ℝ) (φ : 𝓢(E, F)) :
    MemLp (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E (angBesselWeight s)) := by
  obtain ⟨C, k, _, h⟩ := angBesselWeight_le_poly (E := E) s
  exact schwartz_memLp_fourierWeight
    (continuous_angBesselWeight (E := E) s).aestronglyMeasurable ⟨C, k, h⟩ φ

/-- Schwartz Fourier transforms lie in `L²` for `beppoLeviWeight s`. -/
theorem schwartz_memLp_beppoLeviWeight {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : ℝ) (φ : 𝓢(E, F)) :
    MemLp (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E (beppoLeviWeight s)) := by
  obtain ⟨C, k, _, h⟩ := beppoLeviWeight_le_poly (E := E) s
  exact schwartz_memLp_fourierWeight
    (continuous_beppoLeviWeight (E := E) s).aestronglyMeasurable ⟨C, k, h⟩ φ

/-- Schwartz Fourier transforms lie in `L²` for `halfOrderBeppoLeviWeight s`. -/
theorem schwartz_memLp_halfOrderBeppoLeviWeight {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : ℝ) (φ : 𝓢(E, F)) :
    MemLp (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E (halfOrderBeppoLeviWeight s)) := by
  obtain ⟨C, k, _, h⟩ := halfOrderBeppoLeviWeight_le_poly (E := E) s
  exact schwartz_memLp_fourierWeight
    (continuous_halfOrderBeppoLeviWeight (E := E) s).aestronglyMeasurable ⟨C, k, h⟩ φ

/-- Universal Gaussian witness in `RealWeightedFourierSpace`: the inverse Fourier transform `g`
of `ξ ↦ exp(-π‖ξ‖²)` lies in `RealWeightedFourierSpace E w` with strictly positive norm for
every a.e. strongly measurable, polynomially bounded, a.e. nonzero weight `w`. -/
theorem exists_gaussian_mem_realWeightedFourierSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ g : 𝓢(E, ℂ),
      (∀ ξ : E, (𝓕 g : 𝓢(E, ℂ)) ξ = Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2)) ∧
      ∀ {w : E → ℝ} (hw : AEStronglyMeasurable w volume)
        (hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ ξ : E, |w ξ| ≤ C * (1 + ‖ξ‖) ^ k),
        (∀ᵐ ξ ∂volume, w ξ ≠ 0) →
        schwartzToWeightedFourier hw hpoly g ∈ RealWeightedFourierSpace E w hw.aemeasurable ∧
          0 < ‖schwartzToWeightedFourier hw hpoly g‖ := by
  let G : 𝓢(E, ℂ) :=
    SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  let g : 𝓢(E, ℂ) := 𝓕⁻ G
  have hFg : 𝓕 g = G := FourierTransform.fourier_fourierInv_eq G
  refine ⟨g, fun ξ ↦ ?_, fun {w} hw hpoly hne ↦ ?_⟩
  · rw [hFg, SchwartzMap.gaussian_apply]
  · set u := schwartzToWeightedFourier hw hpoly g
    have hmem : u ∈ RealWeightedFourierSpace E w hw.aemeasurable := by
      rw [mem_realWeightedFourierSpace_iff]
      have hcoe := ae_of_ae_fourierWeightMeasure hw.aemeasurable
        (coeFn_schwartzToWeightedFourier hw hpoly g)
      have hcoe_prop :
          (fun ξ : E ↦ (w ξ ≠ 0 → (u : E → ℂ) ξ = ⇑(𝓕 g : 𝓢(E, ℂ)) ξ)) =ᵐ[volume]
            fun _ ↦ True := by
        filter_upwards [hcoe] with ξ hξ
        exact eq_true hξ
      have hcoe_neg :
          ∀ᵐ ξ : E ∂volume, w (-ξ) ≠ 0 → (u : E → ℂ) (-ξ) = ⇑(𝓕 g : 𝓢(E, ℂ)) (-ξ) := by
        filter_upwards [ae_comp_neg_vol hcoe_prop] with ξ hξ
        exact of_eq_true hξ
      filter_upwards [hcoe, hcoe_neg] with ξ h₁ h₂ hw₁ hw₂
      rw [h₁ hw₁, h₂ hw₂, hFg, SchwartzMap.gaussian_apply, SchwartzMap.gaussian_apply, norm_neg]
      have hreal : -(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
    refine ⟨hmem, norm_pos_iff.2 fun h0 ↦ ?_⟩
    have h_ae_w : (u : E → ℂ) =ᵐ[fourierWeightMeasure E w] 0 := h0 ▸ Lp.coeFn_zero ℂ 2 _
    have h_ae_vol : ⇑(𝓕 g : 𝓢(E, ℂ)) =ᵐ[volume] 0 :=
      (volume_ac_fourierWeightMeasure_of_ae_ne_zero hw.aemeasurable hne)
        ((coeFn_schwartzToWeightedFourier hw hpoly g).symm.trans h_ae_w)
    have h0_eq :=
      congrFun (((𝓕 g : 𝓢(E, ℂ)).continuous.ae_eq_iff_eq volume continuous_zero).1 h_ae_vol) 0
    have hval : (𝓕 g : 𝓢(E, ℂ)) 0 = 1 := by rw [hFg, SchwartzMap.gaussian_apply]; simp
    exact one_ne_zero (hval.symm.trans h0_eq)

/-- Single-weight non-vacuity corollary in `RealWeightedFourierSpace`. -/
theorem exists_schwartz_mem_realWeightedFourierSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume)
    (hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ ξ : E, |w ξ| ≤ C * (1 + ‖ξ‖) ^ k)
    (hne : ∀ᵐ ξ ∂volume, w ξ ≠ 0) :
    ∃ g : 𝓢(E, ℂ),
      schwartzToWeightedFourier hw hpoly g ∈ RealWeightedFourierSpace E w hw.aemeasurable ∧
        0 < ‖schwartzToWeightedFourier hw hpoly g‖ := by
  obtain ⟨g, _, hg⟩ := exists_gaussian_mem_realWeightedFourierSpace (E := E)
  exact ⟨g, hg hw hpoly hne⟩

example :
    ∃ g : 𝓢(ℝ, ℂ),
      (∃ hw : AEStronglyMeasurable (beppoLeviWeight (E := ℝ) 1) volume,
        ∃ hpoly,
          schwartzToWeightedFourier hw hpoly g ∈
            RealWeightedFourierSpace ℝ (beppoLeviWeight 1) hw.aemeasurable ∧
            0 < ‖schwartzToWeightedFourier hw hpoly g‖) ∧
      (∃ hw : AEStronglyMeasurable (halfOrderBeppoLeviWeight (E := ℝ) 1) volume,
        ∃ hpoly,
          schwartzToWeightedFourier hw hpoly g ∈
            RealWeightedFourierSpace ℝ (halfOrderBeppoLeviWeight 1) hw.aemeasurable ∧
            0 < ‖schwartzToWeightedFourier hw hpoly g‖) := by
  obtain ⟨g, _, hg⟩ := exists_gaussian_mem_realWeightedFourierSpace (E := ℝ)
  have hw₁ : AEStronglyMeasurable (beppoLeviWeight (E := ℝ) 1) volume :=
    (continuous_beppoLeviWeight (E := ℝ) 1).aestronglyMeasurable
  have hw₂ : AEStronglyMeasurable (halfOrderBeppoLeviWeight (E := ℝ) 1) volume :=
    (continuous_halfOrderBeppoLeviWeight (E := ℝ) 1).aestronglyMeasurable
  obtain ⟨C₁, k₁, _, hpoly₁⟩ := beppoLeviWeight_le_poly (E := ℝ) 1
  obtain ⟨C₂, k₂, _, hpoly₂⟩ := halfOrderBeppoLeviWeight_le_poly (E := ℝ) 1
  have hne₁ : ∀ᵐ ξ : ℝ ∂volume, beppoLeviWeight 1 ξ ≠ 0 :=
    beppoLeviWeight_ae_ne_zero (E := ℝ) (by simp) 1
  have hne₂ : ∀ᵐ ξ : ℝ ∂volume, halfOrderBeppoLeviWeight 1 ξ ≠ 0 :=
    halfOrderBeppoLeviWeight_ae_ne_zero (E := ℝ) (by simp) 1
  exact ⟨g, ⟨hw₁, ⟨C₁, k₁, hpoly₁⟩, hg hw₁ ⟨C₁, k₁, hpoly₁⟩ hne₁⟩,
    ⟨hw₂, ⟨C₂, k₂, hpoly₂⟩, hg hw₂ ⟨C₂, k₂, hpoly₂⟩ hne₂⟩⟩

end SchwartzWeighted

end PaperLib.Analysis.Sobolev
