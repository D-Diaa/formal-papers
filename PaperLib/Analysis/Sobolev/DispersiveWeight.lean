/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BeppoLeviWeight

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dispersive-Regularized Weights and Low-Frequency Hyperbolic Tangent Bounds

Building on `PaperLib.Analysis.Sobolev.BeppoLeviWeight`, this module defines the
dispersive-regularized Beppo-Levi weight `regularizedBeppoLeviWeight` and the singular-perturbation
dispersive Sobolev weight `dispersiveSobolevWeight`, establishes their pointwise properties,
comparisons with `beppoLeviWeight`, `halfOrderBeppoLeviWeight`, and `BeppoLevi.angBesselWeight`,
polynomial growth bounds, and Schwartz-space weighted `L²` membership, and develops low-frequency
bounded dispersion multiplier envelopes `BoundedLowFreqMultiplier` together with sharp hyperbolic
tangent estimates.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.Sobolev.regularizedBeppoLeviWeight`: the dispersive-regularized Beppo-Levi
  weight `(1 + (2π‖ξ‖)^2)^{s/2} (2π‖ξ‖) / √(1 + √μ · 2π‖ξ‖)`.
* `PaperLib.Analysis.Sobolev.dispersiveSobolevWeight`: the singular-perturbation Sobolev weight
  `√((1 + (2π‖ξ‖)^2)^s (1 + β (2π‖ξ‖)^2))`.
* `PaperLib.Analysis.Sobolev.BoundedLowFreqMultiplier`: low-frequency bounded multiplier envelope
  `c₁ r / (1 + r) ≤ M r ≤ c₂ min 1 r` on `[0, ∞)`.

## Main results

* `regularizedBeppoLeviWeight_le_beppoLeviWeight`,
  `regularizedBeppoLeviWeight_le_mul_halfOrderBeppoLeviWeight`,
  `regularizedBeppoLeviWeight_le_mul_beppoLeviWeight_sub_half`,
  `dispersiveSobolevWeight_sq_eq_angBesselWeight_sq_add_mul_beppoLeviWeight_sq`:
  pointwise dispersive comparisons and squared decomposition.
* `PaperLib.Analysis.Sobolev.regularizedBeppoLeviWeight_le_poly`,
  `PaperLib.Analysis.Sobolev.dispersiveSobolevWeight_le_poly`,
  `PaperLib.Analysis.Sobolev.schwartz_memLp_regularizedBeppoLeviWeight`,
  `PaperLib.Analysis.Sobolev.schwartz_memLp_dispersiveSobolevWeight`: polynomial growth and
  Schwartz-space weighted `L²` membership.
* `PaperLib.Analysis.Sobolev.tanh_le_one`, `PaperLib.Analysis.Sobolev.tanh_le_self`,
  `PaperLib.Analysis.Sobolev.div_one_add_le_two_mul_tanh`,
  `PaperLib.Analysis.Sobolev.sub_tanh_le_cube_div_three`,
  `PaperLib.Analysis.Sobolev.one_sub_tanh_div_le_sq`,
  `PaperLib.Analysis.Sobolev.boundedLowFreqMultiplier_tanh`,
  `PaperLib.Analysis.Sobolev.boundedLowFreqMultiplier_tanh_scale`: hyperbolic tangent bounds and
  low-frequency dispersion multiplier envelopes.

## References

* Jacques Deny and Jacques-Louis Lions, *Les espaces du type de Beppo Levi*,
  Ann. Inst. Fourier 5 (1954), 305-370, DOI `10.5802/aif.55`.
* Gustavo Ponce, *On the global well-posedness of the Benjamin-Ono equation*,
  Differential and Integral Equations 4 (1991), 527-542, DOI `10.57262/die/1372700427`.
* Anne de Bouard and Jean-Claude Saut, *Solitary waves of generalized Kadomtsev-Petviashvili
  equations*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 14 (1997), 211-236,
  DOI `10.1016/s0294-1449(97)80145-x`.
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

section DispersiveWeights

variable {E : Type*} [NormedAddCommGroup E]

/-- The dispersive-regularized Beppo-Levi weight
`(1 + (2π‖ξ‖)^2)^{s/2} (2π‖ξ‖) / √(1 + √μ · 2π‖ξ‖)`. -/
@[expose] def regularizedBeppoLeviWeight (μ s : ℝ) (ξ : E) : ℝ :=
  (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (2 * Real.pi * ‖ξ‖) /
    Real.sqrt (1 + Real.sqrt μ * (2 * Real.pi * ‖ξ‖))

/-- Defining formula for `regularizedBeppoLeviWeight`. -/
theorem regularizedBeppoLeviWeight_def (μ s : ℝ) (ξ : E) :
    regularizedBeppoLeviWeight μ s ξ =
      (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (2 * Real.pi * ‖ξ‖) /
        Real.sqrt (1 + Real.sqrt μ * (2 * Real.pi * ‖ξ‖)) := rfl

/-- The singular-perturbation dispersive Sobolev weight
`√((1 + (2π‖ξ‖)^2)^s (1 + β (2π‖ξ‖)^2))`. -/
@[expose] def dispersiveSobolevWeight (β s : ℝ) (ξ : E) : ℝ :=
  Real.sqrt ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s * (1 + β * (2 * Real.pi * ‖ξ‖) ^ 2))

/-- Defining formula for `dispersiveSobolevWeight`. -/
theorem dispersiveSobolevWeight_def (β s : ℝ) (ξ : E) :
    dispersiveSobolevWeight β s ξ =
      Real.sqrt ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s *
        (1 + β * (2 * Real.pi * ‖ξ‖) ^ 2)) := rfl

/-- Nonnegativity of `regularizedBeppoLeviWeight`. -/
theorem regularizedBeppoLeviWeight_nonneg (μ s : ℝ) (ξ : E) :
    0 ≤ regularizedBeppoLeviWeight μ s ξ := by
  rw [regularizedBeppoLeviWeight_def]; positivity

/-- Nonnegativity of `dispersiveSobolevWeight`. -/
theorem dispersiveSobolevWeight_nonneg (β s : ℝ) (ξ : E) :
    0 ≤ dispersiveSobolevWeight β s ξ :=
  Real.sqrt_nonneg _

/-- Strict positivity of `dispersiveSobolevWeight β s` for `0 ≤ β`. -/
theorem dispersiveSobolevWeight_pos {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (ξ : E) :
    0 < dispersiveSobolevWeight β s ξ := by
  rw [dispersiveSobolevWeight_def]
  exact Real.sqrt_pos.2 (mul_pos (by positivity) (by positivity))

/-- Evenness of `regularizedBeppoLeviWeight` in `ξ`. -/
@[simp] theorem regularizedBeppoLeviWeight_neg (μ s : ℝ) (ξ : E) :
    regularizedBeppoLeviWeight μ s (-ξ) = regularizedBeppoLeviWeight μ s ξ := by
  simp [regularizedBeppoLeviWeight_def]

/-- Evenness of `dispersiveSobolevWeight` in `ξ`. -/
@[simp] theorem dispersiveSobolevWeight_neg (β s : ℝ) (ξ : E) :
    dispersiveSobolevWeight β s (-ξ) = dispersiveSobolevWeight β s ξ := by
  simp [dispersiveSobolevWeight_def]

/-- Continuity of `regularizedBeppoLeviWeight μ s`. -/
theorem continuous_regularizedBeppoLeviWeight (μ s : ℝ) :
    Continuous (regularizedBeppoLeviWeight (E := E) μ s) := by
  rw [show regularizedBeppoLeviWeight (E := E) μ s = fun ξ ↦
      beppoLeviWeight s ξ / Real.sqrt (1 + Real.sqrt μ * (2 * Real.pi * ‖ξ‖)) from
    funext fun ξ ↦ by rw [regularizedBeppoLeviWeight_def, beppoLeviWeight_def]]
  refine (continuous_beppoLeviWeight (E := E) s).div
    ((by fun_prop : Continuous fun ξ : E ↦ 1 + Real.sqrt μ * (2 * Real.pi * ‖ξ‖)).sqrt)
    fun ξ ↦ ?_
  have h1 : (1 : ℝ) ≤ 1 + Real.sqrt μ * (2 * Real.pi * ‖ξ‖) := by
    linarith [mul_nonneg (Real.sqrt_nonneg μ) (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ‖ξ‖)]
  exact (Real.sqrt_pos.2 (by linarith)).ne'

/-- Continuity of `dispersiveSobolevWeight β s`. -/
theorem continuous_dispersiveSobolevWeight (β s : ℝ) :
    Continuous (dispersiveSobolevWeight (E := E) β s) := by
  change Continuous fun ξ : E ↦
    Real.sqrt ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s * (1 + β * (2 * Real.pi * ‖ξ‖) ^ 2))
  exact (((by fun_prop : Continuous fun ξ : E ↦ 1 + (2 * Real.pi * ‖ξ‖) ^ 2).rpow_const fun _ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + _).ne').mul (by fun_prop)).sqrt

/-- Pointwise domination `regularizedBeppoLeviWeight μ s ξ ≤ beppoLeviWeight s ξ`. -/
theorem regularizedBeppoLeviWeight_le_beppoLeviWeight (μ s : ℝ) (ξ : E) :
    regularizedBeppoLeviWeight μ s ξ ≤ beppoLeviWeight s ξ := by
  rw [regularizedBeppoLeviWeight_def, ← beppoLeviWeight_def]
  have hnn : 0 ≤ Real.sqrt μ * (2 * Real.pi * ‖ξ‖) := by positivity
  have h1 : 1 ≤ Real.sqrt (1 + Real.sqrt μ * (2 * Real.pi * ‖ξ‖)) :=
    Real.one_le_sqrt.2 (by linarith)
  exact div_le_self (beppoLeviWeight_nonneg s ξ) h1

/-- For `0 < μ`,
`regularizedBeppoLeviWeight μ s ξ ≤ μ ^ (-(1/4 : ℝ)) * halfOrderBeppoLeviWeight s ξ`. -/
theorem regularizedBeppoLeviWeight_le_mul_halfOrderBeppoLeviWeight {μ : ℝ} (hμ : 0 < μ) (s : ℝ)
    (ξ : E) :
    regularizedBeppoLeviWeight μ s ξ ≤ μ ^ (-(1 / 4 : ℝ)) * halfOrderBeppoLeviWeight s ξ := by
  rw [regularizedBeppoLeviWeight_def, halfOrderBeppoLeviWeight_def]
  set r : ℝ := 2 * Real.pi * ‖ξ‖
  have hr : 0 ≤ r := by positivity
  rcases hr.eq_or_lt with hr0 | hr_pos
  · simp [← hr0]
  · have hden_pos : 0 < Real.sqrt (Real.sqrt μ * r) :=
      Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hμ) hr_pos)
    have hle_den : Real.sqrt (Real.sqrt μ * r) ≤ Real.sqrt (1 + Real.sqrt μ * r) :=
      Real.sqrt_le_sqrt (by linarith)
    have h1 : r / Real.sqrt (1 + Real.sqrt μ * r) ≤ r / Real.sqrt (Real.sqrt μ * r) :=
      div_le_div_of_nonneg_left hr_pos.le hden_pos hle_den
    have h2 : r / Real.sqrt (Real.sqrt μ * r) = μ ^ (-(1 / 4 : ℝ)) * Real.sqrt r := by
      have hsqrt_mu : Real.sqrt (Real.sqrt μ) = μ ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le]; norm_num
      rw [Real.sqrt_mul (Real.sqrt_nonneg μ), hsqrt_mu, Real.rpow_neg hμ.le, ← div_eq_inv_mul,
        div_eq_div_iff (by positivity) (by positivity)]
      calc r * μ ^ (1 / 4 : ℝ) = Real.sqrt r * Real.sqrt r * μ ^ (1 / 4 : ℝ) := by
            rw [Real.mul_self_sqrt hr]
        _ = Real.sqrt r * (μ ^ (1 / 4 : ℝ) * Real.sqrt r) := by ring
    calc (1 + r ^ 2) ^ (s / 2) * r / Real.sqrt (1 + Real.sqrt μ * r)
        = (1 + r ^ 2) ^ (s / 2) * (r / Real.sqrt (1 + Real.sqrt μ * r)) := by ring
      _ ≤ (1 + r ^ 2) ^ (s / 2) * (μ ^ (-(1 / 4 : ℝ)) * Real.sqrt r) := by
          gcongr; exact h1.trans_eq h2
      _ = μ ^ (-(1 / 4 : ℝ)) * ((1 + r ^ 2) ^ (s / 2) * Real.sqrt r) := by ring

/-- For `0 < μ ≤ 1`,
`regularizedBeppoLeviWeight μ s ξ ≤ μ ^ (-(1/4 : ℝ)) * beppoLeviWeight (s - 1/2) ξ`. -/
theorem regularizedBeppoLeviWeight_le_mul_beppoLeviWeight_sub_half {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (s : ℝ) (ξ : E) :
    regularizedBeppoLeviWeight μ s ξ ≤ μ ^ (-(1 / 4 : ℝ)) * beppoLeviWeight (s - 1 / 2) ξ := by
  rw [regularizedBeppoLeviWeight_def, beppoLeviWeight_def]
  set r : ℝ := 2 * Real.pi * ‖ξ‖
  have hr : 0 ≤ r := by positivity
  have ha0 : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  have hsq : (Real.sqrt μ * Real.sqrt (1 + r ^ 2)) ^ 2 ≤ (1 + Real.sqrt μ * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ0.le, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt μ * r), Real.sq_sqrt hμ0.le]
  have hcmp : Real.sqrt μ * (1 + r ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + Real.sqrt μ * r := by
    rw [← Real.sqrt_eq_rpow]
    exact le_of_sq_le_sq hsq (by positivity)
  have hsqrt_cmp : Real.sqrt (Real.sqrt μ) * (1 + r ^ 2) ^ (1 / 4 : ℝ) ≤
      Real.sqrt (1 + Real.sqrt μ * r) := by
    have h := Real.sqrt_le_sqrt hcmp
    rw [Real.sqrt_mul ha0.le, Real.sqrt_eq_rpow ((1 + r ^ 2) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have hinv : (Real.sqrt (1 + Real.sqrt μ * r))⁻¹ ≤
      μ ^ (-(1 / 4 : ℝ)) * (1 + r ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hpos_lhs : 0 < Real.sqrt (Real.sqrt μ) * (1 + r ^ 2) ^ (1 / 4 : ℝ) := by positivity
    have h1 := inv_anti₀ hpos_lhs hsqrt_cmp
    have hsqrt_mu : Real.sqrt (Real.sqrt μ) = μ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hμ0.le]; norm_num
    rw [mul_inv, hsqrt_mu, ← Real.rpow_neg hμ0.le, ← Real.rpow_neg (by positivity)] at h1
    linarith
  have hexp : (1 + r ^ 2) ^ ((s - 1 / 2) / 2) =
      (1 + r ^ 2) ^ (s / 2) * (1 + r ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (1 + r ^ 2) ^ (s / 2) * r / Real.sqrt (1 + Real.sqrt μ * r)
      = (1 + r ^ 2) ^ (s / 2) * r * (Real.sqrt (1 + Real.sqrt μ * r))⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (1 + r ^ 2) ^ (s / 2) * r * (μ ^ (-(1 / 4 : ℝ)) * (1 + r ^ 2) ^ (-(1 / 4 : ℝ))) := by
        gcongr
    _ = μ ^ (-(1 / 4 : ℝ)) * ((1 + r ^ 2) ^ ((s - 1 / 2) / 2) * r) := by
        rw [hexp]; ring

/-- Squared decomposition for `0 ≤ β`:
`(dispersiveSobolevWeight β s ξ)² = (angBesselWeight s ξ)² + β * (beppoLeviWeight s ξ)²`. -/
theorem dispersiveSobolevWeight_sq_eq_angBesselWeight_sq_add_mul_beppoLeviWeight_sq {β : ℝ}
    (hβ : 0 ≤ β) (s : ℝ) (ξ : E) :
    dispersiveSobolevWeight β s ξ ^ 2 =
      angBesselWeight s ξ ^ 2 + β * beppoLeviWeight s ξ ^ 2 := by
  have hexp : ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)) ^ 2 =
      (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  rw [dispersiveSobolevWeight_def, Real.sq_sqrt (by positivity), angBesselWeight_sq,
    beppoLeviWeight_def, mul_pow ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)), hexp]
  ring

/-- Polynomial growth bound for `regularizedBeppoLeviWeight μ s`. -/
theorem regularizedBeppoLeviWeight_le_poly (μ s : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ ξ : E, |regularizedBeppoLeviWeight μ s ξ| ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC, h⟩ := beppoLeviWeight_le_poly (E := E) s
  refine ⟨C, k, hC, fun ξ ↦ ?_⟩
  rw [abs_of_nonneg (regularizedBeppoLeviWeight_nonneg μ s ξ)]
  exact (regularizedBeppoLeviWeight_le_beppoLeviWeight μ s ξ).trans
    ((abs_of_nonneg (beppoLeviWeight_nonneg s ξ)) ▸ h ξ)

/-- Polynomial growth bound for `dispersiveSobolevWeight β s`. -/
theorem dispersiveSobolevWeight_le_poly (β s : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ ξ : E, |dispersiveSobolevWeight β s ξ| ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC, h⟩ := angBesselWeight_le_poly (E := E) s
  set M : ℝ := 1 + Real.sqrt |β| * (2 * Real.pi)
  refine ⟨C * M, k + 1, by positivity, fun ξ ↦ ?_⟩
  rw [abs_of_nonneg (dispersiveSobolevWeight_nonneg β s ξ), dispersiveSobolevWeight_def]
  have h1 : |angBesselWeight s ξ| ≤ C * (1 + ‖ξ‖) ^ k := h ξ
  rw [abs_of_nonneg (angBesselWeight_nonneg s ξ), angBesselWeight_def] at h1
  have hβ_le : 1 + β * (2 * Real.pi * ‖ξ‖) ^ 2 ≤ (M * (1 + ‖ξ‖)) ^ 2 := by
    have hle : β ≤ |β| := le_abs_self β
    have hsq_abs : Real.sqrt |β| ^ 2 = |β| := Real.sq_sqrt (abs_nonneg _)
    have h2pi : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
    calc 1 + β * (2 * Real.pi * ‖ξ‖) ^ 2
        ≤ 1 + |β| * (2 * Real.pi * ‖ξ‖) ^ 2 := by gcongr
      _ = 1 + (Real.sqrt |β| * (2 * Real.pi * ‖ξ‖)) ^ 2 := by
          conv_rhs => rw [mul_pow (Real.sqrt |β|), hsq_abs]
      _ ≤ (1 + Real.sqrt |β| * (2 * Real.pi * ‖ξ‖)) ^ 2 := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg |β|) h2pi]
      _ ≤ (M * (1 + ‖ξ‖)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          dsimp only [M]
          nlinarith [Real.sqrt_nonneg |β|, Real.pi_pos, norm_nonneg ξ]
  have hpow : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s * (1 + β * (2 * Real.pi * ‖ξ‖) ^ 2) ≤
      (angBesselWeight s ξ * (M * (1 + ‖ξ‖))) ^ 2 := by
    conv_rhs => rw [mul_pow (angBesselWeight s ξ), angBesselWeight_sq]
    exact mul_le_mul_of_nonneg_left hβ_le (by positivity)
  have hnn_rhs : 0 ≤ angBesselWeight s ξ * (M * (1 + ‖ξ‖)) :=
    mul_nonneg (angBesselWeight_nonneg s ξ) (by positivity)
  calc Real.sqrt ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s * (1 + β * (2 * Real.pi * ‖ξ‖) ^ 2))
      ≤ angBesselWeight s ξ * (M * (1 + ‖ξ‖)) := Real.sqrt_le_iff.2 ⟨hnn_rhs, hpow⟩
    _ ≤ (C * (1 + ‖ξ‖) ^ k) * (M * (1 + ‖ξ‖)) := by
        rw [angBesselWeight_def]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * M * (1 + ‖ξ‖) ^ (k + 1) := by rw [pow_succ]; ring

end DispersiveWeights

section DispersiveWeightsMeasure

/-- In any positive-dimensional finite-dimensional real inner product space,
`regularizedBeppoLeviWeight μ s` is nonzero almost everywhere with respect to Lebesgue measure. -/
theorem regularizedBeppoLeviWeight_ae_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) (μ s : ℝ) :
    ∀ᵐ ξ : E ∂volume, regularizedBeppoLeviWeight μ s ξ ≠ 0 := by
  filter_upwards [beppoLeviWeight_ae_ne_zero (E := E) hdim s] with ξ hξ
  rw [regularizedBeppoLeviWeight_def, ← beppoLeviWeight_def]
  refine div_ne_zero hξ ?_
  have hnn : 0 ≤ Real.sqrt μ * (2 * Real.pi * ‖ξ‖) := by positivity
  exact (Real.sqrt_pos.2 (by linarith)).ne'

/-- Schwartz Fourier transforms lie in `L²` for `regularizedBeppoLeviWeight μ s`. -/
theorem schwartz_memLp_regularizedBeppoLeviWeight {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (μ s : ℝ) (φ : 𝓢(E, F)) :
    MemLp (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E (regularizedBeppoLeviWeight μ s)) := by
  obtain ⟨C, k, _, h⟩ := regularizedBeppoLeviWeight_le_poly (E := E) μ s
  exact schwartz_memLp_fourierWeight
    (continuous_regularizedBeppoLeviWeight (E := E) μ s).aestronglyMeasurable ⟨C, k, h⟩ φ

/-- Schwartz Fourier transforms lie in `L²` for `dispersiveSobolevWeight β s`. -/
theorem schwartz_memLp_dispersiveSobolevWeight {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (β s : ℝ) (φ : 𝓢(E, F)) :
    MemLp (⇑(𝓕 φ : 𝓢(E, F))) 2 (fourierWeightMeasure E (dispersiveSobolevWeight β s)) := by
  obtain ⟨C, k, _, h⟩ := dispersiveSobolevWeight_le_poly (E := E) β s
  exact schwartz_memLp_fourierWeight
    (continuous_dispersiveSobolevWeight (E := E) β s).aestronglyMeasurable ⟨C, k, h⟩ φ

end DispersiveWeightsMeasure

section LowFreqMultiplier

/-- Low-frequency bounded multiplier envelope on `[0, ∞)`:
`c₁ * (r / (1 + r)) ≤ M r ≤ c₂ * min 1 r`. -/
@[expose] def BoundedLowFreqMultiplier (M : ℝ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℝ, 0 ≤ r →
    c₁ * (r / (1 + r)) ≤ M r ∧ M r ≤ c₂ * min 1 r

/-- Definitional unfolding of `BoundedLowFreqMultiplier`. -/
theorem boundedLowFreqMultiplier_def (M : ℝ → ℝ) :
    BoundedLowFreqMultiplier M ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℝ, 0 ≤ r →
        c₁ * (r / (1 + r)) ≤ M r ∧ M r ≤ c₂ * min 1 r := Iff.rfl

private lemma tanh_eq_sinh_div_cosh (t : ℝ) : Real.tanh t = Real.sinh t / Real.cosh t := by
  rw [Real.tanh_eq, Real.sinh_eq, Real.cosh_eq]
  field_simp

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have hfn : Real.sinh / Real.cosh = Real.tanh := by
    ext t; exact (tanh_eq_sinh_div_cosh t).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh x]
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp

private lemma strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  linarith [Real.tanh_sq_lt_one x]

private lemma tanh_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.tanh r := by
  simpa [Real.tanh_zero] using strictMono_tanh.monotone hr

/-- Upper bound `Real.tanh r ≤ 1`. -/
theorem tanh_le_one (r : ℝ) : Real.tanh r ≤ 1 :=
  (Real.tanh_lt_one r).le

/-- Linear upper bound `Real.tanh r ≤ r` for `0 ≤ r`. -/
theorem tanh_le_self {r : ℝ} (hr : 0 ≤ r) : Real.tanh r ≤ r := by
  have hdiff : ∀ t : ℝ, HasDerivAt (fun x ↦ x - Real.tanh x) (Real.tanh t ^ 2) t := fun t ↦ by
    have h := (hasDerivAt_id t).sub (hasDerivAt_tanh t)
    have hfun : (id - Real.tanh) = fun x ↦ x - Real.tanh x := rfl
    rw [hfun] at h
    convert h using 1; ring
  have hmono : Monotone (fun x ↦ x - Real.tanh x) := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hdiff t).differentiableAt) fun t ↦ ?_
    rw [(hdiff t).deriv]
    exact sq_nonneg _
  have h0 := hmono hr
  simp only [Real.tanh_zero, sub_zero] at h0
  linarith

private lemma half_lt_tanh_one : (1 / 2 : ℝ) < Real.tanh 1 := by
  rw [Real.tanh_eq]
  have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpos : 0 < Real.exp 1 + Real.exp (-1) := by positivity
  rw [div_lt_div_iff₀ two_pos hpos, hexp_inv]
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  field_simp
  nlinarith

/-- Lower bound `r / (1 + r) ≤ 2 * Real.tanh r` for `0 ≤ r`. -/
theorem div_one_add_le_two_mul_tanh {r : ℝ} (hr : 0 ≤ r) :
    r / (1 + r) ≤ 2 * Real.tanh r := by
  rcases le_or_gt 1 r with hr1 | hr1
  · have h1 : r / (1 + r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h2 : (1 / 2 : ℝ) ≤ Real.tanh r :=
      half_lt_tanh_one.le.trans (strictMono_tanh.monotone hr1)
    linarith
  · by_cases hhalf : (1 / 2 : ℝ) ≤ Real.tanh r
    · have h1 : r / (1 + r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    · push Not at hhalf
      have hsub : (1 / 2 : ℝ) * r ≤ Real.tanh r := by
        rcases hr.eq_or_lt with hr0 | hr_pos
        · simp [← hr0]
        · have hmvt := exists_hasDerivAt_eq_slope Real.tanh (fun x ↦ 1 - Real.tanh x ^ 2) hr_pos
            (fun x _ ↦ (hasDerivAt_tanh x).continuousAt.continuousWithinAt)
            (fun x _ ↦ hasDerivAt_tanh x)
          obtain ⟨c, ⟨_, hc_lt⟩, hc_eq⟩ := hmvt
          have htc : Real.tanh c ≤ Real.tanh r := strictMono_tanh.monotone hc_lt.le
          have htc_nn : 0 ≤ Real.tanh c := tanh_nonneg (by positivity)
          have hderiv_ge : (1 / 2 : ℝ) ≤ 1 - Real.tanh c ^ 2 := by nlinarith
          simp only [Real.tanh_zero, sub_zero] at hc_eq
          rw [eq_div_iff hr_pos.ne'] at hc_eq
          nlinarith
      have hdiv : r / (1 + r) ≤ r := div_le_self hr (by linarith)
      linarith

/-- Cubic Taylor remainder bound `r - Real.tanh r ≤ r ^ 3 / 3` for `0 ≤ r`. -/
theorem sub_tanh_le_cube_div_three {r : ℝ} (hr : 0 ≤ r) :
    r - Real.tanh r ≤ r ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - (t - Real.tanh t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 2 - Real.tanh t ^ 2) t := fun t ↦ by
    have hp := ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_id t).sub (hasDerivAt_tanh t))
    have hfun : ((fun x : ℝ ↦ x ^ 3 / 3) - (id - Real.tanh)) = g := by
      ext x; simp [g]
    rw [hfun] at hp
    convert hp using 1; ring
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    have ht_le : Real.tanh t ≤ t := tanh_le_self ht.le
    have ht_nn : 0 ≤ Real.tanh t := tanh_nonneg ht.le
    nlinarith
  have h0 := hg_mono (Set.mem_Ici.2 le_rfl) hr hr
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.tanh_zero] at h0
  linarith

/-- Quadratic remainder bound `1 - Real.tanh r / r ≤ r ^ 2 / 3` for `0 < r`. -/
theorem one_sub_tanh_div_le_sq {r : ℝ} (hr : 0 < r) :
    1 - Real.tanh r / r ≤ r ^ 2 / 3 := by
  have h := div_le_div_of_nonneg_right (sub_tanh_le_cube_div_three hr.le) hr.le
  rw [sub_div, div_self hr.ne'] at h
  refine h.trans_eq ?_
  field_simp

/-- `Real.tanh` satisfies `BoundedLowFreqMultiplier`. -/
theorem boundedLowFreqMultiplier_tanh : BoundedLowFreqMultiplier Real.tanh := by
  refine ⟨1 / 2, 1, by norm_num, zero_lt_one, fun r hr ↦ ⟨?_, ?_⟩⟩
  · linarith [div_one_add_le_two_mul_tanh hr]
  · rw [one_mul]
    exact le_min (tanh_le_one r) (tanh_le_self hr)

/-- Scaled `r ↦ Real.tanh (α * r)` satisfies `BoundedLowFreqMultiplier` for `0 < α`. -/
theorem boundedLowFreqMultiplier_tanh_scale {α : ℝ} (hα : 0 < α) :
    BoundedLowFreqMultiplier (fun r ↦ Real.tanh (α * r)) := by
  refine ⟨min 1 α / 2, max 1 α, by positivity, by positivity, fun r hr ↦ ⟨?_, ?_⟩⟩
  · have h1 := div_one_add_le_two_mul_tanh (mul_nonneg hα.le hr)
    have h2 : min 1 α * (r / (1 + r)) ≤ (α * r) / (1 + α * r) := by
      rcases le_total α 1 with hα1 | hα1
      · have hmin : min 1 α = α := min_eq_right hα1
        rw [hmin, mul_div_assoc']
        exact div_le_div_of_nonneg_left (mul_nonneg hα.le hr) (by positivity) (by nlinarith)
      · have hmin : min 1 α = 1 := min_eq_left hα1
        rw [hmin, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    linarith
  · have hup : Real.tanh (α * r) ≤ min 1 (α * r) :=
      le_min (tanh_le_one _) (tanh_le_self (mul_nonneg hα.le hr))
    refine hup.trans ?_
    rcases le_total 1 r with hr1 | hr1
    · rw [min_eq_left hr1, mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
    · rw [min_eq_right hr1]
      refine (min_le_right _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr

end LowFreqMultiplier

example :
    ∃ g : 𝓢(ℝ, ℂ),
      (∃ hw : AEStronglyMeasurable (regularizedBeppoLeviWeight (E := ℝ) 1 1) volume,
        ∃ hpoly,
          schwartzToWeightedFourier hw hpoly g ∈
            RealWeightedFourierSpace ℝ (regularizedBeppoLeviWeight 1 1) hw.aemeasurable ∧
            0 < ‖schwartzToWeightedFourier hw hpoly g‖) ∧
      (∃ hw : AEStronglyMeasurable (dispersiveSobolevWeight (E := ℝ) 1 1) volume,
        ∃ hpoly,
          schwartzToWeightedFourier hw hpoly g ∈
            RealWeightedFourierSpace ℝ (dispersiveSobolevWeight 1 1) hw.aemeasurable ∧
            0 < ‖schwartzToWeightedFourier hw hpoly g‖) := by
  obtain ⟨g, _, hg⟩ := exists_gaussian_mem_realWeightedFourierSpace (E := ℝ)
  have hw₁ : AEStronglyMeasurable (regularizedBeppoLeviWeight (E := ℝ) 1 1) volume :=
    (continuous_regularizedBeppoLeviWeight (E := ℝ) 1 1).aestronglyMeasurable
  have hw₂ : AEStronglyMeasurable (dispersiveSobolevWeight (E := ℝ) 1 1) volume :=
    (continuous_dispersiveSobolevWeight (E := ℝ) 1 1).aestronglyMeasurable
  obtain ⟨C₁, k₁, _, hpoly₁⟩ := regularizedBeppoLeviWeight_le_poly (E := ℝ) 1 1
  obtain ⟨C₂, k₂, _, hpoly₂⟩ := dispersiveSobolevWeight_le_poly (E := ℝ) 1 1
  have hne₁ : ∀ᵐ ξ : ℝ ∂volume, regularizedBeppoLeviWeight 1 1 ξ ≠ 0 :=
    regularizedBeppoLeviWeight_ae_ne_zero (E := ℝ) (by simp) 1 1
  have hne₂ : ∀ᵐ ξ : ℝ ∂volume, dispersiveSobolevWeight 1 1 ξ ≠ 0 :=
    .of_forall fun ξ ↦ (dispersiveSobolevWeight_pos (E := ℝ) zero_le_one 1 ξ).ne'
  exact ⟨g, ⟨hw₁, ⟨C₁, k₁, hpoly₁⟩, hg hw₁ ⟨C₁, k₁, hpoly₁⟩ hne₁⟩,
    ⟨hw₂, ⟨C₂, k₂, hpoly₂⟩, hg hw₂ ⟨C₂, k₂, hpoly₂⟩ hne₂⟩⟩

end PaperLib.Analysis.Sobolev
