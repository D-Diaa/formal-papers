/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Two-Dimensional Poisson Disk Means and Exact Biquadratic Acoustic Wave Evolution

Hadamard's method of descent reduces the three-dimensional Kirchhoff spherical-mean wave formula to
the two-dimensional Poisson disk-mean representation by parameterizing the upper unit hemisphere in
spherical coordinates `(R sin φ cos θ, R sin φ sin θ, R cos φ)` for `φ ∈ [0, π / 2]`, which
desingularizes the radial weight `r / √(R² - r²) dr` into `R sin φ dφ` (see Courant and Hilbert,
*Methods of Mathematical Physics*, Vol. II, Ch. VI; John, *Partial Differential Equations*, 4th ed.,
Ch. 5; Evans, *Partial Differential Equations*, 2nd ed., §2.4).

This module develops in `namespace AcousticWave`:
1. **Desingularized 2D Poisson wedge, half-disk, and full-disk means**:
   `poissonWedgeMean`, `poissonRightHalfMean`, `poissonLeftHalfMean`, and `poissonFullDiskMean`,
   together with definitional equations, zero-radius vanishing, linearity (`_add` and `_smul` on
   wedges, right/left half-disks, and full disks), the hemisphere partition identity
   `poissonLeftHalfMean f R + poissonRightHalfMean f R = poissonFullDiskMean f R`, monomial
   separation of variables, unit-constant means, and closed-form tables over all nine biquadratic
   monomials `x ^ a * y ^ b` (`a, b : Fin 3`) for the full disk, right half-disk, and left
   half-disk.
2. **Biquadratic polynomial calculus and exact 2D Poisson acoustic evolution**:
   `q2Eval`, `q2Dx`, `q2Dy`, `q2Lap`, centered full-disk operator `poissonDiskOp`, and the 2D
   Poisson acoustic evolution operators `poissonAcousticPi`, `poissonAcousticU`, and
   `poissonAcousticV`. On global biquadratic (`Fin 3 → Fin 3 → ℝ`) initial data, we prove closed
   quartic polynomial formulas in `c₀ * t` and verify that the evolved fields solve the classical
   2D isotropic linear acoustic system
   `∂_t u + c₀ ∂_x π = 0`, `∂_t v + c₀ ∂_y π = 0`, `∂_t π + c₀ (∂_x u + ∂_y v) = 0` everywhere on
   `ℝ³`, alongside stationary constant-state preservation and a quartic biharmonic sharpness
   witness on `x² y²`.

## Main declarations

* `AcousticWave.poissonWedgeMean`, `AcousticWave.poissonRightHalfMean`,
  `AcousticWave.poissonLeftHalfMean`, `AcousticWave.poissonFullDiskMean`
* `AcousticWave.poissonWedgeMean_add`, `AcousticWave.poissonWedgeMean_smul`,
  `AcousticWave.poissonRightHalfMean_add`, `AcousticWave.poissonRightHalfMean_smul`,
  `AcousticWave.poissonLeftHalfMean_add`, `AcousticWave.poissonLeftHalfMean_smul`,
  `AcousticWave.poissonFullDiskMean_add`, `AcousticWave.poissonFullDiskMean_smul`,
  `AcousticWave.poissonLeftHalfMean_add_poissonRightHalfMean`
* `AcousticWave.poissonWedgeMean_monomial`, `AcousticWave.poissonFullDiskMean_one`,
  `AcousticWave.poissonRightHalfMean_one`, `AcousticWave.poissonLeftHalfMean_one`,
  `AcousticWave.poissonFullDiskMean_monomial_fin3`,
  `AcousticWave.poissonRightHalfMean_monomial_fin3`,
  `AcousticWave.poissonLeftHalfMean_monomial_fin3`
* `AcousticWave.q2Eval`, `AcousticWave.q2Dx`, `AcousticWave.q2Dy`, `AcousticWave.q2Lap`,
  `AcousticWave.hasDerivAt_q2Eval_x`, `AcousticWave.hasDerivAt_q2Eval_y`,
  `AcousticWave.deriv_q2Eval_x`, `AcousticWave.deriv_q2Eval_y`,
  `AcousticWave.q2Dx_q2Lap`, `AcousticWave.q2Dy_q2Lap`, `AcousticWave.q2Lap_q2Lap_eval`
* `AcousticWave.poissonDiskOp`, `AcousticWave.poissonAcousticPi`,
  `AcousticWave.poissonAcousticU`, `AcousticWave.poissonAcousticV`
* `AcousticWave.poissonDiskOp_q2Eval`, `AcousticWave.poissonAcousticPi_q2Eval`,
  `AcousticWave.poissonAcousticU_q2Eval`, `AcousticWave.poissonAcousticV_q2Eval`,
  `AcousticWave.poissonAcoustic_pde_q2Eval`
* `AcousticWave.poissonDiskOp_const`, `AcousticWave.poissonAcousticPi_const`,
  `AcousticWave.poissonAcousticU_const`, `AcousticWave.poissonAcousticV_const`,
  `AcousticWave.poissonAcousticPi_biquadratic_monomial`,
  `AcousticWave.poissonAcousticPi_biquadratic_origin`,
  `AcousticWave.poissonAcousticPi_biquadratic_origin_pos`
-/

public section

noncomputable section

namespace AcousticWave

open MeasureTheory

/-! ### 1. Desingularized 2D Poisson Wedge, Half-Disk, and Full-Disk Means -/

section PoissonMoments

/-- Smooth upper-hemisphere parameterization of the two-dimensional Poisson wedge mean
`(R / (2 * π)) * ∫ θ in θ₁..θ₂, ∫ φ in 0..(π / 2), f (R sin φ cos θ) (R sin φ sin θ) * sin φ`. -/
def poissonWedgeMean (f : ℝ → ℝ → ℝ) (R θ₁ θ₂ : ℝ) : ℝ :=
  (R / (2 * Real.pi)) *
    ∫ θ in θ₁..θ₂, ∫ φ in (0 : ℝ)..(Real.pi / 2),
      f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ

/-- Definitional equation for `poissonWedgeMean`. -/
theorem poissonWedgeMean_def (f : ℝ → ℝ → ℝ) (R θ₁ θ₂ : ℝ) :
    poissonWedgeMean f R θ₁ θ₂ =
      (R / (2 * Real.pi)) *
        ∫ θ in θ₁..θ₂, ∫ φ in (0 : ℝ)..(Real.pi / 2),
          f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ := by rfl

/-- Right half-disk Poisson weighted mean (`θ ∈ [-π / 2, π / 2]`). -/
def poissonRightHalfMean (f : ℝ → ℝ → ℝ) (R : ℝ) : ℝ :=
  poissonWedgeMean f R (-(Real.pi / 2)) (Real.pi / 2)

/-- Definitional equation for `poissonRightHalfMean`. -/
theorem poissonRightHalfMean_def (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonRightHalfMean f R = poissonWedgeMean f R (-(Real.pi / 2)) (Real.pi / 2) := by rfl

/-- Left half-disk Poisson weighted mean (`θ ∈ [π / 2, 3π / 2]`). -/
def poissonLeftHalfMean (f : ℝ → ℝ → ℝ) (R : ℝ) : ℝ :=
  poissonWedgeMean f R (Real.pi / 2) (3 * Real.pi / 2)

/-- Definitional equation for `poissonLeftHalfMean`. -/
theorem poissonLeftHalfMean_def (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonLeftHalfMean f R = poissonWedgeMean f R (Real.pi / 2) (3 * Real.pi / 2) := by rfl

/-- Full-disk Poisson weighted mean (`θ ∈ [0, 2π]`). -/
def poissonFullDiskMean (f : ℝ → ℝ → ℝ) (R : ℝ) : ℝ :=
  poissonWedgeMean f R 0 (2 * Real.pi)

/-- Definitional equation for `poissonFullDiskMean`. -/
theorem poissonFullDiskMean_def (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonFullDiskMean f R = poissonWedgeMean f R 0 (2 * Real.pi) := by rfl

/-- `poissonWedgeMean` vanishes at radius `R = 0`. -/
@[simp, grind =]
theorem poissonWedgeMean_zero_radius (f : ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    poissonWedgeMean f 0 θ₁ θ₂ = 0 := by
  rw [poissonWedgeMean_def, zero_div, zero_mul]

/-- `poissonRightHalfMean` vanishes at radius `R = 0`. -/
@[simp, grind =]
theorem poissonRightHalfMean_zero_radius (f : ℝ → ℝ → ℝ) :
    poissonRightHalfMean f 0 = 0 :=
  poissonWedgeMean_zero_radius _ _ _

/-- `poissonLeftHalfMean` vanishes at radius `R = 0`. -/
@[simp, grind =]
theorem poissonLeftHalfMean_zero_radius (f : ℝ → ℝ → ℝ) :
    poissonLeftHalfMean f 0 = 0 :=
  poissonWedgeMean_zero_radius _ _ _

/-- `poissonFullDiskMean` vanishes at radius `R = 0`. -/
@[simp, grind =]
theorem poissonFullDiskMean_zero_radius (f : ℝ → ℝ → ℝ) :
    poissonFullDiskMean f 0 = 0 :=
  poissonWedgeMean_zero_radius _ _ _

private lemma continuous_poissonIntegrand {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (R : ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      f (R * Real.sin p.2 * Real.cos p.1) (R * Real.sin p.2 * Real.sin p.1) * Real.sin p.2 :=
  (hf.comp ((continuous_const.mul (Real.continuous_sin.comp continuous_snd) |>.mul
    (Real.continuous_cos.comp continuous_fst)).prodMk
    (continuous_const.mul (Real.continuous_sin.comp continuous_snd) |>.mul
      (Real.continuous_sin.comp continuous_fst)))).mul
    (Real.continuous_sin.comp continuous_snd)

/-- Additivity of `poissonWedgeMean` for continuous planar integrands. -/
theorem poissonWedgeMean_add {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (R θ₁ θ₂ : ℝ) :
    poissonWedgeMean (fun x y ↦ f x y + g x y) R θ₁ θ₂ =
      poissonWedgeMean f R θ₁ θ₂ + poissonWedgeMean g R θ₁ θ₂ := by
  have hcf := continuous_poissonIntegrand hf R
  have hcg := continuous_poissonIntegrand hg R
  have hinner : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        (f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) +
          g (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ)) * Real.sin φ) =
        (∫ φ in (0 : ℝ)..(Real.pi / 2),
          f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) +
        (∫ φ in (0 : ℝ)..(Real.pi / 2),
          g (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) := fun θ ↦ by
    simp_rw [add_mul]
    exact intervalIntegral.integral_add
      ((hcf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
      ((hcg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
  have houter1 : Continuous fun θ : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2),
      f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcf _ _
  have houter2 : Continuous fun θ : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2),
      g (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcg _ _
  simp only [poissonWedgeMean_def]
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    (houter1.intervalIntegrable (μ := volume) _ _)
    (houter2.intervalIntegrable (μ := volume) _ _), mul_add]

/-- Scalar homogeneity of `poissonWedgeMean`. -/
theorem poissonWedgeMean_smul (a : ℝ) (f : ℝ → ℝ → ℝ) (R θ₁ θ₂ : ℝ) :
    poissonWedgeMean (fun x y ↦ a * f x y) R θ₁ θ₂ = a * poissonWedgeMean f R θ₁ θ₂ := by
  simp only [poissonWedgeMean_def]
  have h1 : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        a * f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) =
        a * ∫ φ in (0 : ℝ)..(Real.pi / 2),
          f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ := fun θ ↦ by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul a _
  simp_rw [h1, intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `poissonRightHalfMean` for continuous planar integrands. -/
theorem poissonRightHalfMean_add {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (R : ℝ) :
    poissonRightHalfMean (fun x y ↦ f x y + g x y) R =
      poissonRightHalfMean f R + poissonRightHalfMean g R :=
  poissonWedgeMean_add hf hg R _ _

/-- Scalar homogeneity of `poissonRightHalfMean`. -/
theorem poissonRightHalfMean_smul (a : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonRightHalfMean (fun x y ↦ a * f x y) R = a * poissonRightHalfMean f R :=
  poissonWedgeMean_smul a f R _ _

/-- Additivity of `poissonLeftHalfMean` for continuous planar integrands. -/
theorem poissonLeftHalfMean_add {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (R : ℝ) :
    poissonLeftHalfMean (fun x y ↦ f x y + g x y) R =
      poissonLeftHalfMean f R + poissonLeftHalfMean g R :=
  poissonWedgeMean_add hf hg R _ _

/-- Scalar homogeneity of `poissonLeftHalfMean`. -/
theorem poissonLeftHalfMean_smul (a : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonLeftHalfMean (fun x y ↦ a * f x y) R = a * poissonLeftHalfMean f R :=
  poissonWedgeMean_smul a f R _ _

/-- Additivity of `poissonFullDiskMean` for continuous planar integrands. -/
theorem poissonFullDiskMean_add {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (R : ℝ) :
    poissonFullDiskMean (fun x y ↦ f x y + g x y) R =
      poissonFullDiskMean f R + poissonFullDiskMean g R :=
  poissonWedgeMean_add hf hg R _ _

/-- Scalar homogeneity of `poissonFullDiskMean`. -/
theorem poissonFullDiskMean_smul (a : ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonFullDiskMean (fun x y ↦ a * f x y) R = a * poissonFullDiskMean f R :=
  poissonWedgeMean_smul a f R _ _

/-- Hemisphere partition of `poissonFullDiskMean` into left and right half-disk means. -/
theorem poissonLeftHalfMean_add_poissonRightHalfMean {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (R : ℝ) :
    poissonLeftHalfMean f R + poissonRightHalfMean f R = poissonFullDiskMean f R := by
  let F : ℝ → ℝ → ℝ := fun θ φ ↦
    f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ
  let g : ℝ → ℝ := fun θ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2), F θ φ
  have hc : Continuous (Function.uncurry F) := continuous_poissonIntegrand hf R
  have hg : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, F, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-(Real.pi / 2)) (Real.pi / 2))
    (hg.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have hshift : ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    simpa [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring, zero_add] using
      hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  rw [poissonLeftHalfMean_def, poissonRightHalfMean_def, poissonFullDiskMean_def,
    poissonWedgeMean_def, poissonWedgeMean_def, poissonWedgeMean_def, add_comm, ← mul_add]
  change (R / (2 * Real.pi)) * ((∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ) +
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g θ) =
    (R / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
  rw [hadj, hshift]

/-- Exact separation of variables for `poissonWedgeMean` on monomials `x ^ a * y ^ b`. -/
theorem poissonWedgeMean_monomial (a b : ℕ) (R θ₁ θ₂ : ℝ) :
    poissonWedgeMean (fun x y ↦ x ^ a * y ^ b) R θ₁ θ₂ =
      (R ^ (a + b + 1) / (2 * Real.pi)) *
        (∫ θ in θ₁..θ₂, Real.cos θ ^ a * Real.sin θ ^ b) *
        (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ (a + b + 1)) := by
  rw [poissonWedgeMean_def]
  have hphi : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        (R * Real.sin φ * Real.cos θ) ^ a * (R * Real.sin φ * Real.sin θ) ^ b * Real.sin φ) =
        (R ^ (a + b) * (Real.cos θ ^ a * Real.sin θ ^ b)) *
          ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ (a + b + 1) := fun θ ↦ by
    have hsimp : ∀ φ : ℝ,
        (R * Real.sin φ * Real.cos θ) ^ a * (R * Real.sin φ * Real.sin θ) ^ b * Real.sin φ =
          (R ^ (a + b) * (Real.cos θ ^ a * Real.sin θ ^ b)) * Real.sin φ ^ (a + b + 1) := by
      intro φ
      rw [pow_add, pow_succ]
      ring
    simp_rw [hsimp, intervalIntegral.integral_const_mul]
  simp_rw [hphi, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [pow_succ']
  ring

/-- The unit constant function `f ≡ 1` has full-disk Poisson mean `R`. -/
theorem poissonFullDiskMean_one (R : ℝ) : poissonFullDiskMean (fun _ _ ↦ 1) R = R := by
  have h := poissonWedgeMean_monomial 0 0 R 0 (2 * Real.pi)
  simp only [pow_zero, mul_one, zero_add, pow_one] at h
  rw [poissonFullDiskMean_def, h, intervalIntegral.integral_const, integral_sin]
  simp only [sub_zero, smul_eq_mul, mul_one, Real.cos_zero, Real.cos_pi_div_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- The unit constant function `f ≡ 1` has right half-disk Poisson mean `R / 2`. -/
theorem poissonRightHalfMean_one (R : ℝ) : poissonRightHalfMean (fun _ _ ↦ 1) R = R / 2 := by
  have h := poissonWedgeMean_monomial 0 0 R (-(Real.pi / 2)) (Real.pi / 2)
  simp only [pow_zero, mul_one, zero_add, pow_one] at h
  rw [poissonRightHalfMean_def, h, intervalIntegral.integral_const, integral_sin]
  simp only [sub_neg_eq_add, smul_eq_mul, mul_one, Real.cos_zero, Real.cos_pi_div_two, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- The unit constant function `f ≡ 1` has left half-disk Poisson mean `R / 2`. -/
theorem poissonLeftHalfMean_one (R : ℝ) : poissonLeftHalfMean (fun _ _ ↦ 1) R = R / 2 := by
  have h := poissonLeftHalfMean_add_poissonRightHalfMean
    (f := fun _ _ ↦ 1) continuous_const R
  rw [poissonFullDiskMean_one, poissonRightHalfMean_one] at h
  linarith

private lemma integral_sin_pow_half_pi_1 :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ = 1 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi_div_two, sub_zero]

private lemma integral_sin_pow_half_pi_2 :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 2 = Real.pi / 4 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 0
  rw [show (0 + 2 : ℕ) = 2 from rfl] at h
  simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_add, pow_one,
    mul_zero, sub_self, Nat.cast_zero] at h
  linarith

private lemma integral_sin_pow_half_pi_3 :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 3 = 2 / 3 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 1
  rw [show (1 + 2 : ℕ) = 3 from rfl] at h
  simp only [pow_one, integral_sin_pow_half_pi_1, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two, zero_pow (by decide : 1 + 1 ≠ 0),
    mul_zero, sub_self, mul_one, Nat.cast_one] at h
  linarith

private lemma integral_sin_pow_half_pi_4 :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 4 = 3 * Real.pi / 16 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 2
  rw [show (2 + 2 : ℕ) = 4 from rfl, integral_sin_pow_half_pi_2] at h
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    zero_pow (by decide : 2 + 1 ≠ 0), zero_mul, mul_zero, sub_self, Nat.cast_ofNat] at h
  linarith

private lemma integral_sin_pow_half_pi_5 :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 5 = 8 / 15 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 3
  rw [show (3 + 2 : ℕ) = 5 from rfl, integral_sin_pow_half_pi_3] at h
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    zero_pow (by decide : 3 + 1 ≠ 0), zero_mul, mul_zero, sub_self, Nat.cast_ofNat] at h
  linarith

private lemma integral_cos_pow_mul_sin_one {a : ℕ} (θ₁ θ₂ : ℝ)
    (hcos : Real.cos θ₁ = Real.cos θ₂) :
    ∫ θ in θ₁..θ₂, Real.cos θ ^ a * Real.sin θ ^ 1 = 0 := by
  have h := @integral_sin_pow_odd_mul_cos_pow θ₁ θ₂ 0 a
  simp only [mul_zero, zero_add, pow_zero, pow_one, mul_comm (Real.sin _)] at h
  simp only [pow_one]
  rw [h, hcos, intervalIntegral.integral_same]

private lemma integral_cos_odd_mul_sin_two_pi (a b : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * a + 1) * Real.sin θ ^ b = 0 := by
  have h := @integral_sin_pow_mul_cos_pow_odd 0 (2 * Real.pi) b a
  simp only [mul_comm (Real.sin _ ^ b)] at h
  rw [h, Real.sin_zero, Real.sin_two_pi, intervalIntegral.integral_same]

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have h := @integral_sin_pow 0 (2 * Real.pi) 0
  rw [show (0 + 2 : ℕ) = 2 from rfl] at h
  simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, zero_add, pow_one,
    sub_self, Nat.cast_zero] at h
  linarith

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have h := @integral_cos_pow 0 (2 * Real.pi) 0
  rw [show (0 + 2 : ℕ) = 2 from rfl] at h
  simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, zero_add, pow_one,
    mul_zero, sub_self, Nat.cast_zero] at h
  linarith

private lemma integral_cos_sq_mul_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 4 := by
  simp_rw [mul_comm (Real.cos _ ^ 2)]
  rw [integral_sin_sq_mul_cos_sq, show 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi by ring,
    Real.sin_nat_mul_pi 8, mul_zero, Real.sin_zero, sub_self, zero_div, sub_zero]
  ring

private lemma integral_sin_sq_half_pi_symm :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 2 := by
  have h := @integral_sin_pow (-(Real.pi / 2)) (Real.pi / 2) 0
  rw [show (0 + 2 : ℕ) = 2 from rfl] at h
  simp only [pow_zero, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one,
    Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_add, pow_one,
    mul_zero, sub_self, Nat.cast_zero] at h
  linarith

private lemma integral_cos_sq_half_pi_symm :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 2 := by
  have h := @integral_cos_pow (-(Real.pi / 2)) (Real.pi / 2) 0
  rw [show (0 + 2 : ℕ) = 2 from rfl] at h
  simp only [pow_zero, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one,
    Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_add, pow_one,
    zero_mul, sub_self, Nat.cast_zero] at h
  linarith

private lemma integral_cos_sq_mul_sin_sq_half_pi_symm :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 8 := by
  simp_rw [mul_comm (Real.cos _ ^ 2)]
  rw [integral_sin_sq_mul_cos_sq,
    show 4 * (Real.pi / 2) = (2 : ℕ) * Real.pi by ring,
    show 4 * -(Real.pi / 2) = -((2 : ℕ) * Real.pi) by ring,
    Real.sin_neg, Real.sin_nat_mul_pi 2, neg_zero, sub_self, zero_div, sub_zero]
  ring

/-- Explicit closed-form `poissonFullDiskMean` on all nine biquadratic monomials `x ^ a * y ^ b`
(`a, b : Fin 3`). -/
theorem poissonFullDiskMean_monomial_fin3 (a b : Fin 3) (R : ℝ) :
    poissonFullDiskMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R =
      match a, b with
      | 0, 0 => R
      | 2, 0 => R ^ 3 / 3
      | 0, 2 => R ^ 3 / 3
      | 2, 2 => R ^ 5 / 15
      | _, _ => 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcos_eq : Real.cos 0 = Real.cos (2 * Real.pi) := by
    rw [Real.cos_zero, Real.cos_two_pi]
  fin_cases a <;> fin_cases b
  · simpa only [Fin.zero_eta, Fin.val_zero, pow_zero, mul_one] using poissonFullDiskMean_one R
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_pow_mul_sin_one (a := 0) 0 (2 * Real.pi) hcos_eq
    simp only [Fin.zero_eta, Fin.mk_one]
    rw [h, mul_zero, zero_mul]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    simp only [Fin.zero_eta, Fin.reduceFinMk, pow_zero, one_mul, zero_add]
    rw [integral_sin_sq_two_pi, integral_sin_pow_half_pi_3]
    field_simp [hpi]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_odd_mul_sin_two_pi 0 0
    simp only [mul_zero, zero_add] at h
    simp only [Fin.mk_one, Fin.zero_eta]
    rw [h, mul_zero, zero_mul]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_odd_mul_sin_two_pi 0 1
    simp only [mul_zero, zero_add] at h
    simp only [Fin.mk_one]
    rw [h, mul_zero, zero_mul]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_odd_mul_sin_two_pi 0 2
    simp only [mul_zero, zero_add] at h
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [h, mul_zero, zero_mul]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    simp only [Fin.reduceFinMk, Fin.zero_eta, pow_zero, mul_one, add_zero]
    rw [integral_cos_sq_two_pi, integral_sin_pow_half_pi_3]
    field_simp [hpi]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_pow_mul_sin_one (a := 2) 0 (2 * Real.pi) hcos_eq
    simp only [Fin.reduceFinMk, Fin.mk_one]
    rw [h, mul_zero, zero_mul]
  · rw [poissonFullDiskMean_def, poissonWedgeMean_monomial]
    simp only [Fin.reduceFinMk]
    rw [integral_cos_sq_mul_sin_sq_two_pi, integral_sin_pow_half_pi_5]
    field_simp [hpi]
    ring

/-- Explicit closed-form `poissonRightHalfMean` on all nine biquadratic monomials `x ^ a * y ^ b`
(`a, b : Fin 3`). -/
theorem poissonRightHalfMean_monomial_fin3 (a b : Fin 3) (R : ℝ) :
    poissonRightHalfMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R =
      match a, b with
      | 0, 0 => R / 2
      | 1, 0 => R ^ 2 / 4
      | 2, 0 => R ^ 3 / 6
      | 0, 2 => R ^ 3 / 6
      | 1, 2 => R ^ 4 / 16
      | 2, 2 => R ^ 5 / 30
      | _, _ => 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcos_eq : Real.cos (-(Real.pi / 2)) = Real.cos (Real.pi / 2) := Real.cos_neg _
  fin_cases a <;> fin_cases b
  · simpa only [Fin.zero_eta, Fin.val_zero, pow_zero, mul_one] using poissonRightHalfMean_one R
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_pow_mul_sin_one (a := 0) _ _ hcos_eq
    simp only [Fin.zero_eta, Fin.mk_one]
    rw [h, mul_zero, zero_mul]
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    simp only [Fin.zero_eta, Fin.reduceFinMk, pow_zero, one_mul, zero_add]
    rw [integral_sin_sq_half_pi_symm, integral_sin_pow_half_pi_3]
    field_simp [hpi]
    ring
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    simp only [Fin.mk_one, Fin.zero_eta, pow_one, pow_zero, mul_one, add_zero]
    rw [integral_cos, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two,
      integral_sin_pow_half_pi_2]
    field_simp [hpi]
    ring
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_pow_mul_sin_one (a := 1) _ _ hcos_eq
    simp only [Fin.mk_one]
    rw [h, mul_zero, zero_mul]
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    have hang : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ * Real.sin θ ^ 2 = 2 / 3 := by
      have h := @integral_sin_pow_mul_cos_pow_odd (-(Real.pi / 2)) (Real.pi / 2) 2 0
      simp only [mul_zero, zero_add, pow_zero, pow_one, mul_comm (Real.sin _ ^ 2)] at h
      rw [h, Real.sin_neg, Real.sin_pi_div_two]
      simp_rw [mul_one]
      rw [integral_pow]
      push_cast
      ring
    simp only [Fin.mk_one, Fin.reduceFinMk, pow_one]
    rw [hang, integral_sin_pow_half_pi_4]
    field_simp [hpi]
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    simp only [Fin.reduceFinMk, Fin.zero_eta, pow_zero, mul_one, add_zero]
    rw [integral_cos_sq_half_pi_symm, integral_sin_pow_half_pi_3]
    field_simp [hpi]
    ring
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    have h := integral_cos_pow_mul_sin_one (a := 2) _ _ hcos_eq
    simp only [Fin.reduceFinMk, Fin.mk_one]
    rw [h, mul_zero, zero_mul]
  · rw [poissonRightHalfMean_def, poissonWedgeMean_monomial]
    simp only [Fin.reduceFinMk]
    rw [integral_cos_sq_mul_sin_sq_half_pi_symm, integral_sin_pow_half_pi_5]
    field_simp [hpi]
    ring

/-- Explicit closed-form `poissonLeftHalfMean` on all nine biquadratic monomials `x ^ a * y ^ b`
(`a, b : Fin 3`), matching `poissonRightHalfMean` on even `x`-powers and negating odd `x`-powers. -/
theorem poissonLeftHalfMean_monomial_fin3 (a b : Fin 3) (R : ℝ) :
    poissonLeftHalfMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R =
      match a, b with
      | 0, 0 => R / 2
      | 1, 0 => -(R ^ 2 / 4)
      | 2, 0 => R ^ 3 / 6
      | 0, 2 => R ^ 3 / 6
      | 1, 2 => -(R ^ 4 / 16)
      | 2, 2 => R ^ 5 / 30
      | _, _ => 0 := by
  have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) :=
    (continuous_fst.pow (a : ℕ)).mul (continuous_snd.pow (b : ℕ))
  have hpart := poissonLeftHalfMean_add_poissonRightHalfMean hcont R
  rw [poissonFullDiskMean_monomial_fin3, poissonRightHalfMean_monomial_fin3] at hpart
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpart ⊢ <;> linarith

end PoissonMoments

/-! ### 2. Biquadratic Differential Operators and Exact Poisson Acoustic Evolution -/

section PoissonEvolutionQ2

/-- Evaluate a global biquadratic (`Q₂`) polynomial with coefficients `c : Fin 3 → Fin 3 → ℝ`. -/
def q2Eval (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, c a b * x ^ (a : ℕ) * y ^ (b : ℕ)

/-- Definitional equation for `q2Eval`. -/
theorem q2Eval_def (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval c x y = ∑ a : Fin 3, ∑ b : Fin 3, c a b * x ^ (a : ℕ) * y ^ (b : ℕ) := by rfl

/-- Formal partial `x`-derivative coefficient map on `Fin 3 → Fin 3 → ℝ`. -/
def q2Dx (c : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun a b ↦
  match a with
  | 0 => c 1 b
  | 1 => 2 * c 2 b
  | 2 => 0

/-- Definitional equation for `q2Dx`. -/
theorem q2Dx_def (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2Dx c a b = match a with | 0 => c 1 b | 1 => 2 * c 2 b | 2 => 0 := by rfl

/-- Formal partial `y`-derivative coefficient map on `Fin 3 → Fin 3 → ℝ`. -/
def q2Dy (c : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun a b ↦
  match b with
  | 0 => c a 1
  | 1 => 2 * c a 2
  | 2 => 0

/-- Definitional equation for `q2Dy`. -/
theorem q2Dy_def (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2Dy c a b = match b with | 0 => c a 1 | 1 => 2 * c a 2 | 2 => 0 := by rfl

/-- Formal Laplacian coefficient map `Δ c = ∂_x² c + ∂_y² c` on `Fin 3 → Fin 3 → ℝ`. -/
def q2Lap (c : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun a b ↦ q2Dx (q2Dx c) a b + q2Dy (q2Dy c) a b

/-- Definitional equation for `q2Lap`. -/
theorem q2Lap_def (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2Lap c a b = q2Dx (q2Dx c) a b + q2Dy (q2Dy c) a b := by rfl

/-- Additivity of `q2Eval` in the coefficient array. -/
theorem q2Eval_add (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval (fun a b ↦ c₁ a b + c₂ a b) x y = q2Eval c₁ x y + q2Eval c₂ x y := by
  simp only [q2Eval, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `q2Eval` in the coefficient array. -/
theorem q2Eval_smul (k : ℝ) (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval (fun a b ↦ k * c a b) x y = k * q2Eval c x y := by
  simp only [q2Eval, mul_assoc, Finset.mul_sum]

/-- Evaluation of the zero coefficient array under `q2Eval`. -/
@[simp, grind =]
theorem q2Eval_zero (x y : ℝ) : q2Eval (fun _ _ ↦ 0) x y = 0 := by
  simp [q2Eval]

/-- Exact partial `x`-derivative of `q2Eval c` via `q2Dx c`. -/
theorem hasDerivAt_q2Eval_x (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    HasDerivAt (fun s ↦ q2Eval c s y) (q2Eval (q2Dx c) x y) x := by
  let a0 := ∑ b : Fin 3, c 0 b * y ^ (b : ℕ)
  let a1 := ∑ b : Fin 3, c 1 b * y ^ (b : ℕ)
  let a2 := ∑ b : Fin 3, c 2 b * y ^ (b : ℕ)
  have heq : (fun s ↦ q2Eval c s y) = fun s ↦ a0 + a1 * s + a2 * s ^ 2 := by
    ext s
    simp only [q2Eval, a0, a1, a2, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, mul_one]
    ring
  have hd : HasDerivAt (fun s ↦ a0 + a1 * s + a2 * s ^ 2) (a1 + a2 * (2 * x)) x :=
    (((hasDerivAt_const x a0).add ((hasDerivAt_id x).const_mul a1)).add
      ((hasDerivAt_pow 2 x).const_mul a2)).congr_deriv (by ring)
  rw [heq]
  refine hd.congr_deriv ?_
  simp only [q2Eval, q2Dx, a1, a2, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, mul_one, zero_mul, add_zero]
  ring

/-- Exact partial `y`-derivative of `q2Eval c` via `q2Dy c`. -/
theorem hasDerivAt_q2Eval_y (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    HasDerivAt (fun s ↦ q2Eval c x s) (q2Eval (q2Dy c) x y) y := by
  let b0 := ∑ a : Fin 3, c a 0 * x ^ (a : ℕ)
  let b1 := ∑ a : Fin 3, c a 1 * x ^ (a : ℕ)
  let b2 := ∑ a : Fin 3, c a 2 * x ^ (a : ℕ)
  have heq : (fun s ↦ q2Eval c x s) = fun s ↦ b0 + b1 * s + b2 * s ^ 2 := by
    ext s
    simp only [q2Eval, b0, b1, b2, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, mul_one]
    ring
  have hd : HasDerivAt (fun s ↦ b0 + b1 * s + b2 * s ^ 2) (b1 + b2 * (2 * y)) y :=
    (((hasDerivAt_const y b0).add ((hasDerivAt_id y).const_mul b1)).add
      ((hasDerivAt_pow 2 y).const_mul b2)).congr_deriv (by ring)
  rw [heq]
  refine hd.congr_deriv ?_
  simp only [q2Eval, q2Dy, b1, b2, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, mul_one, zero_mul, add_zero]
  ring

/-- Partial `x`-derivative `deriv` of `q2Eval c`. -/
@[simp]
theorem deriv_q2Eval_x (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    deriv (fun s ↦ q2Eval c s y) x = q2Eval (q2Dx c) x y :=
  (hasDerivAt_q2Eval_x c x y).deriv

/-- Partial `y`-derivative `deriv` of `q2Eval c`. -/
@[simp]
theorem deriv_q2Eval_y (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    deriv (fun s ↦ q2Eval c x s) y = q2Eval (q2Dy c) x y :=
  (hasDerivAt_q2Eval_y c x y).deriv

/-- Commutation of `q2Dx` with the formal Laplacian `q2Lap`. -/
theorem q2Dx_q2Lap (c : Fin 3 → Fin 3 → ℝ) : q2Dx (q2Lap c) = q2Lap (q2Dx c) := by
  ext a b
  fin_cases a <;> fin_cases b <;> dsimp [q2Lap, q2Dx, q2Dy] <;> ring

/-- Commutation of `q2Dy` with the formal Laplacian `q2Lap`. -/
theorem q2Dy_q2Lap (c : Fin 3 → Fin 3 → ℝ) : q2Dy (q2Lap c) = q2Lap (q2Dy c) := by
  ext a b
  fin_cases a <;> fin_cases b <;> dsimp [q2Lap, q2Dx, q2Dy] <;> ring

/-- Iterated formal Laplacian (biharmonic operator) on `q2Eval` evaluates to the constant
`8 * c 2 2`. -/
theorem q2Lap_q2Lap_eval (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval (q2Lap (q2Lap c)) x y = 8 * c 2 2 := by
  have h : q2Lap (q2Lap c) = fun a b ↦ match a, b with
      | 0, 0 => 8 * c 2 2
      | _, _ => 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q2Lap, q2Dx, q2Dy] <;> ring
  rw [h]
  simp only [q2Eval, Fin.sum_univ_three, Fin.val_zero, pow_zero, mul_one, zero_mul, add_zero]

/-- Centered full-disk Poisson spatial mean operator `(𝒫_R f)(x, y)`. -/
def poissonDiskOp (f : ℝ → ℝ → ℝ) (x y R : ℝ) : ℝ :=
  poissonFullDiskMean (fun dx dy ↦ f (x + dx) (y + dy)) R

/-- Definitional equation for `poissonDiskOp`. -/
theorem poissonDiskOp_def (f : ℝ → ℝ → ℝ) (x y R : ℝ) :
    poissonDiskOp f x y R = poissonFullDiskMean (fun dx dy ↦ f (x + dx) (y + dy)) R := by rfl

/-- Exact two-dimensional Poisson evolution for the acoustic scalar `π(x, y, t)`. -/
def poissonAcousticPi (u₀ v₀ π₀ : ℝ → ℝ → ℝ) (c₀ x y t : ℝ) : ℝ :=
  deriv (fun R ↦ poissonDiskOp π₀ x y R) (c₀ * t) -
    poissonDiskOp (fun a b ↦ deriv (fun s ↦ u₀ s b) a + deriv (fun s ↦ v₀ a s) b) x y (c₀ * t)

/-- Definitional equation for `poissonAcousticPi`. -/
theorem poissonAcousticPi_def (u₀ v₀ π₀ : ℝ → ℝ → ℝ) (c₀ x y t : ℝ) :
    poissonAcousticPi u₀ v₀ π₀ c₀ x y t =
      deriv (fun R ↦ poissonDiskOp π₀ x y R) (c₀ * t) -
        poissonDiskOp (fun a b ↦ deriv (fun s ↦ u₀ s b) a + deriv (fun s ↦ v₀ a s) b)
          x y (c₀ * t) := by rfl

/-- Exact two-dimensional Poisson evolution for the `x`-velocity component `u(x, y, t)`. -/
def poissonAcousticU (u₀ v₀ π₀ : ℝ → ℝ → ℝ) (c₀ x y t : ℝ) : ℝ :=
  u₀ x y - poissonDiskOp (fun a b ↦ deriv (fun s ↦ π₀ s b) a) x y (c₀ * t) +
    ∫ r in (0 : ℝ)..(c₀ * t),
      poissonDiskOp
        (fun a b ↦ deriv (fun s ↦ deriv (fun s' ↦ u₀ s' b) s + deriv (fun s' ↦ v₀ s s') b) a)
        x y r

/-- Definitional equation for `poissonAcousticU`. -/
theorem poissonAcousticU_def (u₀ v₀ π₀ : ℝ → ℝ → ℝ) (c₀ x y t : ℝ) :
    poissonAcousticU u₀ v₀ π₀ c₀ x y t =
      u₀ x y - poissonDiskOp (fun a b ↦ deriv (fun s ↦ π₀ s b) a) x y (c₀ * t) +
        ∫ r in (0 : ℝ)..(c₀ * t),
          poissonDiskOp
            (fun a b ↦ deriv (fun s ↦ deriv (fun s' ↦ u₀ s' b) s + deriv (fun s' ↦ v₀ s s') b) a)
            x y r := by rfl

/-- Exact two-dimensional Poisson evolution for the `y`-velocity component `v(x, y, t)`. -/
def poissonAcousticV (u₀ v₀ π₀ : ℝ → ℝ → ℝ) (c₀ x y t : ℝ) : ℝ :=
  v₀ x y - poissonDiskOp (fun a b ↦ deriv (fun s ↦ π₀ a s) b) x y (c₀ * t) +
    ∫ r in (0 : ℝ)..(c₀ * t),
      poissonDiskOp
        (fun a b ↦ deriv (fun s ↦ deriv (fun s' ↦ u₀ s' s) a + deriv (fun s' ↦ v₀ a s') s) b)
        x y r

/-- Definitional equation for `poissonAcousticV`. -/
theorem poissonAcousticV_def (u₀ v₀ π₀ : ℝ → ℝ → ℝ) (c₀ x y t : ℝ) :
    poissonAcousticV u₀ v₀ π₀ c₀ x y t =
      v₀ x y - poissonDiskOp (fun a b ↦ deriv (fun s ↦ π₀ a s) b) x y (c₀ * t) +
        ∫ r in (0 : ℝ)..(c₀ * t),
          poissonDiskOp
            (fun a b ↦ deriv (fun s ↦ deriv (fun s' ↦ u₀ s' s) a + deriv (fun s' ↦ v₀ a s') s) b)
            x y r := by rfl

private lemma q2Eval_shift_coeffs (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ match a, b with
      | 0, 0 => q2Eval c x y
      | 2, 0 => (1 / 2) * q2Eval (q2Dx (q2Dx c)) x y
      | 0, 2 => (1 / 2) * q2Eval (q2Dy (q2Dy c)) x y
      | 2, 2 => c 2 2
      | 1, 0 => q2Eval (q2Dx c) x y
      | 0, 1 => q2Eval (q2Dy c) x y
      | 1, 1 => q2Eval (q2Dx (q2Dy c)) x y
      | 2, 1 => (1 / 2) * q2Eval (q2Dx (q2Dx (q2Dy c))) x y
      | 1, 2 => (1 / 2) * q2Eval (q2Dx (q2Dy (q2Dy c))) x y
    ∀ dx dy : ℝ, q2Eval c (x + dx) (y + dy) = q2Eval d dx dy := by
  intro d dx dy
  simp only [q2Eval, q2Dx, q2Dy, d, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, mul_one, zero_mul, add_zero]
  ring

/-- Exact closed-form polynomial formula for `poissonDiskOp (q2Eval c) x y R`. -/
theorem poissonDiskOp_q2Eval (c : Fin 3 → Fin 3 → ℝ) (x y R : ℝ) :
    poissonDiskOp (q2Eval c) x y R =
      q2Eval c x y * R + (1 / 6) * q2Eval (q2Lap c) x y * R ^ 3 + (1 / 15) * c 2 2 * R ^ 5 := by
  let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ match a, b with
    | 0, 0 => q2Eval c x y
    | 2, 0 => (1 / 2) * q2Eval (q2Dx (q2Dx c)) x y
    | 0, 2 => (1 / 2) * q2Eval (q2Dy (q2Dy c)) x y
    | 2, 2 => c 2 2
    | 1, 0 => q2Eval (q2Dx c) x y
    | 0, 1 => q2Eval (q2Dy c) x y
    | 1, 1 => q2Eval (q2Dx (q2Dy c)) x y
    | 2, 1 => (1 / 2) * q2Eval (q2Dx (q2Dx (q2Dy c))) x y
    | 1, 2 => (1 / 2) * q2Eval (q2Dx (q2Dy (q2Dy c))) x y
  have hsh : (fun dx dy ↦ q2Eval c (x + dx) (y + dy)) = q2Eval d := by
    ext dx dy
    exact q2Eval_shift_coeffs c x y dx dy
  rw [poissonDiskOp_def, hsh, poissonFullDiskMean_def, poissonWedgeMean_def]
  have hsum_phi : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        q2Eval d (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) =
        ∑ a : Fin 3, ∑ b : Fin 3, d a b *
          ∫ φ in (0 : ℝ)..(Real.pi / 2),
            (R * Real.sin φ * Real.cos θ) ^ (a : ℕ) *
              (R * Real.sin φ * Real.sin θ) ^ (b : ℕ) * Real.sin φ := fun θ ↦ by
    have hpt : ∀ φ : ℝ,
        q2Eval d (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ =
          ∑ a : Fin 3, ∑ b : Fin 3, d a b *
            ((R * Real.sin φ * Real.cos θ) ^ (a : ℕ) *
              (R * Real.sin φ * Real.sin θ) ^ (b : ℕ) * Real.sin φ) := fun φ ↦ by
      simp only [q2Eval, Finset.sum_mul, mul_assoc]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun a _ ↦
      (by fun_prop : Continuous fun φ : ℝ ↦ _).intervalIntegrable (μ := volume) _ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun b _ ↦
      (by fun_prop : Continuous fun φ : ℝ ↦ _).intervalIntegrable (μ := volume) _ _)]
    exact Finset.sum_congr rfl fun b _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hsum_phi]
  rw [intervalIntegral.integral_finsetSum (fun a _ ↦
    (by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable (μ := volume) _ _)]
  have houter :
      (∑ a : Fin 3, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ b : Fin 3, d a b *
          ∫ φ in (0 : ℝ)..(Real.pi / 2),
            (R * Real.sin φ * Real.cos θ) ^ (a : ℕ) *
              (R * Real.sin φ * Real.sin θ) ^ (b : ℕ) * Real.sin φ) =
        ∑ a : Fin 3, ∑ b : Fin 3, d a b *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(Real.pi / 2),
            (R * Real.sin φ * Real.cos θ) ^ (a : ℕ) *
              (R * Real.sin φ * Real.sin θ) ^ (b : ℕ) * Real.sin φ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun b _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable (μ := volume) _ _)]
    exact Finset.sum_congr rfl fun b _ ↦ intervalIntegral.integral_const_mul _ _
  rw [houter, Finset.mul_sum]
  have hterm : ∀ a b : Fin 3,
      (R / (2 * Real.pi)) * (d a b *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (R * Real.sin φ * Real.cos θ) ^ (a : ℕ) *
            (R * Real.sin φ * Real.sin θ) ^ (b : ℕ) * Real.sin φ) =
        d a b * poissonFullDiskMean (fun dx dy ↦ dx ^ (a : ℕ) * dy ^ (b : ℕ)) R := fun a b ↦ by
    rw [poissonFullDiskMean_def, poissonWedgeMean_def]
    ring
  simp_rw [Finset.mul_sum, hterm, poissonFullDiskMean_monomial_fin3, Fin.sum_univ_three]
  simp only [d]
  rw [show q2Lap c = fun a b ↦ q2Dx (q2Dx c) a b + q2Dy (q2Dy c) a b from rfl, q2Eval_add]
  ring

/-- Explicit quartic polynomial evaluation of `poissonAcousticPi` on global `Q₂` initial data. -/
theorem poissonAcousticPi_q2Eval (cu cv cpi : Fin 3 → Fin 3 → ℝ) (c₀ x y t : ℝ) :
    poissonAcousticPi (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀ x y t =
      q2Eval cpi x y + (1 / 2) * q2Eval (q2Lap cpi) x y * (c₀ * t) ^ 2 +
        (1 / 3) * cpi 2 2 * (c₀ * t) ^ 4 -
        (q2Eval (fun a b ↦ q2Dx cu a b + q2Dy cv a b) x y * (c₀ * t) +
          (1 / 6) * q2Eval (q2Lap (fun a b ↦ q2Dx cu a b + q2Dy cv a b)) x y * (c₀ * t) ^ 3) := by
  have hpi : (fun R ↦ poissonDiskOp (q2Eval cpi) x y R) = fun R ↦
      q2Eval cpi x y * R + (1 / 6) * q2Eval (q2Lap cpi) x y * R ^ 3 +
        (1 / 15) * cpi 2 2 * R ^ 5 := by
    ext R
    exact poissonDiskOp_q2Eval cpi x y R
  have hdiv : (fun a b ↦ deriv (fun s ↦ q2Eval cu s b) a + deriv (fun s ↦ q2Eval cv a s) b) =
      q2Eval (fun a b ↦ q2Dx cu a b + q2Dy cv a b) := by
    ext a b
    simp only [deriv_q2Eval_x, deriv_q2Eval_y, q2Eval_add]
  have hd_zero : q2Dx cu 2 2 + q2Dy cv 2 2 = 0 := by
    simp only [q2Dx, q2Dy, add_zero]
  rw [poissonAcousticPi_def, hpi, hdiv, poissonDiskOp_q2Eval]
  have hderiv : HasDerivAt (fun R ↦ q2Eval cpi x y * R +
      (1 / 6) * q2Eval (q2Lap cpi) x y * R ^ 3 + (1 / 15) * cpi 2 2 * R ^ 5)
      (q2Eval cpi x y + (1 / 2) * q2Eval (q2Lap cpi) x y * (c₀ * t) ^ 2 +
        (1 / 3) * cpi 2 2 * (c₀ * t) ^ 4) (c₀ * t) :=
    ((((hasDerivAt_id (c₀ * t)).const_mul (q2Eval cpi x y)).add
      ((hasDerivAt_pow 3 (c₀ * t)).const_mul ((1 / 6) * q2Eval (q2Lap cpi) x y))).add
      ((hasDerivAt_pow 5 (c₀ * t)).const_mul ((1 / 15) * cpi 2 2))).congr_deriv (by ring)
  rw [hderiv.deriv, hd_zero]
  ring

private lemma integral_linear_cubic_poly (a b R : ℝ) :
    (∫ r in (0 : ℝ)..R, a * r + b * r ^ 3) = (1 / 2) * a * R ^ 2 + (1 / 4) * b * R ^ 4 := by
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun r : ℝ ↦ a * r).intervalIntegrable (μ := volume) _ _)
    ((by fun_prop : Continuous fun r : ℝ ↦ b * r ^ 3).intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  push_cast
  ring

/-- Explicit quartic polynomial evaluation of `poissonAcousticU` on global `Q₂` initial data. -/
theorem poissonAcousticU_q2Eval (cu cv cpi : Fin 3 → Fin 3 → ℝ) (c₀ x y t : ℝ) :
    poissonAcousticU (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀ x y t =
      q2Eval cu x y - (q2Eval (q2Dx cpi) x y * (c₀ * t) +
          (1 / 6) * q2Eval (q2Lap (q2Dx cpi)) x y * (c₀ * t) ^ 3) +
        ((1 / 2) * q2Eval (q2Dx (fun a b ↦ q2Dx cu a b + q2Dy cv a b)) x y * (c₀ * t) ^ 2 +
          (1 / 24) * q2Eval (q2Lap (q2Dx (fun a b ↦ q2Dx cu a b + q2Dy cv a b))) x y *
            (c₀ * t) ^ 4) := by
  have hpx : (fun a b ↦ deriv (fun s ↦ q2Eval cpi s b) a) = q2Eval (q2Dx cpi) := by
    ext a b
    exact deriv_q2Eval_x cpi a b
  have hd : (fun a b ↦ deriv (fun s ↦ deriv (fun s' ↦ q2Eval cu s' b) s +
      deriv (fun s' ↦ q2Eval cv s s') b) a) =
      q2Eval (q2Dx (fun a b ↦ q2Dx cu a b + q2Dy cv a b)) := by
    ext a b
    have h1 : (fun s ↦ deriv (fun s' ↦ q2Eval cu s' b) s + deriv (fun s' ↦ q2Eval cv s s') b) =
        fun s ↦ q2Eval (fun a' b' ↦ q2Dx cu a' b' + q2Dy cv a' b') s b := by
      ext s
      simp only [deriv_q2Eval_x, deriv_q2Eval_y, q2Eval_add]
    rw [h1, deriv_q2Eval_x]
  have hp22 : q2Dx cpi 2 2 = 0 := rfl
  have hd22 : q2Dx (fun a b ↦ q2Dx cu a b + q2Dy cv a b) 2 2 = 0 := rfl
  rw [poissonAcousticU_def, hpx, hd, poissonDiskOp_q2Eval]
  simp_rw [poissonDiskOp_q2Eval, hd22, mul_zero, zero_mul, add_zero]
  rw [hp22, integral_linear_cubic_poly]
  ring

/-- Explicit quartic polynomial evaluation of `poissonAcousticV` on global `Q₂` initial data. -/
theorem poissonAcousticV_q2Eval (cu cv cpi : Fin 3 → Fin 3 → ℝ) (c₀ x y t : ℝ) :
    poissonAcousticV (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀ x y t =
      q2Eval cv x y - (q2Eval (q2Dy cpi) x y * (c₀ * t) +
          (1 / 6) * q2Eval (q2Lap (q2Dy cpi)) x y * (c₀ * t) ^ 3) +
        ((1 / 2) * q2Eval (q2Dy (fun a b ↦ q2Dx cu a b + q2Dy cv a b)) x y * (c₀ * t) ^ 2 +
          (1 / 24) * q2Eval (q2Lap (q2Dy (fun a b ↦ q2Dx cu a b + q2Dy cv a b))) x y *
            (c₀ * t) ^ 4) := by
  have hpy : (fun a b ↦ deriv (fun s ↦ q2Eval cpi a s) b) = q2Eval (q2Dy cpi) := by
    ext a b
    exact deriv_q2Eval_y cpi a b
  have hd : (fun a b ↦ deriv (fun s ↦ deriv (fun s' ↦ q2Eval cu s' s) a +
      deriv (fun s' ↦ q2Eval cv a s') s) b) =
      q2Eval (q2Dy (fun a b ↦ q2Dx cu a b + q2Dy cv a b)) := by
    ext a b
    have h1 : (fun s ↦ deriv (fun s' ↦ q2Eval cu s' s) a + deriv (fun s' ↦ q2Eval cv a s') s) =
        fun s ↦ q2Eval (fun a' b' ↦ q2Dx cu a' b' + q2Dy cv a' b') a s := by
      ext s
      simp only [deriv_q2Eval_x, deriv_q2Eval_y, q2Eval_add]
    exact (congrArg (fun f ↦ deriv f b) h1).trans (deriv_q2Eval_y _ a b)
  have hp22 : q2Dy cpi 2 2 = 0 := rfl
  have hd22 : q2Dy (fun a b ↦ q2Dx cu a b + q2Dy cv a b) 2 2 = 0 := rfl
  rw [poissonAcousticV_def, hpy, hd, poissonDiskOp_q2Eval]
  simp_rw [poissonDiskOp_q2Eval, hd22, mul_zero, zero_mul, add_zero]
  rw [hp22, integral_linear_cubic_poly]
  ring

private lemma q2Lap_q2Lap_div_eval (cu cv : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval (q2Lap (q2Lap (fun a b ↦ q2Dx cu a b + q2Dy cv a b))) x y = 0 := by
  rw [q2Lap_q2Lap_eval]
  simp only [q2Dx, q2Dy, add_zero, mul_zero]

private lemma hasDerivAt_quartic_x (c₀ c₁ c₂ c₃ c₄ : Fin 3 → Fin 3 → ℝ)
    (k₁ k₂ k₃ k₄ x y : ℝ) :
    HasDerivAt
      (fun s ↦ q2Eval c₀ s y - (q2Eval c₁ s y * k₁ + (1 / 6) * q2Eval c₂ s y * k₃) +
        ((1 / 2) * q2Eval c₃ s y * k₂ + (1 / 24) * q2Eval c₄ s y * k₄))
      (q2Eval (q2Dx c₀) x y -
        (q2Eval (q2Dx c₁) x y * k₁ + (1 / 6) * q2Eval (q2Dx c₂) x y * k₃) +
        ((1 / 2) * q2Eval (q2Dx c₃) x y * k₂ + (1 / 24) * q2Eval (q2Dx c₄) x y * k₄)) x :=
  (((hasDerivAt_q2Eval_x c₀ x y).sub
    (((hasDerivAt_q2Eval_x c₁ x y).mul_const k₁).add
      (((hasDerivAt_q2Eval_x c₂ x y).const_mul (1 / 6)).mul_const k₃))).add
    ((((hasDerivAt_q2Eval_x c₃ x y).const_mul (1 / 2)).mul_const k₂).add
      (((hasDerivAt_q2Eval_x c₄ x y).const_mul (1 / 24)).mul_const k₄))).congr_deriv (by ring)

private lemma hasDerivAt_quartic_y (c₀ c₁ c₂ c₃ c₄ : Fin 3 → Fin 3 → ℝ)
    (k₁ k₂ k₃ k₄ x y : ℝ) :
    HasDerivAt
      (fun s ↦ q2Eval c₀ x s - (q2Eval c₁ x s * k₁ + (1 / 6) * q2Eval c₂ x s * k₃) +
        ((1 / 2) * q2Eval c₃ x s * k₂ + (1 / 24) * q2Eval c₄ x s * k₄))
      (q2Eval (q2Dy c₀) x y -
        (q2Eval (q2Dy c₁) x y * k₁ + (1 / 6) * q2Eval (q2Dy c₂) x y * k₃) +
        ((1 / 2) * q2Eval (q2Dy c₃) x y * k₂ + (1 / 24) * q2Eval (q2Dy c₄) x y * k₄)) y :=
  (((hasDerivAt_q2Eval_y c₀ x y).sub
    (((hasDerivAt_q2Eval_y c₁ x y).mul_const k₁).add
      (((hasDerivAt_q2Eval_y c₂ x y).const_mul (1 / 6)).mul_const k₃))).add
    ((((hasDerivAt_q2Eval_y c₃ x y).const_mul (1 / 2)).mul_const k₂).add
      (((hasDerivAt_q2Eval_y c₄ x y).const_mul (1 / 24)).mul_const k₄))).congr_deriv (by ring)

private lemma hasDerivAt_quartic_t (a₀ a₁ a₂ a₃ a₄ c₀ t : ℝ) :
    HasDerivAt
      (fun s ↦ a₀ - (a₁ * (c₀ * s) + (1 / 6) * a₂ * (c₀ * s) ^ 3) +
        ((1 / 2) * a₃ * (c₀ * s) ^ 2 + (1 / 24) * a₄ * (c₀ * s) ^ 4))
      (-(a₁ * c₀ + (1 / 2) * a₂ * c₀ * (c₀ * t) ^ 2) +
        (a₃ * c₀ * (c₀ * t) + (1 / 6) * a₄ * c₀ * (c₀ * t) ^ 3)) t := by
  have hlin := (hasDerivAt_id t).const_mul c₀
  exact (((hasDerivAt_const t a₀).sub
    ((hlin.const_mul a₁).add (((hasDerivAt_pow 3 (c₀ * t)).comp t hlin).const_mul
      ((1 / 6) * a₂)))).add
    ((((hasDerivAt_pow 2 (c₀ * t)).comp t hlin).const_mul ((1 / 2) * a₃)).add
      (((hasDerivAt_pow 4 (c₀ * t)).comp t hlin).const_mul ((1 / 24) * a₄)))).congr_deriv
    (by ring)

/-- **Exact two-dimensional Poisson acoustic wave PDE theorem on global `Q₂` initial data**:
`poissonAcousticU`, `poissonAcousticV`, and `poissonAcousticPi` satisfy the initial conditions at
`t = 0` and solve the classical two-dimensional linear acoustic system
`∂_t u + c₀ ∂_x π = 0`, `∂_t v + c₀ ∂_y π = 0`, `∂_t π + c₀ (∂_x u + ∂_y v) = 0` everywhere on
`ℝ³`. -/
theorem poissonAcoustic_pde_q2Eval (cu cv cpi : Fin 3 → Fin 3 → ℝ) (c₀ : ℝ) :
    let u := poissonAcousticU (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let v := poissonAcousticV (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let π := poissonAcousticPi (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    (∀ x y, u x y 0 = q2Eval cu x y ∧ v x y 0 = q2Eval cv x y ∧ π x y 0 = q2Eval cpi x y) ∧
    ∀ x y t, ∃ ux vy πx πy ut vt πt : ℝ,
      HasDerivAt (fun s ↦ u s y t) ux x ∧ HasDerivAt (fun s ↦ v x s t) vy y ∧
      HasDerivAt (fun s ↦ π s y t) πx x ∧ HasDerivAt (fun s ↦ π x s t) πy y ∧
      HasDerivAt (fun s ↦ u x y s) ut t ∧ HasDerivAt (fun s ↦ v x y s) vt t ∧
      HasDerivAt (fun s ↦ π x y s) πt t ∧
      ut + c₀ * πx = 0 ∧ vt + c₀ * πy = 0 ∧ πt + c₀ * (ux + vy) = 0 := by
  intro u v π
  let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ q2Dx cu a b + q2Dy cv a b
  have hu_eq : ∀ x y t, u x y t = q2Eval cu x y - (q2Eval (q2Dx cpi) x y * (c₀ * t) +
      (1 / 6) * q2Eval (q2Lap (q2Dx cpi)) x y * (c₀ * t) ^ 3) +
      ((1 / 2) * q2Eval (q2Dx d) x y * (c₀ * t) ^ 2 +
        (1 / 24) * q2Eval (q2Lap (q2Dx d)) x y * (c₀ * t) ^ 4) :=
    fun x y t ↦ poissonAcousticU_q2Eval cu cv cpi c₀ x y t
  have hv_eq : ∀ x y t, v x y t = q2Eval cv x y - (q2Eval (q2Dy cpi) x y * (c₀ * t) +
      (1 / 6) * q2Eval (q2Lap (q2Dy cpi)) x y * (c₀ * t) ^ 3) +
      ((1 / 2) * q2Eval (q2Dy d) x y * (c₀ * t) ^ 2 +
        (1 / 24) * q2Eval (q2Lap (q2Dy d)) x y * (c₀ * t) ^ 4) :=
    fun x y t ↦ poissonAcousticV_q2Eval cu cv cpi c₀ x y t
  have hpi_eq : ∀ x y t,
      π x y t = q2Eval cpi x y + (1 / 2) * q2Eval (q2Lap cpi) x y * (c₀ * t) ^ 2 +
        (1 / 3) * cpi 2 2 * (c₀ * t) ^ 4 -
        (q2Eval d x y * (c₀ * t) + (1 / 6) * q2Eval (q2Lap d) x y * (c₀ * t) ^ 3) :=
    fun x y t ↦ poissonAcousticPi_q2Eval cu cv cpi c₀ x y t
  refine ⟨fun x y ↦ ?_, fun x y t ↦ ?_⟩
  · simp [hu_eq, hv_eq, hpi_eq]
  · let ux := q2Eval (q2Dx cu) x y - (q2Eval (q2Dx (q2Dx cpi)) x y * (c₀ * t) +
        (1 / 6) * q2Eval (q2Dx (q2Lap (q2Dx cpi))) x y * (c₀ * t) ^ 3) +
        ((1 / 2) * q2Eval (q2Dx (q2Dx d)) x y * (c₀ * t) ^ 2 +
          (1 / 24) * q2Eval (q2Dx (q2Lap (q2Dx d))) x y * (c₀ * t) ^ 4)
    let vy := q2Eval (q2Dy cv) x y - (q2Eval (q2Dy (q2Dy cpi)) x y * (c₀ * t) +
        (1 / 6) * q2Eval (q2Dy (q2Lap (q2Dy cpi))) x y * (c₀ * t) ^ 3) +
        ((1 / 2) * q2Eval (q2Dy (q2Dy d)) x y * (c₀ * t) ^ 2 +
          (1 / 24) * q2Eval (q2Dy (q2Lap (q2Dy d))) x y * (c₀ * t) ^ 4)
    let πx := q2Eval (q2Dx cpi) x y + (1 / 2) * q2Eval (q2Dx (q2Lap cpi)) x y * (c₀ * t) ^ 2 -
        (q2Eval (q2Dx d) x y * (c₀ * t) + (1 / 6) * q2Eval (q2Dx (q2Lap d)) x y * (c₀ * t) ^ 3)
    let πy := q2Eval (q2Dy cpi) x y + (1 / 2) * q2Eval (q2Dy (q2Lap cpi)) x y * (c₀ * t) ^ 2 -
        (q2Eval (q2Dy d) x y * (c₀ * t) + (1 / 6) * q2Eval (q2Dy (q2Lap d)) x y * (c₀ * t) ^ 3)
    let ut := -(q2Eval (q2Dx cpi) x y * c₀ +
        (1 / 2) * q2Eval (q2Lap (q2Dx cpi)) x y * c₀ * (c₀ * t) ^ 2) +
        (q2Eval (q2Dx d) x y * c₀ * (c₀ * t) +
          (1 / 6) * q2Eval (q2Lap (q2Dx d)) x y * c₀ * (c₀ * t) ^ 3)
    let vt := -(q2Eval (q2Dy cpi) x y * c₀ +
        (1 / 2) * q2Eval (q2Lap (q2Dy cpi)) x y * c₀ * (c₀ * t) ^ 2) +
        (q2Eval (q2Dy d) x y * c₀ * (c₀ * t) +
          (1 / 6) * q2Eval (q2Lap (q2Dy d)) x y * c₀ * (c₀ * t) ^ 3)
    let πt := q2Eval (q2Lap cpi) x y * c₀ * (c₀ * t) + (4 / 3) * cpi 2 2 * c₀ * (c₀ * t) ^ 3 -
        (q2Eval d x y * c₀ + (1 / 2) * q2Eval (q2Lap d) x y * c₀ * (c₀ * t) ^ 2)
    refine ⟨ux, vy, πx, πy, ut, vt, πt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [hu_eq]
      exact hasDerivAt_quartic_x cu (q2Dx cpi) (q2Lap (q2Dx cpi)) (q2Dx d) (q2Lap (q2Dx d))
        (c₀ * t) ((c₀ * t) ^ 2) ((c₀ * t) ^ 3) ((c₀ * t) ^ 4) x y
    · simp_rw [hv_eq]
      exact hasDerivAt_quartic_y cv (q2Dy cpi) (q2Lap (q2Dy cpi)) (q2Dy d) (q2Lap (q2Dy d))
        (c₀ * t) ((c₀ * t) ^ 2) ((c₀ * t) ^ 3) ((c₀ * t) ^ 4) x y
    · simp_rw [hpi_eq]
      exact ((((hasDerivAt_q2Eval_x cpi x y).add
        (((hasDerivAt_q2Eval_x (q2Lap cpi) x y).const_mul (1 / 2)).mul_const
          ((c₀ * t) ^ 2))).add (hasDerivAt_const x _)).sub
        (((hasDerivAt_q2Eval_x d x y).mul_const (c₀ * t)).add
          (((hasDerivAt_q2Eval_x (q2Lap d) x y).const_mul (1 / 6)).mul_const
            ((c₀ * t) ^ 3)))).congr_deriv (by ring)
    · simp_rw [hpi_eq]
      exact ((((hasDerivAt_q2Eval_y cpi x y).add
        (((hasDerivAt_q2Eval_y (q2Lap cpi) x y).const_mul (1 / 2)).mul_const
          ((c₀ * t) ^ 2))).add (hasDerivAt_const y _)).sub
        (((hasDerivAt_q2Eval_y d x y).mul_const (c₀ * t)).add
          (((hasDerivAt_q2Eval_y (q2Lap d) x y).const_mul (1 / 6)).mul_const
            ((c₀ * t) ^ 3)))).congr_deriv (by ring)
    · simp_rw [hu_eq]
      exact hasDerivAt_quartic_t (q2Eval cu x y) (q2Eval (q2Dx cpi) x y)
        (q2Eval (q2Lap (q2Dx cpi)) x y) (q2Eval (q2Dx d) x y)
        (q2Eval (q2Lap (q2Dx d)) x y) c₀ t
    · simp_rw [hv_eq]
      exact hasDerivAt_quartic_t (q2Eval cv x y) (q2Eval (q2Dy cpi) x y)
        (q2Eval (q2Lap (q2Dy cpi)) x y) (q2Eval (q2Dy d) x y)
        (q2Eval (q2Lap (q2Dy d)) x y) c₀ t
    · simp_rw [hpi_eq]
      have hlin := (hasDerivAt_id t).const_mul c₀
      exact ((((hasDerivAt_const t (q2Eval cpi x y)).add
        (((hasDerivAt_pow 2 (c₀ * t)).comp t hlin).const_mul
          ((1 / 2) * q2Eval (q2Lap cpi) x y))).add
        (((hasDerivAt_pow 4 (c₀ * t)).comp t hlin).const_mul ((1 / 3) * cpi 2 2))).sub
        ((hlin.const_mul (q2Eval d x y)).add
          (((hasDerivAt_pow 3 (c₀ * t)).comp t hlin).const_mul
            ((1 / 6) * q2Eval (q2Lap d) x y)))).congr_deriv (by ring)
    · dsimp [ut, πx]
      rw [q2Dx_q2Lap cpi, q2Dx_q2Lap d]
      ring
    · dsimp [vt, πy]
      rw [q2Dy_q2Lap cpi, q2Dy_q2Lap d]
      ring
    · dsimp [πt, ux, vy]
      have hlap_cpi : q2Eval (q2Dx (q2Dx cpi)) x y + q2Eval (q2Dy (q2Dy cpi)) x y =
          q2Eval (q2Lap cpi) x y := by rw [← q2Eval_add]; rfl
      have hlap_d : q2Eval (q2Dx (q2Dx d)) x y + q2Eval (q2Dy (q2Dy d)) x y =
          q2Eval (q2Lap d) x y := by rw [← q2Eval_add]; rfl
      have hlap2_cpi :
          q2Eval (q2Dx (q2Lap (q2Dx cpi))) x y + q2Eval (q2Dy (q2Lap (q2Dy cpi))) x y =
            8 * cpi 2 2 := by
        rw [← q2Dx_q2Lap cpi, ← q2Dy_q2Lap cpi, ← q2Eval_add]
        exact q2Lap_q2Lap_eval cpi x y
      have hlap2_d :
          q2Eval (q2Dx (q2Lap (q2Dx d))) x y + q2Eval (q2Dy (q2Lap (q2Dy d))) x y = 0 := by
        rw [← q2Dx_q2Lap d, ← q2Dy_q2Lap d, ← q2Eval_add]
        exact q2Lap_q2Lap_div_eval cu cv x y
      have hd_eval : q2Eval (q2Dx cu) x y + q2Eval (q2Dy cv) x y = q2Eval d x y := by
        rw [← q2Eval_add]
      linear_combination c₀ * hd_eval - (c₀ * (c₀ * t)) * hlap_cpi +
        (1 / 2 * c₀ * (c₀ * t) ^ 2) * hlap_d - (1 / 6 * c₀ * (c₀ * t) ^ 3) * hlap2_cpi +
        (1 / 24 * c₀ * (c₀ * t) ^ 4) * hlap2_d

/-! ### 3. Stationary Base Case and Quartic Biharmonic Sharpness Witness -/

/-- Centered Poisson disk operator on a constant function `k` evaluates to `k * R`. -/
@[simp]
theorem poissonDiskOp_const (k x y R : ℝ) :
    poissonDiskOp (fun _ _ ↦ k) x y R = k * R := by
  have hfn : (fun _ _ : ℝ ↦ k) = fun dx dy ↦ k * (1 : ℝ) := by
    ext dx dy
    simp only [mul_one]
  rw [poissonDiskOp_def, hfn, poissonFullDiskMean_smul, poissonFullDiskMean_one]

/-- Stationary base case: `poissonAcousticPi` preserves spatially constant initial states. -/
@[simp]
theorem poissonAcousticPi_const (u_c v_c π_c c₀ x y t : ℝ) :
    poissonAcousticPi (fun _ _ ↦ u_c) (fun _ _ ↦ v_c) (fun _ _ ↦ π_c) c₀ x y t = π_c := by
  rw [poissonAcousticPi_def]
  simp only [poissonDiskOp_const, deriv_const, add_zero, zero_mul, sub_zero]
  exact (((hasDerivAt_id (c₀ * t)).const_mul π_c).congr_deriv (mul_one π_c)).deriv

/-- Stationary base case: `poissonAcousticU` preserves spatially constant initial states. -/
@[simp]
theorem poissonAcousticU_const (u_c v_c π_c c₀ x y t : ℝ) :
    poissonAcousticU (fun _ _ ↦ u_c) (fun _ _ ↦ v_c) (fun _ _ ↦ π_c) c₀ x y t = u_c := by
  rw [poissonAcousticU_def]
  simp only [deriv_const, add_zero, poissonDiskOp_const, zero_mul, sub_zero,
    intervalIntegral.integral_zero]

/-- Stationary base case: `poissonAcousticV` preserves spatially constant initial states. -/
@[simp]
theorem poissonAcousticV_const (u_c v_c π_c c₀ x y t : ℝ) :
    poissonAcousticV (fun _ _ ↦ u_c) (fun _ _ ↦ v_c) (fun _ _ ↦ π_c) c₀ x y t = v_c := by
  rw [poissonAcousticV_def]
  simp only [deriv_const, add_zero, poissonDiskOp_const, zero_mul, sub_zero,
    intervalIntegral.integral_zero]

/-- Pure biquadratic initial data `π₀(x, y) = x² y²` with zero initial velocity evolves under
`poissonAcousticPi` with an explicit fourth-order time term `(1 / 3) * (c₀ * t) ^ 4`. -/
theorem poissonAcousticPi_biquadratic_monomial (c₀ x y t : ℝ) :
    poissonAcousticPi (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x y ↦ x ^ 2 * y ^ 2) c₀ x y t =
      x ^ 2 * y ^ 2 + (x ^ 2 + y ^ 2) * (c₀ * t) ^ 2 + (1 / 3) * (c₀ * t) ^ 4 := by
  let cpi : Fin 3 → Fin 3 → ℝ := fun a b ↦ match a, b with
    | 2, 2 => 1
    | _, _ => 0
  have hpi : (fun x y : ℝ ↦ x ^ 2 * y ^ 2) = q2Eval cpi := by
    ext a b
    simp only [q2Eval, cpi, Fin.sum_univ_three, Fin.val_two]
    ring
  have hz : (fun _ _ : ℝ ↦ (0 : ℝ)) = q2Eval (fun _ _ ↦ 0) := by
    ext a b
    rw [q2Eval_zero]
  rw [hz, hpi, poissonAcousticPi_q2Eval]
  simp only [q2Eval, q2Lap, q2Dx, q2Dy, cpi, Fin.sum_univ_three, Fin.val_zero, Fin.val_two,
    pow_zero]
  ring

/-- Quartic biharmonic coupling at the origin: for `π₀(x, y) = x² y²` and zero velocity, both
`π₀(0, 0) = 0` and `Δ π₀(0, 0) = 0`, yet `π(0, 0, t) = (1 / 3) * (c₀ * t) ^ 4`. -/
theorem poissonAcousticPi_biquadratic_origin (c₀ t : ℝ) :
    poissonAcousticPi (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x y ↦ x ^ 2 * y ^ 2) c₀ 0 0 t =
      (1 / 3) * (c₀ * t) ^ 4 := by
  rw [poissonAcousticPi_biquadratic_monomial]
  ring

/-- Non-degeneracy witness: for `c₀ ≠ 0` and `t ≠ 0`, the fourth-order biharmonic time response at
the origin on `π₀(x, y) = x² y²` is strictly positive, proving sharpness beyond second-order Taylor
truncation. -/
theorem poissonAcousticPi_biquadratic_origin_pos {c₀ t : ℝ} (hc₀ : c₀ ≠ 0) (ht : t ≠ 0) :
    0 < poissonAcousticPi (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x y ↦ x ^ 2 * y ^ 2) c₀ 0 0 t := by
  rw [poissonAcousticPi_biquadratic_origin]
  positivity

end PoissonEvolutionQ2

end AcousticWave

end
