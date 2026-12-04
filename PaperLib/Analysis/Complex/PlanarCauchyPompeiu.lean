/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Planar Cauchy–Pompeiu Transform

This module defines the normalized planar Cauchy–Pompeiu area integral transform
`PaperLib.Complex.planarCauchyPompeiu h z₀ = -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, h z / (z - z₀)`
with respect to planar Lebesgue measure on `ℂ`, and proves its basic algebraic properties
(vanishing at `0`, complex scalar homogeneity, negation) and pointwise norm inequality under
standard Lean axioms.

## Main definitions

* `PaperLib.Complex.planarCauchyPompeiu`: the planar Cauchy–Pompeiu transform of `h : ℂ → ℂ`
  at `z₀ : ℂ`.

## Main results

* `PaperLib.Complex.planarCauchyPompeiu_apply`: definitional unfolding equation.
* `PaperLib.Complex.planarCauchyPompeiu_zero`: vanishing on the zero function.
* `PaperLib.Complex.planarCauchyPompeiu_smul`: complex scalar linearity.
* `PaperLib.Complex.planarCauchyPompeiu_neg`: negation law.
* `PaperLib.Complex.norm_planarCauchyPompeiu_le`: pointwise norm upper bound.

## References

* L. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., University Lecture Series,
  Vol. 38, American Mathematical Society, 2006, doi:10.1090/ulect/038.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed.,
  Die Grundlehren der mathematischen Wissenschaften, Band 126, Springer, 1973,
  doi:10.1007/978-3-642-65513-5.
-/

public section

open MeasureTheory

namespace PaperLib.Complex

/-- The planar Cauchy–Pompeiu transform of `h : ℂ → ℂ` at `z₀ : ℂ`, normalized as
`-(π : ℂ)⁻¹ * ∫ z : ℂ, h z / (z - z₀)` with respect to planar Lebesgue measure. -/
@[expose] noncomputable def planarCauchyPompeiu (h : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, h z / (z - z₀)

/-- Definitional unfolding of `planarCauchyPompeiu`. -/
@[grind =]
lemma planarCauchyPompeiu_apply (h : ℂ → ℂ) (z₀ : ℂ) :
    planarCauchyPompeiu h z₀ = -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, h z / (z - z₀) :=
  rfl

/-- The planar Cauchy–Pompeiu transform of the zero function vanishes identically. -/
@[simp]
theorem planarCauchyPompeiu_zero (z₀ : ℂ) : planarCauchyPompeiu 0 z₀ = 0 := by
  simp [planarCauchyPompeiu_apply]

/-- Complex scalar homogeneity of the planar Cauchy–Pompeiu transform. -/
@[simp]
theorem planarCauchyPompeiu_smul (c : ℂ) (h : ℂ → ℂ) (z₀ : ℂ) :
    planarCauchyPompeiu (c • h) z₀ = c * planarCauchyPompeiu h z₀ := by
  simp only [planarCauchyPompeiu_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [MeasureTheory.integral_const_mul]
  ring

/-- Negation of the planar Cauchy–Pompeiu transform. -/
@[simp]
theorem planarCauchyPompeiu_neg (h : ℂ → ℂ) (z₀ : ℂ) :
    planarCauchyPompeiu (-h) z₀ = -planarCauchyPompeiu h z₀ := by
  simp only [planarCauchyPompeiu_apply, Pi.neg_apply, neg_div]
  rw [MeasureTheory.integral_neg]
  ring

/-- Pointwise norm bound for the planar Cauchy–Pompeiu transform. -/
theorem norm_planarCauchyPompeiu_le (h : ℂ → ℂ) (z₀ : ℂ) :
    ‖planarCauchyPompeiu h z₀‖ ≤ Real.pi⁻¹ * ∫ z : ℂ, ‖h z‖ / ‖z - z₀‖ := by
  rw [planarCauchyPompeiu_apply, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  simpa [norm_div] using MeasureTheory.norm_integral_le_integral_norm (fun z : ℂ ↦ h z / (z - z₀))

end PaperLib.Complex
