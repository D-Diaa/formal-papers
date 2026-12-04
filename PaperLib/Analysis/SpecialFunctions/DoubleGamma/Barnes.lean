module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Normalized Barnes Double Gamma Function `G(z; τ)`

This module constructs the normalized Barnes double gamma function `G(z; τ)` for modular
parameter `τ > 0` from the Zamolodchikov double gamma function `Γ_b` (`b = τ⁻¹/²`), together with
its shift functional equations, modular transformation, contiguous ratio identities, and normalized
holomorphic logarithm on `Complex.slitPlane`, under standard Lean axioms.

## Main declarations

* `Real.barnesDoubleGammaQuad`, `Real.barnesDoubleGammaLin`, `Real.barnesDoubleGammaConst`:
  normalizing quadratic, linear, and constant coefficients in `log G(z; τ)`.
* `Complex.barnesDoubleGamma`, `Real.barnesDoubleGamma`: entire normalized Barnes double gamma
  function `G(z; τ)`, `G(1; τ) = 1`, conjugation symmetry, positivity, and zero locus `-ℕ * τ - ℕ`.
* `Complex.barnesDoubleGamma_add_one`, `Complex.barnesDoubleGamma_add_tau`,
  `Complex.barnesDoubleGamma_modular`, `Complex.mul_barnesDoubleGamma_add_one_add_tau`: shift
  equations, `τ ↔ τ⁻¹` modular transformation, and contiguous four-term ratio identities.
* `Complex.logBarnesDoubleGamma`: normalized holomorphic logarithm of `G(·; τ)` on
  `Complex.slitPlane`, with uniqueness, real/norm compatibility, Schwarz reflection, and
  right half-plane `doubleGammaLog` representation.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Normalizing constants and definition of `G(z; τ)` -/

namespace Real

/-- Quadratic normalizing coefficient `-log τ / (4 * τ)` in `log G(z; τ)`. -/
noncomputable def barnesDoubleGammaQuad (τ : ℝ) : ℝ := -Real.log τ / (4 * τ)

/-- Definitional unfolding of `Real.barnesDoubleGammaQuad`. -/
theorem barnesDoubleGammaQuad_def (τ : ℝ) :
    barnesDoubleGammaQuad τ = -Real.log τ / (4 * τ) := by rfl

/-- Normalization `Real.barnesDoubleGammaQuad 1 = 0`. -/
@[simp, grind =]
theorem barnesDoubleGammaQuad_one : barnesDoubleGammaQuad 1 = 0 := by
  simp [barnesDoubleGammaQuad_def]

/-- Linear normalizing coefficient `log(2π) / 2 + (1 + τ⁻¹) / 4 * log τ` in `log G(z; τ)`. -/
noncomputable def barnesDoubleGammaLin (τ : ℝ) : ℝ :=
  Real.log (2 * Real.pi) / 2 + (1 + τ⁻¹) / 4 * Real.log τ

/-- Definitional unfolding of `Real.barnesDoubleGammaLin`. -/
theorem barnesDoubleGammaLin_def (τ : ℝ) :
    barnesDoubleGammaLin τ = Real.log (2 * Real.pi) / 2 + (1 + τ⁻¹) / 4 * Real.log τ := by rfl

/-- Normalization `Real.barnesDoubleGammaLin 1 = log(2π) / 2`. -/
@[simp, grind =]
theorem barnesDoubleGammaLin_one : barnesDoubleGammaLin 1 = Real.log (2 * Real.pi) / 2 := by
  simp [barnesDoubleGammaLin_def]

/-- Constant normalizing term in `log G(z; τ)` for `τ > 0` (totalized to `0` for `τ ≤ 0`). -/
noncomputable def barnesDoubleGammaConst (τ : ℝ) : ℝ :=
  if 0 < τ then
    Real.doubleGammaLog (Real.sqrt τ)⁻¹ (Real.sqrt τ)⁻¹ - Real.log (2 * Real.pi) / 2 -
      Real.log τ / 4
  else 0

/-- Definitional unfolding of `Real.barnesDoubleGammaConst`. -/
theorem barnesDoubleGammaConst_def (τ : ℝ) :
    barnesDoubleGammaConst τ =
      if 0 < τ then
        Real.doubleGammaLog (Real.sqrt τ)⁻¹ (Real.sqrt τ)⁻¹ - Real.log (2 * Real.pi) / 2 -
          Real.log τ / 4
      else 0 := by rfl

/-- Explicit formula for `Real.barnesDoubleGammaConst τ` when `0 < τ`. -/
theorem barnesDoubleGammaConst_of_pos {τ : ℝ} (hτ : 0 < τ) :
    barnesDoubleGammaConst τ =
      Real.doubleGammaLog (Real.sqrt τ)⁻¹ (Real.sqrt τ)⁻¹ - Real.log (2 * Real.pi) / 2 -
        Real.log τ / 4 := by
  rw [barnesDoubleGammaConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]

/-- Totalized value `Real.barnesDoubleGammaConst τ = 0` for `τ ≤ 0`. -/
theorem barnesDoubleGammaConst_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : barnesDoubleGammaConst τ = 0 := by
  rw [barnesDoubleGammaConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

/-- Normalization `Real.barnesDoubleGammaConst 1 = -log(2π) / 2`. -/
@[simp, grind =]
theorem barnesDoubleGammaConst_one : barnesDoubleGammaConst 1 = -Real.log (2 * Real.pi) / 2 := by
  rw [barnesDoubleGammaConst_of_pos zero_lt_one, Real.sqrt_one, inv_one, Real.log_one,
    show Real.doubleGammaLog 1 1 = 0 by
      simpa [Real.doubleGammaQ_one] using Real.doubleGammaLog_half_Q 1]
  ring

end Real

namespace Complex

/-- Normalized complex Barnes double gamma function `G(z; τ)` (`τ > 0`; `0` for `τ ≤ 0`). -/
noncomputable def barnesDoubleGamma (τ : ℝ) (z : ℂ) : ℂ :=
  if 0 < τ then
    Complex.exp (((Real.barnesDoubleGammaConst τ : ℝ) : ℂ) +
        ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * z +
        ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * z ^ 2) *
      (Complex.doubleGamma (Real.sqrt τ)⁻¹ ((Real.sqrt τ : ℂ)⁻¹ * z))⁻¹
  else 0

/-- Definitional unfolding of `Complex.barnesDoubleGamma`. -/
theorem barnesDoubleGamma_def (τ : ℝ) (z : ℂ) :
    barnesDoubleGamma τ z =
      if 0 < τ then
        Complex.exp (((Real.barnesDoubleGammaConst τ : ℝ) : ℂ) +
            ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * z +
            ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * z ^ 2) *
          (Complex.doubleGamma (Real.sqrt τ)⁻¹ ((Real.sqrt τ : ℂ)⁻¹ * z))⁻¹
      else 0 := by rfl

/-- Explicit formula for `Complex.barnesDoubleGamma τ z` when `0 < τ`. -/
theorem barnesDoubleGamma_of_pos {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    barnesDoubleGamma τ z =
      Complex.exp (((Real.barnesDoubleGammaConst τ : ℝ) : ℂ) +
          ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * z +
          ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * z ^ 2) *
        (Complex.doubleGamma (Real.sqrt τ)⁻¹ ((Real.sqrt τ : ℂ)⁻¹ * z))⁻¹ := by
  rw [barnesDoubleGamma_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]

/-- Totalized value `Complex.barnesDoubleGamma τ z = 0` for `τ ≤ 0`. -/
theorem barnesDoubleGamma_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (z : ℂ) : barnesDoubleGamma τ z = 0 := by
  rw [barnesDoubleGamma_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

private noncomputable def barnesQuadPoly (τ : ℝ) (z : ℂ) : ℂ :=
  ((Real.barnesDoubleGammaConst τ : ℝ) : ℂ) + ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * z +
    ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * z ^ 2

private theorem barnesDoubleGamma_eq_poly {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    barnesDoubleGamma τ z =
      Complex.exp (barnesQuadPoly τ z) *
        (Complex.doubleGamma (Real.sqrt τ)⁻¹ ((Real.sqrt τ : ℂ)⁻¹ * z))⁻¹ :=
  barnesDoubleGamma_of_pos hτ z

private theorem barnesDoubleGamma_poly_one {τ : ℝ} (hτ : 0 < τ) :
    Real.barnesDoubleGammaConst τ + Real.barnesDoubleGammaLin τ + Real.barnesDoubleGammaQuad τ =
      Real.doubleGammaLog (Real.sqrt τ)⁻¹ (Real.sqrt τ)⁻¹ := by
  rw [Real.barnesDoubleGammaConst_of_pos hτ, Real.barnesDoubleGammaLin_def,
    Real.barnesDoubleGammaQuad_def]
  field_simp [hτ.ne']; ring

/-- Normalization `G(1; τ) = 1` for every `τ > 0`. -/
@[simp, grind =]
theorem barnesDoubleGamma_one_arg {τ : ℝ} (hτ : 0 < τ) : barnesDoubleGamma τ 1 = 1 := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  rw [barnesDoubleGamma_of_pos hτ]
  simp only [one_pow, mul_one]
  have hexp : ((Real.barnesDoubleGammaConst τ : ℝ) : ℂ) +
      ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) + ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) =
      Complex.doubleGammaLog (Real.sqrt τ)⁻¹ (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.doubleGammaLog_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_add,
      barnesDoubleGamma_poly_one hτ]
  have hre : 0 < (((Real.sqrt τ)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hb
  rw [hexp, show (Real.sqrt τ : ℂ)⁻¹ = (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv],
    Complex.doubleGamma_eq_exp_doubleGammaLog hb hre, ← Complex.exp_neg, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero]

private theorem barnesDoubleGamma_ofReal_eq_of_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    barnesDoubleGamma τ (x : ℂ) =
      ((Real.exp (Real.barnesDoubleGammaConst τ + Real.barnesDoubleGammaLin τ * x +
          Real.barnesDoubleGammaQuad τ * x ^ 2) *
        (Real.doubleGamma (Real.sqrt τ)⁻¹ ((Real.sqrt τ)⁻¹ * x))⁻¹ : ℝ) : ℂ) := by
  rw [barnesDoubleGamma_of_pos hτ,
    show (Real.sqrt τ : ℂ)⁻¹ * (x : ℂ) = (((Real.sqrt τ)⁻¹ * x : ℝ) : ℂ) by push_cast; rfl,
    ← Real.doubleGamma_ofReal]
  push_cast; rfl

end Complex

namespace Real

/-- Real normalized Barnes double gamma function `G(x; τ)` (`τ > 0`; `0` for `τ ≤ 0`). -/
noncomputable def barnesDoubleGamma (τ x : ℝ) : ℝ := (Complex.barnesDoubleGamma τ (x : ℂ)).re

/-- Definitional unfolding of `Real.barnesDoubleGamma`. -/
theorem barnesDoubleGamma_def (τ x : ℝ) :
    barnesDoubleGamma τ x = (Complex.barnesDoubleGamma τ (x : ℂ)).re := by rfl

/-- Totalized value `Real.barnesDoubleGamma τ x = 0` for `τ ≤ 0`. -/
theorem barnesDoubleGamma_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (x : ℝ) : barnesDoubleGamma τ x = 0 := by
  rw [barnesDoubleGamma_def, Complex.barnesDoubleGamma_of_nonpos hτ, Complex.zero_re]

/-- Normalization `Real.barnesDoubleGamma τ 1 = 1` for `τ > 0`. -/
@[simp, grind =]
theorem barnesDoubleGamma_one_arg {τ : ℝ} (hτ : 0 < τ) : barnesDoubleGamma τ 1 = 1 := by
  rw [barnesDoubleGamma_def, Complex.ofReal_one, Complex.barnesDoubleGamma_one_arg hτ,
    Complex.one_re]

/-- Strict positivity `0 < Real.barnesDoubleGamma τ x` for `τ > 0` and `x > 0`. -/
theorem barnesDoubleGamma_pos {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    0 < barnesDoubleGamma τ x := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  rw [barnesDoubleGamma_def, Complex.barnesDoubleGamma_ofReal_eq_of_pos hτ x, Complex.ofReal_re]
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.doubleGamma_pos hb (mul_pos hb hx)))

end Real

/-! ### Real-complex compatibility and conjugation symmetry -/

namespace Complex

/-- Compatibility `(Real.barnesDoubleGamma τ x : ℂ) = Complex.barnesDoubleGamma τ x`. -/
theorem barnesDoubleGamma_ofReal (τ x : ℝ) :
    (Real.barnesDoubleGamma τ x : ℂ) = barnesDoubleGamma τ (x : ℂ) := by
  rw [Real.barnesDoubleGamma_def]
  by_cases hτ : 0 < τ
  · rw [barnesDoubleGamma_ofReal_eq_of_pos hτ x, Complex.ofReal_re]
  · rw [barnesDoubleGamma_of_nonpos (not_lt.mp hτ), Complex.zero_re, Complex.ofReal_zero]

/-- Conjugation symmetry `doubleGammaLog b (conj z) = conj (doubleGammaLog b z)`. -/
theorem doubleGammaLog_conj (b : ℝ) (z : ℂ) :
    doubleGammaLog b (starRingEnd ℂ z) = starRingEnd ℂ (doubleGammaLog b z) := by
  simp only [doubleGammaLog_def, Complex.conj_re]
  split_ifs with h
  · conv_rhs => rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [doubleGammaIntegrand_def, Complex.conjCLE_apply, map_mul, map_div₀, map_sub,
      map_add, map_pow, map_inv₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      ← Complex.exp_conj, doubleGammaQ_def]
  · simp

/-- Conjugation symmetry of `Complex.doubleGammaShiftFactor` for `0 < b`. -/
theorem doubleGammaShiftFactor_conj {b : ℝ} (hb : 0 < b) (z : ℂ) :
    doubleGammaShiftFactor b (starRingEnd ℂ z) = starRingEnd ℂ (doubleGammaShiftFactor b z) := by
  have hpi_arg : (2 * Real.pi : ℂ).arg ≠ Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have hb_arg : (b : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_ne_zero.symm
  rw [doubleGammaShiftFactor_def, doubleGammaShiftFactor_def, map_mul, map_mul]
  have h1 : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) := by
    have hc := Complex.cpow_conj (2 * Real.pi : ℂ) (-(1 / 2 : ℂ)) hpi_arg
    rwa [show starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) by
      rw [map_neg, map_div₀, map_one, map_ofNat],
      show starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) by
      rw [map_mul, map_ofNat, Complex.conj_ofReal]] at hc
  have h2 : Complex.Gamma ((b : ℂ) * starRingEnd ℂ z) =
      starRingEnd ℂ (Complex.Gamma ((b : ℂ) * z)) := by
    rw [← Complex.Gamma_conj, map_mul, Complex.conj_ofReal]
  have h3 : (b : ℂ) ^ (-(b : ℂ) * starRingEnd ℂ z + 1 / 2) =
      starRingEnd ℂ ((b : ℂ) ^ (-(b : ℂ) * z + 1 / 2)) := by
    have hpow := Complex.cpow_conj (b : ℂ) (-(b : ℂ) * z + 1 / 2) hb_arg
    rwa [Complex.conj_ofReal, show starRingEnd ℂ (-(b : ℂ) * z + 1 / 2) =
      -(b : ℂ) * starRingEnd ℂ z + 1 / 2 by
      rw [map_add, map_mul, map_neg, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]] at hpow
  rw [← h1, h2, h3]

/-- Conjugation symmetry `doubleGamma b (conj z) = conj (doubleGamma b z)`. -/
theorem doubleGamma_conj (b : ℝ) (z : ℂ) :
    doubleGamma b (starRingEnd ℂ z) = starRingEnd ℂ (doubleGamma b z) := by
  by_cases hb : 0 < b
  · simp only [doubleGamma_def, hb, ↓reduceIte, Complex.conj_re]
    set n : ℕ := if 0 < z.re then 0 else Nat.floor (-z.re / b) + 1
    rw [map_mul, ← Complex.exp_conj,
      show starRingEnd ℂ z + (n : ℂ) * (b : ℂ) = starRingEnd ℂ (z + (n : ℂ) * (b : ℂ)) by
        simp [Complex.conj_ofReal], doubleGammaLog_conj]
    congr 1; rw [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show starRingEnd ℂ z + (k : ℂ) * (b : ℂ) = starRingEnd ℂ (z + (k : ℂ) * (b : ℂ)) by
        simp [Complex.conj_ofReal], doubleGammaShiftFactor_conj hb]
  · simp [doubleGamma_def, hb]

/-- Conjugation symmetry `barnesDoubleGamma τ (conj z) = conj (barnesDoubleGamma τ z)`. -/
theorem barnesDoubleGamma_conj (τ : ℝ) (z : ℂ) :
    barnesDoubleGamma τ (starRingEnd ℂ z) = starRingEnd ℂ (barnesDoubleGamma τ z) := by
  by_cases hτ : 0 < τ
  · rw [barnesDoubleGamma_eq_poly hτ, barnesDoubleGamma_eq_poly hτ, map_mul, map_inv₀,
      ← Complex.exp_conj,
      show barnesQuadPoly τ (starRingEnd ℂ z) = starRingEnd ℂ (barnesQuadPoly τ z) by
        simp [barnesQuadPoly, Complex.conj_ofReal],
      show (Real.sqrt τ : ℂ)⁻¹ * starRingEnd ℂ z =
        starRingEnd ℂ ((Real.sqrt τ : ℂ)⁻¹ * z) by simp [Complex.conj_ofReal],
      doubleGamma_conj]
  · simp [barnesDoubleGamma_of_nonpos (not_lt.mp hτ)]

/-! ### Entireness and exact zero locus -/

private theorem differentiable_inv_doubleGammaShiftFactor {b : ℝ} (hb : 0 < b) :
    Differentiable ℂ (fun w : ℂ ↦ (doubleGammaShiftFactor b w)⁻¹) := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have heq : (fun w : ℂ ↦ (doubleGammaShiftFactor b w)⁻¹) = fun w : ℂ ↦
      ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹ * (Complex.Gamma ((b : ℂ) * w))⁻¹ *
        Complex.exp (-(Complex.log (b : ℂ) * (-(b : ℂ) * w + 1 / 2))) := by
    ext w; rw [doubleGammaShiftFactor_def, Complex.cpow_def_of_ne_zero hbC]
    simp only [mul_inv, ← Complex.exp_neg]
  rw [heq]
  have h1 : Differentiable ℂ (fun w : ℂ ↦ (Complex.Gamma ((b : ℂ) * w))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_const _).mul differentiable_id)
  have h2 : Differentiable ℂ
      (fun w : ℂ ↦ Complex.exp (-(Complex.log (b : ℂ) * (-(b : ℂ) * w + 1 / 2)))) := by fun_prop
  exact ((differentiable_const _).mul h1).mul h2

/-- Entireness of `w ↦ (Complex.doubleGamma b w)⁻¹` on `ℂ` for `0 < b`. -/
theorem differentiable_inv_doubleGamma {b : ℝ} (hb : 0 < b) :
    Differentiable ℂ (fun w : ℂ ↦ (doubleGamma b w)⁻¹) := by
  intro w₀
  let N : ℕ := Nat.floor (max 0 (-w₀.re) / b) + 1
  let U : Set ℂ := {w : ℂ | 0 < (w + (N : ℂ) * (b : ℂ)).re}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
  have hw₀U : w₀ ∈ U := by
    change 0 < (w₀ + (N : ℂ) * (b : ℂ)).re
    have hmul : max 0 (-w₀.re) < (N : ℝ) * b := by
      simpa [N, Nat.cast_add, Nat.cast_one] using
        (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (max 0 (-w₀.re) / b))
    rw [show (w₀ + (N : ℂ) * (b : ℂ)).re = w₀.re + (N : ℝ) * b by simp]
    linarith [le_max_right (0 : ℝ) (-w₀.re)]
  have h_eq : (fun w : ℂ ↦
        Complex.exp (-doubleGammaLog b (w + (N : ℂ) * (b : ℂ))) *
          ∏ k ∈ Finset.range N, (doubleGammaShiftFactor b (w + (k : ℂ) * (b : ℂ)))⁻¹) =ᶠ[𝓝 w₀]
      fun w : ℂ ↦ (doubleGamma b w)⁻¹ := by
    filter_upwards [hU_open.mem_nhds hw₀U] with w hw
    rw [doubleGamma_eq_of_re_pos hb w hw, mul_inv, Complex.exp_neg, Finset.prod_inv_distrib]
  have hlog : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp (-doubleGammaLog b (w + (N : ℂ) * (b : ℂ)))) w₀ :=
    (((differentiableOn_doubleGammaLog hb).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw₀U)).comp w₀
      (differentiableAt_id.add (differentiableAt_const _))).neg.cexp
  have hprod : ∀ n : ℕ, Differentiable ℂ
      (fun w : ℂ ↦ ∏ k ∈ Finset.range n, (doubleGammaShiftFactor b (w + (k : ℂ) * (b : ℂ)))⁻¹) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      simp only [Finset.prod_range_succ]
      exact ih.fun_mul ((differentiable_inv_doubleGammaShiftFactor hb).comp
        (differentiable_id.fun_add (differentiable_const _)))
  exact (hlog.mul (hprod N w₀)).congr_of_eventuallyEq h_eq.symm

/-- Continuity of `w ↦ (Complex.doubleGamma b w)⁻¹` on `ℂ` for `0 < b`. -/
theorem continuous_inv_doubleGamma {b : ℝ} (hb : 0 < b) :
    Continuous (fun w : ℂ ↦ (doubleGamma b w)⁻¹) :=
  (differentiable_inv_doubleGamma hb).continuous

/-- Entireness of `Complex.barnesDoubleGamma τ` on `ℂ` for `0 < τ`. -/
theorem differentiable_barnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) :
    Differentiable ℂ (barnesDoubleGamma τ) := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  rw [funext (barnesDoubleGamma_eq_poly hτ)]
  have h1 : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (barnesQuadPoly τ z)) := by
    unfold barnesQuadPoly; fun_prop
  exact h1.mul ((differentiable_inv_doubleGamma hb).comp
    ((differentiable_const _).mul differentiable_id))

/-- Continuity of `Complex.barnesDoubleGamma τ` on `ℂ` for every `τ : ℝ`. -/
theorem continuous_barnesDoubleGamma (τ : ℝ) : Continuous (barnesDoubleGamma τ) := by
  by_cases hτ : 0 < τ
  · exact (differentiable_barnesDoubleGamma hτ).continuous
  · rw [show barnesDoubleGamma τ = 0 from funext (barnesDoubleGamma_of_nonpos (not_lt.mp hτ))]
    exact continuous_zero

/-- Exact zero locus of `Complex.doubleGamma b` for `0 < b`. -/
theorem doubleGamma_eq_zero_iff {b : ℝ} (hb : 0 < b) (w : ℂ) :
    doubleGamma b w = 0 ↔ ∃ m n : ℕ, w = -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by
  constructor
  · intro hw; by_contra hneg; push Not at hneg; exact doubleGamma_ne_zero hb hneg hw
  · rintro ⟨m, n, rfl⟩
    let M : ℕ := m + Nat.floor ((n : ℝ) * b⁻¹ / b) + 1
    have hre : 0 < (-(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (M : ℂ) * (b : ℂ)).re := by
      have hm_lt := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one ((n : ℝ) * b⁻¹ / b))
      simp only [sub_re, add_re, mul_re, neg_re, natCast_re, ofReal_re, natCast_im,
        ofReal_im, mul_zero, sub_zero]
      rw [show (M : ℝ) = (m : ℝ) + (Nat.floor ((n : ℝ) * b⁻¹ / b) : ℝ) + 1 by
        dsimp only [M]; push_cast; ring]
      nlinarith
    rw [doubleGamma_eq_of_re_pos hb _ hre]
    have hm_mem : m ∈ Finset.range M := Finset.mem_range.mpr (by dsimp only [M]; omega)
    have hfac : doubleGammaShiftFactor b
        (-(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (m : ℂ) * (b : ℂ)) = 0 := by
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      rw [doubleGammaShiftFactor_def,
        show (b : ℂ) * (-(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (m : ℂ) * (b : ℂ)) =
          -(n : ℂ) by rw [Complex.ofReal_inv]; field_simp [hbC]; ring,
        Complex.Gamma_neg_nat_eq_zero, mul_zero, zero_mul]
    rw [Finset.prod_eq_zero hm_mem hfac, mul_zero]

/-- Exact zero locus `barnesDoubleGamma τ z = 0 ↔ ∃ m n : ℕ, z = -m * τ - n` (`τ > 0`). -/
theorem barnesDoubleGamma_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    barnesDoubleGamma τ z = 0 ↔ ∃ m n : ℕ, z = -(m : ℂ) * (τ : ℂ) - (n : ℂ) := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  have hsqrt_ne : (Real.sqrt τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ.le]
  rw [barnesDoubleGamma_of_pos hτ, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    inv_eq_zero, doubleGamma_eq_zero_iff hb]
  simp only [inv_inv, Complex.ofReal_inv]
  constructor
  · rintro ⟨n, m, hnm⟩
    have hmul := congrArg (fun w ↦ (Real.sqrt τ : ℂ) * w) hnm
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul] at hmul
    exact ⟨m, n, by rw [hmul]; field_simp [hsqrt_ne]; linear_combination -(m : ℂ) * hsq⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp [hsqrt_ne]; linear_combination -(m : ℂ) * hsq.symm⟩

/-- Nonvanishing of `Complex.barnesDoubleGamma τ z` outside `-ℕ * τ - ℕ` (`τ > 0`). -/
theorem barnesDoubleGamma_ne_zero {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : ∀ m n : ℕ, z ≠ -(m : ℂ) * (τ : ℂ) - (n : ℂ)) : barnesDoubleGamma τ z ≠ 0 := by
  intro h0; obtain ⟨m, n, h⟩ := (barnesDoubleGamma_eq_zero_iff hτ z).mp h0; exact hz m n h

/-- Nonvanishing of `Complex.barnesDoubleGamma τ z` on `slitPlane` (`τ > 0`). -/
theorem barnesDoubleGamma_ne_zero_of_mem_slitPlane {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ∈ slitPlane) : barnesDoubleGamma τ z ≠ 0 := by
  refine barnesDoubleGamma_ne_zero hτ fun m n h ↦ ?_
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · have hr := congrArg Complex.re h
    simp only [sub_re, mul_re, neg_re, natCast_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hr
    have hnn : 0 ≤ (m : ℝ) * τ + (n : ℝ) := by positivity
    linarith
  · have hi := congrArg Complex.im h
    simp only [sub_im, mul_im, neg_im, natCast_im, ofReal_re, neg_zero, zero_mul, neg_re,
      natCast_re, ofReal_im, mul_zero, add_zero, sub_self] at hi
    exact him hi

/-- Nonvanishing of `Complex.barnesDoubleGamma τ z` on `{0 < z.re}` (`τ > 0`). -/
theorem barnesDoubleGamma_ne_zero_of_re_pos {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : 0 < z.re) :
    barnesDoubleGamma τ z ≠ 0 :=
  barnesDoubleGamma_ne_zero_of_mem_slitPlane hτ (Complex.mem_slitPlane_iff.mpr (Or.inl hz))

/-- Downward closure of zeros: if `G(z; τ) ≠ 0`, then `G(z + 1; τ) ≠ 0` (`τ > 0`). -/
theorem barnesDoubleGamma_add_one_ne_zero_of_ne_zero {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : barnesDoubleGamma τ z ≠ 0) : barnesDoubleGamma τ (z + 1) ≠ 0 := by
  intro h0
  obtain ⟨m, n, h⟩ := (barnesDoubleGamma_eq_zero_iff hτ (z + 1)).mp h0
  exact hz ((barnesDoubleGamma_eq_zero_iff hτ z).mpr ⟨m, n + 1, by push_cast; linear_combination h⟩)

/-- Downward closure of zeros: if `G(z; τ) ≠ 0`, then `G(z + τ; τ) ≠ 0` (`τ > 0`). -/
theorem barnesDoubleGamma_add_tau_ne_zero_of_ne_zero {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : barnesDoubleGamma τ z ≠ 0) : barnesDoubleGamma τ (z + (τ : ℂ)) ≠ 0 := by
  intro h0
  obtain ⟨m, n, h⟩ := (barnesDoubleGamma_eq_zero_iff hτ (z + (τ : ℂ))).mp h0
  exact hz ((barnesDoubleGamma_eq_zero_iff hτ z).mpr ⟨m + 1, n, by push_cast; linear_combination h⟩)

/-- Zero value `Complex.barnesDoubleGamma τ 0 = 0` for every `τ : ℝ`. -/
@[simp, grind =]
theorem barnesDoubleGamma_zero (τ : ℝ) : barnesDoubleGamma τ 0 = 0 := by
  by_cases hτ : 0 < τ
  · exact (barnesDoubleGamma_eq_zero_iff hτ 0).mpr ⟨0, 0, by simp⟩
  · exact barnesDoubleGamma_of_nonpos (not_lt.mp hτ) 0

/-! ### Shift functional equations, modular transformation, and contiguous ratios -/

private theorem inv_eq_mul_inv_of_eq_mul {a d c : ℂ} (hc : c ≠ 0) (h : a = d * c) :
    d⁻¹ = c * a⁻¹ := by
  rw [h, mul_inv]; calc d⁻¹ = d⁻¹ * (c * c⁻¹) := by rw [mul_inv_cancel₀ hc, mul_one]
    _ = c * (d⁻¹ * c⁻¹) := by ring

private theorem nonpole_of_re_pos {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : 0 < w.re) (m : ℕ) :
    w ≠ -(m : ℂ) * (τ : ℂ) := by
  intro hm; have hr := congrArg Complex.re hm
  simp only [mul_re, neg_re, natCast_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hr
  have hnn : 0 ≤ (m : ℝ) * τ := by positivity
  linarith

/-- Shift functional equation `G(z + 1; τ) = Γ(z / τ) G(z; τ)` for `τ > 0` and `z ∉ -ℕ * τ`. -/
theorem barnesDoubleGamma_add_one {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ) * (τ : ℂ)) :
    barnesDoubleGamma τ (z + 1) = Complex.Gamma (z / (τ : ℂ)) * barnesDoubleGamma τ z := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  have hsqrt_ne : (Real.sqrt τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ.le]
  let b : ℝ := (Real.sqrt τ)⁻¹
  let w : ℂ := (Real.sqrt τ : ℂ)⁻¹ * z
  have hw_shift : (Real.sqrt τ : ℂ)⁻¹ * (z + 1) = w + (b : ℂ) := by
    dsimp only [w, b]; rw [Complex.ofReal_inv]; ring
  have hbw : (b : ℂ) * w = z / (τ : ℂ) := by
    dsimp only [w, b]; rw [Complex.ofReal_inv, ← hsq]; field_simp [hsqrt_ne]
  have hS_ne : doubleGammaShiftFactor b w ≠ 0 := by
    refine doubleGammaShiftFactor_ne_zero hb fun m hm ↦ hz m ?_
    have hmul := congrArg (fun u ↦ (Real.sqrt τ : ℂ) * u) hm; dsimp only [w, b] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, Complex.ofReal_inv, inv_inv] at hmul
    linear_combination hmul - (m : ℂ) * hsq
  have hinv_eq := inv_eq_mul_inv_of_eq_mul hS_ne (doubleGamma_eq_mul_shift hb w)
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hshift_exp : Complex.exp (((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) +
        ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * (2 * z + 1)) *
      doubleGammaShiftFactor b w = Complex.Gamma (z / (τ : ℂ)) := by
    rw [doubleGammaShiftFactor_def, neg_mul, hbw, Complex.cpow_def_of_ne_zero hpiC,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi), ← Complex.ofReal_log hb.le,
      show Real.log b = -(1 / 2 : ℝ) * Real.log τ by
        dsimp only [b]; rw [Real.log_inv, Real.log_sqrt hτ.le]; ring]
    have hexp_zero : Complex.exp (((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) +
          ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * (2 * z + 1)) *
        Complex.exp ((Real.log (2 * Real.pi) : ℂ) * -(1 / 2 : ℂ)) *
        Complex.exp ((-(1 / 2 : ℝ) * Real.log τ : ℝ) * (-(z / (τ : ℂ)) + 1 / 2)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; convert Complex.exp_zero
      rw [Real.barnesDoubleGammaLin_def, Real.barnesDoubleGammaQuad_def]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']; ring
    linear_combination Complex.Gamma (z / (τ : ℂ)) * hexp_zero
  rw [barnesDoubleGamma_eq_poly hτ, barnesDoubleGamma_eq_poly hτ, hw_shift,
    show barnesQuadPoly τ (z + 1) = (((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) +
      ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * (2 * z + 1)) + barnesQuadPoly τ z by
      unfold barnesQuadPoly; ring,
    Complex.exp_add, hinv_eq, mul_mul_mul_comm, hshift_exp]

/-- Value `G(2; τ) = Γ(τ⁻¹)` for `τ > 0`. -/
theorem barnesDoubleGamma_two_arg {τ : ℝ} (hτ : 0 < τ) :
    barnesDoubleGamma τ 2 = Complex.Gamma ((τ : ℂ)⁻¹) := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num,
    barnesDoubleGamma_add_one hτ (nonpole_of_re_pos hτ (by simp)),
    barnesDoubleGamma_one_arg hτ, one_div, mul_one]

/-- Shift functional equation `G(z + τ; τ) = (2π)^((τ - 1)/2) τ^(-z + 1/2) Γ(z) G(z; τ)`
for `τ > 0` and `z ∉ -ℕ`. -/
theorem barnesDoubleGamma_add_tau {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    barnesDoubleGamma τ (z + (τ : ℂ)) =
      (2 * Real.pi : ℂ) ^ (((τ : ℂ) - 1) / 2) * (τ : ℂ) ^ (-z + 1 / 2) *
        Complex.Gamma z * barnesDoubleGamma τ z := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  have hbi : 0 < ((Real.sqrt τ)⁻¹)⁻¹ := inv_pos.mpr hb
  have hsqrt_ne : (Real.sqrt τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ.le]
  let b : ℝ := (Real.sqrt τ)⁻¹
  let w : ℂ := (Real.sqrt τ : ℂ)⁻¹ * z
  have hw_shift : (Real.sqrt τ : ℂ)⁻¹ * (z + (τ : ℂ)) = w + ((b⁻¹ : ℝ) : ℂ) := by
    dsimp only [w, b]; rw [inv_inv, ← hsq]; field_simp [hsqrt_ne]
  have hbiw : ((b⁻¹ : ℝ) : ℂ) * w = z := by
    dsimp only [w, b]; rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hS_ne : doubleGammaShiftFactor b⁻¹ w ≠ 0 := by
    refine doubleGammaShiftFactor_ne_zero hbi fun n hn ↦ hz n ?_
    have hmul := congrArg (fun u ↦ ((b⁻¹ : ℝ) : ℂ) * u) hn; rw [hbiw] at hmul
    dsimp only [b] at hmul; rw [inv_inv] at hmul; rw [hmul]; field_simp [hsqrt_ne]
  have hinv_eq := inv_eq_mul_inv_of_eq_mul hS_ne (doubleGamma_eq_mul_shift_inv hb w)
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hshift_exp : Complex.exp (((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * (τ : ℂ) +
        ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * (2 * (τ : ℂ) * z + (τ : ℂ) ^ 2)) *
      doubleGammaShiftFactor b⁻¹ w =
      (2 * Real.pi : ℂ) ^ (((τ : ℂ) - 1) / 2) * (τ : ℂ) ^ (-z + 1 / 2) * Complex.Gamma z := by
    rw [doubleGammaShiftFactor_def, neg_mul, hbiw, Complex.cpow_def_of_ne_zero hpiC,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hbi.ne'),
      Complex.cpow_def_of_ne_zero hpiC, Complex.cpow_def_of_ne_zero hτC,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi), ← Complex.ofReal_log hbi.le,
      ← Complex.ofReal_log hτ.le, show Real.log b⁻¹ = (1 / 2 : ℝ) * Real.log τ by
        dsimp only [b]; rw [inv_inv, Real.log_sqrt hτ.le]; ring]
    have hexp_eq : Complex.exp (((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * (τ : ℂ) +
          ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * (2 * (τ : ℂ) * z + (τ : ℂ) ^ 2)) *
        Complex.exp ((Real.log (2 * Real.pi) : ℂ) * -(1 / 2 : ℂ)) *
        Complex.exp (((1 / 2 : ℝ) * Real.log τ : ℝ) * (-z + 1 / 2)) =
        Complex.exp ((Real.log (2 * Real.pi) : ℂ) * (((τ : ℂ) - 1) / 2)) *
          Complex.exp ((Real.log τ : ℂ) * (-z + 1 / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [Real.barnesDoubleGammaLin_def, Real.barnesDoubleGammaQuad_def]
      push_cast; field_simp [hτC]; ring
    linear_combination Complex.Gamma z * hexp_eq
  rw [barnesDoubleGamma_eq_poly hτ, barnesDoubleGamma_eq_poly hτ, hw_shift,
    show barnesQuadPoly τ (z + (τ : ℂ)) = (((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * (τ : ℂ) +
      ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * (2 * (τ : ℂ) * z + (τ : ℂ) ^ 2)) +
      barnesQuadPoly τ z by unfold barnesQuadPoly; ring,
    Complex.exp_add, hinv_eq, mul_mul_mul_comm, hshift_exp]

/-- Iterated integer-shift functional equation for `G(z + k; τ)` (`τ > 0`). -/
theorem barnesDoubleGamma_add_nat {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (k : ℕ)
    (hz : ∀ j ∈ Finset.range k, ∀ m : ℕ, z + (j : ℂ) ≠ -(m : ℂ) * (τ : ℂ)) :
    barnesDoubleGamma τ (z + (k : ℂ)) =
      barnesDoubleGamma τ z * ∏ j ∈ Finset.range k, Complex.Gamma ((z + (j : ℂ)) / (τ : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc,
      barnesDoubleGamma_add_one hτ (hz k (Finset.mem_range.mpr (Nat.lt_succ_self k))),
      ih fun j hj ↦ hz j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))),
      Finset.prod_range_succ]
    ring

/-- Modular transformation relating `G(z; τ)` and `G(z / τ; τ⁻¹)` for `τ > 0`. -/
theorem barnesDoubleGamma_modular {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    barnesDoubleGamma τ z =
      (2 * Real.pi : ℂ) ^ (z / (2 * (τ : ℂ)) * ((τ : ℂ) - 1)) *
        (τ : ℂ) ^ ((z - z ^ 2) / (2 * (τ : ℂ)) + z / 2 - 1) *
        barnesDoubleGamma τ⁻¹ (z / (τ : ℂ)) := by
  have hτi : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  let b : ℝ := (Real.sqrt τ)⁻¹
  have hsqrt_inv_inv : (Real.sqrt τ⁻¹)⁻¹ = b⁻¹ := by rw [Real.sqrt_inv]
  have hdg_eq : (doubleGamma (Real.sqrt τ⁻¹)⁻¹ ((Real.sqrt τ⁻¹ : ℂ)⁻¹ * (z / (τ : ℂ))))⁻¹ =
      (doubleGamma b ((Real.sqrt τ : ℂ)⁻¹ * z))⁻¹ := by
    have hsqrt_ne : (Real.sqrt τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
    have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ.le]
    rw [hsqrt_inv_inv, show (Real.sqrt τ⁻¹ : ℂ)⁻¹ * (z / (τ : ℂ)) = (Real.sqrt τ : ℂ)⁻¹ * z by
      rw [Real.sqrt_inv, Complex.ofReal_inv, inv_inv, ← hsq]; field_simp [hsqrt_ne],
      doubleGamma_inv]
  have hlog_rel : Real.doubleGammaLog b b - Real.doubleGammaLog b b⁻¹ =
      -(1 / 2 : ℝ) * Real.log τ := by
    have h1 := Complex.doubleGamma_b_inv_eq (b := b) hb
    have hb_re : 0 < ((b : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hb
    have hbi_re : 0 < ((b⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact inv_pos.mpr hb
    rw [Complex.doubleGamma_eq_exp_doubleGammaLog hb hbi_re,
      Complex.doubleGamma_eq_exp_doubleGammaLog hb hb_re, Complex.doubleGammaLog_ofReal,
      Complex.doubleGammaLog_ofReal, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_div] at h1
    have hR := congrArg Real.log (Complex.ofReal_injective h1)
    rw [Real.log_div (Real.exp_pos _).ne' hb.ne', Real.log_exp, Real.log_exp] at hR
    linarith [show Real.log b = -(1 / 2 : ℝ) * Real.log τ by
      dsimp only [b]; rw [Real.log_inv, Real.log_sqrt hτ.le]; ring]
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hexp_ratio : Complex.exp (barnesQuadPoly τ z) =
      (2 * Real.pi : ℂ) ^ (z / (2 * (τ : ℂ)) * ((τ : ℂ) - 1)) *
        (τ : ℂ) ^ ((z - z ^ 2) / (2 * (τ : ℂ)) + z / 2 - 1) *
        Complex.exp (barnesQuadPoly τ⁻¹ (z / (τ : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hpiC, Complex.cpow_def_of_ne_zero hτC,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi),
      ← Complex.ofReal_log hτ.le, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    unfold barnesQuadPoly
    rw [Real.barnesDoubleGammaConst_of_pos hτ, Real.barnesDoubleGammaConst_of_pos hτi,
      show Real.doubleGammaLog (Real.sqrt τ⁻¹)⁻¹ (Real.sqrt τ⁻¹)⁻¹ =
        Real.doubleGammaLog (Real.sqrt τ)⁻¹ (Real.sqrt τ)⁻¹ + (1 / 2 : ℝ) * Real.log τ by
        rw [hsqrt_inv_inv, Real.doubleGammaLog_inv b b⁻¹]; dsimp only [b]; linarith,
      Real.barnesDoubleGammaLin_def, Real.barnesDoubleGammaLin_def,
      Real.barnesDoubleGammaQuad_def, Real.barnesDoubleGammaQuad_def, Real.log_inv, inv_inv]
    push_cast; field_simp [hτC]; ring
  rw [barnesDoubleGamma_eq_poly hτ, barnesDoubleGamma_eq_poly hτi, hdg_eq, hexp_ratio]; ring

/-- Cleared-denominator contiguous ratio identity
`z * G(z + 1; τ) * G(z + τ; τ) = τ * G(z; τ) * G(z + 1 + τ; τ)` for all `z ∈ ℂ` (`τ > 0`). -/
theorem mul_barnesDoubleGamma_add_one_add_tau {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    z * barnesDoubleGamma τ (z + 1) * barnesDoubleGamma τ (z + (τ : ℂ)) =
      (τ : ℂ) * barnesDoubleGamma τ z * barnesDoubleGamma τ (z + 1 + (τ : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ w * barnesDoubleGamma τ (w + 1) * barnesDoubleGamma τ (w + (τ : ℂ))
  let g : ℂ → ℂ := fun w ↦ (τ : ℂ) * barnesDoubleGamma τ w * barnesDoubleGamma τ (w + 1 + (τ : ℂ))
  have hd := differentiable_barnesDoubleGamma hτ
  have hf : AnalyticOnNhd ℂ f univ :=
    (by fun_prop : Differentiable ℂ f).differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ g univ :=
    (by fun_prop : Differentiable ℂ g).differentiableOn.analyticOnNhd isOpen_univ
  have hev : ∀ᶠ w in 𝓝[≠] (1 : ℂ), f w = g w := by
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < (1 : ℂ).re by simp))] with w hw
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hwt_re : 0 < (w + (τ : ℂ)).re := by rw [add_re, ofReal_re]; linarith
    dsimp only [f, g]
    rw [barnesDoubleGamma_add_one hτ (nonpole_of_re_pos hτ hw),
      show w + 1 + (τ : ℂ) = w + (τ : ℂ) + 1 by ring,
      barnesDoubleGamma_add_one hτ (nonpole_of_re_pos hτ hwt_re),
      show (w + (τ : ℂ)) / (τ : ℂ) = w / (τ : ℂ) + 1 by field_simp [hτC],
      Complex.Gamma_add_one (w / (τ : ℂ)) (div_ne_zero hw0 hτC)]
    field_simp [hτC]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ (mem_univ (1 : ℂ))
    hev.frequently (mem_univ z)

/-- Divided contiguous ratio identity
`z / G(z; τ) = τ * G(z + 1 + τ; τ) / (G(z + 1; τ) * G(z + τ; τ))` when `G(z; τ) ≠ 0` (`τ > 0`). -/
theorem div_barnesDoubleGamma_add_one_add_tau {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : barnesDoubleGamma τ z ≠ 0) :
    z / barnesDoubleGamma τ z =
      (τ : ℂ) * barnesDoubleGamma τ (z + 1 + (τ : ℂ)) /
        (barnesDoubleGamma τ (z + 1) * barnesDoubleGamma τ (z + (τ : ℂ))) := by
  rw [div_eq_div_iff hz (mul_ne_zero (barnesDoubleGamma_add_one_ne_zero_of_ne_zero hτ hz)
    (barnesDoubleGamma_add_tau_ne_zero_of_ne_zero hτ hz))]
  linear_combination mul_barnesDoubleGamma_add_one_add_tau hτ z

/-- Cleared identity `(z - 1) * G(z; τ) * G(z - 1 + τ; τ) = τ * G(z - 1; τ) * G(z + τ; τ)`. -/
theorem mul_sub_one_barnesDoubleGamma_mul {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    (z - 1) * barnesDoubleGamma τ z * barnesDoubleGamma τ (z - 1 + (τ : ℂ)) =
      (τ : ℂ) * barnesDoubleGamma τ (z - 1) * barnesDoubleGamma τ (z + (τ : ℂ)) := by
  simpa only [sub_add_cancel] using mul_barnesDoubleGamma_add_one_add_tau hτ (z - 1)

/-- Contiguous ratio `(z - 1) * G(z; τ) = τ * G(z - 1; τ) * G(z + τ; τ) / G(z - 1 + τ; τ)`. -/
theorem mul_sub_one_barnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : barnesDoubleGamma τ (z - 1 + (τ : ℂ)) ≠ 0) :
    (z - 1) * barnesDoubleGamma τ z =
      (τ : ℂ) * barnesDoubleGamma τ (z - 1) * barnesDoubleGamma τ (z + (τ : ℂ)) /
        barnesDoubleGamma τ (z - 1 + (τ : ℂ)) :=
  (eq_div_iff hz).mpr (mul_sub_one_barnesDoubleGamma_mul hτ z)

/-- Cleared identity `(z - τ) * G(z; τ) * G(z + 1 - τ; τ) = τ * G(z + 1; τ) * G(z - τ; τ)`. -/
theorem mul_sub_tau_barnesDoubleGamma_mul {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    (z - (τ : ℂ)) * barnesDoubleGamma τ z * barnesDoubleGamma τ (z + 1 - (τ : ℂ)) =
      (τ : ℂ) * barnesDoubleGamma τ (z + 1) * barnesDoubleGamma τ (z - (τ : ℂ)) := by
  have h := mul_barnesDoubleGamma_add_one_add_tau hτ (z - (τ : ℂ))
  rw [sub_add_cancel, show z - (τ : ℂ) + 1 + (τ : ℂ) = z + 1 by ring,
    show z - (τ : ℂ) + 1 = z + 1 - (τ : ℂ) by ring] at h
  linear_combination h

/-- Contiguous ratio `(z - τ) * G(z; τ) = τ * G(z + 1; τ) * G(z - τ; τ) / G(z + 1 - τ; τ)`. -/
theorem mul_sub_tau_barnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : barnesDoubleGamma τ (z + 1 - (τ : ℂ)) ≠ 0) :
    (z - (τ : ℂ)) * barnesDoubleGamma τ z =
      (τ : ℂ) * barnesDoubleGamma τ (z + 1) * barnesDoubleGamma τ (z - (τ : ℂ)) /
        barnesDoubleGamma τ (z + 1 - (τ : ℂ)) :=
  (eq_div_iff hz).mpr (mul_sub_tau_barnesDoubleGamma_mul hτ z)

end Complex

namespace Real

/-- Continuity of `Real.barnesDoubleGamma τ` on `ℝ` for every `τ : ℝ`. -/
theorem continuous_barnesDoubleGamma (τ : ℝ) : Continuous (barnesDoubleGamma τ) := by
  rw [show barnesDoubleGamma τ = fun x : ℝ ↦ (Complex.barnesDoubleGamma τ (x : ℂ)).re from
    funext (barnesDoubleGamma_def τ)]
  exact Complex.continuous_re.comp
    ((Complex.continuous_barnesDoubleGamma τ).comp Complex.continuous_ofReal)

/-- Zero value `Real.barnesDoubleGamma τ 0 = 0` for every `τ : ℝ`. -/
@[simp, grind =]
theorem barnesDoubleGamma_zero (τ : ℝ) : barnesDoubleGamma τ 0 = 0 := by
  rw [barnesDoubleGamma_def, Complex.ofReal_zero, Complex.barnesDoubleGamma_zero, Complex.zero_re]

/-- Exact zero locus of `Real.barnesDoubleGamma τ` for `τ > 0`. -/
theorem barnesDoubleGamma_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    barnesDoubleGamma τ x = 0 ↔ ∃ m n : ℕ, x = -(m : ℝ) * τ - (n : ℝ) := by
  rw [← Complex.ofReal_eq_zero, Complex.barnesDoubleGamma_ofReal,
    Complex.barnesDoubleGamma_eq_zero_iff hτ]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨m, n, by exact_mod_cast h⟩, fun ⟨m, n, h⟩ ↦ ⟨m, n, by exact_mod_cast h⟩⟩

/-- Nonvanishing of `Real.barnesDoubleGamma τ x` outside `-ℕ * τ - ℕ` for `τ > 0`. -/
theorem barnesDoubleGamma_ne_zero {τ : ℝ} (hτ : 0 < τ) {x : ℝ}
    (hx : ∀ m n : ℕ, x ≠ -(m : ℝ) * τ - (n : ℝ)) : barnesDoubleGamma τ x ≠ 0 := by
  intro h0; obtain ⟨m, n, h⟩ := (barnesDoubleGamma_eq_zero_iff hτ x).mp h0; exact hx m n h

/-- Shift functional equation `G(x + 1; τ) = Γ(x / τ) G(x; τ)` on `ℝ` (`τ > 0`, `x ∉ -ℕ * τ`). -/
theorem barnesDoubleGamma_add_one {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ) * τ) :
    barnesDoubleGamma τ (x + 1) = Real.Gamma (x / τ) * barnesDoubleGamma τ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.barnesDoubleGamma_ofReal, Complex.barnesDoubleGamma_ofReal,
    Complex.ofReal_add, Complex.ofReal_one, ← Complex.Gamma_ofReal, Complex.ofReal_div]
  exact Complex.barnesDoubleGamma_add_one hτ fun m hm ↦ hx m (by exact_mod_cast hm)

/-- Shift functional equation in `τ` on `ℝ` (`τ > 0`, `x ∉ -ℕ`). -/
theorem barnesDoubleGamma_add_tau {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ)) :
    barnesDoubleGamma τ (x + τ) =
      (2 * Real.pi) ^ ((τ - 1) / 2) * τ ^ (-x + 1 / 2) * Real.Gamma x * barnesDoubleGamma τ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.barnesDoubleGamma_ofReal, Complex.barnesDoubleGamma_ofReal, Complex.ofReal_add,
    ← Complex.Gamma_ofReal, Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi),
    Complex.ofReal_cpow hτ.le]
  push_cast; exact Complex.barnesDoubleGamma_add_tau hτ fun n hn ↦ hx n (by exact_mod_cast hn)

/-- Modular transformation relating `Real.barnesDoubleGamma τ x` and `τ⁻¹` (`τ > 0`). -/
theorem barnesDoubleGamma_modular {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    barnesDoubleGamma τ x =
      (2 * Real.pi) ^ (x / (2 * τ) * (τ - 1)) * τ ^ ((x - x ^ 2) / (2 * τ) + x / 2 - 1) *
        barnesDoubleGamma τ⁻¹ (x / τ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.barnesDoubleGamma_ofReal,
    Complex.barnesDoubleGamma_ofReal, Complex.ofReal_div,
    Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi), Complex.ofReal_cpow hτ.le]
  push_cast; exact Complex.barnesDoubleGamma_modular hτ (x : ℂ)

end Real

/-! ### Normalized holomorphic logarithm `Complex.logBarnesDoubleGamma` on `Complex.slitPlane` -/

namespace Complex

private theorem exists_normalized_logBarnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
      EqOn (Complex.exp ∘ L) (barnesDoubleGamma τ) slitPlane ∧ L 1 = 0 := by
  have hsc : IsSimplyConnected slitPlane := by
    let : ContractibleSpace slitPlane :=
      starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, he⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_slitPlane
    (differentiable_barnesDoubleGamma hτ).differentiableOn
    (by rintro ⟨z, hz, h0⟩; exact barnesDoubleGamma_ne_zero_of_mem_slitPlane hτ hz h0)
  have hone : Complex.exp (L 1) = 1 := by
    simpa [barnesDoubleGamma_one_arg hτ] using he one_mem_slitPlane
  refine ⟨fun z ↦ L z - L 1, hL.sub_const _, fun z hz ↦ ?_, sub_self _⟩
  simpa [Complex.exp_sub, hone] using he hz

/-- Normalized holomorphic logarithm of `Complex.barnesDoubleGamma τ` on `Complex.slitPlane`
for `τ > 0`, normalized by `logBarnesDoubleGamma τ 1 = 0` (totalized to `0` for `τ ≤ 0`). -/
noncomputable def logBarnesDoubleGamma (τ : ℝ) (z : ℂ) : ℂ :=
  if hτ : 0 < τ then Classical.choose (exists_normalized_logBarnesDoubleGamma hτ) z else 0

/-- Totalized value `Complex.logBarnesDoubleGamma τ z = 0` for `τ ≤ 0`. -/
theorem logBarnesDoubleGamma_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (z : ℂ) :
    logBarnesDoubleGamma τ z = 0 := by
  have h : ¬ 0 < τ := not_lt.mpr hτ; simp [logBarnesDoubleGamma, h]

private theorem logBarnesDoubleGamma_eq_choose {τ : ℝ} (hτ : 0 < τ) :
    logBarnesDoubleGamma τ = Classical.choose (exists_normalized_logBarnesDoubleGamma hτ) := by
  ext z; simp [logBarnesDoubleGamma, hτ]

/-- `Complex.logBarnesDoubleGamma τ` is complex differentiable on `Complex.slitPlane` (`τ > 0`). -/
theorem differentiableOn_logBarnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) :
    DifferentiableOn ℂ (logBarnesDoubleGamma τ) Complex.slitPlane := by
  rw [logBarnesDoubleGamma_eq_choose hτ]
  exact (Classical.choose_spec (exists_normalized_logBarnesDoubleGamma hτ)).1

/-- `Complex.logBarnesDoubleGamma τ` is analytic at every point of `Complex.slitPlane` (`τ > 0`). -/
theorem analyticOnNhd_logBarnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) :
    AnalyticOnNhd ℂ (logBarnesDoubleGamma τ) Complex.slitPlane :=
  (differentiableOn_logBarnesDoubleGamma hτ).analyticOnNhd isOpen_slitPlane

/-- Exponentiating `Complex.logBarnesDoubleGamma τ` recovers `G(·; τ)` on `Complex.slitPlane`. -/
@[simp]
theorem exp_logBarnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.exp (logBarnesDoubleGamma τ z) = barnesDoubleGamma τ z := by
  rw [logBarnesDoubleGamma_eq_choose hτ]
  exact (Classical.choose_spec (exists_normalized_logBarnesDoubleGamma hτ)).2.1 hz

/-- Normalization `Complex.logBarnesDoubleGamma τ 1 = 0` for every `τ : ℝ`. -/
@[simp, grind =]
theorem logBarnesDoubleGamma_one_arg (τ : ℝ) : logBarnesDoubleGamma τ 1 = 0 := by
  by_cases hτ : 0 < τ
  · rw [logBarnesDoubleGamma_eq_choose hτ]
    exact (Classical.choose_spec (exists_normalized_logBarnesDoubleGamma hτ)).2.2
  · exact logBarnesDoubleGamma_of_nonpos (not_lt.mp hτ) 1

/-- Uniqueness of `Complex.logBarnesDoubleGamma τ` on any open preconnected `U ⊆ Complex.slitPlane`
containing `1` (`τ > 0`). -/
theorem eqOn_logBarnesDoubleGamma_of_isPreconnected {τ : ℝ} (hτ : 0 < τ) {U : Set ℂ}
    (hUo : IsOpen U) (hUp : IsPreconnected U) (hUsub : U ⊆ Complex.slitPlane)
    (h1U : (1 : ℂ) ∈ U) {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L U)
    (he : ∀ z ∈ U, Complex.exp (L z) = barnesDoubleGamma τ z) (h1 : L 1 = 0) :
    Set.EqOn L (logBarnesDoubleGamma τ) U :=
  TauCeti.eqOn_of_eqOn_exp_comp hUo hUp hL ((differentiableOn_logBarnesDoubleGamma hτ).mono hUsub)
    (fun z hz ↦ he z hz) (fun _ hz ↦ exp_logBarnesDoubleGamma hτ (hUsub hz))
    h1U (h1.trans (logBarnesDoubleGamma_one_arg τ).symm)

/-- Uniqueness of the normalized holomorphic logarithm on `Complex.slitPlane` (`τ > 0`). -/
theorem eqOn_logBarnesDoubleGamma {τ : ℝ} (hτ : 0 < τ) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L Complex.slitPlane)
    (he : ∀ z ∈ Complex.slitPlane, Complex.exp (L z) = barnesDoubleGamma τ z) (h1 : L 1 = 0) :
    Set.EqOn L (logBarnesDoubleGamma τ) Complex.slitPlane :=
  eqOn_logBarnesDoubleGamma_of_isPreconnected hτ isOpen_slitPlane
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    Subset.rfl one_mem_slitPlane hL he h1

/-- Compatibility `logBarnesDoubleGamma τ x = Real.log (Real.barnesDoubleGamma τ x)` on `(0, ∞)`. -/
@[simp]
theorem logBarnesDoubleGamma_ofReal {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    logBarnesDoubleGamma τ (x : ℂ) = (Real.log (Real.barnesDoubleGamma τ x) : ℂ) := by
  let d : ℝ → ℂ := fun t ↦
    logBarnesDoubleGamma τ (t : ℂ) - (Real.log (Real.barnesDoubleGamma τ t) : ℂ)
  have hc : ContinuousOn d (Ioi 0) :=
    (((differentiableOn_logBarnesDoubleGamma hτ).continuousOn.comp
      continuous_ofReal.continuousOn (fun t ht ↦ ofReal_mem_slitPlane.mpr ht)).sub
      (continuous_ofReal.comp_continuousOn ((Real.continuous_barnesDoubleGamma τ).continuousOn.log
        fun t ht ↦ (Real.barnesDoubleGamma_pos hτ ht).ne')))
  have he : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (d t) = 1 := fun t ht ↦ by
    have hpos : 0 < Real.barnesDoubleGamma τ t := Real.barnesDoubleGamma_pos hτ ht
    simp only [d, Complex.exp_sub, exp_logBarnesDoubleGamma hτ (ofReal_mem_slitPlane.mpr ht),
      ← Complex.barnesDoubleGamma_ofReal, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_self (ofReal_ne_zero.mpr hpos.ne')]
  have hd : d x = d 1 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_Ioi.image d hc)
      (by rintro _ ⟨t, ht, rfl⟩; exact he t ht) ⟨x, hx, rfl⟩ ⟨1, zero_lt_one, rfl⟩
  exact sub_eq_zero.mp (hd.trans (by simp [d, Real.barnesDoubleGamma_one_arg hτ]))

/-- Real-part identity `(logBarnesDoubleGamma τ z).re = Real.log ‖barnesDoubleGamma τ z‖` on
`Complex.slitPlane` for `τ > 0`. -/
theorem logBarnesDoubleGamma_re {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (logBarnesDoubleGamma τ z).re = Real.log ‖barnesDoubleGamma τ z‖ := by
  rw [← exp_logBarnesDoubleGamma hτ hz, Complex.norm_exp, Real.log_exp]

private theorem mem_slitPlane_conj {z : ℂ} (hz : z ∈ slitPlane) : starRingEnd ℂ z ∈ slitPlane := by
  rcases mem_slitPlane_iff.mp hz with hre | him
  · exact mem_slitPlane_iff.mpr (Or.inl (by simpa using hre))
  · exact mem_slitPlane_iff.mpr (Or.inr (by simpa using him))

/-- Schwarz reflection `logBarnesDoubleGamma τ (conj z) = conj (logBarnesDoubleGamma τ z)` on
`Complex.slitPlane` for `τ > 0`. -/
theorem logBarnesDoubleGamma_conj {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    logBarnesDoubleGamma τ (starRingEnd ℂ z) = starRingEnd ℂ (logBarnesDoubleGamma τ z) := by
  let d : ℂ → ℂ := fun w ↦
    logBarnesDoubleGamma τ (starRingEnd ℂ w) - starRingEnd ℂ (logBarnesDoubleGamma τ w)
  have hf_cont := (differentiableOn_logBarnesDoubleGamma hτ).continuousOn
  have hc : ContinuousOn d slitPlane :=
    (hf_cont.comp Complex.continuous_conj.continuousOn (fun _ hw ↦ mem_slitPlane_conj hw)).sub
      (Complex.continuous_conj.comp_continuousOn hf_cont)
  have he : ∀ w ∈ slitPlane, Complex.exp (d w) = 1 := fun w hw ↦ by
    have hwc : starRingEnd ℂ w ∈ slitPlane := mem_slitPlane_conj hw
    rw [show d w = logBarnesDoubleGamma τ (starRingEnd ℂ w) -
          starRingEnd ℂ (logBarnesDoubleGamma τ w) from rfl,
      Complex.exp_sub, exp_logBarnesDoubleGamma hτ hwc, Complex.exp_conj,
      exp_logBarnesDoubleGamma hτ hw, ← barnesDoubleGamma_conj τ w,
      div_self (barnesDoubleGamma_ne_zero_of_mem_slitPlane hτ hwc)]
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
  have hd : d z = d 1 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (hpre.image d hc)
      (by rintro _ ⟨w, hw, rfl⟩; exact he w hw) ⟨z, hz, rfl⟩ ⟨1, one_mem_slitPlane, rfl⟩
  exact sub_eq_zero.mp (hd.trans (by simp [d]))

/-- Explicit representation of `Complex.logBarnesDoubleGamma τ z` on `{0 < z.re}` (`τ > 0`). -/
theorem logBarnesDoubleGamma_eq_of_re_pos {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : 0 < z.re) :
    logBarnesDoubleGamma τ z =
      ((Real.barnesDoubleGammaConst τ : ℝ) : ℂ) +
        ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ) * z +
        ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ) * z ^ 2 -
        doubleGammaLog (Real.sqrt τ)⁻¹ ((Real.sqrt τ : ℂ)⁻¹ * z) := by
  have hb : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let L : ℂ → ℂ := fun w ↦
    barnesQuadPoly τ w - doubleGammaLog (Real.sqrt τ)⁻¹ ((Real.sqrt τ : ℂ)⁻¹ * w)
  have hre_mul : ∀ w ∈ U, 0 < ((Real.sqrt τ : ℂ)⁻¹ * w).re := fun w (hw : 0 < w.re) ↦ by
    rw [show (Real.sqrt τ : ℂ)⁻¹ = (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv],
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hb hw
  have hL : DifferentiableOn ℂ L U := by
    have hp : DifferentiableOn ℂ (barnesQuadPoly τ) U := by unfold barnesQuadPoly; fun_prop
    exact hp.sub ((differentiableOn_doubleGammaLog hb).comp
      (((differentiable_const _).mul differentiable_id).differentiableOn) hre_mul)
  have he : ∀ w ∈ U, Complex.exp (L w) = barnesDoubleGamma τ w := fun w hw ↦ by
    dsimp only [L]
    rw [Complex.exp_sub, div_eq_mul_inv,
      ← Complex.doubleGamma_eq_exp_doubleGammaLog hb (hre_mul w hw), barnesDoubleGamma_eq_poly hτ]
  have h1 : L 1 = 0 := by
    dsimp only [L, barnesQuadPoly]; simp only [one_pow, mul_one]
    rw [show (Real.sqrt τ : ℂ)⁻¹ = (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv],
      Complex.doubleGammaLog_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_add,
      barnesDoubleGamma_poly_one hτ, sub_self]
  exact (eqOn_logBarnesDoubleGamma_of_isPreconnected hτ
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (fun w hw ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hw)) (by simp) hL he h1 hz).symm

end Complex
