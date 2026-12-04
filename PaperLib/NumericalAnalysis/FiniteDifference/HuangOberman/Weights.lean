/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Huang–Oberman Quadrature Weights for the 1D Fractional Laplacian

Quadrature weights, antiderivatives, integral representations, two-sided algebraic decay bounds,
positivity, summability, and exact total sum for the Huang–Oberman quadratic finite-element
discretization of the one-dimensional fractional Laplacian `(-Δ)^θ` (`0 < θ < 1`).

## Main definitions

* `PaperLib.NumericalAnalysis.huangObermanConst`: 1D fractional Laplacian constant `C_{1, θ}`.
* `PaperLib.NumericalAnalysis.huangObermanKernelG`,
  `PaperLib.NumericalAnalysis.huangObermanKernelGDeriv`,
  `PaperLib.NumericalAnalysis.huangObermanKernelGDeriv2`: successive kernel antiderivatives.
* `PaperLib.NumericalAnalysis.huangObermanUnitWeight`,
  `PaperLib.NumericalAnalysis.huangObermanWeight`: unit-step and scaled quadrature weights.
* `PaperLib.NumericalAnalysis.huangObermanLowerBound`,
  `PaperLib.NumericalAnalysis.huangObermanUpperBound`: decay-bound prefactors.

## Main results

* `PaperLib.NumericalAnalysis.hasDerivAt_huangObermanKernelG`,
  `PaperLib.NumericalAnalysis.hasDerivAt_huangObermanKernelGDeriv`,
  `PaperLib.NumericalAnalysis.hasDerivAt_huangObermanKernelGDeriv2`: derivative identities.
* `PaperLib.NumericalAnalysis.huangObermanUnitWeight_one_eq_integral`,
  `PaperLib.NumericalAnalysis.huangObermanUnitWeight_even_eq_integral`,
  `PaperLib.NumericalAnalysis.huangObermanUnitWeight_odd_eq_integral`,
  `PaperLib.NumericalAnalysis.integral_quadratic_weight_eq_sub_peano`: integral representations.
* `PaperLib.NumericalAnalysis.huangObermanWeight_bounds`,
  `PaperLib.NumericalAnalysis.huangObermanWeight_pos`,
  `PaperLib.NumericalAnalysis.summable_huangObermanWeight`,
  `PaperLib.NumericalAnalysis.hasSum_huangObermanWeight`,
  `PaperLib.NumericalAnalysis.tsum_huangObermanWeight`: positivity, decay bounds, and total sum.

## References

* Yanghong Huang and Adam Oberman, *Numerical Methods for the Fractional Laplacian:
  A Finite Difference-Quadrature Approach*, SIAM J. Numer. Anal. 52 (2014), 3056–3084,
  DOI `10.1137/140954040`.
* Claudia Bucur and Enrico Valdinoci, *Nonlocal Diffusion and Applications*, Springer, 2016,
  DOI `10.1007/978-3-319-28739-3`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, DOI `10.1137/1.9780898717839`.
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis

open scoped Interval

/-! ### 1. Normalization Constant and Kernel Antiderivatives -/

section KernelAntideriv

/-- Normalization constant `C_{1, θ} = 2θ · 2^{2θ - 1} Γ((1 + 2θ)/2) / (π^{1/2} Γ(1 - θ))`
of the one-dimensional fractional Laplacian `(-Δ)^θ`. -/
def huangObermanConst (θ : ℝ) : ℝ :=
  MeasureTheory.fractionalKernelConst 1 (2 * θ)

/-- Definitional formula for `huangObermanConst`. -/
theorem huangObermanConst_def (θ : ℝ) :
    huangObermanConst θ = MeasureTheory.fractionalKernelConst 1 (2 * θ) := by
  rfl

/-- Explicit Gamma-function formula for `huangObermanConst`. -/
theorem huangObermanConst_eq (θ : ℝ) :
    huangObermanConst θ =
      2 * θ * (2 : ℝ) ^ (2 * θ - 1) * Real.Gamma ((1 + 2 * θ) / 2) /
        (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (1 - θ)) := by
  rw [huangObermanConst_def, MeasureTheory.fractionalKernelConst_def]
  simp only [Nat.cast_one]
  ring_nf

/-- For `0 < θ < 1`, `huangObermanConst θ` is strictly positive. -/
theorem huangObermanConst_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < huangObermanConst θ := by
  rw [huangObermanConst_def]
  exact MeasureTheory.fractionalKernelConst_pos 1 (by linarith) (by linarith)

/-- Third antiderivative `G(θ, t)` of `C_{1, θ} t^{-1 - 2θ}` on `(0, ∞)`. -/
def huangObermanKernelG (θ t : ℝ) : ℝ :=
  if 2 * θ = 1 then huangObermanConst θ * (t - t * Real.log t)
  else huangObermanConst θ / ((2 - 2 * θ) * (2 * θ - 1) * (2 * θ)) * t ^ (2 - 2 * θ)

/-- Definitional formula for `huangObermanKernelG`. -/
theorem huangObermanKernelG_def (θ t : ℝ) :
    huangObermanKernelG θ t =
      if 2 * θ = 1 then huangObermanConst θ * (t - t * Real.log t)
      else huangObermanConst θ / ((2 - 2 * θ) * (2 * θ - 1) * (2 * θ)) * t ^ (2 - 2 * θ) := by
  rfl

/-- Second antiderivative `G'(θ, t)` of `C_{1, θ} t^{-1 - 2θ}` on `(0, ∞)`. -/
def huangObermanKernelGDeriv (θ t : ℝ) : ℝ :=
  if 2 * θ = 1 then -huangObermanConst θ * Real.log t
  else huangObermanConst θ / ((2 * θ - 1) * (2 * θ)) * t ^ (1 - 2 * θ)

/-- Definitional formula for `huangObermanKernelGDeriv`. -/
theorem huangObermanKernelGDeriv_def (θ t : ℝ) :
    huangObermanKernelGDeriv θ t =
      if 2 * θ = 1 then -huangObermanConst θ * Real.log t
      else huangObermanConst θ / ((2 * θ - 1) * (2 * θ)) * t ^ (1 - 2 * θ) := by
  rfl

/-- First antiderivative `G''(θ, t)` of `C_{1, θ} t^{-1 - 2θ}` on `(0, ∞)`. -/
def huangObermanKernelGDeriv2 (θ t : ℝ) : ℝ :=
  -(huangObermanConst θ / (2 * θ)) * t ^ (-2 * θ)

/-- Definitional formula for `huangObermanKernelGDeriv2`. -/
theorem huangObermanKernelGDeriv2_def (θ t : ℝ) :
    huangObermanKernelGDeriv2 θ t = -(huangObermanConst θ / (2 * θ)) * t ^ (-2 * θ) := by
  rfl

@[simp, grind =]
theorem huangObermanKernelGDeriv2_one (θ : ℝ) :
    huangObermanKernelGDeriv2 θ 1 = -(huangObermanConst θ / (2 * θ)) := by
  simp [huangObermanKernelGDeriv2_def]

@[simp, grind =]
theorem huangObermanKernelGDeriv_one_half (θ : ℝ) (h : 2 * θ = 1) :
    huangObermanKernelGDeriv θ 1 = 0 := by
  simp [huangObermanKernelGDeriv_def, h]

@[simp, grind =]
theorem huangObermanKernelG_one_half (θ : ℝ) (h : 2 * θ = 1) :
    huangObermanKernelG θ 1 = huangObermanConst θ := by
  simp [huangObermanKernelG_def, h]

/-- Derivative of `huangObermanKernelG θ` on `(0, ∞)` equals `huangObermanKernelGDeriv θ`. -/
theorem hasDerivAt_huangObermanKernelG {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) :
    HasDerivAt (huangObermanKernelG θ) (huangObermanKernelGDeriv θ t) t := by
  rw [show huangObermanKernelG θ = fun s ↦
      if 2 * θ = 1 then huangObermanConst θ * (s - s * Real.log s)
      else huangObermanConst θ / ((2 - 2 * θ) * (2 * θ - 1) * (2 * θ)) * s ^ (2 - 2 * θ) from
    funext (huangObermanKernelG_def θ), huangObermanKernelGDeriv_def]
  split_ifs with hhalf
  · have hd := ((hasDerivAt_id t).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht.ne'))).const_mul (huangObermanConst θ)
    refine hd.congr_deriv ?_
    rw [one_mul, id_eq, mul_inv_cancel₀ ht.ne']
    ring
  · have hd := (Real.hasDerivAt_rpow_const (p := 2 - 2 * θ) (Or.inl ht.ne')).const_mul
      (huangObermanConst θ / ((2 - 2 * θ) * (2 * θ - 1) * (2 * θ)))
    refine hd.congr_deriv ?_
    have h2m : 2 - 2 * θ ≠ 0 := by linarith
    rw [show (2 - 2 * θ) - 1 = 1 - 2 * θ by ring]
    field_simp [h2m]

/-- Derivative of `huangObermanKernelGDeriv θ` on `(0, ∞)` equals `huangObermanKernelGDeriv2 θ`. -/
theorem hasDerivAt_huangObermanKernelGDeriv {θ t : ℝ} (hθ0 : 0 < θ) (ht : 0 < t) :
    HasDerivAt (huangObermanKernelGDeriv θ) (huangObermanKernelGDeriv2 θ t) t := by
  rw [show huangObermanKernelGDeriv θ = fun s ↦
      if 2 * θ = 1 then -huangObermanConst θ * Real.log s
      else huangObermanConst θ / ((2 * θ - 1) * (2 * θ)) * s ^ (1 - 2 * θ) from
    funext (huangObermanKernelGDeriv_def θ), huangObermanKernelGDeriv2_def]
  split_ifs with hhalf
  · refine ((Real.hasDerivAt_log ht.ne').const_mul (-huangObermanConst θ)).congr_deriv ?_
    rw [show (-2 * θ : ℝ) = -1 by linarith, Real.rpow_neg_one, hhalf]
    ring
  · have hd := (Real.hasDerivAt_rpow_const (p := 1 - 2 * θ) (Or.inl ht.ne')).const_mul
      (huangObermanConst θ / ((2 * θ - 1) * (2 * θ)))
    refine hd.congr_deriv ?_
    have h1m : 2 * θ - 1 ≠ 0 := sub_ne_zero.mpr hhalf
    have h2θ : 2 * θ ≠ 0 := by linarith
    rw [show (1 - 2 * θ) - 1 = -2 * θ by ring]
    field_simp [h1m, h2θ]; ring

/-- Derivative of `huangObermanKernelGDeriv2 θ` on `(0, ∞)` equals
`huangObermanConst θ * t ^ (-1 - 2 * θ)`. -/
theorem hasDerivAt_huangObermanKernelGDeriv2 {θ t : ℝ} (hθ0 : 0 < θ) (ht : 0 < t) :
    HasDerivAt (huangObermanKernelGDeriv2 θ) (huangObermanConst θ * t ^ (-1 - 2 * θ)) t := by
  have hfn : huangObermanKernelGDeriv2 θ =
      fun s ↦ -(huangObermanConst θ / (2 * θ)) * s ^ (-2 * θ) :=
    funext (huangObermanKernelGDeriv2_def θ)
  rw [hfn]
  have hd := (Real.hasDerivAt_rpow_const (p := -2 * θ) (Or.inl ht.ne')).const_mul
    (-(huangObermanConst θ / (2 * θ)))
  refine hd.congr_deriv ?_
  have h2θ : 2 * θ ≠ 0 := by linarith
  rw [show -2 * θ - 1 = -1 - 2 * θ by ring]
  field_simp [h2θ]

end KernelAntideriv

/-! ### 2. Unit-Step and Scaled Quadrature Weights -/

section WeightDefs

/-- Unit-step (`h = 1`) Huang–Oberman quadrature weights `w_j` for `j : ℤ`. -/
def huangObermanUnitWeight (θ : ℝ) (j : ℤ) : ℝ :=
  let k := j.natAbs
  if k = 0 then 0
  else if k = 1 then
    huangObermanConst θ / (2 - 2 * θ) - huangObermanKernelGDeriv2 θ 1 -
      (huangObermanKernelGDeriv θ 3 + 3 * huangObermanKernelGDeriv θ 1) / 2 +
      huangObermanKernelG θ 3 - huangObermanKernelG θ 1
  else if Even k then
    2 * (huangObermanKernelGDeriv θ (k + 1) + huangObermanKernelGDeriv θ (k - 1) -
      huangObermanKernelG θ (k + 1) + huangObermanKernelG θ (k - 1))
  else
    -(huangObermanKernelGDeriv θ (k + 2) + 6 * huangObermanKernelGDeriv θ k +
      huangObermanKernelGDeriv θ (k - 2)) / 2 +
      huangObermanKernelG θ (k + 2) - huangObermanKernelG θ (k - 2)

/-- Definitional formula for `huangObermanUnitWeight`. -/
theorem huangObermanUnitWeight_def (θ : ℝ) (j : ℤ) :
    huangObermanUnitWeight θ j =
      let k := j.natAbs
      if k = 0 then 0
      else if k = 1 then
        huangObermanConst θ / (2 - 2 * θ) - huangObermanKernelGDeriv2 θ 1 -
          (huangObermanKernelGDeriv θ 3 + 3 * huangObermanKernelGDeriv θ 1) / 2 +
          huangObermanKernelG θ 3 - huangObermanKernelG θ 1
      else if Even k then
        2 * (huangObermanKernelGDeriv θ (k + 1) + huangObermanKernelGDeriv θ (k - 1) -
          huangObermanKernelG θ (k + 1) + huangObermanKernelG θ (k - 1))
      else
        -(huangObermanKernelGDeriv θ (k + 2) + 6 * huangObermanKernelGDeriv θ k +
          huangObermanKernelGDeriv θ (k - 2)) / 2 +
          huangObermanKernelG θ (k + 2) - huangObermanKernelG θ (k - 2) := by
  rfl

@[simp, grind =]
theorem huangObermanUnitWeight_zero (θ : ℝ) : huangObermanUnitWeight θ 0 = 0 := by
  simp [huangObermanUnitWeight_def]

@[simp, grind =]
theorem huangObermanUnitWeight_neg (θ : ℝ) (j : ℤ) :
    huangObermanUnitWeight θ (-j) = huangObermanUnitWeight θ j := by
  simp [huangObermanUnitWeight_def, Int.natAbs_neg]

/-- Explicit formula for `huangObermanUnitWeight θ 1`. -/
theorem huangObermanUnitWeight_one (θ : ℝ) :
    huangObermanUnitWeight θ 1 =
      huangObermanConst θ / (2 - 2 * θ) - huangObermanKernelGDeriv2 θ 1 -
        (huangObermanKernelGDeriv θ 3 + 3 * huangObermanKernelGDeriv θ 1) / 2 +
        huangObermanKernelG θ 3 - huangObermanKernelG θ 1 := by
  simp [huangObermanUnitWeight_def]

/-- Explicit formula for `huangObermanUnitWeight θ (2 * m)` when `1 ≤ m`. -/
theorem huangObermanUnitWeight_even (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    huangObermanUnitWeight θ (2 * m) =
      2 * (huangObermanKernelGDeriv θ (2 * (m : ℝ) + 1) +
          huangObermanKernelGDeriv θ (2 * (m : ℝ) - 1) -
          huangObermanKernelG θ (2 * (m : ℝ) + 1) +
          huangObermanKernelG θ (2 * (m : ℝ) - 1)) := by
  have hnat : (2 * (m : ℤ)).natAbs = 2 * m := by
    rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  have h0 : 2 * m ≠ 0 := by omega
  have h1 : 2 * m ≠ 1 := by omega
  have heven : Even (2 * m) := ⟨m, by omega⟩
  rw [huangObermanUnitWeight_def]
  dsimp only
  rw [hnat, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
  push_cast
  rfl

/-- Explicit formula for `huangObermanUnitWeight θ (2 * m + 1)` when `1 ≤ m`. -/
theorem huangObermanUnitWeight_odd (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    huangObermanUnitWeight θ (2 * m + 1) =
      -(huangObermanKernelGDeriv θ (2 * (m : ℝ) + 3) +
          6 * huangObermanKernelGDeriv θ (2 * (m : ℝ) + 1) +
          huangObermanKernelGDeriv θ (2 * (m : ℝ) - 1)) / 2 +
        huangObermanKernelG θ (2 * (m : ℝ) + 3) -
        huangObermanKernelG θ (2 * (m : ℝ) - 1) := by
  have hnat : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by
    rw [show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  have h0 : 2 * m + 1 ≠ 0 := by omega
  have h1 : 2 * m + 1 ≠ 1 := by omega
  have hneven : ¬ Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
  rw [huangObermanUnitWeight_def]
  dsimp only
  rw [hnat, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h hneven)]
  push_cast
  ring_nf

/-- Scaled Huang–Oberman quadrature weights `w_{h, j} = h^{-2θ} w_j` for mesh size `h > 0`. -/
def huangObermanWeight (θ h : ℝ) (j : ℤ) : ℝ :=
  h ^ (-2 * θ) * huangObermanUnitWeight θ j

/-- Definitional formula for `huangObermanWeight`. -/
theorem huangObermanWeight_def (θ h : ℝ) (j : ℤ) :
    huangObermanWeight θ h j = h ^ (-2 * θ) * huangObermanUnitWeight θ j := by
  rfl

@[simp, grind =]
theorem huangObermanWeight_zero (θ h : ℝ) : huangObermanWeight θ h 0 = 0 := by
  simp [huangObermanWeight_def]

@[simp, grind =]
theorem huangObermanWeight_neg (θ h : ℝ) (j : ℤ) :
    huangObermanWeight θ h (-j) = huangObermanWeight θ h j := by
  simp [huangObermanWeight_def]

@[simp, grind =]
theorem huangObermanWeight_one_step (θ : ℝ) (j : ℤ) :
    huangObermanWeight θ 1 j = huangObermanUnitWeight θ j := by
  simp [huangObermanWeight_def]

end WeightDefs

/-! ### 3. Integral Representations and Twice Integration by Parts -/

section IntegralReps

private lemma integral_quadratic_shift_right {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc : 1 ≤ c) :
    huangObermanConst θ *
        ∫ t in c..(c + 2), (1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ) =
      -huangObermanKernelGDeriv2 θ c -
        (huangObermanKernelGDeriv θ (c + 2) + 3 * huangObermanKernelGDeriv θ c) / 2 +
        huangObermanKernelG θ (c + 2) - huangObermanKernelG θ c := by
  let F : ℝ → ℝ := fun t ↦
    (1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * huangObermanKernelGDeriv2 θ t -
      ((t - c) - 3 / 2) * huangObermanKernelGDeriv θ t + huangObermanKernelG θ t
  have hderiv : ∀ t ∈ Set.uIcc c (c + 2), HasDerivAt F
      (huangObermanConst θ *
        ((1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ))) t := by
    intro t ht
    have htpos : 0 < t := by
      linarith [(Set.uIcc_of_le (by linarith : c ≤ c + 2) ▸ ht).1]
    have hsub := (hasDerivAt_id t).sub_const c
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - c) ^ 2) (2 * (t - c) * 1) t := by
      simpa using hsub.fun_pow 2
    have hp : HasDerivAt (fun s : ℝ ↦ 1 - 3 / 2 * (s - c) + 1 / 2 * (s - c) ^ 2)
        ((t - c) - 3 / 2) t :=
      (((hasDerivAt_const t 1).fun_sub (hsub.const_mul (3 / 2 : ℝ))).fun_add
        (hsq.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - c) - 3 / 2) 1 t := by
      simpa using hsub.sub_const (3 / 2 : ℝ)
    exact (((hp.fun_mul (hasDerivAt_huangObermanKernelGDeriv2 hθ0 htpos)).fun_sub
      (hlin.fun_mul (hasDerivAt_huangObermanKernelGDeriv hθ0 htpos))).fun_add
      (hasDerivAt_huangObermanKernelG hθ0 hθ1 htpos)).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t : ℝ ↦
      huangObermanConst θ *
        ((1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ)))
      (Set.uIcc c (c + 2)) :=
    continuousOn_const.mul (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id) fun t ht ↦
        Or.inl (by linarith [(Set.uIcc_of_le (by linarith : c ≤ c + 2) ▸ ht).1])))
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; ring_nf

private lemma integral_quadratic_shift_left {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc : 3 ≤ c) :
    huangObermanConst θ *
        ∫ t in (c - 2)..c, (1 - 3 / 2 * (c - t) + 1 / 2 * (c - t) ^ 2) * t ^ (-1 - 2 * θ) =
      huangObermanKernelGDeriv2 θ c -
        (3 * huangObermanKernelGDeriv θ c + huangObermanKernelGDeriv θ (c - 2)) / 2 +
        huangObermanKernelG θ c - huangObermanKernelG θ (c - 2) := by
  let F : ℝ → ℝ := fun t ↦
    (1 - 3 / 2 * (c - t) + 1 / 2 * (c - t) ^ 2) * huangObermanKernelGDeriv2 θ t +
      ((c - t) - 3 / 2) * huangObermanKernelGDeriv θ t + huangObermanKernelG θ t
  have hderiv : ∀ t ∈ Set.uIcc (c - 2) c, HasDerivAt F
      (huangObermanConst θ *
        ((1 - 3 / 2 * (c - t) + 1 / 2 * (c - t) ^ 2) * t ^ (-1 - 2 * θ))) t := by
    intro t ht
    have htpos : 0 < t := by
      linarith [(Set.uIcc_of_le (by linarith : c - 2 ≤ c) ▸ ht).1]
    have hsub : HasDerivAt (fun s : ℝ ↦ c - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub c
    have hsq : HasDerivAt (fun s : ℝ ↦ (c - s) ^ 2) (2 * (c - t) * (-1)) t := by
      simpa using hsub.fun_pow 2
    have hp : HasDerivAt (fun s : ℝ ↦ 1 - 3 / 2 * (c - s) + 1 / 2 * (c - s) ^ 2)
        (-((c - t) - 3 / 2)) t :=
      (((hasDerivAt_const t 1).fun_sub (hsub.const_mul (3 / 2 : ℝ))).fun_add
        (hsq.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ (c - s) - 3 / 2) (-1) t := by
      simpa using hsub.sub_const (3 / 2 : ℝ)
    exact (((hp.fun_mul (hasDerivAt_huangObermanKernelGDeriv2 hθ0 htpos)).fun_add
      (hlin.fun_mul (hasDerivAt_huangObermanKernelGDeriv hθ0 htpos))).fun_add
      (hasDerivAt_huangObermanKernelG hθ0 hθ1 htpos)).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t : ℝ ↦
      huangObermanConst θ *
        ((1 - 3 / 2 * (c - t) + 1 / 2 * (c - t) ^ 2) * t ^ (-1 - 2 * θ)))
      (Set.uIcc (c - 2) c) :=
    continuousOn_const.mul (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id) fun t ht ↦
        Or.inl (by linarith [(Set.uIcc_of_le (by linarith : c - 2 ≤ c) ▸ ht).1])))
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; ring_nf

/-- Integral representation of `huangObermanUnitWeight θ 1` for `0 < θ < 1`. -/
theorem huangObermanUnitWeight_one_eq_integral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    huangObermanUnitWeight θ 1 =
      huangObermanConst θ * (1 / (2 - 2 * θ) +
        ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-1 - 2 * θ)) := by
  have hsub :
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-1 - 2 * θ) =
        ∫ t in (1 : ℝ)..3, (1 - 3 / 2 * (t - 1) + 1 / 2 * (t - 1) ^ 2) * t ^ (-1 - 2 * θ) := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 2)
      (fun t : ℝ ↦ (1 - 3 / 2 * (t - 1) + 1 / 2 * (t - 1) ^ 2) * t ^ (-1 - 2 * θ)) 1
    simpa only [add_sub_cancel_left, add_zero, show (1 + 2 : ℝ) = 3 by norm_num] using h
  have hright := integral_quadratic_shift_right hθ0 hθ1 (c := 1) le_rfl
  rw [show (1 + 2 : ℝ) = 3 by norm_num] at hright
  rw [huangObermanUnitWeight_one, mul_add, hsub, hright]
  ring

/-- Integral representation of `huangObermanUnitWeight θ (2 * m)` for `m ≥ 1` and `0 < θ < 1`. -/
theorem huangObermanUnitWeight_even_eq_integral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    huangObermanUnitWeight θ (2 * m) =
      huangObermanConst θ *
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * ((2 * m : ℝ) + u) ^ (-1 - 2 * θ) := by
  set c : ℝ := 2 * (m : ℝ)
  have hc2 : 2 ≤ c := by dsimp [c]; exact_mod_cast (by omega : 2 ≤ 2 * m)
  have hsub :
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (c + u) ^ (-1 - 2 * θ) =
        ∫ t in (c - 1)..(c + 1), (1 - (t - c) ^ 2) * t ^ (-1 - 2 * θ) := by
    have h := intervalIntegral.integral_comp_add_left (a := -1) (b := 1)
      (fun t : ℝ ↦ (1 - (t - c) ^ 2) * t ^ (-1 - 2 * θ)) c
    simpa only [add_sub_cancel_left, show c + -1 = c - 1 by ring] using h
  let F : ℝ → ℝ := fun t ↦
    (1 - (t - c) ^ 2) * huangObermanKernelGDeriv2 θ t +
      2 * (t - c) * huangObermanKernelGDeriv θ t - 2 * huangObermanKernelG θ t
  have hderiv : ∀ t ∈ Set.uIcc (c - 1) (c + 1), HasDerivAt F
      (huangObermanConst θ * ((1 - (t - c) ^ 2) * t ^ (-1 - 2 * θ))) t := by
    intro t ht
    have htpos : 0 < t := by
      linarith [(Set.uIcc_of_le (by linarith : c - 1 ≤ c + 1) ▸ ht).1]
    have hsub_t := (hasDerivAt_id t).sub_const c
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 - (s - c) ^ 2) (-(2 * (t - c) * 1)) t :=
      ((hasDerivAt_const t 1).fun_sub (hsub_t.fun_pow 2)).congr_deriv (by norm_num)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s - c)) (2 * 1) t := hsub_t.const_mul 2
    exact (((hsq.fun_mul (hasDerivAt_huangObermanKernelGDeriv2 hθ0 htpos)).fun_add
      (hlin.fun_mul (hasDerivAt_huangObermanKernelGDeriv hθ0 htpos))).fun_sub
      ((hasDerivAt_huangObermanKernelG hθ0 hθ1 htpos).const_mul 2)).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t : ℝ ↦
      huangObermanConst θ * ((1 - (t - c) ^ 2) * t ^ (-1 - 2 * θ)))
      (Set.uIcc (c - 1) (c + 1)) :=
    continuousOn_const.mul (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id) fun t ht ↦
        Or.inl (by linarith [(Set.uIcc_of_le (by linarith : c - 1 ≤ c + 1) ▸ ht).1])))
  rw [huangObermanUnitWeight_even θ hm, hsub, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F, c]; ring_nf

private lemma intervalIntegrable_quad_mul_rpow {c s p : ℝ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 < c + s * u) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c + s * u) ^ p)
      MeasureTheory.volume 0 2 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  refine ((by fun_prop :
    ContinuousOn (fun u : ℝ ↦ 1 - 3 / 2 * u + 1 / 2 * u ^ 2) (Set.Icc 0 2)).fun_mul
    (ContinuousOn.rpow_const
      (by fun_prop : ContinuousOn (fun u : ℝ ↦ c + s * u) (Set.Icc 0 2))
      fun u hu ↦ Or.inl (hpos u hu).ne')).integrableOn_Icc

/-- Integral representation of `huangObermanUnitWeight θ (2 * m + 1)`
for `m ≥ 1` and `0 < θ < 1`. -/
theorem huangObermanUnitWeight_odd_eq_integral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    huangObermanUnitWeight θ (2 * m + 1) =
      huangObermanConst θ * ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
        ((2 * (m : ℝ) + 1 + u) ^ (-1 - 2 * θ) + (2 * (m : ℝ) + 1 - u) ^ (-1 - 2 * θ)) := by
  set c : ℝ := 2 * (m : ℝ) + 1
  have hc3 : 3 ≤ c := by dsimp [c]; exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  have hc1 : 1 ≤ c := by linarith
  have hint1 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c + u) ^ (-1 - 2 * θ)) MeasureTheory.volume 0 2 := by
    simpa only [one_mul] using intervalIntegrable_quad_mul_rpow (c := c) (s := 1)
      (p := -1 - 2 * θ) fun u hu ↦ by linarith [hu.1]
  have hint2 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c - u) ^ (-1 - 2 * θ)) MeasureTheory.volume 0 2 := by
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using intervalIntegrable_quad_mul_rpow
      (c := c) (s := -1) (p := -1 - 2 * θ) fun u hu ↦ by linarith [hu.2]
  have hsplit :
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
          ((c + u) ^ (-1 - 2 * θ) + (c - u) ^ (-1 - 2 * θ)) =
        (∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c + u) ^ (-1 - 2 * θ)) +
        (∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c - u) ^ (-1 - 2 * θ)) := by
    simp_rw [mul_add]; exact intervalIntegral.integral_add hint1 hint2
  have hsub1 :
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c + u) ^ (-1 - 2 * θ) =
        ∫ t in c..(c + 2), (1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ) := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 2)
      (fun t : ℝ ↦ (1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ)) c
    simpa only [add_sub_cancel_left, add_zero] using h
  have hsub2 :
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c - u) ^ (-1 - 2 * θ) =
        ∫ t in (c - 2)..c, (1 - 3 / 2 * (c - t) + 1 / 2 * (c - t) ^ 2) * t ^ (-1 - 2 * θ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2)
      (fun t : ℝ ↦ (1 - 3 / 2 * (c - t) + 1 / 2 * (c - t) ^ 2) * t ^ (-1 - 2 * θ)) c
    simpa only [sub_sub_cancel, sub_zero] using h
  rw [huangObermanUnitWeight_odd θ hm,
    show (2 * (m : ℝ) + 3 : ℝ) = c + 2 by dsimp [c]; ring,
    show (2 * (m : ℝ) - 1 : ℝ) = c - 2 by dsimp [c]; ring]
  change _ = huangObermanConst θ *
    ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
      ((c + u) ^ (-1 - 2 * θ) + (c - u) ^ (-1 - 2 * θ))
  rw [hsplit, mul_add, hsub1, hsub2, integral_quadratic_shift_right hθ0 hθ1 hc1,
    integral_quadratic_shift_left hθ0 hθ1 hc3]
  dsimp only [c]; ring

/-- Twice integration-by-parts identity on `[0, 2]` against the quadratic weight
`1 - 3 / 2 * u + 1 / 2 * u ^ 2`, exposing the nonnegative Peano kernel `u * (2 - u) ^ 3 / 24`. -/
theorem integral_quadratic_weight_eq_sub_peano {f f' f'' : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 2, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.Icc (0 : ℝ) 2, HasDerivAt f' (f'' u) u)
    (hf'' : ContinuousOn f'' (Set.Icc (0 : ℝ) 2)) :
    ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * f u =
      (1 / 3) * f 0 - ∫ u in (0 : ℝ)..2, (u * (2 - u) ^ 3 / 24) * f'' u := by
  let q1 : ℝ → ℝ := fun u ↦ u - 3 / 4 * u ^ 2 + 1 / 6 * u ^ 3 - 1 / 3
  let q2 : ℝ → ℝ := fun u ↦ -(u * (2 - u) ^ 3 / 24)
  let H : ℝ → ℝ := fun u ↦ q1 u * f u - q2 u * f' u
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 2) := fun u hu ↦
    (hf u hu).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt H
      ((1 - 3 / 2 * u + 1 / 2 * u ^ 2) * f u + (u * (2 - u) ^ 3 / 24) * f'' u) u := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 2 := Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu
    have hq1 : HasDerivAt q1 (1 - 3 / 2 * u + 1 / 2 * u ^ 2) u :=
      ((((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ))).fun_add
        ((hasDerivAt_pow 3 u).const_mul (1 / 6 : ℝ))).sub_const (1 / 3 : ℝ)).congr_deriv
        (by norm_num; ring)
    have hq2 : HasDerivAt q2 (q1 u) u := by
      have hq2_eq : q2 = fun s : ℝ ↦
          1 / 2 * s ^ 2 - 1 / 4 * s ^ 3 + 1 / 24 * s ^ 4 - 1 / 3 * s := by
        ext s; dsimp [q2]; ring
      rw [hq2_eq]
      exact (((((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).fun_sub
        ((hasDerivAt_pow 3 u).const_mul (1 / 4 : ℝ))).fun_add
        ((hasDerivAt_pow 4 u).const_mul (1 / 24 : ℝ))).fun_sub
        ((hasDerivAt_id u).const_mul (1 / 3 : ℝ))).congr_deriv
        (by dsimp [q1]; norm_num; ring)
    exact ((hq1.fun_mul (hf u hu')).fun_sub (hq2.fun_mul (hf' u hu'))).congr_deriv
      (by dsimp [q2]; ring)
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * f u)
      MeasureTheory.volume 0 2 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact ((by fun_prop :
      ContinuousOn (fun u : ℝ ↦ 1 - 3 / 2 * u + 1 / 2 * u ^ 2) (Set.Icc 0 2)).fun_mul
      hf_cont).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (u * (2 - u) ^ 3 / 24) * f'' u)
      MeasureTheory.volume 0 2 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact ((by fun_prop :
      ContinuousOn (fun u : ℝ ↦ u * (2 - u) ^ 3 / 24) (Set.Icc 0 2)).fun_mul
      hf'').integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hH2 : H 2 = 0 := by dsimp [H, q1, q2]; norm_num
  have hH0 : H 0 = -(1 / 3) * f 0 := by dsimp [H, q1, q2]; ring
  rw [hH2, hH0] at hftc
  linarith

/-- Specialization of `integral_quadratic_weight_eq_sub_peano` to
`f u = (1 + u / k) ^ (-a) + (1 - u / k) ^ (-a)` for any `k ≥ 3` and `a : ℝ`. -/
theorem integral_quadratic_weight_inv_pow_eq_sub {k : ℝ} (hk : 3 ≤ k) (a : ℝ) :
    ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
        ((1 + u / k) ^ (-a) + (1 - u / k) ^ (-a)) =
      2 / 3 - ∫ u in (0 : ℝ)..2, (u * (2 - u) ^ 3 / 24) *
        (a * (a + 1) / k ^ 2 * ((1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2))) := by
  let f : ℝ → ℝ := fun u ↦ (1 + u / k) ^ (-a) + (1 - u / k) ^ (-a)
  let f' : ℝ → ℝ := fun u ↦ (-a / k) * (1 + u / k) ^ (-a - 1) + (a / k) * (1 - u / k) ^ (-a - 1)
  let f'' : ℝ → ℝ := fun u ↦
    a * (a + 1) / k ^ 2 * ((1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2))
  have hpos_plus : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 < 1 + u / k := fun u hu ↦
    by linarith [div_nonneg hu.1 (by linarith : 0 ≤ k)]
  have hpos_minus : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 < 1 - u / k := fun u hu ↦ by
    have : u / k ≤ 2 / 3 := (div_le_div_of_nonneg_right hu.2 (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk)
    linarith
  have hf : ∀ u ∈ Set.Icc (0 : ℝ) 2, HasDerivAt f (f' u) u := fun u hu ↦ by
    have dp : HasDerivAt (fun s : ℝ ↦ 1 + s / k) (1 / k) u := by
      simpa using ((hasDerivAt_id u).div_const k).const_add 1
    have dm : HasDerivAt (fun s : ℝ ↦ 1 - s / k) (-(1 / k)) u := by
      simpa using ((hasDerivAt_id u).div_const k).const_sub 1
    exact ((dp.rpow_const (p := -a) (Or.inl (hpos_plus u hu).ne')).fun_add
      (dm.rpow_const (p := -a) (Or.inl (hpos_minus u hu).ne'))).congr_deriv (by dsimp [f']; ring)
  have hf' : ∀ u ∈ Set.Icc (0 : ℝ) 2, HasDerivAt f' (f'' u) u := fun u hu ↦ by
    have dp : HasDerivAt (fun s : ℝ ↦ 1 + s / k) (1 / k) u := by
      simpa using ((hasDerivAt_id u).div_const k).const_add 1
    have dm : HasDerivAt (fun s : ℝ ↦ 1 - s / k) (-(1 / k)) u := by
      simpa using ((hasDerivAt_id u).div_const k).const_sub 1
    have h1 := (dp.rpow_const (p := -a - 1) (Or.inl (hpos_plus u hu).ne')).const_mul (-a / k)
    have h2 := (dm.rpow_const (p := -a - 1) (Or.inl (hpos_minus u hu).ne')).const_mul (a / k)
    refine (h1.fun_add h2).congr_deriv ?_
    rw [show (-a - 1 : ℝ) - 1 = -a - 2 by ring]; dsimp [f'']; ring
  have hf'' : ContinuousOn f'' (Set.Icc (0 : ℝ) 2) :=
    ContinuousOn.mul continuousOn_const (ContinuousOn.add
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (hpos_plus u hu).ne')
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (hpos_minus u hu).ne'))
  have hid := integral_quadratic_weight_eq_sub_peano hf hf' hf''
  have hf0 : (1 / 3 : ℝ) * f 0 = 2 / 3 := by dsimp [f]; norm_num
  rwa [hf0] at hid

end IntegralReps

/-! ### 4. Two-Sided Weight Bounds, Positivity, and Summability -/

section WeightBounds

/-- Explicit uniform lower-bound constant `L(θ) = (1 / 20) C_{1, θ}` for
`huangObermanWeight`. -/
def huangObermanLowerBound (θ : ℝ) : ℝ :=
  1 / 20 * huangObermanConst θ

/-- Definitional formula for `huangObermanLowerBound`. -/
theorem huangObermanLowerBound_def (θ : ℝ) :
    huangObermanLowerBound θ = 1 / 20 * huangObermanConst θ := by
  rfl

/-- Explicit uniform upper-bound constant `U(θ) = max (1 / (2 - 2θ) + 5 / 12) (32 / 3) C_{1, θ}`
for `huangObermanWeight`. -/
def huangObermanUpperBound (θ : ℝ) : ℝ :=
  max (1 / (2 - 2 * θ) + 5 / 12) (32 / 3) * huangObermanConst θ

/-- Definitional formula for `huangObermanUpperBound`. -/
theorem huangObermanUpperBound_def (θ : ℝ) :
    huangObermanUpperBound θ =
      max (1 / (2 - 2 * θ) + 5 / 12) (32 / 3) * huangObermanConst θ := by
  rfl

/-- Positivity of `huangObermanLowerBound θ` for `0 < θ < 1`. -/
theorem huangObermanLowerBound_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < huangObermanLowerBound θ := by
  rw [huangObermanLowerBound_def]
  exact mul_pos (by norm_num) (huangObermanConst_pos hθ0 hθ1)

/-- Positivity of `huangObermanUpperBound θ` for `0 < θ < 1`. -/
theorem huangObermanUpperBound_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < huangObermanUpperBound θ := by
  rw [huangObermanUpperBound_def]
  exact mul_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (huangObermanConst_pos hθ0 hθ1)

private lemma integral_quad_poly (b : ℝ) :
    ∫ u in (0 : ℝ)..b, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) =
      b - 3 / 4 * b ^ 2 + 1 / 6 * b ^ 3 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun s : ℝ ↦ s - 3 / 4 * s ^ 2 + 1 / 6 * s ^ 3)
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) u := fun u _ ↦
    (((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ))).add
      ((hasDerivAt_pow 3 u).const_mul (1 / 6 : ℝ))).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 b)]
  norm_num

/-- Sharp two-sided bounds for the unit weight at `j = 1`:
`13 / 24 * C_{1, θ} ≤ w_1 ≤ (1 / (2 - 2θ) + 5 / 12) * C_{1, θ}`. -/
theorem huangObermanUnitWeight_one_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    13 / 24 * huangObermanConst θ ≤ huangObermanUnitWeight θ 1 ∧
      huangObermanUnitWeight θ 1 ≤ (1 / (2 - 2 * θ) + 5 / 12) * huangObermanConst θ := by
  rw [huangObermanUnitWeight_one_eq_integral hθ0 hθ1]
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  set a : ℝ := 1 + 2 * θ
  have hint_02 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a)) MeasureTheory.volume 0 2 := by
    simpa only [one_mul] using intervalIntegrable_quad_mul_rpow (c := 1) (s := 1) (p := -a)
      fun u hu ↦ by linarith [hu.1]
  have hint_01 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a)) MeasureTheory.volume 0 1 :=
    hint_02.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))
  have hint_12 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a)) MeasureTheory.volume 1 2 :=
    hint_02.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))
  have hp_int : ∀ b : ℝ, IntervalIntegrable (fun u : ℝ ↦ 1 - 3 / 2 * u + 1 / 2 * u ^ 2)
      MeasureTheory.volume 0 b := fun b ↦ (by fun_prop : Continuous _).intervalIntegrable 0 b
  have hlow_int : 1 / 24 ≤
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a) := by
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 2,
        (2 : ℝ) ^ (-a) * (1 - 3 / 2 * u + 1 / 2 * u ^ 2) ≤
          (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a) := fun u hu ↦ by
      rw [← sub_nonneg, show (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a) -
          (2 : ℝ) ^ (-a) * (1 - 3 / 2 * u + 1 / 2 * u ^ 2) =
          (1 - u) * (1 - u / 2) * ((1 + u) ^ (-a) - (2 : ℝ) ^ (-a)) by ring]
      rcases le_or_gt u 1 with hu1 | hu1
      · exact mul_nonneg (mul_nonneg (by linarith) (by linarith [hu.2])) (sub_nonneg.mpr
          (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith) (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hu.2])) (sub_nonpos.mpr
          (Real.rpow_le_rpow_of_nonpos zero_lt_two (by linarith) (by linarith)))
    have hmono := intervalIntegral.integral_mono_on (by norm_num) ((hp_int 2).const_mul _)
      hint_02 hpt
    rw [intervalIntegral.integral_const_mul, integral_quad_poly] at hmono
    have hpow : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-a) := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith
  have hupp_int :
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a) ≤ 5 / 12 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
    have h1 := intervalIntegral.integral_mono_on (by norm_num) hint_01 (hp_int 1) fun u hu ↦ by
      have hp_nn : 0 ≤ 1 - 3 / 2 * u + 1 / 2 * u ^ 2 := by
        nlinarith [show 1 - 3 / 2 * u + 1 / 2 * u ^ 2 = (1 - u) * (1 - u / 2) by ring, hu.2]
      exact mul_le_of_le_one_right hp_nn
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by linarith))
    have h2 : ∫ u in (1 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (1 + u) ^ (-a) ≤ 0 := by
      have hle := intervalIntegral.integral_mono_on (by norm_num) hint_12
        (intervalIntegrable_const (c := (0 : ℝ))) fun u hu ↦ by
        have hp_np : 1 - 3 / 2 * u + 1 / 2 * u ^ 2 ≤ 0 := by
          rw [show 1 - 3 / 2 * u + 1 / 2 * u ^ 2 = (1 - u) * (1 - u / 2) by ring]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (by linarith [hu.2])
        exact mul_nonpos_of_nonpos_of_nonneg hp_np (Real.rpow_nonneg (by linarith [hu.1]) _)
      simpa using hle
    rw [integral_quad_poly] at h1; linarith
  have hinv : 1 / 2 ≤ 1 / (2 - 2 * θ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [show (-1 - 2 * θ : ℝ) = -a by dsimp [a]; ring]
  constructor
  · rw [mul_comm (13 / 24 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  · rw [mul_comm _ (huangObermanConst θ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- Sharp two-sided bounds for even unit weights `j = 2 * m` (`m ≥ 1`):
`32 / 81 * C_{1, θ} * (2m)^{-1 - 2θ} ≤ w_{2m} ≤ 32 / 3 * C_{1, θ} * (2m)^{-1 - 2θ}`. -/
theorem huangObermanUnitWeight_even_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    32 / 81 * huangObermanConst θ * (2 * (m : ℝ)) ^ (-1 - 2 * θ) ≤
        huangObermanUnitWeight θ (2 * m) ∧
      huangObermanUnitWeight θ (2 * m) ≤
        32 / 3 * huangObermanConst θ * (2 * (m : ℝ)) ^ (-1 - 2 * θ) := by
  rw [huangObermanUnitWeight_even_eq_integral hθ0 hθ1 hm]
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  set c : ℝ := 2 * (m : ℝ)
  have hc2 : 2 ≤ c := by dsimp [c]; exact_mod_cast (by omega : 2 ≤ 2 * m)
  have hcpos : 0 < c := by linarith
  set a : ℝ := 1 + 2 * θ
  have hq_int : IntervalIntegrable (fun u : ℝ ↦ 1 - u ^ 2) MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hq_val : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) = 4 / 3 := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s - 1 / 3 * s ^ 3) (1 - u ^ 2) u := fun u _ ↦
      ((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ))).congr_deriv
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hq_int]; norm_num
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) * (c + u) ^ (-a))
      MeasureTheory.volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact ((by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 - u ^ 2) (Set.Icc (-1) 1)).fun_mul
      (ContinuousOn.rpow_const (by fun_prop : ContinuousOn (fun u : ℝ ↦ c + u) (Set.Icc (-1) 1))
        fun u hu ↦ Or.inl (by linarith [hu.1]))).integrableOn_Icc
  have hlow := intervalIntegral.integral_mono_on (by norm_num) (hq_int.const_mul _) hint
    fun u hu ↦ by
      have hq_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1 : (3 / 2 * c) ^ (-a) ≤ (c + u) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]) (by linarith)
      have h2 : (8 / 27 : ℝ) * c ^ (-a) ≤ (3 / 2 * c) ^ (-a) := by
        rw [Real.mul_rpow (by norm_num) hcpos.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hcpos.le _)
        rw [show (8 / 27 : ℝ) = (3 / 2 : ℝ) ^ (-3 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (8 / 27 : ℝ) * c ^ (-a) * (1 - u ^ 2)
          = (1 - u ^ 2) * ((8 / 27 : ℝ) * c ^ (-a)) := by ring
        _ ≤ (1 - u ^ 2) * (c + u) ^ (-a) := mul_le_mul_of_nonneg_left (h2.trans h1) hq_nn
  have hupp := intervalIntegral.integral_mono_on (by norm_num) hint (hq_int.const_mul _)
    fun u hu ↦ by
      have hq_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1 : (c + u) ^ (-a) ≤ (1 / 2 * c) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.1]) (by linarith)
      have h2 : (1 / 2 * c) ^ (-a) ≤ 8 * c ^ (-a) := by
        rw [Real.mul_rpow (by norm_num) hcpos.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hcpos.le _)
        calc (1 / 2 : ℝ) ^ (-a) = (2 : ℝ) ^ a := by
              rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
          _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 8 := by norm_num
      calc (1 - u ^ 2) * (c + u) ^ (-a)
          ≤ (1 - u ^ 2) * (8 * c ^ (-a)) := mul_le_mul_of_nonneg_left (h1.trans h2) hq_nn
        _ = 8 * c ^ (-a) * (1 - u ^ 2) := by ring
  rw [intervalIntegral.integral_const_mul, hq_val] at hlow hupp
  rw [show (-1 - 2 * θ : ℝ) = -a by dsimp [a]; ring]
  constructor
  · calc 32 / 81 * huangObermanConst θ * c ^ (-a)
        = huangObermanConst θ * (8 / 27 * c ^ (-a) * (4 / 3)) := by ring
      _ ≤ huangObermanConst θ * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (c + u) ^ (-a) :=
          mul_le_mul_of_nonneg_left hlow hC
  · calc huangObermanConst θ * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (c + u) ^ (-a)
        ≤ huangObermanConst θ * (8 * c ^ (-a) * (4 / 3)) :=
          mul_le_mul_of_nonneg_left hupp hC
      _ = 32 / 3 * huangObermanConst θ * c ^ (-a) := by ring

private lemma symm_rpow_add_le_of_exponent_le {t b₁ b₂ : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    (1 + t) ^ (-b₁) + (1 - t) ^ (-b₁) ≤ (1 + t) ^ (-b₂) + (1 - t) ^ (-b₂) := by
  have ht_plus : 0 < 1 + t := by linarith
  have ht_minus : 0 < 1 - t := by linarith
  have hmono : MonotoneOn (fun b : ℝ ↦ (1 + t) ^ (-b) + (1 - t) ^ (-b)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun b _ ↦
      ((continuousAt_const.rpow continuousAt_id.neg (Or.inl ht_plus.ne')).add
        (continuousAt_const.rpow continuousAt_id.neg (Or.inl ht_minus.ne'))).continuousWithinAt)
      (fun b _ ↦ ((HasDerivAt.const_rpow ht_plus (hasDerivAt_id b).neg).fun_add
        (HasDerivAt.const_rpow ht_minus (hasDerivAt_id b).neg)).hasDerivWithinAt)
      fun b hb0 ↦ ?_
    have hb0' : 0 ≤ b := interior_subset hb0
    change 0 ≤ Real.log (1 + t) * -1 * (1 + t) ^ (-b) + Real.log (1 - t) * -1 * (1 - t) ^ (-b)
    have hlog : Real.log (1 + t) ≤ -Real.log (1 - t) := by
      rw [← Real.log_inv]
      have h1t : 1 + t ≤ (1 - t)⁻¹ := by
        rw [← one_div, le_div_iff₀ ht_minus]
        nlinarith [sq_nonneg t]
      exact Real.log_le_log ht_plus h1t
    have hpow : (1 + t) ^ (-b) ≤ (1 - t) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos ht_minus (by linarith) (neg_nonpos.mpr hb0')
    have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hpow_nn : 0 ≤ (1 + t) ^ (-b) := Real.rpow_nonneg ht_plus.le _
    nlinarith
  exact hmono hb1 (hb1.trans hb) hb

private lemma symm_rpow_five_add_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ < 1) :
    (1 + t₁) ^ (-5 : ℝ) + (1 - t₁) ^ (-5 : ℝ) ≤
      (1 + t₂) ^ (-5 : ℝ) + (1 - t₂) ^ (-5 : ℝ) := by
  have hrew : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (1 + t) ^ (-5 : ℝ) + (1 - t) ^ (-5 : ℝ) =
        2 * (1 + 10 * t ^ 2 + 5 * t ^ 4) / (1 - t ^ 2) ^ 5 := fun t ht0 ht1 ↦ by
    have hp : 0 < 1 + t := by linarith
    have hm : 0 < 1 - t := by linarith
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_neg hm.le,
      Real.rpow_natCast, Real.rpow_natCast,
      show (1 - t ^ 2) ^ 5 = (1 + t) ^ 5 * (1 - t) ^ 5 by ring]
    field_simp [(pow_pos hp 5).ne', (pow_pos hm 5).ne']
    ring
  rw [hrew t₁ ht₁ (lt_of_le_of_lt ht ht₂), hrew t₂ (ht₁.trans ht) ht₂]
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hfo : t₁ ^ 4 ≤ t₂ ^ 4 := by nlinarith [sq_nonneg t₁, sq_nonneg t₂]
  exact div_le_div₀ (by positivity) (by linarith) (pow_pos (by nlinarith) 5)
    (pow_le_pow_left₀ (by nlinarith) (by linarith) 5)

private lemma integral_inv_poly_123 (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (a b c : ℝ) :
    ∫ t in p..q, (a * t ^ (-1 : ℝ) + b * t ^ (-2 : ℝ) + c * t ^ (-3 : ℝ)) =
      (a * Real.log q - b * q⁻¹ - c / 2 * q ^ (-2 : ℝ)) -
        (a * Real.log p - b * p⁻¹ - c / 2 * p ^ (-2 : ℝ)) := by
  have hpos : ∀ t ∈ Set.uIcc p q, 0 < t := fun t ht ↦ by
    linarith [(Set.uIcc_of_le hpq ▸ ht).1]
  have hd : ∀ t ∈ Set.uIcc p q,
      HasDerivAt (fun s : ℝ ↦ a * Real.log s - b * s⁻¹ - c / 2 * s ^ (-2 : ℝ))
        (a * t ^ (-1 : ℝ) + b * t ^ (-2 : ℝ) + c * t ^ (-3 : ℝ)) t := fun t ht ↦ by
    have ht0 := hpos t ht
    have d1 := (Real.hasDerivAt_log ht0.ne').const_mul a
    have d2 := (hasDerivAt_inv ht0.ne').const_mul b
    have d3 := (Real.hasDerivAt_rpow_const (p := -2) (Or.inl ht0.ne')).const_mul (c / 2)
    refine ((d1.fun_sub d2).fun_sub d3).congr_deriv ?_
    have h1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    have h2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    have h3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    rw [h1, h2, h3, show (-2 : ℝ) - 1 = -3 by norm_num, h3]
    field_simp [ht0.ne']
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ a * t ^ (-1 : ℝ) + b * t ^ (-2 : ℝ) + c * t ^ (-3 : ℝ))
      MeasureTheory.volume p q := by
    refine ContinuousOn.intervalIntegrable ?_
    have hpow : ∀ r : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.uIcc p q) := fun r ↦
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne'
    exact ContinuousOn.add (ContinuousOn.add (continuousOn_const.mul (hpow (-1)))
      (continuousOn_const.mul (hpow (-2)))) (continuousOn_const.mul (hpow (-3)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma integral_odd_three_eq_log :
    ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
        ((1 + u / 3) ^ (-3 : ℝ) + (1 - u / 3) ^ (-3 : ℝ)) =
      27 * (1 / 2 * Real.log 5 - 4 / 5) := by
  have hrew : ∀ u ∈ Set.Icc (0 : ℝ) 2,
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * ((1 + u / 3) ^ (-3 : ℝ) + (1 - u / 3) ^ (-3 : ℝ)) =
        27 * ((1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 + u) ^ (-3 : ℝ) +
          (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 - u) ^ (-3 : ℝ)) := fun u hu ↦ by
    have hp : 0 < 1 + u / 3 := by linarith [hu.1]
    have hm : 0 < 1 - u / 3 := by linarith [hu.2]
    have h3p : 0 < 3 + u := by linarith [hu.1]
    have h3m : 0 < 3 - u := by linarith [hu.2]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_neg hm.le,
      Real.rpow_neg h3p.le, Real.rpow_neg h3m.le, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_natCast]
    field_simp [hp.ne', hm.ne', h3p.ne', h3m.ne']; ring
  rw [intervalIntegral.integral_congr
      (fun u hu ↦ hrew u (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu)),
    intervalIntegral.integral_const_mul]
  congr 1
  have hint1 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 + u) ^ (-3 : ℝ)) MeasureTheory.volume 0 2 := by
    simpa only [one_mul] using intervalIntegrable_quad_mul_rpow (c := 3) (s := 1) (p := -3)
      fun u hu ↦ by linarith [hu.1]
  have hint2 : IntervalIntegrable (fun u : ℝ ↦
      (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 - u) ^ (-3 : ℝ)) MeasureTheory.volume 0 2 := by
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using intervalIntegrable_quad_mul_rpow
      (c := 3) (s := -1) (p := -3) fun u hu ↦ by linarith [hu.2]
  rw [intervalIntegral.integral_add hint1 hint2]
  have hval1 : ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 + u) ^ (-3 : ℝ) =
      1 / 2 * Real.log 5 - 1 / 2 * Real.log 3 - 11 / 45 := by
    have hsub : ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 + u) ^ (-3 : ℝ) =
        ∫ t in (3 : ℝ)..5, (1 / 2 * t ^ (-1 : ℝ) + (-9 / 2) * t ^ (-2 : ℝ) +
          10 * t ^ (-3 : ℝ)) := by
      have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 2)
        (fun t : ℝ ↦ 1 / 2 * t ^ (-1 : ℝ) + (-9 / 2) * t ^ (-2 : ℝ) + 10 * t ^ (-3 : ℝ)) 3
      rw [add_zero, show (3 + 2 : ℝ) = 5 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have h3u : 0 < 3 + u := by linarith [(Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu).1]
      rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h3u.le,
        Real.rpow_neg h3u.le, Real.rpow_neg h3u.le, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_natCast]
      field_simp [h3u.ne']; ring
    rw [hsub, integral_inv_poly_123 3 5 (by norm_num) (by norm_num),
      show (5 : ℝ) ^ (-2 : ℝ) = 1 / 25 by norm_num,
      show (3 : ℝ) ^ (-2 : ℝ) = 1 / 9 by norm_num]
    ring
  have hval2 : ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 - u) ^ (-3 : ℝ) =
      1 / 2 * Real.log 3 - 5 / 9 := by
    have hsub : ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (3 - u) ^ (-3 : ℝ) =
        ∫ t in (1 : ℝ)..3, (1 / 2 * t ^ (-1 : ℝ) + (-3 / 2) * t ^ (-2 : ℝ) +
          1 * t ^ (-3 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2)
        (fun t : ℝ ↦ 1 / 2 * t ^ (-1 : ℝ) + (-3 / 2) * t ^ (-2 : ℝ) + 1 * t ^ (-3 : ℝ)) 3
      rw [sub_zero, show (3 - 2 : ℝ) = 1 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have h3u : 0 < 3 - u := by linarith [(Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu).2]
      rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h3u.le,
        Real.rpow_neg h3u.le, Real.rpow_neg h3u.le, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_natCast]
      field_simp [h3u.ne']; ring
    rw [hsub, integral_inv_poly_123 1 3 (by norm_num) (by norm_num),
      show (3 : ℝ) ^ (-2 : ℝ) = 1 / 9 by norm_num,
      show (1 : ℝ) ^ (-2 : ℝ) = 1 by norm_num, Real.log_one]
    ring
  rw [hval1, hval2]; ring

/-- Sharp two-sided bounds for odd unit weights `j = 2 * m + 1` (`m ≥ 1`):
`1 / 20 * C_{1, θ} * (2m + 1)^{-1 - 2θ} ≤ w_{2m + 1} ≤ 2 / 3 * C_{1, θ} * (2m + 1)^{-1 - 2θ}`. -/
theorem huangObermanUnitWeight_odd_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    1 / 20 * huangObermanConst θ * (2 * (m : ℝ) + 1) ^ (-1 - 2 * θ) ≤
        huangObermanUnitWeight θ (2 * m + 1) ∧
      huangObermanUnitWeight θ (2 * m + 1) ≤
        2 / 3 * huangObermanConst θ * (2 * (m : ℝ) + 1) ^ (-1 - 2 * θ) := by
  rw [huangObermanUnitWeight_odd_eq_integral hθ0 hθ1 hm]
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  set k : ℝ := 2 * (m : ℝ) + 1
  have hk3 : 3 ≤ k := by dsimp [k]; exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  have hkpos : 0 < k := by linarith
  set a : ℝ := 1 + 2 * θ
  have hfactor :
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
          ((k + u) ^ (-1 - 2 * θ) + (k - u) ^ (-1 - 2 * θ)) =
        k ^ (-1 - 2 * θ) * ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
          ((1 + u / k) ^ (-a) + (1 - u / k) ^ (-a)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) 2 := Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu
    have hp : 0 < 1 + u / k := by linarith [div_nonneg hu'.1 hkpos.le]
    have hm' : 0 < 1 - u / k := by
      have : u / k ≤ 2 / 3 := (div_le_div_of_nonneg_right hu'.2 hkpos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk3)
      linarith
    have h1 : k ^ (-a) * (1 + u / k) ^ (-a) = (k + u) ^ (-a) := by
      rw [← Real.mul_rpow hkpos.le hp.le, mul_add, mul_one, mul_div_cancel₀ u hkpos.ne']
    have h2 : k ^ (-a) * (1 - u / k) ^ (-a) = (k - u) ^ (-a) := by
      rw [← Real.mul_rpow hkpos.le hm'.le, mul_sub, mul_one, mul_div_cancel₀ u hkpos.ne']
    rw [show (-1 - 2 * θ : ℝ) = -a by dsimp [a]; ring, ← h1, ← h2]
    ring
  have hibp := integral_quadratic_weight_inv_pow_eq_sub hk3 a
  have hibp3 := integral_quadratic_weight_inv_pow_eq_sub (k := 3) le_rfl 3
  have hint_fn : ∀ (r b : ℝ), 3 ≤ r → IntervalIntegrable (fun u : ℝ ↦ (u * (2 - u) ^ 3 / 24) *
      (b * (b + 1) / r ^ 2 * ((1 + u / r) ^ (-b - 2) + (1 - u / r) ^ (-b - 2))))
      MeasureTheory.volume 0 2 := fun r b hr ↦ by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
      (continuousOn_const.mul ((ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_).add
        (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_))))
    · have hu' := Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu
      linarith [div_nonneg hu'.1 (by linarith : 0 ≤ r)]
    · have hu' := Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu
      have : u / r ≤ 2 / 3 := (div_le_div_of_nonneg_right hu'.2 (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr)
      linarith
  have hpeano_nn : 0 ≤ ∫ u in (0 : ℝ)..2, (u * (2 - u) ^ 3 / 24) *
      (a * (a + 1) / k ^ 2 * ((1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2))) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1
    have hpow : 0 ≤ (2 - u) ^ 3 := pow_nonneg (by linarith [hu.2]) 3
    have huk : u / k ≤ 2 / 3 := (div_le_div_of_nonneg_right hu.2 hkpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk3)
    have ha_pos : 0 ≤ a := by dsimp [a]; linarith
    have hsum : 0 ≤ (1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2) :=
      add_nonneg (Real.rpow_nonneg (by linarith [div_nonneg hu0 hkpos.le]) _)
        (Real.rpow_nonneg (by linarith) _)
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hsum)
  have hpeano_le :
      ∫ u in (0 : ℝ)..2, (u * (2 - u) ^ 3 / 24) *
          (a * (a + 1) / k ^ 2 * ((1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2))) ≤
        ∫ u in (0 : ℝ)..2, (u * (2 - u) ^ 3 / 24) *
          (3 * (3 + 1) / 3 ^ 2 * ((1 + u / 3) ^ (-3 - 2 : ℝ) + (1 - u / 3) ^ (-3 - 2 : ℝ))) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hint_fn k a hk3) (hint_fn 3 3 le_rfl)
      fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1
    have hpow : 0 ≤ (2 - u) ^ 3 := pow_nonneg (by linarith [hu.2]) 3
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcoeff : a * (a + 1) / k ^ 2 ≤ 3 * (3 + 1) / 3 ^ 2 :=
      div_le_div₀ (by positivity) (by dsimp [a]; nlinarith) (by norm_num) (by nlinarith)
    have huk0 : 0 ≤ u / k := div_nonneg hu0 hkpos.le
    have huk1 : u / k ≤ u / 3 := div_le_div_of_nonneg_left hu0 (by norm_num) hk3
    have hu3_lt : u / 3 < 1 := by linarith [hu.2]
    have hsum1 : (1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2) ≤
        (1 + u / k) ^ (-5 : ℝ) + (1 - u / k) ^ (-5 : ℝ) := by
      have hsub_le := symm_rpow_add_le_of_exponent_le (b₁ := a + 2) (b₂ := 5) huk0
        (lt_of_le_of_lt huk1 hu3_lt) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
      simpa only [show -(a + 2) = -a - 2 by ring,
        show (-5 : ℝ) = -(5 : ℝ) by norm_num] using hsub_le
    have hsum2 := symm_rpow_five_add_mono huk0 huk1 hu3_lt
    have hsum_nn : 0 ≤ (1 + u / k) ^ (-a - 2) + (1 - u / k) ^ (-a - 2) :=
      add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    rw [show (-3 - 2 : ℝ) = -5 by norm_num]
    exact mul_le_mul hcoeff (hsum1.trans hsum2) hsum_nn (by positivity)
  have hlow_int : 1 / 20 ≤ ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
      ((1 + u / k) ^ (-a) + (1 - u / k) ^ (-a)) := by
    have heq3 := integral_odd_three_eq_log
    rw [hibp3] at heq3
    linarith [Real.log_five_gt_d9]
  have hupp_int : ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
      ((1 + u / k) ^ (-a) + (1 - u / k) ^ (-a)) ≤ 2 / 3 := by linarith
  change _ ≤ huangObermanConst θ * ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
    ((k + u) ^ (-1 - 2 * θ) + (k - u) ^ (-1 - 2 * θ)) ∧ _
  rw [hfactor]
  have hka_nn : 0 ≤ k ^ (-1 - 2 * θ) := Real.rpow_nonneg hkpos.le _
  constructor
  · calc 1 / 20 * huangObermanConst θ * k ^ (-1 - 2 * θ)
        = huangObermanConst θ * (k ^ (-1 - 2 * θ) * (1 / 20)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow_int hka_nn) hC
  · calc _ ≤ huangObermanConst θ * (k ^ (-1 - 2 * θ) * (2 / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupp_int hka_nn) hC
      _ = 2 / 3 * huangObermanConst θ * k ^ (-1 - 2 * θ) := by ring

/-- Two-sided decay bounds for `huangObermanUnitWeight θ j` (`j ≠ 0`) and `0 < θ < 1`. -/
theorem huangObermanUnitWeight_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {j : ℤ}
    (hj : j ≠ 0) :
    huangObermanLowerBound θ * (j.natAbs : ℝ) ^ (-1 - 2 * θ) ≤ huangObermanUnitWeight θ j ∧
      huangObermanUnitWeight θ j ≤ huangObermanUpperBound θ * (j.natAbs : ℝ) ^ (-1 - 2 * θ) := by
  have hsym : huangObermanUnitWeight θ j = huangObermanUnitWeight θ (j.natAbs : ℤ) := by
    rcases Int.natAbs_eq j with hpos | hneg
    · conv_lhs => rw [hpos]
    · conv_lhs => rw [hneg, huangObermanUnitWeight_neg]
  rw [hsym]
  have hk0 : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hj
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  rw [huangObermanLowerBound_def, huangObermanUpperBound_def]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)) with hk1 | hk2
  · rw [← hk1]
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have ⟨hlo, hhi⟩ := huangObermanUnitWeight_one_bounds hθ0 hθ1
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) hC) hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC)⟩
  · rcases Nat.even_or_odd j.natAbs with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hcast : (j.natAbs : ℤ) = 2 * (m : ℤ) := by omega
      have hcastR : (j.natAbs : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : j.natAbs = 2 * m)
      rw [hcast, hcastR]
      have ⟨hlo, hhi⟩ := huangObermanUnitWeight_even_bounds hθ0 hθ1 hm1
      have hrp : 0 ≤ (2 * (m : ℝ)) ^ (-1 - 2 * θ) := Real.rpow_nonneg (by positivity) _
      constructor
      · refine le_trans ?_ hlo
        have hcoeff : (1 / 20 : ℝ) * huangObermanConst θ ≤ 32 / 81 * huangObermanConst θ :=
          mul_le_mul_of_nonneg_right (by norm_num) hC
        exact mul_le_mul_of_nonneg_right hcoeff hrp
      · exact hhi.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hC) hrp)
    · have hm1 : 1 ≤ m := by omega
      have hcast : (j.natAbs : ℤ) = 2 * (m : ℤ) + 1 := by omega
      have hcastR : (j.natAbs : ℝ) = 2 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : j.natAbs = 2 * m + 1)
      rw [hcast, hcastR]
      have ⟨hlo, hhi⟩ := huangObermanUnitWeight_odd_bounds hθ0 hθ1 hm1
      have hrp : 0 ≤ (2 * (m : ℝ) + 1) ^ (-1 - 2 * θ) := Real.rpow_nonneg (by positivity) _
      constructor
      · exact hlo.trans_eq (by ring)
      · exact hhi.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_right _ _)) hC) hrp)

/-- Two-sided algebraic decay bounds for the scaled Huang–Oberman quadrature weights:
for `0 < θ < 1`, `0 < h`, and `j ≠ 0`,
`huangObermanLowerBound θ * h / |(j : ℝ) * h| ^ (1 + 2 * θ) ≤ huangObermanWeight θ h j` and
`huangObermanWeight θ h j ≤ huangObermanUpperBound θ * h / |(j : ℝ) * h| ^ (1 + 2 * θ)`. -/
theorem huangObermanWeight_bounds {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    {j : ℤ} (hj : j ≠ 0) :
    huangObermanLowerBound θ * h / |(j : ℝ) * h| ^ (1 + 2 * θ) ≤ huangObermanWeight θ h j ∧
      huangObermanWeight θ h j ≤ huangObermanUpperBound θ * h / |(j : ℝ) * h| ^ (1 + 2 * θ) := by
  have ⟨hlo, hhi⟩ := huangObermanUnitWeight_bounds hθ0 hθ1 hj
  have hscale : ∀ C : ℝ, C * h / |(j : ℝ) * h| ^ (1 + 2 * θ) =
      h ^ (-2 * θ) * (C * (j.natAbs : ℝ) ^ (-1 - 2 * θ)) := fun C ↦ by
    have hj_abs : |(j : ℝ)| = (j.natAbs : ℝ) := by
      rcases Int.natAbs_eq j with hpos | hneg
      · conv_lhs => rw [hpos]
        simp
      · conv_lhs => rw [hneg]
        simp
    have hj_pos : (0 : ℝ) < (j.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hj
    have hh_add : h ^ (1 + 2 * θ) = h * h ^ (2 * θ) := by
      rw [Real.rpow_add hh, Real.rpow_one]
    rw [abs_mul, abs_of_pos hh, hj_abs, Real.mul_rpow hj_pos.le hh.le,
      show (-1 - 2 * θ : ℝ) = -(1 + 2 * θ) by ring,
      show (-2 * θ : ℝ) = -(2 * θ) by ring,
      Real.rpow_neg hj_pos.le, Real.rpow_neg hh.le, hh_add]
    field_simp [hh.ne', (Real.rpow_pos_of_pos hh _).ne', (Real.rpow_pos_of_pos hj_pos _).ne']
  rw [hscale (huangObermanLowerBound θ), hscale (huangObermanUpperBound θ), huangObermanWeight_def]
  have hhpow : 0 ≤ h ^ (-2 * θ) := Real.rpow_nonneg hh.le _
  exact ⟨mul_le_mul_of_nonneg_left hlo hhpow, mul_le_mul_of_nonneg_left hhi hhpow⟩

/-- Strict positivity of `huangObermanUnitWeight θ j` for `j ≠ 0` and `0 < θ < 1`. -/
theorem huangObermanUnitWeight_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {j : ℤ} (hj : j ≠ 0) :
    0 < huangObermanUnitWeight θ j := by
  have hk_pos : (0 : ℝ) < (j.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hj
  have h1 : 0 < huangObermanLowerBound θ * (j.natAbs : ℝ) ^ (-1 - 2 * θ) :=
    mul_pos (huangObermanLowerBound_pos hθ0 hθ1) (Real.rpow_pos_of_pos hk_pos _)
  exact lt_of_lt_of_le h1 (huangObermanUnitWeight_bounds hθ0 hθ1 hj).1

/-- Nonnegativity of `huangObermanUnitWeight θ j` for all `j : ℤ` and `0 < θ < 1`. -/
theorem huangObermanUnitWeight_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : ℤ) :
    0 ≤ huangObermanUnitWeight θ j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · exact (huangObermanUnitWeight_pos hθ0 hθ1 hj).le

/-- Strict positivity of `huangObermanWeight θ h j` for `0 < θ < 1`, `0 < h`, and `j ≠ 0`. -/
theorem huangObermanWeight_pos {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    {j : ℤ} (hj : j ≠ 0) : 0 < huangObermanWeight θ h j := by
  rw [huangObermanWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos hh _) (huangObermanUnitWeight_pos hθ0 hθ1 hj)

/-- Nonnegativity of `huangObermanWeight θ h j` for `0 < θ < 1` and `0 ≤ h`. -/
theorem huangObermanWeight_nonneg {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 ≤ h) (j : ℤ) :
    0 ≤ huangObermanWeight θ h j := by
  rw [huangObermanWeight_def]
  exact mul_nonneg (Real.rpow_nonneg hh _) (huangObermanUnitWeight_nonneg hθ0 hθ1 j)

/-- Summability of `huangObermanUnitWeight θ` over `ℤ` for `0 < θ < 1`. -/
theorem summable_huangObermanUnitWeight {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Summable (huangObermanUnitWeight θ) := by
  have hp : Summable (fun j : ℤ ↦ huangObermanUpperBound θ * |(j : ℝ)| ^ (-(1 + 2 * θ))) :=
    (Real.summable_abs_int_rpow (by linarith : 1 < 1 + 2 * θ)).mul_left _
  refine Summable.of_nonneg_of_le (huangObermanUnitWeight_nonneg hθ0 hθ1) (fun j ↦ ?_) hp
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [huangObermanUnitWeight_zero, Int.cast_zero, abs_zero]
    exact mul_nonneg (huangObermanUpperBound_pos hθ0 hθ1).le (Real.rpow_nonneg le_rfl _)
  · have hle := (huangObermanUnitWeight_bounds hθ0 hθ1 hj).2
    have hj_abs : (j.natAbs : ℝ) = |(j : ℝ)| := by
      rcases Int.natAbs_eq j with hpos | hneg
      · conv_rhs => rw [hpos]
        simp
      · conv_rhs => rw [hneg]
        simp
    rw [hj_abs, show (-1 - 2 * θ : ℝ) = -(1 + 2 * θ) by ring] at hle
    exact hle

/-- Summability of `huangObermanWeight θ h` over `ℤ` for `0 < θ < 1`. -/
theorem summable_huangObermanWeight {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : ℝ) :
    Summable (huangObermanWeight θ h) := by
  rw [show huangObermanWeight θ h = fun j ↦ h ^ (-2 * θ) * huangObermanUnitWeight θ j from
    funext (huangObermanWeight_def θ h)]
  exact (summable_huangObermanUnitWeight hθ0 hθ1).mul_left (h ^ (-2 * θ))

end WeightBounds

/-! ### 5. Exact Total Weight Sum -/

section TotalSum

private lemma unitWeight_partial_sum_odd {θ : ℝ} (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K + 1), huangObermanUnitWeight θ (j + 1) =
      huangObermanConst θ / (2 - 2 * θ) - huangObermanKernelGDeriv2 θ 1 -
        3 / 2 * huangObermanKernelGDeriv θ (2 * (K : ℝ) + 1) -
        huangObermanKernelG θ (2 * (K : ℝ) + 1) -
        1 / 2 * huangObermanKernelGDeriv θ (2 * (K : ℝ) + 3) +
        huangObermanKernelG θ (2 * (K : ℝ) + 3) := by
  induction K with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
      huangObermanUnitWeight_one]
    norm_num; ring
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hK1 : 1 ≤ K + 1 := by omega
    have heven : huangObermanUnitWeight θ (((2 * K + 1 : ℕ) : ℤ) + 1) =
        huangObermanUnitWeight θ (2 * (K + 1 : ℕ)) := by
      rw [show (((2 * K + 1 : ℕ) : ℤ) + 1) = 2 * ((K + 1 : ℕ) : ℤ) by omega]
    have hodd : huangObermanUnitWeight θ (((2 * K + 2 : ℕ) : ℤ) + 1) =
        huangObermanUnitWeight θ (2 * (K + 1 : ℕ) + 1) := by
      rw [show (((2 * K + 2 : ℕ) : ℤ) + 1) = 2 * ((K + 1 : ℕ) : ℤ) + 1 by omega]
    rw [heven, hodd, huangObermanUnitWeight_even θ hK1, huangObermanUnitWeight_odd θ hK1]
    push_cast; ring_nf

private lemma summable_unitWeight_succ {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Summable (fun j : ℕ ↦ huangObermanUnitWeight θ (j + 1)) := by
  let g : ℕ → ℝ := fun n ↦ huangObermanUnitWeight θ (n : ℤ)
  have hg : Summable g :=
    (summable_huangObermanUnitWeight hθ0 hθ1).comp_injective Nat.cast_injective
  have heq : (fun j : ℕ ↦ huangObermanUnitWeight θ ((j : ℤ) + 1)) = fun j ↦ g (j + 1) := by
    ext j; simp [g]
  rw [heq, summable_nat_add_iff 1]
  exact hg

private lemma tendsto_two_mul_add_one :
    Filter.Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) + 1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨Nat.ceil (max b 0), fun K hK ↦ by
      linarith [(le_max_left b 0).trans (Nat.le_of_ceil_le hK),
        (le_max_right b 0).trans (Nat.le_of_ceil_le hK)]⟩

/-- Exact sum of the positive-index unit weights:
`∑' j : ℕ, huangObermanUnitWeight θ (j + 1) = huangObermanConst θ / (2 * θ * (1 - θ))`. -/
theorem tsum_huangObermanUnitWeight_pos_part {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑' j : ℕ, huangObermanUnitWeight θ (j + 1) =
      huangObermanConst θ / (2 * θ * (1 - θ)) := by
  have hs_nat := summable_unitWeight_succ hθ0 hθ1
  have hsubseq : Filter.Tendsto (fun K : ℕ ↦ 2 * K + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun K hK ↦ by omega⟩
  have htend1 := hs_nat.hasSum.tendsto_sum_nat.comp hsubseq
  have hrem_eq : ∀ K : ℕ,
      ∑ j ∈ Finset.range (2 * K + 1), huangObermanUnitWeight θ (j + 1) =
        huangObermanConst θ / (2 * θ * (1 - θ)) +
          huangObermanKernelGDeriv2 θ (2 * (K : ℝ) + 1) +
          huangObermanConst θ * ∫ u in (0 : ℝ)..2,
            (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (2 * (K : ℝ) + 1 + u) ^ (-1 - 2 * θ) := by
    intro K
    set c : ℝ := 2 * (K : ℝ) + 1
    have hc1 : 1 ≤ c := by dsimp [c]; linarith [show (0 : ℝ) ≤ K by positivity]
    have hshift := integral_quadratic_shift_right hθ0 hθ1 hc1
    have hsub :
        ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (c + u) ^ (-1 - 2 * θ) =
          ∫ t in c..(c + 2),
            (1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ) := by
      have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 2)
        (fun t : ℝ ↦ (1 - 3 / 2 * (t - c) + 1 / 2 * (t - c) ^ 2) * t ^ (-1 - 2 * θ)) c
      simpa only [add_sub_cancel_left, add_zero] using h
    rw [unitWeight_partial_sum_odd K, hsub, hshift, huangObermanKernelGDeriv2_one]
    have hconst : huangObermanConst θ / (2 - 2 * θ) - -(huangObermanConst θ / (2 * θ)) =
        huangObermanConst θ / (2 * θ * (1 - θ)) := by
      field_simp [(by linarith : 2 * θ ≠ 0), (by linarith : 1 - θ ≠ 0)]; ring
    rw [show c + 2 = 2 * (K : ℝ) + 3 by dsimp [c]; ring] at hshift ⊢
    linear_combination hconst
  have htend_G2 : Filter.Tendsto (fun K : ℕ ↦ huangObermanKernelGDeriv2 θ (2 * (K : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    simp_rw [huangObermanKernelGDeriv2_def]
    have hpow : Filter.Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1) ^ (-2 * θ))
        Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * θ)).comp
        tendsto_two_mul_add_one).congr (fun K ↦ by simp [neg_mul])
    simpa using hpow.const_mul (-(huangObermanConst θ / (2 * θ)))
  have htend_int : Filter.Tendsto (fun K : ℕ ↦ huangObermanConst θ *
      ∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
        (2 * (K : ℝ) + 1 + u) ^ (-1 - 2 * θ)) Filter.atTop (nhds 0) := by
    have hbound : ∀ K : ℕ, ‖∫ u in (0 : ℝ)..2, (1 - 3 / 2 * u + 1 / 2 * u ^ 2) *
        (2 * (K : ℝ) + 1 + u) ^ (-1 - 2 * θ)‖ ≤ 2 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := by
      intro K
      rw [Real.norm_eq_abs]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      have hle_pt : ∀ u ∈ Set.Icc (0 : ℝ) 2,
          |(1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (2 * (K : ℝ) + 1 + u) ^ (-1 - 2 * θ)| ≤
            (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := fun u hu ↦ by
        have hKpos : 0 < 2 * (K : ℝ) + 1 := by positivity
        have hupos : 0 < 2 * (K : ℝ) + 1 + u := by linarith [hu.1]
        have hp_abs : |1 - 3 / 2 * u + 1 / 2 * u ^ 2| ≤ 1 := by
          have h1 : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have h2 : |1 - u / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
          calc |1 - 3 / 2 * u + 1 / 2 * u ^ 2|
              = |1 - u| * |1 - u / 2| := by
                rw [show 1 - 3 / 2 * u + 1 / 2 * u ^ 2 = (1 - u) * (1 - u / 2) by ring, abs_mul]
            _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hpow_le := Real.rpow_le_rpow_of_nonpos hKpos (by linarith [hu.1] :
          2 * (K : ℝ) + 1 ≤ 2 * (K : ℝ) + 1 + u) (by linarith : -1 - 2 * θ ≤ 0)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hupos.le _)]
        calc _ ≤ 1 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) :=
              mul_le_mul hp_abs hpow_le (Real.rpow_nonneg hupos.le _) zero_le_one
          _ = _ := one_mul _
      have hint_abs : IntervalIntegrable (fun u : ℝ ↦
          |(1 - 3 / 2 * u + 1 / 2 * u ^ 2) * (2 * (K : ℝ) + 1 + u) ^ (-1 - 2 * θ)|)
          MeasureTheory.volume 0 2 := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.abs (ContinuousOn.mul (by fun_prop)
          (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_)))
        linarith [(Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hu).1,
          show (0 : ℝ) ≤ K by positivity]
      calc _ ≤ ∫ _ in (0 : ℝ)..2, (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) :=
            intervalIntegral.integral_mono_on (by norm_num) hint_abs intervalIntegrable_const hle_pt
        _ = 2 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpow : Filter.Tendsto (fun K : ℕ ↦ 2 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ))
          Filter.atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + 2 * θ)).comp
          tendsto_two_mul_add_one).congr (fun K ↦ by simp [show -(1 + 2 * θ) = -1 - 2 * θ by ring])
      simpa using h1.const_mul 2
    simpa using (squeeze_zero_norm hbound hpow).const_mul (huangObermanConst θ)
  have htend2 : Filter.Tendsto (fun K : ℕ ↦
      ∑ j ∈ Finset.range (2 * K + 1), huangObermanUnitWeight θ (j + 1))
      Filter.atTop (nhds (huangObermanConst θ / (2 * θ * (1 - θ)))) := by
    simp_rw [hrem_eq]
    simpa using (tendsto_const_nhds.add htend_G2).add htend_int
  exact tendsto_nhds_unique htend1 htend2

/-- Exact sum of the unit weights `huangObermanUnitWeight θ` over `ℤ`:
`∑' j : ℤ, huangObermanUnitWeight θ j = huangObermanConst θ / (θ * (1 - θ))`. -/
theorem tsum_huangObermanUnitWeight {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑' j : ℤ, huangObermanUnitWeight θ j = huangObermanConst θ / (θ * (1 - θ)) := by
  have hs_pos := summable_unitWeight_succ hθ0 hθ1
  have hs_neg : Summable (fun j : ℕ ↦ huangObermanUnitWeight θ (-(j + 1 : ℤ))) := by
    simpa only [huangObermanUnitWeight_neg] using hs_pos
  rw [tsum_of_add_one_of_neg_add_one hs_pos hs_neg, huangObermanUnitWeight_zero]
  simp_rw [show ∀ j : ℕ, huangObermanUnitWeight θ (-(↑j + 1)) =
      huangObermanUnitWeight θ (↑j + 1) from fun j ↦ huangObermanUnitWeight_neg θ (↑j + 1)]
  rw [tsum_huangObermanUnitWeight_pos_part hθ0 hθ1]
  field_simp [hθ0.ne', (by linarith : 1 - θ ≠ 0)]
  ring

/-- `HasSum` statement for `huangObermanWeight θ h` over `ℤ` for `0 < θ < 1` and `0 < h`. -/
theorem hasSum_huangObermanWeight {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h) :
    HasSum (huangObermanWeight θ h)
      ((2 : ℝ) ^ (2 * θ) * Real.Gamma ((2 * θ + 1) / 2) /
        (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (2 - θ)) * h ^ (-2 * θ)) := by
  have hsum := (summable_huangObermanWeight hθ0 hθ1 h).hasSum
  convert hsum using 1
  rw [show huangObermanWeight θ h = fun j ↦ h ^ (-2 * θ) * huangObermanUnitWeight θ j from
    funext (huangObermanWeight_def θ h), tsum_mul_left, tsum_huangObermanUnitWeight hθ0 hθ1,
    huangObermanConst_eq]
  have hgamma : Real.Gamma (2 - θ) = (1 - θ) * Real.Gamma (1 - θ) := by
    rw [show (2 - θ : ℝ) = (1 - θ) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (2 * θ - 1) = (2 : ℝ) ^ (2 * θ) := by
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  rw [hgamma, show (1 + 2 * θ : ℝ) / 2 = (2 * θ + 1) / 2 by ring]
  have hgam_ne : Real.Gamma (1 - θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [← hpow2]
  field_simp [hθ0.ne', (by linarith : 1 - θ ≠ 0), hgam_ne, hpi_ne]

/-- Exact total sum of the Huang–Oberman quadrature weights over `ℤ`:
`∑' j : ℤ, huangObermanWeight θ h j = 2^{2θ} Γ((2θ + 1)/2) / (π^{1/2} Γ(2 - θ)) · h^{-2θ}`. -/
theorem tsum_huangObermanWeight {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h) :
    ∑' j : ℤ, huangObermanWeight θ h j =
      (2 : ℝ) ^ (2 * θ) * Real.Gamma ((2 * θ + 1) / 2) /
        (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (2 - θ)) * h ^ (-2 * θ) :=
  (hasSum_huangObermanWeight hθ0 hθ1 hh).tsum_eq

end TotalSum

end PaperLib.NumericalAnalysis
