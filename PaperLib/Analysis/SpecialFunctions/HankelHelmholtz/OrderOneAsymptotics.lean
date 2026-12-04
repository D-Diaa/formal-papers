module

public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Order-One Large-Argument Asymptotics for Bessel and Hankel Functions

This module establishes `O(x^{-(3/2)})` leading large-argument asymptotics on `[1, ∞)` for the
order-one Bessel and outgoing cylindrical Hankel functions `Real.besselJ 1`, `Real.besselYInt 1`,
`Complex.hankelH1Int 1`, and `Complex.hankelH1 1`, proves the `O(x^{-(3/2)})` Sommerfeld
radiation cancellation `H_1^{(1)}(x) + i H_0^{(1)}(x) = O(x^{-(3/2)})`, and records
nonvanishing witnesses on `[1, ∞)`. All results hold under standard Lean axioms.

1. **Order-one Bessel function of the first kind**: Watson's exact amplitude representation for
   `Real.besselJ` at `ν = 1` with phase `x - 3π / 4` yields `O(x^{-(3/2)})` error.
2. **Order-one Weber–Bessel function of the second kind**: combining the `O(x^{-(3/2)})`
   order-zero error `Y_0(x) - √(2 / (π x)) sin(x - π / 4)`, Bessel's differential equation
   `Y_0'' + Y_0 = -x⁻¹ Y_0' = x⁻¹ Y_1`, and the Sonin–Pólya bound `|Y_1(x)| = O(x^{-1/2})` via
   the Mean Value Theorem on `[x, x + 1]` and the Mean Value Inequality on `[x, c]` avoids any
   second-order integral differentiation and yields `|Y_1(x) - √(2 / (π x)) sin(x - 3π / 4)| =
   O(x^{-(3/2)})`.
3. **Order-one outgoing Hankel asymptotics and Sommerfeld cancellation**: combining `J_1` and
   `Y_1` gives `H_1^{(1)}(x) = √(2 / (π x)) exp(i (x - 3π / 4)) + O(x^{-(3/2)})` for both
   `Complex.hankelH1Int 1` and `Complex.hankelH1 1`, and using `exp(i (x - 3π / 4)) =
   -i exp(i (x - π / 4))` yields `H_1^{(1)}(x) + i H_0^{(1)}(x) = O(x^{-(3/2)})`.
4. **Nonvanishing witnesses**: extracting large arguments where the leading trigonometric phase
   equals `1` shows that `Real.besselJ 1`, `Real.besselYInt 1`, and `Complex.hankelH1 1` do not
   vanish identically on `[1, ∞)`.

## Main declarations

* `Real.exists_abs_besselJ_one_sub_cos_le`, `Real.exists_abs_besselYInt_one_sub_sin_le`.
* `Complex.exists_norm_hankelH1Int_one_sub_le`, `Complex.exists_norm_hankelH1_one_sub_le`,
  `Complex.exists_norm_hankelH1_one_add_I_mul_zero_le`.
* `Real.exists_besselJ_one_ne_zero`, `Real.exists_besselYInt_one_ne_zero`,
  `Complex.exists_hankelH1_one_ne_zero`.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

private lemma sqrt_two_div_pi_mul_eq (x : ℝ) (hx : 0 < x) :
    Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx.le]

namespace Real

/-! ### Order-one Bessel function `J_1` asymptotic -/

/-- **Large-argument asymptotic of `Real.besselJ 1 x`**:
`|J_1(x) - √(2 / (π x)) cos(x - 3π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ))` for all `1 ≤ x`. -/
theorem exists_abs_besselJ_one_sub_cos_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ 1 x - sqrt (2 / (π * x)) * cos (x - 3 * π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_hankelAmplitude_sub_sum_le (ν := 1) (by norm_num) 1
  refine ⟨sqrt (2 / π) * C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hph : hankelPhase 1 x = x - 3 * π / 4 := by
    rw [hankelPhase_def]; ring
  have hcos_eq : sqrt (2 / (π * x)) * cos (x - 3 * π / 4) =
      sqrt (2 / (π * x)) *
        (Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) * 1).re := by
    rw [hph, mul_one,
      show Complex.I * ((x - 3 * π / 4 : ℝ) : ℂ) = ((x - 3 * π / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  rw [besselJ_eq_sqrt_mul_re_hankelAmplitude (ν := 1) (by norm_num) hx0, hcos_eq,
    ← mul_sub, ← Complex.sub_re, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hre : |(Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) *
      (Complex.hankelAmplitude 1 x - 1)).re| ≤ C * x ^ (-(1 : ℝ)) := by
    calc |(Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) *
            (Complex.hankelAmplitude 1 x - 1)).re|
        ≤ ‖Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) *
            (Complex.hankelAmplitude 1 x - 1)‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.hankelAmplitude 1 x - 1‖ := by
            rw [norm_mul, Complex.norm_exp,
              show (Complex.I * (hankelPhase 1 x : ℂ)).re = 0 by simp,
              Real.exp_zero, one_mul]
      _ ≤ C * x ^ (-((1 : ℕ) : ℝ)) := by
            simpa [hankelCoeff_zero] using hbd x hx
      _ = C * x ^ (-(1 : ℝ)) := by norm_num
  have hre' : |(Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) * Complex.hankelAmplitude 1 x -
      Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) * 1).re| ≤ C * x ^ (-(1 : ℝ)) := by
    rwa [← mul_sub]
  calc sqrt (2 / (π * x)) *
        |(Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) * Complex.hankelAmplitude 1 x -
          Complex.exp (Complex.I * (hankelPhase 1 x : ℂ)) * 1).re|
      ≤ sqrt (2 / (π * x)) * (C * x ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hre' (sqrt_nonneg _)
    _ = sqrt (2 / π) * C * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 : ℝ))) := by
        rw [sqrt_two_div_pi_mul_eq x hx0]; ring
    _ = sqrt (2 / π) * C * x ^ (-(3 / 2 : ℝ)) := by
        rw [← rpow_add hx0]; congr 2; norm_num

/-! ### Order-one Weber–Bessel function `Y_1` asymptotic -/

private def y0Lead (x : ℝ) : ℝ :=
  sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) * sin (x - π / 4)

private def y0LeadDeriv (x : ℝ) : ℝ :=
  sqrt (2 / π) * (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * sin (x - π / 4) +
    x ^ (-(1 / 2 : ℝ)) * cos (x - π / 4))

private def y0LeadDeriv2 (x : ℝ) : ℝ :=
  sqrt (2 / π) * ((3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sin (x - π / 4) -
    x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4) -
    x ^ (-(1 / 2 : ℝ)) * sin (x - π / 4))

private def y0Err (x : ℝ) : ℝ :=
  besselYInt 0 x - sqrt (2 / (π * x)) * sin (x - π / 4)

private lemma y0Lead_eq_sqrt_mul_sin {x : ℝ} (hx : 0 < x) :
    y0Lead x = sqrt (2 / (π * x)) * sin (x - π / 4) := by
  rw [y0Lead, sqrt_two_div_pi_mul_eq x hx]

private lemma hasDerivAt_y0Lead {x : ℝ} (hx : 0 < x) :
    HasDerivAt y0Lead (y0LeadDeriv x) x := by
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) x :=
    (hasDerivAt_rpow_const (Or.inl hx.ne')).congr_deriv (by norm_num)
  have hsin : HasDerivAt (fun y : ℝ ↦ sin (y - π / 4)) (cos (x - π / 4)) x :=
    (((hasDerivAt_id' x).sub_const (π / 4)).sin).congr_deriv (by ring)
  refine ((hp1.const_mul (sqrt (2 / π))).mul hsin).congr_deriv ?_
  dsimp only [y0LeadDeriv]; ring

private lemma hasDerivAt_y0LeadDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt y0LeadDeriv (y0LeadDeriv2 x) x := by
  have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) x :=
    (hasDerivAt_rpow_const (Or.inl hx.ne')).congr_deriv (by norm_num)
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) x :=
    (hasDerivAt_rpow_const (Or.inl hx.ne')).congr_deriv (by norm_num)
  have hsin : HasDerivAt (fun y : ℝ ↦ sin (y - π / 4)) (cos (x - π / 4)) x :=
    (((hasDerivAt_id' x).sub_const (π / 4)).sin).congr_deriv (by ring)
  have hcos : HasDerivAt (fun y : ℝ ↦ cos (y - π / 4)) (-sin (x - π / 4)) x :=
    (((hasDerivAt_id' x).sub_const (π / 4)).cos).congr_deriv (by ring)
  have ht1 : HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ)) * sin (y - π / 4))
      (-(1 / 2 : ℝ) * (-(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) * sin (x - π / 4) +
        -(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4)) x :=
    (hp3.const_mul (-(1 / 2 : ℝ))).mul hsin
  have ht2 : HasDerivAt (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)) * cos (y - π / 4))
      (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4) +
        x ^ (-(1 / 2 : ℝ)) * -sin (x - π / 4)) x :=
    hp1.mul hcos
  refine ((ht1.add ht2).const_mul (sqrt (2 / π))).congr_deriv ?_
  dsimp only [y0LeadDeriv2]; ring

private lemma abs_y0LeadDeriv2_add_y0Lead_le {x : ℝ} (hx : 1 ≤ x) :
    |y0LeadDeriv2 x + y0Lead x| ≤ (7 / 4 * sqrt (2 / π)) * x ^ (-(3 / 2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have heq : y0LeadDeriv2 x + y0Lead x =
      sqrt (2 / π) * ((3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sin (x - π / 4) -
        x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4)) := by
    dsimp only [y0LeadDeriv2, y0Lead]; ring
  have h53 : x ^ (-(5 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h5_nn : 0 ≤ x ^ (-(5 / 2 : ℝ)) := rpow_nonneg hx0.le _
  have h3_nn : 0 ≤ x ^ (-(3 / 2 : ℝ)) := rpow_nonneg hx0.le _
  have h1 : |(3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sin (x - π / 4)| ≤
      (3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg h5_nn]
    calc (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * |sin (x - π / 4)|
        ≤ (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * 1 := by gcongr; exact abs_sin_le_one _
      _ ≤ (3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by linarith
  have h2 : |x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4)| ≤ x ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg h3_nn]
    calc x ^ (-(3 / 2 : ℝ)) * |cos (x - π / 4)|
        ≤ x ^ (-(3 / 2 : ℝ)) * 1 := by gcongr; exact abs_cos_le_one _
      _ = x ^ (-(3 / 2 : ℝ)) := mul_one _
  rw [heq, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  calc sqrt (2 / π) * |(3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sin (x - π / 4) -
          x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4)|
      ≤ sqrt (2 / π) * (|(3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sin (x - π / 4)| +
          |x ^ (-(3 / 2 : ℝ)) * cos (x - π / 4)|) := by
        gcongr; exact abs_sub _ _
    _ ≤ sqrt (2 / π) * ((3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ)) + x ^ (-(3 / 2 : ℝ))) := by
        gcongr
    _ = (7 / 4 * sqrt (2 / π)) * x ^ (-(3 / 2 : ℝ)) := by ring

private lemma hasDerivAt_y0Err {x : ℝ} (hx : 0 < x) :
    HasDerivAt y0Err (-besselYInt 1 x - y0LeadDeriv x) x := by
  have hev : y0Err =ᶠ[𝓝 x] fun y : ℝ ↦ besselYInt 0 y - y0Lead y :=
    (eventually_gt_nhds hx).mono fun y hy ↦ by
      dsimp only [y0Err]; rw [y0Lead_eq_sqrt_mul_sin hy]
  exact ((hasDerivAt_besselYInt_zero hx).sub (hasDerivAt_y0Lead hx)).congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_y0Err {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv y0Err) (deriv (deriv (besselYInt 0)) x - y0LeadDeriv2 x) x := by
  have hev : deriv y0Err =ᶠ[𝓝 x] fun y : ℝ ↦ deriv (besselYInt 0) y - y0LeadDeriv y :=
    (eventually_gt_nhds hx).mono fun y hy ↦ by
      dsimp only
      rw [(hasDerivAt_y0Err hy).deriv, deriv_besselYInt_zero hy]
  have hdY2 : DifferentiableAt ℝ (deriv (besselYInt 0)) x :=
    ((contDiffAt_besselYInt 0 hx).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  exact (hdY2.hasDerivAt.sub (hasDerivAt_y0LeadDeriv hx)).congr_of_eventuallyEq hev

private lemma deriv_y0Err_eq {x : ℝ} (hx : 0 < x) :
    deriv y0Err x = -(besselYInt 1 x - sqrt (2 / (π * x)) * sin (x - 3 * π / 4)) +
      (2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4) := by
  rw [(hasDerivAt_y0Err hx).deriv]
  have hcos : -cos (x - π / 4) = sin (x - 3 * π / 4) := by
    rw [show x - 3 * π / 4 = (x - π / 4) - π / 2 by ring, sin_sub_pi_div_two]
  have hrpow : x ^ (-(3 / 2 : ℝ)) = x⁻¹ * x ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_neg_one, ← rpow_add hx]; congr 1; norm_num
  have hlead : y0LeadDeriv x = -(2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4) +
      sqrt (2 / (π * x)) * cos (x - π / 4) := by
    dsimp only [y0LeadDeriv]
    rw [hrpow, sqrt_two_div_pi_mul_eq x hx]
    ring
  rw [hlead, ← hcos]
  ring

private lemma deriv_deriv_y0Err_eq {x : ℝ} (hx : 0 < x) :
    deriv (deriv y0Err) x =
      x⁻¹ * besselYInt 1 x - (y0LeadDeriv2 x + y0Lead x) - y0Err x := by
  rw [(hasDerivAt_deriv_y0Err hx).deriv]
  have hode := sq_mul_deriv_deriv_besselYInt_add 0 hx
  rw [deriv_besselYInt_zero hx] at hode
  have hode' : deriv (deriv (besselYInt 0)) x + besselYInt 0 x = x⁻¹ * besselYInt 1 x := by
    have hmul : x ^ 2 * (deriv (deriv (besselYInt 0)) x + besselYInt 0 x - x⁻¹ * besselYInt 1 x) =
        0 := by
      field_simp [hx.ne']
      linear_combination hode
    rcases mul_eq_zero.mp hmul with hx2 | hzero
    · exact False.elim (pow_ne_zero 2 hx.ne' hx2)
    · linarith
  have heq_lead : y0Lead x = sqrt (2 / (π * x)) * sin (x - π / 4) := y0Lead_eq_sqrt_mul_sin hx
  dsimp only [y0Err]
  rw [← heq_lead]
  linarith

/-- **Large-argument asymptotic of `Real.besselYInt 1 x`**:
`|Y_1(x) - √(2 / (π x)) sin(x - 3π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ))` for all `1 ≤ x`. -/
theorem exists_abs_besselYInt_one_sub_sin_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselYInt 1 x - sqrt (2 / (π * x)) * sin (x - 3 * π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_abs_besselYInt_zero_sub_sin_le
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselYInt_le_rpow_neg_half 1
  let C₂ : ℝ := C₁ + 7 / 4 * sqrt (2 / π) + C₀
  have hC₂ : 0 ≤ C₂ := by positivity
  have hbd2 : ∀ y : ℝ, 1 ≤ y → |deriv (deriv y0Err) y| ≤ C₂ * y ^ (-(3 / 2 : ℝ)) := fun y hy ↦ by
    have hy0 : 0 < y := by linarith
    have h1 : |y⁻¹ * besselYInt 1 y| ≤ C₁ * y ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hy0.le)]
      calc y⁻¹ * |besselYInt 1 y|
          ≤ y⁻¹ * (C₁ * y ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hbd₁ y hy) (inv_nonneg.mpr hy0.le)
        _ = C₁ * (y ^ (-(1 : ℝ)) * y ^ (-(1 / 2 : ℝ))) := by rw [rpow_neg_one]; ring
        _ = C₁ * y ^ (-(3 / 2 : ℝ)) := by rw [← rpow_add hy0]; congr 2; norm_num
    have h2 : |y0LeadDeriv2 y + y0Lead y| ≤ (7 / 4 * sqrt (2 / π)) * y ^ (-(3 / 2 : ℝ)) :=
      abs_y0LeadDeriv2_add_y0Lead_le hy
    have h3 : |y0Err y| ≤ C₀ * y ^ (-(3 / 2 : ℝ)) := hbd₀ y hy
    rw [deriv_deriv_y0Err_eq hy0]
    calc |y⁻¹ * besselYInt 1 y - (y0LeadDeriv2 y + y0Lead y) - y0Err y|
        ≤ |y⁻¹ * besselYInt 1 y - (y0LeadDeriv2 y + y0Lead y)| + |y0Err y| := abs_sub _ _
      _ ≤ |y⁻¹ * besselYInt 1 y| + |y0LeadDeriv2 y + y0Lead y| + |y0Err y| := by
            gcongr; exact abs_sub _ _
      _ ≤ C₁ * y ^ (-(3 / 2 : ℝ)) + 7 / 4 * sqrt (2 / π) * y ^ (-(3 / 2 : ℝ)) +
            C₀ * y ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = C₂ * y ^ (-(3 / 2 : ℝ)) := by simp only [C₂]; ring
  refine ⟨2 * C₀ + C₂ + 1 / 2 * sqrt (2 / π), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hmvt : ∃ c ∈ Ioo x (x + 1),
      deriv y0Err c = (y0Err (x + 1) - y0Err x) / (x + 1 - x) :=
    exists_hasDerivAt_eq_slope y0Err (deriv y0Err) (by linarith)
      (fun y hy ↦ (hasDerivAt_y0Err (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hasDerivAt_y0Err (by linarith [hy.1])).differentiableAt.hasDerivAt)
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hslope' : deriv y0Err c = y0Err (x + 1) - y0Err x := by
    simpa [sub_sub_cancel_left] using hslope
  have hcx1 : (x + 1) ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
  have hder_c : |deriv y0Err c| ≤ 2 * C₀ * x ^ (-(3 / 2 : ℝ)) := by
    rw [hslope']
    calc |y0Err (x + 1) - y0Err x|
        ≤ |y0Err (x + 1)| + |y0Err x| := abs_sub _ _
      _ ≤ C₀ * (x + 1) ^ (-(3 / 2 : ℝ)) + C₀ * x ^ (-(3 / 2 : ℝ)) :=
            add_le_add (hbd₀ (x + 1) (by linarith)) (hbd₀ x hx)
      _ ≤ C₀ * x ^ (-(3 / 2 : ℝ)) + C₀ * x ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = 2 * C₀ * x ^ (-(3 / 2 : ℝ)) := by ring
  have hmvi : ‖deriv y0Err c - deriv y0Err x‖ ≤ (C₂ * x ^ (-(3 / 2 : ℝ))) * (c - x) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv y0Err)
      (fun y hy ↦ ((hasDerivAt_deriv_y0Err (by linarith [hy.1])).differentiableAt.hasDerivAt
        ).hasDerivWithinAt)
      (fun y hy ↦ by
        have hy1 : 1 ≤ y := by linarith [hy.1]
        have hyx : y ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) :=
          rpow_le_rpow_of_nonpos hx0 hy.1 (by norm_num)
        rw [Real.norm_eq_abs]
        exact (hbd2 y hy1).trans (mul_le_mul_of_nonneg_left hyx hC₂))
      c ⟨hc.1.le, le_rfl⟩
  have hdiff_c_x : |deriv y0Err c - deriv y0Err x| ≤ C₂ * x ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    calc ‖deriv y0Err c - deriv y0Err x‖
        ≤ C₂ * x ^ (-(3 / 2 : ℝ)) * (c - x) := hmvi
      _ ≤ C₂ * x ^ (-(3 / 2 : ℝ)) * 1 := by
            gcongr; linarith [hc.2]
      _ = C₂ * x ^ (-(3 / 2 : ℝ)) := mul_one _
  have hder_x : |deriv y0Err x| ≤ (2 * C₀ + C₂) * x ^ (-(3 / 2 : ℝ)) := by
    calc |deriv y0Err x|
        = |deriv y0Err c - (deriv y0Err c - deriv y0Err x)| := by ring_nf
      _ ≤ |deriv y0Err c| + |deriv y0Err c - deriv y0Err x| := abs_sub _ _
      _ ≤ 2 * C₀ * x ^ (-(3 / 2 : ℝ)) + C₂ * x ^ (-(3 / 2 : ℝ)) := add_le_add hder_c hdiff_c_x
      _ = (2 * C₀ + C₂) * x ^ (-(3 / 2 : ℝ)) := by ring
  have htail : |(2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4)| ≤
      (1 / 2 * sqrt (2 / π)) * x ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith)),
      abs_of_nonneg (sqrt_nonneg _), sqrt_two_div_pi_mul_eq x hx0]
    calc (2 * x)⁻¹ * (sqrt (2 / π) * x ^ (-(1 / 2 : ℝ))) * |sin (x - π / 4)|
        ≤ (2 * x)⁻¹ * (sqrt (2 / π) * x ^ (-(1 / 2 : ℝ))) * 1 := by
            gcongr; exact abs_sin_le_one _
      _ = (1 / 2 * sqrt (2 / π)) * (x ^ (-(1 : ℝ)) * x ^ (-(1 / 2 : ℝ))) := by
            rw [rpow_neg_one]; ring
      _ = (1 / 2 * sqrt (2 / π)) * x ^ (-(3 / 2 : ℝ)) := by
            rw [← rpow_add hx0]; congr 2; norm_num
  have hrel : besselYInt 1 x - sqrt (2 / (π * x)) * sin (x - 3 * π / 4) =
      -deriv y0Err x + (2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4) := by
    rw [deriv_y0Err_eq hx0]; ring
  rw [hrel]
  calc |-deriv y0Err x + (2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4)|
      ≤ |-deriv y0Err x| + |(2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4)| := abs_add_le _ _
    _ = |deriv y0Err x| + |(2 * x)⁻¹ * sqrt (2 / (π * x)) * sin (x - π / 4)| := by rw [abs_neg]
    _ ≤ (2 * C₀ + C₂) * x ^ (-(3 / 2 : ℝ)) + (1 / 2 * sqrt (2 / π)) * x ^ (-(3 / 2 : ℝ)) :=
          add_le_add hder_x htail
    _ = (2 * C₀ + C₂ + 1 / 2 * sqrt (2 / π)) * x ^ (-(3 / 2 : ℝ)) := by ring

end Real

/-! ### Order-one outgoing Hankel asymptotics and Sommerfeld cancellation -/

namespace Complex

/-- **Large-argument asymptotic of `Complex.hankelH1Int 1 x`**:
`‖H_1^{(1)}(x) - √(2 / (π x)) exp (i (x - 3π / 4))‖ ≤ C * x ^ (-(3 / 2 : ℝ))` for `1 ≤ x`. -/
theorem exists_norm_hankelH1Int_one_sub_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖hankelH1Int 1 x -
          (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C_J, hC_J, hJ⟩ := Real.exists_abs_besselJ_one_sub_cos_le
  obtain ⟨C_Y, hC_Y, hY⟩ := Real.exists_abs_besselYInt_one_sub_sin_le
  refine ⟨C_J + C_Y, add_nonneg hC_J hC_Y, fun x hx ↦ ?_⟩
  have hsplit : hankelH1Int 1 x -
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.besselJ 1 x -
          Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - 3 * Real.pi / 4) : ℝ) : ℂ) +
        I * ((Real.besselYInt 1 x -
          Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - 3 * Real.pi / 4) : ℝ) : ℂ) := by
    rw [hankelH1Int_def, Int.cast_one,
      show I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ) = ((x - 3 * Real.pi / 4 : ℝ) : ℂ) * I by ring,
      exp_ofReal_mul_I]
    push_cast; ring
  rw [hsplit]
  calc ‖((Real.besselJ 1 x -
            Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - 3 * Real.pi / 4) : ℝ) : ℂ) +
          I * ((Real.besselYInt 1 x -
            Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - 3 * Real.pi / 4) : ℝ) : ℂ)‖
      ≤ |Real.besselJ 1 x - Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - 3 * Real.pi / 4)| +
          |Real.besselYInt 1 x -
            Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - 3 * Real.pi / 4)| := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    _ ≤ C_J * x ^ (-(3 / 2 : ℝ)) + C_Y * x ^ (-(3 / 2 : ℝ)) := add_le_add (hJ x hx) (hY x hx)
    _ = (C_J + C_Y) * x ^ (-(3 / 2 : ℝ)) := by ring

/-- **Large-argument asymptotic of `Complex.hankelH1 1 (x : ℂ)`**:
`‖H_1^{(1)}(x) - √(2 / (π x)) exp (i (x - 3π / 4))‖ ≤ C * x ^ (-(3 / 2 : ℝ))` for `1 ≤ x`. -/
theorem exists_norm_hankelH1_one_sub_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖hankelH1 1 (x : ℂ) -
          (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_one_sub_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) from Int.cast_one.symm,
    hankelH1_intCast_ofReal 1 (by linarith)]
  exact hbd x hx

/-- **Sommerfeld radiation cancellation asymptotic**:
`‖H_1^{(1)}(x) + i H_0^{(1)}(x)‖ ≤ C * x ^ (-(3 / 2 : ℝ))` for all `1 ≤ x`. -/
theorem exists_norm_hankelH1_one_add_I_mul_zero_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖hankelH1 1 (x : ℂ) + I * hankelH1 0 (x : ℂ)‖ ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_hankelH1_one_sub_le
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_norm_hankelH1Int_zero_sub_le
  refine ⟨C₁ + C₀, add_nonneg hC₁ hC₀, fun x hx ↦ ?_⟩
  have hexp_shift : exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) =
      -I * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)) := by
    have hpi2 : exp (-I * ((Real.pi / 2 : ℝ) : ℂ)) = -I := by
      rw [show -I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * I) by ring,
        exp_neg, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, inv_I]
    calc exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ))
        = exp (-I * ((Real.pi / 2 : ℝ) : ℂ) + I * ((x - Real.pi / 4 : ℝ) : ℂ)) := by
            congr 1; push_cast; ring
      _ = exp (-I * ((Real.pi / 2 : ℝ) : ℂ)) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)) :=
            exp_add _ _
      _ = -I * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)) := by rw [hpi2]
  have hcancel : (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) +
      I * ((Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ))) = 0 := by
    rw [hexp_shift]; ring
  have hdecomp : hankelH1 1 (x : ℂ) + I * hankelH1 0 (x : ℂ) =
      (hankelH1 1 (x : ℂ) -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ))) +
      I * (hankelH1 0 (x : ℂ) -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ))) := by
    linear_combination hcancel
  have h0_eq : hankelH1 0 (x : ℂ) = hankelH1Int 0 x := by
    rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
      hankelH1_intCast_ofReal 0 (by linarith)]
  rw [hdecomp]
  calc ‖(hankelH1 1 (x : ℂ) - _) + I * (hankelH1 0 (x : ℂ) - _)‖
      ≤ ‖hankelH1 1 (x : ℂ) -
            (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ))‖ +
          ‖I * (hankelH1 0 (x : ℂ) -
            (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)))‖ :=
        norm_add_le _ _
    _ = ‖hankelH1 1 (x : ℂ) -
            (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ))‖ +
          ‖hankelH1Int 0 x -
            (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ))‖ := by
        rw [norm_mul, norm_I, one_mul, h0_eq]
    _ ≤ C₁ * x ^ (-(3 / 2 : ℝ)) + C₀ * x ^ (-(3 / 2 : ℝ)) :=
        add_le_add (hbd₁ x hx) (hbd₀ x hx)
    _ = (C₁ + C₀) * x ^ (-(3 / 2 : ℝ)) := by ring

end Complex

/-! ### Nonvanishing witnesses on `[1, ∞)` -/

namespace Real

private lemma exists_ne_zero_of_asymptotic {f g : ℝ → ℝ}
    (hbd : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |f x - sqrt (2 / (π * x)) * g x| ≤ C * x ^ (-(3 / 2 : ℝ)))
    (θ₀ : ℝ) (hθ₀ : 1 ≤ θ₀) (hg : ∀ k : ℕ, g (2 * (k : ℝ) * π + θ₀) = 1) :
    ∃ x : ℝ, 1 ≤ x ∧ f x ≠ 0 := by
  obtain ⟨C, _, hbd⟩ := hbd
  have hrt : 0 < sqrt (2 / π) := sqrt_pos.mpr (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge (C / sqrt (2 / π) + 1)
  let x : ℝ := 2 * (k : ℝ) * π + θ₀
  have hpi2 : (2 : ℝ) ≤ π := two_le_pi
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := k.cast_nonneg
  have hx1 : 1 ≤ x := by dsimp only [x]; nlinarith
  have hx_gt : C / sqrt (2 / π) < x := by
    have hk_le : (k : ℝ) ≤ 2 * (k : ℝ) * π := by nlinarith
    dsimp only [x]; linarith
  have hx0 : 0 < x := by linarith
  have herr : |f x - sqrt (2 / (π * x))| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
    simpa only [x, hg k, mul_one] using hbd x hx1
  have hlt : C * x ^ (-(3 / 2 : ℝ)) < sqrt (2 / (π * x)) := by
    have hCx : C * x⁻¹ < sqrt (2 / π) := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hx0, mul_comm]
      exact (div_lt_iff₀ hrt).mp hx_gt
    have hpow : 0 < x ^ (-(1 / 2 : ℝ)) := rpow_pos_of_pos hx0 _
    calc C * x ^ (-(3 / 2 : ℝ))
        = (C * x⁻¹) * x ^ (-(1 / 2 : ℝ)) := by
            rw [← rpow_neg_one, mul_assoc, ← rpow_add hx0]; congr 2; norm_num
      _ < sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_right hCx hpow
      _ = sqrt (2 / (π * x)) := (sqrt_two_div_pi_mul_eq x hx0).symm
  refine ⟨x, hx1, ?_⟩
  linarith [(abs_le.mp herr).1]

/-- Nonvanishing witness for `Real.besselJ 1` on `[1, ∞)` from its leading cosine asymptotic. -/
theorem exists_besselJ_one_ne_zero : ∃ x : ℝ, 1 ≤ x ∧ besselJ 1 x ≠ 0 :=
  exists_ne_zero_of_asymptotic exists_abs_besselJ_one_sub_cos_le
    (3 * π / 4) (by linarith [two_le_pi]) fun k ↦ by
      rw [show 2 * (k : ℝ) * π + 3 * π / 4 - 3 * π / 4 = (k : ℝ) * (2 * π) by ring,
        cos_nat_mul_two_pi]

/-- Nonvanishing witness for `Real.besselYInt 1` on `[1, ∞)` from its leading sine asymptotic. -/
theorem exists_besselYInt_one_ne_zero : ∃ x : ℝ, 1 ≤ x ∧ besselYInt 1 x ≠ 0 :=
  exists_ne_zero_of_asymptotic exists_abs_besselYInt_one_sub_sin_le
    (5 * π / 4) (by linarith [two_le_pi]) fun k ↦ by
      rw [show 2 * (k : ℝ) * π + 5 * π / 4 - 3 * π / 4 = (k : ℝ) * (2 * π) + π / 2 by ring,
        sin_add_pi_div_two, cos_nat_mul_two_pi]

end Real

namespace Complex

/-- Nonvanishing witness for `Complex.hankelH1 1` on `[1, ∞)`. -/
theorem exists_hankelH1_one_ne_zero : ∃ x : ℝ, 1 ≤ x ∧ hankelH1 1 (x : ℂ) ≠ 0 := by
  obtain ⟨x, hx1, hJ⟩ := Real.exists_besselJ_one_ne_zero
  refine ⟨x, hx1, fun hzero ↦ hJ ?_⟩
  have hre : (hankelH1 1 (x : ℂ)).re = Real.besselJ 1 x := by
    rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) from Int.cast_one.symm,
      hankelH1_intCast_ofReal 1 (by linarith), re_hankelH1Int]
    simp
  rw [hzero, zero_re] at hre
  exact hre.symm

end Complex

end
