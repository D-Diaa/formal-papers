/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Quantitative Quadratic Riemann–Lebesgue Lemma for Nondegenerate Phases

This module establishes the multidimensional quadratic Riemann–Lebesgue cancellation lemma for
integrable amplitudes against oscillatory phases of the form
$$P(y, w) = \frac{1}{2} \langle M w, w \rangle_{\mathbb{R}} + \langle L y, w \rangle_{\mathbb{R}}
  + \langle v_0, w \rangle_{\mathbb{R}} + g(y)$$
on $E_y \times E_w = \mathbb{R}^m \times \mathbb{R}^d$ ($d > 0$), where $M : E_w \to E_w$ is
symmetric and bijective, $L : E_y \to E_w$ is linear, $v_0 \in E_w$, and $g : E_y \to \mathbb{R}$
is measurable.

The proof combines three ingredients:
1. A uniform 1D Van der Corput / integration-by-parts bound
   $\bigl\|\int_a^b e^{i A x^2}\,dx\bigr\| \le 4 |A|^{-1/2}$ valid for all $a, b \in \mathbb{R}$
   and $A \neq 0$, via splitting at $0$ and $\delta = |A|^{-1/2}$.
2. Shear completion of the square $w = w_0(y) + u$ with $M w_0(y) = -(L y + v_0)$ and spectral
   diagonalization of the symmetric isomorphism $M$ via `LinearMap.IsSymmetric.eigenvectorBasis`,
   reducing $P$ to a decoupled quadratic phase $\varphi(y, x') + c_0 t^2$ with $c_0 \neq 0$.
3. $L^1$ approximation on $(E_y \times \mathbb{R}^{d-1}) \times \mathbb{R}$ by compactly
   supported continuous functions and finite Riemann step approximations in the decoupled variable
   $t$, yielding
   $$\lim_{\tau \to +\infty} \int_{E_y \times E_w} e^{i \tau P(y, w)} F(y, w)\,dy\,dw = 0$$
   for every $F \in L^1(E_y \times E_w)$.

Convenient wrappers are also provided for linear equivalences, curried integrals, nondegenerate
Mathlib `QuadraticForm ℝ E_w`, and symmetric nondegenerate `LinearMap.BilinForm ℝ E_w`.

## Main results

* `PaperLib.MeasureTheory.norm_intervalIntegral_cexp_quadratic_pos_le`,
  `PaperLib.MeasureTheory.norm_intervalIntegral_cexp_quadratic_zero_le`,
  `PaperLib.MeasureTheory.norm_intervalIntegral_cexp_quadratic_le`,
  `PaperLib.MeasureTheory.tendsto_intervalIntegral_cexp_quadratic`: quantitative 1D Van der Corput
  $\mathcal{O}(|A|^{-1/2})$ bounds and limit.
* `PaperLib.MeasureTheory.tendsto_integral_exp_quadratic`: main multidimensional quadratic
  Riemann–Lebesgue theorem for symmetric bijective $M$.
* `PaperLib.MeasureTheory.tendsto_integral_exp_quadratic_linearEquiv`,
  `PaperLib.MeasureTheory.tendsto_integral_exp_quadratic_curry`,
  `PaperLib.MeasureTheory.tendsto_integral_exp_bilinForm`,
  `PaperLib.MeasureTheory.tendsto_integral_exp_quadraticForm`: linear equivalence, curried
  integral, `LinearMap.BilinForm`, and `QuadraticForm` wrappers.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014. DOI: `10.1007/978-1-4939-1194-3`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed.,
  Classics in Mathematics, Springer, 2003. DOI: `10.1007/978-3-642-61497-2`.
* C. D. Sogge, *Fourier Integrals in Classical Analysis*, Cambridge Tracts in Mathematics 105,
  Cambridge University Press, 1993. DOI: `10.1017/CBO9780511530029`.

## Tags

oscillatory integral, Riemann-Lebesgue, Van der Corput, quadratic phase
-/

public noncomputable section

open Complex MeasureTheory Filter Real
open scoped InnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Quantitative 1D Quadratic Van der Corput Bound -/

/-- On a positive interval `[δ, R]` (`0 < δ ≤ R`), integration by parts yields the sharp uniform
bound `‖∫ x in δ..R, exp (I * A * x ^ 2)‖ ≤ (|A| * δ)⁻¹` for `A ≠ 0`. -/
theorem norm_intervalIntegral_cexp_quadratic_pos_le {A δ R : ℝ} (hA : A ≠ 0) (hδ : 0 < δ)
    (hδR : δ ≤ R) :
    ‖∫ x in δ..R, Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2)‖ ≤ (|A| * δ)⁻¹ := by
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hR_pos : 0 < R := hδ.trans_le hδR
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2)
  let F : ℝ → ℂ := fun x ↦ (2 * Complex.I * (A : ℂ) * (x : ℂ))⁻¹ * f x
  let r : ℝ → ℂ := fun x ↦ (2 * Complex.I * (A : ℂ) * (x : ℂ) ^ 2)⁻¹ * f x
  have hderiv : ∀ x ∈ Set.uIcc δ R, HasDerivAt F (f x - r x) x := by
    intro x hx
    rw [Set.uIcc_of_le hδR] at hx
    have hx_pos : 0 < x := hδ.trans_le hx.1
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hinv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-1 / (x : ℂ) ^ 2) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx_c).comp_ofReal
    have hu : HasDerivAt (fun t : ℝ ↦ (2 * Complex.I * (A : ℂ) * (t : ℂ))⁻¹)
        ((2 * Complex.I * (A : ℂ))⁻¹ * (-1 / (x : ℂ) ^ 2)) x := by
      have hfun : (fun t : ℝ ↦ (2 * Complex.I * (A : ℂ) * (t : ℂ))⁻¹) =
          fun t : ℝ ↦ (2 * Complex.I * (A : ℂ))⁻¹ * (t : ℂ)⁻¹ := by
        ext t; rw [mul_inv]
      rw [hfun]
      exact hinv.const_mul _
    have hv : HasDerivAt f (f x * (2 * Complex.I * (A : ℂ) * (x : ℂ))) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal
      have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (A : ℂ) * (t : ℂ) ^ 2)
          (2 * Complex.I * (A : ℂ) * (x : ℂ)) x := by
        simpa only [mul_assoc, show Complex.I * (A : ℂ) * (2 * (x : ℂ)) =
          2 * Complex.I * (A : ℂ) * (x : ℂ) by ring] using hsq.const_mul (Complex.I * (A : ℂ))
      exact harg.cexp
    refine (hu.mul hv).congr_deriv ?_
    dsimp only [f, r]
    field_simp [Complex.I_ne_zero, hAc, hx_c]
    ring
  have hf_cont : ContinuousOn f (Set.uIcc δ R) := by
    refine Continuous.continuousOn ?_
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  have hr_cont : ContinuousOn r (Set.uIcc δ R) := by
    rw [Set.uIcc_of_le hδR]
    refine ContinuousOn.mul ?_ (hf_cont.mono (by rw [Set.uIcc_of_le hδR]))
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ?_
    have hx_pos : 0 < x := hδ.trans_le hx.1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hAc)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hf_cont.sub hr_cont).intervalIntegrable)
  have hint_eq : ∫ x in δ..R, f x = F R - F δ + ∫ x in δ..R, r x := by
    rw [← hftc, intervalIntegral.integral_sub (hf_cont.intervalIntegrable)
      (hr_cont.intervalIntegrable)]
    ring
  have hr_norm_int : ∫ x in δ..R, ‖r x‖ = (2 * |A|)⁻¹ * (δ⁻¹ - R⁻¹) := by
    have hr_pt : ∀ x ∈ Set.Icc δ R, ‖r x‖ = (2 * |A|)⁻¹ * (x ^ 2)⁻¹ := by
      intro x hx
      have hx_pos : 0 < x := hδ.trans_le hx.1
      have hf1 : ‖f x‖ = 1 := by
        have harg : Complex.I * (A : ℂ) * (x : ℂ) ^ 2 =
            (((A * x ^ 2 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [show f x = Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2) from rfl, harg,
          Complex.norm_exp_ofReal_mul_I]
      rw [show r x = (2 * Complex.I * (A : ℂ) * (x : ℂ) ^ 2)⁻¹ * f x from rfl, norm_mul, hf1,
        mul_one, norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx_pos.le, mul_inv]
    have hcongr : ∫ x in δ..R, ‖r x‖ = ∫ x in δ..R, (2 * |A|)⁻¹ * (x ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hδR] at hx
      exact hr_pt x hx
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hinv_deriv : ∀ x ∈ Set.uIcc δ R, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := by
      intro x hx
      rw [Set.uIcc_of_le hδR] at hx
      have hx_pos : 0 < x := hδ.trans_le hx.1
      simpa using (hasDerivAt_inv hx_pos.ne').fun_neg
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc δ R) := by
      rw [Set.uIcc_of_le hδR]
      refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ?_
      exact pow_ne_zero 2 (hδ.trans_le hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hinv_deriv hinv_cont.intervalIntegrable]
    ring
  have hr_bound : ‖∫ x in δ..R, r x‖ ≤ (2 * |A|)⁻¹ * (δ⁻¹ - R⁻¹) := by
    rw [← hr_norm_int]
    exact intervalIntegral.norm_integral_le_integral_norm hδR
  have hFR : ‖F R‖ = (2 * |A| * R)⁻¹ := by
    have hf1 : ‖f R‖ = 1 := by
      have harg : Complex.I * (A : ℂ) * (R : ℂ) ^ 2 =
          (((A * R ^ 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [show f R = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
    rw [show F R = (2 * Complex.I * (A : ℂ) * (R : ℂ))⁻¹ * f R from rfl, norm_mul, hf1, mul_one,
      norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hFδ : ‖F δ‖ = (2 * |A| * δ)⁻¹ := by
    have hf1 : ‖f δ‖ = 1 := by
      have harg : Complex.I * (A : ℂ) * (δ : ℂ) ^ 2 =
          (((A * δ ^ 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [show f δ = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
    rw [show F δ = (2 * Complex.I * (A : ℂ) * (δ : ℂ))⁻¹ * f δ from rfl, norm_mul, hf1, mul_one,
      norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  rw [hint_eq]
  calc ‖F R - F δ + ∫ x in δ..R, r x‖
      ≤ ‖F R - F δ‖ + ‖∫ x in δ..R, r x‖ := norm_add_le _ _
    _ ≤ (‖F R‖ + ‖F δ‖) + ‖∫ x in δ..R, r x‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (2 * |A| * R)⁻¹ + (2 * |A| * δ)⁻¹ + (2 * |A|)⁻¹ * (δ⁻¹ - R⁻¹) := by
        rw [hFR, hFδ]; gcongr
    _ = (|A| * δ)⁻¹ := by
        have hAabs : |A| ≠ 0 := abs_ne_zero.mpr hA
        field_simp [hAabs, hδ.ne', hR_pos.ne']
        ring

/-- On `[0, b]` (for any `b : ℝ`), `‖∫ x in 0..b, exp (I * A * x ^ 2)‖ ≤ 2 / √|A|` for `A ≠ 0`. -/
theorem norm_intervalIntegral_cexp_quadratic_zero_le {A : ℝ} (hA : A ≠ 0) (b : ℝ) :
    ‖∫ x in (0 : ℝ)..b, Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2)‖ ≤
      2 / Real.sqrt |A| := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2)
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  have hf_norm : ∀ x : ℝ, ‖f x‖ = 1 := fun x ↦ by
    have harg : Complex.I * (A : ℂ) * (x : ℂ) ^ 2 =
        (((A * x ^ 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [show f x = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hnonneg : ∀ R : ℝ, 0 ≤ R → ‖∫ x in (0 : ℝ)..R, f x‖ ≤ 2 / Real.sqrt |A| := by
    intro R hR
    set δ : ℝ := (Real.sqrt |A|)⁻¹
    have hsqA_pos : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr (abs_pos.mpr hA)
    have hδ_pos : 0 < δ := inv_pos.mpr hsqA_pos
    by_cases hRδ : R ≤ δ
    · calc ‖∫ x in (0 : ℝ)..R, f x‖
          ≤ ∫ x in (0 : ℝ)..R, ‖f x‖ := intervalIntegral.norm_integral_le_integral_norm hR
        _ = R := by simp [hf_norm]
        _ ≤ δ := hRδ
        _ ≤ 2 * δ := by linarith
        _ = 2 / Real.sqrt |A| := by simp [δ, div_eq_mul_inv]
    · push Not at hRδ
      have hsplit : ∫ x in (0 : ℝ)..R, f x = (∫ x in (0 : ℝ)..δ, f x) + ∫ x in δ..R, f x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
      have h1 : ‖∫ x in (0 : ℝ)..δ, f x‖ ≤ δ := by
        calc ‖∫ x in (0 : ℝ)..δ, f x‖
            ≤ ∫ x in (0 : ℝ)..δ, ‖f x‖ := intervalIntegral.norm_integral_le_integral_norm hδ_pos.le
          _ = δ := by simp [hf_norm]
      have h2 := norm_intervalIntegral_cexp_quadratic_pos_le hA hδ_pos hRδ.le
      have hinv_eq : (|A| * δ)⁻¹ = δ := by
        have : |A| * δ = Real.sqrt |A| := by
          calc |A| * δ = (Real.sqrt |A| * Real.sqrt |A|) * (Real.sqrt |A|)⁻¹ := by
                rw [Real.mul_self_sqrt (abs_nonneg A)]
            _ = Real.sqrt |A| := by
                rw [mul_assoc, mul_inv_cancel₀ hsqA_pos.ne', mul_one]
        rw [this]
      rw [hsplit]
      calc ‖(∫ x in (0 : ℝ)..δ, f x) + ∫ x in δ..R, f x‖
          ≤ ‖∫ x in (0 : ℝ)..δ, f x‖ + ‖∫ x in δ..R, f x‖ := norm_add_le _ _
        _ ≤ δ + (|A| * δ)⁻¹ := add_le_add h1 h2
        _ = 2 / Real.sqrt |A| := by rw [hinv_eq]; simp [δ, div_eq_mul_inv, two_mul]
  by_cases hb : 0 ≤ b
  · exact hnonneg b hb
  · push Not at hb
    have heven : ∀ x : ℝ, f (-x) = f x := fun x ↦ by simp [f]
    have hsymm : ∫ x in (0 : ℝ)..b, f x = -∫ x in (0 : ℝ)..(-b), f x := by
      rw [intervalIntegral.integral_symm b 0]
      congr 1
      have hcomp := intervalIntegral.integral_comp_neg f (a := 0) (b := -b)
      simp_rw [heven, neg_zero, neg_neg] at hcomp
      exact hcomp.symm
    rw [hsymm, norm_neg]
    exact hnonneg (-b) (by linarith)

/-- **Uniform 1D quadratic Van der Corput bound**: for all `a, b : ℝ` and `A ≠ 0`,
`‖∫ x in a..b, exp (I * A * x ^ 2)‖ ≤ 4 / √|A|`. -/
theorem norm_intervalIntegral_cexp_quadratic_le {A : ℝ} (hA : A ≠ 0) (a b : ℝ) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2)‖ ≤
      4 / Real.sqrt |A| := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (A : ℂ) * (x : ℂ) ^ 2)
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  have hsplit : ∫ x in a..b, f x = (∫ x in (0 : ℝ)..b, f x) - ∫ x in (0 : ℝ)..a, f x := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) a 0) (hf_cont.intervalIntegrable (μ := volume) 0 b)
    rw [← hadd, intervalIntegral.integral_symm 0 a]
    ring
  rw [hsplit]
  calc ‖(∫ x in (0 : ℝ)..b, f x) - ∫ x in (0 : ℝ)..a, f x‖
      ≤ ‖∫ x in (0 : ℝ)..b, f x‖ + ‖∫ x in (0 : ℝ)..a, f x‖ := norm_sub_le _ _
    _ ≤ 2 / Real.sqrt |A| + 2 / Real.sqrt |A| :=
        add_le_add (norm_intervalIntegral_cexp_quadratic_zero_le hA b)
          (norm_intervalIntegral_cexp_quadratic_zero_le hA a)
    _ = 4 / Real.sqrt |A| := by ring

/-- **1D quadratic Riemann–Lebesgue limit**: for `c ≠ 0` and any `a, b : ℝ`,
`∫ x in a..b, exp (I * τ * (c * x ^ 2)) → 0` as `τ → +∞`. -/
theorem tendsto_intervalIntegral_cexp_quadratic {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    Tendsto (fun τ : ℝ ↦ ∫ x in a..b, Complex.exp (Complex.I * (τ : ℂ) * ((c * x ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ τ : ℝ in atTop,
      ‖∫ x in a..b, Complex.exp (Complex.I * (τ : ℂ) * ((c * x ^ 2 : ℝ) : ℂ))‖ ≤
        4 / (Real.sqrt |c| * Real.sqrt τ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hτc : τ * c ≠ 0 := mul_ne_zero hτ.ne' hc
    have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * ((c * x ^ 2 : ℝ) : ℂ))) =
        fun x : ℝ ↦ Complex.exp (Complex.I * ((τ * c : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
      ext x; congr 1; push_cast; ring
    rw [heq]
    refine (norm_intervalIntegral_cexp_quadratic_le hτc a b).trans_eq ?_
    rw [abs_mul, abs_of_pos hτ, Real.sqrt_mul hτ.le, mul_comm (Real.sqrt τ)]
  have hzero : Tendsto (fun τ : ℝ ↦ 4 / (Real.sqrt |c| * Real.sqrt τ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun τ : ℝ ↦ Real.sqrt |c| * Real.sqrt τ) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr (fun τ ↦ by
        simp [Real.sqrt_eq_rpow])).const_mul_atTop (Real.sqrt_pos.mpr (abs_pos.mpr hc))
    simpa using tendsto_const_nhds.div_atTop hsq
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun _ ↦ norm_nonneg _) hbound

/-! ### 2. Decoupled Product Approximation and Multidimensional Quadratic Riemann–Lebesgue -/

private theorem tendsto_integral_exp_prod_quadratic {m k : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) × (Fin k → ℝ) → ℝ} (hφ : Measurable φ)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {G : (EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)) × ℝ → ℂ} (hG : Integrable G) :
    Tendsto (fun τ : ℝ ↦ ∫ q : (EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)) × ℝ,
        Complex.exp (Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ)) * G q)
      atTop (𝓝 0) := by
  let Z := EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)
  have : (volume : Measure (Z × ℝ)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (volume : Measure (Z × ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨G₀, hG₀_supp, hG₀_l1, hG₀_cont, hG₀_int⟩ :=
    hG.exists_hasCompactSupport_integral_sub_le hε3
  obtain ⟨R, hR_pos, hR_bd⟩ := hG₀_supp.exists_pos_le_norm
  let K : Set Z := Metric.closedBall (0 : Z) R
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := (isCompact_closedBall (0 : Z) R).measure_lt_top
  let M₀ : ℝ := volume.real K * (2 * R) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let η : ℝ := (ε / 3) / M₀
  have hη_pos : 0 < η := div_pos hε3 hM₀_pos
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hG₀_supp.uniformContinuous_of_continuous hG₀_cont) η hη_pos
  let N : ℕ := Nat.floor (2 * R / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let step : ℝ := (2 * R) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (by positivity) hN_real
  have hstep_lt : step < δ := by
    have hlt : 2 * R / δ < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (2 * R / δ)
    rw [div_lt_iff₀ hN_real]
    rw [div_lt_iff₀ hδ_pos] at hlt
    linarith
  let t : ℕ → ℝ := fun j ↦ -R + (j : ℝ) * step
  have ht0 : t 0 = -R := by simp [t]
  have htN : t N = R := by
    simp only [t, step]
    field_simp [hN_real.ne']
    ring
  have ht_succ : ∀ j : ℕ, t (j + 1) = t j + step := fun j ↦ by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have ht_mono : Monotone t := fun i j hij ↦ by
    simp only [t]
    gcongr
  let H : Z × ℝ → ℂ := fun q ↦
    ∑ j : Fin N, if q.2 ∈ Set.Ico (t j.1) (t (j.1 + 1)) then G₀ (q.1, t j.1) else 0
  have hG₀_slice_int : ∀ j : Fin N, Integrable (fun z : Z ↦ G₀ (z, t j.1)) volume := by
    intro j
    have hcont : Continuous fun z : Z ↦ G₀ (z, t j.1) :=
      hG₀_cont.comp (continuous_id.prodMk continuous_const)
    have hsupp : HasCompactSupport fun z : Z ↦ G₀ (z, t j.1) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Z) R) fun z hz ↦ ?_
      apply hR_bd (z, t j.1)
      have hz' : R < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hz'.le.trans (le_max_left _ _)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hH_int : Integrable H volume := by
    rw [Measure.volume_eq_prod]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hprod_eq : (fun q : Z × ℝ ↦
        if q.2 ∈ Set.Ico (t j.1) (t (j.1 + 1)) then G₀ (q.1, t j.1) else 0) =
        fun q : Z × ℝ ↦ G₀ (q.1, t j.1) *
          (Set.Ico (t j.1) (t (j.1 + 1))).indicator (fun _ ↦ (1 : ℂ)) q.2 := by
      ext q
      by_cases hq : q.2 ∈ Set.Ico (t j.1) (t (j.1 + 1)) <;> simp [hq]
    rw [hprod_eq]
    refine (hG₀_slice_int j).mul_prod ?_
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hIco_part : ∀ s : ℝ, s ∈ Set.Ico (-R) R ↔
      ∃ j : Fin N, s ∈ Set.Ico (t j.1) (t (j.1 + 1)) := by
    intro s
    constructor
    · intro ⟨hs0, hsN⟩
      let j₀ : ℕ := Nat.floor ((s + R) / step)
      have hnonneg : 0 ≤ (s + R) / step := div_nonneg (by linarith) hstep_pos.le
      have hj₀_lt : j₀ < N := by
        have hlt_n : (s + R) / step < (N : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]
          linarith
        exact_mod_cast (Nat.floor_le hnonneg).trans_lt hlt_n
      refine ⟨⟨j₀, hj₀_lt⟩, ?_, ?_⟩
      · have hfl := Nat.floor_le hnonneg
        rw [le_div_iff₀ hstep_pos] at hfl
        dsimp only [t]
        linarith
      · have hlt := Nat.lt_floor_add_one ((s + R) / step)
        rw [div_lt_iff₀ hstep_pos] at hlt
        dsimp only [t]
        push_cast
        linarith
    · rintro ⟨j, hj1, hj2⟩
      rw [← ht0, ← htN]
      exact ⟨(ht_mono (Nat.zero_le j.1)).trans hj1,
        hj2.trans_le (ht_mono (Nat.succ_le_of_lt j.isLt))⟩
  have hIco_uniq : ∀ (s : ℝ) (j₁ j₂ : Fin N),
      s ∈ Set.Ico (t j₁.1) (t (j₁.1 + 1)) → s ∈ Set.Ico (t j₂.1) (t (j₂.1 + 1)) → j₁ = j₂ := by
    intro s j₁ j₂ h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : t (j₁.1 + 1) ≤ t j₂.1 := ht_mono (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have hle : t (j₂.1 + 1) ≤ t j₁.1 := ht_mono (Nat.succ_le_of_lt hlt)
      linarith [h2.2, h1.1]
  have hG₀_H_l1 : ∫ q : Z × ℝ, ‖G₀ q - H q‖ < ε / 3 := by
    let Bnd : Z × ℝ → ℝ := (K ×ˢ Set.Ico (-R) R).indicator (fun _ ↦ η)
    have hBnd_int : Integrable Bnd volume := by
      rw [Measure.volume_eq_prod]
      have hset : MeasurableSet (K ×ˢ Set.Ico (-R) R) := hK_meas.prod measurableSet_Ico
      have hfin : (volume.prod volume) (K ×ˢ Set.Ico (-R) R) < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Ico]
        exact ENNReal.mul_lt_top hK_fin (by simp)
      exact (integrable_indicator_iff hset).mpr (integrableOn_const hfin.ne)
    have hpt : ∀ q : Z × ℝ, ‖G₀ q - H q‖ ≤ Bnd q := by
      intro ⟨z, s⟩
      by_cases hmem : (z, s) ∈ K ×ˢ Set.Ico (-R) R
      · rcases hmem with ⟨hzK, hsI⟩
        obtain ⟨j₀, hj₀⟩ := (hIco_part s).mp hsI
        have hH_val : H (z, s) = G₀ (z, t j₀.1) := by
          dsimp only [H]
          trans (if s ∈ Set.Ico (t j₀.1) (t (j₀.1 + 1)) then G₀ (z, t j₀.1) else 0)
          · refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_)
              (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)
            exact ite_eq_right_iff.mpr fun hj ↦ absurd (hIco_uniq s j j₀ hj hj₀) hjne
          · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hj₀ hnot
        rw [hH_val]
        have hdist : dist (z, s) (z, t j₀.1) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq]
          have h1 : 0 ≤ s - t j₀.1 := sub_nonneg.mpr hj₀.1
          have h2 : s - t j₀.1 < step := by linarith [hj₀.2, ht_succ j₀.1]
          rw [abs_of_nonneg h1]
          exact h2.trans hstep_lt
        have hlt := hδ_uc hdist
        simp only [Bnd, Set.indicator_of_mem (show (z, s) ∈ K ×ˢ Set.Ico (-R) R from ⟨hzK, hsI⟩)]
        rw [← Complex.dist_eq]
        exact hlt.le
      · have hG₀_z : G₀ (z, s) = 0 := by
          by_cases hzK : z ∈ K
          · have hsI : s ∉ Set.Ico (-R) R := fun hs ↦ hmem ⟨hzK, hs⟩
            apply hR_bd (z, s)
            have hRs : R ≤ |s| := by
              rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hsI
              rcases hsI with hlt | hle
              · exact (le_abs_self (-s)).trans' (by linarith) |>.trans_eq (abs_neg s)
              · exact hle.trans (le_abs_self s)
            exact hRs.trans (le_max_right _ _)
          · have hzR : R < ‖z‖ := by
              simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK
            exact hR_bd (z, s) (hzR.le.trans (le_max_left _ _))
        have hH_z : H (z, s) = 0 := by
          dsimp only [H]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hsj
          · have hzK : z ∉ K := fun hz ↦ hmem ⟨hz, (hIco_part s).mpr ⟨j, hsj⟩⟩
            have hzR : R < ‖z‖ := by
              simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK
            exact hR_bd (z, t j.1) (hzR.le.trans (le_max_left _ _))
          · rfl
        rw [hG₀_z, hH_z, sub_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hη_pos.le) _
    have hint_diff : Integrable (fun q : Z × ℝ ↦ ‖G₀ q - H q‖) volume :=
      (hG₀_int.sub hH_int).norm
    have hle := integral_mono hint_diff hBnd_int hpt
    have hBnd_val : ∫ q : Z × ℝ, Bnd q = η * (volume.real K * (2 * R)) := by
      rw [Measure.volume_eq_prod]
      simp only [Bnd, integral_indicator (hK_meas.prod measurableSet_Ico), setIntegral_const,
        smul_eq_mul, Measure.real_def, Measure.prod_prod, Real.volume_Ico]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hBnd_val] at hle
    have hlt_eps : η * (volume.real K * (2 * R)) < ε / 3 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM₀_pos]
      nlinarith [show volume.real K * (2 * R) < M₀ by linarith]
    exact hle.trans_lt hlt_eps
  let e₁ : ℝ → Z → ℂ := fun τ z ↦ Complex.exp (Complex.I * (τ : ℂ) * (φ z : ℂ))
  let e₂ : ℝ → ℝ → ℂ := fun τ s ↦ Complex.exp (Complex.I * (τ : ℂ) * ((c₀ * s ^ 2 : ℝ) : ℂ))
  have he₁_meas : ∀ τ : ℝ, AEStronglyMeasurable (e₁ τ) volume := fun τ ↦
    ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hφ)))).aestronglyMeasurable
  have he₁_norm : ∀ τ z, ‖e₁ τ z‖ = 1 := fun τ z ↦ by
    have harg : Complex.I * (τ : ℂ) * (φ z : ℂ) = (((τ * φ z : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [show e₁ τ z = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have he₂_cont : ∀ τ : ℝ, Continuous (e₂ τ) := fun τ ↦
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow 2))))
  have hH_eval : ∀ τ : ℝ,
      ∫ q : Z × ℝ, Complex.exp (Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ)) * H q =
        ∑ j : Fin N,
          (∫ z : Z, e₁ τ z * G₀ (z, t j.1)) *
            (∫ s in (t j.1)..(t (j.1 + 1)), e₂ τ s) := by
    intro τ
    have hsplit_term : ∀ q : Z × ℝ,
        Complex.exp (Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ)) * H q =
          ∑ j : Fin N, (e₁ τ q.1 * G₀ (q.1, t j.1)) *
            ((Set.Ico (t j.1) (t (j.1 + 1))).indicator (e₂ τ) q.2) := by
      intro ⟨z, s⟩
      dsimp only [H]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hs : s ∈ Set.Ico (t j.1) (t (j.1 + 1))
      · simp only [hs, ↓reduceIte, Set.indicator_of_mem, e₁, e₂]
        rw [show ((φ z + c₀ * s ^ 2 : ℝ) : ℂ) = (φ z : ℂ) + ((c₀ * s ^ 2 : ℝ) : ℂ) by
          push_cast; rfl, mul_add, Complex.exp_add]
        ring
      · simp [hs]
    have hint_j : ∀ j : Fin N,
        Integrable (fun q : Z × ℝ ↦ (e₁ τ q.1 * G₀ (q.1, t j.1)) *
          ((Set.Ico (t j.1) (t (j.1 + 1))).indicator (e₂ τ) q.2)) volume := by
      intro j
      rw [Measure.volume_eq_prod]
      have hz_int : Integrable (fun z : Z ↦ e₁ τ z * G₀ (z, t j.1)) volume :=
        (hG₀_slice_int j).bdd_mul (he₁_meas τ) (.of_forall fun z ↦ (he₁_norm τ z).le)
      have hs_int : Integrable ((Set.Ico (t j.1) (t (j.1 + 1))).indicator (e₂ τ)) volume :=
        (integrable_indicator_iff measurableSet_Ico).mpr
          ((he₂_cont τ).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
            Set.Ico_subset_Icc_self)
      exact hz_int.mul_prod hs_int
    simp_rw [hsplit_term]
    rw [integral_finsetSum _ (fun j _ ↦ hint_j j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun z : Z ↦ e₁ τ z * G₀ (z, t j.1))
        (g := (Set.Ico (t j.1) (t (j.1 + 1))).indicator (e₂ τ))]
    congr 1
    rw [integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (ht_mono (Nat.le_succ j.1))]
  let B : ℝ := ∑ j : Fin N, ∫ z : Z, ‖G₀ (z, t j.1)‖
  have hH_norm : ∀ τ : ℝ, 0 < τ →
      ‖∫ q : Z × ℝ, Complex.exp (Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ)) * H q‖ ≤
        B * (4 / (Real.sqrt |c₀| * Real.sqrt τ)) := by
    intro τ hτ
    rw [hH_eval τ]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul]
    have h1 : ‖∫ z : Z, e₁ τ z * G₀ (z, t j.1)‖ ≤ ∫ z : Z, ‖G₀ (z, t j.1)‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
      dsimp only
      rw [norm_mul, he₁_norm, one_mul]
    have h2 : ‖∫ s in (t j.1)..(t (j.1 + 1)), e₂ τ s‖ ≤
        4 / (Real.sqrt |c₀| * Real.sqrt τ) := by
      have heq : (fun s : ℝ ↦ e₂ τ s) =
          fun s : ℝ ↦ Complex.exp (Complex.I * ((τ * c₀ : ℝ) : ℂ) * (s : ℂ) ^ 2) := by
        ext s; simp only [e₂]; congr 1; push_cast; ring
      rw [heq]
      refine (norm_intervalIntegral_cexp_quadratic_le (mul_ne_zero hτ.ne' hc₀) _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos hτ, Real.sqrt_mul hτ.le, mul_comm (Real.sqrt τ)]
    exact mul_le_mul h1 h2 (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have h_small : ∀ᶠ τ : ℝ in atTop, B * (4 / (Real.sqrt |c₀| * Real.sqrt τ)) < ε / 3 := by
    have hzero : Tendsto (fun τ : ℝ ↦ B * (4 / (Real.sqrt |c₀| * Real.sqrt τ))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun τ : ℝ ↦ Real.sqrt |c₀| * Real.sqrt τ) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr (fun τ ↦ by
          simp [Real.sqrt_eq_rpow])).const_mul_atTop (Real.sqrt_pos.mpr (abs_pos.mpr hc₀))
      simpa using (tendsto_const_nhds.div_atTop hsq).const_mul B
    exact hzero.eventually (gt_mem_nhds hε3)
  filter_upwards [h_small, eventually_gt_atTop (0 : ℝ)] with τ hτ_small hτ_pos
  rw [dist_zero_right]
  let E : Z × ℝ → ℂ := fun q ↦
    Complex.exp (Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ))
  have hE_norm : ∀ q, ‖E q‖ = 1 := fun q ↦ by
    have harg : Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ) =
        (((τ * (φ q.1 + c₀ * q.2 ^ 2) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [show E q = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hE_meas : AEStronglyMeasurable E volume :=
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hφ.comp measurable_fst).add
        (measurable_const.mul (measurable_snd.pow_const 2)))))).aestronglyMeasurable
  have hint_EH : Integrable (fun q ↦ E q * H q) volume :=
    hH_int.bdd_mul hE_meas (.of_forall fun q ↦ (hE_norm q).le)
  have h1 : ‖∫ q, E q * (G q - G₀ q)‖ ≤ ε / 3 := by
    calc ‖∫ q, E q * (G q - G₀ q)‖
        ≤ ∫ q, ‖E q * (G q - G₀ q)‖ := norm_integral_le_integral_norm _
      _ = ∫ q, ‖G q - G₀ q‖ :=
          integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [norm_mul, hE_norm, one_mul])
      _ ≤ ε / 3 := hG₀_l1
  have h2 : ‖∫ q, E q * (G₀ q - H q)‖ < ε / 3 := by
    calc ‖∫ q, E q * (G₀ q - H q)‖
        ≤ ∫ q, ‖E q * (G₀ q - H q)‖ := norm_integral_le_integral_norm _
      _ = ∫ q, ‖G₀ q - H q‖ :=
          integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [norm_mul, hE_norm, one_mul])
      _ < ε / 3 := hG₀_H_l1
  have h3 : ‖∫ q, E q * H q‖ < ε / 3 := (hH_norm τ hτ_pos).trans_lt hτ_small
  have hdiff1 : Integrable (fun q ↦ E q * (G q - G₀ q)) volume :=
    (hG.sub hG₀_int).bdd_mul hE_meas (.of_forall fun q ↦ (hE_norm q).le)
  have hdiff2 : Integrable (fun q ↦ E q * (G₀ q - H q)) volume :=
    (hG₀_int.sub hH_int).bdd_mul hE_meas (.of_forall fun q ↦ (hE_norm q).le)
  have hdiff23 : Integrable (fun q ↦ E q * (G₀ q - H q) + E q * H q) volume :=
    hdiff2.add hint_EH
  have hdecomp : ∫ q, E q * G q =
      (∫ q, E q * (G q - G₀ q)) + ((∫ q, E q * (G₀ q - H q)) + ∫ q, E q * H q) := by
    have hpt : (fun q ↦ E q * G q) = fun q ↦
        E q * (G q - G₀ q) + (E q * (G₀ q - H q) + E q * H q) := by
      ext q; ring
    rw [hpt, integral_add hdiff1 hdiff23, integral_add hdiff2 hint_EH]
  rw [hdecomp]
  calc ‖(∫ q, E q * (G q - G₀ q)) + ((∫ q, E q * (G₀ q - H q)) + ∫ q, E q * H q)‖
      ≤ ‖∫ q, E q * (G q - G₀ q)‖ + ‖(∫ q, E q * (G₀ q - H q)) + ∫ q, E q * H q‖ :=
        norm_add_le _ _
    _ ≤ ‖∫ q, E q * (G q - G₀ q)‖ + (‖∫ q, E q * (G₀ q - H q)‖ + ‖∫ q, E q * H q‖) := by
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_le_of_lt h1 (add_lt_add h2 h3)
    _ = ε := by ring

private lemma measurePreserving_shear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommGroup β] [MeasurableAdd₂ β] [MeasurableNeg β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] [ν.IsAddLeftInvariant]
    {w₀ : α → β} (hw₀ : Measurable w₀) :
    MeasurePreserving (fun p : α × β ↦ (p.1, w₀ p.1 + p.2)) (μ.prod ν) (μ.prod ν) := by
  let Φ : α × β ≃ᵐ α × β :=
    { toFun := fun p ↦ (p.1, w₀ p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - w₀ p.1)
      left_inv := fun ⟨y, u⟩ ↦ by simp
      right_inv := fun ⟨y, w⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk ((hw₀.comp measurable_fst).add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hw₀.comp measurable_fst)) }
  refine ⟨Φ.measurable, Measure.ext fun S hS ↦ ?_⟩
  change Measure.map Φ (μ.prod ν) S = (μ.prod ν) S
  rw [Measure.map_apply Φ.measurable hS, Measure.prod_apply (Φ.measurable hS),
    Measure.prod_apply hS]
  refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hpre : Prod.mk y ⁻¹' (Φ ⁻¹' S) = (fun u : β ↦ w₀ y + u) ⁻¹' (Prod.mk y ⁻¹' S) := by
    ext u; rfl
  rw [hpre, measure_preimage_add ν (w₀ y)]

/-- **Multidimensional quadratic Riemann–Lebesgue lemma**: for `m, d : ℕ` with `0 < d`,
`E_y := EuclideanSpace ℝ (Fin m)`, `E_w := EuclideanSpace ℝ (Fin d)`, a symmetric bijective
linear operator `M : E_w →ₗ[ℝ] E_w`, a linear coupling `L : E_y →ₗ[ℝ] E_w`, `v₀ : E_w`,
a measurable function `g : E_y → ℝ`, and `F ∈ L¹(E_y × E_w)`,
$$\lim_{\tau \to +\infty} \int_{E_y \times E_w} e^{i \tau P(y, w)} F(y, w)\,dy\,dw = 0,$$
where
$P(y, w) = \frac{1}{2}\langle M w, w \rangle_{\mathbb{R}} + \langle L y, w \rangle_{\mathbb{R}}
+ \langle v_0, w \rangle_{\mathbb{R}} + g(y)$. -/
theorem tendsto_integral_exp_quadratic {m d : ℕ} (hd : 0 < d)
    {M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hM : M.IsSymmetric) (hM_bij : Function.Bijective M)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : Integrable F volume) :
    Tendsto (fun τ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 : ℝ) : ℂ)) *
          F p)
      atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let E_y := EuclideanSpace ℝ (Fin m)
  let E_w := EuclideanSpace ℝ (Fin (k + 1))
  let M_equiv : E_w ≃ₗ[ℝ] E_w := LinearEquiv.ofBijective M hM_bij
  let w₀ : E_y → E_w := fun y ↦ -M_equiv.symm (L y + v₀)
  have hw₀_cont : Continuous w₀ := by
    have hL : Continuous L := L.continuous_of_finiteDimensional
    have hM_inv : Continuous M_equiv.symm :=
      M_equiv.symm.toLinearMap.continuous_of_finiteDimensional
    exact (hM_inv.comp (hL.add continuous_const)).neg
  have hM_w₀ : ∀ y : E_y, M (w₀ y) = -(L y + v₀) := fun y ↦ by
    simp only [w₀, map_neg]
    congr 1
    exact M_equiv.apply_symm_apply (L y + v₀)
  let hn : Module.finrank ℝ E_w = k + 1 := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin (k + 1)) ℝ E_w := hM.eigenvectorBasis hn
  let μ : Fin (k + 1) → ℝ := hM.eigenvalues hn
  have hμ0 : μ 0 ≠ 0 := by
    intro h0
    have hb0 := hM.apply_eigenvectorBasis hn 0
    rw [show hM.eigenvalues hn 0 = μ 0 from rfl, h0] at hb0
    simp only [RCLike.ofReal_zero, zero_smul] at hb0
    have hinj := hM_bij.1 (hb0.trans M.map_zero.symm)
    have hnorm := b.orthonormal.1 (0 : Fin (k + 1))
    rw [hinj, norm_zero] at hnorm
    norm_num at hnorm
  let Φ₁ : E_y × E_w ≃ᵐ E_y × E_w :=
    { toFun := fun p ↦ (p.1, w₀ p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - w₀ p.1)
      left_inv := fun ⟨y, u⟩ ↦ by simp
      right_inv := fun ⟨y, w⟩ ↦ by simp
      measurable_toFun :=
        measurable_fst.prodMk ((hw₀_cont.measurable.comp measurable_fst).add measurable_snd)
      measurable_invFun :=
        measurable_fst.prodMk (measurable_snd.sub (hw₀_cont.measurable.comp measurable_fst)) }
  have hΦ₁_mp : MeasurePreserving Φ₁ volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_shear volume volume hw₀_cont.measurable
  let e_w : (Fin k → ℝ) × ℝ ≃ᵐ E_w :=
    MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm.trans
        ((MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).trans b.measurableEquiv.symm))
  have he_w_mp : MeasurePreserving e_w volume volume :=
    b.measurePreserving_repr_symm.comp
      ((PiLp.volume_preserving_toLp (Fin (k + 1))).comp
        ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm.comp
          Measure.measurePreserving_swap))
  let Ψ : (E_y × (Fin k → ℝ)) × ℝ ≃ᵐ E_y × E_w :=
    (MeasurableEquiv.prodAssoc).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E_y) e_w)
  have hΨ_mp : MeasurePreserving Ψ volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E_y) e_w)
        volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod he_w_mp
    exact h1.comp volume_preserving_prodAssoc
  have hcomp_mp : MeasurePreserving (Ψ.trans Φ₁) volume volume := hΦ₁_mp.comp hΨ_mp
  let φ : E_y × (Fin k → ℝ) → ℝ := fun z ↦
    (1 / 2 : ℝ) * ⟪M (w₀ z.1), w₀ z.1⟫_ℝ + ⟪L z.1, w₀ z.1⟫_ℝ + ⟪v₀, w₀ z.1⟫_ℝ + g z.1 +
      (1 / 2 : ℝ) * ∑ j : Fin k, μ j.succ * (z.2 j) ^ 2
  have hφ_meas : Measurable φ := by
    have hcont1 : Continuous fun z : E_y × (Fin k → ℝ) ↦
        (1 / 2 : ℝ) * ⟪M (w₀ z.1), w₀ z.1⟫_ℝ + ⟪L z.1, w₀ z.1⟫_ℝ + ⟪v₀, w₀ z.1⟫_ℝ +
          (1 / 2 : ℝ) * ∑ j : Fin k, μ j.succ * (z.2 j) ^ 2 := by
      have hM_cont : Continuous M := M.continuous_of_finiteDimensional
      have hL_cont : Continuous L := L.continuous_of_finiteDimensional
      fun_prop
    have hadd : φ = fun z ↦
        ((1 / 2 : ℝ) * ⟪M (w₀ z.1), w₀ z.1⟫_ℝ + ⟪L z.1, w₀ z.1⟫_ℝ + ⟪v₀, w₀ z.1⟫_ℝ +
          (1 / 2 : ℝ) * ∑ j : Fin k, μ j.succ * (z.2 j) ^ 2) + g z.1 := by
      ext z; ring
    rw [hadd]
    exact hcont1.measurable.add (hg.comp measurable_fst)
  let c₀ : ℝ := μ 0 / 2
  have hc₀ : c₀ ≠ 0 := div_ne_zero hμ0 two_ne_zero
  let G : (E_y × (Fin k → ℝ)) × ℝ → ℂ := fun q ↦ F (Φ₁ (Ψ q))
  have hG_int : Integrable G volume :=
    (hcomp_mp.integrable_comp_emb (Ψ.trans Φ₁).measurableEmbedding).mpr hF
  have hphase_eq : ∀ q : (E_y × (Fin k → ℝ)) × ℝ,
      ((1 / 2 : ℝ) * ⟪M (Φ₁ (Ψ q)).2, (Φ₁ (Ψ q)).2⟫_ℝ +
          ⟪L (Φ₁ (Ψ q)).1, (Φ₁ (Ψ q)).2⟫_ℝ + ⟪v₀, (Φ₁ (Ψ q)).2⟫_ℝ + g (Φ₁ (Ψ q)).1) =
        φ q.1 + c₀ * q.2 ^ 2 := by
    rintro ⟨⟨y, x'⟩, t⟩
    set u : E_w := e_w (x', t)
    have hΦ_eq : Φ₁ (Ψ ((y, x'), t)) = (y, w₀ y + u) := rfl
    rw [hΦ_eq]
    have hcross :
        (1 / 2 : ℝ) * ⟪M (w₀ y + u), w₀ y + u⟫_ℝ + ⟪L y, w₀ y + u⟫_ℝ + ⟪v₀, w₀ y + u⟫_ℝ + g y =
        (1 / 2 : ℝ) * ⟪M u, u⟫_ℝ +
          ((1 / 2 : ℝ) * ⟪M (w₀ y), w₀ y⟫_ℝ + ⟪L y, w₀ y⟫_ℝ + ⟪v₀, w₀ y⟫_ℝ + g y) := by
      have hsym : ⟪M u, w₀ y⟫_ℝ = ⟪M (w₀ y), u⟫_ℝ := by
        rw [hM u (w₀ y), real_inner_comm]
      have hlin : ⟪M (w₀ y), u⟫_ℝ + ⟪L y, u⟫_ℝ + ⟪v₀, u⟫_ℝ = 0 := by
        rw [hM_w₀ y, inner_neg_left, inner_add_left]
        ring
      simp only [map_add, inner_add_left, inner_add_right]
      linarith
    have hu_rep : b.repr u = WithLp.toLp 2 (Fin.insertNth 0 t x') := by
      change b.repr (b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 t x'))) = _
      exact b.repr.apply_symm_apply _
    have hM_diag : ⟪M u, u⟫_ℝ = μ 0 * t ^ 2 + ∑ j : Fin k, μ j.succ * (x' j) ^ 2 := by
      rw [← b.repr.inner_map_map (M u) u, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsum : ∑ i : Fin (k + 1), (b.repr u).ofLp i * (b.repr (M u)).ofLp i =
          ∑ i : Fin (k + 1), μ i * (b.repr u i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change b.repr u i * b.repr (M u) i = μ i * (b.repr u i) ^ 2
        rw [hM.eigenvectorBasis_apply_self_apply hn u i]
        change b.repr u i * (μ i * b.repr u i) = μ i * (b.repr u i) ^ 2
        ring
      rw [hsum]
      simp_rw [hu_rep]
      change ∑ i : Fin (k + 1), μ i * (Fin.insertNth (α := fun _ ↦ ℝ) 0 t x' i) ^ 2 = _
      rw [Fin.sum_univ_succ]
      simp
    rw [hcross, hM_diag]
    dsimp only [φ, c₀]
    ring
  have hint_eq : ∀ τ : ℝ,
      ∫ p : E_y × E_w, Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 : ℝ) : ℂ)) *
          F p =
      ∫ q : (E_y × (Fin k → ℝ)) × ℝ,
          Complex.exp (Complex.I * (τ : ℂ) * ((φ q.1 + c₀ * q.2 ^ 2 : ℝ) : ℂ)) * G q := by
    intro τ
    rw [← hcomp_mp.integral_comp']
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply, G]
    rw [MeasurableEquiv.trans_apply, hphase_eq q]
  exact (tendsto_integral_exp_prod_quadratic hφ_meas hc₀ hG_int).congr fun τ ↦ (hint_eq τ).symm

/-! ### 3. Convenient Wrappers: LinearEquiv, Curried, QuadraticForm, and BilinForm -/

/-- Wrapper for `tendsto_integral_exp_quadratic` taking a symmetric linear equivalence
`M : E_w ≃ₗ[ℝ] E_w`. -/
theorem tendsto_integral_exp_quadratic_linearEquiv {m d : ℕ} (hd : 0 < d)
    {M : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hM : (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : Integrable F volume) :
    Tendsto (fun τ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 : ℝ) : ℂ)) *
          F p)
      atTop (𝓝 0) :=
  tendsto_integral_exp_quadratic hd hM M.bijective L v₀ hg hF

/-- Curried iterated-integral wrapper for `tendsto_integral_exp_quadratic`. -/
theorem tendsto_integral_exp_quadratic_curry {m d : ℕ} (hd : 0 < d)
    {M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hM : M.IsSymmetric) (hM_bij : Function.Bijective M)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : Integrable (Function.uncurry F) volume) :
    Tendsto (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin m), ∫ w : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * ⟪M w, w⟫_ℝ + ⟪L y, w⟫_ℝ + ⟪v₀, w⟫_ℝ + g y : ℝ) : ℂ)) *
          F y w)
      atTop (𝓝 0) := by
  have h := tendsto_integral_exp_quadratic hd hM hM_bij L v₀ hg hF
  refine h.congr fun τ ↦ ?_
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (τ : ℂ) *
        (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 : ℝ) : ℂ)) *
        Function.uncurry F p) (volume.prod volume) := by
    have hM_cont : Continuous M := M.continuous_of_finiteDimensional
    have hL_cont : Continuous L := L.continuous_of_finiteDimensional
    have hphase_meas : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 := by
      have hc : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ := by fun_prop
      exact hc.measurable.add (hg.comp measurable_fst)
    have he_meas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (τ : ℂ) *
            (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 : ℝ) : ℂ)))
        (volume.prod volume) :=
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp hphase_meas))).aestronglyMeasurable
    rw [← Measure.volume_eq_prod] at he_meas ⊢
    refine hF.bdd_mul (c := 1) he_meas (.of_forall fun p ↦ ?_)
    have harg : Complex.I * (τ : ℂ) *
        (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1 : ℝ) : ℂ) =
        (((τ * ((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪L p.1, p.2⟫_ℝ + ⟪v₀, p.2⟫_ℝ + g p.1) : ℝ) : ℂ) *
          Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  rfl

/-- Wrapper for symmetric nondegenerate `LinearMap.BilinForm ℝ E_w`:
`P (y, w) = (1 / 2) * B_w w w + B y w + c w + g y`. -/
theorem tendsto_integral_exp_bilinForm {m d : ℕ} (hd : 0 < d)
    {B_w : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))}
    (hB_symm : B_w.IsSymm) (hB_nd : B_w.Nondegenerate)
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (c : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : Integrable F volume) :
    Tendsto (fun τ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * B_w p.2 p.2 + B p.1 p.2 + c p.2 + g p.1 : ℝ) : ℂ)) * F p)
      atTop (𝓝 0) := by
  let E_y := EuclideanSpace ℝ (Fin m)
  let E_w := EuclideanSpace ℝ (Fin d)
  let toDual := (InnerProductSpace.toDual ℝ E_w).symm
  let M : E_w →ₗ[ℝ] E_w :=
    { toFun := fun w ↦ toDual (B_w w).toContinuousLinearMap
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun r x ↦ by simp [map_smul] }
  have hM_inner : ∀ w₁ w₂ : E_w, ⟪M w₁, w₂⟫_ℝ = B_w w₁ w₂ := fun w₁ w₂ ↦ by
    change InnerProductSpace.toDual ℝ E_w (toDual (B_w w₁).toContinuousLinearMap) w₂ = B_w w₁ w₂
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hM_symm : M.IsSymmetric := fun w₁ w₂ ↦ by
    rw [hM_inner w₁ w₂, real_inner_comm, hM_inner w₂ w₁]
    exact hB_symm.eq w₁ w₂
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    refine hB_nd.1 w fun w₂ ↦ ?_
    rw [← hM_inner w w₂, hw, inner_zero_left]
  have hM_bij : Function.Bijective M :=
    ⟨hM_inj, LinearMap.surjective_of_injective hM_inj⟩
  let L : E_y →ₗ[ℝ] E_w :=
    { toFun := fun y ↦ toDual (B y).toContinuousLinearMap
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun r x ↦ by simp [map_smul] }
  have hL_inner : ∀ y w, ⟪L y, w⟫_ℝ = B y w := fun y w ↦ by
    change InnerProductSpace.toDual ℝ E_w (toDual (B y).toContinuousLinearMap) w = B y w
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  let v₀ : E_w := toDual c.toContinuousLinearMap
  have hv₀_inner : ∀ w, ⟪v₀, w⟫_ℝ = c w := fun w ↦ by
    change InnerProductSpace.toDual ℝ E_w (toDual c.toContinuousLinearMap) w = c w
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  simpa only [hM_inner, hL_inner, hv₀_inner] using
    tendsto_integral_exp_quadratic hd hM_symm hM_bij L v₀ hg hF

/-- Wrapper for nondegenerate Mathlib `QuadraticForm ℝ E_w`:
`P (y, w) = Q w + B y w + c w + g y` where `(QuadraticMap.associatedHom ℝ Q).Nondegenerate`. -/
theorem tendsto_integral_exp_quadraticForm {m d : ℕ} (hd : 0 < d)
    {Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))}
    (hQ : (QuadraticMap.associatedHom ℝ Q).Nondegenerate)
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (c : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : Integrable F volume) :
    Tendsto (fun τ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (τ : ℂ) * ((Q p.2 + B p.1 p.2 + c p.2 + g p.1 : ℝ) : ℂ)) *
          F p)
      atTop (𝓝 0) := by
  let B_w : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)) :=
    (2 : ℝ) • QuadraticMap.associatedHom ℝ Q
  have hB_symm : B_w.IsSymm := ⟨fun x y ↦ by
    simp only [B_w, LinearMap.smul_apply, smul_eq_mul]
    rw [QuadraticMap.associated_isSymm ℝ Q x y]⟩
  have hB_nd : B_w.Nondegenerate :=
    ⟨fun x hx ↦ hQ.1 x fun y ↦
        (mul_eq_zero.mp (by simpa [B_w] using hx y)).resolve_left two_ne_zero,
     fun y hy ↦ hQ.2 y fun x ↦
        (mul_eq_zero.mp (by simpa [B_w] using hy x)).resolve_left two_ne_zero⟩
  have hQ_eq : ∀ w : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * B_w w w = Q w := fun w ↦ by
    simp only [B_w, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.associated_eq_self_apply]
    ring
  simpa only [← hQ_eq] using tendsto_integral_exp_bilinForm hd hB_symm hB_nd B c hg hF

/-! ### 4. Positive Nondegenerate Witness and Degeneracy Sharpness Counterexample -/

/-- **Positive nondegenerate witness**: for `m = 0`, `d = 2`, the hyperbolic quadratic operator
`M (x, y) = (x, -y)` is symmetric and bijective on `ℝ²`, and the integral against the unit-cube
indicator decays to `0` as `τ → +∞`. -/
private theorem witness_nondegenerate_quadratic_riemannLebesgue :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      M.IsSymmetric ∧ Function.Bijective M ∧
        Tendsto (fun τ : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin 2),
          Complex.exp (Complex.I * (τ : ℂ) * (((1 / 2 : ℝ) * ⟪M w, w⟫_ℝ : ℝ) : ℂ)) *
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ)) w)
          atTop (𝓝 0) := by
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun w ↦ WithLp.toLp 2 ![w 0, -w 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_neg] }
  have hM_symm : M.IsSymmetric := fun x y ↦ by
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM_inv : M.comp M = LinearMap.id := by
    ext x i
    fin_cases i <;> simp [M]
  have hM_bij : Function.Bijective M := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨M y, by simpa using LinearMap.congr_fun hM_inv y⟩⟩
    have := congrArg M h
    simpa [LinearMap.comp_apply] using
      (LinearMap.congr_fun hM_inv x).symm.trans (this.trans (LinearMap.congr_fun hM_inv y))
  let F : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun p ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ)) p.2
  have hF_int : Integrable F volume := by
    rw [Measure.volume_eq_prod]
    have hball : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ)))
        volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    have h0 : Integrable (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℂ)) volume := by
      rw [volume_euclideanSpace_eq_dirac]
      exact integrable_dirac (by simp)
    simpa [F] using h0.mul_prod hball
  have htend := tendsto_integral_exp_quadratic (by norm_num : 0 < 2) hM_symm hM_bij 0 0
    (g := fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ)) measurable_const (F := F) hF_int
  have heq : ∀ τ : ℝ,
      ∫ p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] _) p.1, p.2⟫_ℝ +
            ⟪(0 : EuclideanSpace ℝ (Fin 2)), p.2⟫_ℝ + (0 : ℝ) : ℝ) : ℂ)) * F p =
      ∫ w : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (τ : ℂ) * (((1 / 2 : ℝ) * ⟪M w, w⟫_ℝ : ℝ) : ℂ)) *
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ)) w := by
    intro τ
    rw [Measure.volume_eq_prod, integral_prod_symm]
    · simp only [LinearMap.zero_apply, inner_zero_left, add_zero, F]
      simp_rw [volume_euclideanSpace_eq_dirac (ι := Fin 0), integral_dirac]
    · rw [← Measure.volume_eq_prod]
      have hc : Continuous fun p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * (τ : ℂ) *
            (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] _) p.1, p.2⟫_ℝ +
              ⟪(0 : EuclideanSpace ℝ (Fin 2)), p.2⟫_ℝ + (0 : ℝ) : ℝ) : ℂ)) := by
        have hM_cont : Continuous M := M.continuous_of_finiteDimensional
        fun_prop
      exact hF_int.bdd_mul (c := 1) hc.aestronglyMeasurable (.of_forall fun p ↦ by
        have harg : Complex.I * (τ : ℂ) *
            (((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] _) p.1, p.2⟫_ℝ +
              ⟪(0 : EuclideanSpace ℝ (Fin 2)), p.2⟫_ℝ + (0 : ℝ) : ℝ) : ℂ) =
            (((τ * ((1 / 2 : ℝ) * ⟪M p.2, p.2⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
          simp; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I])
  refine ⟨M, hM_symm, hM_bij, ?_⟩
  simpa only [heq] using htend

/-- **Degeneracy sharpness counterexample**: if `M` is symmetric but not bijective (e.g. `M = 0` on
`ℝ¹`), the Riemann–Lebesgue conclusion fails for nonzero integrable amplitudes such as the unit
Gaussian `exp (-‖w‖ ^ 2)` (the integral stays constant and positive for all `τ`). -/
private theorem witness_degenerate_quadratic_no_decay :
    ∃ (M : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (F : EuclideanSpace ℝ (Fin 1) → ℂ),
      M.IsSymmetric ∧ Integrable F volume ∧
        ¬ Tendsto (fun τ : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin 1),
          Complex.exp (Complex.I * (τ : ℂ) * (((1 / 2 : ℝ) * ⟪M w, w⟫_ℝ : ℝ) : ℂ)) * F w)
          atTop (𝓝 0) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun w ↦ Complex.exp (-Complex.ofReal (‖w‖ ^ 2))
  have hF_int : Integrable F volume := by
    have hcont : Continuous F := by
      dsimp only [F]; fun_prop
    have hint_r : Integrable (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖w‖ ^ 2)) volume := by
      have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin 1)) (b := 1) (by norm_num) 0 0
      refine h.norm.congr (.of_forall fun w ↦ ?_)
      simp [Complex.norm_exp, ← Complex.ofReal_pow]
    refine hint_r.mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    dsimp only [F]
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re, le_refl]
  have hval : ∀ τ : ℝ,
      ∫ w : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (τ : ℂ) *
          (((1 / 2 : ℝ) * ⟪(0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) w, w⟫_ℝ : ℝ) : ℂ)) * F w =
      ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    intro τ
    simp only [LinearMap.zero_apply, inner_zero_left, mul_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, F]
    have hreal : (∫ w : EuclideanSpace ℝ (Fin 1), Complex.exp (-Complex.ofReal (‖w‖ ^ 2))) =
        ((∫ w : EuclideanSpace ℝ (Fin 1), Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp [Complex.ofReal_exp]
    rw [hreal]
    congr 1
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 1)) (b := 1)
      zero_lt_one
    simp only [neg_mul, one_mul, div_one, finrank_euclideanSpace_fin, Nat.cast_one] at h
    rw [h, Real.sqrt_eq_rpow]
  refine ⟨0, F, fun _ _ ↦ by simp, hF_int, ?_⟩
  simp_rw [hval]
  intro ht
  have h0 : ((Real.sqrt Real.pi : ℝ) : ℂ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := ((Real.sqrt Real.pi : ℝ) : ℂ))) ht
  have hsq : Real.sqrt Real.pi = 0 := Complex.ofReal_injective h0
  linarith [Real.sqrt_pos.mpr Real.pi_pos]

end PaperLib.MeasureTheory
