/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Secant and Secant-Cubed Fourier Integrals

This module evaluates the real Fourier cosine, sine, and trigonometric-product integrals weighted by
$\mathrm{sech}(b t) = (\cosh(b t))^{-1}$ and $\mathrm{sech}^3(b t) = \cosh(b t)^{-3}$ for any rate
parameter $b > 0$ on both $\mathbb{R}$ and $(0, \infty)$:

1. **First-order hyperbolic secant Fourier integrals**: derived from the normalized complex
   $\mathrm{sech}$ Fourier transform `ExplicitPrimeAbundancy.integral_sech_fourier` by the real
   scaling substitution $t = \pi v / b$ and extraction of real and imaginary parts, yielding
   $\int_{-\infty}^{\infty} \cos(\omega t)/\cosh(b t)\,\mathrm{d}t =
   \pi / (b \cosh(\pi\omega/(2b)))$ and vanishing of the odd sine integral.
2. **Secant-cubed Fourier integrals**: obtained by integrating the exact derivative identity
   $\frac{\mathrm{d}}{\mathrm{d}t}\!\left(\frac{\omega\sin(\omega t)}{\cosh(b t)} -
   \frac{b\sinh(b t)\cos(\omega t)}{\cosh(b t)^2}\right) =
   (\omega^2 + b^2)\frac{\cos(\omega t)}{\cosh(b t)} - 2b^2\frac{\cos(\omega t)}{\cosh(b t)^3}$
   over $\mathbb{R}$ using vanishing boundary limits at $\pm\infty$.
3. **Trigonometric-product secant-cubed integrals**: evaluated on $(0, \infty)$ and $\mathbb{R}$
   via product-to-sum trigonometric identities and odd parity.
4. **Benchmarks and sharpness**: concrete evaluations at $(b, \omega) = (3/2, 4)$ and $(1, 0)$,
   strict positivity of the cosine transform, and non-integrability at the degenerate rate $b = 0$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Real.integrable_cos_div_cosh`, `Real.integrableOn_Ioi_cos_div_cosh`,
  `Real.integral_cos_div_cosh`, `Real.integral_Ioi_cos_div_cosh`,
  `Real.integrable_sin_div_cosh`, `Real.integral_sin_div_cosh`: integrability and evaluation of
  the $\mathrm{sech}(b t)$ Fourier cosine and sine integrals.
* `Real.integrable_cos_div_cosh_cube`, `Real.integrableOn_Ioi_cos_div_cosh_cube`,
  `Real.integrable_inv_cosh_cube`, `Real.integrableOn_Ioi_inv_cosh_cube`,
  `Real.integral_cos_div_cosh_cube`, `Real.integral_Ioi_cos_div_cosh_cube`,
  `Real.integrable_sin_div_cosh_cube`, `Real.integral_sin_div_cosh_cube`: integrability and
  evaluation of the $\mathrm{sech}^3(b t)$ Fourier cosine and sine integrals.
* `Real.integrableOn_Ioi_cos_mul_cos_div_cosh_cube`,
  `Real.integral_Ioi_cos_mul_cos_div_cosh_cube`,
  `Real.integrableOn_Ioi_sin_mul_sin_div_cosh_cube`,
  `Real.integral_Ioi_sin_mul_sin_div_cosh_cube`,
  `Real.integrable_cos_mul_sin_div_cosh_cube`,
  `Real.integral_cos_mul_sin_div_cosh_cube`: product-to-sum $\mathrm{sech}^3(b t)$ integrals.
* `Real.integral_Ioi_cos_four_div_cosh_three_halves_cube`,
  `Real.integral_Ioi_inv_cosh_cube_one`, `Real.integral_cos_div_cosh_cube_pos`,
  `Real.not_integrableOn_Ioi_inv_cosh_zero`, `Real.not_integrable_inv_cosh_cube_zero`: concrete
  benchmark evaluations, positivity, and $b = 0$ sharpness witnesses.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014
  (`doi:10.1007/978-1-4939-1194-3`).
* N. M. Temme, *Special Functions*, Wiley, 1996 (`doi:10.1002/9781118032572`).
* A. Zygmund and R. Fefferman, *Trigonometric Series*, 3rd ed., Cambridge Univ. Press, 2003
  (`doi:10.1017/cbo9781316036587`).
* D. B. Fairlie and A. P. Veselov, *Faulhaber and Bernoulli polynomials and solitons*,
  Physica D **152–153** (2001), 47–50 (`doi:10.1016/s0167-2789(01)00157-9`).
* J. P. Keating and M. Sieber, *Calculation of spectral determinants*, Proc. R. Soc. Lond. A
  **447** (1994), 413–437 (`doi:10.1098/rspa.1994.0148`).
* A. Dutt and V. Rokhlin, *Fast Fourier Transforms for Nonequispaced Data, II*, Appl. Comput.
  Harmon. Anal. **2** (1995), 85–100 (`doi:10.1006/acha.1995.1007`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Real

/-! ### Exponential decay, integrability, and symmetry helpers -/

private lemma inv_cosh_le_two_exp_neg_abs (b t : ℝ) :
    (Real.cosh (b * t))⁻¹ ≤ 2 * Real.exp (-|b| * |t|) := by
  have h1 : Real.exp (|b| * |t|) / 2 ≤ Real.cosh (b * t) := by
    rw [← Real.cosh_abs, abs_mul, Real.cosh_eq]
    linarith [Real.exp_pos (-(|b| * |t|))]
  rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos _)]
  have he : Real.exp (-|b| * |t|) * Real.exp (|b| * |t|) = 1 := by
    rw [← Real.exp_add, show -|b| * |t| + |b| * |t| = 0 by ring, Real.exp_zero]
  calc (1 : ℝ) = 2 * Real.exp (-|b| * |t|) * (Real.exp (|b| * |t|) / 2) := by nlinarith [he]
    _ ≤ 2 * Real.exp (-|b| * |t|) * Real.cosh (b * t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma integrable_of_continuous_abs_le_inv_cosh {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hle : ∀ t : ℝ, |f t| ≤ (Real.cosh (b * t))⁻¹) : Integrable f := by
  refine ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hb).const_mul 2).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  have hle' := (hle t).trans (inv_cosh_le_two_exp_neg_abs b t)
  rwa [abs_of_pos hb] at hle'

private lemma integrable_div_cosh_pow_of_le_one {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ)
    (hg : Continuous g) (hg1 : ∀ t : ℝ, |g t| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun t : ℝ ↦ g t / Real.cosh (b * t) ^ n) := by
  refine integrable_of_continuous_abs_le_inv_cosh hb
    (hg.div (by fun_prop) fun t ↦ (pow_pos (Real.cosh_pos _) n).ne') fun t ↦ ?_
  have hc_pos : 0 < Real.cosh (b * t) := Real.cosh_pos _
  have hc_le : Real.cosh (b * t) ≤ Real.cosh (b * t) ^ n :=
    le_self_pow₀ (Real.one_le_cosh _) (by omega)
  rw [abs_div, abs_of_pos (pow_pos hc_pos n)]
  calc |g t| / Real.cosh (b * t) ^ n
      ≤ 1 / Real.cosh (b * t) ^ n := by gcongr; exact hg1 t
    _ ≤ 1 / Real.cosh (b * t) := by gcongr
    _ = (Real.cosh (b * t))⁻¹ := one_div _

private lemma integral_eq_two_mul_Ioi_of_even {f : ℝ → ℝ} (heven : ∀ t : ℝ, f (-t) = f t) :
    ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
  have h : f = fun t : ℝ ↦ f |t| := by
    ext t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven]
  conv_lhs => rw [h]
  exact integral_comp_abs

private lemma integral_eq_zero_of_odd {f : ℝ → ℝ} (_hf : Integrable f)
    (hodd : ∀ t : ℝ, f (-t) = -f t) :
    ∫ t : ℝ, f t = 0 := by
  have hneg : (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    simpa using Measure.integral_comp_mul_left f (-1)
  have hsub : (∫ t : ℝ, f (-t)) = -∫ t : ℝ, f t := by
    simp_rw [hodd]
    exact integral_neg f
  linarith

private lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-! ### First-order hyperbolic secant Fourier integrals -/

/-- `t ↦ cos (ω * t) / cosh (b * t)` is integrable on `ℝ` for every `0 < b` and `ω : ℝ`. -/
theorem integrable_cos_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (b * t)) := by
  simpa using integrable_div_cosh_pow_of_le_one hb (fun t : ℝ ↦ Real.cos (ω * t))
    (by fun_prop) (fun t ↦ Real.abs_cos_le_one _) (n := 1) le_rfl

/-- `t ↦ cos (ω * t) / cosh (b * t)` is integrable on `(0, ∞)` for every `0 < b` and `ω : ℝ`. -/
theorem integrableOn_Ioi_cos_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (b * t)) (Ioi 0) :=
  (integrable_cos_div_cosh hb ω).integrableOn

private lemma integrable_cexp_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / Complex.cosh ((b : ℂ) * (t : ℂ))) := by
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / Complex.cosh ((b : ℂ) * (t : ℂ))) := by
    refine (Complex.continuous_exp.comp (by fun_prop)).div
      (Complex.continuous_cosh.comp (by fun_prop)) fun t ↦ ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
    exact (Real.cosh_pos _).ne'
  refine ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hb).const_mul 2).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_div]
  have hnum : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hden : ‖Complex.cosh ((b : ℂ) * (t : ℂ))‖ = Real.cosh (b * t) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le]
  rw [hnum, hden, one_div]
  have hle := inv_cosh_le_two_exp_neg_abs b t
  rwa [abs_of_pos hb] at hle

private lemma integral_cexp_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / Complex.cosh ((b : ℂ) * (t : ℂ)) =
      ((Real.pi / (b * Real.cosh (Real.pi * ω / (2 * b))) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun v ↦
    Complex.exp (Complex.I * ((Real.pi * ω / b : ℝ) : ℂ) * (v : ℂ)) /
      Complex.cosh ((Real.pi : ℂ) * (v : ℂ))
  have hfun : (fun t : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / Complex.cosh ((b : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ g ((b / Real.pi) * t) := by
    ext t
    simp only [g]
    congr 2
    · push_cast
      field_simp [hb.ne', Real.pi_pos.ne']
    · push_cast
      field_simp [Real.pi_pos.ne']
  have hscale : ∫ t : ℝ, g ((b / Real.pi) * t) =
      |(b / Real.pi)⁻¹| • ∫ v : ℝ, g v :=
    Measure.integral_comp_mul_left g (b / Real.pi)
  have hbase := ExplicitPrimeAbundancy.integral_sech_fourier (Real.pi * ω / b)
  rw [hfun, hscale, show |(b / Real.pi)⁻¹| = Real.pi / b by
    rw [inv_div, abs_of_pos (div_pos Real.pi_pos hb)]]
  rw [Complex.real_smul]
  dsimp only [g] at hbase ⊢
  rw [hbase, ← Complex.ofReal_mul]
  congr 1
  have harg : (Real.pi * ω / b) / 2 = Real.pi * ω / (2 * b) := by ring
  rw [harg]
  field_simp [hb.ne', (Real.cosh_pos (Real.pi * ω / (2 * b))).ne']

/-- Full-line Fourier cosine transform of `1 / cosh (b * t)` for `0 < b`. -/
theorem integral_cos_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t : ℝ, Real.cos (ω * t) / Real.cosh (b * t) =
      Real.pi / (b * Real.cosh (Real.pi * ω / (2 * b))) := by
  have hre := Complex.reCLM.integral_comp_comm (integrable_cexp_div_cosh hb ω)
  rw [Complex.reCLM_apply] at hre
  simp_rw [Complex.reCLM_apply] at hre
  rw [integral_cexp_div_cosh hb ω, Complex.ofReal_re] at hre
  rw [← hre]
  congr 1
  ext t
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.div_ofReal_re,
    show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Half-line Fourier cosine transform of `1 / cosh (b * t)` for `0 < b`. -/
theorem integral_Ioi_cos_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.cos (ω * t) / Real.cosh (b * t) =
      Real.pi / (2 * b * Real.cosh (Real.pi * ω / (2 * b))) := by
  have heven : ∀ t : ℝ,
      Real.cos (ω * (-t)) / Real.cosh (b * (-t)) = Real.cos (ω * t) / Real.cosh (b * t) := by
    intro t
    simp [mul_neg, Real.cos_neg, Real.cosh_neg]
  have hfull := integral_eq_two_mul_Ioi_of_even
    (f := fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (b * t)) heven
  rw [integral_cos_div_cosh hb ω] at hfull
  linarith [show Real.pi / (2 * b * Real.cosh (Real.pi * ω / (2 * b))) =
    (Real.pi / (b * Real.cosh (Real.pi * ω / (2 * b)))) / 2 by ring]

/-- `t ↦ sin (ω * t) / cosh (b * t)` is integrable on `ℝ` for every `0 < b` and `ω : ℝ`. -/
theorem integrable_sin_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Real.sin (ω * t) / Real.cosh (b * t)) := by
  simpa using integrable_div_cosh_pow_of_le_one hb (fun t : ℝ ↦ Real.sin (ω * t))
    (by fun_prop) (fun t ↦ Real.abs_sin_le_one _) (n := 1) le_rfl

/-- Full-line Fourier sine transform of `1 / cosh (b * t)` vanishes by odd symmetry. -/
theorem integral_sin_div_cosh {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t : ℝ, Real.sin (ω * t) / Real.cosh (b * t) = 0 := by
  refine integral_eq_zero_of_odd (integrable_sin_div_cosh hb ω) fun t ↦ ?_
  simp [mul_neg, Real.sin_neg, Real.cosh_neg, neg_div]

/-! ### Hyperbolic secant-cubed Fourier integrals -/

/-- `t ↦ cos (ω * t) / cosh (b * t) ^ 3` is integrable on `ℝ` for every `0 < b` and `ω : ℝ`. -/
theorem integrable_cos_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (b * t) ^ 3) :=
  integrable_div_cosh_pow_of_le_one hb (fun t : ℝ ↦ Real.cos (ω * t))
    (by fun_prop) (fun t ↦ Real.abs_cos_le_one _) (n := 3) (by norm_num)

/-- `t ↦ cos (ω * t) / cosh (b * t) ^ 3` is integrable on `(0, ∞)` for every `0 < b` and
`ω : ℝ`. -/
theorem integrableOn_Ioi_cos_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (b * t) ^ 3) (Ioi 0) :=
  (integrable_cos_div_cosh_cube hb ω).integrableOn

/-- `t ↦ 1 / cosh (b * t) ^ 3` is integrable on `ℝ` for every `0 < b`. -/
theorem integrable_inv_cosh_cube {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ 1 / Real.cosh (b * t) ^ 3) := by
  simpa using integrable_cos_div_cosh_cube hb 0

/-- `t ↦ 1 / cosh (b * t) ^ 3` is integrable on `(0, ∞)` for every `0 < b`. -/
theorem integrableOn_Ioi_inv_cosh_cube {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ 1 / Real.cosh (b * t) ^ 3) (Ioi 0) :=
  (integrable_inv_cosh_cube hb).integrableOn

private def sechCubeAntideriv (b ω t : ℝ) : ℝ :=
  ω * Real.sin (ω * t) / Real.cosh (b * t) -
    b * Real.sinh (b * t) * Real.cos (ω * t) / Real.cosh (b * t) ^ 2

private lemma sechCube_deriv_alg {b ω c s sn cs : ℝ} (hc : c ≠ 0) (hsq : c ^ 2 - s ^ 2 = 1) :
    (ω * (cs * ω) * c - ω * sn * (s * b)) / c ^ 2 -
      ((b * (c * b) * cs + b * s * (-sn * ω)) * c ^ 2 -
        b * s * cs * (2 * c ^ 1 * (s * b))) / (c ^ 2) ^ 2 =
    (ω ^ 2 + b ^ 2) * (cs / c) - 2 * b ^ 2 * (cs / c ^ 3) := by
  field_simp [hc]
  linear_combination -2 * b ^ 2 * cs * hsq

private lemma hasDerivAt_sechCubeAntideriv (b ω t : ℝ) :
    HasDerivAt (sechCubeAntideriv b ω)
      ((ω ^ 2 + b ^ 2) * (Real.cos (ω * t) / Real.cosh (b * t)) -
        2 * b ^ 2 * (Real.cos (ω * t) / Real.cosh (b * t) ^ 3)) t := by
  have hc_ne : Real.cosh (b * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hbt : HasDerivAt (fun u : ℝ ↦ b * u) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have hwt : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun u : ℝ ↦ ω * Real.sin (ω * u)) (ω * (Real.cos (ω * t) * ω)) t :=
    (hwt.sin).const_mul ω
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (ω * u)) (-Real.sin (ω * t) * ω) t :=
    hwt.cos
  have hch : HasDerivAt (fun u : ℝ ↦ Real.cosh (b * u)) (Real.sinh (b * t) * b) t :=
    hbt.cosh
  have hsh : HasDerivAt (fun u : ℝ ↦ Real.sinh (b * u)) (Real.cosh (b * t) * b) t :=
    hbt.sinh
  have h1 : HasDerivAt (fun u : ℝ ↦ ω * Real.sin (ω * u) / Real.cosh (b * u))
      ((ω * (Real.cos (ω * t) * ω) * Real.cosh (b * t) -
        ω * Real.sin (ω * t) * (Real.sinh (b * t) * b)) / Real.cosh (b * t) ^ 2) t :=
    hsin.div hch hc_ne
  have hnum2 : HasDerivAt (fun u : ℝ ↦ b * Real.sinh (b * u) * Real.cos (ω * u))
      (b * (Real.cosh (b * t) * b) * Real.cos (ω * t) +
        b * Real.sinh (b * t) * (-Real.sin (ω * t) * ω)) t :=
    (hsh.const_mul b).mul hcos
  have hden2 : HasDerivAt (fun u : ℝ ↦ Real.cosh (b * u) ^ 2)
      (2 * Real.cosh (b * t) ^ 1 * (Real.sinh (b * t) * b)) t :=
    hch.pow 2
  have h2 : HasDerivAt
      (fun u : ℝ ↦ b * Real.sinh (b * u) * Real.cos (ω * u) / Real.cosh (b * u) ^ 2)
      (((b * (Real.cosh (b * t) * b) * Real.cos (ω * t) +
          b * Real.sinh (b * t) * (-Real.sin (ω * t) * ω)) * Real.cosh (b * t) ^ 2 -
        b * Real.sinh (b * t) * Real.cos (ω * t) *
          (2 * Real.cosh (b * t) ^ 1 * (Real.sinh (b * t) * b))) /
        (Real.cosh (b * t) ^ 2) ^ 2) t :=
    hnum2.div hden2 (pow_ne_zero 2 hc_ne)
  exact (h1.sub h2).congr_deriv
    (sechCube_deriv_alg hc_ne (Real.cosh_sq_sub_sinh_sq (b * t)))

private lemma tendsto_sechCubeAntideriv_zero {b : ℝ} (hb : 0 < b) (ω : ℝ)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ Real.cosh (b * t)) l atTop) :
    Tendsto (sechCubeAntideriv b ω) l (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (|ω| + b) / Real.cosh (b * t)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero_norm (fun t ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  have hc_pos : 0 < Real.cosh (b * t) := Real.cosh_pos _
  have hsh_le : |Real.sinh (b * t)| ≤ Real.cosh (b * t) := by
    rw [Real.abs_sinh, ← Real.cosh_abs]
    exact (Real.sinh_lt_cosh _).le
  have h1 : |ω * Real.sin (ω * t) / Real.cosh (b * t)| ≤ |ω| / Real.cosh (b * t) := by
    rw [abs_div, abs_mul, abs_of_pos hc_pos]
    gcongr
    calc |ω| * |Real.sin (ω * t)| ≤ |ω| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |ω| := mul_one _
  have h2 : |b * Real.sinh (b * t) * Real.cos (ω * t) / Real.cosh (b * t) ^ 2| ≤
      b / Real.cosh (b * t) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (pow_pos hc_pos 2)]
    calc b * |Real.sinh (b * t)| * |Real.cos (ω * t)| / Real.cosh (b * t) ^ 2
        ≤ b * Real.cosh (b * t) * 1 / Real.cosh (b * t) ^ 2 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = b / Real.cosh (b * t) := by
          field_simp [hc_pos.ne']
  calc |sechCubeAntideriv b ω t|
      ≤ |ω * Real.sin (ω * t) / Real.cosh (b * t)| +
          |b * Real.sinh (b * t) * Real.cos (ω * t) / Real.cosh (b * t) ^ 2| := abs_sub _ _
    _ ≤ |ω| / Real.cosh (b * t) + b / Real.cosh (b * t) := add_le_add h1 h2
    _ = (|ω| + b) / Real.cosh (b * t) := by ring

/-- Full-line Fourier cosine transform of `1 / cosh (b * t) ^ 3` for `0 < b`. -/
theorem integral_cos_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t : ℝ, Real.cos (ω * t) / Real.cosh (b * t) ^ 3 =
      Real.pi * (b ^ 2 + ω ^ 2) / (2 * b ^ 3 * Real.cosh (Real.pi * ω / (2 * b))) := by
  have hint1 : Integrable (fun t : ℝ ↦ (ω ^ 2 + b ^ 2) * (Real.cos (ω * t) / Real.cosh (b * t))) :=
    (integrable_cos_div_cosh hb ω).const_mul _
  have hint2 : Integrable (fun t : ℝ ↦ 2 * b ^ 2 * (Real.cos (ω * t) / Real.cosh (b * t) ^ 3)) :=
    (integrable_cos_div_cosh_cube hb ω).const_mul _
  have htop : Tendsto (sechCubeAntideriv b ω) atTop (𝓝 0) :=
    tendsto_sechCubeAntideriv_zero hb ω
      (Real.tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop hb))
  have hbot : Tendsto (sechCubeAntideriv b ω) atBot (𝓝 0) :=
    tendsto_sechCubeAntideriv_zero hb ω
      (Real.tendsto_cosh_atBot.comp (tendsto_id.const_mul_atBot hb))
  have hFTC := integral_of_hasDerivAt_of_tendsto (hasDerivAt_sechCubeAntideriv b ω)
    (hint1.sub hint2) hbot htop
  rw [sub_self, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_cos_div_cosh hb ω] at hFTC
  have hb_ne : b ≠ 0 := hb.ne'
  have hc_ne : Real.cosh (Real.pi * ω / (2 * b)) ≠ 0 := (Real.cosh_pos _).ne'
  have h2b2 : 2 * b ^ 2 ≠ 0 := by positivity
  have hsolve : 2 * b ^ 2 * ∫ t : ℝ, Real.cos (ω * t) / Real.cosh (b * t) ^ 3 =
      (ω ^ 2 + b ^ 2) * (Real.pi / (b * Real.cosh (Real.pi * ω / (2 * b)))) := by
    linarith
  have hdiv := congrArg (fun x : ℝ ↦ x / (2 * b ^ 2)) hsolve
  rw [mul_div_cancel_left₀ _ h2b2] at hdiv
  rw [hdiv]
  field_simp [hb_ne, hc_ne]
  ring

/-- Half-line Fourier cosine transform of `1 / cosh (b * t) ^ 3` for `0 < b`. -/
theorem integral_Ioi_cos_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.cos (ω * t) / Real.cosh (b * t) ^ 3 =
      Real.pi * (b ^ 2 + ω ^ 2) / (4 * b ^ 3 * Real.cosh (Real.pi * ω / (2 * b))) := by
  have heven : ∀ t : ℝ,
      Real.cos (ω * (-t)) / Real.cosh (b * (-t)) ^ 3 =
        Real.cos (ω * t) / Real.cosh (b * t) ^ 3 := by
    intro t
    simp [mul_neg, Real.cos_neg, Real.cosh_neg]
  have hfull := integral_eq_two_mul_Ioi_of_even
    (f := fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (b * t) ^ 3) heven
  rw [integral_cos_div_cosh_cube hb ω] at hfull
  linarith [show Real.pi * (b ^ 2 + ω ^ 2) / (4 * b ^ 3 * Real.cosh (Real.pi * ω / (2 * b))) =
    (Real.pi * (b ^ 2 + ω ^ 2) / (2 * b ^ 3 * Real.cosh (Real.pi * ω / (2 * b)))) / 2 by ring]

/-- `t ↦ sin (ω * t) / cosh (b * t) ^ 3` is integrable on `ℝ` for every `0 < b` and `ω : ℝ`. -/
theorem integrable_sin_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Real.sin (ω * t) / Real.cosh (b * t) ^ 3) :=
  integrable_div_cosh_pow_of_le_one hb (fun t : ℝ ↦ Real.sin (ω * t))
    (by fun_prop) (fun t ↦ Real.abs_sin_le_one _) (n := 3) (by norm_num)

/-- Full-line Fourier sine transform of `1 / cosh (b * t) ^ 3` vanishes by odd symmetry. -/
theorem integral_sin_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ t : ℝ, Real.sin (ω * t) / Real.cosh (b * t) ^ 3 = 0 := by
  refine integral_eq_zero_of_odd (integrable_sin_div_cosh_cube hb ω) fun t ↦ ?_
  simp [mul_neg, Real.sin_neg, Real.cosh_neg, neg_div]

/-! ### Product-to-sum hyperbolic secant-cubed integrals -/

/-- `t ↦ cos (ω₁ * t) * cos (ω₂ * t) / cosh (b * t) ^ 3` is integrable on `(0, ∞)` for `0 < b`. -/
theorem integrableOn_Ioi_cos_mul_cos_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω₁ ω₂ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.cos (ω₁ * t) * Real.cos (ω₂ * t) / Real.cosh (b * t) ^ 3)
      (Ioi 0) :=
  (integrable_div_cosh_pow_of_le_one hb
    (fun t : ℝ ↦ Real.cos (ω₁ * t) * Real.cos (ω₂ * t)) (by fun_prop)
    (fun t ↦ abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
    (n := 3) (by norm_num)).integrableOn

/-- Half-line integral of `cos (ω₁ * t) * cos (ω₂ * t) / cosh (b * t) ^ 3` for `0 < b`. -/
theorem integral_Ioi_cos_mul_cos_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω₁ ω₂ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.cos (ω₁ * t) * Real.cos (ω₂ * t) / Real.cosh (b * t) ^ 3 =
      (Real.pi / (8 * b ^ 3)) *
        ((b ^ 2 + (ω₁ - ω₂) ^ 2) / Real.cosh (Real.pi * (ω₁ - ω₂) / (2 * b)) +
         (b ^ 2 + (ω₁ + ω₂) ^ 2) / Real.cosh (Real.pi * (ω₁ + ω₂) / (2 * b))) := by
  have hsplit : (fun t : ℝ ↦ Real.cos (ω₁ * t) * Real.cos (ω₂ * t) / Real.cosh (b * t) ^ 3) =
      fun t : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos ((ω₁ - ω₂) * t) / Real.cosh (b * t) ^ 3 +
         Real.cos ((ω₁ + ω₂) * t) / Real.cosh (b * t) ^ 3) := by
    ext t
    have hprod := Real.two_mul_cos_mul_cos (ω₁ * t) (ω₂ * t)
    rw [show ω₁ * t - ω₂ * t = (ω₁ - ω₂) * t by ring,
      show ω₁ * t + ω₂ * t = (ω₁ + ω₂) * t by ring] at hprod
    linear_combination hprod / (2 * Real.cosh (b * t) ^ 3)
  rw [hsplit, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrableOn_Ioi_cos_div_cosh_cube hb (ω₁ - ω₂))
      (integrableOn_Ioi_cos_div_cosh_cube hb (ω₁ + ω₂)),
    integral_Ioi_cos_div_cosh_cube hb (ω₁ - ω₂),
    integral_Ioi_cos_div_cosh_cube hb (ω₁ + ω₂)]
  ring

/-- `t ↦ sin (ω₁ * t) * sin (ω₂ * t) / cosh (b * t) ^ 3` is integrable on `(0, ∞)` for `0 < b`. -/
theorem integrableOn_Ioi_sin_mul_sin_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω₁ ω₂ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.sin (ω₁ * t) * Real.sin (ω₂ * t) / Real.cosh (b * t) ^ 3)
      (Ioi 0) :=
  (integrable_div_cosh_pow_of_le_one hb
    (fun t : ℝ ↦ Real.sin (ω₁ * t) * Real.sin (ω₂ * t)) (by fun_prop)
    (fun t ↦ abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
    (n := 3) (by norm_num)).integrableOn

/-- Half-line integral of `sin (ω₁ * t) * sin (ω₂ * t) / cosh (b * t) ^ 3` for `0 < b`. -/
theorem integral_Ioi_sin_mul_sin_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω₁ ω₂ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.sin (ω₁ * t) * Real.sin (ω₂ * t) / Real.cosh (b * t) ^ 3 =
      (Real.pi / (8 * b ^ 3)) *
        ((b ^ 2 + (ω₁ - ω₂) ^ 2) / Real.cosh (Real.pi * (ω₁ - ω₂) / (2 * b)) -
         (b ^ 2 + (ω₁ + ω₂) ^ 2) / Real.cosh (Real.pi * (ω₁ + ω₂) / (2 * b))) := by
  have hsplit : (fun t : ℝ ↦ Real.sin (ω₁ * t) * Real.sin (ω₂ * t) / Real.cosh (b * t) ^ 3) =
      fun t : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos ((ω₁ - ω₂) * t) / Real.cosh (b * t) ^ 3 -
         Real.cos ((ω₁ + ω₂) * t) / Real.cosh (b * t) ^ 3) := by
    ext t
    have hprod := Real.two_mul_sin_mul_sin (ω₁ * t) (ω₂ * t)
    rw [show ω₁ * t - ω₂ * t = (ω₁ - ω₂) * t by ring,
      show ω₁ * t + ω₂ * t = (ω₁ + ω₂) * t by ring] at hprod
    linear_combination hprod / (2 * Real.cosh (b * t) ^ 3)
  rw [hsplit, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrableOn_Ioi_cos_div_cosh_cube hb (ω₁ - ω₂))
      (integrableOn_Ioi_cos_div_cosh_cube hb (ω₁ + ω₂)),
    integral_Ioi_cos_div_cosh_cube hb (ω₁ - ω₂),
    integral_Ioi_cos_div_cosh_cube hb (ω₁ + ω₂)]
  ring

/-- `t ↦ cos (ω₁ * t) * sin (ω₂ * t) / cosh (b * t) ^ 3` is integrable on `ℝ` for `0 < b`. -/
theorem integrable_cos_mul_sin_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω₁ ω₂ : ℝ) :
    Integrable (fun t : ℝ ↦ Real.cos (ω₁ * t) * Real.sin (ω₂ * t) / Real.cosh (b * t) ^ 3) :=
  integrable_div_cosh_pow_of_le_one hb
    (fun t : ℝ ↦ Real.cos (ω₁ * t) * Real.sin (ω₂ * t)) (by fun_prop)
    (fun t ↦ abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
    (n := 3) (by norm_num)

/-- Full-line integral of `cos (ω₁ * t) * sin (ω₂ * t) / cosh (b * t) ^ 3` vanishes by oddness. -/
theorem integral_cos_mul_sin_div_cosh_cube {b : ℝ} (hb : 0 < b) (ω₁ ω₂ : ℝ) :
    ∫ t : ℝ, Real.cos (ω₁ * t) * Real.sin (ω₂ * t) / Real.cosh (b * t) ^ 3 = 0 := by
  refine integral_eq_zero_of_odd (integrable_cos_mul_sin_div_cosh_cube hb ω₁ ω₂) fun t ↦ ?_
  simp [mul_neg, Real.cos_neg, Real.sin_neg, Real.cosh_neg, neg_div]

/-! ### Benchmarks, positivity, and sharpness at `b = 0` -/

/-- Concrete benchmark evaluation at `b = 3 / 2` and `ω = 4`:
`∫ t in Ioi 0, cos (4 * t) / cosh ((3 / 2) * t) ^ 3 = 73 * π / (54 * cosh (4 * π / 3))`. -/
theorem integral_Ioi_cos_four_div_cosh_three_halves_cube :
    ∫ t in Ioi (0 : ℝ), Real.cos (4 * t) / Real.cosh ((3 / 2 : ℝ) * t) ^ 3 =
      73 * Real.pi / (54 * Real.cosh (4 * Real.pi / 3)) := by
  rw [integral_Ioi_cos_div_cosh_cube (by norm_num : (0 : ℝ) < 3 / 2) 4]
  have harg : Real.pi * 4 / (2 * (3 / 2 : ℝ)) = 4 * Real.pi / 3 := by ring
  rw [harg]
  have hc_ne : Real.cosh (4 * Real.pi / 3) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hc_ne]
  norm_num

/-- Concrete benchmark evaluation at `b = 1` and `ω = 0`:
`∫ t in Ioi 0, 1 / cosh t ^ 3 = π / 4`. -/
theorem integral_Ioi_inv_cosh_cube_one :
    ∫ t in Ioi (0 : ℝ), 1 / Real.cosh t ^ 3 = Real.pi / 4 := by
  have h := integral_Ioi_cos_div_cosh_cube one_pos 0
  simpa using h

/-- Strict positivity of `∫ t : ℝ, cos (ω * t) / cosh (b * t) ^ 3` for all `0 < b` and
`ω : ℝ`. -/
theorem integral_cos_div_cosh_cube_pos {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    0 < ∫ t : ℝ, Real.cos (ω * t) / Real.cosh (b * t) ^ 3 := by
  rw [integral_cos_div_cosh_cube hb ω]
  positivity

/-- Sharpness at `b = 0`: `t ↦ (cosh (0 * t))⁻¹` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_Ioi_inv_cosh_zero :
    ¬ IntegrableOn (fun t : ℝ ↦ (Real.cosh (0 * t))⁻¹) (Ioi 0) := by
  simp only [zero_mul, Real.cosh_zero, inv_one]
  rw [integrableOn_const_iff]
  simp

/-- Sharpness at `b = 0`: `t ↦ 1 / cosh (0 * t) ^ 3` is not integrable on `ℝ`. -/
theorem not_integrable_inv_cosh_cube_zero :
    ¬ Integrable (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (0 * t) ^ 3) := by
  simp only [zero_mul, Real.cosh_zero, one_pow, div_one]
  rw [integrable_const_iff]
  simp [isFiniteMeasure_iff]

end Real
