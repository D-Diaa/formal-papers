module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.GaussDigamma
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Complex Exponential Kernel, Cauchy–Lorentzian Inversion, and Laplace–Digamma Integrals

Complex two-sided exponential kernel `ω ↦ exp (-γ * |ω|)` and Cauchy–Lorentzian kernel
`μ ↦ (1 / π) * (γ / (μ ^ 2 + γ ^ 2))` (for `γ.re ≠ 0`, with Fourier inversion for `0 < γ.re`),
angular-frequency Fourier inversion and Parseval identities on `ℝ`, and Laplace–digamma /
hyperbolic secant integrals on `(0, ∞)`.

## Main declarations

* `Fourier.complexExpNegMulAbs`, `Fourier.complexCauchyKernel` (`_def`, `_apply`, `_ofReal`,
  `_neg`, `_conj`, `norm_complexExpNegMulAbs`, `ofReal_sq_add_sq_ne_zero`, continuity,
  `Integrable` / `_of_re_ne_zero`, `MemLp ... 2` / `_of_re_ne_zero`),
  `Fourier.integral_exp_mul_I_mul_complexExpNegMulAbs`, `Fourier.fourier_complexExpNegMulAbs`,
  `Fourier.integral_exp_mul_I_mul_complexCauchyKernel`,
  `Fourier.integral_exp_neg_mul_I_mul_complexCauchyKernel`,
  `Fourier.convolution_complexCauchyKernel_fourier`.
* `Fourier.angFourier` (`_def`, `_apply`), `Fourier.bochnerFourier_eq_smul_angFourier`,
  `Fourier.bochnerFourierInv_eq_smul_angFourier`, `Fourier.angFourier_eq_fourierInv`,
  `Fourier.continuous_angFourier`, `Fourier.angFourier_neg_of_even`,
  `Fourier.angFourier_complexCauchyKernel`, `Fourier.angFourier_convolution_complexCauchyKernel`,
  `Fourier.integral_mul_eq_angFourier` (`_of_even_angFourier`, `_of_even`),
  `Fourier.integral_mul_complexCauchyKernel_eq`, `Fourier.angFourier_eq_ae_of_eq_inv`,
  `Fourier.angFourier_eq_of_continuous_of_eq_inv`.
* `Complex.digamma_conj`, `Complex.digamma_boundary_reflection`,
  `Complex.integrableOn_exp_neg_mul_inv_one_add_exp`,
  `Complex.integral_exp_neg_mul_inv_one_add_exp`, `Real.integral_exp_neg_inv_one_add_exp`,
  `Real.integral_exp_neg_half_inv_one_add_exp`, `Complex.integrableOn_cos_div_cosh_half`,
  `Complex.integral_cos_div_cosh_half`, `Real.integrableOn_cos_div_cosh_half`,
  `Real.integral_cos_div_cosh_half`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped FourierTransform InnerProductSpace

namespace Fourier

section Kernels

/-- The complex-parameter two-sided exponential kernel `ω ↦ exp (-γ * |ω|)` on `ℝ`. -/
def complexExpNegMulAbs (γ : ℂ) (ω : ℝ) : ℂ := Complex.exp (-γ * ((|ω| : ℝ) : ℂ))

/-- Function-level unfolding of `complexExpNegMulAbs`. -/
theorem complexExpNegMulAbs_def (γ : ℂ) :
    complexExpNegMulAbs γ = fun ω : ℝ ↦ Complex.exp (-γ * ((|ω| : ℝ) : ℂ)) := by rfl

/-- Evaluation formula for `complexExpNegMulAbs`. -/
@[simp, grind =]
theorem complexExpNegMulAbs_apply (γ : ℂ) (ω : ℝ) :
    complexExpNegMulAbs γ ω = Complex.exp (-γ * ((|ω| : ℝ) : ℂ)) := by rfl

/-- Real-parameter specialization of `complexExpNegMulAbs`. -/
theorem complexExpNegMulAbs_ofReal (a ω : ℝ) :
    complexExpNegMulAbs (a : ℂ) ω = (Real.exp (-(a * |ω|)) : ℂ) := by
  rw [complexExpNegMulAbs_apply, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- Evenness of `complexExpNegMulAbs` in `ω`. -/
theorem complexExpNegMulAbs_neg (γ : ℂ) (ω : ℝ) :
    complexExpNegMulAbs γ (-ω) = complexExpNegMulAbs γ ω := by
  simp only [complexExpNegMulAbs_apply, abs_neg]

/-- Conjugation equivariance of `complexExpNegMulAbs` in `γ`. -/
theorem complexExpNegMulAbs_conj (γ : ℂ) (ω : ℝ) :
    complexExpNegMulAbs (star γ) ω = star (complexExpNegMulAbs γ ω) := by
  simp only [complexExpNegMulAbs_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_ofReal]

/-- Exact modulus of `complexExpNegMulAbs γ ω`: `‖exp (-γ * |ω|)‖ = Real.exp (-(γ.re * |ω|))`. -/
theorem norm_complexExpNegMulAbs (γ : ℂ) (ω : ℝ) :
    ‖complexExpNegMulAbs γ ω‖ = Real.exp (-(γ.re * |ω|)) := by
  rw [complexExpNegMulAbs_apply, Complex.norm_exp]; congr 1; simp [Complex.mul_re]

/-- Continuity of `ω ↦ complexExpNegMulAbs γ ω` for every `γ : ℂ`. -/
theorem continuous_complexExpNegMulAbs (γ : ℂ) : Continuous (complexExpNegMulAbs γ) := by
  rw [complexExpNegMulAbs_def]; fun_prop

/-- Lebesgue integrability of `complexExpNegMulAbs γ` on `ℝ` whenever `0 < γ.re`. -/
theorem integrable_complexExpNegMulAbs {γ : ℂ} (hγ : 0 < γ.re) :
    Integrable (complexExpNegMulAbs γ) :=
  (TauCeti.integrable_exp_neg_mul_abs hγ).mono'
    (continuous_complexExpNegMulAbs γ).aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [norm_complexExpNegMulAbs])

/-- Square-integrability of `complexExpNegMulAbs γ` on `ℝ` whenever `0 < γ.re`. -/
theorem memLp_two_complexExpNegMulAbs {γ : ℂ} (hγ : 0 < γ.re) :
    MemLp (complexExpNegMulAbs γ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_complexExpNegMulAbs γ).aestronglyMeasurable).mpr
    ((TauCeti.integrable_exp_neg_mul_abs (by linarith : 0 < 2 * γ.re)).congr
      (.of_forall fun ω ↦ ?_))
  dsimp only; rw [norm_complexExpNegMulAbs, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The complex-parameter Cauchy–Lorentzian kernel `μ ↦ (1 / π) * (γ / (μ ^ 2 + γ ^ 2))`. -/
def complexCauchyKernel (γ : ℂ) (μ : ℝ) : ℂ := (1 / Real.pi : ℂ) * (γ / ((μ : ℂ) ^ 2 + γ ^ 2))

/-- Function-level unfolding of `complexCauchyKernel`. -/
theorem complexCauchyKernel_def (γ : ℂ) :
    complexCauchyKernel γ = fun μ : ℝ ↦ (1 / Real.pi : ℂ) * (γ / ((μ : ℂ) ^ 2 + γ ^ 2)) := by rfl

/-- Evaluation formula for `complexCauchyKernel`. -/
@[simp, grind =]
theorem complexCauchyKernel_apply (γ : ℂ) (μ : ℝ) :
    complexCauchyKernel γ μ = (1 / Real.pi : ℂ) * (γ / ((μ : ℂ) ^ 2 + γ ^ 2)) := by rfl

/-- Real-parameter specialization of `complexCauchyKernel`. -/
theorem complexCauchyKernel_ofReal (a μ : ℝ) :
    complexCauchyKernel (a : ℂ) μ = ((a / Real.pi : ℝ) : ℂ) / ((μ ^ 2 + a ^ 2 : ℝ) : ℂ) := by
  rw [complexCauchyKernel_apply]; push_cast; ring

/-- Evenness of `complexCauchyKernel` in `μ`. -/
theorem complexCauchyKernel_neg (γ : ℂ) (μ : ℝ) :
    complexCauchyKernel γ (-μ) = complexCauchyKernel γ μ := by
  simp only [complexCauchyKernel_apply, Complex.ofReal_neg, neg_sq]

/-- Conjugation equivariance of `complexCauchyKernel` in `γ`. -/
theorem complexCauchyKernel_conj (γ : ℂ) (μ : ℝ) :
    complexCauchyKernel (star γ) μ = star (complexCauchyKernel γ μ) := by
  simp only [complexCauchyKernel_apply, Complex.star_def, map_mul, map_div₀, map_one,
    Complex.conj_ofReal, map_add, map_pow]

private lemma gamma_re_sq_le_norm_sq_add_sq (γ : ℂ) (μ : ℝ) :
    γ.re ^ 2 ≤ ‖(μ : ℂ) ^ 2 + γ ^ 2‖ := by
  have hfac : (μ : ℂ) ^ 2 + γ ^ 2 = ((μ : ℂ) + Complex.I * γ) * ((μ : ℂ) - Complex.I * γ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have him1 : |γ.re| ≤ ‖(μ : ℂ) + Complex.I * γ‖ := by
    simpa [Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm ((μ : ℂ) + Complex.I * γ)
  have him2 : |γ.re| ≤ ‖(μ : ℂ) - Complex.I * γ‖ := by
    simpa [Complex.sub_im, Complex.mul_im] using Complex.abs_im_le_norm ((μ : ℂ) - Complex.I * γ)
  rw [hfac, norm_mul, sq, ← abs_mul_abs_self γ.re]
  exact mul_le_mul him1 him2 (abs_nonneg _) (norm_nonneg _)

/-- Whenever `γ.re ≠ 0`, `(μ : ℂ) ^ 2 + γ ^ 2` never vanishes for real `μ`. -/
theorem ofReal_sq_add_sq_ne_zero {γ : ℂ} (hγ : γ.re ≠ 0) (μ : ℝ) : (μ : ℂ) ^ 2 + γ ^ 2 ≠ 0 :=
  norm_ne_zero_iff.mp
    (lt_of_lt_of_le (sq_pos_of_ne_zero hγ) (gamma_re_sq_le_norm_sq_add_sq γ μ)).ne'

/-- Continuity of `μ ↦ complexCauchyKernel γ μ` whenever `γ.re ≠ 0`. -/
theorem continuous_complexCauchyKernel {γ : ℂ} (hγ : γ.re ≠ 0) :
    Continuous (complexCauchyKernel γ) := by
  rw [complexCauchyKernel_def]
  exact continuous_const.mul
    (Continuous.div continuous_const (by fun_prop) (ofReal_sq_add_sq_ne_zero hγ))

private lemma norm_complexCauchyKernel_le {γ : ℂ} (hγ : γ.re ≠ 0) (μ : ℝ) :
    ‖complexCauchyKernel γ μ‖ ≤
      ((1 / Real.pi) * ‖γ‖ * (1 + (‖γ‖ ^ 2 + 1) / γ.re ^ 2)) * (μ ^ 2 + 1)⁻¹ := by
  have hden : 0 < ‖(μ : ℂ) ^ 2 + γ ^ 2‖ := norm_pos_iff.mpr (ofReal_sq_add_sq_ne_zero hγ μ)
  have hmu : 0 < μ ^ 2 + 1 := by positivity
  have hre : 0 < γ.re ^ 2 := sq_pos_of_ne_zero hγ
  have h1 : γ.re ^ 2 ≤ ‖(μ : ℂ) ^ 2 + γ ^ 2‖ := gamma_re_sq_le_norm_sq_add_sq γ μ
  have h2 : μ ^ 2 ≤ ‖(μ : ℂ) ^ 2 + γ ^ 2‖ + ‖γ‖ ^ 2 := by
    have h := norm_sub_le ((μ : ℂ) ^ 2 + γ ^ 2) (γ ^ 2)
    rwa [add_sub_cancel_right, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h
  have hmul : ‖γ‖ ^ 2 + 1 = ((‖γ‖ ^ 2 + 1) / γ.re ^ 2) * γ.re ^ 2 := by field_simp [hre.ne']
  have hbound : μ ^ 2 + 1 ≤ (1 + (‖γ‖ ^ 2 + 1) / γ.re ^ 2) * ‖(μ : ℂ) ^ 2 + γ ^ 2‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (div_nonneg (by positivity : 0 ≤ ‖γ‖ ^ 2 + 1) hre.le)]
  have hinv : ‖(μ : ℂ) ^ 2 + γ ^ 2‖⁻¹ ≤ (1 + (‖γ‖ ^ 2 + 1) / γ.re ^ 2) * (μ ^ 2 + 1)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hden]
    calc 1 = (μ ^ 2 + 1) * (μ ^ 2 + 1)⁻¹ := (mul_inv_cancel₀ hmu.ne').symm
      _ ≤ (1 + (‖γ‖ ^ 2 + 1) / γ.re ^ 2) * (μ ^ 2 + 1)⁻¹ * ‖(μ : ℂ) ^ 2 + γ ^ 2‖ := by
          nlinarith [inv_nonneg.mpr hmu.le]
  rw [complexCauchyKernel_apply, norm_mul, norm_div, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_div, div_eq_mul_inv]
  simpa only [one_div, mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hinv (norm_nonneg γ)) (by positivity : 0 ≤ 1 / Real.pi)

/-- Lebesgue integrability of `complexCauchyKernel γ` on `ℝ` whenever `γ.re ≠ 0`. -/
theorem integrable_complexCauchyKernel_of_re_ne_zero {γ : ℂ} (hγ : γ.re ≠ 0) :
    Integrable (complexCauchyKernel γ) := by
  set C : ℝ := (1 / Real.pi) * ‖γ‖ * (1 + (‖γ‖ ^ 2 + 1) / γ.re ^ 2)
  exact (by simpa [one_pow] using (TauCeti.integrable_inv_sq_add_sq one_ne_zero).const_mul C :
      Integrable (fun μ : ℝ ↦ C * (μ ^ 2 + 1)⁻¹)).mono'
    (continuous_complexCauchyKernel hγ).aestronglyMeasurable
    (.of_forall fun μ ↦ norm_complexCauchyKernel_le hγ μ)

/-- Lebesgue integrability of `complexCauchyKernel γ` on `ℝ` whenever `0 < γ.re`. -/
theorem integrable_complexCauchyKernel {γ : ℂ} (hγ : 0 < γ.re) :
    Integrable (complexCauchyKernel γ) :=
  integrable_complexCauchyKernel_of_re_ne_zero hγ.ne'

/-- Square-integrability of `complexCauchyKernel γ` on `ℝ` whenever `γ.re ≠ 0`. -/
theorem memLp_two_complexCauchyKernel_of_re_ne_zero {γ : ℂ} (hγ : γ.re ≠ 0) :
    MemLp (complexCauchyKernel γ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_complexCauchyKernel hγ).aestronglyMeasurable).mpr ?_
  set C : ℝ := (1 / Real.pi) * ‖γ‖ * (1 + (‖γ‖ ^ 2 + 1) / γ.re ^ 2)
  refine (by simpa [one_pow] using
      (TauCeti.integrable_inv_sq_add_sq one_ne_zero).const_mul (C ^ 2) :
      Integrable (fun μ : ℝ ↦ C ^ 2 * (μ ^ 2 + 1)⁻¹)).mono'
    ((continuous_complexCauchyKernel hγ).norm.pow 2).aestronglyMeasurable
    (.of_forall fun μ ↦ ?_)
  dsimp only [Pi.pow_apply]
  have hsq : ‖complexCauchyKernel γ μ‖ ^ 2 ≤ (C * (μ ^ 2 + 1)⁻¹) ^ 2 := by
    have := norm_complexCauchyKernel_le hγ μ; gcongr
  have hpow : ((μ ^ 2 + 1)⁻¹) ^ 2 ≤ (μ ^ 2 + 1)⁻¹ := by
    simpa [sq] using mul_le_of_le_one_right (inv_nonneg.mpr (by positivity : 0 ≤ μ ^ 2 + 1))
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg μ]))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (hsq.trans_eq (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg C))

/-- Square-integrability of `complexCauchyKernel γ` on `ℝ` whenever `0 < γ.re`. -/
theorem memLp_two_complexCauchyKernel {γ : ℂ} (hγ : 0 < γ.re) :
    MemLp (complexCauchyKernel γ) 2 volume :=
  memLp_two_complexCauchyKernel_of_re_ne_zero hγ.ne'

end Kernels

section Inversion

/-- Direct complex Fourier integral of `complexExpNegMulAbs γ` for `0 < γ.re`. -/
theorem integral_exp_mul_I_mul_complexExpNegMulAbs {γ : ℂ} (hγ : 0 < γ.re) (μ : ℝ) :
    ∫ ω : ℝ, Complex.exp (Complex.I * (μ : ℂ) * (ω : ℂ)) * complexExpNegMulAbs γ ω =
      2 * γ / ((μ : ℂ) ^ 2 + γ ^ 2) := by
  have hint : Integrable
      (fun ω : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (ω : ℂ)) * complexExpNegMulAbs γ ω) :=
    (integrable_complexExpNegMulAbs hγ).bdd_mul (c := 1) (by fun_prop) (.of_forall fun ω ↦ by
      rw [show Complex.I * (μ : ℂ) * (ω : ℂ) = ((μ * ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have hm : EqOn (fun ω : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (ω : ℂ)) * complexExpNegMulAbs γ ω)
      (fun ω : ℝ ↦ Complex.exp ((γ + Complex.I * (μ : ℂ)) * (ω : ℂ))) (Iic 0) := fun ω hω ↦ by
    dsimp only; rw [complexExpNegMulAbs_apply, ← Complex.exp_add]; congr 1
    rw [abs_of_nonpos (mem_Iic.mp hω), Complex.ofReal_neg]; ring
  have hp : EqOn (fun ω : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (ω : ℂ)) * complexExpNegMulAbs γ ω)
      (fun ω : ℝ ↦ Complex.exp ((-γ + Complex.I * (μ : ℂ)) * (ω : ℂ))) (Ioi 0) := fun ω hω ↦ by
    dsimp only; rw [complexExpNegMulAbs_apply, ← Complex.exp_add]; congr 1
    rw [abs_of_pos (mem_Ioi.mp hω)]; ring
  have hne1 : γ + Complex.I * (μ : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  have hne2 : -γ + Complex.I * (μ : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  have hprod : (γ + Complex.I * (μ : ℂ)) * (-γ + Complex.I * (μ : ℂ)) =
      -((μ : ℂ) ^ 2 + γ ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun measurableSet_Iic hm, setIntegral_congr_fun measurableSet_Ioi hp,
    integral_exp_mul_complex_Iic (by simpa using hγ) 0,
    integral_exp_mul_complex_Ioi (by simpa using hγ) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne1, hne2, ofReal_sq_add_sq_ne_zero hγ.ne' μ]; linear_combination (-2 * γ) * hprod

/-- Mathlib Fourier transform of `complexExpNegMulAbs γ` for `0 < γ.re`. -/
theorem fourier_complexExpNegMulAbs {γ : ℂ} (hγ : 0 < γ.re) (ξ : ℝ) :
    𝓕 (complexExpNegMulAbs γ) ξ =
      (2 * Real.pi : ℂ) * complexCauchyKernel γ (2 * Real.pi * ξ) := by
  rw [Real.fourier_eq', show (∫ ω : ℝ, Complex.exp ((↑(-2 * Real.pi * ⟪ω, ξ⟫_ℝ) * Complex.I)) •
        complexExpNegMulAbs γ ω) =
      ∫ ω : ℝ, Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (ω : ℂ)) *
        complexExpNegMulAbs γ ω from integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [smul_eq_mul]; congr 2
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]; push_cast; ring),
    integral_exp_mul_I_mul_complexExpNegMulAbs hγ (-2 * Real.pi * ξ), complexCauchyKernel_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [show (-2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 + γ ^ 2 =
    (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 + γ ^ 2 by ring]
  field_simp [hpi]

/-- Fourier inversion for `complexCauchyKernel γ` when `0 < γ.re`. -/
theorem integral_exp_mul_I_mul_complexCauchyKernel {γ : ℂ} (hγ : 0 < γ.re) (ω : ℝ) :
    ∫ μ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * complexCauchyKernel γ μ =
      complexExpNegMulAbs γ ω := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hFf_int : Integrable (𝓕 (complexExpNegMulAbs γ)) :=
    (((integrable_complexCauchyKernel hγ).comp_mul_left' h2pi).const_mul _).congr
      (.of_forall fun ξ ↦ (fourier_complexExpNegMulAbs hγ ξ).symm)
  have hinv := congrFun ((continuous_complexExpNegMulAbs γ).fourierInv_fourier_eq
    (integrable_complexExpNegMulAbs hγ) hFf_int) ω
  rw [Real.fourierInv_eq'] at hinv
  let H : ℝ → ℂ := fun μ ↦
    (2 * Real.pi : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * complexCauchyKernel γ μ)
  have hrew : (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪ξ, ω⟫_ℝ) * Complex.I)) •
        𝓕 (complexExpNegMulAbs γ) ξ) = ∫ ξ : ℝ, H (2 * Real.pi * ξ) :=
    integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only [H]
      rw [smul_eq_mul, fourier_complexExpNegMulAbs hγ ξ, RCLike.inner_apply, starRingEnd_apply,
        star_trivial, show ((2 * Real.pi * (ω * ξ) : ℝ) : ℂ) * Complex.I =
          Complex.I * (ω : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) by push_cast; ring]; ring)
  rw [hrew, Measure.integral_comp_mul_left H (2 * Real.pi),
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul, integral_const_mul,
    ← mul_assoc, show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * Real.pi : ℂ) = 1 by
      push_cast; exact inv_mul_cancel₀ hpiC, one_mul] at hinv
  exact hinv

/-- Conjugate-frequency Fourier integral of `complexCauchyKernel γ` when `0 < γ.re`. -/
theorem integral_exp_neg_mul_I_mul_complexCauchyKernel {γ : ℂ} (hγ : 0 < γ.re) (ω : ℝ) :
    ∫ μ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (μ : ℂ)) * complexCauchyKernel γ μ =
      complexExpNegMulAbs γ ω := by
  rw [show (fun μ : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (μ : ℂ)) * complexCauchyKernel γ μ) =
      fun μ : ℝ ↦ Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (μ : ℂ)) *
        complexCauchyKernel γ μ from funext fun μ ↦ by congr 2; push_cast; ring,
    integral_exp_mul_I_mul_complexCauchyKernel hγ (-ω), complexExpNegMulAbs_neg]

/-- Convolution with `complexCauchyKernel γ` (`0 < γ.re`) multiplies the angular-frequency Fourier
transform by `complexExpNegMulAbs γ`. -/
theorem convolution_complexCauchyKernel_fourier {f : ℝ → ℂ} (hf : Integrable f)
    {γ : ℂ} (hγ : 0 < γ.re) (ω : ℝ) :
    ∫ μ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) *
        ∫ ν : ℝ, complexCauchyKernel γ (μ - ν) * f ν =
      complexExpNegMulAbs γ ω * ∫ ν : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (ν : ℂ)) * f ν := by
  let F : ℝ → ℝ → ℂ := fun μ ν ↦
    Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * (complexCauchyKernel γ (μ - ν) * f ν)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (p.1 : ℂ)))
      |>.aestronglyMeasurable).mul
      (((continuous_complexCauchyKernel hγ.ne').comp (continuous_fst.sub continuous_snd))
        |>.aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hnorm_eq (μ ν : ℝ) : ‖F μ ν‖ = ‖complexCauchyKernel γ (μ - ν)‖ * ‖f ν‖ := by
    dsimp only [F]
    rw [norm_mul, show Complex.I * (ω : ℂ) * (μ : ℂ) = ((ω * μ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
  have hslice (ν : ℝ) : Integrable (fun μ : ℝ ↦ F μ ν) volume :=
    ((((integrable_complexCauchyKernel hγ).comp_sub_right ν).mul_const (f ν)).norm).mono'
      ((by fun_prop : Continuous fun μ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ))).mul
        (((continuous_complexCauchyKernel hγ.ne').comp (continuous_id.sub continuous_const)).mul
          continuous_const)).aestronglyMeasurable
      (.of_forall fun μ ↦ by rw [hnorm_eq, norm_mul])
  have houter : Integrable (fun ν : ℝ ↦ ∫ μ : ℝ, ‖F μ ν‖) volume := by
    simp_rw [fun ν ↦ show ∫ μ : ℝ, ‖F μ ν‖ = (∫ t : ℝ, ‖complexCauchyKernel γ t‖) * ‖f ν‖ by
      simp_rw [hnorm_eq, integral_mul_const,
        integral_sub_right_eq_self (fun t : ℝ ↦ ‖complexCauchyKernel γ t‖) ν]]
    exact hf.norm.const_mul _
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) :=
    (integrable_prod_iff' hF_meas).mpr ⟨.of_forall hslice, houter⟩
  have heval (ν : ℝ) : ∫ μ : ℝ, F μ ν =
      (Complex.exp (Complex.I * (ω : ℂ) * (ν : ℂ)) * f ν) * complexExpNegMulAbs γ ω := by
    rw [← integral_add_right_eq_self (fun μ : ℝ ↦ F μ ν) ν, show (fun t : ℝ ↦ F (t + ν) ν) =
        fun t : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ν : ℂ)) * f ν) *
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * complexCauchyKernel γ t) from
        funext fun t ↦ by dsimp only [F]; rw [add_sub_cancel_right, Complex.ofReal_add, mul_add,
          Complex.exp_add]; ring,
      integral_const_mul, integral_exp_mul_I_mul_complexCauchyKernel hγ ω]
  rw [integral_congr_ae (.of_forall fun μ ↦ (integral_const_mul _ _).symm),
    integral_integral_swap hF_int]
  simp_rw [heval, integral_mul_const]; ring

end Inversion

section Parseval

/-- Angular-frequency Fourier transform `angFourier f ω = ∫ μ, exp (I * ω * μ) * f μ`. -/
def angFourier (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ μ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * f μ

/-- Function-level unfolding of `angFourier`. -/
theorem angFourier_def (f : ℝ → ℂ) :
    angFourier f = fun ω : ℝ ↦ ∫ μ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * f μ := by
  rfl

/-- Evaluation formula for `angFourier`. -/
@[simp, grind =]
theorem angFourier_apply (f : ℝ → ℂ) (ω : ℝ) :
    angFourier f ω = ∫ μ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * f μ := by rfl

/-- Relation between `MeasureTheory.bochnerFourier` on `ℝ` and `angFourier`. -/
theorem bochnerFourier_eq_smul_angFourier (f : ℝ → ℂ) (ω : ℝ) :
    MeasureTheory.bochnerFourier f ω =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * angFourier f (-ω) := by
  rw [MeasureTheory.bochnerFourier_def, angFourier_apply, Module.finrank_self ℝ,
    Nat.cast_one, Complex.real_smul]
  congr 1; exact integral_congr_ae (.of_forall fun μ ↦ by
    dsimp only; rw [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 2; push_cast; ring)

/-- Relation between `MeasureTheory.bochnerFourierInv` on `ℝ` and `angFourier`. -/
theorem bochnerFourierInv_eq_smul_angFourier (f : ℝ → ℂ) (ω : ℝ) :
    MeasureTheory.bochnerFourierInv f ω =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * angFourier f ω := by
  rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourier_eq_smul_angFourier,
    neg_neg]

/-- Relation between `angFourier` and Mathlib's `𝓕⁻`: `angFourier f ω = 𝓕⁻ f (ω / (2 * π))`. -/
theorem angFourier_eq_fourierInv (f : ℝ → ℂ) (ω : ℝ) :
    angFourier f ω = 𝓕⁻ f (ω / (2 * Real.pi)) := by
  rw [angFourier_apply, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun μ ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]

/-- Continuity of `angFourier f` for any `Integrable` function `f : ℝ → ℂ`. -/
theorem continuous_angFourier {f : ℝ → ℂ} (hf : Integrable f) : Continuous (angFourier f) := by
  rw [show angFourier f = fun ω : ℝ ↦ 𝓕⁻ f (ω / (2 * Real.pi)) from
    funext (angFourier_eq_fourierInv f)]
  exact hf.continuous_fourierInv.comp (continuous_id.div_const _)

/-- Even functions have even `angFourier`. -/
theorem angFourier_neg_of_even {f : ℝ → ℂ} (heven : ∀ μ : ℝ, f (-μ) = f μ) (ω : ℝ) :
    angFourier f (-ω) = angFourier f ω := by
  rw [angFourier_apply, angFourier_apply,
    ← integral_neg_eq_self (fun μ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * f μ)]
  exact integral_congr_ae (.of_forall fun μ ↦ by
    dsimp only; rw [heven μ]; congr 2; push_cast; ring)

/-- Angular-frequency Fourier transform of `complexCauchyKernel γ` for `0 < γ.re`. -/
theorem angFourier_complexCauchyKernel {γ : ℂ} (hγ : 0 < γ.re) (ω : ℝ) :
    angFourier (complexCauchyKernel γ) ω = complexExpNegMulAbs γ ω :=
  integral_exp_mul_I_mul_complexCauchyKernel hγ ω

/-- Convolution with `complexCauchyKernel γ` (`0 < γ.re`) expressed in `angFourier`. -/
theorem angFourier_convolution_complexCauchyKernel {f : ℝ → ℂ} (hf : Integrable f)
    {γ : ℂ} (hγ : 0 < γ.re) (ω : ℝ) :
    angFourier (fun μ : ℝ ↦ ∫ ν : ℝ, complexCauchyKernel γ (μ - ν) * f ν) ω =
      complexExpNegMulAbs γ ω * angFourier f ω := by
  simpa only [angFourier_apply] using convolution_complexCauchyKernel_fourier hf hγ ω

private lemma rpow_neg_half_sq :
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
    show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv,
    one_div]
  push_cast; rfl

/-- **Parseval pairing on `ℝ` in angular-frequency form**: for `f, g ∈ L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`,
`∫ μ, f μ * g μ = (1 / (2 * π)) * ∫ ω, angFourier f ω * angFourier g (-ω)`. -/
theorem integral_mul_eq_angFourier {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    ∫ μ : ℝ, f μ * g μ =
      (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, angFourier f ω * angFourier g (-ω) := by
  let fStar : ℝ → ℂ := fun μ ↦ star (f μ)
  have hfStar_int : Integrable fStar := Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hfStar_two : MemLp fStar 2 volume :=
    (memLp_two_iff_integrable_sq_norm hfStar_int.aestronglyMeasurable).mpr <|
      ((memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂).congr
        (.of_forall fun μ ↦ by dsimp only [fStar]; rw [norm_star])
  have hinner := hfStar_int.integral_inner_bochnerFourier_eq hfStar_two hg hg₂
  have hL :
      (∫ ω : ℝ, ⟪MeasureTheory.bochnerFourier fStar ω, MeasureTheory.bochnerFourier g ω⟫_ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, angFourier f ω * angFourier g (-ω) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hbf_fStar : MeasureTheory.bochnerFourier fStar ω =
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * star (angFourier f ω) := by
      rw [bochnerFourier_eq_smul_angFourier, angFourier_apply, angFourier_apply]
      congr 1
      rw [Complex.star_def, ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
      exact integral_congr_ae (.of_forall fun μ ↦ by
        dsimp only [fStar, Complex.conjCLE_apply]
        rw [Complex.star_def, map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]; congr 2; push_cast; ring)
    dsimp only
    rw [hbf_fStar, bochnerFourier_eq_smul_angFourier, RCLike.inner_apply, Complex.star_def,
      map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
      show (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * angFourier g (-ω) *
          ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * angFourier f ω) =
        ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) * (angFourier f ω * angFourier g (-ω))
        by ring, rpow_neg_half_sq]
  have hR : (∫ μ : ℝ, ⟪fStar μ, g μ⟫_ℂ) = ∫ μ : ℝ, f μ * g μ :=
    integral_congr_ae (.of_forall fun μ ↦ by
      dsimp only [fStar]; rw [RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm])
  rw [← hR, ← hinner, hL]

/-- Parseval pairing when `angFourier f` is even. -/
theorem integral_mul_eq_angFourier_of_even_angFourier {f g : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hg : Integrable g) (hg₂ : MemLp g 2 volume)
    (heven : ∀ ω : ℝ, angFourier f (-ω) = angFourier f ω) :
    ∫ μ : ℝ, f μ * g μ = (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, angFourier f ω * angFourier g ω := by
  rw [integral_mul_eq_angFourier hf hf₂ hg hg₂]; congr 1
  rw [← integral_neg_eq_self (fun ω : ℝ ↦ angFourier f ω * angFourier g (-ω))]
  exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [neg_neg, heven ω])

/-- Parseval pairing when `f` is even. -/
theorem integral_mul_eq_angFourier_of_even {f g : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hg : Integrable g) (hg₂ : MemLp g 2 volume)
    (heven : ∀ μ : ℝ, f (-μ) = f μ) :
    ∫ μ : ℝ, f μ * g μ = (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, angFourier f ω * angFourier g ω :=
  integral_mul_eq_angFourier_of_even_angFourier hf hf₂ hg hg₂ (angFourier_neg_of_even heven)

/-- Parseval pairing against `complexCauchyKernel γ` (`0 < γ.re`). -/
theorem integral_mul_complexCauchyKernel_eq {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) {γ : ℂ} (hγ : 0 < γ.re) :
    ∫ μ : ℝ, f μ * complexCauchyKernel γ μ =
      (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, angFourier f ω * complexExpNegMulAbs γ ω := by
  rw [integral_mul_eq_angFourier hf hf₂ (integrable_complexCauchyKernel hγ)
    (memLp_two_complexCauchyKernel hγ)]
  congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [angFourier_complexCauchyKernel hγ (-ω), complexExpNegMulAbs_neg])

/-- **Bochner–Plancherel Fourier inversion in angular-frequency form**: for `f, g ∈ L¹ ∩ L²`,
if `f μ = (1 / (2 * π)) * ∫ ω, exp (-I * ω * μ) * g ω` everywhere, then
`angFourier f =ᵐ[volume] g`. -/
theorem angFourier_eq_ae_of_eq_inv {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume)
    (hfg : ∀ μ : ℝ, f μ =
      (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (μ : ℂ)) * g ω) :
    angFourier f =ᵐ[volume] g := by
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
  have hf_eq : (fun μ : ℝ ↦ (c : ℂ) * MeasureTheory.bochnerFourier g μ) = f := by
    ext μ
    rw [bochnerFourier_eq_smul_angFourier, ← mul_assoc, rpow_neg_half_sq, hfg μ, angFourier_apply]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; congr 2; push_cast; ring)
  have hLp_eq : hf₂.toLp f = (c : ℂ) • MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ (hg₂.toLp g) :=
    MeasureTheory.Lp.ext_iff.mpr <| by
      filter_upwards [hf₂.coeFn_toLp, MeasureTheory.Lp.coeFn_smul (c : ℂ)
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ (hg₂.toLp g)),
        hg.coeFn_bochnerPlancherelEquiv_toLp hg₂] with μ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; exact (congrFun hf_eq μ).symm
  have hsymm := congrArg (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm hLp_eq
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply] at hsymm
  filter_upwards [hf.coeFn_bochnerPlancherelEquiv_symm_toLp hf₂,
    MeasureTheory.Lp.coeFn_smul (c : ℂ) (hg₂.toLp g), hg₂.coeFn_toLp,
    MeasureTheory.Lp.ext_iff.mp hsymm] with ω hL hR hg' heq
  rw [hL, bochnerFourierInv_eq_smul_angFourier, hR, Pi.smul_apply, smul_eq_mul, hg'] at heq
  exact mul_left_cancel₀ hc_ne heq

/-- Pointwise Fourier inversion for continuous `g ∈ L¹` with integrable inverse integral. -/
theorem angFourier_eq_of_continuous_of_eq_inv {f g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg : Integrable g) (hf : Integrable f)
    (hfg : ∀ μ : ℝ, f μ =
      (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (μ : ℂ)) * g ω)
    (ω : ℝ) : angFourier f ω = g ω := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hFg_eq (ξ : ℝ) : 𝓕 g ξ = (2 * Real.pi : ℂ) * f (2 * Real.pi * ξ) := by
    rw [Real.fourier_eq', hfg (2 * Real.pi * ξ), ← mul_assoc, mul_one_div_cancel hpiC, one_mul]
    exact integral_congr_ae (.of_forall fun u ↦ by
      dsimp only; rw [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      congr 2; push_cast; ring)
  have hFg_int : Integrable (𝓕 g) :=
    ((hf.comp_mul_left' h2pi).const_mul (2 * Real.pi : ℂ)).congr
      (.of_forall fun ξ ↦ (hFg_eq ξ).symm)
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg hFg_int) ω
  rw [Real.fourierInv_eq'] at hinv
  let H : ℝ → ℂ := fun μ ↦ Complex.exp (Complex.I * (ω : ℂ) * (μ : ℂ)) * f μ
  have hrew : (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪ξ, ω⟫_ℝ) * Complex.I)) • 𝓕 g ξ) =
      (2 * Real.pi : ℂ) * ∫ ξ : ℝ, H (2 * Real.pi * ξ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only [H]
      rw [smul_eq_mul, hFg_eq ξ, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        show ((2 * Real.pi * (ω * ξ) : ℝ) : ℂ) * Complex.I =
          Complex.I * (ω : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) by push_cast; ring]; ring)
  rw [hrew, Measure.integral_comp_mul_left H (2 * Real.pi),
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul, ← mul_assoc,
    show (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 by
      push_cast; exact mul_inv_cancel₀ hpiC, one_mul] at hinv
  simpa only [angFourier_apply, H] using hinv

end Parseval

end Fourier

namespace Complex

/-- Complex conjugation symmetry of the digamma function for all `z : ℂ`. -/
theorem digamma_conj (z : ℂ) : digamma (star z) = star (digamma z) := by
  by_cases hz : ∀ m : ℕ, z ≠ -(m : ℂ)
  · have hz' : ∀ m : ℕ, star z ≠ -(m : ℂ) := fun m hm ↦ hz m (by simpa using congr_arg star hm)
    rw [digamma_eq_gaussSeries hz, digamma_eq_gaussSeries hz', Complex.star_def, map_add, map_neg,
      Complex.conj_ofReal, ← Complex.star_def]
    congr 1
    exact ((summable_gaussSeries z).hasSum.map Complex.conjCLE
      Complex.conjCLE.continuous).congr_fun (fun n ↦ by
        dsimp only [Function.comp_apply, Complex.conjCLE_apply]
        rw [Complex.star_def, map_sub, map_div₀, map_div₀, map_one, map_add, map_add,
          Complex.conj_natCast, map_one, ← Complex.star_def]) |>.tsum_eq
  · push Not at hz; obtain ⟨m, rfl⟩ := hz
    rw [show star (-(m : ℂ)) = -(m : ℂ) by simp,
      show digamma (-(m : ℂ)) = 0 by rw [digamma_def, logDeriv_apply, Gamma_neg_nat_eq_zero,
        div_zero], star_zero]

/-- **Digamma boundary reflection identity**: for `ζ ∉ ℤ`,
`(ψ(1 - ζ/2) - ψ(ζ/2)) + (ψ((1 + ζ)/2) - ψ((1 - ζ)/2)) = 2π / sin(π ζ)`. -/
theorem digamma_boundary_reflection {ζ : ℂ} (hζ : ∀ k : ℤ, ζ ≠ k) :
    (digamma (1 - ζ / 2) - digamma (ζ / 2)) +
        (digamma ((1 + ζ) / 2) - digamma ((1 - ζ) / 2)) =
      2 * Real.pi / sin (Real.pi * ζ) := by
  have hr1 := digamma_one_sub (s := ζ / 2) fun k hk ↦
    hζ (2 * k) (by push_cast; linear_combination 2 * hk)
  have hr2 := digamma_one_sub (s := (1 - ζ) / 2) fun k hk ↦
    hζ (1 - 2 * k) (by push_cast; linear_combination -2 * hk)
  rw [show 1 - (1 - ζ) / 2 = (1 + ζ) / 2 by ring] at hr2
  have hsin_ne : sin (Real.pi * ζ) ≠ 0 := fun h ↦ by
    rw [Complex.sin_eq_zero_iff] at h; obtain ⟨k, hk⟩ := h
    exact hζ k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (hk.trans (mul_comm _ _)))
  have hsin_dbl : sin (Real.pi * ζ) = 2 * sin (Real.pi * ζ / 2) * cos (Real.pi * ζ / 2) := by
    conv_lhs => rw [show Real.pi * ζ = 2 * (Real.pi * ζ / 2) by ring, sin_two_mul]
  have hs_ne : sin (Real.pi * ζ / 2) ≠ 0 := fun hs ↦
    hsin_ne (by rw [hsin_dbl, hs, mul_zero, zero_mul])
  have hc_ne : cos (Real.pi * ζ / 2) ≠ 0 := fun hc ↦
    hsin_ne (by rw [hsin_dbl, hc, mul_zero])
  have hcot2 : cot (Real.pi * ((1 - ζ) / 2)) = sin (Real.pi * ζ / 2) / cos (Real.pi * ζ / 2) := by
    rw [show Real.pi * ((1 - ζ) / 2) = Real.pi / 2 - Real.pi * ζ / 2 by ring,
      cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub]
  rw [sub_eq_of_eq_add' hr1, sub_eq_of_eq_add' hr2, cot_eq_cos_div_sin, hcot2, hsin_dbl,
    ← mul_div_assoc (Real.pi : ℂ) ζ 2]
  field_simp [hs_ne, hc_ne]; exact cos_sq_add_sin_sq (Real.pi * ζ / 2)

private lemma one_add_exp_neg_ofReal_ne_zero (ω : ℝ) : 1 + exp (-(ω : ℂ)) ≠ 0 := by
  have hre : 1 + Real.exp (-ω) ≠ 0 := by positivity
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr hre

private lemma exp_neg_mul_inv_one_add_exp_eq (z : ℂ) (ω : ℝ) :
    exp (-z * (ω : ℂ)) / (1 + exp (-(ω : ℂ))) =
      (1 / 2 : ℂ) * (exp (-(z - 1 / 2) * (ω : ℂ)) *
        (cosh ((0 : ℂ) * (ω : ℂ)) / cosh ((1 / 2 : ℂ) * (ω : ℂ)))) := by
  have h1e : 1 + exp (-(ω : ℂ)) ≠ 0 := one_add_exp_neg_ofReal_ne_zero ω
  have hcosh : cosh ((1 / 2 : ℂ) * (ω : ℂ)) = exp ((ω : ℂ) / 2) * (1 + exp (-(ω : ℂ))) / 2 := by
    rw [cosh, mul_add, mul_one, ← exp_add, show (1 / 2 : ℂ) * (ω : ℂ) = (ω : ℂ) / 2 by ring,
      show -((ω : ℂ) / 2) = (ω : ℂ) / 2 + -(ω : ℂ) by ring]
  have hne : exp ((ω : ℂ) / 2) ≠ 0 := exp_ne_zero _
  rw [zero_mul, cosh_zero, hcosh]; field_simp [h1e, hne]; rw [← exp_add]; congr 1; ring

/-- Integrability of `ω ↦ exp (-z * ω) / (1 + exp (-ω))` on `(0, ∞)` for `0 < z.re`. -/
theorem integrableOn_exp_neg_mul_inv_one_add_exp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun ω : ℝ ↦ exp (-z * (ω : ℂ)) / (1 + exp (-(ω : ℂ)))) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_exp_neg_mul_cosh_div_cosh (α := z - 1 / 2) (b := 1 / 2) (β := 0)
      (by norm_num) (by simpa using hz) (by simpa using hz)).const_mul (1 / 2 : ℂ))
    (fun ω _ ↦ (exp_neg_mul_inv_one_add_exp_eq z ω).symm) measurableSet_Ioi

/-- **Laplace–digamma integral**: for `0 < z.re`,
`∫ ω in Ioi 0, exp (-z * ω) / (1 + exp (-ω)) = (1/2) * (digamma ((z+1)/2) - digamma (z/2))`.
-/
theorem integral_exp_neg_mul_inv_one_add_exp {z : ℂ} (hz : 0 < z.re) :
    ∫ ω in Ioi (0 : ℝ), exp (-z * (ω : ℂ)) / (1 + exp (-(ω : ℂ))) =
      (1 / 2 : ℂ) * (digamma ((z + 1) / 2) - digamma (z / 2)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ exp_neg_mul_inv_one_add_exp_eq z ω,
    integral_const_mul, integral_exp_neg_mul_cosh_div_cosh (α := z - 1 / 2) (b := 1 / 2) (β := 0)
      (by norm_num) (by simpa using hz) (by simpa using hz),
    show 3 / 4 + (z - 1 / 2 + (0 : ℂ)) / (4 * (1 / 2)) = (z + 1) / 2 by ring,
    show 1 / 4 + (z - 1 / 2 - (0 : ℂ)) / (4 * (1 / 2)) = z / 2 by ring,
    show 3 / 4 + (z - 1 / 2 - (0 : ℂ)) / (4 * (1 / 2)) = (z + 1) / 2 by ring,
    show 1 / 4 + (z - 1 / 2 + (0 : ℂ)) / (4 * (1 / 2)) = z / 2 by ring]
  ring

private lemma cos_div_cosh_half_eq (θ ω : ℝ) :
    (Real.cos (θ * ω) : ℂ) / cosh ((ω / 2 : ℝ) : ℂ) =
      exp (-((1 / 2 : ℂ) - Complex.I * (θ : ℂ)) * (ω : ℂ)) / (1 + exp (-(ω : ℂ))) +
        exp (-((1 / 2 : ℂ) + Complex.I * (θ : ℂ)) * (ω : ℂ)) / (1 + exp (-(ω : ℂ))) := by
  have hcos : (Real.cos (θ * ω) : ℂ) =
      (exp (Complex.I * (θ : ℂ) * (ω : ℂ)) + exp (-Complex.I * (θ : ℂ) * (ω : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos,
      show ((θ * ω : ℝ) : ℂ) * Complex.I = Complex.I * (θ : ℂ) * (ω : ℂ) by push_cast; ring,
      show -((θ * ω : ℝ) : ℂ) * Complex.I = -Complex.I * (θ : ℂ) * (ω : ℂ) by push_cast; ring]
  have hcosh : cosh ((ω / 2 : ℝ) : ℂ) = exp ((ω : ℂ) / 2) * (1 + exp (-(ω : ℂ))) / 2 := by
    rw [cosh, Complex.ofReal_div, Complex.ofReal_ofNat, mul_add, mul_one, ← exp_add,
      show -((ω : ℂ) / 2) = (ω : ℂ) / 2 + -(ω : ℂ) by ring]
  have hne : exp ((ω : ℂ) / 2) ≠ 0 := exp_ne_zero _
  have hexp : exp (Complex.I * (θ : ℂ) * (ω : ℂ)) + exp (-Complex.I * (θ : ℂ) * (ω : ℂ)) =
      (exp (-((1 / 2 : ℂ) - Complex.I * (θ : ℂ)) * (ω : ℂ)) +
        exp (-((1 / 2 : ℂ) + Complex.I * (θ : ℂ)) * (ω : ℂ))) * exp ((ω : ℂ) / 2) := by
    rw [add_mul, ← exp_add, ← exp_add]; congr 1 <;> (congr 1; ring)
  rw [hcos, hcosh, div_div_div_cancel_right₀ two_ne_zero, hexp,
    mul_comm (exp ((ω : ℂ) / 2)) (1 + exp (-(ω : ℂ))), mul_div_mul_right _ _ hne, add_div]

/-- Integrability of `ω ↦ (Real.cos (θ * ω) : ℂ) / Complex.cosh (ω / 2)` on `(0, ∞)`. -/
theorem integrableOn_cos_div_cosh_half (θ : ℝ) :
    IntegrableOn (fun ω : ℝ ↦ (Real.cos (θ * ω) : ℂ) / cosh ((ω / 2 : ℝ) : ℂ)) (Ioi 0) :=
  ((integrableOn_exp_neg_mul_inv_one_add_exp (z := (1 / 2 : ℂ) - Complex.I * θ) (by norm_num)).add
      (integrableOn_exp_neg_mul_inv_one_add_exp (z := (1 / 2 : ℂ) + Complex.I * θ)
        (by norm_num)) :
      IntegrableOn (fun ω : ℝ ↦
        exp (-((1 / 2 : ℂ) - Complex.I * (θ : ℂ)) * (ω : ℂ)) / (1 + exp (-(ω : ℂ))) +
          exp (-((1 / 2 : ℂ) + Complex.I * (θ : ℂ)) * (ω : ℂ)) / (1 + exp (-(ω : ℂ))))
        (Ioi 0)).congr_fun (fun ω _ ↦ (cos_div_cosh_half_eq θ ω).symm) measurableSet_Ioi

/-- **Hyperbolic secant cosine Fourier integral (complex-valued)**:
`∫ ω in Ioi 0, (Real.cos (θ * ω) : ℂ) / Complex.cosh (ω / 2) = Real.pi / Real.cosh (Real.pi * θ)`.
-/
theorem integral_cos_div_cosh_half (θ : ℝ) :
    ∫ ω in Ioi (0 : ℝ), (Real.cos (θ * ω) : ℂ) / cosh ((ω / 2 : ℝ) : ℂ) =
      (Real.pi / Real.cosh (Real.pi * θ) : ℂ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ cos_div_cosh_half_eq θ ω,
    integral_add (integrableOn_exp_neg_mul_inv_one_add_exp (by norm_num))
      (integrableOn_exp_neg_mul_inv_one_add_exp (by norm_num)),
    integral_exp_neg_mul_inv_one_add_exp (by norm_num),
    integral_exp_neg_mul_inv_one_add_exp (by norm_num)]
  let ζ : ℂ := (1 / 2 : ℂ) + Complex.I * (θ : ℂ)
  have hζ : ∀ k : ℤ, ζ ≠ (k : ℂ) := fun k hk ↦ by
    have hre := congr_arg Complex.re hk
    simp only [ζ, one_div, add_re, inv_re, re_ofNat, normSq_ofNat, mul_re, I_re, ofReal_re,
      zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero, intCast_re] at hre
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hsin : sin (Real.pi * ζ) = (Real.cosh (Real.pi * θ) : ℂ) := by
    rw [show Real.pi * ζ = Real.pi / 2 + ((Real.pi * θ : ℝ) : ℂ) * Complex.I by
        dsimp [ζ]; push_cast; ring,
      sin_add, sin_pi_div_two, cos_pi_div_two, one_mul, zero_mul, add_zero, cos_mul_I,
      Complex.ofReal_cosh]
  have hhalf : ((1 / 2 : ℂ) + Complex.I * (θ : ℂ)) / 2 = ζ / 2 := rfl
  rw [show ((1 / 2 : ℂ) - Complex.I * (θ : ℂ) + 1) / 2 = 1 - ζ / 2 by dsimp [ζ]; ring,
    show ((1 / 2 : ℂ) - Complex.I * (θ : ℂ)) / 2 = (1 - ζ) / 2 by dsimp [ζ]; ring,
    show ((1 / 2 : ℂ) + Complex.I * (θ : ℂ) + 1) / 2 = (1 + ζ) / 2 by dsimp [ζ]; ring, hhalf]
  calc (1 / 2 : ℂ) * (digamma (1 - ζ / 2) - digamma ((1 - ζ) / 2)) +
        (1 / 2 : ℂ) * (digamma ((1 + ζ) / 2) - digamma (ζ / 2))
      = (1 / 2 : ℂ) * ((digamma (1 - ζ / 2) - digamma (ζ / 2)) +
          (digamma ((1 + ζ) / 2) - digamma ((1 - ζ) / 2))) := by ring
    _ = (1 / 2 : ℂ) * (2 * Real.pi / sin (Real.pi * ζ)) := by rw [digamma_boundary_reflection hζ]
    _ = (Real.pi / Real.cosh (Real.pi * θ) : ℂ) := by rw [hsin]; ring

end Complex

namespace Real

private lemma integral_exp_neg_real_inv_one_add_exp {a : ℝ} (ha : 0 < a) :
    ∫ ω in Ioi (0 : ℝ), exp (-(a * ω)) / (1 + exp (-ω)) =
      ((1 / 2 : ℂ) *
        (Complex.digamma (((a : ℂ) + 1) / 2) - Complex.digamma ((a : ℂ) / 2))).re := by
  have hval := congr_arg Complex.re
    (Complex.integral_exp_neg_mul_inv_one_add_exp (z := (a : ℂ)) (by simpa using ha))
  have hcomm := Complex.reCLM.integral_comp_comm
    (Complex.integrableOn_exp_neg_mul_inv_one_add_exp (z := (a : ℂ)) (by simpa using ha))
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm] at hval; rw [← hval]
  exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by
    rw [show -(a : ℂ) * (ω : ℂ) = (-(a * ω) : ℝ) by push_cast; ring,
      show -(ω : ℂ) = ((-ω : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Complex.ofReal_re]

/-- Evaluation of `∫ ω in Ioi 0, exp (-ω) / (1 + exp (-ω)) = log 2`. -/
theorem integral_exp_neg_inv_one_add_exp :
    ∫ ω in Ioi (0 : ℝ), exp (-ω) / (1 + exp (-ω)) = log 2 := by
  have h := integral_exp_neg_real_inv_one_add_exp one_pos
  simp only [one_mul, Complex.ofReal_one] at h
  have hlog : Complex.log (2 : ℂ) = (log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
  rw [h, show ((1 : ℂ) + 1) / 2 = 1 by norm_num, Complex.digamma_one, Complex.digamma_one_half,
    hlog, show (1 / 2 : ℂ) * (-↑eulerMascheroniConstant -
      (-2 * (log 2 : ℂ) - ↑eulerMascheroniConstant)) = (log 2 : ℂ) by ring, Complex.ofReal_re]

/-- Evaluation of `∫ ω in Ioi 0, exp (-ω / 2) / (1 + exp (-ω)) = π / 2`. -/
theorem integral_exp_neg_half_inv_one_add_exp :
    ∫ ω in Ioi (0 : ℝ), exp (-ω / 2) / (1 + exp (-ω)) = π / 2 := by
  have h := integral_exp_neg_real_inv_one_add_exp (by norm_num : (0 : ℝ) < 1 / 2)
  rw [setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by
    rw [show -((1 / 2 : ℝ) * ω) = -ω / 2 by ring]] at h
  have h14 : ∀ n : ℤ, (1 / 4 : ℂ) ≠ (n : ℂ) := fun n hn ↦ by
    have h4z : (1 : ℤ) = 4 * n := by
      exact_mod_cast (by linear_combination 4 * hn : (1 : ℂ) = 4 * n)
    omega
  have href := Complex.digamma_one_sub h14
  rw [show (1 - (1 / 4 : ℂ)) = ((1 / 2 : ℂ) + 1) / 2 by norm_num] at href
  have hcot : Complex.cot (Real.pi * (1 / 4 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  have hdiff : Complex.digamma (((1 / 2 : ℂ) + 1) / 2) - Complex.digamma ((1 / 2 : ℂ) / 2) =
      (π : ℂ) := by
    rw [show (1 / 2 : ℂ) / 2 = (1 / 4 : ℂ) by norm_num, sub_eq_of_eq_add' href, hcot, mul_one]
  rw [h]; push_cast; rw [hdiff, show (1 / 2 : ℂ) * (π : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- Integrability of `ω ↦ Real.cos (θ * ω) / Real.cosh (ω / 2)` on `(0, ∞)`. -/
theorem integrableOn_cos_div_cosh_half (θ : ℝ) :
    IntegrableOn (fun ω : ℝ ↦ cos (θ * ω) / cosh (ω / 2)) (Ioi 0) :=
  (Complex.reCLM.integrable_comp (Complex.integrableOn_cos_div_cosh_half θ)).congr <|
    Eventually.of_forall fun ω ↦ by
      simp only [Complex.reCLM_apply]
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_div, Complex.ofReal_re]

/-- **Hyperbolic secant cosine Fourier integral (real-valued)**:
`∫ ω in Ioi 0, Real.cos (θ * ω) / Real.cosh (ω / 2) = Real.pi / Real.cosh (Real.pi * θ)`. -/
theorem integral_cos_div_cosh_half (θ : ℝ) :
    ∫ ω in Ioi (0 : ℝ), cos (θ * ω) / cosh (ω / 2) = π / cosh (π * θ) := by
  have hval := congr_arg Complex.re (Complex.integral_cos_div_cosh_half θ)
  have hcomm := Complex.reCLM.integral_comp_comm (Complex.integrableOn_cos_div_cosh_half θ)
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm, ← Complex.ofReal_div, Complex.ofReal_re] at hval; rw [← hval]
  exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_div, Complex.ofReal_re]

end Real

end

end
