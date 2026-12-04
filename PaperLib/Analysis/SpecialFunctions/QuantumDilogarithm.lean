module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecantFourier

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Faddeev Non-Compact Quantum Dilogarithm and Double Quantum Dilogarithm

Develops the non-compact quantum dilogarithm $\varphi_\theta(z)$ and double quantum
dilogarithm $\varphi_{2,\theta}(z)$ for $\theta \in (0, \pi/2)$, with $b = e^{i\theta}$,
$q = e^{\pi i b^2}$, $q^* = e^{-\pi i b^{-2}}$, $\eta = \cos\theta$, $\sigma = \sin\theta$,
and $c_b = \frac{1}{12}(b^2 + b^{-2})$.

## Main declarations

* `PaperLib.Complex.modularBase`, `PaperLib.Complex.modularEta`, `PaperLib.Complex.modularSigma`,
  `PaperLib.Complex.modularCentralCharge`, `PaperLib.Complex.modularBase_mul_inv`,
  `PaperLib.Complex.inv_mul_modularBase`, `PaperLib.Complex.norm_modularBase`,
  `PaperLib.Complex.star_modularBase`, `PaperLib.Complex.modularBase_eq_add_mul_I`,
  `PaperLib.Complex.modularBase_inv_eq_sub_mul_I`, `PaperLib.Complex.modularEta_pos`,
  `PaperLib.Complex.modularSigma_pos`, `PaperLib.Complex.ofReal_modularCentralCharge`:
  unit-circle modular parameters and basic identities.
* `PaperLib.Complex.quantumDilogContourShift`, `PaperLib.Complex.logQuantumDilogIntegrand`,
  `PaperLib.Complex.logDoubleQuantumDilogIntegrand`, `PaperLib.Complex.logQuantumDilog`,
  `PaperLib.Complex.logDoubleQuantumDilog`: contour shift, integrands, and dilogarithms.
* `PaperLib.Complex.logQuantumDilog_eq_integral`, `PaperLib.Complex.analyticOnNhd_logQuantumDilog`,
  `PaperLib.Complex.logDoubleQuantumDilog_eq_integral`,
  `PaperLib.Complex.differentiableOn_logQuantumDilog`,
  `PaperLib.Complex.differentiableOn_logDoubleQuantumDilog`,
  `PaperLib.Complex.analyticOnNhd_logDoubleQuantumDilog`,
  `PaperLib.Complex.tendsto_logQuantumDilog_atBot`: strip analyticity, contour shift, and decay.
* `PaperLib.Complex.logQuantumDilog_add_neg`, `PaperLib.Complex.logQuantumDilog_zero`,
  `PaperLib.Complex.logDoubleQuantumDilog_shift_add`,
  `PaperLib.Complex.integral_sechFourierKernel_mul_logQuantumDilog`,
  `PaperLib.Complex.logDoubleQuantumDilog_add_neg`, `PaperLib.Complex.logDoubleQuantumDilog_zero`,
  `PaperLib.Complex.tendsto_integral_sechFourierKernel_mul_logQuantumDilog_shift`,
  `PaperLib.Complex.star_logQuantumDilog_star`, `PaperLib.Complex.logQuantumDilog_ofReal_re`,
  `PaperLib.Complex.logQuantumDilog_sub_add_shift_b`,
  `PaperLib.Complex.logQuantumDilog_sub_add_shift_b_inv`:
  reflection, sum, secant convolution, Schwarz reflection, and shift identities.
-/

public section

open Filter MeasureTheory Set Complex
open scoped Real ComplexConjugate Topology Interval

namespace PaperLib.Complex

/-- Unit-circle modular base `b(θ) = exp (θ * I)`. -/
@[expose] noncomputable def modularBase (θ : ℝ) : ℂ := cexp ((θ : ℂ) * I)

/-- Real projection `η(θ) = cos θ`. -/
@[expose] noncomputable def modularEta (θ : ℝ) : ℝ := Real.cos θ

/-- Imaginary projection `σ(θ) = sin θ`. -/
@[expose] noncomputable def modularSigma (θ : ℝ) : ℝ := Real.sin θ

/-- Modular central charge `c_b(θ) = (η(θ)^2 - σ(θ)^2) / 6`. -/
@[expose] noncomputable def modularCentralCharge (θ : ℝ) : ℝ :=
  (modularEta θ ^ 2 - modularSigma θ ^ 2) / 6

/-- Right inverse identity `modularBase θ * (modularBase θ)⁻¹ = 1`. -/
theorem modularBase_mul_inv (θ : ℝ) : modularBase θ * (modularBase θ)⁻¹ = 1 :=
  mul_inv_cancel₀ (exp_ne_zero _)

/-- Left inverse identity `(modularBase θ)⁻¹ * modularBase θ = 1`. -/
theorem inv_mul_modularBase (θ : ℝ) : (modularBase θ)⁻¹ * modularBase θ = 1 :=
  inv_mul_cancel₀ (exp_ne_zero _)

/-- Unit-circle norm `‖modularBase θ‖ = 1`. -/
@[simp] theorem norm_modularBase (θ : ℝ) : ‖modularBase θ‖ = 1 := norm_exp_ofReal_mul_I θ

/-- Conjugation of `modularBase θ` equals its inverse. -/
theorem star_modularBase (θ : ℝ) : star (modularBase θ) = (modularBase θ)⁻¹ := by
  rw [star_def, modularBase, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

/-- Decomposition `modularBase θ = modularEta θ + modularSigma θ * I`. -/
theorem modularBase_eq_add_mul_I (θ : ℝ) :
    modularBase θ = modularEta θ + modularSigma θ * I := by
  simp [modularBase, modularEta, modularSigma, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- Decomposition `(modularBase θ)⁻¹ = modularEta θ - modularSigma θ * I`. -/
theorem modularBase_inv_eq_sub_mul_I (θ : ℝ) :
    (modularBase θ)⁻¹ = modularEta θ - modularSigma θ * I := by
  rw [← star_modularBase, modularBase_eq_add_mul_I, star_def]; simp [sub_eq_add_neg]

/-- Positivity of `modularEta θ` for `0 < θ < π / 2`. -/
theorem modularEta_pos {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) : 0 < modularEta θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩

/-- Positivity of `modularSigma θ` for `0 < θ < π / 2`. -/
theorem modularSigma_pos {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) : 0 < modularSigma θ :=
  Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith)

/-- Complex identity
`(modularCentralCharge θ : ℂ) = (modularBase θ ^ 2 + (modularBase θ)⁻¹ ^ 2) / 12`. -/
theorem ofReal_modularCentralCharge (θ : ℝ) :
    (modularCentralCharge θ : ℂ) = (modularBase θ ^ 2 + (modularBase θ)⁻¹ ^ 2) / 12 := by
  rw [modularCentralCharge, modularBase_inv_eq_sub_mul_I, modularBase_eq_add_mul_I]
  push_cast; ring_nf; rw [I_sq]; ring

private lemma modularEta_def (θ : ℝ) : modularEta θ = (modularBase θ).re := by
  simp [modularEta, modularBase, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-! ### Contour Shift, Integrands, and Strip Analyticity -/

/-- Default horizontal contour offset $\delta(\theta) = \frac{1}{2}\min(\pi\eta, \pi/(4\eta))$. -/
noncomputable def quantumDilogContourShift (θ : ℝ) : ℝ :=
  min (Real.pi * modularEta θ) (Real.pi / (4 * modularEta θ)) / 2

/-- Definitional unfolding of `PaperLib.Complex.quantumDilogContourShift`. -/
theorem quantumDilogContourShift_def (θ : ℝ) : quantumDilogContourShift θ =
    min (Real.pi * modularEta θ) (Real.pi / (4 * modularEta θ)) / 2 := by
  rw [quantumDilogContourShift]

/-- Strict positivity of `PaperLib.Complex.quantumDilogContourShift θ` for `0 < θ < π / 2`. -/
theorem quantumDilogContourShift_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    0 < quantumDilogContourShift θ := by
  have hη := modularEta_pos hθ₀ hθ₁; rw [quantumDilogContourShift_def]
  exact div_pos (lt_min (mul_pos Real.pi_pos hη) (div_pos Real.pi_pos (by positivity))) two_pos

/-- Upper bound `quantumDilogContourShift θ < π * modularEta θ` for `0 < θ < π / 2`. -/
theorem quantumDilogContourShift_lt_pi_mul_eta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    quantumDilogContourShift θ < π * modularEta θ := by
  have hη := modularEta_pos hθ₀ hθ₁; rw [quantumDilogContourShift_def]
  linarith [min_le_left (π * modularEta θ) (π / (4 * modularEta θ)), mul_pos Real.pi_pos hη]

/-- Upper bound `quantumDilogContourShift θ < π / (4 * modularEta θ)` for `0 < θ < π / 2`. -/
theorem quantumDilogContourShift_lt_pi_div_four_eta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    quantumDilogContourShift θ < π / (4 * modularEta θ) := by
  have hη := modularEta_pos hθ₀ hθ₁; rw [quantumDilogContourShift_def]
  linarith [min_le_right (π * modularEta θ) (π / (4 * modularEta θ)),
    div_pos Real.pi_pos (show 0 < 4 * modularEta θ by positivity)]

/-- Integrand of the logarithmic quantum dilogarithm `logQuantumDilog`. -/
noncomputable def logQuantumDilogIntegrand (θ : ℝ) (z y : ℂ) : ℂ :=
  cexp (-2 * I * z * y) / (4 * sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y)

/-- Definitional unfolding of `PaperLib.Complex.logQuantumDilogIntegrand`. -/
theorem logQuantumDilogIntegrand_def (θ : ℝ) (z y : ℂ) :
    logQuantumDilogIntegrand θ z y = cexp (-2 * I * z * y) /
      (4 * sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y) := by
  rw [logQuantumDilogIntegrand]

/-- Evaluation of `PaperLib.Complex.logQuantumDilogIntegrand` at `z = 0`. -/
@[simp, grind =]
theorem logQuantumDilogIntegrand_zero (θ : ℝ) (y : ℂ) :
    logQuantumDilogIntegrand θ 0 y =
      (4 * sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y)⁻¹ := by
  simp [logQuantumDilogIntegrand_def]

/-- Integrand of the logarithmic double quantum dilogarithm `logDoubleQuantumDilog`. -/
noncomputable def logDoubleQuantumDilogIntegrand (θ : ℝ) (z y : ℂ) : ℂ :=
  cexp (-2 * I * z * y) / (8 * cosh (2 * (modularEta θ : ℂ) * y) *
    sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y)

/-- Definitional unfolding of `PaperLib.Complex.logDoubleQuantumDilogIntegrand`. -/
theorem logDoubleQuantumDilogIntegrand_def (θ : ℝ) (z y : ℂ) :
    logDoubleQuantumDilogIntegrand θ z y = cexp (-2 * I * z * y) /
      (8 * cosh (2 * (modularEta θ : ℂ) * y) * sinh (modularBase θ * y) *
        sinh ((modularBase θ)⁻¹ * y) * y) := by rw [logDoubleQuantumDilogIntegrand]

/-- Evaluation of `PaperLib.Complex.logDoubleQuantumDilogIntegrand` at `z = 0`. -/
@[simp, grind =]
theorem logDoubleQuantumDilogIntegrand_zero (θ : ℝ) (y : ℂ) :
    logDoubleQuantumDilogIntegrand θ 0 y =
      (8 * cosh (2 * (modularEta θ : ℂ) * y) * sinh (modularBase θ * y) *
        sinh ((modularBase θ)⁻¹ * y) * y)⁻¹ := by
  simp [logDoubleQuantumDilogIntegrand_def]

/-- Logarithmic Faddeev quantum dilogarithm on `{z : ℂ | |z.im| < modularEta θ}`. -/
noncomputable def logQuantumDilog (θ : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, logQuantumDilogIntegrand θ z ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I)

/-- Definitional unfolding of `PaperLib.Complex.logQuantumDilog`. -/
theorem logQuantumDilog_def (θ : ℝ) (z : ℂ) :
    logQuantumDilog θ z = ∫ t : ℝ, logQuantumDilogIntegrand θ z
      ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I) := by rw [logQuantumDilog]

/-- Logarithmic double quantum dilogarithm on `{z : ℂ | |z.im| < 2 * modularEta θ}`. -/
noncomputable def logDoubleQuantumDilog (θ : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, logDoubleQuantumDilogIntegrand θ z ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I)

/-- Definitional unfolding of `PaperLib.Complex.logDoubleQuantumDilog`. -/
theorem logDoubleQuantumDilog_def (θ : ℝ) (z : ℂ) :
    logDoubleQuantumDilog θ z = ∫ t : ℝ, logDoubleQuantumDilogIntegrand θ z
      ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I) := by rw [logDoubleQuantumDilog]

private lemma norm_sq_sinh_add_mul_I (a b : ℝ) :
    ‖sinh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sinh a ^ 2 + Real.sin b ^ 2 := by
  have h : sinh ((a : ℂ) + (b : ℂ) * I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [sinh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos,
      ← ofReal_sin]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cos_sq_add_sin_sq b]

private lemma norm_sq_cosh_add_mul_I (a b : ℝ) :
    ‖cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  have h : cosh ((a : ℂ) + (b : ℂ) * I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos,
      ← ofReal_sin]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cos_sq_add_sin_sq b]

private lemma abs_sinh_re_le_norm_sinh (w : ℂ) : |Real.sinh w.re| ≤ ‖sinh w‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
    rw [sq_abs, ← re_add_im w, norm_sq_sinh_add_mul_I]; simp; nlinarith [sq_nonneg (Real.sin w.im)]

private lemma abs_sinh_re_le_norm_cosh (w : ℂ) : |Real.sinh w.re| ≤ ‖cosh w‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
    rw [sq_abs, ← re_add_im w, norm_sq_cosh_add_mul_I]; simp; nlinarith [sq_nonneg (Real.cos w.im)]

private lemma sinh_eq_zero_iff_exists_int {w : ℂ} : sinh w = 0 ↔ ∃ k : ℤ, w = (k : ℂ) * π * I := by
  refine ⟨fun hw ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hns : ‖sinh w‖ ^ 2 = 0 := by simp [hw]
    rw [← re_add_im w, norm_sq_sinh_add_mul_I] at hns
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sinh w.re)])
    exact ⟨k, Complex.ext
      (by simp [Real.sinh_eq_zero.mp (by nlinarith [sq_nonneg (Real.sin w.im)])])
      (by simp [hk.symm])⟩
  · rw [hk, show (k : ℂ) * π * I = (((k * π : ℝ) : ℂ)) * I by push_cast; ring, sinh_mul_I,
      ← ofReal_sin, Real.sin_int_mul_pi]; simp

private lemma sinh_base_and_inv_ne_zero_of_abs_im_lt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {y : ℂ} (hy0 : y ≠ 0) (hy : |y.im| < π * modularEta θ) :
    sinh (modularBase θ * y) ≠ 0 ∧ sinh ((modularBase θ)⁻¹ * y) ≠ 0 := by
  have hη := modularEta_pos hθ₀ hθ₁
  have chk (α : ℂ) (hα : ‖α‖ = 1) (hre : α.re = modularEta θ) : sinh (α * y) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := sinh_eq_zero_iff_exists_int.mp h0
    have hinv : α⁻¹ = star α :=
      inv_eq_of_mul_eq_one_left (by rw [star_def, conj_mul', hα]; norm_num)
    have h1 := congrArg (α⁻¹ * ·) hk
    rw [← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mp (hα ▸ zero_lt_one)), one_mul, hinv] at h1
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hy0 (by simpa using h1)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have him : y.im = k * (π * modularEta θ) := by rw [h1]; simp [mul_assoc, hre]; ring
      have h2 : π * modularEta θ ≤ |y.im| := by
        rw [him, abs_mul, abs_of_pos (mul_pos Real.pi_pos hη)]; nlinarith [mul_pos Real.pi_pos hη]
      linarith
  exact ⟨chk _ (norm_modularBase θ) (modularEta_def θ).symm,
    chk _ (by simp [norm_modularBase])
      (by rw [← star_modularBase, star_def, conj_re, ← modularEta_def])⟩

private lemma cosh_two_eta_ne_zero_of_abs_im_lt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {y : ℂ}
    (hy : |y.im| < π / (4 * modularEta θ)) : cosh (2 * (modularEta θ : ℂ) * y) ≠ 0 := by
  have hη := modularEta_pos hθ₀ hθ₁; have hang : |2 * modularEta θ * y.im| < π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * modularEta θ),
      show π / 2 = (2 * modularEta θ) * (π / (4 * modularEta θ)) by field_simp [hη.ne']; norm_num]
    exact mul_lt_mul_of_pos_left hy (by positivity)
  intro h0; have hns : ‖cosh (2 * (modularEta θ : ℂ) * y)‖ ^ 2 = 0 := by simp [h0]
  rw [show 2 * (modularEta θ : ℂ) * y = ((2 * modularEta θ * y.re : ℝ) : ℂ) +
      ((2 * modularEta θ * y.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp [mul_assoc],
    norm_sq_cosh_add_mul_I] at hns
  nlinarith [sq_nonneg (Real.sinh (2 * modularEta θ * y.re)),
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hang))]

private lemma abs_sinh_real_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx <;>
    simp [abs_of_nonneg, abs_of_nonpos, Real.sinh_nonneg_iff, Real.sinh_nonpos_iff, hx]

private lemma exp_abs_div_four_le_abs_sinh {a : ℝ} (ha : 1 ≤ |a|) :
    Real.exp |a| / 4 ≤ |Real.sinh a| := by
  rw [abs_sinh_real_eq, Real.sinh_eq]
  linarith [Real.exp_le_one_iff.mpr (by linarith : -|a| ≤ 0), Real.add_one_le_exp |a|]

private lemma sinh_prod_lower_bound {θ V : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t v : ℝ, T₀ ≤ |t| → |v| ≤ V →
      Real.exp (2 * modularEta θ * |t|) / 8 ≤
        ‖sinh (modularBase θ * ((t : ℂ) + (v : ℂ) * I)) *
          sinh ((modularBase θ)⁻¹ * ((t : ℂ) + (v : ℂ) * I))‖ := by
  set η := modularEta θ; set σ := modularSigma θ
  have hη := modularEta_pos hθ₀ hθ₁; have hσ := modularSigma_pos hθ₀ hθ₁
  let M : ℝ := 1 + Real.sinh (σ * |V|) ^ 2
  refine ⟨max 1 (Real.log (8 * M) / (2 * η)), le_max_left _ _, fun t v ht hv ↦ ?_⟩
  have hT₀ : 8 * M ≤ Real.exp (2 * η * |t|) := (Real.exp_log (by positivity)).symm.trans_le <|
    Real.exp_le_exp.mpr <| by
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * η)).mp ((le_max_right _ _).trans ht)]
  have hb1 : (modularBase θ * ((t : ℂ) + (v : ℂ) * I)).re = η * t - σ * v := by
    rw [modularBase_eq_add_mul_I]; simp [η, σ]
  have hb2 : ((modularBase θ)⁻¹ * ((t : ℂ) + (v : ℂ) * I)).re = η * t + σ * v := by
    rw [modularBase_inv_eq_sub_mul_I]; simp [η, σ]
  have hprod : Real.sinh (η * t - σ * v) * Real.sinh (η * t + σ * v) =
      Real.sinh (η * t) ^ 2 - Real.sinh (σ * v) ^ 2 := by
    rw [Real.sinh_sub, Real.sinh_add]
    nlinarith [Real.cosh_sq_sub_sinh_sq (η * t), Real.cosh_sq_sub_sinh_sq (σ * v)]
  have hsh : Real.exp (2 * η * |t|) / 4 - 1 / 2 ≤ Real.sinh (η * t) ^ 2 := by
    rw [← sq_abs (Real.sinh (η * t)), abs_sinh_real_eq, abs_mul, abs_of_pos hη, Real.sinh_eq]
    have h1 : Real.exp (η * |t|) * Real.exp (-(η * |t|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (η * |t|) ^ 2 = Real.exp (2 * η * |t|) := by rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (Real.exp (-(η * |t|)))]
  have hv_le : Real.sinh (σ * v) ^ 2 ≤ Real.sinh (σ * |V|) ^ 2 := by
    rw [← sq_abs (Real.sinh (σ * v)), abs_sinh_real_eq, ← sq_abs (Real.sinh (σ * |V|)),
      abs_sinh_real_eq]
    refine (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr (abs_nonneg _))
      (Real.sinh_nonneg_iff.mpr (abs_nonneg _))).mpr (Real.sinh_le_sinh.mpr ?_)
    rw [abs_mul, abs_of_pos hσ, abs_mul, abs_of_pos hσ, abs_abs]
    exact mul_le_mul_of_nonneg_left (hv.trans (le_abs_self V)) hσ.le
  rw [norm_mul]
  calc Real.exp (2 * η * |t|) / 8
    _ ≤ |Real.sinh (η * t) ^ 2 - Real.sinh (σ * v) ^ 2| :=
        (by dsimp only [M] at hT₀; linarith : Real.exp (2 * η * |t|) / 8 ≤ _).trans (le_abs_self _)
    _ = |Real.sinh (η * t - σ * v)| * |Real.sinh (η * t + σ * v)| := by rw [← hprod, abs_mul]
    _ ≤ _ := mul_le_mul (hb1 ▸ abs_sinh_re_le_norm_sinh _) (hb2 ▸ abs_sinh_re_le_norm_sinh _)
        (abs_nonneg _) (norm_nonneg _)

private lemma integrable_pow_abs_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) (Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).congr_fun
      (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) (Iio 0) := by
    have himg : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    simpa only [abs_neg] using (by rw [← himg]; exact
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi :
      IntegrableOn (fun x : ℝ ↦ |-x| ^ k * Real.exp (-(a * |-x|))) (Iio 0))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma integrable_lin_abs_mul_exp_neg {a : ℝ} (ha : 0 < a) (C δ : ℝ) :
    Integrable (fun t : ℝ ↦ C * ((|t| + |δ|) * Real.exp (-(a * |t|)))) :=
  (((integrable_pow_abs_mul_exp_neg ha 1).add
    ((TauCeti.integrable_exp_neg_mul_abs ha).const_mul |δ|)).const_mul C).congr
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, pow_one]; ring)

private lemma exp_tail_mul (a b t : ℝ) : Real.exp (2 * a * |t|) * Real.exp (-2 * b * |t|) =
    Real.exp (-(2 * (b - a) * |t|)) := by rw [← Real.exp_add]; congr 1; ring

private lemma norm_cexp_neg_two_mul_I_le {r V : ℝ} {z : ℂ} (hz : |z.im| ≤ r)
    (t : ℝ) {v : ℝ} (hv : |v| ≤ V) :
    ‖cexp (-2 * I * z * ((t : ℂ) + (v : ℂ) * I))‖ ≤
      Real.exp (2 * |z.re| * V) * Real.exp (2 * r * |t|) := by
  have hre : (-2 * I * z * ((t : ℂ) + (v : ℂ) * I)).re = 2 * z.im * t + 2 * z.re * v := by
    simp [mul_add, mul_assoc]
  have h1 : z.im * t ≤ r * |t| :=
    ((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_right hz (abs_nonneg t))
  have h2 : z.re * v ≤ |z.re| * V :=
    ((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  rw [norm_exp, ← Real.exp_add, hre]; exact Real.exp_le_exp.mpr (by linarith)

private lemma global_exp_tail_of_cont {K : ℝ → ℂ} (hK : Continuous K) {M C T₀ : ℝ}
    (hM : 0 ≤ M) (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖K t‖ ≤ C * Real.exp (-2 * M * |t|)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, ‖K t‖ ≤ C' * Real.exp (-2 * M * |t|) := by
  let R₀ := max T₀ 0; obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hK.continuousOn : ContinuousOn K (Icc (-R₀) R₀))
  let C' : ℝ := max (max C 0) (max MK 0 * Real.exp (2 * M * R₀))
  refine ⟨C', le_max_of_le_left (le_max_right _ _), fun t ↦ ?_⟩
  rcases lt_or_ge |t| R₀ with hlt | hge
  · have h2 : (1 : ℝ) ≤ Real.exp (2 * M * R₀) * Real.exp (-2 * M * |t|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hlt.le]
    calc ‖K t‖ ≤ max MK 0 * 1 := by linarith [hMK t (abs_le.mp hlt.le), le_max_left MK 0]
      _ ≤ (max MK 0 * Real.exp (2 * M * R₀)) * Real.exp (-2 * M * |t|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ ≤ C' * Real.exp (-2 * M * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · exact (htail t ((le_max_left T₀ 0).trans hge)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)

private lemma integrable_strip_exp_kernel {M δ : ℝ} (hM : 0 < M) {K : ℝ → ℂ} (hK : Continuous K)
    {C T₀ : ℝ} (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖K t‖ ≤ C * Real.exp (-2 * M * |t|))
    {z : ℂ} (hz : |z.im| < M) :
    Integrable (fun t : ℝ ↦ cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * K t) := by
  obtain ⟨C', _, hK'⟩ := global_exp_tail_of_cont hK hM.le htail
  refine ((TauCeti.integrable_exp_neg_mul_abs (by linarith : 0 < 2 * (M - |z.im|))).const_mul
    (Real.exp (2 * |z.re| * |δ|) * C')).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul (norm_cexp_neg_two_mul_I_le le_rfl t (le_rfl : |δ| ≤ |δ|)) (hK' t)
    (norm_nonneg _) (by positivity)).trans_eq (by rw [← exp_tail_mul |z.im| M t]; ring)

private lemma norm_lin_mul_cexp_kernel_le {M δ C' R r : ℝ} {K : ℝ → ℂ}
    (hK' : ∀ t : ℝ, ‖K t‖ ≤ C' * Real.exp (-2 * M * |t|)) {z : ℂ} (hre : |z.re| ≤ R)
    (him : |z.im| ≤ r) (t : ℝ) :
    ‖(-2 * I * ((t : ℂ) + (δ : ℂ) * I)) * cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * K t‖ ≤
      2 * Real.exp (2 * R * |δ|) * C' * ((|t| + |δ|) * Real.exp (-(2 * (M - r) * |t|))) := by
  have hpref : ‖-2 * I * ((t : ℂ) + (δ : ℂ) * I)‖ ≤ 2 * (|t| + |δ|) := by
    rw [norm_mul, norm_mul, norm_neg, norm_ofNat, norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by simp [norm_real])) zero_le_two
  have hre_exp : Real.exp (2 * |z.re| * |δ|) ≤ Real.exp (2 * R * |δ|) :=
    Real.exp_le_exp.mpr (by gcongr)
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul hpref ((norm_cexp_neg_two_mul_I_le him t
    (le_rfl : |δ| ≤ |δ|)).trans (mul_le_mul_of_nonneg_right hre_exp (Real.exp_pos _).le))
    (norm_nonneg _) (by positivity)) (hK' t) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← exp_tail_mul r M t]; ring)

private lemma integrable_deriv_strip_exp_kernel {M δ : ℝ} (hM : 0 < M) {K : ℝ → ℂ}
    (hK : Continuous K) {C T₀ : ℝ} (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖K t‖ ≤ C * Real.exp (-2 * M * |t|))
    {z : ℂ} (hz : |z.im| < M) :
    Integrable (fun t : ℝ ↦ (-2 * I * ((t : ℂ) + (δ : ℂ) * I)) *
      cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * K t) := by
  obtain ⟨C', _, hK'⟩ := global_exp_tail_of_cont hK hM.le htail
  exact (integrable_lin_abs_mul_exp_neg (by linarith : 0 < 2 * (M - |z.im|)) _ δ).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ norm_lin_mul_cexp_kernel_le hK' le_rfl le_rfl t)

private lemma hasDerivAt_strip_exp_kernel {M δ : ℝ} (hM : 0 < M) {K : ℝ → ℂ} (hK : Continuous K)
    {C T₀ : ℝ} (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖K t‖ ≤ C * Real.exp (-2 * M * |t|))
    {z₀ : ℂ} (hz₀ : |z₀.im| < M) :
    HasDerivAt (fun z : ℂ ↦ ∫ t : ℝ, cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * K t)
      (∫ t : ℝ, (-2 * I * ((t : ℂ) + (δ : ℂ) * I)) *
        cexp (-2 * I * z₀ * ((t : ℂ) + (δ : ℂ) * I)) * K t) z₀ := by
  obtain ⟨C', _, hK'⟩ := global_exp_tail_of_cont hK hM.le htail
  let ε : ℝ := (M - |z₀.im|) / 2; let r : ℝ := |z₀.im| + ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hball : ∀ z ∈ Metric.ball z₀ ε, |z.im| ≤ r ∧ |z.re| ≤ |z₀.re| + ε := fun z hz ↦ by
    have hn := (dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz).le
    have him : |z.im - z₀.im| ≤ ε := by simpa [sub_im] using (abs_im_le_norm (z - z₀)).trans hn
    have hre : |z.re - z₀.re| ≤ ε := by simpa [sub_re] using (abs_re_le_norm (z - z₀)).trans hn
    exact ⟨by linarith [abs_sub_abs_le_abs_sub z.im z₀.im],
      by linarith [abs_sub_abs_le_abs_sub z.re z₀.re]⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
    (by filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
        exact (integrable_strip_exp_kernel hM hK htail
          ((hball z hz).1.trans_lt (by dsimp [r, ε]; linarith))).aestronglyMeasurable)
    (integrable_strip_exp_kernel hM hK htail hz₀)
    (integrable_deriv_strip_exp_kernel hM hK htail hz₀).aestronglyMeasurable
    (Eventually.of_forall fun t z hz ↦
      norm_lin_mul_cexp_kernel_le hK' (hball z hz).2 (hball z hz).1 t)
    (integrable_lin_abs_mul_exp_neg (by dsimp [r, ε]; linarith : 0 < 2 * (M - r))
      (2 * Real.exp (2 * (|z₀.re| + ε) * |δ|) * C') δ)
    (Eventually.of_forall fun t z _ ↦
      ((by simpa [mul_assoc] using (((hasDerivAt_id z).const_mul (-2 * I)).mul_const _) :
        HasDerivAt (fun w : ℂ ↦ -2 * I * w * ((t : ℂ) + (δ : ℂ) * I))
          (-2 * I * ((t : ℂ) + (δ : ℂ) * I)) z).cexp.mul_const (K t)).congr_deriv
        (by ring))).2

private lemma differentiableOn_strip_exp_kernel {M δ : ℝ} (hM : 0 < M) {K : ℝ → ℂ}
    (hK : Continuous K) {C T₀ : ℝ}
    (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖K t‖ ≤ C * Real.exp (-2 * M * |t|)) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      ∫ t : ℝ, cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * K t) {z : ℂ | |z.im| < M} :=
  fun _ hz ↦ (hasDerivAt_strip_exp_kernel hM hK htail hz).differentiableAt.differentiableWithinAt

private lemma tendsto_strip_exp_kernel_atBot {M δ y₀ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hy₀ : |y₀| < M) {K : ℝ → ℂ} (hK : Continuous K) {C T₀ : ℝ}
    (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖K t‖ ≤ C * Real.exp (-2 * M * |t|)) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ,
        cexp (-2 * I * ((x : ℂ) + (y₀ : ℂ) * I) * ((t : ℂ) + (δ : ℂ) * I)) * K t)
      atBot (𝓝 0) := by
  obtain ⟨C', _, hK'⟩ := global_exp_tail_of_cont hK hM.le htail
  have ha : 0 < 2 * (M - |y₀|) := by linarith
  refine squeeze_zero_norm' (Eventually.of_forall fun x ↦ ?_) (by simpa using
    ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
      (by positivity : 0 < 2 * δ))).mul_const
      (∫ t : ℝ, C' * Real.exp (-(2 * (M - |y₀|) * |t|)))))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_strip_exp_kernel hM hK htail (by simpa using hy₀)).norm
    (((TauCeti.integrable_exp_neg_mul_abs ha).const_mul C').const_mul (Real.exp (2 * δ * x)))
    fun t ↦ ?_).trans_eq (integral_const_mul _ _))
  have hre : (-2 * I * ((x : ℂ) + (y₀ : ℂ) * I) * ((t : ℂ) + (δ : ℂ) * I)).re =
      2 * δ * x + 2 * y₀ * t := by simp [mul_add, mul_assoc]; ring
  have h1 : y₀ * t ≤ |y₀| * |t| := (le_abs_self (y₀ * t)).trans_eq (abs_mul y₀ t)
  rw [norm_mul, norm_exp, hre, Real.exp_add]
  calc Real.exp (2 * δ * x) * Real.exp (2 * y₀ * t) * ‖K t‖
    _ ≤ Real.exp (2 * δ * x) * Real.exp (2 * |y₀| * |t|) * (C' * Real.exp (-2 * M * |t|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le) (hK' t) (norm_nonneg _) (by positivity)
    _ = Real.exp (2 * δ * x) * (C' * Real.exp (-(2 * (M - |y₀|) * |t|))) := by
        rw [mul_assoc (Real.exp (2 * δ * x)), mul_comm (Real.exp (2 * |y₀| * |t|)), mul_assoc C',
          mul_comm (Real.exp (-2 * M * |t|)), exp_tail_mul |y₀| M t]

private noncomputable def qdKernel (θ δ t : ℝ) : ℂ :=
  (4 * sinh (modularBase θ * ((t : ℂ) + (δ : ℂ) * I)) *
    sinh ((modularBase θ)⁻¹ * ((t : ℂ) + (δ : ℂ) * I)) * ((t : ℂ) + (δ : ℂ) * I))⁻¹

private noncomputable def dqdKernel (θ δ t : ℝ) : ℂ :=
  (8 * cosh (2 * (modularEta θ : ℂ) * ((t : ℂ) + (δ : ℂ) * I)) *
    sinh (modularBase θ * ((t : ℂ) + (δ : ℂ) * I)) *
    sinh ((modularBase θ)⁻¹ * ((t : ℂ) + (δ : ℂ) * I)) * ((t : ℂ) + (δ : ℂ) * I))⁻¹

private lemma continuous_qdKernel {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hδ₀ : δ ≠ 0) (hδ₁ : |δ| < π * modularEta θ) : Continuous (qdKernel θ δ) := by
  refine Continuous.inv₀ (by fun_prop) fun t ↦ ?_
  have hy : ((t : ℂ) + (δ : ℂ) * I) ≠ 0 := fun h0 ↦ hδ₀ (by simpa using congrArg Complex.im h0)
  have hs := sinh_base_and_inv_ne_zero_of_abs_im_lt hθ₀ hθ₁ hy (by simpa using hδ₁)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs.1) hs.2) hy

private lemma continuous_dqdKernel {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hδ₀ : δ ≠ 0) (hδ₁ : |δ| < min (π * modularEta θ) (π / (4 * modularEta θ))) :
    Continuous (dqdKernel θ δ) := by
  refine Continuous.inv₀ (by fun_prop) fun t ↦ ?_
  have hy : ((t : ℂ) + (δ : ℂ) * I) ≠ 0 := fun h0 ↦ hδ₀ (by simpa using congrArg Complex.im h0)
  have hs := sinh_base_and_inv_ne_zero_of_abs_im_lt hθ₀ hθ₁ hy
    (by simpa using lt_of_lt_of_le hδ₁ (min_le_left _ _))
  have hc := cosh_two_eta_ne_zero_of_abs_im_lt hθ₀ hθ₁ (y := (t : ℂ) + (δ : ℂ) * I)
    (by simpa using lt_of_lt_of_le hδ₁ (min_le_right _ _))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hs.1) hs.2) hy

private lemma norm_qdKernel_le {θ V : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t v : ℝ, T₀ ≤ |t| → |v| ≤ V →
      ‖qdKernel θ v t‖ ≤ 2 * Real.exp (-2 * modularEta θ * |t|) := by
  obtain ⟨T₀, hT₀_ge, hlb⟩ := sinh_prod_lower_bound (θ := θ) (V := V) hθ₀ hθ₁
  refine ⟨T₀, hT₀_ge, fun t v ht hv ↦ ?_⟩
  have hy : (1 : ℝ) ≤ ‖(t : ℂ) + (v : ℂ) * I‖ :=
    ht.trans' hT₀_ge |>.trans (by simpa using abs_re_le_norm ((t : ℂ) + (v : ℂ) * I))
  have hden : Real.exp (2 * modularEta θ * |t|) / 2 ≤
      ‖4 * sinh (modularBase θ * ((t : ℂ) + (v : ℂ) * I)) *
        sinh ((modularBase θ)⁻¹ * ((t : ℂ) + (v : ℂ) * I)) * ((t : ℂ) + (v : ℂ) * I)‖ := by
    rw [norm_mul, norm_mul, norm_mul 4, norm_ofNat, mul_assoc 4, ← norm_mul (sinh _)]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left (hlb t v ht hv) (by norm_num : (0 : ℝ) ≤ 4))
      hy zero_le_one (by positivity)]
  rw [qdKernel, norm_inv]
  exact (inv_anti₀ (by positivity) hden).trans_eq
    (by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring)

private lemma norm_dqdKernel_le {θ V : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t v : ℝ, T₀ ≤ |t| → |v| ≤ V →
      ‖dqdKernel θ v t‖ ≤ 4 * Real.exp (-2 * (2 * modularEta θ) * |t|) := by
  have hη := modularEta_pos hθ₀ hθ₁
  obtain ⟨T₀, hT₀_ge, hqd⟩ := norm_qdKernel_le (θ := θ) (V := V) hθ₀ hθ₁
  refine ⟨max T₀ (1 / (2 * modularEta θ)), le_max_of_le_left hT₀_ge, fun t v ht hv ↦ ?_⟩
  have hpos : 0 < 2 * modularEta θ := by positivity
  have ht1 : 1 ≤ |2 * modularEta θ * t| := by
    rw [abs_mul, abs_of_pos hpos]; linarith [(div_le_iff₀ hpos).mp ((le_max_right _ _).trans ht)]
  have hcosh : Real.exp (2 * modularEta θ * |t|) / 4 ≤
      ‖cosh (2 * (modularEta θ : ℂ) * ((t : ℂ) + (v : ℂ) * I))‖ := by
    have h2 := abs_sinh_re_le_norm_cosh (2 * (modularEta θ : ℂ) * ((t : ℂ) + (v : ℂ) * I))
    have hre : (2 * (modularEta θ : ℂ) * ((t : ℂ) + (v : ℂ) * I)).re = 2 * modularEta θ * t := by
      simp [mul_add, mul_assoc]
    rw [hre] at h2
    simpa [abs_mul, abs_of_pos hpos] using (exp_abs_div_four_le_abs_sinh ht1).trans h2
  have hcinv : ‖(2 * cosh (2 * (modularEta θ : ℂ) * ((t : ℂ) + (v : ℂ) * I)))⁻¹‖ ≤
      2 * Real.exp (-2 * modularEta θ * |t|) := by
    rw [norm_inv, norm_mul, norm_ofNat]
    exact (inv_anti₀ (by positivity) (by
      linarith : Real.exp (2 * modularEta θ * |t|) / 2 ≤
        2 * ‖cosh (2 * (modularEta θ : ℂ) * ((t : ℂ) + (v : ℂ) * I))‖)).trans_eq
      (by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring)
  have hsplit : dqdKernel θ v t =
      (2 * cosh (2 * (modularEta θ : ℂ) * ((t : ℂ) + (v : ℂ) * I)))⁻¹ * qdKernel θ v t := by
    simp only [dqdKernel, qdKernel, ← mul_inv]; congr 1; ring
  rw [hsplit, norm_mul]
  refine (mul_le_mul hcinv (hqd t v ((le_max_left _ _).trans ht) hv) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, show -2 * modularEta θ * |t| + -2 * modularEta θ * |t| =
    -2 * (2 * modularEta θ) * |t| by ring]; norm_num

private lemma qdIntegrand_eq_mul (θ : ℝ) (z : ℂ) (δ t : ℝ) :
    logQuantumDilogIntegrand θ z ((t : ℂ) + (δ : ℂ) * I) =
      cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * qdKernel θ δ t := by
  rw [logQuantumDilogIntegrand_def, qdKernel, div_eq_mul_inv]

private lemma dqdIntegrand_eq_mul (θ : ℝ) (z : ℂ) (δ t : ℝ) :
    logDoubleQuantumDilogIntegrand θ z ((t : ℂ) + (δ : ℂ) * I) =
      cexp (-2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) * dqdKernel θ δ t := by
  rw [logDoubleQuantumDilogIntegrand_def, dqdKernel, div_eq_mul_inv]

/-- Integrability of `t ↦ logQuantumDilogIntegrand θ z (t + δ * I)` along `0 < |δ| < π * η`
for `|z.im| < η`. -/
theorem integrable_logQuantumDilogIntegrand {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hδ₀ : δ ≠ 0) (hδ₁ : |δ| < π * modularEta θ) {z : ℂ} (hz : |z.im| < modularEta θ) :
    Integrable (fun t : ℝ ↦ logQuantumDilogIntegrand θ z ((t : ℂ) + (δ : ℂ) * I)) := by
  obtain ⟨_, _, htail⟩ := norm_qdKernel_le (θ := θ) (V := |δ|) hθ₀ hθ₁
  exact (integrable_strip_exp_kernel (δ := δ) (modularEta_pos hθ₀ hθ₁)
    (continuous_qdKernel hθ₀ hθ₁ hδ₀ hδ₁) (fun t ht ↦ htail t δ ht le_rfl) hz).congr
    (Eventually.of_forall fun t ↦ (qdIntegrand_eq_mul θ z δ t).symm)

/-- Integrability of `t ↦ logDoubleQuantumDilogIntegrand θ z (t + δ * I)` along
`0 < |δ| < min (π * η) (π / (4 * η))` for `|z.im| < 2 * η`. -/
theorem integrable_logDoubleQuantumDilogIntegrand {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hδ₀ : δ ≠ 0) (hδ₁ : |δ| < min (π * modularEta θ) (π / (4 * modularEta θ)))
    {z : ℂ} (hz : |z.im| < 2 * modularEta θ) :
    Integrable (fun t : ℝ ↦ logDoubleQuantumDilogIntegrand θ z ((t : ℂ) + (δ : ℂ) * I)) := by
  obtain ⟨_, _, htail⟩ := norm_dqdKernel_le (θ := θ) (V := |δ|) hθ₀ hθ₁
  exact (integrable_strip_exp_kernel (δ := δ) (mul_pos two_pos (modularEta_pos hθ₀ hθ₁))
    (continuous_dqdKernel hθ₀ hθ₁ hδ₀ hδ₁) (fun t ht ↦ htail t δ ht le_rfl) hz).congr
    (Eventually.of_forall fun t ↦ (dqdIntegrand_eq_mul θ z δ t).symm)

/-- Holomorphy of `PaperLib.Complex.logQuantumDilog θ` on `{z : ℂ | |z.im| < modularEta θ}`. -/
theorem differentiableOn_logQuantumDilog {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    DifferentiableOn ℂ (logQuantumDilog θ) {z : ℂ | |z.im| < modularEta θ} := by
  have hδ₁ : |quantumDilogContourShift θ| < π * modularEta θ :=
    (abs_of_pos (quantumDilogContourShift_pos hθ₀ hθ₁)).symm ▸
      quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁
  obtain ⟨_, _, htail⟩ := norm_qdKernel_le (θ := θ) (V := |quantumDilogContourShift θ|) hθ₀ hθ₁
  have hfun : logQuantumDilog θ = fun z ↦ ∫ t : ℝ, cexp (-2 * I * z *
      ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I)) *
      qdKernel θ (quantumDilogContourShift θ) t :=
    funext fun z ↦ by simp_rw [logQuantumDilog_def, qdIntegrand_eq_mul]
  rw [hfun]; exact differentiableOn_strip_exp_kernel (δ := quantumDilogContourShift θ)
    (modularEta_pos hθ₀ hθ₁)
    (continuous_qdKernel hθ₀ hθ₁ (quantumDilogContourShift_pos hθ₀ hθ₁).ne' hδ₁)
    (fun t ht ↦ htail t _ ht le_rfl)

/-- Analyticity of `PaperLib.Complex.logQuantumDilog θ` on `{z : ℂ | |z.im| < modularEta θ}`. -/
theorem analyticOnNhd_logQuantumDilog {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    AnalyticOnNhd ℂ (logQuantumDilog θ) {z : ℂ | |z.im| < modularEta θ} :=
  (differentiableOn_logQuantumDilog hθ₀ hθ₁).analyticOnNhd
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

/-- Holomorphy of `PaperLib.Complex.logDoubleQuantumDilog θ` on
`{z : ℂ | |z.im| < 2 * modularEta θ}`. -/
theorem differentiableOn_logDoubleQuantumDilog {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    DifferentiableOn ℂ (logDoubleQuantumDilog θ) {z : ℂ | |z.im| < 2 * modularEta θ} := by
  have hδ₁ : |quantumDilogContourShift θ| < min (π * modularEta θ) (π / (4 * modularEta θ)) :=
    (abs_of_pos (quantumDilogContourShift_pos hθ₀ hθ₁)).symm ▸
      lt_min (quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁)
        (quantumDilogContourShift_lt_pi_div_four_eta hθ₀ hθ₁)
  obtain ⟨_, _, htail⟩ := norm_dqdKernel_le (θ := θ) (V := |quantumDilogContourShift θ|) hθ₀ hθ₁
  have hfun : logDoubleQuantumDilog θ = fun z ↦ ∫ t : ℝ, cexp (-2 * I * z *
      ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I)) *
      dqdKernel θ (quantumDilogContourShift θ) t :=
    funext fun z ↦ by simp_rw [logDoubleQuantumDilog_def, dqdIntegrand_eq_mul]
  rw [hfun]; exact differentiableOn_strip_exp_kernel (δ := quantumDilogContourShift θ)
    (mul_pos two_pos (modularEta_pos hθ₀ hθ₁))
    (continuous_dqdKernel hθ₀ hθ₁ (quantumDilogContourShift_pos hθ₀ hθ₁).ne' hδ₁)
    (fun t ht ↦ htail t _ ht le_rfl)

/-- Analyticity of `PaperLib.Complex.logDoubleQuantumDilog θ` on
`{z : ℂ | |z.im| < 2 * modularEta θ}`. -/
theorem analyticOnNhd_logDoubleQuantumDilog {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    AnalyticOnNhd ℂ (logDoubleQuantumDilog θ) {z : ℂ | |z.im| < 2 * modularEta θ} :=
  (differentiableOn_logDoubleQuantumDilog hθ₀ hθ₁).analyticOnNhd
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

private lemma tendsto_logQuantumDilog_add_atBot {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {w₀ : ℂ} (hw₀ : |w₀.im| < modularEta θ) :
    Tendsto (fun x : ℝ ↦ logQuantumDilog θ ((x : ℂ) + w₀)) atBot (𝓝 0) := by
  set δ := quantumDilogContourShift θ; have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ₁ : |δ| < π * modularEta θ :=
    (abs_of_pos hδpos).symm ▸ quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁
  obtain ⟨_, _, htail⟩ := norm_qdKernel_le (θ := θ) (V := |δ|) hθ₀ hθ₁
  refine ((tendsto_strip_exp_kernel_atBot (modularEta_pos hθ₀ hθ₁) hδpos hw₀
    (continuous_qdKernel hθ₀ hθ₁ hδpos.ne' hδ₁) (fun t ht ↦ htail t δ ht le_rfl)).comp
    (tendsto_id.atBot_add (tendsto_const_nhds (x := w₀.re)))).congr fun x ↦ ?_
  dsimp only [Function.comp_def]; rw [logQuantumDilog_def]; congr 1; ext t
  rw [qdIntegrand_eq_mul]; congr 2; apply Complex.ext <;> simp

/-- Asymptotic vanishing of `logQuantumDilog θ` along the negative real axis. -/
theorem tendsto_logQuantumDilog_atBot {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    Tendsto (fun x : ℝ ↦ logQuantumDilog θ (x : ℂ)) atBot (𝓝 0) := by
  simpa using tendsto_logQuantumDilog_add_atBot hθ₀ hθ₁ (w₀ := 0) (by simp [modularEta_pos hθ₀ hθ₁])

/-! ### Contour-Shift Independence, Reflection, Sum Relation, and Secant Convolution -/

private lemma tendsto_rect_diff {f : ℂ → ℂ} {a b C T₀ c R₀ : ℝ} {rhs : ℂ} (hab : a ≤ b)
    (hc : 0 < c) (ha_int : Integrable (fun t : ℝ ↦ f ((t : ℂ) + (a : ℂ) * I)))
    (hb_int : Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (htail : ∀ t v : ℝ, T₀ ≤ |t| → v ∈ Icc a b →
      ‖f ((t : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.exp (-c * |t|))
    (hrect : ∀ R : ℝ, R₀ ≤ R →
      (∫ t in (-R)..R, f ((t : ℂ) + (a : ℂ) * I)) - (∫ t in (-R)..R, f ((t : ℂ) + (b : ℂ) * I)) +
        I * (∫ v in a..b, f ((R : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in a..b, f ((-R : ℂ) + (v : ℂ) * I)) = rhs) :
    (∫ t : ℝ, f ((t : ℂ) + (a : ℂ) * I)) - (∫ t : ℝ, f ((t : ℂ) + (b : ℂ) * I)) = rhs := by
  have vert (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun R : ℝ ↦ I * ∫ v in a..b, f (((σ * R : ℝ) : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ ↦ Real.exp (-c * R) * (|b - a| * max C 0)) atTop (𝓝 0) := by
      simpa [neg_mul] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).mul_const (|b - a| * max C 0)
    rw [← mul_zero I]; refine Tendsto.const_mul I (squeeze_zero_norm' ?_ hlim)
    filter_upwards [eventually_ge_atTop (max T₀ 0)] with R hR
    have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
    have habs : T₀ ≤ |σ * R| := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg hR0]; exact (le_max_left _ _).trans hR
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0 * Real.exp (-c * R))
      fun v hv ↦ ?_).trans_eq (by rw [abs_sub_comm]; ring)
    rw [uIoc_of_le hab] at hv
    have h1 := htail (σ * R) v habs ⟨hv.1.le, hv.2⟩
    rw [abs_mul, hσ, one_mul, abs_of_nonneg hR0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have hbot := intervalIntegral_tendsto_integral ha_int tendsto_neg_atTop_atBot tendsto_id
  have htop := intervalIntegral_tendsto_integral hb_int tendsto_neg_atTop_atBot tendsto_id
  have hr := vert 1 (by norm_num); simp only [one_mul] at hr
  have hl := vert (-1) (by norm_num); simp only [neg_one_mul, ofReal_neg] at hl
  simpa only [add_zero, sub_zero, id_eq] using tendsto_nhds_unique (((hbot.sub htop).add hr).sub hl)
    (tendsto_const_nhds.congr' (eventually_ge_atTop R₀ |>.mono fun R hR ↦ (hrect R hR).symm))

private lemma integral_eq_contour_shift {H c : ℝ} {f : ℂ → ℂ} (hc : 0 < c)
    {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < H) (hδ : 0 < δ) (hδ_lt : δ < H)
    (hf : DifferentiableOn ℂ f ({y : ℂ | |y.im| < H} \ {0}))
    (hint : ∀ v : ℝ, 0 < v → v < H → Integrable (fun t : ℝ ↦ f ((t : ℂ) + (v : ℂ) * I)))
    (htail : ∀ V : ℝ, ∃ T₀ C : ℝ, ∀ t v : ℝ, T₀ ≤ |t| → |v| ≤ V →
      ‖f ((t : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.exp (-c * |t|)) :
    (∫ t : ℝ, f ((t : ℂ) + (δ₀ : ℂ) * I)) = ∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * I) := by
  have hshift (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < H) :
      (∫ t : ℝ, f ((t : ℂ) + (a : ℂ) * I)) = ∫ t : ℝ, f ((t : ℂ) + (b : ℂ) * I) := by
    obtain ⟨T₀, C, ht⟩ := htail b
    refine sub_eq_zero.mp (tendsto_rect_diff hab hc (hint a ha (hab.trans_lt hb))
      (hint b (ha.trans_le hab) hb) (fun t v h1 h2 ↦ ht t v h1 (abs_le.mpr ⟨by linarith [h2.1],
      h2.2⟩)) (R₀ := T₀) fun R _ ↦ ?_)
    let z₀ : ℂ := ((-R : ℝ) : ℂ) + (a : ℂ) * I; let w₀ : ℂ := (R : ℂ) + (b : ℂ) * I
    simpa [z₀, w₀, smul_eq_mul, add_sub_assoc] using
      integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀
        (hf.mono fun y hy ↦ by
          have hy' : a ≤ y.im ∧ y.im ≤ b := by simpa [z₀, w₀, uIcc_of_le hab] using hy.2
          have hy_pos : 0 < y.im := ha.trans_le hy'.1
          exact ⟨show |y.im| < H by rw [abs_of_pos hy_pos]; exact hy'.2.trans_lt hb,
            fun h0 ↦ hy_pos.ne' (by rw [mem_singleton_iff.mp h0, zero_im])⟩)
  rcases le_total δ₀ δ with hle | hle
  exacts [hshift δ₀ δ hδ₀ hle hδ_lt, (hshift δ δ₀ hδ hle hδ₀_lt).symm]

/-- Contour-shift independence for `PaperLib.Complex.logQuantumDilog` on
`0 < δ < π * η` and `|z.im| < η`. -/
theorem logQuantumDilog_eq_integral {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < π * modularEta θ) {z : ℂ} (hz : |z.im| < modularEta θ) :
    logQuantumDilog θ z = ∫ t : ℝ, logQuantumDilogIntegrand θ z ((t : ℂ) + (δ : ℂ) * I) := by
  rw [logQuantumDilog_def]
  have hf : DifferentiableOn ℂ (logQuantumDilogIntegrand θ z)
      ({y : ℂ | |y.im| < π * modularEta θ} \ {0}) := fun y ⟨hy, hy0⟩ ↦ by
    have hs := sinh_base_and_inv_ne_zero_of_abs_im_lt hθ₀ hθ₁ hy0 hy
    rw [show logQuantumDilogIntegrand θ z = fun w ↦ cexp (-2 * I * z * w) /
        (4 * sinh (modularBase θ * w) * sinh ((modularBase θ)⁻¹ * w) * w) from rfl]
    exact (((by fun_prop : Differentiable ℂ (fun w ↦ cexp (-2 * I * z * w))) y).div
      ((by fun_prop : Differentiable ℂ (fun w ↦ 4 * sinh (modularBase θ * w) *
        sinh ((modularBase θ)⁻¹ * w) * w)) y)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs.1) hs.2) hy0)).differentiableWithinAt
  refine integral_eq_contour_shift (by linarith : 0 < 2 * (modularEta θ - |z.im|))
    (quantumDilogContourShift_pos hθ₀ hθ₁) (quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁)
    hδ₀ hδ₁ hf (fun v hv0 _ ↦ integrable_logQuantumDilogIntegrand hθ₀ hθ₁ hv0.ne'
      (by rwa [abs_of_pos hv0]) hz) fun V ↦ ?_
  obtain ⟨T₀, _, hk⟩ := norm_qdKernel_le (θ := θ) (V := V) hθ₀ hθ₁
  refine ⟨T₀, 2 * Real.exp (2 * |z.re| * V), fun t v ht hv ↦ ?_⟩
  rw [logQuantumDilogIntegrand_def, div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (norm_cexp_neg_two_mul_I_le le_rfl t hv) (hk t v ht hv) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [neg_mul (2 * _), ← exp_tail_mul |z.im| _ t]; ring)

/-- Contour-shift independence for `PaperLib.Complex.logDoubleQuantumDilog` on
`0 < δ < min (π * η) (π / (4 * η))` and `|z.im| < 2 * η`. -/
theorem logDoubleQuantumDilog_eq_integral {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < min (π * modularEta θ) (π / (4 * modularEta θ)))
    {z : ℂ} (hz : |z.im| < 2 * modularEta θ) : logDoubleQuantumDilog θ z =
      ∫ t : ℝ, logDoubleQuantumDilogIntegrand θ z ((t : ℂ) + (δ : ℂ) * I) := by
  rw [logDoubleQuantumDilog_def]
  have hf : DifferentiableOn ℂ (logDoubleQuantumDilogIntegrand θ z)
      ({y : ℂ | |y.im| < min (π * modularEta θ) (π / (4 * modularEta θ))} \ {0}) :=
    fun y ⟨hy, hy0⟩ ↦ by
      have hs := sinh_base_and_inv_ne_zero_of_abs_im_lt hθ₀ hθ₁ hy0
        (lt_of_lt_of_le hy (min_le_left _ _))
      have hc := cosh_two_eta_ne_zero_of_abs_im_lt hθ₀ hθ₁ (lt_of_lt_of_le hy (min_le_right _ _))
      rw [show logDoubleQuantumDilogIntegrand θ z = fun w ↦ cexp (-2 * I * z * w) /
          (8 * cosh (2 * (modularEta θ : ℂ) * w) * sinh (modularBase θ * w) *
            sinh ((modularBase θ)⁻¹ * w) * w) from rfl]
      exact (((by fun_prop : Differentiable ℂ (fun w ↦ cexp (-2 * I * z * w))) y).div
        ((by fun_prop : Differentiable ℂ (fun w ↦ 8 * cosh (2 * (modularEta θ : ℂ) * w) *
          sinh (modularBase θ * w) * sinh ((modularBase θ)⁻¹ * w) * w)) y)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hs.1) hs.2)
          hy0)).differentiableWithinAt
  refine integral_eq_contour_shift (by linarith : 0 < 2 * (2 * modularEta θ - |z.im|))
    (quantumDilogContourShift_pos hθ₀ hθ₁)
    (lt_min (quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁)
      (quantumDilogContourShift_lt_pi_div_four_eta hθ₀ hθ₁))
    hδ₀ hδ₁ hf (fun v hv0 _ ↦ integrable_logDoubleQuantumDilogIntegrand hθ₀ hθ₁ hv0.ne'
      (by rwa [abs_of_pos hv0]) hz) fun V ↦ ?_
  obtain ⟨T₀, _, hk⟩ := norm_dqdKernel_le (θ := θ) (V := V) hθ₀ hθ₁
  refine ⟨T₀, 4 * Real.exp (2 * |z.re| * V), fun t v ht hv ↦ ?_⟩
  rw [logDoubleQuantumDilogIntegrand_def, div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (norm_cexp_neg_two_mul_I_le le_rfl t hv) (hk t v ht hv) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [neg_mul (2 * _), ← exp_tail_mul |z.im| _ t]; ring)

private lemma integral_strip_diff_eq_residue {f : ℂ → ℂ} {H₀ a b H₁ : ℝ}
    (hH₀ : H₀ < a) (hab : a < b) (hH₁ : b < H₁) {p : ℂ} (hp_im : a < p.im ∧ p.im < b)
    (hf : DifferentiableOn ℂ f ({y : ℂ | H₀ < y.im ∧ y.im < H₁} \ ({p} : Finset ℂ)))
    (hmero : MeromorphicAt f p)
    (ha_int : Integrable (fun t : ℝ ↦ f ((t : ℂ) + (a : ℂ) * I)))
    (hb_int : Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    {C T₀ c : ℝ} (hc : 0 < c)
    (htail : ∀ t v : ℝ, T₀ ≤ |t| → v ∈ Icc a b →
      ‖f ((t : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.exp (-c * |t|)) :
    (∫ t : ℝ, f ((t : ℂ) + (a : ℂ) * I)) - (∫ t : ℝ, f ((t : ℂ) + (b : ℂ) * I)) =
      2 * (π : ℂ) * I * TauCeti.Contour.residue f p := by
  let U : Set ℂ := {y : ℂ | H₀ < y.im ∧ y.im < H₁}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  refine tendsto_rect_diff hab.le hc ha_int hb_int htail (R₀ := max T₀ (|p.re| + 1)) fun R hR ↦ ?_
  let z₀ : ℂ := ((-R : ℝ) : ℂ) + (a : ℂ) * I; let w₀ : ℂ := (R : ℂ) + (b : ℂ) * I
  have hR1 : |p.re| + 1 ≤ R := (le_max_right _ _).trans hR
  have hp_in : p ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im :=
    ⟨⟨by simp [z₀]; linarith [neg_le_abs p.re], by simp [w₀]; linarith [le_abs_self p.re]⟩,
     ⟨by simp [z₀, hp_im.1], by simp [w₀, hp_im.2]⟩⟩
  have hrect_sub : Rectangle z₀ w₀ ⊆ U := fun y hy ↦ by
    have him := hy.2; simp only [z₀, w₀, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
      I_re, mul_zero, add_zero, zero_add, uIcc_of_le hab.le] at him
    exact ⟨by linarith [him.1], by linarith [him.2]⟩
  have hfront : ∀ y ∈ frontier (Rectangle z₀ w₀), y ≠ p := fun y hy hp_eq ↦
    disjoint_left.1 disjoint_interior_frontier
      (by rw [interior_rectangle (by simp [z₀, w₀]; linarith [abs_nonneg p.re])
        (by simp [z₀, w₀, hab.le])]; exact hp_in) (hp_eq ▸ hy)
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hf
    (fun s hs _ ↦ by rw [Finset.mem_singleton.mp hs]; exact hmero)
    (isPiecewiseC1On_rectBoundary z₀ w₀) (fun t _ ↦ hrect_sub (rectBoundary_mem_rectangle t))
    (by rw [rectBoundary_zero, rectBoundary_four])
    (fun t _ ↦ by simpa using hfront _ (rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
  rw [integral_rectBoundary (hf.continuousOn.mono fun y hy ↦
      ⟨hrect_sub ((isClosed_rectangle z₀ w₀).frontier_subset hy), by simpa using hfront y hy⟩),
    Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one hp_in, one_mul] at hres
  simpa [z₀, w₀, smul_eq_mul, add_sub_assoc] using hres

private lemma complex_cosh_eq (w : ℂ) : 2 * cosh w = cexp w + cexp (-w) := by rw [cosh]; ring

private lemma complex_sinh_eq (w : ℂ) : 2 * sinh w = cexp w - cexp (-w) := by rw [sinh]; ring

private lemma one_add_cexp_ne_zero_of_abs_im_lt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {α : ℂ} (hα : ‖α‖ = 1) (hαre : α.re = modularEta θ) {w : ℂ}
    (hw : |w.im| < modularEta θ / 2) : 1 + cexp (2 * π * α * w) ≠ 0 := by
  have hη := modularEta_pos hθ₀ hθ₁
  have hβ : α * star α = 1 := by rw [mul_comm, star_def, conj_mul', hα]; norm_num
  intro h0; obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp
    (by rw [exp_pi_mul_I]; linear_combination h0 : cexp (2 * π * α * w) = cexp (π * I))
  have h1 : 2 * α * w = (2 * (k : ℂ) + 1) * I :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_pos.ne') (by linear_combination hk)
  have h2 : 2 * w = ((2 * (k : ℂ) + 1) * I) * star α := by
    have h3 := congrArg (star α * ·) h1
    rw [← mul_assoc, mul_comm (star α) (2 * α), mul_assoc 2 α (star α), hβ, mul_one] at h3
    linear_combination h3
  have him : 2 * w.im = (2 * (k : ℝ) + 1) * modularEta θ := by
    simpa [star_def, hαre] using congrArg Complex.im h2
  have hk1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    exact_mod_cast Int.one_le_abs (by omega : 2 * k + 1 ≠ 0)
  have hle : modularEta θ ≤ |2 * w.im| := by rw [him, abs_mul, abs_of_pos hη]; nlinarith
  rw [abs_mul, abs_of_pos two_pos] at hle; linarith

private lemma iteratedDeriv_cosh_mul_zero (a : ℂ) :
    deriv (fun y : ℂ ↦ cosh (a * y)) 0 = 0 ∧
      iteratedDeriv 2 (fun y : ℂ ↦ cosh (a * y)) 0 = a ^ 2 ∧
      iteratedDeriv 3 (fun y : ℂ ↦ cosh (a * y)) 0 = 0 ∧
      iteratedDeriv 4 (fun y : ℂ ↦ cosh (a * y)) 0 = a ^ 4 := by
  have hc (c : ℂ) : deriv (fun y : ℂ ↦ c * cosh (a * y)) = fun y ↦ (c * a) * sinh (a * y) :=
    funext fun y ↦ (((hasDerivAt_cosh (a * y)).comp y
      (by simpa using (hasDerivAt_id y).const_mul a)).const_mul c |>.congr_deriv (by ring)).deriv
  have hs (c : ℂ) : deriv (fun y : ℂ ↦ c * sinh (a * y)) = fun y ↦ (c * a) * cosh (a * y) :=
    funext fun y ↦ (((hasDerivAt_sinh (a * y)).comp y
      (by simpa using (hasDerivAt_id y).const_mul a)).const_mul c |>.congr_deriv (by ring)).deriv
  have hd1 : deriv (fun y : ℂ ↦ cosh (a * y)) = fun y ↦ a * sinh (a * y) := by simpa using hc 1
  have hd2 : iteratedDeriv 2 (fun y : ℂ ↦ cosh (a * y)) = fun y ↦ a ^ 2 * cosh (a * y) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hs]; ext y; ring
  have hd3 : iteratedDeriv 3 (fun y : ℂ ↦ cosh (a * y)) = fun y ↦ a ^ 3 * sinh (a * y) := by
    rw [iteratedDeriv_succ, hd2, hc]; ext y; ring
  have hd4 : iteratedDeriv 4 (fun y : ℂ ↦ cosh (a * y)) = fun y ↦ a ^ 4 * cosh (a * y) := by
    rw [iteratedDeriv_succ, hd3, hs]; ext y; ring
  exact ⟨by rw [hd1]; simp, by rw [hd2]; simp, by rw [hd3]; simp, by rw [hd4]; simp⟩

private lemma integral_cosh_div_id_mul_even {H δ : ℝ} (hδ₀ : 0 < δ) (hδH : δ < H) (z : ℂ)
    {ψ : ℂ → ℂ} (hψ_an : AnalyticAt ℂ ψ 0) (_ : ψ 0 = 0) (_ : deriv ψ 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ 0 ≠ 0) (hψ3 : iteratedDeriv 3 ψ 0 = 0) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hf_diff : DifferentiableOn ℂ (fun y ↦ cosh (2 * I * z * y) / (y * ψ y))
      ({y : ℂ | |y.im| < H} \ ({0} : Finset ℂ)))
    (hint : Integrable (fun t : ℝ ↦ cosh (2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) /
      (((t : ℂ) + (δ : ℂ) * I) * ψ ((t : ℂ) + (δ : ℂ) * I))))
    {C T₀ c : ℝ} (hc : 0 < c)
    (htail : ∀ t v : ℝ, T₀ ≤ |t| → v ∈ Icc (-δ) δ →
      ‖cosh (2 * I * z * ((t : ℂ) + (v : ℂ) * I)) /
        (((t : ℂ) + (v : ℂ) * I) * ψ ((t : ℂ) + (v : ℂ) * I))‖ ≤ C * Real.exp (-c * |t|)) :
    (∫ t : ℝ, cosh (2 * I * z * ((t : ℂ) + (δ : ℂ) * I)) /
      (((t : ℂ) + (δ : ℂ) * I) * ψ ((t : ℂ) + (δ : ℂ) * I))) =
      -(π : ℂ) * I * (-(4 * z ^ 2) / iteratedDeriv 2 ψ 0 -
        iteratedDeriv 4 ψ 0 / (6 * iteratedDeriv 2 ψ 0 ^ 2)) := by
  let f : ℂ → ℂ := fun y ↦ cosh (2 * I * z * y) / (y * ψ y)
  have heq (t : ℝ) : f ((t : ℂ) + ((-δ : ℝ) : ℂ) * I) = -f (((-t : ℝ) : ℂ) + (δ : ℂ) * I) := by
    dsimp only [f]
    rw [show (t : ℂ) + ((-δ : ℝ) : ℂ) * I = -(((-t : ℝ) : ℂ) + (δ : ℂ) * I) by push_cast; ring,
      mul_neg, cosh_neg, hψ_even, neg_mul, div_neg]
  have hint_neg : Integrable (fun t : ℝ ↦ f ((t : ℂ) + ((-δ : ℝ) : ℂ) * I)) :=
    (hint.comp_neg.neg).congr (Eventually.of_forall fun t ↦ by
      simpa [Pi.neg_apply] using (heq t).symm)
  let g : ℂ → ℂ := fun y ↦ cosh (2 * I * z * y)
  have hg_an : AnalyticAt ℂ g 0 := by dsimp [g]; fun_prop
  have hres := integral_strip_diff_eq_residue (by linarith : -H < -δ) (by linarith : -δ < δ)
    hδH ⟨by simpa using hδ₀, by simpa using hδ₀⟩ (hf_diff.mono fun y hy ↦ ⟨abs_lt.mpr hy.1, hy.2⟩)
    (hg_an.meromorphicAt.div (analyticAt_id.mul hψ_an).meromorphicAt) hint_neg hint hc htail
  have hbot : (∫ t : ℝ, f ((t : ℂ) + ((-δ : ℝ) : ℂ) * I)) =
      -∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * I) := by
    simp_rw [heq]; rw [integral_neg, integral_neg_eq_self (fun t : ℝ ↦ f ((t : ℂ) + (δ : ℂ) * I))]
  have hodd_int : (∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * I)) =
      -(π : ℂ) * I * TauCeti.Contour.residue f 0 := by
    rw [hbot] at hres; linear_combination -(1 / 2 : ℂ) * hres
  change (∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * I)) = _; rw [hodd_int]; congr 1
  obtain ⟨H', hH_an, hH0, hH_ne, hEq⟩ :=
    TauCeti.Contour.exists_analyticAt_pow_sub_mul_of_iteratedDeriv_eq_zero
      hψ_an (fun j hj ↦ by interval_cases j <;> simpa using ‹_›) hψ2
  have heq_smul : ψ =ᶠ[𝓝 0] fun y ↦ (y - 0) ^ 2 • H' y :=
    hEq.mono fun y hy ↦ by simpa [smul_eq_mul] using hy
  have hH1 : deriv H' 0 = 0 := by
    have hs := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 2 1
      (hH_an.contDiffAt (n := (3 : ℕ))) (a := 0)
    rw [← heq_smul.iteratedDeriv_eq 3, hψ3] at hs; simpa [iteratedDeriv_one] using hs.symm
  have hH2 : iteratedDeriv 2 H' 0 = iteratedDeriv 4 ψ 0 / 12 := by
    have hs := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 2 2
      (hH_an.contDiffAt (n := (4 : ℕ))) (a := 0)
    rw [← heq_smul.iteratedDeriv_eq 4, show ((2 + 2 : ℕ).factorial : ℂ) = 24 by norm_num,
      show ((2 : ℕ).factorial : ℂ) = 2 by norm_num, smul_eq_mul, smul_eq_mul] at hs
    linear_combination 2 * hs.symm
  have hhEq : ∀ᶠ y in 𝓝 0, y * ψ y = (y - 0) ^ 3 * H' y := hEq.mono fun y hy ↦ by rw [hy]; ring
  have hhEq_smul : (fun y ↦ y * ψ y) =ᶠ[𝓝 0] fun y ↦ (y - 0) ^ 3 • H' y :=
    hhEq.mono fun y hy ↦ by simpa [smul_eq_mul] using hy
  have hh3 : iteratedDeriv 3 (fun y ↦ y * ψ y) 0 ≠ 0 := by
    rw [hhEq_smul.iteratedDeriv_eq 3, TauCeti.iteratedDeriv_pow_sub_smul_self hH_an.contDiffAt,
      nsmul_eq_mul]; exact mul_ne_zero (by norm_num) hH_ne
  change TauCeti.Contour.residue (fun y ↦ g y / (y * ψ y)) 0 = _
  rw [TauCeti.Contour.residue_div_eq_of_eventuallyEq_pow_sub_mul (by decide : 1 ≤ 3) hg_an hH_an
    hh3 hhEq]
  have hgc := iteratedDeriv_cosh_mul_zero (2 * I * z)
  have hg2 : iteratedDeriv 2 g 0 = -4 * z ^ 2 := by
    dsimp [g]; rw [hgc.2.1]; ring_nf; rw [I_sq]; ring
  have hderiv_eq : deriv (fun y ↦ g y / H' y) =ᶠ[𝓝 0]
      fun y ↦ (deriv g y * H' y - g y * deriv H' y) / H' y ^ 2 := by
    filter_upwards [hH_an.eventually_analyticAt, hH_an.continuousAt.eventually_ne hH_ne]
      with y ha hn
    exact (((by fun_prop : Differentiable ℂ g) y).hasDerivAt.div
      ha.differentiableAt.hasDerivAt hn).deriv
  have hd_num : HasDerivAt (fun y ↦ deriv g y * H' y - g y * deriv H' y)
      (iteratedDeriv 2 g 0 * H' 0 - g 0 * iteratedDeriv 2 H' 0) 0 := by
    have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hg_an.deriv.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (deriv H') (iteratedDeriv 2 H' 0) 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hH_an.deriv.differentiableAt.hasDerivAt
    simpa [hgc.1, hH1] using (hd1.fun_mul hH_an.differentiableAt.hasDerivAt).fun_sub
      (hg_an.differentiableAt.hasDerivAt.fun_mul hd2)
  have hi2 : iteratedDeriv 2 (fun y ↦ g y / H' y) 0 =
      (iteratedDeriv 2 g 0 * H' 0 - g 0 * iteratedDeriv 2 H' 0) / H' 0 ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq,
      (hd_num.fun_div (hH_an.differentiableAt.hasDerivAt.fun_pow 2) (pow_ne_zero 2 hH_ne)).deriv,
      hH1]; field_simp [hH_ne]; ring
  rw [show (3 - 1 : ℕ) = 2 from rfl, show ((2 : ℕ).factorial : ℂ) = 2 by norm_num, hi2, hH0,
    show g 0 = 1 by simp [g], hg2, hH2]; field_simp [hψ2]; ring

/-- Reflection identity for `PaperLib.Complex.logQuantumDilog` on
`{z : ℂ | |z.im| < modularEta θ}`. -/
theorem logQuantumDilog_add_neg {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {z : ℂ}
    (hz : |z.im| < modularEta θ) :
    logQuantumDilog θ z + logQuantumDilog θ (-z) =
      π * I * z ^ 2 + π * I * modularCentralCharge θ := by
  have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ_lt := quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁
  have hδ_abs : |quantumDilogContourShift θ| < π * modularEta θ := by rwa [abs_of_pos hδpos]
  have hi1 := integrable_logQuantumDilogIntegrand hθ₀ hθ₁ hδpos.ne' hδ_abs hz
  have hi2 := integrable_logQuantumDilogIntegrand hθ₀ hθ₁ hδpos.ne' hδ_abs (z := -z)
    (by simpa using hz)
  rw [logQuantumDilog_def, logQuantumDilog_def, ← integral_add hi1 hi2]
  let b := modularBase θ; let ψ : ℂ → ℂ := fun y ↦ 2 * sinh (b * y) * sinh (b⁻¹ * y)
  have hsum_eq (y : ℂ) : logQuantumDilogIntegrand θ z y + logQuantumDilogIntegrand θ (-z) y =
      cosh (2 * I * z * y) / (y * ψ y) := by
    simp only [logQuantumDilogIntegrand_def, ψ, ← add_div]
    rw [show cexp (-2 * I * z * y) + cexp (-2 * I * (-z) * y) = 2 * cosh (2 * I * z * y) by
      rw [complex_cosh_eq, add_comm]; congr 2 <;> ring]; ring
  simp_rw [hsum_eq]; have hf_diff : DifferentiableOn ℂ (fun y ↦ cosh (2 * I * z * y) / (y * ψ y))
      ({y : ℂ | |y.im| < π * modularEta θ} \ ({0} : Finset ℂ)) := fun y ⟨hy, hy0⟩ ↦ by
    have hy0' : y ≠ 0 := by simpa using hy0
    have hs := sinh_base_and_inv_ne_zero_of_abs_im_lt hθ₀ hθ₁ hy0' hy
    exact (((by fun_prop : Differentiable ℂ (fun w ↦ cosh (2 * I * z * w))) y).div
      ((by fun_prop : Differentiable ℂ (fun w ↦ w * ψ w)) y)
      (mul_ne_zero hy0' (mul_ne_zero (mul_ne_zero two_ne_zero hs.1) hs.2))).differentiableWithinAt
  have hψ_eq : ψ = fun y ↦ cosh ((b + b⁻¹) * y) - cosh ((b - b⁻¹) * y) := by
    ext y; simp only [ψ]; rw [show (b + b⁻¹) * y = b * y + b⁻¹ * y by ring,
      show (b - b⁻¹) * y = b * y - b⁻¹ * y by ring, cosh_add, cosh_sub]; ring
  have hc1 := iteratedDeriv_cosh_mul_zero (b + b⁻¹)
  have hc2 := iteratedDeriv_cosh_mul_zero (b - b⁻¹); have hb := modularBase_mul_inv θ
  have hd (n : ℕ) : iteratedDeriv n ψ 0 = iteratedDeriv n (fun y ↦ cosh ((b + b⁻¹) * y)) 0 -
      iteratedDeriv n (fun y ↦ cosh ((b - b⁻¹) * y)) 0 := by
    rw [hψ_eq]; exact iteratedDeriv_fun_sub (by fun_prop : ContDiff ℂ n _).contDiffAt
      (by fun_prop : ContDiff ℂ n _).contDiffAt
  have hψ1 : deriv ψ 0 = 0 := by
    rw [← iteratedDeriv_one, hd 1, iteratedDeriv_one, iteratedDeriv_one, hc1.1, hc2.1, sub_self]
  have hψ2 : iteratedDeriv 2 ψ 0 = 4 := by rw [hd 2, hc1.2.1, hc2.2.1]; linear_combination 4 * hb
  have hψ3 : iteratedDeriv 3 ψ 0 = 0 := by rw [hd 3, hc1.2.2.1, hc2.2.2.1, sub_self]
  have hψ4 : iteratedDeriv 4 ψ 0 = 8 * (b ^ 2 + b⁻¹ ^ 2) := by
    rw [hd 4, hc1.2.2.2, hc2.2.2.2]; linear_combination 8 * (b ^ 2 + b⁻¹ ^ 2) * hb
  obtain ⟨T₀, _, hk⟩ := norm_qdKernel_le (θ := θ) (V := quantumDilogContourShift θ) hθ₀ hθ₁
  rw [integral_cosh_div_id_mul_even hδpos hδ_lt z (by dsimp [ψ]; fun_prop) (by simp [ψ]) hψ1
    (by rw [hψ2]; norm_num) hψ3 (fun y ↦ by simp only [ψ, mul_neg, sinh_neg]; ring) hf_diff
    ((hi1.add hi2).congr (Eventually.of_forall fun t ↦ hsum_eq _))
    (T₀ := T₀) (C := 4 * Real.exp (2 * |z.re| * quantumDilogContourShift θ))
    (by linarith : 0 < 2 * (modularEta θ - |z.im|)) fun t v ht hv ↦ by
      rw [← hsum_eq ((t : ℂ) + (v : ℂ) * I), qdIntegrand_eq_mul, qdIntegrand_eq_mul]
      have hv' : |v| ≤ quantumDilogContourShift θ := abs_le.mpr hv
      have hbd (w : ℂ) (hwre : |w.re| ≤ |z.re|) (hwim : |w.im| ≤ |z.im|) :
          ‖cexp (-2 * I * w * ((t : ℂ) + (v : ℂ) * I)) * qdKernel θ v t‖ ≤
            2 * Real.exp (2 * |z.re| * quantumDilogContourShift θ) *
              Real.exp (-(2 * (modularEta θ - |z.im|)) * |t|) := by
        rw [norm_mul]; have hre_exp : Real.exp (2 * |w.re| * quantumDilogContourShift θ) ≤
            Real.exp (2 * |z.re| * quantumDilogContourShift θ) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwre zero_le_two) hδpos.le)
        refine (mul_le_mul ((norm_cexp_neg_two_mul_I_le hwim t hv').trans
          (mul_le_mul_of_nonneg_right hre_exp (Real.exp_pos _).le)) (hk t v ht hv')
          (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [neg_mul (2 * _), ← exp_tail_mul |z.im| (modularEta θ) t]; ring
      exact (norm_add_le _ _).trans ((add_le_add (hbd z le_rfl le_rfl)
        (hbd (-z) (by simp) (by simp))).trans_eq (by ring))]
  rw [hψ2, hψ4, ofReal_modularCentralCharge]; ring

/-- Evaluation of `PaperLib.Complex.logQuantumDilog` at `z = 0`. -/
theorem logQuantumDilog_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    logQuantumDilog θ 0 = π * I * modularCentralCharge θ / 2 := by
  have h := logQuantumDilog_add_neg hθ₀ hθ₁ (z := 0) (by simpa using modularEta_pos hθ₀ hθ₁)
  rw [neg_zero] at h; linear_combination (1 / 2 : ℂ) * h

/-- Double quantum dilogarithm sum identity on `{z : ℂ | |z.im| < modularEta θ}`. -/
theorem logDoubleQuantumDilog_shift_add {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {z : ℂ}
    (hz : |z.im| < modularEta θ) :
    logDoubleQuantumDilog θ (z + I * (modularEta θ : ℂ)) +
        logDoubleQuantumDilog θ (z - I * (modularEta θ : ℂ)) =
      logQuantumDilog θ z := by
  have hη := modularEta_pos hθ₀ hθ₁; have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ_abs : |quantumDilogContourShift θ| < min (π * modularEta θ) (π / (4 * modularEta θ)) :=
    (abs_of_pos hδpos).symm ▸ lt_min (quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁)
      (quantumDilogContourShift_lt_pi_div_four_eta hθ₀ hθ₁)
  have hz1 : |(z + I * (modularEta θ : ℂ)).im| < 2 * modularEta θ := by
    have := abs_lt.mp hz; simpa [add_im] using abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz2 : |(z - I * (modularEta θ : ℂ)).im| < 2 * modularEta θ := by
    have := abs_lt.mp hz; simpa [sub_im] using abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [logDoubleQuantumDilog_def, logDoubleQuantumDilog_def,
    ← integral_add (integrable_logDoubleQuantumDilogIntegrand hθ₀ hθ₁ hδpos.ne' hδ_abs hz1)
      (integrable_logDoubleQuantumDilogIntegrand hθ₀ hθ₁ hδpos.ne' hδ_abs hz2),
    logQuantumDilog_def]
  congr 1; ext t; set y : ℂ := (t : ℂ) + (quantumDilogContourShift θ : ℂ) * I
  have hc := cosh_two_eta_ne_zero_of_abs_im_lt hθ₀ hθ₁ (y := y)
    (by simpa [y, abs_of_pos hδpos] using lt_of_lt_of_le hδ_abs (min_le_right _ _))
  simp only [logDoubleQuantumDilogIntegrand_def, logQuantumDilogIntegrand_def]
  have he1 : -2 * I * (z + I * (modularEta θ : ℂ)) * y =
      -2 * I * z * y + 2 * (modularEta θ : ℂ) * y := by ring_nf; rw [I_sq]; ring
  have he2 : -2 * I * (z - I * (modularEta θ : ℂ)) * y =
      -2 * I * z * y + -(2 * (modularEta θ : ℂ) * y) := by ring_nf; rw [I_sq]; ring
  have hexp : cexp (-2 * I * (z + I * (modularEta θ : ℂ)) * y) +
      cexp (-2 * I * (z - I * (modularEta θ : ℂ)) * y) =
      cosh (2 * (modularEta θ : ℂ) * y) * 2 * cexp (-2 * I * z * y) := by
    rw [Complex.cosh, he1, he2, exp_add, exp_add]; ring
  have hden : 8 * cosh (2 * (modularEta θ : ℂ) * y) * sinh (modularBase θ * y) *
      sinh ((modularBase θ)⁻¹ * y) * y = cosh (2 * (modularEta θ : ℂ) * y) * 2 *
        (4 * sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y) := by ring
  rw [← add_div, hexp, hden, mul_div_mul_left _ _ (mul_ne_zero hc two_ne_zero)]

private lemma integrable_sech_mul_logQuantumDilog_prod {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {z : ℂ} (hz : |z.im| < modularEta θ) :
    Integrable (Function.uncurry fun t s : ℝ ↦ (Real.sechFourierKernel (modularEta θ) t : ℂ) *
        (cexp (-2 * I * (z - (t : ℂ)) * ((s : ℂ) + (quantumDilogContourShift θ : ℂ) * I)) *
          qdKernel θ (quantumDilogContourShift θ) s)) (volume.prod volume) := by
  have hη := modularEta_pos hθ₀ hθ₁; set η := modularEta θ; set δ := quantumDilogContourShift θ
  have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ_4 := quantumDilogContourShift_lt_pi_div_four_eta hθ₀ hθ₁; have hδ_abs : |δ| < π * η :=
    (abs_of_pos hδpos).symm ▸ quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁
  obtain ⟨_, _, htail⟩ := norm_qdKernel_le (θ := θ) (V := |δ|) hθ₀ hθ₁
  obtain ⟨C', _, hK'⟩ := global_exp_tail_of_cont (continuous_qdKernel hθ₀ hθ₁ hδpos.ne' hδ_abs)
    hη.le (fun s hs ↦ htail s δ hs le_rfl)
  have hF_cont : Continuous (Function.uncurry fun t s : ℝ ↦ (Real.sechFourierKernel η t : ℂ) *
      (cexp (-2 * I * (z - (t : ℂ)) * ((s : ℂ) + (δ : ℂ) * I)) * qdKernel θ δ s)) :=
    ((continuous_ofReal.comp (Real.continuous_sechFourierKernel hη.ne')).comp continuous_fst).mul
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-2 * I * (z - (p.1 : ℂ)) *
        ((p.2 : ℂ) + (δ : ℂ) * I))).mul ((continuous_qdKernel hθ₀ hθ₁ hδpos.ne' hδ_abs).comp
        continuous_snd))
  have hrate : 0 < π / (2 * η) - 2 * δ := by linarith [show π / (2 * η) = 2 * (π / (4 * η)) by ring]
  refine (((TauCeti.integrable_exp_neg_mul_abs hrate).mul_prod (TauCeti.integrable_exp_neg_mul_abs
    (by linarith : 0 < 2 * (η - |z.im|)))).const_mul ((2 * η)⁻¹ * Real.exp (2 * |z.re| * δ) *
      C')).mono' hF_cont.aestronglyMeasurable ?_
  filter_upwards with ⟨t, s⟩; rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.sechFourierKernel_nonneg hη.le t)]
  have hsec := Real.norm_sechFourierKernel_le hη t
  rw [Real.norm_of_nonneg (Real.sechFourierKernel_pos hη t).le] at hsec
  have hce := norm_cexp_neg_two_mul_I_le (z := z - (t : ℂ)) (by simpa using le_rfl) s
    (by rw [abs_of_pos hδpos] : |δ| ≤ δ)
  have hre_exp : Real.exp (2 * |(z - (t : ℂ)).re| * δ) ≤
      Real.exp (2 * |z.re| * δ) * Real.exp (2 * δ * |t|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hre : |(z - (t : ℂ)).re| ≤ |z.re| + |t| := by simpa [sub_re] using abs_sub z.re t
    nlinarith [hδpos.le]
  have ht_exp : Real.exp (-π * |t| / (2 * η)) * Real.exp (2 * δ * |t|) =
      Real.exp (-((π / (2 * η) - 2 * δ) * |t|)) := by rw [← Real.exp_add]; congr 1; ring
  exact (mul_le_mul hsec (mul_le_mul (hce.trans (mul_le_mul_of_nonneg_right hre_exp
    (Real.exp_pos _).le)) (hK' s) (norm_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans_eq (by rw [← ht_exp, ← exp_tail_mul |z.im| η s]; ring)

private lemma integrable_sechFourierKernel_mul_logQuantumDilog {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < π / 2) {z : ℂ} (hz : |z.im| < modularEta θ) : Integrable (fun t : ℝ ↦
      (Real.sechFourierKernel (modularEta θ) t : ℂ) * logQuantumDilog θ (z - (t : ℂ))) := by
  refine (integrable_sech_mul_logQuantumDilog_prod hθ₀ hθ₁ hz).integral_prod_left.congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [logQuantumDilog_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [qdIntegrand_eq_mul])

/-- Secant convolution identity on `|z.im| < modularEta θ`. -/
theorem integral_sechFourierKernel_mul_logQuantumDilog {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {z : ℂ} (hz : |z.im| < modularEta θ) :
    ∫ t : ℝ, (Real.sechFourierKernel (modularEta θ) t : ℂ) * logQuantumDilog θ (z - (t : ℂ)) =
      logDoubleQuantumDilog θ z := by
  have hη := modularEta_pos hθ₀ hθ₁; set η := modularEta θ; set δ := quantumDilogContourShift θ
  have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ_4 := quantumDilogContourShift_lt_pi_div_four_eta hθ₀ hθ₁
  let F : ℝ → ℝ → ℂ := fun t s ↦ (Real.sechFourierKernel η t : ℂ) *
    (cexp (-2 * I * (z - (t : ℂ)) * ((s : ℂ) + (δ : ℂ) * I)) * qdKernel θ δ s)
  rw [show (∫ t : ℝ, (Real.sechFourierKernel η t : ℂ) * logQuantumDilog θ (z - (t : ℂ))) =
      ∫ t : ℝ, ∫ s : ℝ, F t s from integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only; rw [logQuantumDilog_def, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by
          dsimp [F]; rw [qdIntegrand_eq_mul])),
    integral_integral_swap (integrable_sech_mul_logQuantumDilog_prod hθ₀ hθ₁ hz),
    logDoubleQuantumDilog_def]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_); dsimp only
  set y : ℂ := (s : ℂ) + (δ : ℂ) * I
  have hpull : (∫ t : ℝ, F t s) = (cexp (-2 * I * z * y) * qdKernel θ δ s) *
      ∫ t : ℝ, (Real.sechFourierKernel η t : ℂ) * cexp (2 * I * y * (t : ℂ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]
    rw [show -2 * I * (z - (t : ℂ)) * y = -2 * I * z * y + 2 * I * y * (t : ℂ) by ring, exp_add]
    ring
  have hint_t : (∫ t : ℝ, (Real.sechFourierKernel η t : ℂ) * cexp (2 * I * y * (t : ℂ))) =
      (2 * cosh (2 * (η : ℂ) * y))⁻¹ := by
    have hz' : |(-(y / (π : ℂ))).im| < (4 * η)⁻¹ := by
      have him : (-(y / (π : ℂ))).im = -δ / π := by simp [y, div_eq_mul_inv]
      rw [him, abs_div, abs_neg, abs_of_pos hδpos, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
      linarith [hδ_4, show (4 * η)⁻¹ * π = π / (4 * η) by ring]
    have hfour := Complex.integral_cexp_div_two_mul_cosh (by positivity : 0 < (4 * η)⁻¹) hz'
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hηc : (η : ℂ) ≠ 0 := ofReal_ne_zero.mpr hη.ne'
    have heq_in : (∫ t : ℝ, (Real.sechFourierKernel η t : ℂ) * cexp (2 * I * y * (t : ℂ))) =
        (2 * (η : ℂ))⁻¹ * ∫ t : ℝ, cexp (-2 * (π : ℂ) * I * (-(y / (π : ℂ))) * (t : ℂ)) /
          (2 * cosh (2 * (π : ℂ) * (((4 * η)⁻¹ : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
      have hexp_arg :
          2 * I * y * (t : ℂ) = -2 * (π : ℂ) * I * (-(y / (π : ℂ))) * (t : ℂ) := by
        field_simp [hpi]
      have hcosh0 : cosh (2 * (π : ℂ) * (4 * (η : ℂ))⁻¹ * (t : ℂ)) ≠ 0 := by
        rw [show 2 * (π : ℂ) * (4 * (η : ℂ))⁻¹ * (t : ℂ) = ((2 * π * (4 * η)⁻¹ * t : ℝ) : ℂ) by
          push_cast; ring, ← ofReal_cosh, ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
      rw [Real.sechFourierKernel_def, show Real.pi * t / (2 * η) = 2 * π * (4 * η)⁻¹ * t by ring]
      simp only [ofReal_inv, ofReal_mul, ofReal_ofNat, ofReal_cosh]
      rw [hexp_arg]; field_simp [hηc, hcosh0]; ring
    rw [heq_in, hfour, sechFourierKernel_def]; simp only [ofReal_inv, ofReal_mul, ofReal_ofNat]
    rw [show (π : ℂ) * (-(y / (π : ℂ))) / (2 * (4 * (η : ℂ))⁻¹) = -(2 * (η : ℂ) * y) by
        field_simp [hpi, hηc]; ring, cosh_neg]
    have hc := cosh_two_eta_ne_zero_of_abs_im_lt hθ₀ hθ₁
      (by simpa [y, δ, abs_of_pos hδpos] using hδ_4 : |y.im| < π / (4 * modularEta θ))
    field_simp [hηc, hc]
  rw [hpull, hint_t, dqdIntegrand_eq_mul, mul_assoc, qdKernel, dqdKernel, ← mul_inv]; congr 2; ring

private lemma convex_strip (r : ℝ) : Convex ℝ {w : ℂ | |w.im| < r} := fun u hu v hv a b ha hb h ↦ by
  obtain ⟨hu1, hu2⟩ := abs_lt.mp (show |u.im| < r from hu)
  obtain ⟨hv1, hv2⟩ := abs_lt.mp (show |v.im| < r from hv)
  change |(a • u + b • v).im| < r
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | _
  · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact abs_lt.mpr ⟨hv1, hv2⟩
  · exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Reflection identity for `PaperLib.Complex.logDoubleQuantumDilog` on
`{z : ℂ | |z.im| < 2 * modularEta θ}`. -/
theorem logDoubleQuantumDilog_add_neg {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {z : ℂ}
    (hz : |z.im| < 2 * modularEta θ) :
    logDoubleQuantumDilog θ z + logDoubleQuantumDilog θ (-z) =
      (π * I / 2) * z ^ 2 + 2 * π * I * modularCentralCharge θ + π * I / 4 := by
  have hη := modularEta_pos hθ₀ hθ₁; set η := modularEta θ; have hstrip : ∀ w : ℂ, |w.im| < η →
      logDoubleQuantumDilog θ w + logDoubleQuantumDilog θ (-w) =
        (π * I / 2) * w ^ 2 + 2 * π * I * modularCentralCharge θ + π * I / 4 := fun w hw ↦ by
    have hw' : |(-w).im| < η := by simpa using hw
    have hneg_w (t : ℝ) : (Real.sechFourierKernel η (-t) : ℂ) *
          logQuantumDilog θ (-w - ((-t : ℝ) : ℂ)) =
        (Real.sechFourierKernel η t : ℂ) * logQuantumDilog θ (-(w - (t : ℂ))) := by
      rw [Real.sechFourierKernel_neg]; congr 2; push_cast; ring
    have hi1 := integrable_sechFourierKernel_mul_logQuantumDilog hθ₀ hθ₁ hw
    have hi2 : Integrable (fun t : ℝ ↦
        (Real.sechFourierKernel η t : ℂ) * logQuantumDilog θ (-(w - (t : ℂ)))) :=
      ((integrable_sechFourierKernel_mul_logQuantumDilog hθ₀ hθ₁ hw').comp_neg).congr
        (Eventually.of_forall hneg_w)
    have h2 : logDoubleQuantumDilog θ (-w) =
        ∫ t : ℝ, (Real.sechFourierKernel η t : ℂ) * logQuantumDilog θ (-(w - (t : ℂ))) := by
      rw [← integral_sechFourierKernel_mul_logQuantumDilog hθ₀ hθ₁ hw', ← integral_neg_eq_self]
      exact integral_congr_ae (Eventually.of_forall hneg_w)
    rw [← integral_sechFourierKernel_mul_logQuantumDilog hθ₀ hθ₁ hw, h2, ← integral_add hi1 hi2]
    have hpt : (fun t : ℝ ↦ (Real.sechFourierKernel η t : ℂ) * logQuantumDilog θ (w - (t : ℂ)) +
        (Real.sechFourierKernel η t : ℂ) * logQuantumDilog θ (-(w - (t : ℂ)))) = fun t : ℝ ↦
          (π * I * w ^ 2 + π * I * modularCentralCharge θ) * (Real.sechFourierKernel η t : ℂ) +
          (-2 * π * I * w) * ((t * Real.sechFourierKernel η t : ℝ) : ℂ) +
          (π * I) * ((t ^ 2 * Real.sechFourierKernel η t : ℝ) : ℂ) := by
      ext t; rw [← mul_add, logQuantumDilog_add_neg hθ₀ hθ₁ (by simpa using hw)]; push_cast; ring
    have i0 : Integrable (fun t : ℝ ↦ (π * I * w ^ 2 + π * I * modularCentralCharge θ) *
        (Real.sechFourierKernel η t : ℂ)) :=
      (Real.integrable_sechFourierKernel hη).ofReal.const_mul _
    have i1 : Integrable (fun t : ℝ ↦ (-2 * π * I * w) *
        ((t * Real.sechFourierKernel η t : ℝ) : ℂ)) :=
      (Real.integrable_mul_sechFourierKernel hη).ofReal.const_mul _
    have i2 : Integrable (fun t : ℝ ↦ (π * I) * ((t ^ 2 * Real.sechFourierKernel η t : ℝ) : ℂ)) :=
      (Real.integrable_sq_mul_sechFourierKernel hη).ofReal.const_mul _
    have i01 : Integrable (fun t : ℝ ↦ (π * I * w ^ 2 + π * I * modularCentralCharge θ) *
        (Real.sechFourierKernel η t : ℂ) + (-2 * π * I * w) *
        ((t * Real.sechFourierKernel η t : ℝ) : ℂ)) := i0.add i1
    have hof (f : ℝ → ℝ) : (∫ t : ℝ, (f t : ℂ)) = ((∫ t : ℝ, f t : ℝ) : ℂ) := integral_ofReal
    rw [hpt, integral_add i01 i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
      integral_const_mul, hof, hof, hof, Real.integral_sechFourierKernel hη,
      Real.integral_mul_sechFourierKernel η, Real.integral_sq_mul_sechFourierKernel hη]
    have hcs : η ^ 2 + modularSigma θ ^ 2 = 1 := by
      simp [η, modularEta, modularSigma, Real.cos_sq_add_sin_sq]
    have hrelc' : ((η ^ 2 / 2 + modularCentralCharge θ / 2 : ℝ) : ℂ) =
        ((2 * modularCentralCharge θ + 1 / 4 : ℝ) : ℂ) := congrArg ((↑) : ℝ → ℂ) <| by
      linarith [show modularCentralCharge θ = (η ^ 2 - modularSigma θ ^ 2) / 6 from rfl, hcs]
    push_cast at hrelc' ⊢; linear_combination (π * I) * hrelc'
  let U : Set ℂ := {w : ℂ | |w.im| < 2 * η}; have han := analyticOnNhd_logDoubleQuantumDilog hθ₀ hθ₁
  have hLHS : AnalyticOnNhd ℂ
      (fun w ↦ logDoubleQuantumDilog θ w + logDoubleQuantumDilog θ (-w)) U :=
    han.add (han.comp (analyticOnNhd_id.neg) fun w hw ↦ by simpa [U] using hw)
  have hRHS : AnalyticOnNhd ℂ
      (fun w ↦ (π * I / 2) * w ^ 2 + 2 * π * I * modularCentralCharge θ + π * I / 4) U :=
    (by fun_prop : Differentiable ℂ _).differentiableOn.analyticOnNhd
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
  exact (hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS (convex_strip (2 * η)).isPreconnected
    (show (0 : ℂ) ∈ U by simpa [U] using hη)
    (Eventually.mono ((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds
      (by simpa using hη)) hstrip)) hz

/-- Evaluation of `PaperLib.Complex.logDoubleQuantumDilog` at `z = 0`. -/
theorem logDoubleQuantumDilog_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    logDoubleQuantumDilog θ 0 = π * I * modularCentralCharge θ + π * I / 8 := by
  have h := logDoubleQuantumDilog_add_neg hθ₀ hθ₁ (z := 0) (by simpa using modularEta_pos hθ₀ hθ₁)
  rw [neg_zero] at h; linear_combination (1 / 2 : ℂ) * h

/-- Boundary limit of the secant convolution from `{|z.im| < modularEta θ}` to
`x + I * modularEta θ`. -/
theorem tendsto_integral_sechFourierKernel_mul_logQuantumDilog_shift {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) (x : ℝ) :
    Tendsto (fun r : ℝ ↦ ∫ t : ℝ, (Real.sechFourierKernel (modularEta θ) t : ℂ) *
        logQuantumDilog θ ((x : ℂ) + (r : ℂ) * I - (t : ℂ)))
      (𝓝[<] modularEta θ) (𝓝 (logDoubleQuantumDilog θ ((x : ℂ) + (modularEta θ : ℂ) * I))) := by
  have hη := modularEta_pos hθ₀ hθ₁
  have hcont : ContinuousAt (logDoubleQuantumDilog θ) ((x : ℂ) + (modularEta θ : ℂ) * I) :=
    (differentiableOn_logDoubleQuantumDilog hθ₀ hθ₁).continuousOn.continuousAt
      ((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds
        (by simp [abs_of_pos hη]; linarith))
  refine (hcont.tendsto.comp ((continuous_const.add (continuous_ofReal.mul
    continuous_const)).tendsto (modularEta θ) |>.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hη] with r hr
  exact (integral_sechFourierKernel_mul_logQuantumDilog hθ₀ hθ₁
    (by simpa [abs_of_pos hr.1] using hr.2)).symm

/-- Schwarz-reflection symmetry of `PaperLib.Complex.logQuantumDilog θ`:
`star (logQuantumDilog θ (star z)) = -logQuantumDilog θ z`. -/
theorem star_logQuantumDilog_star (θ : ℝ) (z : ℂ) :
    star (logQuantumDilog θ (star z)) = -logQuantumDilog θ z := by
  rw [logQuantumDilog_def, logQuantumDilog_def, star_def, ← integral_conj, ← integral_neg,
    ← integral_neg_eq_self (fun t : ℝ ↦
      -(logQuantumDilogIntegrand θ z ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I)))]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  set δ := quantumDilogContourShift θ
  have hy : starRingEnd ℂ ((t : ℂ) + (δ : ℂ) * I) = -(((-t : ℝ) : ℂ) + (δ : ℂ) * I) := by
    simp only [map_add, map_mul, conj_ofReal, conj_I]; push_cast; ring
  have hs (α : ℂ) : starRingEnd ℂ (sinh (α * ((t : ℂ) + (δ : ℂ) * I))) =
      -sinh (star α * (((-t : ℝ) : ℂ) + (δ : ℂ) * I)) := by
    rw [← Complex.sinh_conj, map_mul, hy, mul_neg, sinh_neg, star_def]
  have hs1 := hs (modularBase θ); rw [star_modularBase] at hs1
  have hs2 := hs ((modularBase θ)⁻¹); rw [star_inv₀, star_modularBase, inv_inv] at hs2
  simp only [logQuantumDilogIntegrand_def, map_div₀, map_mul, map_ofNat]
  rw [← exp_conj, map_mul, map_mul, map_mul, map_neg, map_ofNat, conj_I, conj_conj, hy, hs1, hs2,
    show -2 * -I * z * -(((-t : ℝ) : ℂ) + (δ : ℂ) * I) =
      -2 * I * z * (((-t : ℝ) : ℂ) + (δ : ℂ) * I) by ring]
  simp only [neg_mul, mul_neg]; rw [neg_neg, div_neg]; congr 1; ring

/-- On the real axis, `PaperLib.Complex.logQuantumDilog θ x` is purely imaginary (`re = 0`). -/
@[simp, grind =]
theorem logQuantumDilog_ofReal_re (θ : ℝ) (x : ℝ) : (logQuantumDilog θ (x : ℂ)).re = 0 := by
  have h := star_logQuantumDilog_star θ (x : ℂ); rw [star_def, conj_ofReal] at h
  have hre := congrArg Complex.re h; simp only [conj_re, neg_re] at hre; linarith

private lemma integral_cexp_div_sinh_strip {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {α β : ℂ} (hα : ‖α‖ = 1) (hαre : α.re = modularEta θ) (hαβ : α * β = 1)
    {w : ℂ} (hw : |w.im| < modularEta θ / 2) :
    (∫ t : ℝ, I * cexp (-2 * I * w * ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I)) /
        sinh (β * ((t : ℂ) + (quantumDilogContourShift θ : ℂ) * I))) =
      2 * π * α * cexp (2 * π * α * w) / (1 + cexp (2 * π * α * w)) := by
  have hη := modularEta_pos hθ₀ hθ₁; set δ := quantumDilogContourShift θ
  have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ_lt := quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁
  have hβ : β = star α := mul_left_cancel₀ (norm_pos_iff.mp (hα ▸ zero_lt_one))
    (by rw [hαβ, mul_comm α (star α), star_def, conj_mul', hα]; norm_num)
  have hβre : β.re = modularEta θ := by rw [hβ, star_def, conj_re, hαre]
  let g : ℂ → ℂ := fun y ↦ I * cexp (-2 * I * w * y) / sinh (β * y); let p : ℂ := π * I * α
  let V₀ : ℝ := |β.im| * (δ + π * modularEta θ); let T₀ : ℝ := max 1 ((1 + V₀) / modularEta θ)
  let Cg : ℝ := 4 * Real.exp (V₀ + 2 * |w.re| * (δ + π * modularEta θ))
  let cg : ℝ := modularEta θ - 2 * |w.im|
  have hcg : 0 < cg := by dsimp [cg]; linarith [abs_lt.mp hw]
  have hg_tail : ∀ t v : ℝ, T₀ ≤ |t| → v ∈ Icc δ (δ + π * modularEta θ) →
      ‖g ((t : ℂ) + (v : ℂ) * I)‖ ≤ Cg * Real.exp (-cg * |t|) := fun t v ht hv ↦ by
    have h3 : |β.im * v| ≤ V₀ := (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) (abs_nonneg _))
    have hsub : modularEta θ * |t| - V₀ ≤ |β.re * t - β.im * v| := by
      have h4 := abs_sub_abs_le_abs_sub (β.re * t) (β.im * v)
      rw [abs_mul, hβre, abs_of_pos hη] at h4; rw [hβre]; linarith
    have htv : 1 ≤ |β.re * t - β.im * v| := by
      linarith [(div_le_iff₀ hη).mp ((le_max_right _ _).trans ht)]
    have hexp1 : Real.exp (-V₀) * Real.exp (modularEta θ * |t|) ≤
        Real.exp |β.re * t - β.im * v| := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hden : Real.exp (-V₀) / 4 * Real.exp (modularEta θ * |t|) ≤
        ‖sinh (β * ((t : ℂ) + (v : ℂ) * I))‖ := by
      have hsh := abs_sinh_re_le_norm_sinh (β * ((t : ℂ) + (v : ℂ) * I))
      rw [show (β * ((t : ℂ) + (v : ℂ) * I)).re = β.re * t - β.im * v by
        simp [mul_add]; ring] at hsh
      exact ((div_le_div_of_nonneg_right hexp1 (by norm_num)).trans
        ((exp_abs_div_four_le_abs_sinh htv).trans hsh)).trans_eq' (by ring)
    have hnum := norm_cexp_neg_two_mul_I_le (z := w) le_rfl t
      (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)
    dsimp only [g]; rw [norm_div, norm_mul, norm_I, one_mul]
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_div, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg, neg_neg]
    simp only [Cg, cg]; rw [mul_mul_mul_comm (Real.exp (2 * |w.re| * _)),
      mul_comm _ (4 * Real.exp V₀), mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  let U : Set ℂ := {y : ℂ | 0 < y.im ∧ y.im < 2 * π * modularEta θ}
  have hsinh_ne : ∀ y ∈ U, y ≠ p → sinh (β * y) ≠ 0 := fun y hy hyp h0 ↦ by
    obtain ⟨k, hk⟩ := sinh_eq_zero_iff_exists_int.mp h0
    have h1 := congrArg (α * ·) hk; rw [← mul_assoc, hαβ, one_mul] at h1
    have him : y.im = k * (π * modularEta θ) := by rw [h1]; simp [mul_assoc, hαre]; ring
    have hk_gt : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left (him ▸ hy.1) (by positivity)
    have hk_lt : k < (2 : ℤ) := by
      exact_mod_cast (by nlinarith [hy.2, mul_pos Real.pi_pos hη] : (k : ℝ) < 2)
    have hk1 : k = 1 := by omega
    apply hyp; rw [h1, hk1]; simp [p]; ring
  have hg_diff : DifferentiableOn ℂ g (U \ ({p} : Finset ℂ)) := fun y ⟨hy, hyp⟩ ↦
    (((by fun_prop : Differentiable ℂ (fun u ↦ I * cexp (-2 * I * w * u))) y).div
      ((by fun_prop : Differentiable ℂ (fun u ↦ sinh (β * u))) y)
      (hsinh_ne y hy (by simpa using hyp))).differentiableWithinAt
  have hg_mero : MeromorphicAt g p :=
    ((by fun_prop : AnalyticAt ℂ (fun u ↦ I * cexp (-2 * I * w * u)) p).meromorphicAt).div
      ((by fun_prop : AnalyticAt ℂ (fun u ↦ sinh (β * u)) p).meromorphicAt)
  have hp_val : β * p = π * I := by
    dsimp [p]; rw [← mul_assoc, mul_comm β (π * I), mul_assoc, mul_comm β α, hαβ, mul_one]
  have hden0 : sinh (β * p) = 0 := by rw [hp_val, ← zero_add (π * I), sinh_add_pi_mul_I]; simp
  have hden_deriv : deriv (fun y : ℂ ↦ sinh (β * y)) p = -β := by
    have hd : HasDerivAt (fun y : ℂ ↦ sinh (β * y)) (cosh (β * p) * β) p :=
      (hasDerivAt_sinh (β * p)).comp p (by simpa using (hasDerivAt_id p).const_mul β)
    rw [hd.deriv, hp_val, ← zero_add (π * I), cosh_add_pi_mul_I, cosh_zero]; ring
  have hβ0 : β ≠ 0 := fun h0 ↦ hη.ne' (by simpa [h0] using hβre.symm)
  have hres_p : TauCeti.Contour.residue g p = -I * α * cexp (2 * π * α * w) := by
    have hr := TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
      (g := fun y ↦ I * cexp (-2 * I * w * y)) (h := fun y ↦ sinh (β * y)) (z₀ := p)
      (by fun_prop) (by fun_prop) hden0 (by rw [hden_deriv]; exact neg_ne_zero.mpr hβ0)
    change TauCeti.Contour.residue (fun y ↦ I * cexp (-2 * I * w * y) / sinh (β * y)) p = _
    rw [hr, hden_deriv, show -2 * I * w * p = 2 * π * α * w by dsimp [p]; ring_nf; rw [I_sq]; ring,
      div_neg, div_eq_mul_inv, inv_eq_of_mul_eq_one_left hαβ]; ring
  have hp_im : p.im = π * modularEta θ := by dsimp [p]; simp [mul_assoc, hαre]
  have hint_v (v : ℝ) (hv : v ∈ Icc δ (δ + π * modularEta θ)) (hvp : v ≠ π * modularEta θ) :
      Integrable (fun t : ℝ ↦ g ((t : ℂ) + (v : ℂ) * I)) := by
    have hcont : Continuous (fun t : ℝ ↦ g ((t : ℂ) + (v : ℂ) * I)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t ↦
        hsinh_ne _ ⟨by simpa using by linarith [hv.1], by simpa using by linarith [hv.2]⟩
          (fun h0 ↦ hvp (by simpa [hp_im] using congrArg Complex.im h0))
    obtain ⟨C', _, hG⟩ := global_exp_tail_of_cont hcont (M := cg / 2) (by positivity)
      (fun t ht ↦ (hg_tail t v ht hv).trans_eq (by ring_nf))
    exact ((TauCeti.integrable_exp_neg_mul_abs hcg).const_mul C').mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (hG t).trans_eq (by ring_nf))
  have htop_shift : (∫ t : ℝ, g ((t : ℂ) + ((δ + π * modularEta θ : ℝ) : ℂ) * I)) =
      -cexp (2 * π * α * w) * ∫ t : ℝ, g ((t : ℂ) + (δ : ℂ) * I) := by
    rw [← integral_sub_right_eq_self (fun t : ℝ ↦
        g ((t : ℂ) + ((δ + π * modularEta θ : ℝ) : ℂ) * I)) (π * α.im), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only [g]
    rw [show ((t - π * α.im : ℝ) : ℂ) + ((δ + π * modularEta θ : ℝ) : ℂ) * I =
        ((t : ℂ) + (δ : ℂ) * I) + p by apply Complex.ext <;> simp [p, hαre]; ring,
      show sinh (β * (((t : ℂ) + (δ : ℂ) * I) + p)) = -sinh (β * ((t : ℂ) + (δ : ℂ) * I)) by
        rw [mul_add, hp_val, sinh_add_pi_mul_I],
      show cexp (-2 * I * w * (((t : ℂ) + (δ : ℂ) * I) + p)) =
        cexp (2 * π * α * w) * cexp (-2 * I * w * ((t : ℂ) + (δ : ℂ) * I)) by
        rw [mul_add, exp_add, mul_comm (cexp _)]; congr 2; dsimp [p]; ring_nf; rw [I_sq]; ring]
    ring
  have hres := integral_strip_diff_eq_residue hδpos (by linarith [mul_pos Real.pi_pos hη])
    (by linarith [hδ_lt]) ⟨by rw [hp_im]; exact hδ_lt, by rw [hp_im]; linarith⟩ hg_diff hg_mero
    (hint_v δ ⟨le_rfl, by linarith [mul_pos Real.pi_pos hη]⟩ hδ_lt.ne)
    (hint_v (δ + π * modularEta θ) ⟨by linarith [mul_pos Real.pi_pos hη], le_rfl⟩ (by linarith))
    hcg hg_tail
  rw [hres_p, htop_shift, show 2 * (π : ℂ) * I * (-I * α * cexp (2 * π * α * w)) =
    2 * π * α * cexp (2 * π * α * w) by ring_nf; rw [I_sq]; ring] at hres
  exact eq_div_of_mul_eq (one_add_cexp_ne_zero_of_abs_im_lt hθ₀ hθ₁ hα hαre hw)
    (by rw [mul_comm]; linear_combination hres)

private lemma logQuantumDilog_sub_add_shift_aux {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    {α β : ℂ} (hα : ‖α‖ = 1) (hαre : α.re = modularEta θ) (hαβ : α * β = 1)
    (hprod : ∀ y : ℂ, sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) =
      sinh (α * y) * sinh (β * y)) {z : ℂ} (hz : |z.im| < modularEta θ / 2) :
    cexp (logQuantumDilog θ (z - I * α / 2) - logQuantumDilog θ (z + I * α / 2)) =
      1 + cexp (2 * π * α * z) := by
  have hη := modularEta_pos hθ₀ hθ₁; set δ := quantumDilogContourShift θ
  have hδpos := quantumDilogContourShift_pos hθ₀ hθ₁
  have hδ_abs : |δ| < π * modularEta θ :=
    (abs_of_pos hδpos).symm ▸ quantumDilogContourShift_lt_pi_mul_eta hθ₀ hθ₁
  let S : Set ℂ := {w : ℂ | |w.im| < modularEta θ / 2}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  let D : ℂ → ℂ := fun w ↦ logQuantumDilog θ (w - I * α / 2) - logQuantumDilog θ (w + I * α / 2)
  have hD_deriv : ∀ w ∈ S, HasDerivAt D (∫ t : ℝ,
      I * cexp (-2 * I * w * ((t : ℂ) + (δ : ℂ) * I)) /
        sinh (β * ((t : ℂ) + (δ : ℂ) * I))) w := fun w hw ↦ by
    have hw' := abs_lt.mp (show |w.im| < modularEta θ / 2 from hw)
    have hsh : (I * α / 2).im = modularEta θ / 2 := by simp [hαre, div_eq_mul_inv]
    have hw_sub : |(w - I * α / 2).im| < modularEta θ :=
      sub_im w (I * α / 2) ▸ hsh ▸ abs_lt.mpr ⟨by linarith, by linarith⟩
    have hw_add : |(w + I * α / 2).im| < modularEta θ :=
      add_im w (I * α / 2) ▸ hsh ▸ abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨_, _, htail⟩ := norm_qdKernel_le (θ := θ) (V := |δ|) hθ₀ hθ₁
    have hK := continuous_qdKernel hθ₀ hθ₁ hδpos.ne' hδ_abs
    have hd1 := (hasDerivAt_strip_exp_kernel (δ := δ) hη hK (fun t ht ↦ htail t δ ht le_rfl)
      hw_sub).comp w ((hasDerivAt_id w).sub_const (I * α / 2))
    have hd2 := (hasDerivAt_strip_exp_kernel (δ := δ) hη hK (fun t ht ↦ htail t δ ht le_rfl)
      hw_add).comp w ((hasDerivAt_id w).add_const (I * α / 2))
    rw [show D = fun u ↦
        (∫ t : ℝ, cexp (-2 * I * (u - I * α / 2) * ((t : ℂ) + (δ : ℂ) * I)) * qdKernel θ δ t) -
        (∫ t : ℝ, cexp (-2 * I * (u + I * α / 2) * ((t : ℂ) + (δ : ℂ) * I)) * qdKernel θ δ t) from
      funext fun u ↦ (by simp only [D, logQuantumDilog_def, qdIntegrand_eq_mul, δ])]
    refine (hd1.sub hd2).congr_deriv ?_; simp only [mul_one]
    rw [← integral_sub
      (integrable_deriv_strip_exp_kernel (δ := δ) hη hK (fun t ht ↦ htail t δ ht le_rfl) hw_sub)
      (integrable_deriv_strip_exp_kernel (δ := δ) hη hK (fun t ht ↦ htail t δ ht le_rfl) hw_add)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    set y : ℂ := (t : ℂ) + (δ : ℂ) * I
    have hy0 : y ≠ 0 := fun h0 ↦ hδpos.ne' (by simpa [y] using congrArg Complex.im h0)
    have hss := sinh_base_and_inv_ne_zero_of_abs_im_lt hθ₀ hθ₁ hy0 (by simpa [y] using hδ_abs)
    have hα_ne : sinh (α * y) ≠ 0 :=
      fun h0 ↦ mul_ne_zero hss.1 hss.2 (by rw [hprod y, h0, zero_mul])
    have he1 : -2 * I * (w - I * α / 2) * y = -2 * I * w * y + -(α * y) := by
      ring_nf; rw [I_sq]; ring
    have he2 : -2 * I * (w + I * α / 2) * y = -2 * I * w * y + α * y := by ring_nf; rw [I_sq]; ring
    have hexp_diff : cexp (-2 * I * (w - I * α / 2) * y) - cexp (-2 * I * (w + I * α / 2) * y) =
        cexp (-2 * I * w * y) * (-2 * sinh (α * y)) := by
      rw [show -2 * sinh (α * y) = -(2 * sinh (α * y)) by ring, complex_sinh_eq, he1, he2,
        exp_add, exp_add]; ring
    have hden_eq : 4 * sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y =
        sinh (β * y) * (4 * y * sinh (α * y)) := by rw [mul_assoc 4, hprod y]; ring
    rw [show qdKernel θ δ t =
        (4 * sinh (modularBase θ * y) * sinh ((modularBase θ)⁻¹ * y) * y)⁻¹ from rfl,
      show ∀ A B D' : ℂ, (-2 * I * y) * A * D'⁻¹ - (-2 * I * y) * B * D'⁻¹ =
        (-2 * I * y * (A - B)) * D'⁻¹ by intros; ring, hexp_diff, hden_eq, mul_inv,
      show -2 * I * y * (cexp (-2 * I * w * y) * (-2 * sinh (α * y))) =
        (I * cexp (-2 * I * w * y)) * (4 * y * sinh (α * y)) by ring,
      mul_comm (sinh (β * y))⁻¹, mul_assoc, ← mul_assoc (4 * y * sinh (α * y)),
      mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hy0) hα_ne), one_mul, div_eq_mul_inv]
  let G : ℂ → ℂ := fun w ↦ cexp (-D w) * (1 + cexp (2 * π * α * w))
  have hG_const : ∀ w ∈ S, HasDerivAt G 0 w := fun w hw ↦ by
    have hDw := hD_deriv w hw; rw [integral_cexp_div_sinh_strip hθ₀ hθ₁ hα hαre hαβ hw] at hDw
    refine (hDw.neg.cexp.mul (by simpa using ((hasDerivAt_id w).const_mul
      (2 * π * α)).cexp.const_add 1)).congr_deriv ?_
    field_simp [one_add_cexp_ne_zero_of_abs_im_lt hθ₀ hθ₁ hα hαre hw]; ring
  have hG_eq : ∀ w ∈ S, G w = G z := fun w hw ↦
    (convex_strip (modularEta θ / 2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun u hu ↦
      ((hG_const u hu).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by simpa using ((hG_const u hu).hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt.fderivWithin (hS_open.uniqueDiffWithinAt hu)) hw hz
  have htend_G : Tendsto (fun x : ℝ ↦ G (x : ℂ)) atBot (𝓝 1) := by
    have him1 : |(-I * α / 2).im| < modularEta θ := by
      simpa [hαre, div_eq_mul_inv, abs_of_pos hη] using half_lt_self hη
    have him2 : |(I * α / 2).im| < modularEta θ := by
      simpa [hαre, div_eq_mul_inv, abs_of_pos hη] using half_lt_self hη
    have hD_lim : Tendsto (fun x : ℝ ↦ D (x : ℂ)) atBot (𝓝 0) := by
      simpa [D, sub_eq_add_neg, neg_div, neg_mul] using
        (tendsto_logQuantumDilog_add_atBot hθ₀ hθ₁ him1).sub
          (tendsto_logQuantumDilog_add_atBot hθ₀ hθ₁ him2)
    have hexp_lim : Tendsto (fun x : ℝ ↦ cexp (2 * π * α * (x : ℂ))) atBot (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot (by positivity : 0 < 2 * π * modularEta θ))).congr
        fun x ↦ by rw [norm_exp]; simp [hαre, mul_assoc]
    simpa using hD_lim.neg.cexp.mul (tendsto_const_nhds.add hexp_lim)
  have hGz1 : G z = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun x : ℝ ↦
    (hG_eq (x : ℂ) (by simpa [S] using half_pos hη)).symm) htend_G
  calc cexp (D z) = cexp (D z) * G z := by rw [hGz1, mul_one]
    _ = 1 + cexp (2 * π * α * z) := by
      dsimp only [G]; rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Difference identity along `I * modularBase θ` on `{z : ℂ | |z.im| < modularEta θ / 2}`. -/
theorem logQuantumDilog_sub_add_shift_b {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {z : ℂ}
    (hz : |z.im| < modularEta θ / 2) : cexp (logQuantumDilog θ (z - I * modularBase θ / 2) -
      logQuantumDilog θ (z + I * modularBase θ / 2)) = 1 + cexp (2 * π * modularBase θ * z) :=
  logQuantumDilog_sub_add_shift_aux hθ₀ hθ₁ (norm_modularBase θ) (modularEta_def θ).symm
    (modularBase_mul_inv θ) (fun _ ↦ rfl) hz

/-- Difference identity along `I * (modularBase θ)⁻¹` on `{z : ℂ | |z.im| < modularEta θ / 2}`. -/
theorem logQuantumDilog_sub_add_shift_b_inv {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {z : ℂ}
    (hz : |z.im| < modularEta θ / 2) :
    cexp (logQuantumDilog θ (z - I * (modularBase θ)⁻¹ / 2) -
        logQuantumDilog θ (z + I * (modularBase θ)⁻¹ / 2)) =
      1 + cexp (2 * π * (modularBase θ)⁻¹ * z) :=
  logQuantumDilog_sub_add_shift_aux hθ₀ hθ₁ (by simp)
    (by rw [← star_modularBase, star_def, conj_re, ← modularEta_def])
    (inv_mul_modularBase θ) (fun y ↦ mul_comm _ _) hz

/-- Evaluation of `PaperLib.Complex.logQuantumDilog` at `(π / 4, 0)`. -/
theorem logQuantumDilog_pi_div_four_zero : logQuantumDilog (π / 4) 0 = 0 := by
  rw [logQuantumDilog_zero (by positivity) (by linarith [Real.pi_pos])]
  simp [modularCentralCharge, modularEta, modularSigma, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Evaluation of `PaperLib.Complex.logDoubleQuantumDilog` at `(π / 4, 0)`. -/
theorem logDoubleQuantumDilog_pi_div_four_zero : logDoubleQuantumDilog (π / 4) 0 = π * I / 8 := by
  rw [logDoubleQuantumDilog_zero (by positivity) (by linarith [Real.pi_pos])]
  simp [modularCentralCharge, modularEta, modularSigma, Real.cos_pi_div_four, Real.sin_pi_div_four]

end PaperLib.Complex
