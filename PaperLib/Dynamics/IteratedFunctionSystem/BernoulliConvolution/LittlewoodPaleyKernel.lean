module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference-of-Gaussians Littlewood–Paley Kernel and Fourier Identity

This module constructs the smooth difference-of-Gaussians Littlewood–Paley frequency cutoff
and its spatial dual kernel and antiderivative:

1. **Frequency-space cutoff** (`PaperLib.Dynamics.sobolevFreqCutoff`):
   $\Phi_{\mathrm{LP}}(R, \xi) = e^{-\xi^2 / (2R^2)} - e^{-2\xi^2 / R^2}$, satisfying
   $\Phi_{\mathrm{LP}}(R, \xi) \ge 0$ everywhere, $\Phi_{\mathrm{LP}}(R, \xi) \ge 1/16$ on the
   dyadic shell $R \le |\xi| \le 2R$, and $\int_{\mathbb{R}} \Phi_{\mathrm{LP}}(R, \xi)\,d\xi
   \le \sqrt{2\pi}\,R$.
2. **Spatial kernel and odd antiderivative** (`PaperLib.Dynamics.gaussianDiffKernel`,
   `PaperLib.Dynamics.gaussianDiffAntideriv`): exact Fourier transform identity
   $\int_{\mathbb{R}} \Phi_{\mathrm{LP}}(R, \xi) e^{i z \xi}\,d\xi = 2\pi R\,\psi(R z)$,
   evenness of $\psi$, oddness of $\Psi(u) = \int_0^u \psi(t)\,dt$, and uniform Gaussian tail
   bounds $|\psi(u)| \le e^{-u^2 / 8}$ and $|\Psi(u)| \le 2 e^{-u^2 / 16}$.

## Main declarations

- `PaperLib.Dynamics.sobolevFreqCutoff`, `PaperLib.Dynamics.sobolevFreqCutoff_def`,
  `PaperLib.Dynamics.sobolevFreqCutoff_nonneg`, `PaperLib.Dynamics.sobolevFreqCutoff_le`,
  `PaperLib.Dynamics.sobolevFreqCutoff_ge_of_abs_mem_Icc`,
  `PaperLib.Dynamics.integrable_sobolevFreqCutoff`,
  `PaperLib.Dynamics.integral_sobolevFreqCutoff_le`.
- `PaperLib.Dynamics.gaussianDiffKernel`, `PaperLib.Dynamics.gaussianDiffKernel_def`,
  `PaperLib.Dynamics.gaussianDiffKernel_neg`, `PaperLib.Dynamics.continuous_gaussianDiffKernel`,
  `PaperLib.Dynamics.abs_gaussianDiffKernel_le`,
  `PaperLib.Dynamics.integral_sobolevFreqCutoff_cexp`.
- `PaperLib.Dynamics.gaussianDiffAntideriv`, `PaperLib.Dynamics.gaussianDiffAntideriv_def`,
  `PaperLib.Dynamics.hasDerivAt_gaussianDiffAntideriv`,
  `PaperLib.Dynamics.gaussianDiffAntideriv_neg`,
  `PaperLib.Dynamics.abs_gaussianDiffAntideriv_le`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-- Difference-of-Gaussians Littlewood–Paley frequency cutoff at dyadic scale $R > 0$:
$\Phi_{\mathrm{LP}}(R, \xi) = e^{-\xi^2 / (2 R^2)} - e^{-2 \xi^2 / R^2}$. -/
noncomputable def sobolevFreqCutoff (R ξ : ℝ) : ℝ :=
  Real.exp (-ξ ^ 2 / (2 * R ^ 2)) - Real.exp (-2 * ξ ^ 2 / R ^ 2)

/-- Definitional equation for `PaperLib.Dynamics.sobolevFreqCutoff`. -/
lemma sobolevFreqCutoff_def (R ξ : ℝ) :
    sobolevFreqCutoff R ξ = Real.exp (-ξ ^ 2 / (2 * R ^ 2)) - Real.exp (-2 * ξ ^ 2 / R ^ 2) := by
  rfl

/-- Evenness of `PaperLib.Dynamics.sobolevFreqCutoff` in the frequency variable. -/
@[simp]
lemma sobolevFreqCutoff_neg_right (R ξ : ℝ) :
    sobolevFreqCutoff R (-ξ) = sobolevFreqCutoff R ξ := by
  simp [sobolevFreqCutoff_def]

/-- `PaperLib.Dynamics.sobolevFreqCutoff` is pointwise nonnegative for all $R, \xi \in \mathbb{R}$.
-/
lemma sobolevFreqCutoff_nonneg (R ξ : ℝ) : 0 ≤ sobolevFreqCutoff R ξ := by
  rw [sobolevFreqCutoff_def]
  by_cases hR : R = 0
  · simp [hR]
  · have hpos : 0 < R ^ 2 := sq_pos_of_ne_zero hR
    have hle : -2 * ξ ^ 2 / R ^ 2 ≤ -ξ ^ 2 / (2 * R ^ 2) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      nlinarith [sq_nonneg ξ]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr hle)

/-- `PaperLib.Dynamics.sobolevFreqCutoff` is dominated by its outer Gaussian envelope. -/
lemma sobolevFreqCutoff_le (R ξ : ℝ) :
    sobolevFreqCutoff R ξ ≤ Real.exp (-ξ ^ 2 / (2 * R ^ 2)) := by
  rw [sobolevFreqCutoff_def]
  linarith [Real.exp_pos (-2 * ξ ^ 2 / R ^ 2)]

/-- Dyadic-shell lower bound `1 / 16 ≤ sobolevFreqCutoff R ξ` whenever $0 < R \le |\xi| \le 2R$. -/
theorem sobolevFreqCutoff_ge_of_abs_mem_Icc {R ξ : ℝ} (hR : 0 < R) (h1 : R ≤ |ξ|)
    (h2 : |ξ| ≤ 2 * R) :
    (1 / 16 : ℝ) ≤ sobolevFreqCutoff R ξ := by
  let s : ℝ := ξ ^ 2 / R ^ 2
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hs1 : 1 ≤ s := by
    rw [one_le_div hR2, ← sq_abs ξ]
    exact pow_le_pow_left₀ hR.le h1 2
  have hs4 : s ≤ 4 := by
    rw [div_le_iff₀ hR2, ← sq_abs ξ]
    calc |ξ| ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg ξ) h2 2
      _ = 4 * R ^ 2 := by ring
  have hfact : sobolevFreqCutoff R ξ = Real.exp (-s / 2) * (1 - Real.exp (-3 * s / 2)) := by
    rw [sobolevFreqCutoff_def, mul_sub, mul_one, ← Real.exp_add]
    congr 1
    · dsimp [s]; ring_nf
    · congr 1; dsimp [s]; ring_nf
  have h_e2_lt : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hlt := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h_e2 : (1 / 8 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 2) h_e2_lt
  have h_e3_gt : (16 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (16 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have h_e3_sq : Real.exp (-3 / 2) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, show (-3 / 2 : ℝ) + (-3 / 2 : ℝ) = -3 by ring, Real.exp_neg]
    calc (Real.exp 3)⁻¹ < (16 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h_e3_gt
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num
  have h_e32 : Real.exp (-3 / 2) < 1 / 4 := by
    nlinarith [Real.exp_pos (-3 / 2)]
  have h_left : (1 / 8 : ℝ) ≤ Real.exp (-s / 2) :=
    h_e2.le.trans (Real.exp_le_exp.mpr (by linarith))
  have h_right : (3 / 4 : ℝ) ≤ 1 - Real.exp (-3 * s / 2) := by
    have hle : Real.exp (-3 * s / 2) ≤ Real.exp (-3 / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hfact]
  nlinarith

/-- Integrability of `PaperLib.Dynamics.sobolevFreqCutoff R` on $\mathbb{R}$ for $R > 0$. -/
theorem integrable_sobolevFreqCutoff {R : ℝ} (hR : 0 < R) :
    Integrable (sobolevFreqCutoff R) volume := by
  have hb : 0 < (1 / (2 * R ^ 2) : ℝ) := by positivity
  have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(1 / (2 * R ^ 2)) * ξ ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  refine hg.mono' (by unfold sobolevFreqCutoff; fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sobolevFreqCutoff_nonneg R ξ)]
  exact (sobolevFreqCutoff_le R ξ).trans_eq (by ring_nf)

/-- Upper bound $\int_{\mathbb{R}} \Phi_{\mathrm{LP}}(R, \xi)\,d\xi \le \sqrt{2\pi} R$. -/
theorem integral_sobolevFreqCutoff_le {R : ℝ} (hR : 0 < R) :
    ∫ ξ : ℝ, sobolevFreqCutoff R ξ ≤ Real.sqrt (2 * Real.pi) * R := by
  have hb : 0 < (1 / (2 * R ^ 2) : ℝ) := by positivity
  have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(1 / (2 * R ^ 2)) * ξ ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hmono : ∫ ξ : ℝ, sobolevFreqCutoff R ξ ≤
      ∫ ξ : ℝ, Real.exp (-(1 / (2 * R ^ 2)) * ξ ^ 2) :=
    integral_mono (integrable_sobolevFreqCutoff hR) hg fun ξ ↦
      (sobolevFreqCutoff_le R ξ).trans_eq (by ring_nf)
  refine hmono.trans_eq ?_
  rw [integral_gaussian, show Real.pi / (1 / (2 * R ^ 2)) = (2 * Real.pi) * R ^ 2 by
      field_simp [hR.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]

/-- Real spatial Littlewood–Paley difference-of-Gaussians kernel
$\psi(u) = (2\pi)^{-1/2} e^{-u^2/2} - (8\pi)^{-1/2} e^{-u^2/8}$. -/
noncomputable def gaussianDiffKernel (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) -
    (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 8)

/-- Definitional equation for `PaperLib.Dynamics.gaussianDiffKernel`. -/
lemma gaussianDiffKernel_def (u : ℝ) :
    gaussianDiffKernel u =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) -
        (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 8) := by rfl

/-- Evenness of `PaperLib.Dynamics.gaussianDiffKernel`. -/
@[simp]
lemma gaussianDiffKernel_neg (u : ℝ) : gaussianDiffKernel (-u) = gaussianDiffKernel u := by
  simp [gaussianDiffKernel_def]

/-- Continuity of `PaperLib.Dynamics.gaussianDiffKernel`. -/
lemma continuous_gaussianDiffKernel : Continuous gaussianDiffKernel := by
  unfold gaussianDiffKernel
  fun_prop

/-- Uniform Gaussian envelope $|\psi(u)| \le e^{-u^2 / 8}$. -/
theorem abs_gaussianDiffKernel_le (u : ℝ) :
    |gaussianDiffKernel u| ≤ Real.exp (-u ^ 2 / 8) := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith
  have h8pi : (4 : ℝ) ≤ 8 * Real.pi := by linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hs2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (Real.sqrt 4)⁻¹ by rw [hsqrt4, one_div]]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt h2pi)
  have hs8 : (Real.sqrt (8 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (Real.sqrt 4)⁻¹ by rw [hsqrt4, one_div]]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt h8pi)
  have hexp_le : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 8) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  rw [gaussianDiffKernel_def]
  calc |(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) -
          (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 8)|
      ≤ |(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)| +
          |(Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 8)| := abs_sub _ _
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) +
          (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 8) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 8) + (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 8) := by
        exact add_le_add
          (mul_le_mul hs2 hexp_le (Real.exp_pos _).le (by norm_num))
          (mul_le_mul_of_nonneg_right hs8 (Real.exp_pos _).le)
    _ = Real.exp (-u ^ 2 / 8) := by ring

/-- Exact Fourier transform identity for `PaperLib.Dynamics.sobolevFreqCutoff`:
$\int_{\mathbb{R}} \Phi_{\mathrm{LP}}(R, \xi) e^{i z \xi}\,d\xi =
2 \pi R\,\psi(R z)$. -/
theorem integral_sobolevFreqCutoff_cexp {R : ℝ} (hR : 0 < R) (z : ℝ) :
    ∫ ξ : ℝ, (sobolevFreqCutoff R ξ : ℂ) * Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * R * gaussianDiffKernel (R * z) : ℝ) : ℂ) := by
  have hgauss : ∀ {t : ℝ}, 0 < t →
      ∫ ξ : ℝ, ((Real.exp (-t * ξ ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt (2 * Real.pi / t) * Real.exp (-z ^ 2 / (2 * t)) : ℝ) : ℂ) := by
    intro t ht
    have hb : 0 < ((t / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    have hfg := fourierIntegral_gaussian hb (z : ℂ)
    have hlhs : (∫ ξ : ℝ, ((Real.exp (-t * ξ ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) =
        ∫ ξ : ℝ, Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
          Complex.exp (-((t / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Complex.ofReal_exp, mul_comm]
      congr 1 <;> (congr 1; push_cast; ring)
    rw [hlhs, hfg, Complex.ofReal_mul]
    congr 1
    · have hdiv : (Real.pi : ℂ) / ((t / 2 : ℝ) : ℂ) = ((2 * Real.pi / t : ℝ) : ℂ) := by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp [htC]
      rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    · rw [Complex.ofReal_exp]
      congr 1
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [htC]; ring
  let t₁ : ℝ := 1 / R ^ 2
  let t₂ : ℝ := 4 / R ^ 2
  have ht₁ : 0 < t₁ := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have hf1 : Integrable (fun ξ : ℝ ↦ ((Real.exp (-t₁ * ξ ^ 2 / 2) : ℝ) : ℂ) *
      Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) volume := by
    have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(t₁ / 2) * ξ ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hg.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact le_of_eq (by congr 1; ring)
  have hf2 : Integrable (fun ξ : ℝ ↦ ((Real.exp (-t₂ * ξ ^ 2 / 2) : ℝ) : ℂ) *
      Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) volume := by
    have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(t₂ / 2) * ξ ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hg.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact le_of_eq (by congr 1; ring)
  have hsplit : (fun ξ : ℝ ↦ (sobolevFreqCutoff R ξ : ℂ) *
        Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) =
      fun ξ : ℝ ↦
        ((Real.exp (-t₁ * ξ ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) -
        ((Real.exp (-t₂ * ξ ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) := by
    ext ξ
    rw [sobolevFreqCutoff_def, Complex.ofReal_sub, sub_mul]
    congr 2 <;> (congr 1; dsimp [t₁, t₂]; ring)
  rw [hsplit, integral_sub hf1 hf2, hgauss ht₁, hgauss ht₂, ← Complex.ofReal_sub]
  congr 1
  have hsq1 : Real.sqrt (2 * Real.pi / t₁) = 2 * Real.pi * R * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show 2 * Real.pi / t₁ = (2 * Real.pi) * R ^ 2 by dsimp [t₁]; field_simp [hR.ne'],
      Real.sqrt_mul h2pi.le, Real.sqrt_sq hR.le]
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
    field_simp [hs]
    rw [Real.sq_sqrt h2pi.le]
  have hsq2 : Real.sqrt (2 * Real.pi / t₂) = 2 * Real.pi * R * (Real.sqrt (8 * Real.pi))⁻¹ := by
    have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
    rw [show 2 * Real.pi / t₂ = (8 * Real.pi) * (R / 4) ^ 2 by
          dsimp [t₂]; field_simp [hR.ne']; ring,
      Real.sqrt_mul h8pi.le, Real.sqrt_sq (by positivity)]
    have hs : Real.sqrt (8 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h8pi).ne'
    field_simp [hs]
    rw [Real.sq_sqrt h8pi.le]
    ring
  rw [gaussianDiffKernel_def, hsq1, hsq2]
  have he1 : -z ^ 2 / (2 * t₁) = -(R * z) ^ 2 / 2 := by
    dsimp [t₁]; field_simp [hR.ne']
  have he2 : -z ^ 2 / (2 * t₂) = -(R * z) ^ 2 / 8 := by
    dsimp [t₂]; field_simp [hR.ne']; ring
  rw [he1, he2]
  ring

/-- Odd antiderivative $\Psi(u) = \int_0^u \psi(t)\,dt$ of `PaperLib.Dynamics.gaussianDiffKernel`.
-/
noncomputable def gaussianDiffAntideriv (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, gaussianDiffKernel t

/-- Definitional equation for `PaperLib.Dynamics.gaussianDiffAntideriv`. -/
lemma gaussianDiffAntideriv_def (u : ℝ) :
    gaussianDiffAntideriv u = ∫ t in (0 : ℝ)..u, gaussianDiffKernel t := by rfl

/-- Evaluation of `PaperLib.Dynamics.gaussianDiffAntideriv` at $0$. -/
@[simp]
lemma gaussianDiffAntideriv_zero : gaussianDiffAntideriv 0 = 0 := by
  simp [gaussianDiffAntideriv_def]

/-- Exact differentiation of `PaperLib.Dynamics.gaussianDiffAntideriv`. -/
theorem hasDerivAt_gaussianDiffAntideriv (u : ℝ) :
    HasDerivAt gaussianDiffAntideriv (gaussianDiffKernel u) u := by
  rw [show gaussianDiffAntideriv = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, gaussianDiffKernel t from rfl]
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_gaussianDiffKernel.intervalIntegrable _ _)
    continuous_gaussianDiffKernel.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_gaussianDiffKernel.continuousAt

/-- Oddness of `PaperLib.Dynamics.gaussianDiffAntideriv`. -/
lemma gaussianDiffAntideriv_neg (u : ℝ) :
    gaussianDiffAntideriv (-u) = -gaussianDiffAntideriv u := by
  calc gaussianDiffAntideriv (-u)
      = ∫ t in (-0 : ℝ)..(-u), gaussianDiffKernel t := by simp [gaussianDiffAntideriv_def]
    _ = ∫ t in u..(0 : ℝ), gaussianDiffKernel (-t) :=
        (intervalIntegral.integral_comp_neg (a := u) (b := (0 : ℝ)) (f := gaussianDiffKernel)).symm
    _ = ∫ t in u..(0 : ℝ), gaussianDiffKernel t :=
        intervalIntegral.integral_congr fun t _ ↦ gaussianDiffKernel_neg t
    _ = -gaussianDiffAntideriv u := by
        rw [gaussianDiffAntideriv_def, intervalIntegral.integral_symm 0 u]

private lemma gaussianDiffAntideriv_nonneg_bound {u : ℝ} (hu : 0 ≤ u) :
    |gaussianDiffAntideriv u| ≤ 2 * Real.exp (-u ^ 2 / 16) := by
  have hc1 : Continuous (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) := by
    fun_prop
  have hc2 : Continuous (fun t : ℝ ↦ (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 8)) := by
    fun_prop
  have hsub : gaussianDiffAntideriv u =
      (∫ t in (0 : ℝ)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) -
      (∫ t in (0 : ℝ)..u, (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 8)) := by
    rw [gaussianDiffAntideriv_def]
    exact intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have hscale : (∫ t in (0 : ℝ)..u, (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 8)) =
      ∫ w in (0 : ℝ)..(u / 2), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 8))
      (a := (0 : ℝ)) (b := u / 2) (by norm_num : (2 : ℝ) ≠ 0)
    rw [mul_zero, show (2 : ℝ) * (u / 2) = u by ring] at hcomp
    have hrhs : ∫ w in (0 : ℝ)..(u / 2), (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-(2 * w) ^ 2 / 8) =
        (1 / 2 : ℝ) * ∫ w in (0 : ℝ)..(u / 2),
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have h8 : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt (2 * Real.pi) := by
        rw [show 8 * Real.pi = 4 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num), hsqrt4]
      rw [h8, show -(2 * w) ^ 2 / 8 = -w ^ 2 / 2 by ring]
      ring
    rw [hrhs, smul_eq_mul] at hcomp
    linarith
  have hadj : (∫ t in (0 : ℝ)..(u / 2), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) +
      (∫ t in (u / 2)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) =
      ∫ t in (0 : ℝ)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)
  have heq : gaussianDiffAntideriv u =
      ∫ t in (u / 2)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    rw [hsub, hscale, ← hadj]; ring
  have hle_u : u / 2 ≤ u := by linarith
  have hnonneg : 0 ≤ gaussianDiffAntideriv u := by
    rw [heq]
    exact intervalIntegral.integral_nonneg hle_u fun t _ ↦ by positivity
  rw [heq, abs_of_nonneg (by rwa [← heq])]
  have hpt : ∀ t ∈ Set.Icc (u / 2) u,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 16) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    intro t ht
    have hsq : u ^ 2 / 4 ≤ t ^ 2 := by
      have : (u / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht.1 2
      linarith
    have hexp : Real.exp (-t ^ 2 / 2) ≤
        Real.exp (-u ^ 2 / 16) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hmono1 : (∫ t in (u / 2)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) ≤
      ∫ t in (u / 2)..u,
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 16) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
    intervalIntegral.integral_mono_on hle_u (hc1.intervalIntegrable _ _)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _) hpt
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hmono2 : (∫ t in (u / 2)..u, Real.exp (-(1 / 4 : ℝ) * t ^ 2)) ≤
      ∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    rw [intervalIntegral.integral_of_le hle_u]
    exact setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hgauss : ∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * t ^ 2) = 2 * Real.sqrt Real.pi := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [integral_gaussian, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
      Real.sqrt_mul (by norm_num), hsqrt4]
  have hpi2 : Real.sqrt Real.pi / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
  calc (∫ t in (u / 2)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 16)) *
          ∫ t in (u / 2)..u, Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
        simpa only [intervalIntegral.integral_const_mul] using hmono1
    _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 16)) * (2 * Real.sqrt Real.pi) := by
        refine mul_le_mul_of_nonneg_left (hmono2.trans_eq hgauss) (by positivity)
    _ = (Real.sqrt Real.pi / Real.sqrt (2 * Real.pi)) * (2 * Real.exp (-u ^ 2 / 16)) := by ring
    _ ≤ 1 * (2 * Real.exp (-u ^ 2 / 16)) := mul_le_mul_of_nonneg_right hpi2 (by positivity)
    _ = 2 * Real.exp (-u ^ 2 / 16) := one_mul _

/-- Gaussian tail decay $|\Psi(u)| \le 2 e^{-u^2 / 16}$ for all $u \in \mathbb{R}$. -/
theorem abs_gaussianDiffAntideriv_le (u : ℝ) :
    |gaussianDiffAntideriv u| ≤ 2 * Real.exp (-u ^ 2 / 16) := by
  rcases le_total 0 u with hu | hu
  · exact gaussianDiffAntideriv_nonneg_bound hu
  · rw [← abs_neg, ← gaussianDiffAntideriv_neg]
    simpa [neg_sq] using gaussianDiffAntideriv_nonneg_bound (neg_nonneg.mpr hu)

end PaperLib.Dynamics
