module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Deriv.RescaledProfile
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Biharmonic Heat Kernel

On a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`, the
**biharmonic heat kernel** (fourth-order parabolic fundamental solution) at time `t > 0` is the
inverse Fourier transform of the quartic multiplier symbol `m_t(ξ) = exp(-t (2π ‖ξ‖)^4)`:

`k_t(x) = Re ∫_E exp(2π i ⟪x, ξ⟫) exp(-t (2π ‖ξ‖)^4) dξ`.

Because `m_t` is real-valued, smooth, even, and Schwartz for `t > 0`, the inverse Fourier integral
is purely real (`im = 0`) and lifts to a real Schwartz function `biharmonicKernelSchwartz ht`.
Unlike the second-order Gauss–Weierstrass heat kernel, `k_t` changes sign in every positive
dimension (`1 < ∫ |k_t|`), yet preserves unit total mass (`∫ k_t = 1`), satisfies fourth-order
self-similar scaling (`k_t(x) = t^(-d/4) k_1(t^(-1/4) • x)`), obeys the Chapman–Kolmogorov
convolution semigroup law `k_t ⋆ k_s = k_{t + s}`, solves the fourth-order parabolic PDE
`∂_t k_t(x) = -Δ (Δ k_t)(x)` for `t > 0`, and forms an approximate identity pointwise at points of
continuity, uniformly on bounded uniformly continuous functions, and strongly in `L^p(E; F)` for
`1 ≤ p < ∞`.

## Main declarations

* `PaperLib.BiharmonicHeat.biharmonicSymbol`, `PaperLib.BiharmonicHeat.biharmonicSymbolSchwartz`:
  the Fourier symbol `m_t(ξ) = exp(-t (2π ‖ξ‖)^4)` and its complex Schwartz lift for `t > 0`.
* `PaperLib.BiharmonicHeat.biharmonicKernel`, `PaperLib.BiharmonicHeat.biharmonicKernelSchwartz`:
  the biharmonic heat kernel `k_t` and its real Schwartz lift for `t > 0`.
* `PaperLib.BiharmonicHeat.contDiff_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.biharmonicKernel_even`,
  `PaperLib.BiharmonicHeat.biharmonicKernel_zero_pos`,
  `PaperLib.BiharmonicHeat.biharmonicKernel_eq_rpow_smul`,
  `PaperLib.BiharmonicHeat.iteratedFDeriv_biharmonicKernel_eq_rpow_smul`: smoothness, spatial
  parity, positivity at the origin, and fourth-order self-similar scaling of `k_t` and `D^m k_t`.
* `PaperLib.BiharmonicHeat.integrable_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.integrable_iteratedFDeriv_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.memLp_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.memLp_iteratedFDeriv_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.eLpNorm_iteratedFDeriv_biharmonicKernel_eq`,
  `PaperLib.BiharmonicHeat.toReal_eLpNorm_iteratedFDeriv_biharmonicKernel_eq`,
  `PaperLib.BiharmonicHeat.eLpNorm_iteratedFDeriv_biharmonicKernel_le`,
  `PaperLib.BiharmonicHeat.toReal_eLpNorm_biharmonicKernel_eq`,
  `PaperLib.BiharmonicHeat.toReal_eLpNorm_fderiv_biharmonicKernel_eq`,
  `PaperLib.BiharmonicHeat.toReal_eLpNorm_gradient_biharmonicKernel_eq`: integrability, `L^p`
  membership for all `0 ≤ p ≤ ∞`, and exact `L^p` scaling laws for `1 ≤ p ≤ ∞`.
* `PaperLib.BiharmonicHeat.integral_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.integral_iteratedFDeriv_biharmonicKernel_eq_zero`,
  `PaperLib.BiharmonicHeat.fourier_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.biharmonicKernel_convolution_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.hasDerivAt_biharmonicKernel`: unit mass, zero-mean derivatives, Fourier
  transform, semigroup convolution law, and pointwise biharmonic heat equation
  `∂_t k_t = -Δ² k_t`.
* `PaperLib.BiharmonicHeat.one_lt_integral_abs_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.one_lt_toReal_eLpNorm_biharmonicKernel`: strict `L^1` lower bound
  `1 < ‖k_t‖_{L^1}` in positive dimension from vanishing second moments.
* `PaperLib.BiharmonicHeat.tendsto_setIntegral_compl_ball_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.tendsto_biharmonicKernel_convolution_of_continuousAt`,
  `PaperLib.BiharmonicHeat.tendstoUniformly_biharmonicKernel_convolution`,
  `PaperLib.BiharmonicHeat.tendsto_convolutionLp_biharmonicKernel`,
  `PaperLib.BiharmonicHeat.tendsto_integral_norm_iteratedFDeriv_biharmonicKernel_sub`,
  `PaperLib.BiharmonicHeat.tendsto_eLpNorm_iteratedFDeriv_biharmonicKernel_sub`:
  approximate-identity limits as `t → 0⁺` and time continuity of `D^m k_t` in `L^1` and in `L^p`
  for all `1 ≤ p ≤ ∞`.
-/

public section

noncomputable section

namespace PaperLib.BiharmonicHeat

open Complex Filter FourierTransform Function Gradient InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric Module Real Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal FourierTransform Gradient
  Laplacian LineDeriv Nat NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Quartic Fourier Multiplier Symbol -/

section SymbolNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- The **biharmonic heat symbol** `m_t(ξ) = exp(-t (2π ‖ξ‖)^4)` on a normed group `E` (typically
a real inner product space), the Fourier multiplier symbol of the fourth-order semigroup
`e^{-t Δ²}`. -/
def biharmonicSymbol (t : ℝ) (ξ : E) : ℝ :=
  Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ 4)

/-- Defining formula of `PaperLib.BiharmonicHeat.biharmonicSymbol`. -/
theorem biharmonicSymbol_def (t : ℝ) (ξ : E) :
    biharmonicSymbol t ξ = Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ 4) := by
  rfl

@[grind =]
theorem biharmonicSymbol_apply (t : ℝ) (ξ : E) :
    biharmonicSymbol t ξ = Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ 4) := by
  rfl

/-- The biharmonic heat symbol is strictly positive everywhere for every `t : ℝ`. -/
theorem biharmonicSymbol_pos (t : ℝ) (ξ : E) : 0 < biharmonicSymbol t ξ :=
  Real.exp_pos _

/-- The biharmonic heat symbol is nonnegative everywhere for every `t : ℝ`. -/
theorem biharmonicSymbol_nonneg (t : ℝ) (ξ : E) : 0 ≤ biharmonicSymbol t ξ :=
  (biharmonicSymbol_pos t ξ).le

/-- For nonnegative time `t ≥ 0`, the biharmonic heat symbol is bounded above by `1`. -/
theorem biharmonicSymbol_le_one {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    biharmonicSymbol t ξ ≤ 1 := by
  rw [biharmonicSymbol_apply, Real.exp_le_one_iff]
  have hpow : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ 4 := by positivity
  nlinarith

/-- Parity of the biharmonic heat symbol: `m_t(-ξ) = m_t(ξ)`. -/
@[simp]
theorem biharmonicSymbol_neg (t : ℝ) (ξ : E) :
    biharmonicSymbol t (-ξ) = biharmonicSymbol t ξ := by
  simp [biharmonicSymbol_apply]

/-- Continuity of the biharmonic heat symbol `ξ ↦ m_t(ξ)` for every `t : ℝ`. -/
theorem continuous_biharmonicSymbol (t : ℝ) :
    Continuous (biharmonicSymbol t : E → ℝ) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_norm).pow 4))

/-- Frequency scaling law: `m_t(c • ξ) = m_{t * c ^ 4}(ξ)`. -/
theorem biharmonicSymbol_smul [NormedSpace ℝ E] (t c : ℝ) (ξ : E) :
    biharmonicSymbol t (c • ξ) = biharmonicSymbol (t * c ^ 4) ξ := by
  rw [biharmonicSymbol_apply, biharmonicSymbol_apply, norm_smul, Real.norm_eq_abs]
  congr 1
  have hc4 : |c| ^ 4 = c ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  linear_combination -t * (2 * Real.pi * ‖ξ‖) ^ 4 * hc4

end SymbolNorm

section SymbolSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar bound `(1 + r) ^ m * exp(-a * r ^ 4) ≤ max (2 ^ m) (m! / (a / 2) ^ m * exp a)` for
`a > 0` and `r ≥ 0`, splitting into `r ≤ 1` and `1 < r`. -/
private lemma one_add_pow_mul_exp_neg_mul_pow_four_le {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-a * r ^ 4) ≤
      max ((2 : ℝ) ^ m) (m ! / (a / 2) ^ m * Real.exp a) := by
  by_cases hr1 : r ≤ 1
  · have hexp : Real.exp (-a * r ^ 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg hr 4])
    have hpow : (1 + r) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc (1 + r) ^ m * Real.exp (-a * r ^ 4)
        ≤ (1 + r) ^ m * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (1 + r) ^ m := mul_one _
      _ ≤ (2 : ℝ) ^ m := hpow
      _ ≤ max ((2 : ℝ) ^ m) (m ! / (a / 2) ^ m * Real.exp a) := le_max_left _ _
  · push Not at hr1
    have hsq : r ^ 2 ≤ r ^ 4 := by nlinarith [sq_nonneg r, sq_nonneg (r - 1)]
    have hexp : Real.exp (-a * r ^ 4) ≤ Real.exp (-a * r ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 + r) ^ m * Real.exp (-a * r ^ 4)
        ≤ (1 + r) ^ m * Real.exp (-a * r ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ m ! / (a / 2) ^ m * Real.exp a :=
          one_add_pow_mul_exp_neg_mul_sq_le ha m
      _ ≤ max ((2 : ℝ) ^ m) (m ! / (a / 2) ^ m * Real.exp a) := le_max_right _ _

/-- For `t > 0`, the complexified biharmonic heat symbol `ξ ↦ (biharmonicSymbol t ξ : ℂ)` is a
Schwartz function in `𝓢(E, ℂ)`. -/
def biharmonicSymbolSchwartz {t : ℝ} (ht : 0 < t) : 𝓢(E, ℂ) where
  toFun ξ := (biharmonicSymbol t ξ : ℂ)
  smooth' := by
    set a : ℝ := t * (2 * Real.pi) ^ 4
    have heq : (fun ξ : E ↦ (biharmonicSymbol t ξ : ℂ)) =
        fun ξ : E ↦ cexp ((-(a : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) ^ 2 : ℝ) : ℂ)) := by
      ext ξ
      rw [biharmonicSymbol_apply, Complex.ofReal_exp]
      congr 1
      simp only [a]
      push_cast
      ring
    rw [heq]
    exact Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).pow 2)))
  decay' k n := by
    set a : ℝ := t * (2 * Real.pi) ^ 4
    have ha : 0 < a := by positivity
    set f : E → ℂ := fun ξ ↦ (-(a : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    have hf_eq : (fun ξ : E ↦ (biharmonicSymbol t ξ : ℂ)) = fun ξ ↦ cexp (f ξ) := by
      ext ξ
      rw [biharmonicSymbol_apply, Complex.ofReal_exp]
      congr 1
      simp only [f, a]
      push_cast
      ring
    have hf : f.HasTemperateGrowth := by
      have hsq : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_norm_sq E)
      have hmul : (fun ξ : E ↦ (-(a : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
        (HasTemperateGrowth.const _).mul hsq
      exact hmul.mul hsq
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
    set m := k + k₁ * n
    refine ⟨n ! * (1 + C₁) ^ n * max ((2 : ℝ) ^ m) (m ! / (a / 2) ^ m * Real.exp a), fun ξ ↦ ?_⟩
    have hfξ : ‖cexp (f ξ)‖ = Real.exp (-a * ‖ξ‖ ^ 4) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [f, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.mul_im, add_zero]
      ring
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i f ξ‖ ≤ ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
      intro i hi hin
      calc ‖iteratedFDeriv ℝ i f ξ‖ ≤ C₁ * (1 + ‖ξ‖) ^ k₁ := h₁ i hin ξ
        _ ≤ (1 + C₁) * (1 + ‖ξ‖) ^ k₁ := by gcongr; linarith
        _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by linarith [norm_nonneg ξ]))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le Complex.contDiff_exp hf.1 (mod_cast le_top) ξ
      (fun i _ ↦ (norm_iteratedFDeriv_real_cexp i (f ξ)).le) hD
    rw [hf_eq]
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun ξ ↦ cexp (f ξ)) ξ‖
        ≤ (1 + ‖ξ‖) ^ k *
            (n ! * Real.exp (-a * ‖ξ‖ ^ 4) * ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ n) := by
          rw [← hfξ]
          gcongr
          · linarith
          · exact hcomp
      _ = n ! * (1 + C₁) ^ n * ((1 + ‖ξ‖) ^ m * Real.exp (-a * ‖ξ‖ ^ 4)) := by
          simp only [m, mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_add_pow_mul_exp_neg_mul_pow_four_le ha m (norm_nonneg ξ)) (by positivity)

@[simp, grind =]
theorem biharmonicSymbolSchwartz_apply {t : ℝ} (ht : 0 < t) (ξ : E) :
    biharmonicSymbolSchwartz ht ξ = (biharmonicSymbol t ξ : ℂ) := by
  rfl

/-- Coercion of `biharmonicSymbolSchwartz ht` to a function. -/
theorem coe_biharmonicSymbolSchwartz {t : ℝ} (ht : 0 < t) :
    ((biharmonicSymbolSchwartz ht : 𝓢(E, ℂ)) : E → ℂ) = fun ξ ↦ (biharmonicSymbol t ξ : ℂ) := by
  rfl

/-- Pointwise norm of the inverse-Fourier integrand `exp(2π i ⟪x, ξ⟫) m_t(ξ)` equals `m_t(ξ)`. -/
private lemma norm_fourier_phase_mul_symbol (t : ℝ) (x ξ : E) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * (biharmonicSymbol t ξ : ℂ)‖ =
      biharmonicSymbol t ξ := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (biharmonicSymbol_nonneg t ξ)]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℂ) =
      (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero, one_mul]

/-- Temperate growth of the quartic biharmonic symbol `ξ ↦ (2π ‖ξ‖)^4`. -/
private lemma hasTemperateGrowth_two_pi_norm_pow_four :
    (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ 4).HasTemperateGrowth := by
  have hsq : (fun ξ : E ↦ ‖ξ‖ ^ 2).HasTemperateGrowth := hasTemperateGrowth_norm_sq E
  have heq : (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ 4) =
      fun ξ : E ↦ (2 * Real.pi) ^ 4 * (‖ξ‖ ^ 2 * ‖ξ‖ ^ 2) := by ext ξ; ring
  rw [heq]; exact (HasTemperateGrowth.const _).mul (hsq.mul hsq)

/-- For `t > 0`, the biharmonic heat symbol `biharmonicSymbol t` is integrable on `E`. -/
theorem integrable_biharmonicSymbol [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht : 0 < t) :
    Integrable (biharmonicSymbol t : E → ℝ) := by
  have hc : Integrable (fun ξ : E ↦ (biharmonicSymbol t ξ : ℂ)) := by
    rw [← coe_biharmonicSymbolSchwartz ht]
    exact (biharmonicSymbolSchwartz (E := E) ht).integrable
  exact (Complex.reCLM.integrable_comp hc).congr
    (ae_of_all _ fun ξ ↦ Complex.ofReal_re (biharmonicSymbol t ξ))

end SymbolSchwartz

/-! ### 2. Biharmonic Heat Kernel, Schwartz Lift, Parity, Positivity, and Scaling -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **biharmonic heat kernel** `k_t(x)` on a finite-dimensional real inner product space `E`,
defined as the real part of the inverse Fourier integral of `biharmonicSymbol t`:
`k_t(x) = Re ∫_E exp(2π i ⟪x, ξ⟫) m_t(ξ) dξ`. It is meaningful as a fundamental solution for
`t > 0`. -/
def biharmonicKernel (t : ℝ) (x : E) : ℝ :=
  (∫ ξ : E, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
    (biharmonicSymbol t ξ : ℂ)).re

/-- Defining formula of `PaperLib.BiharmonicHeat.biharmonicKernel`. -/
theorem biharmonicKernel_def (t : ℝ) (x : E) :
    biharmonicKernel t x =
      (∫ ξ : E, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        (biharmonicSymbol t ξ : ℂ)).re := by
  rfl

@[grind =]
theorem biharmonicKernel_apply (t : ℝ) (x : E) :
    biharmonicKernel t x =
      (∫ ξ : E, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        (biharmonicSymbol t ξ : ℂ)).re := by
  rfl

/-- Pointwise bridge between the integrand of `biharmonicKernel` and `Real.fourierInv_eq'`. -/
private lemma fourierInv_biharmonicSymbol_eq_integral (t : ℝ) (x : E) :
    𝓕⁻ (fun ξ : E ↦ (biharmonicSymbol t ξ : ℂ)) x =
      ∫ ξ : E, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        (biharmonicSymbol t ξ : ℂ) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [real_inner_comm, smul_eq_mul]; congr 2; push_cast; ring

/-- The **real Schwartz biharmonic heat kernel** for `t > 0`, defined as the real part of the
Schwartz inverse Fourier transform of `biharmonicSymbolSchwartz ht`. -/
def biharmonicKernelSchwartz {t : ℝ} (ht : 0 < t) : 𝓢(E, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht))

/-- Because `biharmonicSymbol t` is real and even, the inverse Fourier transform of
`biharmonicSymbolSchwartz ht` has vanishing imaginary part everywhere. -/
@[simp]
theorem im_fourierInv_biharmonicSymbolSchwartz {t : ℝ} (ht : 0 < t) (x : E) :
    ((𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht) : 𝓢(E, ℂ)) x).im = 0 := by
  rw [SchwartzMap.fourierInv_coe, coe_biharmonicSymbolSchwartz,
    fourierInv_biharmonicSymbol_eq_integral]
  have hint : Integrable (fun ξ : E ↦
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        (biharmonicSymbol t ξ : ℂ)) :=
    (integrable_biharmonicSymbol (E := E) ht).mono'
      (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp (continuous_biharmonicSymbol t))).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ (norm_fourier_phase_mul_symbol t x ξ).le)
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  simp only [Complex.imCLM_apply]
  have hodd : (∫ ξ : E, (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x (-ξ) : ℂ)) *
      (biharmonicSymbol t (-ξ) : ℂ)).im) =
      -(∫ ξ : E, (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        (biharmonicSymbol t ξ : ℂ)).im) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [inner_neg_right, biharmonicSymbol_neg]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-inner ℝ x ξ : ℝ) : ℂ)) =
        Complex.exp (((-(2 * Real.pi * inner ℝ x ξ) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hexp2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℂ)) =
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp1, hexp2, Complex.im_mul_ofReal, Complex.im_mul_ofReal,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_mul]
  have hinv := MeasureTheory.integral_neg_eq_self
    (fun ξ : E ↦ (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
      (biharmonicSymbol t ξ : ℂ)).im) volume
  linarith

/-- The inverse Fourier transform of `biharmonicSymbolSchwartz ht` at `x` equals
`(biharmonicKernel t x : ℂ)`. -/
private lemma fourierInv_biharmonicSymbolSchwartz_apply {t : ℝ} (ht : 0 < t) (x : E) :
    (𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht) : 𝓢(E, ℂ)) x = (biharmonicKernel t x : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, biharmonicKernel_apply, ← fourierInv_biharmonicSymbol_eq_integral,
      ← coe_biharmonicSymbolSchwartz ht, ← SchwartzMap.fourierInv_coe]
  · rw [im_fourierInv_biharmonicSymbolSchwartz ht, Complex.ofReal_im]

@[simp, grind =]
theorem biharmonicKernelSchwartz_apply {t : ℝ} (ht : 0 < t) (x : E) :
    biharmonicKernelSchwartz ht x = biharmonicKernel t x := by
  rw [biharmonicKernelSchwartz, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    fourierInv_biharmonicSymbolSchwartz_apply ht, Complex.ofReal_re]

/-- Coercion of `biharmonicKernelSchwartz ht` to a function recovers `biharmonicKernel t`. -/
@[simp]
theorem coe_biharmonicKernelSchwartz {t : ℝ} (ht : 0 < t) :
    ((biharmonicKernelSchwartz ht : 𝓢(E, ℝ)) : E → ℝ) = biharmonicKernel t :=
  funext (biharmonicKernelSchwartz_apply ht)

/-- Postcomposing `biharmonicKernelSchwartz ht` with `Complex.ofRealCLM` recovers the complex
Schwartz inverse Fourier transform `𝓕⁻ (biharmonicSymbolSchwartz ht)`. -/
private lemma postcomp_ofReal_biharmonicKernelSchwartz {t : ℝ} (ht : 0 < t) :
    (biharmonicKernelSchwartz ht).postcompCLM Complex.ofRealCLM =
      (𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht) : 𝓢(E, ℂ)) := by
  ext x
  rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, biharmonicKernelSchwartz_apply,
    fourierInv_biharmonicSymbolSchwartz_apply]

/-- For `t > 0`, the biharmonic heat kernel `biharmonicKernel t` is `C^∞` smooth in space. -/
theorem contDiff_biharmonicKernel {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (biharmonicKernel t : E → ℝ) := by
  rw [← coe_biharmonicKernelSchwartz ht]
  exact (biharmonicKernelSchwartz (E := E) ht).smooth ⊤

/-- Spatial evenness of the biharmonic heat kernel: `k_t(-x) = k_t(x)`. -/
@[simp]
theorem biharmonicKernel_even (t : ℝ) (x : E) :
    biharmonicKernel t (-x) = biharmonicKernel t x := by
  rw [biharmonicKernel_apply, biharmonicKernel_apply]
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [inner_neg_left, inner_neg_right, neg_neg, biharmonicSymbol_neg]

/-- At the spatial origin `x = 0`, the biharmonic heat kernel equals the integral of its symbol. -/
private lemma biharmonicKernel_zero_eq_integral (t : ℝ) :
    biharmonicKernel t (0 : E) = ∫ ξ : E, biharmonicSymbol t ξ := by
  rw [biharmonicKernel_apply]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- Strict positivity of the biharmonic heat kernel at the origin for `t > 0`: `0 < k_t(0)`. -/
theorem biharmonicKernel_zero_pos {t : ℝ} (ht : 0 < t) :
    0 < biharmonicKernel t (0 : E) := by
  rw [biharmonicKernel_zero_eq_integral]
  exact integral_pos_of_integrable_nonneg_ne_zero
    (continuous_biharmonicSymbol t)
    (integrable_biharmonicSymbol ht)
    (biharmonicSymbol_nonneg t)
    (biharmonicSymbol_pos t (0 : E)).ne'

/-- **Fourth-order self-similar scaling of the biharmonic heat kernel.** For `t > 0`,
`k_t(x) = t ^ (-(finrank ℝ E : ℝ) / 4) * k_1(t ^ (-1 / 4 : ℝ) • x)`. -/
theorem biharmonicKernel_eq_rpow_smul {t : ℝ} (ht : 0 < t) (x : E) :
    biharmonicKernel t x =
      t ^ (-(Module.finrank ℝ E : ℝ) / 4) *
        biharmonicKernel 1 (t ^ (-1 / 4 : ℝ) • x) := by
  set c : ℝ := t ^ (-1 / 4 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
  have hc_pow : t * c ^ 4 = 1 := by
    rw [← Real.rpow_natCast c 4, ← Real.rpow_mul ht.le,
      show (-1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
  have hc_fin : c ^ Module.finrank ℝ E = t ^ (-(Module.finrank ℝ E : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  let f : E → ℂ := fun ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * (biharmonicSymbol t ξ : ℂ)
  have hchange := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E)) f
    (R := c⁻¹) (inv_nonneg.mpr hc_pos.le)
  rw [inv_inv] at hchange
  have hscale : ∫ ξ, f ξ = (c ^ Module.finrank ℝ E) • ∫ η, f (c • η) := by
    rw [hchange, inv_pow, smul_smul, mul_inv_cancel₀ (pow_pos hc_pos _).ne', one_smul]
  have hf_eq : (fun η ↦ f (c • η)) = fun η ↦
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (c • x) η : ℂ)) *
        (biharmonicSymbol 1 η : ℂ) := by
    ext η
    dsimp only [f]
    rw [biharmonicSymbol_smul t c η, hc_pow, inner_smul_right, real_inner_smul_left]
  rw [biharmonicKernel_apply, biharmonicKernel_apply]
  change (∫ ξ, f ξ).re = t ^ (-(Module.finrank ℝ E : ℝ) / 4) * _
  rw [hscale, hf_eq, hc_fin, Complex.real_smul, Complex.re_ofReal_mul]

/-- **Fourth-order self-similar scaling of iterated spatial derivatives.** For `t > 0` and `m : ℕ`,
`D^m k_t(x) = t ^ (-(finrank ℝ E + m : ℝ) / 4) • D^m k_1(t ^ (-1 / 4 : ℝ) • x)`. -/
theorem iteratedFDeriv_biharmonicKernel_eq_rpow_smul {t : ℝ} (ht : 0 < t) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (biharmonicKernel t) x =
      t ^ (-(Module.finrank ℝ E + m : ℝ) / 4) •
        iteratedFDeriv ℝ m (biharmonicKernel 1) (t ^ (-1 / 4 : ℝ) • x) := by
  set c : ℝ := t ^ (-1 / 4 : ℝ)
  have hK : (biharmonicKernel t : E → ℝ) =
      fun y : E ↦ (c ^ Module.finrank ℝ E) • biharmonicKernel 1 (c • y) := by
    funext y
    rw [biharmonicKernel_eq_rpow_smul ht y, smul_eq_mul, ← Real.rpow_natCast c,
      ← Real.rpow_mul ht.le]
    congr 2
    ring
  have hsmooth : ContDiffAt ℝ m (fun y : E ↦ biharmonicKernel 1 (c • y)) x :=
    (((contDiff_biharmonicKernel (E := E) one_pos).of_le (mod_cast le_top)).comp
      (contDiff_const_smul c)).contDiffAt
  rw [hK, iteratedFDeriv_const_smul_apply' hsmooth,
    iteratedFDeriv_comp_const_smul c
      ((contDiff_biharmonicKernel (E := E) one_pos).of_le (mod_cast le_top)),
    smul_smul, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 2
  push_cast
  ring

/-! ### 3. Integrability, `L^p` Scaling, Unit Mass, Fourier, Semigroup, and PDE -/

/-- For `t > 0`, the biharmonic heat kernel is integrable on `E`. -/
theorem integrable_biharmonicKernel {t : ℝ} (ht : 0 < t) :
    Integrable (biharmonicKernel t : E → ℝ) := by
  rw [← coe_biharmonicKernelSchwartz ht]
  exact (biharmonicKernelSchwartz (E := E) ht).integrable

/-- Every iterated spatial derivative of a real Schwartz function belongs to `L^p` for all
`p : ℝ≥0∞`. -/
private lemma memLp_iteratedFDeriv_schwartz_real (w : 𝓢(E, ℝ)) (m : ℕ) (p : ℝ≥0∞) :
    MemLp (iteratedFDeriv ℝ m (w : E → ℝ)) p volume := by
  set b := stdOrthonormalBasis ℝ E
  refine MemLp.mono' (g := fun x : E ↦ ∑ r : Fin m → Fin (Module.finrank ℝ E),
      ‖(∂^{fun j ↦ b (r j)} w : 𝓢(E, ℝ)) x‖)
    (memLp_finsetSum Finset.univ fun r _ ↦
      ((∂^{fun j ↦ b (r j)} w : 𝓢(E, ℝ)).memLp p volume).norm)
    ((w.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
    (ae_of_all _ fun x ↦
      ((iteratedFDeriv ℝ m (w : E → ℝ) x).opNorm_le_sum_norm_apply_orthonormalBasis
        (fun _ ↦ b)).trans_eq (Finset.sum_congr (by ext; simp) fun r _ ↦ by
          rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]))

/-- For `t > 0` and every `p : ℝ≥0∞`, the biharmonic heat kernel belongs to `L^p(E)`. -/
theorem memLp_biharmonicKernel {t : ℝ} (ht : 0 < t) (p : ℝ≥0∞) :
    MemLp (biharmonicKernel t : E → ℝ) p volume := by
  rw [← coe_biharmonicKernelSchwartz ht]
  exact (biharmonicKernelSchwartz (E := E) ht).memLp p volume

/-- For `t > 0`, every order `m : ℕ`, and every `p : ℝ≥0∞`,
`iteratedFDeriv ℝ m (biharmonicKernel t)` belongs to `L^p(E)`. -/
theorem memLp_iteratedFDeriv_biharmonicKernel {t : ℝ} (ht : 0 < t) (m : ℕ) (p : ℝ≥0∞) :
    MemLp (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ)) p volume := by
  rw [← coe_biharmonicKernelSchwartz ht]
  exact memLp_iteratedFDeriv_schwartz_real (biharmonicKernelSchwartz (E := E) ht) m p

/-- For `t > 0` and every order `m : ℕ`, `iteratedFDeriv ℝ m (biharmonicKernel t)` is integrable on
`E`. -/
theorem integrable_iteratedFDeriv_biharmonicKernel {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ)) :=
  memLp_one_iff_integrable.mp (memLp_iteratedFDeriv_biharmonicKernel ht m 1)

/-- **Exact `L^p` scaling of iterated spatial derivatives (`ENNReal` seminorm).** For `t > 0`,
`m : ℕ`, and `1 ≤ p ≤ ∞`,
`eLpNorm (D^m k_t) p = ENNReal.ofReal (t ^ (-(d / 4) * (1 - 1 / p.toReal) - m / 4)) *
eLpNorm (D^m k_1) p`. -/
theorem eLpNorm_iteratedFDeriv_biharmonicKernel_eq {t : ℝ} (ht : 0 < t) (m : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ)) p volume =
      ENNReal.ofReal
        (t ^ (-((Module.finrank ℝ E : ℝ) / 4) * (1 - 1 / p.toReal) - (m : ℝ) / 4)) *
        eLpNorm (iteratedFDeriv ℝ m (biharmonicKernel 1 : E → ℝ)) p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  set r : ℝ := t ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht _
  have hr_inv : r⁻¹ = t ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_neg ht.le]
    congr 1
    ring
  have hfun : iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) =
      t ^ (-(Module.finrank ℝ E + m : ℝ) / 4) •
        fun x : E ↦ iteratedFDeriv ℝ m (biharmonicKernel 1 : E → ℝ) (r⁻¹ • x) := by
    ext x
    rw [Pi.smul_apply, hr_inv, iteratedFDeriv_biharmonicKernel_eq_rpow_smul ht m x]
  rw [hfun, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume _ hr_pos.ne' p, ← mul_assoc]
  by_cases htop : p = (⊤ : ℝ≥0∞)
  · subst htop
    have ha : 0 < t ^ (-(Module.finrank ℝ E + m : ℝ) / 4) := Real.rpow_pos_of_pos ht _
    congr 1
    rw [Real.eNorm_eq_ofReal ha.le]
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, sub_zero]
    congr 1; congr 1; ring
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    have ha : 0 < t ^ (-(Module.finrank ℝ E + m : ℝ) / 4) := Real.rpow_pos_of_pos ht _
    congr 1
    rw [Real.eNorm_eq_ofReal ha.le, abs_of_pos hr_pos, ← ENNReal.ofReal_mul ha.le]
    congr 1
    have hdiv : 1 - 1 / p.toReal = (p.toReal - 1) / p.toReal := by field_simp [hp_pos.ne']
    rw [hdiv, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; field_simp [hp_pos.ne']; ring

/-- **Exact `L^p` scaling of iterated spatial derivatives (real-valued norm).** For `t > 0`,
`m : ℕ`, and `1 ≤ p ≤ ∞`,
`(eLpNorm (D^m k_t) p).toReal = t ^ (-(d / 4) * (1 - 1 / p.toReal) - m / 4) *
(eLpNorm (D^m k_1) p).toReal`. -/
theorem toReal_eLpNorm_iteratedFDeriv_biharmonicKernel_eq {t : ℝ} (ht : 0 < t) (m : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ)) p volume).toReal =
      t ^ (-((Module.finrank ℝ E : ℝ) / 4) * (1 - 1 / p.toReal) - (m : ℝ) / 4) *
        (eLpNorm (iteratedFDeriv ℝ m (biharmonicKernel 1 : E → ℝ)) p volume).toReal := by
  rw [eLpNorm_iteratedFDeriv_biharmonicKernel_eq ht m hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos ht _).le]

/-- Upper bound form of `PaperLib.BiharmonicHeat.eLpNorm_iteratedFDeriv_biharmonicKernel_eq` for
`t > 0`, `m : ℕ`, and `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_iteratedFDeriv_biharmonicKernel_le {t : ℝ} (ht : 0 < t) (m : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ)) p volume ≤
      ENNReal.ofReal
        (t ^ (-((Module.finrank ℝ E : ℝ) / 4) * (1 - 1 / p.toReal) - (m : ℝ) / 4)) *
        eLpNorm (iteratedFDeriv ℝ m (biharmonicKernel 1 : E → ℝ)) p volume :=
  (eLpNorm_iteratedFDeriv_biharmonicKernel_eq ht m hp).le

/-- **Exact `L^p` scaling of the biharmonic heat kernel.** For `t > 0` and `1 ≤ p ≤ ∞`,
`(eLpNorm k_t p).toReal = t ^ (-(d / 4) * (1 - 1 / p.toReal)) * (eLpNorm k_1 p).toReal`. -/
theorem toReal_eLpNorm_biharmonicKernel_eq {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (biharmonicKernel t : E → ℝ) p volume).toReal =
      t ^ (-((Module.finrank ℝ E : ℝ) / 4) * (1 - 1 / p.toReal)) *
        (eLpNorm (biharmonicKernel 1 : E → ℝ) p volume).toReal := by
  have h0 := toReal_eLpNorm_iteratedFDeriv_biharmonicKernel_eq (E := E) ht 0 hp
  have hn : ∀ {s : ℝ}, 0 < s →
      eLpNorm (iteratedFDeriv ℝ 0 (biharmonicKernel s : E → ℝ)) p volume =
        eLpNorm (biharmonicKernel s : E → ℝ) p volume := fun hs ↦
    eLpNorm_congr_norm_ae
      (((contDiff_biharmonicKernel hs).continuous_iteratedFDeriv
        (mod_cast le_top)).aestronglyMeasurable)
      (contDiff_biharmonicKernel hs).continuous.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ norm_iteratedFDeriv_zero)
  simpa [hn ht, hn one_pos] using h0

/-- **Exact `L^p` scaling of the Fréchet derivative of the biharmonic heat kernel.** For `t > 0`
and `1 ≤ p ≤ ∞`,
`(eLpNorm (fderiv ℝ k_t) p).toReal = t ^ (-(d / 4) * (1 - 1 / p.toReal) - 1 / 4) *
(eLpNorm (fderiv ℝ k_1) p).toReal`. -/
theorem toReal_eLpNorm_fderiv_biharmonicKernel_eq {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (fderiv ℝ (biharmonicKernel t : E → ℝ)) p volume).toReal =
      t ^ (-((Module.finrank ℝ E : ℝ) / 4) * (1 - 1 / p.toReal) - 1 / 4) *
        (eLpNorm (fderiv ℝ (biharmonicKernel 1 : E → ℝ)) p volume).toReal := by
  have h1 := toReal_eLpNorm_iteratedFDeriv_biharmonicKernel_eq (E := E) ht 1 hp
  have hn : ∀ {s : ℝ}, 0 < s →
      eLpNorm (iteratedFDeriv ℝ 1 (biharmonicKernel s : E → ℝ)) p volume =
        eLpNorm (fderiv ℝ (biharmonicKernel s : E → ℝ)) p volume := fun {s} hs ↦
    eLpNorm_congr_norm_ae
      (((contDiff_biharmonicKernel hs).continuous_iteratedFDeriv
        (mod_cast le_top)).aestronglyMeasurable)
      (((contDiff_biharmonicKernel hs).continuous_fderiv
        (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ norm_iteratedFDeriv_one (f := (biharmonicKernel s : E → ℝ)) (x := x))
  simpa [hn ht, hn one_pos] using h1

/-- **Exact `L^p` scaling of the gradient of the biharmonic heat kernel.** For `t > 0` and
`1 ≤ p ≤ ∞`,
`(eLpNorm (∇ k_t) p).toReal = t ^ (-(d / 4) * (1 - 1 / p.toReal) - 1 / 4) *
(eLpNorm (∇ k_1) p).toReal`. -/
theorem toReal_eLpNorm_gradient_biharmonicKernel_eq {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    (eLpNorm (∇ (biharmonicKernel t : E → ℝ)) p volume).toReal =
      t ^ (-((Module.finrank ℝ E : ℝ) / 4) * (1 - 1 / p.toReal) - 1 / 4) *
        (eLpNorm (∇ (biharmonicKernel 1 : E → ℝ)) p volume).toReal := by
  have hn : ∀ {s : ℝ}, 0 < s →
      eLpNorm (∇ (biharmonicKernel s : E → ℝ)) p volume =
        eLpNorm (fderiv ℝ (biharmonicKernel s : E → ℝ)) p volume := fun {s} hs ↦ by
    have hgrad_cont : Continuous (∇ (biharmonicKernel s : E → ℝ)) :=
      (toDual ℝ E).symm.continuous.comp
        ((contDiff_biharmonicKernel hs).continuous_fderiv (by simp))
    exact eLpNorm_congr_norm_ae hgrad_cont.aestronglyMeasurable
      (((contDiff_biharmonicKernel hs).continuous_fderiv (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (toDual ℝ E).symm.norm_map (fderiv ℝ (biharmonicKernel s : E → ℝ) x))
  rw [hn ht, hn one_pos]
  exact toReal_eLpNorm_fderiv_biharmonicKernel_eq ht hp

/-- **Fourier transform of the biharmonic heat kernel.** For `t > 0` and `ξ : E`,
`𝓕 (fun x ↦ (k_t(x) : ℂ)) ξ = (m_t(ξ) : ℂ)`. -/
theorem fourier_biharmonicKernel {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E ↦ (biharmonicKernel t x : ℂ)) ξ = (biharmonicSymbol t ξ : ℂ) := by
  have hcoe : (fun x : E ↦ (biharmonicKernel t x : ℂ)) =
      ⇑(𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht) : 𝓢(E, ℂ)) :=
    funext fun x ↦ (fourierInv_biharmonicSymbolSchwartz_apply ht x).symm
  rw [hcoe, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
    biharmonicSymbolSchwartz_apply]

/-- **Unit total mass of the biharmonic heat kernel.** For `t > 0`, `∫ x : E, k_t(x) = 1`. -/
@[simp]
theorem integral_biharmonicKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : E, biharmonicKernel t x = 1 := by
  have h0 := fourier_biharmonicKernel (E := E) ht 0
  rw [Real.fourier_eq] at h0
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h0
  rw [integral_complex_ofReal] at h0
  have hm0 : biharmonicSymbol t (0 : E) = 1 := by
    simp [biharmonicSymbol_apply]
  rw [hm0, Complex.ofReal_one] at h0
  exact Complex.ofReal_inj.mp h0

/-- **Zero mean of iterated spatial derivatives.** For `t > 0` and `m ≠ 0`,
`∫ x : E, D^m k_t(x) = 0`. -/
@[simp]
theorem integral_iteratedFDeriv_biharmonicKernel_eq_zero {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : m ≠ 0) :
    ∫ x : E, iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hD := contDiff_biharmonicKernel (E := E) ht
  ext v
  rw [ContinuousMultilinearMap.integral_apply
    (integrable_iteratedFDeriv_biharmonicKernel ht (k + 1)), zero_apply]
  set h : E → ℝ := fun y ↦ iteratedFDeriv ℝ k (biharmonicKernel t) y (Fin.tail v)
  have hh : Differentiable ℝ h := fun y ↦
    (hD.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k)
      y).continuousMultilinear_apply_const _
  have hderiv : ∀ x, iteratedFDeriv ℝ (k + 1) (biharmonicKernel t) x v = fderiv ℝ h x (v 0) :=
    fun x ↦ (hD.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k)
      x).iteratedFDeriv_succ_apply_left'
  have hint : ∀ n, Integrable fun x ↦ iteratedFDeriv ℝ n (biharmonicKernel t : E → ℝ) x :=
    fun n ↦ integrable_iteratedFDeriv_biharmonicKernel ht n
  simp only [hderiv]
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := fun _ : E ↦ (1 : ℝ))
    (g := h) (v := v 0) (by simp)
    (by simpa [← hderiv] using
      (ContinuousMultilinearMap.apply ℝ _ ℝ v).integrable_comp (hint (k + 1)))
    (by simpa using (ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.tail v)).integrable_comp (hint k))
    (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hh x)

/-- **Chapman–Kolmogorov semigroup identity.** For `t > 0` and `s > 0`,
`k_t ⋆ k_s = k_{t + s}`. -/
theorem biharmonicKernel_convolution_biharmonicKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    biharmonicKernel t ⋆ biharmonicKernel s = (biharmonicKernel (t + s) : E → ℝ) := by
  set Kt : 𝓢(E, ℂ) := 𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht)
  set Ks : 𝓢(E, ℂ) := 𝓕⁻ (biharmonicSymbolSchwartz (E := E) hs)
  set Kts : 𝓢(E, ℂ) := 𝓕⁻ (biharmonicSymbolSchwartz (E := E) (add_pos ht hs))
  have hschwartz : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) Kt Ks = Kts := by
    have hF : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) Kt Ks) = 𝓕 Kts := by
      ext ξ
      rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
        ContinuousLinearMap.mul_apply', FourierTransform.fourier_fourierInv_eq,
        FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq,
        biharmonicSymbolSchwartz_apply, biharmonicSymbolSchwartz_apply,
        biharmonicSymbolSchwartz_apply, ← Complex.ofReal_mul, biharmonicSymbol_apply,
        biharmonicSymbol_apply, biharmonicSymbol_apply, ← Real.exp_add]
      congr 2
      ring
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ hF
  funext x
  have hx := congrArg (fun f : 𝓢(E, ℂ) ↦ (f x).re) hschwartz
  rw [SchwartzMap.convolution_apply] at hx
  have hconv_eq : (Kt ⋆[ContinuousLinearMap.mul ℂ ℂ] Ks) x =
      (((biharmonicKernel t ⋆ biharmonicKernel s) x : ℝ) : ℂ) := by
    rw [convolution_def, convolution_def, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Kt, Ks, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, fourierInv_biharmonicSymbolSchwartz_apply, Complex.ofReal_mul]
  rw [hconv_eq, Complex.ofReal_re] at hx
  simpa only [Kts, fourierInv_biharmonicSymbolSchwartz_apply, Complex.ofReal_re] using hx

/-- Fourier transform of the biharmonic operator `Δ (Δ u)` on `𝓢(E, ℂ)`. -/
private lemma fourier_laplacian_laplacian_apply (u : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (Δ (Δ u)) ξ = ((2 * Real.pi * ‖ξ‖) ^ 4 : ℝ) • 𝓕 u ξ := by
  rw [SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_laplacian_apply, smul_smul]
  congr 1
  ring

/-- Identity `-Δ (Δ k_t)(x) = Re ∫_E exp(2π i ⟪x, ξ⟫) (-(2π ‖ξ‖)^4 m_t(ξ)) dξ` for `t > 0`. -/
private lemma neg_laplacian_laplacian_biharmonicKernel_eq {t : ℝ} (ht : 0 < t) (x : E) :
    -Δ (Δ (biharmonicKernel t : E → ℝ)) x =
      (∫ ξ : E, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        ((-(2 * Real.pi * ‖ξ‖) ^ 4 * biharmonicSymbol t ξ : ℝ) : ℂ)).re := by
  set Kℝ : 𝓢(E, ℝ) := biharmonicKernelSchwartz (E := E) ht
  set Kℂ : 𝓢(E, ℂ) := 𝓕⁻ (biharmonicSymbolSchwartz (E := E) ht)
  have hK : Kℝ.postcompCLM Complex.ofRealCLM = Kℂ := postcomp_ofReal_biharmonicKernelSchwartz ht
  have hpt : Δ (Δ (biharmonicKernel t : E → ℝ)) x = ((Δ (Δ Kℝ) : 𝓢(E, ℝ)) x : ℝ) := by
    have h1 : Δ (biharmonicKernel t : E → ℝ) = ⇑(Δ Kℝ : 𝓢(E, ℝ)) := by
      ext y
      rw [← coe_biharmonicKernelSchwartz ht, ← SchwartzMap.laplacian_apply]
    rw [h1, ← SchwartzMap.laplacian_apply]
  have hre : ((Δ (Δ Kℝ) : 𝓢(E, ℝ)) x : ℝ) = ((Δ (Δ Kℂ) : 𝓢(E, ℂ)) x).re := by
    have hc : (Δ (Δ Kℝ)).postcompCLM Complex.ofRealCLM = Δ (Δ Kℂ) := by
      rw [← hK, TauCeti.laplacian_postcompCLM, TauCeti.laplacian_postcompCLM]
    have hx := congrArg (fun f : 𝓢(E, ℂ) ↦ (f x).re) hc
    simpa [SchwartzMap.postcompCLM_apply] using hx
  have hw : (fun ξ : E ↦ ((2 * Real.pi * ‖ξ‖) ^ 4 : ℝ)).HasTemperateGrowth :=
    hasTemperateGrowth_two_pi_norm_pow_four
  have hF : (Δ (Δ Kℂ) : 𝓢(E, ℂ)) =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ ((2 * Real.pi * ‖ξ‖) ^ 4 : ℝ))
        (biharmonicSymbolSchwartz (E := E) ht)) := by
    have hF_eq : 𝓕 (Δ (Δ Kℂ)) =
        SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ ((2 * Real.pi * ‖ξ‖) ^ 4 : ℝ))
          (biharmonicSymbolSchwartz (E := E) ht) := by
      ext ξ
      rw [fourier_laplacian_laplacian_apply, SchwartzMap.smulLeftCLM_apply_apply hw]
      simp only [Kℂ, FourierTransform.fourier_fourierInv_eq]
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ hF_eq
  rw [hpt, hre, hF, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← Complex.neg_re,
    ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, biharmonicSymbolSchwartz_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, smul_eq_mul, real_inner_comm]
  have hexp_eq : Complex.exp (↑(2 * Real.pi * ⟪x, ξ⟫) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp_eq, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, mul_neg]
  exact Complex.ext rfl rfl

/-- **Pointwise biharmonic heat equation.** For `t > 0` and `x : E`, the biharmonic heat kernel
satisfies `∂_t k_t(x) = -Δ (Δ k_t)(x)`. -/
theorem hasDerivAt_biharmonicKernel {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ biharmonicKernel s x) (-Δ (Δ (biharmonicKernel t : E → ℝ)) x) t := by
  let F : ℝ → E → ℂ := fun s ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * (biharmonicSymbol s ξ : ℂ)
  let F' : ℝ → E → ℂ := fun s ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
      ((-(2 * Real.pi * ‖ξ‖) ^ 4 * biharmonicSymbol s ξ : ℝ) : ℂ)
  let bound : E → ℝ := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ 4 * biharmonicSymbol (t / 2) ξ
  have ht2 : 0 < t / 2 := half_pos ht
  have hw : (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ 4).HasTemperateGrowth :=
    hasTemperateGrowth_two_pi_norm_pow_four
  have hbound_int : Integrable bound volume := by
    refine (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ 4)
      (biharmonicSymbolSchwartz (E := E) ht2)).integrable.norm.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [bound]
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, biharmonicSymbolSchwartz_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (biharmonicSymbol_nonneg _ _)]
  have hs_nhds : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp (continuous_biharmonicSymbol s))).aestronglyMeasurable
  have hF_int : Integrable (F t) volume :=
    (integrable_biharmonicSymbol (E := E) ht).mono'
      (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp (continuous_biharmonicSymbol t))).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ (norm_fourier_phase_mul_symbol t x ξ).le)
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_norm).pow 4).neg.mul
            (continuous_biharmonicSymbol t)))).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂(volume : Measure E), ∀ s ∈ Ioi (t / 2), ‖F' s ξ‖ ≤ bound ξ := by
    refine ae_of_all _ fun ξ s hs ↦ ?_
    have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ))‖ = 1 := by
      have h0 := norm_fourier_phase_mul_symbol (0 : ℝ) x ξ
      simpa [biharmonicSymbol_apply] using h0
    dsimp only [F', bound]
    rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ 4),
      abs_of_pos (biharmonicSymbol_pos s ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [biharmonicSymbol_apply, biharmonicSymbol_apply]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mem_Ioi.mp hs, pow_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖) 4])
  have h_diff : ∀ᵐ ξ ∂(volume : Measure E), ∀ s ∈ Ioi (t / 2),
      HasDerivAt (F · ξ) (F' s ξ) s := by
    refine ae_of_all _ fun ξ s _ ↦ ?_
    dsimp only [F, F']
    have hreal : HasDerivAt (fun r : ℝ ↦ biharmonicSymbol r ξ)
        (-(2 * Real.pi * ‖ξ‖) ^ 4 * biharmonicSymbol s ξ) s := by
      have heq : (fun r : ℝ ↦ biharmonicSymbol r ξ) =
          fun r : ℝ ↦ Real.exp (r * (-(2 * Real.pi * ‖ξ‖) ^ 4)) := by
        ext r
        rw [biharmonicSymbol_apply]
        congr 1
        ring
      rw [heq]
      refine (((hasDerivAt_id s).mul_const (-(2 * Real.pi * ‖ξ‖) ^ 4)).exp).congr_deriv ?_
      rw [id_eq, one_mul]
      have hsym : Real.exp (s * -(2 * Real.pi * ‖ξ‖) ^ 4) = biharmonicSymbol s ξ := by
        rw [biharmonicSymbol_apply]
        congr 1
        ring
      rw [hsym]
      ring
    have hc : HasDerivAt (fun r : ℝ ↦ (biharmonicSymbol r ξ : ℂ))
        ((-(2 * Real.pi * ‖ξ‖) ^ 4 * biharmonicSymbol s ξ : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    exact hc.const_mul _
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  have hre_deriv := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hparam
  rw [neg_laplacian_laplacian_biharmonicKernel_eq ht x]
  exact hre_deriv

/-! ### 4. Vanishing Second Moments and Strict `L^1` Lower Bound (`1 < ‖k_t‖_{L^1}`) -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Second directional derivative of `biharmonicSymbolSchwartz ht` at frequency `0` vanishes,
because the exponent `-t (2π ‖ξ‖)^4` vanishes to fourth order at the origin. -/
private lemma iterate_two_lineDerivOp_biharmonicSymbolSchwartz_zero {t : ℝ} (ht : 0 < t)
    (v : E) :
    (((∂_{v})^[2] (biharmonicSymbolSchwartz (E := E) ht) : 𝓢(E, ℂ)) 0) = 0 := by
  set σ : 𝓢(E, ℂ) := biharmonicSymbolSchwartz (E := E) ht
  set a : ℝ := t * (2 * Real.pi) ^ 4 * ‖v‖ ^ 4
  set g : ℝ → ℂ := fun r ↦ (Real.exp (-a * r ^ 4) : ℂ)
  have hcomp : (fun r : ℝ ↦ σ (r • v)) = g := by
    ext r
    simp only [σ, g, a, biharmonicSymbolSchwartz_apply, biharmonicSymbol_apply, norm_smul,
      Real.norm_eq_abs]
    congr 2
    have hr4 : |r| ^ 4 = r ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    linear_combination -t * (2 * Real.pi) ^ 4 * ‖v‖ ^ 4 * hr4
  have hslice1 : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ σ (s • v)) ((∂_{v} σ : 𝓢(E, ℂ)) (r • v)) r :=
    fun r ↦ by
      have hd := (σ.hasFDerivAt (r • v)).comp_hasDerivAt r ((hasDerivAt_id r).smul_const v)
      rw [one_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hslice2 : HasDerivAt (fun r : ℝ ↦ (∂_{v} σ : 𝓢(E, ℂ)) (r • v))
      (((∂_{v})^[2] σ : 𝓢(E, ℂ)) 0) 0 := by
    have hd := ((∂_{v} σ : 𝓢(E, ℂ)).hasFDerivAt (0 • v)).comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).smul_const v)
    rw [one_smul, zero_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv] at hd
    change HasDerivAt (⇑(∂_{v} σ : 𝓢(E, ℂ)) ∘ fun y : ℝ ↦ id y • v)
      (((∂_{v})^[2] σ : 𝓢(E, ℂ)) 0) 0 at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hg1 : ∀ r : ℝ, HasDerivAt g (((-4 * a * r ^ 3 * Real.exp (-a * r ^ 4) : ℝ) : ℂ)) r :=
    fun r ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ -a * s ^ 4) (-a * (4 * r ^ 3)) r := by
        simpa using ((hasDerivAt_pow 4 r).const_mul (-a))
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s ^ 4))
          (-4 * a * r ^ 3 * Real.exp (-a * r ^ 4)) r := by
        refine hp.exp.congr_deriv ?_
        ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hexp
  have hd_eq : (fun r : ℝ ↦ (∂_{v} σ : 𝓢(E, ℂ)) (r • v)) =
      fun r : ℝ ↦ ((-4 * a * r ^ 3 * Real.exp (-a * r ^ 4) : ℝ) : ℂ) := by
    ext r
    exact (hslice1 r).unique (hcomp ▸ hg1 r)
  have hg2 : HasDerivAt (fun r : ℝ ↦ ((-4 * a * r ^ 3 * Real.exp (-a * r ^ 4) : ℝ) : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -4 * a * r ^ 3) 0 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (-4 * a)).congr_deriv (by norm_num)
    have hp : HasDerivAt (fun s : ℝ ↦ -a * s ^ 4) 0 0 :=
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul (-a)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r ^ 4)) 0 0 :=
      hp.exp.congr_deriv (by norm_num)
    have hprod : HasDerivAt (fun r : ℝ ↦ -4 * a * r ^ 3 * Real.exp (-a * r ^ 4)) 0 0 :=
      (h1.mul h2).congr_deriv (by norm_num)
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hprod
    rwa [ContinuousLinearMap.map_zero] at hc
  exact hslice2.unique (hd_eq ▸ hg2)

/-- Vanishing second directional moment of the biharmonic heat kernel:
`∫ x : E, ⟪x, v⟫ ^ 2 * k_t(x) = 0` for every `t > 0` and `v : E`. -/
private lemma integral_inner_sq_mul_biharmonicKernel_eq_zero {t : ℝ} (ht : 0 < t) (v : E) :
    ∫ x : E, ⟪x, v⟫ ^ 2 * biharmonicKernel t x = 0 := by
  set σ : 𝓢(E, ℂ) := biharmonicSymbolSchwartz (E := E) ht
  set ψ : 𝓢(E, ℂ) := 𝓕⁻ ((∂_{v})^[2] σ)
  have hψ_apply : ∀ x : E, ψ x =
      ((-(2 * Real.pi) ^ 2 * (⟪x, v⟫ ^ 2 * biharmonicKernel t x) : ℝ) : ℂ) := fun x ↦ by
    dsimp only [ψ]
    rw [SchwartzMap.fourierInv_iterate_lineDerivOp_apply,
      fourierInv_biharmonicSymbolSchwartz_apply ht, smul_eq_mul]
    have hpow : (-(2 * (Real.pi : ℂ) * Complex.I) * (⟪x, v⟫ : ℂ)) ^ 2 =
        ((-(2 * Real.pi) ^ 2 * ⟪x, v⟫ ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination 4 * (Real.pi : ℂ) ^ 2 * (⟪x, v⟫ : ℂ) ^ 2 * Complex.I_sq
    rw [hpow]
    push_cast
    ring
  have hF0 : 𝓕 (ψ : E → ℂ) 0 = 0 := by
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (𝓕⁻ ((∂_{v})^[2] σ)) : 𝓢(E, ℂ)) 0 = 0
    rw [FourierTransform.fourier_fourierInv_eq]
    exact iterate_two_lineDerivOp_biharmonicSymbolSchwartz_zero ht v
  rw [Real.fourier_eq] at hF0
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, hψ_apply] at hF0
  rw [integral_complex_ofReal] at hF0
  have hreal0 : ∫ x : E, -(2 * Real.pi) ^ 2 * (⟪x, v⟫ ^ 2 * biharmonicKernel t x) = 0 :=
    Complex.ofReal_eq_zero.mp hF0
  rw [integral_const_mul] at hreal0
  have hpi : -(2 * Real.pi) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (by positivity))
  exact (mul_eq_zero.mp hreal0).resolve_left hpi

/-- **Strict `L^1` lower bound for the biharmonic heat kernel.** In positive dimension
`0 < Module.finrank ℝ E` and at every positive time `t > 0`, the biharmonic heat kernel changes
sign, so its `L^1` norm strictly exceeds its unit integral: `1 < ∫ x : E, |k_t(x)|`. -/
theorem one_lt_integral_abs_biharmonicKernel (hdim : 0 < Module.finrank ℝ E) {t : ℝ}
    (ht : 0 < t) :
    1 < ∫ x : E, |biharmonicKernel t x| := by
  have hcont : Continuous (biharmonicKernel t : E → ℝ) :=
    (contDiff_biharmonicKernel (E := E) ht).continuous
  have hint : Integrable (biharmonicKernel t : E → ℝ) := integrable_biharmonicKernel ht
  have hle : (1 : ℝ) ≤ ∫ x : E, |biharmonicKernel t x| := by
    rw [← integral_biharmonicKernel (E := E) ht]
    exact integral_mono hint hint.abs fun x ↦ le_abs_self _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdiff_nonneg : ∀ x : E, 0 ≤ |biharmonicKernel t x| - biharmonicKernel t x :=
    fun x ↦ sub_nonneg.mpr (le_abs_self _)
  have hint_diff : Integrable (fun x : E ↦ |biharmonicKernel t x| - biharmonicKernel t x) :=
    hint.abs.sub hint
  have hint_zero : ∫ x : E, (|biharmonicKernel t x| - biharmonicKernel t x) = 0 := by
    rw [integral_sub hint.abs hint, ← heq, integral_biharmonicKernel ht, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg hdiff_nonneg hint_diff).mp hint_zero
  have hpt : (fun x : E ↦ |biharmonicKernel t x| - biharmonicKernel t x) = 0 :=
    (hcont.abs.sub hcont).ae_eq_iff_eq volume continuous_zero |>.mp hae
  have hnonneg : ∀ x : E, 0 ≤ biharmonicKernel t x := fun x ↦ by
    have hx : |biharmonicKernel t x| = biharmonicKernel t x :=
      sub_eq_zero.mp (congrFun hpt x)
    rw [← hx]
    exact abs_nonneg _
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  set v : E := stdOrthonormalBasis ℝ E i₀
  have hv_norm : ‖v‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 i₀
  have hv_inner : ⟪v, v⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have hmom_cont : Continuous (fun x : E ↦ ⟪x, v⟫ ^ 2 * biharmonicKernel t x) :=
    ((continuous_id.inner continuous_const).pow 2).mul hcont
  have hmom_int : Integrable (fun x : E ↦ ⟪x, v⟫ ^ 2 * biharmonicKernel t x) := by
    have hnorm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖(biharmonicKernelSchwartz (E := E) ht) x‖) :=
      (biharmonicKernelSchwartz (E := E) ht).integrable_pow_mul_norm_iteratedFDeriv 2 0
        |>.congr (ae_of_all _ fun x ↦ by simp)
    refine hnorm2.mono' hmom_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [biharmonicKernelSchwartz_apply ht, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
      _ = ‖x‖ ^ 2 := by rw [hv_norm, mul_one]
  have hmom_nonneg : ∀ x : E, 0 ≤ ⟪x, v⟫ ^ 2 * biharmonicKernel t x :=
    fun x ↦ mul_nonneg (sq_nonneg _) (hnonneg x)
  have hmom_ae := (integral_eq_zero_iff_of_nonneg hmom_nonneg hmom_int).mp
    (integral_inner_sq_mul_biharmonicKernel_eq_zero ht v)
  have hmom_pt : (fun x : E ↦ ⟪x, v⟫ ^ 2 * biharmonicKernel t x) = 0 :=
    (hmom_cont.ae_eq_iff_eq volume continuous_zero).mp hmom_ae
  have hk_pos : 0 < biharmonicKernel t (0 : E) := biharmonicKernel_zero_pos ht
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (biharmonicKernel t 0 / 2) (half_pos hk_pos)
  set x₀ : E := (δ / 2) • v
  have hx₀_ball : dist x₀ 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ_pos).le, hv_norm, mul_one]
    exact half_lt_self hδ_pos
  have hk_x₀_pos : 0 < biharmonicKernel t x₀ := by
    have hd := hδ hx₀_ball
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hx₀_inner : ⟪x₀, v⟫ ^ 2 ≠ 0 := by
    rw [real_inner_smul_left, hv_inner, mul_one]
    exact pow_ne_zero 2 (half_pos hδ_pos).ne'
  have hzero_x₀ : ⟪x₀, v⟫ ^ 2 * biharmonicKernel t x₀ = 0 := congrFun hmom_pt x₀
  exact mul_ne_zero hx₀_inner hk_x₀_pos.ne' hzero_x₀

/-- **Strict `L^1` seminorm lower bound (`eLpNorm` form).** For `0 < Module.finrank ℝ E` and
`t > 0`, `1 < (eLpNorm (biharmonicKernel t) 1 volume).toReal`. -/
theorem one_lt_toReal_eLpNorm_biharmonicKernel (hdim : 0 < Module.finrank ℝ E) {t : ℝ}
    (ht : 0 < t) :
    1 < (eLpNorm (biharmonicKernel t : E → ℝ) 1 volume).toReal := by
  have heq : (eLpNorm (biharmonicKernel t : E → ℝ) 1 volume).toReal =
      ∫ x : E, |biharmonicKernel t x| := by
    rw [← coe_biharmonicKernelSchwartz ht, ← SchwartzMap.norm_toLp,
      SchwartzMap.norm_toLp_one]
    simp [Real.norm_eq_abs]
  rw [heq]
  exact one_lt_integral_abs_biharmonicKernel hdim ht

end Kernel

/-! ### 5. Approximate Identity as `t → 0⁺` and Time Continuity in `L^1` and `L^p` -/

section ApproximateIdentityAndTimeContinuity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Concentration of the absolute biharmonic heat kernel: as `t → 0⁺`, the integral of `|k_t|`
outside any open ball `ball 0 r` (`r > 0`) tends to `0`. -/
theorem tendsto_setIntegral_abs_compl_ball_biharmonicKernel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ ∫ z in (ball (0 : E) r)ᶜ, |biharmonicKernel t z|) (𝓝[>] 0) (𝓝 0) := by
  have hint1 : Integrable (fun y : E ↦ |biharmonicKernel 1 y|) :=
    (integrable_biharmonicKernel (E := E) one_pos).abs
  have hball_lim : Tendsto (fun R : ℝ ↦ ∫ y in closedBall (0 : E) R, |biharmonicKernel 1 y|)
      atTop (𝓝 (∫ y : E, |biharmonicKernel 1 y|)) :=
    (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated hint1
  have hcompl_lim : Tendsto (fun R : ℝ ↦ ∫ y in (closedBall (0 : E) R)ᶜ, |biharmonicKernel 1 y|)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∫ y : E, |biharmonicKernel 1 y|)).sub hball_lim
    rw [sub_self] at hsub
    exact hsub.congr fun _ ↦ (setIntegral_compl measurableSet_closedBall hint1).symm
  have hscale_top : Tendsto (fun t : ℝ ↦ t ^ (-1 / 4 : ℝ) * (r / 2)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).atTop_mul_const (half_pos hr)
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun _ _ ↦
      setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ abs_nonneg _)
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_) (hcompl_lim.comp hscale_top)
  dsimp only [Function.comp_apply]
  set c : ℝ := t ^ (-1 / 4 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
  have hc_fin : c ^ Module.finrank ℝ E = t ^ (-(Module.finrank ℝ E : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
  have hrew : ∫ z in (ball (0 : E) r)ᶜ, |biharmonicKernel t z| =
      (c ^ Module.finrank ℝ E) * ∫ z in (ball (0 : E) r)ᶜ, |biharmonicKernel 1 (c • z)| := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball.compl fun z _ ↦ ?_
    rw [biharmonicKernel_eq_rpow_smul ht z, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht _), hc_fin]
  rw [hrew, Measure.setIntegral_comp_smul_of_pos volume (fun y : E ↦ |biharmonicKernel 1 y|)
      (ball (0 : E) r)ᶜ hc_pos, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hc_pos _).ne', one_mul]
  refine setIntegral_mono_set hint1.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
    (ae_of_all _ fun y hy ↦ ?_)
  rcases hy with ⟨z, hz, rfl⟩
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul, Real.norm_of_nonneg hc_pos.le]
  exact (mul_lt_mul_of_pos_left (half_lt_self hr) hc_pos).trans_le
    (mul_le_mul_of_nonneg_left hz hc_pos.le)

/-- **Concentration of the biharmonic heat kernel.** As `t → 0⁺`, the integral of `k_t` outside
any open ball `ball 0 r` (`r > 0`) tends to `0`. -/
theorem tendsto_setIntegral_compl_ball_biharmonicKernel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ ∫ z in (ball (0 : E) r)ᶜ, biharmonicKernel t z) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun _ _ ↦
        (norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_ball.compl fun _ _ ↦ Real.norm_eq_abs _))
      (tendsto_setIntegral_abs_compl_ball_biharmonicKernel (E := E) hr)

section BanachTarget

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Approximate-identity estimate for the biharmonic heat kernel.** -/
private theorem norm_biharmonicKernel_convolution_sub_le {t : ℝ} (ht : 0 < t)
    {g : E → F} (hg : AEStronglyMeasurable g) {M : ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) (a : F)
    {r ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ z ∈ ball (0 : E) r, ‖g (x - z) - a‖ ≤ ε) :
    ‖(biharmonicKernel t ⋆ g) x - a‖ ≤
      ε * (∫ z : E, |biharmonicKernel 1 z|) +
        (M + ‖a‖) * ∫ z in (ball (0 : E) r)ᶜ, |biharmonicKernel t z| := by
  have hK := integrable_biharmonicKernel (E := E) ht
  have hqmp := quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x
  have hg' : ∀ᵐ z, ‖g (x - z)‖ ≤ M := hqmp.ae hM
  have hint : Integrable fun z ↦ biharmonicKernel t z • g (x - z) :=
    hK.smul_of_top_left (memLp_top_of_bound (hg.comp_quasiMeasurePreserving hqmp) M hg')
  have hKr : Integrable ((ball (0 : E) r)ᶜ.indicator fun z ↦ |biharmonicKernel t z|) :=
    hK.abs.indicator measurableSet_ball.compl
  have hdiff : (biharmonicKernel t ⋆ g) x - a = ∫ z, biharmonicKernel t z • (g (x - z) - a) := by
    simp_rw [smul_sub]
    rw [integral_sub hint (hK.smul_const a), integral_smul_const, integral_biharmonicKernel ht,
      one_smul, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
  have hL1_scale : ∫ z : E, |biharmonicKernel t z| = ∫ z : E, |biharmonicKernel 1 z| := by
    have heq := toReal_eLpNorm_biharmonicKernel_eq (E := E) ht (p := 1) le_rfl
    have hnorm : ∀ {s : ℝ}, 0 < s →
        (eLpNorm (biharmonicKernel s : E → ℝ) 1 volume).toReal =
          ∫ z : E, |biharmonicKernel s z| := fun {s} hs ↦ by
      rw [← coe_biharmonicKernelSchwartz hs, ← SchwartzMap.norm_toLp, SchwartzMap.norm_toLp_one]
      simp [Real.norm_eq_abs]
    rw [← hnorm ht, ← hnorm one_pos, heq, ENNReal.toReal_one, div_one, sub_self, mul_zero,
      Real.rpow_zero, one_mul]
  rw [hdiff]
  refine (norm_integral_le_of_norm_le
    ((hK.abs.const_mul ε).add (hKr.const_mul (M + ‖a‖))) ?_).trans_eq ?_
  · filter_upwards [hg'] with z hz
    rw [norm_smul, Real.norm_eq_abs, Pi.add_apply]
    by_cases hzr : z ∈ ball (0 : E) r
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hzr), mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hε z hzr) (abs_nonneg _)
    · rw [indicator_of_mem (mem_compl hzr)]
      calc |biharmonicKernel t z| * ‖g (x - z) - a‖
          ≤ |biharmonicKernel t z| * (M + ‖a‖) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (abs_nonneg _)
        _ ≤ ε * |biharmonicKernel t z| + (M + ‖a‖) * |biharmonicKernel t z| := by
            nlinarith [mul_nonneg hε₀ (abs_nonneg (biharmonicKernel t z))]
  · rw [Pi.add_def, integral_add (hK.abs.const_mul ε) (hKr.const_mul (M + ‖a‖)),
      integral_const_mul, integral_const_mul, hL1_scale,
      integral_indicator measurableSet_ball.compl]

/-- **Pointwise / joint convergence at a continuity point.** Let `g : E → F` be a.e. strongly
measurable, essentially bounded, and continuous at `x₀`. Then `(k_t ⋆ g)(x) → g(x₀)` as
`(t, x) → (0⁺, x₀)`. -/
theorem tendsto_biharmonicKernel_convolution_of_continuousAt {g : E → F}
    (hg : AEStronglyMeasurable g) {M : ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M) {x₀ : E}
    (hx₀ : ContinuousAt g x₀) :
    Tendsto (fun p : ℝ × E ↦ (biharmonicKernel p.1 ⋆ g) p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (g x₀)) := by
  set I₁ : ℝ := ∫ z : E, |biharmonicKernel 1 z|
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set L : ℝ := I₁ + 1
  have hL_pos : 0 < L := by linarith
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set ε' : ℝ := ε / (2 * L)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp hx₀ ε' hε'_pos
  have htail := (tendsto_setIntegral_abs_compl_ball_biharmonicKernel (E := E)
    (half_pos hδ)).const_mul (M + ‖g x₀‖)
  rw [mul_zero] at htail
  filter_upwards [((htail.eventually (gt_mem_nhds (half_pos hε))).and
    self_mem_nhdsWithin).prod_mk (ball_mem_nhds x₀ (half_pos hδ))] with ⟨t, x⟩ ⟨⟨htx, ht⟩, hx⟩
  rw [dist_eq_norm]
  have hnear : ε' * I₁ ≤ ε / 2 := by
    calc ε' * I₁ ≤ ε' * L := mul_le_mul_of_nonneg_left (by linarith) hε'_pos.le
      _ = ε / 2 := by dsimp [ε']; field_simp [hL_pos.ne']
  refine (norm_biharmonicKernel_convolution_sub_le (r := δ / 2) ht hg hM x (g x₀) hε'_pos.le
    fun z hz ↦ ?_).trans_lt (by linarith)
  rw [mem_ball_zero_iff] at hz
  rw [← dist_eq_norm]
  refine (hgδ ?_).le
  calc dist (x - z) x₀ ≤ dist x x₀ + ‖z‖ := by
        rw [dist_eq_norm, dist_eq_norm, sub_right_comm]; exact norm_sub_le _ _
    _ < δ := by linarith

/-- **Uniform convergence for bounded uniformly continuous data.** For `g : E →ᵇ F` uniformly
continuous, `k_t ⋆ g → g` uniformly on `E` as `t → 0⁺`. -/
theorem tendstoUniformly_biharmonicKernel_convolution (g : E →ᵇ F) (hg : UniformContinuous g) :
    TendstoUniformly (fun t ↦ biharmonicKernel t ⋆ ⇑g) g (𝓝[>] 0) := by
  set I₁ : ℝ := ∫ z : E, |biharmonicKernel 1 z|
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set L : ℝ := I₁ + 1
  have hL_pos : 0 < L := by linarith
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  set ε' : ℝ := ε / (2 * L)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp hg ε' hε'_pos
  have htail := (tendsto_setIntegral_abs_compl_ball_biharmonicKernel (E := E) hδ).const_mul
    (2 * ‖g‖)
  rw [mul_zero] at htail
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin]
    with t htx (ht : 0 < t) x
  have htail₀ : 0 ≤ ∫ z in (ball (0 : E) δ)ᶜ, |biharmonicKernel t z| :=
    setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ abs_nonneg _
  have hnear : ε' * I₁ ≤ ε / 2 := by
    calc ε' * I₁ ≤ ε' * L := mul_le_mul_of_nonneg_left (by linarith) hε'_pos.le
      _ = ε / 2 := by dsimp [ε']; field_simp [hL_pos.ne']
  rw [dist_comm, dist_eq_norm]
  refine (norm_biharmonicKernel_convolution_sub_le (r := δ) ht g.continuous.aestronglyMeasurable
    (ae_of_all _ g.norm_coe_le_norm) x (g x) hε'_pos.le fun z hz ↦ ?_).trans_lt ?_
  · rw [← dist_eq_norm]
    refine (hgδ ?_).le
    rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← mem_ball_zero_iff]
  · nlinarith [g.norm_coe_le_norm x]

/-- **Strong `L^p` approximate identity.** For `1 ≤ p < ∞` and `f : Lp F p volume`,
`convolutionLp hp (biharmonicKernel t) volume f → f` in `L^p` as `t → 0⁺`. -/
theorem tendsto_convolutionLp_biharmonicKernel {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (⊤ : ℝ≥0∞)) (f : Lp F p (volume : Measure E)) :
    Tendsto (fun t : ℝ ↦ convolutionLp hp (biharmonicKernel t) volume f) (𝓝[>] 0) (𝓝 f) := by
  set g : E → Lp F p (volume : Measure E) := fun y ↦ volume.translateLp p y f
  have hg : Continuous g := Measure.continuous_translateLp hp f
  have h := tendsto_biharmonicKernel_convolution_of_continuousAt hg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (LinearIsometryEquiv.norm_map (volume.translateLp p y) f).le)
    (x₀ := 0) hg.continuousAt
  simp only [g, Measure.translateLp_zero] at h
  refine (h.comp (tendsto_id.prodMk tendsto_const_nhds)).congr'
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply, id_eq, convolution_lsmul, zero_sub,
    convolutionLp_apply hp (integrable_biharmonicKernel ht)]

end BanachTarget

/-- Polynomial decay `(1 + ‖y‖) ^ M * ‖D^k k_1(y)‖ ≤ B` for unit-time derivatives of the biharmonic
heat kernel, derived directly from `SchwartzMap.decay'` on `biharmonicKernelSchwartz one_pos`. -/
private lemma exists_one_add_norm_pow_mul_iteratedFDeriv_biharmonicKernel_one_le (k M : ℕ) :
    ∃ B ≥ 0, ∀ y : E,
      (1 + ‖y‖) ^ M * ‖iteratedFDeriv ℝ k (biharmonicKernel 1 : E → ℝ) y‖ ≤ B := by
  set K₁ : 𝓢(E, ℝ) := biharmonicKernelSchwartz (E := E) one_pos
  obtain ⟨C₀, hC₀⟩ := K₁.decay' 0 k
  obtain ⟨C₁, hC₁⟩ := K₁.decay' M k
  have h0_nn : 0 ≤ max C₀ 0 := le_max_right _ _
  have h1_nn : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨(2 : ℝ) ^ M * (max C₀ 0 + max C₁ 0), by positivity, fun y ↦ ?_⟩
  have hK_eq : (biharmonicKernel 1 : E → ℝ) = (K₁ : E → ℝ) :=
    (coe_biharmonicKernelSchwartz (E := E) one_pos).symm
  rw [hK_eq]
  have hy0 : ‖iteratedFDeriv ℝ k (K₁ : E → ℝ) y‖ ≤ max C₀ 0 := by
    have h := hC₀ y
    rw [pow_zero, one_mul] at h
    exact h.trans (le_max_left _ _)
  have hyM : ‖y‖ ^ M * ‖iteratedFDeriv ℝ k (K₁ : E → ℝ) y‖ ≤ max C₁ 0 :=
    (hC₁ y).trans (le_max_left _ _)
  have hbin : (1 + ‖y‖) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖y‖ ^ M) := by
    by_cases hy : ‖y‖ ≤ 1
    · calc (1 + ‖y‖) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ ≤ (2 : ℝ) ^ M * (1 + ‖y‖ ^ M) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg y) M])
    · push Not at hy
      calc (1 + ‖y‖) ^ M ≤ (2 * ‖y‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = (2 : ℝ) ^ M * ‖y‖ ^ M := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ M * (1 + ‖y‖ ^ M) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + ‖y‖) ^ M * ‖iteratedFDeriv ℝ k (K₁ : E → ℝ) y‖
      ≤ ((2 : ℝ) ^ M * (1 + ‖y‖ ^ M)) * ‖iteratedFDeriv ℝ k (K₁ : E → ℝ) y‖ :=
        mul_le_mul_of_nonneg_right hbin (norm_nonneg _)
    _ = (2 : ℝ) ^ M * (‖iteratedFDeriv ℝ k (K₁ : E → ℝ) y‖ +
          ‖y‖ ^ M * ‖iteratedFDeriv ℝ k (K₁ : E → ℝ) y‖) := by ring
    _ ≤ (2 : ℝ) ^ M * (max C₀ 0 + max C₁ 0) :=
        mul_le_mul_of_nonneg_left (add_le_add hy0 hyM) (by positivity)

/-- Pointwise time-derivative bound for `s ↦ D^m k_s(x)` on `[t₀ / 2, 2 * t₀]`, dominated by a
decaying Japanese-bracket profile `(1 + ‖x‖) ^ (-N)` of arbitrary order `N : ℕ`. -/
private lemma exists_time_deriv_iteratedFDeriv_biharmonicKernel_bound {t₀ : ℝ} (ht₀ : 0 < t₀)
    (m N : ℕ) :
    ∃ C > 0, ∀ x : E, ∀ s ∈ Icc (t₀ / 2) (2 * t₀),
      ∃ d : E [×m]→L[ℝ] ℝ,
        HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ m (biharmonicKernel τ : E → ℝ) x) d s ∧
        ‖d‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  set a : ℝ := (Module.finrank ℝ E + m : ℝ) / 4
  set Ψ : E → E [×m]→L[ℝ] ℝ := iteratedFDeriv ℝ m (biharmonicKernel 1 : E → ℝ)
  set Φ : E → E [×m]→L[ℝ] ℝ := fun y ↦ -a • Ψ y + (-1 / 4 : ℝ) • fderiv ℝ Ψ y y
  have hΨ_smooth : ContDiff ℝ ∞ Ψ :=
    (contDiff_biharmonicKernel (E := E) one_pos).iteratedFDeriv_right (by simp)
  obtain ⟨B₀, hB₀, hB₀_bd⟩ :=
    exists_one_add_norm_pow_mul_iteratedFDeriv_biharmonicKernel_one_le (E := E) m N
  obtain ⟨B₁, hB₁, hB₁_bd⟩ :=
    exists_one_add_norm_pow_mul_iteratedFDeriv_biharmonicKernel_one_le (E := E) (m + 1) (N + 1)
  have hΦ_bd : ∀ y : E, (1 + ‖y‖) ^ N * ‖Φ y‖ ≤ |a| * B₀ + (1 / 4 : ℝ) * B₁ := fun y ↦ by
    have hnormΦ : ‖Φ y‖ ≤ |a| * ‖Ψ y‖ + (1 / 4 : ℝ) * (‖fderiv ℝ Ψ y‖ * ‖y‖) := by
      calc ‖-a • Ψ y + (-1 / 4 : ℝ) • fderiv ℝ Ψ y y‖
          ≤ ‖-a • Ψ y‖ + ‖(-1 / 4 : ℝ) • fderiv ℝ Ψ y y‖ := norm_add_le _ _
        _ ≤ |a| * ‖Ψ y‖ + (1 / 4 : ℝ) * (‖fderiv ℝ Ψ y‖ * ‖y‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
              show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num]
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
    have hfderiv_eq : ‖fderiv ℝ Ψ y‖ =
        ‖iteratedFDeriv ℝ (m + 1) (biharmonicKernel 1 : E → ℝ) y‖ := by
      have h1 := norm_iteratedFDeriv_iteratedFDeriv (𝕜 := ℝ)
        (biharmonicKernel 1 : E → ℝ) 1 m y
      rwa [norm_iteratedFDeriv_one, Nat.one_add] at h1
    calc (1 + ‖y‖) ^ N * ‖Φ y‖
        ≤ (1 + ‖y‖) ^ N * (|a| * ‖Ψ y‖ + (1 / 4 : ℝ) * (‖fderiv ℝ Ψ y‖ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left hnormΦ (by positivity)
      _ ≤ |a| * ((1 + ‖y‖) ^ N * ‖Ψ y‖) +
            (1 / 4 : ℝ) * ((1 + ‖y‖) ^ (N + 1) *
              ‖iteratedFDeriv ℝ (m + 1) (biharmonicKernel 1 : E → ℝ) y‖) := by
          rw [hfderiv_eq, pow_succ]
          nlinarith [norm_nonneg (iteratedFDeriv ℝ (m + 1) (biharmonicKernel 1 : E → ℝ) y),
            pow_nonneg (by positivity : 0 ≤ 1 + ‖y‖) N]
      _ ≤ |a| * B₀ + (1 / 4 : ℝ) * B₁ := add_le_add
          (mul_le_mul_of_nonneg_left (hB₀_bd y) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hB₁_bd y) (by positivity))
  set c_min : ℝ := min 1 ((2 * t₀) ^ (-1 / 4 : ℝ))
  have hc_min_pos : 0 < c_min := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  set M_Φ : ℝ := |a| * B₀ + (1 / 4 : ℝ) * B₁ + 1
  set S_max : ℝ := (t₀ / 2) ^ (-(a + 1))
  have hS_max_pos : 0 < S_max := Real.rpow_pos_of_pos (half_pos ht₀) _
  refine ⟨S_max * (M_Φ / c_min ^ N), by positivity,
    fun x s hs ↦ ⟨s ^ (-(a + 1)) • Φ (s ^ (-1 / 4 : ℝ) • x), ?_, ?_⟩⟩
  · have hs_pos : 0 < s := (half_pos ht₀).trans_le hs.1
    have hev : (fun τ : ℝ ↦ τ ^ (-a) • Ψ (τ ^ (-1 / 4 : ℝ) • x)) =ᶠ[𝓝 s]
        fun τ : ℝ ↦ iteratedFDeriv ℝ m (biharmonicKernel τ : E → ℝ) x := by
      filter_upwards [eventually_gt_nhds hs_pos] with τ hτ
      dsimp only [a, Ψ]
      rw [iteratedFDeriv_biharmonicKernel_eq_rpow_smul hτ m x]
      congr 2; ring
    exact (hasDerivAt_rpow_smul_comp_rpow_smul (Ψ := Ψ) a (-1 / 4 : ℝ) x hs_pos
      ((hΨ_smooth.differentiable (by simp)).differentiableAt)).congr_of_eventuallyEq hev.symm
  · have hs_pos : 0 < s := (half_pos ht₀).trans_le hs.1
    have ha_pos : 0 ≤ a + 1 := by dsimp [a]; positivity
    have hs_pow : s ^ (-(a + 1)) ≤ S_max :=
      Real.rpow_le_rpow_of_nonpos (half_pos ht₀) hs.1 (by linarith)
    set y : E := s ^ (-1 / 4 : ℝ) • x
    have hc_ge : c_min ≤ min 1 (s ^ (-1 / 4 : ℝ)) :=
      min_le_min le_rfl (Real.rpow_le_rpow_of_nonpos hs_pos hs.2 (by norm_num))
    have h1x : c_min * (1 + ‖x‖) ≤ 1 + ‖y‖ := by
      calc c_min * (1 + ‖x‖) ≤ min 1 (s ^ (-1 / 4 : ℝ)) * (1 + ‖x‖) :=
            mul_le_mul_of_nonneg_right hc_ge (by positivity)
        _ ≤ 1 + s ^ (-1 / 4 : ℝ) * ‖x‖ := by
            nlinarith [min_le_left 1 (s ^ (-1 / 4 : ℝ)), min_le_right 1 (s ^ (-1 / 4 : ℝ)),
              norm_nonneg x]
        _ = 1 + ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hs_pos _).le]
    have hpow_le : c_min ^ N * (1 + ‖x‖) ^ N ≤ (1 + ‖y‖) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1x N
    have hΦy : ‖Φ y‖ ≤ (M_Φ / c_min ^ N) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
      have h1 : c_min ^ N * (1 + ‖x‖) ^ N * ‖Φ y‖ ≤ M_Φ :=
        calc c_min ^ N * (1 + ‖x‖) ^ N * ‖Φ y‖
            ≤ (1 + ‖y‖) ^ N * ‖Φ y‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
          _ ≤ |a| * B₀ + (1 / 4 : ℝ) * B₁ := hΦ_bd y
          _ ≤ M_Φ := by dsimp [M_Φ]; linarith
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), Real.rpow_natCast,
        div_eq_mul_inv, mul_assoc, ← mul_inv,
        ← div_eq_mul_inv, le_div_iff₀ (mul_pos (pow_pos hc_min_pos N)
          (pow_pos (by positivity : 0 < 1 + ‖x‖) N))]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hs_pos _).le]
    exact (mul_le_mul hs_pow hΦy (norm_nonneg _) hS_max_pos.le).trans_eq (by ring)

/-- Uniform mean-value increment bound for `D^m k_t - D^m k_{t₀}` near `t₀ > 0`, dominated by any
prescribed Japanese-bracket power `(1 + ‖x‖) ^ (-N)`. -/
private lemma exists_norm_iteratedFDeriv_biharmonicKernel_sub_le {t₀ : ℝ} (ht₀ : 0 < t₀)
    (m N : ℕ) :
    ∃ C > 0, ∀ t ∈ Icc (t₀ / 2) (2 * t₀), ∀ x : E,
      ‖iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) x -
        iteratedFDeriv ℝ m (biharmonicKernel t₀ : E → ℝ) x‖ ≤
        C * |t - t₀| * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_time_deriv_iteratedFDeriv_biharmonicKernel_bound (E := E) ht₀ m N
  refine ⟨C, hC_pos, fun t ht x ↦ ?_⟩
  have ht₀_mem : t₀ ∈ Icc (t₀ / 2) (2 * t₀) := ⟨by linarith, by linarith⟩
  choose d hd_deriv hd_bound using fun s (hs : s ∈ Icc (t₀ / 2) (2 * t₀)) ↦ hC x s hs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s ↦ if hs : s ∈ Icc (t₀ / 2) (2 * t₀) then d s hs else 0)
    (fun s hs ↦ by rw [dite_eq_left hs]; exact (hd_deriv s hs).hasDerivWithinAt)
    (fun s hs ↦ by rw [dite_eq_left hs]; exact hd_bound s hs)
    (convex_Icc _ _) ht₀_mem ht
  rw [Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)

/-- **Time continuity of iterated spatial derivatives in `L^p` (`1 ≤ p ≤ ∞`).** For `t₀ > 0`,
`m : ℕ`, and `1 ≤ p ≤ ∞`, `eLpNorm (D^m k_t - D^m k_{t₀}) p → 0` as `t → t₀`. -/
theorem tendsto_eLpNorm_iteratedFDeriv_biharmonicKernel_sub {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Tendsto (fun t : ℝ ↦ eLpNorm
      (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) -
        iteratedFDeriv ℝ m (biharmonicKernel t₀ : E → ℝ)) p volume) (𝓝 t₀) (𝓝 0) := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨N, hN_mem⟩ :=
    (inferInstance : (volume : Measure E).HasTemperateGrowth).exists_eLpNorm_lt_top p
  obtain ⟨C, _, hC⟩ :=
    exists_norm_iteratedFDeriv_biharmonicKernel_sub_le (E := E) ht₀ m N
  have hmem : Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (half_lt_self ht₀) (by linarith)
  set W : ℝ≥0∞ := eLpNorm (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) p volume
  have hW_lt : W < (⊤ : ℝ≥0∞) := hN_mem
  have hlim_rhs : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C * |t - t₀|) * W) (𝓝 t₀) (𝓝 0) := by
    have hreal : Tendsto (fun t : ℝ ↦ C * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
      have h0 : C * |(t₀ : ℝ) - t₀| = 0 := by simp
      rw [← h0]
      exact (continuous_const.mul
        (continuous_abs.comp (continuous_id.sub continuous_const))).tendsto t₀
    have henn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C * |t - t₀|)) (𝓝 t₀) (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rw [ENNReal.ofReal_zero] at hcomp
      exact hcomp
    have hmul := ENNReal.Tendsto.mul_const henn (Or.inr hW_lt.ne)
    rwa [zero_mul] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hmem] with t ht
  have ht_pos : 0 < t := (half_pos ht₀).trans ht.1
  have hmeas : AEStronglyMeasurable
      (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) -
        iteratedFDeriv ℝ m (biharmonicKernel t₀ : E → ℝ)) volume :=
    (((contDiff_biharmonicKernel ht_pos).continuous_iteratedFDeriv (mod_cast le_top)).sub
      ((contDiff_biharmonicKernel ht₀).continuous_iteratedFDeriv
        (mod_cast le_top))).aestronglyMeasurable
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (ae_of_all _ fun x ↦ ?_) p
  rw [Pi.sub_apply, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
  exact hC t ⟨ht.1.le, ht.2.le⟩ x

/-- **Time continuity of iterated spatial derivatives in `L^1` (Bochner integral norm).** For
`t₀ > 0` and `m : ℕ`,
`∫ x : E, ‖D^m k_t(x) - D^m k_{t₀}(x)‖ → 0` as `t → t₀`. -/
theorem tendsto_integral_norm_iteratedFDeriv_biharmonicKernel_sub {t₀ : ℝ} (ht₀ : 0 < t₀)
    (m : ℕ) :
    Tendsto (fun t : ℝ ↦ ∫ x : E,
      ‖iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) x -
        iteratedFDeriv ℝ m (biharmonicKernel t₀ : E → ℝ) x‖) (𝓝 t₀) (𝓝 0) := by
  have heLp := tendsto_eLpNorm_iteratedFDeriv_biharmonicKernel_sub (E := E) ht₀ m (p := 1) le_rfl
  have htoReal : Tendsto (fun t : ℝ ↦ (eLpNorm
      (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) -
        iteratedFDeriv ℝ m (biharmonicKernel t₀ : E → ℝ)) 1 volume).toReal) (𝓝 t₀) (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp
    rwa [ENNReal.toReal_zero] at hcomp
  refine htoReal.congr' ?_
  filter_upwards [eventually_gt_nhds ht₀] with t ht
  have hmem : MemLp (iteratedFDeriv ℝ m (biharmonicKernel t : E → ℝ) -
      iteratedFDeriv ℝ m (biharmonicKernel t₀ : E → ℝ)) 1 volume :=
    (memLp_iteratedFDeriv_biharmonicKernel ht m 1).sub
      (memLp_iteratedFDeriv_biharmonicKernel ht₀ m 1)
  have heq := hmem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one] at heq
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rfl

end ApproximateIdentityAndTimeContinuity

end PaperLib.BiharmonicHeat
