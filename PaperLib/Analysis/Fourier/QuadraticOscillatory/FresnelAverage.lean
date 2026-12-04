/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Planar Hyperbolic Fresnel Averages and Spectral Multiplier Convergence

This module develops the $L^1$, Schwartz, and $L^2$ theory of the planar hyperbolic Fresnel
averaging operator
$$(\mathcal{A}_\tau f)(c) = \frac{\tau}{\pi}
  \int_{\mathbb{C}} e^{i \tau \, \Phi(c, z_0)} f(z_0)\,dA(z_0),$$
where $\Phi(c, z_0) = \mathrm{Re}((z_0 - c)^2) = (x_0 - u)^2 - (y_0 - v)^2$ is the
hyperbolic quadratic phase on $\mathbb{C}$ ($z_0 = x_0 + i y_0$, $c = u + i v$).

Via Gaussian damping $e^{-\varepsilon \|w\|^2}$ ($\varepsilon \downarrow 0$) and Fubini's theorem
against Mathlib's $2\pi$-normalized Fourier transform
$\mathcal{F}f(\xi) = \int_{\mathbb{C}} e^{-2\pi i \langle z, \xi \rangle_{\mathbb{R}}} f(z)\,dA(z)$,
the operator $\mathcal{A}_\tau$ ($\tau > 0$) coincides on Schwartz space $\mathcal{S}(\mathbb{C})$
and on $L^1(\mathbb{C}) \cap L^2(\mathbb{C})$ with the unitary Fourier multiplier
$T_\tau = \mathcal{F}^{-1} \circ M_{m_\tau} \circ \mathcal{F}$ with symbol
$$m_\tau(\xi) = \exp\!\left(-i \frac{\pi^2}{\tau}
  (\xi_{\mathrm{re}}^2 - \xi_{\mathrm{im}}^2)\right).$$
Consequently, $\mathcal{A}_\tau$ extends to a unitary isometry on $L^2(\mathbb{C})$ that
converges strongly to the identity as $\tau \to +\infty$, converges uniformly on $\mathbb{C}$
to $\varphi$ for every Schwartz or smooth compactly supported $\varphi$, satisfies the
$L^1 \to L^\infty$ bound $\frac{\tau}{\pi} \|f\|_{L^1}$ and bilinear transpose symmetry,
and exhibits unbounded $L^1 \to L^\infty$ growth as $\tau \to +\infty$ in sharp contrast to
its $L^2$ unitarity.

## Main definitions

* `PaperLib.Complex.hyperbolicPhase`: the hyperbolic quadratic phase
  `(z₀.re - c.re) ^ 2 - (z₀.im - c.im) ^ 2` on $\mathbb{C}$.
* `PaperLib.MeasureTheory.fresnelAverageL1`: the $L^1$ planar hyperbolic Fresnel averaging integral.
* `PaperLib.MeasureTheory.fresnelMultiplierSymbol`,
  `PaperLib.MeasureTheory.fresnelMultiplierSymbolLp`: the unimodular Fourier symbol and its
  $L^\infty(\mathbb{C})$ class.
* `PaperLib.MeasureTheory.fresnelAverageL2`: the unitary $L^2(\mathbb{C})$ Fourier multiplier.

## Main results

* `PaperLib.Complex.hyperbolicPhase_def`, `PaperLib.Complex.hyperbolicPhase_zero`,
  `PaperLib.Complex.hyperbolicPhase_self`, `PaperLib.Complex.hyperbolicPhase_eq_re_sq`,
  `PaperLib.Complex.hyperbolicPhase_comm`, `PaperLib.Complex.hyperbolicPhase_sub_left`,
  `PaperLib.Complex.hyperbolicPhase_neg`: algebraic identities for the hyperbolic quadratic phase.
* `PaperLib.MeasureTheory.fresnelAverageL1_def`, `PaperLib.MeasureTheory.norm_fresnelAverageL1_le`,
  `PaperLib.MeasureTheory.continuous_fresnelAverageL1`,
  `PaperLib.MeasureTheory.integral_mul_fresnelAverageL1_eq`: $L^1 \to L^\infty$ bound, continuity,
  and bilinear transpose symmetry for $\mathcal{A}_\tau$.
* `PaperLib.MeasureTheory.fresnelMultiplierSymbol_def`,
  `PaperLib.MeasureTheory.norm_fresnelMultiplierSymbol`,
  `PaperLib.MeasureTheory.fresnelMultiplierSymbol_neg`,
  `PaperLib.MeasureTheory.continuous_fresnelMultiplierSymbol`,
  `PaperLib.MeasureTheory.memLp_fresnelMultiplierSymbol`,
  `PaperLib.MeasureTheory.norm_fresnelMultiplierSymbolLp`,
  `PaperLib.MeasureTheory.fresnelAverageL2_def`,
  `PaperLib.MeasureTheory.norm_fresnelAverageL2`,
  `PaperLib.MeasureTheory.tendsto_fresnelAverageL2`: symbol regularity, $L^2$ isometry, and strong
  convergence $\mathcal{A}_\tau f \to f$ in $L^2(\mathbb{C})$ as $\tau \to +\infty$.
* `PaperLib.MeasureTheory.fresnelAverageL1_eq_fourierInv_of_schwartz`,
  `PaperLib.MeasureTheory.norm_fresnelAverageL1_sub_le_of_schwartz`,
  `PaperLib.MeasureTheory.tendsto_uniform_fresnelAverageL1_sub_of_schwartz`,
  `PaperLib.MeasureTheory.tendsto_uniform_fresnelAverageL1_sub_of_contDiff_hasCompactSupport`,
  `PaperLib.MeasureTheory.fresnelAverageL1_eq_fresnelAverageL2_of_schwartz`,
  `PaperLib.MeasureTheory.fresnelAverageL1_ae_eq_fresnelAverageL2`: agreement of $\mathcal{A}_\tau$
  on Schwartz and $L^1 \cap L^2$ functions with the $L^2$ multiplier and uniform approximation.
* `PaperLib.MeasureTheory.fresnelAverageL1_gaussian_zero`,
  `PaperLib.MeasureTheory.fresnelAverageL1_unitGaussian_zero`: exact Gaussian evaluations at the
  origin.

## References

* Loukas Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, DOI: 10.1007/978-1-4939-1194-3.
* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Classics in
  Mathematics, Springer, 2003, DOI: 10.1007/978-3-642-61497-2.
* Christopher D. Sogge, *Fourier Integrals in Classical Analysis*, Cambridge Tracts in
  Mathematics 105, Cambridge University Press, 1993, DOI: 10.1017/cbo9780511530029.
-/

public noncomputable section

open Complex MeasureTheory Filter Real
open scoped ENNReal FourierTransform SchwartzMap Topology InnerProductSpace

namespace PaperLib.Complex

/-- The hyperbolic quadratic phase `(z₀.re - c.re) ^ 2 - (z₀.im - c.im) ^ 2` on `ℂ`, equal
to `((z₀ - c) ^ 2).re`. -/
@[expose] def hyperbolicPhase (c z₀ : ℂ) : ℝ :=
  (z₀.re - c.re) ^ 2 - (z₀.im - c.im) ^ 2

theorem hyperbolicPhase_def (c z₀ : ℂ) :
    hyperbolicPhase c z₀ = (z₀.re - c.re) ^ 2 - (z₀.im - c.im) ^ 2 := rfl

@[simp, grind =]
theorem hyperbolicPhase_zero (z : ℂ) : hyperbolicPhase 0 z = z.re ^ 2 - z.im ^ 2 := by
  simp [hyperbolicPhase]

@[simp, grind =]
theorem hyperbolicPhase_self (c : ℂ) : hyperbolicPhase c c = 0 := by
  simp [hyperbolicPhase]

theorem hyperbolicPhase_eq_re_sq (c z₀ : ℂ) :
    hyperbolicPhase c z₀ = ((z₀ - c) ^ 2).re := by
  simp only [hyperbolicPhase, sq, sub_re, sub_im, mul_re]

theorem hyperbolicPhase_comm (c z₀ : ℂ) :
    hyperbolicPhase c z₀ = hyperbolicPhase z₀ c := by
  simp only [hyperbolicPhase]
  ring

theorem hyperbolicPhase_sub_left (c w : ℂ) :
    hyperbolicPhase c (c - w) = w.re ^ 2 - w.im ^ 2 := by
  simp only [hyperbolicPhase, sub_re, sub_im]
  ring

theorem hyperbolicPhase_neg (z : ℂ) : hyperbolicPhase 0 (-z) = hyperbolicPhase 0 z := by
  simp [hyperbolicPhase]

end PaperLib.Complex

namespace PaperLib.MeasureTheory

/-! ### 1. The `L¹` Fresnel Averaging Operator -/

/-- The planar hyperbolic Fresnel averaging integral
`((τ / π : ℝ) : ℂ) * ∫ z₀ : ℂ, exp (I * τ * hyperbolicPhase c z₀) * f z₀`. -/
@[expose] def fresnelAverageL1 (τ : ℝ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  ((τ / Real.pi : ℝ) : ℂ) *
    ∫ z₀ : ℂ, Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ)) * f z₀

theorem fresnelAverageL1_def (τ : ℝ) (f : ℂ → ℂ) (c : ℂ) :
    fresnelAverageL1 τ f c = ((τ / Real.pi : ℝ) : ℂ) *
      ∫ z₀ : ℂ, Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ)) * f z₀ :=
  rfl

private lemma continuous_cexp_hyperbolicPhase (τ : ℝ) :
    Continuous fun p : ℂ × ℂ ↦
      Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase p.1 p.2 : ℂ)) := by
  have hre : Continuous fun p : ℂ × ℂ ↦
      (Complex.hyperbolicPhase p.1 p.2 : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    simp only [Complex.hyperbolicPhase]
    fun_prop
  exact Complex.continuous_exp.comp (continuous_const.mul hre)

private lemma norm_cexp_hyperbolicPhase (τ : ℝ) (c z₀ : ℂ) :
    ‖Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ))‖ = 1 := by
  have harg : Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ) =
      (((τ * Complex.hyperbolicPhase c z₀ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_cexp_hyperbolicPhase_mul (τ : ℝ) (c : ℂ) {f : ℂ → ℂ}
    (hf : Integrable f) :
    Integrable fun z₀ : ℂ ↦
      Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ)) * f z₀ := by
  have hc : Continuous fun z₀ : ℂ ↦
      Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ)) :=
    (continuous_cexp_hyperbolicPhase τ).comp (Continuous.prodMk_right c)
  exact hf.bdd_mul hc.aestronglyMeasurable
    (.of_forall fun z₀ ↦ (norm_cexp_hyperbolicPhase τ c z₀).le)

/-- For `0 ≤ τ` and `f ∈ L¹(ℂ)`, `‖fresnelAverageL1 τ f c‖ ≤ (τ / π) * ∫ z, ‖f z‖`. -/
theorem norm_fresnelAverageL1_le {τ : ℝ} (hτ : 0 ≤ τ) {f : ℂ → ℂ} (hf : Integrable f)
    (c : ℂ) :
    ‖fresnelAverageL1 τ f c‖ ≤ (τ / Real.pi) * ∫ z : ℂ, ‖f z‖ := by
  rw [fresnelAverageL1_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_integral_le_of_norm_le hf.norm (.of_forall fun z₀ ↦ ?_)
  rw [norm_mul, norm_cexp_hyperbolicPhase, one_mul]

/-- The Fresnel average `fresnelAverageL1 τ f` of an integrable function `f` is continuous
on `ℂ`. -/
theorem continuous_fresnelAverageL1 (τ : ℝ) {f : ℂ → ℂ} (hf : Integrable f) :
    Continuous (fresnelAverageL1 τ f) := by
  refine continuous_const.mul ?_
  refine continuous_of_dominated
    (fun c ↦ (integrable_cexp_hyperbolicPhase_mul τ c hf).aestronglyMeasurable)
    (fun c ↦ .of_forall fun z₀ ↦ ?_) hf.norm (.of_forall fun z₀ ↦ ?_)
  · rw [norm_mul, norm_cexp_hyperbolicPhase, one_mul]
  · exact ((continuous_cexp_hyperbolicPhase τ).comp (Continuous.prodMk_left z₀)).mul
      continuous_const

/-- **Bilinear transpose identity** for `fresnelAverageL1`: for `f, h ∈ L¹(ℂ)`,
`∫ c, f c * fresnelAverageL1 τ h c = ∫ z₀, fresnelAverageL1 τ f z₀ * h z₀`. -/
theorem integral_mul_fresnelAverageL1_eq (τ : ℝ) {f h : ℂ → ℂ} (hf : Integrable f)
    (hh : Integrable h) :
    ∫ c : ℂ, f c * fresnelAverageL1 τ h c = ∫ z₀ : ℂ, fresnelAverageL1 τ f z₀ * h z₀ := by
  set α : ℂ := ((τ / Real.pi : ℝ) : ℂ)
  set K : ℂ × ℂ → ℂ :=
    fun p ↦ Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase p.1 p.2 : ℂ))
  have hK_cont : Continuous K := continuous_cexp_hyperbolicPhase τ
  have hint_prod : Integrable (fun p : ℂ × ℂ ↦ f p.1 * (K p * h p.2)) volume := by
    have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ f p.1 * (K p * h p.2))
        (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_fst.mul
        (hK_cont.aestronglyMeasurable.mul hh.aestronglyMeasurable.comp_snd)
    have hbound : Integrable (fun p : ℂ × ℂ ↦ ‖f p.1‖ * ‖h p.2‖) (volume.prod volume) :=
      hf.norm.mul_prod hh.norm
    rw [Measure.volume_eq_prod]
    refine hbound.mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, norm_cexp_hyperbolicPhase, one_mul]
  have hL : ∫ c : ℂ, f c * fresnelAverageL1 τ h c =
      α * ∫ c : ℂ, ∫ z₀ : ℂ, f c * (K (c, z₀) * h z₀) := by
    simp only [fresnelAverageL1_def, α, K]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun c ↦ ?_)
    dsimp only
    rw [mul_left_comm (f c) α, ← integral_const_mul]
  have hR : ∫ z₀ : ℂ, fresnelAverageL1 τ f z₀ * h z₀ =
      α * ∫ z₀ : ℂ, ∫ c : ℂ, f c * (K (c, z₀) * h z₀) := by
    simp only [fresnelAverageL1_def, α, K]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z₀ ↦ ?_)
    dsimp only
    rw [mul_assoc, ← integral_mul_const (h z₀)]
    congr 1
    refine integral_congr_ae (.of_forall fun c ↦ ?_)
    dsimp only
    rw [Complex.hyperbolicPhase_comm c z₀]
    ring
  rw [hL, hR]
  congr 1
  rw [Measure.volume_eq_prod] at hint_prod
  exact integral_integral_swap hint_prod

/-! ### 2. The Unitary Fourier Multiplier on `L²(ℂ)` -/

/-- The unimodular Fourier multiplier symbol of `fresnelAverageL1 τ` under Mathlib's `2π`
Fourier convention: `exp (-I * π ^ 2 * hyperbolicPhase 0 ξ / τ)`. -/
@[expose] def fresnelMultiplierSymbol (τ : ℝ) (ξ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ))

theorem fresnelMultiplierSymbol_def (τ : ℝ) (ξ : ℂ) :
    fresnelMultiplierSymbol τ ξ = Complex.exp
      (-Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ)) :=
  rfl

@[simp]
theorem norm_fresnelMultiplierSymbol (τ : ℝ) (ξ : ℂ) :
    ‖fresnelMultiplierSymbol τ ξ‖ = 1 := by
  have harg : -Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ) =
      (((-(Real.pi ^ 2 * Complex.hyperbolicPhase 0 ξ / τ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [fresnelMultiplierSymbol_def, harg, Complex.norm_exp_ofReal_mul_I]

theorem fresnelMultiplierSymbol_neg (τ : ℝ) (ξ : ℂ) :
    fresnelMultiplierSymbol τ (-ξ) = fresnelMultiplierSymbol τ ξ := by
  simp only [fresnelMultiplierSymbol_def, Complex.hyperbolicPhase_neg]

theorem continuous_fresnelMultiplierSymbol (τ : ℝ) :
    Continuous (fresnelMultiplierSymbol τ) := by
  have hre : Continuous fun ξ : ℂ ↦ (Complex.hyperbolicPhase 0 ξ : ℂ) := by
    have hhyp : Complex.hyperbolicPhase 0 = fun ξ : ℂ ↦ ξ.re ^ 2 - ξ.im ^ 2 :=
      funext Complex.hyperbolicPhase_zero
    refine Complex.continuous_ofReal.comp ?_
    rw [hhyp]
    fun_prop
  exact Complex.continuous_exp.comp (((continuous_const.mul hre).div_const _))

theorem memLp_fresnelMultiplierSymbol (τ : ℝ) :
    MemLp (fresnelMultiplierSymbol τ) ∞ (volume : Measure ℂ) :=
  memLp_top_of_bound (continuous_fresnelMultiplierSymbol τ).aestronglyMeasurable 1
    (.of_forall fun ξ ↦ (norm_fresnelMultiplierSymbol τ ξ).le)

/-- The `L^∞(ℂ)` class of `fresnelMultiplierSymbol τ`. -/
@[expose] def fresnelMultiplierSymbolLp (τ : ℝ) : Lp ℂ ∞ (volume : Measure ℂ) :=
  (memLp_fresnelMultiplierSymbol τ).toLp (fresnelMultiplierSymbol τ)

@[simp]
theorem norm_fresnelMultiplierSymbolLp (τ : ℝ) :
    ‖fresnelMultiplierSymbolLp τ‖ = 1 := by
  rw [Lp.norm_def, fresnelMultiplierSymbolLp,
    eLpNorm_congr_ae (memLp_fresnelMultiplierSymbol τ).coeFn_toLp]
  have heq : eLpNorm (fresnelMultiplierSymbol τ) ∞ (volume : Measure ℂ) =
      eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) ∞ (volume : Measure ℂ) :=
    eLpNorm_congr_norm_ae (continuous_fresnelMultiplierSymbol τ).aestronglyMeasurable
      aestronglyMeasurable_const (.of_forall fun ξ ↦ by simp)
  rw [heq, eLpNorm_const (1 : ℂ) ENNReal.top_ne_zero (NeZero.ne (volume : Measure ℂ))]
  simp

/-- The `L²(ℂ)` hyperbolic Fresnel averaging operator, defined as the bounded Fourier multiplier
with symbol `fresnelMultiplierSymbolLp τ`. -/
@[expose] def fresnelAverageL2 (τ : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  Lp.fourierMultiplierCLM ℂ (fresnelMultiplierSymbolLp τ)

theorem fresnelAverageL2_def (τ : ℝ) :
    fresnelAverageL2 τ = Lp.fourierMultiplierCLM ℂ (fresnelMultiplierSymbolLp τ) := rfl

/-- **Isometry on `L²(ℂ)`**: for every `τ : ℝ` and `f ∈ L²(ℂ)`,
`‖fresnelAverageL2 τ f‖ = ‖f‖`. -/
@[simp]
theorem norm_fresnelAverageL2 (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖fresnelAverageL2 τ f‖ = ‖f‖ := by
  rw [fresnelAverageL2_def, ← Lp.norm_fourier_eq, Lp.fourier_fourierMultiplierCLM,
    ← Lp.norm_fourier_eq f]
  have heq : eLpNorm (⇑(fresnelMultiplierSymbolLp τ • 𝓕 f : Lp ℂ 2 (volume : Measure ℂ))) 2
      volume = eLpNorm (⇑(𝓕 f : Lp ℂ 2 (volume : Measure ℂ))) 2 volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (fresnelMultiplierSymbolLp τ) (𝓕 f),
      (memLp_fresnelMultiplierSymbol τ).coeFn_toLp] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', smul_eq_mul, norm_mul,
      show (fresnelMultiplierSymbolLp τ) ξ = fresnelMultiplierSymbol τ ξ from h₂,
      norm_fresnelMultiplierSymbol, one_mul]
  rw [Lp.norm_def (f := fresnelMultiplierSymbolLp τ • 𝓕 f), Lp.norm_def (f := 𝓕 f), heq]

/-- **Strong `L²` convergence**: for every `f ∈ L²(ℂ)`, `fresnelAverageL2 τ f → f` in `L²(ℂ)`
as `τ → +∞`. -/
theorem tendsto_fresnelAverageL2 (f : Lp ℂ 2 (volume : Measure ℂ)) :
    Tendsto (fun τ : ℝ ↦ fresnelAverageL2 τ f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ τ : ℝ, ‖fresnelAverageL2 τ f - f‖ ^ 2 =
      ∫ ξ : ℂ, ‖fresnelMultiplierSymbol τ ξ - 1‖ ^ 2 *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ‖ ^ 2 := by
    intro τ
    have hdiff : 𝓕 (fresnelAverageL2 τ f - f) =
        fresnelMultiplierSymbolLp τ • 𝓕 f - 𝓕 f := by
      have hmap : 𝓕 (fresnelAverageL2 τ f - f) = 𝓕 (fresnelAverageL2 τ f) - 𝓕 f :=
        (Lp.fourierTransformₗᵢ ℂ ℂ).map_sub (fresnelAverageL2 τ f) f
      rw [hmap, fresnelAverageL2_def, Lp.fourier_fourierMultiplierCLM]
    rw [← Lp.norm_fourier_eq (fresnelAverageL2 τ f - f), hdiff,
      norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hint_in : Integrable (fun ξ : ℂ ↦
        inner ℂ ((fresnelMultiplierSymbolLp τ • 𝓕 f - 𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ)
          ((fresnelMultiplierSymbolLp τ • 𝓕 f - 𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ))
        volume :=
      L2.integrable_inner _ _
    change RCLike.re (∫ ξ : ℂ, _) = _
    rw [← integral_re hint_in]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fresnelMultiplierSymbolLp τ • 𝓕 f) (𝓕 f),
      Lp.coeFn_lpSMul (r := 2) (fresnelMultiplierSymbolLp τ) (𝓕 f),
      (memLp_fresnelMultiplierSymbol τ).coeFn_toLp] with ξ hsub hsmul hsym
    have hpt : (fresnelMultiplierSymbolLp τ • 𝓕 f - 𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ =
        (fresnelMultiplierSymbol τ ξ - 1) * (𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ := by
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply', smul_eq_mul,
        show (fresnelMultiplierSymbolLp τ) ξ = fresnelMultiplierSymbol τ ξ from hsym,
        ← sub_one_mul]
    rw [hpt, RCLike.inner_apply, Complex.mul_conj', RCLike.re_to_complex, ← Complex.ofReal_pow,
      Complex.ofReal_re, norm_mul, mul_pow]
  have hsq_tend : Tendsto (fun τ : ℝ ↦ ‖fresnelAverageL2 τ f - f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have hL2 : Integrable (fun ξ : ℂ ↦ ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).1 (Lp.memLp (𝓕 f))
    have hdom : Integrable (fun ξ : ℂ ↦ (4 : ℝ) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ‖ ^ 2) :=
      hL2.const_mul 4
    have h0 : (0 : ℝ) = ∫ _ : ℂ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ (4 : ℝ) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ‖ ^ 2) ?_ ?_ hdom ?_
    · refine .of_forall fun τ ↦ ?_
      have hm1 : AEStronglyMeasurable (fun ξ : ℂ ↦ ‖fresnelMultiplierSymbol τ ξ - 1‖ ^ 2)
          volume :=
        (((continuous_fresnelMultiplierSymbol τ).sub
          continuous_const).norm.pow 2).aestronglyMeasurable
      exact hm1.mul hL2.aestronglyMeasurable
    · refine .of_forall fun τ ↦ .of_forall fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub_le : ‖fresnelMultiplierSymbol τ ξ - 1‖ ≤ 2 := by
        calc ‖fresnelMultiplierSymbol τ ξ - 1‖
            ≤ ‖fresnelMultiplierSymbol τ ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_fresnelMultiplierSymbol, norm_one]; norm_num
      nlinarith [norm_nonneg (fresnelMultiplierSymbol τ ξ - 1)]
    · refine .of_forall fun ξ ↦ ?_
      have harg : Tendsto (fun τ : ℝ ↦
          -Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ))
          atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.ofReal.const_mul
          (-Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ)))
        simp only [Complex.ofReal_zero, mul_zero] at h0
        refine h0.congr' (.of_forall fun τ ↦ ?_)
        simp only [div_eq_mul_inv, Complex.ofReal_inv]
      have hsym : Tendsto (fun τ : ℝ ↦ fresnelMultiplierSymbol τ ξ) atTop (𝓝 (1 : ℂ)) := by
        rw [← Complex.exp_zero]
        refine (Complex.continuous_exp.continuousAt.tendsto.comp harg).congr'
          (.of_forall fun τ ↦ ?_)
        simp [fresnelMultiplierSymbol_def, div_eq_mul_inv]
      have hnorm : Tendsto (fun τ : ℝ ↦ ‖fresnelMultiplierSymbol τ ξ - (1 : ℂ)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using (hsym.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm.pow 2
      simpa using hnorm.mul_const (‖(𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) ξ‖ ^ 2)
  have hsqrt : Tendsto (fun τ : ℝ ↦ Real.sqrt (‖fresnelAverageL2 τ f - f‖ ^ 2)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-! ### 3. Gaussian-Damped Symbol Computation, Schwartz Inversion, and Uniform Convergence -/

private lemma cpow_half_mul_conj_div (ε : ℝ) (hε : 0 < ε) (τ : ℝ) :
    ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I * τ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / ((ε : ℂ) + Complex.I * τ)) ^ (1 / 2 : ℂ) =
      ((Real.pi / Real.sqrt (ε ^ 2 + τ ^ 2) : ℝ) : ℂ) := by
  set z₁ : ℂ := (Real.pi : ℂ) / ((ε : ℂ) - Complex.I * τ)
  set z₂ : ℂ := (Real.pi : ℂ) / ((ε : ℂ) + Complex.I * τ)
  have hden1 : (ε : ℂ) - Complex.I * τ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hden2 : (ε : ℂ) + Complex.I * τ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hz₂ : z₂ = starRingEnd ℂ z₁ := by
    simp only [z₁, z₂, map_div₀, Complex.conj_ofReal, map_sub, map_mul, Complex.conj_I]
    ring
  have hz₁_re : 0 < z₁.re := by
    have hnum : z₁ = ((Real.pi : ℂ) * ((ε : ℂ) + Complex.I * τ)) /
        (((ε ^ 2 + τ ^ 2 : ℝ) : ℂ)) := by
      have hd : ((ε : ℂ) - Complex.I * τ) * ((ε : ℂ) + Complex.I * τ) =
          ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
        calc ((ε : ℂ) - Complex.I * τ) * ((ε : ℂ) + Complex.I * τ)
            = (ε : ℂ) ^ 2 - (Complex.I * τ) ^ 2 := by ring
          _ = ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
              rw [mul_pow, Complex.I_sq]; push_cast; ring
      rw [← hd]
      dsimp only [z₁]
      field_simp [hden1, hden2]
    rw [hnum, Complex.div_ofReal_re]
    have hre_num : ((Real.pi : ℂ) * ((ε : ℂ) + Complex.I * τ)).re = Real.pi * ε := by
      simp [Complex.mul_re]
    rw [hre_num]
    positivity
  have harg : z₁.arg ≠ Real.pi := fun h ↦ by
    have hle := (Complex.arg_eq_pi_iff.mp h).1
    linarith
  have hconj_cpow : z₂ ^ (1 / 2 : ℂ) = starRingEnd ℂ (z₁ ^ (1 / 2 : ℂ)) := by
    rw [hz₂]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [one_div, map_inv₀, map_ofNat]
    have hc := Complex.conj_cpow z₁ (1 / 2 : ℂ) harg
    rw [hhalf] at hc
    exact hc
  rw [hconj_cpow, Complex.mul_conj']
  have hnorm_sq : ‖z₁ ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z₁‖ := by
    have hreal : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hreal, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg z₁)]
  norm_cast
  rw [hnorm_sq]
  simp only [z₁, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  congr 1
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hre : ((ε : ℂ) - Complex.I * τ).re = ε := by simp
  have him : ((ε : ℂ) - Complex.I * τ).im = -τ := by simp
  rw [hre, him, neg_sq]

private noncomputable def dampedFresnelKernel (τ ε : ℝ) (w : ℂ) : ℂ :=
  ((τ / Real.pi : ℝ) : ℂ) *
    Complex.exp (-(ε : ℂ) * Complex.ofReal (‖w‖ ^ 2) +
      Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 w : ℂ))

private lemma integrable_dampedFresnelKernel (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (dampedFresnelKernel τ ε) volume := by
  have hnorm_int : Integrable (fun w : ℂ ↦ Real.exp (-ε * ‖w‖ ^ 2)) volume := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (show 0 < (ε : ℂ).re by simpa using hε) 0 0).norm
    refine h.congr (.of_forall fun w ↦ ?_)
    simp only [Complex.norm_exp]
    simp [← Complex.ofReal_pow]
  have hmeas : AEStronglyMeasurable (dampedFresnelKernel τ ε) volume := by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    have h1 : Continuous fun w : ℂ ↦ -(ε : ℂ) * Complex.ofReal (‖w‖ ^ 2) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))
    have h2 : Continuous fun w : ℂ ↦
        Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 w : ℂ) := by
      have hhyp : Complex.hyperbolicPhase 0 = fun w : ℂ ↦ w.re ^ 2 - w.im ^ 2 :=
        funext Complex.hyperbolicPhase_zero
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      rw [hhyp]
      fun_prop
    exact h1.add h2
  refine (hnorm_int.const_mul |τ / Real.pi|).mono' hmeas (.of_forall fun w ↦ ?_)
  rw [dampedFresnelKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have hre : (-(ε : ℂ) * Complex.ofReal (‖w‖ ^ 2) +
      Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 w : ℂ)).re = -ε * ‖w‖ ^ 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, neg_zero, mul_zero, sub_zero, zero_mul,
      add_zero]
  exact hre.le

private lemma fourier_dampedFresnelKernel (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) :
    𝓕 (dampedFresnelKernel τ ε) ξ =
      ((τ / Real.sqrt (ε ^ 2 + τ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
          (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)) := by
  let fx : ℝ → ℂ := fun x ↦
    Complex.exp (-((ε : ℂ) - Complex.I * τ) * (x : ℂ) ^ 2 + (-2 * Real.pi * Complex.I * ξ.re) * x)
  let fy : ℝ → ℂ := fun y ↦
    Complex.exp (-((ε : ℂ) + Complex.I * τ) * (y : ℂ) ^ 2 + (-2 * Real.pi * Complex.I * ξ.im) * y)
  have hbx : (-((ε : ℂ) - Complex.I * τ)).re < 0 := by simpa using hε
  have hby : (-((ε : ℂ) + Complex.I * τ)).re < 0 := by simpa using hε
  have hprod_eq : ∀ p : ℝ × ℝ,
      Real.fourierChar (-⟪Complex.measurableEquivRealProd.symm p, ξ⟫_ℝ) •
        dampedFresnelKernel τ ε (Complex.measurableEquivRealProd.symm p) =
      ((τ / Real.pi : ℝ) : ℂ) * (fx p.1 * fy p.2) := by
    intro ⟨x, y⟩
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, dampedFresnelKernel]
    have hnormsq : (‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 : ℝ) = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hhyp : Complex.hyperbolicPhase 0 (Complex.measurableEquivRealProd.symm (x, y)) =
        x ^ 2 - y ^ 2 := by
      simp [Complex.hyperbolicPhase_zero]
    have hinner : ⟪Complex.measurableEquivRealProd.symm (x, y), ξ⟫_ℝ =
        x * ξ.re + y * ξ.im := by
      simp [Complex.inner, Complex.mul_re]
      ring
    rw [hnormsq, hhyp, hinner]
    dsimp only [fx, fy]
    rw [← mul_assoc, mul_comm (Complex.exp _) ((τ / Real.pi : ℝ) : ℂ), mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hx_eq : fx = fun x : ℝ ↦
      Complex.exp (-((ε : ℂ) - Complex.I * τ) * (x : ℂ) ^ 2 +
        (-2 * (Real.pi : ℂ) * Complex.I * (ξ.re : ℂ)) * (x : ℂ) + 0) := by
    ext x; dsimp only [fx]; congr 1; ring
  have hy_eq : fy = fun y : ℝ ↦
      Complex.exp (-((ε : ℂ) + Complex.I * τ) * (y : ℂ) ^ 2 +
        (-2 * (Real.pi : ℂ) * Complex.I * (ξ.im : ℂ)) * (y : ℂ) + 0) := by
    ext y; dsimp only [fy]; congr 1; ring
  have hx_val : ∫ x : ℝ, fx x =
      ((Real.pi : ℂ) / -(-((ε : ℂ) - Complex.I * τ))) ^ (1 / 2 : ℂ) *
        Complex.exp ((0 : ℂ) - (-2 * (Real.pi : ℂ) * Complex.I * (ξ.re : ℂ)) ^ 2 /
          (4 * -((ε : ℂ) - Complex.I * τ))) := by
    rw [hx_eq]
    simpa [one_div] using integral_cexp_quadratic hbx (-2 * Real.pi * Complex.I * ξ.re) 0
  have hy_val : ∫ y : ℝ, fy y =
      ((Real.pi : ℂ) / -(-((ε : ℂ) + Complex.I * τ))) ^ (1 / 2 : ℂ) *
        Complex.exp ((0 : ℂ) - (-2 * (Real.pi : ℂ) * Complex.I * (ξ.im : ℂ)) ^ 2 /
          (4 * -((ε : ℂ) + Complex.I * τ))) := by
    rw [hy_eq]
    simpa [one_div] using integral_cexp_quadratic hby (-2 * Real.pi * Complex.I * ξ.im) 0
  rw [Real.fourier_eq, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  simp_rw [hprod_eq, integral_const_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := fx) (g := fy), hx_val, hy_val]
  have h1 : (Real.pi : ℂ) / -(-((ε : ℂ) - Complex.I * τ)) =
      (Real.pi : ℂ) / ((ε : ℂ) - Complex.I * τ) := by ring
  have h2 : (Real.pi : ℂ) / -(-((ε : ℂ) + Complex.I * τ)) =
      (Real.pi : ℂ) / ((ε : ℂ) + Complex.I * τ) := by ring
  have he1 : (0 : ℂ) - (-2 * (Real.pi : ℂ) * Complex.I * (ξ.re : ℂ)) ^ 2 /
      (4 * -((ε : ℂ) - Complex.I * τ)) =
      -(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) := by
    have hne : (ε : ℂ) - Complex.I * τ ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    field_simp [hne]
    ring_nf
    simp [Complex.I_sq]
  have he2 : (0 : ℂ) - (-2 * (Real.pi : ℂ) * Complex.I * (ξ.im : ℂ)) ^ 2 /
      (4 * -((ε : ℂ) + Complex.I * τ)) =
      -(Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ) := by
    have hne : (ε : ℂ) + Complex.I * τ ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    field_simp [hne]
    ring_nf
    simp [Complex.I_sq]
  rw [h1, h2, he1, he2]
  calc ((τ / Real.pi : ℝ) : ℂ) *
        ((((Real.pi : ℂ) / ((ε : ℂ) - Complex.I * τ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ))) *
          (((Real.pi : ℂ) / ((ε : ℂ) + Complex.I * τ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ))))
      = ((τ / Real.pi : ℝ) : ℂ) *
          (((Real.pi : ℂ) / ((ε : ℂ) - Complex.I * τ)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / ((ε : ℂ) + Complex.I * τ)) ^ (1 / 2 : ℂ)) *
          (Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ)) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ))) := by
        ring
    _ = ((τ / Real.pi : ℝ) : ℂ) * ((Real.pi / Real.sqrt (ε ^ 2 + τ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
            (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)) := by
        rw [cpow_half_mul_conj_div ε hε τ, ← Complex.exp_add]
        congr 2
        ring
    _ = ((τ / Real.sqrt (ε ^ 2 + τ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
            (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)) := by
        congr 1
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [Real.pi_ne_zero]

private lemma norm_fourier_dampedFresnelKernel_le (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) :
    ‖𝓕 (dampedFresnelKernel τ ε) ξ‖ ≤ 1 := by
  rw [fourier_dampedFresnelKernel τ hε ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  have h1 : |τ / Real.sqrt (ε ^ 2 + τ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_le_one
      (Real.sqrt_pos.mpr (by positivity))]
    rw [← Real.sqrt_sq_eq_abs τ]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hre : (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
      (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)).re ≤ 0 := by
    have hd1 : (ε : ℂ) - Complex.I * τ ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hd2 : (ε : ℂ) + Complex.I * τ ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hdd1 : ((ε : ℂ) - Complex.I * τ) * ((ε : ℂ) + Complex.I * τ) =
        ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
      calc ((ε : ℂ) - Complex.I * τ) * ((ε : ℂ) + Complex.I * τ)
          = (ε : ℂ) ^ 2 - (Complex.I * τ) ^ 2 := by ring
        _ = ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
            rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hdd2 : ((ε : ℂ) + Complex.I * τ) * ((ε : ℂ) - Complex.I * τ) =
        ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hdd1]
    have hr1 : (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ)).re =
        -(Real.pi ^ 2 * ξ.re ^ 2 * ε / (ε ^ 2 + τ ^ 2)) := by
      have hnum : -(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 =
          ((-(Real.pi ^ 2 * ξ.re ^ 2) : ℝ) : ℂ) := by push_cast; ring
      have heq : -(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) =
          ((-(Real.pi ^ 2 * ξ.re ^ 2) : ℝ) : ℂ) * ((ε : ℂ) + Complex.I * τ) /
            ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
        rw [hnum, ← hdd1]; field_simp [hd1, hd2]
      rw [heq, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.I_im, zero_add]
      ring
    have hr2 : ((Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)).re =
        Real.pi ^ 2 * ξ.im ^ 2 * ε / (ε ^ 2 + τ ^ 2) := by
      have hnum : (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 =
          ((Real.pi ^ 2 * ξ.im ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have heq : (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ) =
          ((Real.pi ^ 2 * ξ.im ^ 2 : ℝ) : ℂ) * ((ε : ℂ) - Complex.I * τ) /
            ((ε ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
        rw [hnum, ← hdd2]; field_simp [hd1, hd2]
      rw [heq, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.I_re, mul_zero, zero_mul, sub_zero, Complex.sub_im, Complex.I_im, zero_sub]
    rw [Complex.sub_re, hr1, hr2]
    have ha : 0 ≤ Real.pi ^ 2 * ξ.re ^ 2 * ε / (ε ^ 2 + τ ^ 2) := by positivity
    have hb : 0 ≤ Real.pi ^ 2 * ξ.im ^ 2 * ε / (ε ^ 2 + τ ^ 2) := by positivity
    linarith
  calc |τ / Real.sqrt (ε ^ 2 + τ ^ 2)| *
        Real.exp ((-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
          (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)).re)
      ≤ 1 * 1 := mul_le_mul h1 (Real.exp_le_one_iff.mpr hre) (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

private lemma tendsto_fourier_dampedFresnelKernel {τ : ℝ} (hτ : 0 < τ) (ξ : ℂ) :
    Tendsto (fun ε : ℝ ↦ 𝓕 (dampedFresnelKernel τ ε) ξ) (𝓝[>] 0)
      (𝓝 (fresnelMultiplierSymbol τ ξ)) := by
  have hpre : Tendsto (fun ε : ℝ ↦ ((τ / Real.sqrt (ε ^ 2 + τ ^ 2) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 1) := by
    have hden0 : Real.sqrt ((0 : ℝ) ^ 2 + τ ^ 2) ≠ 0 := by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hτ.le]
      exact hτ.ne'
    have hrad : Continuous fun ε : ℝ ↦ ε ^ 2 + τ ^ 2 := by fun_prop
    have hcont : ContinuousAt (fun ε : ℝ ↦ τ / Real.sqrt (ε ^ 2 + τ ^ 2)) 0 :=
      continuousAt_const.div (Real.continuous_sqrt.comp hrad).continuousAt hden0
    have hval : ((τ / Real.sqrt ((0 : ℝ) ^ 2 + τ ^ 2) : ℝ) : ℂ) = 1 := by
      simp [Real.sqrt_sq hτ.le, hτ.ne']
    have hpre0 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simpa only [Function.comp_def, hval] using hpre0
  have hd1 : (-Complex.I * (τ : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hd2 : (Complex.I * (τ : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hexp_arg : Tendsto (fun ε : ℝ ↦
      -(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
        (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)) (𝓝[>] 0)
      (𝓝 (-Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ))) := by
    have hc1 : ContinuousAt (fun ε : ℝ ↦
        -(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by simpa using hd1)
      exact Complex.continuous_ofReal.continuousAt.sub continuousAt_const
    have hc2 : ContinuousAt (fun ε : ℝ ↦
        (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by simpa using hd2)
      exact Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hsub := (hc1.sub hc2).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have heq0 : -(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((0 : ℂ) - Complex.I * τ) -
        (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((0 : ℂ) + Complex.I * τ) =
        -Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ) := by
      simp only [zero_sub, zero_add, Complex.hyperbolicPhase_zero, Complex.ofReal_sub,
        Complex.ofReal_pow]
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hτ.ne']
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [← heq0]
    refine hsub.congr' (.of_forall fun ε ↦ ?_)
    simp [sub_eq_add_neg, neg_mul]
  have hcexp : Tendsto (fun ε : ℝ ↦
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ.re : ℂ) ^ 2 / ((ε : ℂ) - Complex.I * τ) -
        (Real.pi : ℂ) ^ 2 * (ξ.im : ℂ) ^ 2 / ((ε : ℂ) + Complex.I * τ))) (𝓝[>] 0)
      (𝓝 (fresnelMultiplierSymbol τ ξ)) := by
    rw [fresnelMultiplierSymbol_def]
    simpa only [Function.comp_def] using
      (Complex.continuous_exp.continuousAt.tendsto.comp hexp_arg)
  have hmul := hpre.mul hcexp
  rw [one_mul] at hmul
  exact hmul.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
    (fourier_dampedFresnelKernel τ hε ξ).symm)

/-- For `τ > 0` and any Schwartz function `φ : 𝓢(ℂ, ℂ)`, `fresnelAverageL1 τ φ` equals the
inverse Fourier integral of `ξ ↦ fresnelMultiplierSymbol τ ξ * 𝓕 φ ξ` everywhere on `ℂ`. -/
theorem fresnelAverageL1_eq_fourierInv_of_schwartz {τ : ℝ} (hτ : 0 < τ) (φ : 𝓢(ℂ, ℂ))
    (c : ℂ) :
    fresnelAverageL1 τ φ c = 𝓕⁻ (fun ξ : ℂ ↦ fresnelMultiplierSymbol τ ξ * 𝓕 φ ξ) c := by
  have hshift : fresnelAverageL1 τ φ c = ((τ / Real.pi : ℝ) : ℂ) *
      ∫ w : ℂ, Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 w : ℂ)) *
        φ (c - w) := by
    rw [fresnelAverageL1_def]
    congr 1
    rw [← integral_sub_left_eq_self (fun z₀ : ℂ ↦
      Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase c z₀ : ℂ)) * φ z₀) volume c]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [Complex.hyperbolicPhase_sub_left, Complex.hyperbolicPhase_zero]
  have hlhs : Tendsto (fun ε : ℝ ↦ ∫ w : ℂ, dampedFresnelKernel τ ε w * φ (c - w)) (𝓝[>] 0)
      (𝓝 (fresnelAverageL1 τ φ c)) := by
    rw [hshift]
    have hφ_int : Integrable (fun w : ℂ ↦ φ (c - w)) volume :=
      φ.integrable.comp_sub_left c
    have hbound_int : Integrable (fun w : ℂ ↦ |τ / Real.pi| * ‖φ (c - w)‖) volume :=
      hφ_int.norm.const_mul _
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ |τ / Real.pi| * ‖φ (c - w)‖) ?_ ?_ hbound_int (.of_forall fun w ↦ ?_)
    · refine eventually_mem_nhdsWithin.mono fun ε _ ↦ ?_
      have hc : Continuous (dampedFresnelKernel τ ε) := by
        have hhyp : Complex.hyperbolicPhase 0 = fun w : ℂ ↦ w.re ^ 2 - w.im ^ 2 :=
          funext Complex.hyperbolicPhase_zero
        refine continuous_const.mul (Complex.continuous_exp.comp ?_)
        refine (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
        rw [hhyp]
        fun_prop
      exact (hc.mul (φ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ .of_forall fun w ↦ ?_
      rw [norm_mul, dampedFresnelKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hre : (-(ε : ℂ) * Complex.ofReal (‖w‖ ^ 2) +
          Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 w : ℂ)).re = -ε * ‖w‖ ^ 2 := by
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, neg_zero, mul_zero,
          sub_zero, zero_mul, add_zero]
      rw [hre, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      conv_rhs => rw [← one_mul ‖φ (c - w)‖]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖]))
        (norm_nonneg _)
    · have hc0 : ContinuousAt (fun ε : ℝ ↦ dampedFresnelKernel τ ε w * φ (c - w)) 0 := by
        refine ContinuousAt.mul ?_ continuousAt_const
        refine ContinuousAt.mul continuousAt_const (Complex.continuous_exp.continuousAt.comp ?_)
        exact (Complex.continuous_ofReal.continuousAt.neg.mul continuousAt_const).add
          continuousAt_const
      have hval : dampedFresnelKernel τ 0 w * φ (c - w) = ((τ / Real.pi : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 w : ℂ)) * φ (c - w)) := by
        simp [dampedFresnelKernel, mul_assoc]
      rw [← hval]
      exact hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hparseval : ∀ ε : ℝ, 0 < ε →
      ∫ w : ℂ, dampedFresnelKernel τ ε w * φ (c - w) =
        ∫ ξ : ℂ, 𝓕 (dampedFresnelKernel τ ε) ξ *
          ((Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) * 𝓕 φ ξ) := by
    intro ε hε
    let g : ℂ → ℂ := fun ξ ↦ (Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) * 𝓕 φ ξ
    have hg_int : Integrable g volume := by
      have hc_cont : Continuous fun ξ : ℂ ↦ (Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
      exact (𝓕 φ).integrable.bdd_mul hc_cont.aestronglyMeasurable
        (.of_forall fun ξ ↦ (Circle.norm_coe _).le)
    have hFg : ∀ w : ℂ, 𝓕 g w = φ (c - w) := fun w ↦ by
      rw [Real.fourier_eq]
      have hinv := DFunLike.congr_fun
        (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℂ, ℂ)) (F := 𝓢(ℂ, ℂ)) φ) (c - w)
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
      rw [← hinv]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [g, Circle.smul_def, smul_eq_mul]
      have hphase : (Real.fourierChar (-⟪ξ, w⟫_ℝ) : ℂ) * (Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) =
          (Real.fourierChar ⟪ξ, c - w⟫_ℝ : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        exact congrArg (fun r : ℝ ↦ (Real.fourierChar r : ℂ)) (by
          rw [inner_sub_right, real_inner_comm c ξ, real_inner_comm w ξ]
          ring)
      rw [← mul_assoc, hphase]
    have hL : Continuous fun p : ℂ × ℂ ↦ (innerₗ ℂ) p.1 p.2 := continuous_inner
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar hL (integrable_dampedFresnelKernel τ hε) hg_int
    rw [flip_innerₗ] at hswap
    simp only [smul_eq_mul] at hswap
    change ∫ ξ : ℂ, 𝓕 (dampedFresnelKernel τ ε) ξ * g ξ =
      ∫ w : ℂ, dampedFresnelKernel τ ε w * 𝓕 g w at hswap
    calc ∫ w : ℂ, dampedFresnelKernel τ ε w * φ (c - w)
        = ∫ w : ℂ, dampedFresnelKernel τ ε w * 𝓕 g w :=
            integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hFg w])
      _ = ∫ ξ : ℂ, 𝓕 (dampedFresnelKernel τ ε) ξ * g ξ := hswap.symm
  have hrhs : Tendsto (fun ε : ℝ ↦ ∫ w : ℂ, dampedFresnelKernel τ ε w * φ (c - w)) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun ξ : ℂ ↦ fresnelMultiplierSymbol τ ξ * 𝓕 φ ξ) c)) := by
    have htend : Tendsto (fun ε : ℝ ↦ ∫ ξ : ℂ, 𝓕 (dampedFresnelKernel τ ε) ξ *
        ((Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) * 𝓕 φ ξ)) (𝓝[>] 0)
        (𝓝 (∫ ξ : ℂ, fresnelMultiplierSymbol τ ξ *
          ((Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) * 𝓕 φ ξ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ : ℂ ↦ ‖𝓕 φ ξ‖) ?_ ?_ (𝓕 φ).integrable.norm (.of_forall fun ξ ↦ ?_)
      · refine eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_
        have hc1 : Continuous (𝓕 (dampedFresnelKernel τ ε)) :=
          (integrable_dampedFresnelKernel τ hε).continuous_fourier
        have hc2 : Continuous fun ξ : ℂ ↦ (Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) * 𝓕 φ ξ :=
          (continuous_subtype_val.comp
            (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))).mul
            (𝓕 φ).continuous
        exact (hc1.mul hc2).aestronglyMeasurable
      · refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ .of_forall fun ξ ↦ ?_
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_fourier_dampedFresnelKernel_le τ hε ξ)
      · exact (tendsto_fourier_dampedFresnelKernel hτ ξ).mul_const _
    have heq_rhs : 𝓕⁻ (fun ξ : ℂ ↦ fresnelMultiplierSymbol τ ξ * 𝓕 φ ξ) c =
        ∫ ξ : ℂ, fresnelMultiplierSymbol τ ξ * ((Real.fourierChar ⟪c, ξ⟫_ℝ : ℂ) * 𝓕 φ ξ) := by
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      rw [real_inner_comm ξ c]
      ring
    rw [heq_rhs]
    exact htend.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ (hparseval ε hε).symm)
  exact tendsto_nhds_unique hlhs hrhs

/-- Quantitative uniform error bound for `fresnelAverageL1 τ φ` against `φ` on Schwartz space. -/
theorem norm_fresnelAverageL1_sub_le_of_schwartz {τ : ℝ} (hτ : 0 < τ) (φ : 𝓢(ℂ, ℂ)) (c : ℂ) :
    ‖fresnelAverageL1 τ φ c - φ c‖ ≤ ∫ ξ : ℂ, ‖fresnelMultiplierSymbol τ ξ - 1‖ * ‖𝓕 φ ξ‖ := by
  have hinv := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℂ, ℂ)) (F := 𝓢(ℂ, ℂ)) φ) c
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  rw [fresnelAverageL1_eq_fourierInv_of_schwartz hτ φ c, ← hinv, Real.fourierInv_eq]
  have hint1 : Integrable (fun ξ : ℂ ↦ 𝐞 ⟪ξ, c⟫_ℝ • (fresnelMultiplierSymbol τ ξ * 𝓕 φ ξ)) := by
    simp_rw [Circle.smul_def, smul_eq_mul, ← mul_assoc]
    refine (𝓕 φ).integrable.bdd_mul (c := 1) ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).mul
        (continuous_fresnelMultiplierSymbol τ)).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul, norm_fresnelMultiplierSymbol]
  have hint2 : Integrable (fun ξ : ℂ ↦ 𝐞 ⟪ξ, c⟫_ℝ • 𝓕 φ ξ) := by
    simp_rw [Circle.smul_def, smul_eq_mul]
    refine (𝓕 φ).integrable.bdd_mul (c := 1) ?_ (.of_forall fun ξ ↦ (Circle.norm_coe _).le)
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul, ← sub_one_mul, norm_mul]

/-- **Uniform convergence on `ℂ` for Schwartz functions**: for every `φ ∈ 𝓢(ℂ, ℂ)`,
`fresnelAverageL1 τ φ → φ` uniformly on `ℂ` as `τ → +∞`. -/
theorem tendsto_uniform_fresnelAverageL1_sub_of_schwartz (φ : 𝓢(ℂ, ℂ)) :
    ∀ ε > 0, ∀ᶠ τ in atTop, ∀ c : ℂ, ‖fresnelAverageL1 τ φ c - φ c‖ < ε := by
  intro ε hε
  have hdom : Integrable (fun ξ : ℂ ↦ (2 : ℝ) * ‖𝓕 φ ξ‖) :=
    (𝓕 φ).integrable.norm.const_mul 2
  have hlim : Tendsto (fun τ : ℝ ↦ ∫ ξ : ℂ, ‖fresnelMultiplierSymbol τ ξ - 1‖ * ‖𝓕 φ ξ‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℂ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ 2 * ‖𝓕 φ ξ‖) ?_ ?_ hdom ?_
    · refine .of_forall fun τ ↦ ?_
      exact (((continuous_fresnelMultiplierSymbol τ).sub continuous_const).norm.mul
        (𝓕 φ).continuous.norm).aestronglyMeasurable
    · refine .of_forall fun τ ↦ .of_forall fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖fresnelMultiplierSymbol τ ξ - 1‖
          ≤ ‖fresnelMultiplierSymbol τ ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_fresnelMultiplierSymbol, norm_one]; norm_num
    · refine .of_forall fun ξ ↦ ?_
      have harg : Tendsto (fun τ : ℝ ↦
          -Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ) / (τ : ℂ))
          atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.ofReal.const_mul
          (-Complex.I * (Real.pi : ℂ) ^ 2 * (Complex.hyperbolicPhase 0 ξ : ℂ)))
        simp only [Complex.ofReal_zero, mul_zero] at h0
        refine h0.congr' (.of_forall fun τ ↦ ?_)
        simp only [div_eq_mul_inv, Complex.ofReal_inv]
      have hsym : Tendsto (fun τ : ℝ ↦ fresnelMultiplierSymbol τ ξ) atTop (𝓝 (1 : ℂ)) := by
        rw [← Complex.exp_zero]
        refine (Complex.continuous_exp.continuousAt.tendsto.comp harg).congr'
          (.of_forall fun τ ↦ ?_)
        simp [fresnelMultiplierSymbol_def, div_eq_mul_inv]
      have hnorm : Tendsto (fun τ : ℝ ↦ ‖fresnelMultiplierSymbol τ ξ - (1 : ℂ)‖) atTop (𝓝 0) := by
        simpa using (hsym.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
      simpa using hnorm.mul_const ‖(𝓕 φ) ξ‖
  have hev := (hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hev] with τ ⟨hτ_err, hτ_pos⟩ c
  exact (norm_fresnelAverageL1_sub_le_of_schwartz hτ_pos φ c).trans_lt hτ_err

/-- **Uniform convergence on `ℂ` for smooth compactly supported functions**: if `φ : ℂ → ℂ`
is `ContDiff ℝ (⊤ : ℕ∞)` and has compact support, then `fresnelAverageL1 τ φ → φ` uniformly on
`ℂ` as `τ → +∞`. -/
theorem tendsto_uniform_fresnelAverageL1_sub_of_contDiff_hasCompactSupport {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∀ ε > 0, ∀ᶠ τ in atTop, ∀ c : ℂ, ‖fresnelAverageL1 τ φ c - φ c‖ < ε := by
  let ψ : 𝓢(ℂ, ℂ) := hsupp.toSchwartzMap hφ
  have hψ : ∀ z : ℂ, ψ z = φ z := fun z ↦ HasCompactSupport.toSchwartzMap_toFun hsupp hφ z
  have havg : ∀ r : ℝ, ∀ c : ℂ, fresnelAverageL1 r ψ c = fresnelAverageL1 r φ c := fun r c ↦ by
    simp only [fresnelAverageL1_def, hψ]
  intro ε hε
  filter_upwards [tendsto_uniform_fresnelAverageL1_sub_of_schwartz ψ ε hε] with τ hτ c
  simpa [havg, hψ] using hτ c

/-! ### 4. Agreement of `fresnelAverageL1` and `fresnelAverageL2` on `𝓢(ℂ)` and `L¹ ∩ L²` -/

private theorem coeFn_fourierInv_toLp {h : ℂ → ℂ} (hh1 : Integrable h) (hh2 : MemLp h 2 volume) :
    ⇑(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume] 𝓕⁻ h := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh1.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hh1 hh2.coeFn_toLp φ

/-- For `τ > 0` and `φ ∈ 𝓢(ℂ, ℂ)`, `fresnelAverageL1 τ φ` agrees almost everywhere with the
`L²` Fourier multiplier `fresnelAverageL2 τ (φ.toLp 2)`. -/
theorem fresnelAverageL1_eq_fresnelAverageL2_of_schwartz {τ : ℝ} (hτ : 0 < τ) (φ : 𝓢(ℂ, ℂ)) :
    fresnelAverageL1 τ φ =ᵐ[volume] fresnelAverageL2 τ (φ.toLp 2) := by
  let g : ℂ → ℂ := fun ξ ↦ fresnelMultiplierSymbol τ ξ * 𝓕 φ ξ
  have hg1 : Integrable g :=
    (𝓕 φ).integrable.bdd_mul (continuous_fresnelMultiplierSymbol τ).aestronglyMeasurable
      (.of_forall fun ξ ↦ (norm_fresnelMultiplierSymbol τ ξ).le)
  have hg2 : MemLp g 2 volume :=
    ((𝓕 φ).memLp 2 volume).mono
      ((continuous_fresnelMultiplierSymbol τ).mul (𝓕 φ).continuous).aestronglyMeasurable
      (.of_forall fun ξ ↦ by
        rw [norm_mul, norm_fresnelMultiplierSymbol, one_mul])
  have hL2 : fresnelAverageL2 τ (φ.toLp 2) = 𝓕⁻ (hg2.toLp g) := by
    rw [fresnelAverageL2_def, Lp.fourierMultiplierCLM_apply, SchwartzMap.toLp_fourier_eq]
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (fresnelMultiplierSymbolLp τ) ((𝓕 φ).toLp 2),
      (memLp_fresnelMultiplierSymbol τ).coeFn_toLp, hg2.coeFn_toLp,
      (𝓕 φ).coeFn_toLp 2] with ξ h1 h2 h3 h4
    change (fresnelMultiplierSymbolLp τ • (𝓕 φ).toLp 2 volume) ξ = (hg2.toLp g) ξ
    rw [h1, Pi.smul_apply', smul_eq_mul]
    dsimp only [fresnelMultiplierSymbolLp]
    rw [h2, h4, h3]
  rw [hL2]
  filter_upwards [coeFn_fourierInv_toLp hg1 hg2] with c hc
  rw [fresnelAverageL1_eq_fourierInv_of_schwartz hτ φ c, hc]

/-- **Agreement of `L¹` and `L²` Fresnel operators on `L¹ ∩ L²`**: for `τ > 0` and
`f ∈ L¹(ℂ) ∩ L²(ℂ)`, `fresnelAverageL1 τ f =ᵐ[volume] fresnelAverageL2 τ (hf2.toLp f)`. -/
theorem fresnelAverageL1_ae_eq_fresnelAverageL2 {τ : ℝ} (hτ : 0 < τ) {f : ℂ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2 volume) :
    fresnelAverageL1 τ f =ᵐ[volume] fresnelAverageL2 τ (hf2.toLp f) := by
  have hsymm_sch : ∀ φ ψ : 𝓢(ℂ, ℂ),
      ∫ c : ℂ, (φ.toLp 2 : Lp ℂ 2 (volume : Measure ℂ)) c *
        (fresnelAverageL2 τ (ψ.toLp 2)) c =
      ∫ c : ℂ, (fresnelAverageL2 τ (φ.toLp 2)) c *
        (ψ.toLp 2 : Lp ℂ 2 (volume : Measure ℂ)) c := by
    intro φ ψ
    have hL : ∫ c : ℂ, (φ.toLp 2 : Lp ℂ 2 (volume : Measure ℂ)) c *
        (fresnelAverageL2 τ (ψ.toLp 2)) c = ∫ c : ℂ, φ c * fresnelAverageL1 τ ψ c := by
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp 2, fresnelAverageL1_eq_fresnelAverageL2_of_schwartz hτ ψ] with
        c h1 h2
      rw [h1, h2]
    have hR : ∫ c : ℂ, (fresnelAverageL2 τ (φ.toLp 2)) c *
        (ψ.toLp 2 : Lp ℂ 2 (volume : Measure ℂ)) c =
        ∫ c : ℂ, fresnelAverageL1 τ φ c * ψ c := by
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2, fresnelAverageL1_eq_fresnelAverageL2_of_schwartz hτ φ] with
        c h1 h2
      rw [h1, h2]
    rw [hL, hR, integral_mul_fresnelAverageL1_eq τ φ.integrable ψ.integrable]
  have hsymm_L2 : ∀ (u : Lp ℂ 2 (volume : Measure ℂ)) (ψ : 𝓢(ℂ, ℂ)),
      ∫ c : ℂ, u c * (fresnelAverageL2 τ (ψ.toLp 2)) c =
        ∫ c : ℂ, (fresnelAverageL2 τ u) c * (ψ.toLp 2 : Lp ℂ 2 (volume : Measure ℂ)) c := by
    intro u ψ
    let L1 : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
        |>.flip (fresnelAverageL2 τ (ψ.toLp 2))
    let L2 : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] ℂ :=
      ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
        |>.flip (ψ.toLp 2)).comp (fresnelAverageL2 τ)
    have heq : L1 u = L2 u := by
      refine DenseRange.induction_on
        (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume)
          ENNReal.ofNat_ne_top) u (isClosed_eq L1.continuous L2.continuous) fun φ ↦ ?_
      simp only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply',
        SchwartzMap.toLpCLM_apply]
      exact hsymm_sch φ ψ
    simpa only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply'] using heq
  refine EventuallyEq.symm (Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (fresnelAverageL2 τ (hf2.toLp f)) (continuous_fresnelAverageL1 τ hf1).locallyIntegrable
    fun ψ ↦ ?_)
  rw [Lp.toTemperedDistribution_apply]
  have hL : ∫ c : ℂ, ψ c • (fresnelAverageL2 τ (hf2.toLp f)) c =
      ∫ c : ℂ, (fresnelAverageL2 τ (hf2.toLp f)) c *
        (ψ.toLp 2 : Lp ℂ 2 (volume : Measure ℂ)) c := by
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2] with c hc
    rw [smul_eq_mul, hc, mul_comm]
  have hR : ∫ c : ℂ, ψ c • fresnelAverageL1 τ f c =
      ∫ c : ℂ, (hf2.toLp f) c * (fresnelAverageL2 τ (ψ.toLp 2)) c := by
    simp_rw [smul_eq_mul]
    rw [integral_mul_fresnelAverageL1_eq τ ψ.integrable hf1]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp,
      fresnelAverageL1_eq_fresnelAverageL2_of_schwartz hτ ψ] with c h1 h2
    rw [h1, h2, mul_comm]
  rw [hL, ← hsymm_L2 (hf2.toLp f) ψ, hR]

/-! ### 5. Positive Gaussian Witnesses and `L¹ → L∞` vs `L²` Sharpness Witness -/

private lemma integrable_gaussian_complex {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℂ ↦ Complex.exp (-(a : ℂ) * Complex.ofReal (‖z‖ ^ 2))) volume := by
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (show 0 < (a : ℂ).re by simpa using ha) 0 0

/-- Exact evaluation of `fresnelAverageL1` at the origin on the Gaussian `z ↦ exp (-a * ‖z‖ ^ 2)`
for any `a > 0` and `τ : ℝ`: it equals `τ / √(a ^ 2 + τ ^ 2)`. -/
theorem fresnelAverageL1_gaussian_zero {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    fresnelAverageL1 τ (fun z : ℂ ↦ Complex.exp (-(a : ℂ) * Complex.ofReal (‖z‖ ^ 2))) 0 =
      ((τ / Real.sqrt (a ^ 2 + τ ^ 2) : ℝ) : ℂ) := by
  let fx : ℝ → ℂ := fun x ↦ Complex.exp (-((a : ℂ) - Complex.I * τ) * (x : ℂ) ^ 2)
  let fy : ℝ → ℂ := fun y ↦ Complex.exp (-((a : ℂ) + Complex.I * τ) * (y : ℂ) ^ 2)
  have hbx : (-((a : ℂ) - Complex.I * τ)).re < 0 := by simpa using ha
  have hby : (-((a : ℂ) + Complex.I * τ)).re < 0 := by simpa using ha
  have hprod_eq : ∀ p : ℝ × ℝ,
      Complex.exp (Complex.I * (τ : ℂ) *
          (Complex.hyperbolicPhase 0 (Complex.measurableEquivRealProd.symm p) : ℂ)) *
        Complex.exp (-(a : ℂ) * Complex.ofReal (‖Complex.measurableEquivRealProd.symm p‖ ^ 2)) =
      fx p.1 * fy p.2 := by
    intro ⟨x, y⟩
    have hnormsq : (‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 : ℝ) = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hhyp : Complex.hyperbolicPhase 0 (Complex.measurableEquivRealProd.symm (x, y)) =
        x ^ 2 - y ^ 2 := by
      simp [Complex.hyperbolicPhase_zero]
    rw [hnormsq, hhyp]
    dsimp only [fx, fy]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [fresnelAverageL1_def, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  simp_rw [hprod_eq]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := fx) (g := fy),
    show ∫ x : ℝ, fx x = ((Real.pi : ℂ) / ((a : ℂ) - Complex.I * τ)) ^ (1 / 2 : ℂ) from by
      simpa [fx] using integral_cexp_quadratic hbx 0 0,
    show ∫ y : ℝ, fy y = ((Real.pi : ℂ) / ((a : ℂ) + Complex.I * τ)) ^ (1 / 2 : ℂ) from by
      simpa [fy] using integral_cexp_quadratic hby 0 0,
    cpow_half_mul_conj_div a ha τ, ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- **Positive Gaussian witness** at `a = 1`: for every `τ : ℝ`,
`fresnelAverageL1 τ (fun z ↦ exp (-‖z‖ ^ 2)) 0 = τ / √(1 + τ ^ 2)`. -/
theorem fresnelAverageL1_unitGaussian_zero (τ : ℝ) :
    fresnelAverageL1 τ (fun z : ℂ ↦ Complex.exp (-Complex.ofReal (‖z‖ ^ 2))) 0 =
      ((τ / Real.sqrt (1 + τ ^ 2) : ℝ) : ℂ) := by
  simpa using fresnelAverageL1_gaussian_zero zero_lt_one τ

/-- **Positive `L²`-isometry witness**: for the unit-normalized Gaussian `g ∈ L²(ℂ)` with
`‖g‖ = 1`, `‖fresnelAverageL2 τ g‖ = 1` for every `τ : ℝ`. -/
private theorem witness_fresnelAverageL2_norm_pres :
    ∃ g : Lp ℂ 2 (volume : Measure ℂ), ‖g‖ = 1 ∧ ∀ τ : ℝ, ‖fresnelAverageL2 τ g‖ = 1 := by
  let ψ : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (V := ℂ) (b := 1) (by norm_num)
  have hψ_ne : ψ.toLp 2 ≠ 0 := by
    intro h0
    have hz : ⇑(ψ.toLp 2 volume) =ᵐ[volume] (0 : ℂ → ℂ) := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 volume
    have hae : (ψ : ℂ → ℂ) =ᵐ[volume] 0 := (ψ.coeFn_toLp 2).symm.trans hz
    have hcont : Continuous (ψ : ℂ → ℂ) := ψ.continuous
    have heq := (hcont.ae_eq_iff_eq volume continuous_zero).mp hae
    have hval := congrFun heq 0
    simp [ψ, SchwartzMap.gaussian_apply] at hval
  have hnorm_pos : 0 < ‖ψ.toLp 2‖ := norm_pos_iff.mpr hψ_ne
  refine ⟨‖ψ.toLp 2‖⁻¹ • ψ.toLp 2, ?_, fun τ ↦ ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  · rw [norm_fresnelAverageL2, norm_smul, norm_inv, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']

/-- **Sharpness witness (`L¹ → L∞` unbounded growth vs `L²` unitarity)**: for every `C : ℝ`,
there exist `τ > 0` and an integrable function `f : ℂ → ℂ` with `∫ z, ‖f z‖ = 1` such that
`C < ‖fresnelAverageL1 τ f 0‖`. -/
private theorem witness_fresnelAverageL1_unbounded_of_l1_norm_one (C : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ f : ℂ → ℂ, Integrable f ∧ ∫ z : ℂ, ‖f z‖ = 1 ∧
      C < ‖fresnelAverageL1 τ f 0‖ := by
  obtain ⟨τ, hτ_pos, hτC⟩ : ∃ τ : ℝ, 0 < τ ∧ C < τ / (Real.pi * Real.sqrt 2) := by
    refine ⟨max 1 ((C + 1) * (Real.pi * Real.sqrt 2)), by positivity, ?_⟩
    have hden : 0 < Real.pi * Real.sqrt 2 := by positivity
    rw [lt_div_iff₀ hden]
    linarith [le_max_right 1 ((C + 1) * (Real.pi * Real.sqrt 2))]
  let f : ℂ → ℂ := fun z ↦
    ((τ / Real.pi : ℝ) : ℂ) * Complex.exp (-(τ : ℂ) * Complex.ofReal (‖z‖ ^ 2))
  have hf_int : Integrable f := (integrable_gaussian_complex hτ_pos).const_mul _
  have hgauss_int : ∫ z : ℂ, Real.exp (-τ * ‖z‖ ^ 2) = Real.pi / τ := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hτ_pos
    have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    rw [hdim] at h
    simpa using h
  have hf_l1 : ∫ z : ℂ, ‖f z‖ = 1 := by
    have hnorm : ∀ z : ℂ, ‖f z‖ = (τ / Real.pi) * Real.exp (-τ * ‖z‖ ^ 2) := fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
      have hre : (-(τ : ℂ) * Complex.ofReal (‖z‖ ^ 2)).re = -τ * ‖z‖ ^ 2 := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
      rw [hre]
    simp_rw [hnorm]
    rw [integral_const_mul, hgauss_int]
    field_simp [Real.pi_ne_zero, hτ_pos.ne']
  have hval : fresnelAverageL1 τ f 0 = ((τ / (Real.pi * Real.sqrt 2) : ℝ) : ℂ) := by
    have hscale : fresnelAverageL1 τ f 0 =
        ((τ / Real.pi : ℝ) : ℂ) *
          fresnelAverageL1 τ (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * Complex.ofReal (‖z‖ ^ 2))) 0 := by
      simp only [fresnelAverageL1_def, f]
      calc ((τ / Real.pi : ℝ) : ℂ) * ∫ z₀ : ℂ,
            Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 z₀ : ℂ)) *
              (((τ / Real.pi : ℝ) : ℂ) * Complex.exp (-(τ : ℂ) * Complex.ofReal (‖z₀‖ ^ 2)))
          = ((τ / Real.pi : ℝ) : ℂ) * ∫ z₀ : ℂ,
              ((τ / Real.pi : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 z₀ : ℂ)) *
                  Complex.exp (-(τ : ℂ) * Complex.ofReal (‖z₀‖ ^ 2))) := by
              congr 1; refine integral_congr_ae (.of_forall fun z₀ ↦ by ring)
        _ = ((τ / Real.pi : ℝ) : ℂ) * (((τ / Real.pi : ℝ) : ℂ) * ∫ z₀ : ℂ,
              Complex.exp (Complex.I * (τ : ℂ) * (Complex.hyperbolicPhase 0 z₀ : ℂ)) *
                Complex.exp (-(τ : ℂ) * Complex.ofReal (‖z₀‖ ^ 2))) := by
              rw [integral_const_mul]
    rw [hscale, fresnelAverageL1_gaussian_zero hτ_pos τ, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (τ ^ 2 + τ ^ 2) = τ * Real.sqrt 2 := by
      rw [← two_mul, mul_comm 2, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ_pos.le]
    rw [hsq]
    field_simp [Real.pi_ne_zero, hτ_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  refine ⟨τ, hτ_pos, f, hf_int, hf_l1, ?_⟩
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact hτC

end PaperLib.MeasureTheory
