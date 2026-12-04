/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Decay

/-!
# Paley–Wiener Test Functions and Box-Convolution Estimates

This module provides two reusable Fourier-analytic tools used in spectral asymptotics and
Weyl-law trace-formula arguments:

1. **Holomorphic angular Fourier–Laplace transform and smooth non-negative Paley–Wiener test
   functions**: for a function $f : \mathbb{R} \to \mathbb{C}$, we define its holomorphic angular
   Fourier transform
   $$(\mathcal{H} f)(z) = \int_{\mathbb{R}} f(x) e^{-i x z}\,dx,$$
   establish its scaling, modulation, cosine-modulation, convolution, Fourier-inversion, entirety,
   and Paley–Wiener rapid-decay estimates on horizontal strips $|\mathrm{Im}\,z| \le \sigma$, and
   construct for every $C > 0$ and $R > 0$ a smooth, even, non-negative real function $g$ supported
   in $[-C, C]$ whose transform $h = \mathcal{H} g$ is entire, even, real-valued and non-negative
   on $\mathbb{R}$, strictly positive on $[-R, R]$ and on the entire imaginary axis $i\mathbb{R}$,
   normalized by $h(0) = 1$, with $\int_{\mathbb{R}} \mathrm{Re}\, h(r)\,dr = 2\pi g(0) > 0$, and
   rapidly decaying on every horizontal strip.

2. **Müller's box-convolution estimates (1D and multidimensional)**: for a real kernel $h \in L^1$
   with $\int_{\mathbb{R}} h = 1$ and finite $(k+1)$-th moment
   $\mu_k(h) = \int_{\mathbb{R}} |u|(1 + |u|)^k |h(u)|\,du < \infty$, and a measurable weight
   $p : \mathbb{R} \to \mathbb{C}$ satisfying $\|p(r)\| \le A (1 + |r|)^k$, we prove the explicit
   non-asymptotic box-convolution error bound
   $$\left\|\int_{-x}^x \int_{\mathbb{R}} h(t - r) p(r)\,dr\,dt - \int_{-x}^x p(t)\,dt\right\|
     \le 2 A (1 + x)^k \mu_k(h)$$
   for all $x \ge 0$ (together with the sharper linear-growth form for $k = 1$, the symmetrized
   kernel variant for even $h, p$, the multidimensional product box-convolution bound on
   $K_x = \prod_{i \in \iota} [-x_i, x_i]$, and multidimensional probability-kernel box-tail
   inequalities).

## Main declarations

* `Fourier.holoFourier`, `Fourier.holoFourier_def`, `Fourier.holoFourier_ofReal_eq_fourier`,
  `Fourier.holoFourier_dilate`, `Fourier.holoFourier_modulate`,
  `Fourier.holoFourier_cos_modulate`, `Fourier.holoFourier_ofReal_convolution`,
  `Fourier.integral_holoFourier_real_eq`, `Fourier.differentiable_holoFourier`,
  `Fourier.exists_strip_decay_holoFourier`, `Fourier.exists_real_decay_holoFourier`,
  `Fourier.integrable_pow_mul_norm_holoFourier_real`: holomorphic angular Fourier transform API.
* `Fourier.exists_even_paleyWiener_testFunction`,
  `Fourier.exists_even_paleyWiener_testFunction_half`,
  `Fourier.exists_even_paleyWiener_unitMass_kernel`: existence of smooth compactly-supported even
  Paley–Wiener test functions and normalized real kernels.
* `Fourier.norm_integral_Icc_convolution_sub_le`,
  `Fourier.norm_integral_Icc_convolution_sub_le_linear`,
  `Fourier.norm_integral_Icc_symm_convolution_sub_le`: 1D Müller box-convolution estimates.
* `Fourier.norm_integral_pi_box_convolution_sub_le`,
  `Fourier.one_sub_integral_pi_box_le_sum_compl`,
  `Fourier.integral_pi_box_le_tail_of_notMem`: multidimensional product box-convolution and
  box-tail bounds.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff Convolution FourierTransform Topology

namespace Fourier

/-! ### Holomorphic Angular Fourier–Laplace Transform -/

section HoloFourier

/-- The holomorphic angular Fourier–Laplace transform of `f : ℝ → ℂ`, defined by
`holoFourier f z = ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * z)`. -/
@[expose] def holoFourier (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * z)

/-- Definitional unfolding of `Fourier.holoFourier`. -/
theorem holoFourier_def (f : ℝ → ℂ) (z : ℂ) :
    holoFourier f z = ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * z) := rfl

@[simp]
theorem holoFourier_zero (f : ℝ → ℂ) : holoFourier f 0 = ∫ x : ℝ, f x := by
  simp [holoFourier]

/-- Scaling the input function by a constant scales `holoFourier` by the same constant. -/
theorem holoFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    holoFourier (fun x ↦ c * f x) z = c * holoFourier f z := by
  simp only [holoFourier, mul_assoc, integral_const_mul]

/-- On the real axis, `holoFourier f r` agrees with the Mathlib Fourier transform
`𝓕 f ((2 * π)⁻¹ * r)`. -/
theorem holoFourier_ofReal_eq_fourier (f : ℝ → ℂ) (r : ℝ) :
    holoFourier f (r : ℂ) = 𝓕 f ((2 * Real.pi)⁻¹ * r) := by
  have h := TauCeti.integral_exp_smul_eq_fourier f r
  rw [smul_eq_mul] at h
  rw [holoFourier_def, ← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (f x)]
  congr 2
  push_cast
  ring

/-- Negating the frequency variable reflects the spatial variable of `holoFourier`. -/
theorem holoFourier_neg (f : ℝ → ℂ) (z : ℂ) :
    holoFourier f (-z) = holoFourier (fun x ↦ f (-x)) z := by
  rw [holoFourier_def, holoFourier_def, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-- The holomorphic angular Fourier transform of an even function is even. -/
theorem holoFourier_even {f : ℝ → ℂ} (heven : ∀ x : ℝ, f (-x) = f x) (z : ℂ) :
    holoFourier f (-z) = holoFourier f z := by
  rw [holoFourier_neg]
  simp only [heven]

/-- For an even function `f`, `holoFourier f z` equals `∫ x, f x * exp (I * x * z)`. -/
theorem holoFourier_eq_plus_exp_of_even {f : ℝ → ℂ} (heven : ∀ x : ℝ, f (-x) = f x) (z : ℂ) :
    holoFourier f z = ∫ x : ℝ, f x * Complex.exp (Complex.I * (x : ℂ) * z) := by
  rw [← holoFourier_even heven z, holoFourier_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  ring

/-- **Spatial scaling identity** for `holoFourier`: composing `f` with multiplication by `c ≠ 0`
rescales the transform by `|c|⁻¹` and dilates the frequency by `c⁻¹`. -/
theorem holoFourier_comp_mul (f : ℝ → ℂ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    holoFourier (fun x ↦ f (c * x)) z =
      ((|c|⁻¹ : ℝ) : ℂ) * holoFourier f (((c⁻¹ : ℝ) : ℂ) * z) := by
  rw [holoFourier_def, holoFourier_def]
  have h1 : ∀ x : ℝ, f (c * x) * Complex.exp (-Complex.I * (x : ℂ) * z) =
      (fun u : ℝ ↦ f u * Complex.exp (-Complex.I * (u : ℂ) * (((c⁻¹ : ℝ) : ℂ) * z))) (c * x) := by
    intro x
    dsimp only
    congr 2
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    push_cast
    field_simp [hc']
  simp_rw [h1]
  rw [Measure.integral_comp_mul_left (fun u : ℝ ↦
      f u * Complex.exp (-Complex.I * (u : ℂ) * (((c⁻¹ : ℝ) : ℂ) * z))) c]
  simp [Complex.real_smul, abs_inv]

/-- **$L^1$-normalized dilation identity** for `holoFourier`: for `0 < δ`,
`holoFourier (x ↦ δ⁻¹ * f (x / δ)) z = holoFourier f (δ * z)`. -/
theorem holoFourier_dilate (f : ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    holoFourier (fun x ↦ ((δ⁻¹ : ℝ) : ℂ) * f (x / δ)) z = holoFourier f ((δ : ℂ) * z) := by
  have hdiv : (fun x : ℝ ↦ ((δ⁻¹ : ℝ) : ℂ) * f (x / δ)) =
      fun x : ℝ ↦ ((δ⁻¹ : ℝ) : ℂ) * f (δ⁻¹ * x) := by
    ext x; rw [div_eq_inv_mul]
  rw [hdiv, holoFourier_const_mul, holoFourier_comp_mul f (inv_ne_zero hδ.ne'), abs_inv, inv_inv,
    abs_of_pos hδ, inv_inv, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne',
    Complex.ofReal_one, one_mul]

/-- **Frequency modulation identity** for `holoFourier`: multiplying `f` by `exp (I * x * μ)`
translates the frequency argument by `μ`. -/
theorem holoFourier_modulate (f : ℝ → ℂ) (μ z : ℂ) :
    holoFourier (fun x ↦ f x * Complex.exp (Complex.I * (x : ℂ) * μ)) z =
      holoFourier f (z - μ) := by
  rw [holoFourier_def, holoFourier_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem integrable_mul_exp_of_hasCompactSupport {f : ℝ → ℂ} (hf : Integrable f)
    (hsupp : HasCompactSupport f) (z : ℂ) :
    Integrable fun x : ℝ ↦ f x * Complex.exp (-Complex.I * (x : ℂ) * z) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  set R' : ℝ := max R 0
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ f x * Complex.exp (-Complex.I * (x : ℂ) * z)) volume :=
    hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).aestronglyMeasurable
  refine (hf.norm.const_mul (Real.exp (R' * |z.im|))).mono' hmeas (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport f
  · have hxb : |x| ≤ R' := by
      have hmem := hR hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left R 0)
    have hre : (-Complex.I * (x : ℂ) * z).re = x * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre, mul_comm (Real.exp (R' * |z.im|))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc x * z.im ≤ |x * z.im| := le_abs_self _
      _ = |x| * |z.im| := abs_mul x z.im
      _ ≤ R' * |z.im| := by gcongr
  · have hfx : f x = 0 := Function.notMem_support.mp fun h ↦ hx (subset_tsupport f h)
    simp only [hfx, zero_mul, norm_zero]
    positivity

/-- **Cosine modulation identity** for `holoFourier`: multiplying a compactly supported integrable
function `f` by `cos (x * μ)` produces the symmetrized shift
`(holoFourier f (z - μ) + holoFourier f (z + μ)) / 2`. -/
theorem holoFourier_cos_modulate {f : ℝ → ℂ} (hf : Integrable f) (hsupp : HasCompactSupport f)
    (μ z : ℂ) :
    holoFourier (fun x ↦ f x * Complex.cos ((x : ℂ) * μ)) z =
      (holoFourier f (z - μ) + holoFourier f (z + μ)) / 2 := by
  have hint1 := integrable_mul_exp_of_hasCompactSupport hf hsupp (z - μ)
  have hint2 := integrable_mul_exp_of_hasCompactSupport hf hsupp (z + μ)
  rw [holoFourier_def]
  have hpt : ∀ x : ℝ,
      f x * Complex.cos ((x : ℂ) * μ) * Complex.exp (-Complex.I * (x : ℂ) * z) =
        (f x * Complex.exp (-Complex.I * (x : ℂ) * (z - μ)) +
          f x * Complex.exp (-Complex.I * (x : ℂ) * (z + μ))) / 2 := by
    intro x
    rw [Complex.cos]
    have h1 : Complex.exp ((x : ℂ) * μ * Complex.I) * Complex.exp (-Complex.I * (x : ℂ) * z) =
        Complex.exp (-Complex.I * (x : ℂ) * (z - μ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-((x : ℂ) * μ) * Complex.I) * Complex.exp (-Complex.I * (x : ℂ) * z) =
        Complex.exp (-Complex.I * (x : ℂ) * (z + μ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc f x * ((Complex.exp ((x : ℂ) * μ * Complex.I) +
          Complex.exp (-((x : ℂ) * μ) * Complex.I)) / 2) *
          Complex.exp (-Complex.I * (x : ℂ) * z)
        = (f x * (Complex.exp ((x : ℂ) * μ * Complex.I) *
            Complex.exp (-Complex.I * (x : ℂ) * z)) +
          f x * (Complex.exp (-((x : ℂ) * μ) * Complex.I) *
            Complex.exp (-Complex.I * (x : ℂ) * z))) / 2 := by ring
      _ = _ := by rw [h1, h2]
  simp_rw [hpt]
  rw [integral_div, integral_add hint1 hint2, holoFourier_def, holoFourier_def]

/-- **Convolution theorem** on the real axis for `holoFourier`. -/
theorem holoFourier_ofReal_convolution {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (r : ℝ) :
    holoFourier (f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂) (r : ℂ) =
      holoFourier f₁ (r : ℂ) * holoFourier f₂ (r : ℂ) := by
  simp only [holoFourier_ofReal_eq_fourier, Real.fourier_mul_convolution_eq hf₁ hf₂]

/-- **Fourier inversion at the origin** for `holoFourier`: for a continuous integrable function
`f : ℝ → ℂ` with integrable Fourier transform `𝓕 f`,
`∫ r : ℝ, holoFourier f r = 2 * π * f 0`. -/
theorem integral_holoFourier_real_eq {f : ℝ → ℂ} (hcont : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) :
    ∫ r : ℝ, holoFourier f (r : ℂ) = (2 * Real.pi : ℂ) * f 0 := by
  simp_rw [holoFourier_ofReal_eq_fourier]
  rw [Measure.integral_comp_mul_left (𝓕 f) (2 * Real.pi)⁻¹]
  rw [inv_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul]
  have hinv := congrFun (hcont.fourierInv_fourier_eq hf hF) 0
  have h0 : 𝓕⁻ (𝓕 f) 0 = ∫ ξ : ℝ, 𝓕 f ξ := by simp [Real.fourierInv_eq]
  rw [← h0, hinv]
  push_cast
  ring

/-- **Entirety of `holoFourier`**: the holomorphic angular Fourier transform of a compactly
supported integrable function `f : ℝ → ℂ` is entire (`Differentiable ℂ`). -/
theorem differentiable_holoFourier {f : ℝ → ℂ} (hf : Integrable f) (hsupp : HasCompactSupport f) :
    Differentiable ℂ (holoFourier f) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  set R' : ℝ := max R 1
  have hf_zero (x : ℝ) (hx : R' < |x|) : f x = 0 := by
    refine Function.notMem_support.mp fun hmem ↦ ?_
    have hcb := hR (subset_tsupport f hmem)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    linarith [le_max_left R 1]
  set K : ℂ → ℝ → ℂ := fun z x ↦ f x * Complex.exp (-Complex.I * (x : ℂ) * z)
  set K' : ℂ → ℝ → ℂ := fun z x ↦
    (-Complex.I * (x : ℂ)) * f x * Complex.exp (-Complex.I * (x : ℂ) * z)
  have hK_meas (z : ℂ) : AEStronglyMeasurable (K z) volume :=
    (integrable_mul_exp_of_hasCompactSupport hf hsupp z).aestronglyMeasurable
  intro z₀
  set M : ℝ := Real.exp (R' * (‖z₀‖ + 1))
  set bound : ℝ → ℝ := fun x ↦ (R' * M) * ‖f x‖
  have hK'0_meas : AEStronglyMeasurable (K' z₀) volume := by
    have hcont : Continuous fun x : ℝ ↦
        (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ) * z₀) :=
      (continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    refine (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, K']
    ring
  have hdiff_pt (x : ℝ) (z : ℂ) : HasDerivAt (K · x) (K' z x) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * (x : ℂ) * w) (-Complex.I * (x : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (-Complex.I * (x : ℂ))
    exact (hlin.cexp.const_mul (f x)).congr_deriv (by simp only [K']; ring)
  have hdom (x : ℝ) (z : ℂ) (hz : z ∈ Metric.ball z₀ 1) : ‖K' z x‖ ≤ bound x := by
    by_cases hx : |x| ≤ R'
    · have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        linarith [sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀]
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * z)‖ ≤ M := by
        rw [Complex.norm_exp]
        have hre : (-Complex.I * (x : ℂ) * z).re = x * z.im := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        calc x * z.im ≤ |x * z.im| := le_abs_self _
          _ = |x| * |z.im| := abs_mul x z.im
          _ ≤ R' * ‖z‖ := by gcongr; exact Complex.abs_im_le_norm z
          _ ≤ R' * (‖z₀‖ + 1) := by gcongr
      have hcoef : ‖-Complex.I * (x : ℂ)‖ ≤ R' := by
        simpa [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hx
      dsimp only [K', bound]
      rw [norm_mul, norm_mul]
      calc ‖-Complex.I * (x : ℂ)‖ * ‖f x‖ * ‖Complex.exp (-Complex.I * (x : ℂ) * z)‖
          = (‖-Complex.I * (x : ℂ)‖ * ‖Complex.exp (-Complex.I * (x : ℂ) * z)‖) * ‖f x‖ := by ring
        _ ≤ (R' * M) * ‖f x‖ := by gcongr
    · push Not at hx
      simp [K', bound, hf_zero x hx]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (.of_forall hK_meas)
    (integrable_mul_exp_of_hasCompactSupport hf hsupp z₀) hK'0_meas (.of_forall hdom)
    (hf.norm.const_mul _) (.of_forall fun x z _ ↦ hdiff_pt x z)).2.differentiableAt

private theorem norm_iteratedDeriv_mul_exp_le :
    ∀ (p : ℕ) {f : ℝ → ℂ} {σ C : ℝ}, ContDiff ℝ ∞ f → 0 ≤ σ → 0 ≤ C →
      (∀ j ≤ p, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C) →
      ∀ v : ℝ, |v| ≤ σ → ∀ x : ℝ,
        ‖iteratedDeriv p (fun t : ℝ ↦ f t * ((Real.exp (v * t) : ℝ) : ℂ)) x‖ ≤
          (1 + σ) ^ p * C * Real.exp (v * x) := by
  intro p
  induction p with
  | zero =>
    intro f σ C _ _ _ hC v _ x
    simp only [iteratedDeriv_zero, pow_zero, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hC 0 le_rfl x) (Real.exp_pos _).le
  | succ p ih =>
    intro f σ C hf hσ hC0 hC v hv x
    have hf_deriv : ContDiff ℝ ∞ (deriv f) := (hf.of_le (by simp)).deriv'
    have hf1 : ContDiff ℝ ∞ (fun t : ℝ ↦ deriv f t + (v : ℂ) * f t) :=
      hf_deriv.add (contDiff_const.mul hf)
    have hderiv : deriv (fun t : ℝ ↦ f t * ((Real.exp (v * t) : ℝ) : ℂ)) =
        fun t : ℝ ↦ (deriv f t + (v : ℂ) * f t) * ((Real.exp (v * t) : ℝ) : ℂ) := by
      ext t
      have hfd : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
      have he : HasDerivAt (fun s : ℝ ↦ ((Real.exp (v * s) : ℝ) : ℂ))
          ((v : ℂ) * ((Real.exp (v * t) : ℝ) : ℂ)) t := by
        have hce : HasDerivAt (fun s : ℝ ↦ Complex.exp ((v : ℂ) * (s : ℂ)))
            (Complex.exp ((v : ℂ) * (t : ℂ)) * (v : ℂ)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ (v : ℂ) * (s : ℂ)) (v : ℂ) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (v : ℂ)
          exact hlin.cexp
        refine hce.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
        · simp [Complex.ofReal_exp, Complex.ofReal_mul]
        · simp [Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
      have hmul : HasDerivAt (fun s : ℝ ↦ f s * ((Real.exp (v * s) : ℝ) : ℂ))
          (deriv f t * ((Real.exp (v * t) : ℝ) : ℂ) +
            f t * ((v : ℂ) * ((Real.exp (v * t) : ℝ) : ℂ))) t := hfd.mul he
      rw [hmul.deriv]
      ring
    have hC1 : ∀ j ≤ p, ∀ t : ℝ, ‖iteratedDeriv j (fun s ↦ deriv f s + (v : ℂ) * f s) t‖ ≤
        (1 + σ) * C := by
      intro j hj t
      have h1 : ContDiffAt ℝ j (deriv f) t := hf_deriv.contDiffAt.of_le (by simp)
      have h2 : ContDiffAt ℝ j (fun s ↦ (v : ℂ) * f s) t :=
        (contDiff_const.mul hf).contDiffAt.of_le (by simp)
      rw [show (fun s ↦ deriv f s + (v : ℂ) * f s) = deriv f + fun s ↦ (v : ℂ) * f s from rfl,
        iteratedDeriv_add h1 h2, ← iteratedDeriv_succ', iteratedDeriv_const_mul_field]
      calc ‖iteratedDeriv (j + 1) f t + (v : ℂ) * iteratedDeriv j f t‖
          ≤ ‖iteratedDeriv (j + 1) f t‖ + ‖(v : ℂ) * iteratedDeriv j f t‖ := norm_add_le _ _
        _ = ‖iteratedDeriv (j + 1) f t‖ + |v| * ‖iteratedDeriv j f t‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ C + σ * C := by
            have ha := hC (j + 1) (Nat.succ_le_succ hj) t
            have hb := hC j (hj.trans (Nat.le_succ p)) t
            nlinarith [norm_nonneg (iteratedDeriv j f t)]
        _ = (1 + σ) * C := by ring
    rw [iteratedDeriv_succ', hderiv]
    have hstep := ih hf1 hσ (by positivity) hC1 v hv x
    calc ‖iteratedDeriv p (fun t ↦ (deriv f t + (v : ℂ) * f t) *
            ((Real.exp (v * t) : ℝ) : ℂ)) x‖
        ≤ (1 + σ) ^ p * ((1 + σ) * C) * Real.exp (v * x) := hstep
      _ = (1 + σ) ^ (p + 1) * C * Real.exp (v * x) := by ring

/-- **Paley–Wiener rapid decay on horizontal strips**: if `f : ℝ → ℂ` is smooth (`ContDiff ℝ ∞`)
and compactly supported, then for every `N : ℕ` and strip half-width `σ ≥ 0`,
`(1 + |z.re|) ^ N * ‖holoFourier f z‖` is uniformly bounded on `|z.im| ≤ σ`. -/
theorem exists_strip_decay_holoFourier {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |z.im| ≤ σ → (1 + |z.re|) ^ N * ‖holoFourier f z‖ ≤ M := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  set S : Set ℝ := Set.Icc (-R') R'
  have hS_sub : tsupport f ⊆ S := fun x hx ↦ by
    have hxb := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxb
    exact abs_le.mp (hxb.trans (le_max_left R 0))
  have hzero_out : ∀ {g : ℝ → ℂ} (hgS : tsupport g ⊆ S) (p : ℕ) {x : ℝ}, x ∉ S →
      iteratedDeriv p g x = 0 := by
    intro g hgS p x hx
    by_contra hne
    have hmem : x ∈ tsupport (iteratedFDeriv ℝ p g) := by
      apply subset_tsupport
      rw [Function.mem_support]
      intro h0
      apply hne
      have hnorm := norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := g) (n := p) (x := x)
      rw [h0, norm_zero] at hnorm
      exact norm_eq_zero.mp hnorm.symm
    exact hx (hgS (tsupport_iteratedFDeriv_subset p hmem))
  have hbound_j : ∀ j : Fin (N + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ Cj := by
    intro j
    obtain ⟨Cj, hCj⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv j (by simp)).continuousOn
    refine ⟨max Cj 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · exact (hCj x hx).trans (le_max_left _ _)
    · rw [hzero_out hS_sub j hx, norm_zero]; exact le_max_right _ _
  choose Cf hCf_nonneg hCf using hbound_j
  set C : ℝ := ∑ j : Fin (N + 1), Cf j
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hCf_nonneg j
  have hC_all : ∀ j ≤ N, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C := fun j hj x ↦
    (hCf ⟨j, Nat.lt_succ_of_le hj⟩ x).trans
      (Finset.single_le_sum (fun i _ ↦ hCf_nonneg i) (Finset.mem_univ _))
  set C₁ : ℝ := (1 + σ) ^ N * C * Real.exp (σ * R')
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  refine ⟨(4 * Real.pi) ^ N * (C₁ * volume.real S), by positivity, fun z hz ↦ ?_⟩
  set u : ℝ := z.re
  set v : ℝ := z.im
  set g : ℝ → ℂ := fun x ↦ f x * ((Real.exp (v * x) : ℝ) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g :=
    hf.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hg_supp : tsupport g ⊆ S := closure_minimal (fun x hx ↦
    hS_sub (subset_tsupport f fun h0 ↦ hx (by simp [g, h0]))) isClosed_Icc
  have hholo_eq : holoFourier f z = 𝓕 g ((2 * Real.pi)⁻¹ * u) := by
    rw [← holoFourier_ofReal_eq_fourier g u, holoFourier_def, holoFourier_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hexp : Complex.exp (-Complex.I * (x : ℂ) * z) =
        ((Real.exp (v * x) : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [(Complex.re_add_im z).symm]
      push_cast; ring_nf; simp [Complex.I_sq]; rfl
    dsimp only [g]
    rw [hexp]; ring
  have hderiv_bound : ∀ p ≤ N, ∀ x : ℝ, ‖iteratedFDeriv ℝ p g x‖ ≤ C₁ := by
    intro p hp x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases hx : x ∈ S
    · have hvx : v * x ≤ σ * R' := by
        have hxabs : |x| ≤ R' := abs_le.mpr hx
        calc v * x ≤ |v * x| := le_abs_self _
          _ = |v| * |x| := abs_mul v x
          _ ≤ σ * R' := by gcongr
      have hstep := norm_iteratedDeriv_mul_exp_le p hf hσ hC_nonneg
        (fun j hj t ↦ hC_all j (hj.trans hp) t) v hz x
      have hpow : (1 + σ) ^ p ≤ (1 + σ) ^ N := pow_le_pow_right₀ (by linarith) hp
      have hexp_le : Real.exp (v * x) ≤ Real.exp (σ * R') := Real.exp_le_exp.mpr hvx
      calc ‖iteratedDeriv p g x‖ ≤ (1 + σ) ^ p * C * Real.exp (v * x) := hstep
        _ ≤ (1 + σ) ^ N * C * Real.exp (σ * R') := by gcongr
    · rw [hzero_out hg_supp p hx, norm_zero]; exact hC₁_nonneg
  have hdecay := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (hg_smooth.of_le (by simp)) isCompact_Icc.measure_lt_top.ne hg_supp hderiv_bound
    ((2 * Real.pi)⁻¹ * u)
  rw [← hholo_eq] at hdecay
  have h1u : 1 + |u| ≤ 2 * Real.pi * (1 + ‖(2 * Real.pi)⁻¹ * u‖) := by
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.two_pi_pos]
    have hmul : 2 * Real.pi * ((2 * Real.pi)⁻¹ * |u|) = |u| := by
      field_simp [Real.two_pi_pos.ne']
    nlinarith [Real.two_le_pi]
  have h1u_pow : (1 + |u|) ^ N ≤ (2 * Real.pi) ^ N * (1 + ‖(2 * Real.pi)⁻¹ * u‖) ^ N := by
    calc (1 + |u|) ^ N ≤ (2 * Real.pi * (1 + ‖(2 * Real.pi)⁻¹ * u‖)) ^ N := by gcongr
      _ = (2 * Real.pi) ^ N * (1 + ‖(2 * Real.pi)⁻¹ * u‖) ^ N := mul_pow _ _ N
  calc (1 + |z.re|) ^ N * ‖holoFourier f z‖
      ≤ (2 * Real.pi) ^ N * ((1 + ‖(2 * Real.pi)⁻¹ * u‖) ^ N * ‖holoFourier f z‖) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1u_pow (norm_nonneg _)
    _ ≤ (2 * Real.pi) ^ N * (2 ^ N * (C₁ * volume.real S)) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (4 * Real.pi) ^ N * (C₁ * volume.real S) := by rw [← mul_assoc, ← mul_pow]; ring

/-- **Real-axis rapid decay** of `holoFourier f`: for smooth compactly supported `f : ℝ → ℂ` and
every `N : ℕ`, `(1 + |r|) ^ N * ‖holoFourier f r‖` is uniformly bounded on `ℝ`. -/
theorem exists_real_decay_holoFourier {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, (1 + |r|) ^ N * ‖holoFourier f (r : ℂ)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_strip_decay_holoFourier hf hsupp N le_rfl
  exact ⟨M, hM0, fun r ↦ by simpa using hM (r : ℂ) (by simp)⟩

private theorem integrable_inv_one_add_abs_sq :
    Integrable (fun r : ℝ ↦ ((1 + |r|) ^ 2)⁻¹) := by
  have hcont : Continuous fun r : ℝ ↦ ((1 + |r|) ^ 2)⁻¹ :=
    ((continuous_const.add continuous_abs).pow 2).inv₀
      (fun r ↦ (sq_pos_of_pos (by dsimp only [Pi.add_apply]; linarith [abs_nonneg r])).ne')
  refine (integrable_inv_one_add_sq.const_mul 2).mono' hcont.aestronglyMeasurable
    (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hden : 1 + r ^ 2 ≤ 2 * (1 + |r|) ^ 2 := by
    have : (1 + |r|) ^ 2 = 1 + 2 * |r| + r ^ 2 := by rw [add_sq, sq_abs]; ring
    nlinarith [abs_nonneg r]
  rw [show 2 * (1 + r ^ 2)⁻¹ = 2 / (1 + r ^ 2) by ring, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- For smooth compactly supported `f : ℝ → ℂ` and every `k : ℕ`, the weighted norm
`r ↦ (1 + |r|) ^ k * ‖holoFourier f r‖` is integrable on `ℝ`. -/
theorem integrable_pow_mul_norm_holoFourier_real {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (k : ℕ) :
    Integrable (fun r : ℝ ↦ (1 + |r|) ^ k * ‖holoFourier f (r : ℂ)‖) := by
  obtain ⟨M, hM0, hM⟩ := exists_real_decay_holoFourier hf hsupp (k + 2)
  have hint_f : Integrable f := hf.continuous.integrable_of_hasCompactSupport hsupp
  have hcont : Continuous fun r : ℝ ↦ holoFourier f (r : ℂ) :=
    (differentiable_holoFourier hint_f hsupp).continuous.comp Complex.continuous_ofReal
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ (1 + |r|) ^ k * ‖holoFourier f (r : ℂ)‖) volume :=
    (((continuous_const.add continuous_abs).pow k).mul hcont.norm).aestronglyMeasurable
  refine (integrable_inv_one_add_abs_sq.const_mul M).mono' hmeas (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + |r|) ^ k * ‖holoFourier f (r : ℂ)‖ * (1 + |r|) ^ 2
      = (1 + |r|) ^ (k + 2) * ‖holoFourier f (r : ℂ)‖ := by rw [pow_add]; ring
    _ ≤ M := hM r

end HoloFourier

/-! ### Even Smooth Compactly-Supported Non-Negative Paley–Wiener Test Functions -/

section PaleyWienerTestFunction

/-- Helper: autoconvolution of a smooth even bump function supported in `[-C/2, C/2]` yields a
smooth, even, non-negative function `g₁` supported in `[-C, C]` with `0 < g₁ 0`, `0 < (h₁ 0).re`,
and real non-negative `holoFourier` on `ℝ`. -/
private theorem exists_bump_autoconvolution {C : ℝ} (hC : 0 < C) :
    ∃ g₁ : ℝ → ℝ,
      ContDiff ℝ ∞ g₁ ∧
      (∀ x : ℝ, g₁ (-x) = g₁ x) ∧
      (∀ x : ℝ, 0 ≤ g₁ x) ∧
      0 < g₁ 0 ∧
      tsupport g₁ ⊆ Set.Icc (-C) C ∧
      (∀ r : ℝ, (holoFourier (fun x ↦ (g₁ x : ℂ)) (r : ℂ)).im = 0 ∧
        0 ≤ (holoFourier (fun x ↦ (g₁ x : ℂ)) (r : ℂ)).re) ∧
      0 < (holoFourier (fun x ↦ (g₁ x : ℂ)) 0).re := by
  let φ : ContDiffBump (0 : ℝ) := ⟨C / 4, C / 2, by positivity, by linarith⟩
  let g₁ : ℝ → ℝ := φ ⋆[ContinuousLinearMap.mul ℝ ℝ] φ
  have hφ_int : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hg₁_smooth : ContDiff ℝ ∞ g₁ :=
    φ.hasCompactSupport.contDiff_convolution_left _ φ.contDiff hφ_int.locallyIntegrable
  have hg₁_nonneg : ∀ x : ℝ, 0 ≤ g₁ x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (φ.nonneg' y) (φ.nonneg' (x - y))
  have hg₁_even : ∀ x : ℝ, g₁ (-x) = g₁ x := fun x ↦ by
    simp only [g₁, convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [φ.neg y, show -x - -y = -(x - y) by ring, φ.neg]
  have hg₁_supp : tsupport g₁ ⊆ Set.Icc (-C) C := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hnot; apply hx
    have hgt : C < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp only [g₁, convolution_def, ContinuousLinearMap.mul_apply']
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    by_cases hy : |y| < C / 2
    · have hmem : x - y ∉ Function.support φ := by
        rw [φ.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
        have := abs_sub_abs_le_abs_sub x y; dsimp only [φ]; linarith
      simp [Function.notMem_support.mp hmem]
    · have hmem : y ∉ Function.support φ := by
        rw [φ.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hy
      simp [Function.notMem_support.mp hmem]
  have hg₁_zero_pos : 0 < g₁ 0 := by
    have hpt : (fun y : ℝ ↦ φ y * φ (0 - y)) = fun y : ℝ ↦ φ y * φ y := by
      ext y; rw [zero_sub, φ.neg]
    simp only [g₁, convolution_def, ContinuousLinearMap.mul_apply', hpt]
    have hint_sq : Integrable (fun y : ℝ ↦ φ y * φ y) :=
      (φ.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ mul_self_nonneg (φ y)) hint_sq]
    exact (φ.continuous.mul φ.continuous).isOpen_support.measure_pos volume
      ⟨0, by simp [Function.mem_support,
        φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]⟩
  let φc : ℝ → ℂ := fun y ↦ (φ y : ℂ)
  let g₁c : ℝ → ℂ := fun y ↦ (g₁ y : ℂ)
  have hφc_int : Integrable φc := hφ_int.ofReal
  have hg₁c_eq_conv : g₁c = φc ⋆[ContinuousLinearMap.mul ℂ ℂ] φc := by
    ext x
    simp only [g₁c, g₁, φc, convolution_def, ContinuousLinearMap.mul_apply']
    exact (integral_ofReal (𝕜 := ℂ) (f := fun t ↦ φ t * φ (x - t))).symm.trans
      (integral_congr_ae (.of_forall fun t ↦ Complex.ofReal_mul _ _))
  have hh₁_real : ∀ r : ℝ, holoFourier g₁c (r : ℂ) =
      (((holoFourier φc (r : ℂ)).re ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [hg₁c_eq_conv, holoFourier_ofReal_convolution hφc_int hφc_int]
    have hre : holoFourier φc (r : ℂ) = ((holoFourier φc (r : ℂ)).re : ℂ) := by
      rw [holoFourier_ofReal_eq_fourier]
      exact TauCeti.fourier_eq_re_of_map_neg_eq_conj φc (fun y ↦ by simp [φc, φ.neg]) _
    conv_lhs => rw [hre]
    push_cast; ring
  have hh₁_zero_pos : 0 < (holoFourier g₁c 0).re := by
    have h0 := hh₁_real 0
    simp only [Complex.ofReal_zero] at h0
    rw [h0, Complex.ofReal_re]
    have hφ0 : holoFourier φc 0 = ((∫ y : ℝ, φ y : ℝ) : ℂ) := by
      rw [holoFourier_zero]; exact integral_ofReal
    rw [hφ0, Complex.ofReal_re]
    exact sq_pos_of_pos φ.integral_pos
  exact ⟨g₁, hg₁_smooth, hg₁_even, hg₁_nonneg, hg₁_zero_pos, hg₁_supp,
    fun r ↦ by rw [hh₁_real]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩,
    hh₁_zero_pos⟩

/-- **Existence of even smooth compactly-supported Paley–Wiener test functions**:
for every support radius `C > 0` and positivity radius `R > 0`, there exists a smooth, even,
non-negative real function `g : ℝ → ℝ` with `0 < g 0` and `tsupport g ⊆ [-C, C]` whose holomorphic
angular Fourier transform `h = holoFourier (fun x ↦ (g x : ℂ))` is entire, even, real-valued and
non-negative on `ℝ`, normalized by `h 0 = 1`, strictly positive on `[-R, R]` and on the entire
imaginary axis `iℝ`, satisfies `∫ r, (h r).re = 2 * π * g 0`, and decays faster than every
polynomial on every horizontal strip `|Im z| ≤ σ`. -/
theorem exists_even_paleyWiener_testFunction {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧
      (∀ x : ℝ, g (-x) = g x) ∧
      (∀ x : ℝ, 0 ≤ g x) ∧
      0 < g 0 ∧
      tsupport g ⊆ Set.Icc (-C) C ∧
      let h := holoFourier (fun x ↦ (g x : ℂ))
      Differentiable ℂ h ∧
      (∀ z : ℂ, h (-z) = h z) ∧
      h 0 = 1 ∧
      (∀ r : ℝ, (h (r : ℂ)).im = 0 ∧ 0 ≤ (h (r : ℂ)).re) ∧
      (∀ r ∈ Set.Icc (-R) R, 0 < (h (r : ℂ)).re) ∧
      (∀ t : ℝ, (h ((t : ℂ) * Complex.I)).im = 0 ∧ 0 < (h ((t : ℂ) * Complex.I)).re) ∧
      (∀ N : ℕ, ∀ σ : ℝ, 0 ≤ σ → ∃ M : ℝ, 0 ≤ M ∧
        ∀ z : ℂ, |z.im| ≤ σ → (1 + |z.re|) ^ N * ‖h z‖ ≤ M) ∧
      ∫ r : ℝ, (h (r : ℂ)).re = 2 * Real.pi * g 0 := by
  obtain ⟨g₁, hg₁_sm, hg₁_ev, hg₁_nn, hg₁_0, hg₁_supp, hh₁_re, hh₁_0pos⟩ :=
    exists_bump_autoconvolution hC
  have hg₁_csupp : HasCompactSupport g₁ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hg₁_supp)
  set c₀ : ℝ := (holoFourier (fun x ↦ (g₁ x : ℂ)) 0).re
  have hh₁_0eq : holoFourier (fun x ↦ (g₁ x : ℂ)) 0 = (c₀ : ℂ) :=
    Complex.ext rfl (by simpa using (hh₁_re 0).1)
  let g₂ : ℝ → ℝ := fun x ↦ c₀⁻¹ * g₁ x
  let g₂c : ℝ → ℂ := fun x ↦ (g₂ x : ℂ)
  have hg₂_int : Integrable g₂ :=
    (hg₁_sm.continuous.integrable_of_hasCompactSupport hg₁_csupp).const_mul c₀⁻¹
  have hg₂c_csupp : HasCompactSupport g₂c :=
    hg₁_csupp.mul_left.comp_left Complex.ofReal_zero
  have hh₂_eq : ∀ z : ℂ, holoFourier g₂c z =
      ((c₀⁻¹ : ℝ) : ℂ) * holoFourier (fun x ↦ (g₁ x : ℂ)) z := fun z ↦ by
    have hfun : g₂c = fun x ↦ ((c₀⁻¹ : ℝ) : ℂ) * (g₁ x : ℂ) := by
      ext x; simp [g₂c, g₂, Complex.ofReal_mul]
    rw [hfun, holoFourier_const_mul]
  have hh₂_zero : holoFourier g₂c 0 = 1 := by
    rw [hh₂_eq, hh₁_0eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hh₁_0pos.ne', Complex.ofReal_one]
  have hh₂_cont_re : Continuous fun r : ℝ ↦ (holoFourier g₂c (r : ℂ)).re :=
    Complex.continuous_re.comp
      ((differentiable_holoFourier hg₂_int.ofReal hg₂c_csupp).continuous.comp
        Complex.continuous_ofReal)
  have hnhds : ∀ᶠ (r : ℝ) in 𝓝 (0 : ℝ), (0 : ℝ) < (holoFourier g₂c (r : ℂ)).re :=
    hh₂_cont_re.continuousAt.eventually (Ioi_mem_nhds (by simp [hh₂_zero]))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hnhds
  set δ : ℝ := min 1 (ε / (2 * R))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδR_lt : δ * R < ε := by
    calc δ * R ≤ (ε / (2 * R)) * R := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp [hR.ne']
      _ < ε := half_lt_self hε_pos
  let g : ℝ → ℝ := fun x ↦ δ⁻¹ * g₂ (x / δ)
  have hg_smooth : ContDiff ℝ ∞ g :=
    contDiff_const.mul (contDiff_const.mul (hg₁_sm.comp (contDiff_id.div_const δ)))
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x ↦ by simp only [g, g₂, neg_div, hg₁_ev]
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hδ_pos.le) (mul_nonneg (inv_nonneg.mpr hh₁_0pos.le) (hg₁_nn (x / δ)))
  have hg_supp : tsupport g ⊆ Set.Icc (-C) C := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    have habs : |x / δ| ≤ C :=
      abs_le.mpr (hg₁_supp (subset_tsupport g₁ fun h0 ↦ hx (by simp [g, g₂, h0])))
    rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos] at habs
    exact abs_le.mp (habs.trans (mul_le_of_le_one_right hC.le (min_le_left _ _)))
  have hg_csupp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hg_supp)
  let gc : ℝ → ℂ := fun x ↦ (g x : ℂ)
  have hgc_sm : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg_smooth
  have hgc_cs : HasCompactSupport gc := hg_csupp.comp_left Complex.ofReal_zero
  have hgc_int : Integrable gc := hgc_sm.continuous.integrable_of_hasCompactSupport hgc_cs
  have hh_dil : ∀ z : ℂ, holoFourier gc z = holoFourier g₂c ((δ : ℂ) * z) := fun z ↦ by
    have hfun : gc = fun x ↦ ((δ⁻¹ : ℝ) : ℂ) * g₂c (x / δ) := by
      ext x; simp [gc, g, g₂c, Complex.ofReal_mul]
    rw [hfun, holoFourier_dilate g₂c hδ_pos]
  have hh_zero : holoFourier gc 0 = 1 := by rw [hh_dil, mul_zero, hh₂_zero]
  have hh_real : ∀ r : ℝ,
      (holoFourier gc (r : ℂ)).im = 0 ∧ 0 ≤ (holoFourier gc (r : ℂ)).re := fun r ↦ by
    rw [hh_dil, ← Complex.ofReal_mul, hh₂_eq]
    have hre := hh₁_re (δ * r)
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, hre.1]
    exact ⟨by ring, by nlinarith [inv_nonneg.mpr hh₁_0pos.le, hre.2]⟩
  have hh_pos_Icc : ∀ r ∈ Set.Icc (-R) R, 0 < (holoFourier gc (r : ℂ)).re := fun r hr ↦ by
    rw [hh_dil, ← Complex.ofReal_mul]
    apply hε
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ_pos]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hr) hδ_pos.le).trans_lt hδR_lt
  have hh_imag : ∀ t : ℝ,
      (holoFourier gc ((t : ℂ) * Complex.I)).im = 0 ∧
        0 < (holoFourier gc ((t : ℂ) * Complex.I)).re := fun t ↦ by
    have hval : holoFourier gc ((t : ℂ) * Complex.I) =
        ((∫ x : ℝ, g x * Real.exp (t * x) : ℝ) : ℂ) := by
      rw [holoFourier_def]
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
      simp only [gc]; push_cast
      have harg : -Complex.I * (x : ℂ) * ((t : ℂ) * Complex.I) = (t : ℂ) * (x : ℂ) := by
        calc -Complex.I * (x : ℂ) * ((t : ℂ) * Complex.I)
            = -(Complex.I ^ 2) * ((t : ℂ) * (x : ℂ)) := by ring
          _ = (t : ℂ) * (x : ℂ) := by rw [Complex.I_sq]; ring
      rw [harg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; rfl
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hg_int : Integrable g := hg_smooth.continuous.integrable_of_hasCompactSupport hg_csupp
    have hg_int_eq : ∫ x : ℝ, g x = 1 := by
      have h0 : ((∫ x : ℝ, g x : ℝ) : ℂ) = 1 :=
        (integral_ofReal (𝕜 := ℂ) (f := g)).symm.trans (by simpa [gc] using hh_zero)
      exact Complex.ofReal_injective h0
    have hint_exp : Integrable (fun x : ℝ ↦ g x * Real.exp (t * x)) :=
      (hg_smooth.continuous.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hg_csupp.mul_right
    have hlb : ∀ x : ℝ, Real.exp (-C * |t|) * g x ≤ g x * Real.exp (t * x) := fun x ↦ by
      by_cases hx : x ∈ tsupport g
      · have htx : -C * |t| ≤ t * x := by
          have habs : |t * x| ≤ C * |t| := by
            rw [abs_mul, mul_comm |t|]
            exact mul_le_mul_of_nonneg_right (abs_le.mpr (hg_supp hx)) (abs_nonneg t)
          linarith [neg_le_abs (t * x)]
        rw [mul_comm (Real.exp (-C * |t|))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htx) (hg_nonneg x)
      · have hgx : g x = 0 := Function.notMem_support.mp fun h ↦ hx (subset_tsupport g h)
        simp [hgx]
    have hmono := integral_mono (hg_int.const_mul (Real.exp (-C * |t|))) hint_exp hlb
    rw [integral_const_mul, hg_int_eq, mul_one] at hmono
    exact lt_of_lt_of_le (Real.exp_pos _) hmono
  have hh_int_re : ∫ r : ℝ, (holoFourier gc (r : ℂ)).re = 2 * Real.pi * g 0 := by
    have hF_int : Integrable (𝓕 gc) := by
      have h0 := integrable_pow_mul_norm_holoFourier_real hgc_sm hgc_cs 0
      simp only [pow_zero, one_mul, holoFourier_ofReal_eq_fourier] at h0
      have hcomp := (integrable_comp_mul_left_iff (fun ξ ↦ ‖𝓕 gc ξ‖)
        (inv_ne_zero Real.two_pi_pos.ne')).mp h0
      have hF_eq : 𝓕 gc = fun ξ : ℝ ↦ holoFourier gc ((2 * Real.pi * ξ : ℝ) : ℂ) := by
        ext ξ; rw [holoFourier_ofReal_eq_fourier, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
      have hF_cont : Continuous (𝓕 gc) := hF_eq ▸
        (differentiable_holoFourier hgc_int hgc_cs).continuous.comp
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      exact hcomp.mono' hF_cont.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
    have hinv := integral_holoFourier_real_eq hgc_sm.continuous hgc_int hF_int
    have hre_int : ((∫ r : ℝ, (holoFourier gc (r : ℂ)).re : ℝ) : ℂ) =
        ∫ r : ℝ, holoFourier gc (r : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm.trans
        (integral_congr_ae (.of_forall fun r ↦ Complex.ext (by simp) (by simp [(hh_real r).1])))
    rw [hinv] at hre_int
    have hcast : ((2 * Real.pi * g 0 : ℝ) : ℂ) = (2 * Real.pi : ℂ) * gc 0 := by
      simp [gc, Complex.ofReal_mul]
    exact Complex.ofReal_injective (hre_int.trans hcast.symm)
  exact ⟨g, hg_smooth, hg_even, hg_nonneg, by simp only [g, g₂, zero_div]; positivity, hg_supp,
    differentiable_holoFourier hgc_int hgc_cs,
    holoFourier_even (fun x ↦ by simp [hg_even]), hh_zero, hh_real, hh_pos_Icc, hh_imag,
    fun N σ hσ ↦ exists_strip_decay_holoFourier hgc_sm hgc_cs N hσ, hh_int_re⟩

/-- Specialization of `exists_even_paleyWiener_testFunction` to positivity on `[-1/2, 1/2]`
and `[-i/2, i/2]`. -/
theorem exists_even_paleyWiener_testFunction_half {C : ℝ} (hC : 0 < C) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧
      (∀ x : ℝ, g (-x) = g x) ∧
      (∀ x : ℝ, 0 ≤ g x) ∧
      0 < g 0 ∧
      tsupport g ⊆ Set.Icc (-C) C ∧
      let h := holoFourier (fun x ↦ (g x : ℂ))
      Differentiable ℂ h ∧
      (∀ z : ℂ, h (-z) = h z) ∧
      h 0 = 1 ∧
      (∀ r : ℝ, (h (r : ℂ)).im = 0 ∧ 0 ≤ (h (r : ℂ)).re) ∧
      (∀ r ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < (h (r : ℂ)).re) ∧
      (∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (h ((t : ℂ) * Complex.I)).im = 0 ∧ 0 < (h ((t : ℂ) * Complex.I)).re) ∧
      (∀ N : ℕ, ∀ σ : ℝ, 0 ≤ σ → ∃ M : ℝ, 0 ≤ M ∧
        ∀ z : ℂ, |z.im| ≤ σ → (1 + |z.re|) ^ N * ‖h z‖ ≤ M) := by
  obtain ⟨g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩ :=
    exists_even_paleyWiener_testFunction hC (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun t _ ↦ h11 t, h12⟩

/-- **Existence of an even non-negative unit-mass Paley–Wiener kernel** with finite polynomial
moments of all orders, ready for direct use in Müller's box-convolution estimates. -/
theorem exists_even_paleyWiener_unitMass_kernel {C : ℝ} (hC : 0 < C) :
    ∃ k : ℝ → ℝ,
      Continuous k ∧
      (∀ r : ℝ, k (-r) = k r) ∧
      (∀ r : ℝ, 0 ≤ k r) ∧
      Integrable k ∧
      ∫ r : ℝ, k r = 1 ∧
      (∀ N : ℕ, Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ N * |k u|)) := by
  obtain ⟨g, hg_sm, _, _, hg0, hg_supp, hh_diff, hh_ev, _, hh_re, _, _, _, hh_int⟩ :=
    exists_even_paleyWiener_testFunction hC one_pos
  have hgc_sm : ContDiff ℝ ∞ (fun x ↦ (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg_sm
  have hgc_cs : HasCompactSupport (fun x ↦ (g x : ℂ)) :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans hg_supp)).comp_left Complex.ofReal_zero
  set c : ℝ := 2 * Real.pi * g 0
  have hc_pos : 0 < c := by positivity
  let k : ℝ → ℝ := fun r ↦ c⁻¹ * (holoFourier (fun x ↦ (g x : ℂ)) (r : ℂ)).re
  have hk_cont : Continuous k :=
    continuous_const.mul
      (Complex.continuous_re.comp (hh_diff.continuous.comp Complex.continuous_ofReal))
  have hk_ev : ∀ r : ℝ, k (-r) = k r := fun r ↦ by
    dsimp only [k]; rw [Complex.ofReal_neg, hh_ev]
  have hk_nn : ∀ r : ℝ, 0 ≤ k r := fun r ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hh_re r).2
  have hk_int : Integrable k := by
    have h0 := integrable_pow_mul_norm_holoFourier_real hgc_sm hgc_cs 0
    simp only [pow_zero, one_mul] at h0
    refine (h0.const_mul c⁻¹).mono' hk_cont.aestronglyMeasurable (.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (hk_nn r)]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr hc_pos.le)
  have hk_mass : ∫ r : ℝ, k r = 1 := by
    dsimp only [k]; rw [integral_const_mul, hh_int, inv_mul_cancel₀ hc_pos.ne']
  have hk_mom : ∀ N : ℕ, Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ N * |k u|) := fun N ↦ by
    have hN := integrable_pow_mul_norm_holoFourier_real hgc_sm hgc_cs (N + 1)
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ |u| * (1 + |u|) ^ N * |k u|) volume :=
      ((continuous_abs.mul ((continuous_const.add continuous_abs).pow N)).mul
        hk_cont.abs).aestronglyMeasurable
    refine (hN.const_mul c⁻¹).mono' hmeas (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (hk_nn u)]
    have hle1 : |u| * (1 + |u|) ^ N ≤ (1 + |u|) ^ (N + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hle2 : (holoFourier (fun x ↦ (g x : ℂ)) (u : ℂ)).re ≤
        ‖holoFourier (fun x ↦ (g x : ℂ)) (u : ℂ)‖ := Complex.re_le_norm _
    calc |u| * (1 + |u|) ^ N * (c⁻¹ * (holoFourier (fun x ↦ (g x : ℂ)) (u : ℂ)).re)
        = c⁻¹ * ((|u| * (1 + |u|) ^ N) * (holoFourier (fun x ↦ (g x : ℂ)) (u : ℂ)).re) := by ring
      _ ≤ c⁻¹ * ((1 + |u|) ^ (N + 1) * ‖holoFourier (fun x ↦ (g x : ℂ)) (u : ℂ)‖) := by
          gcongr; exact (hh_re u).2
  exact ⟨k, hk_cont, hk_ev, hk_nn, hk_int, hk_mass, hk_mom⟩

end PaleyWienerTestFunction

/-! ### Müller's 1D Box-Convolution Lemma -/

section BoxConvolution1D

private theorem integrable_one_add_abs_pow_mul_abs {h : ℝ → ℝ} {k : ℕ} (hh : Integrable h)
    (hh_mom : Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ k * |h u|)) :
    Integrable (fun u : ℝ ↦ (1 + |u|) ^ k * |h u|) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 + |u|) ^ k * |h u|) volume :=
    ((continuous_const.add continuous_abs).pow k).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hh.aestronglyMeasurable)
  refine ((hh.abs.const_mul ((2 : ℝ) ^ k)).add hh_mom).mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  by_cases hu : |u| ≤ 1
  · have hpow : (1 + |u|) ^ k ≤ (2 : ℝ) ^ k := by gcongr; linarith
    have h1 : (1 + |u|) ^ k * |h u| ≤ (2 : ℝ) ^ k * |h u| :=
      mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    have h2 : 0 ≤ |u| * (1 + |u|) ^ k * |h u| := by positivity
    linarith
  · push Not at hu
    have h1 : (1 + |u|) ^ k * |h u| ≤ |u| * (1 + |u|) ^ k * |h u| := by
      have : 1 * ((1 + |u|) ^ k * |h u|) ≤ |u| * ((1 + |u|) ^ k * |h u|) :=
        mul_le_mul_of_nonneg_right hu.le (by positivity)
      linarith
    have h2 : 0 ≤ (2 : ℝ) ^ k * |h u| := by positivity
    linarith

private theorem intervalIntegrable_of_poly_bound {p : ℝ → ℂ} {A : ℝ} {k : ℕ}
    (hp_meas : AEStronglyMeasurable p volume) (hp_bound : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|) ^ k)
    (a b : ℝ) : IntervalIntegrable p volume a b := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (p 0)).trans (hp_bound 0)
  set M : ℝ := A * (1 + max |a| |b|) ^ k
  refine (intervalIntegrable_const (c := M)).mono_fun' hp_meas.restrict
    (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ?_)
  dsimp only
  have hr_le : |r| ≤ max |a| |b| := by
    have hmem : r ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hr
    rw [Set.mem_uIcc] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
        by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  dsimp only [M]
  exact (hp_bound r).trans (by gcongr)

private theorem norm_integral_Icc_sub_shift_le {p : ℝ → ℂ} {A : ℝ} {k : ℕ}
    (hp_meas : AEStronglyMeasurable p volume) (hp_bound : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|) ^ k)
    {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    ‖(∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t‖ ≤
      2 * A * |u| * (1 + x + |u|) ^ k := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (p 0)).trans (hp_bound 0)
  have hIcc_eq (f : ℝ → ℂ) : ∫ t in Set.Icc (-x) x, f t = ∫ t in (-x)..x, f t := by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hIcc_eq (fun t ↦ p (t - u)), hIcc_eq p, intervalIntegral.integral_comp_sub_right p u]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_poly_bound hp_meas hp_bound (-x - u) (-x))
    (intervalIntegrable_of_poly_bound hp_meas hp_bound (-x) (x - u))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_poly_bound hp_meas hp_bound (-x) (x - u))
    (intervalIntegrable_of_poly_bound hp_meas hp_bound (x - u) x)
  have hdiff : (∫ s in (-x - u)..(x - u), p s) - ∫ s in (-x)..x, p s =
      (∫ s in (-x - u)..(-x), p s) - ∫ s in (x - u)..x, p s := by
    rw [← hsplit1, ← hsplit2]; ring
  rw [hdiff]
  have hbnd_interval : ∀ {a b : ℝ}, (∀ s ∈ Set.uIcc a b, |s| ≤ x + |u|) →
      |b - a| = |u| → ‖∫ s in a..b, p s‖ ≤ A * (1 + x + |u|) ^ k * |u| := by
    intro a b hab hlen
    have hsub := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := A * (1 + x + |u|) ^ k) (f := p) fun s hs ↦ by
        have h1 : 1 + |s| ≤ 1 + x + |u| := by linarith [hab s (Set.uIoc_subset_uIcc hs)]
        exact (hp_bound s).trans (by gcongr)
    rwa [hlen] at hsub
  have hbnd_left := hbnd_interval (a := -x - u) (b := -x) (fun s hs ↦ by
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [le_abs_self u], by linarith [abs_nonneg u]⟩
    · exact abs_le.mpr ⟨by linarith [abs_nonneg u], by linarith [neg_abs_le u]⟩)
    (by rw [show -x - (-x - u) = u by ring])
  have hbnd_right := hbnd_interval (a := x - u) (b := x) (fun s hs ↦ by
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [le_abs_self u], by linarith [abs_nonneg u]⟩
    · exact abs_le.mpr ⟨by linarith [abs_nonneg u], by linarith [neg_abs_le u]⟩)
    (by rw [show x - (x - u) = u by ring])
  calc ‖(∫ s in (-x - u)..(-x), p s) - ∫ s in (x - u)..x, p s‖
      ≤ ‖∫ s in (-x - u)..(-x), p s‖ + ‖∫ s in (x - u)..x, p s‖ := norm_sub_le _ _
    _ ≤ A * (1 + x + |u|) ^ k * |u| + A * (1 + x + |u|) ^ k * |u| := add_le_add hbnd_left hbnd_right
    _ = 2 * A * |u| * (1 + x + |u|) ^ k := by ring

private theorem integral_Icc_convolution_sub_eq {h : ℝ → ℝ} {p : ℝ → ℂ} {A : ℝ} {k : ℕ}
    (hh : Integrable h) (hh_int : ∫ u : ℝ, h u = 1)
    (hh_mom : Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ k * |h u|))
    (hp_meas : AEStronglyMeasurable p volume) (hp_bound : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|) ^ k)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Set.Icc (-x) x, ∫ r : ℝ, (h (t - r) : ℂ) * p r) - ∫ t in Set.Icc (-x) x, p t =
      ∫ u : ℝ, (h u : ℂ) *
        ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (p 0)).trans (hp_bound 0)
  have hhk : Integrable (fun u : ℝ ↦ (1 + |u|) ^ k * |h u|) :=
    integrable_one_add_abs_pow_mul_abs hh hh_mom
  set μ_x : Measure ℝ := volume.restrict (Set.Icc (-x) x)
  have : IsFiniteMeasure μ_x := ⟨by simp [μ_x, Real.volume_Icc]⟩
  have hcov : ∀ t : ℝ, (∫ r : ℝ, (h (t - r) : ℂ) * p r) = ∫ u : ℝ, (h u : ℂ) * p (t - u) :=
    fun t ↦ by simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (μ := volume) (fun u : ℝ ↦ (h u : ℂ) * p (t - u)) t
  simp_rw [hcov]
  have hqmp : QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ q.1 - q.2) (μ_x.prod volume) volume :=
    (MeasureTheory.quasiMeasurePreserving_sub (μ := volume) (ν := volume)).mono_left
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous
  have hh_c : AEStronglyMeasurable (fun u : ℝ ↦ (h u : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (Function.uncurry fun t u : ℝ ↦ (h u : ℂ) * p (t - u))
      (μ_x.prod volume) :=
    (hh_c.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hp_meas.comp_quasiMeasurePreserving hqmp)
  have hdom : Integrable
      (fun q : ℝ × ℝ ↦ (A * (1 + x) ^ k) * ((1 + |q.2|) ^ k * |h q.2|)) (μ_x.prod volume) :=
    (integrable_const (A * (1 + x) ^ k)).mul_prod hhk
  have hF_int : Integrable (Function.uncurry fun t u : ℝ ↦ (h u : ℂ) * p (t - u))
      (μ_x.prod volume) := by
    refine hdom.mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with ⟨t, u⟩ hq
    have ht_abs : |t| ≤ x := abs_le.mpr hq
    have h1 : 1 + |t - u| ≤ (1 + x) * (1 + |u|) := by
      have := abs_sub t u; nlinarith [abs_nonneg u]
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |h u| * ‖p (t - u)‖
        ≤ |h u| * (A * (1 + |t - u|) ^ k) :=
          mul_le_mul_of_nonneg_left (hp_bound _) (abs_nonneg _)
      _ ≤ |h u| * (A * ((1 + x) * (1 + |u|)) ^ k) := by gcongr
      _ = (A * (1 + x) ^ k) * ((1 + |u|) ^ k * |h u|) := by rw [mul_pow]; ring
  have hswap := integral_integral_swap hF_int
  have hint_shift : Integrable (fun u : ℝ ↦ (h u : ℂ) * ∫ t in Set.Icc (-x) x, p (t - u)) := by
    simpa [integral_const_mul] using hF_int.integral_prod_right
  have hint_const : Integrable (fun u : ℝ ↦ (h u : ℂ) * ∫ t in Set.Icc (-x) x, p t) :=
    hh.ofReal.mul_const _
  have hsecond : ∫ t in Set.Icc (-x) x, p t =
      ∫ u : ℝ, (h u : ℂ) * ∫ t in Set.Icc (-x) x, p t := by
    have hh_c_int : ∫ u : ℝ, (h u : ℂ) = 1 :=
      (integral_ofReal (𝕜 := ℂ) (f := h)).trans (by rw [hh_int]; simp)
    rw [integral_mul_const, hh_c_int, one_mul]
  rw [hswap]
  simp_rw [integral_const_mul]
  conv_lhs => rw [hsecond]
  rw [← integral_sub hint_shift hint_const]
  exact integral_congr_ae (.of_forall fun u ↦ by ring)

/-- **Müller's 1D box-convolution lemma (general polynomial growth)**:
for an integrable real kernel `h` with `∫ h = 1` and finite moment
`∫ |u| * (1 + |u|) ^ k * |h u| < ∞`, and a measurable function `p : ℝ → ℂ` with polynomial bound
`‖p r‖ ≤ A * (1 + |r|) ^ k`, the difference between the box integral of `h * p` and the box
integral of `p` over `[-x, x]` (`x ≥ 0`) is bounded explicitly by
`2 * A * (1 + x) ^ k * ∫ u, |u| * (1 + |u|) ^ k * |h u|`. -/
theorem norm_integral_Icc_convolution_sub_le {h : ℝ → ℝ} {p : ℝ → ℂ} {A : ℝ} {k : ℕ}
    (hh : Integrable h) (hh_int : ∫ u : ℝ, h u = 1)
    (hh_mom : Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ k * |h u|))
    (hp_meas : AEStronglyMeasurable p volume) (hp_bound : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|) ^ k)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖(∫ t in Set.Icc (-x) x, ∫ r : ℝ, (h (t - r) : ℂ) * p r) - ∫ t in Set.Icc (-x) x, p t‖ ≤
      2 * A * (1 + x) ^ k * ∫ u : ℝ, |u| * (1 + |u|) ^ k * |h u| := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (p 0)).trans (hp_bound 0)
  rw [integral_Icc_convolution_sub_eq hh hh_int hh_mom hp_meas hp_bound hx]
  have hpt : ∀ u : ℝ,
      ‖(h u : ℂ) * ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t)‖ ≤
        (2 * A * (1 + x) ^ k) * (|u| * (1 + |u|) ^ k * |h u|) := fun u ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsub := norm_integral_Icc_sub_shift_le hp_meas hp_bound hx u
    have hprod : 1 + x + |u| ≤ (1 + x) * (1 + |u|) := by nlinarith [abs_nonneg u]
    calc |h u| * ‖(∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t‖
        ≤ |h u| * (2 * A * |u| * (1 + x + |u|) ^ k) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ ≤ |h u| * (2 * A * |u| * ((1 + x) * (1 + |u|)) ^ k) := by gcongr
      _ = (2 * A * (1 + x) ^ k) * (|u| * (1 + |u|) ^ k * |h u|) := by rw [mul_pow]; ring
  calc ‖∫ u : ℝ, (h u : ℂ) *
          ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t)‖
      ≤ ∫ u : ℝ, ‖(h u : ℂ) *
          ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (2 * A * (1 + x) ^ k) * (|u| * (1 + |u|) ^ k * |h u|) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hh_mom.const_mul _)
          (.of_forall hpt)
    _ = 2 * A * (1 + x) ^ k * ∫ u : ℝ, |u| * (1 + |u|) ^ k * |h u| := integral_const_mul _ _

/-- **Müller's 1D linear-growth box-convolution lemma (sharp unfactored form)**:
for a linearly bounded measurable weight `‖p r‖ ≤ A * (1 + |r|)` and an integrable kernel `h` with
`∫ h = 1` and finite first and second moments,
`‖∫_{-x}^x (h * p)(t) dt - ∫_{-x}^x p(t) dt‖ ≤ 2A(1+x) ∫ |u| |h(u)| + 2A ∫ u² |h(u)|`. -/
theorem norm_integral_Icc_convolution_sub_le_linear {h : ℝ → ℝ} {p : ℝ → ℂ} {A : ℝ}
    (hh : Integrable h) (hh_int : ∫ u : ℝ, h u = 1)
    (hh_mom1 : Integrable (fun u : ℝ ↦ |u| * |h u|))
    (hh_mom2 : Integrable (fun u : ℝ ↦ u ^ 2 * |h u|))
    (hp_meas : AEStronglyMeasurable p volume) (hp_bound : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|))
    {x : ℝ} (hx : 0 ≤ x) :
    ‖(∫ t in Set.Icc (-x) x, ∫ r : ℝ, (h (t - r) : ℂ) * p r) - ∫ t in Set.Icc (-x) x, p t‖ ≤
      2 * A * (1 + x) * (∫ u : ℝ, |u| * |h u|) + 2 * A * (∫ u : ℝ, u ^ 2 * |h u|) := by
  have hh_mom : Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ 1 * |h u|) := by
    have heq : (fun u : ℝ ↦ |u| * (1 + |u|) ^ 1 * |h u|) =
        (fun u : ℝ ↦ |u| * |h u| + u ^ 2 * |h u|) := by
      ext u; have hsq : |u| * |u| = u ^ 2 := by rw [← sq, sq_abs]
      calc |u| * (1 + |u|) ^ 1 * |h u| = |u| * |h u| + (|u| * |u|) * |h u| := by ring
        _ = |u| * |h u| + u ^ 2 * |h u| := by rw [hsq]
    rw [heq]; exact hh_mom1.add hh_mom2
  have hp1 : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|) ^ 1 := fun r ↦ by simpa using hp_bound r
  rw [integral_Icc_convolution_sub_eq hh hh_int hh_mom hp_meas hp1 hx]
  have hpt : ∀ u : ℝ,
      ‖(h u : ℂ) * ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t)‖ ≤
        (2 * A * (1 + x)) * (|u| * |h u|) + (2 * A) * (u ^ 2 * |h u|) := fun u ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsub := norm_integral_Icc_sub_shift_le hp_meas hp1 hx u
    rw [pow_one] at hsub
    have hsq : |u| * |u| = u ^ 2 := by rw [← sq, sq_abs]
    calc |h u| * ‖(∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t‖
        ≤ |h u| * (2 * A * |u| * (1 + x + |u|)) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ = (2 * A * (1 + x)) * (|u| * |h u|) + (2 * A) * (u ^ 2 * |h u|) := by
          linear_combination 2 * A * |h u| * hsq
  calc ‖∫ u : ℝ, (h u : ℂ) *
          ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t)‖
      ≤ ∫ u : ℝ, ‖(h u : ℂ) *
          ((∫ t in Set.Icc (-x) x, p (t - u)) - ∫ t in Set.Icc (-x) x, p t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, ((2 * A * (1 + x)) * (|u| * |h u|) + (2 * A) * (u ^ 2 * |h u|)) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((hh_mom1.const_mul _).add (hh_mom2.const_mul _)) (.of_forall hpt)
    _ = 2 * A * (1 + x) * (∫ u : ℝ, |u| * |h u|) + 2 * A * (∫ u : ℝ, u ^ 2 * |h u|) := by
        rw [integral_add (hh_mom1.const_mul _) (hh_mom2.const_mul _),
          integral_const_mul, integral_const_mul]

/-- **Symmetrized-kernel 1D box-convolution lemma**: when both `h` and `p` are even, the
symmetrized convolution `∫ r, ((h (r - t) + h (r + t)) / 2) * p r` equals `∫ r, h (t - r) * p r`,
so the exact Müller polynomial-growth error bound applies directly. -/
theorem norm_integral_Icc_symm_convolution_sub_le {h : ℝ → ℝ} {p : ℝ → ℂ} {A : ℝ} {k : ℕ}
    (hh : Integrable h) (hh_even : ∀ u : ℝ, h (-u) = h u) (hh_int : ∫ u : ℝ, h u = 1)
    (hh_mom : Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ k * |h u|))
    (hp_meas : AEStronglyMeasurable p volume) (hp_even : ∀ r : ℝ, p (-r) = p r)
    (hp_bound : ∀ r : ℝ, ‖p r‖ ≤ A * (1 + |r|) ^ k) {x : ℝ} (hx : 0 ≤ x) :
    ‖(∫ t in Set.Icc (-x) x, ∫ r : ℝ, (((h (r - t) + h (r + t)) / 2 : ℝ) : ℂ) * p r) -
        ∫ t in Set.Icc (-x) x, p t‖ ≤
      2 * A * (1 + x) ^ k * ∫ u : ℝ, |u| * (1 + |u|) ^ k * |h u| := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (p 0)).trans (hp_bound 0)
  have hhk : Integrable (fun u : ℝ ↦ (1 + |u|) ^ k * |h u|) :=
    integrable_one_add_abs_pow_mul_abs hh hh_mom
  have hsymm : ∀ t : ℝ,
      (∫ r : ℝ, (((h (r - t) + h (r + t)) / 2 : ℝ) : ℂ) * p r) =
        ∫ r : ℝ, (h (t - r) : ℂ) * p r := fun t ↦ by
    have hint_u : Integrable (fun u : ℝ ↦ (h u : ℂ) * p (t - u)) := by
      have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (h u : ℂ) * p (t - u)) volume :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable).mul
          (hp_meas.comp_quasiMeasurePreserving
            (MeasureTheory.quasiMeasurePreserving_sub_left volume t))
      refine (hhk.const_mul (A * (1 + |t|) ^ k)).mono' hmeas (.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htri : 1 + |t - u| ≤ (1 + |t|) * (1 + |u|) := by
        have := abs_sub t u; nlinarith [abs_nonneg t, abs_nonneg u]
      calc |h u| * ‖p (t - u)‖ ≤ |h u| * (A * (1 + |t - u|) ^ k) :=
            mul_le_mul_of_nonneg_left (hp_bound _) (abs_nonneg _)
        _ ≤ |h u| * (A * ((1 + |t|) * (1 + |u|)) ^ k) := by gcongr
        _ = A * (1 + |t|) ^ k * ((1 + |u|) ^ k * |h u|) := by rw [mul_pow]; ring
    have hint1 : Integrable (fun r : ℝ ↦ (h (t - r) : ℂ) * p r) := by
      have hmp := (Measure.measurePreserving_sub_left volume t).integrable_comp_emb
        (MeasurableEquiv.subLeft t).measurableEmbedding (g := fun u : ℝ ↦ (h u : ℂ) * p (t - u))
      simpa [Function.comp_def, sub_sub_cancel] using hmp.mpr hint_u
    have heq1 : (fun r : ℝ ↦ (h (r - t) : ℂ) * p r) = fun r : ℝ ↦ (h (t - r) : ℂ) * p r := by
      ext r; rw [show r - t = -(t - r) by ring, hh_even]
    have heq2 : (∫ r : ℝ, (h (r + t) : ℂ) * p r) = ∫ r : ℝ, (h (t - r) : ℂ) * p r := by
      rw [← integral_neg_eq_self]
      exact integral_congr_ae (.of_forall fun r ↦ by
        dsimp only; rw [show -r + t = t - r by ring, hp_even])
    have hint2 : Integrable (fun r : ℝ ↦ (h (r + t) : ℂ) * p r) :=
      hint1.comp_neg.congr (.of_forall fun r ↦ by simp [show t - -r = r + t by ring, hp_even])
    have hsplit : (fun r : ℝ ↦ (((h (r - t) + h (r + t)) / 2 : ℝ) : ℂ) * p r) =
        fun r : ℝ ↦ ((h (r - t) : ℂ) * p r + (h (r + t) : ℂ) * p r) / 2 := by
      ext r; push_cast; ring
    rw [hsplit, integral_div, integral_add (heq1 ▸ hint1) hint2, heq1, heq2]; ring
  simp_rw [hsymm]
  exact norm_integral_Icc_convolution_sub_le hh hh_int hh_mom hp_meas hp_bound hx

end BoxConvolution1D

/-! ### Multidimensional Product Box-Convolution & Box-Tail Estimates -/

section BoxConvolutionMultidim

private theorem restrict_volume_pi_box {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun i ↦ Set.Icc (-x i) (x i)) =
      Measure.pi fun i ↦ (volume : Measure ℝ).restrict (Set.Icc (-x i) (x i)) := by
  rw [volume_pi]
  exact Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ))
    (fun i ↦ Set.Icc (-x i) (x i))

private theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) (M : ι → ℝ) (hM : ∀ i ∈ s, 0 ≤ M i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M i) (hb : ∀ i ∈ s, ‖b i‖ ≤ M i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤
      ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, M j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert u t hu ih =>
    have hMt : ∀ i ∈ t, 0 ≤ M i := fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)
    have hat : ∀ i ∈ t, ‖a i‖ ≤ M i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hbt : ∀ i ∈ t, ‖b i‖ ≤ M i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hprod_a : ‖∏ j ∈ t, a j‖ ≤ ∏ j ∈ t, M j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) hat
    rw [Finset.prod_insert hu, Finset.prod_insert hu, Finset.sum_insert hu,
      Finset.erase_insert hu]
    have hdecomp : a u * ∏ j ∈ t, a j - b u * ∏ j ∈ t, b j =
        (a u - b u) * ∏ j ∈ t, a j + b u * (∏ j ∈ t, a j - ∏ j ∈ t, b j) := by ring
    rw [hdecomp]
    have h1 : ‖(a u - b u) * ∏ j ∈ t, a j‖ ≤ ‖a u - b u‖ * ∏ j ∈ t, M j := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hprod_a (norm_nonneg _)
    have h2 : ‖b u * (∏ j ∈ t, a j - ∏ j ∈ t, b j)‖ ≤
        M u * ∑ i ∈ t, ‖a i - b i‖ * ∏ j ∈ t.erase i, M j := by
      rw [norm_mul]
      exact mul_le_mul (hb u (Finset.mem_insert_self u t)) (ih hMt hat hbt)
        (norm_nonneg _) (hM u (Finset.mem_insert_self u t))
    have hsum_eq : M u * ∑ i ∈ t, ‖a i - b i‖ * ∏ j ∈ t.erase i, M j =
        ∑ i ∈ t, ‖a i - b i‖ * ∏ j ∈ (insert u t).erase i, M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : u ≠ i := fun h ↦ hu (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hu])]
      ring
    calc ‖(a u - b u) * ∏ j ∈ t, a j + b u * (∏ j ∈ t, a j - ∏ j ∈ t, b j)‖
        ≤ ‖(a u - b u) * ∏ j ∈ t, a j‖ + ‖b u * (∏ j ∈ t, a j - ∏ j ∈ t, b j)‖ :=
          norm_add_le _ _
      _ ≤ ‖a u - b u‖ * ∏ j ∈ t, M j +
            M u * ∑ i ∈ t, ‖a i - b i‖ * ∏ j ∈ t.erase i, M j := add_le_add h1 h2
      _ = ‖a u - b u‖ * ∏ j ∈ t, M j +
            ∑ i ∈ t, ‖a i - b i‖ * ∏ j ∈ (insert u t).erase i, M j := by rw [hsum_eq]

private theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u t hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ t, a i ≤ 1 := Finset.prod_le_one₀ ht0 ht1
    have hprod_nn : 0 ≤ ∏ i ∈ t, a i := Finset.prod_nonneg ht0
    have hu0 : 0 ≤ a u := h0 u (Finset.mem_insert_self u t)
    have hu1 : a u ≤ 1 := h1 u (Finset.mem_insert_self u t)
    have hstep : 1 - a u * ∏ i ∈ t, a i ≤ (1 - a u) + (1 - ∏ i ∈ t, a i) := by nlinarith
    linarith [ih ht0 ht1]

/-- **Multidimensional product box-convolution lemma**:
for a finite family of integrable kernels `h i : ℝ → ℝ` with `∫ h i = 1` and finite moments
`μ i = ∫ |u| * (1 + |u|) ^ k i * |h i u|`, and measurable product weights `p i : ℝ → ℂ` with
polynomial bounds `‖p i r‖ ≤ A i * (1 + |r|) ^ k i` (in particular `k i = 1` for real places and
`k i = 2` for complex places), on the box `K = ∏ i, [-x i, x i]` (`0 ≤ x i`), the difference
between the box integral of `(∏ h i) * (∏ p i)` and the box integral of `∏ p i` is bounded by
`(∏ j, 2 * A j * (1 + μ j)) * ∑ u, (1 + x u)⁻¹ * ∏ j, (1 + x j) ^ (k j + 1)`. -/
theorem norm_integral_pi_box_convolution_sub_le {ι : Type*} [Fintype ι]
    {h : ι → ℝ → ℝ} {p : ι → ℝ → ℂ} {A : ι → ℝ} {k : ι → ℕ}
    (hh : ∀ i, Integrable (h i)) (hh_int : ∀ i, ∫ u : ℝ, h i u = 1)
    (hh_mom : ∀ i, Integrable (fun u : ℝ ↦ |u| * (1 + |u|) ^ k i * |h i u|))
    (hp_meas : ∀ i, AEStronglyMeasurable (p i) volume)
    (hp_bound : ∀ i r, ‖p i r‖ ≤ A i * (1 + |r|) ^ k i)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ‖(∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)),
          ∫ r : ι → ℝ, (∏ i, (h i (t i - r i) : ℂ)) * (∏ i, p i (r i))) -
        ∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)), ∏ i, p i (t i)‖ ≤
      (∏ j : ι, 2 * A j * (1 + ∫ u : ℝ, |u| * (1 + |u|) ^ k j * |h j u|)) *
        ∑ u : ι, (1 + x u)⁻¹ * ∏ j : ι, (1 + x j) ^ (k j + 1) := by
  classical
  have hA : ∀ i, 0 ≤ A i := fun i ↦ by simpa using (norm_nonneg (p i 0)).trans (hp_bound i 0)
  set μ : ι → ℝ := fun i ↦ ∫ u : ℝ, |u| * (1 + |u|) ^ k i * |h i u|
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ integral_nonneg fun _ ↦ by positivity
  set I : ι → ℂ := fun i ↦ ∫ t in Set.Icc (-x i) (x i), ∫ r : ℝ, (h i (t - r) : ℂ) * p i r
  set J : ι → ℂ := fun i ↦ ∫ t in Set.Icc (-x i) (x i), p i t
  set M : ι → ℝ := fun i ↦ 2 * A i * (1 + μ i) * (1 + x i) ^ (k i + 1)
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ by
    have := hA i; have := hμ_nn i; have := hx i; positivity
  have hprod_conv :
      (∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)),
          ∫ r : ι → ℝ, (∏ i, (h i (t i - r i) : ℂ)) * (∏ i, p i (r i))) = ∏ i, I i := by
    have hinner : ∀ t : ι → ℝ,
        (∫ r : ι → ℝ, (∏ i, (h i (t i - r i) : ℂ)) * (∏ i, p i (r i))) =
          ∏ i, ∫ r : ℝ, (h i (t i - r) : ℂ) * p i r := fun t ↦ by
      simp_rw [← Finset.prod_mul_distrib]
      exact integral_fintype_prod_volume_eq_prod (fun i r ↦ (h i (t i - r) : ℂ) * p i r)
    simp_rw [hinner]
    rw [restrict_volume_pi_box x]
    exact integral_fintype_prod_eq_prod
      (μ := fun i ↦ (volume : Measure ℝ).restrict (Set.Icc (-x i) (x i)))
      (fun i t ↦ ∫ r : ℝ, (h i (t - r) : ℂ) * p i r)
  have hprod_plain :
      (∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)), ∏ i, p i (t i)) = ∏ i, J i := by
    rw [restrict_volume_pi_box x]
    exact integral_fintype_prod_eq_prod
      (μ := fun i ↦ (volume : Measure ℝ).restrict (Set.Icc (-x i) (x i))) p
  rw [hprod_conv, hprod_plain]
  have hJ_le : ∀ i, ‖J i‖ ≤ 2 * A i * (1 + x i) ^ (k i + 1) := fun i ↦ by
    have hxi := hx i; have hAi := hA i
    have hIcc : J i = ∫ t in (-x i)..(x i), p i t := by
      rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hIcc]
    have hsub := intervalIntegral.norm_integral_le_of_norm_le_const (a := -x i) (b := x i)
      (C := A i * (1 + x i) ^ k i) (f := p i) fun s hs ↦ by
        have hmem := Set.uIoc_subset_uIcc hs
        rw [Set.uIcc_of_le (by linarith)] at hmem
        exact (hp_bound i s).trans (by gcongr; exact abs_le.mpr hmem)
    calc ‖∫ t in (-x i)..(x i), p i t‖
        ≤ A i * (1 + x i) ^ k i * |x i - -x i| := hsub
      _ = 2 * A i * x i * (1 + x i) ^ k i := by
          rw [show x i - -x i = 2 * x i by ring, abs_of_nonneg (by linarith)]; ring
      _ ≤ 2 * A i * (1 + x i) * (1 + x i) ^ k i := by gcongr; linarith
      _ = 2 * A i * (1 + x i) ^ (k i + 1) := by rw [pow_succ]; ring
  have hdiff_le : ∀ i, ‖I i - J i‖ ≤ 2 * A i * (1 + x i) ^ k i * μ i := fun i ↦
    norm_integral_Icc_convolution_sub_le (hh i) (hh_int i) (hh_mom i) (hp_meas i) (hp_bound i)
      (hx i)
  have hJb : ∀ i, ‖J i‖ ≤ M i := fun i ↦ by
    have hAi := hA i; have hμi := hμ_nn i; have hxi := hx i
    calc ‖J i‖ ≤ 2 * A i * (1 + x i) ^ (k i + 1) := hJ_le i
      _ = 2 * A i * 1 * (1 + x i) ^ (k i + 1) := by ring
      _ ≤ 2 * A i * (1 + μ i) * (1 + x i) ^ (k i + 1) := by gcongr; linarith
  have hIb : ∀ i, ‖I i‖ ≤ M i := fun i ↦ by
    have hAi := hA i; have hμi := hμ_nn i; have hxi := hx i
    have htri : ‖I i‖ ≤ ‖J i‖ + ‖I i - J i‖ := by
      simpa [add_sub_cancel] using norm_add_le (J i) (I i - J i)
    have h1 : (1 + x i) ^ k i ≤ (1 + x i) ^ (k i + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + x i) (k i)]
    calc ‖I i‖ ≤ ‖J i‖ + ‖I i - J i‖ := htri
      _ ≤ 2 * A i * (1 + x i) ^ (k i + 1) + 2 * A i * (1 + x i) ^ k i * μ i :=
          add_le_add (hJ_le i) (hdiff_le i)
      _ ≤ 2 * A i * (1 + x i) ^ (k i + 1) + 2 * A i * (1 + x i) ^ (k i + 1) * μ i := by gcongr
      _ = M i := by dsimp only [M]; ring
  refine (norm_prod_sub_prod_le Finset.univ I J M (fun i _ ↦ hM_nn i)
    (fun i _ ↦ hIb i) (fun i _ ↦ hJb i)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hxu_pos : 0 < 1 + x u := by linarith [hx u]
  have hterm : 2 * A u * (1 + x u) ^ k u * μ u ≤ 2 * A u * (1 + μ u) * (1 + x u) ^ k u := by
    have hAu := hA u; have hμu := hμ_nn u
    nlinarith [pow_nonneg hxu_pos.le (k u)]
  have hprod_M : ∏ j ∈ Finset.univ.erase u, M j =
      (∏ j ∈ Finset.univ.erase u, 2 * A j * (1 + μ j)) *
        (∏ j ∈ Finset.univ.erase u, (1 + x j) ^ (k j + 1)) := Finset.prod_mul_distrib
  have hprod_C : 2 * A u * (1 + μ u) * ∏ j ∈ Finset.univ.erase u, 2 * A j * (1 + μ j) =
      ∏ j : ι, 2 * A j * (1 + μ j) :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ 2 * A j * (1 + μ j)) (Finset.mem_univ u)
  have hprod_X : (1 + x u) ^ (k u + 1) * ∏ j ∈ Finset.univ.erase u, (1 + x j) ^ (k j + 1) =
      ∏ j : ι, (1 + x j) ^ (k j + 1) :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ (1 + x j) ^ (k j + 1)) (Finset.mem_univ u)
  have hinv_X : (1 + x u) ^ k u * ∏ j ∈ Finset.univ.erase u, (1 + x j) ^ (k j + 1) =
      (1 + x u)⁻¹ * ∏ j : ι, (1 + x j) ^ (k j + 1) := by
    rw [← hprod_X, pow_succ]; field_simp [hxu_pos.ne']
  calc ‖I u - J u‖ * ∏ j ∈ Finset.univ.erase u, M j
      ≤ (2 * A u * (1 + x u) ^ k u * μ u) * ∏ j ∈ Finset.univ.erase u, M j :=
        mul_le_mul_of_nonneg_right (hdiff_le u) (Finset.prod_nonneg fun j _ ↦ hM_nn j)
    _ ≤ (2 * A u * (1 + μ u) * (1 + x u) ^ k u) * ∏ j ∈ Finset.univ.erase u, M j :=
        mul_le_mul_of_nonneg_right hterm (Finset.prod_nonneg fun j _ ↦ hM_nn j)
    _ = (2 * A u * (1 + μ u) * ∏ j ∈ Finset.univ.erase u, 2 * A j * (1 + μ j)) *
          ((1 + x u) ^ k u * ∏ j ∈ Finset.univ.erase u, (1 + x j) ^ (k j + 1)) := by
        rw [hprod_M]; ring
    _ = (∏ j : ι, 2 * A j * (1 + μ j)) *
          ((1 + x u)⁻¹ * ∏ j : ι, (1 + x j) ^ (k j + 1)) := by rw [hprod_C, hinv_X]

/-- **Multidimensional probability-kernel box-tail bound (inside the box)**:
for non-negative unit-mass kernels `h i` on `ℝ` and any shift `s : ι → ℝ`, the mass of
`∏ i, h i (s i + t i)` lost outside the box `K = ∏ i, [-x i, x i]` is bounded by the sum of the
1D complementary tails `∑ u, ∫_{t ∉ [-x u, x u]} h u (s u + t) dt`. -/
theorem one_sub_integral_pi_box_le_sum_compl {ι : Type*} [Fintype ι]
    {h : ι → ℝ → ℝ} (hh_nn : ∀ i y, 0 ≤ h i y) (hh : ∀ i, Integrable (h i))
    (hh_int : ∀ i, ∫ y : ℝ, h i y = 1) (x s : ι → ℝ) :
    1 - ∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)), ∏ i, h i (s i + t i) ≤
      ∑ u : ι, ∫ t in (Set.Icc (-x u) (x u))ᶜ, h u (s u + t) := by
  have hfactor :
      (∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)), ∏ i, h i (s i + t i)) =
        ∏ i, ∫ t in Set.Icc (-x i) (x i), h i (s i + t) := by
    rw [restrict_volume_pi_box x]
    exact integral_fintype_prod_eq_prod
      (μ := fun i ↦ (volume : Measure ℝ).restrict (Set.Icc (-x i) (x i)))
      (fun i t ↦ h i (s i + t))
  rw [hfactor]
  set a : ι → ℝ := fun i ↦ ∫ t in Set.Icc (-x i) (x i), h i (s i + t)
  have hcompl : ∀ i, 1 - a i = ∫ t in (Set.Icc (-x i) (x i))ᶜ, h i (s i + t) := fun i ↦ by
    have hsplit := integral_add_compl (measurableSet_Icc (a := -x i) (b := x i))
      ((hh i).comp_add_left (s i))
    have htot : ∫ t : ℝ, h i (s i + t) = 1 :=
      (integral_add_left_eq_self (h i) (s i)).trans (hh_int i)
    rw [htot] at hsplit
    dsimp only [a]; linarith
  have ha0 : ∀ i ∈ Finset.univ, 0 ≤ a i := fun i _ ↦ integral_nonneg fun t ↦ hh_nn i (s i + t)
  have ha1 : ∀ i ∈ Finset.univ, a i ≤ 1 := fun i _ ↦ by
    have h0 : 0 ≤ ∫ t in (Set.Icc (-x i) (x i))ᶜ, h i (s i + t) :=
      integral_nonneg fun t ↦ hh_nn i (s i + t)
    linarith [hcompl i]
  calc 1 - ∏ i, a i ≤ ∑ i ∈ Finset.univ, (1 - a i) :=
        one_sub_prod_le_sum_one_sub Finset.univ a ha0 ha1
    _ = ∑ u : ι, ∫ t in (Set.Icc (-x u) (x u))ᶜ, h u (s u + t) :=
        Finset.sum_congr rfl fun u _ ↦ hcompl u

/-- **Multidimensional probability-kernel box-tail bound (outside the box)**:
for non-negative unit-mass kernels `h i`, a box `K = ∏ i, [-x i, x i]`, and a shift
`s : ι → ℝ`, for every coordinate `u` the box integral of `∏ i, h i (s i + t i)` is bounded by
the 1D exterior tail `∫_{|y| ≥ |s u| - x u} h u y dy`. -/
theorem integral_pi_box_le_tail_of_notMem {ι : Type*} [Fintype ι]
    {h : ι → ℝ → ℝ} (hh_nn : ∀ i y, 0 ≤ h i y) (hh : ∀ i, Integrable (h i))
    (hh_int : ∀ i, ∫ y : ℝ, h i y = 1) (x s : ι → ℝ) (u : ι) :
    ∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)), ∏ i, h i (s i + t i) ≤
      ∫ y in {y : ℝ | |s u| - x u ≤ |y|}, h u y := by
  classical
  have hfactor :
      (∫ t in Set.univ.pi (fun i ↦ Set.Icc (-x i) (x i)), ∏ i, h i (s i + t i)) =
        ∏ i, ∫ t in Set.Icc (-x i) (x i), h i (s i + t) := by
    rw [restrict_volume_pi_box x]
    exact integral_fintype_prod_eq_prod
      (μ := fun i ↦ (volume : Measure ℝ).restrict (Set.Icc (-x i) (x i)))
      (fun i t ↦ h i (s i + t))
  rw [hfactor]
  set a : ι → ℝ := fun i ↦ ∫ t in Set.Icc (-x i) (x i), h i (s i + t)
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ integral_nonneg fun t ↦ hh_nn i (s i + t)
  have ha1 : ∀ i, a i ≤ 1 := fun i ↦ by
    have hsplit := integral_add_compl (measurableSet_Icc (a := -x i) (b := x i))
      ((hh i).comp_add_left (s i))
    have htot : ∫ t : ℝ, h i (s i + t) = 1 :=
      (integral_add_left_eq_self (h i) (s i)).trans (hh_int i)
    rw [htot] at hsplit
    have h0 : 0 ≤ ∫ t in (Set.Icc (-x i) (x i))ᶜ, h i (s i + t) :=
      integral_nonneg fun t ↦ hh_nn i (s i + t)
    dsimp only [a]; linarith
  have hprod_le : ∏ i : ι, a i ≤ a u := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ u)]
    exact mul_le_of_le_one_right (ha0 u)
      (Finset.prod_le_one₀ (fun j _ ↦ ha0 j) (fun j _ ↦ ha1 j))
  refine hprod_le.trans ?_
  have hchange : a u = ∫ y in Set.Icc (s u - x u) (s u + x u), h u y := by
    dsimp only [a]
    have h1 := integral_add_left_eq_self (μ := volume)
      (Set.indicator (Set.Icc (s u - x u) (s u + x u)) (h u)) (s u)
    rw [integral_indicator measurableSet_Icc] at h1
    rw [← h1, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc (-x u) (x u)
    · have hst : s u + t ∈ Set.Icc (s u - x u) (s u + x u) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [ht, hst]
    · have hst : s u + t ∉ Set.Icc (s u - x u) (s u + x u) := fun h ↦
        ht ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [ht, hst]
  rw [hchange]
  have hsub : Set.Icc (s u - x u) (s u + x u) ⊆ {y : ℝ | |s u| - x u ≤ |y|} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq]
    have hdiff : |y - s u| ≤ x u := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have htri := abs_sub_abs_le_abs_sub (s u) y; rw [abs_sub_comm] at htri; linarith
  exact setIntegral_mono_set (hh u).integrableOn (.of_forall fun y ↦ hh_nn u y)
    hsub.eventuallySubset

end BoxConvolutionMultidim

/-! ### Domain-Authentic Nontrivial Witnesses -/

section Witnesses

/-- Concrete witness at support radius `C = 1` and positivity radius `R = 1/2` exhibiting an
explicit smooth even non-negative Paley–Wiener test function. -/
theorem exists_even_paleyWiener_testFunction_unit :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x : ℝ, g (-x) = g x) ∧ (∀ x : ℝ, 0 ≤ g x) ∧ 0 < g 0 ∧
      tsupport g ⊆ Set.Icc (-1 : ℝ) 1 ∧ holoFourier (fun x ↦ (g x : ℂ)) 0 = 1 ∧
      (∀ r ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        0 < (holoFourier (fun x ↦ (g x : ℂ)) (r : ℂ)).re) := by
  obtain ⟨g, h1, h2, h3, h4, h5, _, _, h8, _, h10, _, _, _⟩ :=
    exists_even_paleyWiener_testFunction (C := 1) (R := 1 / 2) one_pos (by norm_num)
  exact ⟨g, h1, h2, h3, h4, h5, h8, h10⟩

/-- Concrete witness combining the Paley–Wiener unit-mass kernel construction with Müller's 1D
linear-growth box-convolution bound applied to the non-constant linear weight
`p(r) = (1 + |r| : ℂ)`. -/
theorem witness_box_convolution_linear_paleyWiener :
    ∃ h : ℝ → ℝ,
      Integrable h ∧
      (∀ u : ℝ, 0 ≤ h u) ∧
      ∫ u : ℝ, h u = 1 ∧
      ∀ x : ℝ, 0 ≤ x →
        ‖(∫ t in Set.Icc (-x) x, ∫ r : ℝ, (h (t - r) : ℂ) * ((1 + |r| : ℝ) : ℂ)) -
            ∫ t in Set.Icc (-x) x, ((1 + |t| : ℝ) : ℂ)‖ ≤
          2 * (1 + x) * (∫ u : ℝ, |u| * |h u|) + 2 * (∫ u : ℝ, u ^ 2 * |h u|) := by
  obtain ⟨k, hk_cont, _, hk_nn, hk_int, hk_mass, hk_mom⟩ :=
    exists_even_paleyWiener_unitMass_kernel (C := 1) one_pos
  have hk_mom1 : Integrable (fun u : ℝ ↦ |u| * |k u|) := by simpa using hk_mom 0
  have hk_mom2 : Integrable (fun u : ℝ ↦ u ^ 2 * |k u|) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ 2 * |k u|) volume :=
      ((continuous_id.pow 2).mul hk_cont.abs).aestronglyMeasurable
    refine (hk_mom 1).mono' hmeas (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), pow_one]
    calc u ^ 2 * |k u| = |u| * |u| * |k u| := by rw [← sq_abs u, sq]
      _ ≤ |u| * (1 + |u|) * |k u| := by gcongr; linarith
  have hp_meas : AEStronglyMeasurable (fun r : ℝ ↦ ((1 + |r| : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_abs)).aestronglyMeasurable
  have hp_bound : ∀ r : ℝ, ‖((1 + |r| : ℝ) : ℂ)‖ ≤ 1 * (1 + |r|) := fun r ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
  refine ⟨k, hk_int, hk_nn, hk_mass, fun x hx ↦ ?_⟩
  simpa using norm_integral_Icc_convolution_sub_le_linear hk_int hk_mass hk_mom1 hk_mom2
    hp_meas hp_bound hx

end Witnesses

end Fourier
