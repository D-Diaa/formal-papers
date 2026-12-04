/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.FourierMultiplier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Polyharmonic Heat Kernel on Euclidean Space

Develops the whole-space fundamental solution (polyharmonic heat kernel) $K_{m,t} \in
\mathcal{S}(E, \mathbb{R})$ of order $m \ge 1$ at time $t > 0$ on a finite-dimensional real inner
product space $E$, under standard Lean axioms. The kernel is constructed via inverse Fourier
transform of the rapidly decreasing symbol
$$
  \hat{\Phi}_{m,t}(\xi) = \exp\bigl(-t\bigl((2\pi)^2 \|\xi\|^2\bigr)^m\bigr),
$$
giving a smooth, even, real-valued Schwartz function of unit integral that satisfies the
parabolic equation $\partial_t K_{m,t} = -(-\Delta)^m K_{m,t}$, the Chapman--Kolmogorov semigroup
law $K_{m,t} \star K_{m,s} = K_{m,t+s}$, exact parabolic scaling in $L^1$ norms and moments,
vanishing integrals of positive-order spatial derivatives, and the sharp $L^1$ time-difference
logarithmic bound $\|K_{m,t_2} - K_{m,t_1}\|_{L^1} \le C_m \log(t_2 / t_1)$ for $0 < t_1 \le t_2$.

## Main definitions

* `PaperLib.PolyharmonicParabolic.polyharmonicHat`: the frequency-side symbol $\hat{\Phi}_{m,t}$
  as a complex-valued Schwartz function.
* `PaperLib.PolyharmonicParabolic.polyharmonicKernel`: the real-valued polyharmonic heat kernel
  $K_{m,t} = \mathrm{Re}(\mathcal{F}^{-1} \hat{\Phi}_{m,t}) \in \mathcal{S}(E, \mathbb{R})$.

## Main results

* `PaperLib.PolyharmonicParabolic.ofReal_polyharmonicKernel`,
  `PaperLib.PolyharmonicParabolic.polyharmonicKernel_neg`,
  `PaperLib.PolyharmonicParabolic.fourier_polyharmonicKernel`,
  `PaperLib.PolyharmonicParabolic.integral_polyharmonicKernel`: reality, parity, Fourier
  transform, and unit total mass of $K_{m,t}$.
* `PaperLib.PolyharmonicParabolic.polyharmonicKernel_scaling`,
  `PaperLib.PolyharmonicParabolic.integral_abs_polyharmonicKernel`,
  `PaperLib.PolyharmonicParabolic.integral_norm_iteratedFDeriv_polyharmonicKernel`,
  `PaperLib.PolyharmonicParabolic.integral_norm_mul_norm_iteratedFDeriv_polyharmonicKernel`,
  `PaperLib.PolyharmonicParabolic.integral_norm_mul_abs_polyharmonicKernel`: parabolic scaling and
  exact homogeneity of $L^1$ derivative and first-moment integrals.
* `PaperLib.PolyharmonicParabolic.integral_iteratedFDeriv_polyharmonicKernel_eq_zero`: vanishing of
  integrals of all positive-order Fréchet derivatives.
* `PaperLib.PolyharmonicParabolic.iteratedLaplacian_schwartz_eq_fourierMultiplier`,
  `PaperLib.PolyharmonicParabolic.hasDerivAt_polyharmonicKernel_time`,
  `PaperLib.PolyharmonicParabolic.integral_abs_iteratedLaplacian_polyharmonicKernel`,
  `PaperLib.PolyharmonicParabolic.polyharmonicKernel_convolution`,
  `PaperLib.PolyharmonicParabolic.integral_abs_polyharmonicKernel_sub_le`: Fourier multiplier
  formula for $\Delta^m$, parabolic time PDE, semigroup convolution property, and $L^1$
  logarithmic time-increment estimate.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory and
  Fourier Analysis*, Classics in Mathematics, Springer, Berlin, 2003, Chapter 7,
  ISBN 978-3-642-61497-2, DOI 10.1007/978-3-642-61497-2.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Real
open scoped ContDiff Convolution FourierTransform InnerProductSpace Laplacian LineDeriv
  RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Frequency-Side Symbol `polyharmonicHat` -/

section Symbol

section SymbolAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative bound for `ξ ↦ Real.exp (-P ξ)` whenever `P : E → ℝ` has temperate growth. -/
private lemma norm_iteratedFDeriv_exp_neg_le_aux {P : E → ℝ} (hP : P.HasTemperateGrowth)
    (n : ℕ) :
    ∀ m ≤ n, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ξ : E, ‖iteratedFDeriv ℝ m (fun y ↦ Real.exp (-P y)) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ k * Real.exp (-P ξ) := by
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    refine ⟨0, 1, zero_le_one, fun ξ ↦ ?_⟩
    simp [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with hm_lt | rfl
    · exact ih m (Nat.lt_succ_iff.mp hm_lt)
    -- Step `n + 1`: `D^(n+1)(exp (-P)) = D^n (-(exp (-P)) • DP)`.
    have hexp_cd : ContDiff ℝ ∞ (fun y ↦ Real.exp (-P y)) :=
      Real.contDiff_exp.comp hP.1.neg
    have hP_cd : ContDiff ℝ ∞ (fderiv ℝ P) :=
      hP.1.fderiv_right (m := ∞) (by simp)
    have hfderiv : fderiv ℝ (fun y ↦ Real.exp (-P y)) =
        fun y ↦ (-Real.exp (-P y)) • fderiv ℝ P y := by
      ext y v
      have h1 : HasFDerivAt (fun z ↦ -P z) (-(fderiv ℝ P y)) y :=
        (hP.1.differentiable (by simp) y).hasFDerivAt.neg
      rw [h1.exp.fderiv]
      simp [smul_eq_mul]
    have hex : ∀ i : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
        (i ≤ n → ∀ ξ : E, ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-P y)) ξ‖ ≤
          C * (1 + ‖ξ‖) ^ k * Real.exp (-P ξ)) := by
      intro i
      by_cases hi : i ≤ n
      · obtain ⟨k, C, hC, hbound⟩ := ih i hi
        exact ⟨k, C, hC, fun _ ↦ hbound⟩
      · exact ⟨0, 0, le_rfl, fun hi' ↦ False.elim (hi hi')⟩
    choose kE CE hCE_nonneg hE using hex
    obtain ⟨kP, CP, hCP_nonneg, hP_bound⟩ := hP.norm_iteratedFDeriv_le_uniform (n + 1)
    set kMax : ℕ := (Finset.range (n + 1)).sup kE
    refine ⟨kMax + kP, (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CE i) * CP,
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCE_nonneg i))
        hCP_nonneg, fun ξ ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfderiv]
    have hsmul := norm_iteratedFDeriv_smul_le hexp_cd.neg hP_cd ξ (n := n) (mod_cast le_top)
    refine hsmul.trans ?_
    have hsum :
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ -Real.exp (-P y)) ξ‖ *
            ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ P) ξ‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (CE i * (1 + ‖ξ‖) ^ kMax * Real.exp (-P ξ)) *
            (CP * (1 + ‖ξ‖) ^ kP) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hneg : ‖iteratedFDeriv ℝ i (fun y ↦ -Real.exp (-P y)) ξ‖ =
          ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-P y)) ξ‖ := by
        change ‖iteratedFDeriv ℝ i (-(fun y ↦ Real.exp (-P y))) ξ‖ = _
        rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
      have h1x : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      have hk : (1 + ‖ξ‖) ^ kE i ≤ (1 + ‖ξ‖) ^ kMax :=
        pow_le_pow_right₀ h1x (Finset.le_sup (f := kE) hi)
      have hEi : ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-P y)) ξ‖ ≤
          CE i * (1 + ‖ξ‖) ^ kMax * Real.exp (-P ξ) :=
        (hE i hi_le ξ).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (hCE_nonneg i)) (Real.exp_pos _).le)
      have hPi : ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ P) ξ‖ ≤ CP * (1 + ‖ξ‖) ^ kP := by
        rw [norm_iteratedFDeriv_fderiv]
        exact hP_bound (n - i + 1) (by omega) ξ
      have hCEi := hCE_nonneg i
      rw [hneg]
      gcongr
    refine hsum.trans_eq ?_
    simp_rw [Finset.sum_mul, pow_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Derivative bound for `ξ ↦ Real.exp (-P ξ)` when `P : E → ℝ` has temperate growth. -/
private lemma norm_iteratedFDeriv_exp_neg_le {P : E → ℝ} (hP : P.HasTemperateGrowth) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ξ : E, ‖iteratedFDeriv ℝ n (fun y ↦ Real.exp (-P y)) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ k * Real.exp (-P ξ) :=
  norm_iteratedFDeriv_exp_neg_le_aux hP n n le_rfl

end SymbolAux

/-- Real-valued frequency-side polyharmonic heat symbol `ξ ↦ exp (-t ((2π)^2 ‖ξ‖^2)^m)`. -/
private def polyharmonicHatReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) : 𝓢(E, ℝ) where
  toFun ξ := Real.exp (-t * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m)
  smooth' := by
    have hP : ContDiff ℝ ∞ (fun ξ : E ↦ -t * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m) :=
      contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).pow m)
    exact Real.contDiff_exp.comp hP
  decay' k n := by
    let P : E → ℝ := fun ξ ↦ t * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m
    have hP : P.HasTemperateGrowth := by
      dsimp [P]
      fun_prop
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := norm_iteratedFDeriv_exp_neg_le hP n
    set c : ℝ := t * (2 * Real.pi) ^ (2 * m)
    have hc : 0 < c := by positivity
    refine ⟨C₁ * Real.exp c * (((k + k₁).factorial : ℝ) / (c / 2) ^ (k + k₁) * Real.exp c),
      fun ξ ↦ ?_⟩
    have hpow_le : ‖ξ‖ ^ 2 - 1 ≤ (‖ξ‖ ^ 2) ^ m := by
      rcases le_total (‖ξ‖ ^ 2) 1 with hr | hr
      · linarith [pow_nonneg (sq_nonneg ‖ξ‖) m]
      · linarith [le_self_pow₀ hr (by omega : m ≠ 0)]
    have hP_eq : P ξ = c * (‖ξ‖ ^ 2) ^ m := by
      dsimp [P, c]
      rw [mul_pow, ← pow_mul]
      ring
    have hexp_le : Real.exp (-P ξ) ≤ Real.exp c * Real.exp (-c * ‖ξ‖ ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp, hP_eq]
      nlinarith
    have hfn : (fun y : E ↦ Real.exp (-t * ((2 * Real.pi) ^ 2 * ‖y‖ ^ 2) ^ m)) =
        fun y ↦ Real.exp (-P y) := by
      ext y
      simp [P]
    rw [hfn]
    calc
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ Real.exp (-P y)) ξ‖
          ≤ (1 + ‖ξ‖) ^ k * (C₁ * (1 + ‖ξ‖) ^ k₁ * Real.exp (-P ξ)) := by
            gcongr
            · linarith [norm_nonneg ξ]
            · exact h₁ ξ
      _ = C₁ * ((1 + ‖ξ‖) ^ (k + k₁) * Real.exp (-P ξ)) := by
            rw [pow_add]
            ring
      _ ≤ C₁ * ((1 + ‖ξ‖) ^ (k + k₁) * (Real.exp c * Real.exp (-c * ‖ξ‖ ^ 2))) := by
            gcongr
      _ = C₁ * Real.exp c * ((1 + ‖ξ‖) ^ (k + k₁) * Real.exp (-c * ‖ξ‖ ^ 2)) := by
            ring
      _ ≤ C₁ * Real.exp c * (((k + k₁).factorial : ℝ) / (c / 2) ^ (k + k₁) * Real.exp c) :=
            mul_le_mul_of_nonneg_left (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hc (k + k₁))
              (by positivity)

/-- The frequency-side symbol `ξ ↦ exp (-t ((2π)^2 ‖ξ‖^2)^m)` for `m ≥ 1` and `t > 0`, as a
complex-valued Schwartz function on `E`. -/
def polyharmonicHat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) : 𝓢(E, ℂ) :=
  (polyharmonicHatReal E hm ht).postcompCLM Complex.ofRealCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit real-exponential formula for `polyharmonicHat`. -/
theorem polyharmonicHat_apply_real {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    polyharmonicHat E hm ht ξ = (Real.exp (-t * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m) : ℂ) := by
  rfl

/-- Explicit complex-exponential formula for `polyharmonicHat`. -/
theorem polyharmonicHat_apply {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    polyharmonicHat E hm ht ξ =
      Complex.exp (-(t : ℂ) * ((2 * Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ)) ^ m) := by
  rw [polyharmonicHat_apply_real, Complex.ofReal_exp]
  push_cast
  rfl

/-- `polyharmonicHat` is an even function of the frequency variable `ξ`. -/
theorem polyharmonicHat_neg {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    polyharmonicHat E hm ht (-ξ) = polyharmonicHat E hm ht ξ := by
  simp [polyharmonicHat_apply_real]

/-- `polyharmonicHat` takes the value `1` at the zero frequency. -/
theorem polyharmonicHat_zero {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    polyharmonicHat E hm ht 0 = 1 := by
  have hm0 : m ≠ 0 := by omega
  simp [polyharmonicHat_apply_real, hm0]

/-- Multiplicative semigroup law for `polyharmonicHat` in the time parameter `t`. -/
theorem polyharmonicHat_mul {m : ℕ} (hm : 1 ≤ m) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (ξ : E) :
    polyharmonicHat E hm ht ξ * polyharmonicHat E hm hs ξ =
      polyharmonicHat E hm (add_pos ht hs) ξ := by
  simp only [polyharmonicHat_apply_real, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- The real part of `polyharmonicHat`. -/
theorem re_polyharmonicHat {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    (polyharmonicHat E hm ht ξ).re = Real.exp (-t * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m) := by
  rw [polyharmonicHat_apply_real, Complex.ofReal_re]

/-- The imaginary part of `polyharmonicHat` vanishes identically. -/
theorem im_polyharmonicHat {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    (polyharmonicHat E hm ht ξ).im = 0 := by
  rw [polyharmonicHat_apply_real, Complex.ofReal_im]

end Symbol

/-! ### 2. Polyharmonic Heat Kernel `polyharmonicKernel` -/

section KernelDef

/-- The whole-space polyharmonic heat kernel `K_{m,t} ∈ 𝓢(E, ℝ)` of order `m ≥ 1` at time
`t > 0`, defined as the real part of the inverse Fourier transform of `polyharmonicHat E hm ht`. -/
def polyharmonicKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) : 𝓢(E, ℝ) :=
  (𝓕⁻ (polyharmonicHat E hm ht)).postcompCLM Complex.reCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise evaluation of `polyharmonicKernel`. -/
theorem polyharmonicKernel_apply {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : E) :
    polyharmonicKernel E hm ht x = (𝓕⁻ (polyharmonicHat E hm ht) x).re := by
  rfl

/-- The inverse Fourier transform of `polyharmonicHat` is real-valued at every point. -/
theorem im_fourierInv_polyharmonicHat_eq_zero {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : E) :
    (𝓕⁻ (polyharmonicHat E hm ht) x).im = 0 := by
  have hcoe : (𝓕⁻ (polyharmonicHat E hm ht) : 𝓢(E, ℂ)) x =
      𝓕⁻ (polyharmonicHat E hm ht : E → ℂ) x :=
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm ht)) x
  rw [hcoe]
  have hconj : star (𝓕⁻ (polyharmonicHat E hm ht : E → ℂ) x) =
      𝓕⁻ (polyharmonicHat E hm ht : E → ℂ) x := by
    rw [Complex.star_def, Real.conj_fourierInv_apply]
    refine congrArg (fun f : E → ℂ ↦ 𝓕⁻ f x) (funext fun ξ ↦ ?_)
    rw [polyharmonicHat_neg hm ht ξ, polyharmonicHat_apply_real, Complex.conj_ofReal]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Embedding `polyharmonicKernel` into `ℂ` recovers `𝓕⁻ (polyharmonicHat E hm ht)`. -/
theorem ofReal_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : E) :
    ((polyharmonicKernel E hm ht x : ℝ) : ℂ) = 𝓕⁻ (polyharmonicHat E hm ht) x := by
  apply Complex.ext
  · simp [polyharmonicKernel_apply]
  · simp [im_fourierInv_polyharmonicHat_eq_zero hm ht x]

/-- The polyharmonic heat kernel is an even function of the spatial variable `x`. -/
theorem polyharmonicKernel_neg {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : E) :
    polyharmonicKernel E hm ht (-x) = polyharmonicKernel E hm ht x := by
  apply Complex.ofReal_injective
  rw [ofReal_polyharmonicKernel, ofReal_polyharmonicKernel,
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm ht)) (-x),
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm ht)) x,
    Real.fourierInv_eq', Real.fourierInv_eq', ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [inner_neg_left, inner_neg_right, polyharmonicHat_neg hm ht ξ]

/-- The Fourier transform of `polyharmonicKernel` is `polyharmonicHat`. -/
theorem fourier_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E ↦ (polyharmonicKernel E hm ht x : ℂ)) ξ = polyharmonicHat E hm ht ξ := by
  have hfun : (fun x : E ↦ (polyharmonicKernel E hm ht x : ℂ)) =
      ⇑(𝓕⁻ (polyharmonicHat E hm ht) : 𝓢(E, ℂ)) :=
    funext (ofReal_polyharmonicKernel hm ht)
  rw [hfun, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- The polyharmonic heat kernel has total spatial integral `1`. -/
theorem integral_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, polyharmonicKernel E hm ht x = 1 := by
  have hF := fourier_polyharmonicKernel (E := E) hm ht 0
  rw [Real.fourier_eq, polyharmonicHat_zero hm ht] at hF
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at hF
  have hint : ∫ x : E, ((polyharmonicKernel E hm ht x : ℝ) : ℂ) =
      ((∫ x : E, polyharmonicKernel E hm ht x : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hint] at hF
  exact Complex.ofReal_injective (by simpa using hF)

end KernelDef

/-! ### 3. Parabolic Scaling, $L^1$ Norms, Moments, and Derivative Integrals -/

section ScalingAndMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper: `(t ^ (1 / (2 * m))) ^ (2 * m) = t` for `1 ≤ m` and `0 < t`. -/
private lemma rpow_inv_two_mul_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    (t ^ (1 / (2 * m : ℝ))) ^ (2 * m) = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [show (1 / (2 * m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: scaling of the frequency-side symbol `polyharmonicHat`. -/
private lemma polyharmonicHat_eq_comp_smul {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (ξ : E) :
    polyharmonicHat E hm ht ξ =
      polyharmonicHat E hm zero_lt_one (t ^ (1 / (2 * m : ℝ)) • ξ) := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos ht _).le
  have hrpow : r ^ (2 * m) = t := rpow_inv_two_mul_pow hm ht
  rw [polyharmonicHat_apply_real, polyharmonicHat_apply_real, norm_smul,
    Real.norm_of_nonneg hr]
  simp_rw [mul_pow, ← pow_mul]
  rw [hrpow]
  congr 2
  ring

/-- Parabolic scaling law for `polyharmonicKernel`: for `t > 0` and `r = t ^ (1 / (2 * m))`,
`K_{m,t}(x) = r ^ (-dim E) * K_{m,1}(r⁻¹ • x)`. -/
theorem polyharmonicKernel_scaling {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : E) :
    polyharmonicKernel E hm ht x =
      (t ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) *
        polyharmonicKernel E hm zero_lt_one ((t ^ (1 / (2 * m : ℝ)))⁻¹ • x) := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  apply Complex.ofReal_injective
  rw [ofReal_polyharmonicKernel, Complex.ofReal_mul, ofReal_polyharmonicKernel,
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm ht)) x,
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm zero_lt_one)) (r⁻¹ • x),
    Real.fourierInv_eq, Real.fourierInv_eq]
  have hintegrand :
      (fun ξ : E ↦ 𝐞 ⟪ξ, x⟫ • polyharmonicHat E hm ht ξ) =
      fun ξ : E ↦
        (fun η : E ↦ 𝐞 ⟪η, r⁻¹ • x⟫ • polyharmonicHat E hm zero_lt_one η) (r • ξ) := by
    funext ξ
    have hinner : ⟪ξ, x⟫ = ⟪r • ξ, r⁻¹ • x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne',
        one_mul]
    rw [hinner, polyharmonicHat_eq_comp_smul hm ht ξ]
  rw [hintegrand,
    Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun η : E ↦ 𝐞 ⟪η, r⁻¹ • x⟫ • polyharmonicHat E hm zero_lt_one η) r (hR := hr.le)]
  have hdim : ((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) =
      (((r ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hdim, Complex.real_smul]

/-- The `L¹` norm of `polyharmonicKernel E hm ht` is independent of `t > 0`. -/
theorem integral_abs_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, |polyharmonicKernel E hm ht x| =
      ∫ z : E, |polyharmonicKernel E hm zero_lt_one z| := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr_pow : 0 < r ^ (-(Module.finrank ℝ E : ℝ)) := Real.rpow_pos_of_pos hr _
  have hfun : (fun x : E ↦ |polyharmonicKernel E hm ht x|) =
      fun x : E ↦ r ^ (-(Module.finrank ℝ E : ℝ)) *
        |polyharmonicKernel E hm zero_lt_one (r⁻¹ • x)| := by
    funext x
    rw [polyharmonicKernel_scaling hm ht x, abs_mul, abs_of_pos hr_pow]
  rw [hfun, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun z : E ↦ |polyharmonicKernel E hm zero_lt_one z|) r⁻¹ (hR := (inv_pos.mpr hr).le),
    smul_eq_mul, inv_pow, inv_inv, Real.rpow_neg hr.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- The `L¹` norm of `polyharmonicKernel E hm ht` is at least `1`. -/
theorem one_le_integral_abs_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    1 ≤ ∫ x : E, |polyharmonicKernel E hm ht x| := by
  calc
    (1 : ℝ) = ∫ x : E, polyharmonicKernel E hm ht x := (integral_polyharmonicKernel hm ht).symm
    _ ≤ ∫ x : E, |polyharmonicKernel E hm ht x| :=
          integral_mono (polyharmonicKernel E hm ht).integrable
            (polyharmonicKernel E hm ht).integrable.abs (fun x ↦ le_abs_self _)

/-- Scaling law for the `L¹` norm of the `j`-th spatial Fréchet derivative of
`polyharmonicKernel`. -/
theorem integral_norm_iteratedFDeriv_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (j : ℕ) :
    ∫ x : E, ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm ht) x‖ =
      t ^ (-(j : ℝ) / (2 * m)) *
        ∫ z : E, ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖ := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  set c : ℝ := r ^ (-(Module.finrank ℝ E : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hK1_cd : ContDiff ℝ (j : ℕ) (fun z : E ↦ polyharmonicKernel E hm zero_lt_one z) :=
    ((polyharmonicKernel E hm zero_lt_one).smooth ⊤).of_le (mod_cast le_top)
  have hK1_comp_cd :
      ContDiff ℝ (j : ℕ) (fun z : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • z)) :=
    hK1_cd.comp (contDiff_const.smul contDiff_id)
  have hfun : (polyharmonicKernel E hm ht : E → ℝ) =
      c • fun z : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • z) := by
    funext x
    exact polyharmonicKernel_scaling hm ht x
  have hderiv (x : E) : ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm ht) x‖ =
      c * (r⁻¹) ^ j * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) (r⁻¹ • x)‖ := by
    rw [hfun, iteratedFDeriv_const_smul_apply hK1_comp_cd.contDiffAt,
      iteratedFDeriv_comp_const_smul r⁻¹ hK1_cd, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) j), mul_assoc]
  simp_rw [hderiv, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun z : E ↦ ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) r⁻¹
      (hR := (inv_pos.mpr hr).le),
    smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    c * (r⁻¹) ^ j * ((r⁻¹) ^ Module.finrank ℝ E)⁻¹
        = r ^ (-(Module.finrank ℝ E : ℝ)) * (r⁻¹) ^ j * r ^ Module.finrank ℝ E := by
          simp_rw [inv_pow]
          rw [inv_inv]
    _ = (r ^ (-(Module.finrank ℝ E : ℝ)) * r ^ Module.finrank ℝ E) * (r⁻¹) ^ j := by ring
    _ = (r⁻¹) ^ j := by
          rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),
            one_mul]
    _ = t ^ (-(j : ℝ) / (2 * m)) := by
          rw [inv_pow, ← Real.rpow_natCast r j, ← Real.rpow_neg hr.le,
            ← Real.rpow_mul ht.le]
          congr 1
          ring

/-- Scaling law for the `L¹` first-moment norm `∫ ‖x‖ * ‖D^j K_{m,t}(x)‖`. -/
theorem integral_norm_mul_norm_iteratedFDeriv_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (j : ℕ) :
    ∫ x : E, ‖x‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm ht) x‖ =
      t ^ (-((j : ℝ) - 1) / (2 * m)) *
        ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖ := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  set c : ℝ := r ^ (-(Module.finrank ℝ E : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hK1_cd : ContDiff ℝ (j : ℕ) (fun z : E ↦ polyharmonicKernel E hm zero_lt_one z) :=
    ((polyharmonicKernel E hm zero_lt_one).smooth ⊤).of_le (mod_cast le_top)
  have hK1_comp_cd :
      ContDiff ℝ (j : ℕ) (fun z : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • z)) :=
    hK1_cd.comp (contDiff_const.smul contDiff_id)
  have hfun : (polyharmonicKernel E hm ht : E → ℝ) =
      c • fun z : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • z) := by
    funext x
    exact polyharmonicKernel_scaling hm ht x
  have hderiv (x : E) : ‖x‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm ht) x‖ =
      (r * c * (r⁻¹) ^ j) *
        (‖r⁻¹ • x‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) (r⁻¹ • x)‖) := by
    have hnorm : ‖x‖ = r * ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ← mul_assoc,
        mul_inv_cancel₀ hr.ne', one_mul]
    rw [hfun, iteratedFDeriv_const_smul_apply hK1_comp_cd.contDiffAt,
      iteratedFDeriv_comp_const_smul r⁻¹ hK1_cd, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) j), hnorm]
    ring
  simp_rw [hderiv, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun z : E ↦ ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) r⁻¹
      (hR := (inv_pos.mpr hr).le),
    smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    r * c * (r⁻¹) ^ j * ((r⁻¹) ^ Module.finrank ℝ E)⁻¹
        = r * (r ^ (-(Module.finrank ℝ E : ℝ)) * r ^ Module.finrank ℝ E) * (r⁻¹) ^ j := by
          simp_rw [inv_pow]
          rw [inv_inv]
          ring
    _ = r * (r⁻¹) ^ j := by
          rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),
            mul_one]
    _ = r ^ (1 : ℝ) * r ^ (-(j : ℝ)) := by
          rw [Real.rpow_one, inv_pow, ← Real.rpow_natCast r j, ← Real.rpow_neg hr.le]
    _ = r ^ (1 + -(j : ℝ)) := (Real.rpow_add hr 1 (-(j : ℝ))).symm
    _ = t ^ (-((j : ℝ) - 1) / (2 * m)) := by
          rw [← Real.rpow_mul ht.le]
          congr 1
          ring

/-- Scaling law for the first moment `∫ ‖x‖ * |K_{m,t}(x)|`. -/
theorem integral_norm_mul_abs_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, ‖x‖ * |polyharmonicKernel E hm ht x| =
      t ^ (1 / (2 * m : ℝ)) * ∫ z : E, ‖z‖ * |polyharmonicKernel E hm zero_lt_one z| := by
  have h := integral_norm_mul_norm_iteratedFDeriv_polyharmonicKernel (E := E) hm ht 0
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, zero_sub, neg_neg] using h

/-- The integral of any directional derivative of a Schwartz function vanishes. -/
private lemma integral_lineDerivOp_schwartz_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : 𝓢(E, F)) (v : E) :
    ∫ x : E, ∂_{v} φ x = 0 := by
  let u : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hu_pos (n : ℕ) : 0 < u n := inv_pos.mpr (by positivity)
  have hu_le (n : ℕ) : u n ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let G : ℕ → E → F := fun n x ↦ (u n)⁻¹ • (φ (x + u n • v) - φ x)
  -- Each difference quotient integrates to `0` by translation invariance.
  have hG_int_zero (n : ℕ) : ∫ x : E, G n x = 0 := by
    have hshift : Integrable (fun x : E ↦ φ (x + u n • v)) :=
      (φ.integrable).comp_add_right (u n • v)
    simp only [G, integral_smul]
    rw [integral_sub hshift φ.integrable, integral_add_right_eq_self (⇑φ) (u n • v), sub_self,
      smul_zero]
  -- Pointwise convergence `G n x → ∂_v φ x`.
  have hG_tendsto (x : E) : Tendsto (fun n ↦ G n x) atTop (𝓝 (∂_{v} φ x)) := by
    have hline : HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) (∂_{v} φ x) 0 := by
      have hc : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hf : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) x) (x + (0 : ℝ) • v) := by
        simpa using φ.differentiableAt.hasFDerivAt
      simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        hf.comp_hasDerivAt 0 hc
    have hslope := hasDerivAt_iff_tendsto_slope.mp hline
    have hu_within : Tendsto u atTop (𝓝[{(0 : ℝ)}ᶜ] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (.of_forall fun n ↦ (hu_pos n).ne')
    refine (hslope.comp hu_within).congr fun n ↦ ?_
    simp [G, slope_def_module]
  -- Uniform integrable domination of `‖G n x‖` using `0 < u n ≤ 1`.
  set p : ℕ := (volume : Measure E).integrablePower
  set S : ℝ := (Finset.Iic (p, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  set C : ℝ := (1 + ‖v‖) ^ p * (2 ^ p * S) * ‖v‖
  let bound : E → ℝ := fun x ↦ C * (1 + ‖x‖) ^ (-(p : ℝ))
  have hbound_int : Integrable bound volume :=
    (Measure.integrable_pow_neg_integrablePower volume).const_mul C
  have hG_bound (n : ℕ) : ∀ᵐ x ∂volume, ‖G n x‖ ≤ bound x := by
    refine .of_forall fun x ↦ ?_
    have hmvt0 :
        ‖φ (x + u n • v) - φ (x + (0 : ℝ) • v)‖ ≤ bound x * (u n - 0) := by
      refine norm_image_sub_le_of_norm_deriv_le_segment
        (f := fun s : ℝ ↦ φ (x + s • v)) (a := 0) (b := u n) ?_ ?_ (u n)
        (Set.right_mem_Icc.mpr (hu_pos n).le)
      · intro s _
        have hc : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        exact ((φ.differentiableAt.hasFDerivAt).comp_hasDerivAt s hc).differentiableAt
          |>.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hs1 : s ≤ 1 := hs.2.le.trans (hu_le n)
        have hc : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        have hd : derivWithin (fun τ : ℝ ↦ φ (x + τ • v)) (Set.Icc 0 (u n)) s =
            fderiv ℝ (⇑φ) (x + s • v) v :=
          ((φ.differentiableAt.hasFDerivAt).comp_hasDerivAt s hc).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (hu_pos n) s (Set.Ico_subset_Icc_self hs))
        have hcomp : 1 + ‖x‖ ≤ (1 + ‖v‖) * (1 + ‖x + s • v‖) := by
          have htri : ‖x‖ ≤ ‖x + s • v‖ + ‖s • v‖ := by
            simpa [add_sub_cancel_right] using norm_sub_le (x + s • v) (s • v)
          have hsv : ‖s • v‖ ≤ ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0]
            exact mul_le_of_le_one_left (norm_nonneg v) hs1
          nlinarith [norm_nonneg (x + s • v), norm_nonneg v]
        have hdecay := φ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 1)) le_rfl le_rfl
          (x + s • v)
        have hx_pos : 0 < 1 + ‖x‖ := by positivity
        have hf1 : ‖fderiv ℝ (⇑φ) (x + s • v)‖ = ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖ := by
          rw [norm_iteratedFDeriv_one]
        have hnorm_deriv : ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖ * (1 + ‖x‖) ^ p ≤
            (1 + ‖v‖) ^ p * (2 ^ p * S) := by
          calc
            ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖ * (1 + ‖x‖) ^ p
                ≤ ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖ *
                    ((1 + ‖v‖) * (1 + ‖x + s • v‖)) ^ p :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hcomp p) (norm_nonneg _)
            _ = (1 + ‖v‖) ^ p *
                  ((1 + ‖x + s • v‖) ^ p * ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖) := by
                  rw [mul_pow]; ring
            _ ≤ (1 + ‖v‖) ^ p * (2 ^ p * S) :=
                  mul_le_mul_of_nonneg_left hdecay (by positivity)
        have hbound_fderiv : ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖ ≤
            (1 + ‖v‖) ^ p * (2 ^ p * S) * (1 + ‖x‖) ^ (-(p : ℝ)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          exact hnorm_deriv
        rw [hd]
        calc
          ‖fderiv ℝ (⇑φ) (x + s • v) v‖
              ≤ ‖fderiv ℝ (⇑φ) (x + s • v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 1 (⇑φ) (x + s • v)‖ * ‖v‖ := by rw [hf1]
          _ ≤ ((1 + ‖v‖) ^ p * (2 ^ p * S) * (1 + ‖x‖) ^ (-(p : ℝ))) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hbound_fderiv (norm_nonneg v)
          _ = bound x := by dsimp [bound, C]; ring
    have hmvt' : ‖φ (x + u n • v) - φ x‖ ≤ bound x * u n := by
      simpa only [zero_smul, add_zero, sub_zero] using hmvt0
    calc
      ‖G n x‖ = (u n)⁻¹ * ‖φ (x + u n • v) - φ x‖ := by
            dsimp [G]
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hu_pos n)).le]
      _ ≤ (u n)⁻¹ * (bound x * u n) :=
            mul_le_mul_of_nonneg_left hmvt' (inv_pos.mpr (hu_pos n)).le
      _ = bound x := by field_simp [(hu_pos n).ne']
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) volume :=
    (((φ.continuous.comp (continuous_id.add continuous_const)).sub
      φ.continuous).const_smul _).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_bound
    (.of_forall hG_tendsto)
  have hzero : (fun _ : ℕ ↦ (0 : F)) = fun n ↦ ∫ x : E, G n x :=
    funext fun n ↦ (hG_int_zero n).symm
  rw [← hzero] at hlim
  exact (tendsto_const_nhds_iff.mp hlim).symm

/-- For any Schwartz function `ψ : 𝓢(E, F)` and `j ≥ 1`, the integral of `iteratedFDeriv ℝ j ψ`
over `E` vanishes. -/
private lemma integral_iteratedFDeriv_schwartz_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ψ : 𝓢(E, F)) {j : ℕ} (hj : 1 ≤ j) :
    ∫ x : E, iteratedFDeriv ℝ j (ψ : E → F) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hint : Integrable (fun x : E ↦ iteratedFDeriv ℝ (k + 1) (ψ : E → F) x) := by
    have hnorm := ψ.integrable_pow_mul_iteratedFDeriv volume 0 (k + 1)
    simp only [pow_zero, one_mul] at hnorm
    exact hnorm.mono
      ((ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
      (.of_forall fun x ↦ by simp)
  ext m
  rw [ContinuousMultilinearMap.integral_apply hint m, zero_apply]
  have hline : (fun x : E ↦ iteratedFDeriv ℝ (k + 1) (ψ : E → F) x m) =
      fun x : E ↦ ∂_{m 0} (∂^{Fin.tail m} ψ) x := by
    funext x
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
      LineDeriv.iteratedLineDerivOp_succ_left]
  rw [hline]
  exact integral_lineDerivOp_schwartz_eq_zero (∂^{Fin.tail m} ψ) (m 0)

/-- The integral of every positive-order spatial Fréchet derivative of `polyharmonicKernel`
vanishes. -/
theorem integral_iteratedFDeriv_polyharmonicKernel_eq_zero {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) :
    ∫ x : E, iteratedFDeriv ℝ j (polyharmonicKernel E hm ht) x = 0 :=
  integral_iteratedFDeriv_schwartz_eq_zero (polyharmonicKernel E hm ht) hj

end ScalingAndMoments

/-! ### 4. Time PDE, Semigroup Convolution, and $L^1$ Time-Difference Bound -/

section TimePDEAndSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasTemperateGrowth_norm_sq_complex_pow (m : ℕ) :
    (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m).HasTemperateGrowth := by
  have h1 : (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ)) = fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    push_cast
    rfl
  have h2 : (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ)).HasTemperateGrowth := by
    rw [h1]
    exact Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq E)
  exact h2.pow m

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper: `InnerProductSpace.iteratedLaplacian` on a Schwartz function agrees with iterating
`Laplacian.laplacian` on Schwartz space. -/
private lemma iteratedLaplacian_schwartz_coe {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) (ψ : 𝓢(E, F)) :
    InnerProductSpace.iteratedLaplacian m (ψ : E → F) = ⇑((Laplacian.laplacian)^[m] ψ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [InnerProductSpace.iteratedLaplacian_succ, ih, Function.iterate_succ_apply']
    funext x
    exact (SchwartzMap.laplacian_apply ((Laplacian.laplacian)^[m] ψ) x).symm

/-- On Schwartz functions `ψ : 𝓢(E, ℂ)`, the `m`-fold iterated Laplacian equals the Fourier
multiplier with symbol `ξ ↦ (-(2π)^2 ‖ξ‖^2)^m`. -/
theorem iteratedLaplacian_schwartz_eq_fourierMultiplier (m : ℕ) (ψ : 𝓢(E, ℂ)) (x : E) :
    InnerProductSpace.iteratedLaplacian m (ψ : E → ℂ) x =
      (-(2 * Real.pi) ^ 2) ^ m •
        SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m) ψ x := by
  rw [iteratedLaplacian_schwartz_coe]
  suffices h : ((Laplacian.laplacian)^[m] ψ) =
      (-(2 * Real.pi) ^ 2) ^ m •
        SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m) ψ by
    rw [h]
    rfl
  have hn1 : (fun ξ : E ↦ RCLike.ofReal (K := ℂ) (‖ξ‖ ^ 2)).HasTemperateGrowth := by
    have h1 : (fun ξ : E ↦ RCLike.ofReal (K := ℂ) (‖ξ‖ ^ 2)) =
        fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) := by
      funext ξ
      simp
    rw [h1]
    simpa using hasTemperateGrowth_norm_sq_complex_pow (E := E) 1
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_smul]
    ext y
    simp [SchwartzMap.fourierMultiplierCLM_const]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change Δ (((-(2 * Real.pi) ^ 2) ^ m : ℝ) •
        SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m) ψ) = _
    rw [← SchwartzMap.laplacianCLM_eq ℝ, ContinuousLinearMap.map_smul,
      SchwartzMap.laplacianCLM_eq ℝ,
      SchwartzMap.laplacian_eq_fourierMultiplierCLM,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_norm_sq E),
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hn1
        (hasTemperateGrowth_norm_sq_complex_pow m)]
    have hsym : ((fun ξ : E ↦ RCLike.ofReal (K := ℂ) (‖ξ‖ ^ 2)) *
        fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m) =
        fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ (m + 1) := by
      ext ξ
      simp [pow_succ']
    rw [hsym, smul_smul]
    congr 1

/-- Helper: embedding `(-1)^m Δ^m K_{m,t}` into `ℂ` equals the Fourier multiplier representation
`((2π)^2)^m • 𝓕⁻ (ξ ↦ ‖ξ‖^{2m} \hat{Φ}_{m,t}(ξ))`. -/
private lemma ofReal_iteratedNegLaplacian_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : E) :
    (((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x : ℝ) :
        ℂ) =
      ((2 * Real.pi) ^ 2) ^ m •
        (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m)
          (polyharmonicHat E hm ht)) : 𝓢(E, ℂ)) x := by
  have hcomp :
      ((polyharmonicKernel E hm ht).postcompCLM Complex.ofRealCLM : 𝓢(E, ℂ)) =
        𝓕⁻ (polyharmonicHat E hm ht) := by
    ext y
    exact ofReal_polyharmonicKernel hm ht y
  have hpost (k : ℕ) (f : 𝓢(E, ℝ)) :
      ((Laplacian.laplacian)^[k] f).postcompCLM Complex.ofRealCLM =
        (Laplacian.laplacian)^[k] (f.postcompCLM Complex.ofRealCLM) := by
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← TauCeti.laplacian_postcompCLM, ihk]
  have hlhs :
      ((InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x : ℝ) : ℂ) =
        InnerProductSpace.iteratedLaplacian m
          ((𝓕⁻ (polyharmonicHat E hm ht) : 𝓢(E, ℂ)) : E → ℂ) x := by
    rw [iteratedLaplacian_schwartz_coe, iteratedLaplacian_schwartz_coe]
    have hpt := congrFun (congrArg (fun f : 𝓢(E, ℂ) ↦ (f : E → ℂ))
      (hpost m (polyharmonicKernel E hm ht))) x
    rw [← hcomp]
    simpa [SchwartzMap.postcompCLM_apply] using hpt
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, hlhs,
    iteratedLaplacian_schwartz_eq_fourierMultiplier m (𝓕⁻ (polyharmonicHat E hm ht))]
  simp only [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc]
  congr 1
  push_cast
  rw [← mul_pow]
  ring

/-- The polyharmonic heat kernel satisfies the parabolic PDE
`∂_t K_{m,t}(x) = -(-1)^m Δ^m K_{m,t}(x)` for `t > 0`. -/
theorem hasDerivAt_polyharmonicKernel_time {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ if hs : 0 < s then polyharmonicKernel E hm hs x else 0)
      (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x))
      t := by
  let A : E → ℝ := fun ξ ↦ ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m
  have hA_nonneg (ξ : E) : 0 ≤ A ξ := by positivity
  have hA_cont : Continuous A := (continuous_const.mul (continuous_norm.pow 2)).pow m
  let F : ℝ → E → ℂ := fun s ξ ↦ 𝐞 ⟪ξ, x⟫ • Complex.exp (-(s : ℂ) * (A ξ : ℂ))
  let F' : ℝ → E → ℂ := fun s ξ ↦
    𝐞 ⟪ξ, x⟫ • (-(A ξ : ℂ) * Complex.exp (-(s : ℂ) * (A ξ : ℂ)))
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    .of_forall fun s ↦ by
      have hcont : Continuous (F s) :=
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hA_cont)))
      exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    have hcoe : F t = fun ξ ↦ 𝐞 ⟪ξ, x⟫ • polyharmonicHat E hm ht ξ := by
      funext ξ
      simp only [F, polyharmonicHat_apply, A]
      push_cast
      rfl
    rw [hcoe]
    refine (polyharmonicHat E hm ht).integrable.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (polyharmonicHat E hm ht).continuous).aestronglyMeasurable
    · simp [Circle.norm_smul]
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hcont : Continuous (F' t) := by
      refine (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul ?_
      exact (Complex.continuous_ofReal.comp hA_cont).neg.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp hA_cont)))
    exact hcont.aestronglyMeasurable
  let bound : E → ℝ := fun ξ ↦
    (2 * Real.pi) ^ (2 * m) * (‖ξ‖ ^ (2 * m) * ‖polyharmonicHat E hm (half_pos ht) ξ‖)
  have hbound_int : Integrable bound volume :=
    ((polyharmonicHat E hm (half_pos ht)).integrable_pow_mul volume (2 * m)).const_mul _
  have h_bound : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t (t / 2), ‖F' s ξ‖ ≤ bound ξ := by
    refine .of_forall fun ξ s hs ↦ ?_
    have hdist : |s - t| < t / 2 := by simpa [Real.dist_eq] using hs
    have hs_gt : t / 2 < s := by linarith [(abs_sub_lt_iff.mp hdist).2]
    have hnorm_cexp : ‖Complex.exp (-(s : ℂ) * (A ξ : ℂ))‖ = Real.exp (-s * A ξ) := by
      rw [Complex.norm_exp]
      congr 1
      simp
    have hexp_le : Real.exp (-s * A ξ) ≤ Real.exp (-(t / 2) * A ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [hA_nonneg ξ])
    have hA_eq : A ξ = (2 * Real.pi) ^ (2 * m) * ‖ξ‖ ^ (2 * m) := by
      dsimp [A]
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have hhat : ‖polyharmonicHat E hm (half_pos ht) ξ‖ = Real.exp (-(t / 2) * A ξ) := by
      rw [polyharmonicHat_apply_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [F', bound]
    rw [Circle.norm_smul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (hA_nonneg ξ), hnorm_cexp, hhat]
    calc
      A ξ * Real.exp (-s * A ξ) ≤ A ξ * Real.exp (-(t / 2) * A ξ) :=
        mul_le_mul_of_nonneg_left hexp_le (hA_nonneg ξ)
      _ = (2 * Real.pi) ^ (2 * m) * (‖ξ‖ ^ (2 * m) * Real.exp (-(t / 2) * A ξ)) := by
        rw [hA_eq]
        ring
  have h_diff : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t (t / 2), HasDerivAt (F · ξ) (F' s ξ) s := by
    refine .of_forall fun ξ s _ ↦ ?_
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ) * (A ξ : ℂ)) (-(A ξ : ℂ)) s := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := s)).neg
      simpa using hid.mul_const (A ξ : ℂ)
    have h2 : HasDerivAt (fun τ : ℝ ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * Complex.exp (-(τ : ℂ) * (A ξ : ℂ)))
        ((𝐞 ⟪ξ, x⟫ : ℂ) * (-(A ξ : ℂ) * Complex.exp (-(s : ℂ) * (A ξ : ℂ)))) s := by
      simpa [mul_comm] using (h1.cexp).const_mul (𝐞 ⟪ξ, x⟫ : ℂ)
    simpa [F, F', Circle.smul_def] using h2
  have hG := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  -- Identify `∫ F' t` with `-(((-1)^m * Δ^m K_{m,t}(x) : ℝ) : ℂ)`.
  have hF'_eq : ∫ ξ : E, F' t ξ =
      -((((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x :
        ℝ) : ℂ)) := by
    rw [ofReal_iteratedNegLaplacian_polyharmonicKernel hm ht x,
      congrFun (SchwartzMap.fourierInv_coe _) x, Real.fourierInv_eq, Complex.real_smul,
      ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hg := hasTemperateGrowth_norm_sq_complex_pow (E := E) m
    simp_rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp only [F', smul_eq_mul, Circle.smul_def, A]
    rw [polyharmonicHat_apply]
    push_cast
    rw [mul_pow]
    ring
  have hG_re : HasDerivAt (fun s ↦ (∫ ξ : E, F s ξ).re)
      (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x))
      t := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG
    rw [hF'_eq, Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re] at hre
    exact hre
  refine hG_re.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
  have hdist : |s - t| < t / 2 := by simpa [Real.dist_eq] using hs
  have hs_pos : 0 < s := by linarith [(abs_sub_lt_iff.mp hdist).2]
  rw [dite_eq_left hs_pos, polyharmonicKernel_apply,
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm hs_pos)) x, Real.fourierInv_eq]
  congr 1
  refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).symm
  simp only [F, polyharmonicHat_apply, A]
  push_cast
  rfl

/-- Scaling of the `m`-fold iterated Laplacian of `polyharmonicKernel`. -/
private lemma iteratedLaplacian_polyharmonicKernel_scaling {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : E) :
    InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x =
      (t ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * t⁻¹ *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one)
          ((t ^ (1 / (2 * m : ℝ)))⁻¹ • x) := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  set c : ℝ := r ^ (-(Module.finrank ℝ E : ℝ))
  have hfun : (polyharmonicKernel E hm ht : E → ℝ) =
      c • fun y : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • y) := by
    funext y
    exact polyharmonicKernel_scaling hm ht y
  have hcd : ContDiffAt ℝ (2 * m : ℕ)
      (fun y : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • y)) x := by
    have hK1 := ((polyharmonicKernel E hm zero_lt_one).smooth ⊤).comp
      (contDiff_const.smul contDiff_id : ContDiff ℝ ∞ fun y : E ↦ r⁻¹ • y)
    exact (hK1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [hfun, (InnerProductSpace.iteratedLaplacian_smul_nhds c hcd).eq_of_nhds, Pi.smul_apply,
    InnerProductSpace.iteratedLaplacian_comp_smul_right m r⁻¹ (polyharmonicKernel E hm zero_lt_one)]
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, inv_pow, rpow_inv_two_mul_pow hm ht]
  ring

/-- Scaling law for the `L¹` norm of `(-1)^m Δ^m K_{m,t}`:
`∫ |(-1)^m Δ^m K_{m,t}| = t⁻¹ * ∫ |(-1)^m Δ^m K_{m,1}|`. -/
theorem integral_abs_iteratedLaplacian_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) :
    ∫ x : E, |(-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x| =
      t⁻¹ * ∫ z : E, |(-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z| := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  set c : ℝ := r ^ (-(Module.finrank ℝ E : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hfun (x : E) :
      |(-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x| =
      (c * t⁻¹) * |(-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) (r⁻¹ • x)| := by
    rw [iteratedLaplacian_polyharmonicKernel_scaling hm ht x]
    have hmul : (-1 : ℝ) ^ m * (c * t⁻¹ *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) (r⁻¹ • x)) =
        (c * t⁻¹) * ((-1 : ℝ) ^ m *
          InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one)
            (r⁻¹ • x)) := by
      ring
    rw [hmul, abs_mul, abs_of_pos (mul_pos hc (inv_pos.mpr ht))]
  simp_rw [hfun, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun z : E ↦ |(-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|) r⁻¹
      (hR := (inv_pos.mpr hr).le),
    smul_eq_mul, ← mul_assoc]
  congr 1
  dsimp only [c]
  rw [inv_pow, inv_inv, Real.rpow_neg hr.le, Real.rpow_natCast]
  field_simp [pow_ne_zero _ hr.ne']

/-- Semigroup (Chapman--Kolmogorov) convolution law for the polyharmonic heat kernel:
`(K_{m,t} ⋆ K_{m,s})(x) = K_{m,t+s}(x)`. -/
theorem polyharmonicKernel_convolution {m : ℕ} (hm : 1 ≤ m) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : E) :
    (⇑(polyharmonicKernel E hm ht) ⋆ ⇑(polyharmonicKernel E hm hs)) x =
      polyharmonicKernel E hm (add_pos ht hs) x := by
  let k₁ : E → ℂ := fun y ↦ (polyharmonicKernel E hm ht y : ℂ)
  let k₂ : E → ℂ := fun y ↦ (polyharmonicKernel E hm hs y : ℂ)
  have hk₁_int : Integrable k₁ volume := by
    have heq : k₁ = ⇑(𝓕⁻ (polyharmonicHat E hm ht) : 𝓢(E, ℂ)) :=
      funext (ofReal_polyharmonicKernel hm ht)
    rw [heq]
    exact (𝓕⁻ (polyharmonicHat E hm ht) : 𝓢(E, ℂ)).integrable
  have hk₂_int : Integrable k₂ volume := by
    have heq : k₂ = ⇑(𝓕⁻ (polyharmonicHat E hm hs) : 𝓢(E, ℂ)) :=
      funext (ofReal_polyharmonicKernel hm hs)
    rw [heq]
    exact (𝓕⁻ (polyharmonicHat E hm hs) : 𝓢(E, ℂ)).integrable
  have hk₂_cont : Continuous k₂ :=
    Complex.continuous_ofReal.comp (polyharmonicKernel E hm hs).continuous
  have hk₂_bdd : BddAbove (Set.range fun y : E ↦ ‖k₂ y‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 (polyharmonicKernel E hm hs), ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa [k₂, Complex.norm_real] using (polyharmonicKernel E hm hs).norm_le_seminorm ℝ y
  have hconv_cont : Continuous (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] k₂) :=
    hk₂_bdd.continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) hk₁_int hk₂_cont
  have hconv_int : Integrable (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] k₂) volume :=
    hk₁_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hk₂_int
  have hfourier : 𝓕 (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] k₂) =
      ⇑(polyharmonicHat E hm (add_pos ht hs)) := by
    funext ξ
    rw [Real.fourier_mul_convolution_eq hk₁_int hk₂_int ξ,
      fourier_polyharmonicKernel hm ht ξ, fourier_polyharmonicKernel hm hs ξ,
      polyharmonicHat_mul hm ht hs ξ]
  have hfourier_int : Integrable (𝓕 (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] k₂)) volume := by
    rw [hfourier]
    exact (polyharmonicHat E hm (add_pos ht hs)).integrable
  have hinv := congrFun (hconv_cont.fourierInv_fourier_eq hconv_int hfourier_int) x
  rw [hfourier] at hinv
  have hconv_real :
      (((⇑(polyharmonicKernel E hm ht) ⋆ ⇑(polyharmonicKernel E hm hs)) x : ℝ) : ℂ) =
        (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] k₂) x := by
    rw [convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    have hint : (fun y : E ↦ k₁ y * k₂ (x - y)) =
        fun y : E ↦
          RCLike.ofReal (K :=
            ℂ) (polyharmonicKernel E hm ht y * polyharmonicKernel E hm hs (x - y)) := by
      funext y
      simp [k₁, k₂]
    rw [hint, integral_ofReal (𝕜 := ℂ)]
    rfl
  apply Complex.ofReal_injective
  rw [hconv_real, ← hinv, ofReal_polyharmonicKernel,
    congrFun (SchwartzMap.fourierInv_coe (polyharmonicHat E hm (add_pos ht hs))) x]

/-- Sharp `L¹` time-difference logarithmic bound for the polyharmonic heat kernel: for
`0 < t₁ ≤ t₂`, `‖K_{m,t₂} - K_{m,t₁}‖_{L¹} ≤ C_m log(t₂ / t₁)`, where
`C_m = ∫ |(-1)^m Δ^m K_{m,1}|`. -/
theorem integral_abs_polyharmonicKernel_sub_le {m : ℕ} (hm : 1 ≤ m) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) :
    ∫ x : E, |polyharmonicKernel E hm (ht₁.trans_le ht₁₂) x - polyharmonicKernel E hm ht₁ x| ≤
      (∫ z : E, |(-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|) *
          Real.log (t₂ / t₁) := by
  rcases ht₁₂.eq_or_lt with rfl | ht_lt
  · simp only [div_self ht₁.ne', Real.log_one, mul_zero]
    have h0 : ∀ x : E,
        polyharmonicKernel E hm (ht₁.trans_le ht₁₂) x = polyharmonicKernel E hm ht₁ x :=
      fun _ ↦ rfl
    simp [h0]
  have ht₂ : 0 < t₂ := ht₁.trans ht_lt
  -- Base profile `g(z) = (-1)^m Δ^m K_{m,1}(z)` is continuous and integrable on `E`.
  let g : E → ℝ := fun z ↦
    (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z
  let S_g : 𝓢(E, ℂ) := ((2 * Real.pi) ^ 2) ^ m •
    (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) ^ m)
      (polyharmonicHat E hm zero_lt_one)) : 𝓢(E, ℂ))
  have hg_coe : g = fun z ↦ (S_g z).re := by
    funext z
    have hof := ofReal_iteratedNegLaplacian_polyharmonicKernel (E := E) hm zero_lt_one z
    have hre := congrArg Complex.re hof
    rw [Complex.ofReal_re] at hre
    simpa [g, S_g] using hre
  have hg_cont : Continuous g := by
    rw [hg_coe]
    exact Complex.continuous_re.comp S_g.continuous
  have hg_int : Integrable g volume := by
    rw [hg_coe]
    exact S_g.integrable.re
  -- Define time-evolution families for `s > 0`.
  let Φ : ℝ → E → ℝ := fun s x ↦ if hs : 0 < s then polyharmonicKernel E hm hs x else 0
  let Ψ : ℝ → E → ℝ := fun s x ↦
    if hs : 0 < s then
      -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hs) x)
    else 0
  have hΨ_cont : ContinuousOn (Function.uncurry fun s x ↦ |Ψ s x|)
      (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) := by
    let H : ℝ × E → ℝ := fun p ↦
      |(p.1 ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * p.1⁻¹ *
        g ((p.1 ^ (1 / (2 * m : ℝ)))⁻¹ • p.2)|
    have hH_cont : ContinuousOn H (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) := by
      refine ContinuousOn.abs ?_
      have hne : ∀ p ∈ Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E), p.1 ≠ 0 :=
        fun p hp ↦ (lt_of_lt_of_le ht₁ hp.1.1).ne'
      have hp1 : ContinuousOn (fun p : ℝ × E ↦ p.1) (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) :=
        continuous_fst.continuousOn
      have hr : ContinuousOn (fun p : ℝ × E ↦ p.1 ^ (1 / (2 * m : ℝ)))
          (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) :=
        hp1.rpow_const fun p hp ↦ Or.inl (hne p hp)
      have hrc : ContinuousOn (fun p : ℝ × E ↦
          (p.1 ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)))
          (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) :=
        hr.rpow_const fun p hp ↦
          Or.inl (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₁ hp.1.1) _).ne'
      have hrinv : ContinuousOn (fun p : ℝ × E ↦ (p.1 ^ (1 / (2 * m : ℝ)))⁻¹)
          (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) :=
        hr.inv₀ fun p hp ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₁ hp.1.1) _).ne'
      have hgin : ContinuousOn (fun p : ℝ × E ↦ g ((p.1 ^ (1 / (2 * m : ℝ)))⁻¹ • p.2))
          (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set E)) :=
        hg_cont.comp_continuousOn (hrinv.smul continuous_snd.continuousOn)
      exact (hrc.mul (hp1.inv₀ hne)).mul hgin
    refine hH_cont.congr fun p hp ↦ ?_
    have hs : 0 < p.1 := lt_of_lt_of_le ht₁ hp.1.1
    dsimp only [Function.uncurry, H, Ψ]
    rw [dite_eq_left hs, abs_neg, iteratedLaplacian_polyharmonicKernel_scaling hm hs p.2]
    congr 1
    dsimp [g]
    ring
  have hΨ_cont_s (x : E) : ContinuousOn (fun s : ℝ ↦ Ψ s x) (Set.Icc t₁ t₂) := by
    let h : ℝ → ℝ := fun s ↦
      -((s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * s⁻¹ *
        g ((s ^ (1 / (2 * m : ℝ)))⁻¹ • x))
    have hh : ContinuousOn h (Set.Icc t₁ t₂) := by
      have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Icc t₁ t₂) := continuousOn_id
      have hne : ∀ s ∈ Set.Icc t₁ t₂, s ≠ 0 := fun s hs ↦ (lt_of_lt_of_le ht₁ hs.1).ne'
      have hr : ContinuousOn (fun s : ℝ ↦ s ^ (1 / (2 * m : ℝ))) (Set.Icc t₁ t₂) :=
        hid.rpow_const fun s hs ↦ Or.inl (hne s hs)
      have hrc : ContinuousOn (fun s : ℝ ↦ (s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)))
          (Set.Icc t₁ t₂) :=
        hr.rpow_const fun s hs ↦ Or.inl (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₁ hs.1) _).ne'
      have hrinv : ContinuousOn (fun s : ℝ ↦ (s ^ (1 / (2 * m : ℝ)))⁻¹) (Set.Icc t₁ t₂) :=
        hr.inv₀ fun s hs ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₁ hs.1) _).ne'
      exact ((hrc.mul (hid.inv₀ hne)).mul
        (hg_cont.comp_continuousOn (hrinv.smul continuousOn_const))).neg
    refine hh.congr fun s hs ↦ ?_
    have hs0 : 0 < s := lt_of_lt_of_le ht₁ hs.1
    dsimp only [h, Ψ]
    rw [dite_eq_left hs0, iteratedLaplacian_polyharmonicKernel_scaling hm hs0 x]
    congr 1
    dsimp [g]
    ring
  -- Fundamental theorem of calculus for each `x : E`.
  have hpt (x : E) :
      |polyharmonicKernel E hm (ht₁.trans_le ht₁₂) x - polyharmonicKernel E hm ht₁ x| ≤
        ∫ s in t₁..t₂, |Ψ s x| := by
    have hftc : ∫ s in t₁..t₂, Ψ s x = Φ t₂ x - Φ t₁ x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Φ s x) ?_
        ((hΨ_cont_s x).intervalIntegrable_of_Icc ht₁₂)
      intro s hs
      have hs0 : 0 < s := by
        rw [Set.uIcc_of_le ht₁₂] at hs
        exact lt_of_lt_of_le ht₁ hs.1
      simpa [Ψ, hs0] using hasDerivAt_polyharmonicKernel_time (E := E) hm hs0 x
    have hdiff :
        polyharmonicKernel E hm (ht₁.trans_le ht₁₂) x - polyharmonicKernel E hm ht₁ x =
          ∫ s in t₁..t₂, Ψ s x := by
      rw [hftc]
      simp [Φ, ht₁, ht₂]
    rw [hdiff, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans_eq ?_
    simp [Real.norm_eq_abs]
  -- Product integrability on `(t₁, t₂] × E` for Tonelli/Fubini.
  have hprod_int :
      Integrable (Function.uncurry fun s x ↦ |Ψ s x|)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod volume) := by
    have hmeas :
        AEStronglyMeasurable (Function.uncurry fun s x ↦ |Ψ s x|)
          ((volume.restrict (Set.Ioc t₁ t₂)).prod volume) := by
      have hres :
          (volume.restrict (Set.Ioc t₁ t₂)).prod (volume : Measure E) =
            (volume.prod (volume : Measure E)).restrict (Set.Ioc t₁ t₂ ×ˢ Set.univ) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
        simp
      rw [hres]
      exact (hΨ_cont.mono
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 < s := ht₁.trans hs.1
      have hfun : (fun x : E ↦ |Ψ s x|) = fun x : E ↦
          ((s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * s⁻¹) *
            |g ((s ^ (1 / (2 * m : ℝ)))⁻¹ • x)| := by
        funext x
        dsimp [Ψ, g]
        rw [dite_eq_left hs0, abs_neg, iteratedLaplacian_polyharmonicKernel_scaling hm hs0 x]
        have hmul : (-1 : ℝ) ^ m * ((s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * s⁻¹ *
            InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one)
              ((s ^ (1 / (2 * m : ℝ)))⁻¹ • x)) =
            ((s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * s⁻¹) *
              ((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m
                (polyharmonicKernel E hm zero_lt_one) ((s ^ (1 / (2 * m : ℝ)))⁻¹ • x)) := by
          ring
        rw [hmul, abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hs0 _) _)
          (inv_pos.mpr hs0))]
      dsimp only [Function.uncurry]
      rw [hfun]
      have hrne : (s ^ (1 / (2 * m : ℝ)))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.rpow_pos_of_pos hs0 _).ne'
      exact (hg_int.abs.comp_smul hrne).const_mul _
    · have hinner_eq : ∀ s ∈ Set.Ioc t₁ t₂,
          ∫ x : E, ‖|Ψ s x|‖ = s⁻¹ * ∫ z : E, |g z| := fun s hs ↦ by
        have hs0 : 0 < s := ht₁.trans hs.1
        simp only [Real.norm_eq_abs, abs_abs]
        have heq : (fun x : E ↦ |Ψ s x|) = fun x : E ↦
            |(-1 : ℝ) ^ m *
              InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hs0) x| := by
          funext x
          simp [Ψ, hs0]
        rw [heq, integral_abs_iteratedLaplacian_polyharmonicKernel hm hs0]
      have hcont_int : ContinuousOn (fun s : ℝ ↦ s⁻¹ * ∫ z : E, |g z|) (Set.Icc t₁ t₂) :=
        ((continuousOn_id : ContinuousOn (fun s : ℝ ↦ s) (Set.Icc t₁ t₂)).inv₀
          fun s hs ↦ (lt_of_lt_of_le ht₁ hs.1).ne').mul continuousOn_const
      have hint_Ioc : IntegrableOn (fun s : ℝ ↦ s⁻¹ * ∫ z : E, |g z|) (Set.Ioc t₁ t₂) volume :=
        (hcont_int.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      exact hint_Ioc.congr_fun (fun s hs ↦ (hinner_eq s hs).symm) measurableSet_Ioc
  have hrhs_int : Integrable (fun x : E ↦ ∫ s in t₁..t₂, |Ψ s x|) volume := by
    have hswap := hprod_int.integral_norm_prod_right
    refine hswap.congr (.of_forall fun x ↦ ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_abs, ← intervalIntegral.integral_of_le ht₁₂]
  have hlhs_int :
      Integrable (fun x : E ↦
        |polyharmonicKernel E hm (ht₁.trans_le ht₁₂) x - polyharmonicKernel E hm ht₁ x|)
        volume :=
    ((polyharmonicKernel E hm (ht₁.trans_le ht₁₂)).integrable.sub
      (polyharmonicKernel E hm ht₁).integrable).abs
  calc
    ∫ x : E, |polyharmonicKernel E hm (ht₁.trans_le ht₁₂) x - polyharmonicKernel E hm ht₁ x|
        ≤ ∫ x : E, ∫ s in t₁..t₂, |Ψ s x| := integral_mono hlhs_int hrhs_int hpt
    _ = ∫ s in t₁..t₂, ∫ x : E, |Ψ s x| := by
          have hprod_uIoc :
              Integrable (Function.uncurry fun s x ↦ |Ψ s x|)
                ((volume.restrict (Set.uIoc t₁ t₂)).prod volume) := by
            simpa [Set.uIoc_of_le ht₁₂] using hprod_int
          exact (intervalIntegral_integral_swap hprod_uIoc).symm
    _ = ∫ s in t₁..t₂, s⁻¹ * ∫ z : E, |g z| := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le ht₁₂] at hs
          have hs0 : 0 < s := lt_of_lt_of_le ht₁ hs.1
          have heq : (fun x : E ↦ |Ψ s x|) = fun x : E ↦
              |(-1 : ℝ) ^ m *
                InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hs0) x| := by
            funext x
            simp [Ψ, hs0]
          rw [heq, integral_abs_iteratedLaplacian_polyharmonicKernel hm hs0]
    _ = (∫ z : E, |g z|) * ∫ s in t₁..t₂, s⁻¹ := by
          rw [intervalIntegral.integral_mul_const, mul_comm]
    _ = (∫ z : E, |g z|) * Real.log (t₂ / t₁) := by
          rw [integral_inv_of_pos ht₁ ht₂]

/-- Non-vacuity witness on `ℝ¹`: the `L¹` norm of the unit-time heat kernel is at least `1`. -/
example :
    1 ≤ ∫ x : EuclideanSpace ℝ (Fin 1),
      |polyharmonicKernel (EuclideanSpace ℝ (Fin 1)) (le_refl 1) zero_lt_one x| :=
  one_le_integral_abs_polyharmonicKernel (E := EuclideanSpace ℝ (Fin 1)) (le_refl 1) zero_lt_one

end TimePDEAndSemigroup

end PaperLib.PolyharmonicParabolic
