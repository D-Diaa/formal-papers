/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Gneiting Nonseparable Space-Time Covariance Class

This module develops Gneiting's (2002) nonseparable space-time covariance construction on a product
domain $X \times \mathbb{R}$ equipped with a metric or semimetric
$\delta : X \times X \to \mathbb{R}$ whose square $(s, t) \mapsto \delta(s, t)^2$ is conditionally
negative definite (in particular, any space $X$ embedding isometrically into a Euclidean space
$\mathbb{R}^\kappa$ or Hilbert space), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Gneiting space-time kernel (`ProbabilityTheory.gneitingSpaceTimeKernel`)**:
   $$C\big((s, u), (t, w)\big) = \frac{\sigma^2}{\big[\psi(\delta(s, t)^2)\big]^{1/2}} \,
     \eta\!\left(\frac{(u - w)^2}{\psi(\delta(s, t)^2)}\right).$$
2. **Positive semidefiniteness (`ProbabilityTheory.posSemidef_gneitingSpaceTimeKernel`)**:
   whenever $\sigma^2 \ge 0$, $\eta$ is continuous on $[0, \infty)$ and completely monotone on
   $(0, \infty)$, $\psi$ is a strictly positive Bernstein function on $[0, \infty)$, and
   $(s, t) \mapsto \delta(s, t)^2$ is conditionally negative definite, $C$ is positive
   semidefinite on $X \times \mathbb{R}$ (proved via the Hausdorff–Bernstein–Widder Laplace
   representation of $\eta$ and the one-dimensional Gaussian Fourier transform).
3. **Powered-exponential / generalized-Cauchy space-time specialization
   (`ProbabilityTheory.posSemidef_gneitingSpaceTimeKernel_poweredExp_cauchy`)**:
   for $\eta(r) = \exp(-c r^\gamma)$ ($c > 0$, $0 < \gamma \le 1$) and
   $\psi(r) = (1 + (r / b^2)^\alpha)^\beta$ ($b > 0$, $0 < \alpha \le 1$, $0 < \beta \le 1$),
   $$C\big((s, u), (t, w)\big) =
     \frac{\sigma^2}{\big[1 + (\delta(s, t)/b)^{2\alpha}\big]^{\beta/2}}
     \exp\!\left(-\frac{c |u - w|^{2\gamma}}
       {\big[1 + (\delta(s, t)/b)^{2\alpha}\big]^{\beta\gamma}}\right)$$
   is positive semidefinite on $X \times \mathbb{R}$.

## Main definitions

* `ProbabilityTheory.gneitingSpaceTimeKernel`: Gneiting's nonseparable space-time covariance
  kernel on $X \times \mathbb{R}$.

## Main results

* `ProbabilityTheory.gneitingSpaceTimeKernel_def`,
  `ProbabilityTheory.gneitingSpaceTimeKernel_symm`,
  `ProbabilityTheory.gneitingSpaceTimeKernel_diag`: definitional unfolding, symmetry, and diagonal
  variance of Gneiting's space-time kernel.
* `ProbabilityTheory.posSemidef_gneitingSpaceTimeKernel`: positive semidefiniteness of Gneiting's
  nonseparable space-time covariance kernel on $X \times \mathbb{R}$.
* `ProbabilityTheory.posSemidef_gneitingSpaceTimeKernel_poweredExp_cauchy`: explicit closed-form
  powered-exponential / generalized-Cauchy Gneiting space-time covariance kernel.

## References

* T. Gneiting, *Nonseparable, Stationary Covariance Functions for Space–Time Data*, Journal of the
  American Statistical Association **97** (2002), no. 458, 590–600,
  `doi:10.1198/016214502760047113`.
* D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  `ISBN 0-387-98629-4`.
* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, `ISBN 978-0-262-18253-9`.

## Tags

Gaussian process, space-time covariance, Gneiting kernel, nonseparable covariance,
completely monotone, Bernstein function, positive semidefinite
-/

public section

open Filter MeasureTheory
open scoped NNReal

section Helpers

private lemma posSemidef_congr_entry {X : Type*} {K L : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (h : ∀ x y, K x y = L x y) :
    Matrix.PosSemidef L := by
  have heq : K = L := funext fun x ↦ funext fun y ↦ h x y
  exact heq ▸ hK

private lemma posSemidef_mul_self {X : Type*} (f : X → ℝ) :
    Matrix.PosSemidef (fun x y ↦ f x * f y) := by
  refine ⟨by ext x y; exact mul_comm (f y) (f x), fun v ↦ ?_⟩
  have hsq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (f i * f j) * vj) =
      (v.sum fun i vi ↦ vi * f i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

private lemma posSemidef_integral {X Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Ω → X → X → ℝ} (hK : ∀ᵐ ω ∂μ, Matrix.PosSemidef (K ω))
    (hint : ∀ x y, Integrable (fun ω ↦ K ω x y) μ) :
    Matrix.PosSemidef (fun x y ↦ ∫ ω, K ω x y ∂μ) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    change (∫ ω, K ω y x ∂μ) = ∫ ω, K ω x y ∂μ
    refine integral_congr_ae ?_
    filter_upwards [hK] with ω hω
    exact congrFun (congrFun hω.1 x) y
  · have hsum_eq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (∫ ω, K ω i j ∂μ) * vj) =
        ∫ ω, v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * K ω i j * vj ∂μ := by
      simp only [Finsupp.sum, star_trivial]
      have hint_term (i j : X) : Integrable (fun ω ↦ v i * K ω i j * v j) μ := by
        have h1 : Integrable (fun ω ↦ v i * (K ω i j * v j)) μ :=
          ((hint i j).mul_const (v j)).const_mul (v i)
        exact h1.congr (Eventually.of_forall fun ω ↦ by ring)
      have h_inner (i : X) :
          (∑ j ∈ v.support, v i * (∫ ω, K ω i j ∂μ) * v j) =
            ∫ ω, ∑ j ∈ v.support, v i * K ω i j * v j ∂μ := by
        rw [integral_finsetSum v.support fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpull : (∫ ω, v i * K ω i j * v j ∂μ) = v i * (∫ ω, K ω i j ∂μ) * v j := by
          have : (fun ω ↦ v i * K ω i j * v j) = fun ω ↦ (v i * v j) * K ω i j := by
            ext ω; ring
          rw [this, integral_const_mul]; ring
        exact hpull.symm
      simp_rw [h_inner]
      rw [integral_finsetSum v.support fun i _ ↦
        integrable_finsetSum v.support fun j _ ↦ hint_term i j]
    rw [hsum_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hK] with ω hω
    exact hω.2 v

private lemma gaussian_cosine_fourier {a y Δ : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ∫ ξ : ℝ, Real.exp (-(y / (4 * a)) * ξ ^ 2) * Real.cos (ξ * Δ) =
      Real.sqrt (4 * Real.pi * a / y) * Real.exp (-a * Δ ^ 2 / y) := by
  let b : ℂ := ((y / (4 * a) : ℝ) : ℂ)
  let c : ℂ := Complex.I * (Δ : ℂ)
  have hb_re : (-b).re < 0 := by
    simp only [b, Complex.neg_re, Complex.ofReal_re]
    linarith [show 0 < y / (4 * a) by positivity]
  have hquad := integral_cexp_quadratic hb_re c 0
  have hre := congrArg Complex.re hquad
  have hlhs : (∫ ξ : ℝ, Complex.exp (-b * (ξ : ℂ) ^ 2 + c * (ξ : ℂ) + 0)).re =
      ∫ ξ : ℝ, Real.exp (-(y / (4 * a)) * ξ ^ 2) * Real.cos (ξ * Δ) := by
    have hb_pos : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
    have hint : Integrable (fun ξ : ℝ ↦ Complex.exp (-b * (ξ : ℂ) ^ 2 + c * (ξ : ℂ) + 0)) :=
      integrable_cexp_quadratic hb_pos c 0
    change Complex.reCLM (∫ ξ : ℝ, Complex.exp (-b * (ξ : ℂ) ^ 2 + c * (ξ : ℂ) + 0)) = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have h1 : Complex.exp (-b * (ξ : ℂ) ^ 2) =
        ((Real.exp (-(y / (4 * a)) * ξ ^ 2) : ℝ) : ℂ) := by
      simp only [b]; rw [Complex.ofReal_exp]; push_cast; rfl
    have h2 : Complex.exp (c * (ξ : ℂ)) =
        Complex.exp (((ξ * Δ : ℝ) : ℂ) * Complex.I) := by
      simp only [c]; congr 1; push_cast; ring
    dsimp only
    rw [Complex.reCLM_apply, add_zero, Complex.exp_add, h1, h2,
      Complex.exp_ofReal_mul_I, Complex.mul_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, sub_zero]
  have hrhs : ((↑Real.pi / -(-b)) ^ (1 / 2 : ℂ) * Complex.exp (0 - c ^ 2 / (4 * -b))).re =
      Real.sqrt (4 * Real.pi * a / y) * Real.exp (-a * Δ ^ 2 / y) := by
    have hb_div : (↑Real.pi / -(-b)) = ((4 * Real.pi * a / y : ℝ) : ℂ) := by
      simp only [neg_neg, b]
      push_cast
      field_simp [ha.ne', hy.ne']
    have hcpow : ((4 * Real.pi * a / y : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (4 * Real.pi * a / y) : ℝ) : ℂ) := by
      have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
      rw [← hhalf, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    have hexp_arg : 0 - c ^ 2 / (4 * -b) = ((-a * Δ ^ 2 / y : ℝ) : ℂ) := by
      simp only [c, b, mul_pow, Complex.I_sq]
      push_cast
      field_simp [ha.ne', hy.ne']
      ring
    rw [hb_div, hcpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hlhs, ← hrhs, hre]

private lemma posSemidef_gneiting_atom {X : Type*} {δ : X → X → ℝ}
    (hδ : TauCeti.IsConditionallyNegDef (fun s t : X ↦ δ s t ^ 2))
    {ψ : ℝ → ℝ} (hψ : TauCeti.IsBernsteinFunction ψ) (hψ_pos : ∀ r ≥ 0, 0 < ψ r)
    (a : ℝ≥0) :
    Matrix.PosSemidef (fun p q : X × ℝ ↦
      (ψ (δ p.1 q.1 ^ 2)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / ψ (δ p.1 q.1 ^ 2))) := by
  have hψ_cnd : TauCeti.IsConditionallyNegDef (fun s t : X ↦ ψ (δ s t ^ 2)) :=
    hψ.isConditionallyNegDef_comp hδ fun s t ↦ sq_nonneg _
  rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
  · have ha0' : (a : ℝ) = 0 := ha0.symm
    have hcm_rpow : TauCeti.IsContinuousCompletelyMonotoneOnIoi
        (fun t : ℝ ↦ (ψ t) ^ (-(1 / 2 : ℝ))) := by
      rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
      refine ⟨(hψ.continuousOn.rpow_const fun t ht ↦ Or.inl (hψ_pos t ht).ne'), ?_⟩
      have hrpow := TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hcomp := hrpow.comp_isBernsteinFunction hψ fun t ht ↦ hψ_pos t ht.le
      refine hcomp.congr fun t _ ↦ ?_
      simp [Function.comp_apply]
    have hpsd_space : Matrix.PosSemidef (fun s t : X ↦ (ψ (δ s t ^ 2)) ^ (-(1 / 2 : ℝ))) :=
      hcm_rpow.posSemidef_real_comp_isConditionallyNegDef hδ fun s t ↦ sq_nonneg _
    exact posSemidef_congr_entry (hpsd_space.submatrix Prod.fst) fun p q ↦ by
      change (ψ (δ p.1 q.1 ^ 2)) ^ (-(1 / 2 : ℝ)) = _
      simp [ha0']
  · have ha_pos' : (0 : ℝ) < a := ha_pos
    let c₀ : ℝ := 1 / Real.sqrt (4 * Real.pi * (a : ℝ))
    have hc₀ : 0 ≤ c₀ := by positivity
    have hK_psd : ∀ ξ : ℝ,
        Matrix.PosSemidef (fun p q : X × ℝ ↦
          Real.exp (-((ξ ^ 2 / (4 * (a : ℝ))) * ψ (δ p.1 q.1 ^ 2))) *
            Real.cos (ξ * (p.2 - q.2))) := by
      intro ξ
      have hspace : Matrix.PosSemidef
          (fun p q : X × ℝ ↦ Real.exp (-((ξ ^ 2 / (4 * (a : ℝ))) * ψ (δ p.1 q.1 ^ 2)))) :=
        ((TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hψ_cnd)
          (ξ ^ 2 / (4 * (a : ℝ))) (by positivity)).submatrix Prod.fst
      have htime : Matrix.PosSemidef (fun p q : X × ℝ ↦ Real.cos (ξ * (p.2 - q.2))) := by
        have h1 := posSemidef_mul_self (fun p : X × ℝ ↦ Real.cos (ξ * p.2))
        have h2 := posSemidef_mul_self (fun p : X × ℝ ↦ Real.sin (ξ * p.2))
        refine posSemidef_congr_entry (h1.add h2) fun p q ↦ ?_
        have hsub : ξ * (p.2 - q.2) = ξ * p.2 - ξ * q.2 := by ring
        rw [hsub, Real.cos_sub]
        rfl
      exact posSemidef_congr_entry (hspace.hadamard htime) fun p q ↦ rfl
    have hK_int : ∀ p q : X × ℝ,
        Integrable (fun ξ : ℝ ↦
          Real.exp (-((ξ ^ 2 / (4 * (a : ℝ))) * ψ (δ p.1 q.1 ^ 2))) *
            Real.cos (ξ * (p.2 - q.2))) := by
      intro p q
      set y : ℝ := ψ (δ p.1 q.1 ^ 2)
      have hy : 0 < y := hψ_pos _ (sq_nonneg _)
      have hgauss : Integrable (fun ξ : ℝ ↦ Real.exp (-(y / (4 * (a : ℝ))) * ξ ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hmeas : Continuous fun ξ : ℝ ↦
          Real.exp (-((ξ ^ 2 / (4 * (a : ℝ))) * y)) * Real.cos (ξ * (p.2 - q.2)) := by
        fun_prop
      refine hgauss.mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_eq : -((ξ ^ 2 / (4 * (a : ℝ))) * y) = -(y / (4 * (a : ℝ))) * ξ ^ 2 := by ring
      rw [hexp_eq]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hint_psd := (posSemidef_integral (Eventually.of_forall hK_psd) hK_int).smul hc₀
    refine posSemidef_congr_entry hint_psd fun p q ↦ ?_
    set y : ℝ := ψ (δ p.1 q.1 ^ 2)
    have hy : 0 < y := hψ_pos _ (sq_nonneg _)
    change c₀ * (∫ ξ : ℝ,
        Real.exp (-((ξ ^ 2 / (4 * (a : ℝ))) * y)) * Real.cos (ξ * (p.2 - q.2))) =
      y ^ (-(1 / 2 : ℝ)) * Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / y)
    have hcongr : (∫ ξ : ℝ,
        Real.exp (-((ξ ^ 2 / (4 * (a : ℝ))) * y)) * Real.cos (ξ * (p.2 - q.2))) =
        ∫ ξ : ℝ, Real.exp (-(y / (4 * (a : ℝ))) * ξ ^ 2) * Real.cos (ξ * (p.2 - q.2)) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hexp_eq : -((ξ ^ 2 / (4 * (a : ℝ))) * y) = -(y / (4 * (a : ℝ))) * ξ ^ 2 := by ring
      simp only [hexp_eq]
    rw [hcongr, gaussian_cosine_fourier ha_pos' hy]
    have hsqrt : c₀ * Real.sqrt (4 * Real.pi * (a : ℝ) / y) = y ^ (-(1 / 2 : ℝ)) := by
      dsimp only [c₀]
      rw [Real.sqrt_div (by positivity), one_div_mul_eq_div, div_div,
        mul_comm (Real.sqrt y), ← div_div,
        div_self (Real.sqrt_pos.mpr (by positivity)).ne', Real.sqrt_eq_rpow,
        one_div, ← Real.rpow_neg hy.le]
    rw [← mul_assoc, hsqrt]

end Helpers

namespace ProbabilityTheory

/-! ### 1. Gneiting nonseparable space-time kernel -/

/-- Gneiting's (2002) nonseparable space-time covariance kernel on $X \times \mathbb{R}$:
$$C\big((s, u), (t, w)\big) = \frac{\sigma^2}{\big[\psi(\delta(s, t)^2)\big]^{1/2}} \,
  \eta\!\left(\frac{(u - w)^2}{\psi(\delta(s, t)^2)}\right).$$ -/
@[expose]
noncomputable def gneitingSpaceTimeKernel {X : Type*} (σSq : ℝ) (ψ η : ℝ → ℝ)
    (δ : X → X → ℝ) (p q : X × ℝ) : ℝ :=
  σSq / Real.sqrt (ψ (δ p.1 q.1 ^ 2)) * η ((p.2 - q.2) ^ 2 / ψ (δ p.1 q.1 ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.gneitingSpaceTimeKernel`. -/
theorem gneitingSpaceTimeKernel_def {X : Type*} (σSq : ℝ) (ψ η : ℝ → ℝ)
    (δ : X → X → ℝ) (p q : X × ℝ) :
    gneitingSpaceTimeKernel σSq ψ η δ p q =
      σSq / Real.sqrt (ψ (δ p.1 q.1 ^ 2)) * η ((p.2 - q.2) ^ 2 / ψ (δ p.1 q.1 ^ 2)) := rfl

/-- Symmetry of `ProbabilityTheory.gneitingSpaceTimeKernel` when $\delta$ is symmetric. -/
theorem gneitingSpaceTimeKernel_symm {X : Type*} (σSq : ℝ) (ψ η : ℝ → ℝ)
    {δ : X → X → ℝ} (hδ : ∀ s t, δ s t = δ t s) (p q : X × ℝ) :
    gneitingSpaceTimeKernel σSq ψ η δ p q = gneitingSpaceTimeKernel σSq ψ η δ q p := by
  simp only [gneitingSpaceTimeKernel_def, hδ p.1 q.1]
  have hsub : (p.2 - q.2) ^ 2 = (q.2 - p.2) ^ 2 := by ring
  rw [hsub]

/-- Diagonal variance of `ProbabilityTheory.gneitingSpaceTimeKernel` when $\delta(s, s) = 0$,
$\psi(0) = 1$, and $\eta(0) = 1$. -/
theorem gneitingSpaceTimeKernel_diag {X : Type*} (σSq : ℝ) {ψ η : ℝ → ℝ}
    (hψ0 : ψ 0 = 1) (hη0 : η 0 = 1) {δ : X → X → ℝ} (hδ0 : ∀ s, δ s s = 0) (p : X × ℝ) :
    gneitingSpaceTimeKernel σSq ψ η δ p p = σSq := by
  simp [gneitingSpaceTimeKernel_def, hδ0, hψ0, hη0]

/-! ### 2. Positive semidefiniteness of Gneiting's space-time covariance class -/

/-- **Gneiting's (2002) nonseparable space-time covariance theorem**: if $\sigma^2 \ge 0$,
$\eta$ is continuous on $[0, \infty)$ and completely monotone on $(0, \infty)$, $\psi$ is a
strictly positive Bernstein function on $[0, \infty)$, and $(s, t) \mapsto \delta(s, t)^2$ is
conditionally negative definite on $X$, then `gneitingSpaceTimeKernel σSq ψ η δ` is positive
semidefinite on $X \times \mathbb{R}$. -/
theorem posSemidef_gneitingSpaceTimeKernel {X : Type*} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {ψ η : ℝ → ℝ} (hψ : TauCeti.IsBernsteinFunction ψ) (hψ_pos : ∀ r ≥ 0, 0 < ψ r)
    (hη : TauCeti.IsContinuousCompletelyMonotoneOnIoi η)
    {δ : X → X → ℝ} (hδ : TauCeti.IsConditionallyNegDef (fun s t : X ↦ δ s t ^ 2)) :
    Matrix.PosSemidef (gneitingSpaceTimeKernel σSq ψ η δ) := by
  let μ : Measure ℝ≥0 := TauCeti.bernsteinMeasure η
  have hK_psd : ∀ a : ℝ≥0,
      Matrix.PosSemidef (fun p q : X × ℝ ↦
        (ψ (δ p.1 q.1 ^ 2)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / ψ (δ p.1 q.1 ^ 2))) :=
    posSemidef_gneiting_atom hδ hψ hψ_pos
  have hK_int : ∀ p q : X × ℝ,
      Integrable (fun a : ℝ≥0 ↦
        (ψ (δ p.1 q.1 ^ 2)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / ψ (δ p.1 q.1 ^ 2))) μ := by
    intro p q
    set y : ℝ := ψ (δ p.1 q.1 ^ 2)
    have hy : 0 < y := hψ_pos _ (sq_nonneg _)
    have hmeas : Continuous fun a : ℝ≥0 ↦
        y ^ (-(1 / 2 : ℝ)) * Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / y) := by fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (y ^ (-(1 / 2 : ℝ))) (Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.2) (sq_nonneg _)) hy.le
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy _).le hexp_le
  have hint_psd := (posSemidef_integral (Eventually.of_forall hK_psd) hK_int).smul hσ
  refine posSemidef_congr_entry hint_psd fun p q ↦ ?_
  set y : ℝ := ψ (δ p.1 q.1 ^ 2)
  have hy : 0 < y := hψ_pos _ (sq_nonneg _)
  have harg_nonneg : 0 ≤ (p.2 - q.2) ^ 2 / y := div_nonneg (sq_nonneg _) hy.le
  have hlap := TauCeti.laplaceTransform_bernsteinMeasure hη harg_nonneg
  rw [TauCeti.laplaceTransform_apply] at hlap
  change σSq * (∫ a : ℝ≥0,
      y ^ (-(1 / 2 : ℝ)) * Real.exp (-(a : ℝ) * (p.2 - q.2) ^ 2 / y) ∂μ) =
    σSq / Real.sqrt y * η ((p.2 - q.2) ^ 2 / y)
  have hrpow_neg : (Real.sqrt y)⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
  have hdiv_sqrt : σSq / Real.sqrt y = σSq * (Real.sqrt y)⁻¹ := rfl
  rw [integral_const_mul, ← hlap, hdiv_sqrt, hrpow_neg, mul_assoc]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  ring_nf

/-! ### 3. Powered-exponential / generalized-Cauchy space-time family -/

/-- **Gneiting powered-exponential / generalized-Cauchy space-time covariance**:
for $\sigma^2 \ge 0$,
$b > 0$, $c > 0$, $0 < \alpha \le 1$, $0 < \beta \le 1$, $0 < \gamma \le 1$, and any nonnegative
kernel $\delta : X \times X \to \mathbb{R}$ whose square is conditionally negative definite,
$$C\big((s, u), (t, w)\big) =
  \frac{\sigma^2}{\big[1 + (\delta(s, t)/b)^{2\alpha}\big]^{\beta/2}}
  \exp\!\left(-\frac{c |u - w|^{2\gamma}}
    {\big[1 + (\delta(s, t)/b)^{2\alpha}\big]^{\beta\gamma}}\right)$$
is positive semidefinite on $X \times \mathbb{R}$. -/
theorem posSemidef_gneitingSpaceTimeKernel_poweredExp_cauchy {X : Type*}
    {σSq b c α β γ : ℝ} (hσ : 0 ≤ σSq) (hb : 0 < b) (hc : 0 < c)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    {δ : X → X → ℝ} (hδ_nonneg : ∀ s t, 0 ≤ δ s t)
    (hδ : TauCeti.IsConditionallyNegDef (fun s t : X ↦ δ s t ^ 2)) :
    Matrix.PosSemidef (fun p q : X × ℝ ↦
      (σSq / (1 + (δ p.1 q.1 / b) ^ (2 * α)) ^ (β / 2)) *
        Real.exp (-c * |p.2 - q.2| ^ (2 * γ) /
          (1 + (δ p.1 q.1 / b) ^ (2 * α)) ^ (β * γ))) := by
  let ψ : ℝ → ℝ := fun r ↦ (1 + (r / b ^ 2) ^ α) ^ β
  let η : ℝ → ℝ := fun r ↦ Real.exp (-c * r ^ γ)
  have hψ_bern : TauCeti.IsBernsteinFunction ψ := by
    have hpow_α : TauCeti.IsBernsteinFunction (fun r : ℝ ↦ r ^ α) :=
      TauCeti.isBernsteinFunction_rpow hα₀.le hα₁
    have hscale : TauCeti.IsBernsteinFunction (fun r : ℝ ↦ (b ^ (-2 * α)) * r ^ α) :=
      hpow_α.smul (Real.rpow_nonneg hb.le _)
    have hlin : TauCeti.IsBernsteinFunction (fun r : ℝ ↦ 1 + (r / b ^ 2) ^ α) := by
      have haff := (TauCeti.isBernsteinFunction_affine zero_le_one zero_le_one).comp hscale
      refine haff.congr fun r hr ↦ ?_
      simp only [Function.comp_apply, one_mul]
      rw [Real.div_rpow hr (sq_nonneg b), ← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le,
        div_eq_mul_inv, ← Real.rpow_neg hb.le, mul_comm]
      ring_nf
    exact (TauCeti.isBernsteinFunction_rpow hβ₀.le hβ₁).comp hlin
  have hψ_pos : ∀ r ≥ 0, 0 < ψ r := by
    intro r hr
    dsimp only [ψ]
    have : 0 ≤ (r / b ^ 2) ^ α := Real.rpow_nonneg (div_nonneg hr (sq_nonneg b)) α
    exact Real.rpow_pos_of_pos (by linarith) β
  have hη_ccm : TauCeti.IsContinuousCompletelyMonotoneOnIoi η :=
    TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow hc.le hγ₀.le hγ₁
  have hpsd := posSemidef_gneitingSpaceTimeKernel hσ hψ_bern hψ_pos hη_ccm hδ
  refine posSemidef_congr_entry hpsd fun p q ↦ ?_
  dsimp only [gneitingSpaceTimeKernel, ψ, η]
  set u : ℝ := δ p.1 q.1 / b
  have hu : 0 ≤ u := div_nonneg (hδ_nonneg p.1 q.1) hb.le
  set B : ℝ := 1 + u ^ (2 * α)
  have hB : 0 < B := by
    have : 0 ≤ u ^ (2 * α) := Real.rpow_nonneg hu _
    linarith
  have hbase_eq : δ p.1 q.1 ^ 2 / b ^ 2 = u ^ 2 := by
    dsimp only [u]; ring
  have hpow_α_eq : (δ p.1 q.1 ^ 2 / b ^ 2) ^ α = u ^ (2 * α) := by
    rw [hbase_eq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu]
    norm_num
  have hsqrt_eq : Real.sqrt (B ^ β) = B ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le]
    congr 1; ring
  have htime_eq : ((p.2 - q.2) ^ 2 / B ^ β) ^ γ =
      |p.2 - q.2| ^ (2 * γ) / B ^ (β * γ) := by
    rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hB.le _), ← sq_abs (p.2 - q.2),
      ← Real.rpow_natCast |p.2 - q.2| 2, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul hB.le]
    norm_num
  rw [hpow_α_eq]
  change (σSq / Real.sqrt (B ^ β)) * Real.exp (-c * ((p.2 - q.2) ^ 2 / B ^ β) ^ γ) =
    (σSq / B ^ (β / 2)) * Real.exp (-c * |p.2 - q.2| ^ (2 * γ) / B ^ (β * γ))
  rw [hsqrt_eq, htime_eq]
  congr 1; ring_nf

end ProbabilityTheory
