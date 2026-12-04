module

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Multivariate Gaussian Smoothing, Stein Integration by Parts, and Fourier--Hermite Matching

This module develops multivariate Gaussian smoothing (the Weierstrass transform)
$$(\mathcal{G}_{y, \Lambda} g)(y) = \mathbb{E}_{\xi \sim \mathcal{N}(0, I_m)}[g(y + \Lambda \xi)]$$
for $C^1$ and $C^2$ functions $g : \mathbb{R}^m \to \mathbb{R}$ of polynomial growth, proves
differentiation under the integral sign, derives multivariate Gaussian Stein integration-by-parts
identities linking the exact second-order Fourier--Hermite coefficients $(a_G, b_G, C_G)$ to the
gradient and Hessian of the smoothed function, and establishes exact matching between the
second-order Fourier--Hermite surrogate and the second-order Taylor expansion of the smoothed
objective.

## Main declarations

* Polynomial growth and Gaussian integrability (`\label{def:gc-mvsmooth-polygrowth}`,
  `\label{prop:gc-mvsmooth-polygrowth-closure}`, `\label{lem:gc-mvsmooth-integrability}`):
  `ProbabilityTheory.HasMvPolyGrowth`, `hasMvPolyGrowth_def`, `hasMvPolyGrowth_iff`,
  `hasMvPolyGrowth_of_bdd`, `hasMvPolyGrowth_const`, `hasMvPolyGrowth_zero`,
  `hasMvPolyGrowth_coord`, `HasMvPolyGrowth.mono_exponent`, `HasMvPolyGrowth.add`,
  `HasMvPolyGrowth.neg`, `HasMvPolyGrowth.sub`, `HasMvPolyGrowth.const_mul`,
  `HasMvPolyGrowth.mul`, `HasMvPolyGrowth.pow`, `hasMvPolyGrowth_mvPolynomial`,
  `HasMvPolyGrowth.comp_affine`, `HasMvPolyGrowth.integrable_pi_gaussianReal`,
  `HasMvPolyGrowth.integrable_prod_pow_mul_comp_affine`,
  `HasMvPolyGrowth.integrable_comp_affine`, `HasMvPolyGrowth.integrable_mul_coord_comp_affine`,
  `HasMvPolyGrowth.integrable_mul_hermite2_comp_affine`, `ProbabilityTheory.HasMvPolyGrowthDeriv`,
  `hasMvPolyGrowthDeriv_const`, `HasMvPolyGrowthDeriv.add`, `HasMvPolyGrowthDeriv.neg`,
  `HasMvPolyGrowthDeriv.sub`, `HasMvPolyGrowthDeriv.const_mul`, `HasMvPolyGrowthDeriv.mul`,
  `ProbabilityTheory.HasMvPolyGrowthDeriv2`, `hasMvPolyGrowthDeriv2_const`,
  `HasMvPolyGrowthDeriv2.add`, `HasMvPolyGrowthDeriv2.neg`, `HasMvPolyGrowthDeriv2.sub`,
  `HasMvPolyGrowthDeriv2.const_mul`, `HasMvPolyGrowthDeriv2.mul`,
  `hasMvPolyGrowthDeriv2_of_bounded_derivs`, `hasMvPolyGrowthDeriv_mvPolynomial`,
  `hasMvPolyGrowthDeriv2_mvPolynomial`.
* Multivariate Gaussian convolution (`\label{def:gc-mvsmooth-conv}`,
  `\label{prop:gc-mvsmooth-props}`):
  `ProbabilityTheory.mvGaussianConv`, `mvGaussianConv_def`, `mvGaussianConv_apply`,
  `mvGaussianConv_eq_exactFHCoeffA`, `mvGaussianConv_eq_integral_multivariateGaussian`,
  `mvGaussianConv_zero`, `mvGaussianConv_const`, `mvGaussianConv_add`, `mvGaussianConv_sub`,
  `mvGaussianConv_neg`, `mvGaussianConv_smul`, `mvGaussianConv_congr`,
  `HasMvPolyGrowth.mvGaussianConv`, `tendsto_mvGaussianConv_zero`.
* Differentiation under the integral sign (`\label{prop:gc-mvsmooth-deriv}`):
  `ProbabilityTheory.continuous_mvGaussianConv`, `ProbabilityTheory.hasFDerivAt_mvGaussianConv`,
  `ProbabilityTheory.fderiv_mvGaussianConv_apply`, `ProbabilityTheory.partial_mvGaussianConv`,
  `ProbabilityTheory.second_partial_mvGaussianConv`,
  `ProbabilityTheory.contDiff_mvGaussianConv_two`.
* Multivariate Stein integration by parts and second-order Fourier--Hermite Taylor matching
  (`\label{thm:gc-mvsmooth-stein}`, `\label{thm:gc-mvsmooth-fh-taylor}`):
  `ProbabilityTheory.integral_mul_coord_gaussianPi`,
  `ProbabilityTheory.exactFHCoeffB_eq_mulVec_integral_grad`,
  `ProbabilityTheory.exactFHCoeffC_eq_transpose_mul_hessian_mul`,
  `ProbabilityTheory.mvHessian`, `mvHessian_def`, `mvHessian_apply`,
  `ProbabilityTheory.fhSecondOrderApprox`, `fhSecondOrderApprox_def`, `fhSecondOrderApprox_apply`,
  `ProbabilityTheory.fhHermiteSecondOrderApprox`, `fhHermiteSecondOrderApprox_def`,
  `fhHermiteSecondOrderApprox_apply`, `ProbabilityTheory.taylorSecondOrderApprox`,
  `taylorSecondOrderApprox_def`, `taylorSecondOrderApprox_apply`,
  `ProbabilityTheory.fhSecondOrderApprox_eq_taylor`,
  `ProbabilityTheory.fhHermiteSecondOrderApprox_eq_taylor_sub_trace`,
  `ProbabilityTheory.trace_exactFHCoeffC_eq_trace_hessian_mul_cov`,
  `ProbabilityTheory.fhSecondOrderApprox_sq_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

namespace ProbabilityTheory

local notation "γ[" m "]" => (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)

/-! ### Private Elementary Power, Norm, and Polynomial Helpers -/

private lemma rpow_le_one_add_rpow {x q r : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqr : q ≤ r) :
    x ^ q ≤ 1 + x ^ r := by
  by_cases hx1 : x ≤ 1
  · calc x ^ q ≤ 1 ^ q := Real.rpow_le_rpow hx hx1 hq
      _ ≤ 1 + x ^ r := by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg hx r)
  · exact (Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le hqr).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hmax hq
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
      gcongr; rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha q)
      · rw [max_eq_left hab]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb q)

private lemma mulVec_norm_le_sum_abs {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    ‖Λ *ᵥ ξ‖ ≤ (∑ i : Fin m, ∑ j : Fin m, |Λ i j|) * ‖ξ‖ := by
  rw [Pi.norm_def]
  have hnn : 0 ≤ (∑ i : Fin m, ∑ j : Fin m, |Λ i j|) * ‖ξ‖ :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
      (norm_nonneg _)
  have hle : (Finset.univ.sup fun i : Fin m ↦ ‖(Λ *ᵥ ξ) i‖₊) ≤
      Real.toNNReal ((∑ i : Fin m, ∑ j : Fin m, |Λ i j|) * ‖ξ‖) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn, coe_nnNorm, Real.norm_eq_abs,
      Matrix.mulVec, dotProduct]
    calc |∑ j : Fin m, Λ i j * ξ j| ≤ ∑ j : Fin m, |Λ i j * ξ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |Λ i j| * |ξ j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin m, |Λ i j| * ‖ξ‖ := by
          gcongr with j _; simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ j
      _ = (∑ j : Fin m, |Λ i j|) * ‖ξ‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin m, ∑ j : Fin m, |Λ i' j|) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Λ i' j)) (Finset.mem_univ i))
            (norm_nonneg ξ)
  exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ hnn)

private lemma poly_shift_bound {q R L t : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    1 + (R + L * t) ^ q ≤ (1 + (2 : ℝ) ^ q * (R ^ q + L ^ q + 1)) * (1 + t ^ q) := by
  have h2q := Real.rpow_nonneg zero_le_two q; have hRq := Real.rpow_nonneg hR q
  have hLq := Real.rpow_nonneg hL q; have htq := Real.rpow_nonneg ht q
  have h1 : 0 ≤ (2 : ℝ) ^ q * (R ^ q * t ^ q) := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ q * (L ^ q * t ^ q) := by positivity
  calc 1 + (R + L * t) ^ q ≤ 1 + (2 : ℝ) ^ q * (R ^ q + (L * t) ^ q) := by
        gcongr; exact add_rpow_le_two_rpow_mul hR (mul_nonneg hL ht) hq
    _ = 1 + (2 : ℝ) ^ q * (R ^ q + L ^ q * t ^ q) := by rw [Real.mul_rpow hL ht]
    _ ≤ (1 + (2 : ℝ) ^ q * (R ^ q + L ^ q + 1)) * (1 + t ^ q) := by nlinarith

private lemma pi_norm_rpow_le_one_add_sum {m : ℕ} (x : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ^ r ≤ 1 + ∑ j : Fin m, |x j| ^ r := by
  by_cases hx1 : ‖x‖ ≤ 1
  · calc ‖x‖ ^ r ≤ 1 ^ r := Real.rpow_le_rpow (norm_nonneg x) hx1 hr
      _ ≤ 1 + ∑ j : Fin m, |x j| ^ r := by
          rw [Real.one_rpow]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
            Real.rpow_nonneg (abs_nonneg _) r)
  · push Not at hx1
    have hx_ne : x ≠ 0 := fun h ↦ lt_irrefl 0 (zero_lt_one.trans (by rwa [h, norm_zero] at hx1))
    have hm : Nonempty (Fin m) := by
      by_contra h0; have := not_nonempty_iff.mp h0; exact hx_ne (Subsingleton.elim x 0)
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j : Fin m ↦ ‖x j‖₊)
    rw [show ‖x‖ = |x j₀| by rw [Pi.norm_def, hj₀, coe_nnNorm, Real.norm_eq_abs]]
    exact (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
      (Finset.mem_univ j₀)).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_abs_rpow_gaussianReal {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun t : ℝ ↦ |t| ^ r) (gaussianReal (0 : ℝ) 1) := by
  have hdom : Integrable (fun t : ℝ ↦ (1 : ℝ) + ‖t ^ ⌈r⌉₊‖) (gaussianReal (0 : ℝ) 1) :=
    (integrable_const (1 : ℝ)).add (TauCeti.integrable_pow_gaussianReal 0 1 ⌈r⌉₊).norm
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r), norm_pow,
    Real.norm_eq_abs, ← Real.rpow_natCast]
  exact rpow_le_one_add_rpow (abs_nonneg t) hr (Nat.le_ceil r)

private lemma integrable_coord_abs_rpow_gaussianPi {m : ℕ} (j : Fin m) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ξ : Fin m → ℝ ↦ |ξ j| ^ r) γ[m] :=
  ((measurePreserving_eval (fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) j).integrable_comp
    (by fun_prop)).mpr (integrable_abs_rpow_gaussianReal hr)

private lemma contDiff_eval_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ 2 (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
      have hcoord : ContDiff ℝ 2 (fun x : Fin m → ℝ ↦ x j) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j).contDiff.of_le le_top
      simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

private lemma fderiv_eval_mvPolynomial_single {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) (j : Fin m) :
    fderiv ℝ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y P) x (Pi.single j 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [show (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (MvPolynomial.C a)) = fun _ ↦ a from
        funext fun _ ↦ by simp]; simp
  | add p q hp hq =>
      have hfn : (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (p + q)) =
          (fun y ↦ MvPolynomial.eval y p) + (fun y ↦ MvPolynomial.eval y q) := by ext y; simp
      rw [hfn, fderiv_add ((contDiff_eval_mvPolynomial p).differentiable (by decide) x)
        ((contDiff_eval_mvPolynomial q).differentiable (by decide) x)]; simp [hp, hq]
  | mul_X p i hp =>
      have hx_fd : fderiv ℝ (fun y : Fin m → ℝ ↦ y i) x (Pi.single j 1) =
          if i = j then 1 else 0 := by
        rw [(hasFDerivAt_apply i x).fderiv]; simp [Pi.single_apply, eq_comm]
      rw [show (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (p * MvPolynomial.X i)) =
          fun y ↦ MvPolynomial.eval y p * y i from funext fun _ ↦ by simp,
        fderiv_fun_mul ((contDiff_eval_mvPolynomial p).differentiable (by decide) x)
          ((differentiableAt_pi.mp differentiableAt_id) i)]
      simp only [add_apply, smul_apply, smul_eq_mul, hp, hx_fd, map_add, map_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.eval_X]
      by_cases hij : i = j <;> simp [hij] <;> ring

private lemma fderiv_apply_eq_sum_single {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x v : Fin m → ℝ) :
    fderiv ℝ f x v = ∑ j : Fin m, v j * fderiv ℝ f x (Pi.single j 1) := by
  have hv : v = ∑ j : Fin m, v j • Pi.single j 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

private lemma fderiv_opNorm_le_sum_single {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    ‖fderiv ℝ f x‖ ≤ ∑ j : Fin m, |fderiv ℝ f x (Pi.single j 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun v ↦ ?_
  rw [Real.norm_eq_abs, fderiv_apply_eq_sum_single]
  calc |∑ j : Fin m, v j * fderiv ℝ f x (Pi.single j 1)|
      ≤ ∑ j : Fin m, |v j * fderiv ℝ f x (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |v j| * |fderiv ℝ f x (Pi.single j 1)| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin m, ‖v‖ * |fderiv ℝ f x (Pi.single j 1)| := by
        gcongr with j _; simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    _ = (∑ j : Fin m, |fderiv ℝ f x (Pi.single j 1)|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

/-! ### 1. Multivariate Polynomial Growth and Gaussian Integrability -/

section PolyGrowth

/-- A function `g : (Fin m → ℝ) → ℝ` has **multivariate polynomial growth** if there exist `C > 0`
and `q ≥ 0` such that `|g x| ≤ C * (1 + ‖x‖ ^ q)` for all `x : Fin m → ℝ`. -/
def HasMvPolyGrowth {m : ℕ} (g : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ C > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ x : Fin m → ℝ, |g x| ≤ C * (1 + ‖x‖ ^ q)

theorem hasMvPolyGrowth_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowth g = (∃ C > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ x : Fin m → ℝ, |g x| ≤ C * (1 + ‖x‖ ^ q)) :=
  by unfold HasMvPolyGrowth; rfl

@[simp, grind =]
theorem hasMvPolyGrowth_iff {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowth g ↔ ∃ C > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ x : Fin m → ℝ, |g x| ≤ C * (1 + ‖x‖ ^ q) :=
  by unfold HasMvPolyGrowth; exact Iff.rfl

/-- Every uniformly bounded function on `Fin m → ℝ` has multivariate polynomial growth. -/
theorem hasMvPolyGrowth_of_bdd {m : ℕ} {g : (Fin m → ℝ) → ℝ} {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    HasMvPolyGrowth g := by
  refine ⟨max B 1, by positivity, 0, le_rfl, fun x ↦ ?_⟩
  exact (hB x).trans ((le_max_left B 1).trans (le_mul_of_one_le_right (by positivity) (by simp)))

/-- Constant functions have multivariate polynomial growth. -/
theorem hasMvPolyGrowth_const {m : ℕ} (c : ℝ) : HasMvPolyGrowth (fun _ : Fin m → ℝ ↦ c) :=
  hasMvPolyGrowth_of_bdd (B := |c|) fun _ ↦ le_rfl

/-- The zero function has multivariate polynomial growth. -/
theorem hasMvPolyGrowth_zero {m : ℕ} : HasMvPolyGrowth (fun _ : Fin m → ℝ ↦ (0 : ℝ)) :=
  hasMvPolyGrowth_const 0

/-- Coordinate projections `x ↦ x j` have multivariate polynomial growth. -/
theorem hasMvPolyGrowth_coord {m : ℕ} (j : Fin m) : HasMvPolyGrowth (fun x : Fin m → ℝ ↦ x j) := by
  refine ⟨1, zero_lt_one, 1, zero_le_one, fun x ↦ ?_⟩
  have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  simpa using hj.trans (le_add_of_nonneg_left zero_le_one)

/-- Monotonicity in the polynomial growth exponent. -/
theorem HasMvPolyGrowth.mono_exponent {m : ℕ} {g : (Fin m → ℝ) → ℝ} {C q r : ℝ}
    (hC : 0 < C) (hq : 0 ≤ q) (hqr : q ≤ r) (hg : ∀ x : Fin m → ℝ, |g x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∀ x : Fin m → ℝ, |g x| ≤ (2 * C) * (1 + ‖x‖ ^ r) := fun x ↦ by
  have hpow : 1 + ‖x‖ ^ q ≤ 2 * (1 + ‖x‖ ^ r) :=
    by linarith [rpow_le_one_add_rpow (norm_nonneg x) hq hqr, Real.rpow_nonneg (norm_nonneg x) r]
  exact (hg x).trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by ring))

/-- Sum of two functions with multivariate polynomial growth has multivariate polynomial growth. -/
theorem HasMvPolyGrowth.add {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowth f) (hg : HasMvPolyGrowth g) :
    HasMvPolyGrowth (fun x ↦ f x + g x) := by
  obtain ⟨C₁, hC₁, q₁, hq₁, hf₁⟩ := hf; obtain ⟨C₂, hC₂, q₂, hq₂, hg₂⟩ := hg
  set q := max q₁ q₂
  have hf' := HasMvPolyGrowth.mono_exponent hC₁ hq₁ (le_max_left q₁ q₂) hf₁
  have hg' := HasMvPolyGrowth.mono_exponent hC₂ hq₂ (le_max_right q₁ q₂) hg₂
  refine ⟨2 * C₁ + 2 * C₂, by positivity, q, le_trans hq₁ (le_max_left q₁ q₂), fun x ↦ ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (hf' x) (hg' x)).trans_eq (by ring))

/-- Negation preserves multivariate polynomial growth. -/
theorem HasMvPolyGrowth.neg {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : HasMvPolyGrowth g) :
    HasMvPolyGrowth (fun x ↦ -g x) := by
  obtain ⟨C, hC, q, hq, hg'⟩ := hg
  exact ⟨C, hC, q, hq, fun x ↦ by simpa [abs_neg] using hg' x⟩

/-- Difference of two functions with multivariate polynomial growth has multivariate polynomial
growth. -/
theorem HasMvPolyGrowth.sub {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowth f) (hg : HasMvPolyGrowth g) :
    HasMvPolyGrowth (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves multivariate polynomial growth. -/
theorem HasMvPolyGrowth.const_mul {m : ℕ} (c : ℝ) {g : (Fin m → ℝ) → ℝ} (hg : HasMvPolyGrowth g) :
    HasMvPolyGrowth (fun x ↦ c * g x) := by
  obtain ⟨C, hC, q, hq, hg'⟩ := hg
  refine ⟨(|c| + 1) * C, by positivity, q, hq, fun x ↦ ?_⟩; rw [abs_mul]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hg' x) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- Pointwise product preserves multivariate polynomial growth. -/
theorem HasMvPolyGrowth.mul {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowth f) (hg : HasMvPolyGrowth g) :
    HasMvPolyGrowth (fun x ↦ f x * g x) := by
  obtain ⟨C₁, hC₁, q₁, hq₁, hf₁⟩ := hf; obtain ⟨C₂, hC₂, q₂, hq₂, hg₂⟩ := hg
  refine ⟨4 * C₁ * C₂, by positivity, q₁ + q₂, add_nonneg hq₁ hq₂, fun x ↦ ?_⟩
  have h1 : (1 + ‖x‖ ^ q₁) * (1 + ‖x‖ ^ q₂) ≤ 4 * (1 + ‖x‖ ^ (q₁ + q₂)) := by
    by_cases hq12 : q₁ + q₂ = 0
    · have : q₁ = 0 := by linarith
      have : q₂ = 0 := by linarith
      simp [*]; norm_num
    · have hprod := (Real.rpow_add' (norm_nonneg x) hq12).symm
      by_cases hx1 : ‖x‖ ≤ 1
      · have hq1_le : ‖x‖ ^ q₁ ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg x) hx1 hq₁
        have hq2_le : ‖x‖ ^ q₂ ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg x) hx1 hq₂
        nlinarith [Real.rpow_nonneg (norm_nonneg x) q₁, Real.rpow_nonneg (norm_nonneg x) q₂,
          Real.rpow_nonneg (norm_nonneg x) (q₁ + q₂)]
      · push Not at hx1
        have hq1_le : ‖x‖ ^ q₁ ≤ ‖x‖ ^ (q₁ + q₂) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (le_add_of_nonneg_right hq₂)
        have hq2_le : ‖x‖ ^ q₂ ≤ ‖x‖ ^ (q₁ + q₂) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (le_add_of_nonneg_left hq₁)
        have h1_le := Real.one_le_rpow hx1.le (add_nonneg hq₁ hq₂)
        nlinarith
  rw [abs_mul]
  calc |f x| * |g x| ≤ (C₁ * (1 + ‖x‖ ^ q₁)) * (C₂ * (1 + ‖x‖ ^ q₂)) :=
        mul_le_mul (hf₁ x) (hg₂ x) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + ‖x‖ ^ q₁) * (1 + ‖x‖ ^ q₂)) := by ring
    _ ≤ (4 * C₁ * C₂) * (1 + ‖x‖ ^ (q₁ + q₂)) :=
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₁.le hC₂.le)).trans_eq (by ring)

/-- Natural powers preserve multivariate polynomial growth. -/
theorem HasMvPolyGrowth.pow {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : HasMvPolyGrowth g) (n : ℕ) :
    HasMvPolyGrowth (fun x ↦ g x ^ n) := by
  induction n with
  | zero => simpa using hasMvPolyGrowth_const (1 : ℝ)
  | succ n ih => simpa only [pow_succ'] using hg.mul ih

private lemma hasMvPolyGrowth_finset_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → (Fin m → ℝ) → ℝ) (hf : ∀ i ∈ s, HasMvPolyGrowth (f i)) :
    HasMvPolyGrowth (fun x : Fin m → ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMvPolyGrowth_zero
  | @insert a s ha ih =>
      rw [show (fun x : Fin m → ℝ ↦ ∑ i ∈ insert a s, f i x) =
          fun x ↦ f a x + ∑ i ∈ s, f i x from funext fun _ ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasMvPolyGrowth_finset_prod {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → (Fin m → ℝ) → ℝ) (hf : ∀ i ∈ s, HasMvPolyGrowth (f i)) :
    HasMvPolyGrowth (fun x : Fin m → ℝ ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMvPolyGrowth_const (1 : ℝ)
  | @insert a s ha ih =>
      rw [show (fun x : Fin m → ℝ ↦ ∏ i ∈ insert a s, f i x) =
          fun x ↦ f a x * ∏ i ∈ s, f i x from funext fun _ ↦ Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every multivariate polynomial on `Fin m → ℝ` has multivariate polynomial growth. -/
theorem hasMvPolyGrowth_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    HasMvPolyGrowth (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasMvPolyGrowth_const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hasMvPolyGrowth_coord j)

/-- Precomposition with an affine map `ξ ↦ μ + Λ *ᵥ ξ` preserves multivariate polynomial growth. -/
theorem HasMvPolyGrowth.comp_affine {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : HasMvPolyGrowth g)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    HasMvPolyGrowth (fun ξ : Fin m → ℝ ↦ g (μ + Λ *ᵥ ξ)) := by
  obtain ⟨C, hC, q, hq, hg'⟩ := hg
  set L : ℝ := ∑ i : Fin m, ∑ j : Fin m, |Λ i j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set K : ℝ := 1 + (2 : ℝ) ^ q * (‖μ‖ ^ q + L ^ q + 1)
  refine ⟨C * K, mul_pos hC (by positivity), q, hq, fun ξ ↦ ?_⟩
  have hnorm : ‖μ + Λ *ᵥ ξ‖ ≤ ‖μ‖ + L * ‖ξ‖ :=
    (norm_add_le μ (Λ *ᵥ ξ)).trans (by gcongr; exact mulVec_norm_le_sum_abs Λ ξ)
  calc |g (μ + Λ *ᵥ ξ)| ≤ C * (1 + ‖μ + Λ *ᵥ ξ‖ ^ q) := hg' (μ + Λ *ᵥ ξ)
    _ ≤ C * (1 + (‖μ‖ + L * ‖ξ‖) ^ q) := by gcongr
    _ ≤ C * (K * (1 + ‖ξ‖ ^ q)) :=
        mul_le_mul_of_nonneg_left (poly_shift_bound hq (norm_nonneg μ) hL (norm_nonneg ξ)) hC.le
    _ = (C * K) * (1 + ‖ξ‖ ^ q) := by ring

/-- Any measurable (or continuous) function of multivariate polynomial growth is integrable against
the standard Gaussian product measure `γ[m]`. -/
theorem HasMvPolyGrowth.integrable_pi_gaussianReal {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hmeas : AEStronglyMeasurable g γ[m]) (hg : HasMvPolyGrowth g) :
    Integrable g γ[m] := by
  obtain ⟨C, hC, q, hq, hg'⟩ := hg
  have hdom : Integrable (fun ξ : Fin m → ℝ ↦ C * (2 + ∑ j : Fin m, |ξ j| ^ q)) γ[m] :=
    ((integrable_const (2 : ℝ)).add (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_coord_abs_rpow_gaussianPi j hq)).const_mul C
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ξ ↦ ?_); rw [Real.norm_eq_abs]
  calc |g ξ| ≤ C * (1 + ‖ξ‖ ^ q) := hg' ξ
    _ ≤ C * (1 + (1 + ∑ j : Fin m, |ξ j| ^ q)) := by gcongr; exact pi_norm_rpow_le_one_add_sum ξ hq
    _ = C * (2 + ∑ j : Fin m, |ξ j| ^ q) := by ring

private lemma continuous_affine_mulVec {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun ξ : Fin m → ℝ ↦ μ + Λ *ᵥ ξ) :=
  continuous_const.add (Matrix.mulVecLin Λ).continuous_of_finiteDimensional

/-- For continuous `g` with multivariate polynomial growth and any multi-index `e : Fin m → ℕ`,
`ξ ↦ (∏ j, |ξ j| ^ e j) * |g (μ + Λ *ᵥ ξ)|` is integrable against `γ[m]`. -/
theorem HasMvPolyGrowth.integrable_prod_pow_mul_comp_affine {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (e : Fin m → ℕ)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Integrable (fun ξ : Fin m → ℝ ↦ (∏ j : Fin m, |ξ j| ^ e j) * |g (μ + Λ *ᵥ ξ)|) γ[m] := by
  have hprod : HasMvPolyGrowth
      (fun ξ : Fin m → ℝ ↦ (∏ j : Fin m, |ξ j| ^ e j) * |g (μ + Λ *ᵥ ξ)|) := by
    have h1 : HasMvPolyGrowth (fun ξ : Fin m → ℝ ↦ ∏ j : Fin m, |ξ j| ^ e j) := by
      refine hasMvPolyGrowth_finset_prod Finset.univ (fun j ξ ↦ |ξ j| ^ e j) fun j _ ↦ ?_
      obtain ⟨C, hC, q, hq, hj⟩ := (hasMvPolyGrowth_coord j).pow (e j)
      exact ⟨C, hC, q, hq, fun ξ ↦ by simpa [abs_pow] using hj ξ⟩
    have h2 : HasMvPolyGrowth (fun ξ : Fin m → ℝ ↦ |g (μ + Λ *ᵥ ξ)|) := by
      obtain ⟨C, hC, q, hq, hg'⟩ := hg.comp_affine μ Λ
      exact ⟨C, hC, q, hq, fun ξ ↦ by simpa [abs_abs] using hg' ξ⟩
    exact h1.mul h2
  have haff_cont := continuous_affine_mulVec μ Λ
  exact hprod.integrable_pi_gaussianReal (by fun_prop)

/-- For continuous `g` with multivariate polynomial growth, `ξ ↦ g (μ + Λ *ᵥ ξ)` is integrable
against `γ[m]`. -/
theorem HasMvPolyGrowth.integrable_comp_affine {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Integrable (fun ξ : Fin m → ℝ ↦ g (μ + Λ *ᵥ ξ)) γ[m] :=
  (hg.comp_affine μ Λ).integrable_pi_gaussianReal
    (hcont.comp (continuous_affine_mulVec μ Λ)).aestronglyMeasurable

/-- For continuous `g` with multivariate polynomial growth, `ξ ↦ g (μ + Λ *ᵥ ξ) * ξ j` is
integrable against `γ[m]`. -/
theorem HasMvPolyGrowth.integrable_mul_coord_comp_affine {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    Integrable (fun ξ : Fin m → ℝ ↦ g (μ + Λ *ᵥ ξ) * ξ j) γ[m] :=
  ((hg.comp_affine μ Λ).mul (hasMvPolyGrowth_coord j)).integrable_pi_gaussianReal
    (((hcont.comp (continuous_affine_mulVec μ Λ)).mul (continuous_apply j)).aestronglyMeasurable)

/-- For continuous `g` with multivariate polynomial growth,
`ξ ↦ g (μ + Λ *ᵥ ξ) * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k)` is integrable against
`γ[m]`. -/
theorem HasMvPolyGrowth.integrable_mul_hermite2_comp_affine {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    Integrable (fun ξ : Fin m → ℝ ↦
      g (μ + Λ *ᵥ ξ) * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k)) γ[m] := by
  have haff_cont := continuous_affine_mulVec μ Λ
  have hpoly : HasMvPolyGrowth (fun ξ : Fin m → ℝ ↦
      ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) :=
    ((hasMvPolyGrowth_coord j).mul (hasMvPolyGrowth_coord k)).sub (hasMvPolyGrowth_const _)
  exact ((hg.comp_affine μ Λ).mul hpoly).integrable_pi_gaussianReal (by fun_prop)

/-- `g : (Fin m → ℝ) → ℝ` is `C^1` and both `g` and all first partial derivatives
`x ↦ fderiv ℝ g x (Pi.single j 1)` have multivariate polynomial growth. -/
def HasMvPolyGrowthDeriv {m : ℕ} (g : (Fin m → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ HasMvPolyGrowth g ∧
    ∀ j : Fin m, HasMvPolyGrowth (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1))

theorem hasMvPolyGrowthDeriv_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowthDeriv g = (ContDiff ℝ 1 g ∧ HasMvPolyGrowth g ∧
      ∀ j : Fin m, HasMvPolyGrowth (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1))) := by
  unfold HasMvPolyGrowthDeriv; rfl

@[simp, grind =]
theorem hasMvPolyGrowthDeriv_iff {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowthDeriv g ↔ ContDiff ℝ 1 g ∧ HasMvPolyGrowth g ∧
      ∀ j : Fin m, HasMvPolyGrowth (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) := by
  unfold HasMvPolyGrowthDeriv; exact Iff.rfl

theorem HasMvPolyGrowthDeriv.contDiff {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) : ContDiff ℝ 1 g := hg.1

theorem HasMvPolyGrowthDeriv.hasMvPolyGrowth {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) : HasMvPolyGrowth g := hg.2.1

theorem HasMvPolyGrowthDeriv.partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) (j : Fin m) :
    HasMvPolyGrowth (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) := hg.2.2 j

private lemma fderiv_add_single {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin m) :
    (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ f y + g y) x (Pi.single j 1)) =
      fun x ↦ fderiv ℝ f x (Pi.single j 1) + fderiv ℝ g x (Pi.single j 1) :=
  funext fun x ↦ by rw [fderiv_fun_add (hf x) (hg x), add_apply]

private lemma fderiv_neg_single {m : ℕ} (g : (Fin m → ℝ) → ℝ) (j : Fin m) :
    (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ -g y) x (Pi.single j 1)) =
      fun x ↦ -(fderiv ℝ g x (Pi.single j 1)) :=
  funext fun x ↦ by rw [fderiv_fun_neg, neg_apply]

private lemma fderiv_const_mul_single {m : ℕ} (c : ℝ) {g : (Fin m → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (j : Fin m) :
    (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ c * g y) x (Pi.single j 1)) =
      fun x ↦ c * fderiv ℝ g x (Pi.single j 1) :=
  funext fun x ↦ by rw [fderiv_const_mul (hg x), smul_apply, smul_eq_mul]

private lemma fderiv_mul_single {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin m) :
    (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ f y * g y) x (Pi.single j 1)) =
      fun x ↦ f x * fderiv ℝ g x (Pi.single j 1) + g x * fderiv ℝ f x (Pi.single j 1) :=
  funext fun x ↦ by
    rw [fderiv_fun_mul (hf x) (hg x), add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Constant functions satisfy `HasMvPolyGrowthDeriv`. -/
theorem hasMvPolyGrowthDeriv_const {m : ℕ} (c : ℝ) :
    HasMvPolyGrowthDeriv (fun _ : Fin m → ℝ ↦ c) :=
  ⟨contDiff_const, hasMvPolyGrowth_const c, fun _ ↦ by
    simpa [fderiv_const] using hasMvPolyGrowth_zero⟩

/-- Sum of two functions with `HasMvPolyGrowthDeriv` satisfies `HasMvPolyGrowthDeriv`. -/
theorem HasMvPolyGrowthDeriv.add {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv f) (hg : HasMvPolyGrowthDeriv g) :
    HasMvPolyGrowthDeriv (fun x ↦ f x + g x) :=
  ⟨hf.contDiff.add hg.contDiff, hf.hasMvPolyGrowth.add hg.hasMvPolyGrowth, fun j ↦ by
    rw [fderiv_add_single (hf.contDiff.differentiable one_ne_zero)
      (hg.contDiff.differentiable one_ne_zero) j]
    exact (hf.partial j).add (hg.partial j)⟩

/-- Negation preserves `HasMvPolyGrowthDeriv`. -/
theorem HasMvPolyGrowthDeriv.neg {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : HasMvPolyGrowthDeriv g) :
    HasMvPolyGrowthDeriv (fun x ↦ -g x) :=
  ⟨hg.contDiff.neg, hg.hasMvPolyGrowth.neg, fun j ↦ by
    rw [fderiv_neg_single]; exact (hg.partial j).neg⟩

/-- Difference of two functions with `HasMvPolyGrowthDeriv` satisfies `HasMvPolyGrowthDeriv`. -/
theorem HasMvPolyGrowthDeriv.sub {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv f) (hg : HasMvPolyGrowthDeriv g) :
    HasMvPolyGrowthDeriv (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `HasMvPolyGrowthDeriv`. -/
theorem HasMvPolyGrowthDeriv.const_mul {m : ℕ} (c : ℝ) {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) : HasMvPolyGrowthDeriv (fun x ↦ c * g x) :=
  ⟨contDiff_const.mul hg.contDiff, hg.hasMvPolyGrowth.const_mul c, fun j ↦ by
    rw [fderiv_const_mul_single c (hg.contDiff.differentiable one_ne_zero) j]
    exact (hg.partial j).const_mul c⟩

/-- Pointwise product preserves `HasMvPolyGrowthDeriv`. -/
theorem HasMvPolyGrowthDeriv.mul {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv f) (hg : HasMvPolyGrowthDeriv g) :
    HasMvPolyGrowthDeriv (fun x ↦ f x * g x) :=
  ⟨hf.contDiff.mul hg.contDiff, hf.hasMvPolyGrowth.mul hg.hasMvPolyGrowth, fun j ↦ by
    rw [fderiv_mul_single (hf.contDiff.differentiable one_ne_zero)
      (hg.contDiff.differentiable one_ne_zero) j]
    exact (hf.hasMvPolyGrowth.mul (hg.partial j)).add (hg.hasMvPolyGrowth.mul (hf.partial j))⟩

/-- `g : (Fin m → ℝ) → ℝ` is `C^2`, satisfies `HasMvPolyGrowthDeriv g`, and all second partial
derivatives `x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1)` have
multivariate polynomial growth. -/
def HasMvPolyGrowthDeriv2 {m : ℕ} (g : (Fin m → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ HasMvPolyGrowthDeriv g ∧
    ∀ j k : Fin m, HasMvPolyGrowth
      (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1))

theorem hasMvPolyGrowthDeriv2_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowthDeriv2 g = (ContDiff ℝ 2 g ∧ HasMvPolyGrowthDeriv g ∧
      ∀ j k : Fin m, HasMvPolyGrowth
        (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1))) :=
  by unfold HasMvPolyGrowthDeriv2; rfl

@[simp, grind =]
theorem hasMvPolyGrowthDeriv2_iff {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowthDeriv2 g ↔ ContDiff ℝ 2 g ∧ HasMvPolyGrowthDeriv g ∧
      ∀ j k : Fin m, HasMvPolyGrowth
        (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1)) :=
  by unfold HasMvPolyGrowthDeriv2; exact Iff.rfl

theorem HasMvPolyGrowthDeriv2.contDiff {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) : ContDiff ℝ 2 g := hg.1

theorem HasMvPolyGrowthDeriv2.hasMvPolyGrowthDeriv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) : HasMvPolyGrowthDeriv g := hg.2.1

theorem HasMvPolyGrowthDeriv2.hasMvPolyGrowth {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) : HasMvPolyGrowth g := hg.2.1.hasMvPolyGrowth

theorem HasMvPolyGrowthDeriv2.partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (j : Fin m) :
    HasMvPolyGrowth (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) := hg.2.1.partial j

theorem HasMvPolyGrowthDeriv2.second_partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (j k : Fin m) :
    HasMvPolyGrowth
      (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1)) :=
  hg.2.2 j k

/-- Each partial derivative of a `HasMvPolyGrowthDeriv2` function satisfies
`HasMvPolyGrowthDeriv`. -/
theorem HasMvPolyGrowthDeriv2.hasMvPolyGrowthDeriv_partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (j : Fin m) :
    HasMvPolyGrowthDeriv (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) :=
  ⟨(hg.contDiff.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const,
   hg.partial j, hg.second_partial j⟩

/-- Constant functions satisfy `HasMvPolyGrowthDeriv2`. -/
theorem hasMvPolyGrowthDeriv2_const {m : ℕ} (c : ℝ) :
    HasMvPolyGrowthDeriv2 (fun _ : Fin m → ℝ ↦ c) :=
  ⟨contDiff_const, hasMvPolyGrowthDeriv_const c, fun _ _ ↦ by
    simpa [fderiv_const] using hasMvPolyGrowth_zero⟩

/-- Sum of two functions with `HasMvPolyGrowthDeriv2` satisfies `HasMvPolyGrowthDeriv2`. -/
theorem HasMvPolyGrowthDeriv2.add {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv2 f) (hg : HasMvPolyGrowthDeriv2 g) :
    HasMvPolyGrowthDeriv2 (fun x ↦ f x + g x) :=
  ⟨hf.contDiff.add hg.contDiff, hf.hasMvPolyGrowthDeriv.add hg.hasMvPolyGrowthDeriv, fun j k ↦ by
    rw [fderiv_add_single (hf.hasMvPolyGrowthDeriv.contDiff.differentiable one_ne_zero)
      (hg.hasMvPolyGrowthDeriv.contDiff.differentiable one_ne_zero) j]
    exact ((hf.hasMvPolyGrowthDeriv_partial j).add (hg.hasMvPolyGrowthDeriv_partial j)).partial k⟩

/-- Negation preserves `HasMvPolyGrowthDeriv2`. -/
theorem HasMvPolyGrowthDeriv2.neg {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) : HasMvPolyGrowthDeriv2 (fun x ↦ -g x) :=
  ⟨hg.contDiff.neg, hg.hasMvPolyGrowthDeriv.neg, fun j k ↦ by
    rw [fderiv_neg_single]; exact (hg.hasMvPolyGrowthDeriv_partial j).neg.partial k⟩

/-- Difference of two functions with `HasMvPolyGrowthDeriv2` satisfies `HasMvPolyGrowthDeriv2`. -/
theorem HasMvPolyGrowthDeriv2.sub {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv2 f) (hg : HasMvPolyGrowthDeriv2 g) :
    HasMvPolyGrowthDeriv2 (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `HasMvPolyGrowthDeriv2`. -/
theorem HasMvPolyGrowthDeriv2.const_mul {m : ℕ} (c : ℝ) {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) : HasMvPolyGrowthDeriv2 (fun x ↦ c * g x) :=
  ⟨contDiff_const.mul hg.contDiff, hg.hasMvPolyGrowthDeriv.const_mul c, fun j k ↦ by
    rw [fderiv_const_mul_single c (hg.hasMvPolyGrowthDeriv.contDiff.differentiable one_ne_zero) j]
    exact ((hg.hasMvPolyGrowthDeriv_partial j).const_mul c).partial k⟩

/-- Pointwise product preserves `HasMvPolyGrowthDeriv2`. -/
theorem HasMvPolyGrowthDeriv2.mul {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv2 f) (hg : HasMvPolyGrowthDeriv2 g) :
    HasMvPolyGrowthDeriv2 (fun x ↦ f x * g x) :=
  ⟨hf.contDiff.mul hg.contDiff, hf.hasMvPolyGrowthDeriv.mul hg.hasMvPolyGrowthDeriv, fun j k ↦ by
    rw [fderiv_mul_single (hf.hasMvPolyGrowthDeriv.contDiff.differentiable one_ne_zero)
      (hg.hasMvPolyGrowthDeriv.contDiff.differentiable one_ne_zero) j]
    exact ((hf.hasMvPolyGrowthDeriv.mul (hg.hasMvPolyGrowthDeriv_partial j)).add
      (hg.hasMvPolyGrowthDeriv.mul (hf.hasMvPolyGrowthDeriv_partial j))).partial k⟩

/-- Any `C^2` function with uniformly bounded value, first partial derivatives, and second partial
derivatives satisfies `HasMvPolyGrowthDeriv2`. -/
theorem hasMvPolyGrowthDeriv2_of_bounded_derivs {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hC2 : ContDiff ℝ 2 g) {B₀ B₁ B₂ : ℝ}
    (hB₀ : ∀ x, |g x| ≤ B₀) (hB₁ : ∀ j x, |fderiv ℝ g x (Pi.single j 1)| ≤ B₁)
    (hB₂ : ∀ j k x,
      |fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1)| ≤ B₂) :
    HasMvPolyGrowthDeriv2 g :=
  ⟨hC2, ⟨hC2.of_le one_le_two, hasMvPolyGrowth_of_bdd hB₀, fun j ↦ hasMvPolyGrowth_of_bdd (hB₁ j)⟩,
    fun j k ↦ hasMvPolyGrowth_of_bdd (hB₂ j k)⟩

/-- Every multivariate polynomial satisfies `HasMvPolyGrowthDeriv`. -/
theorem hasMvPolyGrowthDeriv_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    HasMvPolyGrowthDeriv (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) := by
  refine ⟨(contDiff_eval_mvPolynomial P).of_le one_le_two, hasMvPolyGrowth_mvPolynomial P,
    fun j ↦ ?_⟩
  rw [show (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ MvPolynomial.eval y P) x (Pi.single j 1)) =
      fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv j P) from
    funext fun x ↦ fderiv_eval_mvPolynomial_single P x j]
  exact hasMvPolyGrowth_mvPolynomial (MvPolynomial.pderiv j P)

/-- Every multivariate polynomial satisfies `HasMvPolyGrowthDeriv2`. -/
theorem hasMvPolyGrowthDeriv2_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    HasMvPolyGrowthDeriv2 (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) := by
  refine ⟨contDiff_eval_mvPolynomial P, hasMvPolyGrowthDeriv_mvPolynomial P, fun j k ↦ ?_⟩
  have heq1 : (fun y : Fin m → ℝ ↦ fderiv ℝ (fun u ↦ MvPolynomial.eval u P) y (Pi.single j 1)) =
      fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv j P) :=
    funext fun y ↦ fderiv_eval_mvPolynomial_single P y j
  rw [show (fun x : Fin m → ℝ ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ MvPolynomial.eval u P) y (Pi.single j 1)) x
        (Pi.single k 1)) =
      fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv k (MvPolynomial.pderiv j P)) from
    funext fun x ↦ by
      rw [heq1]; exact fderiv_eval_mvPolynomial_single (MvPolynomial.pderiv j P) x k]
  exact hasMvPolyGrowth_mvPolynomial _

private lemma HasMvPolyGrowthDeriv.hasMvPolyGrowth_fderiv_opNorm {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) : HasMvPolyGrowth (fun x : Fin m → ℝ ↦ ‖fderiv ℝ g x‖) := by
  obtain ⟨C, hC, q, hq, hsum'⟩ := hasMvPolyGrowth_finset_sum Finset.univ
    (fun j x ↦ |fderiv ℝ g x (Pi.single j 1)|) fun j _ ↦ by
      obtain ⟨C, hC, q, hq, hj⟩ := hg.partial j
      exact ⟨C, hC, q, hq, fun x ↦ by simpa [abs_abs] using hj x⟩
  exact ⟨C, hC, q, hq, fun x ↦ by
    have hnn : 0 ≤ ∑ j : Fin m, |fderiv ℝ g x (Pi.single j 1)| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (fderiv_opNorm_le_sum_single g x).trans (by simpa [abs_of_nonneg hnn] using hsum' x)⟩

private lemma exists_poly_bound_ball_mulVec {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowth f) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    ∃ bound : (Fin m → ℝ) → ℝ, Integrable bound γ[m] ∧
      ∀ y' ∈ Metric.ball y 1, ∀ ξ : Fin m → ℝ, |f (y' + Λ *ᵥ ξ)| ≤ bound ξ := by
  obtain ⟨C, hC, q, hq, hf'⟩ := hf
  set L : ℝ := ∑ i : Fin m, ∑ j : Fin m, |Λ i j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Λ i j)
  set K : ℝ := 1 + (2 : ℝ) ^ q * ((‖y‖ + 1) ^ q + L ^ q + 1)
  let bound : (Fin m → ℝ) → ℝ := fun ξ ↦ C * (K * (1 + ‖ξ‖ ^ q))
  have hbound_pg : HasMvPolyGrowth bound := ⟨C * K, by positivity, q, hq, fun ξ ↦ by
    dsimp only [bound]
    rw [abs_of_nonneg (by positivity [Real.rpow_nonneg (norm_nonneg ξ) q]), mul_assoc]⟩
  refine ⟨bound, hbound_pg.integrable_pi_gaussianReal (by fun_prop), fun y' hy' ξ ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  have hy'_norm : ‖y'‖ ≤ ‖y‖ + 1 := by linarith [norm_sub_norm_le y' y]
  have hnorm : ‖y' + Λ *ᵥ ξ‖ ≤ (‖y‖ + 1) + L * ‖ξ‖ :=
    (norm_add_le y' (Λ *ᵥ ξ)).trans (by gcongr; exact mulVec_norm_le_sum_abs Λ ξ)
  calc |f (y' + Λ *ᵥ ξ)| ≤ C * (1 + ‖y' + Λ *ᵥ ξ‖ ^ q) := hf' (y' + Λ *ᵥ ξ)
    _ ≤ C * (1 + ((‖y‖ + 1) + L * ‖ξ‖) ^ q) := by gcongr
    _ ≤ bound ξ := mul_le_mul_of_nonneg_left
        (poly_shift_bound hq (by positivity) hL (norm_nonneg ξ)) hC.le

end PolyGrowth

/-! ### 2. Multivariate Gaussian Convolution (Weierstrass Transform) -/

section Convolution

/-- **Multivariate Gaussian convolution** (Weierstrass transform) of `g : (Fin m → ℝ) → ℝ` at
mean `y` with covariance square root `Λ`:
`(mvGaussianConv g y Λ) = ∫ ξ, g (y + Λ *ᵥ ξ) ∂γ[m]`. -/
def mvGaussianConv {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) ∂γ[m]

theorem mvGaussianConv_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv g y Λ = ∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) ∂γ[m] := by
  unfold mvGaussianConv; rfl

@[simp, grind =]
theorem mvGaussianConv_apply {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv g y Λ = ∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) ∂γ[m] := by
  unfold mvGaussianConv; rfl

/-- `mvGaussianConv g y Λ` coincides with the zeroth-order exact Fourier--Hermite coefficient
`Quadrature.exactFHCoeffA y Λ g`. -/
theorem mvGaussianConv_eq_exactFHCoeffA {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv g y Λ = Quadrature.exactFHCoeffA y Λ g := by
  rw [mvGaussianConv_apply, Quadrature.exactFHCoeffA_apply]

/-- Pushforward representation of `mvGaussianConv` as an expectation under
`multivariateGaussian (WithLp.toLp 2 y) (Λ * Λᵀ)` on `EuclideanSpace ℝ (Fin m)`. -/
theorem mvGaussianConv_eq_integral_multivariateGaussian {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : Measurable g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv g y Λ =
      ∫ z : EuclideanSpace ℝ (Fin m), g z.ofLp
        ∂(multivariateGaussian (WithLp.toLp 2 y) (Λ * Λᵀ)) := by
  have hmap : γ[m].map (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (y + Λ *ᵥ ξ)) =
      multivariateGaussian (WithLp.toLp 2 y) (Λ * Λᵀ) := by
    have hcomp : (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (y + Λ *ᵥ ξ)) =
        (fun x : EuclideanSpace ℝ (Fin m) ↦ Λ.toEuclideanLin x + WithLp.toLp 2 y) ∘
          (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by
      ext ξ i; simp [Matrix.mulVec, dotProduct, add_comm]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one Λ
        (WithLp.toLp 2 y)]
    simp
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ g z.ofLp) :=
    hg.comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable
  rw [mvGaussianConv_apply, ← hmap, integral_map (by fun_prop) hmeas.aestronglyMeasurable]

/-- At zero scale matrix `Λ = 0`, `mvGaussianConv g y 0` evaluates to `g y`. -/
theorem mvGaussianConv_zero {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) :
    mvGaussianConv g y 0 = g y := by simp [mvGaussianConv_apply, integral_const]

/-- `mvGaussianConv` preserves constants. -/
theorem mvGaussianConv_const {m : ℕ} (c : ℝ) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv (fun _ : Fin m → ℝ ↦ c) y Λ = c := by
  simp [mvGaussianConv_apply, integral_const]

/-- Additivity of `mvGaussianConv` for continuous functions of multivariate polynomial growth. -/
theorem mvGaussianConv_add {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hc₁ : Continuous g₁) (hg₁ : HasMvPolyGrowth g₁)
    (hc₂ : Continuous g₂) (hg₂ : HasMvPolyGrowth g₂)
    (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv (fun x ↦ g₁ x + g₂ x) y Λ =
      mvGaussianConv g₁ y Λ + mvGaussianConv g₂ y Λ :=
  integral_add (hg₁.integrable_comp_affine hc₁ y Λ) (hg₂.integrable_comp_affine hc₂ y Λ)

/-- Linearity under subtraction for `mvGaussianConv`. -/
theorem mvGaussianConv_sub {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hc₁ : Continuous g₁) (hg₁ : HasMvPolyGrowth g₁)
    (hc₂ : Continuous g₂) (hg₂ : HasMvPolyGrowth g₂)
    (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv (fun x ↦ g₁ x - g₂ x) y Λ =
      mvGaussianConv g₁ y Λ - mvGaussianConv g₂ y Λ :=
  integral_sub (hg₁.integrable_comp_affine hc₁ y Λ) (hg₂.integrable_comp_affine hc₂ y Λ)

/-- Negation commutes with `mvGaussianConv`. -/
theorem mvGaussianConv_neg {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv (fun x ↦ -g x) y Λ = -mvGaussianConv g y Λ := integral_neg _

/-- Scalar multiplication commutes with `mvGaussianConv`. -/
theorem mvGaussianConv_smul {m : ℕ} (c : ℝ) (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv (fun x ↦ c * g x) y Λ = c * mvGaussianConv g y Λ := integral_const_mul c _

/-- Pointwise congruence for `mvGaussianConv`. -/
theorem mvGaussianConv_congr {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ} (h : ∀ x, g₁ x = g₂ x)
    (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    mvGaussianConv g₁ y Λ = mvGaussianConv g₂ y Λ :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ h _)

/-- Gaussian smoothing preserves multivariate polynomial growth in the mean variable `y`. -/
theorem HasMvPolyGrowth.mvGaussianConv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg_pg : HasMvPolyGrowth g) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    HasMvPolyGrowth (fun y : Fin m → ℝ ↦ ProbabilityTheory.mvGaussianConv g y Λ) := by
  obtain ⟨C, hC, q, hq, hg'⟩ := (hasMvPolyGrowth_iff g).mp hg_pg
  set L : ℝ := ∑ i : Fin m, ∑ j : Fin m, |Λ i j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set M : ℝ := ∫ ξ : Fin m → ℝ, (1 + L ^ q * ‖ξ‖ ^ q) ∂γ[m]
  have hM_pg : HasMvPolyGrowth (fun ξ : Fin m → ℝ ↦ 1 + L ^ q * ‖ξ‖ ^ q) :=
    ⟨1 + L ^ q, by positivity, q, hq, fun ξ ↦ by
      have hξq := Real.rpow_nonneg (norm_nonneg ξ) q
      rw [abs_of_nonneg (by positivity)]; nlinarith [Real.rpow_nonneg hL q]⟩
  have hM_int : Integrable (fun ξ : Fin m → ℝ ↦ 1 + L ^ q * ‖ξ‖ ^ q) γ[m] :=
    hM_pg.integrable_pi_gaussianReal (by fun_prop)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (by
    simpa [integral_const] using integral_mono (integrable_const (1 : ℝ)) hM_int fun ξ ↦
      le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hL q)
        (Real.rpow_nonneg (norm_nonneg ξ) q)))
  set K : ℝ := (1 + (2 : ℝ) ^ q) * M
  refine ⟨C * K, mul_pos hC (mul_pos (by positivity) hM_pos), q, hq, fun y ↦ ?_⟩
  have hbound : ∀ ξ : Fin m → ℝ,
      |g (y + Λ *ᵥ ξ)| ≤ C * (1 + (2 : ℝ) ^ q) * (1 + ‖y‖ ^ q) * (1 + L ^ q * ‖ξ‖ ^ q) :=
    fun ξ ↦ by
    have hnorm : ‖y + Λ *ᵥ ξ‖ ≤ ‖y‖ + L * ‖ξ‖ :=
      (norm_add_le y (Λ *ᵥ ξ)).trans (by gcongr; exact mulVec_norm_le_sum_abs Λ ξ)
    have h2q := Real.rpow_nonneg zero_le_two q; have hyq := Real.rpow_nonneg (norm_nonneg y) q
    have hLq := Real.rpow_nonneg hL q; have hξq := Real.rpow_nonneg (norm_nonneg ξ) q
    have hprod_nn : 0 ≤ ‖y‖ ^ q * (L ^ q * ‖ξ‖ ^ q) := mul_nonneg hyq (mul_nonneg hLq hξq)
    have hpow : 1 + ‖y + Λ *ᵥ ξ‖ ^ q ≤
        (1 + (2 : ℝ) ^ q) * (1 + ‖y‖ ^ q) * (1 + L ^ q * ‖ξ‖ ^ q) :=
      calc 1 + ‖y + Λ *ᵥ ξ‖ ^ q ≤ 1 + (‖y‖ + L * ‖ξ‖) ^ q := by gcongr
        _ ≤ 1 + (2 : ℝ) ^ q * (‖y‖ ^ q + L ^ q * ‖ξ‖ ^ q) := by
            rw [← Real.mul_rpow hL (norm_nonneg ξ)]; gcongr
            exact add_rpow_le_two_rpow_mul (norm_nonneg y) (mul_nonneg hL (norm_nonneg ξ)) hq
        _ ≤ (1 + (2 : ℝ) ^ q) * (1 + ‖y‖ ^ q) * (1 + L ^ q * ‖ξ‖ ^ q) := by nlinarith
    exact (hg' _).trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by ring))
  calc |ProbabilityTheory.mvGaussianConv g y Λ|
      ≤ ∫ ξ : Fin m → ℝ, |g (y + Λ *ᵥ ξ)| ∂γ[m] := abs_integral_le_integral_abs
    _ ≤ ∫ ξ : Fin m → ℝ,
          C * (1 + (2 : ℝ) ^ q) * (1 + ‖y‖ ^ q) * (1 + L ^ q * ‖ξ‖ ^ q) ∂γ[m] :=
        integral_mono (hg_pg.integrable_comp_affine hcont y Λ).abs (hM_int.const_mul _) hbound
    _ = C * (1 + (2 : ℝ) ^ q) * (1 + ‖y‖ ^ q) * M := integral_const_mul _ _
    _ = (C * K) * (1 + ‖y‖ ^ q) := by dsimp only [K]; ring

/-- **Zero-covariance limit**: for any continuous function `g` with multivariate polynomial growth,
`mvGaussianConv g y Λ → g y` as `Λ → 0`. -/
theorem tendsto_mvGaussianConv_zero {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ) :
    Tendsto (fun Λ : Matrix (Fin m) (Fin m) ℝ ↦ mvGaussianConv g y Λ)
      (𝓝 (0 : Matrix (Fin m) (Fin m) ℝ)) (𝓝 (g y)) := by
  obtain ⟨C, hC, q, hq, hg'⟩ := hg
  set L₀ : ℝ := (m : ℝ) * (m : ℝ)
  set K : ℝ := 1 + (2 : ℝ) ^ q * (‖y‖ ^ q + L₀ ^ q + 1)
  let bound : (Fin m → ℝ) → ℝ := fun ξ ↦ C * (K * (1 + ‖ξ‖ ^ q))
  have hbound_pg : HasMvPolyGrowth bound := ⟨C * K, by positivity, q, hq, fun ξ ↦ by
    dsimp only [bound]
    rw [abs_of_nonneg (by positivity [Real.rpow_nonneg (norm_nonneg ξ) q]), mul_assoc]⟩
  have hbound_int : Integrable bound γ[m] := hbound_pg.integrable_pi_gaussianReal (by fun_prop)
  have hU_mem : {Λ : Matrix (Fin m) (Fin m) ℝ | ∀ i j, |Λ i j| < 1} ∈
      𝓝 (0 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [show {Λ : Matrix (Fin m) (Fin m) ℝ | ∀ i j, |Λ i j| < 1} = ⋂ i : Fin m, ⋂ j : Fin m,
        (fun Λ : Matrix (Fin m) (Fin m) ℝ ↦ Λ i j) ⁻¹' Metric.ball (0 : ℝ) 1 from by
      ext Λ; simp [Metric.mem_ball, dist_zero_right]]
    exact Filter.iInter_mem.mpr fun i ↦ Filter.iInter_mem.mpr fun j ↦
      ((continuous_apply_apply i j).continuousAt).preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℝ))
  have hlim : Tendsto (fun Λ : Matrix (Fin m) (Fin m) ℝ ↦ mvGaussianConv g y Λ)
      (𝓝 (0 : Matrix (Fin m) (Fin m) ℝ)) (𝓝 (∫ _ : Fin m → ℝ, g y ∂γ[m])) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun Λ ↦
        (hcont.comp (continuous_affine_mulVec y Λ)).aestronglyMeasurable
    · refine Filter.eventually_of_mem hU_mem fun Λ hΛ ↦ Filter.Eventually.of_forall fun ξ ↦ ?_
      have hΛ_sum : ∑ i : Fin m, ∑ j : Fin m, |Λ i j| ≤ L₀ :=
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hΛ i j).le).trans_eq
          (by simp [L₀])
      have hnorm : ‖y + Λ *ᵥ ξ‖ ≤ ‖y‖ + L₀ * ‖ξ‖ := (norm_add_le y (Λ *ᵥ ξ)).trans (by
        gcongr; exact (mulVec_norm_le_sum_abs Λ ξ).trans
          (mul_le_mul_of_nonneg_right hΛ_sum (norm_nonneg ξ)))
      rw [Real.norm_eq_abs]
      calc |g (y + Λ *ᵥ ξ)| ≤ C * (1 + ‖y + Λ *ᵥ ξ‖ ^ q) := hg' (y + Λ *ᵥ ξ)
        _ ≤ C * (1 + (‖y‖ + L₀ * ‖ξ‖) ^ q) := by gcongr
        _ ≤ bound ξ := mul_le_mul_of_nonneg_left
            (poly_shift_bound hq (norm_nonneg y) (by positivity) (norm_nonneg ξ)) hC.le
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      have hmul_cont : Continuous (fun Λ : Matrix (Fin m) (Fin m) ℝ ↦ y + Λ *ᵥ ξ) := by
        change Continuous (fun Λ : Matrix (Fin m) (Fin m) ℝ ↦
          fun i : Fin m ↦ y i + ∑ j : Fin m, Λ i j * ξ j)
        fun_prop
      simpa only [Function.comp_def, Matrix.zero_mulVec, add_zero] using
        (hcont.comp hmul_cont).tendsto 0
  simpa [integral_const] using hlim

end Convolution

/-! ### 3. Differentiation Under the Integral Sign -/

section Differentiation

/-- **Continuity of multivariate Gaussian smoothing**: for any continuous function `g` with
multivariate polynomial growth, `y ↦ mvGaussianConv g y Λ` is continuous on `Fin m → ℝ`. -/
theorem continuous_mvGaussianConv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun y : Fin m → ℝ ↦ mvGaussianConv g y Λ) := by
  rw [continuous_iff_continuousAt]; intro y
  obtain ⟨bound, hbound_int, hbound⟩ := exists_poly_bound_ball_mulVec hg y Λ
  refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun y' ↦
      (hcont.comp (continuous_affine_mulVec y' Λ)).aestronglyMeasurable
  · exact Filter.eventually_of_mem (Metric.ball_mem_nhds y zero_lt_one) fun y' hy' ↦
      Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hbound y' hy' ξ
  · exact Filter.Eventually.of_forall fun ξ ↦
      (hcont.comp (continuous_id.add continuous_const)).continuousAt

/-- **Differentiation under the integral sign**: for `HasMvPolyGrowthDeriv g`,
`y ↦ mvGaussianConv g y Λ` is Fréchet differentiable everywhere with derivative
`∫ ξ, fderiv ℝ g (y + Λ *ᵥ ξ) ∂γ[m]`. -/
theorem hasFDerivAt_mvGaussianConv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    HasFDerivAt (fun y' : Fin m → ℝ ↦ mvGaussianConv g y' Λ)
      (∫ ξ : Fin m → ℝ, fderiv ℝ g (y + Λ *ᵥ ξ) ∂γ[m]) y := by
  have hC1 : ContDiff ℝ 1 g := hg.contDiff
  obtain ⟨bound, hbound_int, hbound⟩ :=
    exists_poly_bound_ball_mulVec hg.hasMvPolyGrowth_fderiv_opNorm y Λ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y' ξ ↦ g (y' + Λ *ᵥ ξ)) (F' := fun y' ξ ↦ fderiv ℝ g (y' + Λ *ᵥ ξ))
    (Metric.ball_mem_nhds y zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun y' ↦
      (hC1.continuous.comp (continuous_affine_mulVec y' Λ)).aestronglyMeasurable
  · exact hg.hasMvPolyGrowth.integrable_comp_affine hC1.continuous y Λ
  · exact ((hC1.continuous_fderiv one_ne_zero).comp
      (continuous_affine_mulVec y Λ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ y' hy' ↦ by simpa only [abs_norm] using hbound y' hy' ξ
  · exact Filter.Eventually.of_forall fun ξ y' _ ↦ by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        ((hC1.differentiable one_ne_zero (y' + Λ *ᵥ ξ)).hasFDerivAt).comp y'
          ((hasFDerivAt_id y').add_const (Λ *ᵥ ξ))

/-- Directional Fréchet derivative of `y ↦ mvGaussianConv g y Λ`. -/
theorem fderiv_mvGaussianConv_apply {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    fderiv ℝ (fun y' : Fin m → ℝ ↦ mvGaussianConv g y' Λ) y v =
      ∫ ξ : Fin m → ℝ, fderiv ℝ g (y + Λ *ᵥ ξ) v ∂γ[m] := by
  rw [(hasFDerivAt_mvGaussianConv hg y Λ).fderiv]
  have hfderiv_cont : Continuous (fderiv ℝ g) := hg.contDiff.continuous_fderiv one_ne_zero
  have hint : Integrable (fun ξ : Fin m → ℝ ↦ fderiv ℝ g (y + Λ *ᵥ ξ)) γ[m] := by
    obtain ⟨C, hC, q, hq, hbound⟩ := hg.hasMvPolyGrowth_fderiv_opNorm.comp_affine y Λ
    have hdom : Integrable (fun ξ : Fin m → ℝ ↦ C * (2 + ∑ j : Fin m, |ξ j| ^ q)) γ[m] :=
      ((integrable_const (2 : ℝ)).add (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_coord_abs_rpow_gaussianPi j hq)).const_mul C
    refine hdom.mono' (hfderiv_cont.comp (continuous_affine_mulVec y Λ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    calc ‖fderiv ℝ g (y + Λ *ᵥ ξ)‖ ≤ C * (1 + ‖ξ‖ ^ q) := by simpa only [abs_norm] using hbound ξ
      _ ≤ C * (1 + (1 + ∑ j : Fin m, |ξ j| ^ q)) := by
          gcongr; exact pi_norm_rpow_le_one_add_sum ξ hq
      _ = C * (2 + ∑ j : Fin m, |ξ j| ^ q) := by ring
  exact ContinuousLinearMap.integral_apply hint v

/-- Partial derivatives commute with multivariate Gaussian convolution:
`∂_j (mvGaussianConv g · Λ) y = mvGaussianConv (∂_j g) y Λ`. -/
theorem partial_mvGaussianConv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    fderiv ℝ (fun y' : Fin m → ℝ ↦ mvGaussianConv g y' Λ) y (Pi.single j 1) =
      mvGaussianConv (fun z ↦ fderiv ℝ g z (Pi.single j 1)) y Λ :=
  fderiv_mvGaussianConv_apply hg y Λ (Pi.single j 1)

/-- Second partial derivatives commute with multivariate Gaussian convolution for
`HasMvPolyGrowthDeriv2 g`. -/
theorem second_partial_mvGaussianConv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (j k : Fin m) :
    fderiv ℝ (fun y' : Fin m → ℝ ↦
        fderiv ℝ (fun u : Fin m → ℝ ↦ mvGaussianConv g u Λ) y' (Pi.single j 1)) y
        (Pi.single k 1) =
      mvGaussianConv (fun z ↦
        fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) z (Pi.single k 1)) y Λ := by
  rw [show (fun y' : Fin m → ℝ ↦
      fderiv ℝ (fun u : Fin m → ℝ ↦ mvGaussianConv g u Λ) y' (Pi.single j 1)) =
      fun y' ↦ mvGaussianConv (fun z ↦ fderiv ℝ g z (Pi.single j 1)) y' Λ from
    funext fun y' ↦ partial_mvGaussianConv hg.hasMvPolyGrowthDeriv y' Λ j]
  exact partial_mvGaussianConv (hg.hasMvPolyGrowthDeriv_partial j) y Λ k

private lemma fderiv_mvGaussianConv_eq_sum {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : HasMvPolyGrowthDeriv f) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    fderiv ℝ (fun y' : Fin m → ℝ ↦ mvGaussianConv f y' Λ) = fun y' ↦ ∑ j : Fin m,
      (mvGaussianConv (fun z ↦ fderiv ℝ f z (Pi.single j 1)) y' Λ) •
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j) := by
  ext y' v; rw [fderiv_apply_eq_sum_single]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    partial_mvGaussianConv hf y' Λ]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- If `g` satisfies `HasMvPolyGrowthDeriv2 g`, then `y ↦ mvGaussianConv g y Λ` is `C^2`. -/
theorem contDiff_mvGaussianConv_two {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ 2 (fun y' : Fin m → ℝ ↦ mvGaussianConv g y' Λ) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun y' ↦ (hasFDerivAt_mvGaussianConv hg.hasMvPolyGrowthDeriv y' Λ).differentiableAt,
    by simp, ?_⟩
  rw [fderiv_mvGaussianConv_eq_sum hg.hasMvPolyGrowthDeriv Λ]
  refine ContDiff.sum (𝕜 := ℝ) (E := Fin m → ℝ) (F := (Fin m → ℝ) →L[ℝ] ℝ) fun j _ ↦ ?_
  have hgj := hg.hasMvPolyGrowthDeriv_partial j
  have hgj_c1 : ContDiff ℝ 1
      (fun y' : Fin m → ℝ ↦ mvGaussianConv (fun z ↦ fderiv ℝ g z (Pi.single j 1)) y' Λ) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun y' ↦ (hasFDerivAt_mvGaussianConv hgj y' Λ).differentiableAt, by simp, ?_⟩
    rw [fderiv_mvGaussianConv_eq_sum hgj Λ]
    refine ContDiff.sum (𝕜 := ℝ) (E := Fin m → ℝ) (F := (Fin m → ℝ) →L[ℝ] ℝ) fun k _ ↦ ?_
    rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_mvGaussianConv
      ((hgj.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hg.second_partial j k) Λ).smul continuous_const
  exact hgj_c1.smul contDiff_const

end Differentiation

/-! ### 4. Multivariate Gaussian Stein Integration by Parts & Taylor--Fourier--Hermite Matching -/

section SteinAndTaylor

/-- **Multivariate standard Gaussian Stein identity**: for `HasMvPolyGrowthDeriv φ` and any
coordinate `j : Fin m`, `∫ ξ, φ ξ * ξ j ∂γ[m] = ∫ ξ, fderiv ℝ φ ξ (Pi.single j 1) ∂γ[m]`. -/
theorem integral_mul_coord_gaussianPi {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : HasMvPolyGrowthDeriv φ) (j : Fin m) :
    ∫ ξ : Fin m → ℝ, φ ξ * ξ j ∂γ[m] =
      ∫ ξ : Fin m → ℝ, fderiv ℝ φ ξ (Pi.single j 1) ∂γ[m] := by
  let γ_rest : Measure ({i : Fin m // i ≠ j} → ℝ) :=
    Measure.pi fun _ : {i : Fin m // i ≠ j} ↦ gaussianReal (0 : ℝ) 1
  let he : (Fin m → ℝ) ≃ₜ ℝ × ({i : Fin m // i ≠ j} → ℝ) :=
    Homeomorph.piSplitAt j (fun _ : Fin m ↦ ℝ)
  have hmp : MeasurePreserving he γ[m] ((gaussianReal (0 : ℝ) 1).prod γ_rest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) j
  have hcont_φ : Continuous φ := hφ.contDiff.continuous
  have hcont_dφ : Continuous (fun ξ : Fin m → ℝ ↦ fderiv ℝ φ ξ (Pi.single j 1)) :=
    (hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_L : Integrable (fun ξ : Fin m → ℝ ↦ φ ξ * ξ j) γ[m] := by
    simpa using hφ.hasMvPolyGrowth.integrable_mul_coord_comp_affine hcont_φ 0 1 j
  have hint_R : Integrable (fun ξ : Fin m → ℝ ↦ fderiv ℝ φ ξ (Pi.single j 1)) γ[m] :=
    (hφ.partial j).integrable_pi_gaussianReal hcont_dφ.aestronglyMeasurable
  have he_symm_shift : ∀ (ξ' : {i : Fin m // i ≠ j} → ℝ) (t : ℝ),
      he.symm (t, ξ') = he.symm (0, ξ') + t • Pi.single j 1 := fun ξ' t ↦ by
    ext i; by_cases hij : i = j <;> simp [he, Homeomorph.piSplitAt, hij]
  have hsingle_norm : ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 := by
    rw [Pi.norm_def]
    refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)).trans_eq NNReal.coe_one
    by_cases hij : i = j <;> simp [hij]
  have h1d : ∀ ξ' : {i : Fin m // i ≠ j} → ℝ,
      (∫ t : ℝ, φ (he.symm (t, ξ')) * t ∂(gaussianReal (0 : ℝ) 1)) =
        ∫ t : ℝ, fderiv ℝ φ (he.symm (t, ξ')) (Pi.single j 1) ∂(gaussianReal (0 : ℝ) 1) := by
    intro ξ'
    let curve : ℝ → (Fin m → ℝ) := fun t ↦ he.symm (t, ξ')
    have hcurve_deriv : ∀ t : ℝ, HasDerivAt curve (Pi.single j 1) t := fun t ↦ by
      rw [show curve = fun s : ℝ ↦ he.symm (0, ξ') + s • Pi.single j 1 from
        funext (he_symm_shift ξ')]
      simpa using ((hasDerivAt_id t).smul_const (Pi.single j 1)).const_add (he.symm (0, ξ'))
    have hcomp_deriv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ φ (curve s)) (fderiv ℝ φ (curve t) (Pi.single j 1)) t := fun t ↦
      ((hφ.contDiff.differentiable one_ne_zero (curve t)).hasFDerivAt).comp_hasDerivAt t
        (hcurve_deriv t)
    have hderiv_eq : deriv (fun s : ℝ ↦ φ (curve s)) =
        fun t ↦ fderiv ℝ φ (curve t) (Pi.single j 1) := funext fun t ↦ (hcomp_deriv t).deriv
    have hcurve_growth : ∀ {ψ : (Fin m → ℝ) → ℝ}, Continuous ψ → HasMvPolyGrowth ψ →
        Integrable (fun t : ℝ ↦ ψ (curve t)) (gaussianReal (0 : ℝ) 1) := by
      intro ψ hψ_cont hψ_pg; obtain ⟨C, hC, q, hq, hψ'⟩ := hψ_pg
      set B : ℝ := ‖he.symm (0, ξ')‖; set K : ℝ := 1 + (2 : ℝ) ^ q * (B ^ q + 2)
      have hdom : Integrable (fun t : ℝ ↦ C * (K * (1 + |t| ^ q))) (gaussianReal (0 : ℝ) 1) :=
        (((integrable_const (1 : ℝ)).add
          (integrable_abs_rpow_gaussianReal hq)).const_mul K).const_mul C
      refine hdom.mono' (hψ_cont.comp (he.symm.continuous.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hcnorm : ‖curve t‖ ≤ B + |t| := by
        dsimp only [curve]; rw [he_symm_shift ξ' t]
        refine (norm_add_le _ _).trans ?_; gcongr
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg t) hsingle_norm
      rw [Real.norm_eq_abs]
      calc |ψ (curve t)| ≤ C * (1 + ‖curve t‖ ^ q) := hψ' (curve t)
        _ ≤ C * (1 + (B + 1 * |t|) ^ q) := by rw [one_mul]; gcongr
        _ ≤ C * (K * (1 + |t| ^ q)) := mul_le_mul_of_nonneg_left
            ((poly_shift_bound hq (norm_nonneg (he.symm (0, ξ'))) zero_le_one
              (abs_nonneg t)).trans_eq (by rw [Real.one_rpow]; ring)) hC.le
    have hmul_int : Integrable (fun t : ℝ ↦ t * φ (curve t)) (gaussianReal (0 : ℝ) 1) :=
      (hcurve_growth ((continuous_apply j).mul hcont_φ)
        ((hasMvPolyGrowth_coord j).mul hφ.hasMvPolyGrowth)).congr
        (Filter.Eventually.of_forall fun t ↦ by simp [curve, he, Homeomorph.piSplitAt])
    have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
      (fun s : ℝ ↦ φ (curve s)) (fun t ↦ (hcomp_deriv t).differentiableAt) hmul_int
      (by rw [hderiv_eq]; exact hcurve_growth hcont_dφ (hφ.partial j))
    rw [hderiv_eq] at hstein; dsimp only [curve] at hstein
    simpa only [mul_comm (φ (he.symm (_, ξ')))] using hstein
  have hint_prod_L : Integrable (fun p : ℝ × ({i : Fin m // i ≠ j} → ℝ) ↦
      φ (he.symm p) * he.symm p j) ((gaussianReal (0 : ℝ) 1).prod γ_rest) :=
    (hmp.integrable_comp_emb he.measurableEmbedding).mp
      (hint_L.congr (Filter.Eventually.of_forall fun ξ ↦ by simp))
  have hint_prod_R : Integrable (fun p : ℝ × ({i : Fin m // i ≠ j} → ℝ) ↦
      fderiv ℝ φ (he.symm p) (Pi.single j 1)) ((gaussianReal (0 : ℝ) 1).prod γ_rest) :=
    (hmp.integrable_comp_emb he.measurableEmbedding).mp
      (hint_R.congr (Filter.Eventually.of_forall fun ξ ↦ by simp))
  have hLHS : ∫ ξ : Fin m → ℝ, φ ξ * ξ j ∂γ[m] =
      ∫ ξ' : {i : Fin m // i ≠ j} → ℝ,
        (∫ t : ℝ, φ (he.symm (t, ξ')) * t ∂(gaussianReal (0 : ℝ) 1)) ∂γ_rest := by
    have h0L : ∫ ξ : Fin m → ℝ, φ ξ * ξ j ∂γ[m] =
        ∫ p : ℝ × _, φ (he.symm p) * he.symm p j ∂((gaussianReal (0 : ℝ) 1).prod γ_rest) := by
      rw [← hmp.integral_comp he.measurableEmbedding (fun p ↦ φ (he.symm p) * he.symm p j)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by simp)
    rw [h0L, integral_prod_symm _ hint_prod_L]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [he, Homeomorph.piSplitAt]))
  have hRHS : ∫ ξ : Fin m → ℝ, fderiv ℝ φ ξ (Pi.single j 1) ∂γ[m] =
      ∫ ξ' : {i : Fin m // i ≠ j} → ℝ,
        (∫ t : ℝ, fderiv ℝ φ (he.symm (t, ξ')) (Pi.single j 1)
          ∂(gaussianReal (0 : ℝ) 1)) ∂γ_rest := by
    have h0R : ∫ ξ : Fin m → ℝ, fderiv ℝ φ ξ (Pi.single j 1) ∂γ[m] =
        ∫ p : ℝ × _, fderiv ℝ φ (he.symm p) (Pi.single j 1)
          ∂((gaussianReal (0 : ℝ) 1).prod γ_rest) := by
      rw [← hmp.integral_comp he.measurableEmbedding
        (fun p ↦ fderiv ℝ φ (he.symm p) (Pi.single j 1))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by simp)
    rw [h0R, integral_prod_symm _ hint_prod_R]
  rw [hLHS, hRHS]; exact integral_congr_ae (Filter.Eventually.of_forall h1d)

private lemma fderiv_comp_affine_single {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) (j : Fin m) :
    fderiv ℝ (fun u : Fin m → ℝ ↦ f (y + Λ *ᵥ u)) ξ (Pi.single j 1) =
      ∑ l : Fin m, Λ l j * fderiv ℝ f (y + Λ *ᵥ ξ) (Pi.single l 1) := by
  let A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ).toContinuousLinearMap
  have hf_diff : HasFDerivAt f (fderiv ℝ f (y + Λ *ᵥ ξ)) (y + Λ *ᵥ ξ) :=
    (hf.differentiable one_ne_zero (y + Λ *ᵥ ξ)).hasFDerivAt
  have ha_diff : HasFDerivAt (fun u : Fin m → ℝ ↦ y + Λ *ᵥ u) A ξ := (A.hasFDerivAt).const_add y
  rw [show fderiv ℝ (fun u : Fin m → ℝ ↦ f (y + Λ *ᵥ u)) ξ =
      fderiv ℝ (f ∘ fun u ↦ y + Λ *ᵥ u) ξ from rfl,
    (hf_diff.comp ξ ha_diff).fderiv, ContinuousLinearMap.comp_apply]
  have hcol : A (Pi.single j 1) = ∑ l : Fin m, Λ l j • Pi.single l 1 := by
    ext l; simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [hcol, map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]

private lemma hasMvPolyGrowthDeriv_comp_affine {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    HasMvPolyGrowthDeriv (fun ξ : Fin m → ℝ ↦ g (y + Λ *ᵥ ξ)) := by
  let A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ).toContinuousLinearMap
  refine ⟨hg.contDiff.comp (contDiff_const.add A.contDiff),
    hg.hasMvPolyGrowth.comp_affine y Λ, fun j ↦ ?_⟩
  rw [show (fun ξ : Fin m → ℝ ↦
      fderiv ℝ (fun u : Fin m → ℝ ↦ g (y + Λ *ᵥ u)) ξ (Pi.single j 1)) =
      fun ξ ↦ ∑ l : Fin m, Λ l j * fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single l 1) from
    funext fun ξ ↦ fderiv_comp_affine_single hg.contDiff y Λ ξ j]
  exact hasMvPolyGrowth_finset_sum Finset.univ
    (fun l ξ ↦ Λ l j * fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single l 1)) fun l _ ↦
      ((hg.partial l).comp_affine y Λ).const_mul (Λ l j)

/-- **First-order multivariate Stein identity**: for `HasMvPolyGrowthDeriv g`, the first-order
Fourier--Hermite vector coefficient `exactFHCoeffB y Λ g` equals
`Λᵀ *ᵥ ∇_y (mvGaussianConv g y Λ)`. -/
theorem exactFHCoeffB_eq_mulVec_integral_grad {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    Quadrature.exactFHCoeffB y Λ g j =
      ∑ l : Fin m, Λ l j * mvGaussianConv (fun z ↦ fderiv ℝ g z (Pi.single l 1)) y Λ := by
  rw [Quadrature.exactFHCoeffB_apply,
    integral_mul_coord_gaussianPi (hasMvPolyGrowthDeriv_comp_affine hg y Λ) j]
  simp_rw [fderiv_comp_affine_single hg.contDiff y Λ _ j]
  have hint_l : ∀ l : Fin m, Integrable
      (fun ξ : Fin m → ℝ ↦ Λ l j * fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single l 1)) γ[m] := fun l ↦
    ((hg.partial l).integrable_comp_affine
      ((hg.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const) y Λ).const_mul
      (Λ l j)
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, mvGaussianConv_apply]

/-- **Second-order multivariate Stein identity**: for `HasMvPolyGrowthDeriv2 g`, the second-order
Fourier--Hermite matrix coefficient `exactFHCoeffC y Λ g` equals
`Λᵀ * H_y(mvGaussianConv g y Λ) * Λ`. -/
theorem exactFHCoeffC_eq_transpose_mul_hessian_mul {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (j k : Fin m) :
    Quadrature.exactFHCoeffC y Λ g j k =
      ∑ a : Fin m, ∑ b : Fin m, Λ a j * Λ b k *
        mvGaussianConv (fun z ↦
          fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single a 1)) z (Pi.single b 1)) y Λ := by
  let φ : (Fin m → ℝ) → ℝ := fun ξ ↦ g (y + Λ *ᵥ ξ)
  have hφ : HasMvPolyGrowthDeriv φ := hasMvPolyGrowthDeriv_comp_affine hg.hasMvPolyGrowthDeriv y Λ
  let ψ : (Fin m → ℝ) → ℝ := fun ξ ↦ φ ξ * ξ k
  have hψ_deriv : ∀ (i : Fin m) (ξ : Fin m → ℝ),
      fderiv ℝ ψ ξ (Pi.single i 1) =
        fderiv ℝ φ ξ (Pi.single i 1) * ξ k + φ ξ * (1 : Matrix (Fin m) (Fin m) ℝ) k i := by
    intro i ξ
    have h1 := (hφ.contDiff.differentiable one_ne_zero ξ).hasFDerivAt
    have h2 : HasFDerivAt (fun u : Fin m → ℝ ↦ u k)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) k) ξ :=
      hasFDerivAt_apply k ξ
    rw [(h1.fun_mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      Matrix.one_apply, Pi.single_apply]; ring
  have hψ : HasMvPolyGrowthDeriv ψ := by
    refine ⟨hφ.contDiff.mul ((contDiff_pi.mp contDiff_id k).of_le le_top),
      hφ.hasMvPolyGrowth.mul (hasMvPolyGrowth_coord k), fun i ↦ ?_⟩
    rw [show (fun ξ ↦ fderiv ℝ ψ ξ (Pi.single i 1)) = _ from funext (hψ_deriv i)]
    exact ((hφ.partial i).mul (hasMvPolyGrowth_coord k)).add
      (hφ.hasMvPolyGrowth.mul (hasMvPolyGrowth_const _))
  have hstep1 := integral_mul_coord_gaussianPi hψ j
  simp_rw [hψ_deriv j] at hstep1
  have hint_A : Integrable (fun ξ : Fin m → ℝ ↦ fderiv ℝ φ ξ (Pi.single j 1) * ξ k) γ[m] := by
    simpa using (hφ.partial j).integrable_mul_coord_comp_affine
      ((hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const) 0 1 k
  have hint_B : Integrable (fun ξ ↦ φ ξ * (1 : Matrix (Fin m) (Fin m) ℝ) k j) γ[m] :=
    (hφ.hasMvPolyGrowth.integrable_pi_gaussianReal
      hφ.contDiff.continuous.aestronglyMeasurable).mul_const _
  rw [integral_add hint_A hint_B] at hstep1
  have hstep1' : Quadrature.exactFHCoeffC y Λ g j k =
      ∫ ξ : Fin m → ℝ, fderiv ℝ φ ξ (Pi.single j 1) * ξ k ∂γ[m] := by
    rw [Quadrature.exactFHCoeffC_apply]
    have h1jk : (1 : Matrix (Fin m) (Fin m) ℝ) j k = (1 : Matrix (Fin m) (Fin m) ℝ) k j := by
      simp [Matrix.one_apply, eq_comm]
    have hint_L' : Integrable (fun ξ : Fin m → ℝ ↦ ψ ξ * ξ j) γ[m] :=
      (hψ.hasMvPolyGrowth.mul (hasMvPolyGrowth_coord j)).integrable_pi_gaussianReal
        ((hψ.contDiff.continuous.mul (continuous_apply j)).aestronglyMeasurable)
    have hsub_eq : (∫ ξ, φ ξ * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) ∂γ[m]) =
        (∫ ξ, ψ ξ * ξ j ∂γ[m]) - ∫ ξ, φ ξ * (1 : Matrix (Fin m) (Fin m) ℝ) k j ∂γ[m] :=
      (integral_sub hint_L' hint_B).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only [ψ]; rw [h1jk]; ring)) |>.symm
    rw [hsub_eq]; linarith
  rw [hstep1']
  have hφ_chain : ∀ ξ : Fin m → ℝ, fderiv ℝ φ ξ (Pi.single j 1) * ξ k =
      ∑ a : Fin m, Λ a j * fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single a 1) * ξ k := fun ξ ↦ by
    rw [fderiv_comp_affine_single hg.hasMvPolyGrowthDeriv.contDiff y Λ ξ j, Finset.sum_mul]
  simp_rw [hφ_chain]
  have hint_sum_a : ∀ a : Fin m, Integrable (fun ξ : Fin m → ℝ ↦
      Λ a j * fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single a 1) * ξ k) γ[m] := fun a ↦
    (((hg.partial a).integrable_mul_coord_comp_affine
      ((hg.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const) y Λ k).const_mul
      (Λ a j)).congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring)
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_sum_a a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (fun ξ : Fin m → ℝ ↦ Λ a j * fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single a 1) * ξ k) =
      fun ξ ↦ Λ a j * (fderiv ℝ g (y + Λ *ᵥ ξ) (Pi.single a 1) * ξ k) from
    funext fun ξ ↦ by ring, integral_const_mul]
  have hga_deriv := hg.hasMvPolyGrowthDeriv_partial a
  rw [integral_mul_coord_gaussianPi (hasMvPolyGrowthDeriv_comp_affine hga_deriv y Λ) k]
  simp_rw [fderiv_comp_affine_single hga_deriv.contDiff y Λ _ k]
  have hint_b : ∀ b : Fin m, Integrable (fun ξ : Fin m → ℝ ↦ Λ b k *
      fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single a 1)) (y + Λ *ᵥ ξ) (Pi.single b 1)) γ[m] :=
    fun b ↦ ((hg.second_partial a b).integrable_comp_affine
      ((hga_deriv.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      y Λ).const_mul (Λ b k)
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint_b b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul, mvGaussianConv_apply]; ring

/-- The coordinate Hessian matrix `H_y f = (∂_j ∂_k f(y))_{j, k}` of `f : (Fin m → ℝ) → ℝ`
at `y`. -/
def mvHessian {m : ℕ} (f : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (fun u ↦ fderiv ℝ f u (Pi.single j 1)) y (Pi.single k 1)

theorem mvHessian_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) :
    mvHessian f y =
      Matrix.of fun j k ↦ fderiv ℝ (fun u ↦ fderiv ℝ f u (Pi.single j 1)) y (Pi.single k 1) := by
  unfold mvHessian; rfl

@[simp, grind =]
theorem mvHessian_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) (j k : Fin m) :
    mvHessian f y j k = fderiv ℝ (fun u ↦ fderiv ℝ f u (Pi.single j 1)) y (Pi.single k 1) := by
  unfold mvHessian; rfl

/-- Second-order Fourier--Hermite quadratic surrogate around `(y, Λ)` evaluated at `y'` for an
invertible covariance factor `Λ` (`hΛ : IsUnit Λ.det`):
`a_G + ⟨b_G, Λ⁻¹ (y' - y)⟩ + (1/2) (Λ⁻¹ (y' - y))ᵀ C_G (Λ⁻¹ (y' - y))`. -/
def fhSecondOrderApprox {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) : ℝ :=
  let z := ((Matrix.nonsingInvUnit Λ hΛ)⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ).val *ᵥ (y' - y)
  Quadrature.exactFHCoeffA y Λ g +
    (∑ j : Fin m, Quadrature.exactFHCoeffB y Λ g j * z j) +
    (1 / 2 : ℝ) * ∑ j : Fin m, ∑ k : Fin m, z j * Quadrature.exactFHCoeffC y Λ g j k * z k

theorem fhSecondOrderApprox_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhSecondOrderApprox g y Λ hΛ y' =
      let z := ((Matrix.nonsingInvUnit Λ hΛ)⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ).val *ᵥ (y' - y)
      Quadrature.exactFHCoeffA y Λ g +
        (∑ j : Fin m, Quadrature.exactFHCoeffB y Λ g j * z j) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ k : Fin m,
          z j * Quadrature.exactFHCoeffC y Λ g j k * z k := by unfold fhSecondOrderApprox; rfl

@[simp, grind =]
theorem fhSecondOrderApprox_apply {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhSecondOrderApprox g y Λ hΛ y' =
      let z := Λ⁻¹ *ᵥ (y' - y)
      Quadrature.exactFHCoeffA y Λ g +
        (∑ j : Fin m, Quadrature.exactFHCoeffB y Λ g j * z j) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ k : Fin m,
          z j * Quadrature.exactFHCoeffC y Λ g j k * z k := by unfold fhSecondOrderApprox; rfl

/-- Centered Hermite-basis second-order Fourier--Hermite expansion around `(y, Λ)` evaluated at
`y'` for invertible `Λ` (`hΛ : IsUnit Λ.det`):
`fhSecondOrderApprox g y Λ hΛ y' - (1/2) tr(C_G)`. -/
def fhHermiteSecondOrderApprox {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) : ℝ :=
  fhSecondOrderApprox g y Λ hΛ y' - (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g)

theorem fhHermiteSecondOrderApprox_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhHermiteSecondOrderApprox g y Λ hΛ y' = fhSecondOrderApprox g y Λ hΛ y' -
      (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g) := by
  unfold fhHermiteSecondOrderApprox; rfl

@[simp, grind =]
theorem fhHermiteSecondOrderApprox_apply {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhHermiteSecondOrderApprox g y Λ hΛ y' = fhSecondOrderApprox g y Λ hΛ y' -
      (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g) := by
  unfold fhHermiteSecondOrderApprox; rfl

/-- Second-order Taylor expansion of `gbar : (Fin m → ℝ) → ℝ` around `y` evaluated at `y'`. -/
def taylorSecondOrderApprox {m : ℕ} (gbar : (Fin m → ℝ) → ℝ) (y y' : Fin m → ℝ) : ℝ :=
  gbar y +
    (∑ j : Fin m, fderiv ℝ gbar y (Pi.single j 1) * (y' j - y j)) +
    (1 / 2 : ℝ) * ∑ j : Fin m, ∑ k : Fin m,
      (y' j - y j) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single j 1)) y (Pi.single k 1) *
        (y' k - y k)

theorem taylorSecondOrderApprox_def {m : ℕ} (gbar : (Fin m → ℝ) → ℝ) (y y' : Fin m → ℝ) :
    taylorSecondOrderApprox gbar y y' = gbar y +
      (∑ j : Fin m, fderiv ℝ gbar y (Pi.single j 1) * (y' j - y j)) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ k : Fin m,
        (y' j - y j) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single j 1)) y (Pi.single k 1) *
          (y' k - y k) := by
  unfold taylorSecondOrderApprox; rfl

@[simp, grind =]
theorem taylorSecondOrderApprox_apply {m : ℕ} (gbar : (Fin m → ℝ) → ℝ) (y y' : Fin m → ℝ) :
    taylorSecondOrderApprox gbar y y' = gbar y +
      (∑ j : Fin m, fderiv ℝ gbar y (Pi.single j 1) * (y' j - y j)) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ k : Fin m,
        (y' j - y j) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single j 1)) y (Pi.single k 1) *
          (y' k - y k) := by
  unfold taylorSecondOrderApprox; rfl

/-- **Exact Second-Order Fourier--Hermite vs Taylor Matching Theorem**: when `Λ` is invertible
(`IsUnit Λ.det`) and `g` satisfies `HasMvPolyGrowthDeriv2 g`, `fhSecondOrderApprox g y Λ hΛ y'`
equals the second-order Taylor polynomial of `u ↦ mvGaussianConv g u Λ` around `y`
evaluated at `y'`. -/
theorem fhSecondOrderApprox_eq_taylor {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (y : Fin m → ℝ) {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhSecondOrderApprox g y Λ hΛ y' =
      taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' := by
  let gbar : (Fin m → ℝ) → ℝ := fun u ↦ mvGaussianConv g u Λ
  let z : Fin m → ℝ := Λ⁻¹ *ᵥ (y' - y)
  have hΛz : ∀ a : Fin m, ∑ j : Fin m, Λ a j * z j = y' a - y a := fun a ↦ by
    have hmul : Λ *ᵥ z = y' - y := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ hΛ, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hmul a
  have hB : ∑ j : Fin m, Quadrature.exactFHCoeffB y Λ g j * z j =
      ∑ a : Fin m, fderiv ℝ gbar y (Pi.single a 1) * (y' a - y a) := by
    simp_rw [exactFHCoeffB_eq_mulVec_integral_grad hg.hasMvPolyGrowthDeriv y Λ,
      ← partial_mvGaussianConv hg.hasMvPolyGrowthDeriv y Λ, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ∑ j : Fin m, Λ a j * fderiv ℝ gbar y (Pi.single a 1) * z j =
        fderiv ℝ gbar y (Pi.single a 1) * ∑ j : Fin m, Λ a j * z j from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hΛz a]
  let F : Fin m → Fin m → Fin m → Fin m → ℝ := fun j k a b ↦
    (Λ a j * z j) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
      (Λ b k * z k)
  have hC_term : ∀ j k : Fin m, z j * Quadrature.exactFHCoeffC y Λ g j k * z k =
      ∑ a : Fin m, ∑ b : Fin m, F j k a b := fun j k ↦ by
    rw [exactFHCoeffC_eq_transpose_mul_hessian_mul hg y Λ j k, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by
      dsimp only [F]; rw [← second_partial_mvGaussianConv hg y Λ a b]; ring
  have hC_swap : (∑ j : Fin m, ∑ k : Fin m, ∑ a : Fin m, ∑ b : Fin m, F j k a b) =
      ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin m, ∑ k : Fin m, F j k a b :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hC : ∑ j : Fin m, ∑ k : Fin m, z j * Quadrature.exactFHCoeffC y Λ g j k * z k =
      ∑ a : Fin m, ∑ b : Fin m,
        (y' a - y a) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
          (y' b - y b) := by
    simp_rw [hC_term]; rw [hC_swap]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    calc ∑ j : Fin m, ∑ k : Fin m, F j k a b
        = (∑ j : Fin m, Λ a j * z j) *
            fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
            (∑ k : Fin m, Λ b k * z k) := by
          have h1 : ∀ j : Fin m, ∑ k : Fin m, F j k a b = (Λ a j * z j) *
              fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
              (∑ k : Fin m, Λ b k * z k) := fun j ↦ by dsimp only [F]; rw [← Finset.mul_sum]
          simp_rw [h1, ← Finset.sum_mul]
      _ = (y' a - y a) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
            (y' b - y b) := by rw [hΛz a, hΛz b]
  rw [fhSecondOrderApprox_apply, taylorSecondOrderApprox_apply]
  dsimp only; rw [← mvGaussianConv_eq_exactFHCoeffA, hB, hC]

/-- **Centered Hermite vs Taylor Matching Theorem**: the centered Hermite-basis second-order
Fourier--Hermite expansion equals the second-order Taylor polynomial of `mvGaussianConv g · Λ`
minus `(1/2) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g)`. -/
theorem fhHermiteSecondOrderApprox_eq_taylor_sub_trace {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (y : Fin m → ℝ) {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhHermiteSecondOrderApprox g y Λ hΛ y' =
      taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' -
        (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g) := by
  rw [fhHermiteSecondOrderApprox_apply, fhSecondOrderApprox_eq_taylor hg y hΛ y']

/-- **Trace identity for the second-order Fourier--Hermite matrix**:
`tr(C_G) = tr(H_y(mvGaussianConv g · Λ) * (Λ * Λᵀ))` for every `Λ` (possibly singular). -/
theorem trace_exactFHCoeffC_eq_trace_hessian_mul_cov {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv2 g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.trace (Quadrature.exactFHCoeffC y Λ g) =
      Matrix.trace (mvHessian (fun u ↦ mvGaussianConv g u Λ) y * (Λ * Λᵀ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    mvHessian_apply, exactFHCoeffC_eq_transpose_mul_hessian_mul hg y Λ,
    ← second_partial_mvGaussianConv hg y Λ]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Concrete quadratic non-vacuity witness (`m = 1`, `g(x) = x₀²`, `y = 2`, `Λ = 3 I₁`, `y' = 5`):
verifies `fhSecondOrderApprox g y Λ hΛ y' = taylorSecondOrderApprox (mvGaussianConv g · Λ) y y'`,
`Matrix.trace (exactFHCoeffC y Λ g) = tr(H_y gbar (Λ Λᵀ))`, and
`fhHermiteSecondOrderApprox g y Λ hΛ y' = taylorSecondOrderApprox (mvGaussianConv g · Λ) y y' -
(1/2) tr(C_G)`. -/
theorem fhSecondOrderApprox_sq_witness :
    let g : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    let y : Fin 1 → ℝ := fun _ ↦ 2
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 3 • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let y' : Fin 1 → ℝ := fun _ ↦ 5
    HasMvPolyGrowthDeriv2 g ∧
      ∃ hΛ : IsUnit Λ.det,
        fhSecondOrderApprox g y Λ hΛ y' =
          taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' ∧
        Matrix.trace (Quadrature.exactFHCoeffC y Λ g) =
          Matrix.trace (mvHessian (fun u ↦ mvGaussianConv g u Λ) y * (Λ * Λᵀ)) ∧
        fhHermiteSecondOrderApprox g y Λ hΛ y' =
          taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' -
            (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g) := by
  intro g y Λ y'
  have hg : HasMvPolyGrowthDeriv2 g := by
    have h := hasMvPolyGrowthDeriv2_mvPolynomial (MvPolynomial.X (0 : Fin 1) ^ 2)
    rwa [show (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x (MvPolynomial.X 0 ^ 2)) = g by
      ext x; simp [g]] at h
  have hdet : IsUnit Λ.det := by
    rw [Matrix.det_fin_one]; simp only [Λ, Matrix.smul_apply, Matrix.one_apply_eq]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨hg, hdet, fhSecondOrderApprox_eq_taylor hg y hdet y',
    trace_exactFHCoeffC_eq_trace_hessian_mul_cov hg y Λ,
    fhHermiteSecondOrderApprox_eq_taylor_sub_trace hg y hdet y'⟩

end SteinAndTaylor

end ProbabilityTheory
