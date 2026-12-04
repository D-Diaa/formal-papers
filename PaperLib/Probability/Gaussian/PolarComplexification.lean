/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Malliavin.IsonormalChaos.PolynomialHypercontractivity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Polar Complexification and Real-Gaussian Complex Polynomial Hypercontractivity

This module develops polar averaging complexification and hypercontractive moment bounds (`q ≥ 2`)
for complex-valued multivariate polynomials evaluated on independent standard real Gaussians:

1. **Real and imaginary polynomial splitting**: decomposing a complex multivariate polynomial
   `P : MvPolynomial ι ℂ` into real and imaginary parts `mvPolyRe P` and `mvPolyIm P` with support
   and total-degree bounds.
2. **Polar averaging & intermediate-value rotation complexification**: proving the polar averaging
   identity over `[0, 2π]` and lifting any uniform `L^q`-to-`L²` bound on real linear projections
   `cos θ * (Z ω).re + sin θ * (Z ω).im` to the complex norm `‖Z ω‖` via IVT decorrelation and
   convexity of `t ↦ t ^ (q / 2)`.
3. **Complex polynomial hypercontractivity on real product Gaussians**: proving `L^p` membership
   and sharp `q ≥ 2` moment bounds for `MvPolynomial.eval (fun i ↦ (g i : ℂ)) P` under
   `Measure.pi (fun _ ↦ gaussianReal 0 1)` and arbitrary `HasLaw` pushforwards.

## Main declarations

* `ProbabilityTheory.mvPolyRe`, `ProbabilityTheory.mvPolyRe_def`, `ProbabilityTheory.mvPolyIm`,
  `ProbabilityTheory.mvPolyIm_def`, `ProbabilityTheory.coeff_mvPolyRe`,
  `ProbabilityTheory.coeff_mvPolyIm`, `ProbabilityTheory.support_mvPolyRe_subset`,
  `ProbabilityTheory.support_mvPolyIm_subset`, `ProbabilityTheory.totalDegree_mvPolyRe_le`,
  `ProbabilityTheory.totalDegree_mvPolyIm_le`, `ProbabilityTheory.eval_mvPolyRe`,
  `ProbabilityTheory.eval_mvPolyIm`.
* `ProbabilityTheory.intervalIntegral_abs_re_mul_cexp_rpow`,
  `ProbabilityTheory.intervalIntegral_abs_sin_rpow_eq_cos`,
  `ProbabilityTheory.intervalIntegral_abs_cos_rpow_pos`,
  `ProbabilityTheory.integral_norm_rpow_le_of_real_linear_combo`.
* `ProbabilityTheory.memLp_eval_real_pi_gaussianReal`,
  `ProbabilityTheory.pi_gaussianReal_complex_eval_rpow_le`,
  `ProbabilityTheory.pi_gaussianReal_complex_hypercontractivity_of_totalDegree_le`,
  `ProbabilityTheory.HasLaw.integral_norm_eval_rpow_le_of_totalDegree_le`,
  `ProbabilityTheory.HasLaw.complex_moment_le_of_totalDegree_le`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory MvPolynomial ProbabilityTheory Real
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma moment_one_div_le_of_rpow_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {d : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : 0 ≤ q - 1)
    (h : A ≤ (q - 1) ^ (q * (d : ℝ) / 2) * B ^ (q / 2)) :
    A ^ (1 / q) ≤ (q - 1) ^ ((d : ℝ) / 2) * B ^ (1 / 2 : ℝ) := by
  have hpow := Real.rpow_le_rpow hA h (one_div_nonneg.mpr hq.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hq1 _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hq1, ← Real.rpow_mul hB] at hpow
  refine hpow.trans_eq ?_
  congr 1
  · congr 1; field_simp [hq.ne']
  · congr 1; field_simp [hq.ne']

/-! ### 1. Real and Imaginary Polynomial Splitting -/

section RealImaginaryPolynomial

variable {ι : Type*}

/-- Real part of a complex multivariate polynomial, formed by taking the real part of every
coefficient. -/
def mvPolyRe (P : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).re

/-- Definitional formula for `mvPolyRe`. -/
theorem mvPolyRe_def (P : MvPolynomial ι ℂ) :
    mvPolyRe P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).re := by rfl

/-- Imaginary part of a complex multivariate polynomial, formed by taking the imaginary part of
every coefficient. -/
def mvPolyIm (P : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).im

/-- Definitional formula for `mvPolyIm`. -/
theorem mvPolyIm_def (P : MvPolynomial ι ℂ) :
    mvPolyIm P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).im := by rfl

/-- Coefficient formula for `mvPolyRe`. -/
@[simp, grind =]
theorem coeff_mvPolyRe (P : MvPolynomial ι ℂ) (s : ι →₀ ℕ) :
    (mvPolyRe P).coeff s = (P.coeff s).re := by
  classical
  rw [mvPolyRe_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hnot; exact (hnot hs).elim
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.notMem_support_iff.mp hs]
    · intro t ht; simp [ne_of_mem_of_not_mem ht hs]

/-- Coefficient formula for `mvPolyIm`. -/
@[simp, grind =]
theorem coeff_mvPolyIm (P : MvPolynomial ι ℂ) (s : ι →₀ ℕ) :
    (mvPolyIm P).coeff s = (P.coeff s).im := by
  classical
  rw [mvPolyIm_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hnot; exact (hnot hs).elim
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.notMem_support_iff.mp hs]
    · intro t ht; simp [ne_of_mem_of_not_mem ht hs]

/-- The support of `mvPolyRe P` is contained in the support of `P`. -/
theorem support_mvPolyRe_subset (P : MvPolynomial ι ℂ) :
    (mvPolyRe P).support ⊆ P.support := by
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs ⊢
  rw [coeff_mvPolyRe] at hs
  intro h0
  apply hs
  simp [h0]

/-- The support of `mvPolyIm P` is contained in the support of `P`. -/
theorem support_mvPolyIm_subset (P : MvPolynomial ι ℂ) :
    (mvPolyIm P).support ⊆ P.support := by
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs ⊢
  rw [coeff_mvPolyIm] at hs
  intro h0
  apply hs
  simp [h0]

/-- Taking the real part of coefficients does not increase total degree. -/
theorem totalDegree_mvPolyRe_le (P : MvPolynomial ι ℂ) :
    (mvPolyRe P).totalDegree ≤ P.totalDegree := by
  simp only [MvPolynomial.totalDegree]
  exact Finset.sup_mono (support_mvPolyRe_subset P)

/-- Taking the imaginary part of coefficients does not increase total degree. -/
theorem totalDegree_mvPolyIm_le (P : MvPolynomial ι ℂ) :
    (mvPolyIm P).totalDegree ≤ P.totalDegree := by
  simp only [MvPolynomial.totalDegree]
  exact Finset.sup_mono (support_mvPolyIm_subset P)

/-- Evaluation of `mvPolyRe P` at a real vector equals the real part of evaluating `P`. -/
@[simp, grind =]
theorem eval_mvPolyRe (x : ι → ℝ) (P : MvPolynomial ι ℂ) :
    MvPolynomial.eval x (mvPolyRe P) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) P).re := by
  rw [mvPolyRe_def, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (x i : ℂ) ^ e) =
      ((s.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    simp only [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Evaluation of `mvPolyIm P` at a real vector equals the imaginary part of evaluating `P`. -/
@[simp, grind =]
theorem eval_mvPolyIm (x : ι → ℝ) (P : MvPolynomial ι ℂ) :
    MvPolynomial.eval x (mvPolyIm P) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) P).im := by
  rw [mvPolyIm_def, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (x i : ℂ) ^ e) =
      ((s.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    simp only [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

end RealImaginaryPolynomial

/-! ### 2. Polar Averaging and Rotation Complexification -/

section PolarComplexification

private lemma re_mul_cexp_neg_I_mul_eq (z : ℂ) (θ : ℝ) :
    (z * Complex.exp (-Complex.I * θ)).re = Real.cos θ * z.re + Real.sin θ * z.im := by
  have hexp : (-Complex.I * (θ : ℂ)) = (((-θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg, Real.sin_neg]
  ring

private lemma abs_re_mul_cexp_le_norm (z : ℂ) (θ : ℝ) :
    |Real.cos θ * z.re + Real.sin θ * z.im| ≤ ‖z‖ := by
  rw [← re_mul_cexp_neg_I_mul_eq z θ]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, show (-Complex.I * (θ : ℂ)) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Polar averaging identity for any `w : ℂ` and `0 ≤ q`:
`∫ θ in 0..2*π, |(w * exp (-I * θ)).re| ^ q = ‖w‖ ^ q * ∫ θ in 0..2*π, |cos θ| ^ q`. -/
theorem intervalIntegral_abs_re_mul_cexp_rpow {q : ℝ} (_hq : 0 ≤ q) (w : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |(w * Complex.exp (-Complex.I * θ)).re| ^ q =
      ‖w‖ ^ q * ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  by_cases hw : w = 0
  · subst hw; simp [Real.zero_rpow hq0]
  · have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    let φ : ℝ := Complex.arg w
    have hre : ∀ θ : ℝ,
        (w * Complex.exp (-Complex.I * θ)).re = ‖w‖ * Real.cos (θ - φ) := fun θ ↦ by
      conv_lhs => rw [hw_eq]
      rw [mul_assoc, ← Complex.exp_add]
      have hexp_arg : (φ : ℂ) * Complex.I + -Complex.I * (θ : ℂ) =
          (((φ - θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      rw [← Real.cos_neg (φ - θ), neg_sub]
    have hfn : (fun θ : ℝ ↦ |(w * Complex.exp (-Complex.I * θ)).re| ^ q) =
        fun θ : ℝ ↦ ‖w‖ ^ q * |Real.cos (θ - φ)| ^ q := by
      ext θ
      rw [hre θ, abs_mul, abs_of_nonneg (norm_nonneg w),
        Real.mul_rpow (norm_nonneg w) (abs_nonneg _)]
    have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ| ^ q) (2 * Real.pi) := fun θ ↦ by
      simp [Real.cos_add_two_pi]
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun θ : ℝ ↦ |Real.cos θ| ^ q) φ,
      show 0 - φ = -φ by ring, show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring,
      hper.intervalIntegral_add_eq (-φ) 0, zero_add]

/-- On `[0, 2*π]`, `|sin θ| ^ q` and `|cos θ| ^ q` have the same integral. -/
theorem intervalIntegral_abs_sin_rpow_eq_cos (q : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| ^ q =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ q := by
  have hfn : (fun θ : ℝ ↦ |Real.sin θ| ^ q) =
      fun θ : ℝ ↦ |Real.cos (θ - Real.pi / 2)| ^ q := by
    ext θ; rw [Real.cos_sub_pi_div_two]
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ| ^ q) (2 * Real.pi) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  rw [hfn, intervalIntegral.integral_comp_sub_right (fun θ : ℝ ↦ |Real.cos θ| ^ q) (Real.pi / 2),
    show 0 - Real.pi / 2 = -(Real.pi / 2) by ring,
    show 2 * Real.pi - Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0, zero_add]

/-- Positivity of the polar normalization constant `∫ θ in 0..2*π, |cos θ| ^ q` for `0 ≤ q`. -/
theorem intervalIntegral_abs_cos_rpow_pos {q : ℝ} (hq : 0 ≤ q) :
    0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ q := by
  refine intervalIntegral.integral_pos Real.two_pi_pos ?_ (fun θ _ ↦ by positivity) ?_
  · exact ((Real.continuous_cos.abs).rpow_const fun _ ↦ Or.inr hq).continuousOn
  · exact ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simp⟩

/-- **Polar Averaging & IVT Rotation Complexification**:
for any `q ≥ 2` and any measurable `Z : Ω → ℂ` with finite `L²` and `L^q` moments, if every real
projection `ω ↦ cos θ * (Z ω).re + sin θ * (Z ω).im` satisfies an `L^q`-to-`L²` bound with
constant `K ≥ 0`, then `∫ ω, ‖Z ω‖ ^ q ∂μ ≤ K * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ^ (q / 2)`. -/
theorem integral_norm_rpow_le_of_real_linear_combo
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {Z : Ω → ℂ} (hZ_meas : AEStronglyMeasurable Z μ)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (hZq : Integrable (fun ω ↦ ‖Z ω‖ ^ q) μ)
    (hreal : ∀ θ : ℝ,
      ∫ ω, |Real.cos θ * (Z ω).re + Real.sin θ * (Z ω).im| ^ q ∂μ ≤
        K * (∫ ω, (Real.cos θ * (Z ω).re + Real.sin θ * (Z ω).im) ^ 2 ∂μ) ^ (q / 2)) :
    ∫ ω, ‖Z ω‖ ^ q ∂μ ≤ K * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hS_nn : 0 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hZ_ae : (fun ω ↦ ‖Z ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hZ2).mp hS0.symm
    have hZq_ae : (fun ω ↦ ‖Z ω‖ ^ q) =ᵐ[μ] 0 := hZ_ae.mono fun ω hω ↦ by
      have hn : ‖Z ω‖ = 0 := sq_eq_zero_iff.mp hω
      simp [hn, hq0.ne']
    rw [integral_congr_ae hZq_ae]
    change ∫ _, (0 : ℝ) ∂μ ≤ _
    rw [integral_zero, ← hS0, Real.zero_rpow (by linarith), mul_zero]
  · let U : Ω → ℝ := fun ω ↦ (Z ω).re
    let V : Ω → ℝ := fun ω ↦ (Z ω).im
    have hU_meas : AEStronglyMeasurable U μ :=
      Complex.continuous_re.comp_aestronglyMeasurable hZ_meas
    have hV_meas : AEStronglyMeasurable V μ :=
      Complex.continuous_im.comp_aestronglyMeasurable hZ_meas
    have hU2 : Integrable (fun ω ↦ U ω ^ 2) μ :=
      hZ2.mono' (hU_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg (V ω)])
    have hV2 : Integrable (fun ω ↦ V ω ^ 2) μ :=
      hZ2.mono' (hV_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg (U ω)])
    have hUV : Integrable (fun ω ↦ U ω * V ω) μ :=
      hZ2.mono' (hU_meas.mul hV_meas) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Complex.sq_norm, Complex.normSq_apply]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (U ω + V ω)],
          by nlinarith [sq_nonneg (U ω - V ω)]⟩)
    have hVmu : Integrable (fun ω ↦ V ω ^ 2 - U ω ^ 2) μ := hV2.sub hU2
    let Iuv : ℝ := ∫ ω, U ω * V ω ∂μ
    let Ivmu : ℝ := ∫ ω, V ω ^ 2 - U ω ^ 2 ∂μ
    let f : ℝ → ℝ := fun α ↦
      (Real.cos α ^ 2 - Real.sin α ^ 2) * Iuv + (Real.cos α * Real.sin α) * Ivmu
    have hf_eq : ∀ α : ℝ,
        f α = ∫ ω, (Real.cos α * U ω + Real.sin α * V ω) *
          (-Real.sin α * U ω + Real.cos α * V ω) ∂μ := fun α ↦ by
      have hpt : (fun ω ↦ (Real.cos α * U ω + Real.sin α * V ω) *
          (-Real.sin α * U ω + Real.cos α * V ω)) =
          fun ω ↦ (Real.cos α ^ 2 - Real.sin α ^ 2) * (U ω * V ω) +
            (Real.cos α * Real.sin α) * (V ω ^ 2 - U ω ^ 2) := by
        ext ω; ring
      have hi1 : Integrable (fun ω ↦ (Real.cos α ^ 2 - Real.sin α ^ 2) * (U ω * V ω)) μ :=
        hUV.const_mul _
      have hi2 : Integrable (fun ω ↦ (Real.cos α * Real.sin α) * (V ω ^ 2 - U ω ^ 2)) μ :=
        hVmu.const_mul _
      rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hf_cont : Continuous f := by fun_prop
    have hf0 : f 0 = Iuv := by simp [f]
    have hfpi2 : f (Real.pi / 2) = -Iuv := by simp [f]
    have hex_alpha : ∃ α₀ ∈ Set.Icc 0 (Real.pi / 2), f α₀ = 0 := by
      have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
      rcases le_total 0 Iuv with hI | hI
      · exact intermediate_value_Icc' hpi2 hf_cont.continuousOn ⟨by linarith, by linarith⟩
      · exact intermediate_value_Icc hpi2 hf_cont.continuousOn ⟨by linarith, by linarith⟩
    obtain ⟨α₀, _, hα₀⟩ := hex_alpha
    let A : Ω → ℝ := fun ω ↦ Real.cos α₀ * U ω + Real.sin α₀ * V ω
    let B : Ω → ℝ := fun ω ↦ -Real.sin α₀ * U ω + Real.cos α₀ * V ω
    have hA_meas : AEStronglyMeasurable A μ :=
      (hU_meas.const_mul _).add (hV_meas.const_mul _)
    have hB_meas : AEStronglyMeasurable B μ :=
      (hU_meas.const_mul _).add (hV_meas.const_mul _)
    have hA2 : Integrable (fun ω ↦ A ω ^ 2) μ :=
      hZ2.mono' (hA_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_mul_cexp_le_norm (Z ω) α₀) 2)
    have hB2 : Integrable (fun ω ↦ B ω ^ 2) μ :=
      hZ2.mono' (hB_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hB_eq : B ω = Real.cos (α₀ + Real.pi / 2) * U ω +
            Real.sin (α₀ + Real.pi / 2) * V ω := by
          simp [B, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        rw [hB_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_mul_cexp_le_norm (Z ω) _) 2)
    have hAB_int : Integrable (fun ω ↦ A ω * B ω) μ := by
      have hi1 : Integrable (fun ω ↦ (Real.cos α₀ ^ 2 - Real.sin α₀ ^ 2) * (U ω * V ω)) μ :=
        hUV.const_mul _
      have hi2 : Integrable (fun ω ↦ (Real.cos α₀ * Real.sin α₀) * (V ω ^ 2 - U ω ^ 2)) μ :=
        hVmu.const_mul _
      exact (hi1.add hi2).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply]; dsimp only [A, B]; ring)
    have hAB0 : ∫ ω, A ω * B ω ∂μ = 0 := by rw [← hf_eq α₀, hα₀]
    let lam1 : ℝ := ∫ ω, A ω ^ 2 ∂μ
    let lam2 : ℝ := ∫ ω, B ω ^ 2 ∂μ
    have hlam1 : 0 ≤ lam1 := integral_nonneg fun _ ↦ sq_nonneg _
    have hlam2 : 0 ≤ lam2 := integral_nonneg fun _ ↦ sq_nonneg _
    let S : ℝ := ∫ ω, ‖Z ω‖ ^ 2 ∂μ
    have hsum_lam : lam1 + lam2 = S := by
      rw [← integral_add hA2 hB2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [A, B, U, V]
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination (U ω ^ 2 + V ω ^ 2) * (Real.cos_sq_add_sin_sq α₀)
    have hW2_eq : ∀ θ : ℝ,
        ∫ ω, (Real.cos (θ + α₀) * U ω + Real.sin (θ + α₀) * V ω) ^ 2 ∂μ =
          lam1 * Real.cos θ ^ 2 + lam2 * Real.sin θ ^ 2 := fun θ ↦ by
      have hexp : (fun ω ↦ (Real.cos (θ + α₀) * U ω + Real.sin (θ + α₀) * V ω) ^ 2) =
          fun ω ↦ (Real.cos θ ^ 2 * A ω ^ 2 + 2 * Real.cos θ * Real.sin θ * (A ω * B ω)) +
            Real.sin θ ^ 2 * B ω ^ 2 := by
        ext ω; dsimp only [A, B]; rw [Real.cos_add, Real.sin_add]; ring
      have hi1 : Integrable (fun ω ↦ Real.cos θ ^ 2 * A ω ^ 2) μ := hA2.const_mul _
      have hi2 : Integrable (fun ω ↦ 2 * Real.cos θ * Real.sin θ * (A ω * B ω)) μ :=
        hAB_int.const_mul _
      have hi12 : Integrable (fun ω ↦ Real.cos θ ^ 2 * A ω ^ 2 +
          2 * Real.cos θ * Real.sin θ * (A ω * B ω)) μ := hi1.add hi2
      have hi3 : Integrable (fun ω ↦ Real.sin θ ^ 2 * B ω ^ 2) μ := hB2.const_mul _
      rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, hAB0]
      ring
    have hS_pow : S ^ (q / 2) = S ^ (q / 2 - 1) * S := by
      calc S ^ (q / 2) = S ^ ((q / 2 - 1) + 1) := by congr 1; ring
        _ = S ^ (q / 2 - 1) * S ^ (1 : ℝ) := Real.rpow_add hS_pos _ _
        _ = S ^ (q / 2 - 1) * S := by rw [Real.rpow_one]
    have hconv := convexOn_rpow (by linarith : (1 : ℝ) ≤ q / 2)
    have hpt_theta : ∀ θ : ℝ,
        ∫ ω, |Real.cos (θ + α₀) * U ω + Real.sin (θ + α₀) * V ω| ^ q ∂μ ≤
          K * S ^ (q / 2 - 1) *
            (lam1 * |Real.cos θ| ^ q + lam2 * |Real.sin θ| ^ q) := fun θ ↦ by
      have h1 := (hreal (θ + α₀)).trans_eq (by rw [hW2_eq θ])
      have h2 := hconv.2 (Set.mem_Ici.mpr (sq_nonneg (Real.cos θ)))
        (Set.mem_Ici.mpr (sq_nonneg (Real.sin θ)))
        (div_nonneg hlam1 hS_pos.le) (div_nonneg hlam2 hS_pos.le)
        (by rw [← add_div, hsum_lam, div_self hS_pos.ne'])
      simp only [smul_eq_mul] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hS_pos.le (q / 2))
      rw [← Real.mul_rpow hS_pos.le (add_nonneg (mul_nonneg (div_nonneg hlam1 hS_pos.le)
        (sq_nonneg _)) (mul_nonneg (div_nonneg hlam2 hS_pos.le) (sq_nonneg _)))] at hmul
      have hlhs_eq : S * (lam1 / S * Real.cos θ ^ 2 + lam2 / S * Real.sin θ ^ 2) =
          lam1 * Real.cos θ ^ 2 + lam2 * Real.sin θ ^ 2 := by
        calc S * (lam1 / S * Real.cos θ ^ 2 + lam2 / S * Real.sin θ ^ 2)
            = (S * (lam1 / S)) * Real.cos θ ^ 2 + (S * (lam2 / S)) * Real.sin θ ^ 2 := by ring
          _ = lam1 * Real.cos θ ^ 2 + lam2 * Real.sin θ ^ 2 := by
            rw [mul_div_cancel₀ _ hS_pos.ne', mul_div_cancel₀ _ hS_pos.ne']
      have hcos_pow : (Real.cos θ ^ 2) ^ (q / 2) = |Real.cos θ| ^ q := by
        rw [← sq_abs (Real.cos θ), ← Real.rpow_natCast |Real.cos θ| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      have hsin_pow : (Real.sin θ ^ 2) ^ (q / 2) = |Real.sin θ| ^ q := by
        rw [← sq_abs (Real.sin θ), ← Real.rpow_natCast |Real.sin θ| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      have hrhs_eq : S ^ (q / 2) * (lam1 / S * (Real.cos θ ^ 2) ^ (q / 2) +
          lam2 / S * (Real.sin θ ^ 2) ^ (q / 2)) =
          S ^ (q / 2 - 1) * (lam1 * |Real.cos θ| ^ q + lam2 * |Real.sin θ| ^ q) := by
        rw [hS_pow, hcos_pow, hsin_pow]
        calc S ^ (q / 2 - 1) * S * (lam1 / S * |Real.cos θ| ^ q + lam2 / S * |Real.sin θ| ^ q)
            = S ^ (q / 2 - 1) * ((S * (lam1 / S)) * |Real.cos θ| ^ q +
                (S * (lam2 / S)) * |Real.sin θ| ^ q) := by ring
          _ = S ^ (q / 2 - 1) * (lam1 * |Real.cos θ| ^ q + lam2 * |Real.sin θ| ^ q) := by
            rw [mul_div_cancel₀ _ hS_pos.ne', mul_div_cancel₀ _ hS_pos.ne']
      rw [hlhs_eq, hrhs_eq] at hmul
      exact h1.trans ((mul_le_mul_of_nonneg_left hmul hK).trans_eq (by ring))
    let F : ℝ → Ω → ℝ := fun θ ω ↦ |Real.cos (θ + α₀) * U ω + Real.sin (θ + α₀) * V ω| ^ q
    let ν : Measure ℝ := volume.restrict (Set.uIoc 0 (2 * Real.pi))
    have hν_fin : IsFiniteMeasure ν := ⟨by
      dsimp only [ν]
      rw [Measure.restrict_apply_univ, Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top⟩
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ) := by
      have hcos : AEStronglyMeasurable (fun p : ℝ × Ω ↦ Real.cos (p.1 + α₀)) (ν.prod μ) :=
        (Real.continuous_cos.measurable.comp (measurable_fst.add_const α₀)).aestronglyMeasurable
      have hsin : AEStronglyMeasurable (fun p : ℝ × Ω ↦ Real.sin (p.1 + α₀)) (ν.prod μ) :=
        (Real.continuous_sin.measurable.comp (measurable_fst.add_const α₀)).aestronglyMeasurable
      have hcomb : AEStronglyMeasurable
          (fun p : ℝ × Ω ↦ Real.cos (p.1 + α₀) * U p.2 + Real.sin (p.1 + α₀) * V p.2)
          (ν.prod μ) :=
        (hcos.mul hU_meas.comp_snd).add (hsin.mul hV_meas.comp_snd)
      exact (continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable hcomb
    have hF_int : Integrable (Function.uncurry F) (ν.prod μ) := by
      have hdom : Integrable (fun p : ℝ × Ω ↦ (1 : ℝ) * ‖Z p.2‖ ^ q) (ν.prod μ) :=
        (integrable_const (1 : ℝ)).mul_prod hZq
      refine hdom.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
      rcases p with ⟨θ, ω⟩
      simp only [Function.uncurry_apply_pair, F, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_re_mul_cexp_le_norm (Z ω) (θ + α₀)) hq0.le
    have hLHS_int : IntervalIntegrable (fun θ ↦ ∫ ω, F θ ω ∂μ) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      have hprod_int : Integrable (Function.uncurry F)
          ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μ) := by
        simpa only [ν, Set.uIoc_of_le Real.two_pi_pos.le] using hF_int
      exact hprod_int.integral_prod_left
    have hRHS_int : IntervalIntegrable
        (fun θ ↦ K * S ^ (q / 2 - 1) * (lam1 * |Real.cos θ| ^ q + lam2 * |Real.sin θ| ^ q))
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hc1 : Continuous (fun θ : ℝ ↦ |Real.cos θ| ^ q) :=
        Real.continuous_cos.abs.rpow_const fun _ ↦ Or.inr hq0.le
      have hc2 : Continuous (fun θ : ℝ ↦ |Real.sin θ| ^ q) :=
        Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr hq0.le
      exact ((hc1.const_mul lam1).add (hc2.const_mul lam2)).const_mul _
    have hint_mono :=
      intervalIntegral.integral_mono Real.two_pi_pos.le hLHS_int hRHS_int hpt_theta
    have hswap := intervalIntegral_integral_swap hF_int
    let cq : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ q
    have hcq_pos : 0 < cq := intervalIntegral_abs_cos_rpow_pos hq0.le
    have hLHS_eval : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ω, F θ ω ∂μ) =
        cq * ∫ ω, ‖Z ω‖ ^ q ∂μ := by
      rw [hswap]
      have hinner : (fun ω ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ω ∂volume) =
          fun ω ↦ cq * ‖Z ω‖ ^ q := by
        ext ω
        have hF_rw : (fun θ : ℝ ↦ F θ ω) = fun θ : ℝ ↦
            |((Z ω * Complex.exp (-Complex.I * α₀)) *
              Complex.exp (-Complex.I * θ)).re| ^ q := by
          ext θ
          dsimp only [F]
          rw [← re_mul_cexp_neg_I_mul_eq (Z ω) (θ + α₀), mul_assoc, ← Complex.exp_add]
          congr 3; push_cast; ring
        rw [hF_rw, intervalIntegral_abs_re_mul_cexp_rpow hq0.le, norm_mul,
          show (-Complex.I * (α₀ : ℂ)) = (((-α₀ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
      rw [hinner, integral_const_mul]
    have hRHS_eval : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        K * S ^ (q / 2 - 1) * (lam1 * |Real.cos θ| ^ q + lam2 * |Real.sin θ| ^ q)) =
        cq * (K * S ^ (q / 2)) := by
      have hc1 : IntervalIntegrable (fun θ : ℝ ↦ lam1 * |Real.cos θ| ^ q) volume 0
          (2 * Real.pi) :=
        ((Real.continuous_cos.abs.rpow_const fun _ ↦ Or.inr hq0.le).const_mul
          lam1).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun θ : ℝ ↦ lam2 * |Real.sin θ| ^ q) volume 0
          (2 * Real.pi) :=
        ((Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr hq0.le).const_mul
          lam2).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_abs_sin_rpow_eq_cos q]
      change K * S ^ (q / 2 - 1) * (lam1 * cq + lam2 * cq) = cq * (K * S ^ (q / 2))
      rw [hS_pow, ← add_mul, hsum_lam]
      ring
    rw [hLHS_eval, hRHS_eval] at hint_mono
    exact le_of_mul_le_mul_left hint_mono hcq_pos

end PolarComplexification

/-! ### 3. Complex Polynomial Hypercontractivity on Real Product Gaussians -/

section ComplexMvPolyGaussian

private lemma continuous_eval_real_complexMvPoly {ι : Type*} (P : MvPolynomial ι ℂ) :
    Continuous (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hfn : (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ))
        (MvPolynomial.monomial s c)) =
        fun g : ι → ℝ ↦ c * ∏ i ∈ s.support, (g i : ℂ) ^ (s i) := by
      ext g; simp [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]; fun_prop
  | add P Q hP hQ =>
    have hadd : (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) (P + Q)) =
        fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) P +
          MvPolynomial.eval (fun i ↦ (g i : ℂ)) Q := by
      ext g; simp [map_add]
    rw [hadd]; exact hP.add hQ

private lemma memLp_coord_ofReal_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun g : ι → ℝ ↦ (g i : ℂ)) p
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let μpi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)
  have hlaw : HasLaw (fun g : ι → ℝ ↦ g i) (gaussianReal 0 1) μpi :=
    (measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) i).hasLaw
  have hreal : MemLp (fun g : ι → ℝ ↦ g i) p μpi := hlaw.memLp_comp (memLp_id_gaussianReal' p hp)
  exact Complex.ofRealCLM.comp_memLp' hreal

/-- Every complex multivariate polynomial evaluated on independent standard real Gaussians lies
in `L^p` for every finite `p : ℝ≥0∞`. -/
theorem memLp_eval_real_pi_gaussianReal {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℂ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) P) p
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  classical
  let μpi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)
  change MemLp (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) P) p μpi
  have hpow : ∀ (i : ι) (k : ℕ) (r : ℝ≥0∞), r ≠ ∞ →
      MemLp (fun g : ι → ℝ ↦ (g i : ℂ) ^ k) r μpi := by
    intro i k
    induction k with
    | zero =>
      intro r _; simpa using (memLp_const (1 : ℂ) : MemLp (fun _ : ι → ℝ ↦ (1 : ℂ)) r μpi)
    | succ k ih =>
      intro r hr
      rcases eq_or_ne r 0 with rfl | _
      · exact memLp_zero_iff_aestronglyMeasurable.mpr
          ((Complex.continuous_ofReal.comp (continuous_apply i)).pow _).aestronglyMeasurable
      · have h2r : 2 * r ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hr
        have : ENNReal.HolderTriple (2 * r) (2 * r) r := ⟨by
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
        simpa [pow_succ'] using (memLp_coord_ofReal_pi_gaussianReal i h2r).fun_mul (ih (2 * r) h2r)
  have hprod : ∀ (S : Finset ι) (e : ι → ℕ) (r : ℝ≥0∞), r ≠ ∞ →
      MemLp (fun g : ι → ℝ ↦ ∏ i ∈ S, (g i : ℂ) ^ e i) r μpi := by
    intro S e
    induction S using Finset.induction with
    | empty =>
      intro r _; simpa using (memLp_const (1 : ℂ) : MemLp (fun _ : ι → ℝ ↦ (1 : ℂ)) r μpi)
    | @insert i S hi ih =>
      intro r hr
      rcases eq_or_ne r 0 with rfl | _
      · exact memLp_zero_iff_aestronglyMeasurable.mpr
          ((Finset.measurable_prod _ fun j _ ↦
            (Complex.continuous_ofReal.measurable.comp
              (measurable_pi_apply j)).pow_const _).aestronglyMeasurable)
      · have h2r : 2 * r ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hr
        have : ENNReal.HolderTriple (2 * r) (2 * r) r := ⟨by
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
        have hfn : (fun g : ι → ℝ ↦ ∏ j ∈ insert i S, (g j : ℂ) ^ e j) =
            fun g ↦ (g i : ℂ) ^ e i * ∏ j ∈ S, (g j : ℂ) ^ e j := by
          ext g; exact Finset.prod_insert hi
        rw [hfn]
        exact (hpow i (e i) (2 * r) h2r).fun_mul (ih (2 * r) h2r)
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hfn : (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ))
        (MvPolynomial.monomial s c)) =
        fun g : ι → ℝ ↦ c * ∏ i ∈ s.support, (g i : ℂ) ^ (s i) := by
      ext g; simp [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]
    exact (hprod s.support s p hp).const_mul c
  | add P Q hP hQ =>
    have hfn : (fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) (P + Q)) =
        fun g : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) P +
          MvPolynomial.eval (fun i ↦ (g i : ℂ)) Q := by
      ext g; simp [map_add]
    rw [hfn]; exact hP.add hQ

/-- **Complex Polynomial Moment Hypercontractivity on Real Product Gaussians** (power form):
for every complex multivariate polynomial `P : MvPolynomial ι ℂ` of total degree at most `d` and
every `q ≥ 2`,
`∫ g, ‖eval (fun i ↦ (g i : ℂ)) P‖ ^ q ≤ (q - 1) ^ (q * d / 2) * (∫ g, ‖...‖ ^ 2) ^ (q / 2)`. -/
theorem pi_gaussianReal_complex_eval_rpow_le {ι : Type*} [Fintype ι]
    {d : ℕ} {P : MvPolynomial ι ℂ} (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∫ g : ι → ℝ, ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ q
        ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) ≤
      (q - 1) ^ (q * (d : ℝ) / 2) *
        (∫ g : ι → ℝ, ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ 2
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))) ^ (q / 2) := by
  let μpi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)
  let Z : (ι → ℝ) → ℂ := fun g ↦ MvPolynomial.eval (fun i ↦ (g i : ℂ)) P
  have hq0 : 0 < q := by linarith
  have hq1_nn : 0 ≤ q - 1 := by linarith
  have hZ_meas : AEStronglyMeasurable Z μpi :=
    (continuous_eval_real_complexMvPoly P).aestronglyMeasurable
  have hZ2 : Integrable (fun g ↦ ‖Z g‖ ^ 2) μpi := by
    simpa only [Z, μpi, ENNReal.toReal_ofNat, Real.rpow_two] using
      (memLp_eval_real_pi_gaussianReal P (p := 2) (by simp)).integrable_norm_rpow
        (by norm_num) (by simp)
  have hZq : Integrable (fun g ↦ ‖Z g‖ ^ q) μpi := by
    have hmem := memLp_eval_real_pi_gaussianReal P (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top
    have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0)
      ENNReal.ofReal_ne_top
    simpa [Z, μpi, ENNReal.toReal_ofReal hq0.le] using hint
  refine integral_norm_rpow_le_of_real_linear_combo hZ_meas hq
    (Real.rpow_nonneg hq1_nn _) hZ2 hZq fun θ ↦ ?_
  let W : MvPolynomial ι ℝ := Real.cos θ • mvPolyRe P + Real.sin θ • mvPolyIm P
  have hW_deg : W.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simpa [MvPolynomial.totalDegree_C] using (totalDegree_mvPolyRe_le P).trans hdeg)
    · rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simpa [MvPolynomial.totalDegree_C] using (totalDegree_mvPolyIm_le P).trans hdeg)
  have hW_eval : ∀ g : ι → ℝ,
      Real.cos θ * (Z g).re + Real.sin θ * (Z g).im = MvPolynomial.eval g W := fun g ↦ by
    simp [W, Z, MvPolynomial.smul_eval, eval_mvPolyRe, eval_mvPolyIm]
  simp_rw [hW_eval]
  have hreal := pi_gaussianReal_hypercontractivity_of_totalDegree_le hW_deg hq
  have hLHS_nn : 0 ≤ ∫ x : ι → ℝ, |MvPolynomial.eval x W| ^ q ∂μpi :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hL2_nn : 0 ≤ ∫ x : ι → ℝ, |MvPolynomial.eval x W| ^ 2 ∂μpi :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hLHS_nn _) hreal hq0.le
  rw [← Real.rpow_mul hLHS_nn, one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hq1_nn _) (Real.rpow_nonneg hL2_nn _),
    ← Real.rpow_mul hq1_nn, ← Real.rpow_mul hL2_nn] at hpow
  refine hpow.trans_eq ?_
  congr 1
  · congr 1; ring
  · refine congrArg₂ (· ^ ·)
      (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ sq_abs _)) (by ring)

/-- **Complex Polynomial Moment Hypercontractivity on Real Product Gaussians** (`L^q`-norm form):
for every `P : MvPolynomial ι ℂ` with `P.totalDegree ≤ d` and `2 ≤ q`,
`(∫ g, ‖eval (fun i ↦ (g i : ℂ)) P‖ ^ q)^(1/q) ≤ (q - 1) ^ (d / 2) * (∫ g, ‖...‖ ^ 2)^(1/2)`. -/
theorem pi_gaussianReal_complex_hypercontractivity_of_totalDegree_le {ι : Type*} [Fintype ι]
    {d : ℕ} {P : MvPolynomial ι ℂ} (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ g : ι → ℝ, ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ q
        ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ g : ι → ℝ, ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ 2
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))) ^ (1 / 2 : ℝ) :=
  moment_one_div_le_of_rpow_le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith) (by linarith)
    (pi_gaussianReal_complex_eval_rpow_le hdeg hq)

/-- `HasLaw` pushforward of complex polynomial hypercontractivity (power form) for a standard
real Gaussian random vector `Z : Ω → ι → ℝ`. -/
theorem HasLaw.integral_norm_eval_rpow_le_of_totalDegree_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {Z : Ω → ι → ℝ}
    (hZ : HasLaw Z (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) μ)
    {d : ℕ} {P : MvPolynomial ι ℂ} (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, ‖MvPolynomial.eval (fun i ↦ (Z ω i : ℂ)) P‖ ^ q ∂μ ≤
      (q - 1) ^ (q * (d : ℝ) / 2) *
        (∫ ω, ‖MvPolynomial.eval (fun i ↦ (Z ω i : ℂ)) P‖ ^ 2 ∂μ) ^ (q / 2) := by
  have hmap (r : ℝ) (hr : 0 ≤ r) :
      (∫ ω, ‖MvPolynomial.eval (fun i ↦ (Z ω i : ℂ)) P‖ ^ r ∂μ) =
        ∫ g : ι → ℝ, ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ r
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    have hcont : Continuous (fun g : ι → ℝ ↦ ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ r) :=
      (continuous_eval_real_complexMvPoly P).norm.rpow_const fun _ ↦ Or.inr hr
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hcont.aestronglyMeasurable]
  have hq_eq := hmap q (by linarith)
  have h2_eq : (∫ ω, ‖MvPolynomial.eval (fun i ↦ (Z ω i : ℂ)) P‖ ^ 2 ∂μ) =
      ∫ g : ι → ℝ, ‖MvPolynomial.eval (fun i ↦ (g i : ℂ)) P‖ ^ 2
        ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    simpa only [Real.rpow_two] using hmap 2 (by norm_num)
  rw [hq_eq, h2_eq]
  exact pi_gaussianReal_complex_eval_rpow_le hdeg hq

/-- `HasLaw` pushforward of complex polynomial hypercontractivity (`L^q`-norm form) for a
standard real Gaussian random vector `Z : Ω → ι → ℝ`. -/
theorem HasLaw.complex_moment_le_of_totalDegree_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {Z : Ω → ι → ℝ}
    (hZ : HasLaw Z (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) μ)
    {d : ℕ} {P : MvPolynomial ι ℂ} (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, ‖MvPolynomial.eval (fun i ↦ (Z ω i : ℂ)) P‖ ^ q ∂μ) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ ω, ‖MvPolynomial.eval (fun i ↦ (Z ω i : ℂ)) P‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
  moment_one_div_le_of_rpow_le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith) (by linarith)
    (hZ.integral_norm_eval_rpow_le_of_totalDegree_le hdeg hq)

end ComplexMvPolyGaussian

end ProbabilityTheory
