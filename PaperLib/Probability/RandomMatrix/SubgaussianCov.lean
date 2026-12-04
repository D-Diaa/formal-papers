module

public import PaperLib.Probability.RandomMatrix.Serdobolskii
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Non-Asymptotic Operator-Norm Concentration for Sub-Gaussian Sample Covariance Matrices

This module proves non-asymptotic Euclidean operator-norm concentration bounds for empirical
sample covariance matrices of independent centered sub-Gaussian and multivariate Gaussian random
vectors (following R. Vershynin, *High-Dimensional Probability*, Theorem 4.7.1 and Exercise 4.4.3),
strictly under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialMGF_sq`,
  `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialMGF_sq_sub_integral`: the square of a
  $c$-sub-Gaussian random variable ($c > 0$) is $(8 c)$-sub-exponential, both uncentered and
  centered.
* `ProbabilityTheory.l2_opNorm_le_div_sup'_abs_inner_of_isCover_closedBall`,
  `ProbabilityTheory.l2_opNorm_le_two_mul_sup'_abs_inner_of_isCover_closedBall`: Hermitian matrix
  operator-norm discretization over an $\varepsilon$-net of the closed Euclidean unit ball
  ($\varepsilon < 1 / 2$) and its $\varepsilon = 1 / 4$ specialization.
* `ProbabilityTheory.integral_inner_sq_multivariateGaussian`,
  `ProbabilityTheory.isSubgaussianVec_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.isSubgaussianVec_of_multivariateGaussian`: second directional moment
  and sub-Gaussianity of centered multivariate Gaussian random vectors with variance proxy
  $\|S\|_{\mathrm{op}}$.
* `ProbabilityTheory.integral_inner_sq_eq_of_integral_vecMulVec_eq`: extraction of directional
  second moments $\mathbb{E}[\langle u, X \rangle^2] = \langle u, S u \rangle$ from matrix
  covariance identity $\mathbb{E}[X X^\top] = S$.
* `ProbabilityTheory.measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_isSubgaussianVec`,
  `ProbabilityTheory.measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_multivariateGaussian`:
  non-asymptotic operator-norm concentration for sample covariance matrices of independent
  sub-Gaussian and multivariate Gaussian vectors.
* `ProbabilityTheory.subgaussianCov_rademacher_finTwo_witness`,
  `ProbabilityTheory.subgaussianCov_gaussian_finTwo_witness`: concrete non-degenerate `Fin 2`
  Rademacher and multivariate Gaussian witnesses.
-/

public section

noncomputable section

open MeasureTheory Matrix Real TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal
  ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Squares of Sub-Gaussian Random Variables Are Sub-Exponential -/

section SubgaussianSquare

private lemma exp_le_one_add_add_sq_div_two_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hf_diff : ∀ t, HasDerivAt f (1 + t - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2 / 2) (1 + t) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      exact hlin.fun_add hsq
    exact h1.fun_sub (Real.hasDerivAt_exp t)
  have hanti : Antitone f := antitone_of_deriv_nonpos (fun t ↦ (hf_diff t).differentiableAt)
    fun t ↦ by
      rw [(hf_diff t).deriv]
      linarith [Real.add_one_le_exp t]
  have h0 : f 0 ≤ f x := hanti hx
  dsimp only [f] at h0
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, sub_self] at h0
  linarith

private lemma exp_le_one_add_add_sq_mul_exp_div_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 * Real.exp x := by
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 * Real.exp t - Real.exp t
  have hf_diff : ∀ t, HasDerivAt f (1 - Real.exp t * (1 - t - t ^ 2 / 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 * Real.exp u)
        (t * Real.exp t + t ^ 2 / 2 * Real.exp t) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      simpa using hsq.fun_mul (Real.hasDerivAt_exp t)
    convert (h1.fun_add h2).fun_sub (Real.hasDerivAt_exp t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_diff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_diff t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by
        rw [(hf_diff t).deriv]
        have h1 : 1 - t - t ^ 2 / 2 ≤ Real.exp (-t) := by
          have hadd := Real.add_one_le_exp (-t)
          nlinarith [sq_nonneg t]
        have h2 : Real.exp t * (1 - t - t ^ 2 / 2) ≤ 1 := by
          calc Real.exp t * (1 - t - t ^ 2 / 2)
              ≤ Real.exp t * Real.exp (-t) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
  have h0 : f 0 ≤ f x := hmono le_rfl hx hx
  dsimp only [f] at h0
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, zero_mul, sub_self] at h0
  linarith

private lemma sq_div_two_le_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 ≤ Real.exp u := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hf_diff : ∀ t, HasDerivAt f (Real.exp t - (1 + t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      exact hlin.fun_add hsq
    exact (Real.hasDerivAt_exp t).fun_sub h1
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_diff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_diff t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by
        rw [(hf_diff t).deriv]
        linarith [Real.add_one_le_exp t]
  have h0 : f 0 ≤ f u := hmono le_rfl hu hu
  dsimp only [f] at h0
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

private lemma exp_mul_sq_eq_lintegral_gaussianReal {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    ENNReal.ofReal (Real.exp (s * y ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (√(2 * s) * y * g)) ∂(gaussianReal 0 1) := by
  let u : ℝ := √(2 * s) * y
  have hint : Integrable (fun g : ℝ ↦ Real.exp (u * g)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal u
  have hmgf : ∫ g : ℝ, Real.exp (u * g) ∂(gaussianReal 0 1) = Real.exp (s * y ^ 2) := by
    have h1 : mgf id (gaussianReal 0 1) u = Real.exp (0 * u + (1 : ℝ≥0) * u ^ 2 / 2) := by
      simpa using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
    rw [mgf] at h1
    simp only [id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h1
    rw [h1]
    congr 1
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← hmgf, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun g ↦ (Real.exp_pos _).le)]

private lemma lintegral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (a * g ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((√(1 - 2 * a))⁻¹) := by
  have hb : 0 < 1 / 2 - a := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hfun : (fun g : ℝ ↦ gaussianPDF 0 1 g * ENNReal.ofReal (Real.exp (a * g ^ 2))) =
      fun g : ℝ ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * g ^ 2)) := by
    ext g
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 g)]
    congr 1
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, mul_assoc]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [Pi.mul_apply]
  rw [hfun]
  have hint : Integrable (fun g : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * g ^ 2))
      volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun g ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_pos _).le)]
  congr 1
  rw [integral_const_mul, integral_gaussian (1 / 2 - a)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h12 : 0 < 1 - 2 * a := by linarith
  have hfrac : Real.pi / (1 / 2 - a) = (2 * Real.pi) / (1 - 2 * a) := by field_simp
  rw [hfrac, Real.sqrt_div (by positivity)]
  have h1 : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 : √(1 - 2 * a) ≠ 0 := Real.sqrt_ne_zero'.mpr h12
  field_simp [h1, h2]

private lemma integrable_and_integral_exp_mul_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c P) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : 2 * (c : ℝ) * s < 1) :
    Integrable (fun ω ↦ Real.exp (s * Y ω ^ 2)) P ∧
      ∫ ω, Real.exp (s * Y ω ^ 2) ∂P ≤ (√(1 - 2 * (c : ℝ) * s))⁻¹ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hmeas_sq : AEMeasurable (fun ω ↦ Real.exp (s * Y ω ^ 2)) P :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_id.pow_const 2)))).comp_aemeasurable hY.aemeasurable
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun (ω : Ω) (g : ℝ) ↦ ENNReal.ofReal (Real.exp (√(2 * s) * Y ω * g)))
      (P.prod γ) := by
    have hY_fst : AEMeasurable (fun p : Ω × ℝ ↦ Y p.1) (P.prod γ) :=
      hY.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact ENNReal.measurable_ofReal.comp_aemeasurable <|
      Real.continuous_exp.measurable.comp_aemeasurable <|
        ((aemeasurable_const.mul hY_fst).mul measurable_snd.aemeasurable)
  have hlint_le :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y ω ^ 2)) ∂P ≤
        ENNReal.ofReal ((√(1 - 2 * (c : ℝ) * s))⁻¹) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y ω ^ 2)) ∂P
        = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp (√(2 * s) * Y ω * g)) ∂γ ∂P := by
          congr 1; ext ω; exact exp_mul_sq_eq_lintegral_gaussianReal hs0 (Y ω)
      _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp (√(2 * s) * Y ω * g)) ∂P ∂γ :=
          lintegral_lintegral_swap hmeas_prod
      _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp ((c : ℝ) * s * g ^ 2)) ∂γ := by
          refine lintegral_mono fun g ↦ ?_
          have hrew : (fun ω ↦ ENNReal.ofReal (Real.exp (√(2 * s) * Y ω * g))) =
              fun ω ↦ ENNReal.ofReal (Real.exp ((√(2 * s) * g) * Y ω)) := by
            ext ω; congr 2; ring
          rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (hY.integrable_exp_mul (√(2 * s) * g))
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc mgf Y P (√(2 * s) * g)
              ≤ Real.exp ((c : ℝ) * (√(2 * s) * g) ^ 2 / 2) := hY.mgf_le (√(2 * s) * g)
            _ = Real.exp ((c : ℝ) * s * g ^ 2) := by
                congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ = ENNReal.ofReal ((√(1 - 2 * (c : ℝ) * s))⁻¹) := by
          have ha : (c : ℝ) * s < 1 / 2 := by linarith
          simpa [mul_assoc] using lintegral_exp_mul_sq_gaussianReal ha
  have hfin : ∫⁻ ω, ‖Real.exp (s * Y ω ^ 2)‖ₑ ∂P < ⊤ := by
    have heq : (fun ω ↦ ‖Real.exp (s * Y ω ^ 2)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (s * Y ω ^ 2)) := by
      ext ω
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ Real.exp (s * Y ω ^ 2)) P :=
    ⟨hmeas_sq.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hlint_le

/-- The square of a $c$-sub-Gaussian random variable ($c > 0$) on a probability space is
sub-exponential with parameter $8 c$. -/
theorem HasSubgaussianMGF.hasSubexponentialMGF_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c P) (hc : 0 < c) :
    HasSubexponentialMGF (fun ω ↦ Y ω ^ 2) (8 * (c : ℝ)) P := by
  have hc' : (0 : ℝ) < c := mod_cast hc
  have hK_pos : 0 < 8 * (c : ℝ) := by positivity
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    have hmem2 : MemLp Y 2 P := hY.memLp 2
    exact ((memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hdom : Integrable (fun ω ↦ Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2)) P ∧
      ∫ ω, Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) ∂P ≤ 2 := by
    have hs0 : 0 ≤ 3 / (8 * (c : ℝ)) := by positivity
    have hs1 : 2 * (c : ℝ) * (3 / (8 * (c : ℝ))) < 1 := by
      have : 2 * (c : ℝ) * (3 / (8 * (c : ℝ))) = 3 / 4 := by field_simp [hc'.ne']; ring
      linarith
    obtain ⟨hi, hle⟩ := integrable_and_integral_exp_mul_sq_le hY hs0 hs1
    refine ⟨hi, hle.trans_eq ?_⟩
    have hsub : 1 - 2 * (c : ℝ) * (3 / (8 * (c : ℝ))) = (1 / 2 : ℝ) ^ 2 := by
      field_simp [hc'.ne']; ring
    rw [hsub, Real.sqrt_sq (by positivity)]
    norm_num
  let μ : ℝ := ∫ ω, Y ω ^ 2 ∂P
  have hint_exp : ∀ t : ℝ, |t| ≤ (8 * (c : ℝ))⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * (Y ω ^ 2 - μ))) P := fun t ht ↦ by
    have ht_le : t ≤ 3 / (8 * (c : ℝ)) := by
      have h1 : t ≤ (8 * (c : ℝ))⁻¹ := (le_abs_self t).trans ht
      have h2 : (8 * (c : ℝ))⁻¹ ≤ 3 / (8 * (c : ℝ)) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
      exact h1.trans h2
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * (Y ω ^ 2 - μ))) P :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        ((measurable_id.pow_const 2).sub measurable_const))).comp_aemeasurable
        hY.aemeasurable |>.aestronglyMeasurable
    refine Integrable.mono' (hdom.1.const_mul (Real.exp (-t * μ))) hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      show t * (Y ω ^ 2 - μ) = -t * μ + t * Y ω ^ 2 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_le (sq_nonneg (Y ω))))
      (Real.exp_pos _).le
  refine ⟨hK_pos, hY2_int, hint_exp, fun t ht ↦ ?_⟩
  have ht_le : t ≤ (8 * (c : ℝ))⁻¹ := (le_abs_self t).trans ht
  have hpt : ∀ ω, Real.exp (t * Y ω ^ 2) ≤
      1 + t * Y ω ^ 2 +
        16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) := fun ω ↦ by
    have hY4 : Y ω ^ 4 / 2 ≤ 16 * (c : ℝ) ^ 2 * Real.exp ((1 / (4 * (c : ℝ))) * Y ω ^ 2) := by
      have hsq := sq_div_two_le_exp_of_nonneg (u := (1 / (4 * (c : ℝ))) * Y ω ^ 2) (by positivity)
      have hlhs : ((1 / (4 * (c : ℝ))) * Y ω ^ 2) ^ 2 / 2 =
          (Y ω ^ 4 / 2) / (16 * (c : ℝ) ^ 2) := by field_simp [hc'.ne']; ring
      rw [hlhs, div_le_iff₀ (by positivity)] at hsq
      linarith
    rcases le_total 0 t with ht0 | ht0
    · have hexp := exp_le_one_add_add_sq_mul_exp_div_two_of_nonneg
        (x := t * Y ω ^ 2) (mul_nonneg ht0 (sq_nonneg _))
      have hterm : (t * Y ω ^ 2) ^ 2 / 2 * Real.exp (t * Y ω ^ 2) ≤
          16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) := by
        calc (t * Y ω ^ 2) ^ 2 / 2 * Real.exp (t * Y ω ^ 2)
            = t ^ 2 * ((Y ω ^ 4 / 2) * Real.exp (t * Y ω ^ 2)) := by ring
          _ ≤ t ^ 2 * ((16 * (c : ℝ) ^ 2 * Real.exp ((1 / (4 * (c : ℝ))) * Y ω ^ 2)) *
                Real.exp (t * Y ω ^ 2)) := by
              gcongr
          _ = 16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((1 / (4 * (c : ℝ)) + t) * Y ω ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ 16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) := by
              have hsum : 1 / (4 * (c : ℝ)) + t ≤ 3 / (8 * (c : ℝ)) := by
                have hinv : (8 * (c : ℝ))⁻¹ = 1 / (8 * (c : ℝ)) := inv_eq_one_div _
                have h3 : 1 / (4 * (c : ℝ)) + 1 / (8 * (c : ℝ)) = 3 / (8 * (c : ℝ)) := by
                  field_simp [hc'.ne']; ring
                linarith
              gcongr
      linarith
    · have hexp := exp_le_one_add_add_sq_div_two_of_nonpos
        (x := t * Y ω ^ 2) (mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _))
      have hterm : (t * Y ω ^ 2) ^ 2 / 2 ≤
          16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) := by
        calc (t * Y ω ^ 2) ^ 2 / 2
            = t ^ 2 * (Y ω ^ 4 / 2) := by ring
          _ ≤ t ^ 2 * (16 * (c : ℝ) ^ 2 * Real.exp ((1 / (4 * (c : ℝ))) * Y ω ^ 2)) := by
              gcongr
          _ = 16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((1 / (4 * (c : ℝ))) * Y ω ^ 2) := by ring
          _ ≤ 16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) := by
              have h14 : 1 / (4 * (c : ℝ)) ≤ 3 / (8 * (c : ℝ)) := by
                have : 1 / (4 * (c : ℝ)) = 2 / (8 * (c : ℝ)) := by field_simp [hc'.ne']; ring
                rw [this]
                exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
              gcongr
      linarith
  have hint_raw : Integrable (fun ω ↦ Real.exp (t * Y ω ^ 2)) P := by
    have h1 := (hint_exp t ht).const_mul (Real.exp (t * μ))
    refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have h12_int : Integrable (fun ω ↦ 1 + t * Y ω ^ 2) P :=
    (integrable_const (1 : ℝ)).add (hY2_int.const_mul t)
  have hint_rhs : Integrable (fun ω ↦ 1 + t * Y ω ^ 2 +
      16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2)) P :=
    h12_int.add (hdom.1.const_mul (16 * (c : ℝ) ^ 2 * t ^ 2))
  have hint_le : ∫ ω, Real.exp (t * Y ω ^ 2) ∂P ≤ 1 + t * μ + 32 * (c : ℝ) ^ 2 * t ^ 2 := by
    calc ∫ ω, Real.exp (t * Y ω ^ 2) ∂P
        ≤ ∫ ω, (1 + t * Y ω ^ 2 +
            16 * (c : ℝ) ^ 2 * t ^ 2 * Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2)) ∂P :=
          integral_mono hint_raw hint_rhs hpt
      _ = (∫ _ω, (1 : ℝ) ∂P) + t * (∫ ω, Y ω ^ 2 ∂P) +
            16 * (c : ℝ) ^ 2 * t ^ 2 * ∫ ω, Real.exp ((3 / (8 * (c : ℝ))) * Y ω ^ 2) ∂P := by
          rw [integral_add h12_int (hdom.1.const_mul _),
            integral_add (integrable_const (1 : ℝ)) (hY2_int.const_mul t),
            integral_const_mul, integral_const_mul]
      _ ≤ 1 + t * μ + 16 * (c : ℝ) ^ 2 * t ^ 2 * 2 := by
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, μ]
          gcongr; exact hdom.2
      _ = 1 + t * μ + 32 * (c : ℝ) ^ 2 * t ^ 2 := by ring
  have hmgf_eq : mgf (fun ω ↦ Y ω ^ 2 - μ) P t =
      Real.exp (-t * μ) * ∫ ω, Real.exp (t * Y ω ^ 2) ∂P := by
    rw [mgf, ← integral_const_mul]
    congr 1; ext ω
    rw [← Real.exp_add]; ring_nf
  rw [hmgf_eq]
  calc Real.exp (-t * μ) * ∫ ω, Real.exp (t * Y ω ^ 2) ∂P
      ≤ Real.exp (-t * μ) * (1 + t * μ + 32 * (c : ℝ) ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ ≤ Real.exp (-t * μ) * Real.exp (t * μ + 32 * (c : ℝ) ^ 2 * t ^ 2) := by
        gcongr
        have := Real.add_one_le_exp (t * μ + 32 * (c : ℝ) ^ 2 * t ^ 2)
        linarith
    _ = Real.exp (32 * (c : ℝ) ^ 2 * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((8 * (c : ℝ)) ^ 2 * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg ((c : ℝ) * t)]

/-- Centered square of a $c$-sub-Gaussian random variable ($c > 0$): $Y^2 - \mathbb{E}[Y^2]$ is
sub-exponential with parameter $8 c$. -/
theorem HasSubgaussianMGF.hasSubexponentialMGF_sq_sub_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c P) (hc : 0 < c) :
    HasSubexponentialMGF (fun ω ↦ Y ω ^ 2 - ∫ ω', Y ω' ^ 2 ∂P) (8 * (c : ℝ)) P :=
  (hY.hasSubexponentialMGF_sq hc).center

end SubgaussianSquare

/-! ### 2. Hermitian Matrix Operator Norm via $\varepsilon$-Net Discretization -/

section HermitianNet

/-- Hermitian matrix operator-norm discretization on an $\varepsilon$-net of the closed Euclidean
unit ball: if $M \in \mathbb{R}^{d \times d}$ is Hermitian and $N \subseteq \overline{B}(0, 1)$
is a nonempty finite $\varepsilon$-cover of $\overline{B}(0, 1)$ with $\varepsilon < 1 / 2$, then
$\|M\|_{\mathrm{op}} \le (1 - 2 \varepsilon)^{-1} \max_{u \in N} |\langle u, M u \rangle|$. -/
theorem l2_opNorm_le_div_sup'_abs_inner_of_isCover_closedBall {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hN : N.Nonempty)
    (hNsub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    (hcover : Metric.IsCover ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (N : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖M‖ ≤ N.sup' hN (fun u ↦ |⟪u, M.toEuclideanLin u⟫_ℝ|) / (1 - 2 * (ε : ℝ)) := by
  have h1 : 0 < 1 - 2 * (ε : ℝ) := by linarith
  rw [le_div_iff₀' h1]
  by_cases hM0 : ‖M‖ = 0
  · rw [hM0, mul_zero]
    obtain ⟨u₀, hu₀⟩ := hN
    exact (abs_nonneg _).trans (Finset.le_sup' (fun u ↦ |⟪u, M.toEuclideanLin u⟫_ℝ|) hu₀)
  · have hMpos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg M) (Ne.symm hM0)
    have hne : Nonempty (Fin d) := by
      by_contra h
      have : IsEmpty (Fin d) := not_nonempty_iff.mp h
      have hzero : M = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
      exact hM0 (by simp [hzero])
    have heig_norm : ‖M‖ = ‖hM.eigenvalues‖ := hM.l2_opNorm_eq_norm_eigenvalues
    rw [Pi.norm_def] at heig_norm
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin d)))
      Finset.univ_nonempty (fun j ↦ ‖hM.eigenvalues j‖₊)
    have hnorm_eq : ‖M‖ = |hM.eigenvalues i| := by
      rw [heig_norm, hi]
      simp [Real.norm_eq_abs]
    let x : EuclideanSpace ℝ (Fin d) := hM.eigenvectorBasis i
    have hx_norm : ‖x‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
    have hMx : M.toEuclideanLin x = hM.eigenvalues i • x := by
      ext j
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      have hv := congrFun (hM.mulVec_eigenvectorBasis i) j
      simpa [x, Matrix.mulVec, dotProduct] using hv
    have hx_quad : |⟪x, M.toEuclideanLin x⟫_ℝ| = ‖M‖ := by
      rw [hMx, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one,
        hnorm_eq]
    obtain ⟨u, hu_set, hxu⟩ := hcover.exists_norm_sub_le hx_ball
    have hu_mem : u ∈ N := Finset.mem_coe.mp hu_set
    have hu_norm : ‖u‖ ≤ 1 := by
      have := hNsub hu_set
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hdiff_id : ⟪x, M.toEuclideanLin x⟫_ℝ - ⟪u, M.toEuclideanLin u⟫_ℝ =
        ⟪x - u, M.toEuclideanLin x⟫_ℝ + ⟪u, M.toEuclideanLin (x - u)⟫_ℝ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    have h1_bound : |⟪x - u, M.toEuclideanLin x⟫_ℝ| ≤ (ε : ℝ) * ‖M‖ := by
      calc |⟪x - u, M.toEuclideanLin x⟫_ℝ|
          ≤ ‖x - u‖ * ‖M.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε : ℝ) * (‖M‖ * ‖x‖) :=
            mul_le_mul hxu (M.l2_opNorm_mulVec x) (norm_nonneg _) (NNReal.coe_nonneg ε)
        _ = (ε : ℝ) * ‖M‖ := by rw [hx_norm, mul_one]
    have h2_bound : |⟪u, M.toEuclideanLin (x - u)⟫_ℝ| ≤ (ε : ℝ) * ‖M‖ := by
      calc |⟪u, M.toEuclideanLin (x - u)⟫_ℝ|
          ≤ ‖u‖ * ‖M.toEuclideanLin (x - u)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖M‖ * ‖x - u‖) :=
            mul_le_mul hu_norm (M.l2_opNorm_mulVec (x - u)) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖M‖ * (ε : ℝ)) := by gcongr
        _ = (ε : ℝ) * ‖M‖ := by ring
    have hdiff_bound : ‖M‖ - |⟪u, M.toEuclideanLin u⟫_ℝ| ≤ 2 * (ε : ℝ) * ‖M‖ := by
      calc ‖M‖ - |⟪u, M.toEuclideanLin u⟫_ℝ|
          = |⟪x, M.toEuclideanLin x⟫_ℝ| - |⟪u, M.toEuclideanLin u⟫_ℝ| := by rw [hx_quad]
        _ ≤ |⟪x, M.toEuclideanLin x⟫_ℝ - ⟪u, M.toEuclideanLin u⟫_ℝ| :=
            abs_sub_abs_le_abs_sub _ _
        _ = |⟪x - u, M.toEuclideanLin x⟫_ℝ + ⟪u, M.toEuclideanLin (x - u)⟫_ℝ| := by
            rw [hdiff_id]
        _ ≤ |⟪x - u, M.toEuclideanLin x⟫_ℝ| + |⟪u, M.toEuclideanLin (x - u)⟫_ℝ| :=
            abs_add_le _ _
        _ ≤ (ε : ℝ) * ‖M‖ + (ε : ℝ) * ‖M‖ := add_le_add h1_bound h2_bound
        _ = 2 * (ε : ℝ) * ‖M‖ := by ring
    exact (show (1 - 2 * (ε : ℝ)) * ‖M‖ ≤ |⟪u, M.toEuclideanLin u⟫_ℝ| by linarith).trans
      (Finset.le_sup' (fun v ↦ |⟪v, M.toEuclideanLin v⟫_ℝ|) hu_mem)

/-- Quarter-net specialization ($\varepsilon = 1 / 4$) of
`l2_opNorm_le_div_sup'_abs_inner_of_isCover_closedBall`:
$\|M\|_{\mathrm{op}} \le 2 \max_{u \in N} |\langle u, M u \rangle|$. -/
theorem l2_opNorm_le_two_mul_sup'_abs_inner_of_isCover_closedBall {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hN : N.Nonempty)
    (hNsub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1)
    (hcover : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (N : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖M‖ ≤ 2 * N.sup' hN (fun u ↦ |⟪u, M.toEuclideanLin u⟫_ℝ|) := by
  have h := l2_opNorm_le_div_sup'_abs_inner_of_isCover_closedBall hM hN hNsub
    (ε := (1 / 4 : ℝ≥0)) (by norm_num) hcover
  have hden : (1 : ℝ) - 2 * ((1 / 4 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hden] at h
  linarith

end HermitianNet

/-! ### 3. Multivariate Gaussian Vectors Are Sub-Gaussian -/

section MultivariateGaussianSubgaussian

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    0 ≤ ⟪u, S.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg u.ofLp

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) : HasSubgaussianMGF Z v P where
  integrable_exp_mul t := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (P.map Z) := by
      rw [hZ.map_eq]; exact integrable_exp_mul_gaussianReal t
    exact (integrable_map_measure h1.aestronglyMeasurable hZ.aemeasurable).mp h1
  mgf_le t := by
    rw [mgf_gaussianReal hZ t]
    simp

private lemma hasLaw_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ)
      (gaussianReal 0
        (NNReal.mk ⟪u, S.toEuclideanLin u⟫_ℝ (inner_toEuclideanLin_nonneg_of_posSemidef hS u)))
      (multivariateGaussian 0 S) := by
  have hlaw_id : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian 0 S) := IsGaussian.hasGaussianLaw_id
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ u
  have hgauss : HasGaussianLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ)
      (multivariateGaussian 0 S) := by
    simpa [L, innerSL_apply_apply] using hlaw_id.map L
  have hmap := hgauss.map_eq_gaussianReal
  have hmean : ∫ x, ⟪u, x⟫_ℝ ∂(multivariateGaussian 0 S) = 0 := by
    have hint_id : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (multivariateGaussian 0 S) := hlaw_id.integrable
    have hzero : ∫ x : EuclideanSpace ℝ ι, x ∂(multivariateGaussian 0 S) = 0 :=
      integral_of_hasLaw_multivariateGaussian (hX := HasLaw.id)
    have := L.integral_comp_comm hint_id
    simpa [L, innerSL_apply_apply, hzero] using this
  have hvar : Var[fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ; multivariateGaussian 0 S] =
      ⟪u, S.toEuclideanLin u⟫_ℝ := by
    rw [← covariance_self (by fun_prop), inner_toEuclideanLin_eq_dotProduct_mulVec]
    have hcov := covariance_inner_matrix_multivariateGaussian
      (m := (0 : EuclideanSpace ℝ ι)) hS (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) u u
    simpa [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one] using hcov
  have hnn : Var[fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ; multivariateGaussian 0 S].toNNReal =
      NNReal.mk ⟪u, S.toEuclideanLin u⟫_ℝ (inner_toEuclideanLin_nonneg_of_posSemidef hS u) := by
    ext
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), hvar, NNReal.coe_mk]
  refine ⟨(continuous_const.inner continuous_id).measurable.aemeasurable, ?_⟩
  rw [hmap, hmean, hnn]

/-- The directional second moment of a centered multivariate Gaussian vector on
`EuclideanSpace ℝ ι` with positive-semidefinite covariance $S$ equals $\langle u, S u \rangle$. -/
theorem integral_inner_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    ∫ x, ⟪u, x⟫_ℝ ^ 2 ∂(multivariateGaussian 0 S) = ⟪u, S.toEuclideanLin u⟫_ℝ := by
  let v : ℝ≥0 := NNReal.mk ⟪u, S.toEuclideanLin u⟫_ℝ
    (inner_toEuclideanLin_nonneg_of_posSemidef hS u)
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ) (gaussianReal 0 v)
      (multivariateGaussian 0 S) := hasLaw_inner_multivariateGaussian hS u
  rw [show (∫ x, ⟪u, x⟫_ℝ ^ 2 ∂(multivariateGaussian 0 S)) =
      ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 v) from
    hlaw.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
  rw [integral_sq_gaussianReal]
  simp [v]

/-- A centered multivariate Gaussian distribution `multivariateGaussian 0 S` with
positive-semidefinite covariance $S$ is $\|S\|_{\mathrm{op}}$-sub-Gaussian. -/
theorem isSubgaussianVec_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    IsSubgaussianVec (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) ‖S‖₊
      (multivariateGaussian 0 S) := by
  rw [isSubgaussianVec_iff]
  intro u
  have hlaw := hasLaw_inner_multivariateGaussian hS u
  have hsub := hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hlaw
  refine hsub.mono ?_
  change ⟪u, S.toEuclideanLin u⟫_ℝ ≤ (‖u‖₊ ^ 2 * ‖S‖₊ : ℝ≥0)
  push_cast
  calc ⟪u, S.toEuclideanLin u⟫_ℝ
      ≤ ‖u‖ * ‖S.toEuclideanLin u‖ := real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖S‖ * ‖u‖) := mul_le_mul_of_nonneg_left (S.l2_opNorm_mulVec u) (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖S‖ := by ring

/-- `HasLaw` counterpart of `isSubgaussianVec_multivariateGaussian`: any random vector $X$ with
law `multivariateGaussian 0 S` ($S \succeq 0$) is $\|S\|_{\mathrm{op}}$-sub-Gaussian. -/
theorem HasLaw.isSubgaussianVec_of_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) :
    IsSubgaussianVec X ‖S‖₊ P := by
  rw [isSubgaussianVec_iff]
  intro u
  have h := (isSubgaussianVec_multivariateGaussian hS).hasSubgaussianMGF_inner u
  rw [← hX.map_eq] at h
  exact h.of_map hX.aemeasurable

end MultivariateGaussianSubgaussian

/-! ### 4. Sample Covariance Operator-Norm Concentration -/

section SampleCovarianceConcentration

private def quadFormCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun A ↦ ⟪u, A.toEuclideanLin u⟫_ℝ, fun _ _ ↦ by simp [map_add, inner_add_right]⟩,
      fun _ _ ↦ by simp [map_smul, real_inner_smul_right]⟩
    (‖u‖ * ‖u‖) fun A ↦
      (norm_inner_le_norm u _).trans <|
        (mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec u) (norm_nonneg u)).trans_eq (by ring)

private lemma inner_vecMulVec_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec,
    Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_iidSampleCovariance_sub {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (ω : Ω)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, (iidSampleCovariance X ω - S).toEuclideanLin u⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ k : Fin n, (⟪u, X k ω⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, iidSampleCovariance_def, map_smul,
    LinearMap.smul_apply, map_sum, LinearMap.sum_apply, real_inner_smul_right, inner_sum]
  simp_rw [inner_vecMulVec_toEuclideanLin]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub]
  congr 1
  field_simp [hn']

/-- Extraction of directional second moments from the matrix covariance identity
$\mathbb{E}[X X^\top] = S$: for every $u \in \mathbb{R}^\iota$,
$\mathbb{E}[\langle u, X \rangle^2] = \langle u, S u \rangle$. -/
theorem integral_inner_sq_eq_of_integral_vecMulVec_eq
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (X ω).ofLp (X ω).ofLp) P)
    (hS : ∫ ω, Matrix.vecMulVec (X ω).ofLp (X ω).ofLp ∂P = S)
    (u : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪u, X ω⟫_ℝ ^ 2 ∂P = ⟪u, S.toEuclideanLin u⟫_ℝ := by
  have hcomp := (quadFormCLM u).integral_comp_comm hint
  rw [hS] at hcomp
  simpa only [quadFormCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    inner_vecMulVec_toEuclideanLin] using hcomp

/-- **Sub-Gaussian sample covariance operator-norm concentration** (Vershynin, *High-Dimensional
Probability*, Theorem 4.7.1): if $X_1, \dots, X_n$ are independent $c$-sub-Gaussian random vectors
in $\mathbb{R}^d$ ($n \ge 1$, $c > 0$) with common second-moment matrix $S = S^\top$, then for
every $\varepsilon > 0$,
$$
  P^{\mathrm{real}}\{\|\hat\Sigma_n - S\|_{\mathrm{op}} \ge \varepsilon\}
  \le 2 \cdot 9^d \exp\!\left(-\frac{n \varepsilon^2}{1024 c^2 + 64 c \varepsilon}\right).
$$ -/
theorem measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_isSubgaussianVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (hindep : iIndepFun X P) {c : ℝ≥0} (hc : 0 < c)
    (hsubG : ∀ k : Fin n, IsSubgaussianVec (X k) c P)
    (hcov : ∀ k : Fin n, ∀ u : EuclideanSpace ℝ (Fin d),
      ∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂P = ⟪u, S.toEuclideanLin u⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖iidSampleCovariance X ω - S‖} ≤
      2 * (9 : ℝ) ^ d *
        Real.exp (-(n : ℝ) * ε ^ 2 / (1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc' : (0 : ℝ) < c := mod_cast hc
  obtain ⟨N, hNne, hNsub, hcover, hcard⟩ :=
    exists_finset_isCover_closedBall_card_le d (ε := (1 / 4 : ℝ≥0)) (by norm_num)
  have hcard9 : (N.card : ℝ) ≤ (9 : ℝ) ^ d := by
    rwa [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hcard
  have hsub_event : {ω | ε ≤ ‖iidSampleCovariance X ω - S‖} ⊆
      ⋃ u ∈ N, {ω | (n : ℝ) * (ε / 2) ≤
        |∑ k : Fin n, (⟪u, X k ω⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ)|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    have hHerm : (iidSampleCovariance X ω - S).IsHermitian :=
      (posSemidef_iidSampleCovariance X ω).isHermitian.sub hS
    have hnet := l2_opNorm_le_two_mul_sup'_abs_inner_of_isCover_closedBall
      hHerm hNne hNsub hcover
    have hsup : ε / 2 ≤
        N.sup' hNne (fun u ↦ |⟪u, (iidSampleCovariance X ω - S).toEuclideanLin u⟫_ℝ|) := by
      linarith [hω, hnet]
    obtain ⟨u, huN, hu_eq⟩ := Finset.exists_mem_eq_sup' hNne
      (fun u ↦ |⟪u, (iidSampleCovariance X ω - S).toEuclideanLin u⟫_ℝ|)
    rw [hu_eq] at hsup
    refine Set.mem_iUnion₂.mpr ⟨u, huN, ?_⟩
    rw [Set.mem_ofPred_eq]
    rw [inner_iidSampleCovariance_sub hn X S ω u, abs_mul, abs_inv,
      abs_of_pos hn'] at hsup
    exact (le_inv_mul_iff₀ hn').mp hsup
  have hper_u : ∀ u ∈ N,
      P.real {ω | (n : ℝ) * (ε / 2) ≤
        |∑ k : Fin n, (⟪u, X k ω⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ)|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε)) := by
    intro u hu
    have hu_norm : ‖u‖ ≤ 1 := by
      have := hNsub (Finset.mem_coe.mpr hu)
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    let Z : Fin n → Ω → ℝ := fun k ω ↦ ⟪u, X k ω⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ
    have hindep_Z : iIndepFun Z P :=
      hindep.comp (fun _ x ↦ ⟪u, x⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ)
        fun _ ↦ (((continuous_const.inner continuous_id).pow 2).sub continuous_const).measurable
    have hsubE : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasSubexponentialMGF (Z k) (8 * (c : ℝ)) P := fun k _ ↦ by
      have hsq := ((hsubG k).hasSubgaussianMGF_inner_of_norm_le_one
        hu_norm).hasSubexponentialMGF_sq_sub_integral hc
      simpa only [Z, hcov k u] using hsq
    have hmean : ∀ k ∈ (Finset.univ : Finset (Fin n)), P[Z k] = 0 := fun k _ ↦ by
      have hint_sq : Integrable (fun ω ↦ ⟪u, X k ω⟫_ℝ ^ 2) P :=
        (((hsubG k).hasSubgaussianMGF_inner_of_norm_le_one
          hu_norm).hasSubexponentialMGF_sq hc).integrable
      dsimp only [Z]
      rw [integral_sub hint_sq (integrable_const _), hcov k u, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hbern := hindep_Z.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
      (s := Finset.univ) (K := 8 * (c : ℝ)) (t := (n : ℝ) * (ε / 2))
      (by positivity) hsubE hmean (by positivity)
    refine hbern.trans_eq ?_
    congr 2
    simp only [Finset.card_univ, Fintype.card_fin]
    have hden : 0 < 1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε := by positivity
    have hden2 : 0 < 4 * ((n : ℝ) * (8 * (c : ℝ)) ^ 2 + 8 * (c : ℝ) * ((n : ℝ) * (ε / 2))) := by
      positivity
    field_simp [hn'.ne', hden.ne', hden2.ne']
    ring
  calc P.real {ω | ε ≤ ‖iidSampleCovariance X ω - S‖}
      ≤ P.real (⋃ u ∈ N, {ω | (n : ℝ) * (ε / 2) ≤
          |∑ k : Fin n, (⟪u, X k ω⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ)|}) :=
        measureReal_mono hsub_event (measure_ne_top P _)
    _ ≤ ∑ u ∈ N, P.real {ω | (n : ℝ) * (ε / 2) ≤
          |∑ k : Fin n, (⟪u, X k ω⟫_ℝ ^ 2 - ⟪u, S.toEuclideanLin u⟫_ℝ)|} :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, 2 * Real.exp
          (-(n : ℝ) * ε ^ 2 / (1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε)) :=
        Finset.sum_le_sum hper_u
    _ = (N.card : ℝ) * (2 * Real.exp
          (-(n : ℝ) * ε ^ 2 / (1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 : ℝ) ^ d * (2 * Real.exp
          (-(n : ℝ) * ε ^ 2 / (1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε))) := by
        gcongr
    _ = 2 * (9 : ℝ) ^ d * Real.exp
          (-(n : ℝ) * ε ^ 2 / (1024 * (c : ℝ) ^ 2 + 64 * (c : ℝ) * ε)) := by ring

/-- **Multivariate Gaussian sample covariance operator-norm concentration**: if
$X_1, \dots, X_n \sim \mathcal{N}(0, S)$ are independent ($n \ge 1$, $S \succeq 0$), then for
every $\varepsilon > 0$,
$$
  P^{\mathrm{real}}\{\|\hat\Sigma_n - S\|_{\mathrm{op}} \ge \varepsilon\}
  \le 2 \cdot 9^d \exp\!\left(-\frac{n \varepsilon^2}{1024 \|S\|_{\mathrm{op}}^2 +
    64 \|S\|_{\mathrm{op}} \varepsilon}\right).
$$
Handles both $S = 0$ and $0 < \|S\|_{\mathrm{op}}$. -/
theorem measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hindep : iIndepFun X P)
    (hX : ∀ k : Fin n, HasLaw (X k) (multivariateGaussian 0 S) P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖iidSampleCovariance X ω - S‖} ≤
      2 * (9 : ℝ) ^ d *
        Real.exp (-(n : ℝ) * ε ^ 2 / (1024 * ‖S‖ ^ 2 + 64 * ‖S‖ * ε)) := by
  by_cases hS0 : S = 0
  · subst hS0
    have hXk0 : ∀ k : Fin n, X k =ᵐ[P] 0 := fun k ↦ by
      have hmap : P.map (X k) = Measure.dirac 0 := by
        rw [(hX k).map_eq, multivariateGaussian_zero_right]
      have hnull : P {ω | X k ω ≠ 0} = 0 := by
        have hmeas : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ :
            Set (EuclideanSpace ℝ (Fin d))) := (isClosed_singleton.measurableSet).compl
        have h1 : P.map (X k) ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) = 0 := by
          rw [hmap, Measure.dirac_apply' _ hmeas]; simp
        rwa [Measure.map_apply_of_aemeasurable (hX k).aemeasurable hmeas] at h1
      rw [Filter.EventuallyEq, ae_iff]
      simpa using hnull
    have hcov0 : ∀ᵐ ω ∂P, iidSampleCovariance X ω = 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ k : Fin n, X k ω = 0 := ae_all_iff.mpr hXk0
      filter_upwards [hall] with ω hω
      rw [iidSampleCovariance_def]
      simp [hω]
    have hnull : P {ω | ε ≤ ‖iidSampleCovariance X ω - 0‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hcov0] with ω hω
      simp only [hω, sub_zero, norm_zero, not_le]
      exact hε
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  · have hc : (0 : ℝ≥0) < ‖S‖₊ := nnNorm_pos.mpr hS0
    have hsubG : ∀ k : Fin n, IsSubgaussianVec (X k) ‖S‖₊ P := fun k ↦
      (hX k).isSubgaussianVec_of_multivariateGaussian hS
    have hcov : ∀ k : Fin n, ∀ u : EuclideanSpace ℝ (Fin d),
        ∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂P = ⟪u, S.toEuclideanLin u⟫_ℝ := fun k u ↦ by
      rw [show (∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂P) =
          ∫ x, ⟪u, x⟫_ℝ ^ 2 ∂(multivariateGaussian 0 S) from
        (hX k).integral_comp (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ ^ 2)
          (by fun_prop)]
      exact integral_inner_sq_multivariateGaussian hS u
    simpa only [coe_nnNorm] using
      measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_isSubgaussianVec
        hn hS.isHermitian hindep hc hsubG hcov hε

end SampleCovarianceConcentration

/-! ### 5. Concrete `Fin 2` Non-Triviality Witnesses -/

section Witnesses

/-- Concrete `Fin 2` Rademacher witness: two independent symmetric Rademacher vectors in
$\mathbb{R}^2$ have identity covariance $S = I_2$, are $1$-sub-Gaussian, do not vanish almost
surely, and satisfy the explicit sample-covariance operator-norm tail bound at $\varepsilon = 1$. -/
theorem subgaussianCov_rademacher_finTwo_witness :
    ∃ (P : Measure (Fin 2 → Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      iIndepFun X P ∧
      (∀ k : Fin 2, IsSubgaussianVec (X k) 1 P) ∧
      (¬ X ⟨0, by decide⟩ =ᵐ[P] 0) ∧
      (∀ k : Fin 2, ∀ u : EuclideanSpace ℝ (Fin 2),
        ∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂P = ⟪u, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u⟫_ℝ) ∧
      P.real {ω | (1 : ℝ) ≤ ‖iidSampleCovariance X ω - 1‖} ≤
        2 * (9 : ℝ) ^ 2 * Real.exp (-(2 : ℝ) * 1 ^ 2 / (1024 * 1 ^ 2 + 64 * 1 * 1)) := by
  let μ : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)
  let : IsProbabilityMeasure μ := instIsProbabilityMeasureRademacherProductMeasure (Fin 2)
  let P : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ μ
  let Y : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := rademacherEuclideanVec (Fin 2)
  let X : Fin 2 → (Fin 2 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ Y (ω k)
  have hY_meas : Measurable Y := measurable_of_finite Y
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ hY_meas.aemeasurable
  have heval (k : Fin 2) := measurePreserving_eval (fun _ : Fin 2 ↦ μ) k
  have hsubG : ∀ k : Fin 2, IsSubgaussianVec (X k) 1 P := fun k ↦ by
    rw [isSubgaussianVec_iff]
    intro u
    have h : HasSubgaussianMGF (fun y : Fin 2 → Bool ↦ ⟪u, Y y⟫_ℝ) (‖u‖₊ ^ 2 * 1) μ :=
      (isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_inner u
    rw [← (heval k).map_eq] at h
    exact h.of_map (X := fun y : Fin 2 → Bool ↦ ⟪u, Y y⟫_ℝ)
      (Y := fun ω : Fin 2 → Fin 2 → Bool ↦ ω k) (measurable_pi_apply k).aemeasurable
  have hne0 : ¬ X ⟨0, by decide⟩ =ᵐ[P] 0 := by
    intro hae
    have hfalse : ∀ᵐ _ω ∂P, False := by
      filter_upwards [hae] with ω hω
      have h0 : ‖rademacherEuclideanVec (Fin 2) (ω 0)‖ = 0 := by
        simpa [X, Y] using congrArg norm hω
      rw [norm_rademacherEuclideanVec] at h0
      linarith [show (0 : ℝ) < √(Fintype.card (Fin 2)) by norm_num]
    rw [ae_iff] at hfalse
    simp at hfalse
  have hcov_Y : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫ y, ⟪u, Y y⟫_ℝ ^ 2 ∂μ = ⟪u, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u⟫_ℝ := by
    intro u
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hμ_eq : μ = Measure.pi fun _ : Fin 2 ↦ μ₀ := rademacherProductMeasure_def (Fin 2)
    have hφ_int : ∀ j : Fin 2, ∫ y, φ (y j) ∂μ = 0 := fun j ↦ by
      rw [hμ_eq]
      have hevj := measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) j
      have h1 := integral_map (μ := Measure.pi fun _ : Fin 2 ↦ μ₀)
        (φ := fun y : Fin 2 → Bool ↦ y j) (f := φ)
        (measurable_pi_apply j).aemeasurable (measurable_of_finite φ).aestronglyMeasurable
      rw [hevj.map_eq] at h1
      rw [← h1]
      dsimp only [μ₀, φ]
      rw [integral_bernoulliMeasure]
      norm_num
    have hφ_indep : IndepFun (fun y : Fin 2 → Bool ↦ φ (y 0))
        (fun y : Fin 2 → Bool ↦ φ (y 1)) μ := by
      have hi : iIndepFun (fun (j : Fin 2) (y : Fin 2 → Bool) ↦ φ (y j)) μ := by
        rw [hμ_eq]
        exact iIndepFun_pi fun _ ↦ (measurable_of_finite φ).aemeasurable
      exact hi.indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hcross : ∫ y, φ (y 0) * φ (y 1) ∂μ = 0 := by
      rw [hφ_indep.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable, hφ_int 0, zero_mul]
    have hsq_exp : ∀ y : Fin 2 → Bool,
        ⟪u, Y y⟫_ℝ ^ 2 = (u 0 ^ 2 + u 1 ^ 2) + 2 * u 0 * u 1 * (φ (y 0) * φ (y 1)) := fun y ↦ by
      have h0 : (φ (y 0)) ^ 2 = 1 := by dsimp [φ]; cases y 0 <;> norm_num
      have h1 : (φ (y 1)) ^ 2 = 1 := by dsimp [φ]; cases y 1 <;> norm_num
      have hin : ⟪u, Y y⟫_ℝ = u 0 * φ (y 0) + u 1 * φ (y 1) := by
        simp [Y, φ, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      rw [hin]
      nlinarith [h0, h1]
    simp_rw [hsq_exp]
    rw [integral_add (integrable_const _) ((Integrable.of_finite).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hcross,
      mul_zero, add_zero, inner_toEuclideanLin_eq_dotProduct_mulVec, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hcov : ∀ k : Fin 2, ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂P = ⟪u, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u⟫_ℝ := by
    intro k u
    have h1 := integral_map (μ := P) (φ := fun ω : Fin 2 → Fin 2 → Bool ↦ ω k)
      (f := fun y ↦ ⟪u, Y y⟫_ℝ ^ 2) (measurable_pi_apply k).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rw [(heval k).map_eq] at h1
    exact h1.symm.trans (hcov_Y u)
  have hbound := measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_isSubgaussianVec
    (hn := (by decide : 0 < 2)) (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.isHermitian_one
    hindep (c := 1) zero_lt_one hsubG hcov (ε := 1) zero_lt_one
  refine ⟨P, inferInstance, X, hindep, hsubG, hne0, hcov, ?_⟩
  simpa using hbound

/-- Concrete `Fin 2` non-isotropic multivariate Gaussian witness: two independent centered Gaussian
vectors with covariance $S = \mathrm{diag}(2, 1)$ satisfy $\|S\|_{\mathrm{op}} = 2$, are
$\|S\|_{\mathrm{op}}$-sub-Gaussian, and satisfy the explicit sample-covariance operator-norm tail
bound at $\varepsilon = 1$. -/
theorem subgaussianCov_gaussian_finTwo_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ)
      (P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)),
      S.PosSemidef ∧ ‖S‖ = 2 ∧ iIndepFun X P ∧
      (∀ k : Fin 2, HasLaw (X k) (multivariateGaussian 0 S) P) ∧
      (∀ k : Fin 2, IsSubgaussianVec (X k) ‖S‖₊ P) ∧
      P.real {ω | (1 : ℝ) ≤ ‖iidSampleCovariance X ω - S‖} ≤
        2 * (9 : ℝ) ^ 2 * Real.exp (-(2 : ℝ) * 1 ^ 2 / (1024 * 2 ^ 2 + 64 * 2 * 1)) := by
  let d : Fin 2 → ℝ := ![2, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  have hS_norm : ‖S‖ = 2 := by
    rw [show S = Matrix.diagonal d from rfl, Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : (Finset.univ : Finset (Fin 2)).sup (fun i ↦ ‖d i‖₊) = 2 := by
      rw [Fin.univ_succ, Finset.sup_cons]
      ext
      simp [d]
    rw [hsup]; norm_num
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ : Fin 2 ↦ μ
  let X : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hX : ∀ k : Fin 2, HasLaw (X k) (multivariateGaussian 0 S) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval (fun _ : Fin 2 ↦ μ) k).map_eq⟩
  have hsubG : ∀ k : Fin 2, IsSubgaussianVec (X k) ‖S‖₊ P := fun k ↦
    (hX k).isSubgaussianVec_of_multivariateGaussian hS
  have hbound := measureReal_opNorm_iidSampleCovariance_sub_ge_le_of_multivariateGaussian
    (hn := (by decide : 0 < 2)) hS hindep hX (ε := 1) zero_lt_one
  rw [hS_norm] at hbound
  exact ⟨S, P, inferInstance, X, hS, hS_norm, hindep, hX, hsubG, by simpa using hbound⟩

end Witnesses

end ProbabilityTheory
