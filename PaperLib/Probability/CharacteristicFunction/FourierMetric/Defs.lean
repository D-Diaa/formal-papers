module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier–Stieltjes Transforms, Homogeneous Sobolev Norms, and Zolotarev Fourier Metrics

This module develops foundational Fourier-analytic tools for Borel measures on $\mathbb{R}$,
formalized under standard Lean axioms:

1. **Angular-frequency Fourier–Stieltjes transform**:
   `PaperLib.ProbabilityTheory.measureFourier μ ξ` defined as
   `charFun μ (-ξ) = ∫ x, exp (-i ξ x) ∂μ`, together with its evaluation, convolution, dilation,
   translation, $C^1$ regularity, first-derivative, and uniqueness APIs.
2. **Homogeneous negative-order Sobolev seminorms**: `PaperLib.MeasureTheory.homSobolevSq q g`
   and `PaperLib.MeasureTheory.homSobolevNorm q g` representing
   $\int_{\mathbb{R}} |\xi|^{-2q} \|g(\xi)\|^2\,d\xi$ and its square root for $q \in \mathbb{R}$,
   including $L^2$ dilation scaling.
3. **Zolotarev–Gabetta–Toscani–Wennberg Fourier metrics**:
   `PaperLib.ProbabilityTheory.fourierEMetric r μ ν` and
   `PaperLib.ProbabilityTheory.fourierMetric r μ ν` for $r > 0$,
   $$d_r(\mu, \nu) = \sup_{\xi \neq 0} \frac{|\widehat{\mu}(\xi) - \widehat{\nu}(\xi)|}{|\xi|^r},$$
   with finiteness under matching first moments, metric axioms, convolution sub-additivity,
   and degree-$r$ scaling homogeneity.

## Main definitions

* `PaperLib.ProbabilityTheory.measureFourier`: angular-frequency Fourier–Stieltjes transform of a
  Borel measure on `ℝ`.
* `PaperLib.MeasureTheory.homSobolevSq`, `PaperLib.MeasureTheory.homSobolevNorm`: squared and
  unsquared homogeneous negative-order Sobolev seminorms on `ℝ → ℂ`.
* `PaperLib.ProbabilityTheory.fourierEMetric`, `PaperLib.ProbabilityTheory.fourierMetric`:
  extended and real-valued Zolotarev–Gabetta–Toscani–Wennberg Fourier metrics.

## Main results

* `PaperLib.ProbabilityTheory.measureFourier_apply`,
  `PaperLib.ProbabilityTheory.measureFourier_conv`,
  `PaperLib.ProbabilityTheory.measureFourier_map_mul`,
  `PaperLib.ProbabilityTheory.measureFourier_map_add_const`,
  `PaperLib.ProbabilityTheory.hasDerivAt_measureFourier`,
  `PaperLib.ProbabilityTheory.deriv_measureFourier_zero`,
  `PaperLib.ProbabilityTheory.measure_eq_of_measureFourier`,
  `PaperLib.ProbabilityTheory.norm_measureFourier_sub_dirac_le`,
  `PaperLib.ProbabilityTheory.norm_one_sub_measureFourier_le_of_nonneg`.
* `PaperLib.MeasureTheory.homSobolevSq_comp_mul`.
* `PaperLib.ProbabilityTheory.fourierEMetric_ne_top_of_firstMoment_eq`,
  `PaperLib.ProbabilityTheory.fourierMetric_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.fourierMetric_triangle`,
  `PaperLib.ProbabilityTheory.fourierMetric_conv_le`,
  `PaperLib.ProbabilityTheory.fourierMetric_map_mul`.

## References

* [V. M. Zolotarev, *Metric distances in spaces of random variables and their distributions*,
  Math. USSR-Sb. **30** (1976), 373–401](https://doi.org/10.1070/sm1976v030n03abeh002280).
* [G. Gabetta, G. Toscani, and B. Wennberg, *Metrics for probability distributions and the trend to
  equilibrium for solutions of the Boltzmann equation*, J. Stat. Phys. **81** (1995),
  901–934](https://doi.org/10.1007/bf02179298).
* [P. Billingsley, *Convergence of Probability Measures*, John Wiley & Sons,
  1999](https://doi.org/10.1002/9780470316962).
* [R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press,
  2002](https://doi.org/10.1017/cbo9780511755347).
* [C. Villani, *Topics in Optimal Transportation*, American Mathematical Society,
  2003](https://doi.org/10.1090/gsm/058).
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section MeasureFourier

variable {μ ν : Measure ℝ}

/-- The angular-frequency Fourier–Stieltjes transform of a Borel measure on `ℝ`,
`measureFourier μ ξ = ∫ x, exp (-i ξ x) ∂μ = charFun μ (-ξ)`. -/
@[expose]
def measureFourier (μ : Measure ℝ) (ξ : ℝ) : ℂ :=
  charFun μ (-ξ)

/-- Definitional unfolding of `measureFourier`. -/
theorem measureFourier_def (μ : Measure ℝ) (ξ : ℝ) :
    measureFourier μ ξ = charFun μ (-ξ) := by
  rfl

/-- Integral evaluation formula for `measureFourier`. -/
@[grind =]
theorem measureFourier_apply (μ : Measure ℝ) (ξ : ℝ) :
    measureFourier μ ξ = ∫ x : ℝ, Complex.exp (-(ξ * x : ℂ) * Complex.I) ∂μ := by
  rw [measureFourier_def, charFun_apply_real]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  push_cast
  ring_nf

/-- Evaluation of `measureFourier` at `0`. -/
@[simp]
theorem measureFourier_zero (μ : Measure ℝ) :
    measureFourier μ 0 = (μ.real Set.univ : ℂ) := by
  rw [measureFourier_def, neg_zero, charFun_zero]

/-- For a probability measure, `measureFourier μ 0 = 1`. -/
theorem measureFourier_zero_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureFourier μ 0 = 1 := by
  simp

/-- The Fourier transform of the zero measure vanishes everywhere. -/
@[simp]
theorem measureFourier_zero_measure (ξ : ℝ) :
    measureFourier (0 : Measure ℝ) ξ = 0 := by
  rw [measureFourier_apply]
  simp

/-- Relation between `measureFourier` at `-ξ` and Mathlib's `charFun`. -/
@[simp]
theorem measureFourier_neg (μ : Measure ℝ) (ξ : ℝ) :
    measureFourier μ (-ξ) = charFun μ ξ := by
  rw [measureFourier_def, neg_neg]

/-- Complex conjugation symmetry of `measureFourier`. -/
theorem measureFourier_neg_eq_star (μ : Measure ℝ) (ξ : ℝ) :
    measureFourier μ (-ξ) = star (measureFourier μ ξ) := by
  rw [measureFourier_def, charFun_neg, measureFourier_def]
  rfl

/-- Norm bound for `measureFourier` by total measure. -/
theorem norm_measureFourier_le (μ : Measure ℝ) (ξ : ℝ) :
    ‖measureFourier μ ξ‖ ≤ μ.real Set.univ := by
  rw [measureFourier_def]
  exact norm_charFun_le (-ξ)

/-- For a probability measure, `‖measureFourier μ ξ‖ ≤ 1`. -/
theorem norm_measureFourier_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    ‖measureFourier μ ξ‖ ≤ 1 := by
  rw [measureFourier_def]
  exact norm_charFun_le_one (-ξ)

/-- Fourier transform of a Dirac point mass at `a : ℝ`. -/
@[simp]
theorem measureFourier_dirac (a ξ : ℝ) :
    measureFourier (Measure.dirac a) ξ = Complex.exp (-(a * ξ : ℂ) * Complex.I) := by
  rw [measureFourier_def, charFun_dirac]
  simp only [RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_neg]
  ring_nf

/-- Fourier transform turns measure convolution into pointwise product. -/
@[simp]
theorem measureFourier_conv (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : ℝ) :
    measureFourier (μ ∗ ν) ξ = measureFourier μ ξ * measureFourier ν ξ := by
  rw [measureFourier_def, charFun_conv]
  rfl

/-- Fourier transform of a multiplicatively rescaled measure `μ.map (c * ·)`. -/
@[simp]
theorem measureFourier_map_mul (μ : Measure ℝ) (c ξ : ℝ) :
    measureFourier (μ.map (c * ·)) ξ = measureFourier μ (c * ξ) := by
  rw [measureFourier_def, charFun_map_mul, measureFourier_def, mul_neg]

/-- Fourier transform of a translated measure `μ.map (· + a)`. -/
@[simp]
theorem measureFourier_map_add_const (μ : Measure ℝ) (a ξ : ℝ) :
    measureFourier (μ.map (· + a)) ξ =
      measureFourier μ ξ * Complex.exp (-(a * ξ : ℂ) * Complex.I) := by
  rw [measureFourier_def, charFun_map_add_const, measureFourier_def]
  simp only [RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_neg]
  ring_nf

/-- Fourier transform of a left-translated measure `μ.map (a + ·)`. -/
@[simp]
theorem measureFourier_map_const_add (μ : Measure ℝ) (a ξ : ℝ) :
    measureFourier (μ.map (a + ·)) ξ =
      measureFourier μ ξ * Complex.exp (-(a * ξ : ℂ) * Complex.I) := by
  simp_rw [add_comm a]
  exact measureFourier_map_add_const μ a ξ

/-- The Fourier–Stieltjes transform of a finite Borel measure on `ℝ` is continuous. -/
@[fun_prop]
theorem continuous_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (measureFourier μ) :=
  continuous_charFun.comp continuous_neg

/-- Uniqueness of finite Borel measures on `ℝ` from their Fourier–Stieltjes transforms. -/
theorem measure_eq_of_measureFourier {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : measureFourier μ = measureFourier ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun h (-t)
  rw [measureFourier_def, measureFourier_def, neg_neg] at ht
  exact ht

/-- Higher-order `ContDiff` regularity of `measureFourier μ` when `id ∈ L^n(μ)`. -/
theorem contDiff_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ}
    (hint : MemLp id n μ) : ContDiff ℝ n (measureFourier μ) :=
  (contDiff_charFun hint).comp contDiff_neg

/-- Differentiability of `measureFourier μ` under a finite first moment. -/
theorem differentiable_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable id μ) : Differentiable ℝ (measureFourier μ) := by
  have hmem : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.mpr hint
  exact (contDiff_measureFourier μ hmem).differentiable (by norm_num)

/-- Exact derivative formula `d/dξ (measureFourier μ ξ) = -i ∫ x exp (-i ξ x) ∂μ`. -/
theorem hasDerivAt_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable id μ) (ξ : ℝ) :
    HasDerivAt (measureFourier μ)
      (-Complex.I * ∫ x : ℝ, (x : ℂ) * Complex.exp (-(ξ * x : ℂ) * Complex.I) ∂μ) ξ := by
  have hmem : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.mpr hint
  have hd : DifferentiableAt ℝ (charFun μ) (-ξ) :=
    ((contDiff_charFun hmem).differentiable (by norm_num) (-ξ))
  have hcomp : HasDerivAt (fun t : ℝ ↦ charFun μ (-t)) ((-1 : ℝ) • deriv (charFun μ) (-ξ)) ξ :=
    hd.hasDerivAt.scomp ξ (hasDerivAt_neg ξ)
  have hiter : deriv (charFun μ) (-ξ) =
      Complex.I * ∫ x : ℝ, (x : ℂ) * Complex.exp (-(ξ * x : ℂ) * Complex.I) ∂μ := by
    have hi := iteratedDeriv_charFun (μ := μ) (n := 1) (t := -ξ) hmem
    rw [iteratedDeriv_one, pow_one] at hi
    rw [hi]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [pow_one]
    congr 2
    push_cast
    ring
  rw [hiter, Complex.real_smul] at hcomp
  have hneg :
      ((-1 : ℝ) : ℂ) * (Complex.I * ∫ x : ℝ, (x : ℂ) * Complex.exp (-(ξ * x : ℂ) * Complex.I) ∂μ) =
      -Complex.I * ∫ x : ℝ, (x : ℂ) * Complex.exp (-(ξ * x : ℂ) * Complex.I) ∂μ := by
    push_cast
    ring
  rw [hneg] at hcomp
  exact hcomp

/-- Pointwise derivative value of `measureFourier μ` under a finite first moment. -/
theorem deriv_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable id μ) (ξ : ℝ) :
    deriv (measureFourier μ) ξ =
      -Complex.I * ∫ x : ℝ, (x : ℂ) * Complex.exp (-(ξ * x : ℂ) * Complex.I) ∂μ :=
  (hasDerivAt_measureFourier μ hint ξ).deriv

/-- Derivative of `measureFourier μ` at `0` equals `-i * ∫ x ∂μ`. -/
@[simp]
theorem deriv_measureFourier_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable id μ) :
    deriv (measureFourier μ) 0 = -((∫ x : ℝ, x ∂μ : ℝ) : ℂ) * Complex.I := by
  rw [deriv_measureFourier μ hint 0]
  simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [integral_complex_ofReal]
  ring

/-- Global uniform bound on the derivative of `measureFourier μ` by the first absolute moment. -/
theorem norm_deriv_measureFourier_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable id μ) (ξ : ℝ) :
    ‖deriv (measureFourier μ) ξ‖ ≤ ∫ x : ℝ, |x| ∂μ := by
  rw [deriv_measureFourier μ hint ξ, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show -(ξ * x : ℂ) * Complex.I = Complex.I * ((-(ξ * x) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- First-moment bound on `‖measureFourier μ ξ - exp (-i m ξ)‖` for `m = ∫ x ∂μ`. -/
theorem norm_measureFourier_sub_dirac_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (ξ : ℝ) :
    ‖measureFourier μ ξ - Complex.exp (-((∫ x : ℝ, x ∂μ) * ξ : ℂ) * Complex.I)‖ ≤
      |ξ| * ∫ x : ℝ, |x - ∫ y : ℝ, y ∂μ| ∂μ := by
  set m : ℝ := ∫ y : ℝ, y ∂μ
  have h1 : measureFourier μ ξ - Complex.exp (-(m * ξ : ℂ) * Complex.I) =
      ∫ x : ℝ, (Complex.exp (-(ξ * x : ℂ) * Complex.I) -
        Complex.exp (-(m * ξ : ℂ) * Complex.I)) ∂μ := by
    rw [measureFourier_apply, integral_sub]
    · simp only [integral_const, probReal_univ, one_smul]
    · exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [show -(ξ * x : ℂ) * Complex.I = Complex.I * ((-(ξ * x) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal])
    · exact integrable_const _
  rw [h1]
  have hint_sub : Integrable (fun x : ℝ ↦ |ξ| * |x - m|) μ :=
    (hint.sub (integrable_const m)).norm.const_mul |ξ|
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_sub
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hdiff : Complex.exp (-(ξ * x : ℂ) * Complex.I) -
      Complex.exp (-(m * ξ : ℂ) * Complex.I) =
      Complex.exp (-(m * ξ : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((-(ξ * (x - m)) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [hdiff, norm_mul,
    show -(m * ξ : ℂ) * Complex.I = Complex.I * ((-(m * ξ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(ξ * (x - m)))).trans_eq
    (by rw [Real.norm_eq_abs, abs_neg, abs_mul])

/-- For a probability measure supported on `[0, ∞)` with finite mean `m`,
`‖1 - measureFourier μ ξ‖ ≤ |ξ| * m`. -/
theorem norm_one_sub_measureFourier_le_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (ξ : ℝ) :
    ‖1 - measureFourier μ ξ‖ ≤ |ξ| * ∫ x : ℝ, x ∂μ := by
  have h1 : (1 : ℂ) - measureFourier μ ξ =
      ∫ x : ℝ, (1 - Complex.exp (-(ξ * x : ℂ) * Complex.I)) ∂μ := by
    rw [measureFourier_apply, integral_sub (integrable_const 1)]
    · simp only [integral_const, probReal_univ, one_smul]
    · exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [show -(ξ * x : ℂ) * Complex.I = Complex.I * ((-(ξ * x) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal])
  rw [h1]
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    convert hsupp using 2
    ext x
    exact not_le
  have hint_pos : Integrable (fun x : ℝ ↦ |ξ| * x) μ := hint.const_mul |ξ|
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hint_pos ?_)
  · exact (integrable_const (1 : ℂ) |>.sub (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ by
        rw [show -(ξ * x : ℂ) * Complex.I = Complex.I * ((-(ξ * x) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal]))).norm
  · filter_upwards [hae] with x hx
    rw [norm_sub_rev,
      show -(ξ * x : ℂ) * Complex.I = Complex.I * ((-(ξ * x) : ℝ) : ℂ) by push_cast; ring]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(ξ * x))).trans_eq
      (by rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hx])

end MeasureFourier

end PaperLib.ProbabilityTheory

namespace PaperLib.MeasureTheory

section HomSobolev

/-- The squared homogeneous Sobolev seminorm `∫ ξ, |ξ| ^ (-2 * q) * ‖g ξ‖ ^ 2` of order `-q`. -/
@[expose]
def homSobolevSq (q : ℝ) (g : ℝ → ℂ) : ℝ :=
  ∫ ξ : ℝ, |ξ| ^ (-2 * q) * ‖g ξ‖ ^ 2

/-- The homogeneous Sobolev seminorm `Real.sqrt (homSobolevSq q g)` of order `-q`. -/
@[expose]
def homSobolevNorm (q : ℝ) (g : ℝ → ℂ) : ℝ :=
  Real.sqrt (homSobolevSq q g)

/-- Definitional unfolding of `homSobolevSq`. -/
theorem homSobolevSq_def (q : ℝ) (g : ℝ → ℂ) :
    homSobolevSq q g = ∫ ξ : ℝ, |ξ| ^ (-2 * q) * ‖g ξ‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `homSobolevNorm`. -/
theorem homSobolevNorm_def (q : ℝ) (g : ℝ → ℂ) :
    homSobolevNorm q g = Real.sqrt (homSobolevSq q g) := by
  rfl

/-- `homSobolevSq` vanishes at `0`. -/
@[simp]
theorem homSobolevSq_zero (q : ℝ) : homSobolevSq q 0 = 0 := by
  simp [homSobolevSq]

/-- `homSobolevNorm` vanishes at `0`. -/
@[simp]
theorem homSobolevNorm_zero (q : ℝ) : homSobolevNorm q 0 = 0 := by
  simp [homSobolevNorm]

/-- `homSobolevSq` is nonnegative. -/
theorem homSobolevSq_nonneg (q : ℝ) (g : ℝ → ℂ) : 0 ≤ homSobolevSq q g :=
  integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)

/-- `homSobolevNorm` is nonnegative. -/
theorem homSobolevNorm_nonneg (q : ℝ) (g : ℝ → ℂ) : 0 ≤ homSobolevNorm q g :=
  Real.sqrt_nonneg _

/-- `homSobolevSq` is invariant under negation. -/
@[simp]
theorem homSobolevSq_neg (q : ℝ) (g : ℝ → ℂ) : homSobolevSq q (-g) = homSobolevSq q g := by
  simp [homSobolevSq]

/-- `homSobolevNorm` is invariant under negation. -/
@[simp]
theorem homSobolevNorm_neg (q : ℝ) (g : ℝ → ℂ) : homSobolevNorm q (-g) = homSobolevNorm q g := by
  simp [homSobolevNorm]

/-- Dilation scaling of `homSobolevSq`:
`homSobolevSq q (fun ξ ↦ g (c * ξ)) = |c| ^ (2 * q - 1) * homSobolevSq q g` for `c ≠ 0`. -/
theorem homSobolevSq_comp_mul (q : ℝ) (g : ℝ → ℂ) {c : ℝ} (hc : c ≠ 0) :
    homSobolevSq q (fun ξ : ℝ ↦ g (c * ξ)) = |c| ^ (2 * q - 1) * homSobolevSq q g := by
  rw [homSobolevSq_def, homSobolevSq_def]
  have habs : 0 < |c| := abs_pos.mpr hc
  have hrew : (fun ξ : ℝ ↦ |ξ| ^ (-2 * q) * ‖g (c * ξ)‖ ^ 2) =
      fun ξ : ℝ ↦ |c| ^ (2 * q) * (|c * ξ| ^ (-2 * q) * ‖g (c * ξ)‖ ^ 2) := by
    ext ξ
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg ξ)]
    have hpow : |c| ^ (2 * q) * |c| ^ (-2 * q) = 1 := by
      rw [← Real.rpow_add habs]
      simp
    calc |ξ| ^ (-2 * q) * ‖g (c * ξ)‖ ^ 2
        = 1 * (|ξ| ^ (-2 * q) * ‖g (c * ξ)‖ ^ 2) := (one_mul _).symm
      _ = (|c| ^ (2 * q) * |c| ^ (-2 * q)) * (|ξ| ^ (-2 * q) * ‖g (c * ξ)‖ ^ 2) := by rw [hpow]
      _ = |c| ^ (2 * q) * (|c| ^ (-2 * q) * |ξ| ^ (-2 * q) * ‖g (c * ξ)‖ ^ 2) := by ring
  rw [hrew, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun η : ℝ ↦ |η| ^ (-2 * q) * ‖g η‖ ^ 2) c
  rw [hcomp, smul_eq_mul, abs_inv, ← mul_assoc]
  congr 1
  rw [Real.rpow_sub habs, Real.rpow_one, div_eq_mul_inv]

end HomSobolev

end PaperLib.MeasureTheory

namespace PaperLib.ProbabilityTheory

section FourierMetric

variable {μ ν ρ : Measure ℝ}

/-- Extended Zolotarev–Gabetta–Toscani–Wennberg Fourier metric of order `r > 0`:
`fourierEMetric r μ ν =
  ⨆ ξ : {ξ : ℝ // ξ ≠ 0}, ENNReal.ofReal (‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r)`. -/
@[expose]
def fourierEMetric (r : ℝ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ ξ : {ξ : ℝ // ξ ≠ 0},
    ENNReal.ofReal (‖measureFourier μ ξ.1 - measureFourier ν ξ.1‖ / |ξ.1| ^ r)

/-- Real-valued Zolotarev–Gabetta–Toscani–Wennberg Fourier metric of order `r > 0`,
`fourierMetric r μ ν = (fourierEMetric r μ ν).toReal`. -/
@[expose]
def fourierMetric (r : ℝ) (μ ν : Measure ℝ) : ℝ :=
  (fourierEMetric r μ ν).toReal

/-- Definitional unfolding of `fourierEMetric`. -/
theorem fourierEMetric_def (r : ℝ) (μ ν : Measure ℝ) :
    fourierEMetric r μ ν =
      ⨆ ξ : {ξ : ℝ // ξ ≠ 0},
        ENNReal.ofReal (‖measureFourier μ ξ.1 - measureFourier ν ξ.1‖ / |ξ.1| ^ r) := by
  rfl

/-- Definitional unfolding of `fourierMetric`. -/
theorem fourierMetric_def (r : ℝ) (μ ν : Measure ℝ) :
    fourierMetric r μ ν = (fourierEMetric r μ ν).toReal := by
  rfl

/-- `fourierEMetric` vanishes on identical measures. -/
@[simp]
theorem fourierEMetric_self (r : ℝ) (μ : Measure ℝ) :
    fourierEMetric r μ μ = 0 := by
  simp [fourierEMetric]

/-- `fourierMetric` vanishes on identical measures. -/
@[simp]
theorem fourierMetric_self (r : ℝ) (μ : Measure ℝ) :
    fourierMetric r μ μ = 0 := by
  simp [fourierMetric]

/-- Symmetry of `fourierEMetric`. -/
theorem fourierEMetric_comm (r : ℝ) (μ ν : Measure ℝ) :
    fourierEMetric r μ ν = fourierEMetric r ν μ := by
  simp only [fourierEMetric, norm_sub_rev]

/-- Symmetry of `fourierMetric`. -/
theorem fourierMetric_comm (r : ℝ) (μ ν : Measure ℝ) :
    fourierMetric r μ ν = fourierMetric r ν μ := by
  rw [fourierMetric, fourierEMetric_comm, ← fourierMetric]

/-- Nonnegativity of `fourierMetric`. -/
theorem fourierMetric_nonneg (r : ℝ) (μ ν : Measure ℝ) :
    0 ≤ fourierMetric r μ ν :=
  ENNReal.toReal_nonneg

/-- Pointwise bound by `fourierEMetric` at any nonzero frequency `ξ ≠ 0`. -/
theorem ofReal_div_le_fourierEMetric (r : ℝ) (μ ν : Measure ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ENNReal.ofReal (‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r) ≤
      fourierEMetric r μ ν :=
  le_iSup (fun η : {η : ℝ // η ≠ 0} ↦
    ENNReal.ofReal (‖measureFourier μ η.1 - measureFourier ν η.1‖ / |η.1| ^ r)) ⟨ξ, hξ⟩

/-- Pointwise bound by `fourierMetric` at any nonzero frequency `ξ ≠ 0` when finite. -/
theorem div_le_fourierMetric {r : ℝ} {μ ν : Measure ℝ}
    (hfin : fourierEMetric r μ ν ≠ ⊤) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r ≤ fourierMetric r μ ν := by
  rw [fourierMetric_def, ← ENNReal.ofReal_le_iff_le_toReal hfin]
  exact ofReal_div_le_fourierEMetric r μ ν hξ

/-- Upper bound criterion for `fourierEMetric`. -/
theorem fourierEMetric_le_ofReal {r : ℝ} {μ ν : Measure ℝ} {C : ℝ}
    (hC : ∀ ξ : ℝ, ξ ≠ 0 → ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r ≤ C) :
    fourierEMetric r μ ν ≤ ENNReal.ofReal C :=
  iSup_le fun ⟨ξ, hξ⟩ ↦ ENNReal.ofReal_le_ofReal (hC ξ hξ)

/-- Upper bound criterion for `fourierMetric`. -/
theorem fourierMetric_le_of_forall {r : ℝ} {μ ν : Measure ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ : ℝ, ξ ≠ 0 → ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r ≤ C) :
    fourierMetric r μ ν ≤ C := by
  rw [fourierMetric_def]
  exact ENNReal.toReal_le_of_le_ofReal hC0 (fourierEMetric_le_ofReal hC)

/-- Triangle inequality for `fourierEMetric`. -/
theorem fourierEMetric_triangle (r : ℝ) (μ ν ρ : Measure ℝ) :
    fourierEMetric r μ ρ ≤ fourierEMetric r μ ν + fourierEMetric r ν ρ := by
  refine iSup_le fun ⟨ξ, hξ⟩ ↦ ?_
  have hden : 0 ≤ |ξ| ^ r := Real.rpow_nonneg (abs_nonneg ξ) r
  have hnum : ‖measureFourier μ ξ - measureFourier ρ ξ‖ ≤
      ‖measureFourier μ ξ - measureFourier ν ξ‖ + ‖measureFourier ν ξ - measureFourier ρ ξ‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hdiv : ‖measureFourier μ ξ - measureFourier ρ ξ‖ / |ξ| ^ r ≤
      ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r +
        ‖measureFourier ν ξ - measureFourier ρ ξ‖ / |ξ| ^ r := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnum hden
  calc ENNReal.ofReal (‖measureFourier μ ξ - measureFourier ρ ξ‖ / |ξ| ^ r)
      ≤ ENNReal.ofReal (‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r +
          ‖measureFourier ν ξ - measureFourier ρ ξ‖ / |ξ| ^ r) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal (‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r) +
          ENNReal.ofReal (‖measureFourier ν ξ - measureFourier ρ ξ‖ / |ξ| ^ r) :=
        ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hden) (div_nonneg (norm_nonneg _) hden)
    _ ≤ fourierEMetric r μ ν + fourierEMetric r ν ρ :=
        add_le_add (ofReal_div_le_fourierEMetric r μ ν hξ) (ofReal_div_le_fourierEMetric r ν ρ hξ)

/-- Triangle inequality for `fourierMetric` when the two intermediate distances are finite. -/
theorem fourierMetric_triangle {r : ℝ} {μ ν ρ : Measure ℝ}
    (h1 : fourierEMetric r μ ν ≠ ⊤) (h2 : fourierEMetric r ν ρ ≠ ⊤) :
    fourierMetric r μ ρ ≤ fourierMetric r μ ν + fourierMetric r ν ρ := by
  have hle := fourierEMetric_triangle r μ ν ρ
  have hsum : fourierEMetric r μ ν + fourierEMetric r ν ρ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  calc fourierMetric r μ ρ
      = (fourierEMetric r μ ρ).toReal := rfl
    _ ≤ (fourierEMetric r μ ν + fourierEMetric r ν ρ).toReal :=
        ENNReal.toReal_mono hsum hle
    _ = fourierMetric r μ ν + fourierMetric r ν ρ := ENNReal.toReal_add h1 h2

/-- Finiteness of `fourierEMetric r μ ν` for `0 < r ≤ 1` when `μ` and `ν` are probability
measures with finite and equal first moments. -/
theorem fourierEMetric_ne_top_of_firstMoment_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : ∫ x : ℝ, x ∂μ = ∫ x : ℝ, x ∂ν) :
    fourierEMetric r μ ν ≠ ⊤ := by
  set m : ℝ := ∫ x : ℝ, x ∂μ
  set C : ℝ := max 2 (∫ x : ℝ, |x - m| ∂μ + ∫ x : ℝ, |x - m| ∂ν)
  have hbound : fourierEMetric r μ ν ≤ ENNReal.ofReal C := by
    refine fourierEMetric_le_ofReal fun ξ hξ ↦ ?_
    have habs_pos : 0 < |ξ| := abs_pos.mpr hξ
    by_cases hge : 1 ≤ |ξ|
    · have hden : 1 ≤ |ξ| ^ r := Real.one_le_rpow hge hr0.le
      have hnum : ‖measureFourier μ ξ - measureFourier ν ξ‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          linarith [norm_measureFourier_le_one μ ξ, norm_measureFourier_le_one ν ξ])
      have hdiv_le : ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r ≤ 2 :=
        div_le_of_le_mul₀ (by positivity) (by positivity) (hnum.trans (by linarith))
      exact hdiv_le.trans (le_max_left _ _)
    · have hlt : |ξ| < 1 := lt_of_not_ge hge
      have hsub1 : ‖measureFourier μ ξ - Complex.exp (-(m * ξ : ℂ) * Complex.I)‖ ≤
          |ξ| * ∫ x : ℝ, |x - m| ∂μ :=
        norm_measureFourier_sub_dirac_le μ hμ ξ
      have hsub2 : ‖measureFourier ν ξ - Complex.exp (-(m * ξ : ℂ) * Complex.I)‖ ≤
          |ξ| * ∫ x : ℝ, |x - m| ∂ν := by
        simpa [m, hm] using norm_measureFourier_sub_dirac_le ν hν ξ
      have hnum : ‖measureFourier μ ξ - measureFourier ν ξ‖ ≤
          |ξ| * (∫ x : ℝ, |x - m| ∂μ + ∫ x : ℝ, |x - m| ∂ν) := by
        calc ‖measureFourier μ ξ - measureFourier ν ξ‖
            ≤ ‖measureFourier μ ξ - Complex.exp (-(m * ξ : ℂ) * Complex.I)‖ +
                ‖Complex.exp (-(m * ξ : ℂ) * Complex.I) - measureFourier ν ξ‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖measureFourier μ ξ - Complex.exp (-(m * ξ : ℂ) * Complex.I)‖ +
                ‖measureFourier ν ξ - Complex.exp (-(m * ξ : ℂ) * Complex.I)‖ := by
              rw [norm_sub_rev (Complex.exp _)]
          _ ≤ |ξ| * ∫ x : ℝ, |x - m| ∂μ + |ξ| * ∫ x : ℝ, |x - m| ∂ν := add_le_add hsub1 hsub2
          _ = |ξ| * (∫ x : ℝ, |x - m| ∂μ + ∫ x : ℝ, |x - m| ∂ν) := by ring
      have hpow : |ξ| ≤ |ξ| ^ r := by
        simpa using Real.rpow_le_rpow_of_exponent_ge habs_pos hlt.le hr1
      have hdiv : ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r ≤
          ∫ x : ℝ, |x - m| ∂μ + ∫ x : ℝ, |x - m| ∂ν := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos habs_pos r)]
        refine hnum.trans ?_
        have hsum_nonneg : 0 ≤ ∫ x : ℝ, |x - m| ∂μ + ∫ x : ℝ, |x - m| ∂ν :=
          add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
        rw [mul_comm (∫ x : ℝ, |x - m| ∂μ + ∫ x : ℝ, |x - m| ∂ν)]
        exact mul_le_mul_of_nonneg_right hpow hsum_nonneg
      exact hdiv.trans (le_max_right _ _)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound

/-- Definiteness of `fourierEMetric r` on finite Borel measures with equal total mass. -/
theorem fourierEMetric_eq_zero_iff (r : ℝ) {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (huniv : μ Set.univ = ν Set.univ) :
    fourierEMetric r μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h0
    refine measure_eq_of_measureFourier (funext fun ξ ↦ ?_)
    by_cases hξ : ξ = 0
    · subst ξ
      simp [measureReal_def, huniv]
    · have hle : ENNReal.ofReal (‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r) ≤ 0 :=
        (ofReal_div_le_fourierEMetric r μ ν hξ).trans_eq h0
      have hdiv0 : ‖measureFourier μ ξ - measureFourier ν ξ‖ / |ξ| ^ r ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)
      have hden_pos : 0 < |ξ| ^ r := Real.rpow_pos_of_pos (abs_pos.mpr hξ) r
      have hnorm0 : ‖measureFourier μ ξ - measureFourier ν ξ‖ ≤ 0 := by
        by_contra! hpos
        linarith [div_pos hpos hden_pos]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  · rintro rfl
    exact fourierEMetric_self r μ

/-- Definiteness of `fourierMetric r` when `fourierEMetric r μ ν ≠ ⊤`. -/
theorem fourierMetric_eq_zero_iff (r : ℝ) {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (huniv : μ Set.univ = ν Set.univ)
    (hfin : fourierEMetric r μ ν ≠ ⊤) :
    fourierMetric r μ ν = 0 ↔ μ = ν := by
  rw [fourierMetric_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    fourierEMetric_eq_zero_iff r huniv]

/-- Convolution sub-additivity of `fourierEMetric` on probability measures (Zolotarev ideal metric
property). -/
theorem fourierEMetric_conv_le (r : ℝ) (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    fourierEMetric r (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) ≤
      fourierEMetric r μ₁ ν₁ + fourierEMetric r μ₂ ν₂ := by
  refine iSup_le fun ⟨ξ, hξ⟩ ↦ ?_
  have hden : 0 ≤ |ξ| ^ r := Real.rpow_nonneg (abs_nonneg ξ) r
  have hsplit : measureFourier (μ₁ ∗ μ₂) ξ - measureFourier (ν₁ ∗ ν₂) ξ =
      (measureFourier μ₁ ξ - measureFourier ν₁ ξ) * measureFourier μ₂ ξ +
        measureFourier ν₁ ξ * (measureFourier μ₂ ξ - measureFourier ν₂ ξ) := by
    rw [measureFourier_conv, measureFourier_conv]
    ring
  have hnorm : ‖measureFourier (μ₁ ∗ μ₂) ξ - measureFourier (ν₁ ∗ ν₂) ξ‖ ≤
      ‖measureFourier μ₁ ξ - measureFourier ν₁ ξ‖ +
        ‖measureFourier μ₂ ξ - measureFourier ν₂ ξ‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖measureFourier μ₁ ξ - measureFourier ν₁ ξ‖ * ‖measureFourier μ₂ ξ‖ ≤
        ‖measureFourier μ₁ ξ - measureFourier ν₁ ξ‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (norm_measureFourier_le_one μ₂ ξ)
    have h2 : ‖measureFourier ν₁ ξ‖ * ‖measureFourier μ₂ ξ - measureFourier ν₂ ξ‖ ≤
        ‖measureFourier μ₂ ξ - measureFourier ν₂ ξ‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (norm_measureFourier_le_one ν₁ ξ)
    exact add_le_add h1 h2
  have hdiv : ‖measureFourier (μ₁ ∗ μ₂) ξ - measureFourier (ν₁ ∗ ν₂) ξ‖ / |ξ| ^ r ≤
      ‖measureFourier μ₁ ξ - measureFourier ν₁ ξ‖ / |ξ| ^ r +
        ‖measureFourier μ₂ ξ - measureFourier ν₂ ξ‖ / |ξ| ^ r := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnorm hden
  calc ENNReal.ofReal (‖measureFourier (μ₁ ∗ μ₂) ξ - measureFourier (ν₁ ∗ ν₂) ξ‖ / |ξ| ^ r)
      ≤ ENNReal.ofReal (‖measureFourier μ₁ ξ - measureFourier ν₁ ξ‖ / |ξ| ^ r +
          ‖measureFourier μ₂ ξ - measureFourier ν₂ ξ‖ / |ξ| ^ r) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal (‖measureFourier μ₁ ξ - measureFourier ν₁ ξ‖ / |ξ| ^ r) +
          ENNReal.ofReal (‖measureFourier μ₂ ξ - measureFourier ν₂ ξ‖ / |ξ| ^ r) :=
        ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hden) (div_nonneg (norm_nonneg _) hden)
    _ ≤ fourierEMetric r μ₁ ν₁ + fourierEMetric r μ₂ ν₂ :=
        add_le_add (ofReal_div_le_fourierEMetric r μ₁ ν₁ hξ)
          (ofReal_div_le_fourierEMetric r μ₂ ν₂ hξ)

/-- Convolution sub-additivity of `fourierMetric` on probability measures when both distances
are finite. -/
theorem fourierMetric_conv_le {r : ℝ} {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h1 : fourierEMetric r μ₁ ν₁ ≠ ⊤) (h2 : fourierEMetric r μ₂ ν₂ ≠ ⊤) :
    fourierMetric r (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) ≤
      fourierMetric r μ₁ ν₁ + fourierMetric r μ₂ ν₂ := by
  have hle := fourierEMetric_conv_le r μ₁ μ₂ ν₁ ν₂
  have hsum : fourierEMetric r μ₁ ν₁ + fourierEMetric r μ₂ ν₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  calc fourierMetric r (μ₁ ∗ μ₂) (ν₁ ∗ ν₂)
      = (fourierEMetric r (μ₁ ∗ μ₂) (ν₁ ∗ ν₂)).toReal := rfl
    _ ≤ (fourierEMetric r μ₁ ν₁ + fourierEMetric r μ₂ ν₂).toReal :=
        ENNReal.toReal_mono hsum hle
    _ = fourierMetric r μ₁ ν₁ + fourierMetric r μ₂ ν₂ := ENNReal.toReal_add h1 h2

/-- Degree-`r` scaling homogeneity of `fourierEMetric` under multiplicative dilation `x ↦ c * x`. -/
theorem fourierEMetric_map_mul {r : ℝ} (hr : 0 < r) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) :
    fourierEMetric r (μ.map (c * ·)) (ν.map (c * ·)) =
      ENNReal.ofReal (|c| ^ r) * fourierEMetric r μ ν := by
  by_cases hc : c = 0
  · subst hc
    have hmap : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
        ρ.map ((0 : ℝ) * ·) = Measure.dirac 0 := by
      intro ρ _
      simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
    rw [hmap μ, hmap ν, fourierEMetric_self, abs_zero, Real.zero_rpow hr.ne',
      ENNReal.ofReal_zero, zero_mul]
  · have habs : 0 < |c| := abs_pos.mpr hc
    have hpow_pos : 0 < |c| ^ r := Real.rpow_pos_of_pos habs r
    have hterm : ∀ ξ : {ξ : ℝ // ξ ≠ 0},
        ENNReal.ofReal (‖measureFourier (μ.map (c * ·)) ξ.1 -
          measureFourier (ν.map (c * ·)) ξ.1‖ / |ξ.1| ^ r) =
        ENNReal.ofReal (|c| ^ r) *
          ENNReal.ofReal (‖measureFourier μ (c * ξ.1) -
            measureFourier ν (c * ξ.1)‖ / |c * ξ.1| ^ r) := by
      intro ⟨ξ, hξ⟩
      rw [measureFourier_map_mul, measureFourier_map_mul, ← ENNReal.ofReal_mul hpow_pos.le]
      congr 1
      rw [abs_mul, Real.mul_rpow habs.le (abs_nonneg ξ)]
      field_simp
    simp_rw [fourierEMetric, hterm, ← ENNReal.mul_iSup]
    congr 1
    let e : {ξ : ℝ // ξ ≠ 0} ≃ {η : ℝ // η ≠ 0} :=
      { toFun := fun ξ ↦ ⟨c * ξ.1, mul_ne_zero hc ξ.2⟩
        invFun := fun η ↦ ⟨c⁻¹ * η.1, mul_ne_zero (inv_ne_zero hc) η.2⟩
        left_inv := fun ⟨ξ, _⟩ ↦ Subtype.ext (by field_simp)
        right_inv := fun ⟨η, _⟩ ↦ Subtype.ext (by field_simp) }
    exact e.iSup_congr fun _ ↦ rfl

/-- Degree-`r` scaling homogeneity of `fourierMetric` under multiplicative dilation `x ↦ c * x`. -/
theorem fourierMetric_map_mul {r : ℝ} (hr : 0 < r) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) :
    fourierMetric r (μ.map (c * ·)) (ν.map (c * ·)) =
      |c| ^ r * fourierMetric r μ ν := by
  rw [fourierMetric_def, fourierEMetric_map_mul hr c, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg c) r), fourierMetric_def]

end FourierMetric

end PaperLib.ProbabilityTheory
