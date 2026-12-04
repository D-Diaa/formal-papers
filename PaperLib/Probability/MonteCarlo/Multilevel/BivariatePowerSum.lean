module

public import PaperLib.Probability.MonteCarlo.Multilevel.PowerSumMoments

/-!
# Bivariate Power Sums, Sample Covariance, and Coupled Variance Factors

This module develops deterministic finite-sample bivariate power sums, Bessel-corrected sample
covariance, population and sample variance-of-sample-covariance factors, coupled level-difference
variance estimators, and finite-sample sign witnesses:

1. **Finite-sample bivariate power sums** (`ProbabilityTheory.bivariatePowerSum`):
   $S^{a,b}(N, x, y) = \sum_{n=0}^{N-1} x_n^a y_n^b$, equipped with `_def`, `@[simp, grind =]`
   `_apply`, boundary evaluations at $N = 0, 1$, sample-count recursion, congruence, symmetry
   (`ProbabilityTheory.bivariatePowerSum_comm`), specialization to univariate
   `ProbabilityTheory.powerSum` at zero exponents and on equal sequences, bilinear homogeneity,
   binomial shift expansion (`ProbabilityTheory.bivariatePowerSum_add_const`), and degree-$4$
   multiple-sum monomial expansions.
2. **Bessel-corrected sample covariance** (`ProbabilityTheory.mcSampleCovariance`):
   $s_N(x, y) = (N - 1)^{-1} \sum_{n=0}^{N-1} (x_n - \bar{x}_N)(y_n - \bar{y}_N)$, with symmetry,
   diagonal specialization to `ProbabilityTheory.mcSampleBesselVariance`, unconditional shift
   invariance, bilinear scaling, the polarization identity
   `ProbabilityTheory.mcSampleBesselVariance_sub_eq_mcSampleCovariance` expressing
   $S_N^2(u) - S_N^2(v) = s_N(u + v, u - v)$, and the exact bivariate power-sum identity
   `ProbabilityTheory.mcSampleCovariance_eq_bivariatePowerSum` for all $N \in \mathbb{N}$.
3. **Population and sample bivariate covariance variance factors**
   (`ProbabilityTheory.bivariateCovPopFactor`, `ProbabilityTheory.bivariateCovSampleFactor`,
   `ProbabilityTheory.coupledVarDiffSampleFactor`):
   $V_{2,N}^{\mathrm{biv}}(\mu_{2,0}, \mu_{0,2}, \mu_{1,1}, \mu_{2,2}) = \mu_{2,2} +
   \frac{\mu_{2,0}\mu_{0,2}}{N - 1} - \frac{N - 2}{N - 1}\mu_{1,1}^2$, its unbiased symmetric
   degree-$4$ sample estimator $\widehat{V}_{2,N}^{\mathrm{biv}}(x, y)$ (totalized to $0$ when
   $N \le 3$), and the coupled difference estimator
   $\widehat{V}_{2,N}^{\mathrm{diff}}(u, v) = \widehat{V}_{2,N}^{\mathrm{biv}}(u + v, u - v)$,
   together with symmetry, bilinear quadratic scaling, unconditional two-parameter translation
   invariance, diagonal specialization to `ProbabilityTheory.mcSampleVarFactor`, boundary
   reductions on $(u, u)$, $(u, 0)$, and $(0, v)$, and explicit $N = 4$ negativity and positivity
   witnesses.

## Main declarations

- `ProbabilityTheory.bivariatePowerSum`, `ProbabilityTheory.bivariatePowerSum_def`,
  `ProbabilityTheory.bivariatePowerSum_apply`, `ProbabilityTheory.bivariatePowerSum_comm`,
  `ProbabilityTheory.bivariatePowerSum_zero_right_exp`,
  `ProbabilityTheory.bivariatePowerSum_zero_left_exp`,
  `ProbabilityTheory.bivariatePowerSum_self_eq_powerSum`,
  `ProbabilityTheory.bivariatePowerSum_const_mul`,
  `ProbabilityTheory.bivariatePowerSum_add_const`
- `ProbabilityTheory.mcSampleCovariance`, `ProbabilityTheory.mcSampleCovariance_def`,
  `ProbabilityTheory.mcSampleCovariance_apply`, `ProbabilityTheory.mcSampleCovariance_comm`,
  `ProbabilityTheory.mcSampleCovariance_self_eq_mcSampleBesselVariance`,
  `ProbabilityTheory.mcSampleCovariance_add_const`,
  `ProbabilityTheory.mcSampleCovariance_const_mul`,
  `ProbabilityTheory.mcSampleBesselVariance_sub_eq_mcSampleCovariance`,
  `ProbabilityTheory.mcSampleCovariance_eq_bivariatePowerSum`
- `ProbabilityTheory.bivariateCovPopFactor`, `ProbabilityTheory.bivariateCovPopFactor_def`,
  `ProbabilityTheory.bivariateCovPopFactor_apply`,
  `ProbabilityTheory.bivariateCovPopFactor_self_eq_sampleVarPopFactor`,
  `ProbabilityTheory.bivariateCovPopFactor_nonneg`
- `ProbabilityTheory.bivariateCovSampleFactor`, `ProbabilityTheory.bivariateCovSampleFactor_def`,
  `ProbabilityTheory.bivariateCovSampleFactor_apply`,
  `ProbabilityTheory.bivariateCovSampleFactor_comm`,
  `ProbabilityTheory.bivariateCovSampleFactor_const_mul`,
  `ProbabilityTheory.bivariateCovSampleFactor_add_const`,
  `ProbabilityTheory.bivariateCovSampleFactor_self_eq_mcSampleVarFactor`
- `ProbabilityTheory.coupledVarDiffSampleFactor`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_def`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_apply`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_self`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_zero_right`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_zero_left`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_const_mul`,
  `ProbabilityTheory.coupledVarDiffSampleFactor_add_const`,
  `ProbabilityTheory.exists_bivariateCovSampleFactor_neg`,
  `ProbabilityTheory.exists_bivariateCovSampleFactor_pos`,
  `ProbabilityTheory.exists_coupledVarDiffSampleFactor_neg`,
  `ProbabilityTheory.exists_coupledVarDiffSampleFactor_pos`
-/

public section

namespace ProbabilityTheory

open Finset

/-! ### Finite-sample bivariate power sums -/

section BivariatePowerSums

/-- The $(a, b)$-th finite-sample bivariate power sum
$S^{a,b}(N, x, y) = \sum_{n=0}^{N-1} x_n^a y_n^b$. -/
noncomputable def bivariatePowerSum (a b N : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, x n ^ a * y n ^ b

/-- Definitional expansion of `ProbabilityTheory.bivariatePowerSum`. -/
theorem bivariatePowerSum_def (a b N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b N x y = ∑ n ∈ Finset.range N, x n ^ a * y n ^ b := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.bivariatePowerSum`. -/
@[simp, grind =]
lemma bivariatePowerSum_apply (a b N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b N x y = ∑ n ∈ Finset.range N, x n ^ a * y n ^ b := by rfl

/-- At $N = 0$ samples, every bivariate power sum vanishes. -/
theorem bivariatePowerSum_zero (a b : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b 0 x y = 0 := by
  simp [bivariatePowerSum_apply]

/-- For a single sample ($N = 1$), the bivariate power sum equals $x_0^a y_0^b$. -/
theorem bivariatePowerSum_one (a b : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b 1 x y = x 0 ^ a * y 0 ^ b := by
  simp [bivariatePowerSum_apply]

/-- Sample-count recursion for `ProbabilityTheory.bivariatePowerSum`. -/
theorem bivariatePowerSum_succ (a b N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b (N + 1) x y = bivariatePowerSum a b N x y + x N ^ a * y N ^ b := by
  simp [bivariatePowerSum_apply, sum_range_succ]

/-- Congruence of `ProbabilityTheory.bivariatePowerSum` on $\{0, \dots, N - 1\}$. -/
theorem bivariatePowerSum_congr {a b N : ℕ} {x₁ x₂ y₁ y₂ : ℕ → ℝ}
    (hx : ∀ n < N, x₁ n = x₂ n) (hy : ∀ n < N, y₁ n = y₂ n) :
    bivariatePowerSum a b N x₁ y₁ = bivariatePowerSum a b N x₂ y₂ := by
  simp only [bivariatePowerSum_apply]
  exact sum_congr rfl fun n hn ↦ by rw [hx n (mem_range.mp hn), hy n (mem_range.mp hn)]

/-- Symmetry of `ProbabilityTheory.bivariatePowerSum` under simultaneous exchange of $(a, b)$ and
$(x, y)$. -/
theorem bivariatePowerSum_comm (a b N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b N x y = bivariatePowerSum b a N y x := by
  simp only [bivariatePowerSum_apply]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- At right exponent $b = 0$, `ProbabilityTheory.bivariatePowerSum` reduces to
`ProbabilityTheory.powerSum` on $x$. -/
theorem bivariatePowerSum_zero_right_exp (a N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum a 0 N x y = powerSum a N x := by
  simp [bivariatePowerSum_apply, powerSum_apply]

/-- At left exponent $a = 0$, `ProbabilityTheory.bivariatePowerSum` reduces to
`ProbabilityTheory.powerSum` on $y$. -/
theorem bivariatePowerSum_zero_left_exp (b N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 b N x y = powerSum b N y := by
  simp [bivariatePowerSum_apply, powerSum_apply]

/-- At exponents $(0, 0)$, `ProbabilityTheory.bivariatePowerSum` equals $(N : \mathbb{R})$. -/
theorem bivariatePowerSum_zero_zero (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 0 N x y = (N : ℝ) := by
  rw [bivariatePowerSum_zero_right_exp, powerSum_zero_left]

/-- On identical sequences $x = y$, `ProbabilityTheory.bivariatePowerSum` reduces to
`ProbabilityTheory.powerSum` of order $a + b$. -/
theorem bivariatePowerSum_self_eq_powerSum (a b N : ℕ) (x : ℕ → ℝ) :
    bivariatePowerSum a b N x x = powerSum (a + b) N x := by
  simp only [bivariatePowerSum_apply, powerSum_apply, pow_add]

/-- Bilinear homogeneity of `ProbabilityTheory.bivariatePowerSum` under
$(x_n, y_n) \mapsto (\alpha x_n, \beta y_n)$. -/
theorem bivariatePowerSum_const_mul (a b N : ℕ) (α β : ℝ) (x y : ℕ → ℝ) :
    bivariatePowerSum a b N (fun n ↦ α * x n) (fun n ↦ β * y n) =
      α ^ a * β ^ b * bivariatePowerSum a b N x y := by
  simp only [bivariatePowerSum_apply, mul_pow, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma bivariatePowerSum_add_const_left (a b N : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    bivariatePowerSum a b N (fun n ↦ x n + c) y =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℝ) * c ^ (a - j) * bivariatePowerSum j b N x y := by
  simp only [bivariatePowerSum_apply]
  have hbin : ∀ n ∈ Finset.range N, (x n + c) ^ a * y n ^ b =
      ∑ j ∈ Finset.range (a + 1), (a.choose j : ℝ) * c ^ (a - j) * (x n ^ j * y n ^ b) := by
    intro n _
    rw [add_pow, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [sum_congr rfl hbin, sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← mul_sum]

/-- Binomial shift expansion of `ProbabilityTheory.bivariatePowerSum` under independent
translations $(x_n, y_n) \mapsto (x_n + c_1, y_n + c_2)$. -/
theorem bivariatePowerSum_add_const (a b N : ℕ) (x y : ℕ → ℝ) (c₁ c₂ : ℝ) :
    bivariatePowerSum a b N (fun n ↦ x n + c₁) (fun n ↦ y n + c₂) =
      ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1),
        (a.choose j : ℝ) * (b.choose k : ℝ) * c₁ ^ (a - j) * c₂ ^ (b - k) *
          bivariatePowerSum j k N x y := by
  rw [bivariatePowerSum_add_const_left]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [bivariatePowerSum_comm j b N x (fun n ↦ y n + c₂), bivariatePowerSum_add_const_left,
    mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [bivariatePowerSum_comm k j N y x]
  ring

/-- Binomial shift expansion of `ProbabilityTheory.bivariatePowerSum` under
$(x_n, y_n) \mapsto (x_n - c_1, y_n - c_2)$. -/
theorem bivariatePowerSum_sub_const (a b N : ℕ) (x y : ℕ → ℝ) (c₁ c₂ : ℝ) :
    bivariatePowerSum a b N (fun n ↦ x n - c₁) (fun n ↦ y n - c₂) =
      ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1),
        (a.choose j : ℝ) * (b.choose k : ℝ) * (-c₁) ^ (a - j) * (-c₂) ^ (b - k) *
          bivariatePowerSum j k N x y := by
  simp_rw [sub_eq_add_neg, bivariatePowerSum_add_const]

private lemma sum_sq_range (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, f n) ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N, f i * f j := by
  rw [sq, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]

/-- Double-sum expansion of $S^{1,1}(N, x, y)^2$. -/
theorem bivariatePowerSum_one_one_sq_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 1 1 N x y ^ 2 =
      ∑ i ∈ range N, ∑ j ∈ range N, x i * y i * x j * y j := by
  rw [bivariatePowerSum_apply, sum_sq_range]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Double-sum expansion of $S^{1,0}(N, x, y) S^{1,2}(N, x, y)$. -/
theorem bivariatePowerSum_one_zero_mul_one_two_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 2 N x y =
      ∑ i ∈ range N, ∑ j ∈ range N, x i * x j * y j * y j := by
  rw [bivariatePowerSum_apply, bivariatePowerSum_apply, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-- Double-sum expansion of $S^{0,1}(N, x, y) S^{2,1}(N, x, y)$. -/
theorem bivariatePowerSum_zero_one_mul_two_one_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 1 N x y * bivariatePowerSum 2 1 N x y =
      ∑ i ∈ range N, ∑ j ∈ range N, y i * x j * x j * y j := by
  rw [bivariatePowerSum_apply, bivariatePowerSum_apply, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-- Double-sum expansion of $S^{0,2}(N, x, y) S^{2,0}(N, x, y)$. -/
theorem bivariatePowerSum_zero_two_mul_two_zero_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 2 N x y * bivariatePowerSum 2 0 N x y =
      ∑ i ∈ range N, ∑ j ∈ range N, y i * y i * x j * x j := by
  rw [bivariatePowerSum_apply, bivariatePowerSum_apply, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-- Threefold-sum expansion of $S^{0,2}(N, x, y) S^{1,0}(N, x, y)^2$. -/
theorem bivariatePowerSum_zero_two_mul_one_zero_sq_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 2 N x y * bivariatePowerSum 1 0 N x y ^ 2 =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, y i * y i * x j * x k := by
  rw [bivariatePowerSum_apply, bivariatePowerSum_apply, sum_sq_range, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Threefold-sum expansion of $S^{0,1}(N, x, y)^2 S^{2,0}(N, x, y)$. -/
theorem bivariatePowerSum_zero_one_sq_mul_two_zero_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 1 N x y ^ 2 * bivariatePowerSum 2 0 N x y =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, y i * y j * x k * x k := by
  rw [bivariatePowerSum_apply, bivariatePowerSum_apply, sum_sq_range, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Threefold-sum expansion of $S^{0,1}(N, x, y) S^{1,0}(N, x, y) S^{1,1}(N, x, y)$. -/
theorem bivariatePowerSum_zero_one_mul_one_zero_mul_one_one_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 1 N x y * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 1 N x y =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, y i * x j * x k * y k := by
  rw [mul_assoc, bivariatePowerSum_apply, bivariatePowerSum_apply, bivariatePowerSum_apply,
    sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Fourfold-sum expansion of $S^{0,1}(N, x, y)^2 S^{1,0}(N, x, y)^2$. -/
theorem bivariatePowerSum_zero_one_sq_mul_one_zero_sq_eq (N : ℕ) (x y : ℕ → ℝ) :
    bivariatePowerSum 0 1 N x y ^ 2 * bivariatePowerSum 1 0 N x y ^ 2 =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, y i * y j * x k * x l := by
  rw [bivariatePowerSum_apply, bivariatePowerSum_apply, sum_sq_range, sum_sq_range, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

end BivariatePowerSums

/-! ### Bessel-corrected sample covariance and variance polarization -/

section SampleCovariance

/-- The Bessel-corrected finite-sample covariance
$s_N(x, y) = (N - 1)^{-1} \sum_{n=0}^{N-1} (x_n - \bar{x}_N)(y_n - \bar{y}_N)$. -/
noncomputable def mcSampleCovariance (N : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ n ∈ Finset.range N, (x n - mcSampleMean N x) * (y n - mcSampleMean N y)

/-- Definitional expansion of `ProbabilityTheory.mcSampleCovariance`. -/
theorem mcSampleCovariance_def (N : ℕ) (x y : ℕ → ℝ) :
    mcSampleCovariance N x y =
      ((N : ℝ) - 1)⁻¹ *
        ∑ n ∈ Finset.range N, (x n - mcSampleMean N x) * (y n - mcSampleMean N y) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mcSampleCovariance`. -/
@[simp, grind =]
lemma mcSampleCovariance_apply (N : ℕ) (x y : ℕ → ℝ) :
    mcSampleCovariance N x y =
      ((N : ℝ) - 1)⁻¹ *
        ∑ n ∈ Finset.range N, (x n - mcSampleMean N x) * (y n - mcSampleMean N y) := by rfl

/-- At $N = 0$ samples, `ProbabilityTheory.mcSampleCovariance` vanishes. -/
theorem mcSampleCovariance_zero (x y : ℕ → ℝ) : mcSampleCovariance 0 x y = 0 := by
  simp [mcSampleCovariance_apply]

/-- For a single sample ($N = 1$), `ProbabilityTheory.mcSampleCovariance` vanishes. -/
theorem mcSampleCovariance_one (x y : ℕ → ℝ) : mcSampleCovariance 1 x y = 0 := by
  simp [mcSampleCovariance_apply]

/-- Congruence of `ProbabilityTheory.mcSampleCovariance` on $\{0, \dots, N - 1\}$. -/
theorem mcSampleCovariance_congr {N : ℕ} {x₁ x₂ y₁ y₂ : ℕ → ℝ}
    (hx : ∀ n < N, x₁ n = x₂ n) (hy : ∀ n < N, y₁ n = y₂ n) :
    mcSampleCovariance N x₁ y₁ = mcSampleCovariance N x₂ y₂ := by
  have hmx : mcSampleMean N x₁ = mcSampleMean N x₂ := by
    simp only [mcSampleMean_apply]
    congr 1
    exact sum_congr rfl fun n hn ↦ hx n (mem_range.mp hn)
  have hmy : mcSampleMean N y₁ = mcSampleMean N y₂ := by
    simp only [mcSampleMean_apply]
    congr 1
    exact sum_congr rfl fun n hn ↦ hy n (mem_range.mp hn)
  simp only [mcSampleCovariance_apply, hmx, hmy]
  congr 1
  exact sum_congr rfl fun n hn ↦ by rw [hx n (mem_range.mp hn), hy n (mem_range.mp hn)]

/-- Symmetry of `ProbabilityTheory.mcSampleCovariance`. -/
theorem mcSampleCovariance_comm (N : ℕ) (x y : ℕ → ℝ) :
    mcSampleCovariance N x y = mcSampleCovariance N y x := by
  simp only [mcSampleCovariance_apply]
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- On identical sequences, `ProbabilityTheory.mcSampleCovariance` equals
`ProbabilityTheory.mcSampleBesselVariance`. -/
theorem mcSampleCovariance_self_eq_mcSampleBesselVariance (N : ℕ) (x : ℕ → ℝ) :
    mcSampleCovariance N x x = mcSampleBesselVariance N x := by
  simp only [mcSampleCovariance_apply, mcSampleBesselVariance_apply, sq]

/-- Unconditional translation invariance of `ProbabilityTheory.mcSampleCovariance` under
independent shifts $(x_n, y_n) \mapsto (x_n + c_1, y_n + c_2)$. -/
theorem mcSampleCovariance_add_const (N : ℕ) (x y : ℕ → ℝ) (c₁ c₂ : ℝ) :
    mcSampleCovariance N (fun n ↦ x n + c₁) (fun n ↦ y n + c₂) = mcSampleCovariance N x y := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [mcSampleCovariance_apply]
  · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    simp only [mcSampleCovariance_apply, mcSampleMean_add_const hN, add_sub_add_right_eq_sub]

/-- Unconditional translation invariance of `ProbabilityTheory.mcSampleCovariance` under
$(x_n, y_n) \mapsto (x_n - c_1, y_n - c_2)$. -/
theorem mcSampleCovariance_sub_const (N : ℕ) (x y : ℕ → ℝ) (c₁ c₂ : ℝ) :
    mcSampleCovariance N (fun n ↦ x n - c₁) (fun n ↦ y n - c₂) = mcSampleCovariance N x y := by
  simp_rw [sub_eq_add_neg, mcSampleCovariance_add_const]

/-- Bilinear scaling of `ProbabilityTheory.mcSampleCovariance` under
$(x_n, y_n) \mapsto (a x_n, b y_n)$. -/
theorem mcSampleCovariance_const_mul (N : ℕ) (a b : ℝ) (x y : ℕ → ℝ) :
    mcSampleCovariance N (fun n ↦ a * x n) (fun n ↦ b * y n) =
      a * b * mcSampleCovariance N x y := by
  simp only [mcSampleCovariance_apply, mcSampleMean_const_mul]
  have hsum : ∑ n ∈ range N, (a * x n - a * mcSampleMean N x) *
        (b * y n - b * mcSampleMean N y) =
      a * b * ∑ n ∈ range N, (x n - mcSampleMean N x) * (y n - mcSampleMean N y) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Centered bilinear cross-product sum identity: for $N \ge 1$,
$\sum_{n=0}^{N-1} (x_n - \bar{x}_N)(y_n - \bar{y}_N) =
\sum_{n=0}^{N-1} x_n y_n - N \bar{x}_N \bar{y}_N$. -/
theorem sum_mul_sub_mcSampleMean {N : ℕ} (hN : 1 ≤ N) (x y : ℕ → ℝ) :
    ∑ n ∈ range N, (x n - mcSampleMean N x) * (y n - mcSampleMean N y) =
      (∑ n ∈ range N, x n * y n) - (N : ℝ) * mcSampleMean N x * mcSampleMean N y := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_x : ∑ n ∈ range N, x n = (N : ℝ) * mcSampleMean N x := by
    rw [mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have hsum_y : ∑ n ∈ range N, y n = (N : ℝ) * mcSampleMean N y := by
    rw [mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  calc ∑ n ∈ range N, (x n - mcSampleMean N x) * (y n - mcSampleMean N y)
      = ∑ n ∈ range N, (x n * y n - mcSampleMean N y * x n - mcSampleMean N x * y n +
          mcSampleMean N x * mcSampleMean N y) :=
        sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ n ∈ range N, x n * y n) - mcSampleMean N y * (∑ n ∈ range N, x n) -
          mcSampleMean N x * (∑ n ∈ range N, y n) +
          (N : ℝ) * (mcSampleMean N x * mcSampleMean N y) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
          card_range, nsmul_eq_mul]
    _ = (∑ n ∈ range N, x n * y n) - (N : ℝ) * mcSampleMean N x * mcSampleMean N y := by
        rw [hsum_x, hsum_y]; ring

/-- Polarization identity expressing the difference of Bessel-corrected sample variances as the
sample covariance of the sum and difference sequences:
$S_N^2(u) - S_N^2(v) = s_N(u + v, u - v)$ for all $N \in \mathbb{N}$. -/
theorem mcSampleBesselVariance_sub_eq_mcSampleCovariance (N : ℕ) (u v : ℕ → ℝ) :
    mcSampleBesselVariance N u - mcSampleBesselVariance N v =
      mcSampleCovariance N (fun n ↦ u n + v n) (fun n ↦ u n - v n) := by
  simp only [mcSampleBesselVariance_apply, mcSampleCovariance_apply, mcSampleMean_add,
    mcSampleMean_sub, ← mul_sub, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Bridge expressing `ProbabilityTheory.mcSampleCovariance` via
`ProbabilityTheory.bivariatePowerSum` for all $N \in \mathbb{N}$, including the totalized cases
$N = 0, 1$. -/
theorem mcSampleCovariance_eq_bivariatePowerSum (N : ℕ) (x y : ℕ → ℝ) :
    mcSampleCovariance N x y =
      ((N : ℝ) * bivariatePowerSum 1 1 N x y -
        bivariatePowerSum 1 0 N x y * bivariatePowerSum 0 1 N x y) /
      ((N : ℝ) * ((N : ℝ) - 1)) := by
  rcases N with _ | _ | m
  · simp [mcSampleCovariance_apply, bivariatePowerSum_apply]
  · simp [mcSampleCovariance_apply, bivariatePowerSum_apply]
  · set M : ℕ := m + 2
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMsub : (M : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
      linarith
    rw [mcSampleCovariance_apply, sum_mul_sub_mcSampleMean (by omega)]
    simp only [mcSampleMean_apply, bivariatePowerSum_apply, pow_zero, pow_one, mul_one, one_mul]
    field_simp [hM0, hMsub]

end SampleCovariance

/-! ### Population and sample bivariate covariance variance factors -/

section BivariateVarianceFactors

/-- Population variance-of-sample-covariance factor
$V_{2,N}^{\mathrm{biv}}(\mu_{2,0}, \mu_{0,2}, \mu_{1,1}, \mu_{2,2}) =
\mu_{2,2} + \frac{\mu_{2,0}\mu_{0,2}}{N - 1} - \frac{N - 2}{N - 1}\mu_{1,1}^2 =
N\,\mathrm{Var}(s_N(X, Y))$. -/
noncomputable def bivariateCovPopFactor (N : ℕ) (μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ) : ℝ :=
  μ₂₂ + μ₂₀ * μ₀₂ / ((N : ℝ) - 1) - (((N : ℝ) - 2) / ((N : ℝ) - 1)) * μ₁₁ ^ 2

/-- Definitional expansion of `ProbabilityTheory.bivariateCovPopFactor`. -/
theorem bivariateCovPopFactor_def (N : ℕ) (μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ) :
    bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ =
      μ₂₂ + μ₂₀ * μ₀₂ / ((N : ℝ) - 1) - (((N : ℝ) - 2) / ((N : ℝ) - 1)) * μ₁₁ ^ 2 := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.bivariateCovPopFactor`. -/
@[simp, grind =]
lemma bivariateCovPopFactor_apply (N : ℕ) (μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ) :
    bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ =
      μ₂₂ + μ₂₀ * μ₀₂ / ((N : ℝ) - 1) - (((N : ℝ) - 2) / ((N : ℝ) - 1)) * μ₁₁ ^ 2 := by rfl

/-- Symmetry of `ProbabilityTheory.bivariateCovPopFactor` in $(\mu_{2,0}, \mu_{0,2})$. -/
theorem bivariateCovPopFactor_comm (N : ℕ) (μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ) :
    bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ = bivariateCovPopFactor N μ₀₂ μ₂₀ μ₁₁ μ₂₂ := by
  simp only [bivariateCovPopFactor_apply]; ring

/-- At $N = 2$, `ProbabilityTheory.bivariateCovPopFactor` equals
$\mu_{2,2} + \mu_{2,0}\mu_{0,2}$. -/
theorem bivariateCovPopFactor_two (μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ) :
    bivariateCovPopFactor 2 μ₂₀ μ₀₂ μ₁₁ μ₂₂ = μ₂₂ + μ₂₀ * μ₀₂ := by
  simp only [bivariateCovPopFactor_apply]; norm_num

/-- Diagonal specialization of `ProbabilityTheory.bivariateCovPopFactor` to
`ProbabilityTheory.sampleVarPopFactor`. -/
theorem bivariateCovPopFactor_self_eq_sampleVarPopFactor (N : ℕ) (μ₂ μ₄ : ℝ) :
    bivariateCovPopFactor N μ₂ μ₂ μ₂ μ₄ = sampleVarPopFactor N μ₂ μ₄ := by
  rcases eq_or_ne N 1 with rfl | hN1
  · simp [bivariateCovPopFactor_apply, sampleVarPopFactor_apply]
  · have hsub : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN1)
    rw [bivariateCovPopFactor_apply, sampleVarPopFactor_apply]
    field_simp [hsub]
    ring

/-- Nonnegativity of `ProbabilityTheory.bivariateCovPopFactor` for $N \ge 2$ under the
Cauchy--Schwarz moment bounds $\mu_{1,1}^2 \le \mu_{2,2}$ and
$\mu_{1,1}^2 \le \mu_{2,0}\mu_{0,2}$. -/
theorem bivariateCovPopFactor_nonneg {N : ℕ} (hN : 2 ≤ N) {μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ}
    (h₂₂ : μ₁₁ ^ 2 ≤ μ₂₂) (h₂₀₀₂ : μ₁₁ ^ 2 ≤ μ₂₀ * μ₀₂) :
    0 ≤ bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hN1_pos
  have hdecomp : bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ =
      (μ₂₂ - μ₁₁ ^ 2) + (μ₂₀ * μ₀₂ - μ₁₁ ^ 2) / ((N : ℝ) - 1) +
        2 * μ₁₁ ^ 2 / ((N : ℝ) - 1) := by
    rw [bivariateCovPopFactor_apply]
    field_simp [hN1_ne]
    ring
  rw [hdecomp]
  have h1 : 0 ≤ μ₂₂ - μ₁₁ ^ 2 := sub_nonneg.mpr h₂₂
  have h2 : 0 ≤ (μ₂₀ * μ₀₂ - μ₁₁ ^ 2) / ((N : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr h₂₀₀₂) hN1_pos.le
  have h3 : 0 ≤ 2 * μ₁₁ ^ 2 / ((N : ℝ) - 1) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hN1_pos.le
  linarith

/-- Symmetric unbiased degree-$4$ sample estimator $\widehat{V}_{2,N}^{\mathrm{biv}}(x, y)$ of
`ProbabilityTheory.bivariateCovPopFactor` for $N \ge 4$ (totalized to $0$ when $N \le 3$). -/
noncomputable def bivariateCovSampleFactor (N : ℕ) (x y : ℕ → ℝ) : ℝ :=
  (((N : ℝ) * (((-(N : ℝ) ^ 2 + (N : ℝ) + 2) * bivariatePowerSum 1 1 N x y ^ 2) +
      ((N : ℝ) - 1) ^ 2 *
        ((N : ℝ) * bivariatePowerSum 2 2 N x y -
          2 * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 2 N x y) +
      ((N : ℝ) - 1) * bivariatePowerSum 0 2 N x y *
        (bivariatePowerSum 1 0 N x y ^ 2 - bivariatePowerSum 2 0 N x y)) +
    bivariatePowerSum 0 1 N x y ^ 2 *
      ((6 - 4 * (N : ℝ)) * bivariatePowerSum 1 0 N x y ^ 2 +
        ((N : ℝ) - 1) * (N : ℝ) * bivariatePowerSum 2 0 N x y) -
    2 * (N : ℝ) * bivariatePowerSum 0 1 N x y *
      (((N : ℝ) - 1) ^ 2 * bivariatePowerSum 2 1 N x y +
        (5 - 3 * (N : ℝ)) * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 1 N x y)) /
    (((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.bivariateCovSampleFactor`. -/
theorem bivariateCovSampleFactor_def (N : ℕ) (x y : ℕ → ℝ) :
    bivariateCovSampleFactor N x y =
      (((N : ℝ) * (((-(N : ℝ) ^ 2 + (N : ℝ) + 2) * bivariatePowerSum 1 1 N x y ^ 2) +
          ((N : ℝ) - 1) ^ 2 *
            ((N : ℝ) * bivariatePowerSum 2 2 N x y -
              2 * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 2 N x y) +
          ((N : ℝ) - 1) * bivariatePowerSum 0 2 N x y *
            (bivariatePowerSum 1 0 N x y ^ 2 - bivariatePowerSum 2 0 N x y)) +
        bivariatePowerSum 0 1 N x y ^ 2 *
          ((6 - 4 * (N : ℝ)) * bivariatePowerSum 1 0 N x y ^ 2 +
            ((N : ℝ) - 1) * (N : ℝ) * bivariatePowerSum 2 0 N x y) -
        2 * (N : ℝ) * bivariatePowerSum 0 1 N x y *
          (((N : ℝ) - 1) ^ 2 * bivariatePowerSum 2 1 N x y +
            (5 - 3 * (N : ℝ)) * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 1 N x y)) /
        (((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ))) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.bivariateCovSampleFactor`. -/
@[simp, grind =]
lemma bivariateCovSampleFactor_apply (N : ℕ) (x y : ℕ → ℝ) :
    bivariateCovSampleFactor N x y =
      (((N : ℝ) * (((-(N : ℝ) ^ 2 + (N : ℝ) + 2) * bivariatePowerSum 1 1 N x y ^ 2) +
          ((N : ℝ) - 1) ^ 2 *
            ((N : ℝ) * bivariatePowerSum 2 2 N x y -
              2 * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 2 N x y) +
          ((N : ℝ) - 1) * bivariatePowerSum 0 2 N x y *
            (bivariatePowerSum 1 0 N x y ^ 2 - bivariatePowerSum 2 0 N x y)) +
        bivariatePowerSum 0 1 N x y ^ 2 *
          ((6 - 4 * (N : ℝ)) * bivariatePowerSum 1 0 N x y ^ 2 +
            ((N : ℝ) - 1) * (N : ℝ) * bivariatePowerSum 2 0 N x y) -
        2 * (N : ℝ) * bivariatePowerSum 0 1 N x y *
          (((N : ℝ) - 1) ^ 2 * bivariatePowerSum 2 1 N x y +
            (5 - 3 * (N : ℝ)) * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 1 N x y)) /
        (((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ))) := by rfl

/-- At $N = 0$, `ProbabilityTheory.bivariateCovSampleFactor` vanishes. -/
theorem bivariateCovSampleFactor_zero (x y : ℕ → ℝ) :
    bivariateCovSampleFactor 0 x y = 0 := by
  simp [bivariateCovSampleFactor_apply]

/-- At $N = 1$, `ProbabilityTheory.bivariateCovSampleFactor` vanishes. -/
theorem bivariateCovSampleFactor_one (x y : ℕ → ℝ) :
    bivariateCovSampleFactor 1 x y = 0 := by
  simp [bivariateCovSampleFactor_apply]

/-- At $N = 2$, `ProbabilityTheory.bivariateCovSampleFactor` vanishes. -/
theorem bivariateCovSampleFactor_two (x y : ℕ → ℝ) :
    bivariateCovSampleFactor 2 x y = 0 := by
  simp [bivariateCovSampleFactor_apply]

/-- At $N = 3$, `ProbabilityTheory.bivariateCovSampleFactor` vanishes. -/
theorem bivariateCovSampleFactor_three (x y : ℕ → ℝ) :
    bivariateCovSampleFactor 3 x y = 0 := by
  simp [bivariateCovSampleFactor_apply]

/-- Congruence of `ProbabilityTheory.bivariateCovSampleFactor` on $\{0, \dots, N - 1\}$. -/
theorem bivariateCovSampleFactor_congr {N : ℕ} {x₁ x₂ y₁ y₂ : ℕ → ℝ}
    (hx : ∀ n < N, x₁ n = x₂ n) (hy : ∀ n < N, y₁ n = y₂ n) :
    bivariateCovSampleFactor N x₁ y₁ = bivariateCovSampleFactor N x₂ y₂ := by
  simp only [bivariateCovSampleFactor_apply, bivariatePowerSum_congr hx hy]

/-- Exact symmetry of `ProbabilityTheory.bivariateCovSampleFactor` in $(x, y)$. -/
theorem bivariateCovSampleFactor_comm (N : ℕ) (x y : ℕ → ℝ) :
    bivariateCovSampleFactor N x y = bivariateCovSampleFactor N y x := by
  have h11 := bivariatePowerSum_comm 1 1 N x y
  have h22 := bivariatePowerSum_comm 2 2 N x y
  have h10 := bivariatePowerSum_comm 1 0 N x y
  have h12 := bivariatePowerSum_comm 1 2 N x y
  have h02 := bivariatePowerSum_comm 0 2 N x y
  have h20 := bivariatePowerSum_comm 2 0 N x y
  have h01 := bivariatePowerSum_comm 0 1 N x y
  have h21 := bivariatePowerSum_comm 2 1 N x y
  simp only [bivariateCovSampleFactor_apply, h11, h22, h10, h12, h02, h20, h01, h21]
  ring

/-- Bilinear quadratic homogeneity of `ProbabilityTheory.bivariateCovSampleFactor` under
$(x_n, y_n) \mapsto (a x_n, b y_n)$. -/
theorem bivariateCovSampleFactor_const_mul (N : ℕ) (a b : ℝ) (x y : ℕ → ℝ) :
    bivariateCovSampleFactor N (fun n ↦ a * x n) (fun n ↦ b * y n) =
      a ^ 2 * b ^ 2 * bivariateCovSampleFactor N x y := by
  simp only [bivariateCovSampleFactor_apply, bivariatePowerSum_const_mul]
  ring

private lemma bivariatePowerSum_shift_zero (b N : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    bivariatePowerSum 0 b N (fun n ↦ x n + c) y = bivariatePowerSum 0 b N x y := by
  simp [bivariatePowerSum_apply]

private lemma bivariatePowerSum_shift_one (b N : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    bivariatePowerSum 1 b N (fun n ↦ x n + c) y =
      bivariatePowerSum 1 b N x y + c * bivariatePowerSum 0 b N x y := by
  rw [bivariatePowerSum_add_const_left, sum_range_succ, sum_range_one]
  norm_num [Nat.choose]; ring

private lemma bivariatePowerSum_shift_two (b N : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    bivariatePowerSum 2 b N (fun n ↦ x n + c) y =
      bivariatePowerSum 2 b N x y + 2 * c * bivariatePowerSum 1 b N x y +
        c ^ 2 * bivariatePowerSum 0 b N x y := by
  rw [bivariatePowerSum_add_const_left, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num [Nat.choose]; ring

private lemma bivariateCovSampleFactor_add_const_left (N : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    bivariateCovSampleFactor N (fun n ↦ x n + c) y = bivariateCovSampleFactor N x y := by
  simp only [bivariateCovSampleFactor_apply, bivariatePowerSum_shift_zero,
    bivariatePowerSum_shift_one, bivariatePowerSum_shift_two, bivariatePowerSum_zero_zero]
  ring

/-- Unconditional two-parameter translation invariance of
`ProbabilityTheory.bivariateCovSampleFactor` under $(x_n, y_n) \mapsto (x_n + c_1, y_n + c_2)$
for all $N \in \mathbb{N}$. -/
theorem bivariateCovSampleFactor_add_const (N : ℕ) (x y : ℕ → ℝ) (c₁ c₂ : ℝ) :
    bivariateCovSampleFactor N (fun n ↦ x n + c₁) (fun n ↦ y n + c₂) =
      bivariateCovSampleFactor N x y := by
  rw [bivariateCovSampleFactor_add_const_left, bivariateCovSampleFactor_comm,
    bivariateCovSampleFactor_add_const_left, bivariateCovSampleFactor_comm]

/-- Unconditional two-parameter translation invariance of
`ProbabilityTheory.bivariateCovSampleFactor` under $(x_n, y_n) \mapsto (x_n - c_1, y_n - c_2)$. -/
theorem bivariateCovSampleFactor_sub_const (N : ℕ) (x y : ℕ → ℝ) (c₁ c₂ : ℝ) :
    bivariateCovSampleFactor N (fun n ↦ x n - c₁) (fun n ↦ y n - c₂) =
      bivariateCovSampleFactor N x y := by
  simp_rw [sub_eq_add_neg, bivariateCovSampleFactor_add_const]

/-- `ProbabilityTheory.bivariateCovSampleFactor` vanishes whenever its first sequence is
constant. -/
theorem bivariateCovSampleFactor_const_left (N : ℕ) (c : ℝ) (y : ℕ → ℝ) :
    bivariateCovSampleFactor N (fun _ ↦ c) y = 0 := by
  have h : (fun _ : ℕ ↦ c) = fun n ↦ (0 : ℝ) * 0 + c := by ext; ring
  have hy : y = fun n ↦ (1 : ℝ) * y n + 0 := by ext; ring
  conv_lhs => rw [h, hy]
  rw [bivariateCovSampleFactor_add_const, bivariateCovSampleFactor_const_mul]
  ring

/-- `ProbabilityTheory.bivariateCovSampleFactor` vanishes whenever its second sequence is
constant. -/
theorem bivariateCovSampleFactor_const_right (N : ℕ) (x : ℕ → ℝ) (c : ℝ) :
    bivariateCovSampleFactor N x (fun _ ↦ c) = 0 := by
  rw [bivariateCovSampleFactor_comm, bivariateCovSampleFactor_const_left]

/-- Diagonal specialization: on identical sequences $x = y = u$,
`ProbabilityTheory.bivariateCovSampleFactor` coincides with
`ProbabilityTheory.mcSampleVarFactor` for all $N \in \mathbb{N}$. -/
theorem bivariateCovSampleFactor_self_eq_mcSampleVarFactor (N : ℕ) (u : ℕ → ℝ) :
    bivariateCovSampleFactor N u u = mcSampleVarFactor N u := by
  rcases N with _ | _ | _ | _ | m
  · simp
  · simp
  · simp
  · simp
  · set M : ℕ := m + 4
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM1 : (M : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
      linarith
    have hM2 : (M : ℝ) - 2 ≠ 0 := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
      linarith
    have hM3 : (M : ℝ) - 3 ≠ 0 := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
      linarith
    simp only [bivariateCovSampleFactor_apply, bivariatePowerSum_self_eq_powerSum,
      mcSampleVarFactor_apply, hStat4_apply, polyache22_apply]
    field_simp [hM0, hM1, hM2, hM3]
    ring

/-- Coupled level-difference variance-of-variance estimator
$\widehat{V}_{2,N}^{\mathrm{diff}}(u, v) =
\widehat{V}_{2,N}^{\mathrm{biv}}(u + v, u - v)$, which estimates
$N\,\mathrm{Var}(S_N^2(U) - S_N^2(V))$ for $N \ge 4$. -/
noncomputable def coupledVarDiffSampleFactor (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  bivariateCovSampleFactor N (fun n ↦ u n + v n) (fun n ↦ u n - v n)

/-- Definitional expansion of `ProbabilityTheory.coupledVarDiffSampleFactor`. -/
theorem coupledVarDiffSampleFactor_def (N : ℕ) (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor N u v =
      bivariateCovSampleFactor N (fun n ↦ u n + v n) (fun n ↦ u n - v n) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.coupledVarDiffSampleFactor`. -/
@[simp, grind =]
lemma coupledVarDiffSampleFactor_apply (N : ℕ) (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor N u v =
      bivariateCovSampleFactor N (fun n ↦ u n + v n) (fun n ↦ u n - v n) := by rfl

/-- At $N = 0$, `ProbabilityTheory.coupledVarDiffSampleFactor` vanishes. -/
theorem coupledVarDiffSampleFactor_zero (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor 0 u v = 0 := by simp

/-- At $N = 1$, `ProbabilityTheory.coupledVarDiffSampleFactor` vanishes. -/
theorem coupledVarDiffSampleFactor_one (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor 1 u v = 0 := by simp

/-- At $N = 2$, `ProbabilityTheory.coupledVarDiffSampleFactor` vanishes. -/
theorem coupledVarDiffSampleFactor_two (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor 2 u v = 0 := by simp

/-- At $N = 3$, `ProbabilityTheory.coupledVarDiffSampleFactor` vanishes. -/
theorem coupledVarDiffSampleFactor_three (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor 3 u v = 0 := by simp

/-- Congruence of `ProbabilityTheory.coupledVarDiffSampleFactor` on $\{0, \dots, N - 1\}$. -/
theorem coupledVarDiffSampleFactor_congr {N : ℕ} {u₁ u₂ v₁ v₂ : ℕ → ℝ}
    (hu : ∀ n < N, u₁ n = u₂ n) (hv : ∀ n < N, v₁ n = v₂ n) :
    coupledVarDiffSampleFactor N u₁ v₁ = coupledVarDiffSampleFactor N u₂ v₂ := by
  rw [coupledVarDiffSampleFactor_apply, coupledVarDiffSampleFactor_apply]
  exact bivariateCovSampleFactor_congr
    (fun n hn ↦ by rw [hu n hn, hv n hn]) (fun n hn ↦ by rw [hu n hn, hv n hn])

/-- Symmetry of `ProbabilityTheory.coupledVarDiffSampleFactor` in $(u, v)$. -/
theorem coupledVarDiffSampleFactor_comm (N : ℕ) (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor N u v = coupledVarDiffSampleFactor N v u := by
  rw [coupledVarDiffSampleFactor_apply, coupledVarDiffSampleFactor_apply]
  have h1 : (fun n ↦ v n + u n) = fun n ↦ (1 : ℝ) * (u n + v n) := by ext; ring
  have h2 : (fun n ↦ v n - u n) = fun n ↦ (-1 : ℝ) * (u n - v n) := by ext; ring
  rw [h1, h2, bivariateCovSampleFactor_const_mul]
  norm_num

/-- On identical sequences $u = v$, `ProbabilityTheory.coupledVarDiffSampleFactor` vanishes. -/
theorem coupledVarDiffSampleFactor_self (N : ℕ) (u : ℕ → ℝ) :
    coupledVarDiffSampleFactor N u u = 0 := by
  rw [coupledVarDiffSampleFactor_apply]
  have h0 : (fun n ↦ u n - u n) = fun _ ↦ (0 : ℝ) := by ext; ring
  rw [h0, bivariateCovSampleFactor_const_right]

/-- When $v \equiv 0$, `ProbabilityTheory.coupledVarDiffSampleFactor` reduces to
`ProbabilityTheory.mcSampleVarFactor` on $u$. -/
theorem coupledVarDiffSampleFactor_zero_right (N : ℕ) (u : ℕ → ℝ) :
    coupledVarDiffSampleFactor N u (fun _ ↦ 0) = mcSampleVarFactor N u := by
  simp only [coupledVarDiffSampleFactor_apply, add_zero, sub_zero,
    bivariateCovSampleFactor_self_eq_mcSampleVarFactor]

/-- When $u \equiv 0$, `ProbabilityTheory.coupledVarDiffSampleFactor` reduces to
`ProbabilityTheory.mcSampleVarFactor` on $v$. -/
theorem coupledVarDiffSampleFactor_zero_left (N : ℕ) (v : ℕ → ℝ) :
    coupledVarDiffSampleFactor N (fun _ ↦ 0) v = mcSampleVarFactor N v := by
  rw [coupledVarDiffSampleFactor_comm, coupledVarDiffSampleFactor_zero_right]

/-- Degree-$4$ homogeneity of `ProbabilityTheory.coupledVarDiffSampleFactor` under simultaneous
scaling $(u_n, v_n) \mapsto (a u_n, a v_n)$. -/
theorem coupledVarDiffSampleFactor_const_mul (N : ℕ) (a : ℝ) (u v : ℕ → ℝ) :
    coupledVarDiffSampleFactor N (fun n ↦ a * u n) (fun n ↦ a * v n) =
      a ^ 4 * coupledVarDiffSampleFactor N u v := by
  rw [coupledVarDiffSampleFactor_apply, coupledVarDiffSampleFactor_apply]
  have h1 : (fun n ↦ a * u n + a * v n) = fun n ↦ a * (u n + v n) := by ext; ring
  have h2 : (fun n ↦ a * u n - a * v n) = fun n ↦ a * (u n - v n) := by ext; ring
  rw [h1, h2, bivariateCovSampleFactor_const_mul]
  ring

/-- Unconditional translation invariance of `ProbabilityTheory.coupledVarDiffSampleFactor` under
independent shifts $(u_n, v_n) \mapsto (u_n + c_1, v_n + c_2)$ for all $N \in \mathbb{N}$. -/
theorem coupledVarDiffSampleFactor_add_const (N : ℕ) (u v : ℕ → ℝ) (c₁ c₂ : ℝ) :
    coupledVarDiffSampleFactor N (fun n ↦ u n + c₁) (fun n ↦ v n + c₂) =
      coupledVarDiffSampleFactor N u v := by
  rw [coupledVarDiffSampleFactor_apply, coupledVarDiffSampleFactor_apply]
  have h1 : (fun n ↦ u n + c₁ + (v n + c₂)) = fun n ↦ u n + v n + (c₁ + c₂) := by ext; ring
  have h2 : (fun n ↦ u n + c₁ - (v n + c₂)) = fun n ↦ u n - v n + (c₁ - c₂) := by ext; ring
  rw [h1, h2, bivariateCovSampleFactor_add_const]

/-- Unconditional translation invariance of `ProbabilityTheory.coupledVarDiffSampleFactor` under
$(u_n, v_n) \mapsto (u_n - c_1, v_n - c_2)$. -/
theorem coupledVarDiffSampleFactor_sub_const (N : ℕ) (u v : ℕ → ℝ) (c₁ c₂ : ℝ) :
    coupledVarDiffSampleFactor N (fun n ↦ u n - c₁) (fun n ↦ v n - c₂) =
      coupledVarDiffSampleFactor N u v := by
  simp_rw [sub_eq_add_neg, coupledVarDiffSampleFactor_add_const]

/-- Exact evaluation of the $N = 4$ negativity witness for
`ProbabilityTheory.bivariateCovSampleFactor` on $x = y = (-1, -1, 1, 1)$. -/
theorem bivariateCovSampleFactor_four_neg_witness_eq :
    bivariateCovSampleFactor 4
      (fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1)
      (fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1) = -32 / 9 := by
  rw [bivariateCovSampleFactor_self_eq_mcSampleVarFactor, mcSampleVarFactor_four_neg_witness_eq]

/-- Finite-sample negativity witness for `ProbabilityTheory.bivariateCovSampleFactor` at $N = 4$:
the estimator can take strictly negative values ($-32 / 9 < 0$) even though
`ProbabilityTheory.bivariateCovPopFactor` is nonnegative on $L^4$ random pairs. -/
theorem exists_bivariateCovSampleFactor_neg :
    ∃ x y : ℕ → ℝ,
      bivariateCovSampleFactor 4 x y = -32 / 9 ∧ bivariateCovSampleFactor 4 x y < 0 := by
  refine ⟨fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1,
    fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1,
    bivariateCovSampleFactor_four_neg_witness_eq, ?_⟩
  rw [bivariateCovSampleFactor_four_neg_witness_eq]; norm_num

/-- Exact evaluation of the $N = 4$ positivity witness for
`ProbabilityTheory.bivariateCovSampleFactor` on $x = (-1, -1, 1, 1)$ and $y = (1, -1, 1, -1)$. -/
theorem bivariateCovSampleFactor_four_pos_witness_eq :
    bivariateCovSampleFactor 4
      (fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1)
      (fun i ↦ if i = 1 ∨ i = 3 then (-1 : ℝ) else 1) = 16 / 3 := by
  simp only [bivariateCovSampleFactor_apply, bivariatePowerSum_apply, sum_range_succ,
    sum_range_zero]
  norm_num

/-- Finite-sample positivity witness for `ProbabilityTheory.bivariateCovSampleFactor` at $N = 4$
on orthogonal sign sequences: $\widehat{V}_{2,4}^{\mathrm{biv}}(x, y) = 16 / 3 > 0$. -/
theorem exists_bivariateCovSampleFactor_pos :
    ∃ x y : ℕ → ℝ,
      bivariateCovSampleFactor 4 x y = 16 / 3 ∧ 0 < bivariateCovSampleFactor 4 x y := by
  refine ⟨fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1,
    fun i ↦ if i = 1 ∨ i = 3 then (-1 : ℝ) else 1,
    bivariateCovSampleFactor_four_pos_witness_eq, ?_⟩
  rw [bivariateCovSampleFactor_four_pos_witness_eq]; norm_num

/-- Exact evaluation of the $N = 4$ negativity witness for
`ProbabilityTheory.coupledVarDiffSampleFactor` on distinct nonconstant sequences
$u = (-1, -1, 1, 1)$ and $v = (-1/2, -1/2, 1/2, 1/2)$. -/
theorem coupledVarDiffSampleFactor_four_neg_witness_eq :
    coupledVarDiffSampleFactor 4
      (fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1)
      (fun i ↦ if i = 0 ∨ i = 1 then (-1 / 2 : ℝ) else 1 / 2) = -2 := by
  simp only [coupledVarDiffSampleFactor_apply, bivariateCovSampleFactor_apply,
    bivariatePowerSum_apply, sum_range_succ, sum_range_zero]
  norm_num

/-- Finite-sample negativity witness for `ProbabilityTheory.coupledVarDiffSampleFactor` at
$N = 4$: $\widehat{V}_{2,4}^{\mathrm{diff}}(u, v) = -2 < 0$. -/
theorem exists_coupledVarDiffSampleFactor_neg :
    ∃ u v : ℕ → ℝ,
      coupledVarDiffSampleFactor 4 u v = -2 ∧ coupledVarDiffSampleFactor 4 u v < 0 := by
  refine ⟨fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1,
    fun i ↦ if i = 0 ∨ i = 1 then (-1 / 2 : ℝ) else 1 / 2,
    coupledVarDiffSampleFactor_four_neg_witness_eq, ?_⟩
  rw [coupledVarDiffSampleFactor_four_neg_witness_eq]; norm_num

/-- Exact evaluation of the $N = 4$ positivity witness for
`ProbabilityTheory.coupledVarDiffSampleFactor` on $u = (0, -1, 1, 0)$ and $v = (-1, 0, 0, 1)$. -/
theorem coupledVarDiffSampleFactor_four_pos_witness_eq :
    coupledVarDiffSampleFactor 4
      (fun i ↦ if i = 1 then (-1 : ℝ) else if i = 2 then 1 else 0)
      (fun i ↦ if i = 0 then (-1 : ℝ) else if i = 3 then 1 else 0) = 16 / 3 := by
  simp only [coupledVarDiffSampleFactor_apply, bivariateCovSampleFactor_apply,
    bivariatePowerSum_apply, sum_range_succ, sum_range_zero]
  norm_num

/-- Finite-sample positivity witness for `ProbabilityTheory.coupledVarDiffSampleFactor` at
$N = 4$: $\widehat{V}_{2,4}^{\mathrm{diff}}(u, v) = 16 / 3 > 0$. -/
theorem exists_coupledVarDiffSampleFactor_pos :
    ∃ u v : ℕ → ℝ,
      coupledVarDiffSampleFactor 4 u v = 16 / 3 ∧ 0 < coupledVarDiffSampleFactor 4 u v := by
  refine ⟨fun i ↦ if i = 1 then (-1 : ℝ) else if i = 2 then 1 else 0,
    fun i ↦ if i = 0 then (-1 : ℝ) else if i = 3 then 1 else 0,
    coupledVarDiffSampleFactor_four_pos_witness_eq, ?_⟩
  rw [coupledVarDiffSampleFactor_four_pos_witness_eq]; norm_num

end BivariateVarianceFactors

end ProbabilityTheory
