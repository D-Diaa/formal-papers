module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Sup

/-!
# Wonham Drift Filter for Finite-State Signals in Brownian Noise

This module formalizes the Bayesian filtering theory (Wonham filter) for observing a discrete
finite-state signal $X$ corrupted by additive Brownian noise $\xi_t = \sigma X t + B_t$, together
with measure-change expectations, Gaussian cumulative-distribution formulas on intervals, Markov
sufficiency of $\xi_T$ over the path history $\{\xi_s\}_{0 \le s \le T}$, long-time posterior
consistency, unimodality of interior posterior shares, and the deterministic time-dependent
information-rate extension.

## Main declarations

- **Algebraic Wonham filter and symmetries**:
  - `ProbabilityTheory.wonhamWeight`, `ProbabilityTheory.wonhamDenom`,
    `ProbabilityTheory.wonhamPosterior`, `ProbabilityTheory.wonhamThreshold`
  - `ProbabilityTheory.gaussianPDFReal_drift_eq_mul_wonhamWeight`,
    `ProbabilityTheory.wonhamPosterior_eq_of_gaussianPDFReal`
  - `ProbabilityTheory.wonhamPosterior_add_const`,
    `ProbabilityTheory.wonhamPosterior_mul_const`
  - `ProbabilityTheory.wonhamThreshold_symm`,
    `ProbabilityTheory.wonhamPosterior_lt_iff_of_lt`,
    `ProbabilityTheory.wonhamPosterior_lt_iff_of_gt`
- **Signal-plus-noise process, measure change, and Bayes optimality**:
  `ProbabilityTheory.driftSignalProcess`, `ProbabilityTheory.map_driftSignalProcess`,
  `ProbabilityTheory.probReal_driftSignalProcess_eq_sum`,
  `ProbabilityTheory.probReal_driftSignalProcess_eq_integral_wonhamDenom`,
  `ProbabilityTheory.integral_comp_driftSignalProcess_eq_integral_wonhamDenom`,
  `ProbabilityTheory.probReal_Ioo_driftSignalProcess`,
  `ProbabilityTheory.probReal_Iio_driftSignalProcess`,
  `ProbabilityTheory.probReal_Ioi_driftSignalProcess`,
  `ProbabilityTheory.condExp_indicator_eq_wonhamPosterior`,
  `ProbabilityTheory.condExp_indicator_eq_wonhamPosterior_history`.
- **Long-time consistency, monotonicity, and unimodality**:
  `ProbabilityTheory.ae_tendsto_driftSignalProcess_div`,
  `ProbabilityTheory.ae_tendsto_wonhamPosterior_self`,
  `ProbabilityTheory.hasDerivAt_wonhamPosterior`,
  `ProbabilityTheory.strictAnti_wonhamPosterior_of_min`,
  `ProbabilityTheory.strictMono_wonhamPosterior_of_max`,
  `ProbabilityTheory.existsUnique_wonhamPosterior_criticalPoint`,
  `ProbabilityTheory.wonhamPosterior_le_criticalPoint`,
  `ProbabilityTheory.wonhamPosterior_criticalPoint_lt_one`,
  `ProbabilityTheory.probReal_wonhamPosterior_max_eq_zero_of_criticalPoint_lt`.
- **Time-dependent rate and domain-authentic witness**:
  `ProbabilityTheory.timeDepWonhamWeight`, `ProbabilityTheory.timeDepWonhamDenom`,
  `ProbabilityTheory.timeDepWonhamPosterior`,
  `ProbabilityTheory.condExp_indicator_eq_timeDepWonhamPosterior`,
  `ProbabilityTheory.exists_nontrivial_wonhamDrift_witness`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Algebraic Wonham Filter and Thresholds -/

section Algebraic

/-- Exponential Radon–Nikodym weight `exp (σ * x * ξ - (1 / 2) * σ ^ 2 * x ^ 2 * t)` for the
Wonham drift filter. -/
def wonhamWeight (σ x t ξ : ℝ) : ℝ := Real.exp (σ * x * ξ - (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * t)

/-- Definitional unfolding of `wonhamWeight`. -/
theorem wonhamWeight_def (σ x t ξ : ℝ) :
    wonhamWeight σ x t ξ = Real.exp (σ * x * ξ - (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * t) := rfl

/-- Pointwise evaluation lemma for `wonhamWeight`. -/
@[simp, grind =]
theorem wonhamWeight_apply (σ x t ξ : ℝ) :
    wonhamWeight σ x t ξ = Real.exp (σ * x * ξ - (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * t) := rfl

/-- `wonhamWeight` is strictly positive everywhere. -/
theorem wonhamWeight_pos (σ x t ξ : ℝ) : 0 < wonhamWeight σ x t ξ := Real.exp_pos _

/-- Continuity of `ξ ↦ wonhamWeight σ x t ξ`. -/
@[fun_prop]
theorem continuous_wonhamWeight (σ x t : ℝ) : Continuous (wonhamWeight σ x t) := by
  unfold wonhamWeight; fun_prop

/-- Measurability of `ξ ↦ wonhamWeight σ x t ξ`. -/
@[fun_prop]
theorem measurable_wonhamWeight (σ x t : ℝ) : Measurable (wonhamWeight σ x t) :=
  (continuous_wonhamWeight σ x t).measurable

/-- Gaussian density ratio: for `0 < t`, the `N(σ * x * t, t)` density at `ξ` factors as the
centered `N(0, t)` density times `wonhamWeight σ x t ξ`. -/
theorem gaussianPDFReal_drift_eq_mul_wonhamWeight (σ x : ℝ) {t : ℝ≥0} (ht : 0 < t) (ξ : ℝ) :
    gaussianPDFReal (σ * x * (t : ℝ)) t ξ =
      gaussianPDFReal 0 t ξ * wonhamWeight σ x (t : ℝ) ξ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  simp only [gaussianPDFReal, wonhamWeight_def, sub_zero]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2; field_simp [ht_pos.ne']; ring

/-- Pairwise Wonham crossover threshold `z_{kj}` where posterior shares of `k` and `j` coincide:
`z_{kj} = (log (p j / p k) + (1 / 2) * σ ^ 2 * (x k ^ 2 - x j ^ 2) * t) / (σ * (x k - x j))`. -/
def wonhamThreshold {ι : Type*} (p x : ι → ℝ) (σ t : ℝ) (k j : ι) : ℝ :=
  (Real.log (p j / p k) + (1 / 2 : ℝ) * σ ^ 2 * (x k ^ 2 - x j ^ 2) * t) / (σ * (x k - x j))

/-- Definitional unfolding of `wonhamThreshold`. -/
theorem wonhamThreshold_def {ι : Type*} (p x : ι → ℝ) (σ t : ℝ) (k j : ι) :
    wonhamThreshold p x σ t k j =
      (Real.log (p j / p k) + (1 / 2 : ℝ) * σ ^ 2 * (x k ^ 2 - x j ^ 2) * t) /
        (σ * (x k - x j)) := rfl

/-- Symmetry `z_{kj} = z_{jk}` for positive priors. -/
theorem wonhamThreshold_symm {ι : Type*} {p : ι → ℝ} (x : ι → ℝ) {σ t : ℝ} {k j : ι}
    (hpk : 0 < p k) (hpj : 0 < p j) :
    wonhamThreshold p x σ t k j = wonhamThreshold p x σ t j k := by
  rw [wonhamThreshold_def, wonhamThreshold_def]
  have hlog : Real.log (p j / p k) = -Real.log (p k / p j) := by
    rw [Real.log_div hpj.ne' hpk.ne', Real.log_div hpk.ne' hpj.ne']; ring
  rw [hlog]
  by_cases hσ : σ = 0
  · simp [hσ]
  · by_cases hxk : x k = x j
    · simp [hxk]
    · have h1 : σ * (x k - x j) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.mpr hxk)
      have h2 : σ * (x j - x k) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.mpr (Ne.symm hxk))
      field_simp [h1, h2]; ring

variable {ι : Type*} [Fintype ι]

/-- Normalization denominator `∑ j, p j * wonhamWeight σ (x j) t ξ` of the Wonham filter. -/
def wonhamDenom (p x : ι → ℝ) (σ t ξ : ℝ) : ℝ := ∑ j, p j * wonhamWeight σ (x j) t ξ
/-- Definitional unfolding of `wonhamDenom`. -/
theorem wonhamDenom_def (p x : ι → ℝ) (σ t ξ : ℝ) :
    wonhamDenom p x σ t ξ = ∑ j, p j * wonhamWeight σ (x j) t ξ := rfl
/-- `wonhamDenom` is nonnegative when all prior weights are nonnegative. -/
theorem wonhamDenom_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ι → ℝ) (σ t ξ : ℝ) :
    0 ≤ wonhamDenom p x σ t ξ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (wonhamWeight_pos _ _ _ _).le
/-- `wonhamDenom` is strictly positive when all prior weights are nonnegative and at least one
is positive. -/
theorem wonhamDenom_pos {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (x : ι → ℝ) (σ t ξ : ℝ) : 0 < wonhamDenom p x σ t ξ := by
  obtain ⟨j, hj⟩ := hp_pos
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hp k) (wonhamWeight_pos _ _ _ _).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (wonhamWeight_pos _ _ _ _)⟩
/-- Continuity of `ξ ↦ wonhamDenom p x σ t ξ`. -/
@[fun_prop]
theorem continuous_wonhamDenom (p x : ι → ℝ) (σ t : ℝ) : Continuous (wonhamDenom p x σ t) := by
  unfold wonhamDenom; fun_prop
/-- Measurability of `ξ ↦ wonhamDenom p x σ t ξ`. -/
@[fun_prop]
theorem measurable_wonhamDenom (p x : ι → ℝ) (σ t : ℝ) : Measurable (wonhamDenom p x σ t) :=
  (continuous_wonhamDenom p x σ t).measurable

/-- Wonham posterior probability of state `i` given signal values `x`, prior `p`, rate `σ`,
time `t`, and observation `ξ`. -/
def wonhamPosterior (p x : ι → ℝ) (σ t ξ : ℝ) (i : ι) : ℝ :=
  p i * wonhamWeight σ (x i) t ξ / wonhamDenom p x σ t ξ
/-- Definitional unfolding of `wonhamPosterior`. -/
theorem wonhamPosterior_def (p x : ι → ℝ) (σ t ξ : ℝ) (i : ι) :
    wonhamPosterior p x σ t ξ i = p i * wonhamWeight σ (x i) t ξ / wonhamDenom p x σ t ξ := rfl
/-- `wonhamPosterior` is nonnegative when prior weights are nonnegative. -/
theorem wonhamPosterior_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ι → ℝ) (σ t ξ : ℝ)
    (i : ι) : 0 ≤ wonhamPosterior p x σ t ξ i :=
  div_nonneg (mul_nonneg (hp i) (wonhamWeight_pos _ _ _ _).le) (wonhamDenom_nonneg hp x σ t ξ)
/-- `wonhamPosterior` is strictly positive when `0 < p i` and all weights are nonnegative. -/
theorem wonhamPosterior_pos {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {i : ι} (hpi : 0 < p i)
    (x : ι → ℝ) (σ t ξ : ℝ) : 0 < wonhamPosterior p x σ t ξ i :=
  div_pos (mul_pos hpi (wonhamWeight_pos _ _ _ _)) (wonhamDenom_pos hp ⟨i, hpi⟩ x σ t ξ)
/-- The posterior probabilities sum to `1` whenever the denominator is nonzero. -/
theorem sum_wonhamPosterior_eq_one {p x : ι → ℝ} {σ t ξ : ℝ} (hden : wonhamDenom p x σ t ξ ≠ 0) :
    ∑ i, wonhamPosterior p x σ t ξ i = 1 := by
  simp only [wonhamPosterior_def, ← Finset.sum_div, wonhamDenom_def]; exact div_self hden
/-- Each posterior probability is at most `1` when prior weights are nonnegative. -/
theorem wonhamPosterior_le_one {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ι → ℝ) (σ t ξ : ℝ)
    (i : ι) : wonhamPosterior p x σ t ξ i ≤ 1 := by
  by_cases hden : wonhamDenom p x σ t ξ = 0
  · simp [wonhamPosterior_def, hden]
  · rw [wonhamPosterior_def, div_le_one ((wonhamDenom_nonneg hp x σ t ξ).lt_of_ne' hden)]
    exact Finset.single_le_sum (f := fun j ↦ p j * wonhamWeight σ (x j) t ξ)
      (fun j _ ↦ mul_nonneg (hp j) (wonhamWeight_pos _ _ _ _).le) (Finset.mem_univ i)
/-- Each posterior probability is strictly less than `1` when another state `j ≠ i` also has
strictly positive prior weight. -/
theorem wonhamPosterior_lt_one {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {i j : ι} (hij : j ≠ i)
    (hpj : 0 < p j) (x : ι → ℝ) (σ t ξ : ℝ) : wonhamPosterior p x σ t ξ i < 1 := by
  classical
  have hden : 0 < wonhamDenom p x σ t ξ := wonhamDenom_pos hp ⟨j, hpj⟩ x σ t ξ
  rw [wonhamPosterior_def, div_lt_one hden, wonhamDenom_def]
  have hj_pos : 0 < p j * wonhamWeight σ (x j) t ξ := mul_pos hpj (wonhamWeight_pos _ _ _ _)
  have hsub : p i * wonhamWeight σ (x i) t ξ + p j * wonhamWeight σ (x j) t ξ ≤
      ∑ k, p k * wonhamWeight σ (x k) t ξ := by
    rw [← Finset.sum_pair hij.symm (f := fun k ↦ p k * wonhamWeight σ (x k) t ξ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      (fun k _ _ ↦ mul_nonneg (hp k) (wonhamWeight_pos _ _ _ _).le)
  linarith
/-- Continuity of `ξ ↦ wonhamPosterior p x σ t ξ i` whenever `wonhamDenom` never vanishes. -/
theorem continuous_wonhamPosterior {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (x : ι → ℝ) (σ t : ℝ) (i : ι) : Continuous (fun ξ ↦ wonhamPosterior p x σ t ξ i) := by
  unfold wonhamPosterior
  exact (continuous_const.mul (continuous_wonhamWeight σ (x i) t)).div
    (continuous_wonhamDenom p x σ t) (fun ξ ↦ (wonhamDenom_pos hp hp_pos x σ t ξ).ne')

/-- Measurability of `ξ ↦ wonhamPosterior p x σ t ξ i`. -/
@[fun_prop]
theorem measurable_wonhamPosterior (p x : ι → ℝ) (σ t : ℝ) (i : ι) :
    Measurable (fun ξ ↦ wonhamPosterior p x σ t ξ i) := by
  unfold wonhamPosterior
  exact (measurable_const.mul (measurable_wonhamWeight σ (x i) t)).div
    (measurable_wonhamDenom p x σ t)

/-- Bayes-formula equivalence for `0 < t`: `wonhamPosterior` equals the normalized weighted
Gaussian likelihood `(p i * gaussianPDFReal (σ * x i * t) t ξ) / ∑ j, p j * gaussianPDFReal ...`. -/
theorem wonhamPosterior_eq_of_gaussianPDFReal (p x : ι → ℝ) (σ : ℝ) {t : ℝ≥0} (ht : 0 < t)
    (ξ : ℝ) (i : ι) :
    wonhamPosterior p x σ (t : ℝ) ξ i =
      (p i * gaussianPDFReal (σ * x i * (t : ℝ)) t ξ) /
        ∑ j, p j * gaussianPDFReal (σ * x j * (t : ℝ)) t ξ := by
  have hg0 : gaussianPDFReal 0 t ξ ≠ 0 := (gaussianPDFReal_pos 0 t ξ ht.ne').ne'
  simp_rw [gaussianPDFReal_drift_eq_mul_wonhamWeight σ _ ht ξ]
  have hsum : (∑ j, p j * (gaussianPDFReal 0 t ξ * wonhamWeight σ (x j) (t : ℝ) ξ)) =
      gaussianPDFReal 0 t ξ * wonhamDenom p x σ (t : ℝ) ξ := by
    rw [wonhamDenom_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, wonhamPosterior_def]
  have hnum : p i * (gaussianPDFReal 0 t ξ * wonhamWeight σ (x i) (t : ℝ) ξ) =
      gaussianPDFReal 0 t ξ * (p i * wonhamWeight σ (x i) (t : ℝ) ξ) := by ring
  rw [hnum, mul_div_mul_left _ _ hg0]

/-- Translation invariance: adding a known constant `c` to every signal value `x j` and shifting
`ξ` by `σ * c * t` leaves `wonhamPosterior` unchanged. -/
theorem wonhamPosterior_add_const (p x : ι → ℝ) (c σ t ξ : ℝ) (i : ι) :
    wonhamPosterior p (fun j ↦ x j + c) σ t (ξ + σ * c * t) i =
      wonhamPosterior p x σ t ξ i := by
  let f : ℝ := Real.exp (σ * c * ξ + (1 / 2 : ℝ) * σ ^ 2 * c ^ 2 * t)
  have hf : f ≠ 0 := (Real.exp_pos _).ne'
  have hw (j : ι) : wonhamWeight σ (x j + c) t (ξ + σ * c * t) =
      f * wonhamWeight σ (x j) t ξ := by
    simp only [wonhamWeight_def, f, ← Real.exp_add]
    congr 1; ring
  simp only [wonhamPosterior_def, wonhamDenom_def, hw]
  have hsum : (∑ j, p j * (f * wonhamWeight σ (x j) t ξ)) =
      f * ∑ j, p j * wonhamWeight σ (x j) t ξ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, show p i * (f * wonhamWeight σ (x i) t ξ) =
      f * (p i * wonhamWeight σ (x i) t ξ) by ring, mul_div_mul_left _ _ hf]

/-- Scaling invariance: scaling all signal values by `c ≠ 0` and dividing `σ` by `c` leaves
`wonhamWeight` invariant. -/
theorem wonhamWeight_mul_const {c : ℝ} (hc : c ≠ 0) (σ x t ξ : ℝ) :
    wonhamWeight (σ / c) (c * x) t ξ = wonhamWeight σ x t ξ := by
  simp only [wonhamWeight_def]
  congr 1; field_simp [hc]

/-- Scaling invariance: scaling all signal values by `c ≠ 0` and dividing `σ` by `c` leaves
`wonhamPosterior` invariant. -/
theorem wonhamPosterior_mul_const (p x : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (σ t ξ : ℝ) (i : ι) :
    wonhamPosterior p (fun j ↦ c * x j) (σ / c) t ξ i = wonhamPosterior p x σ t ξ i := by
  simp only [wonhamPosterior_def, wonhamDenom_def, wonhamWeight_mul_const hc]

/-- Pairwise posterior comparison when `x j < x k`:
`wonhamPosterior p x σ t ξ j < wonhamPosterior p x σ t ξ k ↔ wonhamThreshold p x σ t k j < ξ`. -/
theorem wonhamPosterior_lt_iff_of_lt {p : ι → ℝ} (hp : ∀ l, 0 ≤ p l) (x : ι → ℝ)
    {σ t ξ : ℝ} {j k : ι} (hpj : 0 < p j) (hpk : 0 < p k) (hσ : 0 < σ) (hx : x j < x k) :
    wonhamPosterior p x σ t ξ j < wonhamPosterior p x σ t ξ k ↔
      wonhamThreshold p x σ t k j < ξ := by
  have hden : 0 < wonhamDenom p x σ t ξ := wonhamDenom_pos hp ⟨j, hpj⟩ x σ t ξ
  have hdx : 0 < σ * (x k - x j) := mul_pos hσ (sub_pos.mpr hx)
  rw [wonhamPosterior_def, wonhamPosterior_def, div_lt_div_iff_of_pos_right hden]
  rw [← div_lt_div_iff_of_pos_right (mul_pos hpk (wonhamWeight_pos σ (x j) t ξ))]
  have hratio : (p j * wonhamWeight σ (x j) t ξ) / (p k * wonhamWeight σ (x j) t ξ) <
      (p k * wonhamWeight σ (x k) t ξ) / (p k * wonhamWeight σ (x j) t ξ) ↔
      p j / p k < Real.exp (σ * (x k - x j) * ξ -
        (1 / 2 : ℝ) * σ ^ 2 * (x k ^ 2 - x j ^ 2) * t) := by
    have h1 : (p j * wonhamWeight σ (x j) t ξ) / (p k * wonhamWeight σ (x j) t ξ) = p j / p k := by
      field_simp [(wonhamWeight_pos σ (x j) t ξ).ne']
    have h2 : (p k * wonhamWeight σ (x k) t ξ) / (p k * wonhamWeight σ (x j) t ξ) =
        Real.exp (σ * (x k - x j) * ξ - (1 / 2 : ℝ) * σ ^ 2 * (x k ^ 2 - x j ^ 2) * t) := by
      rw [mul_div_mul_left _ _ hpk.ne', wonhamWeight_def, wonhamWeight_def, ← Real.exp_sub]
      congr 1; ring
    rw [h1, h2]
  rw [hratio, ← Real.log_lt_iff_lt_exp (div_pos hpj hpk), lt_sub_iff_add_lt,
    wonhamThreshold_def, div_lt_iff₀ hdx]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Pairwise posterior comparison when `x k < x j`:
`wonhamPosterior p x σ t ξ j < wonhamPosterior p x σ t ξ k ↔ ξ < wonhamThreshold p x σ t k j`. -/
theorem wonhamPosterior_lt_iff_of_gt {p : ι → ℝ} (hp : ∀ l, 0 ≤ p l) (x : ι → ℝ)
    {σ t ξ : ℝ} {j k : ι} (hpj : 0 < p j) (hpk : 0 < p k) (hσ : 0 < σ) (hx : x k < x j) :
    wonhamPosterior p x σ t ξ j < wonhamPosterior p x σ t ξ k ↔
      ξ < wonhamThreshold p x σ t k j := by
  have hden : 0 < wonhamDenom p x σ t ξ := wonhamDenom_pos hp ⟨j, hpj⟩ x σ t ξ
  have hdx : 0 < σ * (x j - x k) := mul_pos hσ (sub_pos.mpr hx)
  rw [wonhamPosterior_def, wonhamPosterior_def, div_lt_div_iff_of_pos_right hden]
  rw [← div_lt_div_iff_of_pos_right (mul_pos hpj (wonhamWeight_pos σ (x k) t ξ))]
  have hratio : (p j * wonhamWeight σ (x j) t ξ) / (p j * wonhamWeight σ (x k) t ξ) <
      (p k * wonhamWeight σ (x k) t ξ) / (p j * wonhamWeight σ (x k) t ξ) ↔
      Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x k ^ 2) * t) <
        p k / p j := by
    have h1 : (p j * wonhamWeight σ (x j) t ξ) / (p j * wonhamWeight σ (x k) t ξ) =
        Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x k ^ 2) * t) := by
      rw [mul_div_mul_left _ _ hpj.ne', wonhamWeight_def, wonhamWeight_def, ← Real.exp_sub]
      congr 1; ring
    have h2 : (p k * wonhamWeight σ (x k) t ξ) / (p j * wonhamWeight σ (x k) t ξ) = p k / p j := by
      field_simp [(wonhamWeight_pos σ (x k) t ξ).ne']
    rw [h1, h2]
  rw [hratio, ← Real.lt_log_iff_exp_lt (div_pos hpk hpj), sub_lt_iff_lt_add,
    wonhamThreshold_symm x hpk hpj, wonhamThreshold_def, lt_div_iff₀ hdx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Algebraic

/-! ### 2. Signal-Plus-Noise Process, Measure Change, and Bayes Posterior -/

section Probabilistic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Signal-plus-noise information process `ξ_t(ω) = σ * X(ω) * t + B_t(ω)`. -/
def driftSignalProcess (σ : ℝ) (X : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  σ * X ω * (t : ℝ) + B t ω
/-- Definitional unfolding of `driftSignalProcess`. -/
theorem driftSignalProcess_def (σ : ℝ) (X : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    driftSignalProcess σ X B = fun (t : ℝ≥0) ω ↦ σ * X ω * (t : ℝ) + B t ω := rfl
/-- Pointwise evaluation lemma for `driftSignalProcess`. -/
@[simp, grind =]
theorem driftSignalProcess_apply (σ : ℝ) (X : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftSignalProcess σ X B t ω = σ * X ω * (t : ℝ) + B t ω := rfl
/-- Measurability of `driftSignalProcess` at time `t` from measurability of `X` and `B t`. -/
theorem measurable_driftSignalProcess (σ : ℝ) {X : Ω → ℝ} (hX : Measurable X)
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t : ℝ≥0, Measurable (B t)) (t : ℝ≥0) :
    Measurable (driftSignalProcess σ X B t) :=
  ((measurable_const.mul hX).mul_const (t : ℝ)).add (hB t)

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {P : Measure Ω} {S : Ω → ι} {B : ℝ≥0 → Ω → ℝ} {p : ι → ℝ}

omit [Fintype ι] in
private lemma measurable_comp_discrete [Finite ι] (hS : Measurable S) (x : ι → ℝ) :
    Measurable (x ∘ S) := by
  classical
  have := Fintype.ofFinite ι
  have : Measurable x := by
    intro s _
    have hpre : x ⁻¹' s = ⋃ i ∈ (Finset.univ.filter fun i : ι ↦ x i ∈ s), ({i} : Set ι) := by
      ext i; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_singleton i
  exact this.comp hS

private lemma condExp_sup_left_ae_eq_of_indep {m₁ m₂ : MeasurableSpace Ω}
    [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {X : Ω → ℝ} (hXint : Integrable X P)
    (hind : Indep (m₁ ⊔ MeasurableSpace.comap X inferInstance) m₂ P) :
    P[X | m₁ ⊔ m₂] =ᵐ[P] P[X | m₁] := by
  classical
  have : SigmaFinite (P.trim hm₁) := inferInstance
  have : SigmaFinite (P.trim (sup_le hm₁ hm₂)) := inferInstance
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hm₁ hm₂) hXint
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun E hE _ ↦ ?_)
    ((stronglyMeasurable_condExp (m := m₁) (μ := P) (f := X)).mono
      (le_sup_left : m₁ ≤ m₁ ⊔ m₂)).aestronglyMeasurable).symm
  suffices h : ∀ U, MeasurableSet[m₁ ⊔ m₂] U →
      ∫ ω in U, P[X | m₁] ω ∂P = ∫ ω in U, X ω ∂P from h E hE
  intro U hU
  induction U, hU using MeasurableSpace.induction_on_inter
      (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m₁ m₂)
      (MeasurableSpace.isPiSystem_inter_measurableSet m₁ m₂) with
  | empty => simp
  | basic s hs =>
    rcases hs with ⟨A, C, hA, hC, rfl⟩
    have hAm : MeasurableSet[mΩ] A := hm₁ A hA
    have hCm : MeasurableSet[mΩ] C := hm₂ C hC
    let mL : MeasurableSpace Ω := m₁ ⊔ MeasurableSpace.comap X inferInstance
    have h1 : IndepFun (A.indicator (P[X | m₁])) (C.indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind
        ((stronglyMeasurable_condExp.measurable.indicator hA).mono
          (le_sup_left : m₁ ≤ mL) le_rfl).comap_le
        (measurable_const.indicator hC).comap_le
    have h2 : IndepFun (A.indicator X) (C.indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind
        ((Measurable.of_comap_le
          (le_sup_right : MeasurableSpace.comap X inferInstance ≤ mL)).indicator
          ((le_sup_left : m₁ ≤ mL) A hA)).comap_le
        (measurable_const.indicator hC).comap_le
    have hmul (f : Ω → ℝ) :
        (fun ω ↦ A.indicator f ω * C.indicator (fun _ ↦ (1 : ℝ)) ω) = (A ∩ C).indicator f := by
      ext ω; by_cases hωA : ω ∈ A <;> by_cases hωC : ω ∈ C <;> simp [hωA, hωC]
    rw [← integral_indicator (μ := P) (hAm.inter hCm), ← hmul (P[X | m₁]),
      h1.integral_fun_mul_eq_mul_integral
        (integrable_condExp.indicator hAm).aestronglyMeasurable
        ((integrable_const (1 : ℝ)).indicator hCm).aestronglyMeasurable,
      ← integral_indicator (μ := P) (hAm.inter hCm), ← hmul X,
      h2.integral_fun_mul_eq_mul_integral
        (hXint.indicator hAm).aestronglyMeasurable
        ((integrable_const (1 : ℝ)).indicator hCm).aestronglyMeasurable,
      integral_indicator (μ := P) hAm, integral_indicator (μ := P) hAm,
      setIntegral_condExp hm₁ hXint hA]
  | compl s hs ih =>
    have hsm : MeasurableSet[mΩ] s := (sup_le hm₁ hm₂) s hs
    rw [setIntegral_compl (μ := P) hsm integrable_condExp,
      setIntegral_compl (μ := P) hsm hXint, integral_condExp hm₁, ih]
  | iUnion f hdisj hf ih =>
    have hfm : ∀ j, MeasurableSet[mΩ] (f j) := fun j ↦ (sup_le hm₁ hm₂) (f j) (hf j)
    rw [integral_iUnion (μ := P) hfm hdisj integrable_condExp.integrableOn,
      integral_iUnion (μ := P) hfm hdisj hXint.integrableOn]
    exact tsum_congr ih

omit [Fintype ι] in
private lemma probReal_inter_preimage_driftSignalProcess
    (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hB_law : HasLaw (B T) (gaussianReal 0 T) P) (hIndep : IndepFun S (B T) P)
    (σ : ℝ) (x : ι → ℝ) {A : Set ℝ} (hA : MeasurableSet A) (i : ι) :
    P.real (S ⁻¹' {i} ∩ driftSignalProcess σ (x ∘ S) B T ⁻¹' A) =
      p i * (gaussianReal (σ * x i * (T : ℝ)) T).real A := by
  let g : ℝ → ℝ := fun y ↦ σ * x i * (T : ℝ) + y
  have hg_meas : Measurable g := measurable_const.add measurable_id
  have hinter : S ⁻¹' {i} ∩ driftSignalProcess σ (x ∘ S) B T ⁻¹' A =
      S ⁻¹' {i} ∩ B T ⁻¹' (g ⁻¹' A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      driftSignalProcess_apply, Function.comp_apply, g]
    exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
  rw [hinter, measureReal_def, hIndep.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton i) (hA.preimage hg_meas), ENNReal.toReal_mul, ← measureReal_def,
    hp i]
  congr 1
  have hshift : HasLaw (g ∘ B T) (gaussianReal (σ * x i * (T : ℝ)) T) P := by
    simpa [g, Function.comp_def, add_comm] using gaussianReal_add_const hB_law (σ * x i * (T : ℝ))
  have hcomp : P.real (B T ⁻¹' (g ⁻¹' A)) = (P.map (g ∘ B T)).real A := by
    rw [map_measureReal_apply_of_aemeasurable (hg_meas.comp_aemeasurable hB_law.aemeasurable) hA]
    rfl
  rw [← measureReal_def, hcomp, hshift.map_eq]

/-- **Law of the terminal observation `ξ_T`**: pushing `P` forward by
`driftSignalProcess σ (x ∘ S) B T` gives
`∑ j, ENNReal.ofReal (p j) • gaussianReal (σ * x j * T) T`. -/
theorem map_driftSignalProcess [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hB_law : HasLaw (B T) (gaussianReal 0 T) P) (hIndep : IndepFun S (B T) P)
    (σ : ℝ) (x : ι → ℝ) :
    P.map (driftSignalProcess σ (x ∘ S) B T) =
      ∑ j, ENNReal.ofReal (p j) • gaussianReal (σ * x j * (T : ℝ)) T := by
  classical
  have hxS_meas : Measurable (x ∘ S) := measurable_comp_discrete hS x
  have hξ_meas : AEMeasurable (driftSignalProcess σ (x ∘ S) B T) P :=
    ((measurable_const.mul hxS_meas).mul_const (T : ℝ)).aemeasurable.add hB_law.aemeasurable
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hξ_meas hA, ← Measure.sum_fintype, Measure.sum_apply _ hA,
    tsum_fintype]
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ι ↦
      S ⁻¹' {j} ∩ driftSignalProcess σ (x ∘ S) B T ⁻¹' A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hUnion : (⋃ j : ι, S ⁻¹' {j} ∩ driftSignalProcess σ (x ∘ S) B T ⁻¹' A) =
      driftSignalProcess σ (x ∘ S) B T ⁻¹' A := by
    ext ω; simp
  have hm : ∀ j : ι, NullMeasurableSet (S ⁻¹' {j} ∩ driftSignalProcess σ (x ∘ S) B T ⁻¹' A) P :=
    fun j ↦ ((measurableSet_singleton j).preimage hS).nullMeasurableSet.inter
      (hξ_meas.nullMeasurable hA)
  rw [← hUnion, measure_iUnion₀ (fun i j hij ↦ (hdisj hij).aedisjoint) hm, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprob := probReal_inter_preimage_driftSignalProcess hp hB_law hIndep σ x hA j
  have hpj_nonneg : 0 ≤ p j := by rw [← hp j]; exact measureReal_nonneg
  have hfin1 : P (S ⁻¹' {j} ∩ driftSignalProcess σ (x ∘ S) B T ⁻¹' A) ≠ ⊤ := measure_ne_top _ _
  have hfin2 : (ENNReal.ofReal (p j) • gaussianReal (σ * x j * (T : ℝ)) T) A ≠ ⊤ := by
    simp [ENNReal.mul_eq_top]
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, ← measureReal_def, hprob]
  simp [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpj_nonneg, measureReal_def]

/-- Real-valued mixture probability `P.real (ξ_T ⁻¹' A) = ∑ j, p j * (N(σ x_j T, T)).real A`. -/
theorem probReal_driftSignalProcess_eq_sum [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hB_law : HasLaw (B T) (gaussianReal 0 T) P) (hIndep : IndepFun S (B T) P)
    (σ : ℝ) (x : ι → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    P.real (driftSignalProcess σ (x ∘ S) B T ⁻¹' A) =
      ∑ j, p j * (gaussianReal (σ * x j * (T : ℝ)) T).real A := by
  have hxS_meas : Measurable (x ∘ S) := measurable_comp_discrete hS x
  have hξ_meas : AEMeasurable (driftSignalProcess σ (x ∘ S) B T) P :=
    ((measurable_const.mul hxS_meas).mul_const (T : ℝ)).aemeasurable.add hB_law.aemeasurable
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real A)
    (map_driftSignalProcess hS hp hB_law hIndep σ x)
  rw [map_measureReal_apply_of_aemeasurable hξ_meas hA] at hmap
  rw [hmap, measureReal_def, ← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpj : 0 ≤ p j := by rw [← hp j]; exact measureReal_nonneg
    simp [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpj, measureReal_def]
  · intro j _; simp [ENNReal.mul_eq_top]

/-- Set-integral identity for a single shifted Gaussian component against `gaussianReal 0 T`. -/
private lemma mul_gaussianReal_drift_eq_setIntegral (c σ x : ℝ) {T : ℝ≥0} (hT : 0 < T)
    {A : Set ℝ} (hA : MeasurableSet A) :
    c * (gaussianReal (σ * x * (T : ℝ)) T).real A =
      ∫ y in A, c * wonhamWeight σ x (T : ℝ) y ∂(gaussianReal 0 T) := by
  have hT_ne : T ≠ 0 := hT.ne'
  have hlhs : (gaussianReal (σ * x * (T : ℝ)) T).real A =
      ∫ y in A, gaussianPDFReal (σ * x * (T : ℝ)) T y ∂volume := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hT_ne, ENNReal.toReal_ofReal
      (setIntegral_nonneg hA fun y _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hdens : gaussianReal 0 T = volume.withDensity (gaussianPDF 0 T) := by
    rw [gaussianReal_of_var_ne_zero 0 hT_ne]
  have hlt_top : ∀ᵐ y ∂(volume.restrict A), gaussianPDF 0 T y < ⊤ :=
    ae_of_all _ fun _ ↦ gaussianPDF_lt_top
  have hrhs : (∫ y in A, c * wonhamWeight σ x (T : ℝ) y ∂(gaussianReal 0 T)) =
      ∫ y in A, c * gaussianPDFReal (σ * x * (T : ℝ)) T y ∂volume := by
    rw [hdens, setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 T)
      hlt_top _ hA]
    refine setIntegral_congr_fun hA fun y _ ↦ ?_
    rw [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal_drift_eq_mul_wonhamWeight σ x hT y]
    ring
  rw [hlhs, hrhs, ← integral_const_mul]

/-- Integrability of `y ↦ c * wonhamWeight σ x T y` on `gaussianReal 0 T` for `0 < T`. -/
private lemma integrable_mul_wonhamWeight (c σ x : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Integrable (fun y ↦ c * wonhamWeight σ x (T : ℝ) y) (gaussianReal 0 T) := by
  have hdens : gaussianReal 0 T = volume.withDensity (gaussianPDF 0 T) := by
    rw [gaussianReal_of_var_ne_zero 0 hT.ne']
  refine ⟨(measurable_const.mul (measurable_wonhamWeight σ x (T : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hdens, hasFiniteIntegral_iff_eNorm]
  rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) (f := gaussianPDF 0 T)
    (measurable_gaussianPDF 0 T).aemeasurable
    (g := fun y ↦ ‖c * wonhamWeight σ x (T : ℝ) y‖ₑ)
    ((measurable_const.mul (measurable_wonhamWeight σ x (T : ℝ))).eNorm.aemeasurable)]
  calc ∫⁻ y, gaussianPDF 0 T y * ‖c * wonhamWeight σ x (T : ℝ) y‖ₑ ∂volume
      = ∫⁻ y, ENNReal.ofReal |c| * gaussianPDF (σ * x * (T : ℝ)) T y ∂volume := by
        refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (wonhamWeight_pos _ _ _ _),
          ENNReal.ofReal_mul (abs_nonneg _), gaussianPDF_def, gaussianPDF_def,
          ← mul_assoc, mul_comm (ENNReal.ofReal (gaussianPDFReal 0 T y)), mul_assoc,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 T y),
          ← gaussianPDFReal_drift_eq_mul_wonhamWeight σ x hT y]
    _ = ENNReal.ofReal |c| * ∫⁻ y, gaussianPDF (σ * x * (T : ℝ)) T y ∂volume :=
        lintegral_const_mul _ (measurable_gaussianPDF _ T)
    _ = ENNReal.ofReal |c| := by rw [lintegral_gaussianPDF_eq_one _ hT.ne', mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Change-of-measure formula (Girsanov / Wonham measure change)**: for `0 < T`,
`P.real (ξ_T ⁻¹' A) = ∫ y in A, wonhamDenom p x σ T y ∂(gaussianReal 0 T)`. -/
theorem probReal_driftSignalProcess_eq_integral_wonhamDenom [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB_law : HasLaw (B T) (gaussianReal 0 T) P)
    (hIndep : IndepFun S (B T) P) (σ : ℝ) (x : ι → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    P.real (driftSignalProcess σ (x ∘ S) B T ⁻¹' A) =
      ∫ y in A, wonhamDenom p x σ (T : ℝ) y ∂(gaussianReal 0 T) := by
  rw [probReal_driftSignalProcess_eq_sum hS hp hB_law hIndep σ x hA]
  simp_rw [mul_gaussianReal_drift_eq_setIntegral _ σ _ hT hA]
  rw [← integral_finsetSum Finset.univ
    fun j _ ↦ (integrable_mul_wonhamWeight (p j) σ (x j) hT).restrict]
  rfl

/-- **Expectation measure-change formula**: for `0 < T` and any bounded measurable `f : ℝ → ℝ`,
`∫ ω, f (ξ_T ω) ∂P = ∫ y, wonhamDenom p x σ T y * f y ∂(gaussianReal 0 T)`. -/
theorem integral_comp_driftSignalProcess_eq_integral_wonhamDenom [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB_law : HasLaw (B T) (gaussianReal 0 T) P)
    (hIndep : IndepFun S (B T) P) (σ : ℝ) (x : ι → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ C, ∀ y, |f y| ≤ C) :
    ∫ ω, f (driftSignalProcess σ (x ∘ S) B T ω) ∂P =
      ∫ y, wonhamDenom p x σ (T : ℝ) y * f y ∂(gaussianReal 0 T) := by
  have hxS_meas : Measurable (x ∘ S) := measurable_comp_discrete hS x
  have hξ_meas : AEMeasurable (driftSignalProcess σ (x ∘ S) B T) P :=
    ((measurable_const.mul hxS_meas).mul_const (T : ℝ)).aemeasurable.add hB_law.aemeasurable
  have hmap := integral_map hξ_meas hf.aestronglyMeasurable
  rw [map_driftSignalProcess hS hp hB_law hIndep σ x] at hmap
  rw [← hmap]
  obtain ⟨C, hC⟩ := hf_bdd
  have (j : ι) : IsFiniteMeasure (ENNReal.ofReal (p j) • gaussianReal (σ * x j * (T : ℝ)) T) :=
    ⟨by simp⟩
  have hfm (j : ι) : Integrable f (ENNReal.ofReal (p j) • gaussianReal (σ * x j * (T : ℝ)) T) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y ↦ by simpa using hC y)
  have hsum_int : (∫ y, f y ∂∑ j, ENNReal.ofReal (p j) • gaussianReal (σ * x j * (T : ℝ)) T) =
      ∑ j, p j * ∫ y, f y ∂gaussianReal (σ * x j * (T : ℝ)) T := by
    rw [← Measure.sum_fintype, integral_sum_measure, tsum_fintype]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpj : 0 ≤ p j := by rw [← hp j]; exact measureReal_nonneg
      rw [integral_smul_measure, ENNReal.toReal_ofReal hpj, smul_eq_mul]
    · rw [integrable_sum_measure_iff]
      refine ⟨fun j ↦ hfm j, (hasSum_fintype _).summable⟩
  have hdens0 : gaussianReal 0 T = volume.withDensity (gaussianPDF 0 T) := by
    rw [gaussianReal_of_var_ne_zero 0 hT.ne']
  have hlt0 : ∀ᵐ y ∂volume, gaussianPDF 0 T y < ⊤ := ae_of_all _ fun _ ↦ gaussianPDF_lt_top
  have hterm (j : ι) : p j * ∫ y, f y ∂gaussianReal (σ * x j * (T : ℝ)) T =
      ∫ y, (p j * wonhamWeight σ (x j) (T : ℝ) y) * f y ∂gaussianReal 0 T := by
    have hdensj : gaussianReal (σ * x j * (T : ℝ)) T =
        volume.withDensity (gaussianPDF (σ * x j * (T : ℝ)) T) := by
      rw [gaussianReal_of_var_ne_zero _ hT.ne']
    have hltj : ∀ᵐ y ∂volume, gaussianPDF (σ * x j * (T : ℝ)) T y < ⊤ :=
      ae_of_all _ fun _ ↦ gaussianPDF_lt_top
    rw [hdensj, hdens0, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ T)
        hltj f,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 T) hlt0
        (fun y ↦ p j * wonhamWeight σ (x j) (T : ℝ) y * f y), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, toReal_gaussianPDF, toReal_gaussianPDF,
      gaussianPDFReal_drift_eq_mul_wonhamWeight σ (x j) hT y]
    ring
  have hint_g (j : ι) : Integrable (fun y ↦ p j * wonhamWeight σ (x j) (T : ℝ) y * f y)
      (gaussianReal 0 T) := by
    refine Integrable.mono' (integrable_mul_wonhamWeight (|p j| * C) σ (x j) hT)
      (((measurable_const.mul
        (measurable_wonhamWeight σ (x j) (T : ℝ))).mul hf).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wonhamWeight_pos _ _ _ _)]
    calc |p j| * wonhamWeight σ (x j) (T : ℝ) y * |f y|
        ≤ |p j| * wonhamWeight σ (x j) (T : ℝ) y * C :=
          mul_le_mul_of_nonneg_left (hC y)
            (mul_nonneg (abs_nonneg _) (wonhamWeight_pos _ _ _ _).le)
      _ = |p j| * C * wonhamWeight σ (x j) (T : ℝ) y := by ring
  rw [hsum_int]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_g j)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [wonhamDenom_def, Finset.sum_mul]

/-- **Interval probability formula** (`a < ξ_T < b`): for `0 < T` and `a ≤ b`,
`P.real {ω | a < ξ_T ω ∧ ξ_T ω < b}` equals
`∑ j, p j * (N ((b - σ x_j T) / √T) - N ((a - σ x_j T) / √T))`. -/
theorem probReal_Ioo_driftSignalProcess [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB_law : HasLaw (B T) (gaussianReal 0 T) P)
    (hIndep : IndepFun S (B T) P) (σ : ℝ) (x : ι → ℝ) {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | a < driftSignalProcess σ (x ∘ S) B T ω ∧
        driftSignalProcess σ (x ∘ S) B T ω < b} =
      ∑ j, p j * (cdf (gaussianReal 0 1) ((b - σ * x j * (T : ℝ)) / √(T : ℝ)) -
        cdf (gaussianReal 0 1) ((a - σ * x j * (T : ℝ)) / √(T : ℝ))) := by
  change P.real (driftSignalProcess σ (x ∘ S) B T ⁻¹' Set.Ioo a b) = _
  rw [probReal_driftSignalProcess_eq_sum hS hp hB_law hIndep σ x measurableSet_Ioo]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (σ * x j * (T : ℝ)) hT.ne' hab
    Subset.rfl Ioo_subset_Icc_self]

/-- **Lower-ray probability formula** (`ξ_T < b`): for `0 < T`,
`P.real {ω | ξ_T ω < b} = ∑ j, p j * N ((b - σ x_j T) / √T)`. -/
theorem probReal_Iio_driftSignalProcess [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB_law : HasLaw (B T) (gaussianReal 0 T) P)
    (hIndep : IndepFun S (B T) P) (σ : ℝ) (x : ι → ℝ) (b : ℝ) :
    P.real {ω | driftSignalProcess σ (x ∘ S) B T ω < b} =
      ∑ j, p j * cdf (gaussianReal 0 1) ((b - σ * x j * (T : ℝ)) / √(T : ℝ)) := by
  change P.real (driftSignalProcess σ (x ∘ S) B T ⁻¹' Set.Iio b) = _
  rw [probReal_driftSignalProcess_eq_sum hS hp hB_law hIndep σ x measurableSet_Iio]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnull := nullSingletonClass_gaussianReal (μ := σ * x j * (T : ℝ)) hT.ne'
  have hiio : (gaussianReal (σ * x j * (T : ℝ)) T).real (Iio b) =
      (gaussianReal (σ * x j * (T : ℝ)) T).real (Iic b) := by
    rw [← Set.Iic_sdiff_right (a := b),
      measureReal_sdiff (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
        (measurableSet_singleton b) (measure_ne_top _ _)]
    simp [measureReal_def, measure_singleton]
  rw [hiio, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hT.ne']

/-- **Upper-ray probability formula** (`a < ξ_T`): for `0 < T`,
`P.real {ω | a < ξ_T ω} = ∑ j, p j * N (-((a - σ x_j T) / √T))`. -/
theorem probReal_Ioi_driftSignalProcess [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB_law : HasLaw (B T) (gaussianReal 0 T) P)
    (hIndep : IndepFun S (B T) P) (σ : ℝ) (x : ι → ℝ) (a : ℝ) :
    P.real {ω | a < driftSignalProcess σ (x ∘ S) B T ω} =
      ∑ j, p j * cdf (gaussianReal 0 1) (-((a - σ * x j * (T : ℝ)) / √(T : ℝ))) := by
  change P.real (driftSignalProcess σ (x ∘ S) B T ⁻¹' Set.Ioi a) = _
  rw [probReal_driftSignalProcess_eq_sum hS hp hB_law hIndep σ x measurableSet_Ioi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hT.ne' a]
  congr 2; ring

/-- **Wonham posterior formula (terminal observation)**: for `0 < T`, conditioning `1_{S = i}`
on `σ(ξ_T)` gives `wonhamPosterior p x σ T (ξ_T ω) i` almost everywhere. -/
theorem condExp_indicator_eq_wonhamPosterior [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB_law : HasLaw (B T) (gaussianReal 0 T) P)
    (hIndep : IndepFun S (B T) P) (σ : ℝ) (x : ι → ℝ)
    (hξ_meas : Measurable (driftSignalProcess σ (x ∘ S) B T)) (i : ι) :
    P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (driftSignalProcess σ (x ∘ S) B T) inferInstance] =ᵐ[P]
      fun ω ↦ wonhamPosterior p x σ (T : ℝ) (driftSignalProcess σ (x ∘ S) B T ω) i := by
  let ξ := driftSignalProcess σ (x ∘ S) B T
  let mξ : MeasurableSpace Ω := MeasurableSpace.comap ξ inferInstance
  have hmξ : mξ ≤ mΩ := hξ_meas.comap_le
  have hpi_nonneg : ∀ j, 0 ≤ p j := fun j ↦ by rw [← hp j]; exact measureReal_nonneg
  have hpost_meas : Measurable[mξ]
      (fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ ω) i) :=
    (measurable_wonhamPosterior p x σ (T : ℝ) i).comp (Measurable.of_comap_le le_rfl)
  have hpost_sm : StronglyMeasurable[mξ]
      (fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ ω) i) := hpost_meas.stronglyMeasurable
  have hpost_int : Integrable (fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ ω) i) P :=
    Integrable.of_bound (hpost_sm.mono hmξ).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (wonhamPosterior_nonneg hpi_nonneg x σ (T : ℝ) _ i)]
        exact wonhamPosterior_le_one hpi_nonneg x σ (T : ℝ) _ i)
  have hind_int : Integrable ((S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator ((measurableSet_singleton i).preimage hS)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmξ hind_int
    (fun s _ _ ↦ hpost_int.integrableOn) (fun s hs _ ↦ ?_)
    hpost_sm.aestronglyMeasurable).symm
  obtain ⟨E, hE, rfl⟩ := hs
  change ∫ ω in ξ ⁻¹' E, wonhamPosterior p x σ (T : ℝ) (ξ ω) i ∂P =
    ∫ ω in ξ ⁻¹' E, (S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
  have hmeas_pre : MeasurableSet[mΩ] (ξ ⁻¹' E) := hξ_meas hE
  let f : ℝ → ℝ := E.indicator (fun y ↦ wonhamPosterior p x σ (T : ℝ) y i)
  have hf_meas : Measurable f := (measurable_wonhamPosterior p x σ (T : ℝ) i).indicator hE
  have hf_bdd : ∃ C, ∀ y, |f y| ≤ C := ⟨1, fun y ↦ by
    by_cases hy : y ∈ E
    · simp only [f, hy, indicator_of_mem]
      rw [abs_of_nonneg (wonhamPosterior_nonneg hpi_nonneg x σ (T : ℝ) y i)]
      exact wonhamPosterior_le_one hpi_nonneg x σ (T : ℝ) y i
    · simp [f, hy]⟩
  have hind_eq : (ξ ⁻¹' E).indicator (fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ ω) i) =
      fun ω ↦ f (ξ ω) := by
    ext ω; by_cases hω : ξ ω ∈ E <;> simp [f, hω]
  have hlhs : (∫ ω in ξ ⁻¹' E, wonhamPosterior p x σ (T : ℝ) (ξ ω) i ∂P) =
      ∫ y, wonhamDenom p x σ (T : ℝ) y * f y ∂(gaussianReal 0 T) := by
    calc (∫ ω in ξ ⁻¹' E, wonhamPosterior p x σ (T : ℝ) (ξ ω) i ∂P)
        = ∫ ω, (ξ ⁻¹' E).indicator (fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ ω) i) ω ∂P :=
          (integral_indicator (μ := P) hmeas_pre).symm
      _ = ∫ ω, f (ξ ω) ∂P := by simp_rw [hind_eq]
      _ = ∫ y, wonhamDenom p x σ (T : ℝ) y * f y ∂(gaussianReal 0 T) :=
          integral_comp_driftSignalProcess_eq_integral_wonhamDenom hS hp hT hB_law hIndep σ x
            hf_meas hf_bdd
  have hprod : (fun y ↦ wonhamDenom p x σ (T : ℝ) y * f y) =
      E.indicator (fun y ↦ p i * wonhamWeight σ (x i) (T : ℝ) y) := by
    ext y
    by_cases hy : y ∈ E <;> simp only [f, hy, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true, mul_zero]
    by_cases hden : wonhamDenom p x σ (T : ℝ) y = 0
    · have hpi0 : p i * wonhamWeight σ (x i) (T : ℝ) y = 0 := by
        have hle := Finset.single_le_sum (f := fun j ↦ p j * wonhamWeight σ (x j) (T : ℝ) y)
          (fun j _ ↦ mul_nonneg (hpi_nonneg j) (wonhamWeight_pos _ _ _ _).le)
          (Finset.mem_univ i)
        have hnonneg : 0 ≤ p i * wonhamWeight σ (x i) (T : ℝ) y :=
          mul_nonneg (hpi_nonneg i) (wonhamWeight_pos _ _ _ _).le
        rw [← wonhamDenom_def, hden] at hle
        linarith
      rw [wonhamPosterior_def, hpi0, zero_div, mul_zero]
    · rw [wonhamPosterior_def, mul_div_cancel₀ _ hden]
  have hrhs : (∫ ω in ξ ⁻¹' E, (S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
      P.real (S ⁻¹' {i} ∩ ξ ⁻¹' E) := by
    calc (∫ ω in ξ ⁻¹' E, (S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
        = ∫ ω, (ξ ⁻¹' E).indicator ((S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))) ω ∂P :=
          (integral_indicator (μ := P) hmeas_pre).symm
      _ = ∫ ω, (S ⁻¹' {i} ∩ ξ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          congr 1; ext ω
          by_cases h1 : ω ∈ S ⁻¹' {i} <;> by_cases h2 : ω ∈ ξ ⁻¹' E <;> simp [h1, h2]
      _ = P.real (S ⁻¹' {i} ∩ ξ ⁻¹' E) :=
          integral_indicator_one (((measurableSet_singleton i).preimage hS).inter hmeas_pre)
  rw [hlhs, hprod, integral_indicator hE,
    ← mul_gaussianReal_drift_eq_setIntegral (p i) σ (x i) hT hE,
    ← probReal_inter_preimage_driftSignalProcess hp hB_law hIndep σ x hE i, hrhs]

/-- **Markov sufficiency of `ξ_T` over the path history `{ξ_s}_{0 ≤ s ≤ T}`**:
for `0 < T`, if `S` is independent of the entire Brownian process `B` and each `B t` is
measurable, then conditioning `1_{S = i}` on `⨆ s ≤ T, σ(ξ_s)` coincides almost surely with
`wonhamPosterior p x σ T (ξ_T ω) i`. -/
theorem condExp_indicator_eq_wonhamPosterior_history [IsProbabilityMeasure P]
    (hS : Measurable S) (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {T : ℝ≥0} (hT : 0 < T) (hB : IsPreBrownianReal B P)
    (hB_meas : ∀ t, Measurable (B t))
    (hIndep : IndepFun S (fun ω t ↦ B t ω) P) (σ : ℝ) (x : ι → ℝ) (i : ι) :
    P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) |
        ⨆ s : {s : ℝ≥0 // s ≤ T},
          MeasurableSpace.comap (driftSignalProcess σ (x ∘ S) B s) inferInstance] =ᵐ[P]
      fun ω ↦ wonhamPosterior p x σ (T : ℝ) (driftSignalProcess σ (x ∘ S) B T ω) i := by
  classical
  let ξ := driftSignalProcess σ (x ∘ S) B
  have hxS_meas : Measurable (x ∘ S) := measurable_comp_discrete hS x
  have hξ_meas : ∀ s, Measurable (ξ s) :=
    fun s ↦ measurable_driftSignalProcess σ hxS_meas hB_meas s
  have hBr_fun_meas : Measurable (fun ω t ↦ brownianBridge T B t ω) :=
    Measurable.of_eval fun t ↦ by
      by_cases ht : t < T
      · simp_rw [brownianBridge_of_lt ht]
        exact (hB_meas t).sub (measurable_const.mul (hB_meas T))
      · simp_rw [brownianBridge_of_ge (not_lt.mp ht)]; exact measurable_const
  let mξT : MeasurableSpace Ω := MeasurableSpace.comap (ξ T) inferInstance
  let mHist : MeasurableSpace Ω :=
    ⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ s) inferInstance
  let mBr : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω t ↦ brownianBridge T B t ω) inferInstance
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hmξT_le : mξT ≤ mΩ := (hξ_meas T).comap_le
  have hmHist_le : mHist ≤ mΩ := iSup_le fun s ↦ (hξ_meas s.1).comap_le
  have hmBr_le : mBr ≤ mΩ := hBr_fun_meas.comap_le
  have hm_le_sup : mHist ≤ mξT ⊔ mBr := by
    refine iSup_le fun ⟨s, hs⟩ ↦ ?_
    have heq : ξ s = (fun p : ℝ × (ℝ≥0 → ℝ) ↦ p.2 s + (s : ℝ) / (T : ℝ) * p.1) ∘
        (fun ω ↦ (ξ T ω, fun t ↦ brownianBridge T B t ω)) := by
      ext ω; simp only [Function.comp_apply, ξ, driftSignalProcess_apply]
      rw [eq_brownianBridge_add_secant_of_le hT hs B ω]; field_simp [hT_ne]; ring
    rw [heq, ← MeasurableSpace.comap_comp]
    have hcomp_meas : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) ↦ p.2 s + (s : ℝ) / (T : ℝ) * p.1) :=
      ((measurable_pi_apply s).comp measurable_snd).add (measurable_const.mul measurable_fst)
    have hprod_le : MeasurableSpace.comap (fun ω ↦ (ξ T ω, fun t ↦ brownianBridge T B t ω))
        inferInstance ≤ mξT ⊔ mBr := by
      rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk]
    exact (MeasurableSpace.comap_mono hcomp_meas.comap_le).trans hprod_le
  have hmξT_le_hist : mξT ≤ mHist := le_iSup (fun s : {s : ℝ≥0 // s ≤ T} ↦
    MeasurableSpace.comap (ξ s.1) inferInstance) ⟨T, le_rfl⟩
  have hBr_indep_S_BT : Indep mBr
      (MeasurableSpace.comap S inferInstance ⊔ MeasurableSpace.comap (B T) inferInstance) P := by
    have hSB : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance)
        (MeasurableSpace.comap S inferInstance) P :=
      ((IndepFun_iff_Indep _ _ _).mp hIndep).symm
    have hBr_le_B : mBr ≤ MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
      let proj : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t ↦
        if t < T then f t - (t : ℝ) / (T : ℝ) * f T else 0
      have hproj_meas : Measurable proj := Measurable.of_eval fun t ↦ by
        by_cases ht : t < T
        · simp only [proj, ht, ↓reduceIte]
          exact (measurable_pi_apply t).sub (measurable_const.mul (measurable_pi_apply T))
        · simp only [proj, ht, ↓reduceIte]; exact measurable_const
      have hcomp : (fun ω t ↦ brownianBridge T B t ω) = proj ∘ (fun ω t ↦ B t ω) := by
        ext ω t; by_cases ht : t < T
        · simp [proj, ht, brownianBridge_of_lt]
        · simp [proj, ht, brownianBridge_of_ge (not_lt.mp ht)]
      rw [show mBr = MeasurableSpace.comap (proj ∘ (fun ω t ↦ B t ω)) inferInstance by
        simp [mBr, hcomp], ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hproj_meas.comap_le
    have hBT_le_B : MeasurableSpace.comap (B T) inferInstance ≤
        MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
      rw [show B T = (fun f : ℝ≥0 → ℝ ↦ f T) ∘ (fun ω t ↦ B t ω) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply T).comap_le
    have hBr_ind_BT : Indep mBr (MeasurableSpace.comap (B T) inferInstance) P :=
      (IndepFun_iff_Indep _ _ _).mp (indepFun_brownianBridge_eval hB hT)
    have hS_ind_BT_Br : Indep (MeasurableSpace.comap S inferInstance)
        (MeasurableSpace.comap (B T) inferInstance ⊔ mBr) P :=
      indep_of_indep_of_le_right hSB.symm (sup_le hBT_le_B hBr_le_B)
    have hjoin : Indep (MeasurableSpace.comap (B T) inferInstance ⊔
        MeasurableSpace.comap S inferInstance) mBr P :=
      Indep.sup_left hBr_ind_BT.symm hS_ind_BT_Br
        (hB_meas T).comap_le hS.comap_le hmBr_le
    rw [sup_comm] at hjoin; exact hjoin.symm
  have hmξT_le_SBT : mξT ≤ MeasurableSpace.comap S inferInstance ⊔
      MeasurableSpace.comap (B T) inferInstance := by
    have heq : ξ T = (fun p : ι × ℝ ↦ σ * x p.1 * (T : ℝ) + p.2) ∘ (fun ω ↦ (S ω, B T ω)) := rfl
    rw [show mξT = MeasurableSpace.comap _ inferInstance from rfl, heq,
      ← MeasurableSpace.comap_comp]
    have hx_meas : Measurable x := by
      intro s _
      have hpre : x ⁻¹' s = ⋃ j ∈ (Finset.univ.filter fun j : ι ↦ x j ∈ s), ({j} : Set ι) := by
        ext j; simp
      rw [hpre]
      exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
    have hpm : Measurable (fun p : ι × ℝ ↦ σ * x p.1 * (T : ℝ) + p.2) :=
      ((measurable_const.mul (hx_meas.comp measurable_fst)).mul_const _).add measurable_snd
    refine (MeasurableSpace.comap_mono hpm.comap_le).trans ?_
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk]
  have hBr_indep_ξT_ind : Indep (mξT ⊔
      MeasurableSpace.comap ((S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))) inferInstance) mBr P := by
    have hind_le_S :
        MeasurableSpace.comap ((S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))) inferInstance ≤
          MeasurableSpace.comap S inferInstance := by
      have hm : Measurable ((({i} : Set ι).indicator fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator (measurableSet_singleton i)
      have heq : (S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) =
          (({i} : Set ι).indicator fun _ ↦ (1 : ℝ)) ∘ S := by
        ext ω; by_cases hω : S ω = i <;> simp [hω]
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
    exact indep_of_indep_of_le_left hBr_indep_S_BT.symm
      (sup_le hmξT_le_SBT (hind_le_S.trans le_sup_left))
  have hBT_indep : IndepFun S (B T) P := hIndep.comp measurable_id (measurable_pi_apply T)
  have hcond_base := condExp_indicator_eq_wonhamPosterior hS hp hT (hB.hasLaw_eval T)
    hBT_indep σ x (hξ_meas T) i
  have hind_int : Integrable ((S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator ((measurableSet_singleton i).preimage hS)
  have hcond_sup : P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mξT ⊔ mBr] =ᵐ[P]
      P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mξT] :=
    condExp_sup_left_ae_eq_of_indep hmξT_le hmBr_le hind_int hBr_indep_ξT_ind
  have hsm_hist : StronglyMeasurable[mHist]
      (P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mξT]) :=
    stronglyMeasurable_condExp.mono hmξT_le_hist
  have h2 : P[P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mξT ⊔ mBr] | mHist] =ᵐ[P]
      P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mξT] :=
    (condExp_congr_ae hcond_sup).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmHist_le hsm_hist integrable_condExp))
  have h3 := condExp_condExp_of_le hm_le_sup (sup_le hmξT_le hmBr_le)
    (f := (S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))) (μ := P)
  exact (h3.symm.trans h2).trans hcond_base

end Probabilistic

/-! ### 3. Long-Time Asymptotic Consistency -/

section Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Long-time drift recovery**: for `σ ≠ 0` and any Brownian motion `B` with strongly
measurable coordinates and a.s. continuous paths, `ξ_t / (σ * t) → X` as `t → ∞` almost surely. -/
theorem ae_tendsto_driftSignalProcess_div {P : Measure Ω} {σ : ℝ} (hσ : σ ≠ 0)
    (X : Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (B t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ driftSignalProcess σ X B t ω / (σ * (t : ℝ)))
      atTop (𝓝 (X ω)) := by
  filter_upwards [hB.ae_tendsto_div_atTop_zero hB_meas] with ω hω
  have hdiv : Tendsto (fun t : ℝ≥0 ↦ B t ω / (σ * (t : ℝ))) atTop (𝓝 0) := by
    have heq : (fun t : ℝ≥0 ↦ B t ω / (σ * (t : ℝ))) =
        fun t : ℝ≥0 ↦ σ⁻¹ * (B t ω / (t : ℝ)) := by ext t; ring
    rw [heq]; simpa using hω.const_mul σ⁻¹
  have hconst : (fun t : ℝ≥0 ↦ X ω + B t ω / (σ * (t : ℝ))) =ᶠ[atTop]
      fun t : ℝ≥0 ↦ driftSignalProcess σ X B t ω / (σ * (t : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    simp only [driftSignalProcess_apply]; field_simp [hσ, ht_ne]
  exact Tendsto.congr' hconst (by simpa using tendsto_const_nhds.add hdiv)

/-- **Long-time Wonham posterior consistency**: when `S` takes distinct real values `x j`
(`Function.Injective x`) with strictly positive priors `∀ j, 0 < p j` and `σ ≠ 0`, on the event
`S ω = i` the posterior share `wonhamPosterior p x σ t (ξ_t ω) i → 1` and every competing share
`wonhamPosterior p x σ t (ξ_t ω) j → 0` (`j ≠ i`) almost surely as `t → ∞`. -/
theorem ae_tendsto_wonhamPosterior_self {ι : Type*} [Fintype ι] {P : Measure Ω}
    {p x : ι → ℝ} (hp : ∀ j, 0 < p j) (hx : Function.Injective x)
    {σ : ℝ} (hσ : σ ≠ 0) (S : Ω → ι) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (B t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ wonhamPosterior p x σ (t : ℝ)
        (driftSignalProcess σ (x ∘ S) B t ω) (S ω)) atTop (𝓝 1) ∧
      ∀ j, j ≠ S ω → Tendsto (fun t : ℝ≥0 ↦ wonhamPosterior p x σ (t : ℝ)
        (driftSignalProcess σ (x ∘ S) B t ω) j) atTop (𝓝 0) := by
  classical
  filter_upwards [ae_tendsto_driftSignalProcess_div hσ (x ∘ S) hB hB_meas] with ω hω
  let ξ := driftSignalProcess σ (x ∘ S) B
  let i := S ω
  have hcomp_zero : ∀ j, j ≠ i →
      Tendsto (fun t : ℝ≥0 ↦
        (p j / p i) * Real.exp (σ * (x j - x i) * ξ t ω -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) * (t : ℝ))) atTop (𝓝 0) := by
    intro j hji
    have hdiff_ne : x j - x i ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hx h)
    have hc_neg : -(1 / 2 : ℝ) * σ ^ 2 * (x j - x i) ^ 2 < 0 := by
      have : 0 < σ ^ 2 * (x j - x i) ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hdiff_ne)
      linarith
    have hq_lim : Tendsto (fun t : ℝ≥0 ↦
        σ ^ 2 * (x j - x i) * (ξ t ω / (σ * (t : ℝ))) -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2)) atTop
        (𝓝 (-(1 / 2 : ℝ) * σ ^ 2 * (x j - x i) ^ 2)) := by
      have h1 := (hω.const_mul (σ ^ 2 * (x j - x i))).sub_const
        ((1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2))
      have hlim_eq : σ ^ 2 * (x j - x i) * (x ∘ S) ω -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) =
          -(1 / 2 : ℝ) * σ ^ 2 * (x j - x i) ^ 2 := by
        change σ ^ 2 * (x j - x i) * x i - (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) = _
        ring
      rwa [hlim_eq] at h1
    have hexp_arg : Tendsto (fun t : ℝ≥0 ↦
        (t : ℝ) * (σ ^ 2 * (x j - x i) * (ξ t ω / (σ * (t : ℝ))) -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2))) atTop atBot :=
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_mul_neg hc_neg hq_lim
    have harg_eq : (fun t : ℝ≥0 ↦
        σ * (x j - x i) * ξ t ω - (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) * (t : ℝ)) =ᶠ[atTop]
        fun t : ℝ≥0 ↦ (t : ℝ) * (σ ^ 2 * (x j - x i) * (ξ t ω / (σ * (t : ℝ))) -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
      have ht_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
      field_simp [hσ, ht_ne]
    have hexp0 : Tendsto (fun t : ℝ≥0 ↦
        Real.exp (σ * (x j - x i) * ξ t ω - (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) * (t : ℝ)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hexp_arg.congr' harg_eq.symm)
    simpa using hexp0.const_mul (p j / p i)
  have hterm_eq (j : ι) (t : ℝ≥0) :
      p j * wonhamWeight σ (x j) (t : ℝ) (ξ t ω) /
          (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω)) =
        (p j / p i) * Real.exp (σ * (x j - x i) * ξ t ω -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) * (t : ℝ)) := by
    have he : Real.exp (σ * x j * ξ t ω - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * (t : ℝ)) /
        Real.exp (σ * x i * ξ t ω - (1 / 2 : ℝ) * σ ^ 2 * x i ^ 2 * (t : ℝ)) =
        Real.exp (σ * (x j - x i) * ξ t ω -
          (1 / 2 : ℝ) * σ ^ 2 * (x j ^ 2 - x i ^ 2) * (t : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [← he, wonhamWeight_def, wonhamWeight_def]; ring
  have hden_ratio : Tendsto (fun t : ℝ≥0 ↦
      wonhamDenom p x σ (t : ℝ) (ξ t ω) / (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω)))
      atTop (𝓝 1) := by
    have hsum_eq (t : ℝ≥0) :
        wonhamDenom p x σ (t : ℝ) (ξ t ω) / (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω)) =
          1 + ∑ j ∈ Finset.univ.erase i,
            p j * wonhamWeight σ (x j) (t : ℝ) (ξ t ω) /
              (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω)) := by
      rw [wonhamDenom_def, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [div_self (mul_pos (hp i) (wonhamWeight_pos _ _ _ _)).ne']
    simp_rw [hsum_eq]
    have hrest : Tendsto (fun t : ℝ≥0 ↦ ∑ j ∈ Finset.univ.erase i,
        p j * wonhamWeight σ (x j) (t : ℝ) (ξ t ω) /
          (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω))) atTop (𝓝 0) := by
      have hsum_zero : ∀ s : Finset ι, (∀ j ∈ s, j ≠ i) →
          Tendsto (fun t : ℝ≥0 ↦ ∑ j ∈ s, p j * wonhamWeight σ (x j) (t : ℝ) (ξ t ω) /
            (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω))) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hne; simp_rw [Finset.sum_insert ha]
          have ha0 := (hcomp_zero a (hne a (Finset.mem_insert_self a s))).congr
            fun t ↦ (hterm_eq a t).symm
          have hs0 := ih fun j hj ↦ hne j (Finset.mem_insert_of_mem hj)
          simpa using ha0.add hs0
      exact hsum_zero _ fun j hj ↦ Finset.ne_of_mem_erase hj
    simpa using tendsto_const_nhds.add hrest
  refine ⟨?_, fun j hji ↦ ?_⟩
  · have h1 : Tendsto (fun t : ℝ≥0 ↦ (wonhamDenom p x σ (t : ℝ) (ξ t ω) /
        (p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω)))⁻¹) atTop (𝓝 1) := by
      simpa using hden_ratio.inv₀ one_ne_zero
    exact h1.congr fun t ↦ by rw [wonhamPosterior_def, inv_div]
  · have hnum := (hcomp_zero j hji).congr fun t ↦ (hterm_eq j t).symm
    have h0 := hnum.div hden_ratio one_ne_zero
    rw [zero_div] at h0
    exact h0.congr fun t ↦ by
      have hpi_ne : p i * wonhamWeight σ (x i) (t : ℝ) (ξ t ω) ≠ 0 :=
        (mul_pos (hp i) (wonhamWeight_pos _ _ _ _)).ne'
      rw [Pi.div_apply, wonhamPosterior_def, div_div_div_cancel_right₀ hpi_ne]

end Asymptotics

/-! ### 4. Derivative, Monotonicity, and Unimodality of Posterior Shares -/

section Unimodality

variable {ι : Type*} [Fintype ι]

/-- **Derivative of the Wonham posterior share**:
`d/dξ wonhamPosterior p x σ t ξ k = σ * wonhamPosterior p x σ t ξ k * (x k - ∑ j, x j * π_j(ξ))`. -/
theorem hasDerivAt_wonhamPosterior {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (x : ι → ℝ) (σ t : ℝ) (k : ι) (ξ : ℝ) :
    HasDerivAt (fun u ↦ wonhamPosterior p x σ t u k)
      ((σ * p k * wonhamWeight σ (x k) t ξ *
        ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ) /
        (wonhamDenom p x σ t ξ) ^ 2) ξ := by
  have hden_ne : wonhamDenom p x σ t ξ ≠ 0 := (wonhamDenom_pos hp hp_pos x σ t ξ).ne'
  have hw_deriv (j : ι) : HasDerivAt (fun u ↦ wonhamWeight σ (x j) t u)
      (σ * x j * wonhamWeight σ (x j) t ξ) ξ := by
    have hlin : HasDerivAt (fun u ↦ σ * x j * u - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)
        (σ * x j) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (σ * x j)).sub_const
        ((1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)
    simpa [wonhamWeight_def, mul_comm] using hlin.exp
  have hnum : HasDerivAt (fun u ↦ p k * wonhamWeight σ (x k) t u)
      (p k * (σ * x k * wonhamWeight σ (x k) t ξ)) ξ :=
    (hw_deriv k).const_mul (p k)
  have hden : HasDerivAt (fun u ↦ wonhamDenom p x σ t u)
      (∑ j, p j * (σ * x j * wonhamWeight σ (x j) t ξ)) ξ := by
    simp only [wonhamDenom_def]
    exact HasDerivAt.fun_sum fun j _ ↦ (hw_deriv j).const_mul (p j)
  have hdiv := hnum.div hden hden_ne
  have hnum_eq : p k * (σ * x k * wonhamWeight σ (x k) t ξ) * wonhamDenom p x σ t ξ -
      p k * wonhamWeight σ (x k) t ξ * ∑ j, p j * (σ * x j * wonhamWeight σ (x j) t ξ) =
      σ * p k * wonhamWeight σ (x k) t ξ * ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ := by
    simp only [wonhamDenom_def, Finset.mul_sum]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hfun : (fun u ↦ wonhamPosterior p x σ t u k) =
      (fun u ↦ (p k * wonhamWeight σ (x k) t u) / (wonhamDenom p x σ t u)) := rfl
  rw [hfun]
  convert hdiv using 1
  rw [hnum_eq]

/-- For the leftmost candidate (`x k ≤ x j` for all `j`, strictly for at least one `j`),
`ξ ↦ wonhamPosterior p x σ t ξ k` is strictly decreasing on `ℝ`. -/
theorem strictAnti_wonhamPosterior_of_min {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hmin : ∀ j, x k ≤ x j) (hstrict : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    StrictAnti (fun ξ ↦ wonhamPosterior p x σ t ξ k) := by
  classical
  refine strictAnti_of_deriv_neg fun ξ ↦ ?_
  rw [(hasDerivAt_wonhamPosterior (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t k ξ).deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero (wonhamDenom_pos (fun j ↦ (hp j).le)
    ⟨k, hp k⟩ x σ t ξ).ne')
  have hlead : 0 < σ * p k * wonhamWeight σ (x k) t ξ :=
    mul_pos (mul_pos hσ (hp k)) (wonhamWeight_pos _ _ _ _)
  obtain ⟨j₀, hj₀⟩ := hstrict
  have hsum_neg : ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ < 0 := by
    have hnonpos : ∀ j ∈ (Finset.univ : Finset ι),
        (x k - x j) * p j * wonhamWeight σ (x j) t ξ ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin j)) (hp j).le)
        (wonhamWeight_pos _ _ _ _).le
    have hj₀_neg : (x k - x j₀) * p j₀ * wonhamWeight σ (x j₀) t ξ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hj₀) (hp j₀))
        (wonhamWeight_pos _ _ _ _)
    have := Finset.add_sum_erase Finset.univ
      (fun j ↦ (x k - x j) * p j * wonhamWeight σ (x j) t ξ) (Finset.mem_univ j₀)
    have hrest : ∑ j ∈ Finset.univ.erase j₀,
        (x k - x j) * p j * wonhamWeight σ (x j) t ξ ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hnonpos j (Finset.mem_of_mem_erase hj)
    linarith
  exact mul_neg_of_pos_of_neg hlead hsum_neg

/-- For the rightmost candidate (`x j ≤ x k` for all `j`, strictly for at least one `j`),
`ξ ↦ wonhamPosterior p x σ t ξ k` is strictly increasing on `ℝ`. -/
theorem strictMono_wonhamPosterior_of_max {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hmax : ∀ j, x j ≤ x k) (hstrict : ∃ j, x j < x k) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    StrictMono (fun ξ ↦ wonhamPosterior p x σ t ξ k) := by
  refine strictMono_of_deriv_pos fun ξ ↦ ?_
  rw [(hasDerivAt_wonhamPosterior (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t k ξ).deriv]
  refine div_pos ?_ (sq_pos_of_ne_zero (wonhamDenom_pos (fun j ↦ (hp j).le)
    ⟨k, hp k⟩ x σ t ξ).ne')
  have hlead : 0 < σ * p k * wonhamWeight σ (x k) t ξ :=
    mul_pos (mul_pos hσ (hp k)) (wonhamWeight_pos _ _ _ _)
  obtain ⟨j₀, hj₀⟩ := hstrict
  exact mul_pos hlead (Finset.sum_pos' (fun j _ ↦ mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hmax j)) (hp j).le) (wonhamWeight_pos _ _ _ _).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos (sub_pos.mpr hj₀) (hp j₀))
      (wonhamWeight_pos _ _ _ _)⟩)

private lemma criticalRel {p x : ι → ℝ} {σ t : ℝ} (k : ι) (ξ : ℝ) :
    ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξ =
      Real.exp (σ * x k * ξ) * ∑ j, (x j - x k) * p j * Real.exp (σ * (x j - x k) * ξ -
        (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t) := by
  simp only [Finset.mul_sum, wonhamWeight_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Real.exp (σ * x k * ξ) * ((x j - x k) * p j *
      Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)) =
      (x j - x k) * p j * (Real.exp (σ * x k * ξ) *
        Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)) by ring,
    ← Real.exp_add]
  congr 2; ring

private lemma criticalG_strictMono {p x : ι → ℝ} (hp : ∀ j, 0 < p j) {k : ι}
    (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    StrictMono (fun ξ ↦ ∑ j, (x j - x k) * p j * Real.exp (σ * (x j - x k) * ξ -
      (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)) := by
  intro a b hab
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ?_
  · rcases le_total (x j) (x k) with hle | hlt
    · have hdx : σ * (x j - x k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ.le (sub_nonpos.mpr hle)
      exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by nlinarith))
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hp j).le)
    · have hdx : 0 ≤ σ * (x j - x k) := mul_nonneg hσ.le (sub_nonneg.mpr hlt)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (mul_nonneg (sub_nonneg.mpr hlt) (hp j).le)
  · obtain ⟨j₀, hj₀⟩ := hright
    have hdx : 0 < σ * (x j₀ - x k) := mul_pos hσ (sub_pos.mpr hj₀)
    exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith))
      (mul_pos (sub_pos.mpr hj₀) (hp j₀))⟩

/-- For an interior candidate (`∃ i, x i < x k` and `∃ j, x k < x j`), there exists a unique
critical point `ξ* : ℝ` satisfying `∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξ* = 0`. -/
theorem existsUnique_wonhamPosterior_criticalPoint {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hleft : ∃ i, x i < x k) (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∃! ξstar : ℝ, ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξstar = 0 := by
  classical
  let g : ℝ → ℝ := fun ξ ↦ ∑ j, (x j - x k) * p j * Real.exp (σ * (x j - x k) * ξ -
    (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)
  have hrel (ξ : ℝ) : ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξ =
      Real.exp (σ * x k * ξ) * g ξ := criticalRel k ξ
  have hmono : StrictMono g := criticalG_strictMono hp hright hσ t
  have hcont : Continuous g := by unfold g; fun_prop
  have htend_top : Tendsto g atTop atTop := by
    obtain ⟨j₀, hj₀⟩ := hright
    have hcoeff : 0 < (x j₀ - x k) * p j₀ := mul_pos (sub_pos.mpr hj₀) (hp j₀)
    let C₀ : ℝ := ∑ j with x j < x k, (x j - x k) * p j *
      Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)
    have hlower (ξ : ℝ) (hξ : 0 ≤ ξ) :
        (x j₀ - x k) * p j₀ * Real.exp (σ * (x j₀ - x k) * ξ -
          (1 / 2 : ℝ) * σ ^ 2 * x j₀ ^ 2 * t) + C₀ ≤ g ξ := by
      have hsplit : g ξ = (∑ j with x k ≤ x j, (x j - x k) * p j *
          Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)) +
          ∑ j with x j < x k, (x j - x k) * p j *
          Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t) := by
        dsimp only [g]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x k ≤ x j)]
        congr 2; ext j; simp [not_le]
      rw [hsplit]
      refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
      · refine Finset.single_le_sum (f := fun j ↦ (x j - x k) * p j *
            Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t))
          (fun j hj ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) (hp j).le)
            (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.le⟩)
      · have hj_lt : x j < x k := (Finset.mem_filter.mp hj).2
        have hneg : (x j - x k) * p j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hj_lt).le
          (hp j).le
        refine mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr ?_) hneg
        have : σ * (x j - x k) * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hσ.le (sub_neg.mpr hj_lt).le) hξ
        linarith
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hlower) ?_
    have hexp_top : Tendsto (fun ξ : ℝ ↦ σ * (x j₀ - x k) * ξ -
        (1 / 2 : ℝ) * σ ^ 2 * x j₀ ^ 2 * t) atTop atTop :=
      tendsto_atTop_add_const_right atTop _
        (tendsto_id.const_mul_atTop (mul_pos hσ (sub_pos.mpr hj₀)))
    exact tendsto_atTop_add_const_right atTop C₀
      ((Real.tendsto_exp_atTop.comp hexp_top).const_mul_atTop hcoeff)
  have htend_bot : Tendsto g atBot atBot := by
    obtain ⟨i₀, hi₀⟩ := hleft
    have hcoeff : (x i₀ - x k) * p i₀ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hi₀) (hp i₀)
    let C₁ : ℝ := ∑ j with x k < x j, (x j - x k) * p j *
      Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)
    have hupper (ξ : ℝ) (hξ : ξ ≤ 0) :
        g ξ ≤ (x i₀ - x k) * p i₀ * Real.exp (σ * (x i₀ - x k) * ξ -
          (1 / 2 : ℝ) * σ ^ 2 * x i₀ ^ 2 * t) + C₁ := by
      have hsplit : g ξ = (∑ j with x j ≤ x k, (x j - x k) * p j *
          Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)) +
          ∑ j with x k < x j, (x j - x k) * p j *
          Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t) := by
        dsimp only [g]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j ≤ x k)]
        congr 2; ext j; simp [not_le]
      rw [hsplit]
      refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
      · have hi_mem : i₀ ∈ Finset.univ.filter (fun j ↦ x j ≤ x k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.le⟩
        have hle0 : ∀ j ∈ Finset.univ.filter (fun j ↦ x j ≤ x k),
            (x j - x k) * p j * Real.exp (σ * (x j - x k) * ξ -
              (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t) ≤ 0 := fun j hj ↦
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (Finset.mem_filter.mp hj).2) (hp j).le) (Real.exp_pos _).le
        have hsum_er := Finset.add_sum_erase _ (fun j ↦ (x j - x k) * p j *
            Real.exp (σ * (x j - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)) hi_mem
        have hrest : ∑ j ∈ (Finset.univ.filter fun j ↦ x j ≤ x k).erase i₀,
            (x j - x k) * p j * Real.exp (σ * (x j - x k) * ξ -
              (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t) ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ hle0 j (Finset.mem_of_mem_erase hj)
        linarith
      · have hj_gt : x k < x j := (Finset.mem_filter.mp hj).2
        have hpos : 0 ≤ (x j - x k) * p j := mul_nonneg (sub_pos.mpr hj_gt).le (hp j).le
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpos
        have : σ * (x j - x k) * ξ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσ.le (sub_pos.mpr hj_gt).le) hξ
        linarith
    refine tendsto_atBot_mono' atBot ((eventually_le_atBot (0 : ℝ)).mono hupper) ?_
    have hexp_top : Tendsto (fun ξ : ℝ ↦ σ * (x i₀ - x k) * ξ -
        (1 / 2 : ℝ) * σ ^ 2 * x i₀ ^ 2 * t) atBot atTop := by
      have hneg : σ * (x i₀ - x k) < 0 := mul_neg_of_pos_of_neg hσ (sub_neg.mpr hi₀)
      exact tendsto_atTop_add_const_right atBot _
        ((tendsto_const_mul_atTop_of_neg hneg).mpr tendsto_id)
    have hmul_bot : Tendsto (fun ξ : ℝ ↦ (x i₀ - x k) * p i₀ *
        Real.exp (σ * (x i₀ - x k) * ξ - (1 / 2 : ℝ) * σ ^ 2 * x i₀ ^ 2 * t)) atBot atBot :=
      (tendsto_const_mul_atBot_of_neg hcoeff).mpr (Real.tendsto_exp_atTop.comp hexp_top)
    exact tendsto_atBot_add_const_right atBot C₁ hmul_bot
  obtain ⟨ξ₁, hξ₁⟩ := (htend_bot.eventually_le_atBot 0).exists
  obtain ⟨ξ₂, hξ₂⟩ := (htend_top.eventually_ge_atTop 0).exists
  have hle_ext : ξ₁ ≤ ξ₂ := by
    by_contra hlt
    exact lt_irrefl (0 : ℝ) (hξ₂.trans_lt ((hmono (not_le.mp hlt)).trans_le hξ₁))
  obtain ⟨ξstar, _, hzero⟩ := intermediate_value_Icc hle_ext hcont.continuousOn ⟨hξ₁, hξ₂⟩
  refine ⟨ξstar, ?_, fun ξ hξ ↦ hmono.injective ?_⟩
  · change ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξstar = 0
    rw [hrel, hzero, mul_zero]
  · change ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξ = 0 at hξ
    rw [hrel, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hξ
    exact hξ.trans hzero.symm

/-- **Unimodality of an interior Wonham posterior share**: at a critical point `ξ*` with a
higher-drift state `∃ j, x k < x j`, `wonhamPosterior p x σ t ξ k ≤ wonhamPosterior p x σ t ξ* k`
for every `ξ : ℝ`. -/
theorem wonhamPosterior_le_criticalPoint {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hcrit : ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξstar = 0)
    (ξ : ℝ) :
    wonhamPosterior p x σ t ξ k ≤ wonhamPosterior p x σ t ξstar k := by
  have hsign : ∀ u : ℝ, (u < ξstar → 0 < deriv (fun v ↦ wonhamPosterior p x σ t v k) u) ∧
      (ξstar < u → deriv (fun v ↦ wonhamPosterior p x σ t v k) u < 0) := by
    intro u
    rw [(hasDerivAt_wonhamPosterior (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t k u).deriv]
    have hden2 : 0 < (wonhamDenom p x σ t u) ^ 2 :=
      sq_pos_of_ne_zero (wonhamDenom_pos (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t u).ne'
    have hlead : 0 < σ * p k * wonhamWeight σ (x k) t u :=
      mul_pos (mul_pos hσ (hp k)) (wonhamWeight_pos _ _ _ _)
    let g : ℝ → ℝ := fun v ↦ ∑ j, (x j - x k) * p j * Real.exp (σ * (x j - x k) * v -
      (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2 * t)
    have hrel (v : ℝ) : ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t v =
        -(Real.exp (σ * x k * v) * g v) := by
      have h1 := criticalRel (p := p) (x := x) (σ := σ) (t := t) k v
      rw [← h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hg_star : g ξstar = 0 := by
      have h1 : -(Real.exp (σ * x k * ξstar) * g ξstar) = 0 := by
        rw [← hrel ξstar]
        calc ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξstar
            = -∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξstar := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hcrit, neg_zero]
      simpa [(Real.exp_pos _).ne'] using h1
    have hg_mono : StrictMono g := criticalG_strictMono hp hright hσ t
    refine ⟨fun hu ↦ div_pos ?_ hden2, fun hu ↦ div_neg_of_neg_of_pos ?_ hden2⟩
    · rw [hrel u]
      exact mul_pos hlead (neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (hg_star ▸ hg_mono hu)))
    · rw [hrel u]
      exact mul_neg_of_pos_of_neg hlead
        (neg_neg_iff_pos.mpr (mul_pos (Real.exp_pos _) (hg_star ▸ hg_mono hu)))
  have hcont : Continuous (fun v ↦ wonhamPosterior p x σ t v k) :=
    continuous_wonhamPosterior (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t k
  have hd_at (v : ℝ) : DifferentiableAt ℝ (fun w ↦ wonhamPosterior p x σ t w k) v :=
    (hasDerivAt_wonhamPosterior (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t k v).differentiableAt
  rcases le_total ξ ξstar with hle | hge
  · refine monotoneOn_of_deriv_nonneg (convex_Iic ξstar) hcont.continuousOn
      (fun v _ ↦ (hd_at v).differentiableWithinAt) (fun v hv ↦ ?_) hle le_rfl hle
    rw [interior_Iic] at hv; exact (hsign v).1 hv |>.le
  · refine antitoneOn_of_deriv_nonpos (convex_Ici ξstar) hcont.continuousOn
      (fun v _ ↦ (hd_at v).differentiableWithinAt) (fun v hv ↦ ?_) le_rfl hge hge
    rw [interior_Ici] at hv; exact (hsign v).2 hv |>.le

/-- Strict upper bound `< 1` on the global maximum of an interior posterior share. -/
theorem wonhamPosterior_criticalPoint_lt_one {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) (σ t ξstar : ℝ) :
    wonhamPosterior p x σ t ξstar k < 1 := by
  obtain ⟨j, hj⟩ := hright
  have hjk : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hj
  exact wonhamPosterior_lt_one (fun l ↦ (hp l).le) hjk (hp j) x σ t ξstar

/-- **Fatal-strategy zero-probability threshold**: if the maximum attainable share at a critical
point `ξ*` with `∃ j, x k < x j` is strictly below `1 / N`, candidate `k` can never lead all
competitors for any observation `ξ`, so its winning event has probability `0`. -/
theorem probReal_wonhamPosterior_max_eq_zero_of_criticalPoint_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p : ι → ℝ} (hp : ∀ j, 0 < p j)
    {x : ι → ℝ} {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) {ξstar : ℝ}
    (hcrit : ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξstar = 0)
    (hlt : wonhamPosterior p x σ t ξstar k < 1 / (Fintype.card ι : ℝ)) (ξ : Ω → ℝ) :
    P.real {ω | ∀ j, j ≠ k → wonhamPosterior p x σ t (ξ ω) j <
      wonhamPosterior p x σ t (ξ ω) k} = 0 := by
  have hempty : {ω : Ω | ∀ j, j ≠ k →
      wonhamPosterior p x σ t (ξ ω) j < wonhamPosterior p x σ t (ξ ω) k} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    by_contra hwin; push Not at hwin
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨k⟩
    have hden_ne : wonhamDenom p x σ t (ξ ω) ≠ 0 :=
      (wonhamDenom_pos (fun j ↦ (hp j).le) ⟨k, hp k⟩ x σ t (ξ ω)).ne'
    have hsum1 : ∑ j, wonhamPosterior p x σ t (ξ ω) j = 1 := sum_wonhamPosterior_eq_one hden_ne
    have hle_k : ∀ j, wonhamPosterior p x σ t (ξ ω) j ≤ wonhamPosterior p x σ t (ξ ω) k := by
      intro j; by_cases hjk : j = k
      · subst hjk; exact le_rfl
      · exact (hwin j hjk).le
    have h1_le : 1 ≤ (Fintype.card ι : ℝ) * wonhamPosterior p x σ t (ξ ω) k := by
      calc 1 = ∑ j, wonhamPosterior p x σ t (ξ ω) j := hsum1.symm
        _ ≤ ∑ _j : ι, wonhamPosterior p x σ t (ξ ω) k := Finset.sum_le_sum fun j _ ↦ hle_k j
        _ = (Fintype.card ι : ℝ) * wonhamPosterior p x σ t (ξ ω) k := by simp
    have hge_inv : 1 / (Fintype.card ι : ℝ) ≤ wonhamPosterior p x σ t (ξ ω) k :=
      (div_le_iff₀' hcard_pos).mpr h1_le
    have hle_star := wonhamPosterior_le_criticalPoint hp hright hσ t hcrit (ξ ω)
    linarith
  rw [hempty, measureReal_empty]

end Unimodality

/-! ### 5. Time-Dependent Information Rate Extension -/

section TimeDependent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Exponential weight `exp (x * J - (1 / 2) * x ^ 2 * I)` for deterministic time-varying
information rate `σ_t`, where `J = ∫_0^T σ_s dξ_s` and `I = ∫_0^T σ_s^2 ds`. -/
def timeDepWonhamWeight (x J I : ℝ) : ℝ :=
  Real.exp (x * J - (1 / 2 : ℝ) * x ^ 2 * I)

/-- Definitional unfolding of `timeDepWonhamWeight`. -/
theorem timeDepWonhamWeight_def (x J I : ℝ) :
    timeDepWonhamWeight x J I = Real.exp (x * J - (1 / 2 : ℝ) * x ^ 2 * I) := rfl

/-- `timeDepWonhamWeight` agrees with `wonhamWeight 1 x I J`. -/
theorem timeDepWonhamWeight_eq_wonhamWeight (x J I : ℝ) :
    timeDepWonhamWeight x J I = wonhamWeight 1 x I J := by simp [timeDepWonhamWeight_def]

variable {ι : Type*} [Fintype ι]

/-- Normalization denominator for the time-dependent Wonham posterior. -/
def timeDepWonhamDenom (p x : ι → ℝ) (J I : ℝ) : ℝ := ∑ j, p j * timeDepWonhamWeight (x j) J I
/-- Definitional unfolding of `timeDepWonhamDenom`. -/
theorem timeDepWonhamDenom_def (p x : ι → ℝ) (J I : ℝ) :
    timeDepWonhamDenom p x J I = ∑ j, p j * timeDepWonhamWeight (x j) J I := rfl
/-- Time-dependent Wonham posterior probability of state `i`. -/
def timeDepWonhamPosterior (p x : ι → ℝ) (J I : ℝ) (i : ι) : ℝ :=
  p i * timeDepWonhamWeight (x i) J I / timeDepWonhamDenom p x J I
/-- Definitional unfolding of `timeDepWonhamPosterior`. -/
theorem timeDepWonhamPosterior_def (p x : ι → ℝ) (J I : ℝ) (i : ι) :
    timeDepWonhamPosterior p x J I i =
      p i * timeDepWonhamWeight (x i) J I / timeDepWonhamDenom p x J I := rfl
/-- Time-dependent Wonham posterior agrees with `wonhamPosterior p x 1 I J i`. -/
theorem timeDepWonhamPosterior_eq_wonhamPosterior (p x : ι → ℝ) (J I : ℝ) (i : ι) :
    timeDepWonhamPosterior p x J I i = wonhamPosterior p x 1 I J i := by
  simp [timeDepWonhamPosterior_def, wonhamPosterior_def, timeDepWonhamDenom_def,
    wonhamDenom_def, timeDepWonhamWeight_eq_wonhamWeight]

/-- **Time-dependent signal law and Bayes posterior**: using the Paley–Wiener–Zygmund integral
`W_σ = hB.wienerIntegralL2 T σ_Lp` (`HasLaw N(0, ∫_0^T σ_s^2 ds)`), the integrated signal
`J = X * I + W_σ` satisfies the exact Wonham posterior formula. -/
theorem condExp_indicator_eq_timeDepWonhamPosterior [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S)
    (hp : ∀ i, P.real (S ⁻¹' {i}) = p i)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (σ_Lp : Lp ℝ 2 (timeMeasure T))
    (hIndep : IndepFun S (hB.wienerIntegralL2 T σ_Lp) P)
    {I : ℝ≥0} (hI : 0 < I) (hI_eq : (I : ℝ) = ∫ t, (σ_Lp t) ^ 2 ∂(timeMeasure T))
    (x : ι → ℝ) (i : ι) :
    let Wσ : Ω → ℝ := hB.wienerIntegralL2 T σ_Lp
    let J : Ω → ℝ := fun ω ↦ x (S ω) * (I : ℝ) + Wσ ω
    HasLaw Wσ (gaussianReal 0 I) P ∧
      (P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap J inferInstance] =ᵐ[P]
        fun ω ↦ timeDepWonhamPosterior p x (J ω) (I : ℝ) i) := by
  intro Wσ J
  have hW_law : HasLaw Wσ (gaussianReal 0 I) P := by
    have hv : ‖σ_Lp‖₊ ^ 2 = I := by
      ext
      rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq, L2.inner_def, hI_eq]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
    have hlaw := hB.hasLaw_wienerIntegralL2 T σ_Lp
    rwa [hv] at hlaw
  refine ⟨hW_law, ?_⟩
  let B' : ℝ≥0 → Ω → ℝ := fun _ ω ↦ Wσ ω
  have hxS_meas : Measurable (x ∘ S) := measurable_comp_discrete hS x
  have hW_meas : Measurable Wσ := Lp.stronglyMeasurable _ |>.measurable
  have hJ_eq : J = driftSignalProcess (1 : ℝ) (x ∘ S) B' I := by
    ext ω; simp [J, driftSignalProcess_apply, B']
  have hJ_meas : Measurable (driftSignalProcess (1 : ℝ) (x ∘ S) B' I) :=
    ((measurable_const.mul hxS_meas).mul_const (I : ℝ)).add hW_meas
  have hpost := condExp_indicator_eq_wonhamPosterior hS hp hI (B := B') hW_law hIndep 1 x hJ_meas i
  filter_upwards [hpost] with ω hω
  rw [← hJ_eq] at hω; rw [hω, timeDepWonhamPosterior_eq_wonhamPosterior]

end TimeDependent

/-! ### 6. Domain-Authentic Witness on Product Path Space -/

section Witness

/-- **Domain-authentic `[Nontrivial]` Wonham drift witness**: on `Fin 3 × (ℕ → C(unitInterval, ℝ))`
equipped with `(categoricalMeasure p).prod stdWienerInfinitePi`, `S := Prod.fst` and
`B t ω := gluedWienerProcess t ω.2`, the noise is a standard continuous Brownian motion independent
of `S`, and conditioning `1_{S = i}` on the full observation history `{ξ_s}_{0 ≤ s ≤ T}` equals
`wonhamPosterior` almost everywhere. -/
theorem exists_nontrivial_wonhamDrift_witness (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    (x : Fin 3 → ℝ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (i : Fin 3) :
    let P := (categoricalMeasure p).prod stdWienerInfinitePi
    let S : Fin 3 × (ℕ → C(unitInterval, ℝ)) → Fin 3 := Prod.fst
    let B : ℝ≥0 → Fin 3 × (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess t ω.2
    IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ IndepFun S (fun ω t ↦ B t ω) P ∧
      (∀ j, P.real (S ⁻¹' {j}) = (p.weights j : ℝ)) ∧
      (P[(S ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) |
          ⨆ s : {s : ℝ≥0 // s ≤ T},
            MeasurableSpace.comap (driftSignalProcess σ (x ∘ S) B s) inferInstance] =ᵐ[P]
        fun ω ↦ wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x σ (T : ℝ)
          (driftSignalProcess σ (x ∘ S) B T ω) i) := by
  intro P S B
  have hP : IsProbabilityMeasure P := inferInstance
  have hmp2 : MeasurePreserving Prod.snd P stdWienerInfinitePi := measurePreserving_snd
  have hB_pre : IsPreBrownianReal B P :=
    ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp2.hasLaw⟩
  have hB : IsBrownianReal B P :=
    ⟨hB_pre, Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess ω.2⟩
  have hB_meas : ∀ t, Measurable (B t) :=
    fun t ↦ (measurable_gluedWienerProcess t).comp measurable_snd
  have hIndep : IndepFun S (fun ω t ↦ B t ω) P :=
    indepFun_prod measurable_id (Measurable.of_eval fun t ↦ measurable_gluedWienerProcess t)
  have hp : ∀ j, P.real (S ⁻¹' {j}) = (p.weights j : ℝ) := fun j ↦ by
    have hset : S ⁻¹' {j} = ({j} : Set (Fin 3)) ×ˢ Set.univ := by ext ⟨a, _⟩; simp [S]
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
      categoricalMeasure_singleton, ENNReal.coe_toReal]
  exact ⟨hP, hB, hIndep, hp,
    condExp_indicator_eq_wonhamPosterior_history measurable_fst hp hT hB_pre hB_meas hIndep σ x i⟩

end Witness

end ProbabilityTheory
