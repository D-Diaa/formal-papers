module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Pearson's Chi-Squared Goodness-of-Fit Statistic and Asymptotic Chi-Squared Theorem

This module defines Pearson's chi-squared goodness-of-fit statistic
`Statistics.pearsonChiSquaredStat` on an arbitrary finite category type `ι`, establishes its basic
finite-sample algebraic properties and exact bridge to `InformationTheory.chiSqDiv` via the
empirical categorical measure, develops the reduced multinomial covariance matrix and its
Sherman–Morrison precision inverse (identifying Pearson's statistic with the reduced Mahalanobis
quadratic form), and proves Pearson's classical chi-squared limit theorem under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Goodness-of-fit statistic and `χ²`-divergence bridge**:
   `Statistics.pearsonChiSquaredStat`, nonnegativity, zero and strict positivity criteria, bijection
   invariance, the expanded ratio-sum minus sample-size identity, multiplicative scaling, degenerate
   one-category vanishing, and the exact identity
   `n * (chiSqDiv μ_hat (categoricalMeasure p)).toReal = pearsonChiSquaredStat n N p`.
2. **Reduced multinomial covariance and precision matrices**:
   For a strictly positive probability vector `p : Convexity.StdSimplex ℝ≥0 ι` and a dropped
   reference category `i₀ : ι`, the reduced covariance `Statistics.reducedMultinomialCov p i₀`
   on `{i : ι // i ≠ i₀}` and explicit Sherman–Morrison precision matrix
   `Statistics.reducedMultinomialPrecision p i₀` satisfy `Σ_κ * B_κ = 1`, `B_κ * Σ_κ = 1`,
   `B_κ.PosDef`, `Σ_κ⁻¹ = B_κ`, `Σ_κ.PosDef`, and exact equivalence between
   `ProbabilityTheory.mahalanobisForm (reducedMultinomialCov p i₀)` on centered normalized cell
   counts and `Statistics.pearsonChiSquaredStat`.
3. **Pearson's chi-squared asymptotic theorems**:
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure` (canonical
   multinomial convergence to `TauCeti.Probability.chiSquaredMeasure (|ι| - 1)`),
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat` (general varying-space `HasLaw` form),
   and `Statistics.tendstoInDistribution_pearsonChiSquaredStat_iid`
   (i.i.d. categorical sequence form), covering both `|ι| = 1` (point mass at `0`) and `|ι| > 1`
   via the multivariate central limit theorem and continuous mapping of the reduced Mahalanobis
   form.
4. **Non-vacuity witness**:
   `Statistics.exists_pearsonChiSquaredStat_witness` instantiates the statistic, `χ²`-divergence
   bridge, reduced Mahalanobis representation, and asymptotic `χ²_2` convergence on `Fin 3`.
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
  WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Statistics

/-! ### 1. Pearson's Chi-Squared Statistic and Empirical Chi-Squared Divergence Bridge -/

section GoodnessOfFitStat

variable {ι : Type*} [Fintype ι]

/-- **Pearson's chi-squared goodness-of-fit statistic**
$\sum_{i \in \iota} \frac{(N_i - n p_i)^2}{n p_i}$ for observed cell counts `N : ι → ℕ`,
total sample size `n : ℕ`, and null cell probabilities `p : ι → ℝ`. When `n = 0` or `p i = 0`,
totalized real division evaluates the corresponding summands to `0`. -/
def pearsonChiSquaredStat (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) : ℝ :=
  ∑ i, ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i)

/-- Definitional unfolding of `Statistics.pearsonChiSquaredStat`. -/
theorem pearsonChiSquaredStat_def (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat n N p = ∑ i, ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i) := rfl

/-- With zero trials (`n = 0`), `Statistics.pearsonChiSquaredStat` equals `0` by totalized
division. -/
@[simp, grind =]
theorem pearsonChiSquaredStat_zero_trials (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat 0 N p = 0 := by
  simp [pearsonChiSquaredStat_def]

/-- Nonnegativity of `Statistics.pearsonChiSquaredStat` whenever all cell weights satisfy
`0 ≤ p i`. -/
theorem pearsonChiSquaredStat_nonneg {n : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ pearsonChiSquaredStat n N p :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (hp i))

/-- For `n ≠ 0` and strictly positive cell weights `∀ i, 0 < p i`,
`Statistics.pearsonChiSquaredStat n N p = 0` holds if and only if every observed count `N i`
equals its expected count `(n : ℝ) * p i`. -/
theorem pearsonChiSquaredStat_eq_zero_iff {n : ℕ} {N : ι → ℕ} {p : ι → ℝ}
    (hn : n ≠ 0) (hp : ∀ i, 0 < p i) :
    pearsonChiSquaredStat n N p = 0 ↔ ∀ i, (N i : ℝ) = (n : ℝ) * p i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [pearsonChiSquaredStat_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (mul_pos hn_pos (hp i)).le]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [h i, sub_self, zero_pow two_ne_zero, zero_div]⟩
  have hden : (n : ℝ) * p i ≠ 0 := (mul_pos hn_pos (hp i)).ne'
  have hsq := h i (Finset.mem_univ i)
  rw [div_eq_zero_iff, or_iff_left hden] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For `n ≠ 0` and strictly positive cell weights `∀ i, 0 < p i`,
`0 < Statistics.pearsonChiSquaredStat n N p` holds if and only if some cell deviates from its
expected count `(n : ℝ) * p i`. -/
theorem pearsonChiSquaredStat_pos_iff {n : ℕ} {N : ι → ℕ} {p : ι → ℝ}
    (hn : n ≠ 0) (hp : ∀ i, 0 < p i) :
    0 < pearsonChiSquaredStat n N p ↔ ∃ i, (N i : ℝ) ≠ (n : ℝ) * p i := by
  rw [lt_iff_le_and_ne, and_iff_right (pearsonChiSquaredStat_nonneg fun i ↦ (hp i).le), ne_comm,
    ne_eq, pearsonChiSquaredStat_eq_zero_iff hn hp, not_forall]

/-- Bijection invariance of `Statistics.pearsonChiSquaredStat` under reindexing categories along an
equivalence `e : ι' ≃ ι`. -/
theorem pearsonChiSquaredStat_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat n (N ∘ e) (p ∘ e) = pearsonChiSquaredStat n N p := by
  simpa only [pearsonChiSquaredStat_def, Function.comp_apply] using
    e.sum_comp fun i ↦ ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i)

/-- Classical expanded form of Pearson's chi-squared statistic: when `n ≠ 0`, `∑ i, N i = n`,
`∑ i, p i = 1`, and `∀ i, p i ≠ 0`,
`pearsonChiSquaredStat n N p = (∑ i, (N i : ℝ) ^ 2 / ((n : ℝ) * p i)) - n`. -/
theorem pearsonChiSquaredStat_eq_sum_div_sub {n : ℕ} {N : ι → ℕ} {p : ι → ℝ}
    (hn : n ≠ 0) (hN : ∑ i, N i = n) (hp_sum : ∑ i, p i = 1) (hp_ne : ∀ i, p i ≠ 0) :
    pearsonChiSquaredStat n N p = (∑ i, (N i : ℝ) ^ 2 / ((n : ℝ) * p i)) - (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hN_real : ∑ i, (N i : ℝ) = (n : ℝ) := by exact_mod_cast hN
  rw [pearsonChiSquaredStat_def]
  have hterm (i : ι) : ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i) =
      (N i : ℝ) ^ 2 / ((n : ℝ) * p i) - 2 * (N i : ℝ) + (n : ℝ) * p i := by
    have hpi : p i ≠ 0 := hp_ne i
    field_simp [hn_ne, hpi]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hN_real,
    hp_sum]
  ring

/-- Scaling both the total sample size `n` and every cell count `N i` by a positive factor `c : ℕ`
scales `Statistics.pearsonChiSquaredStat` by `c`. -/
theorem pearsonChiSquaredStat_mul {c n : ℕ} (hc : c ≠ 0) (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat (c * n) (fun i ↦ c * N i) p = (c : ℝ) * pearsonChiSquaredStat n N p := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  simp only [pearsonChiSquaredStat_def, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hnp : (n : ℝ) * p i = 0
  · simp [hnp, mul_assoc]
  · field_simp [hc_ne, hnp]

/-- On a single-category index type (`[Subsingleton ι]`), any count vector summing to `n` and
probability vector `p : StdSimplex ℝ≥0 ι` make `Statistics.pearsonChiSquaredStat` vanish. -/
theorem pearsonChiSquaredStat_eq_zero_of_subsingleton [Subsingleton ι]
    {n : ℕ} {N : ι → ℕ} {p : StdSimplex ℝ≥0 ι} (hN : ∑ i, N i = n) :
    pearsonChiSquaredStat n N (fun i ↦ p.weights i) = 0 := by
  rw [pearsonChiSquaredStat_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset ι) = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ ↦ Subsingleton.elim j i⟩
  have hNi : N i = n := by rw [← hN, ← Finset.sum_singleton N i, ← huniv]
  have hpi : (p.weights i : ℝ) = 1 := by
    rw [← (by exact_mod_cast p.total_of_fintype : ∑ j, (p.weights j : ℝ) = 1),
      ← Finset.sum_singleton (fun j ↦ (p.weights j : ℝ)) i, ← huniv]
  rw [hNi, hpi]; simp

/-- The empirical categorical measure on `ι` associated with observed cell counts `N : ι → ℕ` and
total sample size `n : ℕ`, assigning mass `(N i : ℝ) / n` to each atom `i`. -/
def empiricalCategoricalMeasure [MeasurableSpace ι] (n : ℕ) (N : ι → ℕ) : Measure ι :=
  ∑ i, ENNReal.ofReal ((N i : ℝ) / (n : ℝ)) • Measure.dirac i

/-- Definitional formula for `Statistics.empiricalCategoricalMeasure`. -/
theorem empiricalCategoricalMeasure_def [MeasurableSpace ι] (n : ℕ) (N : ι → ℕ) :
    empiricalCategoricalMeasure n N = ∑ i, ENNReal.ofReal ((N i : ℝ) / (n : ℝ)) • Measure.dirac i :=
  rfl

/-- Singleton mass of `Statistics.empiricalCategoricalMeasure` when singletons are measurable. -/
@[simp, grind =]
theorem empiricalCategoricalMeasure_singleton [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) (N : ι → ℕ) (i : ι) :
    empiricalCategoricalMeasure n N {i} = ENNReal.ofReal ((N i : ℝ) / (n : ℝ)) := by
  classical
  rw [empiricalCategoricalMeasure_def, _root_.sum_apply]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), Pi.single_apply]

/-- When `n ≠ 0` and `∑ i, N i = n`, `Statistics.empiricalCategoricalMeasure n N` is a probability
measure on `ι`. -/
theorem isProbabilityMeasure_empiricalCategoricalMeasure [MeasurableSpace ι]
    {n : ℕ} {N : ι → ℕ} (hn : n ≠ 0) (hN : ∑ i, N i = n) :
    IsProbabilityMeasure (empiricalCategoricalMeasure n N) := by
  rw [isProbabilityMeasure_iff, empiricalCategoricalMeasure_def, _root_.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  have hsum : ∑ i : ι, (N i : ℝ) / (n : ℝ) = 1 := by
    have hN_real : ∑ i, (N i : ℝ) = (n : ℝ) := by exact_mod_cast hN
    rw [← Finset.sum_div, hN_real, div_self (Nat.cast_ne_zero.mpr hn)]
  rw [hsum, ENNReal.ofReal_one]

/-- **Exact bridge between Pearson's chi-squared statistic and Pearson `χ²`-divergence**: for a
positive sample size `n ≠ 0` and strictly positive probability vector `p : StdSimplex ℝ≥0 ι`,
scaling `InformationTheory.chiSqDiv (empiricalCategoricalMeasure n N) (categoricalMeasure p)` by
`n` recovers `Statistics.pearsonChiSquaredStat n N (fun i ↦ p.weights i)`. -/
theorem mul_toReal_chiSqDiv_empiricalCategoricalMeasure [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (n : ℕ) (N : ι → ℕ) (p : StdSimplex ℝ≥0 ι)
    (hn : n ≠ 0) (hp : ∀ i, 0 < p.weights i) :
    (n : ℝ) *
        (InformationTheory.chiSqDiv (empiricalCategoricalMeasure n N)
          (categoricalMeasure p)).toReal =
      pearsonChiSquaredStat n N (fun i ↦ p.weights i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set μ := empiricalCategoricalMeasure n N
  set ν := categoricalMeasure p
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]; rw [empiricalCategoricalMeasure_def, _root_.sum_apply]
    simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hp_sing (i : ι) : ν {i} ≠ 0 := by
    rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hp i).ne'
  have hrn (i : ι) : (μ.rnDeriv ν i).toReal = ((N i : ℝ) / (n : ℝ)) / (p.weights i : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hp_sing i)
      (by rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_top), ENNReal.toReal_div]
    simp only [μ, ν, empiricalCategoricalMeasure_singleton, categoricalMeasure_singleton,
      ENNReal.coe_toReal]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [chiSqDiv_of_ac (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing),
    lintegral_fintype]
  have hterm (i : ι) : ENNReal.ofReal (((μ.rnDeriv ν i).toReal - 1) ^ 2) * ν {i} =
      ENNReal.ofReal ((((N i : ℝ) / (n : ℝ)) / (p.weights i : ℝ) - 1) ^ 2 *
        (p.weights i : ℝ)) := by
    rw [hrn i, (by rw [categoricalMeasure_singleton, ENNReal.ofReal_coe_nnreal] :
      ν {i} = ENNReal.ofReal (p.weights i : ℝ)), ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))]
  rw [Finset.mul_sum, pearsonChiSquaredStat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi_ne : (p.weights i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp i).ne'
  field_simp [hn_ne, hpi_ne]

end GoodnessOfFitStat

/-! ### 2. Reduced Multinomial Covariance Matrix and Mahalanobis Form Identity -/

section ReducedMultinomialCov

variable {ι : Type*} [DecidableEq ι]

/-- The reduced `(ι \ {i₀}) × (ι \ {i₀})` multinomial covariance matrix
$\Sigma_{\kappa} = \mathrm{diag}(p_{\kappa}) - p_{\kappa} p_{\kappa}^\top$ obtained by
dropping a single reference category `i₀ : ι`. -/
def reducedMultinomialCov (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
  Matrix.diagonal (fun j ↦ (p.weights j.1 : ℝ)) -
    Matrix.vecMulVec (fun j ↦ (p.weights j.1 : ℝ)) (fun j ↦ (p.weights j.1 : ℝ))

/-- Definitional formula for `Statistics.reducedMultinomialCov`. -/
theorem reducedMultinomialCov_def (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    reducedMultinomialCov p i₀ =
      Matrix.diagonal (fun j ↦ (p.weights j.1 : ℝ)) -
        Matrix.vecMulVec (fun j ↦ (p.weights j.1 : ℝ)) (fun j ↦ (p.weights j.1 : ℝ)) := rfl

/-- The explicit Sherman–Morrison inverse of `Statistics.reducedMultinomialCov`:
$B_{\kappa} = \mathrm{diag}(p_{\kappa}^{-1}) + p_{i_0}^{-1} \mathbf{1}\mathbf{1}^\top$. -/
def reducedMultinomialPrecision (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
  Matrix.diagonal (fun j ↦ (p.weights j.1 : ℝ)⁻¹) +
    (p.weights i₀ : ℝ)⁻¹ • Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))

/-- Definitional formula for `Statistics.reducedMultinomialPrecision`. -/
theorem reducedMultinomialPrecision_def (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    reducedMultinomialPrecision p i₀ =
      Matrix.diagonal (fun j ↦ (p.weights j.1 : ℝ)⁻¹) +
        (p.weights i₀ : ℝ)⁻¹ • Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := rfl

/-- `Statistics.reducedMultinomialCov p i₀` is symmetric. -/
theorem isSymm_reducedMultinomialCov (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    (reducedMultinomialCov p i₀).IsSymm := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [reducedMultinomialCov_def]
  · simp [reducedMultinomialCov_def, Matrix.vecMulVec_apply, hjk, Ne.symm hjk, mul_comm]

/-- `Statistics.reducedMultinomialPrecision p i₀` is symmetric. -/
theorem isSymm_reducedMultinomialPrecision (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    (reducedMultinomialPrecision p i₀).IsSymm := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [reducedMultinomialPrecision_def]
  · simp [reducedMultinomialPrecision_def, Matrix.vecMulVec_apply, hjk, Ne.symm hjk]

private lemma sum_subtype_ne_add_self [Fintype ι] {M : Type*} [AddCommMonoid M]
    (f : ι → M) (i₀ : ι) :
    (∑ j : {i : ι // i ≠ i₀}, f j.1) + f i₀ = ∑ i : ι, f i := by
  have hsub : ∑ j : {i : ι // i ≠ i₀}, f j.1 = ∑ i ∈ Finset.univ.erase i₀, f i := by
    simpa [Finset.mem_erase] using
      (Finset.sum_subtype (Finset.univ.erase i₀) (by simp) f).symm
  rw [hsub, Finset.sum_erase_add _ f (Finset.mem_univ i₀)]

private lemma sum_subtype_ne_weights [Fintype ι] (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    ∑ j : {i : ι // i ≠ i₀}, (p.weights j.1 : ℝ) = 1 - (p.weights i₀ : ℝ) := by
  have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hadd := sum_subtype_ne_add_self (fun i ↦ (p.weights i : ℝ)) i₀
  linarith

/-- Positive definiteness of the reduced multinomial precision matrix
`Statistics.reducedMultinomialPrecision p i₀` whenever `∀ i, 0 < p.weights i`. -/
theorem posDef_reducedMultinomialPrecision [Finite ι] (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, 0 < p.weights i) (i₀ : ι) :
    (reducedMultinomialPrecision p i₀).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_reducedMultinomialPrecision p i₀
  · have hmv (j : {i : ι // i ≠ i₀}) :
        (reducedMultinomialPrecision p i₀).mulVec x j =
          (p.weights j.1 : ℝ)⁻¹ * x j + (p.weights i₀ : ℝ)⁻¹ * ∑ k, x k := by
      rw [Matrix.mulVec, dotProduct]
      simp_rw [reducedMultinomialPrecision_def, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]; simp
      · rw [← Finset.mul_sum]
    have hdot : star x ⬝ᵥ (reducedMultinomialPrecision p i₀).mulVec x =
        (∑ j : {i : ι // i ≠ i₀}, (p.weights j.1 : ℝ)⁻¹ * (x j) ^ 2) +
          (p.weights i₀ : ℝ)⁻¹ * (∑ j : {i : ι // i ≠ i₀}, x j) ^ 2 := by
      simp_rw [star_trivial, dotProduct, hmv, mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · calc
          ∑ j, x j * ((p.weights i₀ : ℝ)⁻¹ * ∑ k, x k)
              = ∑ j, (p.weights i₀ : ℝ)⁻¹ * (x j * ∑ k, x k) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (p.weights i₀ : ℝ)⁻¹ * (∑ j, x j) ^ 2 := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hdot]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    have hq_pos : 0 < (p.weights j₀.1 : ℝ)⁻¹ * (x j₀) ^ 2 :=
      mul_pos (inv_pos.mpr (NNReal.coe_pos.mpr (hp j₀.1))) (sq_pos_of_ne_zero hj₀)
    have hsum_pos : 0 < ∑ j : {i : ι // i ≠ i₀}, (p.weights j.1 : ℝ)⁻¹ * (x j) ^ 2 :=
      lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg
          (p.weights j.1))) (sq_nonneg (x j))) (Finset.mem_univ j₀))
    have hp₀_nonneg : 0 ≤ (p.weights i₀ : ℝ)⁻¹ * (∑ j : {i : ι // i ≠ i₀}, x j) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg (p.weights i₀))) (sq_nonneg _)
    linarith

/-- Right-inverse matrix identity:
`reducedMultinomialCov p i₀ * reducedMultinomialPrecision p i₀ = 1`. -/
theorem reducedMultinomialCov_mul_precision [Fintype ι] (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, 0 < p.weights i) (i₀ : ι) :
    reducedMultinomialCov p i₀ * reducedMultinomialPrecision p i₀ = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [reducedMultinomialCov_def, reducedMultinomialPrecision_def, Matrix.sub_apply,
    Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, mul_one]
  have hpj : (p.weights j.1 : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp j.1).ne'
  have hpk : (p.weights k.1 : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp k.1).ne'
  have hp₀ : (p.weights i₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp i₀).ne'
  have hsum : ∑ l : {i : ι // i ≠ i₀}, (p.weights l.1 : ℝ) = 1 - (p.weights i₀ : ℝ) :=
    sum_subtype_ne_weights p i₀
  have hexp (l : {i : ι // i ≠ i₀}) :
      ((if j = l then (p.weights j.1 : ℝ) else 0) - (p.weights j.1 : ℝ) * (p.weights l.1 : ℝ)) *
          ((if l = k then (p.weights l.1 : ℝ)⁻¹ else 0) + (p.weights i₀ : ℝ)⁻¹) =
        (if j = l then if l = k then (p.weights j.1 : ℝ) * (p.weights l.1 : ℝ)⁻¹ else 0 else 0) +
          (if j = l then (p.weights j.1 : ℝ) * (p.weights i₀ : ℝ)⁻¹ else 0) -
          (if l = k then (p.weights j.1 : ℝ) * (p.weights l.1 : ℝ) * (p.weights l.1 : ℝ)⁻¹
            else 0) -
          (p.weights j.1 : ℝ) * (p.weights i₀ : ℝ)⁻¹ * (p.weights l.1 : ℝ) := by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ l : {i : ι // i ≠ i₀},
      (if j = l then if l = k then (p.weights j.1 : ℝ) * (p.weights l.1 : ℝ)⁻¹ else 0 else 0) =
      if j = k then 1 else 0 := by
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm]) (by simp)]
    by_cases hjk : j = k
    · subst hjk; simp [hpj]
    · simp [hjk]
  have hs2 : ∑ l : {i : ι // i ≠ i₀},
      (if j = l then (p.weights j.1 : ℝ) * (p.weights i₀ : ℝ)⁻¹ else 0) =
      (p.weights j.1 : ℝ) * (p.weights i₀ : ℝ)⁻¹ :=
    (Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm]) (by simp)).trans (by simp)
  have hs3 : ∑ l : {i : ι // i ≠ i₀},
      (if l = k then (p.weights j.1 : ℝ) * (p.weights l.1 : ℝ) * (p.weights l.1 : ℝ)⁻¹ else 0) =
      (p.weights j.1 : ℝ) :=
    (Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)).trans (by simp [hpk])
  have hs4 : ∑ l : {i : ι // i ≠ i₀},
      (p.weights j.1 : ℝ) * (p.weights i₀ : ℝ)⁻¹ * (p.weights l.1 : ℝ) =
      (p.weights j.1 : ℝ) * (p.weights i₀ : ℝ)⁻¹ * (1 - (p.weights i₀ : ℝ)) :=
    (Finset.mul_sum _ _ _).symm.trans (congrArg _ hsum)
  rw [hs1, hs2, hs3, hs4]; field_simp [hp₀]; ring

/-- Left-inverse matrix identity:
`reducedMultinomialPrecision p i₀ * reducedMultinomialCov p i₀ = 1`. -/
theorem reducedMultinomialPrecision_mul_cov [Fintype ι] (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, 0 < p.weights i) (i₀ : ι) :
    reducedMultinomialPrecision p i₀ * reducedMultinomialCov p i₀ = 1 := by
  have hT := congrArg Matrix.transpose (reducedMultinomialCov_mul_precision p hp i₀)
  rwa [Matrix.transpose_mul, (isSymm_reducedMultinomialCov p i₀).eq,
    (isSymm_reducedMultinomialPrecision p i₀).eq, Matrix.transpose_one] at hT

/-- Exact matrix inverse formula
`(reducedMultinomialCov p i₀)⁻¹ = reducedMultinomialPrecision p i₀`. -/
theorem inv_reducedMultinomialCov [Fintype ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    (i₀ : ι) :
    (reducedMultinomialCov p i₀)⁻¹ = reducedMultinomialPrecision p i₀ :=
  Matrix.inv_eq_right_inv (reducedMultinomialCov_mul_precision p hp i₀)

/-- Positive definiteness of the reduced multinomial covariance matrix
`Statistics.reducedMultinomialCov p i₀` whenever `∀ i, 0 < p.weights i`. -/
theorem posDef_reducedMultinomialCov [Finite ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    (i₀ : ι) :
    (reducedMultinomialCov p i₀).PosDef := by
  have := Fintype.ofFinite ι
  have hB_inv : (reducedMultinomialPrecision p i₀)⁻¹ = reducedMultinomialCov p i₀ :=
    Matrix.inv_eq_right_inv (reducedMultinomialPrecision_mul_cov p hp i₀)
  exact hB_inv ▸ (posDef_reducedMultinomialPrecision p hp i₀).inv

/-- **Mahalanobis quadratic-form representation of Pearson's chi-squared statistic**: for any
`n ≠ 0` and cell counts `N : ι → ℕ` summing to `n`, evaluating
`ProbabilityTheory.mahalanobisForm (reducedMultinomialCov p i₀)` on the reduced normalized residual
vector equals `Statistics.pearsonChiSquaredStat n N (fun i ↦ p.weights i)`. -/
theorem mahalanobisForm_reducedMultinomialCov_eq_pearsonChiSquaredStat [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) (i₀ : ι)
    {n : ℕ} {N : ι → ℕ} (hn : n ≠ 0) (hN : ∑ i, N i = n) :
    mahalanobisForm (reducedMultinomialCov p i₀)
        ((EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
          fun j ↦ ((N j.1 : ℝ) - (n : ℝ) * p.weights j.1) / √(n : ℝ)) =
      pearsonChiSquaredStat n N (fun i ↦ p.weights i) := by
  let x : EuclideanSpace ℝ {i : ι // i ≠ i₀} :=
    (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
      fun j ↦ ((N j.1 : ℝ) - (n : ℝ) * p.weights j.1) / √(n : ℝ)
  have hx_apply (j : {i : ι // i ≠ i₀}) :
      x j = ((N j.1 : ℝ) - (n : ℝ) * p.weights j.1) / √(n : ℝ) := rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_x : ∑ j : {i : ι // i ≠ i₀}, x j =
      -(((N i₀ : ℝ) - (n : ℝ) * p.weights i₀) / √(n : ℝ)) := by
    have hN_sub : ∑ j : {i : ι // i ≠ i₀}, (N j.1 : ℝ) = (n : ℝ) - (N i₀ : ℝ) := by
      have h1 := sum_subtype_ne_add_self (fun i ↦ (N i : ℝ)) i₀
      have h2 : ∑ i : ι, (N i : ℝ) = (n : ℝ) := by exact_mod_cast hN
      linarith
    have hp_sub := sum_subtype_ne_weights p i₀
    simp_rw [hx_apply, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hN_sub, hp_sub]
    ring
  have hinner : mahalanobisForm (reducedMultinomialCov p i₀) x =
      (∑ j : {i : ι // i ≠ i₀}, (p.weights j.1 : ℝ)⁻¹ * (x j) ^ 2) +
        (p.weights i₀ : ℝ)⁻¹ * (∑ j : {i : ι // i ≠ i₀}, x j) ^ 2 := by
    rw [mahalanobisForm_def, inv_reducedMultinomialCov p hp i₀, PiLp.inner_apply]
    have hmv (j : {i : ι // i ≠ i₀}) :
        ((reducedMultinomialPrecision p i₀).toEuclideanLin x).ofLp j =
          (p.weights j.1 : ℝ)⁻¹ * x j + (p.weights i₀ : ℝ)⁻¹ * ∑ k, x k := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      simp_rw [reducedMultinomialPrecision_def, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]; simp
      · rw [← Finset.mul_sum]
    simp_rw [RCLike.inner_apply, conj_trivial, hmv, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · calc
        ∑ j, (p.weights i₀ : ℝ)⁻¹ * (∑ k, x k) * x.ofLp j
            = ∑ j, (p.weights i₀ : ℝ)⁻¹ * ((∑ k, x k) * x j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (p.weights i₀ : ℝ)⁻¹ * (∑ j, x j) ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, sq]
  have hterm (i : ι) (y : ℝ) (hy : y = ((N i : ℝ) - (n : ℝ) * p.weights i) / √(n : ℝ)) :
      (p.weights i : ℝ)⁻¹ * y ^ 2 = ((N i : ℝ) - (n : ℝ) * p.weights i) ^ 2 /
        ((n : ℝ) * p.weights i) := by
    rw [hy, div_pow, Real.sq_sqrt hn_pos.le]
    have hpi : (p.weights i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp i).ne'
    field_simp [hn_ne, hpi]
  rw [hinner, Finset.sum_congr rfl fun j _ ↦ hterm j.1 (x j) (hx_apply j), hsum_x, neg_sq,
    hterm i₀ _ rfl, pearsonChiSquaredStat_def]
  exact sum_subtype_ne_add_self
    (fun i ↦ ((N i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) i₀

end ReducedMultinomialCov

/-! ### 3. Pearson's Chi-Squared Asymptotic Limit Theorem -/

section PearsonAsymptotics

private lemma measurable_pearsonChiSquaredStat {ι : Type*} [Fintype ι]
    (n : ℕ) (p : ι → ℝ) :
    Measurable (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k p) := by
  simp_rw [pearsonChiSquaredStat_def]
  exact Finset.measurable_sum _ fun i _ ↦
    (((measurable_from_nat.comp (measurable_pi_apply i)).sub_const _).pow_const 2).div_const _

private lemma tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure_subsingleton
    {ι : Type*} [Fintype ι] [Subsingleton ι] (p : StdSimplex ℝ≥0 ι) :
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (k : ι → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  classical
  have hdeg : (Fintype.card ι : ℝ) - 1 = 0 := by
    have hcard : Fintype.card ι = 1 := le_antisymm
      (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) (Fintype.card_pos_iff.mpr p.nonempty)
    simp [hcard]
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure (by rw [hdeg])
  have hae (n : ℕ) :
      (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i)) =ᵐ[multinomialMeasure n p]
        fun _ ↦ (0 : ℝ) := by
    have hmeas : MeasurableSet {k : ι → ℕ | ∑ i, k i = n} :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton n)
    have hset : (multinomialMeasure n p) {k | ∑ i, k i = n}ᶜ = 0 := by
      rw [measure_compl hmeas (measure_ne_top _ _), multinomialMeasure_sum_eq, measure_univ,
        tsub_self]
    filter_upwards [ae_iff.mpr (by simpa [Set.compl_ofPred] using hset)] with k hk
    exact pearsonChiSquaredStat_eq_zero_of_subsingleton hk
  refine ⟨fun n ↦ (measurable_pearsonChiSquaredStat n _).aemeasurable, aemeasurable_id, ?_⟩
  have hconst : (fun n : ℕ ↦ (⟨(multinomialMeasure n p).map
      (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i)), inferInstance⟩ :
      ProbabilityMeasure ℝ)) = fun _ ↦
        ⟨(chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (id : ℝ → ℝ), inferInstance⟩ := by
    funext n
    have heq : (multinomialMeasure n p).map
        (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i)) =
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (id : ℝ → ℝ) := by
      rw [Measure.map_congr (hae n), Measure.map_const, measure_univ, one_smul, Measure.map_id,
        hdeg, chiSquaredMeasure_zero]
    exact ProbabilityMeasure.toMeasure_injective heq
  rw [hconst]
  exact tendsto_const_nhds

/-- **Pearson's chi-squared theorem (canonical multinomial law)**: for any finite category type `ι`
and strictly positive null probability vector `p : Convexity.StdSimplex ℝ≥0 ι`, the statistic
`pearsonChiSquaredStat n k (fun i ↦ p.weights i)` under `multinomialMeasure n p` converges in
distribution as `n → ∞` to `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)` (including the
degenerate `|ι| = 1` case where the limit is `chiSquaredMeasure 0 = Measure.dirac 0`). -/
theorem tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (k : ι → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  classical
  by_cases hsub : Subsingleton ι
  · exact tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure_subsingleton p
  · let _ : MeasurableSpace ι := ⊤
    have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
    let i₀ : ι := p.nonempty.some
    let μ : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p
    let X : ℕ → (ℕ → ι) → ι := fun k ω ↦ ω k
    let N_cnt (n : ℕ) (ω : ℕ → ι) (i : ι) : ℕ :=
      ((Finset.range n).filter fun k ↦ X k ω = i).card
    have hX_law (k : ℕ) : HasLaw (X k) (categoricalMeasure p) μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure p) k).hasLaw
    have hX_ind : iIndepFun X μ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
    have hN_law (n : ℕ) : HasLaw (N_cnt n) (multinomialMeasure n p) μ := by
      simpa [N_cnt, Finset.card_range] using
        hX_ind.hasLaw_card_filter_multinomialMeasure hX_law (Finset.range n)
    let ind : ι → EuclideanSpace ℝ {i : ι // i ≠ i₀} := fun i ↦
      (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
        fun j : {i : ι // i ≠ i₀} ↦ if i = j.1 then 1 else 0
    let Y : ℕ → (ℕ → ι) → EuclideanSpace ℝ {i : ι // i ≠ i₀} := fun k ω ↦ ind (X k ω)
    have hind_meas : Measurable ind := measurable_from_top
    have hY_ind : iIndepFun Y μ := hX_ind.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
    have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) μ μ :=
      (⟨(hX_law k).aemeasurable, (hX_law 0).aemeasurable,
        (hX_law k).map_eq.trans (hX_law 0).map_eq.symm⟩ : IdentDistrib (X k) (X 0) μ μ).comp
        hind_meas
    have hY_Lp : MemLp (Y 0) 2 μ := by
      refine MemLp.of_bound
        (hind_meas.comp_aemeasurable (hX_law 0).aemeasurable).aestronglyMeasurable
        (√(Fintype.card {i : ι // i ≠ i₀} : ℝ)) (.of_forall fun ω ↦ ?_)
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ j : {i : ι // i ≠ i₀}, ‖Y 0 ω j‖ ^ 2 ≤ ∑ _j : {i : ι // i ≠ i₀}, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            change ‖(if X 0 ω = j.1 then (1 : ℝ) else 0)‖ ^ 2 ≤ 1; split_ifs <;> norm_num
        _ = (Fintype.card {i : ι // i ≠ i₀} : ℝ) := by simp
    have hY_mean : ∫ ω, Y 0 ω ∂μ =
        (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
          fun j : {i : ι // i ≠ i₀} ↦ (p.weights j.1 : ℝ) := by
      change ∫ ω, ind (X 0 ω) ∂μ = _
      rw [← integral_map (hX_law 0).aemeasurable hind_meas.aestronglyMeasurable,
        (hX_law 0).map_eq, integral_categoricalMeasure]
      ext j; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j.1]
      · simp [ind]
      · intro i _ hij; simp [ind, hij]
      · simp
    have hY_coord_mean (a : {i : ι // i ≠ i₀}) : ∫ ω, Y 0 ω a ∂μ = (p.weights a.1 : ℝ) := by
      rw [← eval_integral_piLp (f := Y 0)
        (fun j ↦ (hY_Lp.eval_piLp j).integrable one_le_two) a, hY_mean]
      rfl
    have hY_cov : TauCeti.covMatrix (μ.map (Y 0)) = reducedMultinomialCov p i₀ := by
      refine Matrix.ext fun a b ↦ ?_
      rw [covMatrix_map_apply hY_Lp a b,
        covariance_eq_sub (hY_Lp.eval_piLp a) (hY_Lp.eval_piLp b)]
      have hprod_int :
          ∫ ω, Y 0 ω a * Y 0 ω b ∂μ = if a = b then (p.weights a.1 : ℝ) else 0 := by
        let f : ι → ℝ := fun i ↦
          (if i = a.1 then (1 : ℝ) else 0) * (if i = b.1 then (1 : ℝ) else 0)
        have hint : ∫ ω, f (X 0 ω) ∂μ = ∫ i, f i ∂categoricalMeasure p := by
          rw [← (hX_law 0).map_eq]
          exact (integral_map (hX_law 0).aemeasurable
            (Measurable.aestronglyMeasurable measurable_from_top)).symm
        change ∫ ω, f (X 0 ω) ∂μ = _
        rw [hint, integral_categoricalMeasure]
        dsimp only [f]
        rw [Finset.sum_eq_single a.1]
        · by_cases hab : a = b
          · subst hab; simp
          · have hab1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
            simp [hab, hab1]
        · intro i _ hia; simp [hia]
        · simp
      change ∫ ω, Y 0 ω a * Y 0 ω b ∂μ - (∫ ω, Y 0 ω a ∂μ) * (∫ ω, Y 0 ω b ∂μ) = _
      rw [hprod_int, hY_coord_mean a, hY_coord_mean b, reducedMultinomialCov_def]
      simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    have hS : (reducedMultinomialCov p i₀).PosDef := posDef_reducedMultinomialCov p hp i₀
    let P' : Measure (EuclideanSpace ℝ {i : ι // i ≠ i₀}) :=
      multivariateGaussian 0 (reducedMultinomialCov p i₀)
    have hclt_base := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (P := μ) (P' := P') (Z := id) hY_ind hY_ident hY_Lp (hY_cov ▸ HasLaw.id)
    have hclt :
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ))
          atTop (id : EuclideanSpace ℝ {i : ι // i ≠ i₀} → EuclideanSpace ℝ {i : ι // i ≠ i₀})
          (fun _ ↦ μ) P' := by
      simpa only [hY_cov] using hclt_base
    have hQ_cont : Continuous (mahalanobisForm (reducedMultinomialCov p i₀)) := by
      rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
    have hQ_clt := hclt.continuous_comp hQ_cont
    have hQ_law :
        HasLaw (mahalanobisForm (reducedMultinomialCov p i₀) ∘ id)
          (chiSquaredMeasure (Fintype.card {i : ι // i ≠ i₀})) P' :=
      hasLaw_mahalanobisForm_multivariateGaussian_zero hS HasLaw.id
    have hcard_eq : (Fintype.card {i : ι // i ≠ i₀} : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      have h1 := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
      simp only [Fintype.card_unique] at h1
      rw [h1, Nat.cast_sub (Fintype.card_pos_iff.mpr p.nonempty), Nat.cast_one]
    have hN_sum (n : ℕ) (ω : ℕ → ι) : ∑ i : ι, N_cnt n ω i = n := by
      simpa [N_cnt, Finset.card_range] using
        (Finset.card_eq_sum_card_fiberwise (f := fun k ↦ X k ω)
          (s := Finset.range n) (t := (Finset.univ : Finset ι)) fun _ _ ↦ Finset.mem_univ _).symm
    have hvec_eq (n : ℕ) (ω : ℕ → ι) :
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ) =
          (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
            fun j ↦ ((N_cnt n ω j.1 : ℝ) - (n : ℝ) * p.weights j.1) / √(n : ℝ) := by
      ext j
      rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply, hY_mean]
      have hsum_ind : ∑ k ∈ Finset.range n, Y k ω j = (N_cnt n ω j.1 : ℝ) := by
        change ∑ k ∈ Finset.range n, (if X k ω = j.1 then (1 : ℝ) else 0) = _
        simp [N_cnt, Finset.sum_boole]
      rw [hsum_ind]
      change (√(n : ℝ))⁻¹ * ((N_cnt n ω j.1 : ℝ) - (n : ℝ) * (p.weights j.1 : ℝ)) = _
      rw [← div_eq_inv_mul]; rfl
    have hstat_aem (n : ℕ) :
        AEMeasurable (fun ω ↦ pearsonChiSquaredStat n (N_cnt n ω) (fun i ↦ p.weights i)) μ :=
      (measurable_pearsonChiSquaredStat n _).comp_aemeasurable (hN_law n).aemeasurable
    have hstat_ae : ∀ᶠ (n : ℕ) in atTop,
        (fun ω ↦ mahalanobisForm (reducedMultinomialCov p i₀)
          ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ))) =ᵐ[μ]
          fun ω ↦ pearsonChiSquaredStat n (N_cnt n ω) (fun i ↦ p.weights i) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine .of_forall fun ω ↦ ?_
      dsimp only; rw [hvec_eq n ω]
      exact mahalanobisForm_reducedMultinomialCov_eq_pearsonChiSquaredStat p hp i₀ (by omega)
        (hN_sum n ω)
    have hstat_clt := hQ_clt.congr' hstat_aem hstat_ae (.of_forall fun _ ↦ rfl)
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    have hstat_chi :
        TendstoInDistribution
          (fun n ω ↦ pearsonChiSquaredStat n (N_cnt n ω) (fun i ↦ p.weights i))
          atTop (id : ℝ → ℝ) (fun _ ↦ μ) (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
      refine (tendstoInDistribution_congr_target_law hQ_law.aemeasurable aemeasurable_id ?_).mp
        hstat_clt
      rw [hQ_law.map_eq, Measure.map_id, hcard_eq]
    refine ⟨fun n ↦ (measurable_pearsonChiSquaredStat n _).aemeasurable, aemeasurable_id, ?_⟩
    have hmap_eq (n : ℕ) :
        (multinomialMeasure n p).map
            (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i)) =
          μ.map (fun ω ↦ pearsonChiSquaredStat n (N_cnt n ω) (fun i ↦ p.weights i)) := by
      rw [← (hN_law n).map_eq]
      exact (AEMeasurable.map_map_of_aemeasurable
        (measurable_pearsonChiSquaredStat n _).aemeasurable (hN_law n).aemeasurable)
    simpa only [ProbabilityMeasure.coe_mk, hmap_eq] using hstat_chi.tendsto

/-- **Pearson's chi-squared theorem (general varying-space `HasLaw` form)**: along any filter
`l : Filter J` with sample sizes `r : J → ℕ` tending to `atTop`, if each count vector
`N j : Ω j → (ι → ℕ)` has law `multinomialMeasure (r j) p` under `P j` (where
`∀ i, 0 < p.weights i`) and `W : Ω' → ℝ` has law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`
under `P'`, then `pearsonChiSquaredStat (r j) (N j ω) (fun i ↦ p.weights i)` converges in
distribution along `l` to `W`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat
    {ι J Ω' : Type*} {Ω : J → Type*} [Fintype ι]
    [∀ j, MeasurableSpace (Ω j)] {P : (j : J) → Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {N : (j : J) → Ω j → (ι → ℕ)} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    (hr : Tendsto r l atTop)
    (hN : ∀ j, HasLaw (N j) (multinomialMeasure (r j) p) (P j))
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun j ω ↦ pearsonChiSquaredStat (r j) (N j ω) (fun i ↦ p.weights i))
      l W P P' := by
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
  have hcomp :=
    (tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp).comp_tendsto hr
  have hmap_eq (j : J) :
      (P j).map (fun ω ↦ pearsonChiSquaredStat (r j) (N j ω) (fun i ↦ p.weights i)) =
        (multinomialMeasure (r j) p).map
          (fun k : ι → ℕ ↦ pearsonChiSquaredStat (r j) k (fun i ↦ p.weights i)) := by
    rw [← (hN j).map_eq]
    exact (AEMeasurable.map_map_of_aemeasurable
      (measurable_pearsonChiSquaredStat (r j) _).aemeasurable (hN j).aemeasurable).symm
  have hlim_eq : P'.map W = (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (id : ℝ → ℝ) := by
    rw [Measure.map_id, hW.map_eq]
  refine ⟨fun j ↦ (measurable_pearsonChiSquaredStat (r j) _).comp_aemeasurable
      (hN j).aemeasurable, hW.aemeasurable, ?_⟩
  have heq_seq : (fun j ↦ (⟨(P j).map fun ω ↦ pearsonChiSquaredStat (r j) (N j ω)
      (fun i ↦ p.weights i), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun j ↦ ⟨(multinomialMeasure (r j) p).map
        (fun k : ι → ℕ ↦ pearsonChiSquaredStat (r j) k (fun i ↦ p.weights i)), inferInstance⟩ :=
    funext fun j ↦ ProbabilityMeasure.toMeasure_injective (hmap_eq j)
  have heq_lim : (⟨P'.map W, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (id : ℝ → ℝ), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hlim_eq
  rw [heq_seq, heq_lim]; exact hcomp.tendsto

/-- **Pearson's chi-squared theorem (i.i.d. categorical sequence form)**: for an i.i.d. sequence
`X : ℕ → Ω → ι` with common law `TauCeti.Probability.categoricalMeasure p` (`∀ i, 0 < p.weights i`)
and any sample-size schedule `r : J → ℕ` tending to `atTop` along `l : Filter J`, Pearson's
statistic evaluated on the prefix cell counts `i ↦ #{k < r j : X k ω = i}` converges in
distribution along `l` to any `W` with law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_iid
    {ι J Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {X : ℕ → Ω → ι} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    (hr : Tendsto r l atTop) (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P)
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun j ω ↦ pearsonChiSquaredStat (r j)
        (fun i ↦ ((Finset.range (r j)).filter fun k ↦ X k ω = i).card)
        (fun i ↦ p.weights i))
      l W (fun _ ↦ P) P' := by
  have hN (j : J) :
      HasLaw (fun ω i ↦ ((Finset.range (r j)).filter fun k ↦ X k ω = i).card)
        (multinomialMeasure (r j) p) P := by
    simpa only [Finset.card_range] using
      hind.hasLaw_card_filter_multinomialMeasure hX (Finset.range (r j))
  exact tendstoInDistribution_pearsonChiSquaredStat hp hr hN hW

end PearsonAsymptotics

/-! ### 4. Non-Vacuity Witness on `Fin 3` -/

section Witness

/-- Active non-vacuity witness on the nontrivial 3-category space `Fin 3` with non-uniform null
probabilities `(1/2, 1/4, 1/4)`, total sample size `n = 8`, and realized counts `N = (3, 3, 2)`:
demonstrates `pearsonChiSquaredStat = 3 / 4 > 0`, the exact `χ²`-divergence identity
`8 * (chiSqDiv μ_hat (categoricalMeasure p)).toReal = 3 / 4`, positive definiteness and exact
inverse of `reducedMultinomialCov p 0`, the Mahalanobis quadratic-form match, and asymptotic
convergence of Pearson's statistic under `multinomialMeasure n p` to `chiSquaredMeasure 2`. -/
theorem exists_pearsonChiSquaredStat_witness :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    Nontrivial (Fin 3) ∧
      ∃ (p : StdSimplex ℝ≥0 (Fin 3)) (N : Fin 3 → ℕ),
        (∀ i, 0 < p.weights i) ∧
        ∑ i, N i = 8 ∧
        pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) = 3 / 4 ∧
        0 < pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) ∧
        (8 : ℝ) *
            (InformationTheory.chiSqDiv (empiricalCategoricalMeasure 8 N)
              (categoricalMeasure p)).toReal =
          pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) ∧
        (reducedMultinomialCov p 0).PosDef ∧
        (reducedMultinomialCov p 0)⁻¹ = reducedMultinomialPrecision p 0 ∧
        mahalanobisForm (reducedMultinomialCov p 0)
            ((EuclideanSpace.equiv {i : Fin 3 // i ≠ 0} ℝ).symm
              fun j ↦ ((N j.1 : ℝ) - 8 * p.weights j.1) / √8) =
          pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) ∧
        let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
          isProbabilityMeasure_multinomialMeasure n p
        TendstoInDistribution
          (fun (n : ℕ) (k : Fin 3 → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
          atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p) (chiSquaredMeasure 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  let p : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 4, 1 / 4]
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num }
  let N : Fin 3 → ℕ := ![3, 3, 2]
  have hp : ∀ i, 0 < p.weights i := fun i ↦ by fin_cases i <;> simp [p]
  have hN : ∑ i, N i = 8 := by decide
  have hstat : pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) = 3 / 4 := by
    rw [pearsonChiSquaredStat_def, Fin.sum_univ_three]; simp [p, N]; norm_num
  have hclt' :
      let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
        isProbabilityMeasure_multinomialMeasure n p
      TendstoInDistribution
        (fun (n : ℕ) (k : Fin 3 → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
        atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p) (chiSquaredMeasure 2) := by
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card (Fin 3) : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    refine (tendstoInDistribution_congr_target_law aemeasurable_id aemeasurable_id ?_).mp
      (tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp)
    rw [Measure.map_id, Measure.map_id]; congr 1; norm_num
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  refine ⟨inferInstance, p, N, hp, hN, hstat, by linarith,
    mul_toReal_chiSqDiv_empiricalCategoricalMeasure 8 N p (by omega) hp,
    posDef_reducedMultinomialCov p hp 0, inv_reducedMultinomialCov p hp 0, ?_, hclt'⟩
  simpa using mahalanobisForm_reducedMultinomialCov_eq_pearsonChiSquaredStat p hp 0 (by omega) hN

end Witness

end Statistics

end
