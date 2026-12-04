/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Statistics.Bayesian.GibbsPosterior

/-!
# Random Series Priors, Regular Histogram Bases, and Restricted Log-Likelihood Posteriors

Finite random series expansions $x \mapsto \sum_{i=1}^j \theta_i B_{j,i}(x)$, link-transformed
series $x \mapsto \varphi\bigl(\sum_{i=1}^j \theta_i B_{j,i}(x)\bigr)$, their finite-dimensional
linear spans, multiscale regularity predicates (nested scale spans, $L^2$-to-$\ell^2$ Riesz growth
bounds, and sup-to-$L^2$ growth bounds in the sense of Ghosal and van der Vaart), complete
verification of all three regularity predicates for the regular histogram basis on $[0, A]$, and a
restricted log-likelihood posterior wrapper built on `ProbabilityTheory.gibbsPosterior`, together
with an extended-real log-likelihood posterior assigning zero weight where $L(\theta) = -\infty$.

## Main definitions

* `ProbabilityTheory.seriesEval`, `ProbabilityTheory.linkedSeriesEval`,
  `ProbabilityTheory.seriesSpan`: finite series evaluations, link-transformed series, and their
  finite-dimensional linear span.
* `ProbabilityTheory.HasNestedScaleSpan`, `ProbabilityTheory.HasRieszGrowthBound`,
  `ProbabilityTheory.HasSupL2GrowthBound`: multiscale regularity predicates for series bases.
* `ProbabilityTheory.regularHistogramBin`, `ProbabilityTheory.regularHistogramBasis`: regular
  histogram partition of $[0, A]$ and indicator basis functions.
* `ProbabilityTheory.logLikPosterior`: restricted log-likelihood posterior built on
  `ProbabilityTheory.gibbsPosterior`.
* `ProbabilityTheory.erealExpWeight`, `ProbabilityTheory.elogLikPosterior`: extended-real
  exponential weight (`⊥ ↦ 0`, `(r : ℝ) ↦ ENNReal.ofReal (Real.exp r)`, `⊤ ↦ ⊤`) and restricted
  extended-real log-likelihood posterior.

## Main results

* `ProbabilityTheory.seriesEval_zero`, `ProbabilityTheory.seriesEval_add`,
  `ProbabilityTheory.seriesEval_sub`, `ProbabilityTheory.seriesEval_smul`,
  `ProbabilityTheory.seriesEval_neg`, `ProbabilityTheory.abs_linkedSeriesEval_sub_le`,
  `ProbabilityTheory.mem_seriesSpan_iff_exists_seriesEval`: linearity, Lipschitz stability, and
  span characterization for finite and linked series.
* `ProbabilityTheory.HasNestedScaleSpan.le_pow`,
  `ProbabilityTheory.HasSupL2GrowthBound.exists_abs_linkedSeriesEval_sub_le`: iterated scale
  inclusions and sup-norm Lipschitz bounds.
* `ProbabilityTheory.regularHistogramBin_disjoint`,
  `ProbabilityTheory.existsUnique_mem_regularHistogramBin`,
  `ProbabilityTheory.sum_regularHistogramBasis_eq_one`,
  `ProbabilityTheory.integral_sq_seriesEval_regularHistogramBasis`,
  `ProbabilityTheory.hasRieszGrowthBound_regularHistogramBasis`,
  `ProbabilityTheory.hasSupL2GrowthBound_regularHistogramBasis`,
  `ProbabilityTheory.hasNestedScaleSpan_regularHistogramBasis_of_two_le`: partition properties,
  exact $L^2([0, A])$ isometry, and full multiscale regularity of regular histogram bases.
* `ProbabilityTheory.isProbabilityMeasure_logLikPosterior`,
  `ProbabilityTheory.logLikPosterior_add_const`, `ProbabilityTheory.logLikPosterior_sub_const`,
  `ProbabilityTheory.logLikPosterior_apply_eq_ofReal_div`,
  `ProbabilityTheory.logLikPosterior_real_apply`: probability normalization, shift invariance, and
  Bayes-rule ratio formulas for `ProbabilityTheory.logLikPosterior`.
* `ProbabilityTheory.elogLikPosterior_eq_logLikPosterior_coe`,
  `ProbabilityTheory.elogLikPosterior_apply_eq_zero_of_ae_eq_bot`,
  `ProbabilityTheory.elogLikPosterior_apply_eq_zero_of_eq_bot`,
  `ProbabilityTheory.elogLikPosterior_add_const`, `ProbabilityTheory.elogLikPosterior_sub_const`,
  `ProbabilityTheory.isProbabilityMeasure_elogLikPosterior`: compatibility with real
  log-likelihoods, zero mass on $-\infty$ regions, shift invariance, and normalization.

## References

* S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*,
  Cambridge University Press, 2017, `doi:10.1017/9781139029834`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`, ISBN `978-0-521-78450-4`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill Book Company, 1987,
  ISBN `0-07-100276-6`.

## Tags

random series prior, histogram basis, Riesz bound, multiscale sieve, Gibbs posterior,
log-likelihood posterior
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Finite series evaluations and linked series -/

section SeriesEval

variable {X : Type*}

/-- Finite series evaluation $\sum_{i \in \mathrm{Fin}\, j} \theta_i B_{j,i}(x)$ associated with
a multiscale family of basis functions `B`, truncation level `j`, and coefficient vector `θ`. -/
@[expose] def seriesEval (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) (x : X) : ℝ :=
  ∑ i : Fin j, θ i * B j i x

/-- Unfolding equation for `ProbabilityTheory.seriesEval`. -/
theorem seriesEval_def (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) :
    seriesEval B j θ = fun x ↦ ∑ i : Fin j, θ i * B j i x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.seriesEval`. -/
@[simp, grind =]
theorem seriesEval_apply (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) (x : X) :
    seriesEval B j θ x = ∑ i : Fin j, θ i * B j i x := rfl

/-- Evaluating `ProbabilityTheory.seriesEval` at the zero coefficient vector gives `0`. -/
theorem seriesEval_zero (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (x : X) :
    seriesEval B j 0 x = 0 := by simp [seriesEval_apply]

/-- Additivity of `ProbabilityTheory.seriesEval` in the coefficient vector. -/
theorem seriesEval_add (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ₁ θ₂ : Fin j → ℝ) (x : X) :
    seriesEval B j (θ₁ + θ₂) x = seriesEval B j θ₁ x + seriesEval B j θ₂ x := by
  simp [seriesEval_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `ProbabilityTheory.seriesEval` in the coefficient vector. -/
theorem seriesEval_sub (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ₁ θ₂ : Fin j → ℝ) (x : X) :
    seriesEval B j (θ₁ - θ₂) x = seriesEval B j θ₁ x - seriesEval B j θ₂ x := by
  simp [seriesEval_apply, sub_mul, Finset.sum_sub_distrib]

/-- Homogeneity of `ProbabilityTheory.seriesEval` under scalar multiplication of coefficients. -/
theorem seriesEval_smul (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (c : ℝ) (θ : Fin j → ℝ) (x : X) :
    seriesEval B j (c • θ) x = c * seriesEval B j θ x := by
  simp [seriesEval_apply, Finset.mul_sum, mul_assoc]

/-- Negation of `ProbabilityTheory.seriesEval` in the coefficient vector. -/
theorem seriesEval_neg (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) (x : X) :
    seriesEval B j (-θ) x = -seriesEval B j θ x := by
  simp [seriesEval_apply, Finset.sum_neg_distrib]

/-- Continuity of `ProbabilityTheory.seriesEval` when each basis function is continuous. -/
@[fun_prop]
theorem continuous_seriesEval [TopologicalSpace X] {B : (j : ℕ) → Fin j → X → ℝ} {j : ℕ}
    (hB : ∀ i : Fin j, Continuous (B j i)) (θ : Fin j → ℝ) :
    Continuous (seriesEval B j θ) := by
  rw [seriesEval_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hB i)

/-- Measurability of `ProbabilityTheory.seriesEval` when each basis function is measurable. -/
@[fun_prop]
theorem measurable_seriesEval [MeasurableSpace X] {B : (j : ℕ) → Fin j → X → ℝ} {j : ℕ}
    (hB : ∀ i : Fin j, Measurable (B j i)) (θ : Fin j → ℝ) :
    Measurable (seriesEval B j θ) := by
  rw [seriesEval_def]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hB i)

/-- Link-transformed series evaluation $\varphi\bigl(\sum_{i \in \mathrm{Fin}\, j} \theta_i
B_{j,i}(x)\bigr)$. -/
@[expose] def linkedSeriesEval (φ : ℝ → ℝ) (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ)
    (x : X) : ℝ :=
  φ (seriesEval B j θ x)

/-- Unfolding equation for `ProbabilityTheory.linkedSeriesEval`. -/
theorem linkedSeriesEval_def (φ : ℝ → ℝ) (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) :
    linkedSeriesEval φ B j θ = fun x ↦ φ (seriesEval B j θ x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linkedSeriesEval`. -/
@[simp, grind =]
theorem linkedSeriesEval_apply (φ : ℝ → ℝ) (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ)
    (θ : Fin j → ℝ) (x : X) :
    linkedSeriesEval φ B j θ x = φ (seriesEval B j θ x) := rfl

/-- With the identity link function, `ProbabilityTheory.linkedSeriesEval` reduces to
`ProbabilityTheory.seriesEval`. -/
theorem linkedSeriesEval_id (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) (x : X) :
    linkedSeriesEval id B j θ x = seriesEval B j θ x := rfl

/-- Pointwise Lipschitz stability of `ProbabilityTheory.linkedSeriesEval` in the coefficients. -/
theorem abs_linkedSeriesEval_sub_le {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ₁ θ₂ : Fin j → ℝ) (x : X) :
    |linkedSeriesEval φ B j θ₁ x - linkedSeriesEval φ B j θ₂ x| ≤
      (L : ℝ) * |seriesEval B j (θ₁ - θ₂) x| := by
  rw [linkedSeriesEval_apply, linkedSeriesEval_apply, seriesEval_sub]
  simpa only [Real.dist_eq] using hφ.dist_le_mul (seriesEval B j θ₁ x) (seriesEval B j θ₂ x)

/-- Continuity of `ProbabilityTheory.linkedSeriesEval` under continuous link and basis functions. -/
@[fun_prop]
theorem continuous_linkedSeriesEval [TopologicalSpace X] {φ : ℝ → ℝ} {B : (j : ℕ) → Fin j → X → ℝ}
    {j : ℕ} (hφ : Continuous φ) (hB : ∀ i : Fin j, Continuous (B j i)) (θ : Fin j → ℝ) :
    Continuous (linkedSeriesEval φ B j θ) := by
  rw [linkedSeriesEval_def]; exact hφ.comp (continuous_seriesEval hB θ)

/-- Measurability of `ProbabilityTheory.linkedSeriesEval` under measurable link and basis
functions. -/
@[fun_prop]
theorem measurable_linkedSeriesEval [MeasurableSpace X] {φ : ℝ → ℝ} {B : (j : ℕ) → Fin j → X → ℝ}
    {j : ℕ} (hφ : Measurable φ) (hB : ∀ i : Fin j, Measurable (B j i)) (θ : Fin j → ℝ) :
    Measurable (linkedSeriesEval φ B j θ) := by
  rw [linkedSeriesEval_def]; exact hφ.comp (measurable_seriesEval hB θ)

end SeriesEval

/-! ### Series spans and multiscale regularity predicates -/

section SeriesSpanAndRegularity

variable {X : Type*}

/-- The finite-dimensional linear span
$\mathrm{span}_{\mathbb{R}}\{B_{j,i} : i \in \mathrm{Fin}\, j\}$ in `X → ℝ` generated by the
level-`j` basis functions. -/
@[expose] def seriesSpan (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range (B j))

/-- Unfolding equation for `ProbabilityTheory.seriesSpan`. -/
theorem seriesSpan_def (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) :
    seriesSpan B j = Submodule.span ℝ (Set.range (B j)) := rfl

/-- Each level-`j` basis function lies in `ProbabilityTheory.seriesSpan B j`. -/
theorem basis_mem_seriesSpan (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (i : Fin j) :
    B j i ∈ seriesSpan B j :=
  Submodule.subset_span (Set.mem_range_self i)

/-- Every finite series `seriesEval B j θ` belongs to `seriesSpan B j`. -/
theorem seriesEval_mem_seriesSpan (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (θ : Fin j → ℝ) :
    seriesEval B j θ ∈ seriesSpan B j := by
  have hEq : seriesEval B j θ = ∑ i : Fin j, θ i • B j i := by
    ext x; simp [seriesEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hEq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (θ i) (basis_mem_seriesSpan B j i)

/-- A function lies in `seriesSpan B j` if and only if it is `seriesEval B j θ` for some
coefficient vector `θ : Fin j → ℝ`. -/
theorem mem_seriesSpan_iff_exists_seriesEval (B : (j : ℕ) → Fin j → X → ℝ) (j : ℕ) (f : X → ℝ) :
    f ∈ seriesSpan B j ↔ ∃ θ : Fin j → ℝ, f = seriesEval B j θ := by
  constructor
  · intro hf
    rw [seriesSpan_def, Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨θ, rfl⟩
    refine ⟨θ, ?_⟩
    ext x; simp [seriesEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨θ, rfl⟩; exact seriesEval_mem_seriesSpan B j θ

/-- Multiscale nestedness predicate: `2 ≤ R` and the span at every positive level `j` is
contained in the refined span at level `R * j`. -/
@[expose] def HasNestedScaleSpan (B : (j : ℕ) → Fin j → X → ℝ) (R : ℕ) : Prop :=
  2 ≤ R ∧ ∀ j ≥ 1, seriesSpan B j ≤ seriesSpan B (R * j)

/-- Unfolding equation for `ProbabilityTheory.HasNestedScaleSpan`. -/
theorem hasNestedScaleSpan_def (B : (j : ℕ) → Fin j → X → ℝ) (R : ℕ) :
    HasNestedScaleSpan B R = (2 ≤ R ∧ ∀ j ≥ 1, seriesSpan B j ≤ seriesSpan B (R * j)) := rfl

/-- Characterization of `ProbabilityTheory.HasNestedScaleSpan`. -/
theorem hasNestedScaleSpan_iff (B : (j : ℕ) → Fin j → X → ℝ) (R : ℕ) :
    HasNestedScaleSpan B R ↔ 2 ≤ R ∧ ∀ j ≥ 1, seriesSpan B j ≤ seriesSpan B (R * j) :=
  Iff.rfl

/-- Iterated multiscale inclusion: if `HasNestedScaleSpan B R`, then `seriesSpan B j` is contained
in `seriesSpan B (R ^ k * j)` for every `k : ℕ` and `j ≥ 1`. -/
theorem HasNestedScaleSpan.le_pow {B : (j : ℕ) → Fin j → X → ℝ} {R : ℕ}
    (hB : HasNestedScaleSpan B R) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    seriesSpan B j ≤ seriesSpan B (R ^ k * j) := by
  rw [hasNestedScaleSpan_iff] at hB
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hB.2 (R ^ k * j) (Nat.mul_le_mul (Nat.one_le_pow k R (by omega)) hj)
    rw [show R * (R ^ k * j) = R ^ (k + 1) * j by ring] at hstep
    exact ih.trans hstep

/-- Two-sided Riesz growth equivalence on `[0, A]` with scale weight `γ`: there exist constants
`0 < c₁` and `0 < c₂` such that for all `j ≥ 1` and `θ : Fin j → ℝ`, the Euclidean coefficient
norm `√(∑ i, θ i ^ 2)` is comparable to `γ j * ‖seriesEval B j θ‖_{L²([0, A])}`. -/
@[expose] def HasRieszGrowthBound (A : ℝ) (B : (j : ℕ) → Fin j → ℝ → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ j ≥ 1, ∀ θ : Fin j → ℝ,
    c₁ * γ j * Real.sqrt (∫ x in Set.Icc 0 A, seriesEval B j θ x ^ 2) ≤
      Real.sqrt (∑ i : Fin j, θ i ^ 2) ∧
    Real.sqrt (∑ i : Fin j, θ i ^ 2) ≤
      c₂ * γ j * Real.sqrt (∫ x in Set.Icc 0 A, seriesEval B j θ x ^ 2)

/-- Unfolding equation for `ProbabilityTheory.HasRieszGrowthBound`. -/
theorem hasRieszGrowthBound_def (A : ℝ) (B : (j : ℕ) → Fin j → ℝ → ℝ) (γ : ℕ → ℝ) :
    HasRieszGrowthBound A B γ =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ j ≥ 1, ∀ θ : Fin j → ℝ,
        c₁ * γ j * Real.sqrt (∫ x in Set.Icc 0 A, seriesEval B j θ x ^ 2) ≤
          Real.sqrt (∑ i : Fin j, θ i ^ 2) ∧
        Real.sqrt (∑ i : Fin j, θ i ^ 2) ≤
          c₂ * γ j * Real.sqrt (∫ x in Set.Icc 0 A, seriesEval B j θ x ^ 2)) := rfl

/-- Characterization of `ProbabilityTheory.HasRieszGrowthBound`. -/
theorem hasRieszGrowthBound_iff (A : ℝ) (B : (j : ℕ) → Fin j → ℝ → ℝ) (γ : ℕ → ℝ) :
    HasRieszGrowthBound A B γ ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ j ≥ 1, ∀ θ : Fin j → ℝ,
        c₁ * γ j * Real.sqrt (∫ x in Set.Icc 0 A, seriesEval B j θ x ^ 2) ≤
          Real.sqrt (∑ i : Fin j, θ i ^ 2) ∧
        Real.sqrt (∑ i : Fin j, θ i ^ 2) ≤
          c₂ * γ j * Real.sqrt (∫ x in Set.Icc 0 A, seriesEval B j θ x ^ 2) :=
  Iff.rfl

/-- Sup-norm to $L^2$-norm growth bound on `[0, A]` (intended for `0 < A`, vacuous for `A < 0`):
there exists `0 < C` such that for all `j ≥ 1`, `θ : Fin j → ℝ`, and `x ∈ [0, A]`,
`|seriesEval B j θ x| ≤ C * √j * ‖seriesEval B j θ‖_{L²([0, A])}`. -/
@[expose] def HasSupL2GrowthBound (A : ℝ) (B : (j : ℕ) → Fin j → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j ≥ 1, ∀ θ : Fin j → ℝ, ∀ x ∈ Set.Icc 0 A,
    |seriesEval B j θ x| ≤
      C * Real.sqrt (j : ℝ) * Real.sqrt (∫ t in Set.Icc 0 A, seriesEval B j θ t ^ 2)

/-- Unfolding equation for `ProbabilityTheory.HasSupL2GrowthBound`. -/
theorem hasSupL2GrowthBound_def (A : ℝ) (B : (j : ℕ) → Fin j → ℝ → ℝ) :
    HasSupL2GrowthBound A B =
      (∃ C : ℝ, 0 < C ∧ ∀ j ≥ 1, ∀ θ : Fin j → ℝ, ∀ x ∈ Set.Icc 0 A,
        |seriesEval B j θ x| ≤
          C * Real.sqrt (j : ℝ) *
            Real.sqrt (∫ t in Set.Icc 0 A, seriesEval B j θ t ^ 2)) := rfl

/-- Characterization of `ProbabilityTheory.HasSupL2GrowthBound`. -/
theorem hasSupL2GrowthBound_iff (A : ℝ) (B : (j : ℕ) → Fin j → ℝ → ℝ) :
    HasSupL2GrowthBound A B ↔
      ∃ C : ℝ, 0 < C ∧ ∀ j ≥ 1, ∀ θ : Fin j → ℝ, ∀ x ∈ Set.Icc 0 A,
        |seriesEval B j θ x| ≤
          C * Real.sqrt (j : ℝ) *
            Real.sqrt (∫ t in Set.Icc 0 A, seriesEval B j θ t ^ 2) :=
  Iff.rfl

/-- Combining a sup-to-$L^2$ growth bound with an `L`-Lipschitz link function `φ` yields a
pointwise sup-norm bound on `linkedSeriesEval` differences. -/
theorem HasSupL2GrowthBound.exists_abs_linkedSeriesEval_sub_le {A : ℝ}
    {B : (j : ℕ) → Fin j → ℝ → ℝ} (hB : HasSupL2GrowthBound A B) {φ : ℝ → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≥ 1, ∀ θ₁ θ₂ : Fin j → ℝ, ∀ x ∈ Set.Icc 0 A,
      |linkedSeriesEval φ B j θ₁ x - linkedSeriesEval φ B j θ₂ x| ≤
        (L : ℝ) * C * Real.sqrt (j : ℝ) *
          Real.sqrt (∫ t in Set.Icc 0 A, seriesEval B j (θ₁ - θ₂) t ^ 2) := by
  rcases hB with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun j hj θ₁ θ₂ x hx ↦ ?_⟩
  calc |linkedSeriesEval φ B j θ₁ x - linkedSeriesEval φ B j θ₂ x|
      ≤ (L : ℝ) * |seriesEval B j (θ₁ - θ₂) x| := abs_linkedSeriesEval_sub_le hφ B j θ₁ θ₂ x
    _ ≤ (L : ℝ) * (C * Real.sqrt (j : ℝ) *
          Real.sqrt (∫ t in Set.Icc 0 A, seriesEval B j (θ₁ - θ₂) t ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbound j hj (θ₁ - θ₂) x hx) L.coe_nonneg
    _ = (L : ℝ) * C * Real.sqrt (j : ℝ) *
          Real.sqrt (∫ t in Set.Icc 0 A, seriesEval B j (θ₁ - θ₂) t ^ 2) := by ring

end SeriesSpanAndRegularity

/-! ### Regular histogram partition and basis on `[0, A]` -/

section RegularHistogram

/-- The `i`-th bin of the regular `j`-bin partition of `[0, A]`: half-open
`[A * i / j, A * (i + 1) / j)` for `i + 1 < j`, and closed `[A * i / j, A]` on the final bin. -/
@[expose] noncomputable def regularHistogramBin (A : ℝ) (j : ℕ) (i : Fin j) : Set ℝ :=
  if (i : ℕ) + 1 < j then Set.Ico (A * (i : ℝ) / j) (A * ((i : ℝ) + 1) / j)
  else Set.Icc (A * (i : ℝ) / j) A

/-- Unfolding equation for `ProbabilityTheory.regularHistogramBin`. -/
theorem regularHistogramBin_def (A : ℝ) (j : ℕ) (i : Fin j) :
    regularHistogramBin A j i =
      if (i : ℕ) + 1 < j then Set.Ico (A * (i : ℝ) / j) (A * ((i : ℝ) + 1) / j)
      else Set.Icc (A * (i : ℝ) / j) A := rfl

/-- Membership characterization for `ProbabilityTheory.regularHistogramBin`. -/
@[simp]
theorem mem_regularHistogramBin_iff (A : ℝ) (j : ℕ) (i : Fin j) (x : ℝ) :
    x ∈ regularHistogramBin A j i ↔
      if (i : ℕ) + 1 < j then A * (i : ℝ) / j ≤ x ∧ x < A * ((i : ℝ) + 1) / j
      else A * (i : ℝ) / j ≤ x ∧ x ≤ A := by
  rw [regularHistogramBin_def]; split_ifs <;> rfl

/-- Indicator basis function of the `i`-th regular histogram bin on `[0, A]`. -/
@[expose] noncomputable def regularHistogramBasis (A : ℝ) (j : ℕ) (i : Fin j) (x : ℝ) : ℝ :=
  (regularHistogramBin A j i).indicator (fun _ ↦ (1 : ℝ)) x

/-- Unfolding equation for `ProbabilityTheory.regularHistogramBasis`. -/
theorem regularHistogramBasis_def (A : ℝ) (j : ℕ) (i : Fin j) :
    regularHistogramBasis A j i =
      (regularHistogramBin A j i).indicator (fun _ ↦ (1 : ℝ)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.regularHistogramBasis`. -/
@[simp, grind =]
theorem regularHistogramBasis_apply (A : ℝ) (j : ℕ) (i : Fin j) (x : ℝ) :
    regularHistogramBasis A j i x =
      (regularHistogramBin A j i).indicator (fun _ ↦ (1 : ℝ)) x := rfl

/-- Every regular histogram bin is Borel measurable. -/
@[measurability]
theorem measurableSet_regularHistogramBin (A : ℝ) (j : ℕ) (i : Fin j) :
    MeasurableSet (regularHistogramBin A j i) := by
  rw [regularHistogramBin_def]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

/-- Every regular histogram basis function is Borel measurable. -/
@[fun_prop]
theorem measurable_regularHistogramBasis (A : ℝ) (j : ℕ) (i : Fin j) :
    Measurable (regularHistogramBasis A j i) := by
  rw [regularHistogramBasis_def]
  exact measurable_const.indicator (measurableSet_regularHistogramBin A j i)

private lemma regularHistogramBin_disjoint_of_lt {A : ℝ} (hA : 0 < A) {j : ℕ} {i₁ i₂ : Fin j}
    (hlt : (i₁ : ℕ) < (i₂ : ℕ)) :
    Disjoint (regularHistogramBin A j i₁) (regularHistogramBin A j i₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have h1 : (i₁ : ℕ) + 1 < j := lt_of_le_of_lt hlt i₂.isLt
  have h1' : ((i₁ : ℕ) : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Fin.pos i₁)
  simp only [mem_regularHistogramBin_iff, h1, ↓reduceIte] at hx₁
  rw [mem_regularHistogramBin_iff] at hx₂
  have hx₂_lo : A * (i₂ : ℝ) / j ≤ x := by split_ifs at hx₂ <;> exact hx₂.1
  have hmid : A * ((i₁ : ℝ) + 1) / j ≤ A * (i₂ : ℝ) / j :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hA.le) hjpos.le
  linarith [hx₁.2]

/-- Distinct regular histogram bins on `[0, A]` (`0 < A`) are disjoint. -/
theorem regularHistogramBin_disjoint {A : ℝ} (hA : 0 < A) {j : ℕ} {i₁ i₂ : Fin j}
    (hne : i₁ ≠ i₂) :
    Disjoint (regularHistogramBin A j i₁) (regularHistogramBin A j i₂) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact regularHistogramBin_disjoint_of_lt hA hlt
  · exact (regularHistogramBin_disjoint_of_lt hA hgt).symm

/-- Every regular histogram bin lies inside `[0, A]` when `0 < A`. -/
theorem regularHistogramBin_subset_Icc {A : ℝ} (hA : 0 < A) (j : ℕ) (i : Fin j) :
    regularHistogramBin A j i ⊆ Set.Icc 0 A := by
  intro x hx
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hi_lo : (0 : ℝ) ≤ A * (i : ℝ) / j := by positivity
  rw [mem_regularHistogramBin_iff] at hx
  split_ifs at hx with hlt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hhi : A * ((i : ℝ) + 1) / j ≤ A := by
      calc A * ((i : ℝ) + 1) / j ≤ A * (j : ℝ) / j :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hA.le) hjpos.le
        _ = A := mul_div_cancel_right₀ A hjpos.ne'
    exact ⟨hi_lo.trans hx.1, hx.2.le.trans hhi⟩
  · exact ⟨hi_lo.trans hx.1, hx.2⟩

/-- Every point `x ∈ [0, A]` belongs to a unique regular histogram bin for `0 < A` and `0 < j`. -/
theorem existsUnique_mem_regularHistogramBin {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : 0 < j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 A) :
    ∃! i : Fin j, x ∈ regularHistogramBin A j i := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  -- Step 1: Exhibit at least one bin containing `x` (treating `x = A` separately).
  have hex : ∃ i : Fin j, x ∈ regularHistogramBin A j i := by
    by_cases hxA : x = A
    · refine ⟨⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩, ?_⟩
      simp only [mem_regularHistogramBin_iff, show ¬ (j - 1 + 1 < j) by omega, ↓reduceIte, hxA]
      have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
      refine ⟨?_, le_rfl⟩
      calc A * ((j - 1 : ℕ) : ℝ) / j ≤ A * (j : ℝ) / j :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hA.le) hjpos.le
        _ = A := mul_div_cancel_right₀ A hjpos.ne'
    · set y : ℝ := x * (j : ℝ) / A
      have hy_lt : y < (j : ℝ) := by
        rw [div_lt_iff₀ hA, mul_comm (j : ℝ) A]
        exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hx.2 hxA) hjpos
      set k : ℕ := Nat.floor y
      have hk_le : (k : ℝ) ≤ y := Nat.floor_le (div_nonneg (mul_nonneg hx.1 hjpos.le) hA.le)
      have hAy : A * y = x * (j : ℝ) := by dsimp only [y]; field_simp [hA.ne']
      have hlo : A * (k : ℝ) / j ≤ x := by
        rw [div_le_iff₀ hjpos]; linarith [mul_le_mul_of_nonneg_left hk_le hA.le]
      have hhi : x < A * ((k : ℝ) + 1) / j := by
        rw [lt_div_iff₀ hjpos]; linarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) hA]
      refine ⟨⟨k, by exact_mod_cast lt_of_le_of_lt hk_le hy_lt⟩, ?_⟩
      rw [mem_regularHistogramBin_iff]; split_ifs <;> [exact ⟨hlo, hhi⟩; exact ⟨hlo, hx.2⟩]
  -- Step 2: Conclude uniqueness from pairwise disjointness of distinct bins.
  rcases hex with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne; exact Set.disjoint_left.mp (regularHistogramBin_disjoint hA hne) hi hi₀

/-- The regular histogram basis forms a partition of unity on `[0, A]` for `0 < A` and `0 < j`. -/
theorem sum_regularHistogramBasis_eq_one {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : 0 < j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 A) :
    ∑ i : Fin j, regularHistogramBasis A j i x = 1 := by
  rcases existsUnique_mem_regularHistogramBin hA hj hx with ⟨i₀, hi₀, huniq⟩
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · simp [regularHistogramBasis_apply, hi₀]
  · intro i _ hne
    simp [regularHistogramBasis_apply,
      show x ∉ regularHistogramBin A j i from fun hi ↦ hne (huniq i hi)]

/-- Pointwise orthogonality of distinct regular histogram basis functions on `[0, A]`. -/
theorem regularHistogramBasis_mul_eq_zero_of_ne {A : ℝ} (hA : 0 < A) {j : ℕ} {i₁ i₂ : Fin j}
    (hne : i₁ ≠ i₂) (x : ℝ) :
    regularHistogramBasis A j i₁ x * regularHistogramBasis A j i₂ x = 0 := by
  by_cases hx₁ : x ∈ regularHistogramBin A j i₁
  · simp [regularHistogramBasis_apply,
      Set.disjoint_left.mp (regularHistogramBin_disjoint hA hne) hx₁]
  · simp [regularHistogramBasis_apply, hx₁]

/-- On the `i₀`-th regular histogram bin, a regular histogram series evaluates to `θ i₀`. -/
theorem seriesEval_regularHistogramBasis_of_mem {A : ℝ} (hA : 0 < A) {j : ℕ} {i₀ : Fin j}
    (θ : Fin j → ℝ) {x : ℝ} (hx : x ∈ regularHistogramBin A j i₀) :
    seriesEval (regularHistogramBasis A) j θ x = θ i₀ := by
  rw [seriesEval_apply, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · simp [regularHistogramBasis_apply, hx]
  · intro i _ hne
    simp [regularHistogramBasis_apply,
      Set.disjoint_right.mp (regularHistogramBin_disjoint hA hne) hx]

/-- Pointwise decomposition of the squared regular histogram series as a sum of weighted bin
indicators. -/
theorem seriesEval_regularHistogramBasis_sq {A : ℝ} (hA : 0 < A) (j : ℕ) (θ : Fin j → ℝ)
    (x : ℝ) :
    seriesEval (regularHistogramBasis A) j θ x ^ 2 =
      ∑ i : Fin j, (regularHistogramBin A j i).indicator (fun _ ↦ θ i ^ 2) x := by
  rw [seriesEval_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · by_cases hx : x ∈ regularHistogramBin A j i <;> simp [regularHistogramBasis_apply, hx, sq]
  · intro k _ hne
    have hzero := regularHistogramBasis_mul_eq_zero_of_ne hA hne.symm x
    calc (θ i * regularHistogramBasis A j i x) * (θ k * regularHistogramBasis A j k x)
        = (θ i * θ k) * (regularHistogramBasis A j i x * regularHistogramBasis A j k x) := by ring
      _ = 0 := by rw [hzero, mul_zero]

/-- Every regular histogram bin has Lebesgue measure `ENNReal.ofReal (A / j)`. -/
theorem volume_regularHistogramBin (A : ℝ) {j : ℕ} (i : Fin j) :
    volume (regularHistogramBin A j i) = ENNReal.ofReal (A / j) := by
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [regularHistogramBin_def]
  split_ifs with hlt
  · rw [Real.volume_Ico]; congr 1; field_simp [hjne]; ring
  · have heqr : (i : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 = j)
    rw [Real.volume_Icc]; congr 1; field_simp [hjne]; rw [← heqr]; ring

/-- Exact $L^2([0, A])$ isometry for regular histogram series: for `0 < A`, `0 < j`, and any
coefficient vector `θ : Fin j → ℝ`,
`∫ x in [0, A], (seriesEval (regularHistogramBasis A) j θ x) ^ 2 = (A / j) * ∑ i, θ i ^ 2`. -/
theorem integral_sq_seriesEval_regularHistogramBasis {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : 0 < j)
    (θ : Fin j → ℝ) :
    ∫ x in Set.Icc 0 A, seriesEval (regularHistogramBasis A) j θ x ^ 2 =
      (A / j) * ∑ i : Fin j, θ i ^ 2 := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hfun : (fun x ↦ seriesEval (regularHistogramBasis A) j θ x ^ 2) =
      fun x ↦ ∑ i : Fin j, (regularHistogramBin A j i).indicator (fun _ ↦ θ i ^ 2) x :=
    funext (seriesEval_regularHistogramBasis_sq hA j θ)
  rw [hfun, MeasureTheory.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (measurableSet_regularHistogramBin A j i),
      Measure.restrict_restrict (measurableSet_regularHistogramBin A j i),
      Set.inter_eq_left.mpr (regularHistogramBin_subset_Icc hA j i),
      setIntegral_const, smul_eq_mul, Measure.real_def, volume_regularHistogramBin A i,
      ENNReal.toReal_ofReal (div_nonneg hA.le hjpos.le)]
  · intro i _
    have hvol : volume (regularHistogramBin A j i) ≠ ⊤ := by
      rw [volume_regularHistogramBin A i]; exact ENNReal.ofReal_ne_top
    have hint : IntegrableOn (fun _ : ℝ ↦ θ i ^ 2) (regularHistogramBin A j i)
        (volume.restrict (Set.Icc 0 A)) := by
      rw [IntegrableOn, Measure.restrict_restrict (measurableSet_regularHistogramBin A j i),
        Set.inter_eq_left.mpr (regularHistogramBin_subset_Icc hA j i)]
      exact integrableOn_const hvol
    exact (integrable_indicator_iff (measurableSet_regularHistogramBin A j i)).mpr hint

private lemma l2_scale_eq_l2_norm_regularHistogramBasis {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : 0 < j)
    (θ : Fin j → ℝ) :
    (Real.sqrt A)⁻¹ * Real.sqrt (j : ℝ) *
        Real.sqrt (∫ x in Set.Icc 0 A, seriesEval (regularHistogramBasis A) j θ x ^ 2) =
      Real.sqrt (∑ i : Fin j, θ i ^ 2) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [integral_sq_seriesEval_regularHistogramBasis hA hj θ,
    Real.sqrt_mul (div_nonneg hA.le hjpos.le), Real.sqrt_div hA.le]
  have hAsq : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hjsq : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
  field_simp [hAsq, hjsq]

/-- The regular histogram basis on `[0, A]` (`0 < A`) satisfies the Riesz growth bound with
scale weight `j ↦ √j`. -/
theorem hasRieszGrowthBound_regularHistogramBasis {A : ℝ} (hA : 0 < A) :
    HasRieszGrowthBound A (regularHistogramBasis A) (fun j ↦ Real.sqrt (j : ℝ)) := by
  rw [hasRieszGrowthBound_iff]
  refine ⟨(Real.sqrt A)⁻¹, (Real.sqrt A)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hA),
    inv_pos.mpr (Real.sqrt_pos.mpr hA), fun j hj θ ↦ ?_⟩
  have heq := l2_scale_eq_l2_norm_regularHistogramBasis hA (by omega) θ
  exact ⟨heq.le, heq.ge⟩

/-- The regular histogram basis on `[0, A]` (`0 < A`) satisfies the sup-to-$L^2$ growth bound. -/
theorem hasSupL2GrowthBound_regularHistogramBasis {A : ℝ} (hA : 0 < A) :
    HasSupL2GrowthBound A (regularHistogramBasis A) := by
  rw [hasSupL2GrowthBound_iff]
  refine ⟨(Real.sqrt A)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hA), fun j hj θ x hx ↦ ?_⟩
  have hjpos : 0 < j := by omega
  rcases existsUnique_mem_regularHistogramBin hA hjpos hx with ⟨i₀, hi₀, _⟩
  rw [seriesEval_regularHistogramBasis_of_mem hA θ hi₀]
  have habs_le : |θ i₀| ≤ Real.sqrt (∑ i : Fin j, θ i ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i)) (Finset.mem_univ i₀))
  exact habs_le.trans (l2_scale_eq_l2_norm_regularHistogramBasis hA hjpos θ).ge

private lemma mem_regularHistogramBin_of_mem_refined {A : ℝ} (hA : 0 < A) {R j : ℕ}
    (hR : 1 ≤ R) (i : Fin j) (r : Fin R) {x : ℝ}
    (hx : x ∈ regularHistogramBin A (R * j)
      ⟨R * (i : ℕ) + (r : ℕ), by nlinarith [i.isLt, r.isLt]⟩) :
    x ∈ regularHistogramBin A j i := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRjpos : (0 : ℝ) < ((R * j : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega : 0 < R) (Fin.pos i))
  have hsub := regularHistogramBin_subset_Icc hA (R * j)
    ⟨R * (i : ℕ) + (r : ℕ), by nlinarith [i.isLt, r.isLt]⟩ hx
  rw [mem_regularHistogramBin_iff] at hx
  have hx_lo : A * ((R * (i : ℕ) + (r : ℕ) : ℕ) : ℝ) / ((R * j : ℕ) : ℝ) ≤ x := by
    split_ifs at hx <;> exact hx.1
  have hlo : A * (i : ℝ) / (j : ℝ) ≤ x := by
    have hcast : A * (i : ℝ) / (j : ℝ) =
        A * ((R * (i : ℕ) : ℕ) : ℝ) / ((R * j : ℕ) : ℝ) := by
      push_cast; field_simp [hRpos.ne', hjpos.ne']
    have hle : ((R * (i : ℕ) : ℕ) : ℝ) ≤ ((R * (i : ℕ) + (r : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    exact (hcast ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hA.le) hRjpos.le).trans
      hx_lo
  rw [mem_regularHistogramBin_iff]
  split_ifs with hlt
  · refine ⟨hlo, ?_⟩
    have hlt' : R * (i : ℕ) + (r : ℕ) + 1 < R * j := by nlinarith [r.isLt]
    simp only [hlt', ↓reduceIte] at hx
    have hcast : A * ((i : ℝ) + 1) / (j : ℝ) =
        A * ((R * ((i : ℕ) + 1) : ℕ) : ℝ) / ((R * j : ℕ) : ℝ) := by
      push_cast; field_simp [hRpos.ne', hjpos.ne']
    have hle : (((R * (i : ℕ) + (r : ℕ) : ℕ) : ℝ) + 1) ≤
        ((R * ((i : ℕ) + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith [r.isLt] : R * (i : ℕ) + (r : ℕ) + 1 ≤ R * ((i : ℕ) + 1))
    exact lt_of_lt_of_le hx.2
      (hcast ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hA.le) hRjpos.le)
  · exact ⟨hlo, hsub.2⟩

private lemma regularHistogramBasis_eq_sum_refined {A : ℝ} (hA : 0 < A) {R j : ℕ}
    (hR : 1 ≤ R) (i : Fin j) :
    regularHistogramBasis A j i =
      ∑ r : Fin R, regularHistogramBasis A (R * j)
        ⟨R * (i : ℕ) + (r : ℕ), by nlinarith [i.isLt, r.isLt]⟩ := by
  ext x
  rw [Finset.sum_apply, regularHistogramBasis_apply]
  by_cases hx : x ∈ regularHistogramBin A j i
  · -- Step 1: When `x` lies in bin `i`, locate its unique refined sub-bin `R * i + r₀`.
    rcases existsUnique_mem_regularHistogramBin hA
      (Nat.mul_pos (by omega : 0 < R) (Fin.pos i))
      (regularHistogramBin_subset_Icc hA j i hx) with ⟨k, hk, _⟩
    let i' : Fin j := ⟨(k : ℕ) / R, Nat.div_lt_of_lt_mul k.isLt⟩
    let r₀ : Fin R := ⟨(k : ℕ) % R, Nat.mod_lt _ (by omega)⟩
    have hk_eq : k = ⟨R * (i' : ℕ) + (r₀ : ℕ), by nlinarith [i'.isLt, r₀.isLt]⟩ := by
      ext; exact (Nat.div_add_mod (k : ℕ) R).symm
    have hxi' := mem_regularHistogramBin_of_mem_refined hA hR i' r₀ (hk_eq ▸ hk)
    have hii' : i' = i := by
      by_contra hne
      exact Set.disjoint_left.mp (regularHistogramBin_disjoint hA hne) hxi' hx
    have hxr₀ : x ∈ regularHistogramBin A (R * j)
        ⟨R * (i : ℕ) + (r₀ : ℕ), by nlinarith [i.isLt, r₀.isLt]⟩ := by
      have hk_subst :
          (⟨R * (i : ℕ) + (r₀ : ℕ), by nlinarith [i.isLt, r₀.isLt]⟩ : Fin (R * j)) = k := by
        rw [hk_eq, hii']
      exact hk_subst ▸ hk
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)]
    · simp [regularHistogramBasis_apply, hxr₀]
    · intro r _ hne
      have hne_fin : (⟨R * (i : ℕ) + (r : ℕ), by nlinarith [i.isLt, r.isLt]⟩ : Fin (R * j)) ≠
          ⟨R * (i : ℕ) + (r₀ : ℕ), by nlinarith [i.isLt, r₀.isLt]⟩ := by
        intro heq; apply hne; ext
        have hval : R * (i : ℕ) + (r : ℕ) = R * (i : ℕ) + (r₀ : ℕ) := congrArg Fin.val heq
        omega
      simp [regularHistogramBasis_apply,
        Set.disjoint_right.mp (regularHistogramBin_disjoint hA hne_fin) hxr₀]
  · -- Step 2: Outside bin `i`, every refined sub-bin indicator vanishes at `x`.
    rw [Set.indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [regularHistogramBasis_apply, show x ∉ regularHistogramBin A (R * j)
      ⟨R * (i : ℕ) + (r : ℕ), by nlinarith [i.isLt, r.isLt]⟩ from
      fun hxr ↦ hx (mem_regularHistogramBin_of_mem_refined hA hR i r hxr)]

/-- For every refinement factor `2 ≤ R`, the regular histogram basis on `[0, A]` (`0 < A`)
satisfies `HasNestedScaleSpan (regularHistogramBasis A) R`. -/
theorem hasNestedScaleSpan_regularHistogramBasis_of_two_le {A : ℝ} (hA : 0 < A) {R : ℕ}
    (hR : 2 ≤ R) :
    HasNestedScaleSpan (regularHistogramBasis A) R := by
  rw [hasNestedScaleSpan_iff]
  refine ⟨hR, fun j _ ↦ ?_⟩
  rw [seriesSpan_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [regularHistogramBasis_eq_sum_refined (R := R) hA (by omega) i]
  exact Submodule.sum_mem _ fun r _ ↦
    basis_mem_seriesSpan (regularHistogramBasis A) (R * j)
      ⟨R * (i : ℕ) + (r : ℕ), by nlinarith [i.isLt, r.isLt]⟩

/-- The regular histogram basis on `[0, A]` (`0 < A`) satisfies the dyadic nested scale-span
property `HasNestedScaleSpan (regularHistogramBasis A) 2`. -/
theorem hasNestedScaleSpan_regularHistogramBasis {A : ℝ} (hA : 0 < A) :
    HasNestedScaleSpan (regularHistogramBasis A) 2 :=
  hasNestedScaleSpan_regularHistogramBasis_of_two_le hA le_rfl

end RegularHistogram

/-! ### Restricted log-likelihood posteriors -/

section LogLikPosterior

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Restricted log-likelihood posterior on a parameter subset `F ⊆ Θ` with prior `π` and
log-likelihood functional `L : Θ → ℝ`, defined via `ProbabilityTheory.gibbsPosterior` with
potential `-L` relative to the restricted prior `π.restrict F`. -/
@[expose] noncomputable def logLikPosterior (π : Measure Θ) (F : Set Θ) (L : Θ → ℝ) :
    Measure Θ :=
  gibbsPosterior (π.restrict F) (fun θ ↦ -L θ)

/-- Unfolding equation for `ProbabilityTheory.logLikPosterior`. -/
theorem logLikPosterior_def (π : Measure Θ) (F : Set Θ) (L : Θ → ℝ) :
    logLikPosterior π F L = gibbsPosterior (π.restrict F) (fun θ ↦ -L θ) := rfl

/-- Evaluation of `ProbabilityTheory.logLikPosterior` on a measurable set `s`. -/
theorem logLikPosterior_apply (π : Measure Θ) (F : Set Θ) (L : Θ → ℝ) {s : Set Θ}
    (hs : MeasurableSet s) :
    logLikPosterior π F L s =
      ∫⁻ θ in s, ENNReal.ofReal ((∫ η in F, Real.exp (L η) ∂π)⁻¹ * Real.exp (L θ))
        ∂(π.restrict F) := by
  rw [logLikPosterior_def, gibbsPosterior_apply _ _ hs]
  congr 1; ext θ
  rw [gibbsDensity_apply, gibbsPartition_eq_integral]
  simp only [neg_neg]

/-- On `Set.univ`, `ProbabilityTheory.logLikPosterior` reduces to `gibbsPosterior π (-L)`. -/
theorem logLikPosterior_univ (π : Measure Θ) (L : Θ → ℝ) :
    logLikPosterior π Set.univ L = gibbsPosterior π (fun θ ↦ -L θ) := by
  rw [logLikPosterior_def, Measure.restrict_univ]

private lemma neZero_restrict_of_ne_zero {π : Measure Θ} {F : Set Θ} (hF : π F ≠ 0) :
    NeZero (π.restrict F) := ⟨by
  intro h
  have h1 : (π.restrict F) Set.univ = 0 := by simp [h]
  rw [Measure.restrict_apply_univ] at h1
  exact hF h1⟩

private lemma integral_exp_pos_of_integrableOn {π : Measure Θ} {F : Set Θ} {L : Θ → ℝ}
    (hF : π F ≠ 0) (hL : IntegrableOn (fun θ ↦ Real.exp (L θ)) F π) :
    0 < ∫ η in F, Real.exp (L η) ∂π := by
  let _inst : NeZero (π.restrict F) := neZero_restrict_of_ne_zero hF
  have hgp := gibbsPartition_pos (ψ₀ := π.restrict F) (Φ := fun θ ↦ -L θ)
    (by simpa [neg_neg] using hL.integrable)
  rw [gibbsPartition_eq_integral] at hgp
  simpa [neg_neg] using hgp

/-- If `F` has nonzero prior mass and `exp ∘ L` is integrable on `F` with respect to `π`, then
`ProbabilityTheory.logLikPosterior π F L` is a probability measure. -/
theorem isProbabilityMeasure_logLikPosterior {π : Measure Θ} {F : Set Θ} {L : Θ → ℝ}
    (hF : π F ≠ 0) (hL : IntegrableOn (fun θ ↦ Real.exp (L θ)) F π) :
    IsProbabilityMeasure (logLikPosterior π F L) := by
  let _inst : NeZero (π.restrict F) := neZero_restrict_of_ne_zero hF
  rw [logLikPosterior_def]
  exact isProbabilityMeasure_gibbsPosterior (by simpa [neg_neg] using hL.integrable)

/-- Shifting the log-likelihood by an additive constant leaves
`ProbabilityTheory.logLikPosterior` invariant. -/
theorem logLikPosterior_add_const (π : Measure Θ) (F : Set Θ) (L : Θ → ℝ) (c : ℝ) :
    logLikPosterior π F (fun θ ↦ L θ + c) = logLikPosterior π F L := by
  rw [logLikPosterior_def, logLikPosterior_def, gibbsPosterior_def, gibbsPosterior_def]
  have h : (fun θ ↦ -(L θ + c)) = fun θ ↦ (-L θ) + (-c) := by ext θ; ring
  rw [h, weightedGibbsPosterior_add_const]

/-- Subtracting a reference log-likelihood constant (such as `L(θ₀)`) leaves
`ProbabilityTheory.logLikPosterior` invariant. -/
theorem logLikPosterior_sub_const (π : Measure Θ) (F : Set Θ) (L : Θ → ℝ) (c : ℝ) :
    logLikPosterior π F (fun θ ↦ L θ - c) = logLikPosterior π F L := by
  simpa only [sub_eq_add_neg] using logLikPosterior_add_const π F L (-c)

/-- Bayes-rule ratio representation of `ProbabilityTheory.logLikPosterior` on a measurable set `s`
as `ENNReal.ofReal ((∫ θ in s ∩ F, exp (L θ) ∂π) / (∫ η in F, exp (L η) ∂π))`. -/
theorem logLikPosterior_apply_eq_ofReal_div {π : Measure Θ} {F : Set Θ} {L : Θ → ℝ}
    (hF : π F ≠ 0) (hL : IntegrableOn (fun θ ↦ Real.exp (L θ)) F π)
    {s : Set Θ} (hs : MeasurableSet s) :
    logLikPosterior π F L s =
      ENNReal.ofReal ((∫ θ in s ∩ F, Real.exp (L θ) ∂π) / (∫ η in F, Real.exp (L η) ∂π)) := by
  have hZpos : 0 < ∫ η in F, Real.exp (L η) ∂π := integral_exp_pos_of_integrableOn hF hL
  set Z : ℝ := ∫ η in F, Real.exp (L η) ∂π
  have hint_s : Integrable (fun θ ↦ Z⁻¹ * Real.exp (L θ)) ((π.restrict F).restrict s) := by
    rw [Measure.restrict_restrict hs]
    exact (hL.mono_set Set.inter_subset_right).integrable.const_mul Z⁻¹
  have hnn_s : 0 ≤ᵐ[(π.restrict F).restrict s] fun θ ↦ Z⁻¹ * Real.exp (L θ) :=
    Filter.Eventually.of_forall fun θ ↦
      mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_nonneg _)
  rw [logLikPosterior_apply π F L hs, ← ofReal_integral_eq_lintegral_ofReal hint_s hnn_s,
    Measure.restrict_restrict hs, integral_const_mul, div_eq_inv_mul]

/-- Real-valued Bayes-rule ratio formula for `ProbabilityTheory.logLikPosterior` on a measurable
set `s`. -/
theorem logLikPosterior_real_apply {π : Measure Θ} {F : Set Θ} {L : Θ → ℝ}
    (hF : π F ≠ 0) (hL : IntegrableOn (fun θ ↦ Real.exp (L θ)) F π)
    {s : Set Θ} (hs : MeasurableSet s) :
    (logLikPosterior π F L).real s =
      (∫ θ in s ∩ F, Real.exp (L θ) ∂π) / (∫ η in F, Real.exp (L η) ∂π) := by
  rw [Measure.real_def, logLikPosterior_apply_eq_ofReal_div hF hL hs, ENNReal.toReal_ofReal]
  exact div_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (integral_nonneg fun _ ↦ Real.exp_nonneg _)

/-- Extended-real exponential likelihood weight mapping `⊥ ↦ 0`, `(r : ℝ) ↦ ENNReal.ofReal (exp r)`,
and `⊤ ↦ ⊤`. -/
@[expose] noncomputable def erealExpWeight (x : EReal) : ℝ≥0∞ :=
  EReal.rec 0 (fun r : ℝ ↦ ENNReal.ofReal (Real.exp r)) ⊤ x

/-- Unfolding equation for `ProbabilityTheory.erealExpWeight`. -/
theorem erealExpWeight_def :
    erealExpWeight = EReal.rec 0 (fun r : ℝ ↦ ENNReal.ofReal (Real.exp r)) ⊤ := rfl

/-- Value of `ProbabilityTheory.erealExpWeight` at `⊥` (`-∞`). -/
@[simp]
theorem erealExpWeight_bot : erealExpWeight ⊥ = 0 := rfl

/-- Value of `ProbabilityTheory.erealExpWeight` on a finite real log-likelihood `(r : EReal)`. -/
@[simp]
theorem erealExpWeight_coe (r : ℝ) : erealExpWeight (r : EReal) = ENNReal.ofReal (Real.exp r) :=
  rfl

/-- Value of `ProbabilityTheory.erealExpWeight` at `⊤` (`+∞`). -/
@[simp]
theorem erealExpWeight_top : erealExpWeight ⊤ = ⊤ := rfl

/-- Measurability of `ProbabilityTheory.erealExpWeight`. -/
@[fun_prop]
theorem measurable_erealExpWeight : Measurable erealExpWeight :=
  EReal.measurable_of_measurable_real (ENNReal.measurable_ofReal.comp Real.measurable_exp)

/-- Measurability of `erealExpWeight ∘ f` for any measurable `EReal`-valued function `f`. -/
@[fun_prop]
theorem Measurable.erealExpWeight {α : Type*} [MeasurableSpace α] {f : α → EReal}
    (hf : Measurable f) :
    Measurable (fun a ↦ erealExpWeight (f a)) :=
  measurable_erealExpWeight.comp hf

/-- `erealExpWeight x = 0` if and only if `x = ⊥`. -/
theorem erealExpWeight_eq_zero_iff (x : EReal) : erealExpWeight x = 0 ↔ x = ⊥ := by
  induction x using EReal.rec with
  | bot => simp
  | coe r =>
    simp [ENNReal.ofReal_eq_zero, not_le.mpr (Real.exp_pos r), EReal.coe_ne_bot]
  | top => simp

/-- Shifting an extended-real log-likelihood by a finite real constant `c` scales
`ProbabilityTheory.erealExpWeight` by `ENNReal.ofReal (Real.exp c)`. -/
theorem erealExpWeight_add_coe (x : EReal) (c : ℝ) :
    erealExpWeight (x + (c : EReal)) = ENNReal.ofReal (Real.exp c) * erealExpWeight x := by
  induction x using EReal.rec with
  | bot => simp [EReal.bot_add]
  | coe r =>
    rw [← EReal.coe_add, erealExpWeight_coe, erealExpWeight_coe, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg r), mul_comm]
  | top =>
    have hne : ENNReal.ofReal (Real.exp c) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne'
    rw [EReal.top_add_coe, erealExpWeight_top, ENNReal.mul_top hne]

/-- Subtracting a finite real constant `c` from an extended-real log-likelihood scales
`ProbabilityTheory.erealExpWeight` by `ENNReal.ofReal (Real.exp (-c))`. -/
theorem erealExpWeight_sub_coe (x : EReal) (c : ℝ) :
    erealExpWeight (x - (c : EReal)) = ENNReal.ofReal (Real.exp (-c)) * erealExpWeight x := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, erealExpWeight_add_coe]

/-- Restricted extended-real log-likelihood posterior on a parameter subset `F ⊆ Θ` with prior
`π` and `EReal`-valued log-likelihood `L : Θ → EReal`, assigning weight `0` where `L θ = ⊥`. -/
@[expose] noncomputable def elogLikPosterior (π : Measure Θ) (F : Set Θ) (L : Θ → EReal) :
    Measure Θ :=
  ((∫⁻ η in F, erealExpWeight (L η) ∂π)⁻¹) •
    (π.restrict F).withDensity (fun θ ↦ erealExpWeight (L θ))

/-- Unfolding equation for `ProbabilityTheory.elogLikPosterior`. -/
theorem elogLikPosterior_def (π : Measure Θ) (F : Set Θ) (L : Θ → EReal) :
    elogLikPosterior π F L =
      ((∫⁻ η in F, erealExpWeight (L η) ∂π)⁻¹) •
        (π.restrict F).withDensity (fun θ ↦ erealExpWeight (L θ)) := rfl

/-- Evaluation of `ProbabilityTheory.elogLikPosterior` on a measurable set `s`. -/
theorem elogLikPosterior_apply (π : Measure Θ) (F : Set Θ) (L : Θ → EReal) {s : Set Θ}
    (hs : MeasurableSet s) :
    elogLikPosterior π F L s =
      (∫⁻ η in F, erealExpWeight (L η) ∂π)⁻¹ *
        ∫⁻ θ in s, erealExpWeight (L θ) ∂(π.restrict F) := by
  rw [elogLikPosterior_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]

/-- On `Set.univ`, `ProbabilityTheory.elogLikPosterior` reduces to the unrestricted extended-real
log-likelihood posterior. -/
theorem elogLikPosterior_univ (π : Measure Θ) (L : Θ → EReal) :
    elogLikPosterior π Set.univ L =
      ((∫⁻ η, erealExpWeight (L η) ∂π)⁻¹) •
        π.withDensity (fun θ ↦ erealExpWeight (L θ)) := by
  rw [elogLikPosterior_def, Measure.restrict_univ]

/-- Compatibility with `ProbabilityTheory.logLikPosterior`: for a real-valued log-likelihood
`L : Θ → ℝ` with `π F ≠ 0` and `exp ∘ L` integrable on `F`, coercing `L` to `EReal` recovers
`logLikPosterior π F L`. -/
theorem elogLikPosterior_eq_logLikPosterior_coe {π : Measure Θ} {F : Set Θ} {L : Θ → ℝ}
    (hF : π F ≠ 0) (hL : IntegrableOn (fun θ ↦ Real.exp (L θ)) F π) :
    elogLikPosterior π F (fun θ ↦ (L θ : EReal)) = logLikPosterior π F L := by
  -- Step 1: Identify the `EReal` partition integral with `ENNReal.ofReal Z` for `Z > 0`.
  have hZpos : 0 < ∫ η in F, Real.exp (L η) ∂π := integral_exp_pos_of_integrableOn hF hL
  set Z : ℝ := ∫ η in F, Real.exp (L η) ∂π
  have hZ_lint : ∫⁻ η in F, erealExpWeight (L η : EReal) ∂π = ENNReal.ofReal Z := by
    simp only [erealExpWeight_coe]
    exact (ofReal_integral_eq_lintegral_ofReal hL.integrable
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm
  -- Step 2: Match set evaluations via `logLikPosterior_apply_eq_ofReal_div`.
  ext s hs
  rw [elogLikPosterior_apply π F _ hs, logLikPosterior_apply_eq_ofReal_div hF hL hs, hZ_lint,
    ← ENNReal.ofReal_inv_of_pos hZpos]
  have hint_s : Integrable (fun θ ↦ Real.exp (L θ)) ((π.restrict F).restrict s) := by
    rw [Measure.restrict_restrict hs]
    exact (hL.mono_set Set.inter_subset_right).integrable
  have hI_lint : ∫⁻ θ in s, erealExpWeight (L θ : EReal) ∂(π.restrict F) =
      ENNReal.ofReal (∫ θ in s ∩ F, Real.exp (L θ) ∂π) := by
    simp only [erealExpWeight_coe]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), Measure.restrict_restrict hs]
  rw [hI_lint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), ← div_eq_inv_mul]

/-- If `L θ = ⊥` almost everywhere on `s` with respect to `π.restrict F`, then
`ProbabilityTheory.elogLikPosterior π F L s = 0`. -/
theorem elogLikPosterior_apply_eq_zero_of_ae_eq_bot {π : Measure Θ} {F : Set Θ}
    {L : Θ → EReal} {s : Set Θ} (hs : MeasurableSet s)
    (hbot : ∀ᵐ θ ∂((π.restrict F).restrict s), L θ = ⊥) :
    elogLikPosterior π F L s = 0 := by
  rw [elogLikPosterior_apply π F L hs]
  have hzero : ∫⁻ θ in s, erealExpWeight (L θ) ∂(π.restrict F) = 0 := by
    have hae : (fun θ ↦ erealExpWeight (L θ)) =ᵐ[(π.restrict F).restrict s] fun _ ↦ 0 :=
      hbot.mono fun θ hθ ↦ by simp [hθ]
    rw [lintegral_congr_ae hae, lintegral_zero]
  rw [hzero, mul_zero]

/-- If `F` is measurable and `L θ = ⊥` for every `θ ∈ s ∩ F`, then
`ProbabilityTheory.elogLikPosterior π F L s = 0`. -/
theorem elogLikPosterior_apply_eq_zero_of_eq_bot {π : Measure Θ} {F : Set Θ}
    {L : Θ → EReal} {s : Set Θ} (hs : MeasurableSet s) (hF : MeasurableSet F)
    (hbot : ∀ θ ∈ s ∩ F, L θ = ⊥) :
    elogLikPosterior π F L s = 0 := by
  refine elogLikPosterior_apply_eq_zero_of_ae_eq_bot hs ?_
  rw [Measure.restrict_restrict hs]
  exact (ae_restrict_mem (hs.inter hF)).mono fun θ hθ ↦ hbot θ hθ

/-- Shifting an extended-real log-likelihood by a finite real constant `c` leaves
`ProbabilityTheory.elogLikPosterior` invariant. -/
theorem elogLikPosterior_add_const (π : Measure Θ) (F : Set Θ) (L : Θ → EReal) (c : ℝ) :
    elogLikPosterior π F (fun θ ↦ L θ + (c : EReal)) = elogLikPosterior π F L := by
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp c)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  ext s hs
  rw [elogLikPosterior_apply π F _ hs, elogLikPosterior_apply π F L hs]
  have hZ : ∫⁻ η in F, erealExpWeight (L η + (c : EReal)) ∂π =
      a * ∫⁻ η in F, erealExpWeight (L η) ∂π := by
    simp_rw [erealExpWeight_add_coe]
    exact lintegral_const_mul' a _ hatop
  have hI : ∫⁻ θ in s, erealExpWeight (L θ + (c : EReal)) ∂(π.restrict F) =
      a * ∫⁻ θ in s, erealExpWeight (L θ) ∂(π.restrict F) := by
    simp_rw [erealExpWeight_add_coe]
    exact lintegral_const_mul' a _ hatop
  rw [hZ, hI, ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop), mul_comm a⁻¹ _, mul_assoc,
    ← mul_assoc a⁻¹ a, ENNReal.inv_mul_cancel ha0 hatop, one_mul]

/-- Subtracting a finite real constant `c` from an extended-real log-likelihood leaves
`ProbabilityTheory.elogLikPosterior` invariant. -/
theorem elogLikPosterior_sub_const (π : Measure Θ) (F : Set Θ) (L : Θ → EReal) (c : ℝ) :
    elogLikPosterior π F (fun θ ↦ L θ - (c : EReal)) = elogLikPosterior π F L := by
  have h : (fun θ ↦ L θ - (c : EReal)) = fun θ ↦ L θ + ((-c : ℝ) : EReal) := by
    ext θ; rw [sub_eq_add_neg, EReal.coe_neg]
  rw [h, elogLikPosterior_add_const]

/-- Whenever the extended-real partition integral `∫⁻ η in F, erealExpWeight (L η) ∂π` is nonzero
and finite, `ProbabilityTheory.elogLikPosterior π F L` is a probability measure. -/
theorem isProbabilityMeasure_elogLikPosterior {π : Measure Θ} {F : Set Θ} {L : Θ → EReal}
    (hZ0 : ∫⁻ η in F, erealExpWeight (L η) ∂π ≠ 0)
    (hZtop : ∫⁻ η in F, erealExpWeight (L η) ∂π ≠ ⊤) :
    IsProbabilityMeasure (elogLikPosterior π F L) := by
  refine ⟨?_⟩
  rw [elogLikPosterior_apply π F L MeasurableSet.univ, setLIntegral_univ,
    ENNReal.inv_mul_cancel hZ0 hZtop]

end LogLikPosterior

end ProbabilityTheory
