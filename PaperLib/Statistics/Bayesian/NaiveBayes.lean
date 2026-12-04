module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Naive Bayes Classification and Binomial Confusion-Rate Estimation

Finite-class Gaussian Naive Bayes classification, MAP decision regions and pairwise decision
surfaces, confusion-matrix error-rate decompositions, and Binomial MLE of pairwise and total
classification error rates on canonical `Mathlib` carriers (`ProbabilityTheory.gaussianPDFReal`,
`ProbabilityTheory.binomial`, and `ProbabilityTheory.HasLaw`).

## Main declarations

* `ProbabilityTheory.empiricalClassPrior`, `ProbabilityTheory.sum_empiricalClassPrior_eq_one`,
  `ProbabilityTheory.sampleCoordMean`, `ProbabilityTheory.indexedSampleCoordMean`,
  `ProbabilityTheory.sampleCoordVariance`, `ProbabilityTheory.indexedSampleCoordVariance`,
  `ProbabilityTheory.sampleCoordVariance_pos_of_exists_ne`,
  `ProbabilityTheory.indexedSampleCoordVariance_pos_of_exists_ne`: empirical priors and
  Bessel-corrected coordinate sample moments.
* `ProbabilityTheory.diagonalGaussianPDFReal`, `ProbabilityTheory.realDiagonalGaussianPDF`,
  `ProbabilityTheory.diagonalGaussianPDFReal_eq_prod_exp`,
  `ProbabilityTheory.realDiagonalGaussianPDF_eq_prod_exp`,
  `ProbabilityTheory.log_diagonalGaussianPDFReal`,
  `ProbabilityTheory.integral_diagonalGaussianPDFReal_eq_one`,
  `ProbabilityTheory.integral_diagonalGaussianPDFReal_fin_eq_one`: diagonal Gaussian Naive Bayes
  densities, additive log-density decomposition, and Lebesgue normalization.
* `ProbabilityTheory.bayesDiscriminant`, `ProbabilityTheory.bayesMarginalDensity`,
  `ProbabilityTheory.bayesPosterior`, `ProbabilityTheory.sum_bayesPosterior_eq_one`,
  `ProbabilityTheory.bayesPosterior_le_iff_bayesDiscriminant_le`, `ProbabilityTheory.IsMAPClass`,
  `ProbabilityTheory.IsMaxDiscriminantClass`,
  `ProbabilityTheory.isMAPClass_iff_isMaxDiscriminantClass`, `ProbabilityTheory.mapClassify`,
  `ProbabilityTheory.bayesDiscriminant_mapClassify_eq_sup'`,
  `ProbabilityTheory.isMaxDiscriminantClass_mapClassify`,
  `ProbabilityTheory.isMAPClass_mapClassify`, `ProbabilityTheory.strictDecisionRegion`,
  `ProbabilityTheory.decisionSurface`, `ProbabilityTheory.pairwise_disjoint_strictDecisionRegion`,
  `ProbabilityTheory.mapClassify_eq_of_mem_strictDecisionRegion`,
  `ProbabilityTheory.eq_iUnion_strictDecisionRegion_union_decisionSurface`,
  `ProbabilityTheory.pairwiseErrorRate`, `ProbabilityTheory.totalErrorRate`,
  `ProbabilityTheory.correctClassificationRate`,
  `ProbabilityTheory.correctClassificationRate_eq_one_sub_totalErrorRate`: Bayes posterior, MAP
  classifier, Berger decision regions/surfaces, feature-space partition, and error complementarity.
* `ProbabilityTheory.binomLikelihood`,
  `ProbabilityTheory.binomLikelihood_eq_binomial_real_singleton`,
  `ProbabilityTheory.binomLogLikelihood`, `ProbabilityTheory.hasDerivAt_binomLogLikelihood`,
  `ProbabilityTheory.deriv_binomLogLikelihood_eq_zero_iff`,
  `ProbabilityTheory.binomLogLikelihood_lt_div`, `ProbabilityTheory.binomLogLikelihood_le_div`,
  `ProbabilityTheory.binomLikelihood_lt_div`, `ProbabilityTheory.binomLikelihood_le_div`,
  `ProbabilityTheory.pairwiseErrorMLE`, `ProbabilityTheory.empiricalTotalErrorRate`,
  `ProbabilityTheory.sum_div_mul_binomLikelihood_eq`,
  `ProbabilityTheory.integral_pairwiseErrorMLE_of_hasLaw_binomial`,
  `ProbabilityTheory.integral_empiricalTotalErrorRate_of_hasLaw_binomial`: Binomial confusion-count
  MLE optimality and measure-theoretic unbiasedness.
-/

@[expose] public section

open MeasureTheory Function
open scoped NNReal unitInterval

namespace ProbabilityTheory

/-! ### Empirical class priors and sample coordinate moments -/

section EmpiricalPriors

variable {κ : Type*}

/-- Empirical class prior frequency $\hat{\pi}_k = n_k / n$, evaluating to $0$ when $n = 0$ by
totalized real division. -/
noncomputable def empiricalClassPrior (n : ℕ) (n_k : κ → ℕ) (k : κ) : ℝ :=
  (n_k k : ℝ) / (n : ℝ)

lemma empiricalClassPrior_def (n : ℕ) (n_k : κ → ℕ) :
    empiricalClassPrior n n_k = fun k ↦ (n_k k : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
lemma empiricalClassPrior_apply (n : ℕ) (n_k : κ → ℕ) (k : κ) :
    empiricalClassPrior n n_k k = (n_k k : ℝ) / (n : ℝ) := rfl

/-- Empirical class prior frequencies are nonnegative. -/
lemma empiricalClassPrior_nonneg (n : ℕ) (n_k : κ → ℕ) (k : κ) :
    0 ≤ empiricalClassPrior n n_k k := by
  rw [empiricalClassPrior_apply]; positivity

/-- An empirical class prior frequency is at most $1$ whenever $n_k \le n$. -/
lemma empiricalClassPrior_le_one {n : ℕ} {n_k : κ → ℕ} {k : κ} (hle : n_k k ≤ n) :
    empiricalClassPrior n n_k k ≤ 1 := by
  rw [empiricalClassPrior_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact Nat.cast_le.mpr hle

/-- For positive total sample size $n > 0$, $\hat{\pi}_k > 0$ if and only if $n_k > 0$. -/
lemma empiricalClassPrior_pos_iff {n : ℕ} (hn : 0 < n) (n_k : κ → ℕ) (k : κ) :
    0 < empiricalClassPrior n n_k k ↔ 0 < n_k k := by
  rw [empiricalClassPrior_apply, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn), Nat.cast_pos]

/-- When finite class counts partition a positive total sample size $\sum_k n_k = n > 0$, the
empirical class priors sum to $1$. -/
lemma sum_empiricalClassPrior_eq_one [Fintype κ] {n : ℕ} (hn : 0 < n) {n_k : κ → ℕ}
    (hsum : ∑ k : κ, n_k k = n) :
    ∑ k : κ, empiricalClassPrior n n_k k = 1 := by
  simp only [empiricalClassPrior_apply, ← Finset.sum_div]
  rw [← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

end EmpiricalPriors

section SampleCoordMoments

variable {ι m : Type*}

/-- Empirical coordinate sample mean $\bar{\xi}_i = |s|^{-1} \sum_{x \in s} x_i$ over a finite set
of feature vectors $s \subseteq \mathbb{R}^\iota$. -/
noncomputable def sampleCoordMean (s : Finset (ι → ℝ)) (i : ι) : ℝ :=
  (∑ x ∈ s, x i) / (s.card : ℝ)

lemma sampleCoordMean_def (s : Finset (ι → ℝ)) :
    sampleCoordMean s = fun i ↦ (∑ x ∈ s, x i) / (s.card : ℝ) := rfl

@[simp, grind =]
lemma sampleCoordMean_apply (s : Finset (ι → ℝ)) (i : ι) :
    sampleCoordMean s i = (∑ x ∈ s, x i) / (s.card : ℝ) := rfl

/-- Indexed empirical coordinate sample mean $|s|^{-1} \sum_{j \in s} \xi_{j, i}$ for an indexed
sample $\xi : m \to \mathbb{R}^\iota$ over $s \subseteq m$. -/
noncomputable def indexedSampleCoordMean (ξ : m → ι → ℝ) (s : Finset m) (i : ι) : ℝ :=
  (∑ j ∈ s, ξ j i) / (s.card : ℝ)

lemma indexedSampleCoordMean_def (ξ : m → ι → ℝ) (s : Finset m) :
    indexedSampleCoordMean ξ s = fun i ↦ (∑ j ∈ s, ξ j i) / (s.card : ℝ) := rfl

@[simp, grind =]
lemma indexedSampleCoordMean_apply (ξ : m → ι → ℝ) (s : Finset m) (i : ι) :
    indexedSampleCoordMean ξ s i = (∑ j ∈ s, ξ j i) / (s.card : ℝ) := rfl

/-- Unbiased Bessel-corrected sample coordinate variance
$(|s| - 1)^{-1} \sum_{x \in s} (x_i - \bar{\xi}_i)^2$ over a finite set of feature vectors $s$. -/
noncomputable def sampleCoordVariance (s : Finset (ι → ℝ)) (i : ι) : ℝ :=
  ((s.card : ℝ) - 1)⁻¹ * ∑ x ∈ s, (x i - sampleCoordMean s i) ^ 2

lemma sampleCoordVariance_def (s : Finset (ι → ℝ)) :
    sampleCoordVariance s =
      fun i ↦ ((s.card : ℝ) - 1)⁻¹ * ∑ x ∈ s, (x i - sampleCoordMean s i) ^ 2 := rfl

@[simp, grind =]
lemma sampleCoordVariance_apply (s : Finset (ι → ℝ)) (i : ι) :
    sampleCoordVariance s i =
      ((s.card : ℝ) - 1)⁻¹ * ∑ x ∈ s, (x i - sampleCoordMean s i) ^ 2 := rfl

/-- Indexed unbiased Bessel-corrected sample coordinate variance
$(|s| - 1)^{-1} \sum_{j \in s} (\xi_{j, i} - \bar{\xi}_i)^2$ for an indexed sample
$\xi : m \to \mathbb{R}^\iota$ over $s \subseteq m$. -/
noncomputable def indexedSampleCoordVariance (ξ : m → ι → ℝ) (s : Finset m) (i : ι) : ℝ :=
  ((s.card : ℝ) - 1)⁻¹ * ∑ j ∈ s, (ξ j i - indexedSampleCoordMean ξ s i) ^ 2

lemma indexedSampleCoordVariance_def (ξ : m → ι → ℝ) (s : Finset m) :
    indexedSampleCoordVariance ξ s =
      fun i ↦ ((s.card : ℝ) - 1)⁻¹ * ∑ j ∈ s, (ξ j i - indexedSampleCoordMean ξ s i) ^ 2 := rfl

@[simp, grind =]
lemma indexedSampleCoordVariance_apply (ξ : m → ι → ℝ) (s : Finset m) (i : ι) :
    indexedSampleCoordVariance ξ s i =
      ((s.card : ℝ) - 1)⁻¹ * ∑ j ∈ s, (ξ j i - indexedSampleCoordMean ξ s i) ^ 2 := rfl

/-- Internal helper: Bessel-corrected sum of squared deviations is nonnegative when $|s| > 1$. -/
private lemma bessel_sum_sq_nonneg {α : Type*} {s : Finset α} (hs : 1 < s.card)
    (f : α → ℝ) (μ : ℝ) :
    0 ≤ ((s.card : ℝ) - 1)⁻¹ * ∑ a ∈ s, (f a - μ) ^ 2 := by
  have h1 : (1 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Internal helper: Bessel-corrected sum of squared deviations is strictly positive whenever `f`
takes two distinct values on `s`. -/
private lemma bessel_sum_sq_pos_of_exists_ne {α : Type*} {s : Finset α} {f : α → ℝ} (μ : ℝ)
    (hne : ∃ a ∈ s, ∃ b ∈ s, f a ≠ f b) :
    0 < ((s.card : ℝ) - 1)⁻¹ * ∑ a ∈ s, (f a - μ) ^ 2 := by
  rcases hne with ⟨a, ha, b, hb, hab⟩
  have hcard : 1 < s.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun h ↦ hab (by rw [h])⟩
  have h1 : (1 : ℝ) < (s.card : ℝ) := by exact_mod_cast hcard
  refine mul_pos (inv_pos.mpr (by linarith)) ?_
  have hne_mean : f a ≠ μ ∨ f b ≠ μ := by
    by_contra h; push Not at h; exact hab (h.1.trans h.2.symm)
  rcases hne_mean with ham | hbm
  · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨a, ha, sq_pos_of_ne_zero (sub_ne_zero.mpr ham)⟩
  · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨b, hb, sq_pos_of_ne_zero (sub_ne_zero.mpr hbm)⟩

/-- Whenever $|s| > 1$, the Bessel-corrected coordinate sample variance is nonnegative. -/
lemma sampleCoordVariance_nonneg {s : Finset (ι → ℝ)} (hs : 1 < s.card) (i : ι) :
    0 ≤ sampleCoordVariance s i :=
  bessel_sum_sq_nonneg hs (fun x ↦ x i) (sampleCoordMean s i)

/-- Whenever $|s| > 1$, the indexed Bessel-corrected coordinate sample variance is nonnegative. -/
lemma indexedSampleCoordVariance_nonneg (ξ : m → ι → ℝ) {s : Finset m} (hs : 1 < s.card) (i : ι) :
    0 ≤ indexedSampleCoordVariance ξ s i :=
  bessel_sum_sq_nonneg hs (fun j ↦ ξ j i) (indexedSampleCoordMean ξ s i)

/-- If a finite sample $s$ has two elements taking distinct values on coordinate $i$, then its
Bessel-corrected sample coordinate variance is strictly positive. -/
lemma sampleCoordVariance_pos_of_exists_ne {s : Finset (ι → ℝ)} {i : ι}
    (hne : ∃ x ∈ s, ∃ y ∈ s, x i ≠ y i) :
    0 < sampleCoordVariance s i :=
  bessel_sum_sq_pos_of_exists_ne (sampleCoordMean s i) hne

/-- If an indexed sample $\xi$ takes distinct values on coordinate $i$ at two indices in $s$, then
its Bessel-corrected coordinate sample variance is strictly positive. -/
lemma indexedSampleCoordVariance_pos_of_exists_ne (ξ : m → ι → ℝ) {s : Finset m} {i : ι}
    (hne : ∃ a ∈ s, ∃ b ∈ s, ξ a i ≠ ξ b i) :
    0 < indexedSampleCoordVariance ξ s i :=
  bessel_sum_sq_pos_of_exists_ne (indexedSampleCoordMean ξ s i) hne

/-- For an injective sample map $\xi : m \to (\iota \to \mathbb{R})$, the indexed sample mean on
$s$ coincides with `ProbabilityTheory.sampleCoordMean` on `s.image ξ`. -/
lemma indexedSampleCoordMean_eq_sampleCoordMean_image [DecidableEq (ι → ℝ)] {ξ : m → ι → ℝ}
    (hinj : Function.Injective ξ) (s : Finset m) (i : ι) :
    indexedSampleCoordMean ξ s i = sampleCoordMean (s.image ξ) i := by
  rw [indexedSampleCoordMean_apply, sampleCoordMean_apply,
    Finset.sum_image (fun a _ b _ h ↦ hinj h), Finset.card_image_of_injective s hinj]

/-- For an injective sample map $\xi : m \to (\iota \to \mathbb{R})$, the indexed sample variance on
$s$ coincides with `ProbabilityTheory.sampleCoordVariance` on `s.image ξ`. -/
lemma indexedSampleCoordVariance_eq_sampleCoordVariance_image [DecidableEq (ι → ℝ)] {ξ : m → ι → ℝ}
    (hinj : Function.Injective ξ) (s : Finset m) (i : ι) :
    indexedSampleCoordVariance ξ s i = sampleCoordVariance (s.image ξ) i := by
  rw [indexedSampleCoordVariance_apply, sampleCoordVariance_apply,
    Finset.card_image_of_injective s hinj, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [indexedSampleCoordMean_eq_sampleCoordMean_image hinj s i]

end SampleCoordMoments

/-! ### Diagonal Gaussian Naive Bayes densities -/

section DiagonalGaussianPDF

variable {ι : Type*} [Fintype ι]

/-- Diagonal product Gaussian Naive Bayes density $\prod_{i \in \iota} \phi_{\mu_i, v_i}(x_i)$
built directly on Mathlib's `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def diagonalGaussianPDFReal (μ : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i : ι, gaussianPDFReal (μ i) (v i) (x i)

lemma diagonalGaussianPDFReal_def (μ : ι → ℝ) (v : ι → ℝ≥0) :
    diagonalGaussianPDFReal μ v = fun x ↦ ∏ i : ι, gaussianPDFReal (μ i) (v i) (x i) := rfl

@[simp, grind =]
lemma diagonalGaussianPDFReal_apply (μ : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) :
    diagonalGaussianPDFReal μ v x = ∏ i : ι, gaussianPDFReal (μ i) (v i) (x i) := rfl

/-- Real-variance helper for `ProbabilityTheory.diagonalGaussianPDFReal` converting real coordinate
variances via `Real.toNNReal`. -/
noncomputable def realDiagonalGaussianPDF (μ σ_sq : ι → ℝ) (x : ι → ℝ) : ℝ :=
  diagonalGaussianPDFReal μ (fun i ↦ Real.toNNReal (σ_sq i)) x

lemma realDiagonalGaussianPDF_def (μ σ_sq : ι → ℝ) :
    realDiagonalGaussianPDF μ σ_sq =
      fun x ↦ diagonalGaussianPDFReal μ (fun i ↦ Real.toNNReal (σ_sq i)) x := rfl

@[simp, grind =]
lemma realDiagonalGaussianPDF_apply (μ σ_sq : ι → ℝ) (x : ι → ℝ) :
    realDiagonalGaussianPDF μ σ_sq x =
      diagonalGaussianPDFReal μ (fun i ↦ Real.toNNReal (σ_sq i)) x := rfl

/-- The diagonal Gaussian Naive Bayes density is everywhere nonnegative. -/
lemma diagonalGaussianPDFReal_nonneg (μ : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) :
    0 ≤ diagonalGaussianPDFReal μ v x :=
  Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg (μ i) (v i) (x i)

/-- When every coordinate variance is nonzero, the diagonal Gaussian Naive Bayes density is
strictly positive everywhere. -/
lemma diagonalGaussianPDFReal_pos (μ : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) (x : ι → ℝ) :
    0 < diagonalGaussianPDFReal μ v x :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (μ i) (v i) (x i) (hv i)

/-- Explicit closed-form product-exponential formula for
`ProbabilityTheory.diagonalGaussianPDFReal`. -/
lemma diagonalGaussianPDFReal_eq_prod_exp (μ : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) :
    diagonalGaussianPDFReal μ v x =
      (∏ i : ι, (√(2 * Real.pi * (v i : ℝ)))⁻¹) *
        Real.exp (-∑ i : ι, (x i - μ i) ^ 2 / (2 * (v i : ℝ))) := by
  rw [diagonalGaussianPDFReal_apply]
  simp only [gaussianPDFReal_def, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit closed-form product-exponential formula for `ProbabilityTheory.realDiagonalGaussianPDF`
when every real coordinate variance satisfies $0 < \sigma_i^2$. -/
lemma realDiagonalGaussianPDF_eq_prod_exp (μ : ι → ℝ) {σ_sq : ι → ℝ} (hσ : ∀ i, 0 < σ_sq i)
    (x : ι → ℝ) :
    realDiagonalGaussianPDF μ σ_sq x =
      (∏ i : ι, (√(2 * Real.pi * σ_sq i))⁻¹) *
        Real.exp (-∑ i : ι, (x i - μ i) ^ 2 / (2 * σ_sq i)) := by
  rw [realDiagonalGaussianPDF_apply, diagonalGaussianPDFReal_eq_prod_exp]
  simp only [Real.coe_toNNReal _ (hσ _).le]

/-- Additive log-density decomposition of `ProbabilityTheory.diagonalGaussianPDFReal` under
nonzero coordinate variances. -/
lemma log_diagonalGaussianPDFReal (μ : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) (x : ι → ℝ) :
    Real.log (diagonalGaussianPDFReal μ v x) =
      ∑ i : ι, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) -
        (x i - μ i) ^ 2 / (2 * (v i : ℝ))) := by
  rw [diagonalGaussianPDFReal_apply,
    Real.log_prod (fun i _ ↦ (gaussianPDFReal_pos _ _ _ (hv i)).ne')]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : (0 : ℝ) < (v i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
  have h2pi : (0 : ℝ) < 2 * Real.pi * (v i : ℝ) := by positivity
  rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2pi.le, Real.log_exp]
  ring

/-- The diagonal Gaussian Naive Bayes density is Lebesgue-integrable on `ι → ℝ`. -/
lemma integrable_diagonalGaussianPDFReal (μ : ι → ℝ) (v : ι → ℝ≥0) :
    Integrable (diagonalGaussianPDFReal μ v) := by
  rw [diagonalGaussianPDFReal_def, volume_pi]
  exact Integrable.fintype_prod (fun i ↦ integrable_gaussianPDFReal (μ i) (v i))

/-- Lebesgue normalization of `ProbabilityTheory.diagonalGaussianPDFReal` on any finite product
space `ι → ℝ` when every coordinate variance is nonzero. -/
theorem integral_diagonalGaussianPDFReal_eq_one (μ : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) :
    ∫ x : ι → ℝ, diagonalGaussianPDFReal μ v x = 1 := by
  rw [diagonalGaussianPDFReal_def,
    integral_fintype_prod_volume_eq_prod (fun i y ↦ gaussianPDFReal (μ i) (v i) y)]
  exact Finset.prod_eq_one fun i _ ↦ integral_gaussianPDFReal_eq_one (μ i) (hv i)

/-- Lebesgue normalization of `ProbabilityTheory.diagonalGaussianPDFReal` specialized to
`Fin p → ℝ` when every coordinate variance is nonzero. -/
theorem integral_diagonalGaussianPDFReal_fin_eq_one {p : ℕ} (μ : Fin p → ℝ) {v : Fin p → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) :
    ∫ x : Fin p → ℝ, diagonalGaussianPDFReal μ v x = 1 :=
  integral_diagonalGaussianPDFReal_eq_one μ hv

end DiagonalGaussianPDF

/-! ### Bayes discriminant, posterior probability, MAP classifier, and decision regions -/

section BayesClassifier

variable {κ X : Type*}

/-- Unnormalized Bayes class discriminant $g_k(x) = \pi_k f_k(x)$. -/
def bayesDiscriminant (π : κ → ℝ) (f : κ → X → ℝ) (k : κ) (x : X) : ℝ :=
  π k * f k x

lemma bayesDiscriminant_def (π : κ → ℝ) (f : κ → X → ℝ) :
    bayesDiscriminant π f = fun k x ↦ π k * f k x := rfl

@[simp, grind =]
lemma bayesDiscriminant_apply (π : κ → ℝ) (f : κ → X → ℝ) (k : κ) (x : X) :
    bayesDiscriminant π f k x = π k * f k x := rfl

/-- Marginal mixture density $p(x) = \sum_{k \in \kappa} \pi_k f_k(x)$ over a finite class set. -/
def bayesMarginalDensity [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) (x : X) : ℝ :=
  ∑ k : κ, bayesDiscriminant π f k x

lemma bayesMarginalDensity_def [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) :
    bayesMarginalDensity π f = fun x ↦ ∑ k : κ, bayesDiscriminant π f k x := rfl

@[simp, grind =]
lemma bayesMarginalDensity_apply [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) (x : X) :
    bayesMarginalDensity π f x = ∑ k : κ, bayesDiscriminant π f k x := rfl

/-- Bayes posterior class probability
$\mathbb{P}(C = k \mid x) = \pi_k f_k(x) / \sum_{j} \pi_j f_j(x)$. -/
noncomputable def bayesPosterior [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) (k : κ) (x : X) : ℝ :=
  bayesDiscriminant π f k x / bayesMarginalDensity π f x

lemma bayesPosterior_def [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) :
    bayesPosterior π f = fun k x ↦ bayesDiscriminant π f k x / bayesMarginalDensity π f x := rfl

@[simp, grind =]
lemma bayesPosterior_apply [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) (k : κ) (x : X) :
    bayesPosterior π f k x = bayesDiscriminant π f k x / bayesMarginalDensity π f x := rfl

/-- Whenever the marginal density $p(x)$ is nonzero, Bayes posterior probabilities sum to $1$. -/
lemma sum_bayesPosterior_eq_one [Fintype κ] {π : κ → ℝ} {f : κ → X → ℝ} {x : X}
    (hmarg : bayesMarginalDensity π f x ≠ 0) :
    ∑ k : κ, bayesPosterior π f k x = 1 := by
  simp only [bayesPosterior_apply, ← Finset.sum_div, ← bayesMarginalDensity_apply]
  exact div_self hmarg

/-- Whenever the marginal density $p(x)$ is strictly positive, posterior probabilities preserve the
ordering of unnormalized Bayes discriminants. -/
lemma bayesPosterior_le_iff_bayesDiscriminant_le [Fintype κ] {π : κ → ℝ} {f : κ → X → ℝ} {x : X}
    (hmarg : 0 < bayesMarginalDensity π f x) (i j : κ) :
    bayesPosterior π f i x ≤ bayesPosterior π f j x ↔
      bayesDiscriminant π f i x ≤ bayesDiscriminant π f j x :=
  div_le_div_iff_of_pos_right hmarg

/-- Predicate stating that class `k` maximizes the Bayes posterior probability at `x`. -/
def IsMAPClass [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) (x : X) (k : κ) : Prop :=
  ∀ i : κ, bayesPosterior π f i x ≤ bayesPosterior π f k x

@[simp, grind =]
lemma isMAPClass_iff [Fintype κ] (π : κ → ℝ) (f : κ → X → ℝ) (x : X) (k : κ) :
    IsMAPClass π f x k ↔ ∀ i : κ, bayesPosterior π f i x ≤ bayesPosterior π f k x := Iff.rfl

/-- Predicate stating that class `k` maximizes the unnormalized Bayes discriminant at `x`. -/
def IsMaxDiscriminantClass (π : κ → ℝ) (f : κ → X → ℝ) (x : X) (k : κ) : Prop :=
  ∀ i : κ, bayesDiscriminant π f i x ≤ bayesDiscriminant π f k x

@[simp, grind =]
lemma isMaxDiscriminantClass_iff (π : κ → ℝ) (f : κ → X → ℝ) (x : X) (k : κ) :
    IsMaxDiscriminantClass π f x k ↔
      ∀ i : κ, bayesDiscriminant π f i x ≤ bayesDiscriminant π f k x := Iff.rfl

/-- At any feature point with strictly positive marginal density, maximizing the Bayes posterior is
equivalent to maximizing the unnormalized Bayes discriminant. -/
theorem isMAPClass_iff_isMaxDiscriminantClass [Fintype κ] {π : κ → ℝ} {f : κ → X → ℝ} {x : X}
    (hmarg : 0 < bayesMarginalDensity π f x) (k : κ) :
    IsMAPClass π f x k ↔ IsMaxDiscriminantClass π f x k := by
  simp only [isMAPClass_iff, isMaxDiscriminantClass_iff,
    bayesPosterior_le_iff_bayesDiscriminant_le hmarg]

/-- Canonical tie-breaking MAP classifier on `Fin K` (`[NeZero K]`): returns the smallest class
index attaining the maximum Bayes discriminant over `Fin K`. -/
noncomputable def mapClassify {K : ℕ} [NeZero K] (π : Fin K → ℝ) (f : Fin K → X → ℝ) (x : X) :
    Fin K :=
  (Finset.univ.filter fun k : Fin K ↦
    bayesDiscriminant π f k x =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ bayesDiscriminant π f j x)).min'
    (by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin K ↦ bayesDiscriminant π f j x)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩)

lemma mapClassify_def {K : ℕ} [NeZero K] (π : Fin K → ℝ) (f : Fin K → X → ℝ) (x : X) :
    mapClassify π f x =
      (Finset.univ.filter fun k : Fin K ↦
        bayesDiscriminant π f k x =
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ bayesDiscriminant π f j x)).min'
        (by
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j : Fin K ↦ bayesDiscriminant π f j x)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩) := rfl

/-- The canonical MAP classifier attains the maximum Bayes discriminant over `Fin K`. -/
lemma bayesDiscriminant_mapClassify_eq_sup' {K : ℕ} [NeZero K] (π : Fin K → ℝ)
    (f : Fin K → X → ℝ) (x : X) :
    bayesDiscriminant π f (mapClassify π f x) x =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ bayesDiscriminant π f j x) := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun k : Fin K ↦
      bayesDiscriminant π f k x =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ bayesDiscriminant π f j x))
    (by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin K ↦ bayesDiscriminant π f j x)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- The canonical MAP classifier always returns a maximum-discriminant class. -/
lemma isMaxDiscriminantClass_mapClassify {K : ℕ} [NeZero K] (π : Fin K → ℝ)
    (f : Fin K → X → ℝ) (x : X) :
    IsMaxDiscriminantClass π f x (mapClassify π f x) := by
  intro i
  rw [bayesDiscriminant_mapClassify_eq_sup']
  exact Finset.le_sup' (fun j ↦ bayesDiscriminant π f j x) (Finset.mem_univ i)

/-- Whenever the marginal density is strictly positive, `ProbabilityTheory.mapClassify` returns a
MAP class. -/
lemma isMAPClass_mapClassify {K : ℕ} [NeZero K] {π : Fin K → ℝ} {f : Fin K → X → ℝ} {x : X}
    (hmarg : 0 < bayesMarginalDensity π f x) :
    IsMAPClass π f x (mapClassify π f x) :=
  (isMAPClass_iff_isMaxDiscriminantClass hmarg _).mpr (isMaxDiscriminantClass_mapClassify π f x)

/-- Strict Berger decision region $R_k = \{x \in \Gamma \mid \forall i \ne k,\ g_i(x) < g_k(x)\}$
for discriminant family $g : \kappa \to X \to \mathbb{R}$ on feature domain $\Gamma$. -/
def strictDecisionRegion (Γ : Set X) (g : κ → X → ℝ) (k : κ) : Set X :=
  {x ∈ Γ | ∀ i, i ≠ k → g i x < g k x}

lemma strictDecisionRegion_def (Γ : Set X) (g : κ → X → ℝ) (k : κ) :
    strictDecisionRegion Γ g k = {x ∈ Γ | ∀ i, i ≠ k → g i x < g k x} := rfl

@[simp, grind =]
lemma mem_strictDecisionRegion_iff (Γ : Set X) (g : κ → X → ℝ) (k : κ) (x : X) :
    x ∈ strictDecisionRegion Γ g k ↔ x ∈ Γ ∧ ∀ i, i ≠ k → g i x < g k x := Iff.rfl

/-- Pairwise decision surface $S_{i, j} = \{x \in \Gamma \mid i \ne j \wedge g_i(x) = g_j(x)\}$
between distinct classes $i \ne j$ on feature domain $\Gamma$. -/
def decisionSurface (Γ : Set X) (g : κ → X → ℝ) (i j : κ) : Set X :=
  {x ∈ Γ | i ≠ j ∧ g i x = g j x}

lemma decisionSurface_def (Γ : Set X) (g : κ → X → ℝ) (i j : κ) :
    decisionSurface Γ g i j = {x ∈ Γ | i ≠ j ∧ g i x = g j x} := rfl

@[simp, grind =]
lemma mem_decisionSurface_iff (Γ : Set X) (g : κ → X → ℝ) (i j : κ) (x : X) :
    x ∈ decisionSurface Γ g i j ↔ x ∈ Γ ∧ i ≠ j ∧ g i x = g j x := Iff.rfl

/-- Strict Berger decision regions are pairwise disjoint across distinct classes. -/
lemma pairwise_disjoint_strictDecisionRegion (Γ : Set X) (g : κ → X → ℝ) :
    Pairwise (Disjoint on strictDecisionRegion Γ g) := by
  intro i j hij
  change Disjoint (strictDecisionRegion Γ g i) (strictDecisionRegion Γ g j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  linarith [hxi.2 j hij.symm, hxj.2 i hij]

/-- On the strict Berger decision region for class `k` of `bayesDiscriminant π f`, the canonical
MAP classifier uniquely selects class `k`. -/
lemma mapClassify_eq_of_mem_strictDecisionRegion {K : ℕ} [NeZero K] (Γ : Set X)
    (π : Fin K → ℝ) (f : Fin K → X → ℝ) {k : Fin K} {x : X}
    (hx : x ∈ strictDecisionRegion Γ (bayesDiscriminant π f) k) :
    mapClassify π f x = k := by
  by_contra hne
  linarith [hx.2 (mapClassify π f x) hne, isMaxDiscriminantClass_mapClassify π f x k]

/-- Exact feature-space partition: for any finite nonempty class index type `κ`, every point of a
feature domain `Γ` belongs either to a unique strict Berger decision region or to a pairwise
decision surface. -/
theorem eq_iUnion_strictDecisionRegion_union_decisionSurface [Finite κ] [Nonempty κ]
    (Γ : Set X) (g : κ → X → ℝ) :
    Γ = (⋃ k : κ, strictDecisionRegion Γ g k) ∪ (⋃ i : κ, ⋃ j : κ, decisionSurface Γ g i j) := by
  have _ : Fintype κ := Fintype.ofFinite κ
  ext x
  constructor
  · intro hx
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : κ ↦ g j x)
    by_cases hstrict : ∀ i : κ, i ≠ k → g i x < g k x
    · exact Or.inl (Set.mem_iUnion.mpr ⟨k, hx, hstrict⟩)
    · push Not at hstrict
      rcases hstrict with ⟨i, hik, hle⟩
      have hge : g i x ≤ g k x := by
        rw [← hk]
        exact Finset.le_sup' (fun j : κ ↦ g j x) (Finset.mem_univ i)
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, hx, hik, le_antisymm hge hle⟩⟩)
  · rintro (h | h)
    · rcases Set.mem_iUnion.mp h with ⟨_, hx, _⟩; exact hx
    · rcases Set.mem_iUnion.mp h with ⟨_, h'⟩
      rcases Set.mem_iUnion.mp h' with ⟨_, hx, _⟩; exact hx

/-! ### Confusion-matrix pairwise and total error rates -/

/-- Pairwise classification probability $P_{k, i} = \int_{R_i} f_k(x)\,\mathrm{d}\mu(x)$ of
assigning a true class-$k$ instance to decision region $R_i$. -/
noncomputable def pairwiseErrorRate [MeasurableSpace X] (μ : Measure X) (R : κ → Set X)
    (f : κ → X → ℝ) (k i : κ) : ℝ :=
  ∫ x in R i, f k x ∂μ

lemma pairwiseErrorRate_def [MeasurableSpace X] (μ : Measure X) (R : κ → Set X)
    (f : κ → X → ℝ) :
    pairwiseErrorRate μ R f = fun k i ↦ ∫ x in R i, f k x ∂μ := rfl

@[simp, grind =]
lemma pairwiseErrorRate_apply [MeasurableSpace X] (μ : Measure X) (R : κ → Set X)
    (f : κ → X → ℝ) (k i : κ) :
    pairwiseErrorRate μ R f k i = ∫ x in R i, f k x ∂μ := rfl

/-- Total misclassification error rate
$P_{\mathrm{err}} = \sum_{k} \sum_{i \ne k} \pi_k P_{k, i}$ over a finite class set. -/
def totalErrorRate [Fintype κ] [DecidableEq κ] (π : κ → ℝ) (P_err : κ → κ → ℝ) : ℝ :=
  ∑ k : κ, ∑ i ∈ Finset.univ.filter (· ≠ k), π k * P_err k i

lemma totalErrorRate_def [Fintype κ] [DecidableEq κ] (π : κ → ℝ) (P_err : κ → κ → ℝ) :
    totalErrorRate π P_err = ∑ k : κ, ∑ i ∈ Finset.univ.filter (· ≠ k), π k * P_err k i := rfl

/-- Total correct classification rate $P_{\mathrm{corr}} = \sum_{k} \pi_k P_{k, k}$ over a finite
class set. -/
def correctClassificationRate [Fintype κ] (π : κ → ℝ) (P_err : κ → κ → ℝ) : ℝ :=
  ∑ k : κ, π k * P_err k k

lemma correctClassificationRate_def [Fintype κ] (π : κ → ℝ) (P_err : κ → κ → ℝ) :
    correctClassificationRate π P_err = ∑ k : κ, π k * P_err k k := rfl

/-- Exact complementarity of correct and misclassification rates: whenever $\sum_k \pi_k = 1$
and $\sum_i P_{k, i} = 1$ for every $k$, $P_{\mathrm{corr}} = 1 - P_{\mathrm{err}}$. -/
theorem correctClassificationRate_eq_one_sub_totalErrorRate [Fintype κ] [DecidableEq κ]
    {π : κ → ℝ} {P_err : κ → κ → ℝ}
    (hπ : ∑ k : κ, π k = 1) (hrow : ∀ k : κ, ∑ i : κ, P_err k i = 1) :
    correctClassificationRate π P_err = 1 - totalErrorRate π P_err := by
  have hsum : correctClassificationRate π P_err + totalErrorRate π P_err = 1 := by
    rw [correctClassificationRate_def, totalErrorRate_def, ← Finset.sum_add_distrib]
    have hterm : ∀ k : κ,
        π k * P_err k k + ∑ i ∈ Finset.univ.filter (· ≠ k), π k * P_err k i = π k := by
      intro k
      have hsplit :
          ∑ i : κ, π k * P_err k i =
            π k * P_err k k + ∑ i ∈ Finset.univ.filter (· ≠ k), π k * P_err k i := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· = k))]
        have h1 : Finset.univ.filter (· = k) = {k} := by ext i; simp
        rw [h1, Finset.sum_singleton]
      rw [← hsplit, ← Finset.mul_sum, hrow k, mul_one]
    simp_rw [hterm]
    exact hπ
  linarith

/-- Non-vacuity positive witness for `ProbabilityTheory.IsMAPClass` on the nontrivial class space
`Fin 2` with uniform priors and distinct positive densities. -/
lemma exists_isMAPClass_witness :
    ∃ (π : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (x : ℝ) (k : Fin 2),
      0 < bayesMarginalDensity π f x ∧ IsMAPClass π f x k := by
  have hmarg :
      0 < bayesMarginalDensity (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (fun k _ ↦ if k = 0 then (3 : ℝ) else (1 : ℝ)) (0 : ℝ) := by
    simp only [bayesMarginalDensity_apply, bayesDiscriminant_apply, Fin.sum_univ_two]; norm_num
  refine ⟨fun _ ↦ (1 / 2 : ℝ), fun k _ ↦ if k = 0 then (3 : ℝ) else (1 : ℝ), 0, 0, hmarg, ?_⟩
  rw [isMAPClass_iff_isMaxDiscriminantClass hmarg]
  intro i
  fin_cases i <;> simp only [bayesDiscriminant_apply] <;> norm_num

/-- Non-tautology negative witness showing that `ProbabilityTheory.IsMAPClass` can fail on `Fin 2`
even when the marginal density is strictly positive. -/
lemma exists_not_isMAPClass_witness :
    ∃ (π : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (x : ℝ) (k : Fin 2),
      0 < bayesMarginalDensity π f x ∧ ¬ IsMAPClass π f x k := by
  have hmarg :
      0 < bayesMarginalDensity (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (fun k _ ↦ if k = 0 then (3 : ℝ) else (1 : ℝ)) (0 : ℝ) := by
    simp only [bayesMarginalDensity_apply, bayesDiscriminant_apply, Fin.sum_univ_two]; norm_num
  refine ⟨fun _ ↦ (1 / 2 : ℝ), fun k _ ↦ if k = 0 then (3 : ℝ) else (1 : ℝ), 0, 1, hmarg, ?_⟩
  rw [isMAPClass_iff_isMaxDiscriminantClass hmarg]
  intro h
  have h0 := h 0
  simp only [bayesDiscriminant_apply] at h0
  norm_num at h0

end BayesClassifier

/-! ### Binomial confusion-count likelihood, MLE optimality, and unbiasedness -/

section BinomialMLE

/-- Real-parameter Binomial likelihood (probability mass function)
$L(N, m; p) = \binom{N}{m} p^m (1 - p)^{N - m}$. -/
def binomLikelihood (N m : ℕ) (p : ℝ) : ℝ :=
  (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)

lemma binomLikelihood_def (N m : ℕ) :
    binomLikelihood N m = fun p ↦ (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := rfl

@[simp, grind =]
lemma binomLikelihood_apply (N m : ℕ) (p : ℝ) :
    binomLikelihood N m p = (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := rfl

/-- Direct bridge identifying `ProbabilityTheory.binomLikelihood` at `p : I` with the singleton
probability mass of Mathlib's `ProbabilityTheory.binomial`. -/
lemma binomLikelihood_eq_binomial_real_singleton (N m : ℕ) (p : I) :
    binomLikelihood N m p = (binomial N p).real {m} := by
  rw [binomLikelihood_apply, binomial_real_singleton]

/-- Binomial log-likelihood
$\ell(N, m; p) = \log \binom{N}{m} + m \log p + (N - m) \log(1 - p)$. -/
noncomputable def binomLogLikelihood (N m : ℕ) (p : ℝ) : ℝ :=
  Real.log (N.choose m : ℝ) + (m : ℝ) * Real.log p + ((N - m : ℕ) : ℝ) * Real.log (1 - p)

lemma binomLogLikelihood_def (N m : ℕ) :
    binomLogLikelihood N m = fun p ↦
      Real.log (N.choose m : ℝ) + (m : ℝ) * Real.log p +
        ((N - m : ℕ) : ℝ) * Real.log (1 - p) := rfl

@[simp, grind =]
lemma binomLogLikelihood_apply (N m : ℕ) (p : ℝ) :
    binomLogLikelihood N m p =
      Real.log (N.choose m : ℝ) + (m : ℝ) * Real.log p +
        ((N - m : ℕ) : ℝ) * Real.log (1 - p) := rfl

/-- For `m ≤ N` and `p ∈ (0, 1)`, the Binomial likelihood is strictly positive. -/
lemma binomLikelihood_pos {N m : ℕ} (hm : m ≤ N) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < binomLikelihood N m p := by
  rw [binomLikelihood_apply]
  have hc : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  positivity

/-- For `m ≤ N` and `p ∈ (0, 1)`, `Real.log (binomLikelihood N m p)` equals
`binomLogLikelihood N m p`. -/
lemma log_binomLikelihood_eq {N m : ℕ} (hm : m ≤ N) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (binomLikelihood N m p) = binomLogLikelihood N m p := by
  have hc : (N.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  rw [binomLikelihood_apply, binomLogLikelihood_apply,
    Real.log_mul (mul_ne_zero hc (pow_ne_zero m hp0)) (pow_ne_zero (N - m) h1p0),
    Real.log_mul hc (pow_ne_zero m hp0), Real.log_pow, Real.log_pow]

/-- Exact derivative of the Binomial log-likelihood on $(0, 1)$:
$\frac{\mathrm{d}}{\mathrm{d}p}\ell(N, m; p) = \frac{m}{p} - \frac{N - m}{1 - p}$. -/
lemma hasDerivAt_binomLogLikelihood (N m : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (binomLogLikelihood N m) ((m : ℝ) / p - ((N - m : ℕ) : ℝ) / (1 - p)) p := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hlogp : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.log t) ((m : ℝ) * p⁻¹) p :=
    (Real.hasDerivAt_log hp0).const_mul (m : ℝ)
  have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
    simpa [sub_eq_add_neg] using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hlog1p : HasDerivAt (fun t : ℝ ↦ ((N - m : ℕ) : ℝ) * Real.log (1 - t))
      (((N - m : ℕ) : ℝ) * ((1 - p)⁻¹ * (-1))) p :=
    ((Real.hasDerivAt_log h1p0).comp p h1sub).const_mul ((N - m : ℕ) : ℝ)
  have h := ((hasDerivAt_const p (Real.log (N.choose m : ℝ))).fun_add hlogp).fun_add hlog1p
  rw [binomLogLikelihood_def]
  convert h using 1
  ring

/-- Score equation characterization on $(0, 1)$: for $0 < N$ and $m \le N$, the Binomial
log-likelihood score vanishes at $p \in (0, 1)$ if and only if $p = m / N$. -/
theorem deriv_binomLogLikelihood_eq_zero_iff {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (binomLogLikelihood N m) p = 0 ↔ p = (m : ℝ) / (N : ℝ) := by
  rw [(hasDerivAt_binomLogLikelihood N m hp).deriv]
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Nat.cast_sub hm, sub_eq_zero, div_eq_div_iff hp0 h1p0, eq_div_iff hN0]
  constructor <;> intro h <;> linarith

/-- Internal KL-divergence helper for Binomial log-likelihood optimality on $(0, 1)$. -/
private lemma binomLogLikelihood_sub_div_eq {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    binomLogLikelihood N m p - binomLogLikelihood N m ((m : ℝ) / (N : ℝ)) =
      (m : ℝ) * Real.log (p / ((m : ℝ) / (N : ℝ))) +
        ((N - m : ℕ) : ℝ) * Real.log ((1 - p) / (1 - (m : ℝ) / (N : ℝ))) ∧
    (m : ℝ) * (p / ((m : ℝ) / (N : ℝ)) - 1) +
      ((N - m : ℕ) : ℝ) * ((1 - p) / (1 - (m : ℝ) / (N : ℝ)) - 1) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans hm0 hmN)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hlt : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hphat_pos : 0 < (m : ℝ) / (N : ℝ) := div_pos hmpos hNpos
  have h1phat_pos : 0 < 1 - (m : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNpos]; exact hlt
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN.le
  refine ⟨?_, ?_⟩
  · rw [binomLogLikelihood_apply, binomLogLikelihood_apply,
      Real.log_div hp.1.ne' hphat_pos.ne', Real.log_div h1p_pos.ne' h1phat_pos.ne']
    ring
  · have hsub_ne : (N : ℝ) - (m : ℝ) ≠ 0 := by linarith
    have h1phat_eq : 1 - (m : ℝ) / (N : ℝ) = ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [hsub, h1phat_eq]
    field_simp [hNpos.ne', hmpos.ne', hsub_ne]
    ring

/-- Strict log-likelihood optimality on $(0, 1)$: for $0 < m < N$, $p \in (0, 1)$, and
$p \ne m / N$, one has $\ell(N, m; p) < \ell(N, m; m / N)$. -/
theorem binomLogLikelihood_lt_div {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hne : p ≠ (m : ℝ) / (N : ℝ)) :
    binomLogLikelihood N m p < binomLogLikelihood N m ((m : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans hm0 hmN)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hNsubpos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmN.le]; have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hphat_pos : 0 < (m : ℝ) / (N : ℝ) := div_pos hmpos hNpos
  have h1phat_pos : 0 < 1 - (m : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNpos]; exact_mod_cast hmN
  obtain ⟨hdiff, hzero⟩ := binomLogLikelihood_sub_div_eq hm0 hmN hp
  have hratio_ne : p / ((m : ℝ) / (N : ℝ)) ≠ 1 := fun h ↦
    hne ((div_eq_one_iff_eq hphat_pos.ne').mp h)
  have hlog1 := Real.log_lt_sub_one_of_pos (div_pos hp.1 hphat_pos) hratio_ne
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp.2) h1phat_pos)
  have hlt :
      (m : ℝ) * Real.log (p / ((m : ℝ) / (N : ℝ))) +
        ((N - m : ℕ) : ℝ) * Real.log ((1 - p) / (1 - (m : ℝ) / (N : ℝ))) < 0 := by
    calc
      _ < (m : ℝ) * (p / ((m : ℝ) / (N : ℝ)) - 1) +
            ((N - m : ℕ) : ℝ) * ((1 - p) / (1 - (m : ℝ) / (N : ℝ)) - 1) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlog1 hmpos)
          (mul_le_mul_of_nonneg_left hlog2 hNsubpos.le)
      _ = 0 := hzero
  linarith

/-- Global log-likelihood maximization on $(0, 1)$: for $0 < m < N$, the Binomial log-likelihood
attains its maximum on $(0, 1)$ at $\hat{p} = m / N$. -/
theorem binomLogLikelihood_le_div {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    binomLogLikelihood N m p ≤ binomLogLikelihood N m ((m : ℝ) / (N : ℝ)) := by
  by_cases hne : p = (m : ℝ) / (N : ℝ)
  · rw [hne]
  · exact (binomLogLikelihood_lt_div hm0 hmN hp hne).le

/-- Strict interior optimality of the Binomial likelihood: for $0 < m < N$, $p \in [0, 1]$, and
$p \ne m / N$, one has $L(N, m; p) < L(N, m; m / N)$. -/
theorem binomLikelihood_lt_div {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hne : p ≠ (m : ℝ) / (N : ℝ)) :
    binomLikelihood N m p < binomLikelihood N m ((m : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans hm0 hmN)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hphat_mem : (m : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hmpos hNpos, (div_lt_one hNpos).mpr (by exact_mod_cast hmN)⟩
  by_cases hp0 : p = 0
  · subst hp0
    rw [binomLikelihood_apply, zero_pow hm0.ne', mul_zero, zero_mul]
    exact binomLikelihood_pos hmN.le hphat_mem
  · by_cases hp1 : p = 1
    · subst hp1
      rw [binomLikelihood_apply, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hmN), mul_zero]
      exact binomLikelihood_pos hmN.le hphat_mem
    · have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), lt_of_le_of_ne hp.2 hp1⟩
      have hlog_lt := binomLogLikelihood_lt_div hm0 hmN hp_mem hne
      rw [← log_binomLikelihood_eq hmN.le hp_mem,
        ← log_binomLikelihood_eq hmN.le hphat_mem] at hlog_lt
      exact (Real.log_lt_log_iff (binomLikelihood_pos hmN.le hp_mem)
        (binomLikelihood_pos hmN.le hphat_mem)).mp hlog_lt

/-- Global maximum likelihood optimality on `[0, 1]`: for every $0 < N$, $m \le N$, and
$p \in [0, 1]$, the Binomial likelihood satisfies $L(N, m; p) \le L(N, m; m / N)$. -/
theorem binomLikelihood_le_div {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binomLikelihood N m p ≤ binomLikelihood N m ((m : ℝ) / (N : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [binomLikelihood_apply, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      one_mul, Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero, one_pow]
    exact pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
  · by_cases hmN : m = N
    · subst hmN
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      simp only [binomLikelihood_apply, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        pow_zero, mul_one, div_self hm_ne, one_pow]
      exact pow_le_one₀ hp.1 hp.2
    · by_cases hpeq : p = (m : ℝ) / (N : ℝ)
      · rw [hpeq]
      · exact (binomLikelihood_lt_div (Nat.pos_of_ne_zero hm0)
          (lt_of_le_of_ne hm hmN) hp hpeq).le

/-- Pairwise confusion-rate MLE $\hat{P}_{k, i} = n_{k, i} / N_k$. -/
noncomputable def pairwiseErrorMLE {κ : Type*} (N_k : κ → ℕ) (n_ki : κ → κ → ℕ) (k i : κ) : ℝ :=
  (n_ki k i : ℝ) / (N_k k : ℝ)

lemma pairwiseErrorMLE_def {κ : Type*} (N_k : κ → ℕ) (n_ki : κ → κ → ℕ) :
    pairwiseErrorMLE N_k n_ki = fun k i ↦ (n_ki k i : ℝ) / (N_k k : ℝ) := rfl

@[simp, grind =]
lemma pairwiseErrorMLE_apply {κ : Type*} (N_k : κ → ℕ) (n_ki : κ → κ → ℕ) (k i : κ) :
    pairwiseErrorMLE N_k n_ki k i = (n_ki k i : ℝ) / (N_k k : ℝ) := rfl

/-- Plug-in empirical total error rate
$\hat{P}_{\mathrm{err}} = \sum_{k} \sum_{i \ne k} \pi_k (n_{k, i} / N_k)$. -/
noncomputable def empiricalTotalErrorRate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (N_k : κ → ℕ) (n_ki : κ → κ → ℕ) : ℝ :=
  totalErrorRate π (pairwiseErrorMLE N_k n_ki)

lemma empiricalTotalErrorRate_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (N_k : κ → ℕ) (n_ki : κ → κ → ℕ) :
    empiricalTotalErrorRate π N_k n_ki = totalErrorRate π (pairwiseErrorMLE N_k n_ki) := rfl

/-- Finite-sum Binomial PMF unbiasedness: for $0 < N$ and any real $p$,
$\sum_{m=0}^{N} \frac{m}{N} L(N, m; p) = p$. -/
theorem sum_div_mul_binomLikelihood_eq {N : ℕ} (hN : 0 < N) (p : ℝ) :
    ∑ m ∈ Finset.range (N + 1), ((m : ℝ) / (N : ℝ)) * binomLikelihood N m p = p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  calc
    ∑ x ∈ Finset.range (n + 1),
        (((x + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * binomLikelihood (n + 1) (x + 1) p
        = ∑ x ∈ Finset.range (n + 1),
            p * ((n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [binomLikelihood_apply, Nat.succ_sub_succ_eq_sub, pow_succ]
          have hchoose : (((n + 1).choose (x + 1) : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * (n.choose x : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq n x).symm
          have hstep :
              (((x + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n + 1).choose (x + 1) : ℕ) : ℝ) =
                (n.choose x : ℝ) := by
            rw [div_mul_eq_mul_div, mul_comm ((x + 1 : ℕ) : ℝ), hchoose,
              mul_div_cancel_left₀ _ hN0]
          calc
            (((x + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                ((((n + 1).choose (x + 1) : ℕ) : ℝ) * (p ^ x * p) * (1 - p) ^ (n - x))
                = ((((x + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                    (((n + 1).choose (x + 1) : ℕ) : ℝ)) *
                    ((p ^ x * p) * (1 - p) ^ (n - x)) := by ring
            _ = (n.choose x : ℝ) * ((p ^ x * p) * (1 - p) ^ (n - x)) := by rw [hstep]
            _ = p * ((n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by ring
    _ = p * ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) := by
          rw [← Finset.mul_sum]
    _ = p * (p + (1 - p)) ^ n := by
          rw [add_pow]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = p := by rw [add_sub_cancel, one_pow, mul_one]

/-- Measure-theoretic integrability of a `ℕ`-valued Binomial random variable cast to `ℝ`. -/
private lemma integrable_natCast_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {p : I} {X : Ω → ℕ} (hX : HasLaw X (binomial N p) P) :
    Integrable (fun ω ↦ (X ω : ℝ)) P := by
  simpa [Function.comp_def] using
    hX.integrable_comp (integrable_binomial (n := N) (p := p) (fun k : ℕ ↦ (k : ℝ)))

/-- Measure-theoretic unbiasedness of a single Binomial relative-frequency estimator on `(Ω, P)`
under Mathlib's `HasLaw X (binomial N p) P`. -/
theorem integral_pairwiseErrorMLE_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} (hN : 0 < N) {p : I} {X : Ω → ℕ}
    (hX : HasLaw X (binomial N p) P) :
    ∫ ω, (X ω : ℝ) / (N : ℝ) ∂P = (p : ℝ) := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ)) ((binomial N p).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete.aemeasurable)).fun_comp hX
  rw [integral_div, integral_of_hasLaw_binomial hcast,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Exact measure-theoretic unbiasedness of the empirical total error rate when each off-diagonal
confusion count $n_{k, i}$ has law $\mathrm{Bin}(N_k, p_{k, i})$ with $N_k > 0$. -/
theorem integral_empiricalTotalErrorRate_of_hasLaw_binomial {Ω κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (N_k : κ → ℕ) (hN : ∀ k, 0 < N_k k) (p_ki : κ → κ → I)
    (n_ki : κ → κ → Ω → ℕ)
    (hlaw : ∀ k i, i ≠ k → HasLaw (n_ki k i) (binomial (N_k k) (p_ki k i)) P) :
    ∫ ω, empiricalTotalErrorRate π N_k (fun k i ↦ n_ki k i ω) ∂P =
      totalErrorRate π (fun k i ↦ (p_ki k i : ℝ)) := by
  simp only [empiricalTotalErrorRate_def, totalErrorRate_def, pairwiseErrorMLE_apply]
  have hint_inner : ∀ k : κ, ∀ i ∈ Finset.univ.filter (· ≠ k),
      Integrable (fun ω ↦ π k * ((n_ki k i ω : ℝ) / (N_k k : ℝ))) P := fun k i hi ↦
    ((integrable_natCast_of_hasLaw_binomial
      (hlaw k i (Finset.mem_filter.mp hi).2)).div_const (N_k k : ℝ)).const_mul (π k)
  have hint_outer : ∀ k ∈ (Finset.univ : Finset κ),
      Integrable (fun ω ↦ ∑ i ∈ Finset.univ.filter (· ≠ k),
        π k * ((n_ki k i ω : ℝ) / (N_k k : ℝ))) P := fun k _ ↦
    integrable_finsetSum _ (hint_inner k)
  rw [integral_finsetSum _ hint_outer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ (hint_inner k)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul,
    integral_pairwiseErrorMLE_of_hasLaw_binomial (hN k) (hlaw k i (Finset.mem_filter.mp hi).2)]

/-- Nontrivial witness for strict Binomial MLE optimality: for $N = 2$, $m = 1$, and $p = 1/4$,
$L(2, 1; 1/4) = 3/8 < 1/2 = L(2, 1; 1/2)$. -/
lemma exists_strict_binomLikelihood_mle_witness :
    ∃ (N m : ℕ) (p : ℝ),
      0 < m ∧ m < N ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ p ≠ (m : ℝ) / (N : ℝ) ∧
        binomLikelihood N m p < binomLikelihood N m ((m : ℝ) / (N : ℝ)) :=
  ⟨2, 1, (1 / 4 : ℝ), by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    binomLikelihood_lt_div (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

end BinomialMLE

end ProbabilityTheory
