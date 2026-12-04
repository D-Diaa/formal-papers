module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Monte Carlo, Importance Sampling, and Stratified Stochastic Quadrature

This module develops the foundational estimators and moment identities for stochastic numerical
integration on subsets $\Omega \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Quadrature estimators**: the $N$-point vanilla Monte Carlo estimator
   `Quadrature.monteCarloEval`, the $N$-point importance sampling estimator
   `Quadrature.importanceSamplingEval` with density-weighted measure
   `Quadrature.importanceSamplingMeasure`, and the one-point-per-stratum stratified Monte Carlo
   estimator `Quadrature.stratifiedMonteCarloEval`, with linearity and constant-rule lemmas.
2. **Expectation, variance, and zero-variance optimality**: unbiasedness and exact variance
   identities under `Quadrature.mcSampleMeasure` and `Quadrature.isSampleMeasure`, plus almost-sure
   exactness and zero variance for densities proportional to a strictly positive integrand.
3. **Absence of deterministic uniform error bounds**: `Quadrature.monteCarloMaxError` and
   `Quadrature.monteCarloEval_large_error_prob_pos`, showing that for every nonempty bounded open
   $\Omega$, $N \ge 1$, $\varepsilon > 0$, and $f \in C(\overline{\Omega})$, the Monte Carlo error
   comes within $\varepsilon$ of its worst-case single-point error with positive probability.
4. **Stratified Monte Carlo**: unbiasedness, exact sum-of-strata variance, and deterministic
   exactness (hence zero variance) on functions piecewise constant across the strata.
5. **One-dimensional benchmarks**: explicit moment and zero-variance / piecewise-constant witnesses
   on open subintervals of `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Quadrature.monteCarloEval`, `Quadrature.importanceSamplingEval`,
  `Quadrature.importanceSamplingMeasure`, `Quadrature.stratifiedMonteCarloEval`,
  `Quadrature.isProbabilityMeasure_importanceSamplingMeasure`.
* `Quadrature.mcSampleMeasure`, `Quadrature.isSampleMeasure`,
  `Quadrature.integrable_monteCarloEval`, `Quadrature.integral_monteCarloEval`,
  `Quadrature.memLp_monteCarloEval`, `Quadrature.variance_monteCarloEval`,
  `Quadrature.variance_monteCarloEval_eq_mul_sub`,
  `Quadrature.integrable_importanceSamplingEval`, `Quadrature.integral_importanceSamplingEval`,
  `Quadrature.memLp_importanceSamplingEval`, `Quadrature.variance_importanceSamplingEval`,
  `Quadrature.importanceSamplingEval_proportional_ae_eq`,
  `Quadrature.variance_importanceSamplingEval_proportional_eq_zero`.
* `Quadrature.monteCarloMaxError`, `Quadrature.monteCarloEval_large_error_prob_pos`.
* `Quadrature.stratifiedSampleMeasure`, `Quadrature.integrable_stratifiedMonteCarloEval`,
  `Quadrature.integral_stratifiedMonteCarloEval`, `Quadrature.memLp_stratifiedMonteCarloEval`,
  `Quadrature.variance_stratifiedMonteCarloEval`,
  `Quadrature.stratifiedMonteCarloEval_piecewiseConst`,
  `Quadrature.variance_stratifiedMonteCarloEval_piecewiseConst`.
* `Quadrature.euclidIoo`, `Quadrature.unitTwoStrata`,
  `Quadrature.integral_monteCarloEval_coord_unitIoo`,
  `Quadrature.variance_monteCarloEval_coord_unitIoo`,
  `Quadrature.variance_monteCarloEval_coord_twoIoo`,
  `Quadrature.variance_importanceSamplingEval_two_coord_unitIoo`,
  `Quadrature.stratifiedMonteCarloEval_twoStrata_piecewiseConst`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal symmDiff

namespace Quadrature

/-! ### Monte Carlo, importance sampling, and stratified estimators -/

/-- The $N$-point vanilla Monte Carlo estimator of $\int_\Omega f$ on $\Omega \subset \mathbb{R}^d$:
$Q_{\mathrm{MC}}(\Omega, x, f) = \frac{|\Omega|}{N} \sum_{k=0}^{N-1} f(x_k)$. -/
def monteCarloEval {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ((volume Ω).toReal / (N : ℝ)) * ∑ k : Fin N, f (x k)

theorem monteCarloEval_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloEval Ω x f = ((volume Ω).toReal / (N : ℝ)) * ∑ k : Fin N, f (x k) := rfl

@[simp, grind =]
theorem monteCarloEval_zero_samples {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin 0 → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloEval Ω y f = 0 := by simp [monteCarloEval_def]

section MonteCarloAlgebra

variable {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : Fin N → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem monteCarloEval_zero : monteCarloEval Ω x 0 = 0 := by simp [monteCarloEval_def]

@[simp, grind =]
theorem monteCarloEval_add (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloEval Ω x (f + g) = monteCarloEval Ω x f + monteCarloEval Ω x g := by
  simp [monteCarloEval_def, Finset.sum_add_distrib, mul_add]

@[simp, grind =]
theorem monteCarloEval_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloEval Ω x (-f) = -monteCarloEval Ω x f := by simp [monteCarloEval_def, mul_neg]

@[simp, grind =]
theorem monteCarloEval_sub (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloEval Ω x (f - g) = monteCarloEval Ω x f - monteCarloEval Ω x g := by
  simp [monteCarloEval_def, Finset.sum_sub_distrib, mul_sub]

@[simp, grind =]
theorem monteCarloEval_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloEval Ω x (c • f) = c * monteCarloEval Ω x f := by
  simp only [monteCarloEval_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

@[simp]
theorem monteCarloEval_const (hN : 0 < N) (c : ℝ) :
    monteCarloEval Ω x (fun _ ↦ c) = (volume Ω).toReal * c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [monteCarloEval_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

end MonteCarloAlgebra

/-- The $N$-point importance sampling estimator with density $\rho$:
$Q_{\mathrm{IS}}(\rho, x, f) = \frac{1}{N} \sum_{k=0}^{N-1} \frac{f(x_k)}{\rho(x_k)}$. -/
def importanceSamplingEval {d N : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, f (x k) / ρ (x k)

theorem importanceSamplingEval_def {d N : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingEval ρ x f = (1 / (N : ℝ)) * ∑ k : Fin N, f (x k) / ρ (x k) := rfl

@[simp, grind =]
theorem importanceSamplingEval_zero_samples {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin 0 → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingEval ρ y f = 0 := by simp [importanceSamplingEval_def]

section ImportanceSamplingAlgebra

variable {d N : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem importanceSamplingEval_zero : importanceSamplingEval ρ x 0 = 0 := by
  simp [importanceSamplingEval_def]

@[simp, grind =]
theorem importanceSamplingEval_add (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingEval ρ x (f + g) =
      importanceSamplingEval ρ x f + importanceSamplingEval ρ x g := by
  simp [importanceSamplingEval_def, add_div, Finset.sum_add_distrib, mul_add]

@[simp, grind =]
theorem importanceSamplingEval_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingEval ρ x (-f) = -importanceSamplingEval ρ x f := by
  simp [importanceSamplingEval_def, neg_div, mul_neg]

@[simp, grind =]
theorem importanceSamplingEval_sub (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingEval ρ x (f - g) =
      importanceSamplingEval ρ x f - importanceSamplingEval ρ x g := by
  simp [importanceSamplingEval_def, sub_div, Finset.sum_sub_distrib, mul_sub]

@[simp, grind =]
theorem importanceSamplingEval_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingEval ρ x (c • f) = c * importanceSamplingEval ρ x f := by
  simp only [importanceSamplingEval_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    ← Finset.mul_sum]; ring

end ImportanceSamplingAlgebra

/-- The importance sampling measure on $\mathbb{R}^d$ with density $\rho$ restricted to $\Omega$:
`(volume.restrict Ω).withDensity (fun y ↦ ENNReal.ofReal (ρ y))`. -/
def importanceSamplingMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict Ω).withDensity (fun y ↦ ENNReal.ofReal (ρ y))

theorem importanceSamplingMeasure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    importanceSamplingMeasure Ω ρ =
      (volume.restrict Ω).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := rfl

/-- If $\Omega$ is measurable and $\rho$ is non-negative and integrable on $\Omega$ with
$\int_\Omega \rho = 1$, then `importanceSamplingMeasure Ω ρ` is a probability measure. -/
theorem isProbabilityMeasure_importanceSamplingMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ Ω volume) (hρ_one : ∫ y in Ω, ρ y = 1) :
    IsProbabilityMeasure (importanceSamplingMeasure Ω ρ) := by
  refine ⟨?_⟩
  rw [importanceSamplingMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_restrict_of_forall_mem hΩ hρ_nonneg),
    hρ_one, ENNReal.ofReal_one]

/-- The one-point-per-stratum stratified Monte Carlo estimator across strata $(E_k)_{k=0}^{M-1}$:
$Q_{\mathrm{strat}}(E, x, f) = \sum_{k=0}^{M-1} |E_k| f(x_k)$. -/
def stratifiedMonteCarloEval {d M : ℕ} (E : Fin M → Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ k : Fin M, (volume (E k)).toReal * f (x k)

theorem stratifiedMonteCarloEval_def {d M : ℕ} (E : Fin M → Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    stratifiedMonteCarloEval E x f = ∑ k : Fin M, (volume (E k)).toReal * f (x k) := rfl

@[simp, grind =]
theorem stratifiedMonteCarloEval_zero_strata {d : ℕ}
    (E₀ : Fin 0 → Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin 0 → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    stratifiedMonteCarloEval E₀ y f = 0 := by simp [stratifiedMonteCarloEval_def]

section StratifiedAlgebra

variable {d M : ℕ} (E : Fin M → Set (EuclideanSpace ℝ (Fin d)))
  (x : Fin M → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem stratifiedMonteCarloEval_zero : stratifiedMonteCarloEval E x 0 = 0 := by
  simp [stratifiedMonteCarloEval_def]

@[simp, grind =]
theorem stratifiedMonteCarloEval_add (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    stratifiedMonteCarloEval E x (f + g) =
      stratifiedMonteCarloEval E x f + stratifiedMonteCarloEval E x g := by
  simp [stratifiedMonteCarloEval_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem stratifiedMonteCarloEval_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    stratifiedMonteCarloEval E x (-f) = -stratifiedMonteCarloEval E x f := by
  simp [stratifiedMonteCarloEval_def, mul_neg]

@[simp, grind =]
theorem stratifiedMonteCarloEval_sub (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    stratifiedMonteCarloEval E x (f - g) =
      stratifiedMonteCarloEval E x f - stratifiedMonteCarloEval E x g := by
  simp [stratifiedMonteCarloEval_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem stratifiedMonteCarloEval_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    stratifiedMonteCarloEval E x (c • f) = c * stratifiedMonteCarloEval E x f := by
  rw [stratifiedMonteCarloEval_def, stratifiedMonteCarloEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem stratifiedMonteCarloEval_const (c : ℝ) :
    stratifiedMonteCarloEval E x (fun _ ↦ c) = (∑ k : Fin M, (volume (E k)).toReal) * c := by
  rw [stratifiedMonteCarloEval_def, Finset.sum_mul]

end StratifiedAlgebra

/-! ### Independent product sample measures and coordinate moment helpers -/

/-- The $N$-fold independent uniform sample measure $\nu_\Omega^{\otimes N}$ on $(\mathbb{R}^d)^N$,
where $\nu_\Omega = |\Omega|^{-1}\lambda|_\Omega$ (`ProbabilityTheory.cond volume Ω`). -/
def mcSampleMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin N ↦ ProbabilityTheory.cond volume Ω)

theorem mcSampleMeasure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    mcSampleMeasure Ω N = Measure.pi (fun _ : Fin N ↦ ProbabilityTheory.cond volume Ω) := rfl

/-- When $0 < |\Omega| < \infty$, `mcSampleMeasure Ω N` is a probability measure. -/
theorem isProbabilityMeasure_mcSampleMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤) (N : ℕ) :
    IsProbabilityMeasure (mcSampleMeasure Ω N) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω) :=
    cond_isProbabilityMeasure_of_finite hΩ₀ hΩ_top
  rw [mcSampleMeasure_def]; infer_instance

/-- The $N$-fold independent importance-sampling product measure $\mu_\rho^{\otimes N}$ on
$(\mathbb{R}^d)^N$. -/
def isSampleMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin N ↦ importanceSamplingMeasure Ω ρ)

theorem isSampleMeasure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) :
    isSampleMeasure Ω ρ N = Measure.pi (fun _ : Fin N ↦ importanceSamplingMeasure Ω ρ) := rfl

/-- When $\rho$ is a probability density on measurable $\Omega$, `isSampleMeasure Ω ρ N` is a
probability measure. -/
theorem isProbabilityMeasure_isSampleMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ Ω volume) (hρ_one : ∫ y in Ω, ρ y = 1) (N : ℕ) :
    IsProbabilityMeasure (isSampleMeasure Ω ρ N) := by
  have : IsProbabilityMeasure (importanceSamplingMeasure Ω ρ) :=
    isProbabilityMeasure_importanceSamplingMeasure hΩ hρ_nonneg hρ_int hρ_one
  rw [isSampleMeasure_def]; infer_instance

private lemma integrable_sum_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, α i → ℝ} (hX : ∀ i, Integrable (X i) (μ i)) :
    Integrable (fun ω ↦ ∑ i, X i (ω i)) (Measure.pi μ) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hX i)

private lemma integral_sum_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, α i → ℝ} (hX : ∀ i, Integrable (X i) (μ i)) :
    ∫ ω, (∑ i, X i (ω i)) ∂Measure.pi μ = ∑ i, ∫ y, X i y ∂μ i := by
  refine (integral_finsetSum Finset.univ (f := fun i (ω : ∀ j, α j) ↦ X i (ω i)) fun i _ ↦
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hX i)).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have heval := measurePreserving_eval μ i
  exact (integral_map heval.measurable.aemeasurable
    (by rw [heval.map_eq]; exact (hX i).aestronglyMeasurable)).symm.trans (by rw [heval.map_eq])

private lemma memLp_sum_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, α i → ℝ} (hX : ∀ i, MemLp (X i) 2 (μ i)) :
    MemLp (fun ω ↦ ∑ i, X i (ω i)) 2 (Measure.pi μ) := by
  convert memLp_finsetSum' (Finset.univ : Finset ι)
    (fun i _ ↦ (hX i).comp_measurePreserving (measurePreserving_eval μ i)) using 1
  ext ω; simp

private lemma integrable_cond_volume {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0) (hg : IntegrableOn g Ω volume) :
    Integrable g (ProbabilityTheory.cond volume Ω) := by
  rw [ProbabilityTheory.cond]; exact hg.smul_measure (ENNReal.inv_ne_top.mpr hΩ₀)

private lemma integral_cond_volume {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, g y ∂ProbabilityTheory.cond volume Ω =
      (1 / (volume Ω).toReal) * ∫ y in Ω, g y := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, one_div]

private lemma memLp_cond_volume {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0)
    (hg : MemLp g 2 (volume.restrict Ω)) :
    MemLp g 2 (ProbabilityTheory.cond volume Ω) := by
  rw [ProbabilityTheory.cond]; exact hg.smul_measure (ENNReal.inv_ne_top.mpr hΩ₀)

/-! ### Moments and zero-variance optimality (`\label{thm:quad-mc-moments}`) -/

/-- For $0 < |\Omega| < \infty$ and $f \in L^1(\Omega)$, `monteCarloEval Ω · f` is integrable under
`mcSampleMeasure Ω N`. -/
theorem integrable_monteCarloEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤)
    (hf : IntegrableOn f Ω volume) :
    Integrable (fun x ↦ monteCarloEval Ω x f) (mcSampleMeasure Ω N) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω) :=
    cond_isProbabilityMeasure_of_finite hΩ₀ hΩ_top
  simp_rw [monteCarloEval_def, mcSampleMeasure_def]
  exact (integrable_sum_pi fun _ ↦ integrable_cond_volume hΩ₀ hf).const_mul _

/-- **Unbiasedness of vanilla Monte Carlo.** For $0 < |\Omega| < \infty$, $N \ge 1$, and
$f \in L^1(\Omega)$, the expectation of `monteCarloEval Ω · f` under `mcSampleMeasure Ω N`
equals $\int_\Omega f$. -/
theorem integral_monteCarloEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤)
    (hN : 0 < N) (hf : IntegrableOn f Ω volume) :
    ∫ x, monteCarloEval Ω x f ∂(mcSampleMeasure Ω N) = ∫ y in Ω, f y := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω) :=
    cond_isProbabilityMeasure_of_finite hΩ₀ hΩ_top
  have hv : (volume Ω).toReal ≠ 0 := (ENNReal.toReal_pos hΩ₀ hΩ_top).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [monteCarloEval_def, mcSampleMeasure_def]
  rw [integral_const_mul, integral_sum_pi fun _ ↦ integrable_cond_volume hΩ₀ hf]
  simp only [integral_cond_volume, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; field_simp [hv, hN0]

/-- Square-integrability of `monteCarloEval Ω · f` under `mcSampleMeasure Ω N` when
$0 < |\Omega| < \infty$ and $f \in L^2(\Omega)$. -/
theorem memLp_monteCarloEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ monteCarloEval Ω x f) 2 (mcSampleMeasure Ω N) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω) :=
    cond_isProbabilityMeasure_of_finite hΩ₀ hΩ_top
  simp_rw [monteCarloEval_def, mcSampleMeasure_def]
  exact (memLp_sum_pi fun _ ↦ memLp_cond_volume hΩ₀ hf).const_mul _

/-- **Variance of vanilla Monte Carlo.** For $0 < |\Omega| < \infty$, $N \ge 1$, and
$f \in L^2(\Omega)$,
$$\mathrm{Var}(Q_{\mathrm{MC}}(\Omega, \cdot, f))
  = \frac{|\Omega|^2}{N}\left(\frac{1}{|\Omega|}\int_\Omega f^2
      - \left(\frac{1}{|\Omega|}\int_\Omega f\right)^2\right).$$ -/
theorem variance_monteCarloEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤)
    (hN : 0 < N) (hf : MemLp f 2 (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ monteCarloEval Ω x f) (mcSampleMeasure Ω N) =
      ((volume Ω).toReal ^ 2 / (N : ℝ)) *
        ((1 / (volume Ω).toReal) * (∫ y in Ω, (f y) ^ 2) -
          ((1 / (volume Ω).toReal) * (∫ y in Ω, f y)) ^ 2) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω) :=
    cond_isProbabilityMeasure_of_finite hΩ₀ hΩ_top
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf_cond : MemLp f 2 (ProbabilityTheory.cond volume Ω) := memLp_cond_volume hΩ₀ hf
  simp_rw [monteCarloEval_def, mcSampleMeasure_def]
  rw [variance_const_mul]
  have hsum : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin N, f (x k)) =
      ∑ k : Fin N, fun x ↦ f (x k) := by ext x; simp
  rw [hsum, variance_sum_pi fun _ ↦ hf_cond, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, variance_eq_sub hf_cond]
  change ((volume Ω).toReal / (N : ℝ)) ^ 2 *
    ((N : ℝ) * ((∫ y, (f y) ^ 2 ∂ProbabilityTheory.cond volume Ω) -
      (∫ y, f y ∂ProbabilityTheory.cond volume Ω) ^ 2)) = _
  rw [integral_cond_volume, integral_cond_volume]; field_simp [hN0]

/-- Equivalent rearranged variance formula for `monteCarloEval`:
$\frac{|\Omega|}{N}\bigl(\int_\Omega f^2 - \frac{1}{|\Omega|}(\int_\Omega f)^2\bigr)$. -/
theorem variance_monteCarloEval_eq_mul_sub {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤)
    (hN : 0 < N) (hf : MemLp f 2 (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ monteCarloEval Ω x f) (mcSampleMeasure Ω N) =
      ((volume Ω).toReal / (N : ℝ)) *
        ((∫ y in Ω, (f y) ^ 2) - (1 / (volume Ω).toReal) * (∫ y in Ω, f y) ^ 2) := by
  have hv : (volume Ω).toReal ≠ 0 := (ENNReal.toReal_pos hΩ₀ hΩ_top).ne'
  rw [variance_monteCarloEval hΩ₀ hΩ_top hN hf]; field_simp [hv]

private lemma integrable_div_importanceSamplingMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_pos : ∀ y ∈ Ω, 0 < ρ y)
    (hρ_int : IntegrableOn ρ Ω volume) (hf : IntegrableOn f Ω volume) :
    Integrable (fun y ↦ f y / ρ y) (importanceSamplingMeasure Ω ρ) := by
  rw [importanceSamplingMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    hρ_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hf.congr ?_
  filter_upwards [ae_restrict_of_forall_mem hΩ hρ_pos] with y hy
  simp [ENNReal.toReal_ofReal hy.le, smul_eq_mul, mul_div_cancel₀ _ hy.ne']

private lemma integral_div_importanceSamplingMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_pos : ∀ y ∈ Ω, 0 < ρ y)
    (hρ_int : IntegrableOn ρ Ω volume) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y / ρ y ∂(importanceSamplingMeasure Ω ρ) = ∫ y in Ω, f y := by
  rw [importanceSamplingMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hρ_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_forall_mem hΩ hρ_pos] with y hy
  simp [ENNReal.toReal_ofReal hy.le, smul_eq_mul, mul_div_cancel₀ _ hy.ne']

/-- When $\rho > 0$ on measurable $\Omega$ is a probability density and $f \in L^1(\Omega)$,
`importanceSamplingEval ρ · f` is integrable under `isSampleMeasure Ω ρ N`. -/
theorem integrable_importanceSamplingEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_one : ∫ y in Ω, ρ y = 1) (hf : IntegrableOn f Ω volume) :
    Integrable (fun x ↦ importanceSamplingEval ρ x f) (isSampleMeasure Ω ρ N) := by
  have : IsProbabilityMeasure (importanceSamplingMeasure Ω ρ) :=
    isProbabilityMeasure_importanceSamplingMeasure hΩ (fun y hy ↦ (hρ_pos y hy).le) hρ_int hρ_one
  simp_rw [importanceSamplingEval_def, isSampleMeasure_def]
  exact (integrable_sum_pi fun _ ↦
    integrable_div_importanceSamplingMeasure hΩ hρ_pos hρ_int hf).const_mul _

/-- **Unbiasedness of importance sampling.** When $\rho > 0$ on measurable $\Omega$ satisfies
$\int_\Omega \rho = 1$, $N \ge 1$, and $f \in L^1(\Omega)$, the expectation of
`importanceSamplingEval ρ · f` under `isSampleMeasure Ω ρ N` equals $\int_\Omega f$. -/
theorem integral_importanceSamplingEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_one : ∫ y in Ω, ρ y = 1) (hN : 0 < N) (hf : IntegrableOn f Ω volume) :
    ∫ x, importanceSamplingEval ρ x f ∂(isSampleMeasure Ω ρ N) = ∫ y in Ω, f y := by
  have : IsProbabilityMeasure (importanceSamplingMeasure Ω ρ) :=
    isProbabilityMeasure_importanceSamplingMeasure hΩ (fun y hy ↦ (hρ_pos y hy).le) hρ_int hρ_one
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [importanceSamplingEval_def, isSampleMeasure_def]
  rw [integral_const_mul, integral_sum_pi fun _ ↦
    integrable_div_importanceSamplingMeasure hΩ hρ_pos hρ_int hf]
  simp only [integral_div_importanceSamplingMeasure hΩ hρ_pos hρ_int, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN0]

private lemma memLp_div_importanceSamplingMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hf_sq : IntegrableOn (fun y ↦ (f y) ^ 2 / ρ y) Ω volume)
    (hfm : AEStronglyMeasurable f (volume.restrict Ω)) :
    MemLp (fun y ↦ f y / ρ y) 2 (importanceSamplingMeasure Ω ρ) := by
  have hgm_vol : AEStronglyMeasurable (fun y ↦ f y / ρ y) (volume.restrict Ω) :=
    (hfm.aemeasurable.div hρ_int.aemeasurable).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun y ↦ f y / ρ y) (importanceSamplingMeasure Ω ρ) := by
    rw [importanceSamplingMeasure_def]
    exact hgm_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq hgm, importanceSamplingMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hρ_int.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hf_sq.congr ?_
  filter_upwards [ae_restrict_of_forall_mem hΩ hρ_pos] with y hy
  simp only [ENNReal.toReal_ofReal hy.le, smul_eq_mul, div_pow]
  have hne : ρ y ≠ 0 := hy.ne'; field_simp [hne]

/-- Square-integrability of `importanceSamplingEval ρ · f` under `isSampleMeasure Ω ρ N` when
$\int_\Omega f(y)^2 / \rho(y)\,\mathrm{d}y < \infty$. -/
theorem memLp_importanceSamplingEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_one : ∫ y in Ω, ρ y = 1)
    (hf_sq : IntegrableOn (fun y ↦ (f y) ^ 2 / ρ y) Ω volume)
    (hfm : AEStronglyMeasurable f (volume.restrict Ω)) :
    MemLp (fun x ↦ importanceSamplingEval ρ x f) 2 (isSampleMeasure Ω ρ N) := by
  have : IsProbabilityMeasure (importanceSamplingMeasure Ω ρ) :=
    isProbabilityMeasure_importanceSamplingMeasure hΩ (fun y hy ↦ (hρ_pos y hy).le) hρ_int hρ_one
  simp_rw [importanceSamplingEval_def, isSampleMeasure_def]
  exact (memLp_sum_pi fun _ ↦
    memLp_div_importanceSamplingMeasure hΩ hρ_pos hρ_int hf_sq hfm).const_mul _

/-- **Variance of importance sampling.** When $\rho > 0$ on measurable $\Omega$ satisfies
$\int_\Omega \rho = 1$, $N \ge 1$, and $\int_\Omega f(y)^2 / \rho(y)\,\mathrm{d}y < \infty$,
$$\mathrm{Var}(Q_{\mathrm{IS}}(\rho, \cdot, f))
  = \frac{1}{N}\left(\int_\Omega \frac{f(y)^2}{\rho(y)}\,\mathrm{d}y
      - \left(\int_\Omega f(y)\,\mathrm{d}y\right)^2\right).$$ -/
theorem variance_importanceSamplingEval {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_one : ∫ y in Ω, ρ y = 1) (hN : 0 < N)
    (hf_sq : IntegrableOn (fun y ↦ (f y) ^ 2 / ρ y) Ω volume)
    (hfm : AEStronglyMeasurable f (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ importanceSamplingEval ρ x f) (isSampleMeasure Ω ρ N) =
      (1 / (N : ℝ)) * ((∫ y in Ω, (f y) ^ 2 / ρ y) - (∫ y in Ω, f y) ^ 2) := by
  have : IsProbabilityMeasure (importanceSamplingMeasure Ω ρ) :=
    isProbabilityMeasure_importanceSamplingMeasure hΩ (fun y hy ↦ (hρ_pos y hy).le) hρ_int hρ_one
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hg2 := memLp_div_importanceSamplingMeasure hΩ hρ_pos hρ_int hf_sq hfm
  simp_rw [importanceSamplingEval_def, isSampleMeasure_def]
  rw [variance_const_mul]
  have hsum : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin N, f (x k) / ρ (x k)) =
      ∑ k : Fin N, fun x ↦ f (x k) / ρ (x k) := by ext x; simp
  rw [hsum, variance_sum_pi fun _ ↦ hg2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, variance_eq_sub hg2]
  have hsq_eq : ∫ y, ((fun z ↦ f z / ρ z) ^ 2) y ∂(importanceSamplingMeasure Ω ρ) =
      ∫ y in Ω, (f y) ^ 2 / ρ y := by
    rw [importanceSamplingMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
      hρ_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_forall_mem hΩ hρ_pos] with y hy
    simp only [Pi.pow_apply, ENNReal.toReal_ofReal hy.le, smul_eq_mul, div_pow]
    have hne : ρ y ≠ 0 := hy.ne'; field_simp [hne]
  rw [hsq_eq, integral_div_importanceSamplingMeasure hΩ hρ_pos hρ_int]; field_simp [hN0]

/-- **Proportional importance-sampling density properties.** For measurable $\Omega$ of positive
measure, $f \in L^1(\Omega)$ strictly positive on $\Omega$, and $N \ge 1$, setting
$I = \int_\Omega f$ and $\rho_\star(y) = f(y) / I$ yields $I > 0$, $\int_\Omega \rho_\star = 1$,
and $Q_{\mathrm{IS}}(\rho_\star, x, f) = I$ for `isSampleMeasure Ω ρ_star N`-almost every $x$. -/
theorem importanceSamplingEval_proportional_ae_eq {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ₀ : volume Ω ≠ 0) (hf_int : IntegrableOn f Ω volume)
    (hf_pos : ∀ y ∈ Ω, 0 < f y) (hN : 0 < N) :
    0 < (∫ y in Ω, f y) ∧
      (∫ y in Ω, f y / (∫ z in Ω, f z)) = 1 ∧
      (fun x ↦ importanceSamplingEval (fun y ↦ f y / ∫ z in Ω, f z) x f)
        =ᵐ[isSampleMeasure Ω (fun y ↦ f y / ∫ z in Ω, f z) N]
        fun _ ↦ ∫ z in Ω, f z := by
  set I : ℝ := ∫ z in Ω, f z
  have hI : 0 < I := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ fun y hy ↦ (hf_pos y hy).le) hf_int,
      inter_eq_right.mpr fun y hy ↦ (hf_pos y hy).ne']
    exact pos_iff_ne_zero.mpr hΩ₀
  have hρ_one : (∫ y in Ω, f y / I) = 1 := by rw [integral_div, div_self hI.ne']
  refine ⟨hI, hρ_one, ?_⟩
  let ρ_star : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y / I
  have : IsProbabilityMeasure (importanceSamplingMeasure Ω ρ_star) :=
    isProbabilityMeasure_importanceSamplingMeasure hΩ
      (fun y hy ↦ div_nonneg (hf_pos y hy).le hI.le) (hf_int.div_const _) hρ_one
  have hae_coord : ∀ᵐ y ∂(importanceSamplingMeasure Ω ρ_star), y ∈ Ω := by
    rw [importanceSamplingMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem hΩ)
  have hae_all : ∀ᵐ x ∂(isSampleMeasure Ω ρ_star N), ∀ k : Fin N, x k ∈ Ω := by
    rw [isSampleMeasure_def, ae_all_iff]
    exact fun _ ↦ Measure.tendsto_eval_ae_ae.eventually hae_coord
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  filter_upwards [hae_all] with x hx
  rw [importanceSamplingEval_def]
  have hterm : ∑ k : Fin N, f (x k) / ρ_star (x k) = ∑ _k : Fin N, I :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hfk : f (x k) ≠ 0 := (hf_pos (x k) (hx k)).ne'
      dsimp [ρ_star]; field_simp [hfk, hI.ne']
  rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN0]

/-- **Zero-variance optimal importance sampling.** When $f \in L^1(\Omega)$ is strictly positive on
a measurable set $\Omega$ of positive measure and $N \ge 1$, the proportional density
$\rho_\star(y) = f(y) / \int_\Omega f$ achieves zero variance:
$\mathrm{Var}(Q_{\mathrm{IS}}(\rho_\star, \cdot, f)) = 0$. -/
theorem variance_importanceSamplingEval_proportional_eq_zero {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ₀ : volume Ω ≠ 0) (hf_int : IntegrableOn f Ω volume)
    (hf_pos : ∀ y ∈ Ω, 0 < f y) (hN : 0 < N) :
    ProbabilityTheory.variance
      (fun x ↦ importanceSamplingEval (fun y ↦ f y / ∫ z in Ω, f z) x f)
      (isSampleMeasure Ω (fun y ↦ f y / ∫ z in Ω, f z) N) = 0 := by
  obtain ⟨hI, hρ_one, hae⟩ := importanceSamplingEval_proportional_ae_eq hΩ hΩ₀ hf_int hf_pos hN
  let ρ_star : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y / ∫ z in Ω, f z
  have : IsProbabilityMeasure (isSampleMeasure Ω ρ_star N) :=
    isProbabilityMeasure_isSampleMeasure hΩ
      (fun y hy ↦ div_nonneg (hf_pos y hy).le hI.le) (hf_int.div_const _) hρ_one N
  rw [variance_congr hae, variance_eq_integral aemeasurable_const]; simp

/-! ### Absence of uniform error bounds for vanilla Monte Carlo
(`\label{thm:quad-mc-no-uniform-bound}`) -/

/-- Worst-case single-point Monte Carlo integration error on $\Omega$:
$M_\Omega(f) = \sup_{x_0 \in \Omega} | |\Omega| f(x_0) - \int_\Omega f(y)\,\mathrm{d}y |$. -/
def monteCarloMaxError {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun x₀ ↦ |(volume Ω).toReal * f x₀ - ∫ y in Ω, f y|) '' Ω)

theorem monteCarloMaxError_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    monteCarloMaxError Ω f =
      sSup ((fun x₀ ↦ |(volume Ω).toReal * f x₀ - ∫ y in Ω, f y|) '' Ω) := rfl

/-- **Absence of uniform error bounds for vanilla Monte Carlo.** For every nonempty bounded open
$\Omega \subset \mathbb{R}^d$, every $N \ge 1$, every $\varepsilon > 0$, and every
$f \in C(\overline{\Omega})$, the event
$\{|Q_{\mathrm{MC}}(\Omega, x, f) - \int_\Omega f| \ge M_\Omega(f) - \varepsilon\}$
has strictly positive probability under `mcSampleMeasure Ω N`. -/
theorem monteCarloEval_large_error_prob_pos {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (closure Ω)) :
    0 < (mcSampleMeasure Ω N)
      {x | monteCarloMaxError Ω f - ε ≤ |monteCarloEval Ω x f - ∫ y in Ω, f y|} := by
  have hK_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hΩ₀ : volume Ω ≠ 0 := hΩ_open.measure_ne_zero volume hΩ_ne
  have hΩ_top : volume Ω ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK_compact.measure_lt_top).ne
  set v : ℝ := (volume Ω).toReal
  have hv_pos : 0 < v := ENNReal.toReal_pos hΩ₀ hΩ_top
  set I : ℝ := ∫ y in Ω, f y
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ |v * f z - I|
  have hh_cont : ContinuousOn h (closure Ω) :=
    ((continuousOn_const.mul hf).sub continuousOn_const).abs
  obtain ⟨z_star, hz_mem, hz_max⟩ := hK_compact.exists_isMaxOn hΩ_ne.closure hh_cont
  have hM_le : monteCarloMaxError Ω f ≤ h z_star := by
    rw [monteCarloMaxError_def]; refine csSup_le (hΩ_ne.image h) ?_
    rintro _ ⟨x₀, hx₀, rfl⟩; exact hz_max (subset_closure hx₀)
  have htol : 0 < ε / (2 * v) := div_pos hε (mul_pos zero_lt_two hv_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf z_star hz_mem) (ε / (2 * v)) htol
  set U : Set (EuclideanSpace ℝ (Fin d)) := Ω ∩ Metric.ball z_star δ
  have hU_open : IsOpen U := hΩ_open.inter Metric.isOpen_ball
  have hU_ne : U.Nonempty := by
    obtain ⟨w, hwΩ, hw_dist⟩ := Metric.mem_closure_iff.mp hz_mem δ hδ_pos
    exact ⟨w, hwΩ, Metric.mem_ball'.mpr hw_dist⟩
  have hU_cond : 0 < ProbabilityTheory.cond volume Ω U := by
    rw [ProbabilityTheory.cond_apply' hU_open.measurableSet, inter_eq_right.mpr inter_subset_left]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hΩ_top) (hU_open.measure_ne_zero volume hU_ne)
  let C : Set (Fin N → EuclideanSpace ℝ (Fin d)) := Set.univ.pi fun _ ↦ U
  have hC_pos : 0 < (mcSampleMeasure Ω N) C := by
    rw [mcSampleMeasure_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_pos hU_cond N
  refine hC_pos.trans_le (measure_mono fun x hx ↦ ?_)
  have hxU : ∀ k : Fin N, x k ∈ U := fun k ↦ hx k trivial
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiff_eq : monteCarloEval Ω x f - v * f z_star =
      (v / (N : ℝ)) * ∑ k : Fin N, (f (x k) - f z_star) := by
    rw [monteCarloEval_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; dsimp [v]; field_simp [hN0]
  have hvN_nonneg : 0 ≤ v / (N : ℝ) := div_nonneg hv_pos.le (Nat.cast_nonneg N)
  have hdiff_le : |monteCarloEval Ω x f - v * f z_star| ≤ ε / 2 := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg hvN_nonneg]
    calc
      (v / (N : ℝ)) * |∑ k : Fin N, (f (x k) - f z_star)|
        ≤ (v / (N : ℝ)) * ∑ k : Fin N, |f (x k) - f z_star| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hvN_nonneg
      _ ≤ (v / (N : ℝ)) * ∑ _k : Fin N, (ε / (2 * v)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hvN_nonneg
          rw [← Real.dist_eq]; exact (hδ (subset_closure (hxU k).1) (hxU k).2).le
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hv_pos.ne', hN0]
  have htri : h z_star ≤ |monteCarloEval Ω x f - v * f z_star| + |monteCarloEval Ω x f - I| := by
    dsimp [h]
    calc
      |v * f z_star - I|
        = |(v * f z_star - monteCarloEval Ω x f) + (monteCarloEval Ω x f - I)| := by ring_nf
      _ ≤ |v * f z_star - monteCarloEval Ω x f| + |monteCarloEval Ω x f - I| := abs_add_le _ _
      _ = |monteCarloEval Ω x f - v * f z_star| + |monteCarloEval Ω x f - I| := by
          rw [abs_sub_comm]
  change monteCarloMaxError Ω f - ε ≤ |monteCarloEval Ω x f - I|
  linarith

/-! ### Stratified Monte Carlo (`\label{thm:quad-mc-stratified-exactness}`) -/

/-- Independent product of normalized uniform measures across strata $(E_k)_{k=0}^{M-1}$. -/
def stratifiedSampleMeasure {d M : ℕ} (E : Fin M → Set (EuclideanSpace ℝ (Fin d))) :
    Measure (Fin M → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun k : Fin M ↦ ProbabilityTheory.cond volume (E k))

theorem stratifiedSampleMeasure_def {d M : ℕ} (E : Fin M → Set (EuclideanSpace ℝ (Fin d))) :
    stratifiedSampleMeasure E =
      Measure.pi (fun k : Fin M ↦ ProbabilityTheory.cond volume (E k)) := rfl

/-- When every stratum has finite positive measure, `stratifiedSampleMeasure E` is a probability
measure. -/
theorem isProbabilityMeasure_stratifiedSampleMeasure {d M : ℕ}
    {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤) :
    IsProbabilityMeasure (stratifiedSampleMeasure E) := by
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.cond volume (E k)) :=
    fun k ↦ cond_isProbabilityMeasure_of_finite (hE₀ k) (hE_top k)
  rw [stratifiedSampleMeasure_def]; infer_instance

private lemma ae_eq_of_symmDiff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (h : μ (s ∆ t) = 0) : s =ᵐ[μ] t := by
  rw [Set.symmDiff_def] at h
  exact ae_eq_set.mpr ⟨measure_mono_null subset_union_left h,
    measure_mono_null subset_union_right h⟩

private lemma setIntegral_biUnion_finset_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {E : ι → Set α} {g : α → ℝ}
    (hE_meas : ∀ k ∈ s, MeasurableSet (E k))
    (hE_disj : Set.Pairwise (s : Set ι) fun j k ↦ AEDisjoint μ (E j) (E k))
    (hg : ∀ k ∈ s, IntegrableOn g (E k) μ) :
    ∫ y in ⋃ k ∈ s, E k, g y ∂μ = ∑ k ∈ s, ∫ y in E k, g y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hE_meas hE_disj hg ⊢
    have ht_meas : MeasurableSet (⋃ k ∈ t, E k) := Finset.measurableSet_biUnion t hE_meas.2
    have ha_disj : AEDisjoint μ (E a) (⋃ k ∈ t, E k) := by
      rw [AEDisjoint, ← Finset.set_biUnion_coe, inter_iUnion₂,
        measure_biUnion_null_iff t.countable_toSet]
      exact fun k hk ↦ (hE_disj.2 k hk (ne_of_mem_of_not_mem hk hat).symm).1
    rw [setIntegral_union₀ ha_disj ht_meas.nullMeasurableSet hg.1
      (integrableOn_finset_iUnion.mpr hg.2), Finset.sum_insert hat, ih hE_meas.2 hE_disj.1 hg.2]

private lemma setIntegral_strata_sum {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_disj : Pairwise fun j k ↦ AEDisjoint volume (E j) (E k))
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0)
    (hg_each : ∀ k, IntegrableOn g (E k) volume) :
    ∫ y in Ω, g y = ∑ k : Fin M, ∫ y in E k, g y := by
  rw [setIntegral_congr_set (ae_eq_of_symmDiff_null hE_cover)]
  have huniv : (⋃ k : Fin M, E k) = ⋃ k ∈ (Finset.univ : Finset (Fin M)), E k := by simp
  rw [huniv, setIntegral_biUnion_finset_ae Finset.univ (fun k _ ↦ hE_meas k)
    (fun _ _ _ _ hjk ↦ hE_disj hjk) (fun k _ ↦ hg_each k)]

private lemma integrableOn_strata_of_cover {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0)
    (hg : IntegrableOn g Ω volume) (k : Fin M) :
    IntegrableOn g (E k) volume := by
  have hgU : IntegrableOn g (⋃ j, E j) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set (ae_eq_of_symmDiff_null hE_cover)]
  exact hgU.mono_set (subset_iUnion E k)

private lemma memLp_strata_of_cover {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0)
    (hg : MemLp g 2 (volume.restrict Ω)) (k : Fin M) :
    MemLp g 2 (volume.restrict (E k)) := by
  have hgU : MemLp g 2 (volume.restrict (⋃ j, E j)) := by
    rwa [← Measure.restrict_congr_set (ae_eq_of_symmDiff_null hE_cover)]
  exact hgU.mono_measure (Measure.restrict_mono (subset_iUnion E k) le_rfl)

/-- Integrability of `stratifiedMonteCarloEval E · f` under `stratifiedSampleMeasure E` for
$f \in L^1(\Omega)$. -/
theorem integrable_stratifiedMonteCarloEval {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0) (hf : IntegrableOn f Ω volume) :
    Integrable (fun x ↦ stratifiedMonteCarloEval E x f) (stratifiedSampleMeasure E) := by
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.cond volume (E k)) :=
    fun k ↦ cond_isProbabilityMeasure_of_finite (hE₀ k) (hE_top k)
  simp_rw [stratifiedMonteCarloEval_def, stratifiedSampleMeasure_def]
  exact integrable_sum_pi fun k ↦
    (integrable_cond_volume (hE₀ k) (integrableOn_strata_of_cover hE_cover hf k)).const_mul _

/-- **Unbiasedness of stratified Monte Carlo.** When $(E_k)_{k=0}^{M-1}$ are measurable, pairwise
a.e.-disjoint strata of finite positive measure covering $\Omega$ up to a null set, and
$f \in L^1(\Omega)$, the expectation of `stratifiedMonteCarloEval E · f` under
`stratifiedSampleMeasure E` equals $\int_\Omega f$. -/
theorem integral_stratifiedMonteCarloEval {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_disj : Pairwise fun j k ↦ AEDisjoint volume (E j) (E k))
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0) (hf : IntegrableOn f Ω volume) :
    ∫ x, stratifiedMonteCarloEval E x f ∂(stratifiedSampleMeasure E) = ∫ y in Ω, f y := by
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.cond volume (E k)) :=
    fun k ↦ cond_isProbabilityMeasure_of_finite (hE₀ k) (hE_top k)
  have hf_each := integrableOn_strata_of_cover hE_cover hf
  simp_rw [stratifiedMonteCarloEval_def, stratifiedSampleMeasure_def]
  rw [integral_sum_pi fun k ↦ (integrable_cond_volume (hE₀ k) (hf_each k)).const_mul _,
    setIntegral_strata_sum hE_meas hE_disj hE_cover hf_each]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvk : (volume (E k)).toReal ≠ 0 := (ENNReal.toReal_pos (hE₀ k) (hE_top k)).ne'
  rw [integral_const_mul, integral_cond_volume]; field_simp [hvk]

/-- Square-integrability of `stratifiedMonteCarloEval E · f` under `stratifiedSampleMeasure E` for
$f \in L^2(\Omega)$. -/
theorem memLp_stratifiedMonteCarloEval {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0) (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ stratifiedMonteCarloEval E x f) 2 (stratifiedSampleMeasure E) := by
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.cond volume (E k)) :=
    fun k ↦ cond_isProbabilityMeasure_of_finite (hE₀ k) (hE_top k)
  simp_rw [stratifiedMonteCarloEval_def, stratifiedSampleMeasure_def]
  exact memLp_sum_pi fun k ↦
    (memLp_cond_volume (hE₀ k) (memLp_strata_of_cover hE_cover hf k)).const_mul _

/-- **Variance of stratified Monte Carlo.** For $f \in L^2(\Omega)$ and a finite positive-measure
partition $(E_k)_{k=0}^{M-1}$ of $\Omega$ up to a null set,
$$\mathrm{Var}(Q_{\mathrm{strat}}(E, \cdot, f))
  = \sum_{k=0}^{M-1} |E_k|\left(\int_{E_k} f(y)^2\,\mathrm{d}y
      - \frac{1}{|E_k|}\left(\int_{E_k} f(y)\,\mathrm{d}y\right)^2\right).$$ -/
theorem variance_stratifiedMonteCarloEval {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0) (hf : MemLp f 2 (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ stratifiedMonteCarloEval E x f)
        (stratifiedSampleMeasure E) =
      ∑ k : Fin M, (volume (E k)).toReal *
        ((∫ y in E k, (f y) ^ 2) - (1 / (volume (E k)).toReal) * (∫ y in E k, f y) ^ 2) := by
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.cond volume (E k)) :=
    fun k ↦ cond_isProbabilityMeasure_of_finite (hE₀ k) (hE_top k)
  have hf_cond : ∀ k, MemLp f 2 (ProbabilityTheory.cond volume (E k)) :=
    fun k ↦ memLp_cond_volume (hE₀ k) (memLp_strata_of_cover hE_cover hf k)
  simp_rw [stratifiedMonteCarloEval_def, stratifiedSampleMeasure_def]
  have hsum : (fun x : Fin M → EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin M, (volume (E k)).toReal * f (x k)) =
      ∑ k : Fin M, fun x ↦ (volume (E k)).toReal * f (x k) := by ext x; simp
  rw [hsum, variance_sum_pi fun k ↦ (hf_cond k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvk : (volume (E k)).toReal ≠ 0 := (ENNReal.toReal_pos (hE₀ k) (hE_top k)).ne'
  rw [variance_const_mul, variance_eq_sub (hf_cond k)]
  change (volume (E k)).toReal ^ 2 *
    ((∫ y, (f y) ^ 2 ∂ProbabilityTheory.cond volume (E k)) -
      (∫ y, f y ∂ProbabilityTheory.cond volume (E k)) ^ 2) = _
  rw [integral_cond_volume, integral_cond_volume]; field_simp [hvk]

/-- **Deterministic exactness of stratified Monte Carlo on piecewise-constant functions.** If
$f(y) = c_k$ for all $y \in E_k$ across a finite-measure a.e. partition $(E_k)_{k=0}^{M-1}$ of
$\Omega$, then for every tuple $x \in \prod_k E_k$,
$Q_{\mathrm{strat}}(E, x, f) = \sum_k c_k |E_k| = \int_\Omega f$. -/
theorem stratifiedMonteCarloEval_piecewiseConst {d M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {x : Fin M → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : Fin M → ℝ}
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_disj : Pairwise fun j k ↦ AEDisjoint volume (E j) (E k))
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0)
    (hc : ∀ k, ∀ y ∈ E k, f y = c k) (hx : ∀ k, x k ∈ E k) :
    stratifiedMonteCarloEval E x f = ∑ k : Fin M, c k * (volume (E k)).toReal ∧
      stratifiedMonteCarloEval E x f = ∫ y in Ω, f y := by
  have heval : stratifiedMonteCarloEval E x f = ∑ k : Fin M, c k * (volume (E k)).toReal := by
    rw [stratifiedMonteCarloEval_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k (x k) (hx k), mul_comm]
  refine ⟨heval, ?_⟩
  have hf_each : ∀ k, IntegrableOn f (E k) volume := fun k ↦ by
    have : Fact (volume (E k) < ⊤) := ⟨(hE_top k).lt_top⟩
    exact (integrable_const (c k)).congr
      ((ae_restrict_iff' (hE_meas k)).mpr (Eventually.of_forall fun y hy ↦ (hc k y hy).symm))
  rw [heval, setIntegral_strata_sum hE_meas hE_disj hE_cover hf_each]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_congr_fun (hE_meas k) (hc k), setIntegral_const, Measure.real, smul_eq_mul,
    mul_comm]

/-- **Zero variance of stratified Monte Carlo on piecewise-constant functions.** If $f(y) = c_k$
for all $y \in E_k$ and each stratum $E_k$ is measurable with $0 < |E_k| < \infty$, then
`stratifiedMonteCarloEval E · f` has zero variance under `stratifiedSampleMeasure E`. -/
theorem variance_stratifiedMonteCarloEval_piecewiseConst {d M : ℕ}
    {E : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : Fin M → ℝ}
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hc : ∀ k, ∀ y ∈ E k, f y = c k) :
    ProbabilityTheory.variance (fun x ↦ stratifiedMonteCarloEval E x f)
      (stratifiedSampleMeasure E) = 0 := by
  have : IsProbabilityMeasure (stratifiedSampleMeasure E) :=
    isProbabilityMeasure_stratifiedSampleMeasure hE₀ hE_top
  have hae_all : ∀ᵐ x ∂(stratifiedSampleMeasure E), ∀ k : Fin M, x k ∈ E k := by
    rw [stratifiedSampleMeasure_def, ae_all_iff]
    exact fun k ↦ Measure.tendsto_eval_ae_ae.eventually (ae_cond_mem (hE_meas k))
  have hae_const : (fun x ↦ stratifiedMonteCarloEval E x f) =ᵐ[stratifiedSampleMeasure E]
      fun _ ↦ ∑ k : Fin M, c k * (volume (E k)).toReal := by
    filter_upwards [hae_all] with x hx
    rw [stratifiedMonteCarloEval_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k (x k) (hx k), mul_comm]
  rw [variance_congr hae_const, variance_eq_integral aemeasurable_const]; simp

/-! ### Concrete one-dimensional witnesses and benchmarks -/

private def euclidOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euclidOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclidOneEquiv x = x 0 := by simp [euclidOneEquiv]

private lemma volume_preserving_euclidOneEquiv :
    MeasurePreserving euclidOneEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- Open interval $(a, b) \subset \mathbb{R}^1$ realized inside `EuclideanSpace ℝ (Fin 1)`. -/
def euclidIoo (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Ioo a b}

theorem euclidIoo_def (a b : ℝ) :
    euclidIoo a b = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo a b} := rfl

private lemma euclidIoo_eq_preimage (a b : ℝ) :
    euclidIoo a b = euclidOneEquiv ⁻¹' Set.Ioo a b := by
  ext x; simp [euclidIoo_def, euclidOneEquiv_apply]

/-- `euclidIoo a b` is Borel measurable. -/
theorem measurableSet_euclidIoo (a b : ℝ) : MeasurableSet (euclidIoo a b) := by
  rw [euclidIoo_eq_preimage]; exact euclidOneEquiv.measurable measurableSet_Ioo

/-- `euclidIoo a b` is open in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isOpen_euclidIoo (a b : ℝ) : IsOpen (euclidIoo a b) :=
  isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

@[simp, grind =]
theorem volume_euclidIoo (a b : ℝ) :
    volume (euclidIoo a b) = ENNReal.ofReal (b - a) := by
  rw [euclidIoo_eq_preimage,
    volume_preserving_euclidOneEquiv.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

private lemma setIntegral_euclidIoo {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in euclidIoo a b, g (x 0)) = ∫ t in a..b, g t := by
  simp_rw [← euclidOneEquiv_apply, euclidIoo_eq_preimage]
  rw [volume_preserving_euclidOneEquiv.setIntegral_preimage_emb
    euclidOneEquiv.measurableEmbedding, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma continuous_coord0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma integrableOn_cont_euclidIoo {a b : ℝ} {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : Continuous g) : IntegrableOn g (euclidIoo a b) volume := by
  rcases le_or_gt b a with hba | hab
  · have hemp : euclidIoo a b = ∅ := by
      ext x; simp [euclidIoo_def, Set.Ioo_eq_empty (not_lt.mpr hba)]
    simp [hemp]
  · have hsub : euclidIoo a b ⊆ Metric.closedBall 0 (max |a| |b|) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simpa [Real.sqrt_sq_eq_abs] using abs_le_max_abs_abs hx.1.le hx.2.le
    exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

private lemma memLp_two_cont_euclidIoo {a b : ℝ} {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : Continuous g) : MemLp g 2 (volume.restrict (euclidIoo a b)) :=
  (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (integrableOn_cont_euclidIoo (hg.pow 2))

/-- Unbiasedness benchmark on $(0, 1) \subset \mathbb{R}^1$: for $f(x) = x_0$ and $N \ge 1$,
$\mathbb{E}[Q_{\mathrm{MC}}((0, 1), \cdot, f)] = 1 / 2$. -/
theorem integral_monteCarloEval_coord_unitIoo {N : ℕ} (hN : 0 < N) :
    ∫ x, monteCarloEval (euclidIoo 0 1) x (fun y ↦ y 0)
      ∂(mcSampleMeasure (euclidIoo 0 1) N) = 1 / 2 := by
  have hvol : volume (euclidIoo 0 1) = 1 := by norm_num [volume_euclidIoo]
  rw [integral_monteCarloEval (by simp [hvol]) (by simp [hvol]) hN
    (integrableOn_cont_euclidIoo continuous_coord0),
    setIntegral_euclidIoo zero_le_one (fun t : ℝ ↦ t), integral_id]; norm_num

/-- **Positive-variance Monte Carlo benchmark on $(0, 1)$.** For $f(x) = x_0$ on $(0, 1)$ and
$N \ge 1$, the vanilla Monte Carlo variance equals $1 / (12 N) > 0$. -/
theorem variance_monteCarloEval_coord_unitIoo {N : ℕ} (hN : 0 < N) :
    ProbabilityTheory.variance
        (fun x ↦ monteCarloEval (euclidIoo 0 1) x (fun y ↦ y 0))
        (mcSampleMeasure (euclidIoo 0 1) N) = 1 / (12 * (N : ℝ)) ∧
      0 < ProbabilityTheory.variance
        (fun x ↦ monteCarloEval (euclidIoo 0 1) x (fun y ↦ y 0))
        (mcSampleMeasure (euclidIoo 0 1) N) := by
  have hvol : volume (euclidIoo 0 1) = 1 := by norm_num [volume_euclidIoo]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvar : ProbabilityTheory.variance
      (fun x ↦ monteCarloEval (euclidIoo 0 1) x (fun y ↦ y 0))
      (mcSampleMeasure (euclidIoo 0 1) N) = 1 / (12 * (N : ℝ)) := by
    rw [variance_monteCarloEval (by simp [hvol]) (by simp [hvol]) hN
      (memLp_two_cont_euclidIoo continuous_coord0), hvol, ENNReal.toReal_one,
      setIntegral_euclidIoo zero_le_one (fun t : ℝ ↦ t ^ 2),
      setIntegral_euclidIoo zero_le_one (fun t : ℝ ↦ t), integral_pow, integral_id]
    field_simp [hN0]; ring
  exact ⟨hvar, hvar ▸ by positivity⟩

/-- **Non-unit-domain variance scaling benchmark on $(0, 2)$.** For $f(x) = x_0$ on $(0, 2)$ and
$N \ge 1$, the vanilla Monte Carlo variance equals $4 / (3 N)$, confirming the $|\Omega|^2 / N$
prefactor and refuting an un-squared $|\Omega| / N$ prefactor (which gives $2 / (3 N)$). -/
theorem variance_monteCarloEval_coord_twoIoo {N : ℕ} (hN : 0 < N) :
    ProbabilityTheory.variance
        (fun x ↦ monteCarloEval (euclidIoo 0 2) x (fun y ↦ y 0))
        (mcSampleMeasure (euclidIoo 0 2) N) = 4 / (3 * (N : ℝ)) ∧
      ProbabilityTheory.variance
        (fun x ↦ monteCarloEval (euclidIoo 0 2) x (fun y ↦ y 0))
        (mcSampleMeasure (euclidIoo 0 2) N) ≠
        ((volume (euclidIoo 0 2)).toReal / (N : ℝ)) *
          ((1 / (volume (euclidIoo 0 2)).toReal) * (∫ y in euclidIoo 0 2, (y 0) ^ 2) -
            ((1 / (volume (euclidIoo 0 2)).toReal) * (∫ y in euclidIoo 0 2, y 0)) ^ 2) := by
  have hvol : volume (euclidIoo 0 2) = ENNReal.ofReal 2 := by simp [volume_euclidIoo]
  have htoReal : (volume (euclidIoo 0 2)).toReal = 2 := by norm_num [hvol]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hint1 : (∫ y in euclidIoo 0 2, y 0) = 2 := by
    rw [setIntegral_euclidIoo (by norm_num : (0 : ℝ) ≤ 2) (fun t : ℝ ↦ t), integral_id]; norm_num
  have hint2 : (∫ y in euclidIoo 0 2, (y 0) ^ 2) = 8 / 3 := by
    rw [setIntegral_euclidIoo (by norm_num : (0 : ℝ) ≤ 2) (fun t : ℝ ↦ t ^ 2), integral_pow]
    norm_num
  have hvar : ProbabilityTheory.variance
      (fun x ↦ monteCarloEval (euclidIoo 0 2) x (fun y ↦ y 0))
      (mcSampleMeasure (euclidIoo 0 2) N) = 4 / (3 * (N : ℝ)) := by
    rw [variance_monteCarloEval (by simp [hvol]) (by simp [hvol]) hN
      (memLp_two_cont_euclidIoo continuous_coord0), htoReal, hint1, hint2]
    field_simp [hN0]; ring
  refine ⟨hvar, fun heq ↦ ?_⟩
  rw [hvar, htoReal, hint1, hint2] at heq
  have hbad : (4 : ℝ) / (3 * (N : ℝ)) = 2 / (3 * (N : ℝ)) :=
    heq.trans (by field_simp [hN0]; ring)
  have : (4 : ℝ) = 2 := by field_simp [hN0] at hbad; linarith
  norm_num at this

/-- **Zero-variance proportional importance-sampling benchmark on $(0, 1)$.** For $f(x) = x_0$ on
$(0, 1)$ and $N \ge 1$, the proportional density $\rho(x) = 2 x_0$ integrates to $1$ on $(0, 1)$,
is unbiased with mean $1 / 2$, and achieves zero variance. -/
theorem variance_importanceSamplingEval_two_coord_unitIoo {N : ℕ} (hN : 0 < N) :
    (∫ x, importanceSamplingEval (fun y ↦ 2 * y 0) x (fun y ↦ y 0)
        ∂(isSampleMeasure (euclidIoo 0 1) (fun y ↦ 2 * y 0) N) = 1 / 2) ∧
      ProbabilityTheory.variance
        (fun x ↦ importanceSamplingEval (fun y ↦ 2 * y 0) x (fun y ↦ y 0))
        (isSampleMeasure (euclidIoo 0 1) (fun y ↦ 2 * y 0) N) = 0 := by
  have hΩ : MeasurableSet (euclidIoo 0 1) := measurableSet_euclidIoo 0 1
  have hvol : volume (euclidIoo 0 1) = 1 := by norm_num [volume_euclidIoo]
  have hf_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (euclidIoo 0 1) volume :=
    integrableOn_cont_euclidIoo continuous_coord0
  have hf_pos : ∀ y ∈ euclidIoo 0 1, 0 < y 0 := fun _ hy ↦ hy.1
  have hI : (∫ z in euclidIoo 0 1, z 0) = 1 / 2 := by
    rw [setIntegral_euclidIoo zero_le_one (fun t : ℝ ↦ t), integral_id]; norm_num
  have hρ_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / ∫ z in euclidIoo 0 1, z 0) =
      fun y ↦ 2 * y 0 := by ext y; rw [hI]; ring
  have hρ_one : (∫ y in euclidIoo 0 1, 2 * y 0) = 1 := by
    rw [← hρ_eq, integral_div, hI]; norm_num
  refine ⟨?_, hρ_eq ▸ variance_importanceSamplingEval_proportional_eq_zero hΩ
    (by simp [hvol]) hf_int hf_pos hN⟩
  rw [integral_importanceSamplingEval hΩ (fun y hy ↦ mul_pos zero_lt_two (hf_pos y hy))
    (hf_int.const_mul 2) hρ_one hN hf_int, hI]

/-- Two-stratum partition of $(0, 1) \subset \mathbb{R}^1$ into $(0, 1/2)$ and $(1/2, 1)$. -/
def unitTwoStrata : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  ![euclidIoo 0 (1 / 2), euclidIoo (1 / 2) 1]

theorem unitTwoStrata_def :
    unitTwoStrata = ![euclidIoo 0 (1 / 2), euclidIoo (1 / 2) 1] := rfl

/-- **Two-stratum piecewise-constant exactness benchmark on $(0, 1)$.** Any function $f$ taking
constant values $c_0$ on $(0, 1/2)$ and $c_1$ on $(1/2, 1)$ is integrated with zero deterministic
error and zero variance by `stratifiedMonteCarloEval unitTwoStrata`. -/
theorem stratifiedMonteCarloEval_twoStrata_piecewiseConst
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (c : Fin 2 → ℝ)
    (hc : ∀ k : Fin 2, ∀ y ∈ unitTwoStrata k, f y = c k)
    {x : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hx : ∀ k : Fin 2, x k ∈ unitTwoStrata k) :
    stratifiedMonteCarloEval unitTwoStrata x f = (c 0 + c 1) / 2 ∧
      stratifiedMonteCarloEval unitTwoStrata x f = ∫ y in euclidIoo 0 1, f y ∧
      ProbabilityTheory.variance (fun z ↦ stratifiedMonteCarloEval unitTwoStrata z f)
        (stratifiedSampleMeasure unitTwoStrata) = 0 := by
  have hE_meas : ∀ k : Fin 2, MeasurableSet (unitTwoStrata k) := fun k ↦ by
    fin_cases k <;> exact measurableSet_euclidIoo _ _
  have hE₀ : ∀ k : Fin 2, volume (unitTwoStrata k) ≠ 0 := fun k ↦ by
    fin_cases k <;> norm_num [unitTwoStrata, volume_euclidIoo]
  have hE_top : ∀ k : Fin 2, volume (unitTwoStrata k) ≠ ⊤ := fun k ↦ by
    fin_cases k <;> simp [unitTwoStrata, volume_euclidIoo]
  have hdisj_sets : Disjoint (euclidIoo 0 (1 / 2)) (euclidIoo (1 / 2) 1) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ lt_asymm hy1.2 hy2.1
  have hE_disj : Pairwise fun j k ↦ AEDisjoint volume (unitTwoStrata j) (unitTwoStrata k) := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hdisj_sets.aedisjoint
    · exact hdisj_sets.symm.aedisjoint
    · exact absurd rfl hjk
  have hE_cover : volume (symmDiff (euclidIoo 0 1) (⋃ k : Fin 2, unitTwoStrata k)) = 0 := by
    have hunion : (⋃ k : Fin 2, unitTwoStrata k) =
        euclidIoo 0 (1 / 2) ∪ euclidIoo (1 / 2) 1 := by
      ext z; simp [Fin.exists_fin_two, unitTwoStrata]
    have hsub : symmDiff (euclidIoo 0 1) (⋃ k : Fin 2, unitTwoStrata k) ⊆
        euclidOneEquiv ⁻¹' {(1 / 2 : ℝ)} := by
      rw [hunion, Set.symmDiff_def]
      intro y hy
      rw [Set.mem_preimage, Set.mem_singleton_iff, euclidOneEquiv_apply]
      rcases hy with ⟨⟨hy0, hy1⟩, hnot⟩ | ⟨⟨hy0, hyh⟩ | ⟨hyh, hy1⟩, hnot⟩
      · have hle : ¬y 0 < 1 / 2 := fun hlt ↦ hnot (Or.inl ⟨hy0, hlt⟩)
        have hge : ¬1 / 2 < y 0 := fun hgt ↦ hnot (Or.inr ⟨hgt, hy1⟩)
        linarith
      · exact False.elim (hnot ⟨hy0, by linarith⟩)
      · exact False.elim (hnot ⟨by linarith, hy1⟩)
    refine measure_mono_null hsub ?_
    rw [volume_preserving_euclidOneEquiv.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet, Real.volume_singleton]
  obtain ⟨hsum, hint⟩ :=
    stratifiedMonteCarloEval_piecewiseConst hE_meas hE_top hE_disj hE_cover hc hx
  have hsum_val : ∑ k : Fin 2, c k * (volume (unitTwoStrata k)).toReal = (c 0 + c 1) / 2 := by
    rw [Fin.sum_univ_two]
    simp only [unitTwoStrata, Matrix.cons_val_zero, Matrix.cons_val_one, volume_euclidIoo]
    norm_num; ring
  exact ⟨hsum.trans hsum_val, hint,
    variance_stratifiedMonteCarloEval_piecewiseConst hE_meas hE₀ hE_top hc⟩

end Quadrature
