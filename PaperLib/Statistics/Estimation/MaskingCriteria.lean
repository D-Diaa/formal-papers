/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import PaperLib.Statistics.Estimation.ImputationModel
public import PaperLib.Statistics.Estimation.MonotoneImputation
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Nonparametric.KernelDensity

/-!
# Masking Criteria for Evaluating and Learning Imputation Models

Unified measure-theoretic and finite-sample formulation of masking-based evaluation and learning
criteria for out-of-sample imputation models under standard Lean axioms:

- **Naive Mask-One-Out (MOO) & Variable-Wise MOO**: observation-level realized and kernel-integrated
  masking losses, sample risk $\hat{\mathcal{E}}_n(q)$, population risk $\mathcal{E}(q)$, and
  variable-wise risk $\hat{\mathcal{E}}_{j, n}(q)$.
- **Mask-K-Out (MKO) & Mask-All-Out (MAO)**: bounded-cardinality multi-coordinate masking loss
  and risk $\hat{\mathcal{E}}_{K, n}(q)$ and $\mathcal{E}_K(q)$.
- **Masking with Rank Transformation (MOORT)**: empirical rank transformation
  $\hat{G}(X_{ij})$, rank empirical distribution $\hat{H}$, uniform $[0, 1]$ reference measure
  (`ProbabilityTheory.unitUniformMeasure`), overall and variable-wise Kolmogorov--Smirnov /
  distributional MOORT risks.
- **Masking with Energy Distance (MOOEN)**: negatively oriented population energy-score masking risk
  via `ProbabilityTheory.energyScore`, and unbiased two-sample Monte Carlo estimator with $M(M-1)$
  normalization.
- **Masking Likelihood, BIC, Monotone MOOBL, MAO, and Monte Carlo KDE Likelihood**: MOO
  log-likelihood $\ell_n$, population log-likelihood $\bar{\ell}$, BIC criterion, monotone
  blocking likelihood $\bar{\ell}_{\mathrm{MOOBL}}$, subset MAO likelihood, and 1D kernel density
  Monte Carlo approximation reusing `ProbabilityTheory.parzenRosenblattKDE`.

## Main definitions

- `Statistics.empiricalMOOObservationLoss`, `Statistics.empiricalMOORisk`,
  `Statistics.variablewiseEmpiricalMOORisk`: naive and variable-wise empirical MOO losses and risks.
- `Statistics.empiricalMKOObservationLoss`, `Statistics.empiricalMKORisk`,
  `Statistics.expectedMOOObservationLoss`, `Statistics.populationMOORisk`,
  `Statistics.expectedMKOObservationLoss`, `Statistics.populationMKORisk`: MOO and MKO losses and
  risks.
- `Statistics.moortRank`, `Statistics.moortDistributionRisk`, `Statistics.moortKSRisk`,
  `Statistics.variablewiseMOORTRisk`: rank-transformation distributional criteria built on
  `ProbabilityTheory.empiricalCdfOfFintype`, `ProbabilityTheory.kolmogorovSmirnovDist`, and
  `ProbabilityTheory.unitUniformMeasure`.
- `Statistics.populationMOOENLoss`, `Statistics.populationMOOENRisk`,
  `Statistics.mcUnbiasedEnergyLoss`, `Statistics.empiricalMOOENRisk`: energy-distance masking
  criteria reusing `ProbabilityTheory.energyScore`.
- `Statistics.mooObsLogLik`, `Statistics.mooSampleLogLik`, `Statistics.mooPopLogLik`,
  `Statistics.mooBIC`, `Statistics.mooblObsLogLik`, `Statistics.mooblPopLogLik`,
  `Statistics.mkoSubsetObsLogLik`, `Statistics.mkoSubsetPopLogLik`, `Statistics.mcKdeMOOLogLik`:
  likelihood-based masking learning and selection criteria.

## Main results

- `Statistics.empiricalMOOObservationLoss_empty`,
  `Statistics.empiricalMOOObservationLoss_singleton`, `Statistics.empiricalMOORisk_empty`,
  `Statistics.variablewiseEmpiricalMOORisk_empty`, `Statistics.empiricalMKOObservationLoss_zero`,
  `Statistics.empiricalMKORisk_empty`, `Statistics.expectedMOOObservationLoss_empty`,
  `Statistics.populationMOORisk_zero`, `Statistics.expectedMKOObservationLoss_zero`,
  `Statistics.populationMKORisk_zero`: boundary evaluations for empty patterns, zero mask budgets,
  and zero measures.
- `Statistics.moortRank_nonneg`, `Statistics.moortRank_le_one`: unit-interval bounds for the
  normalized empirical rank transformation.
- `Statistics.populationMOOENRisk_zero`, `Statistics.empiricalMOOENRisk_empty`,
  `Statistics.mooObsLogLik_empty`, `Statistics.mooSampleLogLik_empty`,
  `Statistics.mooPopLogLik_zero`, `Statistics.mooblObsLogLik_empty`,
  `Statistics.mooblPopLogLik_zero`, `Statistics.mkoSubsetObsLogLik_zero`,
  `Statistics.mkoSubsetPopLogLik_zero`, `Statistics.mcKdeMOOLogLik_empty`: boundary evaluations
  for energy-distance and likelihood masking criteria.

## References

- R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 2nd ed., Wiley,
  2002, `doi:10.1002/9781119013563`.
- T. Gneiting, *Making and Evaluating Point Forecasts*, J. Amer. Statist. Assoc. 106 (2011),
  no. 494, 746–762, `doi:10.1198/jasa.2011.r10138`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statistics

/-! ### Naive MOO, Variable-Wise MOO, and MKO Losses and Risks -/

section MOOMKORisk

variable {Ω κ ι : Type*} {α : ι → Type*}

/-- Observation-level realized naive MOO loss $\sum_{j \in r} L_j(x_j, \hat{x}_j)$ comparing
observed coordinates `x j` against imputed predictions `xHat j`. -/
@[expose] def empiricalMOOObservationLoss (L : ∀ j : ι, α j → α j → ℝ)
    (r : Finset ι) (x xHat : ∀ i, α i) : ℝ :=
  ∑ j ∈ r, L j (x j) (xHat j)

/-- Definitional unfolding of `Statistics.empiricalMOOObservationLoss`. -/
lemma empiricalMOOObservationLoss_def (L : ∀ j : ι, α j → α j → ℝ)
    (r : Finset ι) (x xHat : ∀ i, α i) :
    empiricalMOOObservationLoss L r x xHat = ∑ j ∈ r, L j (x j) (xHat j) := by rfl

@[simp]
lemma empiricalMOOObservationLoss_empty (L : ∀ j : ι, α j → α j → ℝ) (x xHat : ∀ i, α i) :
    empiricalMOOObservationLoss L ∅ x xHat = 0 := by
  simp [empiricalMOOObservationLoss_def]

@[simp]
lemma empiricalMOOObservationLoss_singleton (L : ∀ j : ι, α j → α j → ℝ) (j : ι)
    (x xHat : ∀ i, α i) :
    empiricalMOOObservationLoss L {j} x xHat = L j (x j) (xHat j) := by
  simp [empiricalMOOObservationLoss_def]

/-- Sample naive MOO empirical risk
$|s|^{-1} \sum_{i \in s} \sum_{j \in R_i} L_j(X_{ij}, \hat{X}_{ij})$ across a finite sample `s`
(returning `0` when `s = ∅`). -/
@[expose] noncomputable def empiricalMOORisk (L : ∀ j : ι, α j → α j → ℝ) (s : Finset κ)
    (R : κ → Finset ι) (X XHat : κ → ∀ i, α i) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, empiricalMOOObservationLoss L (R i) (X i) (XHat i)

/-- Definitional unfolding of `Statistics.empiricalMOORisk`. -/
lemma empiricalMOORisk_def (L : ∀ j : ι, α j → α j → ℝ) (s : Finset κ)
    (R : κ → Finset ι) (X XHat : κ → ∀ i, α i) :
    empiricalMOORisk L s R X XHat =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, empiricalMOOObservationLoss L (R i) (X i) (XHat i) := by rfl

@[simp]
lemma empiricalMOORisk_empty (L : ∀ j : ι, α j → α j → ℝ)
    (R : κ → Finset ι) (X XHat : κ → ∀ i, α i) :
    empiricalMOORisk L ∅ R X XHat = 0 := by
  simp [empiricalMOORisk_def]

/-- Variable-wise empirical MOO risk
$|s|^{-1} \sum_{i \in s, j \in R_i} L_j(X_{ij}, \hat{X}_{ij})$ for coordinate `j`, normalized by
the total sample size `s.card`. -/
@[expose] noncomputable def variablewiseEmpiricalMOORisk [DecidableEq ι]
    (L : ∀ j : ι, α j → α j → ℝ) (s : Finset κ) (R : κ → Finset ι) (X XHat : κ → ∀ i, α i)
    (j : ι) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s.filter (fun i ↦ j ∈ R i), L j (X i j) (XHat i j)

/-- Definitional unfolding of `Statistics.variablewiseEmpiricalMOORisk`. -/
lemma variablewiseEmpiricalMOORisk_def [DecidableEq ι] (L : ∀ j : ι, α j → α j → ℝ)
    (s : Finset κ) (R : κ → Finset ι) (X XHat : κ → ∀ i, α i) (j : ι) :
    variablewiseEmpiricalMOORisk L s R X XHat j =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s.filter (fun i ↦ j ∈ R i), L j (X i j) (XHat i j) := by rfl

@[simp]
lemma variablewiseEmpiricalMOORisk_empty [DecidableEq ι] (L : ∀ j : ι, α j → α j → ℝ)
    (R : κ → Finset ι) (X XHat : κ → ∀ i, α i) (j : ι) :
    variablewiseEmpiricalMOORisk L ∅ R X XHat j = 0 := by
  simp [variablewiseEmpiricalMOORisk_def]

/-- Observation-level realized MKO loss summing `L_j(x_j, \hat{x}_{m, j})` across all nonempty
masked sub-patterns `m ∈ subpatternMasks r K`. -/
@[expose] def empiricalMKOObservationLoss (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (r : Finset ι) (x : ∀ i, α i) (xHat : Finset ι → ∀ i, α i) : ℝ :=
  ∑ m ∈ subpatternMasks r K, ∑ j ∈ m, L j (x j) (xHat m j)

/-- Definitional unfolding of `Statistics.empiricalMKOObservationLoss`. -/
lemma empiricalMKOObservationLoss_def (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (r : Finset ι) (x : ∀ i, α i) (xHat : Finset ι → ∀ i, α i) :
    empiricalMKOObservationLoss L K r x xHat =
      ∑ m ∈ subpatternMasks r K, ∑ j ∈ m, L j (x j) (xHat m j) := by rfl

@[simp]
lemma empiricalMKOObservationLoss_zero (L : ∀ j : ι, α j → α j → ℝ)
    (r : Finset ι) (x : ∀ i, α i) (xHat : Finset ι → ∀ i, α i) :
    empiricalMKOObservationLoss L 0 r x xHat = 0 := by
  simp [empiricalMKOObservationLoss_def]

/-- Sample MKO empirical risk $|s|^{-1} \sum_{i \in s} L_K(X_i, \hat{X}_i)$ across a finite
sample `s`. -/
@[expose] noncomputable def empiricalMKORisk (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (s : Finset κ) (R : κ → Finset ι) (X : κ → ∀ i, α i)
    (XHat : κ → Finset ι → ∀ i, α i) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, empiricalMKOObservationLoss L K (R i) (X i) (XHat i)

/-- Definitional unfolding of `Statistics.empiricalMKORisk`. -/
lemma empiricalMKORisk_def (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (s : Finset κ) (R : κ → Finset ι) (X : κ → ∀ i, α i)
    (XHat : κ → Finset ι → ∀ i, α i) :
    empiricalMKORisk L K s R X XHat =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, empiricalMKOObservationLoss L K (R i) (X i) (XHat i) := by rfl

@[simp]
lemma empiricalMKORisk_empty (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (R : κ → Finset ι) (X : κ → ∀ i, α i) (XHat : κ → Finset ι → ∀ i, α i) :
    empiricalMKORisk L K ∅ R X XHat = 0 := by
  simp [empiricalMKORisk_def]

section PopulationRisk

variable [DecidableEq ι] [∀ i, MeasurableSpace (α i)]

/-- Kernel-integrated observation-level naive MOO loss
$\bar{L}(q \mid x_r, r) = \sum_{j \in r} \int L_j(x_j, z)\,q_j(dz \mid x_{r \ominus e_j},
r \ominus e_j)$. Note that `obsProjection (r.erase j) x` masks `x j`, preventing access to the
held-out entry. -/
@[expose] noncomputable def expectedMOOObservationLoss (L : ∀ j : ι, α j → α j → ℝ)
    (q : ImputationModel ι α) (r : Finset ι) (x : ∀ i, α i) : ℝ :=
  ∑ j ∈ r, ∫ z : α j, L j (x j) z ∂
    (ImputationModel.marginalKernel q (r.erase j) j (obsProjection (r.erase j) x))

/-- Definitional unfolding of `Statistics.expectedMOOObservationLoss`. -/
lemma expectedMOOObservationLoss_def (L : ∀ j : ι, α j → α j → ℝ)
    (q : ImputationModel ι α) (r : Finset ι) (x : ∀ i, α i) :
    expectedMOOObservationLoss L q r x =
      ∑ j ∈ r, ∫ z : α j, L j (x j) z ∂
        (ImputationModel.marginalKernel q (r.erase j) j (obsProjection (r.erase j) x)) := by
  rfl

@[simp]
lemma expectedMOOObservationLoss_empty (L : ∀ j : ι, α j → α j → ℝ)
    (q : ImputationModel ι α) (x : ∀ i, α i) :
    expectedMOOObservationLoss L q ∅ x = 0 := by
  simp [expectedMOOObservationLoss_def]

/-- Population naive MOO risk $\mathcal{E}(q) = \mathbb{E}_P[\bar{L}(q \mid X_R, R)]$ over all
response patterns `R` (including complete cases). -/
@[expose] noncomputable def populationMOORisk [MeasurableSpace Ω] (L : ∀ j : ι, α j → α j → ℝ)
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (q : ImputationModel ι α) : ℝ :=
  ∫ ω, expectedMOOObservationLoss L q (R ω) (X ω) ∂P

/-- Definitional unfolding of `Statistics.populationMOORisk`. -/
lemma populationMOORisk_def [MeasurableSpace Ω] (L : ∀ j : ι, α j → α j → ℝ)
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (q : ImputationModel ι α) :
    populationMOORisk L P R X q =
      ∫ ω, expectedMOOObservationLoss L q (R ω) (X ω) ∂P := by rfl

@[simp]
lemma populationMOORisk_zero [MeasurableSpace Ω] (L : ∀ j : ι, α j → α j → ℝ)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (q : ImputationModel ι α) :
    populationMOORisk L (0 : Measure Ω) R X q = 0 := by
  simp [populationMOORisk_def]

/-- Kernel-integrated observation-level MKO loss
$\bar{L}_K(q \mid x_r, r) = \sum_{m \in J_K(r)} \sum_{j \in m} \int L_j(x_j, z)\,
q_j(dz \mid x_{r \ominus m}, r \ominus m)$. -/
@[expose] noncomputable def expectedMKOObservationLoss (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (q : ImputationModel ι α) (r : Finset ι) (x : ∀ i, α i) : ℝ :=
  ∑ m ∈ subpatternMasks r K, ∑ j ∈ m,
    ∫ z : α j, L j (x j) z ∂
      (ImputationModel.marginalKernel q (r \ m) j (obsProjection (r \ m) x))

/-- Definitional unfolding of `Statistics.expectedMKOObservationLoss`. -/
lemma expectedMKOObservationLoss_def (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (q : ImputationModel ι α) (r : Finset ι) (x : ∀ i, α i) :
    expectedMKOObservationLoss L K q r x =
      ∑ m ∈ subpatternMasks r K, ∑ j ∈ m,
        ∫ z : α j, L j (x j) z ∂
          (ImputationModel.marginalKernel q (r \ m) j (obsProjection (r \ m) x)) := by rfl

@[simp]
lemma expectedMKOObservationLoss_zero (L : ∀ j : ι, α j → α j → ℝ)
    (q : ImputationModel ι α) (r : Finset ι) (x : ∀ i, α i) :
    expectedMKOObservationLoss L 0 q r x = 0 := by
  simp [expectedMKOObservationLoss_def]

/-- Population MKO risk $\mathcal{E}_K(q) = \mathbb{E}_P[\bar{L}_K(q \mid X_R, R)]$. -/
@[expose] noncomputable def populationMKORisk [MeasurableSpace Ω] (L : ∀ j : ι, α j → α j → ℝ)
    (K : ℕ) (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (q : ImputationModel ι α) :
    ℝ :=
  ∫ ω, expectedMKOObservationLoss L K q (R ω) (X ω) ∂P

/-- Definitional unfolding of `Statistics.populationMKORisk`. -/
lemma populationMKORisk_def [MeasurableSpace Ω] (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (q : ImputationModel ι α) :
    populationMKORisk L K P R X q =
      ∫ ω, expectedMKOObservationLoss L K q (R ω) (X ω) ∂P := by rfl

@[simp]
lemma populationMKORisk_zero [MeasurableSpace Ω] (L : ∀ j : ι, α j → α j → ℝ) (K : ℕ)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (q : ImputationModel ι α) :
    populationMKORisk L K (0 : Measure Ω) R X q = 0 := by
  simp [populationMKORisk_def]

end PopulationRisk

end MOOMKORisk

/-! ### Masking with Rank Transformation (MOORT) -/

section MOORTRisk

/-- Normalized empirical rank $\hat{G}_{\mathbf{X}_{ij}}(\mathbf{X}_{ij})$ of observation `x`
against an ensemble `xHat : γ → ℝ`, reusing `ProbabilityTheory.empiricalCdfOfFintype`. -/
@[expose] noncomputable def moortRank {γ : Type*} [Fintype γ] [Nonempty γ] (xHat : γ → ℝ) (x : ℝ) :
    ℝ :=
  ProbabilityTheory.empiricalCdfOfFintype xHat x

/-- Definitional unfolding of `Statistics.moortRank`. -/
lemma moortRank_def {γ : Type*} [Fintype γ] [Nonempty γ] (xHat : γ → ℝ) (x : ℝ) :
    moortRank xHat x = ProbabilityTheory.empiricalCdfOfFintype xHat x := by rfl

/-- Nonnegativity of the normalized empirical rank `Statistics.moortRank`. -/
lemma moortRank_nonneg {γ : Type*} [Fintype γ] [Nonempty γ] (xHat : γ → ℝ) (x : ℝ) :
    0 ≤ moortRank xHat x :=
  ProbabilityTheory.empiricalCdfOfFintype_nonneg xHat x

/-- Upper bound `≤ 1` for the normalized empirical rank `Statistics.moortRank`. -/
lemma moortRank_le_one {γ : Type*} [Fintype γ] [Nonempty γ] (xHat : γ → ℝ) (x : ℝ) :
    moortRank xHat x ≤ 1 :=
  ProbabilityTheory.empiricalCdfOfFintype_le_one xHat x

/-- General MOORT distributional discrepancy comparing the empirical law of normalized ranks
`moortRank (XHat i) (X i (sel i))` across `i : κ` against
`ProbabilityTheory.unitUniformMeasure`. -/
@[expose] noncomputable def moortDistributionRisk {κ γ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype γ] [Nonempty γ] (dist : Measure ℝ → Measure ℝ → ℝ)
    (X : κ → ι → ℝ) (sel : κ → ι) (XHat : κ → γ → ℝ) : ℝ :=
  dist
    (TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ moortRank (XHat i) (X i (sel i)) :
      Measure ℝ)
    ProbabilityTheory.unitUniformMeasure

/-- Definitional unfolding of `Statistics.moortDistributionRisk`. -/
lemma moortDistributionRisk_def {κ γ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype γ] [Nonempty γ] (dist : Measure ℝ → Measure ℝ → ℝ)
    (X : κ → ι → ℝ) (sel : κ → ι) (XHat : κ → γ → ℝ) :
    moortDistributionRisk dist X sel XHat =
      dist
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i ↦ moortRank (XHat i) (X i (sel i))) : Measure ℝ)
        ProbabilityTheory.unitUniformMeasure := by rfl

/-- Kolmogorov--Smirnov MOORT risk `kolmogorovSmirnovDist` against
`ProbabilityTheory.unitUniformMeasure`. -/
@[expose] noncomputable def moortKSRisk {κ γ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    [Nonempty γ] (X : κ → ι → ℝ) (sel : κ → ι) (XHat : κ → γ → ℝ) : ℝ :=
  moortDistributionRisk ProbabilityTheory.kolmogorovSmirnovDist X sel XHat

/-- Definitional unfolding of `Statistics.moortKSRisk`. -/
lemma moortKSRisk_def {κ γ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype γ] [Nonempty γ]
    (X : κ → ι → ℝ) (sel : κ → ι) (XHat : κ → γ → ℝ) :
    moortKSRisk X sel XHat =
      moortDistributionRisk ProbabilityTheory.kolmogorovSmirnovDist X sel XHat := by rfl

/-- Variable-wise MOORT distributional risk for coordinate `j` over the observed subset
`{i : κ // j ∈ R i}`, using `TauCeti.Probability.empiricalFiniteMeasure` so empty observed sets
totalize cleanly to measure `0`. -/
@[expose] noncomputable def variablewiseMOORTRisk {κ γ ι : Type*} [Fintype κ] [DecidableEq ι]
    [Fintype γ] [Nonempty γ] (dist : Measure ℝ → Measure ℝ → ℝ)
    (R : κ → Finset ι) (X : κ → ι → ℝ) (XHat : κ → γ → ℝ) (j : ι) : ℝ :=
  dist
    (TauCeti.Probability.empiricalFiniteMeasure
      (fun i : {k : κ // j ∈ R k} ↦ moortRank (XHat i.1) (X i.1 j)) : Measure ℝ)
    ProbabilityTheory.unitUniformMeasure

/-- Definitional unfolding of `Statistics.variablewiseMOORTRisk`. -/
lemma variablewiseMOORTRisk_def {κ γ ι : Type*} [Fintype κ] [DecidableEq ι]
    [Fintype γ] [Nonempty γ] (dist : Measure ℝ → Measure ℝ → ℝ)
    (R : κ → Finset ι) (X : κ → ι → ℝ) (XHat : κ → γ → ℝ) (j : ι) :
    variablewiseMOORTRisk dist R X XHat j =
      dist
        (TauCeti.Probability.empiricalFiniteMeasure
          (fun i : {k : κ // j ∈ R k} ↦ moortRank (XHat i.1) (X i.1 j)) : Measure ℝ)
        ProbabilityTheory.unitUniformMeasure := by rfl

end MOORTRisk

/-! ### Masking with Energy Distance (MOOEN) -/

section MOOENRisk

variable {Ω κ ι E : Type*}

/-- Population MOOEN coordinate loss `ProbabilityTheory.energyScore (q_j(· | x_{r ⊖ j})) (x_j)`
evaluated at a held-out entry `j` (negatively oriented energy score $\mathbb{E}\|Y - x_j\| -
\frac{1}{2}\mathbb{E}\|Y - Y^\dagger\|$). -/
@[expose] noncomputable def populationMOOENLoss [DecidableEq ι] [NormedAddCommGroup E]
    [MeasurableSpace E] (q : ImputationModel ι (fun _ ↦ E)) (r : Finset ι) (j : ι)
    (x : ι → E) : ℝ :=
  ProbabilityTheory.energyScore
    (ImputationModel.marginalKernel q (r.erase j) j (obsProjection (r.erase j) x)) (x j)

/-- Definitional unfolding of `Statistics.populationMOOENLoss`. -/
lemma populationMOOENLoss_def [DecidableEq ι] [NormedAddCommGroup E] [MeasurableSpace E]
    (q : ImputationModel ι (fun _ ↦ E)) (r : Finset ι) (j : ι) (x : ι → E) :
    populationMOOENLoss q r j x =
      ProbabilityTheory.energyScore
        (ImputationModel.marginalKernel q (r.erase j) j (obsProjection (r.erase j) x)) (x j) := by
  rfl

/-- Population MOOEN risk $\mathbb{E}_P[\sum_{j \in R} \mathrm{energyScore}(q_j, X_j)]$. -/
@[expose] noncomputable def populationMOOENRisk [MeasurableSpace Ω] [DecidableEq ι]
    [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure Ω) (R : Ω → Finset ι)
    (X : Ω → ι → E) (q : ImputationModel ι (fun _ ↦ E)) : ℝ :=
  ∫ ω, ∑ j ∈ R ω, populationMOOENLoss q (R ω) j (X ω) ∂P

/-- Definitional unfolding of `Statistics.populationMOOENRisk`. -/
lemma populationMOOENRisk_def [MeasurableSpace Ω] [DecidableEq ι]
    [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure Ω) (R : Ω → Finset ι)
    (X : Ω → ι → E) (q : ImputationModel ι (fun _ ↦ E)) :
    populationMOOENRisk P R X q =
      ∫ ω, ∑ j ∈ R ω, populationMOOENLoss q (R ω) j (X ω) ∂P := by rfl

@[simp]
lemma populationMOOENRisk_zero [MeasurableSpace Ω] [DecidableEq ι]
    [NormedAddCommGroup E] [MeasurableSpace E] (R : Ω → Finset ι)
    (X : Ω → ι → E) (q : ImputationModel ι (fun _ ↦ E)) :
    populationMOOENRisk (0 : Measure Ω) R X q = 0 := by
  simp [populationMOOENRisk_def]

/-- Unbiased two-sample Monte Carlo negatively oriented energy score estimator using two
independent `M`-draw ensembles `u v : Fin M → E`:
$M^{-1} \sum_{m} \|x - u_m\| - (M (M - 1))^{-1} \sum_{m < m'} \|u_m - v_{m'}\|$.
Dividing by `M * (M - 1)` accounts for the `M * (M - 1) / 2` ordered pairs `m < m'`, making the
estimator unbiased for `ProbabilityTheory.energyScore` when `M ≥ 2`. -/
@[expose] noncomputable def mcUnbiasedEnergyLoss [SeminormedAddCommGroup E] {M : ℕ} (x : E)
    (u v : Fin M → E) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ‖x - u m‖ -
    ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
      ∑ m : Fin M, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m < m'), ‖u m - v m'‖

/-- Definitional unfolding of `Statistics.mcUnbiasedEnergyLoss`. -/
lemma mcUnbiasedEnergyLoss_def [SeminormedAddCommGroup E] {M : ℕ} (x : E) (u v : Fin M → E) :
    mcUnbiasedEnergyLoss x u v =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖x - u m‖ -
        ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
          ∑ m : Fin M, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m < m'), ‖u m - v m'‖ := by
  rfl

/-- Sample MOOEN empirical risk averaging `mcUnbiasedEnergyLoss` over all `(i ∈ s, j ∈ R i)`. -/
@[expose] noncomputable def empiricalMOOENRisk [SeminormedAddCommGroup E] {M : ℕ}
    (s : Finset κ) (R : κ → Finset ι) (X : κ → ι → E) (U V : κ → ι → Fin M → E) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∑ j ∈ R i, mcUnbiasedEnergyLoss (X i j) (U i j) (V i j)

/-- Definitional unfolding of `Statistics.empiricalMOOENRisk`. -/
lemma empiricalMOOENRisk_def [SeminormedAddCommGroup E] {M : ℕ} (s : Finset κ)
    (R : κ → Finset ι) (X : κ → ι → E) (U V : κ → ι → Fin M → E) :
    empiricalMOOENRisk s R X U V =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∑ j ∈ R i, mcUnbiasedEnergyLoss (X i j) (U i j) (V i j) := by
  rfl

@[simp]
lemma empiricalMOOENRisk_empty [SeminormedAddCommGroup E] {M : ℕ}
    (R : κ → Finset ι) (X : κ → ι → E) (U V : κ → ι → Fin M → E) :
    empiricalMOOENRisk ∅ R X U V = 0 := by
  simp [empiricalMOOENRisk_def]

end MOOENRisk

/-! ### Masking Log-Likelihood, BIC, Monotone MOOBL, MAO, and Monte Carlo KDE -/

section MaskingLikelihood

variable {Ω κ ι : Type*} {α : ι → Type*}

/-- Observation-level MOO log-likelihood
$\ell(q \mid x_r, r) = \sum_{j \in r} \log p^{\mathrm{marg}}_{r \ominus e_j, j}(\pi^{\mathrm{obs}}
_{r \ominus e_j}(x), x_j)$ evaluated through a certified `ImputationMarginalDensity`. -/
@[expose] noncomputable def mooObsLogLik [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (r : Finset ι) (x : ∀ i, α i) : ℝ :=
  ∑ j ∈ r, Real.log (d.margPdf (r.erase j) j (obsProjection (r.erase j) x) (x j)).toReal

/-- Definitional unfolding of `Statistics.mooObsLogLik`. -/
lemma mooObsLogLik_def [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (r : Finset ι) (x : ∀ i, α i) :
    mooObsLogLik d r x =
      ∑ j ∈ r, Real.log (d.margPdf (r.erase j) j (obsProjection (r.erase j) x) (x j)).toReal := by
  rfl

@[simp]
lemma mooObsLogLik_empty [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (x : ∀ i, α i) :
    mooObsLogLik d ∅ x = 0 := by
  simp [mooObsLogLik_def]

/-- Sample MOO log-likelihood $\ell_n(q) = \sum_{i \in s} \ell(q \mid X_{i, R_i}, R_i)$. -/
@[expose] noncomputable def mooSampleLogLik [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (s : Finset κ) (R : κ → Finset ι)
    (X : κ → ∀ i, α i) : ℝ :=
  ∑ i ∈ s, mooObsLogLik d (R i) (X i)

/-- Definitional unfolding of `Statistics.mooSampleLogLik`. -/
lemma mooSampleLogLik_def [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (s : Finset κ) (R : κ → Finset ι)
    (X : κ → ∀ i, α i) :
    mooSampleLogLik d s R X = ∑ i ∈ s, mooObsLogLik d (R i) (X i) := by rfl

@[simp]
lemma mooSampleLogLik_empty [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (R : κ → Finset ι) (X : κ → ∀ i, α i) :
    mooSampleLogLik d ∅ R X = 0 := by
  simp [mooSampleLogLik_def]

/-- Population MOO log-likelihood $\bar{\ell}(q) = \mathbb{E}_P[\ell(q \mid X_R, R)]$. -/
@[expose] noncomputable def mooPopLogLik [MeasurableSpace Ω] [DecidableEq ι]
    [∀ i, MeasurableSpace (α i)] {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (P : Measure Ω) (R : Ω → Finset ι)
    (X : Ω → ∀ i, α i) : ℝ :=
  ∫ ω, mooObsLogLik d (R ω) (X ω) ∂P

/-- Definitional unfolding of `Statistics.mooPopLogLik`. -/
lemma mooPopLogLik_def [MeasurableSpace Ω] [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (P : Measure Ω) (R : Ω → Finset ι)
    (X : Ω → ∀ i, α i) :
    mooPopLogLik d P R X = ∫ ω, mooObsLogLik d (R ω) (X ω) ∂P := by rfl

@[simp]
lemma mooPopLogLik_zero [MeasurableSpace Ω] [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) :
    mooPopLogLik d (0 : Measure Ω) R X = 0 := by
  simp [mooPopLogLik_def]

/-- Bayesian information criterion under MOO log-likelihood:
$\ell_{n, \mathrm{BIC}}(q) = \ell_n(q) - \frac{1}{2} d(q) \log n$. -/
@[expose] noncomputable def mooBIC [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (dim : ℕ) (s : Finset κ) (R : κ → Finset ι)
    (X : κ → ∀ i, α i) : ℝ :=
  mooSampleLogLik d s R X - (1 / 2 : ℝ) * (dim : ℝ) * Real.log (s.card : ℝ)

/-- Definitional unfolding of `Statistics.mooBIC`. -/
lemma mooBIC_def [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (d : ImputationMarginalDensity q ν) (dim : ℕ) (s : Finset κ) (R : κ → Finset ι)
    (X : κ → ∀ i, α i) :
    mooBIC d dim s R X =
      mooSampleLogLik d s R X - (1 / 2 : ℝ) * (dim : ℝ) * Real.log (s.card : ℝ) := by rfl

/-- Observation-level MOOBL log-likelihood for monotone missing data on `Fin d`, summing over
prefix times `t < |r|` (clamped by `t < d`):
$\sum_{t < |r|} \log p^{\mathrm{marg}}_{\Pi_{d, t}, t}(\pi^{\mathrm{obs}}_{\Pi_{d, t}}(x),
x_t)$. -/
@[expose] noncomputable def mooblObsLogLik {d : ℕ} {β : Fin d → Type*}
    [∀ i, MeasurableSpace (β i)] {q : ImputationModel (Fin d) β} {ν : ∀ i, Measure (β i)}
    (dPdf : ImputationMarginalDensity q ν) (r : Finset (Fin d)) (x : ∀ i, β i) : ℝ :=
  ∑ t : Fin d, if (t : ℕ) < r.card then
    Real.log (dPdf.margPdf (PaperLib.Statistics.monotonePattern d t.1) t
      (obsProjection (PaperLib.Statistics.monotonePattern d t.1) x) (x t)).toReal
  else 0

/-- Definitional unfolding of `Statistics.mooblObsLogLik`. -/
lemma mooblObsLogLik_def {d : ℕ} {β : Fin d → Type*} [∀ i, MeasurableSpace (β i)]
    {q : ImputationModel (Fin d) β} {ν : ∀ i, Measure (β i)}
    (dPdf : ImputationMarginalDensity q ν) (r : Finset (Fin d)) (x : ∀ i, β i) :
    mooblObsLogLik dPdf r x =
      ∑ t : Fin d, if (t : ℕ) < r.card then
        Real.log (dPdf.margPdf (PaperLib.Statistics.monotonePattern d t.1) t
          (obsProjection (PaperLib.Statistics.monotonePattern d t.1) x) (x t)).toReal
      else 0 := by rfl

@[simp]
lemma mooblObsLogLik_empty {d : ℕ} {β : Fin d → Type*} [∀ i, MeasurableSpace (β i)]
    {q : ImputationModel (Fin d) β} {ν : ∀ i, Measure (β i)}
    (dPdf : ImputationMarginalDensity q ν) (x : ∀ i, β i) :
    mooblObsLogLik dPdf ∅ x = 0 := by
  simp [mooblObsLogLik_def]

/-- Population MOOBL log-likelihood $\bar{\ell}_{\mathrm{MOOBL}}(q)$ under monotone missingness. -/
@[expose] noncomputable def mooblPopLogLik [MeasurableSpace Ω] {d : ℕ} {β : Fin d → Type*}
    [∀ i, MeasurableSpace (β i)] {q : ImputationModel (Fin d) β} {ν : ∀ i, Measure (β i)}
    (dPdf : ImputationMarginalDensity q ν) (P : Measure Ω) (R : Ω → Finset (Fin d))
    (X : Ω → ∀ i, β i) : ℝ :=
  ∫ ω, mooblObsLogLik dPdf (R ω) (X ω) ∂P

/-- Definitional unfolding of `Statistics.mooblPopLogLik`. -/
lemma mooblPopLogLik_def [MeasurableSpace Ω] {d : ℕ} {β : Fin d → Type*}
    [∀ i, MeasurableSpace (β i)] {q : ImputationModel (Fin d) β} {ν : ∀ i, Measure (β i)}
    (dPdf : ImputationMarginalDensity q ν) (P : Measure Ω) (R : Ω → Finset (Fin d))
    (X : Ω → ∀ i, β i) :
    mooblPopLogLik dPdf P R X = ∫ ω, mooblObsLogLik dPdf (R ω) (X ω) ∂P := by rfl

@[simp]
lemma mooblPopLogLik_zero [MeasurableSpace Ω] {d : ℕ} {β : Fin d → Type*}
    [∀ i, MeasurableSpace (β i)] {q : ImputationModel (Fin d) β} {ν : ∀ i, Measure (β i)}
    (dPdf : ImputationMarginalDensity q ν) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i, β i) :
    mooblPopLogLik dPdf (0 : Measure Ω) R X = 0 := by
  simp [mooblPopLogLik_def]

/-- Observation-level subset MKO / MAO log-likelihood summing over nonempty masked sub-patterns
`m ∈ subpatternMasks r K`:
$\sum_{m \in J_K(r)} \log p^{\mathrm{sub}}_{r \setminus m, m}(\pi^{\mathrm{obs}}_{r \setminus
m}(x), (x_i)_{i \in m})$. Setting `K = Fintype.card ι` yields the MAO log-likelihood. -/
@[expose] noncomputable def mkoSubsetObsLogLik [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (dSub : ImputationSubsetDensity q ν) (K : ℕ) (r : Finset ι) (x : ∀ i, α i) : ℝ :=
  ∑ m ∈ subpatternMasks r K,
    Real.log (dSub.subPdf (r \ m) m (obsProjection (r \ m) x) (fun i ↦ x i.1)).toReal

/-- Definitional unfolding of `Statistics.mkoSubsetObsLogLik`. -/
lemma mkoSubsetObsLogLik_def [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (dSub : ImputationSubsetDensity q ν) (K : ℕ) (r : Finset ι) (x : ∀ i, α i) :
    mkoSubsetObsLogLik dSub K r x =
      ∑ m ∈ subpatternMasks r K,
        Real.log (dSub.subPdf (r \ m) m (obsProjection (r \ m) x) (fun i ↦ x i.1)).toReal := by
  rfl

@[simp]
lemma mkoSubsetObsLogLik_zero [DecidableEq ι] [∀ i, MeasurableSpace (α i)]
    {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (dSub : ImputationSubsetDensity q ν) (r : Finset ι) (x : ∀ i, α i) :
    mkoSubsetObsLogLik dSub 0 r x = 0 := by
  simp [mkoSubsetObsLogLik_def]

/-- Population MKO / MAO subset log-likelihood $\mathbb{E}_P[\ell^{\mathrm{sub}}_K(q \mid X_R,
R)]$. -/
@[expose] noncomputable def mkoSubsetPopLogLik [MeasurableSpace Ω] [DecidableEq ι]
    [∀ i, MeasurableSpace (α i)] {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (dSub : ImputationSubsetDensity q ν) (K : ℕ) (P : Measure Ω) (R : Ω → Finset ι)
    (X : Ω → ∀ i, α i) : ℝ :=
  ∫ ω, mkoSubsetObsLogLik dSub K (R ω) (X ω) ∂P

/-- Definitional unfolding of `Statistics.mkoSubsetPopLogLik`. -/
lemma mkoSubsetPopLogLik_def [MeasurableSpace Ω] [DecidableEq ι]
    [∀ i, MeasurableSpace (α i)] {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (dSub : ImputationSubsetDensity q ν) (K : ℕ) (P : Measure Ω) (R : Ω → Finset ι)
    (X : Ω → ∀ i, α i) :
    mkoSubsetPopLogLik dSub K P R X =
      ∫ ω, mkoSubsetObsLogLik dSub K (R ω) (X ω) ∂P := by rfl

@[simp]
lemma mkoSubsetPopLogLik_zero [MeasurableSpace Ω] [DecidableEq ι]
    [∀ i, MeasurableSpace (α i)] {q : ImputationModel ι α} {ν : ∀ i, Measure (α i)}
    (dSub : ImputationSubsetDensity q ν) (K : ℕ) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) :
    mkoSubsetPopLogLik dSub K (0 : Measure Ω) R X = 0 := by
  simp [mkoSubsetPopLogLik_def]

/-- Monte Carlo KDE approximation to the sample MOO log-likelihood using
`ProbabilityTheory.parzenRosenblattKDE`:
$\sum_{i \in s} \sum_{j \in R_i} \log \hat{f}_{K, h}(\hat{X}_{i j}; X_{i j})$. -/
@[expose] noncomputable def mcKdeMOOLogLik {γ : Type*} [Fintype γ] (ker : ℝ → ℝ) (h : ℝ)
    (s : Finset κ) (R : κ → Finset ι) (X : κ → ι → ℝ)
    (XHat : κ → ι → γ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ R i, Real.log (ProbabilityTheory.parzenRosenblattKDE ker h (XHat i j) (X i j))

/-- Definitional unfolding of `Statistics.mcKdeMOOLogLik`. -/
lemma mcKdeMOOLogLik_def {γ : Type*} [Fintype γ] (ker : ℝ → ℝ) (h : ℝ)
    (s : Finset κ) (R : κ → Finset ι) (X : κ → ι → ℝ)
    (XHat : κ → ι → γ → ℝ) :
    mcKdeMOOLogLik ker h s R X XHat =
      ∑ i ∈ s, ∑ j ∈ R i,
        Real.log (ProbabilityTheory.parzenRosenblattKDE ker h (XHat i j) (X i j)) := by rfl

@[simp]
lemma mcKdeMOOLogLik_empty {γ : Type*} [Fintype γ] (ker : ℝ → ℝ) (h : ℝ)
    (R : κ → Finset ι) (X : κ → ι → ℝ) (XHat : κ → ι → γ → ℝ) :
    mcKdeMOOLogLik ker h ∅ R X XHat = 0 := by
  simp [mcKdeMOOLogLik_def]

end MaskingLikelihood

end Statistics
