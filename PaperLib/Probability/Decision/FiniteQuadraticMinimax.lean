module

public import PaperLib.Probability.Decision.Admissibility.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Kernel.PMF

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Sample Quadratic Minimax Estimation, Posterior Mean, and Admissibility

This module formalizes finite-sample decision theory under squared-error loss $(y - g(\theta))^2$
for finite parameter and observation spaces $\Theta$ and $\mathcal{X}$, connecting frequentist
quadratic risk, Bayes risk, posterior-mean orthogonal projection, range clamping, Sion's minimax
theorem, least favorable priors, and admissibility of randomized Markov-kernel estimators.

## Main declarations

- `finiteQuadRisk`, `finiteQuadBayesRisk`, `finiteQuadMarginal`, `finiteQuadPosteriorMean`:
  frequentist risk, Bayes risk, marginal mass, and posterior mean with basic API.
- `finiteQuadBayesRisk_eq_posteriorMean_add`, `finiteQuadBayesRisk_posteriorMean_le`,
  `finiteQuadRisk_clamp_le`: posterior-mean projection, Bayes optimality, and range clamping.
- `finiteQuadMinimaxValue`, `finiteQuadMaximinValue`, `finiteQuadMinimax_eq_maximin`,
  `exists_finiteQuadMinimax_estimator`, `exists_finiteQuadLeastFavorablePrior`,
  `finiteQuadMinimax_eq_posteriorMean_of_marginal_pos`: Sion minimax duality and characterization.
- `finiteQuad_admissible_of_unique_bayes`, `isAdmissibleEstimator_deterministic_of_finiteQuad`,
  `isAdmissibleEstimator_deterministic_of_unique_bayes`: unique-Bayes and Markov-kernel
  admissibility via conditional-mean Jensen reduction.
- `exists_nontrivial_finiteQuadMinimax_saddle`,
  `exists_finiteQuadPosteriorMean_nonunique_of_zero_marginal`: saddle-point and sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Finite quadratic risk, Bayes risk, marginal mass, and posterior mean -/

section DefinitionsAndProjection

variable {Θ 𝒳 : Type*}

/-- Frequentist quadratic risk
$R(\theta, \delta) = \sum_{x \in \mathcal{X}} P_\theta(x) (\delta(x) - g(\theta))^2$ of a
real-valued estimator $\delta : \mathcal{X} \to \mathbb{R}$ for estimating $g(\theta)$ under a
finite sampling family $P : \Theta \to \mathrm{PMF}(\mathcal{X})$. -/
def finiteQuadRisk [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) (θ : Θ) : ℝ :=
  ∑ x : 𝒳, (P θ x).toReal * (δ x - g θ) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.finiteQuadRisk`. -/
lemma finiteQuadRisk_def [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) (θ : Θ) :
    finiteQuadRisk P g δ θ = ∑ x : 𝒳, (P θ x).toReal * (δ x - g θ) ^ 2 := by
  simp only [finiteQuadRisk]

/-- Pointwise evaluation of `ProbabilityTheory.finiteQuadRisk`. -/
lemma finiteQuadRisk_apply [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) (θ : Θ) :
    finiteQuadRisk P g δ θ = ∑ x : 𝒳, (P θ x).toReal * (δ x - g θ) ^ 2 := by
  simp only [finiteQuadRisk]

/-- Frequentist quadratic risk is always nonnegative. -/
lemma finiteQuadRisk_nonneg [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) (θ : Θ) :
    0 ≤ finiteQuadRisk P g δ θ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Bayes quadratic risk $r(\pi, \delta) = \sum_{\theta \in \Theta} \pi(\theta) R(\theta, \delta)$
with respect to a prior mass function $\pi : \mathrm{PMF}(\Theta)$ on a finite parameter space
$\Theta$. -/
def finiteQuadBayesRisk [Fintype Θ] [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (δ : 𝒳 → ℝ) : ℝ :=
  ∑ θ : Θ, (π θ).toReal * finiteQuadRisk P g δ θ

/-- Definitional unfolding of `ProbabilityTheory.finiteQuadBayesRisk`. -/
lemma finiteQuadBayesRisk_def [Fintype Θ] [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (δ : 𝒳 → ℝ) :
    finiteQuadBayesRisk P g π δ = ∑ θ : Θ, (π θ).toReal * finiteQuadRisk P g δ θ := by
  simp only [finiteQuadBayesRisk]

/-- Expanded evaluation of `ProbabilityTheory.finiteQuadBayesRisk`. -/
lemma finiteQuadBayesRisk_apply [Fintype Θ] [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (δ : 𝒳 → ℝ) :
    finiteQuadBayesRisk P g π δ =
      ∑ θ : Θ, (π θ).toReal * ∑ x : 𝒳, (P θ x).toReal * (δ x - g θ) ^ 2 := by
  simp only [finiteQuadBayesRisk, finiteQuadRisk]

/-- Bayes quadratic risk is always nonnegative. -/
lemma finiteQuadBayesRisk_nonneg [Fintype Θ] [Fintype 𝒳] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (δ : 𝒳 → ℝ) :
    0 ≤ finiteQuadBayesRisk P g π δ :=
  Finset.sum_nonneg fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg (finiteQuadRisk_nonneg P g δ θ)

/-- Marginal probability mass $m_\pi(x) = \sum_{\theta \in \Theta} \pi(\theta) P_\theta(x)$ at
an observation $x \in \mathcal{X}$ under a prior $\pi : \mathrm{PMF}(\Theta)$. -/
def finiteQuadMarginal [Fintype Θ] (P : Θ → PMF 𝒳) (π : PMF Θ) (x : 𝒳) : ℝ :=
  ∑ θ : Θ, (π θ).toReal * (P θ x).toReal

/-- Definitional unfolding of `ProbabilityTheory.finiteQuadMarginal`. -/
lemma finiteQuadMarginal_def [Fintype Θ] (P : Θ → PMF 𝒳) (π : PMF Θ) (x : 𝒳) :
    finiteQuadMarginal P π x = ∑ θ : Θ, (π θ).toReal * (P θ x).toReal := by
  simp only [finiteQuadMarginal]

/-- Pointwise evaluation of `ProbabilityTheory.finiteQuadMarginal`. -/
lemma finiteQuadMarginal_apply [Fintype Θ] (P : Θ → PMF 𝒳) (π : PMF Θ) (x : 𝒳) :
    finiteQuadMarginal P π x = ∑ θ : Θ, (π θ).toReal * (P θ x).toReal := by
  simp only [finiteQuadMarginal]

/-- Marginal observation probabilities are nonnegative. -/
lemma finiteQuadMarginal_nonneg [Fintype Θ] (P : Θ → PMF 𝒳) (π : PMF Θ) (x : 𝒳) :
    0 ≤ finiteQuadMarginal P π x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- On finite $\Theta$ and $\mathcal{X}$, the marginal masses $m_\pi(x)$ sum to $1$. -/
lemma sum_finiteQuadMarginal [Fintype Θ] [Fintype 𝒳] (P : Θ → PMF 𝒳) (π : PMF Θ) :
    ∑ x : 𝒳, finiteQuadMarginal P π x = 1 := by
  simp only [finiteQuadMarginal_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact PMF.sum_toReal_eq_one π

/-- Posterior expectation $\delta_\pi(x) = \frac{1}{m_\pi(x)} \sum_{\theta \in \Theta}
\pi(\theta) P_\theta(x) g(\theta)$ when $m_\pi(x) > 0$, defaulted to $0$ on zero-probability
observations. -/
def finiteQuadPosteriorMean [Fintype Θ] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (x : 𝒳) : ℝ :=
  if 0 < finiteQuadMarginal P π x then
    (∑ θ : Θ, (π θ).toReal * (P θ x).toReal * g θ) / finiteQuadMarginal P π x
  else 0

/-- Definitional unfolding of `ProbabilityTheory.finiteQuadPosteriorMean`. -/
lemma finiteQuadPosteriorMean_def [Fintype Θ] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (x : 𝒳) :
    finiteQuadPosteriorMean P g π x =
      if 0 < finiteQuadMarginal P π x then
        (∑ θ : Θ, (π θ).toReal * (P θ x).toReal * g θ) / finiteQuadMarginal P π x
      else 0 := by
  simp only [finiteQuadPosteriorMean]

/-- On an observation $x \in \mathcal{X}$ with strictly positive marginal probability
$m_\pi(x) > 0$, `finiteQuadPosteriorMean` evaluates to the Bayes posterior expectation ratio. -/
lemma finiteQuadPosteriorMean_of_pos [Fintype Θ] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) {x : 𝒳} (hx : 0 < finiteQuadMarginal P π x) :
    finiteQuadPosteriorMean P g π x =
      (∑ θ : Θ, (π θ).toReal * (P θ x).toReal * g θ) / finiteQuadMarginal P π x := by
  rw [finiteQuadPosteriorMean_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- On an observation $x \in \mathcal{X}$ with $m_\pi(x) \le 0$, `finiteQuadPosteriorMean`
evaluates to its default value $0$. -/
lemma finiteQuadPosteriorMean_eq_zero_of_nonpos [Fintype Θ] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) {x : 𝒳} (hx : finiteQuadMarginal P π x ≤ 0) :
    finiteQuadPosteriorMean P g π x = 0 := by
  rw [finiteQuadPosteriorMean_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt

/-- Convex-hull range bound for the posterior mean: if $g(\theta) \in [a, b]$ for every
$\theta \in \Theta$ and $m_\pi(x) > 0$, then $\delta_\pi(x) \in [a, b]$. -/
lemma finiteQuadPosteriorMean_mem_Icc [Fintype Θ] (P : Θ → PMF 𝒳) {g : Θ → ℝ} {a b : ℝ}
    (hg : ∀ θ : Θ, g θ ∈ Set.Icc a b) (π : PMF Θ) {x : 𝒳}
    (hx : 0 < finiteQuadMarginal P π x) :
    finiteQuadPosteriorMean P g π x ∈ Set.Icc a b := by
  rw [finiteQuadPosteriorMean_of_pos P g π hx, Set.mem_Icc, le_div_iff₀ hx, div_le_iff₀ hx]
  have hmul : ∀ c : ℝ, c * finiteQuadMarginal P π x =
      ∑ θ : Θ, (π θ).toReal * (P θ x).toReal * c := fun c ↦ by
    rw [finiteQuadMarginal_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw : ∀ θ : Θ, 0 ≤ (π θ).toReal * (P θ x).toReal := fun _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [hmul a, hmul b]
  exact ⟨Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hg θ).1 (hw θ),
    Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hg θ).2 (hw θ)⟩

private lemma posteriorMean_cross_term_eq_zero [Fintype Θ] (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    (π : PMF Θ) (x : 𝒳) :
    ∑ θ : Θ, (π θ).toReal * (P θ x).toReal * (finiteQuadPosteriorMean P g π x - g θ) = 0 := by
  by_cases hx : 0 < finiteQuadMarginal P π x
  · have hμ : finiteQuadPosteriorMean P g π x * finiteQuadMarginal P π x =
        ∑ θ : Θ, (π θ).toReal * (P θ x).toReal * g θ := by
      rw [finiteQuadPosteriorMean_of_pos P g π hx, div_mul_cancel₀ _ hx.ne']
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← finiteQuadMarginal_apply]
    rw [mul_comm _ (finiteQuadPosteriorMean P g π x), hμ, sub_self]
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
      (le_antisymm (not_lt.mp hx) (finiteQuadMarginal_nonneg P π x))
    exact Finset.sum_eq_zero fun θ hθ ↦ by rw [h0 θ hθ, zero_mul]

/-- **Orthogonal decomposition of Bayes quadratic risk**: for any prior $\pi : \mathrm{PMF}(\Theta)$
and estimator $\delta : \mathcal{X} \to \mathbb{R}$,
$r(\pi, \delta) = r(\pi, \delta_\pi) + \sum_{x \in \mathcal{X}} m_\pi(x)
(\delta(x) - \delta_\pi(x))^2$. -/
theorem finiteQuadBayesRisk_eq_posteriorMean_add [Fintype Θ] [Fintype 𝒳]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (π : PMF Θ) (δ : 𝒳 → ℝ) :
    finiteQuadBayesRisk P g π δ =
      finiteQuadBayesRisk P g π (finiteQuadPosteriorMean P g π) +
        ∑ x : 𝒳, finiteQuadMarginal P π x * (δ x - finiteQuadPosteriorMean P g π x) ^ 2 := by
  let μ := finiteQuadPosteriorMean P g π
  have hcomm : ∀ d : 𝒳 → ℝ, finiteQuadBayesRisk P g π d =
      ∑ x : 𝒳, ∑ θ : Θ, (π θ).toReal * (P θ x).toReal * (d x - g θ) ^ 2 := fun d ↦ by
    simp only [finiteQuadBayesRisk_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm δ, hcomm μ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsplit : ∀ θ : Θ, (π θ).toReal * (P θ x).toReal * (δ x - g θ) ^ 2 =
      (π θ).toReal * (P θ x).toReal * (μ x - g θ) ^ 2 +
        2 * (δ x - μ x) * ((π θ).toReal * (P θ x).toReal * (μ x - g θ)) +
        (π θ).toReal * (P θ x).toReal * (δ x - μ x) ^ 2 := fun θ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [posteriorMean_cross_term_eq_zero P g π x, ← finiteQuadMarginal_apply]; ring

/-- **Bayes optimality of the posterior mean**: for every prior $\pi : \mathrm{PMF}(\Theta)$ and
every estimator $\delta : \mathcal{X} \to \mathbb{R}$, $r(\pi, \delta_\pi) \le r(\pi, \delta)$. -/
theorem finiteQuadBayesRisk_posteriorMean_le [Fintype Θ] [Fintype 𝒳]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (π : PMF Θ) (δ : 𝒳 → ℝ) :
    finiteQuadBayesRisk P g π (finiteQuadPosteriorMean P g π) ≤ finiteQuadBayesRisk P g π δ := by
  rw [finiteQuadBayesRisk_eq_posteriorMean_add P g π δ]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (finiteQuadMarginal_nonneg P π x) (sq_nonneg _))

/-- **Range-clamping risk contraction**: if $g(\theta) \in [a, b]$ for every $\theta \in \Theta$,
clamping an estimator $\delta$ pointwise to $[a, b]$ via $x \mapsto \max(a, \min(b, \delta(x)))$
never increases frequentist quadratic risk at any $\theta \in \Theta$. -/
theorem finiteQuadRisk_clamp_le [Fintype 𝒳] (P : Θ → PMF 𝒳) {g : Θ → ℝ} {a b : ℝ}
    (hg : ∀ θ : Θ, g θ ∈ Set.Icc a b) (δ : 𝒳 → ℝ) (θ : Θ) :
    finiteQuadRisk P g (fun x ↦ max a (min b (δ x))) θ ≤ finiteQuadRisk P g δ θ := by
  simp only [finiteQuadRisk_apply]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  obtain ⟨ha, hb⟩ := hg θ
  have habs : |max a (min b (δ x)) - g θ| ≤ |δ x - g θ| := by
    by_cases hlt_a : δ x < a
    · rw [min_eq_right (hlt_a.le.trans (ha.trans hb)), max_eq_left hlt_a.le,
        abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr (hlt_a.le.trans ha))]
      linarith
    · push Not at hlt_a
      by_cases hgt_b : b < δ x
      · rw [min_eq_left hgt_b.le, max_eq_right (ha.trans hb),
          abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (sub_nonneg.mpr (hb.trans hgt_b.le))]
        linarith
      · push Not at hgt_b; rw [min_eq_right hgt_b, max_eq_right hlt_a]
  exact sq_le_sq.mpr habs

end DefinitionsAndProjection

private lemma sq_sub_convex_ineq {u v c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b = 1) :
    (a * u + b * v - c) ^ 2 ≤ a * (u - c) ^ 2 + b * (v - c) ^ 2 := by
  have hb' : b = 1 - a := by linarith
  have hpos : 0 ≤ a * (1 - a) * (u - v) ^ 2 :=
    mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
  subst hb'
  linarith [show a * (u - c) ^ 2 + (1 - a) * (v - c) ^ 2 - (a * u + (1 - a) * v - c) ^ 2 =
    a * (1 - a) * (u - v) ^ 2 by ring]

private lemma sq_sub_convexOn (c : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - c) ^ 2) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hsum ↦ by
    simp only [smul_eq_mul]; exact sq_sub_convex_ineq ha hb hsum⟩

/-! ### Minimax duality, saddle-point existence, and least favorable priors -/

section MinimaxDuality

variable {Θ 𝒳 : Type*} [Fintype 𝒳]

/-- Upper minimax quadratic risk $\inf_{\delta : \mathcal{X} \to \mathbb{R}}
\sup_{\theta \in \Theta} R(\theta, \delta)$ over all real-valued estimators. -/
def finiteQuadMinimaxValue (P : Θ → PMF 𝒳) (g : Θ → ℝ) : ℝ :=
  ⨅ δ : 𝒳 → ℝ, ⨆ θ : Θ, finiteQuadRisk P g δ θ

/-- Definitional unfolding of `ProbabilityTheory.finiteQuadMinimaxValue`. -/
lemma finiteQuadMinimaxValue_def (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    finiteQuadMinimaxValue P g = ⨅ δ : 𝒳 → ℝ, ⨆ θ : Θ, finiteQuadRisk P g δ θ := by
  simp only [finiteQuadMinimaxValue]

private lemma finiteQuadRisk_bddAbove [Finite Θ] (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) :
    BddAbove (Set.range (finiteQuadRisk P g δ)) :=
  Set.Finite.bddAbove (Set.finite_range _)

private lemma iSup_finiteQuadRisk_bddBelow [Finite Θ] [Nonempty Θ]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    BddBelow (Set.range fun δ : 𝒳 → ℝ ↦ ⨆ θ : Θ, finiteQuadRisk P g δ θ) :=
  ⟨0, by rintro _ ⟨δ, rfl⟩; let ⟨θ₀⟩ := ‹Nonempty Θ›
         exact (finiteQuadRisk_nonneg P g δ θ₀).trans
           (le_ciSup (finiteQuadRisk_bddAbove P g δ) θ₀)⟩

variable [Fintype Θ]

/-- Lower maximin quadratic risk $\sup_{\pi : \mathrm{PMF}(\Theta)}
\inf_{\delta : \mathcal{X} \to \mathbb{R}} r(\pi, \delta)$ over all probability priors on
$\Theta$. -/
def finiteQuadMaximinValue (P : Θ → PMF 𝒳) (g : Θ → ℝ) : ℝ :=
  ⨆ π : PMF Θ, ⨅ δ : 𝒳 → ℝ, finiteQuadBayesRisk P g π δ

/-- Definitional unfolding of `ProbabilityTheory.finiteQuadMaximinValue`. -/
lemma finiteQuadMaximinValue_def (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    finiteQuadMaximinValue P g = ⨆ π : PMF Θ, ⨅ δ : 𝒳 → ℝ, finiteQuadBayesRisk P g π δ := by
  simp only [finiteQuadMaximinValue]

private def riskKernel (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) (p : Θ → ℝ) : ℝ :=
  ∑ θ : Θ, p θ * finiteQuadRisk P g δ θ

private lemma riskKernel_eq_bayesRisk {P : Θ → PMF 𝒳} {g : Θ → ℝ} (δ : 𝒳 → ℝ)
    {p : Θ → ℝ} (hp : IsProbDist p) :
    riskKernel P g δ p = finiteQuadBayesRisk P g hp.toPMF δ := by
  simp only [riskKernel, finiteQuadBayesRisk_def, hp.toReal_toPMF_apply]

private lemma riskKernel_bddBelow (P : Θ → PMF 𝒳) (g : Θ → ℝ) (X : Set (𝒳 → ℝ))
    {p : Θ → ℝ} (hp : IsProbDist p) :
    BddBelow ((fun δ ↦ riskKernel P g δ p) '' X) :=
  ⟨0, by rintro _ ⟨δ, _, rfl⟩; dsimp only; rw [riskKernel_eq_bayesRisk δ hp]
         exact finiteQuadBayesRisk_nonneg P g hp.toPMF δ⟩

private lemma continuous_riskKernel_fst (P : Θ → PMF 𝒳) (g : Θ → ℝ) (p : Θ → ℝ) :
    Continuous (fun δ ↦ riskKernel P g δ p) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun x _ ↦ continuous_const.mul
      (((continuous_apply x).sub continuous_const).pow 2))

private lemma iInf_finiteQuadBayesRisk_eq_posteriorMean (P : Θ → PMF 𝒳) (g : Θ → ℝ) (π : PMF Θ) :
    (⨅ δ : 𝒳 → ℝ, finiteQuadBayesRisk P g π δ) =
      finiteQuadBayesRisk P g π (finiteQuadPosteriorMean P g π) :=
  le_antisymm
    (ciInf_le ⟨0, by rintro _ ⟨δ, rfl⟩; exact finiteQuadBayesRisk_nonneg P g π δ⟩ _)
    (le_ciInf fun δ ↦ finiteQuadBayesRisk_posteriorMean_le P g π δ)

private lemma sInf_riskKernel_box_eq_posteriorMean (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    {a b : ℝ} (hg : ∀ θ : Θ, g θ ∈ Set.Icc a b) {p : Θ → ℝ} (hp : IsProbDist p) (hab : a ≤ b) :
    sInf ((fun δ ↦ riskKernel P g δ p) '' {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}) =
      finiteQuadBayesRisk P g hp.toPMF (finiteQuadPosteriorMean P g hp.toPMF) := by
  set XBox : Set (𝒳 → ℝ) := {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
  let μClamp : 𝒳 → ℝ := fun x ↦ max a (min b (finiteQuadPosteriorMean P g hp.toPMF x))
  have hμClamp_mem : μClamp ∈ XBox := fun x ↦ ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  have hμClamp_risk : finiteQuadBayesRisk P g hp.toPMF μClamp =
      finiteQuadBayesRisk P g hp.toPMF (finiteQuadPosteriorMean P g hp.toPMF) := by
    rw [finiteQuadBayesRisk_eq_posteriorMean_add]
    have hzero : ∑ x : 𝒳, finiteQuadMarginal P hp.toPMF x *
        (μClamp x - finiteQuadPosteriorMean P g hp.toPMF x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hx : 0 < finiteQuadMarginal P hp.toPMF x
        · have hm := finiteQuadPosteriorMean_mem_Icc P hg hp.toPMF hx
          simp [μClamp, min_eq_right hm.2, max_eq_right hm.1]
        · rw [le_antisymm (not_lt.mp hx) (finiteQuadMarginal_nonneg P hp.toPMF x), zero_mul]
    rw [hzero, add_zero]
  refine le_antisymm
    ((csInf_le (riskKernel_bddBelow P g XBox hp) ⟨μClamp, hμClamp_mem, rfl⟩).trans_eq
      ((riskKernel_eq_bayesRisk μClamp hp).trans hμClamp_risk))
    (le_csInf ⟨riskKernel P g μClamp p, μClamp, hμClamp_mem, rfl⟩ ?_)
  rintro _ ⟨δ, _, rfl⟩; dsimp only; rw [riskKernel_eq_bayesRisk δ hp]
  exact finiteQuadBayesRisk_posteriorMean_le P g hp.toPMF δ

section NonemptySpaces

variable [Nonempty Θ]

private lemma mem_targetIcc_univ (g : Θ → ℝ) (θ : Θ) :
    g θ ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty g)
      (Finset.univ.sup' Finset.univ_nonempty g) :=
  ⟨Finset.inf'_le g (Finset.mem_univ θ), Finset.le_sup' g (Finset.mem_univ θ)⟩

private lemma targetIcc_le (g : Θ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g ≤ Finset.univ.sup' Finset.univ_nonempty g :=
  let ⟨θ₀⟩ := ‹Nonempty Θ›; (mem_targetIcc_univ g θ₀).1.trans (mem_targetIcc_univ g θ₀).2

private lemma sSup_riskKernel_simplex_eq_iSup (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) :
    sSup ((fun p ↦ riskKernel P g δ p) '' {p : Θ → ℝ | IsProbDist p}) =
      ⨆ θ : Θ, finiteQuadRisk P g δ θ := by
  classical
  set YSimp : Set (Θ → ℝ) := {p : Θ → ℝ | IsProbDist p}
  have hY_ne : YSimp.Nonempty :=
    let ⟨θ₀⟩ := ‹Nonempty Θ›; ⟨fun θ ↦ if θ = θ₀ then 1 else 0, isProbDist_ite_eq θ₀⟩
  have hle_M : ∀ p ∈ YSimp, riskKernel P g δ p ≤ ⨆ θ : Θ, finiteQuadRisk P g δ θ := fun p hp ↦
    (Finset.sum_le_sum fun θ _ ↦
      mul_le_mul_of_nonneg_left (le_ciSup (finiteQuadRisk_bddAbove P g δ) θ) (hp.nonneg θ)).trans_eq
      (by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul])
  have hbdd_im : BddAbove ((fun p ↦ riskKernel P g δ p) '' YSimp) :=
    ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hle_M p hp⟩
  refine le_antisymm (csSup_le (hY_ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hle_M p hp))
    (ciSup_le fun θ₀ ↦ ?_)
  let p₀ : Θ → ℝ := fun θ ↦ if θ = θ₀ then 1 else 0
  have heval : riskKernel P g δ p₀ = finiteQuadRisk P g δ θ₀ := by simp [riskKernel, p₀]
  rw [← heval]; exact le_csSup hbdd_im ⟨p₀, isProbDist_ite_eq θ₀, rfl⟩

private lemma finiteQuadMinimaxValue_eq_gameMinimax (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    let a := Finset.univ.inf' Finset.univ_nonempty g
    let b := Finset.univ.sup' Finset.univ_nonempty g
    finiteQuadMinimaxValue P g =
      GameTheory.minimaxValue {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
        {p : Θ → ℝ | IsProbDist p} (riskKernel P g) := by
  intro a b
  set XBox : Set (𝒳 → ℝ) := {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
  set YSimp : Set (Θ → ℝ) := {p : Θ → ℝ | IsProbDist p}
  have hX_ne : XBox.Nonempty := ⟨fun _ ↦ a, fun _ ↦ Set.left_mem_Icc.mpr (targetIcc_le g)⟩
  have hbdd_box : BddBelow ((fun δ ↦ sSup ((fun p ↦ riskKernel P g δ p) '' YSimp)) '' XBox) :=
    ⟨0, by rintro _ ⟨δ, _, rfl⟩; dsimp only; rw [sSup_riskKernel_simplex_eq_iSup]
           let ⟨θ₀⟩ := ‹Nonempty Θ›
           exact (finiteQuadRisk_nonneg P g δ θ₀).trans
             (le_ciSup (finiteQuadRisk_bddAbove P g δ) θ₀)⟩
  rw [finiteQuadMinimaxValue_def, GameTheory.minimaxValue_def]
  refine le_antisymm (le_csInf (hX_ne.image _) ?_) (le_ciInf fun δ ↦ ?_)
  · rintro _ ⟨δ, _, rfl⟩; dsimp only; rw [sSup_riskKernel_simplex_eq_iSup]
    exact ciInf_le (iSup_finiteQuadRisk_bddBelow P g) δ
  · let δ' : 𝒳 → ℝ := fun x ↦ max a (min b (δ x))
    have hδ' : δ' ∈ XBox := fun x ↦ ⟨le_max_left a _, max_le (targetIcc_le g) (min_le_left b _)⟩
    calc sInf ((fun δ₀ ↦ sSup ((fun p ↦ riskKernel P g δ₀ p) '' YSimp)) '' XBox)
        ≤ sSup ((fun p ↦ riskKernel P g δ' p) '' YSimp) := csInf_le hbdd_box ⟨δ', hδ', rfl⟩
      _ = ⨆ θ : Θ, finiteQuadRisk P g δ' θ := sSup_riskKernel_simplex_eq_iSup P g δ'
      _ ≤ ⨆ θ : Θ, finiteQuadRisk P g δ θ := ciSup_le fun θ ↦
          (finiteQuadRisk_clamp_le P (mem_targetIcc_univ g) δ θ).trans
            (le_ciSup (finiteQuadRisk_bddAbove P g δ) θ)

private lemma finiteQuadMaximinValue_eq_gameMaximin (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    let a := Finset.univ.inf' Finset.univ_nonempty g
    let b := Finset.univ.sup' Finset.univ_nonempty g
    finiteQuadMaximinValue P g =
      GameTheory.maximinValue {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
        {p : Θ → ℝ | IsProbDist p} (riskKernel P g) := by
  intro a b
  set XBox : Set (𝒳 → ℝ) := {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
  set YSimp : Set (Θ → ℝ) := {p : Θ → ℝ | IsProbDist p}
  have hg := mem_targetIcc_univ g; have hab := targetIcc_le g
  have hY_ne : YSimp.Nonempty :=
    let ⟨θ₀⟩ := ‹Nonempty Θ›; ⟨(PMF.pure θ₀).toProbDist, (PMF.pure θ₀).isProbDist_toProbDist⟩
  have hpmf_bound : ∀ π : PMF Θ,
      finiteQuadBayesRisk P g π (finiteQuadPosteriorMean P g π) ≤ (b - a) ^ 2 := fun π ↦ by
    refine (finiteQuadBayesRisk_posteriorMean_le P g π (fun _ ↦ a)).trans ?_
    calc finiteQuadBayesRisk P g π (fun _ ↦ a)
        = ∑ θ : Θ, (π θ).toReal * ∑ x : 𝒳, (P θ x).toReal * (a - g θ) ^ 2 := by
          simp only [finiteQuadBayesRisk_apply]
      _ ≤ ∑ θ : Θ, (π θ).toReal * ∑ x : 𝒳, (P θ x).toReal * (b - a) ^ 2 := by
          refine Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
          have hpos : 0 ≤ (b - g θ) * (b + g θ - 2 * a) :=
            mul_nonneg (sub_nonneg.mpr (hg θ).2) (by linarith [(hg θ).1, (hg θ).2])
          linarith
      _ = (b - a) ^ 2 := by
          simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hbdd_pmf : BddAbove (Set.range fun π : PMF Θ ↦ ⨅ δ : 𝒳 → ℝ, finiteQuadBayesRisk P g π δ) :=
    ⟨(b - a) ^ 2, by rintro _ ⟨π, rfl⟩; dsimp only
                     rw [iInf_finiteQuadBayesRisk_eq_posteriorMean]; exact hpmf_bound π⟩
  have hbdd_simp : BddAbove ((fun p ↦ sInf ((fun δ ↦ riskKernel P g δ p) '' XBox)) '' YSimp) :=
    ⟨(b - a) ^ 2, by rintro _ ⟨p, hp, rfl⟩; dsimp only
                     rw [sInf_riskKernel_box_eq_posteriorMean P g hg hp hab]
                     exact hpmf_bound hp.toPMF⟩
  rw [finiteQuadMaximinValue_def, GameTheory.maximinValue_def]
  refine le_antisymm (ciSup_le fun π ↦ ?_) (csSup_le (hY_ne.image _) ?_)
  · have heq := sInf_riskKernel_box_eq_posteriorMean P g hg π.isProbDist_toProbDist hab
    rw [π.toPMF_toProbDist] at heq
    rw [iInf_finiteQuadBayesRisk_eq_posteriorMean, ← heq]
    exact le_csSup hbdd_simp ⟨π.toProbDist, π.isProbDist_toProbDist, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; dsimp only
    rw [sInf_riskKernel_box_eq_posteriorMean P g hg hp hab,
      ← iInf_finiteQuadBayesRisk_eq_posteriorMean]
    exact le_ciSup hbdd_pmf hp.toPMF

private lemma exists_saddle_box_simplex (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    let a := Finset.univ.inf' Finset.univ_nonempty g
    let b := Finset.univ.sup' Finset.univ_nonempty g
    ∃ pStar ∈ {p : Θ → ℝ | IsProbDist p},
      sInf ((fun δ ↦ riskKernel P g δ pStar) '' {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}) =
        GameTheory.minimaxValue {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
          {p : Θ → ℝ | IsProbDist p} (riskKernel P g) ∧
      GameTheory.maximinValue {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
        {p : Θ → ℝ | IsProbDist p} (riskKernel P g) =
      GameTheory.minimaxValue {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
        {p : Θ → ℝ | IsProbDist p} (riskKernel P g) := by
  intro a b
  set XBox : Set (𝒳 → ℝ) := {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
  set YSimp : Set (Θ → ℝ) := {p : Θ → ℝ | IsProbDist p}
  have hX_ne : XBox.Nonempty := ⟨fun _ ↦ a, fun _ ↦ Set.left_mem_Icc.mpr (targetIcc_le g)⟩
  have hX_conv : Convex ℝ XBox := by
    have : XBox = Set.pi Set.univ fun _ : 𝒳 ↦ Set.Icc a b := by
      ext δ; simp only [XBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [this]; exact convex_pi fun _ _ ↦ convex_Icc a b
  have hY_ne : YSimp.Nonempty :=
    let ⟨θ₀⟩ := ‹Nonempty Θ›; ⟨(PMF.pure θ₀).toProbDist, (PMF.pure θ₀).isProbDist_toProbDist⟩
  have hY_comp : IsCompact YSimp := by
    have hY_eq : YSimp =
        (Set.pi Set.univ fun _ : Θ ↦ Set.Icc (0 : ℝ) 1) ∩ {p : Θ → ℝ | ∑ θ : Θ, p θ = 1} := by
      ext p; simp only [YSimp, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, true_implies, isProbDist_iff]
      exact ⟨fun ⟨h0, hsum⟩ ↦ ⟨fun θ ↦ ⟨h0 θ, (isProbDist_iff.mpr ⟨h0, hsum⟩).le_one θ⟩, hsum⟩,
        fun ⟨h01, hsum⟩ ↦ ⟨fun θ ↦ (h01 θ).1, hsum⟩⟩
    rw [hY_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun θ _ ↦ continuous_apply θ) continuous_const)
  have hY_conv : Convex ℝ YSimp := by
    intro p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ hsum
    rw [Set.mem_ofPred_eq, isProbDist_iff] at hp₁ hp₂ ⊢
    refine ⟨fun θ ↦ add_nonneg (mul_nonneg hc₁ (hp₁.1 θ)) (mul_nonneg hc₂ (hp₂.1 θ)), ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp₁.2, hp₂.2, mul_one, hsum]
  have hqconv : ∀ p ∈ YSimp, QuasiconvexOn ℝ XBox (fun δ ↦ riskKernel P g δ p) :=
    fun p hp ↦ ConvexOn.quasiconvexOn ⟨hX_conv, fun δ₁ _ δ₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ by
      dsimp [riskKernel]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun θ _ ↦ ?_
      simp only [finiteQuadRisk_apply, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hsq : p θ * (P θ x).toReal * (c₁ * δ₁ x + c₂ * δ₂ x - g θ) ^ 2 ≤
          p θ * (P θ x).toReal * (c₁ * (δ₁ x - g θ) ^ 2 + c₂ * (δ₂ x - g θ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_sub_convex_ineq hc₁ hc₂ hsum)
          (mul_nonneg (hp.nonneg θ) ENNReal.toReal_nonneg)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
  have husc : ∀ δ ∈ XBox, UpperSemicontinuousOn (fun p ↦ riskKernel P g δ p) YSimp := fun δ _ ↦
    (continuous_finsetSum _ fun θ _ ↦
      (continuous_apply θ).mul continuous_const).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ δ ∈ XBox, QuasiconcaveOn ℝ YSimp (fun p ↦ riskKernel P g δ p) :=
    fun δ _ ↦ ConcaveOn.quasiconcaveOn ⟨hY_conv, fun p₁ _ p₂ _ c₁ c₂ _ _ _ ↦ le_of_eq <| by
      dsimp [riskKernel]; simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  exact Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
    hX_ne hY_ne hY_comp (fun p hp ↦ riskKernel_bddBelow P g XBox hp)
    (fun p _ ↦ (continuous_riskKernel_fst P g p).continuousOn.lowerSemicontinuousOn)
    hqconv husc hqconc

/-- **Finite quadratic Sion minimax theorem**: on finite nonempty parameter and observation
spaces $\Theta$ and $\mathcal{X}$, the minimax and maximin quadratic risks coincide:
$\inf_\delta \sup_\theta R(\theta, \delta) = \sup_\pi \inf_\delta r(\pi, \delta)$. -/
theorem finiteQuadMinimax_eq_maximin (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    finiteQuadMinimaxValue P g = finiteQuadMaximinValue P g := by
  obtain ⟨_, _, _, heq⟩ := exists_saddle_box_simplex P g
  rw [finiteQuadMinimaxValue_eq_gameMinimax, finiteQuadMaximinValue_eq_gameMaximin, heq.symm]

/-- **Existence of a least favorable prior**: on finite nonempty $\Theta$ and $\mathcal{X}$, there
exists a prior $\pi^* : \mathrm{PMF}(\Theta)$ whose Bayes risk $r(\pi^*, \delta_{\pi^*})$ equals
the minimax quadratic risk. -/
theorem exists_finiteQuadLeastFavorablePrior (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    ∃ πStar : PMF Θ,
      finiteQuadBayesRisk P g πStar (finiteQuadPosteriorMean P g πStar) =
        finiteQuadMinimaxValue P g := by
  obtain ⟨pStar, hpStar, hsInf, _⟩ := exists_saddle_box_simplex P g
  refine ⟨hpStar.toPMF, ?_⟩
  rw [← sInf_riskKernel_box_eq_posteriorMean P g (mem_targetIcc_univ g) hpStar (targetIcc_le g),
    finiteQuadMinimaxValue_eq_gameMinimax]
  exact hsInf

end NonemptySpaces

/-- **Posterior-mean characterization of minimax estimators**: if $\delta^*$ is minimax and
$\pi^*$ is a least favorable prior attaining the minimax value, then
$\delta^*(x) = \delta_{\pi^*}(x)$ at every observation $x \in \mathcal{X}$ with strictly positive
marginal probability $m_{\pi^*}(x) > 0$. -/
theorem finiteQuadMinimax_eq_posteriorMean_of_marginal_pos (P : Θ → PMF 𝒳) (g : Θ → ℝ)
    {δStar : 𝒳 → ℝ} {πStar : PMF Θ}
    (hδ : (⨆ θ : Θ, finiteQuadRisk P g δStar θ) = finiteQuadMinimaxValue P g)
    (hπ : finiteQuadBayesRisk P g πStar (finiteQuadPosteriorMean P g πStar) =
      finiteQuadMinimaxValue P g) :
    ∀ x : 𝒳, 0 < finiteQuadMarginal P πStar x →
      δStar x = finiteQuadPosteriorMean P g πStar x := by
  have hbayes_le : finiteQuadBayesRisk P g πStar δStar ≤
      finiteQuadBayesRisk P g πStar (finiteQuadPosteriorMean P g πStar) :=
    (Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (finiteQuadRisk_bddAbove P g δStar) θ) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one πStar, one_mul, hδ, hπ])
  rw [finiteQuadBayesRisk_eq_posteriorMean_add] at hbayes_le
  have hterm_eq := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (finiteQuadMarginal_nonneg P πStar x) (sq_nonneg _)).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (finiteQuadMarginal_nonneg P πStar x) (sq_nonneg _)))
  exact fun x hx ↦ (mul_eq_zero.mp (hterm_eq x (Finset.mem_univ x))).elim
    (fun hm0 ↦ absurd hm0 hx.ne') (fun hsq0 ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end MinimaxDuality

section MinimaxEstimator

variable {Θ 𝒳 : Type*} [Fintype 𝒳] [Nonempty Θ]

/-- **Existence of a minimax quadratic estimator**: on finite nonempty $\Theta$ and $\mathcal{X}$,
there exists an estimator $\delta^* : \mathcal{X} \to \mathbb{R}$ attaining the minimax quadratic
risk. -/
theorem exists_finiteQuadMinimax_estimator (P : Θ → PMF 𝒳) (g : Θ → ℝ) [Finite Θ] :
    ∃ δStar : 𝒳 → ℝ, (⨆ θ : Θ, finiteQuadRisk P g δStar θ) = finiteQuadMinimaxValue P g := by
  have : Fintype Θ := Fintype.ofFinite Θ
  let a := Finset.univ.inf' Finset.univ_nonempty g
  let b := Finset.univ.sup' Finset.univ_nonempty g
  set XBox : Set (𝒳 → ℝ) := {δ : 𝒳 → ℝ | ∀ x : 𝒳, δ x ∈ Set.Icc a b}
  have hX_ne : XBox.Nonempty := ⟨fun _ ↦ a, fun _ ↦ Set.left_mem_Icc.mpr (targetIcc_le g)⟩
  have hX_comp : IsCompact XBox := by
    have : XBox = Set.pi Set.univ fun _ : 𝒳 ↦ Set.Icc a b := by
      ext δ; simp only [XBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [this]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let W : (𝒳 → ℝ) → ℝ := fun δ ↦ ⨆ θ : Θ, finiteQuadRisk P g δ θ
  have hW_eq : W = fun δ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun θ ↦ finiteQuadRisk P g δ θ) := by
    ext δ; exact le_antisymm
      (ciSup_le fun θ ↦ Finset.le_sup' (fun θ' ↦ finiteQuadRisk P g δ θ') (Finset.mem_univ θ))
      (Finset.sup'_le _ _ fun θ _ ↦ le_ciSup (finiteQuadRisk_bddAbove P g δ) θ)
  have hW_cont : Continuous W := hW_eq ▸ Continuous.finset_sup'_apply Finset.univ_nonempty
    fun θ _ ↦ continuous_finsetSum _ fun x _ ↦ continuous_const.mul
      (((continuous_apply x).sub continuous_const).pow 2)
  obtain ⟨δStar, _, hmin⟩ := hX_comp.exists_isMinOn hX_ne hW_cont.continuousOn
  refine ⟨δStar, le_antisymm ?_ (ciInf_le (iSup_finiteQuadRisk_bddBelow P g) δStar)⟩
  rw [finiteQuadMinimaxValue_eq_gameMinimax, GameTheory.minimaxValue_def]
  refine le_csInf (hX_ne.image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩; dsimp only; rw [sSup_riskKernel_simplex_eq_iSup]; exact hmin hδ

end MinimaxEstimator

/-! ### Admissibility and bridge to Markov-kernel estimators -/

section AdmissibilityBridge

variable {Θ 𝒳 : Type*}

/-- **Finite-sample Bayes admissibility from unique Bayes minimizer**: if $\delta^*$ is the unique
minimizer of $r(\pi^*, \cdot)$ among real-valued estimators $\mathcal{X} \to \mathbb{R}$, then
no estimator $\delta : \mathcal{X} \to \mathbb{R}$ strictly risk-dominates $\delta^*$. -/
theorem finiteQuad_admissible_of_unique_bayes [Fintype Θ] [Fintype 𝒳]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (πStar : PMF Θ) (δStar : 𝒳 → ℝ)
    (hbayes : ∀ δ : 𝒳 → ℝ,
      finiteQuadBayesRisk P g πStar δStar ≤ finiteQuadBayesRisk P g πStar δ)
    (hunique : ∀ δ : 𝒳 → ℝ,
      finiteQuadBayesRisk P g πStar δ = finiteQuadBayesRisk P g πStar δStar → δ = δStar) :
    ¬ ∃ δ : 𝒳 → ℝ,
      (∀ θ : Θ, finiteQuadRisk P g δ θ ≤ finiteQuadRisk P g δStar θ) ∧
        ∃ θ₀ : Θ, finiteQuadRisk P g δ θ₀ < finiteQuadRisk P g δStar θ₀ := by
  rintro ⟨δ, hdom, θ₀, hlt⟩
  have hle : finiteQuadBayesRisk P g πStar δ ≤ finiteQuadBayesRisk P g πStar δStar :=
    Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hdom θ) ENNReal.toReal_nonneg
  have heq : δ = δStar := hunique δ (le_antisymm hle (hbayes δ))
  subst heq; exact lt_irrefl _ hlt

private lemma estimatorRisk_ofPMF_eq_lintegral [Fintype 𝒳] [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [Countable Θ] [MeasurableSingletonClass Θ]
    (ℓ : Θ → ℝ → ℝ≥0∞) (hℓ : ∀ θ : Θ, Measurable (ℓ θ)) (P : Θ → PMF 𝒳)
    (κ : Kernel 𝒳 ℝ) (θ : Θ) :
    estimatorRisk ℓ (Kernel.ofPMF P) κ θ =
      ∑ x : 𝒳, (∫⁻ y : ℝ, ℓ θ y ∂(κ x)) * P θ x := by
  rw [estimatorRisk_def, Kernel.comp_apply, Kernel.ofPMF_apply,
    Measure.lintegral_bind κ.aemeasurable (hℓ θ).aemeasurable, lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [PMF.toMeasure_apply_singleton (P θ) x (measurableSet_singleton x)]

private lemma estimatorRisk_ofPMF_deterministic [Fintype 𝒳] [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [Countable Θ] [MeasurableSingletonClass Θ]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) (hδ : Measurable δ) (θ : Θ) :
    estimatorRisk (fun θ' y ↦ ENNReal.ofReal ((y - g θ') ^ 2))
        (Kernel.ofPMF P) (Kernel.deterministic δ hδ) θ =
      ENNReal.ofReal (finiteQuadRisk P g δ θ) := by
  have hℓ : ∀ θ' : Θ, Measurable (fun y : ℝ ↦ ENNReal.ofReal ((y - g θ') ^ 2)) := fun θ' ↦
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).pow 2).measurable
  rw [estimatorRisk_ofPMF_eq_lintegral _ hℓ P (Kernel.deterministic δ hδ) θ,
    finiteQuadRisk_apply, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Kernel.deterministic_apply hδ x, lintegral_dirac' _ (hℓ θ), mul_comm,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((P θ).apply_ne_top x)]

private lemma jensen_conditional_mean_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hfin : (∫⁻ y : ℝ, ENNReal.ofReal ((y - c) ^ 2) ∂μ) < ∞) :
    ENNReal.ofReal (((∫ y : ℝ, y ∂μ) - c) ^ 2) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal ((y - c) ^ 2) ∂μ := by
  have hint_sq : Integrable (fun y : ℝ ↦ (y - c) ^ 2) μ := by
    refine ⟨((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable, ?_⟩
    have hnn : ∀ y : ℝ, (‖(y - c) ^ 2‖₊ : ℝ≥0∞) = ENNReal.ofReal ((y - c) ^ 2) := fun y ↦ by
      rw [Real.nnNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
    change (∫⁻ y : ℝ, (‖(y - c) ^ 2‖₊ : ℝ≥0∞) ∂μ) < ∞; simp_rw [hnn]; exact hfin
  have hint_id : Integrable (fun y : ℝ ↦ y) μ :=
    (((integrable_const 1).add (hint_sq.const_mul 2)).add
      (integrable_const (2 * c ^ 2))).mono' measurable_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        change |y| ≤ 1 + 2 * (y - c) ^ 2 + 2 * c ^ 2
        nlinarith [sq_abs y, sq_nonneg (|y| - 1), sq_nonneg (y - 2 * c)])
  have hjensen : ((∫ y : ℝ, y ∂μ) - c) ^ 2 ≤ ∫ y : ℝ, (y - c) ^ 2 ∂μ :=
    (sq_sub_convexOn c).map_integral_le ((continuous_id.sub continuous_const).pow 2).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_id hint_sq
  exact (ENNReal.ofReal_le_ofReal hjensen).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))

/-- **Randomized-to-deterministic admissibility bridge under squared-error loss**: if no
deterministic estimator $\delta : \mathcal{X} \to \mathbb{R}$ strictly risk-dominates $\delta^*$
in `finiteQuadRisk`, then `Kernel.deterministic δStar` is an admissible Markov-kernel estimator
(`ProbabilityTheory.IsAdmissibleEstimator`) among all randomized Markov kernels
$\kappa : \mathrm{Kernel}(\mathcal{X}, \mathbb{R})$ under squared-error loss
$(\theta, y) \mapsto \mathrm{ofReal}((y - g(\theta))^2)$. -/
theorem isAdmissibleEstimator_deterministic_of_finiteQuad [Finite Θ] [Fintype 𝒳]
    [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass 𝒳]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δStar : 𝒳 → ℝ) (hδStar : Measurable δStar)
    (hadm : ¬ ∃ δ : 𝒳 → ℝ,
      (∀ θ : Θ, finiteQuadRisk P g δ θ ≤ finiteQuadRisk P g δStar θ) ∧
        ∃ θ₀ : Θ, finiteQuadRisk P g δ θ₀ < finiteQuadRisk P g δStar θ₀) :
    IsAdmissibleEstimator (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2))
      (Kernel.ofPMF P) (Kernel.deterministic δStar hδStar) := by
  let ℓ : Θ → ℝ → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2)
  have hℓ : ∀ θ : Θ, Measurable (ℓ θ) := fun θ ↦
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).pow 2).measurable
  refine isAdmissibleEstimator_iff.mpr ⟨inferInstance, ?_⟩
  rintro ⟨κ', hκ', hstrict⟩
  rcases strictlyRiskDominates_iff.mp hstrict with ⟨hdom, θ₀, hlt⟩
  let δ' : 𝒳 → ℝ := fun x ↦ ∫ y : ℝ, y ∂(κ' x)
  have hrisk_le : ∀ θ : Θ,
      ENNReal.ofReal (finiteQuadRisk P g δ' θ) ≤ estimatorRisk ℓ (Kernel.ofPMF P) κ' θ := by
    intro θ
    have hκ'_lt_top : estimatorRisk ℓ (Kernel.ofPMF P) κ' θ < ∞ :=
      (riskDominates_iff.mp hdom θ).trans_lt
        (by rw [estimatorRisk_ofPMF_deterministic]; exact ENNReal.ofReal_lt_top)
    rw [estimatorRisk_ofPMF_eq_lintegral ℓ hℓ P κ' θ] at hκ'_lt_top ⊢
    rw [finiteQuadRisk_apply, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hpx : P θ x = 0
    · simp [hpx]
    · have hterm_lt_top : (∫⁻ y : ℝ, ℓ θ y ∂(κ' x)) * P θ x < ∞ :=
        (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ x)).trans_lt hκ'_lt_top
      have hint_lt_top : (∫⁻ y : ℝ, ℓ θ y ∂(κ' x)) < ∞ := by
        by_contra! htop
        rw [top_le_iff.mp htop, ENNReal.top_mul hpx] at hterm_lt_top; exact lt_irrefl _ hterm_lt_top
      rw [mul_comm (P θ x).toReal, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_toReal ((P θ).apply_ne_top x), mul_comm _ (P θ x),
        mul_comm (∫⁻ y : ℝ, ℓ θ y ∂(κ' x)) (P θ x)]
      exact mul_le_mul_right (jensen_conditional_mean_le (μ := κ' x) (c := g θ) hint_lt_top)
        (P θ x)
  exact hadm ⟨δ', fun θ ↦ (ENNReal.ofReal_le_ofReal_iff (finiteQuadRisk_nonneg P g δStar θ)).mp
      ((hrisk_le θ).trans ((riskDominates_iff.mp hdom θ).trans_eq
        (estimatorRisk_ofPMF_deterministic P g δStar hδStar θ))),
    θ₀, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (finiteQuadRisk_nonneg P g δ' θ₀)).mp
      ((hrisk_le θ₀).trans_lt
        (hlt.trans_eq (estimatorRisk_ofPMF_deterministic P g δStar hδStar θ₀)))⟩

/-- **Unique-Bayes admissibility for randomized Markov kernels**: if $\delta^*$ is the unique
minimizer of $r(\pi^*, \cdot)$ among real-valued estimators, then `Kernel.deterministic δStar`
is admissible among all Markov kernels $\mathcal{X} \rightsquigarrow \mathbb{R}$ under
squared-error loss. -/
theorem isAdmissibleEstimator_deterministic_of_unique_bayes [Fintype Θ] [Fintype 𝒳]
    [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass Θ] [MeasurableSingletonClass 𝒳]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (πStar : PMF Θ) (δStar : 𝒳 → ℝ) (hδStar : Measurable δStar)
    (hbayes : ∀ δ : 𝒳 → ℝ,
      finiteQuadBayesRisk P g πStar δStar ≤ finiteQuadBayesRisk P g πStar δ)
    (hunique : ∀ δ : 𝒳 → ℝ,
      finiteQuadBayesRisk P g πStar δ = finiteQuadBayesRisk P g πStar δStar → δ = δStar) :
    IsAdmissibleEstimator (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2))
      (Kernel.ofPMF P) (Kernel.deterministic δStar hδStar) :=
  isAdmissibleEstimator_deterministic_of_finiteQuad P g δStar hδStar
    (finiteQuad_admissible_of_unique_bayes P g πStar δStar hbayes hunique)

end AdmissibilityBridge

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Nontrivial binary-channel minimax and admissibility witness**: on $\Theta = \mathrm{Fin}\,2$
and $\mathcal{X} = \mathrm{Fin}\,2$ with symmetric channel crossover probability $1/4$ and
target $g(0) = 0, g(1) = 1$, there exist a minimax estimator $\delta^*$ and least favorable uniform
prior $\pi^*$ attaining common strictly positive minimax and maximin value $3/16$, $\delta^*$ is
an admissible Markov kernel under squared-error loss, and $\delta^*$ strictly risk-dominates the
plug-in rule $x \mapsto \mathbf{1}_{x = 1}$ (which has constant risk $1/4$ and is inadmissible). -/
theorem exists_nontrivial_finiteQuadMinimax_saddle :
    ∃ (P : Fin 2 → PMF (Fin 2)) (g : Fin 2 → ℝ) (δStar : Fin 2 → ℝ) (πStar : PMF (Fin 2)),
      0 < finiteQuadMinimaxValue P g ∧
        finiteQuadMinimaxValue P g = finiteQuadMaximinValue P g ∧
        (⨆ θ : Fin 2, finiteQuadRisk P g δStar θ) = finiteQuadMinimaxValue P g ∧
        finiteQuadBayesRisk P g πStar (finiteQuadPosteriorMean P g πStar) =
          finiteQuadMinimaxValue P g ∧
        IsAdmissibleEstimator (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2))
          (Kernel.ofPMF P) (Kernel.deterministic δStar (measurable_of_countable δStar)) ∧
        ∃ δBad : Fin 2 → ℝ,
          (∀ θ : Fin 2, finiteQuadRisk P g δStar θ < finiteQuadRisk P g δBad θ) ∧
            ¬ IsAdmissibleEstimator (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2))
              (Kernel.ofPMF P) (Kernel.deterministic δBad (measurable_of_countable δBad)) := by
  let P : Fin 2 → PMF (Fin 2) := fun θ ↦
    if θ = 0 then (isProbDist_binaryPrior (p := 3 / 4) (by norm_num) (by norm_num)).toPMF
    else (isProbDist_binaryPrior (p := 1 / 4) (by norm_num) (by norm_num)).toPMF
  let g : Fin 2 → ℝ := fun θ ↦ if θ = 0 then 0 else 1
  let δStar : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 / 4 else 3 / 4
  let πStar : PMF (Fin 2) :=
    (isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
  let δBad : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hm : ∀ x : Fin 2, finiteQuadMarginal P πStar x = 1 / 2 := fun x ↦ by
    fin_cases x <;> rw [finiteQuadMarginal_apply, Fin.sum_univ_two] <;> simp [P, πStar] <;> norm_num
  have hpost : finiteQuadPosteriorMean P g πStar = δStar := by
    ext x; fin_cases x <;> dsimp <;>
      rw [finiteQuadPosteriorMean_of_pos P g πStar (by linarith [hm 0, hm 1]), hm,
        Fin.sum_univ_two] <;> simp [P, g, δStar, πStar] <;> norm_num
  have hr : ∀ θ : Fin 2, finiteQuadRisk P g δStar θ = 3 / 16 := fun θ ↦ by
    fin_cases θ <;> rw [finiteQuadRisk_apply, Fin.sum_univ_two] <;>
      simp [P, g, δStar] <;> norm_num
  have hsup : (⨆ θ : Fin 2, finiteQuadRisk P g δStar θ) = 3 / 16 :=
    le_antisymm (ciSup_le fun θ ↦ (hr θ).le)
      ((hr 0).symm ▸ le_ciSup (finiteQuadRisk_bddAbove P g δStar) (0 : Fin 2))
  have hbayes_val : finiteQuadBayesRisk P g πStar δStar = 3 / 16 := by
    rw [finiteQuadBayesRisk_def, Fin.sum_univ_two, hr 0, hr 1]; simp [πStar]; norm_num
  have hminimax_val : finiteQuadMinimaxValue P g = 3 / 16 :=
    le_antisymm ((ciInf_le (iSup_finiteQuadRisk_bddBelow P g) δStar).trans_eq hsup)
      (le_ciInf fun δ ↦ by
        have h1 : (3 / 16 : ℝ) ≤ finiteQuadBayesRisk P g πStar δ := by
          rw [← hbayes_val, ← hpost]; exact finiteQuadBayesRisk_posteriorMean_le P g πStar δ
        refine h1.trans ((Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
          (le_ciSup (finiteQuadRisk_bddAbove P g δ) θ) ENNReal.toReal_nonneg).trans_eq ?_)
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one πStar, one_mul])
  have hadm : IsAdmissibleEstimator (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2))
      (Kernel.ofPMF P) (Kernel.deterministic δStar (measurable_of_countable δStar)) := by
    refine isAdmissibleEstimator_deterministic_of_unique_bayes P g πStar δStar
      (measurable_of_countable δStar)
      (fun δ ↦ by rw [← hpost]; exact finiteQuadBayesRisk_posteriorMean_le P g πStar δ)
      fun δ heq ↦ ?_
    have hadd := finiteQuadBayesRisk_eq_posteriorMean_add P g πStar δ
    rw [hpost, heq, Fin.sum_univ_two, hm 0, hm 1] at hadd
    ext x; fin_cases x <;> dsimp <;>
      nlinarith [sq_nonneg (δ 0 - δStar 0), sq_nonneg (δ 1 - δStar 1)]
  have hbad : ∀ θ : Fin 2, finiteQuadRisk P g δBad θ = 1 / 4 := fun θ ↦ by
    fin_cases θ <;> rw [finiteQuadRisk_apply, Fin.sum_univ_two] <;> simp [P, g, δBad]; norm_num
  have hstrict_bad : ∀ θ : Fin 2, finiteQuadRisk P g δStar θ < finiteQuadRisk P g δBad θ :=
    fun θ ↦ by linarith [hr θ, hbad θ]
  have hnot_adm : ¬ IsAdmissibleEstimator (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2))
      (Kernel.ofPMF P) (Kernel.deterministic δBad (measurable_of_countable δBad)) := by
    intro hbad_adm
    refine hbad_adm.not_strictlyRiskDominates
      (κ' := Kernel.deterministic δStar (measurable_of_countable δStar))
      (strictlyRiskDominates_iff.mpr ⟨riskDominates_iff.mpr fun θ ↦ ?_, 0, ?_⟩) <;>
      rw [estimatorRisk_ofPMF_deterministic, estimatorRisk_ofPMF_deterministic]
    · exact ENNReal.ofReal_le_ofReal (hstrict_bad θ).le
    · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (finiteQuadRisk_nonneg P g δStar 0)).mpr
        (hstrict_bad 0)
  refine ⟨P, g, δStar, πStar, by linarith [hminimax_val], finiteQuadMinimax_eq_maximin P g,
    hsup.trans hminimax_val.symm, by rw [hpost, hbayes_val, hminimax_val],
    hadm, δBad, hstrict_bad, hnot_adm⟩

/-- **Sharpness of positive marginal probability for Bayes uniqueness**: when an observation
$x = 1$ has zero marginal probability under $\pi^*$, two distinct estimators $\delta_0 \ne \delta_1$
can both minimize $r(\pi^*, \cdot)$ with zero Bayes risk, showing that the condition
$m_{\pi^*}(x) > 0$ cannot be omitted from posterior-mean uniqueness. -/
theorem exists_finiteQuadPosteriorMean_nonunique_of_zero_marginal :
    ∃ (P : Fin 2 → PMF (Fin 2)) (g : Fin 2 → ℝ) (πStar : PMF (Fin 2))
      (δ₀ δ₁ : Fin 2 → ℝ),
      finiteQuadMarginal P πStar 1 = 0 ∧
        δ₀ ≠ δ₁ ∧
        finiteQuadBayesRisk P g πStar δ₀ = 0 ∧
        finiteQuadBayesRisk P g πStar δ₁ = 0 :=
  ⟨fun _ ↦ PMF.pure 0, fun _ ↦ 0, PMF.pure 0, fun _ ↦ 0,
    fun x ↦ if x = 0 then 0 else 1, by simp [finiteQuadMarginal_apply], fun h ↦ by
      have h1 := congrFun h 1; simp at h1,
    by simp [finiteQuadBayesRisk_apply], by simp [finiteQuadBayesRisk_apply]⟩

end Witnesses

end ProbabilityTheory
