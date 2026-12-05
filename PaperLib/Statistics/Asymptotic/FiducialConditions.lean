module

public import PaperLib.Statistics.Asymptotic.FiducialAsymptotics
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Domain-Scoped i.i.d. Fiducial Bernstein–von Mises Conditions

This module defines `PaperLib.Statistics.FiducialBvMConditions`, formalizing the domain-scoped,
density-coupled i.i.d. regularity bundle for the localized generalized fiducial Bernstein–von Mises
theorem:

1. Every parametric quantity and assumption is scoped to an open parameter domain
   `paramDomain : Set (EuclideanSpace ℝ I₀)` containing `Metric.closedBall θ₀ D`.
2. A single i.i.d. sampling experiment `P₀ : EuclideanSpace ℝ I₀ → Measure Ω₀` is coupled
   explicitly to the per-observation density `p₀ · θ` (`θ ∈ paramDomain`) via
   `P₀ θ = dataRef₀.withDensity (fun x ↦ ENNReal.ofReal (p₀ x θ))` with `SigmaFinite dataRef₀`
   and joint measurability on `Ω₀ × paramDomain`; sample-size-`m n` likelihoods
   `∏ k : Fin (m n), p₀ (ω k) θ` induce the `m n`-fold product measure
   `Measure.pi fun _ : Fin (m n) ↦ P₀ θ`.
3. Both split likelihood factors `p₁ n · θ` and `p₂ n · θ` induce genuine finite measures
   `P^1_θ` and `P^2_θ` with respect to `Measure.pi fun _ : Fin (m n) ↦ dataRef₀` for every
   `θ ∈ paramDomain`, and the dominating majorant `γ` is nonnegative and Lebesgue integrable.
4. Assumption A5 includes both the `P^⊗(m n)_θ` and `P^1_θ` exponential test error bounds with
   the rate factor `m n * min (dist θ θ₀ ^ 2) 1`.

## Main declarations

* `PaperLib.Statistics.FiducialBvMConditions`: i.i.d., domain-scoped, density-coupled regularity
  bundle for Assumptions A1–A5.
* `PaperLib.Statistics.FiducialBvMConditions.P`,
  `PaperLib.Statistics.FiducialBvMConditions.dataRef`,
  `PaperLib.Statistics.FiducialBvMConditions.r`,
  `PaperLib.Statistics.FiducialBvMConditions.score`,
  `PaperLib.Statistics.FiducialBvMConditions.p`: derived `m n`-fold product sampling measures,
  reference measures, local scaling rate `Real.sqrt (m n)`, additive score, and product
  likelihood.
* `PaperLib.Statistics.FiducialBvMConditions.posDef_fisher`,
  `PaperLib.Statistics.FiducialBvMConditions.hr_pos`,
  `PaperLib.Statistics.FiducialBvMConditions.hr_top`,
  `PaperLib.Statistics.FiducialBvMConditions.isProbabilityMeasure_sample`,
  `PaperLib.Statistics.FiducialBvMConditions.sample_eq_withDensity`,
  `PaperLib.Statistics.FiducialBvMConditions.measurable_p_indicator`,
  `PaperLib.Statistics.FiducialBvMConditions.shifted_mem_closedBall`,
  `PaperLib.Statistics.FiducialBvMConditions.shifted_mem_paramDomain`,
  `PaperLib.Statistics.FiducialBvMConditions.p_nonneg_of_mem`,
  `PaperLib.Statistics.FiducialBvMConditions.exists_exp_test_bound_of_dist`: structural properties
  and uniform outer-ball exponential test bounds under standard Lean axioms.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge Series in Statistical and Probabilistic
  Mathematics, vol. 3, Cambridge University Press, 1998, Chapters 7 and 10.
  ISBN 978-0-521-78450-4. DOI: `10.1017/CBO9780511802256`.
* J. Hannig, *On Generalized Fiducial Inference*, Statistica Sinica, vol. 19, no. 2, 2009,
  pp. 491–544.
* J. Hannig, H. Iyer, R. C. S. Lai, and T. C. M. Lee, *Generalized Fiducial Inference: A Review
  and New Results*, Journal of the American Statistical Association, vol. 111, no. 515, 2016,
  pp. 1346–1361. DOI: `10.1080/01621459.2016.1165102`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics

/-! ### 1. Domain-Scoped, Density-Coupled i.i.d. Fiducial BvM Conditions -/

section FiducialBvMConditions

universe u v

/-- Domain-scoped, density-coupled i.i.d. regularity conditions A1–A5 for the localized
generalized fiducial Bernstein–von Mises theorem:
* **Domain & Reference (`hParamOpen`, `hθ₀Mem`, `hD`, `hBallSub`, `hDataRefSigmaFinite`)**:
  `paramDomain` is an open subset of `EuclideanSpace ℝ I₀` containing
  `Metric.closedBall θ₀ D` with `D > 0`, and `dataRef₀` is `σ`-finite on `Ω₀`.
* **A1 (`hA1`, `hm_pos`, `hm_top`, `hΔ`)**: The single-observation experiment `P₀` is
  differentiable in quadratic mean at `θ₀` with score `score₀` and positive-definite Fisher
  information `fisherInfo`; sample sizes satisfy `1 ≤ m n` and `m n → +∞`.
* **Density Coupling & Splitting (`hp0Meas`, `hp0Nonneg`, `hP0_density`, `hp1Meas`, `hp2Meas`,
  `hpFact`, `hp1Nonneg`, `hp2Nonneg`, `hP1Finite`, `hP2Finite`)**: For `θ ∈ paramDomain`, `P₀ θ`
  has `dataRef₀`-density `p₀ · θ`, and the `m n`-fold product likelihood `∏ k, p₀ (ω k) θ`
  factorizes as `p₁ n ω θ * p₂ n ω θ`, with both factors defining finite measures `P^1_θ`,
  `P^2_θ` with respect to `Measure.pi fun _ : Fin (m n) ↦ dataRef₀`.
* **A2–A3 (`hLimMeas`, `hJPos`, `hA2`, `hA3`)**: `J n ω θ` is strictly positive on
  `Metric.closedBall θ₀ D`, converges uniformly in relative error on `Metric.closedBall θ₀ D`
  to `limPrior` in `(Measure.pi fun _ ↦ P₀ θ₀)`-probability, and `limPrior` is continuous and
  positive at `θ₀`.
* **A4 (`hJNonneg`, `hJMeas`, `hGammaNonneg`, `hGammaInt`, `hA4`)**: `p₂ n ω θ * J n ω θ ≤ γ θ`
  on `{θ ∈ paramDomain | D < dist θ θ₀}` with `(Measure.pi fun _ ↦ P₀ θ₀)`-probability tending
  to `1`, for a nonnegative Lebesgue-integrable majorant `γ`.
* **A5 (`hA5`)**: Uniformly consistent exponential tests `0 ≤ δ n ω ≤ 1` satisfying both the
  `(Measure.pi fun _ ↦ P₀ θ)` and `P^1_θ` error bounds with rate `m n * min (dist θ θ₀ ^ 2) 1` on
  `{θ ∈ paramDomain | ε ≤ dist θ θ₀}`.
* **Localized GFD (`hGFDProb`, `hGFDDensity`)**: `localizedGFD n ω` is a probability measure with
  Lebesgue density proportional to `p * J` on `Metric.closedBall 0 (Real.sqrt (m n) * D)`. -/
structure FiducialBvMConditions (I₀ : Type u) [Fintype I₀] [DecidableEq I₀]
    (Ω₀ : Type v) [MeasurableSpace Ω₀] where
  /-- Open parameter domain `Θ ⊆ EuclideanSpace ℝ I₀`. -/
  paramDomain : Set (EuclideanSpace ℝ I₀)
  /-- Single-observation parametric sampling experiment on `Ω₀`. -/
  P₀ : EuclideanSpace ℝ I₀ → Measure Ω₀
  /-- Reference `σ`-finite measure on `Ω₀` for per-observation likelihood densities. -/
  dataRef₀ : Measure Ω₀
  /-- True interior parameter value in `paramDomain`. -/
  θ₀ : EuclideanSpace ℝ I₀
  /-- Per-observation Fisher information matrix at `θ₀`. -/
  fisherInfo : Matrix I₀ I₀ ℝ
  /-- Sample size sequence `m n ≥ 1` with `m n → +∞`. -/
  m : ℕ → ℕ
  /-- Single-observation score function on `Ω₀`. -/
  score₀ : Ω₀ → EuclideanSpace ℝ I₀
  /-- Normalized central shift `fisherInfo⁻¹ ((√(m n))⁻¹ • ∑ k, score₀ (ω k))`. -/
  Δ : (n : ℕ) → (Fin (m n) → Ω₀) → EuclideanSpace ℝ I₀
  /-- Generalized fiducial Jacobian weight `J_n(ω, θ)`. -/
  J : (n : ℕ) → (Fin (m n) → Ω₀) → EuclideanSpace ℝ I₀ → ℝ
  /-- Per-observation likelihood density `p₀(x, θ)` with respect to `dataRef₀`. -/
  p₀ : Ω₀ → EuclideanSpace ℝ I₀ → ℝ
  /-- First likelihood factor `p₁(ω, θ)` in Assumptions A4–A5. -/
  p₁ : (n : ℕ) → (Fin (m n) → Ω₀) → EuclideanSpace ℝ I₀ → ℝ
  /-- Second likelihood factor `p₂(ω, θ)` in Assumption A4. -/
  p₂ : (n : ℕ) → (Fin (m n) → Ω₀) → EuclideanSpace ℝ I₀ → ℝ
  /-- Limiting Jacobian density `limPrior` on `Metric.closedBall θ₀ D`. -/
  limPrior : EuclideanSpace ℝ I₀ → ℝ
  /-- Nonnegative integrable tail-dominating density `γ` outside `Metric.closedBall θ₀ D`. -/
  γ : EuclideanSpace ℝ I₀ → ℝ
  /-- Positive localization radius `D > 0`. -/
  D : ℝ
  /-- Localized generalized fiducial posterior distribution in local coordinates `u`. -/
  localizedGFD : (n : ℕ) → (Fin (m n) → Ω₀) → Measure (EuclideanSpace ℝ I₀)
  /-- Openness of the parameter domain `paramDomain`. -/
  hParamOpen : IsOpen paramDomain
  /-- Membership of the true parameter `θ₀` in `paramDomain`. -/
  hθ₀Mem : θ₀ ∈ paramDomain
  /-- Positivity of the localizing radius `D`. -/
  hD : 0 < D
  /-- The localizing ball `Metric.closedBall θ₀ D` lies inside `paramDomain`. -/
  hBallSub : Metric.closedBall θ₀ D ⊆ paramDomain
  /-- The single-observation reference measure `dataRef₀` is `σ`-finite. -/
  hDataRefSigmaFinite : SigmaFinite dataRef₀
  /-- Sample sizes are positive (`1 ≤ m n`) for every `n`. -/
  hm_pos : ∀ n, 1 ≤ m n
  /-- Sample sizes diverge (`m n → +∞`). -/
  hm_top : Tendsto m atTop atTop
  /-- Assumption A1: the single-observation experiment `P₀` is differentiable in quadratic mean
  at `θ₀` with score `score₀` and Fisher information `fisherInfo`. -/
  hA1 : QuadraticMeanDifferentiableAt P₀ θ₀ score₀ fisherInfo
  /-- Definition of the normalized central score shift `Δ n ω`. -/
  hΔ : ∀ n ω, Δ n ω =
    fisherInfo⁻¹.toEuclideanLin ((Real.sqrt (m n))⁻¹ • ∑ k : Fin (m n), score₀ (ω k))
  /-- Joint measurability of `p₀` on `Ω₀ × paramDomain`. -/
  hp0Meas : Measurable
    ((Set.univ ×ˢ paramDomain).indicator fun z : Ω₀ × EuclideanSpace ℝ I₀ ↦ p₀ z.1 z.2)
  /-- Nonnegativity of `p₀` on `paramDomain`. -/
  hp0Nonneg : ∀ x, ∀ θ ∈ paramDomain, 0 ≤ p₀ x θ
  /-- Coupling of `P₀ θ` to likelihood density `p₀ · θ` w.r.t. `dataRef₀` for `θ ∈ paramDomain`. -/
  hP0_density : ∀ θ ∈ paramDomain,
    P₀ θ = dataRef₀.withDensity (fun x ↦ ENNReal.ofReal (p₀ x θ))
  /-- Joint measurability of `p₁ n` on `(Fin (m n) → Ω₀) × paramDomain`. -/
  hp1Meas : ∀ n, Measurable
    ((Set.univ ×ˢ paramDomain).indicator
      fun z : (Fin (m n) → Ω₀) × EuclideanSpace ℝ I₀ ↦ p₁ n z.1 z.2)
  /-- Joint measurability of `p₂ n` on `(Fin (m n) → Ω₀) × paramDomain`. -/
  hp2Meas : ∀ n, Measurable
    ((Set.univ ×ˢ paramDomain).indicator
      fun z : (Fin (m n) → Ω₀) × EuclideanSpace ℝ I₀ ↦ p₂ n z.1 z.2)
  /-- Product likelihood factorization `∏ k, p₀ (ω k) θ = p₁ n ω θ * p₂ n ω θ` on
  `paramDomain`. -/
  hpFact : ∀ n ω, ∀ θ ∈ paramDomain,
    (∏ k : Fin (m n), p₀ (ω k) θ) = p₁ n ω θ * p₂ n ω θ
  /-- Nonnegativity of `p₁` on `paramDomain`. -/
  hp1Nonneg : ∀ n ω, ∀ θ ∈ paramDomain, 0 ≤ p₁ n ω θ
  /-- Nonnegativity of `p₂` on `paramDomain`. -/
  hp2Nonneg : ∀ n ω, ∀ θ ∈ paramDomain, 0 ≤ p₂ n ω θ
  /-- Finiteness of `P^1_θ` with `(dataRef₀^{⊗ m n})`-density `p₁ n · θ` for `θ ∈ paramDomain`. -/
  hP1Finite : ∀ n, ∀ θ ∈ paramDomain,
    IsFiniteMeasure
      ((Measure.pi fun _ : Fin (m n) ↦ dataRef₀).withDensity
        (fun ω ↦ ENNReal.ofReal (p₁ n ω θ)))
  /-- Finiteness of `P^2_θ` with `(dataRef₀^{⊗ m n})`-density `p₂ n · θ` for `θ ∈ paramDomain`. -/
  hP2Finite : ∀ n, ∀ θ ∈ paramDomain,
    IsFiniteMeasure
      ((Measure.pi fun _ : Fin (m n) ↦ dataRef₀).withDensity
        (fun ω ↦ ENNReal.ofReal (p₂ n ω θ)))
  /-- Measurability of the limiting Jacobian density `limPrior`. -/
  hLimMeas : Measurable limPrior
  /-- Strict positivity of `J n ω θ` on `Metric.closedBall θ₀ D`. -/
  hJPos : ∀ n ω, ∀ θ ∈ Metric.closedBall θ₀ D, 0 < J n ω θ
  /-- Assumption A2: uniform relative convergence of `J n ω` to `limPrior` on
  `Metric.closedBall θ₀ D` in `(P₀ θ₀)^{⊗ m n}`-probability. -/
  hA2 : ∀ ε > 0, Tendsto
    (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ P₀ θ₀).real
      {ω | ∃ θ ∈ Metric.closedBall θ₀ D, ε ≤ |J n ω θ - limPrior θ| / J n ω θ})
    atTop (𝓝 0)
  /-- Assumption A3: continuity and strict positivity of `limPrior` at `θ₀`. -/
  hA3 : ContinuousAt limPrior θ₀ ∧ 0 < limPrior θ₀
  /-- Nonnegativity of `J` on `paramDomain`. -/
  hJNonneg : ∀ n ω, ∀ θ ∈ paramDomain, 0 ≤ J n ω θ
  /-- Joint measurability of `J n` on `(Fin (m n) → Ω₀) × paramDomain`. -/
  hJMeas : ∀ n, Measurable
    ((Set.univ ×ˢ paramDomain).indicator
      fun z : (Fin (m n) → Ω₀) × EuclideanSpace ℝ I₀ ↦ J n z.1 z.2)
  /-- Nonnegativity of the tail majorant `γ`. -/
  hGammaNonneg : ∀ θ, 0 ≤ γ θ
  /-- Lebesgue integrability of the tail-dominating function `γ`. -/
  hGammaInt : Integrable γ volume
  /-- Assumption A4: tail domination `p₂ n ω θ * J n ω θ ≤ γ θ` for
  `θ ∈ paramDomain` with `D < dist θ θ₀` in `(P₀ θ₀)^{⊗ m n}`-probability converging to `1`. -/
  hA4 : Tendsto
    (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ P₀ θ₀).real
      {ω | ∃ θ ∈ paramDomain, D < dist θ θ₀ ∧ γ θ < p₂ n ω θ * J n ω θ})
    atTop (𝓝 0)
  /-- Assumption A5: uniformly consistent exponential tests `δ n` controlling both
  `(P₀ θ)^{⊗ m n}` and `P^1_θ` over `θ ∈ paramDomain` with `ε ≤ dist θ θ₀`. -/
  hA5 : ∀ ε > 0, ∃ c > 0, ∃ δ : (n : ℕ) → (Fin (m n) → Ω₀) → ℝ,
    (∀ n, Measurable (δ n)) ∧
    (∀ n ω, 0 ≤ δ n ω ∧ δ n ω ≤ 1) ∧
    Tendsto (fun n ↦ ∫ ω, δ n ω ∂(Measure.pi fun _ : Fin (m n) ↦ P₀ θ₀)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ θ ∈ paramDomain, ε ≤ dist θ θ₀ →
      ∫ ω, (1 - δ n ω) ∂(Measure.pi fun _ : Fin (m n) ↦ P₀ θ) ≤
        Real.exp (-c * Real.sqrt (m n) ^ 2 * min (dist θ θ₀ ^ 2) 1) ∧
      ∫ ω, (1 - δ n ω) ∂((Measure.pi fun _ : Fin (m n) ↦ dataRef₀).withDensity
          (fun ω ↦ ENNReal.ofReal (p₁ n ω θ))) ≤
        Real.exp (-c * Real.sqrt (m n) ^ 2 * min (dist θ θ₀ ^ 2) 1))
  /-- Each `localizedGFD n ω` is a probability measure. -/
  hGFDProb : ∀ n ω, IsProbabilityMeasure (localizedGFD n ω)
  /-- Each `localizedGFD n ω` has Lebesgue density proportional to `p * J` on
  `Metric.closedBall 0 (Real.sqrt (m n) * D)`. -/
  hGFDDensity : ∀ n ω, ∃ Z > 0,
    localizedGFD n ω =
      volume.withDensity fun u ↦
        ENNReal.ofReal
          ((Metric.closedBall (0 : EuclideanSpace ℝ I₀) (Real.sqrt (m n) * D)).indicator
            (fun v ↦
              ((∏ k : Fin (m n), p₀ (ω k) (θ₀ + (Real.sqrt (m n))⁻¹ • v)) *
                J n ω (θ₀ + (Real.sqrt (m n))⁻¹ • v)) / Z) u)

namespace FiducialBvMConditions

variable {I₀ : Type u} [Fintype I₀] [DecidableEq I₀]
  {Ω₀ : Type v} [MeasurableSpace Ω₀]

/-- The `m n`-fold i.i.d. product sampling distribution `(P₀ θ)^{⊗ m n}` on `Fin (m n) → Ω₀`. -/
noncomputable def P (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (θ : EuclideanSpace ℝ I₀) : Measure (Fin (cond.m n) → Ω₀) :=
  Measure.pi fun _ : Fin (cond.m n) ↦ cond.P₀ θ

/-- Unfolding lemma for `FiducialBvMConditions.P`. -/
theorem P_def (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) (θ : EuclideanSpace ℝ I₀) :
    cond.P n θ = Measure.pi fun _ : Fin (cond.m n) ↦ cond.P₀ θ := by
  have h : cond.P n θ = Measure.pi fun _ : Fin (cond.m n) ↦ cond.P₀ θ := by unfold P; rfl
  exact h

/-- The `m n`-fold product reference measure `dataRef₀^{⊗ m n}` on `Fin (m n) → Ω₀`. -/
noncomputable def dataRef (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) :
    Measure (Fin (cond.m n) → Ω₀) :=
  Measure.pi fun _ : Fin (cond.m n) ↦ cond.dataRef₀

/-- Unfolding lemma for `FiducialBvMConditions.dataRef`. -/
theorem dataRef_def (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) :
    cond.dataRef n = Measure.pi fun _ : Fin (cond.m n) ↦ cond.dataRef₀ := by
  have h : cond.dataRef n = Measure.pi fun _ : Fin (cond.m n) ↦ cond.dataRef₀ := by
    unfold dataRef; rfl
  exact h

/-- The local scaling rate `Real.sqrt (cond.m n)`. -/
noncomputable def r (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) : ℝ :=
  Real.sqrt (cond.m n)

/-- Unfolding lemma for `FiducialBvMConditions.r`. -/
theorem r_def (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) :
    cond.r n = Real.sqrt (cond.m n) := by
  have h : cond.r n = Real.sqrt (cond.m n) := by unfold r; rfl
  exact h

/-- The total additive score `∑ k, cond.score₀ (ω k)` across `m n` i.i.d. observations. -/
noncomputable def score (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (ω : Fin (cond.m n) → Ω₀) : EuclideanSpace ℝ I₀ :=
  ∑ k : Fin (cond.m n), cond.score₀ (ω k)

/-- Unfolding lemma for `FiducialBvMConditions.score`. -/
theorem score_def (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (ω : Fin (cond.m n) → Ω₀) :
    cond.score n ω = ∑ k : Fin (cond.m n), cond.score₀ (ω k) := by
  have h : cond.score n ω = ∑ k : Fin (cond.m n), cond.score₀ (ω k) := by unfold score; rfl
  exact h

/-- The `m n`-fold product likelihood density `∏ k, cond.p₀ (ω k) θ`. -/
noncomputable def p (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (ω : Fin (cond.m n) → Ω₀) (θ : EuclideanSpace ℝ I₀) : ℝ :=
  ∏ k : Fin (cond.m n), cond.p₀ (ω k) θ

/-- Unfolding lemma for `FiducialBvMConditions.p`. -/
theorem p_def (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (ω : Fin (cond.m n) → Ω₀) (θ : EuclideanSpace ℝ I₀) :
    cond.p n ω θ = ∏ k : Fin (cond.m n), cond.p₀ (ω k) θ := by
  have h : cond.p n ω θ = ∏ k : Fin (cond.m n), cond.p₀ (ω k) θ := by unfold p; rfl
  exact h

/-- The per-observation Fisher information matrix `cond.fisherInfo` is positive definite. -/
theorem posDef_fisher (cond : FiducialBvMConditions I₀ Ω₀) : cond.fisherInfo.PosDef :=
  cond.hA1.posDef

/-- Positivity of the local scaling rate `cond.r n` for every `n`. -/
theorem hr_pos (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) : 0 < cond.r n :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cond.hm_pos n)))

/-- Divergence of the local scaling rate `cond.r n → +∞`. -/
theorem hr_top (cond : FiducialBvMConditions I₀ Ω₀) : Tendsto cond.r atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp cond.hm_top

/-- Every product sampling distribution `cond.P n θ` is a probability measure. -/
theorem isProbabilityMeasure_sample (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (θ : EuclideanSpace ℝ I₀) : IsProbabilityMeasure (cond.P n θ) := by
  have : IsProbabilityMeasure (cond.P₀ θ) := cond.hA1.isProbabilityMeasure θ
  rw [P_def]
  infer_instance

/-- For `θ ∈ cond.paramDomain`, `cond.P n θ` equals `(cond.dataRef n).withDensity` with product
density `cond.p n · θ`. -/
theorem sample_eq_withDensity (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ cond.paramDomain) :
    cond.P n θ = (cond.dataRef n).withDensity (fun ω ↦ ENNReal.ofReal (cond.p n ω θ)) := by
  have : SigmaFinite cond.dataRef₀ := cond.hDataRefSigmaFinite
  have : IsProbabilityMeasure (cond.P₀ θ) := cond.hA1.isProbabilityMeasure θ
  have hp0_meas : Measurable (fun x : Ω₀ ↦ ENNReal.ofReal (cond.p₀ x θ)) := by
    have heq : (fun x : Ω₀ ↦ ENNReal.ofReal (cond.p₀ x θ)) = fun x : Ω₀ ↦ ENNReal.ofReal
        (((Set.univ ×ˢ cond.paramDomain).indicator
          fun z : Ω₀ × EuclideanSpace ℝ I₀ ↦ cond.p₀ z.1 z.2) (x, θ)) := by
      funext x
      rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ x, hθ⟩)]
    rw [heq]
    exact (cond.hp0Meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hsf : SigmaFinite (cond.dataRef₀.withDensity fun x ↦ ENNReal.ofReal (cond.p₀ x θ)) := by
    rw [← cond.hP0_density θ hθ]
    infer_instance
  rw [P_def, dataRef_def,
    show (fun _ : Fin (cond.m n) ↦ cond.P₀ θ) =
        fun _ : Fin (cond.m n) ↦ cond.dataRef₀.withDensity fun x ↦ ENNReal.ofReal (cond.p₀ x θ)
      from funext fun _ ↦ cond.hP0_density θ hθ,
    TauCeti.pi_withDensity (fun _ : Fin (cond.m n) ↦ cond.dataRef₀) (fun _ ↦ hp0_meas)]
  refine withDensity_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [p_def, ENNReal.ofReal_prod_of_nonneg fun k _ ↦ cond.hp0Nonneg (ω k) θ hθ]

/-- Joint measurability of the product likelihood indicator `cond.p n` on
`(Fin (cond.m n) → Ω₀) × cond.paramDomain`. -/
@[fun_prop]
theorem measurable_p_indicator (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ) :
    Measurable
      ((Set.univ ×ˢ cond.paramDomain).indicator
        fun z : (Fin (cond.m n) → Ω₀) × EuclideanSpace ℝ I₀ ↦ cond.p n z.1 z.2) := by
  let f₀ : Ω₀ × EuclideanSpace ℝ I₀ → ℝ :=
    (Set.univ ×ˢ cond.paramDomain).indicator fun w : Ω₀ × EuclideanSpace ℝ I₀ ↦ cond.p₀ w.1 w.2
  have hf₀_meas : Measurable f₀ := cond.hp0Meas
  have heq : ((Set.univ ×ˢ cond.paramDomain).indicator
        fun z : (Fin (cond.m n) → Ω₀) × EuclideanSpace ℝ I₀ ↦ cond.p n z.1 z.2) =
      fun z ↦ ∏ k : Fin (cond.m n), f₀ (z.1 k, z.2) := by
    funext z
    by_cases hz : z ∈ Set.univ ×ˢ cond.paramDomain
    · rw [Set.indicator_of_mem hz, p_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hmem : (z.1 k, z.2) ∈ (Set.univ : Set Ω₀) ×ˢ cond.paramDomain :=
        Set.mem_prod.mpr ⟨Set.mem_univ (z.1 k), (Set.mem_prod.mp hz).2⟩
      dsimp only [f₀]
      rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hz]
      have hz2 : z.2 ∉ cond.paramDomain :=
        fun hmem ↦ hz (Set.mem_prod.mpr ⟨Set.mem_univ _, hmem⟩)
      let k₀ : Fin (cond.m n) := ⟨0, cond.hm_pos n⟩
      have hnot : (z.1 k₀, z.2) ∉ (Set.univ : Set Ω₀) ×ˢ cond.paramDomain :=
        fun hmem ↦ hz2 (Set.mem_prod.mp hmem).2
      have hk0 : f₀ (z.1 k₀, z.2) = 0 := by dsimp only [f₀]; rw [Set.indicator_of_notMem hnot]
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) hk0).symm
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun k _ ↦
    hf₀_meas.comp (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)

/-- Localizing coordinate shift maps `Metric.closedBall 0 (cond.r n * cond.D)` into
`Metric.closedBall cond.θ₀ cond.D`. -/
theorem shifted_mem_closedBall (cond : FiducialBvMConditions I₀ Ω₀) {n : ℕ}
    {v : EuclideanSpace ℝ I₀}
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ I₀) (cond.r n * cond.D)) :
    cond.θ₀ + (cond.r n)⁻¹ • v ∈ Metric.closedBall cond.θ₀ cond.D := by
  have hr : 0 < cond.r n := cond.hr_pos n
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hr.le)]
  calc
    (cond.r n)⁻¹ * ‖v‖ ≤ (cond.r n)⁻¹ * (cond.r n * cond.D) :=
      mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hr.le)
    _ = cond.D := by field_simp [hr.ne']

/-- Localizing coordinate shift maps `Metric.closedBall 0 (cond.r n * cond.D)` into
`cond.paramDomain`. -/
theorem shifted_mem_paramDomain (cond : FiducialBvMConditions I₀ Ω₀) {n : ℕ}
    {v : EuclideanSpace ℝ I₀}
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ I₀) (cond.r n * cond.D)) :
    cond.θ₀ + (cond.r n)⁻¹ • v ∈ cond.paramDomain :=
  cond.hBallSub (cond.shifted_mem_closedBall hv)

/-- Nonnegativity of `cond.p n ω θ` on `cond.paramDomain`. -/
theorem p_nonneg_of_mem (cond : FiducialBvMConditions I₀ Ω₀) (n : ℕ)
    (ω : Fin (cond.m n) → Ω₀) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ cond.paramDomain) :
    0 ≤ cond.p n ω θ := by
  rw [p_def, cond.hpFact n ω θ hθ]
  exact mul_nonneg (cond.hp1Nonneg n ω θ hθ) (cond.hp2Nonneg n ω θ hθ)

/-- From `cond.hA5`, every `ε > 0` admits a constant `c' > 0` and tests `δ n` with vanishing
type-I error under `cond.P n cond.θ₀` and uniform exponential bound `exp (-c' * cond.r n ^ 2)` on
both `cond.P n θ` and `P^1_θ` over `θ ∈ cond.paramDomain` with `ε ≤ dist θ cond.θ₀`. -/
theorem exists_exp_test_bound_of_dist (cond : FiducialBvMConditions I₀ Ω₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0, ∃ δ : (n : ℕ) → (Fin (cond.m n) → Ω₀) → ℝ,
      (∀ n, Measurable (δ n)) ∧
      (∀ n ω, 0 ≤ δ n ω ∧ δ n ω ≤ 1) ∧
      Tendsto (fun n ↦ ∫ ω, δ n ω ∂(cond.P n cond.θ₀)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ θ ∈ cond.paramDomain, ε ≤ dist θ cond.θ₀ →
        ∫ ω, (1 - δ n ω) ∂(cond.P n θ) ≤ Real.exp (-c' * cond.r n ^ 2) ∧
        ∫ ω, (1 - δ n ω) ∂((cond.dataRef n).withDensity
            (fun ω ↦ ENNReal.ofReal (cond.p₁ n ω θ))) ≤ Real.exp (-c' * cond.r n ^ 2)) := by
  obtain ⟨c, hc, δ, hδ_meas, hδ_bounds, hδ_zero, hδ_exp⟩ := cond.hA5 ε hε
  refine ⟨c * min (ε ^ 2) 1, mul_pos hc (lt_min (sq_pos_of_pos hε) zero_lt_one), δ, hδ_meas,
    hδ_bounds, hδ_zero, ?_⟩
  filter_upwards [hδ_exp] with n hn θ hθ hdist
  have hmin : min (ε ^ 2) 1 ≤ min (dist θ cond.θ₀ ^ 2) 1 :=
    min_le_min (sq_le_sq' (by linarith [hε, hdist]) hdist) le_rfl
  have hr2 : 0 ≤ cond.r n ^ 2 := sq_nonneg _
  have hexp_le :
      Real.exp (-c * cond.r n ^ 2 * min (dist θ cond.θ₀ ^ 2) 1) ≤
        Real.exp (-(c * min (ε ^ 2) 1) * cond.r n ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * cond.r n ^ 2 * min (ε ^ 2) 1 ≤
        c * cond.r n ^ 2 * min (dist θ cond.θ₀ ^ 2) 1 :=
      mul_le_mul_of_nonneg_left hmin (mul_nonneg hc.le hr2)
    linarith
  exact ⟨(hn θ hθ hdist).1.trans hexp_le, (hn θ hθ hdist).2.trans hexp_le⟩

end FiducialBvMConditions

end FiducialBvMConditions

/-! ### 2. i.i.d. Non-Vacuity Witness on a Strictly Proper Open Domain -/

section NonVacuityWitness

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma posDef_smul_one1D {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hc

private lemma det_smul_one1D (c : ℝ) : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = c := by
  rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]

private lemma inv_smul_one1D {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]

private lemma norm_sq_e1 (x : E1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma one_toEuclideanLin_e1 (u : E1) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u = u := by ext i; simp

private lemma smul_one_toEuclideanLin_e1 (c : ℝ) (u : E1) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin u = c • u := by
  rw [map_smul, LinearMap.smul_apply, one_toEuclideanLin_e1]

private lemma gaussianLocation1D_quadraticMeanDifferentiableAt_one :
    QuadraticMeanDifferentiableAt
      (fun θ : E1 ↦ ProbabilityTheory.multivariateGaussian θ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      0 (fun ω ↦ ω) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have h := multivariateGaussian_quadraticMeanDifferentiableAt (0 : E1) Matrix.PosDef.one
  simpa only [inv_one, sub_zero, one_toEuclideanLin_e1] using h

private lemma gaussianReal_zero_abs_tail_le' (v : ℝ≥0) {a σSq : ℝ}
    (ha : 0 < a) (hσ : 0 < σSq) (hv : (v : ℝ) ≤ σSq) :
    (gaussianReal 0 v).real {x : ℝ | a ≤ |x|} ≤ 2 * Real.exp (-(a ^ 2 / (2 * σSq))) := by
  set t : ℝ := a / σSq; have ht : 0 < t := div_pos ha hσ
  have htail : ∀ s : ℝ, s ^ 2 = t ^ 2 →
      (gaussianReal 0 v).real {x : ℝ | t * a ≤ s * x} ≤ Real.exp (-(a ^ 2 / (2 * σSq))) := by
    intro s hs2
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v)
      (ae_of_all _ fun x : ℝ ↦ (Real.exp_pos (s * x)).le)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) s) (Real.exp (t * a))
    rw [show ∫ x : ℝ, Real.exp (s * x) ∂(gaussianReal 0 v) = Real.exp ((v : ℝ) * s ^ 2 / 2) by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) s] at hmk
    have hle1 : (gaussianReal 0 v).real {x : ℝ | t * a ≤ s * x} ≤
        Real.exp ((v : ℝ) * s ^ 2 / 2 - t * a) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact (mul_le_mul_of_nonneg_left
        (measureReal_mono fun _ hx ↦ Real.exp_le_exp.mpr hx) (Real.exp_pos _).le).trans hmk
    refine hle1.trans (Real.exp_le_exp.mpr ?_); rw [hs2]
    nlinarith [show σSq * t ^ 2 / 2 - t * a = -(a ^ 2 / (2 * σSq)) by
      simp only [t]; field_simp [hσ.ne']; ring, show (0 : ℝ) ≤ t ^ 2 / 2 by positivity]
  have hunion : {x : ℝ | a ≤ |x|} ⊆ {x : ℝ | t * a ≤ t * x} ∪ {x : ℝ | t * a ≤ (-t) * x} := by
    intro x hx; simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases le_total 0 x with h0 | h0
    · left; rw [abs_of_nonneg h0] at hx; exact mul_le_mul_of_nonneg_left hx ht.le
    · right; rw [abs_of_nonpos h0] at hx; nlinarith
  exact (measureReal_mono hunion).trans ((measureReal_union_le _ _).trans
    (by linarith [htail t rfl, htail (-t) (by ring)]))

private lemma gaussLoc_norm_tail_tendsto {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.multivariateGaussian (0 : E1)
      ((k * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real {ω | a ≤ ‖ω‖})
      atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, (ProbabilityTheory.multivariateGaussian (0 : E1)
      ((k * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real {ω | a ≤ ‖ω‖} ≤
        (k / a ^ 2) * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hpd := posDef_smul_one1D (mul_pos hk (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
    set P0 := ProbabilityTheory.multivariateGaussian (0 : E1)
      ((k * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    have hm : Measurable (fun ω : E1 ↦ ω 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    set v : ℝ≥0 := (k * ((n : ℝ) + 1)⁻¹).toNNReal
    have hmap : P0.map (fun ω : E1 ↦ ω 0) = gaussianReal 0 v := by
      simpa [P0, v] using
        (measurePreserving_eval_multivariateGaussian (μ := (0 : E1)) hpd.posSemidef (i := 0)).map_eq
    have hint2 : Integrable (fun ω : E1 ↦ (ω 0) ^ 2) P0 :=
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).mp
        (by rw [hmap]; exact (memLp_id_gaussianReal 2).integrable_sq)
    have hsq_int : ∫ ω : E1, (ω 0) ^ 2 ∂P0 = k * ((n : ℝ) + 1)⁻¹ := by
      rw [← integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable, hmap]
      have hv := variance_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa only [id_eq, integral_id_gaussianReal, sub_zero] using
        hv.trans (Real.coe_toNNReal _ (by positivity))
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω : E1 ↦ sq_nonneg ‖ω‖)
      (by simpa only [norm_sq_e1] using hint2) (a ^ 2)
    rw [show ∫ ω : E1, ‖ω‖ ^ 2 ∂P0 = k * ((n : ℝ) + 1)⁻¹ by simpa only [norm_sq_e1] using hsq_int,
      show {ω : E1 | a ^ 2 ≤ ‖ω‖ ^ 2} = {ω : E1 | a ≤ ‖ω‖} by
        ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> nlinarith [norm_nonneg ω]]
      at hmk
    rw [show (k / a ^ 2) * ((n : ℝ) + 1)⁻¹ = (k * ((n : ℝ) + 1)⁻¹) / a ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos ha), mul_comm]; exact hmk
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle (by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul _)

private lemma gaussLoc_scaled_exp_bound {k : ℝ} (hk : 0 < k) (hk2 : k ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : E1, ε ≤ dist θ 0 →
      ∫ ω, (1 - Set.indicator {ω : E1 | ε / 4 ≤ ‖ω‖} (1 : E1 → ℝ) ω)
        ∂(ProbabilityTheory.multivariateGaussian θ
          ((k * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ≤
        Real.exp (-(ε ^ 2 / 128) * (Real.sqrt ((n : ℝ) + 1)) ^ 2) := by
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ ((n : ℝ) + 1) * (ε ^ 2 / 128) :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (by positivity)).eventually_ge_atTop (Real.log 2)
  filter_upwards [hlog] with n hn_log θ hdist
  rw [show (fun ω : E1 ↦ 1 - Set.indicator {ω : E1 | ε / 4 ≤ ‖ω‖} (1 : E1 → ℝ) ω) =
        Set.indicator {ω : E1 | ‖ω‖ < ε / 4} (1 : E1 → ℝ) by
      funext ω; by_cases h : ε / 4 ≤ ‖ω‖ <;> [simp [h, not_lt.mpr h]; simp [h, lt_of_not_ge h]],
      integral_indicator_one (measurableSet_lt continuous_norm.measurable measurable_const)]
  have hθ : ε ≤ |θ 0| := by
    have hnrm : ε ≤ ‖θ‖ := by simpa [dist_zero_right] using hdist
    have hsq : ‖θ‖ ^ 2 = |θ 0| ^ 2 := by rw [norm_sq_e1, sq_abs]
    nlinarith [norm_nonneg θ, abs_nonneg (θ 0)]
  have hsub : {ω : E1 | ‖ω‖ < ε / 4} ⊆ {ω : E1 | ε / 4 ≤ |ω 0 - θ 0|} := fun ω hω ↦ by
    have hω0 : |ω 0| < ε / 4 := (PiLp.norm_apply_le ω 0).trans_lt hω
    have htri := abs_sub_abs_le_abs_sub (θ 0) (ω 0); rw [abs_sub_comm] at htri
    change ε / 4 ≤ |ω 0 - θ 0|; linarith
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpd := posDef_smul_one1D (mul_pos hk (inv_pos.mpr hn))
  set Pθ := ProbabilityTheory.multivariateGaussian θ
    ((k * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  set v : ℝ≥0 := (k * ((n : ℝ) + 1)⁻¹).toNNReal
  have hm0 : Measurable (fun ω : E1 ↦ ω 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hmap : Pθ.map (fun ω : E1 ↦ ω 0 - θ 0) = gaussianReal 0 v := by
    have hmj : Pθ.map (fun ω : E1 ↦ ω 0) = gaussianReal (θ 0) v := by
      simpa [Pθ, v] using
        (measurePreserving_eval_multivariateGaussian (μ := θ) hpd.posSemidef (i := 0)).map_eq
    change Pθ.map ((fun x : ℝ ↦ x - θ 0) ∘ (fun ω : E1 ↦ ω 0)) = _
    rw [← Measure.map_map (measurable_sub_const (θ 0)) hm0, hmj,
      gaussianReal_map_sub_const, sub_self]
  have hreal_eq : Pθ.real {ω | ε / 4 ≤ |ω 0 - θ 0|} =
      (gaussianReal 0 v).real {x : ℝ | ε / 4 ≤ |x|} := by
    have hms : Measurable (fun ω : E1 ↦ ω 0 - θ 0) := hm0.sub measurable_const
    rw [← hmap, measureReal_def, measureReal_def,
      Measure.map_apply hms (measurableSet_le measurable_const continuous_abs.measurable)]; rfl
  have hv_le : (v : ℝ) ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
    rw [show (v : ℝ) = k * ((n : ℝ) + 1)⁻¹ from Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul_of_nonneg_right hk2 (inv_nonneg.mpr hn.le)
  have hch := gaussianReal_zero_abs_tail_le' v (a := ε / 4) (σSq := 2 * ((n : ℝ) + 1)⁻¹)
    (by positivity) (by positivity) hv_le
  rw [show -((ε / 4) ^ 2 / (2 * (2 * ((n : ℝ) + 1)⁻¹))) = -((n : ℝ) + 1) * (ε ^ 2 / 64) by
    field_simp [hn.ne']; ring] at hch
  refine ((hreal_eq ▸ measureReal_mono hsub).trans hch).trans
    ((mul_le_mul_of_nonneg_right ((Real.exp_log (by norm_num)).symm.trans_le
      (Real.exp_le_exp.mpr hn_log)) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, Real.sq_sqrt hn.le]; congr 1; ring

private noncomputable def e1SampleMean (n : ℕ) (ω : Fin (n + 1) → E1) : E1 :=
  ((n : ℝ) + 1)⁻¹ • ∑ k : Fin (n + 1), ω k

private lemma continuous_e1SampleMean (n : ℕ) : Continuous (e1SampleMean n) := by
  unfold e1SampleMean
  exact (continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_apply k : Continuous (fun ω : Fin (n + 1) → E1 ↦ ω k))).const_smul
      (((n : ℝ) + 1)⁻¹)

private lemma e1Pi_scaled_map_sampleMean {c : ℝ} (hc : 0 < c) (n : ℕ) (θ : E1) :
    (Measure.pi fun _ : Fin (n + 1) ↦
        ProbabilityTheory.multivariateGaussian θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (e1SampleMean n) = ProbabilityTheory.multivariateGaussian θ
          ((c * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := c • 1
  let P_prod := Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.multivariateGaussian θ S
  have hindep : iIndepFun (fun k (ω : Fin (n + 1) → E1) ↦ ω k) P_prod :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hX : ∀ k : Fin (n + 1), HasLaw (fun ω : Fin (n + 1) → E1 ↦ ω k)
      (ProbabilityTheory.multivariateGaussian θ S) P_prod := fun k ↦
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ProbabilityTheory.multivariateGaussian θ S)
      k).hasLaw
  have hsum_law := hindep.hasLaw_sum_multivariateGaussian hX
    (fun _ ↦ Matrix.PosDef.one.posSemidef.smul hc.le)
  have hsum_map : P_prod.map (fun ω ↦ ∑ k : Fin (n + 1), ω k) =
      ProbabilityTheory.multivariateGaussian (((n : ℝ) + 1) • θ) (((n : ℝ) + 1) • S) := by
    have hm := hsum_law.map_eq
    have hθ_sum : (∑ _ : Fin (n + 1), θ) = ((n : ℝ) + 1) • θ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      simp [Nat.cast_add]
    have hS_sum : (∑ _ : Fin (n + 1), S) = ((n : ℝ) + 1) • S := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      simp [Nat.cast_add]
    rwa [show (∑ i : Fin (n + 1), fun ω : Fin (n + 1) → E1 ↦ ω i) =
      fun ω ↦ ∑ k : Fin (n + 1), ω k from funext fun _ ↦ by simp, hθ_sum, hS_sum] at hm
  have hmeas_sum : Measurable (fun ω : Fin (n + 1) → E1 ↦ ∑ k : Fin (n + 1), ω k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hmeas_aff : Measurable (fun z : E1 ↦ (0 : E1) + ((n : ℝ) + 1)⁻¹ • z) :=
    (continuous_const.add (continuous_const_smul _)).measurable
  have hcomp : e1SampleMean n = (fun z : E1 ↦ (0 : E1) + ((n : ℝ) + 1)⁻¹ • z) ∘
      (fun ω : Fin (n + 1) → E1 ↦ ∑ k : Fin (n + 1), ω k) := funext fun _ ↦ by simp [e1SampleMean]
  rw [show ((Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.multivariateGaussian θ
        (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map (e1SampleMean n)) =
      P_prod.map (e1SampleMean n) from rfl, hcomp, ← Measure.map_map hmeas_aff hmeas_sum,
    hsum_map, TauCeti.Probability.map_add_smul_multivariateGaussian _
      ((Matrix.PosDef.one.posSemidef.smul hc.le).smul (by positivity)) 0 ((n : ℝ) + 1)⁻¹]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [zero_add, smul_smul, inv_mul_cancel₀ hn, one_smul, smul_smul, smul_smul]; congr 1
  rw [show (((n : ℝ) + 1)⁻¹ ^ 2 * ((n : ℝ) + 1)) * c = c * ((n : ℝ) + 1)⁻¹ by field_simp [hn]]

private lemma continuous_e1GaussianPDFReal (c : ℝ) :
    Continuous (fun w : E1 × E1 ↦ TauCeti.Probability.multivariateGaussianPDFReal
      w.2 (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) w.1) := by
  have hdiff : Continuous (fun w : E1 × E1 ↦ w.1 - w.2) := continuous_fst.sub continuous_snd
  have hlin := (LinearMap.continuous_of_finiteDimensional
    ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin)).comp hdiff
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  exact continuous_const.mul (Real.continuous_exp.comp ((hdiff.inner hlin).neg.div_const 2))

private lemma e1GaussianPDFReal_scaled_eq {c : ℝ} (hc : 0 < c) (θ x : E1) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * c ^ (-(1 : ℝ) / 2) *
        Real.exp (-(c⁻¹ * ‖x - θ‖ ^ 2) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, Nat.cast_one,
    det_smul_one1D, inv_smul_one1D hc.ne']; dsimp only
  rw [smul_one_toEuclideanLin_e1, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma e1Pi_pdf_factor (θ x : E1) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix (Fin 1) (Fin 1) ℝ) x =
      TauCeti.Probability.multivariateGaussianPDFReal θ
          ((128 / 127 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x *
        (Real.sqrt (128 / 127 : ℝ) * Real.exp (-(1 / 256 : ℝ) * ‖x - θ‖ ^ 2)) := by
  conv_lhs => rw [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
  rw [e1GaussianPDFReal_scaled_eq zero_lt_one,
    e1GaussianPDFReal_scaled_eq (by norm_num : (0 : ℝ) < 128 / 127)]
  have h1 : (1 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := Real.one_rpow _
  have h2 : (128 / 127 : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (128 / 127 : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
  have hexp : Real.exp (-((128 / 127 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2) *
      Real.exp (-(1 / 256 : ℝ) * ‖x - θ‖ ^ 2) =
      Real.exp (-((1 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
  calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (1 : ℝ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((1 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2)
      = (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          ((128 / 127 : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (128 / 127 : ℝ)) *
          (Real.exp (-((128 / 127 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2) *
            Real.exp (-(1 / 256 : ℝ) * ‖x - θ‖ ^ 2)) := by rw [h1, h2, hexp]
    _ = _ := by ring

private lemma e1Pi_scaled_withDensity {c : ℝ} (hc : 0 < c) (n : ℕ) (θ : E1) :
    (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)).withDensity
        (fun ω ↦ ENNReal.ofReal (∏ k : Fin (n + 1),
          TauCeti.Probability.multivariateGaussianPDFReal θ
            (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (ω k))) =
      Measure.pi fun _ : Fin (n + 1) ↦
        ProbabilityTheory.multivariateGaussian θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have h1 : ProbabilityTheory.multivariateGaussian θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (volume : Measure E1).withDensity
        (TauCeti.Probability.multivariateGaussianPDF θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one1D hc) θ
  have hsf : SigmaFinite ((volume : Measure E1).withDensity
      (TauCeti.Probability.multivariateGaussianPDF θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
    rw [← h1]; infer_instance
  symm
  rw [show (fun _ : Fin (n + 1) ↦
        ProbabilityTheory.multivariateGaussian θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      fun _ : Fin (n + 1) ↦ (volume : Measure E1).withDensity
        (TauCeti.Probability.multivariateGaussianPDF θ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) from
      funext fun _ ↦ h1,
    TauCeti.pi_withDensity (fun _ : Fin (n + 1) ↦ (volume : Measure E1))
      (fun _ ↦ TauCeti.Probability.measurable_multivariateGaussianPDF _ _)]
  refine withDensity_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _]
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]

private lemma e1Pi_hP2Finite (n : ℕ) (θ : E1) :
    IsFiniteMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)).withDensity
      (fun ω ↦ ENNReal.ofReal ((Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
        Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2)))) := by
  let C₀ : ℝ := Real.sqrt (128 / 127 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) * (128 : ℝ) ^ (1 / 2 : ℝ)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let g : (Fin (n + 1) → E1) → ℝ := fun ω ↦ ∏ k : Fin (n + 1),
    TauCeti.Probability.multivariateGaussianPDFReal θ
      ((128 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (ω k)
  have hg_meas : Measurable (fun ω ↦ ENNReal.ofReal (g ω)) :=
    (Finset.measurable_prod Finset.univ fun k _ ↦
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).comp
        (measurable_pi_apply k)).ennreal_ofReal
  have hfac : ∀ x : E1, Real.sqrt (128 / 127 : ℝ) * Real.exp (-(1 / 256 : ℝ) * ‖x - θ‖ ^ 2) =
      C₀ * TauCeti.Probability.multivariateGaussianPDFReal θ
        ((128 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x := fun x ↦ by
    rw [e1GaussianPDFReal_scaled_eq (by norm_num : (0 : ℝ) < 128)]
    have hpi : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h128 : (128 : ℝ) ^ (1 / 2 : ℝ) * (128 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [show -(1 / 256 : ℝ) * ‖x - θ‖ ^ 2 = -((128 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2 by ring]
    calc Real.sqrt (128 / 127 : ℝ) * Real.exp (-((128 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2)
        = Real.sqrt (128 / 127 : ℝ) *
            ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            ((128 : ℝ) ^ (1 / 2 : ℝ) * (128 : ℝ) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-((128 : ℝ)⁻¹ * ‖x - θ‖ ^ 2) / 2) := by rw [hpi, h128, mul_one, mul_one]
      _ = _ := by dsimp [C₀]; ring
  have hp2_eq : ∀ ω, (Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
        Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2) = C₀ ^ (n + 1) * g ω :=
    fun ω ↦ by
    calc (Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
          Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2)
        = (∏ _ : Fin (n + 1), Real.sqrt (128 / 127 : ℝ)) *
            ∏ k : Fin (n + 1), Real.exp (-(1 / 256 : ℝ) * ‖ω k - θ‖ ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Real.exp_sum]
      _ = ∏ k : Fin (n + 1),
            (Real.sqrt (128 / 127 : ℝ) * Real.exp (-(1 / 256 : ℝ) * ‖ω k - θ‖ ^ 2)) :=
          Finset.prod_mul_distrib.symm
      _ = ∏ k : Fin (n + 1), (C₀ * TauCeti.Probability.multivariateGaussianPDFReal θ
            ((128 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (ω k)) :=
          Finset.prod_congr rfl fun k _ ↦ hfac (ω k)
      _ = C₀ ^ (n + 1) * g ω := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : ∫⁻ ω, ENNReal.ofReal ((Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
        Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)) =
      ENNReal.ofReal (C₀ ^ (n + 1)) * ∫⁻ ω, ENNReal.ofReal (g ω)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)) := by
    simp_rw [hp2_eq, ENNReal.ofReal_mul (pow_nonneg hC₀ _)]; exact lintegral_const_mul _ hg_meas
  have h1 : ∫⁻ ω, ENNReal.ofReal (g ω) ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)) =
      1 := by
    have hpr : ((Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)).withDensity
        (fun ω ↦ ENNReal.ofReal (g ω))) Set.univ = 1 := by
      rw [e1Pi_scaled_withDensity (c := 128) (by norm_num) n θ]; exact measure_univ
    simpa [withDensity_apply _ MeasurableSet.univ] using hpr
  rw [hlint, h1, mul_one]; exact ENNReal.ofReal_lt_top

private lemma e1Pi_complete_square (n : ℕ) (ω : Fin (n + 1) → E1) (θ : E1) :
    ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2 =
      (∑ k : Fin (n + 1), ‖ω k - e1SampleMean n ω‖ ^ 2) +
      ((n : ℝ) + 1) * ‖e1SampleMean n ω - θ‖ ^ 2 := by
  let ωbar := e1SampleMean n ω; let v := ωbar - θ
  have hsum_zero : ∑ k : Fin (n + 1), (ω k - ωbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, ωbar, e1SampleMean, smul_smul,
      mul_inv_cancel₀ hn, one_smul, sub_self]
  calc ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2
      = ∑ k : Fin (n + 1), (‖ω k - ωbar‖ ^ 2 + 2 * ⟪ω k - ωbar, v⟫ + ‖v‖ ^ 2) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show ω k - θ = (ω k - ωbar) + v by
            dsimp [v]; exact (sub_add_sub_cancel (ω k) ωbar θ).symm, norm_add_sq_real]
    _ = (∑ k : Fin (n + 1), ‖ω k - ωbar‖ ^ 2) +
        (∑ k : Fin (n + 1), 2 * ⟪ω k - ωbar, v⟫) + ∑ _ : Fin (n + 1), ‖v‖ ^ 2 := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ k : Fin (n + 1), ‖ω k - ωbar‖ ^ 2) +
        2 * ⟪∑ k : Fin (n + 1), (ω k - ωbar), v⟫ + ((n : ℝ) + 1) * ‖v‖ ^ 2 := by
        rw [← Finset.mul_sum, ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = _ := by rw [hsum_zero, inner_zero_left, mul_zero, add_zero]

private lemma e1Pi_normSq_tail_tendsto :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦
        ProbabilityTheory.multivariateGaussian (0 : E1) (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
      {ω : Fin (n + 1) → E1 |
        ((n : ℝ) + 1) * (1 / 128 : ℝ) ≤ |∑ k : Fin (n + 1), ‖ω k‖ ^ 2 - ((n : ℝ) + 1)|})
      atTop (𝓝 0) := by
  let μ₀ := ProbabilityTheory.multivariateGaussian (0 : E1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hm0 : Measurable (fun x : E1 ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hmp0 : MeasurePreserving (fun x : E1 ↦ x 0) μ₀ (gaussianReal 0 1) := by
    simpa [μ₀] using
      measurePreserving_eval_multivariateGaussian (μ := (0 : E1)) Matrix.PosDef.one.posSemidef
        (i := 0)
  have hmem4 : MemLp (fun x : E1 ↦ x 0) 4 μ₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm0.aemeasurable).mp
      (by rw [hmp0.map_eq]; exact memLp_id_gaussianReal 4)
  have hmem_sq : MemLp (fun x : E1 ↦ ‖x‖ ^ 2) 2 μ₀ := by
    have htriple : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
      rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]; norm_num⟩
    have hmul : MemLp ((fun x : E1 ↦ x 0) * (fun x : E1 ↦ x 0)) 2 μ₀ :=
      hmem4.mul (hpqr := htriple) hmem4
    rwa [show (fun x : E1 ↦ x 0) * (fun x : E1 ↦ x 0) = fun x : E1 ↦ ‖x‖ ^ 2 from
      funext fun x ↦ by rw [norm_sq_e1, sq]; rfl] at hmul
  have hint_sq : ∫ x : E1, ‖x‖ ^ 2 ∂μ₀ = 1 := by
    simp_rw [norm_sq_e1]
    rw [← integral_map hm0.aemeasurable (continuous_pow 2).aestronglyMeasurable, hmp0.map_eq]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  have hcont_normSq : Continuous (fun x : E1 ↦ ‖x‖ ^ 2) := (continuous_pow 2).comp continuous_norm
  let V : ℝ := variance (fun x : E1 ↦ ‖x‖ ^ 2) μ₀; have hV : 0 ≤ V := variance_nonneg _ _
  have hle : ∀ n : ℕ, (Measure.pi fun _ : Fin (n + 1) ↦ μ₀).real
      {ω : Fin (n + 1) → E1 |
        ((n : ℝ) + 1) * (1 / 128 : ℝ) ≤ |∑ k : Fin (n + 1), ‖ω k‖ ^ 2 - ((n : ℝ) + 1)|} ≤
      (128 ^ 2 * V) * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    let P_prod := Measure.pi fun _ : Fin (n + 1) ↦ μ₀
    let S : (Fin (n + 1) → E1) → ℝ := fun ω ↦ ∑ k : Fin (n + 1), ‖ω k‖ ^ 2
    have hk_prop : ∀ k : Fin (n + 1), MemLp (fun ω : Fin (n + 1) → E1 ↦ ‖ω k‖ ^ 2) 2 P_prod ∧
        ∫ ω, ‖ω k‖ ^ 2 ∂P_prod = 1 := fun k ↦ by
      have hm : Measurable (fun ω : Fin (n + 1) → E1 ↦ ω k) := measurable_pi_apply k
      have hmap : P_prod.map (fun ω : Fin (n + 1) → E1 ↦ ω k) = μ₀ :=
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ₀) k).map_eq
      refine ⟨(memLp_map_measure_iff hcont_normSq.aestronglyMeasurable
        hm.aemeasurable).mp (by rw [hmap]; exact hmem_sq), ?_⟩
      rw [← integral_map hm.aemeasurable hcont_normSq.aestronglyMeasurable, hmap, hint_sq]
    have hS_mem : MemLp S 2 P_prod := by
      change MemLp (fun ω : Fin (n + 1) → E1 ↦ ∑ k : Fin (n + 1), ‖ω k‖ ^ 2) 2 P_prod
      exact memLp_finsetSum _ fun k _ ↦ (hk_prop k).1
    have hS_int : P_prod[S] = (n : ℝ) + 1 := by
      change ∫ ω, (∑ k : Fin (n + 1), ‖ω k‖ ^ 2) ∂P_prod = (n : ℝ) + 1
      rw [integral_finsetSum _ fun k _ ↦ (hk_prop k).1.integrable one_le_two]
      simp_rw [(hk_prop _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_one]
    have hS_var : variance S P_prod = ((n : ℝ) + 1) * V := by
      rw [show S = ∑ k : Fin (n + 1), fun ω : Fin (n + 1) → E1 ↦ ‖ω k‖ ^ 2 from
        funext fun _ ↦ by simp [S]]
      change variance (∑ k : Fin (n + 1), fun ω : Fin (n + 1) → E1 ↦ ‖ω k‖ ^ 2)
          (Measure.pi fun _ : Fin (n + 1) ↦ μ₀) = ((n : ℝ) + 1) * V
      rw [ProbabilityTheory.variance_sum_pi (fun _ ↦ hmem_sq)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, V]
    have hch := ProbabilityTheory.meas_ge_le_variance_div_sq hS_mem
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (1 / 128 : ℝ))
    rw [hS_int, hS_var] at hch; rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hch).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    refine le_of_eq ?_; field_simp [hn]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) hle ?_
  simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul _

private lemma e1Pi_hA4_subset (n : ℕ) :
    {ω : Fin (n + 1) → E1 | ∃ θ ∈ Metric.ball (0 : E1) 2, (1 : ℝ) < dist θ 0 ∧
        Real.exp (-((1 / 512 : ℝ) * ‖θ‖)) <
          ((Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
            Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2)) * 1} ⊆
      {ω : Fin (n + 1) → E1 |
        ((n : ℝ) + 1) * (1 / 128 : ℝ) ≤ |∑ k : Fin (n + 1), ‖ω k‖ ^ 2 - ((n : ℝ) + 1)|} ∪
      {ω : Fin (n + 1) → E1 | (1 / 16 : ℝ) ≤ ‖e1SampleMean n ω‖} := by
  intro ω ⟨θ, _, hdist, hgt⟩; by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
  rcases hmem with ⟨hdev, hbar⟩
  have hθ : (1 : ℝ) < ‖θ‖ := by simpa [dist_zero_right] using hdist
  have hS_ge : (127 / 128 : ℝ) * ((n : ℝ) + 1) ≤ ∑ k : Fin (n + 1), ‖ω k‖ ^ 2 := by
    have h1 := (abs_lt.mp hdev).1; linarith
  have hbar_sq : ‖e1SampleMean n ω‖ ^ 2 ≤ 1 / 256 := by nlinarith [norm_nonneg (e1SampleMean n ω)]
  have hwithin : (253 / 256 : ℝ) * ((n : ℝ) + 1) ≤
      ∑ k : Fin (n + 1), ‖ω k - e1SampleMean n ω‖ ^ 2 := by
    have hcs := e1Pi_complete_square n ω 0; simp_rw [sub_zero] at hcs
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
  have hdiff : (15 / 16 : ℝ) * ‖θ‖ ≤ ‖e1SampleMean n ω - θ‖ := by
    have htri := norm_sub_norm_le θ (e1SampleMean n ω); rw [norm_sub_rev] at htri; linarith
  have hdiff_sq : (225 / 256 : ℝ) * ‖θ‖ ≤ ‖e1SampleMean n ω - θ‖ ^ 2 := by
    have h1 : (225 / 256 : ℝ) * ‖θ‖ ^ 2 ≤ ‖e1SampleMean n ω - θ‖ ^ 2 := by
      nlinarith [norm_nonneg (e1SampleMean n ω - θ)]
    nlinarith [show ‖θ‖ ≤ ‖θ‖ ^ 2 by nlinarith]
  have hS_θ : ((n : ℝ) + 1) * ((253 / 256 : ℝ) + (225 / 256 : ℝ) * ‖θ‖) ≤
      ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2 := by
    have hcs := e1Pi_complete_square n ω θ; nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
  have hlog_sqrt : Real.log (Real.sqrt (128 / 127 : ℝ)) ≤ 1 / 254 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128 / 127)
    rw [Real.log_sqrt (by norm_num)]; linarith
  have hpow : (Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) =
      Real.exp (((n : ℝ) + 1) * Real.log (Real.sqrt (128 / 127 : ℝ))) := by
    rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  have hexp_le : (Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
        Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2) * 1 ≤
      Real.exp (-((1 / 512 : ℝ) * ‖θ‖)) := by
    rw [mul_one, hpow, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlog_mul : ((n : ℝ) + 1) * Real.log (Real.sqrt (128 / 127 : ℝ)) ≤
        ((n : ℝ) + 1) * (1 / 254 : ℝ) := mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)
    have hquad_mul : -(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2 ≤
        -(1 / 256 : ℝ) * (((n : ℝ) + 1) * ((253 / 256 : ℝ) + (225 / 256 : ℝ) * ‖θ‖)) :=
      mul_le_mul_of_nonpos_left hS_θ (by norm_num)
    have hcoef : (1 / 254 : ℝ) - (1 / 256 : ℝ) * ((253 / 256 : ℝ) + (225 / 256 : ℝ) * ‖θ‖) ≤
        -(1 / 512 : ℝ) * ‖θ‖ := by linarith
    have hmul : ((n : ℝ) + 1) * ((1 / 254 : ℝ) -
        (1 / 256 : ℝ) * ((253 / 256 : ℝ) + (225 / 256 : ℝ) * ‖θ‖)) ≤
        1 * (-(1 / 512 : ℝ) * ‖θ‖) := by nlinarith
    linarith
  linarith

/-- Constructive i.i.d. non-vacuity witness for `PaperLib.Statistics.FiducialBvMConditions` on
the strictly proper open parameter domain `Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2`
(`paramDomain ≠ Set.univ`), with `D = 1`, `m n = n + 1`, `dataRef₀ = volume`, `P₀ θ = N(θ, 1)`,
and genuine finite product split measures `P^1_θ`, `P^2_θ` satisfying all conditions A1–A5 under
standard Lean axioms. -/
private theorem gaussianLocation_fiducialBvMConditions_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ cond : FiducialBvMConditions (Fin 1) (EuclideanSpace ℝ (Fin 1)),
        cond.paramDomain = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 ∧
        cond.paramDomain ≠ Set.univ ∧
        cond.D = 1 := by
  have hnt : Nontrivial E1 :=
    ⟨0, toLp 2 ![1], fun h ↦ zero_ne_one (congrArg (fun v : E1 ↦ v 0) h)⟩
  let dom : Set E1 := Metric.ball (0 : E1) 2
  have hdom_meas_pi : ∀ n : ℕ, MeasurableSet ((Set.univ : Set (Fin (n + 1) → E1)) ×ˢ dom) :=
    fun _ ↦ MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hdom_ne : dom ≠ Set.univ := fun h ↦ by
    have hmem : (toLp 2 ![3] : E1) ∈ dom := by rw [h]; exact Set.mem_univ _
    have hlt : ‖(toLp 2 ![3] : E1)‖ < 2 := by
      simpa [dom, Metric.mem_ball, dist_zero_right] using hmem
    have hsq : ‖(toLp 2 ![3] : E1)‖ ^ 2 = 3 ^ 2 := by rw [norm_sq_e1]; simp
    nlinarith [norm_nonneg (toLp 2 ![3] : E1)]
  let P₀ : E1 → Measure E1 :=
    fun θ ↦ ProbabilityTheory.multivariateGaussian θ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let r : ℕ → ℝ := fun n ↦ Real.sqrt ↑(n + 1)
  let p₀ : E1 → E1 → ℝ :=
    fun x θ ↦ TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix (Fin 1) (Fin 1) ℝ) x
  let p₁ : (n : ℕ) → (Fin (n + 1) → E1) → E1 → ℝ := fun n ω θ ↦ ∏ k : Fin (n + 1),
    TauCeti.Probability.multivariateGaussianPDFReal θ
      ((128 / 127 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (ω k)
  let p₂ : (n : ℕ) → (Fin (n + 1) → E1) → E1 → ℝ := fun n ω θ ↦
    (Real.sqrt (128 / 127 : ℝ)) ^ (n + 1) *
      Real.exp (-(1 / 256 : ℝ) * ∑ k : Fin (n + 1), ‖ω k - θ‖ ^ 2)
  let Z : (n : ℕ) → (Fin (n + 1) → E1) → ℝ := fun n ω ↦ ∫ u in Metric.closedBall (0 : E1) (r n * 1),
    (∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • u)) * 1
  have hr_pos : ∀ n, 0 < r n := fun n ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hloc_cont : ∀ (n : ℕ) (ω : Fin (n + 1) → E1),
      Continuous (fun v : E1 ↦ (∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • v)) * 1) :=
    fun n ω ↦ (continuous_finsetProd _ fun k _ ↦ by
      have heq : (fun v : E1 ↦ p₀ (ω k) (0 + (r n)⁻¹ • v)) = (fun w : E1 × E1 ↦
            TauCeti.Probability.multivariateGaussianPDFReal w.2
              ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) w.1) ∘
            fun v : E1 ↦ (ω k, 0 + (r n)⁻¹ • v) := funext fun _ ↦ by dsimp [p₀]; rw [one_smul]
      rw [heq]; exact (continuous_e1GaussianPDFReal 1).comp
        (continuous_const.prodMk (continuous_const.add (continuous_const_smul _)))).mul
      continuous_const
  have hZ_pos : ∀ n ω, 0 < Z n ω := fun n ω ↦ by
    have hpos : ∀ v : E1, 0 < (∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • v)) * 1 := fun v ↦ by
      rw [mul_one]; exact Finset.prod_pos fun k _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos _ _
    rw [show Z n ω = ∫ u in Metric.closedBall (0 : E1) (r n * 1),
        (∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • u)) * 1 from rfl,
      setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v ↦ (hpos v).le)
        ((hloc_cont n ω).continuousOn.integrableOn_compact (isCompact_closedBall 0 (r n * 1))),
      show Function.support (fun v ↦ (∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • v)) * 1) =
          Set.univ by
        ext v; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpos v).ne',
      Set.univ_inter]
    exact Metric.measure_closedBall_pos volume 0 (by simpa using hr_pos n)
  let locGFD : (n : ℕ) → (Fin (n + 1) → E1) → Measure E1 := fun n ω ↦
    volume.withDensity fun u ↦ ENNReal.ofReal ((Metric.closedBall (0 : E1) (r n * 1)).indicator
      (fun v ↦ ((∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • v)) * 1) / Z n ω) u)
  have hloc_prob : ∀ n ω, IsProbabilityMeasure (locGFD n ω) := fun n ω ↦ by
    constructor; dsimp [locGFD]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    set B := Metric.closedBall (0 : E1) (r n * 1); have hZp := hZ_pos n ω
    have hnn : ∀ v, 0 ≤ B.indicator
        (fun v ↦ ((∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • v)) * 1) / Z n ω) v := fun v ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) zero_le_one) hZp.le) v
    have hint : Integrable
        (B.indicator (fun v ↦ ((∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • v)) * 1) / Z n ω))
        volume := (((hloc_cont n ω).div_const _).continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : E1) (r n * 1))).integrable_indicator measurableSet_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      integral_indicator measurableSet_closedBall, integral_div,
      show ∫ u in B, (∏ k : Fin (n + 1), p₀ (ω k) (0 + (r n)⁻¹ • u)) * 1 = Z n ω from rfl,
      div_self hZp.ne', ENNReal.ofReal_one]
  have hp0_meas : Measurable ((Set.univ ×ˢ dom).indicator fun z : E1 × E1 ↦ p₀ z.1 z.2) := by
    have hcont : Continuous (fun z : E1 × E1 ↦ p₀ z.1 z.2) := by
      simpa only [p₀, one_smul] using continuous_e1GaussianPDFReal 1
    exact hcont.measurable.indicator (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)
  have hp1_meas : ∀ n, Measurable
      ((Set.univ ×ˢ dom).indicator fun z : (Fin (n + 1) → E1) × E1 ↦ p₁ n z.1 z.2) := fun n ↦
    (continuous_finsetProd Finset.univ fun k _ ↦ (continuous_e1GaussianPDFReal (128 / 127)).comp
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)).measurable.indicator
      (hdom_meas_pi n)
  have hp2_meas : ∀ n, Measurable
      ((Set.univ ×ˢ dom).indicator fun z : (Fin (n + 1) → E1) × E1 ↦ p₂ n z.1 z.2) := fun n ↦
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun k _ ↦ (((continuous_apply k).comp continuous_fst).sub
        continuous_snd).norm.pow 2)))).measurable.indicator (hdom_meas_pi n)
  have hp_fact : ∀ n ω θ, (∏ k : Fin (n + 1), p₀ (ω k) θ) = p₁ n ω θ * p₂ n ω θ := fun n ω θ ↦ by
    dsimp only [p₁, p₂]
    calc ∏ k : Fin (n + 1), p₀ (ω k) θ
        = ∏ k : Fin (n + 1), TauCeti.Probability.multivariateGaussianPDFReal θ
              ((128 / 127 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (ω k) *
            (Real.sqrt (128 / 127 : ℝ) * Real.exp (-(1 / 256 : ℝ) * ‖ω k - θ‖ ^ 2)) :=
          Finset.prod_congr rfl fun k _ ↦ e1Pi_pdf_factor θ (ω k)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
  have hP1_eq : ∀ n θ,
      (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E1)).withDensity
          (fun ω ↦ ENNReal.ofReal (p₁ n ω θ)) = Measure.pi fun _ : Fin (n + 1) ↦
        ProbabilityTheory.multivariateGaussian θ
          ((128 / 127 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    fun n θ ↦ e1Pi_scaled_withDensity (by norm_num) n θ
  have hP0_smul : ∀ θ : E1, P₀ θ =
      ProbabilityTheory.multivariateGaussian θ ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    fun θ ↦ by dsimp [P₀]; rw [one_smul]
  refine ⟨hnt, {
    paramDomain := dom, P₀ := P₀, dataRef₀ := volume, θ₀ := 0, fisherInfo := 1
    m := fun n ↦ n + 1, score₀ := fun ω ↦ ω, Δ := fun n ω ↦ r n • e1SampleMean n ω
    J := fun _ _ _ ↦ 1, p₀ := p₀, p₁ := p₁, p₂ := p₂, limPrior := fun _ ↦ 1
    γ := fun θ ↦ Real.exp (-((1 / 512 : ℝ) * ‖θ‖)), D := 1, localizedGFD := locGFD
    hParamOpen := Metric.isOpen_ball, hθ₀Mem := Metric.mem_ball_self (by norm_num)
    hD := zero_lt_one, hDataRefSigmaFinite := inferInstance
    hBallSub := fun θ hθ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hθ; rw [Metric.mem_ball, dist_zero_right]
      linarith
    hm_pos := fun _ ↦ Nat.le_add_left 1 _
    hm_top := tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.le_succ n)⟩
    hA1 := gaussianLocation1D_quadraticMeanDifferentiableAt_one
    hΔ := fun n ω ↦ by
      rw [inv_one, one_toEuclideanLin_e1]; dsimp [e1SampleMean, r]; rw [smul_smul]; congr 1
      have hrn : 0 < Real.sqrt ↑(n + 1) := hr_pos n
      have hsq : (n : ℝ) + 1 = Real.sqrt ↑(n + 1) ^ 2 := by
        rw [← Nat.cast_add_one, Real.sq_sqrt (by positivity)]
      rw [hsq]; field_simp [hrn.ne']
    hp0Meas := hp0_meas
    hp0Nonneg := fun _ _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
    hP0_density := fun θ _ ↦ by
      dsimp [P₀, p₀]
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one θ,
        TauCeti.Probability.multivariateGaussianPDF_def]
    hp1Meas := hp1_meas, hp2Meas := hp2_meas, hpFact := fun n ω θ _ ↦ hp_fact n ω θ
    hp1Nonneg := fun _ _ _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
    hp2Nonneg := fun _ _ _ _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le
    hP1Finite := fun n θ _ ↦ by rw [hP1_eq]; infer_instance
    hP2Finite := fun n θ _ ↦ e1Pi_hP2Finite n θ
    hLimMeas := measurable_const, hJPos := fun _ _ _ _ ↦ zero_lt_one
    hA2 := fun ε hε ↦ by simp [not_le.mpr hε]
    hA3 := ⟨continuousAt_const, zero_lt_one⟩, hJNonneg := fun _ _ _ _ ↦ zero_le_one
    hJMeas := fun n ↦ measurable_const.indicator (hdom_meas_pi n)
    hGammaNonneg := fun θ ↦ (Real.exp_pos _).le
    hGammaInt := TauCeti.integrable_exp_neg_mul_norm (volume : Measure E1) (by norm_num)
    hA4 := by
      have h_mean_tail : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ P₀ 0).real
            {ω : Fin (n + 1) → E1 | (1 / 16 : ℝ) ≤ ‖e1SampleMean n ω‖}) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ P₀ 0).real
              {ω : Fin (n + 1) → E1 | (1 / 16 : ℝ) ≤ ‖e1SampleMean n ω‖}) =
            fun n : ℕ ↦ (ProbabilityTheory.multivariateGaussian (0 : E1)
              ((1 * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real
                {y : E1 | (1 / 16 : ℝ) ≤ ‖y‖} := funext fun n ↦ by
          have hm : Measurable (e1SampleMean n) := (continuous_e1SampleMean n).measurable
          have hs : MeasurableSet {y : E1 | (1 / 16 : ℝ) ≤ ‖y‖} :=
            measurableSet_le measurable_const continuous_norm.measurable
          have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ P₀ 0) =
              Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.multivariateGaussian (0 : E1)
                ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by simp_rw [hP0_smul 0]
          rw [hpi, measureReal_def, measureReal_def, ← e1Pi_scaled_map_sampleMean zero_lt_one n 0,
            Measure.map_apply hm hs]; rfl
        rw [heq]; exact gaussLoc_norm_tail_tendsto zero_lt_one (by norm_num : (0 : ℝ) < 1 / 16)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦
          (measureReal_mono (e1Pi_hA4_subset n)).trans (measureReal_union_le _ _))
        (by simpa only [add_zero] using e1Pi_normSq_tail_tendsto.add h_mean_tail)
    hA5 := fun ε hε ↦ by
      let δ₀ : E1 → ℝ := Set.indicator {y : E1 | ε / 4 ≤ ‖y‖} (1 : E1 → ℝ)
      have hs : MeasurableSet {y : E1 | ε / 4 ≤ ‖y‖} :=
        measurableSet_le measurable_const continuous_norm.measurable
      have hδ₀_meas : Measurable δ₀ := measurable_const.indicator hs
      refine ⟨ε ^ 2 / 128, by positivity, fun n ω ↦ δ₀ (e1SampleMean n ω),
        fun n ↦ hδ₀_meas.comp (continuous_e1SampleMean n).measurable,
        fun n ω ↦ by by_cases h : ε / 4 ≤ ‖e1SampleMean n ω‖ <;> simp [δ₀, h], ?_, ?_⟩
      · have heq : (fun n : ℕ ↦ ∫ ω, δ₀ (e1SampleMean n ω)
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ P₀ 0)) =
            fun n : ℕ ↦ (ProbabilityTheory.multivariateGaussian (0 : E1)
              ((1 * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real
                {y : E1 | ε / 4 ≤ ‖y‖} := funext fun n ↦ by
          have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ P₀ 0) =
              Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.multivariateGaussian (0 : E1)
                ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by simp_rw [hP0_smul 0]
          rw [hpi, ← integral_indicator_one hs, ← e1Pi_scaled_map_sampleMean zero_lt_one n 0,
            integral_map (continuous_e1SampleMean n).measurable.aemeasurable
              hδ₀_meas.aestronglyMeasurable]
        rw [heq]; exact gaussLoc_norm_tail_tendsto zero_lt_one (by positivity)
      · filter_upwards [gaussLoc_scaled_exp_bound (k := 1) zero_lt_one (by norm_num) hε,
          gaussLoc_scaled_exp_bound (k := 128 / 127) (by norm_num) (by norm_num) hε]
          with n hP hP1 θ _ hdist
        have hexp_min : Real.exp (-(ε ^ 2 / 128) * (Real.sqrt ↑(n + 1)) ^ 2) ≤
            Real.exp (-(ε ^ 2 / 128) * (Real.sqrt ↑(n + 1)) ^ 2 * min (dist θ 0 ^ 2) 1) := by
          apply Real.exp_le_exp.mpr; rw [Nat.cast_add_one]
          nlinarith [min_le_right (dist θ 0 ^ 2) 1,
            show 0 ≤ (ε ^ 2 / 128) * Real.sqrt ((n : ℝ) + 1) ^ 2 by positivity]
        have hmap_int : ∀ (c : ℝ) (hc : 0 < c),
            ∫ ω, (1 - δ₀ (e1SampleMean n ω)) ∂(Measure.pi fun _ : Fin (n + 1) ↦
              ProbabilityTheory.multivariateGaussian θ
                (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
            ∫ y, (1 - δ₀ y) ∂(ProbabilityTheory.multivariateGaussian θ
              ((c * ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := fun c hc ↦ by
          rw [← e1Pi_scaled_map_sampleMean hc n θ]
          exact (integral_map (continuous_e1SampleMean n).measurable.aemeasurable
            (aestronglyMeasurable_const.sub hδ₀_meas.aestronglyMeasurable)).symm
        refine ⟨?_, ?_⟩
        · simp_rw [hP0_smul θ]; rw [hmap_int 1 zero_lt_one]
          exact (by rw [Nat.cast_add_one]; exact hP θ hdist :
            _ ≤ Real.exp (-(ε ^ 2 / 128) * Real.sqrt ↑(n + 1) ^ 2)).trans hexp_min
        · rw [hP1_eq, hmap_int (128 / 127 : ℝ) (by norm_num)]
          exact (by rw [Nat.cast_add_one]; exact hP1 θ hdist :
            _ ≤ Real.exp (-(ε ^ 2 / 128) * Real.sqrt ↑(n + 1) ^ 2)).trans hexp_min
    hGFDProb := hloc_prob, hGFDDensity := fun n ω ↦ ⟨Z n ω, hZ_pos n ω, rfl⟩
  }, rfl, hdom_ne, rfl⟩

end NonVacuityWitness

end PaperLib.Statistics

end
