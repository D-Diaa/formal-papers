module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.SaddlePoint
public import Mathlib.Probability.Decision.Risk.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Sion

/-!
# Wald Decision Theory, Bayes Admissibility, Minimax Duality, and Complete-Class Theorem

This module develops Wald's statistical decision theory over Mathlib's canonical Markov-kernel
risk definitions (`ProbabilityTheory.avgRisk`, `ProbabilityTheory.bayesRisk`, and
`ProbabilityTheory.minimaxRisk`), together with finite-game minimax duality via Sion's minimax
theorem (`Mathlib.Topology.Sion`) and Wald's complete-class theorem via geometric Hahn--Banach
separation (`Mathlib.Analysis.LocallyConvex.Separation`).

## Main declarations

- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.StatisticalDecisionProblem`: a statistical
  decision problem with parameter space `Θ`, observation space `𝓧`, action space `𝓐`, Markov
  data-generating kernel `model : ProbabilityTheory.Kernel Θ 𝓧`, and nonnegative extended-real
  loss `loss : Θ → 𝓐 → ℝ≥0∞`.
- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.frequentistRisk`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.bayesRisk`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.minBayesRisk`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.maxRisk`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.minimaxRisk`: frequentist, prior-averaged
  Bayes, minimal Bayes, worst-case frequentist, and minimax risks, with bridges to Mathlib's
  `ProbabilityTheory.avgRisk`, `ProbabilityTheory.bayesRisk`, and `ProbabilityTheory.minimaxRisk`,
  monotonicity, and convex mixture linearity.
- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.IsBayesRule`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.Dominates`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.StrictlyDominates`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.IsAdmissible`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.IsMinimax`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.IsEqualizerRule`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.IsLeastFavorablePrior`: decision-theoretic
  optimality and dominance predicates.
- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.uniqueBayes_isAdmissible`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.strictlyPositivePrior_bayes_isAdmissible`:
  admissibility of unique Bayes rules and of finite-risk Bayes rules under strictly positive finite
  priors on finite parameter spaces.
- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.equalizerBayes_isMinimax`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.leastFavorableSeq_minimax`: minimaxity and
  least favorability of constant-risk / bounded-risk Bayes rules and limiting-Bayes sequences.
- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.FiniteRandomizedRule`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteGame_exists_saddlePoint`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteGame_vonNeumann_minimax`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteGame_admissible_isBayes`,
  `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteGame_bayesRules_completeClass`:
  finite decision games parameterized by standard simplices (`Convexity.StdSimplex`), bridges to
  Markov kernels and probability measures, von Neumann minimax equality and saddle-point existence,
  and Wald's complete-class theorem that every admissible randomized rule is Bayes.
- `PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.binaryTestingProblem`: concrete 2-state,
  2-observation, 2-action binary hypothesis testing problem (with internal non-vacuity witnesses).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes

universe u v w

/-! ### Statistical Decision Problems and Risk Functionals -/

section RiskTheory

/-- A statistical decision problem with parameter space `Θ`, observation space `𝓧`, and action
space `𝓐`, consisting of a Markov data-generating kernel `model : Kernel Θ 𝓧` and a
nonnegative extended-real loss function `loss : Θ → 𝓐 → ℝ≥0∞`. -/
@[ext]
structure StatisticalDecisionProblem (Θ : Type u) (𝓧 : Type v) (𝓐 : Type w)
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐] where
  /-- Data-generating sampling kernel from parameters `Θ` to observations `𝓧`. -/
  model : Kernel Θ 𝓧
  /-- Sampling model is a Markov kernel. -/
  isMarkov : IsMarkovKernel model
  /-- Nonnegative extended-real loss function on parameters and actions. -/
  loss : Θ → 𝓐 → ℝ≥0∞

attribute [instance] StatisticalDecisionProblem.isMarkov

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}
  [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐]

/-- The frequentist risk $R(P, \delta, \theta) = \int \ell(\theta, a)\, d(\delta \circ P)_\theta(a)$
of a randomized decision rule `δ : Kernel 𝓧 𝓐` at parameter `θ : Θ`. -/
noncomputable def frequentistRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ y, P.loss θ y ∂((δ ∘ₖ P.model) θ)

/-- Definitional unfolding of `frequentistRisk`. -/
theorem frequentistRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    frequentistRisk P δ = fun θ ↦ ∫⁻ y, P.loss θ y ∂((δ ∘ₖ P.model) θ) := by rfl

/-- Pointwise evaluation formula for `frequentistRisk`. -/
@[simp, grind =]
theorem frequentistRisk_apply (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) :
    frequentistRisk P δ θ = ∫⁻ y, P.loss θ y ∂((δ ∘ₖ P.model) θ) := by rfl

/-- The Bayes risk $r(P, \pi, \delta)$ of a decision rule `δ : Kernel 𝓧 𝓐` with respect to a
prior measure `π : Measure Θ`, defined directly via Mathlib's `ProbabilityTheory.avgRisk`. -/
noncomputable def bayesRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) (δ : Kernel 𝓧 𝓐) : ℝ≥0∞ :=
  ProbabilityTheory.avgRisk P.loss P.model δ π

/-- Definitional unfolding of `bayesRisk`. -/
theorem bayesRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π δ = ProbabilityTheory.avgRisk P.loss P.model δ π := by rfl

/-- Characterization of `bayesRisk` as the prior integral of `frequentistRisk`. -/
theorem bayesRisk_eq_lintegral_frequentistRisk
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π δ = ∫⁻ θ, frequentistRisk P δ θ ∂π := by rfl

/-- The minimum Bayes risk $r^*(P, \pi) = \inf_{\delta} r(P, \pi, \delta)$ over all Markov
decision rules, defined via Mathlib's `ProbabilityTheory.bayesRisk`. -/
noncomputable def minBayesRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) : ℝ≥0∞ :=
  ProbabilityTheory.bayesRisk P.loss P.model π

/-- Definitional unfolding of `minBayesRisk`. -/
theorem minBayesRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    minBayesRisk P π = ProbabilityTheory.bayesRisk P.loss P.model π := by rfl

/-- `minBayesRisk` equals the infimum of `bayesRisk P π δ` over all Markov kernels `δ`. -/
theorem minBayesRisk_eq_iInf (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    minBayesRisk P π = ⨅ (δ : Kernel 𝓧 𝓐) (_ : IsMarkovKernel δ), bayesRisk P π δ := by rfl

/-- The worst-case frequentist risk $\sup_{\theta \in \Theta} R(P, \delta, \theta)$ of a
decision rule `δ : Kernel 𝓧 𝓐`. -/
noncomputable def maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : ℝ≥0∞ :=
  ⨆ θ, frequentistRisk P δ θ

/-- Definitional unfolding of `maxRisk`. -/
theorem maxRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    maxRisk P δ = ⨆ θ, frequentistRisk P δ θ := by rfl

/-- The minimax risk $R^*(P)$ of the decision problem `P`, defined via Mathlib's
`ProbabilityTheory.minimaxRisk`. -/
noncomputable def minimaxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) : ℝ≥0∞ :=
  ProbabilityTheory.minimaxRisk P.loss P.model

/-- Definitional unfolding of `minimaxRisk`. -/
theorem minimaxRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) :
    minimaxRisk P = ProbabilityTheory.minimaxRisk P.loss P.model := by rfl

/-- `minimaxRisk` equals the infimum of `maxRisk P δ` over all Markov kernels `δ`. -/
theorem minimaxRisk_eq_iInf_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) :
    minimaxRisk P = ⨅ (δ : Kernel 𝓧 𝓐) (_ : IsMarkovKernel δ), maxRisk P δ := by rfl

/-- `δ` is a Bayes rule for `π` if it is a Markov kernel attaining `minBayesRisk P π`. -/
def IsBayesRule (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) (δ : Kernel 𝓧 𝓐) : Prop :=
  IsMarkovKernel δ ∧ bayesRisk P π δ = minBayesRisk P π

/-- Definitional characterization of `IsBayesRule`. -/
@[simp, grind =]
theorem isBayesRule_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    IsBayesRule P π δ ↔ IsMarkovKernel δ ∧ bayesRisk P π δ = minBayesRisk P π := by rfl

/-- Weak frequentist dominance: `δ₁` dominates `δ₂` if `R(P, δ₁, θ) ≤ R(P, δ₂, θ)` for all `θ`. -/
def Dominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) : Prop :=
  ∀ θ, frequentistRisk P δ₁ θ ≤ frequentistRisk P δ₂ θ

/-- Definitional characterization of `Dominates`. -/
@[grind =]
theorem dominates_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) :
    Dominates P δ₁ δ₂ ↔ ∀ θ, frequentistRisk P δ₁ θ ≤ frequentistRisk P δ₂ θ := by rfl

/-- Strict frequentist dominance: `δ₁` dominates `δ₂` and achieves strictly smaller risk at
some parameter `θ₀`. -/
def StrictlyDominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ₁ δ₂ : Kernel 𝓧 𝓐) : Prop :=
  Dominates P δ₁ δ₂ ∧ ∃ θ₀, frequentistRisk P δ₁ θ₀ < frequentistRisk P δ₂ θ₀

/-- Definitional characterization of `StrictlyDominates`. -/
@[grind =]
theorem strictlyDominates_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ₁ δ₂ : Kernel 𝓧 𝓐) :
    StrictlyDominates P δ₁ δ₂ ↔
      Dominates P δ₁ δ₂ ∧ ∃ θ₀, frequentistRisk P δ₁ θ₀ < frequentistRisk P δ₂ θ₀ := by rfl

/-- A decision rule `δ` is admissible if it is a Markov kernel and no Markov kernel strictly
dominates `δ`. -/
def IsAdmissible (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : Prop :=
  IsMarkovKernel δ ∧ ¬ ∃ δ' : Kernel 𝓧 𝓐, IsMarkovKernel δ' ∧ StrictlyDominates P δ' δ

/-- Definitional characterization of `IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsAdmissible P δ ↔
      IsMarkovKernel δ ∧ ¬ ∃ δ' : Kernel 𝓧 𝓐, IsMarkovKernel δ' ∧ StrictlyDominates P δ' δ := by rfl

/-- A decision rule `δ` is minimax if it is a Markov kernel attaining `minimaxRisk P`. -/
def IsMinimax (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : Prop :=
  IsMarkovKernel δ ∧ maxRisk P δ = minimaxRisk P

/-- Definitional characterization of `IsMinimax`. -/
@[simp, grind =]
theorem isMinimax_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsMinimax P δ ↔ IsMarkovKernel δ ∧ maxRisk P δ = minimaxRisk P := by rfl

/-- A decision rule `δ` is an equalizer rule if its frequentist risk is constant over `Θ`. -/
def IsEqualizerRule (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : Prop :=
  ∃ c : ℝ≥0∞, ∀ θ, frequentistRisk P δ θ = c

/-- Definitional characterization of `IsEqualizerRule`. -/
@[grind =]
theorem isEqualizerRule_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsEqualizerRule P δ ↔ ∃ c : ℝ≥0∞, ∀ θ, frequentistRisk P δ θ = c := by rfl

/-- A prior measure `π` on `Θ` is least favorable if it is a probability measure maximizing
`minBayesRisk P` among all probability priors on `Θ`. -/
def IsLeastFavorablePrior (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ π' : Measure Θ, IsProbabilityMeasure π' → minBayesRisk P π' ≤ minBayesRisk P π

/-- Definitional characterization of `IsLeastFavorablePrior`. -/
@[grind =]
theorem isLeastFavorablePrior_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    IsLeastFavorablePrior P π ↔
      IsProbabilityMeasure π ∧
        ∀ π' : Measure Θ, IsProbabilityMeasure π' → minBayesRisk P π' ≤ minBayesRisk P π := by rfl

/-! #### Basic Properties, Monotonicity, and Convex Mixture Linearity -/

section RiskCalculus

/-- Frequentist risk is bounded above by `maxRisk`. -/
theorem frequentistRisk_le_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) : frequentistRisk P δ θ ≤ maxRisk P δ := by
  rw [maxRisk_def]; exact le_iSup (frequentistRisk P δ) θ

/-- Minimal Bayes risk is bounded above by the Bayes risk of any Markov rule. -/
theorem minBayesRisk_le_bayesRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    (δ : Kernel 𝓧 𝓐) [IsMarkovKernel δ] : minBayesRisk P π ≤ bayesRisk P π δ :=
  ProbabilityTheory.bayesRisk_le_avgRisk P.loss P.model δ π

/-- Minimax risk is bounded above by `maxRisk P δ` for any Markov rule `δ`. -/
theorem minimaxRisk_le_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) [hδ : IsMarkovKernel δ] : minimaxRisk P ≤ maxRisk P δ := by
  rw [minimaxRisk_eq_iInf_maxRisk]; exact iInf₂_le δ hδ

/-- Weak minimax inequality: for any probability prior `π`, `minBayesRisk P π ≤ minimaxRisk P`. -/
theorem minBayesRisk_le_minimaxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    [IsProbabilityMeasure π] : minBayesRisk P π ≤ minimaxRisk P :=
  ProbabilityTheory.bayesRisk_le_minimaxRisk P.loss P.model π

/-- For a probability prior `π`, `bayesRisk P π δ ≤ maxRisk P δ`. -/
theorem bayesRisk_le_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) [IsProbabilityMeasure π] (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π δ ≤ maxRisk P δ :=
  ProbabilityTheory.avgRisk_le_iSup_risk P.loss P.model δ π

/-- Zero decision kernel has zero frequentist risk. -/
theorem frequentistRisk_zero_rule (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (θ : Θ) :
    frequentistRisk P (0 : Kernel 𝓧 𝓐) θ = 0 := by simp [frequentistRisk_apply]

/-- Zero prior has zero Bayes risk. -/
@[simp]
theorem bayesRisk_zero_prior (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P 0 δ = 0 := by simp [bayesRisk_def]

/-- Zero decision kernel has zero Bayes risk. -/
@[simp]
theorem bayesRisk_zero_rule (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    bayesRisk P π (0 : Kernel 𝓧 𝓐) = 0 := by simp [bayesRisk_def]

/-- Pointwise monotonicity of `frequentistRisk` in the loss function. -/
theorem frequentistRisk_mono_loss {P₁ P₂ : StatisticalDecisionProblem Θ 𝓧 𝓐}
    (hmodel : P₁.model = P₂.model) (hloss : ∀ θ a, P₁.loss θ a ≤ P₂.loss θ a)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) : frequentistRisk P₁ δ θ ≤ frequentistRisk P₂ δ θ := by
  rw [frequentistRisk_apply, frequentistRisk_apply, hmodel]; exact lintegral_mono fun a ↦ hloss θ a

/-- Monotonicity of `bayesRisk` under frequentist dominance. -/
theorem bayesRisk_mono_of_dominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    {δ₁ δ₂ : Kernel 𝓧 𝓐} (h : Dominates P δ₁ δ₂) : bayesRisk P π δ₁ ≤ bayesRisk P π δ₂ := by
  rw [bayesRisk_eq_lintegral_frequentistRisk, bayesRisk_eq_lintegral_frequentistRisk]
  exact lintegral_mono fun θ ↦ h θ

/-- Monotonicity of `bayesRisk` in the prior measure. -/
theorem bayesRisk_mono_prior (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    {π₁ π₂ : Measure Θ} (hπ : π₁ ≤ π₂) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π₁ δ ≤ bayesRisk P π₂ δ := by
  rw [bayesRisk_eq_lintegral_frequentistRisk, bayesRisk_eq_lintegral_frequentistRisk]
  exact lintegral_mono' hπ le_rfl

/-- Monotonicity of `maxRisk` under frequentist dominance. -/
theorem maxRisk_mono_of_dominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    {δ₁ δ₂ : Kernel 𝓧 𝓐} (h : Dominates P δ₁ δ₂) :
    maxRisk P δ₁ ≤ maxRisk P δ₂ := iSup_mono fun θ ↦ h θ

/-- Binary convex mixture of two kernels `δ₁, δ₂ : Kernel 𝓧 𝓐` with weights `α, β : ℝ≥0∞`. -/
noncomputable def mixKernel (α β : ℝ≥0∞) (δ₁ δ₂ : Kernel 𝓧 𝓐) : Kernel 𝓧 𝓐 where
  toFun x := α • δ₁ x + β • δ₂ x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe δ₁ hs).const_mul α).add
      ((Kernel.measurable_coe δ₂ hs).const_mul β)

/-- Pointwise evaluation of `mixKernel`. -/
@[simp, grind =]
theorem mixKernel_apply (α β : ℝ≥0∞) (δ₁ δ₂ : Kernel 𝓧 𝓐) (x : 𝓧) :
    mixKernel α β δ₁ δ₂ x = α • δ₁ x + β • δ₂ x := by rfl

/-- A convex combination of Markov kernels with weights summing to `1` is a Markov kernel. -/
theorem isMarkovKernel_mixKernel {α β : ℝ≥0∞} (hab : α + β = 1)
    (δ₁ δ₂ : Kernel 𝓧 𝓐) [IsMarkovKernel δ₁] [IsMarkovKernel δ₂] :
    IsMarkovKernel (mixKernel α β δ₁ δ₂) where
  isProbabilityMeasure x := ⟨by
    simp only [mixKernel_apply, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hab]⟩

/-- A binary convex mixture of two prior measures `π₁, π₂ : Measure Θ`. -/
noncomputable def mixPrior (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) : Measure Θ := α • π₁ + β • π₂

/-- Definitional unfolding of `mixPrior`. -/
theorem mixPrior_def (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) :
    mixPrior α β π₁ π₂ = α • π₁ + β • π₂ := by rfl

/-- Set evaluation of `mixPrior`. -/
@[simp, grind =]
theorem mixPrior_apply (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) (s : Set Θ) :
    mixPrior α β π₁ π₂ s = α * π₁ s + β * π₂ s := by simp [mixPrior_def]

/-- A convex combination of probability priors with weights summing to `1` is a probability
measure. -/
theorem isProbabilityMeasure_mixPrior {α β : ℝ≥0∞} (hab : α + β = 1)
    (π₁ π₂ : Measure Θ) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] :
    IsProbabilityMeasure (mixPrior α β π₁ π₂) := ⟨by simp [hab]⟩

private lemma mixKernel_comp (α β : ℝ≥0∞) (δ₁ δ₂ : Kernel 𝓧 𝓐) (P : Kernel Θ 𝓧) (θ : Θ) :
    (mixKernel α β δ₁ δ₂ ∘ₖ P) θ = α • ((δ₁ ∘ₖ P) θ) + β • ((δ₂ ∘ₖ P) θ) := by
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, add_apply, smul_apply, smul_apply,
    Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs]
  simp only [mixKernel_apply, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left ((Kernel.measurable_coe δ₁ hs).const_mul α),
    lintegral_const_mul _ (Kernel.measurable_coe δ₁ hs),
    lintegral_const_mul _ (Kernel.measurable_coe δ₂ hs)]

/-- Linearity of `frequentistRisk` under convex mixtures of decision rules. -/
theorem frequentistRisk_mixKernel (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (α β : ℝ≥0∞) (δ₁ δ₂ : Kernel 𝓧 𝓐) (θ : Θ) :
    frequentistRisk P (mixKernel α β δ₁ δ₂) θ =
      α * frequentistRisk P δ₁ θ + β * frequentistRisk P δ₂ θ := by
  rw [frequentistRisk_apply, mixKernel_comp, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  rfl

/-- Linearity of `bayesRisk` under convex mixtures of decision rules. -/
theorem bayesRisk_mixKernel_of_ne_top (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    {α β : ℝ≥0∞} (hα : α ≠ ∞) (hβ : β ≠ ∞) (δ₁ δ₂ : Kernel 𝓧 𝓐)
    (hm₁ : Measurable (frequentistRisk P δ₁)) :
    bayesRisk P π (mixKernel α β δ₁ δ₂) = α * bayesRisk P π δ₁ + β * bayesRisk P π δ₂ := by
  rw [bayesRisk_eq_lintegral_frequentistRisk]
  simp_rw [frequentistRisk_mixKernel]
  rw [lintegral_add_left (hm₁.const_mul α), lintegral_const_mul' _ _ hα,
    lintegral_const_mul' _ _ hβ]
  rfl

/-- Linearity of `bayesRisk` under convex mixtures of prior measures. -/
theorem bayesRisk_mixPrior (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P (mixPrior α β π₁ π₂) δ = α * bayesRisk P π₁ δ + β * bayesRisk P π₂ δ := by
  rw [bayesRisk_eq_lintegral_frequentistRisk, mixPrior_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  rfl

/-- Concavity of `minBayesRisk` as a function of the prior measure. -/
theorem le_minBayesRisk_mixPrior (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) :
    α * minBayesRisk P π₁ + β * minBayesRisk P π₂ ≤ minBayesRisk P (mixPrior α β π₁ π₂) := by
  refine le_iInf₂ fun δ hδ ↦ ?_
  rw [minBayesRisk_def] at *
  change α * minBayesRisk P π₁ + β * minBayesRisk P π₂ ≤ bayesRisk P (mixPrior α β π₁ π₂) δ
  rw [bayesRisk_mixPrior]
  exact add_le_add (mul_le_mul_right (minBayesRisk_le_bayesRisk P π₁ δ) α)
    (mul_le_mul_right (minBayesRisk_le_bayesRisk P π₂ δ) β)

end RiskCalculus

/-! ### Core Wald Theorems: Bayes Admissibility, Equalizers, and Least Favorable Sequences -/

section WaldCore

/-- **Unique Bayes rule admissibility**: any Bayes rule for a prior `π` whose frequentist risk
function is unique among all Bayes rules for `π` is admissible. -/
theorem uniqueBayes_isAdmissible
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐)
    (hbayes : IsBayesRule P π δ)
    (hunique : ∀ δ' : Kernel 𝓧 𝓐, IsBayesRule P π δ' →
      ∀ θ, frequentistRisk P δ' θ = frequentistRisk P δ θ) :
    IsAdmissible P δ := by
  refine ⟨hbayes.1, ?_⟩
  rintro ⟨δ', hδ', hdom, θ₀, hlt⟩
  have hbayes' : IsBayesRule P π δ' := ⟨hδ',
    le_antisymm ((bayesRisk_mono_of_dominates P π hdom).trans_eq hbayes.2)
      (minBayesRisk_le_bayesRisk P π δ')⟩
  exact (hunique δ' hbayes' θ₀).not_lt hlt

/-- **Strictly positive prior Bayes admissibility**: on a finite parameter space `[Finite Θ]` with
measurable singletons and a finite prior `π` assigning strictly positive mass `0 < π {θ}` to every
parameter `θ`, every Bayes rule with finite Bayes risk is admissible. -/
theorem strictlyPositivePrior_bayes_isAdmissible [Finite Θ]
    [MeasurableSingletonClass Θ]
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) [IsFiniteMeasure π]
    (hpos : ∀ θ, 0 < π {θ}) (δ : Kernel 𝓧 𝓐)
    (hbayes : IsBayesRule P π δ) (hfin : bayesRisk P π δ < ∞) :
    IsAdmissible P δ := by
  classical
  have _ : Fintype Θ := Fintype.ofFinite Θ
  have _ : IsMarkovKernel δ := hbayes.1
  refine ⟨hbayes.1, ?_⟩
  rintro ⟨δ', hδ', hdom, θ₀, hlt⟩
  have hsum : ∀ κ : Kernel 𝓧 𝓐,
      bayesRisk P π κ = ∑ θ : Θ, frequentistRisk P κ θ * π {θ} := fun κ ↦ by
    rw [bayesRisk_eq_lintegral_frequentistRisk, lintegral_fintype]
  have hterm_le : ∀ θ : Θ,
      frequentistRisk P δ' θ * π {θ} ≤ frequentistRisk P δ θ * π {θ} := fun θ ↦
    mul_le_mul_left (hdom θ) (π {θ})
  have hterm_lt :
      frequentistRisk P δ' θ₀ * π {θ₀} < frequentistRisk P δ θ₀ * π {θ₀} := by
    rw [mul_comm _ (π {θ₀}), mul_comm _ (π {θ₀})]
    exact ENNReal.mul_lt_mul_right (hpos θ₀).ne' (measure_ne_top π {θ₀}) hlt
  have hsum_lt :
      (∑ θ : Θ, frequentistRisk P δ' θ * π {θ}) <
        ∑ θ : Θ, frequentistRisk P δ θ * π {θ} := by
    have hsplit : ∀ f : Θ → ℝ≥0∞,
        (∑ θ : Θ, f θ) = f θ₀ + ∑ θ ∈ Finset.univ.erase θ₀, f θ := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ θ₀)).symm
    rw [hsplit _, hsplit _]
    have hrest_le :
        (∑ θ ∈ Finset.univ.erase θ₀, frequentistRisk P δ' θ * π {θ}) ≤
          ∑ θ ∈ Finset.univ.erase θ₀, frequentistRisk P δ θ * π {θ} :=
      Finset.sum_le_sum fun θ _ ↦ hterm_le θ
    have hfin_sum : (∑ θ : Θ, frequentistRisk P δ θ * π {θ}) < ∞ := by rwa [← hsum δ]
    have hrest_lt_top :
        (∑ θ ∈ Finset.univ.erase θ₀, frequentistRisk P δ θ * π {θ}) < ∞ := by
      have hle : (∑ θ ∈ Finset.univ.erase θ₀, frequentistRisk P δ θ * π {θ}) ≤
          ∑ θ : Θ, frequentistRisk P δ θ * π {θ} := by
        rw [hsplit (fun θ ↦ frequentistRisk P δ θ * π {θ})]
        exact le_add_self
      exact hle.trans_lt hfin_sum
    exact ENNReal.add_lt_add_of_lt_of_le (hrest_le.trans_lt hrest_lt_top).ne hterm_lt hrest_le
  rw [← hsum δ', ← hsum δ] at hsum_lt
  exact (hsum_lt.trans_eq hbayes.2).not_ge (minBayesRisk_le_bayesRisk P π δ')

/-- **Saddle-point / bounded-risk Bayes minimaxity**: if `π` is a probability prior and `δ` is a
Bayes rule for `π` whose worst-case risk satisfies `maxRisk P δ ≤ bayesRisk P π δ`, then `δ` is
minimax, `π` is least favorable, `minimaxRisk P = maxRisk P δ`, and
`minBayesRisk P π = minimaxRisk P`. -/
theorem boundedRisk_bayes_isMinimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) [hπ : IsProbabilityMeasure π]
    (δ : Kernel 𝓧 𝓐) (hbayes : IsBayesRule P π δ)
    (hle : maxRisk P δ ≤ bayesRisk P π δ) :
    IsMinimax P δ ∧ IsLeastFavorablePrior P π ∧
      minimaxRisk P = maxRisk P δ ∧ minBayesRisk P π = minimaxRisk P := by
  have _ : IsMarkovKernel δ := hbayes.1
  have hmax_le_min : maxRisk P δ ≤ minBayesRisk P π := hle.trans_eq hbayes.2
  have hmin_eq : minBayesRisk P π = minimaxRisk P :=
    le_antisymm (minBayesRisk_le_minimaxRisk P π) ((minimaxRisk_le_maxRisk P δ).trans hmax_le_min)
  have hmax_eq : maxRisk P δ = minimaxRisk P :=
    le_antisymm (hmax_le_min.trans (minBayesRisk_le_minimaxRisk P π)) (minimaxRisk_le_maxRisk P δ)
  refine ⟨⟨hbayes.1, hmax_eq⟩, ⟨hπ, fun π' _ ↦ ?_⟩, hmax_eq.symm, hmin_eq⟩
  exact (minBayesRisk_le_minimaxRisk P π').trans_eq hmin_eq.symm

/-- **Bayes equalizer minimax theorem**: any Bayes rule `δ` with respect to a probability prior `π`
that is an equalizer rule is minimax, and `π` is least favorable
(`minBayesRisk P π = minimaxRisk P`). -/
theorem equalizerBayes_isMinimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) [IsProbabilityMeasure π]
    (δ : Kernel 𝓧 𝓐) (hbayes : IsBayesRule P π δ) (heq : IsEqualizerRule P δ) :
    IsMinimax P δ ∧ IsLeastFavorablePrior P π ∧ minBayesRisk P π = minimaxRisk P := by
  rcases heq with ⟨c, hc⟩
  have hbayes_eq : bayesRisk P π δ = c := by
    rw [bayesRisk_eq_lintegral_frequentistRisk]; simp_rw [hc]; simp
  have hmax_le : maxRisk P δ ≤ bayesRisk P π δ := by
    rw [hbayes_eq, maxRisk_def]; exact iSup_le fun θ ↦ (hc θ).le
  have h := boundedRisk_bayes_isMinimax P π δ hbayes hmax_le
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Least-favorable sequence minimax theorem** (limit form): if `π : ℕ → Measure Θ` is a
sequence of probability priors with `Tendsto (fun n ↦ minBayesRisk P (π n)) atTop (𝓝 c)` and
`maxRisk P δ ≤ c` for a Markov rule `δ`, then `IsMinimax P δ`, `minimaxRisk P = maxRisk P δ`, and
`⨆ n, minBayesRisk P (π n) = minimaxRisk P`. -/
theorem leastFavorableSeq_minimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : ℕ → Measure Θ)
    (hπ : ∀ n, IsProbabilityMeasure (π n)) (δ : Kernel 𝓧 𝓐) [hδ : IsMarkovKernel δ]
    (c : ℝ≥0∞) (htend : Tendsto (fun n ↦ minBayesRisk P (π n)) atTop (𝓝 c))
    (hle : maxRisk P δ ≤ c) :
    IsMinimax P δ ∧ minimaxRisk P = maxRisk P δ ∧
      (⨆ n, minBayesRisk P (π n)) = minimaxRisk P := by
  have h_le_iSup : c ≤ ⨆ n, minBayesRisk P (π n) :=
    le_of_tendsto htend (Eventually.of_forall fun n ↦ le_iSup (fun m ↦ minBayesRisk P (π m)) n)
  have hiSup_le : (⨆ n, minBayesRisk P (π n)) ≤ minimaxRisk P :=
    iSup_le fun n ↦ by have := hπ n; exact minBayesRisk_le_minimaxRisk P (π n)
  have hmin_eq : minimaxRisk P = maxRisk P δ :=
    le_antisymm (minimaxRisk_le_maxRisk P δ) (hle.trans (h_le_iSup.trans hiSup_le))
  have hiSup_eq : (⨆ n, minBayesRisk P (π n)) = minimaxRisk P :=
    le_antisymm hiSup_le (hmin_eq.symm ▸ (minimaxRisk_le_maxRisk P δ).trans (hle.trans h_le_iSup))
  exact ⟨⟨hδ, hmin_eq.symm⟩, hmin_eq, hiSup_eq⟩

/-- **Least-favorable sequence minimax theorem** (supremum form): if `π : ℕ → Measure Θ` is a
sequence of probability priors and `δ` is a Markov rule with
`maxRisk P δ ≤ ⨆ n, minBayesRisk P (π n)`, then `IsMinimax P δ`, `minimaxRisk P = maxRisk P δ`,
and `⨆ n, minBayesRisk P (π n) = minimaxRisk P`. -/
theorem leastFavorableSeq_iSup_minimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : ℕ → Measure Θ)
    (hπ : ∀ n, IsProbabilityMeasure (π n)) (δ : Kernel 𝓧 𝓐) [hδ : IsMarkovKernel δ]
    (hle : maxRisk P δ ≤ ⨆ n, minBayesRisk P (π n)) :
    IsMinimax P δ ∧ minimaxRisk P = maxRisk P δ ∧
      (⨆ n, minBayesRisk P (π n)) = minimaxRisk P := by
  have hiSup_le : (⨆ n, minBayesRisk P (π n)) ≤ minimaxRisk P :=
    iSup_le fun n ↦ by have := hπ n; exact minBayesRisk_le_minimaxRisk P (π n)
  have hmin_eq : minimaxRisk P = maxRisk P δ :=
    le_antisymm (minimaxRisk_le_maxRisk P δ) (hle.trans hiSup_le)
  have hiSup_eq : (⨆ n, minBayesRisk P (π n)) = minimaxRisk P :=
    le_antisymm hiSup_le ((minimaxRisk_le_maxRisk P δ).trans hle)
  exact ⟨⟨hδ, hmin_eq.symm⟩, hmin_eq, hiSup_eq⟩

end WaldCore

end RiskTheory

/-! ### Finite-Game Von Neumann Minimax Theorem and Wald Complete-Class Duality -/

section FiniteGames

/-- Randomized decision rules on finite observation and action spaces
`𝓧 → Convexity.StdSimplex ℝ 𝓐`. -/
abbrev FiniteRandomizedRule (𝓧 : Type v) (𝓐 : Type w) := 𝓧 → Convexity.StdSimplex ℝ 𝓐

/-- Probability priors on a finite parameter space `Convexity.StdSimplex ℝ Θ`. -/
abbrev FinitePrior (Θ : Type u) := Convexity.StdSimplex ℝ Θ

section FiniteDefinitions

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}

/-- Real-valued frequentist risk of a finite randomized rule `δ : 𝓧 → StdSimplex ℝ 𝓐` under
sampling probabilities `p : Θ → 𝓧 → ℝ` and loss `L : Θ → 𝓐 → ℝ`. -/
noncomputable def finiteRisk [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) (θ : Θ) : ℝ :=
  ∑ x : 𝓧, p θ x * ∑ a : 𝓐, (δ x).weights a * L θ a

/-- Definitional unfolding of `finiteRisk`. -/
theorem finiteRisk_def [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) :
    finiteRisk p L δ = fun θ ↦ ∑ x : 𝓧, p θ x * ∑ a : 𝓐, (δ x).weights a * L θ a := by rfl

/-- Evaluation formula for `finiteRisk`. -/
@[simp, grind =]
theorem finiteRisk_apply [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) (θ : Θ) :
    finiteRisk p L δ θ = ∑ x : 𝓧, p θ x * ∑ a : 𝓐, (δ x).weights a * L θ a := by rfl

/-- Real-valued Bayes risk of a finite randomized rule `δ` under a simplex prior
`π : StdSimplex ℝ Θ`. -/
noncomputable def finiteBayesRisk [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) : ℝ :=
  ∑ θ : Θ, π.weights θ * finiteRisk p L δ θ

/-- Definitional unfolding of `finiteBayesRisk`. -/
theorem finiteBayesRisk_def [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) :
    finiteBayesRisk p L π δ = ∑ θ : Θ, π.weights θ * finiteRisk p L δ θ := by rfl

/-- Evaluation formula for `finiteBayesRisk`. -/
@[simp, grind =]
theorem finiteBayesRisk_apply [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) :
    finiteBayesRisk p L π δ = ∑ θ : Θ, π.weights θ * finiteRisk p L δ θ := by rfl

/-- Worst-case real frequentist risk of a finite randomized rule `δ` over `[Nonempty Θ]`. -/
noncomputable def finiteMaxRisk [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (δ : FiniteRandomizedRule 𝓧 𝓐) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun θ ↦ finiteRisk p L δ θ)

/-- Characterization of upper bounds on `finiteMaxRisk`. -/
theorem finiteMaxRisk_le_iff [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (δ : FiniteRandomizedRule 𝓧 𝓐) (c : ℝ) :
    finiteMaxRisk p L δ ≤ c ↔ ∀ θ, finiteRisk p L δ θ ≤ c := by simp [finiteMaxRisk]

/-- Every `finiteRisk p L δ θ` is bounded above by `finiteMaxRisk p L δ`. -/
theorem finiteRisk_le_finiteMaxRisk [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (δ : FiniteRandomizedRule 𝓧 𝓐) (θ : Θ) :
    finiteRisk p L δ θ ≤ finiteMaxRisk p L δ :=
  Finset.le_sup' (fun t ↦ finiteRisk p L δ t) (Finset.mem_univ θ)

/-- Real-valued minimum Bayes risk over `FiniteRandomizedRule 𝓧 𝓐`. -/
noncomputable def finiteMinBayesRisk [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ) : ℝ :=
  sInf ((fun δ ↦ finiteBayesRisk p L π δ) '' Set.univ)

/-- A finite randomized rule `δ` is Bayes for `π` if it attains `finiteMinBayesRisk`. -/
def IsFiniteBayesRule [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) : Prop :=
  finiteBayesRisk p L π δ = finiteMinBayesRisk p L π

/-- Unfolding lemma for `IsFiniteBayesRule`. -/
@[simp, grind =]
theorem isFiniteBayesRule_iff [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ) (δ : FiniteRandomizedRule 𝓧 𝓐) :
    IsFiniteBayesRule p L π δ ↔ finiteBayesRisk p L π δ = finiteMinBayesRisk p L π := Iff.rfl

/-- A finite randomized rule `δ` is admissible if no finite randomized rule `δ'` has
`finiteRisk p L δ' θ ≤ finiteRisk p L δ θ` for all `θ` and strictly smaller risk at some `θ₀`. -/
def IsFiniteAdmissible [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) : Prop :=
  ¬ ∃ δ' : FiniteRandomizedRule 𝓧 𝓐,
    (∀ θ, finiteRisk p L δ' θ ≤ finiteRisk p L δ θ) ∧
      ∃ θ₀, finiteRisk p L δ' θ₀ < finiteRisk p L δ θ₀

/-- Unfolding lemma for `IsFiniteAdmissible`. -/
@[grind =]
theorem isFiniteAdmissible_iff [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : FiniteRandomizedRule 𝓧 𝓐) :
    IsFiniteAdmissible p L δ ↔ ¬ ∃ δ' : FiniteRandomizedRule 𝓧 𝓐,
      (∀ θ, finiteRisk p L δ' θ ≤ finiteRisk p L δ θ) ∧
        ∃ θ₀, finiteRisk p L δ' θ₀ < finiteRisk p L δ θ₀ := Iff.rfl

/-- Bridge: convert a finite simplex prior `π : Convexity.StdSimplex ℝ Θ` to a probability
measure on `[MeasurableSpace Θ]`. -/
noncomputable def simplexToMeasure [Fintype Θ] [MeasurableSpace Θ]
    (π : FinitePrior Θ) : Measure Θ :=
  ∑ θ : Θ, ENNReal.ofReal (π.weights θ) • Measure.dirac θ

/-- Definitional unfolding of `simplexToMeasure`. -/
theorem simplexToMeasure_def [Fintype Θ] [MeasurableSpace Θ] (π : FinitePrior Θ) :
    simplexToMeasure π = ∑ θ : Θ, ENNReal.ofReal (π.weights θ) • Measure.dirac θ := by rfl

/-- Set evaluation of `simplexToMeasure`. -/
theorem simplexToMeasure_apply [Fintype Θ] [MeasurableSpace Θ] (π : FinitePrior Θ)
    (s : Set Θ) (hs : MeasurableSet s) :
    simplexToMeasure π s = ∑ θ : Θ, ENNReal.ofReal (π.weights θ) * s.indicator 1 θ := by
  classical
  simp [simplexToMeasure_def, Measure.dirac_apply' _ hs]

/-- Singleton evaluation of `simplexToMeasure`. -/
@[simp]
theorem simplexToMeasure_singleton [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (π : FinitePrior Θ) (θ : Θ) :
    simplexToMeasure π {θ} = ENNReal.ofReal (π.weights θ) := by
  classical
  rw [simplexToMeasure_apply π {θ} (measurableSet_singleton θ), Finset.sum_eq_single θ]
  · simp
  · intro θ' _ hθ'; simp [Set.indicator_of_notMem, hθ']
  · simp

/-- `simplexToMeasure π` is a probability measure. -/
instance isProbabilityMeasure_simplexToMeasure [Fintype Θ] [MeasurableSpace Θ]
    (π : FinitePrior Θ) : IsProbabilityMeasure (simplexToMeasure π) where
  measure_univ := by
    rw [simplexToMeasure_apply _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ π.weights_nonneg θ), π.total_of_fintype,
      ENNReal.ofReal_one]

/-- Bridge: convert a discrete stochastic kernel `δ : 𝓧 → Convexity.StdSimplex ℝ 𝓐` on a
countable/finite space with measurable singletons into a `ProbabilityTheory.Kernel 𝓧 𝓐`. -/
noncomputable def finiteRuleToKernel [Fintype 𝓐] [MeasurableSpace 𝓧] [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] [MeasurableSpace 𝓐]
    (δ : FiniteRandomizedRule 𝓧 𝓐) : Kernel 𝓧 𝓐 :=
  Kernel.ofFunOfCountable fun x ↦ simplexToMeasure (δ x)

/-- Evaluation of `finiteRuleToKernel` at `x : 𝓧`. -/
@[simp]
theorem finiteRuleToKernel_apply [Fintype 𝓐] [MeasurableSpace 𝓧] [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] [MeasurableSpace 𝓐]
    (δ : FiniteRandomizedRule 𝓧 𝓐) (x : 𝓧) :
    finiteRuleToKernel δ x = simplexToMeasure (δ x) := by rfl

/-- `finiteRuleToKernel δ` is always a Markov kernel. -/
instance isMarkovKernel_finiteRuleToKernel [Fintype 𝓐] [MeasurableSpace 𝓧] [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] [MeasurableSpace 𝓐]
    (δ : FiniteRandomizedRule 𝓧 𝓐) : IsMarkovKernel (finiteRuleToKernel δ) :=
  ⟨fun x ↦ isProbabilityMeasure_simplexToMeasure (δ x)⟩

/-- Convert a stochastic family `p : Θ → Convexity.StdSimplex ℝ 𝓧` and real loss
`L : Θ → 𝓐 → ℝ` into a `StatisticalDecisionProblem Θ 𝓧 𝓐`. -/
noncomputable def finiteDecisionProblem [Fintype 𝓧]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓐] [Countable Θ] [MeasurableSingletonClass Θ]
    (p : Θ → FinitePrior 𝓧) (L : Θ → 𝓐 → ℝ) : StatisticalDecisionProblem Θ 𝓧 𝓐 where
  model := finiteRuleToKernel p
  isMarkov := isMarkovKernel_finiteRuleToKernel p
  loss θ a := ENNReal.ofReal (L θ a)

private lemma lintegral_simplexToMeasure [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π : FinitePrior Θ) (f : Θ → ℝ) (hf : ∀ θ, 0 ≤ f θ) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂(simplexToMeasure π) =
      ENNReal.ofReal (∑ θ : Θ, π.weights θ * f θ) := by
  rw [lintegral_fintype]
  have hterm : ∀ θ : Θ, ENNReal.ofReal (f θ) * simplexToMeasure π {θ} =
      ENNReal.ofReal (π.weights θ * f θ) := fun θ ↦ by
    rw [simplexToMeasure_singleton, mul_comm, ← ENNReal.ofReal_mul (π.weights_nonneg θ)]
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ mul_nonneg (π.weights_nonneg θ) (hf θ))).symm

/-- Exact correspondence between `finiteRisk` and `frequentistRisk` of `finiteRuleToKernel` under
nonnegative real loss `L : Θ → 𝓐 → ℝ`. -/
theorem frequentistRisk_finiteRuleToKernel [Fintype 𝓧] [Fintype 𝓐]
    [MeasurableSpace Θ] [Countable Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [MeasurableSpace 𝓐] [MeasurableSingletonClass 𝓐]
    (p : Θ → FinitePrior 𝓧) (L : Θ → 𝓐 → ℝ) (hL : ∀ θ a, 0 ≤ L θ a)
    (δ : FiniteRandomizedRule 𝓧 𝓐) (θ : Θ) :
    frequentistRisk (finiteDecisionProblem p L) (finiteRuleToKernel δ) θ =
      ENNReal.ofReal (finiteRisk (fun θ x ↦ (p θ).weights x) L δ θ) := by
  rw [frequentistRisk_apply, Kernel.comp_apply]
  have hmeas : Measurable (fun a : 𝓐 ↦ (finiteDecisionProblem p L).loss θ a) := by
    have : DiscreteMeasurableSpace 𝓐 := inferInstance; exact Measurable.of_discrete
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hmeas.aemeasurable]
  simp only [finiteDecisionProblem, finiteRuleToKernel_apply]
  have hinner : ∀ x : 𝓧, (∫⁻ y, ENNReal.ofReal (L θ y) ∂simplexToMeasure (δ x)) =
      ENNReal.ofReal (∑ a : 𝓐, (δ x).weights a * L θ a) := fun x ↦
    lintegral_simplexToMeasure (δ x) (L θ) (hL θ)
  simp_rw [hinner]
  rw [lintegral_simplexToMeasure (p θ) _ fun x ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ((δ x).weights_nonneg a) (hL θ a)]
  rfl

/-- Exact correspondence between `finiteBayesRisk` and `bayesRisk` of `finiteRuleToKernel`. -/
theorem bayesRisk_finiteRuleToKernel [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [MeasurableSpace 𝓐] [MeasurableSingletonClass 𝓐]
    (p : Θ → FinitePrior 𝓧) (L : Θ → 𝓐 → ℝ) (hL : ∀ θ a, 0 ≤ L θ a)
    (π : FinitePrior Θ) (δ : FiniteRandomizedRule 𝓧 𝓐) :
    bayesRisk (finiteDecisionProblem p L) (simplexToMeasure π) (finiteRuleToKernel δ) =
      ENNReal.ofReal (finiteBayesRisk (fun θ x ↦ (p θ).weights x) L π δ) := by
  rw [bayesRisk_eq_lintegral_frequentistRisk]
  have hfr : ∀ θ, frequentistRisk (finiteDecisionProblem p L) (finiteRuleToKernel δ) θ =
      ENNReal.ofReal (finiteRisk (fun θ x ↦ (p θ).weights x) L δ θ) :=
    fun θ ↦ frequentistRisk_finiteRuleToKernel p L hL δ θ
  simp_rw [hfr]
  have hnn : ∀ θ, 0 ≤ finiteRisk (fun θ x ↦ (p θ).weights x) L δ θ := fun θ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ((p θ).weights_nonneg x)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg ((δ x).weights_nonneg a) (hL θ a))
  rw [lintegral_simplexToMeasure π (fun θ ↦ finiteRisk (fun θ x ↦ (p θ).weights x) L δ θ) hnn]
  rfl

/-- Reverse bridge: every Markov kernel `κ : Kernel 𝓧 𝓐` on finite spaces induces a
`FiniteRandomizedRule 𝓧 𝓐` whose `finiteRuleToKernel` agrees with `κ`. -/
noncomputable def kernelToFiniteRule [Fintype 𝓐] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐]
    [MeasurableSingletonClass 𝓐] (κ : Kernel 𝓧 𝓐) [IsMarkovKernel κ] :
    FiniteRandomizedRule 𝓧 𝓐 := fun x ↦
  { weights := Finsupp.equivFunOnFinite.symm fun a ↦ (κ x {a}).toReal
    nonneg := fun a ↦ by simp
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        zero_le_one).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg), ENNReal.ofReal_one]
      simp_rw [ENNReal.ofReal_toReal (measure_ne_top (κ x) _)]
      rw [MeasureTheory.sum_measure_singleton, Finset.coe_univ, measure_univ] }

/-- `finiteRuleToKernel (kernelToFiniteRule κ) = κ` for every Markov kernel `κ`. -/
theorem finiteRuleToKernel_kernelToFiniteRule [Finite 𝓧] [Fintype 𝓐]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [MeasurableSpace 𝓐] [MeasurableSingletonClass 𝓐]
    (κ : Kernel 𝓧 𝓐) [hκ : IsMarkovKernel κ] :
    finiteRuleToKernel (kernelToFiniteRule κ) = κ := by
  classical
  have _ : Fintype 𝓧 := Fintype.ofFinite 𝓧
  ext x s hs
  have : IsProbabilityMeasure (κ x) := hκ.isProbabilityMeasure x
  rw [finiteRuleToKernel_apply]
  have hs_sum : (κ x s : ℝ≥0∞) = ∑ a ∈ Finset.univ.filter (· ∈ s), κ x {a} := by
    rw [MeasureTheory.sum_measure_singleton (μ := κ x)]; congr 1; ext a; simp
  rw [simplexToMeasure_apply _ s hs, hs_sum]
  have hind : ∀ a : 𝓐,
      ENNReal.ofReal ((kernelToFiniteRule κ x).weights a) * s.indicator 1 a =
        if a ∈ s then κ x {a} else 0 := fun a ↦ by
    have hw : ENNReal.ofReal ((kernelToFiniteRule κ x).weights a) = κ x {a} := by
      simp [kernelToFiniteRule, ENNReal.ofReal_toReal (measure_ne_top (κ x) _)]
    rw [hw]; by_cases ha : a ∈ s <;> simp [ha]
  simp_rw [hind, ← Finset.sum_filter]

/-- Conversely, `kernelToFiniteRule (finiteRuleToKernel δ) = δ`. -/
theorem kernelToFiniteRule_finiteRuleToKernel [Finite 𝓧] [Fintype 𝓐]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [MeasurableSpace 𝓐] [MeasurableSingletonClass 𝓐]
    (δ : FiniteRandomizedRule 𝓧 𝓐) :
    kernelToFiniteRule (finiteRuleToKernel δ) = δ := by
  have _ : Fintype 𝓧 := Fintype.ofFinite 𝓧
  ext x a
  simp only [kernelToFiniteRule, Finsupp.coe_equivFunOnFinite_symm, finiteRuleToKernel_apply,
    simplexToMeasure_singleton]
  exact ENNReal.toReal_ofReal ((δ x).weights_nonneg a)

/-- Reverse bridge for probability priors: every probability measure `π : Measure Θ` is represented
by a simplex prior via `simplexToMeasure`. -/
noncomputable def measureToFinitePrior [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] : FinitePrior Θ where
  weights := Finsupp.equivFunOnFinite.symm fun θ ↦ (π {θ}).toReal
  nonneg := fun θ ↦ by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      zero_le_one).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg), ENNReal.ofReal_one]
    simp_rw [ENNReal.ofReal_toReal (measure_ne_top π _)]
    rw [MeasureTheory.sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- `simplexToMeasure (measureToFinitePrior π) = π` for every probability measure `π`. -/
theorem simplexToMeasure_measureToFinitePrior [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π : Measure Θ) [IsProbabilityMeasure π] :
    simplexToMeasure (measureToFinitePrior π) = π := by
  classical
  ext s hs
  have hs_sum : π s = ∑ θ ∈ Finset.univ.filter (· ∈ s), π {θ} := by
    rw [MeasureTheory.sum_measure_singleton (μ := π)]; congr 1; ext θ; simp
  rw [simplexToMeasure_apply _ s hs, hs_sum]
  have hind : ∀ θ : Θ,
      ENNReal.ofReal ((measureToFinitePrior π).weights θ) * s.indicator 1 θ =
        if θ ∈ s then π {θ} else 0 := fun θ ↦ by
    have hw : ENNReal.ofReal ((measureToFinitePrior π).weights θ) = π {θ} := by
      simp [measureToFinitePrior, ENNReal.ofReal_toReal (measure_ne_top π _)]
    rw [hw]; by_cases hθ : θ ∈ s <;> simp [hθ]
  simp_rw [hind, ← Finset.sum_filter]

end FiniteDefinitions

/-! #### Von Neumann Minimax Theorem via Sion's Minimax Theorem -/

section VonNeumannMinimax

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}

private def ambientSimplexSet (M : Type*) : Set (M → ℝ) :=
  Set.range (fun w : Convexity.StdSimplex ℝ M ↦ ⇑w.weights)

private lemma convex_ambientSimplexSet (M : Type*) : Convex ℝ (ambientSimplexSet M) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ a b ha hb hab
  refine ⟨⟨a • w₁.weights + b • w₂.weights, fun m ↦ ?_, ?_⟩, rfl⟩
  · exact add_nonneg (mul_nonneg ha (w₁.weights_nonneg m))
      (mul_nonneg hb (w₂.weights_nonneg m))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum,
      w₁.total, w₂.total, hab]

private lemma isCompact_ambientSimplexSet (M : Type*) [Finite M] :
    IsCompact (ambientSimplexSet M) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous

private lemma nonempty_ambientSimplexSet (M : Type*) [Nonempty M] :
    (ambientSimplexSet M).Nonempty :=
  Set.range_nonempty _

private noncomputable def ambientRuleSet (𝓧 : Type v) (𝓐 : Type w) : Set (𝓧 → 𝓐 → ℝ) :=
  Set.univ.pi (fun _ ↦ ambientSimplexSet 𝓐)

private lemma convex_ambientRuleSet (𝓧 : Type v) (𝓐 : Type w) :
    Convex ℝ (ambientRuleSet 𝓧 𝓐) :=
  convex_pi fun _ _ ↦ convex_ambientSimplexSet 𝓐

private lemma isCompact_ambientRuleSet (𝓧 : Type v) (𝓐 : Type w) [Finite 𝓐] :
    IsCompact (ambientRuleSet 𝓧 𝓐) :=
  isCompact_univ_pi fun _ ↦ isCompact_ambientSimplexSet 𝓐

private lemma nonempty_ambientRuleSet (𝓧 : Type v) (𝓐 : Type w) [Nonempty 𝓐] :
    (ambientRuleSet 𝓧 𝓐).Nonempty :=
  Set.univ_pi_nonempty_iff.mpr fun _ ↦ nonempty_ambientSimplexSet 𝓐

private noncomputable def ambientFiniteBayesRisk [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (d : 𝓧 → 𝓐 → ℝ) (q : Θ → ℝ) : ℝ :=
  ∑ θ : Θ, q θ * ∑ x : 𝓧, p θ x * ∑ a : 𝓐, d x a * L θ a

private lemma ambientFiniteBayesRisk_continuous_left [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (q : Θ → ℝ) :
    Continuous (fun d : 𝓧 → 𝓐 → ℝ ↦ ambientFiniteBayesRisk p L d q) := by
  unfold ambientFiniteBayesRisk
  fun_prop

private lemma ambientFiniteBayesRisk_continuous_right [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (d : 𝓧 → 𝓐 → ℝ) :
    Continuous (fun q : Θ → ℝ ↦ ambientFiniteBayesRisk p L d q) := by
  unfold ambientFiniteBayesRisk
  fun_prop

private lemma ambientFiniteBayesRisk_quasiconvex [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (q : Θ → ℝ) :
    QuasiconvexOn ℝ (ambientRuleSet 𝓧 𝓐)
      (fun d : 𝓧 → 𝓐 → ℝ ↦ ambientFiniteBayesRisk p L d q) := by
  let φ : (𝓧 → 𝓐 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun d ↦ ambientFiniteBayesRisk p L d q
      map_add' := fun d₁ d₂ ↦ by
        simp [ambientFiniteBayesRisk, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by
        simp only [ambientFiniteBayesRisk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun a _ ↦ ?_
        ring }
  exact (φ.convexOn (convex_ambientRuleSet 𝓧 𝓐)).quasiconvexOn

private lemma ambientFiniteBayesRisk_quasiconcave [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (d : 𝓧 → 𝓐 → ℝ) :
    QuasiconcaveOn ℝ (ambientSimplexSet Θ)
      (fun q : Θ → ℝ ↦ ambientFiniteBayesRisk p L d q) := by
  let ψ : (Θ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ambientFiniteBayesRisk p L d q
      map_add' := fun q₁ q₂ ↦ by
        simp [ambientFiniteBayesRisk, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        simp [ambientFiniteBayesRisk, Finset.mul_sum, mul_assoc] }
  exact (ψ.concaveOn (convex_ambientSimplexSet Θ)).quasiconcaveOn

private noncomputable def ruleOfAmbient (d : 𝓧 → 𝓐 → ℝ)
    (hd : d ∈ ambientRuleSet 𝓧 𝓐) : FiniteRandomizedRule 𝓧 𝓐 :=
  fun x ↦ (hd x (Set.mem_univ x)).choose

private lemma ruleOfAmbient_weights (d : 𝓧 → 𝓐 → ℝ) (hd : d ∈ ambientRuleSet 𝓧 𝓐)
    (x : 𝓧) :
    ⇑(ruleOfAmbient d hd x).weights = d x :=
  (hd x (Set.mem_univ x)).choose_spec

/-- **Finite-game saddle-point existence theorem**: for finite nonempty `Θ`, `𝓧`, `𝓐`, any
sampling weights `p : Θ → 𝓧 → ℝ` and real loss `L : Θ → 𝓐 → ℝ`, there exist a randomized
decision rule `δ* : 𝓧 → StdSimplex ℝ 𝓐` and a prior `π* : StdSimplex ℝ Θ` forming a saddle
point of `finiteBayesRisk p L`:
`∀ π, finiteBayesRisk p L π δ* ≤ finiteBayesRisk p L π* δ*` and
`∀ δ, finiteBayesRisk p L π* δ* ≤ finiteBayesRisk p L π* δ`. -/
theorem finiteGame_exists_saddlePoint [Fintype Θ] [Nonempty Θ] [Fintype 𝓧]
    [Fintype 𝓐] [Nonempty 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    ∃ (δStar : FiniteRandomizedRule 𝓧 𝓐) (πStar : FinitePrior Θ),
      (∀ π : FinitePrior Θ,
        finiteBayesRisk p L π δStar ≤ finiteBayesRisk p L πStar δStar) ∧
      (∀ δ : FiniteRandomizedRule 𝓧 𝓐,
        finiteBayesRisk p L πStar δStar ≤ finiteBayesRisk p L πStar δ) := by
  obtain ⟨dStar, hdStar, qStar, ⟨πStar, hqStar⟩, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn
      (nonempty_ambientRuleSet 𝓧 𝓐) (convex_ambientRuleSet 𝓧 𝓐) (isCompact_ambientRuleSet 𝓧 𝓐)
      (fun q _ ↦
        (ambientFiniteBayesRisk_continuous_left p L q).lowerSemicontinuous.lowerSemicontinuousOn _)
      (fun q _ ↦ ambientFiniteBayesRisk_quasiconvex p L q)
      (convex_ambientSimplexSet Θ) (nonempty_ambientSimplexSet Θ) (isCompact_ambientSimplexSet Θ)
      (fun d _ ↦
        (ambientFiniteBayesRisk_continuous_right p L d).upperSemicontinuous.upperSemicontinuousOn _)
      (fun d _ ↦ ambientFiniteBayesRisk_quasiconcave p L d)
  let δStar : FiniteRandomizedRule 𝓧 𝓐 := ruleOfAmbient dStar hdStar
  have hd_eq : ∀ x a, (δStar x).weights a = dStar x a := fun x a ↦
    congr_fun (ruleOfAmbient_weights dStar hdStar x) a
  refine ⟨δStar, πStar, fun π ↦ ?_, fun δ ↦ ?_⟩
  · have h := hsaddle dStar hdStar (fun θ ↦ π.weights θ) ⟨π, rfl⟩
    rw [finiteBayesRisk_apply, finiteBayesRisk_apply]
    simpa only [finiteRisk_apply, ambientFiniteBayesRisk, hd_eq, hqStar] using h
  · have h := hsaddle (fun x a ↦ (δ x).weights a) (fun x _ ↦ ⟨δ x, rfl⟩) qStar ⟨πStar, hqStar⟩
    rw [finiteBayesRisk_apply, finiteBayesRisk_apply]
    simpa only [finiteRisk_apply, ambientFiniteBayesRisk, hd_eq, hqStar] using h

private lemma finiteBayesRisk_single [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (θ : Θ) (δ : FiniteRandomizedRule 𝓧 𝓐) :
    finiteBayesRisk p L (Convexity.StdSimplex.single θ) δ = finiteRisk p L δ θ := by
  classical
  rw [finiteBayesRisk_def, Finset.sum_eq_single θ]
  · simp
  · intro θ' _ hθ'; simp [Convexity.StdSimplex.weights_single, hθ'.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ θ))

private lemma finiteBayesRisk_bddBelow [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ) :
    BddBelow ((fun δ : FiniteRandomizedRule 𝓧 𝓐 ↦ finiteBayesRisk p L π δ) '' Set.univ) := by
  let B : ℝ := ∑ θ : Θ, ∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|
  refine ⟨-B, ?_⟩
  rintro _ ⟨δ, -, rfl⟩
  have hterm : ∀ θ x a, -(|p θ x * L θ a|) ≤ (δ x).weights a * (p θ x * L θ a) := fun θ x a ↦ by
    have h0 : 0 ≤ (1 - (δ x).weights a) * |p θ x * L θ a| :=
      mul_nonneg (sub_nonneg.mpr ((δ x).weights_apply_le_one a)) (abs_nonneg _)
    calc -(|p θ x * L θ a|) ≤ (δ x).weights a * (-|p θ x * L θ a|) := by linarith
      _ ≤ (δ x).weights a * (p θ x * L θ a) :=
          mul_le_mul_of_nonneg_left (neg_abs_le _) ((δ x).weights_nonneg a)
  have hrisk : ∀ θ, -(∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|) ≤ finiteRisk p L δ θ := fun θ ↦ by
    rw [finiteRisk_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun a _ ↦ by
      simpa only [mul_assoc, mul_left_comm (p θ x) ((δ x).weights a) (L θ a)] using hterm θ x a
  calc -B = ∑ θ : Θ, -(∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|) := by simp [B, Finset.sum_neg_distrib]
    _ ≤ ∑ θ : Θ, π.weights θ * (-(∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|)) :=
        Finset.sum_le_sum fun θ _ ↦ by
          have hS : 0 ≤ ∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a| :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have : 0 ≤ (1 - π.weights θ) * (∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|) :=
            mul_nonneg (sub_nonneg.mpr (π.weights_apply_le_one θ)) hS
          linarith
    _ ≤ ∑ θ : Θ, π.weights θ * finiteRisk p L δ θ :=
        Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hrisk θ) (π.weights_nonneg θ)

private lemma finiteBayesRisk_le_finiteMaxRisk [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : FinitePrior Θ) (δ : FiniteRandomizedRule 𝓧 𝓐) :
    finiteBayesRisk p L π δ ≤ finiteMaxRisk p L δ :=
  calc finiteBayesRisk p L π δ
      = ∑ θ : Θ, π.weights θ * finiteRisk p L δ θ := by rfl
    _ ≤ ∑ θ : Θ, π.weights θ * finiteMaxRisk p L δ := Finset.sum_le_sum fun θ _ ↦
        mul_le_mul_of_nonneg_left (finiteRisk_le_finiteMaxRisk p L δ θ) (π.weights_nonneg θ)
    _ = finiteMaxRisk p L δ := by rw [← Finset.sum_mul, π.total_of_fintype, one_mul]

private lemma finiteMaxRisk_eq_sup_bayesRisk [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (δ : FiniteRandomizedRule 𝓧 𝓐) :
    finiteMaxRisk p L δ = sSup ((fun π : FinitePrior Θ ↦ finiteBayesRisk p L π δ) '' Set.univ) :=
  le_antisymm
    (Finset.sup'_le _ _ fun θ _ ↦
      le_csSup ⟨finiteMaxRisk p L δ, by
          rintro _ ⟨π, -, rfl⟩; exact finiteBayesRisk_le_finiteMaxRisk p L π δ⟩
        ⟨Convexity.StdSimplex.single θ, Set.mem_univ _, finiteBayesRisk_single p L θ δ⟩)
    (csSup_le (Set.Nonempty.image _ Set.univ_nonempty)
      (by rintro _ ⟨π, -, rfl⟩; exact finiteBayesRisk_le_finiteMaxRisk p L π δ))

/-- **Von Neumann minimax theorem for finite decision problems**: for finite nonempty `Θ`, `𝓧`, `𝓐`,
the minimax risk equals the maximin Bayes risk, and both outer extrema are attained:
`sInf ((finiteMaxRisk p L) '' Set.univ) = sSup ((finiteMinBayesRisk p L) '' Set.univ)`. -/
theorem finiteGame_vonNeumann_minimax [Fintype Θ] [Nonempty Θ] [Fintype 𝓧]
    [Fintype 𝓐] [Nonempty 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    sInf ((fun δ : FiniteRandomizedRule 𝓧 𝓐 ↦ finiteMaxRisk p L δ) '' Set.univ) =
      sSup ((fun π : FinitePrior Θ ↦ finiteMinBayesRisk p L π) '' Set.univ) ∧
    ∃ (δStar : FiniteRandomizedRule 𝓧 𝓐) (πStar : FinitePrior Θ),
      finiteMaxRisk p L δStar =
        sInf ((fun δ : FiniteRandomizedRule 𝓧 𝓐 ↦ finiteMaxRisk p L δ) '' Set.univ) ∧
      finiteMinBayesRisk p L πStar =
        sSup ((fun π : FinitePrior Θ ↦ finiteMinBayesRisk p L π) '' Set.univ) ∧
      finiteMaxRisk p L δStar = finiteBayesRisk p L πStar δStar ∧
      finiteMinBayesRisk p L πStar = finiteBayesRisk p L πStar δStar := by
  obtain ⟨δStar, πStar, hπ, hδ⟩ := finiteGame_exists_saddlePoint p L
  have hmaxStar : finiteMaxRisk p L δStar = finiteBayesRisk p L πStar δStar :=
    le_antisymm (by
      rw [finiteMaxRisk_eq_sup_bayesRisk]
      exact csSup_le (Set.Nonempty.image _ Set.univ_nonempty) (by rintro _ ⟨π, -, rfl⟩; exact hπ π))
      (finiteBayesRisk_le_finiteMaxRisk p L πStar δStar)
  have hminStar : finiteMinBayesRisk p L πStar = finiteBayesRisk p L πStar δStar :=
    le_antisymm (csInf_le (finiteBayesRisk_bddBelow p L πStar) ⟨δStar, Set.mem_univ _, rfl⟩)
      (le_csInf (Set.Nonempty.image _ Set.univ_nonempty) (by rintro _ ⟨δ, -, rfl⟩; exact hδ δ))
  have h_weak : ∀ (π : FinitePrior Θ) (δ : FiniteRandomizedRule 𝓧 𝓐),
      finiteMinBayesRisk p L π ≤ finiteMaxRisk p L δ := fun π δ ↦
    (csInf_le (finiteBayesRisk_bddBelow p L π) ⟨δ, Set.mem_univ _, rfl⟩).trans
      (finiteBayesRisk_le_finiteMaxRisk p L π δ)
  have hδStar_inf : finiteMaxRisk p L δStar =
      sInf ((fun δ : FiniteRandomizedRule 𝓧 𝓐 ↦ finiteMaxRisk p L δ) '' Set.univ) :=
    le_antisymm (le_csInf (Set.Nonempty.image _ Set.univ_nonempty) (by
        rintro _ ⟨δ, -, rfl⟩
        exact hmaxStar.le.trans ((hδ δ).trans (finiteBayesRisk_le_finiteMaxRisk p L πStar δ))))
      (csInf_le ⟨finiteMinBayesRisk p L πStar, by rintro _ ⟨δ, -, rfl⟩; exact h_weak πStar δ⟩
        ⟨δStar, Set.mem_univ _, rfl⟩)
  have hπStar_sup : finiteMinBayesRisk p L πStar =
      sSup ((fun π : FinitePrior Θ ↦ finiteMinBayesRisk p L π) '' Set.univ) :=
    le_antisymm (le_csSup ⟨finiteMaxRisk p L δStar, by rintro _ ⟨π, -, rfl⟩; exact h_weak π δStar⟩
        ⟨πStar, Set.mem_univ _, rfl⟩)
      (csSup_le (Set.Nonempty.image _ Set.univ_nonempty) (by
        rintro _ ⟨π, -, rfl⟩; exact (h_weak π δStar).trans (hmaxStar.trans hminStar.symm).le))
  exact ⟨by rw [← hδStar_inf, ← hπStar_sup, hmaxStar, hminStar],
    δStar, πStar, hδStar_inf, hπStar_sup, hmaxStar, hminStar⟩

end VonNeumannMinimax

/-! #### Wald's Complete-Class Theorem via Hahn--Banach Separation -/

section CompleteClass

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}

/-- The risk set $\{ R(\cdot, \delta) : \delta \text{ randomized rule} \} \subseteq
(\Theta \to \mathbb{R})$ of a finite statistical decision problem. -/
noncomputable def finiteRiskSet [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    Set (Θ → ℝ) :=
  Set.range (fun δ : FiniteRandomizedRule 𝓧 𝓐 ↦ finiteRisk p L δ)

private lemma finiteRiskSet_convex [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    Convex ℝ (finiteRiskSet p L) := by
  rintro _ ⟨δ₁, rfl⟩ _ ⟨δ₂, rfl⟩ a b ha hb hab
  let δ : FiniteRandomizedRule 𝓧 𝓐 := fun x ↦
    Convexity.convexCombPair a b ha hb hab (δ₁ x) (δ₂ x)
  refine ⟨δ, ?_⟩
  ext θ
  have hw : ∀ x a', (δ x).weights a' = a * (δ₁ x).weights a' + b * (δ₂ x).weights a' :=
    fun x a' ↦ by
    simp [δ, Convexity.StdSimplex.weights_convexCombPair]
  simp only [finiteRisk_apply, hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_add]
  have hL : ∀ (c : ℝ) (κ : FiniteRandomizedRule 𝓧 𝓐),
      (∑ x : 𝓧, p θ x * ∑ i : 𝓐, c * (κ x).weights i * L θ i) =
        c * ∑ x : 𝓧, p θ x * ∑ i : 𝓐, (κ x).weights i * L θ i := fun c κ ↦ by
    simp only [mul_assoc, ← Finset.mul_sum]
    simp_rw [mul_left_comm (p θ _) c, ← Finset.mul_sum]
  rw [hL a δ₁, hL b δ₂]

private lemma finiteRiskSet_isCompact [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    IsCompact (finiteRiskSet p L) := by
  let R : (𝓧 → 𝓐 → ℝ) → (Θ → ℝ) := fun d θ ↦ ∑ x : 𝓧, p θ x * ∑ a : 𝓐, d x a * L θ a
  have hR_cont : Continuous R := by
    rw [continuous_pi_iff]
    intro θ
    dsimp [R]
    fun_prop
  have hR_im : finiteRiskSet p L = R '' ambientRuleSet 𝓧 𝓐 := by
    ext r
    constructor
    · rintro ⟨δ, rfl⟩
      exact ⟨fun x a ↦ (δ x).weights a, fun x _ ↦ ⟨δ x, rfl⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨ruleOfAmbient d hd, ?_⟩
      ext θ
      simp [R, finiteRisk_apply, ruleOfAmbient_weights]
  rw [hR_im]
  exact (isCompact_ambientRuleSet 𝓧 𝓐).image hR_cont

private lemma finiteRiskSet_nonempty [Fintype 𝓧] [Fintype 𝓐] [Nonempty 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    (finiteRiskSet p L).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty 𝓐›
  exact ⟨finiteRisk p L (fun _ ↦ Convexity.StdSimplex.single a₀), ⟨_, rfl⟩⟩

/-- **Wald's complete-class theorem (admissible rules are Bayes)**: in a finite nonempty decision
problem, every admissible randomized decision rule `δ₀` is a Bayes rule with respect to some
probability prior `π : Convexity.StdSimplex ℝ Θ`. -/
theorem finiteGame_admissible_isBayes [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    {δ₀ : FiniteRandomizedRule 𝓧 𝓐} (hadm : IsFiniteAdmissible p L δ₀) :
    ∃ π : FinitePrior Θ, IsFiniteBayesRule p L π δ₀ := by
  let r₀ : Θ → ℝ := finiteRisk p L δ₀; let K : Set (Θ → ℝ) := finiteRiskSet p L
  let Q : Set (Θ → ℝ) := {r : Θ → ℝ | ∀ θ, r θ ≤ r₀ θ}
  have hKQ : K ∩ Q = {r₀} := by
    refine subset_antisymm ?_ (Set.singleton_subset_iff.mpr ⟨⟨δ₀, rfl⟩, fun _ ↦ le_rfl⟩)
    rintro r ⟨⟨δ, rfl⟩, hrQ⟩
    rw [Set.mem_singleton_iff]; by_contra hne
    have ⟨θ₀, hneθ₀⟩ : ∃ θ₀, finiteRisk p L δ θ₀ ≠ r₀ θ₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact hadm ⟨δ, hrQ, θ₀, lt_of_le_of_ne (hrQ θ₀) hneθ₀⟩
  let S : Set (Θ → ℝ) := {r : Θ → ℝ | ∀ θ, r θ < r₀ θ}
  have hS_conv : Convex ℝ S := fun r₁ hr₁ r₂ hr₂ a b ha hb hab θ ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; simp [hab, hr₂ θ]
    · have hrhs : a * r₀ θ + b * r₀ θ = r₀ θ := by rw [← add_mul, hab, one_mul]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrhs] using
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hr₁ θ) ha_pos)
          (mul_le_mul_of_nonneg_left (hr₂ θ).le hb)
  have hS_open : IsOpen S := by
    rw [show S = Set.univ.pi (fun θ ↦ Set.Iio (r₀ θ)) by ext r; simp [S]]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio
  have hSK_disj : Disjoint S K := Set.disjoint_left.mpr fun r hrS hrK ↦ by
    have hreq : r = r₀ := by
      have : r ∈ K ∩ Q := ⟨hrK, fun θ ↦ (hrS θ).le⟩; rwa [hKQ, Set.mem_singleton_iff] at this
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›; exact lt_irrefl _ (hreq ▸ hrS θ₀)
  obtain ⟨f, u, hfS, hfK⟩ :=
    geometric_hahn_banach_open hS_conv hS_open (finiteRiskSet_convex p L) hSK_disj
  have hfr₀_ge : u ≤ f r₀ := hfK r₀ ⟨δ₀, rfl⟩
  classical
  let w : Θ → ℝ := fun θ ↦ f (Pi.single θ 1)
  have hf_repr : ∀ v : Θ → ℝ, f v = ∑ θ : Θ, v θ * w θ := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, w]
  have hw_nonneg : ∀ θ : Θ, 0 ≤ w θ := fun θ ↦ by
    by_contra! hneg
    have hlt_t : ∀ t : ℝ, 0 < t → f r₀ - f (fun _ ↦ 1) - t * w θ < u := fun t ht ↦ by
      have h1 := hfS ((fun θ' ↦ r₀ θ' - 1) - t • Pi.single θ (1 : ℝ)) fun θ' ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]; split_ifs <;> linarith
      have h2 : (fun θ' ↦ r₀ θ' - 1) - t • Pi.single θ (1 : ℝ) =
          r₀ - (fun _ ↦ (1 : ℝ)) - t • Pi.single θ 1 := rfl
      rwa [h2, map_sub, map_sub, map_smul, smul_eq_mul] at h1
    let C : ℝ := |f (fun _ ↦ 1)| + 1; let t : ℝ := C / (-w θ)
    have hbad : f r₀ - f (fun _ ↦ 1) - t * w θ < f r₀ :=
      (hlt_t t (div_pos (by positivity) (neg_pos.mpr hneg))).trans_le hfr₀_ge
    have hmul : t * w θ = -C := by dsimp [t]; field_simp [hneg.ne]
    rw [hmul] at hbad; linarith [le_abs_self (f (fun _ ↦ 1))]
  have hsum_pos : 0 < ∑ θ : Θ, w θ := by
    have hlt1 : f (r₀ - fun _ ↦ (1 : ℝ)) < u := hfS _ fun θ ↦ by simp
    rw [map_sub] at hlt1
    have hf1_eq : f (fun _ ↦ 1) = ∑ θ : Θ, w θ := by simpa using hf_repr (fun _ ↦ 1)
    linarith
  let π : FinitePrior Θ :=
    { weights := Finsupp.equivFunOnFinite.symm fun θ ↦ w θ / ∑ θ', w θ'
      nonneg := fun θ ↦ by simpa using div_nonneg (hw_nonneg θ) hsum_pos.le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [← Finset.sum_div, div_self hsum_pos.ne'] }
  refine ⟨π, ?_⟩
  have hne : (Set.univ : Set (FiniteRandomizedRule 𝓧 𝓐)).Nonempty := ⟨δ₀, Set.mem_univ _⟩
  refine le_antisymm ?_ (csInf_le (finiteBayesRisk_bddBelow p L π) ⟨δ₀, Set.mem_univ _, rfl⟩)
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨δ, -, rfl⟩
  have h_ge : f r₀ ≤ f (finiteRisk p L δ) := by
    have hfu : f r₀ ≤ u := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ' : ℝ := ε / (2 * ∑ θ : Θ, w θ)
      have hδ'_pos : 0 < δ' := by positivity
      have hlt_eps : f (fun θ ↦ r₀ θ - δ') < u := hfS _ fun θ ↦ by linarith
      have heq_f : f (fun θ ↦ r₀ θ - δ') = f r₀ - δ' * ∑ θ, w θ := by
        rw [hf_repr, hf_repr]; simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hval : δ' * ∑ θ, w θ = ε / 2 := by dsimp [δ']; field_simp [hsum_pos.ne']
      rw [heq_f, hval] at hlt_eps
      linarith
    exact hfu.trans (hfK _ ⟨δ, rfl⟩)
  rw [hf_repr r₀, hf_repr (finiteRisk p L δ)] at h_ge
  have hdiv := div_le_div_of_nonneg_right h_ge hsum_pos.le
  have hrew : ∀ (v : Θ → ℝ),
      (∑ θ : Θ, v θ * w θ) / (∑ θ', w θ') = ∑ θ : Θ, (w θ / ∑ θ', w θ') * v θ := fun v ↦ by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun θ _ ↦ ?_; ring
  rw [hrew r₀, hrew (finiteRisk p L δ)] at hdiv
  simpa [finiteBayesRisk_def, π, r₀] using hdiv

/-- **Wald complete-class theorem (set equality)**: the class of finite Bayes rules (across all
simplex priors `π : Convexity.StdSimplex ℝ Θ`) contains every admissible finite randomized decision
rule. -/
theorem finiteGame_bayesRules_completeClass [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    {δ : FiniteRandomizedRule 𝓧 𝓐 | IsFiniteAdmissible p L δ} ⊆
      {δ : FiniteRandomizedRule 𝓧 𝓐 | ∃ π : FinitePrior Θ, IsFiniteBayesRule p L π δ} :=
  fun _ h ↦ finiteGame_admissible_isBayes p L h

end CompleteClass

end FiniteGames

/-! ### Non-Vacuity Witnesses: 2-State, 2-Observation, 2-Action Binary Testing Problem -/

section BinaryTestingWitnesses

/-- Data-generating sampling distribution on `Bool → Bool` for the binary testing problem:
under state `false`, observation `false` has probability `3 / 4` and `true` has `1 / 4`;
under state `true`, observation `false` has probability `1 / 4` and `true` has `3 / 4`. -/
noncomputable def binaryTestingModel : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun θ ↦
    if θ = false then
      (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
    else
      (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true

private lemma ennreal_three_quarter_add_quarter : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- `binaryTestingModel` is a Markov kernel. -/
instance instIsMarkovKernelBinaryTestingModel : IsMarkovKernel binaryTestingModel where
  isProbabilityMeasure θ := ⟨by
    change (if θ = false then
        (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
      else
        (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true) Set.univ = 1
    cases θ <;> simp only [ite_true, Bool.true_eq_false, ite_false, add_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one]
    · exact ennreal_three_quarter_add_quarter
    · rw [add_comm]; exact ennreal_three_quarter_add_quarter⟩

/-- 2-state, 2-observation, 2-action binary testing decision problem with 0-1 loss
`ℓ(θ, a) = if θ = a then 0 else 1`. -/
noncomputable def binaryTestingProblem : StatisticalDecisionProblem Bool Bool Bool where
  model := binaryTestingModel
  isMarkov := instIsMarkovKernelBinaryTestingModel
  loss θ a := if θ = a then 0 else 1

/-- Uniform prior `(1/2) δ_false + (1/2) δ_true` on `Bool`. -/
noncomputable def binaryTestingUniformPrior : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance instIsProbabilityMeasureBinaryTestingUniformPrior :
    IsProbabilityMeasure binaryTestingUniformPrior :=
  ⟨by
    simp only [binaryTestingUniformPrior, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private lemma frequentistRisk_binaryTesting_eval (δ : Kernel Bool Bool) (θ : Bool) :
    frequentistRisk binaryTestingProblem δ θ =
      (if θ = false then (3 / 4 : ℝ≥0∞) * δ false {true} + (1 / 4 : ℝ≥0∞) * δ true {true}
      else (1 / 4 : ℝ≥0∞) * δ false {false} + (3 / 4 : ℝ≥0∞) * δ true {false}) := by
  rw [frequentistRisk_apply, Kernel.comp_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) Measurable.of_discrete.aemeasurable]
  cases θ
  · change ∫⁻ x, (∫⁻ y, binaryTestingProblem.loss false y ∂δ x) ∂((3 / 4 : ℝ≥0∞) •
        Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp [binaryTestingProblem, smul_eq_mul, lintegral_fintype]
  · change ∫⁻ x, (∫⁻ y, binaryTestingProblem.loss true y ∂δ x) ∂((1 / 4 : ℝ≥0∞) •
        Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp [binaryTestingProblem, smul_eq_mul, lintegral_fintype]

private lemma frequentistRisk_binaryTesting_id (θ : Bool) :
    frequentistRisk binaryTestingProblem (Kernel.id : Kernel Bool Bool) θ = 1 / 4 := by
  rw [frequentistRisk_binaryTesting_eval]; cases θ <;> simp [Kernel.id_apply]

private lemma ennreal_two_mul_four_inv : (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private lemma ennreal_eight_inv_mul_two : (8 : ℝ≥0∞)⁻¹ * 2 = (4 : ℝ≥0∞)⁻¹ := by
  rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma bayesRisk_binaryTesting_eval (δ : Kernel Bool Bool) :
    bayesRisk binaryTestingProblem binaryTestingUniformPrior δ = (1 / 8 : ℝ≥0∞) *
      (3 * δ false {true} + δ true {true} + δ false {false} + 3 * δ true {false}) := by
  rw [bayesRisk_eq_lintegral_frequentistRisk, binaryTestingUniformPrior, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    frequentistRisk_binaryTesting_eval, frequentistRisk_binaryTesting_eval]
  simp only [ite_true, Bool.true_eq_false, ite_false, smul_eq_mul, one_div]
  have h234 : (2 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞) / 4) = 3 * (8 : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (2⁻¹ : ℝ≥0∞) 3, mul_assoc, ennreal_two_mul_four_inv]
  simp only [mul_add, ← mul_assoc, ennreal_two_mul_four_inv, h234]; ring

private lemma bool_prob_sum_one (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ {false} + μ {true} = 1 := by
  calc μ {false} + μ {true}
      = μ ({false} ∪ {true}) := (measure_union (by simp) (measurableSet_singleton _)).symm
    _ = μ Set.univ := by congr 1; ext x; cases x <;> simp
    _ = 1 := measure_univ

private lemma bayesRisk_binaryTesting_ge (δ : Kernel Bool Bool) [hδ : IsMarkovKernel δ] :
    (1 / 4 : ℝ≥0∞) ≤ bayesRisk binaryTestingProblem binaryTestingUniformPrior δ := by
  rw [bayesRisk_binaryTesting_eval]
  have hf := bool_prob_sum_one (δ false); have ht := bool_prob_sum_one (δ true)
  have h1 : δ false {true} ≤ 3 * δ false {true} :=
    le_trans (one_mul _).ge (mul_le_mul_left (by norm_num) _)
  have h2 : δ true {false} ≤ 3 * δ true {false} :=
    le_trans (one_mul _).ge (mul_le_mul_left (by norm_num) _)
  have hbound : (2 : ℝ≥0∞) ≤
      3 * δ false {true} + δ true {true} + δ false {false} + 3 * δ true {false} := by
    calc (2 : ℝ≥0∞) = (δ false {false} + δ false {true}) + (δ true {false} + δ true {true}) := by
          rw [hf, ht, one_add_one_eq_two]
      _ ≤ (δ false {false} + 3 * δ false {true}) + (3 * δ true {false} + δ true {true}) :=
          add_le_add (add_le_add le_rfl h1) (add_le_add h2 le_rfl)
      _ = 3 * δ false {true} + δ true {true} + δ false {false} + 3 * δ true {false} := by ring
  simpa only [one_div, ennreal_eight_inv_mul_two] using mul_le_mul_right hbound (8 : ℝ≥0∞)⁻¹

private lemma bayesRisk_binaryTesting_id :
    bayesRisk binaryTestingProblem binaryTestingUniformPrior (Kernel.id : Kernel Bool Bool) =
      1 / 4 := by
  rw [bayesRisk_binaryTesting_eval]
  simp only [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.mem_singleton_iff, Bool.false_eq_true, Bool.true_eq_false, Set.indicator_of_mem,
    Set.indicator_of_notMem, not_false_eq_true, mul_zero, add_zero, zero_add]
  have h11 : (1 : Bool → ℝ≥0∞) true + (1 : Bool → ℝ≥0∞) false = 2 := by
    simp only [Pi.one_apply, one_add_one_eq_two]
  rw [one_div, one_div, h11, ennreal_eight_inv_mul_two]

/-- Explicit unique Bayes, admissible, equalizer, and minimax witness: the maximum-likelihood
rule `δ_ML = Kernel.id` is the unique Bayes rule under the uniform prior, is admissible, and is an
equalizer minimax rule with constant risk `1 / 4`. -/
private theorem binaryTesting_uniqueBayes_witness :
    IsBayesRule binaryTestingProblem binaryTestingUniformPrior Kernel.id ∧
      (∀ δ' : Kernel Bool Bool,
        IsBayesRule binaryTestingProblem binaryTestingUniformPrior δ' →
          ∀ θ, frequentistRisk binaryTestingProblem δ' θ =
            frequentistRisk binaryTestingProblem Kernel.id θ) ∧
      IsAdmissible binaryTestingProblem Kernel.id := by
  have hmin : minBayesRisk binaryTestingProblem binaryTestingUniformPrior = 1 / 4 :=
    le_antisymm ((minBayesRisk_le_bayesRisk _ _ _).trans_eq bayesRisk_binaryTesting_id)
      (le_iInf₂ fun δ _ ↦ bayesRisk_binaryTesting_ge δ)
  have hid : IsBayesRule binaryTestingProblem binaryTestingUniformPrior Kernel.id :=
    ⟨inferInstance, bayesRisk_binaryTesting_id.trans hmin.symm⟩
  have hunique : ∀ δ' : Kernel Bool Bool,
      IsBayesRule binaryTestingProblem binaryTestingUniformPrior δ' →
        ∀ θ, frequentistRisk binaryTestingProblem δ' θ =
          frequentistRisk binaryTestingProblem Kernel.id θ := by
    intro δ' hδ' θ
    have : IsMarkovKernel δ' := hδ'.1
    have hbayes' := hδ'.2.trans hmin; rw [bayesRisk_binaryTesting_eval] at hbayes'
    have hf := bool_prob_sum_one (δ' false); have ht := bool_prob_sum_one (δ' true)
    have hmul := congrArg (fun x : ℝ≥0∞ ↦ (8 : ℝ≥0∞) * x) hbayes'
    have h88 : (8 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 := by
      rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have h84 : (8 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 2 := by
      rw [one_div, show (8 : ℝ≥0∞) = 2 * 4 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    rw [← mul_assoc, h88, one_mul, h84] at hmul
    have hrew : 3 * δ' false {true} + δ' true {true} + δ' false {false} + 3 * δ' true {false} =
        (δ' false {false} + δ' false {true}) + (δ' true {false} + δ' true {true}) +
          (2 * δ' false {true} + 2 * δ' true {false}) := by ring
    rw [hrew, hf, ht, one_add_one_eq_two] at hmul
    have hsum_zero : 2 * δ' false {true} + 2 * δ' true {false} = 0 :=
      (ENNReal.add_right_inj (a := (2 : ℝ≥0∞)) (by norm_num)).mp (by simpa [add_zero] using hmul)
    have hft0 : δ' false {true} = 0 :=
      (mul_eq_zero.mp (le_antisymm (le_self_add.trans_eq hsum_zero) bot_le)).resolve_left
        (by norm_num)
    have htf0 : δ' true {false} = 0 :=
      (mul_eq_zero.mp (le_antisymm (le_add_self.trans_eq hsum_zero) bot_le)).resolve_left
        (by norm_num)
    have hff1 : δ' false {false} = 1 := by simpa [hft0] using hf
    have htt1 : δ' true {true} = 1 := by simpa [htf0] using ht
    rw [frequentistRisk_binaryTesting_eval, frequentistRisk_binaryTesting_id]
    cases θ <;> simp [hft0, htf0, hff1, htt1]
  exact ⟨hid, hunique, uniqueBayes_isAdmissible binaryTestingProblem _ Kernel.id hid hunique⟩

/-- Equalizer minimax witness on `binaryTestingProblem`: `Kernel.id` is an equalizer rule with
constant risk `1 / 4`, is minimax, and `binaryTestingUniformPrior` is least favorable with
`minBayesRisk = minimaxRisk = 1 / 4`. -/
private theorem binaryTesting_equalizer_minimax_witness :
    IsEqualizerRule binaryTestingProblem Kernel.id ∧ IsMinimax binaryTestingProblem Kernel.id ∧
      IsLeastFavorablePrior binaryTestingProblem binaryTestingUniformPrior ∧
      minimaxRisk binaryTestingProblem = 1 / 4 := by
  have heq : IsEqualizerRule binaryTestingProblem Kernel.id :=
    ⟨1 / 4, frequentistRisk_binaryTesting_id⟩
  have hres := equalizerBayes_isMinimax binaryTestingProblem _ Kernel.id
    binaryTesting_uniqueBayes_witness.1 heq
  have hmax : maxRisk binaryTestingProblem Kernel.id = 1 / 4 := by
    rw [maxRisk_def]; simp_rw [frequentistRisk_binaryTesting_id]; exact iSup_const
  exact ⟨heq, hres.1, hres.2.1, hres.1.2.symm.trans hmax⟩

/-- Strictly dominated inadmissible rule witness on `binaryTestingProblem`: the randomized
flipping rule `(1/2) δ_false + (1/2) δ_true` is strictly dominated by `Kernel.id` (risk `1/2`
everywhere vs `1/4` everywhere) and hence is inadmissible. -/
private theorem binaryTesting_dominated_inadmissible_witness :
    let δFlip : Kernel Bool Bool := Kernel.const Bool binaryTestingUniformPrior
    IsMarkovKernel δFlip ∧ StrictlyDominates binaryTestingProblem Kernel.id δFlip ∧
      ¬ IsAdmissible binaryTestingProblem δFlip := by
  dsimp only; let δFlip : Kernel Bool Bool := Kernel.const Bool binaryTestingUniformPrior
  have hflip_eval : ∀ θ, frequentistRisk binaryTestingProblem δFlip θ = 1 / 2 := fun θ ↦ by
    rw [frequentistRisk_binaryTesting_eval]
    have hconst : ∀ a b : Bool, δFlip a {b} = 1 / 2 := fun a b ↦ by
      cases b <;> simp [δFlip, Kernel.const_apply, binaryTestingUniformPrior]
    cases θ
    · simp only [↓reduceIte, hconst]; rw [← add_mul, ennreal_three_quarter_add_quarter, one_mul]
    · simp only [Bool.true_eq_false, ↓reduceIte, hconst]
      rw [← add_mul, add_comm, ennreal_three_quarter_add_quarter, one_mul]
  have hdom : StrictlyDominates binaryTestingProblem Kernel.id δFlip :=
    ⟨fun θ ↦ by rw [frequentistRisk_binaryTesting_id, hflip_eval]; norm_num,
      false, by rw [frequentistRisk_binaryTesting_id, hflip_eval]; norm_num⟩
  exact ⟨inferInstance, hdom, fun hadm ↦ hadm.2 ⟨Kernel.id, inferInstance, hdom⟩⟩

/-- Unconditional non-degenerate witness for `IsFiniteAdmissible` and `IsFiniteBayesRule`:
on the 2-state binary testing game `p(θ, x) = 3/4` if `θ = x` else `1/4` with 0-1 real loss,
the identity simplex rule is finite-admissible (constant risk `1/4`) and finite-Bayes. -/
private theorem binaryTesting_finiteAdmissible_witness :
    let p : Bool → Bool → ℝ := fun θ x ↦ if θ = x then 3 / 4 else 1 / 4
    let L : Bool → Bool → ℝ := fun θ a ↦ if θ = a then 0 else 1
    let δId : FiniteRandomizedRule Bool Bool := kernelToFiniteRule (Kernel.id : Kernel Bool Bool)
    IsFiniteAdmissible p L δId ∧ ∃ π : FinitePrior Bool, IsFiniteBayesRule p L π δId := by
  dsimp only
  let p : Bool → Bool → ℝ := fun θ x ↦ if θ = x then 3 / 4 else 1 / 4
  let L : Bool → Bool → ℝ := fun θ a ↦ if θ = a then 0 else 1
  let δId : FiniteRandomizedRule Bool Bool := kernelToFiniteRule (Kernel.id : Kernel Bool Bool)
  have hId_eval : ∀ θ, finiteRisk p L δId θ = 1 / 4 := fun θ ↦ by
    cases θ <;> simp [p, L, δId, kernelToFiniteRule, Kernel.id_apply]
  have hadm : IsFiniteAdmissible p L δId := by
    rintro ⟨δ', hle, θ₀, hlt⟩
    have hf : (δ' false).weights false + (δ' false).weights true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using (δ' false).total_of_fintype
    have ht : (δ' true).weights false + (δ' true).weights true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using (δ' true).total_of_fintype
    have hft := (δ' false).weights_nonneg true; have htf := (δ' true).weights_nonneg false
    have hr0 : finiteRisk p L δ' false =
        (3 / 4 : ℝ) * (δ' false).weights true + (1 / 4 : ℝ) * (δ' true).weights true := by
      simp [p, L]; ring
    have hr1 : finiteRisk p L δ' true =
        (1 / 4 : ℝ) * (δ' false).weights false + (3 / 4 : ℝ) * (δ' true).weights false := by
      simp [p, L]; ring
    have hle0 := hle false; have hle1 := hle true
    rw [hId_eval] at hle0 hle1 hlt; cases θ₀ <;> linarith
  exact ⟨hadm, finiteGame_admissible_isBayes p L hadm⟩

end BinaryTestingWitnesses

end PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes
