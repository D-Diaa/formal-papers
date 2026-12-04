module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Defs

import PaperLib.Probability.Decision.Admissibility.RaoBlackwell
import PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.BayesAdmissibilityMinimax
import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import PaperLib.Statistics.Estimation.Sufficiency.RaoBlackwellScheffe
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Decision.Risk.Defs
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.Comp
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Covariance

/-!
# Wald Decision Theory, Minimax Duality, Rao–Blackwellization, and James–Stein Dominance

This module presents a unified formalization of classical statistical decision theory and point
estimation under standard Lean axioms:

1. **Wald Decision Problems & Risk Calculus**: `StatisticalDecisionProblem`, `frequentistRisk`,
   `bayesRisk`, `minBayesRisk`, `maxRisk`, `minimaxRisk`, `Dominates`, `StrictlyDominates`,
   `IsAdmissible`, `IsBayesRule`, `IsMinimax`, `IsEqualizerRule`, `IsLeastFavorablePrior`, mixture
   linearity (`mixKernel`, `mixPrior`), and weak minimax duality.
2. **Admissibility of Bayes Rules**: `uniqueBayesRule_isAdmissible`,
   `strictlyPositiveCountablePrior_bayesRule_isAdmissible`, and
   `strictlyPositiveDiscretePrior_bayesRule_isAdmissible`.
3. **Lehmann Minimax & Finite von Neumann Minimax**: `leastFavorablePrior_equalizer_isMinimax`,
   `boundedRisk_bayesRule_isMinimax`, `limitBayesRule_leastFavorableSeq_isMinimax`,
   `iSupBayesRule_leastFavorableSeq_isMinimax`, and `finiteDecisionGame_vonNeumann_minimax`.
4. **Rao–Blackwell Domination & Pythagorean MSE**: `IsSufficientConditionalVersion`,
   `raoBlackwell_preserves_unbiasedness`, `raoBlackwell_convexLoss_dominates`,
   `raoBlackwell_strictConvexLoss_strictlyDominates`, `raoBlackwell_quadraticRisk_pythagorean`, and
   `raoBlackwell_quadraticRisk_lt_iff`.
5. **Stein's Identity & James–Stein Dominance (`d ≥ 3`)**: `jamesSteinEstimatorShrink`,
   `jamesSteinOptimal`, `steinIdentity_gaussian`, `gaussianMLE_risk_eq_dim`,
   `jamesSteinShrink_exactRisk_identity`, `jamesSteinShrink_dominates_mle_of_mem_Ioo`,
   `jamesStein_dominates_mle_dimGeThree`, and `jamesStein_dominates_mle_fin`.
6. **Non-Vacuity & Sharpness Examples**: binary testing (`binaryTestingProblem`), 2-trial Bernoulli
   Rao–Blackwell (`bernoulliPairProb`, `bernoulliPairMeasure`, `bernoulliPairSum`,
   `bernoulliPairFirst`, `bernoulliPairMean`,
   `bernoulliPair_not_sufficientConditionalVersion_self`), and internal `d = 3` / threshold
   James–Stein witnesses.

Paired 1:1 blueprint:.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics.DecisionTheory.MinimaxBayesAdmissible

universe u v w

/-! ### 1. Wald Statistical Decision Problems and Risk Calculus -/

section RiskTheory

/-- A statistical decision problem with parameter space `Θ`, observation space `𝓧`, and action
space `𝓐`, specified by a Markov data-generating kernel `model : ProbabilityTheory.Kernel Θ 𝓧`
and a nonnegative extended-real loss `loss : Θ → 𝓐 → ℝ≥0∞`. -/
@[ext]
structure StatisticalDecisionProblem (Θ : Type u) (𝓧 : Type v) (𝓐 : Type w)
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐] where
  /-- Data-generating sampling kernel from parameters `Θ` to observations `𝓧`. -/
  model : ProbabilityTheory.Kernel Θ 𝓧
  /-- Sampling model is a Markov kernel. -/
  isMarkov : ProbabilityTheory.IsMarkovKernel model
  /-- Nonnegative extended-real loss function on parameters and actions. -/
  loss : Θ → 𝓐 → ℝ≥0∞

attribute [instance] StatisticalDecisionProblem.isMarkov

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}
  [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐]

/-- The frequentist risk $R(P, \delta, \theta) = \int \ell(\theta, a)\, d(\delta \circ P)_\theta(a)$
of a randomized decision rule `δ : Kernel 𝓧 𝓐` at parameter `θ : Θ`. -/
noncomputable def frequentistRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) : ℝ≥0∞ := ∫⁻ y, P.loss θ y ∂((δ ∘ₖ P.model) θ)

/-- Definitional unfolding of `frequentistRisk`. -/
theorem frequentistRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    frequentistRisk P δ = fun θ ↦ ∫⁻ y, P.loss θ y ∂((δ ∘ₖ P.model) θ) := by rfl

/-- Pointwise evaluation formula for `frequentistRisk`. -/
@[simp, grind =]
theorem frequentistRisk_apply (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) (θ : Θ) :
    frequentistRisk P δ θ = ∫⁻ y, P.loss θ y ∂((δ ∘ₖ P.model) θ) := by rfl

/-- The Bayes risk $r(P, \pi, \delta) = \int R(P, \delta, \theta)\, d\pi(\theta)$ of a decision
rule `δ : Kernel 𝓧 𝓐` under a prior measure `π : Measure Θ`. -/
noncomputable def bayesRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) (δ : Kernel 𝓧 𝓐) : ℝ≥0∞ := ProbabilityTheory.avgRisk P.loss P.model δ π

/-- Definitional unfolding of `bayesRisk`. -/
theorem bayesRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π δ = ∫⁻ θ, frequentistRisk P δ θ ∂π := by rfl

/-- Characterization of `bayesRisk` as the prior Lebesgue integral of `frequentistRisk`. -/
@[simp, grind =]
theorem bayesRisk_apply (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π δ = ∫⁻ θ, frequentistRisk P δ θ ∂π := by rfl

/-- The minimum Bayes risk $r^*(P, \pi) = \inf_{\delta} r(P, \pi, \delta)$ over all Markov
decision rules `δ : Kernel 𝓧 𝓐`. -/
noncomputable def minBayesRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) : ℝ≥0∞ :=
  ProbabilityTheory.bayesRisk P.loss P.model π

/-- Definitional unfolding of `minBayesRisk` as an infimum over Markov kernels. -/
theorem minBayesRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    minBayesRisk P π = ⨅ (δ : Kernel 𝓧 𝓐) (_ : IsMarkovKernel δ), bayesRisk P π δ := by rfl

/-- The worst-case frequentist risk $\sup_{\theta \in \Theta} R(P, \delta, \theta)$ of a
decision rule `δ : Kernel 𝓧 𝓐`. -/
noncomputable def maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : ℝ≥0∞ :=
  ⨆ θ, frequentistRisk P δ θ

/-- Definitional unfolding of `maxRisk`. -/
theorem maxRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    maxRisk P δ = ⨆ θ, frequentistRisk P δ θ := by rfl

/-- The minimax risk $R^*(P) = \inf_{\delta} \sup_{\theta} R(P, \delta, \theta)$ over all Markov
decision rules `δ : Kernel 𝓧 𝓐`. -/
noncomputable def minimaxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) : ℝ≥0∞ :=
  ProbabilityTheory.minimaxRisk P.loss P.model

/-- Definitional unfolding of `minimaxRisk` as an infimum over Markov kernels. -/
theorem minimaxRisk_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) :
    minimaxRisk P = ⨅ (δ : Kernel 𝓧 𝓐) (_ : IsMarkovKernel δ), maxRisk P δ := by rfl

/-- Weak frequentist dominance: `δ₁` dominates `δ₂` if `R(P, δ₁, θ) ≤ R(P, δ₂, θ)` for all `θ`. -/
def Dominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) : Prop :=
  ∀ θ, frequentistRisk P δ₁ θ ≤ frequentistRisk P δ₂ θ

/-- Definitional unfolding of `Dominates`. -/
theorem dominates_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) :
    Dominates P δ₁ δ₂ = ∀ θ, frequentistRisk P δ₁ θ ≤ frequentistRisk P δ₂ θ := by rfl

/-- Characterization of `Dominates`. -/
@[grind =]
theorem dominates_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) :
    Dominates P δ₁ δ₂ ↔ ∀ θ, frequentistRisk P δ₁ θ ≤ frequentistRisk P δ₂ θ := by rfl

/-- Strict frequentist dominance: `δ₁` dominates `δ₂` and achieves strictly smaller risk at
some parameter `θ₀`. -/
def StrictlyDominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) : Prop :=
  Dominates P δ₁ δ₂ ∧ ∃ θ₀, frequentistRisk P δ₁ θ₀ < frequentistRisk P δ₂ θ₀

/-- Definitional unfolding of `StrictlyDominates`. -/
theorem strictlyDominates_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) :
    StrictlyDominates P δ₁ δ₂ = (Dominates P δ₁ δ₂ ∧
      ∃ θ₀, frequentistRisk P δ₁ θ₀ < frequentistRisk P δ₂ θ₀) := by rfl

/-- Characterization of `StrictlyDominates`. -/
@[grind =]
theorem strictlyDominates_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ₁ δ₂ : Kernel 𝓧 𝓐) :
    StrictlyDominates P δ₁ δ₂ ↔ Dominates P δ₁ δ₂ ∧
      ∃ θ₀, frequentistRisk P δ₁ θ₀ < frequentistRisk P δ₂ θ₀ := by rfl

/-- A decision rule `δ` is admissible if it is a Markov kernel and no Markov kernel strictly
dominates `δ`. -/
def IsAdmissible (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : Prop :=
  IsMarkovKernel δ ∧ ¬ ∃ δ' : Kernel 𝓧 𝓐, IsMarkovKernel δ' ∧ StrictlyDominates P δ' δ

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsAdmissible P δ = (IsMarkovKernel δ ∧
      ¬ ∃ δ' : Kernel 𝓧 𝓐, IsMarkovKernel δ' ∧ StrictlyDominates P δ' δ) := by rfl

/-- Characterization of `IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsAdmissible P δ ↔ IsMarkovKernel δ ∧
      ¬ ∃ δ' : Kernel 𝓧 𝓐, IsMarkovKernel δ' ∧ StrictlyDominates P δ' δ := by rfl

/-- A decision rule `δ` is a Bayes rule for prior `π` if it is a Markov kernel attaining
`minBayesRisk P π`. -/
def IsBayesRule (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐) : Prop :=
  IsMarkovKernel δ ∧ bayesRisk P π δ = minBayesRisk P π

/-- Definitional unfolding of `IsBayesRule`. -/
theorem isBayesRule_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    IsBayesRule P π δ = (IsMarkovKernel δ ∧ bayesRisk P π δ = minBayesRisk P π) := by rfl

/-- Characterization of `IsBayesRule`. -/
@[simp, grind =]
theorem isBayesRule_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    IsBayesRule P π δ ↔ IsMarkovKernel δ ∧ bayesRisk P π δ = minBayesRisk P π := by rfl

/-- A decision rule `δ` is minimax if it is a Markov kernel attaining `minimaxRisk P`. -/
def IsMinimax (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : Prop :=
  IsMarkovKernel δ ∧ maxRisk P δ = minimaxRisk P

/-- Definitional unfolding of `IsMinimax`. -/
theorem isMinimax_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsMinimax P δ = (IsMarkovKernel δ ∧ maxRisk P δ = minimaxRisk P) := by rfl

/-- Characterization of `IsMinimax`. -/
@[simp, grind =]
theorem isMinimax_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsMinimax P δ ↔ IsMarkovKernel δ ∧ maxRisk P δ = minimaxRisk P := by rfl

/-- A decision rule `δ` is an equalizer rule if its frequentist risk is constant over `Θ`. -/
def IsEqualizerRule (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) : Prop :=
  ∃ c : ℝ≥0∞, ∀ θ, frequentistRisk P δ θ = c

/-- Definitional unfolding of `IsEqualizerRule`. -/
theorem isEqualizerRule_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsEqualizerRule P δ = ∃ c : ℝ≥0∞, ∀ θ, frequentistRisk P δ θ = c := by rfl

/-- Characterization of `IsEqualizerRule`. -/
@[grind =]
theorem isEqualizerRule_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    IsEqualizerRule P δ ↔ ∃ c : ℝ≥0∞, ∀ θ, frequentistRisk P δ θ = c := by rfl

/-- A prior measure `π` on `Θ` is least favorable if it is a probability measure maximizing
`minBayesRisk P` among all probability priors on `Θ`. -/
def IsLeastFavorablePrior (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ π' : Measure Θ, IsProbabilityMeasure π' → minBayesRisk P π' ≤ minBayesRisk P π

/-- Definitional unfolding of `IsLeastFavorablePrior`. -/
theorem isLeastFavorablePrior_def (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    IsLeastFavorablePrior P π = (IsProbabilityMeasure π ∧
      ∀ π' : Measure Θ, IsProbabilityMeasure π' → minBayesRisk P π' ≤ minBayesRisk P π) := by rfl

/-- Characterization of `IsLeastFavorablePrior`. -/
@[grind =]
theorem isLeastFavorablePrior_iff (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    IsLeastFavorablePrior P π ↔ IsProbabilityMeasure π ∧
      ∀ π' : Measure Θ, IsProbabilityMeasure π' → minBayesRisk P π' ≤ minBayesRisk P π := by rfl

/-! #### Monotonicity, Mixture Linearity, and Weak Minimax Duality -/

section RiskCalculus

/-- Frequentist risk is bounded above by `maxRisk`. -/
theorem frequentistRisk_le_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) : frequentistRisk P δ θ ≤ maxRisk P δ :=
  le_iSup (frequentistRisk P δ) θ

/-- Minimal Bayes risk is bounded above by the Bayes risk of any Markov rule. -/
theorem minBayesRisk_le_bayesRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    (δ : Kernel 𝓧 𝓐) [IsMarkovKernel δ] : minBayesRisk P π ≤ bayesRisk P π δ :=
  ProbabilityTheory.bayesRisk_le_avgRisk P.loss P.model δ π

/-- Minimax risk is bounded above by `maxRisk P δ` for any Markov rule `δ`. -/
theorem minimaxRisk_le_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (δ : Kernel 𝓧 𝓐) [hδ : IsMarkovKernel δ] : minimaxRisk P ≤ maxRisk P δ :=
  iInf₂_le δ hδ

/-- Weak minimax inequality: for any probability prior `π`, `minBayesRisk P π ≤ minimaxRisk P`. -/
theorem minBayesRisk_le_minimaxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    [IsProbabilityMeasure π] : minBayesRisk P π ≤ minimaxRisk P :=
  ProbabilityTheory.bayesRisk_le_minimaxRisk P.loss P.model π

/-- For a probability prior `π`, `bayesRisk P π δ ≤ maxRisk P δ`. -/
theorem bayesRisk_le_maxRisk (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (π : Measure Θ) [IsProbabilityMeasure π] (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π δ ≤ maxRisk P δ :=
  ProbabilityTheory.avgRisk_le_iSup_risk P.loss P.model δ π

/-- Monotonicity of `bayesRisk` under frequentist dominance. -/
theorem bayesRisk_mono_of_dominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    {δ₁ δ₂ : Kernel 𝓧 𝓐} (h : Dominates P δ₁ δ₂) :
    bayesRisk P π δ₁ ≤ bayesRisk P π δ₂ :=
  lintegral_mono h

/-- Monotonicity of `maxRisk` under frequentist dominance. -/
theorem maxRisk_mono_of_dominates (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    {δ₁ δ₂ : Kernel 𝓧 𝓐} (h : Dominates P δ₁ δ₂) :
    maxRisk P δ₁ ≤ maxRisk P δ₂ :=
  iSup_mono h

/-- Monotonicity of `bayesRisk` in the prior measure. -/
theorem bayesRisk_mono_prior (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    {π₁ π₂ : Measure Θ} (hπ : π₁ ≤ π₂) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P π₁ δ ≤ bayesRisk P π₂ δ :=
  lintegral_mono' hπ le_rfl

/-- Pointwise monotonicity of `frequentistRisk` in the loss function. -/
theorem frequentistRisk_mono_loss {P₁ P₂ : StatisticalDecisionProblem Θ 𝓧 𝓐}
    (hmodel : P₁.model = P₂.model) (hloss : ∀ θ a, P₁.loss θ a ≤ P₂.loss θ a)
    (δ : Kernel 𝓧 𝓐) (θ : Θ) :
    frequentistRisk P₁ δ θ ≤ frequentistRisk P₂ δ θ := by
  rw [frequentistRisk_apply, frequentistRisk_apply, hmodel]
  exact lintegral_mono (hloss θ)

/-- Zero prior has zero Bayes risk. -/
theorem bayesRisk_zero_prior (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P 0 δ = 0 := by simp [bayesRisk]

/-- Zero decision kernel has zero Bayes risk. -/
theorem bayesRisk_zero_rule (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) :
    bayesRisk P π (0 : Kernel 𝓧 𝓐) = 0 := by simp [bayesRisk]

/-- Binary convex mixture of two decision kernels `δ₁, δ₂ : Kernel 𝓧 𝓐`. -/
noncomputable def mixKernel (α β : ℝ≥0∞) (δ₁ δ₂ : Kernel 𝓧 𝓐) : Kernel 𝓧 𝓐 :=
  PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.mixKernel α β δ₁ δ₂

/-- Pointwise evaluation of `mixKernel`. -/
@[simp, grind =]
theorem mixKernel_apply (α β : ℝ≥0∞) (δ₁ δ₂ : Kernel 𝓧 𝓐) (x : 𝓧) :
    mixKernel α β δ₁ δ₂ x = α • δ₁ x + β • δ₂ x :=
  PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.mixKernel_apply α β δ₁ δ₂ x

/-- A convex combination of Markov kernels with weights summing to `1` is a Markov kernel. -/
theorem isMarkovKernel_mixKernel {α β : ℝ≥0∞} (hab : α + β = 1)
    (δ₁ δ₂ : Kernel 𝓧 𝓐) [IsMarkovKernel δ₁] [IsMarkovKernel δ₂] :
    IsMarkovKernel (mixKernel α β δ₁ δ₂) :=
  PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.isMarkovKernel_mixKernel hab δ₁ δ₂

/-- Binary convex mixture of two prior measures `π₁, π₂ : Measure Θ`. -/
noncomputable def mixPrior (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) : Measure Θ := α • π₁ + β • π₂

/-- Set evaluation of `mixPrior`. -/
@[simp, grind =]
theorem mixPrior_apply (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) (s : Set Θ) :
    mixPrior α β π₁ π₂ s = α * π₁ s + β * π₂ s := by simp [mixPrior]

/-- A convex combination of probability priors with weights summing to `1` is a probability
measure. -/
theorem isProbabilityMeasure_mixPrior {α β : ℝ≥0∞} (hab : α + β = 1)
    (π₁ π₂ : Measure Θ) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] :
    IsProbabilityMeasure (mixPrior α β π₁ π₂) := ⟨by simp [hab]⟩

/-- Linearity of `bayesRisk` under convex mixtures of prior measures. -/
theorem bayesRisk_mixPrior (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) (δ : Kernel 𝓧 𝓐) :
    bayesRisk P (mixPrior α β π₁ π₂) δ =
      α * bayesRisk P π₁ δ + β * bayesRisk P π₂ δ := by
  rw [bayesRisk_apply, mixPrior, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  rfl

/-- Concavity of `minBayesRisk` as a function of the prior measure. -/
theorem le_minBayesRisk_mixPrior (P : StatisticalDecisionProblem Θ 𝓧 𝓐)
    (α β : ℝ≥0∞) (π₁ π₂ : Measure Θ) :
    α * minBayesRisk P π₁ + β * minBayesRisk P π₂ ≤
      minBayesRisk P (mixPrior α β π₁ π₂) := by
  refine le_iInf₂ fun δ hδ ↦ ?_
  change α * minBayesRisk P π₁ + β * minBayesRisk P π₂ ≤ bayesRisk P (mixPrior α β π₁ π₂) δ
  rw [bayesRisk_mixPrior]
  exact add_le_add (mul_le_mul_right (minBayesRisk_le_bayesRisk P π₁ δ) α)
    (mul_le_mul_right (minBayesRisk_le_bayesRisk P π₂ δ) β)

end RiskCalculus

end RiskTheory

/-! ### 2. Admissibility of Bayes Rules -/

section Admissibility

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}
  [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐]

/-- **Unique Bayes rule admissibility**: any Bayes rule for a prior `π` whose frequentist risk
function is unique among all Bayes rules for `π` is admissible. -/
theorem uniqueBayesRule_isAdmissible
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐)
    (hbayes : IsBayesRule P π δ) (hunique : ∀ δ' : Kernel 𝓧 𝓐, IsBayesRule P π δ' →
      ∀ θ, frequentistRisk P δ' θ = frequentistRisk P δ θ) : IsAdmissible P δ := by
  refine ⟨hbayes.1, ?_⟩; rintro ⟨δ', hδ', hdom, θ₀, hlt⟩
  have hbayes' : IsBayesRule P π δ' := ⟨hδ',
    le_antisymm ((bayesRisk_mono_of_dominates P π hdom).trans_eq hbayes.2)
      (minBayesRisk_le_bayesRisk P π δ')⟩
  exact (hunique δ' hbayes' θ₀).not_lt hlt

/-- Corollary of `uniqueBayesRule_isAdmissible` when the Bayes rule itself is unique as a kernel. -/
theorem uniqueBayesRule_of_eq_isAdmissible
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) (δ : Kernel 𝓧 𝓐)
    (hbayes : IsBayesRule P π δ) (hunique : ∀ δ' : Kernel 𝓧 𝓐, IsBayesRule P π δ' → δ' = δ) :
    IsAdmissible P δ :=
  uniqueBayesRule_isAdmissible P π δ hbayes fun δ' hδ' θ ↦ by rw [hunique δ' hδ']

/-- **Strictly positive countable prior Bayes admissibility**: on a countable parameter space
`[Countable Θ]` with measurable singletons and a prior `π` assigning strictly positive mass
`0 < π {θ}` to every `θ`, every Bayes rule with finite Bayes risk is admissible. -/
theorem strictlyPositiveCountablePrior_bayesRule_isAdmissible [Countable Θ]
    [MeasurableSingletonClass Θ] (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    (hpos : ∀ θ, 0 < π {θ}) (δ : Kernel 𝓧 𝓐) (hbayes : IsBayesRule P π δ)
    (hfin : bayesRisk P π δ < ∞) : IsAdmissible P δ := by
  classical
  refine ⟨hbayes.1, ?_⟩; rintro ⟨δ', hδ', hdom, θ₀, hlt⟩
  have htsum (κ : Kernel 𝓧 𝓐) : bayesRisk P π κ = ∑' θ : Θ, frequentistRisk P κ θ * π {θ} := by
    rw [bayesRisk_apply, lintegral_countable']
  have hfin_tsum : (∑' θ : Θ, frequentistRisk P δ θ * π {θ}) < ∞ := by rwa [← htsum δ]
  have hpi0_ne_top : π {θ₀} ≠ ∞ := fun htop ↦ by
    have hle_sum : frequentistRisk P δ θ₀ * π {θ₀} ≤
        ∑' θ : Θ, frequentistRisk P δ θ * π {θ} :=
      le_tsum (fun θ ↦ frequentistRisk P δ θ * π {θ}) θ₀
    rw [htop, ENNReal.mul_top (lt_of_le_of_lt bot_le hlt).ne'] at hle_sum
    exact hfin_tsum.not_ge hle_sum
  have hterm_lt : frequentistRisk P δ' θ₀ * π {θ₀} < frequentistRisk P δ θ₀ * π {θ₀} := by
    rw [mul_comm _ (π {θ₀}), mul_comm _ (π {θ₀})]
    exact ENNReal.mul_lt_mul_right (hpos θ₀).ne' hpi0_ne_top hlt
  have hrest_le : (∑' θ : Θ, if θ = θ₀ then 0 else frequentistRisk P δ' θ * π {θ}) ≤
      ∑' θ : Θ, if θ = θ₀ then 0 else frequentistRisk P δ θ * π {θ} :=
    tsum_le_tsum fun θ ↦ by split_ifs <;> [exact le_rfl; exact mul_le_mul_left (hdom θ) (π {θ})]
  have hrest_lt_top : (∑' θ : Θ, if θ = θ₀ then 0 else frequentistRisk P δ θ * π {θ}) < ∞ :=
    (le_add_self.trans_eq (tsum_eq_add_tsum_ite
      (f := fun θ ↦ frequentistRisk P δ θ * π {θ}) θ₀).symm).trans_lt hfin_tsum
  have hsum_lt : bayesRisk P π δ' < bayesRisk P π δ := by
    rw [htsum δ', htsum δ, tsum_eq_add_tsum_ite (f := fun θ ↦ frequentistRisk P δ' θ * π {θ}) θ₀,
      tsum_eq_add_tsum_ite (f := fun θ ↦ frequentistRisk P δ θ * π {θ}) θ₀]
    exact ENNReal.add_lt_add_of_lt_of_le (hrest_le.trans_lt hrest_lt_top).ne hterm_lt hrest_le
  exact (hsum_lt.trans_eq hbayes.2).not_ge (minBayesRisk_le_bayesRisk P π δ')

/-- **Strictly positive discrete prior Bayes admissibility**: on a finite parameter space
`[Finite Θ]` with measurable singletons and a prior `π` assigning strictly positive mass
`0 < π {θ}` to every parameter `θ`, every Bayes rule with finite Bayes risk is admissible. -/
theorem strictlyPositiveDiscretePrior_bayesRule_isAdmissible [Finite Θ]
    [MeasurableSingletonClass Θ] (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ)
    (hpos : ∀ θ, 0 < π {θ}) (δ : Kernel 𝓧 𝓐) (hbayes : IsBayesRule P π δ)
    (hfin : bayesRisk P π δ < ∞) : IsAdmissible P δ := by
  have : Countable Θ := Finite.to_countable
  exact strictlyPositiveCountablePrior_bayesRule_isAdmissible P π hpos δ hbayes hfin

end Admissibility

/-! ### 3. Lehmann's Minimax Theorems and Finite von Neumann Minimax -/

section MinimaxTheory

section GeneralMinimax

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}
  [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓐]

/-- **Bounded-risk Bayes minimaxity**: if `π` is a probability prior and `δ` is a Bayes rule for
`π` whose worst-case frequentist risk satisfies `maxRisk P δ ≤ bayesRisk P π δ`, then `δ` is
minimax, `π` is least favorable, and `minBayesRisk P π = minimaxRisk P`. -/
theorem boundedRisk_bayesRule_isMinimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) [hπ : IsProbabilityMeasure π]
    (δ : Kernel 𝓧 𝓐) (hbayes : IsBayesRule P π δ)
    (hle : maxRisk P δ ≤ bayesRisk P π δ) :
    IsMinimax P δ ∧ IsLeastFavorablePrior P π ∧ minBayesRisk P π = minimaxRisk P := by
  have : IsMarkovKernel δ := hbayes.1
  have hmax_le_min : maxRisk P δ ≤ minBayesRisk P π := hle.trans_eq hbayes.2
  have hmin_eq : minBayesRisk P π = minimaxRisk P :=
    le_antisymm (minBayesRisk_le_minimaxRisk P π) ((minimaxRisk_le_maxRisk P δ).trans hmax_le_min)
  have hmax_eq : maxRisk P δ = minimaxRisk P :=
    le_antisymm (hmax_le_min.trans (minBayesRisk_le_minimaxRisk P π)) (minimaxRisk_le_maxRisk P δ)
  refine ⟨⟨hbayes.1, hmax_eq⟩, ⟨hπ, fun π' _ ↦ ?_⟩, hmin_eq⟩
  exact (minBayesRisk_le_minimaxRisk P π').trans_eq hmin_eq.symm

/-- **Bayes equalizer minimax theorem**: any Bayes rule `δ` with respect to a probability prior `π`
that is an equalizer rule is minimax, `π` is least favorable, and
`minBayesRisk P π = minimaxRisk P`. -/
theorem leastFavorablePrior_equalizer_isMinimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : Measure Θ) [IsProbabilityMeasure π]
    (δ : Kernel 𝓧 𝓐) (hbayes : IsBayesRule P π δ) (heq : IsEqualizerRule P δ) :
    IsMinimax P δ ∧ IsLeastFavorablePrior P π ∧ minBayesRisk P π = minimaxRisk P := by
  rcases heq with ⟨c, hc⟩
  have hbayes_eq : bayesRisk P π δ = c := by
    rw [bayesRisk_apply]; simp_rw [hc]; simp
  have hmax_le : maxRisk P δ ≤ bayesRisk P π δ := by
    rw [hbayes_eq, maxRisk_def]; exact iSup_le fun θ ↦ (hc θ).le
  exact boundedRisk_bayesRule_isMinimax P π δ hbayes hmax_le

/-- **Least-favorable sequence minimax theorem** (limit form): if `π : ℕ → Measure Θ` is a
sequence of probability priors with `Tendsto (fun n ↦ minBayesRisk P (π n)) atTop (𝓝 c)` and
`maxRisk P δ ≤ c` for a Markov rule `δ`, then `IsMinimax P δ` and `minimaxRisk P = c`. -/
theorem limitBayesRule_leastFavorableSeq_isMinimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : ℕ → Measure Θ)
    (hπ : ∀ n, IsProbabilityMeasure (π n)) (δ : Kernel 𝓧 𝓐) [hδ : IsMarkovKernel δ]
    (c : ℝ≥0∞) (htend : Tendsto (fun n ↦ minBayesRisk P (π n)) atTop (𝓝 c))
    (hle : maxRisk P δ ≤ c) :
    IsMinimax P δ ∧ minimaxRisk P = c := by
  have h_le_iSup : c ≤ ⨆ n, minBayesRisk P (π n) :=
    le_of_tendsto htend (Eventually.of_forall fun n ↦ le_iSup (fun m ↦ minBayesRisk P (π m)) n)
  have hiSup_le : (⨆ n, minBayesRisk P (π n)) ≤ minimaxRisk P :=
    iSup_le fun n ↦ by have := hπ n; exact minBayesRisk_le_minimaxRisk P (π n)
  have hmin_eq : minimaxRisk P = maxRisk P δ :=
    le_antisymm (minimaxRisk_le_maxRisk P δ) (hle.trans (h_le_iSup.trans hiSup_le))
  have hc_eq : minimaxRisk P = c :=
    le_antisymm ((minimaxRisk_le_maxRisk P δ).trans hle) (h_le_iSup.trans hiSup_le)
  exact ⟨⟨hδ, hmin_eq.symm⟩, hc_eq⟩

/-- **Least-favorable sequence minimax theorem** (supremum form): if `π : ℕ → Measure Θ` is a
sequence of probability priors and `δ` is a Markov rule with
`maxRisk P δ ≤ ⨆ n, minBayesRisk P (π n)`, then `IsMinimax P δ` and
`minimaxRisk P = ⨆ n, minBayesRisk P (π n)`. -/
theorem iSupBayesRule_leastFavorableSeq_isMinimax
    (P : StatisticalDecisionProblem Θ 𝓧 𝓐) (π : ℕ → Measure Θ)
    (hπ : ∀ n, IsProbabilityMeasure (π n)) (δ : Kernel 𝓧 𝓐) [hδ : IsMarkovKernel δ]
    (hle : maxRisk P δ ≤ ⨆ n, minBayesRisk P (π n)) :
    IsMinimax P δ ∧ minimaxRisk P = ⨆ n, minBayesRisk P (π n) := by
  have hiSup_le : (⨆ n, minBayesRisk P (π n)) ≤ minimaxRisk P :=
    iSup_le fun n ↦ by have := hπ n; exact minBayesRisk_le_minimaxRisk P (π n)
  have hmin_eq : minimaxRisk P = maxRisk P δ :=
    le_antisymm (minimaxRisk_le_maxRisk P δ) (hle.trans hiSup_le)
  have hiSup_eq : minimaxRisk P = ⨆ n, minBayesRisk P (π n) :=
    le_antisymm ((minimaxRisk_le_maxRisk P δ).trans hle) hiSup_le
  exact ⟨⟨hδ, hmin_eq.symm⟩, hiSup_eq⟩

end GeneralMinimax

/-! #### Finite Decision Games and von Neumann Minimax Equality -/

section FiniteGames

variable {Θ : Type u} {𝓧 : Type v} {𝓐 : Type w}

/-- Standard probability simplex `{w : M → ℝ // (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1}` on a finite
type `M`. -/
abbrev ProbSimplex (M : Type*) [Fintype M] :=
  {w : M → ℝ // (∀ m, 0 ≤ w m) ∧ ∑ m : M, w m = 1}

/-- Randomized decision rule `𝓧 → ProbSimplex 𝓐` on finite observation and action spaces. -/
abbrev RandomizedDecisionRule (𝓧 : Type v) (𝓐 : Type w) [Fintype 𝓐] := 𝓧 → ProbSimplex 𝓐

/-- Frequentist risk of a finite randomized rule `δ : RandomizedDecisionRule 𝓧 𝓐` under
sampling weights `p : Θ → 𝓧 → ℝ` and real loss `L : Θ → 𝓐 → ℝ`. -/
noncomputable def gameRisk [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : RandomizedDecisionRule 𝓧 𝓐) (θ : Θ) : ℝ := ∑ x : 𝓧, p θ x * ∑ a : 𝓐, (δ x).1 a * L θ a

/-- Definitional unfolding of `gameRisk`. -/
theorem gameRisk_def [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : RandomizedDecisionRule 𝓧 𝓐) :
    gameRisk p L δ = fun θ ↦ ∑ x : 𝓧, p θ x * ∑ a : 𝓐, (δ x).1 a * L θ a := by rfl

/-- Evaluation formula for `gameRisk`. -/
@[simp, grind =]
theorem gameRisk_apply [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (δ : RandomizedDecisionRule 𝓧 𝓐) (θ : Θ) :
    gameRisk p L δ θ = ∑ x : 𝓧, p θ x * ∑ a : 𝓐, (δ x).1 a * L θ a := by rfl

/-- Bayes risk of a finite randomized rule `δ` under a simplex prior `π : ProbSimplex Θ`. -/
noncomputable def gameBayesRisk [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ)
    (L : Θ → 𝓐 → ℝ) (π : ProbSimplex Θ) (δ : RandomizedDecisionRule 𝓧 𝓐) : ℝ :=
  ∑ θ : Θ, π.1 θ * gameRisk p L δ θ

/-- Definitional unfolding of `gameBayesRisk`. -/
theorem gameBayesRisk_def [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (π : ProbSimplex Θ) (δ : RandomizedDecisionRule 𝓧 𝓐) :
    gameBayesRisk p L π δ = ∑ θ : Θ, π.1 θ * gameRisk p L δ θ := by rfl

/-- Evaluation formula for `gameBayesRisk`. -/
@[simp, grind =]
theorem gameBayesRisk_apply [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (π : ProbSimplex Θ) (δ : RandomizedDecisionRule 𝓧 𝓐) :
    gameBayesRisk p L π δ = ∑ θ : Θ, π.1 θ * gameRisk p L δ θ := by rfl

/-- Worst-case frequentist risk of a finite randomized rule `δ` over `[Nonempty Θ]`. -/
noncomputable def gameMaxRisk [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (δ : RandomizedDecisionRule 𝓧 𝓐) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun θ ↦ gameRisk p L δ θ)

/-- Definitional unfolding of `gameMaxRisk`. -/
theorem gameMaxRisk_def [Fintype Θ] [Nonempty Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ)
    (L : Θ → 𝓐 → ℝ) (δ : RandomizedDecisionRule 𝓧 𝓐) :
    gameMaxRisk p L δ = Finset.univ.sup' Finset.univ_nonempty (fun θ ↦ gameRisk p L δ θ) := by rfl

/-- Minimum Bayes risk over `RandomizedDecisionRule 𝓧 𝓐`. -/
noncomputable def gameMinBayesRisk [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : ProbSimplex Θ) : ℝ :=
  sInf ((fun δ : RandomizedDecisionRule 𝓧 𝓐 ↦ gameBayesRisk p L π δ) '' Set.univ)

/-- Definitional unfolding of `gameMinBayesRisk`. -/
theorem gameMinBayesRisk_def [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ)
    (π : ProbSimplex Θ) :
    gameMinBayesRisk p L π =
      sInf ((fun δ : RandomizedDecisionRule 𝓧 𝓐 ↦ gameBayesRisk p L π δ) '' Set.univ) := by rfl

private noncomputable def toStdSimplex {M : Type*} [Fintype M] (w : ProbSimplex M) :
    Convexity.StdSimplex ℝ M where
  weights := Finsupp.equivFunOnFinite.symm w.1
  nonneg := fun m ↦ by simpa using w.2.1 m
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using w.2.2

private noncomputable def ofStdSimplex {M : Type*} [Fintype M]
    (w : Convexity.StdSimplex ℝ M) : ProbSimplex M :=
  ⟨fun m ↦ w.weights m, w.weights_nonneg, w.total_of_fintype⟩

private lemma gameBayesRisk_toStdSimplex [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ)
    (L : Θ → 𝓐 → ℝ) (π : ProbSimplex Θ) (δ : RandomizedDecisionRule 𝓧 𝓐) :
    gameBayesRisk p L π δ =
      PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteBayesRisk p L
        (toStdSimplex π) (fun x ↦ toStdSimplex (δ x)) := by simp [gameBayesRisk, toStdSimplex]

private lemma gameBayesRisk_ofStdSimplex [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐] (p : Θ → 𝓧 → ℝ)
    (L : Θ → 𝓐 → ℝ)
    (π : PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.FinitePrior Θ)
    (δ : PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.FiniteRandomizedRule 𝓧 𝓐) :
    gameBayesRisk p L (ofStdSimplex π) (fun x ↦ ofStdSimplex (δ x)) =
      PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteBayesRisk p L π δ := by
  simp [gameBayesRisk, ofStdSimplex]

private lemma probSimplex_apply_le_one {M : Type*} [Fintype M] (w : ProbSimplex M) (m : M) :
    w.1 m ≤ 1 :=
  (Finset.single_le_sum (fun x _ ↦ w.2.1 x) (Finset.mem_univ m)).trans_eq w.2.2

private lemma gameBayesRisk_bddBelow [Fintype Θ] [Fintype 𝓧] [Fintype 𝓐]
    (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) (π : ProbSimplex Θ) :
    BddBelow ((fun δ : RandomizedDecisionRule 𝓧 𝓐 ↦ gameBayesRisk p L π δ) '' Set.univ) := by
  refine ⟨-(∑ θ : Θ, ∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|), ?_⟩
  rintro _ ⟨δ, -, rfl⟩
  have hterm : ∀ θ x a, -(|p θ x * L θ a|) ≤ (δ x).1 a * (p θ x * L θ a) := fun θ x a ↦ by
    have h0 : 0 ≤ (1 - (δ x).1 a) * |p θ x * L θ a| :=
      mul_nonneg (sub_nonneg.mpr (probSimplex_apply_le_one (δ x) a)) (abs_nonneg _)
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left (neg_abs_le _) ((δ x).2.1 a))
  have hrisk : ∀ θ, -(∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|) ≤ gameRisk p L δ θ := fun θ ↦ by
    rw [gameRisk_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun a _ ↦ by
      simpa only [mul_assoc, mul_left_comm (p θ x) ((δ x).1 a) (L θ a)] using hterm θ x a
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun θ _ ↦ ?_
  have hS : 0 ≤ ∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : 0 ≤ (1 - π.1 θ) * (∑ x : 𝓧, ∑ a : 𝓐, |p θ x * L θ a|) :=
    mul_nonneg (sub_nonneg.mpr (probSimplex_apply_le_one π θ)) hS
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left (hrisk θ) (π.2.1 θ))

/-- **Von Neumann minimax theorem for finite decision games**: for finite nonempty `Θ`, `𝓧`, `𝓐`,
any sampling weights `p : Θ → 𝓧 → ℝ` and real loss `L : Θ → 𝓐 → ℝ`, the minimax risk equals the
maximin Bayes risk, and there exists a saddle point `(δStar, πStar)` attaining both outer
extrema. -/
theorem finiteDecisionGame_vonNeumann_minimax [Fintype Θ] [Nonempty Θ] [Fintype 𝓧]
    [Fintype 𝓐] [Nonempty 𝓐] (p : Θ → 𝓧 → ℝ) (L : Θ → 𝓐 → ℝ) :
    sInf ((fun δ : RandomizedDecisionRule 𝓧 𝓐 ↦ gameMaxRisk p L δ) '' Set.univ) =
      sSup ((fun π : ProbSimplex Θ ↦ gameMinBayesRisk p L π) '' Set.univ) ∧
    ∃ (δStar : RandomizedDecisionRule 𝓧 𝓐) (πStar : ProbSimplex Θ),
      (∀ π : ProbSimplex Θ, gameBayesRisk p L π δStar ≤ gameBayesRisk p L πStar δStar) ∧
      (∀ δ : RandomizedDecisionRule 𝓧 𝓐,
        gameBayesRisk p L πStar δStar ≤ gameBayesRisk p L πStar δ) ∧
      gameMaxRisk p L δStar =
        sInf ((fun δ : RandomizedDecisionRule 𝓧 𝓐 ↦ gameMaxRisk p L δ) '' Set.univ) ∧
      gameMinBayesRisk p L πStar =
        sSup ((fun π : ProbSimplex Θ ↦ gameMinBayesRisk p L π) '' Set.univ) := by
  classical
  obtain ⟨δ₀, π₀, hπ₀, hδ₀⟩ :=
    PaperLib.Statistics.DecisionTheory.WaldMinimaxBayes.finiteGame_exists_saddlePoint p L
  let δStar : RandomizedDecisionRule 𝓧 𝓐 := fun x ↦ ofStdSimplex (δ₀ x)
  let πStar : ProbSimplex Θ := ofStdSimplex π₀
  have hπStar : ∀ π : ProbSimplex Θ,
      gameBayesRisk p L π δStar ≤ gameBayesRisk p L πStar δStar := fun π ↦ by
    rw [gameBayesRisk_ofStdSimplex, gameBayesRisk_toStdSimplex]
    have hto : (fun x ↦ toStdSimplex (δStar x)) = δ₀ := by
      funext x; ext a; simp [δStar, toStdSimplex, ofStdSimplex]
    rw [hto]; exact hπ₀ (toStdSimplex π)
  have hδStar : ∀ δ : RandomizedDecisionRule 𝓧 𝓐,
      gameBayesRisk p L πStar δStar ≤ gameBayesRisk p L πStar δ := fun δ ↦ by
    rw [gameBayesRisk_ofStdSimplex, gameBayesRisk_toStdSimplex]
    have hto : toStdSimplex πStar = π₀ := by ext θ; simp [πStar, toStdSimplex, ofStdSimplex]
    rw [hto]; exact hδ₀ (fun x ↦ toStdSimplex (δ x))
  have hmax_le_bayes : gameMaxRisk p L δStar ≤ gameBayesRisk p L πStar δStar := by
    rw [gameMaxRisk_def, Finset.sup'_le_iff]; intro θ _
    let eθ : ProbSimplex Θ :=
      ⟨fun t ↦ if t = θ then 1 else 0, fun t ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
    have hsingle : gameRisk p L δStar θ = gameBayesRisk p L eθ δStar := by simp [gameBayesRisk, eθ]
    rw [hsingle]; exact hπStar eθ
  have hbayes_le_max : ∀ (π : ProbSimplex Θ) (δ : RandomizedDecisionRule 𝓧 𝓐),
      gameBayesRisk p L π δ ≤ gameMaxRisk p L δ := fun π δ ↦
    calc gameBayesRisk p L π δ = ∑ θ : Θ, π.1 θ * gameRisk p L δ θ := rfl
      _ ≤ ∑ θ : Θ, π.1 θ * gameMaxRisk p L δ := Finset.sum_le_sum fun θ _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun t ↦ gameRisk p L δ t) (Finset.mem_univ θ))
            (π.2.1 θ)
      _ = gameMaxRisk p L δ := by rw [← Finset.sum_mul, π.2.2, one_mul]
  have hmaxStar_eq : gameMaxRisk p L δStar = gameBayesRisk p L πStar δStar :=
    le_antisymm hmax_le_bayes (hbayes_le_max πStar δStar)
  have hminStar_eq : gameMinBayesRisk p L πStar = gameBayesRisk p L πStar δStar :=
    le_antisymm (csInf_le (gameBayesRisk_bddBelow p L πStar) ⟨δStar, Set.mem_univ _, rfl⟩)
      (le_csInf ⟨_, δStar, Set.mem_univ _, rfl⟩ (by rintro _ ⟨δ, -, rfl⟩; exact hδStar δ))
  have hmax_eq : gameMaxRisk p L δStar =
      sInf ((fun δ : RandomizedDecisionRule 𝓧 𝓐 ↦ gameMaxRisk p L δ) '' Set.univ) := by
    have hle : ∀ δ : RandomizedDecisionRule 𝓧 𝓐, gameMaxRisk p L δStar ≤ gameMaxRisk p L δ :=
      fun δ ↦ hmaxStar_eq.le.trans ((hδStar δ).trans (hbayes_le_max πStar δ))
    exact le_antisymm
      (le_csInf ⟨_, δStar, Set.mem_univ _, rfl⟩ (by rintro _ ⟨δ, -, rfl⟩; exact hle δ))
      (csInf_le ⟨gameMaxRisk p L δStar, by rintro _ ⟨δ, -, rfl⟩; exact hle δ⟩
        ⟨δStar, Set.mem_univ _, rfl⟩)
  have hmin_eq : gameMinBayesRisk p L πStar =
      sSup ((fun π : ProbSimplex Θ ↦ gameMinBayesRisk p L π) '' Set.univ) := by
    have hge : ∀ π : ProbSimplex Θ, gameMinBayesRisk p L π ≤ gameMinBayesRisk p L πStar :=
      fun π ↦ ((csInf_le (gameBayesRisk_bddBelow p L π) ⟨δStar, Set.mem_univ _, rfl⟩).trans
        (hπStar π)).trans hminStar_eq.symm.le
    exact le_antisymm
      (le_csSup ⟨gameMinBayesRisk p L πStar, by rintro _ ⟨π, -, rfl⟩; exact hge π⟩
        ⟨πStar, Set.mem_univ _, rfl⟩)
      (csSup_le ⟨_, πStar, Set.mem_univ _, rfl⟩ (by rintro _ ⟨π, -, rfl⟩; exact hge π))
  exact ⟨by rw [← hmax_eq, ← hmin_eq, hmaxStar_eq, hminStar_eq],
    δStar, πStar, hπStar, hδStar, hmax_eq, hmin_eq⟩

end FiniteGames

end MinimaxTheory

/-! ### 4. Rao–Blackwell Convex-Loss Domination and Pythagorean MSE Decomposition -/

section RaoBlackwell

/-- A deterministic measurable estimator `δ_RB : Ω → E` is a **sufficient conditional version**
of `δ : Ω → E` with respect to a statistic `T : Ω → S` under a family `P : Θ → Measure Ω` if
`δ_RB` is measurable and equals `𝔼_{P(θ)}[δ | σ(T)]` `P(θ)`-almost everywhere for all `θ`. -/
def IsSufficientConditionalVersion {Θ Ω S E : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Θ → Measure Ω) (T : Ω → S) (δ δ_RB : Ω → E) : Prop :=
  Measurable δ_RB ∧ ∀ θ, δ_RB =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]

/-- Definitional unfolding of `IsSufficientConditionalVersion`. -/
theorem isSufficientConditionalVersion_def {Θ Ω S E : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Θ → Measure Ω) (T : Ω → S) (δ δ_RB : Ω → E) :
    IsSufficientConditionalVersion P T δ δ_RB =
      (Measurable δ_RB ∧ ∀ θ, δ_RB =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) := by rfl

/-- Characterization of `IsSufficientConditionalVersion`. -/
@[grind =]
theorem isSufficientConditionalVersion_iff {Θ Ω S E : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Θ → Measure Ω) (T : Ω → S) (δ δ_RB : Ω → E) :
    IsSufficientConditionalVersion P T δ δ_RB ↔
      Measurable δ_RB ∧ ∀ θ, δ_RB =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS] := by rfl

/-- Conditioning preserves unbiasedness: if `δ_RB` is a sufficient conditional version of `δ`,
then `δ_RB` has the same expectation as `δ` under every `P θ`. -/
theorem raoBlackwell_preserves_unbiasedness {Θ Ω S E : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)]
    (γ : Θ → E) {δ δ_RB : Ω → E}
    (hunb : ∀ θ, ∫ ω, δ ω ∂(P θ) = γ θ)
    (hrb : IsSufficientConditionalVersion P T δ δ_RB) :
    ∀ θ, ∫ ω, δ_RB ω ∂(P θ) = γ θ := fun θ ↦ by
  rw [integral_congr_ae (hrb.2 θ), ProbabilityTheory.integral_condExp_eq hT.comap_le δ, hunb θ]

/-- **Rao–Blackwell Theorem (Banach-Space Continuous Convex Loss)**: for any continuous convex loss
`L : Θ → E → ℝ` on a Banach space `E`, conditioning an estimator `δ` on a measurable statistic `T`
weakly reduces risk at every `θ : Θ`. -/
theorem raoBlackwell_convexLoss_dominates {Θ Ω S E : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)] {L : Θ → E → ℝ}
    (hcvx : ∀ θ, ConvexOn ℝ Set.univ (L θ)) (hcont : ∀ θ, Continuous (L θ))
    {δ δ_RB : Ω → E} (hδ : ∀ θ, Integrable δ (P θ))
    (hLδ : ∀ θ, Integrable (fun ω ↦ L θ (δ ω)) (P θ))
    (hLrb : ∀ θ, Integrable (fun ω ↦ L θ (δ_RB ω)) (P θ))
    (hrb : IsSufficientConditionalVersion P T δ δ_RB) :
    ∀ θ, ∫ ω, L θ (δ_RB ω) ∂(P θ) ≤ ∫ ω, L θ (δ ω) ∂(P θ) := by
  have h := (Statistics.Estim.rao_blackwell_continuous_convex_loss (γ := fun _ ↦ (0 : E))
    hT hcvx hcont hδ hLδ hLrb hrb.2).2
  simpa only [Statistics.Estim.estimatorRisk_apply] using h

/-- **Strict Convex-Loss Rao–Blackwell Theorem**: for any strictly convex real loss
`L : Θ → ℝ → ℝ`, `δ_RB` weakly dominates `δ` across all `θ` and strictly reduces risk at `θ₀`
whenever `δ` is not `P θ₀`-almost everywhere equal to `δ_RB`. -/
theorem raoBlackwell_strictConvexLoss_strictlyDominates {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)] {L : Θ → ℝ → ℝ}
    (hL : ∀ θ, StrictConvexOn ℝ Set.univ (L θ)) {δ δ_RB : Ω → ℝ}
    (hδ : ∀ θ, Integrable δ (P θ)) (hLδ : ∀ θ, Integrable (fun ω ↦ L θ (δ ω)) (P θ))
    (hLrb : ∀ θ, Integrable (fun ω ↦ L θ (δ_RB ω)) (P θ))
    (hrb : IsSufficientConditionalVersion P T δ δ_RB) {θ₀ : Θ} (hne : ¬ (δ =ᵐ[P θ₀] δ_RB)) :
    (∀ θ, ∫ ω, L θ (δ_RB ω) ∂(P θ) ≤ ∫ ω, L θ (δ ω) ∂(P θ)) ∧
      ∫ ω, L θ₀ (δ_RB ω) ∂(P θ₀) < ∫ ω, L θ₀ (δ ω) ∂(P θ₀) := by
  have h := Statistics.Estim.rao_blackwell_strict_convex_loss (γ := fun _ ↦ (0 : ℝ))
    hT hL hδ hLδ hLrb hrb.2
  simp only [Statistics.Estim.estimatorRisk_apply] at h; exact ⟨h.2.1, h.2.2 θ₀ hne⟩

/-- **Rao–Blackwell Quadratic Risk Pythagorean Decomposition**: for any square-integrable real
estimator `δ`, `∫ (δ - γ θ)^2 = ∫ (δ_RB - γ θ)^2 + ∫ (δ - δ_RB)^2` under `P θ`. -/
theorem raoBlackwell_quadraticRisk_pythagorean {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T) (γ : Θ → ℝ) {δ δ_RB : Ω → ℝ} (hδ : ∀ θ, MemLp δ 2 (P θ))
    (hrb : IsSufficientConditionalVersion P T δ δ_RB) (θ : Θ) :
    ∫ ω, (δ ω - γ θ) ^ 2 ∂(P θ) =
      ∫ ω, (δ_RB ω - γ θ) ^ 2 ∂(P θ) + ∫ ω, (δ ω - δ_RB ω) ^ 2 ∂(P θ) := by
  have hpyth := ProbabilityTheory.integral_norm_sub_sq_eq_add_condExp hT.comap_le (hδ θ) (γ θ)
  simp only [Real.norm_eq_abs, sq_abs] at hpyth
  have h1 : ∫ ω, (δ_RB ω - γ θ) ^ 2 ∂(P θ) =
      ∫ ω, ((P θ)[δ | MeasurableSpace.comap T mS] ω - γ θ) ^ 2 ∂(P θ) :=
    integral_congr_ae (by filter_upwards [hrb.2 θ] with ω hω; rw [hω])
  have h2 : ∫ ω, (δ ω - δ_RB ω) ^ 2 ∂(P θ) =
      ∫ ω, (δ ω - (P θ)[δ | MeasurableSpace.comap T mS] ω) ^ 2 ∂(P θ) :=
    integral_congr_ae (by filter_upwards [hrb.2 θ] with ω hω; rw [hω])
  rw [h1, h2]; exact hpyth

/-- Strict quadratic MSE reduction holds at `θ` if and only if `¬ (δ =ᵐ[P θ] δ_RB)`. -/
theorem raoBlackwell_quadraticRisk_lt_iff {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T) (γ : Θ → ℝ) {δ δ_RB : Ω → ℝ} (hδ : ∀ θ, MemLp δ 2 (P θ))
    (hrb : IsSufficientConditionalVersion P T δ δ_RB) (θ : Θ) :
    ∫ ω, (δ_RB ω - γ θ) ^ 2 ∂(P θ) < ∫ ω, (δ ω - γ θ) ^ 2 ∂(P θ) ↔
      ¬ (δ =ᵐ[P θ] δ_RB) := by
  have hiff := ProbabilityTheory.integral_norm_condExp_sub_sq_eq_iff hT.comap_le (hδ θ) (γ θ)
  have hle := ProbabilityTheory.integral_norm_condExp_sub_sq_le hT.comap_le (hδ θ) (γ θ)
  simp only [Real.norm_eq_abs, sq_abs] at hiff hle
  have h1 : ∫ ω, (δ_RB ω - γ θ) ^ 2 ∂(P θ) =
      ∫ ω, ((P θ)[δ | MeasurableSpace.comap T mS] ω - γ θ) ^ 2 ∂(P θ) :=
    integral_congr_ae (by filter_upwards [hrb.2 θ] with ω hω; rw [hω])
  rw [h1]
  have hae_iff : (δ =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) ↔ δ =ᵐ[P θ] δ_RB :=
    ⟨fun h ↦ h.trans (hrb.2 θ).symm, fun h ↦ h.trans (hrb.2 θ)⟩
  rw [← hae_iff, ← hiff]; exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne hle hne⟩

end RaoBlackwell

/-! ### 5. Stein's Identity and James–Stein Dominance in Every Dimension `d ≥ 3` -/

section JamesStein

variable {ι : Type*} [Fintype ι]

/-- Parametric James–Stein shrinkage estimator on `EuclideanSpace ℝ ι` with shrinkage constant
`c : ℝ`, given by `(1 - c / ‖y‖ ^ 2) • y` (totalized to `0` at `y = 0`). -/
noncomputable def jamesSteinEstimatorShrink (c : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := (1 - c / ‖y‖ ^ 2) • y

/-- Definitional unfolding of `jamesSteinEstimatorShrink`. -/
theorem jamesSteinEstimatorShrink_def (c : ℝ) :
    jamesSteinEstimatorShrink c = fun y : EuclideanSpace ℝ ι ↦ (1 - c / ‖y‖ ^ 2) • y := by rfl

/-- Coordinatewise evaluation of `jamesSteinEstimatorShrink`. -/
@[simp, grind =]
theorem jamesSteinEstimatorShrink_apply (c : ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    jamesSteinEstimatorShrink c y i = (1 - c / ‖y‖ ^ 2) * y i := by rfl

/-- At the origin `y = 0`, `jamesSteinEstimatorShrink` vanishes. -/
@[simp, grind =]
theorem jamesSteinEstimatorShrink_zero (c : ℝ) :
    jamesSteinEstimatorShrink c (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [jamesSteinEstimatorShrink_def]

/-- Odd symmetry of `jamesSteinEstimatorShrink`. -/
@[simp, grind =]
theorem jamesSteinEstimatorShrink_neg (c : ℝ) (y : EuclideanSpace ℝ ι) :
    jamesSteinEstimatorShrink c (-y) = -jamesSteinEstimatorShrink c y := by
  simp [jamesSteinEstimatorShrink_def]

/-- At `c = 0`, `jamesSteinEstimatorShrink` reduces to the maximum-likelihood estimator `y`. -/
@[simp, grind =]
theorem jamesSteinEstimatorShrink_zero_const (y : EuclideanSpace ℝ ι) :
    jamesSteinEstimatorShrink 0 y = y := by simp [jamesSteinEstimatorShrink_def]

/-- Difference-from-observation representation of `jamesSteinEstimatorShrink`. -/
theorem jamesSteinEstimatorShrink_eq_sub (c : ℝ) (y : EuclideanSpace ℝ ι) :
    jamesSteinEstimatorShrink c y = y - (c / ‖y‖ ^ 2) • y := by
  change (1 - c / ‖y‖ ^ 2) • y = y - (c / ‖y‖ ^ 2) • y; rw [sub_smul, one_smul]

/-- Borel measurability of `jamesSteinEstimatorShrink c`. -/
@[fun_prop]
theorem measurable_jamesSteinEstimatorShrink (c : ℝ) :
    Measurable (jamesSteinEstimatorShrink c : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  rw [jamesSteinEstimatorShrink_def]; fun_prop

/-- The optimal James–Stein shrinkage estimator on `EuclideanSpace ℝ ι`, using shrinkage constant
`c = (Fintype.card ι : ℝ) - 2`. -/
noncomputable def jamesSteinOptimal (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  jamesSteinEstimatorShrink ((Fintype.card ι : ℝ) - 2) y

/-- Definitional unfolding of `jamesSteinOptimal`. -/
theorem jamesSteinOptimal_def :
    jamesSteinOptimal = fun y : EuclideanSpace ℝ ι ↦
      jamesSteinEstimatorShrink ((Fintype.card ι : ℝ) - 2) y := by rfl

/-- Coordinatewise evaluation of `jamesSteinOptimal`. -/
@[simp, grind =]
theorem jamesSteinOptimal_apply (y : EuclideanSpace ℝ ι) (i : ι) :
    jamesSteinOptimal y i = (1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) * y i := by
  rw [jamesSteinOptimal_def, jamesSteinEstimatorShrink_apply]

/-- At the origin `y = 0`, `jamesSteinOptimal` vanishes. -/
@[simp, grind =]
theorem jamesSteinOptimal_zero : jamesSteinOptimal (0 : EuclideanSpace ℝ ι) = 0 := by
  rw [jamesSteinOptimal_def]; exact jamesSteinEstimatorShrink_zero _

/-- Odd symmetry of `jamesSteinOptimal`. -/
@[simp, grind =]
theorem jamesSteinOptimal_neg (y : EuclideanSpace ℝ ι) :
    jamesSteinOptimal (-y) = -jamesSteinOptimal y := by
  rw [jamesSteinOptimal_def]; exact jamesSteinEstimatorShrink_neg _ y

/-- Borel measurability of `jamesSteinOptimal`. -/
@[fun_prop]
theorem measurable_jamesSteinOptimal :
    Measurable (jamesSteinOptimal : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  rw [jamesSteinOptimal_def]; fun_prop

/-- **Coordinatewise Gaussian integration by parts (Stein's Identity)** on
`multivariateGaussian μ 1`: for any globally differentiable `f : EuclideanSpace ℝ ι → ℝ` whose
centered coordinate product and partial derivative in direction `EuclideanSpace.single i 1` are
integrable,
`∫ y, (y i - μ i) * f y ∂(multivariateGaussian μ 1) =
  ∫ y, fderiv ℝ f y (EuclideanSpace.single i 1) ∂(multivariateGaussian μ 1)`. -/
theorem steinIdentity_gaussian [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (i : ι) (hf : Differentiable ℝ f)
    (hxf : Integrable (fun y ↦ (y i - μ i) * f y) (multivariateGaussian μ 1))
    (hdf : Integrable (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1))
      (multivariateGaussian μ 1)) :
    ∫ y, (y i - μ i) * f y ∂(multivariateGaussian μ 1) =
      ∫ y, fderiv ℝ f y (EuclideanSpace.single i 1) ∂(multivariateGaussian μ 1) :=
  PaperLib.ProbabilityTheory.integral_sub_mul_eq_integral_fderiv_multivariateGaussian
    μ f i hf hxf hdf

/-- **Exact risk of the Gaussian MLE**: under `multivariateGaussian μ 1`, the mean-squared error of
the observation vector `y` equals the dimension `(Fintype.card ι : ℝ)`. -/
theorem gaussianMLE_risk_eq_dim [DecidableEq ι] (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) =
      (Fintype.card ι : ℝ) := by
  let γμ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ 1
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    γμ IsGaussian.memLp_two_id μ
  rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    covMatrix_multivariateGaussian μ Matrix.PosSemidef.one, Matrix.trace_one] at hcov
  exact hcov

/-- **Exact Stein risk identity for the general shrinkage family `jamesSteinEstimatorShrink c`**:
for `3 ≤ Fintype.card ι` and any real shrinkage constant `c : ℝ`,
`∫ y, ‖jamesSteinEstimatorShrink c y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) =
  (Fintype.card ι : ℝ) -
    (2 * c * ((Fintype.card ι : ℝ) - 2) - c ^ 2) *
      ∫ y, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1)`. -/
theorem jamesSteinShrink_exactRisk_identity [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) (c : ℝ) (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimatorShrink c y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) =
      (Fintype.card ι : ℝ) -
        (2 * c * ((Fintype.card ι : ℝ) - 2) - c ^ 2) *
          ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1) := by
  let γμ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ 1
  let d : ℝ := (Fintype.card ι : ℝ)
  let c₀ : ℝ := d - 2
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hcard
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hexpand (a : ℝ) (y : EuclideanSpace ℝ ι) :
      ‖jamesSteinEstimatorShrink a y - μ‖ ^ 2 =
        ‖y - μ‖ ^ 2 - 2 * a * ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫ + a ^ 2 * (‖y‖ ^ 2)⁻¹ := by
    rw [jamesSteinEstimatorShrink_eq_sub, sub_right_comm, norm_sub_sq_real]
    have hinner : ⟪y - μ, (a / ‖y‖ ^ 2) • y⟫ = a * ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫ := by
      rw [real_inner_smul_right, real_inner_smul_right, div_eq_mul_inv]; ring
    have hsq : ‖(a / ‖y‖ ^ 2) • y‖ ^ 2 = a ^ 2 * (‖y‖ ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      by_cases hy : y = 0
      · simp [hy]
      · have hn2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
        field_simp [hn2]
    rw [hinner, hsq]; ring
  have hml_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2) γμ :=
    (memLp_two_iff_integrable_sq_norm
      (IsGaussian.memLp_two_id.sub (memLp_const μ)).aestronglyMeasurable).1
      (IsGaussian.memLp_two_id.sub (memLp_const μ))
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ (‖y‖ ^ 2)⁻¹) γμ :=
    PaperLib.ProbabilityTheory.integrable_inv_norm_sq_multivariateGaussian hcard μ
  have hjs₀_mem : MemLp (fun y : EuclideanSpace ℝ ι ↦ jamesSteinEstimatorShrink c₀ y - μ) 2 γμ :=
    (PaperLib.ProbabilityTheory.memLp_two_jamesSteinEstimator_multivariateGaussian hcard μ).sub
      (memLp_const μ)
  have hjs₀_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
      ‖jamesSteinEstimatorShrink c₀ y - μ‖ ^ 2) γμ :=
    (memLp_two_iff_integrable_sq_norm hjs₀_mem.aestronglyMeasurable).1 hjs₀_mem
  have hcross_eq : (fun y : EuclideanSpace ℝ ι ↦ ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫) =
      fun y : EuclideanSpace ℝ ι ↦ (2 * c₀)⁻¹ *
        (‖y - μ‖ ^ 2 + c₀ ^ 2 * (‖y‖ ^ 2)⁻¹ - ‖jamesSteinEstimatorShrink c₀ y - μ‖ ^ 2) := by
    funext y
    have h := hexpand c₀ y
    have h2c₀ : 2 * c₀ ≠ 0 := mul_ne_zero two_ne_zero hc₀_pos.ne'
    calc ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫
        = (2 * c₀)⁻¹ * (2 * c₀ * ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫) := by field_simp [h2c₀]
      _ = (2 * c₀)⁻¹ *
            (‖y - μ‖ ^ 2 + c₀ ^ 2 * (‖y‖ ^ 2)⁻¹ - ‖jamesSteinEstimatorShrink c₀ y - μ‖ ^ 2) := by
          congr 1; linarith
  have hcross_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫) γμ := by
    rw [hcross_eq]
    exact ((hml_int.add (hinv_int.const_mul (c₀ ^ 2))).sub hjs₀_int).const_mul (2 * c₀)⁻¹
  have hint_expand (a : ℝ) :
      ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimatorShrink a y - μ‖ ^ 2 ∂γμ =
        d - 2 * a * (∫ y : EuclideanSpace ℝ ι, ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫ ∂γμ) +
          a ^ 2 * (∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂γμ) := by
    simp_rw [hexpand a]
    rw [integral_add (f := fun y ↦ ‖y - μ‖ ^ 2 - 2 * a * ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫)
        (g := fun y ↦ a ^ 2 * (‖y‖ ^ 2)⁻¹)
        (hml_int.sub (hcross_int.const_mul (2 * a))) (hinv_int.const_mul (a ^ 2)),
      integral_sub (f := fun y ↦ ‖y - μ‖ ^ 2) (g := fun y ↦ 2 * a * ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫)
        hml_int (hcross_int.const_mul (2 * a)),
      integral_const_mul, integral_const_mul, gaussianMLE_risk_eq_dim μ]
  have hopt := PaperLib.ProbabilityTheory.stein_risk_identity_jamesStein hcard μ
  change ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimatorShrink c₀ y - μ‖ ^ 2 ∂γμ =
    d - c₀ ^ 2 * ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂γμ at hopt
  have hcross_val : ∫ y : EuclideanSpace ℝ ι, ⟪y - μ, (‖y‖ ^ 2)⁻¹ • y⟫ ∂γμ =
      c₀ * ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂γμ := by
    have h0 := hint_expand c₀; rw [hopt] at h0
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc₀_pos.ne') (by linarith)
  rw [hint_expand c, hcross_val]; dsimp only [d, c₀]; ring

private lemma inv_norm_sq_multivariateGaussian_pos [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) :
    0 < ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1) := by
  have hstein := PaperLib.ProbabilityTheory.stein_risk_identity_jamesStein hcard μ
  have hlt := PaperLib.ProbabilityTheory.jamesStein_mse_lt_ml hcard μ
  have hd3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hc2_pos : 0 < ((Fintype.card ι : ℝ) - 2) ^ 2 := pow_pos (by linarith) 2
  exact (mul_pos_iff_of_pos_left hc2_pos).mp (by linarith)

/-- **Strict dominance across the entire Stein shrinkage interval**: for `3 ≤ Fintype.card ι`
and any shrinkage constant `0 < c < 2 * ((Fintype.card ι : ℝ) - 2)`, `jamesSteinEstimatorShrink c`
strictly dominates the Gaussian MLE at every mean `μ : EuclideanSpace ℝ ι`. -/
theorem jamesSteinShrink_dominates_mle_of_mem_Ioo [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {c : ℝ}
    (hc : c ∈ Set.Ioo 0 (2 * ((Fintype.card ι : ℝ) - 2)))
    (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimatorShrink c y - μ‖ ^ 2
        ∂(multivariateGaussian μ 1) <
      ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) := by
  rw [jamesSteinShrink_exactRisk_identity hcard c μ, gaussianMLE_risk_eq_dim μ]
  have hpoly : 0 < 2 * c * ((Fintype.card ι : ℝ) - 2) - c ^ 2 := by
    rw [show 2 * c * ((Fintype.card ι : ℝ) - 2) - c ^ 2 =
      c * (2 * ((Fintype.card ι : ℝ) - 2) - c) by ring]
    exact mul_pos hc.1 (sub_pos.mpr hc.2)
  linarith [mul_pos hpoly (inv_norm_sq_multivariateGaussian_pos hcard μ)]

/-- **James–Stein Dominance Theorem (`d ≥ 3`)**: for every finite index type `ι` with
`3 ≤ Fintype.card ι` and every mean vector `μ : EuclideanSpace ℝ ι`, the optimal James–Stein
shrinkage estimator strictly dominates the Gaussian maximum-likelihood estimator in mean-squared
error. -/
theorem jamesStein_dominates_mle_dimGeThree [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinOptimal y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) <
      ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) := by
  rw [gaussianMLE_risk_eq_dim μ]
  exact PaperLib.ProbabilityTheory.jamesStein_mse_lt_ml hcard μ

/-- Explicit `Fin d` corollary of `jamesStein_dominates_mle_dimGeThree` for every `3 ≤ d`. -/
theorem jamesStein_dominates_mle_fin {d : ℕ} (hd : 3 ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), ‖jamesSteinOptimal y - μ‖ ^ 2
        ∂(multivariateGaussian μ 1) <
      ∫ y : EuclideanSpace ℝ (Fin d), ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) :=
  jamesStein_dominates_mle_dimGeThree (ι := Fin d) (by simpa using hd) μ

end JamesStein

/-! ### 6. Non-Vacuity and Negative Sharpness Witnesses -/

section Witnesses

/-- Sampling kernel on `Bool → Bool` for binary hypothesis testing:
`P(X = θ ∣ θ) = 3 / 4` and `P(X ≠ θ ∣ θ) = 1 / 4`. -/
noncomputable def binaryTestingModel : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun θ ↦
    if θ = false then
      (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
    else
      (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true

private lemma ennreal_three_quarter_add_quarter : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num, ENNReal.div_self (by norm_num)
    (by norm_num)]

/-- `binaryTestingModel` is a Markov kernel. -/
theorem isMarkovKernel_binaryTestingModel : IsMarkovKernel binaryTestingModel where
  isProbabilityMeasure θ := ⟨by
    change (if θ = false then (3 / 4 : ℝ≥0∞) • Measure.dirac false +
        (1 / 4 : ℝ≥0∞) • Measure.dirac true else (1 / 4 : ℝ≥0∞) • Measure.dirac false +
        (3 / 4 : ℝ≥0∞) • Measure.dirac true) Set.univ = 1
    cases θ <;> simp only [ite_true, Bool.true_eq_false, ite_false, add_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one]
    · exact ennreal_three_quarter_add_quarter
    · rw [add_comm]; exact ennreal_three_quarter_add_quarter⟩

/-- 2-state, 2-observation, 2-action binary hypothesis testing decision problem with 0-1 loss
`ℓ(θ, a) = if θ = a then 0 else 1`. -/
noncomputable def binaryTestingProblem : StatisticalDecisionProblem Bool Bool Bool where
  model := binaryTestingModel
  isMarkov := isMarkovKernel_binaryTestingModel
  loss θ a := if θ = a then 0 else 1

/-- Uniform prior `(1 / 2) δ_false + (1 / 2) δ_true` on `Bool`. -/
noncomputable def binaryTestingUniformPrior : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- `binaryTestingUniformPrior` is a probability measure. -/
theorem isProbabilityMeasure_binaryTestingUniformPrior :
    IsProbabilityMeasure binaryTestingUniformPrior := ⟨by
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
  rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma bayesRisk_binaryTesting_eval (δ : Kernel Bool Bool) :
    bayesRisk binaryTestingProblem binaryTestingUniformPrior δ = (1 / 8 : ℝ≥0∞) *
      (3 * δ false {true} + δ true {true} + δ false {false} + 3 * δ true {false}) := by
  rw [bayesRisk_apply, binaryTestingUniformPrior, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, frequentistRisk_binaryTesting_eval,
    frequentistRisk_binaryTesting_eval]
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

private lemma bayesRisk_binaryTesting_ge (δ : Kernel Bool Bool) [IsMarkovKernel δ] :
    (1 / 4 : ℝ≥0∞) ≤ bayesRisk binaryTestingProblem binaryTestingUniformPrior δ := by
  rw [bayesRisk_binaryTesting_eval]
  have hf := bool_prob_sum_one (δ false); have ht := bool_prob_sum_one (δ true)
  have hbound : (2 : ℝ≥0∞) ≤
      3 * δ false {true} + δ true {true} + δ false {false} + 3 * δ true {false} := by
    calc (2 : ℝ≥0∞) = (δ false {false} + δ false {true}) + (δ true {false} + δ true {true}) := by
          rw [hf, ht, one_add_one_eq_two]
      _ ≤ (δ false {false} + 3 * δ false {true}) + (3 * δ true {false} + δ true {true}) :=
          add_le_add (add_le_add le_rfl (le_trans (one_mul _).ge (mul_le_mul_left (by norm_num) _)))
            (add_le_add (le_trans (one_mul _).ge (mul_le_mul_left (by norm_num) _)) le_rfl)
      _ = 3 * δ false {true} + δ true {true} + δ false {false} + 3 * δ true {false} := by ring
  simpa only [one_div, ennreal_eight_inv_mul_two] using mul_le_mul_right hbound (8 : ℝ≥0∞)⁻¹

private lemma bayesRisk_binaryTesting_id :
    bayesRisk binaryTestingProblem binaryTestingUniformPrior (Kernel.id : Kernel Bool Bool) =
      1 / 4 := by
  rw [bayesRisk_binaryTesting_eval]
  simp only [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.mem_singleton_iff, Bool.false_eq_true, Bool.true_eq_false, Set.indicator_of_mem,
    Set.indicator_of_notMem, not_false_eq_true, mul_zero, add_zero, zero_add, Pi.one_apply,
    one_add_one_eq_two, one_div, ennreal_eight_inv_mul_two]

/-- **Positive Witness (Unique Bayes & Admissibility)**: on `binaryTestingProblem`, the
maximum-likelihood rule `Kernel.id` is the unique Bayes rule under `binaryTestingUniformPrior` and
is admissible. -/
private theorem binaryTesting_uniqueBayes_admissible_witness :
    IsBayesRule binaryTestingProblem binaryTestingUniformPrior Kernel.id ∧
      (∀ δ' : Kernel Bool Bool, IsBayesRule binaryTestingProblem binaryTestingUniformPrior δ' →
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
    rw [← mul_assoc, show (8 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 from by
        rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_mul, show (8 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 2 from by
        rw [one_div, show (8 : ℝ≥0∞) = 2 * 4 by norm_num, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]] at hmul
    have hrew : 3 * δ' false {true} + δ' true {true} + δ' false {false} + 3 * δ' true {false} =
        (δ' false {false} + δ' false {true}) + (δ' true {false} + δ' true {true}) +
          (2 * δ' false {true} + 2 * δ' true {false}) := by ring
    rw [hrew, hf, ht, one_add_one_eq_two] at hmul
    have hsum0 : 2 * δ' false {true} + 2 * δ' true {false} = 0 :=
      (ENNReal.add_right_inj (a := (2 : ℝ≥0∞)) (by norm_num)).mp (by simpa [add_zero] using hmul)
    have hft0 : δ' false {true} = 0 :=
      (mul_eq_zero.mp (le_antisymm (le_self_add.trans_eq hsum0) bot_le)).resolve_left (by norm_num)
    have htf0 : δ' true {false} = 0 :=
      (mul_eq_zero.mp (le_antisymm (le_add_self.trans_eq hsum0) bot_le)).resolve_left (by norm_num)
    have hff1 : δ' false {false} = 1 := by simpa [hft0] using hf
    have htt1 : δ' true {true} = 1 := by simpa [htf0] using ht
    rw [frequentistRisk_binaryTesting_eval, frequentistRisk_binaryTesting_id]
    cases θ <;> simp [hft0, htf0, hff1, htt1]
  exact ⟨hid, hunique, uniqueBayesRule_isAdmissible binaryTestingProblem _ Kernel.id hid hunique⟩

/-- **Positive Witness (Equalizer & Minimaxity)**: on `binaryTestingProblem`, `Kernel.id` is an
equalizer minimax rule with constant risk `1 / 4`, `binaryTestingUniformPrior` is least
favorable, and `minimaxRisk binaryTestingProblem = 1 / 4`. -/
private theorem binaryTesting_equalizer_minimax_witness :
    IsEqualizerRule binaryTestingProblem Kernel.id ∧ IsMinimax binaryTestingProblem Kernel.id ∧
      IsLeastFavorablePrior binaryTestingProblem binaryTestingUniformPrior ∧
      minimaxRisk binaryTestingProblem = 1 / 4 := by
  have : IsProbabilityMeasure binaryTestingUniformPrior :=
    isProbabilityMeasure_binaryTestingUniformPrior
  have heq : IsEqualizerRule binaryTestingProblem Kernel.id :=
    ⟨1 / 4, frequentistRisk_binaryTesting_id⟩
  have hres := leastFavorablePrior_equalizer_isMinimax binaryTestingProblem _ Kernel.id
    binaryTesting_uniqueBayes_admissible_witness.1 heq
  have hmax : maxRisk binaryTestingProblem Kernel.id = 1 / 4 := by
    rw [maxRisk_def]; simp_rw [frequentistRisk_binaryTesting_id]; exact iSup_const
  exact ⟨heq, hres.1, hres.2.1, hres.1.2.symm.trans hmax⟩

/-- **Negative Witness (Strictly Dominated Inadmissible Rule)**: on `binaryTestingProblem`, the
randomized coin-flip rule `Kernel.const Bool binaryTestingUniformPrior` has constant risk `1 / 2`,
is strictly dominated by `Kernel.id`, and is therefore inadmissible. -/
private theorem binaryTesting_inadmissible_witness :
    let δFlip : Kernel Bool Bool := Kernel.const Bool binaryTestingUniformPrior
    IsMarkovKernel δFlip ∧ StrictlyDominates binaryTestingProblem Kernel.id δFlip ∧
      ¬ IsAdmissible binaryTestingProblem δFlip := by
  have : IsProbabilityMeasure binaryTestingUniformPrior :=
    isProbabilityMeasure_binaryTestingUniformPrior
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

/-- **Positive Witness (`d = 3` James–Stein Origin Risk)**: in dimension `d = 3` at `μ = 0`,
`EuclideanSpace ℝ (Fin 3)` is nontrivial, the James–Stein estimator has exact MSE `2`, the
maximum-likelihood estimator has exact MSE `3`, and `2 < 3`. -/
private theorem jamesStein_fin3_origin_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 3)) ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), ‖jamesSteinOptimal y - 0‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 2) ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), ‖y - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 3) ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), ‖jamesSteinOptimal y - 0‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) <
        ∫ y : EuclideanSpace ℝ (Fin 3), ‖y - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  have hmle := gaussianMLE_risk_eq_dim (ι := Fin 3) 0
  have hlt := PaperLib.ProbabilityTheory.jamesStein_mse_lt_ml (ι := Fin 3) (by simp) 0
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hmle hlt
  refine ⟨inferInstance, ?_, hmle, ?_⟩
  · simp only [sub_zero]
    exact PaperLib.ProbabilityTheory.integral_norm_sq_jamesSteinEstimator_zero
      (ι := Fin 3) (by simp)
  · rw [hmle]; exact hlt

/-- **Negative Sharpness Witness (Shrinkage Range Upper Threshold)**: for `3 ≤ Fintype.card ι`,
at the upper endpoint `c = 2 * ((Fintype.card ι : ℝ) - 2)` the shrinkage estimator has exact risk
equal to the MLE (`Fintype.card ι`), and for `c = 3 * ((Fintype.card ι : ℝ) - 2)` its risk is
strictly greater than the MLE. -/
private theorem jamesSteinShrink_threshold_sharpness_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) :
    (∫ y : EuclideanSpace ℝ ι,
        ‖jamesSteinEstimatorShrink (2 * ((Fintype.card ι : ℝ) - 2)) y - μ‖ ^ 2
          ∂(multivariateGaussian μ 1) = (Fintype.card ι : ℝ)) ∧
      ((Fintype.card ι : ℝ) <
        ∫ y : EuclideanSpace ℝ ι,
          ‖jamesSteinEstimatorShrink (3 * ((Fintype.card ι : ℝ) - 2)) y - μ‖ ^ 2
            ∂(multivariateGaussian μ 1)) := by
  rw [jamesSteinShrink_exactRisk_identity hcard _ μ, jamesSteinShrink_exactRisk_identity hcard _ μ]
  have hpoly1 : 2 * (2 * ((Fintype.card ι : ℝ) - 2)) * ((Fintype.card ι : ℝ) - 2) -
      (2 * ((Fintype.card ι : ℝ) - 2)) ^ 2 = 0 := by ring
  have hpoly2 : 2 * (3 * ((Fintype.card ι : ℝ) - 2)) * ((Fintype.card ι : ℝ) - 2) -
      (3 * ((Fintype.card ι : ℝ) - 2)) ^ 2 = -(3 * ((Fintype.card ι : ℝ) - 2) ^ 2) := by ring
  rw [hpoly1, zero_mul, sub_zero, hpoly2]; refine ⟨rfl, ?_⟩
  have hd3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hc2_pos : 0 < ((Fintype.card ι : ℝ) - 2) ^ 2 := pow_pos (by linarith) 2
  have hinv_pos := inv_norm_sq_multivariateGaussian_pos hcard μ; nlinarith

/-- Success probability `1 / 3` (`false`) or `2 / 3` (`true`) for the 2-trial Bernoulli witness. -/
noncomputable def bernoulliPairProb (θ : Bool) : ℝ := if θ then 2 / 3 else 1 / 3

/-- Two-trial i.i.d. Bernoulli product measure on `Bool × Bool` with parameter
`bernoulliPairProb θ`. -/
noncomputable def bernoulliPairMeasure (θ : Bool) : Measure (Bool × Bool) :=
  let p : ℝ≥0∞ := if θ then 2 / 3 else 1 / 3
  let q : ℝ≥0∞ := if θ then 1 / 3 else 2 / 3
  (q * q) • Measure.dirac (false, false) + (p * q) • Measure.dirac (true, false) +
    (p * q) • Measure.dirac (false, true) + (p * p) • Measure.dirac (true, true)

/-- Sufficient total-success statistic on `Bool × Bool`. -/
def bernoulliPairSum (ω : Bool × Bool) : ℕ := (if ω.1 then 1 else 0) + (if ω.2 then 1 else 0)

/-- First-observation unbiased estimator `ω ↦ 1_{ω.1 = true}` on `Bool × Bool`. -/
def bernoulliPairFirst (ω : Bool × Bool) : ℝ := if ω.1 then 1 else 0

/-- Sample-mean Rao–Blackwellized estimator `(1_{ω.1} + 1_{ω.2}) / 2` on `Bool × Bool`. -/
noncomputable def bernoulliPairMean (ω : Bool × Bool) : ℝ :=
  ((if ω.1 then (1 : ℝ) else 0) + (if ω.2 then 1 else 0)) / 2

private lemma isProbabilityMeasure_bernoulliPairMeasure (θ : Bool) :
    IsProbabilityMeasure (bernoulliPairMeasure θ) := ⟨by
  have h1 : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hsum : ∀ p q : ℝ≥0∞, p + q = 1 → q * q + p * q + p * q + p * p = 1 := fun p q h ↦ by
    calc q * q + p * q + p * q + p * p = (p + q) * (p + q) := by ring
      _ = 1 := by rw [h, mul_one]
  cases θ <;> simp only [bernoulliPairMeasure, ite_true, Bool.false_eq_true, add_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  · exact hsum (1 / 3) (2 / 3) (add_comm (2 / 3 : ℝ≥0∞) (1 / 3) ▸ h1)
  · exact hsum (2 / 3) (1 / 3) h1⟩

private lemma bernoulliPair_not_ae_eq (θ : Bool) :
    ¬ (bernoulliPairFirst =ᵐ[bernoulliPairMeasure θ] bernoulliPairMean) := by
  intro hae
  have hmem : (true, false) ∈ {ω : Bool × Bool | bernoulliPairFirst ω ≠ bernoulliPairMean ω} := by
    simp [bernoulliPairFirst, bernoulliPairMean]
  have h0 : bernoulliPairMeasure θ {(true, false)} = 0 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq (ae_iff.mp hae)) bot_le
  have hpos : (0 : ℝ≥0∞) < bernoulliPairMeasure θ {(true, false)} := by
    cases θ <;> simp only [bernoulliPairMeasure, ite_true, Bool.false_eq_true, add_apply,
      smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Set.indicator_of_notMem, Prod.mk.injEq, Bool.true_eq_false,
      and_self, and_false, false_and, not_false_eq_true, Pi.one_apply, smul_eq_mul, mul_one,
      mul_zero, zero_add, add_zero] <;> exact ENNReal.mul_pos (by norm_num) (by norm_num)
  exact hpos.ne' h0

/-- **Positive Witness (Rao–Blackwell Sufficiency & Strict MSE Reduction)**: on the 2-trial
Bernoulli family `bernoulliPairMeasure`, `bernoulliPairMean` is an `IsSufficientConditionalVersion`
of `bernoulliPairFirst` given `bernoulliPairSum`, preserves unbiasedness for `bernoulliPairProb`,
and strictly reduces quadratic MSE at every `θ : Bool`. -/
private theorem bernoulliPair_raoBlackwell_witness :
    IsSufficientConditionalVersion bernoulliPairMeasure bernoulliPairSum
        bernoulliPairFirst bernoulliPairMean ∧
      (∀ θ : Bool, ∫ ω, bernoulliPairMean ω ∂(bernoulliPairMeasure θ) = bernoulliPairProb θ ∧
        ∫ ω, (bernoulliPairMean ω - bernoulliPairProb θ) ^ 2 ∂(bernoulliPairMeasure θ) <
          ∫ ω, (bernoulliPairFirst ω - bernoulliPairProb θ) ^ 2 ∂(bernoulliPairMeasure θ)) := by
  have : ∀ θ, IsProbabilityMeasure (bernoulliPairMeasure θ) :=
    isProbabilityMeasure_bernoulliPairMeasure
  have hT : Measurable bernoulliPairSum := Measurable.of_discrete
  have : ∀ θ, SigmaFinite ((bernoulliPairMeasure θ).trim hT.comap_le) := fun _ ↦ inferInstance
  have hsm : StronglyMeasurable[MeasurableSpace.comap bernoulliPairSum inferInstance]
      bernoulliPairMean := by
    have hcomp : bernoulliPairMean = (fun k : ℕ ↦ (k : ℝ) / 2) ∘ bernoulliPairSum := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [bernoulliPairMean, bernoulliPairSum]
    rw [hcomp]
    exact (Measurable.of_discrete.comp (comap_measurable bernoulliPairSum)).stronglyMeasurable
  have hrb : IsSufficientConditionalVersion bernoulliPairMeasure bernoulliPairSum
      bernoulliPairFirst bernoulliPairMean := by
    refine ⟨Measurable.of_discrete, fun θ ↦ ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      hsm.aestronglyMeasurable⟩
    rintro s ⟨t, -, rfl⟩ _
    have hint (f : Bool × Bool → ℝ) : ∫ ω in bernoulliPairSum ⁻¹' t, f ω ∂(bernoulliPairMeasure θ) =
        ∑ ω : Bool × Bool, ((bernoulliPairMeasure θ).restrict (bernoulliPairSum ⁻¹' t)).real {ω} *
          f ω := by
      simpa [smul_eq_mul] using
        integral_fintype (Integrable.of_finite (f := f) (μ := (bernoulliPairMeasure θ).restrict _))
    rw [hint, hint]
    have hpair : ((bernoulliPairMeasure θ).restrict (bernoulliPairSum ⁻¹' t)).real {(true, false)} =
        ((bernoulliPairMeasure θ).restrict (bernoulliPairSum ⁻¹' t)).real {(false, true)} := by
      simp only [Measure.real, Measure.restrict_apply (measurableSet_singleton _)]
      by_cases h1 : (1 : ℕ) ∈ t
      · rw [Set.singleton_inter_of_mem (show (true, false) ∈ bernoulliPairSum ⁻¹' t from h1),
          Set.singleton_inter_of_mem (show (false, true) ∈ bernoulliPairSum ⁻¹' t from h1)]
        cases θ <;> simp [bernoulliPairMeasure]
      · rw [Set.singleton_inter_of_notMem (show (true, false) ∉ bernoulliPairSum ⁻¹' t from h1),
          Set.singleton_inter_of_notMem (show (false, true) ∉ bernoulliPairSum ⁻¹' t from h1)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, bernoulliPairFirst, bernoulliPairMean, ite_true, hpair]; ring
  refine ⟨hrb, fun θ ↦ ?_⟩
  have hunb : ∀ θ', ∫ ω, bernoulliPairFirst ω ∂(bernoulliPairMeasure θ') =
      bernoulliPairProb θ' := fun θ' ↦ by
    rw [show ∫ ω, bernoulliPairFirst ω ∂(bernoulliPairMeasure θ') =
      ∑ ω : Bool × Bool, (bernoulliPairMeasure θ').real {ω} * bernoulliPairFirst ω by
        simpa [smul_eq_mul] using integral_fintype (Integrable.of_finite (f := bernoulliPairFirst)),
      Fintype.sum_prod_type]
    cases θ' <;> simp [bernoulliPairFirst, bernoulliPairProb, bernoulliPairMeasure,
      Measure.real] <;> norm_num
  exact ⟨raoBlackwell_preserves_unbiasedness hT bernoulliPairProb hunb hrb θ,
    (raoBlackwell_quadraticRisk_lt_iff hT bernoulliPairProb (fun _ ↦ MemLp.of_discrete) hrb θ).mpr
      (bernoulliPair_not_ae_eq θ)⟩

/-- **Negative Witness (Non-Sufficiency)**: `bernoulliPairFirst` is not its own
`IsSufficientConditionalVersion` with respect to `bernoulliPairSum` under
`bernoulliPairMeasure`. -/
theorem bernoulliPair_not_sufficientConditionalVersion_self :
    ¬ IsSufficientConditionalVersion bernoulliPairMeasure bernoulliPairSum
        bernoulliPairFirst bernoulliPairFirst := fun hself ↦
  bernoulliPair_not_ae_eq false
    ((hself.2 false).trans (bernoulliPair_raoBlackwell_witness.1.2 false).symm)

end Witnesses

end PaperLib.Statistics.DecisionTheory.MinimaxBayesAdmissible
