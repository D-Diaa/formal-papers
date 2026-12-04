module

public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Probability.Decision.BayesEstimator

/-!
# Statistical Risk Dominance, Admissibility, and Minimax Duality

Frequentist risk dominance, admissibility, equalizer rules, minimaxity, least favorable priors,
Bayes admissibility under risk-profile uniqueness and positive singleton prior weights,
saddle-point and limiting-Bayes minimax duality, and nontriviality witnesses on `Bool`.

## Main declarations

- `ProbabilityTheory.RiskDominates`, `ProbabilityTheory.StrictlyRiskDominates`,
  `ProbabilityTheory.IsAdmissibleEstimator`, `ProbabilityTheory.IsEqualizerEstimator`,
  `ProbabilityTheory.IsMinimaxEstimator`, `ProbabilityTheory.IsLeastFavorablePrior`: weak and
  strict frequentist risk dominance, admissible decision rules, equalizer rules, minimax decision
  rules, and least favorable priors.
- `ProbabilityTheory.RiskDominates.avgRisk_le`,
  `ProbabilityTheory.RiskDominates.iSup_estimatorRisk_le`,
  `ProbabilityTheory.RiskDominates.isBayesEstimator`,
  `ProbabilityTheory.RiskDominates.isMinimaxEstimator`: order calculus of risk dominance and
  transfer of Bayes and minimax optimality along weak risk dominance.
- `ProbabilityTheory.isAdmissibleEstimator_of_unique_bayes_risk`,
  `ProbabilityTheory.isAdmissibleEstimator_of_bayes_pos_singleton`: Bayes admissibility under
  risk-profile uniqueness and positive singleton prior weights.
- `ProbabilityTheory.minimaxRisk_eq_bayesRisk_of_iSup_estimatorRisk_le`,
  `ProbabilityTheory.iSup_estimatorRisk_eq_minimaxRisk_of_le_bayesRisk`,
  `ProbabilityTheory.isMinimaxEstimator_of_iSup_estimatorRisk_le_bayesRisk`,
  `ProbabilityTheory.isBayesEstimator_of_iSup_estimatorRisk_le_bayesRisk`,
  `ProbabilityTheory.isLeastFavorablePrior_of_iSup_estimatorRisk_le_bayesRisk`,
  `ProbabilityTheory.isMinimaxEstimator_of_bayes_equalizer`,
  `ProbabilityTheory.isLeastFavorablePrior_of_bayes_equalizer`,
  `ProbabilityTheory.isMinimaxEstimator_of_iSup_estimatorRisk_le_iSup_bayesRisk`,
  `ProbabilityTheory.minimaxRisk_eq_iSup_bayesRisk_of_iSup_estimatorRisk_le`,
  `ProbabilityTheory.isAdmissibleEstimator_of_unique_minimax_risk`: saddle-point minimax duality,
  Bayes equalizer minimaxity, limiting-Bayes minimaxity, and unique minimax admissibility.
- `ProbabilityTheory.exists_nontrivial_strictlyRiskDominates`,
  `ProbabilityTheory.exists_nontrivial_not_riskDominates`,
  `ProbabilityTheory.exists_nontrivial_isAdmissibleEstimator`,
  `ProbabilityTheory.exists_nontrivial_not_isAdmissibleEstimator`,
  `ProbabilityTheory.exists_nontrivial_isEqualizerEstimator`,
  `ProbabilityTheory.exists_nontrivial_not_isEqualizerEstimator`,
  `ProbabilityTheory.exists_nontrivial_isMinimaxEstimator`,
  `ProbabilityTheory.exists_nontrivial_not_isMinimaxEstimator`,
  `ProbabilityTheory.exists_nontrivial_isLeastFavorablePrior`,
  `ProbabilityTheory.exists_nontrivial_not_isLeastFavorablePrior`: positive and negative
  nontriviality witnesses on `Bool` for all risk-dominance, admissibility, equalizer, minimax, and
  least-favorable-prior predicates.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section DominanceAndAdmissibilityDefs

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- Weak frequentist risk dominance $\kappa_1 \preceq_R \kappa_2$: at every parameter $\theta$, the
parameter risk of $\kappa_1$ is at most that of $\kappa_2$. -/
def RiskDominates (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ₁ κ₂ : Kernel X Y) : Prop :=
  ∀ θ : Θ, estimatorRisk ℓ P κ₁ θ ≤ estimatorRisk ℓ P κ₂ θ

/-- Strict frequentist risk dominance $\kappa_1 \prec_R \kappa_2$: $\kappa_1$ weakly risk-dominates
$\kappa_2$ and achieves strictly smaller parameter risk at at least one parameter $\theta_0$. -/
def StrictlyRiskDominates (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ₁ κ₂ : Kernel X Y) : Prop :=
  RiskDominates ℓ P κ₁ κ₂ ∧ ∃ θ₀ : Θ, estimatorRisk ℓ P κ₁ θ₀ < estimatorRisk ℓ P κ₂ θ₀

/-- A decision rule $\kappa$ is admissible if it is a Markov kernel and no Markov kernel strictly
risk-dominates $\kappa$. -/
def IsAdmissibleEstimator (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) : Prop :=
  IsMarkovKernel κ ∧ ¬ ∃ κ' : Kernel X Y, IsMarkovKernel κ' ∧ StrictlyRiskDominates ℓ P κ' κ

/-- A kernel $\kappa$ is an equalizer rule if its parameter risk is constant across $\Theta$. -/
def IsEqualizerEstimator (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) : Prop :=
  ∃ c : ℝ≥0∞, ∀ θ : Θ, estimatorRisk ℓ P κ θ = c

/-- A decision rule $\kappa$ is minimax if it is a Markov kernel and its worst-case parameter risk
attains `ProbabilityTheory.minimaxRisk`. -/
def IsMinimaxEstimator (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) : Prop :=
  IsMarkovKernel κ ∧ (⨆ θ : Θ, estimatorRisk ℓ P κ θ) = minimaxRisk ℓ P

/-- A prior measure $\pi$ on $\Theta$ is least favorable if it is a probability measure maximizing
`ProbabilityTheory.bayesRisk` over all probability priors on $\Theta$. -/
def IsLeastFavorablePrior (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (π : Measure Θ) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ π' : Measure Θ, IsProbabilityMeasure π' → bayesRisk ℓ P π' ≤ bayesRisk ℓ P π

section BasicAPI

variable {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {κ κ₁ κ₂ κ₃ : Kernel X Y} {π : Measure Θ}

/-- Definitional unfolding of `ProbabilityTheory.RiskDominates`. -/
lemma riskDominates_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ₁ κ₂ : Kernel X Y) :
    RiskDominates ℓ P κ₁ κ₂ = ∀ θ : Θ, estimatorRisk ℓ P κ₁ θ ≤ estimatorRisk ℓ P κ₂ θ := by rfl

/-- Characterization of `ProbabilityTheory.RiskDominates` as pointwise inequality of estimator
risks across parameters `θ : Θ`. -/
@[grind =] lemma riskDominates_iff :
    RiskDominates ℓ P κ₁ κ₂ ↔ ∀ θ : Θ, estimatorRisk ℓ P κ₁ θ ≤ estimatorRisk ℓ P κ₂ θ := by rfl

/-- Weak risk dominance is reflexive. -/
@[simp] theorem riskDominates_refl (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) :
    RiskDominates ℓ P κ κ := fun _ ↦ le_rfl

/-- Under zero loss, every estimator kernel weakly risk-dominates every other. -/
@[simp] lemma riskDominates_zero_loss (P : Kernel Θ X) (κ₁ κ₂ : Kernel X Y) :
    RiskDominates 0 P κ₁ κ₂ := fun _ ↦ by simp

/-- Under the zero sampling kernel, every estimator kernel weakly risk-dominates every other. -/
@[simp] lemma riskDominates_zero_left (ℓ : Θ → Y → ℝ≥0∞) (κ₁ κ₂ : Kernel X Y) :
    RiskDominates ℓ 0 κ₁ κ₂ := fun _ ↦ by simp

/-- The zero estimator kernel weakly risk-dominates every estimator kernel. -/
@[simp] lemma riskDominates_zero_estimator (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X)
    (κ : Kernel X Y) : RiskDominates ℓ P 0 κ := fun _ ↦ by simp

/-- Weak risk dominance is transitive. -/
theorem RiskDominates.trans (h₁₂ : RiskDominates ℓ P κ₁ κ₂) (h₂₃ : RiskDominates ℓ P κ₂ κ₃) :
    RiskDominates ℓ P κ₁ κ₃ := fun θ ↦ (h₁₂ θ).trans (h₂₃ θ)

/-- Definitional unfolding of `ProbabilityTheory.StrictlyRiskDominates`. -/
lemma strictlyRiskDominates_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ₁ κ₂ : Kernel X Y) :
    StrictlyRiskDominates ℓ P κ₁ κ₂ =
      (RiskDominates ℓ P κ₁ κ₂ ∧
        ∃ θ₀ : Θ, estimatorRisk ℓ P κ₁ θ₀ < estimatorRisk ℓ P κ₂ θ₀) := by rfl

/-- Characterization of `ProbabilityTheory.StrictlyRiskDominates` as weak risk dominance together
with strict inequality at some parameter `θ₀ : Θ`. -/
@[grind =] lemma strictlyRiskDominates_iff :
    StrictlyRiskDominates ℓ P κ₁ κ₂ ↔
      RiskDominates ℓ P κ₁ κ₂ ∧
        ∃ θ₀ : Θ, estimatorRisk ℓ P κ₁ θ₀ < estimatorRisk ℓ P κ₂ θ₀ := by rfl

/-- Strict risk dominance implies weak risk dominance. -/
lemma StrictlyRiskDominates.riskDominates (h : StrictlyRiskDominates ℓ P κ₁ κ₂) :
    RiskDominates ℓ P κ₁ κ₂ := h.1

/-- Strict risk dominance yields a parameter `θ₀ : Θ` with strictly smaller estimator risk. -/
lemma StrictlyRiskDominates.exists_lt (h : StrictlyRiskDominates ℓ P κ₁ κ₂) :
    ∃ θ₀ : Θ, estimatorRisk ℓ P κ₁ θ₀ < estimatorRisk ℓ P κ₂ θ₀ := h.2

/-- Strict risk dominance is irreflexive. -/
@[simp] theorem not_strictlyRiskDominates_self (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X)
    (κ : Kernel X Y) : ¬ StrictlyRiskDominates ℓ P κ κ := by
  rintro ⟨_, θ₀, hlt⟩
  exact lt_irrefl _ hlt

/-- Under zero loss, no estimator kernel strictly risk-dominates another. -/
@[simp] lemma not_strictlyRiskDominates_zero_loss (P : Kernel Θ X) (κ₁ κ₂ : Kernel X Y) :
    ¬ StrictlyRiskDominates 0 P κ₁ κ₂ := by
  rintro ⟨_, θ₀, hlt⟩
  simp at hlt

/-- Under the zero sampling kernel, no estimator kernel strictly risk-dominates another. -/
@[simp] lemma not_strictlyRiskDominates_zero_left (ℓ : Θ → Y → ℝ≥0∞)
    (κ₁ κ₂ : Kernel X Y) : ¬ StrictlyRiskDominates ℓ 0 κ₁ κ₂ := by
  rintro ⟨_, θ₀, hlt⟩
  simp at hlt

/-- Mixed transitivity: strict dominance followed by weak dominance yields strict dominance. -/
theorem StrictlyRiskDominates.trans_riskDominates (h₁₂ : StrictlyRiskDominates ℓ P κ₁ κ₂)
    (h₂₃ : RiskDominates ℓ P κ₂ κ₃) : StrictlyRiskDominates ℓ P κ₁ κ₃ := by
  rcases h₁₂ with ⟨hdom, θ₀, hlt⟩
  exact ⟨hdom.trans h₂₃, θ₀, hlt.trans_le (h₂₃ θ₀)⟩

/-- Mixed transitivity: weak dominance followed by strict dominance yields strict dominance. -/
theorem RiskDominates.trans_strictlyRiskDominates (h₁₂ : RiskDominates ℓ P κ₁ κ₂)
    (h₂₃ : StrictlyRiskDominates ℓ P κ₂ κ₃) : StrictlyRiskDominates ℓ P κ₁ κ₃ := by
  rcases h₂₃ with ⟨hdom, θ₀, hlt⟩
  exact ⟨h₁₂.trans hdom, θ₀, (h₁₂ θ₀).trans_lt hlt⟩

/-- Strict risk dominance is transitive. -/
theorem StrictlyRiskDominates.trans (h₁₂ : StrictlyRiskDominates ℓ P κ₁ κ₂)
    (h₂₃ : StrictlyRiskDominates ℓ P κ₂ κ₃) : StrictlyRiskDominates ℓ P κ₁ κ₃ :=
  h₁₂.trans_riskDominates h₂₃.riskDominates

/-- Strict risk dominance is asymmetric. -/
theorem StrictlyRiskDominates.asymm (h : StrictlyRiskDominates ℓ P κ₁ κ₂) :
    ¬ StrictlyRiskDominates ℓ P κ₂ κ₁ :=
  fun h' ↦ not_strictlyRiskDominates_self ℓ P κ₁ (h.trans h')

/-- Definitional unfolding of `ProbabilityTheory.IsAdmissibleEstimator`. -/
lemma isAdmissibleEstimator_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) :
    IsAdmissibleEstimator ℓ P κ =
      (IsMarkovKernel κ ∧
        ¬ ∃ κ' : Kernel X Y, IsMarkovKernel κ' ∧ StrictlyRiskDominates ℓ P κ' κ) :=
  by rfl

/-- Characterization of `ProbabilityTheory.IsAdmissibleEstimator` as a Markov kernel not strictly
risk-dominated by any Markov kernel. -/
@[grind =] lemma isAdmissibleEstimator_iff :
    IsAdmissibleEstimator ℓ P κ ↔
      IsMarkovKernel κ ∧ ¬ ∃ κ' : Kernel X Y, IsMarkovKernel κ' ∧ StrictlyRiskDominates ℓ P κ' κ :=
  by rfl

/-- An admissible estimator is a Markov kernel. -/
lemma IsAdmissibleEstimator.isMarkovKernel (h : IsAdmissibleEstimator ℓ P κ) :
    IsMarkovKernel κ := h.1

/-- No Markov kernel `κ'` strictly risk-dominates an admissible estimator `κ`. -/
lemma IsAdmissibleEstimator.not_strictlyRiskDominates (h : IsAdmissibleEstimator ℓ P κ)
    {κ' : Kernel X Y} [IsMarkovKernel κ'] : ¬ StrictlyRiskDominates ℓ P κ' κ :=
  fun hdom ↦ h.2 ⟨κ', inferInstance, hdom⟩

/-- Under zero loss, a kernel is an admissible estimator if and only if it is Markov. -/
@[simp, grind =] lemma isAdmissibleEstimator_zero_loss (P : Kernel Θ X) (κ : Kernel X Y) :
    IsAdmissibleEstimator 0 P κ ↔ IsMarkovKernel κ := by
  simp [IsAdmissibleEstimator]

/-- Definitional unfolding of `ProbabilityTheory.IsEqualizerEstimator`. -/
lemma isEqualizerEstimator_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) :
    IsEqualizerEstimator ℓ P κ = ∃ c : ℝ≥0∞, ∀ θ : Θ, estimatorRisk ℓ P κ θ = c := by rfl

/-- Characterization of `ProbabilityTheory.IsEqualizerEstimator` as constant estimator risk across
all parameters `θ : Θ`. -/
@[grind =] lemma isEqualizerEstimator_iff :
    IsEqualizerEstimator ℓ P κ ↔ ∃ c : ℝ≥0∞, ∀ θ : Θ, estimatorRisk ℓ P κ θ = c := by rfl

/-- Under zero loss, every estimator kernel is an equalizer estimator. -/
@[simp] lemma isEqualizerEstimator_zero_loss (P : Kernel Θ X) (κ : Kernel X Y) :
    IsEqualizerEstimator 0 P κ := ⟨0, fun _ ↦ by simp⟩

/-- Under the zero sampling kernel, every estimator kernel is an equalizer estimator. -/
@[simp] lemma isEqualizerEstimator_zero_left (ℓ : Θ → Y → ℝ≥0∞) (κ : Kernel X Y) :
    IsEqualizerEstimator ℓ 0 κ := ⟨0, fun _ ↦ by simp⟩

/-- The zero estimator kernel is an equalizer estimator for every loss and sampling kernel. -/
@[simp] lemma isEqualizerEstimator_zero_right (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) :
    IsEqualizerEstimator ℓ P 0 := ⟨0, fun _ ↦ by simp⟩

/-- For any probability prior `π`, an equalizer estimator's average risk equals its constant risk
value. -/
lemma IsEqualizerEstimator.avgRisk_eq (h : IsEqualizerEstimator ℓ P κ) (π : Measure Θ)
    [IsProbabilityMeasure π] :
    ∃ c : ℝ≥0∞, (∀ θ : Θ, estimatorRisk ℓ P κ θ = c) ∧ avgRisk ℓ P κ π = c := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  rw [avgRisk_eq_lintegral_estimatorRisk]
  simp [hc]

/-- For any probability prior `π`, the supremum risk of an equalizer estimator is bounded above by
its prior-averaged risk `avgRisk ℓ P κ π`. -/
lemma IsEqualizerEstimator.iSup_estimatorRisk_le_avgRisk (h : IsEqualizerEstimator ℓ P κ)
    (π : Measure Θ) [IsProbabilityMeasure π] :
    (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ avgRisk ℓ P κ π := by
  rcases h.avgRisk_eq π with ⟨c, hc, havg⟩
  rw [havg]
  exact iSup_le fun θ ↦ (hc θ).le

/-- Definitional unfolding of `ProbabilityTheory.IsMinimaxEstimator`. -/
lemma isMinimaxEstimator_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) :
    IsMinimaxEstimator ℓ P κ =
      (IsMarkovKernel κ ∧ (⨆ θ : Θ, estimatorRisk ℓ P κ θ) = minimaxRisk ℓ P) := by rfl

/-- Characterization of `ProbabilityTheory.IsMinimaxEstimator` as a Markov kernel attaining
`minimaxRisk ℓ P`. -/
@[grind =] lemma isMinimaxEstimator_iff :
    IsMinimaxEstimator ℓ P κ ↔
      IsMarkovKernel κ ∧ (⨆ θ : Θ, estimatorRisk ℓ P κ θ) = minimaxRisk ℓ P := by rfl

/-- A minimax estimator is a Markov kernel. -/
lemma IsMinimaxEstimator.isMarkovKernel (h : IsMinimaxEstimator ℓ P κ) : IsMarkovKernel κ := h.1

/-- The supremum risk of a minimax estimator equals `minimaxRisk ℓ P`. -/
lemma IsMinimaxEstimator.iSup_estimatorRisk_eq (h : IsMinimaxEstimator ℓ P κ) :
    (⨆ θ : Θ, estimatorRisk ℓ P κ θ) = minimaxRisk ℓ P := h.2

/-- Under zero loss and nonempty action space `Y`, a kernel is minimax if and only if it is
Markov. -/
@[simp, grind =] lemma isMinimaxEstimator_zero_loss [Nonempty Y] (P : Kernel Θ X)
    (κ : Kernel X Y) : IsMinimaxEstimator 0 P κ ↔ IsMarkovKernel κ := by
  simp [IsMinimaxEstimator]

/-- Definitional unfolding of `ProbabilityTheory.IsLeastFavorablePrior`. -/
lemma isLeastFavorablePrior_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (π : Measure Θ) :
    IsLeastFavorablePrior ℓ P π =
      (IsProbabilityMeasure π ∧
        ∀ π' : Measure Θ, IsProbabilityMeasure π' → bayesRisk ℓ P π' ≤ bayesRisk ℓ P π) := by rfl

/-- Characterization of `ProbabilityTheory.IsLeastFavorablePrior` as a probability prior maximizing
`bayesRisk ℓ P` over all probability priors. -/
@[grind =] lemma isLeastFavorablePrior_iff :
    IsLeastFavorablePrior ℓ P π ↔
      IsProbabilityMeasure π ∧
        ∀ π' : Measure Θ, IsProbabilityMeasure π' → bayesRisk ℓ P π' ≤ bayesRisk ℓ P π := by rfl

/-- A least favorable prior is a probability measure. -/
lemma IsLeastFavorablePrior.isProbabilityMeasure (h : IsLeastFavorablePrior ℓ P π) :
    IsProbabilityMeasure π := h.1

/-- A least favorable prior maximizes `bayesRisk ℓ P` over every probability prior `π'`. -/
lemma IsLeastFavorablePrior.bayesRisk_le (h : IsLeastFavorablePrior ℓ P π)
    (π' : Measure Θ) [IsProbabilityMeasure π'] :
    bayesRisk ℓ P π' ≤ bayesRisk ℓ P π := h.2 π' inferInstance

/-- Under zero loss and nonempty action space `Y`, a prior is least favorable if and only if it is
a probability measure. -/
@[simp, grind =] lemma isLeastFavorablePrior_zero_loss [Nonempty Y] (P : Kernel Θ X)
    (π : Measure Θ) : IsLeastFavorablePrior (Y := Y) 0 P π ↔ IsProbabilityMeasure π := by
  simp [IsLeastFavorablePrior]

/-- Weak risk dominance preserves inequality of prior-averaged risk for every measure $\pi$. -/
theorem RiskDominates.avgRisk_le (h : RiskDominates ℓ P κ₁ κ₂) (π : Measure Θ) :
    avgRisk ℓ P κ₁ π ≤ avgRisk ℓ P κ₂ π := by
  rw [avgRisk_eq_lintegral_estimatorRisk, avgRisk_eq_lintegral_estimatorRisk]
  exact lintegral_mono h

/-- Weak risk dominance preserves inequality of worst-case parameter risk. -/
theorem RiskDominates.iSup_estimatorRisk_le (h : RiskDominates ℓ P κ₁ κ₂) :
    (⨆ θ : Θ, estimatorRisk ℓ P κ₁ θ) ≤ ⨆ θ : Θ, estimatorRisk ℓ P κ₂ θ :=
  iSup_mono h

/-- If a Markov kernel $\kappa_1$ weakly risk-dominates a Bayes estimator $\kappa_2$ for $\pi$,
then $\kappa_1$ is also a Bayes estimator for $\pi$. -/
theorem RiskDominates.isBayesEstimator [IsMarkovKernel κ₁] (h : RiskDominates ℓ P κ₁ κ₂)
    (h₂ : IsBayesEstimator ℓ P κ₂ π) : IsBayesEstimator ℓ P κ₁ π :=
  le_antisymm ((h.avgRisk_le π).trans_eq h₂) (bayesRisk_le_avgRisk ℓ P κ₁ π)

/-- If a Markov kernel $\kappa_1$ weakly risk-dominates a minimax estimator $\kappa_2$, then
$\kappa_1$ is also minimax. -/
theorem RiskDominates.isMinimaxEstimator [hκ₁ : IsMarkovKernel κ₁] (h : RiskDominates ℓ P κ₁ κ₂)
    (h₂ : IsMinimaxEstimator ℓ P κ₂) : IsMinimaxEstimator ℓ P κ₁ :=
  ⟨hκ₁, le_antisymm (h.iSup_estimatorRisk_le.trans_eq h₂.iSup_estimatorRisk_eq)
    (minimaxRisk_le_iSup_estimatorRisk ℓ P κ₁)⟩

end BasicAPI

end DominanceAndAdmissibilityDefs

section BayesAdmissibility

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {κ : Kernel X Y} {π : Measure Θ}

/-- Unique Bayes risk profile implies admissibility: if $\kappa$ is a Markov Bayes estimator for
$\pi$ and every Markov Bayes estimator for $\pi$ has the same risk profile as $\kappa$, then
$\kappa$ is admissible. -/
theorem isAdmissibleEstimator_of_unique_bayes_risk [hκ : IsMarkovKernel κ]
    (hbayes : IsBayesEstimator ℓ P κ π)
    (hunique : ∀ κ' : Kernel X Y, IsMarkovKernel κ' → IsBayesEstimator ℓ P κ' π →
      ∀ θ : Θ, estimatorRisk ℓ P κ' θ = estimatorRisk ℓ P κ θ) :
    IsAdmissibleEstimator ℓ P κ := by
  refine ⟨hκ, ?_⟩
  rintro ⟨κ', hκ', hdom, θ₀, hlt⟩
  have hbayes' : IsBayesEstimator ℓ P κ' π := hdom.isBayesEstimator hbayes
  exact (hunique κ' hκ' hbayes' θ₀).not_lt hlt

/-- Positive singleton prior weights imply admissibility: if all singletons in $\Theta$ are
measurable, $\pi(\{\theta\}) > 0$ for every $\theta \in \Theta$, and $\kappa$ is a Markov Bayes
estimator for $\pi$ with finite prior-averaged risk, then $\kappa$ is admissible. -/
theorem isAdmissibleEstimator_of_bayes_pos_singleton [MeasurableSingletonClass Θ]
    [hκ : IsMarkovKernel κ] (hpos : ∀ θ : Θ, 0 < π {θ}) (hfin : avgRisk ℓ P κ π < ∞)
    (hbayes : IsBayesEstimator ℓ P κ π) : IsAdmissibleEstimator ℓ P κ := by
  refine ⟨hκ, ?_⟩
  rintro ⟨κ', hκ', hdom, θ₀, hlt⟩
  have hs : MeasurableSet ({θ₀} : Set Θ) := measurableSet_singleton θ₀
  have hsplit : ∀ κ₀ : Kernel X Y,
      estimatorRisk ℓ P κ₀ θ₀ * π {θ₀} +
        (∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ₀ θ ∂π) = avgRisk ℓ P κ₀ π := fun κ₀ ↦ by
    calc estimatorRisk ℓ P κ₀ θ₀ * π {θ₀} + ∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ₀ θ ∂π
        = (∫⁻ θ in ({θ₀} : Set Θ), estimatorRisk ℓ P κ₀ θ ∂π) +
            ∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ₀ θ ∂π := by
          rw [lintegral_singleton]
      _ = ∫⁻ θ, estimatorRisk ℓ P κ₀ θ ∂π := lintegral_add_compl (estimatorRisk ℓ P κ₀) hs
      _ = avgRisk ℓ P κ₀ π := (avgRisk_eq_lintegral_estimatorRisk ℓ P κ₀ π).symm
  have hprod_lt_top : estimatorRisk ℓ P κ θ₀ * π {θ₀} < ∞ :=
    (le_self_add.trans_eq (hsplit κ)).trans_lt hfin
  have hcompl_lt_top : (∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ θ ∂π) < ∞ :=
    (le_add_self.trans_eq (hsplit κ)).trans_lt hfin
  have hr_pos : 0 < estimatorRisk ℓ P κ θ₀ := zero_le.trans_lt hlt
  have hpi_ne_top : π {θ₀} ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.mul_top hr_pos.ne'] at hprod_lt_top
    exact lt_irrefl _ hprod_lt_top
  have hmul_lt : estimatorRisk ℓ P κ' θ₀ * π {θ₀} < estimatorRisk ℓ P κ θ₀ * π {θ₀} := by
    simpa only [mul_comm (π {θ₀})] using ENNReal.mul_lt_mul_right (hpos θ₀).ne' hpi_ne_top hlt
  have hcompl_le :
      (∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ' θ ∂π) ≤
        ∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ θ ∂π :=
    lintegral_mono hdom
  have hcompl'_lt_top : (∫⁻ θ in ({θ₀} : Set Θ)ᶜ, estimatorRisk ℓ P κ' θ ∂π) < ∞ :=
    hcompl_le.trans_lt hcompl_lt_top
  have havg_lt : avgRisk ℓ P κ' π < avgRisk ℓ P κ π := by
    rw [← hsplit κ', ← hsplit κ]
    exact ENNReal.add_lt_add_of_lt_of_le hcompl'_lt_top.ne hmul_lt hcompl_le
  exact (havg_lt.trans_eq hbayes).not_ge (bayesRisk_le_avgRisk ℓ P κ' π)

end BayesAdmissibility

section MinimaxDuality

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {κ : Kernel X Y} {π : Measure Θ}

/-- Saddle-point minimax risk identity: if $\pi$ is a probability prior and $\kappa$ is a Markov
kernel with $\sup_\theta R(\theta, \kappa) \le r^*(\pi)$, then $R^* = r^*(\pi)$. -/
theorem minimaxRisk_eq_bayesRisk_of_iSup_estimatorRisk_le [IsProbabilityMeasure π]
    [IsMarkovKernel κ] (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ bayesRisk ℓ P π) :
    minimaxRisk ℓ P = bayesRisk ℓ P π :=
  le_antisymm ((minimaxRisk_le_iSup_estimatorRisk ℓ P κ).trans hle)
    (bayesRisk_le_minimaxRisk ℓ P π)

/-- Under the saddle-point inequality $\sup_\theta R(\theta, \kappa) \le r^*(\pi)$ for a
probability prior $\pi$ and Markov kernel $\kappa$, the worst-case risk of $\kappa$ equals the
minimax risk $R^*$. -/
theorem iSup_estimatorRisk_eq_minimaxRisk_of_le_bayesRisk [IsProbabilityMeasure π]
    [IsMarkovKernel κ] (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ bayesRisk ℓ P π) :
    (⨆ θ : Θ, estimatorRisk ℓ P κ θ) = minimaxRisk ℓ P :=
  le_antisymm (hle.trans (bayesRisk_le_minimaxRisk ℓ P π))
    (minimaxRisk_le_iSup_estimatorRisk ℓ P κ)

/-- Saddle-point minimaxity: if $\pi$ is a probability prior and $\kappa$ is a Markov kernel
satisfying $\sup_\theta R(\theta, \kappa) \le r^*(\pi)$, then $\kappa$ is minimax. -/
theorem isMinimaxEstimator_of_iSup_estimatorRisk_le_bayesRisk [IsProbabilityMeasure π]
    [hκ : IsMarkovKernel κ] (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ bayesRisk ℓ P π) :
    IsMinimaxEstimator ℓ P κ :=
  ⟨hκ, iSup_estimatorRisk_eq_minimaxRisk_of_le_bayesRisk hle⟩

/-- Saddle-point Bayes optimality: if $\pi$ is a probability prior and $\kappa$ is a Markov kernel
satisfying $\sup_\theta R(\theta, \kappa) \le r^*(\pi)$, then $\kappa$ is a Bayes estimator for
$\pi$. -/
theorem isBayesEstimator_of_iSup_estimatorRisk_le_bayesRisk [IsProbabilityMeasure π]
    [IsMarkovKernel κ] (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ bayesRisk ℓ P π) :
    IsBayesEstimator ℓ P κ π := by
  refine le_antisymm ?_ (bayesRisk_le_avgRisk ℓ P κ π)
  exact (avgRisk_le_iSup_risk ℓ P κ π).trans
    ((iSup_congr fun θ ↦ (estimatorRisk_def ℓ P κ θ).symm).le.trans hle)

/-- Saddle-point least favorability: if $\pi$ is a probability prior and $\kappa$ is a Markov
kernel satisfying $\sup_\theta R(\theta, \kappa) \le r^*(\pi)$, then $\pi$ is a least favorable
prior. -/
theorem isLeastFavorablePrior_of_iSup_estimatorRisk_le_bayesRisk [hπ : IsProbabilityMeasure π]
    [IsMarkovKernel κ] (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ bayesRisk ℓ P π) :
    IsLeastFavorablePrior ℓ P π :=
  ⟨hπ, fun π' _ ↦
    (bayesRisk_le_minimaxRisk ℓ P π').trans_eq
      (minimaxRisk_eq_bayesRisk_of_iSup_estimatorRisk_le hle)⟩

/-- Every Markov Bayes equalizer rule under a probability prior $\pi$ is minimax. -/
theorem isMinimaxEstimator_of_bayes_equalizer [IsProbabilityMeasure π] [IsMarkovKernel κ]
    (hbayes : IsBayesEstimator ℓ P κ π) (heq : IsEqualizerEstimator ℓ P κ) :
    IsMinimaxEstimator ℓ P κ :=
  isMinimaxEstimator_of_iSup_estimatorRisk_le_bayesRisk (π := π)
    ((heq.iSup_estimatorRisk_le_avgRisk π).trans_eq hbayes)

/-- Any probability prior admitting a Markov Bayes equalizer rule is least favorable. -/
theorem isLeastFavorablePrior_of_bayes_equalizer [IsProbabilityMeasure π] [IsMarkovKernel κ]
    (hbayes : IsBayesEstimator ℓ P κ π) (heq : IsEqualizerEstimator ℓ P κ) :
    IsLeastFavorablePrior ℓ P π :=
  isLeastFavorablePrior_of_iSup_estimatorRisk_le_bayesRisk (κ := κ)
    ((heq.iSup_estimatorRisk_le_avgRisk π).trans_eq hbayes)

/-- Limiting-Bayes minimax risk identity: if $(\pi_n)_{n \in \mathbb{N}}$ are probability priors
and $\kappa$ is a Markov kernel with $\sup_\theta R(\theta, \kappa) \le \sup_n r^*(\pi_n)$, then
$R^* = \sup_n r^*(\pi_n)$. -/
theorem minimaxRisk_eq_iSup_bayesRisk_of_iSup_estimatorRisk_le {π : ℕ → Measure Θ}
    (hπ : ∀ n : ℕ, IsProbabilityMeasure (π n)) [IsMarkovKernel κ]
    (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ ⨆ n : ℕ, bayesRisk ℓ P (π n)) :
    minimaxRisk ℓ P = ⨆ n : ℕ, bayesRisk ℓ P (π n) := by
  refine le_antisymm ((minimaxRisk_le_iSup_estimatorRisk ℓ P κ).trans hle) ?_
  refine iSup_le fun n ↦ ?_
  have : IsProbabilityMeasure (π n) := hπ n
  exact bayesRisk_le_minimaxRisk ℓ P (π n)

/-- Limiting-Bayes minimaxity: if $(\pi_n)_{n \in \mathbb{N}}$ are probability priors and $\kappa$
is a Markov kernel with $\sup_\theta R(\theta, \kappa) \le \sup_n r^*(\pi_n)$, then $\kappa$ is
minimax. -/
theorem isMinimaxEstimator_of_iSup_estimatorRisk_le_iSup_bayesRisk {π : ℕ → Measure Θ}
    (hπ : ∀ n : ℕ, IsProbabilityMeasure (π n)) [hκ : IsMarkovKernel κ]
    (hle : (⨆ θ : Θ, estimatorRisk ℓ P κ θ) ≤ ⨆ n : ℕ, bayesRisk ℓ P (π n)) :
    IsMinimaxEstimator ℓ P κ := by
  refine ⟨hκ, le_antisymm ?_ (minimaxRisk_le_iSup_estimatorRisk ℓ P κ)⟩
  exact hle.trans_eq (minimaxRisk_eq_iSup_bayesRisk_of_iSup_estimatorRisk_le hπ hle).symm

/-- Unique minimax risk profile implies admissibility: if $\kappa$ is minimax and every minimax
estimator shares the parameter risk profile of $\kappa$, then $\kappa$ is admissible. -/
theorem isAdmissibleEstimator_of_unique_minimax_risk (hmin : IsMinimaxEstimator ℓ P κ)
    (hunique : ∀ κ' : Kernel X Y, IsMinimaxEstimator ℓ P κ' →
      ∀ θ : Θ, estimatorRisk ℓ P κ' θ = estimatorRisk ℓ P κ θ) :
    IsAdmissibleEstimator ℓ P κ := by
  refine ⟨hmin.isMarkovKernel, ?_⟩
  rintro ⟨κ', hκ', hdom, θ₀, hlt⟩
  have hmin' : IsMinimaxEstimator ℓ P κ' := hdom.isMinimaxEstimator hmin
  exact (hunique κ' hmin' θ₀).not_lt hlt

end MinimaxDuality

section NontrivialityWitnesses

private noncomputable def fairBoolPrior : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance instIsProbabilityMeasureFairBoolPrior : IsProbabilityMeasure fairBoolPrior := by
  refine ⟨?_⟩
  simp only [fairBoolPrior, add_apply, smul_apply, Measure.dirac_apply' _ .univ, indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma lintegral_boolZeroOneLoss_fairBoolPrior (y : Bool) :
    (∫⁻ θ, boolZeroOneLoss θ y ∂fairBoolPrior) = 1 / 2 := by
  cases y <;> simp [fairBoolPrior, boolZeroOneLoss_def]

private lemma boolZeroOneLoss_ne_zero : (boolZeroOneLoss : Bool → Bool → ℝ≥0∞) ≠ 0 := by
  intro h0
  have h1 : boolZeroOneLoss false true = 1 := boolZeroOneLoss_not_right false
  rw [h0, Pi.zero_apply, Pi.zero_apply] at h1
  exact zero_ne_one h1

private lemma estimatorRisk_const_fairBoolPrior (θ : Bool) :
    estimatorRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false))
      (Kernel.const Bool fairBoolPrior) θ = 1 / 2 := by
  rw [estimatorRisk_def, Kernel.const_comp]
  simp only [Kernel.const_apply, measure_univ, one_smul]
  cases θ <;> simp [fairBoolPrior, boolZeroOneLoss_def]

private lemma bayesRisk_const_boolZeroOneLoss_fairBoolPrior :
    bayesRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false)) fairBoolPrior = 1 / 2 := by
  rw [bayesRisk_const .of_discrete]
  simp [lintegral_boolZeroOneLoss_fairBoolPrior]

private lemma iSup_estimatorRisk_const_fairBoolPrior_le :
    (⨆ θ : Bool, estimatorRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false))
      (Kernel.const Bool fairBoolPrior) θ) ≤
      bayesRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false)) fairBoolPrior := by
  rw [bayesRisk_const_boolZeroOneLoss_fairBoolPrior]
  exact iSup_le fun θ ↦ (estimatorRisk_const_fairBoolPrior θ).le

private lemma estimatorRisk_id_id (θ : Bool) :
    estimatorRisk boolZeroOneLoss (Kernel.id : Kernel Bool Bool) Kernel.id θ = 0 := by
  rw [estimatorRisk_id_right, Kernel.id_apply, lintegral_dirac, boolZeroOneLoss_self]

private lemma estimatorRisk_id_const_false_true :
    estimatorRisk boolZeroOneLoss (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) true = 1 := by
  rw [estimatorRisk_id_left, Kernel.const_apply, lintegral_dirac, boolZeroOneLoss_def]
  simp

private lemma estimatorRisk_id_const_false_false :
    estimatorRisk boolZeroOneLoss (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) false = 0 := by
  rw [estimatorRisk_id_left, Kernel.const_apply, lintegral_dirac, boolZeroOneLoss_self]

private lemma strictlyRiskDominates_id_const_false :
    StrictlyRiskDominates boolZeroOneLoss (Kernel.id : Kernel Bool Bool) Kernel.id
      (Kernel.const Bool (Measure.dirac false)) := by
  refine ⟨fun θ ↦ ?_, true, ?_⟩
  · rw [estimatorRisk_id_id]
    exact zero_le
  · rw [estimatorRisk_id_id, estimatorRisk_id_const_false_true]
    exact zero_lt_one

/-- Positive nontriviality witness for `RiskDominates` and `StrictlyRiskDominates` on `Bool`. -/
theorem exists_nontrivial_strictlyRiskDominates :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ₁ κ₂ : Kernel Bool Bool),
      IsMarkovKernel P ∧ IsMarkovKernel κ₁ ∧ IsMarkovKernel κ₂ ∧
        StrictlyRiskDominates ℓ P κ₁ κ₂ :=
  ⟨boolZeroOneLoss, Kernel.id, Kernel.id, Kernel.const Bool (Measure.dirac false),
    inferInstance, inferInstance, inferInstance, strictlyRiskDominates_id_const_false⟩

/-- Negative nontriviality witness for `RiskDominates` (and hence `StrictlyRiskDominates`) on
`Bool`. -/
theorem exists_nontrivial_not_riskDominates :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ₁ κ₂ : Kernel Bool Bool),
      IsMarkovKernel P ∧ IsMarkovKernel κ₁ ∧ IsMarkovKernel κ₂ ∧ ¬ RiskDominates ℓ P κ₁ κ₂ := by
  refine ⟨boolZeroOneLoss, Kernel.id, Kernel.const Bool (Measure.dirac false), Kernel.id,
    inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  have h1 := h true
  rw [estimatorRisk_id_const_false_true, estimatorRisk_id_id] at h1
  exact zero_lt_one.not_ge h1

/-- Positive nontriviality witness for `IsAdmissibleEstimator` on `Bool` with nonzero loss. -/
theorem exists_nontrivial_isAdmissibleEstimator :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ : Kernel Bool Bool),
      ℓ ≠ 0 ∧ IsMarkovKernel P ∧ IsAdmissibleEstimator ℓ P κ := by
  refine ⟨boolZeroOneLoss, Kernel.id, Kernel.id, boolZeroOneLoss_ne_zero,
    inferInstance, inferInstance, ?_⟩
  rintro ⟨_, _, _, θ₀, hlt⟩
  rw [estimatorRisk_id_id] at hlt
  exact not_lt_zero hlt

/-- Negative nontriviality witness for `IsAdmissibleEstimator` among Markov kernels on `Bool`. -/
theorem exists_nontrivial_not_isAdmissibleEstimator :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ : Kernel Bool Bool),
      IsMarkovKernel P ∧ IsMarkovKernel κ ∧ ¬ IsAdmissibleEstimator ℓ P κ :=
  ⟨boolZeroOneLoss, Kernel.id, Kernel.const Bool (Measure.dirac false),
    inferInstance, inferInstance, fun h ↦
      h.2 ⟨Kernel.id, inferInstance, strictlyRiskDominates_id_const_false⟩⟩

/-- Positive nontriviality witness for `IsEqualizerEstimator` on `Bool` with nonzero constant
risk. -/
theorem exists_nontrivial_isEqualizerEstimator :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ : Kernel Bool Bool),
      ℓ ≠ 0 ∧ IsMarkovKernel P ∧ IsMarkovKernel κ ∧ IsEqualizerEstimator ℓ P κ :=
  ⟨boolZeroOneLoss, Kernel.const Bool (Measure.dirac false), Kernel.const Bool fairBoolPrior,
    boolZeroOneLoss_ne_zero, inferInstance, inferInstance, 1 / 2,
    estimatorRisk_const_fairBoolPrior⟩

/-- Negative nontriviality witness for `IsEqualizerEstimator` among Markov kernels on `Bool`. -/
theorem exists_nontrivial_not_isEqualizerEstimator :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ : Kernel Bool Bool),
      IsMarkovKernel P ∧ IsMarkovKernel κ ∧ ¬ IsEqualizerEstimator ℓ P κ := by
  refine ⟨boolZeroOneLoss, Kernel.id, Kernel.const Bool (Measure.dirac false),
    inferInstance, inferInstance, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc false
  have h1 := hc true
  rw [estimatorRisk_id_const_false_false] at h0
  rw [estimatorRisk_id_const_false_true] at h1
  exact zero_ne_one (h0.trans h1.symm)

/-- Positive nontriviality witness for `IsMinimaxEstimator` on `Bool` with strictly positive
minimax risk. -/
theorem exists_nontrivial_isMinimaxEstimator :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ : Kernel Bool Bool),
      0 < minimaxRisk ℓ P ∧ IsMarkovKernel P ∧ IsMinimaxEstimator ℓ P κ :=
  ⟨boolZeroOneLoss, Kernel.const Bool (Measure.dirac false), Kernel.const Bool fairBoolPrior,
    minimaxRisk_const_boolZeroOneLoss_pos, inferInstance,
    isMinimaxEstimator_of_iSup_estimatorRisk_le_bayesRisk
      iSup_estimatorRisk_const_fairBoolPrior_le⟩

/-- Negative nontriviality witness for `IsMinimaxEstimator` among Markov kernels on `Bool`. -/
theorem exists_nontrivial_not_isMinimaxEstimator :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P κ : Kernel Bool Bool),
      IsMarkovKernel P ∧ IsMarkovKernel κ ∧ ¬ IsMinimaxEstimator ℓ P κ := by
  refine ⟨boolZeroOneLoss, Kernel.id, Kernel.const Bool (Measure.dirac false),
    inferInstance, inferInstance, fun ⟨_, h⟩ ↦ ?_⟩
  rw [minimaxRisk_id_boolZeroOneLoss_eq_zero] at h
  have hle : (1 : ℝ≥0∞) ≤
      ⨆ θ : Bool, estimatorRisk boolZeroOneLoss (Kernel.id : Kernel Bool Bool)
        (Kernel.const Bool (Measure.dirac false)) θ := by
    refine le_trans ?_ (le_iSup _ true)
    rw [estimatorRisk_id_const_false_true]
  rw [h] at hle
  exact zero_lt_one.not_ge hle

/-- Positive nontriviality witness for `IsLeastFavorablePrior` on `Bool` with strictly positive
minimax risk. -/
theorem exists_nontrivial_isLeastFavorablePrior :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P : Kernel Bool Bool) (π : Measure Bool),
      0 < minimaxRisk ℓ P ∧ IsMarkovKernel P ∧ IsLeastFavorablePrior ℓ P π :=
  ⟨boolZeroOneLoss, Kernel.const Bool (Measure.dirac false), fairBoolPrior,
    minimaxRisk_const_boolZeroOneLoss_pos, inferInstance,
    isLeastFavorablePrior_of_iSup_estimatorRisk_le_bayesRisk
      iSup_estimatorRisk_const_fairBoolPrior_le⟩

/-- Negative nontriviality witness for `IsLeastFavorablePrior` among probability priors on
`Bool`. -/
theorem exists_nontrivial_not_isLeastFavorablePrior :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (P : Kernel Bool Bool) (π : Measure Bool),
      IsMarkovKernel P ∧ IsProbabilityMeasure π ∧ ¬ IsLeastFavorablePrior ℓ P π := by
  let P0 : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
  refine ⟨boolZeroOneLoss, P0, Measure.dirac false, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hle := h.bayesRisk_le fairBoolPrior
  have hdirac : bayesRisk boolZeroOneLoss P0 (Measure.dirac false) = 0 :=
    nonpos_iff_eq_zero.1 ((bayesRisk_le_iInf .of_discrete P0 (Measure.dirac false)).trans
      ((iInf_le _ false).trans (by simp)))
  rw [hdirac, bayesRisk_const_boolZeroOneLoss_fairBoolPrior] at hle
  exact (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).not_ge hle

end NontrivialityWitnesses

end ProbabilityTheory
