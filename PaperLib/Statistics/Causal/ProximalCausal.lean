module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional

import PaperLib.Probability.Independence.ConditionalFactorization
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proximal Causal Inference

This module develops the measure-theoretic framework of proximal causal inference (PCI) for causal
effect and policy evaluation under unmeasured confounding with negative control actions and
negative control outcomes. Moment restrictions, propensity-inverse characterizations, and a
non-degenerate confounded binary witness are provided in
`PaperLib.Statistics.Causal.ProximalCausalCharacterization`.

## Main Definitions

* `ProbabilityTheory.factualOutcome`, `ProbabilityTheory.targetOutcome`,
  `ProbabilityTheory.targetIndicator`: factual outcomes, counterfactual target outcomes, and
  action-target match indicators.
* `ProbabilityTheory.condPropensity`: conditional action propensity `P(A = a | X)`.
* `ProbabilityTheory.IsLatentActionBridge`, `ProbabilityTheory.IsObservedActionBridge`:
  latent and observed action (confounding) bridge functions.
* `ProbabilityTheory.IsLatentOutcomeBridge`, `ProbabilityTheory.IsObservedOutcomeBridge`:
  latent and observed outcome bridge functions.
* `ProbabilityTheory.doublyRobustBridge`: the doubly robust proximal estimating functional.

## Main Results

* `ProbabilityTheory.isObservedActionBridge_of_isLatentActionBridge` and
  `ProbabilityTheory.isObservedOutcomeBridge_of_isLatentOutcomeBridge`: latent bridge functions
  are observed bridge functions under negative-control conditional independence.
* `ProbabilityTheory.integral_actionBridge_mul_target_eq`,
  `ProbabilityTheory.integral_outcomeBridge_sum_eq`,
  `ProbabilityTheory.integral_observedActionBridge_mul_outcome_eq_sum`,
  `ProbabilityTheory.integral_action_mul_observedOutcomeBridge_eq`,
  `ProbabilityTheory.integral_actionBridge_mul_target_eq_sum_outcomeBridge`,
  `ProbabilityTheory.integral_observedActionBridge_mul_target_eq`,
  `ProbabilityTheory.integral_observedOutcomeBridge_sum_eq`,
  `ProbabilityTheory.integral_doublyRobustBridge_eq`, and
  `ProbabilityTheory.integral_doublyRobustBridge_eq_of_latent`: importance-sampling, regression,
  cross-bridge orthogonality, observed-bridge, and doubly robust identification theorems.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace ProbabilityTheory

/-! ### 1. Basic Definitions and Bridge Function Predicates -/

section Defs

variable {Ω 𝒮 𝒵 𝒲 𝒳 𝒜 : Type*}

/-- The realized factual outcome `Y (A ω) ω` under observed action `A`. -/
@[expose] def factualOutcome (A : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) (ω : Ω) : ℝ :=
  Y (A ω) ω

/-- Definitional equation for `ProbabilityTheory.factualOutcome`. -/
theorem factualOutcome_def (A : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) :
    factualOutcome A Y = fun ω ↦ Y (A ω) ω :=
  rfl

/-- Evaluation of `ProbabilityTheory.factualOutcome`. -/
@[simp, grind =]
theorem factualOutcome_apply (A : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) (ω : Ω) :
    factualOutcome A Y ω = Y (A ω) ω :=
  rfl

/-- The counterfactual target outcome `Y (E ω) ω` under target action `E`. -/
@[expose] def targetOutcome (E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) (ω : Ω) : ℝ :=
  Y (E ω) ω

/-- Definitional equation for `ProbabilityTheory.targetOutcome`. -/
theorem targetOutcome_def (E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) :
    targetOutcome E Y = fun ω ↦ Y (E ω) ω :=
  rfl

/-- Evaluation of `ProbabilityTheory.targetOutcome`. -/
@[simp, grind =]
theorem targetOutcome_apply (E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) (ω : Ω) :
    targetOutcome E Y ω = Y (E ω) ω :=
  rfl

/-- Real-valued indicator of the event `A ω = E ω`. -/
@[expose] def targetIndicator [DecidableEq 𝒜] (A E : Ω → 𝒜) (ω : Ω) : ℝ :=
  if A ω = E ω then 1 else 0

/-- Definitional equation for `ProbabilityTheory.targetIndicator`. -/
theorem targetIndicator_def [DecidableEq 𝒜] (A E : Ω → 𝒜) :
    targetIndicator A E = fun ω ↦ if A ω = E ω then 1 else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.targetIndicator`. -/
@[simp, grind =]
theorem targetIndicator_apply [DecidableEq 𝒜] (A E : Ω → 𝒜) (ω : Ω) :
    targetIndicator A E ω = if A ω = E ω then 1 else 0 :=
  rfl

/-- Conditional propensity `P(A = a | X)` represented as a conditional expectation. -/
@[expose] noncomputable def condPropensity [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (a : 𝒜) : Ω → ℝ :=
  P[(A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance]

/-- Definitional equation for `ProbabilityTheory.condPropensity`. -/
theorem condPropensity_def [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (a : 𝒜) :
    condPropensity P X A a =
      P[(A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] :=
  rfl

/-- Evaluation of `ProbabilityTheory.condPropensity`. -/
@[simp, grind =]
theorem condPropensity_apply [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (a : 𝒜) (ω : Ω) :
    condPropensity P X A a ω =
      P[(A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] ω :=
  rfl

/-- A function `q : 𝒵 × 𝒜 → ℝ` is a latent action (confounding) bridge function with respect to
latent confounder `S`, negative control action `Z`, and treatment `A` if
`E[1_{A = a} q(Z, A) | S] = 1` almost surely for every `a : 𝒜`. -/
@[expose] def IsLatentActionBridge [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (P : Measure Ω) (S : Ω → 𝒮) (Z : Ω → 𝒵) (A : Ω → 𝒜) (q : 𝒵 × 𝒜 → ℝ) : Prop :=
  ∀ a : 𝒜,
    P[(A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) | MeasurableSpace.comap S inferInstance]
      =ᵐ[P] 1

/-- Definitional equation for `ProbabilityTheory.IsLatentActionBridge`. -/
theorem isLatentActionBridge_def [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (P : Measure Ω) (S : Ω → 𝒮) (Z : Ω → 𝒵) (A : Ω → 𝒜) (q : 𝒵 × 𝒜 → ℝ) :
    IsLatentActionBridge P S Z A q =
      (∀ a : 𝒜,
        P[(A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) | MeasurableSpace.comap S inferInstance]
          =ᵐ[P] 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsLatentActionBridge`. -/
theorem isLatentActionBridge_iff [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (P : Measure Ω) (S : Ω → 𝒮) (Z : Ω → 𝒵) (A : Ω → 𝒜) (q : 𝒵 × 𝒜 → ℝ) :
    IsLatentActionBridge P S Z A q ↔
      ∀ a : 𝒜,
        P[(A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) | MeasurableSpace.comap S inferInstance]
          =ᵐ[P] 1 :=
  Iff.rfl

/-- A function `q : 𝒵 × 𝒜 → ℝ` is an observed action bridge function with respect to negative
control outcome `W`, negative control action `Z`, and treatment `A` if
`E[1_{A = a} q(Z, A) | W] = 1` almost surely for every `a : 𝒜`. -/
@[expose] def IsObservedActionBridge [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → 𝒜) (q : 𝒵 × 𝒜 → ℝ) : Prop :=
  ∀ a : 𝒜,
    P[(A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) | MeasurableSpace.comap W inferInstance]
      =ᵐ[P] 1

/-- Definitional equation for `ProbabilityTheory.IsObservedActionBridge`. -/
theorem isObservedActionBridge_def [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → 𝒜) (q : 𝒵 × 𝒜 → ℝ) :
    IsObservedActionBridge P W Z A q =
      (∀ a : 𝒜,
        P[(A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) | MeasurableSpace.comap W inferInstance]
          =ᵐ[P] 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsObservedActionBridge`. -/
theorem isObservedActionBridge_iff [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → 𝒜) (q : 𝒵 × 𝒜 → ℝ) :
    IsObservedActionBridge P W Z A q ↔
      ∀ a : 𝒜,
        P[(A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) | MeasurableSpace.comap W inferInstance]
          =ᵐ[P] 1 :=
  Iff.rfl

/-- A function `h : 𝒲 × 𝒜 → ℝ` is a latent outcome bridge function with respect to latent
confounder `S`, negative control outcome `W`, target action `E`, and potential outcomes `Y` if
`E[h(W, a) | S] = E[1_{E = a} Y(a) | S]` almost surely for every `a : 𝒜`. -/
@[expose] def IsLatentOutcomeBridge [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (P : Measure Ω) (S : Ω → 𝒮) (W : Ω → 𝒲) (E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (h : 𝒲 × 𝒜 → ℝ) : Prop :=
  ∀ a : 𝒜,
    P[fun ω ↦ h (W ω, a) | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      P[(E ⁻¹' {a}).indicator (Y a) | MeasurableSpace.comap S inferInstance]

/-- Definitional equation for `ProbabilityTheory.IsLatentOutcomeBridge`. -/
theorem isLatentOutcomeBridge_def [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (P : Measure Ω) (S : Ω → 𝒮) (W : Ω → 𝒲) (E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (h : 𝒲 × 𝒜 → ℝ) :
    IsLatentOutcomeBridge P S W E Y h =
      (∀ a : 𝒜,
        P[fun ω ↦ h (W ω, a) | MeasurableSpace.comap S inferInstance] =ᵐ[P]
          P[(E ⁻¹' {a}).indicator (Y a) | MeasurableSpace.comap S inferInstance]) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsLatentOutcomeBridge`. -/
theorem isLatentOutcomeBridge_iff [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (P : Measure Ω) (S : Ω → 𝒮) (W : Ω → 𝒲) (E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (h : 𝒲 × 𝒜 → ℝ) :
    IsLatentOutcomeBridge P S W E Y h ↔
      ∀ a : 𝒜,
        P[fun ω ↦ h (W ω, a) | MeasurableSpace.comap S inferInstance] =ᵐ[P]
          P[(E ⁻¹' {a}).indicator (Y a) | MeasurableSpace.comap S inferInstance] :=
  Iff.rfl

/-- A function `h : 𝒲 × 𝒜 → ℝ` is an observed outcome bridge function with respect to negative
control action `Z`, negative control outcome `W`, treatment `A`, target action `E`, and potential
outcomes `Y` if `E[1_{A = a} h(W, A) | Z] = E[1_{A = a} 1_{A = E} Y(A) | Z]` almost surely for
every `a : 𝒜`. -/
@[expose] def IsObservedOutcomeBridge [MeasurableSpace Ω] [MeasurableSpace 𝒵] [DecidableEq 𝒜]
    (P : Measure Ω) (Z : Ω → 𝒵) (W : Ω → 𝒲) (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (h : 𝒲 × 𝒜 → ℝ) : Prop :=
  ∀ a : 𝒜,
    P[(A ⁻¹' {a}).indicator (fun ω ↦ h (W ω, A ω)) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[(A ⁻¹' {a}).indicator (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) |
        MeasurableSpace.comap Z inferInstance]

/-- Definitional equation for `ProbabilityTheory.IsObservedOutcomeBridge`. -/
theorem isObservedOutcomeBridge_def [MeasurableSpace Ω] [MeasurableSpace 𝒵] [DecidableEq 𝒜]
    (P : Measure Ω) (Z : Ω → 𝒵) (W : Ω → 𝒲) (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (h : 𝒲 × 𝒜 → ℝ) :
    IsObservedOutcomeBridge P Z W A E Y h =
      (∀ a : 𝒜,
        P[(A ⁻¹' {a}).indicator (fun ω ↦ h (W ω, A ω)) | MeasurableSpace.comap Z inferInstance]
          =ᵐ[P]
          P[(A ⁻¹' {a}).indicator (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) |
            MeasurableSpace.comap Z inferInstance]) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsObservedOutcomeBridge`. -/
theorem isObservedOutcomeBridge_iff [MeasurableSpace Ω] [MeasurableSpace 𝒵] [DecidableEq 𝒜]
    (P : Measure Ω) (Z : Ω → 𝒵) (W : Ω → 𝒲) (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (h : 𝒲 × 𝒜 → ℝ) :
    IsObservedOutcomeBridge P Z W A E Y h ↔
      ∀ a : 𝒜,
        P[(A ⁻¹' {a}).indicator (fun ω ↦ h (W ω, A ω)) | MeasurableSpace.comap Z inferInstance]
          =ᵐ[P]
          P[(A ⁻¹' {a}).indicator (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) |
            MeasurableSpace.comap Z inferInstance] :=
  Iff.rfl

/-- The doubly robust proximal estimating functional combining an action bridge candidate `q` and
an outcome bridge candidate `h`. -/
@[expose] def doublyRobustBridge [Fintype 𝒜] [DecidableEq 𝒜]
    (Z : Ω → 𝒵) (W : Ω → 𝒲) (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (q : 𝒵 × 𝒜 → ℝ) (h : 𝒲 × 𝒜 → ℝ) (ω : Ω) : ℝ :=
  q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω - h (W ω, A ω)) +
    ∑ a : 𝒜, h (W ω, a)

/-- Definitional equation for `ProbabilityTheory.doublyRobustBridge`. -/
theorem doublyRobustBridge_def [Fintype 𝒜] [DecidableEq 𝒜]
    (Z : Ω → 𝒵) (W : Ω → 𝒲) (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (q : 𝒵 × 𝒜 → ℝ) (h : 𝒲 × 𝒜 → ℝ) :
    doublyRobustBridge Z W A E Y q h =
      fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω - h (W ω, A ω)) +
        ∑ a : 𝒜, h (W ω, a) :=
  rfl

/-- Evaluation of `ProbabilityTheory.doublyRobustBridge`. -/
@[simp, grind =]
theorem doublyRobustBridge_apply [Fintype 𝒜] [DecidableEq 𝒜]
    (Z : Ω → 𝒵) (W : Ω → 𝒲) (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ)
    (q : 𝒵 × 𝒜 → ℝ) (h : 𝒲 × 𝒜 → ℝ) (ω : Ω) :
    doublyRobustBridge Z W A E Y q h ω =
      q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω - h (W ω, A ω)) +
        ∑ a : 𝒜, h (W ω, a) :=
  rfl

end Defs

/-! ### 2. Private Measure-Theoretic Helpers -/

section Helpers

private lemma sum_indicator_action {Ω 𝒜 : Type*} [Fintype 𝒜] (A : Ω → 𝒜) (f : Ω → ℝ) (ω : Ω) :
    ∑ a : 𝒜, (A ⁻¹' {a}).indicator f ω = f ω := by
  classical
  simp [Set.indicator]

private lemma indicator_target_factual_eq {Ω 𝒜 : Type*} [DecidableEq 𝒜]
    (A E : Ω → 𝒜) (Y : 𝒜 → Ω → ℝ) (a : 𝒜) (ω : Ω) :
    (A ⁻¹' {a}).indicator (fun ω' ↦ targetIndicator A E ω' * factualOutcome A Y ω') ω =
      (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω * (E ⁻¹' {a}).indicator (Y a) ω := by
  by_cases hA : A ω = a
  · by_cases hE : E ω = a
    · simp [Set.indicator, targetIndicator, factualOutcome, hA, hE]
    · have hAE : a ≠ E ω := Ne.symm hE
      simp [Set.indicator, targetIndicator, factualOutcome, hA, hE, hAE]
  · simp [Set.indicator, hA]

private lemma integral_mul_of_condExp_eq {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {f₁ f₂ : Ω → ℝ} {g : 𝒳 → ℝ}
    (hg : Measurable g) (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hgf₁ : Integrable (fun ω ↦ g (X ω) * f₁ ω) P)
    (hgf₂ : Integrable (fun ω ↦ g (X ω) * f₂ ω) P)
    (hce : P[f₁ | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      P[f₂ | MeasurableSpace.comap X inferInstance]) :
    ∫ ω, g (X ω) * f₁ ω ∂P = ∫ ω, g (X ω) * f₂ ω ∂P := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ g (X ω)) :=
    (hg.comp (comap_measurable X)).stronglyMeasurable
  have h1 : P[fun ω ↦ g (X ω) * f₁ ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ g (X ω) * P[f₁ | MeasurableSpace.comap X inferInstance] ω :=
    condExp_mul_of_stronglyMeasurable_left hsm hgf₁ hf₁
  have h2 : P[fun ω ↦ g (X ω) * f₂ ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ g (X ω) * P[f₂ | MeasurableSpace.comap X inferInstance] ω :=
    condExp_mul_of_stronglyMeasurable_left hsm hgf₂ hf₂
  have heq : P[fun ω ↦ g (X ω) * f₁ ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      P[fun ω ↦ g (X ω) * f₂ ω | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h1, h2, hce] with ω h1ω h2ω hceω
    rw [h1ω, h2ω, hceω]
  calc
    ∫ ω, g (X ω) * f₁ ω ∂P
        = ∫ ω, P[fun ω' ↦ g (X ω') * f₁ ω' | MeasurableSpace.comap X inferInstance] ω ∂P :=
          (integral_condExp hX.comap_le).symm
    _ = ∫ ω, P[fun ω' ↦ g (X ω') * f₂ ω' | MeasurableSpace.comap X inferInstance] ω ∂P :=
          integral_congr_ae heq
    _ = ∫ ω, g (X ω) * f₂ ω ∂P := integral_condExp hX.comap_le

private lemma integral_mul_of_condExp_eq_one {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {f : Ω → ℝ} {g : 𝒳 → ℝ}
    (hg : Measurable g) (hf : Integrable f P) (hg_int : Integrable (fun ω ↦ g (X ω)) P)
    (hgf : Integrable (fun ω ↦ g (X ω) * f ω) P)
    (hce : P[f | MeasurableSpace.comap X inferInstance] =ᵐ[P] 1) :
    ∫ ω, g (X ω) * f ω ∂P = ∫ ω, g (X ω) ∂P := by
  have h1 : P[(fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] =ᵐ[P] 1 := by
    rw [condExp_const hX.comap_le (1 : ℝ)]
    exact Filter.EventuallyEq.rfl
  have hce' : P[f | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      P[(fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] :=
    hce.trans h1.symm
  have hmul : ∫ ω, g (X ω) * f ω ∂P = ∫ ω, g (X ω) * (1 : ℝ) ∂P :=
    integral_mul_of_condExp_eq hX hg hf (integrable_const 1) hgf (by simpa using hg_int) hce'
  simpa using hmul

end Helpers

/-! ### 3. Inclusion of Latent Bridges into Observed Bridges -/

section BridgeInclusion

variable {Ω 𝒮 𝒵 𝒲 𝒜 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace 𝒮] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Every latent action bridge function is an observed action bridge function under conditional
independence `(Z, A) ⟂ W | S`. -/
theorem isObservedActionBridge_of_isLatentActionBridge
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {W : Ω → 𝒲} {A : Ω → 𝒜} {q : 𝒵 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hq : Measurable q)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) W P)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hLat : IsLatentActionBridge P S Z A q) :
    IsObservedActionBridge P W Z A q := by
  classical
  intro a
  have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  set f : Ω → ℝ := (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω))
  have hf_int : Integrable f P := hq_int.indicator hA_meas
  have hφ_meas : Measurable (fun p : 𝒵 × 𝒜 ↦ if p.2 = a then q p else 0) :=
    Measurable.ite (measurable_snd (measurableSet_singleton a)) hq measurable_const
  have hf_eq : f = (fun p : 𝒵 × 𝒜 ↦ if p.2 = a then q p else 0) ∘ (fun ω ↦ (Z ω, A ω)) := by
    ext ω; by_cases h : A ω = a <;> simp [f, h]
  have hf_meas : Measurable f := hf_eq ▸ hφ_meas.comp (hZ.prodMk hA)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hf_int
    (fun _ _ _ ↦ integrableOn_const) ?_ (stronglyMeasurable_const.aestronglyMeasurable)
  rintro s ⟨B, hB, rfl⟩ _
  have hB_meas : MeasurableSet (W ⁻¹' B) := hW hB
  let ψ : 𝒲 → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator hB
  have hCI_real : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le f (ψ ∘ W) P := by
    rw [hf_eq]
    exact hCI.comp hφ_meas hψ_meas
  have hψW_eq : ψ ∘ W = (W ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : W ω ∈ B <;> simp [ψ, Set.indicator, h]
  have hψW_int : Integrable (ψ ∘ W) P := hψW_eq ▸ (integrable_const (1 : ℝ)).indicator hB_meas
  have hprod_int : Integrable (fun ω ↦ f ω * (ψ ∘ W) ω) P := by
    have : (fun ω ↦ f ω * (ψ ∘ W) ω) = (W ⁻¹' B).indicator f := by
      ext ω; by_cases h : W ω ∈ B <;> simp [ψ, Set.indicator, h]
    exact this ▸ hf_int.indicator hB_meas
  have hfact := hCI_real.condExp_fun_mul_ae_eq hf_meas (hψ_meas.comp hW) hf_int hψW_int hprod_int
  have hlat_a : P[f | MeasurableSpace.comap S inferInstance] =ᵐ[P] 1 := hLat a
  have hce_eq : P[fun ω ↦ f ω * (ψ ∘ W) ω | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      P[ψ ∘ W | MeasurableSpace.comap S inferInstance] := by
    filter_upwards [hfact, hlat_a] with ω h1 h2
    rw [h1, h2, Pi.one_apply, one_mul]
  have hint_lhs : ∫ ω in W ⁻¹' B, (1 : ℝ) ∂P = ∫ ω, (ψ ∘ W) ω ∂P := by
    rw [hψW_eq, integral_indicator hB_meas]
  have hint_rhs : ∫ ω in W ⁻¹' B, f ω ∂P = ∫ ω, f ω * (ψ ∘ W) ω ∂P := by
    rw [← integral_indicator hB_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : W ω ∈ B <;> simp [ψ, Set.indicator, h]
  simp only [Pi.one_apply, hint_lhs, hint_rhs]
  rw [← integral_condExp hS.comap_le (f := ψ ∘ W),
    ← integral_condExp hS.comap_le (f := fun ω ↦ f ω * (ψ ∘ W) ω)]
  exact (integral_congr_ae hce_eq).symm

/-- Every latent outcome bridge function is an observed outcome bridge function under conditional
independence `(Z, A) ⟂ (W, E, Y) | S`. -/
theorem isObservedOutcomeBridge_of_isLatentOutcomeBridge [DecidableEq 𝒜]
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hE : Measurable E) (hY : ∀ a, Measurable (Y a)) (hh : Measurable h)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (W ω, E ω, fun a ↦ Y a ω)) P)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (hLat : IsLatentOutcomeBridge P S W E Y h) :
    IsObservedOutcomeBridge P Z W A E Y h := by
  classical
  intro a
  have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  have hE_meas : MeasurableSet (E ⁻¹' {a}) := hE (measurableSet_singleton a)
  set f₁ : Ω → ℝ := (A ⁻¹' {a}).indicator (fun ω ↦ h (W ω, A ω))
  set f₂ : Ω → ℝ := (A ⁻¹' {a}).indicator (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω)
  have hf₁_eq : f₁ = (A ⁻¹' {a}).indicator (fun ω ↦ h (W ω, a)) := by
    ext ω; by_cases hω : A ω = a <;> simp [f₁, Set.indicator, hω]
  have hf₂_eq : f₂ = (A ⁻¹' {a}).indicator ((E ⁻¹' {a}).indicator (Y a)) := by
    ext ω
    rw [show f₂ ω = (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω * (E ⁻¹' {a}).indicator (Y a) ω from
      indicator_target_factual_eq A E Y a ω]
    by_cases hω : A ω = a <;> simp [Set.indicator, hω]
  have hf₁_int : Integrable f₁ P := hf₁_eq ▸ (hh_int a).indicator hA_meas
  have hf₂_int : Integrable f₂ P := hf₂_eq ▸ ((hY_int a).indicator hE_meas).indicator hA_meas
  refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hf₂_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  rintro s ⟨B, hB, rfl⟩ _
  have hs_mZ : MeasurableSet[MeasurableSpace.comap Z inferInstance] (Z ⁻¹' B) := ⟨B, hB, rfl⟩
  rw [setIntegral_condExp hZ.comap_le hf₁_int hs_mZ]
  let φ : 𝒵 × 𝒜 → ℝ := fun p ↦ if p.1 ∈ B ∧ p.2 = a then 1 else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite ((measurable_fst hB).inter (measurable_snd (measurableSet_singleton a)))
      measurable_const measurable_const
  let ψ₁ : 𝒲 × 𝒜 × (𝒜 → ℝ) → ℝ := fun p ↦ h (p.1, a)
  have hψ₁_meas : Measurable ψ₁ := hh.comp (measurable_fst.prodMk measurable_const)
  let ψ₂ : 𝒲 × 𝒜 × (𝒜 → ℝ) → ℝ := fun p ↦ if p.2.1 = a then p.2.2 a else 0
  have hψ₂_meas : Measurable ψ₂ :=
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
      ((measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)) measurable_const
  have hφZA_eq : (φ ∘ fun ω ↦ (Z ω, A ω)) = (Z ⁻¹' B ∩ A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : Z ω ∈ B <;> by_cases h2 : A ω = a <;> simp [φ, Set.indicator, h1, h2]
  have hφZA_meas : Measurable (φ ∘ fun ω ↦ (Z ω, A ω)) := hφ_meas.comp (hZ.prodMk hA)
  have hφZA_int : Integrable (φ ∘ fun ω ↦ (Z ω, A ω)) P :=
    hφZA_eq ▸ (integrable_const (1 : ℝ)).indicator ((hZ hB).inter hA_meas)
  have hR_meas : Measurable (fun ω ↦ (W ω, E ω, fun b ↦ Y b ω)) :=
    hW.prodMk (hE.prodMk (Measurable.of_eval hY))
  have hψ₁R_eq : (ψ₁ ∘ fun ω ↦ (W ω, E ω, fun b ↦ Y b ω)) = fun ω ↦ h (W ω, a) := rfl
  have hψ₂R_eq : (ψ₂ ∘ fun ω ↦ (W ω, E ω, fun b ↦ Y b ω)) = (E ⁻¹' {a}).indicator (Y a) := by
    ext ω; by_cases hω : E ω = a <;> simp [ψ₂, Set.indicator, hω]
  have hprod₁_eq : (fun ω ↦ (φ ∘ fun ω' ↦ (Z ω', A ω')) ω *
      (ψ₁ ∘ fun ω' ↦ (W ω', E ω', fun b ↦ Y b ω')) ω) = (Z ⁻¹' B).indicator f₁ := by
    ext ω; by_cases h1 : Z ω ∈ B <;> by_cases h2 : A ω = a <;>
      simp [φ, ψ₁, f₁, Set.indicator, h1, h2]
  have hprod₂_eq : (fun ω ↦ (φ ∘ fun ω' ↦ (Z ω', A ω')) ω *
      (ψ₂ ∘ fun ω' ↦ (W ω', E ω', fun b ↦ Y b ω')) ω) = (Z ⁻¹' B).indicator f₂ := by
    ext ω
    rw [hφZA_eq, hψ₂R_eq, hf₂_eq]
    by_cases h1 : Z ω ∈ B <;> by_cases h2 : A ω = a <;> simp [Set.indicator, h1, h2]
  have hCI₁ := hCI.comp hφ_meas hψ₁_meas
  have hCI₂ := hCI.comp hφ_meas hψ₂_meas
  have hfact₁ := hCI₁.condExp_fun_mul_ae_eq hφZA_meas (hψ₁_meas.comp hR_meas)
    hφZA_int (hh_int a) (hprod₁_eq ▸ hf₁_int.indicator (hZ hB))
  have hfact₂ := hCI₂.condExp_fun_mul_ae_eq hφZA_meas (hψ₂_meas.comp hR_meas)
    hφZA_int (hψ₂R_eq ▸ (hY_int a).indicator hE_meas) (hprod₂_eq ▸ hf₂_int.indicator (hZ hB))
  have hlat_a : P[fun ω ↦ h (W ω, a) | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      P[(E ⁻¹' {a}).indicator (Y a) | MeasurableSpace.comap S inferInstance] := hLat a
  have hce_eq : P[(Z ⁻¹' B).indicator f₁ | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      P[(Z ⁻¹' B).indicator f₂ | MeasurableSpace.comap S inferInstance] := by
    rw [← hprod₁_eq, ← hprod₂_eq]
    filter_upwards [hfact₁, hfact₂, hlat_a] with ω h1 h2 h3
    rw [h1, h2, hψ₁R_eq, hψ₂R_eq, h3]
  rw [← integral_indicator (hZ hB), ← integral_indicator (hZ hB),
    ← integral_condExp hS.comap_le (f := (Z ⁻¹' B).indicator f₁),
    ← integral_condExp hS.comap_le (f := (Z ⁻¹' B).indicator f₂)]
  exact integral_congr_ae hce_eq

end BridgeInclusion

/-! ### 4. Identification Theorems: IS, Regression, Cross-Bridge, and Doubly Robust -/

section Identification

variable {Ω 𝒮 𝒵 𝒲 𝒜 : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Importance-sampling identification using a latent action bridge function:
`E[q(Z, A) 1_{A = E} Y(A)] = E[Y(E)]`. -/
theorem integral_actionBridge_mul_target_eq [StandardBorelSpace Ω]
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒵] [Finite 𝒜] [DecidableEq 𝒜]
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ} {q : 𝒵 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hA : Measurable A) (hE : Measurable E)
    (hY : ∀ a, Measurable (Y a)) (hq : Measurable q)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (E ω, fun a ↦ Y a ω)) P)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (hprod_int : Integrable
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P)
    (hBridge : IsLatentActionBridge P S Z A q) :
    ∫ ω, q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) ∂P =
      ∫ ω, targetOutcome E Y ω ∂P := by
  let _ := Fintype.ofFinite 𝒜
  have hdecomp_lhs :
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) =
        fun ω ↦ ∑ a : 𝒜, (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω *
          (E ⁻¹' {a}).indicator (Y a) ω := by
    ext ω
    rw [← sum_indicator_action A
      (fun ω' ↦ q (Z ω', A ω') * (targetIndicator A E ω' * factualOutcome A Y ω')) ω]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : A ω = a
    · by_cases h2 : E ω = a
      · simp [Set.indicator, targetIndicator, factualOutcome, h1, h2]
      · simp [Set.indicator, targetIndicator, factualOutcome, h1, h2, Ne.symm h2]
    · simp [Set.indicator, h1]
  have hdecomp_rhs : targetOutcome E Y = fun ω ↦ ∑ a : 𝒜, (E ⁻¹' {a}).indicator (Y a) ω := by
    ext ω
    simp [targetOutcome, Set.indicator]
  have hterm_int : ∀ a : 𝒜, Integrable (fun ω ↦
      (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω * (E ⁻¹' {a}).indicator (Y a) ω) P := by
    intro a
    have heq : (fun ω ↦ (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω *
        (E ⁻¹' {a}).indicator (Y a) ω) =
        (A ⁻¹' {a}).indicator
          (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) := by
      ext ω
      by_cases h1 : A ω = a
      · by_cases h2 : E ω = a
        · simp [Set.indicator, targetIndicator, factualOutcome, h1, h2]
        · simp [Set.indicator, targetIndicator, factualOutcome, h1, h2, Ne.symm h2]
      · simp [Set.indicator, h1]
    exact heq ▸ hprod_int.indicator (hA (measurableSet_singleton a))
  rw [hdecomp_lhs, hdecomp_rhs,
    integral_finsetSum _ (fun a _ ↦ hterm_int a),
    integral_finsetSum _ (fun a _ ↦ (hY_int a).indicator (hE (measurableSet_singleton a)))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let φ : 𝒵 × 𝒜 → ℝ := fun p ↦ if p.2 = a then q p else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurable_snd (measurableSet_singleton a)) hq measurable_const
  let ψ : 𝒜 × (𝒜 → ℝ) → ℝ := fun p ↦ if p.1 = a then p.2 a else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite (measurable_fst (measurableSet_singleton a))
      ((measurable_pi_apply a).comp measurable_snd) measurable_const
  have hφ_eq : (φ ∘ fun ω ↦ (Z ω, A ω)) = (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) := by
    ext ω; by_cases h : A ω = a <;> simp [φ, Set.indicator, h]
  have hψ_eq : (ψ ∘ fun ω ↦ (E ω, fun b ↦ Y b ω)) = (E ⁻¹' {a}).indicator (Y a) := by
    ext ω; by_cases h : E ω = a <;> simp [ψ, Set.indicator, h]
  have hφ_apply : ∀ ω, φ (Z ω, A ω) = (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω :=
    fun ω ↦ congrFun hφ_eq ω
  have hψ_apply : ∀ ω, ψ (E ω, fun b ↦ Y b ω) = (E ⁻¹' {a}).indicator (Y a) ω :=
    fun ω ↦ congrFun hψ_eq ω
  have hR_meas : Measurable (fun ω ↦ (E ω, fun b ↦ Y b ω)) :=
    hE.prodMk (Measurable.of_eval hY)
  have hCIa := hCI.comp hφ_meas hψ_meas
  have hfact := hCIa.condExp_fun_mul_ae_eq (hφ_meas.comp (hZ.prodMk hA)) (hψ_meas.comp hR_meas)
    (hφ_eq ▸ hq_int.indicator (hA (measurableSet_singleton a)))
    (hψ_eq ▸ (hY_int a).indicator (hE (measurableSet_singleton a)))
    (by simpa [Function.comp_apply, hφ_apply, hψ_apply] using hterm_int a)
  have hlat_a := hBridge a
  have hce : P[fun ω ↦ (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω *
      (E ⁻¹' {a}).indicator (Y a) ω | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      P[(E ⁻¹' {a}).indicator (Y a) | MeasurableSpace.comap S inferInstance] := by
    filter_upwards [hfact, hlat_a] with ω h1 h2
    simp only [Function.comp_apply, hφ_apply, hψ_apply] at h1
    rw [hφ_eq, hψ_eq] at h1
    rw [h1, h2, Pi.one_apply, one_mul]
  rw [← integral_condExp hS.comap_le,
    ← integral_condExp hS.comap_le (f := (E ⁻¹' {a}).indicator (Y a))]
  exact integral_congr_ae hce

/-- Outcome-regression identification using a latent outcome bridge function:
`E[∑ a, h(W, a)] = E[Y(E)]`. -/
theorem integral_outcomeBridge_sum_eq [MeasurableSpace 𝒮] [Fintype 𝒜]
    {S : Ω → 𝒮} {W : Ω → 𝒲} {E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hS : Measurable S)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (hE : Measurable E)
    (hBridge : IsLatentOutcomeBridge P S W E Y h) :
    ∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P = ∫ ω, targetOutcome E Y ω ∂P := by
  classical
  have hdecomp_rhs : targetOutcome E Y = fun ω ↦ ∑ a : 𝒜, (E ⁻¹' {a}).indicator (Y a) ω := by
    ext ω
    simp [targetOutcome, Set.indicator]
  rw [hdecomp_rhs, integral_finsetSum _ (fun a _ ↦ hh_int a),
    integral_finsetSum _ (fun a _ ↦ (hY_int a).indicator (hE (measurableSet_singleton a)))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← integral_condExp hS.comap_le (f := fun ω ↦ h (W ω, a)),
    ← integral_condExp hS.comap_le (f := (E ⁻¹' {a}).indicator (Y a))]
  exact integral_congr_ae (hBridge a)

/-- Action-bridge orthogonality: if `q` is an observed action bridge, then for any measurable
`h : 𝒲 × 𝒜 → ℝ` (with integrable terms), `E[q(Z, A) h(W, A)] = E[∑ a, h(W, a)]`. -/
theorem integral_observedActionBridge_mul_outcome_eq_sum [MeasurableSpace 𝒲] [Fintype 𝒜]
    {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → 𝒜} {q : 𝒵 × 𝒜 → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hW : Measurable W) (hA : Measurable A) (hh : Measurable h)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hqh_int : Integrable (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) P)
    (hqBridge : IsObservedActionBridge P W Z A q) :
    ∫ ω, q (Z ω, A ω) * h (W ω, A ω) ∂P = ∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P := by
  classical
  have hdecomp : (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) =
      fun ω ↦ ∑ a : 𝒜, h (W ω, a) * (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω := by
    ext ω
    rw [← sum_indicator_action A (fun ω' ↦ q (Z ω', A ω') * h (W ω', A ω')) ω]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : A ω = a <;> simp [Set.indicator, h1, mul_comm]
  have hterm_int : ∀ a : 𝒜,
      Integrable (fun ω ↦ h (W ω, a) * (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω) P := by
    intro a
    have heq : (fun ω ↦ h (W ω, a) * (A ⁻¹' {a}).indicator (fun ω' ↦ q (Z ω', A ω')) ω) =
        (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) := by
      ext ω; by_cases h1 : A ω = a <;> simp [Set.indicator, h1, mul_comm]
    exact heq ▸ hqh_int.indicator (hA (measurableSet_singleton a))
  rw [hdecomp, integral_finsetSum _ (fun a _ ↦ hterm_int a),
    integral_finsetSum _ (fun a _ ↦ hh_int a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact integral_mul_of_condExp_eq_one hW (hh.comp (measurable_id.prodMk measurable_const))
    (hq_int.indicator (hA (measurableSet_singleton a))) (hh_int a) (hterm_int a) (hqBridge a)

/-- Outcome-bridge orthogonality: if `h` is an observed outcome bridge, then for any measurable
`q : 𝒵 × 𝒜 → ℝ` (with integrable terms), `E[q(Z, A) h(W, A)] = E[q(Z, A) 1_{A = E} Y(A)]`. -/
theorem integral_action_mul_observedOutcomeBridge_eq [MeasurableSpace 𝒵] [Finite 𝒜] [DecidableEq 𝒜]
    {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ}
    {q : 𝒵 × 𝒜 → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hZ : Measurable Z) (hA : Measurable A) (hq : Measurable q)
    (hh_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P)
    (hqh_int : Integrable (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) P)
    (hqtY_int : Integrable
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P)
    (hhBridge : IsObservedOutcomeBridge P Z W A E Y h) :
    ∫ ω, q (Z ω, A ω) * h (W ω, A ω) ∂P =
      ∫ ω, q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) ∂P := by
  let _ := Fintype.ofFinite 𝒜
  have hdecomp₁ : (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) =
      fun ω ↦ ∑ a : 𝒜, q (Z ω, a) * (A ⁻¹' {a}).indicator (fun ω' ↦ h (W ω', A ω')) ω := by
    ext ω
    rw [← sum_indicator_action A (fun ω' ↦ q (Z ω', A ω') * h (W ω', A ω')) ω]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : A ω = a <;> simp [Set.indicator, h1]
  have hdecomp₂ : (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) =
      fun ω ↦ ∑ a : 𝒜, q (Z ω, a) *
        (A ⁻¹' {a}).indicator (fun ω' ↦ targetIndicator A E ω' * factualOutcome A Y ω') ω := by
    ext ω
    rw [← sum_indicator_action A
      (fun ω' ↦ q (Z ω', A ω') * (targetIndicator A E ω' * factualOutcome A Y ω')) ω]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : A ω = a <;> simp [Set.indicator, h1]
  have hterm₁_int : ∀ a : 𝒜,
      Integrable (fun ω ↦ q (Z ω, a) * (A ⁻¹' {a}).indicator (fun ω' ↦ h (W ω', A ω')) ω) P := by
    intro a
    have heq : (fun ω ↦ q (Z ω, a) * (A ⁻¹' {a}).indicator (fun ω' ↦ h (W ω', A ω')) ω) =
        (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) := by
      ext ω; by_cases h1 : A ω = a <;> simp [Set.indicator, h1]
    exact heq ▸ hqh_int.indicator (hA (measurableSet_singleton a))
  have hterm₂_int : ∀ a : 𝒜,
      Integrable (fun ω ↦ q (Z ω, a) *
        (A ⁻¹' {a}).indicator (fun ω' ↦ targetIndicator A E ω' * factualOutcome A Y ω') ω) P := by
    intro a
    have heq : (fun ω ↦ q (Z ω, a) *
        (A ⁻¹' {a}).indicator (fun ω' ↦ targetIndicator A E ω' * factualOutcome A Y ω') ω) =
        (A ⁻¹' {a}).indicator
          (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) := by
      ext ω; by_cases h1 : A ω = a <;> simp [Set.indicator, h1]
    exact heq ▸ hqtY_int.indicator (hA (measurableSet_singleton a))
  rw [hdecomp₁, hdecomp₂,
    integral_finsetSum _ (fun a _ ↦ hterm₁_int a),
    integral_finsetSum _ (fun a _ ↦ hterm₂_int a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact integral_mul_of_condExp_eq hZ (hq.comp (measurable_id.prodMk measurable_const))
    (hh_int.indicator (hA (measurableSet_singleton a)))
    (htY_int.indicator (hA (measurableSet_singleton a)))
    (hterm₁_int a) (hterm₂_int a) (hhBridge a)

/-- Cross-bridge orthogonality: any observed action bridge `q` and any observed outcome bridge `h`
yield identical policy-value functionals. -/
theorem integral_actionBridge_mul_target_eq_sum_outcomeBridge
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Fintype 𝒜] [DecidableEq 𝒜]
    {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ}
    {q : 𝒵 × 𝒜 → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hq : Measurable q) (hh : Measurable h)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hhA_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P)
    (hqh_int : Integrable (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) P)
    (hqtY_int : Integrable
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P)
    (hqBridge : IsObservedActionBridge P W Z A q)
    (hhBridge : IsObservedOutcomeBridge P Z W A E Y h) :
    ∫ ω, q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) ∂P =
      ∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P := by
  rw [← integral_action_mul_observedOutcomeBridge_eq hZ hA hq hhA_int htY_int hqh_int hqtY_int
    hhBridge]
  exact integral_observedActionBridge_mul_outcome_eq_sum hW hA hh hq_int hh_int hqh_int hqBridge

/-- Observed importance-sampling identification: any observed action bridge identifies the target
outcome expectation whenever a latent outcome bridge exists. -/
theorem integral_observedActionBridge_mul_target_eq [StandardBorelSpace Ω]
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Finite 𝒜] [DecidableEq 𝒜]
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ}
    {q : 𝒵 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hE : Measurable E) (hY : ∀ a, Measurable (Y a)) (hq : Measurable q)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (W ω, E ω, fun a ↦ Y a ω)) P)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P)
    (hqtY_int : Integrable
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P)
    (hqBridge : IsObservedActionBridge P W Z A q)
    (hLatH : ∃ h₀ : 𝒲 × 𝒜 → ℝ, Measurable h₀ ∧
      (∀ a, Integrable (fun ω ↦ h₀ (W ω, a)) P) ∧
      Integrable (fun ω ↦ h₀ (W ω, A ω)) P ∧
      Integrable (fun ω ↦ q (Z ω, A ω) * h₀ (W ω, A ω)) P ∧
      IsLatentOutcomeBridge P S W E Y h₀) :
    ∫ ω, q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) ∂P =
      ∫ ω, targetOutcome E Y ω ∂P := by
  let _ := Fintype.ofFinite 𝒜
  rcases hLatH with ⟨h₀, hh₀_meas, hh₀_int, hh₀A_int, hqh₀_int, hh₀_lat⟩
  have hh₀_obs : IsObservedOutcomeBridge P Z W A E Y h₀ :=
    isObservedOutcomeBridge_of_isLatentOutcomeBridge hS hZ hW hA hE hY hh₀_meas hCI hh₀_int
      hY_int hh₀_lat
  rw [integral_actionBridge_mul_target_eq_sum_outcomeBridge hZ hW hA hq hh₀_meas hq_int hh₀_int
    hh₀A_int htY_int hqh₀_int hqtY_int hqBridge hh₀_obs]
  exact integral_outcomeBridge_sum_eq hS hh₀_int hY_int hE hh₀_lat

/-- Observed regression identification: any observed outcome bridge identifies the target outcome
expectation whenever a latent action bridge exists. -/
theorem integral_observedOutcomeBridge_sum_eq [StandardBorelSpace Ω]
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Fintype 𝒜] [DecidableEq 𝒜]
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ}
    {h : 𝒲 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hE : Measurable E) (hY : ∀ a, Measurable (Y a)) (hh : Measurable h)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (W ω, E ω, fun a ↦ Y a ω)) P)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hhA_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P)
    (hhBridge : IsObservedOutcomeBridge P Z W A E Y h)
    (hLatQ : ∃ q₀ : 𝒵 × 𝒜 → ℝ, Measurable q₀ ∧
      Integrable (fun ω ↦ q₀ (Z ω, A ω)) P ∧
      Integrable (fun ω ↦ q₀ (Z ω, A ω) * h (W ω, A ω)) P ∧
      Integrable
        (fun ω ↦ q₀ (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P ∧
      IsLatentActionBridge P S Z A q₀) :
    ∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P = ∫ ω, targetOutcome E Y ω ∂P := by
  rcases hLatQ with ⟨q₀, hq₀_meas, hq₀_int, hq₀h_int, hq₀tY_int, hq₀_lat⟩
  have hCI_W : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) W P :=
    hCI.comp measurable_id measurable_fst
  have hCI_EY : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (E ω, fun a ↦ Y a ω)) P :=
    hCI.comp measurable_id measurable_snd
  have hq₀_obs : IsObservedActionBridge P W Z A q₀ :=
    isObservedActionBridge_of_isLatentActionBridge hS hZ hW hA hq₀_meas hCI_W hq₀_int hq₀_lat
  rw [← integral_actionBridge_mul_target_eq_sum_outcomeBridge hZ hW hA hq₀_meas hh hq₀_int hh_int
    hhA_int htY_int hq₀h_int hq₀tY_int hq₀_obs hhBridge]
  exact integral_actionBridge_mul_target_eq hS hZ hA hE hY hq₀_meas hCI_EY hq₀_int hY_int
    hq₀tY_int hq₀_lat

/-- Doubly robust identification: the expectation of `doublyRobustBridge Z W A E Y q h` equals
`E[Y(E)]` whenever *either* `q` is an observed action bridge (and a latent outcome bridge exists)
*or* `h` is an observed outcome bridge (and a latent action bridge exists). -/
theorem integral_doublyRobustBridge_eq [StandardBorelSpace Ω]
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Fintype 𝒜] [DecidableEq 𝒜]
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ}
    {q : 𝒵 × 𝒜 → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hE : Measurable E) (hY : ∀ a, Measurable (Y a)) (hq : Measurable q) (hh : Measurable h)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (W ω, E ω, fun a ↦ Y a ω)) P)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hhA_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P)
    (hqh_int : Integrable (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) P)
    (hqtY_int : Integrable
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P)
    (hLatQ : ∃ q₀ : 𝒵 × 𝒜 → ℝ, Measurable q₀ ∧
      Integrable (fun ω ↦ q₀ (Z ω, A ω)) P ∧
      Integrable (fun ω ↦ q₀ (Z ω, A ω) * h (W ω, A ω)) P ∧
      Integrable
        (fun ω ↦ q₀ (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P ∧
      IsLatentActionBridge P S Z A q₀)
    (hLatH : ∃ h₀ : 𝒲 × 𝒜 → ℝ, Measurable h₀ ∧
      (∀ a, Integrable (fun ω ↦ h₀ (W ω, a)) P) ∧
      Integrable (fun ω ↦ h₀ (W ω, A ω)) P ∧
      Integrable (fun ω ↦ q (Z ω, A ω) * h₀ (W ω, A ω)) P ∧
      IsLatentOutcomeBridge P S W E Y h₀)
    (hEither : IsObservedActionBridge P W Z A q ∨ IsObservedOutcomeBridge P Z W A E Y h) :
    ∫ ω, doublyRobustBridge Z W A E Y q h ω ∂P = ∫ ω, targetOutcome E Y ω ∂P := by
  have hsum_int : Integrable (fun ω ↦ ∑ a : 𝒜, h (W ω, a)) P :=
    integrable_finsetSum _ fun a _ ↦ hh_int a
  have hsplit : ∫ ω, doublyRobustBridge Z W A E Y q h ω ∂P =
      (∫ ω, q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) ∂P) -
      (∫ ω, q (Z ω, A ω) * h (W ω, A ω) ∂P) +
      (∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P) := by
    have hfun : doublyRobustBridge Z W A E Y q h =
        fun ω ↦ (q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) -
          q (Z ω, A ω) * h (W ω, A ω)) + ∑ a : 𝒜, h (W ω, a) := by
      ext ω; simp [doublyRobustBridge, mul_sub]
    rw [hfun]
    exact (integral_add (hqtY_int.sub hqh_int) hsum_int).trans
      (congrArg (· + ∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P) (integral_sub hqtY_int hqh_int))
  rw [hsplit]
  rcases hEither with hqBridge | hhBridge
  · rw [integral_observedActionBridge_mul_outcome_eq_sum hW hA hh hq_int hh_int hqh_int hqBridge,
      sub_add_cancel]
    exact integral_observedActionBridge_mul_target_eq hS hZ hW hA hE hY hq hCI hq_int hY_int
      htY_int hqtY_int hqBridge hLatH
  · rw [integral_action_mul_observedOutcomeBridge_eq hZ hA hq hhA_int htY_int hqh_int hqtY_int
      hhBridge, sub_self, zero_add]
    exact integral_observedOutcomeBridge_sum_eq hS hZ hW hA hE hY hh hCI hh_int hhA_int hY_int
      htY_int hhBridge hLatQ

/-- Doubly robust identification directly from *either* a latent action bridge *or* a latent
outcome bridge, without requiring existence of the companion bridge. -/
theorem integral_doublyRobustBridge_eq_of_latent [StandardBorelSpace Ω]
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Fintype 𝒜] [DecidableEq 𝒜]
    {S : Ω → 𝒮} {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ}
    {q : 𝒵 × 𝒜 → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hS : Measurable S) (hZ : Measurable Z) (hW : Measurable W) (hA : Measurable A)
    (hE : Measurable E) (hY : ∀ a, Measurable (Y a)) (hq : Measurable q) (hh : Measurable h)
    (hCI : CondIndepFun (MeasurableSpace.comap S inferInstance) hS.comap_le
      (fun ω ↦ (Z ω, A ω)) (fun ω ↦ (W ω, E ω, fun a ↦ Y a ω)) P)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hh_int : ∀ a, Integrable (fun ω ↦ h (W ω, a)) P)
    (hhA_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (hY_int : ∀ a, Integrable (Y a) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P)
    (hqh_int : Integrable (fun ω ↦ q (Z ω, A ω) * h (W ω, A ω)) P)
    (hqtY_int : Integrable
      (fun ω ↦ q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω)) P)
    (hEither : IsLatentActionBridge P S Z A q ∨ IsLatentOutcomeBridge P S W E Y h) :
    ∫ ω, doublyRobustBridge Z W A E Y q h ω ∂P = ∫ ω, targetOutcome E Y ω ∂P := by
  have hsum_int : Integrable (fun ω ↦ ∑ a : 𝒜, h (W ω, a)) P :=
    integrable_finsetSum _ fun a _ ↦ hh_int a
  have hsplit : ∫ ω, doublyRobustBridge Z W A E Y q h ω ∂P =
      (∫ ω, q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) ∂P) -
      (∫ ω, q (Z ω, A ω) * h (W ω, A ω) ∂P) +
      (∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P) := by
    have hfun : doublyRobustBridge Z W A E Y q h =
        fun ω ↦ (q (Z ω, A ω) * (targetIndicator A E ω * factualOutcome A Y ω) -
          q (Z ω, A ω) * h (W ω, A ω)) + ∑ a : 𝒜, h (W ω, a) := by
      ext ω; simp [doublyRobustBridge, mul_sub]
    rw [hfun]
    exact (integral_add (hqtY_int.sub hqh_int) hsum_int).trans
      (congrArg (· + ∫ ω, ∑ a : 𝒜, h (W ω, a) ∂P) (integral_sub hqtY_int hqh_int))
  rw [hsplit]
  rcases hEither with hqLat | hhLat
  · have hqObs := isObservedActionBridge_of_isLatentActionBridge hS hZ hW hA hq
      (hCI.comp measurable_id measurable_fst) hq_int hqLat
    rw [integral_observedActionBridge_mul_outcome_eq_sum hW hA hh hq_int hh_int hqh_int hqObs,
      sub_add_cancel]
    exact integral_actionBridge_mul_target_eq hS hZ hA hE hY hq
      (hCI.comp measurable_id measurable_snd) hq_int hY_int hqtY_int hqLat
  · have hhObs := isObservedOutcomeBridge_of_isLatentOutcomeBridge hS hZ hW hA hE hY hh hCI
      hh_int hY_int hhLat
    rw [integral_action_mul_observedOutcomeBridge_eq hZ hA hq hhA_int htY_int hqh_int hqtY_int
      hhObs, sub_self, zero_add]
    exact integral_outcomeBridge_sum_eq hS hh_int hY_int hE hhLat

end Identification

end ProbabilityTheory

end
