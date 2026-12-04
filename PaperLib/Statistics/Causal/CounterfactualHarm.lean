/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Causal.PotentialOutcome

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Counterfactual Harm, Safety Labels, Fréchet--Hoeffding Bounds, and Welfare--Harm Ratios

Measure-theoretic foundations for counterfactual harm in binary potential-outcome models on
arbitrary measurable spaces: individual harm (`isHarmed`), policy harm events and rates
(`harmEvent`, `harmRate`), threshold policies (`thresholdPolicy`), oracle and observable proxy
safety labels (`oracleSafetyLabel`, `proxySafetyLabel`), policy welfare and power (`policyWelfare`,
`policyPower`), sharp Fréchet--Hoeffding partial-identification bounds (`frechetHarmUpperBound`,
`condExp_harm_ae_le_frechetHarmUpperBound`, `harmRate_le_integral_frechetHarmUpperBound`,
`exists_binaryPotentialOutcome_attaining_frechetHarmUpperBound`), the extended-real welfare-to-harm
ratio (`welfareHarmRatio`), and non-degenerate witnesses (`exists_harmRate_and_proxy_witness`).

All results use only standard Lean axioms.

## Main definitions

- `ProbabilityTheory.isHarmed`: counterfactual harm predicate `Y true ω < Y false ω`.
- `ProbabilityTheory.harmEvent`, `ProbabilityTheory.harmRate`: policy-induced harm event and its
  real-valued measure.
- `ProbabilityTheory.thresholdPolicy`: deterministic threshold policy `p ω ≤ α`.
- `ProbabilityTheory.oracleSafetyLabel`, `ProbabilityTheory.proxySafetyLabel`: oracle and
  observable proxy safety labels.
- `ProbabilityTheory.policyWelfare`, `ProbabilityTheory.policyPower`: policy welfare and treatment
  power.
- `ProbabilityTheory.frechetHarmUpperBound`: sharp Fréchet--Hoeffding harm upper bound
  `min (1 - μ₁ x) (μ₀ x)`.
- `ProbabilityTheory.welfareHarmRatio`: extended-real welfare-to-harm ratio in `EReal`.

## Main results

- `ProbabilityTheory.proxySafetyLabel_le_oracleSafetyLabel`: pointwise dominance of the proxy
  safety label by the oracle safety label under consistency.
- `ProbabilityTheory.policyWelfare_eq_add_integral_cate`: conditional treatment-effect
  decomposition of policy welfare.
- `ProbabilityTheory.measureReal_harm_le_min`,
  `ProbabilityTheory.condExp_harm_ae_le_frechetHarmUpperBound`,
  `ProbabilityTheory.harmRate_le_integral_frechetHarmUpperBound`: marginal, conditional, and
  policy-level Fréchet--Hoeffding upper bounds on counterfactual harm.
- `ProbabilityTheory.exists_binaryPotentialOutcome_attaining_frechetHarmUpperBound`: sharpness of
  the binary Fréchet--Hoeffding upper bound.
- `ProbabilityTheory.welfareHarmRatio_lt_coe_iff`, `ProbabilityTheory.welfareHarmRatio_le_coe_iff`:
  threshold equivalences for the extended-real welfare-to-harm ratio.

## References

- Nathan Kallus, *What's the Harm? Sharp Bounds on the Fraction Negatively Affected by Treatment*,
  NeurIPS 2022, doi:10.52202/068431-1164.
- Jin Tian and Judea Pearl, *Probabilities of causation: Bounds and identification*,
  Annals of Mathematics and Artificial Intelligence 28 (2000), doi:10.1023/A:1018912507879.
- Guido W. Imbens and Donald B. Rubin, *Causal Inference for Statistics, Social, and Biomedical
  Sciences*, Cambridge University Press, 2015, doi:10.1017/CBO9781139025751.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

public section

private lemma indicator_one_mul_eq_indicator {Ω : Type*} (s : Set Ω) (g : Ω → ℝ) :
    (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * g ω) = s.indicator g := by
  ext ω; by_cases h : ω ∈ s <;> simp [h]

section BinaryHarmAndThreshold

variable {Ω : Type*}

/-- A unit `ω` is counterfactually harmed by treatment when $Y_1(\omega) < Y_0(\omega)$. -/
@[expose] def isHarmed (Y : Bool → Ω → Bool) (ω : Ω) : Prop := Y true ω < Y false ω

/-- Definitional equality for `ProbabilityTheory.isHarmed`. -/
theorem isHarmed_def (Y : Bool → Ω → Bool) (ω : Ω) : isHarmed Y ω = (Y true ω < Y false ω) := rfl

/-- Binary characterization of `isHarmed`: $Y_1(\omega) = \mathrm{false}$ and
$Y_0(\omega) = \mathrm{true}$. -/
@[simp] theorem isHarmed_iff (Y : Bool → Ω → Bool) (ω : Ω) :
    isHarmed Y ω ↔ Y true ω = false ∧ Y false ω = true := by
  cases h₁ : Y true ω <;> cases h₀ : Y false ω <;> simp [isHarmed, h₁, h₀]

/-- Event that policy `π` causes counterfactual harm: $Y_{\pi(\omega)}(\omega) < Y_0(\omega)$. -/
@[expose] def harmEvent (π : Ω → Bool) (Y : Bool → Ω → Bool) : Set Ω :=
  {ω | realizedOutcome π Y ω < Y false ω}

/-- Definitional equality for `ProbabilityTheory.harmEvent`. -/
theorem harmEvent_def (π : Ω → Bool) (Y : Bool → Ω → Bool) :
    harmEvent π Y = {ω | realizedOutcome π Y ω < Y false ω} := rfl

/-- A unit lies in `harmEvent π Y` iff it is counterfactually harmed and treated by `π`. -/
theorem harmEvent_eq (π : Ω → Bool) (Y : Bool → Ω → Bool) :
    harmEvent π Y = {ω | isHarmed Y ω ∧ π ω = true} := by
  ext ω; cases hπ : π ω <;> cases h₁ : Y true ω <;> cases h₀ : Y false ω <;>
    simp [harmEvent, isHarmed, hπ, h₁, h₀]

/-- Binary coordinate characterization of `harmEvent π Y`. -/
theorem harmEvent_eq_binary (π : Ω → Bool) (Y : Bool → Ω → Bool) :
    harmEvent π Y = {ω | Y true ω = false ∧ Y false ω = true ∧ π ω = true} := by
  ext ω; rw [harmEvent_eq]; simp [isHarmed_iff, and_assoc]

/-- Deterministic threshold policy assigning treatment whenever $p(\omega) \le \alpha$. -/
@[expose] noncomputable def thresholdPolicy (p : Ω → ℝ) (α : ℝ) (ω : Ω) : Bool := by
  classical exact decide (p ω ≤ α)

/-- Definitional equality for `ProbabilityTheory.thresholdPolicy`. -/
theorem thresholdPolicy_def (p : Ω → ℝ) (α : ℝ) :
    thresholdPolicy p α = fun ω ↦ by classical exact decide (p ω ≤ α) := rfl

/-- `thresholdPolicy p α ω = true` iff `p ω ≤ α`. -/
@[simp] theorem thresholdPolicy_eq_true_iff (p : Ω → ℝ) (α : ℝ) (ω : Ω) :
    thresholdPolicy p α ω = true ↔ p ω ≤ α := by classical simp [thresholdPolicy]

/-- `thresholdPolicy p α ω = false` iff `α < p ω`. -/
@[simp] theorem thresholdPolicy_eq_false_iff (p : Ω → ℝ) (α : ℝ) (ω : Ω) :
    thresholdPolicy p α ω = false ↔ α < p ω := by classical simp [thresholdPolicy]

section MeasureSpace

variable [MeasurableSpace Ω]

/-- Measurability of `harmEvent π Y` for measurable policy `π` and potential outcomes `Y`. -/
theorem measurableSet_harmEvent {π : Ω → Bool} {Y : Bool → Ω → Bool} (hπ : Measurable π)
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) : MeasurableSet (harmEvent π Y) := by
  rw [harmEvent_eq_binary]
  exact (hY₁ (measurableSet_singleton false)).inter
    ((hY₀ (measurableSet_singleton true)).inter (hπ (measurableSet_singleton true)))

/-- The counterfactual harm rate $\mu(\mathrm{harmEvent}(\pi, Y))$ of policy `π` under `μ`. -/
@[expose] noncomputable def harmRate (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real (harmEvent π Y)

/-- Definitional equality for `ProbabilityTheory.harmRate`. -/
theorem harmRate_def (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    harmRate π Y μ = μ.real (harmEvent π Y) := rfl

/-- Express `harmRate` via `isHarmed` and treatment assignment. -/
theorem harmRate_eq_measureReal_and (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    harmRate π Y μ = μ.real {ω | isHarmed Y ω ∧ π ω = true} := by rw [harmRate_def, harmEvent_eq]

/-- Express `harmRate` via binary potential-outcome coordinates and treatment assignment. -/
theorem harmRate_eq_measureReal_binary (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    harmRate π Y μ = μ.real {ω | Y true ω = false ∧ Y false ω = true ∧ π ω = true} := by
  rw [harmRate_def, harmEvent_eq_binary]

/-- The harm rate is nonnegative. -/
theorem harmRate_nonneg (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    0 ≤ harmRate π Y μ := measureReal_nonneg

/-- Under a probability measure, the harm rate is at most `1`. -/
theorem harmRate_le_one (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : harmRate π Y μ ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- The never-treat policy has zero harm rate. -/
theorem harmRate_false_eq_zero (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    harmRate (fun _ ↦ false) Y μ = 0 := by rw [harmRate_eq_measureReal_and]; simp

/-- Monotonicity of `harmRate` with respect to pointwise dominance of policies. -/
theorem harmRate_mono {π₁ π₂ : Ω → Bool} (hπ : ∀ ω, π₁ ω ≤ π₂ ω) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) [IsFiniteMeasure μ] : harmRate π₁ Y μ ≤ harmRate π₂ Y μ := by
  rw [harmRate_eq_measureReal_and, harmRate_eq_measureReal_and]
  refine measureReal_mono fun ω hω ↦ ⟨hω.1, ?_⟩
  have hle := hπ ω; rw [hω.2] at hle
  cases h : π₂ ω
  · rw [h] at hle; exact absurd hle (by decide)
  · rfl

/-- The harm rate is bounded above by the probability of a negative treated outcome. -/
theorem harmRate_le_treatedZero (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : harmRate π Y μ ≤ μ.real {ω | Y true ω = false} := by
  rw [harmRate_eq_measureReal_binary]; exact measureReal_mono fun _ hω ↦ hω.1

/-- The harm rate is bounded above by the probability of a positive control outcome. -/
theorem harmRate_le_controlOne (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : harmRate π Y μ ≤ μ.real {ω | Y false ω = true} := by
  rw [harmRate_eq_measureReal_binary]; exact measureReal_mono fun _ hω ↦ hω.2.1

/-- Measurability of `thresholdPolicy p α` from measurability of `p`. -/
theorem measurable_thresholdPolicy {p : Ω → ℝ} (hp : Measurable p) (α : ℝ) :
    Measurable (thresholdPolicy p α) := by
  classical
  have hite : thresholdPolicy p α = fun ω ↦ if p ω ≤ α then true else false := by
    ext ω; by_cases h : p ω ≤ α <;> simp [thresholdPolicy, h]
  rw [hite]; exact Measurable.ite (hp measurableSet_Iic) measurable_const measurable_const

/-- Harm rate of a threshold policy expressed as the measure of harmed units with $p \le \alpha$. -/
theorem harmRate_thresholdPolicy_eq (p : Ω → ℝ) (α : ℝ) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    harmRate (thresholdPolicy p α) Y μ = μ.real {ω | isHarmed Y ω ∧ p ω ≤ α} := by
  rw [harmRate_eq_measureReal_and]; congr 1; ext ω; simp

/-- The harm rate of a threshold policy is bounded above by the treatment-selection probability. -/
theorem harmRate_thresholdPolicy_le (p : Ω → ℝ) (α : ℝ) (Y : Bool → Ω → Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : harmRate (thresholdPolicy p α) Y μ ≤ μ.real {ω | p ω ≤ α} := by
  rw [harmRate_thresholdPolicy_eq]; exact measureReal_mono fun _ hω ↦ hω.2

/-- Monotonicity of the threshold-policy harm rate in the threshold parameter `α`. -/
theorem harmRate_thresholdPolicy_mono (p : Ω → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (Y : Bool → Ω → Bool) (μ : Measure Ω) [IsFiniteMeasure μ] :
    harmRate (thresholdPolicy p α₁) Y μ ≤ harmRate (thresholdPolicy p α₂) Y μ := by
  refine harmRate_mono (fun ω ↦ ?_) Y μ
  cases h : thresholdPolicy p α₁ ω
  · exact Bool.false_le _
  · rw [(thresholdPolicy_eq_true_iff p α₂ ω).mpr
      (((thresholdPolicy_eq_true_iff p α₁ ω).mp h).trans hα)]

end MeasureSpace

end BinaryHarmAndThreshold

section SafetyLabels

variable {Ω : Type*}

/-- Oracle safety label $Y^*(\omega) := Y_1(\omega) \lor \neg Y_0(\omega)$, equal to `false`
precisely on counterfactually harmed units. -/
@[expose] def oracleSafetyLabel (Y : Bool → Ω → Bool) (ω : Ω) : Bool := Y true ω || !(Y false ω)

/-- Definitional equality for `ProbabilityTheory.oracleSafetyLabel`. -/
theorem oracleSafetyLabel_def (Y : Bool → Ω → Bool) :
    oracleSafetyLabel Y = fun ω ↦ Y true ω || !(Y false ω) := rfl

/-- Pointwise evaluation of `oracleSafetyLabel`. -/
@[simp] theorem oracleSafetyLabel_apply (Y : Bool → Ω → Bool) (ω : Ω) :
    oracleSafetyLabel Y ω = (Y true ω || !(Y false ω)) := rfl

/-- `oracleSafetyLabel Y ω = false` iff $Y_1(\omega) = \mathrm{false}$ and
$Y_0(\omega) = \mathrm{true}$. -/
theorem oracleSafetyLabel_eq_false_iff (Y : Bool → Ω → Bool) (ω : Ω) :
    oracleSafetyLabel Y ω = false ↔ Y true ω = false ∧ Y false ω = true := by
  simp

/-- `oracleSafetyLabel Y ω = false` iff unit `ω` is counterfactually harmed. -/
theorem oracleSafetyLabel_eq_false_iff_isHarmed (Y : Bool → Ω → Bool) (ω : Ω) :
    oracleSafetyLabel Y ω = false ↔ isHarmed Y ω := by simp

/-- Measurability of `oracleSafetyLabel Y` from measurability of `Y false` and `Y true`. -/
theorem measurable_oracleSafetyLabel [MeasurableSpace Ω] {Y : Bool → Ω → Bool}
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) : Measurable (oracleSafetyLabel Y) :=
  (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || !p.2)).comp (hY₁.prodMk hY₀)

/-- Observable proxy safety label $Y^\dagger(\omega)$ equal to $Y^{\mathrm{obs}}(\omega)$ on
treated units and $\neg Y^{\mathrm{obs}}(\omega)$ on control units. -/
@[expose] def proxySafetyLabel (T Yobs : Ω → Bool) (ω : Ω) : Bool :=
  if T ω then Yobs ω else !(Yobs ω)

/-- Definitional equality for `ProbabilityTheory.proxySafetyLabel`. -/
theorem proxySafetyLabel_def (T Yobs : Ω → Bool) :
    proxySafetyLabel T Yobs = fun ω ↦ if T ω then Yobs ω else !(Yobs ω) := rfl

/-- Pointwise evaluation of `proxySafetyLabel`. -/
@[simp] theorem proxySafetyLabel_apply (T Yobs : Ω → Bool) (ω : Ω) :
    proxySafetyLabel T Yobs ω = (if T ω then Yobs ω else !(Yobs ω)) := rfl

/-- On a treated unit (`T ω = true`), `proxySafetyLabel` equals `Yobs ω`. -/
theorem proxySafetyLabel_of_eq_true {T : Ω → Bool} (Yobs : Ω → Bool) {ω : Ω} (h : T ω = true) :
    proxySafetyLabel T Yobs ω = Yobs ω := by simp [h]

/-- On a control unit (`T ω = false`), `proxySafetyLabel` equals `!(Yobs ω)`. -/
theorem proxySafetyLabel_of_eq_false {T : Ω → Bool} (Yobs : Ω → Bool) {ω : Ω} (h : T ω = false) :
    proxySafetyLabel T Yobs ω = !(Yobs ω) := by simp [h]

/-- Characterization of `proxySafetyLabel T Yobs ω = false`. -/
theorem proxySafetyLabel_eq_false_iff (T Yobs : Ω → Bool) (ω : Ω) :
    proxySafetyLabel T Yobs ω = false ↔
      (T ω = true ∧ Yobs ω = false) ∨ (T ω = false ∧ Yobs ω = true) := by
  cases hT : T ω <;> cases hY : Yobs ω <;> simp [hT, hY]

/-- Measurability of `proxySafetyLabel T Yobs` from measurability of `T` and `Yobs`. -/
theorem measurable_proxySafetyLabel [MeasurableSpace Ω] {T Yobs : Ω → Bool}
    (hT : Measurable T) (hY : Measurable Yobs) : Measurable (proxySafetyLabel T Yobs) :=
  (measurable_of_countable (fun p : Bool × Bool ↦ if p.1 then p.2 else !p.2)).comp (hT.prodMk hY)

/-- Pointwise dominance $Y^\dagger(\omega) \le Y^*(\omega)$ for every unit $\omega$. -/
theorem proxySafetyLabel_le_oracleSafetyLabel (T : Ω → Bool) (Y : Bool → Ω → Bool) (ω : Ω) :
    proxySafetyLabel T (realizedOutcome T Y) ω ≤ oracleSafetyLabel Y ω := by
  cases hT : T ω <;> cases h₁ : Y true ω <;> cases h₀ : Y false ω <;> simp [hT, h₁, h₀]

end SafetyLabels

section PolicyWelfareAndPower

variable {Ω : Type*}

section PolicyWelfareBasic

variable [MeasurableSpace Ω]

/-- The welfare $\mu(\{Y_{\pi} = \mathrm{true}\})$ achieved by policy `π` under `μ`. -/
@[expose] noncomputable def policyWelfare (π : Ω → Bool) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) : ℝ :=
  μ.real {ω | realizedOutcome π Y ω = true}

/-- Definitional equality for `ProbabilityTheory.policyWelfare`. -/
theorem policyWelfare_def (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    policyWelfare π Y μ = μ.real {ω | realizedOutcome π Y ω = true} := rfl

/-- Policy welfare is nonnegative. -/
theorem policyWelfare_nonneg (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    0 ≤ policyWelfare π Y μ := measureReal_nonneg

/-- Under a probability measure, policy welfare is at most `1`. -/
theorem policyWelfare_le_one (π : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : policyWelfare π Y μ ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Integral indicator representation of `policyWelfare`. -/
theorem policyWelfare_eq_integral_indicator {π : Ω → Bool} {Y : Bool → Ω → Bool}
    (hπ : Measurable π) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) (μ : Measure Ω) :
    policyWelfare π Y μ =
      ∫ ω, {ω' | realizedOutcome π Y ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  have hs : MeasurableSet {ω | realizedOutcome π Y ω = true} :=
    (hπ.realizedOutcome hY₀ hY₁) (measurableSet_singleton true)
  rw [policyWelfare_def, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]

/-- The treatment power $\mu(\{\pi = \mathrm{true}\})$ of policy `π` under `μ`. -/
@[expose] noncomputable def policyPower (π : Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real {ω | π ω = true}

/-- Definitional equality for `ProbabilityTheory.policyPower`. -/
theorem policyPower_def (π : Ω → Bool) (μ : Measure Ω) :
    policyPower π μ = μ.real {ω | π ω = true} := rfl

/-- Policy treatment power is nonnegative. -/
theorem policyPower_nonneg (π : Ω → Bool) (μ : Measure Ω) : 0 ≤ policyPower π μ :=
  measureReal_nonneg

/-- Under a probability measure, policy treatment power is at most `1`. -/
theorem policyPower_le_one (π : Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    policyPower π μ ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Integral indicator representation of `policyPower`. -/
theorem policyPower_eq_integral_indicator {π : Ω → Bool} (hπ : Measurable π) (μ : Measure Ω) :
    policyPower π μ = ∫ ω, {ω' | π ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  have hs : MeasurableSet {ω | π ω = true} := hπ (measurableSet_singleton true)
  rw [policyPower_def, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]

end PolicyWelfareBasic

/-- Decomposition of `policyWelfare` into baseline control welfare plus the integrated product of
treatment assignment and conditional average treatment effect given a sub-$\sigma$-algebra `m`. -/
theorem policyWelfare_eq_add_integral_cate {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {π : Ω → Bool} (hπ : Measurable[m] π) {Y : Bool → Ω → Bool} (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    policyWelfare π Y μ = μ.real {ω | Y false ω = true} +
      ∫ ω, {ω' | π ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        condAvgTreatmentEffect
          (fun b ↦ {ω' | Y b ω' = true}.indicator (fun _ ↦ (1 : ℝ))) m μ ω ∂μ := by
  let f : Bool → Ω → ℝ := fun b ↦ {ω' | Y b ω' = true}.indicator (fun _ ↦ (1 : ℝ))
  have hsπm : MeasurableSet[m] {ω | π ω = true} := hπ (measurableSet_singleton true)
  have hsπ : MeasurableSet {ω | π ω = true} := hm _ hsπm
  have hs₀ : MeasurableSet {ω | Y false ω = true} := hY₀ (measurableSet_singleton true)
  have hf₀ : Integrable (f false) μ := (integrable_const (1 : ℝ)).indicator hs₀
  have hsub_int : Integrable (fun ω ↦ f true ω - f false ω) μ :=
    ((integrable_const (1 : ℝ)).indicator (hY₁ (measurableSet_singleton true))).sub hf₀
  have hpt : {ω' | realizedOutcome π Y ω' = true}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ f false ω + {ω' | π ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        (f true ω - f false ω) := by
    ext ω; cases hπw : π ω <;> cases h₁w : Y true ω <;> cases h₀w : Y false ω <;>
      simp [f, hπw, h₁w, h₀w]
  have hdiff_eq := indicator_one_mul_eq_indicator {ω' | π ω' = true} (fun ω ↦ f true ω - f false ω)
  have hcate_eq := indicator_one_mul_eq_indicator {ω' | π ω' = true} (condAvgTreatmentEffect f m μ)
  have hbase : ∫ ω, f false ω ∂μ = μ.real {ω | Y false ω = true} := by
    rw [integral_indicator_const (1 : ℝ) hs₀, smul_eq_mul, mul_one]
  rw [policyWelfare_eq_integral_indicator (hπ.mono hm le_rfl) hY₀ hY₁ μ, hpt,
    integral_add hf₀ (by rw [hdiff_eq]; exact hsub_int.indicator hsπ), hbase,
    hdiff_eq, hcate_eq, integral_indicator hsπ, integral_indicator hsπ,
    condAvgTreatmentEffect_def, setIntegral_condExp hm hsub_int hsπm]

end PolicyWelfareAndPower

section FrechetHoeffdingBounds

section Pointwise

variable {𝒳 : Type*}

/-- Sharp Fréchet--Hoeffding upper bound $\gamma(x) := \min(1 - \mu_1(x), \mu_0(x))$ on the
conditional counterfactual harm probability given marginal response probabilities $\mu_0, \mu_1$. -/
@[expose] def frechetHarmUpperBound (μ₀ μ₁ : 𝒳 → ℝ) (x : 𝒳) : ℝ := min (1 - μ₁ x) (μ₀ x)

/-- Definitional equality for `ProbabilityTheory.frechetHarmUpperBound`. -/
theorem frechetHarmUpperBound_def (μ₀ μ₁ : 𝒳 → ℝ) :
    frechetHarmUpperBound μ₀ μ₁ = fun x ↦ min (1 - μ₁ x) (μ₀ x) := rfl

/-- Pointwise evaluation of `frechetHarmUpperBound`. -/
@[simp] theorem frechetHarmUpperBound_apply (μ₀ μ₁ : 𝒳 → ℝ) (x : 𝒳) :
    frechetHarmUpperBound μ₀ μ₁ x = min (1 - μ₁ x) (μ₀ x) := rfl

/-- Nonnegativity of `frechetHarmUpperBound` when `0 ≤ μ₀ x` and `μ₁ x ≤ 1`. -/
theorem frechetHarmUpperBound_nonneg {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳} (h₀ : 0 ≤ μ₀ x) (h₁ : μ₁ x ≤ 1) :
    0 ≤ frechetHarmUpperBound μ₀ μ₁ x := le_min (sub_nonneg.mpr h₁) h₀

/-- Upper bound `frechetHarmUpperBound μ₀ μ₁ x ≤ 1` when `μ₀ x ≤ 1`. -/
theorem frechetHarmUpperBound_le_one {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳} (h₀ : μ₀ x ≤ 1) :
    frechetHarmUpperBound μ₀ μ₁ x ≤ 1 := (min_le_right _ _).trans h₀

/-- `frechetHarmUpperBound μ₀ μ₁ x` is at most `1 - μ₁ x`. -/
theorem frechetHarmUpperBound_le_one_sub_left (μ₀ μ₁ : 𝒳 → ℝ) (x : 𝒳) :
    frechetHarmUpperBound μ₀ μ₁ x ≤ 1 - μ₁ x := min_le_left _ _

/-- `frechetHarmUpperBound μ₀ μ₁ x` is at most `μ₀ x`. -/
theorem frechetHarmUpperBound_le_right (μ₀ μ₁ : 𝒳 → ℝ) (x : 𝒳) :
    frechetHarmUpperBound μ₀ μ₁ x ≤ μ₀ x := min_le_right _ _

/-- Measurability of `frechetHarmUpperBound μ₀ μ₁` from measurability of `μ₀` and `μ₁`. -/
theorem measurable_frechetHarmUpperBound [MeasurableSpace 𝒳] {μ₀ μ₁ : 𝒳 → ℝ}
    (hμ₀ : Measurable μ₀) (hμ₁ : Measurable μ₁) : Measurable (frechetHarmUpperBound μ₀ μ₁) :=
  (measurable_const.sub hμ₁).min hμ₀

end Pointwise

/-- Marginal Fréchet--Hoeffding upper bound on the counterfactual harm probability. -/
theorem measureReal_harm_le_min {Ω : Type*} [MeasurableSpace Ω] {Y : Bool → Ω → Bool}
    (hY₁ : Measurable (Y true)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    μ.real {ω | Y true ω = false ∧ Y false ω = true} ≤
      min (1 - μ.real {ω | Y true ω = true}) (μ.real {ω | Y false ω = true}) := by
  refine le_min ?_ (measureReal_mono fun _ hω ↦ hω.2)
  have hcompl : {ω | Y true ω = false} = {ω | Y true ω = true}ᶜ := by
    ext ω; cases Y true ω <;> simp
  calc μ.real {ω | Y true ω = false ∧ Y false ω = true}
      ≤ μ.real {ω | Y true ω = false} := measureReal_mono fun _ hω ↦ hω.1
    _ = μ.real ({ω | Y true ω = true}ᶜ) := by rw [hcompl]
    _ = 1 - μ.real {ω | Y true ω = true} :=
      probReal_compl_eq_one_sub (hY₁ (measurableSet_singleton true))

/-- Conditional Fréchet--Hoeffding upper bound on conditional harm probability given `m ≤ mΩ`. -/
theorem condExp_harm_ae_le_frechetHarmUpperBound {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {Y : Bool → Ω → Bool} (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    μ[{ω | Y true ω = false ∧ Y false ω = true}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ]
      frechetHarmUpperBound
        (μ[{ω | Y false ω = true}.indicator (fun _ ↦ (1 : ℝ)) | m])
        (μ[{ω | Y true ω = true}.indicator (fun _ ↦ (1 : ℝ)) | m]) := by
  let gH : Ω → ℝ := {ω | Y true ω = false ∧ Y false ω = true}.indicator (fun _ ↦ (1 : ℝ))
  let g₀ : Ω → ℝ := {ω | Y false ω = true}.indicator (fun _ ↦ (1 : ℝ))
  let g₁ : Ω → ℝ := {ω | Y true ω = true}.indicator (fun _ ↦ (1 : ℝ))
  have hs₀ : MeasurableSet {ω | Y false ω = true} := hY₀ (measurableSet_singleton true)
  have hI₀ : Integrable g₀ μ := (integrable_const (1 : ℝ)).indicator hs₀
  have hI₁ : Integrable g₁ μ := (integrable_const (1 : ℝ)).indicator
    (hY₁ (measurableSet_singleton true))
  have hIH : Integrable gH μ := (integrable_const (1 : ℝ)).indicator
    ((hY₁ (measurableSet_singleton false)).inter hs₀)
  have hle₀ : μ[gH | m] ≤ᵐ[μ] μ[g₀ | m] := condExp_mono hIH hI₀ <| Eventually.of_forall fun ω ↦ by
    cases h₁w : Y true ω <;> cases h₀w : Y false ω <;> simp [gH, g₀, h₁w, h₀w]
  have hle₁ : μ[gH | m] ≤ᵐ[μ] μ[(fun _ ↦ (1 : ℝ)) - g₁ | m] :=
    condExp_mono hIH ((integrable_const (1 : ℝ)).sub hI₁) <| Eventually.of_forall fun ω ↦ by
      cases h₁w : Y true ω <;> cases h₀w : Y false ω <;> simp [gH, g₁, h₁w, h₀w]
  have hsub : μ[(fun _ ↦ (1 : ℝ)) - g₁ | m] =ᵐ[μ] fun ω ↦ 1 - μ[g₁ | m] ω := by
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hI₁ m] with ω hω
    simpa [condExp_const hm (1 : ℝ)] using hω
  filter_upwards [hle₀, hle₁, hsub] with ω hω₀ hω₁ hωs
  exact le_min (hω₁.trans_eq hωs) hω₀

/-- Upper bound on the harm rate of any `m`-measurable policy `π` by the integrated conditional
Fréchet--Hoeffding bound. -/
theorem harmRate_le_integral_frechetHarmUpperBound {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {π : Ω → Bool} (hπ : Measurable[m] π) {Y : Bool → Ω → Bool}
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    harmRate π Y μ ≤
      ∫ ω, {ω' | π ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        frechetHarmUpperBound
          (μ[{ω' | Y false ω' = true}.indicator (fun _ ↦ (1 : ℝ)) | m])
          (μ[{ω' | Y true ω' = true}.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∂μ := by
  let gH : Ω → ℝ := {ω | Y true ω = false ∧ Y false ω = true}.indicator (fun _ ↦ (1 : ℝ))
  let μ₀ : Ω → ℝ := μ[{ω' | Y false ω' = true}.indicator (fun _ ↦ (1 : ℝ)) | m]
  let μ₁ : Ω → ℝ := μ[{ω' | Y true ω' = true}.indicator (fun _ ↦ (1 : ℝ)) | m]
  have hsπm : MeasurableSet[m] {ω | π ω = true} := hπ (measurableSet_singleton true)
  have hsπ : MeasurableSet {ω | π ω = true} := hm _ hsπm
  have hsH : MeasurableSet {ω | Y true ω = false ∧ Y false ω = true} :=
    (hY₁ (measurableSet_singleton false)).inter (hY₀ (measurableSet_singleton true))
  have hIH : Integrable gH μ := (integrable_const (1 : ℝ)).indicator hsH
  have hharm_eq : harmRate π Y μ = ∫ ω in {ω' | π ω' = true}, gH ω ∂μ := by
    have hset : {ω | Y true ω = false ∧ Y false ω = true ∧ π ω = true} =
        {ω | Y true ω = false ∧ Y false ω = true} ∩ {ω | π ω = true} := by ext ω; simp [and_assoc]
    rw [harmRate_eq_measureReal_binary, hset, ← integral_indicator hsπ,
      ← integral_indicator_one (hsH.inter hsπ)]
    congr 1; ext ω; by_cases hπw : π ω = true <;> cases h₁w : Y true ω <;>
      cases h₀w : Y false ω <;> simp [gH, hπw, h₁w, h₀w]
  have hL := indicator_one_mul_eq_indicator {ω' | π ω' = true} (μ[gH | m])
  have hR := indicator_one_mul_eq_indicator {ω' | π ω' = true} (frechetHarmUpperBound μ₀ μ₁)
  have hIntγ : Integrable (frechetHarmUpperBound μ₀ μ₁) μ :=
    ((integrable_const (1 : ℝ)).sub integrable_condExp).inf integrable_condExp
  rw [hharm_eq, ← setIntegral_condExp hm hIH hsπm, ← integral_indicator hsπ, ← hL]
  refine integral_mono_ae (by rw [hL]; exact integrable_condExp.indicator hsπ)
    (by rw [hR]; exact hIntγ.indicator hsπ) ?_
  filter_upwards [condExp_harm_ae_le_frechetHarmUpperBound hm hY₀ hY₁ μ] with ω hω
  exact mul_le_mul_of_nonneg_left hω (by by_cases hπw : π ω = true <;> simp [hπw])

/-- Sharpness of the Fréchet--Hoeffding bound: for any $p_0, p_1 \in [0, 1]$, there exists a joint
probability measure $\nu$ on `Bool × Bool` with marginals $p_0, p_1$ attaining harm probability
$\min(1 - p_1, p_0)$. -/
theorem exists_binaryPotentialOutcome_attaining_frechetHarmUpperBound
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) :
    ∃ ν : Measure (Bool × Bool), IsProbabilityMeasure ν ∧
      ν.real {z | z.1 = true} = p₀ ∧ ν.real {z | z.2 = true} = p₁ ∧
      ν.real {z | z.2 = false ∧ z.1 = true} = min (1 - p₁) p₀ := by
  let g : ℝ := min (1 - p₁) p₀
  let w00 : ℝ := (1 - p₁) - g; let w01 : ℝ := p₁ - p₀ + g
  let w10 : ℝ := g; let w11 : ℝ := p₀ - g
  have hw00 : 0 ≤ w00 := sub_nonneg.mpr (min_le_left _ _)
  have hw01 : 0 ≤ w01 := by
    rcases le_total (1 - p₁) p₀ with h | h
    · dsimp [w01, g]; rw [min_eq_left h]; linarith [hp₀.2]
    · dsimp [w01, g]; rw [min_eq_right h]; linarith [hp₁.1]
  have hw10 : 0 ≤ w10 := le_min (by linarith [hp₁.2]) hp₀.1
  have hw11 : 0 ≤ w11 := sub_nonneg.mpr (min_le_right _ _)
  let ν : Measure (Bool × Bool) :=
    ENNReal.ofReal w00 • Measure.dirac (false, false) +
    ENNReal.ofReal w01 • Measure.dirac (false, true) +
    ENNReal.ofReal w10 • Measure.dirac (true, false) +
    ENNReal.ofReal w11 • Measure.dirac (true, true)
  have htot : ν univ = 1 := by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add hw00 hw01, ← ENNReal.ofReal_add (by linarith) hw10,
      ← ENNReal.ofReal_add (by linarith) hw11]
    have hsum : w00 + w01 + w10 + w11 = 1 := by dsimp [w00, w01, w10, w11]; ring
    rw [hsum, ENNReal.ofReal_one]
  refine ⟨ν, ⟨htot⟩, ?_, ?_, ?_⟩
  · have hm : ν {z | z.1 = true} = ENNReal.ofReal (w10 + w11) := by
      simp [ν, ENNReal.ofReal_add hw10 hw11]
    rw [measureReal_def, hm, ENNReal.toReal_ofReal (by linarith)]; dsimp [w10, w11]; ring
  · have hm : ν {z | z.2 = true} = ENNReal.ofReal (w01 + w11) := by
      simp [ν, ENNReal.ofReal_add hw01 hw11]
    rw [measureReal_def, hm, ENNReal.toReal_ofReal (by linarith)]; dsimp [w01, w11]; ring
  · have hm : ν {z | z.2 = false ∧ z.1 = true} = ENNReal.ofReal w10 := by simp [ν]
    rw [measureReal_def, hm, ENNReal.toReal_ofReal hw10]

end FrechetHoeffdingBounds

section WelfareHarmRatio

variable {𝒳 : Type*}

/-- Extended-real welfare-to-harm ratio $s_{\mathrm{welfare}}(x) = -(\mu_1(x) - \mu_0(x)) /
\gamma(x)$, taking $0/\bot/\top$ on $\gamma(x) \le 0$ according to the sign of $\tau(x)$. -/
@[expose] noncomputable def welfareHarmRatio (μ₀ μ₁ : 𝒳 → ℝ) (x : 𝒳) : EReal :=
  let γ := frechetHarmUpperBound μ₀ μ₁ x; let τ := μ₁ x - μ₀ x
  if 0 < γ then ((-τ / γ : ℝ) : EReal) else if τ = 0 then (0 : EReal) else if 0 < τ then ⊥ else ⊤

/-- Definitional equality for `ProbabilityTheory.welfareHarmRatio`. -/
theorem welfareHarmRatio_def (μ₀ μ₁ : 𝒳 → ℝ) :
    welfareHarmRatio μ₀ μ₁ = fun x ↦
      let γ := frechetHarmUpperBound μ₀ μ₁ x; let τ := μ₁ x - μ₀ x
      if 0 < γ then ((-τ / γ : ℝ) : EReal)
      else if τ = 0 then (0 : EReal) else if 0 < τ then ⊥ else ⊤ := rfl

/-- Evaluation of `welfareHarmRatio` when `0 < frechetHarmUpperBound μ₀ μ₁ x`. -/
theorem welfareHarmRatio_of_pos {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳}
    (hγ : 0 < frechetHarmUpperBound μ₀ μ₁ x) :
    welfareHarmRatio μ₀ μ₁ x =
      ((-(μ₁ x - μ₀ x) / frechetHarmUpperBound μ₀ μ₁ x : ℝ) : EReal) := by
  simp only [welfareHarmRatio, hγ, ite_true]

/-- Evaluation of `welfareHarmRatio` when `γ ≤ 0` and `μ₁ x - μ₀ x = 0`. -/
theorem welfareHarmRatio_of_nonpos_of_eq {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳}
    (hγ : frechetHarmUpperBound μ₀ μ₁ x ≤ 0) (hτ : μ₁ x - μ₀ x = 0) :
    welfareHarmRatio μ₀ μ₁ x = 0 := by
  simp only [welfareHarmRatio, not_lt.mpr hγ, ite_false, hτ, ite_true]

/-- Evaluation of `welfareHarmRatio` when `γ ≤ 0` and `0 < μ₁ x - μ₀ x`. -/
theorem welfareHarmRatio_of_nonpos_of_pos {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳}
    (hγ : frechetHarmUpperBound μ₀ μ₁ x ≤ 0) (hτ : 0 < μ₁ x - μ₀ x) :
    welfareHarmRatio μ₀ μ₁ x = ⊥ := by
  simp only [welfareHarmRatio, not_lt.mpr hγ, ne_of_gt hτ, hτ, ite_false, ite_true]

/-- Evaluation of `welfareHarmRatio` when `γ ≤ 0` and `μ₁ x - μ₀ x < 0`. -/
theorem welfareHarmRatio_of_nonpos_of_neg {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳}
    (hγ : frechetHarmUpperBound μ₀ μ₁ x ≤ 0) (hτ : μ₁ x - μ₀ x < 0) :
    welfareHarmRatio μ₀ μ₁ x = ⊤ := by
  simp only [welfareHarmRatio, not_lt.mpr hγ, ne_of_lt hτ, not_lt.mpr (le_of_lt hτ), ite_false]

/-- Strict threshold equivalence for `r ≤ 0`: $s(x) < r \iff 0 < \tau(x) + r\gamma(x)$. -/
theorem welfareHarmRatio_lt_coe_iff {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳} {r : ℝ}
    (hγ : 0 ≤ frechetHarmUpperBound μ₀ μ₁ x) (hr : r ≤ 0) :
    welfareHarmRatio μ₀ μ₁ x < (r : EReal) ↔
      0 < (μ₁ x - μ₀ x) + r * frechetHarmUpperBound μ₀ μ₁ x := by
  rcases lt_or_eq_of_le hγ with hγpos | hγ0
  · rw [welfareHarmRatio_of_pos hγpos, EReal.coe_lt_coe_iff, div_lt_iff₀ hγpos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hγle : frechetHarmUpperBound μ₀ μ₁ x ≤ 0 := le_of_eq hγ0.symm
    rw [← hγ0, mul_zero, add_zero]
    rcases lt_trichotomy (μ₁ x - μ₀ x) 0 with hτ | hτ | hτ
    · rw [welfareHarmRatio_of_nonpos_of_neg hγle hτ]
      exact ⟨fun h ↦ (not_top_lt h).elim, fun h ↦ by linarith⟩
    · rw [welfareHarmRatio_of_nonpos_of_eq hγle hτ, hτ, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ (lt_irrefl _ h).elim⟩
    · rw [welfareHarmRatio_of_nonpos_of_pos hγle hτ]; exact ⟨fun _ ↦ hτ, fun _ ↦ EReal.bot_lt_coe r⟩

/-- Under `0 ≤ frechetHarmUpperBound μ₀ μ₁ x`, `welfareHarmRatio μ₀ μ₁ x < 0` iff `μ₀ x < μ₁ x`. -/
theorem welfareHarmRatio_lt_zero_iff {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳}
    (hγ : 0 ≤ frechetHarmUpperBound μ₀ μ₁ x) : welfareHarmRatio μ₀ μ₁ x < 0 ↔ μ₀ x < μ₁ x := by
  simpa [sub_pos] using welfareHarmRatio_lt_coe_iff hγ le_rfl

/-- Lower-threshold equivalence for `r ≤ 0`: $r \le s(x) \iff \tau(x) + r\gamma(x) \le 0$. -/
theorem coe_le_welfareHarmRatio_iff {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳} {r : ℝ}
    (hγ : 0 ≤ frechetHarmUpperBound μ₀ μ₁ x) (hr : r ≤ 0) :
    (r : EReal) ≤ welfareHarmRatio μ₀ μ₁ x ↔
      (μ₁ x - μ₀ x) + r * frechetHarmUpperBound μ₀ μ₁ x ≤ 0 := by
  rw [← not_lt, welfareHarmRatio_lt_coe_iff hγ hr, not_lt]

/-- `welfareHarmRatio μ₀ μ₁ x ≤ (r : EReal)` implies `0 ≤ (μ₁ x - μ₀ x) + r * γ` when `0 ≤ γ`. -/
theorem welfareHarmRatio_le_coe_imp {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳} {r : ℝ}
    (hγ : 0 ≤ frechetHarmUpperBound μ₀ μ₁ x) (h : welfareHarmRatio μ₀ μ₁ x ≤ (r : EReal)) :
    0 ≤ (μ₁ x - μ₀ x) + r * frechetHarmUpperBound μ₀ μ₁ x := by
  rcases lt_or_eq_of_le hγ with hγpos | hγ0
  · rw [welfareHarmRatio_of_pos hγpos, EReal.coe_le_coe_iff, div_le_iff₀ hγpos] at h; linarith
  · have hγle : frechetHarmUpperBound μ₀ μ₁ x ≤ 0 := le_of_eq hγ0.symm
    rw [← hγ0, mul_zero, add_zero]
    rcases lt_trichotomy (μ₁ x - μ₀ x) 0 with hτ | hτ | hτ
    · rw [welfareHarmRatio_of_nonpos_of_neg hγle hτ] at h
      exact (not_le.mpr (EReal.coe_lt_top r) h).elim
    · linarith
    · linarith

/-- Non-strict threshold equivalence under `0 ≤ γ` and `0 < γ ∨ μ₁ x ≠ μ₀ x ∨ 0 ≤ r`. -/
theorem welfareHarmRatio_le_coe_iff {μ₀ μ₁ : 𝒳 → ℝ} {x : 𝒳} {r : ℝ}
    (hγ : 0 ≤ frechetHarmUpperBound μ₀ μ₁ x)
    (h : 0 < frechetHarmUpperBound μ₀ μ₁ x ∨ μ₁ x ≠ μ₀ x ∨ 0 ≤ r) :
    welfareHarmRatio μ₀ μ₁ x ≤ (r : EReal) ↔
      0 ≤ (μ₁ x - μ₀ x) + r * frechetHarmUpperBound μ₀ μ₁ x := by
  refine ⟨welfareHarmRatio_le_coe_imp hγ, fun hrhs ↦ ?_⟩
  rcases lt_or_eq_of_le hγ with hγpos | hγ0
  · rw [welfareHarmRatio_of_pos hγpos, EReal.coe_le_coe_iff, div_le_iff₀ hγpos]; linarith
  · have hγle : frechetHarmUpperBound μ₀ μ₁ x ≤ 0 := le_of_eq hγ0.symm
    rw [← hγ0, mul_zero, add_zero] at hrhs
    rcases lt_or_eq_of_le hrhs with hτpos | hτ0
    · rw [welfareHarmRatio_of_nonpos_of_pos hγle hτpos]; exact bot_le
    · rw [welfareHarmRatio_of_nonpos_of_eq hγle hτ0.symm, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      rcases h with hγpos | hne | hr0
      · linarith
      · exact (hne (sub_eq_zero.mp hτ0.symm)).elim
      · exact hr0

/-- Measurability of `welfareHarmRatio μ₀ μ₁` from measurability of `μ₀` and `μ₁`. -/
theorem measurable_welfareHarmRatio [MeasurableSpace 𝒳] {μ₀ μ₁ : 𝒳 → ℝ}
    (hμ₀ : Measurable μ₀) (hμ₁ : Measurable μ₁) : Measurable (welfareHarmRatio μ₀ μ₁) := by
  have hγ : Measurable (frechetHarmUpperBound μ₀ μ₁) := measurable_frechetHarmUpperBound hμ₀ hμ₁
  have hτ : Measurable (fun x ↦ μ₁ x - μ₀ x) := hμ₁.sub hμ₀
  have hite : welfareHarmRatio μ₀ μ₁ =
      fun x ↦ if 0 < frechetHarmUpperBound μ₀ μ₁ x
        then ((-(μ₁ x - μ₀ x) / frechetHarmUpperBound μ₀ μ₁ x : ℝ) : EReal)
        else if μ₁ x - μ₀ x = 0 then (0 : EReal) else if 0 < μ₁ x - μ₀ x then ⊥ else ⊤ := rfl
  rw [hite]
  exact Measurable.ite (hγ measurableSet_Ioi) (measurable_coe_real_ereal.comp (hτ.neg.div hγ))
    (Measurable.ite (hτ (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (hτ measurableSet_Ioi) measurable_const measurable_const))

end WelfareHarmRatio

section Witnesses

/-- Non-degenerate witness on `Bool × Bool` exhibiting strictly positive harm rate together with a
unit where the observable proxy safety label is strictly smaller than the oracle safety label. -/
theorem exists_harmRate_and_proxy_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T π : Ω → Bool) (Y : Bool → Ω → Bool) (ω₀ : Ω),
      Measurable T ∧ Measurable π ∧ Measurable (Y false) ∧ Measurable (Y true) ∧
      0 < harmRate π Y μ ∧
      proxySafetyLabel T (realizedOutcome T Y) ω₀ < oracleSafetyLabel Y ω₀ := by
  let μ : Measure (Bool × Bool) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (false, true) + (1 / 2 : ℝ≥0∞) • Measure.dirac (true, false)
  have hμ : μ univ = 1 := by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1
  let T : Bool × Bool → Bool := fun ω ↦ ω.2
  let π : Bool × Bool → Bool := fun ω ↦ ω.1
  let Y : Bool → Bool × Bool → Bool := fun b ω ↦ if b then false else ω.1
  refine ⟨Bool × Bool, inferInstance, μ, ⟨hμ⟩, T, π, Y, (false, true),
    measurable_of_countable T, measurable_of_countable π,
    measurable_of_countable (Y false), measurable_of_countable (Y true), ?_, ?_⟩
  · have hev : harmEvent π Y = {ω : Bool × Bool | ω.1 = true} := by
      ext ω; rw [harmEvent_eq_binary]; simp [π, Y]
    rw [harmRate_def, hev, measureReal_def]
    have hval : μ {ω : Bool × Bool | ω.1 = true} = 1 / 2 := by simp [μ]
    rw [hval]; norm_num
  · simp [T, Y, proxySafetyLabel, oracleSafetyLabel]

end Witnesses

end

end ProbabilityTheory
