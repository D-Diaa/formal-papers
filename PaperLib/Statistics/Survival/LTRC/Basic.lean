module

public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Survival.KaplanMeier.Duhamel
public import TauCeti.Probability.Independence.Conditional

import PaperLib.Algebra.BigOperators.ProdSubProd
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Left-Truncated and Right-Censored Counting Processes, Product-Limit Estimators, and IPCW

Finite-sample counting processes, global and window-restricted product-limit survival and
cumulative-hazard estimators, reverse-time Lynden–Bell left-truncation cumulative distribution
estimators, LTRC competing-risks cumulative incidence functions, quantitative Breslow exponential
approximation bounds, discrete Gill–Duhamel error decompositions, and population Inverse Probability
of Censoring and Truncation Weighted (IPCW) expectation and oracle $U$-statistic identities.

## Main declarations

- `ProbabilityTheory.ltrcEntryIndicator`, `ProbabilityTheory.ltrcAtRiskCount`,
  `ProbabilityTheory.ltrcWeakAtRiskCount`, `ProbabilityTheory.ltrcEventCountAt`,
  `ProbabilityTheory.ltrcCumEventCount`, `ProbabilityTheory.ltrcEventTimeFinset`: finite-sample
  LTRC entry indicators, risk-set cardinalities, event counts, and distinct event-time finsets.
- `ProbabilityTheory.ltrcNelsonAalen`, `ProbabilityTheory.ltrcProductLimit`,
  `ProbabilityTheory.ltrcWindowNelsonAalen`, `ProbabilityTheory.ltrcWindowProductLimit`,
  `ProbabilityTheory.ltrcGreenwoodVar`, `ProbabilityTheory.ltrcCensoringProductLimit`,
  `ProbabilityTheory.lyndenBellLeftLim`, `ProbabilityTheory.ltrcCumIncidence`: global and
  window-restricted LTRC estimators, reverse-time Lynden–Bell truncation estimator, and LTRC
  cumulative incidence functions.
- `ProbabilityTheory.exp_neg_ltrcNelsonAalen_sub_ltrcProductLimit_le`,
  `ProbabilityTheory.exp_neg_ltrcWindowNelsonAalen_sub_ltrcWindowProductLimit_le`,
  `ProbabilityTheory.ltrcWindowProductLimit_sub_discreteProd_div`: quantitative Breslow bounds
  and normalized discrete Duhamel identities.
- `ProbabilityTheory.sum_ltrcCumIncidence_eq_one_sub_ltrcProductLimit`: competing-risks LTRC
  cumulative incidence partition identity.
- `ProbabilityTheory.ltrcWeightFun`, `ProbabilityTheory.integral_ltrc_ipcw_mul_eq`,
  `ProbabilityTheory.integral_ltrc_ipcw_div_eq`, `ProbabilityTheory.ltrcOracleKernel`,
  `ProbabilityTheory.ltrcOracleUStatistic`, `ProbabilityTheory.integral_ltrcOracleUStatistic_pi`,
  `ProbabilityTheory.exists_ltrc_nondegenerate_witness`: population LTRC IPCW identities,
  unbiasedness of the oracle LTRC $U$-statistic, and non-vacuity witness on $\mathbb{R}$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Sample LTRC Counting Processes and Product-Limit Estimators -/

section FiniteSampleLTRC

/-- Left-truncation selection indicator `decide (L i < t i)` (`true` iff entry precedes exit). -/
noncomputable def ltrcEntryIndicator {ι : Type*} (L t : ι → ℝ) (i : ι) : Bool :=
  decide (L i < t i)

/-- Definitional expansion of `ProbabilityTheory.ltrcEntryIndicator`. -/
theorem ltrcEntryIndicator_def {ι : Type*} (L t : ι → ℝ) (i : ι) :
    ltrcEntryIndicator L t i = decide (L i < t i) := rfl

@[simp, grind =]
theorem ltrcEntryIndicator_eq_true_iff {ι : Type*} {L t : ι → ℝ} {i : ι} :
    ltrcEntryIndicator L t i = true ↔ L i < t i :=
  decide_eq_true_iff

/-- Strict-entry LTRC at-risk count `|{i : L i < u ∧ u ≤ t i}|` at time `u`. -/
noncomputable def ltrcAtRiskCount {ι : Type*} [Fintype ι] (L t : ι → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ L i < u ∧ u ≤ t i).card

/-- Definitional expansion of `ProbabilityTheory.ltrcAtRiskCount`. -/
theorem ltrcAtRiskCount_def {ι : Type*} [Fintype ι] (L t : ι → ℝ) (u : ℝ) :
    ltrcAtRiskCount L t u = (Finset.univ.filter fun i ↦ L i < u ∧ u ≤ t i).card := rfl

/-- Weak-entry LTRC at-risk count `|{i : L i ≤ u ∧ u ≤ t i}|` at time `u`. -/
noncomputable def ltrcWeakAtRiskCount {ι : Type*} [Fintype ι] (L t : ι → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ L i ≤ u ∧ u ≤ t i).card

/-- Definitional expansion of `ProbabilityTheory.ltrcWeakAtRiskCount`. -/
theorem ltrcWeakAtRiskCount_def {ι : Type*} [Fintype ι] (L t : ι → ℝ) (u : ℝ) :
    ltrcWeakAtRiskCount L t u = (Finset.univ.filter fun i ↦ L i ≤ u ∧ u ≤ t i).card := rfl

/-- Pointwise LTRC event count `|{i : L i < t i ∧ t i = u ∧ δ i = true}|`. -/
noncomputable def ltrcEventCountAt {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ L i < t i ∧ t i = u ∧ δ i = true).card

/-- Definitional expansion of `ProbabilityTheory.ltrcEventCountAt`. -/
theorem ltrcEventCountAt_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    ltrcEventCountAt L t δ u =
      (Finset.univ.filter fun i ↦ L i < t i ∧ t i = u ∧ δ i = true).card := rfl

/-- Cumulative LTRC event count `|{i : L i < t i ∧ t i ≤ x ∧ δ i = true}|`. -/
noncomputable def ltrcCumEventCount {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ L i < t i ∧ t i ≤ x ∧ δ i = true).card

/-- Definitional expansion of `ProbabilityTheory.ltrcCumEventCount`. -/
theorem ltrcCumEventCount_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcCumEventCount L t δ x =
      (Finset.univ.filter fun i ↦ L i < t i ∧ t i ≤ x ∧ δ i = true).card := rfl

/-- Finite set of distinct observed event times `{t i : L i < t i ∧ δ i = true}`. -/
noncomputable def ltrcEventTimeFinset {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) : Finset ℝ :=
  (Finset.univ.filter fun i ↦ L i < t i ∧ δ i = true).image t

/-- Definitional expansion of `ProbabilityTheory.ltrcEventTimeFinset`. -/
theorem ltrcEventTimeFinset_def {ι : Type*} [Fintype ι] (L t : ι → ℝ) (δ : ι → Bool) :
    ltrcEventTimeFinset L t δ =
      (Finset.univ.filter fun i ↦ L i < t i ∧ δ i = true).image t := rfl

@[simp, grind =]
theorem mem_ltrcEventTimeFinset_iff {ι : Type*} [Fintype ι]
    {L t : ι → ℝ} {δ : ι → Bool} {u : ℝ} :
    u ∈ ltrcEventTimeFinset L t δ ↔ ∃ i, L i < t i ∧ δ i = true ∧ t i = u := by
  simp only [ltrcEventTimeFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨i, ⟨hlt, hδ⟩, htu⟩ ↦ ⟨i, hlt, hδ, htu⟩,
    fun ⟨i, hlt, hδ, htu⟩ ↦ ⟨i, ⟨hlt, hδ⟩, htu⟩⟩

/-- Global LTRC Nelson–Aalen cumulative hazard estimator at `x`. -/
noncomputable def ltrcNelsonAalen {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
    (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)

/-- Definitional expansion of `ProbabilityTheory.ltrcNelsonAalen`. -/
theorem ltrcNelsonAalen_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcNelsonAalen L t δ x =
      ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
        (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ) := rfl

/-- Global LTRC Kaplan–Meier product-limit survival estimator at `x`. -/
noncomputable def ltrcProductLimit {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∏ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
    (1 - (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ))

/-- Definitional expansion of `ProbabilityTheory.ltrcProductLimit`. -/
theorem ltrcProductLimit_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcProductLimit L t δ x =
      ∏ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
        (1 - (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)) := rfl

/-- Window-restricted LTRC Nelson–Aalen cumulative hazard estimator over `(a, x]`. -/
noncomputable def ltrcWindowNelsonAalen {ι : Type*} [Fintype ι]
    (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x),
    (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)

/-- Definitional expansion of `ProbabilityTheory.ltrcWindowNelsonAalen`. -/
theorem ltrcWindowNelsonAalen_def {ι : Type*} [Fintype ι]
    (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcWindowNelsonAalen a L t δ x =
      ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x),
        (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ) := rfl

/-- Window-restricted LTRC Kaplan–Meier product-limit survival estimator over `(a, x]`. -/
noncomputable def ltrcWindowProductLimit {ι : Type*} [Fintype ι]
    (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∏ u ∈ (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x),
    (1 - (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ))

/-- Definitional expansion of `ProbabilityTheory.ltrcWindowProductLimit`. -/
theorem ltrcWindowProductLimit_def {ι : Type*} [Fintype ι]
    (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcWindowProductLimit a L t δ x =
      ∏ u ∈ (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x),
        (1 - (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)) := rfl

/-- Greenwood plug-in variance estimator for `ltrcProductLimit`. -/
noncomputable def ltrcGreenwoodVar {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ltrcProductLimit L t δ x ^ 2 *
    ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
      (ltrcEventCountAt L t δ u : ℝ) /
        ((ltrcAtRiskCount L t u : ℝ) *
          ((ltrcAtRiskCount L t u : ℝ) - (ltrcEventCountAt L t δ u : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.ltrcGreenwoodVar`. -/
theorem ltrcGreenwoodVar_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcGreenwoodVar L t δ x =
      ltrcProductLimit L t δ x ^ 2 *
        ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
          (ltrcEventCountAt L t δ u : ℝ) /
            ((ltrcAtRiskCount L t u : ℝ) *
              ((ltrcAtRiskCount L t u : ℝ) - (ltrcEventCountAt L t δ u : ℝ))) := rfl

/-- LTRC Kaplan–Meier estimator for censoring survival `P(C > x)` using `!δ i`. -/
noncomputable def ltrcCensoringProductLimit {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ltrcProductLimit L t (fun i ↦ !δ i) x

/-- Definitional expansion of `ProbabilityTheory.ltrcCensoringProductLimit`. -/
theorem ltrcCensoringProductLimit_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcCensoringProductLimit L t δ x = ltrcProductLimit L t (fun i ↦ !δ i) x := rfl

/-- Reverse-time Lynden–Bell product-limit estimator for left-truncation left-limit `P(L < x)`. -/
noncomputable def lyndenBellLeftLim {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (x : ℝ) : ℝ :=
  ltrcProductLimit (fun i ↦ -t i) (fun i ↦ -L i) (fun _ ↦ true) (-x)

/-- Definitional expansion of `ProbabilityTheory.lyndenBellLeftLim`. -/
theorem lyndenBellLeftLim_def {ι : Type*} [Fintype ι] (L t : ι → ℝ) (x : ℝ) :
    lyndenBellLeftLim L t x =
      ltrcProductLimit (fun i ↦ -t i) (fun i ↦ -L i) (fun _ ↦ true) (-x) := rfl

/-- LTRC competing-risks cumulative incidence estimator for cause `r` (`0` = censored). -/
noncomputable def ltrcCumIncidence {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (cause : ι → ℕ) (r : ℕ) (x : ℝ) : ℝ :=
  let δAll : ι → Bool := fun i ↦ decide (cause i ≠ 0)
  let δr : ι → Bool := fun i ↦ decide (cause i = r)
  ∑ u ∈ (ltrcEventTimeFinset L t δr).filter (· ≤ x),
    discreteProdLeft (ltrcEventTimeFinset L t δAll)
      (fun v ↦ (ltrcEventCountAt L t δAll v : ℝ) / (ltrcAtRiskCount L t v : ℝ)) u *
      ((ltrcEventCountAt L t δr u : ℝ) / (ltrcAtRiskCount L t u : ℝ))

/-- Definitional expansion of `ProbabilityTheory.ltrcCumIncidence`. -/
theorem ltrcCumIncidence_def {ι : Type*} [Fintype ι]
    (L t : ι → ℝ) (cause : ι → ℕ) (r : ℕ) (x : ℝ) :
    ltrcCumIncidence L t cause r x =
      let δAll : ι → Bool := fun i ↦ decide (cause i ≠ 0)
      let δr : ι → Bool := fun i ↦ decide (cause i = r)
      ∑ u ∈ (ltrcEventTimeFinset L t δr).filter (· ≤ x),
        discreteProdLeft (ltrcEventTimeFinset L t δAll)
          (fun v ↦ (ltrcEventCountAt L t δAll v : ℝ) / (ltrcAtRiskCount L t v : ℝ)) u *
          ((ltrcEventCountAt L t δr u : ℝ) / (ltrcAtRiskCount L t u : ℝ)) := rfl

end FiniteSampleLTRC

/-! ### 2. Structural Inequalities, Breslow Bounds, Duhamel Identity, and CIF Partition -/

section LTRCProperties

variable {ι : Type*} [Fintype ι]

/-- At every time `u`, the LTRC event count is bounded by the strict-entry at-risk count. -/
theorem ltrcEventCountAt_le_ltrcAtRiskCount (L t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    ltrcEventCountAt L t δ u ≤ ltrcAtRiskCount L t u := by
  rw [ltrcEventCountAt_def, ltrcAtRiskCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2.1 ▸ hi.1, hi.2.1.ge⟩

/-- Strict-entry at-risk count never exceeds weak-entry at-risk count. -/
theorem ltrcAtRiskCount_le_ltrcWeakAtRiskCount (L t : ι → ℝ) (u : ℝ) :
    ltrcAtRiskCount L t u ≤ ltrcWeakAtRiskCount L t u := by
  rw [ltrcAtRiskCount_def, ltrcWeakAtRiskCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.le, hi.2⟩

/-- When no entry time equals `u`, `ltrcAtRiskCount L t u = ltrcWeakAtRiskCount L t u`. -/
theorem ltrcAtRiskCount_eq_ltrcWeakAtRiskCount {L t : ι → ℝ} {u : ℝ}
    (hne : ∀ i, L i ≠ u) :
    ltrcAtRiskCount L t u = ltrcWeakAtRiskCount L t u := by
  rw [ltrcAtRiskCount_def, ltrcWeakAtRiskCount_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hlt, hut⟩ ↦ ⟨hlt.le, hut⟩, fun ⟨hle, hut⟩ ↦ ⟨hle.lt_of_ne (hne i), hut⟩⟩

/-- At every threshold `u`, `ltrcAtRiskCount L t u ≤ Fintype.card ι`. -/
theorem ltrcAtRiskCount_le_card (L t : ι → ℝ) (u : ℝ) :
    ltrcAtRiskCount L t u ≤ Fintype.card ι := by
  rw [ltrcAtRiskCount_def]
  exact Finset.card_filter_le _ _

/-- Every observed event time `u ∈ ltrcEventTimeFinset L t δ` has `1 ≤ ltrcEventCountAt L t δ u`. -/
theorem one_le_ltrcEventCountAt_of_mem {L t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∈ ltrcEventTimeFinset L t δ) : 1 ≤ ltrcEventCountAt L t δ u := by
  obtain ⟨i, hlt, hδ, hti⟩ := mem_ltrcEventTimeFinset_iff.mp hu
  rw [ltrcEventCountAt_def]
  exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hti, hδ⟩⟩

/-- Every observed event time `u ∈ ltrcEventTimeFinset L t δ` has `0 < ltrcAtRiskCount L t u`. -/
theorem ltrcAtRiskCount_pos_of_mem {L t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∈ ltrcEventTimeFinset L t δ) : 0 < ltrcAtRiskCount L t u :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((one_le_ltrcEventCountAt_of_mem hu).trans (ltrcEventCountAt_le_ltrcAtRiskCount L t δ u))

/-- Outside `ltrcEventTimeFinset L t δ`, `ltrcEventCountAt L t δ u = 0`. -/
theorem ltrcEventCountAt_eq_zero_of_notMem {L t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∉ ltrcEventTimeFinset L t δ) : ltrcEventCountAt L t δ u = 0 := by
  rw [ltrcEventCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨hlt, hti, hδ⟩
  exact hu (mem_ltrcEventTimeFinset_iff.mpr ⟨i, hlt, hδ, hti⟩)

/-- Pointwise LTRC empirical hazard ratio lies in `[0, 1]`. -/
theorem ltrcEventCountAt_div_nonneg (L t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    0 ≤ (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ) := by
  positivity

/-- Pointwise LTRC empirical hazard ratio is at most `1`. -/
theorem ltrcEventCountAt_div_le_one (L t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (ltrcAtRiskCount L t u) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (ltrcEventCountAt_le_ltrcAtRiskCount L t δ u)

/-- Nonnegativity of `ltrcProductLimit`. -/
theorem ltrcProductLimit_nonneg (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    0 ≤ ltrcProductLimit L t δ x := by
  rw [ltrcProductLimit_def]
  exact Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u)

/-- Upper bound `ltrcProductLimit L t δ x ≤ 1`. -/
theorem ltrcProductLimit_le_one (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcProductLimit L t δ x ≤ 1 := by
  rw [ltrcProductLimit_def]
  exact Finset.prod_le_one₀
    (fun u _ ↦ sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u))
    (fun u _ ↦ sub_le_self 1 (ltrcEventCountAt_div_nonneg L t δ u))

/-- Nonnegativity of `ltrcWindowProductLimit`. -/
theorem ltrcWindowProductLimit_nonneg (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    0 ≤ ltrcWindowProductLimit a L t δ x := by
  rw [ltrcWindowProductLimit_def]
  exact Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u)

/-- Upper bound `ltrcWindowProductLimit a L t δ x ≤ 1`. -/
theorem ltrcWindowProductLimit_le_one (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ltrcWindowProductLimit a L t δ x ≤ 1 := by
  rw [ltrcWindowProductLimit_def]
  exact Finset.prod_le_one₀
    (fun u _ ↦ sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u))
    (fun u _ ↦ sub_le_self 1 (ltrcEventCountAt_div_nonneg L t δ u))

/-- Exact positivity criterion for `ltrcProductLimit`. -/
theorem ltrcProductLimit_pos_iff {L t : ι → ℝ} {δ : ι → Bool} {x : ℝ} :
    0 < ltrcProductLimit L t δ x ↔
      ∀ u ∈ ltrcEventTimeFinset L t δ, u ≤ x →
        ltrcEventCountAt L t δ u < ltrcAtRiskCount L t u := by
  constructor
  · intro hpos u hu hux
    have hmem : u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x) := Finset.mem_filter.mpr ⟨hu, hux⟩
    by_contra hnot
    have heq : ltrcEventCountAt L t δ u = ltrcAtRiskCount L t u :=
      le_antisymm (ltrcEventCountAt_le_ltrcAtRiskCount L t δ u) (not_lt.mp hnot)
    have hYpos : (ltrcAtRiskCount L t u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ltrcAtRiskCount_pos_of_mem hu).ne'
    have hzero : ltrcProductLimit L t δ x = 0 := by
      rw [ltrcProductLimit_def]
      exact Finset.prod_eq_zero hmem (by rw [heq, div_self hYpos, sub_self])
    exact hpos.ne' hzero
  · intro hlt
    rw [ltrcProductLimit_def]
    refine Finset.prod_pos fun u hu ↦ ?_
    obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
    have hYpos : 0 < (ltrcAtRiskCount L t u : ℝ) :=
      Nat.cast_pos.mpr (ltrcAtRiskCount_pos_of_mem huD)
    rw [sub_pos, div_lt_one hYpos]
    exact Nat.cast_lt.mpr (hlt u huD hux)

/-- When no observed event occurs at or below `a`, `ltrcWindowProductLimit` equals
`ltrcProductLimit`. -/
theorem ltrcWindowProductLimit_eq_ltrcProductLimit_of_forall_gt {a : ℝ} {L t : ι → ℝ}
    {δ : ι → Bool} (hgt : ∀ i, L i < t i → δ i = true → a < t i) (x : ℝ) :
    ltrcWindowProductLimit a L t δ x = ltrcProductLimit L t δ x := by
  rw [ltrcWindowProductLimit_def, ltrcProductLimit_def]
  congr 1; ext u
  simp only [Finset.mem_filter, mem_ltrcEventTimeFinset_iff]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨⟨i, hlt, hδ, hti⟩, hle⟩ ↦
    ⟨⟨i, hlt, hδ, hti⟩, hti ▸ hgt i hlt hδ, hle⟩⟩

/-- When no observed event occurs at or below `a`, `ltrcWindowNelsonAalen` equals
`ltrcNelsonAalen`. -/
theorem ltrcWindowNelsonAalen_eq_ltrcNelsonAalen_of_forall_gt {a : ℝ} {L t : ι → ℝ}
    {δ : ι → Bool} (hgt : ∀ i, L i < t i → δ i = true → a < t i) (x : ℝ) :
    ltrcWindowNelsonAalen a L t δ x = ltrcNelsonAalen L t δ x := by
  rw [ltrcWindowNelsonAalen_def, ltrcNelsonAalen_def]
  congr 1; ext u
  simp only [Finset.mem_filter, mem_ltrcEventTimeFinset_iff]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨⟨i, hlt, hδ, hti⟩, hle⟩ ↦
    ⟨⟨i, hlt, hδ, hti⟩, hti ▸ hgt i hlt hδ, hle⟩⟩

private lemma exp_neg_sub_one_sub_le_half_sq {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-p) - (1 - p) ≤ (1 / 2 : ℝ) * p ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - Real.exp (-s) - s + 1
  have hderiv : ∀ s : ℝ, HasDerivAt φ ((1 / 2 : ℝ) * (2 * s ^ (2 - 1)) -
      Real.exp (-s) * -1 - 1 + 0) s := fun s ↦
    ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id s).neg.exp).sub
      (hasDerivAt_id s)).add (hasDerivAt_const s 1)
  have hmono : Monotone φ := monotone_of_deriv_nonneg
    (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ by rw [(hderiv s).deriv]; linarith [Real.add_one_le_exp (-s)])
  have h0 : φ 0 ≤ φ p := hmono hp
  dsimp only [φ] at h0
  norm_num at h0
  linarith

/-- Quantitative Breslow exponential approximation bound for `ltrcProductLimit`. -/
theorem exp_neg_ltrcNelsonAalen_sub_ltrcProductLimit_le (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    0 ≤ Real.exp (-ltrcNelsonAalen L t δ x) - ltrcProductLimit L t δ x ∧
      Real.exp (-ltrcNelsonAalen L t δ x) - ltrcProductLimit L t δ x ≤
        (1 / 2 : ℝ) * ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (· ≤ x),
          ((ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)) ^ 2 := by
  let F := (ltrcEventTimeFinset L t δ).filter (· ≤ x)
  let p : ℝ → ℝ := fun u ↦ (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)
  have hle_exp : ltrcProductLimit L t δ x ≤ Real.exp (-ltrcNelsonAalen L t δ x) := by
    rw [ltrcProductLimit_def, ltrcNelsonAalen_def, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun u _ ↦ sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u))
      (fun u _ ↦ by linarith [Real.add_one_le_exp (-p u)])
  refine ⟨sub_nonneg.mpr hle_exp, ?_⟩
  have hf_le : ∀ u ∈ F, |Real.exp (-p u)| ≤ (1 : ℝ) := fun u _ ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact ltrcEventCountAt_div_nonneg L t δ u
  have hg_le : ∀ u ∈ F, |1 - p u| ≤ (1 : ℝ) := fun u _ ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u))]
    exact sub_le_self 1 (ltrcEventCountAt_div_nonneg L t δ u)
  have hprod := Finset.abs_prod_sub_prod_le F (C := (1 : ℝ)) zero_le_one hf_le hg_le
  rw [one_pow, one_mul] at hprod
  rw [ltrcProductLimit_def, ltrcNelsonAalen_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine (le_abs_self _).trans (hprod.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hge : 0 ≤ Real.exp (-p u) - (1 - p u) := by linarith [Real.add_one_le_exp (-p u)]
  rw [abs_of_nonneg hge]
  exact exp_neg_sub_one_sub_le_half_sq (ltrcEventCountAt_div_nonneg L t δ u)

/-- Quantitative Breslow exponential approximation bound for `ltrcWindowProductLimit`. -/
theorem exp_neg_ltrcWindowNelsonAalen_sub_ltrcWindowProductLimit_le
    (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    0 ≤ Real.exp (-ltrcWindowNelsonAalen a L t δ x) - ltrcWindowProductLimit a L t δ x ∧
      Real.exp (-ltrcWindowNelsonAalen a L t δ x) - ltrcWindowProductLimit a L t δ x ≤
        (1 / 2 : ℝ) * ∑ u ∈ (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x),
          ((ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)) ^ 2 := by
  let F := (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x)
  let p : ℝ → ℝ := fun u ↦ (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)
  have hle_exp : ltrcWindowProductLimit a L t δ x ≤
      Real.exp (-ltrcWindowNelsonAalen a L t δ x) := by
    rw [ltrcWindowProductLimit_def, ltrcWindowNelsonAalen_def, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun u _ ↦ sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u))
      (fun u _ ↦ by linarith [Real.add_one_le_exp (-p u)])
  refine ⟨sub_nonneg.mpr hle_exp, ?_⟩
  have hf_le : ∀ u ∈ F, |Real.exp (-p u)| ≤ (1 : ℝ) := fun u _ ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact ltrcEventCountAt_div_nonneg L t δ u
  have hg_le : ∀ u ∈ F, |1 - p u| ≤ (1 : ℝ) := fun u _ ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (ltrcEventCountAt_div_le_one L t δ u))]
    exact sub_le_self 1 (ltrcEventCountAt_div_nonneg L t δ u)
  have hprod := Finset.abs_prod_sub_prod_le F (C := (1 : ℝ)) zero_le_one hf_le hg_le
  rw [one_pow, one_mul] at hprod
  rw [ltrcWindowProductLimit_def, ltrcWindowNelsonAalen_def, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  refine (le_abs_self _).trans (hprod.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hge : 0 ≤ Real.exp (-p u) - (1 - p u) := by linarith [Real.add_one_le_exp (-p u)]
  rw [abs_of_nonneg hge]
  exact exp_neg_sub_one_sub_le_half_sq (ltrcEventCountAt_div_nonneg L t δ u)

/-- Expresses `ltrcWindowProductLimit a L t δ x` as `discreteProd` over a grid `G` containing
`(ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x)`. -/
theorem ltrcWindowProductLimit_eq_discreteProd (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool)
    {G : Finset ℝ} {x : ℝ}
    (hG : (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x) ⊆
      (G.filter (a < ·)).filter (· ≤ x)) :
    ltrcWindowProductLimit a L t δ x =
      discreteProd (G.filter (a < ·))
        (fun u ↦ (ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ)) x := by
  rw [ltrcWindowProductLimit_def, discreteProd_def]
  refine Finset.prod_subset hG fun u huG hunot ↦ ?_
  obtain ⟨huGa, hux⟩ := Finset.mem_filter.mp huG
  have hau : a < u := (Finset.mem_filter.mp huGa).2
  have huD : u ∉ ltrcEventTimeFinset L t δ :=
    fun h ↦ hunot (Finset.mem_filter.mpr ⟨h, hau, hux⟩)
  simp [ltrcEventCountAt_eq_zero_of_notMem huD]

/-- Normalized Gill–Duhamel error identity for `ltrcWindowProductLimit a L t δ x` against any
target discrete hazard `α` on `G.filter (a < ·)`. -/
theorem ltrcWindowProductLimit_sub_discreteProd_div (a : ℝ) (L t : ι → ℝ) (δ : ι → Bool)
    {G : Finset ℝ} {α : ℝ → ℝ} {x : ℝ}
    (hG : (ltrcEventTimeFinset L t δ).filter (fun u ↦ a < u ∧ u ≤ x) ⊆
      (G.filter (a < ·)).filter (· ≤ x))
    (hα : ∀ u ∈ (G.filter (a < ·)).filter (· ≤ x), 1 - α u ≠ 0) :
    (ltrcWindowProductLimit a L t δ x - discreteProd (G.filter (a < ·)) α x) /
        discreteProd (G.filter (a < ·)) α x =
      -∑ u ∈ (G.filter (a < ·)).filter (· ≤ x),
        (discreteProdLeft (G.filter (a < ·))
            (fun v ↦ (ltrcEventCountAt L t δ v : ℝ) / (ltrcAtRiskCount L t v : ℝ)) u /
          discreteProd (G.filter (a < ·)) α u) *
          ((ltrcEventCountAt L t δ u : ℝ) / (ltrcAtRiskCount L t u : ℝ) - α u) := by
  rw [ltrcWindowProductLimit_eq_discreteProd a L t δ hG, discreteProd_sub_div_discreteProd hα]

/-- Cumulative incidence partition identity: summing `ltrcCumIncidence` over any finite cause set
`C₀` containing all observed nonzero causes equals `1 - ltrcProductLimit L t (cause · ≠ 0) x`. -/
theorem sum_ltrcCumIncidence_eq_one_sub_ltrcProductLimit
    (L t : ι → ℝ) (cause : ι → ℕ) (C₀ : Finset ℕ)
    (hC₀_pos : ∀ r ∈ C₀, r ≠ 0)
    (hC₀_cov : ∀ i, L i < t i → cause i ≠ 0 → cause i ∈ C₀) (x : ℝ) :
    ∑ r ∈ C₀, ltrcCumIncidence L t cause r x =
      1 - ltrcProductLimit L t (fun i ↦ decide (cause i ≠ 0)) x := by
  classical
  let δAll : ι → Bool := fun i ↦ decide (cause i ≠ 0)
  let G : Finset ℝ := ltrcEventTimeFinset L t δAll
  let α : ℝ → ℝ := fun u ↦ (ltrcEventCountAt L t δAll u : ℝ) / (ltrcAtRiskCount L t u : ℝ)
  have hsub (r : ℕ) (hr : r ∈ C₀) :
      (ltrcEventTimeFinset L t (fun i ↦ decide (cause i = r))).filter (· ≤ x) ⊆ G.filter (· ≤ x) :=
    fun u hu ↦ by
      obtain ⟨hu_r, hux⟩ := Finset.mem_filter.mp hu
      obtain ⟨i, hlt, hcr, rfl⟩ := mem_ltrcEventTimeFinset_iff.mp hu_r
      have hne : cause i ≠ 0 := by rw [decide_eq_true_eq.mp hcr]; exact hC₀_pos r hr
      exact Finset.mem_filter.mpr
        ⟨mem_ltrcEventTimeFinset_iff.mpr ⟨i, hlt, decide_eq_true_eq.mpr hne, rfl⟩, hux⟩
  have hzero_out (r : ℕ) (u : ℝ)
      (hu : u ∉ (ltrcEventTimeFinset L t (fun i ↦ decide (cause i = r))).filter (· ≤ x))
      (huG : u ∈ G.filter (· ≤ x)) :
      ltrcEventCountAt L t (fun i ↦ decide (cause i = r)) u = 0 := by
    refine ltrcEventCountAt_eq_zero_of_notMem fun hmem ↦ hu ?_
    exact Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp huG).2⟩
  simp_rw [ltrcCumIncidence_def]
  have hrewrite :
      ∑ r ∈ C₀, ∑ u ∈ (ltrcEventTimeFinset L t (fun i ↦ decide (cause i = r))).filter (· ≤ x),
        discreteProdLeft G α u *
          ((ltrcEventCountAt L t (fun i ↦ decide (cause i = r)) u : ℝ) /
            (ltrcAtRiskCount L t u : ℝ)) =
      ∑ r ∈ C₀, ∑ u ∈ G.filter (· ≤ x),
        discreteProdLeft G α u *
          ((ltrcEventCountAt L t (fun i ↦ decide (cause i = r)) u : ℝ) /
            (ltrcAtRiskCount L t u : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_subset (hsub r hr) fun u huG hu ↦ ?_
    simp [hzero_out r u hu huG]
  rw [hrewrite, Finset.sum_comm]
  have hpart (u : ℝ) :
      (∑ r ∈ C₀, ltrcEventCountAt L t (fun i ↦ decide (cause i = r)) u) =
        ltrcEventCountAt L t δAll u := by
    simp_rw [ltrcEventCountAt_def]
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, δAll,
        decide_eq_true_eq]
      exact ⟨fun ⟨r, hr, hlt, htu, hcr⟩ ↦ ⟨hlt, htu, hcr ▸ hC₀_pos r hr⟩,
        fun ⟨hlt, htu, hne⟩ ↦ ⟨cause i, hC₀_cov i hlt hne, hlt, htu, rfl⟩⟩
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq]
      intro i hi₁ hi₂
      exact hne (hi₁.2.2.symm.trans hi₂.2.2)
  have hsum_G :
      ∑ u ∈ G.filter (· ≤ x),
        ∑ r ∈ C₀, discreteProdLeft G α u *
          ((ltrcEventCountAt L t (fun i ↦ decide (cause i = r)) u : ℝ) /
            (ltrcAtRiskCount L t u : ℝ)) =
      ∑ u ∈ G.filter (· ≤ x), discreteProdLeft G α u * α u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum, hpart u]
  rw [hsum_G]
  have hduhamel := discreteProd_sub_discreteProd G α 0 x
  have hone : ∀ u : ℝ, discreteProd G (0 : ℝ → ℝ) u = 1 := fun u ↦ by
    simp [discreteProd_def]
  simp_rw [hone, Pi.zero_apply, sub_zero, Finset.prod_const_one, mul_one] at hduhamel
  have hpl : ltrcProductLimit L t δAll x = discreteProd G α x := by
    rw [ltrcProductLimit_def, discreteProd_def]
  rw [hpl]
  linarith

end LTRCProperties

/-! ### 3. Population LTRC IPCW Identities and Oracle $U$-Statistics -/

section PopulationIPCW

/-- Population LTRC selection weight `K_LTRC(x) = P.real {ω | L ω < x ∧ x < C ω}`. -/
noncomputable def ltrcWeightFun {Ω : Type*} [MeasurableSpace Ω]
    (L C : Ω → ℝ) (P : Measure Ω) (x : ℝ) : ℝ :=
  P.real {ω | L ω < x ∧ x < C ω}

/-- Definitional expansion of `ProbabilityTheory.ltrcWeightFun`. -/
theorem ltrcWeightFun_def {Ω : Type*} [MeasurableSpace Ω] (L C : Ω → ℝ) (P : Measure Ω) (x : ℝ) :
    ltrcWeightFun L C P x = P.real {ω | L ω < x ∧ x < C ω} := rfl

/-- When `L` and `C` are independent under `P`, `ltrcWeightFun L C P x` factors into
`P.real {ω | L ω < x} * P.real {ω | x < C ω}`. -/
theorem ltrcWeightFun_eq_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {L C : Ω → ℝ} {P : Measure Ω} (hIndep : IndepFun L C P) (x : ℝ) :
    ltrcWeightFun L C P x = P.real {ω | L ω < x} * P.real {ω | x < C ω} := by
  have hpre : {ω | L ω < x ∧ x < C ω} = L ⁻¹' Set.Iio x ∩ C ⁻¹' Set.Ioi x := by
    ext ω; simp
  rw [ltrcWeightFun_def, hpre, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul _ _ measurableSet_Iio measurableSet_Ioi,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rfl

private lemma ltrc_ipcw_event_eq {X C L : ℝ} :
    (X < C ∧ L < min X C) ↔ (L < X ∧ X < C) := by
  refine ⟨fun ⟨hxc, hl⟩ ↦ ⟨(min_eq_left hxc.le ▸ hl), hxc⟩,
    fun ⟨hlx, hxc⟩ ↦ ⟨hxc, (min_eq_left hxc.le).symm ▸ hlx⟩⟩

/-- Population IPCW conditional-expectation identity: when `(C, L)` is independent of `X`,
`E[I(X < C) I(L < min X C) φ(min X C)] = E[φ(X) K_LTRC(X)]`. -/
theorem integral_ltrc_ipcw_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ : Integrable (fun ω ↦ φ (X ω)) P) :
    (∫ ω, (if X ω < C ω ∧ L ω < min (X ω) (C ω) then φ (min (X ω) (C ω)) else 0) ∂P) =
      ∫ ω, φ (X ω) * ltrcWeightFun L C P (X ω) ∂P := by
  let Y : Ω → ℝ × ℝ := fun ω ↦ (C ω, L ω)
  let μX : Measure ℝ := P.map X
  let μY : Measure (ℝ × ℝ) := P.map Y
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P :=
    hIndep.hasLaw_prod (hasLaw_map hX.aemeasurable) (hasLaw_map hCL.aemeasurable)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p.2.2 < p.1 ∧ p.1 < p.2.1 then φ p.1 else 0
  have hpt : ∀ ω,
      (if X ω < C ω ∧ L ω < min (X ω) (C ω) then φ (min (X ω) (C ω)) else 0) =
        G (X ω, Y ω) := fun ω ↦ by
    dsimp only [G, Y]
    by_cases hxc : X ω < C ω
    · rw [min_eq_left hxc.le]; simp [hxc]
    · simp [hxc]
  have hG_meas : Measurable G := by
    let S : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
    have hS : MeasurableSet S :=
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
    exact Measurable.ite hS (hφ_meas.comp measurable_fst) measurable_const
  have hφ_int_map : Integrable φ μX :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hX.aemeasurable).mpr hφ
  have hG_int : Integrable G (μX.prod μY) := by
    have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ |φ p.1|) (μX.prod μY) :=
      (measurePreserving_fst (μ := μX) (ν := μY)).integrable_comp_of_integrable
        hφ_int_map.abs
    refine hdom.mono' hG_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    dsimp only [G]
    split_ifs <;> simp [abs_nonneg]
  simp_rw [hpt]
  refine (hprod.integral_comp hG_meas.aestronglyMeasurable).trans ?_
  dsimp only [μX, μY] at hG_int ⊢
  rw [integral_prod G hG_int]
  have hinner : ∀ x : ℝ, (∫ y : ℝ × ℝ, G (x, y) ∂(P.map Y)) = φ x * ltrcWeightFun L C P x :=
    fun x ↦ by
      let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
      have hA : MeasurableSet A :=
        (measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const measurable_fst)
      have hGx : (fun y : ℝ × ℝ ↦ G (x, y)) = fun y ↦ φ x * A.indicator (1 : ℝ × ℝ → ℝ) y := by
        ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [G, A, hy]
      rw [hGx, integral_const_mul, integral_indicator_one hA, ltrcWeightFun_def,
        measureReal_def, measureReal_def, Measure.map_apply hCL hA]
      rfl
  have hint_x : Integrable (fun x : ℝ ↦ ∫ y : ℝ × ℝ, G (x, y) ∂(P.map Y)) (P.map X) :=
    hG_int.integral_prod_left
  simp_rw [hinner] at hint_x ⊢
  exact integral_map hX.aemeasurable hint_x.aestronglyMeasurable

/-- Population IPCW unbiasedness identity: under `(C, L) ⟂ᵢ X` and `0 < ltrcWeightFun L C P (X ω)`
a.e., dividing by `ltrcWeightFun L C P (min (X ω) (C ω))` recovers `E[φ(X)]`. -/
theorem integral_ltrc_ipcw_div_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ : Integrable (fun ω ↦ φ (X ω)) P) :
    (∫ ω, (if X ω < C ω ∧ L ω < min (X ω) (C ω)
        then φ (min (X ω) (C ω)) / ltrcWeightFun L C P (min (X ω) (C ω)) else 0) ∂P) =
      ∫ ω, φ (X ω) ∂P := by
  let Y : Ω → ℝ × ℝ := fun ω ↦ (C ω, L ω)
  let μX : Measure ℝ := P.map X
  let μY : Measure (ℝ × ℝ) := P.map Y
  let w : ℝ → ℝ := ltrcWeightFun L C P
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P :=
    hIndep.hasLaw_prod (hasLaw_map hX.aemeasurable) (hasLaw_map hCL.aemeasurable)
  -- Obtain `AEStronglyMeasurable w μX` via `integral_prod` on the constant kernel `1`.
  let S : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
  let G₁ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ S then 1 else 0
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
  have hG₁_int : Integrable G₁ (μX.prod μY) :=
    Integrable.of_bound (Measurable.ite hS measurable_const measurable_const).aestronglyMeasurable
      1 (.of_forall fun p ↦ by dsimp only [G₁]; split_ifs <;> norm_num)
  have hw_eq_int : ∀ x : ℝ, (∫ y : ℝ × ℝ, G₁ (x, y) ∂μY) = w x := fun x ↦ by
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hGx : (fun y : ℝ × ℝ ↦ G₁ (x, y)) = A.indicator (1 : ℝ × ℝ → ℝ) := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [G₁, S, A, hy]
    rw [hGx, integral_indicator_one hA]
    exact (measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl : (μY.real A) = w x)
  have hw_meas : AEStronglyMeasurable w μX :=
    hG₁_int.integral_prod_left.aestronglyMeasurable.congr (.of_forall hw_eq_int)
  let w_mk : ℝ → ℝ := hw_meas.aemeasurable.mk w
  have hw_mk_meas : Measurable w_mk := hw_meas.aemeasurable.measurable_mk
  have hw_mk_ae : w_mk =ᵐ[μX] w := hw_meas.aemeasurable.ae_eq_mk.symm
  let ψ : ℝ → ℝ := fun x ↦ if 0 < w x then φ x / w x else 0
  let ψ₀ : ℝ → ℝ := fun x ↦ if 0 < w_mk x then φ x / w_mk x else 0
  have hψ₀_meas : Measurable ψ₀ :=
    Measurable.ite (measurableSet_lt measurable_const hw_mk_meas)
      (hφ_meas.div hw_mk_meas) measurable_const
  have hψ_ae : ψ =ᵐ[μX] ψ₀ := by
    filter_upwards [hw_mk_ae] with x hx
    simp [ψ, ψ₀, hx]
  have hψ_meas : AEStronglyMeasurable ψ μX := hψ₀_meas.aestronglyMeasurable.congr hψ_ae.symm
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ S then ψ p.1 else 0
  have hG_aem : AEStronglyMeasurable G (μX.prod μY) := by
    refine ((hψ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator
      hS).congr (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S <;> simp [G, hp]
  have hw_mk_pos_μX : ∀ᵐ x ∂μX, 0 < w_mk x :=
    (ae_map_iff hX.aemeasurable (measurableSet_lt measurable_const hw_mk_meas)).mpr (by
      filter_upwards [hw_pos, (hX.quasiMeasurePreserving P).ae_eq_comp hw_mk_ae] with ω h1 h2
      change w_mk (X ω) = w (X ω) at h2
      rw [h2]; exact h1)
  have hw_pos_μX : ∀ᵐ x ∂μX, 0 < w x :=
    hw_mk_pos_μX.mp (hw_mk_ae.mono fun x hx h ↦ hx ▸ h)
  have hG_fin : HasFiniteIntegral G (μX.prod μY) := by
    rw [HasFiniteIntegral, lintegral_prod _ hG_aem.eNorm]
    have hinner_enorm : ∀ᵐ x ∂μX,
        (∫⁻ y : ℝ × ℝ, ‖G (x, y)‖ₑ ∂μY) = ‖φ x‖ₑ := by
      filter_upwards [hw_pos_μX] with x hx
      let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
      have hA : MeasurableSet A :=
        (measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const measurable_fst)
      have hpt : (fun y : ℝ × ℝ ↦ ‖G (x, y)‖ₑ) = fun y ↦ A.indicator (fun _ ↦ ‖ψ x‖ₑ) y := by
        ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [G, S, A, hy]
      rw [hpt, lintegral_indicator hA, setLIntegral_const]
      have hμYA : μY A = ENNReal.ofReal (w x) := by
        rw [← ofReal_measureReal]
        congr 1
        exact (measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl : (μY.real A) = w x)
      rw [hμYA]
      have hψ_eq : ψ x = φ x / w x := by simp [ψ, hx]
      rw [hψ_eq, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hx,
        ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg (φ x)) hx.le),
        div_mul_cancel₀ _ hx.ne', ← Real.eNorm_eq_ofReal_abs]
    rw [lintegral_congr_ae hinner_enorm, lintegral_map' hφ_meas.eNorm.aemeasurable hX.aemeasurable]
    exact hφ.hasFiniteIntegral
  have hG_int : Integrable G (μX.prod μY) := ⟨hG_aem, hG_fin⟩
  have hpt_ω : ∀ᵐ ω ∂P,
      (if X ω < C ω ∧ L ω < min (X ω) (C ω)
        then φ (min (X ω) (C ω)) / w (min (X ω) (C ω)) else 0) =
      G (X ω, Y ω) := by
    filter_upwards [hw_pos] with ω hω
    have hω' : 0 < w (X ω) := hω
    dsimp only [G, S, Y, ψ]
    by_cases hxc : X ω < C ω
    · rw [min_eq_left hxc.le]
      by_cases hlx : L ω < X ω <;> simp [hxc, hlx, hω']
    · simp [hxc]
  rw [integral_congr_ae hpt_ω]
  refine (hprod.integral_comp hG_aem).trans ?_
  dsimp only [μX, μY] at hG_int ⊢
  rw [integral_prod G hG_int]
  have hinner_eq : ∀ᵐ x ∂μX, (∫ y : ℝ × ℝ, G (x, y) ∂μY) = φ x := by
    filter_upwards [hw_pos_μX] with x hx
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hGx : (fun y : ℝ × ℝ ↦ G (x, y)) = fun y ↦ ψ x * A.indicator (1 : ℝ × ℝ → ℝ) y := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [G, S, A, hy]
    rw [hGx, integral_const_mul, integral_indicator_one hA]
    have hμYA : μY.real A = w x :=
      measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl
    have hψ_eq : ψ x = φ x / w x := by simp [ψ, hx]
    rw [hμYA, hψ_eq, div_mul_cancel₀ _ hx.ne']
  rw [integral_congr_ae hinner_eq]
  exact integral_map hX.aemeasurable hφ_meas.aestronglyMeasurable

/-- Oracle IPCW kernel of order `r + 1` for failure times `X`, censoring times `C`, truncation
times `L`, weight function `w : ℝ → ℝ`, and symmetric kernel `h : (Fin (r + 1) → ℝ) → ℝ`. -/
noncomputable def ltrcOracleKernel {Ω : Type*} {r : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin (r + 1) → Ω) : ℝ :=
  h (fun i ↦ min (X (z i)) (C (z i))) *
    ∏ i : Fin (r + 1),
      if X (z i) < C (z i) ∧ L (z i) < min (X (z i)) (C (z i))
      then (w (min (X (z i)) (C (z i))))⁻¹ else 0

/-- Definitional expansion of `ProbabilityTheory.ltrcOracleKernel`. -/
theorem ltrcOracleKernel_def {Ω : Type*} {r : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin (r + 1) → Ω) :
    ltrcOracleKernel L X C w h z =
      h (fun i ↦ min (X (z i)) (C (z i))) *
        ∏ i : Fin (r + 1),
          if X (z i) < C (z i) ∧ L (z i) < min (X (z i)) (C (z i))
          then (w (min (X (z i)) (C (z i))))⁻¹ else 0 := rfl

/-- Symmetry of `ltrcOracleKernel` whenever `h` is symmetric. -/
theorem isSymmetricKernel_ltrcOracleKernel {Ω : Type*} {r : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) {h : (Fin (r + 1) → ℝ) → ℝ} (hh : IsSymmetricKernel h) :
    IsSymmetricKernel (ltrcOracleKernel L X C w h) := by
  intro e z
  rw [ltrcOracleKernel_def, ltrcOracleKernel_def]
  congr 1
  · exact hh e (fun i ↦ min (X (z i)) (C (z i)))
  · exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- Oracle IPCW LTRC $U$-statistic of order `r + 1` on sample `z : Fin n → Ω`. -/
noncomputable def ltrcOracleUStatistic {Ω : Type*} {r n : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) : ℝ :=
  orderedUStatistic (ltrcOracleKernel L X C w h) z

/-- Definitional expansion of `ProbabilityTheory.ltrcOracleUStatistic`. -/
theorem ltrcOracleUStatistic_def {Ω : Type*} {r n : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) :
    ltrcOracleUStatistic L X C w h z =
      orderedUStatistic (ltrcOracleKernel L X C w h) z := rfl

private lemma enorm_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

private lemma integral_pi_prod_eq_prod {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] :
    ∀ {m : ℕ} (f : Fin m → β → ℝ),
      (∀ i, Integrable (f i) ν) →
      (∫ y : Fin m → β, (∏ i : Fin m, f i (y i)) ∂(Measure.pi fun _ : Fin m ↦ ν)) =
        ∏ i : Fin m, ∫ u, f i u ∂ν
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm
    have hmp : MeasurePreserving e (ν.prod (Measure.pi fun _ : Fin m ↦ ν))
        (Measure.pi fun _ : Fin (m + 1) ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hpt : ∀ p : β × (Fin m → β),
        (∏ i : Fin (m + 1), f i (e p i)) = f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
      intro p
      have he : e p = Fin.cons p.1 p.2 :=
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
      rw [he, Fin.prod_univ_succ]
      simp
    rw [← hmp.integral_comp' (g := fun y : Fin (m + 1) → β ↦ ∏ i : Fin (m + 1), f i (y i))]
    simp_rw [hpt]
    rw [integral_prod_mul (f 0) (fun u : Fin m → β ↦ ∏ j : Fin m, f j.succ (u j)),
      integral_pi_prod_eq_prod ν (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma lintegral_pi_prod_eq_prod {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] :
    ∀ {m : ℕ} (f : Fin m → β → ℝ≥0∞),
      (∀ i, AEMeasurable (f i) ν) →
      (∫⁻ y : Fin m → β, (∏ i : Fin m, f i (y i)) ∂(Measure.pi fun _ : Fin m ↦ ν)) =
        ∏ i : Fin m, ∫⁻ u, f i u ∂ν
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    let πm : Measure (Fin m → β) := Measure.pi fun _ : Fin m ↦ ν
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm
    have hmp : MeasurePreserving e (ν.prod πm) (Measure.pi fun _ : Fin (m + 1) ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hpt : ∀ p : β × (Fin m → β),
        (∏ i : Fin (m + 1), f i (e p i)) = f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
      intro p
      have he : e p = Fin.cons p.1 p.2 :=
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
      rw [he, Fin.prod_univ_succ]
      simp
    let g0 : β → ℝ≥0∞ := (hf 0).mk (f 0)
    have hg0_meas : Measurable g0 := (hf 0).measurable_mk
    have hg0_ae : f 0 =ᵐ[ν] g0 := (hf 0).ae_eq_mk
    let gt : Fin m → β → ℝ≥0∞ := fun j ↦ (hf j.succ).mk (f j.succ)
    have hgt_meas : ∀ j : Fin m, Measurable (gt j) := fun j ↦ (hf j.succ).measurable_mk
    have hgt_ae : ∀ j : Fin m, f j.succ =ᵐ[ν] gt j := fun j ↦ (hf j.succ).ae_eq_mk
    have hmeas_tail : Measurable (fun u : Fin m → β ↦ ∏ j : Fin m, gt j (u j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hgt_meas j).comp (measurable_pi_apply j)
    have htail_ae : (fun u : Fin m → β ↦ ∏ j : Fin m, f j.succ (u j)) =ᵐ[πm]
        fun u : Fin m → β ↦ ∏ j : Fin m, gt j (u j) := by
      have hall : ∀ᵐ u ∂πm, ∀ j : Fin m, f j.succ (u j) = gt j (u j) :=
        ae_all_iff.mpr fun j ↦
          (measurePreserving_eval (fun _ : Fin m ↦ ν) j).quasiMeasurePreserving.ae (hgt_ae j)
      filter_upwards [hall] with u hu
      exact Finset.prod_congr rfl fun j _ ↦ hu j
    have hprod_ae :
        (fun p : β × (Fin m → β) ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) =ᵐ[ν.prod πm]
        fun p : β × (Fin m → β) ↦ g0 p.1 * ∏ j : Fin m, gt j (p.2 j) := by
      have h1 : (fun p : β × (Fin m → β) ↦ f 0 p.1) =ᵐ[ν.prod πm] fun p ↦ g0 p.1 :=
        Measure.quasiMeasurePreserving_fst.ae hg0_ae
      have h2 : (fun p : β × (Fin m → β) ↦ ∏ j : Fin m, f j.succ (p.2 j)) =ᵐ[ν.prod πm]
          fun p ↦ ∏ j : Fin m, gt j (p.2 j) :=
        Measure.quasiMeasurePreserving_snd.ae htail_ae
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    simp_rw [hpt]
    rw [lintegral_congr_ae hprod_ae,
      lintegral_prod_mul hg0_meas.aemeasurable hmeas_tail.aemeasurable,
      ← lintegral_congr_ae hg0_ae, ← lintegral_congr_ae htail_ae,
      lintegral_pi_prod_eq_prod ν (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Fin.prod_univ_succ]

private def piProdEquivLtrc (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] (m : ℕ) :
    (Fin m → α × β) ≃ᵐ (Fin m → α) × (Fin m → β) where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv | (_, _) => rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

private def prodFourMidSwapLtrc (α₁ α₂ β₁ β₂ : Type*)
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂] :
    (α₁ × β₁) × (α₂ × β₂) ≃ᵐ (α₁ × α₂) × (β₁ × β₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv | ((_, _), (_, _)) => rfl
  right_inv | ((_, _), (_, _)) => rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma measurePreserving_prodFourMidSwapLtrc
    {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (prodFourMidSwapLtrc α₁ α₂ β₁ β₂)
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  refine ⟨(prodFourMidSwapLtrc α₁ α₂ β₁ β₂).measurable, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (prodFourMidSwapLtrc α₁ α₂ β₁ β₂).measurable (hs.prod ht)]
  let f : α₁ × α₂ → ℝ≥0∞ := s.indicator 1
  let g : β₁ × β₂ → ℝ≥0∞ := t.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hs
  have hg_meas : Measurable g := measurable_const.indicator ht
  have hpre_ind :
      (⇑(prodFourMidSwapLtrc α₁ α₂ β₁ β₂) ⁻¹' (s ×ˢ t)).indicator
        (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) =
      fun p ↦ f (p.1.1, p.2.1) * g (p.1.2, p.2.2) := by
    ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    by_cases ha : (a₁, a₂) ∈ s <;> by_cases hb : (b₁, b₂) ∈ t <;>
      simp [f, g, prodFourMidSwapLtrc, ha, hb]
  rw [← lintegral_indicator_one ((prodFourMidSwapLtrc α₁ α₂ β₁ β₂).measurable (hs.prod ht)),
    hpre_ind]
  have hf12 : Measurable (fun p : (α₁ × β₁) × (α₂ × β₂) ↦ f (p.1.1, p.2.1)) :=
    hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hg12 : Measurable (fun p : (α₁ × β₁) × (α₂ × β₂) ↦ g (p.1.2, p.2.2)) :=
    hg_meas.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  rw [lintegral_prod (fun p : (α₁ × β₁) × (α₂ × β₂) ↦ f (p.1.1, p.2.1) * g (p.1.2, p.2.2))
    (hf12.mul hg12).aemeasurable]
  have hinner : ∀ p₁ : α₁ × β₁,
      (∫⁻ p₂ : α₂ × β₂, f (p₁.1, p₂.1) * g (p₁.2, p₂.2) ∂(μ₂.prod ν₂)) =
      (∫⁻ a₂ : α₂, f (p₁.1, a₂) ∂μ₂) * (∫⁻ b₂ : β₂, g (p₁.2, b₂) ∂ν₂) := fun p₁ ↦
    lintegral_prod_mul (hf_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hinner]
  have hm1 : Measurable (fun a₁ : α₁ ↦ ∫⁻ a₂ : α₂, f (a₁, a₂) ∂μ₂) :=
    Measurable.lintegral_prod_right' hf_meas
  have hm2 : Measurable (fun b₁ : β₁ ↦ ∫⁻ b₂ : β₂, g (b₁, b₂) ∂ν₂) :=
    Measurable.lintegral_prod_right' hg_meas
  rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
    ← lintegral_prod f hf_meas.aemeasurable, ← lintegral_prod g hg_meas.aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

private lemma measurePreserving_piProd_ltrc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ m : ℕ, MeasurePreserving (piProdEquivLtrc α β m)
      (Measure.pi fun _ : Fin m ↦ μ.prod ν)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))
  | 0 => by
    refine ⟨(piProdEquivLtrc α β 0).measurable, ?_⟩
    ext s _
    have hs_cases : s = ∅ ∨ s = Set.univ := by
      by_cases hne : s.Nonempty
      · right; obtain ⟨x, hx⟩ := hne
        exact Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
      · left; exact Set.not_nonempty_iff_eq_empty.mp hne
    rcases hs_cases with rfl | rfl <;> simp
  | m + 1 => by
    have ih := measurePreserving_piProd_ltrc μ ν m
    let eZ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0
    let eA := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm
    let eB := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm
    have mp1 : MeasurePreserving eZ (Measure.pi fun _ : Fin (m + 1) ↦ μ.prod ν)
        ((μ.prod ν).prod (Measure.pi fun _ : Fin m ↦ μ.prod ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ.prod ν) 0
    have mp2 : MeasurePreserving (Prod.map id (piProdEquivLtrc α β m))
        ((μ.prod ν).prod (Measure.pi fun _ : Fin m ↦ μ.prod ν))
        ((μ.prod ν).prod ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))) :=
      (MeasurePreserving.id (μ.prod ν)).prod ih
    have mp3 := measurePreserving_prodFourMidSwapLtrc μ ν
      (Measure.pi fun _ : Fin m ↦ μ) (Measure.pi fun _ : Fin m ↦ ν)
    have mp4 : MeasurePreserving (Prod.map eA eB)
        ((μ.prod (Measure.pi fun _ : Fin m ↦ μ)).prod (ν.prod (Measure.pi fun _ : Fin m ↦ ν)))
        ((Measure.pi fun _ : Fin (m + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm.prod
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hcomp : ⇑(piProdEquivLtrc α β (m + 1)) =
        Prod.map eA eB ∘
          ⇑(prodFourMidSwapLtrc α (Fin m → α) β (Fin m → β)) ∘
          Prod.map id ⇑(piProdEquivLtrc α β m) ∘ ⇑eZ := by
      ext z i
      · refine Fin.cases ?_ ?_ i
        · simp [piProdEquivLtrc, eZ, eA, prodFourMidSwapLtrc]
        · intro j; simp [piProdEquivLtrc, eZ, eA, prodFourMidSwapLtrc, Fin.tail]
      · refine Fin.cases ?_ ?_ i
        · simp [piProdEquivLtrc, eZ, eB, prodFourMidSwapLtrc]
        · intro j; simp [piProdEquivLtrc, eZ, eB, prodFourMidSwapLtrc, Fin.tail]
    rw [hcomp]
    exact mp4.comp (mp3.comp (mp2.comp mp1))

/-- Integrability and exact expectation identity for `ltrcOracleKernel` under `(C, L) ⟂ᵢ X`:
when `0 < ltrcWeightFun L C P (X ω)` a.e. and `h` is integrable under `(P.map X)^{⊗ (r + 1)}`,
`ltrcOracleKernel L X C (ltrcWeightFun L C P) h` is integrable under `P^{⊗ (r + 1)}` with
expectation equal to `∫ x, h x ∂(P.map X)^{⊗ (r + 1)}`. -/
theorem integrable_and_integral_ltrcOracleKernel_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ P.map X)) :
    Integrable (ltrcOracleKernel L X C (ltrcWeightFun L C P) h)
        (Measure.pi fun _ : Fin (r + 1) ↦ P) ∧
      (∫ z : Fin (r + 1) → Ω, ltrcOracleKernel L X C (ltrcWeightFun L C P) h z
          ∂(Measure.pi fun _ : Fin (r + 1) ↦ P)) =
        ∫ x : Fin (r + 1) → ℝ, h x ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X) := by
  let Y : Ω → ℝ × ℝ := fun ω ↦ (C ω, L ω)
  let μX : Measure ℝ := P.map X
  let μY : Measure (ℝ × ℝ) := P.map Y
  let πX : Measure (Fin (r + 1) → ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ μX
  let πY : Measure (Fin (r + 1) → ℝ × ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ μY
  let πP : Measure (Fin (r + 1) → Ω) := Measure.pi fun _ : Fin (r + 1) ↦ P
  let w : ℝ → ℝ := ltrcWeightFun L C P
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P :=
    hIndep.hasLaw_prod (hasLaw_map hX.aemeasurable) (hasLaw_map hCL.aemeasurable)
  have hpi_map :
      πP.map (fun (z : Fin (r + 1) → Ω) (i : Fin (r + 1)) ↦ (X (z i), Y (z i))) =
      Measure.pi fun _ : Fin (r + 1) ↦ μX.prod μY := by
    rw [Measure.pi_map_pi fun _ ↦ hprod.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ hprod.map_eq)
  have hsplit_meas :
      Measurable (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ X (z i), fun i ↦ Y (z i))) :=
    (measurable_pi_iff.mpr fun i ↦ hX.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ hCL.comp (measurable_pi_apply i))
  have hsplit_law :
      HasLaw (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ X (z i), fun i ↦ Y (z i)))
        (πX.prod πY) πP := by
    refine ⟨hsplit_meas.aemeasurable, ?_⟩
    have hcomp :
        (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ X (z i), fun i ↦ Y (z i))) =
        ⇑(piProdEquivLtrc ℝ (ℝ × ℝ) (r + 1)) ∘
          (fun (z : Fin (r + 1) → Ω) (i : Fin (r + 1)) ↦ (X (z i), Y (z i))) := rfl
    have hmeas_z : Measurable (fun (z : Fin (r + 1) → Ω) (i : Fin (r + 1)) ↦ (X (z i), Y (z i))) :=
      measurable_pi_iff.mpr fun i ↦
        (hX.comp (measurable_pi_apply i)).prodMk (hCL.comp (measurable_pi_apply i))
    rw [hcomp, ← Measure.map_map (piProdEquivLtrc ℝ (ℝ × ℝ) (r + 1)).measurable hmeas_z,
      hpi_map, (measurePreserving_piProd_ltrc μX μY (r + 1)).map_eq]
  have hw_meas : AEStronglyMeasurable w μX := by
    let S₁ : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
    let G₁ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ S₁ then 1 else 0
    have hS₁ : MeasurableSet S₁ :=
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
    have hG₁_meas : Measurable G₁ := Measurable.ite hS₁ measurable_const measurable_const
    have hG₁_int : Integrable G₁ (μX.prod μY) :=
      Integrable.of_bound hG₁_meas.aestronglyMeasurable
        1 (.of_forall fun p ↦ by dsimp only [G₁]; split_ifs <;> norm_num)
    refine hG₁_int.integral_prod_left.aestronglyMeasurable.congr (.of_forall fun x ↦ ?_)
    change (∫ y : ℝ × ℝ, G₁ (x, y) ∂μY) = w x
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hGx : (fun y : ℝ × ℝ ↦ G₁ (x, y)) = A.indicator (1 : ℝ × ℝ → ℝ) := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [G₁, S₁, A, hy]
    rw [hGx, integral_indicator_one hA]
    exact (measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl : (μY.real A) = w x)
  let w_mk : ℝ → ℝ := hw_meas.aemeasurable.mk w
  have hw_mk_meas : Measurable w_mk := hw_meas.aemeasurable.measurable_mk
  have hw_mk_ae : w_mk =ᵐ[μX] w := hw_meas.aemeasurable.ae_eq_mk.symm
  have hw_mk_pos_μX : ∀ᵐ x ∂μX, 0 < w_mk x :=
    (ae_map_iff hX.aemeasurable (measurableSet_lt measurable_const hw_mk_meas)).mpr (by
      filter_upwards [hw_pos, (hX.quasiMeasurePreserving P).ae_eq_comp hw_mk_ae] with ω h1 h2
      change w_mk (X ω) = w (X ω) at h2
      rw [h2]; exact h1)
  have hw_pos_μX : ∀ᵐ x ∂μX, 0 < w x :=
    hw_mk_pos_μX.mp (hw_mk_ae.mono fun x hx h ↦ hx ▸ h)
  have hw_pos_πX : ∀ᵐ x ∂πX, ∀ i : Fin (r + 1), 0 < w (x i) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin (r + 1) ↦ μX) i).quasiMeasurePreserving.ae hw_pos_μX
  have hw_mk_πX : ∀ᵐ x ∂πX, ∀ i : Fin (r + 1), w_mk (x i) = w (x i) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin (r + 1) ↦ μX) i).quasiMeasurePreserving.ae hw_mk_ae
  let S₂ : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
  let g₂ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ S₂ then (w_mk p.1)⁻¹ else 0
  have hg₂_meas : Measurable g₂ := by
    have hS₂ : MeasurableSet S₂ :=
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
    exact Measurable.ite hS₂ (hw_mk_meas.inv.comp measurable_fst) measurable_const
  let g : ℝ → ℝ × ℝ → ℝ := fun x y ↦ g₂ (x, y)
  have hg_meas : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2) := hg₂_meas
  let K : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ × ℝ) → ℝ :=
    fun p ↦ h p.1 * ∏ i : Fin (r + 1), g₂ (p.1 i, p.2 i)
  have hK_meas : Measurable K :=
    (hh_meas.comp measurable_fst).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦
        hg₂_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))
  have hsplit_qmp :
      QuasiMeasurePreserving (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ X (z i), fun i ↦ Y (z i)))
        πP (πX.prod πY) :=
    ⟨hsplit_meas.aemeasurable, hsplit_law.map_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hK_ae :
      (fun z : Fin (r + 1) → Ω ↦ ltrcOracleKernel L X C w h z) =ᵐ[πP]
      (fun z : Fin (r + 1) → Ω ↦ K (fun i ↦ X (z i), fun i ↦ Y (z i))) := by
    have hmk_πP : ∀ᵐ z ∂πP, ∀ i : Fin (r + 1), w_mk (X (z i)) = w (X (z i)) :=
      hsplit_qmp.ae (measurePreserving_fst.quasiMeasurePreserving.ae hw_mk_πX)
    filter_upwards [hmk_πP] with z hz
    dsimp only [ltrcOracleKernel, K, g₂, S₂, Y]
    by_cases hall : ∀ i : Fin (r + 1), X (z i) < C (z i) ∧ L (z i) < min (X (z i)) (C (z i))
    · have hmin : (fun i ↦ min (X (z i)) (C (z i))) = fun i ↦ X (z i) :=
        funext fun i ↦ min_eq_left (hall i).1.le
      rw [hmin]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxc : X (z i) < C (z i) := (hall i).1
      have hlx : L (z i) < X (z i) := min_eq_left hxc.le ▸ (hall i).2
      simp [hxc, hlx, min_eq_left hxc.le, hz i]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hnot : (X (z i₀), (C (z i₀), L (z i₀))) ∉
          {p : ℝ × ℝ × ℝ | p.2.2 < p.1 ∧ p.1 < p.2.1} := fun hmem ↦
        (hi₀ hmem.2).not_gt ((min_eq_left hmem.2.le).symm ▸ hmem.1)
      have hp1 : (∏ i : Fin (r + 1),
          if X (z i) < C (z i) ∧ L (z i) < min (X (z i)) (C (z i))
          then (w (min (X (z i)) (C (z i))))⁻¹ else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          by_cases h1 : X (z i₀) < C (z i₀) ∧ L (z i₀) < min (X (z i₀)) (C (z i₀))
          · exact absurd (hi₀ h1.1) h1.2.not_ge
          · simp only [h1, ↓reduceIte])
      have hp2 : (∏ i : Fin (r + 1),
          if (X (z i), (C (z i), L (z i))) ∈ {p : ℝ × ℝ × ℝ | p.2.2 < p.1 ∧ p.1 < p.2.1}
          then (w_mk (X (z i)))⁻¹ else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hnot, ↓reduceIte])
      rw [hp1, hp2, mul_zero, mul_zero]
  have hinner_enorm : ∀ x : ℝ, 0 < w x → w_mk x = w x →
      (∫⁻ y : ℝ × ℝ, ‖g x y‖ₑ ∂μY) = 1 := fun x hxpos hxeq ↦ by
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hpt : (fun y : ℝ × ℝ ↦ ‖g x y‖ₑ) = A.indicator (fun _ ↦ ‖(w x)⁻¹‖ₑ) := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [g, g₂, S₂, A, hxeq, hy]
    rw [hpt, lintegral_indicator hA, setLIntegral_const]
    have hμYA : μY A = ENNReal.ofReal (w x) := by
      rw [← ofReal_measureReal]
      congr 1
      exact (measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl : (μY.real A) = w x)
    rw [hμYA, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hxpos),
      ENNReal.ofReal_inv_of_pos hxpos, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hxpos).ne'
        ENNReal.ofReal_ne_top]
  have hK_int : Integrable K (πX.prod πY) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK_meas.eNorm.aemeasurable]
    have houter : ∀ᵐ x ∂πX, (∫⁻ y : Fin (r + 1) → ℝ × ℝ, ‖K (x, y)‖ₑ ∂πY) = ‖h x‖ₑ := by
      filter_upwards [hw_pos_πX, hw_mk_πX] with x hxpos hxmk
      have hpt : (fun y : Fin (r + 1) → ℝ × ℝ ↦ ‖K (x, y)‖ₑ) =
          fun y ↦ ‖h x‖ₑ * ∏ i : Fin (r + 1), ‖g (x i) (y i)‖ₑ := by
        ext y
        simp only [K, g, eNorm_mul, enorm_finset_prod_real]
      have hprod_meas : Measurable
          (fun y : Fin (r + 1) → ℝ × ℝ ↦ ∏ i : Fin (r + 1), ‖g (x i) (y i)‖ₑ) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (hg_meas.comp (measurable_const.prodMk measurable_id)).eNorm.comp (measurable_pi_apply i)
      rw [hpt, lintegral_const_mul _ hprod_meas,
        lintegral_pi_prod_eq_prod μY (fun i u ↦ ‖g (x i) u‖ₑ) fun i ↦
          (hg_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable]
      have hone : (∏ i : Fin (r + 1), ∫⁻ u : ℝ × ℝ, ‖g (x i) u‖ₑ ∂μY) = 1 :=
        Finset.prod_eq_one fun i _ ↦ hinner_enorm (x i) (hxpos i) (hxmk i)
      rw [hone, mul_one]
    rw [lintegral_congr_ae houter]
    exact hh_int.hasFiniteIntegral
  have hint_P : Integrable (ltrcOracleKernel L X C w h) πP :=
    ((integrable_map_measure hK_meas.aestronglyMeasurable hsplit_law.aemeasurable).mp
      (hsplit_law.map_eq.symm ▸ hK_int)).congr hK_ae.symm
  refine ⟨hint_P, ?_⟩
  rw [integral_congr_ae hK_ae]
  refine (hsplit_law.integral_comp hK_meas.aestronglyMeasurable).trans ?_
  dsimp only [πX, πY] at hK_int ⊢
  rw [integral_prod K hK_int]
  have hinner_real : ∀ x : ℝ, 0 < w x → w_mk x = w x →
      (∫ y : ℝ × ℝ, g x y ∂μY) = 1 := fun x hxpos hxeq ↦ by
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hGx : (fun y : ℝ × ℝ ↦ g x y) = fun y ↦ (w x)⁻¹ * A.indicator (1 : ℝ × ℝ → ℝ) y := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [g, g₂, S₂, A, hxeq, hy]
    rw [hGx, integral_const_mul, integral_indicator_one hA]
    have hμYA : μY.real A = w x :=
      measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl
    rw [hμYA, inv_mul_cancel₀ hxpos.ne']
  have houter_real : ∀ᵐ x ∂(Measure.pi fun _ : Fin (r + 1) ↦ μX),
      (∫ y : Fin (r + 1) → ℝ × ℝ, K (x, y) ∂(Measure.pi fun _ : Fin (r + 1) ↦ μY)) = h x := by
    filter_upwards [hw_pos_πX, hw_mk_πX] with x hxpos hxmk
    have hpt : (fun y : Fin (r + 1) → ℝ × ℝ ↦ K (x, y)) =
        fun y ↦ h x * ∏ i : Fin (r + 1), g (x i) (y i) := rfl
    rw [hpt, integral_const_mul, integral_pi_prod_eq_prod μY (fun i u ↦ g (x i) u) fun i ↦ by
      have hg_int_x : Integrable (fun u : ℝ × ℝ ↦ g (x i) u) μY := by
        refine ⟨(hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, hinner_enorm (x i) (hxpos i) (hxmk i)]
        exact ENNReal.one_lt_top
      exact hg_int_x]
    have hone : (∏ i : Fin (r + 1), ∫ u : ℝ × ℝ, g (x i) u ∂μY) = 1 :=
      Finset.prod_eq_one fun i _ ↦ hinner_real (x i) (hxpos i) (hxmk i)
    rw [hone, mul_one]
  exact integral_congr_ae houter_real

/-- Exact finite-sample unbiasedness of `ltrcOracleUStatistic` for all `n ≥ r + 1`:
under `(C, L) ⟂ᵢ X` and `0 < ltrcWeightFun L C P (X ω)` a.e.,
`E_{P^{⊗ n}}[U_m^LTRC] = E_{(P.map X)^{⊗ (r + 1)}}[h]`. -/
theorem integral_ltrcOracleUStatistic_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {r n : ℕ} (hrn : r + 1 ≤ n) {h : (Fin (r + 1) → ℝ) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ P.map X)) :
    (∫ z : Fin n → Ω, ltrcOracleUStatistic L X C (ltrcWeightFun L C P) h z
        ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫ x : Fin (r + 1) → ℝ, h x ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X) := by
  obtain ⟨hker_int, hker_eq⟩ :=
    integrable_and_integral_ltrcOracleKernel_pi hX hCL hIndep hw_pos hh_meas hh_int
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) := ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
  change (∫ z : Fin n → Ω,
      orderedUStatistic (ltrcOracleKernel L X C (ltrcWeightFun L C P) h) z
        ∂(Measure.pi fun _ : Fin n ↦ P)) = _
  rw [integral_orderedUStatistic_pi hne P hker_int, hker_eq]

private lemma indepFun_fst_snd_ltrc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := by ext ⟨a, b⟩; simp
  have h2 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext ⟨a, b⟩; simp
  have h3 : (Prod.snd : α × β → β) ⁻¹' t = (Set.univ : Set α) ×ˢ t := by ext ⟨a, b⟩; simp
  rw [h1, h2, h3]
  simp [Measure.prod_prod, measure_univ]

/-- Non-vacuity witness for LTRC IPCW $U$-statistics on `ℝ × ℝ × ℝ`: independent
`X ~ Uniform(1, 2)`, `C ~ Uniform(1, 3)`, and `L ~ Uniform(0, 2)` exhibit both nontrivial left
truncation (`P(L < X) = 3/4 ∈ (0, 1)`) and nontrivial right censoring (`P(X < C) = 3/4 ∈ (0, 1)`),
strictly positive selection weight `1/2 ≤ ltrcWeightFun L C P x` on `[1, 2]`, and exact
unbiasedness `E[U_2^LTRC(x ↦ x₀ + x₁)] = 3`. -/
theorem exists_ltrc_nondegenerate_witness :
    Nontrivial (ℝ × ℝ × ℝ) ∧
      ∃ (P : Measure (ℝ × ℝ × ℝ)) (X C L : (ℝ × ℝ × ℝ) → ℝ),
        IsProbabilityMeasure P ∧
        Measurable X ∧ Measurable C ∧ Measurable L ∧
        IndepFun X (fun ω ↦ (C ω, L ω)) P ∧
        IndepFun L C P ∧
        0 < P.real {ω | L ω < X ω} ∧ P.real {ω | L ω < X ω} < 1 ∧
        0 < P.real {ω | X ω < C ω} ∧ P.real {ω | X ω < C ω} < 1 ∧
        (∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω)) ∧
        ∀ n : ℕ, 2 ≤ n →
          (∫ z : Fin n → (ℝ × ℝ × ℝ),
              ltrcOracleUStatistic L X C (ltrcWeightFun L C P)
                (fun y : Fin 2 → ℝ ↦ y 0 + y 1) z
              ∂(Measure.pi fun _ : Fin n ↦ P)) = 3 := by
  let μX₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 1 2
  let μC₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 1 3
  let μL₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  have : IsProbabilityMeasure μX₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure μC₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure μL₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let P : Measure (ℝ × ℝ × ℝ) := μX₀.prod (μC₀.prod μL₀)
  let X : (ℝ × ℝ × ℝ) → ℝ := Prod.fst
  let C : (ℝ × ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
  let L : (ℝ × ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
  have hX_meas : Measurable X := measurable_fst
  have hC_meas : Measurable C := measurable_fst.comp measurable_snd
  have hL_meas : Measurable L := measurable_snd.comp measurable_snd
  have hIndep_X_CL : IndepFun X (fun ω ↦ (C ω, L ω)) P :=
    indepFun_fst_snd_ltrc μX₀ (μC₀.prod μL₀)
  have hIndep_L_C : IndepFun L C P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have h1 : L ⁻¹' s ∩ C ⁻¹' t = Set.univ ×ˢ (t ×ˢ s) := by
      ext ⟨a, b, c⟩; simp [L, C, and_comm]
    have h2 : L ⁻¹' s = Set.univ ×ˢ (Set.univ ×ˢ s) := by ext ⟨a, b, c⟩; simp [L]
    have h3 : C ⁻¹' t = Set.univ ×ˢ (t ×ˢ Set.univ) := by ext ⟨a, b, c⟩; simp [C]
    rw [h1, h2, h3]
    dsimp only [P]
    simp [Measure.prod_prod, mul_comm]
  have hμL_Iio : ∀ x ∈ Set.Icc (1 : ℝ) 2, μL₀ (Set.Iio x) = ENNReal.ofReal (x / 2) :=
    fun x hx ↦ by
      rw [TauCeti.Probability.uniformMeasure_Iio (by norm_num) (by linarith [hx.2])]
      ring_nf
  have hμC_Ioi : ∀ x ∈ Set.Icc (1 : ℝ) 2, μC₀ (Set.Ioi x) = ENNReal.ofReal ((3 - x) / 2) :=
    fun x hx ↦ by
      have hsing : μC₀ ({x} : Set ℝ) = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply,
          measure_mono_null Set.inter_subset_left (by simp), mul_zero]
      have hunion : Set.Ici x = ({x} : Set ℝ) ∪ Set.Ioi x := by
        ext y; simp [le_iff_eq_or_lt]
      have hmeas_union : μC₀ (Set.Ici x) = μC₀ {x} + μC₀ (Set.Ioi x) := by
        rw [hunion]
        exact measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi
      rw [hsing, zero_add] at hmeas_union
      rw [← hmeas_union,
        TauCeti.Probability.uniformMeasure_Ici (by norm_num) (by linarith [hx.1])]
      ring_nf
  have hw_formula : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      ltrcWeightFun L C P x = (x / 2) * ((3 - x) / 2) := fun x hx ↦ by
    rw [ltrcWeightFun_eq_mul_of_indepFun hIndep_L_C x]
    have hL_pre : {ω : ℝ × ℝ × ℝ | L ω < x} =
        Set.univ ×ˢ (Set.univ ×ˢ Set.Iio x) := by
      ext ⟨a, b, c⟩; simp [L]
    have hC_pre : {ω : ℝ × ℝ × ℝ | x < C ω} =
        Set.univ ×ˢ (Set.Ioi x ×ˢ Set.univ) := by
      ext ⟨a, b, c⟩; simp [C]
    have hP_L : P.real {ω | L ω < x} = x / 2 := by
      rw [hL_pre, measureReal_def]
      dsimp only [P]
      simp only [Measure.prod_prod, measure_univ, one_mul, hμL_Iio x hx]
      exact ENNReal.toReal_ofReal (by linarith [hx.1])
    have hP_C : P.real {ω | x < C ω} = (3 - x) / 2 := by
      rw [hC_pre, measureReal_def]
      dsimp only [P]
      simp only [Measure.prod_prod, measure_univ, one_mul, mul_one, hμC_Ioi x hx]
      exact ENNReal.toReal_ofReal (by linarith [hx.2])
    rw [hP_L, hP_C]
  have hX_law : P.map X = μX₀ := by
    rw [show P.map X = (μX₀.prod (μC₀.prod μL₀)).map Prod.fst from rfl, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hμX₀_ae : ∀ᵐ x ∂μX₀, x ∈ Set.Icc (1 : ℝ) 2 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Set.Ioc_subset_Icc_self h
  have hX_ae : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (1 : ℝ) 2 :=
    (ae_map_iff hX_meas.aemeasurable measurableSet_Icc).mp (hX_law ▸ hμX₀_ae)
  have hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω) := by
    filter_upwards [hX_ae] with ω hω
    rw [hw_formula (X ω) hω]
    have h1 : 0 < X ω / 2 := by linarith [hω.1]
    have h2 : 0 < (3 - X ω) / 2 := by linarith [hω.2]
    positivity
  have hint_id : Integrable (fun x : ℝ ↦ x) μX₀ :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 2
      (hμX₀_ae.mono fun x hx ↦
        by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)
  have hP_LX : P.real {ω | L ω < X ω} = 3 / 4 := by
    let S₁ : Set (ℝ × ℝ × ℝ) := {ω | L ω < X ω}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt hL_meas hX_meas
    rw [measureReal_def, ← lintegral_indicator_one hS₁]
    have hprod1 : (∫⁻ ω : ℝ × ℝ × ℝ, S₁.indicator 1 ω ∂(μX₀.prod (μC₀.prod μL₀))) =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ × ℝ, S₁.indicator 1 (x, y) ∂(μC₀.prod μL₀) ∂μX₀ :=
      lintegral_prod _ (measurable_const.indicator hS₁).aemeasurable
    dsimp only [P]
    rw [hprod1]
    have hinner : ∀ x : ℝ,
        (∫⁻ y : ℝ × ℝ, S₁.indicator 1 (x, y) ∂(μC₀.prod μL₀)) = μL₀ (Set.Iio x) := fun x ↦ by
      have hpt : (fun y : ℝ × ℝ ↦ S₁.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (x, y)) =
          (Set.univ ×ˢ Set.Iio x).indicator 1 := by
        ext ⟨b, c⟩; by_cases hcx : c < x <;> simp [S₁, L, X, hcx]
      rw [hpt, lintegral_indicator_one (MeasurableSet.univ.prod measurableSet_Iio),
        Measure.prod_prod, measure_univ, one_mul]
    simp_rw [hinner]
    have hae : (fun x : ℝ ↦ μL₀ (Set.Iio x)) =ᵐ[μX₀] fun x ↦ ENNReal.ofReal (x / 2) := by
      filter_upwards [hμX₀_ae] with x hx
      exact hμL_Iio x hx
    have hnonneg₁ : (0 : ℝ → ℝ) ≤ᵐ[μX₀] fun x ↦ x / 2 :=
      hμX₀_ae.mono fun x hx ↦ show (0 : ℝ) ≤ x / 2 by linarith [hx.1]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
        (hint_id.div_const 2) hnonneg₁,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg₁),
      integral_div, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  have hP_XC : P.real {ω | X ω < C ω} = 3 / 4 := by
    let S₂ : Set (ℝ × ℝ × ℝ) := {ω | X ω < C ω}
    have hS₂ : MeasurableSet S₂ := measurableSet_lt hX_meas hC_meas
    rw [measureReal_def, ← lintegral_indicator_one hS₂]
    have hprod2 : (∫⁻ ω : ℝ × ℝ × ℝ, S₂.indicator 1 ω ∂(μX₀.prod (μC₀.prod μL₀))) =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ × ℝ, S₂.indicator 1 (x, y) ∂(μC₀.prod μL₀) ∂μX₀ :=
      lintegral_prod _ (measurable_const.indicator hS₂).aemeasurable
    dsimp only [P]
    rw [hprod2]
    have hinner : ∀ x : ℝ,
        (∫⁻ y : ℝ × ℝ, S₂.indicator 1 (x, y) ∂(μC₀.prod μL₀)) = μC₀ (Set.Ioi x) := fun x ↦ by
      have hpt : (fun y : ℝ × ℝ ↦ S₂.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (x, y)) =
          (Set.Ioi x ×ˢ Set.univ).indicator 1 := by
        ext ⟨b, c⟩; by_cases hxb : x < b <;> simp [S₂, C, X, hxb]
      rw [hpt, lintegral_indicator_one (measurableSet_Ioi.prod MeasurableSet.univ),
        Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hinner]
    have hae : (fun x : ℝ ↦ μC₀ (Set.Ioi x)) =ᵐ[μX₀] fun x ↦ ENNReal.ofReal ((3 - x) / 2) := by
      filter_upwards [hμX₀_ae] with x hx
      exact hμC_Ioi x hx
    have hint_g : Integrable (fun x : ℝ ↦ (3 - x) / 2) μX₀ :=
      ((integrable_const (3 : ℝ)).sub hint_id).div_const 2
    have hnonneg₂ : (0 : ℝ → ℝ) ≤ᵐ[μX₀] fun x ↦ (3 - x) / 2 :=
      hμX₀_ae.mono fun x hx ↦ show (0 : ℝ) ≤ (3 - x) / 2 by linarith [hx.2]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_g hnonneg₂,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg₂),
      integral_div, integral_sub (integrable_const (3 : ℝ)) hint_id,
      integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  refine ⟨⟨(0, 0, 0), (1, 0, 0), by simp⟩, P, X, C, L, inferInstance,
    hX_meas, hC_meas, hL_meas, hIndep_X_CL, hIndep_L_C, ?_, ?_, ?_, ?_, hw_pos, fun n hn ↦ ?_⟩
  · rw [hP_LX]; norm_num
  · rw [hP_LX]; norm_num
  · rw [hP_XC]; norm_num
  · rw [hP_XC]; norm_num
  · let h : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
    have hh_meas : Measurable h := (measurable_pi_apply 0).add (measurable_pi_apply 1)
    have hint0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0) (Measure.pi fun _ : Fin 2 ↦ μX₀) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μX₀) 0).integrable_comp_of_integrable hint_id
    have hint1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1) (Measure.pi fun _ : Fin 2 ↦ μX₀) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μX₀) 1).integrable_comp_of_integrable hint_id
    have hh_int : Integrable h (Measure.pi fun _ : Fin 2 ↦ P.map X) := by
      rw [hX_law]
      exact hint0.add hint1
    rw [integral_ltrcOracleUStatistic_pi hX_meas (hC_meas.prodMk hL_meas) hIndep_X_CL
      hw_pos hn hh_meas hh_int, hX_law]
    change (∫ y : Fin 2 → ℝ, y 0 + y 1 ∂(Measure.pi fun _ : Fin 2 ↦ μX₀)) = 3
    rw [integral_add hint0 hint1,
      integral_comp_eval (μ := fun _ : Fin 2 ↦ μX₀) (i := 0) hint_id.aestronglyMeasurable,
      integral_comp_eval (μ := fun _ : Fin 2 ↦ μX₀) (i := 1) hint_id.aestronglyMeasurable,
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num

end PopulationIPCW

end ProbabilityTheory
