module

public import PaperLib.Probability.Decision.BanditsWithKnapsacks.LinearRelaxation
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Online Dynamics, Stopping Time, and Offline Optimum for Bandits with Knapsacks

This module develops the online execution dynamics, augmented null-resource encoding, causal
demand prediction oracle interface, resource-depletion stopping time, stochastic outcome process,
admissible policy class, and offline optimum benchmark `OPT` for finite-horizon bandits with
knapsacks (BwK) under exogenous time-varying demand volumes `q : Fin T → ℝ`, building on
`PaperLib.Probability.Decision.BanditsWithKnapsacks.LinearRelaxation`:

1. **Probability simplex**: `probSimplex A` on `A → ℝ`, membership characterization, vertex
   membership `Pi.single_mem_probSimplex`, and equivalence `bwkLPFeasible_iff_probSimplex`.
2. **Augmented null resource**: `bwkAugConsumption` and `bwkAugBudgetIndicator` on `Option R`,
   where `some i` encodes resource `i : R` and `none` encodes the zero-consumption null resource.
3. **BwK demand instances and prediction oracles**: `IsBwKDemandInstance` on explicit canonical
   parameters `(a₀, qMin, qMax, q, B, r, c)`, together with `BwKPredictionOracle T`, causal
   evaluation `BwKPredictionOracle.eval`, and boundedness `BwKPredictionOracle.IsBounded`.
4. **Online execution and depletion stopping time**: `bwkBudgetSatisfied`, `bwkActiveRounds`,
   `bwkStoppingTime`, and `bwkCumReward`, together with budget-feasibility bounds and
   near-exhaustion inequalities upon early depletion.
5. **Stochastic outcome process, admissible policies, and `OPT ≤ OPT_LP`**: `BwKOutcomeProcess`,
   `BwKAdmissiblePolicy`, `bwkNullPolicy`, `bwkPolicyExpectedReward`, `bwkPolicyMarginals`,
   `bwkOfflineOpt`, and the upper bound `bwkOfflineOpt_le_bwkOptLP`.
6. **Non-vacuity witness**: `exists_nontrivial_bwkOfflineOpt_witness` on a concrete three-action,
   single-resource, two-period deterministic instance.

## Main declarations

- `ProbabilityTheory.probSimplex`, `ProbabilityTheory.Pi.single_mem_probSimplex`,
  `ProbabilityTheory.bwkLPFeasible_iff_probSimplex`: probability simplex and LP feasibility.
- `ProbabilityTheory.bwkAugConsumption`, `ProbabilityTheory.bwkAugBudgetIndicator`: augmented
  null-resource encoding over `Option R`.
- `ProbabilityTheory.IsBwKDemandInstance`, `ProbabilityTheory.BwKPredictionOracle`,
  `ProbabilityTheory.BwKPredictionOracle.eval`,
  `ProbabilityTheory.BwKPredictionOracle.IsBounded`,
  `ProbabilityTheory.BwKPredictionOracle.eval_eq_of_eq_lt`: demand-instance predicate and causal
  prediction oracle interface.
- `ProbabilityTheory.bwkBudgetSatisfied`, `ProbabilityTheory.bwkActiveRounds`,
  `ProbabilityTheory.bwkStoppingTime`, `ProbabilityTheory.bwkCumReward`,
  `ProbabilityTheory.sum_consumption_le_budget`,
  `ProbabilityTheory.exists_budget_exceeded_of_lt`,
  `ProbabilityTheory.exists_budget_near_exhaustion_of_lt`: depletion stopping time and cumulative
  reward.
- `ProbabilityTheory.BwKOutcomeProcess`, `ProbabilityTheory.BwKAdmissiblePolicy`,
  `ProbabilityTheory.bwkNullPolicy`, `ProbabilityTheory.bwkPolicyExpectedReward`,
  `ProbabilityTheory.bwkPolicyMarginals`, `ProbabilityTheory.bwkOfflineOpt`,
  `ProbabilityTheory.bwkPolicyMarginals_bwkTimeLPFeasible`,
  `ProbabilityTheory.bwkPolicyExpectedReward_eq_bwkTimeLPObj`,
  `ProbabilityTheory.bwkPolicyExpectedReward_le_bwkOptLP`,
  `ProbabilityTheory.bwkOfflineOpt_le_bwkOptLP`, `ProbabilityTheory.bwkOfflineOpt_nonneg`:
  stochastic outcome process, admissible policies, and the LP upper bound on `OPT`.
- `ProbabilityTheory.exists_nontrivial_bwkOfflineOpt_witness`: non-vacuity witness.
-/

public section

open scoped BigOperators
open MeasureTheory

namespace ProbabilityTheory

/-! ### Probability Simplex -/

section ProbabilitySimplex

/-- The probability simplex `{u : A → ℝ | (∀ a, 0 ≤ u a) ∧ ∑ a, u a = 1}` over a finite action
set `A`. -/
def probSimplex (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {u | (∀ a, 0 ≤ u a) ∧ ∑ a : A, u a = 1}

/-- Definitional unfolding of `ProbabilityTheory.probSimplex`. -/
lemma probSimplex_def (A : Type*) [Fintype A] :
    probSimplex A = {u | (∀ a, 0 ≤ u a) ∧ ∑ a : A, u a = 1} := by rfl

@[simp]
lemma mem_probSimplex_iff {A : Type*} [Fintype A] {u : A → ℝ} :
    u ∈ probSimplex A ↔ (∀ a, 0 ≤ u a) ∧ ∑ a : A, u a = 1 :=
  Iff.rfl

/-- Every standard basis vector `Pi.single a₀ 1` lies in the probability simplex over `A`. -/
lemma Pi.single_mem_probSimplex {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A) :
    Pi.single a₀ (1 : ℝ) ∈ probSimplex A := by
  refine ⟨fun a ↦ ?_, by simp⟩
  by_cases h : a = a₀
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Static LP feasibility is equivalent to membership in the probability simplex together with
the expected resource budget constraints. -/
lemma bwkLPFeasible_iff_probSimplex {A R : Type*} [Fintype A] {c : A → R → ℝ} {Q : ℝ}
    {B : R → ℝ} {u : A → ℝ} :
    bwkLPFeasible c Q B u ↔
      u ∈ probSimplex A ∧ ∀ i : R, Q * (∑ a : A, c a i * u a) ≤ B i := by
  simp [bwkLPFeasible_iff, mem_probSimplex_iff, and_assoc]

end ProbabilitySimplex

/-! ### Augmented Null Resource -/

section AugmentedResource

/-- Augmented resource consumption matrix over `Option R`, extending `c : A → R → ℝ` by assigning
zero consumption to the null resource `none`. -/
def bwkAugConsumption {A R : Type*} (c : A → R → ℝ) (a : A) : Option R → ℝ
  | some i => c a i
  | none => 0

/-- Definitional unfolding of `ProbabilityTheory.bwkAugConsumption`. -/
lemma bwkAugConsumption_def {A R : Type*} (c : A → R → ℝ) (a : A) :
    bwkAugConsumption c a = fun o ↦ match o with | some i => c a i | none => 0 := by
  funext o; cases o <;> rfl

@[simp]
lemma bwkAugConsumption_some {A R : Type*} (c : A → R → ℝ) (a : A) (i : R) :
    bwkAugConsumption c a (some i) = c a i := by rfl

@[simp]
lemma bwkAugConsumption_none {A R : Type*} (c : A → R → ℝ) (a : A) :
    bwkAugConsumption c a none = 0 := by rfl

/-- Indicator vector on `Option R` taking value `1` on actual resources `some i` and `0` on the
null resource `none`. -/
def bwkAugBudgetIndicator {R : Type*} : Option R → ℝ
  | some _ => 1
  | none => 0

/-- Definitional unfolding of `ProbabilityTheory.bwkAugBudgetIndicator`. -/
lemma bwkAugBudgetIndicator_def {R : Type*} :
    (bwkAugBudgetIndicator : Option R → ℝ) = fun o ↦ match o with | some _ => 1 | none => 0 := by
  funext o; cases o <;> rfl

@[simp]
lemma bwkAugBudgetIndicator_some {R : Type*} (i : R) :
    bwkAugBudgetIndicator (some i) = 1 := by rfl

@[simp]
lemma bwkAugBudgetIndicator_none {R : Type*} :
    bwkAugBudgetIndicator (none : Option R) = 0 := by rfl

end AugmentedResource

/-! ### Demand Instances and Prediction Oracles -/

section DemandInstance

/-- Well-posedness predicate for a finite-horizon bandits-with-knapsacks instance under exogenous
time-varying demand volumes `q : Fin T → ℝ`, resource budgets `B : R → ℝ`, expected rewards
`r : A → ℝ`, expected consumptions `c : A → R → ℝ`, and null action `a₀ : A`. -/
structure IsBwKDemandInstance {A R : Type*} {T : ℕ} (a₀ : A) (qMin qMax : ℝ)
    (q : Fin T → ℝ) (B : R → ℝ) (r : A → ℝ) (c : A → R → ℝ) : Prop where
  /-- Strict positivity of the demand lower bound. -/
  hqMin_pos : 0 < qMin
  /-- Per-period demands lie in `[qMin, qMax]`. -/
  hq_mem : ∀ t : Fin T, q t ∈ Set.Icc qMin qMax
  /-- Resource budgets are nonnegative. -/
  hB_nonneg : ∀ i : R, 0 ≤ B i
  /-- Expected rewards lie in `[0, 1]`. -/
  hr_mem : ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1
  /-- Expected consumptions lie in `[0, 1]`. -/
  hc_mem : ∀ a : A, ∀ i : R, c a i ∈ Set.Icc (0 : ℝ) 1
  /-- The null action yields zero expected reward. -/
  hr_null : r a₀ = 0
  /-- The null action consumes zero of every resource in expectation. -/
  hc_null : ∀ i : R, c a₀ i = 0

namespace IsBwKDemandInstance

variable {A R : Type*} {T : ℕ} {a₀ : A} {qMin qMax : ℝ}
variable {q : Fin T → ℝ} {B : R → ℝ} {r : A → ℝ} {c : A → R → ℝ}

lemma q_pos (h : IsBwKDemandInstance a₀ qMin qMax q B r c) (t : Fin T) : 0 < q t :=
  lt_of_lt_of_le h.hqMin_pos (h.hq_mem t).1

lemma q_nonneg (h : IsBwKDemandInstance a₀ qMin qMax q B r c) (t : Fin T) : 0 ≤ q t :=
  (h.q_pos t).le

lemma totalDemand_pos [NeZero T] (h : IsBwKDemandInstance a₀ qMin qMax q B r c) :
    0 < totalDemand q :=
  ProbabilityTheory.totalDemand_pos h.q_pos

lemma totalDemand_mem_Icc (h : IsBwKDemandInstance a₀ qMin qMax q B r c) :
    totalDemand q ∈ Set.Icc (qMin * (T : ℝ)) (qMax * (T : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm]; exact mul_le_totalDemand fun t ↦ (h.hq_mem t).1
  · rw [mul_comm]; exact totalDemand_le_mul fun t ↦ (h.hq_mem t).2

lemma null_bwkLPFeasible [Fintype A] [DecidableEq A]
    (h : IsBwKDemandInstance a₀ qMin qMax q B r c) (Q : ℝ) :
    bwkLPFeasible c Q B (Pi.single a₀ 1) :=
  bwkLPFeasible_single_null h.hc_null h.hB_nonneg

lemma exists_bwkLPFeasible [Fintype A]
    (h : IsBwKDemandInstance a₀ qMin qMax q B r c) (Q : ℝ) :
    ∃ u : A → ℝ, bwkLPFeasible c Q B u := by
  classical
  exact ⟨Pi.single a₀ 1, h.null_bwkLPFeasible Q⟩

end IsBwKDemandInstance

/-- Causal prediction oracle for total demand: at period `t`, the oracle takes the prefix of
strictly past realized demands `Fin t.1 → ℝ` and outputs a prediction in `ℝ`. -/
abbrev BwKPredictionOracle (T : ℕ) : Type :=
  (t : Fin T) → (Fin t.1 → ℝ) → ℝ

namespace BwKPredictionOracle

/-- Evaluate a causal demand prediction oracle on a full demand trajectory `q` at period `t`,
passing only the strictly past prefix `(q 0, ..., q (t - 1))`. -/
def eval {T : ℕ} (ℱ : BwKPredictionOracle T) (q : Fin T → ℝ) (t : Fin T) : ℝ :=
  ℱ t (fun s ↦ q ⟨s.1, lt_trans s.2 t.2⟩)

/-- Definitional unfolding of `ProbabilityTheory.BwKPredictionOracle.eval`. -/
lemma eval_def {T : ℕ} (ℱ : BwKPredictionOracle T) (q : Fin T → ℝ) (t : Fin T) :
    ℱ.eval q t = ℱ t (fun s ↦ q ⟨s.1, lt_trans s.2 t.2⟩) := by rfl

/-- Boundedness of a demand prediction oracle: for every demand trajectory valued in
`[qMin, qMax]`, every period's total-demand prediction lies in `[qMin * T, qMax * T]`. -/
def IsBounded {T : ℕ} (ℱ : BwKPredictionOracle T) (qMin qMax : ℝ) : Prop :=
  ∀ q : Fin T → ℝ, (∀ t, q t ∈ Set.Icc qMin qMax) →
    ∀ t : Fin T, ℱ.eval q t ∈ Set.Icc (qMin * (T : ℝ)) (qMax * (T : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.BwKPredictionOracle.IsBounded`. -/
lemma IsBounded_def {T : ℕ} (ℱ : BwKPredictionOracle T) (qMin qMax : ℝ) :
    ℱ.IsBounded qMin qMax =
      (∀ q : Fin T → ℝ, (∀ t, q t ∈ Set.Icc qMin qMax) →
        ∀ t : Fin T, ℱ.eval q t ∈ Set.Icc (qMin * (T : ℝ)) (qMax * (T : ℝ))) := by rfl

lemma isBounded_iff {T : ℕ} {ℱ : BwKPredictionOracle T} {qMin qMax : ℝ} :
    ℱ.IsBounded qMin qMax ↔
      ∀ q : Fin T → ℝ, (∀ t, q t ∈ Set.Icc qMin qMax) →
        ∀ t : Fin T, ℱ.eval q t ∈ Set.Icc (qMin * (T : ℝ)) (qMax * (T : ℝ)) :=
  Iff.rfl

/-- Causality of `BwKPredictionOracle.eval`: predictions at period `t` depend only on strictly
earlier demands `s < t`. -/
theorem eval_eq_of_eq_lt {T : ℕ} (ℱ : BwKPredictionOracle T) {q₁ q₂ : Fin T → ℝ} {t : Fin T}
    (h : ∀ s : Fin T, (s : ℕ) < (t : ℕ) → q₁ s = q₂ s) :
    ℱ.eval q₁ t = ℱ.eval q₂ t := by
  rw [eval_def, eval_def]
  exact congrArg (ℱ t) (funext fun s ↦ h ⟨s.1, lt_trans s.2 t.2⟩ s.2)

end BwKPredictionOracle

end DemandInstance

/-! ### Online Execution, Depletion Stopping Time, and Cumulative Reward -/

section OnlineExecution

/-- Predicate stating that all resource budgets remain satisfied through every round `m < k`. -/
def bwkBudgetSatisfied {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ) (cons : Fin T → R → ℝ)
    (k : ℕ) : Prop :=
  ∀ (m : ℕ), m < k →
    ∀ i : R, (∑ s : Fin T, if (s : ℕ) ≤ m then q s * cons s i else 0) ≤ B i

/-- Definitional unfolding of `ProbabilityTheory.bwkBudgetSatisfied`. -/
lemma bwkBudgetSatisfied_def {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) (k : ℕ) :
    bwkBudgetSatisfied q B cons k =
      (∀ (m : ℕ), m < k →
        ∀ i : R, (∑ s : Fin T, if (s : ℕ) ≤ m then q s * cons s i else 0) ≤ B i) := by rfl

lemma bwkBudgetSatisfied_iff {R : Type*} {T : ℕ} {q : Fin T → ℝ} {B : R → ℝ}
    {cons : Fin T → R → ℝ} {k : ℕ} :
    bwkBudgetSatisfied q B cons k ↔
      ∀ (m : ℕ), m < k →
        ∀ i : R, (∑ s : Fin T, if (s : ℕ) ≤ m then q s * cons s i else 0) ≤ B i :=
  Iff.rfl

/-- Number of completed budget-feasible active rounds before the first resource depletion or
horizon end `T`. -/
noncomputable def bwkActiveRounds {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) : ℕ :=
  sSup {k : ℕ | k ≤ T ∧ bwkBudgetSatisfied q B cons k}

/-- Definitional unfolding of `ProbabilityTheory.bwkActiveRounds`. -/
lemma bwkActiveRounds_def {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) :
    bwkActiveRounds q B cons = sSup {k : ℕ | k ≤ T ∧ bwkBudgetSatisfied q B cons k} := by rfl

/-- One-indexed depletion stopping time `τ = bwkActiveRounds q B cons + 1 ∈ {1, ..., T + 1}`. -/
noncomputable def bwkStoppingTime {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) : ℕ :=
  bwkActiveRounds q B cons + 1

/-- Definitional unfolding of `ProbabilityTheory.bwkStoppingTime`. -/
lemma bwkStoppingTime_def {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) :
    bwkStoppingTime q B cons = bwkActiveRounds q B cons + 1 := by rfl

private lemma bwkActiveRounds_mem_set {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) :
    bwkActiveRounds q B cons ≤ T ∧ bwkBudgetSatisfied q B cons (bwkActiveRounds q B cons) := by
  rw [bwkActiveRounds_def]
  have hne : {k : ℕ | k ≤ T ∧ bwkBudgetSatisfied q B cons k}.Nonempty :=
    ⟨0, Nat.zero_le T, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  have hbdd : BddAbove {k : ℕ | k ≤ T ∧ bwkBudgetSatisfied q B cons k} :=
    ⟨T, fun _ hk ↦ hk.1⟩
  exact Nat.sSup_mem hne hbdd

lemma bwkActiveRounds_le {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) : bwkActiveRounds q B cons ≤ T :=
  (bwkActiveRounds_mem_set q B cons).1

@[simp]
lemma bwkStoppingTime_sub_one {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) : bwkStoppingTime q B cons - 1 = bwkActiveRounds q B cons := by
  rw [bwkStoppingTime_def]; omega

lemma bwkBudgetSatisfied_bwkActiveRounds {R : Type*} {T : ℕ} (q : Fin T → ℝ) (B : R → ℝ)
    (cons : Fin T → R → ℝ) : bwkBudgetSatisfied q B cons (bwkActiveRounds q B cons) :=
  (bwkActiveRounds_mem_set q B cons).2

/-- Cumulative resource consumption strictly before depletion never exceeds the budget `B i`. -/
theorem sum_consumption_le_budget {R : Type*} {T : ℕ} {q : Fin T → ℝ} {B : R → ℝ}
    {cons : Fin T → R → ℝ} {i : R} (hB : 0 ≤ B i) :
    (∑ t : Fin T, if (t : ℕ) < bwkActiveRounds q B cons then q t * cons t i else 0) ≤ B i := by
  cases hk : bwkActiveRounds q B cons with
  | zero => simpa using hB
  | succ m =>
    have hsat := bwkBudgetSatisfied_bwkActiveRounds q B cons m (by omega) i
    refine le_trans (le_of_eq ?_) hsat
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp

/-- If depletion occurs strictly before horizon `T`, some resource exceeds its budget upon
including round `bwkActiveRounds q B cons`. -/
theorem exists_budget_exceeded_of_lt {R : Type*} {T : ℕ} {q : Fin T → ℝ} {B : R → ℝ}
    {cons : Fin T → R → ℝ} (hlt : bwkActiveRounds q B cons < T) :
    ∃ i : R,
      B i < ∑ t : Fin T, if (t : ℕ) ≤ bwkActiveRounds q B cons then q t * cons t i else 0 := by
  have hnot : ¬ bwkBudgetSatisfied q B cons (bwkActiveRounds q B cons + 1) := by
    intro hsat
    have hbdd : BddAbove {k : ℕ | k ≤ T ∧ bwkBudgetSatisfied q B cons k} :=
      ⟨T, fun _ hk ↦ hk.1⟩
    have hle : bwkActiveRounds q B cons + 1 ≤ bwkActiveRounds q B cons := by
      rw [bwkActiveRounds_def]
      exact le_csSup hbdd ⟨Nat.succ_le_of_lt hlt, hsat⟩
    omega
  rw [bwkBudgetSatisfied_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨m, hm, i, hi⟩
  have hmeq : m = bwkActiveRounds q B cons := by
    by_contra hne
    have hm_lt : m < bwkActiveRounds q B cons := by omega
    exact not_lt_of_ge (bwkBudgetSatisfied_bwkActiveRounds q B cons m hm_lt i) hi
  subst hmeq
  exact ⟨i, hi⟩

/-- Characterization of `bwkActiveRounds`: `k ≤ bwkActiveRounds q B cons` holds if and only if
`k ≤ T` and all budgets remain satisfied through round `k`. -/
lemma le_bwkActiveRounds_iff {R : Type*} {T : ℕ} {q : Fin T → ℝ} {B : R → ℝ}
    {cons : Fin T → R → ℝ} {k : ℕ} :
    k ≤ bwkActiveRounds q B cons ↔ k ≤ T ∧ bwkBudgetSatisfied q B cons k := by
  constructor
  · intro hk
    refine ⟨le_trans hk (bwkActiveRounds_le q B cons), fun m hm i ↦ ?_⟩
    exact bwkBudgetSatisfied_bwkActiveRounds q B cons m (lt_of_lt_of_le hm hk) i
  · rintro ⟨hkT, hsat⟩
    by_contra hnot
    have hlt : bwkActiveRounds q B cons < k := Nat.lt_of_not_ge hnot
    obtain ⟨i, hi⟩ := exists_budget_exceeded_of_lt (lt_of_lt_of_le hlt hkT)
    exact not_lt_of_ge (hsat (bwkActiveRounds q B cons) hlt i) hi

private lemma sum_le_eq_sum_lt_add {T : ℕ} (f : Fin T → ℝ) {k : ℕ} (hk : k < T) :
    (∑ t : Fin T, if (t : ℕ) ≤ k then f t else 0) =
      (∑ t : Fin T, if (t : ℕ) < k then f t else 0) + f ⟨k, hk⟩ := by
  have hterm :
      (∑ t : Fin T, if (t : ℕ) ≤ k then f t else 0) =
        ∑ t : Fin T, ((if (t : ℕ) < k then f t else 0) + if t = ⟨k, hk⟩ then f t else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hlt : (t : ℕ) < k
    · have hne : t ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hlt
      simp [hlt, le_of_lt hlt, hne]
    · by_cases heq : t = ⟨k, hk⟩
      · subst heq; simp
      · have hnot : ¬ (t : ℕ) ≤ k := fun hle ↦ heq (Fin.ext (show (t : ℕ) = k by omega))
        simp [hlt, heq, hnot]
  rw [hterm, Finset.sum_add_distrib]
  simp

/-- Upon early depletion (`bwkActiveRounds q B cons < T`), some resource is nearly exhausted before
the depleting round: its prior cumulative consumption exceeds its budget minus the depleting
round's consumption. -/
theorem exists_budget_near_exhaustion_of_lt {R : Type*} {T : ℕ} {q : Fin T → ℝ} {B : R → ℝ}
    {cons : Fin T → R → ℝ} (hlt : bwkActiveRounds q B cons < T) :
    ∃ i : R,
      B i - q ⟨bwkActiveRounds q B cons, hlt⟩ * cons ⟨bwkActiveRounds q B cons, hlt⟩ i <
        ∑ t : Fin T, if (t : ℕ) < bwkActiveRounds q B cons then q t * cons t i else 0 := by
  obtain ⟨i, hi⟩ := exists_budget_exceeded_of_lt hlt
  refine ⟨i, ?_⟩
  rw [sum_le_eq_sum_lt_add (fun t ↦ q t * cons t i) hlt] at hi
  linarith

/-- Cumulative demand-weighted reward accrued over the first `k` active rounds. -/
def bwkCumReward {T : ℕ} (q rew : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ t : Fin T, if (t : ℕ) < k then q t * rew t else 0

/-- Definitional unfolding of `ProbabilityTheory.bwkCumReward`. -/
lemma bwkCumReward_def {T : ℕ} (q rew : Fin T → ℝ) (k : ℕ) :
    bwkCumReward q rew k = ∑ t : Fin T, if (t : ℕ) < k then q t * rew t else 0 := by rfl

@[simp]
lemma bwkCumReward_zero {T : ℕ} (q rew : Fin T → ℝ) : bwkCumReward q rew 0 = 0 := by
  simp [bwkCumReward_def]

lemma bwkCumReward_nonneg {T : ℕ} {q rew : Fin T → ℝ} (hq : ∀ t, 0 ≤ q t)
    (hrew : ∀ t, 0 ≤ rew t) (k : ℕ) : 0 ≤ bwkCumReward q rew k := by
  rw [bwkCumReward_def]
  exact Finset.sum_nonneg fun t _ ↦ by
    split_ifs
    · exact mul_nonneg (hq t) (hrew t)
    · exact le_rfl

end OnlineExecution

/-! ### Stochastic Outcome Process, Admissible Policies, and `OPT ≤ OPT_LP` -/

section StochasticOptimum

/-- Stochastic outcome process for a finite-horizon BwK instance `(a₀, r, c)` on a probability
space `(Ω, μ)`: realized per-unit rewards and consumptions are measurable, valued in `[0, 1]`,
zero on the null action `a₀`, and unbiased for `r` and `c`. -/
structure BwKOutcomeProcess {A R : Type*} {T : ℕ} (a₀ : A) (r : A → ℝ) (c : A → R → ℝ)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Realized per-unit reward for each period and action. -/
  rewardOut : Fin T → A → Ω → ℝ
  /-- Realized per-unit consumption for each period, action, and resource. -/
  consOut : Fin T → A → R → Ω → ℝ
  /-- `μ` is a probability measure. -/
  hprob : IsProbabilityMeasure μ
  /-- Realized rewards are measurable. -/
  hR_meas : ∀ t a, Measurable (rewardOut t a)
  /-- Realized consumptions are measurable. -/
  hC_meas : ∀ t a i, Measurable (consOut t a i)
  /-- Realized rewards lie in `[0, 1]`. -/
  hR_mem : ∀ t a ω, rewardOut t a ω ∈ Set.Icc (0 : ℝ) 1
  /-- Realized consumptions lie in `[0, 1]`. -/
  hC_mem : ∀ t a i ω, consOut t a i ω ∈ Set.Icc (0 : ℝ) 1
  /-- Realized reward of the null action is identically zero. -/
  hR_null : ∀ t ω, rewardOut t a₀ ω = 0
  /-- Realized consumption of the null action is identically zero. -/
  hC_null : ∀ t i ω, consOut t a₀ i ω = 0
  /-- Expected reward matches `r`. -/
  hR_mean : ∀ t a, ∫ ω, rewardOut t a ω ∂μ = r a
  /-- Expected consumption matches `c`. -/
  hC_mean : ∀ t a i, ∫ ω, consOut t a i ω ∂μ = c a i

/-- Admissible online policy for a stochastic BwK outcome process `P` under demands `q` and
budgets `B`, satisfying measurability, pathwise budget feasibility up to `activeRounds`, and
non-anticipative factorization on active action-selection events. -/
structure BwKAdmissiblePolicy {A R Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {a₀ : A} {r : A → ℝ} {c : A → R → ℝ} {μ : Measure Ω}
    (q : Fin T → ℝ) (B : R → ℝ) (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ) where
  /-- Action selected at each period. -/
  action : Fin T → Ω → A
  /-- Number of active rounds completed before stopping. -/
  activeRounds : Ω → ℕ
  /-- Active rounds never exceed the horizon `T`. -/
  hact_le : ∀ ω, activeRounds ω ≤ T
  /-- Measurability of `activeRounds`. -/
  hact_meas : Measurable activeRounds
  /-- Measurability of active action-selection events. -/
  haction_meas : ∀ (t : Fin T) (a : A),
    MeasurableSet {ω | (t : ℕ) < activeRounds ω ∧ action t ω = a}
  /-- Sample-path budget feasibility over active rounds. -/
  hbudget : ∀ i : R, ∀ ω,
    (∑ t : Fin T, if (t : ℕ) < activeRounds ω then
      q t * P.consOut t (action t ω) i ω else 0) ≤ B i
  /-- Non-anticipative factorization of realized rewards on active action events. -/
  hR_factor : ∀ (t : Fin T) (a : A),
    ∫ ω, ({ω | (t : ℕ) < activeRounds ω ∧ action t ω = a}).indicator (P.rewardOut t a) ω ∂μ =
      μ.real {ω | (t : ℕ) < activeRounds ω ∧ action t ω = a} * r a
  /-- Non-anticipative factorization of realized consumptions on active action events. -/
  hC_factor : ∀ (t : Fin T) (a : A) (i : R),
    ∫ ω, ({ω | (t : ℕ) < activeRounds ω ∧ action t ω = a}).indicator (P.consOut t a i) ω ∂μ =
      μ.real {ω | (t : ℕ) < activeRounds ω ∧ action t ω = a} * c a i

variable {A R Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
variable {a₀ : A} {qMin qMax : ℝ} {q : Fin T → ℝ} {B : R → ℝ} {r : A → ℝ} {c : A → R → ℝ}
variable {μ : Measure Ω}

/-- The admissible policy that plays the null action `a₀` on every period. -/
def bwkNullPolicy (q : Fin T → ℝ) {B : R → ℝ}
    (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ)
    (hB : ∀ i, 0 ≤ B i) (hr₀ : r a₀ = 0) (hc₀ : ∀ i, c a₀ i = 0) :
    BwKAdmissiblePolicy q B P where
  action := fun _ _ ↦ a₀
  activeRounds := fun _ ↦ T
  hact_le := fun _ ↦ le_rfl
  hact_meas := measurable_const
  haction_meas := fun t a ↦ by by_cases h : a₀ = a <;> simp [t.isLt, h]
  hbudget := fun i ω ↦ by simp [P.hC_null, hB i]
  hR_factor := fun t a ↦ by
    by_cases h : a₀ = a
    · subst h; simp [Set.indicator, P.hR_null, hr₀]
    · simp [Set.indicator, h]
  hC_factor := fun t a i ↦ by
    by_cases h : a₀ = a
    · subst h; simp [Set.indicator, P.hC_null, hc₀]
    · simp [Set.indicator, h]

@[simp]
lemma bwkNullPolicy_action (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ)
    (hB : ∀ i, 0 ≤ B i) (hr₀ : r a₀ = 0) (hc₀ : ∀ i, c a₀ i = 0) (t : Fin T) (ω : Ω) :
    (bwkNullPolicy q P hB hr₀ hc₀).action t ω = a₀ := by rfl

@[simp]
lemma bwkNullPolicy_activeRounds (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ)
    (hB : ∀ i, 0 ≤ B i) (hr₀ : r a₀ = 0) (hc₀ : ∀ i, c a₀ i = 0) (ω : Ω) :
    (bwkNullPolicy q P hB hr₀ hc₀).activeRounds ω = T := by rfl

/-- Expected cumulative demand-weighted reward of an admissible policy `π`. -/
noncomputable def bwkPolicyExpectedReward {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) : ℝ :=
  ∫ ω, bwkCumReward q (fun t ↦ P.rewardOut t (π.action t ω) ω) (π.activeRounds ω) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.bwkPolicyExpectedReward`. -/
lemma bwkPolicyExpectedReward_def {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) :
    bwkPolicyExpectedReward π =
      ∫ ω, bwkCumReward q (fun t ↦ P.rewardOut t (π.action t ω) ω) (π.activeRounds ω) ∂μ := by rfl

@[simp]
lemma bwkPolicyExpectedReward_bwkNullPolicy (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ)
    (hB : ∀ i, 0 ≤ B i) (hr₀ : r a₀ = 0) (hc₀ : ∀ i, c a₀ i = 0) :
    bwkPolicyExpectedReward (bwkNullPolicy q P hB hr₀ hc₀) = 0 := by
  simp [bwkPolicyExpectedReward_def, bwkCumReward_def, P.hR_null]

/-- Time-indexed marginal action distribution induced by an admissible policy `π`, assigning
post-stopping probability mass to the null action `a₀`. -/
noncomputable def bwkPolicyMarginals [DecidableEq A] {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (t : Fin T) (a : A) : ℝ :=
  if a = a₀ then
    μ.real {ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a} +
      μ.real {ω | π.activeRounds ω ≤ (t : ℕ)}
  else
    μ.real {ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}

/-- Definitional unfolding of `ProbabilityTheory.bwkPolicyMarginals`. -/
lemma bwkPolicyMarginals_def [DecidableEq A] {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (t : Fin T) (a : A) :
    bwkPolicyMarginals π t a =
      if a = a₀ then
        μ.real {ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a} +
          μ.real {ω | π.activeRounds ω ≤ (t : ℕ)}
      else
        μ.real {ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a} := by rfl

private lemma integrable_indicator_active_action {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (t : Fin T) (a : A) {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_mem : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable ({ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}.indicator f) μ := by
  have : IsProbabilityMeasure μ := P.hprob
  have hf_int : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (Filter.Eventually.of_forall hf_mem)
  exact hf_int.indicator (π.haction_meas t a)

private lemma active_term_eq_sum [Fintype A] {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (t : Fin T) (g : A → Ω → ℝ) (ω : Ω) :
    (if (t : ℕ) < π.activeRounds ω then q t * g (π.action t ω) ω else 0) =
      ∑ a : A, q t * ({ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}.indicator (g a) ω) := by
  by_cases hlt : (t : ℕ) < π.activeRounds ω
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.sum_eq_single (π.action t ω)]
    · simp [Set.indicator, hlt]
    · intro a _ hne; simp [Set.indicator, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    exact (Finset.sum_eq_zero fun a _ ↦ by simp [Set.indicator, hlt]).symm

private lemma integrable_active_period [Finite A] {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (t : Fin T) (g : A → Ω → ℝ)
    (hg_meas : ∀ a, Measurable (g a)) (hg_mem : ∀ a ω, g a ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ if (t : ℕ) < π.activeRounds ω then q t * g (π.action t ω) ω else 0) μ := by
  have : Fintype A := Fintype.ofFinite A
  have hEq :
      (fun ω ↦ if (t : ℕ) < π.activeRounds ω then q t * g (π.action t ω) ω else 0) =
        fun ω ↦ ∑ a : A,
          q t * ({ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}.indicator (g a) ω) :=
    funext fun ω ↦ active_term_eq_sum π t g ω
  rw [hEq]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    (integrable_indicator_active_action π t a (hg_meas a) (hg_mem a)).const_mul _

private lemma integral_active_period [Fintype A] [DecidableEq A]
    {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ} (π : BwKAdmissiblePolicy q B P) (t : Fin T)
    (g : A → Ω → ℝ) (m : A → ℝ) (hm₀ : m a₀ = 0)
    (hg_meas : ∀ a, Measurable (g a)) (hg_mem : ∀ a ω, g a ω ∈ Set.Icc (0 : ℝ) 1)
    (hfac : ∀ a,
      ∫ ω, ({ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}.indicator (g a) ω) ∂μ =
        μ.real {ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a} * m a) :
    ∫ ω, (if (t : ℕ) < π.activeRounds ω then q t * g (π.action t ω) ω else 0) ∂μ =
      q t * ∑ a : A, m a * bwkPolicyMarginals π t a := by
  have hEq :
      (fun ω ↦ if (t : ℕ) < π.activeRounds ω then q t * g (π.action t ω) ω else 0) =
        fun ω ↦ ∑ a : A,
          q t * ({ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}.indicator (g a) ω) :=
    funext fun ω ↦ active_term_eq_sum π t g ω
  rw [hEq, integral_finsetSum Finset.univ fun a _ ↦
    (integrable_indicator_active_action π t a (hg_meas a) (hg_mem a)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, hfac a, bwkPolicyMarginals_def]
  split_ifs with ha
  · subst ha; simp [hm₀]
  · ring

private lemma sum_bwkPolicyMarginals_eq_one [Fintype A] [DecidableEq A]
    {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ} (π : BwKAdmissiblePolicy q B P) (t : Fin T) :
    ∑ a : A, bwkPolicyMarginals π t a = 1 := by
  have : IsProbabilityMeasure μ := P.hprob
  let E : A → Set Ω := fun a ↦ {ω | (t : ℕ) < π.activeRounds ω ∧ π.action t ω = a}
  let F : Set Ω := {ω | π.activeRounds ω ≤ (t : ℕ)}
  have hE_meas : ∀ a ∈ (Finset.univ : Finset A), MeasurableSet (E a) :=
    fun a _ ↦ π.haction_meas t a
  have hF_meas : MeasurableSet F := measurableSet_le π.hact_meas measurable_const
  have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset A) E := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hEF_disj : Disjoint (⋃ a ∈ (Finset.univ : Finset A), E a) F := by
    rw [Set.disjoint_left]
    intro ω hEω hFω
    rcases Set.mem_iUnion₂.mp hEω with ⟨a, -, hlt, -⟩
    exact not_lt_of_ge hFω hlt
  have hunion : (⋃ a ∈ (Finset.univ : Finset A), E a) ∪ F = Set.univ := by
    ext ω
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hlt : (t : ℕ) < π.activeRounds ω
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨π.action t ω, Finset.mem_univ _, hlt, rfl⟩)
    · exact Or.inr (Nat.le_of_not_lt hlt)
  have hsum_split :
      ∑ a : A, bwkPolicyMarginals π t a = (∑ a : A, μ.real (E a)) + μ.real F := by
    have hpt :
        ∀ a : A, bwkPolicyMarginals π t a = μ.real (E a) + if a = a₀ then μ.real F else 0 := by
      intro a; rw [bwkPolicyMarginals_def]; split_ifs <;> simp [E, F]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib]
    simp
  rw [hsum_split, ← measureReal_biUnion_finset hE_disj hE_meas,
    ← measureReal_union hEF_disj hF_meas (measure_ne_top μ _) (measure_ne_top μ _),
    hunion, Measure.real_def, measure_univ, ENNReal.toReal_one]

/-- The time-indexed marginal action distributions of any admissible policy are feasible for the
time-indexed BwK linear relaxation. -/
theorem bwkPolicyMarginals_bwkTimeLPFeasible [Fintype A] [DecidableEq A]
    {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ} (π : BwKAdmissiblePolicy q B P)
    (hc₀ : ∀ i : R, c a₀ i = 0) :
    bwkTimeLPFeasible c q B (bwkPolicyMarginals π) := by
  have : IsProbabilityMeasure μ := P.hprob
  rw [bwkTimeLPFeasible_iff]
  refine ⟨fun t ↦ ⟨fun a ↦ ?_, sum_bwkPolicyMarginals_eq_one π t⟩, fun i ↦ ?_⟩
  · rw [bwkPolicyMarginals_def]
    split_ifs
    · exact add_nonneg measureReal_nonneg measureReal_nonneg
    · exact measureReal_nonneg
  · have hterm_int :
        ∀ t ∈ (Finset.univ : Finset (Fin T)),
          Integrable
            (fun ω ↦ if (t : ℕ) < π.activeRounds ω then
              q t * P.consOut t (π.action t ω) i ω else 0) μ :=
      fun t _ ↦ integrable_active_period π t (fun a ↦ P.consOut t a i)
        (fun a ↦ P.hC_meas t a i) (fun a ↦ P.hC_mem t a i)
    have hExp_eq :
        ∫ ω, (∑ t : Fin T,
            if (t : ℕ) < π.activeRounds ω then q t * P.consOut t (π.action t ω) i ω else 0) ∂μ =
          ∑ t : Fin T, q t * ∑ a : A, c a i * bwkPolicyMarginals π t a := by
      rw [integral_finsetSum Finset.univ hterm_int]
      refine Finset.sum_congr rfl fun t _ ↦
        integral_active_period π t (fun a ↦ P.consOut t a i) (fun a ↦ c a i) (hc₀ i)
          (fun a ↦ P.hC_meas t a i) (fun a ↦ P.hC_mem t a i) (fun a ↦ π.hC_factor t a i)
    rw [← hExp_eq]
    calc
      ∫ ω, (∑ t : Fin T,
          if (t : ℕ) < π.activeRounds ω then q t * P.consOut t (π.action t ω) i ω else 0) ∂μ
          ≤ ∫ _ω, B i ∂μ :=
            integral_mono (integrable_finsetSum Finset.univ hterm_int) (integrable_const _)
              (π.hbudget i)
      _ = B i := by simp

/-- The expected cumulative reward of an admissible policy equals the time-indexed LP objective
evaluated at its marginal action distributions. -/
theorem bwkPolicyExpectedReward_eq_bwkTimeLPObj [Fintype A] [DecidableEq A]
    {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ} (π : BwKAdmissiblePolicy q B P)
    (hr₀ : r a₀ = 0) :
    bwkPolicyExpectedReward π = bwkTimeLPObj r q (bwkPolicyMarginals π) := by
  have : IsProbabilityMeasure μ := P.hprob
  rw [bwkPolicyExpectedReward_def, bwkTimeLPObj_def]
  simp_rw [bwkCumReward_def]
  have hterm_int :
      ∀ t ∈ (Finset.univ : Finset (Fin T)),
        Integrable
          (fun ω ↦ if (t : ℕ) < π.activeRounds ω then
            q t * P.rewardOut t (π.action t ω) ω else 0) μ :=
    fun t _ ↦ integrable_active_period π t (P.rewardOut t) (P.hR_meas t) (P.hR_mem t)
  rw [integral_finsetSum Finset.univ hterm_int]
  refine Finset.sum_congr rfl fun t _ ↦
    integral_active_period π t (P.rewardOut t) r hr₀ (P.hR_meas t) (P.hR_mem t) (π.hR_factor t)

/-- The expected reward of any admissible policy is bounded above by the static LP optimum
`OPT_LP`. -/
theorem bwkPolicyExpectedReward_le_bwkOptLP [Fintype A] [NeZero T]
    {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ} (π : BwKAdmissiblePolicy q B P)
    (hinst : IsBwKDemandInstance a₀ qMin qMax q B r c) :
    bwkPolicyExpectedReward π ≤ bwkOptLP r c (totalDemand q) B := by
  classical
  rw [bwkPolicyExpectedReward_eq_bwkTimeLPObj π hinst.hr_null]
  exact bwkTimeLPObj_le_bwkOptLP hinst.q_nonneg hinst.totalDemand_pos
    (bwkPolicyMarginals_bwkTimeLPFeasible π hinst.hc_null)

/-- Every admissible policy achieves expected cumulative reward at most `totalDemand q`. -/
lemma bwkPolicyExpectedReward_le_totalDemand {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (hq : ∀ t, 0 ≤ q t) :
    bwkPolicyExpectedReward π ≤ totalDemand q := by
  have : IsProbabilityMeasure μ := P.hprob
  rw [bwkPolicyExpectedReward_def]
  by_cases hint :
      Integrable
        (fun ω ↦ bwkCumReward q (fun t ↦ P.rewardOut t (π.action t ω) ω) (π.activeRounds ω)) μ
  · calc
      ∫ ω, bwkCumReward q (fun t ↦ P.rewardOut t (π.action t ω) ω) (π.activeRounds ω) ∂μ
          ≤ ∫ _ω, totalDemand q ∂μ := by
            refine integral_mono hint (integrable_const _) fun ω ↦ ?_
            rw [bwkCumReward_def, totalDemand_def]
            refine Finset.sum_le_sum fun t _ ↦ ?_
            split_ifs
            · calc
                q t * P.rewardOut t (π.action t ω) ω ≤ q t * 1 :=
                  mul_le_mul_of_nonneg_left (P.hR_mem t (π.action t ω) ω).2 (hq t)
                _ = q t := mul_one _
            · exact hq t
      _ = totalDemand q := by simp
  · rw [integral_undef hint]
    exact totalDemand_nonneg hq

/-- Offline optimum `OPT`: supremum of expected cumulative demand-weighted reward over all
admissible policies for the stochastic outcome process `P`. -/
noncomputable def bwkOfflineOpt (q : Fin T → ℝ) (B : R → ℝ)
    (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ) : ℝ :=
  sSup (Set.range (bwkPolicyExpectedReward (q := q) (B := B) (P := P)))

/-- Definitional unfolding of `ProbabilityTheory.bwkOfflineOpt`. -/
lemma bwkOfflineOpt_def (q : Fin T → ℝ) (B : R → ℝ)
    (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ) :
    bwkOfflineOpt q B P =
      sSup (Set.range (bwkPolicyExpectedReward (q := q) (B := B) (P := P))) := by rfl

lemma bddAbove_range_bwkPolicyExpectedReward (q : Fin T → ℝ) (B : R → ℝ)
    (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ) (hq : ∀ t, 0 ≤ q t) :
    BddAbove (Set.range (bwkPolicyExpectedReward (q := q) (B := B) (P := P))) :=
  ⟨totalDemand q, by rintro _ ⟨π, rfl⟩; exact bwkPolicyExpectedReward_le_totalDemand π hq⟩

lemma bwkPolicyExpectedReward_le_bwkOfflineOpt {P : BwKOutcomeProcess (T := T) a₀ r c Ω μ}
    (π : BwKAdmissiblePolicy q B P) (hq : ∀ t, 0 ≤ q t) :
    bwkPolicyExpectedReward π ≤ bwkOfflineOpt q B P :=
  le_csSup (bddAbove_range_bwkPolicyExpectedReward q B P hq) ⟨π, rfl⟩

/-- The offline optimum `OPT` is bounded above by the static linear relaxation benchmark
`OPT_LP`. -/
theorem bwkOfflineOpt_le_bwkOptLP [Fintype A] [NeZero T]
    (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ)
    (hinst : IsBwKDemandInstance a₀ qMin qMax q B r c) :
    bwkOfflineOpt q B P ≤ bwkOptLP r c (totalDemand q) B := by
  rw [bwkOfflineOpt_def]
  let π₀ := bwkNullPolicy q P hinst.hB_nonneg hinst.hr_null hinst.hc_null
  refine csSup_le ⟨bwkPolicyExpectedReward π₀, ⟨π₀, rfl⟩⟩ ?_
  rintro _ ⟨π, rfl⟩
  exact bwkPolicyExpectedReward_le_bwkOptLP π hinst

/-- The offline optimum `OPT` is always nonnegative (attained at least by the null policy). -/
theorem bwkOfflineOpt_nonneg (P : BwKOutcomeProcess (T := T) a₀ r c Ω μ)
    (hinst : IsBwKDemandInstance a₀ qMin qMax q B r c) :
    0 ≤ bwkOfflineOpt q B P := by
  let π₀ := bwkNullPolicy q P hinst.hB_nonneg hinst.hr_null hinst.hc_null
  calc
    (0 : ℝ) = bwkPolicyExpectedReward π₀ :=
      (bwkPolicyExpectedReward_bwkNullPolicy P hinst.hB_nonneg hinst.hr_null hinst.hc_null).symm
    _ ≤ bwkOfflineOpt q B P := bwkPolicyExpectedReward_le_bwkOfflineOpt π₀ hinst.q_nonneg

end StochasticOptimum

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete three-action, single-resource, two-period deterministic non-vacuity witness showing
`0 < bwkOfflineOpt q B P ≤ bwkOptLP r c (totalDemand q) B < totalDemand q`. -/
theorem exists_nontrivial_bwkOfflineOpt_witness :
    ∃ (a₀ : Fin 3) (qMin qMax : ℝ) (q : Fin 2 → ℝ) (B : Fin 1 → ℝ)
      (r : Fin 3 → ℝ) (c : Fin 3 → Fin 1 → ℝ)
      (P : BwKOutcomeProcess (T := 2) a₀ r c Unit (Measure.dirac ())),
      IsBwKDemandInstance a₀ qMin qMax q B r c ∧
      0 < bwkOfflineOpt q B P ∧
      bwkOfflineOpt q B P ≤ bwkOptLP r c (totalDemand q) B ∧
      bwkOptLP r c (totalDemand q) B < totalDemand q := by
  let a₀ : Fin 3 := 0
  let q : Fin 2 → ℝ := ![1, 2]
  let B : Fin 1 → ℝ := ![2]
  let r : Fin 3 → ℝ := ![0, 1, 3 / 4]
  let c : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![0, 1, 1 / 2] : Fin 3 → ℝ) a
  have hinst : IsBwKDemandInstance a₀ 1 2 q B r c :=
    { hqMin_pos := by norm_num
      hq_mem := fun t ↦ by fin_cases t <;> norm_num [q]
      hB_nonneg := fun i ↦ by fin_cases i; norm_num [B]
      hr_mem := fun a ↦ by fin_cases a <;> norm_num [r]
      hc_mem := fun a i ↦ by fin_cases a <;> fin_cases i <;> norm_num [c]
      hr_null := rfl
      hc_null := fun i ↦ by fin_cases i; rfl }
  let P : BwKOutcomeProcess (T := 2) a₀ r c Unit (Measure.dirac ()) :=
    { rewardOut := fun _ a _ ↦ r a
      consOut := fun _ a i _ ↦ c a i
      hprob := Measure.dirac.isProbabilityMeasure
      hR_meas := fun _ _ ↦ measurable_const
      hC_meas := fun _ _ _ ↦ measurable_const
      hR_mem := fun _ a _ ↦ hinst.hr_mem a
      hC_mem := fun _ a i _ ↦ hinst.hc_mem a i
      hR_null := fun _ _ ↦ hinst.hr_null
      hC_null := fun _ i _ ↦ hinst.hc_null i
      hR_mean := fun _ a ↦ by simp
      hC_mean := fun _ a i ↦ by simp }
  let π : BwKAdmissiblePolicy q B P :=
    { action := fun t _ ↦ (![(1 : Fin 3), 2] : Fin 2 → Fin 3) t
      activeRounds := fun _ ↦ 2
      hact_le := fun _ ↦ le_rfl
      hact_meas := measurable_const
      haction_meas := fun t a ↦ by
        by_cases h : (![(1 : Fin 3), 2] : Fin 2 → Fin 3) t = a <;> simp [t.isLt, h]
      hbudget := fun i _ ↦ by
        fin_cases i
        rw [Fin.sum_univ_two]
        norm_num [q, B, c, P]
      hR_factor := fun t a ↦ by
        by_cases h : (![(1 : Fin 3), 2] : Fin 2 → Fin 3) t = a <;>
          simp [Set.indicator, t.isLt, h, P, Measure.real_def]
      hC_factor := fun t a i ↦ by
        by_cases h : (![(1 : Fin 3), 2] : Fin 2 → Fin 3) t = a <;>
          simp [Set.indicator, t.isLt, h, P, Measure.real_def] }
  have hQ : totalDemand q = 3 := by
    rw [totalDemand_def, Fin.sum_univ_two]
    norm_num [q]
  have hrew : bwkPolicyExpectedReward π = 5 / 2 := by
    rw [bwkPolicyExpectedReward_def, integral_dirac, bwkCumReward_def, Fin.sum_univ_two]
    norm_num [q, r, P, π]
  have hopt_le : bwkOptLP r c (totalDemand q) B ≤ 5 / 2 := by
    rw [hQ]
    refine bwkOptLP_le (hinst.exists_bwkLPFeasible 3) fun u hu ↦ ?_
    rw [bwkLPFeasible_iff] at hu
    have hnonneg := hu.1
    have hsum := hu.2.1
    have hbud := hu.2.2 0
    rw [Fin.sum_univ_three] at hsum hbud
    rw [bwkLPObj_def, Fin.sum_univ_three]
    simp only [r, c, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hbud ⊢
    have h0 : 0 ≤ u 0 := hnonneg 0
    have h1 : 0 ≤ u 1 := hnonneg 1
    have h2 : 0 ≤ u 2 := hnonneg 2
    linarith
  refine ⟨a₀, 1, 2, q, B, r, c, P, hinst, ?_, bwkOfflineOpt_le_bwkOptLP P hinst, ?_⟩
  · calc
      (0 : ℝ) < 5 / 2 := by norm_num
      _ = bwkPolicyExpectedReward π := hrew.symm
      _ ≤ bwkOfflineOpt q B P := bwkPolicyExpectedReward_le_bwkOfflineOpt π hinst.q_nonneg
  · linarith

end Witness

end ProbabilityTheory
