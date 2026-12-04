/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Independence.Conditional

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Sequential Potential Outcomes and Dynamic Treatment Regimes

This module develops the sequential Neyman--Rubin potential-outcomes framework for dynamic
treatment regimes over discrete stages `v : ℕ` on universe-polymorphic history spaces
`H : ℕ → Type*` and action spaces `A : Type*`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.FeasiblePolicy`, `ProbabilityTheory.obsActionPrefix`: feasible deterministic
  sequential policies and finite observed action prefixes.
- `ProbabilityTheory.SequentialPotentialOutcomes`, `ProbabilityTheory.inducedActionPrefix`,
  `ProbabilityTheory.inducedHistory`, `ProbabilityTheory.inducedAction`,
  `ProbabilityTheory.inducedOutcome`, `ProbabilityTheory.inducedCost`: sequential potential-outcome
  models and recursively defined policy-induced trajectories.
- `ProbabilityTheory.budgetStoppingTime`, `ProbabilityTheory.budgetActiveIndicator`,
  `ProbabilityTheory.historyValueFn`, `ProbabilityTheory.IsOptimalSequentialPolicy`:
  budget-constrained stopping times, active indicators, kernel-integrated history value functions,
  and policy optimality.
- `ProbabilityTheory.potentialOutcomeSigma`, `ProbabilityTheory.IsSequentialStronglyIgnorable`,
  `ProbabilityTheory.IsSequentialConsistent`, `ProbabilityTheory.IsSequentialPositive`:
  potential-outcome σ-algebra, sequential strong ignorability, sequential consistency, and
  sequential positivity.

## Main results

- `ProbabilityTheory.inducedActionPrefix_unique_match`,
  `ProbabilityTheory.inducedHistory_eq_sum_indicator`,
  `ProbabilityTheory.inducedHistory_eq_sum_prod_indicator`,
  `ProbabilityTheory.inducedOutcome_eq_sum_prod_indicator`,
  `ProbabilityTheory.inducedCost_eq_sum_prod_indicator`: Rubin--Robins switching and finite
  indicator-product sum representations of policy-induced trajectories.
- `ProbabilityTheory.budgetActiveIndicator_zero`, `ProbabilityTheory.budgetActiveIndicator_nonneg`,
  `ProbabilityTheory.budgetActiveIndicator_le_one`,
  `ProbabilityTheory.budgetActiveIndicator_antitone`,
  `ProbabilityTheory.budgetActiveIndicator_eq_zero_of_ge_budgetStoppingTime`,
  `ProbabilityTheory.budgetActiveIndicator_eq_one_of_lt_budgetStoppingTime`,
  `ProbabilityTheory.sum_budgetActiveIndicator_mul_le`, `ProbabilityTheory.historyValueFn_nonneg`,
  `ProbabilityTheory.historyValueFn_le`: monotonicity and uniform bounds for budget-truncated
  cumulative rewards and value functions.
- `ProbabilityTheory.plugin_regret_le_two_mul`, `ProbabilityTheory.plugin_regret_le_two_sup`,
  `ProbabilityTheory.IsOptimalSequentialPolicy.plugin_regret_le_two_mul`,
  `ProbabilityTheory.IsOptimalSequentialPolicy.plugin_regret_le_two_sup`: general and sequential
  plug-in policy regret bounds.
- `ProbabilityTheory.obs_eq_induced_of_followPolicy`: trajectory consistency theorem equating
  observed and policy-induced prefixes, histories, outcomes, and costs.
- `ProbabilityTheory.exists_sequentialIdentification_nontrivial`: joint nontrivial witness for
  regular conditional disintegrations, identification assumptions, value optimality, and exact
  budget exhaustion.

## References

- J. M. Robins, *A new approach to causal inference in mortality studies with a sustained exposure
  period—application to control of the healthy worker survivor effect*, Math. Modelling **7**
  (1986), no. 9–12, 1393–1512, `doi:10.1016/0270-0255(86)90088-6`.
- S. A. Murphy, *Optimal dynamic treatment regimes*, J. R. Stat. Soc. Ser. B Stat. Methodol. **65**
  (2003), no. 2, 331–355, `doi:10.1111/1467-9868.00389`.
- B. Chakraborty and E. E. M. Moodie, *Statistical Methods for Dynamic Treatment Regimes*,
  Statistics in the Health Sciences, Springer, New York, 2013, `doi:10.1007/978-1-4614-7428-9`.

## Tags

dynamic treatment regime, potential outcomes, sequential ignorability, plug-in regret, causal
inference
-/

public section

noncomputable section

open MeasureTheory

namespace ProbabilityTheory

/-! ### Feasible Sequential Policies and Action Prefixes -/

section Policies

variable {Ω A : Type*} {H : ℕ → Type*}

/-- A feasible deterministic sequential policy selecting `act v h ∈ feasible v h` at each
stage `v : ℕ` and history `h : H v`. -/
@[ext]
structure FeasiblePolicy (H : ℕ → Type*) (A : Type*) (feasible : ∀ v, H v → Set A) where
  /-- Decision rule at stage `v` mapping a history `h : H v` to an action in `A`. -/
  act : ∀ v, H v → A
  /-- Every selected action belongs to the stage- and history-dependent feasible set. -/
  mem_feasible : ∀ v h, act v h ∈ feasible v h

/-- Observed action prefix `(A_obs 0 ω, ..., A_obs (v - 1) ω) : Fin v → A` prior to stage `v`. -/
@[expose] def obsActionPrefix (A_obs : ℕ → Ω → A) (v : ℕ) (ω : Ω) : Fin v → A := fun k ↦ A_obs k.1 ω

/-- Definitional equality for `ProbabilityTheory.obsActionPrefix`. -/
theorem obsActionPrefix_def (A_obs : ℕ → Ω → A) (v : ℕ) :
    obsActionPrefix A_obs v = fun ω k ↦ A_obs k.1 ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.obsActionPrefix`. -/
@[simp] theorem obsActionPrefix_apply (A_obs : ℕ → Ω → A) (v : ℕ) (ω : Ω) (k : Fin v) :
    obsActionPrefix A_obs v ω k = A_obs k.1 ω := rfl

/-- At stage `0`, the observed action prefix is the unique empty tuple `Fin.elim0`. -/
@[simp] theorem obsActionPrefix_zero (A_obs : ℕ → Ω → A) (ω : Ω) :
    obsActionPrefix A_obs 0 ω = Fin.elim0 := Subsingleton.elim _ _

/-- Extending the observed action prefix from stage `v` to `v + 1` appends `A_obs v ω`. -/
theorem obsActionPrefix_succ (A_obs : ℕ → Ω → A) (v : ℕ) (ω : Ω) :
    obsActionPrefix A_obs (v + 1) ω = Fin.snoc (obsActionPrefix A_obs v ω) (A_obs v ω) := by
  funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [obsActionPrefix_apply]

end Policies

/-! ### Sequential Potential Outcomes and Policy-Induced Trajectories -/

section PotentialOutcomes

variable {Ω A : Type*} {H : ℕ → Type*}

/-- A sequential potential-outcomes model over stages `v : ℕ`, history spaces `H v`, and
action space `A`, specifying potential histories, outcomes, and costs for every prefix. -/
@[ext]
structure SequentialPotentialOutcomes (Ω : Type*) (H : ℕ → Type*) (A : Type*) where
  /-- Potential history at stage `v` given treatment prefix `a_bar : Fin v → A`. -/
  potHistory : ∀ v, (Fin v → A) → Ω → H v
  /-- Potential outcome at stage `v` given treatment prefix `a_bar : Fin (v + 1) → A`. -/
  potOutcome : ∀ v, (Fin (v + 1) → A) → Ω → ℝ
  /-- Potential cost at stage `v` given treatment prefix `a_bar : Fin (v + 1) → A`. -/
  potCost : ∀ v, (Fin (v + 1) → A) → Ω → ℝ

variable (S : SequentialPotentialOutcomes Ω H A) (π : ∀ v, H v → A)

/-- Recursively defined treatment prefix of length `v` induced by following policy `π`. -/
@[expose] def inducedActionPrefix : ∀ v, Ω → (Fin v → A)
  | 0, _ => Fin.elim0
  | v + 1, ω =>
      Fin.snoc (inducedActionPrefix v ω) (π v (S.potHistory v (inducedActionPrefix v ω) ω))

/-- Potential history at stage `v` induced by following policy `π`. -/
@[expose] def inducedHistory (v : ℕ) (ω : Ω) : H v :=
  S.potHistory v (inducedActionPrefix S π v ω) ω

/-- Treatment action at stage `v` induced by following policy `π`. -/
@[expose] def inducedAction (v : ℕ) (ω : Ω) : A := π v (inducedHistory S π v ω)

/-- Potential outcome at stage `v` induced by following policy `π`. -/
@[expose] def inducedOutcome (v : ℕ) (ω : Ω) : ℝ :=
  S.potOutcome v (inducedActionPrefix S π (v + 1) ω) ω

/-- Potential cost at stage `v` induced by following policy `π`. -/
@[expose] def inducedCost (v : ℕ) (ω : Ω) : ℝ :=
  S.potCost v (inducedActionPrefix S π (v + 1) ω) ω

/-- Definitional equality for `ProbabilityTheory.inducedHistory`. -/
theorem inducedHistory_def (v : ℕ) :
    inducedHistory S π v = fun ω ↦ S.potHistory v (inducedActionPrefix S π v ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.inducedHistory`. -/
@[simp] theorem inducedHistory_apply (v : ℕ) (ω : Ω) :
    inducedHistory S π v ω = S.potHistory v (inducedActionPrefix S π v ω) ω := rfl

/-- Definitional equality for `ProbabilityTheory.inducedAction`. -/
theorem inducedAction_def (v : ℕ) :
    inducedAction S π v = fun ω ↦ π v (inducedHistory S π v ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.inducedAction`. -/
@[simp] theorem inducedAction_apply (v : ℕ) (ω : Ω) :
    inducedAction S π v ω = π v (inducedHistory S π v ω) := rfl

/-- Definitional equality for `ProbabilityTheory.inducedOutcome`. -/
theorem inducedOutcome_def (v : ℕ) :
    inducedOutcome S π v = fun ω ↦ S.potOutcome v (inducedActionPrefix S π (v + 1) ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.inducedOutcome`. -/
@[simp] theorem inducedOutcome_apply (v : ℕ) (ω : Ω) :
    inducedOutcome S π v ω = S.potOutcome v (inducedActionPrefix S π (v + 1) ω) ω := rfl

/-- Definitional equality for `ProbabilityTheory.inducedCost`. -/
theorem inducedCost_def (v : ℕ) :
    inducedCost S π v = fun ω ↦ S.potCost v (inducedActionPrefix S π (v + 1) ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.inducedCost`. -/
@[simp] theorem inducedCost_apply (v : ℕ) (ω : Ω) :
    inducedCost S π v ω = S.potCost v (inducedActionPrefix S π (v + 1) ω) ω := rfl

/-- At stage `0`, the policy-induced action prefix is `Fin.elim0`. -/
@[simp] theorem inducedActionPrefix_zero (ω : Ω) : inducedActionPrefix S π 0 ω = Fin.elim0 := rfl

/-- Recursive step for `ProbabilityTheory.inducedActionPrefix`. -/
theorem inducedActionPrefix_succ (v : ℕ) (ω : Ω) :
    inducedActionPrefix S π (v + 1) ω =
      Fin.snoc (inducedActionPrefix S π v ω) (π v (inducedHistory S π v ω)) := rfl

/-- Restricting the `(v + 1)`-stage induced action prefix to `k.castSucc` recovers stage `v`. -/
@[simp] theorem inducedActionPrefix_succ_castSucc (v : ℕ) (ω : Ω) (k : Fin v) :
    inducedActionPrefix S π (v + 1) ω k.castSucc = inducedActionPrefix S π v ω k := by
  simp [inducedActionPrefix_succ]

/-- The last coordinate of the `(v + 1)`-stage induced action prefix is `inducedAction`. -/
@[simp] theorem inducedActionPrefix_succ_last (v : ℕ) (ω : Ω) :
    inducedActionPrefix S π (v + 1) ω (Fin.last v) = inducedAction S π v ω := by
  simp [inducedActionPrefix_succ]

/-- At stage `0`, the policy-induced history evaluates `potHistory 0` on `Fin.elim0`. -/
theorem inducedHistory_zero (ω : Ω) :
    inducedHistory S π 0 ω = S.potHistory 0 Fin.elim0 ω := rfl

/-- At stage `v + 1`, `inducedHistory` evaluates `potHistory (v + 1)` on the induced prefix. -/
theorem inducedHistory_succ (v : ℕ) (ω : Ω) :
    inducedHistory S π (v + 1) ω =
      S.potHistory (v + 1) (inducedActionPrefix S π (v + 1) ω) ω := rfl

/-- Every coordinate `k : Fin v` of `inducedActionPrefix S π v ω` equals
`inducedAction S π k.1 ω`. -/
theorem inducedActionPrefix_apply : ∀ (v : ℕ) (ω : Ω) (k : Fin v),
    inducedActionPrefix S π v ω k = inducedAction S π k.1 ω
  | 0, _, k => k.elim0
  | v + 1, ω, k =>
      Fin.lastCases (by simp) (fun j ↦ by simpa using inducedActionPrefix_apply v ω j) k

private theorem inducedActionPrefix_restrict (v : ℕ) (ω : Ω) (k : Fin v) :
    (fun j : Fin k.1 ↦ inducedActionPrefix S π v ω ⟨j.1, lt_trans j.2 k.2⟩) =
      inducedActionPrefix S π k.1 ω := by
  funext j; rw [inducedActionPrefix_apply, inducedActionPrefix_apply]

/-- A finite action tuple `a_bar : Fin v → A` matches policy `π` at every stage `k < v`
if and only if `a_bar = inducedActionPrefix S π v ω`. -/
theorem inducedActionPrefix_unique_match (v : ℕ) (ω : Ω) (a_bar : Fin v → A) :
    (∀ k : Fin v,
      π k.1 (S.potHistory k.1 (fun j : Fin k.1 ↦ a_bar ⟨j.1, lt_trans j.2 k.2⟩) ω) = a_bar k) ↔
    a_bar = inducedActionPrefix S π v ω := by
  induction v with
  | zero => exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ k ↦ k.elim0⟩
  | succ v ih =>
    constructor
    · intro h
      have hinit : Fin.init a_bar = inducedActionPrefix S π v ω :=
        (ih (Fin.init a_bar)).mp fun k ↦ by simpa [Fin.init] using h k.castSucc
      have hlast : a_bar (Fin.last v) = π v (inducedHistory S π v ω) := by
        have h' := h (Fin.last v); simp only [Fin.val_last] at h'
        have hpref : (fun j : Fin v ↦ a_bar ⟨j.1, lt_trans j.2 (Fin.last v).2⟩) =
            Fin.init a_bar := rfl
        rw [hpref, hinit] at h'; exact h'.symm
      rw [← Fin.snoc_init_self a_bar, hinit, hlast, inducedActionPrefix_succ]
    · rintro rfl k
      rw [inducedActionPrefix_restrict, inducedActionPrefix_apply, inducedAction_apply,
        inducedHistory_apply]

/-- Indicator-sum representation of `inducedHistory` over all finite action sequences of length
`v` (the Rubin--Robins sequential switching formula). -/
theorem inducedHistory_eq_sum_indicator [Fintype A] [DecidableEq A]
    [∀ v, AddCommMonoid (H v)] (v : ℕ) (ω : Ω) :
    inducedHistory S π v ω =
      ∑ a_bar : Fin v → A,
        if (∀ k : Fin v, π k.1 (S.potHistory k.1
            (fun j : Fin k.1 ↦ a_bar ⟨j.1, lt_trans j.2 k.2⟩) ω) = a_bar k)
        then S.potHistory v a_bar ω else 0 := by
  simp only [inducedActionPrefix_unique_match, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    inducedHistory_apply]

private theorem prod_ite_one_zero {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ k : ι, if p k then (1 : ℝ) else 0) = if (∀ k : ι, p k) then 1 else 0 := by
  by_cases h : ∀ k : ι, p k
  · simp [h]
  · simp only [h, ↓reduceIte]; push Not at h
    rcases h with ⟨k₀, hk₀⟩; exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-- Product-of-indicators representation of `inducedHistory` in an `ℝ`-module history space. -/
theorem inducedHistory_eq_sum_prod_indicator [Fintype A] [DecidableEq A]
    [∀ v, AddCommMonoid (H v)] [∀ v, Module ℝ (H v)] (v : ℕ) (ω : Ω) :
    inducedHistory S π v ω =
      ∑ a_bar : Fin v → A,
        (∏ k : Fin v, if π k.1 (S.potHistory k.1
            (fun j : Fin k.1 ↦ a_bar ⟨j.1, lt_trans j.2 k.2⟩) ω) = a_bar k
          then (1 : ℝ) else 0) • S.potHistory v a_bar ω := by
  rw [inducedHistory_eq_sum_indicator]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [prod_ite_one_zero]; split_ifs <;> simp

private theorem sum_prod_indicator_mul_eq [Fintype A] [DecidableEq A]
    (n : ℕ) (ω : Ω) (f : (Fin n → A) → ℝ) :
    f (inducedActionPrefix S π n ω) =
      ∑ a_bar : Fin n → A,
        (∏ k : Fin n, if π k.1 (S.potHistory k.1
            (fun j : Fin k.1 ↦ a_bar ⟨j.1, lt_trans j.2 k.2⟩) ω) = a_bar k
          then (1 : ℝ) else 0) * f a_bar := by
  simp only [prod_ite_one_zero, inducedActionPrefix_unique_match, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Product-of-indicators representation of `inducedOutcome` over prefixes of length `v + 1`. -/
theorem inducedOutcome_eq_sum_prod_indicator [Fintype A] [DecidableEq A] (v : ℕ) (ω : Ω) :
    inducedOutcome S π v ω =
      ∑ a_bar : Fin (v + 1) → A,
        (∏ k : Fin (v + 1), if π k.1 (S.potHistory k.1
            (fun j : Fin k.1 ↦ a_bar ⟨j.1, lt_trans j.2 k.2⟩) ω) = a_bar k
          then (1 : ℝ) else 0) * S.potOutcome v a_bar ω :=
  sum_prod_indicator_mul_eq S π (v + 1) ω (fun a_bar ↦ S.potOutcome v a_bar ω)

/-- Product-of-indicators representation of `inducedCost` over prefixes of length `v + 1`. -/
theorem inducedCost_eq_sum_prod_indicator [Fintype A] [DecidableEq A] (v : ℕ) (ω : Ω) :
    inducedCost S π v ω =
      ∑ a_bar : Fin (v + 1) → A,
        (∏ k : Fin (v + 1), if π k.1 (S.potHistory k.1
            (fun j : Fin k.1 ↦ a_bar ⟨j.1, lt_trans j.2 k.2⟩) ω) = a_bar k
          then (1 : ℝ) else 0) * S.potCost v a_bar ω :=
  sum_prod_indicator_mul_eq S π (v + 1) ω (fun a_bar ↦ S.potCost v a_bar ω)

end PotentialOutcomes

/-! ### Budget-Constrained Stopping Time, History Value Function, and Plug-In Regret -/

section BudgetAndValue

variable {Ω A : Type*} {H : ℕ → Type*}

/-- The first stage `g : ℕ` at which cumulative cost `∑ v ∈ Finset.range g, C v ω` strictly
exceeds budget `D` (or `0` by `sInf ∅ = 0` when never exceeded). -/
@[expose] def budgetStoppingTime (C : ℕ → Ω → ℝ) (D : ℝ) (ω : Ω) : ℕ :=
  sInf {g : ℕ | D < ∑ v ∈ Finset.range g, C v ω}

/-- Definitional equality for `ProbabilityTheory.budgetStoppingTime`. -/
theorem budgetStoppingTime_def (C : ℕ → Ω → ℝ) (D : ℝ) :
    budgetStoppingTime C D = fun ω ↦ sInf {g : ℕ | D < ∑ v ∈ Finset.range g, C v ω} := rfl

/-- Pointwise evaluation of `ProbabilityTheory.budgetStoppingTime`. -/
@[simp] theorem budgetStoppingTime_apply (C : ℕ → Ω → ℝ) (D : ℝ) (ω : Ω) :
    budgetStoppingTime C D ω = sInf {g : ℕ | D < ∑ v ∈ Finset.range g, C v ω} := rfl

/-- The `{0, 1}`-valued indicator that cumulative cost prior to stage `v` is at most `D`. -/
@[expose] def budgetActiveIndicator (C : ℕ → Ω → ℝ) (D : ℝ) (v : ℕ) (ω : Ω) : ℝ :=
  if ∑ k ∈ Finset.range v, C k ω ≤ D then 1 else 0

/-- Definitional equality for `ProbabilityTheory.budgetActiveIndicator`. -/
theorem budgetActiveIndicator_def (C : ℕ → Ω → ℝ) (D : ℝ) (v : ℕ) :
    budgetActiveIndicator C D v =
      fun ω ↦ if ∑ k ∈ Finset.range v, C k ω ≤ D then 1 else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.budgetActiveIndicator`. -/
@[simp] theorem budgetActiveIndicator_apply (C : ℕ → Ω → ℝ) (D : ℝ) (v : ℕ) (ω : Ω) :
    budgetActiveIndicator C D v ω = if ∑ k ∈ Finset.range v, C k ω ≤ D then 1 else 0 := rfl

/-- At stage `0`, the budget is active whenever `0 ≤ D`. -/
theorem budgetActiveIndicator_zero {C : ℕ → Ω → ℝ} {D : ℝ} (hD : 0 ≤ D) (ω : Ω) :
    budgetActiveIndicator C D 0 ω = 1 := by simp [budgetActiveIndicator_apply, hD]

/-- The budget active indicator is everywhere nonnegative. -/
theorem budgetActiveIndicator_nonneg (C : ℕ → Ω → ℝ) (D : ℝ) (v : ℕ) (ω : Ω) :
    0 ≤ budgetActiveIndicator C D v ω := by rw [budgetActiveIndicator_apply]; split_ifs <;> norm_num

/-- The budget active indicator is everywhere bounded above by `1`. -/
theorem budgetActiveIndicator_le_one (C : ℕ → Ω → ℝ) (D : ℝ) (v : ℕ) (ω : Ω) :
    budgetActiveIndicator C D v ω ≤ 1 := by rw [budgetActiveIndicator_apply]; split_ifs <;> norm_num

/-- Under nonnegative stage costs, `budgetActiveIndicator C D · ω` is antitone in stage. -/
theorem budgetActiveIndicator_antitone {C : ℕ → Ω → ℝ} {D : ℝ} {ω : Ω}
    (hC : ∀ k, 0 ≤ C k ω) : Antitone (fun v ↦ budgetActiveIndicator C D v ω) := by
  intro v₁ v₂ hv; dsimp only; rw [budgetActiveIndicator_apply, budgetActiveIndicator_apply]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hv) (fun k _ _ ↦ hC k)
  split_ifs with h₂ h₁ <;> first | exact absurd (hsum.trans h₂) h₁ | linarith

/-- Under nonnegative stage costs, once the budget is exceeded at `budgetStoppingTime C D ω`,
the budget active indicator vanishes for all `v ≥ budgetStoppingTime C D ω`. -/
theorem budgetActiveIndicator_eq_zero_of_ge_budgetStoppingTime {C : ℕ → Ω → ℝ} {D : ℝ} {ω : Ω}
    (hC : ∀ k, 0 ≤ C k ω) (hne : {g : ℕ | D < ∑ k ∈ Finset.range g, C k ω}.Nonempty)
    {v : ℕ} (hv : budgetStoppingTime C D ω ≤ v) : budgetActiveIndicator C D v ω = 0 := by
  have hmem : D < ∑ k ∈ Finset.range (budgetStoppingTime C D ω), C k ω := Nat.sInf_mem hne
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hv) (fun k _ _ ↦ hC k)
  rw [budgetActiveIndicator_apply]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd (hmem.trans_le hsum) (not_lt.mpr hle)

/-- Strictly before `budgetStoppingTime C D ω`, the budget active indicator equals `1`. -/
theorem budgetActiveIndicator_eq_one_of_lt_budgetStoppingTime {C : ℕ → Ω → ℝ} {D : ℝ} {ω : Ω}
    {v : ℕ} (hv : v < budgetStoppingTime C D ω) : budgetActiveIndicator C D v ω = 1 := by
  have hle : ∑ k ∈ Finset.range v, C k ω ≤ D := by
    by_contra hlt; push Not at hlt; exact (not_le_of_gt hv) (Nat.sInf_le hlt)
  rw [budgetActiveIndicator_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- For `[0, 1]`-valued outcomes and `n ≤ Q + 1`, the budget-truncated cumulative reward over
`Finset.Icc n Q` lies in `[0, (Q : ℝ) + 1 - (n : ℝ)]`. -/
theorem sum_budgetActiveIndicator_mul_le {C Y : ℕ → Ω → ℝ} {D : ℝ} {ω : Ω}
    (hY0 : ∀ v, 0 ≤ Y v ω) (hY1 : ∀ v, Y v ω ≤ 1) {n Q : ℕ} (hnQ : n ≤ Q + 1) :
    0 ≤ ∑ v ∈ Finset.Icc n Q, budgetActiveIndicator C D v ω * Y v ω ∧
    ∑ v ∈ Finset.Icc n Q, budgetActiveIndicator C D v ω * Y v ω ≤ (Q : ℝ) + 1 - (n : ℝ) := by
  refine ⟨Finset.sum_nonneg fun v _ ↦ mul_nonneg (budgetActiveIndicator_nonneg C D v ω) (hY0 v), ?_⟩
  calc ∑ v ∈ Finset.Icc n Q, budgetActiveIndicator C D v ω * Y v ω
      ≤ ∑ _v ∈ Finset.Icc n Q, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
        nlinarith [budgetActiveIndicator_le_one C D v ω,
          budgetActiveIndicator_nonneg C D v ω, hY0 v, hY1 v]
    _ = ((Q + 1 - n : ℕ) : ℝ) := by simp [Nat.card_Icc]
    _ = (Q : ℝ) + 1 - (n : ℝ) := by rw [Nat.cast_sub hnQ, Nat.cast_add, Nat.cast_one]

section HistoryValue

variable [MeasurableSpace Ω] [∀ v, MeasurableSpace (H v)]

/-- The history-conditional value function of a sequential policy `π` from stage `n` to horizon
`Q` under budget `D`, integrated against conditional probability kernels `κ`. -/
@[expose] def historyValueFn (S : SequentialPotentialOutcomes Ω H A) (κ : ∀ n, Kernel (H n) Ω)
    (D : ℝ) (Q n : ℕ) (h : H n) (π : ∀ v, H v → A) : ℝ :=
  ∫ ω, (∑ v ∈ Finset.Icc n Q,
    budgetActiveIndicator (inducedCost S π) D v ω * inducedOutcome S π v ω) ∂(κ n h)

/-- Definitional equality for `ProbabilityTheory.historyValueFn`. -/
theorem historyValueFn_def (S : SequentialPotentialOutcomes Ω H A) (κ : ∀ n, Kernel (H n) Ω)
    (D : ℝ) (Q n : ℕ) (h : H n) :
    historyValueFn S κ D Q n h = fun π ↦
      ∫ ω, (∑ v ∈ Finset.Icc n Q,
        budgetActiveIndicator (inducedCost S π) D v ω * inducedOutcome S π v ω) ∂(κ n h) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.historyValueFn`. -/
@[simp] theorem historyValueFn_apply (S : SequentialPotentialOutcomes Ω H A)
    (κ : ∀ n, Kernel (H n) Ω) (D : ℝ) (Q n : ℕ) (h : H n) (π : ∀ v, H v → A) :
    historyValueFn S κ D Q n h π =
      ∫ ω, (∑ v ∈ Finset.Icc n Q,
        budgetActiveIndicator (inducedCost S π) D v ω * inducedOutcome S π v ω) ∂(κ n h) := rfl

/-- Under nonnegative potential outcomes, `historyValueFn` is nonnegative. -/
theorem historyValueFn_nonneg {S : SequentialPotentialOutcomes Ω H A} {κ : ∀ n, Kernel (H n) Ω}
    (hY0 : ∀ v a_bar ω, 0 ≤ S.potOutcome v a_bar ω)
    (D : ℝ) (Q n : ℕ) (h : H n) (π : ∀ v, H v → A) : 0 ≤ historyValueFn S κ D Q n h π :=
  integral_nonneg fun ω ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (budgetActiveIndicator_nonneg _ _ _ _) (hY0 v _ ω)

/-- Under `[0, 1]`-valued potential outcomes and a Markov kernel `κ n`, `historyValueFn` is
bounded above by `(Q : ℝ) + 1 - (n : ℝ)` whenever `n ≤ Q + 1`. -/
theorem historyValueFn_le {S : SequentialPotentialOutcomes Ω H A} {κ : ∀ n, Kernel (H n) Ω}
    (hY0 : ∀ v a_bar ω, 0 ≤ S.potOutcome v a_bar ω)
    (hY1 : ∀ v a_bar ω, S.potOutcome v a_bar ω ≤ 1)
    {D : ℝ} {Q n : ℕ} [IsMarkovKernel (κ n)] (hnQ : n ≤ Q + 1)
    (h : H n) (π : ∀ v, H v → A) : historyValueFn S κ D Q n h π ≤ (Q : ℝ) + 1 - (n : ℝ) := by
  let f : Ω → ℝ := fun ω ↦ ∑ v ∈ Finset.Icc n Q,
    budgetActiveIndicator (inducedCost S π) D v ω * inducedOutcome S π v ω
  change ∫ ω, f ω ∂(κ n h) ≤ _
  by_cases hInt : Integrable f (κ n h)
  · calc ∫ ω, f ω ∂(κ n h)
        ≤ ∫ _ω, ((Q : ℝ) + 1 - (n : ℝ)) ∂(κ n h) :=
          integral_mono hInt (integrable_const _) fun ω ↦
            (sum_budgetActiveIndicator_mul_le (fun v ↦ hY0 v _ ω) (fun v ↦ hY1 v _ ω) hnQ).2
      _ = (Q : ℝ) + 1 - (n : ℝ) := by simp [integral_const]
  · rw [integral_undef hInt]; have hle : (n : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast hnQ
    linarith

end HistoryValue

/-- A sequential policy `π_opt` is optimal over a policy class `Pol` with respect to `V` if
`π_opt ∈ Pol` and `V n h π ≤ V n h π_opt` for every `π ∈ Pol`, stage `n`, and history `h`. -/
@[expose] def IsOptimalSequentialPolicy (V : ∀ n, H n → (∀ v, H v → A) → ℝ)
    (Pol : Set (∀ v, H v → A)) (π_opt : ∀ v, H v → A) : Prop :=
  π_opt ∈ Pol ∧ ∀ π ∈ Pol, ∀ n h, V n h π ≤ V n h π_opt

/-- Definitional equality for `ProbabilityTheory.IsOptimalSequentialPolicy`. -/
theorem isOptimalSequentialPolicy_def (V : ∀ n, H n → (∀ v, H v → A) → ℝ)
    (Pol : Set (∀ v, H v → A)) :
    IsOptimalSequentialPolicy V Pol =
      fun π_opt ↦ π_opt ∈ Pol ∧ ∀ π ∈ Pol, ∀ n h, V n h π ≤ V n h π_opt := rfl

/-- Characterization of `ProbabilityTheory.IsOptimalSequentialPolicy`. -/
@[simp] theorem isOptimalSequentialPolicy_iff (V : ∀ n, H n → (∀ v, H v → A) → ℝ)
    (Pol : Set (∀ v, H v → A)) (π_opt : ∀ v, H v → A) :
    IsOptimalSequentialPolicy V Pol π_opt ↔
      π_opt ∈ Pol ∧ ∀ π ∈ Pol, ∀ n h, V n h π ≤ V n h π_opt := Iff.rfl

/-- General plug-in policy regret bound with uniform approximation margin `M`:
if `π_opt` maximizes `V` and `π_hat` maximizes `V_hat` over `Pol`, then
`0 ≤ V π_opt - V π_hat ≤ 2 * M`. -/
theorem plugin_regret_le_two_mul {α : Type*} {V V_hat : α → ℝ} {Pol : Set α}
    {π_opt π_hat : α} {M : ℝ}
    (hopt_mem : π_opt ∈ Pol) (hopt : ∀ π ∈ Pol, V π ≤ V π_opt)
    (hhat_mem : π_hat ∈ Pol) (hhat : ∀ π ∈ Pol, V_hat π ≤ V_hat π_hat)
    (hM : ∀ π ∈ Pol, |V π - V_hat π| ≤ M) :
    0 ≤ V π_opt - V π_hat ∧ V π_opt - V π_hat ≤ 2 * M := by
  have h1 := hopt π_hat hhat_mem; have h2 := hhat π_opt hopt_mem
  have h3 : V π_opt - V_hat π_opt ≤ M := (le_abs_self _).trans (hM π_opt hopt_mem)
  have h4 : V_hat π_hat - V π_hat ≤ M := by
    linarith [neg_le_abs (V π_hat - V_hat π_hat), hM π_hat hhat_mem]
  exact ⟨by linarith, by linarith⟩

/-- General plug-in policy regret bound in supremum form:
`0 ≤ V π_opt - V π_hat ≤ 2 * sSup {r | ∃ π ∈ Pol, r = |V π - V_hat π|}`. -/
theorem plugin_regret_le_two_sup {α : Type*} {V V_hat : α → ℝ} {Pol : Set α} {π_opt π_hat : α}
    (hopt_mem : π_opt ∈ Pol) (hopt : ∀ π ∈ Pol, V π ≤ V π_opt)
    (hhat_mem : π_hat ∈ Pol) (hhat : ∀ π ∈ Pol, V_hat π ≤ V_hat π_hat)
    (hBdd : ∃ M, ∀ π ∈ Pol, |V π - V_hat π| ≤ M) :
    0 ≤ V π_opt - V π_hat ∧
    V π_opt - V π_hat ≤ 2 * sSup {r : ℝ | ∃ π ∈ Pol, r = |V π - V_hat π|} := by
  rcases hBdd with ⟨M, hM⟩
  have hBddAbove : BddAbove {r : ℝ | ∃ π ∈ Pol, r = |V π - V_hat π|} :=
    ⟨M, by rintro r ⟨π, hπ, rfl⟩; exact hM π hπ⟩
  exact plugin_regret_le_two_mul hopt_mem hopt hhat_mem hhat fun π hπ ↦
    le_csSup hBddAbove ⟨π, hπ, rfl⟩

/-- Plug-in regret bound specialized to `IsOptimalSequentialPolicy` with uniform margin `M`. -/
theorem IsOptimalSequentialPolicy.plugin_regret_le_two_mul
    {V V_hat : ∀ n, H n → (∀ v, H v → A) → ℝ} {Pol : Set (∀ v, H v → A)} {π_opt π_hat}
    (hopt : IsOptimalSequentialPolicy V Pol π_opt)
    (hhat : IsOptimalSequentialPolicy V_hat Pol π_hat)
    {n : ℕ} {h : H n} {M : ℝ} (hM : ∀ π ∈ Pol, |V n h π - V_hat n h π| ≤ M) :
    0 ≤ V n h π_opt - V n h π_hat ∧ V n h π_opt - V n h π_hat ≤ 2 * M :=
  ProbabilityTheory.plugin_regret_le_two_mul
    hopt.1 (fun π hπ ↦ hopt.2 π hπ n h) hhat.1 (fun π hπ ↦ hhat.2 π hπ n h) hM

/-- Plug-in regret bound specialized to `IsOptimalSequentialPolicy` in supremum form. -/
theorem IsOptimalSequentialPolicy.plugin_regret_le_two_sup
    {V V_hat : ∀ n, H n → (∀ v, H v → A) → ℝ} {Pol : Set (∀ v, H v → A)} {π_opt π_hat}
    (hopt : IsOptimalSequentialPolicy V Pol π_opt)
    (hhat : IsOptimalSequentialPolicy V_hat Pol π_hat)
    {n : ℕ} {h : H n} (hBdd : ∃ M, ∀ π ∈ Pol, |V n h π - V_hat n h π| ≤ M) :
    0 ≤ V n h π_opt - V n h π_hat ∧
    V n h π_opt - V n h π_hat ≤ 2 * sSup {r : ℝ | ∃ π ∈ Pol, r = |V n h π - V_hat n h π|} :=
  ProbabilityTheory.plugin_regret_le_two_sup
    hopt.1 (fun π hπ ↦ hopt.2 π hπ n h) hhat.1 (fun π hπ ↦ hhat.2 π hπ n h) hBdd

end BudgetAndValue

/-! ### Sequential Causal Identification Assumptions and Consistency -/

section Identification

variable {Ω A : Type*} {H : ℕ → Type*}

section PotentialSigma

variable [∀ v, MeasurableSpace (H v)]

/-- The σ-algebra on `Ω` generated by all potential histories, outcomes, and costs across
every stage `v : ℕ` and every finite treatment prefix. -/
@[expose, instance_reducible]
def potentialOutcomeSigma (S : SequentialPotentialOutcomes Ω H A) : MeasurableSpace Ω :=
  ⨆ v : ℕ,
    (⨆ a_bar : Fin v → A, MeasurableSpace.comap (S.potHistory v a_bar) inferInstance) ⊔
    (⨆ a_bar : Fin (v + 1) → A, MeasurableSpace.comap (S.potOutcome v a_bar) inferInstance) ⊔
    (⨆ a_bar : Fin (v + 1) → A, MeasurableSpace.comap (S.potCost v a_bar) inferInstance)

/-- Definitional equality for `ProbabilityTheory.potentialOutcomeSigma`. -/
theorem potentialOutcomeSigma_def (S : SequentialPotentialOutcomes Ω H A) :
    potentialOutcomeSigma S = ⨆ v : ℕ,
      (⨆ a_bar : Fin v → A, MeasurableSpace.comap (S.potHistory v a_bar) inferInstance) ⊔
      (⨆ a_bar : Fin (v + 1) → A, MeasurableSpace.comap (S.potOutcome v a_bar) inferInstance) ⊔
      (⨆ a_bar : Fin (v + 1) → A, MeasurableSpace.comap (S.potCost v a_bar) inferInstance) := rfl

/-- Every potential-history pullback σ-algebra is contained in `potentialOutcomeSigma S`. -/
theorem comap_potHistory_le_potentialOutcomeSigma
    (S : SequentialPotentialOutcomes Ω H A) (v : ℕ) (a_bar : Fin v → A) :
    MeasurableSpace.comap (S.potHistory v a_bar) inferInstance ≤ potentialOutcomeSigma S :=
  le_iSup_of_le v (le_sup_of_le_left (le_sup_of_le_left (le_iSup_of_le a_bar le_rfl)))

/-- Every potential-outcome pullback σ-algebra is contained in `potentialOutcomeSigma S`. -/
theorem comap_potOutcome_le_potentialOutcomeSigma
    (S : SequentialPotentialOutcomes Ω H A) (v : ℕ) (a_bar : Fin (v + 1) → A) :
    MeasurableSpace.comap (S.potOutcome v a_bar) inferInstance ≤ potentialOutcomeSigma S :=
  le_iSup_of_le v (le_sup_of_le_left (le_sup_of_le_right (le_iSup_of_le a_bar le_rfl)))

/-- Every potential-cost pullback σ-algebra is contained in `potentialOutcomeSigma S`. -/
theorem comap_potCost_le_potentialOutcomeSigma
    (S : SequentialPotentialOutcomes Ω H A) (v : ℕ) (a_bar : Fin (v + 1) → A) :
    MeasurableSpace.comap (S.potCost v a_bar) inferInstance ≤ potentialOutcomeSigma S :=
  le_iSup_of_le v (le_sup_of_le_right (le_iSup_of_le a_bar le_rfl))

/-- Upper bound for `potentialOutcomeSigma S` when all potential components are `m`-measurable. -/
theorem potentialOutcomeSigma_le {m : MeasurableSpace Ω} {S : SequentialPotentialOutcomes Ω H A}
    (hH : ∀ v a_bar, MeasurableSpace.comap (S.potHistory v a_bar) inferInstance ≤ m)
    (hY : ∀ v a_bar, MeasurableSpace.comap (S.potOutcome v a_bar) inferInstance ≤ m)
    (hC : ∀ v a_bar, MeasurableSpace.comap (S.potCost v a_bar) inferInstance ≤ m) :
    potentialOutcomeSigma S ≤ m :=
  iSup_le fun v ↦ sup_le (sup_le (iSup_le (hH v)) (iSup_le (hY v))) (iSup_le (hC v))

end PotentialSigma

section StrongIgnorability

variable [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [∀ v, MeasurableSpace (H v)] [MeasurableSpace A]
  (S : SequentialPotentialOutcomes Ω H A) (H_obs : ∀ v, Ω → H v) (A_obs : ℕ → Ω → A)
  (hmH : ∀ v, MeasurableSpace.comap (H_obs v) inferInstance ≤ mΩ)
  (P : Measure Ω) [IsFiniteMeasure P]

/-- Sequential strong ignorability: at every stage `v : ℕ`, `potentialOutcomeSigma S` is
conditionally independent of `A_obs v` given `H_obs v` under `P`. -/
@[expose] def IsSequentialStronglyIgnorable : Prop :=
  ∀ v, CondIndep (MeasurableSpace.comap (H_obs v) inferInstance) (potentialOutcomeSigma S)
    (MeasurableSpace.comap (A_obs v) inferInstance) (hmH v) P

/-- Definitional equality for `ProbabilityTheory.IsSequentialStronglyIgnorable`. -/
theorem isSequentialStronglyIgnorable_def :
    IsSequentialStronglyIgnorable S H_obs A_obs hmH P =
      ∀ v, CondIndep (MeasurableSpace.comap (H_obs v) inferInstance) (potentialOutcomeSigma S)
        (MeasurableSpace.comap (A_obs v) inferInstance) (hmH v) P := rfl

/-- Characterization of `ProbabilityTheory.IsSequentialStronglyIgnorable`. -/
@[simp] theorem isSequentialStronglyIgnorable_iff :
    IsSequentialStronglyIgnorable S H_obs A_obs hmH P ↔
      ∀ v, CondIndep (MeasurableSpace.comap (H_obs v) inferInstance) (potentialOutcomeSigma S)
        (MeasurableSpace.comap (A_obs v) inferInstance) (hmH v) P := Iff.rfl

end StrongIgnorability

section ConsistencyAndPositivity

variable (S : SequentialPotentialOutcomes Ω H A)
  (H_obs : ∀ v, Ω → H v) (A_obs : ℕ → Ω → A) (Y_obs C_obs : ℕ → Ω → ℝ)

/-- Sequential consistency: at every stage `v : ℕ` and `ω : Ω`, observed history, outcome,
and cost agree with the potential outcomes at the observed action prefix. -/
@[expose] def IsSequentialConsistent : Prop :=
  ∀ v ω, H_obs v ω = S.potHistory v (obsActionPrefix A_obs v ω) ω ∧
    Y_obs v ω = S.potOutcome v (obsActionPrefix A_obs (v + 1) ω) ω ∧
    C_obs v ω = S.potCost v (obsActionPrefix A_obs (v + 1) ω) ω

/-- Definitional equality for `ProbabilityTheory.IsSequentialConsistent`. -/
theorem isSequentialConsistent_def :
    IsSequentialConsistent S H_obs A_obs Y_obs C_obs =
      ∀ v ω, H_obs v ω = S.potHistory v (obsActionPrefix A_obs v ω) ω ∧
        Y_obs v ω = S.potOutcome v (obsActionPrefix A_obs (v + 1) ω) ω ∧
        C_obs v ω = S.potCost v (obsActionPrefix A_obs (v + 1) ω) ω := rfl

/-- Characterization of `ProbabilityTheory.IsSequentialConsistent`. -/
@[simp] theorem isSequentialConsistent_iff :
    IsSequentialConsistent S H_obs A_obs Y_obs C_obs ↔
      ∀ v ω, H_obs v ω = S.potHistory v (obsActionPrefix A_obs v ω) ω ∧
        Y_obs v ω = S.potOutcome v (obsActionPrefix A_obs (v + 1) ω) ω ∧
        C_obs v ω = S.potCost v (obsActionPrefix A_obs (v + 1) ω) ω := Iff.rfl

end ConsistencyAndPositivity

section Positivity

variable [∀ v, MeasurableSpace (H v)] [MeasurableSpace A]
  (feasible : ∀ v, H v → Set A) (π_obs : ∀ v, Kernel (H v) A)

/-- Sequential positivity: every feasible action `a ∈ feasible v h` receives strictly positive
mass under the observational treatment kernel `π_obs v h`. -/
@[expose] def IsSequentialPositive : Prop :=
  ∀ v (h : H v) (a : A), a ∈ feasible v h → ∃ ε : ℝ, 0 < ε ∧ ε ≤ (π_obs v h).real {a}

/-- Definitional equality for `ProbabilityTheory.IsSequentialPositive`. -/
theorem isSequentialPositive_def : IsSequentialPositive feasible π_obs =
    ∀ v (h : H v) (a : A), a ∈ feasible v h → ∃ ε : ℝ, 0 < ε ∧ ε ≤ (π_obs v h).real {a} := rfl

/-- Characterization of `ProbabilityTheory.IsSequentialPositive`. -/
@[simp] theorem isSequentialPositive_iff : IsSequentialPositive feasible π_obs ↔
    ∀ v (h : H v) (a : A), a ∈ feasible v h → ∃ ε : ℝ, 0 < ε ∧ ε ≤ (π_obs v h).real {a} := Iff.rfl

end Positivity

private theorem obsActionPrefix_and_history_eq_induced
    {S : SequentialPotentialOutcomes Ω H A} {H_obs : ∀ v, Ω → H v} {A_obs : ℕ → Ω → A}
    {Y_obs C_obs : ℕ → Ω → ℝ} {π : ∀ v, H v → A}
    (hCons : IsSequentialConsistent S H_obs A_obs Y_obs C_obs) (v : ℕ) (ω : Ω)
    (hfollow : ∀ k < v, A_obs k ω = π k (H_obs k ω)) :
    obsActionPrefix A_obs v ω = inducedActionPrefix S π v ω ∧
    H_obs v ω = inducedHistory S π v ω := by
  induction v with
  | zero =>
    have h0 := (hCons 0 ω).1; rw [obsActionPrefix_zero] at h0; exact ⟨Subsingleton.elim _ _, h0⟩
  | succ v ih =>
    obtain ⟨hpref, hhist⟩ := ih fun k hk ↦ hfollow k (Nat.lt_succ_of_lt hk)
    have hact : A_obs v ω = π v (inducedHistory S π v ω) := by
      rw [← hhist]; exact hfollow v (Nat.lt_succ_self v)
    have hpref' : obsActionPrefix A_obs (v + 1) ω = inducedActionPrefix S π (v + 1) ω := by
      rw [obsActionPrefix_succ, hpref, hact, inducedActionPrefix_succ]
    have hH := (hCons (v + 1) ω).1; rw [hpref'] at hH; exact ⟨hpref', hH⟩

/-- Consistency trajectory theorem: under `IsSequentialConsistent`, agreement of observed
actions with policy `π` prior to stage `v` forces observed action prefixes and histories at `v`
to match the policy-induced ones; agreement at stage `v` further equates outcomes and costs. -/
theorem obs_eq_induced_of_followPolicy
    {S : SequentialPotentialOutcomes Ω H A} {H_obs : ∀ v, Ω → H v} {A_obs : ℕ → Ω → A}
    {Y_obs C_obs : ℕ → Ω → ℝ} {π : ∀ v, H v → A}
    (hCons : IsSequentialConsistent S H_obs A_obs Y_obs C_obs) {v : ℕ} {ω : Ω}
    (hfollow : ∀ k < v, A_obs k ω = π k (H_obs k ω)) :
    obsActionPrefix A_obs v ω = inducedActionPrefix S π v ω ∧
    H_obs v ω = inducedHistory S π v ω ∧
    (A_obs v ω = π v (H_obs v ω) →
      Y_obs v ω = inducedOutcome S π v ω ∧ C_obs v ω = inducedCost S π v ω) := by
  obtain ⟨hpref, hhist⟩ := obsActionPrefix_and_history_eq_induced hCons v ω hfollow
  refine ⟨hpref, hhist, fun hv ↦ ?_⟩
  have hpref1 : obsActionPrefix A_obs (v + 1) ω = inducedActionPrefix S π (v + 1) ω := by
    rw [obsActionPrefix_succ, hpref, hv, hhist, inducedActionPrefix_succ]
  obtain ⟨_, hY, hC⟩ := hCons v ω; rw [hpref1] at hY hC; exact ⟨hY, hC⟩

end Identification

/-! ### Joint Nontrivial Non-Vacuity Witness -/

section NonVacuity

open Filter
open scoped ENNReal

private abbrev WitnessΩ := Bool × (Bool × Bool)

private def unifBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBool := ⟨by
  have huniv : (Set.univ : Set Bool).encard = 2 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl
  rw [unifBool, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private theorem unifBool_singleton (b : Bool) : unifBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [unifBool, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem unifBool_real_singleton (b : Bool) : unifBool.real {b} = 1 / 2 := by
  rw [measureReal_def, unifBool_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div]

private theorem comap_comp_snd_le {β : Type*} [MeasurableSpace β] (g : Bool × Bool → β) :
    MeasurableSpace.comap (g ∘ Prod.snd : WitnessΩ → β) inferInstance ≤
      MeasurableSpace.comap (Prod.snd : WitnessΩ → Bool × Bool) inferInstance := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le

private theorem condIndep_of_indep_of_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m' m₁ m₂ : MeasurableSpace Ω}
    (hm' : m' ≤ m₁) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ) :
    CondIndep m' m₁ m₂ (hm'.trans hm₁) μ := by
  rw [condIndep_iff m' m₁ m₂ (hm'.trans hm₁) hm₁ hm₂ μ]; intro t₁ t₂ ht₁ ht₂
  have ht₁Ω : MeasurableSet[mΩ] t₁ := hm₁ _ ht₁
  have ht₂Ω : MeasurableSet[mΩ] t₂ := hm₂ _ ht₂
  let f₁ : Ω → ℝ := t₁.indicator fun _ ↦ (1 : ℝ)
  let f₂ : Ω → ℝ := t₂.indicator fun _ ↦ (1 : ℝ)
  have hind_f {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hi : Indep m m₂ μ) :
      μ[f₂ | m] =ᵐ[μ] fun _ ↦ μ.real t₂ := by
    filter_upwards [condExp_indep_eq hm₂ hm
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator ht₂) hi.symm] with ω hω
    simpa [f₂, integral_indicator_const (1 : ℝ) ht₂Ω] using hω
  have hmul : (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) = f₁ * f₂ := by
    ext ω; by_cases h1 : ω ∈ t₁ <;> by_cases h2 : ω ∈ t₂ <;> simp [f₁, f₂, h1, h2]
  have hpull : μ[f₁ * f₂ | m₁] =ᵐ[μ] f₁ * μ[f₂ | m₁] :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator ht₁)
      (hmul ▸ (integrable_const (1 : ℝ)).indicator (ht₁Ω.inter ht₂Ω))
      ((integrable_const (1 : ℝ)).indicator ht₂Ω)
  have hstep1 : μ[f₁ * f₂ | m₁] =ᵐ[μ] (μ.real t₂) • f₁ := by
    filter_upwards [hpull, hind_f hm₁ hind] with ω h1 h2
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_comm]
  have htower :
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ] μ[μ[f₁ * f₂ | m₁] | m'] := by
    rw [hmul]; exact (condExp_condExp_of_le hm' hm₁).symm
  filter_upwards [htower, condExp_congr_ae hstep1, condExp_smul (μ.real t₂) f₁ m',
    hind_f (hm'.trans hm₁) (indep_of_indep_of_le_left hind hm')] with ω ht hs2 hs3 h2
  rw [ht, hs2, hs3]; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, h2, mul_comm]

private def witnessMeasure : Measure WitnessΩ := unifBool.prod (unifBool.prod unifBool)

private instance instIsProbabilityMeasureWitness : IsProbabilityMeasure witnessMeasure := by
  unfold witnessMeasure; infer_instance

private def witnessCondKernel : Kernel Bool WitnessΩ :=
  Kernel.ofFunOfCountable fun h : Bool ↦ unifBool.prod ((Measure.dirac h).prod unifBool)

private instance instIsMarkovKernelWitnessCond : IsMarkovKernel witnessCondKernel := ⟨fun h ↦ by
  change IsProbabilityMeasure (unifBool.prod ((Measure.dirac h).prod unifBool)); infer_instance⟩

private theorem witnessMeasure_singleton (ω : WitnessΩ) :
    witnessMeasure {ω} = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by
  rcases ω with ⟨a, h, u⟩
  rw [witnessMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod, unifBool_singleton,
    unifBool_singleton, unifBool_singleton]

private theorem witnessMeasure_map_history :
    witnessMeasure.map (fun ω : WitnessΩ ↦ ω.2.1) = unifBool := by
  have hm : Measurable (fun ω : WitnessΩ ↦ ω.2.1) := measurable_fst.comp measurable_snd
  refine Measure.ext_of_singleton fun h ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton h)]
  have hpre : (fun ω : WitnessΩ ↦ ω.2.1) ⁻¹' {h} =
      (Set.univ : Set Bool) ×ˢ (({h} : Set Bool) ×ˢ (Set.univ : Set Bool)) := by
    ext ⟨a, h', u⟩; simp
  rw [hpre, witnessMeasure, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]

private theorem witnessCondKernel_disint :
    (witnessMeasure.map (fun ω : WitnessΩ ↦ ω.2.1)).compProd witnessCondKernel =
      witnessMeasure.map (fun ω : WitnessΩ ↦ (ω.2.1, ω)) := by
  have hm : Measurable (fun ω : WitnessΩ ↦ (ω.2.1, ω)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_id
  rw [witnessMeasure_map_history]
  refine Measure.ext_of_singleton fun ⟨h, ω⟩ ↦ ?_
  rw [Measure.compProd_apply (measurableSet_singleton (h, ω)),
    Measure.map_apply hm (measurableSet_singleton (h, ω)), lintegral_fintype]
  have hpreL : ∀ h' : Bool, Prod.mk h' ⁻¹' ({(h, ω)} : Set (Bool × WitnessΩ)) =
      if h' = h then {ω} else ∅ := fun h' ↦ by
    ext ω'; by_cases hh : h' = h <;> simp [hh]
  have hpreR : (fun ω' : WitnessΩ ↦ (ω'.2.1, ω')) ⁻¹' ({(h, ω)} : Set (Bool × WitnessΩ)) =
      if ω.2.1 = h then {ω} else ∅ := by
    ext ω'
    by_cases hh : ω.2.1 = h
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, hh, ↓reduceIte]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ hh, h'⟩⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, hh, ↓reduceIte,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; exact hh (h2 ▸ h1)
  simp only [hpreL, hpreR]
  rw [Finset.sum_eq_single h (fun b _ hb ↦ by simp [hb])
    (fun hmem ↦ absurd (Finset.mem_univ h) hmem)]
  simp only [↓reduceIte, unifBool_singleton]
  rcases ω with ⟨a, h₀, u⟩
  change (unifBool.prod ((Measure.dirac h).prod unifBool)) {(a, (h₀, u))} * (2 : ℝ≥0∞)⁻¹ =
    witnessMeasure (if h₀ = h then {(a, (h₀, u))} else ∅)
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, ← Set.singleton_prod_singleton,
    Measure.prod_prod, unifBool_singleton, unifBool_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton h₀)]
  by_cases hh : h₀ = h
  · subst hh
    simp [witnessMeasure_singleton, mul_comm]
  · have hne : h ∉ ({h₀} : Set Bool) := by simp [Ne.symm hh]
    simp [hh, hne]

private theorem witnessActionKernel_disint :
    (witnessMeasure.map (fun ω : WitnessΩ ↦ ω.2.1)).compProd (Kernel.const Bool unifBool) =
      witnessMeasure.map (fun ω : WitnessΩ ↦ (ω.2.1, ω.1)) := by
  have hm : Measurable (fun ω : WitnessΩ ↦ (ω.2.1, ω.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  rw [witnessMeasure_map_history, Measure.compProd_const]
  refine Measure.ext_of_singleton fun ⟨h, a⟩ ↦ ?_
  have hpre : (fun ω : WitnessΩ ↦ (ω.2.1, ω.1)) ⁻¹' ({(h, a)} : Set (Bool × Bool)) =
      ({a} : Set Bool) ×ˢ (({h} : Set Bool) ×ˢ (Set.univ : Set Bool)) := by
    ext ⟨a', h', u'⟩; simp [and_comm]
  rw [Measure.map_apply hm (measurableSet_singleton (h, a)), hpre,
    ← Set.singleton_prod_singleton, Measure.prod_prod, witnessMeasure, Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, mul_comm]

private def witnessModel : SequentialPotentialOutcomes WitnessΩ (fun _ ↦ Bool) Bool where
  potHistory _ _ ω := ω.2.1
  potOutcome v a_bar ω := (if ω.2.1 then (1 / 4 : ℝ) else 0) +
    (if ω.2.2 then (1 / 4 : ℝ) else 0) + (if a_bar (Fin.last v) then (1 / 2 : ℝ) else 0)
  potCost v a_bar _ := if a_bar (Fin.last v) then (1 / 2 : ℝ) else (2 / 5 : ℝ)

private theorem witnessModel_budgetActive_eq (π : ∀ _ : ℕ, Bool → Bool) (v : ℕ) (ω : WitnessΩ) :
    budgetActiveIndicator (inducedCost witnessModel π) 1 v ω = if v ≤ 2 then 1 else 0 := by
  rw [budgetActiveIndicator_apply]
  by_cases hv : v ≤ 2
  · have hsum : ∑ k ∈ Finset.range v, inducedCost witnessModel π k ω ≤ 1 := calc
      ∑ k ∈ Finset.range v, inducedCost witnessModel π k ω
          ≤ ∑ _k ∈ Finset.range v, (1 / 2 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            simp only [inducedCost_apply, witnessModel]; split_ifs <;> norm_num
      _ = (v : ℝ) * (1 / 2 : ℝ) := by simp
      _ ≤ 1 := by have hv' : (v : ℝ) ≤ 2 := Nat.cast_le.mpr hv; linarith
    simp only [hv, hsum, ↓reduceIte]
  · have hv3 : 3 ≤ v := by omega
    have hsum : ¬ (∑ k ∈ Finset.range v, inducedCost witnessModel π k ω ≤ 1) := by
      have hge : (6 / 5 : ℝ) ≤ ∑ k ∈ Finset.range v, inducedCost witnessModel π k ω := calc
        (6 / 5 : ℝ) = (3 : ℝ) * (2 / 5 : ℝ) := by norm_num
        _ ≤ (v : ℝ) * (2 / 5 : ℝ) := by
          have : (3 : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hv3; linarith
        _ = ∑ _k ∈ Finset.range v, (2 / 5 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range v, inducedCost witnessModel π k ω :=
          Finset.sum_le_sum fun k _ ↦ by
            simp only [inducedCost_apply, witnessModel]; split_ifs <;> norm_num
      linarith
    simp only [hv, hsum, ↓reduceIte]

private theorem witnessModel_stronglyIgnorable (A_obs : ℕ → WitnessΩ → Bool)
    (hA_eq : A_obs = fun _ ω ↦ ω.1) :
    IsSequentialStronglyIgnorable witnessModel (fun _ ω ↦ ω.2.1) A_obs
      (fun _ ↦ (measurable_fst.comp measurable_snd).comap_le) witnessMeasure := by
  subst hA_eq
  intro _
  have hS_le : potentialOutcomeSigma witnessModel ≤
      MeasurableSpace.comap (Prod.snd : WitnessΩ → Bool × Bool) inferInstance :=
    potentialOutcomeSigma_le (fun _ _ ↦ comap_comp_snd_le Prod.fst)
      (fun w a_bar ↦ comap_comp_snd_le fun p ↦ (if p.1 then (1 / 4 : ℝ) else 0) +
        (if p.2 then (1 / 4 : ℝ) else 0) + (if a_bar (Fin.last w) then (1 / 2 : ℝ) else 0))
      (fun w a_bar ↦ comap_comp_snd_le fun _ ↦
        if a_bar (Fin.last w) then (1 / 2 : ℝ) else (2 / 5 : ℝ))
  have hind : Indep (MeasurableSpace.comap (Prod.snd : WitnessΩ → Bool × Bool) inferInstance)
      (MeasurableSpace.comap (Prod.fst : WitnessΩ → Bool) inferInstance) witnessMeasure :=
    (indepFun_prod (μ := unifBool) (ν := unifBool.prod unifBool)
      measurable_id measurable_id).symm
  exact condIndep_of_condIndep_of_le_left (condIndep_of_indep_of_le (comap_comp_snd_le Prod.fst)
    measurable_snd.comap_le measurable_fst.comap_le hind) hS_le

/-- Joint nontrivial non-vacuity witness for sequential causal identification and
budget-constrained dynamic treatment regimes on `Ω = Bool × (Bool × Bool)`: regular conditional
disintegrations of `P` for `κ` and `π_obs`, sequential strong ignorability, consistency,
positivity, `[0, 1]` outcome bounds, nonnegative costs, an optimal policy with strict value
dominance over a competitor, uniform budget stopping bound `≤ Q`, and exact exhaustion
`budgetStoppingTime = 3 = Q` hold simultaneously. -/
theorem exists_sequentialIdentification_nontrivial :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℕ → Type) (_ : ∀ v, MeasurableSpace (H v)) (_ : ∀ v, Nontrivial (H v))
      (A : Type) (_ : MeasurableSpace A) (_ : Nontrivial A)
      (feasible : ∀ v, H v → Set A) (S : SequentialPotentialOutcomes Ω H A)
      (H_obs : ∀ v, Ω → H v) (A_obs : ℕ → Ω → A) (Y_obs C_obs : ℕ → Ω → ℝ)
      (hmH : ∀ v, MeasurableSpace.comap (H_obs v) inferInstance ≤ mΩ)
      (π_obs : ∀ v, Kernel (H v) A) (_ : ∀ v, IsMarkovKernel (π_obs v))
      (κ : ∀ n, Kernel (H n) Ω) (_ : ∀ n, IsMarkovKernel (κ n))
      (D : ℝ) (Q : ℕ) (π_opt π_alt : ∀ v, H v → A),
      0 < D ∧
      (∀ v h, (feasible v h).Nonempty) ∧
      (∀ n, (P.map (H_obs n)).compProd (κ n) = P.map (fun ω ↦ (H_obs n ω, ω))) ∧
      (∀ v, (P.map (H_obs v)).compProd (π_obs v) = P.map (fun ω ↦ (H_obs v ω, A_obs v ω))) ∧
      IsSequentialStronglyIgnorable S H_obs A_obs hmH P ∧
      IsSequentialConsistent S H_obs A_obs Y_obs C_obs ∧
      IsSequentialPositive feasible π_obs ∧
      (∀ v a_bar ω, 0 ≤ S.potOutcome v a_bar ω ∧ S.potOutcome v a_bar ω ≤ 1) ∧
      (∀ v a_bar ω, 0 ≤ S.potCost v a_bar ω) ∧
      IsOptimalSequentialPolicy (historyValueFn S κ D Q)
        {π | ∀ v h, π v h ∈ feasible v h} π_opt ∧
      (∀ v h, π_alt v h ∈ feasible v h) ∧
      (∃ h₀ : H 0, historyValueFn S κ D Q 0 h₀ π_alt < historyValueFn S κ D Q 0 h₀ π_opt) ∧
      (∀ π (ω : Ω), budgetStoppingTime (inducedCost S π) D ω ≤ Q) ∧
      (∀ ω : Ω, budgetStoppingTime (inducedCost S π_opt) D ω = 3 ∧ Q = 3) := by
  let A_obs : ℕ → WitnessΩ → Bool := fun _ ω ↦ ω.1
  let π_opt : ∀ _ : ℕ, Bool → Bool := fun _ _ ↦ true
  let π_alt : ∀ _ : ℕ, Bool → Bool := fun _ _ ↦ false
  refine ⟨WitnessΩ, inferInstance, inferInstance, inferInstance, witnessMeasure, inferInstance,
    (fun _ ↦ Bool), (fun _ ↦ inferInstance), (fun _ ↦ inferInstance), Bool, inferInstance,
    inferInstance, (fun _ _ ↦ Set.univ), witnessModel, (fun _ ω ↦ ω.2.1), A_obs,
    (fun v ω ↦ witnessModel.potOutcome v (obsActionPrefix A_obs (v + 1) ω) ω),
    (fun v ω ↦ witnessModel.potCost v (obsActionPrefix A_obs (v + 1) ω) ω),
    (fun _ ↦ (measurable_fst.comp measurable_snd).comap_le),
    (fun _ ↦ Kernel.const Bool unifBool), (fun _ ↦ inferInstance),
    (fun _ ↦ witnessCondKernel), (fun _ ↦ inferInstance), 1, 3, π_opt, π_alt,
    by norm_num, (fun _ _ ↦ ⟨true, Set.mem_univ _⟩),
    (fun _ ↦ witnessCondKernel_disint), (fun _ ↦ witnessActionKernel_disint),
    ?_, ?_, ?_, ?_, ?_, ?_, (fun _ _ ↦ Set.mem_univ _), ?_, ?_, ?_⟩
  · -- Step 1: Verify sequential strong ignorability from independence of `Prod.fst` and `Prod.snd`.
    exact witnessModel_stronglyIgnorable A_obs rfl
  · -- Step 2: Verify sequential consistency and positivity.
    exact fun _ _ ↦ ⟨rfl, rfl, rfl⟩
  · exact fun _ _ _ _ ↦ ⟨1 / 2, by norm_num, by
      simp only [Kernel.const_apply, unifBool_real_singleton, le_rfl]⟩
  · intro _ _ _; simp only [witnessModel]; split_ifs <;> constructor <;> norm_num
  · intro _ _ _; simp only [witnessModel]; split_ifs <;> norm_num
  · -- Step 3: Establish policy optimality of constant `true` (`π_opt`) and strict dominance.
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun π _ n h ↦ integral_mono Integrable.of_finite
      Integrable.of_finite fun ω ↦ Finset.sum_le_sum fun v _ ↦ ?_⟩
    rw [witnessModel_budgetActive_eq π v ω, witnessModel_budgetActive_eq π_opt v ω]
    split_ifs with hv
    · simp only [one_mul, inducedOutcome_apply, inducedActionPrefix_succ_last,
        inducedAction_apply, witnessModel, π_opt]; split_ifs <;> norm_num
    · simp
  · refine ⟨false, ?_⟩
    let g : (∀ _ : ℕ, Bool → Bool) → WitnessΩ → ℝ := fun π ω ↦ ∑ v ∈ Finset.Icc 0 3,
      budgetActiveIndicator (inducedCost witnessModel π) 1 v ω * inducedOutcome witnessModel π v ω
    have hdiff : ∀ ω, g π_alt ω + 3 / 2 = g π_opt ω := fun ω ↦ by
      have hIcc : Finset.Icc 0 3 = {0, 1, 2, 3} := by decide
      dsimp only [g]
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true, witnessModel_budgetActive_eq]
      simp only [inducedOutcome_apply, inducedActionPrefix_succ_last,
        inducedAction_apply, witnessModel, π_alt, π_opt, Bool.false_eq_true, ↓reduceIte]
      norm_num; ring
    have hint : ∫ ω, g π_opt ω ∂(witnessCondKernel false) =
        (∫ ω, g π_alt ω ∂(witnessCondKernel false)) + 3 / 2 := by
      rw [integral_congr_ae (Eventually.of_forall fun ω ↦ (hdiff ω).symm),
        integral_add Integrable.of_finite (integrable_const (3 / 2 : ℝ))]; simp [integral_const]
    change ∫ ω, g π_alt ω ∂(witnessCondKernel false) < ∫ ω, g π_opt ω ∂(witnessCondKernel false)
    linarith
  · -- Step 4: Verify uniform budget stopping upper bound `≤ 3` and exact exhaustion `= 3`.
    intro π ω
    rw [budgetStoppingTime_apply]
    refine Nat.sInf_le ?_
    calc (1 : ℝ) < (3 : ℝ) * (2 / 5 : ℝ) := by norm_num
      _ = ∑ _k ∈ Finset.range 3, (2 / 5 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range 3, inducedCost witnessModel π k ω := Finset.sum_le_sum fun k _ ↦ by
          simp only [inducedCost_apply, witnessModel]; split_ifs <;> norm_num
  · intro ω; refine ⟨?_, rfl⟩; rw [budgetStoppingTime_apply]
    have hcost : ∀ k, inducedCost witnessModel π_opt k ω = (1 / 2 : ℝ) := fun k ↦ by
      simp [inducedCost_apply, witnessModel, π_opt]
    have hset : {g : ℕ | (1 : ℝ) < ∑ k ∈ Finset.range g, inducedCost witnessModel π_opt k ω} =
        {g : ℕ | 3 ≤ g} := by
      ext g; simp only [Set.mem_ofPred_eq, hcost, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, fun h ↦ ?_⟩
      · have hg : (g : ℝ) ≤ 2 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt))
        linarith
      · have hg : (3 : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr h; linarith
    rw [hset]; exact csInf_Ici

end NonVacuity

end ProbabilityTheory

end

end
