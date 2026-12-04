module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Action-Values, Visitation, and Policy Gradient

Action-value and advantage functions, discounted state visitation distributions, the
Kakade–Langford performance difference lemma, and the differentiable policy gradient theorem for
finite-state, finite-action discounted Markov decision processes:

1. **Action-value, advantage, and weighted value functions**: `randActionValue`, `randAdvantage`,
   `weightedPolicyValue`, `optActionValue`, `optAdvantage`, `weightedOptValue`, Bellman expectation
   and advantage centering (`sum_mul_randActionValue_eq_randPolicyValue`,
   `sum_mul_randAdvantage_eq_zero`), optimal support characterization
   (`randPolicyValue_eq_optValue_of_support_subset`), and uniform reward bounds
   (`abs_randAdvantage_le_div`).
2. **Discounted state visitation distribution (`discountedVisitation` : `PMF S`)**: normalization
   from `stateOccupancy` (`sum_stateOccupancy_eq`), lower support bound
   (`one_sub_mul_le_toReal_discountedVisitation`), initial-state mixture decomposition
   (`toReal_discountedVisitation_eq_sum_pure`), Neumann-series expansion via time-marginal
   probabilities `policyStepProb` (`hasSum_discountedVisitation`, `tsum_discountedVisitation`), and
   $\ell_1$ perturbation stability (`sum_abs_toReal_discountedVisitation_sub_le`).
3. **Performance difference lemma**: Kakade–Langford identity expressing
   `weightedPolicyValue π₁ ρ - weightedPolicyValue π₂ ρ` and pointwise differences as
   visitation-weighted advantage expectations (`weightedPolicyValue_sub_weightedPolicyValue`,
   `randPolicyValue_sub_randPolicyValue`).
4. **Differentiable policy gradient theorem**: zero-sum score identity
   (`sum_policy_fderiv_eq_zero`), Fréchet differentiability of `θ' ↦ weightedPolicyValue ... ρ`
   in both advantage and action-value forms (`hasFDerivAt_weightedPolicyValue_advantage`,
   `hasFDerivAt_weightedPolicyValue`), pointwise and one-dimensional derivative corollaries, and a
   non-degenerate `Fin 2` witness (`exists_policyGradient_witness_fin2`).

## Main declarations

- `ProbabilityTheory.randActionValue`, `ProbabilityTheory.randAdvantage`,
  `ProbabilityTheory.weightedPolicyValue`, `ProbabilityTheory.optActionValue`,
  `ProbabilityTheory.optAdvantage`, `ProbabilityTheory.weightedOptValue`: policy and optimal
  state-action value, advantage, and initial-distribution weighted value functions.
- `ProbabilityTheory.sum_mul_randActionValue_eq_randPolicyValue`,
  `ProbabilityTheory.sum_mul_randAdvantage_eq_zero`,
  `ProbabilityTheory.randPolicyValue_eq_optValue_of_support_subset`,
  `ProbabilityTheory.abs_randAdvantage_le_div`: Bellman action-value identities, advantage
  centering, support optimality, and bounded-reward bounds.
- `ProbabilityTheory.sum_stateOccupancy_eq`, `ProbabilityTheory.discountedVisitation`,
  `ProbabilityTheory.toReal_discountedVisitation`, `ProbabilityTheory.policyStepProb`,
  `ProbabilityTheory.hasSum_discountedVisitation`,
  `ProbabilityTheory.sum_abs_toReal_discountedVisitation_sub_le`: discounted state visitation `PMF`,
  Neumann-series expansion, and $\ell_1$ Lipschitz perturbation bound.
- `ProbabilityTheory.weightedPolicyValue_sub_weightedPolicyValue`,
  `ProbabilityTheory.randPolicyValue_sub_randPolicyValue`: Kakade–Langford performance difference
  lemmas.
- `ProbabilityTheory.sum_policy_fderiv_eq_zero`,
  `ProbabilityTheory.hasFDerivAt_weightedPolicyValue_advantage`,
  `ProbabilityTheory.hasFDerivAt_weightedPolicyValue`,
  `ProbabilityTheory.hasDerivAt_weightedPolicyValue_advantage`,
  `ProbabilityTheory.hasDerivAt_weightedPolicyValue`,
  `ProbabilityTheory.exists_policyGradient_witness_fin2`: Fréchet and scalar policy gradient
  theorems with a two-state witness.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Action-Value, Advantage, and Weighted Value Functions -/

section ActionValueDefs
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Policy state-action value function $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\,
v^\pi(s')$. -/
def randActionValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) s a

/-- Definitional unfolding of `ProbabilityTheory.randActionValue`. -/
lemma randActionValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randActionValue P r hγ₀ hγ₁ π =
      fun s a ↦ bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) s a := (rfl)

/-- Evaluation formula for `ProbabilityTheory.randActionValue` at `(s, a)`. -/
@[simp, grind =]
lemma randActionValue_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    randActionValue P r hγ₀ hγ₁ π s a =
      bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) s a := (rfl)

/-- Policy advantage function $A^\pi(s, a) = Q^\pi(s, a) - v^\pi(s)$. -/
def randAdvantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  randActionValue P r hγ₀ hγ₁ π s a - randPolicyValue P r hγ₀ hγ₁ π s

/-- Definitional unfolding of `ProbabilityTheory.randAdvantage`. -/
lemma randAdvantage_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randAdvantage P r hγ₀ hγ₁ π =
      fun s a ↦ randActionValue P r hγ₀ hγ₁ π s a - randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- Evaluation formula for `ProbabilityTheory.randAdvantage` at `(s, a)`. -/
@[grind =]
lemma randAdvantage_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    randAdvantage P r hγ₀ hγ₁ π s a =
      randActionValue P r hγ₀ hγ₁ π s a - randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- Weighted policy value $v^\pi(\rho) = \sum_{s \in S} \rho(s)\,v^\pi(s)$ with respect to an
initial state distribution $\rho \in \Delta(S)$. -/
def weightedPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * randPolicyValue P r hγ₀ hγ₁ π s

/-- Definitional unfolding of `ProbabilityTheory.weightedPolicyValue`. -/
lemma weightedPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) :
    weightedPolicyValue P r hγ₀ hγ₁ π ρ =
      ∑ s : S, (ρ s).toReal * randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- Evaluating `weightedPolicyValue` at a point-mass initial distribution `PMF.pure s₀` recovers
`randPolicyValue P r hγ₀ hγ₁ π s₀`. -/
@[simp, grind =]
lemma weightedPolicyValue_pure {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s₀ : S) :
    weightedPolicyValue P r hγ₀ hγ₁ π (PMF.pure s₀) = randPolicyValue P r hγ₀ hγ₁ π s₀ := by
  classical
  simp [weightedPolicyValue_def, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Bellman expectation identity $v^\pi(s) = \sum_{a \in A} \pi(a \mid s)\,Q^\pi(s, a)$. -/
theorem sum_mul_randActionValue_eq_randPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    ∑ a : A, (π s a).toReal * randActionValue P r hγ₀ hγ₁ π s a =
      randPolicyValue P r hγ₀ hγ₁ π s := by
  simp_rw [randActionValue_apply]
  rw [← randPolicyBellmanOp_apply P r γ π (randPolicyValue P r hγ₀ hγ₁ π) s,
    randPolicyBellmanOp_randPolicyValue]

/-- Advantage centering identity $\sum_{a \in A} \pi(a \mid s)\,A^\pi(s, a) = 0$. -/
@[simp]
theorem sum_mul_randAdvantage_eq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) : ∑ a : A, (π s a).toReal * randAdvantage P r hγ₀ hγ₁ π s a = 0 := by
  simp_rw [randAdvantage_apply, mul_sub, Finset.sum_sub_distrib,
    sum_mul_randActionValue_eq_randPolicyValue, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul, sub_self]
end ActionValueDefs

section OptActionValueDefs
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Optimal state-action value function $Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\,
v^*(s')$. -/
def optActionValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : ℝ :=
  bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a

/-- Definitional unfolding of `ProbabilityTheory.optActionValue`. -/
lemma optActionValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optActionValue P r hγ₀ hγ₁ =
      fun s a ↦ bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a := (rfl)

/-- Evaluation formula for `ProbabilityTheory.optActionValue` at `(s, a)`. -/
@[simp, grind =]
lemma optActionValue_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optActionValue P r hγ₀ hγ₁ s a =
      bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a := (rfl)

/-- Optimal advantage function $A^*(s, a) = Q^*(s, a) - v^*(s)$. -/
def optAdvantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : ℝ :=
  optActionValue P r hγ₀ hγ₁ s a - optValue P r hγ₀ hγ₁ s

/-- Definitional unfolding of `ProbabilityTheory.optAdvantage`. -/
lemma optAdvantage_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optAdvantage P r hγ₀ hγ₁ =
      fun s a ↦ optActionValue P r hγ₀ hγ₁ s a - optValue P r hγ₀ hγ₁ s := (rfl)

/-- Evaluation formula for `ProbabilityTheory.optAdvantage` at `(s, a)`. -/
@[grind =]
lemma optAdvantage_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a =
      optActionValue P r hγ₀ hγ₁ s a - optValue P r hγ₀ hγ₁ s := (rfl)

/-- Optimal weighted value $v^*(\rho) = \sum_{s \in S} \rho(s)\,v^*(s)$ with respect to an initial
state distribution $\rho \in \Delta(S)$. -/
def weightedOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * optValue P r hγ₀ hγ₁ s

/-- Definitional unfolding of `ProbabilityTheory.weightedOptValue`. -/
lemma weightedOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) :
    weightedOptValue P r hγ₀ hγ₁ ρ = ∑ s : S, (ρ s).toReal * optValue P r hγ₀ hγ₁ s := (rfl)

/-- Evaluating `weightedOptValue` at `PMF.pure s₀` recovers `optValue P r hγ₀ hγ₁ s₀`. -/
@[simp, grind =]
lemma weightedOptValue_pure {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    weightedOptValue P r hγ₀ hγ₁ (PMF.pure s₀) = optValue P r hγ₀ hγ₁ s₀ := by
  classical
  simp [weightedOptValue_def, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Pointwise dominance $Q^\pi(s, a) \le Q^*(s, a)$ for any randomized policy $\pi$. -/
theorem randActionValue_le_optActionValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) : randActionValue P r hγ₀ hγ₁ π s a ≤ optActionValue P r hγ₀ hγ₁ s a :=
  bellmanActionVal_mono P r hγ₀ (randPolicyValue_le_optValue P r hγ₀ hγ₁ π) s a

/-- Weighted policy values are bounded above by the optimal weighted value: $v^\pi(\rho) \le
v^*(\rho)$. -/
theorem weightedPolicyValue_le_weightedOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (ρ : PMF S) :
    weightedPolicyValue P r hγ₀ hγ₁ π ρ ≤ weightedOptValue P r hγ₀ hγ₁ ρ :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (randPolicyValue_le_optValue P r hγ₀ hγ₁ π s) ENNReal.toReal_nonneg

/-- Bellman optimality relation $v^*(s) = \max_{a \in A} Q^*(s, a)$. -/
theorem sup'_optActionValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optActionValue P r hγ₀ hγ₁ s a) =
      optValue P r hγ₀ hγ₁ s := by
  simp_rw [optActionValue_apply]
  rw [← optBellmanOp_apply P r γ (optValue P r hγ₀ hγ₁) s, optBellmanOp_optValue]

/-- Every state-action pair satisfies $Q^*(s, a) \le v^*(s)$. -/
theorem optActionValue_le_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optActionValue P r hγ₀ hγ₁ s a ≤ optValue P r hγ₀ hγ₁ s :=
  (bellmanActionVal_le_optBellmanOp P r γ (optValue P r hγ₀ hγ₁) s a).trans_eq
    (congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁) s)

/-- Nonpositivity of the optimal advantage function: $A^*(s, a) \le 0$. -/
theorem optAdvantage_nonpos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a ≤ 0 :=
  sub_nonpos.mpr (optActionValue_le_optValue P r hγ₀ hγ₁ s a)

/-- Characterization of zero optimal advantage: $A^*(s, a) = 0 \iff Q^*(s, a) = v^*(s)$. -/
theorem optAdvantage_eq_zero_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a = 0 ↔ optActionValue P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s :=
  sub_eq_zero

/-- Any randomized policy whose support at every state is contained in
$\arg\max_{a \in A} Q^*(s, a)$ attains the optimal value vector $v^*$. -/
theorem randPolicyValue_eq_optValue_of_support_subset {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A}
    (hπ : ∀ s a, π s a ≠ 0 → optActionValue P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s) :
    randPolicyValue P r hγ₀ hγ₁ π = optValue P r hγ₀ hγ₁ := by
  symm
  refine randPolicyValue_unique P r hγ₀ hγ₁ π (funext fun s ↦ ?_)
  rw [randPolicyBellmanOp_apply]
  have hterm : ∀ a : A,
      (π s a).toReal * bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a =
        (π s a).toReal * optValue P r hγ₀ hγ₁ s := fun a ↦ by
    by_cases ha : π s a = 0
    · simp [ha]
    · rw [← optActionValue_apply P r hγ₀ hγ₁ s a, hπ s a ha]
  simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Weighted optimality for any randomized policy supported on $\arg\max_{a \in A} Q^*(s, a)$. -/
theorem weightedPolicyValue_eq_weightedOptValue_of_support_subset {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : ∀ s a, π s a ≠ 0 → optActionValue P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s)
    (ρ : PMF S) :
    weightedPolicyValue P r hγ₀ hγ₁ π ρ = weightedOptValue P r hγ₀ hγ₁ ρ := by
  rw [weightedPolicyValue_def, weightedOptValue_def,
    randPolicyValue_eq_optValue_of_support_subset P r hγ₀ hγ₁ hπ]
end OptActionValueDefs

section RewardBoundAux
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

private lemma bellmanActionVal_const_le {γ : ℝ} (hγ₁ : γ < 1) {M : ℝ}
    (hrM : ∀ s a, r s a ≤ M) (s : S) (a : A) :
    bellmanActionVal P r γ (Function.const S (M / (1 - γ))) s a ≤ M / (1 - γ) := by
  rw [bellmanActionVal_def]
  have hsum : ∑ s' : S, (P s a s').toReal * Function.const S (M / (1 - γ)) s' = M / (1 - γ) := by
    simp only [Function.const_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have h1sub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hid : M + γ * (M / (1 - γ)) = M / (1 - γ) := by field_simp; ring
  rw [hsum]
  linarith [hrM s a]

private lemma bellmanActionVal_nonneg_zero (hr₀ : ∀ s a, 0 ≤ r s a) (γ : ℝ) (s : S) (a : A) :
    0 ≤ bellmanActionVal P r γ 0 s a := by
  rw [bellmanActionVal_zero_val]; exact hr₀ s a
end RewardBoundAux

section RewardBounds
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- If rewards are nonnegative, every randomized policy value is nonnegative. -/
theorem randPolicyValue_nonneg (hr₀ : ∀ s a, 0 ≤ r s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) : 0 ≤ randPolicyValue P r hγ₀ hγ₁ π s :=
  le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁ π (fun s' ↦ by
    rw [randPolicyBellmanOp_apply]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg ENNReal.toReal_nonneg (bellmanActionVal_nonneg_zero P r hr₀ γ s' a)) s

/-- If rewards satisfy $r(s, a) \le M$, then $v^\pi(s) \le M / (1 - \gamma)$. -/
theorem randPolicyValue_le_div {M : ℝ} (hrM : ∀ s a, r s a ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) : randPolicyValue P r hγ₀ hγ₁ π s ≤ M / (1 - γ) :=
  randPolicyValue_le_of_randPolicyBellmanOp_le P r hγ₀ hγ₁ π (fun s' ↦ by
    rw [randPolicyBellmanOp_apply]
    calc
      ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S (M / (1 - γ))) s' a
        ≤ ∑ a : A, (π s' a).toReal * (M / (1 - γ)) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (bellmanActionVal_const_le P r hγ₁ hrM s' a)
              ENNReal.toReal_nonneg
      _ = M / (1 - γ) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]) s

/-- If rewards are nonnegative and $A$ is nonempty, the optimal value is nonnegative. -/
theorem optValue_nonneg [Nonempty A] (hr₀ : ∀ s a, 0 ≤ r s a) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) : 0 ≤ optValue P r hγ₀ hγ₁ s :=
  le_optValue_of_le_optBellmanOp P r hγ₀ hγ₁ (fun s' ↦ by
    rw [optBellmanOp_apply]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary A))
      (bellmanActionVal_nonneg_zero P r hr₀ γ s' _)) s

/-- If rewards satisfy $r(s, a) \le M$ and $A$ is nonempty, then $v^*(s) \le M / (1 - \gamma)$. -/
theorem optValue_le_div [Nonempty A] {M : ℝ} (hrM : ∀ s a, r s a ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) : optValue P r hγ₀ hγ₁ s ≤ M / (1 - γ) :=
  optValue_le_of_optBellmanOp_le P r hγ₀ hγ₁ (fun s' ↦ by
    rw [optBellmanOp_apply]
    exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
      bellmanActionVal_const_le P r hγ₁ hrM s' a) s

/-- If rewards are nonnegative, every randomized action-value is nonnegative. -/
theorem randActionValue_nonneg (hr₀ : ∀ s a, 0 ≤ r s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) : 0 ≤ randActionValue P r hγ₀ hγ₁ π s a :=
  (bellmanActionVal_nonneg_zero P r hr₀ γ s a).trans
    (bellmanActionVal_mono P r hγ₀ (randPolicyValue_nonneg P r hr₀ hγ₀ hγ₁ π) s a)

/-- If rewards satisfy $r(s, a) \le M$, then $Q^\pi(s, a) \le M / (1 - \gamma)$. -/
theorem randActionValue_le_div {M : ℝ} (hrM : ∀ s a, r s a ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    randActionValue P r hγ₀ hγ₁ π s a ≤ M / (1 - γ) :=
  (bellmanActionVal_mono P r hγ₀ (randPolicyValue_le_div P r hrM hγ₀ hγ₁ π) s a).trans
    (bellmanActionVal_const_le P r hγ₁ hrM s a)

/-- If rewards are nonnegative and $A$ is nonempty, the optimal action-value is nonnegative. -/
theorem optActionValue_nonneg [Nonempty A] (hr₀ : ∀ s a, 0 ≤ r s a) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (a : A) : 0 ≤ optActionValue P r hγ₀ hγ₁ s a :=
  (bellmanActionVal_nonneg_zero P r hr₀ γ s a).trans
    (bellmanActionVal_mono P r hγ₀ (optValue_nonneg P r hr₀ hγ₀ hγ₁) s a)

/-- If rewards satisfy $r(s, a) \le M$ and $A$ is nonempty, then
$Q^*(s, a) \le M / (1 - \gamma)$. -/
theorem optActionValue_le_div [Nonempty A] {M : ℝ} (hrM : ∀ s a, r s a ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (a : A) : optActionValue P r hγ₀ hγ₁ s a ≤ M / (1 - γ) :=
  (bellmanActionVal_mono P r hγ₀ (optValue_le_div P r hrM hγ₀ hγ₁) s a).trans
    (bellmanActionVal_const_le P r hγ₁ hrM s a)

/-- Bounded-reward advantage bound: if $0 \le r(s, a) \le M$, then
$|A^\pi(s, a)| \le M / (1 - \gamma)$. -/
theorem abs_randAdvantage_le_div {M : ℝ} (hr₀ : ∀ s a, 0 ≤ r s a) (hrM : ∀ s a, r s a ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    |randAdvantage P r hγ₀ hγ₁ π s a| ≤ M / (1 - γ) := by
  rw [randAdvantage_apply, abs_le]
  have hQ0 := randActionValue_nonneg P r hr₀ hγ₀ hγ₁ π s a
  have hQM := randActionValue_le_div P r hrM hγ₀ hγ₁ π s a
  have hv0 := randPolicyValue_nonneg P r hr₀ hγ₀ hγ₁ π s
  have hvM := randPolicyValue_le_div P r hrM hγ₀ hγ₁ π s
  exact ⟨by linarith, by linarith⟩
end RewardBounds

/-! ### Discounted State Visitation Distributions -/

section DiscountedVisitation
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)

/-- Total mass identity for `stateOccupancy`:
$\sum_{s \in S} \rho_\pi(s) = (\sum_{s \in S} \mu(s)) / (1 - \gamma)$. -/
theorem sum_stateOccupancy_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A) :
    ∑ s : S, stateOccupancy P hγ₀ hγ₁ μ π s = (∑ s : S, μ s) / (1 - γ) := by
  have hflow : ∑ s' : S, (stateOccupancy P hγ₀ hγ₁ μ π s' - γ * ∑ s : S, ∑ a : A,
      stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal) = ∑ s' : S, μ s' :=
    Finset.sum_congr rfl fun s' _ ↦ stateOccupancy_flow_eq P hγ₀ hγ₁ μ π s'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hflow
  have htrans : ∑ s' : S, ∑ s : S, ∑ a : A,
      stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal =
      ∑ s : S, stateOccupancy P hγ₀ hγ₁ μ π s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [htrans] at hflow
  have hmul : (1 - γ) * ∑ s : S, stateOccupancy P hγ₀ hγ₁ μ π s = ∑ s : S, μ s := by linarith
  have h1sub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  exact eq_div_of_mul_eq h1sub (by rw [mul_comm]; exact hmul)

/-- Normalized discounted state visitation distribution $d_\rho^\pi \in \Delta(S)$ given by
$d_\rho^\pi(s) = (1 - \gamma)\,\rho_\pi(s)$. -/
def discountedVisitation {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) :
    PMF S :=
  PMF.ofFintype
    (fun s ↦ ENNReal.ofReal ((1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s))
    (by
      have hnn : ∀ s : S,
          0 ≤ (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s := fun s ↦
        mul_nonneg (sub_nonneg.mpr hγ₁.le)
          (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hnn s, ← Finset.mul_sum,
        sum_stateOccupancy_eq, PMF.sum_toReal_eq_one,
        mul_div_cancel₀ _ (sub_ne_zero.mpr hγ₁.ne'), ENNReal.ofReal_one])

/-- Definitional unfolding of `ProbabilityTheory.discountedVisitation`. -/
lemma discountedVisitation_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) :
    discountedVisitation P hγ₀ hγ₁ ρ π = PMF.ofFintype
      (fun s ↦ ENNReal.ofReal ((1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s))
      (by
        have hnn : ∀ s : S,
            0 ≤ (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s := fun s ↦
          mul_nonneg (sub_nonneg.mpr hγ₁.le)
            (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)
        rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hnn s, ← Finset.mul_sum,
          sum_stateOccupancy_eq, PMF.sum_toReal_eq_one,
          mul_div_cancel₀ _ (sub_ne_zero.mpr hγ₁.ne'), ENNReal.ofReal_one]) := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.discountedVisitation` in `ℝ≥0∞`. -/
lemma discountedVisitation_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) (s : S) :
    discountedVisitation P hγ₀ hγ₁ ρ π s =
      ENNReal.ofReal ((1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s) := (rfl)

/-- Real-valued formula for the discounted state visitation probability:
$d_\rho^\pi(s) = (1 - \gamma)\,\rho_\pi(s)$. -/
@[simp, grind =]
lemma toReal_discountedVisitation {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) (s : S) :
    (discountedVisitation P hγ₀ hγ₁ ρ π s).toReal =
      (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s := by
  rw [discountedVisitation_apply, ENNReal.toReal_ofReal]
  exact mul_nonneg (sub_nonneg.mpr hγ₁.le)
    (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)

/-- Normalized state-visitation balance equation:
$d_\rho^\pi(s') = (1 - \gamma)\,\rho(s') + \gamma \sum_{s, a} d_\rho^\pi(s)\,\pi(a \mid s)\,
P(s' \mid s, a)$. -/
theorem discountedVisitation_flow_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) (s' : S) :
    (discountedVisitation P hγ₀ hγ₁ ρ π s').toReal =
      (1 - γ) * (ρ s').toReal +
        γ * ∑ s : S, ∑ a : A,
          (discountedVisitation P hγ₀ hγ₁ ρ π s).toReal * (π s a).toReal * (P s a s').toReal := by
  simp only [toReal_discountedVisitation]
  have hflow := stateOccupancy_flow_eq P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s'
  have hmul : (1 - γ) * (stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s' -
      γ * ∑ s : S, ∑ a : A, stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s *
        (π s a).toReal * (P s a s').toReal) = (1 - γ) * (ρ s').toReal := by rw [hflow]
  have hrearr : ∑ s : S, ∑ a : A,
      (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s *
        (π s a).toReal * (P s a s').toReal =
      (1 - γ) * ∑ s : S, ∑ a : A,
        stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s *
          (π s a).toReal * (P s a s').toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hrearr]; linarith

/-- Pointwise initial-distribution lower bound $(1 - \gamma)\,\rho(s) \le d_\rho^\pi(s)$. -/
theorem one_sub_mul_le_toReal_discountedVisitation {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (π : S → PMF A) (s : S) :
    (1 - γ) * (ρ s).toReal ≤ (discountedVisitation P hγ₀ hγ₁ ρ π s).toReal := by
  rw [discountedVisitation_flow_eq]
  refine le_add_of_nonneg_right (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg))

/-- Strict positivity of $\rho(s)$ implies strict positivity of $d_\rho^\pi(s)$. -/
theorem toReal_discountedVisitation_pos_of_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : PMF S} {s : S} (hρ : 0 < (ρ s).toReal) (π : S → PMF A) :
    0 < (discountedVisitation P hγ₀ hγ₁ ρ π s).toReal :=
  (mul_pos (sub_pos.mpr hγ₁) hρ).trans_le
    (one_sub_mul_le_toReal_discountedVisitation P hγ₀ hγ₁ ρ π s)

/-- Initial-state mixture decomposition:
$d_\rho^\pi(s) = \sum_{s_0 \in S} \rho(s_0)\,d_{\delta_{s_0}}^\pi(s)$. -/
theorem toReal_discountedVisitation_eq_sum_pure {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) (s : S) :
    (discountedVisitation P hγ₀ hγ₁ ρ π s).toReal =
      ∑ s₀ : S, (ρ s₀).toReal * (discountedVisitation P hγ₀ hγ₁ (PMF.pure s₀) π s).toReal := by
  classical
  let σ : S → ℝ := fun s' ↦ ∑ s₀ : S,
    (ρ s₀).toReal * stateOccupancy P hγ₀ hγ₁ (fun s₁ ↦ (PMF.pure s₀ s₁).toReal) π s'
  have hfix : occupancyAdjointOp P γ (fun s₀ ↦ (ρ s₀).toReal) π σ = σ := by
    ext s'
    rw [occupancyAdjointOp_apply]
    have hpure : ∑ s₀ : S, (ρ s₀).toReal * (PMF.pure s₀ s').toReal = (ρ s').toReal := by
      rw [Finset.sum_eq_single s']
      · simp [PMF.pure_apply]
      · intro b _ hb; simp [PMF.pure_apply, hb.symm]
      · intro h; exact absurd (Finset.mem_univ s') h
    have hstep : ∀ s₀ : S,
        stateOccupancy P hγ₀ hγ₁ (fun s₁ ↦ (PMF.pure s₀ s₁).toReal) π s' =
          (PMF.pure s₀ s').toReal + γ * ∑ s₁ : S, ∑ a : A,
            stateOccupancy P hγ₀ hγ₁ (fun s₂ ↦ (PMF.pure s₀ s₂).toReal) π s₁ *
              (π s₁ a).toReal * (P s₁ a s').toReal := fun s₀ ↦ by
      have h := congr_fun
        (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ (fun s₁ ↦ (PMF.pure s₀ s₁).toReal) π) s'
      rw [occupancyAdjointOp_apply] at h; exact h.symm
    have hsum_step : σ s' = (∑ s₀ : S, (ρ s₀).toReal * (PMF.pure s₀ s').toReal) +
        γ * ∑ s₀ : S, (ρ s₀).toReal * ∑ s₁ : S, ∑ a : A,
          stateOccupancy P hγ₀ hγ₁ (fun s₂ ↦ (PMF.pure s₀ s₂).toReal) π s₁ *
            (π s₁ a).toReal * (P s₁ a s').toReal := by
      calc
        σ s' = ∑ s₀ : S, (ρ s₀).toReal * ((PMF.pure s₀ s').toReal +
            γ * ∑ s₁ : S, ∑ a : A,
              stateOccupancy P hγ₀ hγ₁ (fun s₂ ↦ (PMF.pure s₀ s₂).toReal) π s₁ *
                (π s₁ a).toReal * (P s₁ a s').toReal) :=
          Finset.sum_congr rfl fun s₀ _ ↦ by rw [hstep s₀]
        _ = (∑ s₀ : S, (ρ s₀).toReal * (PMF.pure s₀ s').toReal) +
            γ * ∑ s₀ : S, (ρ s₀).toReal * ∑ s₁ : S, ∑ a : A,
              stateOccupancy P hγ₀ hγ₁ (fun s₂ ↦ (PMF.pure s₀ s₂).toReal) π s₁ *
                (π s₁ a).toReal * (P s₁ a s').toReal := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s₀ _ ↦ by ring
    rw [hpure] at hsum_step
    have hcomm : ∑ s₀ : S, (ρ s₀).toReal * ∑ s₁ : S, ∑ a : A,
        stateOccupancy P hγ₀ hγ₁ (fun s₂ ↦ (PMF.pure s₀ s₂).toReal) π s₁ *
          (π s₁ a).toReal * (P s₁ a s').toReal =
        ∑ s₁ : S, ∑ a : A, σ s₁ * (π s₁ a).toReal * (P s₁ a s').toReal := by
      rw [Finset.sum_congr rfl fun s₀ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_congr rfl fun s₀ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [σ]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s₀ _ ↦ by ring
    rw [hcomm] at hsum_step; exact hsum_step.symm
  have huniq : σ = stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π :=
    stateOccupancy_unique P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π hfix
  simp only [toReal_discountedVisitation]
  have hsum : ∑ s₀ : S, (ρ s₀).toReal *
      ((1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s₁ ↦ (PMF.pure s₀ s₁).toReal) π s) =
      (1 - γ) * σ s := by
    dsimp [σ]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s₀ _ ↦ by ring
  rw [hsum, huniq]

/-- Time-$t$ marginal state weight $p_t^{\rho, \pi}(s)$ induced by initial vector $\rho : S \to
\mathbb{R}$ and stationary policy $\pi : S \to \Delta(A)$. -/
def policyStepProb (ρ : S → ℝ) (π : S → PMF A) : ℕ → S → ℝ
  | 0, s => ρ s
  | t + 1, s' => ∑ s : S, ∑ a : A, policyStepProb ρ π t s * (π s a).toReal * (P s a s').toReal

/-- Definitional unfolding of `ProbabilityTheory.policyStepProb` at `0`. -/
@[simp, grind =]
lemma policyStepProb_zero (ρ : S → ℝ) (π : S → PMF A) (s : S) :
    policyStepProb P ρ π 0 s = ρ s := (rfl)

/-- Definitional recurrence for `ProbabilityTheory.policyStepProb` at `t + 1`. -/
@[simp, grind =]
lemma policyStepProb_succ (ρ : S → ℝ) (π : S → PMF A) (t : ℕ) (s' : S) :
    policyStepProb P ρ π (t + 1) s' =
      ∑ s : S, ∑ a : A, policyStepProb P ρ π t s * (π s a).toReal * (P s a s').toReal := (rfl)

/-- If $\rho \ge 0$, then $p_t^{\rho, \pi}(s) \ge 0$ for all $t \in \mathbb{N}$ and $s \in S$. -/
lemma policyStepProb_nonneg {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (π : S → PMF A) :
    ∀ t s, 0 ≤ policyStepProb P ρ π t s
  | 0, s => hρ s
  | t + 1, _ => Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (policyStepProb_nonneg hρ π t s) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg

/-- Conservation of total weight along `policyStepProb`:
$\sum_{s \in S} p_t^{\rho, \pi}(s) = \sum_{s \in S} \rho(s)$. -/
theorem sum_policyStepProb (ρ : S → ℝ) (π : S → PMF A) :
    ∀ t : ℕ, ∑ s : S, policyStepProb P ρ π t s = ∑ s : S, ρ s
  | 0 => rfl
  | t + 1 => by
      simp_rw [policyStepProb_succ]
      rw [Finset.sum_comm]
      have hrow : ∀ s : S, ∑ s' : S, ∑ a : A,
          policyStepProb P ρ π t s * (π s a).toReal * (P s a s').toReal =
          policyStepProb P ρ π t s := fun s ↦ by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      simp_rw [hrow]; exact sum_policyStepProb ρ π t

private lemma iterate_occupancyAdjointLp_eq_sum (γ : ℝ) (μ : S → ℝ) (π : S → PMF A) :
    ∀ (n : ℕ) (s : S),
      ((occupancyAdjointLp P γ μ π)^[n] 0).ofLp s =
        ∑ t ∈ Finset.range n, γ ^ t * policyStepProb P μ π t s
  | 0, s => by simp
  | n + 1, s' => by
      rw [Function.iterate_succ_apply', ofLp_occupancyAdjointLp, occupancyAdjointOp_apply]
      simp_rw [iterate_occupancyAdjointLp_eq_sum γ μ π n]
      have hswap : ∑ s : S, ∑ a : A, (∑ t ∈ Finset.range n, γ ^ t * policyStepProb P μ π t s) *
          (π s a).toReal * (P s a s').toReal =
          ∑ t ∈ Finset.range n, γ ^ t * policyStepProb P μ π (t + 1) s' := by
        have hrow (s : S) : ∑ a : A,
            (∑ t ∈ Finset.range n, γ ^ t * policyStepProb P μ π t s) *
              (π s a).toReal * (P s a s').toReal =
            ∑ t ∈ Finset.range n, γ ^ t * ∑ a : A,
              policyStepProb P μ π t s * (π s a).toReal * (P s a s').toReal := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        simp_rw [hrow]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum, policyStepProb_succ]
      rw [hswap, Finset.mul_sum]
      have hpow : ∑ t ∈ Finset.range n, γ * (γ ^ t * policyStepProb P μ π (t + 1) s') =
          ∑ t ∈ Finset.range n, γ ^ (t + 1) * policyStepProb P μ π (t + 1) s' :=
        Finset.sum_congr rfl fun t _ ↦ by rw [← mul_assoc, ← pow_succ']
      rw [hpow, Finset.sum_range_succ', pow_zero, one_mul, policyStepProb_zero, add_comm]

/-- Neumann-series expansion of the discounted state visitation distribution:
$(1 - \gamma) \sum_{t = 0}^\infty \gamma^t\,p_t^{\rho, \pi}(s) = d_\rho^\pi(s)$. -/
theorem hasSum_discountedVisitation {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) (s : S) :
    HasSum (fun t : ℕ ↦ (1 - γ) * γ ^ t * policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s)
      ((discountedVisitation P hγ₀ hγ₁ ρ π s).toReal) := by
  let μ : S → ℝ := fun s₀ ↦ (ρ s₀).toReal
  have hB := contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ π
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((occupancyAdjointLp P γ μ π)^[n] 0).ofLp s)
      Filter.atTop (nhds (stateOccupancy P hγ₀ hγ₁ μ π s)) := by
    rw [stateOccupancy_def]
    exact ((continuous_apply s).comp (PiLp.continuous_ofLp 1 (fun _ : S ↦ ℝ))).tendsto _ |>.comp
      (hB.tendsto_iterate_fixedPoint 0)
  have htend_sum : Filter.Tendsto
      (fun n : ℕ ↦ ∑ t ∈ Finset.range n, γ ^ t * policyStepProb P μ π t s)
      Filter.atTop (nhds (stateOccupancy P hγ₀ hγ₁ μ π s)) :=
    htend.congr (fun n ↦ iterate_occupancyAdjointLp_eq_sum P γ μ π n s)
  have hnn : ∀ t : ℕ, 0 ≤ γ ^ t * policyStepProb P μ π t s := fun t ↦
    mul_nonneg (pow_nonneg hγ₀ t) (policyStepProb_nonneg P (fun _ ↦ ENNReal.toReal_nonneg) π t s)
  have hsum_occ : HasSum (fun t : ℕ ↦ γ ^ t * policyStepProb P μ π t s)
      (stateOccupancy P hγ₀ hγ₁ μ π s) :=
    (hasSum_iff_tendsto_nat_of_nonneg hnn (stateOccupancy P hγ₀ hγ₁ μ π s)).mpr htend_sum
  simpa only [toReal_discountedVisitation, mul_assoc] using hsum_occ.mul_left (1 - γ)

/-- Summable `tsum` form of `ProbabilityTheory.hasSum_discountedVisitation`. -/
theorem tsum_discountedVisitation {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) (s : S) :
    (∑' t : ℕ, (1 - γ) * γ ^ t * policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s) =
      (discountedVisitation P hγ₀ hγ₁ ρ π s).toReal :=
  (hasSum_discountedVisitation P hγ₀ hγ₁ ρ π s).tsum_eq

/-- $\ell_1$ Lipschitz perturbation bound for discounted state visitation distributions:
$\|d_\rho^{\pi_1} - d_\rho^{\pi_2}\|_1 \le \frac{\gamma}{1 - \gamma} \sum_{s \in S}
d_\rho^{\pi_1}(s) \sum_{a \in A} |\pi_1(a \mid s) - \pi_2(a \mid s)|$. -/
theorem sum_abs_toReal_discountedVisitation_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (π₁ π₂ : S → PMF A) :
    ∑ s : S, |(discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal -
        (discountedVisitation P hγ₀ hγ₁ ρ π₂ s).toReal| ≤
      (γ / (1 - γ)) * ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal *
        ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by
  let d₁ : S → ℝ := fun s ↦ (discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal
  let d₂ : S → ℝ := fun s ↦ (discountedVisitation P hγ₀ hγ₁ ρ π₂ s).toReal
  have hpt : ∀ s' : S, |d₁ s' - d₂ s'| ≤
      γ * ∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal +
      γ * ∑ s : S, |d₁ s - d₂ s| * ∑ a : A, (π₂ s a).toReal * (P s a s').toReal := fun s' ↦ by
    have hdiff : d₁ s' - d₂ s' = γ * ∑ s : S, ∑ a : A,
        (d₁ s * ((π₁ s a).toReal - (π₂ s a).toReal) + (d₁ s - d₂ s) * (π₂ s a).toReal) *
          (P s a s').toReal := by
      have hf1 := discountedVisitation_flow_eq P hγ₀ hγ₁ ρ π₁ s'
      have hf2 := discountedVisitation_flow_eq P hγ₀ hγ₁ ρ π₂ s'
      dsimp [d₁, d₂]
      rw [hf1, hf2]
      have hsub : ((1 - γ) * (ρ s').toReal + γ * ∑ s : S, ∑ a : A,
            (discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal * (π₁ s a).toReal *
              (P s a s').toReal) -
          ((1 - γ) * (ρ s').toReal + γ * ∑ s : S, ∑ a : A,
            (discountedVisitation P hγ₀ hγ₁ ρ π₂ s).toReal * (π₂ s a).toReal *
              (P s a s').toReal) =
          γ * ∑ s : S, ∑ a : A, ((discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal *
            (π₁ s a).toReal - (discountedVisitation P hγ₀ hγ₁ ρ π₂ s).toReal * (π₂ s a).toReal) *
            (P s a s').toReal := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        exact congr_arg (γ * ·) (Finset.sum_congr rfl fun s _ ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring)
      rw [hsub]
      exact congr_arg (γ * ·) (Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun a _ ↦ by ring)
    rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
    have hsum_abs : |∑ s : S, ∑ a : A,
        (d₁ s * ((π₁ s a).toReal - (π₂ s a).toReal) + (d₁ s - d₂ s) * (π₂ s a).toReal) *
          (P s a s').toReal| ≤
        (∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal) +
        (∑ s : S, |d₁ s - d₂ s| * ∑ a : A, (π₂ s a).toReal * (P s a s').toReal) := by
      calc
        |∑ s : S, ∑ a : A,
            (d₁ s * ((π₁ s a).toReal - (π₂ s a).toReal) + (d₁ s - d₂ s) * (π₂ s a).toReal) *
              (P s a s').toReal|
          ≤ ∑ s : S, ∑ a : A,
              |(d₁ s * ((π₁ s a).toReal - (π₂ s a).toReal) + (d₁ s - d₂ s) * (π₂ s a).toReal) *
                (P s a s').toReal| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ s : S, ∑ a : A,
              (d₁ s * |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal +
                |d₁ s - d₂ s| * (π₂ s a).toReal * (P s a s').toReal) := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
              abs_of_nonneg ENNReal.toReal_nonneg]
        _ = (∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal) +
              (∑ s : S, |d₁ s - d₂ s| * ∑ a : A, (π₂ s a).toReal * (P s a s').toReal) := by
            simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hsum_abs hγ₀]
  have hsum_all : ∑ s' : S, |d₁ s' - d₂ s'| ≤
      γ * (∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal|) +
      γ * ∑ s : S, |d₁ s - d₂ s| := by
    calc
      ∑ s' : S, |d₁ s' - d₂ s'|
        ≤ ∑ s' : S, (γ * ∑ s : S, d₁ s *
            ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal +
            γ * ∑ s : S, |d₁ s - d₂ s| * ∑ a : A, (π₂ s a).toReal * (P s a s').toReal) :=
          Finset.sum_le_sum fun s' _ ↦ hpt s'
      _ = γ * (∑ s' : S, ∑ s : S, d₁ s *
            ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal) +
          γ * (∑ s' : S, ∑ s : S, |d₁ s - d₂ s| *
            ∑ a : A, (π₂ s a).toReal * (P s a s').toReal) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = γ * (∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal|) +
          γ * ∑ s : S, |d₁ s - d₂ s| := by
          have h1 : (∑ s' : S, ∑ s : S, d₁ s *
              ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal) =
              ∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          have h2 : (∑ s' : S, ∑ s : S, |d₁ s - d₂ s| *
              ∑ a : A, (π₂ s a).toReal * (P s a s').toReal) = ∑ s : S, |d₁ s - d₂ s| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            have ha : ∑ a : A, ∑ s' : S, (π₂ s a).toReal * (P s a s').toReal = 1 := by
              have hinner : ∀ a : A,
                  ∑ s' : S, (π₂ s a).toReal * (P s a s').toReal = (π₂ s a).toReal := fun a ↦ by
                rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
              simp_rw [hinner, PMF.sum_toReal_eq_one]
            rw [ha, mul_one]
          rw [h1, h2]
  have h1sub : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hle : (1 - γ) * ∑ s : S, |d₁ s - d₂ s| ≤
      γ * ∑ s : S, d₁ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by linarith
  exact (le_div_iff₀' h1sub).mpr hle |>.trans_eq (div_mul_eq_mul_div _ _ _).symm
end DiscountedVisitation

/-! ### Kakade–Langford Performance Difference Lemma -/

section PerformanceDifference
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Kakade–Langford Performance Difference Lemma for weighted initial-state values:
$v^{\pi_1}(\rho) - v^{\pi_2}(\rho) = \frac{1}{1 - \gamma} \sum_{s \in S} d_\rho^{\pi_1}(s)
\sum_{a \in A} \pi_1(a \mid s)\,A^{\pi_2}(s, a)$. -/
theorem weightedPolicyValue_sub_weightedPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₁ π₂ : S → PMF A) (ρ : PMF S) :
    weightedPolicyValue P r hγ₀ hγ₁ π₁ ρ - weightedPolicyValue P r hγ₀ hγ₁ π₂ ρ =
      (1 / (1 - γ)) * ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal *
        ∑ a : A, (π₁ s a).toReal * randAdvantage P r hγ₀ hγ₁ π₂ s a := by
  let μ : S → ℝ := fun s₀ ↦ (ρ s₀).toReal
  let ρ₁ : S → ℝ := stateOccupancy P hγ₀ hγ₁ μ π₁
  let v₂ : S → ℝ := randPolicyValue P r hγ₀ hγ₁ π₂
  have h1sub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hscale : (1 / (1 - γ)) * ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ π₁ s).toReal *
        ∑ a : A, (π₁ s a).toReal * randAdvantage P r hγ₀ hγ₁ π₂ s a =
      ∑ s : S, ∑ a : A, (ρ₁ s * (π₁ s a).toReal) * randAdvantage P r hγ₀ hγ₁ π₂ s a := by
    have hcancel : ∀ x : ℝ, (1 / (1 - γ)) * ((1 - γ) * x) = x := fun x ↦ by
      rw [← mul_assoc, one_div_mul_cancel h1sub, one_mul]
    simp only [toReal_discountedVisitation, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hcancel, Finset.mul_sum]
  rw [hscale]
  have hsplit : ∑ s : S, ∑ a : A, (ρ₁ s * (π₁ s a).toReal) * randAdvantage P r hγ₀ hγ₁ π₂ s a =
      (∑ s : S, ∑ a : A, policyOccupancyFlow P hγ₀ hγ₁ μ π₁ (s, a) * r s a) -
      ∑ s' : S, (ρ₁ s' - γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) *
        v₂ s' := by
    have hinner : ∀ s a,
        (ρ₁ s * (π₁ s a).toReal) * randAdvantage P r hγ₀ hγ₁ π₂ s a =
          policyOccupancyFlow P hγ₀ hγ₁ μ π₁ (s, a) * r s a +
            (∑ s' : S, γ * (ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s') -
            ρ₁ s * (π₁ s a).toReal * v₂ s := fun s a ↦ by
      rw [randAdvantage_apply, randActionValue_apply, bellmanActionVal_def,
        policyOccupancyFlow_apply]
      have hcomm : ρ₁ s * (π₁ s a).toReal * (γ * ∑ s' : S, (P s a s').toReal * v₂ s') =
          ∑ s' : S, γ * (ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      dsimp [ρ₁, v₂]
      rw [mul_sub, mul_add, hcomm]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hterm2 : (∑ s : S, ∑ a : A, ∑ s' : S,
        γ * (ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s') =
        ∑ s' : S, (γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hterm3 : (∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * v₂ s) = ∑ s' : S, ρ₁ s' * v₂ s' :=
      Finset.sum_congr rfl fun s _ ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hsum_a : ∑ a : A, (π₁ s a).toReal * v₂ s = v₂ s := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        rw [hsum_a]
    rw [hterm2, hterm3]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit, sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ μ π₁]
  have hflow : ∑ s' : S,
      (ρ₁ s' - γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' =
      ∑ s' : S, μ s' * v₂ s' :=
    Finset.sum_congr rfl fun s' _ ↦ by rw [stateOccupancy_flow_eq P hγ₀ hγ₁ μ π₁ s']
  rw [hflow, weightedPolicyValue_def, weightedPolicyValue_def]

/-- Pointwise Kakade–Langford Performance Difference Lemma at a starting state $s_0 \in S$:
$v^{\pi_1}(s_0) - v^{\pi_2}(s_0) = \frac{1}{1 - \gamma} \sum_{s \in S} d_{\delta_{s_0}}^{\pi_1}(s)
\sum_{a \in A} \pi_1(a \mid s)\,A^{\pi_2}(s, a)$. -/
theorem randPolicyValue_sub_randPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₁ π₂ : S → PMF A) (s₀ : S) :
    randPolicyValue P r hγ₀ hγ₁ π₁ s₀ - randPolicyValue P r hγ₀ hγ₁ π₂ s₀ =
      (1 / (1 - γ)) * ∑ s : S, (discountedVisitation P hγ₀ hγ₁ (PMF.pure s₀) π₁ s).toReal *
        ∑ a : A, (π₁ s a).toReal * randAdvantage P r hγ₀ hγ₁ π₂ s a := by
  simpa only [weightedPolicyValue_pure] using
    weightedPolicyValue_sub_weightedPolicyValue P r hγ₀ hγ₁ π₁ π₂ (PMF.pure s₀)
end PerformanceDifference

/-! ### Differentiable Policy Gradient Theorem and Witness -/

section ScoreZeroSum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S A : Type*} [Fintype A]

/-- Score-sum identity: if $\theta' \mapsto \pi_{\theta'}(a \mid s)$ has Fréchet derivative
$D_{s, a}$ at $\theta$ for every $a \in A$, then $\sum_{a \in A} D_{s, a} = 0$. -/
theorem sum_policy_fderiv_eq_zero (π : E → S → PMF A) {θ : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (D s a) θ) (s : S) :
    ∑ a : A, D s a = 0 := by
  have hsum : HasFDerivAt (fun θ' ↦ ∑ a : A, (π θ' s a).toReal) (∑ a : A, D s a) θ :=
    HasFDerivAt.fun_sum fun a _ ↦ hD s a
  have hconst_fun : (fun θ' ↦ ∑ a : A, (π θ' s a).toReal) = fun _ ↦ (1 : ℝ) :=
    funext fun θ' ↦ PMF.sum_toReal_eq_one (π θ' s)
  rw [hconst_fun] at hsum
  exact hsum.unique (hasFDerivAt_const (1 : ℝ) θ)
end ScoreZeroSum

section PolicyGradientTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Differentiable Policy Gradient Theorem (advantage form):
if each coordinate $\theta' \mapsto \pi_{\theta'}(a \mid s)$ has Fréchet derivative $D_{s, a}$
at $\theta$, then $\theta' \mapsto v^{\pi_{\theta'}}(\rho)$ is Fréchet differentiable at $\theta$
with derivative $\frac{1}{1 - \gamma} \sum_{s \in S} d_\rho^{\pi_\theta}(s) \sum_{a \in A}
A^{\pi_\theta}(s, a)\,D_{s, a}$. -/
theorem hasFDerivAt_weightedPolicyValue_advantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : E → S → PMF A) (ρ : PMF S) {θ : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (D s a) θ) :
    HasFDerivAt (fun θ' ↦ weightedPolicyValue P r hγ₀ hγ₁ (π θ') ρ)
      ((1 / (1 - γ)) • ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ (π θ) s).toReal •
        ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a • D s a)
      θ := by
  let d : S → ℝ := fun s ↦ (discountedVisitation P hγ₀ hγ₁ ρ (π θ) s).toReal
  let Aθ : S → A → ℝ := randAdvantage P r hγ₀ hγ₁ (π θ)
  let L : E →L[ℝ] ℝ := (1 / (1 - γ)) • ∑ s : S, d s • ∑ a : A, Aθ s a • D s a
  let f : E → ℝ := fun θ' ↦ weightedPolicyValue P r hγ₀ hγ₁ (π θ') ρ
  let g : E → ℝ := fun θ' ↦ (1 / (1 - γ)) * ∑ s : S, d s * ∑ a : A, Aθ s a * (π θ' s a).toReal
  have hg_zero : g θ = 0 := by
    dsimp [g, Aθ]
    have hzero : ∀ s : S, ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a * (π θ s a).toReal = 0 :=
      fun s ↦ by
        simp_rw [mul_comm (randAdvantage P r hγ₀ hγ₁ (π θ) s _), sum_mul_randAdvantage_eq_zero]
    simp_rw [hzero, mul_zero, Finset.sum_const_zero, mul_zero]
  have hg_deriv : HasFDerivAt g L θ := by
    have hinner : ∀ s : S,
        HasFDerivAt (fun θ' ↦ d s * ∑ a : A, Aθ s a * (π θ' s a).toReal)
          (d s • ∑ a : A, Aθ s a • D s a) θ := fun s ↦ by
      have ha : HasFDerivAt (fun θ' ↦ ∑ a : A, Aθ s a * (π θ' s a).toReal)
          (∑ a : A, Aθ s a • D s a) θ :=
        HasFDerivAt.fun_sum fun a _ ↦ (hD s a).const_smul (Aθ s a)
      exact ha.const_smul (d s)
    exact (HasFDerivAt.fun_sum fun s _ ↦ hinner s).const_smul (1 / (1 - γ))
  have hg_littleO : (fun θ' ↦ g θ' - g θ - L (θ' - θ)) =o[𝓝 θ] (fun θ' ↦ θ' - θ) :=
    hg_deriv.isLittleO
  let Sdiff : E → ℝ := fun θ' ↦ ∑ s : S, ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal|
  have hSdiff_bigO : Sdiff =O[𝓝 θ] (fun θ' ↦ θ' - θ) := by
    refine Asymptotics.IsBigO.fun_sum fun s _ ↦ Asymptotics.IsBigO.fun_sum fun a _ ↦ ?_
    have hsub := (hD s a).isBigO_sub
    simpa only [Real.norm_eq_abs, abs_abs] using hsub.norm_left
  have hSdiff_tendsto : Filter.Tendsto Sdiff (𝓝 θ) (𝓝 0) := by
    have ht0 : Filter.Tendsto
        (fun θ' ↦ ∑ s : S, ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal|)
        (𝓝 θ) (𝓝 (∑ s : S, ∑ a : A, |(π θ s a).toReal - (π θ s a).toReal|)) :=
      tendsto_finsetSum Finset.univ fun s _ ↦
        tendsto_finsetSum Finset.univ fun a _ ↦
          ((hD s a).continuousAt.tendsto.sub tendsto_const_nhds).abs
    simpa [Sdiff, sub_self, abs_zero, Finset.sum_const_zero] using ht0
  have hSdiff_littleO_one : Sdiff =o[𝓝 θ] (fun _ : E ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr hSdiff_tendsto
  have hSdiff_sq_littleO : (fun θ' ↦ Sdiff θ' * Sdiff θ') =o[𝓝 θ] (fun θ' ↦ θ' - θ) := by
    have hnorm : Sdiff =O[𝓝 θ] (fun θ' ↦ ‖θ' - θ‖) := hSdiff_bigO.norm_right
    have hmul : (fun θ' ↦ Sdiff θ' * Sdiff θ') =o[𝓝 θ] (fun θ' ↦ ‖θ' - θ‖) := by
      simpa only [mul_one] using hnorm.mul_isLittleO hSdiff_littleO_one
    exact Asymptotics.isLittleO_norm_right.mp hmul
  let C_A : ℝ := ∑ s : S, ∑ a : A, |Aθ s a|
  have hC_A_nn : 0 ≤ C_A :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA_le : ∀ s a, |Aθ s a| ≤ C_A := fun s a ↦
    (Finset.single_le_sum (f := fun b ↦ |Aθ s b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun s' ↦ ∑ b : A, |Aθ s' b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
  have hSdiff_row : ∀ θ' s, ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal| ≤ Sdiff θ' :=
    fun θ' s ↦ Finset.single_le_sum
      (f := fun s' ↦ ∑ a : A, |(π θ' s' a).toReal - (π θ s' a).toReal|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
  have h1sub_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hrem_bound : ∀ θ' : E,
      ‖(f θ' - f θ) - (g θ' - g θ)‖ ≤ (γ * C_A / (1 - γ) ^ 2) * (Sdiff θ' * Sdiff θ') :=
    fun θ' ↦ by
      have hpdl := weightedPolicyValue_sub_weightedPolicyValue P r hγ₀ hγ₁ (π θ') (π θ) ρ
      have hsub_eq : (f θ' - f θ) - (g θ' - g θ) =
          (1 / (1 - γ)) * ∑ s : S,
            ((discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s) *
              ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a := by
        change weightedPolicyValue P r hγ₀ hγ₁ (π θ') ρ - weightedPolicyValue P r hγ₀ hγ₁ (π θ) ρ -
            (g θ' - g θ) = _
        rw [hpdl, hg_zero, sub_zero]
        dsimp [g, d, Aθ]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hcenter : ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) *
              randAdvantage P r hγ₀ hγ₁ (π θ) s a =
            ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a * (π θ' s a).toReal := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, sum_mul_randAdvantage_eq_zero, sub_zero,
            mul_comm (randAdvantage P r hγ₀ hγ₁ (π θ) s _)]
        simp_rw [mul_comm ((π θ' s _).toReal) (randAdvantage P r hγ₀ hγ₁ (π θ) s _)]
        rw [hcenter, ← sub_mul]
      rw [Real.norm_eq_abs, hsub_eq, abs_mul, abs_of_nonneg (one_div_nonneg.mpr h1sub_pos.le)]
      have hvis : ∑ s : S, |(discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s| ≤
          (γ / (1 - γ)) * Sdiff θ' := by
        have hlip := sum_abs_toReal_discountedVisitation_sub_le P hγ₀ hγ₁ ρ (π θ) (π θ')
        have hcomm : ∑ s : S, |(discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s| =
            ∑ s : S, |d s - (discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal| :=
          Finset.sum_congr rfl fun s _ ↦ abs_sub_comm _ _
        rw [hcomm]
        refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hγ₀ h1sub_pos.le))
        calc
          ∑ s : S, d s * ∑ a : A, |(π θ s a).toReal - (π θ' s a).toReal|
            = ∑ s : S, d s * ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal| :=
              Finset.sum_congr rfl fun s _ ↦ congr_arg (d s * ·)
                (Finset.sum_congr rfl fun a _ ↦ abs_sub_comm _ _)
          _ ≤ ∑ s : S, d s * Sdiff θ' := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hSdiff_row θ' s) ENNReal.toReal_nonneg
          _ = Sdiff θ' := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hinner_bd : ∀ s : S,
          |∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a| ≤ C_A * Sdiff θ' :=
        fun s ↦ calc
          |∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a|
            ≤ ∑ a : A, |((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal| * C_A :=
              Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_le s a) (abs_nonneg _)
          _ = C_A * ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal| := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ C_A * Sdiff θ' := mul_le_mul_of_nonneg_left (hSdiff_row θ' s) hC_A_nn
      have hsum_bd : |∑ s : S, ((discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s) *
            ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a| ≤
          ((γ / (1 - γ)) * Sdiff θ') * (C_A * Sdiff θ') := by
        calc
          |∑ s : S, ((discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s) *
              ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a|
            ≤ ∑ s : S, |((discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s) *
                ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : S, |(discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s| *
                (C_A * Sdiff θ') :=
              Finset.sum_le_sum fun s _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner_bd s) (abs_nonneg _)
          _ = (∑ s : S, |(discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s|) *
                (C_A * Sdiff θ') := (Finset.sum_mul _ _ _).symm
          _ ≤ ((γ / (1 - γ)) * Sdiff θ') * (C_A * Sdiff θ') :=
              mul_le_mul_of_nonneg_right hvis (mul_nonneg hC_A_nn
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have h1sub_ne : 1 - γ ≠ 0 := h1sub_pos.ne'
      calc
        (1 / (1 - γ)) * |∑ s : S, ((discountedVisitation P hγ₀ hγ₁ ρ (π θ') s).toReal - d s) *
            ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * Aθ s a|
          ≤ (1 / (1 - γ)) * (((γ / (1 - γ)) * Sdiff θ') * (C_A * Sdiff θ')) :=
            mul_le_mul_of_nonneg_left hsum_bd (one_div_nonneg.mpr h1sub_pos.le)
        _ = (γ * C_A / (1 - γ) ^ 2) * (Sdiff θ' * Sdiff θ') := by field_simp
  have hrem_littleO : (fun θ' ↦ (f θ' - f θ) - (g θ' - g θ)) =o[𝓝 θ] (fun θ' ↦ θ' - θ) := by
    have hbigO : (fun θ' ↦ (f θ' - f θ) - (g θ' - g θ)) =O[𝓝 θ] (fun θ' ↦ Sdiff θ' * Sdiff θ') :=
      Asymptotics.IsBigO.of_bound (γ * C_A / (1 - γ) ^ 2) (Filter.Eventually.of_forall fun θ' ↦ by
        refine (hrem_bound θ').trans_eq ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)])
    exact hbigO.trans_isLittleO hSdiff_sq_littleO
  refine HasFDerivAt.of_isLittleO ?_
  have hadd := hrem_littleO.add hg_littleO
  refine hadd.congr_left fun θ' ↦ by ring

/-- Differentiable Policy Gradient Theorem (action-value $Q^\pi$ form):
if each coordinate $\theta' \mapsto \pi_{\theta'}(a \mid s)$ has Fr\'echet derivative $D_{s, a}$
at $\theta$, then $\theta' \mapsto v^{\pi_{\theta'}}(\rho)$ is Fr\'echet differentiable at $\theta$
with derivative $\frac{1}{1 - \gamma} \sum_{s \in S} d_\rho^{\pi_\theta}(s) \sum_{a \in A}
Q^{\pi_\theta}(s, a)\,D_{s, a}$. -/
theorem hasFDerivAt_weightedPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : E → S → PMF A) (ρ : PMF S) {θ : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (D s a) θ) :
    HasFDerivAt (fun θ' ↦ weightedPolicyValue P r hγ₀ hγ₁ (π θ') ρ)
      ((1 / (1 - γ)) • ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ (π θ) s).toReal •
        ∑ a : A, randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a)
      θ := by
  have heq : ∀ s : S,
      ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a • D s a =
        ∑ a : A, randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a := fun s ↦ by
    have hsub : ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a • D s a =
        (∑ a : A, randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a) -
          ∑ a : A, randPolicyValue P r hγ₀ hγ₁ (π θ) s • D s a := by
      calc
        ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a • D s a
          = ∑ a : A, (randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a -
              randPolicyValue P r hγ₀ hγ₁ (π θ) s • D s a) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [randAdvantage_apply]
              exact sub_smul (randActionValue P r hγ₀ hγ₁ (π θ) s a)
                (randPolicyValue P r hγ₀ hγ₁ (π θ) s) (D s a)
        _ = (∑ a : A, randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a) -
              ∑ a : A, randPolicyValue P r hγ₀ hγ₁ (π θ) s • D s a :=
            Finset.sum_sub_distrib (fun a ↦ randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a)
              (fun a ↦ randPolicyValue P r hγ₀ hγ₁ (π θ) s • D s a)
    rw [hsub, ← Finset.smul_sum, sum_policy_fderiv_eq_zero π hD s, smul_zero, sub_zero]
  simpa only [heq] using hasFDerivAt_weightedPolicyValue_advantage P r hγ₀ hγ₁ π ρ hD

/-- Pointwise differentiable Policy Gradient Theorem (advantage form) at a fixed starting state
$s_0 \in S$. -/
theorem hasFDerivAt_randPolicyValue_advantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : E → S → PMF A) (s₀ : S) {θ : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (D s a) θ) :
    HasFDerivAt (fun θ' ↦ randPolicyValue P r hγ₀ hγ₁ (π θ') s₀)
      ((1 / (1 - γ)) • ∑ s : S, (discountedVisitation P hγ₀ hγ₁ (PMF.pure s₀) (π θ) s).toReal •
        ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a • D s a)
      θ := by
  simpa only [weightedPolicyValue_pure] using
    hasFDerivAt_weightedPolicyValue_advantage P r hγ₀ hγ₁ π (PMF.pure s₀) hD

/-- Pointwise differentiable Policy Gradient Theorem (action-value $Q^\pi$ form) at a fixed
starting state $s_0 \in S$. -/
theorem hasFDerivAt_randPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : E → S → PMF A) (s₀ : S) {θ : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (D s a) θ) :
    HasFDerivAt (fun θ' ↦ randPolicyValue P r hγ₀ hγ₁ (π θ') s₀)
      ((1 / (1 - γ)) • ∑ s : S, (discountedVisitation P hγ₀ hγ₁ (PMF.pure s₀) (π θ) s).toReal •
        ∑ a : A, randActionValue P r hγ₀ hγ₁ (π θ) s a • D s a)
      θ := by
  simpa only [weightedPolicyValue_pure] using
    hasFDerivAt_weightedPolicyValue P r hγ₀ hγ₁ π (PMF.pure s₀) hD

/-- One-dimensional Policy Gradient Theorem (advantage form) for scalar policy parameterizations
$\pi : \mathbb{R} \to S \to \Delta(A)$. -/
theorem hasDerivAt_weightedPolicyValue_advantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ℝ → S → PMF A) (ρ : PMF S) {θ : ℝ} {d : S → A → ℝ}
    (hd : ∀ s a, HasDerivAt (fun θ' ↦ (π θ' s a).toReal) (d s a) θ) :
    HasDerivAt (fun θ' ↦ weightedPolicyValue P r hγ₀ hγ₁ (π θ') ρ)
      ((1 / (1 - γ)) * ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ (π θ) s).toReal *
        ∑ a : A, randAdvantage P r hγ₀ hγ₁ (π θ) s a * d s a)
      θ := by
  have hF := hasFDerivAt_weightedPolicyValue_advantage P r hγ₀ hγ₁ π ρ
    (fun s a ↦ (hd s a).hasFDerivAt)
  simpa [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply] using hF.hasDerivAt

/-- One-dimensional Policy Gradient Theorem (action-value $Q^\pi$ form) for scalar policy
parameterizations $\pi : \mathbb{R} \to S \to \Delta(A)$. -/
theorem hasDerivAt_weightedPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ℝ → S → PMF A) (ρ : PMF S) {θ : ℝ} {d : S → A → ℝ}
    (hd : ∀ s a, HasDerivAt (fun θ' ↦ (π θ' s a).toReal) (d s a) θ) :
    HasDerivAt (fun θ' ↦ weightedPolicyValue P r hγ₀ hγ₁ (π θ') ρ)
      ((1 / (1 - γ)) * ∑ s : S, (discountedVisitation P hγ₀ hγ₁ ρ (π θ) s).toReal *
        ∑ a : A, randActionValue P r hγ₀ hγ₁ (π θ) s a * d s a)
      θ := by
  have hF := hasFDerivAt_weightedPolicyValue P r hγ₀ hγ₁ π ρ
    (fun s a ↦ (hd s a).hasFDerivAt)
  simpa [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply] using hF.hasDerivAt
end PolicyGradientTheorem

section PolicyGradientWitness
private noncomputable def witnessClamp (θ : ℝ) : ℝ := min 1 (max 0 θ)

private lemma witnessClamp_nonneg (θ : ℝ) : 0 ≤ witnessClamp θ :=
  le_min zero_le_one (le_max_left 0 θ)

private lemma witnessClamp_le_one (θ : ℝ) : witnessClamp θ ≤ 1 :=
  min_le_left 1 _

private lemma witnessClamp_eq_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    witnessClamp θ = θ := by
  dsimp [witnessClamp]
  rw [max_eq_right hθ.1.le, min_eq_right hθ.2.le]

private noncomputable def witnessPolicy (θ : ℝ) : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ PMF.ofFintype
    (fun a : Fin 2 ↦ ENNReal.ofReal (if a = 1 then witnessClamp θ else 1 - witnessClamp θ))
    (by
      rw [Fin.sum_univ_two]
      simp [← ENNReal.ofReal_add (sub_nonneg.mpr (witnessClamp_le_one θ)) (witnessClamp_nonneg θ)])

private lemma toReal_witnessPolicy (θ : ℝ) (s a : Fin 2) :
    (witnessPolicy θ s a).toReal = if a = 1 then witnessClamp θ else 1 - witnessClamp θ := by
  change (ENNReal.ofReal (if a = 1 then witnessClamp θ else 1 - witnessClamp θ)).toReal = _
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · exact witnessClamp_nonneg θ
  · exact sub_nonneg.mpr (witnessClamp_le_one θ)

private noncomputable def witnessMDPKernel : Fin 2 → Fin 2 → PMF (Fin 2) :=
  fun _ a ↦ PMF.pure a

private noncomputable def witnessMDPReward : Fin 2 → Fin 2 → ℝ :=
  fun _ a ↦ if a = 1 then 1 else 0

private lemma hasDerivAt_witnessPolicy (s a : Fin 2) :
    HasDerivAt (fun θ' ↦ (witnessPolicy θ' s a).toReal) (if a = 1 then 1 else -1) (1 / 2) := by
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
  fin_cases a
  · have hev : (fun θ' ↦ (witnessPolicy θ' s 0).toReal) =ᶠ[𝓝 (1 / 2 : ℝ)]
        (fun θ' : ℝ ↦ 1 - θ') :=
      Filter.eventually_of_mem hnhds fun θ' hθ' ↦ by
        dsimp only
        simp [toReal_witnessPolicy, witnessClamp_eq_of_mem_Ioo hθ']
    have hd0 : HasDerivAt (fun θ' : ℝ ↦ 1 - θ') (-1) (1 / 2) := by
      simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
    simpa using hd0.congr_of_eventuallyEq hev
  · have hev : (fun θ' ↦ (witnessPolicy θ' s 1).toReal) =ᶠ[𝓝 (1 / 2 : ℝ)] (fun θ' : ℝ ↦ θ') :=
      Filter.eventually_of_mem hnhds fun θ' hθ' ↦ by
        dsimp only
        simp [toReal_witnessPolicy, witnessClamp_eq_of_mem_Ioo hθ']
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq hev

private lemma witnessPolicy_randPolicyValue {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    randPolicyValue witnessMDPKernel witnessMDPReward hγ₀ hγ₁ (witnessPolicy θ) =
      fun _ ↦ 2 * θ := by
  symm
  refine randPolicyValue_unique witnessMDPKernel witnessMDPReward hγ₀ hγ₁ (witnessPolicy θ)
    (funext fun s ↦ ?_)
  rw [randPolicyBellmanOp_apply, Fin.sum_univ_two]
  simp only [bellmanActionVal_def, toReal_witnessPolicy, witnessClamp_eq_of_mem_Ioo hθ,
    witnessMDPKernel, witnessMDPReward, PMF.pure_apply, apply_ite ENNReal.toReal]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, ENNReal.toReal_one,
    ENNReal.toReal_zero, zero_add]
  ring

private lemma witnessPolicy_stateOccupancy {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    stateOccupancy witnessMDPKernel hγ₀ hγ₁
        (fun s₀ ↦ ((PMF.pure (0 : Fin 2)) s₀).toReal) (witnessPolicy (1 / 2)) =
      fun s ↦ if s = 0 then 3 / 2 else 1 / 2 := by
  symm
  refine stateOccupancy_unique witnessMDPKernel hγ₀ hγ₁
    (fun s₀ ↦ ((PMF.pure (0 : Fin 2)) s₀).toReal) (witnessPolicy (1 / 2)) (funext fun s' ↦ ?_)
  rw [occupancyAdjointOp_apply]
  fin_cases s' <;>
    · simp only [Fin.sum_univ_two, toReal_witnessPolicy,
        witnessClamp_eq_of_mem_Ioo (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num),
        witnessMDPKernel, PMF.pure_apply, apply_ite ENNReal.toReal]
      norm_num

/-- Concrete `Fin 2` witness certifying joint satisfiability of the differentiable Policy Gradient
Theorem hypotheses, strictly positive visitation on all states, strict policy improvement
$v^{\pi_{\theta_2}}(\rho) < v^{\pi_{\theta_1}}(\rho) < v^*(\rho)$, and a strictly nonzero policy
gradient. -/
theorem exists_policyGradient_witness_fin2 :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (π : ℝ → Fin 2 → PMF (Fin 2)) (d : Fin 2 → Fin 2 → ℝ) (θ₁ θ₂ : ℝ),
      (∀ s a, HasDerivAt (fun θ' ↦ (π θ' s a).toReal) (d s a) θ₂) ∧
      HasDerivAt
        (fun θ' ↦ weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (π θ') ρ)
        ((1 / (1 - (1 / 2 : ℝ))) * ∑ s : Fin 2,
          (discountedVisitation P (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) ρ (π θ₂) s).toReal *
            ∑ a : Fin 2,
              randAdvantage P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) < 1) (π θ₂) s a * d s a)
        θ₂ ∧
      ((1 / (1 - (1 / 2 : ℝ))) * ∑ s : Fin 2,
        (discountedVisitation P (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) ρ (π θ₂) s).toReal *
          ∑ a : Fin 2,
            randAdvantage P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1) (π θ₂) s a * d s a ≠ 0) ∧
      weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (π θ₂) ρ <
        weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (π θ₁) ρ ∧
      weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (π θ₁) ρ <
        weightedOptValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) ρ ∧
      0 < (discountedVisitation P (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) ρ (π θ₂) 0).toReal ∧
      0 < (discountedVisitation P (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) ρ (π θ₂) 1).toReal := by
  let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let ρ : PMF (Fin 2) := PMF.pure 0
  let d : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else -1
  refine ⟨witnessMDPKernel, witnessMDPReward, ρ, witnessPolicy, d, 3 / 4, 1 / 2,
    hasDerivAt_witnessPolicy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_weightedPolicyValue_advantage witnessMDPKernel witnessMDPReward hγ₀ hγ₁
      witnessPolicy ρ hasDerivAt_witnessPolicy
  · have hv := witnessPolicy_randPolicyValue (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
      (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    have hocc := witnessPolicy_stateOccupancy (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    have hadv0 : ∀ s : Fin 2,
        randAdvantage witnessMDPKernel witnessMDPReward hγ₀ hγ₁ (witnessPolicy (1 / 2)) s 0 =
          -(1 / 2) := fun s ↦ by
      rw [randAdvantage_apply, randActionValue_apply, bellmanActionVal_def, hv]
      simp [witnessMDPKernel, witnessMDPReward, PMF.pure_apply]; norm_num
    have hadv1 : ∀ s : Fin 2,
        randAdvantage witnessMDPKernel witnessMDPReward hγ₀ hγ₁ (witnessPolicy (1 / 2)) s 1 =
          1 / 2 := fun s ↦ by
      rw [randAdvantage_apply, randActionValue_apply, bellmanActionVal_def, hv]
      simp [witnessMDPKernel, witnessMDPReward, PMF.pure_apply]
    rw [Fin.sum_univ_two]
    dsimp only [ρ]
    simp only [toReal_discountedVisitation, hocc, Fin.sum_univ_two, hadv0, hadv1]
    simp [d]
    norm_num
  · have hv2 := witnessPolicy_randPolicyValue (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
      (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    have hv1 := witnessPolicy_randPolicyValue (show (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
      (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    simp only [weightedPolicyValue_pure, ρ, hv2, hv1]
    norm_num
  · have hv1 := witnessPolicy_randPolicyValue (show (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
      (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    have hopt : optValue witnessMDPKernel witnessMDPReward hγ₀ hγ₁ = fun _ ↦ 2 := by
      symm
      refine optValue_unique witnessMDPKernel witnessMDPReward hγ₀ hγ₁ (funext fun s ↦ ?_)
      rw [optBellmanOp_apply]
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
        fin_cases a
        · simp [bellmanActionVal_def, witnessMDPKernel, witnessMDPReward, PMF.pure_apply]
        · simp [bellmanActionVal_def, witnessMDPKernel, witnessMDPReward, PMF.pure_apply]; norm_num
      · refine Finset.le_sup'_of_le _ (Finset.mem_univ (1 : Fin 2)) ?_
        simp [bellmanActionVal_def, witnessMDPKernel, witnessMDPReward, PMF.pure_apply]; norm_num
    simp only [weightedPolicyValue_pure, weightedOptValue_pure, ρ, hv1, hopt]
    norm_num
  · rw [toReal_discountedVisitation, witnessPolicy_stateOccupancy]; norm_num
  · rw [toReal_discountedVisitation, witnessPolicy_stateOccupancy]; norm_num
end PolicyGradientWitness

end ProbabilityTheory

end
end
