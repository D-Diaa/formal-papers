/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Control.WeightedSupSpace
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bayesian Partially Observable Markov Decision Processes: Belief Bellman Contractions and Regret

Operator-theoretic foundations for finite-state, finite-observation, finite-action discounted
Bayesian partially observable Markov decision processes (POMDPs) on canonical `Mathlib` and
`TauCeti` probability mass functions (`PMF`), weighted supremum-norm belief value spaces
`BeliefValueFun S = WeightedSupFun (PMF S) (fun _ ↦ 1)`, and Banach contractions
(`ContractingWith`): observation marginals, predicted prior beliefs, Bayesian posterior belief
updates with zero-denominator fallback, Bayes posterior consistency, belief-space Bellman operators,
linear value-iteration convergence, verification bounds, POMDP regret relative to the underlying
MDP optimal value `optValue`, and non-vacuity witnesses on `Bool`.

## Main declarations

* `PaperLib.ProbabilityTheory.BeliefValueFun`, `PaperLib.ProbabilityTheory.instIsPosWeightOne`,
  `PaperLib.ProbabilityTheory.pomdpConstFun`, `PaperLib.ProbabilityTheory.pomdpObsMarginal`,
  `PaperLib.ProbabilityTheory.pomdpPredBelief`, `PaperLib.ProbabilityTheory.pomdpPosteriorBelief`,
  `PaperLib.ProbabilityTheory.pomdpBeliefReward`, `PaperLib.ProbabilityTheory.pomdpActionVal`,
  `PaperLib.ProbabilityTheory.pomdpRewardPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.pomdpDetPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.pomdpOptBellmanOp`,
  `PaperLib.ProbabilityTheory.pomdpRewardGreedyPolicy`: belief value space, belief kernels,
  reward, Bellman operators, and greedy policy.
* `PaperLib.ProbabilityTheory.sum_pomdpObsMarginal_mul_pomdpPosteriorBelief`,
  `PaperLib.ProbabilityTheory.sum_pomdpObsMarginal_mul_pomdpPosteriorBelief_stationary`,
  `PaperLib.ProbabilityTheory.pomdpPosteriorBelief_stationary_pure`,
  `PaperLib.ProbabilityTheory.pomdpRewardPolicyValue`,
  `PaperLib.ProbabilityTheory.pomdpOptValue`,
  `PaperLib.ProbabilityTheory.pomdpRewardPolicyValue_le_pomdpOptValue`,
  `PaperLib.ProbabilityTheory.norm_iterate_pomdpOptBellmanOp_sub_pomdpOptValue_le`,
  `PaperLib.ProbabilityTheory.pomdpOptValue_le_of_pomdpOptBellmanOp_le`,
  `PaperLib.ProbabilityTheory.le_pomdpOptValue_of_le_pomdpOptBellmanOp`,
  `PaperLib.ProbabilityTheory.beliefMdpOptValue`, `PaperLib.ProbabilityTheory.pomdpRegret`,
  `PaperLib.ProbabilityTheory.pomdpOptRegret`, `PaperLib.ProbabilityTheory.pomdpOptRegret_nonneg`,
  `PaperLib.ProbabilityTheory.pomdpOptRegret_le_pomdpRegret`,
  `PaperLib.ProbabilityTheory.pomdpOptRegret_pure`,
  `PaperLib.ProbabilityTheory.exists_pomdpOptValue_witness_bool`,
  `PaperLib.ProbabilityTheory.exists_not_pomdpRewardPolicyValue_opt_bool`: Bayes consistency,
  Bellman contractions, fixed points, value iteration, verification bounds, regret, and `Bool`
  witnesses.

## References

* K. J. Åström, *Optimal control of Markov processes with incomplete state information*,
  Journal of Mathematical Analysis and Applications (1965), DOI: `10.1016/0022-247x(65)90154-x`.
* W. S. Lovejoy, *Some Monotonicity Results for Partially Observed Markov Decision Processes*,
  Operations Research 35(5) (1987), 736–743, DOI: `10.1287/opre.35.5.736`.
* M. L. Puterman, *Markov Decision Processes*, Wiley, 1994, DOI: `10.1002/9780470316887`.
* O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes*, Springer, 1996,
  DOI: `10.1007/978-1-4612-0729-0`.
* O. Hernández-Lerma and J. B. Lasserre, *Further Topics on Discrete-Time Markov Control
  Processes*, Springer, 1999, DOI: `10.1007/978-1-4612-0561-6`.
* V. Krishnamurthy and B. Wahlberg, *Partially Observed Markov Decision Process Multiarmed
  Bandits—Structural Results*, Mathematics of Operations Research 34(2) (2009), 287–302,
  DOI: `10.1287/moor.1080.0371`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

noncomputable section

private lemma sum_pure_toReal_mul {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ) :
    ∑ a : α, (PMF.pure a₀ a).toReal * f a = f a₀ := by
  refine (Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_)
    (fun hmem ↦ (hmem (Finset.mem_univ a₀)).elim)).trans ?_
  · rw [PMF.pure_apply_of_ne a₀ a ha, ENNReal.toReal_zero, zero_mul]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

private lemma bind_apply_toReal {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β) (y : β) :
    (p.bind f y).toReal = ∑ a : α, (p a).toReal * (f a y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top y)]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private lemma abs_sum_pmf_toReal_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {M : ℝ}
    (hf : ∀ i, |f i| ≤ M) : |∑ i : ι, (p i).toReal * f i| ≤ M := by
  calc |∑ i : ι, (p i).toReal * f i| ≤ ∑ i : ι, |(p i).toReal * f i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, (p i).toReal * |f i| :=
      Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ i : ι, (p i).toReal * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-! ### Belief Value Function Space -/

/-- Bounded real-valued value functions on `PMF S`, instantiated as
`WeightedSupFun (PMF S) (fun _ ↦ 1)`. -/
abbrev BeliefValueFun (S : Type*) := WeightedSupFun (PMF S) (fun _ ↦ 1)

/-- The constant unit weight `1` is strictly positive everywhere. -/
@[expose] instance instIsPosWeightOne {X : Type*} :
    MeasureTheory.IsPosWeight (fun _ : X ↦ (1 : ℝ)) where
  pos _ := zero_lt_one

/-- Norm bound characterization `‖V‖ ≤ C` on `BeliefValueFun S` for `0 ≤ C`. -/
lemma beliefValueFun_norm_le_iff {S : Type*} {V : BeliefValueFun S} {C : ℝ} (hC : 0 ≤ C) :
    ‖V‖ ≤ C ↔ ∀ b : PMF S, |V b| ≤ C := by
  simpa only [mul_one] using WeightedSupFun.norm_le_iff (v := fun _ : PMF S ↦ (1 : ℝ)) hC

/-- Pointwise bound `|V b| ≤ ‖V‖` on `BeliefValueFun S`. -/
lemma beliefValueFun_abs_apply_le_norm {S : Type*} (V : BeliefValueFun S) (b : PMF S) :
    |V b| ≤ ‖V‖ := by simpa only [mul_one] using WeightedSupFun.abs_apply_le_norm_mul V b

/-- Pointwise difference bound `|V b - W b| ≤ ‖V - W‖` on `BeliefValueFun S`. -/
lemma beliefValueFun_abs_sub_le_norm {S : Type*} (V W : BeliefValueFun S) (b : PMF S) :
    |V b - W b| ≤ ‖V - W‖ := by
  have h := WeightedSupFun.abs_sub_le_dist_mul V W b; rwa [dist_eq_norm, mul_one] at h

/-- Constant belief value function `b ↦ c` in `BeliefValueFun S`. -/
def pomdpConstFun (S : Type*) (c : ℝ) : BeliefValueFun S :=
  WeightedSupFun.ofFun (fun _ ↦ c) (abs_nonneg c) fun _ ↦ by rw [mul_one]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpConstFun`. -/
lemma pomdpConstFun_def (S : Type*) (c : ℝ) : pomdpConstFun S c =
    WeightedSupFun.ofFun (fun _ ↦ c) (abs_nonneg c) (fun _ ↦ by rw [mul_one]) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpConstFun`. -/
@[simp, grind =]
lemma pomdpConstFun_apply (S : Type*) (c : ℝ) (b : PMF S) : pomdpConstFun S c b = c := by rfl

/-! ### Bayesian Belief-Space Marginals, Predictions, and Posterior Updates -/

section BeliefUpdates
variable {S Y A : Type*}

/-- Observation marginal distribution $p_b(y \mid a) = \sum_{s \in S} b(s)\,O(y \mid s, a)$. -/
def pomdpObsMarginal (O : S → A → PMF Y) (b : PMF S) (a : A) : PMF Y := b.bind (fun s ↦ O s a)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpObsMarginal`. -/
lemma pomdpObsMarginal_def (O : S → A → PMF Y) (b : PMF S) (a : A) :
    pomdpObsMarginal O b a = b.bind (fun s ↦ O s a) := by rfl

/-- Finite-sum evaluation of `PaperLib.ProbabilityTheory.pomdpObsMarginal`. -/
@[simp, grind =]
lemma pomdpObsMarginal_apply [Fintype S] (O : S → A → PMF Y) (b : PMF S) (a : A) (y : Y) :
    pomdpObsMarginal O b a y = ∑ s : S, b s * O s a y := by
  rw [pomdpObsMarginal_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued finite-sum evaluation of `PaperLib.ProbabilityTheory.pomdpObsMarginal`. -/
lemma pomdpObsMarginal_toReal [Fintype S] (O : S → A → PMF Y) (b : PMF S) (a : A) (y : Y) :
    (pomdpObsMarginal O b a y).toReal = ∑ s : S, (b s).toReal * (O s a y).toReal :=
  bind_apply_toReal b (fun s ↦ O s a) y

/-- Evaluation of `PaperLib.ProbabilityTheory.pomdpObsMarginal` at `PMF.pure s`. -/
@[simp, grind =]
lemma pomdpObsMarginal_pure (O : S → A → PMF Y) (s : S) (a : A) :
    pomdpObsMarginal O (PMF.pure s) a = O s a := by rw [pomdpObsMarginal_def, PMF.pure_bind]

/-- One-step predicted prior belief $\hat{b}_a(s') = \sum_{s \in S} b(s)\,T(s' \mid s, a)$. -/
def pomdpPredBelief (T : S → A → PMF S) (b : PMF S) (a : A) : PMF S := b.bind (fun s ↦ T s a)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpPredBelief`. -/
lemma pomdpPredBelief_def (T : S → A → PMF S) (b : PMF S) (a : A) :
    pomdpPredBelief T b a = b.bind (fun s ↦ T s a) := by rfl

/-- Finite-sum evaluation of `PaperLib.ProbabilityTheory.pomdpPredBelief`. -/
@[simp, grind =]
lemma pomdpPredBelief_apply [Fintype S] (T : S → A → PMF S) (b : PMF S) (a : A) (s' : S) :
    pomdpPredBelief T b a s' = ∑ s : S, b s * T s a s' := by
  rw [pomdpPredBelief_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued finite-sum evaluation of `PaperLib.ProbabilityTheory.pomdpPredBelief`. -/
lemma pomdpPredBelief_toReal [Fintype S] (T : S → A → PMF S) (b : PMF S) (a : A) (s' : S) :
    (pomdpPredBelief T b a s').toReal = ∑ s : S, (b s).toReal * (T s a s').toReal :=
  bind_apply_toReal b (fun s ↦ T s a) s'

/-- Evaluation of `PaperLib.ProbabilityTheory.pomdpPredBelief` at `PMF.pure s`. -/
@[simp, grind =]
lemma pomdpPredBelief_pure (T : S → A → PMF S) (s : S) (a : A) :
    pomdpPredBelief T (PMF.pure s) a = T s a := by rw [pomdpPredBelief_def, PMF.pure_bind]

/-- In a stationary environment `T s _ = PMF.pure s`, the predicted belief equals `b`. -/
@[simp, grind =]
lemma pomdpPredBelief_stationary (b : PMF S) (a : A) :
    pomdpPredBelief (fun s _ ↦ PMF.pure s) b a = b := by rw [pomdpPredBelief_def, PMF.bind_pure]

/-- Bayesian posterior belief update
$b'_{ay}(s') = (\sum_{s \in S} b(s)\,O(y \mid s, a)\,T(s' \mid s, a)) / p_b(y \mid a)$,
falling back to `pomdpPredBelief T b a` when $p_b(y \mid a) = 0$. -/
def pomdpPosteriorBelief [Fintype S] (T : S → A → PMF S) (O : S → A → PMF Y)
    (b : PMF S) (a : A) (y : Y) : PMF S :=
  @dite _ (pomdpObsMarginal O b a y = 0)
    (Classical.propDecidable (pomdpObsMarginal O b a y = 0))
    (fun _ ↦ pomdpPredBelief T b a)
    (fun h ↦ PMF.ofFintype
      (fun s' ↦ (∑ s : S, b s * O s a y * T s a s') / pomdpObsMarginal O b a y)
      (by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_comm, pomdpObsMarginal_apply]
        have hsum : (∑ x : S, ∑ s' : S, b x * O x a y * T x a s') =
            ∑ x : S, b x * O x a y := Finset.sum_congr rfl fun s _ ↦ by
          rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (T s a).tsum_coe, mul_one]
        rw [hsum, ← pomdpObsMarginal_apply]
        exact ENNReal.mul_inv_cancel h ((pomdpObsMarginal O b a).apply_ne_top y)))

/-- When `pomdpObsMarginal O b a y = 0`, `pomdpPosteriorBelief` falls back to `pomdpPredBelief`. -/
lemma pomdpPosteriorBelief_eq_of_zero [Fintype S] {T : S → A → PMF S} {O : S → A → PMF Y}
    {b : PMF S} {a : A} {y : Y} (h : pomdpObsMarginal O b a y = 0) :
    pomdpPosteriorBelief T O b a y = pomdpPredBelief T b a := by
  unfold pomdpPosteriorBelief; exact dite_eq_left h

/-- Pointwise evaluation of `pomdpPosteriorBelief` on a zero-probability observation. -/
@[simp, grind =]
lemma pomdpPosteriorBelief_apply_of_zero [Fintype S] {T : S → A → PMF S} {O : S → A → PMF Y}
    {b : PMF S} {a : A} {y : Y} (h : pomdpObsMarginal O b a y = 0) (s' : S) :
    pomdpPosteriorBelief T O b a y s' = pomdpPredBelief T b a s' := by
  rw [pomdpPosteriorBelief_eq_of_zero h]

/-- Pointwise evaluation of `pomdpPosteriorBelief` on a positive-probability observation. -/
lemma pomdpPosteriorBelief_apply_of_ne_zero [Fintype S] {T : S → A → PMF S} {O : S → A → PMF Y}
    {b : PMF S} {a : A} {y : Y} (h : pomdpObsMarginal O b a y ≠ 0) (s' : S) :
    pomdpPosteriorBelief T O b a y s' =
      (∑ s : S, b s * O s a y * T s a s') / pomdpObsMarginal O b a y := by
  unfold pomdpPosteriorBelief; rw [dite_eq_right h, PMF.ofFintype_apply]

/-- Unconditional joint-marginal product identity in `ℝ≥0∞`. -/
lemma pomdpObsMarginal_mul_pomdpPosteriorBelief [Fintype S] (T : S → A → PMF S) (O : S → A → PMF Y)
    (b : PMF S) (a : A) (y : Y) (s' : S) :
    pomdpObsMarginal O b a y * pomdpPosteriorBelief T O b a y s' =
      ∑ s : S, b s * O s a y * T s a s' := by
  by_cases h : pomdpObsMarginal O b a y = 0
  · rw [h, zero_mul]; symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hle : b s * O s a y ≤ pomdpObsMarginal O b a y := by
      rw [pomdpObsMarginal_apply]
      exact Finset.single_le_sum (f := fun s : S ↦ b s * O s a y)
        (fun _ _ ↦ by positivity) (Finset.mem_univ s)
    rw [h, nonpos_iff_eq_zero] at hle; rw [hle, zero_mul]
  · rw [pomdpPosteriorBelief_apply_of_ne_zero h, div_eq_mul_inv, mul_left_comm,
      ENNReal.mul_inv_cancel h ((pomdpObsMarginal O b a).apply_ne_top y), mul_one]

/-- Real-valued joint-marginal product identity. -/
lemma pomdpObsMarginal_toReal_mul_pomdpPosteriorBelief_toReal [Fintype S]
    (T : S → A → PMF S) (O : S → A → PMF Y) (b : PMF S) (a : A) (y : Y) (s' : S) :
    (pomdpObsMarginal O b a y).toReal * (pomdpPosteriorBelief T O b a y s').toReal =
      ∑ s : S, (b s).toReal * (O s a y).toReal * (T s a s').toReal := by
  have h := congrArg ENNReal.toReal (pomdpObsMarginal_mul_pomdpPosteriorBelief T O b a y s')
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun s _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (b.apply_ne_top s) ((O s a).apply_ne_top y))
      ((T s a).apply_ne_top s')] at h
  exact h.trans (Finset.sum_congr rfl fun s _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_mul])

/-- Stationary posterior belief at `PMF.pure s` remains `PMF.pure s`. -/
@[simp, grind =]
lemma pomdpPosteriorBelief_stationary_pure [Fintype S] (O : S → A → PMF Y)
    (s : S) (a : A) (y : Y) :
    pomdpPosteriorBelief (fun s' _ ↦ PMF.pure s') O (PMF.pure s) a y = PMF.pure s := by
  by_cases h : pomdpObsMarginal O (PMF.pure s) a y = 0
  · rw [pomdpPosteriorBelief_eq_of_zero h, pomdpPredBelief_stationary]
  · ext s'; rw [pomdpPosteriorBelief_apply_of_ne_zero h, pomdpObsMarginal_pure]
    rw [pomdpObsMarginal_pure] at h
    rw [(Finset.sum_eq_single s' (fun x _ hx ↦ by
      rw [PMF.pure_apply_of_ne x s' hx.symm, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ s')).elim)).trans (by rw [PMF.pure_apply_self, mul_one])]
    rcases eq_or_ne s' s with rfl | hs
    · rw [PMF.pure_apply_self, one_mul, ENNReal.div_self h ((O s' a).apply_ne_top y)]
    · rw [PMF.pure_apply_of_ne s s' hs, zero_mul, ENNReal.zero_div]

/-- Bayes posterior consistency: averaging the updated posterior belief against the observation
marginal recovers the one-step predicted prior belief. -/
theorem sum_pomdpObsMarginal_mul_pomdpPosteriorBelief [Fintype S] [Fintype Y]
    (T : S → A → PMF S) (O : S → A → PMF Y) (b : PMF S) (a : A) (s' : S) :
    ∑ y : Y, (pomdpObsMarginal O b a y).toReal * (pomdpPosteriorBelief T O b a y s').toReal =
      (pomdpPredBelief T b a s').toReal := by
  simp_rw [pomdpObsMarginal_toReal_mul_pomdpPosteriorBelief_toReal]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (pomdpPredBelief_toReal T b a s').symm
  have hsum : (∑ y : Y, (b s).toReal * (O s a y).toReal * (T s a s').toReal) =
      ((b s).toReal * (T s a s').toReal) * ∑ y : Y, (O s a y).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsum, PMF.sum_toReal_eq_one, mul_one]

/-- Stationary Bayes posterior consistency: averaging the posterior belief against the
observation marginal recovers the prior belief $b(s')$. -/
theorem sum_pomdpObsMarginal_mul_pomdpPosteriorBelief_stationary [Fintype S] [Fintype Y]
    (O : S → A → PMF Y) (b : PMF S) (a : A) (s' : S) :
    ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      (pomdpPosteriorBelief (fun s _ ↦ PMF.pure s) O b a y s').toReal = (b s').toReal := by
  rw [sum_pomdpObsMarginal_mul_pomdpPosteriorBelief, pomdpPredBelief_stationary]

end BeliefUpdates

/-! ### Belief-Space Bellman Operators -/

section BeliefRewardAndActionVal
variable {S Y A : Type*} [Fintype S]

/-- Expected immediate reward $r_a^T b = \sum_{s \in S} b(s)\,r(s, a)$ at belief `b`. -/
def pomdpBeliefReward (r : S → A → ℝ) (b : PMF S) (a : A) : ℝ := ∑ s : S, (b s).toReal * r s a

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpBeliefReward`. -/
lemma pomdpBeliefReward_def (r : S → A → ℝ) (b : PMF S) (a : A) :
    pomdpBeliefReward r b a = ∑ s : S, (b s).toReal * r s a := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.pomdpBeliefReward` at `PMF.pure s`. -/
@[simp, grind =]
lemma pomdpBeliefReward_pure (r : S → A → ℝ) (s : S) (a : A) :
    pomdpBeliefReward r (PMF.pure s) a = r s a := sum_pure_toReal_mul s (fun s' ↦ r s' a)

/-- Uniform bound on `|pomdpBeliefReward r b a|` from a state-action bound on `r`. -/
lemma abs_pomdpBeliefReward_le {r : S → A → ℝ} {M : ℝ} (hr : ∀ s a, |r s a| ≤ M)
    (b : PMF S) (a : A) : |pomdpBeliefReward r b a| ≤ M :=
  abs_sum_pmf_toReal_mul_le b fun s ↦ hr s a

variable [Fintype Y]
/-- Belief-action Bellman evaluation
$Q_V(b, a) = r_a^T b + \gamma \sum_{y \in Y} p_b(y \mid a)\,V(b'_{ay})$. -/
def pomdpActionVal (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) (b : PMF S) (a : A) : ℝ :=
  pomdpBeliefReward r b a +
    γ * ∑ y : Y, (pomdpObsMarginal O b a y).toReal * V (pomdpPosteriorBelief T O b a y)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpActionVal`. -/
lemma pomdpActionVal_def (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) (b : PMF S) (a : A) :
    pomdpActionVal T O r γ V b a = pomdpBeliefReward r b a +
      γ * ∑ y : Y, (pomdpObsMarginal O b a y).toReal * V (pomdpPosteriorBelief T O b a y) := by rfl

/-- For $\gamma \ge 0$, `pomdpActionVal` is monotone in `V`. -/
lemma pomdpActionVal_mono (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {V W : BeliefValueFun S} (hVW : V ≤ W) (b : PMF S) (a : A) :
    pomdpActionVal T O r γ V b a ≤ pomdpActionVal T O r γ W b a := by
  rw [pomdpActionVal_def, pomdpActionVal_def]; gcongr with y; exact hVW _

/-- Shifting `V` by a constant `c` shifts `pomdpActionVal` by `γ * c`. -/
lemma pomdpActionVal_add_const (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
    (γ : ℝ) (V : BeliefValueFun S) (c : ℝ) (b : PMF S) (a : A) :
    pomdpActionVal T O r γ (V + pomdpConstFun S c) b a =
      pomdpActionVal T O r γ V b a + γ * c := by
  rw [pomdpActionVal_def, pomdpActionVal_def]
  have hsum : (∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      (V + pomdpConstFun S c) (pomdpPosteriorBelief T O b a y)) =
      (∑ y : Y, (pomdpObsMarginal O b a y).toReal * V (pomdpPosteriorBelief T O b a y)) + c := by
    simp_rw [WeightedSupFun.coe_add, pomdpConstFun_apply, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hsum]; ring

private lemma abs_pomdpActionVal_le [Fintype A] (T : S → A → PMF S) (O : S → A → PMF Y)
    (r : S → A → ℝ) (γ : ℝ) (V : BeliefValueFun S) (b : PMF S) (a : A) :
    |pomdpActionVal T O r γ V b a| ≤ (∑ s : S, ∑ a' : A, |r s a'|) + |γ| * ‖V‖ := by
  have hr : ∀ s a', |r s a'| ≤ ∑ s' : S, ∑ a'' : A, |r s' a''| := fun s a' ↦
    (Finset.single_le_sum (f := fun a'' : A ↦ |r s a''|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a')).trans
      (Finset.single_le_sum (f := fun s' : S ↦ ∑ a'' : A, |r s' a''|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
  have hfut := abs_sum_pmf_toReal_mul_le (pomdpObsMarginal O b a) fun y ↦
    beliefValueFun_abs_apply_le_norm V (pomdpPosteriorBelief T O b a y)
  rw [pomdpActionVal_def]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul]; exact add_le_add (abs_pomdpBeliefReward_le hr b a)
    (mul_le_mul_of_nonneg_left hfut (abs_nonneg γ))

end BeliefRewardAndActionVal

section FiniteBellmanDefs
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A]

/-- Randomized belief-policy Bellman operator $(T^\pi V)(b) = \sum_{a} \pi(a \mid b)\,Q_V(b, a)$. -/
def pomdpRewardPolicyBellmanOp (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (π : PMF S → PMF A) (V : BeliefValueFun S) : BeliefValueFun S :=
  WeightedSupFun.ofFun (C := (∑ s : S, ∑ a' : A, |r s a'|) + |γ| * ‖V‖)
    (fun b ↦ ∑ a : A, (π b a).toReal * pomdpActionVal T O r γ V b a)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity))
    fun b ↦ by
      rw [mul_one]; exact abs_sum_pmf_toReal_mul_le (π b) (abs_pomdpActionVal_le T O r γ V b)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpRewardPolicyBellmanOp`. -/
lemma pomdpRewardPolicyBellmanOp_def (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (π : PMF S → PMF A) (V : BeliefValueFun S) :
    (pomdpRewardPolicyBellmanOp T O r γ π V : PMF S → ℝ) =
      fun b ↦ ∑ a : A, (π b a).toReal * pomdpActionVal T O r γ V b a := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.pomdpRewardPolicyBellmanOp` at belief `b`. -/
@[simp, grind =]
lemma pomdpRewardPolicyBellmanOp_apply (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
    (γ : ℝ) (π : PMF S → PMF A) (V : BeliefValueFun S) (b : PMF S) :
    pomdpRewardPolicyBellmanOp T O r γ π V b =
      ∑ a : A, (π b a).toReal * pomdpActionVal T O r γ V b a := by rfl

/-- Deterministic belief-policy Bellman operator $(T^d V)(b) = Q_V(b, d(b))$. -/
def pomdpDetPolicyBellmanOp (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (d : PMF S → A) (V : BeliefValueFun S) : BeliefValueFun S :=
  pomdpRewardPolicyBellmanOp T O r γ (fun b ↦ PMF.pure (d b)) V

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpDetPolicyBellmanOp`. -/
lemma pomdpDetPolicyBellmanOp_def (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
    (γ : ℝ) (d : PMF S → A) (V : BeliefValueFun S) :
    pomdpDetPolicyBellmanOp T O r γ d V =
      pomdpRewardPolicyBellmanOp T O r γ (fun b ↦ PMF.pure (d b)) V := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.pomdpDetPolicyBellmanOp` at belief `b`. -/
@[simp, grind =]
lemma pomdpDetPolicyBellmanOp_apply (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
    (γ : ℝ) (d : PMF S → A) (V : BeliefValueFun S) (b : PMF S) :
    pomdpDetPolicyBellmanOp T O r γ d V b = pomdpActionVal T O r γ V b (d b) := by
  rw [pomdpDetPolicyBellmanOp_def, pomdpRewardPolicyBellmanOp_apply]
  exact sum_pure_toReal_mul (d b) (fun a ↦ pomdpActionVal T O r γ V b a)

/-- Evaluating `pomdpRewardPolicyBellmanOp` at `b ↦ PMF.pure (d b)` recovers
`pomdpDetPolicyBellmanOp`. -/
@[simp]
lemma pomdpRewardPolicyBellmanOp_pure (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
    (γ : ℝ) (d : PMF S → A) (V : BeliefValueFun S) :
    pomdpRewardPolicyBellmanOp T O r γ (fun b ↦ PMF.pure (d b)) V =
      pomdpDetPolicyBellmanOp T O r γ d V := by rfl

end FiniteBellmanDefs

section OptBellmanDefs
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A] [Nonempty A]

/-- Optimal POMDP Bellman operator $(T^* V)(b) = \max_{a \in A} Q_V(b, a)$. -/
def pomdpOptBellmanOp (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) : BeliefValueFun S :=
  WeightedSupFun.ofFun (C := (∑ s : S, ∑ a' : A, |r s a'|) + |γ| * ‖V‖)
    (fun b ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pomdpActionVal T O r γ V b a))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity))
    fun b ↦ by
      rw [mul_one, abs_le]; obtain ⟨a₀⟩ := ‹Nonempty A›
      exact ⟨(abs_le.mp (abs_pomdpActionVal_le T O r γ V b a₀)).1.trans
          (Finset.le_sup' (fun a ↦ pomdpActionVal T O r γ V b a) (Finset.mem_univ a₀)),
        Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
          (abs_le.mp (abs_pomdpActionVal_le T O r γ V b a)).2⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpOptBellmanOp`. -/
lemma pomdpOptBellmanOp_def (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) : (pomdpOptBellmanOp T O r γ V : PMF S → ℝ) =
      fun b ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pomdpActionVal T O r γ V b a) := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.pomdpOptBellmanOp` at belief `b`. -/
@[simp, grind =]
lemma pomdpOptBellmanOp_apply (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) (b : PMF S) : pomdpOptBellmanOp T O r γ V b =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pomdpActionVal T O r γ V b a) := by rfl

/-- Every belief-action value is bounded above by `pomdpOptBellmanOp`. -/
lemma pomdpActionVal_le_pomdpOptBellmanOp (T : S → A → PMF S) (O : S → A → PMF Y)
    (r : S → A → ℝ) (γ : ℝ) (V : BeliefValueFun S) (b : PMF S) (a : A) :
    pomdpActionVal T O r γ V b a ≤ pomdpOptBellmanOp T O r γ V b :=
  Finset.le_sup' (fun a' ↦ pomdpActionVal T O r γ V b a') (Finset.mem_univ a)

/-- Every randomized policy Bellman operator is bounded above by `pomdpOptBellmanOp`. -/
lemma pomdpRewardPolicyBellmanOp_le_pomdpOptBellmanOp (T : S → A → PMF S) (O : S → A → PMF Y)
    (r : S → A → ℝ) (γ : ℝ) (π : PMF S → PMF A) (V : BeliefValueFun S) :
    pomdpRewardPolicyBellmanOp T O r γ π V ≤ pomdpOptBellmanOp T O r γ V := fun b ↦
  (pomdpRewardPolicyBellmanOp_apply T O r γ π V b).trans_le <|
    (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (pomdpActionVal_le_pomdpOptBellmanOp T O r γ V b a) ENNReal.toReal_nonneg).trans_eq <| by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Canonical deterministic greedy belief policy maximizing `pomdpActionVal`. -/
def pomdpRewardGreedyPolicy (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) : PMF S → A :=
  fun b ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ pomdpActionVal T O r γ V b a)).choose

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpRewardGreedyPolicy`. -/
lemma pomdpRewardGreedyPolicy_def (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ)
    (V : BeliefValueFun S) : pomdpRewardGreedyPolicy T O r γ V =
      fun b ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a ↦ pomdpActionVal T O r γ V b a)).choose := by rfl

/-- Evaluating `pomdpActionVal` at `pomdpRewardGreedyPolicy` attains the action supremum. -/
@[simp, grind =]
lemma pomdpActionVal_pomdpRewardGreedyPolicy (T : S → A → PMF S) (O : S → A → PMF Y)
    (r : S → A → ℝ) (γ : ℝ) (V : BeliefValueFun S) (b : PMF S) :
    pomdpActionVal T O r γ V b (pomdpRewardGreedyPolicy T O r γ V b) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pomdpActionVal T O r γ V b a) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ pomdpActionVal T O r γ V b a)).choose_spec.2.symm

end OptBellmanDefs

/-! ### Bellman Contractions, Fixed Points, Verification, and Value Iteration -/

section ContractionHelpers
variable {S : Type*}
private lemma sup'_univ_add_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a + c) =
      Finset.univ.sup' Finset.univ_nonempty f + c := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
      by linarith [Finset.le_sup' f (Finset.mem_univ a)]
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [ha]; exact Finset.le_sup' (fun a ↦ f a + c) (Finset.mem_univ a)

private lemma norm_beliefOp_sub_le_of_mono_add_const {F : BeliefValueFun S → BeliefValueFun S}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hmono : Monotone F)
    (hshift : ∀ (V : BeliefValueFun S) (c : ℝ),
      F (V + pomdpConstFun S c) = F V + pomdpConstFun S (γ * c))
    (V W : BeliefValueFun S) : ‖F V - F W‖ ≤ γ * ‖V - W‖ := by
  refine (beliefValueFun_norm_le_iff (mul_nonneg hγ₀ (norm_nonneg (V - W)))).mpr fun b ↦ ?_
  have hVW : V ≤ W + pomdpConstFun S ‖V - W‖ := fun b' ↦ by
    have hn := beliefValueFun_abs_sub_le_norm V W b'
    rw [WeightedSupFun.coe_add, pomdpConstFun_apply]; linarith [le_abs_self (V b' - W b')]
  have hWV : W ≤ V + pomdpConstFun S ‖V - W‖ := fun b' ↦ by
    have hn := beliefValueFun_abs_sub_le_norm W V b'; rw [norm_sub_rev] at hn
    rw [WeightedSupFun.coe_add, pomdpConstFun_apply]; linarith [le_abs_self (W b' - V b')]
  have hup := hmono hVW b; have hlo := hmono hWV b
  rw [hshift, WeightedSupFun.coe_add, pomdpConstFun_apply] at hup hlo
  rw [WeightedSupFun.coe_sub]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractingWith_beliefOp_of_norm_sub_le
    {F : BeliefValueFun S → BeliefValueFun S} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : ∀ V W : BeliefValueFun S, ‖F V - F W‖ ≤ γ * ‖V - W‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) F := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (F V) (F W) ≤ γ * dist V W; simpa only [dist_eq_norm] using hnorm V W

private lemma fixedPoint_beliefOp_le_of_op_le {F : BeliefValueFun S → BeliefValueFun S}
    {K : ℝ≥0} (hmono : Monotone F) (hf : ContractingWith K F)
    {V : BeliefValueFun S} (hV : F V ≤ V) : hf.fixedPoint F ≤ V := by
  have hiter : ∀ k : ℕ, F^[k] V ≤ V := fun k ↦ Nat.rec le_rfl
    (fun k ih ↦ Function.iterate_succ_apply' F k V ▸ (hmono ih).trans hV) k
  exact fun b ↦ le_of_tendsto'
    ((WeightedSupFun.continuous_apply b).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V))
    fun k ↦ hiter k b

private lemma le_fixedPoint_beliefOp_of_le_op {F : BeliefValueFun S → BeliefValueFun S}
    {K : ℝ≥0} (hmono : Monotone F) (hf : ContractingWith K F)
    {V : BeliefValueFun S} (hV : V ≤ F V) : V ≤ hf.fixedPoint F := by
  have hiter : ∀ k : ℕ, V ≤ F^[k] V := fun k ↦ Nat.rec le_rfl
    (fun k ih ↦ Function.iterate_succ_apply' F k V ▸ hV.trans (hmono ih)) k
  exact fun b ↦ ge_of_tendsto'
    ((WeightedSupFun.continuous_apply b).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V))
    fun k ↦ hiter k b
end ContractionHelpers

section PolicyContractions
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A]
  (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, `pomdpRewardPolicyBellmanOp` is monotone on `BeliefValueFun S`. -/
theorem pomdpRewardPolicyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : PMF S → PMF A) :
    Monotone (pomdpRewardPolicyBellmanOp T O r γ π) := fun _ _ hVW b ↦
  Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (pomdpActionVal_mono T O r hγ₀ hVW b a) ENNReal.toReal_nonneg

/-- Constant-shift equivariance $T^\pi(V + c\,\mathbf{1}) = T^\pi V + \gamma c\,\mathbf{1}$. -/
theorem pomdpRewardPolicyBellmanOp_add_const (γ : ℝ) (π : PMF S → PMF A) (V : BeliefValueFun S)
    (c : ℝ) : pomdpRewardPolicyBellmanOp T O r γ π (V + pomdpConstFun S c) =
      pomdpRewardPolicyBellmanOp T O r γ π V + pomdpConstFun S (γ * c) := by
  ext b
  rw [pomdpRewardPolicyBellmanOp_apply, WeightedSupFun.coe_add, pomdpRewardPolicyBellmanOp_apply,
    pomdpConstFun_apply]
  simp_rw [pomdpActionVal_add_const, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]

/-- Supremum-norm Lipschitz bound $\|T^\pi V - T^\pi W\| \le \gamma \|V - W\|$. -/
theorem norm_pomdpRewardPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : PMF S → PMF A)
    (V W : BeliefValueFun S) :
    ‖pomdpRewardPolicyBellmanOp T O r γ π V - pomdpRewardPolicyBellmanOp T O r γ π W‖ ≤
      γ * ‖V - W‖ :=
  norm_beliefOp_sub_le_of_mono_add_const hγ₀ (pomdpRewardPolicyBellmanOp_mono T O r hγ₀ π)
    (pomdpRewardPolicyBellmanOp_add_const T O r γ π) V W

/-- For $\gamma \in [0, 1)$, `pomdpRewardPolicyBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_pomdpRewardPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : PMF S → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (pomdpRewardPolicyBellmanOp T O r γ π) :=
  contractingWith_beliefOp_of_norm_sub_le hγ₀ hγ₁
    (norm_pomdpRewardPolicyBellmanOp_sub_le T O r hγ₀ π)

section PolicyFixedPoint
variable (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : PMF S → PMF A)
/-- Unique fixed-point belief value function $V^\pi \in \mathrm{BeliefValueFun}(S)$. -/
def pomdpRewardPolicyValue : BeliefValueFun S :=
  (contractingWith_pomdpRewardPolicyBellmanOp T O r hγ₀ hγ₁ π).fixedPoint
    (pomdpRewardPolicyBellmanOp T O r γ π)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpRewardPolicyValue`. -/
lemma pomdpRewardPolicyValue_def : pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π =
    (contractingWith_pomdpRewardPolicyBellmanOp T O r hγ₀ hγ₁ π).fixedPoint
      (pomdpRewardPolicyBellmanOp T O r γ π) := by rfl

/-- Fixed-point equation $T^\pi V^\pi = V^\pi$ for `pomdpRewardPolicyValue`. -/
@[simp, grind =]
theorem pomdpRewardPolicyBellmanOp_pomdpRewardPolicyValue : pomdpRewardPolicyBellmanOp T O r γ π
    (pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π) = pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π :=
  (contractingWith_pomdpRewardPolicyBellmanOp T O r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Uniqueness of `pomdpRewardPolicyValue` among fixed points of `pomdpRewardPolicyBellmanOp`. -/
theorem pomdpRewardPolicyValue_unique {V : BeliefValueFun S}
    (hV : pomdpRewardPolicyBellmanOp T O r γ π V = V) :
    V = pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π :=
  (contractingWith_pomdpRewardPolicyBellmanOp T O r hγ₀ hγ₁ π).fixedPoint_unique hV

/-- Superharmonic verification for $T^\pi$: if $T^\pi V \le V$, then $V^\pi \le V$. -/
theorem pomdpRewardPolicyValue_le_of_pomdpRewardPolicyBellmanOp_le {V : BeliefValueFun S}
    (hV : pomdpRewardPolicyBellmanOp T O r γ π V ≤ V) :
    pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π ≤ V :=
  fixedPoint_beliefOp_le_of_op_le (pomdpRewardPolicyBellmanOp_mono T O r hγ₀ π)
    (contractingWith_pomdpRewardPolicyBellmanOp T O r hγ₀ hγ₁ π) hV
end PolicyFixedPoint

/-- For $\gamma \ge 0$, `pomdpDetPolicyBellmanOp` is monotone on `BeliefValueFun S`. -/
theorem pomdpDetPolicyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : PMF S → A) :
    Monotone (pomdpDetPolicyBellmanOp T O r γ d) :=
  pomdpRewardPolicyBellmanOp_mono T O r hγ₀ (fun b ↦ PMF.pure (d b))

/-- Constant-shift equivariance $T^d(V + c\,\mathbf{1}) = T^d V + \gamma c\,\mathbf{1}$. -/
theorem pomdpDetPolicyBellmanOp_add_const (γ : ℝ) (d : PMF S → A) (V : BeliefValueFun S) (c : ℝ) :
    pomdpDetPolicyBellmanOp T O r γ d (V + pomdpConstFun S c) =
      pomdpDetPolicyBellmanOp T O r γ d V + pomdpConstFun S (γ * c) :=
  pomdpRewardPolicyBellmanOp_add_const T O r γ (fun b ↦ PMF.pure (d b)) V c

/-- Supremum-norm Lipschitz bound $\|T^d V - T^d W\| \le \gamma \|V - W\|$. -/
theorem norm_pomdpDetPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : PMF S → A)
    (V W : BeliefValueFun S) :
    ‖pomdpDetPolicyBellmanOp T O r γ d V - pomdpDetPolicyBellmanOp T O r γ d W‖ ≤ γ * ‖V - W‖ :=
  norm_pomdpRewardPolicyBellmanOp_sub_le T O r hγ₀ (fun b ↦ PMF.pure (d b)) V W

/-- For $\gamma \in [0, 1)$, `pomdpDetPolicyBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_pomdpDetPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : PMF S → A) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (pomdpDetPolicyBellmanOp T O r γ d) :=
  contractingWith_pomdpRewardPolicyBellmanOp T O r hγ₀ hγ₁ (fun b ↦ PMF.pure (d b))

end PolicyContractions

section OptContractions
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A] [Nonempty A]
  (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, `pomdpOptBellmanOp` is monotone on `BeliefValueFun S`. -/
theorem pomdpOptBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (pomdpOptBellmanOp T O r γ) :=
  fun _ _ hVW b ↦ Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    (pomdpActionVal_mono T O r hγ₀ hVW b a).trans
      (pomdpActionVal_le_pomdpOptBellmanOp T O r γ _ b a)

/-- Constant-shift equivariance $T^*(V + c\,\mathbf{1}) = T^* V + \gamma c\,\mathbf{1}$. -/
theorem pomdpOptBellmanOp_add_const (γ : ℝ) (V : BeliefValueFun S) (c : ℝ) :
    pomdpOptBellmanOp T O r γ (V + pomdpConstFun S c) =
      pomdpOptBellmanOp T O r γ V + pomdpConstFun S (γ * c) := by
  ext b; rw [pomdpOptBellmanOp_apply, WeightedSupFun.coe_add, pomdpOptBellmanOp_apply,
    pomdpConstFun_apply]
  simp_rw [pomdpActionVal_add_const]
  exact sup'_univ_add_const (fun a ↦ pomdpActionVal T O r γ V b a) (γ * c)

/-- Supremum-norm Lipschitz bound $\|T^* V - T^* W\| \le \gamma \|V - W\|$. -/
theorem norm_pomdpOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (V W : BeliefValueFun S) :
    ‖pomdpOptBellmanOp T O r γ V - pomdpOptBellmanOp T O r γ W‖ ≤ γ * ‖V - W‖ :=
  norm_beliefOp_sub_le_of_mono_add_const hγ₀ (pomdpOptBellmanOp_mono T O r hγ₀)
    (pomdpOptBellmanOp_add_const T O r γ) V W

/-- For $\gamma \in [0, 1)$, `pomdpOptBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_pomdpOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (pomdpOptBellmanOp T O r γ) :=
  contractingWith_beliefOp_of_norm_sub_le hγ₀ hγ₁ (norm_pomdpOptBellmanOp_sub_le T O r hγ₀)

section OptFixedPoint
variable (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
/-- Unique optimal POMDP belief value function $V^* \in \mathrm{BeliefValueFun}(S)$. -/
def pomdpOptValue : BeliefValueFun S :=
  (contractingWith_pomdpOptBellmanOp T O r hγ₀ hγ₁).fixedPoint (pomdpOptBellmanOp T O r γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpOptValue`. -/
lemma pomdpOptValue_def : pomdpOptValue T O r γ hγ₀ hγ₁ =
    (contractingWith_pomdpOptBellmanOp T O r hγ₀ hγ₁).fixedPoint
      (pomdpOptBellmanOp T O r γ) := by rfl

/-- Bellman optimality equation $T^* V^* = V^*$ for `pomdpOptValue`. -/
@[simp, grind =]
theorem pomdpOptBellmanOp_pomdpOptValue :
    pomdpOptBellmanOp T O r γ (pomdpOptValue T O r γ hγ₀ hγ₁) = pomdpOptValue T O r γ hγ₀ hγ₁ :=
  (contractingWith_pomdpOptBellmanOp T O r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Superharmonic verification for $T^*$: if $T^* V \le V$, then $V^* \le V$. -/
theorem pomdpOptValue_le_of_pomdpOptBellmanOp_le {V : BeliefValueFun S}
    (hV : pomdpOptBellmanOp T O r γ V ≤ V) : pomdpOptValue T O r γ hγ₀ hγ₁ ≤ V :=
  fixedPoint_beliefOp_le_of_op_le (pomdpOptBellmanOp_mono T O r hγ₀)
    (contractingWith_pomdpOptBellmanOp T O r hγ₀ hγ₁) hV

/-- Subharmonic verification for $T^*$: if $V \le T^* V$, then $V \le V^*$. -/
theorem le_pomdpOptValue_of_le_pomdpOptBellmanOp {V : BeliefValueFun S}
    (hV : V ≤ pomdpOptBellmanOp T O r γ V) : V ≤ pomdpOptValue T O r γ hγ₀ hγ₁ :=
  le_fixedPoint_beliefOp_of_le_op (pomdpOptBellmanOp_mono T O r hγ₀)
    (contractingWith_pomdpOptBellmanOp T O r hγ₀ hγ₁) hV

/-- Every randomized belief policy value satisfies $V^\pi \le V^*$. -/
theorem pomdpRewardPolicyValue_le_pomdpOptValue (π : PMF S → PMF A) :
    pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π ≤ pomdpOptValue T O r γ hγ₀ hγ₁ :=
  pomdpRewardPolicyValue_le_of_pomdpRewardPolicyBellmanOp_le T O r γ hγ₀ hγ₁ π
    ((pomdpRewardPolicyBellmanOp_le_pomdpOptBellmanOp T O r γ π _).trans_eq
      (pomdpOptBellmanOp_pomdpOptValue T O r γ hγ₀ hγ₁))

/-- Linear value-iteration convergence bound
$\|(T^*)^{(k)} V_0 - V^*\| \le \gamma^k \|V_0 - V^*\|$. -/
theorem norm_iterate_pomdpOptBellmanOp_sub_pomdpOptValue_le (V₀ : BeliefValueFun S) (k : ℕ) :
    ‖(pomdpOptBellmanOp T O r γ)^[k] V₀ - pomdpOptValue T O r γ hγ₀ hγ₁‖ ≤
      γ ^ k * ‖V₀ - pomdpOptValue T O r γ hγ₀ hγ₁‖ := by
  set VStar := pomdpOptValue T O r γ hγ₀ hγ₁
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖pomdpOptBellmanOp T O r γ ((pomdpOptBellmanOp T O r γ)^[k] V₀) - VStar‖
        = ‖pomdpOptBellmanOp T O r γ ((pomdpOptBellmanOp T O r γ)^[k] V₀) -
            pomdpOptBellmanOp T O r γ VStar‖ := by
          rw [pomdpOptBellmanOp_pomdpOptValue T O r γ hγ₀ hγ₁]
      _ ≤ γ * ‖(pomdpOptBellmanOp T O r γ)^[k] V₀ - VStar‖ :=
          norm_pomdpOptBellmanOp_sub_le T O r hγ₀ _ _
      _ ≤ γ * (γ ^ k * ‖V₀ - VStar‖) := mul_le_mul_of_nonneg_left ih hγ₀
      _ = γ ^ (k + 1) * ‖V₀ - VStar‖ := by rw [pow_succ', mul_assoc]

/-- Norm convergence of value iteration `(pomdpOptBellmanOp T O r γ)^[k] V₀ → pomdpOptValue`. -/
theorem tendsto_iterate_pomdpOptBellmanOp (V₀ : BeliefValueFun S) :
    Tendsto (fun k ↦ (pomdpOptBellmanOp T O r γ)^[k] V₀) atTop
      (𝓝 (pomdpOptValue T O r γ hγ₀ hγ₁)) :=
  (contractingWith_pomdpOptBellmanOp T O r hγ₀ hγ₁).tendsto_iterate_fixedPoint V₀
end OptFixedPoint

end OptContractions

/-! ### POMDP Regret Relative to the Underlying MDP -/

section Regret
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A] [Nonempty A]
  (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Expected underlying MDP optimal value $\bar{v}(b) = \sum_s b(s)\,V_{\mathrm{MDP}}^*(s)$. -/
def beliefMdpOptValue (b : PMF S) : ℝ := ∑ s : S, (b s).toReal * optValue T r hγ₀ hγ₁ s

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.beliefMdpOptValue`. -/
lemma beliefMdpOptValue_def (b : PMF S) :
    beliefMdpOptValue T r γ hγ₀ hγ₁ b = ∑ s : S, (b s).toReal * optValue T r hγ₀ hγ₁ s := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.beliefMdpOptValue` at `PMF.pure s`. -/
@[simp, grind =]
lemma beliefMdpOptValue_pure (s : S) :
    beliefMdpOptValue T r γ hγ₀ hγ₁ (PMF.pure s) = optValue T r hγ₀ hγ₁ s :=
  sum_pure_toReal_mul s (fun s' ↦ optValue T r hγ₀ hγ₁ s')

/-- POMDP regret $\mathcal{R}(\pi, b) = \bar{v}(b) - V^\pi(b)$ relative to the underlying MDP. -/
def pomdpRegret (π : PMF S → PMF A) (b : PMF S) : ℝ :=
  beliefMdpOptValue T r γ hγ₀ hγ₁ b - pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π b

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpRegret`. -/
lemma pomdpRegret_def (π : PMF S → PMF A) (b : PMF S) :
    pomdpRegret T O r γ hγ₀ hγ₁ π b =
      beliefMdpOptValue T r γ hγ₀ hγ₁ b - pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π b := by rfl

/-- Optimal POMDP regret $\mathcal{R}^*(b) = \bar{v}(b) - V^*(b)$ relative to the underlying MDP. -/
def pomdpOptRegret (b : PMF S) : ℝ :=
  beliefMdpOptValue T r γ hγ₀ hγ₁ b - pomdpOptValue T O r γ hγ₀ hγ₁ b

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpOptRegret`. -/
lemma pomdpOptRegret_def (b : PMF S) : pomdpOptRegret T O r γ hγ₀ hγ₁ b =
    beliefMdpOptValue T r γ hγ₀ hγ₁ b - pomdpOptValue T O r γ hγ₀ hγ₁ b := by rfl

/-- Nonnegativity of optimal POMDP regret: $0 \le \bar{v}(b) - V^*(b)$. -/
theorem pomdpOptRegret_nonneg (b : PMF S) : 0 ≤ pomdpOptRegret T O r γ hγ₀ hγ₁ b := by
  set vStar : S → ℝ := optValue T r hγ₀ hγ₁
  have hvStar_bdd : ∀ s : S, |vStar s| ≤ ∑ s' : S, |vStar s'| := fun s ↦
    Finset.single_le_sum (f := fun s' : S ↦ |vStar s'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
  let W : BeliefValueFun S := WeightedSupFun.ofFun (beliefMdpOptValue T r γ hγ₀ hγ₁)
    (Finset.sum_nonneg fun s _ ↦ abs_nonneg (vStar s))
    fun b' ↦ by rw [mul_one, beliefMdpOptValue_def]; exact abs_sum_pmf_toReal_mul_le b' hvStar_bdd
  have hsub : pomdpOptBellmanOp T O r γ W ≤ W := fun b' ↦ by
    rw [pomdpOptBellmanOp_apply, WeightedSupFun.ofFun_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [pomdpActionVal_def, pomdpBeliefReward_def]
    have hfut :
        (∑ y : Y, (pomdpObsMarginal O b' a y).toReal * W (pomdpPosteriorBelief T O b' a y)) =
          ∑ s : S, (b' s).toReal * ∑ s' : S, (T s a s').toReal * vStar s' := by
      dsimp only [W]; simp_rw [WeightedSupFun.ofFun_apply, beliefMdpOptValue_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ s' : S, (∑ y : Y, (pomdpObsMarginal O b' a y).toReal *
          ((pomdpPosteriorBelief T O b' a y s').toReal * vStar s')) =
          (∑ s : S, (b' s).toReal * (T s a s').toReal) * vStar s' := fun s' ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [sum_pomdpObsMarginal_mul_pomdpPosteriorBelief, pomdpPredBelief_toReal]
      refine (Finset.sum_congr rfl fun s' _ ↦ (hinner s').trans (Finset.sum_mul _ _ _)).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ mul_assoc _ _ _
    rw [hfut, Finset.mul_sum, ← Finset.sum_add_distrib, beliefMdpOptValue_def]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [mul_left_comm γ (b' s).toReal, ← mul_add, ← bellmanActionVal_def]
    exact mul_le_mul_of_nonneg_left ((bellmanActionVal_le_optBellmanOp T r γ vStar s a).trans_eq
      (congr_fun (optBellmanOp_optValue T r hγ₀ hγ₁) s)) ENNReal.toReal_nonneg
  rw [pomdpOptRegret_def]
  exact sub_nonneg.mpr (pomdpOptValue_le_of_pomdpOptBellmanOp_le T O r γ hγ₀ hγ₁ hsub b)

/-- Optimal POMDP regret bounds any policy's regret: $\mathcal{R}^*(b) \le \mathcal{R}(\pi, b)$. -/
theorem pomdpOptRegret_le_pomdpRegret (π : PMF S → PMF A) (b : PMF S) :
    pomdpOptRegret T O r γ hγ₀ hγ₁ b ≤ pomdpRegret T O r γ hγ₀ hγ₁ π b :=
  sub_le_sub_left (pomdpRewardPolicyValue_le_pomdpOptValue T O r γ hγ₀ hγ₁ π b) _

/-- Nonnegativity of POMDP regret for any policy $\pi$: $0 \le \mathcal{R}(\pi, b)$. -/
theorem pomdpRegret_nonneg (π : PMF S → PMF A) (b : PMF S) :
    0 ≤ pomdpRegret T O r γ hγ₀ hγ₁ π b :=
  (pomdpOptRegret_nonneg T O r γ hγ₀ hγ₁ b).trans
    (pomdpOptRegret_le_pomdpRegret T O r γ hγ₀ hγ₁ π b)

/-- In a stationary environment `T s _ = PMF.pure s`, optimal POMDP regret vanishes at
`PMF.pure s`. -/
theorem pomdpOptRegret_pure (s : S) :
    pomdpOptRegret (fun s' _ ↦ PMF.pure s') O r γ hγ₀ hγ₁ (PMF.pure s) = 0 := by
  let T₀ : S → A → PMF S := fun s' _ ↦ PMF.pure s'
  set vStar : S → ℝ := optValue T₀ r hγ₀ hγ₁
  set VStar : BeliefValueFun S := pomdpOptValue T₀ O r γ hγ₀ hγ₁
  have hv_fix :
      vStar s = (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r s a)) + γ * vStar s := by
    have h1 := congr_fun (optBellmanOp_optValue T₀ r hγ₀ hγ₁) s; rw [optBellmanOp_apply] at h1
    refine (h1.symm.trans ?_).trans (sup'_univ_add_const (fun a ↦ r s a) (γ * vStar s))
    congr 1; ext a; rw [bellmanActionVal_def, sum_pure_toReal_mul s (fun s' ↦ vStar s')]
  have hV_fix : VStar (PMF.pure s) =
      (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r s a)) + γ * VStar (PMF.pure s) := by
    have h1 := DFunLike.congr_fun
      (pomdpOptBellmanOp_pomdpOptValue T₀ O r γ hγ₀ hγ₁) (PMF.pure s)
    rw [pomdpOptBellmanOp_apply] at h1
    refine (h1.symm.trans ?_).trans (sup'_univ_add_const (fun a ↦ r s a) (γ * VStar (PMF.pure s)))
    congr 1; ext a; rw [pomdpActionVal_def, pomdpBeliefReward_pure]; dsimp only [T₀]
    simp_rw [pomdpPosteriorBelief_stationary_pure, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rfl
  have hdiff : (1 - γ) * (vStar s - VStar (PMF.pure s)) = 0 := by linarith
  rw [pomdpOptRegret_def, beliefMdpOptValue_pure]
  exact sub_eq_zero.mpr (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (sub_ne_zero.mpr hγ₁.ne')))

end Regret

/-! ### Concrete Non-Vacuity Witnesses on `Bool` -/

section BoolWitnesses
private def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun y : Bool ↦ ENNReal.ofReal (if y then p else 1 - p)) (by
    rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)])

private def boolBanditT : Bool → Bool → PMF Bool := fun s _ ↦ PMF.pure s

private def boolBanditO : Bool → Bool → PMF Bool := fun s a ↦
  if s = a then boolPMF (3 / 4) (by norm_num) (by norm_num)
  else boolPMF (1 / 4) (by norm_num) (by norm_num)

private def boolBanditR : Bool → Bool → ℝ := fun s a ↦ if s = a then 3 / 4 else 1 / 4

/-- Positive non-vacuity witness on `Bool`: in a symmetric two-state Bernoulli bandit at
$\gamma = 1/2$, there exists a belief policy attaining `pomdpOptValue` while the optimal POMDP
regret is strictly positive at the uniform prior belief. -/
theorem exists_pomdpOptValue_witness_bool :
    ∃ (T : Bool → Bool → PMF Bool) (O : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (π : PMF Bool → PMF Bool) (b : PMF Bool),
      pomdpRewardPolicyValue T O r (1 / 2) (by norm_num) (by norm_num) π =
        pomdpOptValue T O r (1 / 2) (by norm_num) (by norm_num) ∧
      0 < pomdpOptRegret T O r (1 / 2) (by norm_num) (by norm_num) b := by
  let VStar :=
    pomdpOptValue boolBanditT boolBanditO boolBanditR (1 / 2) (by norm_num) (by norm_num)
  let πStar : PMF Bool → PMF Bool :=
    fun b ↦ PMF.pure (pomdpRewardGreedyPolicy boolBanditT boolBanditO boolBanditR (1 / 2) VStar b)
  let b₀ : PMF Bool := boolPMF (1 / 2) (by norm_num) (by norm_num)
  refine ⟨boolBanditT, boolBanditO, boolBanditR, πStar, b₀, ?_, ?_⟩
  · symm; apply pomdpRewardPolicyValue_unique
    ext b
    rw [pomdpRewardPolicyBellmanOp_apply, sum_pure_toReal_mul,
      pomdpActionVal_pomdpRewardGreedyPolicy, ← pomdpOptBellmanOp_apply]
    exact DFunLike.congr_fun
      (pomdpOptBellmanOp_pomdpOptValue boolBanditT boolBanditO boolBanditR (1 / 2)
        (by norm_num) (by norm_num)) b
  · have hopt : ∀ s : Bool,
        optValue boolBanditT boolBanditR (γ := 1 / 2) (by norm_num) (by norm_num) s = 3 / 2 := by
      intro s
      have hfix : optBellmanOp boolBanditT boolBanditR (1 / 2) (fun _ ↦ 3 / 2) = fun _ ↦ 3 / 2 := by
        ext s'; rw [optBellmanOp_apply]; apply le_antisymm
        · exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
            rw [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
            fin_cases s' <;> fin_cases a <;> norm_num [boolBanditR]
        · exact (le_of_eq (by
            rw [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
            norm_num [boolBanditR])).trans (Finset.le_sup' _ (Finset.mem_univ s'))
      exact (congr_fun
        (optValue_unique boolBanditT boolBanditR (by norm_num) (by norm_num) hfix) s).symm
    have hleW : VStar ≤ pomdpConstFun Bool (3 / 2) :=
      pomdpOptValue_le_of_pomdpOptBellmanOp_le boolBanditT boolBanditO boolBanditR (1 / 2)
        (by norm_num) (by norm_num) fun b ↦ by
          rw [pomdpOptBellmanOp_apply, pomdpConstFun_apply]
          refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
          rw [pomdpActionVal_def]; simp_rw [pomdpConstFun_apply, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one, one_mul]
          linarith [(abs_le.mp (abs_pomdpBeliefReward_le (r := boolBanditR) (M := 3 / 4)
            (fun s' a' ↦ by fin_cases s' <;> fin_cases a' <;> norm_num [boolBanditR]) b a)).2]
    have hstep : VStar b₀ ≤ pomdpOptBellmanOp boolBanditT boolBanditO boolBanditR (1 / 2)
        (pomdpConstFun Bool (3 / 2)) b₀ :=
      (DFunLike.congr_fun (pomdpOptBellmanOp_pomdpOptValue boolBanditT boolBanditO boolBanditR
        (1 / 2) (by norm_num) (by norm_num)) b₀).symm.trans_le
        (pomdpOptBellmanOp_mono boolBanditT boolBanditO boolBanditR (by norm_num) hleW b₀)
    have hupper : pomdpOptBellmanOp boolBanditT boolBanditO boolBanditR (1 / 2)
        (pomdpConstFun Bool (3 / 2)) b₀ ≤ 5 / 4 := by
      rw [pomdpOptBellmanOp_apply]; refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [pomdpActionVal_def, pomdpBeliefReward_def, Fintype.sum_bool]
      simp_rw [pomdpConstFun_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      fin_cases a <;> norm_num [b₀, boolBanditR, boolPMF,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [pomdpOptRegret_def, beliefMdpOptValue_def]
    simp_rw [hopt, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; linarith

/-- Negative non-vacuity witness on `Bool`: a constant suboptimal policy fails to attain
`pomdpOptValue`. -/
theorem exists_not_pomdpRewardPolicyValue_opt_bool :
    ∃ (T : Bool → Bool → PMF Bool) (O : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (π : PMF Bool → PMF Bool),
      pomdpRewardPolicyValue T O r (1 / 2) (by norm_num) (by norm_num) π ≠
        pomdpOptValue T O r (1 / 2) (by norm_num) (by norm_num) := by
  let r₀ : Bool → Bool → ℝ := fun _ a ↦ if a then 1 else 0
  let πBad : PMF Bool → PMF Bool := fun _ ↦ PMF.pure false
  refine ⟨boolBanditT, boolBanditO, r₀, πBad, ?_⟩
  intro heq
  have hbad : pomdpRewardPolicyValue boolBanditT boolBanditO r₀ (1 / 2)
      (by norm_num) (by norm_num) πBad = 0 := by
    symm; apply pomdpRewardPolicyValue_unique
    ext b; rw [pomdpRewardPolicyBellmanOp_apply, sum_pure_toReal_mul]
    simp [pomdpActionVal_def, pomdpBeliefReward_def, r₀]
  have hopt2 : pomdpOptValue boolBanditT boolBanditO r₀ (1 / 2) (by norm_num) (by norm_num) =
      pomdpConstFun Bool 2 := by
    symm; refine (contractingWith_pomdpOptBellmanOp _ _ _ (by norm_num) (by norm_num))
      |>.fixedPoint_unique ?_
    ext b; rw [pomdpOptBellmanOp_apply, pomdpConstFun_apply]; apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [pomdpActionVal_def]; simp_rw [pomdpConstFun_apply, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul]
      linarith [(abs_le.mp (abs_pomdpBeliefReward_le (r := r₀) (M := 1)
        (fun _ a' ↦ by fin_cases a' <;> norm_num [r₀]) b a)).2]
    · refine (le_of_eq ?_).trans (Finset.le_sup'
        (fun a ↦ pomdpActionVal boolBanditT boolBanditO r₀ (1 / 2) (pomdpConstFun Bool 2) b a)
        (Finset.mem_univ true))
      rw [pomdpActionVal_def, pomdpBeliefReward_def]; simp_rw [r₀, ite_true, mul_one,
        pomdpConstFun_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; norm_num
  have hval := DFunLike.congr_fun heq (PMF.pure true)
  rw [hbad, hopt2, WeightedSupFun.coe_zero, pomdpConstFun_apply] at hval; norm_num at hval
end BoolWitnesses
end
end PaperLib.ProbabilityTheory
