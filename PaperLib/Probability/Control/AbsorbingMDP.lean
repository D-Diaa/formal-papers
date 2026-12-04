module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite Markov Decision Processes and Policy Iteration

This module develops the textbook foundations of finite absorbing Markov Decision Processes (MDPs)
and Policy Iteration ([Howard1960], [Puterman1994]) over a linearly ordered field, together with
analytic total-reward, average-reward, and reachability equivalences over `ℝ`, strictly under
standard Lean axioms.

## Main definitions

* `PaperLib.Probability.Control.AbsorbingMDP`: a finite MDP with designated sink states, transition
  probabilities, and immediate action rewards.
* `PaperLib.Probability.Control.AbsorbingMDP.Policy`: positional deterministic policies.
* `PaperLib.Probability.Control.AbsorbingMDP.transitionMatrix`,
  `PaperLib.Probability.Control.AbsorbingMDP.rewardVec`: policy-induced sub-stochastic transition
  matrix and reward vector.
* `PaperLib.Probability.Control.AbsorbingMDP.IsProper`: proper policies (absorbing into sinks with
  probability `1`, expressed algebraically by row sums of `P ^ m` strictly below `1`).
* `PaperLib.Probability.Control.AbsorbingMDP.val`,
  `PaperLib.Probability.Control.AbsorbingMDP.appeal`: total-reward state values and action appeals.
* `PaperLib.Probability.Control.AbsorbingMDP.Switchable`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsLocallyOptimal`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsGreedyStep`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsSimpleStep`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsTopologicalStep`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsDifferenceStep`: policy-iteration switching rules.
* `PaperLib.Probability.Control.AbsorbingMDP.withReachabilityReward`: reduction of the reachability
  objective to the total-reward objective.

## Main results

* `PaperLib.Probability.Control.AbsorbingMDP.isProper_of_rank`: rank-descent criterion for
  properness.
* `PaperLib.Probability.Control.AbsorbingMDP.IsProper.isUnit_one_sub`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsProper.inv_one_sub_nonneg`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsProper.one_le_inv_one_sub_diag`: algebraic
  invertibility and positivity of `(1 - P_π)⁻¹`.
* `PaperLib.Probability.Control.AbsorbingMDP.IsProper.val_eq_bellman`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsProper.val_eq_of_bellman`: existence and uniqueness
  of solutions to the Bellman policy-evaluation equations.
* `PaperLib.Probability.Control.AbsorbingMDP.IsProper.val_le_val_of_improve`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsProper.val_le_of_not_switchable`: Howard's policy
  improvement theorem and global optimality of locally optimal proper policies.
* `PaperLib.Probability.Control.AbsorbingMDP.IsProper.val_eq_tsum`,
  `PaperLib.Probability.Control.AbsorbingMDP.IsProper.tendsto_avgReward_zero`: over `ℝ`, `val`
  equals the expected total reward series `∑' t, (P_π ^ t *ᵥ r_π) s`, and the average-reward gain
  vanishes identically on proper policies so bias coincides with `val`.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960.
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994, ISBN 978-0-471-61977-2.
-/

public section

namespace PaperLib.Probability.Control

open Matrix

universe u v w

/-- A finite Markov Decision Process with state space `S`, available action sets `A s`,
designated terminal sink states `sinks`, transition probabilities `prob`, and immediate rewards
`reward`. Sink states have zero outgoing probabilities and zero rewards. -/
@[ext]
structure AbsorbingMDP (S : Type u) (A : S → Type v) (K : Type w)
    [Fintype S] [Semiring K] [PartialOrder K] where
  /-- Designated terminal (sink) states with no outgoing transitions or rewards. -/
  sinks : Finset S
  /-- Transition probability `prob s a s'` of reaching `s'` from `s` under action `a`. -/
  prob : (s : S) → A s → S → K
  /-- Immediate reward `reward s a` obtained by taking action `a` at state `s`. -/
  reward : (s : S) → A s → K
  /-- Every transition probability is nonnegative. -/
  prob_nonneg : ∀ s a s', 0 ≤ prob s a s'
  /-- At every non-sink state, transition probabilities sum to `1`. -/
  prob_sum : ∀ s, s ∉ sinks → ∀ a, ∑ s', prob s a s' = 1
  /-- Sink states have no outgoing transitions. -/
  prob_sink : ∀ s, s ∈ sinks → ∀ a s', prob s a s' = 0
  /-- Sink states yield zero immediate reward. -/
  reward_sink : ∀ s, s ∈ sinks → ∀ a, reward s a = 0

namespace AbsorbingMDP

/-- A deterministic positional policy selects an action at every state. -/
abbrev Policy (S : Type u) (A : S → Type v) : Type (max u v) := (s : S) → A s

section Basic

variable {S : Type u} {A : S → Type v} {K : Type w}
  [Fintype S] [Semiring K] [PartialOrder K]

/-- The sub-stochastic transition matrix `P_π` induced by policy `π`, with zero rows on sinks. -/
def transitionMatrix (M : AbsorbingMDP S A K) (π : Policy S A) : Matrix S S K :=
  Matrix.of fun s s' ↦ M.prob s (π s) s'

/-- The immediate reward vector `r_π` induced by policy `π`, vanishing on sinks. -/
def rewardVec (M : AbsorbingMDP S A K) (π : Policy S A) : S → K :=
  fun s ↦ M.reward s (π s)

@[simp]
theorem transitionMatrix_apply (M : AbsorbingMDP S A K) (π : Policy S A) (s s' : S) :
    M.transitionMatrix π s s' = M.prob s (π s) s' := by rfl

@[simp]
theorem rewardVec_apply (M : AbsorbingMDP S A K) (π : Policy S A) (s : S) :
    M.rewardVec π s = M.reward s (π s) := by rfl

theorem transitionMatrix_nonneg (M : AbsorbingMDP S A K) (π : Policy S A) (s s' : S) :
    0 ≤ M.transitionMatrix π s s' :=
  M.prob_nonneg s (π s) s'

theorem transitionMatrix_sink (M : AbsorbingMDP S A K) (π : Policy S A) {s : S} (hs : s ∈ M.sinks)
    (s' : S) : M.transitionMatrix π s s' = 0 :=
  M.prob_sink s hs (π s) s'

theorem rewardVec_sink (M : AbsorbingMDP S A K) (π : Policy S A) {s : S} (hs : s ∈ M.sinks) :
    M.rewardVec π s = 0 :=
  M.reward_sink s hs (π s)

/-- A policy `π` is **proper** if some finite power of its transition matrix has every row sum
strictly less than `1` (equivalently, every state reaches a sink with positive probability and
hence is absorbed with probability `1`). -/
def IsProper [DecidableEq S] (M : AbsorbingMDP S A K) (π : Policy S A) : Prop :=
  ∃ m : ℕ, ∀ s : S, ∑ s' : S, (M.transitionMatrix π ^ m) s s' < 1

end Basic

section OrderedSemiring

variable {S : Type u} {A : S → Type v} {K : Type w}
  [Fintype S] [DecidableEq S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq S] in
theorem transitionMatrix_rowSum_le_one (M : AbsorbingMDP S A K) (π : Policy S A) (s : S) :
    ∑ s' : S, M.transitionMatrix π s s' ≤ 1 := by
  by_cases hs : s ∈ M.sinks
  · simp [M.prob_sink s hs]
  · exact le_of_eq (M.prob_sum s hs (π s))

theorem transitionMatrix_pow_nonneg (M : AbsorbingMDP S A K) (π : Policy S A) :
    ∀ (t : ℕ) (s s' : S), 0 ≤ (M.transitionMatrix π ^ t) s s'
  | 0, s, s' => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | t + 1, s, s' => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (M.transitionMatrix_nonneg π s u) (transitionMatrix_pow_nonneg M π t u s')

theorem transitionMatrix_pow_rowSum_le_one (M : AbsorbingMDP S A K) (π : Policy S A) :
    ∀ (t : ℕ) (s : S), ∑ s' : S, (M.transitionMatrix π ^ t) s s' ≤ 1
  | 0, s => by
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_refl]
  | t + 1, s => by
    have hmul : ∀ s', (M.transitionMatrix π ^ (t + 1)) s s' =
        ∑ u, M.transitionMatrix π s u * (M.transitionMatrix π ^ t) u s' := fun s' ↦ by
      rw [pow_succ', Matrix.mul_apply]
    simp_rw [hmul]
    rw [Finset.sum_comm]
    calc ∑ u : S, ∑ s' : S, M.transitionMatrix π s u * (M.transitionMatrix π ^ t) u s'
        = ∑ u : S, M.transitionMatrix π s u * ∑ s' : S, (M.transitionMatrix π ^ t) u s' := by
          refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ u : S, M.transitionMatrix π s u * 1 := by
          refine Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (transitionMatrix_pow_rowSum_le_one M π t u)
              (M.transitionMatrix_nonneg π s u)
      _ = ∑ u : S, M.transitionMatrix π s u := by simp
      _ ≤ 1 := M.transitionMatrix_rowSum_le_one π s

theorem transitionMatrix_pow_rowSum_antitone (M : AbsorbingMDP S A K) (π : Policy S A)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (s : S) :
    ∑ s' : S, (M.transitionMatrix π ^ t₂) s s' ≤ ∑ s' : S, (M.transitionMatrix π ^ t₁) s s' := by
  induction t₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _hk ih =>
    refine le_trans ?_ ih
    have hmul : ∀ s', (M.transitionMatrix π ^ (k + 1)) s s' =
        ∑ u, (M.transitionMatrix π ^ k) s u * M.transitionMatrix π u s' := fun s' ↦ by
      rw [pow_succ, Matrix.mul_apply]
    simp_rw [hmul]
    rw [Finset.sum_comm]
    calc ∑ u : S, ∑ s' : S, (M.transitionMatrix π ^ k) s u * M.transitionMatrix π u s'
        = ∑ u : S, (M.transitionMatrix π ^ k) s u * ∑ s' : S, M.transitionMatrix π u s' := by
          refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ u : S, (M.transitionMatrix π ^ k) s u * 1 := by
          refine Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (M.transitionMatrix_rowSum_le_one π u)
              (M.transitionMatrix_pow_nonneg π k s u)
      _ = ∑ u : S, (M.transitionMatrix π ^ k) s u := by simp

omit [IsStrictOrderedRing K] in
theorem transitionMatrix_pow_sink (M : AbsorbingMDP S A K) (π : Policy S A) {s : S}
    (hs : s ∈ M.sinks) {t : ℕ} (ht : 1 ≤ t) (s' : S) :
    (M.transitionMatrix π ^ t) s s' = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_eq_zero fun u _ ↦ by rw [M.transitionMatrix_sink π hs, zero_mul]

/-- **Rank-descent criterion for proper policies**: if every non-sink state admits a
positive-probability transition either directly into a sink or to a state of strictly smaller rank,
then the policy is proper. -/
theorem isProper_of_rank (M : AbsorbingMDP S A K) (π : Policy S A) (rank : S → ℕ)
    (hstep : ∀ s, s ∉ M.sinks →
      ∃ s', 0 < M.prob s (π s) s' ∧ (s' ∈ M.sinks ∨ rank s' < rank s)) :
    M.IsProper π := by
  have hbound : ∀ r : ℕ, ∀ s : S, rank s ≤ r →
      ∑ s' : S, (M.transitionMatrix π ^ (r + 2)) s s' < 1 := by
    intro r
    induction r with
    | zero =>
      intro s hs
      by_cases hsink : s ∈ M.sinks
      · rw [Finset.sum_eq_zero fun s' _ ↦ M.transitionMatrix_pow_sink π hsink (by omega) s']
        exact zero_lt_one
      · obtain ⟨s₁, hpos, hs₁⟩ := hstep s hsink
        have hs₁_sink : s₁ ∈ M.sinks := hs₁.resolve_right (by omega)
        have hsum1 : ∑ s' : S, (M.transitionMatrix π ^ 1) s₁ s' = 0 :=
          Finset.sum_eq_zero fun s' _ ↦ M.transitionMatrix_pow_sink π hs₁_sink le_rfl s'
        have hmul : ∀ s', (M.transitionMatrix π ^ 2) s s' =
            ∑ u, M.transitionMatrix π s u * (M.transitionMatrix π ^ 1) u s' := fun s' ↦ by
          rw [pow_succ', Matrix.mul_apply]
        simp_rw [hmul]
        rw [Finset.sum_comm]
        have hrow : ∑ u : S, ∑ s' : S,
            M.transitionMatrix π s u * (M.transitionMatrix π ^ 1) u s' =
            ∑ u : S, M.transitionMatrix π s u * ∑ s' : S, (M.transitionMatrix π ^ 1) u s' :=
          Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
        rw [hrow]
        have hlt : ∑ u : S, M.transitionMatrix π s u * ∑ s' : S, (M.transitionMatrix π ^ 1) u s' <
            ∑ u : S, M.transitionMatrix π s u * 1 := by
          refine Finset.sum_lt_sum (fun u _ ↦ mul_le_mul_of_nonneg_left
            (M.transitionMatrix_pow_rowSum_le_one π 1 u) (M.transitionMatrix_nonneg π s u)) ?_
          refine ⟨s₁, Finset.mem_univ _, ?_⟩
          rw [hsum1, mul_zero, mul_one]
          exact hpos
        simpa [M.prob_sum s hsink (π s)] using hlt
    | succ r ih =>
      intro s hs
      by_cases hsink : s ∈ M.sinks
      · rw [Finset.sum_eq_zero fun s' _ ↦ M.transitionMatrix_pow_sink π hsink (by omega) s']
        exact zero_lt_one
      · obtain ⟨s₁, hpos, hs₁⟩ := hstep s hsink
        have hs₁_lt : ∑ s' : S, (M.transitionMatrix π ^ (r + 2)) s₁ s' < 1 := by
          rcases hs₁ with hs₁_sink | hrank
          · rw [Finset.sum_eq_zero fun s' _ ↦
              M.transitionMatrix_pow_sink π hs₁_sink (by omega) s']
            exact zero_lt_one
          · exact ih s₁ (by omega)
        have hmul : ∀ s', (M.transitionMatrix π ^ (r + 3)) s s' =
            ∑ u, M.transitionMatrix π s u * (M.transitionMatrix π ^ (r + 2)) u s' := fun s' ↦ by
          rw [pow_succ', Matrix.mul_apply]
        simp_rw [hmul]
        rw [Finset.sum_comm]
        have hrow : ∑ u : S, ∑ s' : S,
            M.transitionMatrix π s u * (M.transitionMatrix π ^ (r + 2)) u s' =
            ∑ u : S, M.transitionMatrix π s u *
              ∑ s' : S, (M.transitionMatrix π ^ (r + 2)) u s' :=
          Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
        rw [hrow]
        have hlt : ∑ u : S, M.transitionMatrix π s u *
              ∑ s' : S, (M.transitionMatrix π ^ (r + 2)) u s' <
            ∑ u : S, M.transitionMatrix π s u * 1 := by
          refine Finset.sum_lt_sum (fun u _ ↦ mul_le_mul_of_nonneg_left
            (M.transitionMatrix_pow_rowSum_le_one π (r + 2) u)
            (M.transitionMatrix_nonneg π s u)) ?_
          refine ⟨s₁, Finset.mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_left (by simpa using hs₁_lt) hpos
        simpa [M.prob_sum s hsink (π s)] using hlt
  refine ⟨Finset.univ.sup rank + 2, fun s ↦ hbound (Finset.univ.sup rank) s ?_⟩
  exact Finset.le_sup (f := rank) (Finset.mem_univ s)

/-! ### Invertibility and positivity of `(1 - P_π)⁻¹` -/

namespace IsProper

theorem mulVec_eq_zero_imp {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    {v : S → K} (hv : (1 - M.transitionMatrix π) *ᵥ v = 0) : v = 0 := by
  obtain ⟨m, hm⟩ := hπ
  have hP : M.transitionMatrix π *ᵥ v = v := by
    have : v - M.transitionMatrix π *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv
    exact (sub_eq_zero.mp this).symm
  have hPm : ∀ t : ℕ, (M.transitionMatrix π ^ t) *ᵥ v = v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hP]
  by_contra hvne
  have hne : (Finset.univ : Finset S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hvne
    ext s
    exact absurd (Finset.mem_univ s) (h ▸ Finset.notMem_empty s)
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s ↦ |v s|) hne
  have hpos : 0 < |v s₀| := by
    have : ∃ s, v s ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvne (funext hall)
    obtain ⟨s, hs⟩ := this
    exact lt_of_lt_of_le (abs_pos.mpr hs) (hs₀ s (Finset.mem_univ s))
  have hle : |v s₀| ≤ (∑ s' : S, (M.transitionMatrix π ^ m) s₀ s') * |v s₀| := by
    calc |v s₀| = |((M.transitionMatrix π ^ m) *ᵥ v) s₀| := by rw [hPm m]
      _ = |∑ s' : S, (M.transitionMatrix π ^ m) s₀ s' * v s'| := rfl
      _ ≤ ∑ s' : S, |(M.transitionMatrix π ^ m) s₀ s' * v s'| := Finset.abs_sum_le_sum_abs ..
      _ = ∑ s' : S, (M.transitionMatrix π ^ m) s₀ s' * |v s'| := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (M.transitionMatrix_pow_nonneg π m s₀ s')]
      _ ≤ ∑ s' : S, (M.transitionMatrix π ^ m) s₀ s' * |v s₀| := by
          refine Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ s'))
              (M.transitionMatrix_pow_nonneg π m s₀ s')
      _ = (∑ s' : S, (M.transitionMatrix π ^ m) s₀ s') * |v s₀| := (Finset.sum_mul ..).symm
  have hlt : (∑ s' : S, (M.transitionMatrix π ^ m) s₀ s') * |v s₀| < 1 * |v s₀| :=
    mul_lt_mul_of_pos_right (hm s₀) hpos
  linarith

theorem isUnit_one_sub {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π) :
    IsUnit (1 - M.transitionMatrix π) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hvne (hπ.mulVec_eq_zero_imp hv)

theorem mul_inv_one_sub {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π) :
    (1 - M.transitionMatrix π) * (1 - M.transitionMatrix π)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hπ.isUnit_one_sub)

theorem inv_one_sub_mul {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π) :
    (1 - M.transitionMatrix π)⁻¹ * (1 - M.transitionMatrix π) = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hπ.isUnit_one_sub)

/-- If `(1 - P_π) *ᵥ v ≥ 0` on a proper policy `π`, then `v ≥ 0`. -/
theorem nonneg_of_one_sub_mulVec_nonneg {M : AbsorbingMDP S A K} {π : Policy S A}
    (hπ : M.IsProper π) {v : S → K} (hv : ∀ s, 0 ≤ ((1 - M.transitionMatrix π) *ᵥ v) s) :
    ∀ s, 0 ≤ v s := by
  obtain ⟨m, hm⟩ := hπ
  have hstep : ∀ s, 0 ≤ v s - (M.transitionMatrix π *ᵥ v) s := fun s ↦ by
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv s
  have hiter : ∀ t : ℕ, ∀ s, (M.transitionMatrix π ^ t *ᵥ v) s ≤ v s := by
    intro t
    induction t with
    | zero => intro s; simp
    | succ t ih =>
      intro s
      have h1 : (M.transitionMatrix π ^ (t + 1) *ᵥ v) s =
          ∑ u, M.transitionMatrix π s u * (M.transitionMatrix π ^ t *ᵥ v) u := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
      rw [h1]
      have h2 : ∑ u, M.transitionMatrix π s u * (M.transitionMatrix π ^ t *ᵥ v) u ≤
          ∑ u, M.transitionMatrix π s u * v u :=
        Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (ih u) (M.transitionMatrix_nonneg π s u)
      have h3 : (M.transitionMatrix π *ᵥ v) s = ∑ u, M.transitionMatrix π s u * v u := rfl
      linarith [hstep s]
  by_contra hneg
  push Not at hneg
  obtain ⟨s₁, hs₁⟩ := hneg
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s₁, Finset.mem_univ s₁⟩
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ v hne
  have hv0 : v s₀ < 0 := lt_of_le_of_lt (hs₀ s₁ (Finset.mem_univ s₁)) hs₁
  have hge : (∑ s' : S, (M.transitionMatrix π ^ m) s₀ s') * v s₀ ≤
      (M.transitionMatrix π ^ m *ᵥ v) s₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ s'))
        (M.transitionMatrix_pow_nonneg π m s₀ s')
  have hle : (M.transitionMatrix π ^ m *ᵥ v) s₀ ≤ v s₀ := hiter m s₀
  have hlt : v s₀ < (∑ s' : S, (M.transitionMatrix π ^ m) s₀ s') * v s₀ := by
    have := mul_lt_mul_of_neg_right (hm s₀) hv0
    simpa using this
  linarith

/-- Every entry of `(1 - P_π)⁻¹` is nonnegative for a proper policy `π`. -/
theorem inv_one_sub_nonneg {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    (s s' : S) : 0 ≤ (1 - M.transitionMatrix π)⁻¹ s s' := by
  let v : S → K := fun u ↦ (1 - M.transitionMatrix π)⁻¹ u s'
  have hv : ∀ u, 0 ≤ ((1 - M.transitionMatrix π) *ᵥ v) u := by
    intro u
    have hmul : ((1 - M.transitionMatrix π) *ᵥ v) u =
        ((1 - M.transitionMatrix π) * (1 - M.transitionMatrix π)⁻¹) u s' := rfl
    rw [hmul, hπ.mul_inv_one_sub, Matrix.one_apply]
    split_ifs <;> norm_num
  exact hπ.nonneg_of_one_sub_mulVec_nonneg hv s

/-- Every diagonal entry of `(1 - P_π)⁻¹` is at least `1` for a proper policy `π`. -/
theorem one_le_inv_one_sub_diag {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    (s : S) : 1 ≤ (1 - M.transitionMatrix π)⁻¹ s s := by
  have heq := congr_fun (congr_fun hπ.mul_inv_one_sub s) s
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply_eq] at heq
  have hnonneg : 0 ≤ (M.transitionMatrix π * (1 - M.transitionMatrix π)⁻¹) s s := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (M.transitionMatrix_nonneg π s u) (hπ.inv_one_sub_nonneg u s)
  linarith

theorem inv_one_sub_sink {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    {s : S} (hs : s ∈ M.sinks) (s' : S) :
    (1 - M.transitionMatrix π)⁻¹ s s' = if s = s' then 1 else 0 := by
  have heq := congr_fun (congr_fun hπ.mul_inv_one_sub s) s'
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply] at heq
  have hzero : (M.transitionMatrix π * (1 - M.transitionMatrix π)⁻¹) s s' = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ ↦ by rw [M.transitionMatrix_sink π hs, zero_mul]
  linarith

end IsProper

/-! ### Value, appeal, Bellman equations, and Policy Improvement -/

/-- Total-reward value vector of policy `π`: `val π = (1 - P_π)⁻¹ *ᵥ r_π`. -/
noncomputable def val (M : AbsorbingMDP S A K) (π : Policy S A) : S → K :=
  (1 - M.transitionMatrix π)⁻¹ *ᵥ M.rewardVec π

/-- Action appeal of taking action `a` at state `s` under policy `π`:
`appeal π s a = r(s, a) + ∑ s', p(s' | s, a) * val π s'`. -/
noncomputable def appeal (M : AbsorbingMDP S A K) (π : Policy S A) (s : S) (a : A s) : K :=
  M.reward s a + ∑ s' : S, M.prob s a s' * M.val π s'

/-- A state `s` is switchable under `π` if it is non-sink and admits an action with strictly
greater appeal than `val π s`. -/
def Switchable (M : AbsorbingMDP S A K) (π : Policy S A) (s : S) : Prop :=
  s ∉ M.sinks ∧ ∃ a : A s, M.val π s < M.appeal π s a

/-- A policy `π` is locally optimal if no state is switchable. -/
def IsLocallyOptimal (M : AbsorbingMDP S A K) (π : Policy S A) : Prop :=
  ∀ s : S, ¬M.Switchable π s

/-- One step of Greedy (Howard's) Policy Iteration: every non-switchable state keeps its action,
and every switchable state switches to an action maximizing `appeal π s`. -/
def IsGreedyStep (M : AbsorbingMDP S A K) (π π' : Policy S A) : Prop :=
  ∀ s : S, (¬M.Switchable π s → π' s = π s) ∧
    (M.Switchable π s → ∀ a : A s, M.appeal π s a ≤ M.appeal π s (π' s))

/-- One step of Simple Policy Iteration under a linear ordering on `S`: switches the greatest
switchable state to an improving action, leaving all other states fixed. -/
def IsSimpleStep [LinearOrder S] (M : AbsorbingMDP S A K) (π π' : Policy S A) : Prop :=
  ∃ s : S, M.Switchable π s ∧ (∀ t : S, M.Switchable π t → t ≤ s) ∧
    M.val π s < M.appeal π s (π' s) ∧ ∀ t : S, t ≠ s → π' t = π t

/-- One step of Topological Policy Iteration given a topological component order `ord : S → ℕ`:
switches the greatest switchable state among those minimizing `ord`. -/
def IsTopologicalStep [LinearOrder S] (M : AbsorbingMDP S A K) (ord : S → ℕ)
    (π π' : Policy S A) : Prop :=
  ∃ s : S, M.Switchable π s ∧
    (∀ t : S, M.Switchable π t → ord s ≤ ord t) ∧
    (∀ t : S, M.Switchable π t → ord t = ord s → t ≤ s) ∧
    M.val π s < M.appeal π s (π' s) ∧ ∀ t : S, t ≠ s → π' t = π t

/-- One step of Difference Policy Iteration: switches a single switchable state and improving
action maximizing `appeal π s a - val π s`. -/
def IsDifferenceStep (M : AbsorbingMDP S A K) (π π' : Policy S A) : Prop :=
  ∃ s : S, M.Switchable π s ∧ M.val π s < M.appeal π s (π' s) ∧
    (∀ t : S, ∀ a : A t, M.appeal π t a - M.val π t ≤ M.appeal π s (π' s) - M.val π s) ∧
    ∀ t : S, t ≠ s → π' t = π t

omit [IsStrictOrderedRing K] in
theorem appeal_eq (M : AbsorbingMDP S A K) (π : Policy S A) (s : S) (a : A s) :
    M.appeal π s a = M.reward s a + ∑ s' : S, M.prob s a s' * M.val π s' := by rfl

omit [IsStrictOrderedRing K] in
theorem switchable_iff (M : AbsorbingMDP S A K) (π : Policy S A) (s : S) :
    M.Switchable π s ↔ s ∉ M.sinks ∧ ∃ a : A s, M.val π s < M.appeal π s a :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
theorem isLocallyOptimal_iff (M : AbsorbingMDP S A K) (π : Policy S A) :
    M.IsLocallyOptimal π ↔ ∀ s : S, ¬M.Switchable π s :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
theorem isGreedyStep_iff (M : AbsorbingMDP S A K) (π π' : Policy S A) :
    M.IsGreedyStep π π' ↔
      ∀ s : S, (¬M.Switchable π s → π' s = π s) ∧
        (M.Switchable π s → ∀ a : A s, M.appeal π s a ≤ M.appeal π s (π' s)) :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
theorem isSimpleStep_iff [LinearOrder S] (M : AbsorbingMDP S A K) (π π' : Policy S A) :
    M.IsSimpleStep π π' ↔
      ∃ s : S, M.Switchable π s ∧ (∀ t : S, M.Switchable π t → t ≤ s) ∧
        M.val π s < M.appeal π s (π' s) ∧ ∀ t : S, t ≠ s → π' t = π t :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
theorem isTopologicalStep_iff [LinearOrder S] (M : AbsorbingMDP S A K) (ord : S → ℕ)
    (π π' : Policy S A) :
    M.IsTopologicalStep ord π π' ↔
      ∃ s : S, M.Switchable π s ∧
        (∀ t : S, M.Switchable π t → ord s ≤ ord t) ∧
        (∀ t : S, M.Switchable π t → ord t = ord s → t ≤ s) ∧
        M.val π s < M.appeal π s (π' s) ∧ ∀ t : S, t ≠ s → π' t = π t :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
theorem isDifferenceStep_iff (M : AbsorbingMDP S A K) (π π' : Policy S A) :
    M.IsDifferenceStep π π' ↔
      ∃ s : S, M.Switchable π s ∧ M.val π s < M.appeal π s (π' s) ∧
        (∀ t : S, ∀ a : A t, M.appeal π t a - M.val π t ≤ M.appeal π s (π' s) - M.val π s) ∧
        ∀ t : S, t ≠ s → π' t = π t :=
  Iff.rfl

/-- A policy trajectory `πs` of length `k` under a step relation `step`. -/
def IsRun (step : Policy S A → Policy S A → Prop) (π₀ : Policy S A) (k : ℕ)
    (πs : ℕ → Policy S A) : Prop :=
  πs 0 = π₀ ∧ ∀ t < k, step (πs t) (πs (t + 1))

theorem isRun_iff {S : Type u} {A : S → Type v} (step : Policy S A → Policy S A → Prop)
    (π₀ : Policy S A) (k : ℕ) (πs : ℕ → Policy S A) :
    IsRun step π₀ k πs ↔ πs 0 = π₀ ∧ ∀ t < k, step (πs t) (πs (t + 1)) :=
  Iff.rfl

namespace IsProper

/-- **Bellman policy-evaluation equation**: for a proper policy `π`, `val π` satisfies
`val π s = r(s, π s) + ∑ s', p(s' | s, π s) * val π s'`. -/
theorem val_eq_bellman {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π) (s : S) :
    M.val π s = M.reward s (π s) + ∑ s' : S, M.prob s (π s) s' * M.val π s' := by
  have hmul : (1 - M.transitionMatrix π) *ᵥ M.val π = M.rewardVec π := by
    rw [val, Matrix.mulVec_mulVec, hπ.mul_inv_one_sub, Matrix.one_mulVec]
  have hs := congr_fun hmul s
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hs
  have hsum : (M.transitionMatrix π *ᵥ M.val π) s =
      ∑ s' : S, M.prob s (π s) s' * M.val π s' := rfl
  rw [hsum] at hs
  rw [rewardVec_apply] at hs
  linarith

theorem val_sink {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π) {s : S}
    (hs : s ∈ M.sinks) : M.val π s = 0 := by
  rw [hπ.val_eq_bellman s, M.reward_sink s hs]
  simp [M.prob_sink s hs]

theorem appeal_self {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π) (s : S) :
    M.appeal π s (π s) = M.val π s :=
  (hπ.val_eq_bellman s).symm

/-- **Uniqueness of Bellman evaluation**: any vector satisfying the Bellman equations of a proper
policy `π` coincides with `M.val π`. -/
theorem val_eq_of_bellman {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    {v : S → K} (hv : ∀ s : S, v s = M.reward s (π s) + ∑ s' : S, M.prob s (π s) s' * v s') :
    v = M.val π := by
  have hmul : (1 - M.transitionMatrix π) *ᵥ (v - M.val π) = 0 := by
    ext s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
      Pi.zero_apply]
    have h1 := hv s
    have h2 := hπ.val_eq_bellman s
    have h3 : (M.transitionMatrix π *ᵥ v) s = ∑ s' : S, M.prob s (π s) s' * v s' := rfl
    have h4 : (M.transitionMatrix π *ᵥ M.val π) s =
        ∑ s' : S, M.prob s (π s) s' * M.val π s' := rfl
    linarith
  exact sub_eq_zero.mp (hπ.mulVec_eq_zero_imp hmul)

theorem val_le_of_bellman_le {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    {v : S → K} (hv : ∀ s : S, v s ≤ M.reward s (π s) + ∑ s' : S, M.prob s (π s) s' * v s') :
    ∀ s, v s ≤ M.val π s := by
  have hdiff : ∀ s, 0 ≤ ((1 - M.transitionMatrix π) *ᵥ (M.val π - v)) s := by
    intro s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
    have h2 := hπ.val_eq_bellman s
    have h1 := hv s
    have h3 : (M.transitionMatrix π *ᵥ v) s = ∑ s' : S, M.prob s (π s) s' * v s' := rfl
    have h4 : (M.transitionMatrix π *ᵥ M.val π) s =
        ∑ s' : S, M.prob s (π s) s' * M.val π s' := rfl
    linarith
  intro s
  have := hπ.nonneg_of_one_sub_mulVec_nonneg hdiff s
  simp only [Pi.sub_apply] at this
  linarith

theorem ge_val_of_bellman_ge {M : AbsorbingMDP S A K} {π : Policy S A} (hπ : M.IsProper π)
    {v : S → K} (hv : ∀ s : S, M.reward s (π s) + ∑ s' : S, M.prob s (π s) s' * v s' ≤ v s) :
    ∀ s, M.val π s ≤ v s := by
  have hdiff : ∀ s, 0 ≤ ((1 - M.transitionMatrix π) *ᵥ (v - M.val π)) s := by
    intro s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
    have h2 := hπ.val_eq_bellman s
    have h1 := hv s
    have h3 : (M.transitionMatrix π *ᵥ v) s = ∑ s' : S, M.prob s (π s) s' * v s' := rfl
    have h4 : (M.transitionMatrix π *ᵥ M.val π) s =
        ∑ s' : S, M.prob s (π s) s' * M.val π s' := rfl
    linarith
  intro s
  have := hπ.nonneg_of_one_sub_mulVec_nonneg hdiff s
  simp only [Pi.sub_apply] at this
  linarith

/-- **Howard's Policy Improvement Theorem**: if `π'` improves upon `π` pointwise in appeal and
both are proper, then `val π ≤ val π'` pointwise. -/
theorem val_le_val_of_improve {M : AbsorbingMDP S A K} {π π' : Policy S A}
    (_hπ : M.IsProper π) (hπ' : M.IsProper π')
    (himp : ∀ s : S, M.val π s ≤ M.appeal π s (π' s)) :
    ∀ s : S, M.val π s ≤ M.val π' s :=
  hπ'.val_le_of_bellman_le himp

/-- **Global optimality from local optimality**: if a proper policy `π` has no switchable state,
then `M.val π' s ≤ M.val π s` for every proper policy `π'`. -/
theorem val_le_of_not_switchable {M : AbsorbingMDP S A K} {π π' : Policy S A}
    (hπ : M.IsProper π) (hπ' : M.IsProper π') (hopt : M.IsLocallyOptimal π) :
    ∀ s : S, M.val π' s ≤ M.val π s := by
  refine hπ'.ge_val_of_bellman_ge fun s ↦ ?_
  by_cases hs : s ∈ M.sinks
  · rw [M.reward_sink s hs, hπ.val_sink hs]
    simp [M.prob_sink s hs]
  · by_contra hlt
    push Not at hlt
    exact hopt s ⟨hs, π' s, hlt⟩

end IsProper

end OrderedSemiring

/-! ### Expected total reward, average reward (gain and bias), and reachability over `ℝ` -/

section Real

variable {S : Type u} {A : S → Type v} [Fintype S] [DecidableEq S]

/-- Reduction of the reachability objective for target sink `target` (with terminal reward `c`)
to the total-reward objective: every transition into `target` earns reward `c * p(target|s,a)`. -/
@[expose] def withReachabilityReward (M : AbsorbingMDP S A ℝ) (target : S) (c : ℝ := 1) :
    AbsorbingMDP S A ℝ where
  sinks := M.sinks
  prob := M.prob
  reward s a := if s ∈ M.sinks then 0 else M.prob s a target * c
  prob_nonneg := M.prob_nonneg
  prob_sum := M.prob_sum
  prob_sink := M.prob_sink
  reward_sink := fun _ hs _ ↦ ite_eq_left hs

@[simp] theorem withReachabilityReward_sinks (M : AbsorbingMDP S A ℝ) (target : S) (c : ℝ) :
    (M.withReachabilityReward target c).sinks = M.sinks := rfl

@[simp] theorem withReachabilityReward_prob (M : AbsorbingMDP S A ℝ) (target : S) (c : ℝ) :
    (M.withReachabilityReward target c).prob = M.prob := rfl

@[simp] theorem withReachabilityReward_reward (M : AbsorbingMDP S A ℝ) (target : S) (c : ℝ)
    (s : S) (a : A s) :
    (M.withReachabilityReward target c).reward s a =
      if s ∈ M.sinks then 0 else M.prob s a target * c := rfl

/-- Reachability value (probability of hitting `target` scaled by `c`, or `c` at `target` itself)
for a policy `π`. -/
noncomputable def reachVal (M : AbsorbingMDP S A ℝ) (target : S) (c : ℝ := 1) (π : Policy S A)
    (s : S) : ℝ :=
  if s = target then c else (M.withReachabilityReward target c).val π s

theorem reachVal_eq_totalReward {M : AbsorbingMDP S A ℝ} {target : S} {c : ℝ} {π : Policy S A}
    {s : S} (hs : s ≠ target) :
    M.reachVal target c π s = (M.withReachabilityReward target c).val π s :=
  ite_eq_right hs

theorem reachVal_target (M : AbsorbingMDP S A ℝ) (target : S) (c : ℝ) (π : Policy S A) :
    M.reachVal target c π target = c :=
  ite_eq_left rfl

/-- On a proper policy over `ℝ`, the `t`-step expected reward vector decays geometrically, so the
total-reward series `∑' t, (P_π ^ t *ᵥ r_π) s` is summable and equals `M.val π s`. -/
theorem IsProper.val_eq_tsum {M : AbsorbingMDP S A ℝ} {π : Policy S A} (hπ : M.IsProper π) (s : S) :
    Summable (fun t : ℕ ↦ ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s) ∧
      M.val π s = ∑' t : ℕ, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s := by
  have hinv_mul := hπ.inv_one_sub_mul
  obtain ⟨m, hm⟩ := hπ
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have := hm s
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
    linarith
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  let ρ : ℝ := Finset.univ.sup' hne (fun u ↦ ∑ s' : S, (M.transitionMatrix π ^ m) u s')
  have hρ_nonneg : 0 ≤ ρ :=
    le_trans (Finset.sum_nonneg fun s' _ ↦ M.transitionMatrix_pow_nonneg π m s s')
      (Finset.le_sup' (f := fun u ↦ ∑ s' : S, (M.transitionMatrix π ^ m) u s')
        (Finset.mem_univ s))
  have hρ_lt_one : ρ < 1 := by
    rw [Finset.sup'_lt_iff]
    exact fun u _ ↦ hm u
  have hpow_row : ∀ q : ℕ, ∀ u : S,
      ∑ s' : S, (M.transitionMatrix π ^ (q * m)) u s' ≤ ρ ^ q := by
    intro q
    induction q with
    | zero =>
      intro u
      simp only [zero_mul, pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, le_refl]
    | succ q ih =>
      intro u
      have hmul : ∀ s', (M.transitionMatrix π ^ ((q + 1) * m)) u s' =
          ∑ v, (M.transitionMatrix π ^ m) u v * (M.transitionMatrix π ^ (q * m)) v s' := by
        intro s'
        rw [Nat.add_mul, one_mul, add_comm, pow_add, Matrix.mul_apply]
      simp_rw [hmul]
      rw [Finset.sum_comm]
      calc ∑ v : S, ∑ s' : S,
            (M.transitionMatrix π ^ m) u v * (M.transitionMatrix π ^ (q * m)) v s'
          = ∑ v : S, (M.transitionMatrix π ^ m) u v *
              ∑ s' : S, (M.transitionMatrix π ^ (q * m)) v s' :=
            Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum ..).symm
        _ ≤ ∑ v : S, (M.transitionMatrix π ^ m) u v * ρ ^ q :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (ih v)
              (M.transitionMatrix_pow_nonneg π m u v)
        _ = (∑ v : S, (M.transitionMatrix π ^ m) u v) * ρ ^ q := (Finset.sum_mul ..).symm
        _ ≤ ρ * ρ ^ q := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (f := fun w ↦ ∑ s' : S, (M.transitionMatrix π ^ m) w s')
              (Finset.mem_univ u)) (pow_nonneg hρ_nonneg q)
        _ = ρ ^ (q + 1) := by rw [pow_succ']
  let R : ℝ := Finset.univ.sup' hne (fun u ↦ |M.rewardVec π u|)
  have hR_nonneg : 0 ≤ R :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun u ↦ |M.rewardVec π u|) (Finset.mem_univ s))
  have hterm_bound : ∀ t : ℕ, ∀ u : S,
      |((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) u| ≤ ρ ^ (t / m) * R := by
    intro t u
    have hdiv : (t / m) * m ≤ t := Nat.div_mul_le_self t m
    calc |((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) u|
        = |∑ s' : S, (M.transitionMatrix π ^ t) u s' * M.rewardVec π s'| := rfl
      _ ≤ ∑ s' : S, |(M.transitionMatrix π ^ t) u s' * M.rewardVec π s'| :=
          Finset.abs_sum_le_sum_abs ..
      _ = ∑ s' : S, (M.transitionMatrix π ^ t) u s' * |M.rewardVec π s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg (M.transitionMatrix_pow_nonneg π t u s')]
      _ ≤ ∑ s' : S, (M.transitionMatrix π ^ t) u s' * R :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun w ↦ |M.rewardVec π w|) (Finset.mem_univ s'))
            (M.transitionMatrix_pow_nonneg π t u s')
      _ = (∑ s' : S, (M.transitionMatrix π ^ t) u s') * R := (Finset.sum_mul ..).symm
      _ ≤ (∑ s' : S, (M.transitionMatrix π ^ ((t / m) * m)) u s') * R :=
          mul_le_mul_of_nonneg_right
            (M.transitionMatrix_pow_rowSum_antitone π hdiv u) hR_nonneg
      _ ≤ ρ ^ (t / m) * R := mul_le_mul_of_nonneg_right (hpow_row (t / m) u) hR_nonneg
  have hsum_block : ∀ N : ℕ, ∑ t ∈ Finset.range (N * m), ρ ^ (t / m) =
      (m : ℝ) * ∑ q ∈ Finset.range N, ρ ^ q := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ x ∈ Finset.range m, ρ ^ ((N * m + x) / m) = ρ ^ N := by
        intro x hx
        have hlt : x < m := Finset.mem_range.mp hx
        have hdiv : (N * m + x) / m = N := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsummable_pow : Summable (fun t : ℕ ↦ ρ ^ (t / m)) := by
    refine summable_of_sum_range_le (fun t ↦ pow_nonneg hρ_nonneg _) (c := (m : ℝ) / (1 - ρ))
      fun N ↦ ?_
    have hle : N ≤ N * m := Nat.le_mul_of_pos_right N hm_pos
    have h1 : ∑ t ∈ Finset.range N, ρ ^ (t / m) ≤ ∑ t ∈ Finset.range (N * m), ρ ^ (t / m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
        (fun _ _ _ ↦ pow_nonneg hρ_nonneg _)
    rw [hsum_block] at h1
    have hgeom : ∑ q ∈ Finset.range N, ρ ^ q ≤ 1 / (1 - ρ) := by
      have hpos : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
      rw [geom_sum_eq (ne_of_lt hρ_lt_one), ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nonneg N]) hpos.le
    calc ∑ t ∈ Finset.range N, ρ ^ (t / m)
        ≤ (m : ℝ) * ∑ q ∈ Finset.range N, ρ ^ q := h1
      _ ≤ (m : ℝ) * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg m)
      _ = (m : ℝ) / (1 - ρ) := by ring
  have hsummable_norm :
      Summable (fun t : ℕ ↦ ‖((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ by simpa [Real.norm_eq_abs] using hterm_bound t s)
      (hsummable_pow.mul_right R)
  have htele : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s =
        M.val π s - ((1 - M.transitionMatrix π)⁻¹ *ᵥ ((M.transitionMatrix π ^ N) *ᵥ
          M.rewardVec π)) s := by
    intro N
    let Svec : S → ℝ := fun u ↦
      ∑ t ∈ Finset.range N, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) u
    have hmul : (1 - M.transitionMatrix π) *ᵥ Svec =
        M.rewardVec π - (M.transitionMatrix π ^ N) *ᵥ M.rewardVec π := by
      ext u
      have hsub : ((1 - M.transitionMatrix π) *ᵥ Svec) u =
          Svec u - (M.transitionMatrix π *ᵥ Svec) u := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [hsub]
      have hshift : (M.transitionMatrix π *ᵥ Svec) u =
          ∑ t ∈ Finset.range N, ((M.transitionMatrix π ^ (t + 1)) *ᵥ M.rewardVec π) u := by
        change ∑ v, M.transitionMatrix π u v *
            ∑ t ∈ Finset.range N, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) v = _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        rfl
      rw [hshift]
      dsimp only [Svec, Pi.sub_apply]
      have htele_sum : ∀ k : ℕ,
          ∑ t ∈ Finset.range k, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) u -
          ∑ t ∈ Finset.range k, ((M.transitionMatrix π ^ (t + 1)) *ᵥ M.rewardVec π) u =
          M.rewardVec π u - ((M.transitionMatrix π ^ k) *ᵥ M.rewardVec π) u := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          linarith
      exact htele_sum N
    have hinv := congr_fun (congr_arg ((1 - M.transitionMatrix π)⁻¹ *ᵥ ·) hmul) s
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_sub] at hinv
    exact hinv
  have htail_zero : Filter.Tendsto
      (fun N : ℕ ↦ ((1 - M.transitionMatrix π)⁻¹ *ᵥ ((M.transitionMatrix π ^ N) *ᵥ
        M.rewardVec π)) s) Filter.atTop (nhds 0) := by
    have hdiv_tendsto : Filter.Tendsto (fun N : ℕ ↦ N / m) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b * m, fun N hN ↦ (Nat.le_div_iff_mul_le hm_pos).mpr hN⟩
    have hpow_zero : Filter.Tendsto (fun N : ℕ ↦ ρ ^ (N / m) * R) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).comp
        hdiv_tendsto).mul_const R
    have hvec_zero : ∀ u : S, Filter.Tendsto
        (fun N : ℕ ↦ ((M.transitionMatrix π ^ N) *ᵥ M.rewardVec π) u) Filter.atTop (nhds 0) := by
      intro u
      exact squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hterm_bound N u)
        hpow_zero
    have hsum_zero : ∀ t : Finset S, Filter.Tendsto
        (fun N : ℕ ↦ ∑ u ∈ t, (1 - M.transitionMatrix π)⁻¹ s u *
          ((M.transitionMatrix π ^ N) *ᵥ M.rewardVec π) u) Filter.atTop (nhds 0) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using ((hvec_zero a).const_mul ((1 - M.transitionMatrix π)⁻¹ s a)).add ih
    exact hsum_zero Finset.univ
  have hpart : Filter.Tendsto
      (fun N : ℕ ↦ ∑ t ∈ Finset.range N, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s)
      Filter.atTop (nhds (M.val π s)) := by
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub htail_zero
  have hhasSum : HasSum (fun t : ℕ ↦ ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s)
      (M.val π s) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hsummable_norm).mpr hpart
  exact ⟨hsummable_norm.of_norm, hhasSum.tsum_eq.symm⟩

/-- **Vanishing average-reward gain on proper policies**: for every proper policy `π` over `ℝ`,
the Cesàro average `(1 / T) * ∑_{t < T} (P_π ^ t *ᵥ r_π) s` converges to `0` as `T → ∞`. Hence
average-reward bias coincides with total-reward value `M.val π`, and average-reward Greedy PI
makes identical switches to total-reward Greedy PI. -/
theorem IsProper.tendsto_avgReward_zero {M : AbsorbingMDP S A ℝ} {π : Policy S A}
    (hπ : M.IsProper π) (s : S) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s)
      Filter.atTop (nhds 0) := by
  obtain ⟨hsumm, htsum⟩ := hπ.val_eq_tsum s
  have hpart : Filter.Tendsto
      (fun T : ℕ ↦ ∑ t ∈ Finset.range T, ((M.transitionMatrix π ^ t) *ᵥ M.rewardVec π) s)
      Filter.atTop (nhds (M.val π s)) := by
    rw [htsum]
    exact hsumm.hasSum.tendsto_sum_nat
  have hinv : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using hinv.mul hpart

end Real

end AbsorbingMDP

end PaperLib.Probability.Control
