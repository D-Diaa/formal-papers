/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Operator Selection, Partial-Assignment Path-Relinking, and Request Similarity

Reusable combinatorial optimization infrastructure for adaptive operator weight learning,
partial-assignment Path-Relinking, and normalized request similarity and time-window compatibility
in Dial-a-Ride routing, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Adaptive operator weight simplex and score updates**: total score mass
   `PaperLib.DialARide.scoreSum`, normalized selection probabilities
   `PaperLib.DialARide.operatorProb` on finite operator families, simplex normalization and scale
   invariance, additive reward updates `PaperLib.DialARide.rewardScore`, multiplicative penalty
   updates `PaperLib.DialARide.penalizeScore`, strict selection-probability shift laws, and
   multi-step positivity invariance along `PaperLib.DialARide.ScoreOutcome` trajectories
   (`PaperLib.DialARide.applyOutcome`, `PaperLib.DialARide.foldOutcomes`).
2. **Partial-assignment Path-Relinking**: symmetric disagreement sets
   `PaperLib.DialARide.mismatchFinset` for partial vehicle assignments `R → Option K`, exact
   disjoint decomposition into insertion (`PaperLib.DialARide.insertMoves`), removal
   (`PaperLib.DialARide.removeMoves`), and vehicle-reassignment
   (`PaperLib.DialARide.reassignMoves`) move classes, single-coordinate relinking
   `PaperLib.DialARide.relinkAssign`, greedy move selection `PaperLib.DialARide.bestRelinkMove`,
   terminating alternating Path-Relinking `PaperLib.DialARide.backForwardRelink` with endpoint and
   first-step objective domination, and comparison against unbuffered overwrite
   `PaperLib.DialARide.sequentialOverwriteSwap`.
3. **Normalized attribute similarity and pairwise time-window compatibility**: min-max feature
   similarity `PaperLib.DialARide.attrSim`, multi-attribute arithmetic-mean similarity
   `PaperLib.DialARide.aggSim` with unit-interval bounds and distance antitonicity, pairwise
   pickup/dropoff window gap `PaperLib.DialARide.pairWindowGap`, and four-transition compatibility
   `PaperLib.DialARide.requestCompat`.

## Main definitions

- `PaperLib.DialARide.scoreSum`, `PaperLib.DialARide.operatorProb`,
  `PaperLib.DialARide.rewardScore`, `PaperLib.DialARide.penalizeScore`,
  `PaperLib.DialARide.ScoreOutcome`, `PaperLib.DialARide.applyOutcome`,
  `PaperLib.DialARide.foldOutcomes`.
- `PaperLib.DialARide.mismatchFinset`, `PaperLib.DialARide.insertMoves`,
  `PaperLib.DialARide.removeMoves`, `PaperLib.DialARide.reassignMoves`,
  `PaperLib.DialARide.relinkAssign`, `PaperLib.DialARide.bestRelinkMove`,
  `PaperLib.DialARide.backForwardRelinkLoop`, `PaperLib.DialARide.backForwardRelink`,
  `PaperLib.DialARide.sequentialOverwriteSwap`.
- `PaperLib.DialARide.attrSim`, `PaperLib.DialARide.aggSim`,
  `PaperLib.DialARide.pairWindowGap`, `PaperLib.DialARide.requestCompat`.

## Main results

- `PaperLib.DialARide.scoreSum_pos`, `PaperLib.DialARide.operatorProb_pos`,
  `PaperLib.DialARide.operatorProb_le_one`, `PaperLib.DialARide.operatorProb_lt_one_of_exists_ne`,
  `PaperLib.DialARide.sum_operatorProb_eq_one`, `PaperLib.DialARide.operatorProb_const`,
  `PaperLib.DialARide.operatorProb_smul`.
- `PaperLib.DialARide.rewardScore_pos`, `PaperLib.DialARide.penalizeScore_pos`,
  `PaperLib.DialARide.operatorProb_lt_rewardScore`,
  `PaperLib.DialARide.operatorProb_rewardScore_lt_of_ne`,
  `PaperLib.DialARide.operatorProb_penalizeScore_lt`,
  `PaperLib.DialARide.operatorProb_lt_penalizeScore_of_ne`,
  `PaperLib.DialARide.operatorProb_rewardScore_strictMono`, `PaperLib.DialARide.foldOutcomes_pos`,
  `PaperLib.DialARide.sum_operatorProb_foldOutcomes_eq_one`.
- `PaperLib.DialARide.mismatchFinset_eq_union`, `PaperLib.DialARide.card_mismatchFinset_eq_add`,
  `PaperLib.DialARide.mismatchFinset_relinkAssign`,
  `PaperLib.DialARide.card_mismatchFinset_relinkAssign`,
  `PaperLib.DialARide.relinkAssign_eq_target_of_card_eq_one`,
  `PaperLib.DialARide.backForwardRelink_le_left`, `PaperLib.DialARide.backForwardRelink_le_right`,
  `PaperLib.DialARide.backForwardRelink_le_min`,
  `PaperLib.DialARide.backForwardRelink_of_card_le_one`,
  `PaperLib.DialARide.backForwardRelink_le_relinkAssign_of_one_lt_card`.
- `PaperLib.DialARide.attrSim_mem_Icc`, `PaperLib.DialARide.aggSim_mem_Icc`,
  `PaperLib.DialARide.attrSim_le_attrSim_of_abs_sub_le`, `PaperLib.DialARide.requestCompat_comm`.

## References

- F. Glover, *A template for scatter search and path relinking*, Artificial Evolution, Lecture
  Notes in Computer Science, Springer, 1998, `doi:10.1007/bfb0026589`.
- M. Laguna and R. Martí, *GRASP and Path Relinking for 2-Layer Straight Line Crossing
  Minimization*, INFORMS Journal on Computing **11** (1999), no. 1, 44–52,
  `doi:10.1287/ijoc.11.1.44`.
- D.-Z. Du and P. M. Pardalos, *Handbook of Combinatorial Optimization*, Springer, 1999,
  `doi:10.1007/978-1-4757-3023-4`.
- G. Berbeglia, J.-F. Cordeau, and G. Laporte, *A Hybrid Tabu Search and Constraint Programming
  Algorithm for the Dynamic Dial-a-Ride Problem*, INFORMS Journal on Computing **24** (2012),
  no. 3, 343–355, `doi:10.1287/ijoc.1110.0454`.
- K. M. Sallam, S. M. Elsayed, R. A. Sarker, and D. Essam, *Landscape-based adaptive operator
  selection mechanism for differential evolution*, Information Sciences **418–419** (2017),
  383–404, `doi:10.1016/j.ins.2017.08.028`.

## Tags

combinatorial optimization, dial-a-ride, adaptive operator selection, path relinking, similarity
-/

public section

namespace PaperLib.DialARide

/-! ### Adaptive operator weight simplex and score updates -/

section OperatorSimplex
variable {ι : Type*} [Fintype ι]

/-- Total score mass `∑ i, sc i` of a finite operator score family `sc : ι → ℝ`. -/
@[expose] noncomputable def scoreSum (sc : ι → ℝ) : ℝ := ∑ i : ι, sc i

/-- Definitional formula for `scoreSum`. -/
lemma scoreSum_def (sc : ι → ℝ) : scoreSum sc = ∑ i : ι, sc i := rfl

/-- Normalized selection probability `sc k / scoreSum sc` assigned to operator `k`. -/
@[expose] noncomputable def operatorProb (sc : ι → ℝ) (k : ι) : ℝ := sc k / scoreSum sc

/-- Definitional formula for `operatorProb`. -/
lemma operatorProb_def (sc : ι → ℝ) (k : ι) : operatorProb sc k = sc k / scoreSum sc := rfl

/-- Nonnegative operator scores have nonnegative total score mass. -/
lemma scoreSum_nonneg {sc : ι → ℝ} (hsc : ∀ i, 0 ≤ sc i) : 0 ≤ scoreSum sc :=
  Finset.sum_nonneg fun i _ ↦ hsc i

/-- Each individual operator score is bounded above by `scoreSum sc` when all scores are
nonnegative. -/
lemma le_scoreSum {sc : ι → ℝ} (hsc : ∀ i, 0 ≤ sc i) (k : ι) : sc k ≤ scoreSum sc :=
  Finset.single_le_sum (fun i _ ↦ hsc i) (Finset.mem_univ k)

/-- When all operator scores are strictly positive and an operator `j ≠ k` exists, `sc k` is
strictly smaller than `scoreSum sc`. -/
lemma lt_scoreSum_of_exists_ne {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k : ι}
    (hne : ∃ j, j ≠ k) : sc k < scoreSum sc := by
  classical
  rcases hne with ⟨j, hjk⟩
  have hle : ∑ i ∈ ({k, j} : Finset ι), sc i ≤ scoreSum sc :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ (hsc i).le
  rw [Finset.sum_pair hjk.symm] at hle
  linarith [hsc j]

/-- Strictly positive operator scores on a nonempty finite family have strictly positive total
score mass. -/
lemma scoreSum_pos [Nonempty ι] {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) : 0 < scoreSum sc :=
  Finset.sum_pos (fun i _ ↦ hsc i) Finset.univ_nonempty

/-- Nonnegative operator scores induce nonnegative selection probabilities. -/
lemma operatorProb_nonneg {sc : ι → ℝ} (hsc : ∀ i, 0 ≤ sc i) (k : ι) : 0 ≤ operatorProb sc k :=
  div_nonneg (hsc k) (scoreSum_nonneg hsc)

/-- Strictly positive operator scores induce strictly positive selection probabilities. -/
lemma operatorProb_pos {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) (k : ι) : 0 < operatorProb sc k := by
  have hne : Nonempty ι := ⟨k⟩
  exact div_pos (hsc k) (scoreSum_pos hsc)

/-- Every operator selection probability is at most `1` under nonnegative scores. -/
lemma operatorProb_le_one {sc : ι → ℝ} (hsc : ∀ i, 0 ≤ sc i) (k : ι) : operatorProb sc k ≤ 1 :=
  div_le_one_of_le₀ (le_scoreSum hsc k) (scoreSum_nonneg hsc)

/-- Under strictly positive scores, any operator `k` accompanied by a distinct operator `j ≠ k` has
selection probability strictly less than `1`. -/
lemma operatorProb_lt_one_of_exists_ne {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k : ι}
    (hne : ∃ j, j ≠ k) : operatorProb sc k < 1 := by
  have hne_type : Nonempty ι := ⟨k⟩
  exact (div_lt_one (scoreSum_pos hsc)).2 (lt_scoreSum_of_exists_ne hsc hne)

/-- On a subsingleton operator family, a nonzero score at `k` yields selection probability `1`. -/
lemma operatorProb_eq_one_of_subsingleton [Subsingleton ι] {sc : ι → ℝ} {k : ι}
    (hk : sc k ≠ 0) : operatorProb sc k = 1 := by
  rw [operatorProb_def, scoreSum_def, Fintype.sum_subsingleton sc k, div_self hk]

/-- Operator selection probabilities sum to `1` on any nonempty finite family with strictly
positive scores. -/
lemma sum_operatorProb_eq_one [Nonempty ι] {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) :
    ∑ i : ι, operatorProb sc i = 1 := by
  simp only [operatorProb_def, div_eq_mul_inv, ← Finset.sum_mul, ← scoreSum_def]
  exact mul_inv_cancel₀ (scoreSum_pos hsc).ne'

/-- Constant positive scores induce the uniform probability `1 / Fintype.card ι` on every
operator. -/
lemma operatorProb_const {c : ℝ} (hc : 0 < c) (k : ι) :
    operatorProb (fun _ : ι ↦ c) k = 1 / (Fintype.card ι : ℝ) := by
  have hne : Nonempty ι := ⟨k⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [operatorProb_def, scoreSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_eq_div_iff (mul_ne_zero hcard hc.ne') hcard]; ring

/-- Scaling all operator scores by a nonzero factor leaves `operatorProb` invariant. -/
lemma operatorProb_smul {c : ℝ} (hc : c ≠ 0) (sc : ι → ℝ) (k : ι) :
    operatorProb (fun i ↦ c * sc i) k = operatorProb sc k := by
  simp only [operatorProb_def, scoreSum_def, ← Finset.mul_sum]
  exact mul_div_mul_left (sc k) (∑ i : ι, sc i) hc

end OperatorSimplex

section ScoreUpdates
variable {ι : Type*}

/-- Additive reward update increasing operator `k`'s score by `δ` while leaving all other operator
scores unchanged. -/
@[expose] noncomputable def rewardScore (sc : ι → ℝ) (k : ι) (δ : ℝ) : ι → ℝ := by
  classical exact Function.update sc k (sc k + δ)

/-- Definitional formula for `rewardScore`. -/
lemma rewardScore_def (sc : ι → ℝ) (k : ι) (δ : ℝ) :
    rewardScore sc k δ = by classical exact Function.update sc k (sc k + δ) := rfl

/-- Rewarding operator `k` by `δ` shifts `sc k` by `δ`. -/
@[simp, grind =] lemma rewardScore_self (sc : ι → ℝ) (k : ι) (δ : ℝ) :
    rewardScore sc k δ k = sc k + δ := by classical simp [rewardScore]

/-- Rewarding operator `k` leaves scores of other operators `j ≠ k` unchanged. -/
@[grind =] lemma rewardScore_of_ne {sc : ι → ℝ} {k j : ι} {δ : ℝ} (hjk : j ≠ k) :
    rewardScore sc k δ j = sc j := by classical simp [rewardScore, hjk]

/-- Successive additive rewards on the same operator `k` add their increments. -/
@[simp, grind =] lemma rewardScore_rewardScore (sc : ι → ℝ) (k : ι) (δ₁ δ₂ : ℝ) :
    rewardScore (rewardScore sc k δ₁) k δ₂ = rewardScore sc k (δ₁ + δ₂) := by
  classical ext i; by_cases hik : i = k
  · subst hik; simp [add_assoc]
  · simp [rewardScore_of_ne hik]

/-- Multiplicative penalty update scaling operator `k`'s score by `γ` while leaving all other
operator scores unchanged. -/
@[expose] noncomputable def penalizeScore (sc : ι → ℝ) (k : ι) (γ : ℝ) : ι → ℝ := by
  classical exact Function.update sc k (sc k * γ)

/-- Definitional formula for `penalizeScore`. -/
lemma penalizeScore_def (sc : ι → ℝ) (k : ι) (γ : ℝ) :
    penalizeScore sc k γ = by classical exact Function.update sc k (sc k * γ) := rfl

/-- Penalizing operator `k` by `γ` scales `sc k` by `γ`. -/
@[simp, grind =] lemma penalizeScore_self (sc : ι → ℝ) (k : ι) (γ : ℝ) :
    penalizeScore sc k γ k = sc k * γ := by classical simp [penalizeScore]

/-- Penalizing operator `k` leaves scores of other operators `j ≠ k` unchanged. -/
@[grind =] lemma penalizeScore_of_ne {sc : ι → ℝ} {k j : ι} {γ : ℝ} (hjk : j ≠ k) :
    penalizeScore sc k γ j = sc j := by classical simp [penalizeScore, hjk]

/-- Successive multiplicative penalties on the same operator `k` multiply their factors. -/
@[simp, grind =] lemma penalizeScore_penalizeScore (sc : ι → ℝ) (k : ι) (γ₁ γ₂ : ℝ) :
    penalizeScore (penalizeScore sc k γ₁) k γ₂ = penalizeScore sc k (γ₁ * γ₂) := by
  classical ext i; by_cases hik : i = k
  · subst hik; simp [mul_assoc]
  · simp [penalizeScore_of_ne hik]

/-- Additive reward by `δ ≥ 0` preserves strict positivity of all operator scores. -/
lemma rewardScore_pos {sc : ι → ℝ} {k : ι} {δ : ℝ} (hsc : ∀ i, 0 < sc i) (hδ : 0 ≤ δ) (i : ι) :
    0 < rewardScore sc k δ i := by
  classical by_cases hik : i = k
  · subst hik; rw [rewardScore_self]; linarith [hsc i]
  · rw [rewardScore_of_ne hik]; exact hsc i

/-- Multiplicative penalty by `γ > 0` preserves strict positivity of all operator scores. -/
lemma penalizeScore_pos {sc : ι → ℝ} {k : ι} {γ : ℝ} (hsc : ∀ i, 0 < sc i) (hγ : 0 < γ) (i : ι) :
    0 < penalizeScore sc k γ i := by
  classical by_cases hik : i = k
  · subst hik; rw [penalizeScore_self]; exact mul_pos (hsc i) hγ
  · rw [penalizeScore_of_ne hik]; exact hsc i

end ScoreUpdates

section ScoreUpdateProbabilities
variable {ι : Type*} [Fintype ι]

/-- Rewarding operator `k` by `δ` increases `scoreSum` by exactly `δ`. -/
@[simp, grind =] lemma scoreSum_rewardScore (sc : ι → ℝ) (k : ι) (δ : ℝ) :
    scoreSum (rewardScore sc k δ) = scoreSum sc + δ := by
  classical
  simp only [scoreSum_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), rewardScore_self]
  have herase : ∑ i ∈ Finset.univ.erase k, rewardScore sc k δ i =
      ∑ i ∈ Finset.univ.erase k, sc i :=
    Finset.sum_congr rfl fun i hi ↦ rewardScore_of_ne (Finset.ne_of_mem_erase hi)
  linarith [herase, Finset.add_sum_erase Finset.univ sc (Finset.mem_univ k)]

/-- Penalizing operator `k` by factor `γ` shifts `scoreSum` by `sc k * (γ - 1)`. -/
@[simp, grind =] lemma scoreSum_penalizeScore (sc : ι → ℝ) (k : ι) (γ : ℝ) :
    scoreSum (penalizeScore sc k γ) = scoreSum sc + sc k * (γ - 1) := by
  classical
  simp only [scoreSum_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), penalizeScore_self]
  have herase : ∑ i ∈ Finset.univ.erase k, penalizeScore sc k γ i =
      ∑ i ∈ Finset.univ.erase k, sc i :=
    Finset.sum_congr rfl fun i hi ↦ penalizeScore_of_ne (Finset.ne_of_mem_erase hi)
  linarith [herase, Finset.add_sum_erase Finset.univ sc (Finset.mem_univ k)]

/-- Under strictly positive scores with at least two distinct operators, a strictly positive reward
`δ > 0` strictly increases the rewarded operator's selection probability. -/
theorem operatorProb_lt_rewardScore {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k : ι}
    (hne : ∃ j, j ≠ k) {δ : ℝ} (hδ : 0 < δ) :
    operatorProb sc k < operatorProb (rewardScore sc k δ) k := by
  have hne_type : Nonempty ι := ⟨k⟩
  have hS : 0 < scoreSum sc := scoreSum_pos hsc
  have hlt : sc k < scoreSum sc := lt_scoreSum_of_exists_ne hsc hne
  rw [operatorProb_def, operatorProb_def, rewardScore_self, scoreSum_rewardScore,
    div_lt_div_iff₀ hS (by linarith)]
  nlinarith

/-- Under strictly positive scores, a strictly positive reward `δ > 0` to operator `k` strictly
decreases the selection probability of every other operator `j ≠ k`. -/
theorem operatorProb_rewardScore_lt_of_ne {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k j : ι}
    {δ : ℝ} (hδ : 0 < δ) (hjk : j ≠ k) :
    operatorProb (rewardScore sc k δ) j < operatorProb sc j := by
  have hne_type : Nonempty ι := ⟨k⟩
  have hS : 0 < scoreSum sc := scoreSum_pos hsc
  rw [operatorProb_def, operatorProb_def, rewardScore_of_ne hjk, scoreSum_rewardScore]
  exact div_lt_div_of_pos_left (hsc j) hS (by linarith)

/-- Under strictly positive scores with at least two distinct operators, a multiplicative penalty
`γ ∈ (0, 1)` strictly decreases the penalized operator's selection probability. -/
theorem operatorProb_penalizeScore_lt {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k : ι}
    (hne : ∃ j, j ≠ k) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    operatorProb (penalizeScore sc k γ) k < operatorProb sc k := by
  have hne_type : Nonempty ι := ⟨k⟩
  have hS : 0 < scoreSum sc := scoreSum_pos hsc
  have hS' : 0 < scoreSum (penalizeScore sc k γ) := scoreSum_pos (penalizeScore_pos hsc hγ₀)
  have hlt : sc k < scoreSum sc := lt_scoreSum_of_exists_ne hsc hne
  rw [operatorProb_def, operatorProb_def, penalizeScore_self, div_lt_div_iff₀ hS' hS,
    scoreSum_penalizeScore]
  nlinarith [mul_pos (mul_pos (hsc k) (sub_pos.2 hγ₁)) (sub_pos.2 hlt)]

/-- Under strictly positive scores, a multiplicative penalty `γ ∈ (0, 1)` to operator `k` strictly
increases the selection probability of every other operator `j ≠ k`. -/
theorem operatorProb_lt_penalizeScore_of_ne {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k j : ι}
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hjk : j ≠ k) :
    operatorProb sc j < operatorProb (penalizeScore sc k γ) j := by
  have hne_type : Nonempty ι := ⟨k⟩
  have hS' : 0 < scoreSum (penalizeScore sc k γ) := scoreSum_pos (penalizeScore_pos hsc hγ₀)
  have hdec : scoreSum (penalizeScore sc k γ) < scoreSum sc := by
    rw [scoreSum_penalizeScore]; linarith [mul_neg_of_pos_of_neg (hsc k) (sub_neg.2 hγ₁)]
  rw [operatorProb_def, operatorProb_def, penalizeScore_of_ne hjk]
  exact div_lt_div_of_pos_left (hsc j) hS' hdec

/-- Under strictly positive scores with at least two distinct operators, `operatorProb` at the
rewarded operator `k` is strictly increasing with respect to nonnegative reward increments
`0 ≤ δ₁ < δ₂`. -/
theorem operatorProb_rewardScore_strictMono {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i) {k : ι}
    (hne : ∃ j, j ≠ k) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ₂) :
    operatorProb (rewardScore sc k δ₁) k < operatorProb (rewardScore sc k δ₂) k := by
  have heq : rewardScore sc k δ₂ = rewardScore (rewardScore sc k δ₁) k (δ₂ - δ₁) := by
    rw [rewardScore_rewardScore, add_sub_cancel]
  rw [heq]
  exact operatorProb_lt_rewardScore (rewardScore_pos hsc hδ₁) hne (sub_pos.2 hδ)

end ScoreUpdateProbabilities

section OutcomeTrajectory

/-- Three-outcome classification of a local search move: discovering a new global incumbent
(`newBest`), improving the current solution without improving the incumbent (`improving`), or
failing to improve (`nonImproving`). -/
inductive ScoreOutcome : Type
  | /-- Move discovers a new global incumbent. -/ newBest
  | /-- Move improves the current solution without improving the incumbent. -/ improving
  | /-- Move fails to improve. -/ nonImproving
  deriving DecidableEq, Repr

variable {ι : Type*}

/-- Single-step learning score update for operator `k` under search outcome `out`, rewarding by
`α * β₁` on `newBest`, rewarding by `α * β₂` on `improving`, and penalizing by factor `γ` on
`nonImproving`. -/
@[expose] noncomputable def applyOutcome (α β₁ β₂ γ : ℝ) (sc : ι → ℝ) (k : ι)
    (out : ScoreOutcome) : ι → ℝ :=
  match out with
  | .newBest => rewardScore sc k (α * β₁)
  | .improving => rewardScore sc k (α * β₂)
  | .nonImproving => penalizeScore sc k γ

/-- Definitional formula for `applyOutcome`. -/
lemma applyOutcome_def (α β₁ β₂ γ : ℝ) (sc : ι → ℝ) (k : ι) (out : ScoreOutcome) :
    applyOutcome α β₁ β₂ γ sc k out =
      match out with
      | .newBest => rewardScore sc k (α * β₁)
      | .improving => rewardScore sc k (α * β₂)
      | .nonImproving => penalizeScore sc k γ := rfl

/-- Evaluation of `applyOutcome` on `.newBest`. -/
@[simp, grind =] lemma applyOutcome_newBest (α β₁ β₂ γ : ℝ) (sc : ι → ℝ) (k : ι) :
    applyOutcome α β₁ β₂ γ sc k .newBest = rewardScore sc k (α * β₁) := rfl

/-- Evaluation of `applyOutcome` on `.improving`. -/
@[simp, grind =] lemma applyOutcome_improving (α β₁ β₂ γ : ℝ) (sc : ι → ℝ) (k : ι) :
    applyOutcome α β₁ β₂ γ sc k .improving = rewardScore sc k (α * β₂) := rfl

/-- Evaluation of `applyOutcome` on `.nonImproving`. -/
@[simp, grind =] lemma applyOutcome_nonImproving (α β₁ β₂ γ : ℝ) (sc : ι → ℝ) (k : ι) :
    applyOutcome α β₁ β₂ γ sc k .nonImproving = penalizeScore sc k γ := rfl

/-- Single-step `applyOutcome` preserves strict score positivity whenever `0 ≤ α * β₁`,
`0 ≤ α * β₂`, and `0 < γ`. -/
lemma applyOutcome_pos {α β₁ β₂ γ : ℝ} {sc : ι → ℝ} (hsc : ∀ i, 0 < sc i)
    (hβ₁ : 0 ≤ α * β₁) (hβ₂ : 0 ≤ α * β₂) (hγ : 0 < γ) (k : ι) (out : ScoreOutcome) (i : ι) :
    0 < applyOutcome α β₁ β₂ γ sc k out i := by
  cases out with
  | newBest => exact rewardScore_pos hsc hβ₁ i
  | improving => exact rewardScore_pos hsc hβ₂ i
  | nonImproving => exact penalizeScore_pos hsc hγ i

/-- Multi-step adaptive score trajectory obtained by applying `applyOutcome α β₁ β₂ γ` sequentially
along `steps : List (ι × ScoreOutcome)` from initial scores `sc₀`. -/
@[expose] noncomputable def foldOutcomes (α β₁ β₂ γ : ℝ) (sc₀ : ι → ℝ)
    (steps : List (ι × ScoreOutcome)) : ι → ℝ :=
  steps.foldl (fun sc step ↦ applyOutcome α β₁ β₂ γ sc step.1 step.2) sc₀

/-- Definitional formula for `foldOutcomes`. -/
lemma foldOutcomes_def (α β₁ β₂ γ : ℝ) (sc₀ : ι → ℝ) (steps : List (ι × ScoreOutcome)) :
    foldOutcomes α β₁ β₂ γ sc₀ steps =
      steps.foldl (fun sc step ↦ applyOutcome α β₁ β₂ γ sc step.1 step.2) sc₀ := rfl

/-- Evaluation of `foldOutcomes` on the empty outcome list. -/
@[simp, grind =] lemma foldOutcomes_nil (α β₁ β₂ γ : ℝ) (sc₀ : ι → ℝ) :
    foldOutcomes α β₁ β₂ γ sc₀ [] = sc₀ := rfl

/-- Step recurrence for `foldOutcomes` on a cons list. -/
@[simp, grind =] lemma foldOutcomes_cons (α β₁ β₂ γ : ℝ) (sc₀ : ι → ℝ)
    (step : ι × ScoreOutcome) (steps : List (ι × ScoreOutcome)) :
    foldOutcomes α β₁ β₂ γ sc₀ (step :: steps) =
      foldOutcomes α β₁ β₂ γ (applyOutcome α β₁ β₂ γ sc₀ step.1 step.2) steps := rfl

/-- Concatenating two outcome lists composes `foldOutcomes` sequentially. -/
lemma foldOutcomes_append (α β₁ β₂ γ : ℝ) (sc₀ : ι → ℝ)
    (steps₁ steps₂ : List (ι × ScoreOutcome)) :
    foldOutcomes α β₁ β₂ γ sc₀ (steps₁ ++ steps₂) =
      foldOutcomes α β₁ β₂ γ (foldOutcomes α β₁ β₂ γ sc₀ steps₁) steps₂ :=
  List.foldl_append

/-- Across any finite sequence of search outcomes, strict positivity of all operator scores is
preserved whenever `0 ≤ α * β₁`, `0 ≤ α * β₂`, and `0 < γ`. -/
theorem foldOutcomes_pos {α β₁ β₂ γ : ℝ} {sc₀ : ι → ℝ} (hsc₀ : ∀ i, 0 < sc₀ i)
    (hβ₁ : 0 ≤ α * β₁) (hβ₂ : 0 ≤ α * β₂) (hγ : 0 < γ)
    (steps : List (ι × ScoreOutcome)) (i : ι) :
    0 < foldOutcomes α β₁ β₂ γ sc₀ steps i := by
  induction steps generalizing sc₀ with
  | nil => exact hsc₀ i
  | cons step _tail ih => exact ih (applyOutcome_pos hsc₀ hβ₁ hβ₂ hγ step.1 step.2)

/-- Selection probabilities along any `foldOutcomes` trajectory remain strictly positive and sum to
`1` on any nonempty finite operator family. -/
theorem sum_operatorProb_foldOutcomes_eq_one [Fintype ι] [Nonempty ι] {α β₁ β₂ γ : ℝ}
    {sc₀ : ι → ℝ} (hsc₀ : ∀ i, 0 < sc₀ i) (hβ₁ : 0 ≤ α * β₁) (hβ₂ : 0 ≤ α * β₂)
    (hγ : 0 < γ) (steps : List (ι × ScoreOutcome)) :
    ∑ i : ι, operatorProb (foldOutcomes α β₁ β₂ γ sc₀ steps) i = 1 :=
  sum_operatorProb_eq_one (foldOutcomes_pos hsc₀ hβ₁ hβ₂ hγ steps)

end OutcomeTrajectory

/-! ### Partial-assignment Path-Relinking -/

section MismatchDecomposition
variable {R K : Type*} [Fintype R]

/-- Finite set of requests on which partial request-to-vehicle assignments `a` and `b` disagree. -/
@[expose] noncomputable def mismatchFinset (a b : R → Option K) : Finset R := by
  classical exact Finset.univ.filter fun r ↦ a r ≠ b r

/-- Definitional formula for `mismatchFinset`. -/
lemma mismatchFinset_def (a b : R → Option K) :
    mismatchFinset a b = by classical exact Finset.univ.filter fun r ↦ a r ≠ b r := rfl

/-- Membership characterization for `mismatchFinset`. -/
@[simp, grind =] lemma mem_mismatchFinset_iff {a b : R → Option K} {r : R} :
    r ∈ mismatchFinset a b ↔ a r ≠ b r := by classical simp [mismatchFinset]

/-- The disagreement set of an assignment with itself is empty. -/
@[simp, grind =] lemma mismatchFinset_self (a : R → Option K) : mismatchFinset a a = ∅ := by
  ext r; simp

/-- Disagreement between partial assignments is symmetric. -/
lemma mismatchFinset_comm (a b : R → Option K) : mismatchFinset a b = mismatchFinset b a := by
  ext r; simp [ne_comm]

/-- Two partial assignments have empty disagreement set if and only if they are equal. -/
@[simp] lemma mismatchFinset_eq_empty_iff {a b : R → Option K} :
    mismatchFinset a b = ∅ ↔ a = b := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp [funext_iff]

/-- Two partial assignments have nonempty disagreement set if and only if they differ. -/
lemma mismatchFinset_nonempty_iff {a b : R → Option K} :
    (mismatchFinset a b).Nonempty ↔ a ≠ b := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, mismatchFinset_eq_empty_iff]

/-- Insertion relinking moves: requests unserved in `a` (`a r = none`) and served in `b`
(`(b r).isSome`). -/
@[expose] noncomputable def insertMoves (a b : R → Option K) : Finset R := by
  classical exact Finset.univ.filter fun r ↦ a r = none ∧ (b r).isSome

/-- Definitional formula for `insertMoves`. -/
lemma insertMoves_def (a b : R → Option K) :
    insertMoves a b =
      by classical exact Finset.univ.filter fun r ↦ a r = none ∧ (b r).isSome := rfl

/-- Membership characterization for `insertMoves`. -/
@[simp, grind =] lemma mem_insertMoves_iff {a b : R → Option K} {r : R} :
    r ∈ insertMoves a b ↔ a r = none ∧ (b r).isSome := by classical simp [insertMoves]

/-- Removal relinking moves: requests served in `a` (`(a r).isSome`) and unserved in `b`
(`b r = none`). -/
@[expose] noncomputable def removeMoves (a b : R → Option K) : Finset R := by
  classical exact Finset.univ.filter fun r ↦ (a r).isSome ∧ b r = none

/-- Definitional formula for `removeMoves`. -/
lemma removeMoves_def (a b : R → Option K) :
    removeMoves a b =
      by classical exact Finset.univ.filter fun r ↦ (a r).isSome ∧ b r = none := rfl

/-- Membership characterization for `removeMoves`. -/
@[simp, grind =] lemma mem_removeMoves_iff {a b : R → Option K} {r : R} :
    r ∈ removeMoves a b ↔ (a r).isSome ∧ b r = none := by classical simp [removeMoves]

/-- Vehicle-reassignment relinking moves: requests served by distinct vehicles in `a` and `b`. -/
@[expose] noncomputable def reassignMoves (a b : R → Option K) : Finset R := by
  classical
  exact Finset.univ.filter fun r ↦ ∃ k₁ k₂ : K, a r = some k₁ ∧ b r = some k₂ ∧ k₁ ≠ k₂

/-- Definitional formula for `reassignMoves`. -/
lemma reassignMoves_def (a b : R → Option K) :
    reassignMoves a b = by
      classical
      exact Finset.univ.filter
        fun r ↦ ∃ k₁ k₂ : K, a r = some k₁ ∧ b r = some k₂ ∧ k₁ ≠ k₂ := rfl

/-- Membership characterization for `reassignMoves`. -/
@[grind =] lemma mem_reassignMoves_iff {a b : R → Option K} {r : R} :
    r ∈ reassignMoves a b ↔ ∃ k₁ k₂ : K, a r = some k₁ ∧ b r = some k₂ ∧ k₁ ≠ k₂ := by
  classical simp [reassignMoves]

/-- Insertion and removal move sets are disjoint. -/
lemma disjoint_insertMoves_removeMoves (a b : R → Option K) :
    Disjoint (insertMoves a b) (removeMoves a b) := by
  rw [Finset.disjoint_left]
  intro r hins hrem
  rw [mem_insertMoves_iff] at hins; rw [mem_removeMoves_iff] at hrem
  rw [hins.1] at hrem; exact Bool.noConfusion hrem.1

/-- Insertion and vehicle-reassignment move sets are disjoint. -/
lemma disjoint_insertMoves_reassignMoves (a b : R → Option K) :
    Disjoint (insertMoves a b) (reassignMoves a b) := by
  rw [Finset.disjoint_left]
  intro r hins hrea
  rcases mem_reassignMoves_iff.1 hrea with ⟨k₁, _, ha, _, _⟩
  simp [(mem_insertMoves_iff.1 hins).1] at ha

/-- Removal and vehicle-reassignment move sets are disjoint. -/
lemma disjoint_removeMoves_reassignMoves (a b : R → Option K) :
    Disjoint (removeMoves a b) (reassignMoves a b) := by
  rw [Finset.disjoint_left]
  intro r hrem hrea
  rcases mem_reassignMoves_iff.1 hrea with ⟨_, k₂, _, hb, _⟩
  simp [(mem_removeMoves_iff.1 hrem).2] at hb

/-- Swapping initial and guiding assignments exchanges insertion moves with removal moves. -/
lemma insertMoves_swap (a b : R → Option K) : insertMoves b a = removeMoves a b := by
  ext r; simp [and_comm]

/-- Vehicle-reassignment moves are symmetric in the two partial assignments. -/
lemma reassignMoves_comm (a b : R → Option K) : reassignMoves a b = reassignMoves b a := by
  ext r; simp only [mem_reassignMoves_iff]
  exact ⟨fun ⟨k₁, k₂, ha, hb, hne⟩ ↦ ⟨k₂, k₁, hb, ha, hne.symm⟩,
    fun ⟨k₂, k₁, hb, ha, hne⟩ ↦ ⟨k₁, k₂, ha, hb, hne.symm⟩⟩

/-- Every disagreement between partial assignments `a` and `b` is uniquely classified as an
insertion move, a removal move, or a vehicle-reassignment move. -/
theorem mismatchFinset_eq_union (a b : R → Option K) :
    mismatchFinset a b = by
      classical exact insertMoves a b ∪ removeMoves a b ∪ reassignMoves a b := by
  classical ext r; cases ha : a r <;> cases hb : b r <;> simp [ha, hb, mem_reassignMoves_iff]

/-- The number of disagreeing requests equals the sum of the cardinalities of insertion, removal,
and vehicle-reassignment moves. -/
theorem card_mismatchFinset_eq_add (a b : R → Option K) :
    (mismatchFinset a b).card =
      (insertMoves a b).card + (removeMoves a b).card + (reassignMoves a b).card := by
  classical
  have hunion : mismatchFinset a b = insertMoves a b ∪ removeMoves a b ∪ reassignMoves a b := by
    ext r; cases ha : a r <;> cases hb : b r <;> simp [ha, hb, mem_reassignMoves_iff]
  have hdisj : Disjoint (insertMoves a b ∪ removeMoves a b) (reassignMoves a b) :=
    Finset.disjoint_union_left.2
      ⟨disjoint_insertMoves_reassignMoves a b, disjoint_removeMoves_reassignMoves a b⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint (disjoint_insertMoves_removeMoves a b)]

end MismatchDecomposition

section RelinkStep
variable {R K : Type*}

/-- Single Path-Relinking coordinate move setting request `r` in `a` to its assignment `b r` in the
guiding assignment `b`. -/
@[expose] noncomputable def relinkAssign (a b : R → Option K) (r : R) : R → Option K := by
  classical exact Function.update a r (b r)

/-- Definitional formula for `relinkAssign`. -/
lemma relinkAssign_def (a b : R → Option K) (r : R) :
    relinkAssign a b r = by classical exact Function.update a r (b r) := rfl

/-- Relinking request `r` updates coordinate `r` to `b r`. -/
@[simp, grind =] lemma relinkAssign_self (a b : R → Option K) (r : R) :
    relinkAssign a b r r = b r := by classical simp [relinkAssign]

/-- Relinking request `r` leaves other coordinates `r' ≠ r` unchanged. -/
@[grind =] lemma relinkAssign_of_ne {a b : R → Option K} {r r' : R} (h : r' ≠ r) :
    relinkAssign a b r r' = a r' := by classical simp [relinkAssign, h]

/-- Relinking request `r` removes `r` from the disagreement set relative to `b`. -/
theorem mismatchFinset_relinkAssign [Fintype R] (a b : R → Option K) (r : R) :
    mismatchFinset (relinkAssign a b r) b = by
      classical exact (mismatchFinset a b).erase r := by
  classical ext x; by_cases hxr : x = r
  · subst hxr; simp
  · simp [hxr, relinkAssign_of_ne hxr]

/-- Relinking any disagreeing request `r ∈ mismatchFinset a b` decreases the disagreement
cardinality by exactly `1`. -/
theorem card_mismatchFinset_relinkAssign [Fintype R] {a b : R → Option K} {r : R}
    (hr : r ∈ mismatchFinset a b) :
    (mismatchFinset (relinkAssign a b r) b).card + 1 = (mismatchFinset a b).card := by
  classical
  have herase : mismatchFinset (relinkAssign a b r) b = (mismatchFinset a b).erase r := by
    ext x; by_cases hxr : x = r
    · subst hxr; simp
    · simp [hxr, relinkAssign_of_ne hxr]
  rw [herase]; exact Finset.card_erase_add_one hr

/-- When `a` and `b` disagree on a single request `r`, relinking `r` reaches `b` exactly. -/
theorem relinkAssign_eq_target_of_card_eq_one [Fintype R] {a b : R → Option K} {r : R}
    (hcard : (mismatchFinset a b).card = 1) (hr : r ∈ mismatchFinset a b) :
    relinkAssign a b r = b := by
  have hzero : (mismatchFinset (relinkAssign a b r) b).card = 0 := by
    have hstep := card_mismatchFinset_relinkAssign hr; omega
  exact mismatchFinset_eq_empty_iff.1 (Finset.card_eq_zero.1 hzero)

end RelinkStep

section BackForwardRelink
variable {R K α : Type*} [Fintype R] [LinearOrder α]

/-- Greedy Path-Relinking move `r* ∈ mismatchFinset cur guide` minimizing
`f (relinkAssign cur guide r)` over a nonempty disagreement set. -/
noncomputable def bestRelinkMove (f : (R → Option K) → α) (cur guide : R → Option K)
    (hne : (mismatchFinset cur guide).Nonempty) : R :=
  (Finset.exists_min_image (mismatchFinset cur guide)
    (fun r ↦ f (relinkAssign cur guide r)) hne).choose

/-- The selected move `bestRelinkMove f cur guide hne` belongs to `mismatchFinset cur guide`. -/
lemma bestRelinkMove_mem (f : (R → Option K) → α) {cur guide : R → Option K}
    (hne : (mismatchFinset cur guide).Nonempty) :
    bestRelinkMove f cur guide hne ∈ mismatchFinset cur guide :=
  (Finset.exists_min_image (mismatchFinset cur guide)
    (fun r ↦ f (relinkAssign cur guide r)) hne).choose_spec.1

/-- `bestRelinkMove` achieves the minimum objective value across all single-step relinking moves in
`mismatchFinset cur guide`. -/
lemma f_relinkAssign_bestRelinkMove_le (f : (R → Option K) → α) {cur guide : R → Option K}
    (hne : (mismatchFinset cur guide).Nonempty) {r : R} (hr : r ∈ mismatchFinset cur guide) :
    f (relinkAssign cur guide (bestRelinkMove f cur guide hne)) ≤
      f (relinkAssign cur guide r) :=
  (Finset.exists_min_image (mismatchFinset cur guide)
    (fun r ↦ f (relinkAssign cur guide r)) hne).choose_spec.2 r hr

/-- Recursive back-and-forward Path-Relinking loop maintaining incumbent `best` while
`1 < (mismatchFinset cur guide).card`, selecting `bestRelinkMove` and alternating endpoints via
`(cur, guide) ↦ (guide, next)` at each step. -/
noncomputable def backForwardRelinkLoop (f : (R → Option K) → α)
    (best cur guide : R → Option K) : R → Option K :=
  if h : 1 < (mismatchFinset cur guide).card then
    let hne : (mismatchFinset cur guide).Nonempty := Finset.card_pos.1 (Nat.zero_lt_of_lt h)
    let next := relinkAssign cur guide (bestRelinkMove f cur guide hne)
    let best' := if f next < f best then next else best
    backForwardRelinkLoop f best' guide next
  else
    best
termination_by (mismatchFinset cur guide).card
decreasing_by
  have hmem : bestRelinkMove f cur guide
      (Finset.card_pos.1 (Nat.zero_lt_of_lt h)) ∈ mismatchFinset cur guide :=
    bestRelinkMove_mem f _
  have hcard := card_mismatchFinset_relinkAssign hmem
  rw [mismatchFinset_comm]; omega

/-- `backForwardRelinkLoop` never worsens the objective value of its incumbent `best`. -/
lemma f_backForwardRelinkLoop_le (f : (R → Option K) → α) (best cur guide : R → Option K) :
    f (backForwardRelinkLoop f best cur guide) ≤ f best := by
  generalize hn : (mismatchFinset cur guide).card = n
  induction n using Nat.strong_induction_on generalizing best cur guide with
  | ind n ih =>
      rw [backForwardRelinkLoop]
      split_ifs with h
      · set hne : (mismatchFinset cur guide).Nonempty := Finset.card_pos.1 (Nat.zero_lt_of_lt h)
        set next := relinkAssign cur guide (bestRelinkMove f cur guide hne)
        set best' := if f next < f best then next else best
        have hlt : (mismatchFinset guide next).card < n := by
          have hcard : (mismatchFinset next guide).card + 1 = (mismatchFinset cur guide).card :=
            card_mismatchFinset_relinkAssign (bestRelinkMove_mem f hne)
          rw [mismatchFinset_comm]; omega
        have hbest' : f best' ≤ f best := by
          dsimp only [best']
          split_ifs with hnext <;> [exact hnext.le; exact le_rfl]
        exact (ih _ hlt best' guide next rfl).trans hbest'
      · exact le_rfl

/-- Back-and-forward Path-Relinking between initial partial assignments `a₀` and `b₀` under
objective `f`, initializing the incumbent to the better endpoint and alternating roles at each
greedy relinking move while `1 < (mismatchFinset cur guide).card`. -/
@[expose] noncomputable def backForwardRelink (f : (R → Option K) → α) (a₀ b₀ : R → Option K) :
    R → Option K :=
  backForwardRelinkLoop f (if f a₀ ≤ f b₀ then a₀ else b₀) a₀ b₀

/-- Definitional formula for `backForwardRelink`. -/
lemma backForwardRelink_def (f : (R → Option K) → α) (a₀ b₀ : R → Option K) :
    backForwardRelink f a₀ b₀ =
      backForwardRelinkLoop f (if f a₀ ≤ f b₀ then a₀ else b₀) a₀ b₀ := rfl

/-- `backForwardRelink` achieves an objective value at most `min (f a₀) (f b₀)`. -/
theorem backForwardRelink_le_min (f : (R → Option K) → α) (a₀ b₀ : R → Option K) :
    f (backForwardRelink f a₀ b₀) ≤ min (f a₀) (f b₀) := by
  rw [backForwardRelink_def]
  refine (f_backForwardRelinkLoop_le f _ a₀ b₀).trans ?_
  split_ifs with h
  · exact le_min le_rfl h
  · exact le_min (le_of_not_ge h) le_rfl

/-- `backForwardRelink` achieves an objective value at most `f a₀`. -/
theorem backForwardRelink_le_left (f : (R → Option K) → α) (a₀ b₀ : R → Option K) :
    f (backForwardRelink f a₀ b₀) ≤ f a₀ :=
  (backForwardRelink_le_min f a₀ b₀).trans (min_le_left _ _)

/-- `backForwardRelink` achieves an objective value at most `f b₀`. -/
theorem backForwardRelink_le_right (f : (R → Option K) → α) (a₀ b₀ : R → Option K) :
    f (backForwardRelink f a₀ b₀) ≤ f b₀ :=
  (backForwardRelink_le_min f a₀ b₀).trans (min_le_right _ _)

/-- When `a₀` and `b₀` disagree on at most one request, `backForwardRelink` terminates immediately
and returns the better of `a₀` and `b₀`. -/
theorem backForwardRelink_of_card_le_one (f : (R → Option K) → α) {a₀ b₀ : R → Option K}
    (hcard : (mismatchFinset a₀ b₀).card ≤ 1) :
    backForwardRelink f a₀ b₀ = if f a₀ ≤ f b₀ then a₀ else b₀ := by
  rw [backForwardRelink_def, backForwardRelinkLoop,
    dite_eq_right_of_eq_false (eq_false (not_lt_of_ge hcard))]

/-- Whenever `1 < (mismatchFinset a₀ b₀).card`, `backForwardRelink f a₀ b₀` dominates every
first-step relinking candidate `relinkAssign a₀ b₀ r` for `r ∈ mismatchFinset a₀ b₀`. -/
theorem backForwardRelink_le_relinkAssign_of_one_lt_card (f : (R → Option K) → α)
    {a₀ b₀ : R → Option K} (hcard : 1 < (mismatchFinset a₀ b₀).card) {r : R}
    (hr : r ∈ mismatchFinset a₀ b₀) :
    f (backForwardRelink f a₀ b₀) ≤ f (relinkAssign a₀ b₀ r) := by
  rw [backForwardRelink_def, backForwardRelinkLoop, dite_eq_left_of_eq_true (eq_true hcard)]
  set hne : (mismatchFinset a₀ b₀).Nonempty := Finset.card_pos.1 (Nat.zero_lt_of_lt hcard)
  set best₀ := if f a₀ ≤ f b₀ then a₀ else b₀
  set next := relinkAssign a₀ b₀ (bestRelinkMove f a₀ b₀ hne)
  set best' := if f next < f best₀ then next else best₀
  have hnext : f best' ≤ f next := by
    dsimp only [best']
    split_ifs with hcmp <;> [exact le_rfl; exact not_lt.1 hcmp]
  exact ((f_backForwardRelinkLoop_le f best' b₀ next).trans hnext).trans
    (f_relinkAssign_bestRelinkMove_le f hne hr)

end BackForwardRelink

section OverwriteSwap

/-- Unbuffered sequential overwrite `(p.1, p.2) ↦ (p.2, p.2)` resulting from assigning the first
component to the second before reading the original first component. -/
@[expose] def sequentialOverwriteSwap {X : Type*} (p : X × X) : X × X := (p.2, p.2)

/-- Definitional formula for `sequentialOverwriteSwap`. -/
lemma sequentialOverwriteSwap_def {X : Type*} (p : X × X) :
    sequentialOverwriteSwap p = (p.2, p.2) := rfl

/-- First coordinate of `sequentialOverwriteSwap p`. -/
@[simp, grind =] lemma sequentialOverwriteSwap_fst {X : Type*} (p : X × X) :
    (sequentialOverwriteSwap p).1 = p.2 := rfl

/-- Second coordinate of `sequentialOverwriteSwap p`. -/
@[simp, grind =] lemma sequentialOverwriteSwap_snd {X : Type*} (p : X × X) :
    (sequentialOverwriteSwap p).2 = p.2 := rfl

/-- Both components of `sequentialOverwriteSwap p` coincide. -/
lemma sequentialOverwriteSwap_fst_eq_snd {X : Type*} (p : X × X) :
    (sequentialOverwriteSwap p).1 = (sequentialOverwriteSwap p).2 := rfl

/-- For any pair with distinct components `p.1 ≠ p.2`, `sequentialOverwriteSwap p` differs from the
simultaneous swap `p.swap`. -/
lemma sequentialOverwriteSwap_ne_swap {X : Type*} {p : X × X} (h : p.1 ≠ p.2) :
    sequentialOverwriteSwap p ≠ p.swap :=
  fun heq ↦ h (congrArg Prod.snd heq).symm

/-- Applying `sequentialOverwriteSwap` to any pair of partial assignments collapses their
disagreement set to `∅`. -/
lemma mismatchFinset_sequentialOverwriteSwap {R K : Type*} [Fintype R]
    (p : (R → Option K) × (R → Option K)) :
    mismatchFinset (sequentialOverwriteSwap p).1 (sequentialOverwriteSwap p).2 = ∅ := by simp

end OverwriteSwap

/-! ### Normalized attribute similarity and pairwise time-window compatibility -/

section SimilarityAndCompatibility

/-- Min-max normalized attribute similarity `1 - |v₁ - v₂| / (fmax - fmin)` of real feature values
`v₁, v₂` relative to feature bounds `[fmin, fmax]`. -/
@[expose] noncomputable def attrSim (fmin fmax v₁ v₂ : ℝ) : ℝ := 1 - |v₁ - v₂| / (fmax - fmin)

/-- Definitional formula for `attrSim`. -/
lemma attrSim_def (fmin fmax v₁ v₂ : ℝ) :
    attrSim fmin fmax v₁ v₂ = 1 - |v₁ - v₂| / (fmax - fmin) := rfl

/-- Arithmetic-mean normalized attribute similarity across a finite attribute set `A` for requests
`r₁` and `r₂`. -/
@[expose] noncomputable def aggSim {R A : Type*} [Fintype A] (fmin fmax : A → ℝ)
    (feat : R → A → ℝ) (r₁ r₂ : R) : ℝ :=
  (∑ a : A, attrSim (fmin a) (fmax a) (feat r₁ a) (feat r₂ a)) / (Fintype.card A : ℝ)

/-- Definitional formula for `aggSim`. -/
lemma aggSim_def {R A : Type*} [Fintype A] (fmin fmax : A → ℝ) (feat : R → A → ℝ) (r₁ r₂ : R) :
    aggSim fmin fmax feat r₁ r₂ =
      (∑ a : A, attrSim (fmin a) (fmax a) (feat r₁ a) (feat r₂ a)) / (Fintype.card A : ℝ) := rfl

/-- Single-attribute similarity is symmetric in the two feature values. -/
lemma attrSim_comm (fmin fmax v₁ v₂ : ℝ) : attrSim fmin fmax v₁ v₂ = attrSim fmin fmax v₂ v₁ := by
  simp only [attrSim_def, abs_sub_comm]

/-- Aggregated multi-attribute similarity is symmetric in the two requests. -/
lemma aggSim_comm {R A : Type*} [Fintype A] (fmin fmax : A → ℝ) (feat : R → A → ℝ) (r₁ r₂ : R) :
    aggSim fmin fmax feat r₁ r₂ = aggSim fmin fmax feat r₂ r₁ := by
  simp only [aggSim_def]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ attrSim_comm (fmin a) (fmax a) (feat r₁ a) (feat r₂ a)

/-- Identical feature values have unit normalized similarity. -/
@[simp, grind =] lemma attrSim_self (fmin fmax v : ℝ) : attrSim fmin fmax v v = 1 := by
  simp [attrSim_def]

/-- Any request has unit aggregated similarity with itself over a nonempty finite attribute set. -/
@[simp, grind =] lemma aggSim_self {R A : Type*} [Fintype A] [Nonempty A] (fmin fmax : A → ℝ)
    (feat : R → A → ℝ) (r : R) : aggSim fmin fmax feat r r = 1 := by
  simp [aggSim_def]

/-- Opposite interval endpoints `fmin` and `fmax` have similarity `0` when `fmin < fmax`. -/
lemma attrSim_endpoints {fmin fmax : ℝ} (h : fmin < fmax) :
    attrSim fmin fmax fmin fmax = 0 := by
  have hpos : 0 < fmax - fmin := sub_pos.2 h
  rw [attrSim_def, abs_sub_comm, abs_of_pos hpos, div_self hpos.ne', sub_self]

/-- Whenever `fmin ≤ fmax`, `attrSim fmin fmax v₁ v₂` is bounded above by `1`. -/
lemma attrSim_le_one {fmin fmax : ℝ} (h : fmin ≤ fmax) (v₁ v₂ : ℝ) :
    attrSim fmin fmax v₁ v₂ ≤ 1 := by
  linarith [attrSim_def fmin fmax v₁ v₂, div_nonneg (abs_nonneg (v₁ - v₂)) (sub_nonneg.2 h)]

/-- For `fmin < fmax` and feature values `v₁, v₂ ∈ [fmin, fmax]`, `attrSim` lies in `[0, 1]`. -/
theorem attrSim_mem_Icc {fmin fmax v₁ v₂ : ℝ} (h : fmin < fmax)
    (hv₁ : v₁ ∈ Set.Icc fmin fmax) (hv₂ : v₂ ∈ Set.Icc fmin fmax) :
    attrSim fmin fmax v₁ v₂ ∈ Set.Icc 0 1 := by
  refine ⟨?_, attrSim_le_one h.le v₁ v₂⟩
  have habs : |v₁ - v₂| ≤ fmax - fmin :=
    abs_sub_le_iff.2 ⟨by linarith [hv₁.2, hv₂.1], by linarith [hv₂.2, hv₁.1]⟩
  linarith [attrSim_def fmin fmax v₁ v₂, (div_le_one (sub_pos.2 h)).2 habs]

/-- Over a nonempty finite attribute set with non-degenerate intervals `fmin a < fmax a` and
in-range features `feat r a ∈ [fmin a, fmax a]`, `aggSim` lies in `[0, 1]`. -/
theorem aggSim_mem_Icc {R A : Type*} [Fintype A] [Nonempty A] {fmin fmax : A → ℝ}
    {feat : R → A → ℝ} (hbounds : ∀ a, fmin a < fmax a)
    (hfeat : ∀ r a, feat r a ∈ Set.Icc (fmin a) (fmax a)) (r₁ r₂ : R) :
    aggSim fmin fmax feat r₁ r₂ ∈ Set.Icc 0 1 := by
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hmem : ∀ a : A, attrSim (fmin a) (fmax a) (feat r₁ a) (feat r₂ a) ∈ Set.Icc 0 1 :=
    fun a ↦ attrSim_mem_Icc (hbounds a) (hfeat r₁ a) (hfeat r₂ a)
  rw [aggSim_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun a _ ↦ (hmem a).1) hcard_pos.le, ?_⟩
  rw [div_le_one hcard_pos]
  calc
    ∑ a : A, attrSim (fmin a) (fmax a) (feat r₁ a) (feat r₂ a)
        ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ (hmem a).2
    _ = (Fintype.card A : ℝ) := by simp

/-- For `fmin < fmax`, `attrSim` is antitone with respect to the absolute feature gap
`|v₁ - v₂|`. -/
theorem attrSim_le_attrSim_of_abs_sub_le {fmin fmax u₁ u₂ v₁ v₂ : ℝ} (h : fmin < fmax)
    (habs : |u₁ - u₂| ≤ |v₁ - v₂|) :
    attrSim fmin fmax v₁ v₂ ≤ attrSim fmin fmax u₁ u₂ := by
  have hdiv : |u₁ - u₂| / (fmax - fmin) ≤ |v₁ - v₂| / (fmax - fmin) :=
    div_le_div_of_nonneg_right habs (sub_pos.2 h).le
  linarith [attrSim_def fmin fmax u₁ u₂, attrSim_def fmin fmax v₁ v₂]

/-- For `fmin < fmax`, `attrSim fmin fmax v₁ v₂ = 1` holds if and only if `v₁ = v₂`. -/
lemma attrSim_eq_one_iff {fmin fmax v₁ v₂ : ℝ} (h : fmin < fmax) :
    attrSim fmin fmax v₁ v₂ = 1 ↔ v₁ = v₂ := by
  have hne : fmax - fmin ≠ 0 := (sub_pos.2 h).ne'
  rw [attrSim_def, sub_eq_self, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact ⟨fun hdisj ↦ hdisj.resolve_right hne, fun hv ↦ Or.inl hv⟩

/-- Pairwise time-window gap `max |l₁ - e₂ - t₁₂| |l₂ - e₁ - t₁₂|` between two nodes with time
windows `[e₁, l₁]` and `[e₂, l₂]` separated by direct travel time `t₁₂`. -/
@[expose] noncomputable def pairWindowGap (l₁ e₁ l₂ e₂ t₁₂ : ℝ) : ℝ :=
  max |l₁ - e₂ - t₁₂| |l₂ - e₁ - t₁₂|

/-- Definitional formula for `pairWindowGap`. -/
lemma pairWindowGap_def (l₁ e₁ l₂ e₂ t₁₂ : ℝ) :
    pairWindowGap l₁ e₁ l₂ e₂ t₁₂ = max |l₁ - e₂ - t₁₂| |l₂ - e₁ - t₁₂| := rfl

/-- `pairWindowGap` is always nonnegative. -/
@[simp] lemma pairWindowGap_nonneg (l₁ e₁ l₂ e₂ t₁₂ : ℝ) : 0 ≤ pairWindowGap l₁ e₁ l₂ e₂ t₁₂ :=
  le_max_of_le_left (abs_nonneg _)

/-- `pairWindowGap` is symmetric when exchanging `(l₁, e₁)` with `(l₂, e₂)` under a common travel
time `t`. -/
lemma pairWindowGap_comm (l₁ e₁ l₂ e₂ t : ℝ) :
    pairWindowGap l₁ e₁ l₂ e₂ t = pairWindowGap l₂ e₂ l₁ e₁ t := max_comm _ _

/-- Four-term pairwise request time-window compatibility measure summing `pairWindowGap` across
pickup-pickup (`tpp`), pickup-dropoff (`tpd`), dropoff-pickup (`tdp`), and dropoff-dropoff (`tdd`)
transitions. -/
@[expose] noncomputable def requestCompat
    (lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd : ℝ) : ℝ :=
  pairWindowGap lp₁ ep₁ lp₂ ep₂ tpp + pairWindowGap lp₁ ep₁ ld₂ ed₂ tpd +
    pairWindowGap ld₁ ed₁ lp₂ ep₂ tdp + pairWindowGap ld₁ ed₁ ld₂ ed₂ tdd

/-- Definitional formula for `requestCompat`. -/
lemma requestCompat_def (lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd : ℝ) :
    requestCompat lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd =
      pairWindowGap lp₁ ep₁ lp₂ ep₂ tpp + pairWindowGap lp₁ ep₁ ld₂ ed₂ tpd +
        pairWindowGap ld₁ ed₁ lp₂ ep₂ tdp + pairWindowGap ld₁ ed₁ ld₂ ed₂ tdd := rfl

/-- `requestCompat` is always nonnegative. -/
@[simp] lemma requestCompat_nonneg (lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd : ℝ) :
    0 ≤ requestCompat lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd := by
  rw [requestCompat_def]
  linarith [pairWindowGap_nonneg lp₁ ep₁ lp₂ ep₂ tpp, pairWindowGap_nonneg lp₁ ep₁ ld₂ ed₂ tpd,
    pairWindowGap_nonneg ld₁ ed₁ lp₂ ep₂ tdp, pairWindowGap_nonneg ld₁ ed₁ ld₂ ed₂ tdd]

/-- Exchanging the two requests while swapping cross-transition travel times `tpd` and `tdp` leaves
`requestCompat` invariant. -/
lemma requestCompat_swap (lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd : ℝ) :
    requestCompat lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd =
      requestCompat lp₂ ep₂ ld₂ ed₂ lp₁ ep₁ ld₁ ed₁ tpp tdp tpd tdd := by
  simp only [requestCompat_def, pairWindowGap_comm lp₁ ep₁ lp₂ ep₂ tpp,
    pairWindowGap_comm lp₁ ep₁ ld₂ ed₂ tpd, pairWindowGap_comm ld₁ ed₁ lp₂ ep₂ tdp,
    pairWindowGap_comm ld₁ ed₁ ld₂ ed₂ tdd]; ring

/-- When cross-transition travel times coincide (`tpd = tdp`) alongside symmetric `tpp` and `tdd`,
`requestCompat` is symmetric in the two requests' time windows. -/
theorem requestCompat_comm {lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd : ℝ}
    (ht : tpd = tdp) :
    requestCompat lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tdp tdd =
      requestCompat lp₂ ep₂ ld₂ ed₂ lp₁ ep₁ ld₁ ed₁ tpp tpd tdp tdd := by
  subst ht; exact requestCompat_swap lp₁ ep₁ ld₁ ed₁ lp₂ ep₂ ld₂ ed₂ tpp tpd tpd tdd

end SimilarityAndCompatibility

/-! ### Non-degenerate `Fin 5`-operator and `Fin 3`-request witnesses -/

section Witnesses

private def fin5SampleSteps : List (Fin 5 × ScoreOutcome) :=
  [(0, .newBest), (1, .improving), (2, .nonImproving)]

-- Non-degenerate `Fin 5` operator simplex witness verifying uniform initialization `1 / 5`,
-- multi-step score positivity, simplex normalization, strict probability increase on rewarded
-- operator `0` (`1 / 5 < 2 / 5`), and strict probability decrease on penalized operator `2`
-- (`1 / 15 < 1 / 5`).
example :
    let sc₀ : Fin 5 → ℝ := fun _ ↦ 1
    let sc₁ : Fin 5 → ℝ := foldOutcomes 1 2 1 (1 / 2) sc₀ fin5SampleSteps
    operatorProb sc₀ 0 = 1 / 5 ∧
      (∀ i : Fin 5, 0 < sc₁ i) ∧
      (∑ i : Fin 5, operatorProb sc₁ i = 1) ∧
      operatorProb sc₁ 0 = 2 / 5 ∧
      operatorProb sc₁ 2 = 1 / 15 ∧
      operatorProb sc₀ 0 < operatorProb sc₁ 0 ∧
      operatorProb sc₁ 2 < operatorProb sc₀ 2 := by
  dsimp only
  have hpos₁ : ∀ i : Fin 5,
      0 < foldOutcomes 1 2 1 (1 / 2) (fun _ : Fin 5 ↦ 1) fin5SampleSteps i :=
    foldOutcomes_pos (fun _ ↦ one_pos) (by norm_num) (by norm_num) (by norm_num) fin5SampleSteps
  have hprob₀ : operatorProb (fun _ : Fin 5 ↦ (1 : ℝ)) (0 : Fin 5) = 1 / 5 := by
    rw [operatorProb_const one_pos (0 : Fin 5)]; norm_num
  have hprob₀_two : operatorProb (fun _ : Fin 5 ↦ (1 : ℝ)) (2 : Fin 5) = 1 / 5 := by
    rw [operatorProb_const one_pos (2 : Fin 5)]; norm_num
  have hsc₁_eval :
      scoreSum (foldOutcomes 1 2 1 (1 / 2) (fun _ : Fin 5 ↦ 1) fin5SampleSteps) = 15 / 2 := by
    simp only [fin5SampleSteps, foldOutcomes_cons, foldOutcomes_nil, applyOutcome_newBest,
      applyOutcome_improving, applyOutcome_nonImproving, scoreSum_penalizeScore,
      scoreSum_rewardScore]
    rw [rewardScore_of_ne (by decide : (2 : Fin 5) ≠ 1),
      rewardScore_of_ne (by decide : (2 : Fin 5) ≠ 0)]
    simp only [scoreSum_def, Fin.sum_univ_five]; norm_num
  have hp₁_zero :
      operatorProb (foldOutcomes 1 2 1 (1 / 2) (fun _ : Fin 5 ↦ 1) fin5SampleSteps) 0 = 2 / 5 := by
    rw [operatorProb_def, hsc₁_eval]
    simp only [fin5SampleSteps, foldOutcomes_cons, foldOutcomes_nil, applyOutcome_newBest,
      applyOutcome_improving, applyOutcome_nonImproving]
    rw [penalizeScore_of_ne (by decide : (0 : Fin 5) ≠ 2),
      rewardScore_of_ne (by decide : (0 : Fin 5) ≠ 1), rewardScore_self]; norm_num
  have hp₁_two :
      operatorProb (foldOutcomes 1 2 1 (1 / 2) (fun _ : Fin 5 ↦ 1) fin5SampleSteps) 2 =
        1 / 15 := by
    rw [operatorProb_def, hsc₁_eval]
    simp only [fin5SampleSteps, foldOutcomes_cons, foldOutcomes_nil, applyOutcome_newBest,
      applyOutcome_improving, applyOutcome_nonImproving, penalizeScore_self]
    rw [rewardScore_of_ne (by decide : (2 : Fin 5) ≠ 1),
      rewardScore_of_ne (by decide : (2 : Fin 5) ≠ 0)]; norm_num
  refine ⟨hprob₀, hpos₁, sum_operatorProb_eq_one hpos₁, hp₁_zero, hp₁_two, ?_, ?_⟩
  · rw [hprob₀, hp₁_zero]; norm_num
  · rw [hp₁_two, hprob₀_two]; norm_num

private def fin3AssignA : Fin 3 → Option (Fin 2)
  | 0 => none | 1 => some 0 | 2 => some 0

private def fin3AssignB : Fin 3 → Option (Fin 2)
  | 0 => some 0 | 1 => none | 2 => some 1

private def fin3AssignCost (a : Fin 3 → Option (Fin 2)) : ℝ :=
  (match a 0 with | none => 10 | some 0 => 2 | some 1 => 5) +
    (match a 1 with | none => 9 | some 0 => 1 | some 1 => 5) +
    (match a 2 with | none => 10 | some 0 => 8 | some 1 => 2)

-- Non-degenerate `Fin 3`-request Path-Relinking witness simultaneously inhabiting all three move
-- classes (`insertMoves`, `removeMoves`, `reassignMoves`) with `(mismatchFinset a₀ b₀).card = 3`
-- and achieving a strictly better hybrid assignment (`cost < min 19 13`) via `backForwardRelink`.
example :
    (insertMoves fin3AssignA fin3AssignB).card = 1 ∧
      (removeMoves fin3AssignA fin3AssignB).card = 1 ∧
      (reassignMoves fin3AssignA fin3AssignB).card = 1 ∧
      (mismatchFinset fin3AssignA fin3AssignB).card = 3 ∧
      fin3AssignCost fin3AssignA = 19 ∧
      fin3AssignCost fin3AssignB = 13 ∧
      fin3AssignCost (backForwardRelink fin3AssignCost fin3AssignA fin3AssignB) <
        min (fin3AssignCost fin3AssignA) (fin3AssignCost fin3AssignB) := by
  have hins : insertMoves fin3AssignA fin3AssignB = {0} := by
    ext ⟨r, hr⟩; rcases r with _ | _ | _ | r <;>
      [simp [fin3AssignA, fin3AssignB]; simp [fin3AssignA, fin3AssignB];
        simp [fin3AssignA, fin3AssignB]; omega]
  have hrem : removeMoves fin3AssignA fin3AssignB = {1} := by
    ext ⟨r, hr⟩; rcases r with _ | _ | _ | r <;>
      [simp [fin3AssignA, fin3AssignB]; simp [fin3AssignA, fin3AssignB];
        simp [fin3AssignA, fin3AssignB]; omega]
  have hrea : reassignMoves fin3AssignA fin3AssignB = {2} := by
    ext ⟨r, hr⟩; rcases r with _ | _ | _ | r <;>
      [simp [mem_reassignMoves_iff, fin3AssignA, fin3AssignB];
        simp [mem_reassignMoves_iff, fin3AssignA, fin3AssignB];
        simp [mem_reassignMoves_iff, fin3AssignA, fin3AssignB]; omega]
  have hcard : (mismatchFinset fin3AssignA fin3AssignB).card = 3 := by
    rw [card_mismatchFinset_eq_add, hins, hrem, hrea]; rfl
  have hcostA : fin3AssignCost fin3AssignA = 19 := by
    simp only [fin3AssignCost, fin3AssignA]; norm_num
  have hcostB : fin3AssignCost fin3AssignB = 13 := by
    simp only [fin3AssignCost, fin3AssignB]; norm_num
  have hstep0 : fin3AssignCost (relinkAssign fin3AssignA fin3AssignB 0) = 11 := by
    have hr0 : relinkAssign fin3AssignA fin3AssignB 0 0 = some 0 := by simp [fin3AssignB]
    have hr1 : relinkAssign fin3AssignA fin3AssignB 0 1 = some 0 := by
      rw [relinkAssign_of_ne (by decide : (1 : Fin 3) ≠ 0)]; rfl
    have hr2 : relinkAssign fin3AssignA fin3AssignB 0 2 = some 0 := by
      rw [relinkAssign_of_ne (by decide : (2 : Fin 3) ≠ 0)]; rfl
    simp only [fin3AssignCost, hr0, hr1, hr2]; norm_num
  have hgt1 : 1 < (mismatchFinset fin3AssignA fin3AssignB).card := by omega
  have hmem0 : (0 : Fin 3) ∈ mismatchFinset fin3AssignA fin3AssignB := by
    simp [fin3AssignA, fin3AssignB]
  have hdom := backForwardRelink_le_relinkAssign_of_one_lt_card fin3AssignCost hgt1 hmem0
  refine ⟨by rw [hins]; rfl, by rw [hrem]; rfl, by rw [hrea]; rfl, hcard, hcostA, hcostB, ?_⟩
  rw [hcostA, hcostB]
  have hmin : (13 : ℝ) = min 19 13 := by norm_num
  linarith

private def fin3FeatMin : Fin 2 → ℝ | 0 => 1 | 1 => 10

private def fin3FeatMax : Fin 2 → ℝ | 0 => 5 | 1 => 30

private def fin3Feat : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 1 | 0, 1 => 10
  | 1, 0 => 3 | 1, 1 => 20
  | 2, 0 => 5 | 2, 1 => 30

-- Non-degenerate `Fin 3`-request similarity and time-window compatibility witness verifying
-- self-similarity `1`, interior midpoint similarity `1 / 2 ∈ [0, 1]`, antipodal endpoint
-- similarity `0`, strict positivity of `requestCompat`, and symmetry under `tpd = tdp`.
example :
    aggSim fin3FeatMin fin3FeatMax fin3Feat 0 0 = 1 ∧
      aggSim fin3FeatMin fin3FeatMax fin3Feat 0 1 = 1 / 2 ∧
      aggSim fin3FeatMin fin3FeatMax fin3Feat 0 2 = 0 ∧
      aggSim fin3FeatMin fin3FeatMax fin3Feat 0 1 ∈ Set.Icc 0 1 ∧
      requestCompat 20 10 50 35 25 12 60 40 5 8 8 6 = 101 ∧
      requestCompat 20 10 50 35 25 12 60 40 5 8 8 6 =
        requestCompat 25 12 60 40 20 10 50 35 5 8 8 6 := by
  have h01 : aggSim fin3FeatMin fin3FeatMax fin3Feat 0 1 = 1 / 2 := by
    simp only [aggSim_def, attrSim_def, Fin.sum_univ_two, Fintype.card_fin,
      fin3FeatMin, fin3FeatMax, fin3Feat]; norm_num
  have h02 : aggSim fin3FeatMin fin3FeatMax fin3Feat 0 2 = 0 := by
    simp only [aggSim_def, attrSim_def, Fin.sum_univ_two, Fintype.card_fin,
      fin3FeatMin, fin3FeatMax, fin3Feat]; norm_num
  have hcompat : requestCompat 20 10 50 35 25 12 60 40 5 8 8 6 = 101 := by
    simp only [requestCompat_def, pairWindowGap_def]; norm_num
  refine ⟨aggSim_self fin3FeatMin fin3FeatMax fin3Feat 0, h01, h02, ?_, hcompat,
    requestCompat_comm rfl⟩
  rw [h01]; exact ⟨by norm_num, by norm_num⟩

end Witnesses

end PaperLib.DialARide
