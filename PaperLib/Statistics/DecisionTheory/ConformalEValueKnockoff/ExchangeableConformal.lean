/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.ConformalQuantile
public import PaperLib.Statistics.Resampling.ConformalPrediction

import PaperLib.Statistics.Conformal.ConditionalExchangeability
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Exchangeable Rank Order and Split/Full Conformal Coverage

Finite-sample distribution-free coverage guarantees for split and full conformal prediction under
exchangeability, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Statistics.DecisionTheory.conformalRankCount`: upper-tail conformal rank count
  `#{j ∈ Fin (n + 1) | s i ≤ s j}` of coordinate `i` among `n + 1` nonconformity scores.
* `PaperLib.Statistics.DecisionTheory.conformalRankPValue`: normalized conformal rank p-value
  `(1 / (n + 1)) * #{j ∈ Fin (n + 1) | s i ≤ s j}` in `(0, 1]`.
* `PaperLib.Statistics.DecisionTheory.splitConformalQuantile`: inflated finite-sample split
  conformal quantile in `EReal`, defined via `ProbabilityTheory.empiricalQuantile` at
  `ProbabilityTheory.conformalLevel`.
* `PaperLib.Statistics.DecisionTheory.splitConformalPredSet`: split conformal prediction set
  `{y | (s x y : EReal) ≤ splitConformalQuantile α (cal scores)}`.
* `PaperLib.Statistics.DecisionTheory.fullConformalScore`: multiset-symmetric full conformal
  nonconformity score `Δ (Finset.univ.val.map z) (z j)`.
* `PaperLib.Statistics.DecisionTheory.fullConformalPredRegion`,
  `PaperLib.Statistics.DecisionTheory.strictFullConformalPredRegion`: non-strict and strict full
  conformal prediction regions.
* `PaperLib.Statistics.DecisionTheory.splitConformalMiscoverageRisk`: decision-theoretic
  miscoverage risk of split conformal prediction at level `α`.

## Main results

* `PaperLib.Statistics.DecisionTheory.one_le_conformalRankCount`,
  `PaperLib.Statistics.DecisionTheory.conformalRankCount_le`,
  `PaperLib.Statistics.DecisionTheory.conformalRankCount_comp_perm`,
  `PaperLib.Statistics.DecisionTheory.measurable_conformalRankCount`,
  `PaperLib.Statistics.DecisionTheory.conformalRankPValue_pos`,
  `PaperLib.Statistics.DecisionTheory.conformalRankPValue_le_one`,
  `PaperLib.Statistics.DecisionTheory.conformalRankPValue_comp_perm`,
  `PaperLib.Statistics.DecisionTheory.measurable_conformalRankPValue`: bounds, permutation
  equivariance, and Borel measurability for conformal rank counts and rank p-values.
* `PaperLib.Statistics.DecisionTheory.le_splitConformalQuantile_iff_lt_rankPValue`: exact
  finite-sample duality between the inflated split conformal quantile and the upper-tail conformal
  rank p-value for all `α ∈ [0, 1]`, allowing arbitrary score ties.
* `PaperLib.Statistics.DecisionTheory.splitConformalPredSet_eq_splitConformalRegion`:
  identification of `splitConformalPredSet` with `ProbabilityTheory.splitConformalRegion` across
  all `α : ℝ`.
* `PaperLib.Statistics.DecisionTheory.fullConformalScore_comp_perm`,
  `PaperLib.Statistics.DecisionTheory.strictFullConformalPredRegion_subset`,
  `PaperLib.Statistics.DecisionTheory.splitConformalMiscoverageRisk_nonneg`: permutation
  equivariance, region inclusion, and risk nonnegativity.
* `PaperLib.Statistics.DecisionTheory.splitConformal_miscoverageRisk_le`: distribution-free
  split conformal miscoverage risk control `≤ α` under exchangeability.
* `PaperLib.Statistics.DecisionTheory.splitConformal_tieFree_grid_coverage_eq`: exact coverage
  equality `1 - α` on the grid `α = k / (n + 1)` (`1 ≤ k ≤ n`) under tie-free exchangeable scores.
* `PaperLib.Statistics.DecisionTheory.exchangeableRank_conformalCoverage_bounds`: two-sided
  split conformal coverage bounds and full / strict-full conformal coverage bounds under
  exchangeability.

## References

* J. Lei, M. G'Sell, A. Rinaldo, R. J. Tibshirani, and L. Wasserman, *Distribution-free
  predictive inference for regression*, Journal of the American Statistical Association 113(523),
  1094--1111, 2018, Theorem 2.1.
* V. Vovk, A. Gammerman, and G. Shafer, *Algorithmic Learning in a Random World*, Springer, 2005.

## Tags

conformal prediction, exchangeability, rank p-value, split conformal, full conformal,
distribution-free coverage
-/

public section
noncomputable section

namespace PaperLib.Statistics.DecisionTheory

open MeasureTheory Statistics TauCeti TauCeti.Probability
open _root_.ProbabilityTheory hiding fullConformalScore
open scoped BigOperators ENNReal NNReal

/-- Upper-tail conformal rank count `#{j ∈ Fin (n + 1) | s i ≤ s j}` of coordinate `i` among
`n + 1` nonconformity scores `s : Fin (n + 1) → ℝ`. -/
def conformalRankCount {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (n + 1) ↦ s i ≤ s j).card

/-- Definitional expansion of `conformalRankCount`. -/
theorem conformalRankCount_def {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    conformalRankCount s i =
      (Finset.univ.filter fun j : Fin (n + 1) ↦ s i ≤ s j).card := by rfl

/-- Pointwise evaluation formula for `conformalRankCount`. -/
theorem conformalRankCount_apply {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    conformalRankCount s i =
      (Finset.univ.filter fun j : Fin (n + 1) ↦ s i ≤ s j).card := by rfl

/-- Lower bound `1 ≤ conformalRankCount s i` from self-comparison at coordinate `i`. -/
theorem one_le_conformalRankCount {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    1 ≤ conformalRankCount s i := by
  rw [conformalRankCount_def, Finset.one_le_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Upper bound `conformalRankCount s i ≤ n + 1` by cardinality of `Fin (n + 1)`. -/
theorem conformalRankCount_le {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    conformalRankCount s i ≤ n + 1 := by
  rw [conformalRankCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Permutation equivariance `conformalRankCount (s ∘ σ) i = conformalRankCount s (σ i)` for any
`σ : Equiv.Perm (Fin (n + 1))`. -/
theorem conformalRankCount_comp_perm {n : ℕ} (s : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    conformalRankCount (s ∘ σ) i = conformalRankCount s (σ i) := by
  rw [conformalRankCount_def, conformalRankCount_def]
  refine Finset.card_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro j hj; simpa [Function.comp_apply] using hj
  · intro j hj
    exact ⟨σ.symm j, by simpa [Function.comp_apply, σ.apply_symm_apply] using hj,
      σ.apply_symm_apply j⟩

/-- Measurability of `s ↦ conformalRankCount s i` on `Fin (n + 1) → ℝ`. -/
@[fun_prop]
theorem measurable_conformalRankCount {n : ℕ} (i : Fin (n + 1)) :
    Measurable fun s : Fin (n + 1) → ℝ ↦ conformalRankCount s i := by
  have hEq : (fun s : Fin (n + 1) → ℝ ↦ conformalRankCount s i) =
      fun s ↦ ∑ j : Fin (n + 1), if s i ≤ s j then (1 : ℕ) else 0 :=
    funext fun s ↦ by rw [conformalRankCount_def, Finset.card_filter]
  rw [hEq]
  exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
    measurable_const measurable_const

/-- Conformal rank p-value `(1 / (n + 1)) * #{j ∈ Fin (n + 1) | s i ≤ s j}` in `(0, 1]`. -/
def conformalRankPValue {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (conformalRankCount s i : ℝ) / ((n : ℝ) + 1)

/-- Definitional expansion of `conformalRankPValue`. -/
theorem conformalRankPValue_def {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    conformalRankPValue s i = (conformalRankCount s i : ℝ) / ((n : ℝ) + 1) := by rfl

/-- Pointwise evaluation formula for `conformalRankPValue`. -/
theorem conformalRankPValue_apply {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    conformalRankPValue s i = (conformalRankCount s i : ℝ) / ((n : ℝ) + 1) := by rfl

/-- Strict positivity `0 < conformalRankPValue s i`. -/
theorem conformalRankPValue_pos {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 < conformalRankPValue s i := by
  rw [conformalRankPValue_def]
  have : (1 : ℝ) ≤ (conformalRankCount s i : ℝ) := by exact_mod_cast one_le_conformalRankCount s i
  positivity

/-- Unit upper bound `conformalRankPValue s i ≤ 1`. -/
theorem conformalRankPValue_le_one {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    conformalRankPValue s i ≤ 1 := by
  rw [conformalRankPValue_def, div_le_one (by positivity)]
  exact_mod_cast conformalRankCount_le s i

/-- Permutation equivariance `conformalRankPValue (s ∘ σ) i = conformalRankPValue s (σ i)` for
any `σ : Equiv.Perm (Fin (n + 1))`. -/
theorem conformalRankPValue_comp_perm {n : ℕ} (s : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    conformalRankPValue (s ∘ σ) i = conformalRankPValue s (σ i) := by
  rw [conformalRankPValue_def, conformalRankPValue_def, conformalRankCount_comp_perm]

/-- Measurability of `s ↦ conformalRankPValue s i` on `Fin (n + 1) → ℝ`. -/
@[fun_prop]
theorem measurable_conformalRankPValue {n : ℕ} (i : Fin (n + 1)) :
    Measurable fun s : Fin (n + 1) → ℝ ↦ conformalRankPValue s i :=
  ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_conformalRankCount i)).div_const _

/-- Inflated finite-sample split conformal quantile `q_{1 - α}(s_1, ..., s_n)` in `EReal`:
returns `⊥` for `1 ≤ α`, `⊤` for `α < 1 / (n + 1)`, and
`ProbabilityTheory.empiricalQuantile (ProbabilityTheory.conformalLevel n α) s` otherwise. -/
def splitConformalQuantile (α : ℝ) {n : ℕ} (s : Fin n → ℝ) : EReal :=
  if 1 ≤ α then ⊥
  else if α < 1 / ((n : ℝ) + 1) then ⊤
  else (ProbabilityTheory.empiricalQuantile (ProbabilityTheory.conformalLevel n α) s : EReal)

/-- Definitional expansion of `splitConformalQuantile`. -/
theorem splitConformalQuantile_def (α : ℝ) {n : ℕ} (s : Fin n → ℝ) :
    splitConformalQuantile α s =
      if 1 ≤ α then ⊥
      else if α < 1 / ((n : ℝ) + 1) then ⊤
      else (ProbabilityTheory.empiricalQuantile (ProbabilityTheory.conformalLevel n α) s : EReal) :=
  by rfl

/-- Split conformal prediction set `{y | s x y ≤ splitConformalQuantile α (cal scores)}`. -/
def splitConformalPredSet {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (α : ℝ) : Set 𝒴 :=
  {y | (s x y : EReal) ≤ splitConformalQuantile α (fun i : Fin n ↦ s (cal i).1 (cal i).2)}

/-- Definitional expansion of `splitConformalPredSet`. -/
theorem splitConformalPredSet_def {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (α : ℝ) :
    splitConformalPredSet s cal x α =
      {y | (s x y : EReal) ≤ splitConformalQuantile α (fun i : Fin n ↦ s (cal i).1 (cal i).2)} :=
  by rfl

/-- Membership characterization for `splitConformalPredSet`. -/
@[simp]
theorem mem_splitConformalPredSet_iff {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) (y : 𝒴) :
    y ∈ splitConformalPredSet s cal x α ↔
      (s x y : EReal) ≤ splitConformalQuantile α (fun i : Fin n ↦ s (cal i).1 (cal i).2) := by
  rw [splitConformalPredSet_def]; rfl

private lemma conformalRankCount_snoc_last {n : ℕ} (sCal : Fin n → ℝ) (yScore : ℝ) :
    conformalRankCount (Fin.snoc sCal yScore) (Fin.last n) =
      (Finset.univ.filter fun i : Fin n ↦ yScore ≤ sCal i).card + 1 := by
  rw [conformalRankCount_def]
  have hpart : (Finset.univ.filter fun j : Fin (n + 1) ↦
      (Fin.snoc sCal yScore : Fin (n + 1) → ℝ) (Fin.last n) ≤
        (Fin.snoc sCal yScore : Fin (n + 1) → ℝ) j) =
      ((Finset.univ.filter fun i : Fin n ↦ yScore ≤ sCal i).map Fin.castSuccEmb) ∪
        {Fin.last n} := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp [Fin.snoc_castSucc]
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_singleton]
  rw [Finset.disjoint_singleton_right]
  simp

/-- Exact duality between the inflated split conformal quantile and the upper-tail conformal rank
p-value for all `α ∈ [0, 1]` (allowing arbitrary score ties). -/
theorem le_splitConformalQuantile_iff_lt_rankPValue {n : ℕ} (sCal : Fin n → ℝ) (yScore : ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (yScore : EReal) ≤ splitConformalQuantile α sCal ↔
      α < conformalRankPValue (Fin.snoc sCal yScore) (Fin.last n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [splitConformalQuantile_def]
  split_ifs with h1 h2
  · have hα1 : α = 1 := le_antisymm hα.2 h1
    subst hα1
    simp only [EReal.coe_ne_bot, le_bot_iff, false_iff, not_lt]
    exact conformalRankPValue_le_one _ _
  · simp only [le_top, true_iff]
    have h1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤
        conformalRankPValue (Fin.snoc sCal yScore) (Fin.last n) := by
      rw [conformalRankPValue_def]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast one_le_conformalRankCount _ _) hn_pos.le
    exact lt_of_lt_of_le h2 h1_le
  · have hα_lt : α < 1 := lt_of_not_ge h1
    have hα_lo : 1 / ((n : ℝ) + 1) ≤ α := le_of_not_gt h2
    have hn_pos_nat : 0 < n := by
      by_contra hn0
      have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst hn0'
      norm_num at hα_lo
      linarith
    have hceil_le : ⌈((n : ℝ) + 1) * (1 - α)⌉₊ ≤ n := Nat.ceil_le.mpr <| by
      have hmul : 1 ≤ α * ((n : ℝ) + 1) := (div_le_iff₀ hn_pos).mp hα_lo
      linarith
    have hlevel_pos : 0 < ProbabilityTheory.conformalLevel n α :=
      ProbabilityTheory.conformalLevel_pos hn_pos_nat hα_lt
    have hlevel_le : ProbabilityTheory.conformalLevel n α ≤ 1 :=
      ProbabilityTheory.conformalLevel_le_one hα_lt hceil_le
    rw [ProbabilityTheory.empiricalQuantile_eq_orderStatistic hn_pos_nat hlevel_pos hlevel_le sCal,
      EReal.coe_le_coe_iff, ← not_lt, TauCeti.orderStatistic_lt_iff]
    have hceil_eq : ⌈(n : ℝ) * ProbabilityTheory.conformalLevel n α⌉₊ =
        Nat.ceil ((1 - α) * ((n : ℝ) + 1)) := by
      rw [ProbabilityTheory.mul_conformalLevel hn_pos_nat α, mul_comm]
    dsimp only
    rw [hceil_eq]
    set k := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
    have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (mul_pos (sub_pos.mpr hα_lt) hn_pos)
    have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ sCal i < yScore).card +
        conformalRankCount (Fin.snoc sCal yScore) (Fin.last n) = n + 1 := by
      have hR := conformalRankCount_snoc_last sCal yScore
      have hcomp : (Finset.univ.filter fun i : Fin n ↦ sCal i < yScore).card +
          (Finset.univ.filter fun i : Fin n ↦ yScore ≤ sCal i).card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have : (Finset.univ.filter fun i : Fin n ↦ sCal i < yScore) ∪
              (Finset.univ.filter fun i : Fin n ↦ yScore ≤ sCal i) = Finset.univ := by
            ext i; simp [lt_or_ge]
          rw [this, Finset.card_fin]
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact not_lt_of_ge (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      omega
    rw [conformalRankPValue_def, lt_div_iff₀ hn_pos]
    set R := conformalRankCount (Fin.snoc sCal yScore) (Fin.last n)
    set L := (Finset.univ.filter fun i : Fin n ↦ sCal i < yScore).card
    have hceil_iff : L < k ↔ (L : ℝ) < (1 - α) * ((n : ℝ) + 1) := by
      constructor
      · intro hLk
        by_contra hge
        exact (Nat.ceil_le.mpr (le_of_not_gt hge)).not_gt hLk
      · intro hLt
        exact Nat.lt_ceil.mpr hLt
    have hfin : (¬ k - 1 < L) ↔ L < k := by omega
    rw [hfin, hceil_iff]
    have hRL : (L : ℝ) + (R : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hcard_lt
    constructor <;> intro h <;> linarith

/-- Identification of `splitConformalPredSet` with `ProbabilityTheory.splitConformalRegion`
for a fixed score `s` and identity predictor `id` across all `α : ℝ`. -/
theorem splitConformalPredSet_eq_splitConformalRegion {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ)
    {n : ℕ} (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) :
    splitConformalPredSet s cal x α =
      ProbabilityTheory.splitConformalRegion (fun y x' ↦ s x' y) id cal x α := by
  ext y
  rw [mem_splitConformalPredSet_iff, ProbabilityTheory.mem_splitConformalRegion_iff]
  have hpval : conformalRankPValue
      (Fin.snoc (fun i : Fin n ↦ s (cal i).1 (cal i).2) (s x y)) (Fin.last n) =
      ProbabilityTheory.splitConformalPValue (fun y x' ↦ s x' y) id cal x y := by
    rw [conformalRankPValue_def, conformalRankCount_snoc_last,
      ProbabilityTheory.splitConformalPValue_def]
    simp only [id_eq]
    push_cast
    ring
  by_cases h1 : 1 ≤ α
  · rw [splitConformalQuantile_def, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    simp only [EReal.coe_ne_bot, le_bot_iff, false_iff, not_lt]
    exact (ProbabilityTheory.splitConformalPValue_le_one _ _ _ _ _).trans h1
  · by_cases h2 : α < 1 / ((n : ℝ) + 1)
    · rw [splitConformalQuantile_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      simp only [le_top, true_iff]
      have hdiv : α < 1 / ((n + 1 : ℕ) : ℝ) := by push_cast; exact h2
      exact lt_of_lt_of_le hdiv (ProbabilityTheory.one_div_le_splitConformalPValue _ _ _ _ _)
    · have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by positivity) (le_of_not_gt h2), le_of_not_ge h1⟩
      rw [le_splitConformalQuantile_iff_lt_rankPValue _ _ hα, hpval]

/-- Full conformal nonconformity score `Δ(multiset(z), z_j)` evaluated on an `(n + 1)`-tuple
`z`. -/
def fullConformalScore {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) {n : ℕ}
    (z : Fin (n + 1) → 𝒵) (j : Fin (n + 1)) : ℝ :=
  Δ (Finset.univ.val.map z) (z j)

/-- Definitional expansion of `fullConformalScore`. -/
theorem fullConformalScore_def {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) {n : ℕ}
    (z : Fin (n + 1) → 𝒵) (j : Fin (n + 1)) :
    fullConformalScore Δ z j = Δ (Finset.univ.val.map z) (z j) := by rfl

/-- Permutation equivariance `fullConformalScore Δ (z ∘ σ) j = fullConformalScore Δ z (σ j)`
for any `σ : Equiv.Perm (Fin (n + 1))`. -/
theorem fullConformalScore_comp_perm {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) {n : ℕ}
    (z : Fin (n + 1) → 𝒵) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    fullConformalScore Δ (z ∘ σ) j = fullConformalScore Δ z (σ j) := by
  rw [fullConformalScore_def, fullConformalScore_def]
  have hbag : Finset.univ.val.map (z ∘ σ) = Finset.univ.val.map z := by
    rw [← Multiset.map_map]
    congr 1
    have hfin : (Finset.univ.map σ.toEmbedding : Finset (Fin (n + 1))) = Finset.univ := by
      ext i; simp
    exact congrArg Finset.val hfin
  rw [hbag]; rfl

/-- Full conformal prediction region `{zNew | α ≤ conformalRankPValue (fullConformalScore Δ ...)
last}`. -/
def fullConformalPredRegion {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ) (α : ℝ)
    (zCal : Fin n → 𝒵) : Set 𝒵 :=
  {zNew | α ≤ conformalRankPValue (fullConformalScore Δ (Fin.snoc zCal zNew)) (Fin.last n)}

/-- Strict full conformal prediction region `{zNew | α < conformalRankPValue
(fullConformalScore Δ ...) last}`. -/
def strictFullConformalPredRegion {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ) (α : ℝ)
    (zCal : Fin n → 𝒵) : Set 𝒵 :=
  {zNew | α < conformalRankPValue (fullConformalScore Δ (Fin.snoc zCal zNew)) (Fin.last n)}

/-- Definitional expansion of `fullConformalPredRegion`. -/
theorem fullConformalPredRegion_def {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ) (α : ℝ)
    (zCal : Fin n → 𝒵) :
    fullConformalPredRegion Δ n α zCal =
      {zNew | α ≤ conformalRankPValue (fullConformalScore Δ (Fin.snoc zCal zNew)) (Fin.last n)} :=
  by rfl

/-- Definitional expansion of `strictFullConformalPredRegion`. -/
theorem strictFullConformalPredRegion_def {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ) (α : ℝ)
    (zCal : Fin n → 𝒵) :
    strictFullConformalPredRegion Δ n α zCal =
      {zNew | α < conformalRankPValue (fullConformalScore Δ (Fin.snoc zCal zNew)) (Fin.last n)} :=
  by rfl

/-- Membership characterization for `fullConformalPredRegion`. -/
@[simp]
theorem mem_fullConformalPredRegion_iff {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ) (α : ℝ)
    (zCal : Fin n → 𝒵) (zNew : 𝒵) :
    zNew ∈ fullConformalPredRegion Δ n α zCal ↔
      α ≤ conformalRankPValue (fullConformalScore Δ (Fin.snoc zCal zNew)) (Fin.last n) := by
  rw [fullConformalPredRegion_def]; rfl

/-- Membership characterization for `strictFullConformalPredRegion`. -/
@[simp]
theorem mem_strictFullConformalPredRegion_iff {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ)
    (α : ℝ) (zCal : Fin n → 𝒵) (zNew : 𝒵) :
    zNew ∈ strictFullConformalPredRegion Δ n α zCal ↔
      α < conformalRankPValue (fullConformalScore Δ (Fin.snoc zCal zNew)) (Fin.last n) := by
  rw [strictFullConformalPredRegion_def]; rfl

/-- The strict full conformal prediction region is a subset of `fullConformalPredRegion`. -/
theorem strictFullConformalPredRegion_subset {𝒵 : Type*} (Δ : Multiset 𝒵 → 𝒵 → ℝ) (n : ℕ)
    (α : ℝ) (zCal : Fin n → 𝒵) :
    strictFullConformalPredRegion Δ n α zCal ⊆ fullConformalPredRegion Δ n α zCal := by
  intro _ h
  rw [mem_fullConformalPredRegion_iff]
  rw [mem_strictFullConformalPredRegion_iff] at h
  exact le_of_lt h

/-- Decision-theoretic miscoverage risk of split conformal prediction at level `α`. -/
def splitConformalMiscoverageRisk {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (Z : Fin (n + 1) → Ω → 𝒳 × 𝒴) (α : ℝ) : ℝ :=
  P.real {ω | (Z (Fin.last n) ω).2 ∉
    splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α}

/-- Definitional expansion of `splitConformalMiscoverageRisk`. -/
theorem splitConformalMiscoverageRisk_def {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (Z : Fin (n + 1) → Ω → 𝒳 × 𝒴) (α : ℝ) :
    splitConformalMiscoverageRisk P s Z α =
      P.real {ω | (Z (Fin.last n) ω).2 ∉
        splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} := by
  rfl

/-- Nonnegativity of `splitConformalMiscoverageRisk`. -/
theorem splitConformalMiscoverageRisk_nonneg {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (Z : Fin (n + 1) → Ω → 𝒳 × 𝒴) (α : ℝ) :
    0 ≤ splitConformalMiscoverageRisk P s Z α := measureReal_nonneg

private lemma card_rankPValue_gt_ge {n : ℕ} (v : Fin (n + 1) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (1 - α) * ((n : ℝ) + 1) ≤
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ α < conformalRankPValue v j).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set B := Finset.univ.filter fun j : Fin (n + 1) ↦ conformalRankPValue v j ≤ α
  have hB_le : (B.card : ℝ) ≤ α * ((n : ℝ) + 1) := by
    by_cases hne : B.Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := B.exists_min_image v hne
      have hsub : B ⊆ Finset.univ.filter fun l : Fin (n + 1) ↦ v j₀ ≤ v l := fun l hl ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hmin l hl⟩
      have hcard : (B.card : ℝ) ≤ (conformalRankCount v j₀ : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hleα : conformalRankPValue v j₀ ≤ α := (Finset.mem_filter.mp hj₀).2
      rw [conformalRankPValue_def, div_le_iff₀ hn_pos] at hleα
      exact hcard.trans hleα
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hα hn_pos.le
  have hpart : B.card + (Finset.univ.filter fun j : Fin (n + 1) ↦
      α < conformalRankPValue v j).card = n + 1 := by
    rw [← Finset.card_union_of_disjoint]
    · have : B ∪ (Finset.univ.filter fun j : Fin (n + 1) ↦ α < conformalRankPValue v j) =
          Finset.univ := by ext j; simp [B, le_or_gt]
      rw [this, Finset.card_fin]
    · rw [Finset.disjoint_left]
      intro j h1 h2
      exact not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpart_r : (B.card : ℝ) + ((Finset.univ.filter fun j : Fin (n + 1) ↦
      α < conformalRankPValue v j).card : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hpart
  linarith

private lemma card_rankPValue_gt_eq_of_injective {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : Function.Injective v) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ α < conformalRankPValue v j).card =
      n + 1 - Nat.floor (α * ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort v
  have hstrict : StrictMono (v ∘ σ) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective)
  have hrank_sort : ∀ i : Fin (n + 1), conformalRankCount v (σ i) = n + 1 - i.1 := fun i ↦ by
    rw [← conformalRankCount_comp_perm v σ i, conformalRankCount_def]
    have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ (v ∘ σ) i ≤ (v ∘ σ) j) =
        Finset.univ.filter fun j : Fin (n + 1) ↦ i.1 ≤ j.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hstrict.le_iff_le.trans Fin.le_def
    rw [hfilt]
    have hbij : (Finset.univ.filter fun j : Fin (n + 1) ↦ i.1 ≤ j.1).card =
        (Finset.Ico i.1 (n + 1)).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hr).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  set f := Nat.floor (α * ((n : ℝ) + 1))
  have hf_le : f ≤ n + 1 := Nat.floor_le_of_le (by
    have hle1 : α ≤ 1 := hα.2
    push_cast
    nlinarith)
  have hbij : (Finset.univ.filter fun j : Fin (n + 1) ↦ α < conformalRankPValue v j).card =
      (Finset.Ico 0 (n + 1 - f)).card := by
    refine Finset.card_bij (fun j _ ↦ (σ.symm j).1) ?_
      (fun j₁ _ j₂ _ h ↦ σ.symm.injective (Fin.ext h)) ?_
    · intro j hj
      have hgt : α < conformalRankPValue v j := (Finset.mem_filter.mp hj).2
      rw [conformalRankPValue_def, lt_div_iff₀ hn_pos] at hgt
      have hrc : conformalRankCount v j = n + 1 - (σ.symm j).1 := by
        simpa [σ.apply_symm_apply] using hrank_sort (σ.symm j)
      rw [hrc] at hgt
      have hf_lt : f < n + 1 - (σ.symm j).1 := Nat.floor_lt' (by omega) |>.mpr hgt
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    · intro r hr
      have hr_lt : r < n + 1 - f := (Finset.mem_Ico.mp hr).2
      refine ⟨σ ⟨r, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, conformalRankPValue_def,
        lt_div_iff₀ hn_pos, hrank_sort]
      have hfr : f + 1 ≤ n + 1 - r := by omega
      have hfr_r : (f : ℝ) + 1 ≤ ((n + 1 - r : ℕ) : ℝ) := by
        exact_mod_cast hfr
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) hfr_r
  rw [hbij, Nat.card_Ico, Nat.sub_zero]

private lemma exchangeable_score_rankPValue_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {S : Fin (n + 1) → Ω → ℝ}
    (hS_exch : ExchangeableFamily P S) (hS_meas : ∀ j, Measurable (S j))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (1 - α ≤ P.real {ω | α < conformalRankPValue (fun j ↦ S j ω) (Fin.last n)}) ∧
    ((∀ᵐ ω ∂P, Function.Injective fun j : Fin (n + 1) ↦ S j ω) →
      P.real {ω | α < conformalRankPValue (fun j ↦ S j ω) (Fin.last n)} =
        ((n + 1 - Nat.floor (α * ((n : ℝ) + 1)) : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hS_aem : ∀ j, AEMeasurable (S j) P := fun j ↦ (hS_meas j).aemeasurable
  have hperm := (PaperLib.ProbabilityTheory.exchangeableFamily_fin_iff_perm hS_aem).mp hS_exch
  have hS_pi : Measurable fun ω (j : Fin (n + 1)) ↦ S j ω := Measurable.of_eval hS_meas
  let E : Fin (n + 1) → Set Ω := fun j ↦ {ω | α < conformalRankPValue (fun l ↦ S l ω) j}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_lt measurable_const ((measurable_conformalRankPValue j).comp hS_pi)
  -- Step 1: Equate rank p-value exceedance probabilities across coordinates via exchangeability.
  have hE_eq : ∀ j : Fin (n + 1), P.real (E j) = P.real (E (Fin.last n)) := fun j ↦ by
    let A : Set (Fin (n + 1) → ℝ) := {v | α < conformalRankPValue v (Fin.last n)}
    have hAm : MeasurableSet A :=
      measurableSet_lt measurable_const (measurable_conformalRankPValue _)
    have hpre_last : E (Fin.last n) = (fun ω l ↦ S l ω) ⁻¹' A := rfl
    have hpre_j : E j = (fun ω l ↦ S (Equiv.swap j (Fin.last n) l) ω) ⁻¹' A := Set.ext fun ω ↦ by
      simp only [E, A, Set.mem_preimage]
      change α < conformalRankPValue (fun l ↦ S l ω) j ↔
        α < conformalRankPValue (fun l ↦ S (Equiv.swap j (Fin.last n) l) ω) (Fin.last n)
      have := conformalRankPValue_comp_perm (fun l ↦ S l ω) (Equiv.swap j (Fin.last n)) (Fin.last n)
      simpa [Function.comp_def] using Iff.of_eq (congrArg (α < ·) this.symm)
    have hms : Measurable fun ω l ↦ S (Equiv.swap j (Fin.last n) l) ω :=
      Measurable.of_eval fun l ↦ hS_meas _
    rw [hpre_j, hpre_last, Measure.real, Measure.real]
    congr 1
    rw [← Measure.map_apply hms hAm, ← Measure.map_apply hS_pi hAm,
      hperm (Equiv.swap j (Fin.last n))]
  -- Step 2: Express `(n + 1) * P(E_{n+1})` as the expected exceedance count.
  have hsum_prob : ((n : ℝ) + 1) * P.real (E (Fin.last n)) =
      ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦
        α < conformalRankPValue (fun l ↦ S l ω) j).card : ℝ) ∂P := by
    calc ((n : ℝ) + 1) * P.real (E (Fin.last n))
        = ∑ j : Fin (n + 1), P.real (E j) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hE_eq j, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]; push_cast; ring
      _ = ∫ ω, ∑ j : Fin (n + 1), (E j).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas j)]
          exact Finset.sum_congr rfl fun j _ ↦ (integral_indicator_one (hE_meas j)).symm
      _ = ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦
            α < conformalRankPValue (fun l ↦ S l ω) j).card : ℝ) ∂P := by
          refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
          dsimp only
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [E, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs <;> simp
  have hint_card : Integrable (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
      α < conformalRankPValue (fun l ↦ S l ω) j).card : ℝ)) P := by
    have hEq : (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
        α < conformalRankPValue (fun l ↦ S l ω) j).card : ℝ)) =
        fun ω ↦ ∑ j : Fin (n + 1), (E j).indicator (fun _ ↦ (1 : ℝ)) ω :=
      funext fun ω ↦ by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [E, Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
    rw [hEq]
    exact integrable_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas j)
  -- Step 3: Derive the unconditional lower bound and tie-free exact equality.
  refine ⟨?_, ?_⟩
  · have hlo : (1 - α) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * P.real (E (Fin.last n)) := by
      rw [hsum_prob]
      calc (1 - α) * ((n : ℝ) + 1)
          = ∫ _ : Ω, (1 - α) * ((n : ℝ) + 1) ∂P := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦
              α < conformalRankPValue (fun l ↦ S l ω) j).card : ℝ) ∂P :=
            integral_mono (integrable_const _) hint_card fun ω ↦ card_rankPValue_gt_ge _ hα.1
    nlinarith
  · intro hinj
    have hae : (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
        α < conformalRankPValue (fun l ↦ S l ω) j).card : ℝ)) =ᵐ[P]
        fun _ ↦ ((n + 1 - Nat.floor (α * ((n : ℝ) + 1)) : ℕ) : ℝ) := by
      filter_upwards [hinj] with ω hω
      exact_mod_cast card_rankPValue_gt_eq_of_injective hω hα
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsum_prob
    rw [eq_div_iff hn_pos.ne']; linarith

private lemma exchangeableFamily_comp_permEquiv {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {n : ℕ}
    {Z : Fin (n + 1) → Ω → α} (hZ : ExchangeableFamily P Z)
    (hZ_meas : ∀ j, Measurable (Z j)) (F : (Fin (n + 1) → α) → Fin (n + 1) → β)
    (hF : Measurable F)
    (hF_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) z j, F (fun l ↦ z (σ l)) j = F z (σ j)) :
    ExchangeableFamily P fun j ω ↦ F (fun l ↦ Z l ω) j := by
  have hS_meas : ∀ j, Measurable fun ω ↦ F (fun l ↦ Z l ω) j := fun j ↦
    (measurable_pi_apply j).comp (hF.comp (Measurable.of_eval hZ_meas))
  rw [PaperLib.ProbabilityTheory.exchangeableFamily_fin_iff_perm
    (fun j ↦ (hS_meas j).aemeasurable)]
  intro σ
  have hZ_perm := (PaperLib.ProbabilityTheory.exchangeableFamily_fin_iff_perm
    (fun j ↦ (hZ_meas j).aemeasurable)).mp hZ σ
  have h1 : (fun ω j ↦ F (fun l ↦ Z l ω) (σ j)) = F ∘ (fun ω j ↦ Z (σ j) ω) :=
    funext fun ω ↦ funext fun j ↦ (hF_perm σ (fun l ↦ Z l ω) j).symm
  have h2 : (fun ω j ↦ F (fun l ↦ Z l ω) j) = F ∘ (fun ω j ↦ Z j ω) := rfl
  rw [h1, h2, ← Measure.map_map hF (Measurable.of_eval fun j ↦ hZ_meas _),
    ← Measure.map_map hF (Measurable.of_eval hZ_meas), hZ_perm]

private lemma exchangeableFamily_splitScore {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} {n : ℕ}
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ExchangeableFamily P Z)
    (hZ_meas : ∀ j, Measurable (Z j)) {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) :
    ExchangeableFamily P fun j ω ↦ s (Z j ω).1 (Z j ω).2 :=
  exchangeableFamily_comp_permEquiv hZ hZ_meas (fun z j ↦ s (z j).1 (z j).2)
    (Measurable.of_eval fun j ↦ hs.comp (measurable_pi_apply j)) (fun _ _ _ ↦ rfl)

private lemma measurable_fullConformalScore_coord {𝒵 : Type*} [MeasurableSpace 𝒵] {n : ℕ}
    (Δ : Multiset 𝒵 → 𝒵 → ℝ)
    (hΔ : Measurable fun z : Fin (n + 1) → 𝒵 ↦ fullConformalScore Δ z (Fin.last n))
    (j : Fin (n + 1)) :
    Measurable fun z : Fin (n + 1) → 𝒵 ↦ fullConformalScore Δ z j := by
  have hEq : (fun z ↦ fullConformalScore Δ z j) =
      (fun z ↦ fullConformalScore Δ z (Fin.last n)) ∘
        (fun z l ↦ z (Equiv.swap j (Fin.last n) l)) := funext fun z ↦ by
    simpa [Function.comp_def] using
      (fullConformalScore_comp_perm Δ z (Equiv.swap j (Fin.last n)) (Fin.last n)).symm
  rw [hEq]
  exact hΔ.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private lemma exchangeableFamily_fullScore {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} {n : ℕ} {Z : Fin (n + 1) → Ω → 𝒵} (hZ : ExchangeableFamily P Z)
    (hZ_meas : ∀ j, Measurable (Z j)) (Δ : Multiset 𝒵 → 𝒵 → ℝ)
    (hΔ : Measurable fun z : Fin (n + 1) → 𝒵 ↦ fullConformalScore Δ z (Fin.last n)) :
    ExchangeableFamily P fun j ω ↦ fullConformalScore Δ (fun l ↦ Z l ω) j :=
  exchangeableFamily_comp_permEquiv hZ hZ_meas (fun z j ↦ fullConformalScore Δ z j)
    (Measurable.of_eval (measurable_fullConformalScore_coord Δ hΔ))
    (fun σ z j ↦ fullConformalScore_comp_perm Δ z σ j)

private lemma setOf_mem_splitConformalPredSet_eq {Ω 𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ)
    {n : ℕ} (Z : Fin (n + 1) → Ω → 𝒳 × 𝒴) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} =
      {ω | α < conformalRankPValue (fun j ↦ s (Z j ω).1 (Z j ω).2) (Fin.last n)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, mem_splitConformalPredSet_iff,
    le_splitConformalQuantile_iff_lt_rankPValue _ _ hα]
  have hsnoc : Fin.snoc (fun i : Fin n ↦ s (Z i.castSucc ω).1 (Z i.castSucc ω).2)
      (s (Z (Fin.last n) ω).1 (Z (Fin.last n) ω).2) =
      fun j ↦ s (Z j ω).1 (Z j ω).2 :=
    funext (Fin.lastCases (by simp) (fun i ↦ by simp))
  rw [hsnoc]

/-- Finite-sample split conformal miscoverage risk is at most `α` under exchangeability. -/
theorem splitConformal_miscoverageRisk_le {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ExchangeableFamily P Z)
    (hZ_meas : ∀ j, Measurable (Z j)) {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    splitConformalMiscoverageRisk P s Z α ≤ α := by
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ s (Z j ω).1 (Z j ω).2
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ hs.comp (hZ_meas j)
  have hS_exch : ExchangeableFamily P S := exchangeableFamily_splitScore hZ hZ_meas hs
  have hset := setOf_mem_splitConformalPredSet_eq s Z hα
  have hAm : MeasurableSet {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} := by
    rw [hset]
    exact measurableSet_lt measurable_const
      ((measurable_conformalRankPValue _).comp (Measurable.of_eval hS_meas))
  have hcov := (exchangeable_score_rankPValue_bounds hS_exch hS_meas hα).1
  rw [← hset] at hcov
  rw [splitConformalMiscoverageRisk_def,
    show {ω | (Z (Fin.last n) ω).2 ∉
      splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} =
      {ω | (Z (Fin.last n) ω).2 ∈
        splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α}ᶜ
      from rfl,
    probReal_compl_eq_one_sub hAm]
  linarith

/-- Exact finite-sample coverage equality on the grid `α = k / (n + 1)` (`1 ≤ k ≤ n`) for tie-free
exchangeable split conformal prediction. -/
theorem splitConformal_tieFree_grid_coverage_eq {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ExchangeableFamily P Z)
    (hZ_meas : ∀ j, Measurable (Z j)) {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective fun j : Fin (n + 1) ↦ s (Z j ω).1 (Z j ω).2) :
    let α : ℝ := (k : ℝ) / ((n : ℝ) + 1)
    P.real {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} =
      1 - α := by
  intro α
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one hn_pos]
    exact_mod_cast (by omega : k ≤ n + 1)⟩
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ s (Z j ω).1 (Z j ω).2
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ hs.comp (hZ_meas j)
  have hS_exch : ExchangeableFamily P S := exchangeableFamily_splitScore hZ hZ_meas hs
  have hset := setOf_mem_splitConformalPredSet_eq s Z hα
  rw [hset, (exchangeable_score_rankPValue_bounds hS_exch hS_meas hα).2 hZ_inj]
  have hfl : Nat.floor (α * ((n : ℝ) + 1)) = k := by
    dsimp only [α]; rw [div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]
  rw [hfl, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  dsimp only [α]; field_simp [hn_pos.ne']

/-- **Exchangeable Rank & Split/Full Conformal Coverage Theorem**
(Vovk–Gammerman–Shafer 2005; Lei–G'Sell–Rinaldo–Tibshirani–Wasserman 2018):
Under exchangeable observations `Z : Fin (n + 1) → Ω → 𝒳 × 𝒴`, for any `α ∈ [0, 1]`, split
conformal prediction achieves coverage `≥ 1 - α`, miscoverage risk `≤ α`, and tie-free upper
bound `≤ 1 - α + 1 / (n + 1)`; and for any symmetric full conformal nonconformity measure `Δ`,
`fullConformalPredRegion` and `strictFullConformalPredRegion` satisfy the unconditional lower
bound `≥ 1 - α` and tie-free strict upper bound `≤ 1 - α + 1 / (n + 1)`. -/
theorem exchangeableRank_conformalCoverage_bounds {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ExchangeableFamily P Z)
    (hZ_meas : ∀ j, Measurable (Z j))
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    (Δ : Multiset (𝒳 × 𝒴) → 𝒳 × 𝒴 → ℝ)
    (hΔ : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ fullConformalScore Δ z (Fin.last n))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (1 - α ≤ P.real {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α}) ∧
    ((∀ᵐ ω ∂P, Function.Injective fun j : Fin (n + 1) ↦ s (Z j ω).1 (Z j ω).2) →
      P.real {ω | (Z (Fin.last n) ω).2 ∈
        splitConformalPredSet s (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} ≤
        1 - α + 1 / ((n : ℝ) + 1)) ∧
    splitConformalMiscoverageRisk P s Z α ≤ α ∧
    (1 - α ≤ P.real {ω | Z (Fin.last n) ω ∈
      fullConformalPredRegion Δ n α (fun i : Fin n ↦ Z i.castSucc ω)}) ∧
    (1 - α ≤ P.real {ω | Z (Fin.last n) ω ∈
      strictFullConformalPredRegion Δ n α (fun i : Fin n ↦ Z i.castSucc ω)}) ∧
    ((∀ᵐ ω ∂P, Function.Injective fun j : Fin (n + 1) ↦
        fullConformalScore Δ (fun l ↦ Z l ω) j) →
      P.real {ω | Z (Fin.last n) ω ∈
        strictFullConformalPredRegion Δ n α (fun i : Fin n ↦ Z i.castSucc ω)} ≤
        1 - α + 1 / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfloor_ub : ((n + 1 - Nat.floor (α * ((n : ℝ) + 1)) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤
      1 - α + 1 / ((n : ℝ) + 1) := by
    have hf_le : Nat.floor (α * ((n : ℝ) + 1)) ≤ n + 1 :=
      Nat.floor_le_of_le (by
        have hle1 : α ≤ 1 := hα.2
        push_cast
        nlinarith)
    have hf_gt : α * ((n : ℝ) + 1) - 1 < (Nat.floor (α * ((n : ℝ) + 1)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (α * ((n : ℝ) + 1))]
    rw [Nat.cast_sub hf_le, Nat.cast_add, Nat.cast_one, div_le_iff₀ hn_pos]
    have hmul : (1 - α + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
        ((n : ℝ) + 1) - α * ((n : ℝ) + 1) + 1 := by field_simp [hn_pos.ne']
    linarith
  -- Step 1: Split conformal coverage bounds and miscoverage risk control.
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ s (Z j ω).1 (Z j ω).2
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ hs.comp (hZ_meas j)
  have hS_exch : ExchangeableFamily P S := exchangeableFamily_splitScore hZ hZ_meas hs
  have hsplit_eq := setOf_mem_splitConformalPredSet_eq s Z hα
  have hS_b := exchangeable_score_rankPValue_bounds hS_exch hS_meas hα
  -- Step 2: Full and strict-full conformal coverage bounds.
  let D : Fin (n + 1) → Ω → ℝ := fun j ω ↦ fullConformalScore Δ (fun l ↦ Z l ω) j
  have hD_meas : ∀ j, Measurable (D j) := fun j ↦
    (measurable_fullConformalScore_coord Δ hΔ j).comp (Measurable.of_eval hZ_meas)
  have hD_exch : ExchangeableFamily P D := exchangeableFamily_fullScore hZ hZ_meas Δ hΔ
  have hstrict_eq : {ω | Z (Fin.last n) ω ∈
      strictFullConformalPredRegion Δ n α (fun i : Fin n ↦ Z i.castSucc ω)} =
      {ω | α < conformalRankPValue (fun j ↦ D j ω) (Fin.last n)} := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq, mem_strictFullConformalPredRegion_iff, D]
    have hsnoc : Fin.snoc (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω) =
        fun l ↦ Z l ω := funext (Fin.lastCases (by simp) (fun i ↦ by simp))
    rw [hsnoc]
  have hD_b := exchangeable_score_rankPValue_bounds hD_exch hD_meas hα
  have hsub_full : {ω | Z (Fin.last n) ω ∈
      strictFullConformalPredRegion Δ n α (fun i : Fin n ↦ Z i.castSucc ω)} ⊆
      {ω | Z (Fin.last n) ω ∈
        fullConformalPredRegion Δ n α (fun i : Fin n ↦ Z i.castSucc ω)} :=
    fun _ hω ↦ strictFullConformalPredRegion_subset Δ n α _ hω
  refine ⟨by rw [hsplit_eq]; exact hS_b.1,
    fun hZ_inj ↦ by rw [hsplit_eq, hS_b.2 hZ_inj]; exact hfloor_ub,
    splitConformal_miscoverageRisk_le hZ hZ_meas hs hα,
    (by rw [hstrict_eq]; exact hD_b.1 : 1 - α ≤ _).trans (measureReal_mono hsub_full),
    by rw [hstrict_eq]; exact hD_b.1,
    fun hΔ_inj ↦ by rw [hstrict_eq, hD_b.2 hΔ_inj]; exact hfloor_ub⟩

-- Non-vacuity witness on the uniform permutation law on `Equiv.Perm (Fin 3)`, exhibiting tie-free
-- exchangeable split and full conformal scores, exact split grid coverage `2 / 3`, miscoverage
-- risk `≤ 1 / 3`, and full/strict-full conformal coverage bounds at `α = 1 / 3`.
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (s : ℝ → ℝ → ℝ) (Δ : Multiset (ℝ × ℝ) → ℝ × ℝ → ℝ)
      (Z : Fin 3 → Ω → ℝ × ℝ),
      Measurable (Function.uncurry s) ∧
      (Measurable fun z : Fin 3 → ℝ × ℝ ↦ fullConformalScore Δ z (Fin.last 2)) ∧
      (∀ j, Measurable (Z j)) ∧
      ExchangeableFamily P Z ∧
      (∀ᵐ ω ∂P, Function.Injective fun j : Fin 3 ↦ s (Z j ω).1 (Z j ω).2) ∧
      (∀ᵐ ω ∂P, Function.Injective fun j : Fin 3 ↦
        fullConformalScore Δ (fun l ↦ Z l ω) j) ∧
      P.real {ω | (Z (Fin.last 2) ω).2 ∈
        splitConformalPredSet s (fun i : Fin 2 ↦ Z i.castSucc ω) (Z (Fin.last 2) ω).1 (1 / 3)} =
        2 / 3 ∧
      splitConformalMiscoverageRisk P s Z (1 / 3 : ℝ) ≤ 1 / 3 ∧
      (2 / 3 : ℝ) ≤ P.real {ω | Z (Fin.last 2) ω ∈
        fullConformalPredRegion Δ 2 (1 / 3) (fun i : Fin 2 ↦ Z i.castSucc ω)} ∧
      P.real {ω | Z (Fin.last 2) ω ∈
        strictFullConformalPredRegion Δ 2 (1 / 3) (fun i : Fin 2 ↦ Z i.castSucc ω)} = 2 / 3 := by
  let Ω := Equiv.Perm (Fin 3)
  let mΩ : MeasurableSpace Ω := ⊤
  let P : Measure Ω := ((Fintype.card Ω : ℝ≥0∞))⁻¹ • Measure.count
  have hP : IsProbabilityMeasure P := by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  let s : ℝ → ℝ → ℝ := fun _ y ↦ y
  let Δ : Multiset (ℝ × ℝ) → ℝ × ℝ → ℝ := fun _ z ↦ z.2
  let Z : Fin 3 → Ω → ℝ × ℝ := fun j σ ↦ (0, ((σ j : Fin 3).1 : ℝ))
  have hs : Measurable (Function.uncurry s) := measurable_snd
  have hΔ : Measurable fun z : Fin 3 → ℝ × ℝ ↦ fullConformalScore Δ z (Fin.last 2) :=
    measurable_snd.comp (measurable_pi_apply (Fin.last 2))
  have hZ_meas : ∀ j, Measurable (Z j) := fun _ ↦ Measurable.of_discrete
  have hZ_exch : ExchangeableFamily P Z := by
    rw [PaperLib.ProbabilityTheory.exchangeableFamily_fin_iff_perm
      (fun j ↦ (hZ_meas j).aemeasurable)]
    intro τ
    ext A hA
    rw [Measure.map_apply (Measurable.of_eval fun j ↦ hZ_meas _) hA,
      Measure.map_apply (Measurable.of_eval hZ_meas) hA]
    simp only [P, smul_apply, smul_eq_mul]
    congr 1
    let e : Ω ≃ Ω := Equiv.mulRight τ
    have hpre : (fun σ j ↦ Z (τ j) σ) ⁻¹' A = e ⁻¹' ((fun σ j ↦ Z j σ) ⁻¹' A) := rfl
    rw [hpre, Measure.count_apply MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete,
      ← e.image_symm_eq_preimage, e.symm.injective.encard_image]
  have hZ_inj : ∀ᵐ σ ∂P, Function.Injective fun j : Fin 3 ↦ s (Z j σ).1 (Z j σ).2 :=
    ae_of_all P fun σ j₁ j₂ h ↦ by
      dsimp only [s, Z] at h
      exact σ.injective (Fin.ext (by exact_mod_cast h))
  have hΔ_inj : ∀ᵐ σ ∂P,
      Function.Injective fun j : Fin 3 ↦ fullConformalScore Δ (fun l ↦ Z l σ) j :=
    ae_of_all P fun σ j₁ j₂ h ↦ by
      dsimp only [fullConformalScore, Δ, Z] at h
      exact σ.injective (Fin.ext (by exact_mod_cast h))
  have hgrid := splitConformal_tieFree_grid_coverage_eq (P := P) (n := 2) (k := 1)
    (by omega) (by omega) hZ_exch hZ_meas hs hZ_inj
  have hbounds := exchangeableRank_conformalCoverage_bounds hZ_exch hZ_meas hs Δ hΔ
    (α := 1 / 3) (by norm_num)
  have hstrict : P.real {ω | Z (Fin.last 2) ω ∈
      strictFullConformalPredRegion Δ 2 (1 / 3) (fun i : Fin 2 ↦ Z i.castSucc ω)} = 2 / 3 := by
    have hset : {ω | Z (Fin.last 2) ω ∈
        strictFullConformalPredRegion Δ 2 (1 / 3) (fun i : Fin 2 ↦ Z i.castSucc ω)} =
        {ω | (Z (Fin.last 2) ω).2 ∈
          splitConformalPredSet s (fun i : Fin 2 ↦ Z i.castSucc ω) (Z (Fin.last 2) ω).1 (1 / 3)} :=
      Set.ext fun σ ↦ by
        simp only [Set.mem_ofPred_eq, mem_strictFullConformalPredRegion_iff,
          mem_splitConformalPredSet_iff,
          le_splitConformalQuantile_iff_lt_rankPValue _ _
            (show (1 / 3 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
        have hsnoc1 : fullConformalScore Δ
            (Fin.snoc (fun i : Fin 2 ↦ Z i.castSucc σ) (Z (Fin.last 2) σ)) =
            Fin.snoc (fun i : Fin 2 ↦ s (Z i.castSucc σ).1 (Z i.castSucc σ).2)
              (s (Z (Fin.last 2) σ).1 (Z (Fin.last 2) σ).2) := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [fullConformalScore_def]; dsimp only [Δ, s]; rw [Fin.snoc_last, Fin.snoc_last]
          · rw [fullConformalScore_def]; dsimp only [Δ, s]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [hsnoc1]
    rw [hset]
    norm_num at hgrid
    exact hgrid
  refine ⟨Ω, mΩ, P, hP, s, Δ, Z, hs, hΔ, hZ_meas, hZ_exch, hZ_inj, hΔ_inj, ?_,
    splitConformal_miscoverageRisk_le hZ_exch hZ_meas hs (by norm_num), ?_, hstrict⟩
  · norm_num at hgrid ⊢
    exact hgrid
  · linarith [hbounds.2.2.2.1]

end PaperLib.Statistics.DecisionTheory
