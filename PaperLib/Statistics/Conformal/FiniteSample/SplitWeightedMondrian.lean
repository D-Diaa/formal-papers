/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Conformal.Split
public import PaperLib.Statistics.Conformal.Basic
public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import PaperLib.Statistics.Nonparametric.MondrianConformal

import PaperLib.Data.Fintype.OrderStatistic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Sample Split, Full, Weighted, and Mondrian Conformal Prediction

Unified finite-sample distribution-free predictive inference under standard Lean axioms, extending
`PaperLib.Statistics.Conformal.Basic`, `PaperLib.Statistics.Conformal.Split`,
`PaperLib.Statistics.Nonparametric.ConformalPrediction`, and
`PaperLib.Statistics.Nonparametric.MondrianConformal`:

1. **Exact Inflated-Quantile Rank Lemma and Quantile Bridge**: deterministic lower and tie-free
   rank-count bounds for `⌈(1 - α)(n + 1)⌉` leave-one-out comparisons and exact identification
   between uniform weighted conformal quantiles and order-statistic `conformalQuantile`.
2. **Tie-Free Sandwiches, Randomized Tie-Breaking, and Full Conformal**: two-sided finite-sample
   coverage sandwiches in `[1 - α, 1 - α + 1 / (n + 1)]` for both split and full conformal
   prediction, plus lexicographic tie-breaking prediction sets `lexTieBreakSplitConformalSet`
   attaining the `[1 - α, 1 - α + 1 / (n + 1)]` sandwich under arbitrary score ties (including
   product-space uniform `[0, 1]` tie-breakers).
3. **Non-Exchangeable Weighted Conformal Gaps**: specialization of the
   Barber--Candès--Ramdas--Tibshirani total-variation gap to unnormalized calibration weights in
   `[0, 1]` for both score thresholds and feature-label prediction sets.
4. **Mondrian Group-Conditional Aggregation and Upper Bounds**: finite-group marginal
   aggregation via the law of total probability and tie-free group-conditional coverage upper
   bounds at both fixed group sizes and integrated over random group counts.

## Main definitions

- `PaperLib.Statistics.Conformal.FiniteSample.lexTieBreakSplitConformalSet`

## Main results

All results below lie in `namespace PaperLib.Statistics.Conformal.FiniteSample`:

- `inflatedQuantileRank_lower`, `inflatedQuantileRank_tieFree_eq`,
  `weightedConformalQuantile_uniform_eq_conformalQuantile`
- `lexTieBreakSplitConformalSet_def`, `mem_lexTieBreakSplitConformalSet_iff`,
  `lexTieBreakSplitConformalSet_subset_splitConformalSet`
- `splitConformal_tieFree_coverage_sandwich`, `randomizedTieBreak_conformal_coverage_lower`,
  `randomizedTieBreak_conformal_coverage_sandwich`,
  `randomizedTieBreak_prod_unitCube_coverage_sandwich`, `fullConformal_tieFree_coverage_sandwich`
- `weightedConformal_nonexchangeable_gap_of_weights`,
  `weightedConformal_predictionSet_nonexchangeable_gap`
- `mondrianConformal_marginal_coverage_of_fintype`,
  `mondrianConformal_groupConditional_card_tieFree_upper`,
  `mondrianConformal_groupConditional_tieFree_upper`

## References

- V. Vovk, A. Gammerman, and G. Shafer, *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, 2022, doi:10.1007/978-3-031-06649-8.
- J. Lei, M. G'Sell, A. Rinaldo, R. J. Tibshirani, and L. Wasserman, *Distribution-Free Predictive
  Inference for Regression*, J. Amer. Statist. Assoc. 113 (2018), no. 523, 1094--1111,
  doi:10.1080/01621459.2017.1307116.
- R. J. Tibshirani, R. F. Barber, E. J. Candès, and A. Ramdas, *Conformal Prediction Under
  Covariate Shift*, Advances in Neural Information Processing Systems, 2019,
  doi:10.48550/arxiv.1904.06019.
- R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani, *Conformal prediction beyond
  exchangeability*, Ann. Statist. 51 (2023), no. 2, 816--845, doi:10.1214/23-aos2276.
- V. Vovk, *Conditional validity of inductive conformal predictors*, Mach. Learn. 92 (2013),
  349--376, doi:10.1007/s10994-013-5355-6.
- A. N. Angelopoulos and S. Bates, *Conformal Prediction: A Gentle Introduction*, Found. Trends
  Mach. Learn. 16 (2023), no. 4, 494--591, doi:10.1561/2200000101.

## Tags

conformal prediction, split conformal, full conformal, weighted conformal, Mondrian conformal,
exchangeability, finite-sample validity
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory PaperLib.Statistics.Conformal Set
open Statistics
open scoped ENNReal Finset

namespace PaperLib.Statistics.Conformal.FiniteSample

/-! ### Section 1: Exact Inflated-Quantile Rank Lemma and Quantile Bridge -/

section InflatedQuantileRank

private lemma inflatedRank_bounds {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    1 ≤ Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ∧ Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ≤ n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact ⟨Nat.one_le_ceil_iff.mpr (mul_pos (sub_pos.mpr hα.2) hn1),
    Nat.ceil_le.mpr (by linarith [(div_le_iff₀ hn1).mp hα.1])⟩

private lemma card_filter_succAbove_lt_eq {n : ℕ} (s : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin n ↦ s (j.succAbove i) < s j).card =
      (Finset.univ.filter fun m : Fin (n + 1) ↦ s m < s j).card :=
  Finset.card_bij (fun i _ ↦ j.succAbove i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h : m = j ↦ lt_irrefl _ (h ▸ hm))
      exact ⟨i, by simpa [hi] using hm, hi⟩

private lemma le_conformalQuantile_succAbove_iff {n : ℕ} (s : Fin (n + 1) → ℝ) {α : ℝ}
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) (j : Fin (n + 1)) :
    (s j : EReal) ≤ ProbabilityTheory.conformalQuantile α (s ∘ j.succAbove) ↔
      s j ≤ TauCeti.orderStatistic
        ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, by have := inflatedRank_bounds hα; omega⟩ s := by
  have hk := inflatedRank_bounds hα; let k : ℕ := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
  rw [ProbabilityTheory.conformalQuantile_eq_coe_of_mem_Ico (s ∘ j.succAbove) hα.1 hα.2,
    EReal.coe_le_coe_iff]
  change s j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (s ∘ j.succAbove) ↔
    s j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ s
  rw [← not_lt (a := TauCeti.orderStatistic ⟨k - 1, by omega⟩ (s ∘ j.succAbove)),
    ← not_lt (a := TauCeti.orderStatistic ⟨k - 1, by omega⟩ s),
    TauCeti.orderStatistic_lt_iff, TauCeti.orderStatistic_lt_iff]
  change ¬ k - 1 < (Finset.univ.filter fun i : Fin n ↦ s (j.succAbove i) < s j).card ↔
    ¬ k - 1 < (Finset.univ.filter fun m : Fin (n + 1) ↦ s m < s j).card
  rw [card_filter_succAbove_lt_eq]

/-- **Exact inflated-quantile rank lower bound.** For any `s : Fin (n + 1) → ℝ` and
`α ∈ [1 / (n + 1), 1)`, at least `⌈(1 - α)(n + 1)⌉` coordinates `j` satisfy `s j ≤ q_α(s_{-j})`. -/
theorem inflatedQuantileRank_lower {n : ℕ} (s : Fin (n + 1) → ℝ) {α : ℝ}
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ≤
      (Finset.univ.filter fun j : Fin (n + 1) ↦
        (s j : EReal) ≤ ProbabilityTheory.conformalQuantile α (s ∘ j.succAbove)).card := by
  have hk := inflatedRank_bounds hα
  rw [Finset.filter_congr fun j _ ↦ le_conformalQuantile_succAbove_iff s hα j]
  have hle := (TauCeti.orderStatistic_le_iff ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, by omega⟩ s
    (TauCeti.orderStatistic ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, by omega⟩ s)).mp le_rfl
  change Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1 < _ at hle; omega

/-- **Exact inflated-quantile rank identity under distinct scores.** If `s : Fin (n + 1) → ℝ` is
injective and `α ∈ [1 / (n + 1), 1)`, the number of `j` with `s j ≤ q_α(s_{-j})` equals
`⌈(1 - α)(n + 1)⌉`. -/
theorem inflatedQuantileRank_tieFree_eq {n : ℕ} {s : Fin (n + 1) → ℝ} (hs : Function.Injective s)
    {α : ℝ} (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦
        (s j : EReal) ≤ ProbabilityTheory.conformalQuantile α (s ∘ j.succAbove)).card =
      Nat.ceil ((1 - α) * ((n : ℝ) + 1)) := by
  have hlo := inflatedQuantileRank_lower s hα; have hk := inflatedRank_bounds hα
  let k : ℕ := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦
        (s j : EReal) ≤ ProbabilityTheory.conformalQuantile α (s ∘ j.succAbove)) =
      Finset.univ.filter fun j : Fin (n + 1) ↦ s j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ s :=
    Finset.filter_congr fun j _ ↦ le_conformalQuantile_succAbove_iff s hα j
  rw [hfilt] at hlo ⊢
  obtain ⟨j₀, hj₀⟩ := Fintype.exists_eq_orderStatistic
    ((⟨k - 1, by omega⟩ : Fin (n + 1)).cast (Fintype.card_fin (n + 1)).symm) s
  rw [Fintype.orderStatistic_fin] at hj₀
  have hlt_card : (Finset.univ.filter fun j : Fin (n + 1) ↦
      s j < TauCeti.orderStatistic ⟨k - 1, by omega⟩ s).card ≤ k - 1 := by_contra fun h ↦
    lt_irrefl _ ((TauCeti.orderStatistic_lt_iff ⟨k - 1, by omega⟩ s
      (TauCeti.orderStatistic ⟨k - 1, by omega⟩ s)).mpr (not_le.mp h))
  have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦
        s j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ s) ⊆
      insert j₀ (Finset.univ.filter fun j : Fin (n + 1) ↦
        s j < TauCeti.orderStatistic ⟨k - 1, by omega⟩ s) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
    exact (lt_or_eq_of_le hj).elim Or.inr fun heq ↦ Or.inl (hs (heq.trans hj₀.symm))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega

/-- **Equivalence between uniform weighted and order-statistic conformal quantiles.** -/
theorem weightedConformalQuantile_uniform_eq_conformalQuantile {n : ℕ} (s : Fin n → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    _root_.Statistics.weightedConformalQuantile
        (_root_.Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
        (_root_.Statistics.conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α) =
      ProbabilityTheory.conformalQuantile α s := by
  have hwCalib := _root_.Statistics.conformalNormWeight_nonneg (fun _ : Fin n ↦ zero_le_one)
  have hsum_w : ∑ i : Fin n, _root_.Statistics.conformalNormWeight (fun _ : Fin n ↦ 1) i =
      (n : ℝ) / ((n : ℝ) + 1) := by
    simp [_root_.Statistics.conformalNormWeight_const_one, div_eq_mul_inv]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hlt : α < 1 / ((n : ℝ) + 1)
  · rw [_root_.Statistics.weightedConformalQuantile_eq_top_of_gt hwCalib (by
        rw [hsum_w, div_lt_iff₀ hn1]; linarith [(lt_div_iff₀ hn1).mp hlt]),
      ProbabilityTheory.conformalQuantile_of_lt_inv_succ hlt]
  · have hlo : 1 / ((n : ℝ) + 1) ≤ α := le_of_not_gt hlt
    have hk := inflatedRank_bounds ⟨hlo, hα.2⟩
    have hle_sum : 1 - α ≤
        ∑ i : Fin n, _root_.Statistics.conformalNormWeight (fun _ : Fin n ↦ 1) i := by
      rw [hsum_w, le_div_iff₀ hn1]; linarith [(div_le_iff₀ hn1).mp hlo]
    let r₁ : ℝ := _root_.Statistics.weightedConformalQuantileReal
      (_root_.Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
      (_root_.Statistics.conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α)
    let r₂ : ℝ := TauCeti.orderStatistic ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, by omega⟩ s
    have hq1 : _root_.Statistics.weightedConformalQuantile
        (_root_.Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
        (_root_.Statistics.conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α) = (r₁ : EReal) :=
      (_root_.Statistics.coe_weightedConformalQuantileReal
        hwCalib _ s (sub_pos.mpr hα.2) hle_sum).symm
    rw [hq1, ProbabilityTheory.conformalQuantile_eq_coe_of_mem_Ico s hlo hα.2, EReal.coe_eq_coe_iff]
    have hiff (x : ℝ) : r₁ ≤ x ↔ r₂ ≤ x := by
      rw [show r₁ ≤ x ↔ ((n : ℝ) + 1) * (1 - α) ≤
          ((Finset.univ.filter fun i : Fin n ↦ s i ≤ x).card : ℝ) by
        rw [← EReal.coe_le_coe_iff, ← hq1, ← _root_.Statistics.finsetConformalQuantile_univ,
          _root_.Statistics.finsetConformalQuantile_le_iff Finset.univ s (by linarith [hα.1]) x]
        simp,
        show r₂ ≤ x ↔ ((n : ℝ) + 1) * (1 - α) ≤
          ((Finset.univ.filter fun i : Fin n ↦ s i ≤ x).card : ℝ) by
        rw [show r₂ = TauCeti.orderStatistic ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, by omega⟩ s
          from rfl, TauCeti.orderStatistic_le_iff]
        change Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1 < _ ↔ _
        rw [show (Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1 <
              (Finset.univ.filter fun i : Fin n ↦ s i ≤ x).card) ↔
            (Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ≤
              (Finset.univ.filter fun i : Fin n ↦ s i ≤ x).card) by omega, Nat.ceil_le, mul_comm]]
    exact le_antisymm ((hiff r₂).mpr le_rfl) ((hiff r₁).mp le_rfl)

end InflatedQuantileRank

/-! ### Section 2: Tie-Free Bounds, Randomized Tie-Breaking, and Full Conformal -/

section TieFreeDefs

/-- **Lexicographic tie-breaking split conformal prediction set.** Includes `y : 𝒴` when strictly
fewer than `⌈(1 - α)(n + 1)⌉` calibration pairs `(s(X_i, Y_i), U_i)` precede `(s(x, y), uNew)`
lexicographically. -/
noncomputable def lexTieBreakSplitConformalSet {𝒳 𝒴 : Type*} {n : ℕ} (s : 𝒳 → 𝒴 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (uCal : Fin n → ℝ) (x : 𝒳) (uNew : ℝ) (α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | (Finset.univ.filter fun i : Fin n ↦
    s (cal i).fst (cal i).snd < s x y ∨
      (s (cal i).fst (cal i).snd = s x y ∧ uCal i < uNew)).card <
    Nat.ceil ((1 - α) * ((n : ℝ) + 1))}

/-- Definitional expansion of `lexTieBreakSplitConformalSet`. -/
theorem lexTieBreakSplitConformalSet_def {𝒳 𝒴 : Type*} {n : ℕ} (s : 𝒳 → 𝒴 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (uCal : Fin n → ℝ) (x : 𝒳) (uNew : ℝ) (α : ℝ) :
    lexTieBreakSplitConformalSet s cal uCal x uNew α =
      {y : 𝒴 | (Finset.univ.filter fun i : Fin n ↦
        s (cal i).fst (cal i).snd < s x y ∨
          (s (cal i).fst (cal i).snd = s x y ∧ uCal i < uNew)).card <
        Nat.ceil ((1 - α) * ((n : ℝ) + 1))} := by rfl

/-- Membership characterization for `lexTieBreakSplitConformalSet`. -/
@[simp]
theorem mem_lexTieBreakSplitConformalSet_iff {𝒳 𝒴 : Type*} {n : ℕ} {s : 𝒳 → 𝒴 → ℝ}
    {cal : Fin n → 𝒳 × 𝒴} {uCal : Fin n → ℝ} {x : 𝒳} {uNew α : ℝ} {y : 𝒴} :
    y ∈ lexTieBreakSplitConformalSet s cal uCal x uNew α ↔
      (Finset.univ.filter fun i : Fin n ↦
        s (cal i).fst (cal i).snd < s x y ∨
          (s (cal i).fst (cal i).snd = s x y ∧ uCal i < uNew)).card <
        Nat.ceil ((1 - α) * ((n : ℝ) + 1)) := by rfl

/-- The lexicographic tie-breaking prediction set is always a subset of `splitConformalSet`. -/
theorem lexTieBreakSplitConformalSet_subset_splitConformalSet {𝒳 𝒴 : Type*} {n : ℕ}
    (s : 𝒳 → 𝒴 → ℝ) (cal : Fin n → 𝒳 × 𝒴) (uCal : Fin n → ℝ) (x : 𝒳) (uNew α : ℝ) :
    lexTieBreakSplitConformalSet s cal uCal x uNew α ⊆
      ProbabilityTheory.splitConformalSet s cal x α := fun y hy ↦ by
  rw [mem_lexTieBreakSplitConformalSet_iff] at hy
  rw [ProbabilityTheory.mem_splitConformalSet_iff]
  by_cases h1 : 1 ≤ α
  · rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (by positivity))]
      at hy; exact absurd hy (Nat.not_lt_zero _)
  by_cases hlt : α < 1 / ((n : ℝ) + 1)
  · rw [ProbabilityTheory.conformalQuantile_of_lt_inv_succ hlt]; exact le_top
  have hk := inflatedRank_bounds ⟨le_of_not_gt hlt, lt_of_not_ge h1⟩
  rw [ProbabilityTheory.conformalQuantile_eq_coe_of_mem_Ico _ (le_of_not_gt hlt) (lt_of_not_ge h1),
    EReal.coe_le_coe_iff, ← not_lt, TauCeti.orderStatistic_lt_iff]
  have hcard := lt_of_le_of_lt (Finset.card_le_card (fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inl hi :
    (Finset.univ.filter fun i : Fin n ↦ s (cal i).fst (cal i).snd < s x y) ⊆
      Finset.univ.filter fun i : Fin n ↦
        s (cal i).fst (cal i).snd < s x y ∨
          (s (cal i).fst (cal i).snd = s x y ∧ uCal i < uNew))) hy
  change ¬ Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1 < _; omega

end TieFreeDefs

section TieFreeAndRandomized

variable {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- **Split conformal tie-free coverage sandwich.** Under exchangeability and almost-sure score
distinctness, for `α ∈ [0, 1]` coverage lies in `[1 - α, 1 - α + 1 / (n + 1)]`. -/
theorem splitConformal_tieFree_coverage_sandwich {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin (n + 1) ↦ s (Z ω i).fst (Z ω i).snd))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).snd ∈ ProbabilityTheory.splitConformalSet s
        (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).fst α} ∧
      P.real {ω | (Z ω (Fin.last n)).snd ∈ ProbabilityTheory.splitConformalSet s
        (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).fst α} ≤
        1 - α + 1 / ((n : ℝ) + 1) :=
  ⟨ProbabilityTheory.measureReal_mem_splitConformalSet_ge hZ hZ_meas hs hα.1,
    ProbabilityTheory.measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas hs hZ_inj
      (hα.2.trans (by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]))⟩

private lemma mul_succ_swap_eq_integral_card {β : Type*} [MeasurableSpace β]
    {V : Ω → Fin (n + 1) → β} (hV : IsExchangeable V P) (hV_meas : AEMeasurable V P)
    {E : Set (Fin (n + 1) → β)} (hE : MeasurableSet E)
    {p : (Fin (n + 1) → β) → Fin (n + 1) → Prop} [∀ v, DecidablePred (p v)]
    (hp_iff : ∀ v j, (fun m ↦ v (Equiv.swap j (Fin.last n) m)) ∈ E ↔ p v j) :
    ((n : ℝ) + 1) * P.real {ω | V ω ∈ E} =
      ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦ p (hV_meas.mk V ω) j).card : ℝ) ∂P ∧
    Integrable (fun ω ↦
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ p (hV_meas.mk V ω) j).card : ℝ)) P := by
  have hmeasA (j : Fin (n + 1)) : MeasurableSet
      {ω' | (fun m ↦ hV_meas.mk V ω' (Equiv.swap j (Fin.last n) m)) ∈ E} :=
    hE.preimage (measurable_comp_perm hV_meas.measurable_mk (Equiv.swap j (Fin.last n)))
  have hfun_eq : (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
        p (hV_meas.mk V ω) j).card : ℝ)) = fun ω ↦ ∑ j : Fin (n + 1),
        ({ω' | (fun m ↦ hV_meas.mk V ω' (Equiv.swap j (Fin.last n) m)) ∈ E}).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : p (hV_meas.mk V ω) j <;> simp [hj, (hp_iff _ j)]
  have hint_t (j : Fin (n + 1)) := (integrable_const (1 : ℝ) (μ := P)).indicator (hmeasA j)
  refine ⟨?_, by rw [hfun_eq]; exact integrable_finsetSum _ fun j _ ↦ hint_t j⟩
  have hterm (j : Fin (n + 1)) : P.real {ω | V ω ∈ E} =
      ∫ ω, ({ω' | (fun m ↦ hV_meas.mk V ω' (Equiv.swap j (Fin.last n) m)) ∈ E}).indicator
        (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have hae : ({ω' | (fun m ↦ V ω' (Equiv.swap j (Fin.last n) m)) ∈ E} : Set Ω) =ᵐ[P]
        {ω' | (fun m ↦ hV_meas.mk V ω' (Equiv.swap j (Fin.last n) m)) ∈ E} := by
      filter_upwards [hV_meas.ae_eq_mk] with ω hω; simp [hω]
    rw [← hV.measureReal_preimage_comp_perm hV_meas (Equiv.swap j (Fin.last n)) hE,
      measureReal_congr hae, ← integral_indicator_one (hmeasA j)]; rfl
  rw [hfun_eq, integral_finsetSum _ fun j _ ↦ hint_t j, ← Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private abbrev lexLt (a b : ℝ × ℝ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private lemma lexLt_iff_toLex (a b : ℝ × ℝ) : lexLt a b ↔ toLex a < toLex b := by
  simp [lexLt, Prod.Lex.lt_iff]

private lemma card_filter_lexLt_ge {m : ℕ} (v : Fin m → ℝ × ℝ) {k : ℕ} (hk : k ≤ m) :
    k ≤ (Finset.univ.filter fun j : Fin m ↦
      (Finset.univ.filter fun i : Fin m ↦ lexLt (v i) (v j)).card < k).card := by
  let A := Finset.univ.filter fun j : Fin m ↦
    (Finset.univ.filter fun i : Fin m ↦ lexLt (v i) (v j)).card < k
  by_contra hlt
  have hA_lt : A.card < k := lt_of_not_ge hlt
  have hne : Aᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    have hA : A = Finset.univ := by simpa using congrArg compl h
    rw [hA, Finset.card_univ, Fintype.card_fin] at hA_lt; omega
  obtain ⟨j₀, hj₀, hmin⟩ := Aᶜ.exists_min_image (fun j ↦ toLex (v j)) hne
  have hsub : (Finset.univ.filter fun i : Fin m ↦ lexLt (v i) (v j₀)) ⊆ A := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lexLt_iff_toLex] at hi
    exact by_contra fun hiA ↦ not_le_of_gt hi (hmin i (Finset.mem_compl.mpr hiA))
  exact (Finset.mem_compl.mp hj₀)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card hsub).trans_lt hA_lt⟩)

private lemma card_filter_lexLt_le_of_injective {m : ℕ} {v : Fin m → ℝ × ℝ}
    (hv : Function.Injective v) (k : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦
      (Finset.univ.filter fun i : Fin m ↦ lexLt (v i) (v j)).card < k).card ≤ k := by
  let f : Fin m → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin m ↦ lexLt (v i) (v j)).card
  have hstrict {j₁ j₂ : Fin m} (hlt : toLex (v j₁) < toLex (v j₂)) : f j₁ < f j₂ :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lexLt_iff_toLex] at hi ⊢
        exact hi.trans hlt,
      fun hEq ↦ by
        have hm : j₁ ∈ Finset.univ.filter fun i : Fin m ↦ lexLt (v i) (v j₂) := by
          simpa [lexLt_iff_toLex] using hlt
        rw [← hEq, Finset.mem_filter] at hm; exact lt_irrefl _ ((lexLt_iff_toLex _ _).mp hm.2)⟩)
  have hinj : Set.InjOn f (Finset.univ.filter fun j : Fin m ↦ f j < k) := fun j₁ _ j₂ _ hEq ↦
    by_contra fun hne ↦ (lt_or_gt_of_ne fun h : toLex (v j₁) = toLex (v j₂) ↦
      hne (hv (toLex.injective h))).elim (fun h ↦ ne_of_lt (hstrict h) hEq)
      (fun h ↦ ne_of_gt (hstrict h) hEq)
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn f
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) hinj

private lemma card_filter_swap_lexLt_eq (v : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin n ↦
        lexLt (v (Equiv.swap j (Fin.last n) i.castSucc)) (v j)).card =
      (Finset.univ.filter fun m : Fin (n + 1) ↦ lexLt (v m) (v j)).card := by
  refine Finset.card_bij (fun i _ ↦ Equiv.swap j (Fin.last n) i.castSucc)
    (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n ((Equiv.swap j (Fin.last n)).injective h))
    (fun m hm ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hmj : m ≠ j := fun h ↦ lt_irrefl _ ((lexLt_iff_toLex _ _).mp (h ▸ hm))
  have hlt : (Equiv.swap j (Fin.last n) m).val < n :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp (Equiv.swap j (Fin.last n) m).isLt) fun h ↦
      hmj (by simpa using (Equiv.eq_symm_apply _).mpr (Fin.ext h : Equiv.swap j (Fin.last n) m =
        Fin.last n))
  exact ⟨⟨(Equiv.swap j (Fin.last n) m).val, hlt⟩,
    by simpa [Fin.castSucc_mk, Equiv.swap_apply_self] using hm, by simp [Fin.castSucc_mk]⟩

private lemma lex_mul_succ_eq_integral {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} {U : Ω → Fin (n + 1) → ℝ}
    (hZU : IsExchangeable (fun ω i ↦ (Z ω i, U ω i)) P)
    (hZU_meas : AEMeasurable (fun ω i ↦ (Z ω i, U ω i)) P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) (α : ℝ) :
    let V : Ω → Fin (n + 1) → ℝ × ℝ := fun ω i ↦ (s (Z ω i).1 (Z ω i).2, U ω i)
    let k : ℕ := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
    ∃ hV_meas : AEMeasurable V P,
      ((n : ℝ) + 1) * P.real {ω | (Z ω (Fin.last n)).2 ∈ lexTieBreakSplitConformalSet s
        (fun i : Fin n ↦ Z ω i.castSucc) (fun i : Fin n ↦ U ω i.castSucc)
        (Z ω (Fin.last n)).1 (U ω (Fin.last n)) α} =
        ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦
          (Finset.univ.filter fun m : Fin (n + 1) ↦
            lexLt (hV_meas.mk V ω m) (hV_meas.mk V ω j)).card < k).card : ℝ) ∂P ∧
      Integrable (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
        (Finset.univ.filter fun m : Fin (n + 1) ↦
          lexLt (hV_meas.mk V ω m) (hV_meas.mk V ω j)).card < k).card : ℝ)) P := by
  let Φ : (𝒳 × 𝒴) × ℝ → ℝ × ℝ := fun p ↦ (s p.1.1 p.1.2, p.2)
  have hΦ : Measurable Φ := (hs.comp measurable_fst).prodMk measurable_snd
  have hV_meas : AEMeasurable (fun ω i ↦ Φ (Z ω i, U ω i)) P :=
    (Measurable.of_eval fun i ↦ hΦ.comp (measurable_pi_apply i)).comp_aemeasurable hZU_meas
  let k : ℕ := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
  have hE : MeasurableSet {v : Fin (n + 1) → ℝ × ℝ |
      (Finset.univ.filter fun i : Fin n ↦ lexLt (v i.castSucc) (v (Fin.last n))).card < k} := by
    have hpi (j : Fin (n + 1)) : Measurable (fun v : Fin (n + 1) → ℝ × ℝ ↦ v j) :=
      measurable_pi_apply j
    refine measurableSet_lt ?_ measurable_const
    rw [show (fun v : Fin (n + 1) → ℝ × ℝ ↦
        (Finset.univ.filter fun i : Fin n ↦ lexLt (v i.castSucc) (v (Fin.last n))).card) =
        fun v ↦ ∑ i : Fin n, if lexLt (v i.castSucc) (v (Fin.last n)) then (1 : ℕ) else 0 by
      ext v; rw [Finset.card_filter]]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      ((measurableSet_lt (measurable_fst.comp (hpi i.castSucc))
          (measurable_fst.comp (hpi (Fin.last n)))).union
        ((measurableSet_eq_fun (measurable_fst.comp (hpi i.castSucc))
            (measurable_fst.comp (hpi (Fin.last n)))).inter
          (measurableSet_lt (measurable_snd.comp (hpi i.castSucc))
            (measurable_snd.comp (hpi (Fin.last n))))))
      measurable_const measurable_const
  obtain ⟨hid, hint⟩ := mul_succ_swap_eq_integral_card (hZU.comp_post hZU_meas hΦ) hV_meas hE
    (p := fun v j ↦ (Finset.univ.filter fun m : Fin (n + 1) ↦ lexLt (v m) (v j)).card < k)
    (fun v j ↦ by simp only [Set.mem_ofPred_eq, Equiv.swap_apply_right, card_filter_swap_lexLt_eq])
  exact ⟨hV_meas, by simpa [Φ, k, lexTieBreakSplitConformalSet_def] using hid, hint⟩

/-- **Randomized lexicographic tie-breaking conformal coverage lower bound.** For any jointly
exchangeable `(Z, U)` (allowing arbitrary ties in `s ∘ Z` and `U`) and `0 ≤ α`, the lexicographic
tie-breaking prediction set attains coverage at least `1 - α`. -/
theorem randomizedTieBreak_conformal_coverage_lower {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    {U : Ω → Fin (n + 1) → ℝ} (hZU : IsExchangeable (fun ω i ↦ (Z ω i, U ω i)) P)
    (hZU_meas : AEMeasurable (fun ω i ↦ (Z ω i, U ω i)) P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).snd ∈ lexTieBreakSplitConformalSet s
      (fun i : Fin n ↦ Z ω i.castSucc) (fun i : Fin n ↦ U ω i.castSucc)
      (Z ω (Fin.last n)).fst (U ω (Fin.last n)) α} := by
  by_cases h1 : 1 ≤ α
  · exact le_trans (sub_nonpos.mpr h1) measureReal_nonneg
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_le : Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ≤ n + 1 :=
    Nat.ceil_le.mpr (by push_cast; nlinarith)
  obtain ⟨hV_meas, hid, hint⟩ := lex_mul_succ_eq_integral hZU hZU_meas hs α
  have hlow := (by simp : (1 - α) * ((n : ℝ) + 1) = ∫ _ : Ω, (1 - α) * ((n : ℝ) + 1) ∂P).trans_le
    (integral_mono_ae (integrable_const _) hint (Filter.Eventually.of_forall fun ω ↦
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (card_filter_lexLt_ge (hV_meas.mk _ ω) hk_le))))
  rw [← hid, mul_comm ((n : ℝ) + 1)] at hlow; exact le_of_mul_le_mul_right hlow hn1

/-- **Randomized lexicographic tie-breaking conformal coverage sandwich.** Even when `s(X_i, Y_i)`
has arbitrary ties, if `(Z, U)` is jointly exchangeable and `U` is almost surely injective, then for
`α ∈ [0, 1]` coverage satisfies both `1 - α ≤ cov` and `cov ≤ 1 - α + 1 / (n + 1)`. -/
theorem randomizedTieBreak_conformal_coverage_sandwich {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    {U : Ω → Fin (n + 1) → ℝ} (hZU : IsExchangeable (fun ω i ↦ (Z ω i, U ω i)) P)
    (hZU_meas : AEMeasurable (fun ω i ↦ (Z ω i, U ω i)) P)
    (hU_inj : ∀ᵐ ω ∂P, Function.Injective (U ω))
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).snd ∈ lexTieBreakSplitConformalSet s
        (fun i : Fin n ↦ Z ω i.castSucc) (fun i : Fin n ↦ U ω i.castSucc)
        (Z ω (Fin.last n)).fst (U ω (Fin.last n)) α} ∧
      P.real {ω | (Z ω (Fin.last n)).snd ∈ lexTieBreakSplitConformalSet s
        (fun i : Fin n ↦ Z ω i.castSucc) (fun i : Fin n ↦ U ω i.castSucc)
        (Z ω (Fin.last n)).fst (U ω (Fin.last n)) α} ≤
        1 - α + 1 / ((n : ℝ) + 1) := by
  refine ⟨randomizedTieBreak_conformal_coverage_lower hZU hZU_meas hs hα.1, ?_⟩
  obtain ⟨hV_meas, hid, hint⟩ := lex_mul_succ_eq_integral hZU hZU_meas hs α
  have hV'_inj : ∀ᵐ ω ∂P, Function.Injective (hV_meas.mk _ ω) := by
    filter_upwards [hU_inj, hV_meas.ae_eq_mk] with ω hω_inj hω_eq i j hij
    rw [← congrFun hω_eq i, ← congrFun hω_eq j] at hij
    exact hω_inj (congrArg Prod.snd hij)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hupp : ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦
      (Finset.univ.filter fun m : Fin (n + 1) ↦
        lexLt (hV_meas.mk _ ω m) (hV_meas.mk _ ω j)).card <
          Nat.ceil ((1 - α) * ((n : ℝ) + 1))).card : ℝ) ∂P ≤
      (1 - α) * ((n : ℝ) + 1) + 1 :=
    (integral_mono_ae hint (integrable_const ((1 - α) * ((n : ℝ) + 1) + 1))
      (by filter_upwards [hV'_inj] with ω hω
          exact (Nat.cast_le.mpr (card_filter_lexLt_le_of_injective hω _)).trans
            (Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hα.2) hn1.le)).le)).trans_eq (by simp)
  rw [← hid, mul_comm ((n : ℝ) + 1), show (1 - α) * ((n : ℝ) + 1) + 1 =
      (1 - α + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) by field_simp] at hupp
  exact le_of_mul_le_mul_right hupp hn1

private lemma isExchangeable_prod_zip {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {m : ℕ}
    {X : Ω₁ → Fin (m + 1) → α} {Y : Ω₂ → Fin (m + 1) → β}
    (hX : IsExchangeable X P₁) (hX_meas : AEMeasurable X P₁)
    (hY : IsExchangeable Y P₂) (hY_meas : Measurable Y) :
    IsExchangeable (fun p : Ω₁ × Ω₂ ↦ fun i ↦ (X p.fst i, Y p.snd i)) (P₁.prod P₂) := by
  let X' := hX_meas.mk X; have hX'_meas : Measurable X' := hX_meas.measurable_mk
  let zip : (Fin (m + 1) → α) × (Fin (m + 1) → β) → Fin (m + 1) → α × β :=
    fun p i ↦ (p.fst i, p.snd i)
  have hzip : Measurable zip := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [isExchangeable_iff]; intro σ
  let gX : Ω₁ → Fin (m + 1) → α := fun ω j ↦ X' ω (σ j)
  let gY : Ω₂ → Fin (m + 1) → β := fun ω j ↦ Y ω (σ j)
  have hgX : Measurable gX := measurable_comp_perm hX'_meas σ
  have hgY : Measurable gY := measurable_comp_perm hY_meas σ
  have hX'_perm : P₁.map gX = P₁.map X' := by
    rw [show P₁.map gX = P₁.map (fun ω j ↦ X ω (σ j)) from Measure.map_congr
        (by filter_upwards [hX_meas.ae_eq_mk] with ω hω; ext j; simp [gX, X', hω]),
      Measure.map_congr hX_meas.ae_eq_mk.symm, hX.map_comp_perm σ]
  have hae1 : (fun p : Ω₁ × Ω₂ ↦ fun i ↦ (X p.fst (σ i), Y p.snd (σ i))) =ᵐ[P₁.prod P₂]
      zip ∘ Prod.map gX gY := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX_meas.ae_eq_mk] with p hp
    ext i <;> simp [zip, gX, gY, X', hp]
  have hae2 : (fun p : Ω₁ × Ω₂ ↦ fun i ↦ (X p.fst i, Y p.snd i)) =ᵐ[P₁.prod P₂]
      zip ∘ Prod.map X' Y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX_meas.ae_eq_mk] with p hp
    ext i <;> simp [zip, X', hp]
  calc (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ fun i ↦ (X p.fst (σ i), Y p.snd (σ i)))
      = ((P₁.prod P₂).map (Prod.map gX gY)).map zip :=
        (Measure.map_congr hae1).trans (Measure.map_map hzip (hgX.prodMap hgY)).symm
    _ = ((P₁.map X').prod (P₂.map Y)).map zip := by
        rw [← Measure.map_prod_map P₁ P₂ hgX hgY, hX'_perm, hY.map_comp_perm σ]
    _ = (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ fun i ↦ (X p.fst i, Y p.snd i)) := by
        rw [Measure.map_prod_map P₁ P₂ hX'_meas hY_meas,
          Measure.map_map hzip (hX'_meas.prodMap hY_meas), Measure.map_congr hae2.symm]

/-- **Product-space randomized tie-breaking sandwich.** For any exchangeable `(n + 1)`-sample `Z`
paired with independent uniform `[0, 1]` tie-breakers, coverage lies in
`[1 - α, 1 - α + 1 / (n + 1)]`. -/
theorem randomizedTieBreak_prod_unitCube_coverage_sandwich {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    1 - α ≤ (P.prod (unitCubeMeasure (Fin (n + 1)))).real {p |
        (Z p.fst (Fin.last n)).snd ∈ lexTieBreakSplitConformalSet s
          (fun i : Fin n ↦ Z p.fst i.castSucc) (fun i : Fin n ↦ p.snd i.castSucc)
          (Z p.fst (Fin.last n)).fst (p.snd (Fin.last n)) α} ∧
      (P.prod (unitCubeMeasure (Fin (n + 1)))).real {p |
        (Z p.fst (Fin.last n)).snd ∈ lexTieBreakSplitConformalSet s
          (fun i : Fin n ↦ Z p.fst i.castSucc) (fun i : Fin n ↦ p.snd i.castSucc)
          (Z p.fst (Fin.last n)).fst (p.snd (Fin.last n)) α} ≤
        1 - α + 1 / ((n : ℝ) + 1) := by
  have hzip : Measurable (fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin (n + 1) → ℝ) ↦
      fun i ↦ (p.fst i, p.snd i)) := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hZU_meas : AEMeasurable (fun p : Ω × (Fin (n + 1) → ℝ) ↦ fun i ↦ (Z p.fst i, p.snd i))
      (P.prod (unitCubeMeasure (Fin (n + 1)))) :=
    hzip.comp_aemeasurable (hZ_meas.prodMap measurable_id.aemeasurable)
  have hU_inj : ∀ᵐ p ∂(P.prod (unitCubeMeasure (Fin (n + 1)))), Function.Injective p.snd :=
    Measure.quasiMeasurePreserving_snd.ae (ae_injective_of_map_absolutelyContinuous
      measurable_id.aemeasurable
      (by rw [Measure.map_id']; exact unitCubeMeasure_absolutelyContinuous_volume _))
  exact randomizedTieBreak_conformal_coverage_sandwich
    (P := P.prod (unitCubeMeasure (Fin (n + 1)))) (Z := fun p ↦ Z p.fst) (U := fun p ↦ p.snd)
    (isExchangeable_prod_zip hZ hZ_meas (isExchangeable_id_unitCubeMeasure (Fin (n + 1)))
      measurable_id) hZU_meas hU_inj hs hα

/-- **Full conformal tie-free coverage sandwich.** Under exchangeability and almost-surely distinct
leave-one-out conformal scores, for `α ∈ [0, 1]` coverage of `conformalRegion` lies in
`[1 - α, 1 - α + 1 / (n + 1)]`. -/
theorem fullConformal_tieFree_coverage_sandwich {Z : Ω → Fin (n + 1) → 𝒵}
    (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P) (Δ : Multiset 𝒵 → 𝒵 → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → 𝒵 ↦ conformalScore Δ z (Fin.last n)))
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin (n + 1) ↦ conformalScore Δ (Z ω) i))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ P.real {ω | Z ω (Fin.last n) ∈
        conformalRegion Δ n α (fun i : Fin n ↦ Z ω i.castSucc)} ∧
      P.real {ω | Z ω (Fin.last n) ∈
        conformalRegion Δ n α (fun i : Fin n ↦ Z ω i.castSucc)} ≤
        1 - α + 1 / ((n : ℝ) + 1) := by
  have h_ne : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ ω ∂P, conformalScore Δ (Z ω) i ≠ conformalScore Δ (Z ω) j :=
    fun _ _ hij ↦ hZ_inj.mono fun _ hω hEq ↦ hij (hω hEq)
  refine ⟨conformalRegion_coverage_ge hZ hZ_meas Δ hΔ hα.1, ?_⟩
  exact (conformalRegion_coverage_le_of_ae_pairwise_ne hZ hZ_meas Δ hΔ h_ne
    (hα.2.trans (by linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity]))).trans_eq
    (by simp [conformalUpperCoverage_def])

end TieFreeAndRandomized

/-! ### Section 3: Barber--Candès--Ramdas--Tibshirani Non-Exchangeable Weighted Conformal Gap -/

section WeightedNonExchangeable

variable {Ω X Y : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}

/-- **Non-exchangeable weighted conformal coverage gap for weights in `[0, 1]`.** -/
theorem weightedConformal_nonexchangeable_gap_of_weights {S : Fin (n + 1) → Ω → ℝ}
    {w : Fin n → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hS : ∀ j, Measurable (S j)) :
    1 - α - ∑ i : Fin n, conformalNormWeight w i *
        probTvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤ weightedConformalQuantile (conformalNormWeight w)
        (conformalTestWeight w) (fun i ↦ S i.castSucc ω) (1 - α)} := by
  simpa only [probTvDist_comm (swappedJointScoreLaw P S _)] using
    _root_.Statistics.weighted_conformal_coverage_ge P hα (conformalNormWeight_nonneg hw0)
      (conformalNormWeight_le_conformalTestWeight hw0 hw1)
      (sum_conformalNormWeight_add_test_eq_one hw0) hS

/-- **Prediction-set form of the non-exchangeable weighted conformal gap.** -/
theorem weightedConformal_predictionSet_nonexchangeable_gap (Yset : Set Y) (score : X → Y → ℝ)
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    {w : Fin n → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hS : ∀ j, Measurable (fun ω ↦ score (XObs j ω) (YObs j ω)))
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ Yset) :
    1 - α - ∑ i : Fin n, conformalNormWeight w i *
        probTvDist (jointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω)))
          (swappedJointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω)) i) ≤
      P.real {ω | YObs (Fin.last n) ω ∈ conformalPredictionSet Yset score
        (weightedConformalQuantile (conformalNormWeight w) (conformalTestWeight w)
          (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
        (XObs (Fin.last n) ω)} := by
  simpa only [probTvDist_comm (swappedJointScoreLaw P _ _)] using
    weighted_conformal_predictionSet_coverage_ge P Yset score XObs YObs hα
      (conformalNormWeight_nonneg hw0) (conformalNormWeight_le_conformalTestWeight hw0 hw1)
      (sum_conformalNormWeight_add_test_eq_one hw0) hS hY

end WeightedNonExchangeable

/-! ### Section 4: Mondrian Group-Conditional Coverage, Marginal Aggregation, and Upper Bounds -/

section MondrianHelpers

variable {Ω K : Type*} {n : ℕ}

private def sliceEvent (G : Fin (n + 1) → Ω → K) (k : K) (I : Finset (Fin n)) : Set Ω :=
  {ω | (∀ i ∈ I, G i.castSucc ω = k) ∧ (∀ i ∉ I, G i.castSucc ω ≠ k) ∧ G (Fin.last n) ω = k}

private lemma pairwiseDisjoint_sliceEvent (G : Fin (n + 1) → Ω → K) (k : K) :
    ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      (sliceEvent G k) := fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Finset.ext
  fun i ↦ ⟨fun hi ↦ by_contra fun hi2 ↦ h₂.2.1 i hi2 (h₁.1 i hi),
    fun hi ↦ by_contra fun hi1 ↦ h₁.2.1 i hi1 (h₂.1 i hi)⟩)

private lemma biUnion_sliceEvent (G : Fin (n + 1) → Ω → K) (k : K) :
    (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), sliceEvent G k I) =
      {ω | G (Fin.last n) ω = k} := by
  classical
  ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hI⟩ ↦ hI.2.2,
    fun hk ↦ ⟨Finset.univ.filter fun i ↦ G i.castSucc ω = k, by simp [sliceEvent, hk]⟩⟩

private lemma mem_sliceEvent_filter_eq [DecidableEq K] {G : Fin (n + 1) → Ω → K} {k : K}
    {I : Finset (Fin n)} {ω : Ω} (hω : ω ∈ sliceEvent G k I) :
    (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω) = I := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hω.2.2]
  exact ⟨fun h ↦ by_contra fun hi ↦ hω.2.1 i hi h, fun hi ↦ hω.1 i hi⟩

private lemma biUnion_sliceInterScore_eq [DecidableEq K] (S : Fin (n + 1) → Ω → ℝ)
    (G : Fin (n + 1) → Ω → K) (k : K) (ℐ : Finset (Finset (Fin n))) (α : ℝ) :
    (⋃ I ∈ ℐ, sliceEvent G k I) ∩ {ω | (S (Fin.last n) ω : EReal) ≤ finsetConformalQuantile
        (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
        (fun i ↦ S i.castSucc ω) (1 - α)} =
      ⋃ I ∈ ℐ, (sliceEvent G k I ∩ {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) := by
  ext ω; simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨⟨I, hI, hω⟩, hle⟩ ↦ ⟨I, hI, hω, by rwa [mem_sliceEvent_filter_eq hω] at hle⟩,
    fun ⟨I, hI, hω, hle⟩ ↦ ⟨⟨I, hI, hω⟩, by rwa [mem_sliceEvent_filter_eq hω]⟩⟩

private lemma isExchangeable_score_group {X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace K] {P : Measure Ω} {score : X → Y → ℝ} {g : X → Y → K}
    (hscore : Measurable (Function.uncurry score)) (hg : Measurable (Function.uncurry g))
    {XObs : Fin (n + 1) → Ω → X} {YObs : Fin (n + 1) → Ω → Y}
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P) :
    IsExchangeable (fun ω j ↦ (score (XObs j ω) (YObs j ω), g (XObs j ω) (YObs j ω))) P :=
  hexch.comp_post (Measurable.of_eval hXY).aemeasurable (hscore.prodMk hg)

end MondrianHelpers

section MondrianConformal

variable {Ω X Y K : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace K] [MeasurableSingletonClass K] {n : ℕ}

private lemma measurableSet_sliceEvent {G : Fin (n + 1) → Ω → K} (hG : ∀ j, Measurable (G j))
    (k : K) (I : Finset (Fin n)) : MeasurableSet (sliceEvent G k I) := by
  rw [show sliceEvent G k I = (⋂ i ∈ I, G i.castSucc ⁻¹' {k}) ∩
      (⋂ i ∈ Iᶜ, (G i.castSucc ⁻¹' {k})ᶜ) ∩ (G (Fin.last n) ⁻¹' {k}) by
    ext ω; simp [sliceEvent, and_assoc]]
  exact ((Finset.measurableSet_biInter _ fun i _ ↦ (hG i.castSucc)
    (measurableSet_singleton k)).inter
    (Finset.measurableSet_biInter _ fun i _ ↦
      ((hG i.castSucc) (measurableSet_singleton k)).compl)).inter
    ((hG (Fin.last n)) (measurableSet_singleton k))

private lemma measurableSet_sliceInterScore {S : Fin (n + 1) → Ω → ℝ} {G : Fin (n + 1) → Ω → K}
    (hS : ∀ j, Measurable (S j)) (hG : ∀ j, Measurable (G j)) (k : K) (I : Finset (Fin n))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    MeasurableSet (sliceEvent G k I ∩ {ω | (S (Fin.last n) ω : EReal) ≤
      finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) :=
  (measurableSet_sliceEvent hG k I).inter (by
    simpa only [finsetConformalQuantile_def] using measurableSet_le_weightedConformalQuantile
      (conformalNormWeight_nonneg fun _ : Fin I.card ↦ zero_le_one) (sub_pos.mpr hα.2)
      (fun j ↦ hS (I.orderIsoOfFin rfl j).1.castSucc) (hS (Fin.last n)))

/-- **Law-of-total-probability marginal aggregation for Mondrian conformal prediction.** -/
theorem mondrianConformal_marginal_coverage_of_fintype [DecidableEq K] [Finite K]
    (P : Measure Ω) [IsProbabilityMeasure P] (Yset : Set Y) {score : X → Y → ℝ} {g : X → Y → K}
    (hscore : Measurable (Function.uncurry score)) (hg : Measurable (Function.uncurry g))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ Yset) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} := by
  let _ : Fintype K := Fintype.ofFinite K
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (XObs j ω) (YObs j ω)
  let G : Fin (n + 1) → Ω → K := fun j ω ↦ g (XObs j ω) (YObs j ω)
  have hS : ∀ j, Measurable (S j) := fun j ↦ hscore.comp (hXY j)
  have hG : ∀ j, Measurable (G j) := fun j ↦ hg.comp (hXY j)
  have hexch_SG := isExchangeable_score_group hscore hg hXY hexch
  let B : K → Set Ω := fun k ↦ {ω | G (Fin.last n) ω = k}
  let A : Set Ω := {ω | (S (Fin.last n) ω : EReal) ≤ finsetConformalQuantile
    (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
    (fun i ↦ S i.castSucc ω) (1 - α)}
  let C : Set Ω := {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
    (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)}
  have hBk (k : K) : MeasurableSet (B k) := (hG (Fin.last n)) (measurableSet_singleton k)
  have hDisj : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint B := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hsumB : ∑ k : K, P (B k) = 1 := by
    rw [← measure_biUnion_finset hDisj fun k _ ↦ hBk k,
      show (⋃ k ∈ (Finset.univ : Finset K), B k) = univ by ext ω; simp [B], measure_univ]
  have hsumBA : ∑ k : K, P (B k ∩ A) = P A := by
    rw [← measure_biUnion_finset
      (fun k₁ hk₁ k₂ hk₂ hne ↦ (hDisj hk₁ hk₂ hne).mono inter_subset_left inter_subset_left)
      (fun k _ ↦ by
        rw [show B k ∩ A = (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), sliceEvent G k I) ∩ A
            by rw [biUnion_sliceEvent], biUnion_sliceInterScore_eq]
        exact Finset.measurableSet_biUnion _ fun I _ ↦ measurableSet_sliceInterScore hS hG k I hα),
      show (⋃ k ∈ (Finset.univ : Finset K), (B k ∩ A)) = A by ext ω; simp [B]]
  have hPA : ENNReal.ofReal (1 - α) ≤ P A :=
    calc ENNReal.ofReal (1 - α)
        = ∑ k : K, P (B k) * ENNReal.ofReal (1 - α) := by rw [← Finset.sum_mul, hsumB, one_mul]
      _ ≤ ∑ k : K, P (B k ∩ A) := Finset.sum_le_sum fun k _ ↦ by
          by_cases hk : P (B k) = 0
          · simp [hk]
          · have hcov := mondrian_conformal_score_coverage_ge P hS hG
              (fun i ↦ hexch_SG.map_comp_perm (Equiv.swap i.castSucc (Fin.last n))) hk hα
            rw [cond_apply (hBk k)] at hcov
            exact (mul_le_mul_right hcov (P (B k))).trans_eq (by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hk (measure_ne_top P (B k)), one_mul])
      _ = P A := hsumBA
  have hPC : P A ≤ P C := (measure_mono (fun ω hωA ↦ by
    by_cases hy : YObs (Fin.last n) ω ∈ Yset <;> [exact Or.inl ⟨hy, hωA⟩; exact Or.inr hy] :
      A ⊆ C ∪ {ω | YObs (Fin.last n) ω ∉ Yset})).trans
    ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp hY, add_zero]))
  have hreal := ENNReal.toReal_mono (measure_ne_top P C) (hPA.trans hPC)
  rwa [ENNReal.toReal_ofReal (sub_pos.mpr hα.2).le] at hreal

private lemma cond_real_eq_div (P : Measure Ω) {B A : Set Ω} (hB : MeasurableSet B) :
    (P[|B]).real A = P.real (B ∩ A) / P.real B := by
  simp only [Measure.real_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

private lemma slice_cond_coverage_le_of_ae_injective (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {G : Fin (n + 1) → Ω → K}
    (hS : ∀ j, Measurable (S j)) (hG : ∀ j, Measurable (G j))
    (hexch : IsExchangeable (fun ω j ↦ (S j ω, G j ω)) P)
    {k : K} (h_inj : ∀ᵐ ω ∂P, G (Fin.last n) ω = k →
      ∀ i j : Fin (n + 1), G i ω = k → G j ω = k → S i ω = S j ω → i = j)
    (I : Finset (Fin n)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real (sliceEvent G k I ∩ {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) ≤
      (1 - α + 1 / ((I.card : ℝ) + 1)) * P.real (sliceEvent G k I) := by
  classical
  let E_I : Set Ω := sliceEvent G k I
  have hEI_meas : MeasurableSet E_I := measurableSet_sliceEvent hG k I
  by_cases hEI0 : P E_I = 0
  · rw [Measure.real_def, Measure.real_def, measure_mono_null inter_subset_left hEI0, hEI0]; simp
  let Q : Measure Ω := P[|E_I]
  have _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEI0
  let e₀ : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
  let embedFun : Fin (I.card + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) (fun q ↦ (e₀ q).1.castSucc)
  have hembed_inj : Function.Injective embedFun := fun a b ↦ by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> intro hab
    · rfl
    · simp only [embedFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact absurd hab.symm (Fin.castSucc_ne_last _)
    · simp only [embedFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact absurd hab (Fin.castSucc_ne_last _)
    · simp only [embedFun, Fin.lastCases_castSucc] at hab
      exact congrArg Fin.castSucc (e₀.injective (Subtype.ext (Fin.castSucc_inj.mp hab)))
  let embed : Fin (I.card + 1) ↪ Fin (n + 1) := ⟨embedFun, hembed_inj⟩
  let S_I : Ω → Fin (I.card + 1) → ℝ := fun ω j ↦ S (embed j) ω
  have hS_I_meas : Measurable S_I := Measurable.of_eval fun j ↦ hS (embed j)
  have hmem_range_iff (idx : Fin (n + 1)) :
      idx ∈ range embed ↔ idx = Fin.last n ∨ ∃ i ∈ I, idx = i.castSucc :=
    ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.lastCases (Or.inl (by simp [embed, embedFun]))
        (fun q ↦ Or.inr ⟨(e₀ q).1, (e₀ q).2, by simp [embed, embedFun]⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨Fin.last I.card, by simp [embed, embedFun, h1]⟩)
        (fun ⟨i, hi, h2⟩ ↦ ⟨(e₀.symm ⟨i, hi⟩).castSucc, by simp [embed, embedFun, h2]⟩)⟩
  have hS_I_exch : IsExchangeable S_I Q := by
    rw [isExchangeable_iff]; intro τ
    let σ : Equiv.Perm (Fin (n + 1)) := τ.viaEmbedding embed
    have hσ_embed : ∀ j, σ (embed j) = embed (τ j) := Equiv.Perm.viaEmbedding_apply τ embed
    have hσ_range (idx : Fin (n + 1)) : σ idx ∈ range embed ↔ idx ∈ range embed :=
      ⟨fun h ↦ by_contra fun hn ↦ hn ((Equiv.Perm.viaEmbedding_apply_of_notMem τ embed idx hn) ▸ h),
        fun ⟨j, hj⟩ ↦ ⟨τ j, by rw [← hj, hσ_embed]⟩⟩
    let slicePred : (Fin (n + 1) → ℝ × K) → Prop := fun z ↦
      (∀ idx ∈ range embed, (z idx).2 = k) ∧ (∀ idx ∉ range embed, (z idx).2 ≠ k)
    have hslice_iff (ω : Ω) : ω ∈ E_I ↔ slicePred (fun j ↦ (S j ω, G j ω)) := by
      refine ⟨fun hω ↦ ⟨fun idx hidx ↦ ?_, fun idx hidx ↦ ?_⟩, fun ⟨hin, hout⟩ ↦ ?_⟩
      · rcases (hmem_range_iff idx).mp hidx with rfl | ⟨i, hi, rfl⟩
        exacts [hω.2.2, hω.1 i hi]
      · induction idx using Fin.lastCases with
        | last => exact absurd ((hmem_range_iff _).mpr (Or.inl rfl)) hidx
        | cast i => exact hω.2.1 i fun hi ↦ hidx ((hmem_range_iff _).mpr (Or.inr ⟨i, hi, rfl⟩))
      · refine ⟨fun i hi ↦ hin _ ((hmem_range_iff _).mpr (Or.inr ⟨i, hi, rfl⟩)),
          fun i hi ↦ hout _ fun hm ↦ ?_, hin _ ((hmem_range_iff _).mpr (Or.inl rfl))⟩
        rcases (hmem_range_iff _).mp hm with hlast | ⟨_, hi', heq⟩
        exacts [Fin.castSucc_ne_last i hlast, hi (Fin.castSucc_inj.mp heq ▸ hi')]
    have hslice_perm (z : Fin (n + 1) → ℝ × K) : slicePred (fun idx ↦ z (σ idx)) ↔ slicePred z :=
      ⟨fun ⟨hin, hout⟩ ↦ ⟨fun idx hidx ↦ by
          simpa using hin (σ.symm idx) ((hσ_range _).mp (by simpa using hidx)),
        fun idx hidx ↦ by
          simpa using hout (σ.symm idx) (fun hm ↦ hidx (by simpa using (hσ_range _).mpr hm))⟩,
        fun ⟨hin, hout⟩ ↦ ⟨fun idx hidx ↦ hin (σ idx) ((hσ_range idx).mpr hidx),
          fun idx hidx ↦ hout (σ idx) (fun hm ↦ hidx ((hσ_range idx).mp hm))⟩⟩
    ext A hA
    rw [Measure.map_apply (measurable_comp_perm hS_I_meas τ) hA, Measure.map_apply hS_I_meas hA]
    simp only [Q, cond_apply hEI_meas]; congr 1
    let Z : Ω → Fin (n + 1) → ℝ × K := fun ω j ↦ (S j ω, G j ω)
    let E_set : Set (Fin (n + 1) → ℝ × K) := {z | slicePred z ∧ (fun j ↦ (z (embed j)).1) ∈ A}
    have hE_set : MeasurableSet E_set := by
      have h1 : {z : Fin (n + 1) → ℝ × K | slicePred z} =
          (⋂ idx ∈ (Finset.univ.filter fun idx ↦ idx ∈ range embed),
            (fun z : Fin (n + 1) → ℝ × K ↦ (z idx).2) ⁻¹' {k}) ∩
          (⋂ idx ∈ (Finset.univ.filter fun idx ↦ idx ∉ range embed),
            ((fun z : Fin (n + 1) → ℝ × K ↦ (z idx).2) ⁻¹' {k})ᶜ) := by ext z; simp [slicePred]
      exact (h1 ▸ (Finset.measurableSet_biInter _ fun idx _ ↦
          (measurable_snd.comp (measurable_pi_apply idx)) (measurableSet_singleton k)).inter
        (Finset.measurableSet_biInter _ fun idx _ ↦
          ((measurable_snd.comp (measurable_pi_apply idx))
            (measurableSet_singleton k)).compl)).inter
        (hA.preimage (Measurable.of_eval fun j ↦
          measurable_fst.comp (measurable_pi_apply (embed j))))
    have hZ_meas : Measurable Z := Measurable.of_eval fun j ↦ (hS j).prodMk (hG j)
    have hL : E_I ∩ (fun ω j ↦ S_I ω (τ j)) ⁻¹' A = (fun ω j ↦ Z ω (σ j)) ⁻¹' E_set := by
      ext ω; simp only [mem_inter_iff, mem_preimage, E_set, mem_ofPred_eq, hslice_iff]
      rw [hslice_perm (Z ω), show (fun j ↦ S_I ω (τ j)) = fun j ↦ (Z ω (σ (embed j))).1 by
        ext j; simp [S_I, Z, hσ_embed]]
    have hR : E_I ∩ S_I ⁻¹' A = Z ⁻¹' E_set := by
      ext ω; simp only [mem_inter_iff, mem_preimage, E_set, mem_ofPred_eq, hslice_iff]; rfl
    rw [hL, hR, ← Measure.map_apply (measurable_comp_perm hZ_meas σ) hE_set,
      ← Measure.map_apply hZ_meas hE_set, hexch σ]
  have hQ_inj : ∀ᵐ ω ∂Q, Function.Injective (S_I ω) := by
    filter_upwards [ae_cond_mem hEI_meas, (cond_absolutelyContinuous : Q ≪ P) h_inj] with
      ω hωEI hωinj a b hab
    have hg_emb (j) : G (embed j) ω = k := by
      rcases (hmem_range_iff (embed j)).mp ⟨j, rfl⟩ with hlast | ⟨i, hi, heq⟩
      exacts [hlast ▸ hωEI.2.2, heq ▸ hωEI.1 i hi]
    exact embed.injective (hωinj hωEI.2.2 (embed a) (embed b) (hg_emb a) (hg_emb b) hab)
  have hle_Q := measureReal_le_conformalQuantile_le_of_ae_injective hS_I_exch hS_I_meas.aemeasurable
    hQ_inj (hα.2.le.trans (by linarith [show (0 : ℝ) ≤ 1 / ((I.card : ℝ) + 1) by positivity]))
  rw [show {ω | (S_I ω (Fin.last I.card) : EReal) ≤
        conformalQuantile α (fun j : Fin I.card ↦ S_I ω j.castSucc)} =
      {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)} by
      ext ω; simp only [mem_ofPred_eq, S_I, embed, embedFun, Function.Embedding.coeFn_mk,
        Fin.lastCases_last, Fin.lastCases_castSucc, finsetConformalQuantile_def,
        ← weightedConformalQuantile_uniform_eq_conformalQuantile _ hα]; rfl,
    cond_real_eq_div P hEI_meas] at hle_Q
  exact (div_le_iff₀ (ENNReal.toReal_pos hEI0 (measure_ne_top P E_I))).mp hle_Q

section MondrianUpper

variable [DecidableEq K] (P : Measure Ω) [IsProbabilityMeasure P] (Yset : Set Y)
  {score : X → Y → ℝ} {g : X → Y → K}
  (hscore : Measurable (Function.uncurry score)) (hg : Measurable (Function.uncurry g))
  (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
  (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
  (hexch : IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
  {k : K} (h_inj : ∀ᵐ ω ∂P, g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k →
    ∀ i j : Fin (n + 1), g (XObs i ω) (YObs i ω) = k → g (XObs j ω) (YObs j ω) = k →
      score (XObs i ω) (YObs i ω) = score (XObs j ω) (YObs j ω) → i = j)

include hscore hg hXY hexch h_inj

private lemma measureReal_biUnion_sliceInter_le (ℐ : Finset (Finset (Fin n))) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real ((⋃ I ∈ ℐ, sliceEvent (fun j ω ↦ g (XObs j ω) (YObs j ω)) k I) ∩
        {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)}) ≤
      ∑ I ∈ ℐ, (1 - α + 1 / ((I.card : ℝ) + 1)) *
        P.real (sliceEvent (fun j ω ↦ g (XObs j ω) (YObs j ω)) k I) := by
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (XObs j ω) (YObs j ω)
  let G : Fin (n + 1) → Ω → K := fun j ω ↦ g (XObs j ω) (YObs j ω)
  have hS : ∀ j, Measurable (S j) := fun j ↦ hscore.comp (hXY j)
  have hG : ∀ j, Measurable (G j) := fun j ↦ hg.comp (hXY j)
  let B : Set Ω := ⋃ I ∈ ℐ, sliceEvent G k I
  let A : Set Ω := {ω | (S (Fin.last n) ω : EReal) ≤ finsetConformalQuantile
    (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
    (fun i ↦ S i.castSucc ω) (1 - α)}
  let C : Set Ω := {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
    (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)}
  have hDisj : (ℐ : Set (Finset (Fin n))).PairwiseDisjoint (sliceEvent G k) :=
    (pairwiseDisjoint_sliceEvent G k).subset (fun _ _ ↦ Finset.mem_univ _)
  refine (measureReal_mono (show B ∩ C ⊆ B ∩ A from fun _ ⟨hB, hC⟩ ↦ ⟨hB, hC.2⟩)).trans ?_
  rw [show B ∩ A = (⋃ I ∈ ℐ, sliceEvent G k I) ∩ A from rfl, biUnion_sliceInterScore_eq,
    measureReal_biUnion_finset
      (fun I₁ h₁ I₂ h₂ hne ↦ (hDisj h₁ h₂ hne).mono inter_subset_left inter_subset_left)
      fun I _ ↦ measurableSet_sliceInterScore hS hG k I hα]
  exact Finset.sum_le_sum fun I _ ↦ slice_cond_coverage_le_of_ae_injective P hS hG
    (isExchangeable_score_group hscore hg hXY hexch) h_inj I hα

/-- **Mondrian group-conditional tie-free upper bound at fixed calibration group size.** -/
theorem mondrianConformal_groupConditional_card_tieFree_upper {m : ℕ}
    (hkm : P {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k ∧
      (mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω)
        (XObs (Fin.last n) ω) (YObs (Fin.last n) ω)).card = m} ≠ 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (P[| {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k ∧
        (mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω)
          (XObs (Fin.last n) ω) (YObs (Fin.last n) ω)).card = m}]).real
        {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} ≤
      1 - α + 1 / ((m : ℝ) + 1) := by
  let G : Fin (n + 1) → Ω → K := fun j ω ↦ g (XObs j ω) (YObs j ω)
  have hG : ∀ j, Measurable (G j) := fun j ↦ hg.comp (hXY j)
  let ℐ : Finset (Finset (Fin n)) := Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = m
  let B : Set Ω := {ω | G (Fin.last n) ω = k ∧ (mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω)
    (fun i ↦ YObs i.castSucc ω) (XObs (Fin.last n) ω) (YObs (Fin.last n) ω)).card = m}
  have hB_eq : B = ⋃ I ∈ ℐ, sliceEvent G k I := by
    ext ω; simp only [B, ℐ, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hkω, hcard⟩ ↦ ⟨Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = k,
        by simpa [mondrianGroupIndices_def, G, hkω] using hcard,
        ⟨fun _ hi ↦ (Finset.mem_filter.mp hi).2, fun _ hi ↦ by simpa using hi, hkω⟩⟩,
      fun ⟨I, hcard, hω⟩ ↦ ⟨hω.2.2,
        by simpa [mondrianGroupIndices_def, G, mem_sliceEvent_filter_eq hω] using hcard⟩⟩
  have hB_meas : MeasurableSet B := hB_eq ▸
    Finset.measurableSet_biUnion _ fun I _ ↦ measurableSet_sliceEvent hG k I
  have hle := measureReal_biUnion_sliceInter_le P Yset hscore hg XObs YObs hXY hexch h_inj ℐ hα
  change P.real ((⋃ I ∈ ℐ, sliceEvent G k I) ∩ _) ≤
    ∑ I ∈ ℐ, (1 - α + 1 / ((I.card : ℝ) + 1)) * P.real (sliceEvent G k I) at hle
  rw [← hB_eq, show ∑ I ∈ ℐ, (1 - α + 1 / ((I.card : ℝ) + 1)) * P.real (sliceEvent G k I) =
      (1 - α + 1 / ((m : ℝ) + 1)) * P.real B by
    rw [hB_eq, measureReal_biUnion_finset
      ((pairwiseDisjoint_sliceEvent G k).subset fun _ _ ↦ Finset.mem_univ _)
      (fun I _ ↦ measurableSet_sliceEvent hG k I), Finset.mul_sum]
    exact Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]] at hle
  rw [cond_real_eq_div P hB_meas]
  exact (div_le_iff₀ (ENNReal.toReal_pos hkm (measure_ne_top P B))).mpr hle

/-- **Mondrian group-conditional tie-free upper bound.** Conditional on `g(X_n, Y_n) = k` of
positive probability, under exchangeability and almost-sure score distinctness within group `k`,
coverage is at most `1 - α + ∫ ω, 1 / (N_k(ω) + 1) ∂(P[| g(X_n, Y_n) = k])`. -/
theorem mondrianConformal_groupConditional_tieFree_upper
    (hk : P {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (P[| {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}]).real
        {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} ≤
      1 - α + ∫ ω, (1 : ℝ) / (((mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω)
          (fun i ↦ YObs i.castSucc ω) (XObs (Fin.last n) ω) (YObs (Fin.last n) ω)).card : ℝ) + 1)
        ∂(P[| {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}]) := by
  let G : Fin (n + 1) → Ω → K := fun j ω ↦ g (XObs j ω) (YObs j ω)
  have hG : ∀ j, Measurable (G j) := fun j ↦ hg.comp (hXY j)
  let B : Set Ω := {ω | G (Fin.last n) ω = k}
  have hB_meas : MeasurableSet B := (hG (Fin.last n)) (measurableSet_singleton k)
  let Q : Measure Ω := P[|B]
  have _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure hk
  have hPB_pos : 0 < P.real B := ENNReal.toReal_pos hk (measure_ne_top P B)
  have hQ_slice (I : Finset (Fin n)) : Q.real (sliceEvent G k I) =
      P.real (sliceEvent G k I) / P.real B := by
    rw [cond_real_eq_div P hB_meas,
      inter_eq_self_of_subset_right (show sliceEvent G k I ⊆ B from fun _ h ↦ h.2.2)]
  have hP_B : P.real B = ∑ I : Finset (Fin n), P.real (sliceEvent G k I) := by
    rw [show B = ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), sliceEvent G k I from
        (biUnion_sliceEvent G k).symm,
      measureReal_biUnion_finset (pairwiseDisjoint_sliceEvent G k)
        fun I _ ↦ measurableSet_sliceEvent hG k I]
  have hQ_C_le : Q.real {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} ≤
      (1 - α) + ∑ I : Finset (Fin n), (1 / ((I.card : ℝ) + 1)) * Q.real (sliceEvent G k I) := by
    rw [cond_real_eq_div P hB_meas, div_le_iff₀ hPB_pos]
    have hle := measureReal_biUnion_sliceInter_le P Yset hscore hg XObs YObs hXY hexch h_inj
      Finset.univ hα
    change P.real ((⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), sliceEvent G k I) ∩ _) ≤
      ∑ I : Finset (Fin n), (1 - α + 1 / ((I.card : ℝ) + 1)) * P.real (sliceEvent G k I) at hle
    rw [biUnion_sliceEvent G k] at hle; refine hle.trans_eq ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← hP_B]
    rw [Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [hQ_slice I, mul_div_assoc', div_mul_cancel₀ _ hPB_pos.ne']
  have hint_eq : ∫ ω, (1 : ℝ) / (((mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω)
        (fun i ↦ YObs i.castSucc ω) (XObs (Fin.last n) ω) (YObs (Fin.last n) ω)).card : ℝ) + 1)
        ∂Q = ∑ I : Finset (Fin n), (1 / ((I.card : ℝ) + 1)) * Q.real (sliceEvent G k I) := by
    have hae_eq : (fun ω ↦ (1 : ℝ) / (((mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω)
          (fun i ↦ YObs i.castSucc ω) (XObs (Fin.last n) ω) (YObs (Fin.last n) ω)).card : ℝ) + 1))
        =ᵐ[Q] fun ω ↦ ∑ I : Finset (Fin n),
          (sliceEvent G k I).indicator (fun _ ↦ (1 : ℝ) / ((I.card : ℝ) + 1)) ω := by
      filter_upwards [ae_cond_mem hB_meas] with ω hωB
      let I₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = k
      have hωI₀ : ω ∈ sliceEvent G k I₀ :=
        ⟨fun _ hi ↦ (Finset.mem_filter.mp hi).2, fun _ hi ↦ by simpa [I₀] using hi, hωB⟩
      rw [Finset.sum_eq_single I₀
        (fun I _ hne ↦ indicator_of_notMem (fun hωI ↦ disjoint_left.mp
          ((pairwiseDisjoint_sliceEvent G k) (Finset.mem_univ I) (Finset.mem_univ I₀) hne)
          hωI hωI₀) _)
        (fun hnot ↦ absurd (Finset.mem_univ I₀) hnot), indicator_of_mem hωI₀,
        show mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω)
          (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = I₀ by
        ext i; simp only [mem_mondrianGroupIndices_iff, I₀, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact show G i.castSucc ω = G (Fin.last n) ω ↔ G i.castSucc ω = k by rw [hωB]]
    rw [integral_congr_ae hae_eq,
      integral_finsetSum _ fun I _ ↦
        (integrable_const _).indicator (measurableSet_sliceEvent hG k I)]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [integral_indicator_const _ (measurableSet_sliceEvent hG k I), smul_eq_mul, mul_comm]
  linarith

end MondrianUpper

end MondrianConformal

/-! ### Section 5: Concrete Non-Degenerate and Sharpness Witnesses -/

section Witnesses

/-- **Split conformal tie-overcoverage and randomized tie-breaking sharpness witness.** -/
private theorem exists_splitConformal_tieOvercoverage_and_tieBreak_witness :
    (∃ (s : ℝ → ℝ → ℝ) (Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ),
      Measurable (Function.uncurry s) ∧ Measurable Z ∧ IsExchangeable Z (unitCubeMeasure (Fin 3)) ∧
      (∀ᵐ ω ∂unitCubeMeasure (Fin 3),
        Function.Injective (fun i : Fin 3 ↦ s (Z ω i).fst (Z ω i).snd)) ∧
      (1 / 2 : ℝ) ≤ (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).snd ∈
        splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).fst (1 / 2)} ∧
      (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).snd ∈ splitConformalSet s
        (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).fst (1 / 2)} ≤ (5 / 6 : ℝ)) ∧
    (∃ (s : ℝ → ℝ → ℝ) (Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ),
      Measurable (Function.uncurry s) ∧ Measurable Z ∧ IsExchangeable Z (unitCubeMeasure (Fin 3)) ∧
      (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).snd ∈ splitConformalSet s
        (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).fst (1 / 2)} = 1 ∧
      (5 / 6 : ℝ) < (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).snd ∈ splitConformalSet s
        (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).fst (1 / 2)} ∧
      (1 / 2 : ℝ) ≤ ((unitCubeMeasure (Fin 3)).prod (unitCubeMeasure (Fin 3))).real {p |
        (Z p.fst (Fin.last 2)).snd ∈ lexTieBreakSplitConformalSet s
          (fun i : Fin 2 ↦ Z p.fst i.castSucc) (fun i : Fin 2 ↦ p.snd i.castSucc)
          (Z p.fst (Fin.last 2)).fst (p.snd (Fin.last 2)) (1 / 2)} ∧
      ((unitCubeMeasure (Fin 3)).prod (unitCubeMeasure (Fin 3))).real {p |
        (Z p.fst (Fin.last 2)).snd ∈ lexTieBreakSplitConformalSet s
          (fun i : Fin 2 ↦ Z p.fst i.castSucc) (fun i : Fin 2 ↦ p.snd i.castSucc)
          (Z p.fst (Fin.last 2)).fst (p.snd (Fin.last 2)) (1 / 2)} ≤
        (5 / 6 : ℝ)) := by
  obtain ⟨s₁, Z₁, hs₁, hZ₁, hZ₁_m, hinj₁, hlo₁, hhi₁⟩ := exists_splitConformalSet_unitCube_witness
  obtain ⟨s₂, Z₂, hs₂, hZ₂, hZ₂_m, hprob1, hgt⟩ :=
    exists_splitConformalSet_ties_overcoverage_witness
  have hsand := randomizedTieBreak_prod_unitCube_coverage_sandwich hZ₂ hZ₂_m.aemeasurable hs₂
    (α := 1 / 2) (by constructor <;> norm_num)
  exact ⟨⟨s₁, Z₁, hs₁, hZ₁_m, hZ₁, hinj₁, hlo₁, hhi₁⟩,
    ⟨s₂, Z₂, hs₂, hZ₂_m, hZ₂, hprob1, hgt, le_trans (by norm_num) hsand.1,
      hsand.2.trans (by norm_num)⟩⟩

/-- **Non-exchangeable weighted conformal witness with strictly positive total-variation gap.** -/
private theorem exists_weightedConformal_posTvGap_witness :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
      (S : Fin 2 → Fin 2 → ℝ) (w : Fin 1 → ℝ) (α : ℝ),
      α ∈ Ioo (0 : ℝ) 1 ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ (∀ j, Measurable (S j)) ∧
      0 < ∑ i : Fin 1, conformalNormWeight w i *
        probTvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) ∧
      P.real {ω | (S (Fin.last 1) ω : EReal) ≤ weightedConformalQuantile (conformalNormWeight w)
        (conformalTestWeight w) (fun i ↦ S i.castSucc ω) (1 - α)} < 1 - α ∧
      1 - α - ∑ i : Fin 1, conformalNormWeight w i *
          probTvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) ≤
        P.real {ω | (S (Fin.last 1) ω : EReal) ≤ weightedConformalQuantile (conformalNormWeight w)
          (conformalTestWeight w) (fun i ↦ S i.castSucc ω) (1 - α)} := by
  let P : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let S : Fin 2 → Fin 2 → ℝ := fun j ω ↦ if j = 0 then (ω : ℝ) else (ω : ℝ) + 2
  let w : Fin 1 → ℝ := fun _ ↦ 1
  have hS_meas : ∀ j, Measurable (S j) := fun _ ↦ measurable_of_finite _
  have hw0 : ∀ i : Fin 1, (0 : ℝ) ≤ w i := fun _ ↦ zero_le_one
  have hw1 : ∀ i : Fin 1, w i ≤ (1 : ℝ) := fun _ ↦ le_rfl
  let A : Set (Fin 2 → ℝ) := {r | r 0 < 2}
  have hA : MeasurableSet A := measurableSet_lt (measurable_pi_apply 0) measurable_const
  have _ := isProbabilityMeasure_jointScoreLaw P hS_meas
  have _ := isProbabilityMeasure_swappedJointScoreLaw P hS_meas 0
  have htv_ge : (1 : ℝ) ≤ probTvDist (jointScoreLaw P S) (swappedJointScoreLaw P S 0) := by
    have h := abs_measureReal_sub_le_probTvDist (jointScoreLaw P S) (swappedJointScoreLaw P S 0) hA
    rw [show (jointScoreLaw P S).real A = 1 by
        rw [jointScoreLaw_def, map_measureReal_apply (Measurable.of_eval hS_meas) hA,
          show (fun ω j ↦ S j ω) ⁻¹' A = univ by ext ω; fin_cases ω <;> simp [A, S], probReal_univ],
      show (swappedJointScoreLaw P S 0).real A = 0 by
        rw [swappedJointScoreLaw_def,
          map_measureReal_apply (Measurable.of_eval fun j ↦ hS_meas _) hA,
          show (fun ω j ↦ S (Equiv.swap (0 : Fin 1).castSucc (Fin.last 1) j) ω) ⁻¹' A = ∅ by
            ext ω; fin_cases ω <;> simp [A, S], measureReal_empty]] at h
    simpa using h
  have hw_val : conformalNormWeight w 0 = 1 / 2 := by
    simp [w, conformalNormWeight_const_one]; norm_num
  have hcov0 : P.real {ω | (S (Fin.last 1) ω : EReal) ≤ weightedConformalQuantile
      (conformalNormWeight w) (conformalTestWeight w) (fun i ↦ S i.castSucc ω) (1 - 1 / 2)} =
        0 := by
    rw [show {ω | (S (Fin.last 1) ω : EReal) ≤ weightedConformalQuantile (conformalNormWeight w)
          (conformalTestWeight w) (fun i ↦ S i.castSucc ω) (1 - 1 / 2)} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [weightedConformalQuantile_fin_one (by norm_num) (by rw [hw_val]; norm_num),
        EReal.coe_le_coe_iff]; fin_cases ω <;> simp [S], measureReal_empty]
  exact ⟨P, hP_prob, S, w, 1 / 2, by constructor <;> norm_num, hw0, hw1, hS_meas,
    by rw [Fin.sum_univ_one, hw_val]; linarith, by rw [hcov0]; norm_num,
    weightedConformal_nonexchangeable_gap_of_weights P (α := 1 / 2)
      (by constructor <;> norm_num) hw0 hw1 hS_meas⟩

private lemma unitCubeMeasure_last_coord_eq (T : Set ℝ) :
    unitCubeMeasure (Fin 3) {ω : Fin 3 → ℝ | ω (Fin.last 2) ∈ T} = volume (T ∩ Icc (0 : ℝ) 1) := by
  let s : Fin 3 → Set ℝ := fun i ↦ if i = Fin.last 2 then T else univ
  rw [show {ω : Fin 3 → ℝ | ω (Fin.last 2) ∈ T} = univ.pi s by
      ext ω; simp only [mem_ofPred_eq, mem_univ_pi, s]
      exact ⟨fun h i ↦ by split_ifs with hi <;> [simpa [hi] using h; trivial],
        fun h ↦ by simpa using h (Fin.last 2)⟩,
    unitCubeMeasure_univ_pi, Fin.prod_univ_three, show s 0 ∩ Icc (0 : ℝ) 1 = Icc 0 1 by simp [s],
    show s 1 ∩ Icc (0 : ℝ) 1 = Icc 0 1 by simp [s], show s 2 = T by simp [s], Real.volume_Icc]
  norm_num

/-- **Mondrian two-group witness with distinct group score distributions.** -/
private theorem exists_mondrianConformal_twoGroup_witness :
    ∃ (score : ℝ → ℝ → ℝ) (g : ℝ → ℝ → Bool) (XObs YObs : Fin 3 → (Fin 3 → ℝ) → ℝ),
      Measurable (Function.uncurry score) ∧ Measurable (Function.uncurry g) ∧
      (∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω))) ∧
      IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) (unitCubeMeasure (Fin 3)) ∧
      (∀ b : Bool, unitCubeMeasure (Fin 3)
        {ω | g (XObs (Fin.last 2) ω) (YObs (Fin.last 2) ω) = b} ≠ 0) ∧
      (∀ ω j, g (XObs j ω) (YObs j ω) = true → score (XObs j ω) (YObs j ω) < 1 / 2) ∧
      (∀ ω j, g (XObs j ω) (YObs j ω) = false → (21 / 2 : ℝ) ≤ score (XObs j ω) (YObs j ω)) ∧
      (∀ b : Bool, (1 / 2 : ℝ) ≤ ((unitCubeMeasure (Fin 3))[|
          {ω | g (XObs (Fin.last 2) ω) (YObs (Fin.last 2) ω) = b}]).real
        {ω | YObs (Fin.last 2) ω ∈ mondrianConformalSet univ score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) (1 / 2)
          (XObs (Fin.last 2) ω)}) := by
  let score : ℝ → ℝ → ℝ := fun _ y ↦ y; let g : ℝ → ℝ → Bool := fun x _ ↦ decide (x < 1 / 2)
  let f : ℝ → ℝ × ℝ := fun t ↦ (t, if t < 1 / 2 then t else 10 + t)
  let XObs : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ (f (ω j)).fst
  let YObs : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ (f (ω j)).snd
  have hscore : Measurable (Function.uncurry score) := measurable_snd
  have hg : Measurable (Function.uncurry g) := by
    rw [show Function.uncurry g = fun p : ℝ × ℝ ↦ if p.fst < 1 / 2 then true else false by
      ext p; by_cases h : p.fst < 1 / 2 <;> simp [Function.uncurry, g]]
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const
  have hf : Measurable f := measurable_id.prodMk (Measurable.ite
    (measurableSet_lt measurable_id measurable_const) measurable_id
    (measurable_const.add measurable_id))
  have hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)) :=
    fun j ↦ hf.comp (measurable_pi_apply j)
  have hexch := (isExchangeable_id_unitCubeMeasure (Fin 3)).comp_post measurable_id.aemeasurable hf
  have hpos (b : Bool) : unitCubeMeasure (Fin 3)
      {ω | g (XObs (Fin.last 2) ω) (YObs (Fin.last 2) ω) = b} ≠ 0 := by
    cases b
    · rw [show {ω : Fin 3 → ℝ | g (XObs (Fin.last 2) ω) (YObs (Fin.last 2) ω) = false} =
          {ω : Fin 3 → ℝ | ω (Fin.last 2) ∈ Ici (1 / 2 : ℝ)} by ext ω; simp [g, XObs, f],
        unitCubeMeasure_last_coord_eq, show Ici (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 by
          ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
        Real.volume_Icc]; norm_num
    · rw [show {ω : Fin 3 → ℝ | g (XObs (Fin.last 2) ω) (YObs (Fin.last 2) ω) = true} =
          {ω : Fin 3 → ℝ | ω (Fin.last 2) ∈ Iio (1 / 2 : ℝ)} by ext ω; simp [g, XObs, f],
        unitCubeMeasure_last_coord_eq, show Iio (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 / 2) by
          ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩,
        Real.volume_Ico]; norm_num
  refine ⟨score, g, XObs, YObs, hscore, hg, hXY, hexch, hpos,
    fun ω j h ↦ by
      simp only [g, XObs, f, decide_eq_true_eq] at h; simp only [score, YObs,
        f]; split_ifs; exact h,
    fun ω j h ↦ by
      simp only [g, XObs, f, decide_eq_false_iff_not] at h
      simp only [score, YObs, f, h, ite_false]; linarith [not_lt.mp h],
    fun b ↦ le_trans (by norm_num) (_root_.Statistics.mondrian_conformal_coverage_real_ge
      (unitCubeMeasure (Fin 3)) univ hscore hg XObs YObs hXY hexch
      (Filter.Eventually.of_forall fun _ ↦ trivial) (hpos b) (α := 1 / 2)
      (by constructor <;> norm_num))⟩

end Witnesses

end PaperLib.Statistics.Conformal.FiniteSample
