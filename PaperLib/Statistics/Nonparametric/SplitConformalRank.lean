/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Order-Statistic Representation and Exact Tie-Free Split Conformal Coverage

Finite-sample rank arithmetic, order-statistic quantile representation, exact tie-free marginal
coverage, atomless independent-score bridges, and studentized residual prediction intervals for
split conformal prediction, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Statistics.splitConformalRank`: integer conformal rank $\lceil (n + 1)(1 - \alpha) \rceil_+$ for
  calibration sample size $n$ and miscoverage level $\alpha$.
* `Statistics.splitConformalQuantile`, `Statistics.splitConformalQuantileReal`: extended-real
  split conformal empirical quantile at level $1 - \alpha$ under uniform weights $1 / (n + 1)$ and
  its real-valued projection.
* `Statistics.studentizedResidualScore`, `Statistics.studentizedConformalInterval`: normalized
  residual nonconformity score $|y - \mu(x)| / \sigma(x)$ and symmetric calibrated prediction
  interval $[\mu(x) - q \sigma(x), \mu(x) + q \sigma(x)]$.

## Main results

* `Statistics.splitConformalRank_pos`, `Statistics.one_le_splitConformalRank`,
  `Statistics.splitConformalRank_le_succ`, `Statistics.splitConformalRank_le_iff`,
  `Statistics.one_sub_le_splitConformalRank_div`,
  `Statistics.splitConformalRank_div_lt_one_sub_add_inv`,
  `Statistics.splitConformalRank_div_le_one_sub_add_inv`,
  `Statistics.splitConformalRank_div_mem_Ico`: rank bounds and enclosure of
  $\lceil (n + 1)(1 - \alpha) \rceil_+ / (n + 1)$ inside $[1 - \alpha, 1 - \alpha + 1 / (n + 1))$.
* `Statistics.splitConformalQuantile_eq_top_of_gt`, `Statistics.coe_splitConformalQuantileReal`,
  `Statistics.splitConformalQuantileReal_eq_orderStatistic`,
  `Statistics.splitConformalQuantile_eq_coe_orderStatistic`: $+\infty$ regime and exact
  identification with `TauCeti.orderStatistic` when $(n + 1)(1 - \alpha) \le n$.
* `Statistics.split_conformal_coverage_ge_rank`,
  `Statistics.split_conformal_coverage_eq_of_injective_ae`,
  `Statistics.split_conformal_coverage_mem_Ico_of_injective_ae`,
  `Statistics.split_conformal_coverage_le_add_inv`: sharp discrete rank lower bound and exact
  tie-free coverage law for exchangeable scores.
* `Statistics.split_conformal_orderStatistic_coverage_ge_rank`,
  `Statistics.split_conformal_orderStatistic_coverage_ge`,
  `Statistics.split_conformal_orderStatistic_coverage_eq_of_injective_ae`,
  `Statistics.split_conformal_orderStatistic_coverage_mem_Ico_of_injective_ae`,
  `Statistics.split_conformal_orderStatistic_coverage_le_add_inv`: finite order-statistic
  threshold coverage corollaries.
* `Statistics.swappedJointScoreLaw_eq_of_iIndepFun_map_eq`,
  `Statistics.ae_injective_of_iIndepFun_nullSingletonClass`: calibration-test swap invariance and
  almost-sure pairwise distinctness for independent atomless scores.
* `Statistics.conformalPredictionSetReal_studentizedResidualScore`,
  `Statistics.exists_tied_scores_split_conformal_overcoverage`: closed-interval identification for
  positive scale functions and tied-score overcoverage sharpness witness.

## References

* V. Vovk, A. Gammerman, and G. Shafer, *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, Cham, 2022, `doi:10.1007/978-3-031-06649-8`.
* J. Lei, M. G'Sell, A. Rinaldo, R. J. Tibshirani, and L. Wasserman, *Distribution-Free Predictive
  Inference for Regression*, Journal of the American Statistical Association **113** (2018),
  no. 523, 1094–1111, `doi:10.1080/01621459.2017.1307116`.
* Y. Romano, E. Patterson, and E. Candès, *Conformalized Quantile Regression*, Advances in Neural
  Information Processing Systems **32** (2019), 3543–3553.
* A. N. Angelopoulos, R. F. Barber, and S. Bates, *Theoretical Foundations of Conformal
  Prediction*, `arXiv:2411.11824` (2024).

## Tags

conformal prediction, split conformal prediction, order statistics, exchangeability,
studentized residuals, finite-sample coverage
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Statistics

/-! ### Integer Conformal Rank Arithmetic -/

/-- Integer conformal rank $\lceil (n + 1)(1 - \alpha) \rceil_+$ for calibration sample size $n$
and miscoverage level $\alpha$. -/
@[expose] noncomputable def splitConformalRank (n : ℕ) (α : ℝ) : ℕ :=
  ⌈((n : ℝ) + 1) * (1 - α)⌉₊

/-- Definitional expansion of `Statistics.splitConformalRank`. -/
theorem splitConformalRank_def (n : ℕ) (α : ℝ) :
    splitConformalRank n α = ⌈((n : ℝ) + 1) * (1 - α)⌉₊ := rfl

/-- When $\alpha < 1$, `splitConformalRank n α` is strictly positive. -/
theorem splitConformalRank_pos {n : ℕ} {α : ℝ} (hα1 : α < 1) :
    0 < splitConformalRank n α := by
  rw [splitConformalRank_def, Nat.ceil_pos]
  exact mul_pos (by positivity) (sub_pos.mpr hα1)

/-- When $\alpha < 1$, `splitConformalRank n α` is at least $1$. -/
theorem one_le_splitConformalRank {n : ℕ} {α : ℝ} (hα1 : α < 1) :
    1 ≤ splitConformalRank n α :=
  splitConformalRank_pos hα1

/-- When $\alpha \ge 0$, `splitConformalRank n α` is at most $n + 1$. -/
theorem splitConformalRank_le_succ {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) :
    splitConformalRank n α ≤ n + 1 := by
  rw [splitConformalRank_def]
  exact Nat.ceil_le.mpr (by push_cast; nlinarith)

/-- `splitConformalRank n α` lies within $\{0, \dots, n\}$ iff $(n + 1)(1 - \alpha) \le n$. -/
theorem splitConformalRank_le_iff {n : ℕ} {α : ℝ} :
    splitConformalRank n α ≤ n ↔ ((n : ℝ) + 1) * (1 - α) ≤ n := by
  rw [splitConformalRank_def, Nat.ceil_le]

/-- Normalized conformal rank $\lceil (n + 1)(1 - \alpha) \rceil_+ / (n + 1)$ is at least
$1 - \alpha$. -/
theorem one_sub_le_splitConformalRank_div (n : ℕ) (α : ℝ) :
    1 - α ≤ (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hn1, mul_comm, splitConformalRank_def]
  exact Nat.le_ceil _

/-- When $\alpha < 1$, normalized conformal rank is strictly below $1 - \alpha + 1 / (n + 1)$. -/
theorem splitConformalRank_div_lt_one_sub_add_inv {n : ℕ} {α : ℝ} (hα1 : α < 1) :
    (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) < 1 - α + 1 / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnonneg : 0 ≤ ((n : ℝ) + 1) * (1 - α) := mul_nonneg hn1.le (sub_nonneg.mpr hα1.le)
  have hlt : (splitConformalRank n α : ℝ) < ((n : ℝ) + 1) * (1 - α) + 1 := by
    rw [splitConformalRank_def]
    exact Nat.ceil_lt_add_one hnonneg
  calc (splitConformalRank n α : ℝ) / ((n : ℝ) + 1)
      < (((n : ℝ) + 1) * (1 - α) + 1) / ((n : ℝ) + 1) := div_lt_div_of_pos_right hlt hn1
    _ = 1 - α + 1 / ((n : ℝ) + 1) := by rw [add_div, mul_div_cancel_left₀ _ hn1.ne']

/-- Weak upper bound $\lceil (n + 1)(1 - \alpha) \rceil_+ / (n + 1) \le 1 - \alpha + 1 / (n + 1)$
when $\alpha < 1$. -/
theorem splitConformalRank_div_le_one_sub_add_inv {n : ℕ} {α : ℝ} (hα1 : α < 1) :
    (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  (splitConformalRank_div_lt_one_sub_add_inv hα1).le

/-- When $\alpha < 1$, normalized conformal rank lies in
$[1 - \alpha, 1 - \alpha + 1 / (n + 1))$. -/
theorem splitConformalRank_div_mem_Ico {n : ℕ} {α : ℝ} (hα1 : α < 1) :
    (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) ∈
      Set.Ico (1 - α) (1 - α + 1 / ((n : ℝ) + 1)) :=
  ⟨one_sub_le_splitConformalRank_div n α, splitConformalRank_div_lt_one_sub_add_inv hα1⟩

/-! ### Split Conformal Quantile and Order-Statistic Bridge -/

section SplitQuantile
variable {n : ℕ}

/-- Extended-real split conformal quantile at miscoverage level $\alpha$, defined via uniform
weights $1 / (n + 1)$ at quantile level $1 - \alpha$. -/
@[expose] noncomputable def splitConformalQuantile (s : Fin n → ℝ) (α : ℝ) : EReal :=
  weightedConformalQuantile (conformalNormWeight fun _ : Fin n ↦ 1)
    (conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α)

/-- Definitional expansion of `Statistics.splitConformalQuantile`. -/
theorem splitConformalQuantile_def (s : Fin n → ℝ) (α : ℝ) :
    splitConformalQuantile s α =
      weightedConformalQuantile (conformalNormWeight fun _ : Fin n ↦ 1)
        (conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α) := rfl

/-- Real-valued projection of the split conformal quantile at miscoverage level $\alpha$. -/
@[expose] noncomputable def splitConformalQuantileReal (s : Fin n → ℝ) (α : ℝ) : ℝ :=
  weightedConformalQuantileReal (conformalNormWeight fun _ : Fin n ↦ 1)
    (conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α)

/-- Definitional expansion of `Statistics.splitConformalQuantileReal`. -/
theorem splitConformalQuantileReal_def (s : Fin n → ℝ) (α : ℝ) :
    splitConformalQuantileReal s α =
      weightedConformalQuantileReal (conformalNormWeight fun _ : Fin n ↦ 1)
        (conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α) := rfl

private lemma split_calib_weight_nonneg :
    ∀ i : Fin n, 0 ≤ conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i :=
  conformalNormWeight_nonneg fun _ ↦ zero_le_one

private lemma sum_split_calib_weight :
    ∑ i : Fin n, conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i = (n : ℝ) / ((n : ℝ) + 1) := by
  simp [div_eq_mul_inv]

private lemma sum_filter_split_calib_weight (A : Finset (Fin n)) :
    ∑ i ∈ A, conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i =
      (A.card : ℝ) / ((n : ℝ) + 1) := by
  simp [div_eq_mul_inv]

private lemma one_sub_le_sum_split_calib_weight {α : ℝ}
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) :
    1 - α ≤ ∑ i : Fin n, conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rwa [sum_split_calib_weight, le_div_iff₀ hn1, mul_comm]

/-- When $(n + 1)(1 - \alpha) > n$, the split conformal quantile equals $\top = +\infty$. -/
theorem splitConformalQuantile_eq_top_of_gt (s : Fin n → ℝ) {α : ℝ}
    (hgt : (n : ℝ) < ((n : ℝ) + 1) * (1 - α)) :
    splitConformalQuantile s α = ⊤ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [splitConformalQuantile_def]
  refine weightedConformalQuantile_eq_top_of_gt split_calib_weight_nonneg ?_
  rwa [sum_split_calib_weight, div_lt_iff₀ hn1, mul_comm]

/-- Coercing `splitConformalQuantileReal` to `EReal` recovers `splitConformalQuantile` whenever
$\alpha < 1$ and $(n + 1)(1 - \alpha) \le n$. -/
theorem coe_splitConformalQuantileReal (s : Fin n → ℝ) {α : ℝ} (hα1 : α < 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) :
    (splitConformalQuantileReal s α : EReal) = splitConformalQuantile s α := by
  rw [splitConformalQuantileReal_def, splitConformalQuantile_def]
  exact coe_weightedConformalQuantileReal split_calib_weight_nonneg _ s
    (sub_pos.mpr hα1) (one_sub_le_sum_split_calib_weight hle)

/-- When $\alpha < 1$ and $(n + 1)(1 - \alpha) \le n$, `splitConformalQuantileReal s α` coincides
with the $0$-indexed $(\lceil (n + 1)(1 - \alpha) \rceil_+ - 1)$-th order statistic of $s$. -/
theorem splitConformalQuantileReal_eq_orderStatistic (s : Fin n → ℝ) {α : ℝ} (hα1 : α < 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) :
    splitConformalQuantileReal s α =
      TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα1)
          (splitConformalRank_le_iff.mpr hle)⟩ s := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk1 : 1 ≤ splitConformalRank n α := one_le_splitConformalRank hα1
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [splitConformalQuantileReal_def,
    weightedConformalQuantileReal_le_iff split_calib_weight_nonneg _ s (sub_pos.mpr hα1)
      (one_sub_le_sum_split_calib_weight hle),
    sum_filter_split_calib_weight, TauCeti.orderStatistic_le_iff, le_div_iff₀ hn1, mul_comm,
    ← Nat.ceil_le, ← splitConformalRank_def]
  dsimp only
  omega

/-- Extended-real bridge from `splitConformalQuantile` to `TauCeti.orderStatistic` when
$\alpha < 1$ and $(n + 1)(1 - \alpha) \le n$. -/
theorem splitConformalQuantile_eq_coe_orderStatistic (s : Fin n → ℝ) {α : ℝ} (hα1 : α < 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) :
    splitConformalQuantile s α =
      (↑(TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα1)
          (splitConformalRank_le_iff.mpr hle)⟩ s) : EReal) := by
  rw [← coe_splitConformalQuantileReal s hα1 hle,
    splitConformalQuantileReal_eq_orderStatistic s hα1 hle]

end SplitQuantile

/-! ### Sharp Rank Lower Bound and Exact Tie-Free Split Conformal Coverage -/

section RankCoverage
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma swap_le_splitConformalQuantile_iff_le_orderStatistic {α : ℝ} (hα1 : α < 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) (r : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (r j : EReal) ≤ splitConformalQuantile
        (fun m : Fin n ↦ r (Equiv.swap j (Fin.last n) m.castSucc)) α ↔
      r j ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.lt_succ_of_lt (Nat.sub_one_lt_of_le (splitConformalRank_pos hα1)
          (splitConformalRank_le_iff.mpr hle))⟩ r := by
  let σ := Equiv.swap j (Fin.last n)
  let r' : Fin n → ℝ := fun m ↦ r (σ m.castSucc)
  let idx_n : Fin n := ⟨splitConformalRank n α - 1,
    Nat.sub_one_lt_of_le (splitConformalRank_pos hα1) (splitConformalRank_le_iff.mpr hle)⟩
  let idx_succ : Fin (n + 1) := ⟨splitConformalRank n α - 1, Nat.lt_succ_of_lt idx_n.isLt⟩
  rw [splitConformalQuantile_eq_coe_orderStatistic r' hα1 hle, EReal.coe_le_coe_iff]
  change r j ≤ TauCeti.orderStatistic idx_n r' ↔ r j ≤ TauCeti.orderStatistic idx_succ r
  refine ⟨fun hle_q ↦ ?_, fun hrj ↦ ?_⟩
  · by_contra hgt
    have hlt_full : (idx_succ : ℕ) < (Finset.univ.filter fun i ↦ r i < r j).card :=
      (TauCeti.orderStatistic_lt_iff idx_succ r (r j)).mp (not_le.mp hgt)
    have hcard_lt : (Finset.univ.filter fun i ↦ r i < r j).card =
        (Finset.univ.filter fun m ↦ r' m < r j).card := by
      simp only [Finset.card_filter]
      rw [← Equiv.sum_comp σ (fun i ↦ if r i < r j then 1 else 0), Fin.sum_univ_castSucc]
      simp [σ, r']
    have hlt_sub : TauCeti.orderStatistic idx_n r' < r j :=
      (TauCeti.orderStatistic_lt_iff idx_n r' (r j)).mpr
        (by simpa [idx_n, idx_succ, hcard_lt] using hlt_full)
    linarith
  · by_contra hgt
    let t := TauCeti.orderStatistic idx_n r'
    have ht_lt : t < r j := not_le.mp hgt
    have hle_sub : (idx_n : ℕ) < (Finset.univ.filter fun m ↦ r' m ≤ t).card :=
      (TauCeti.orderStatistic_le_iff idx_n r' t).mp le_rfl
    have hnot_full : ¬ ((idx_succ : ℕ) < (Finset.univ.filter fun i ↦ r i ≤ t).card) :=
      mt (TauCeti.orderStatistic_le_iff idx_succ r t).mpr (not_le_of_gt (ht_lt.trans_le hrj))
    have hcard_le : (Finset.univ.filter fun i ↦ r i ≤ t).card =
        (Finset.univ.filter fun m ↦ r' m ≤ t).card + (if r j ≤ t then 1 else 0) := by
      simp only [Finset.card_filter]
      rw [← Equiv.sum_comp σ (fun i ↦ if r i ≤ t then 1 else 0), Fin.sum_univ_castSucc]
      simp [σ, r']
    omega

private def splitCoverageSet (n : ℕ) (α : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {r | (r (Fin.last n) : EReal) ≤ splitConformalQuantile (fun m ↦ r m.castSucc) α}

private def coordSwapMap (j : Fin (n + 1)) (r : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun m ↦ r (Equiv.swap j (Fin.last n) m)

private lemma sum_coordSwap_indicator_eq_succ_of_gt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hk_gt : ¬ splitConformalRank n α ≤ n) (r : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1),
        ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator
          (1 : (Fin (n + 1) → ℝ) → ℝ) r =
      (splitConformalRank n α : ℝ) := by
  have hgt : (n : ℝ) < ((n : ℝ) + 1) * (1 - α) :=
    not_le.mp (mt splitConformalRank_le_iff.mpr hk_gt)
  have hk_eq : splitConformalRank n α = n + 1 :=
    le_antisymm (splitConformalRank_le_succ hα.1.le) (by omega)
  have hall : ∀ j : Fin (n + 1),
      ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator
        (1 : (Fin (n + 1) → ℝ) → ℝ) r = 1 := fun j ↦
    Set.indicator_of_mem
      (by simp [splitCoverageSet, splitConformalQuantile_eq_top_of_gt _ hgt]) _
  simp [hk_eq, hall]

private lemma card_le_orderStatistic_ge_rank {α : ℝ} (hα1 : α < 1)
    (hk_le : splitConformalRank n α ≤ n) (r : Fin (n + 1) → ℝ) :
    let idx : Fin (n + 1) := ⟨splitConformalRank n α - 1,
      Nat.lt_succ_of_lt (Nat.sub_one_lt_of_le (splitConformalRank_pos hα1) hk_le)⟩
    splitConformalRank n α ≤
      (Finset.univ.filter fun j ↦ r j ≤ TauCeti.orderStatistic idx r).card := by
  intro idx
  have hlt : (idx : ℕ) <
      (Finset.univ.filter fun j ↦ r j ≤ TauCeti.orderStatistic idx r).card :=
    (TauCeti.orderStatistic_le_iff idx r (TauCeti.orderStatistic idx r)).mp le_rfl
  have hk1 : 1 ≤ splitConformalRank n α := one_le_splitConformalRank hα1
  change splitConformalRank n α - 1 < _ at hlt
  omega

private lemma measurable_coordSwapMap (j : Fin (n + 1)) : Measurable (coordSwapMap j) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma deterministic_split_rank_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (r : Fin (n + 1) → ℝ) :
    (splitConformalRank n α : ℝ) ≤
      ∑ j : Fin (n + 1),
        ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator 1 r := by
  by_cases hk_le : splitConformalRank n α ≤ n
  · have hle : ((n : ℝ) + 1) * (1 - α) ≤ n := splitConformalRank_le_iff.mp hk_le
    let idx_succ : Fin (n + 1) := ⟨splitConformalRank n α - 1,
      Nat.lt_succ_of_lt (Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2) hk_le)⟩
    let M := TauCeti.orderStatistic idx_succ r
    calc (splitConformalRank n α : ℝ)
        ≤ ((Finset.univ.filter fun j ↦ r j ≤ M).card : ℝ) :=
          Nat.cast_le.mpr (card_le_orderStatistic_ge_rank hα.2 hk_le r)
      _ = ∑ j : Fin (n + 1), if r j ≤ M then (1 : ℝ) else 0 := by
          simp [Finset.sum_boole]
      _ ≤ ∑ j : Fin (n + 1),
            ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator 1 r := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hrj
          · have hmem : r ∈ (coordSwapMap j) ⁻¹' splitCoverageSet n α := by
              simpa [coordSwapMap, splitCoverageSet] using
                (swap_le_splitConformalQuantile_iff_le_orderStatistic hα.2 hle r j).mpr hrj
            simp [Set.indicator_of_mem hmem]
          · exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  · exact (sum_coordSwap_indicator_eq_succ_of_gt hα hk_le r).ge

private lemma deterministic_split_rank_eq_of_injective {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r : Fin (n + 1) → ℝ} (hr : Function.Injective r) :
    ∑ j : Fin (n + 1),
      ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) r =
        (splitConformalRank n α : ℝ) := by
  by_cases hk_le : splitConformalRank n α ≤ n
  · have hle : ((n : ℝ) + 1) * (1 - α) ≤ n := splitConformalRank_le_iff.mp hk_le
    let idx_succ : Fin (n + 1) := ⟨splitConformalRank n α - 1,
      Nat.lt_succ_of_lt (Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2) hk_le)⟩
    let M := TauCeti.orderStatistic idx_succ r
    have hcard_ge : splitConformalRank n α ≤ (Finset.univ.filter fun j ↦ r j ≤ M).card :=
      card_le_orderStatistic_ge_rank hα.2 hk_le r
    have hcard_lt_le :
        (Finset.univ.filter fun j ↦ r j < M).card ≤ splitConformalRank n α - 1 := by
      have hnot : ¬ ((idx_succ : ℕ) < (Finset.univ.filter fun j ↦ r j < M).card) :=
        mt (TauCeti.orderStatistic_lt_iff idx_succ r M).mpr (lt_irrefl M)
      change ¬ (splitConformalRank n α - 1 < _) at hnot
      omega
    have hcard_eq_le : (Finset.univ.filter fun j ↦ r j = M).card ≤ 1 :=
      Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
        hr ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
    have hsub : (Finset.univ.filter fun j ↦ r j ≤ M) ⊆
        (Finset.univ.filter fun j ↦ r j < M) ∪ (Finset.univ.filter fun j ↦ r j = M) := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_or_eq_of_le hj
    have hcard_le : (Finset.univ.filter fun j ↦ r j ≤ M).card ≤ splitConformalRank n α := by
      have hk1 : 1 ≤ splitConformalRank n α := one_le_splitConformalRank hα.2
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hcard_eq : (Finset.univ.filter fun j ↦ r j ≤ M).card = splitConformalRank n α :=
      le_antisymm hcard_le hcard_ge
    have hterm : ∀ j : Fin (n + 1),
        ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) r =
          if r j ≤ M then 1 else 0 := fun j ↦ by
      have hiff : r ∈ (coordSwapMap j) ⁻¹' splitCoverageSet n α ↔ r j ≤ M := by
        simpa [coordSwapMap, splitCoverageSet, M, idx_succ] using
          swap_le_splitConformalQuantile_iff_le_orderStatistic hα.2 hle r j
      by_cases hrj : r j ≤ M
      · simp [Set.indicator_of_mem (hiff.mpr hrj), hrj]
      · simp [Set.indicator_of_notMem (mt hiff.mp hrj), hrj]
    simp [hterm, Finset.sum_boole, hcard_eq]
  · exact sum_coordSwap_indicator_eq_succ_of_gt hα hk_le r

private lemma measurableSet_splitCoverageSet {α : ℝ} (hα1 : α < 1) :
    MeasurableSet (splitCoverageSet n α) :=
  measurableSet_le_weightedConformalQuantile split_calib_weight_nonneg (sub_pos.mpr hα1)
    (fun m ↦ measurable_pi_apply m.castSucc) (measurable_pi_apply (Fin.last n))

private lemma integrable_coordSwap_indicator (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    {α : ℝ} (hα1 : α < 1) (j : Fin (n + 1)) :
    Integrable (((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator
      (1 : (Fin (n + 1) → ℝ) → ℝ)) μ :=
  (integrable_const 1).indicator
    ((measurableSet_splitCoverageSet hα1).preimage (measurable_coordSwapMap j))

private lemma integral_sum_coordSwap_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα1 : α < 1) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    ∫ r, (∑ j : Fin (n + 1),
      ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) r)
        ∂(jointScoreLaw P S) =
      ((n : ℝ) + 1) * P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} := by
  let μ := jointScoreLaw P S
  have hE : MeasurableSet (splitCoverageSet n α) := measurableSet_splitCoverageSet hα1
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_jointScoreLaw P hS
  have hmap_eq : ∀ j : Fin (n + 1), μ.map (coordSwapMap j) = μ := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hid : coordSwapMap (Fin.last n) = id := by ext r m; simp [coordSwapMap]
      rw [hid, Measure.map_id]
    · exact (swappedJointScoreLaw_eq_map_jointScoreLaw P hS i).symm.trans (hexch i)
  have hμE : μ.real (splitCoverageSet n α) =
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} := by
    dsimp only [μ]
    rw [jointScoreLaw_def, map_measureReal_apply (Measurable.of_eval hS) hE]
    rfl
  rw [integral_finsetSum _ fun j _ ↦ integrable_coordSwap_indicator μ hα1 j]
  have hterm : ∀ j : Fin (n + 1),
      ∫ r, ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator
        (1 : (Fin (n + 1) → ℝ) → ℝ) r ∂μ = μ.real (splitCoverageSet n α) := fun j ↦ by
    rw [integral_indicator_one (hE.preimage (measurable_coordSwapMap j)),
      ← map_measureReal_apply (measurable_coordSwapMap j) hE, hmap_eq j]
  simp [hterm, hμE]

/-- **Sharp split conformal rank lower bound**: under calibration-test swap invariance, marginal
coverage is at least $\lceil (n + 1)(1 - \alpha) \rceil_+ / (n + 1)$. -/
theorem split_conformal_coverage_ge_rank (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} := by
  let μ := jointScoreLaw P S
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_jointScoreLaw P hS
  have hle : (splitConformalRank n α : ℝ) ≤
      ((n : ℝ) + 1) * P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} := by
    calc (splitConformalRank n α : ℝ)
        = ∫ _, (splitConformalRank n α : ℝ) ∂μ := by simp
      _ ≤ ∫ r, (∑ j : Fin (n + 1),
            ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator
              (1 : (Fin (n + 1) → ℝ) → ℝ) r) ∂μ :=
          integral_mono (integrable_const _)
            (integrable_finsetSum _ fun j _ ↦ integrable_coordSwap_indicator μ hα.2 j)
            (deterministic_split_rank_le hα)
      _ = ((n : ℝ) + 1) * P.real {ω | (S (Fin.last n) ω : EReal) ≤
            splitConformalQuantile (fun i ↦ S i.castSucc ω) α} :=
          integral_sum_coordSwap_indicator P hα.2 hS hexch
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rwa [div_le_iff₀ hn1, mul_comm]

/-- **Exact tie-free split conformal coverage** (Vovk, Gammerman, and Shafer, 2005; Lei, G'Sell,
Rinaldo, Tibshirani, and Wasserman, 2018; Romano, Patterson, and Candès, 2019): when exchangeable
calibration and test scores are almost surely distinct, marginal coverage equals
$\lceil (n + 1)(1 - \alpha) \rceil_+ / (n + 1)$. -/
theorem split_conformal_coverage_eq_of_injective_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω)) :
    P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} =
      (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) := by
  let μ := jointScoreLaw P S
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_jointScoreLaw P hS
  have hmeas_inj : MeasurableSet {r : Fin (n + 1) → ℝ | Function.Injective r} := by
    have heq : {r : Fin (n + 1) → ℝ | Function.Injective r} =
        ⋂ (j₁ : Fin (n + 1)) (j₂ : Fin (n + 1)) (_ : j₁ ≠ j₂), {r | r j₁ ≠ r j₂} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
      exact ⟨fun h j₁ j₂ hne heq_r ↦ hne (h heq_r),
        fun h j₁ j₂ heq_r ↦ by_contra fun hne ↦ h j₁ j₂ hne heq_r⟩
    rw [heq]
    exact MeasurableSet.iInter fun j₁ ↦ MeasurableSet.iInter fun j₂ ↦
      MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun (measurable_pi_apply j₁) (measurable_pi_apply j₂)).compl
  have hr_inj : ∀ᵐ r ∂μ, Function.Injective r :=
    (ae_map_iff (Measurable.of_eval hS).aemeasurable hmeas_inj).mpr hinj
  have hint_eq : ((n : ℝ) + 1) * P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} =
      (splitConformalRank n α : ℝ) := by
    rw [← integral_sum_coordSwap_indicator P hα.2 hS hexch]
    calc ∫ r, (∑ j : Fin (n + 1),
            ((coordSwapMap j) ⁻¹' splitCoverageSet n α).indicator
              (1 : (Fin (n + 1) → ℝ) → ℝ) r) ∂μ
        = ∫ _, (splitConformalRank n α : ℝ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hr_inj] with r hr
          exact deterministic_split_rank_eq_of_injective hα hr
      _ = (splitConformalRank n α : ℝ) := by simp
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [eq_div_iff hn1.ne', mul_comm]
  exact hint_eq

/-- For almost surely distinct exchangeable scores, split conformal coverage lies in
$[1 - \alpha, 1 - \alpha + 1 / (n + 1))$. -/
theorem split_conformal_coverage_mem_Ico_of_injective_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω)) :
    P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} ∈
      Set.Ico (1 - α) (1 - α + 1 / ((n : ℝ) + 1)) := by
  rw [split_conformal_coverage_eq_of_injective_ae P hα hS hexch hinj]
  exact splitConformalRank_div_mem_Ico hα.2

/-- Upper coverage bound $1 - \alpha + 1 / (n + 1)$ for almost surely distinct exchangeable
scores. -/
theorem split_conformal_coverage_le_add_inv (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω)) :
    P.real {ω | (S (Fin.last n) ω : EReal) ≤
        splitConformalQuantile (fun i ↦ S i.castSucc ω) α} ≤
      1 - α + 1 / ((n : ℝ) + 1) :=
  (split_conformal_coverage_mem_Ico_of_injective_ae P hα hS hexch hinj).2.le

omit [MeasurableSpace Ω] in
private lemma split_coverage_event_eq_orderStatistic {S : Fin (n + 1) → Ω → ℝ} {α : ℝ}
    (hα1 : α < 1) (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) :
    {ω | (S (Fin.last n) ω : EReal) ≤ splitConformalQuantile (fun i ↦ S i.castSucc ω) α} =
      {ω | S (Fin.last n) ω ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα1)
          (splitConformalRank_le_iff.mpr hle)⟩ (fun i ↦ S i.castSucc ω)} := by
  ext ω
  simp [splitConformalQuantile_eq_coe_orderStatistic (fun i ↦ S i.castSucc ω) hα1 hle]

/-- Sharp rank lower bound for the finite order-statistic threshold when
$(n + 1)(1 - \alpha) \le n$. -/
theorem split_conformal_orderStatistic_coverage_ge_rank (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) ≤
      P.real {ω | S (Fin.last n) ω ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2)
          (splitConformalRank_le_iff.mpr hle)⟩ (fun i ↦ S i.castSucc ω)} := by
  rw [← split_coverage_event_eq_orderStatistic hα.2 hle]
  exact split_conformal_coverage_ge_rank P hα hS hexch

/-- Marginal coverage lower bound $1 - \alpha$ for the finite order-statistic threshold when
$(n + 1)(1 - \alpha) \le n$. -/
theorem split_conformal_orderStatistic_coverage_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    1 - α ≤
      P.real {ω | S (Fin.last n) ω ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2)
          (splitConformalRank_le_iff.mpr hle)⟩ (fun i ↦ S i.castSucc ω)} :=
  (one_sub_le_splitConformalRank_div n α).trans
    (split_conformal_orderStatistic_coverage_ge_rank P hα hle hS hexch)

/-- Exact rank coverage $\lceil (n + 1)(1 - \alpha) \rceil_+ / (n + 1)$ for the finite
order-statistic threshold under almost-sure score injectivity. -/
theorem split_conformal_orderStatistic_coverage_eq_of_injective_ae (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω)) :
    P.real {ω | S (Fin.last n) ω ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2)
          (splitConformalRank_le_iff.mpr hle)⟩ (fun i ↦ S i.castSucc ω)} =
      (splitConformalRank n α : ℝ) / ((n : ℝ) + 1) := by
  rw [← split_coverage_event_eq_orderStatistic hα.2 hle]
  exact split_conformal_coverage_eq_of_injective_ae P hα hS hexch hinj

/-- Half-open interval coverage $[1 - \alpha, 1 - \alpha + 1 / (n + 1))$ for the finite
order-statistic threshold under almost-sure score injectivity. -/
theorem split_conformal_orderStatistic_coverage_mem_Ico_of_injective_ae (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω)) :
    P.real {ω | S (Fin.last n) ω ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2)
          (splitConformalRank_le_iff.mpr hle)⟩ (fun i ↦ S i.castSucc ω)} ∈
      Set.Ico (1 - α) (1 - α + 1 / ((n : ℝ) + 1)) := by
  rw [split_conformal_orderStatistic_coverage_eq_of_injective_ae P hα hle hS hexch hinj]
  exact splitConformalRank_div_mem_Ico hα.2

/-- Upper coverage bound $1 - \alpha + 1 / (n + 1)$ for the finite order-statistic threshold
under almost-sure score injectivity. -/
theorem split_conformal_orderStatistic_coverage_le_add_inv (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((n : ℝ) + 1) * (1 - α) ≤ n) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω)) :
    P.real {ω | S (Fin.last n) ω ≤ TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.sub_one_lt_of_le (splitConformalRank_pos hα.2)
          (splitConformalRank_le_iff.mpr hle)⟩ (fun i ↦ S i.castSucc ω)} ≤
      1 - α + 1 / ((n : ℝ) + 1) :=
  (split_conformal_orderStatistic_coverage_mem_Ico_of_injective_ae P hα hle hS hexch hinj).2.le

end RankCoverage

/-! ### Atomless Independent Score Bridges -/

section AtomlessIndependent
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Mutually independent measurable scores whose calibration marginals agree with the test
marginal are invariant under every calibration-test coordinate swap. -/
theorem swappedJointScoreLaw_eq_of_iIndepFun_map_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun S P)
    (hS : ∀ j, Measurable (S j))
    (hmarg : ∀ i : Fin n, P.map (S i.castSucc) = P.map (S (Fin.last n))) (i : Fin n) :
    swappedJointScoreLaw P S i = jointScoreLaw P S := by
  let σ := Equiv.swap i.castSucc (Fin.last n)
  rw [swappedJointScoreLaw_def,
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS (σ j)).aemeasurable).mp
      ((ProbabilityTheory.iIndepFun_precomp_of_bijective σ.bijective).mpr hindep),
    jointScoreLaw_def,
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS j).aemeasurable).mp hindep]
  congr 1
  ext j : 1
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · simp [σ, hmarg i]
  · rcases eq_or_ne m i with rfl | hne
    · simp [σ, (hmarg m).symm]
    · simp [σ, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hne)
        (Fin.castSucc_ne_last m)]

/-- Mutually independent measurable real random variables with atomless (`NullSingletonClass`)
marginal laws are almost surely pairwise distinct. -/
theorem ae_injective_of_iIndepFun_nullSingletonClass (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun S P)
    (hS : ∀ j, Measurable (S j)) (hatom : ∀ j, NullSingletonClass (P.map (S j))) :
    ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S j ω) := by
  have hall : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → ∀ᵐ ω ∂P, S j₁ ω ≠ S j₂ ω := by
    intro j₁ j₂ hne
    rw [ae_iff]
    simp only [Classical.not_not]
    have hind12 : ProbabilityTheory.IndepFun (S j₁) (S j₂) P := hindep.indepFun hne
    have hmap_prod : P.map (fun ω ↦ (S j₁ ω, S j₂ ω)) = (P.map (S j₁)).prod (P.map (S j₂)) :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hS j₁).aemeasurable
        (hS j₂).aemeasurable).mp hind12
    have _hprob2 : IsProbabilityMeasure (P.map (S j₂)) :=
      (Measure.isProbabilityMeasure_map_iff (hS j₂).aemeasurable).mpr inferInstance
    have _hatom2 : NullSingletonClass (P.map (S j₂)) := hatom j₂
    let Δ : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hΔ : MeasurableSet Δ := measurableSet_eq_fun measurable_fst measurable_snd
    have hpre : {ω : Ω | S j₁ ω = S j₂ ω} = (fun ω ↦ (S j₁ ω, S j₂ ω)) ⁻¹' Δ := rfl
    rw [hpre, ← Measure.map_apply ((hS j₁).prodMk (hS j₂)) hΔ, hmap_prod, Measure.prod_apply hΔ]
    have hfiber : ∀ x : ℝ, (P.map (S j₂)) (Prod.mk x ⁻¹' Δ) = 0 := fun x ↦ by
      have hset : Prod.mk x ⁻¹' Δ = {x} := by ext y; simp [Δ, eq_comm]
      rw [hset, measure_singleton]
    simp [hfiber]
  have hae : ∀ᵐ ω ∂P, ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → S j₁ ω ≠ S j₂ ω :=
    Filter.eventually_all.mpr fun j₁ ↦ Filter.eventually_all.mpr fun j₂ ↦
      if hne : j₁ ≠ j₂ then (hall j₁ j₂ hne).mono fun _ h _ ↦ h
      else Filter.Eventually.of_forall fun _ h ↦ (hne h).elim
  filter_upwards [hae] with ω hω j₁ j₂ heq
  by_contra hne
  exact hω j₁ j₂ hne heq

end AtomlessIndependent

/-! ### Studentized Residual Score, Closed Prediction Intervals, and Tie-Freeness Sharpness -/

section StudentizedInterval
variable {X : Type*}

/-- Studentized (normalized) residual nonconformity score $|y - \mu(x)| / \sigma(x)$ associated
with regression predictor $\mu$ and local uncertainty scale $\sigma$. -/
@[expose] noncomputable def studentizedResidualScore (μ σ : X → ℝ) (x : X) (y : ℝ) : ℝ :=
  |y - μ x| / σ x

/-- Definitional expansion of `Statistics.studentizedResidualScore`. -/
theorem studentizedResidualScore_def (μ σ : X → ℝ) :
    studentizedResidualScore μ σ = fun x y ↦ |y - μ x| / σ x := rfl

/-- Evaluation of `Statistics.studentizedResidualScore` at `(x, y)`. -/
@[simp, grind =] theorem studentizedResidualScore_apply (μ σ : X → ℝ) (x : X) (y : ℝ) :
    studentizedResidualScore μ σ x y = |y - μ x| / σ x := rfl

/-- Symmetric calibrated prediction interval $[\mu(x) - q \sigma(x), \mu(x) + q \sigma(x)]$ at
quantile multiplier $q \in \mathbb{R}$. -/
@[expose] noncomputable def studentizedConformalInterval (μ σ : X → ℝ) (q : ℝ) (x : X) : Set ℝ :=
  Set.Icc (μ x - q * σ x) (μ x + q * σ x)

/-- Definitional expansion of `Statistics.studentizedConformalInterval`. -/
theorem studentizedConformalInterval_def (μ σ : X → ℝ) (q : ℝ) (x : X) :
    studentizedConformalInterval μ σ q x = Set.Icc (μ x - q * σ x) (μ x + q * σ x) := rfl

/-- Membership characterization for `Statistics.studentizedConformalInterval`. -/
@[simp, grind =] theorem mem_studentizedConformalInterval_iff {μ σ : X → ℝ} {q : ℝ} {x : X}
    {y : ℝ} :
    y ∈ studentizedConformalInterval μ σ q x ↔
      μ x - q * σ x ≤ y ∧ y ≤ μ x + q * σ x := Iff.rfl

/-- Whenever $\sigma(x) > 0$, the real-threshold conformal prediction set on $\mathbb{R}$ for
`studentizedResidualScore μ σ` equals `studentizedConformalInterval μ σ q x`. -/
theorem conformalPredictionSetReal_studentizedResidualScore (μ σ : X → ℝ) (q : ℝ) {x : X}
    (hσ : 0 < σ x) :
    conformalPredictionSetReal Set.univ (studentizedResidualScore μ σ) q x =
      studentizedConformalInterval μ σ q x := by
  ext y
  rw [mem_conformalPredictionSetReal_iff, mem_studentizedConformalInterval_iff,
    studentizedResidualScore_apply, div_le_iff₀ hσ, abs_le]
  simp only [Set.mem_univ, true_and]
  constructor <;> intro h <;> constructor <;> linarith

end StudentizedInterval

/-- Sharpness of almost-sure score tie-freeness for the upper bound $1 - \alpha + 1 / (n + 1)$:
on `Unit` under `Measure.dirac ()` with $n = 1$, identically zero calibration and test scores,
and $\alpha = 3 / 4 \in (0, 1)$, swap invariance and $(n + 1)(1 - \alpha) \le n$ hold, yet
split conformal coverage equals $1 > 3 / 4 = 1 - \alpha + 1 / (1 + 1)$. -/
theorem exists_tied_scores_split_conformal_overcoverage :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (S : Fin 2 → Unit → ℝ) (α : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, Measurable (S j)) ∧
      (∀ i : Fin 1, swappedJointScoreLaw P S i = jointScoreLaw P S) ∧
      (((1 : ℕ) : ℝ) + 1) * (1 - α) ≤ (1 : ℕ) ∧
      P.real {ω | (S (Fin.last 1) ω : EReal) ≤
          splitConformalQuantile (fun i ↦ S i.castSucc ω) α} = 1 ∧
      1 - α + 1 / ((1 : ℝ) + 1) <
        P.real {ω | (S (Fin.last 1) ω : EReal) ≤
          splitConformalQuantile (fun i ↦ S i.castSucc ω) α} := by
  let P : Measure Unit := Measure.dirac ()
  let S : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let α : ℝ := 3 / 4
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hle : (((1 : ℕ) : ℝ) + 1) * (1 - α) ≤ (1 : ℕ) := by norm_num [α]
  have hcov : P.real {ω | (S (Fin.last 1) ω : EReal) ≤
      splitConformalQuantile (fun i ↦ S i.castSucc ω) α} = 1 := by
    have hq : splitConformalQuantile (fun _ : Fin 1 ↦ (0 : ℝ)) α = (0 : EReal) := by
      rw [splitConformalQuantile_eq_coe_orderStatistic _ hα.2 hle, TauCeti.orderStatistic_def]
      rfl
    have hev : {ω : Unit | (S (Fin.last 1) ω : EReal) ≤
          splitConformalQuantile (fun i ↦ S i.castSucc ω) α} = Set.univ := by
      ext ω
      simp [S, hq]
    rw [hev]
    simp [P]
  refine ⟨P, inferInstance, S, α, hα, fun _ ↦ measurable_const, fun _ ↦ rfl, hle, hcov, ?_⟩
  rw [hcov]
  norm_num [α]

end Statistics
