/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Power Series Summability Methods, $P$-Density, and $P$-Statistical Convergence

Nonnegative power series summability methods $P = (s_j)_{j \in \mathbb{N}}$ with positive radius of
convergence $0 < R \le \infty$, Boos's regularity characterization, $P$-density on $\mathbb{N}$,
$P$-statistical convergence (`PaperLib.PowerSeriesMethod.TendstoPStat`) on pseudometric and normed
spaces, the full Šalát-type decomposition theorem characterization over arbitrary finite or infinite
radius of convergence, and concrete Abel, Borel, and parity power series witnesses.

## Main declarations

* `PaperLib.PowerSeriesMethod`, `PaperLib.PowerSeriesMethod.ofZeroPos`,
  `PaperLib.PowerSeriesMethod.ofSummablePos`, `PaperLib.PowerSeriesMethod.radius`,
  `PaperLib.PowerSeriesMethod.tendstoFilter`, `PaperLib.PowerSeriesMethod.eval`,
  `PaperLib.PowerSeriesMethod.indicatorEval`: canonical power series method carrier and its
  monotone evaluation and subset-indicator sums inside the radius of convergence.
* `PaperLib.PowerSeriesMethod.IsPConvergent`, `PaperLib.PowerSeriesMethod.IsRegular`,
  `PaperLib.PowerSeriesMethod.isRegular_iff_forall_tendsto_div`,
  `PaperLib.PowerSeriesMethod.IsRegular.isPConvergent_of_tendsto`: $P$-convergence, Boos's necessary
  and sufficient criterion for regularity, and extension to real Banach spaces.
* `PaperLib.PowerSeriesMethod.HasPDensity`, Boolean zero-density and complement calculus, and
  `PaperLib.PowerSeriesMethod.IsRegular.infinite_compl_of_hasPDensity_zero`: $P$-density of subsets
  of `ℕ`.
* `PaperLib.PowerSeriesMethod.TendstoPStat`, `PaperLib.PowerSeriesMethod.TendstoPStat.unique`,
  `PaperLib.PowerSeriesMethod.tendstoPStat_iff_exists_hasPDensity_zero_tendsto`: $P$-statistical
  convergence, algebraic closure, squeeze bounds, and the Šalát-type decomposition theorem for
  arbitrary $0 < R \le \infty$.
* `PaperLib.PowerSeriesMethod.abelMethod`, `PaperLib.PowerSeriesMethod.borelMethod`,
  `PaperLib.PowerSeriesMethod.parityMethod`, `PaperLib.PowerSeriesMethod.parityMethodZeroPos`:
  concrete regular power series methods and non-convergent $P$-statistically convergent sequences.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal

namespace PaperLib

/-- A nonnegative real power series summability method $P = (s_j)_{j \in \mathbb{N}}$ with at
least one strictly positive coefficient and positive radius of convergence $0 < R \le \infty$. -/
@[ext]
structure PowerSeriesMethod where
  /-- Coefficient sequence `s : ℕ → ℝ`. -/
  s : ℕ → ℝ
  /-- Every coefficient is nonnegative. -/
  nonneg' : ∀ j : ℕ, 0 ≤ s j
  /-- At least one coefficient is strictly positive so `s(t) > 0` for `t ∈ (0, R)`. -/
  exists_pos' : ∃ j : ℕ, 0 < s j
  /-- The associated power series has strictly positive radius of convergence. -/
  radius_pos' : 0 < (FormalMultilinearSeries.ofScalars ℝ s).radius

namespace PowerSeriesMethod

section BasicAPI

variable (P : PowerSeriesMethod)

/-- Nonnegativity of all coefficients `P.s j`. -/
theorem nonneg (j : ℕ) : 0 ≤ P.s j := P.nonneg' j

/-- Existence of an index `j` with `0 < P.s j`. -/
theorem exists_pos : ∃ j : ℕ, 0 < P.s j := P.exists_pos'

/-- Construct a `PowerSeriesMethod` with `0 < s 0`. -/
def ofZeroPos (s : ℕ → ℝ) (h0 : 0 < s 0) (hs : ∀ j : ℕ, 0 ≤ s j)
    (hr : 0 < (FormalMultilinearSeries.ofScalars ℝ s).radius) : PowerSeriesMethod where
  s := s
  nonneg' := hs
  exists_pos' := ⟨0, h0⟩
  radius_pos' := hr

/-- Construct a `PowerSeriesMethod` from an explicit radius `r > 0` where `∑ s_j r^j` converges. -/
def ofSummablePos (s : ℕ → ℝ) (hs : ∀ j : ℕ, 0 ≤ s j) (hpos : ∃ j : ℕ, 0 < s j)
    {r : ℝ} (hr0 : 0 < r) (hrsum : Summable fun j : ℕ ↦ s j * r ^ j) : PowerSeriesMethod where
  s := s
  nonneg' := hs
  exists_pos' := hpos
  radius_pos' := by
    let q : ℝ≥0 := ⟨r, hr0.le⟩
    have hq0 : (0 : ℝ≥0∞) < (q : ℝ≥0∞) := ENNReal.coe_pos.mpr hr0
    refine hq0.trans_le ((FormalMultilinearSeries.ofScalars ℝ s).le_radius_of_summable
      (r := q) ?_)
    have hq_eq : (q : ℝ) = r := rfl
    have hterm : Summable fun n : ℕ ↦
        ‖(FormalMultilinearSeries.ofScalars ℝ s) n‖ * (q : ℝ) ^ n := by
      simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (hs _), hq_eq]
        using hrsum
    exact hterm

/-- Radius of convergence `R ∈ (0, ∞]` of `∑ s_j t^j`. -/
noncomputable def radius : ℝ≥0∞ := (FormalMultilinearSeries.ofScalars ℝ P.s).radius

theorem radius_def : P.radius = (FormalMultilinearSeries.ofScalars ℝ P.s).radius := by rfl

theorem radius_pos : 0 < P.radius := P.radius_pos'

/-- Left-approach filter `0 < t → R⁻` (`atTop` when `R = ∞`, `𝓝[<] R.toReal` when `R < ∞`). -/
noncomputable def tendstoFilter : Filter ℝ :=
  if P.radius = ⊤ then atTop else 𝓝[<] P.radius.toReal

theorem tendstoFilter_def : P.tendstoFilter =
    if P.radius = ⊤ then atTop else 𝓝[<] P.radius.toReal := by rfl

theorem tendstoFilter_eq_atTop (h : P.radius = ⊤) : P.tendstoFilter = atTop := by
  simp [tendstoFilter_def, h]

theorem tendstoFilter_eq_nhdsWithin (h : P.radius ≠ ⊤) :
    P.tendstoFilter = 𝓝[<] P.radius.toReal := by
  simp [tendstoFilter_def, h]

instance instNeBotTendstoFilter : NeBot P.tendstoFilter := by
  rw [tendstoFilter_def]
  split_ifs <;> infer_instance

/-- Total power series evaluation `s(t) = ∑' j, P.s j * t ^ j`. -/
noncomputable def eval (t : ℝ) : ℝ := ∑' j : ℕ, P.s j * t ^ j

theorem eval_def (t : ℝ) : P.eval t = ∑' j : ℕ, P.s j * t ^ j := by rfl

/-- Subset power series evaluation `∑_{j ∈ E} P.s j * t ^ j`. -/
noncomputable def indicatorEval (E : Set ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, E.indicator (fun k ↦ P.s k * t ^ k) j

theorem indicatorEval_def (E : Set ℕ) (t : ℝ) :
    P.indicatorEval E t = ∑' j : ℕ, E.indicator (fun k ↦ P.s k * t ^ k) j := by rfl

/-- Absolute summability of `fun j ↦ P.s j * t ^ j` whenever `0 ≤ t` and `ENNReal.ofReal t < R`. -/
theorem summable_term {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < P.radius) :
    Summable fun j : ℕ ↦ P.s j * t ^ j := by
  let q : ℝ≥0 := ⟨t, ht0⟩
  have hq : (q : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ P.s).radius := by
    rw [show (q : ℝ≥0∞) = ENNReal.ofReal t from (ENNReal.ofReal_eq_coe_nnreal ht0).symm,
      ← radius_def]
    exact htR
  have hterm := (FormalMultilinearSeries.ofScalars ℝ P.s).summable_norm_mul_pow hq
  have hq_eq : (q : ℝ) = t := rfl
  simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (P.nonneg _), hq_eq]
    using hterm

/-- Summability of subset-restricted series `indicatorEval P E t`. -/
theorem summable_indicatorTerm (E : Set ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (htR : ENNReal.ofReal t < P.radius) :
    Summable fun j : ℕ ↦ E.indicator (fun k ↦ P.s k * t ^ k) j :=
  (P.summable_term ht0 htR).indicator E

/-- For `t > 0` inside the radius of convergence, `P.eval t > 0`. -/
theorem eval_pos {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < P.radius) : 0 < P.eval t := by
  obtain ⟨j₀, hj₀⟩ := P.exists_pos
  have hsum := P.summable_term ht0.le htR
  have hterm_pos : 0 < P.s j₀ * t ^ j₀ := mul_pos hj₀ (pow_pos ht0 j₀)
  exact hterm_pos.trans_le (hsum.le_tsum j₀ fun j _ ↦ mul_nonneg (P.nonneg j) (pow_nonneg ht0.le j))

theorem eval_nonneg {t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ P.eval t :=
  tsum_nonneg fun j ↦ mul_nonneg (P.nonneg j) (pow_nonneg ht0 j)

theorem monotoneOn_eval :
    MonotoneOn P.eval {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < P.radius} := by
  intro s hs t ht hst
  have hss := P.summable_term hs.1 hs.2
  have hst_sum := P.summable_term ht.1 ht.2
  exact hss.tsum_le_tsum (fun j ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst j) (P.nonneg j)) hst_sum

theorem indicatorEval_nonneg (E : Set ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ P.indicatorEval E t :=
  tsum_nonneg fun j ↦
    Set.indicator_nonneg (fun k _ ↦ mul_nonneg (P.nonneg k) (pow_nonneg ht0 k)) j

theorem indicatorEval_le_eval (E : Set ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (htR : ENNReal.ofReal t < P.radius) : P.indicatorEval E t ≤ P.eval t :=
  (P.summable_indicatorTerm E ht0 htR).tsum_le_tsum
    (fun j ↦ Set.indicator_le_self' (fun k _ ↦ mul_nonneg (P.nonneg k) (pow_nonneg ht0 k)) j)
    (P.summable_term ht0 htR)

theorem indicatorEval_mono {E F : Set ℕ} (hEF : E ⊆ F) {t : ℝ} (ht0 : 0 ≤ t)
    (htR : ENNReal.ofReal t < P.radius) : P.indicatorEval E t ≤ P.indicatorEval F t :=
  (P.summable_indicatorTerm E ht0 htR).tsum_le_tsum
    (fun j ↦ Set.indicator_le_indicator_of_subset hEF
      (fun k ↦ mul_nonneg (P.nonneg k) (pow_nonneg ht0 k)) j)
    (P.summable_indicatorTerm F ht0 htR)

theorem indicatorEval_union_le (E F : Set ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (htR : ENNReal.ofReal t < P.radius) :
    P.indicatorEval (E ∪ F) t ≤ P.indicatorEval E t + P.indicatorEval F t := by
  classical
  have hE := P.summable_indicatorTerm E ht0 htR
  have hF := P.summable_indicatorTerm F ht0 htR
  rw [indicatorEval_def, indicatorEval_def, indicatorEval_def, ← hE.tsum_add hF]
  refine (P.summable_indicatorTerm (E ∪ F) ht0 htR).tsum_le_tsum (fun j ↦ ?_) (hE.add hF)
  have hnn : 0 ≤ P.s j * t ^ j := mul_nonneg (P.nonneg j) (pow_nonneg ht0 j)
  by_cases hjE : j ∈ E <;> by_cases hjF : j ∈ F
  · simp [hjE, hjF, hnn]
  · simp [hjE, hjF]
  · simp [hjE, hjF]
  · simp [hjE, hjF]

theorem indicatorEval_biUnion_finset_le {ι : Type*} (s : Finset ι) (F : ι → Set ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < P.radius) :
    P.indicatorEval (⋃ i ∈ s, F i) t ≤ ∑ i ∈ s, P.indicatorEval (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [indicatorEval_def]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (P.indicatorEval_union_le (F a) (⋃ i ∈ s, F i) ht0 htR).trans (add_le_add le_rfl ih)

theorem indicatorEval_compl (E : Set ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (htR : ENNReal.ofReal t < P.radius) :
    P.indicatorEval Eᶜ t = P.eval t - P.indicatorEval E t := by
  classical
  have hEc := P.summable_indicatorTerm Eᶜ ht0 htR
  have hE := P.summable_indicatorTerm E ht0 htR
  have hsum : P.indicatorEval Eᶜ t + P.indicatorEval E t = P.eval t := by
    rw [indicatorEval_def, indicatorEval_def, eval_def, ← hEc.tsum_add hE]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j ∈ E <;> simp [hj]
  linarith

@[simp, grind =] theorem indicatorEval_empty (t : ℝ) : P.indicatorEval ∅ t = 0 := by
  simp [indicatorEval_def]

@[simp, grind =] theorem indicatorEval_univ (t : ℝ) : P.indicatorEval Set.univ t = P.eval t := by
  simp [indicatorEval_def, eval_def]

theorem indicatorEval_singleton (j : ℕ) (t : ℝ) : P.indicatorEval {j} t = P.s j * t ^ j := by
  rw [indicatorEval_def, tsum_eq_single j]
  · simp
  · intro k hk
    exact Set.indicator_of_notMem (fun h ↦ hk (Set.mem_singleton_iff.mp h)) _

/-- Eventually in `P.tendstoFilter`, `0 < t` and `ENNReal.ofReal t < P.radius`. -/
theorem eventually_pos_lt_radius :
    ∀ᶠ t in P.tendstoFilter, 0 < t ∧ ENNReal.ofReal t < P.radius := by
  rw [tendstoFilter_def]
  split_ifs with hR
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ⟨ht, hR ▸ ENNReal.ofReal_lt_top⟩
  · have hR0 : 0 < P.radius.toReal := ENNReal.toReal_pos (ne_of_gt P.radius_pos) hR
    filter_upwards [Ioo_mem_nhdsLT hR0] with t ⟨ht0, htR⟩
    exact ⟨ht0, ENNReal.ofReal_lt_iff_lt_toReal ht0.le hR |>.mpr htR⟩

theorem eventually_eval_pos : ∀ᶠ t in P.tendstoFilter, 0 < P.eval t :=
  P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦ P.eval_pos ht0 htR

/-- Existence of an anchor `r₀ > 0` strictly inside the convergence radius with `eval r₀ > 0`. -/
theorem exists_anchor_eval_pos :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < P.radius ∧ 0 < P.eval r₀ := by
  obtain ⟨r₀, hr₀, hrR⟩ := P.eventually_pos_lt_radius.exists
  exact ⟨r₀, hr₀, hrR, P.eval_pos hr₀ hrR⟩

end BasicAPI

section ConvergenceAndRegularity

variable (P : PowerSeriesMethod)

/-- `x : ℕ → E` is $P$-convergent to `L : E` if `fun j ↦ (P.s j * t ^ j) • x j` is
unconditionally summable for `t` eventually along `P.tendstoFilter` and
`(P.eval t)⁻¹ • ∑' j, (P.s j * t ^ j) • x j → L` along `P.tendstoFilter` (`0 < t → R⁻`). -/
@[expose]
def IsPConvergent {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) : Prop :=
  (∀ᶠ t in P.tendstoFilter, Summable fun j : ℕ ↦ (P.s j * t ^ j) • x j) ∧
    Tendsto (fun t ↦ (P.eval t)⁻¹ • ∑' j : ℕ, (P.s j * t ^ j) • x j) P.tendstoFilter (𝓝 L)

theorem isPConvergent_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    P.IsPConvergent x L ↔
      (∀ᶠ t in P.tendstoFilter, Summable fun j : ℕ ↦ (P.s j * t ^ j) • x j) ∧
        Tendsto (fun t ↦ (P.eval t)⁻¹ • ∑' j : ℕ, (P.s j * t ^ j) • x j)
          P.tendstoFilter (𝓝 L) :=
  Iff.rfl

theorem isPConvergent_real_iff (x : ℕ → ℝ) (L : ℝ) :
    P.IsPConvergent x L ↔
      (∀ᶠ t in P.tendstoFilter, Summable fun j : ℕ ↦ x j * P.s j * t ^ j) ∧
        Tendsto (fun t ↦ (∑' j : ℕ, x j * P.s j * t ^ j) / P.eval t) P.tendstoFilter (𝓝 L) := by
  rw [isPConvergent_def]
  refine and_congr (eventually_congr (Eventually.of_forall fun t ↦ ?_)) (tendsto_congr fun t ↦ ?_)
  · refine summable_congr fun j ↦ ?_
    rw [smul_eq_mul]; ring
  · rw [smul_eq_mul, inv_mul_eq_div]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [smul_eq_mul]; ring

/-- A power series method `P` is regular if every convergent real sequence is $P$-convergent to
the same limit. -/
@[expose]
def IsRegular : Prop :=
  ∀ (x : ℕ → ℝ) (L : ℝ), Tendsto x atTop (𝓝 L) → P.IsPConvergent x L

theorem isRegular_def :
    P.IsRegular ↔ ∀ (x : ℕ → ℝ) (L : ℝ), Tendsto x atTop (𝓝 L) → P.IsPConvergent x L := Iff.rfl

/-- Sufficiency half of Boos's criterion for complete real normed spaces. -/
theorem isPConvergent_of_forall_tendsto_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hdiv : ∀ j : ℕ, Tendsto (fun t ↦ P.s j * t ^ j / P.eval t)
      P.tendstoFilter (𝓝 0)) {x : ℕ → E} {L : E} (hx : Tendsto x atTop (𝓝 L)) :
    P.IsPConvergent x L := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto x hx).subset_closedBall 0
  have hsx_at : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal t < P.radius →
      Summable fun j : ℕ ↦ (P.s j * t ^ j) • x j := by
    intro t ht0 htR
    refine Summable.of_norm_bounded ((P.summable_term ht0 htR).mul_left B) fun j ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (P.nonneg j) (pow_nonneg ht0 j)), mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hB ⟨j, rfl⟩))
      (mul_nonneg (P.nonneg j) (pow_nonneg ht0 j))
  rw [isPConvergent_def]
  refine ⟨P.eventually_pos_lt_radius.mono fun t ⟨ht0, htR⟩ ↦ hsx_at ht0.le htR, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hx) (ε / 2) (half_pos hε)
  have hfin : Tendsto (fun t ↦ ∑ j ∈ Finset.range J, (P.s j * t ^ j / P.eval t) * ‖x j - L‖)
      P.tendstoFilter (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range J) fun j _ ↦ (hdiv j).mul_const ‖x j - L‖
  have hfin_ev : ∀ᶠ t in P.tendstoFilter,
      (∑ j ∈ Finset.range J, (P.s j * t ^ j / P.eval t) * ‖x j - L‖) < ε / 2 :=
    (Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)).mono fun t ht ↦ by
      rw [Real.dist_eq, sub_zero] at ht; exact (le_abs_self _).trans_lt ht
  filter_upwards [P.eventually_pos_lt_radius, hfin_ev] with t ⟨ht0, htR⟩ hsum_lt
  have hpos := P.eval_pos ht0 htR
  have hst := P.summable_term ht0.le htR
  have hsx := hsx_at ht0.le htR
  have hsL : Summable fun j : ℕ ↦ (P.s j * t ^ j) • L := hst.smul_const L
  have hdiff : Summable fun j : ℕ ↦ (P.s j * t ^ j) • (x j - L) := by
    simpa [smul_sub] using hsx.sub hsL
  have heq : (P.eval t)⁻¹ • (∑' j : ℕ, (P.s j * t ^ j) • x j) - L =
      (P.eval t)⁻¹ • (∑' j : ℕ, (P.s j * t ^ j) • (x j - L)) := by
    have hL : (P.eval t)⁻¹ • (∑' j : ℕ, (P.s j * t ^ j) • L) = L := by
      rw [hst.tsum_smul_const L, ← eval_def, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    conv_lhs => rw [← hL]
    rw [← smul_sub, ← hsx.tsum_sub hsL]
    congr 1; exact tsum_congr fun j ↦ by rw [smul_sub]
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    ← hdiff.sum_add_tsum_nat_add J]
  have hhead : ‖∑ j ∈ Finset.range J, (P.s j * t ^ j) • (x j - L)‖ ≤
      ∑ j ∈ Finset.range J, P.s j * t ^ j * ‖x j - L‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (P.nonneg j) (pow_nonneg ht0.le j))]
  have htail_real : Summable fun k : ℕ ↦ P.s (k + J) * t ^ (k + J) :=
    (summable_nat_add_iff J).mpr hst
  have htail : ‖∑' k : ℕ, (P.s (k + J) * t ^ (k + J)) • (x (k + J) - L)‖ ≤
      (ε / 2) * P.eval t := by
    have hpt : ∀ k : ℕ, ‖(P.s (k + J) * t ^ (k + J)) • (x (k + J) - L)‖ ≤
        (ε / 2) * (P.s (k + J) * t ^ (k + J)) := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (P.nonneg _) (pow_nonneg ht0.le _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hJ (k + J) (by omega)).le)
        (mul_nonneg (P.nonneg _) (pow_nonneg ht0.le _))
    refine (tsum_of_norm_bounded (htail_real.mul_left (ε / 2)).hasSum hpt).trans ?_
    rw [htail_real.tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (half_pos hε).le
    have hsplit := hst.sum_add_tsum_nat_add J
    rw [← eval_def] at hsplit
    have hhead_nn : 0 ≤ ∑ j ∈ Finset.range J, P.s j * t ^ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.nonneg j) (pow_nonneg ht0.le j)
    linarith
  have hstep : (P.eval t)⁻¹ * ‖(∑ j ∈ Finset.range J, (P.s j * t ^ j) • (x j - L)) +
      ∑' k : ℕ, (P.s (k + J) * t ^ (k + J)) • (x (k + J) - L)‖ ≤
      (∑ j ∈ Finset.range J, (P.s j * t ^ j / P.eval t) * ‖x j - L‖) + ε / 2 := by
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hhead htail))
      (inv_nonneg.mpr hpos.le)).trans_eq ?_
    rw [mul_add, Finset.mul_sum, mul_comm (P.eval t)⁻¹, mul_assoc (ε / 2),
      mul_inv_cancel₀ hpos.ne', mul_one]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  linarith

/-- **Boos's regularity theorem**: A power series method `P` is regular if and only if
`s_j * t ^ j / s(t) → 0` along `P.tendstoFilter` for every `j : ℕ`. -/
theorem isRegular_iff_forall_tendsto_div :
    P.IsRegular ↔ ∀ j : ℕ, Tendsto (fun t ↦ P.s j * t ^ j / P.eval t) P.tendstoFilter (𝓝 0) := by
  refine ⟨fun hreg j ↦ ?_, fun hdiv x L hx ↦ P.isPConvergent_of_forall_tendsto_div hdiv hx⟩
  let e : ℕ → ℝ := fun n ↦ if n = j then 1 else 0
  have he_lim : Tendsto e atTop (𝓝 0) := tendsto_atTop_of_eventually_const
    (i₀ := j + 1) fun n hn ↦ by simp [e, show n ≠ j by omega]
  have hconv := ((P.isPConvergent_real_iff e 0).mp (hreg e 0 he_lim)).2
  refine hconv.congr fun t ↦ ?_
  have hterm : (fun n ↦ e n * P.s n * t ^ n) = fun n ↦ if n = j then P.s j * t ^ j else 0 := by
    ext n; by_cases hn : n = j <;> simp [e, hn]
  rw [hterm, tsum_ite_eq]

theorem IsRegular.tendsto_div {P : PowerSeriesMethod} (hP : P.IsRegular) (j : ℕ) :
    Tendsto (fun t ↦ P.s j * t ^ j / P.eval t) P.tendstoFilter (𝓝 0) :=
  (P.isRegular_iff_forall_tendsto_div.mp hP) j

theorem IsRegular.isPConvergent_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : PowerSeriesMethod} (hP : P.IsRegular) {x : ℕ → E} {L : E}
    (hx : Tendsto x atTop (𝓝 L)) : P.IsPConvergent x L :=
  P.isPConvergent_of_forall_tendsto_div (fun j ↦ hP.tendsto_div j) hx

end ConvergenceAndRegularity

section PDensity

variable (P : PowerSeriesMethod)

/-- `E ⊆ ℕ` has $P$-density `d` if `indicatorEval P E t / P.eval t → d` along `P.tendstoFilter`. -/
@[expose]
def HasPDensity (E : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun t ↦ P.indicatorEval E t / P.eval t) P.tendstoFilter (𝓝 d)

theorem hasPDensity_def (E : Set ℕ) (d : ℝ) :
    P.HasPDensity E d ↔
      Tendsto (fun t ↦ P.indicatorEval E t / P.eval t) P.tendstoFilter (𝓝 d) := Iff.rfl

theorem HasPDensity.unique {P : PowerSeriesMethod} {E : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : P.HasPDensity E d₁) (h₂ : P.HasPDensity E d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasPDensity.nonneg {P : PowerSeriesMethod} {E : Set ℕ} {d : ℝ}
    (h : P.HasPDensity E d) : 0 ≤ d :=
  ge_of_tendsto h <| P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦
    div_nonneg (P.indicatorEval_nonneg E ht0.le) (P.eval_pos ht0 htR).le

theorem HasPDensity.le_one {P : PowerSeriesMethod} {E : Set ℕ} {d : ℝ}
    (h : P.HasPDensity E d) : d ≤ 1 :=
  le_of_tendsto h <| P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦
    (div_le_one (P.eval_pos ht0 htR)).mpr (P.indicatorEval_le_eval E ht0.le htR)

theorem hasPDensity_empty : P.HasPDensity ∅ 0 := by
  rw [hasPDensity_def]
  exact tendsto_const_nhds.congr fun t ↦ by simp

theorem hasPDensity_univ : P.HasPDensity Set.univ 1 := by
  rw [hasPDensity_def]
  exact tendsto_const_nhds.congr' <| P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦ by
    dsimp only
    rw [P.indicatorEval_univ, div_self (P.eval_pos ht0 htR).ne']

theorem HasPDensity.compl {P : PowerSeriesMethod} {E : Set ℕ} {d : ℝ}
    (h : P.HasPDensity E d) : P.HasPDensity Eᶜ (1 - d) := by
  rw [hasPDensity_def]
  refine (tendsto_const_nhds (x := (1 : ℝ)).sub h).congr' ?_
  filter_upwards [P.eventually_pos_lt_radius] with t ⟨ht0, htR⟩
  rw [P.indicatorEval_compl E ht0.le htR, sub_div, div_self (P.eval_pos ht0 htR).ne']

theorem hasPDensity_compl_iff {E : Set ℕ} {d : ℝ} :
    P.HasPDensity Eᶜ (1 - d) ↔ P.HasPDensity E d :=
  ⟨fun h ↦ by simpa using h.compl, fun h ↦ h.compl⟩

theorem IsRegular.hasPDensity_singleton_zero {P : PowerSeriesMethod} (hP : P.IsRegular)
    (j : ℕ) : P.HasPDensity {j} 0 := by
  rw [hasPDensity_def]
  exact (hP.tendsto_div j).congr fun t ↦ by rw [P.indicatorEval_singleton]

theorem IsRegular.hasPDensity_finite_zero {P : PowerSeriesMethod} (hP : P.IsRegular)
    {E : Set ℕ} (hE : E.Finite) : P.HasPDensity E 0 := by
  rw [hasPDensity_def]
  have hsum_zero : Tendsto (fun t ↦ ∑ j ∈ hE.toFinset, P.s j * t ^ j / P.eval t)
      P.tendstoFilter (𝓝 0) := by
    simpa using tendsto_finsetSum hE.toFinset fun j _ ↦ hP.tendsto_div j
  refine squeeze_zero'
    (P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦
      div_nonneg (P.indicatorEval_nonneg E ht0.le) (P.eval_pos ht0 htR).le)
    (P.eventually_pos_lt_radius.mono fun t ⟨ht0, htR⟩ ↦ ?_) hsum_zero
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (P.eval_pos ht0 htR).le
  have hbi : E = ⋃ j ∈ hE.toFinset, ({j} : Set ℕ) := by ext k; simp
  calc
    P.indicatorEval E t = P.indicatorEval (⋃ j ∈ hE.toFinset, ({j} : Set ℕ)) t := by rw [← hbi]
    _ ≤ ∑ j ∈ hE.toFinset, P.indicatorEval {j} t :=
        P.indicatorEval_biUnion_finset_le hE.toFinset (fun j ↦ {j}) ht0.le htR
    _ = ∑ j ∈ hE.toFinset, P.s j * t ^ j := by simp_rw [P.indicatorEval_singleton]

theorem HasPDensity.zero_of_subset {P : PowerSeriesMethod} {E F : Set ℕ} (hEF : E ⊆ F)
    (hF : P.HasPDensity F 0) : P.HasPDensity E 0 :=
  squeeze_zero'
    (P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦
      div_nonneg (P.indicatorEval_nonneg E ht0.le) (P.eval_pos ht0 htR).le)
    (P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦
      div_le_div_of_nonneg_right (P.indicatorEval_mono hEF ht0.le htR)
        (P.eval_pos ht0 htR).le)
    hF

theorem HasPDensity.union_zero {P : PowerSeriesMethod} {E F : Set ℕ}
    (hE : P.HasPDensity E 0) (hF : P.HasPDensity F 0) : P.HasPDensity (E ∪ F) 0 := by
  refine squeeze_zero'
    (P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦
      div_nonneg (P.indicatorEval_nonneg (E ∪ F) ht0.le) (P.eval_pos ht0 htR).le)
    (P.eventually_pos_lt_radius.mono fun _ ⟨ht0, htR⟩ ↦ ?_)
    (by simpa using hE.add hF)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (P.indicatorEval_union_le E F ht0.le htR)
    (P.eval_pos ht0 htR).le

theorem HasPDensity.biUnion_finset_zero {P : PowerSeriesMethod} {ι : Type*} (s : Finset ι)
    {F : ι → Set ℕ} (hF : ∀ i ∈ s, P.HasPDensity (F i) 0) : P.HasPDensity (⋃ i ∈ s, F i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.hasPDensity_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hF a (Finset.mem_insert_self a s)).union_zero
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem HasPDensity.inter_one {P : PowerSeriesMethod} {E F : Set ℕ}
    (hE : P.HasPDensity E 1) (hF : P.HasPDensity F 1) : P.HasPDensity (E ∩ F) 1 := by
  have hc : (E ∩ F)ᶜ = Eᶜ ∪ Fᶜ := Set.compl_inter E F
  have hEc : P.HasPDensity Eᶜ 0 := by simpa using hE.compl
  have hFc : P.HasPDensity Fᶜ 0 := by simpa using hF.compl
  have huc : P.HasPDensity (E ∩ F)ᶜ 0 := hc ▸ hEc.union_zero hFc
  simpa using huc.compl

theorem IsRegular.infinite_of_hasPDensity_one {P : PowerSeriesMethod} (hP : P.IsRegular)
    {E : Set ℕ} (hE : P.HasPDensity E 1) : E.Infinite := fun hfin ↦ by
  have h0 := hP.hasPDensity_finite_zero hfin
  exact zero_ne_one (h0.unique hE)

theorem IsRegular.infinite_compl_of_hasPDensity_zero {P : PowerSeriesMethod} (hP : P.IsRegular)
    {E : Set ℕ} (hE : P.HasPDensity E 0) : Eᶜ.Infinite :=
  hP.infinite_of_hasPDensity_one (by simpa using hE.compl)

end PDensity

section TendstoPStat

variable (P : PowerSeriesMethod)

/-- `x : ℕ → α` is $P$-statistically convergent to `L : α` if `{j | ε ≤ dist (x j) L}` has
$P$-density `0` for every `ε > 0`. -/
@[expose]
def TendstoPStat {α : Type*} [PseudoMetricSpace α] (x : ℕ → α) (L : α) : Prop :=
  ∀ ε : ℝ, 0 < ε → P.HasPDensity {j : ℕ | ε ≤ dist (x j) L} 0

theorem tendstoPStat_def {α : Type*} [PseudoMetricSpace α] (x : ℕ → α) (L : α) :
    P.TendstoPStat x L ↔ ∀ ε : ℝ, 0 < ε → P.HasPDensity {j : ℕ | ε ≤ dist (x j) L} 0 := Iff.rfl

theorem TendstoPStat.unique {P : PowerSeriesMethod} {α : Type*} [MetricSpace α]
    {x : ℕ → α} {L₁ L₂ : α} (h₁ : P.TendstoPStat x L₁) (h₂ : P.TendstoPStat x L₂) :
    L₁ = L₂ := by
  by_contra hne
  have hpos : 0 < dist L₁ L₂ := dist_pos.mpr hne
  have hsub : Set.univ ⊆
      {j : ℕ | dist L₁ L₂ / 2 ≤ dist (x j) L₁} ∪ {j : ℕ | dist L₁ L₂ / 2 ≤ dist (x j) L₂} := by
    intro j _
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have htri := dist_triangle_left L₁ L₂ (x j)
    linarith
  have hu := (h₁ _ (half_pos hpos)).union_zero (h₂ _ (half_pos hpos))
  have hall := hu.zero_of_subset hsub
  exact zero_ne_one (hall.unique P.hasPDensity_univ)

theorem IsRegular.tendstoPStat_of_tendsto {P : PowerSeriesMethod} (hP : P.IsRegular)
    {α : Type*} [PseudoMetricSpace α] {x : ℕ → α} {L : α} (hx : Tendsto x atTop (𝓝 L)) :
    P.TendstoPStat x L := by
  intro ε hε
  have hfin : {j : ℕ | ε ≤ dist (x j) L}.Finite := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx) ε hε
    exact (Set.finite_lt_nat N).subset fun j hj ↦ by
      by_contra hle
      exact (not_lt.mpr hj) (hN j (not_lt.mp hle))
  exact hP.hasPDensity_finite_zero hfin

theorem TendstoPStat.mono_le {P : PowerSeriesMethod} {a b : ℕ → ℝ} (ha0 : ∀ j : ℕ, 0 ≤ a j)
    (hab : ∀ j : ℕ, a j ≤ b j) (hb : P.TendstoPStat b 0) : P.TendstoPStat a 0 := by
  intro ε hε
  refine (hb ε hε).zero_of_subset fun j hj ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hj ⊢
  rw [abs_of_nonneg (ha0 j)] at hj
  exact (hj.trans (hab j)).trans (le_abs_self (b j))

theorem TendstoPStat.of_norm_le {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {b : ℕ → ℝ} (hxb : ∀ j : ℕ, ‖x j‖ ≤ b j) (hb : P.TendstoPStat b 0) :
    P.TendstoPStat x 0 := by
  intro ε hε
  refine (hb ε hε).zero_of_subset fun j hj ↦ ?_
  simp only [mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] at hj ⊢
  exact (hj.trans (hxb j)).trans (le_abs_self (b j))

theorem TendstoPStat.norm_zero_iff {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) : P.TendstoPStat x 0 ↔ P.TendstoPStat (fun j ↦ ‖x j‖) 0 := by
  simp [tendstoPStat_def, dist_zero_right]

theorem TendstoPStat.sub_zero_iff {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (L : E) : P.TendstoPStat x L ↔ P.TendstoPStat (fun j ↦ x j - L) 0 := by
  simp [tendstoPStat_def, dist_eq_norm]

theorem TendstoPStat.add {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    {x y : ℕ → E} {Lx Ly : E} (hx : P.TendstoPStat x Lx) (hy : P.TendstoPStat y Ly) :
    P.TendstoPStat (fun j ↦ x j + y j) (Lx + Ly) := by
  intro ε hε
  refine ((hx _ (half_pos hε)).union_zero (hy _ (half_pos hε))).zero_of_subset fun j hj ↦ ?_
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have htri : dist (x j + y j) (Lx + Ly) ≤ dist (x j) Lx + dist (y j) Ly :=
    dist_add_add_le (x j) (y j) Lx Ly
  linarith [mem_ofPred_eq.mp hj]

theorem TendstoPStat.smul {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {x : ℕ → E} {L : E} (hx : P.TendstoPStat x L) :
    P.TendstoPStat (fun j ↦ c • x j) (c • L) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine P.hasPDensity_empty.zero_of_subset fun j hj ↦ ?_
    simp only [mem_ofPred_eq, zero_smul, dist_self] at hj; linarith
  · have hc0 : 0 < |c| := abs_pos.mpr hc
    refine (hx _ (div_pos hε hc0)).zero_of_subset fun j hj ↦ ?_
    simp only [mem_ofPred_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs] at hj ⊢
    exact (div_le_iff₀' hc0).mpr hj

theorem TendstoPStat.neg {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {L : E} (hx : P.TendstoPStat x L) :
    P.TendstoPStat (fun j ↦ -x j) (-L) := by
  intro ε hε
  simpa only [dist_neg_neg] using hx ε hε

theorem TendstoPStat.sub {P : PowerSeriesMethod} {E : Type*} [SeminormedAddCommGroup E]
    {x y : ℕ → E} {Lx Ly : E} (hx : P.TendstoPStat x Lx)
    (hy : P.TendstoPStat y Ly) : P.TendstoPStat (fun j ↦ x j - y j) (Lx - Ly) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem TendstoPStat.exists_hasPDensity_one_bddAbove {P : PowerSeriesMethod} {x : ℕ → ℝ} {L : ℝ}
    (hx : P.TendstoPStat x L) :
    ∃ E : Set ℕ, P.HasPDensity E 1 ∧ ∃ C : ℝ, ∀ j ∈ E, |x j| ≤ C := by
  refine ⟨{j : ℕ | dist (x j) L < 1}, ?_, |L| + 1, fun j hj ↦ ?_⟩
  · have hcompl : {j : ℕ | dist (x j) L < 1} = {j : ℕ | 1 ≤ dist (x j) L}ᶜ := by
      ext j; simp [not_le]
    simpa [hcompl] using (hx 1 one_pos).compl
  · rw [mem_ofPred_eq, Real.dist_eq] at hj
    linarith [abs_sub_abs_le_abs_sub (x j) L]

theorem TendstoPStat.exists_hasPDensity_one_bddAbove_norm {P : PowerSeriesMethod} {E : Type*}
    [SeminormedAddCommGroup E] {x : ℕ → E} {L : E} (hx : P.TendstoPStat x L) :
    ∃ D : Set ℕ, P.HasPDensity D 1 ∧ ∃ C : ℝ, ∀ j ∈ D, ‖x j‖ ≤ C := by
  refine ⟨{j : ℕ | dist (x j) L < 1}, ?_, ‖L‖ + 1, fun j hj ↦ ?_⟩
  · have hcompl : {j : ℕ | dist (x j) L < 1} = {j : ℕ | 1 ≤ dist (x j) L}ᶜ := by
      ext j; simp [not_le]
    simpa [hcompl] using (hx 1 one_pos).compl
  · rw [mem_ofPred_eq, dist_eq_norm] at hj
    linarith [norm_le_norm_sub_add (x j) L]

end TendstoPStat

section SalatDecomposition

private lemma exists_radius_seq (P : PowerSeriesMethod) (U : ℕ → Set ℕ)
    (hU : ∀ k : ℕ, P.HasPDensity (U k) 0) :
    ∃ r : ℕ → ℝ, (∀ k : ℕ, 0 < r k ∧ ENNReal.ofReal (r k) < P.radius) ∧
      StrictMono r ∧
      (∀ t : ℝ, ENNReal.ofReal t < P.radius → ∃ k : ℕ, t < r k) ∧
      (∀ k : ℕ, ∀ t : ℝ, r k ≤ t → ENNReal.ofReal t < P.radius →
        P.indicatorEval (U k) t / P.eval t < (1 / 2 : ℝ) ^ (k + 1)) := by
  have hev : ∀ k : ℕ, ∃ a : ℝ, (0 < a ∧ ENNReal.ofReal a < P.radius) ∧
      ∀ t : ℝ, a ≤ t → ENNReal.ofReal t < P.radius →
        P.indicatorEval (U k) t / P.eval t < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hlt := (Metric.tendsto_nhds.mp (hU k)) ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    have hboth := hlt.and P.eventually_pos_lt_radius
    rw [tendstoFilter_def] at hboth
    split_ifs at hboth with hR
    · obtain ⟨M, hM⟩ := eventually_atTop.mp hboth
      refine ⟨max M 1, ⟨lt_of_lt_of_le zero_lt_one (le_max_right M 1), hR ▸ ENNReal.ofReal_lt_top⟩,
        fun t ht _ ↦ ?_⟩
      have htM := (hM t ((le_max_left M 1).trans ht)).1
      rw [Real.dist_eq, sub_zero] at htM
      exact (le_abs_self _).trans_lt htM
    · have hR0 : 0 < P.radius.toReal := ENNReal.toReal_pos (ne_of_gt P.radius_pos) hR
      obtain ⟨b, hbR, hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hboth
      let a : ℝ := (max b 0 + P.radius.toReal) / 2
      have hb_lt : b < P.radius.toReal := mem_Iio.mp hbR
      have ha0 : 0 < a := by dsimp only [a]; linarith [le_max_right b 0, hR0]
      have haR : a < P.radius.toReal := by dsimp only [a]; linarith [max_lt hb_lt hR0]
      have hba : b < a := by dsimp only [a]; linarith [le_max_left b 0, max_lt hb_lt hR0]
      refine ⟨a, ⟨ha0, (ENNReal.ofReal_lt_iff_lt_toReal ha0.le hR).mpr haR⟩, fun t hat htR ↦ ?_⟩
      have ht_lt : t < P.radius.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (ha0.le.trans hat) hR).mp htR
      have htb := (hb ⟨hba.trans_le hat, ht_lt⟩).1
      rw [Real.dist_eq, sub_zero] at htb
      exact (le_abs_self _).trans_lt htb
  choose a ha_dom ha_bnd using hev
  by_cases hR : P.radius = ⊤
  · let r : ℕ → ℝ := Nat.rec (a 0) fun k prev ↦ max (prev + 1) (a (k + 1))
    have hr_dom : ∀ k : ℕ, 0 < r k ∧ ENNReal.ofReal (r k) < P.radius := by
      intro k; induction k with
      | zero => exact ha_dom 0
      | succ k ih =>
        exact ⟨lt_of_lt_of_le (add_pos ih.1 zero_lt_one) (le_max_left _ _),
          hR ▸ ENNReal.ofReal_lt_top⟩
    have hr_succ : ∀ k : ℕ, r k + 1 ≤ r (k + 1) := fun k ↦ le_max_left _ _
    have hr_ge_a : ∀ k : ℕ, a k ≤ r k := by
      intro k; cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦ by linarith [hr_succ k]
    have hr_unbdd : ∀ t : ℝ, ENNReal.ofReal t < P.radius → ∃ k : ℕ, t < r k := fun t _ ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (t - r 0)
      have hrec : ∀ n : ℕ, r 0 + n ≤ r n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn => push_cast; linarith [hr_succ n]
      exact ⟨k, by linarith [hrec k]⟩
    exact ⟨r, hr_dom, hr_mono, hr_unbdd,
      fun k t hkt htR ↦ ha_bnd k t ((hr_ge_a k).trans hkt) htR⟩
  · have hR0 : 0 < P.radius.toReal := ENNReal.toReal_pos (ne_of_gt P.radius_pos) hR
    have ha_lt_toReal : ∀ k : ℕ, a k < P.radius.toReal := fun k ↦
      (ENNReal.ofReal_lt_iff_lt_toReal (ha_dom k).1.le hR).mp (ha_dom k).2
    let r : ℕ → ℝ := Nat.rec (a 0) fun k prev ↦ max ((prev + P.radius.toReal) / 2) (a (k + 1))
    have hr_pos_lt : ∀ k : ℕ, 0 < r k ∧ r k < P.radius.toReal := by
      intro k; induction k with
      | zero => exact ⟨(ha_dom 0).1, ha_lt_toReal 0⟩
      | succ k ih =>
        refine ⟨lt_of_lt_of_le (ha_dom (k + 1)).1 (le_max_right _ _),
          max_lt (by linarith) (ha_lt_toReal (k + 1))⟩
    have hr_dom : ∀ k : ℕ, 0 < r k ∧ ENNReal.ofReal (r k) < P.radius := fun k ↦
      ⟨(hr_pos_lt k).1, (ENNReal.ofReal_lt_iff_lt_toReal (hr_pos_lt k).1.le hR).mpr (hr_pos_lt k).2⟩
    have hr_mid : ∀ k : ℕ, (r k + P.radius.toReal) / 2 ≤ r (k + 1) := fun k ↦ le_max_left _ _
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦ by
      linarith [(hr_pos_lt k).2, hr_mid k]
    have hr_ge_a : ∀ k : ℕ, a k ≤ r k := by
      intro k; cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hr_gap : ∀ k : ℕ, P.radius.toReal - r k ≤ (P.radius.toReal - r 0) * (1 / 2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]; linarith [hr_mid k]
    have hr_unbdd : ∀ t : ℝ, ENNReal.ofReal t < P.radius → ∃ k : ℕ, t < r k := fun t htR ↦ by
      have ht_lt : t < P.radius.toReal := by
        by_cases ht0 : 0 ≤ t
        · exact (ENNReal.ofReal_lt_iff_lt_toReal ht0 hR).mp htR
        · exact (not_le.mp ht0).trans hR0
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr ht_lt)
        (sub_pos.mpr (hr_pos_lt 0).2)) (by norm_num : (1 / 2 : ℝ) < 1)
      have hmul : (P.radius.toReal - r 0) * (1 / 2 : ℝ) ^ k < P.radius.toReal - t :=
        (lt_div_iff₀' (sub_pos.mpr (hr_pos_lt 0).2)).mp hk
      exact ⟨k, by linarith [hr_gap k]⟩
    exact ⟨r, hr_dom, hr_mono, hr_unbdd,
      fun k t hkt htR ↦ ha_bnd k t ((hr_ge_a k).trans hkt) htR⟩

private lemma exists_cutoff_seq (P : PowerSeriesMethod) {r : ℕ → ℝ}
    (hr_dom : ∀ k : ℕ, 0 < r k ∧ ENNReal.ofReal (r k) < P.radius) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ N : ℕ → ℕ, N 0 = 0 ∧ StrictMono N ∧
      ∀ k : ℕ, ∑' j : ℕ, P.s (j + N (k + 1)) * r (k + 1) ^ (j + N (k + 1)) ≤
        c₀ * (1 / 2 : ℝ) ^ (k + 1) := by
  have hcut : ∀ k : ℕ, ∃ M : ℕ,
      ∑' j : ℕ, P.s (j + M) * r (k + 1) ^ (j + M) ≤ c₀ * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have htend : Tendsto (fun M : ℕ ↦ ∑' j : ℕ, P.s (j + M) * r (k + 1) ^ (j + M))
        atTop (𝓝 0) :=
      tendsto_sum_nat_add fun j ↦ P.s j * r (k + 1) ^ j
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (c₀ * (1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    refine ⟨M, ?_⟩
    have hle := hM M le_rfl
    rw [Real.dist_eq, sub_zero] at hle
    exact (le_abs_self _).trans hle.le
  choose M hM using hcut
  let N : ℕ → ℕ := Nat.rec 0 fun k prev ↦ max (prev + 1) (M k)
  refine ⟨N, rfl, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_left _ _), fun k ↦ ?_⟩
  have hNM : M k ≤ N (k + 1) := le_max_right _ _
  have hsum := P.summable_term (hr_dom (k + 1)).1.le (hr_dom (k + 1)).2
  have hb : Summable fun j : ℕ ↦ P.s (j + M k) * r (k + 1) ^ (j + M k) :=
    (summable_nat_add_iff (M k)).mpr hsum
  have hsplit := hb.sum_add_tsum_nat_add (N (k + 1) - M k)
  have hhead_nn : 0 ≤ ∑ j ∈ Finset.range (N (k + 1) - M k),
      P.s (j + M k) * r (k + 1) ^ (j + M k) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.nonneg _) (pow_nonneg (hr_dom (k + 1)).1.le _)
  have htail_eq : (∑' j : ℕ, P.s (j + N (k + 1)) * r (k + 1) ^ (j + N (k + 1))) =
      ∑' j : ℕ, P.s (j + (N (k + 1) - M k) + M k) * r (k + 1) ^ (j + (N (k + 1) - M k) + M k) :=
    tsum_congr fun j ↦ by rw [Nat.add_assoc, Nat.sub_add_cancel hNM]
  linarith [hM k]

/-- **Šalát-type decomposition theorem**: If `P` is regular, a sequence `x : ℕ → α`
into any pseudometric space converges $P$-statistically to `L` if and only if there exists
`E ⊆ ℕ` with `P.HasPDensity E 0` such that `x` converges to `L` along `atTop ⊓ 𝓟 Eᶜ`. -/
theorem tendstoPStat_iff_exists_hasPDensity_zero_tendsto {α : Type*} [PseudoMetricSpace α]
    {P : PowerSeriesMethod} (hP : P.IsRegular) (x : ℕ → α) (L : α) :
    P.TendstoPStat x L ↔ ∃ E : Set ℕ, P.HasPDensity E 0 ∧ Tendsto x (atTop ⊓ 𝓟 Eᶜ) (𝓝 L) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let U : ℕ → Set ℕ := fun k ↦ {j : ℕ | 1 / ((k : ℝ) + 1) ≤ dist (x j) L}
    have hU_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → U k₁ ⊆ U k₂ := fun {k₁ k₂} h j hj ↦ by
      simp only [U, mem_ofPred_eq] at hj ⊢
      have hdiv : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact hdiv.trans hj
    obtain ⟨r, hr_dom, hr_mono, hr_unbdd, hr_bnd⟩ :=
      exists_radius_seq P U fun k ↦ hx _ (by positivity)
    let c₀ : ℝ := P.eval (r 0)
    have hc₀ : 0 < c₀ := P.eval_pos (hr_dom 0).1 (hr_dom 0).2
    obtain ⟨N, hN0, hN_mono, hN_tail⟩ := exists_cutoff_seq P hr_dom hc₀
    let E : Set ℕ := {j : ℕ | ∃ k : ℕ, N k ≤ j ∧ j < N (k + 1) ∧ j ∈ U k}
    refine ⟨E, ?_, ?_⟩
    · rw [hasPDensity_def, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4))
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hhead_tend : Tendsto (fun t ↦ ∑ j ∈ Finset.range (N m), P.s j * t ^ j / P.eval t)
          P.tendstoFilter (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range (N m)) fun j _ ↦ hP.tendsto_div j
      have hhead_ev : ∀ᶠ t in P.tendstoFilter,
          (∑ j ∈ Finset.range (N m), P.s j * t ^ j / P.eval t) < ε / 2 :=
        (Metric.tendsto_nhds.mp hhead_tend (ε / 2) (half_pos hε)).mono fun t ht ↦ by
          rw [Real.dist_eq, sub_zero] at ht; exact (le_abs_self _).trans_lt ht
      have hrm_ev : ∀ᶠ t in P.tendstoFilter, r m ≤ t := by
        rw [tendstoFilter_def]
        split_ifs with hR
        · exact eventually_ge_atTop (r m)
        · filter_upwards [Ico_mem_nhdsLT
            ((ENNReal.ofReal_lt_iff_lt_toReal (hr_dom m).1.le hR).mp (hr_dom m).2)] with t ht
          exact ht.1
      filter_upwards [P.eventually_pos_lt_radius, hrm_ev, hhead_ev] with t ⟨ht0, htR⟩ htm hhead
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (P.indicatorEval_nonneg E ht0.le) (P.eval_pos ht0 htR).le)]
      have hsum_t := P.summable_term ht0.le htR
      have hpos_t := P.eval_pos ht0 htR
      have hc₀_le : c₀ ≤ P.eval t :=
        P.monotoneOn_eval ⟨(hr_dom 0).1.le, (hr_dom 0).2⟩ ⟨ht0.le, htR⟩
          ((hr_mono.monotone (Nat.zero_le m)).trans htm)
      let p : ℕ → Prop := fun k ↦ t < r k
      have hp_ex : ∃ k : ℕ, p k := hr_unbdd t htR
      let k_hi : ℕ := Nat.find hp_ex
      have hk_hi : t < r k_hi := Nat.find_spec hp_ex
      have hm_lt_khi : m < k_hi := by
        by_contra hnot
        have h1 : t < r m := hk_hi.trans_le (hr_mono.monotone (not_lt.mp hnot))
        linarith
      have hE_sub : E ⊆ (Finset.range (N m) : Set ℕ) ∪
          (⋃ k ∈ Finset.Ico m k_hi, U k) ∪ {j : ℕ | N k_hi ≤ j} := by
        intro j hj
        obtain ⟨k, hk1, hk2, hkU⟩ := hj
        by_cases hkm : k < m
        · have hjNm : j < N m := hk2.trans_le (hN_mono.monotone hkm)
          exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hjNm)))
        · have hm_le_k : m ≤ k := not_lt.mp hkm
          by_cases hkk : k < k_hi
          · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hm_le_k, hkk⟩) hkU))
          · exact Or.inr ((hN_mono.monotone (not_lt.mp hkk)).trans hk1)
      have hind_le : P.indicatorEval E t ≤
          P.indicatorEval (Finset.range (N m)) t +
            (∑ k ∈ Finset.Ico m k_hi, P.indicatorEval (U k) t) +
            P.indicatorEval {j : ℕ | N k_hi ≤ j} t := by
        have h1 := P.indicatorEval_mono hE_sub ht0.le htR
        have h2 := P.indicatorEval_union_le
          ((Finset.range (N m) : Set ℕ) ∪ ⋃ k ∈ Finset.Ico m k_hi, U k)
          {j : ℕ | N k_hi ≤ j} ht0.le htR
        have h3 := P.indicatorEval_union_le (Finset.range (N m))
          (⋃ k ∈ Finset.Ico m k_hi, U k) ht0.le htR
        have h4 := P.indicatorEval_biUnion_finset_le (Finset.Ico m k_hi) U ht0.le htR
        linarith
      have hfin_eq : P.indicatorEval (Finset.range (N m)) t =
          ∑ j ∈ Finset.range (N m), P.s j * t ^ j := by
        rw [indicatorEval_def]
        refine tsum_eq_sum (fun j hj ↦ ?_) |>.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
        · exact Set.indicator_of_notMem (by simpa [Finset.mem_coe] using hj) _
        · exact Set.indicator_of_mem (by simpa [Finset.mem_coe] using hj) _
      have htail_eq : P.indicatorEval {j : ℕ | N k_hi ≤ j} t =
          ∑' j : ℕ, P.s (j + N k_hi) * t ^ (j + N k_hi) := by
        classical
        rw [indicatorEval_def, ← ((P.summable_indicatorTerm {j : ℕ | N k_hi ≤ j}
          ht0.le htR).sum_add_tsum_nat_add (N k_hi))]
        have hhead0 : ∑ j ∈ Finset.range (N k_hi),
            ({j : ℕ | N k_hi ≤ j} : Set ℕ).indicator (fun k ↦ P.s k * t ^ k) j = 0 :=
          Finset.sum_eq_zero fun j hj ↦
            Set.indicator_of_notMem (by simp [Finset.mem_range.mp hj]) _
        rw [hhead0, zero_add]
        exact tsum_congr fun j ↦ Set.indicator_of_mem (by simp) _
      have htail_bnd : P.indicatorEval {j : ℕ | N k_hi ≤ j} t ≤
          P.eval t * (1 / 2 : ℝ) ^ k_hi := by
        obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k_hi ≠ 0)
        rw [hk₀]
        have ht_le_rk : t ≤ r (k₀ + 1) := (hk₀ ▸ hk_hi).le
        rw [hk₀] at htail_eq
        rw [htail_eq]
        have hcomp := ((summable_nat_add_iff (N (k₀ + 1))).mpr hsum_t).tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ht0.le ht_le_rk _) (P.nonneg _))
          ((summable_nat_add_iff (N (k₀ + 1))).mpr
            (P.summable_term (hr_dom (k₀ + 1)).1.le (hr_dom (k₀ + 1)).2))
        exact (hcomp.trans (hN_tail k₀)).trans (mul_le_mul_of_nonneg_right hc₀_le (by positivity))
      have hmid_bnd : ∑ k ∈ Finset.Ico m k_hi, P.indicatorEval (U k) t / P.eval t ≤
          (1 / 2 : ℝ) ^ m := by
        have hterm_le : ∀ k ∈ Finset.Ico m k_hi,
            P.indicatorEval (U k) t / P.eval t ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k hk ↦ by
          have hk_lt : k < k_hi := (Finset.mem_Ico.mp hk).2
          have hrk_le : r k ≤ t := not_lt.mp (Nat.find_min hp_ex hk_lt)
          exact (hr_bnd k t hrk_le htR).le
        have hsum_le : ∑ k ∈ Finset.Ico m k_hi, P.indicatorEval (U k) t / P.eval t ≤
            ∑ k ∈ Finset.Ico m k_hi, (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum hterm_le
        have hgeom : ∑ k ∈ Finset.Ico m k_hi, (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ m := by
          have hsh : ∑ k ∈ Finset.Ico m k_hi, (1 / 2 : ℝ) ^ (k + 1) =
              ∑ j ∈ Finset.range (k_hi - m), (1 / 2 : ℝ) ^ (m + 1 + j) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ by ring_nf
          rw [hsh]
          have hfac : (∑ j ∈ Finset.range (k_hi - m), (1 / 2 : ℝ) ^ (m + 1 + j)) =
              (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k_hi - m), (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hgeom_eq : ((1 / 2 : ℝ) ^ (k_hi - m) - 1) / (1 / 2 - 1) =
              2 * (1 - (1 / 2 : ℝ) ^ (k_hi - m)) := by ring
          rw [hgeom_eq]
          have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ (k_hi - m) := by positivity
          have hpowm : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
          nlinarith
        exact hsum_le.trans hgeom
      have hdiv_le : P.indicatorEval E t / P.eval t ≤
          (∑ j ∈ Finset.range (N m), P.s j * t ^ j / P.eval t) +
            (∑ k ∈ Finset.Ico m k_hi, P.indicatorEval (U k) t / P.eval t) +
            (1 / 2 : ℝ) ^ k_hi := by
        rw [← Finset.sum_div, ← Finset.sum_div, div_le_iff₀ hpos_t]
        calc
          P.indicatorEval E t ≤ P.indicatorEval (Finset.range (N m)) t +
              (∑ k ∈ Finset.Ico m k_hi, P.indicatorEval (U k) t) +
              P.indicatorEval {j : ℕ | N k_hi ≤ j} t := hind_le
          _ ≤ (∑ j ∈ Finset.range (N m), P.s j * t ^ j) +
              (∑ k ∈ Finset.Ico m k_hi, P.indicatorEval (U k) t) +
              P.eval t * (1 / 2 : ℝ) ^ k_hi := by linarith [hfin_eq, htail_bnd]
          _ = _ := by
              rw [add_mul, add_mul, div_mul_cancel₀ _ hpos_t.ne',
                div_mul_cancel₀ _ hpos_t.ne', mul_comm (P.eval t)]
      have hpow_khi : (1 / 2 : ℝ) ^ k_hi ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_lt_khi.le
      linarith
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < ε * (m : ℝ) := (div_lt_iff₀' hε).mp hm
        nlinarith
      rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
      refine ⟨N m, fun j hj hjEc ↦ ?_⟩
      have hjN : ∃ k : ℕ, m ≤ k ∧ N k ≤ j ∧ j < N (k + 1) := by
        let Q : ℕ → Prop := fun k ↦ j < N k
        have hQ : ∃ k : ℕ, Q k := by
          obtain ⟨k, hk⟩ := exists_nat_gt (j : ℝ)
          refine ⟨k, lt_of_lt_of_le ?_ (hN_mono.id_le k)⟩
          exact_mod_cast hk
        let k₁ : ℕ := Nat.find hQ
        have hk₁_lt : j < N k₁ := Nat.find_spec hQ
        have hk₁_ne : k₁ ≠ 0 := by
          intro h0
          rw [h0, hN0] at hk₁_lt
          omega
        obtain ⟨k, hk₁⟩ := Nat.exists_eq_succ_of_ne_zero hk₁_ne
        rw [hk₁] at hk₁_lt
        have hNk_le : N k ≤ j := not_lt.mp (Nat.find_min hQ (by omega : k < k₁))
        have hmk : m ≤ k := by
          by_contra hnot
          have hk1_le : k + 1 ≤ m := by omega
          have hj_lt : j < N m := hk₁_lt.trans_le (hN_mono.monotone hk1_le)
          omega
        exact ⟨k, hmk, hNk_le, hk₁_lt⟩
      obtain ⟨k, hmk, hNk, hNk1⟩ := hjN
      have hjU : j ∉ U k := fun hjU ↦ hjEc ⟨k, hNk, hNk1, hjU⟩
      simp only [U, mem_ofPred_eq, not_le] at hjU
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact hjU.trans (hdiv.trans_lt hm_lt)
  · rintro ⟨E, hE, hx⟩ ε hε
    simp only [Metric.tendsto_nhds, Filter.eventually_inf_principal, Filter.eventually_atTop] at hx
    obtain ⟨N, hN⟩ := hx ε hε
    have hsub : {j : ℕ | ε ≤ dist (x j) L} ⊆ E ∪ (Finset.range N : Set ℕ) := by
      intro j hj
      by_cases hjE : j ∈ E
      · exact Or.inl hjE
      · refine Or.inr ?_
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        exact (not_lt.mpr (mem_ofPred_eq.mp hj)) (hN j (not_lt.mp hge) hjE)
    exact (hE.union_zero (hP.hasPDensity_finite_zero (Finset.finite_toSet _))).zero_of_subset hsub

/-- Subtype subsequence version of the Šalát-type decomposition theorem
(`Tendsto (fun j : ↥Eᶜ ↦ x j) atTop (𝓝 L)`), where `Eᶜ` is guaranteed infinite and nonempty
whenever `P.HasPDensity E 0`. -/
theorem exists_hasPDensity_zero_tendsto_subtype {α : Type*} [PseudoMetricSpace α]
    {P : PowerSeriesMethod} (hP : P.IsRegular) {x : ℕ → α} {L : α} (hx : P.TendstoPStat x L) :
    ∃ E : Set ℕ, P.HasPDensity E 0 ∧ Eᶜ.Infinite ∧
      Tendsto (fun j : ↥Eᶜ ↦ x j) atTop (𝓝 L) := by
  obtain ⟨E, hE, ht⟩ := (tendstoPStat_iff_exists_hasPDensity_zero_tendsto hP x L).mp hx
  have hEinf : Eᶜ.Infinite := hP.infinite_compl_of_hasPDensity_zero hE
  refine ⟨E, hE, hEinf, ?_⟩
  have ht' := Metric.tendsto_nhds.mp ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp (ht' ε hε))
  obtain ⟨m, hmEc, hmgt⟩ := (hEinf.sdiff (Set.finite_le_nat N)).nonempty
  refine (Filter.eventually_ge_atTop ⟨m, hmEc⟩).mono fun j hj ↦ hN j.1 ?_ j.2
  exact le_of_lt ((not_le.mp (by simpa using hmgt)).trans_le hj)

end SalatDecomposition

section ConcreteMethods

private lemma one_le_ofScalars_radius_of_le_one {s : ℕ → ℝ}
    (h0 : ∀ j : ℕ, 0 ≤ s j) (h1 : ∀ j : ℕ, s j ≤ 1) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ s).radius := by
  refine (FormalMultilinearSeries.ofScalars ℝ s).le_radius_of_bound (r := 1) 1 fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (h0 n)]
  simpa using h1 n

private lemma parity_radius_eq_one {s : ℕ → ℝ} (h0 : ∀ j : ℕ, 0 ≤ s j) (h1 : ∀ j : ℕ, s j ≤ 1)
    (hodd : ∀ k : ℕ, s (2 * k + 1) = 1) :
    (FormalMultilinearSeries.ofScalars ℝ s).radius = 1 := by
  refine le_antisymm ?_ (one_le_ofScalars_radius_of_le_one h0 h1)
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hsum : Summable fun j : ℕ ↦ s j * (r : ℝ) ^ j := by
    simpa [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (h0 _)] using
      (FormalMultilinearSeries.ofScalars ℝ s).summable_norm_mul_pow hr
  have hodd_sum : Summable fun k : ℕ ↦ ((r : ℝ) ^ 2) ^ k := by
    have hcomp := (hsum.comp_injective fun a b hab ↦ by omega :
      Summable fun k : ℕ ↦ s (2 * k + 1) * (r : ℝ) ^ (2 * k + 1))
    have hsc : Summable fun k : ℕ ↦ (r : ℝ) * ((r : ℝ) ^ 2) ^ k :=
      hcomp.congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [hodd k, one_mul, pow_add, pow_one, pow_mul, mul_comm]
    by_cases hr0 : (r : ℝ) = 0
    · simp [hr0]
    · simpa [inv_mul_cancel_left₀ hr0] using hsc.mul_left (r : ℝ)⁻¹
  have hlt1 : (r : ℝ) ^ 2 < 1 := by
    by_contra hge
    have hge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hodd_sum.tendsto_atTop_zero
      (Eventually.of_forall fun k ↦ one_le_pow₀ (not_lt.mp hge))
    linarith
  have hr_lt1 : (r : ℝ) < 1 := by nlinarith [r.coe_nonneg]
  exact_mod_cast hr_lt1.le

private lemma borel_radius_eq_top :
    (FormalMultilinearSeries.ofScalars ℝ (fun j : ℕ ↦ (j.factorial : ℝ)⁻¹)).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _ ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hlim.congr fun n ↦ ?_
    have hnfac : ((n.factorial : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Nat.factorial_succ, Nat.cast_mul, mul_inv,
      mul_div_cancel_right₀ _ hnfac, Nat.cast_add, Nat.cast_one]

/-- The Abel power series method `s_j = 1`, with radius `R = 1` and `eval t = (1 - t)⁻¹`. -/
def abelMethod : PowerSeriesMethod :=
  PowerSeriesMethod.ofZeroPos (fun _ ↦ 1) zero_lt_one (fun _ ↦ zero_le_one) <|
    zero_lt_one.trans_le
      ((FormalMultilinearSeries.ofScalars ℝ (fun _ : ℕ ↦ (1 : ℝ))).le_radius_of_bound
        (r := 1) 1 fun _ ↦ by
          rw [FormalMultilinearSeries.ofScalars_norm, norm_one, NNReal.coe_one, one_pow, mul_one])

@[simp, grind =] theorem abelMethod_s (j : ℕ) : abelMethod.s j = 1 := by rfl

theorem abelMethod_radius : abelMethod.radius = 1 := by
  change (FormalMultilinearSeries.ofScalars ℝ (fun _ : ℕ ↦ (1 : ℝ))).radius = 1
  have hr := FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℝ
    (fun _ : ℕ ↦ (1 : ℝ)) (r := 1) one_ne_zero (by simp)
  simpa using hr

theorem abelMethod_tendstoFilter : abelMethod.tendstoFilter = 𝓝[<] (1 : ℝ) := by
  rw [PowerSeriesMethod.tendstoFilter_def, abelMethod_radius]
  simp

theorem abelMethod_eval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : abelMethod.eval t = (1 - t)⁻¹ := by
  rw [PowerSeriesMethod.eval_def]
  simpa using tsum_geometric_of_lt_one ht0 ht1

theorem isRegular_abelMethod : abelMethod.IsRegular := by
  rw [PowerSeriesMethod.isRegular_iff_forall_tendsto_div]
  intro j
  rw [abelMethod_tendstoFilter]
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * t ^ j) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) * t ^ j) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
  rw [abelMethod_s, one_mul, abelMethod_eval ht0.le ht1, div_inv_eq_mul]
  ring

/-- The Borel exponential power series method `s_j = 1 / j!`, with radius `R = ∞`. -/
noncomputable def borelMethod : PowerSeriesMethod :=
  PowerSeriesMethod.ofZeroPos (fun j ↦ (j.factorial : ℝ)⁻¹) (by simp) (fun j ↦ by positivity) <|
    zero_lt_one.trans_le ((FormalMultilinearSeries.ofScalars ℝ
      (fun j : ℕ ↦ (j.factorial : ℝ)⁻¹)).le_radius_of_bound (r := 1) 1 fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (by positivity),
          NNReal.coe_one, one_pow, mul_one]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)))

@[simp, grind =] theorem borelMethod_s (j : ℕ) : borelMethod.s j = (j.factorial : ℝ)⁻¹ := by rfl

theorem borelMethod_radius : borelMethod.radius = ⊤ := borel_radius_eq_top

theorem borelMethod_tendstoFilter : borelMethod.tendstoFilter = atTop :=
  borelMethod.tendstoFilter_eq_atTop borelMethod_radius

theorem borelMethod_eval (t : ℝ) : borelMethod.eval t = Real.exp t := by
  rw [PowerSeriesMethod.eval_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun j ↦ by simp [borelMethod_s, div_eq_inv_mul]

theorem isRegular_borelMethod : borelMethod.IsRegular := by
  rw [PowerSeriesMethod.isRegular_iff_forall_tendsto_div]
  intro j
  rw [borelMethod_tendstoFilter]
  have hlim : Tendsto (fun t : ℝ ↦ ((j.factorial : ℝ)⁻¹ * (t ^ j * Real.exp (-t))))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).const_mul (j.factorial : ℝ)⁻¹
  refine hlim.congr fun t ↦ ?_
  rw [borelMethod_eval, borelMethod_s, Real.exp_neg, div_eq_mul_inv, mul_assoc]

/-- The parity power series method (`s_{2k} = 0`, `s_{2k+1} = 1`),
with `s 0 = 0`, radius `R = 1`, and `eval t = t / (1 - t ^ 2)`. -/
noncomputable def parityMethod : PowerSeriesMethod :=
  PowerSeriesMethod.ofSummablePos
    (fun j ↦ if Odd j then 1 else 0)
    (fun j ↦ by split_ifs <;> norm_num)
    ⟨1, by simp⟩
    (r := 1 / 2)
    (by norm_num)
    (Summable.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ mul_le_of_le_one_left (by positivity) (by split_ifs <;> norm_num))
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))

@[simp, grind =] theorem parityMethod_s (j : ℕ) :
    parityMethod.s j = if Odd j then 1 else 0 := by rfl

theorem parityMethod_radius : parityMethod.radius = 1 :=
  parity_radius_eq_one (fun j ↦ parityMethod.nonneg j)
    (fun j ↦ by rw [parityMethod_s]; split_ifs <;> norm_num)
    (fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd (odd_two_mul_add_one k) h)

theorem parityMethod_tendstoFilter : parityMethod.tendstoFilter = 𝓝[<] (1 : ℝ) := by
  rw [PowerSeriesMethod.tendstoFilter_def, parityMethod_radius]; simp

theorem parityMethod_eval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    parityMethod.eval t = t / (1 - t ^ 2) := by
  have ht_rad : ENNReal.ofReal t < parityMethod.radius :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht0 (by rw [parityMethod_radius]; simp)).mpr
      (by simpa [parityMethod_radius] using ht1)
  have hsum := parityMethod.summable_term ht0 ht_rad
  have hodd : Summable fun k : ℕ ↦ parityMethod.s (2 * k + 1) * t ^ (2 * k + 1) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have heven : Summable fun k : ℕ ↦ parityMethod.s (2 * k) * t ^ (2 * k) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have hts :
      ∑' k : ℕ, parityMethod.s (2 * k + 1) * t ^ (2 * k + 1) = t / (1 - t ^ 2) := by
    have hhas : HasSum (fun k : ℕ ↦ t * (t ^ 2) ^ k) (t / (1 - t ^ 2)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one (sq_nonneg t) (by nlinarith)).mul_left t
    rw [← hhas.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hodd_k : (if Odd (2 * k + 1) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (odd_two_mul_add_one k) h
    rw [parityMethod_s, hodd_k, one_mul, pow_add, pow_one, pow_mul, mul_comm]
  have heven_eq : ∑' k : ℕ, parityMethod.s (2 * k) * t ^ (2 * k) = 0 := by
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    have heven_k : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
    rw [parityMethod_s, ite_eq_right_iff.mpr fun h ↦ absurd h heven_k, zero_mul]
  rw [PowerSeriesMethod.eval_def, ← tsum_even_add_odd heven hodd, heven_eq, zero_add, hts]

theorem isRegular_parityMethod : parityMethod.IsRegular := by
  rw [PowerSeriesMethod.isRegular_iff_forall_tendsto_div]
  intro j
  rw [parityMethod_tendstoFilter]
  by_cases hj : Odd j
  · have hlim : Tendsto (fun t : ℝ ↦ t ^ (j - 1) * (1 - t ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (j - 1) * (1 - t ^ 2)) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    rw [parityMethod_s, ite_eq_left_iff.mpr fun h ↦ (h hj).elim, one_mul,
      parityMethod_eval ht0.le ht1]
    obtain ⟨m, rfl⟩ := hj
    have hk : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hk, div_div_eq_mul_div, eq_comm]
    calc
      t ^ (2 * m + 1) * (1 - t ^ 2) / t
          = t ^ (2 * m) * (1 - t ^ 2) * t / t := by rw [pow_succ]; ring
      _ = t ^ (2 * m) * (1 - t ^ 2) := mul_div_cancel_right₀ _ ht0.ne'
  · exact tendsto_const_nhds.congr fun t ↦ by simp [parityMethod_s, hj]

theorem parityMethod_hasPDensity_even_zero : parityMethod.HasPDensity {j : ℕ | Even j} 0 := by
  rw [PowerSeriesMethod.hasPDensity_def]
  refine tendsto_const_nhds.congr fun t ↦ ?_
  have h0 : parityMethod.indicatorEval {j : ℕ | Even j} t = 0 := by
    classical
    rw [PowerSeriesMethod.indicatorEval_def]
    refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    by_cases hj : Even j
    · simp [hj, Nat.not_odd_iff_even.mpr hj]
    · exact Set.indicator_of_notMem (by simpa using hj) _
  rw [h0, zero_div]

/-- Positive-constant-term variant of the parity method (`s 0 = 1`, `s_{2k+2} = 0`, `s_{2k+1} = 1`),
literally satisfying `s 0 > 0` while assigning density `0` to `{j | Even j}`. -/
def parityMethodZeroPos : PowerSeriesMethod :=
  PowerSeriesMethod.ofZeroPos
    (fun j ↦ if j = 0 ∨ Odd j then 1 else 0)
    (by simp)
    (fun j ↦ by split_ifs <;> norm_num) <|
    zero_lt_one.trans_le ((FormalMultilinearSeries.ofScalars ℝ
      (fun j : ℕ ↦ if j = 0 ∨ Odd j then (1 : ℝ) else 0)).le_radius_of_bound (r := 1) 1 fun _ ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm,
          Real.norm_of_nonneg (by split_ifs <;> norm_num), NNReal.coe_one, one_pow, mul_one]
        split_ifs <;> norm_num)

@[simp, grind =] theorem parityMethodZeroPos_s (j : ℕ) :
    parityMethodZeroPos.s j = if j = 0 ∨ Odd j then 1 else 0 := by rfl

theorem parityMethodZeroPos_radius : parityMethodZeroPos.radius = 1 :=
  parity_radius_eq_one (fun j ↦ parityMethodZeroPos.nonneg j)
    (fun j ↦ by rw [parityMethodZeroPos_s]; split_ifs <;> norm_num)
    (fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (odd_two_mul_add_one k)) h)

theorem parityMethodZeroPos_tendstoFilter :
    parityMethodZeroPos.tendstoFilter = 𝓝[<] (1 : ℝ) := by
  rw [PowerSeriesMethod.tendstoFilter_def, parityMethodZeroPos_radius]; simp

theorem parityMethodZeroPos_eval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    parityMethodZeroPos.eval t = 1 + t / (1 - t ^ 2) := by
  have ht_rad : ENNReal.ofReal t < parityMethodZeroPos.radius :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht0 (by rw [parityMethodZeroPos_radius]; simp)).mpr
      (by simpa [parityMethodZeroPos_radius] using ht1)
  have hsum := parityMethodZeroPos.summable_term ht0 ht_rad
  have hodd : Summable fun k : ℕ ↦ parityMethodZeroPos.s (2 * k + 1) * t ^ (2 * k + 1) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have heven : Summable fun k : ℕ ↦ parityMethodZeroPos.s (2 * k) * t ^ (2 * k) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have hts_odd :
      ∑' k : ℕ, parityMethodZeroPos.s (2 * k + 1) * t ^ (2 * k + 1) = t / (1 - t ^ 2) := by
    have hhas : HasSum (fun k : ℕ ↦ t * (t ^ 2) ^ k) (t / (1 - t ^ 2)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one (sq_nonneg t) (by nlinarith)).mul_left t
    rw [← hhas.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hodd_k : (if 2 * k + 1 = 0 ∨ Odd (2 * k + 1) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (odd_two_mul_add_one k)) h
    rw [parityMethodZeroPos_s, hodd_k, one_mul, pow_add, pow_one, pow_mul, mul_comm]
  have hts_even : ∑' k : ℕ, parityMethodZeroPos.s (2 * k) * t ^ (2 * k) = 1 := by
    rw [tsum_eq_single 0]
    · simp [parityMethodZeroPos_s]
    · intro k hk
      simp [parityMethodZeroPos_s, hk, Nat.not_odd_iff_even.mpr (even_two_mul k)]
  rw [PowerSeriesMethod.eval_def, ← tsum_even_add_odd heven hodd, hts_even, hts_odd]

theorem isRegular_parityMethodZeroPos : parityMethodZeroPos.IsRegular := by
  rw [PowerSeriesMethod.isRegular_iff_forall_tendsto_div]
  intro j
  rw [parityMethodZeroPos_tendstoFilter]
  have hlim : Tendsto (fun t : ℝ ↦ (parityMethodZeroPos.s j * t ^ j) *
      ((1 - t ^ 2) / (1 - t ^ 2 + t))) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (parityMethodZeroPos.s j * t ^ j) *
        ((1 - t ^ 2) / (1 - t ^ 2 + t))) 1 := by
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      norm_num
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
  rw [parityMethodZeroPos_eval ht0.le ht1]
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hden : 1 - t ^ 2 + t ≠ 0 := by nlinarith
  field_simp [h1t, hden]

/-- The non-convergent parity indicator sequence `x j = if Even j then 1 else 0` is
`parityMethod`-statistically convergent to `0`. -/
theorem parityMethod_tendstoPStat_even_indicator :
    parityMethod.TendstoPStat (fun j : ℕ ↦ if Even j then (1 : ℝ) else 0) 0 := by
  intro ε hε
  refine parityMethod_hasPDensity_even_zero.zero_of_subset fun j hj ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hj ⊢
  by_contra hodd
  simp [hodd] at hj
  linarith

/-- Non-convergent Abel-statistical witness: the square-indicator sequence fails ordinary
convergence yet converges `abelMethod`-statistically to `0`. -/
theorem abelMethod_tendstoPStat_sq_indicator :
    abelMethod.TendstoPStat
        ({j : ℕ | ∃ m : ℕ, j = m ^ 2}.indicator (fun _ ↦ (1 : ℝ))) 0 ∧
      ¬ ∃ L : ℝ, Tendsto
        ({j : ℕ | ∃ m : ℕ, j = m ^ 2}.indicator (fun _ ↦ (1 : ℝ))) atTop (𝓝 L) := by
  let S : Set ℕ := {j : ℕ | ∃ m : ℕ, j = m ^ 2}
  have hS_dens : abelMethod.HasPDensity S 0 := by
    classical
    rw [PowerSeriesMethod.hasPDensity_def, abelMethod_tendstoFilter, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    have hlim_poly : Tendsto (fun t : ℝ ↦ (1 - t) * ((K + 1 : ℕ) : ℝ) +
        (1 - t) / (1 - t ^ (K + 1))) (𝓝[<] 1) (𝓝 (1 / ((K : ℝ) + 1))) := by
      have hfirst : Tendsto (fun t : ℝ ↦ (1 - t) * ((K + 1 : ℕ) : ℝ)) (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) * ((K + 1 : ℕ) : ℝ)) 1 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hgeom : Tendsto (fun t : ℝ ↦ (∑ i ∈ Finset.range (K + 1), t ^ i)⁻¹) (𝓝[<] 1)
          (𝓝 (1 / ((K : ℝ) + 1))) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (∑ i ∈ Finset.range (K + 1), t ^ i)⁻¹) 1 := by
          refine (Continuous.continuousAt (by fun_prop)).inv₀ ?_
          simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          positivity
        simpa [one_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsec : Tendsto (fun t : ℝ ↦ (1 - t) / (1 - t ^ (K + 1))) (𝓝[<] 1)
          (𝓝 (1 / ((K : ℝ) + 1))) := by
        refine hgeom.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
        have hfac : (1 - t) * ∑ i ∈ Finset.range (K + 1), t ^ i = 1 - t ^ (K + 1) := by
          linarith [geom_sum_mul_neg t (K + 1)]
        have hsum_pos : ∑ i ∈ Finset.range (K + 1), t ^ i ≠ 0 := by
          have hpos : (1 : ℝ) ≤ ∑ i ∈ Finset.range (K + 1), t ^ i := by
            simpa [Finset.sum_range_succ'] using
              add_le_add_left (Finset.sum_nonneg fun i _ ↦ pow_nonneg ht0.le (i + 1)) (1 : ℝ)
          linarith
        rw [← hfac]
        field_simp [sub_ne_zero.mpr ht1.ne, hsum_pos]
      simpa using hfirst.add hsec
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[<] 1,
        (1 - t) * ((K + 1 : ℕ) : ℝ) + (1 - t) / (1 - t ^ (K + 1)) < ε :=
      (Metric.tendsto_nhds.mp hlim_poly (ε - 1 / ((K : ℝ) + 1)) (sub_pos.mpr hK)).mono
        fun t ht ↦ by
          rw [Real.dist_eq] at ht
          linarith [(abs_lt.mp ht).2]
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_lt] with t ⟨ht0, ht1⟩ hlt
    have ht_rad : ENNReal.ofReal t < abelMethod.radius :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht0.le (by rw [abelMethod_radius]; simp)).mpr
        (by simpa [abelMethod_radius] using ht1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abelMethod.indicatorEval_nonneg S ht0.le)
      (abelMethod.eval_pos ht0 ht_rad).le)]
    rw [abelMethod_eval ht0.le ht1, div_inv_eq_mul, mul_comm]
    have hsum_sq : Summable fun m : ℕ ↦ t ^ (m ^ 2) := by
      have hterm := abelMethod.summable_term ht0.le ht_rad
      simpa [Function.comp_def, abelMethod_s] using hterm.comp_injective
        fun a b (hab : a ^ 2 = b ^ 2) ↦ Nat.pow_left_injective (by norm_num) hab
    have hind_eq_sq : abelMethod.indicatorEval S t = ∑' m : ℕ, t ^ (m ^ 2) := by
      rw [PowerSeriesMethod.indicatorEval_def]
      have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := fun a b h ↦
        Nat.pow_left_injective (by norm_num) h
      have hsupp : Function.support (S.indicator (fun k ↦ abelMethod.s k * t ^ k)) ⊆
          Set.range (fun m : ℕ ↦ m ^ 2) := by
        intro j hj
        rw [Function.mem_support] at hj
        by_cases hjS : j ∈ S
        · obtain ⟨m, hm⟩ := hjS; exact ⟨m, hm.symm⟩
        · simp [Set.indicator_of_notMem hjS] at hj
      rw [← hinj.tsum_eq hsupp]
      refine tsum_congr fun m ↦ ?_
      have hmS : m ^ 2 ∈ S := ⟨m, rfl⟩
      simp [hmS, abelMethod_s]
    have hsq_le : ∑' m : ℕ, t ^ (m ^ 2) ≤
        ((K + 1 : ℕ) : ℝ) + (1 - t ^ (K + 1))⁻¹ := by
      rw [← hsum_sq.sum_add_tsum_nat_add (K + 1)]
      have hhead : ∑ m ∈ Finset.range (K + 1), t ^ (m ^ 2) ≤ ((K + 1 : ℕ) : ℝ) := by
        calc
          ∑ m ∈ Finset.range (K + 1), t ^ (m ^ 2) ≤ ∑ _m ∈ Finset.range (K + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ pow_le_one₀ ht0.le ht1.le
          _ = ((K + 1 : ℕ) : ℝ) := by simp
      have htail : ∑' m : ℕ, t ^ ((m + (K + 1)) ^ 2) ≤ (1 - t ^ (K + 1))⁻¹ := by
        have hgeom : HasSum (fun m : ℕ ↦ (t ^ (K + 1)) ^ m) (1 - t ^ (K + 1))⁻¹ :=
          hasSum_geometric_of_lt_one (pow_nonneg ht0.le _)
            (pow_lt_one₀ ht0.le ht1 (Nat.succ_ne_zero K))
        rw [← hgeom.tsum_eq]
        refine ((summable_nat_add_iff (K + 1)).mpr hsum_sq).tsum_le_tsum (fun m ↦ ?_)
          hgeom.summable
        rw [← pow_mul]
        exact pow_le_pow_of_le_one ht0.le ht1.le (by nlinarith)
      linarith
    have hmul_le : (abelMethod.indicatorEval S t) * (1 - t) ≤
        (1 - t) * ((K + 1 : ℕ) : ℝ) + (1 - t) / (1 - t ^ (K + 1)) := by
      rw [hind_eq_sq, mul_comm, div_eq_mul_inv]
      simpa [mul_add] using mul_le_mul_of_nonneg_left hsq_le (sub_nonneg.mpr ht1.le)
    linarith
  refine ⟨fun ε hε ↦ hS_dens.zero_of_subset fun j hj ↦ ?_, ?_⟩
  · simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hj
    by_contra hjS
    simp only [S, Set.indicator_of_notMem hjS, abs_zero] at hj
    linarith
  · rintro ⟨L, hL⟩
    have h1 : ∀ k : ℕ, ∃ j ≥ k, S.indicator (fun _ ↦ (1 : ℝ)) j = 1 := fun k ↦
      ⟨k ^ 2, Nat.le_self_pow (by norm_num) k,
        Set.indicator_of_mem (⟨k, rfl⟩ : k ^ 2 ∈ S) _⟩
    have h0 : ∀ k : ℕ, ∃ j ≥ k, S.indicator (fun _ ↦ (1 : ℝ)) j = 0 := fun k ↦
      ⟨(k + 1) ^ 2 + 1, by nlinarith, Set.indicator_of_notMem (by
        rintro ⟨m, hm⟩
        have hm_lt : k + 1 < m := by nlinarith
        nlinarith) _⟩
    have hL1 : L = 1 := tendsto_nhds_unique_of_frequently_eq hL tendsto_const_nhds
      (frequently_atTop.mpr fun k ↦ (h1 k).imp fun j ⟨hj, heq⟩ ↦ ⟨hj, heq⟩)
    have hL0 : L = 0 := tendsto_nhds_unique_of_frequently_eq hL tendsto_const_nhds
      (frequently_atTop.mpr fun k ↦ (h0 k).imp fun j ⟨hj, heq⟩ ↦ ⟨hj, heq⟩)
    linarith

end ConcreteMethods

end PowerSeriesMethod

end PaperLib
