module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Besicovitch Multiplicity, Closed-Ball Dimension Ratios, and Marstrand Measure Slicing

This module provides geometric measure theory tools under standard Lean axioms:

1. **Besicovitch multiplicity tail inequality** (`MeasureTheory.exists_besicovitch_multiplicity`):
   on any separable metric measurable space with `HasBesicovitchCovering X`, the set of centers
   with a radius `r ∈ (0, R]` satisfying `ν (closedBall x r) ≤ c * μ (closedBall x r)`
   has `ν`-measure bounded by `N * c * μ Set.univ` for a dimensional multiplicity constant `N > 0`.
2. **Closed-ball dimension ratios and discretization** (`MeasureTheory.closedBallDimRatio`,
   `MeasureTheory.lowerPointwiseDim_eq_liminf_closedBall_of_ratio_bound`,
   `MeasureTheory.upperPointwiseDim_eq_limsup_closedBall_of_ratio_bound`,
   `MeasureTheory.ae_forall_pos_measure_closedBall_pos`):
   closed-ball discretization along bounded-ratio sequences and almost-everywhere positivity of
   closed-ball measures.
3. **Frostman slice bound and Marstrand measure slicing**
   (`MeasureTheory.ofReal_add_le_dimH_of_isFrostmanMeasure_slices`,
   `MeasureTheory.ofReal_add_le_lowerMeasureHausdorffDim_of_condDistrib`):
   set-level Frostman slicing lower bound on `dimH E` and measure-level Marstrand slicing lower
   bound on `lowerMeasureHausdorffDim μ` for finite measures on `EuclideanSpace ℝ (Fin 2)` via
   `ProbabilityTheory.condDistrib`.
4. **Concrete witnesses**: unit-square product Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`
   achieving exact Hausdorff dimension `2`, and a Besicovitch multiplicity witness on `ℝ`.

## Main declarations

- `MeasureTheory.exists_besicovitch_multiplicity`,
  `MeasureTheory.exists_besicovitch_multiplicity_lt`
- `MeasureTheory.closedBallDimRatio`, `MeasureTheory.closedBallDimRatio_def`,
  `MeasureTheory.lowerPointwiseDim_eq_liminf_closedBall_of_ratio_bound`,
  `MeasureTheory.upperPointwiseDim_eq_limsup_closedBall_of_ratio_bound`,
  `MeasureTheory.ae_forall_pos_measure_closedBall_pos`
- `MeasureTheory.ofReal_add_le_dimH_of_isFrostmanMeasure_slices`,
  `MeasureTheory.ofReal_add_le_lowerMeasureHausdorffDim_of_condDistrib`
- `MeasureTheory.hasMeasureHausdorffDim_unitSquare_euclidean`,
  `MeasureTheory.besicovitch_multiplicity_witness_real`

## Formalization notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Besicovitch Multiplicity Tail Inequality -/

section BesicovitchMultiplicity

/-- **Besicovitch multiplicity tail inequality**: on any separable metric measurable space `X` with
measurable open sets and `HasBesicovitchCovering X`, there exists a multiplicity constant `N > 0`
depending only on `X` such that for all measures `ν, μ`, `R > 0`, and `c ≥ 0`, the set of
centers `x` possessing a radius `r ∈ (0, R]` with
`ν (Metric.closedBall x r) ≤ ENNReal.ofReal c * μ (Metric.closedBall x r)` has `ν`-measure at
most `ENNReal.ofReal ((N : ℝ) * c) * μ Set.univ`. -/
theorem exists_besicovitch_multiplicity (X : Type*) [MetricSpace X] [SeparableSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    ∃ N : ℕ, 0 < N ∧
      ∀ (ν μ : Measure X) (R c : ℝ), 0 < R → 0 ≤ c →
        ν {x : X | ∃ r ∈ Set.Ioc 0 R,
          ν (Metric.closedBall x r) ≤ ENNReal.ofReal c * μ (Metric.closedBall x r)} ≤
          ENNReal.ofReal ((N : ℝ) * c) * μ Set.univ := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨1, zero_lt_one, fun ν μ R c _ _ ↦ ?_⟩
    simp [Set.eq_empty_of_isEmpty]
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  have hN_pos : 0 < N := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    subst h0
    have : Inhabited X := Classical.inhabited_of_nonempty hX
    exact hN.false default
  refine ⟨N, hN_pos, fun ν μ R c _ hc ↦ ?_⟩
  let E : Set X := {x : X | ∃ r ∈ Set.Ioc 0 R,
    ν (Metric.closedBall x r) ≤ ENNReal.ofReal c * μ (Metric.closedBall x r)}
  let r : E → ℝ := fun x ↦ Classical.choose x.2
  have hr_mem : ∀ x : E, r x ∈ Set.Ioc 0 R := fun x ↦ (Classical.choose_spec x.2).1
  have hr_le : ∀ x : E, ν (Metric.closedBall x.1 (r x)) ≤
      ENNReal.ofReal c * μ (Metric.closedBall x.1 (r x)) := fun x ↦
    (Classical.choose_spec x.2).2
  let q : Besicovitch.BallPackage E X :=
    { c := Subtype.val
      r := r
      rpos := fun x ↦ (hr_mem x).1
      r_bound := R
      r_le := fun x ↦ (hr_mem x).2 }
  obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families hτ hN q
  have hs_cnt : ∀ i : Fin N, (s i).Countable := fun i ↦
    (hs_disj i).countable_of_nonempty_interior fun j _ ↦
      ⟨j.1, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self (q.rpos j))⟩
  have hE_sub : E ⊆ ⋃ i : Fin N, ⋃ j ∈ s i, Metric.closedBall j.1 (r j) := by
    intro x hx
    have hmem : x ∈ Set.range q.c := ⟨⟨x, hx⟩, rfl⟩
    rcases mem_iUnion.mp (hs_cov hmem) with ⟨i, hi⟩
    rcases mem_iUnion₂.mp hi with ⟨j, hj, hball⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj, Metric.ball_subset_closedBall hball⟩⟩
  have hdisj_i : ∀ i : Fin N,
      (s i).PairwiseDisjoint fun j : E ↦ Metric.closedBall j.1 (r j) := hs_disj
  calc ν E ≤ ν (⋃ i : Fin N, ⋃ j ∈ s i, Metric.closedBall j.1 (r j)) :=
        measure_mono hE_sub
    _ ≤ ∑ i : Fin N, ν (⋃ j ∈ s i, Metric.closedBall j.1 (r j)) :=
        measure_iUnion_fintype_le ν _
    _ ≤ ∑ i : Fin N, ∑' j : s i, ν (Metric.closedBall j.1.1 (r j.1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := measure_biUnion_le ν (hs_cnt i) fun j : E ↦ Metric.closedBall j.1 (r j)
        simpa [tsum_subtype] using h
    _ ≤ ∑ i : Fin N, ∑' j : s i, ENNReal.ofReal c * μ (Metric.closedBall j.1.1 (r j.1)) :=
        Finset.sum_le_sum fun i _ ↦ tsum_le_tsum fun j ↦ hr_le j.1
    _ = ∑ i : Fin N, ENNReal.ofReal c * ∑' j : s i, μ (Metric.closedBall j.1.1 (r j.1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ENNReal.tsum_mul_left
    _ = ∑ i : Fin N, ENNReal.ofReal c * μ (⋃ j ∈ s i, Metric.closedBall j.1 (r j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        have h := measure_biUnion (hs_cnt i) (hdisj_i i)
          (fun j _ ↦ Metric.isClosed_closedBall.measurableSet) (μ := μ)
        simpa [tsum_subtype] using h.symm
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal c * μ Set.univ :=
        Finset.sum_le_sum fun i _ ↦ mul_right_mono (measure_mono (subset_univ _))
    _ = ENNReal.ofReal ((N : ℝ) * c) * μ Set.univ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- Strict-inequality variant of `MeasureTheory.exists_besicovitch_multiplicity`. -/
theorem exists_besicovitch_multiplicity_lt (X : Type*) [MetricSpace X] [SeparableSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    ∃ N : ℕ, 0 < N ∧
      ∀ (ν μ : Measure X) (R c : ℝ), 0 < R → 0 ≤ c →
        ν {x : X | ∃ r ∈ Set.Ioc 0 R,
          ν (Metric.closedBall x r) < ENNReal.ofReal c * μ (Metric.closedBall x r)} ≤
          ENNReal.ofReal ((N : ℝ) * c) * μ Set.univ := by
  obtain ⟨N, hN, hle⟩ := exists_besicovitch_multiplicity X
  refine ⟨N, hN, fun ν μ R c hR hc ↦ ?_⟩
  have hsub :
      {x : X | ∃ r ∈ Set.Ioc 0 R,
        ν (Metric.closedBall x r) < ENNReal.ofReal c * μ (Metric.closedBall x r)} ⊆
      {x : X | ∃ r ∈ Set.Ioc 0 R,
        ν (Metric.closedBall x r) ≤ ENNReal.ofReal c * μ (Metric.closedBall x r)} :=
    fun _ ⟨r, hr, hlt⟩ ↦ ⟨r, hr, hlt.le⟩
  exact (measure_mono hsub).trans (hle ν μ R c hR hc)

end BesicovitchMultiplicity

/-! ### 2. Closed-Ball Dimension Ratios and Bounded-Ratio Discretization -/

section ClosedBallRatio

private noncomputable def cbDimRatio (m : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  if m = 0 then ⊤
  else if m = ⊤ then 0
  else ENNReal.ofReal (Real.log m.toReal / Real.log r)

private lemma cbDimRatio_zero (r : ℝ) : cbDimRatio 0 r = ⊤ := by simp [cbDimRatio]

private lemma cbDimRatio_top (r : ℝ) : cbDimRatio ⊤ r = 0 := by simp [cbDimRatio]

private lemma cbDimRatio_of_ne {m : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) (r : ℝ) :
    cbDimRatio m r = ENNReal.ofReal (Real.log m.toReal / Real.log r) := by simp [cbDimRatio, h0, ht]

private lemma cb_div_le_div_of_neg_right {a b c : ℝ} (h : a ≤ b) (hc : c < 0) :
    b / c ≤ a / c := by
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h (inv_lt_zero.mpr hc).le

private lemma cb_div_log_le_div_log {a b c : ℝ} (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c)
    (hc : c < 1) : a / Real.log b ≤ a / Real.log c := by
  rw [← neg_div_neg_eq a, ← neg_div_neg_eq a]
  exact div_le_div_of_nonneg_left (neg_nonneg.mpr ha.le)
    (neg_pos.mpr (Real.log_neg (hb.trans_le hbc) hc)) (neg_le_neg (Real.log_le_log hb hbc))

private lemma cbDimRatio_anti_left {m₁ m₂ : ℝ≥0∞} (hm : m₁ ≤ m₂) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : cbDimRatio m₂ r ≤ cbDimRatio m₁ r := by
  by_cases h₁0 : m₁ = 0
  · rw [h₁0, cbDimRatio_zero]; exact le_top
  by_cases h₂top : m₂ = ⊤
  · rw [h₂top, cbDimRatio_top]; exact zero_le
  have h₂0 : m₂ ≠ 0 := fun h ↦ h₁0 (le_antisymm (hm.trans_eq h) zero_le)
  have h₁top : m₁ ≠ ⊤ := ne_top_of_le_ne_top h₂top hm
  rw [cbDimRatio_of_ne h₂0 h₂top, cbDimRatio_of_ne h₁0 h₁top]
  exact ENNReal.ofReal_le_ofReal <| cb_div_le_div_of_neg_right
    (Real.log_le_log (ENNReal.toReal_pos h₁0 h₁top) (ENNReal.toReal_mono h₂top hm))
    (Real.log_neg hr0 hr1)

private lemma cbDimRatio_scale_right (m : ℝ≥0∞) {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    cbDimRatio m r₂ = ENNReal.ofReal (Real.log r₁ / Real.log r₂) * cbDimRatio m r₁ := by
  have hlog₁ : Real.log r₁ < 0 := Real.log_neg hr₁0 hr₁1
  have hlog₂ : Real.log r₂ < 0 := Real.log_neg hr₂0 hr₂1
  have hq : 0 < Real.log r₁ / Real.log r₂ := div_pos_of_neg_of_neg hlog₁ hlog₂
  by_cases hm0 : m = 0
  · subst hm0; rw [cbDimRatio_zero, cbDimRatio_zero,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne']
  by_cases hmtop : m = ⊤
  · subst hmtop; simp [cbDimRatio_top]
  rw [cbDimRatio_of_ne hm0 hmtop, cbDimRatio_of_ne hm0 hmtop, ← ENNReal.ofReal_mul hq.le]
  congr 1; field_simp [hlog₁.ne, hlog₂.ne]

private lemma cb_tendsto_seq_nhdsGT_zero {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_zero : Tendsto r atTop (𝓝 0)) : Tendsto r atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero (Eventually.of_forall hr_pos)

private lemma cb_exists_bracket_index {r : ℕ → ℝ} (hr_anti : Antitone r)
    (hr_zero : Tendsto r atTop (𝓝 0)) {N : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht_lt : t < min (r N) (r 0)) :
    ∃ n ≥ N, r (n + 1) ≤ t ∧ t < r n := by
  classical
  have hex : ∃ k : ℕ, r k ≤ t :=
    let ⟨k, hk⟩ := (hr_zero.eventually (gt_mem_nhds ht0)).exists; ⟨k, hk.le⟩
  have hne : Nat.find hex ≠ 0 := fun h0 ↦
    not_lt_of_ge (h0 ▸ Nat.find_spec hex) (ht_lt.trans_le (min_le_right _ _))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hle : r (n + 1) ≤ t := by simpa [hn] using Nat.find_spec hex
  refine ⟨n, ?_, hle, lt_of_not_ge (Nat.find_min hex (by omega))⟩
  by_contra hlt
  exact not_lt_of_ge ((hr_anti (Nat.not_le.mp hlt)).trans hle) (ht_lt.trans_le (min_le_left _ _))

private lemma cb_exists_lt_mul_of_lt {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ a < ENNReal.ofReal q * b := by
  by_cases hbtop : b = ⊤
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [hbtop, ENNReal.mul_top (by positivity)]; exact hab.trans_le le_top
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos (zero_le.trans_lt hab).ne' hbtop
  have hlt := (ENNReal.toReal_lt_toReal (ne_top_of_lt hab) hbtop).mpr hab
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between ((div_lt_one hbpos).mpr hlt)
  have hq0 : 0 < q := (div_nonneg ENNReal.toReal_nonneg hbpos.le).trans_lt hq_gt
  refine ⟨q, hq0, hq_lt, ?_⟩
  rw [← ENNReal.ofReal_toReal (ne_top_of_lt hab), ← ENNReal.ofReal_toReal hbtop,
    ← ENNReal.ofReal_mul hq0.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hq0 hbpos)).mpr ((div_lt_iff₀ hbpos).mp hq_gt)

private lemma cb_exists_gt_mul_of_lt {b a : ℝ≥0∞} (hba : b < a) :
    ∃ q : ℝ, 1 < q ∧ ENNReal.ofReal q * b < a := by
  have hbtop : b ≠ ⊤ := ne_top_of_lt hba
  by_cases ha_top : a = ⊤
  · refine ⟨2, by norm_num, ?_⟩
    rw [ha_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hbtop)
  by_cases hb0 : b = 0
  · exact ⟨2, by norm_num, by rw [hb0, mul_zero]; exact zero_le.trans_lt (hb0 ▸ hba)⟩
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb0 hbtop
  have hlt := (ENNReal.toReal_lt_toReal hbtop ha_top).mpr hba
  obtain ⟨q, hq1, hqa⟩ := exists_between ((one_lt_div hbpos).mpr hlt)
  refine ⟨q, hq1, ?_⟩
  rw [← ENNReal.ofReal_toReal hbtop, ← ENNReal.ofReal_toReal ha_top,
    ← ENNReal.ofReal_mul (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff (hbpos.trans hlt)).mpr ((lt_div_iff₀ hbpos).mp hqa)

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The guarded logarithmic closed-ball ratio `log (μ (closedBall x r)) / log r` valued in
`ℝ≥0∞`, mapping zero-measure closed balls to `⊤` and infinite-measure closed balls to `0`. -/
@[expose] noncomputable def closedBallDimRatio (μ : Measure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  if μ (Metric.closedBall x r) = 0 then ⊤
  else if μ (Metric.closedBall x r) = ⊤ then 0
  else ENNReal.ofReal (Real.log (μ.real (Metric.closedBall x r)) / Real.log r)

/-- Definitional unfolding of `MeasureTheory.closedBallDimRatio`. -/
theorem closedBallDimRatio_def (μ : Measure X) (x : X) (r : ℝ) :
    closedBallDimRatio μ x r =
      if μ (Metric.closedBall x r) = 0 then ⊤
      else if μ (Metric.closedBall x r) = ⊤ then 0
      else ENNReal.ofReal (Real.log (μ.real (Metric.closedBall x r)) / Real.log r) := rfl

/-- When `μ (Metric.closedBall x r) = 0`, `closedBallDimRatio μ x r` evaluates to `⊤`. -/
@[simp, grind =]
theorem closedBallDimRatio_of_measure_eq_zero {μ : Measure X} {x : X} {r : ℝ}
    (h : μ (Metric.closedBall x r) = 0) : closedBallDimRatio μ x r = ⊤ := by
  simp [closedBallDimRatio_def, h]

/-- When `μ (Metric.closedBall x r) = ⊤`, `closedBallDimRatio μ x r` evaluates to `0`. -/
@[simp, grind =]
theorem closedBallDimRatio_of_measure_eq_top {μ : Measure X} {x : X} {r : ℝ}
    (h : μ (Metric.closedBall x r) = ⊤) : closedBallDimRatio μ x r = 0 := by
  simp [closedBallDimRatio_def, h]

/-- Evaluation of `closedBallDimRatio` when `0 < μ (Metric.closedBall x r) < ⊤`. -/
theorem closedBallDimRatio_of_ne_zero_of_ne_top {μ : Measure X} {x : X} {r : ℝ}
    (h0 : μ (Metric.closedBall x r) ≠ 0) (htop : μ (Metric.closedBall x r) ≠ ⊤) :
    closedBallDimRatio μ x r =
      ENNReal.ofReal (Real.log (μ.real (Metric.closedBall x r)) / Real.log r) := by
  simp [closedBallDimRatio_def, h0, htop]

/-- Lower pointwise dimension expressed as `liminf` of `closedBallDimRatio`. -/
theorem lowerPointwiseDim_eq_liminf_closedBall (μ : Measure X) (x : X) :
    lowerPointwiseDim μ x = Filter.liminf (fun r ↦ closedBallDimRatio μ x r) (𝓝[>] 0) :=
  lowerPointwiseDim_eq_closedBall μ x

/-- Upper pointwise dimension expressed as `limsup` of `closedBallDimRatio`. -/
theorem upperPointwiseDim_eq_limsup_closedBall (μ : Measure X) (x : X) :
    upperPointwiseDim μ x = Filter.limsup (fun r ↦ closedBallDimRatio μ x r) (𝓝[>] 0) :=
  upperPointwiseDim_eq_closedBall μ x

/-- Discretization of lower pointwise dimension via `closedBallDimRatio` along any positive
antitone sequence `r n → 0` with `log (r (n + 1)) / log (r n) → 1`. -/
theorem lowerPointwiseDim_eq_liminf_closedBall_of_seq (μ : Measure X) (x : X) {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1)) :
    lowerPointwiseDim μ x = Filter.liminf (fun n ↦ closedBallDimRatio μ x (r n)) atTop := by
  rw [lowerPointwiseDim_eq_liminf_closedBall]
  refine le_antisymm ((cb_tendsto_seq_nhdsGT_zero hr_pos hr_zero).liminf_le_liminf_comp
    (u := fun t ↦ closedBallDimRatio μ x t)) ?_
  rw [Filter.le_liminf_iff]
  intro a ha
  obtain ⟨b, hab, hb_lt⟩ := exists_between ha
  obtain ⟨q, _, hq1, haqb⟩ := cb_exists_lt_mul_of_lt hab
  have hlog_inv : Tendsto (fun n ↦ Real.log (r n) / Real.log (r (n + 1))) atTop (𝓝 1) := by
    simpa using hr_log.inv₀ one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_lt_of_lt_liminf hb_lt).and <|
    (hlog_inv.eventually (lt_mem_nhds hq1)).and (hr_zero.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hr_pos N) (hr_pos 0))] with t ht
  obtain ⟨n, hnN, hle, hgt⟩ := cb_exists_bracket_index hr_anti hr_zero ht.1 ht.2
  obtain ⟨hbn, hqn, hrn1⟩ := hN n hnN
  have ht1 : t < 1 := hgt.trans hrn1
  have hdiv := cb_div_log_le_div_log (Real.log_neg (hr_pos n) hrn1) (hr_pos (n + 1)) hle ht1
  calc a < ENNReal.ofReal q * b := haqb
    _ ≤ ENNReal.ofReal (Real.log (r n) / Real.log (r (n + 1))) *
          closedBallDimRatio μ x (r n) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hqn.le) hbn.le
    _ ≤ ENNReal.ofReal (Real.log (r n) / Real.log t) *
          cbDimRatio (μ (Metric.closedBall x (r n))) (r n) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdiv) zero_le
    _ = cbDimRatio (μ (Metric.closedBall x (r n))) t :=
        (cbDimRatio_scale_right (μ (Metric.closedBall x (r n))) (hr_pos n) hrn1 ht.1 ht1).symm
    _ ≤ closedBallDimRatio μ x t :=
        cbDimRatio_anti_left (measure_mono (Metric.closedBall_subset_closedBall hgt.le)) ht.1 ht1

/-- Discretization of upper pointwise dimension via `closedBallDimRatio` along any positive
antitone sequence `r n → 0` with `log (r (n + 1)) / log (r n) → 1`. -/
theorem upperPointwiseDim_eq_limsup_closedBall_of_seq (μ : Measure X) (x : X) {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1)) :
    upperPointwiseDim μ x = Filter.limsup (fun n ↦ closedBallDimRatio μ x (r n)) atTop := by
  rw [upperPointwiseDim_eq_limsup_closedBall]
  refine le_antisymm ?_ ((cb_tendsto_seq_nhdsGT_zero hr_pos hr_zero).limsup_comp_le_limsup
    (u := fun t ↦ closedBallDimRatio μ x t))
  rw [Filter.limsup_le_iff]
  intro a ha
  obtain ⟨b, hb_gt, hba⟩ := exists_between ha
  obtain ⟨q, hq1, hqba⟩ := cb_exists_gt_mul_of_lt hba
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ((tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hb_gt)).and <|
      (hr_log.eventually (gt_mem_nhds hq1)).and (hr_zero.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hr_pos N) (hr_pos 0))] with t ht
  obtain ⟨n, hnN, hle, hgt⟩ := cb_exists_bracket_index hr_anti hr_zero ht.1 ht.2
  obtain ⟨hbn, hqn, hrn1⟩ := hN n hnN
  have ht1 : t < 1 := hgt.trans hrn1
  have hrn1' : r (n + 1) < 1 := (hr_anti (Nat.le_succ n)).trans_lt hrn1
  have hdiv := cb_div_log_le_div_log (Real.log_neg (hr_pos (n + 1)) hrn1') ht.1 hgt.le hrn1
  calc closedBallDimRatio μ x t ≤ cbDimRatio (μ (Metric.closedBall x (r (n + 1)))) t :=
        cbDimRatio_anti_left (measure_mono (Metric.closedBall_subset_closedBall hle)) ht.1 ht1
    _ = ENNReal.ofReal (Real.log (r (n + 1)) / Real.log t) *
          cbDimRatio (μ (Metric.closedBall x (r (n + 1)))) (r (n + 1)) :=
        cbDimRatio_scale_right (μ (Metric.closedBall x (r (n + 1)))) (hr_pos (n + 1)) hrn1'
          ht.1 ht1
    _ ≤ ENNReal.ofReal (Real.log (r (n + 1)) / Real.log (r n)) *
          closedBallDimRatio μ x (r (n + 1)) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdiv) zero_le
    _ ≤ ENNReal.ofReal q * b := mul_le_mul' (ENNReal.ofReal_le_ofReal hqn.le) hbn.le
    _ < a := hqba

/-- Discretization of lower pointwise dimension via `closedBallDimRatio` along any positive
bounded-ratio sequence `r n → 0` (`c * r n ≤ r (n + 1) ≤ r n`, `0 < c`). -/
theorem lowerPointwiseDim_eq_liminf_closedBall_of_ratio_bound (μ : Measure X) (x : X)
    {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n) :
    lowerPointwiseDim μ x = Filter.liminf (fun n ↦ closedBallDimRatio μ x (r n)) atTop :=
  lowerPointwiseDim_eq_liminf_closedBall_of_seq μ x hr_pos
    (antitone_nat_of_succ_le fun n ↦ (hstep n).2) hr_zero
    (tendsto_log_succ_div_log_of_ratio_bound hc hr_pos hr_zero hstep)

/-- Discretization of upper pointwise dimension via `closedBallDimRatio` along any positive
bounded-ratio sequence `r n → 0` (`c * r n ≤ r (n + 1) ≤ r n`, `0 < c`). -/
theorem upperPointwiseDim_eq_limsup_closedBall_of_ratio_bound (μ : Measure X) (x : X)
    {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n) :
    upperPointwiseDim μ x = Filter.limsup (fun n ↦ closedBallDimRatio μ x (r n)) atTop :=
  upperPointwiseDim_eq_limsup_closedBall_of_seq μ x hr_pos
    (antitone_nat_of_succ_le fun n ↦ (hstep n).2) hr_zero
    (tendsto_log_succ_div_log_of_ratio_bound hc hr_pos hr_zero hstep)

/-- On a separable pseudometric space, `μ`-almost every point `x` assigns strictly positive measure
to every closed ball `Metric.closedBall x ρ` of radius `ρ > 0`. -/
theorem ae_forall_pos_measure_closedBall_pos [SeparableSpace X] (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.closedBall x ρ) := by
  let U : Set X := {x : X | ∃ ρ : ℝ, 0 < ρ ∧ μ (Metric.ball x ρ) = 0}
  have hU_null : μ U = 0 := by
    by_cases hU_empty : U = ∅
    · simp [hU_empty]
    have hex : ∀ x : U, ∃ ρ : ℝ, 0 < ρ ∧ μ (Metric.ball x.1 ρ) = 0 := fun x ↦ x.2
    choose ρ hρ_pos hρ_zero using hex
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    obtain ⟨S, hS_cnt, hS_eq⟩ := isOpen_iUnion_countable (fun x : U ↦ Metric.ball x.1 (ρ x))
      (fun _ ↦ Metric.isOpen_ball)
    have hU_sub : U ⊆ ⋃ x ∈ S, Metric.ball x.1 (ρ x) := by
      rw [hS_eq]
      exact fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
    exact measure_mono_null hU_sub ((measure_biUnion_null_iff hS_cnt).mpr fun x _ ↦ hρ_zero x)
  have hae_ball : ∀ᵐ x ∂μ, ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.ball x ρ) := by
    rw [ae_iff]
    convert hU_null using 2
    ext x
    simp [U]
  filter_upwards [hae_ball] with x hx ρ hρ
  exact (hx ρ hρ).trans_le (measure_mono Metric.ball_subset_closedBall)

end ClosedBallRatio

/-! ### 3. Frostman Slice Bound and Measure-Level Marstrand Slicing -/

section MarstrandSlicing

private def swapEuclid2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
  let toHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z ↦ (z 1, z 0)
      invFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.2, p.1]
      left_inv := fun z ↦ by
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      continuous_toFun :=
        (PiLp.continuous_apply 2 _ 1).prodMk (PiLp.continuous_apply 2 _ 0)
      continuous_invFun := by
        have h : Continuous (fun p : ℝ × ℝ ↦ ![p.2, p.1]) :=
          continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
        exact (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp h }
  toHomeo.toMeasurableEquiv

private lemma swapEuclid2_apply (z : EuclideanSpace ℝ (Fin 2)) :
    swapEuclid2 z = (z 1, z 0) := rfl

private lemma swapEuclid2_symm_apply (p : ℝ × ℝ) :
    swapEuclid2.symm p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.2, p.1] := rfl

private lemma preimage_swapEuclid2_slice (E : Set (EuclideanSpace ℝ (Fin 2))) (y : ℝ) :
    Prod.mk y ⁻¹' (swapEuclid2 '' E) = {x : ℝ | ∃ z ∈ E, z 0 = x ∧ z 1 = y} := by
  ext x
  simp only [mem_preimage, mem_image, mem_ofPred_eq, swapEuclid2_apply, Prod.ext_iff]
  exact ⟨fun ⟨z, hzE, hz1, hz0⟩ ↦ ⟨z, hzE, hz0, hz1⟩,
    fun ⟨z, hzE, hz0, hz1⟩ ↦ ⟨z, hzE, hz1, hz0⟩⟩

private lemma slice_measurableSet {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (y : ℝ) : MeasurableSet {x : ℝ | ∃ z ∈ E, z 0 = x ∧ z 1 = y} := by
  rw [← preimage_swapEuclid2_slice]
  exact measurable_prodMk_left (swapEuclid2.measurableSet_image.mpr hE)

private lemma exists_nat_inv_le_ennreal {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ r := by
  by_cases htop : r = ⊤
  · exact ⟨0, htop ▸ le_top⟩
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrpos
  refine ⟨m, ?_⟩
  have h1 : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    rw [one_div, ← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [h1, ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hm.le

private lemma exists_pos_measure_inter_of_subset_iUnion_ms {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : Set X} (hμE : 0 < μ E) {F : ℕ → Set X} (hcov : E ⊆ ⋃ n, F n) :
    ∃ n : ℕ, 0 < μ (E ∩ F n) := by
  by_contra! hzero
  have hsub : E ⊆ ⋃ n, E ∩ F n := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hcov hx); mem_iUnion.mpr ⟨n, hx, hn⟩
  have h0 : (∑' n, μ (E ∩ F n)) = 0 := tsum_eq_zero_iff.mpr fun n ↦ nonpos_iff_eq_zero.mp (hzero n)
  exact hμE.ne' (nonpos_iff_eq_zero.mp (h0 ▸ (measure_mono hsub).trans (measure_iUnion_le _)))

/-- **Frostman slice Hausdorff dimension lower bound**: if `ν` is an `(s, C, r₀)`-Frostman measure
on `ℝ` (`s ≥ 0`) giving positive mass to `F : Set ℝ`, and every slice `{x | ∃ z ∈ E, z 0 = x ∧
z 1 = y}` for `y ∈ F` either is nonempty (when `t = 0`) or has Hausdorff dimension strictly
exceeding `ENNReal.ofReal t` (when `t > 0`), then `ENNReal.ofReal (s + t) ≤ dimH E`. -/
theorem ofReal_add_le_dimH_of_isFrostmanMeasure_slices
    {E : Set (EuclideanSpace ℝ (Fin 2))} {ν : Measure ℝ}
    {s : ℝ} {C r₀ : ℝ≥0∞} (hs : 0 ≤ s) (hν : IsFrostmanMeasure ν s C r₀)
    {F : Set ℝ} (hF : 0 < ν F) {t : ℝ} (ht : 0 ≤ t)
    (hslice : (t = 0 ∧ ∀ y ∈ F, {x : ℝ | ∃ z ∈ E, z 0 = x ∧ z 1 = y}.Nonempty) ∨
      (0 < t ∧ ∀ y ∈ F,
        ENNReal.ofReal t < dimH {x : ℝ | ∃ z ∈ E, z 0 = x ∧ z 1 = y})) :
    ENNReal.ofReal (s + t) ≤ dimH E := by
  classical
  let slice : ℝ → Set ℝ := fun y ↦ {x : ℝ | ∃ z ∈ E, z 0 = x ∧ z 1 = y}
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hF.ne' (hν.measure_eq_zero_of_isSeparable_of_eq_zero
      (TopologicalSpace.IsSeparable.of_separableSpace F))
  rcases hslice with ⟨rfl, hne⟩ | ⟨ht_pos, hdim⟩
  · rw [add_zero]
    have hF_sub : F ⊆ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) '' E := fun y hy ↦ by
      obtain ⟨x, z, hzE, _, hz1⟩ := hne y hy
      exact ⟨z, hzE, hz1⟩
    have hlip : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      LipschitzWith.of_edist_le fun z₁ z₂ ↦ by simpa using PiLp.edist_apply_le z₁ z₂ 1
    exact (hν.ofReal_le_dimH hF.ne').trans ((dimH_mono hF_sub).trans (hlip.dimH_image_le E))
  · borelize (EuclideanSpace ℝ (Fin 2))
    have hH_top : ∀ y ∈ F, μH[t] (slice y) = ⊤ := fun y hy ↦ by
      by_contra hne_top
      let tnn : ℝ≥0 := ⟨t, ht⟩
      have hle := dimH_le_of_hausdorffMeasure_ne_top (s := slice y) (d := tnn) hne_top
      have hlt : (tnn : ℝ≥0∞) < dimH (slice y) := by
        dsimp only [slice]
        rw [← ENNReal.ofReal_coe_nnreal (p := tnn)]
        exact hdim y hy
      exact hlt.not_ge hle
    let Fm : ℕ → Set ℝ := fun m ↦
      {y ∈ F | ∀ (U : ℕ → Set ℝ), slice y ⊆ ⋃ n, U n →
        (∀ n, Metric.ediam (U n) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) →
        1 ≤ ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t}
    have hF_cov : F ⊆ ⋃ m : ℕ, Fm m := fun y hy ↦ by
      have h1_lt : (1 : ℝ≥0∞) < μH[t] (slice y) := by rw [hH_top y hy]; exact ENNReal.one_lt_top
      rw [Measure.hausdorffMeasure_apply] at h1_lt
      obtain ⟨r, hlt_r⟩ := lt_iSup_iff.mp h1_lt
      obtain ⟨hr0, hlt_r'⟩ := lt_iSup_iff.mp hlt_r
      obtain ⟨m, hm_le⟩ := exists_nat_inv_le_ennreal hr0
      refine mem_iUnion.mpr ⟨m, hy, fun U hU_cov hU_diam ↦ ?_⟩
      refine hlt_r'.le.trans ?_
      exact iInf₂_le_of_le U hU_cov (iInf_le_of_le (fun n ↦ (hU_diam n).trans hm_le) le_rfl)
    obtain ⟨m₀, hm₀_pos⟩ := exists_pos_measure_inter_of_subset_iUnion_ms hF hF_cov
    let F₀ : Set ℝ := F ∩ Fm m₀
    let r₁ : ℝ≥0∞ := min r₀ ((m₀ + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hr₁_pos : 0 < r₁ := lt_min hν.r₀_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    have hmass_le : ν F₀ / C ≤ μH[s + t] E := by
      rw [Measure.hausdorffMeasure_apply]
      refine le_trans ?_ (le_iSup₂ r₁ hr₁_pos)
      refine le_iInf₂ fun W hE_cov ↦ le_iInf fun hW_diam ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hν.const_ne_top), mul_comm]
      let B : ℕ → Set ℝ := fun k ↦
        if hne : (W k).Nonempty then
          Metric.closedEBall (Classical.choose hne 1) (Metric.ediam (W k))
        else ∅
      have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
        dsimp [B]
        split_ifs
        · exact Metric.isClosed_closedEBall.measurableSet
        · exact MeasurableSet.empty
      let c_k : ℕ → ℝ≥0∞ := fun k ↦ ⨆ _ : (W k).Nonempty, Metric.ediam (W k) ^ t
      let f : ℕ → ℝ → ℝ≥0∞ := fun k y ↦ (B k).indicator (fun _ ↦ c_k k) y
      have hf_meas : ∀ k, Measurable (f k) := fun k ↦ measurable_const.indicator (hB_meas k)
      have hsum_meas : Measurable (fun y : ℝ ↦ ∑' k, f k y) := by
        have heq : (fun y : ℝ ↦ ∑' k, f k y) =
            fun y ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n, f k y := by
          ext y
          exact ENNReal.tsum_eq_iSup_nat
        rw [heq]
        exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦ hf_meas k
      let G : Set ℝ := {y : ℝ | 1 ≤ ∑' k, f k y}
      have hG_meas : MeasurableSet G := hsum_meas measurableSet_Ici
      have hF₀_sub_G : F₀ ⊆ G := fun y hy ↦ by
        let U : ℕ → Set ℝ := fun k ↦ {x : ℝ | ∃ z ∈ W k, z 0 = x ∧ z 1 = y}
        have hU_cov : slice y ⊆ ⋃ k, U k := fun x ⟨z, hzE, hz0, hz1⟩ ↦
          let ⟨k, hzk⟩ := mem_iUnion.mp (hE_cov hzE)
          mem_iUnion.mpr ⟨k, z, hzk, hz0, hz1⟩
        have hU_diam : ∀ k, Metric.ediam (U k) ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦ by
          refine (Metric.ediam_le fun x₁ hx₁ x₂ hx₂ ↦ ?_).trans
            ((hW_diam k).trans (min_le_right _ _))
          obtain ⟨z₁, hz₁, rfl, _⟩ := hx₁
          obtain ⟨z₂, hz₂, rfl, _⟩ := hx₂
          exact (PiLp.edist_apply_le z₁ z₂ 0).trans (Metric.edist_le_ediam_of_mem hz₁ hz₂)
        have h1 : 1 ≤ ∑' k, ⨆ _ : (U k).Nonempty, Metric.ediam (U k) ^ t :=
          hy.2.2 U hU_cov hU_diam
        refine h1.trans (tsum_le_tsum fun k ↦ ?_)
        by_cases hUk : (U k).Nonempty
        · obtain ⟨x, z, hzW, rfl, rfl⟩ := hUk
          have hUk' : (U k).Nonempty := ⟨z 0, z, hzW, rfl, rfl⟩
          have hWk : (W k).Nonempty := ⟨z, hzW⟩
          have hyB : z 1 ∈ B k := by
            dsimp [B]
            split_ifs
            exact (PiLp.edist_apply_le z (Classical.choose hWk) 1).trans
              (Metric.edist_le_ediam_of_mem hzW (Classical.choose_spec hWk))
          simp only [f, indicator_of_mem hyB, c_k, hUk', hWk, iSup_pos]
          refine ENNReal.rpow_le_rpow (Metric.ediam_le fun x₁ hx₁ x₂ hx₂ ↦ ?_) ht
          obtain ⟨z₁, hz₁, rfl, _⟩ := hx₁
          obtain ⟨z₂, hz₂, rfl, _⟩ := hx₂
          exact (PiLp.edist_apply_le z₁ z₂ 0).trans (Metric.edist_le_ediam_of_mem hz₁ hz₂)
        · simp [hUk]
      have hterm_le : ∀ k, ν (B k) * c_k k ≤
          C * ⨆ _ : (W k).Nonempty, Metric.ediam (W k) ^ (s + t) := fun k ↦ by
        by_cases hWk : (W k).Nonempty
        · have hB_eq : B k = Metric.closedEBall (Classical.choose hWk 1) (Metric.ediam (W k)) := by
            dsimp [B]; split_ifs; rfl
          have hB_le : ν (B k) ≤ C * Metric.ediam (W k) ^ s := by
            rw [hB_eq]
            exact hν.measure_closedEBall_le _ ((hW_diam k).trans (min_le_left _ _))
          simp only [c_k, hWk, iSup_pos]
          calc ν (B k) * Metric.ediam (W k) ^ t
              ≤ (C * Metric.ediam (W k) ^ s) * Metric.ediam (W k) ^ t :=
                mul_le_mul_left hB_le _
            _ = C * (Metric.ediam (W k) ^ s * Metric.ediam (W k) ^ t) := mul_assoc _ _ _
            _ = C * Metric.ediam (W k) ^ (s + t) := by
                rw [ENNReal.rpow_add_of_nonneg s t hs ht]
        · have hB_eq : B k = ∅ := by dsimp [B]; split_ifs; rfl
          simp [hB_eq]
      calc ν F₀ ≤ ν G := measure_mono hF₀_sub_G
        _ = ∫⁻ _ in G, (1 : ℝ≥0∞) ∂ν := by simp
        _ ≤ ∫⁻ y in G, ∑' k, f k y ∂ν := setLIntegral_mono' hG_meas fun y hy ↦ hy
        _ ≤ ∫⁻ y, ∑' k, f k y ∂ν := setLIntegral_le_lintegral _ _
        _ = ∑' k, ∫⁻ y, f k y ∂ν := lintegral_tsum fun k ↦ (hf_meas k).aemeasurable
        _ = ∑' k, ν (B k) * c_k k := tsum_congr fun k ↦ by
            simp only [f, lintegral_indicator (hB_meas k), setLIntegral_const, mul_comm]
        _ ≤ ∑' k, C * ⨆ _ : (W k).Nonempty, Metric.ediam (W k) ^ (s + t) :=
            tsum_le_tsum hterm_le
        _ = C * ∑' k, ⨆ _ : (W k).Nonempty, Metric.ediam (W k) ^ (s + t) :=
            ENNReal.tsum_mul_left
    have hH_ne0 : μH[s + t] E ≠ 0 := by
      have hpos : 0 < ν F₀ / C := ENNReal.div_pos hm₀_pos.ne' hν.const_ne_top
      exact (hpos.trans_le hmass_le).ne'
    let stnn : ℝ≥0 := ⟨s + t, add_nonneg hs ht⟩
    rw [show ENNReal.ofReal (s + t) = (stnn : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := stnn)]
    change μH[(stnn : ℝ)] E ≠ 0 at hH_ne0
    exact le_dimH_of_hausdorffMeasure_ne_zero hH_ne0

private lemma exists_fin_ball_of_locallyFinite_ms {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] (x : X) :
    ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤ := by
  obtain ⟨U, hU_nhds, hU_lt⟩ := μ.finiteAt_nhds x
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  exact ⟨r₀, hr₀_pos, (measure_mono hr₀_sub).trans_lt hU_lt⟩

private lemma exists_nat_of_eventually_nhdsGT_zero_ms {p : ℝ → Prop}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, p r) :
    ∃ m : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) → p r := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ_pos, hδ⟩ := h; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
  exact ⟨m, fun r hr0 hrm ↦
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrm.trans_lt hm) hr0⟩

private lemma measure_sdiff_pos_of_null_ms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B N : Set X} (hB : 0 < μ B) (hN : μ N = 0) : 0 < μ (B \ N) := by
  classical
  refine pos_iff_ne_zero.mpr fun h0 ↦ hB.ne' (nonpos_iff_eq_zero.mp ?_)
  calc μ B ≤ μ (B \ N ∪ N) := measure_mono fun x hx ↦
        if hxN : x ∈ N then Or.inr hxN else Or.inl ⟨hx, hxN⟩
    _ ≤ μ (B \ N) + μ N := measure_union_le _ _
    _ = 0 := by simp [h0, hN]

private lemma ofReal_le_of_forall_pos_lt_ms {s : ℝ} {d : ℝ≥0∞}
    (h : ∀ a : ℝ, 0 < a → a < s → ENNReal.ofReal a ≤ d) : ENNReal.ofReal s ≤ d := by
  by_cases hs : s ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hs]; exact zero_le
  push Not at hs
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  have halt : a.toReal < s := by
    simpa [ENNReal.toReal_ofReal hs.le] using
      (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
  rw [← ENNReal.ofReal_toReal hatop]; exact h a.toReal (ENNReal.toReal_pos ha0 hatop) halt

/-- **Measure-level Marstrand slicing inequality**: if `μ` is a finite measure on
`EuclideanSpace ℝ (Fin 2)` whose second-coordinate projection `ν := μ.map (fun z ↦ z 1)` has
lower Hausdorff dimension at least `d_y ≥ 0`, and for `ν`-a.e. `y` the conditional distribution
`ProbabilityTheory.condDistrib (fun z ↦ z 0) (fun z ↦ z 1) μ y` has lower Hausdorff dimension
at least `d_s ≥ 0`, then `ENNReal.ofReal (d_y + d_s) ≤ lowerMeasureHausdorffDim μ`. -/
theorem ofReal_add_le_lowerMeasureHausdorffDim_of_condDistrib
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {d_y d_s : ℝ} (hd_y0 : 0 ≤ d_y) (hd_s0 : 0 ≤ d_s)
    (hd_y : ENNReal.ofReal d_y ≤ lowerMeasureHausdorffDim (μ.map fun z ↦ z 1))
    (hd_s : ∀ᵐ y ∂(μ.map fun z ↦ z 1),
      ENNReal.ofReal d_s ≤ lowerMeasureHausdorffDim
        (ProbabilityTheory.condDistrib (fun z ↦ z 0) (fun z ↦ z 1) μ y)) :
    ENNReal.ofReal (d_y + d_s) ≤ lowerMeasureHausdorffDim μ := by
  let π₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
  let π₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  have hπ₁_lip : LipschitzWith 1 π₁ :=
    LipschitzWith.of_edist_le fun z₁ z₂ ↦ by simpa using PiLp.edist_apply_le z₁ z₂ 1
  have hπ₁_meas : Measurable π₁ := hπ₁_lip.continuous.measurable
  have hπ₀_meas : Measurable π₀ := (PiLp.continuous_apply 2 _ 0).measurable
  let ν : Measure ℝ := μ.map π₁
  let κ : ProbabilityTheory.Kernel ℝ ℝ := ProbabilityTheory.condDistrib π₀ π₁ μ
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ π₁
  rcases eq_or_lt_of_le hd_s0 with rfl | hd_s_pos
  · rw [add_zero]
    have hae_ν : ∀ᵐ y ∂ν, ENNReal.ofReal d_y ≤ lowerPointwiseDim ν y :=
      (ofReal_le_lowerMeasureHausdorffDim_iff hd_y0).mp hd_y
    have hae_μ : ∀ᵐ z ∂μ, ENNReal.ofReal d_y ≤ lowerPointwiseDim ν (π₁ z) :=
      ae_of_ae_map hπ₁_meas.aemeasurable hae_ν
    refine ofReal_le_lowerMeasureHausdorffDim_of_ae_le_lowerPointwiseDim ?_
    filter_upwards [hae_μ] with z hz
    exact hz.trans (lowerPointwiseDim_map_of_lipschitz hπ₁_lip μ z)
  refine ofReal_le_of_forall_pos_lt_ms fun t ht0 htd ↦ ?_
  obtain ⟨sR, u, hsR0, hsR_eq0, hdy_pos_sR, hu0, hu_lt, htu⟩ :
      ∃ sR u : ℝ, 0 ≤ sR ∧ (d_y = 0 → sR = 0) ∧ (0 < d_y → 0 < sR ∧ sR < d_y) ∧
        0 < u ∧ u < d_s ∧ t < sR + u := by
    rcases eq_or_lt_of_le hd_y0 with rfl | hd_y_pos
    · obtain ⟨u, htu, hud⟩ := exists_between (by linarith : t < d_s)
      exact ⟨0, u, le_rfl, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0),
        ht0.trans htu, hud, by linarith⟩
    · obtain ⟨u, hu_gt, hud⟩ := exists_between (max_lt hd_s_pos (sub_lt_iff_lt_add'.mpr htd))
      have htu_dy : t - u < d_y := sub_lt_iff_lt_add.mpr
        (sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_max_right 0 (t - d_y)) hu_gt))
      obtain ⟨sR, hsR_gt, hsR_dy⟩ := exists_between (max_lt hd_y_pos htu_dy)
      exact ⟨sR, u, (le_max_left _ _).trans hsR_gt.le, fun h ↦ absurd h hd_y_pos.ne',
        fun _ ↦ ⟨lt_of_le_of_lt (le_max_left _ _) hsR_gt, hsR_dy⟩,
        lt_of_le_of_lt (le_max_left _ _) hu_gt, hud,
        by linarith [lt_of_le_of_lt (le_max_right _ _) hsR_gt]⟩
  rw [ofReal_le_lowerMeasureHausdorffDim_iff ht0.le]
  by_contra hnot
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {z : EuclideanSpace ℝ (Fin 2) |
    lowerPointwiseDim μ z < ENNReal.ofReal t}
  have hE_meas : MeasurableSet E := (measurable_lowerPointwiseDim μ) measurableSet_Iio
  have hμE_pos : 0 < μ E := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hnot ?_
    rw [ae_iff]
    convert h0 using 2
    ext z
    simp [E]
  have hdimE : dimH E ≤ ENNReal.ofReal t :=
    dimH_le_of_forall_lowerPointwiseDim_le ht0.le fun z (hz : lowerPointwiseDim μ z < _) ↦ hz.le
  let E' : Set (ℝ × ℝ) := swapEuclid2 '' E
  have hE'_meas : MeasurableSet E' := swapEuclid2.measurableSet_image.mpr hE_meas
  have hcomp : ν ⊗ₘ κ = μ.map swapEuclid2 :=
    ProbabilityTheory.compProd_map_condDistrib hπ₁_meas.aemeasurable hπ₀_meas.aemeasurable
  let sliceE : ℝ → Set ℝ := fun y ↦ {x : ℝ | ∃ z ∈ E, z 0 = x ∧ z 1 = y}
  have hint_pos : 0 < ∫⁻ y : ℝ, κ y (sliceE y) ∂ν := by
    have heq : (∫⁻ y : ℝ, κ y (sliceE y) ∂ν) = μ E := by
      calc (∫⁻ y : ℝ, κ y (sliceE y) ∂ν)
          = ∫⁻ y : ℝ, κ y (Prod.mk y ⁻¹' E') ∂ν := by
              refine lintegral_congr fun y ↦ ?_
              rw [preimage_swapEuclid2_slice]
        _ = (ν ⊗ₘ κ) E' := (Measure.compProd_apply hE'_meas).symm
        _ = (μ.map swapEuclid2) E' := by rw [hcomp]
        _ = μ (swapEuclid2 ⁻¹' (swapEuclid2 '' E)) :=
              Measure.map_apply swapEuclid2.measurable hE'_meas
        _ = μ E := by rw [swapEuclid2.injective.preimage_image]
    exact heq ▸ hμE_pos
  let G_pos : Set ℝ := {y : ℝ | 0 < κ y (sliceE y)}
  have hν_G_pos : 0 < ν G_pos := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hint_pos.ne' ?_
    have hae0 : ∀ᵐ y ∂ν, κ y (sliceE y) = 0 := by
      rw [ae_iff]
      convert h0 using 2
      ext y
      simp [G_pos, pos_iff_ne_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  let A₁ : Set ℝ := {y : ℝ | ENNReal.ofReal d_y ≤ lowerPointwiseDim ν y}
  let A₂ : Set ℝ := {y : ℝ | ENNReal.ofReal d_s ≤ lowerMeasureHausdorffDim (κ y)}
  have hA₁_null : ν A₁ᶜ = 0 := by
    change ν {y : ℝ | ¬ ENNReal.ofReal d_y ≤ lowerPointwiseDim ν y} = 0
    rw [← ae_iff]
    exact (ofReal_le_lowerMeasureHausdorffDim_iff hd_y0).mp hd_y
  have hA₂_null : ν A₂ᶜ = 0 := by
    change ν {y : ℝ | ¬ ENNReal.ofReal d_s ≤ lowerMeasureHausdorffDim (κ y)} = 0
    rw [← ae_iff]
    exact hd_s
  let G₀ : Set ℝ := G_pos ∩ A₁ ∩ A₂
  have hG₀_pos : 0 < ν G₀ := by
    have heq : G₀ = G_pos \ (A₁ᶜ ∪ A₂ᶜ) := by
      ext y; simp [G₀, G_pos, A₁, A₂, and_assoc]
    rw [heq]
    exact measure_sdiff_pos_of_null_ms hν_G_pos (measure_union_null hA₁_null hA₂_null)
  have hsR_le_dimE : ENNReal.ofReal (sR + u) ≤ dimH E := by
    have hslice_hyp : ∀ y ∈ G₀, ENNReal.ofReal u < dimH (sliceE y) := fun y hy ↦ by
      have hy_pos : 0 < κ y (sliceE y) := hy.1.1
      have hy_dim : ENNReal.ofReal d_s ≤ lowerMeasureHausdorffDim (κ y) := hy.2
      have hlt_u : ENNReal.ofReal u < ENNReal.ofReal d_s :=
        (ENNReal.ofReal_lt_ofReal_iff hd_s_pos).mpr hu_lt
      exact hlt_u.trans_le (hy_dim.trans
        (lowerMeasureHausdorffDim_le_of_measurableSet_of_pos
          (slice_measurableSet hE_meas y) hy_pos))
    rcases eq_or_lt_of_le hd_y0 with rfl | hd_y_pos
    · have hsR0' : sR = 0 := hsR_eq0 rfl
      subst hsR0'
      have hFrost : IsFrostmanMeasure ν 0 (ν Set.univ) 1 :=
        ⟨zero_lt_one, measure_ne_top ν Set.univ, fun y r _ ↦ by
          simpa using measure_mono (subset_univ (Metric.closedEBall y r))⟩
      exact ofReal_add_le_dimH_of_isFrostmanMeasure_slices le_rfl hFrost hG₀_pos hu0.le
        (Or.inr ⟨hu0, hslice_hyp⟩)
    · obtain ⟨hsR_pos, hsR_dy⟩ := hdy_pos_sR hd_y_pos
      let Fm : ℕ → Set ℝ := fun m ↦
        {y ∈ G₀ | ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) →
          ν (Metric.ball y r) ≤ ENNReal.ofReal (r ^ sR)}
      have hG₀_cov : G₀ ⊆ ⋃ m : ℕ, Fm m := fun y hy ↦ by
        have hloc := (ofReal_le_lowerPointwiseDim_iff
          (exists_fin_ball_of_locallyFinite_ms ν y) d_y).mp hy.1.2 sR hsR_dy
        obtain ⟨m, hm⟩ := exists_nat_of_eventually_nhdsGT_zero_ms hloc
        exact mem_iUnion.mpr ⟨m, hy, hm⟩
      obtain ⟨m, hm_pos⟩ := exists_pos_measure_inter_of_subset_iUnion_ms hG₀_pos hG₀_cov
      let F_m : Set ℝ := G₀ ∩ Fm m
      let ν' : Measure ℝ := ν.restrict F_m
      have hν'_pos : 0 < ν' F_m := by
        simpa [ν', Measure.restrict_apply_self] using hm_pos
      let r₀ : ℝ≥0 := ((4 * (m + 1) : ℕ) : ℝ≥0)⁻¹
      have hr₀_pos : 0 < r₀ := inv_pos.mpr (Nat.cast_pos.mpr (by positivity))
      have hFrost : IsFrostmanMeasure ν' sR (ENNReal.ofReal (3 ^ sR)) r₀ := by
        refine isFrostmanMeasure_of_closedBall_le hr₀_pos ENNReal.ofReal_ne_top fun y r hr ↦ ?_
        rcases eq_zero_or_pos r with rfl | hr_pos
        · simp only [NNReal.coe_zero, Metric.closedBall_zero, ENNReal.coe_zero,
            ENNReal.zero_rpow_of_pos hsR_pos, mul_zero, nonpos_iff_eq_zero]
          by_cases hyF : y ∈ F_m
          · have hsing0 : ν {y} = 0 := by
              have htend_rpow : Tendsto (fun ρ : ℝ ↦ ρ ^ sR) (𝓝[>] 0) (𝓝 0) := by
                simpa [Real.zero_rpow hsR_pos.ne'] using
                  ((Real.continuous_rpow_const hsR_pos.le).tendsto 0).mono_left
                    nhdsWithin_le_nhds
              have htend_enn :
                  Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ sR)) (𝓝[>] 0) (𝓝 0) := by
                simpa only [ENNReal.ofReal_zero, Function.comp_def] using
                  (ENNReal.continuous_ofReal.tendsto 0).comp htend_rpow
              refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend_enn ?_)
              filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))]
                with ρ hρ
              exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hρ.1))).trans
                (hyF.2.2 ρ hρ.1 hρ.2.le)
            exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hsing0)
          · rw [Measure.restrict_apply (measurableSet_singleton y)]
            have hinter : ({y} ∩ F_m : Set ℝ) = ∅ := by
              ext z; simp [hyF]
            simp [hinter]
        · by_cases hne : (F_m ∩ Metric.closedBall y (r : ℝ)).Nonempty
          · obtain ⟨y', hy'F, hy'B⟩ := hne
            have hsub : Metric.closedBall y (r : ℝ) ⊆ Metric.ball y' (3 * (r : ℝ)) := fun z hz ↦ by
              rw [Metric.mem_closedBall] at hz hy'B
              rw [Metric.mem_ball]
              have h3 : dist z y' ≤ (r : ℝ) + (r : ℝ) :=
                (dist_triangle z y y').trans (add_le_add hz (by rwa [dist_comm]))
              linarith [NNReal.coe_pos.mpr hr_pos]
            have h3r_pos : 0 < 3 * (r : ℝ) := by positivity [NNReal.coe_pos.mpr hr_pos]
            have h3r_le : 3 * (r : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
              have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
              have hr_real : (r : ℝ) ≤ 1 / (4 * ((m : ℝ) + 1)) := by
                simpa [r₀, one_div] using (NNReal.coe_le_coe.mpr hr)
              refine (mul_le_mul_of_nonneg_left hr_real (by norm_num)).trans ?_
              rw [mul_one_div, div_le_div_iff₀ (by positivity) hm1]
              linarith
            calc ν' (Metric.closedBall y (r : ℝ))
                ≤ ν (Metric.closedBall y (r : ℝ)) := Measure.restrict_apply_le _ _
              _ ≤ ν (Metric.ball y' (3 * (r : ℝ))) := measure_mono hsub
              _ ≤ ENNReal.ofReal ((3 * (r : ℝ)) ^ sR) := hy'F.2.2 _ h3r_pos h3r_le
              _ = ENNReal.ofReal (3 ^ sR) * (r : ℝ≥0∞) ^ sR := by
                  rw [Real.mul_rpow (by norm_num) (NNReal.coe_nonneg r),
                    ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by norm_num) sR).le,
                    ← ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr hr_pos),
                    ENNReal.ofReal_coe_nnreal]
          · rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_comm,
              not_nonempty_iff_eq_empty.mp hne, measure_empty]
            exact zero_le
      exact ofReal_add_le_dimH_of_isFrostmanMeasure_slices hsR0 hFrost hν'_pos hu0.le
        (Or.inr ⟨hu0, fun y hy ↦ hslice_hyp y hy.1⟩)
  have hcontra : ENNReal.ofReal (sR + u) ≤ ENNReal.ofReal t := hsR_le_dimE.trans hdimE
  have hsu_pos : 0 < sR + u := add_pos_of_nonneg_of_pos hsR0 hu0
  exact (ENNReal.ofReal_lt_ofReal_iff hsu_pos |>.mpr htu).not_ge hcontra

end MarstrandSlicing

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Marstrand slicing concrete witness on `EuclideanSpace ℝ (Fin 2)`**: the pushforward of the
product Lebesgue probability measure on `[0, 1] × [0, 1]` to `EuclideanSpace ℝ (Fin 2)` has
exact Hausdorff dimension `2` (`HasMeasureHausdorffDim _ 2`), verified via
`ofReal_add_le_lowerMeasureHausdorffDim_of_condDistrib`. -/
theorem hasMeasureHausdorffDim_unitSquare_euclidean :
    let ν₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (ν₁.prod ν₁).map (fun p : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.2, p.1])
    HasMeasureHausdorffDim μ 2 := by
  intro ν₁ μ
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by simp [ν₁, Real.volume_Icc]⟩
  have he_eq : (fun p : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.2, p.1]) =
      swapEuclid2.symm := rfl
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [show μ = (ν₁.prod ν₁).map swapEuclid2.symm from rfl,
      Measure.isProbabilityMeasure_map_iff swapEuclid2.symm.measurable.aemeasurable]
    infer_instance
  have hμ_ne : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hmap1 : μ.map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = ν₁ := by
    have hcomp : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ∘ swapEuclid2.symm) = Prod.fst := rfl
    rw [show μ = (ν₁.prod ν₁).map swapEuclid2.symm from rfl,
      Measure.map_map (PiLp.continuous_apply 2 _ 1).measurable swapEuclid2.symm.measurable,
      hcomp, Measure.map_fst_prod, measure_univ, one_smul]
  have hcond : ProbabilityTheory.condDistrib
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) μ =ᵐ[ν₁]
      ProbabilityTheory.Kernel.const ℝ ν₁ := by
    have hcond' : ProbabilityTheory.condDistrib
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) μ =ᵐ[μ.map fun z ↦ z 1]
        ProbabilityTheory.Kernel.const ℝ ν₁ := by
      refine ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
        (PiLp.continuous_apply 2 _ 1).measurable.aemeasurable
        (PiLp.continuous_apply 2 _ 0).measurable.aemeasurable ?_
      have hcomp : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1, z 0)) ∘ swapEuclid2.symm) = id := by
        ext ⟨y, x⟩ <;> rfl
      rw [hmap1, Measure.compProd_const,
        show μ = (ν₁.prod ν₁).map swapEuclid2.symm from rfl,
        Measure.map_map ((PiLp.continuous_apply 2 _ 1).prodMk
          (PiLp.continuous_apply 2 _ 0)).measurable swapEuclid2.symm.measurable,
        hcomp, Measure.map_id]
    rwa [hmap1] at hcond'
  have hdy : ENNReal.ofReal 1 ≤
      lowerMeasureHausdorffDim (μ.map fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := by
    rw [hmap1, hasMeasureHausdorffDim_volume_Icc.1, ENNReal.ofReal_one]
  have hds : ∀ᵐ y ∂(μ.map fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1),
      ENNReal.ofReal 1 ≤ lowerMeasureHausdorffDim
        (ProbabilityTheory.condDistrib (fun z ↦ z 0) (fun z ↦ z 1) μ y) := by
    rw [hmap1]
    filter_upwards [hcond] with y hy
    rw [hy, ProbabilityTheory.Kernel.const_apply, hasMeasureHausdorffDim_volume_Icc.1,
      ENNReal.ofReal_one]
  have hlo : (2 : ℝ≥0∞) ≤ lowerMeasureHausdorffDim μ := by
    have h := ofReal_add_le_lowerMeasureHausdorffDim_of_condDistrib μ zero_le_one zero_le_one
      hdy hds
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hhi : upperMeasureHausdorffDim μ ≤ 2 := by
    refine (upperMeasureHausdorffDim_le_dimH_univ μ).trans_eq ?_
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    norm_num
  have hmid : lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ :=
    lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim hμ_ne
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- **Besicovitch multiplicity concrete witness on `ℝ`**: there exists `N > 0` such that with
`νm = volume.restrict [0, 1]` and `μ = Measure.dirac 0`, the Besicovitch sublevel set at scale
`R = 1` and ratio `c = 1` contains `[0, 1]`, hence has `νm`-measure at least `1` and at most
`(N : ℝ≥0∞)`. -/
theorem besicovitch_multiplicity_witness_real :
    ∃ N : ℕ, 0 < N ∧
      let νm : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      let μ : Measure ℝ := Measure.dirac 0
      let E : Set ℝ := {x : ℝ | ∃ r ∈ Set.Ioc (0 : ℝ) 1,
        νm (Metric.closedBall x r) ≤ ENNReal.ofReal 1 * μ (Metric.closedBall x r)}
      1 ≤ νm E ∧ νm E ≤ N := by
  obtain ⟨N, hN_pos, hN⟩ := exists_besicovitch_multiplicity ℝ
  refine ⟨N, hN_pos, ?_⟩
  intro νm μ E
  refine ⟨?_, ?_⟩
  · have hsub : Set.Icc (0 : ℝ) 1 ⊆ E := fun x hx ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, by
      have h0_mem : (0 : ℝ) ∈ Metric.closedBall x 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hμ_one : μ (Metric.closedBall x 1) = 1 :=
        Measure.dirac_apply_of_mem h0_mem
      have hν_le : νm (Metric.closedBall x 1) ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq (by simp [νm, Real.volume_Icc])
      simpa [hμ_one] using hν_le⟩
    calc (1 : ℝ≥0∞) = νm (Set.Icc (0 : ℝ) 1) := by
          simp [νm, Real.volume_Icc]
      _ ≤ νm E := measure_mono hsub
  · calc νm E ≤ ENNReal.ofReal ((N : ℝ) * 1) * μ Set.univ :=
          hN νm μ 1 1 zero_lt_one zero_le_one
      _ = N := by simp [μ]

end Witnesses

end MeasureTheory
