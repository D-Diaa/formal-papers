module

public import PaperLib.Analysis.Nevanlinna.RadialMeasure
public import PaperLib.Analysis.Nevanlinna.IteratedOrderAsymptotics

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.Counting
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Bases

/-!
# Weighted 1D Cartan Lemma and Pointwise Modulus Growth Bounds

This module establishes the one-dimensional weighted Vitali–Cartan covering estimate on
$\mathbb{R}$ and derives unconditional exceptional-set pointwise modulus bounds for meromorphic
functions of finite $(p, q)$-order across all orders $p, q \ge 1$.

## Main declarations

* `MeasureTheory.weightedCartanSet`, `MeasureTheory.weightedCartanSet_def`,
  `MeasureTheory.mem_weightedCartanSet_iff`,
  `MeasureTheory.weightedCartanSet_eq_empty_of_nonneg_of_sum_eq_zero`,
  `MeasureTheory.volume_weightedCartanSet_le`,
  `MeasureTheory.sum_mul_max_log_le_of_notMem_weightedCartanSet`,
  `MeasureTheory.exists_volume_le_weighted_cartan_set`: one-dimensional weighted Vitali–Cartan
  covering and logarithmic potential estimate.
* `ValueDistribution.exists_finiteMeasure_pointwise_norm_le_iteratedExp_rpow`: one-sided pointwise
  modulus upper bound outside an exceptional radial set of finite linear and logarithmic radial
  measure for meromorphic functions with `pqOrder p q f < ⊤` ($p, q \ge 1$).
* `ValueDistribution.exists_finiteMeasure_pointwise_norm_bounds_of_pqOrder`: two-sided pointwise
  modulus bounds outside an exceptional radial set of finite linear and logarithmic radial measure
  for non-identically-zero meromorphic functions with `pqOrder p q f < ⊤` ($p, q \ge 1$).
* `MeasureTheory.weightedCartanSet_singleton_witness`,
  `ValueDistribution.exists_finiteMeasure_pointwise_norm_bounds_cexp`: concrete non-vacuity
  witnesses.
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace MeasureTheory

/-! ### 1D Weighted Vitali–Cartan Lemma -/

section WeightedCartan

/-- The weighted Cartan exceptional set on $\mathbb{R}$ associated with centers `a : ι → ℝ`,
weights `w : ι → ℝ` on a finite index set `s : Finset ι`, and thickness scale `H : ℝ`. -/
noncomputable def weightedCartanSet {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (H : ℝ) :
    Set ℝ :=
  {x : ℝ | ∃ t > 0, ((∑ i ∈ s, w i) / H) * t < ∑ i ∈ s, if |x - a i| ≤ t then w i else 0}

/-- Definitional characterization of `MeasureTheory.weightedCartanSet`. -/
theorem weightedCartanSet_def {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (H : ℝ) :
    weightedCartanSet s a w H =
      {x : ℝ | ∃ t > 0,
        ((∑ i ∈ s, w i) / H) * t < ∑ i ∈ s, if |x - a i| ≤ t then w i else 0} := by
  rfl

/-- Membership characterization for `MeasureTheory.weightedCartanSet`. -/
@[simp, grind =]
theorem mem_weightedCartanSet_iff {ι : Type*} {s : Finset ι} {a w : ι → ℝ} {H x : ℝ} :
    x ∈ weightedCartanSet s a w H ↔
      ∃ t > 0, ((∑ i ∈ s, w i) / H) * t < ∑ i ∈ s, if |x - a i| ≤ t then w i else 0 := by
  rw [weightedCartanSet_def]
  rfl

/-- When nonnegative weights sum to zero, `MeasureTheory.weightedCartanSet` is empty. -/
theorem weightedCartanSet_eq_empty_of_nonneg_of_sum_eq_zero {ι : Type*} {s : Finset ι}
    {a w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i = 0) (H : ℝ) :
    weightedCartanSet s a w H = ∅ := by
  ext x
  simp only [mem_weightedCartanSet_iff, mem_empty_iff_false, iff_false, not_exists, not_and,
    not_lt]
  intro t _
  have hw0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW
  have hsum0 : (∑ i ∈ s, if |x - a i| ≤ t then w i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by split_ifs <;> simp [hw0 i hi]
  rw [hW, zero_div, zero_mul, hsum0]

/-- Lebesgue measure bound `volume (weightedCartanSet s a w H) ≤ ENNReal.ofReal (8 * H)` via the
Vitali covering theorem on $\mathbb{R}$. -/
theorem volume_weightedCartanSet_le {ι : Type*} {s : Finset ι} {a w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {H : ℝ} (hH : 0 < H) :
    volume (weightedCartanSet s a w H) ≤ ENNReal.ofReal (8 * H) := by
  classical
  set W : ℝ := ∑ i ∈ s, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · rw [weightedCartanSet_eq_empty_of_nonneg_of_sum_eq_zero hw hW0.symm H, measure_empty]
    exact bot_le
  let E := weightedCartanSet s a w H
  let t : ℝ → ℝ := fun x ↦
    if hx : x ∈ E then Classical.choose (mem_weightedCartanSet_iff.mp hx) else 0
  have ht_pos : ∀ {x : ℝ}, x ∈ E → 0 < t x := fun {x} hx ↦ by
    have heq : t x = Classical.choose (mem_weightedCartanSet_iff.mp hx) := dite_eq_left hx
    rw [heq]
    exact (Classical.choose_spec (mem_weightedCartanSet_iff.mp hx)).1
  have ht_spec : ∀ {x : ℝ}, x ∈ E →
      (W / H) * t x < ∑ i ∈ s, if |x - a i| ≤ t x then w i else 0 := fun {x} hx ↦ by
    have heq : t x = Classical.choose (mem_weightedCartanSet_iff.mp hx) := dite_eq_left hx
    rw [heq]
    exact (Classical.choose_spec (mem_weightedCartanSet_iff.mp hx)).2
  have ht_le : ∀ x ∈ E, t x ≤ H := fun x hx ↦ by
    have hsum_le : (∑ i ∈ s, if |x - a i| ≤ t x then w i else 0) ≤ W :=
      Finset.sum_le_sum fun i hi ↦ by
        split_ifs
        · exact le_rfl
        · exact hw i hi
    have hmul : (W / H) * t x < W := (ht_spec hx).trans_le hsum_le
    have hdiv := (lt_div_iff₀' (div_pos hW_pos hH)).mpr hmul
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hW_pos.ne'] at hdiv
    exact hdiv.le
  obtain ⟨u, huE, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      E id t H ht_le 4 (by norm_num)
  have hE_sub : E ⊆ ⋃ y ∈ u, Metric.closedBall y (4 * t y) := fun x hx ↦ by
    obtain ⟨y, hyu, hycov⟩ := hu_cov x hx
    exact Set.mem_biUnion hyu (hycov (Metric.mem_closedBall_self (ht_pos hx).le))
  have hu_cnt : u.Countable := by
    refine hu_disj.countable_of_nonempty_interior fun y hy ↦ ?_
    have hball : Metric.ball y (t y) ⊆ interior (Metric.closedBall y (t y)) :=
      Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
    exact ⟨y, hball (Metric.mem_ball_self (ht_pos (huE hy)))⟩
  have : Countable u := hu_cnt.to_subtype
  have hvol_le : volume E ≤ ∑' y : u, ENNReal.ofReal (8 * t y) := by
    refine (measure_mono hE_sub).trans ?_
    rw [Set.biUnion_eq_iUnion]
    refine (measure_iUnion_le _).trans (le_of_eq (tsum_congr fun y ↦ ?_))
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    ring_nf
  refine hvol_le.trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hsum_ofReal : (∑ y ∈ F, ENNReal.ofReal (8 * t y)) = ENNReal.ofReal (∑ y ∈ F, 8 * t y) :=
    (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg (by norm_num) (ht_pos (huE y.2)).le).symm
  rw [hsum_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_t : ∑ y ∈ F, t y ≤ H := by
    have hmul_sum : (W / H) * ∑ y ∈ F, t y ≤ W := by
      calc (W / H) * ∑ y ∈ F, t y
          = ∑ y ∈ F, (W / H) * t y := Finset.mul_sum _ _ _
        _ ≤ ∑ y ∈ F, ∑ i ∈ s, if |y.1 - a i| ≤ t y.1 then w i else 0 :=
            Finset.sum_le_sum fun y _ ↦ (ht_spec (huE y.2)).le
        _ = ∑ i ∈ s, ∑ y ∈ F, if a i ∈ Metric.closedBall y.1 (t y.1) then w i else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            have hiff : |y.1 - a i| ≤ t y.1 ↔ a i ∈ Metric.closedBall y.1 (t y.1) := by
              rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
            simp only [hiff]
        _ ≤ ∑ i ∈ s, w i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            let Fi := F.filter fun y : u ↦ a i ∈ Metric.closedBall (y : ℝ) (t y)
            have hcard : Fi.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
              rw [Finset.mem_filter] at hy₁ hy₂
              by_contra hne
              have hne_val : (y₁ : ℝ) ≠ (y₂ : ℝ) := fun h ↦ hne (Subtype.ext h)
              exact Set.disjoint_left.mp (hu_disj y₁.2 y₂.2 hne_val) hy₁.2 hy₂.2
            have hFi : (∑ y ∈ F, if a i ∈ Metric.closedBall (y : ℝ) (t y) then w i else 0) =
                (Fi.card : ℝ) * w i := by
              rw [← Finset.sum_filter (p := fun y : u ↦ a i ∈ Metric.closedBall (y : ℝ) (t y))]
              simp [Fi]
            rw [hFi]
            have hcard_r : (Fi.card : ℝ) ≤ 1 := by exact_mod_cast hcard
            nlinarith [hw i hi]
    calc ∑ y ∈ F, t y
        ≤ W / (W / H) := (le_div_iff₀' (div_pos hW_pos hH)).mpr hmul_sum
      _ = H := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hW_pos.ne']
  calc ∑ y ∈ F, 8 * t y
      = 8 * ∑ y ∈ F, t y := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * H := mul_le_mul_of_nonneg_left hsum_t (by norm_num)

private lemma intervalIntegrable_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht ↦
    (continuousAt_inv₀ (by
      rw [Set.uIcc_of_le hab] at ht
      exact (ha.trans_le ht.1).ne')).continuousWithinAt

private lemma intervalIntegrable_indicator_div_real {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (if d ≤ t then (1 : ℝ) else 0) / t) volume a b := by
  by_cases hdb : d ≤ b
  · by_cases had : a < d
    · have h1 : IntervalIntegrable (fun t : ℝ ↦ (if d ≤ t then (1 : ℝ) else 0) / t) volume a d :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ by
          rw [Set.uIoo_of_le had.le] at ht
          simp [ht.2.not_ge]
      have h2 : IntervalIntegrable (fun t : ℝ ↦ (if d ≤ t then (1 : ℝ) else 0) / t) volume d b :=
        (intervalIntegrable_inv_of_pos (ha.trans had) hdb).congr_uIoo fun t ht ↦ by
          rw [Set.uIoo_of_le hdb] at ht
          simp [ht.1.le, one_div]
      exact h1.trans h2
    · push Not at had
      exact (intervalIntegrable_inv_of_pos ha hab).congr_uIoo fun t ht ↦ by
        rw [Set.uIoo_of_le hab] at ht
        simp [had.trans ht.1.le, one_div]
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ by
      rw [Set.uIoo_of_le hab] at ht
      simp [show ¬ d ≤ t from fun h ↦ hdb (h.trans ht.2.le)]

private lemma intervalIntegral_indicator_div_eq_max_zero_log {a b d : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (had : a < d) :
    ∫ t in a..b, (if d ≤ t then (1 : ℝ) else 0) / t = max 0 (Real.log (b / d)) := by
  have hb : 0 < b := ha.trans_le hab
  have hd : 0 < d := ha.trans had
  by_cases hdb : d ≤ b
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_indicator_div_real (d := d) ha had.le)
      (intervalIntegrable_indicator_div_real (d := d) hd hdb)).symm
    have h1 : ∫ t in a..d, (if d ≤ t then (1 : ℝ) else 0) / t = 0 := by
      rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [Set.uIoo_of_le had.le] at ht
          simp [ht.2.not_ge],
        intervalIntegral.integral_zero]
    have h2 : ∫ t in d..b, (if d ≤ t then (1 : ℝ) else 0) / t = Real.log (b / d) := by
      rw [intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦ t⁻¹) fun t ht ↦ by
          rw [Set.uIoo_of_le hdb] at ht
          simp [ht.1.le, one_div],
        integral_inv_of_pos hd hb]
    have hlog_nn : 0 ≤ Real.log (b / d) := Real.log_nonneg ((one_le_div hd).mpr hdb)
    rw [hsplit, h1, zero_add, h2, max_eq_right hlog_nn]
  · push Not at hdb
    have hint0 : ∫ t in a..b, (if d ≤ t then (1 : ℝ) else 0) / t = 0 := by
      rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [Set.uIoo_of_le hab] at ht
          simp [(ht.2.trans hdb).not_ge],
        intervalIntegral.integral_zero]
    have hlog_np : Real.log (b / d) ≤ 0 :=
      Real.log_nonpos (div_pos hb hd).le ((div_le_one hd).mpr hdb.le)
    rw [hint0, max_eq_left hlog_np]

/-- Pointwise logarithmic potential bound outside `MeasureTheory.weightedCartanSet`. -/
theorem sum_mul_max_log_le_of_notMem_weightedCartanSet {ι : Type*} {s : Finset ι}
    {a w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {H R x : ℝ} (hH : 0 < H) (hR : 0 < R)
    (hxE : x ∉ weightedCartanSet s a w H) (hxa : ∀ i ∈ s, x ≠ a i) :
    ∑ i ∈ s, w i * max 0 (Real.log (2 * R / |x - a i|)) ≤
      (∑ i ∈ s, w i) * (1 + max 0 (Real.log (2 * R / H))) := by
  classical
  set W : ℝ := ∑ i ∈ s, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [W]
  let m : ℝ := s.inf' hs (fun i ↦ |x - a i|)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hs).mpr fun i hi ↦ abs_pos.mpr (sub_ne_zero.mpr (hxa i hi))
  set B : ℝ := 2 * R
  have hB_pos : 0 < B := by positivity
  let ε₀ : ℝ := min H (min B m) / 2
  have hε_eq : ε₀ = min H (min B m) / 2 := rfl
  have hε_pos : 0 < ε₀ := by positivity
  have hm1 := min_le_left H (min B m)
  have hm2 := min_le_right H (min B m)
  have hm3 := min_le_left B m
  have hm4 := min_le_right B m
  have hε_lt_H : ε₀ < H := by linarith
  have hε_lt_B : ε₀ < B := by linarith
  have hε_lt_d : ∀ i ∈ s, ε₀ < |x - a i| := fun i hi ↦ by
    have him : m ≤ |x - a i| := Finset.inf'_le _ hi
    linarith
  let n_x : ℝ → ℝ := fun t ↦ ∑ i ∈ s, if |x - a i| ≤ t then w i else 0
  have hn_int : ∀ i ∈ s,
      IntervalIntegrable (fun t ↦ w i * ((if |x - a i| ≤ t then (1 : ℝ) else 0) / t))
        volume ε₀ B := fun i _ ↦
    (intervalIntegrable_indicator_div_real hε_pos hε_lt_B.le).const_mul _
  have hnx_repr : ∀ t : ℝ,
      n_x t / t = ∑ i ∈ s, w i * ((if |x - a i| ≤ t then (1 : ℝ) else 0) / t) := fun t ↦ by
    dsimp [n_x]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hsum_eq :
      ∑ i ∈ s, w i * max 0 (Real.log (B / |x - a i|)) = ∫ t in ε₀..B, n_x t / t := by
    simp_rw [hnx_repr]
    rw [intervalIntegral.integral_finsetSum hn_int]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_indicator_div_eq_max_zero_log hε_pos hε_lt_B.le (hε_lt_d i hi)]
  have hnx_int : IntervalIntegrable (fun t ↦ n_x t / t) volume ε₀ B := by
    have hcongr : (fun t ↦ n_x t / t) =
        ∑ i ∈ s, fun t ↦ w i * ((if |x - a i| ≤ t then (1 : ℝ) else 0) / t) := by
      ext t
      rw [hnx_repr, Finset.sum_apply]
    rw [hcongr]
    exact IntervalIntegrable.sum s fun i hi ↦ hn_int i hi
  let c : ℝ := min H B
  have hε_le_c : ε₀ ≤ c := le_min hε_lt_H.le hε_lt_B.le
  have hc_le_B : c ≤ B := min_le_right H B
  have hc_mem : c ∈ Set.uIcc ε₀ B := Set.mem_uIcc_of_le hε_le_c hc_le_B
  have hint_split : ∫ t in ε₀..B, n_x t / t =
      (∫ t in ε₀..c, n_x t / t) + ∫ t in c..B, n_x t / t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hnx_int.mono_set (Set.uIcc_subset_uIcc_left hc_mem))
      (hnx_int.mono_set (Set.uIcc_subset_uIcc_right hc_mem))).symm
  have hpiece1 : ∫ t in ε₀..c, n_x t / t ≤ W := by
    have hmono : ∫ t in ε₀..c, n_x t / t ≤ ∫ _ in ε₀..c, (W / H) := by
      refine intervalIntegral.integral_mono_on hε_le_c
        (hnx_int.mono_set (Set.uIcc_subset_uIcc_left hc_mem))
        intervalIntegrable_const fun t ht ↦ ?_
      have ht_pos : 0 < t := hε_pos.trans_le ht.1
      have hnot : ¬ (W / H) * t < n_x t :=
        fun hlt ↦ hxE (mem_weightedCartanSet_iff.mpr ⟨t, ht_pos, hlt⟩)
      rw [not_lt] at hnot
      exact (div_le_iff₀ ht_pos).mpr hnot
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hcH : c - ε₀ ≤ H := by linarith [min_le_left H B]
    calc (c - ε₀) * (W / H)
        ≤ H * (W / H) := mul_le_mul_of_nonneg_right hcH (div_nonneg hW_nn hH.le)
      _ = W := mul_div_cancel₀ _ hH.ne'
  have hpiece2 : ∫ t in c..B, n_x t / t ≤ W * max 0 (Real.log (B / H)) := by
    by_cases hBH : B ≤ H
    · have hcB : c = B := min_eq_right hBH
      have hlog_np : Real.log (B / H) ≤ 0 :=
        Real.log_nonpos (div_pos hB_pos hH).le ((div_le_one hH).mpr hBH)
      rw [hcB, intervalIntegral.integral_same, max_eq_left hlog_np, mul_zero]
    · push Not at hBH
      have hcH : c = H := min_eq_left hBH.le
      rw [hcH]
      have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ W * t⁻¹) volume H B :=
        (intervalIntegrable_inv_of_pos hH hBH.le).const_mul W
      have hmono : ∫ t in H..B, n_x t / t ≤ ∫ t in H..B, W * t⁻¹ := by
        refine intervalIntegral.integral_mono_on hBH.le
          (hnx_int.mono_set (Set.uIcc_subset_uIcc_right (hcH ▸ hc_mem)))
          hint_rhs fun t ht ↦ ?_
        have ht_pos : 0 < t := hH.trans_le ht.1
        have hn_le : n_x t ≤ W :=
          Finset.sum_le_sum fun i hi ↦ by
            split_ifs
            · exact le_rfl
            · exact hw i hi
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hn_le (inv_nonneg.mpr ht_pos.le)
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hH hB_pos]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hW_nn
  rw [hsum_eq, hint_split]
  linarith

/-- **1D Weighted Vitali–Cartan Lemma**: given nonnegative weights `w : ι → ℝ` on a finite set
`s : Finset ι`, centers `a : ι → ℝ`, and scales `H, R > 0`, there exists an exceptional set
`E : Set ℝ` of Lebesgue measure at most `ENNReal.ofReal (8 * H)` outside which the truncated
logarithmic potential is bounded by `(∑ i ∈ s, w i) * (1 + max 0 (Real.log (2 * R / H)))`. -/
theorem exists_volume_le_weighted_cartan_set {ι : Type*} (s : Finset ι) (a w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {H R : ℝ} (hH : 0 < H) (hR : 0 < R) :
    ∃ E : Set ℝ,
      volume E ≤ ENNReal.ofReal (8 * H) ∧
      ∀ x ∉ E, (∀ i ∈ s, x ≠ a i) →
        ∑ i ∈ s, w i * max 0 (Real.log (2 * R / |x - a i|)) ≤
          (∑ i ∈ s, w i) * (1 + max 0 (Real.log (2 * R / H))) :=
  ⟨weightedCartanSet s a w H, volume_weightedCartanSet_le hw hH,
    fun _ hxE hxa ↦ sum_mul_max_log_le_of_notMem_weightedCartanSet hw hH hR hxE hxa⟩

/-- Witness for `MeasureTheory.weightedCartanSet` on a singleton point mass. -/
theorem weightedCartanSet_singleton_witness :
    volume (weightedCartanSet ({()} : Finset Unit) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 1) ≤
      ENNReal.ofReal 8 := by
  simpa using volume_weightedCartanSet_le
    (s := ({()} : Finset Unit)) (a := fun _ ↦ (0 : ℝ)) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) zero_lt_one

end WeightedCartan

end MeasureTheory

namespace ValueDistribution

open Real

/-! ### Auxiliary Lemmas for Pointwise Modulus Bounds -/

private lemma countable_of_eventually_codiscrete {P : ℂ → Prop}
    (hP : ∀ᶠ z in codiscrete ℂ, P z) :
    {z : ℂ | ¬ P z}.Countable := by
  have hsub : {z : ℂ | ¬ P z} ⊆ ⋃ n : ℕ, Metric.closedBall (0 : ℂ) (n : ℝ) \ {z : ℂ | P z} := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    refine Set.mem_iUnion.mpr ⟨n, ?_, hz⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  have hmem : {z : ℂ | P z} ∈ codiscreteWithin (Metric.closedBall (0 : ℂ) (n : ℝ)) :=
    Filter.codiscreteWithin_mono (Set.subset_univ _) hP
  exact ((isCompact_closedBall (0 : ℂ) (n : ℝ)).finite_sdiff_of_mem_codiscreteWithin
    hmem).countable

private lemma countable_not_analytic_or_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) :
    {u : ℂ | ¬ (AnalyticAt ℂ f u ∧ f u ≠ 0)}.Countable := by
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
    hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, hu⟩)
  have hsub : {u : ℂ | ¬ (AnalyticAt ℂ f u ∧ f u ≠ 0)} ⊆
      ⋃ n : ℕ, Metric.closedBall (0 : ℂ) (n : ℝ) \ {u : ℂ | AnalyticAt ℂ f u ∧ f u ≠ 0} := by
    intro u hu
    obtain ⟨n, hn⟩ := exists_nat_ge ‖u‖
    refine Set.mem_iUnion.mpr ⟨n, ?_, hu⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  have hf_n : MeromorphicOn f (Metric.closedBall (0 : ℂ) (n : ℝ)) := fun x _ ↦ hf x
  have hmem : {u : ℂ | AnalyticAt ℂ f u ∧ f u ≠ 0} ∈
      codiscreteWithin (Metric.closedBall (0 : ℂ) (n : ℝ)) :=
    Filter.inter_mem hf_n.analyticAt_mem_codiscreteWithin
      (hf_n.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
  exact ((isCompact_closedBall (0 : ℂ) (n : ℝ)).finite_sdiff_of_mem_codiscreteWithin
    hmem).countable

private lemma linear_mul_iteratedExp_add_le {k : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hA : 1 ≤ A)
    (hB : 0 ≤ B) :
    ∃ K ≥ 0, ∀ x : ℝ, 0 ≤ x → A * Real.iteratedExp k x + B ≤ Real.iteratedExp k (x + K) := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k generalizing A B with
    | zero =>
      have hAB : 1 ≤ A + B := by linarith
      refine ⟨Real.log (A + B), Real.log_nonneg hAB, fun x hx ↦ ?_⟩
      have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx
      calc A * Real.iteratedExp 1 x + B
          = A * Real.exp x + B := rfl
        _ ≤ (A + B) * Real.exp x := by nlinarith
        _ = Real.exp (x + Real.log (A + B)) := by
            rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hAB), mul_comm]
        _ = Real.iteratedExp 1 (x + Real.log (A + B)) := rfl
    | succ k ih =>
      have hAB : 1 ≤ A + B := by linarith
      obtain ⟨K, hK_nn, hK⟩ := ih le_rfl (Real.log_nonneg hAB)
      refine ⟨K, hK_nn, fun x hx ↦ ?_⟩
      have hprev_nn : 0 ≤ Real.iteratedExp (k + 1) x := (Real.iteratedExp_pos (by omega) x).le
      have hexp1 : 1 ≤ Real.exp (Real.iteratedExp (k + 1) x) := Real.one_le_exp hprev_nn
      calc A * Real.iteratedExp (k + 2) x + B
          = A * Real.exp (Real.iteratedExp (k + 1) x) + B := rfl
        _ ≤ (A + B) * Real.exp (Real.iteratedExp (k + 1) x) := by nlinarith
        _ = Real.exp (1 * Real.iteratedExp (k + 1) x + Real.log (A + B)) := by
            rw [one_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hAB), mul_comm]
        _ ≤ Real.exp (Real.iteratedExp (k + 1) (x + K)) := Real.exp_le_exp.mpr (hK x hx)
        _ = Real.iteratedExp (k + 2) (x + K) := rfl

private lemma self_le_iteratedExp (m : ℕ) (x : ℝ) : x ≤ Real.iteratedExp m x := by
  induction m with
  | zero => simp
  | succ m ih => exact ih.trans (Real.add_one_le_exp _ |>.trans' (by linarith))

private lemma tendsto_rpow_add_const_div_rpow {ρ ε A B : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    Tendsto (fun x : ℝ ↦ (A * x ^ (ρ + ε / 2) + B) / x ^ (ρ + ε)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun x : ℝ ↦ A * x ^ (-(ε / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (half_pos hε)).const_mul A
  have ht2 : Tendsto (fun x : ℝ ↦ B / x ^ (ρ + ε)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
  have ht := ht1.add ht2
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsum_exp : x ^ (ρ + ε) = x ^ (ρ + ε / 2) * x ^ (ε / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [Real.rpow_neg hx.le, hsum_exp]
  field_simp [(Real.rpow_pos_of_pos hx (ρ + ε / 2)).ne',
    (Real.rpow_pos_of_pos hx (ε / 2)).ne', (Real.rpow_pos_of_pos hx (ρ + ε)).ne']

private lemma planarPoissonIntegral_log_norm_le {f : ℂ → ℂ} (hf : Meromorphic f) {R : ℝ}
    (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R / 2) :
    TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z ≤
      6 * characteristic f ⊤ R +
        3 * max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have habsR : |R| = R := abs_of_pos hR_pos
  have hz_ball : z ∈ Metric.ball (0 : ℂ) |R| := by
    rw [Metric.mem_ball, dist_zero_right, habsR]
    linarith
  have hK := TauCeti.continuousOn_poissonKernel (c := (0 : ℂ))
    (Set.disjoint_right.mp Metric.sphere_disjoint_ball hz_ball)
  have hlog_int : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    hf.meromorphicOn.circleIntegrable_log_norm
  have hprod_int : CircleIntegrable (poissonKernel 0 z • fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    hlog_int.continuousOn_smul hK
  have h3_int : CircleIntegrable (fun ζ ↦ (3 : ℝ) • |Real.log ‖f ζ‖|) 0 R :=
    hlog_int.abs.const_smul (a := (3 : ℝ))
  have hpt : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
      |(poissonKernel 0 z • fun ζ ↦ Real.log ‖f ζ‖) ζ| ≤ (3 : ℝ) • |Real.log ‖f ζ‖| :=
    fun ζ hζ ↦ by
      have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right, habsR] using hζ
      have hK_nn : 0 ≤ poissonKernel 0 z ζ :=
        TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, hζ_norm]; linarith)
      have hdist : R - ‖z‖ ≤ ‖ζ - z‖ := by
        have h1 := abs_norm_sub_norm_le ζ z
        rw [hζ_norm] at h1
        exact (le_abs_self _).trans h1
      have hdiff_pos : 0 < R - ‖z‖ := by linarith
      have hK_le : poissonKernel 0 z ζ ≤ 3 := by
        rw [poissonKernel_def, sub_zero, sub_zero, hζ_norm]
        have hdiv_le : (R ^ 2 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 ≤ (R ^ 2 - ‖z‖ ^ 2) / (R - ‖z‖) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith [norm_nonneg z]) (sq_pos_of_pos hdiff_pos)
            (sq_le_sq' (by linarith) hdist)
        have hid : (R ^ 2 - ‖z‖ ^ 2) / (R - ‖z‖) ^ 2 = (R + ‖z‖) / (R - ‖z‖) := by
          field_simp [hdiff_pos.ne']
          ring
        have h3 : (R + ‖z‖) / (R - ‖z‖) ≤ 3 := (div_le_iff₀ hdiff_pos).mpr (by linarith)
        exact hdiv_le.trans (hid ▸ h3)
      change |poissonKernel 0 z ζ * Real.log ‖f ζ‖| ≤ 3 * |Real.log ‖f ζ‖|
      rw [abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)
  have havg_le : TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z ≤
      3 * circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R := by
    rw [TauCeti.planarPoissonIntegral_def]
    refine (le_abs_self _).trans (abs_circleAverage_le_circleAverage_abs.trans ?_)
    have hmono := circleAverage_mono hprod_int.abs h3_int hpt
    simpa only [smul_eq_mul] using hmono.trans_eq (circleAverage_fun_smul (a := (3 : ℝ))
      (f := fun ζ ↦ |Real.log ‖f ζ‖|) (c := (0 : ℂ)) (R := R))
  rw [circleAverage_abs_log_norm_eq hf] at havg_le
  have hm_top : proximity f ⊤ R ≤ characteristic f ⊤ R :=
    le_add_of_nonneg_right (logCounting_nonneg hR)
  have hm_zero : proximity f 0 R ≤ characteristic f⁻¹ ⊤ R := by
    rw [proximity_zero_of_complexValued, ← proximity_top]
    exact le_add_of_nonneg_right (logCounting_nonneg hR)
  have hcf := characteristic_sub_characteristic_inv_le hf (R := R)
  have hT_inv : characteristic f⁻¹ ⊤ R ≤
      characteristic f ⊤ R +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    linarith [(abs_le.mp hcf).1]
  linarith

private lemma neg_log_norm_blaschkeFactor_le {R : ℝ} {a z : ℂ} (hR : 0 < R) (ha : ‖a‖ < R)
    (hz : ‖z‖ ≤ R) (hza_norm : ‖z‖ ≠ ‖a‖) :
    -Real.log ‖blaschkeFactor R a z‖ ≤ max 0 (Real.log (2 * R / |‖z‖ - ‖a‖|)) := by
  have hden_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ :=
    norm_pos_iff.mpr (denom_blaschkeFactor_ne_zero hR ha hz)
  have hza : z ≠ a := fun h ↦ hza_norm (congrArg norm h)
  have hza_pos : 0 < |‖z‖ - ‖a‖| := abs_pos.mpr (sub_ne_zero.mpr hza_norm)
  have hnum_pos : 0 < R * ‖z - a‖ := mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
  have hnum_ge : R * |‖z‖ - ‖a‖| ≤ R * ‖z - a‖ :=
    mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z a) hR.le
  have hden_le : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ≤ 2 * R ^ 2 := by
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖
        ≤ ‖(R : ℂ) ^ 2‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = R ^ 2 + ‖a‖ * ‖z‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj]
      _ ≤ R ^ 2 + R * R := by gcongr
      _ = 2 * R ^ 2 := by ring
  have hratio_le : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ / (R * ‖z - a‖) ≤
      2 * R / |‖z‖ - ‖a‖| := by
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ / (R * ‖z - a‖)
        ≤ (2 * R ^ 2) / (R * |‖z‖ - ‖a‖|) :=
          div_le_div₀ (by positivity) hden_le (mul_pos hR hza_pos) hnum_ge
      _ = 2 * R / |‖z‖ - ‖a‖| := by field_simp [hR.ne', hza_pos.ne']
  have hlog_eq : -Real.log ‖blaschkeFactor R a z‖ =
      Real.log (‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ / (R * ‖z - a‖)) := by
    rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      ← Real.log_inv, inv_div]
  rw [hlog_eq]
  exact (Real.log_le_log (div_pos hden_pos hnum_pos) hratio_le).trans (le_max_right _ _)

private lemma log_norm_le_shell_bound {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤) {R H : ℝ} (hR : 10 < R) (hH : 0 < H)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, MeromorphicOn.divisor f Set.univ ζ = 0)
    {S_m : Finset ℂ}
    (hS_iff : ∀ a, a ∈ S_m ↔ a ∈ (MeromorphicOn.divisor f (Metric.closedBall 0 R)).support)
    {z : ℂ} (hz : ‖z‖ ≤ R / 2) (hfz : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0)
    (hz_notMem_a : ∀ a ∈ S_m, ‖z‖ ≠ ‖a‖)
    (hz_notMem_E : ‖z‖ ∉ MeasureTheory.weightedCartanSet S_m (fun a ↦ ‖a‖)
      (fun a ↦ |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)|) H)
    {R' : ℝ} (hRR' : R < R')
    (hW_bound : (∑ a ∈ S_m, |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)|) *
        Real.log (R' / R) ≤
      2 * characteristic f ⊤ R' +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) :
    Real.log ‖f z‖ ≤
      6 * characteristic f ⊤ R +
        3 * max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| +
        (1 + max 0 (Real.log (2 * R / H))) / Real.log (R' / R) *
          (2 * characteristic f ⊤ R' +
            max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let D_m := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R)
  have hsph_cb : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, D_m ζ = 0 := fun ζ hζ ↦ by
    dsimp [D_m]
    rw [MeromorphicOn.divisor_apply (fun x _ ↦ hf x) (Metric.sphere_subset_closedBall hζ)]
    have hu := hsph ζ hζ
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ ζ)] at hu
    exact hu
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hpj := poisson_jensen_formula hR_pos (fun x _ ↦ hf x) (fun u _ ↦ hntop u)
    hsph_cb hz_ball hfz hfz0
  have hS_ball : ∀ a ∈ S_m, ‖a‖ < R := fun a ha ↦ by
    have ha_supp : a ∈ D_m.support := (hS_iff a).mp ha
    have ha_cb : a ∈ Metric.closedBall (0 : ℂ) R := D_m.supportWithinDomain ha_supp
    have ha_le : ‖a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ha_cb
    exact ha_le.lt_of_ne fun heq ↦
      ha_supp (hsph_cb a (by simpa [Metric.mem_sphere, dist_zero_right] using heq))
  have hpoisson := planarPoissonIntegral_log_norm_le hf hR1 hz
  have hblaschke_sum :
      (∑ᶠ a ∈ Metric.ball (0 : ℂ) R, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a z‖) =
        ∑ a ∈ S_m, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a z‖ := by
    refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
      (fun a ha ↦ Metric.mem_ball.mpr (by simpa [dist_zero_right] using hS_ball a ha))
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
    exact (hS_iff a).mpr ha.2.1
  have hblaschke_le :
      (∑ a ∈ S_m, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a z‖) ≤
        ∑ a ∈ S_m, |(D_m a : ℝ)| * max 0 (Real.log (2 * R / |‖z‖ - ‖a‖|)) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hza : z ≠ a := fun h ↦ hz_notMem_a a ha (congrArg norm h)
    have hbf_pos : 0 < ‖blaschkeFactor R a z‖ :=
      norm_pos_iff.mpr (blaschkeFactor_ne_zero hR_pos (hS_ball a ha) (by linarith) hza)
    have hbf_le1 : ‖blaschkeFactor R a z‖ ≤ 1 :=
      norm_blaschkeFactor_le_one_of_mem_closedBall hR_pos (hS_ball a ha) (by linarith)
    have hneg_nn : 0 ≤ -Real.log ‖blaschkeFactor R a z‖ :=
      neg_nonneg.mpr (Real.log_nonpos hbf_pos.le hbf_le1)
    have hstep1 : (D_m a : ℝ) * Real.log ‖blaschkeFactor R a z‖ =
        (-(D_m a : ℝ)) * (-Real.log ‖blaschkeFactor R a z‖) := by ring
    have hstep2 : (-(D_m a : ℝ)) * (-Real.log ‖blaschkeFactor R a z‖) ≤
        |(D_m a : ℝ)| * (-Real.log ‖blaschkeFactor R a z‖) :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) hneg_nn
    have hstep3 : |(D_m a : ℝ)| * (-Real.log ‖blaschkeFactor R a z‖) ≤
        |(D_m a : ℝ)| * max 0 (Real.log (2 * R / |‖z‖ - ‖a‖|)) :=
      mul_le_mul_of_nonneg_left
        (neg_log_norm_blaschkeFactor_le hR_pos (hS_ball a ha) (by linarith) (hz_notMem_a a ha))
        (abs_nonneg _)
    exact hstep1 ▸ hstep2.trans hstep3
  have hcartan := MeasureTheory.sum_mul_max_log_le_of_notMem_weightedCartanSet
    (s := S_m) (a := fun a ↦ ‖a‖) (w := fun a ↦ |(D_m a : ℝ)|)
    (fun _ _ ↦ abs_nonneg _) hH hR_pos hz_notMem_E hz_notMem_a
  have hlogR'_pos : 0 < Real.log (R' / R) := Real.log_pos ((one_lt_div hR_pos).mpr hRR')
  have hW_le : (∑ a ∈ S_m, |(D_m a : ℝ)|) ≤
      (2 * characteristic f ⊤ R' +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log (R' / R) :=
    (le_div_iff₀ hlogR'_pos).mpr hW_bound
  have hfac_nn : 0 ≤ 1 + max 0 (Real.log (2 * R / H)) := by positivity
  have hcartan2 :
      (∑ a ∈ S_m, |(D_m a : ℝ)|) * (1 + max 0 (Real.log (2 * R / H))) ≤
        (1 + max 0 (Real.log (2 * R / H))) / Real.log (R' / R) *
          (2 * characteristic f ⊤ R' +
            max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) :=
    calc (∑ a ∈ S_m, |(D_m a : ℝ)|) * (1 + max 0 (Real.log (2 * R / H)))
        ≤ ((2 * characteristic f ⊤ R' +
            max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
            Real.log (R' / R)) * (1 + max 0 (Real.log (2 * R / H))) :=
          mul_le_mul_of_nonneg_right hW_le hfac_nn
      _ = (1 + max 0 (Real.log (2 * R / H))) / Real.log (R' / R) *
            (2 * characteristic f ⊤ R' +
              max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := by ring
  linarith [hpj, hblaschke_sum, hblaschke_le, hcartan, hcartan2, hpoisson]

private lemma sum_abs_divisor_mul_log_le_characteristic {f : ℂ → ℂ} (hf : Meromorphic f)
    {R R' : ℝ} (hR1 : 1 ≤ R) (hRR' : R < R')
    (hD : (MeromorphicOn.divisor f (Metric.closedBall 0 R)).support.Finite) :
    (∑ a ∈ hD.toFinset, |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)|) *
        Real.log (R' / R) ≤
      2 * characteristic f ⊤ R' +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let D := MeromorphicOn.divisor f Set.univ
  have hpos_le := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting (D := D⁺)
    (posPart_nonneg D) hR1 hRR'
  have hneg_le := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting (D := D⁻)
    (negPart_nonneg D) hR1 hRR'
  have hpos_fin : (D⁺.toClosedBall R).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 |R|)
  have hneg_fin : (D⁻.toClosedBall R).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 |R|)
  let U : Finset ℂ := hD.toFinset ∪ hpos_fin.toFinset ∪ hneg_fin.toFinset
  have hsum_D :
      (∑ a ∈ hD.toFinset, |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)|) =
        ∑ a ∈ U, |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)| :=
    Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left) fun a _ ha ↦ by
      simp [not_not.mp (mt hD.mem_toFinset.mpr ha)]
  have hsum_split :
      (∑ a ∈ U, |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)|) =
        (∑ᶠ a, ((D⁺.toClosedBall R a : ℤ) : ℝ)) + ∑ᶠ a, ((D⁻.toClosedBall R a : ℤ) : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U), finsum_eq_sum_of_support_subset _ (s := U),
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ Metric.closedBall (0 : ℂ) R
      · have ha_abs : a ∈ Metric.closedBall (0 : ℂ) |R| := by rwa [abs_of_pos hR_pos]
        rw [hf.meromorphicOn.divisor_apply ha,
          Function.locallyFinsuppWithin.toClosedBall_eval_within _ ha_abs,
          Function.locallyFinsuppWithin.toClosedBall_eval_within _ ha_abs,
          ← hf.meromorphicOn.divisor_apply (Set.mem_univ a)]
        have habs : |D a| = D⁺ a + D⁻ a := by
          change |D a| = max (D a) 0 + max (-D a) 0
          rcases le_or_gt 0 (D a) with h0 | h0
          · rw [abs_of_nonneg h0, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), add_zero]
          · rw [abs_of_neg h0, max_eq_right h0.le, max_eq_left (neg_nonneg.mpr h0.le), zero_add]
        exact_mod_cast habs
      · have ha_abs : a ∉ Metric.closedBall (0 : ℂ) |R| := by rwa [abs_of_pos hR_pos]
        simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha,
          Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha_abs]
    · exact fun a ha ↦ Finset.mem_coe.mpr <| Finset.mem_union_right _ <|
        hneg_fin.mem_toFinset.mpr fun h0 ↦ Function.mem_support.mp ha (by simp [h0])
    · exact fun a ha ↦ Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
        Finset.mem_union_right _ <| hpos_fin.mem_toFinset.mpr fun h0 ↦
          Function.mem_support.mp ha (by simp [h0])
  have hN0 : D⁺.logCounting R' = logCounting f⁻¹ ⊤ R' := by
    rw [logCounting_inv, logCounting_zero]
  have hN_sum :
      (∑ a ∈ hD.toFinset, |(MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ)|) *
          Real.log (R' / R) ≤
        logCounting f ⊤ R' + logCounting f⁻¹ ⊤ R' := by
    rw [hsum_D, hsum_split, add_mul]
    linarith [show D⁻.logCounting R' = logCounting f ⊤ R' from rfl]
  have hNT1 : logCounting f ⊤ R' ≤ characteristic f ⊤ R' :=
    le_add_of_nonneg_left (proximity_nonneg (f := f) (a := ⊤) R')
  have hNT2 : logCounting f⁻¹ ⊤ R' ≤ characteristic f⁻¹ ⊤ R' :=
    le_add_of_nonneg_left (proximity_nonneg (f := f⁻¹) (a := ⊤) R')
  have hcf := characteristic_sub_characteristic_inv_le hf (R := R')
  linarith [hN_sum, (abs_le.mp hcf).1]

private lemma eventually_shell_to_pointwise_q_one {p : ℕ} {ρ ε C_f : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hC_f : 0 ≤ C_f) :
    ∃ M₀ : ℝ, 4 ≤ M₀ ∧ ∀ r : ℝ, M₀ ≤ r →
      22 * Real.log (3 * r) * Real.iteratedExp (p - 1) ((6 * r) ^ (ρ + ε / 2)) +
        11 * C_f * Real.log (3 * r) ≤
        Real.iteratedExp (p - 1) (r ^ (ρ + ε)) := by
  let σ : ℝ := ρ + ε / 2
  have hσ_pos : 0 < σ := by positivity
  have hlog3_rpow : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun r : ℝ ↦ Real.log (3 * r) / r ^ δ) atTop (𝓝 0) := fun {δ} hδ ↦ by
    have ht := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have hscale : Tendsto (fun r : ℝ ↦ (3 : ℝ) ^ δ * (Real.log (3 * r) / (3 * r) ^ δ))
        atTop (𝓝 ((3 : ℝ) ^ δ * 0)) := ht.const_mul ((3 : ℝ) ^ δ)
    rw [mul_zero] at hscale
    refine hscale.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.mul_rpow (by norm_num) hr.le]
    field_simp [(Real.rpow_pos_of_pos hr δ).ne']
  cases hp' : p - 1 with
  | zero =>
    have hq1 : Tendsto (fun r : ℝ ↦
        (22 * 6 ^ σ * Real.log (3 * r) * r ^ σ + 11 * C_f * Real.log (3 * r)) / r ^ (ρ + ε))
        atTop (𝓝 0) := by
      have ht1 := (hlog3_rpow (half_pos hε)).const_mul (22 * 6 ^ σ)
      have ht2 := (hlog3_rpow (by positivity : 0 < ρ + ε)).const_mul (11 * C_f)
      simpa [mul_zero, add_zero] using (ht1.add ht2).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have hsum_exp : r ^ (ρ + ε) = r ^ σ * r ^ (ε / 2) := by
          rw [← Real.rpow_add hr]
          congr 1
          dsimp [σ]
          ring
        rw [hsum_exp]
        field_simp [(Real.rpow_pos_of_pos hr σ).ne', (Real.rpow_pos_of_pos hr (ε / 2)).ne',
          (Real.rpow_pos_of_pos hr (ρ + ε)).ne'])
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hq1.eventually (Iic_mem_nhds zero_lt_one))
    refine ⟨max 4 M₁, le_max_left _ _, fun r hr ↦ ?_⟩
    have hr0 : 0 < r := by linarith [le_max_left 4 M₁]
    have hdiv_le := hM₁ r ((le_max_right 4 M₁).trans hr)
    have hmul_le := (div_le_one (Real.rpow_pos_of_pos hr0 (ρ + ε))).mp hdiv_le
    rw [Real.iteratedExp_zero, Real.iteratedExp_zero, Real.mul_rpow (by norm_num) hr0.le]
    linarith [hmul_le]
  | succ k' =>
    have hM_bound : ∀ {r : ℝ}, 4 ≤ r →
        22 * Real.log (3 * r) * Real.iteratedExp (k' + 1) ((6 * r) ^ σ) +
          11 * C_f * Real.log (3 * r) ≤
          (22 + 11 * C_f) * Real.log (3 * r) * Real.iteratedExp (k' + 1) ((6 * r) ^ σ) :=
      fun {r} hr4 ↦ by
        have h0 : 0 ≤ Real.iteratedExp k' ((6 * r) ^ σ) := by
          cases k' with
          | zero => exact Real.rpow_nonneg (by linarith) σ
          | succ m => exact (Real.iteratedExp_pos (by omega) _).le
        have hexp1 : 1 ≤ Real.iteratedExp (k' + 1) ((6 * r) ^ σ) := Real.one_le_exp h0
        have hlog_nn : 0 ≤ Real.log (3 * r) := Real.log_nonneg (by linarith)
        have hdiff : 0 ≤ 11 * C_f * Real.log (3 * r) *
            (Real.iteratedExp (k' + 1) ((6 * r) ^ σ) - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hexp1)
        linarith
    have hlogM_div : Tendsto (fun r : ℝ ↦
        Real.log ((22 + 11 * C_f) * Real.log (3 * r)) / r ^ σ) atTop (𝓝 0) := by
      let A : ℝ := 3 * (22 + 11 * C_f)
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have htop : Tendsto (fun r : ℝ ↦ (Real.log A + Real.log r) / r ^ σ) atTop (𝓝 0) := by
        simpa [add_div] using (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hσ_pos)).add
          ((isLittleO_log_rpow_atTop hσ_pos).tendsto_div_nhds_zero)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr4
        have hlog3_ge1 : 1 ≤ Real.log (3 * r) :=
          (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith)).le
        have hM1 : 1 ≤ (22 + 11 * C_f) * Real.log (3 * r) := by nlinarith
        exact div_nonneg (Real.log_nonneg hM1) (Real.rpow_nonneg (by linarith) σ)
      · filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr4
        have hlog3_le : Real.log (3 * r) ≤ 3 * r :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have hM_le : (22 + 11 * C_f) * Real.log (3 * r) ≤ A * r := by
          dsimp [A]; nlinarith
        have hlog_le :
            Real.log ((22 + 11 * C_f) * Real.log (3 * r)) ≤ Real.log A + Real.log r := by
          rw [← Real.log_mul hA_pos.ne' (by linarith)]
          exact Real.log_le_log (mul_pos (by positivity) (Real.log_pos (by linarith))) hM_le
        exact div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg (by linarith) σ)
    cases k' with
    | zero =>
      have hdiv_lim : Tendsto (fun r : ℝ ↦
          ((6 * r) ^ σ + Real.log ((22 + 11 * C_f) * Real.log (3 * r))) / r ^ (ρ + ε))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ 6 ^ σ * r ^ (-(ε / 2))) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop (half_pos hε)).const_mul (6 ^ σ)
        have h2 : Tendsto (fun r : ℝ ↦
            (Real.log ((22 + 11 * C_f) * Real.log (3 * r)) / r ^ σ) * r ^ (-(ε / 2)))
            atTop (𝓝 0) := by
          simpa using hlogM_div.mul (tendsto_rpow_neg_atTop (half_pos hε))
        have hsum := h1.add h2
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have hsum_exp : r ^ (ρ + ε) = r ^ σ * r ^ (ε / 2) := by
          rw [← Real.rpow_add hr]; congr 1; dsimp [σ]; ring
        rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_neg hr.le, hsum_exp]
        field_simp [(Real.rpow_pos_of_pos hr σ).ne', (Real.rpow_pos_of_pos hr (ε / 2)).ne',
          (Real.rpow_pos_of_pos hr (ρ + ε)).ne']
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hdiv_lim.eventually (Iic_mem_nhds zero_lt_one))
      refine ⟨max 4 M₁, le_max_left _ _, fun r hr ↦ ?_⟩
      have hr4 : 4 ≤ r := (le_max_left 4 M₁).trans hr
      have hr0 : 0 < r := by linarith
      have hlog3_pos : 0 < Real.log (3 * r) := Real.log_pos (by linarith)
      have hM_pos : 0 < (22 + 11 * C_f) * Real.log (3 * r) := by positivity
      have hexp_eq :
          (22 + 11 * C_f) * Real.log (3 * r) * Real.iteratedExp 1 ((6 * r) ^ σ) =
            Real.exp ((6 * r) ^ σ + Real.log ((22 + 11 * C_f) * Real.log (3 * r))) := by
        change (22 + 11 * C_f) * Real.log (3 * r) * Real.exp ((6 * r) ^ σ) = _
        rw [Real.exp_add, Real.exp_log hM_pos, mul_comm]
      have harg_le := (div_le_one (Real.rpow_pos_of_pos hr0 (ρ + ε))).mp
        (hM₁ r ((le_max_right 4 M₁).trans hr))
      exact (hM_bound hr4).trans (hexp_eq ▸ Real.exp_le_exp.mpr harg_le)
    | succ m' =>
      obtain ⟨K, hK_nn, hK⟩ := linear_mul_iteratedExp_add_le (k := m' + 1) (by omega)
        (by norm_num : (1 : ℝ) ≤ 2) le_rfl
      have hdiv_log : ∀ᶠ r in atTop,
          Real.log ((22 + 11 * C_f) * Real.log (3 * r)) ≤ (6 * r) ^ σ := by
        have hlim : Tendsto (fun r : ℝ ↦
            Real.log ((22 + 11 * C_f) * Real.log (3 * r)) / (6 * r) ^ σ) atTop (𝓝 0) := by
          have h := hlogM_div.div_const (6 ^ σ)
          rw [zero_div] at h
          refine h.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          rw [Real.mul_rpow (by norm_num) hr.le, div_div, mul_comm (r ^ σ) (6 ^ σ)]
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hlim.eventually (Iic_mem_nhds zero_lt_one)] with r hr hle
        exact (div_le_one (Real.rpow_pos_of_pos (by linarith) σ)).mp hle
      have hdiv_arg : ∀ᶠ r in atTop, (6 * r) ^ σ + K ≤ r ^ (ρ + ε) := by
        have hlim : Tendsto (fun r : ℝ ↦ (6 ^ σ * r ^ σ + K) / r ^ (ρ + ε)) atTop (𝓝 0) :=
          tendsto_rpow_add_const_div_rpow hε hρ
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hlim.eventually (Iic_mem_nhds zero_lt_one)] with r hr hle
        have hdiv := (div_le_one (Real.rpow_pos_of_pos hr (ρ + ε))).mp hle
        rwa [Real.mul_rpow (by norm_num) hr.le]
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hdiv_log.and hdiv_arg)
      refine ⟨max 4 M₁, le_max_left _ _, fun r hr ↦ ?_⟩
      have hr4 : 4 ≤ r := (le_max_left 4 M₁).trans hr
      obtain ⟨hlog_le_x, harg_le⟩ := hM₁ r ((le_max_right 4 M₁).trans hr)
      have hlog3_pos : 0 < Real.log (3 * r) := Real.log_pos (by linarith)
      have hM_pos : 0 < (22 + 11 * C_f) * Real.log (3 * r) := by positivity
      have hx_nn : 0 ≤ (6 * r) ^ σ := Real.rpow_nonneg (by linarith) σ
      have hx_le_exp : (6 * r) ^ σ ≤ Real.iteratedExp (m' + 1) ((6 * r) ^ σ) :=
        self_le_iteratedExp (m' + 1) _
      refine (hM_bound hr4).trans ?_
      change (22 + 11 * C_f) * Real.log (3 * r) *
          Real.exp (Real.iteratedExp (m' + 1) ((6 * r) ^ σ)) ≤
        Real.exp (Real.iteratedExp (m' + 1) (r ^ (ρ + ε)))
      rw [mul_comm, ← Real.exp_log hM_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      calc Real.iteratedExp (m' + 1) ((6 * r) ^ σ) + Real.log ((22 + 11 * C_f) * Real.log (3 * r))
          ≤ 2 * Real.iteratedExp (m' + 1) ((6 * r) ^ σ) + 0 := by
            linarith [hlog_le_x.trans hx_le_exp]
        _ ≤ Real.iteratedExp (m' + 1) ((6 * r) ^ σ + K) := hK ((6 * r) ^ σ) hx_nn
        _ ≤ Real.iteratedExp (m' + 1) (r ^ (ρ + ε)) :=
            (Real.strictMono_iteratedExp (m' + 1)).monotone harg_le

private lemma eventually_shell_to_pointwise_q_ge_two {p q : ℕ} (hq : 2 ≤ q)
    {ρ ε C_f : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hC_f : 0 ≤ C_f) :
    ∃ M₀ : ℝ, 4 ≤ M₀ ∧ ∀ r : ℝ, M₀ ≤ r →
      Real.iteratedExp (q - 1) 0 < r ∧ 1 ≤ Real.iteratedLog (q - 1) r ∧
      Real.iteratedLog (q - 1) (r ^ 4) ≤ 4 * Real.iteratedLog (q - 1) r ∧
      14 * Real.iteratedExp (p - 1)
          (4 ^ (ρ + ε / 2) * (Real.iteratedLog (q - 1) r) ^ (ρ + ε / 2)) + 7 * C_f ≤
        Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ (ρ + ε)) := by
  let σ : ℝ := ρ + ε / 2
  have hlog_div4 : ∀ᶠ r in atTop,
      Real.iteratedLog (q - 1) (r ^ 4) ≤ 4 * Real.iteratedLog (q - 1) r := by
    rcases eq_or_lt_of_le hq with rfl | hq3
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Nat.reduceSub, Real.iteratedLog_one, Real.log_pow, Nat.cast_ofNat, le_refl]
    · have hlim :=
        Real.tendsto_iteratedLog_rpow_div (q - 1) (by omega) (by norm_num : (0 : ℝ) < 4)
      filter_upwards [(Real.tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0,
        hlim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 4))] with r hqr hdiv
      have hdiv' : Real.iteratedLog (q - 1) (r ^ (4 : ℕ)) / Real.iteratedLog (q - 1) r ≤ 4 := by
        rwa [show r ^ (4 : ℕ) = r ^ (4 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
      exact (div_le_iff₀ hqr).mp hdiv'
  have hdom : ∀ᶠ r in atTop,
      Real.iteratedExp (q - 1) 0 < r ∧ 1 ≤ Real.iteratedLog (q - 1) r ∧
      14 * Real.iteratedExp (p - 1) (4 ^ σ * (Real.iteratedLog (q - 1) r) ^ σ) + 7 * C_f ≤
        Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ (ρ + ε)) := by
    have hlog_gt := (Real.tendsto_iteratedLog_atTop (q - 1)).eventually_ge_atTop 1
    have hexp_gt := eventually_gt_atTop (Real.iteratedExp (q - 1) 0)
    cases hp' : p - 1 with
    | zero =>
      have hlim_r := (tendsto_rpow_add_const_div_rpow (ρ := ρ) (ε := ε) (A := 14 * 4 ^ σ)
        (B := 7 * C_f) hε hρ).comp (Real.tendsto_iteratedLog_atTop (q - 1))
      filter_upwards [hexp_gt, hlog_gt,
        hlim_r.eventually (Iic_mem_nhds zero_lt_one)] with r hr_exp hr_log hdiv
      refine ⟨hr_exp, hr_log, ?_⟩
      have hx_pos : 0 < Real.iteratedLog (q - 1) r := zero_lt_one.trans_le hr_log
      have hle := (div_le_one (Real.rpow_pos_of_pos hx_pos (ρ + ε))).mp hdiv
      simpa [Real.iteratedExp_zero, mul_assoc] using hle
    | succ k' =>
      obtain ⟨K, hK_nn, hK⟩ := linear_mul_iteratedExp_add_le (k := k' + 1) (by omega)
        (by norm_num : (1 : ℝ) ≤ 14) (by positivity : 0 ≤ 7 * C_f)
      have hlim_r := (tendsto_rpow_add_const_div_rpow (ρ := ρ) (ε := ε) (A := 4 ^ σ)
        (B := K) hε hρ).comp (Real.tendsto_iteratedLog_atTop (q - 1))
      filter_upwards [hexp_gt, hlog_gt,
        hlim_r.eventually (Iic_mem_nhds zero_lt_one)] with r hr_exp hr_log hdiv
      refine ⟨hr_exp, hr_log, ?_⟩
      have hx_pos : 0 < Real.iteratedLog (q - 1) r := zero_lt_one.trans_le hr_log
      have harg_le := (div_le_one (Real.rpow_pos_of_pos hx_pos (ρ + ε))).mp hdiv
      have hx_nn : 0 ≤ 4 ^ σ * (Real.iteratedLog (q - 1) r) ^ σ :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hx_pos.le _)
      exact (hK _ hx_nn).trans ((Real.strictMono_iteratedExp (k' + 1)).monotone harg_le)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlog_div4.and hdom)
  refine ⟨max 4 M₁, le_max_left _ _, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hM₁ r ((le_max_right 4 M₁).trans hr)
  exact ⟨h2, h3, h1, h4⟩

private lemma pointwise_shell_q_one {p : ℕ} {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤) {ρ ε R₁ M_q R_m H_m : ℝ}
    (hR₁ : ∀ r : ℝ, R₁ ≤ r →
      characteristic f ⊤ r ≤ Real.iteratedExp (p - 1) (r ^ (ρ + ε / 2)))
    (hM_spec : ∀ r : ℝ, M_q ≤ r →
      22 * Real.log (3 * r) * Real.iteratedExp (p - 1) ((6 * r) ^ (ρ + ε / 2)) +
        11 * max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| * Real.log (3 * r) ≤
        Real.iteratedExp (p - 1) (r ^ (ρ + ε)))
    (hR_gt10 : 10 < R_m) (hH_pos : 0 < H_m)
    (hfac : 1 + max 0 (Real.log (2 * R_m / H_m)) ≤ 4 * Real.log R_m)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R_m, MeromorphicOn.divisor f Set.univ ζ = 0)
    {z : ℂ} (hz_ge4 : 4 ≤ ‖z‖) (hz_half : ‖z‖ ≤ R_m / 2) (hR_le_3z : R_m ≤ 3 * ‖z‖)
    (hz_ge_M : M_q ≤ ‖z‖) (hz_ge_R₁6 : R₁ / 6 ≤ ‖z‖)
    (hfz : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0)
    (hz_notMem_a : ∀ a ∈ (MeromorphicOn.divisor f (Metric.closedBall 0 R_m) |>.finiteSupport
      (isCompact_closedBall 0 R_m)).toFinset, ‖z‖ ≠ ‖a‖)
    (hz_notMem_E : ‖z‖ ∉ MeasureTheory.weightedCartanSet
      (MeromorphicOn.divisor f (Metric.closedBall 0 R_m) |>.finiteSupport
        (isCompact_closedBall 0 R_m)).toFinset
      (fun a ↦ ‖a‖) (fun a ↦ |(MeromorphicOn.divisor f (Metric.closedBall 0 R_m) a : ℝ)|) H_m) :
    Real.log ‖f z‖ ≤ Real.iteratedExp (p - 1) (‖z‖ ^ (ρ + ε)) := by
  let D_m := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R_m)
  have hD_fin : D_m.support.Finite := D_m.finiteSupport (isCompact_closedBall 0 R_m)
  let C_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hC_f_nn : 0 ≤ C_f := le_max_of_le_left (abs_nonneg _)
  have hR_pos : 0 < R_m := by linarith
  have hR1 : 1 ≤ R_m := by linarith
  have hRR' : R_m < 2 * R_m := by linarith
  have hW_bd := sum_abs_divisor_mul_log_le_characteristic hf hR1 hRR' hD_fin
  have hshell := log_norm_le_shell_bound hf hntop hR_gt10 hH_pos hsph
    (fun _ ↦ hD_fin.mem_toFinset) hz_half hfz hfz0 hz_notMem_a hz_notMem_E hRR' hW_bd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr
      (by nlinarith [Real.exp_pos (1 / 2 : ℝ)] : Real.exp (1 / 2 : ℝ) ≤ 2)
  have hdiv_le8 : (1 + max 0 (Real.log (2 * R_m / H_m))) / Real.log (2 * R_m / R_m) ≤
      8 * Real.log R_m := by
    have h1 : (1 + max 0 (Real.log (2 * R_m / H_m))) / Real.log (2 * R_m / R_m) ≤
        4 * Real.log R_m / Real.log 2 := by
      rw [show 2 * R_m / R_m = 2 by field_simp [hR_pos.ne']]
      exact div_le_div_of_nonneg_right hfac hlog2_pos.le
    refine h1.trans ((div_le_iff₀ hlog2_pos).mpr ?_)
    have hlogR_nn : 0 ≤ Real.log R_m := Real.log_nonneg hR1
    nlinarith
  have hT_mono : characteristic f ⊤ R_m ≤ characteristic f ⊤ (6 * ‖z‖) :=
    characteristic_monotoneOn hf hR_pos (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hT2_mono : characteristic f ⊤ (2 * R_m) ≤ characteristic f ⊤ (6 * ‖z‖) :=
    characteristic_monotoneOn hf (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hlogR_le : Real.log R_m ≤ Real.log (3 * ‖z‖) := Real.log_le_log hR_pos hR_le_3z
  have hlog3_ge1 : 1 ≤ Real.log (3 * ‖z‖) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith)).le
  have hT6_nn : 0 ≤ characteristic f ⊤ (6 * ‖z‖) := characteristic_nonneg (by linarith)
  have hT_est : characteristic f ⊤ (6 * ‖z‖) ≤
      Real.iteratedExp (p - 1) ((6 * ‖z‖) ^ (ρ + ε / 2)) := hR₁ (6 * ‖z‖) (by linarith)
  have hterm2_le :
      (1 + max 0 (Real.log (2 * R_m / H_m))) / Real.log (2 * R_m / R_m) *
          (2 * characteristic f ⊤ (2 * R_m) + C_f) ≤
        (8 * Real.log (3 * ‖z‖)) * (2 * characteristic f ⊤ (6 * ‖z‖) + C_f) := by
    have hT2_nn : 0 ≤ characteristic f ⊤ (2 * R_m) := characteristic_nonneg (by linarith)
    have h1 := mul_le_mul hdiv_le8 (by linarith : 2 * characteristic f ⊤ (2 * R_m) + C_f ≤
      2 * characteristic f ⊤ (6 * ‖z‖) + C_f) (by positivity)
      (mul_nonneg (by norm_num) (Real.log_nonneg hR1))
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h6T :
      6 * characteristic f ⊤ R_m ≤ 6 * Real.log (3 * ‖z‖) * characteristic f ⊤ (6 * ‖z‖) := by
    nlinarith
  have h3C : 3 * C_f ≤ 3 * C_f * Real.log (3 * ‖z‖) := by nlinarith
  have hcomb : Real.log ‖f z‖ ≤
      22 * Real.log (3 * ‖z‖) * Real.iteratedExp (p - 1) ((6 * ‖z‖) ^ (ρ + ε / 2)) +
        11 * C_f * Real.log (3 * ‖z‖) := by
    have hmult : 22 * Real.log (3 * ‖z‖) * characteristic f ⊤ (6 * ‖z‖) ≤
        22 * Real.log (3 * ‖z‖) * Real.iteratedExp (p - 1) ((6 * ‖z‖) ^ (ρ + ε / 2)) :=
      mul_le_mul_of_nonneg_left hT_est (by positivity)
    linarith [hshell, hterm2_le, h6T, h3C, hmult]
  exact hcomb.trans (hM_spec ‖z‖ hz_ge_M)

private lemma pointwise_shell_q_ge_two {p q : ℕ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤) {ρ ε R₁ M_q R_m H_m : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hR₁ : ∀ r : ℝ, R₁ ≤ r →
      characteristic f ⊤ r ≤
        Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ (ρ + ε / 2)))
    (hM_spec : ∀ r : ℝ, M_q ≤ r →
      Real.iteratedExp (q - 1) 0 < r ∧ 1 ≤ Real.iteratedLog (q - 1) r ∧
      Real.iteratedLog (q - 1) (r ^ 4) ≤ 4 * Real.iteratedLog (q - 1) r ∧
      14 * Real.iteratedExp (p - 1)
          (4 ^ (ρ + ε / 2) * (Real.iteratedLog (q - 1) r) ^ (ρ + ε / 2)) +
        7 * max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| ≤
        Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ (ρ + ε)))
    (hR_gt10 : 10 < R_m) (hH_pos : 0 < H_m)
    (hfac : 1 + max 0 (Real.log (2 * R_m / H_m)) ≤ 4 * Real.log R_m)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R_m, MeromorphicOn.divisor f Set.univ ζ = 0)
    {z : ℂ} (hz_ge4 : 4 ≤ ‖z‖) (hz_half : ‖z‖ ≤ R_m / 2) (hR_le_3z : R_m ≤ 3 * ‖z‖)
    (hz_ge_M : M_q ≤ ‖z‖) (hz_ge_R₁ : R₁ ≤ ‖z‖)
    (hfz : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0)
    (hz_notMem_a : ∀ a ∈ (MeromorphicOn.divisor f (Metric.closedBall 0 R_m) |>.finiteSupport
      (isCompact_closedBall 0 R_m)).toFinset, ‖z‖ ≠ ‖a‖)
    (hz_notMem_E : ‖z‖ ∉ MeasureTheory.weightedCartanSet
      (MeromorphicOn.divisor f (Metric.closedBall 0 R_m) |>.finiteSupport
        (isCompact_closedBall 0 R_m)).toFinset
      (fun a ↦ ‖a‖) (fun a ↦ |(MeromorphicOn.divisor f (Metric.closedBall 0 R_m) a : ℝ)|) H_m) :
    Real.log ‖f z‖ ≤ Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε)) := by
  let D_m := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R_m)
  have hD_fin : D_m.support.Finite := D_m.finiteSupport (isCompact_closedBall 0 R_m)
  let C_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hR_pos : 0 < R_m := by linarith
  have hR1 : 1 ≤ R_m := by linarith
  have hRR' : R_m < R_m ^ 2 := by nlinarith
  have hW_bd := sum_abs_divisor_mul_log_le_characteristic hf hR1 hRR' hD_fin
  have hshell := log_norm_le_shell_bound hf hntop hR_gt10 hH_pos hsph
    (fun _ ↦ hD_fin.mem_toFinset) hz_half hfz hfz0 hz_notMem_a hz_notMem_E hRR' hW_bd
  have hdiv_le4 : (1 + max 0 (Real.log (2 * R_m / H_m))) / Real.log (R_m ^ 2 / R_m) ≤ 4 := by
    rw [show R_m ^ 2 / R_m = R_m by field_simp [hR_pos.ne'],
      div_le_iff₀ (Real.log_pos (by linarith))]
    exact hfac
  have hT_mono : characteristic f ⊤ R_m ≤ characteristic f ⊤ (R_m ^ 2) :=
    characteristic_monotoneOn hf hR_pos (Set.mem_Ioi.mpr (by positivity)) hRR'.le
  have hcomb : Real.log ‖f z‖ ≤ 14 * characteristic f ⊤ (R_m ^ 2) + 7 * C_f := by
    have hT2_nn : 0 ≤ characteristic f ⊤ (R_m ^ 2) := characteristic_nonneg (by nlinarith)
    have hC_f_nn : 0 ≤ C_f := le_max_of_le_left (abs_nonneg _)
    have hterm2_le := mul_le_mul_of_nonneg_right hdiv_le4
      (by positivity : 0 ≤ 2 * characteristic f ⊤ (R_m ^ 2) + C_f)
    linarith [hshell, hT_mono, hterm2_le]
  obtain ⟨hz_exp_lt, hz_log_ge1, hlog_r4, hfinal⟩ := hM_spec ‖z‖ hz_ge_M
  have hR2_ge_z : ‖z‖ ≤ R_m ^ 2 := by nlinarith
  have hR2_le_z4 : R_m ^ 2 ≤ ‖z‖ ^ 4 := by
    have h3 : R_m ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg R_m]
  have hT_est := hR₁ (R_m ^ 2) (hz_ge_R₁.trans hR2_ge_z)
  have hlog_R2_le : Real.iteratedLog (q - 1) (R_m ^ 2) ≤ 4 * Real.iteratedLog (q - 1) ‖z‖ :=
    (Real.monotoneOn_iteratedLog (q - 1) (hz_exp_lt.trans_le hR2_ge_z)
      (hz_exp_lt.trans_le (hR2_ge_z.trans hR2_le_z4)) hR2_le_z4).trans hlog_r4
  have hlog_R2_nn : 0 ≤ Real.iteratedLog (q - 1) (R_m ^ 2) :=
    (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl (hz_exp_lt.trans_le hR2_ge_z)).le
  have hσ_nn : 0 ≤ ρ + ε / 2 := by positivity
  have hrpow_le : (Real.iteratedLog (q - 1) (R_m ^ 2)) ^ (ρ + ε / 2) ≤
      4 ^ (ρ + ε / 2) * (Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε / 2) := by
    calc (Real.iteratedLog (q - 1) (R_m ^ 2)) ^ (ρ + ε / 2)
        ≤ (4 * Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε / 2) :=
          Real.rpow_le_rpow hlog_R2_nn hlog_R2_le hσ_nn
      _ = 4 ^ (ρ + ε / 2) * (Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε / 2) :=
          Real.mul_rpow (by norm_num) (by linarith)
  have hT_le := hT_est.trans ((Real.strictMono_iteratedExp (p - 1)).monotone hrpow_le)
  exact hcomb.trans ((by linarith : 14 * characteristic f ⊤ (R_m ^ 2) + 7 * C_f ≤
    14 * Real.iteratedExp (p - 1)
        (4 ^ (ρ + ε / 2) * (Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε / 2)) +
      7 * C_f).trans hfinal)

/-! ### Pointwise Modulus Bounds for Finite $(p, q)$-Order Meromorphic Functions -/

/-- **One-sided pointwise modulus upper bound for finite $(p, q)$-order meromorphic functions**:
for $p, q \ge 1$, a meromorphic function $f : \mathbb{C} \to \mathbb{C}$ with `pqOrder p q f < ⊤`,
and any $\varepsilon > 0$, there exists an exceptional set $S \subseteq (1, \infty)$ of finite
`MeasureTheory.radialLinearMeasure` (and hence `MeasureTheory.HasFiniteRadialLogMeasure`) such
that for all $z \in \mathbb{C}$ with $1 < \|z\|$ and $\|z\| \notin S$,
$$\|f(z)\| \le \exp_p\bigl((\log_{q-1} \|z\|)^{\rho_f(p, q) + \varepsilon}\bigr).$$ -/
theorem exists_finiteMeasure_pointwise_norm_le_iteratedExp_rpow {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : pqOrder p q f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.radialLinearMeasure S < ⊤ ∧
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        ‖f z‖ ≤ Real.iteratedExp p
          ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)) := by
  classical
  by_cases hf0 : f =ᶠ[codiscrete ℂ] 0
  · let S : Set ℝ := ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | f z ≠ 0}) ∩ Set.Ioi (1 : ℝ)
    have hS_cnt : S.Countable :=
      ((countable_of_eventually_codiscrete hf0).image _).mono Set.inter_subset_left
    have hS_vol : volume S < ⊤ := by
      rw [hS_cnt.measure_zero volume]
      exact ENNReal.zero_lt_top
    have hS_lin : MeasureTheory.radialLinearMeasure S < ⊤ :=
      MeasureTheory.radialLinearMeasure_lt_top_of_volume_lt_top hS_vol
    refine ⟨S, Set.inter_subset_right, hS_lin,
      MeasureTheory.hasFiniteRadialLogMeasure_of_radialLinearMeasure_lt_top hS_lin,
      fun z hz1 hzS ↦ ?_⟩
    have hfz0 : f z = 0 := by
      by_contra hne
      exact hzS ⟨⟨z, hne, rfl⟩, hz1⟩
    rw [hfz0, norm_zero]
    exact (Real.iteratedExp_pos hp _).le
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
    hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, hu⟩)
  let ρ : ℝ := (pqOrder p q f).toReal
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  let σ : ℝ := ρ + ε / 2
  have hσ_pos : 0 < σ := by positivity
  have hpq_lt : pqOrder p q f < ENNReal.ofReal σ := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hσ_pos).mpr (by dsimp [σ, ρ]; linarith)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (eventually_characteristic_le_iteratedExp_rpow_of_pqOrder_lt hp hq hpq_lt)
  let C_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hC_f_nn : 0 ≤ C_f := le_max_of_le_left (abs_nonneg _)
  let M_q : ℝ := if hq1 : q = 1 then
      (eventually_shell_to_pointwise_q_one (p := p) hρ_nn hε hC_f_nn).choose
    else
      (eventually_shell_to_pointwise_q_ge_two (p := p) (q := q) (by omega)
        hρ_nn hε hC_f_nn).choose
  let m₀ : ℕ := max 4 (max (Nat.ceil (max M_q R₁)) (Nat.ceil (R₁ / 6)))
  have hm₀_ge4 : 4 ≤ m₀ := le_max_left _ _
  have hm₀_M : M_q ≤ (m₀ : ℝ) := by
    have h1 : Nat.ceil (max M_q R₁) ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact (le_max_left M_q R₁).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
  have hm₀_R₁ : R₁ ≤ (m₀ : ℝ) := by
    have h1 : Nat.ceil (max M_q R₁) ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact (le_max_right M_q R₁).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
  have hm₀_R₁6 : R₁ / 6 ≤ (m₀ : ℝ) := by
    have h1 : Nat.ceil (R₁ / 6) ≤ m₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let pickR : ℕ → ℝ := fun m ↦
    (exists_radius_no_divisor_on_sphere hf
      (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))
      (by linarith : 2 * ((m : ℝ) + 1) < 2 * ((m : ℝ) + 1) + 1)).choose
  have hpickR_spec : ∀ m : ℕ,
      pickR m ∈ Set.Ioo (2 * ((m : ℝ) + 1)) (2 * ((m : ℝ) + 1) + 1) ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) (pickR m), MeromorphicOn.divisor f Set.univ ζ = 0 :=
    fun m ↦ (exists_radius_no_divisor_on_sphere hf
      (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))
      (by linarith : 2 * ((m : ℝ) + 1) < 2 * ((m : ℝ) + 1) + 1)).choose_spec
  let H : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) ^ 2
  let E_shell : ℕ → Set ℝ := fun m ↦
    if m₀ ≤ m then
      let R_m := pickR m
      let D_m := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R_m)
      let S_m := (D_m.finiteSupport (isCompact_closedBall (0 : ℂ) R_m)).toFinset
      MeasureTheory.weightedCartanSet S_m (fun a ↦ ‖a‖) (fun a ↦ |(D_m a : ℝ)|) (H m)
    else ∅
  let S_bad : Set ℝ := (fun u : ℂ ↦ ‖u‖) '' {u : ℂ | ¬ (AnalyticAt ℂ f u ∧ f u ≠ 0)}
  let S : Set ℝ := (Set.Ioc (1 : ℝ) (m₀ : ℝ) ∪ S_bad ∪ ⋃ m : ℕ, E_shell m) ∩ Set.Ioi (1 : ℝ)
  have hE_vol : ∀ m : ℕ,
      volume (E_shell m) ≤ ENNReal.ofReal (8 / ((m : ℝ) + 1) ^ 2) := fun m ↦ by
    dsimp [E_shell]
    split_ifs with hm
    · refine (MeasureTheory.volume_weightedCartanSet_le (fun _ _ ↦ abs_nonneg _)
        (by positivity : 0 < H m)).trans_eq ?_
      congr 1
      dsimp [H]
      ring
    · simp
  have hsummable : Summable (fun m : ℕ ↦ 8 / ((m : ℝ) + 1) ^ 2) := by
    have hsum1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hsum2 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
      have hs := (summable_nat_add_iff 1).mpr hsum1
      simpa [one_div] using hs
    simpa [div_eq_mul_inv] using hsum2.mul_left 8
  have hE_union_vol : volume (⋃ m : ℕ, E_shell m) < ⊤ := by
    have hle : volume (⋃ m : ℕ, E_shell m) ≤ ∑' m : ℕ, ENNReal.ofReal (8 / ((m : ℝ) + 1) ^ 2) :=
      (measure_iUnion_le E_shell).trans (tsum_le_tsum hE_vol)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsummable] at hle
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hS_bad_vol : volume S_bad = 0 :=
    ((countable_not_analytic_or_zero hf hf0).image _).measure_zero volume
  have hS_vol : volume S < ⊤ := by
    refine (measure_mono Set.inter_subset_left).trans_lt ?_
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, hE_union_vol⟩)
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, by simp [hS_bad_vol]⟩)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hS_lin : MeasureTheory.radialLinearMeasure S < ⊤ :=
    MeasureTheory.radialLinearMeasure_lt_top_of_volume_lt_top hS_vol
  refine ⟨S, Set.inter_subset_right, hS_lin,
    MeasureTheory.hasFiniteRadialLogMeasure_of_radialLinearMeasure_lt_top hS_lin,
    fun z hz1 hzS ↦ ?_⟩
  have hz_not_union : ‖z‖ ∉ Set.Ioc (1 : ℝ) (m₀ : ℝ) ∪ S_bad ∪ ⋃ m : ℕ, E_shell m :=
    fun h ↦ hzS ⟨h, hz1⟩
  have hm₀_lt_z : (m₀ : ℝ) < ‖z‖ := by
    by_contra! hle
    exact hz_not_union (Or.inl (Or.inl ⟨hz1, hle⟩))
  have hz_not_bad : ‖z‖ ∉ S_bad := fun h ↦ hz_not_union (Or.inl (Or.inr h))
  have hz_an_ne : AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    by_contra hbad
    exact hz_not_bad ⟨z, hbad, rfl⟩
  let m : ℕ := Nat.floor ‖z‖
  have hm_ge_m₀ : m₀ ≤ m := Nat.le_floor hm₀_lt_z.le
  have hm_ge4 : 4 ≤ m := hm₀_ge4.trans hm_ge_m₀
  have hm_le_z : (m : ℝ) ≤ ‖z‖ := Nat.floor_le (norm_nonneg z)
  have hm_ge4_r : (4 : ℝ) ≤ m := by exact_mod_cast hm_ge4
  have hz_ge4 : (4 : ℝ) ≤ ‖z‖ := hm_ge4_r.trans hm_le_z
  let R_m := pickR m
  have hR_Ioo := (hpickR_spec m).1
  have hsph := (hpickR_spec m).2
  have hR_gt10 : 10 < R_m := by linarith [hR_Ioo.1]
  have hR_pos : 0 < R_m := by linarith
  have hz_half : ‖z‖ ≤ R_m / 2 := by linarith [hR_Ioo.1, Nat.lt_floor_add_one ‖z‖]
  have hR_le_3z : R_m ≤ 3 * ‖z‖ := by linarith [hR_Ioo.2, hm_le_z, hz_ge4]
  have hH_pos : 0 < H m := by positivity
  have hH_lt1 : H m < 1 := by
    dsimp [H]
    rw [div_lt_one (by positivity)]
    nlinarith [hm_ge4_r]
  have h2R_lt_cube : 2 * R_m / H m < R_m ^ 3 := by
    have hmul : 2 * R_m / H m = 2 * ((m : ℝ) + 1) ^ 2 * R_m := by
      dsimp [H]
      field_simp
    have hm1_lt : 2 * ((m : ℝ) + 1) < R_m := hR_Ioo.1
    have hsq : 4 * ((m : ℝ) + 1) ^ 2 < R_m ^ 2 := by nlinarith
    rw [hmul]
    nlinarith
  have hfac_le_logR : 1 + max 0 (Real.log (2 * R_m / H m)) ≤ 4 * Real.log R_m := by
    have h1_lt_log : 1 < Real.log R_m :=
      (Real.lt_log_iff_exp_lt hR_pos).mpr (Real.exp_one_lt_d9.trans (by linarith))
    have h2RH_gt1 : 1 < 2 * R_m / H m := (one_lt_div hH_pos).mpr (by linarith)
    have hlog_pos : 0 < Real.log (2 * R_m / H m) := Real.log_pos h2RH_gt1
    have hlog_lt : Real.log (2 * R_m / H m) ≤ 3 * Real.log R_m := by
      have hpow : Real.log (R_m ^ 3) = 3 * Real.log R_m := by simp [Real.log_pow]
      exact (Real.log_le_log (by positivity) h2R_lt_cube.le).trans_eq hpow
    rw [max_eq_right hlog_pos.le]
    linarith
  let D_m := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R_m)
  have hD_fin : D_m.support.Finite := D_m.finiteSupport (isCompact_closedBall 0 R_m)
  have hz_not_Em : ‖z‖ ∉ E_shell m := fun h ↦ hz_not_union (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩))
  have hz_notMem_E : ‖z‖ ∉ MeasureTheory.weightedCartanSet hD_fin.toFinset (fun a ↦ ‖a‖)
      (fun a ↦ |(D_m a : ℝ)|) (H m) := by
    dsimp [E_shell] at hz_not_Em
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hm_ge_m₀ h] at hz_not_Em
  have hz_notMem_a : ∀ a ∈ hD_fin.toFinset, ‖z‖ ≠ ‖a‖ := fun a ha heq ↦ by
    have ha_supp : a ∈ D_m.support := hD_fin.mem_toFinset.mp ha
    have ha_cb : a ∈ Metric.closedBall (0 : ℂ) R_m := D_m.supportWithinDomain ha_supp
    have ha_univ : MeromorphicOn.divisor f Set.univ a ≠ 0 := by
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ a)]
      rw [Function.mem_support, MeromorphicOn.divisor_apply (fun x _ ↦ hf x) ha_cb] at ha_supp
      exact ha_supp
    have ha_bad : ¬ (AnalyticAt ℂ f a ∧ f a ≠ 0) := fun ⟨ha_an, ha_ne⟩ ↦ by
      apply ha_univ
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ a),
        ha_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr ha_ne, WithTop.untop₀_zero]
    exact hz_not_bad ⟨a, ha_bad, heq.symm⟩
  have hlog_bound : Real.log ‖f z‖ ≤
      Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε)) := by
    by_cases hq1 : q = 1
    · have hMq : M_q =
          (eventually_shell_to_pointwise_q_one (p := p) hρ_nn hε hC_f_nn).choose :=
        dite_eq_left hq1
      subst hq1
      have hM_spec :=
        (eventually_shell_to_pointwise_q_one (p := p) hρ_nn hε hC_f_nn).choose_spec
      have hz_ge_M :
          (eventually_shell_to_pointwise_q_one (p := p) hρ_nn hε hC_f_nn).choose ≤ ‖z‖ :=
        hMq ▸ hm₀_M.trans hm₀_lt_z.le
      have hR₁' : ∀ r : ℝ, R₁ ≤ r →
          characteristic f ⊤ r ≤ Real.iteratedExp (p - 1) (r ^ (ρ + ε / 2)) := by
        simpa [Real.iteratedLog_zero] using hR₁
      simpa only [Nat.sub_self, Real.iteratedLog_zero] using
        pointwise_shell_q_one hf hntop hR₁' hM_spec.2 hR_gt10 hH_pos hfac_le_logR
          hsph hz_ge4 hz_half hR_le_3z hz_ge_M (hm₀_R₁6.trans hm₀_lt_z.le)
          hz_an_ne.1 hz_an_ne.2 hz_notMem_a hz_notMem_E
    · have hq2 : 2 ≤ q := by omega
      have hM_spec :=
        (eventually_shell_to_pointwise_q_ge_two (p := p) (q := q) hq2 hρ_nn hε
          hC_f_nn).choose_spec
      have hMq : M_q =
          (eventually_shell_to_pointwise_q_ge_two (p := p) (q := q) hq2 hρ_nn hε
            hC_f_nn).choose :=
        dite_eq_right hq1
      have hz_ge_M :
          (eventually_shell_to_pointwise_q_ge_two (p := p) (q := q) hq2 hρ_nn hε
            hC_f_nn).choose ≤ ‖z‖ :=
        hMq ▸ hm₀_M.trans hm₀_lt_z.le
      exact pointwise_shell_q_ge_two hf hntop hρ_nn hε hR₁ hM_spec.2 hR_gt10 hH_pos
        hfac_le_logR hsph hz_ge4 hz_half hR_le_3z hz_ge_M (hm₀_R₁.trans hm₀_lt_z.le)
        hz_an_ne.1 hz_an_ne.2 hz_notMem_a hz_notMem_E
  have hpeq : (p - 1) + 1 = p := by omega
  have hbound :
      ‖f z‖ ≤ Real.iteratedExp ((p - 1) + 1) ((Real.iteratedLog (q - 1) ‖z‖) ^ (ρ + ε)) := by
    rw [← Real.exp_log (norm_pos_iff.mpr hz_an_ne.2), Real.iteratedExp_succ]
    exact Real.exp_le_exp.mpr hlog_bound
  rwa [hpeq] at hbound

/-- **Two-sided pointwise modulus bounds for non-identically-zero meromorphic functions of finite
$(p, q)$-order**: for $p, q \ge 1$, a meromorphic function $f : \mathbb{C} \to \mathbb{C}$ with
`¬ f =ᶠ[codiscrete ℂ] 0` and `pqOrder p q f < ⊤`, and any $\varepsilon > 0$, there exists an
exceptional set $S \subseteq (1, \infty)$ of finite `MeasureTheory.radialLinearMeasure` (and hence
`MeasureTheory.HasFiniteRadialLogMeasure`) such that for all $z \in \mathbb{C}$ with $1 < \|z\|$
and $\|z\| \notin S$,
$$\bigl(\exp_p\bigl((\log_{q-1} \|z\|)^{\rho_f(p, q) + \varepsilon}\bigr)\bigr)^{-1} \le \|f(z)\|
\le \exp_p\bigl((\log_{q-1} \|z\|)^{\rho_f(p, q) + \varepsilon}\bigr).$$ -/
theorem exists_finiteMeasure_pointwise_norm_bounds_of_pqOrder {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : ℂ → ℂ} (hf : Meromorphic f) (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0)
    (hfin : pqOrder p q f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.radialLinearMeasure S < ⊤ ∧
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        (Real.iteratedExp p
          ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)))⁻¹ ≤ ‖f z‖ ∧
        ‖f z‖ ≤ Real.iteratedExp p
          ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)) := by
  obtain ⟨S₁, hS₁_sub, hS₁_lin, hS₁_log, hS₁_bd⟩ :=
    exists_finiteMeasure_pointwise_norm_le_iteratedExp_rpow hp hq hf hfin hε
  have hfin_inv : pqOrder p q f⁻¹ < ⊤ := by rwa [pqOrder_inv p q hf hp]
  obtain ⟨S₂, hS₂_sub, hS₂_lin, hS₂_log, hS₂_bd⟩ :=
    exists_finiteMeasure_pointwise_norm_le_iteratedExp_rpow hp hq hf.inv hfin_inv hε
  let S₀ : Set ℝ := ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | f z = 0}) ∩ Set.Ioi (1 : ℝ)
  have hZ_cnt : {z : ℂ | f z = 0}.Countable := by
    refine (countable_not_analytic_or_zero hf hf0).mono fun z hz ↦ ?_
    exact fun h ↦ h.2 hz
  have hS₀_cnt : S₀.Countable := (hZ_cnt.image _).mono Set.inter_subset_left
  have hS₀_lin : MeasureTheory.radialLinearMeasure S₀ < ⊤ :=
    MeasureTheory.radialLinearMeasure_lt_top_of_volume_lt_top
      (by rw [hS₀_cnt.measure_zero volume]; exact ENNReal.zero_lt_top)
  have hS₀_log : MeasureTheory.HasFiniteRadialLogMeasure S₀ :=
    MeasureTheory.hasFiniteRadialLogMeasure_of_radialLinearMeasure_lt_top hS₀_lin
  let S : Set ℝ := S₁ ∪ S₂ ∪ S₀
  have hS_sub : S ⊆ Set.Ioi (1 : ℝ) :=
    Set.union_subset (Set.union_subset hS₁_sub hS₂_sub) Set.inter_subset_right
  have hS_lin : MeasureTheory.radialLinearMeasure S < ⊤ := by
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, hS₀_lin⟩)
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hS₁_lin, hS₂_lin⟩)
  have hS_log : MeasureTheory.HasFiniteRadialLogMeasure S := (hS₁_log.union hS₂_log).union hS₀_log
  refine ⟨S, hS_sub, hS_lin, hS_log, fun z hz1 hzS ↦ ?_⟩
  have hzS₁ : ‖z‖ ∉ S₁ := fun h ↦ hzS (Or.inl (Or.inl h))
  have hzS₂ : ‖z‖ ∉ S₂ := fun h ↦ hzS (Or.inl (Or.inr h))
  have hzS₀ : ‖z‖ ∉ S₀ := fun h ↦ hzS (Or.inr h)
  have hfz_ne : f z ≠ 0 := fun h0 ↦ hzS₀ ⟨⟨z, h0, rfl⟩, hz1⟩
  have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz_ne
  have hup := hS₁_bd z hz1 hzS₁
  have hinv_up := hS₂_bd z hz1 hzS₂
  rw [pqOrder_inv p q hf hp] at hinv_up
  simp only [Pi.inv_apply, norm_inv] at hinv_up
  exact ⟨inv_le_of_inv_le₀ hfz_pos hinv_up, hup⟩

/-- Non-vacuity witness: `Complex.exp` satisfies the hypotheses and conclusion of
`ValueDistribution.exists_finiteMeasure_pointwise_norm_bounds_of_pqOrder`. -/
theorem exists_finiteMeasure_pointwise_norm_bounds_cexp {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.radialLinearMeasure S < ⊤ ∧
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        (Real.exp (‖z‖ ^ ((1 : ℝ) + ε)))⁻¹ ≤ ‖Complex.exp z‖ ∧
        ‖Complex.exp z‖ ≤ Real.exp (‖z‖ ^ ((1 : ℝ) + ε)) := by
  have hf : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hf0 : ¬ Complex.exp =ᶠ[codiscrete ℂ] 0 := fun h ↦
    isTranscendental_exp.not_eventuallyEq_codiscrete_const ⟨0, h⟩
  have hord : pqOrder 1 1 Complex.exp = 1 := by
    rw [pqOrder_one_one_eq_nevanlinnaOrder, nevanlinnaOrder_cexp]
  have hfin : pqOrder 1 1 Complex.exp < ⊤ := by
    rw [hord]
    exact ENNReal.one_lt_top
  simpa [hord] using
    exists_finiteMeasure_pointwise_norm_bounds_of_pqOrder le_rfl le_rfl hf hf0 hfin hε

end ValueDistribution
