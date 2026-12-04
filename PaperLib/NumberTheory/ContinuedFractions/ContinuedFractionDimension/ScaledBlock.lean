module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.NumberTheory.ContinuedFractions.ContinuedFractionDimension.PrescribedInterval

/-!
# Fang--Ma--Song--Wu Scaled-Block and Multiplicative-Block Continued-Fraction Dimensions

Hausdorff dimension formulas for the Fang--Ma--Song--Wu scaled-block set
`scaledBlockSet t = {x ∈ (0, 1) | ∀ n ≥ 1, n * t n ≤ cfDigit x n < (n + 1) * t n}` and the
multiplicative-block companion
`multBlockSet m = {x ∈ (0, 1) | ∀ n ≥ 1, m n ≤ cfDigit x n < 3 * m n}`.

## Main declarations

- **Fang--Ma--Song--Wu scaled-block theorem**: `PaperLib.GenContFract.scaledBlockSet`,
  `PaperLib.GenContFract.scaledBlockSet_def`, `PaperLib.GenContFract.mem_scaledBlockSet_iff`,
  `PaperLib.GenContFract.scaledBlockExp`, `PaperLib.GenContFract.scaledBlockExp_def`,
  `PaperLib.GenContFract.dimH_scaledBlockSet`,
  `PaperLib.GenContFract.scaledBlockSet_subset_of_monotone`,
  `PaperLib.GenContFract.scaledBlockExp_two_pow`,
  `PaperLib.GenContFract.dimH_scaledBlockSet_two_pow`.
- **Multiplicative-block `[m n, 3 * m n)` theorem**: `PaperLib.GenContFract.multBlockSet`,
  `PaperLib.GenContFract.multBlockSet_def`, `PaperLib.GenContFract.mem_multBlockSet_iff`,
  `PaperLib.GenContFract.multBlockExp`, `PaperLib.GenContFract.multBlockExp_def`,
  `PaperLib.GenContFract.dimH_multBlockSet`, `PaperLib.GenContFract.multBlockExp_two_pow`,
  `PaperLib.GenContFract.dimH_multBlockSet_two_pow`.
-/

public section

namespace PaperLib.GenContFract

open _root_.GenContFract
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private Asymptotic Helpers -/

section BlockAsymptotics

private lemma prod_Icc_one_eq_prod_range_nat' (f : ℕ → ℕ) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, f k) = ∏ j ∈ Finset.range n, f (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm]

private lemma prod_Icc_one_id_eq_factorial' (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, k) = n.factorial := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

private lemma prod_Icc_one_add_one_eq_factorial' (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (k + 1)) = (n + 1).factorial := by
  rw [prod_Icc_one_eq_prod_range_nat' (fun k ↦ k + 1) n]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    rfl

private lemma prod_ge_two_real {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ n → 2 ≤ t n)
    {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (t k : ℝ) := by
  have h2_nat : (2 : ℕ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, t k := by
    have h := Finset.prod_le_prod (s := Finset.Icc 1 n) fun k hk ↦
      ht k (Finset.mem_Icc.mp hk).1
    simpa only [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] using h
  have h2 : (2 : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (t k : ℝ) := by exact_mod_cast h2_nat
  exact (le_self_pow₀ (by norm_num) (by omega)).trans h2

private lemma log_prod_ge_mul_log_two {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ n → 2 ≤ t n)
    {n : ℕ} :
    (n : ℝ) * Real.log 2 ≤ Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) := by
  have h2_nat : (2 : ℕ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, t k := by
    have h := Finset.prod_le_prod (s := Finset.Icc 1 n) fun k hk ↦
      ht k (Finset.mem_Icc.mp hk).1
    simpa only [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] using h
  have h2 : (2 : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (t k : ℝ) := by exact_mod_cast h2_nat
  have hlog := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at hlog

private lemma log_prod_two_pow_eq (n : ℕ) :
    Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)) =
      ((n * (n + 1) : ℕ) : ℝ) / 2 * Real.log 2 := by
  have hprod : ∏ k ∈ Finset.Icc 1 n, 2 ^ k = 2 ^ (∑ k ∈ Finset.Icc 1 n, k) := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hsum : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    clear hprod
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
      ring
  have hcast : ∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ) =
      (2 : ℝ) ^ (∑ k ∈ Finset.Icc 1 n, k) := by
    calc ∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)
        = ((∏ k ∈ Finset.Icc 1 n, 2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      _ = ((2 ^ (∑ k ∈ Finset.Icc 1 n, k) : ℕ) : ℝ) := by rw [hprod]
      _ = (2 : ℝ) ^ (∑ k ∈ Finset.Icc 1 n, k) := by push_cast; rfl
  rw [hcast, Real.log_pow, ← hsum]
  push_cast; ring

private lemma tendsto_const_div_log_prod_zero {t : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ n → 2 ≤ t n) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ |c| / ((n : ℝ) * Real.log 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn_log2_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hn) hlog2
    have hlogp : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) :=
      lt_of_lt_of_le hn_log2_pos (log_prod_ge_mul_log_two ht)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlogp]
    exact div_le_div_of_nonneg_left (abs_nonneg c) hn_log2_pos (log_prod_ge_mul_log_two ht)
  · have hdiv : Tendsto (fun n : ℕ ↦ (|c| / Real.log 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (|c| / Real.log 2)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with _ _
    ring

private lemma tendsto_log_nat_div_log_prod_zero {t : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ n → 2 ≤ t n) (a : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.log ((n + a : ℕ) : ℝ) /
      Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n + a : ℕ) : ℝ) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n + a : ℕ) : ℝ) / ((n + a : ℕ) : ℝ))
        atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat a))
    have h2 : Tendsto (fun n : ℕ ↦ ((n + a : ℕ) : ℝ) / ((n : ℝ) * Real.log 2))
        atTop (𝓝 (1 / Real.log 2)) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((n + a : ℕ) : ℝ) / ((n : ℝ) * Real.log 2) =
            (1 + (a : ℝ) / (n : ℝ)) / Real.log 2 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hn0]
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      have hadd : Tendsto (fun n : ℕ ↦ 1 + (a : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).const_add 1
      exact hadd.div_const (Real.log 2)
    have hmul := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hna : ((n + a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hna]
  refine squeeze_zero' ?_ ?_ hlog_div
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hlog2) (log_prod_ge_mul_log_two ht)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + a))) hlogp.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_left
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + a)))
      (mul_pos (Nat.cast_pos.mpr hn) hlog2) (log_prod_ge_mul_log_two ht)

private lemma ennreal_liminf_le_ofReal_liminf {u : ℕ → ℝ}
    (hu_le : ∀ᶠ n in atTop, u n ≤ 1) :
    Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) atTop ≤
      ENNReal.ofReal (Filter.liminf u atTop) := by
  have hb_le : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of_eventually_le hu_le
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · exact (ha.not_ge le_top).elim
  have ha_real : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha_top
  have hlt : ENNReal.ofReal a.toReal < Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) atTop := by
    rwa [ha_real]
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal a.toReal < ENNReal.ofReal (u n) :=
    eventually_lt_of_lt_liminf hlt
  have hev_real : ∀ᶠ n in atTop, a.toReal ≤ u n :=
    hev.mono fun n hn ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hn |>.le
  have hle_lim : a.toReal ≤ Filter.liminf u atTop :=
    le_liminf_of_le (hb_le.isCoboundedUnder_ge) hev_real
  rw [← ha_real]
  exact ENNReal.ofReal_le_ofReal hle_lim

private lemma ennreal_one_div_two_add_limsup_mul_le_liminf {q r₁ r₂ : ℕ → ℝ}
    (hq_nn : ∀ᶠ n in atTop, 0 ≤ q n) (hr₁_tend : Tendsto r₁ atTop (𝓝 0))
    (hr₂_tend : Tendsto r₂ atTop (𝓝 0)) :
    1 / (2 + Filter.limsup (fun n ↦ ENNReal.ofReal (q n)) atTop) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal ((1 + r₁ n) / (2 + q n + r₂ n))) atTop := by
  let L : ℝ≥0∞ := Filter.limsup (fun n ↦ ENNReal.ofReal (q n)) atTop
  change 1 / (2 + L) ≤ _
  rcases eq_or_ne L ⊤ with hL | _hL
  · rw [hL, add_top, one_div, ENNReal.inv_top]
    exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    have ha_ne_top : a ≠ ⊤ := (ha.trans_le le_top).ne
    rcases eq_or_ne a 0 with rfl | ha0
    · exact zero_le
    have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha0
    rw [one_div] at ha
    have hlt_add : 2 + L < a⁻¹ := by
      rw [← ENNReal.inv_lt_inv, inv_inv]
      exact ha
    obtain ⟨b, hb_gt, hb_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt_add
    have hb_gt2 : (2 : ℝ≥0∞) < (b : ℝ≥0∞) := lt_of_le_of_lt (by simp) hb_gt
    have hb_real_gt2 : (2 : ℝ) < (b : ℝ) := by exact_mod_cast hb_gt2
    have hL_lt_b : L < ENNReal.ofReal ((b : ℝ) - 2) := by
      have hb_eq : (b : ℝ≥0∞) = (2 : ℝ≥0∞) + ENNReal.ofReal ((b : ℝ) - 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by norm_num) (by linarith),
          add_sub_cancel, ENNReal.ofReal_coe_nnreal]
      rw [hb_eq] at hb_gt
      exact (WithTop.add_lt_add_iff_left (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mp hb_gt
    have hev_q : ∀ᶠ n in atTop, ENNReal.ofReal (q n) < ENNReal.ofReal ((b : ℝ) - 2) :=
      eventually_lt_of_limsup_lt hL_lt_b
    have ha_inv_ne_top : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
    have ha_inv_pos : 0 < a⁻¹.toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ha_ne_top) ha_inv_ne_top
    have hlt_real : (b : ℝ) < a⁻¹.toReal := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal ha_inv_ne_top] at hb_lt
      exact (ENNReal.ofReal_lt_ofReal_iff ha_inv_pos).mp hb_lt
    let c₂ : ℝ := min 1 ((a⁻¹.toReal - (b : ℝ)) / 2)
    have hc₂_pos : 0 < c₂ := lt_min zero_lt_one (by linarith)
    let c₁ : ℝ := min (1 / 2) ((a⁻¹.toReal - (b : ℝ)) / (2 * a⁻¹.toReal))
    have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hev_r₁ : ∀ᶠ n in atTop, |r₁ n| < c₁ := by
      simpa only [Real.norm_eq_abs] using
        hr₁_tend.abs.eventually (gt_mem_nhds (by simpa using hc₁_pos))
    have hev_r₂ : ∀ᶠ n in atTop, |r₂ n| < c₂ := by
      simpa only [Real.norm_eq_abs] using
        hr₂_tend.abs.eventually (gt_mem_nhds (by simpa using hc₂_pos))
    have hev_le : ∀ᶠ n in atTop, a ≤ ENNReal.ofReal ((1 + r₁ n) / (2 + q n + r₂ n)) := by
      filter_upwards [hq_nn, hev_q, hev_r₁, hev_r₂] with n hqn hq_lt hr₁_lt hr₂_lt
      have hq_real : q n < (b : ℝ) - 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hq_lt
      have hr₁_abs := abs_lt.mp hr₁_lt
      have hr₂_abs := abs_lt.mp hr₂_lt
      have hc₁_le : c₁ ≤ (a⁻¹.toReal - (b : ℝ)) / (2 * a⁻¹.toReal) := min_le_right _ _
      have hc₂_le1 : c₂ ≤ 1 := min_le_left _ _
      have hc₂_le2 : c₂ ≤ (a⁻¹.toReal - (b : ℝ)) / 2 := min_le_right _ _
      have hden_pos : 0 < 2 + q n + r₂ n := by linarith
      have hden_upper : 2 + q n + r₂ n ≤ (a⁻¹.toReal + (b : ℝ)) / 2 := by linarith
      have hr₁_ge : 1 - (a⁻¹.toReal - (b : ℝ)) / (2 * a⁻¹.toReal) ≤ 1 + r₁ n := by linarith
      have hnum_eq : 1 - (a⁻¹.toReal - (b : ℝ)) / (2 * a⁻¹.toReal) =
          ((a⁻¹.toReal + (b : ℝ)) / 2) / a⁻¹.toReal := by
        field_simp [ha_inv_pos.ne']; ring
      have hdiv_ge : 1 / a⁻¹.toReal ≤ (1 + r₁ n) / (2 + q n + r₂ n) := by
        rw [div_le_div_iff₀ ha_inv_pos hden_pos]
        calc 1 * (2 + q n + r₂ n) ≤ (a⁻¹.toReal + (b : ℝ)) / 2 := by linarith [hden_upper]
          _ = (((a⁻¹.toReal + (b : ℝ)) / 2) / a⁻¹.toReal) * a⁻¹.toReal := by
              field_simp [ha_inv_pos.ne']
          _ ≤ (1 + r₁ n) * a⁻¹.toReal :=
              mul_le_mul_of_nonneg_right (by linarith [hnum_eq, hr₁_ge]) ha_inv_pos.le
      have ha_eq : a = ENNReal.ofReal (1 / a⁻¹.toReal) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos ha_inv_pos, ENNReal.ofReal_toReal ha_inv_ne_top,
          inv_inv]
      rw [ha_eq]
      exact ENNReal.ofReal_le_ofReal hdiv_ge
    exact le_liminf_of_le (by isBoundedDefault) hev_le

private lemma ennreal_liminf_one_div_mul_le_one_div_two_add_limsup {q r₁ r₂ : ℕ → ℝ}
    (hq_nn : ∀ᶠ n in atTop, 0 ≤ q n) (hr₁_tend : Tendsto r₁ atTop (𝓝 0))
    (hr₂_tend : Tendsto r₂ atTop (𝓝 0)) :
    Filter.liminf (fun n ↦ ENNReal.ofReal ((1 + r₁ n) / (2 + q n + r₂ n))) atTop ≤
      1 / (2 + Filter.limsup (fun n ↦ ENNReal.ofReal (q n)) atTop) := by
  let L : ℝ≥0∞ := Filter.limsup (fun n ↦ ENNReal.ofReal (q n)) atTop
  change _ ≤ 1 / (2 + L)
  have hfreq_gt : ∀ b : ℝ≥0∞, b < L →
      ∃ᶠ n in atTop, b < ENNReal.ofReal (q n) := fun b hb ↦
    frequently_lt_of_lt_limsup (by isBoundedDefault) hb
  refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · exact le_top
  have ha_pos : 0 < a := lt_of_le_of_lt zero_le ha
  have hadd_lt : a⁻¹ < 2 + L := by
    rw [one_div] at ha
    rw [← ENNReal.inv_lt_inv]
    simpa [inv_inv] using ha
  obtain ⟨b, hb_gt, hb_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hadd_lt
  have ha_inv_ne_top : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha_pos.ne'
  have ha_inv_pos : 0 < a⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ha_top) ha_inv_ne_top
  have hb_pos : 0 < (b : ℝ) := by
    have : (0 : ℝ≥0∞) < b := lt_of_le_of_lt zero_le hb_gt
    exact_mod_cast this
  have hb_real_gt : a⁻¹.toReal < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal ha_inv_ne_top] at hb_gt
    exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp hb_gt
  let d₂ : ℝ := ((b : ℝ) - a⁻¹.toReal) / 3
  let d₁ : ℝ := ((b : ℝ) - a⁻¹.toReal) / (3 * a⁻¹.toReal)
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; linarith
  have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; positivity
  have hev_r₁ : ∀ᶠ n in atTop, |r₁ n| < d₁ := by
    simpa only [Real.norm_eq_abs] using
      hr₁_tend.abs.eventually (gt_mem_nhds (by simpa using hd₁_pos))
  have hev_r₂ : ∀ᶠ n in atTop, |r₂ n| < d₂ := by
    simpa only [Real.norm_eq_abs] using
      hr₂_tend.abs.eventually (gt_mem_nhds (by simpa using hd₂_pos))
  have hfreq_den : ∃ᶠ n in atTop,
      ((b : ℝ) + 2 * a⁻¹.toReal) / 3 ≤ 2 + q n + r₂ n ∧
      1 + r₁ n ≤ (((b : ℝ) + 2 * a⁻¹.toReal) / 3) / a⁻¹.toReal := by
    have hsub_cond : ∀ (q_val r₁_val r₂_val : ℝ),
        (b : ℝ) - 2 < q_val → |r₁_val| < d₁ → |r₂_val| < d₂ →
        ((b : ℝ) + 2 * a⁻¹.toReal) / 3 ≤ 2 + q_val + r₂_val ∧
        1 + r₁_val ≤ (((b : ℝ) + 2 * a⁻¹.toReal) / 3) / a⁻¹.toReal := by
      intro q_val r₁_val r₂_val hq_gt hr₁_lt hr₂_lt
      have hr₁_abs := abs_lt.mp hr₁_lt
      have hr₂_abs := abs_lt.mp hr₂_lt
      have hd₁_eq : 1 + d₁ = (((b : ℝ) + 2 * a⁻¹.toReal) / 3) / a⁻¹.toReal := by
        dsimp only [d₁]; field_simp [ha_inv_pos.ne']; ring
      refine ⟨?_, by linarith⟩
      dsimp only [d₂] at hr₂_abs
      linarith
    rcases le_or_gt (b : ℝ) 2 with hb2 | hb2
    · refine (hq_nn.and (hev_r₁.and hev_r₂)).frequently.mono fun n ⟨hqn, hr₁_lt, hr₂_lt⟩ ↦ ?_
      have hr₁_abs := abs_lt.mp hr₁_lt
      have hr₂_abs := abs_lt.mp hr₂_lt
      have hd₁_eq : 1 + d₁ = (((b : ℝ) + 2 * a⁻¹.toReal) / 3) / a⁻¹.toReal := by
        dsimp only [d₁]; field_simp [ha_inv_pos.ne']; ring
      refine ⟨?_, by linarith⟩
      dsimp only [d₂] at hr₂_abs
      linarith [hqn]
    · have hb_sub_lt : ENNReal.ofReal ((b : ℝ) - 2) < L := by
        have hb_eq : (b : ℝ≥0∞) = (2 : ℝ≥0∞) + ENNReal.ofReal ((b : ℝ) - 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by norm_num) (by linarith),
            add_sub_cancel, ENNReal.ofReal_coe_nnreal]
        rw [hb_eq] at hb_lt
        rcases eq_or_ne L ⊤ with hL_top | _hL_top
        · rw [hL_top]; exact ENNReal.ofReal_lt_top
        · exact (WithTop.add_lt_add_iff_left (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mp hb_lt
      have hfreq_q : ∃ᶠ n in atTop, (b : ℝ) - 2 < q n :=
        (hfreq_gt _ hb_sub_lt).mono fun n hqn ↦ by
          by_contra hle
          have h1 : ENNReal.ofReal (q n) ≤ ENNReal.ofReal ((b : ℝ) - 2) :=
            ENNReal.ofReal_le_ofReal (not_lt.mp hle)
          exact not_lt_of_ge h1 hqn
      exact (hfreq_q.and_eventually (hev_r₁.and hev_r₂)).mono fun n ⟨hq_gt, hr₁_lt, hr₂_lt⟩ ↦
        hsub_cond _ _ _ hq_gt hr₁_lt hr₂_lt
  have hfreq_le : ∃ᶠ n in atTop, ENNReal.ofReal ((1 + r₁ n) / (2 + q n + r₂ n)) ≤ a := by
    refine hfreq_den.mono fun n ⟨hden, hnum⟩ ↦ ?_
    have hmid_pos : 0 < ((b : ℝ) + 2 * a⁻¹.toReal) / 3 := by linarith
    have hden_pos : 0 < 2 + q n + r₂ n := lt_of_lt_of_le hmid_pos hden
    have hdiv_le : (1 + r₁ n) / (2 + q n + r₂ n) ≤ 1 / a⁻¹.toReal := by
      rw [div_le_div_iff₀ hden_pos ha_inv_pos]
      calc (1 + r₁ n) * a⁻¹.toReal
          ≤ ((((b : ℝ) + 2 * a⁻¹.toReal) / 3) / a⁻¹.toReal) * a⁻¹.toReal :=
            mul_le_mul_of_nonneg_right hnum ha_inv_pos.le
        _ = ((b : ℝ) + 2 * a⁻¹.toReal) / 3 := by field_simp [ha_inv_pos.ne']
        _ ≤ 1 * (2 + q n + r₂ n) := by linarith
    have ha_eq : ENNReal.ofReal (1 / a⁻¹.toReal) = a := by
      rw [one_div, ENNReal.ofReal_inv_of_pos ha_inv_pos, ENNReal.ofReal_toReal ha_inv_ne_top,
        inv_inv]
    rw [← ha_eq]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  exact liminf_le_of_frequently_le hfreq_le

private lemma tendsto_nat_div_sum_of_tendsto_atTop {f : ℕ → ℝ} (hf_pos : ∀ n, 1 ≤ n → 0 < f n)
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ∑ k ∈ Finset.Icc 1 n, f k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hf (4 / ε))
  let m0 : ℕ := max M 1
  let C : ℝ := ∑ k ∈ Finset.Icc 1 m0, f k
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k hk ↦ (hf_pos k (Finset.mem_Icc.mp hk).1).le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (m0 : ℝ))
  refine ⟨max (m0 + 1) (N₀ + 1), fun n hn ↦ ?_⟩
  have hnM : m0 + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hsum_split : ∑ k ∈ Finset.Icc 1 n, f k =
      C + ∑ k ∈ Finset.Icc (m0 + 1) n, f k := by
    dsimp only [C]
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hsum_tail : ((n - m0 : ℕ) : ℝ) * (4 / ε) ≤
      ∑ k ∈ Finset.Icc (m0 + 1) n, f k := by
    have h1 : ∑ _k ∈ Finset.Icc (m0 + 1) n, (4 / ε) ≤
        ∑ k ∈ Finset.Icc (m0 + 1) n, f k :=
      Finset.sum_le_sum fun k hk ↦ hM k (le_trans (le_max_left M 1)
        (by have := (Finset.mem_Icc.mp hk).1; omega))
    simpa only [Finset.sum_const, Nat.card_Icc,
      show n + 1 - (m0 + 1) = n - m0 by omega, nsmul_eq_mul] using h1
  have hsum_ge : ((n - m0 : ℕ) : ℝ) * (4 / ε) ≤ ∑ k ∈ Finset.Icc 1 n, f k := by
    linarith [hsum_split, hC_nn, hsum_tail]
  have hsub_ge : (n : ℝ) / 2 ≤ ((n - m0 : ℕ) : ℝ) := by
    have h3 : (N₀ : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hcast : ((n - m0 : ℕ) : ℝ) = (n : ℝ) - (m0 : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    linarith
  have hfinal_den : (2 * (n : ℝ)) / ε ≤ ∑ k ∈ Finset.Icc 1 n, f k := by
    calc (2 * (n : ℝ)) / ε = ((n : ℝ) / 2) * (4 / ε) := by ring
      _ ≤ ((n - m0 : ℕ) : ℝ) * (4 / ε) :=
          mul_le_mul_of_nonneg_right hsub_ge (by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 1 n, f k := hsum_ge
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 n, f k :=
    lt_of_lt_of_le (by positivity) hfinal_den
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn_pos.le hsum_pos.le)]
  have hle_half : (n : ℝ) / ∑ k ∈ Finset.Icc 1 n, f k ≤ ε / 2 := by
    rw [div_le_div_iff₀ hsum_pos (by positivity)]
    have hmul := (div_le_iff₀ hε).mp hfinal_den
    linarith
  linarith

end BlockAsymptotics

/-! ### Fang--Ma--Song--Wu Scaled-Block Dimension Theorem -/

section ScaledBlock

/-- Fang--Ma--Song--Wu scaled-block continued-fraction set
`{x ∈ (0, 1) | ∀ n ≥ 1, n * t n ≤ cfDigit x n < (n + 1) * t n}`. -/
def scaledBlockSet (t : ℕ → ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → n * t n ≤ cfDigit x n ∧ cfDigit x n < (n + 1) * t n}

/-- Explicit unfolding identity for `PaperLib.GenContFract.scaledBlockSet`. -/
theorem scaledBlockSet_def (t : ℕ → ℕ) :
    scaledBlockSet t =
      {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → n * t n ≤ cfDigit x n ∧ cfDigit x n < (n + 1) * t n} := by
  rfl

@[grind =]
theorem mem_scaledBlockSet_iff {t : ℕ → ℕ} {x : ℝ} :
    x ∈ scaledBlockSet t ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → n * t n ≤ cfDigit x n ∧ cfDigit x n < (n + 1) * t n := by
  rfl

/-- Asymptotic growth exponent `ξ(t) ∈ ℝ≥0∞` of `scaledBlockSet t`:
`limsup_{n → ∞} ENNReal.ofReal ((2 * log (n + 1)! + log (t (n + 1))) / log (∏_{k=1}^n t k))`. -/
noncomputable def scaledBlockExp (t : ℕ → ℕ) : ENNReal :=
  Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal
    ((2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) /
      Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)))) Filter.atTop

/-- Explicit unfolding identity for `PaperLib.GenContFract.scaledBlockExp`. -/
theorem scaledBlockExp_def (t : ℕ → ℕ) :
    scaledBlockExp t =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal
        ((2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) /
          Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)))) Filter.atTop := by
  rfl

private lemma scaledBlockSet_eq_prescribed {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ n → 2 ≤ t n) :
    scaledBlockSet t =
      prescribedDigitSet (fun n ↦ n * t n) (fun n ↦ (n + 1) * t n - 1) := by
  ext x
  simp only [mem_scaledBlockSet_iff, mem_prescribedDigitSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun n hn ↦ ?_
  have hpos : 0 < (n + 1) * t n := Nat.mul_pos (by omega) (by have := ht n hn; omega)
  exact and_congr_right fun _ ↦ Nat.lt_iff_le_pred hpos

private lemma prod_scaled_lower (t : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, ((k * t k : ℕ) : ℝ) =
      (n.factorial : ℝ) * ∏ k ∈ Finset.Icc 1 n, (t k : ℝ) := by
  have hnat : ∏ k ∈ Finset.Icc 1 n, (k * t k) =
      n.factorial * ∏ k ∈ Finset.Icc 1 n, t k := by
    rw [Finset.prod_mul_distrib, prod_Icc_one_id_eq_factorial']
  simpa only [Nat.cast_prod, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hnat

private lemma prod_scaled_upper_succ {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ n → 2 ≤ t n) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, ((((k + 1) * t k - 1 : ℕ) : ℝ) + 1) =
      ((n + 1).factorial : ℝ) * ∏ k ∈ Finset.Icc 1 n, (t k : ℝ) := by
  have hcongr : ∏ k ∈ Finset.Icc 1 n, (((k + 1) * t k - 1) + 1) =
      ∏ k ∈ Finset.Icc 1 n, ((k + 1) * t k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hpos : 0 < (k + 1) * t k :=
      Nat.mul_pos (by omega) (by have := ht k (Finset.mem_Icc.mp hk).1; omega)
    omega
  have hnat : ∏ k ∈ Finset.Icc 1 n, (((k + 1) * t k - 1) + 1) =
      (n + 1).factorial * ∏ k ∈ Finset.Icc 1 n, t k := by
    rw [hcongr, Finset.prod_mul_distrib, prod_Icc_one_add_one_eq_factorial']
  simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
    congrArg (Nat.cast : ℕ → ℝ) hnat

private lemma prod_scaled_branch {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ n → 2 ≤ t n) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, ((((k + 1) * t k - 1) + 1 - k * t k : ℕ) : ℝ) =
      ∏ k ∈ Finset.Icc 1 n, (t k : ℝ) := by
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpos : 0 < (k + 1) * t k := Nat.mul_pos (by omega) (by have := ht k hk1; omega)
  have hnat : ((k + 1) * t k - 1) + 1 - k * t k = t k := by
    rw [Nat.sub_add_cancel hpos, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [hnat]

private lemma scaledBlock_upper_ratio_eq {t : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ n → 2 ≤ t n) {n : ℕ} (hn : 1 ≤ n) :
    let L := Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))
    let q := (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) / L
    Real.log (∏ k ∈ Finset.Icc 1 n, ((((k + 1) * t k - 1) + 1 - k * t k : ℕ) : ℝ)) /
        Real.log (((n + 1) * t (n + 1) : ℝ) *
          (∏ k ∈ Finset.Icc 1 n, ((k * t k : ℕ) : ℝ)) ^ 2) =
      (1 + 0) / (2 + q + (-Real.log ((n + 1 : ℕ) : ℝ)) / L) := by
  dsimp only
  rw [prod_scaled_branch ht n, prod_scaled_lower t n, add_zero]
  set P : ℝ := ∏ k ∈ Finset.Icc 1 n, (t k : ℝ)
  have hP_ge : (2 : ℝ) ≤ P := prod_ge_two_real ht hn
  have hL_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have ht1_pos : (0 : ℝ) < t (n + 1) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (ht (n + 1) (by omega))
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac1_eq : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hden_eq : Real.log (((n + 1 : ℕ) : ℝ) * (t (n + 1) : ℝ) * ((n.factorial : ℝ) * P) ^ 2) =
      2 * Real.log P + (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) +
        (-Real.log ((n + 1 : ℕ) : ℝ)) := by
    rw [mul_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (pow_pos hfac_pos 2).ne' (pow_pos (by linarith) 2).ne',
      Real.log_pow, Real.log_pow, hfac1_eq,
      Real.log_mul (by positivity) hfac_pos.ne']
    push_cast; ring
  have hpush : (((n + 1 : ℕ) : ℝ) * (t (n + 1) : ℝ)) = ((n : ℝ) + 1) * (t (n + 1) : ℝ) := by
    push_cast; rfl
  rw [← hpush, hden_eq]
  field_simp [hL_pos.ne']

private lemma scaledBlock_lower_ratio_eq {t : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ n → 2 ≤ t n) {n : ℕ} (hn : 1 ≤ n) :
    let L := Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))
    let q := (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) / L
    Real.log (∏ k ∈ Finset.Icc 1 n, ((((k + 1) * t k - 1) + 1 - k * t k : ℕ) : ℝ)) /
        (-Real.log (((t (n + 1) : ℝ)) /
          (8 * (((((n + 1 + 1) * t (n + 1) - 1 : ℕ) : ℝ) + 1) *
            ∏ k ∈ Finset.Icc 1 n, ((((k + 1) * t k - 1 : ℕ) : ℝ) + 1)) ^ 2))) =
      (1 + 0) / (2 + q + (Real.log 8 + 2 * Real.log ((n + 2 : ℕ) : ℝ)) / L) := by
  dsimp only
  rw [prod_scaled_branch ht n, prod_scaled_upper_succ ht n, add_zero]
  set P : ℝ := ∏ k ∈ Finset.Icc 1 n, (t k : ℝ)
  have hP_ge : (2 : ℝ) ≤ P := prod_ge_two_real ht hn
  have hL_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have ht1_pos : (0 : ℝ) < t (n + 1) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (ht (n + 1) (by omega))
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hterm_eq : ((((n + 1 + 1) * t (n + 1) - 1 : ℕ) : ℝ) + 1) =
      ((n + 2 : ℕ) : ℝ) * (t (n + 1) : ℝ) := by
    have hpos : 0 < (n + 2) * t (n + 1) :=
      Nat.mul_pos (by omega) (by have := ht (n + 1) (by omega); omega)
    have hnat : ((n + 1 + 1) * t (n + 1) - 1) + 1 = (n + 2) * t (n + 1) := by
      have : n + 1 + 1 = n + 2 := rfl
      rw [this, Nat.sub_add_cancel hpos]
    exact_mod_cast hnat
  rw [hterm_eq]
  have hden_pos : 0 < 8 * (((n + 2 : ℕ) : ℝ) * (t (n + 1) : ℝ) *
      (((n + 1).factorial : ℝ) * P)) ^ 2 := by positivity
  have hden_eq : -Real.log ((t (n + 1) : ℝ) /
      (8 * (((n + 2 : ℕ) : ℝ) * (t (n + 1) : ℝ) * (((n + 1).factorial : ℝ) * P)) ^ 2)) =
      2 * Real.log P + (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) +
        (Real.log 8 + 2 * Real.log ((n + 2 : ℕ) : ℝ)) := by
    rw [Real.log_div ht1_pos.ne' hden_pos.ne', neg_sub,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) ht1_pos.ne',
      Real.log_mul hfac_pos.ne' (by linarith)]
    push_cast; ring
  rw [hden_eq]
  field_simp [hL_pos.ne']

/-- **Fang--Ma--Song--Wu scaled-block Hausdorff dimension theorem**:
for any sequence `t : ℕ → ℕ` with `∀ n ≥ 1, 2 ≤ t n`,
`dimH (scaledBlockSet t) = 1 / (2 + scaledBlockExp t)`. -/
theorem dimH_scaledBlockSet {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ n → 2 ≤ t n) :
    dimH (scaledBlockSet t) = 1 / (2 + scaledBlockExp t) := by
  let u : ℕ → ℕ := fun n ↦ n * t n
  let v : ℕ → ℕ := fun n ↦ (n + 1) * t n - 1
  have hu : ∀ n, 1 ≤ n → 2 ≤ u n := fun n hn ↦ by
    have := ht n hn
    dsimp only [u]
    nlinarith
  have huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n := fun n hn ↦ by
    have ht_ge := ht n hn
    dsimp only [u, v]
    have hmul : (n + 1) * t n = n * t n + t n := by ring
    omega
  rw [scaledBlockSet_eq_prescribed ht]
  let q : ℕ → ℝ := fun n ↦
    (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) /
      Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))
  let r_up : ℕ → ℝ := fun n ↦
    (-Real.log ((n + 1 : ℕ) : ℝ)) / Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))
  let r_lo : ℕ → ℝ := fun n ↦
    (Real.log 8 + 2 * Real.log ((n + 2 : ℕ) : ℝ)) /
      Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ))
  have hq_nn : ∀ᶠ n in atTop, 0 ≤ q n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hlog2) (log_prod_ge_mul_log_two ht)
    have hfac : 0 ≤ Real.log ((n + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (n + 1))
    have ht1 : 0 ≤ Real.log (t (n + 1) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) (ht (n + 1) (by omega)))
    exact div_nonneg (by linarith) hL.le
  have hr_up_tend : Tendsto r_up atTop (𝓝 0) := by
    simpa only [r_up, neg_div, neg_zero] using (tendsto_log_nat_div_log_prod_zero ht 1).neg
  have hr_lo_tend : Tendsto r_lo atTop (𝓝 0) := by
    have h1 := tendsto_const_div_log_prod_zero ht (Real.log 8)
    have h2 := (tendsto_log_nat_div_log_prod_zero ht 2).const_mul 2
    rw [mul_zero] at h2
    have h12 := h1.add h2
    rw [add_zero] at h12
    exact h12.congr fun n ↦ by dsimp only [r_lo]; ring
  have h_upper : dimH (prescribedDigitSet u v) ≤ 1 / (2 + scaledBlockExp t) := by
    refine (dimH_prescribedDigitSet_le hu huv).trans ?_
    have hcongr : (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          Real.log ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2))) =ᶠ[atTop]
        fun n ↦ ENNReal.ofReal ((1 + 0) / (2 + q n + r_up n)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [u, v, q, r_up]
      rw [← scaledBlock_upper_ratio_eq ht hn]
      simp [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [liminf_congr hcongr, scaledBlockExp_def]
    exact ennreal_liminf_one_div_mul_le_one_div_two_add_limsup hq_nn tendsto_const_nhds hr_up_tend
  have h_lower : 1 / (2 + scaledBlockExp t) ≤ dimH (prescribedDigitSet u v) := by
    refine le_trans ?_ (le_dimH_prescribedDigitSet hu huv)
    have hcongr : (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
            (8 * (((v (n + 1) : ℝ) + 1) *
              ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2))))) =ᶠ[atTop]
        fun n ↦ ENNReal.ofReal ((1 + 0) / (2 + q n + r_lo n)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < (n + 1 + 1) * t (n + 1) :=
        Nat.mul_pos (by omega) (by have := ht (n + 1) (by omega); omega)
      have hbr : (n + 1 + 1) * t (n + 1) - 1 + 1 - (n + 1) * t (n + 1) = t (n + 1) := by
        rw [Nat.sub_add_cancel hpos, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      dsimp only [u, v, q, r_lo]
      rw [hbr, ← scaledBlock_lower_ratio_eq ht hn]
    have hle1_lo : ∀ᶠ n : ℕ in atTop,
        Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
            (8 * (((v (n + 1) : ℝ) + 1) *
              ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2))) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < (n + 1 + 1) * t (n + 1) :=
        Nat.mul_pos (by omega) (by have := ht (n + 1) (by omega); omega)
      have hbr : (n + 1 + 1) * t (n + 1) - 1 + 1 - (n + 1) * t (n + 1) = t (n + 1) := by
        rw [Nat.sub_add_cancel hpos, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      dsimp only [u, v]
      rw [hbr, scaledBlock_lower_ratio_eq ht hn, add_zero]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hL : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hlog2) (log_prod_ge_mul_log_two ht)
      have hfac : 0 ≤ Real.log ((n + 1).factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (n + 1))
      have ht1 : 0 ≤ Real.log (t (n + 1) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) (ht (n + 1) (by omega)))
      have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      have hlogn2 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))
      have hden_ge1 : 1 ≤ 2 + (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) +
          (Real.log 8 + 2 * Real.log ((n + 2 : ℕ) : ℝ)) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) := by
        have h1 : 0 ≤ (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) := div_nonneg (by linarith) hL.le
        have h2 : 0 ≤ (Real.log 8 + 2 * Real.log ((n + 2 : ℕ) : ℝ)) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) := div_nonneg (by linarith) hL.le
        linarith
      exact div_le_one_of_le₀ hden_ge1 (by linarith)
    have hofReal :
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((1 + 0) / (2 + q n + r_lo n))) atTop ≤
          ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
            Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
              (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
                (8 * (((v (n + 1) : ℝ) + 1) *
                  ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2)))) atTop) := by
      rw [← liminf_congr hcongr]
      exact ennreal_liminf_le_ofReal_liminf hle1_lo
    rw [scaledBlockExp_def]
    exact (ennreal_one_div_two_add_limsup_mul_le_liminf
      hq_nn tendsto_const_nhds hr_lo_tend).trans hofReal
  exact le_antisymm h_upper h_lower

/-- When `t` is monotone non-decreasing on `n ≥ 1`, every point in `scaledBlockSet t` has strictly
increasing partial quotients (`cfDigit x n < cfDigit x (n + 1)`). -/
theorem scaledBlockSet_subset_of_monotone {t : ℕ → ℕ}
    (ht_mono : ∀ n, 1 ≤ n → t n ≤ t (n + 1)) :
    scaledBlockSet t ⊆ {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → cfDigit x n < cfDigit x (n + 1)} := by
  intro x hx
  rw [mem_scaledBlockSet_iff] at hx
  refine ⟨hx.1, fun n hn ↦ ?_⟩
  have h1 := (hx.2 n hn).2
  have h2 := (hx.2 (n + 1) (by omega)).1
  have h3 := ht_mono n hn
  have hmul : (n + 1) * t n ≤ (n + 1) * t (n + 1) := Nat.mul_le_mul_left (n + 1) h3
  omega

/-- For `t n = 2 ^ n`, the scaled-block growth exponent vanishes (`scaledBlockExp (2 ^ ·) = 0`). -/
theorem scaledBlockExp_two_pow : scaledBlockExp (fun n ↦ 2 ^ n) = 0 := by
  rw [scaledBlockExp_def]
  have h_tend : Tendsto (fun n : ℕ ↦
      (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (((2 ^ (n + 1) : ℕ) : ℝ))) /
        Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hfac_le : ∀ n : ℕ, 1 ≤ n →
        Real.log ((n + 1).factorial : ℝ) ≤ (n + 1 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      intro n _
      have hle : (n + 1).factorial ≤ (n + 1) ^ (n + 1) := Nat.factorial_le_pow (n + 1)
      have hle_real : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by exact_mod_cast hle
      have hlog := Real.log_le_log (by exact_mod_cast Nat.factorial_pos (n + 1)) hle_real
      rw [Real.log_pow] at hlog
      simpa [Nat.cast_add, Nat.cast_one] using hlog
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (((2 ^ (n + 1) : ℕ) : ℝ))) /
          Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)) ∧
        (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (((2 ^ (n + 1) : ℕ) : ℝ))) /
          Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)) ≤
          4 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log 2)) + 2 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hL_eq := log_prod_two_pow_eq n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hL_pos : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)) := by
        rw [hL_eq]; positivity
      have hpow_eq : Real.log (((2 ^ (n + 1) : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]; push_cast; ring
      refine ⟨div_nonneg (by rw [hpow_eq]; positivity) hL_pos.le, ?_⟩
      rw [hL_eq, hpow_eq]
      have hnum_le : 2 * Real.log ((n + 1).factorial : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤
          2 * ((n + 1 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℝ) * Real.log 2) := by
        have := hfac_le n hn
        push_cast at this ⊢
        linarith
      have hden_ge : ((n * (n + 1) : ℕ) : ℝ) / 2 * Real.log 2 =
          (n : ℝ) * (n + 1 : ℝ) / 2 * Real.log 2 := by
        push_cast; rfl
      calc (2 * Real.log ((n + 1).factorial : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log 2) /
            (((n * (n + 1) : ℕ) : ℝ) / 2 * Real.log 2)
          ≤ (2 * ((n + 1 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) + (n + 1 : ℝ) * Real.log 2) /
              ((n : ℝ) * (n + 1 : ℝ) / 2 * Real.log 2) := by
            rw [hden_ge]
            exact div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 4 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log 2)) + 2 / (n : ℝ) := by
            have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
            field_simp [hn_pos.ne', hn1_ne, hlog2.ne']; ring
    have hlog_tend :
        Tendsto (fun n : ℕ ↦ 4 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log 2)) +
          2 / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log 2))
          atTop (𝓝 (1 / Real.log 2)) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log 2) = (1 + 1 / (n : ℝ)) / Real.log 2 := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn0]
        refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
        have hadd : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
        exact hadd.div_const (Real.log 2)
      have hmul : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log 2))
          atTop (𝓝 0) := by
        have := h1.mul h2
        rw [zero_mul] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn1]
      have hadd := (hmul.const_mul 4).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
      simpa only [mul_zero, add_zero] using hadd
    exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hlog_tend
  have h_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((2 * Real.log ((n + 1).factorial : ℝ) + Real.log (((2 ^ (n + 1) : ℕ) : ℝ))) /
        Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tend
  exact h_enn.limsup_eq

/-- Explicit witness for the Fang--Ma--Song--Wu scaled-block theorem:
`dimH (scaledBlockSet (fun n ↦ 2 ^ n)) = 1 / 2`. -/
theorem dimH_scaledBlockSet_two_pow : dimH (scaledBlockSet (fun n ↦ 2 ^ n)) = 1 / 2 := by
  have ht : ∀ n, 1 ≤ n → 2 ≤ 2 ^ n := fun n hn ↦ by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hn
  rw [dimH_scaledBlockSet ht, scaledBlockExp_two_pow, add_zero]

end ScaledBlock

/-! ### Multiplicative-Block `[m n, 3 * m n)` Dimension Theorem -/

section MultBlock

/-- Multiplicative-block continued-fraction Cantor set
`{x ∈ (0, 1) | ∀ n ≥ 1, m n ≤ cfDigit x n < 3 * m n}`. -/
def multBlockSet (m : ℕ → ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → m n ≤ cfDigit x n ∧ cfDigit x n < 3 * m n}

/-- Explicit unfolding identity for `PaperLib.GenContFract.multBlockSet`. -/
theorem multBlockSet_def (m : ℕ → ℕ) :
    multBlockSet m =
      {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → m n ≤ cfDigit x n ∧ cfDigit x n < 3 * m n} := by
  rfl

@[grind =]
theorem mem_multBlockSet_iff {m : ℕ → ℕ} {x : ℝ} :
    x ∈ multBlockSet m ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → m n ≤ cfDigit x n ∧ cfDigit x n < 3 * m n := by
  rfl

/-- Asymptotic growth exponent `ξ(m) ∈ ℝ≥0∞` of `multBlockSet m`:
`limsup_{n → ∞} ENNReal.ofReal (log (m (n + 1)) / log (∏_{k=1}^n m k))`. -/
noncomputable def multBlockExp (m : ℕ → ℕ) : ENNReal :=
  Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal
    (Real.log (m (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)))) Filter.atTop

/-- Explicit unfolding identity for `PaperLib.GenContFract.multBlockExp`. -/
theorem multBlockExp_def (m : ℕ → ℕ) :
    multBlockExp m =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (m (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)))) Filter.atTop := by
  rfl

private lemma multBlockSet_eq_prescribed {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ n → 2 ≤ m n) :
    multBlockSet m =
      prescribedDigitSet m (fun n ↦ 3 * m n - 1) := by
  ext x
  simp only [mem_multBlockSet_iff, mem_prescribedDigitSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun n hn ↦ ?_
  have hpos : 0 < 3 * m n := Nat.mul_pos (by omega) (by have := hm n hn; omega)
  exact and_congr_right fun _ ↦ Nat.lt_iff_le_pred hpos

private lemma prod_mult_branch {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ n → 2 ≤ m n) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (((3 * m k - 1) + 1 - m k : ℕ) : ℝ) =
      (2 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (m k : ℝ) := by
  have hnat : ∏ k ∈ Finset.Icc 1 n, ((3 * m k - 1) + 1 - m k) =
      2 ^ n * ∏ k ∈ Finset.Icc 1 n, m k := by
    have hcongr : ∏ k ∈ Finset.Icc 1 n, ((3 * m k - 1) + 1 - m k) =
        ∏ k ∈ Finset.Icc 1 n, (2 * m k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hpos : 0 < 3 * m k :=
        Nat.mul_pos (by omega) (by have := hm k (Finset.mem_Icc.mp hk).1; omega)
      omega
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → ℝ) hnat

private lemma prod_mult_upper_succ {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ n → 2 ≤ m n) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (((3 * m k - 1 : ℕ) : ℝ) + 1) =
      (3 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (m k : ℝ) := by
  have hnat : ∏ k ∈ Finset.Icc 1 n, ((3 * m k - 1) + 1) =
      3 ^ n * ∏ k ∈ Finset.Icc 1 n, m k := by
    have hcongr : ∏ k ∈ Finset.Icc 1 n, ((3 * m k - 1) + 1) =
        ∏ k ∈ Finset.Icc 1 n, (3 * m k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hpos : 0 < 3 * m k :=
        Nat.mul_pos (by omega) (by have := hm k (Finset.mem_Icc.mp hk).1; omega)
      omega
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℝ) hnat

private lemma multBlock_upper_ratio_eq {m : ℕ → ℕ}
    (hm : ∀ n, 1 ≤ n → 2 ≤ m n) {n : ℕ} (hn : 1 ≤ n) :
    let L := Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ))
    let q := Real.log (m (n + 1) : ℝ) / L
    Real.log (∏ k ∈ Finset.Icc 1 n, (((3 * m k - 1) + 1 - m k : ℕ) : ℝ)) /
        Real.log ((m (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) ^ 2) =
      (1 + (n : ℝ) * Real.log 2 / L) / (2 + q + 0) := by
  dsimp only
  rw [prod_mult_branch hm n, add_zero]
  set P : ℝ := ∏ k ∈ Finset.Icc 1 n, (m k : ℝ)
  have hP_ge : (2 : ℝ) ≤ P := prod_ge_two_real hm hn
  have hL_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hm1_pos : (0 : ℝ) < m (n + 1) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (hm (n + 1) (by omega))
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow,
    Real.log_mul hm1_pos.ne' (pow_pos (by linarith) 2).ne', Real.log_pow]
  field_simp [hL_pos.ne']; ring

private lemma multBlock_lower_ratio_eq {m : ℕ → ℕ}
    (hm : ∀ n, 1 ≤ n → 2 ≤ m n) {n : ℕ} (hn : 1 ≤ n) :
    let L := Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ))
    let q := Real.log (m (n + 1) : ℝ) / L
    Real.log (∏ k ∈ Finset.Icc 1 n, (((3 * m k - 1) + 1 - m k : ℕ) : ℝ)) /
        (-Real.log (((3 * m (n + 1) - 1) + 1 - m (n + 1) : ℕ) /
          (8 * ((((3 * m (n + 1) - 1 : ℕ) : ℝ) + 1) *
            ∏ k ∈ Finset.Icc 1 n, (((3 * m k - 1 : ℕ) : ℝ) + 1)) ^ 2))) =
      (1 + (n : ℝ) * Real.log 2 / L) /
        (2 + q + (Real.log 36 + 2 * (n : ℝ) * Real.log 3) / L) := by
  dsimp only
  rw [prod_mult_branch hm n, prod_mult_upper_succ hm n]
  set P : ℝ := ∏ k ∈ Finset.Icc 1 n, (m k : ℝ)
  have hP_ge : (2 : ℝ) ≤ P := prod_ge_two_real hm hn
  have hL_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hm1_pos : (0 : ℝ) < m (n + 1) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (hm (n + 1) (by omega))
  have hm_pos : 0 < 3 * m (n + 1) :=
    Nat.mul_pos (by omega) (by have := hm (n + 1) (by omega); omega)
  have hbr1 : (3 * m (n + 1) - 1) + 1 - m (n + 1) = 2 * m (n + 1) := by omega
  have hterm : (((3 * m (n + 1) - 1 : ℕ) : ℝ) + 1) = 3 * (m (n + 1) : ℝ) := by
    have hnat : (3 * m (n + 1) - 1) + 1 = 3 * m (n + 1) := by omega
    exact_mod_cast hnat
  rw [hbr1, hterm]
  have hnum_eq : Real.log ((2 : ℝ) ^ n * P) = Real.log P + (n : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    ring
  have hden_eq : -Real.log (((2 * m (n + 1) : ℕ) : ℝ) /
      (8 * (3 * (m (n + 1) : ℝ) * ((3 : ℝ) ^ n * P)) ^ 2)) =
      2 * Real.log P + Real.log (m (n + 1) : ℝ) + (Real.log 36 + 2 * (n : ℝ) * Real.log 3) := by
    have hfrac_eq : ((2 * m (n + 1) : ℕ) : ℝ) /
        (8 * (3 * (m (n + 1) : ℝ) * ((3 : ℝ) ^ n * P)) ^ 2) =
        1 / (36 * ((3 : ℝ) ^ n) ^ 2 * (m (n + 1) : ℝ) * P ^ 2) := by
      push_cast; field_simp [hm1_pos.ne']; ring
    rw [hfrac_eq, one_div, Real.log_inv, neg_neg,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  rw [hnum_eq, hden_eq]
  field_simp [hL_pos.ne']

/-- **Multiplicative-block `[m n, 3 * m n)` Hausdorff dimension theorem**:
for any sequence `m : ℕ → ℕ` with `∀ n ≥ 1, 2 ≤ m n` and `m n → ∞`,
`dimH (multBlockSet m) = 1 / (2 + multBlockExp m)`. -/
theorem dimH_multBlockSet {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ n → 2 ≤ m n)
    (hm_lim : Tendsto m atTop atTop) :
    dimH (multBlockSet m) = 1 / (2 + multBlockExp m) := by
  let u : ℕ → ℕ := m
  let v : ℕ → ℕ := fun n ↦ 3 * m n - 1
  have hu : ∀ n, 1 ≤ n → 2 ≤ u n := hm
  have huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n := fun n hn ↦ by
    have := hm n hn
    dsimp only [u, v]
    omega
  rw [multBlockSet_eq_prescribed hm]
  let q : ℕ → ℝ := fun n ↦
    Real.log (m (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ))
  have hq_nn : ∀ᶠ n in atTop, 0 ≤ q n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hlog2) (log_prod_ge_mul_log_two hm)
    have hm1 : 0 ≤ Real.log (m (n + 1) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) (hm (n + 1) (by omega)))
    exact div_nonneg hm1 hL.le
  have h_n_div_L : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)))
      atTop (𝓝 0) := by
    have hf_pos : ∀ n, 1 ≤ n → 0 < Real.log (m n : ℝ) := fun n hn ↦
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm n hn))
    have hf_tend : Tendsto (fun n ↦ Real.log (m n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_lim)
    have hsum_eq : ∀ n : ℕ, 1 ≤ n →
        Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) = ∑ k ∈ Finset.Icc 1 n, Real.log (m k : ℝ) := by
      intro n _
      rw [Real.log_prod]
      intro k hk
      exact_mod_cast (lt_of_lt_of_le (by norm_num) (hm k (Finset.mem_Icc.mp hk).1)).ne'
    refine (tendsto_nat_div_sum_of_tendsto_atTop hf_pos hf_tend).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hsum_eq n hn]
  let r₁ : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.log 2 / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ))
  let r₂ : ℕ → ℝ := fun n ↦
    (Real.log 36 + 2 * (n : ℝ) * Real.log 3) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ))
  have hr₁_tend : Tendsto r₁ atTop (𝓝 0) := by
    have h := h_n_div_L.mul_const (Real.log 2)
    rw [zero_mul] at h
    exact h.congr fun n ↦ by dsimp only [r₁]; ring
  have hr₂_tend : Tendsto r₂ atTop (𝓝 0) := by
    have h1 := tendsto_const_div_log_prod_zero hm (Real.log 36)
    have h2 := h_n_div_L.mul_const (2 * Real.log 3)
    rw [zero_mul] at h2
    have h12 := h1.add h2
    rw [add_zero] at h12
    exact h12.congr fun n ↦ by dsimp only [r₂]; ring
  have h_upper : dimH (prescribedDigitSet u v) ≤ 1 / (2 + multBlockExp m) := by
    refine (dimH_prescribedDigitSet_le hu huv).trans ?_
    have hcongr : (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          Real.log ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2))) =ᶠ[atTop]
        fun n ↦ ENNReal.ofReal ((1 + r₁ n) / (2 + q n + 0)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [u, v, q, r₁]
      rw [multBlock_upper_ratio_eq hm hn]
    rw [liminf_congr hcongr, multBlockExp_def]
    exact ennreal_liminf_one_div_mul_le_one_div_two_add_limsup hq_nn hr₁_tend tendsto_const_nhds
  have h_lower : 1 / (2 + multBlockExp m) ≤ dimH (prescribedDigitSet u v) := by
    refine le_trans ?_ (le_dimH_prescribedDigitSet hu huv)
    have hcongr : (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
            (8 * (((v (n + 1) : ℝ) + 1) *
              ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2))))) =ᶠ[atTop]
        fun n ↦ ENNReal.ofReal ((1 + r₁ n) / (2 + q n + r₂ n)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [u, v, q, r₁, r₂]
      rw [multBlock_lower_ratio_eq hm hn]
    have hle1_lo : ∀ᶠ n : ℕ in atTop,
        Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
            (8 * (((v (n + 1) : ℝ) + 1) *
              ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2))) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [u, v]
      rw [multBlock_lower_ratio_eq hm hn]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hL : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hlog2_pos) (log_prod_ge_mul_log_two hm)
      have hm1 : 0 ≤ Real.log (m (n + 1) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) (hm (n + 1) (by omega)))
      have hlog36 : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hden_pos : 0 < 2 + Real.log (m (n + 1) : ℝ) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) +
          (Real.log 36 + 2 * (n : ℝ) * Real.log 3) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) := by
        have h1 : 0 ≤ Real.log (m (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) :=
          div_nonneg hm1 hL.le
        have h2 : 0 ≤ (Real.log 36 + 2 * (n : ℝ) * Real.log 3) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) :=
          div_nonneg (add_nonneg hlog36 (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
            hlog3)) hL.le
        linarith
      rw [div_le_one hden_pos]
      have hlog_le : Real.log 2 ≤ 2 * Real.log 3 := by
        have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
        linarith
      have hnum_le_den : (n : ℝ) * Real.log 2 ≤ Real.log 36 + 2 * (n : ℝ) * Real.log 3 := by
        have : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * (2 * Real.log 3) :=
          mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)
        linarith
      have hfrac_le : (n : ℝ) * Real.log 2 / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) ≤
          (Real.log 36 + 2 * (n : ℝ) * Real.log 3) /
            Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le_den hL.le
      have h1 : 0 ≤ Real.log (m (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (m k : ℝ)) :=
        div_nonneg hm1 hL.le
      linarith
    have hofReal :
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((1 + r₁ n) / (2 + q n + r₂ n))) atTop ≤
          ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
            Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
              (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
                (8 * (((v (n + 1) : ℝ) + 1) *
                  ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2)))) atTop) := by
      rw [← liminf_congr hcongr]
      exact ennreal_liminf_le_ofReal_liminf hle1_lo
    rw [multBlockExp_def]
    exact (ennreal_one_div_two_add_limsup_mul_le_liminf hq_nn hr₁_tend hr₂_tend).trans hofReal
  exact le_antisymm h_upper h_lower

/-- For `m n = 2 ^ n`, the multiplicative-block growth exponent vanishes
(`multBlockExp (2 ^ ·) = 0`). -/
theorem multBlockExp_two_pow : multBlockExp (fun n ↦ 2 ^ n) = 0 := by
  rw [multBlockExp_def]
  have h_tend : Tendsto (fun n : ℕ ↦
      Real.log ((2 ^ (n + 1) : ℕ) : ℝ) /
        Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ))) atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        Real.log ((2 ^ (n + 1) : ℕ) : ℝ) /
          Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)) = 2 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
      rw [log_prod_two_pow_eq n]
      push_cast
      rw [Real.log_pow]
      push_cast
      field_simp [hn_pos.ne', hn1_ne, hlog2.ne']
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    exact tendsto_const_div_atTop_nhds_zero_nat 2
  have h_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (Real.log ((2 ^ (n + 1) : ℕ) : ℝ) /
        Real.log (∏ k ∈ Finset.Icc 1 n, ((2 ^ k : ℕ) : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tend
  exact h_enn.limsup_eq

/-- Dyadic specialization of `dimH_multBlockSet`: for `m n = 2 ^ n`,
`dimH (multBlockSet (fun n ↦ 2 ^ n)) = 1 / 2`. -/
theorem dimH_multBlockSet_two_pow : dimH (multBlockSet (fun n ↦ 2 ^ n)) = 1 / 2 := by
  have hm : ∀ n, 1 ≤ n → 2 ≤ 2 ^ n := fun n hn ↦ by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hn
  have hm_lim : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop := by
    have hreal : Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact tendsto_natCast_atTop_iff.mp hreal
  rw [dimH_multBlockSet hm hm_lim, multBlockExp_two_pow, add_zero]

end MultBlock

end PaperLib.GenContFract
