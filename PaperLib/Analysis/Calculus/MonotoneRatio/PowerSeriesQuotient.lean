/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Biernacki–Krzyż Monotonicity Criterion for Power Series Quotients

Real-variable theory of quotients of power series
`Q(t) = (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` on open intervals `(0, R)` with positive
denominator coefficients `0 < b n`, following M. Biernacki and J. Krzyż (1955) and the adjacent
ratio-step recurrence criterion of S. Ponnusamy and M. Vuorinen (1997) and Z.-H. Yang, Y.-M. Chu,
and M.-K. Wang (2015).

## Main declarations

* **Denominator positivity, interior absolute convergence, and boundary limits at `0`**:
  `PaperLib.Real.tsum_mul_pow_pos_of_nonneg`, `PaperLib.Real.tsum_mul_pow_pos_of_pos`,
  `PaperLib.Real.summable_abs_mul_pow_of_mem_Ioo`, `PaperLib.Real.tendsto_tsum_mul_pow_nhdsGT_zero`,
  `PaperLib.Real.tendsto_tsum_div_nhdsGT_zero`,
  `PaperLib.Real.tendsto_tsum_mul_pow_nhdsGT_zero_of_Ioo_zero_one`,
  `PaperLib.Real.tendsto_tsum_div_nhdsGT_zero_of_Ioo_zero_one`.
* **Antisymmetric double-series pairing identity**:
  `PaperLib.Real.pow_mul_pow_sub_pos`, `PaperLib.Real.summable_sub_mul_pow_sub_prod`,
  `PaperLib.Real.tsum_sub_mul_pow_sub_prod_eq_two_mul`.
* **Biernacki–Krzyż monotonicity theorems and origin bounds**:
  `PaperLib.Real.monotoneOn_tsum_div_of_monotone`, `PaperLib.Real.antitoneOn_tsum_div_of_antitone`,
  `PaperLib.Real.strictMonoOn_tsum_div_of_monotone_exists_lt`,
  `PaperLib.Real.strictAntiOn_tsum_div_of_antitone_exists_gt`,
  `PaperLib.Real.strictMonoOn_tsum_div_of_strictMono`,
  `PaperLib.Real.strictAntiOn_tsum_div_of_strictAnti`,
  `PaperLib.Real.monotoneOn_tsum_div_Ioo_zero_one_of_monotone`,
  `PaperLib.Real.antitoneOn_tsum_div_Ioo_zero_one_of_antitone`,
  `PaperLib.Real.strictMonoOn_tsum_div_Ioo_zero_one_of_monotone_exists_lt`,
  `PaperLib.Real.strictAntiOn_tsum_div_Ioo_zero_one_of_antitone_exists_gt`,
  `PaperLib.Real.tsum_div_eq_of_ratio_eq_const`, `PaperLib.Real.div_le_of_monotone_tsum_div`,
  `PaperLib.Real.tsum_div_le_div_of_antitone`, `PaperLib.Real.div_gt_of_strictMonoOn_tsum_div`,
  `PaperLib.Real.div_lt_of_strictAntiOn_tsum_div`,
  `PaperLib.Real.div_gt_of_strictMonoOn_tsum_div_Ioo_zero_one`,
  `PaperLib.Real.div_lt_of_strictAntiOn_tsum_div_Ioo_zero_one`.
* **Adjacent ratio-step difference `powerSeriesRatioDiff` and recurrence criteria**:
  `PaperLib.Real.powerSeriesRatioDiff`, `PaperLib.Real.div_sub_div_eq_powerSeriesRatioDiff_div`,
  `PaperLib.Real.div_le_div_succ_iff_powerSeriesRatioDiff_nonneg`,
  `PaperLib.Real.div_lt_div_succ_iff_powerSeriesRatioDiff_pos`,
  `PaperLib.Real.div_succ_le_div_iff_powerSeriesRatioDiff_nonpos`,
  `PaperLib.Real.div_succ_lt_div_iff_powerSeriesRatioDiff_neg`,
  `PaperLib.Real.monotone_div_of_powerSeriesRatioDiff_nonneg`,
  `PaperLib.Real.exists_lt_div_of_exists_powerSeriesRatioDiff_pos`,
  `PaperLib.Real.strictMono_div_of_powerSeriesRatioDiff_pos`,
  `PaperLib.Real.antitone_div_of_powerSeriesRatioDiff_nonpos`,
  `PaperLib.Real.exists_gt_div_of_exists_powerSeriesRatioDiff_neg`,
  `PaperLib.Real.strictAnti_div_of_powerSeriesRatioDiff_neg`,
  `PaperLib.Real.monotoneOn_tsum_div_of_powerSeriesRatioDiff_nonneg`,
  `PaperLib.Real.antitoneOn_tsum_div_of_powerSeriesRatioDiff_nonpos`,
  `PaperLib.Real.strictMonoOn_tsum_div_of_powerSeriesRatioDiff_nonneg_exists_pos`,
  `PaperLib.Real.strictAntiOn_tsum_div_of_powerSeriesRatioDiff_nonpos_exists_neg`,
  `PaperLib.Real.div_gt_of_powerSeriesRatioDiff_nonneg_exists_pos`,
  `PaperLib.Real.div_lt_of_powerSeriesRatioDiff_nonpos_exists_neg`.
* **Concrete witness and hypothesis-sharpness counterexamples**:
  `PaperLib.Real.tsum_succ_mul_pow_div_geom_eq`,
  `PaperLib.Real.strictMonoOn_tsum_succ_mul_pow_div_geom`,
  `PaperLib.Real.one_lt_tsum_succ_mul_pow_div_geom`,
  `PaperLib.Real.exists_strictAntiOn_tsum_div_of_monotone_div_without_pos`,
  `PaperLib.Real.exists_not_strictMonoOn_tsum_div_of_monotone_div`.
-/

public section

open Filter Set Real
open scoped Topology

namespace PaperLib.Real

/-! ### Denominator positivity, interior absolute convergence, and boundary limits at `0` -/

/-- A convergent real power series `∑' n, b n * t ^ n` evaluated at `t ≥ 0` with nonnegative
coefficients and strictly positive constant term `b 0 > 0` has strictly positive sum. -/
theorem tsum_mul_pow_pos_of_nonneg {b : ℕ → ℝ} {t : ℝ}
    (hb : ∀ n, 0 ≤ b n) (hb₀ : 0 < b 0)
    (hb_sum : Summable (fun n ↦ b n * t ^ n)) (ht : 0 ≤ t) :
    0 < ∑' n, b n * t ^ n :=
  hb_sum.tsum_pos (fun n ↦ mul_nonneg (hb n) (pow_nonneg ht n)) 0 (by simpa using hb₀)

/-- A convergent real power series `∑' n, b n * t ^ n` evaluated at `t ≥ 0` with strictly positive
coefficients `0 < b n` for all `n` has strictly positive sum. -/
theorem tsum_mul_pow_pos_of_pos {b : ℕ → ℝ} {t : ℝ}
    (hb : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ b n * t ^ n)) (ht : 0 ≤ t) :
    0 < ∑' n, b n * t ^ n :=
  tsum_mul_pow_pos_of_nonneg (fun n ↦ (hb n).le) (hb 0) hb_sum ht

/-- If `∑' n, a n * r ^ n` is summable for every `r ∈ (0, R)`, then it is absolutely summable at
every interior point `t ∈ (0, R)`. -/
theorem summable_abs_mul_pow_of_mem_Ioo {a : ℕ → ℝ} {R t : ℝ}
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (ht : t ∈ Set.Ioo 0 R) :
    Summable (fun n ↦ |a n * t ^ n|) := by
  let r := (t + R) / 2
  have htr : t < r := by dsimp [r]; linarith [ht.2]
  have hrR : r < R := by dsimp [r]; linarith [ht.2]
  have hr₀ : 0 < r := ht.1.trans htr
  have hr_mem : r ∈ Set.Ioo 0 R := ⟨hr₀, hrR⟩
  have hlim : Tendsto (fun n ↦ a n * r ^ n) atTop (𝓝 0) :=
    (ha_sum r hr_mem).tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, ‖a n * r ^ n‖ ≤ 1 := by
    filter_upwards [tendsto_norm_zero.comp hlim (Iic_mem_nhds zero_lt_one)] with n hn
    exact hn
  have hq_nonneg : 0 ≤ t / r := div_nonneg ht.1.le hr₀.le
  have hq_lt_one : t / r < 1 := (div_lt_one hr₀).mpr htr
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one) ?_
  filter_upwards [hev] with n hn
  rw [norm_eq_abs, abs_abs]
  rw [norm_eq_abs] at hn
  have hdecomp : a n * t ^ n = (a n * r ^ n) * (t / r) ^ n := by
    rw [div_pow t r, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hr₀.ne')]
  rw [hdecomp, abs_mul, abs_of_nonneg (pow_nonneg hq_nonneg n)]
  exact mul_le_of_le_one_left (pow_nonneg hq_nonneg n) hn

/-- If `R > 0` and `∑' n, a n * t ^ n` converges for every `t ∈ (0, R)`, then the right-hand limit
of `∑' n, a n * t ^ n` as `t → 0⁺` equals `a 0`. -/
theorem tendsto_tsum_mul_pow_nhdsGT_zero {a : ℕ → ℝ} {R : ℝ}
    (hR : 0 < R) (ha_sum : ∀ t ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * t ^ n)) :
    Tendsto (fun t ↦ ∑' n, a n * t ^ n) (𝓝[>] 0) (𝓝 (a 0)) := by
  let r := R / 2
  have hr₀ : 0 < r := half_pos hR
  have hr_mem : r ∈ Set.Ioo 0 R := ⟨hr₀, half_lt_self hR⟩
  have hbound_sum : Summable (fun n ↦ |a n * r ^ n|) :=
    summable_abs_mul_pow_of_mem_Ioo ha_sum hr_mem
  let g : ℕ → ℝ := fun n ↦ if n = 0 then a 0 else 0
  have hg_sum : ∑' n, g n = a 0 := by simp [g]
  rw [← hg_sum]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · cases n with
    | zero =>
      simp [g]
    | succ m =>
      have hcont : Continuous (fun t : ℝ ↦ a (m + 1) * t ^ (m + 1)) := by fun_prop
      have h0 : a (m + 1) * (0 : ℝ) ^ (m + 1) = g (m + 1) := by simp [g]
      rw [← h0]
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht n
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le n),
      abs_of_nonneg (pow_nonneg hr₀.le n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le n) (abs_nonneg (a n))

/-- If `R > 0`, both `∑' n, a n * t ^ n` and `∑' n, b n * t ^ n` converge on `(0, R)`, and
`b 0 ≠ 0`, then the quotient `(∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` tends to `a 0 / b 0`
as `t → 0⁺`. -/
theorem tendsto_tsum_div_nhdsGT_zero {a b : ℕ → ℝ} {R : ℝ}
    (hR : 0 < R) (hb₀ : b 0 ≠ 0)
    (ha_sum : ∀ t ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * t ^ n))
    (hb_sum : ∀ t ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * t ^ n)) :
    Tendsto (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (𝓝[>] 0) (𝓝 (a 0 / b 0)) :=
  (tendsto_tsum_mul_pow_nhdsGT_zero hR ha_sum).div
    (tendsto_tsum_mul_pow_nhdsGT_zero hR hb_sum) hb₀

/-- Specialization of `tendsto_tsum_mul_pow_nhdsGT_zero` to the unit interval `(0, 1)`. -/
theorem tendsto_tsum_mul_pow_nhdsGT_zero_of_Ioo_zero_one {a : ℕ → ℝ}
    (ha_sum : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * t ^ n)) :
    Tendsto (fun t ↦ ∑' n, a n * t ^ n) (𝓝[>] 0) (𝓝 (a 0)) :=
  tendsto_tsum_mul_pow_nhdsGT_zero zero_lt_one ha_sum

/-- Specialization of `tendsto_tsum_div_nhdsGT_zero` to the unit interval `(0, 1)`. -/
theorem tendsto_tsum_div_nhdsGT_zero_of_Ioo_zero_one {a b : ℕ → ℝ}
    (hb₀ : b 0 ≠ 0)
    (ha_sum : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * t ^ n))
    (hb_sum : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * t ^ n)) :
    Tendsto (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (𝓝[>] 0) (𝓝 (a 0 / b 0)) :=
  tendsto_tsum_div_nhdsGT_zero zero_lt_one hb₀ ha_sum hb_sum

/-! ### Antisymmetric double-series pairing identity -/

/-- For real numbers `0 < x < y` and natural indices `j < k`, the cross-power difference
`y ^ k * x ^ j - x ^ k * y ^ j` is strictly positive. -/
theorem pow_mul_pow_sub_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) {j k : ℕ} (hjk : j < k) :
    0 < y ^ k * x ^ j - x ^ k * y ^ j := by
  have hdiv : 1 < y / x := (one_lt_div hx).mpr hxy
  have hpow : (y / x) ^ j < (y / x) ^ k := pow_lt_pow_right₀ hdiv hjk
  have hmul : (y / x) ^ j * (x ^ j * x ^ k) < (y / x) ^ k * (x ^ j * x ^ k) :=
    mul_lt_mul_of_pos_right hpow (by positivity)
  have hx_ne : x ≠ 0 := hx.ne'
  have h1 : (y / x) ^ j * (x ^ j * x ^ k) = x ^ k * y ^ j := by
    rw [div_pow]; field_simp
  have h2 : (y / x) ^ k * (x ^ j * x ^ k) = y ^ k * x ^ j := by
    rw [div_pow]; field_simp
  linarith

private lemma summable_cross_kernel {a b : ℕ → ℝ} {R x y : ℝ}
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hx : x ∈ Set.Ioo 0 R) (hy : y ∈ Set.Ioo 0 R) :
    Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * (y ^ p.1 * x ^ p.2 - x ^ p.1 * y ^ p.2)) ∧
      (∑' p : ℕ × ℕ, a p.1 * b p.2 * (y ^ p.1 * x ^ p.2 - x ^ p.1 * y ^ p.2)) =
        (∑' n, a n * y ^ n) * (∑' n, b n * x ^ n) -
          (∑' n, a n * x ^ n) * (∑' n, b n * y ^ n) := by
  have hax : Summable (fun n ↦ ‖a n * x ^ n‖) := by
    simpa only [norm_eq_abs] using summable_abs_mul_pow_of_mem_Ioo ha_sum hx
  have hay : Summable (fun n ↦ ‖a n * y ^ n‖) := by
    simpa only [norm_eq_abs] using summable_abs_mul_pow_of_mem_Ioo ha_sum hy
  have hbx : Summable (fun n ↦ ‖b n * x ^ n‖) := by
    simpa only [norm_eq_abs] using summable_abs_mul_pow_of_mem_Ioo hb_sum hx
  have hby : Summable (fun n ↦ ‖b n * y ^ n‖) := by
    simpa only [norm_eq_abs] using summable_abs_mul_pow_of_mem_Ioo hb_sum hy
  have h1 : Summable (fun p : ℕ × ℕ ↦ (a p.1 * y ^ p.1) * (b p.2 * x ^ p.2)) :=
    summable_mul_of_summable_norm hay hbx
  have h2 : Summable (fun p : ℕ × ℕ ↦ (a p.1 * x ^ p.1) * (b p.2 * y ^ p.2)) :=
    summable_mul_of_summable_norm hax hby
  have hsub : Summable (fun p : ℕ × ℕ ↦
      (a p.1 * y ^ p.1) * (b p.2 * x ^ p.2) - (a p.1 * x ^ p.1) * (b p.2 * y ^ p.2)) :=
    h1.sub h2
  have hcongr : (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * (y ^ p.1 * x ^ p.2 - x ^ p.1 * y ^ p.2)) =
      fun p : ℕ × ℕ ↦
        (a p.1 * y ^ p.1) * (b p.2 * x ^ p.2) - (a p.1 * x ^ p.1) * (b p.2 * y ^ p.2) := by
    ext p; ring
  refine ⟨hcongr ▸ hsub, ?_⟩
  rw [hcongr, h1.tsum_sub h2, ← tsum_mul_tsum_of_summable_norm hay hbx,
    ← tsum_mul_tsum_of_summable_norm hax hby]

/-- If `∑' n, a n * r ^ n` and `∑' n, b n * r ^ n` converge on `(0, R)`, then for any
`x, y ∈ (0, R)`, the symmetrized bivariate kernel
`(j, k) ↦ (a k * b j - a j * b k) * (y ^ k * x ^ j - x ^ k * y ^ j)` is unconditionally summable
over `ℕ × ℕ`. -/
theorem summable_sub_mul_pow_sub_prod {a b : ℕ → ℝ} {R x y : ℝ}
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hx : x ∈ Set.Ioo 0 R) (hy : y ∈ Set.Ioo 0 R) :
    Summable (fun p : ℕ × ℕ ↦
      (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1)) := by
  let F : ℕ × ℕ → ℝ := fun p ↦ a p.1 * b p.2 * (y ^ p.1 * x ^ p.2 - x ^ p.1 * y ^ p.2)
  have hF : Summable F := (summable_cross_kernel ha_sum hb_sum hx hy).1
  have hF_swap : Summable (fun p : ℕ × ℕ ↦ F (Equiv.prodComm ℕ ℕ p)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
  have hpair : (fun p : ℕ × ℕ ↦
      (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1)) =
      fun p : ℕ × ℕ ↦ F p + F (Equiv.prodComm ℕ ℕ p) := by
    ext ⟨j, k⟩; simp only [F, Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
  exact hpair ▸ hF.add hF_swap

/-- Antisymmetric double-series identity: for `x, y ∈ (0, R)`, the sum over `ℕ × ℕ` of
`(a k * b j - a j * b k) * (y ^ k * x ^ j - x ^ k * y ^ j)` equals
`2 * (A(y) * B(x) - A(x) * B(y))`. -/
theorem tsum_sub_mul_pow_sub_prod_eq_two_mul {a b : ℕ → ℝ} {R x y : ℝ}
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hx : x ∈ Set.Ioo 0 R) (hy : y ∈ Set.Ioo 0 R) :
    (∑' p : ℕ × ℕ,
      (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1)) =
      2 * ((∑' n, a n * y ^ n) * (∑' n, b n * x ^ n) -
        (∑' n, a n * x ^ n) * (∑' n, b n * y ^ n)) := by
  let F : ℕ × ℕ → ℝ := fun p ↦ a p.1 * b p.2 * (y ^ p.1 * x ^ p.2 - x ^ p.1 * y ^ p.2)
  obtain ⟨hF, hF_eq⟩ := summable_cross_kernel ha_sum hb_sum hx hy
  have hF_swap : Summable (fun p : ℕ × ℕ ↦ F (Equiv.prodComm ℕ ℕ p)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
  have hpair : (fun p : ℕ × ℕ ↦
      (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1)) =
      fun p : ℕ × ℕ ↦ F p + F (Equiv.prodComm ℕ ℕ p) := by
    ext ⟨j, k⟩; simp only [F, Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
  rw [hpair, hF.tsum_add hF_swap, (Equiv.prodComm ℕ ℕ).tsum_eq F, hF_eq, two_mul]

private lemma pair_term_nonneg_of_monotone {a b : ℕ → ℝ} {x y : ℝ}
    (hb : ∀ n, 0 < b n) (hmono : Monotone (fun n ↦ a n / b n))
    (hx : 0 < x) (hxy : x < y) (p : ℕ × ℕ) :
    0 ≤ (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1) := by
  have hlt_case {j k : ℕ} (hjk : j < k) :
      0 ≤ (a k * b j - a j * b k) * (y ^ k * x ^ j - x ^ k * y ^ j) := by
    have hrat : a j * b k ≤ a k * b j := (div_le_div_iff₀ (hb j) (hb k)).mp (hmono hjk.le)
    have hpow : 0 < y ^ k * x ^ j - x ^ k * y ^ j := pow_mul_pow_sub_pos hx hxy hjk
    exact mul_nonneg (sub_nonneg.mpr hrat) hpow.le
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · exact hlt_case hlt
  · rw [heq]; ring_nf; exact le_rfl
  · have hsymm : (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1) =
        (a p.1 * b p.2 - a p.2 * b p.1) * (y ^ p.1 * x ^ p.2 - x ^ p.1 * y ^ p.2) := by ring
    rw [hsymm]
    exact hlt_case hgt

/-! ### Biernacki–Krzyż monotonicity theorems and origin bounds -/

/-- **Biernacki–Krzyż monotonicity theorem** (non-strict increasing case): if `0 < b n` for all
`n`, both `∑' n, a n * r ^ n` and `∑' n, b n * r ^ n` converge on `(0, R)`, and `n ↦ a n / b n` is
monotone, then `t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is monotone on `(0, R)`. -/
theorem monotoneOn_tsum_div_of_monotone {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n)) :
    MonotoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hBx : 0 < ∑' n, b n * x ^ n := tsum_mul_pow_pos_of_pos hb (hb_sum x hx) hx.1.le
  have hBy : 0 < ∑' n, b n * y ^ n := tsum_mul_pow_pos_of_pos hb (hb_sum y hy) hy.1.le
  rw [div_le_div_iff₀ hBx hBy]
  have hnonneg : 0 ≤ ∑' p : ℕ × ℕ,
      (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1) :=
    tsum_nonneg (pair_term_nonneg_of_monotone hb hmono hx.1 hlt)
  rw [tsum_sub_mul_pow_sub_prod_eq_two_mul ha_sum hb_sum hx hy] at hnonneg
  linarith

/-- **Biernacki–Krzyż monotonicity theorem** (non-strict decreasing case): if `0 < b n` for all
`n`, both `∑' n, a n * r ^ n` and `∑' n, b n * r ^ n` converge on `(0, R)`, and `n ↦ a n / b n` is
antitone, then `t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is antitone on `(0, R)`. -/
theorem antitoneOn_tsum_div_of_antitone {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n)) :
    AntitoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) := by
  have hneg_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ (-a n) * r ^ n) := by
    intro r hr
    simpa only [neg_mul] using (ha_sum r hr).neg
  have hneg_mono : Monotone (fun n ↦ (-a n) / b n) := by
    intro j k hjk
    simpa only [neg_div, neg_le_neg_iff] using hanti hjk
  have hm := monotoneOn_tsum_div_of_monotone hb hneg_sum hb_sum hneg_mono
  intro x hx y hy hxy
  have hineq := hm hx hy hxy
  simpa only [neg_mul, tsum_neg, neg_div, neg_le_neg_iff] using hineq

/-- **Biernacki–Krzyż strict monotonicity theorem** (strictly increasing case): if `0 < b n` for
all `n`, both `∑' n, a n * r ^ n` and `∑' n, b n * r ^ n` converge on `(0, R)`, `n ↦ a n / b n` is
monotone, and `a j / b j < a k / b k` for some `j < k`, then
`t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is strictly increasing on `(0, R)`. -/
theorem strictMonoOn_tsum_div_of_monotone_exists_lt {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n))
    (hlt : ∃ j k, j < k ∧ a j / b j < a k / b k) :
    StrictMonoOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) := by
  rcases hlt with ⟨j, k, hjk, hjkl⟩
  intro x hx y hy hxy
  have hBx : 0 < ∑' n, b n * x ^ n := tsum_mul_pow_pos_of_pos hb (hb_sum x hx) hx.1.le
  have hBy : 0 < ∑' n, b n * y ^ n := tsum_mul_pow_pos_of_pos hb (hb_sum y hy) hy.1.le
  rw [div_lt_div_iff₀ hBx hBy]
  have hS_sum := summable_sub_mul_pow_sub_prod ha_sum hb_sum hx hy
  have hrat_pos : 0 < a k * b j - a j * b k :=
    sub_pos.mpr ((div_lt_div_iff₀ (hb j) (hb k)).mp hjkl)
  have hpow_pos : 0 < y ^ k * x ^ j - x ^ k * y ^ j := pow_mul_pow_sub_pos hx.1 hxy hjk
  have hpos : 0 < ∑' p : ℕ × ℕ,
      (a p.2 * b p.1 - a p.1 * b p.2) * (y ^ p.2 * x ^ p.1 - x ^ p.2 * y ^ p.1) :=
    hS_sum.tsum_pos (pair_term_nonneg_of_monotone hb hmono hx.1 hxy) (j, k)
      (mul_pos hrat_pos hpow_pos)
  rw [tsum_sub_mul_pow_sub_prod_eq_two_mul ha_sum hb_sum hx hy] at hpos
  linarith

/-- **Biernacki–Krzyż strict monotonicity theorem** (strictly decreasing case): if `0 < b n` for
all `n`, both `∑' n, a n * r ^ n` and `∑' n, b n * r ^ n` converge on `(0, R)`, `n ↦ a n / b n` is
antitone, and `a k / b k < a j / b j` for some `j < k`, then
`t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is strictly decreasing on `(0, R)`. -/
theorem strictAntiOn_tsum_div_of_antitone_exists_gt {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n))
    (hgt : ∃ j k, j < k ∧ a k / b k < a j / b j) :
    StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) := by
  rcases hgt with ⟨j, k, hjk, hjkg⟩
  have hneg_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ (-a n) * r ^ n) := by
    intro r hr
    simpa only [neg_mul] using (ha_sum r hr).neg
  have hneg_mono : Monotone (fun n ↦ (-a n) / b n) := by
    intro m n hmn
    simpa only [neg_div, neg_le_neg_iff] using hanti hmn
  have hneg_lt : ∃ m n, m < n ∧ (-a m) / b m < (-a n) / b n :=
    ⟨j, k, hjk, by simpa only [neg_div, neg_lt_neg_iff] using hjkg⟩
  have hsm := strictMonoOn_tsum_div_of_monotone_exists_lt hb hneg_sum hb_sum hneg_mono hneg_lt
  intro x hx y hy hxy
  have hineq := hsm hx hy hxy
  simpa only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] using hineq

/-- If `0 < b n` for all `n`, both power series converge on `(0, R)`, and `n ↦ a n / b n` is
strictly increasing on `ℕ`, then `t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is strictly
increasing on `(0, R)`. -/
theorem strictMonoOn_tsum_div_of_strictMono {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hstrict : StrictMono (fun n ↦ a n / b n)) :
    StrictMonoOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) :=
  strictMonoOn_tsum_div_of_monotone_exists_lt hb ha_sum hb_sum hstrict.monotone
    ⟨0, 1, Nat.zero_lt_one, hstrict Nat.zero_lt_one⟩

/-- If `0 < b n` for all `n`, both power series converge on `(0, R)`, and `n ↦ a n / b n` is
strictly decreasing on `ℕ`, then `t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is strictly
decreasing on `(0, R)`. -/
theorem strictAntiOn_tsum_div_of_strictAnti {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hstrict : StrictAnti (fun n ↦ a n / b n)) :
    StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) :=
  strictAntiOn_tsum_div_of_antitone_exists_gt hb ha_sum hb_sum hstrict.antitone
    ⟨0, 1, Nat.zero_lt_one, hstrict Nat.zero_lt_one⟩

/-- Specialization of `monotoneOn_tsum_div_of_monotone` to the unit interval `(0, 1)`. -/
theorem monotoneOn_tsum_div_Ioo_zero_one_of_monotone {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n)) :
    MonotoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 1) :=
  monotoneOn_tsum_div_of_monotone hb ha_sum hb_sum hmono

/-- Specialization of `antitoneOn_tsum_div_of_antitone` to the unit interval `(0, 1)`. -/
theorem antitoneOn_tsum_div_Ioo_zero_one_of_antitone {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n)) :
    AntitoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 1) :=
  antitoneOn_tsum_div_of_antitone hb ha_sum hb_sum hanti

/-- Specialization of `strictMonoOn_tsum_div_of_monotone_exists_lt` to `(0, 1)`. -/
theorem strictMonoOn_tsum_div_Ioo_zero_one_of_monotone_exists_lt {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n))
    (hlt : ∃ j k, j < k ∧ a j / b j < a k / b k) :
    StrictMonoOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 1) :=
  strictMonoOn_tsum_div_of_monotone_exists_lt hb ha_sum hb_sum hmono hlt

/-- Specialization of `strictAntiOn_tsum_div_of_antitone_exists_gt` to `(0, 1)`. -/
theorem strictAntiOn_tsum_div_Ioo_zero_one_of_antitone_exists_gt {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n))
    (hgt : ∃ j k, j < k ∧ a k / b k < a j / b j) :
    StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 1) :=
  strictAntiOn_tsum_div_of_antitone_exists_gt hb ha_sum hb_sum hanti hgt

/-- If `0 < b n` for all `n`, `∑' n, b n * r ^ n` converges on `(0, R)`, and `a n = c * b n` for
all `n`, then `(∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) = c` for every `t ∈ (0, R)`. -/
theorem tsum_div_eq_of_ratio_eq_const {a b : ℕ → ℝ} {R c t : ℝ}
    (hb : ∀ n, 0 < b n)
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hc : ∀ n, a n = c * b n) (ht : t ∈ Set.Ioo 0 R) :
    (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) = c := by
  have hBt : 0 < ∑' n, b n * t ^ n := tsum_mul_pow_pos_of_pos hb (hb_sum t ht) ht.1.le
  have hnum : (∑' n, a n * t ^ n) = c * ∑' n, b n * t ^ n := by
    simp_rw [hc, mul_assoc, tsum_mul_left]
  rw [hnum, mul_div_cancel_right₀ c hBt.ne']

/-- Under the hypotheses of `monotoneOn_tsum_div_of_monotone`, the power series quotient satisfies
`a 0 / b 0 ≤ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` for every `t ∈ (0, R)`. -/
theorem div_le_of_monotone_tsum_div {a b : ℕ → ℝ} {R t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n)) (ht : t ∈ Set.Ioo 0 R) :
    a 0 / b 0 ≤ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) := by
  have hR : 0 < R := ht.1.trans ht.2
  have hlim := tendsto_tsum_div_nhdsGT_zero hR (hb 0).ne' ha_sum hb_sum
  have hm := monotoneOn_tsum_div_of_monotone hb ha_sum hb_sum hmono
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
  exact hm ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2.le

/-- Under the hypotheses of `antitoneOn_tsum_div_of_antitone`, the power series quotient satisfies
`(∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) ≤ a 0 / b 0` for every `t ∈ (0, R)`. -/
theorem tsum_div_le_div_of_antitone {a b : ℕ → ℝ} {R t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n)) (ht : t ∈ Set.Ioo 0 R) :
    (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) ≤ a 0 / b 0 := by
  have hR : 0 < R := ht.1.trans ht.2
  have hlim := tendsto_tsum_div_nhdsGT_zero hR (hb 0).ne' ha_sum hb_sum
  have ha := antitoneOn_tsum_div_of_antitone hb ha_sum hb_sum hanti
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
  exact ha ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2.le

/-- Under the hypotheses of `strictMonoOn_tsum_div_of_monotone_exists_lt`, the power series
quotient strictly exceeds its right-hand boundary value `a 0 / b 0` at every `t ∈ (0, R)`. -/
theorem div_gt_of_strictMonoOn_tsum_div {a b : ℕ → ℝ} {R t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n))
    (hlt : ∃ j k, j < k ∧ a j / b j < a k / b k) (ht : t ∈ Set.Ioo 0 R) :
    a 0 / b 0 < (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) := by
  have hs_mem : t / 2 ∈ Set.Ioo 0 R := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
  have hle : a 0 / b 0 ≤ (∑' n, a n * (t / 2) ^ n) / (∑' n, b n * (t / 2) ^ n) :=
    div_le_of_monotone_tsum_div hb ha_sum hb_sum hmono hs_mem
  have hstrict : (∑' n, a n * (t / 2) ^ n) / (∑' n, b n * (t / 2) ^ n) <
      (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) :=
    strictMonoOn_tsum_div_of_monotone_exists_lt hb ha_sum hb_sum hmono hlt
      hs_mem ht (half_lt_self ht.1)
  exact hle.trans_lt hstrict

/-- Under the hypotheses of `strictAntiOn_tsum_div_of_antitone_exists_gt`, the power series
quotient is strictly less than its right-hand boundary value `a 0 / b 0` at every `t ∈ (0, R)`. -/
theorem div_lt_of_strictAntiOn_tsum_div {a b : ℕ → ℝ} {R t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n))
    (hgt : ∃ j k, j < k ∧ a k / b k < a j / b j) (ht : t ∈ Set.Ioo 0 R) :
    (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) < a 0 / b 0 := by
  have hs_mem : t / 2 ∈ Set.Ioo 0 R := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
  have hge : (∑' n, a n * (t / 2) ^ n) / (∑' n, b n * (t / 2) ^ n) ≤ a 0 / b 0 :=
    tsum_div_le_div_of_antitone hb ha_sum hb_sum hanti hs_mem
  have hstrict : (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) <
      (∑' n, a n * (t / 2) ^ n) / (∑' n, b n * (t / 2) ^ n) :=
    strictAntiOn_tsum_div_of_antitone_exists_gt hb ha_sum hb_sum hanti hgt
      hs_mem ht (half_lt_self ht.1)
  exact hstrict.trans_le hge

/-- Specialization of `div_gt_of_strictMonoOn_tsum_div` to `(0, 1)`. -/
theorem div_gt_of_strictMonoOn_tsum_div_Ioo_zero_one {a b : ℕ → ℝ} {t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n))
    (hmono : Monotone (fun n ↦ a n / b n))
    (hlt : ∃ j k, j < k ∧ a j / b j < a k / b k) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    a 0 / b 0 < (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) :=
  div_gt_of_strictMonoOn_tsum_div hb ha_sum hb_sum hmono hlt ht

/-- Specialization of `div_lt_of_strictAntiOn_tsum_div` to `(0, 1)`. -/
theorem div_lt_of_strictAntiOn_tsum_div_Ioo_zero_one {a b : ℕ → ℝ} {t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n))
    (hanti : Antitone (fun n ↦ a n / b n))
    (hgt : ∃ j k, j < k ∧ a k / b k < a j / b j) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) < a 0 / b 0 :=
  div_lt_of_strictAntiOn_tsum_div hb ha_sum hb_sum hanti hgt ht

/-! ### Adjacent ratio-step difference `powerSeriesRatioDiff` and recurrence criteria -/

/-- The adjacent ratio-step difference `d_n = a (n + 1) - (b (n + 1) / b n) * a n` associated to
two real coefficient sequences `a, b : ℕ → ℝ`. When `b n > 0` and `b (n + 1) > 0`, the sign of
`powerSeriesRatioDiff a b n` coincides with the sign of `a (n + 1) / b (n + 1) - a n / b n`. -/
noncomputable def powerSeriesRatioDiff (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  a (n + 1) - (b (n + 1) / b n) * a n

/-- Defining equation for `powerSeriesRatioDiff`. -/
theorem powerSeriesRatioDiff_def (a b : ℕ → ℝ) (n : ℕ) :
    powerSeriesRatioDiff a b n = a (n + 1) - (b (n + 1) / b n) * a n := by
  rfl

@[simp, grind =]
theorem powerSeriesRatioDiff_zero_left (b : ℕ → ℝ) (n : ℕ) :
    powerSeriesRatioDiff 0 b n = 0 := by
  simp [powerSeriesRatioDiff_def]

@[simp, grind =]
theorem powerSeriesRatioDiff_smul_left (c : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    powerSeriesRatioDiff (c • a) b n = c * powerSeriesRatioDiff a b n := by
  simp only [powerSeriesRatioDiff_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem powerSeriesRatioDiff_const_mul (c : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    powerSeriesRatioDiff (fun k ↦ c * a k) b n = c * powerSeriesRatioDiff a b n := by
  simp only [powerSeriesRatioDiff_def]; ring

@[simp, grind =]
theorem powerSeriesRatioDiff_neg_left (a b : ℕ → ℝ) (n : ℕ) :
    powerSeriesRatioDiff (-a) b n = -powerSeriesRatioDiff a b n := by
  simp only [powerSeriesRatioDiff_def, Pi.neg_apply]; ring

@[simp, grind =]
theorem powerSeriesRatioDiff_add_left (a₁ a₂ b : ℕ → ℝ) (n : ℕ) :
    powerSeriesRatioDiff (a₁ + a₂) b n =
      powerSeriesRatioDiff a₁ b n + powerSeriesRatioDiff a₂ b n := by
  simp only [powerSeriesRatioDiff_def, Pi.add_apply]; ring

/-- Algebraic bridge relating the adjacent ratio increment `a (n + 1) / b (n + 1) - a n / b n`
to `powerSeriesRatioDiff a b n / b (n + 1)` whenever `b n ≠ 0` and `b (n + 1) ≠ 0`. -/
theorem div_sub_div_eq_powerSeriesRatioDiff_div (a : ℕ → ℝ) {b : ℕ → ℝ} {n : ℕ}
    (hbn : b n ≠ 0) (hbn1 : b (n + 1) ≠ 0) :
    a (n + 1) / b (n + 1) - a n / b n = powerSeriesRatioDiff a b n / b (n + 1) := by
  rw [powerSeriesRatioDiff_def]
  field_simp

/-- When `0 < b n` and `0 < b (n + 1)`, `a n / b n ≤ a (n + 1) / b (n + 1)` iff
`0 ≤ powerSeriesRatioDiff a b n`. -/
theorem div_le_div_succ_iff_powerSeriesRatioDiff_nonneg {a b : ℕ → ℝ} {n : ℕ}
    (hbn : 0 < b n) (hbn1 : 0 < b (n + 1)) :
    a n / b n ≤ a (n + 1) / b (n + 1) ↔ 0 ≤ powerSeriesRatioDiff a b n := by
  rw [← sub_nonneg, div_sub_div_eq_powerSeriesRatioDiff_div a hbn.ne' hbn1.ne',
    div_nonneg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.2 (not_le.mpr hbn1)),
    fun h ↦ Or.inl ⟨h, hbn1.le⟩⟩

/-- When `0 < b n` and `0 < b (n + 1)`, `a n / b n < a (n + 1) / b (n + 1)` iff
`0 < powerSeriesRatioDiff a b n`. -/
theorem div_lt_div_succ_iff_powerSeriesRatioDiff_pos {a b : ℕ → ℝ} {n : ℕ}
    (hbn : 0 < b n) (hbn1 : 0 < b (n + 1)) :
    a n / b n < a (n + 1) / b (n + 1) ↔ 0 < powerSeriesRatioDiff a b n := by
  rw [← sub_pos, div_sub_div_eq_powerSeriesRatioDiff_div a hbn.ne' hbn1.ne',
    div_pos_iff_of_pos_right hbn1]

/-- When `0 < b n` and `0 < b (n + 1)`, `a (n + 1) / b (n + 1) ≤ a n / b n` iff
`powerSeriesRatioDiff a b n ≤ 0`. -/
theorem div_succ_le_div_iff_powerSeriesRatioDiff_nonpos {a b : ℕ → ℝ} {n : ℕ}
    (hbn : 0 < b n) (hbn1 : 0 < b (n + 1)) :
    a (n + 1) / b (n + 1) ≤ a n / b n ↔ powerSeriesRatioDiff a b n ≤ 0 := by
  rw [← sub_nonpos, div_sub_div_eq_powerSeriesRatioDiff_div a hbn.ne' hbn1.ne',
    div_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.2 (not_le.mpr hbn1)) (fun h2 ↦ h2.1),
    fun h ↦ Or.inr ⟨h, hbn1.le⟩⟩

/-- When `0 < b n` and `0 < b (n + 1)`, `a (n + 1) / b (n + 1) < a n / b n` iff
`powerSeriesRatioDiff a b n < 0`. -/
theorem div_succ_lt_div_iff_powerSeriesRatioDiff_neg {a b : ℕ → ℝ} {n : ℕ}
    (hbn : 0 < b n) (hbn1 : 0 < b (n + 1)) :
    a (n + 1) / b (n + 1) < a n / b n ↔ powerSeriesRatioDiff a b n < 0 := by
  rw [← sub_neg, div_sub_div_eq_powerSeriesRatioDiff_div a hbn.ne' hbn1.ne',
    div_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.2 (not_lt.mpr hbn1.le)) (fun h2 ↦ h2.1),
    fun h ↦ Or.inr ⟨h, hbn1⟩⟩

/-- If `0 < b n` and `0 ≤ powerSeriesRatioDiff a b n` for all `n`, then `n ↦ a n / b n` is
monotone on `ℕ`. -/
theorem monotone_div_of_powerSeriesRatioDiff_nonneg {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hd : ∀ n, 0 ≤ powerSeriesRatioDiff a b n) :
    Monotone (fun n ↦ a n / b n) :=
  monotone_nat_of_le_succ fun n ↦
    (div_le_div_succ_iff_powerSeriesRatioDiff_nonneg (hb n) (hb (n + 1))).mpr (hd n)

/-- If `0 < b n` for all `n` and `0 < powerSeriesRatioDiff a b n` for some `n`, then there exist
indices `j < k` with `a j / b j < a k / b k`. -/
theorem exists_lt_div_of_exists_powerSeriesRatioDiff_pos {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hd_pos : ∃ n, 0 < powerSeriesRatioDiff a b n) :
    ∃ j k, j < k ∧ a j / b j < a k / b k := by
  rcases hd_pos with ⟨n, hn⟩
  exact ⟨n, n + 1, Nat.lt_succ_self n,
    (div_lt_div_succ_iff_powerSeriesRatioDiff_pos (hb n) (hb (n + 1))).mpr hn⟩

/-- If `0 < b n` and `0 < powerSeriesRatioDiff a b n` for all `n`, then `n ↦ a n / b n` is
strictly increasing on `ℕ`. -/
theorem strictMono_div_of_powerSeriesRatioDiff_pos {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hd : ∀ n, 0 < powerSeriesRatioDiff a b n) :
    StrictMono (fun n ↦ a n / b n) :=
  strictMono_nat_of_lt_succ fun n ↦
    (div_lt_div_succ_iff_powerSeriesRatioDiff_pos (hb n) (hb (n + 1))).mpr (hd n)

/-- If `0 < b n` and `powerSeriesRatioDiff a b n ≤ 0` for all `n`, then `n ↦ a n / b n` is
antitone on `ℕ`. -/
theorem antitone_div_of_powerSeriesRatioDiff_nonpos {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hd : ∀ n, powerSeriesRatioDiff a b n ≤ 0) :
    Antitone (fun n ↦ a n / b n) :=
  antitone_nat_of_succ_le fun n ↦
    (div_succ_le_div_iff_powerSeriesRatioDiff_nonpos (hb n) (hb (n + 1))).mpr (hd n)

/-- If `0 < b n` for all `n` and `powerSeriesRatioDiff a b n < 0` for some `n`, then there exist
indices `j < k` with `a k / b k < a j / b j`. -/
theorem exists_gt_div_of_exists_powerSeriesRatioDiff_neg {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hd_neg : ∃ n, powerSeriesRatioDiff a b n < 0) :
    ∃ j k, j < k ∧ a k / b k < a j / b j := by
  rcases hd_neg with ⟨n, hn⟩
  exact ⟨n, n + 1, Nat.lt_succ_self n,
    (div_succ_lt_div_iff_powerSeriesRatioDiff_neg (hb n) (hb (n + 1))).mpr hn⟩

/-- If `0 < b n` and `powerSeriesRatioDiff a b n < 0` for all `n`, then `n ↦ a n / b n` is
strictly decreasing on `ℕ`. -/
theorem strictAnti_div_of_powerSeriesRatioDiff_neg {a b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hd : ∀ n, powerSeriesRatioDiff a b n < 0) :
    StrictAnti (fun n ↦ a n / b n) :=
  strictAnti_nat_of_succ_lt fun n ↦
    (div_succ_lt_div_iff_powerSeriesRatioDiff_neg (hb n) (hb (n + 1))).mpr (hd n)

/-- Step-difference criterion for non-strict monotonicity of a power series quotient on `(0, R)`:
if `0 < b n` and `0 ≤ powerSeriesRatioDiff a b n` for all `n`, then the quotient is monotone on
`(0, R)`. -/
theorem monotoneOn_tsum_div_of_powerSeriesRatioDiff_nonneg {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hd : ∀ n, 0 ≤ powerSeriesRatioDiff a b n) :
    MonotoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) :=
  monotoneOn_tsum_div_of_monotone hb ha_sum hb_sum
    (monotone_div_of_powerSeriesRatioDiff_nonneg hb hd)

/-- Step-difference criterion for non-strict antitonicity of a power series quotient on `(0, R)`:
if `0 < b n` and `powerSeriesRatioDiff a b n ≤ 0` for all `n`, then the quotient is antitone on
`(0, R)`. -/
theorem antitoneOn_tsum_div_of_powerSeriesRatioDiff_nonpos {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hd : ∀ n, powerSeriesRatioDiff a b n ≤ 0) :
    AntitoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) :=
  antitoneOn_tsum_div_of_antitone hb ha_sum hb_sum
    (antitone_div_of_powerSeriesRatioDiff_nonpos hb hd)

/-- Step-difference criterion for strict monotonicity of a power series quotient on `(0, R)`:
if `0 < b n` and `0 ≤ powerSeriesRatioDiff a b n` for all `n`, and `0 < powerSeriesRatioDiff a b n`
for at least one `n`, then the quotient is strictly increasing on `(0, R)`. -/
theorem strictMonoOn_tsum_div_of_powerSeriesRatioDiff_nonneg_exists_pos {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hd : ∀ n, 0 ≤ powerSeriesRatioDiff a b n)
    (hd_pos : ∃ n, 0 < powerSeriesRatioDiff a b n) :
    StrictMonoOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) :=
  strictMonoOn_tsum_div_of_monotone_exists_lt hb ha_sum hb_sum
    (monotone_div_of_powerSeriesRatioDiff_nonneg hb hd)
    (exists_lt_div_of_exists_powerSeriesRatioDiff_pos hb hd_pos)

/-- Step-difference criterion for strict antitonicity of a power series quotient on `(0, R)`:
if `0 < b n` and `powerSeriesRatioDiff a b n ≤ 0` for all `n`, and `powerSeriesRatioDiff a b n < 0`
for at least one `n`, then the quotient is strictly decreasing on `(0, R)`. -/
theorem strictAntiOn_tsum_div_of_powerSeriesRatioDiff_nonpos_exists_neg {a b : ℕ → ℝ} {R : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hd : ∀ n, powerSeriesRatioDiff a b n ≤ 0)
    (hd_neg : ∃ n, powerSeriesRatioDiff a b n < 0) :
    StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo 0 R) :=
  strictAntiOn_tsum_div_of_antitone_exists_gt hb ha_sum hb_sum
    (antitone_div_of_powerSeriesRatioDiff_nonpos hb hd)
    (exists_gt_div_of_exists_powerSeriesRatioDiff_neg hb hd_neg)

/-- Step-difference criterion for strict lower bound against `a 0 / b 0` on `(0, R)`. -/
theorem div_gt_of_powerSeriesRatioDiff_nonneg_exists_pos {a b : ℕ → ℝ} {R t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hd : ∀ n, 0 ≤ powerSeriesRatioDiff a b n)
    (hd_pos : ∃ n, 0 < powerSeriesRatioDiff a b n) (ht : t ∈ Set.Ioo 0 R) :
    a 0 / b 0 < (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) :=
  div_gt_of_strictMonoOn_tsum_div hb ha_sum hb_sum
    (monotone_div_of_powerSeriesRatioDiff_nonneg hb hd)
    (exists_lt_div_of_exists_powerSeriesRatioDiff_pos hb hd_pos) ht

/-- Step-difference criterion for strict upper bound against `a 0 / b 0` on `(0, R)`. -/
theorem div_lt_of_powerSeriesRatioDiff_nonpos_exists_neg {a b : ℕ → ℝ} {R t : ℝ}
    (hb : ∀ n, 0 < b n)
    (ha_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ a n * r ^ n))
    (hb_sum : ∀ r ∈ Set.Ioo 0 R, Summable (fun n ↦ b n * r ^ n))
    (hd : ∀ n, powerSeriesRatioDiff a b n ≤ 0)
    (hd_neg : ∃ n, powerSeriesRatioDiff a b n < 0) (ht : t ∈ Set.Ioo 0 R) :
    (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) < a 0 / b 0 :=
  div_lt_of_strictAntiOn_tsum_div hb ha_sum hb_sum
    (antitone_div_of_powerSeriesRatioDiff_nonpos hb hd)
    (exists_gt_div_of_exists_powerSeriesRatioDiff_neg hb hd_neg) ht

/-! ### Concrete witness and hypothesis-sharpness counterexamples -/

private lemma summable_succ_mul_pow_of_mem_Ioo_zero_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * t ^ n) := by
  have hnorm : ‖t‖ < 1 := by rw [norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have hs := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  refine hs.congr fun n ↦ ?_
  simp [Nat.choose_one_right]

/-- Closed-form evaluation on `(0, 1)` of the concrete Biernacki–Krzyż witness with `a n = n + 1`
and `b n = 1`: `(∑' n, ((n : ℝ) + 1) * t ^ n) / (∑' n, 1 * t ^ n) = (1 - t)⁻¹`. -/
theorem tsum_succ_mul_pow_div_geom_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) * t ^ n) / (∑' n : ℕ, (1 : ℝ) * t ^ n) = (1 - t)⁻¹ := by
  have hnorm : ‖t‖ < 1 := by rw [norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have hnum : (∑' n : ℕ, ((n : ℝ) + 1) * t ^ n) = 1 / (1 - t) ^ 2 := by
    have hts := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    simpa [Nat.choose_one_right] using hts
  have hden : (∑' n : ℕ, (1 : ℝ) * t ^ n) = (1 - t)⁻¹ := by
    simpa only [one_mul] using tsum_geometric_of_lt_one ht.1.le ht.2
  have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  rw [hnum, hden]
  field_simp

/-- Concrete positive witness for the Biernacki–Krzyż strict monotonicity criterion on `(0, 1)`
with `a n = n + 1` and `b n = 1` (`powerSeriesRatioDiff a b n = 1 > 0`). -/
theorem strictMonoOn_tsum_succ_mul_pow_div_geom :
    StrictMonoOn
      (fun t : ℝ ↦ (∑' n : ℕ, ((n : ℝ) + 1) * t ^ n) / (∑' n : ℕ, (1 : ℝ) * t ^ n))
      (Set.Ioo 0 1) := by
  refine strictMonoOn_tsum_div_of_powerSeriesRatioDiff_nonneg_exists_pos
    (fun _ ↦ zero_lt_one)
    (fun _ hr ↦ summable_succ_mul_pow_of_mem_Ioo_zero_one hr)
    (fun _ hr ↦ by simpa only [one_mul] using summable_geometric_of_lt_one hr.1.le hr.2)
    (fun n ↦ ?_) ⟨0, ?_⟩
  · rw [powerSeriesRatioDiff_def]; push_cast; linarith
  · rw [powerSeriesRatioDiff_def]; norm_num

/-- Boundary comparison witness on `(0, 1)` for `a n = n + 1` and `b n = 1`: the quotient strictly
exceeds `a 0 / b 0 = 1` throughout `(0, 1)`. -/
theorem one_lt_tsum_succ_mul_pow_div_geom {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 < (∑' n : ℕ, ((n : ℝ) + 1) * t ^ n) / (∑' n : ℕ, (1 : ℝ) * t ^ n) := by
  have h := div_gt_of_powerSeriesRatioDiff_nonneg_exists_pos
    (a := fun n : ℕ ↦ (n : ℝ) + 1) (b := fun _ : ℕ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one)
    (fun _ hr ↦ summable_succ_mul_pow_of_mem_Ioo_zero_one hr)
    (fun _ hr ↦ by simpa only [one_mul] using summable_geometric_of_lt_one hr.1.le hr.2)
    (fun n ↦ by rw [powerSeriesRatioDiff_def]; push_cast; linarith)
    ⟨0, by rw [powerSeriesRatioDiff_def]; norm_num⟩ ht
  simpa using h

/-- Sharpness of the positivity hypothesis `∀ n, 0 < b n` in the Biernacki–Krzyż theorem: there
exist sequences `a, b : ℕ → ℝ` (`a 0 = 0`, `b 0 = 1`, `a (n + 1) = b (n + 1) = -(2⁻¹) ^ (n + 1)`)
such that `b n ≠ 0` for all `n`, `0 < b 0`, both series converge on `(0, 1 / 2)` with strictly
positive denominator sum `0 < ∑' n, b n * t ^ n`, and `n ↦ a n / b n` is monotone with
`a 0 / b 0 < a 1 / b 1`, yet `t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)` is strictly
decreasing (and hence not monotone) on `(0, 1 / 2)`. -/
theorem exists_strictAntiOn_tsum_div_of_monotone_div_without_pos :
    ∃ a b : ℕ → ℝ,
      (∀ n, b n ≠ 0) ∧
      0 < b 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), Summable (fun n ↦ a n * t ^ n)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), Summable (fun n ↦ b n * t ^ n)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < ∑' n, b n * t ^ n) ∧
      Monotone (fun n ↦ a n / b n) ∧
      (∃ j k, j < k ∧ a j / b j < a k / b k) ∧
      StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n))
        (Set.Ioo (0 : ℝ) (1 / 2)) ∧
      ¬ MonotoneOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n))
        (Set.Ioo (0 : ℝ) (1 / 2)) := by
  let a : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => -((2 : ℝ)⁻¹) ^ (m + 1)
  let b : ℕ → ℝ := fun n ↦ match n with
    | 0 => 1
    | m + 1 => -((2 : ℝ)⁻¹) ^ (m + 1)
  have ha_eval : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      HasSum (fun n ↦ a n * t ^ n) (-t / (2 - t)) := by
    intro t ht
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, a, zero_mul, sub_zero]
    have hq0 : 0 ≤ t / 2 := by linarith [ht.1]
    have hq1 : t / 2 < 1 := by linarith [ht.2]
    have hgeom : HasSum (fun n : ℕ ↦ (-(t / 2)) * (t / 2) ^ n) (-(t / 2) * (1 - t / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (-(t / 2))
    have hterm : (fun i : ℕ ↦ -((2 : ℝ)⁻¹) ^ (i + 1) * t ^ (i + 1)) =
        fun i : ℕ ↦ -(t / 2) * (t / 2) ^ i := by
      ext i; field_simp; ring
    have hrhs : -(t / 2) * (1 - t / 2)⁻¹ = -t / (2 - t) := by
      have h2t : 2 - t ≠ 0 := by linarith [ht.2]
      have h1t : 1 - t / 2 ≠ 0 := by linarith [ht.2]
      field_simp
    rw [hterm, ← hrhs]
    exact hgeom
  have hb_eval : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      HasSum (fun n ↦ b n * t ^ n) ((2 - 2 * t) / (2 - t)) := by
    intro t ht
    have ha_t := ha_eval ht
    rw [← hasSum_nat_add_iff' 1] at ha_t ⊢
    simp only [Finset.sum_range_one, a, b, zero_mul, one_mul, pow_zero, sub_zero] at ha_t ⊢
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have heq : (2 - 2 * t) / (2 - t) - 1 = -t / (2 - t) := by field_simp; ring
    rwa [heq]
  have hQ_eq : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n) = -t / (2 - 2 * t) := by
    intro t ht
    rw [(ha_eval ht).tsum_eq, (hb_eval ht).tsum_eq]
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have h22t : 2 - 2 * t ≠ 0 := by linarith [ht.2]
    field_simp
  have hb_ne : ∀ n, b n ≠ 0 := by
    intro n
    cases n with
    | zero => norm_num [b]
    | succ m =>
      simp only [b, neg_ne_zero]
      positivity
  have hmono_ab : Monotone (fun n ↦ a n / b n) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    cases n with
    | zero =>
      have hne1 : -((2 : ℝ)⁻¹) ^ 1 ≠ 0 := by norm_num
      simp only [a, b, zero_div, div_self hne1, zero_le_one]
    | succ m =>
      simp [a, b]
  have hanti_Q : StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n))
      (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    dsimp only
    rw [hQ_eq hx, hQ_eq hy]
    have hx_den : 0 < 2 - 2 * x := by linarith [hx.2]
    have hy_den : 0 < 2 - 2 * y := by linarith [hy.2]
    rw [div_lt_div_iff₀ hy_den hx_den]
    nlinarith
  refine ⟨a, b, hb_ne, by norm_num [b], fun t ht ↦ (ha_eval ht).summable,
    fun t ht ↦ (hb_eval ht).summable, ?_, hmono_ab, ⟨0, 1, Nat.zero_lt_one, by norm_num [a, b]⟩,
    hanti_Q, ?_⟩
  · intro t ht
    rw [(hb_eval ht).tsum_eq]
    exact div_pos (by linarith [ht.2]) (by linarith [ht.2])
  · intro hmono_Q
    have h1 : (1 / 6 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
    have h2 : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
    have hlt_pt : (1 / 6 : ℝ) < 1 / 3 := by norm_num
    exact not_lt_of_ge (hmono_Q h1 h2 hlt_pt.le) (hanti_Q h1 h2 hlt_pt)

/-- Sharpness of the strict ratio-jump hypothesis `∃ j < k, a j / b j < a k / b k` in
`strictMonoOn_tsum_div_of_monotone_exists_lt`: for `a n = 2` and `b n = 1`, `0 < b n` for all `n`,
both series converge on `(0, 1)`, and `n ↦ a n / b n` is monotone, yet the quotient is constant
(`= 2`) and hence neither strictly increasing nor strictly decreasing on `(0, 1)`. -/
theorem exists_not_strictMonoOn_tsum_div_of_monotone_div :
    ∃ a b : ℕ → ℝ,
      (∀ n, 0 < b n) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * t ^ n)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * t ^ n)) ∧
      Monotone (fun n ↦ a n / b n) ∧
      Antitone (fun n ↦ a n / b n) ∧
      ¬ StrictMonoOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo (0 : ℝ) 1) ∧
      ¬ StrictAntiOn (fun t ↦ (∑' n, a n * t ^ n) / (∑' n, b n * t ^ n)) (Set.Ioo (0 : ℝ) 1) := by
  have hconst : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      (∑' n : ℕ, (2 : ℝ) * t ^ n) / (∑' n : ℕ, (1 : ℝ) * t ^ n) = 2 := fun ht ↦
    tsum_div_eq_of_ratio_eq_const (fun _ ↦ zero_lt_one)
      (fun r hr ↦ by simpa only [one_mul] using summable_geometric_of_lt_one hr.1.le hr.2)
      (fun _ ↦ by ring) ht
  have h1 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt_pt : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  refine ⟨fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ zero_lt_one,
    fun t ht ↦ (summable_geometric_of_lt_one ht.1.le ht.2).mul_left 2,
    fun t ht ↦ by simpa only [one_mul] using summable_geometric_of_lt_one ht.1.le ht.2,
    monotone_const, antitone_const, ?_, ?_⟩
  · intro hsm
    have hineq := hsm h1 h2 hlt_pt
    dsimp only at hineq
    rw [hconst h1, hconst h2] at hineq
    exact lt_irrefl 2 hineq
  · intro hsa
    have hineq := hsa h1 h2 hlt_pt
    dsimp only at hineq
    rw [hconst h1, hconst h2] at hineq
    exact lt_irrefl 2 hineq

end PaperLib.Real
