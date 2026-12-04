/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.SelbergArgument

import PaperLib.NumberTheory.LSeries.SelbergS1Approx

/-!
# Moments of Selberg's Integrated Argument Function `S₁(t)`

This module develops the even-moment theory for shifted Selberg integrated argument functions
`t ↦ Complex.selbergS1 t + a` in `namespace Complex`, including:

1. **Definitions, analytic properties, `l = 0` base case, and explicit growth bound**:
   - `Complex.selbergS1MomentConst`:
     $c(a, l) := \lim_{T \to +\infty} \frac{1}{T} \int_1^T |S_1(t) + a|^{2l}\,dt$;
   - `Complex.selbergS1MomentConst_def`, `Complex.continuousOn_abs_selbergS1_add_pow`,
     `Complex.intervalIntegrable_abs_selbergS1_add_pow`,
     `Complex.monotoneOn_integral_abs_selbergS1_add_pow`,
     `Complex.integral_abs_selbergS1_add_pow_nonneg`, and `Complex.integral_abs_selbergS1_add_zero`;
   - unconditional `l = 0` base case: `Complex.tendsto_avg_integral_abs_selbergS1_add_zero`,
     `Complex.selbergS1MomentConst_zero_eq_one`, and `Complex.isBigO_integral_selbergS1_add_zero`;
   - unconditional Backlund-derived growth bound: `Complex.abs_selbergS1_sub_le_of_ge_ten` and
     `Complex.selbergS1_isBigO_mul_log`;
   - shifted-integral bridge: `Complex.integral_one_backlundS_eq_selbergS1_add` and
     `Complex.integral_abs_integral_one_backlundS_eq`.
2. **Hypothesis-sharpness counterexamples**:
   - `Complex.not_isBigO_integral_selbergS1_zero_alt_coeff`: altering the linear coefficient `1`
     at `l = 0` leaves an error of order `T`, which is not `O(T / log T)`;
   - `Complex.not_isBigO_integral_selbergS1_zero_sub_one_div_id`: the `O(1)` remainder at `l = 0`
     cannot be improved to `O(1 / T)`;
   - `Complex.not_isBigO_integral_sq_sub_linear`: replacing `|S₁(t)|` by a linearly growing
     integrand `t` gives cubic integral growth `(T^3 - 1) / 3`, which is not `c * T + O(T / log T)`.
3. **Selberg's even-moment asymptotic theorem** (A. Selberg, *Contributions to the theory of the
   Riemann zeta-function*, Arch. Math. Naturv. B 48 (1946), 89–155, Theorem 9 / pp. 129–130):
   - `Complex.selberg_s1_even_moment`: for all `a : ℝ` and `l : ℕ`,
     `0 < selbergS1MomentConst a l` and
     `∫ t in 1..T, |selbergS1 t + a| ^ (2 * l) - selbergS1MomentConst a l * T = O(T / log T)`.
4. **Shifted, unshifted, and scaled-limit corollaries** (covering `a = 0` and
   `a = -selbergS1 1`, plus scaled limits):
   - `Complex.selbergS1MomentConst_pos`, `Complex.isBigO_integral_selbergS1_add_sub`,
     `Complex.isLittleO_integral_selbergS1_add_sub`, `Complex.isEquivalent_integral_selbergS1_add`,
     `Complex.tendsto_avg_integral_selbergS1_add`,
     `Complex.tendsto_avg_integral_selbergS1_add_scaled`,
     `Complex.tendsto_avg_integral_selbergS1_add_mul`,
     `Complex.isBigO_integral_selbergS1_sub`, `Complex.isEquivalent_integral_selbergS1`,
     `Complex.tendsto_avg_integral_selbergS1`,
     `Complex.tendsto_avg_integral_selbergS1_scaled`,
     `Complex.tendsto_avg_integral_selbergS1_mul`,
     `Complex.isBigO_integral_selbergS1FromOne_sub`,
     `Complex.isEquivalent_integral_selbergS1FromOne`,
     `Complex.selbergS1MomentConst_neg_selbergS1_one_pos`,
     `Complex.tendsto_avg_integral_selbergS1FromOne`,
     `Complex.tendsto_avg_integral_selbergS1FromOne_scaled`, and
     `Complex.tendsto_avg_integral_selbergS1FromOne_mul`.

## Main declarations

- `Complex.selbergS1MomentConst`, `Complex.selbergS1MomentConst_def`,
  `Complex.continuousOn_abs_selbergS1_add_pow`,
  `Complex.intervalIntegrable_abs_selbergS1_add_pow`,
  `Complex.monotoneOn_integral_abs_selbergS1_add_pow`,
  `Complex.integral_abs_selbergS1_add_pow_nonneg`, `Complex.integral_abs_selbergS1_add_zero`,
  `Complex.tendsto_avg_integral_abs_selbergS1_add_zero`,
  `Complex.selbergS1MomentConst_zero_eq_one`, `Complex.isBigO_integral_selbergS1_add_zero`,
  `Complex.abs_selbergS1_sub_le_of_ge_ten`, `Complex.selbergS1_isBigO_mul_log`,
  `Complex.integral_one_backlundS_eq_selbergS1_add`,
  `Complex.integral_abs_integral_one_backlundS_eq`,
  `Complex.not_isBigO_integral_selbergS1_zero_alt_coeff`,
  `Complex.not_isBigO_integral_selbergS1_zero_sub_one_div_id`,
  `Complex.not_isBigO_integral_sq_sub_linear`
- `Complex.selberg_s1_even_moment`
- `Complex.selbergS1MomentConst_pos`, `Complex.isBigO_integral_selbergS1_add_sub`,
  `Complex.isLittleO_integral_selbergS1_add_sub`, `Complex.isEquivalent_integral_selbergS1_add`,
  `Complex.tendsto_avg_integral_selbergS1_add`,
  `Complex.tendsto_avg_integral_selbergS1_add_scaled`,
  `Complex.tendsto_avg_integral_selbergS1_add_mul`,
  `Complex.isBigO_integral_selbergS1_sub`, `Complex.isEquivalent_integral_selbergS1`,
  `Complex.tendsto_avg_integral_selbergS1`,
  `Complex.tendsto_avg_integral_selbergS1_scaled`,
  `Complex.tendsto_avg_integral_selbergS1_mul`,
  `Complex.isBigO_integral_selbergS1FromOne_sub`,
  `Complex.isEquivalent_integral_selbergS1FromOne`,
  `Complex.selbergS1MomentConst_neg_selbergS1_one_pos`,
  `Complex.tendsto_avg_integral_selbergS1FromOne`,
  `Complex.tendsto_avg_integral_selbergS1FromOne_scaled`,
  `Complex.tendsto_avg_integral_selbergS1FromOne_mul`
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

namespace Complex

/-! ### 1. Under standard Lean axioms definitions, continuity, monotonicity, and `l = 0` base case
-/

/-- Limiting `2l`-th moment constant of `t ↦ selbergS1 t + a`, defined as
`Filter.limUnder Filter.atTop fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) / T`. -/
@[expose] noncomputable def selbergS1MomentConst (a : ℝ) (l : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop fun T : ℝ ↦
    (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) / T

/-- Definitional unfolding of `Complex.selbergS1MomentConst`. -/
theorem selbergS1MomentConst_def (a : ℝ) (l : ℕ) :
    selbergS1MomentConst a l =
      Filter.limUnder Filter.atTop fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) / T :=
  rfl

/-- On `[0, ∞)`, `t ↦ |selbergS1 t + a| ^ (2 * l)` is continuous. -/
theorem continuousOn_abs_selbergS1_add_pow (a : ℝ) (l : ℕ) :
    ContinuousOn (fun t : ℝ ↦ |selbergS1 t + a| ^ (2 * l)) (Set.Ici 0) :=
  ((continuousOn_selbergS1.add continuousOn_const).abs).pow (2 * l)

/-- For all `0 ≤ c` and `0 ≤ d`, `t ↦ |selbergS1 t + a| ^ (2 * l)` is interval-integrable
on `c..d`. -/
theorem intervalIntegrable_abs_selbergS1_add_pow (a : ℝ) (l : ℕ) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IntervalIntegrable (fun t : ℝ ↦ |selbergS1 t + a| ^ (2 * l)) volume c d :=
  ContinuousOn.intervalIntegrable
    ((continuousOn_abs_selbergS1_add_pow a l).mono fun _ hx ↦ (le_min hc hd).trans hx.1)

/-- On `[1, ∞)`, `T ↦ ∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)` is monotone
nondecreasing. -/
theorem monotoneOn_integral_abs_selbergS1_add_pow (a : ℝ) (l : ℕ) :
    MonotoneOn (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h1x := intervalIntegrable_abs_selbergS1_add_pow a l zero_le_one hx0
  have hxy_int := intervalIntegrable_abs_selbergS1_add_pow a l hx0 hy0
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1x hxy_int
  have hnonneg : 0 ≤ ∫ t in x..y, |selbergS1 t + a| ^ (2 * l) :=
    intervalIntegral.integral_nonneg hxy fun _ _ ↦ pow_nonneg (abs_nonneg _) _
  linarith

/-- For `1 ≤ T`, `0 ≤ ∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)`. -/
theorem integral_abs_selbergS1_add_pow_nonneg {T : ℝ} (hT : 1 ≤ T) (a : ℝ) (l : ℕ) :
    0 ≤ ∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l) :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ pow_nonneg (abs_nonneg _) _

/-- Exact evaluation for `l = 0`: `∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * 0) = T - 1`. -/
theorem integral_abs_selbergS1_add_zero (a : ℝ) (T : ℝ) :
    ∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * 0) = T - 1 := by
  simp only [Nat.mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Unconditional `l = 0` limiting average:
`(∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * 0)) / T → 1` as `T → +∞`. -/
theorem tendsto_avg_integral_abs_selbergS1_add_zero (a : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * 0)) / T)
      Filter.atTop (𝓝 1) := by
  have hlim : Filter.Tendsto (fun T : ℝ ↦ 1 - 1 / T) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero, id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [integral_abs_selbergS1_add_zero, sub_div, div_self hT.ne']

/-- Exact evaluation at `l = 0`: `selbergS1MomentConst a 0 = 1`. -/
@[simp]
theorem selbergS1MomentConst_zero_eq_one (a : ℝ) :
    selbergS1MomentConst a 0 = 1 := by
  rw [selbergS1MomentConst_def]
  exact (tendsto_avg_integral_abs_selbergS1_add_zero a).limUnder_eq

/-- Unconditional `l = 0` big-`O` remainder bound:
`(∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * 0)) - selbergS1MomentConst a 0 * T = O(T / log T)`
as `T → +∞`. -/
theorem isBigO_integral_selbergS1_add_zero (a : ℝ) :
    (fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * 0)) -
          selbergS1MomentConst a 0 * T)
      =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hT)
  have hlog_le : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
  have hone_le : 1 ≤ T / Real.log T := (one_le_div hlog_pos).mpr hlog_le
  rw [integral_abs_selbergS1_add_zero, selbergS1MomentConst_zero_eq_one, one_mul,
    show (T - 1) - T = (-1 : ℝ) by ring, Real.norm_eq_abs, abs_neg, abs_one,
    one_mul, Real.norm_of_nonneg (div_pos hT_pos hlog_pos).le]
  exact hone_le

/-! ### 2. Growth bound for `selbergS1` and shifted-integral bridge (standard axioms) -/

private lemma ae_avoid_zetaZeroVal_im :
    ∀ᵐ u : ℝ ∂volume, ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ u := by
  have hU : (Set.univ : Set ZetaZeroIdx).Countable := by
    have hunion : (Set.univ : Set ZetaZeroIdx) =
        ⋃ n : ℕ, {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge |(zetaZeroVal i).im|
      exact ⟨n, neg_le_of_abs_le hn, (le_abs_self _).trans hn⟩
    rw [hunion]
    exact Set.countable_iUnion fun n ↦ (finite_zetaZeroIdx_im_mem_Icc (-(n : ℝ)) n).countable
  have hZ_null : volume ((fun i : ZetaZeroIdx ↦ (zetaZeroVal i).im) '' Set.univ) = 0 :=
    (hU.image _).measure_zero volume
  rw [ae_iff]
  convert hZ_null using 2
  ext u
  simp

/-- Explicit unconditional growth bound for increments of `Complex.selbergS1` above `10`:
for all `10 ≤ t`, `|selbergS1 t - selbergS1 10| ≤ (t - 10) * (5 * Real.log t + 23)`. -/
theorem abs_selbergS1_sub_le_of_ge_ten {t : ℝ} (ht : 10 ≤ t) :
    |selbergS1 t - selbergS1 10| ≤ (t - 10) * (5 * Real.log t + 23) := by
  have h10 : (0 : ℝ) ≤ 10 := by norm_num
  have ht0 : 0 ≤ t := by linarith
  rw [selbergS1_sub_selbergS1 h10 ht0]
  have hint_S : IntervalIntegrable backlundS volume 10 t := intervalIntegrable_backlundS h10 ht0
  have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |backlundS u|) volume 10 t := hint_S.norm
  have hle_abs : |∫ u in (10 : ℝ)..t, backlundS u| ≤ ∫ u in (10 : ℝ)..t, |backlundS u| :=
    intervalIntegral.abs_integral_le_integral_abs ht
  have hae_bd :
      ∀ᵐ u : ℝ ∂volume.restrict (Set.Icc 10 t), |backlundS u| ≤ 5 * Real.log t + 23 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ae_avoid_zetaZeroVal_im] with u hu havoid
    have hlog_le : Real.log u ≤ Real.log t := Real.log_le_log (by linarith [hu.1]) hu.2
    linarith [abs_backlundS_le_of_ge_ten hu.1 havoid]
  have hint_mono :
      ∫ u in (10 : ℝ)..t, |backlundS u| ≤ ∫ _ in (10 : ℝ)..t, (5 * Real.log t + 23) :=
    intervalIntegral.integral_mono_ae_restrict ht hint_abs intervalIntegrable_const hae_bd
  have hconst_int :
      ∫ _ in (10 : ℝ)..t, (5 * Real.log t + 23) = (t - 10) * (5 * Real.log t + 23) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  exact hle_abs.trans (hint_mono.trans_eq hconst_int)

/-- Unconditional big-`O` growth bound `selbergS1 =O[Filter.atTop] fun t : ℝ ↦ t * Real.log t`. -/
theorem selbergS1_isBigO_mul_log :
    selbergS1 =O[Filter.atTop] fun t : ℝ ↦ t * Real.log t := by
  refine Asymptotics.IsBigO.of_bound (28 + |selbergS1 10|) ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with t ht
  have hlog10 : 1 ≤ Real.log 10 := by
    have hexp : Real.exp 1 ≤ 10 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlogt : 1 ≤ Real.log t := hlog10.trans (Real.log_le_log (by norm_num) ht)
  have ht_pos : 0 < t := by linarith
  have hprod_ge : 1 ≤ t * Real.log t := by nlinarith
  have hsub := abs_selbergS1_sub_le_of_ge_ten ht
  have htri : |selbergS1 t| ≤ |selbergS1 t - selbergS1 10| + |selbergS1 10| := by
    simpa only [sub_add_cancel] using abs_add_le (selbergS1 t - selbergS1 10) (selbergS1 10)
  have hmul : (t - 10) * (5 * Real.log t + 23) ≤ t * (28 * Real.log t) := by
    have h1 : 5 * Real.log t + 23 ≤ 28 * Real.log t := by linarith
    have h2 : t - 10 ≤ t := by linarith
    have hnn : 0 ≤ 5 * Real.log t + 23 := by linarith
    calc (t - 10) * (5 * Real.log t + 23)
        ≤ t * (5 * Real.log t + 23) := mul_le_mul_of_nonneg_right h2 hnn
      _ ≤ t * (28 * Real.log t) := mul_le_mul_of_nonneg_left h1 ht_pos.le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg ht_pos.le (zero_le_one.trans hlogt))]
  calc |selbergS1 t|
      ≤ |selbergS1 t - selbergS1 10| + |selbergS1 10| := htri
    _ ≤ (t - 10) * (5 * Real.log t + 23) + |selbergS1 10| := by linarith
    _ ≤ t * (28 * Real.log t) + |selbergS1 10| * (t * Real.log t) := by
        nlinarith [abs_nonneg (selbergS1 10)]
    _ = (28 + |selbergS1 10|) * (t * Real.log t) := by ring

/-- For `0 ≤ t`, the shifted integral `∫ u in (1 : ℝ)..t, backlundS u` equals
`selbergS1 t + (-selbergS1 1)`. -/
theorem integral_one_backlundS_eq_selbergS1_add {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (1 : ℝ)..t, backlundS u) = selbergS1 t + (-selbergS1 1) := by
  rw [← selbergS1_sub_selbergS1 zero_le_one ht, sub_eq_add_neg]

/-- For `1 ≤ T` and `l : ℕ`,
`∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l) =
∫ t in (1 : ℝ)..T, |selbergS1 t + (-selbergS1 1)| ^ (2 * l)`. -/
theorem integral_abs_integral_one_backlundS_eq {T : ℝ} (hT : 1 ≤ T) (l : ℕ) :
    (∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l)) =
      ∫ t in (1 : ℝ)..T, |selbergS1 t + (-selbergS1 1)| ^ (2 * l) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  rw [integral_one_backlundS_eq_selbergS1_add (zero_le_one.trans ht.1)]

/-! ### 3. Hypothesis-sharpness counterexamples (standard axioms) -/

private lemma isLittleO_div_log_id :
    (fun T : ℝ ↦ T / Real.log T) =o[Filter.atTop] (id : ℝ → ℝ) := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT hid
    exact (hT.ne' hid).elim
  · have hinv : Filter.Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [id_eq]
    field_simp [hT.ne']

/-- Hypothesis-sharpness counterexample (leading constant `1` at `l = 0` is sharp):
for any `c ≠ 1`, `(∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * 0)) - c * T` is not
`O(T / Real.log T)` as `T → +∞`. -/
theorem not_isBigO_integral_selbergS1_zero_alt_coeff {c : ℝ} (hc : c ≠ 1) :
    ¬ (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * 0)) - c * T)
        =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
  intro hbig
  have hlo :
      (fun T : ℝ ↦ (1 - c) * T - 1) =o[Filter.atTop] (id : ℝ → ℝ) := by
    refine (hbig.trans_isLittleO isLittleO_div_log_id).congr' ?_ EventuallyEq.rfl
    filter_upwards with T
    have hint : ∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * 0) = T - 1 := by
      simpa only [add_zero] using integral_abs_selbergS1_add_zero 0 T
    rw [hint]
    ring
  have hdiv_zero :
      Filter.Tendsto (fun T : ℝ ↦ ((1 - c) * T - 1) / T) Filter.atTop (𝓝 0) :=
    hlo.tendsto_div_nhds_zero
  have hdiv_lim :
      Filter.Tendsto (fun T : ℝ ↦ ((1 - c) * T - 1) / T) Filter.atTop (𝓝 (1 - c)) := by
    have hsub : Filter.Tendsto (fun T : ℝ ↦ (1 - c) - 1 / T) Filter.atTop (𝓝 (1 - c)) := by
      simpa only [sub_zero, id_eq] using
        (tendsto_const_nhds (x := 1 - c)).sub (tendsto_const_nhds.div_atTop tendsto_id)
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [sub_div, mul_div_cancel_right₀ _ hT.ne']
  exact hc (sub_eq_zero.mp (tendsto_nhds_unique hdiv_lim hdiv_zero)).symm

/-- Hypothesis-sharpness counterexample (error scale `T / Real.log T` cannot be replaced by
`1 / T` even at `l = 0`):
`(∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * 0)) - 1 * T` is not `O(1 / T)` as `T → +∞`. -/
theorem not_isBigO_integral_selbergS1_zero_sub_one_div_id :
    ¬ (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * 0)) - 1 * T)
        =O[Filter.atTop] fun T : ℝ ↦ 1 / T := by
  intro hbig
  have hlo : (fun _ : ℝ ↦ (-1 : ℝ)) =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hinv : (fun T : ℝ ↦ 1 / T) =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine Asymptotics.isLittleO_of_tendsto (fun _ h ↦ (one_ne_zero h).elim) ?_
      simpa only [div_one, id_eq] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    refine (hbig.trans_isLittleO hinv).congr' ?_ EventuallyEq.rfl
    filter_upwards with T
    have hint : ∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * 0) = T - 1 := by
      simpa only [add_zero] using integral_abs_selbergS1_add_zero 0 T
    rw [hint]
    ring
  have htend0 : Filter.Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) Filter.atTop (𝓝 0) := by
    simpa only [div_one] using hlo.tendsto_div_nhds_zero
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  exact hne (tendsto_nhds_unique tendsto_const_nhds htend0)

/-- Hypothesis-sharpness counterexample (integrand growth matters: replacing `|S₁(t)|` by `t`
destroys linear-in-`T` asymptotics): for every `c : ℝ`, `(∫ t in (1 : ℝ)..T, t ^ 2) - c * T`
is not `O(T / Real.log T)` as `T → +∞`. -/
theorem not_isBigO_integral_sq_sub_linear (c : ℝ) :
    ¬ (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, t ^ 2) - c * T)
        =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
  intro hbig
  have hlo :
      (fun T : ℝ ↦ (T ^ 3 - 1) / 3 - c * T) =o[Filter.atTop] (id : ℝ → ℝ) := by
    refine (hbig.trans_isLittleO isLittleO_div_log_id).congr' ?_ EventuallyEq.rfl
    filter_upwards with T
    rw [integral_pow]
    norm_num
  have htend0 :
      Filter.Tendsto (fun T : ℝ ↦ ((T ^ 3 - 1) / 3 - c * T) / T) Filter.atTop (𝓝 0) :=
    hlo.tendsto_div_nhds_zero
  have htop :
      Filter.Tendsto (fun T : ℝ ↦ ((T ^ 3 - 1) / 3 - c * T) / T) Filter.atTop Filter.atTop := by
    have hsq : Filter.Tendsto (fun T : ℝ ↦ T ^ 2 / 3 - c - 1 / (3 * T))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun T : ℝ ↦ T ^ 2 / 3 - c) Filter.atTop Filter.atTop :=
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const
          (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
      have h2 : Filter.Tendsto (fun T : ℝ ↦ -(1 / (3 * T))) Filter.atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
        simpa only [neg_zero, id_eq] using h.neg
      simpa only [sub_eq_add_neg] using h1.atTop_add h2
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hT.ne']
    ring
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 htend0

/-! ### 4. Selberg's even-moment asymptotic theorem (Selberg 1946) -/

private lemma exists_two_pow_Ico_of_one_le {X : ℝ} (hX : 1 ≤ X) :
    ∃ K : ℕ, (2 : ℝ) ^ K ≤ X ∧ X < (2 : ℝ) ^ (K + 1) := by
  classical
  have hlt_pow : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast
      linarith
  have hex : ∃ m : ℕ, X < (2 : ℝ) ^ m :=
    ⟨⌊X⌋₊ + 1, (Nat.lt_floor_add_one X).trans (by simpa using hlt_pow (⌊X⌋₊ + 1))⟩
  let m : ℕ := Nat.find hex
  have hm : X < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm; linarith
  refine ⟨m - 1, not_lt.mp (Nat.find_min hex (Nat.sub_one_lt hm_ne)), ?_⟩
  rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)]

private lemma two_mul_add_eight_le_eight_mul_two_pow (m : ℕ) :
    2 * (m : ℝ) + 8 ≤ 8 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]; push_cast
    linarith

/-- **Selberg's even-moment asymptotic theorem for `S₁(t)`** (A. Selberg,
*Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B 48 (1946),
89–155, pp. 129–130): for every shift `a : ℝ` and moment index `l : ℕ`, the limiting moment
constant `Complex.selbergS1MomentConst a l` is strictly positive and
$$\int_1^T \lvert S_1(t) + a \rvert^{2l}\,dt - c(a, l)\,T
  = O\!\left(\frac{T}{\log T}\right) \qquad (T \to +\infty).$$ -/
theorem selberg_s1_even_moment (a : ℝ) (l : ℕ) :
    0 < selbergS1MomentConst a l ∧
      (fun T : ℝ ↦
          (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) -
            selbergS1MomentConst a l * T)
        =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨by rw [selbergS1MomentConst_zero_eq_one]; exact zero_lt_one,
      isBigO_integral_selbergS1_add_zero a⟩
  · obtain ⟨M_inf, C_dyad, hM_pos, hC_dyad, hdyad⟩ :=
      PaperLib.LSeries.exists_dyadic_selbergS1_even_moment a hl
    let f : ℝ → ℝ := fun t ↦ |selbergS1 t + a| ^ (2 * l)
    let I_200 : ℝ := ∫ t in (1 : ℝ)..200, f t
    have hI_200_nn : 0 ≤ I_200 := integral_abs_selbergS1_add_pow_nonneg (by norm_num) a l
    let C_tot : ℝ := I_200 + 200 * M_inf + 10 * C_dyad
    have hbig_M : (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, f t) - M_inf * T)
        =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
      refine Asymptotics.IsBigO.of_bound C_tot ?_
      filter_upwards [eventually_ge_atTop (200 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hexp1 : Real.exp 1 ≤ 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hlog100_ge1 : 1 ≤ Real.log 100 :=
        (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hexp1)
      have hlogT_ge1 : 1 ≤ Real.log T :=
        hlog100_ge1.trans (Real.log_le_log (by norm_num) (by linarith))
      have hlogT_pos : 0 < Real.log T := by linarith
      have hlogT_le_T : Real.log T ≤ T :=
        (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
      have hone_le_div : 1 ≤ T / Real.log T := (one_le_div hlogT_pos).mpr hlogT_le_T
      obtain ⟨K, h2K_le, h2K_gt⟩ :=
        exists_two_pow_Ico_of_one_le (X := T / 100) (by linarith)
      set U₀ : ℝ := T / (2 : ℝ) ^ K
      have h2K_pos : 0 < (2 : ℝ) ^ K := by positivity
      have hU0_mul : U₀ * (2 : ℝ) ^ K = T := div_mul_cancel₀ T h2K_pos.ne'
      have hU0_ge100 : 100 ≤ U₀ := by
        dsimp [U₀]
        rw [le_div_iff₀ h2K_pos]
        linarith
      have hU0_le200 : U₀ ≤ 200 := by
        dsimp [U₀]
        rw [div_le_iff₀ h2K_pos]
        rw [pow_succ] at h2K_gt
        linarith
      have hint_decomp : ∀ n : ℕ,
          (∫ t in (1 : ℝ)..(U₀ * (2 : ℝ) ^ n), f t) =
            (∫ t in (1 : ℝ)..U₀, f t) +
              ∑ k ∈ Finset.range n,
                ∫ t in (U₀ * (2 : ℝ) ^ k)..(2 * (U₀ * (2 : ℝ) ^ k)), f t := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ← ih, pow_succ, ← mul_assoc,
            show U₀ * (2 : ℝ) ^ k * 2 = 2 * (U₀ * (2 : ℝ) ^ k) by ring]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_abs_selbergS1_add_pow a l zero_le_one (by positivity))
            (intervalIntegrable_abs_selbergS1_add_pow a l (by positivity) (by positivity))).symm
      have hgeom_id : ∀ n : ℕ,
          U₀ + ∑ k ∈ Finset.range n, U₀ * (2 : ℝ) ^ k = U₀ * (2 : ℝ) ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring
      have hlin_decomp : M_inf * T =
          M_inf * U₀ + ∑ k ∈ Finset.range K, M_inf * (U₀ * (2 : ℝ) ^ k) := by
        rw [← hU0_mul, ← hgeom_id K, mul_add, Finset.mul_sum]
      have hdiff_eq : (∫ t in (1 : ℝ)..T, f t) - M_inf * T =
          ((∫ t in (1 : ℝ)..U₀, f t) - M_inf * U₀) +
            ∑ k ∈ Finset.range K,
              ((∫ t in (U₀ * (2 : ℝ) ^ k)..(2 * (U₀ * (2 : ℝ) ^ k)), f t) -
                M_inf * (U₀ * (2 : ℝ) ^ k)) := by
        conv_lhs => rw [← hU0_mul, hint_decomp K, hU0_mul, hlin_decomp]
        rw [Finset.sum_sub_distrib]
        ring
      have hbase_bd : |(∫ t in (1 : ℝ)..U₀, f t) - M_inf * U₀| ≤
          (I_200 + 200 * M_inf) * (T / Real.log T) := by
        have hi_nn : 0 ≤ ∫ t in (1 : ℝ)..U₀, f t :=
          integral_abs_selbergS1_add_pow_nonneg (by linarith) a l
        have hi_hi : (∫ t in (1 : ℝ)..U₀, f t) ≤ I_200 :=
          monotoneOn_integral_abs_selbergS1_add_pow a l
            (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num)) hU0_le200
        have habs_le : |(∫ t in (1 : ℝ)..U₀, f t) - M_inf * U₀| ≤ I_200 + 200 * M_inf := by
          rw [abs_le]
          exact ⟨by nlinarith [hM_pos], by nlinarith [hM_pos]⟩
        exact habs_le.trans (le_mul_of_one_le_right (by positivity) hone_le_div)
      let g : ℕ → ℝ := fun k ↦
        C_dyad * (U₀ * (2 : ℝ) ^ k) / Real.log (U₀ * (2 : ℝ) ^ k)
      have hsum_dyad_le : ∑ k ∈ Finset.range K,
          |(∫ t in (U₀ * (2 : ℝ) ^ k)..(2 * (U₀ * (2 : ℝ) ^ k)), f t) -
            M_inf * (U₀ * (2 : ℝ) ^ k)| ≤
          ∑ k ∈ Finset.range K, g k :=
        Finset.sum_le_sum fun k _ ↦ by
          have hk_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          exact hdyad (U₀ * (2 : ℝ) ^ k) (by nlinarith)
      have hlow_bd : ∑ k ∈ Finset.range (K / 2), g k ≤
          8 * C_dyad * (T / Real.log T) := by
        have hterm_low : ∀ k ∈ Finset.range (K / 2), g k ≤ C_dyad * (U₀ * (2 : ℝ) ^ k) :=
          fun k _ ↦ by
            dsimp [g]
            have hk_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have hlog_ge1 : 1 ≤ Real.log (U₀ * (2 : ℝ) ^ k) :=
              hlog100_ge1.trans (Real.log_le_log (by norm_num) (by nlinarith))
            exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog_ge1).trans_eq
              (div_one _)
        have hsum_low1 : ∑ k ∈ Finset.range (K / 2), g k ≤
            C_dyad * (U₀ * (2 : ℝ) ^ (K / 2)) := by
          calc ∑ k ∈ Finset.range (K / 2), g k
              ≤ ∑ k ∈ Finset.range (K / 2), C_dyad * (U₀ * (2 : ℝ) ^ k) :=
                Finset.sum_le_sum hterm_low
            _ = C_dyad * ∑ k ∈ Finset.range (K / 2), U₀ * (2 : ℝ) ^ k :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C_dyad * (U₀ * (2 : ℝ) ^ (K / 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ hC_dyad.le
                linarith [hgeom_id (K / 2)]
        set m : ℕ := K - K / 2
        have hm_add : K / 2 + m = K := by omega
        have hK_le_2m : (K : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show K ≤ 2 * m by omega)
        have hT_pow8 : T ≤ (2 : ℝ) ^ (K + 8) := by
          rw [← hU0_mul, add_comm K 8, pow_add]
          have : U₀ ≤ (2 : ℝ) ^ 8 := hU0_le200.trans (by norm_num)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hlog2_le1 : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
        have hlogT_le_m : Real.log T ≤ 8 * (2 : ℝ) ^ m := by
          have h1 : Real.log T ≤ ((K + 8 : ℕ) : ℝ) * Real.log 2 :=
            (Real.log_le_log hT_pos hT_pow8).trans_eq (Real.log_pow 2 (K + 8))
          have h2 : ((K + 8 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (m : ℝ) + 8 := by
            push_cast at h1 ⊢
            nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
          exact (h1.trans h2).trans (two_mul_add_eight_le_eight_mul_two_pow m)
        have hprod_le : (U₀ * (2 : ℝ) ^ (K / 2)) * Real.log T ≤ 8 * T := by
          calc (U₀ * (2 : ℝ) ^ (K / 2)) * Real.log T
              ≤ (U₀ * (2 : ℝ) ^ (K / 2)) * (8 * (2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left hlogT_le_m (by positivity)
            _ = 8 * (U₀ * ((2 : ℝ) ^ (K / 2) * (2 : ℝ) ^ m)) := by ring
            _ = 8 * T := by rw [← pow_add, hm_add, hU0_mul]
        have hdiv_le : U₀ * (2 : ℝ) ^ (K / 2) ≤ 8 * (T / Real.log T) := by
          rw [← mul_div_assoc, le_div_iff₀ hlogT_pos]
          exact hprod_le
        exact hsum_low1.trans ((mul_le_mul_of_nonneg_left hdiv_le hC_dyad.le).trans_eq (by ring))
      have hhigh_bd : ∑ k ∈ Finset.Ico (K / 2) K, g k ≤
          2 * C_dyad * (T / Real.log T) := by
        have hterm_hi : ∀ k ∈ Finset.Ico (K / 2) K,
            g k ≤ (2 * C_dyad / Real.log T) * (U₀ * (2 : ℝ) ^ k) := fun k hk ↦ by
          have hk_lo : K / 2 ≤ k := (Finset.mem_Ico.mp hk).1
          have hK_le : K ≤ 2 * k + 1 := by omega
          have hpow_le : (2 : ℝ) ^ K ≤ 2 * ((2 : ℝ) ^ k) ^ 2 := by
            calc (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) hK_le
              _ = (2 : ℝ) ^ (2 * k) * 2 := pow_succ _ _
              _ = 2 * ((2 : ℝ) ^ k) ^ 2 := by rw [pow_mul', mul_comm]
          have hT_le_sq : T ≤ (U₀ * (2 : ℝ) ^ k) ^ 2 := by
            calc T = U₀ * (2 : ℝ) ^ K := hU0_mul.symm
              _ ≤ U₀ * (2 * ((2 : ℝ) ^ k) ^ 2) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = (2 * U₀) * ((2 : ℝ) ^ k) ^ 2 := by ring
              _ ≤ U₀ ^ 2 * ((2 : ℝ) ^ k) ^ 2 :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
              _ = (U₀ * (2 : ℝ) ^ k) ^ 2 := (mul_pow _ _ 2).symm
          have hlog_sq : Real.log T ≤ 2 * Real.log (U₀ * (2 : ℝ) ^ k) :=
            (Real.log_le_log hT_pos hT_le_sq).trans_eq
              (by rw [Real.log_pow]; push_cast; rfl)
          have hlogUk_pos : 0 < Real.log (U₀ * (2 : ℝ) ^ k) := by linarith
          dsimp [g]
          calc C_dyad * (U₀ * (2 : ℝ) ^ k) / Real.log (U₀ * (2 : ℝ) ^ k)
              ≤ C_dyad * (U₀ * (2 : ℝ) ^ k) / (Real.log T / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ = (2 * C_dyad / Real.log T) * (U₀ * (2 : ℝ) ^ k) := by
                rw [div_div_eq_mul_div]; ring
        have hsub_Ico : Finset.Ico (K / 2) K ⊆ Finset.range K :=
          fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        calc ∑ k ∈ Finset.Ico (K / 2) K, g k
            ≤ ∑ k ∈ Finset.Ico (K / 2) K,
                (2 * C_dyad / Real.log T) * (U₀ * (2 : ℝ) ^ k) := Finset.sum_le_sum hterm_hi
          _ ≤ ∑ k ∈ Finset.range K,
                (2 * C_dyad / Real.log T) * (U₀ * (2 : ℝ) ^ k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ ↦ by positivity
          _ = (2 * C_dyad / Real.log T) * ∑ k ∈ Finset.range K, U₀ * (2 : ℝ) ^ k :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * C_dyad / Real.log T) * T := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [hgeom_id K, hU0_mul]
          _ = 2 * C_dyad * (T / Real.log T) := by ring
      have hsplit_K := (Finset.sum_range_add_sum_Ico g (Nat.div_le_self K 2)).symm
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos hT_pos hlogT_pos).le, hdiff_eq]
      calc |((∫ t in (1 : ℝ)..U₀, f t) - M_inf * U₀) + ∑ k ∈ Finset.range K, _|
          ≤ |(∫ t in (1 : ℝ)..U₀, f t) - M_inf * U₀| +
              ∑ k ∈ Finset.range K,
                |(∫ t in (U₀ * (2 : ℝ) ^ k)..(2 * (U₀ * (2 : ℝ) ^ k)), f t) -
                  M_inf * (U₀ * (2 : ℝ) ^ k)| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (I_200 + 200 * M_inf) * (T / Real.log T) +
              (8 * C_dyad * (T / Real.log T) + 2 * C_dyad * (T / Real.log T)) :=
            add_le_add hbase_bd
              (hsum_dyad_le.trans (hsplit_K.le.trans (add_le_add hlow_bd hhigh_bd)))
        _ = C_tot * (T / Real.log T) := by dsimp [C_tot]; ring
    have hlo : (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, f t) - M_inf * T)
        =o[Filter.atTop] (id : ℝ → ℝ) :=
      hbig_M.trans_isLittleO isLittleO_div_log_id
    have hdiv0 : Filter.Tendsto
        (fun T : ℝ ↦ ((∫ t in (1 : ℝ)..T, f t) - M_inf * T) / T)
        Filter.atTop (𝓝 0) :=
      hlo.tendsto_div_nhds_zero
    have hlim_M : Filter.Tendsto
        (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, f t) / T)
        Filter.atTop (𝓝 M_inf) := by
      have hadd := hdiv0.add (tendsto_const_nhds (x := M_inf))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT0
      rw [sub_div, mul_div_cancel_right₀ M_inf hT0.ne', sub_add_cancel]
    have hconst_eq : selbergS1MomentConst a l = M_inf := by
      rw [selbergS1MomentConst_def]
      exact hlim_M.limUnder_eq
    rw [hconst_eq]
    exact ⟨hM_pos, hbig_M⟩

/-! ### 5. Shifted, unshifted, and scaled-limit corollaries -/

/-- Strict positivity of Selberg's `2l`-th moment constant `Complex.selbergS1MomentConst a l`
for every shift `a : ℝ` and `l : ℕ`. -/
theorem selbergS1MomentConst_pos (a : ℝ) (l : ℕ) :
    0 < selbergS1MomentConst a l :=
  (selberg_s1_even_moment a l).1

/-- Asymptotic `O(T / log T)` remainder bound for the `2l`-th moment of `selbergS1 t + a`. -/
theorem isBigO_integral_selbergS1_add_sub (a : ℝ) (l : ℕ) :
    (fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) -
          selbergS1MomentConst a l * T)
      =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T :=
  (selberg_s1_even_moment a l).2

/-- Sublinear `o(T)` remainder bound for the `2l`-th moment of `selbergS1 t + a`. -/
theorem isLittleO_integral_selbergS1_add_sub (a : ℝ) (l : ℕ) :
    (fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) -
          selbergS1MomentConst a l * T)
      =o[Filter.atTop] (id : ℝ → ℝ) :=
  (isBigO_integral_selbergS1_add_sub a l).trans_isLittleO isLittleO_div_log_id

/-- Leading-order asymptotic equivalence
`∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l) ~ selbergS1MomentConst a l * T` as
`T → +∞`. -/
theorem isEquivalent_integral_selbergS1_add (a : ℝ) (l : ℕ) :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l))
      ~[Filter.atTop] fun T : ℝ ↦ selbergS1MomentConst a l * T := by
  have hc_pos : 0 < selbergS1MomentConst a l := selbergS1MomentConst_pos a l
  have hid_le : (id : ℝ → ℝ) =O[Filter.atTop] fun T : ℝ ↦ selbergS1MomentConst a l * T := by
    refine Asymptotics.IsBigO.of_bound (selbergS1MomentConst a l)⁻¹ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [id_eq, Real.norm_of_nonneg hT.le,
      Real.norm_of_nonneg (mul_pos hc_pos hT).le, ← mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact Asymptotics.IsLittleO.isEquivalent
    ((isLittleO_integral_selbergS1_add_sub a l).trans_isBigO hid_le)

/-- Mean-value limit `(∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) / T →
selbergS1MomentConst a l` as `T → +∞`. -/
theorem tendsto_avg_integral_selbergS1_add (a : ℝ) (l : ℕ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, |selbergS1 t + a| ^ (2 * l)) / T)
      Filter.atTop (𝓝 (selbergS1MomentConst a l)) := by
  have hc_pos : 0 < selbergS1MomentConst a l := selbergS1MomentConst_pos a l
  have hden_ne : ∀ᶠ T : ℝ in Filter.atTop, selbergS1MomentConst a l * T ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ mul_ne_zero hc_pos.ne' hT.ne'
  have hquot := (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp
    (isEquivalent_integral_selbergS1_add a l)
  have hmul := hquot.const_mul (selbergS1MomentConst a l)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _hT
  dsimp only [Pi.div_apply]
  field_simp [hc_pos.ne']

/-- Normalized scaled limit for `x > 0`:
`(1 / τ) * ∫ t in (1 : ℝ)..(x / selbergS1MomentConst a l * τ), |selbergS1 t + a| ^ (2 * l) → x`
as `τ → +∞`. -/
theorem tendsto_avg_integral_selbergS1_add_scaled (a : ℝ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (1 : ℝ)..(x / selbergS1MomentConst a l * τ),
            |selbergS1 t + a| ^ (2 * l))
      Filter.atTop (𝓝 x) := by
  have hc_pos : 0 < selbergS1MomentConst a l := selbergS1MomentConst_pos a l
  let α : ℝ := x / selbergS1MomentConst a l
  have hα_pos : 0 < α := div_pos hx hc_pos
  have hbase :
      Filter.Tendsto
        (fun τ : ℝ ↦
          α * ((∫ t in (1 : ℝ)..(α * τ), |selbergS1 t + a| ^ (2 * l)) / (α * τ)))
        Filter.atTop (𝓝 (α * selbergS1MomentConst a l)) :=
    tendsto_const_nhds.mul
      ((tendsto_avg_integral_selbergS1_add a l).comp (tendsto_id.const_mul_atTop hα_pos))
  have hlim : α * selbergS1MomentConst a l = x := div_mul_cancel₀ x hc_pos.ne'
  rw [hlim] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ _hτ
  dsimp only [α]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hα_pos.ne', div_eq_mul_inv, one_div, mul_comm]

/-- Unnormalized scaled limit for `x > 0`:
`(1 / τ) * ∫ t in (1 : ℝ)..(x * τ), |selbergS1 t + a| ^ (2 * l) → x * selbergS1MomentConst a l`
as `τ → +∞`. -/
theorem tendsto_avg_integral_selbergS1_add_mul (a : ℝ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        (1 / τ) * ∫ t in (1 : ℝ)..(x * τ), |selbergS1 t + a| ^ (2 * l))
      Filter.atTop (𝓝 (x * selbergS1MomentConst a l)) := by
  have hc_pos : 0 < selbergS1MomentConst a l := selbergS1MomentConst_pos a l
  simpa only [mul_div_cancel_right₀ x hc_pos.ne'] using
    tendsto_avg_integral_selbergS1_add_scaled a l (mul_pos hx hc_pos)

/-- Specialization to `a = 0`:
`(∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * l)) - selbergS1MomentConst 0 l * T = O(T / log T)`
as `T → +∞`. -/
theorem isBigO_integral_selbergS1_sub (l : ℕ) :
    (fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * l)) -
          selbergS1MomentConst 0 l * T)
      =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
  simpa only [add_zero] using isBigO_integral_selbergS1_add_sub 0 l

/-- Specialization to `a = 0`:
`∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * l) ~ selbergS1MomentConst 0 l * T` as `T → +∞`. -/
theorem isEquivalent_integral_selbergS1 (l : ℕ) :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * l))
      ~[Filter.atTop] fun T : ℝ ↦ selbergS1MomentConst 0 l * T := by
  simpa only [add_zero] using isEquivalent_integral_selbergS1_add 0 l

/-- Mean-value limit specialization to `a = 0`:
`(∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * l)) / T → selbergS1MomentConst 0 l` as `T → +∞`. -/
theorem tendsto_avg_integral_selbergS1 (l : ℕ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, |selbergS1 t| ^ (2 * l)) / T)
      Filter.atTop (𝓝 (selbergS1MomentConst 0 l)) := by
  simpa only [add_zero] using tendsto_avg_integral_selbergS1_add 0 l

/-- Scaled limit specialization to `a = 0`: for `x > 0`,
`(1 / τ) * ∫ t in (1 : ℝ)..(x / selbergS1MomentConst 0 l * τ), |selbergS1 t| ^ (2 * l) → x`
as `τ → +∞`. -/
theorem tendsto_avg_integral_selbergS1_scaled (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (1 : ℝ)..(x / selbergS1MomentConst 0 l * τ),
            |selbergS1 t| ^ (2 * l))
      Filter.atTop (𝓝 x) := by
  simpa only [add_zero] using tendsto_avg_integral_selbergS1_add_scaled 0 l hx

/-- Unnormalized scaled limit specialization to `a = 0`: for `x > 0`,
`(1 / τ) * ∫ t in (1 : ℝ)..(x * τ), |selbergS1 t| ^ (2 * l) → x * selbergS1MomentConst 0 l`
as `τ → +∞`. -/
theorem tendsto_avg_integral_selbergS1_mul (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦ (1 / τ) * ∫ t in (1 : ℝ)..(x * τ), |selbergS1 t| ^ (2 * l))
      Filter.atTop (𝓝 (x * selbergS1MomentConst 0 l)) := by
  simpa only [add_zero] using tendsto_avg_integral_selbergS1_add_mul 0 l hx

/-- Strict positivity of the moment constant `selbergS1MomentConst (-selbergS1 1) l`
corresponding to `t ↦ ∫ u in (1 : ℝ)..t, backlundS u`. -/
theorem selbergS1MomentConst_neg_selbergS1_one_pos (l : ℕ) :
    0 < selbergS1MomentConst (-selbergS1 1) l :=
  selbergS1MomentConst_pos (-selbergS1 1) l

/-- Specialization to `∫ u in (1 : ℝ)..t, backlundS u` (`a = -selbergS1 1`):
`(∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l)) -
selbergS1MomentConst (-selbergS1 1) l * T = O(T / log T)` as `T → +∞`. -/
theorem isBigO_integral_selbergS1FromOne_sub (l : ℕ) :
    (fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l)) -
          selbergS1MomentConst (-selbergS1 1) l * T)
      =O[Filter.atTop] fun T : ℝ ↦ T / Real.log T := by
  refine (isBigO_integral_selbergS1_add_sub (-selbergS1 1) l).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [integral_abs_integral_one_backlundS_eq hT l]

/-- Specialization to `∫ u in (1 : ℝ)..t, backlundS u` (`a = -selbergS1 1`):
`∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l) ~
selbergS1MomentConst (-selbergS1 1) l * T` as `T → +∞`. -/
theorem isEquivalent_integral_selbergS1FromOne (l : ℕ) :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l))
      ~[Filter.atTop] fun T : ℝ ↦ selbergS1MomentConst (-selbergS1 1) l * T := by
  refine (isEquivalent_integral_selbergS1_add (-selbergS1 1) l).congr_left ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (integral_abs_integral_one_backlundS_eq hT l).symm

/-- Mean-value limit for `∫ u in (1 : ℝ)..t, backlundS u`:
`(∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l)) / T →
selbergS1MomentConst (-selbergS1 1) l` as `T → +∞`. -/
theorem tendsto_avg_integral_selbergS1FromOne (l : ℕ) :
    Filter.Tendsto
      (fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l)) / T)
      Filter.atTop (𝓝 (selbergS1MomentConst (-selbergS1 1) l)) := by
  refine (tendsto_avg_integral_selbergS1_add (-selbergS1 1) l).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [integral_abs_integral_one_backlundS_eq hT l]

/-- Normalized scaled limit for `∫ u in (1 : ℝ)..t, backlundS u`: for `x > 0`,
`(1 / τ) * ∫ t in (1 : ℝ)..(x / selbergS1MomentConst (-selbergS1 1) l * τ),
|∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l) → x` as `τ → +∞`. -/
theorem tendsto_avg_integral_selbergS1FromOne_scaled (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (1 : ℝ)..(x / selbergS1MomentConst (-selbergS1 1) l * τ),
            |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l))
      Filter.atTop (𝓝 x) := by
  have hc_pos : 0 < selbergS1MomentConst (-selbergS1 1) l :=
    selbergS1MomentConst_neg_selbergS1_one_pos l
  have hscale_pos : 0 < x / selbergS1MomentConst (-selbergS1 1) l := div_pos hx hc_pos
  refine (tendsto_avg_integral_selbergS1_add_scaled (-selbergS1 1) l hx).congr' ?_
  filter_upwards [(tendsto_id.const_mul_atTop hscale_pos).eventually_ge_atTop (1 : ℝ)] with τ hτ
  dsimp only [id_eq] at hτ
  rw [integral_abs_integral_one_backlundS_eq hτ l]

/-- Unnormalized scaled limit for `∫ u in (1 : ℝ)..t, backlundS u`: for `x > 0`,
`(1 / τ) * ∫ t in (1 : ℝ)..(x * τ), |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l) →
x * selbergS1MomentConst (-selbergS1 1) l` as `τ → +∞`. -/
theorem tendsto_avg_integral_selbergS1FromOne_mul (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (1 : ℝ)..(x * τ), |∫ u in (1 : ℝ)..t, backlundS u| ^ (2 * l))
      Filter.atTop (𝓝 (x * selbergS1MomentConst (-selbergS1 1) l)) := by
  have hc_pos : 0 < selbergS1MomentConst (-selbergS1 1) l :=
    selbergS1MomentConst_neg_selbergS1_one_pos l
  simpa only [mul_div_cancel_right₀ x hc_pos.ne'] using
    tendsto_avg_integral_selbergS1FromOne_scaled l (mul_pos hx hc_pos)

end Complex
