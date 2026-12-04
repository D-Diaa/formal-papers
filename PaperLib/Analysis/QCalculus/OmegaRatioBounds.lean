module

public import PaperLib.Analysis.QCalculus.OmegaProductBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ratio Bounds for $q$-Products and Negative-Base Gaussian $q$-Binomials

Negative-base Gaussian $q$-binomial monotonicity and infinite sandwiches, $\omega_n^-(\pm q)$
exponential and geometric bounds, and integral-comparison product-ratio estimates for
$\omega_b(\pm q) / \omega_a(\pm q)$ and the four-factor ratio
$(\omega_{m-a}(q) \omega_{m-b}(q)) / (\omega_{m-a-b}(q) \omega_m(q))$ (Neumann--Praeger 1995 and
elementary $q$-calculus), proved under standard Lean axioms.

## Main declarations

* `QCalculus.qBinomRatio_neg_one`, `QCalculus.qBinomRatio_neg_odd_lt_add_two`,
  `QCalculus.qBinomRatio_neg_even_add_two_lt`, `QCalculus.tendsto_qBinomRatio_shift`,
  `QCalculus.tendsto_qBinomRatio_neg_shift`, `QCalculus.qBinomRatio_neg_even_shift_lt`,
  `QCalculus.qBinomRatio_neg_odd_lt_shift`, `QCalculus.qBinomRatio_neg_odd_mid_lt_inv_omegaInf`,
  `QCalculus.inv_omegaInf_neg_lt_qBinomRatio_neg_even_mid`,
  `QCalculus.one_lt_qBinomRatio_neg_three_halves_four_two`.
* `QCalculus.div_one_sub_inv_le_omegaMinusProd`, `QCalculus.omegaMinusProd_le_exp`,
  `QCalculus.omegaMinusProd_neg_le_one`, `QCalculus.one_sub_inv_le_omegaMinusProd_neg`,
  `QCalculus.omegaMinusProd_three_neg_six_fifths_lt`.
* `QCalculus.inv_pow_le_intervalIntegral_rpow_neg`,
  `QCalculus.one_sub_inv_pow_div_log_lt_sub_div_log`,
  `QCalculus.one_sub_inv_pow_sub_div_log_le_omegaProd_div`, `QCalculus.omegaProd_div_le_one`,
  `QCalculus.one_sub_inv_pow_div_log_lt_omegaProd_div`,
  `QCalculus.omegaProd_neg_div_le_one_add_inv_pow`,
  `QCalculus.omegaProd_neg_div_le_one_add_inv_sq`,
  `QCalculus.one_sub_inv_pow_le_omegaProd_neg_div`,
  `QCalculus.one_sub_inv_sq_le_omegaProd_neg_div`,
  `QCalculus.omegaProd_four_div_one_neg_five_fourths_lt`,
  `QCalculus.one_sub_mul_log_inv_lt_omegaProd_four_ratio`.
-/

public section

namespace QCalculus

private lemma abs_neg_of_one_lt {q : ℝ} (hq : 1 < q) : 1 < |-q| := by
  rw [abs_neg, abs_of_pos (by linarith)]; exact hq

private lemma neg_inv_pow_even (q : ℝ) (k : ℕ) : (-q)⁻¹ ^ (2 * k) = q⁻¹ ^ (2 * k) := by
  rw [inv_neg, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_inv_pow_odd (q : ℝ) (k : ℕ) :
    (-q)⁻¹ ^ (2 * k + 1) = -(q⁻¹ ^ (2 * k + 1)) := by
  rw [inv_neg, neg_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

private lemma two_step_odd_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    (1 - x ^ k) * (1 + x ^ (k + 1)) < 1 := by
  rw [show (1 - x ^ k) * (1 + x ^ (k + 1)) = 1 - x ^ k * (1 - x) - x ^ (2 * k + 1) by
    rw [pow_succ x k, show 2 * k + 1 = k + k + 1 by omega, pow_add, pow_succ]; ring]
  linarith [mul_pos (pow_pos hx0 k) (sub_pos.mpr hx1), pow_pos hx0 (2 * k + 1)]

/-! ### Gaussian $q$-binomial monotonicity and infinite sandwiches for $-q$ -/

section QBinomNeg

private lemma inv_cond_of_q4 {q : ℝ} (hq : 1 < q) (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) :
    q⁻¹ + q⁻¹ ^ 2 + q⁻¹ ^ 4 < 1 ∧ 0 < q ^ 2 - q - 1 := by
  have hq0 : q ≠ 0 := by linarith
  have hq4_inv : q⁻¹ + q⁻¹ ^ 2 + q⁻¹ ^ 4 < 1 := by
    have heq : 1 - (q⁻¹ + q⁻¹ ^ 2 + q⁻¹ ^ 4) = (q ^ 4 - q ^ 3 - q ^ 2 - 1) / q ^ 4 := by
      field_simp [hq0]; ring
    linarith [show 0 < 1 - (q⁻¹ + q⁻¹ ^ 2 + q⁻¹ ^ 4) by rw [heq]; positivity]
  exact ⟨hq4_inv, by nlinarith [show 0 < q ^ 2 by positivity]⟩

private noncomputable def twoStepNeg (q : ℝ) (t : ℕ) : ℝ :=
  (1 - (-q)⁻¹ ^ (t + 1)) * (1 - (-q)⁻¹ ^ (t + 2))

private lemma twoStepNeg_pos {q : ℝ} (hq : 1 < q) (t : ℕ) : 0 < twoStepNeg q t := by
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hb : ∀ k : ℕ, 1 ≤ k → |(-q⁻¹) ^ k| < 1 := fun k hk ↦ by
    rw [abs_pow, abs_neg, abs_of_pos hx0]; exact pow_lt_one₀ hx0.le hx1 (by omega)
  dsimp only [twoStepNeg]; rw [inv_neg]
  exact mul_pos (sub_pos.mpr ((le_abs_self _).trans_lt (hb _ (by omega))))
    (sub_pos.mpr ((le_abs_self _).trans_lt (hb _ (by omega))))

private lemma twoStepNeg_even_eq (q : ℝ) (r : ℕ) :
    twoStepNeg q (2 * r) = (1 + q⁻¹ ^ (2 * r + 1)) * (1 - q⁻¹ ^ (2 * r + 2)) := by
  dsimp only [twoStepNeg]
  rw [neg_inv_pow_odd q r, sub_neg_eq_add, show 2 * r + 2 = 2 * (r + 1) by omega,
    neg_inv_pow_even q (r + 1)]

private lemma twoStepNeg_odd_eq (q : ℝ) (r : ℕ) :
    twoStepNeg q (2 * r + 1) = (1 - q⁻¹ ^ (2 * r + 2)) * (1 + q⁻¹ ^ (2 * r + 3)) := by
  dsimp only [twoStepNeg]
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, neg_inv_pow_even q (r + 1),
    show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, neg_inv_pow_odd q (r + 1), sub_neg_eq_add]

private lemma one_lt_twoStepNeg_even {q : ℝ} (hq : 1 < q) (hq2 : 0 < q ^ 2 - q - 1)
    {t : ℕ} (ht : Even t) : 1 < twoStepNeg q t := by
  obtain ⟨r, rfl⟩ := ht
  rw [show r + r = 2 * r by omega, twoStepNeg_even_eq]
  exact one_lt_one_add_inv_pow_odd_mul_one_sub_inv_pow_even hq hq2 r

private lemma twoStepNeg_odd_lt_one {q : ℝ} (hq : 1 < q) {t : ℕ} (ht : Odd t) :
    twoStepNeg q t < 1 := by
  obtain ⟨r, rfl⟩ := ht
  rw [twoStepNeg_odd_eq]
  exact two_step_odd_lt_one (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq) (2 * r + 2)

private lemma twoStepNeg_odd_strictMono {q : ℝ} (hq : 1 < q) {a b : ℕ}
    (ha : Odd a) (hb : Odd b) (hab : a < b) : twoStepNeg q a < twoStepNeg q b := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
  rw [twoStepNeg_odd_eq, twoStepNeg_odd_eq]
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h1 : ∀ t : ℕ, (1 - q⁻¹ ^ t) * (1 + q⁻¹ ^ (t + 1)) =
      1 - q⁻¹ ^ t * (1 - q⁻¹) - q⁻¹ ^ (2 * t + 1) := fun t ↦ by
    rw [pow_succ q⁻¹ t, show 2 * t + 1 = t + t + 1 by omega, pow_add, pow_succ]; ring
  rw [h1 (2 * r + 2), h1 (2 * s + 2)]
  have ha' := pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by omega : 2 * r + 2 < 2 * s + 2)
  have ha2 := pow_lt_pow_right_of_lt_one₀ hx0 hx1
    (by omega : 2 * (2 * r + 2) + 1 < 2 * (2 * s + 2) + 1)
  have h1x : 0 < 1 - q⁻¹ := sub_pos.mpr hx1
  nlinarith

private lemma twoStepNeg_even_strictAnti {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) {a b : ℕ} (ha : Even a) (hb : Even b)
    (hab : a < b) : twoStepNeg q b < twoStepNeg q a := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
  obtain ⟨hx4, _⟩ := inv_cond_of_q4 hq hq4
  rw [show r + r = 2 * r by omega, show s + s = 2 * s by omega, twoStepNeg_even_eq,
    twoStepNeg_even_eq]
  set x : ℝ := q⁻¹
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  have h1 : ∀ t : ℕ, (1 + x ^ t) * (1 - x ^ (t + 1)) =
      1 + x ^ t * (1 - x) - x ^ (2 * t + 1) := fun t ↦ by
    rw [pow_succ x t, show 2 * t + 1 = t + t + 1 by omega, pow_add, pow_succ]; ring
  rw [h1 (2 * r + 1), h1 (2 * s + 1)]
  set p := 2 * r + 1; set u := 2 * s + 1
  have hdiff : (1 + x ^ p * (1 - x) - x ^ (2 * p + 1)) -
      (1 + x ^ u * (1 - x) - x ^ (2 * u + 1)) =
      (x ^ p - x ^ u) * ((1 - x) - x * (x ^ p + x ^ u)) := by
    rw [show 2 * p + 1 = p + p + 1 by omega, show 2 * u + 1 = u + u + 1 by omega,
      pow_add, pow_add, pow_one, pow_add, pow_add, pow_one]; ring
  have hsub := sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by omega : p < u))
  have hxp : x ^ p ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  have hxu : x ^ u ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  have hmul : x * (x ^ p + x ^ u) ≤ x * (x ^ 1 + x ^ 3) :=
    mul_le_mul_of_nonneg_left (add_le_add hxp hxu) hx0.le
  linarith [mul_pos hsub (by linarith [show x * (x ^ 1 + x ^ 3) = x ^ 2 + x ^ 4 by ring] :
    0 < (1 - x) - x * (x ^ p + x ^ u))]

private lemma qBinomRatio_neg_add_two_eq {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : k + 2 ≤ n) :
    qBinomRatio (-q) n (k + 2) =
      qBinomRatio (-q) n k * (twoStepNeg q (n - k - 2) / twoStepNeg q k) := by
  have hqabs := abs_neg_of_one_lt hq
  have hk0 := omegaProd_ne_zero hqabs k
  have hnk0 := omegaProd_ne_zero hqabs (n - (k + 2))
  have h2k := (twoStepNeg_pos hq k).ne'
  have h2nk := (twoStepNeg_pos hq (n - k - 2)).ne'
  have hmul2 : ∀ t, omegaProd (t + 2) (-q) = omegaProd t (-q) * twoStepNeg q t := fun t ↦ by
    dsimp only [twoStepNeg]; rw [omegaProd_succ (t + 1), omegaProd_succ t, mul_assoc]
  have hnk : omegaProd (n - k) (-q) =
      omegaProd (n - k - 2) (-q) * twoStepNeg q (n - k - 2) := by
    rw [← hmul2 (n - k - 2), show n - k - 2 + 2 = n - k by omega]
  rw [qBinomRatio_def, qBinomRatio_def, hmul2 k, hnk, show n - (k + 2) = n - k - 2 by omega]
  field_simp [hk0, hnk0, h2k, h2nk]

/-- For $1 < q$ and $1 \le n$,
$\binom{n}{1}_{(-q)^{-1}} = \frac{1 - (-q)^{-n}}{1 + q^{-1}}$. -/
theorem qBinomRatio_neg_one {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) :
    (1 - (-q)⁻¹ ^ n) / (1 + q⁻¹) = qBinomRatio (-q) n 1 := by
  rw [qBinomRatio_one (abs_neg_of_one_lt hq) hn, inv_neg, sub_neg_eq_add]

/-- Under $1 < q$ and $0 < q^4 - q^3 - q^2 - 1$, the odd-index Gaussian $q$-binomial ratios at
$-q$ increase strictly up to $\lfloor n / 2 \rfloor$:
$\binom{n}{k}_{(-q)^{-1}} < \binom{n}{k+2}_{(-q)^{-1}}$. -/
theorem qBinomRatio_neg_odd_lt_add_two {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) {n k : ℕ} (hk_odd : Odd k) (hk2 : k + 2 ≤ n / 2) :
    qBinomRatio (-q) n k < qBinomRatio (-q) n (k + 2) := by
  obtain ⟨_, hq2⟩ := inv_cond_of_q4 hq hq4
  rw [qBinomRatio_neg_add_two_eq hq (by omega)]
  have hden_pos := twoStepNeg_pos hq k
  have hnum_gt : twoStepNeg q k < twoStepNeg q (n - k - 2) := by
    rcases Nat.even_or_odd (n - k - 2) with he | ho
    · exact (twoStepNeg_odd_lt_one hq hk_odd).trans (one_lt_twoStepNeg_even hq hq2 he)
    · exact twoStepNeg_odd_strictMono hq hk_odd ho (by omega)
  exact lt_mul_of_one_lt_right (qBinomRatio_pos (abs_neg_of_one_lt hq) n k)
    ((one_lt_div hden_pos).mpr hnum_gt)

/-- Under $1 < q$ and $0 < q^4 - q^3 - q^2 - 1$, the even-index Gaussian $q$-binomial ratios at
$-q$ decrease strictly up to $\lfloor n / 2 \rfloor$:
$\binom{n}{k+2}_{(-q)^{-1}} < \binom{n}{k}_{(-q)^{-1}}$. -/
theorem qBinomRatio_neg_even_add_two_lt {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) {n k : ℕ} (hk_even : Even k) (hk2 : k + 2 ≤ n / 2) :
    qBinomRatio (-q) n (k + 2) < qBinomRatio (-q) n k := by
  obtain ⟨_, hq2⟩ := inv_cond_of_q4 hq hq4
  rw [qBinomRatio_neg_add_two_eq hq (by omega)]
  have hden_pos := twoStepNeg_pos hq k
  have hnum_lt : twoStepNeg q (n - k - 2) < twoStepNeg q k := by
    rcases Nat.even_or_odd (n - k - 2) with he | ho
    · exact twoStepNeg_even_strictAnti hq hq4 hk_even he (by omega)
    · exact (twoStepNeg_odd_lt_one hq ho).trans (one_lt_twoStepNeg_even hq hq2 hk_even)
  exact mul_lt_of_lt_one_right (qBinomRatio_pos (abs_neg_of_one_lt hq) n k)
    ((div_lt_one hden_pos).mpr hnum_lt)

/-- Limit of the 4-step shifted $q$-binomial ratios: for $1 < |q|$ and $k_0 \le n_0$,
$\binom{n_0 + 4r}{k_0 + 2r}_{q^{-1}} \to \omega_\infty(q)^{-1}$ as $r \to \infty$. -/
theorem tendsto_qBinomRatio_shift {q : ℝ} (hq : 1 < |q|) {n₀ k₀ : ℕ} (hk₀ : k₀ ≤ n₀) :
    Filter.Tendsto (fun r : ℕ ↦ qBinomRatio q (n₀ + 4 * r) (k₀ + 2 * r))
      Filter.atTop (nhds (omegaInf q)⁻¹) := by
  have hlim_n := (tendsto_omegaProd_atTop hq).comp
    (Filter.tendsto_atTop_mono (fun r ↦ (by omega : r ≤ n₀ + 4 * r)) Filter.tendsto_id)
  have hlim_k := (tendsto_omegaProd_atTop hq).comp
    (Filter.tendsto_atTop_mono (fun r ↦ (by omega : r ≤ k₀ + 2 * r)) Filter.tendsto_id)
  have hlim_m := (tendsto_omegaProd_atTop hq).comp
    (Filter.tendsto_atTop_mono (fun r ↦ (by omega : r ≤ n₀ - k₀ + 2 * r)) Filter.tendsto_id)
  have hne := omegaInf_ne_zero hq
  have hqdiv := hlim_n.div (hlim_k.mul hlim_m) (mul_ne_zero hne hne)
  rw [show omegaInf q / (omegaInf q * omegaInf q) = (omegaInf q)⁻¹ by field_simp [hne]] at hqdiv
  refine hqdiv.congr fun r ↦ ?_
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [qBinomRatio_def, show n₀ + 4 * r - (k₀ + 2 * r) = n₀ - k₀ + 2 * r by omega]

/-- Negative-base specialization of `QCalculus.tendsto_qBinomRatio_shift`. -/
theorem tendsto_qBinomRatio_neg_shift {q : ℝ} (hq : 1 < q) {n₀ k₀ : ℕ} (hk₀ : k₀ ≤ n₀) :
    Filter.Tendsto (fun r : ℕ ↦ qBinomRatio (-q) (n₀ + 4 * r) (k₀ + 2 * r))
      Filter.atTop (nhds (omegaInf (-q))⁻¹) :=
  tendsto_qBinomRatio_shift (abs_neg_of_one_lt hq) hk₀

private lemma twoStepNeg_even_odd_gt_one {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) {r : ℕ} (hr : 1 ≤ r) :
    1 < twoStepNeg q (2 * r) * twoStepNeg q (2 * r + 1) := by
  set x : ℝ := q⁻¹
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨hx4, _⟩ := inv_cond_of_q4 hq hq4
  have hx_lt : x < 4 / 7 := by
    by_contra hge; push Not at hge
    have h2 : (4 / 7 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    have h4 : (4 / 7 : ℝ) ^ 4 ≤ x ^ 4 := by nlinarith
    linarith [show (4 / 7 : ℝ) + (4 / 7) ^ 2 + (4 / 7) ^ 4 > 1 by norm_num]
  set a : ℝ := x ^ (2 * r + 1)
  have ha0 : 0 < a := pow_pos hx0 _
  have ha_le : a ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  have hexp : twoStepNeg q (2 * r) * twoStepNeg q (2 * r + 1) =
      (1 + a) * (1 - a * x) ^ 2 * (1 + a * x ^ 2) := by
    rw [twoStepNeg_even_eq, twoStepNeg_odd_eq,
      show x ^ (2 * r + 2) = a * x from pow_succ x _,
      show x ^ (2 * r + 3) = a * x ^ 2 from pow_add x (2 * r + 1) 2]
    ring
  rw [hexp, show (1 + a) * (1 - a * x) ^ 2 * (1 + a * x ^ 2) =
      1 + a * ((1 - x) ^ 2 - 2 * a * x * (1 - x + x ^ 2)) +
        a ^ 3 * x ^ 2 * (1 - x) ^ 2 + a ^ 4 * x ^ 4 by ring]
  have hax : a * x ≤ x ^ 4 := (mul_le_mul_of_nonneg_right ha_le hx0.le).trans_eq (by ring)
  have h1xx : 1 - x + x ^ 2 < 1 := by nlinarith [show x ^ 2 - x < 0 by nlinarith]
  have h1x_pos : 0 < 1 - x + x ^ 2 := by nlinarith
  have hinner : 0 < (1 - x) ^ 2 - 2 * a * x * (1 - x + x ^ 2) := by
    have hx4_le : x ^ 4 < 256 / 2401 := by nlinarith
    nlinarith [show 3 / 7 < 1 - x by linarith]
  linarith [mul_pos ha0 hinner, show 0 ≤ a ^ 3 * x ^ 2 * (1 - x) ^ 2 by positivity,
    show 0 ≤ a ^ 4 * x ^ 4 by positivity]

private lemma twoStepNeg_odd_even_upper {q : ℝ} (hq : 1 < q) (r : ℕ) :
    twoStepNeg q (2 * r + 1) * twoStepNeg q (2 * r + 2) <
      1 - q⁻¹ ^ (2 * r + 2) * (1 - q⁻¹) ^ 2 - q⁻¹ ^ (4 * r + 5) := by
  set x : ℝ := q⁻¹
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  set a : ℝ := x ^ (2 * r + 2)
  have h_odd : twoStepNeg q (2 * r + 1) = (1 - a) * (1 + a * x) := by
    rw [twoStepNeg_odd_eq, show x ^ (2 * r + 3) = a * x from pow_succ x _]
  have h_even : twoStepNeg q (2 * r + 2) = (1 + a * x) * (1 - a * x ^ 2) := by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, twoStepNeg_even_eq,
      show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega,
      show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega]
    dsimp only [a]
    change (1 + x ^ (2 * r + 2 + 1)) * (1 - x ^ (2 * r + 2 + 2)) =
      (1 + x ^ (2 * r + 2) * x) * (1 - x ^ (2 * r + 2) * x ^ 2)
    rw [pow_succ x (2 * r + 2), pow_add x (2 * r + 2) 2]
  have ha4 : a ^ 2 * x = x ^ (4 * r + 5) := by
    dsimp only [a]; rw [← pow_mul, ← pow_succ]; ring_nf
  rw [h_odd, h_even, show (1 - a) * (1 + a * x) * ((1 + a * x) * (1 - a * x ^ 2)) =
      1 - a * (1 - x) ^ 2 - a ^ 2 * x * (1 + (1 - x) ^ 2 + x ^ 2 - a ^ 2 * x ^ 3) -
        a ^ 3 * x ^ 2 * (1 - x) ^ 2 by ring]
  have hmid : 1 < 1 + (1 - x) ^ 2 + x ^ 2 - a ^ 2 * x ^ 3 := by
    have ha2 : a ^ 2 * x < 1 := by
      rw [ha4]
      exact pow_lt_one₀ hx0.le hx1 (by omega)
    nlinarith [sq_nonneg (1 - x)]
  have hterm : a ^ 2 * x < a ^ 2 * x * (1 + (1 - x) ^ 2 + x ^ 2 - a ^ 2 * x ^ 3) :=
    lt_mul_of_one_lt_right (by positivity) hmid
  rw [ha4] at hterm ⊢
  linarith [show 0 ≤ a ^ 3 * x ^ 2 * (1 - x) ^ 2 by positivity]

private lemma twoStepNeg_odd_pair_lower {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) (r n : ℕ) (hn_odd : Odd n)
    (hr : 1 ≤ r ∧ 4 * r + 1 ≤ n ∨ n = 4 * r + 3) :
    1 - q⁻¹ ^ (2 * r + 2) * (1 - q⁻¹) ^ 2 - q⁻¹ ^ (4 * r + 5) <
      twoStepNeg q n * twoStepNeg q (n + 2) := by
  set x : ℝ := q⁻¹
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨hx4, _⟩ := inv_cond_of_q4 hq hq4
  have hodd_eq : ∀ s : ℕ, Odd s →
      twoStepNeg q s = 1 - (x ^ (s + 1) * (1 - x) + x ^ (2 * s + 3)) := fun s ⟨k, hk⟩ ↦ by
    subst hk; rw [twoStepNeg_odd_eq,
      show 2 * (2 * k + 1) + 3 = (2 * k + 2) + (2 * k + 3) by omega,
      pow_add, pow_succ x (2 * k + 2)]; ring
  have hu_def := hodd_eq n hn_odd
  have hv_def := hodd_eq (n + 2) (by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k + 1, by omega⟩)
  rw [show 2 * (n + 2) + 3 = 2 * n + 7 by omega] at hv_def
  set u := x ^ (n + 1) * (1 - x) + x ^ (2 * n + 3)
  set v := x ^ (n + 3) * (1 - x) + x ^ (2 * n + 7)
  have huv_ge : 1 - u - v ≤ twoStepNeg q n * twoStepNeg q (n + 2) := by
    rw [hu_def, hv_def]; nlinarith [show 0 ≤ u by positivity, show 0 ≤ v by positivity]
  have hexp_n : 2 * r + 4 ≤ n + 1 ∧ 4 * r + 9 ≤ 2 * n + 3 := by
    rcases hr with ⟨_, _⟩ | rfl <;> omega
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hpart1 : (x ^ (n + 1) + x ^ (n + 3)) * (1 - x) < x ^ (2 * r + 2) * (1 - x) ^ 2 := by
    have hle1 := pow_le_pow_of_le_one hx0.le hx1.le hexp_n.1
    have hle2 := pow_le_pow_of_le_one hx0.le hx1.le (by omega : 2 * r + 6 ≤ n + 3)
    have hxx : x ^ 2 + x ^ 4 < 1 - x := by linarith
    calc (x ^ (n + 1) + x ^ (n + 3)) * (1 - x)
        ≤ (x ^ (2 * r + 4) + x ^ (2 * r + 6)) * (1 - x) := by gcongr
      _ = x ^ (2 * r + 2) * (x ^ 2 + x ^ 4) * (1 - x) := by
          rw [show 2 * r + 4 = 2 * r + 2 + 2 by omega,
            show 2 * r + 6 = 2 * r + 2 + 4 by omega, pow_add, pow_add]; ring
      _ < x ^ (2 * r + 2) * (1 - x) * (1 - x) := by gcongr
      _ = x ^ (2 * r + 2) * (1 - x) ^ 2 := by ring
  have hpart2 : x ^ (2 * n + 3) + x ^ (2 * n + 7) < x ^ (4 * r + 5) := by
    have hle1 := pow_le_pow_of_le_one hx0.le hx1.le hexp_n.2
    have hle2 := pow_le_pow_of_le_one hx0.le hx1.le (by omega : 4 * r + 13 ≤ 2 * n + 7)
    have hx48 : x ^ 4 + x ^ 8 < 1 := by
      linarith [pow_le_pow_of_le_one hx0.le hx1.le (by norm_num : 2 ≤ 4),
        pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by norm_num : 4 < 8)]
    calc x ^ (2 * n + 3) + x ^ (2 * n + 7)
        ≤ x ^ (4 * r + 9) + x ^ (4 * r + 13) := add_le_add hle1 hle2
      _ = x ^ (4 * r + 5) * (x ^ 4 + x ^ 8) := by
          rw [show 4 * r + 9 = 4 * r + 5 + 4 by omega,
            show 4 * r + 13 = 4 * r + 5 + 8 by omega, pow_add, pow_add]; ring
      _ < x ^ (4 * r + 5) * 1 := mul_lt_mul_of_pos_left hx48 (pow_pos hx0 _)
      _ = x ^ (4 * r + 5) := mul_one _
  have huv_eq : u + v = (x ^ (n + 1) + x ^ (n + 3)) * (1 - x) +
      (x ^ (2 * n + 3) + x ^ (2 * n + 7)) := by dsimp only [u, v]; ring
  linarith

private lemma qBinomRatio_neg_shift_eq {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : k ≤ n) :
    qBinomRatio (-q) (n + 4) (k + 2) = qBinomRatio (-q) n k *
      ((twoStepNeg q n * twoStepNeg q (n + 2)) /
        (twoStepNeg q k * twoStepNeg q (n - k))) := by
  have hqabs := abs_neg_of_one_lt hq
  have hn0 := omegaProd_ne_zero hqabs n
  have hk0 := omegaProd_ne_zero hqabs k
  have hm0 := omegaProd_ne_zero hqabs (n - k)
  have h2k := (twoStepNeg_pos hq k).ne'
  have h2m := (twoStepNeg_pos hq (n - k)).ne'
  have hmul2 : ∀ t, omegaProd (t + 2) (-q) = omegaProd t (-q) * twoStepNeg q t := fun t ↦ by
    dsimp only [twoStepNeg]; rw [omegaProd_succ (t + 1), omegaProd_succ t, mul_assoc]
  have hmul4 : omegaProd (n + 4) (-q) =
      omegaProd n (-q) * (twoStepNeg q n * twoStepNeg q (n + 2)) := by
    rw [show n + 4 = (n + 2) + 2 by omega, hmul2, hmul2, mul_assoc]
  rw [qBinomRatio_def, qBinomRatio_def, show n + 4 - (k + 2) = n - k + 2 by omega, hmul4,
    hmul2 k, hmul2 (n - k)]
  field_simp [hn0, hk0, hm0, h2k, h2m]

/-- Four-step even-middle monotonicity at $-q$: under $1 < q$ and $0 < q^4 - q^3 - q^2 - 1$,
shifting $n \mapsto n + 4$ strictly decreases
$\binom{n}{2\lfloor \lfloor n/2 \rfloor / 2 \rfloor}_{(-q)^{-1}}$. -/
theorem qBinomRatio_neg_even_shift_lt {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) (n : ℕ) :
    qBinomRatio (-q) (n + 4) (2 * (((n + 4) / 2) / 2)) <
      qBinomRatio (-q) n (2 * ((n / 2) / 2)) := by
  obtain ⟨_, hq2⟩ := inv_cond_of_q4 hq hq4
  set k : ℕ := 2 * ((n / 2) / 2) with hk_def
  have hkn : k ≤ n := by omega
  rw [show 2 * (((n + 4) / 2) / 2) = k + 2 by omega, qBinomRatio_neg_shift_eq hq hkn]
  have hk_even : Even k := ⟨(n / 2) / 2, by omega⟩
  have hden_pos := mul_pos (twoStepNeg_pos hq k) (twoStepNeg_pos hq (n - k))
  have hnum_lt : twoStepNeg q n * twoStepNeg q (n + 2) <
      twoStepNeg q k * twoStepNeg q (n - k) := by
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · have hm_even : Even (n - k) := by
        obtain ⟨a, ha⟩ := hn_even; obtain ⟨b, hb⟩ := hk_even; exact ⟨a - b, by omega⟩
      have hn2_even : Even (n + 2) := by obtain ⟨a, ha⟩ := hn_even; exact ⟨a + 1, by omega⟩
      have h1 : twoStepNeg q n ≤ twoStepNeg q k := by
        rcases eq_or_lt_of_le hkn with heq | hlt
        · rw [heq]
        · exact (twoStepNeg_even_strictAnti hq hq4 hk_even hn_even hlt).le
      exact mul_lt_mul' h1 (twoStepNeg_even_strictAnti hq hq4 hm_even hn2_even (by omega))
        (twoStepNeg_pos hq (n + 2)).le (twoStepNeg_pos hq k)
    · have hn2_odd : Odd (n + 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a + 1, by omega⟩
      have h1 : twoStepNeg q n * twoStepNeg q (n + 2) < 1 :=
        (mul_le_mul_of_nonneg_left (twoStepNeg_odd_lt_one hq hn2_odd).le
          (twoStepNeg_pos hq n).le).trans_lt (by linarith [twoStepNeg_odd_lt_one hq hn_odd])
      obtain ⟨a, rfl⟩ := hn_odd
      rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rcases Nat.eq_zero_or_pos r with rfl | hr1
        · have hk0 : k = 0 := by omega
          rw [show 2 * (0 + 0) + 1 - k = 1 by rw [hk0], hk0, mul_comm (twoStepNeg q 0) _,
            show 2 * (0 + 0) + 1 = 1 by omega]
          have hlt3 : twoStepNeg q 3 < twoStepNeg q 0 :=
            (twoStepNeg_odd_lt_one hq ⟨1, by omega⟩).trans
              (one_lt_twoStepNeg_even hq hq2 ⟨0, by omega⟩)
          exact mul_lt_mul_of_pos_left hlt3 (twoStepNeg_pos hq 1)
        · have hk_r : k = 2 * r := by omega
          rw [show 2 * (r + r) + 1 - k = 2 * r + 1 by rw [hk_r]; omega, hk_r]
          exact h1.trans (twoStepNeg_even_odd_gt_one hq hq4 hr1)
      · have hk_r : k = 2 * r := by omega
        rw [show 2 * (2 * r + 1) + 1 - k = 2 * r + 3 by rw [hk_r]; omega, hk_r]
        have heven_gt := @twoStepNeg_even_strictAnti q hq hq4 (2 * r) (2 * (r + 1))
          ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (by omega)
        have h1' := twoStepNeg_even_odd_gt_one hq hq4 (show 1 ≤ r + 1 by omega)
        exact h1.trans (h1'.trans (mul_lt_mul_of_pos_right heven_gt (twoStepNeg_pos hq _)))
  exact mul_lt_of_lt_one_right (qBinomRatio_pos (abs_neg_of_one_lt hq) _ _)
    ((div_lt_one hden_pos).mpr hnum_lt)

/-- Four-step odd-middle monotonicity at $-q$: under $1 < q$, $0 < q^4 - q^3 - q^2 - 1$, and
$2 \le n$, shifting $n \mapsto n + 4$ strictly increases
$\binom{n}{2\lfloor (\lfloor n/2 \rfloor - 1)/2 \rfloor + 1}_{(-q)^{-1}}$. -/
theorem qBinomRatio_neg_odd_lt_shift {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) {n : ℕ} (hn : 2 ≤ n) :
    qBinomRatio (-q) n (2 * ((n / 2 - 1) / 2) + 1) <
      qBinomRatio (-q) (n + 4) (2 * (((n + 4) / 2 - 1) / 2) + 1) := by
  obtain ⟨_, hq2⟩ := inv_cond_of_q4 hq hq4
  set k : ℕ := 2 * ((n / 2 - 1) / 2) + 1 with hk_def
  have hkn : k ≤ n := by omega
  rw [show 2 * (((n + 4) / 2 - 1) / 2) + 1 = k + 2 by omega, qBinomRatio_neg_shift_eq hq hkn]
  have hk_odd : Odd k := ⟨(n / 2 - 1) / 2, by omega⟩
  have hden_pos := mul_pos (twoStepNeg_pos hq k) (twoStepNeg_pos hq (n - k))
  have hden_lt : twoStepNeg q k * twoStepNeg q (n - k) <
      twoStepNeg q n * twoStepNeg q (n + 2) := by
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · have hm_odd : Odd (n - k) := by
        obtain ⟨a, ha⟩ := hn_even; obtain ⟨b, hb⟩ := hk_odd; exact ⟨a - b - 1, by omega⟩
      have hn2_even : Even (n + 2) := by obtain ⟨a, ha⟩ := hn_even; exact ⟨a + 1, by omega⟩
      have hden_lt1 : twoStepNeg q k * twoStepNeg q (n - k) < 1 :=
        (mul_le_mul_of_nonneg_left (twoStepNeg_odd_lt_one hq hm_odd).le
          (twoStepNeg_pos hq k).le).trans_lt (by linarith [twoStepNeg_odd_lt_one hq hk_odd])
      have ha := one_lt_twoStepNeg_even hq hq2 hn_even
      have hb := one_lt_twoStepNeg_even hq hq2 hn2_even
      exact hden_lt1.trans (by nlinarith)
    · obtain ⟨a, rfl⟩ := hn_odd
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
      rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hk_eq : k = 2 * r + 1 := by omega
        have hnum := twoStepNeg_odd_pair_lower hq hq4 r (4 * r + 3) ⟨2 * r + 1, by omega⟩
          (Or.inr rfl)
        have hupper := twoStepNeg_odd_even_upper hq r
        rw [show 2 * (r + r + 1) + 1 - k = 2 * r + 2 by rw [hk_eq]; omega, hk_eq,
          show 2 * (r + r + 1) + 1 = 4 * r + 3 by omega]
        linarith
      · have hk_eq : k = 2 * r + 1 := by omega
        have hnum := twoStepNeg_odd_pair_lower hq hq4 (r + 1) (4 * r + 5)
          ⟨2 * r + 2, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
        have hodd_le : twoStepNeg q (2 * r + 1) < twoStepNeg q (2 * r + 3) :=
          twoStepNeg_odd_strictMono hq ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (by omega)
        have hupper := twoStepNeg_odd_even_upper hq (r + 1)
        have hden_eq : twoStepNeg q k * twoStepNeg q (2 * (2 * r + 1 + 1) + 1 - k) <
            twoStepNeg q (2 * (r + 1) + 1) * twoStepNeg q (2 * (r + 1) + 2) := by
          rw [show 2 * (2 * r + 1 + 1) + 1 - k = 2 * r + 4 by rw [hk_eq]; omega, hk_eq,
            show 2 * (r + 1) + 1 = 2 * r + 3 by omega,
            show 2 * (r + 1) + 2 = 2 * r + 4 by omega]
          exact mul_lt_mul_of_pos_right hodd_le (twoStepNeg_pos hq _)
        rw [show 2 * (2 * r + 1 + 1) + 1 = 4 * r + 5 by omega] at hden_eq ⊢
        linarith
  exact lt_mul_of_one_lt_right (qBinomRatio_pos (abs_neg_of_one_lt hq) _ _)
    ((one_lt_div hden_pos).mpr hden_lt)

/-- Infinite lower sandwich at $-q$: under $1 < q$, $0 < q^4 - q^3 - q^2 - 1$, and $2 \le n$,
$\binom{n}{2\lfloor (\lfloor n/2 \rfloor - 1)/2 \rfloor + 1}_{(-q)^{-1}} <
\omega_\infty(-q)^{-1}$. -/
theorem qBinomRatio_neg_odd_mid_lt_inv_omegaInf {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) {n : ℕ} (hn : 2 ≤ n) :
    qBinomRatio (-q) n (2 * ((n / 2 - 1) / 2) + 1) < (omegaInf (-q))⁻¹ := by
  set k₀ : ℕ := 2 * ((n / 2 - 1) / 2) + 1 with hk₀_def
  have hk₀ : k₀ ≤ n := by omega
  have hk_eq : ∀ r : ℕ, 2 * (((n + 4 * r) / 2 - 1) / 2) + 1 = k₀ + 2 * r := fun r ↦ by
    rw [show n + 4 * r = n + 2 * (2 * r) by ring, Nat.add_mul_div_left _ _ zero_lt_two,
      show n / 2 + 2 * r - 1 = (n / 2 - 1) + 2 * r by omega,
      Nat.add_mul_div_left _ _ zero_lt_two]; omega
  let f : ℕ → ℝ := fun r ↦ qBinomRatio (-q) (n + 4 * r) (k₀ + 2 * r)
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun r ↦ by
    dsimp only [f]
    rw [← hk_eq r, show n + 4 * (r + 1) = (n + 4 * r) + 4 by omega, ← hk_eq (r + 1)]
    exact qBinomRatio_neg_odd_lt_shift hq hq4 (by omega)
  have hlim1 := (tendsto_qBinomRatio_neg_shift hq hk₀).comp (Filter.tendsto_add_atTop_nat 1)
  have hle1 : f 1 ≤ (omegaInf (-q))⁻¹ :=
    ge_of_tendsto hlim1 (Filter.Eventually.of_forall fun r ↦
      (hmono.monotone (show 1 ≤ r + 1 by omega) : f 1 ≤ f (r + 1)))
  exact (hmono Nat.zero_lt_one).trans_le hle1

/-- Infinite upper sandwich at $-q$: under $1 < q$ and $0 < q^4 - q^3 - q^2 - 1$, for all $n$,
$\omega_\infty(-q)^{-1} < \binom{n}{2\lfloor \lfloor n/2 \rfloor / 2 \rfloor}_{(-q)^{-1}}$. -/
theorem inv_omegaInf_neg_lt_qBinomRatio_neg_even_mid {q : ℝ} (hq : 1 < q)
    (hq4 : 0 < q ^ 4 - q ^ 3 - q ^ 2 - 1) (n : ℕ) :
    (omegaInf (-q))⁻¹ < qBinomRatio (-q) n (2 * ((n / 2) / 2)) := by
  set k₀ : ℕ := 2 * ((n / 2) / 2) with hk₀_def
  have hk₀ : k₀ ≤ n := by omega
  have hk_eq : ∀ r : ℕ, 2 * (((n + 4 * r) / 2) / 2) = k₀ + 2 * r := fun r ↦ by
    rw [show n + 4 * r = n + 2 * (2 * r) by ring, Nat.add_mul_div_left _ _ zero_lt_two,
      Nat.add_mul_div_left _ _ zero_lt_two]; omega
  let f : ℕ → ℝ := fun r ↦ qBinomRatio (-q) (n + 4 * r) (k₀ + 2 * r)
  have hanti : StrictAnti f := strictAnti_nat_of_succ_lt fun r ↦ by
    dsimp only [f]
    rw [← hk_eq r, show n + 4 * (r + 1) = (n + 4 * r) + 4 by omega, ← hk_eq (r + 1)]
    exact qBinomRatio_neg_even_shift_lt hq hq4 (n + 4 * r)
  have hlim1 := (tendsto_qBinomRatio_neg_shift hq hk₀).comp (Filter.tendsto_add_atTop_nat 1)
  have hle1 : (omegaInf (-q))⁻¹ ≤ f 1 :=
    le_of_tendsto hlim1 (Filter.Eventually.of_forall fun r ↦
      (hanti.antitone (show 1 ≤ r + 1 by omega) : f (r + 1) ≤ f 1))
  exact hle1.trans_lt (hanti Nat.zero_lt_one)

/-- Counterexample showing the necessity of $0 < q^4 - q^3 - q^2 - 1$: at $q = 3/2$,
$1 < \binom{4}{2}_{(-3/2)^{-1}} = 91/81$. -/
theorem one_lt_qBinomRatio_neg_three_halves_four_two :
    1 < qBinomRatio (-3 / 2 : ℝ) 4 2 := by
  rw [qBinomRatio_def]
  have h2 : omegaProd 2 (-3 / 2 : ℝ) = 25 / 27 := by
    rw [omegaProd_succ, omegaProd_one]; norm_num
  have h4 : omegaProd 4 (-3 / 2 : ℝ) = 25 / 27 * (35 / 27 * (65 / 81)) := by
    rw [omegaProd_succ 3, omegaProd_succ 2, h2]; norm_num
  rw [show (4 - 2 : ℕ) = 2 from rfl, h4, h2]; norm_num

end QBinomNeg

/-! ### Bounds for $\omega_n^-(\pm q)$ -/

section OmegaMinusBounds

private lemma one_add_sum_le_prod_one_add {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hs : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ ↦ hf i
    have hfn := hf n
    nlinarith

/-- Lower geometric-sum bound $(1 - q^{-(n+1)}) / (1 - q^{-1}) \le \omega_n^-(q)$ for $q > 1$. -/
theorem div_one_sub_inv_le_omegaMinusProd {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (1 - q⁻¹ ^ (n + 1)) / (1 - q⁻¹) ≤ omegaMinusProd n q := by
  have hx0 : 0 ≤ q⁻¹ := (inv_pos.mpr (by linarith)).le
  have hx1 : q⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hq).ne
  have hsum : 1 + ∑ i ∈ Finset.range n, q⁻¹ ^ (i + 1) = (1 - q⁻¹ ^ (n + 1)) / (1 - q⁻¹) := by
    have hgeom := geom_sum_eq hx1 (n + 1)
    rw [Finset.sum_range_succ', pow_zero, add_comm _ 1] at hgeom
    rw [hgeom, ← neg_div_neg_eq]; congr 1 <;> ring
  rw [← hsum, omegaMinusProd_def]
  exact one_add_sum_le_prod_one_add (fun i ↦ pow_nonneg hx0 (i + 1)) n

/-- Upper exponential bound
$\omega_n^-(q) \le \exp(q^{-1}(1 - q^{-n}) / (1 - q^{-1}))$ for $q > 1$. -/
theorem omegaMinusProd_le_exp {q : ℝ} (hq : 1 < q) (n : ℕ) :
    omegaMinusProd n q ≤ Real.exp (q⁻¹ * (1 - q⁻¹ ^ n) / (1 - q⁻¹)) := by
  have hx1 : q⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hq).ne
  rw [omegaMinusProd_def]
  have hprod : ∏ i ∈ Finset.range n, (1 + q⁻¹ ^ (i + 1)) ≤
      ∏ i ∈ Finset.range n, Real.exp (q⁻¹ ^ (i + 1)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
      by rw [add_comm 1]; exact Real.add_one_le_exp _
  have hsum : ∑ i ∈ Finset.range n, q⁻¹ ^ (i + 1) = q⁻¹ * (1 - q⁻¹ ^ n) / (1 - q⁻¹) := by
    have h1 : ∑ i ∈ Finset.range n, q⁻¹ ^ (i + 1) = q⁻¹ * ∑ i ∈ Finset.range n, q⁻¹ ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' q⁻¹ i
    rw [h1, geom_sum_eq hx1 n, show (q⁻¹ ^ n - 1) / (q⁻¹ - 1) = (1 - q⁻¹ ^ n) / (1 - q⁻¹) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring, mul_div_assoc']
  exact hprod.trans_eq (by rw [← Real.exp_sum, hsum])

/-- For all $q > 1$ and $n \in \mathbb{N}$, $\omega_n^-(-q) \le 1$. -/
theorem omegaMinusProd_neg_le_one {q : ℝ} (hq : 1 < q) (n : ℕ) :
    omegaMinusProd n (-q) ≤ 1 := by
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have heven : ∀ m : ℕ, omegaMinusProd (2 * m) (-q) ≤ 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, omegaMinusProd_succ, omegaMinusProd_succ,
        mul_assoc, neg_inv_pow_odd q m, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        neg_inv_pow_even q (m + 1), ← sub_eq_add_neg]
      have hpos := omegaMinusProd_pos_of_lt_neg_one (neg_lt_neg hq) (2 * m)
      have hlt : (1 - q⁻¹ ^ (2 * m + 1)) * (1 + q⁻¹ ^ (2 * (m + 1))) < 1 := by
        simpa [Nat.mul_add] using two_step_odd_lt_one hx0 hx1 (2 * m + 1)
      nlinarith
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa [two_mul] using heven m
  · rw [omegaMinusProd_succ, neg_inv_pow_odd q m, ← sub_eq_add_neg]
    have hpos : 0 ≤ 1 - q⁻¹ ^ (2 * m + 1) :=
      (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega))).le
    exact (mul_le_mul_of_nonneg_right (heven m) hpos).trans
      (by linarith [pow_nonneg hx0.le (2 * m + 1)])

/-- Under the sharp threshold $0 \le q^3 - q^2 - 1$ ($q > 1$),
$1 - q^{-1} \le \omega_n^-(-q)$ for all $n \in \mathbb{N}$. -/
theorem one_sub_inv_le_omegaMinusProd_neg {q : ℝ} (hq : 1 < q)
    (hq3 : 0 ≤ q ^ 3 - q ^ 2 - 1) (n : ℕ) : 1 - q⁻¹ ≤ omegaMinusProd n (-q) := by
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hx3 : 0 ≤ 1 - q⁻¹ - q⁻¹ ^ 3 := by
    have hq0 : q ≠ 0 := by linarith
    rw [show 1 - q⁻¹ - q⁻¹ ^ 3 = (q ^ 3 - q ^ 2 - 1) / q ^ 3 by field_simp [hq0]]
    positivity
  cases n with
  | zero => simp; linarith
  | succ m =>
    let P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 + (-q)⁻¹ ^ (j + 2))
    have hsplit : omegaMinusProd (m + 1) (-q) = (1 - q⁻¹) * P m := by
      rw [omegaMinusProd_def, Finset.prod_range_succ', pow_one, inv_neg, ← sub_eq_add_neg,
        mul_comm]
      simp only [P, inv_neg]
    have hP_even : ∀ t : ℕ, 1 ≤ P (2 * t) := fun t ↦ by
      induction t with
      | zero => simp [P]
      | succ t ih =>
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
        dsimp only [P]
        rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc,
          show 2 * t + 2 = 2 * (t + 1) by omega, neg_inv_pow_even q (t + 1),
          show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, neg_inv_pow_odd q (t + 1),
          ← sub_eq_add_neg]
        have hstep : 1 ≤ (1 + q⁻¹ ^ (2 * (t + 1))) * (1 - q⁻¹ ^ (2 * (t + 1) + 1)) := by
          rw [show (1 + q⁻¹ ^ (2 * (t + 1))) * (1 - q⁻¹ ^ (2 * (t + 1) + 1)) =
              1 + q⁻¹ ^ (2 * (t + 1)) * (1 - q⁻¹ - q⁻¹ ^ (2 * (t + 1) + 1)) by
            rw [pow_succ q⁻¹ (2 * (t + 1))]; ring]
          have hpow := pow_le_pow_of_le_one hx0.le hx1.le (by omega : 3 ≤ 2 * (t + 1) + 1)
          have hfac : 0 ≤ q⁻¹ ^ (2 * (t + 1)) * (1 - q⁻¹ - q⁻¹ ^ (2 * (t + 1) + 1)) :=
            mul_nonneg (pow_nonneg hx0.le _) (by linarith)
          linarith
        exact one_le_mul_of_one_le_of_one_le ih hstep
    have hP : 1 ≤ P m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · simpa [two_mul] using hP_even t
      · dsimp only [P]
        rw [Finset.prod_range_succ, show 2 * t + 2 = 2 * (t + 1) by omega,
          neg_inv_pow_even q (t + 1)]
        exact one_le_mul_of_one_le_of_one_le (hP_even t)
          (by linarith [pow_nonneg hx0.le (2 * (t + 1))])
    rw [hsplit]
    exact le_mul_of_one_le_right (sub_pos.mpr hx1).le hP

/-- Counterexample showing the necessity of $0 \le q^3 - q^2 - 1$: at $q = 6/5$,
$\omega_3^-(-6/5) < 1 - (6/5)^{-1}$. -/
theorem omegaMinusProd_three_neg_six_fifths_lt :
    omegaMinusProd 3 (-6 / 5 : ℝ) < 1 - (6 / 5 : ℝ)⁻¹ := by
  rw [omegaMinusProd_succ, omegaMinusProd_succ, omegaMinusProd_one]; norm_num

end OmegaMinusBounds

/-! ### Product-ratio bounds and four-factor ratio bound -/

section ProductRatios

private lemma intervalIntegral_rpow_neg {q : ℝ} (hq : 1 < q) (u v : ℝ) :
    ∫ x in u..v, q ^ (-x) = (q ^ (-u) - q ^ (-v)) / Real.log q := by
  have hq0 : 0 < q := by linarith
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  rw [show (fun x : ℝ ↦ q ^ (-x)) = fun x : ℝ ↦ Real.exp (-x * Real.log q) from funext
    fun x ↦ by rw [Real.rpow_def_of_pos hq0, mul_comm]]
  let F : ℝ → ℝ := fun x ↦ -Real.exp (-x * Real.log q) / Real.log q
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt F (Real.exp (-x * Real.log q)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * Real.log q) (-Real.log q) x := by
      simpa using ((hasDerivAt_id x).neg.mul_const (Real.log q))
    convert (h1.exp.neg).div_const (Real.log q) using 1
    field_simp [hlog]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x * Real.log q))
      MeasureTheory.volume u v :=
    (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).intervalIntegrable u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, mul_comm (Real.log q) (-u),
    mul_comm (Real.log q) (-v)]
  ring

/-- Integral lower bound $q^{-i} \le \int_{i-1}^i q^{-x}\,dx$ for $q > 1$ and $1 \le i$. -/
theorem inv_pow_le_intervalIntegral_rpow_neg {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 1 ≤ i) :
    q⁻¹ ^ i ≤ ∫ x in ((i - 1 : ℕ) : ℝ)..(i : ℝ), q ^ (-x) := by
  have hq0 : 0 < q := by linarith
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ q⁻¹ ^ i)
      MeasureTheory.volume ((i - 1 : ℕ) : ℝ) (i : ℝ) := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ q ^ (-x))
      MeasureTheory.volume ((i - 1 : ℕ) : ℝ) (i : ℝ) := by
    rw [show (fun x : ℝ ↦ q ^ (-x)) = fun x : ℝ ↦ Real.exp (-x * Real.log q) from funext
      fun x ↦ by rw [Real.rpow_def_of_pos hq0, mul_comm]]
    exact (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).intervalIntegrable _ _
  have hmono : ∫ _ in ((i - 1 : ℕ) : ℝ)..(i : ℝ), q⁻¹ ^ i ≤
      ∫ x in ((i - 1 : ℕ) : ℝ)..(i : ℝ), q ^ (-x) := by
    refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.sub_le i 1) hint1 hint2
      fun x hx ↦ ?_
    rw [show q⁻¹ ^ i = q ^ (-(i : ℝ)) by rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [hx.2])
  have hconst : ∫ _ in ((i - 1 : ℕ) : ℝ)..(i : ℝ), q⁻¹ ^ i = q⁻¹ ^ i := by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (i : ℝ) - ((i - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hi, Nat.cast_one]; ring, one_mul]
  exact hconst ▸ hmono

/-- Strict separation $1 - q^{-a}/\log q < 1 - (q^{-a} - q^{-b})/\log q$ for $q > 1$. -/
theorem one_sub_inv_pow_div_log_lt_sub_div_log {q : ℝ} (hq : 1 < q) (a b : ℕ) :
    1 - q⁻¹ ^ a / Real.log q < 1 - (q⁻¹ ^ a - q⁻¹ ^ b) / Real.log q := by
  have hdiv : 0 < q⁻¹ ^ b / Real.log q :=
    div_pos (pow_pos (inv_pos.mpr (by linarith)) b) (Real.log_pos hq)
  rw [sub_div]; linarith

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (n : ℕ) : 1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hs : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ ↦ hf0 i
    have h1fn : 0 ≤ 1 - f n := sub_nonneg.mpr (hf1 n)
    have hfn := hf0 n
    nlinarith

private lemma omegaProd_div_eq_prod {q : ℝ} (hq : 1 < |q|) {a b : ℕ} (hab : a ≤ b) :
    omegaProd b q / omegaProd a q = ∏ j ∈ Finset.range (b - a), (1 - q⁻¹ ^ (a + j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, omegaProd_def, omegaProd_def, Finset.prod_range_add]
  have ha0 : (∏ i ∈ Finset.range a, (1 - q⁻¹ ^ (i + 1))) ≠ 0 := by
    rw [← omegaProd_def]; exact omegaProd_ne_zero hq a
  rw [mul_div_cancel_left₀ _ ha0]

/-- Integral-comparison lower bound for positive-base product ratios: for $q > 1$ and $a \le b$,
$1 - (q^{-a} - q^{-b}) / \log q \le \omega_b(q) / \omega_a(q)$. -/
theorem one_sub_inv_pow_sub_div_log_le_omegaProd_div {q : ℝ} (hq : 1 < q) {a b : ℕ}
    (hab : a ≤ b) :
    1 - (q⁻¹ ^ a - q⁻¹ ^ b) / Real.log q ≤ omegaProd b q / omegaProd a q := by
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rw [omegaProd_div_eq_prod (hq.trans_le (le_abs_self q)) hab]
  have hprod := one_sub_sum_le_prod_one_sub (f := fun j ↦ q⁻¹ ^ (a + j + 1))
    (fun j ↦ pow_nonneg hx0.le _) (fun j ↦ pow_le_one₀ hx0.le hx1.le) (b - a)
  have hsum : ∑ j ∈ Finset.range (b - a), q⁻¹ ^ (a + j + 1) ≤
      (q⁻¹ ^ a - q⁻¹ ^ b) / Real.log q := by
    have hterm : ∀ j : ℕ, q⁻¹ ^ (a + j + 1) ≤
        (q⁻¹ ^ (a + j) - q⁻¹ ^ (a + (j + 1))) / Real.log q := fun j ↦ by
      have hi := inv_pow_le_intervalIntegral_rpow_neg hq (by omega : 1 ≤ a + j + 1)
      rw [show a + j + 1 - 1 = a + j by omega,
        intervalIntegral_rpow_neg hq ((a + j : ℕ) : ℝ) ((a + j + 1 : ℕ) : ℝ)] at hi
      have hp : ∀ k : ℕ, q ^ (-(k : ℝ)) = q⁻¹ ^ k := fun k ↦ by
        rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
      rwa [hp (a + j), show ((a + j + 1 : ℕ) : ℝ) = ((a + (j + 1) : ℕ) : ℝ) by push_cast; ring,
        hp (a + (j + 1))] at hi
    calc ∑ j ∈ Finset.range (b - a), q⁻¹ ^ (a + j + 1)
        ≤ ∑ j ∈ Finset.range (b - a),
            (q⁻¹ ^ (a + j) / Real.log q - q⁻¹ ^ (a + (j + 1)) / Real.log q) :=
          Finset.sum_le_sum fun j _ ↦ by rw [← sub_div]; exact hterm j
      _ = q⁻¹ ^ a / Real.log q - q⁻¹ ^ (a + (b - a)) / Real.log q := by
          simpa using Finset.sum_range_sub' (fun k ↦ q⁻¹ ^ (a + k) / Real.log q) (b - a)
      _ = (q⁻¹ ^ a - q⁻¹ ^ b) / Real.log q := by rw [Nat.add_sub_of_le hab, sub_div]
  linarith

/-- Upper bound $\omega_b(q) / \omega_a(q) \le 1$ for $q > 1$ and $a \le b$. -/
theorem omegaProd_div_le_one {q : ℝ} (hq : 1 < q) {a b : ℕ} (hab : a ≤ b) :
    omegaProd b q / omegaProd a q ≤ 1 :=
  (div_le_one (omegaProd_pos hq a)).mpr ((strictAnti_omegaProd hq).antitone hab)

/-- Strict lower bound $1 - q^{-a} / \log q < \omega_b(q) / \omega_a(q)$ for $q > 1$ and
$a \le b$. -/
theorem one_sub_inv_pow_div_log_lt_omegaProd_div {q : ℝ} (hq : 1 < q) {a b : ℕ}
    (hab : a ≤ b) : 1 - q⁻¹ ^ a / Real.log q < omegaProd b q / omegaProd a q :=
  (one_sub_inv_pow_div_log_lt_sub_div_log hq a b).trans_le
    (one_sub_inv_pow_sub_div_log_le_omegaProd_div hq hab)

private lemma prod_neg_even_start_le_one {q : ℝ} (hq : 1 < q) :
    ∀ d s : ℕ, Even s → ∏ j ∈ Finset.range d, (1 - (-q)⁻¹ ^ (s + j)) ≤ 1 := by
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s hs; obtain ⟨r, rfl⟩ := hs
    rcases d with _ | _ | d
    · simp
    · rw [Finset.prod_range_one, add_zero, show r + r = 2 * r by omega, neg_inv_pow_even q r]
      exact sub_le_self _ (pow_nonneg hx0.le _)
    · rw [show d + 1 + 1 = 2 + d by omega, Finset.prod_range_add, Finset.prod_range_succ,
        Finset.prod_range_one, add_zero]
      have hpair : (1 - (-q)⁻¹ ^ (r + r)) * (1 - (-q)⁻¹ ^ (r + r + 1)) ≤ 1 := by
        rw [show r + r = 2 * r by omega, neg_inv_pow_even q r, neg_inv_pow_odd q r,
          sub_neg_eq_add]
        exact (two_step_odd_lt_one hx0 hx1 (2 * r)).le
      have htail : ∏ x ∈ Finset.range d, (1 - (-q)⁻¹ ^ (r + r + (2 + x))) ≤ 1 :=
        (ih d (by omega) (r + r + 2) ⟨r + 1, by omega⟩).trans_eq'
          (Finset.prod_congr rfl fun j _ ↦ by ring_nf)
      have htail_pos : 0 ≤ ∏ x ∈ Finset.range d, (1 - (-q)⁻¹ ^ (r + r + (2 + x))) := by
        refine Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ((le_abs_self _).trans_lt ?_).le
        rw [abs_pow, abs_inv, abs_neg, abs_of_pos (by linarith)]
        exact pow_lt_one₀ hx0.le hx1 (by omega)
      exact (mul_le_mul_of_nonneg_right hpair htail_pos).trans (by linarith)

private lemma one_le_prod_neg_odd_start {q : ℝ} (hq : 1 < q) (hq4 : 1 ≤ q ^ 3 * (q - 1)) :
    ∀ d s : ℕ, Odd s → 3 ≤ s → 1 ≤ ∏ j ∈ Finset.range d, (1 - (-q)⁻¹ ^ (s + j)) := by
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hx4 : 0 ≤ 1 - q⁻¹ - q⁻¹ ^ 4 := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
    rw [show 1 - q⁻¹ - q⁻¹ ^ 4 = (q ^ 3 * (q - 1) - 1) / q ^ 4 by field_simp [hq0]]
    positivity
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s hs hs3; obtain ⟨r, rfl⟩ := hs
    rcases d with _ | _ | d
    · simp
    · rw [Finset.prod_range_one, add_zero, neg_inv_pow_odd q r, sub_neg_eq_add]
      exact le_add_of_nonneg_right (pow_nonneg hx0.le (2 * r + 1))
    · rw [show d + 1 + 1 = 2 + d by omega, Finset.prod_range_add, Finset.prod_range_succ,
        Finset.prod_range_one, add_zero]
      have hpair : 1 ≤ (1 - (-q)⁻¹ ^ (2 * r + 1)) * (1 - (-q)⁻¹ ^ (2 * r + 1 + 1)) := by
        rw [neg_inv_pow_odd q r, sub_neg_eq_add, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
          neg_inv_pow_even q (r + 1), show (1 + q⁻¹ ^ (2 * r + 1)) * (1 - q⁻¹ ^ (2 * (r + 1))) =
            1 + q⁻¹ ^ (2 * r + 1) * (1 - q⁻¹ - q⁻¹ ^ (2 * (r + 1))) by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ q⁻¹ (2 * r + 1)]; ring]
        have hpow := pow_le_pow_of_le_one hx0.le hx1.le (by omega : 4 ≤ 2 * (r + 1))
        have hsub : 0 ≤ 1 - q⁻¹ - q⁻¹ ^ (2 * (r + 1)) := hx4.trans (sub_le_sub_left hpow _)
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hx0.le (2 * r + 1)) hsub)
      have htail : 1 ≤ ∏ x ∈ Finset.range d, (1 - (-q)⁻¹ ^ (2 * r + 1 + (2 + x))) :=
        (ih d (by omega) (2 * (r + 1) + 1) ⟨r + 1, rfl⟩ (by omega)).trans_eq
          (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
      exact one_le_mul_of_one_le_of_one_le hpair htail

/-- Upper bound $\omega_b(-q) / \omega_a(-q) \le 1 + q^{-(a+1)}$ for all $q > 1$ and $a \le b$. -/
theorem omegaProd_neg_div_le_one_add_inv_pow {q : ℝ} (hq : 1 < q) {a b : ℕ} (hab : a ≤ b) :
    omegaProd b (-q) / omegaProd a (-q) ≤ 1 + q⁻¹ ^ (a + 1) := by
  have hqabs := abs_neg_of_one_lt hq
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  rw [omegaProd_div_eq_prod hqabs hab,
    Finset.prod_congr rfl fun j _ ↦ show 1 - (-q)⁻¹ ^ (a + j + 1) = 1 - (-q)⁻¹ ^ (a + 1 + j) by
      congr 2; omega]
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · cases hd : b - a with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      linarith [pow_nonneg hx0.le (a + 1)]
    | succ d' =>
      rw [Finset.prod_range_succ', add_zero, show a + 1 = 2 * r + 1 by omega,
        neg_inv_pow_odd q r, sub_neg_eq_add]
      have htail : ∏ x ∈ Finset.range d', (1 - (-q)⁻¹ ^ (2 * r + 1 + (x + 1))) ≤ 1 :=
        (prod_neg_even_start_le_one hq d' (2 * (r + 1)) ⟨r + 1, by omega⟩).trans_eq'
          (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
      exact (mul_le_mul_of_nonneg_right htail (by positivity)).trans (by linarith)
  · exact (prod_neg_even_start_le_one hq (b - a) (a + 1) ⟨r + 1, by omega⟩).trans
      (by linarith [pow_nonneg hx0.le (a + 1)])

/-- Upper bound $\omega_b(-q) / \omega_a(-q) \le 1 + q^{-2}$ for all $q > 1$ and
$1 \le a \le b$. -/
theorem omegaProd_neg_div_le_one_add_inv_sq {q : ℝ} (hq : 1 < q) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    omegaProd b (-q) / omegaProd a (-q) ≤ 1 + q⁻¹ ^ 2 := by
  have hle := pow_le_pow_of_le_one (inv_pos.mpr (by linarith : 0 < q)).le
    (inv_lt_one_of_one_lt₀ hq).le (by omega : 2 ≤ a + 1)
  exact (omegaProd_neg_div_le_one_add_inv_pow hq hab).trans (by linarith)

/-- Under the sharp threshold $1 \le q^3(q - 1)$ ($q > 1$) and $1 \le a \le b$,
$1 - q^{-(a+1)} \le \omega_b(-q) / \omega_a(-q)$. -/
theorem one_sub_inv_pow_le_omegaProd_neg_div {q : ℝ} (hq : 1 < q)
    (hq4 : 1 ≤ q ^ 3 * (q - 1)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    1 - q⁻¹ ^ (a + 1) ≤ omegaProd b (-q) / omegaProd a (-q) := by
  have hqabs := abs_neg_of_one_lt hq
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rw [omegaProd_div_eq_prod hqabs hab,
    Finset.prod_congr rfl fun j _ ↦ show 1 - (-q)⁻¹ ^ (a + j + 1) = 1 - (-q)⁻¹ ^ (a + 1 + j) by
      congr 2; omega]
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h1 := one_le_prod_neg_odd_start hq hq4 (b - a) (a + 1) ⟨r, by omega⟩ (by omega)
    linarith [pow_nonneg hx0.le (a + 1)]
  · cases hd : b - a with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact sub_le_self _ (pow_nonneg hx0.le _)
    | succ d' =>
      rw [Finset.prod_range_succ', add_zero, show a + 1 = 2 * (r + 1) by omega,
        neg_inv_pow_even q (r + 1)]
      have htail : 1 ≤ ∏ x ∈ Finset.range d', (1 - (-q)⁻¹ ^ (2 * (r + 1) + (x + 1))) :=
        (one_le_prod_neg_odd_start hq hq4 d' (2 * (r + 1) + 1) ⟨r + 1, rfl⟩ (by omega)).trans_eq
          (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
      have hpos : 0 ≤ 1 - q⁻¹ ^ (2 * (r + 1)) := sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)
      simpa [hr, show 2 * r + 1 + 1 = 2 * (r + 1) by omega] using le_mul_of_one_le_left hpos htail

/-- Under the sharp threshold $1 \le q^3(q - 1)$ ($q > 1$) and $1 \le a \le b$,
$1 - q^{-2} \le \omega_b(-q) / \omega_a(-q)$. -/
theorem one_sub_inv_sq_le_omegaProd_neg_div {q : ℝ} (hq : 1 < q)
    (hq4 : 1 ≤ q ^ 3 * (q - 1)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    1 - q⁻¹ ^ 2 ≤ omegaProd b (-q) / omegaProd a (-q) := by
  have hle := pow_le_pow_of_le_one (inv_pos.mpr (by linarith : 0 < q)).le
    (inv_lt_one_of_one_lt₀ hq).le (by omega : 2 ≤ a + 1)
  exact (by linarith : 1 - q⁻¹ ^ 2 ≤ 1 - q⁻¹ ^ (a + 1)).trans
    (one_sub_inv_pow_le_omegaProd_neg_div hq hq4 ha hab)

/-- Counterexample showing the necessity of $1 \le q^3(q - 1)$: at $q = 5/4$, $a = 1$, $b = 4$,
$\omega_4(-5/4) / \omega_1(-5/4) < 1 - (5/4)^{-2}$. -/
theorem omegaProd_four_div_one_neg_five_fourths_lt :
    omegaProd 4 (-5 / 4 : ℝ) / omegaProd 1 (-5 / 4 : ℝ) < 1 - (5 / 4 : ℝ)⁻¹ ^ 2 := by
  have h1 : omegaProd 1 (-5 / 4 : ℝ) = 9 / 5 := by rw [omegaProd_one]; norm_num
  have h4 : omegaProd 4 (-5 / 4 : ℝ) = (9 / 5) * (9 / 25) * (189 / 125) * (369 / 625) := by
    rw [omegaProd_succ 3, omegaProd_succ 2, omegaProd_succ 1, h1]; norm_num
  rw [h4, h1]; norm_num

/-- Four-factor product ratio lower bound: for $q > 1$, $a > 0$, $b > 0$, and $a + b < m$,
$1 - (q \log q)^{-1} <
\frac{\omega_{m - a}(q)\,\omega_{m - b}(q)}{\omega_{m - a - b}(q)\,\omega_m(q)}$. -/
theorem one_sub_mul_log_inv_lt_omegaProd_four_ratio {q : ℝ} (hq : 1 < q) {a b m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habm : a + b < m) :
    1 - (q * Real.log q)⁻¹ <
      (omegaProd (m - a) q * omegaProd (m - b) q) /
        (omegaProd (m - a - b) q * omegaProd m q) := by
  have hq0 : 0 < q := by linarith
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hp_pos : ∀ k : ℕ, 0 < omegaProd k q := omegaProd_pos hq
  by_cases hm1 : m = a + b + 1
  · subst hm1
    rw [show a + b + 1 - a = b + 1 by omega, show a + b + 1 - b = a + 1 by omega,
      show b + 1 - b = 1 by omega]
    have hmul_lt : omegaInf q * omegaProd (a + b + 1) q <
        omegaProd (b + 1) q * omegaProd (a + 1) q :=
      (mul_lt_mul_of_pos_right (omegaInf_lt_omegaProd hq (b + 1)) (hp_pos _)).trans
        (mul_lt_mul_of_pos_left (strictAnti_omegaProd hq (by omega)) (hp_pos _))
    have hratio : omegaInf q / omegaProd 1 q <
        (omegaProd (b + 1) q * omegaProd (a + 1) q) /
          (omegaProd 1 q * omegaProd (a + b + 1) q) := by
      rw [div_lt_div_iff₀ (hp_pos 1) (mul_pos (hp_pos 1) (hp_pos (a + b + 1)))]
      calc omegaInf q * (omegaProd 1 q * omegaProd (a + b + 1) q)
          = omegaProd 1 q * (omegaInf q * omegaProd (a + b + 1) q) := by ring
        _ < omegaProd 1 q * (omegaProd (b + 1) q * omegaProd (a + 1) q) :=
            mul_lt_mul_of_pos_left hmul_lt (hp_pos 1)
        _ = omegaProd (b + 1) q * omegaProd (a + 1) q * omegaProd 1 q := by ring
    have hlow : (1 - q⁻¹ - q⁻¹ ^ 2) / (1 - q⁻¹) < omegaInf q / omegaProd 1 q := by
      rw [omegaProd_one]
      exact div_lt_div_of_pos_right (one_sub_inv_sub_inv_sq_lt_omegaInf hq)
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
    have halg : 1 - (q * Real.log q)⁻¹ ≤ (1 - q⁻¹ - q⁻¹ ^ 2) / (1 - q⁻¹) := by
      have hqlog : (q * (q - 1))⁻¹ ≤ (q * Real.log q)⁻¹ := by
        rw [inv_le_inv₀ (mul_pos hq0 (sub_pos.mpr hq)) (mul_pos hq0 hlog_pos)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq0) hq0.le
      have heq : 1 - (q * (q - 1))⁻¹ = (1 - q⁻¹ - q⁻¹ ^ 2) / (1 - q⁻¹) := by
        field_simp [hq0.ne', (sub_pos.mpr hq).ne']
      linarith
    exact halg.trans_lt (hlow.trans hratio)
  · have hm2 : 2 ≤ m - a - b := by omega
    have hmb : omegaProd m q < omegaProd (m - b) q := strictAnti_omegaProd hq (by omega)
    have hratio1 : omegaProd (m - a) q / omegaProd (m - a - b) q <
        (omegaProd (m - a) q * omegaProd (m - b) q) /
          (omegaProd (m - a - b) q * omegaProd m q) := by
      rw [div_lt_div_iff₀ (hp_pos _) (mul_pos (hp_pos _) (hp_pos _))]
      have h1 := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left hmb (hp_pos (m - a - b))) (hp_pos (m - a))
      linarith
    have hlow := one_sub_inv_pow_div_log_lt_omegaProd_div hq (by omega : m - a - b ≤ m - a)
    have hpow_le := pow_le_pow_of_le_one (inv_pos.mpr hq0).le (inv_lt_one_of_one_lt₀ hq).le hm2
    have hpow_lt : q⁻¹ ^ 2 < q⁻¹ := by
      simpa using pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr hq0)
        (inv_lt_one_of_one_lt₀ hq) one_lt_two
    have hcmp : 1 - (q * Real.log q)⁻¹ < 1 - q⁻¹ ^ (m - a - b) / Real.log q := by
      rw [show (q * Real.log q)⁻¹ = q⁻¹ / Real.log q by rw [mul_inv, div_eq_mul_inv]]
      linarith [div_lt_div_of_pos_right (hpow_le.trans_lt hpow_lt) hlog_pos]
    exact hcmp.trans (hlow.trans hratio1)

end ProductRatios

end QCalculus
