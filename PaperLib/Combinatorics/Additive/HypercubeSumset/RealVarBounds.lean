module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-Variable Exponent and Analytic Bounds for the BKMP Inequality

This module collects the exponent functions and real-analytic bounds underlying the
Brown–Keane–Moran–Pearce (Landau–Logan–Shepp) real-variable inequality (`Real.bkmp_ineq`):

1. **Exponents**: `Real.bkmpExp r = Real.log (r + 1) / (r * Real.log 2)` and its reciprocal
   `Real.pExp r = r * Real.log 2 / Real.log (r + 1)`, with monotonicity, positivity, rational
   enclosures, and `2 ^ (n / pExp n) = n + 1`.
2. **Coefficient inequalities**: polynomial/exponent bounds `Real.pExp_const_v2`,
   `Real.pExp_const_v3`, `Real.pExp_const_v4`, and `Real.pExp_const_v5` comparing `pExp r` with
   `pExp (r - 1)`.
3. **Logarithmic endpoint bound**: `Real.const_H_u_log_bound`, showing that for `3 ≤ r` and
   `u ∈ (0, 1]`, the derivative of `(1 + u * (1 + u ^ q) ^ (t / q)) / (1 + u ^ p) ^ ((t + 1) / p)`
   is nonpositive for `t ≤ r - 1`.

## Main declarations

* `Real.bkmpExp`, `Real.bkmpExp_def`, `Real.bkmpExp_pos`, `Real.bkmpExp_le_one`,
  `Real.bkmpExp_antitone_le`, `Real.bkmpExp_eq_inv_pExp`
* `Real.pExp`, `Real.pExp_def`, `Real.pExp_one`, `Real.pExp_three`, `Real.pExp_two_bounds`,
  `Real.pExp_pos`, `Real.one_lt_pExp`, `Real.pExp_lt_self`, `Real.pExp_strictMono`,
  `Real.pExp_lt_two_mul_prev`, `Real.two_pow_div_pExp`
* `Real.pExp_const_v2`, `Real.pExp_const_v3`, `Real.pExp_const_v4`, `Real.pExp_const_v5`
* `Real.const_H_u_log_bound`
-/

@[expose] public section

namespace Real

/-- The BKMP exponent `γ(r) := Real.log (r + 1) / (r * Real.log 2)`. -/
noncomputable def bkmpExp (r : ℕ) : ℝ :=
  Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)

/-- Definitional unfolding of `Real.bkmpExp`. -/
theorem bkmpExp_def (r : ℕ) :
    bkmpExp r = Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2) :=
  rfl

/-- Reciprocal BKMP exponent `p(r) := r * Real.log 2 / Real.log (r + 1)`. -/
noncomputable def pExp (r : ℕ) : ℝ :=
  (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1)

/-- Definitional unfolding of `Real.pExp`. -/
theorem pExp_def (r : ℕ) :
    pExp r = (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) :=
  rfl

/-- `Real.bkmpExp r` is the reciprocal of `Real.pExp r`. -/
theorem bkmpExp_eq_inv_pExp (r : ℕ) : bkmpExp r = (pExp r)⁻¹ := by
  rw [bkmpExp_def, pExp_def, inv_div]

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_succ_pos (r : ℕ) (hr : 1 ≤ r) : (0 : ℝ) < Real.log ((r : ℝ) + 1) := by
  apply Real.log_pos
  have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

private lemma succ_lt_two_pow {r : ℕ} (hr : 2 ≤ r) : r + 1 < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hk1 : 2 * (k + 1) < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
    calc
      k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ < 2 * 2 ^ k := hk1
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For `1 ≤ r`, `Real.bkmpExp r` is strictly positive. -/
theorem bkmpExp_pos (r : ℕ) (hr : 1 ≤ r) : 0 < bkmpExp r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [bkmpExp_def]
  exact div_pos (log_succ_pos r hr) (mul_pos hr_pos log_two_pos)

/-- For `1 ≤ r`, `Real.bkmpExp r ≤ 1`. -/
theorem bkmpExp_le_one (r : ℕ) (hr : 1 ≤ r) : bkmpExp r ≤ 1 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [bkmpExp_def, div_le_one (mul_pos hr_pos log_two_pos),
    ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  apply Real.log_le_log (by positivity)
  have h2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := r))
  calc
    (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ r := h2
    _ = (2 : ℝ) ^ (r : ℝ) := (Real.rpow_natCast 2 r).symm

/-- Exact value `Real.pExp 1 = 1`. -/
theorem pExp_one : pExp 1 = 1 := by
  simp only [pExp_def, Nat.cast_one, one_mul]
  norm_num

/-- For `1 ≤ r`, `Real.pExp r` is strictly positive. -/
theorem pExp_pos {r : ℕ} (hr : 1 ≤ r) : 0 < pExp r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [pExp_def]
  exact div_pos (mul_pos hr_pos log_two_pos) (log_succ_pos r hr)

/-- For `2 ≤ r`, `1 < Real.pExp r`. -/
theorem one_lt_pExp {r : ℕ} (hr : 2 ≤ r) : 1 < pExp r := by
  rw [pExp_def, one_lt_div (log_succ_pos r (by omega)),
    ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  apply Real.log_lt_log (by positivity)
  have hreal : ((r + 1 : ℕ) : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast succ_lt_two_pow hr
  calc
    (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    _ < (2 : ℝ) ^ r := hreal
    _ = (2 : ℝ) ^ (r : ℝ) := (Real.rpow_natCast 2 r).symm

/-- For `2 ≤ r`, `Real.pExp r < r`. -/
theorem pExp_lt_self {r : ℕ} (hr : 2 ≤ r) : pExp r < r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 1 ≤ r)
  have hlog : Real.log 2 < Real.log ((r : ℝ) + 1) := by
    apply Real.log_lt_log (by norm_num)
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [pExp_def, div_lt_iff₀ (log_succ_pos r (by omega))]
  exact mul_lt_mul_of_pos_left hlog hr_pos

private lemma pExp_prev_eq {r : ℕ} (hr : 2 ≤ r) :
    pExp (r - 1) = ((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ) := by
  rw [pExp_def]
  have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    have : 1 ≤ r := by omega
    push_cast [this]; ring
  rw [h1]; congr 2; ring

/-- Strict monotonicity of `Real.pExp` on `[1, ∞)`: `pExp r < pExp (r + 1)` for `1 ≤ r`. -/
theorem pExp_strictMono {r : ℕ} (hr : 1 ≤ r) : pExp r < pExp (r + 1) := by
  have hlog1 := log_succ_pos r hr
  have hlog2 := log_succ_pos (r + 1) (by omega)
  rw [pExp_def, pExp_def, div_lt_div_iff₀ hlog1 hlog2]
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1) < 1 / ((r : ℝ) + 1) := by
    have hdiv : ((r : ℝ) + 2) / ((r : ℝ) + 1) = 1 + 1 / ((r : ℝ) + 1) := by field_simp; ring
    rw [← Real.log_div (by linarith) (by linarith), hdiv]
    have hne : 1 + 1 / ((r : ℝ) + 1) ≠ 1 := ne_of_gt (lt_add_of_pos_right 1 (by positivity))
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((r : ℝ) + 1)) hne]
  have h2 : 1 ≤ Real.log ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < (r : ℝ) + 1)
    have hinv : 1 - ((r : ℝ) + 1)⁻¹ + 1 / ((r : ℝ) + 1) = 1 := by ring
    linarith
  have hdiff : (r : ℝ) * (Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1)) <
      Real.log ((r : ℝ) + 1) := by
    calc
      (r : ℝ) * (Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1))
          < (r : ℝ) * (1 / ((r : ℝ) + 1)) := mul_lt_mul_of_pos_left h1 hr_pos
      _ = 1 - 1 / ((r : ℝ) + 1) := by field_simp; ring
      _ ≤ Real.log ((r : ℝ) + 1) := by linarith
  have hlt : (r : ℝ) * Real.log ((r : ℝ) + 2) < ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) := by
    linarith
  push_cast
  calc
    (r : ℝ) * Real.log 2 * Real.log ((r : ℝ) + 1 + 1)
        = ((r : ℝ) * Real.log ((r : ℝ) + 2)) * Real.log 2 := by ring_nf
    _ < (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1)) * Real.log 2 :=
      mul_lt_mul_of_pos_right hlt log_two_pos
    _ = ((r : ℝ) + 1) * Real.log 2 * Real.log ((r : ℝ) + 1) := by ring

/-- Antitonicity of `Real.bkmpExp` on `[1, ∞)`: `bkmpExp r ≤ bkmpExp m` for `1 ≤ m ≤ r`. -/
theorem bkmpExp_antitone_le (m r : ℕ) (hm : 1 ≤ m) (hmr : m ≤ r) :
    bkmpExp r ≤ bkmpExp m := by
  have hmono : pExp m ≤ pExp r := by
    induction hmr with
    | refl => exact le_rfl
    | @step k hk ih => exact ih.trans (pExp_strictMono (hm.trans hk)).le
  rw [bkmpExp_eq_inv_pExp r, bkmpExp_eq_inv_pExp m]
  exact inv_anti₀ (pExp_pos hm) hmono

/-- Identity `(2 : ℝ) ^ (n / Real.pExp n) = n + 1` for `1 ≤ n`. -/
theorem two_pow_div_pExp {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / pExp n) = (n : ℝ) + 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  rw [pExp_def, show (n : ℝ) / ((n : ℝ) * Real.log 2 / Real.log ((n : ℝ) + 1)) =
    Real.log ((n : ℝ) + 1) / Real.log 2 by field_simp,
    Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hl2, Real.exp_log (by positivity)]

private lemma log_two_mul_le_log {k r : ℕ} (hk : 2 ^ k ≤ r) :
    (k : ℝ) * Real.log 2 ≤ Real.log (r : ℝ) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hk)

private lemma pExp_le_rat {r a b : ℕ} (hr : 1 ≤ r) (hb : 0 < b)
    (h : 2 ^ (r * b) ≤ (r + 1) ^ a) : pExp r ≤ (a : ℝ) / b := by
  rw [pExp_def, div_le_div_iff₀ (log_succ_pos r hr) (by exact_mod_cast hb)]
  have h1 : Real.log ((2 : ℝ) ^ (r * b)) ≤ Real.log (((r : ℝ) + 1) ^ a) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1; linarith only [h1]

private lemma rat_le_pExp {r a b : ℕ} (hr : 1 ≤ r) (hb : 0 < b)
    (h : (r + 1) ^ a ≤ 2 ^ (r * b)) : (a : ℝ) / b ≤ pExp r := by
  rw [pExp_def, div_le_div_iff₀ (by exact_mod_cast hb) (log_succ_pos r hr)]
  have h1 : Real.log (((r : ℝ) + 1) ^ a) ≤ Real.log ((2 : ℝ) ^ (r * b)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1; linarith only [h1]

/-- Exact value `Real.pExp 3 = 3 / 2`. -/
theorem pExp_three : pExp 3 = 3 / 2 := by
  rw [pExp_def, show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; have := log_two_pos.ne'; field_simp

/-- Rational enclosure `5 / 4 < Real.pExp 2 < 14 / 11`. -/
theorem pExp_two_bounds : 5 / 4 < pExp 2 ∧ pExp 2 < 14 / 11 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [pExp_def]; norm_num
  constructor
  · rw [lt_div_iff₀ hlog3]
    have h : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith only [h]
  · rw [div_lt_iff₀ hlog3]
    have h : Real.log ((2 : ℝ) ^ 11) < Real.log ((3 : ℝ) ^ 7) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith only [h]

private lemma one_le_pExp_prev {r : ℕ} (hr : 2 ≤ r) : 1 ≤ pExp (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · simp [pExp_one]
  · exact (one_lt_pExp (by omega)).le

private lemma pExp_sub_prev_le_div {r : ℕ} (hr : 2 ≤ r) :
    pExp r - pExp (r - 1) ≤ pExp r / (r : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, pExp_one]; norm_num; linarith [pExp_two_bounds.2]
  · have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 1 ≤ r)
    have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    have hlr : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
    rw [pExp_prev_eq hr, pExp_def]
    have hdiv : (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) / (r : ℝ) =
        Real.log 2 / Real.log ((r : ℝ) + 1) := by field_simp
    rw [hdiv, sub_le_iff_le_add]
    have hmul_le : ((r : ℝ) - 1) * Real.log 2 / Real.log ((r : ℝ) + 1) ≤
        ((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) log_two_pos.le) hlr
        (Real.log_le_log (by positivity) (by linarith))
    have hsplit : (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) =
        Real.log 2 / Real.log ((r : ℝ) + 1) +
          ((r : ℝ) - 1) * Real.log 2 / Real.log ((r : ℝ) + 1) := by ring
    linarith

private lemma pExp_sub_prev_lt_one {r : ℕ} (hr : 2 ≤ r) : pExp r - pExp (r - 1) < 1 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 1 ≤ r)
  have h1 := pExp_sub_prev_le_div hr
  have h2 : pExp r / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (pExp_lt_self hr)
  linarith

/-- For `2 ≤ r`, `Real.pExp r < 2 * Real.pExp (r - 1)`. -/
theorem pExp_lt_two_mul_prev {r : ℕ} (hr : 2 ≤ r) : pExp r < 2 * pExp (r - 1) := by
  linarith [one_le_pExp_prev hr, pExp_sub_prev_lt_one hr]

private lemma log_diff_ge_inv_succ (r : ℕ) (hr : 1 ≤ r) :
    1 / ((r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (r : ℝ) / ((r : ℝ) + 1) = (((r : ℝ) + 1) / (r : ℝ))⁻¹ := by field_simp
  have hlog := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((r : ℝ) + 1) / (r : ℝ))
  rw [Real.log_div (by positivity) (by positivity), ← h1] at hlog
  have h2 : 1 - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by field_simp; ring
  linarith

private lemma log_succ_le_lin {r : ℕ} (hr : 3 ≤ r) :
    Real.log ((r : ℝ) + 1) ≤ 2 * 0.6931471808 + ((r : ℝ) + 1) / 4 - 1 := by
  have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : Real.log ((r : ℝ) + 1) = Real.log 4 + Real.log (((r : ℝ) + 1) / 4) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
  have h4' : Real.log 4 ≤ 2 * 0.6931471808 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < ((r : ℝ) + 1) / 4)
  linarith

private lemma pExp_div_prev_le {r : ℕ} (hr : 2 ≤ r) :
    pExp r / pExp (r - 1) ≤ ((r : ℝ) + 1) / r := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, pExp_one, div_one]
    norm_num; linarith [pExp_two_bounds.2]
  · have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    have hlr : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
    have hlr1 : 0 < Real.log ((r : ℝ) + 1) := log_succ_pos r (by omega)
    rw [pExp_prev_eq hr, pExp_def]
    have hsimp : (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) /
        (((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ)) =
        (r : ℝ) * Real.log (r : ℝ) / (((r : ℝ) - 1) * Real.log ((r : ℝ) + 1)) := by
      have h2 := log_two_pos.ne'; field_simp
    rw [hsimp, div_le_div_iff₀ (mul_pos (by linarith) hlr1) (by positivity)]
    have hdiff := log_diff_ge_inv_succ r (by omega)
    have hlin := log_succ_le_lin hr3
    have hlog_ub : Real.log ((r : ℝ) + 1) ≤ (r : ℝ) ^ 2 / ((r : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h1 : Real.log ((r : ℝ) + 1) ≤
        (r : ℝ) ^ 2 * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) := by
      calc
        Real.log ((r : ℝ) + 1) ≤ (r : ℝ) ^ 2 / ((r : ℝ) + 1) := hlog_ub
        _ = (r : ℝ) ^ 2 * (1 / ((r : ℝ) + 1)) := by ring
        _ ≤ (r : ℝ) ^ 2 * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
    nlinarith

/-- Coefficient inequality comparing `(pExp r - pExp (r - 1)) * (r - 1)` to
`pExp (r - 1) * (pExp r - 1)` for `2 ≤ r`. -/
theorem pExp_const_v2 {r : ℕ} (hr : 2 ≤ r) :
    (pExp r - pExp (r - 1)) * ((r : ℝ) - 1) ≤ pExp (r - 1) * (pExp r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, pExp_one]; norm_num
  · have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    have hlr : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
    have hlr1 : 0 < Real.log ((r : ℝ) + 1) := log_succ_pos r (by omega)
    rw [pExp_prev_eq hr, pExp_def]
    have hdiff := log_diff_ge_inv_succ r (by omega)
    have hlin := log_succ_le_lin hr3
    have hl2 := Real.log_two_gt_d9
    have hmul : 2 * Real.log ((r : ℝ) + 1) * ((r : ℝ) + 1) ≤
        (r : ℝ) * (Real.log 2 * ((r : ℝ) + 1) + 1) := by
      have hsq : (0 : ℝ) ≤ ((r : ℝ) - 3) * (r : ℝ) := by nlinarith only [hr3r]
      nlinarith only [hlin, hl2, hr3r, hsq]
    have hlog_ub :
        2 * Real.log ((r : ℝ) + 1) ≤ (r : ℝ) * (Real.log 2 + 1 / ((r : ℝ) + 1)) := by
      rw [← le_div_iff₀ (by linarith)] at hmul
      refine hmul.trans_eq ?_; field_simp
    have hmain2 : (r : ℝ) * Real.log (r : ℝ) - ((r : ℝ) - 1) * Real.log ((r : ℝ) + 1) ≤
        (r : ℝ) * Real.log 2 - Real.log ((r : ℝ) + 1) := by nlinarith
    have hmul2 : ((r : ℝ) - 1) * Real.log 2 *
          ((r : ℝ) * Real.log (r : ℝ) - ((r : ℝ) - 1) * Real.log ((r : ℝ) + 1)) ≤
        ((r : ℝ) - 1) * Real.log 2 * ((r : ℝ) * Real.log 2 - Real.log ((r : ℝ) + 1)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmain2 log_two_pos.le) (by linarith)
    have h_eq : ((r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) -
          ((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ)) * ((r : ℝ) - 1) =
        ((r : ℝ) - 1) * Real.log 2 *
          ((r : ℝ) * Real.log (r : ℝ) - ((r : ℝ) - 1) * Real.log ((r : ℝ) + 1)) /
          (Real.log (r : ℝ) * Real.log ((r : ℝ) + 1)) := by field_simp
    have h_eq2 : ((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ) *
          ((r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) - 1) =
        ((r : ℝ) - 1) * Real.log 2 * ((r : ℝ) * Real.log 2 - Real.log ((r : ℝ) + 1)) /
          (Real.log (r : ℝ) * Real.log ((r : ℝ) + 1)) := by field_simp
    rw [h_eq, h_eq2]
    exact div_le_div_of_nonneg_right hmul2 (mul_pos hlr hlr1).le

/-- Coefficient inequality comparing `pExp r * (r - 1) * (r - pExp (r - 1))` to
`pExp (r - 1) * r * (r - pExp r)` for `2 ≤ r`. -/
theorem pExp_const_v3 {r : ℕ} (hr : 2 ≤ r) :
    pExp r * ((r : ℝ) - 1) * ((r : ℝ) - pExp (r - 1)) ≤
      pExp (r - 1) * (r : ℝ) * ((r : ℝ) - pExp r) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, pExp_one]; norm_num; linarith [pExp_two_bounds.2]
  · have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    have hlr : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
    have hlr1 : 0 < Real.log ((r : ℝ) + 1) := log_succ_pos r (by omega)
    have hdiff := log_diff_ge_inv_succ r (by omega)
    have hl2 := Real.log_two_lt_d9
    have h34 : (0.6931471808 : ℝ) ≤ (r : ℝ) / ((r : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hr_diff : Real.log 2 ≤ (r : ℝ) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) := by
      have hmul : (r : ℝ) / ((r : ℝ) + 1) = (r : ℝ) * (1 / ((r : ℝ) + 1)) := by ring
      nlinarith only [h34, hl2, hdiff, hmul, hr3r]
    rw [pExp_prev_eq hr, pExp_def]
    have h_lhs : (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1) * ((r : ℝ) - 1) *
          ((r : ℝ) - ((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ)) =
        (r : ℝ) * ((r : ℝ) - 1) * Real.log 2 *
          ((r : ℝ) * Real.log (r : ℝ) - ((r : ℝ) - 1) * Real.log 2) /
          (Real.log (r : ℝ) * Real.log ((r : ℝ) + 1)) := by field_simp
    have h_rhs : ((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ) * (r : ℝ) *
          ((r : ℝ) - (r : ℝ) * Real.log 2 / Real.log ((r : ℝ) + 1)) =
        (r : ℝ) * ((r : ℝ) - 1) * Real.log 2 *
          ((r : ℝ) * Real.log ((r : ℝ) + 1) - (r : ℝ) * Real.log 2) /
          (Real.log (r : ℝ) * Real.log ((r : ℝ) + 1)) := by field_simp
    rw [h_lhs, h_rhs]
    apply div_le_div_of_nonneg_right _ (mul_pos hlr hlr1).le
    exact mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) log_two_pos.le)

/-- Coefficient inequality `2 * pExp (r - 1) - pExp r ≤ pExp r * (r - pExp (r - 1))`
for `2 ≤ r`. -/
theorem pExp_const_v5 {r : ℕ} (hr : 2 ≤ r) :
    2 * pExp (r - 1) - pExp r ≤ pExp r * ((r : ℝ) - pExp (r - 1)) := by
  have h1 := one_le_pExp_prev hr
  have h2 := one_lt_pExp hr
  have hlt := pExp_strictMono (by omega : 1 ≤ r - 1)
  rw [show r - 1 + 1 = r by omega] at hlt
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, pExp_one]; norm_num; linarith [pExp_two_bounds.1]
  · have hq_lt : pExp (r - 1) ≤ r - 1 := by
      have := pExp_lt_self (r := r - 1) (by omega)
      have h1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        have : 1 ≤ r := by omega
        push_cast [this]; ring
      linarith
    nlinarith

private lemma five_pExp_le {r : ℕ} (hr : 6 ≤ r) : 5 * pExp r ≤ (r : ℝ) + 5 := by
  have hlog : 0 < Real.log ((r : ℝ) + 1) := log_succ_pos r (by omega)
  by_cases hr31 : 31 ≤ r
  · rw [pExp_def, mul_div_assoc', div_le_iff₀ hlog]
    have h32 : 5 * Real.log 2 ≤ Real.log ((r : ℝ) + 1) := by
      simpa using log_two_mul_le_log (k := 5) (r := r + 1) (by omega)
    nlinarith [show (0 : ℝ) ≤ r by positivity]
  · have hnat : 2 ^ (r * 5) ≤ (r + 1) ^ (r + 5) := by
      rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨
        r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨
        r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := pExp_le_rat (r := r) (a := r + 5) (b := 5) (by omega) (by norm_num) hnat
    push_cast at this; linarith

private lemma succ_sq_le_two_pow {r : ℕ} (hr : 6 ≤ r) : (r + 1) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hsq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc
      (k + 1 + 1) ^ 2 = (k + 2) ^ 2 := by ring
      _ ≤ 2 * (k + 1) ^ 2 := hsq
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- Coefficient inequality for the derivative of `t ↦ bkmpNL r t / t ^ (2 * q)` on `[1, ∞)`. -/
theorem pExp_const_v4 {r : ℕ} (hr : 2 ≤ r) :
    2 * pExp (r - 1) * (pExp r - 1) +
      (2 * pExp (r - 1) - pExp r) * ((r : ℝ) - 1) * (pExp (r - 1) / pExp r) ≤
      pExp (r - 1) *
        (2 * (r : ℝ) - ((r : ℝ) + 1) * pExp r + ((r : ℝ) - 1) * pExp (r - 1)) := by
  have hq_pos : 0 < pExp (r - 1) := pExp_pos (by omega)
  have hp_pos : 0 < pExp r := pExp_pos (by omega)
  rw [← sub_nonneg]
  have hid : pExp (r - 1) *
        (2 * (r : ℝ) - ((r : ℝ) + 1) * pExp r + ((r : ℝ) - 1) * pExp (r - 1)) -
      (2 * pExp (r - 1) * (pExp r - 1) +
        (2 * pExp (r - 1) - pExp r) * ((r : ℝ) - 1) * (pExp (r - 1) / pExp r)) =
      (pExp (r - 1) / pExp r) * (pExp r * ((r : ℝ) + 3 - 4 * pExp r) -
        ((r : ℝ) - 1) * (pExp r - 2) * (pExp r - pExp (r - 1))) := by field_simp; ring
  rw [hid]
  apply mul_nonneg (div_pos hq_pos hp_pos).le
  by_cases hr6 : 6 ≤ r
  · have h5 := five_pExp_le hr6
    have hp2 : 2 ≤ pExp r := by
      simpa using rat_le_pExp (r := r) (a := 2) (b := 1) (by omega) (by norm_num)
        (by simpa [mul_one] using succ_sq_le_two_pow hr6)
    have hp2' : 0 ≤ pExp r - 2 := sub_nonneg.mpr hp2
    have hsub := pExp_sub_prev_le_div hr
    have hr_pos : (0 : ℝ) < r := by positivity
    have hmul : ((r : ℝ) - 1) * (pExp r - 2) * (pExp r - pExp (r - 1)) ≤
        ((r : ℝ) - 1) * (pExp r - 2) * (pExp r / (r : ℝ)) := by
      have hr6' : (6 : ℝ) ≤ r := by exact_mod_cast hr6
      exact mul_le_mul_of_nonneg_left hsub (mul_nonneg (by linarith) hp2')
    have hr1 : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    have hle :
        ((r : ℝ) - 1) * (pExp r - 2) * (pExp r / (r : ℝ)) ≤ pExp r * (pExp r - 2) := by
      have heq : ((r : ℝ) - 1) * (pExp r - 2) * (pExp r / (r : ℝ)) =
          (((r : ℝ) - 1) / (r : ℝ)) * (pExp r * (pExp r - 2)) := by ring
      rw [heq]; exact mul_le_of_le_one_left (mul_nonneg hp_pos.le hp2') hr1
    nlinarith
  · rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl
    · rw [show (2 - 1 : ℕ) = 1 by rfl, pExp_one]
      have ⟨hlo, hhi⟩ := pExp_two_bounds
      have h1 : (pExp 2 - 2) * (pExp 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      norm_num; nlinarith
    · rw [pExp_three]; norm_num; nlinarith [pExp_two_bounds.2]
    · have hp4 : 4 * pExp 4 ≤ 7 := by
        have := pExp_le_rat (r := 4) (a := 7) (b := 4) (by omega) (by norm_num) (by decide)
        norm_num at this; linarith
      have hp4' : 3 / 2 ≤ pExp 4 := by
        linarith [pExp_three, pExp_strictMono (r := 3) (by omega)]
      rw [show (4 - 1 : ℕ) = 3 by rfl, pExp_three]; norm_num; nlinarith
    · have hp5 : pExp 5 ≤ 2 := by
        have := pExp_le_rat (r := 5) (a := 2) (b := 1) (by omega) (by norm_num) (by decide)
        norm_num at this; exact this
      have hsub := pExp_strictMono (r := 4) (by omega)
      norm_num; nlinarith [one_lt_pExp (r := 4) (by omega)]

private lemma log_one_add_div_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (1 + y) / y ≤ Real.log (1 + x) / x := by
  have hy : 0 < y := hx.trans_le hxy
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) / t
  have hf : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ by
        have : 0 < t := ht; dsimp; linarith).div continuousOn_id fun t ht ↦ ne_of_gt ht
    · intro t ht; rw [interior_Ioi] at ht; have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
      exact (h1.div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioi] at ht; have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
      have hd : HasDerivAt (fun s ↦ Real.log (1 + s) / s)
          ((1 / (1 + t) * t - Real.log (1 + t) * 1) / t ^ 2) t := by
        simpa [Pi.div_def] using h1.div (hasDerivAt_id t) ht0.ne'
      rw [hd.deriv]
      have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
      have hinv : 1 - (1 + t)⁻¹ = 1 / (1 + t) * t := by field_simp; ring
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  exact hf hx hy hxy

private lemma one_sub_le_neg_log {x : ℝ} (hx0 : 0 < x) : 1 - x ≤ -Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx0]

private lemma two_pow_sub_one_div_pExp {r : ℕ} (hr : 3 ≤ r) :
    (2 : ℝ) ^ (((r : ℝ) - 1) / pExp (r - 1)) = (r : ℝ) := by
  rw [pExp_prev_eq (by omega : 2 ≤ r)]
  have hl2 := log_two_pos.ne'
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hlr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hexp : ((r : ℝ) - 1) / (((r : ℝ) - 1) * Real.log 2 / Real.log (r : ℝ)) =
      Real.log (r : ℝ) / Real.log 2 := by field_simp
  rw [hexp, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hl2,
    Real.exp_log (by positivity)]

private lemma small_r_p_div_q_sub_one_le {r : ℕ} (hr4 : 4 ≤ r) (hr15 : r ≤ 15) :
    (r : ℝ) * (pExp r / pExp (r - 1) - 1) ≤ if 8 ≤ r then 17 / 20 else 3 / 4 := by
  have hdiff := log_diff_ge_inv_succ r (by omega)
  have hlin := log_succ_le_lin (by omega : 3 ≤ r)
  have hlr1 : 0 < Real.log ((r : ℝ) + 1) := log_succ_pos r (by omega)
  have hr4r : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hr15r : (r : ℝ) ≤ 15 := by exact_mod_cast hr15
  have hlr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have h_eq : pExp r / pExp (r - 1) - 1 =
      (Real.log ((r : ℝ) + 1) - (r : ℝ) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ))) /
        (((r : ℝ) - 1) * Real.log ((r : ℝ) + 1)) := by
    rw [pExp_prev_eq (by omega : 2 ≤ r), pExp_def]; have hl2 := log_two_pos.ne'; field_simp; ring
  have hle1 : pExp r / pExp (r - 1) - 1 ≤
      (1 - (r : ℝ) / (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) / ((r : ℝ) - 1) := by
    rw [h_eq, div_le_div_iff₀ (mul_pos (by linarith) hlr1) (by linarith)]
    have hmul : (1 - (r : ℝ) / (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) *
        (((r : ℝ) - 1) * Real.log ((r : ℝ) + 1)) =
        ((r : ℝ) - 1) * (Real.log ((r : ℝ) + 1) - (r : ℝ) / ((r : ℝ) + 1)) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hdiff (by linarith : (0 : ℝ) ≤ r)
    have h2 : (r : ℝ) / ((r : ℝ) + 1) = (r : ℝ) * (1 / ((r : ℝ) + 1)) := by ring
    nlinarith only [hmul, h1, h2, hr4r]
  have hlin2 : ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) ≤
      ((r : ℝ) + 1) * (2 * 0.6931471808 + ((r : ℝ) + 1) / 4 - 1) :=
    mul_le_mul_of_nonneg_left hlin (by linarith)
  have hpos_den : 0 < ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) := mul_pos (by linarith) hlr1
  have hstep : ∀ (a : ℝ), (1 - a + a * (r : ℝ)) * (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1)) ≤
      (r : ℝ) ^ 2 → (r : ℝ) * (pExp r / pExp (r - 1) - 1) ≤ 1 - a := by
    intro a ha
    have hnum : (r : ℝ) * (1 - (r : ℝ) / (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) ≤
        (1 - a) * ((r : ℝ) - 1) := by
      rw [← sub_nonneg]
      have : (1 - a) * ((r : ℝ) - 1) -
          (r : ℝ) * (1 - (r : ℝ) / (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) =
          ((r : ℝ) ^ 2 -
            (1 - a + a * (r : ℝ)) * (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) /
            (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1)) := by field_simp; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr ha) hpos_den.le
    calc
      (r : ℝ) * (pExp r / pExp (r - 1) - 1) ≤ (r : ℝ) *
          ((1 - (r : ℝ) / (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) / ((r : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hle1 (by linarith)
      _ = (r : ℝ) * (1 - (r : ℝ) / (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) /
          ((r : ℝ) - 1) := by ring
      _ ≤ (1 - a) * ((r : ℝ) - 1) / ((r : ℝ) - 1) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ = 1 - a := by field_simp [hr1]
  split_ifs with hr8
  · have hr8r : (8 : ℝ) ≤ r := by exact_mod_cast hr8
    have h1 : (0 : ℝ) ≤ ((r : ℝ) - 8) * (15 - (r : ℝ)) := by nlinarith
    have h2 : (0 : ℝ) ≤ ((r : ℝ) - 8) * ((r : ℝ) - 8) := by nlinarith
    have hlin3 : (0.15 * (r : ℝ) + 0.85) * (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1)) ≤
        (0.15 * (r : ℝ) + 0.85) *
          (((r : ℝ) + 1) * (2 * 0.6931471808 + ((r : ℝ) + 1) / 4 - 1)) :=
      mul_le_mul_of_nonneg_left hlin2 (by linarith)
    linarith only [hstep (3 / 20) (by nlinarith only [hlin3, h1, h2, hr8r])]
  · have hr7r : (r : ℝ) ≤ 7 := by exact_mod_cast (by omega : r ≤ 7)
    have h1 : (0 : ℝ) ≤ ((r : ℝ) - 4) * (7 - (r : ℝ)) := by nlinarith
    have h2 : (0 : ℝ) ≤ ((r : ℝ) - 4) * ((r : ℝ) - 4) := by nlinarith
    have hlin3 : (0.25 * (r : ℝ) + 0.75) * (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1)) ≤
        (0.25 * (r : ℝ) + 0.75) *
          (((r : ℝ) + 1) * (2 * 0.6931471808 + ((r : ℝ) + 1) / 4 - 1)) :=
      mul_le_mul_of_nonneg_left hlin2 (by linarith)
    linarith only [hstep (1 / 4) (by nlinarith only [hlin3, h1, h2, hr4r])]

/-- Logarithmic endpoint bound for `3 ≤ r` and `u ∈ (0, 1]`, controlling the derivative sign of
`(1 + u * (1 + u ^ q) ^ (t / q)) / (1 + u ^ p) ^ ((t + 1) / p)` at `t = r - 1`. -/
theorem const_H_u_log_bound {r : ℕ} (hr : 3 ≤ r) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * (1 + u ^ pExp (r - 1)) ^ (((r : ℝ) - 1) / pExp (r - 1)) *
      Real.log ((1 + u ^ pExp (r - 1)) ^ (1 / pExp (r - 1)) /
        (1 + u ^ pExp r) ^ (1 / pExp r)) ≤
      Real.log ((1 + u ^ pExp r) ^ (1 / pExp r)) := by
  set q := pExp (r - 1)
  set p := pExp r
  have hq0 : 0 < q := pExp_pos (by omega)
  have hp0 : 0 < p := pExp_pos (by omega)
  have hqp : q < p := by
    simpa [q, p, Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      pExp_strictMono (r := r - 1) (by omega)
  have hpq1 : 0 < 1 + q - p := by linarith [pExp_sub_prev_lt_one (r := r) (by omega)]
  have huq_pos : 0 < u ^ q := Real.rpow_pos_of_pos hu0 q
  have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos hu0 p
  have hup_le_uq : u ^ p ≤ u ^ q := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hqp.le
  have hlog_a : Real.log ((1 + u ^ q) ^ (1 / q)) = Real.log (1 + u ^ q) / q := by
    rw [Real.log_rpow (by positivity), one_div, mul_comm, div_eq_mul_inv]
  have hlog_b : Real.log ((1 + u ^ p) ^ (1 / p)) = Real.log (1 + u ^ p) / p := by
    rw [Real.log_rpow (by positivity), one_div, mul_comm, div_eq_mul_inv]
  have hlog_div : Real.log ((1 + u ^ q) ^ (1 / q) / (1 + u ^ p) ^ (1 / p)) ≤
      ((p / q) * u ^ (q - p) - 1) * Real.log ((1 + u ^ p) ^ (1 / p)) := by
    rw [Real.log_div (by positivity) (by positivity), hlog_a, hlog_b]
    have hanti := log_one_add_div_antitone hup_pos hup_le_uq
    have hlb_pos : 0 < Real.log (1 + u ^ p) / p := div_pos (Real.log_pos (by linarith)) hp0
    have hrat :
        Real.log (1 + u ^ q) / q / (Real.log (1 + u ^ p) / p) ≤ (p / q) * u ^ (q - p) := by
      have hle : Real.log (1 + u ^ q) / q / (Real.log (1 + u ^ p) / p) =
          ((Real.log (1 + u ^ q) / u ^ q) / (Real.log (1 + u ^ p) / u ^ p)) *
            ((p / q) * (u ^ q / u ^ p)) := by
        have : Real.log (1 + u ^ p) ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp
      rw [hle, ← Real.rpow_sub hu0]
      have hfrac : (Real.log (1 + u ^ q) / u ^ q) / (Real.log (1 + u ^ p) / u ^ p) ≤ 1 :=
        (div_le_one (div_pos (Real.log_pos (by linarith)) hup_pos)).mpr hanti
      exact mul_le_of_le_one_left (by positivity) hfrac
    have := mul_le_mul_of_nonneg_right hrat hlb_pos.le
    rw [div_mul_cancel₀ _ hlb_pos.ne'] at this
    linarith only [this]
  have hlogb_nn : 0 ≤ Real.log ((1 + u ^ p) ^ (1 / p)) := by
    rw [hlog_b]; exact div_nonneg (Real.log_pos (by linarith)).le hp0.le
  suffices hcoef : u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * ((p / q) * u ^ (q - p) - 1) ≤ 1 by
    calc
      u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) *
          Real.log ((1 + u ^ q) ^ (1 / q) / (1 + u ^ p) ^ (1 / p))
          ≤ u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) *
            (((p / q) * u ^ (q - p) - 1) * Real.log ((1 + u ^ p) ^ (1 / p))) :=
            mul_le_mul_of_nonneg_left hlog_div (by positivity)
      _ = (u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * ((p / q) * u ^ (q - p) - 1)) *
            Real.log ((1 + u ^ p) ^ (1 / p)) := by ring
      _ ≤ 1 * Real.log ((1 + u ^ p) ^ (1 / p)) :=
            mul_le_mul_of_nonneg_right hcoef hlogb_nn
      _ = Real.log ((1 + u ^ p) ^ (1 / p)) := one_mul _
  have hu_mul : u * ((p / q) * u ^ (q - p) - 1) =
      (p / q - 1) * u ^ (1 + q - p) + (u ^ (1 + q - p) - u) := by
    have h1 : u * u ^ (q - p) = u ^ (1 + q - p) := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu0]; congr 1; ring
    calc
      u * ((p / q) * u ^ (q - p) - 1) = (p / q) * (u * u ^ (q - p)) - u := by ring
      _ = (p / q) * u ^ (1 + q - p) - u := by rw [h1]
      _ = (p / q - 1) * u ^ (1 + q - p) + (u ^ (1 + q - p) - u) := by ring
  have hu1qp_le : u ^ (1 + q - p) ≤ 1 := Real.rpow_le_one hu0.le hu1 hpq1.le
  have hp_div_r : p / q - 1 ≤ 1 / (r : ℝ) := by
    have := pExp_div_prev_le (r := r) (by omega)
    have hdiv : ((r : ℝ) + 1) / r = 1 + 1 / (r : ℝ) := by field_simp
    change p / q ≤ ((r : ℝ) + 1) / r at this; linarith
  have hp_sub_q_div_r : (p - q) / q = p / q - 1 := by field_simp
  have hpq_nn : 0 ≤ p / q - 1 := by rw [← hp_sub_q_div_r]; positivity
  have hu_nonneg : 0 ≤ u * ((p / q) * u ^ (q - p) - 1) := by
    have h1 : 1 ≤ u ^ (q - p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
    have h2 : 1 ≤ p / q := (one_le_div hq0).mpr hqp.le
    exact mul_nonneg hu0.le (by nlinarith)
  have hu_diff_eq : u ^ (1 + q - p) - u = u ^ (1 + q - p) * (1 - u ^ (p - q)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hu0, show 1 + q - p + (p - q) = (1 : ℝ) by ring,
      Real.rpow_one]
  by_cases hreg1 : u ^ q ≤ q / ((r : ℝ) - 1)
  · have ha_exp : (1 + u ^ q) ^ (((r : ℝ) - 1) / q) ≤ Real.exp 1 := by
      have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have hrq0 : 0 ≤ ((r : ℝ) - 1) / q := div_nonneg (by linarith only [hr3r]) hq0.le
      have h1 : 1 + u ^ q ≤ Real.exp (u ^ q) := by linarith [Real.add_one_le_exp (u ^ q)]
      have h2 := Real.rpow_le_rpow (by positivity) h1 hrq0
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have h1e : u ^ q * (((r : ℝ) - 1) / q) ≤ (q / ((r : ℝ) - 1)) * (((r : ℝ) - 1) / q) :=
        mul_le_mul_of_nonneg_right hreg1 (by positivity)
      have hr1ne : (r : ℝ) - 1 ≠ 0 := by linarith only [hr3r]
      rwa [show (q / ((r : ℝ) - 1)) * (((r : ℝ) - 1) / q) = 1 by field_simp [hr1ne]] at h1e
    have hu_diff_ub : u ^ (1 + q - p) - u ≤ Real.exp (-1) * ((p - q) / (1 + q - p)) := by
      rw [hu_diff_eq]
      set t := (p - q) * (-Real.log u)
      have h1sub : 1 - u ^ (p - q) ≤ t := by
        have : u ^ (p - q) = Real.exp (-t) := by
          rw [Real.rpow_def_of_pos hu0]; congr 1; simp [t]; ring
        rw [this]; linarith [Real.add_one_le_exp (-t)]
      set c := (1 + q - p) / (p - q)
      have hc0 : 0 < c := div_pos hpq1 (by linarith)
      have hxe : (c * t) * Real.exp (-(c * t)) ≤ Real.exp (-1) := by
        have hz : c * t ≤ Real.exp (c * t - 1) := by linarith [Real.add_one_le_exp (c * t - 1)]
        have heq : Real.exp (c * t - 1) * Real.exp (-(c * t)) = Real.exp (-1) := by
          rw [← Real.exp_add]; ring_nf
        nlinarith only [hz, heq, Real.exp_pos (-(c * t))]
      have hu_exp : u ^ (1 + q - p) = Real.exp (-(c * t)) := by
        rw [Real.rpow_def_of_pos hu0]; congr 1; simp only [c, t]
        have : p - q ≠ 0 := by linarith
        field_simp
      rw [hu_exp]
      calc
        Real.exp (-(c * t)) * (1 - u ^ (p - q)) ≤ Real.exp (-(c * t)) * t :=
          mul_le_mul_of_nonneg_left h1sub (Real.exp_pos _).le
        _ = ((c * t) * Real.exp (-(c * t))) / c := by field_simp
        _ ≤ Real.exp (-1) / c := div_le_div_of_nonneg_right hxe hc0.le
        _ = Real.exp (-1) * ((p - q) / (1 + q - p)) := by
          simp only [c, div_div_eq_mul_div]; ring
    have hu_tot : u * ((p / q) * u ^ (q - p) - 1) ≤
        (p / q - 1) + Real.exp (-1) * ((p - q) / (1 + q - p)) := by
      rw [hu_mul]; nlinarith only [hu1qp_le, hu_diff_ub, hpq_nn]
    have hmul_ub : u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * ((p / q) * u ^ (q - p) - 1) ≤
        Real.exp 1 * (p / q - 1) + (p - q) / (1 + q - p) := by
      have he1 : Real.exp 1 * (Real.exp (-1) * ((p - q) / (1 + q - p))) =
          (p - q) / (1 + q - p) := by rw [← mul_assoc, ← Real.exp_add]; simp
      calc
        u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * ((p / q) * u ^ (q - p) - 1)
            = (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * (u * ((p / q) * u ^ (q - p) - 1)) := by ring
        _ ≤ Real.exp 1 * ((p / q - 1) + Real.exp (-1) * ((p - q) / (1 + q - p))) :=
            mul_le_mul ha_exp hu_tot hu_nonneg (Real.exp_pos _).le
        _ = Real.exp 1 * (p / q - 1) + (p - q) / (1 + q - p) := by rw [mul_add, he1]
    refine hmul_ub.trans ?_
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    by_cases hr8 : 8 ≤ r
    · have hr8' : (8 : ℝ) ≤ r := by exact_mod_cast hr8
      have hp5 : p ≤ (r : ℝ) / 5 + 1 := by
        have := five_pExp_le (r := r) (by omega)
        change 5 * p ≤ (r : ℝ) + 5 at this; linarith only [this]
      have hsub_le : p - q ≤ 1 / 5 + 1 / (r : ℝ) := by
        have h1 : p - q ≤ p / (r : ℝ) := pExp_sub_prev_le_div (r := r) (by omega)
        have h2 : p / (r : ℝ) ≤ 1 / 5 + 1 / (r : ℝ) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < r)]
          have : (1 / 5 + 1 / (r : ℝ)) * (r : ℝ) = (r : ℝ) / 5 + 1 := by field_simp
          linarith only [hp5, this]
        linarith only [h1, h2]
      have h3r : 1 / 5 + 1 / (r : ℝ) ≤ 13 / 40 := by
        have : 1 / (r : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hr8'
        linarith only [this]
      have hfrac : (p - q) / (1 + q - p) ≤ 13 / 27 := by
        rw [show (13 : ℝ) / 27 = (13 / 40) / (27 / 40) by norm_num]
        have : p - q ≤ 13 / 40 := by linarith only [hsub_le, h3r]
        have : 27 / 40 ≤ 1 + q - p := by linarith only [this]
        gcongr
      have he_r : Real.exp 1 * (p / q - 1) ≤ 2.7182818286 * (1 / 8) := by
        have : p / q - 1 ≤ 1 / 8 := hp_div_r.trans (one_div_le_one_div_of_le (by norm_num) hr8')
        exact mul_le_mul hexp1.le this hpq_nn (by positivity)
      linarith only [hfrac, he_r]
    · have hpq_le : p - q ≤ (if r ≤ 4 then 1 / 4 else 3 / 10) := by
        rcases (by omega : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
          rfl | rfl | rfl | rfl | rfl
        · norm_num; linarith only [pExp_three, pExp_two_bounds.1]
        · have hp4 := pExp_le_rat (r := 4) (a := 7) (b := 4) (by omega) (by norm_num) (by decide)
          norm_num at hp4 ⊢; change pExp 4 ≤ 7 / 4 at hp4; linarith only [hp4, pExp_three]
        · have hp5 := pExp_le_rat (r := 5) (a := 2) (b := 1) (by omega) (by norm_num) (by decide)
          have hq5 := rat_le_pExp (r := 4) (a := 17) (b := 10) (by omega) (by norm_num) (by decide)
          norm_num at hp5 hq5 ⊢; linarith only [hp5, hq5]
        · have hp6 := five_pExp_le (r := 6) (by omega)
          have hq6 := rat_le_pExp (r := 5) (a := 19) (b := 10) (by omega) (by norm_num) (by decide)
          norm_num at hp6 hq6 ⊢; linarith only [hp6, hq6]
        · have hp7 := five_pExp_le (r := 7) (by omega)
          have hq7 := rat_le_pExp (r := 6) (a := 21) (b := 10) (by omega) (by norm_num) (by decide)
          norm_num at hp7 hq7 ⊢; linarith only [hp7, hq7]
      have h15 : p / q - 1 ≤ 1 / 5 := by
        rcases (by omega : r = 3 ∨ r = 4 ∨ 5 ≤ r) with rfl | rfl | hr5
        · rw [div_sub_one hq0.ne', div_le_iff₀ hq0]
          linarith only [show p = 3 / 2 from pExp_three, pExp_two_bounds.1]
        · have hp4 := pExp_le_rat (r := 4) (a := 7) (b := 4) (by omega) (by norm_num) (by decide)
          norm_num at hp4
          rw [div_sub_one hq0.ne', div_le_iff₀ hq0]
          change pExp 4 ≤ 7 / 4 at hp4
          linarith only [hp4, show q = 3 / 2 from pExp_three]
        · exact hp_div_r.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr5))
      have hfrac : (p - q) / (1 + q - p) ≤ 3 / 7 := by
        rw [show (3 : ℝ) / 7 = (3 / 10) / (7 / 10) by norm_num]
        have hpq310 : p - q ≤ 3 / 10 := by split_ifs at hpq_le <;> linarith only [hpq_le]
        have : 7 / 10 ≤ 1 + q - p := by linarith only [hpq310]
        gcongr
      have he_r := mul_le_mul hexp1.le h15 hpq_nn (by positivity)
      linarith only [hfrac, he_r]
  · push Not at hreg1
    have hu_diff_log : u ^ (1 + q - p) - u ≤ ((p - q) / q) * (-Real.log (u ^ q)) := by
      rw [hu_diff_eq]
      have h1 : 1 - u ^ (p - q) ≤ -(Real.log (u ^ (p - q))) :=
        one_sub_le_neg_log (Real.rpow_pos_of_pos hu0 _)
      have h2 : -Real.log (u ^ (p - q)) = ((p - q) / q) * (-Real.log (u ^ q)) := by
        rw [Real.log_rpow hu0, Real.log_rpow hu0]; field_simp
      have hnn : 0 ≤ 1 - u ^ (p - q) :=
        sub_nonneg.mpr (Real.rpow_le_one hu0.le hu1 (by linarith only [hqp]))
      calc
        u ^ (1 + q - p) * (1 - u ^ (p - q)) ≤ 1 * (1 - u ^ (p - q)) :=
          mul_le_mul_of_nonneg_right hu1qp_le hnn
        _ = 1 - u ^ (p - q) := one_mul _
        _ ≤ ((p - q) / q) * (-Real.log (u ^ q)) := by linarith only [h1, h2]
    by_cases hreg2 : u ^ q ≤ 1 / 2
    · have hr5 : 5 ≤ r := by
        by_contra! hr4
        rcases (by omega : r = 3 ∨ r = 4) with rfl | rfl
        · linarith only [pExp_two_bounds.1, hreg1, hreg2]
        · linarith only [show q = 3 / 2 from pExp_three, hreg1, hreg2]
      have hr5r : (5 : ℝ) ≤ r := by exact_mod_cast hr5
      have ha2 : (1 + u ^ q) ^ (((r : ℝ) - 1) / q) ≤ (3 / 2 : ℝ) ^ (((r : ℝ) - 1) / q) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hreg2])
          (div_nonneg (by linarith only [hr5r]) hq0.le)
      have hexp_r : ((r : ℝ) - 1) / q = Real.log (r : ℝ) / Real.log 2 := by
        rw [show q = pExp (r - 1) from rfl, pExp_prev_eq (by omega : 2 ≤ r)]
        have : (r : ℝ) - 1 ≠ 0 := by linarith only [hr5r]
        field_simp
      have ha3 : (3 / 2 : ℝ) ^ (((r : ℝ) - 1) / q) ≤ (r : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [hexp_r, Real.rpow_def_of_pos (by norm_num),
          Real.rpow_def_of_pos (by positivity : (0 : ℝ) < r)]
        apply Real.exp_le_exp.mpr
        have hlog32 : 5 * Real.log (3 / 2 : ℝ) ≤ 3 * Real.log 2 := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2),
            ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          exact Real.log_le_log (by positivity) (by norm_num)
        have hlr0 : 0 ≤ Real.log (r : ℝ) := (Real.log_pos (by linarith only [hr5r])).le
        have h35 : Real.log (3 / 2 : ℝ) / Real.log 2 ≤ 3 / 5 :=
          (div_le_iff₀ log_two_pos).mpr (by linarith only [hlog32])
        calc
          Real.log (3 / 2 : ℝ) * (Real.log (r : ℝ) / Real.log 2)
              = (Real.log (3 / 2 : ℝ) / Real.log 2) * Real.log (r : ℝ) := by ring
          _ ≤ (3 / 5) * Real.log (r : ℝ) := mul_le_mul_of_nonneg_right h35 hlr0
          _ = Real.log (r : ℝ) * (3 / 5) := by ring
      have hneg_log : -Real.log (u ^ q) ≤ Real.log (((r : ℝ) - 1) / q) := by
        rw [← Real.log_inv]
        apply Real.log_le_log (inv_pos.mpr huq_pos)
        rw [inv_le_comm₀ huq_pos (div_pos (by linarith only [hr5r]) hq0), inv_div]
        exact hreg1.le
      have hu_ub : u * ((p / q) * u ^ (q - p) - 1) ≤
          (p / q - 1) * (1 + Real.log (((r : ℝ) - 1) / q)) := by
        rw [hu_mul, ← hp_sub_q_div_r]
        have h2 := mul_le_mul_of_nonneg_left hneg_log (by positivity : 0 ≤ (p - q) / q)
        nlinarith only [hu1qp_le, hu_diff_log, h2, hpq_nn, hp_sub_q_div_r]
      have h1p : 0 ≤ 1 + Real.log (((r : ℝ) - 1) / q) := by
        rw [hexp_r]
        have : 1 ≤ Real.log (r : ℝ) / Real.log 2 := by
          rw [one_le_div log_two_pos]; exact Real.log_le_log (by norm_num) (by linarith only [hr5r])
        linarith only [Real.log_nonneg this]
      have hr25_prod : (r : ℝ) ^ ((3 : ℝ) / 5) * (p / q - 1) *
          (1 + Real.log (((r : ℝ) - 1) / q)) ≤ 1 := by
        rw [hexp_r]
        by_cases hr15 : r ≤ 15
        · have hp17 : (r : ℝ) * (p / q - 1) ≤ 17 / 20 := by
            have := small_r_p_div_q_sub_one_le (by omega) hr15
            change (r : ℝ) * (p / q - 1) ≤ _ at this
            split_ifs at this with hr8 <;> linarith only [this]
          have hpow25 : ∀ (c : ℝ) (hc : 0 ≤ c) (hsq : c ^ 5 ≤ (r : ℝ) ^ 2),
              c ≤ (r : ℝ) ^ ((2 : ℝ) / 5) := fun c hc hsq ↦ by
            calc
              c = (c ^ (5 : ℝ)) ^ ((1 / 5 : ℝ)) := by rw [← Real.rpow_mul hc]; norm_num
              _ ≤ ((r : ℝ) ^ (2 : ℝ)) ^ ((1 / 5 : ℝ)) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                simpa [Real.rpow_natCast] using hsq
              _ = (r : ℝ) ^ ((2 : ℝ) / 5) := by
                rw [← Real.rpow_mul (by linarith only [hr5r])]; norm_num
          have hlog_bound : 1 + Real.log (Real.log (r : ℝ) / Real.log 2) ≤
              (20 / 17 : ℝ) * (r : ℝ) ^ ((2 : ℝ) / 5) := by
            by_cases hr7 : r ≤ 7
            · have hlr : Real.log (r : ℝ) ≤ 3 * Real.log 2 := by
                rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
                exact Real.log_le_log (by positivity)
                  (by norm_num; exact_mod_cast (by omega : r ≤ 8))
              have hdiv3 :
                  Real.log (r : ℝ) / Real.log 2 ≤ 3 := (div_le_iff₀ log_two_pos).mpr hlr
              have hlog3 : Real.log 3 ≤ 1.15 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]
                have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.15) 4
                simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
              have hle1 := (Real.log_le_log
                (div_pos (Real.log_pos (by linarith only [hr5r])) log_two_pos) hdiv3).trans hlog3
              have hr25 := hpow25 1.9 (by norm_num) (by
                have h5' : (1.9 : ℝ) ^ 5 ≤ 25 := by norm_num
                nlinarith only [h5', hr5r])
              linarith only [hle1, hr25]
            · have hr8r : (8 : ℝ) ≤ r := by exact_mod_cast (by omega : 8 ≤ r)
              have hlr : Real.log (r : ℝ) ≤ 4 * Real.log 2 := by
                rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
                exact Real.log_le_log (by positivity)
                  (by norm_num; exact_mod_cast (by omega : r ≤ 16))
              have hdiv4 :
                  Real.log (r : ℝ) / Real.log 2 ≤ 4 := (div_le_iff₀ log_two_pos).mpr hlr
              have hlog4 : Real.log 4 ≤ 2 * 0.6931471808 := by
                rw [Real.log_four_eq]; linarith only [Real.log_two_lt_d9]
              have hle1 := (Real.log_le_log
                (div_pos (Real.log_pos (by linarith only [hr5r])) log_two_pos) hdiv4).trans hlog4
              have hr25 := hpow25 2.29 (by norm_num) (by
                have h5' : (2.29 : ℝ) ^ 5 ≤ 64 := by norm_num
                nlinarith only [h5', hr8r])
              linarith only [hle1, hr25]
          have hpq_ub : p / q - 1 ≤ (17 / 20 : ℝ) / (r : ℝ) :=
            (le_div_iff₀' (by positivity : (0 : ℝ) < r)).mpr hp17
          calc
            (r : ℝ) ^ ((3 : ℝ) / 5) * (p / q - 1) *
                (1 + Real.log (Real.log (r : ℝ) / Real.log 2))
                ≤ (r : ℝ) ^ ((3 : ℝ) / 5) * ((17 / 20 : ℝ) / (r : ℝ)) *
                  ((20 / 17 : ℝ) * (r : ℝ) ^ ((2 : ℝ) / 5)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpq_ub (by positivity)) hlog_bound
                    (by rwa [hexp_r] at h1p) (by positivity)
            _ = ((r : ℝ) ^ ((3 : ℝ) / 5) * (r : ℝ) ^ ((2 : ℝ) / 5)) / (r : ℝ) := by ring
            _ = 1 := by
              rw [← Real.rpow_add (by linarith only [hr5r]),
                show (3 : ℝ) / 5 + 2 / 5 = 1 by norm_num, Real.rpow_one, div_self (by positivity)]
        · set y := (2 / 5 : ℝ) * Real.log (r : ℝ)
          have hy_lb : 1.1 ≤ y := by
            have h16 := log_two_mul_le_log (k := 4) (r := r) (by omega)
            push_cast at h16; dsimp [y]; linarith only [h16, Real.log_two_gt_d9]
          have hlog_bound :
              1 + Real.log (Real.log (r : ℝ) / Real.log 2) ≤ (r : ℝ) ^ ((2 : ℝ) / 5) := by
            have hdiv : Real.log (r : ℝ) / Real.log 2 = y * (5 / (2 * Real.log 2)) := by
              dsimp [y]; ring
            rw [hdiv, Real.log_mul (by linarith only [hy_lb]) (by positivity)]
            have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith only [hy_lb])
            have hlc : Real.log (5 / (2 * Real.log 2)) ≤ 1.3 := by
              rw [Real.log_le_iff_le_exp (by positivity)]
              have h52 : 5 / (2 * Real.log 2) ≤ 3.61 := by
                rw [div_le_iff₀ (by positivity)]; linarith only [Real.log_two_gt_d9]
              have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.3) 5
              simp [Finset.sum_range_succ, Nat.factorial] at hexp; linarith only [h52, hexp]
            have hexp_y : 1 + y + y ^ 2 / 2 ≤ (r : ℝ) ^ ((2 : ℝ) / 5) := by
              have hr25 : (r : ℝ) ^ ((2 : ℝ) / 5) = Real.exp y := by
                rw [Real.rpow_def_of_pos (by linarith only [hr5r])]; congr 1; dsimp [y]; ring
              rw [hr25]
              have hexp := Real.sum_le_exp_of_nonneg (by linarith only [hy_lb] : 0 ≤ y) 3
              simp [Finset.sum_range_succ, Nat.factorial] at hexp; linarith only [hexp]
            have hsq : y + 1.3 ≤ 1 + y + y ^ 2 / 2 := by nlinarith only [hy_lb]
            linarith only [hly, hlc, hexp_y, hsq]
          calc
            (r : ℝ) ^ ((3 : ℝ) / 5) * (p / q - 1) *
                (1 + Real.log (Real.log (r : ℝ) / Real.log 2))
                ≤ (r : ℝ) ^ ((3 : ℝ) / 5) * (1 / (r : ℝ)) * (r : ℝ) ^ ((2 : ℝ) / 5) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hp_div_r (by positivity)) hlog_bound
                    (by rwa [hexp_r] at h1p) (by positivity)
            _ = ((r : ℝ) ^ ((3 : ℝ) / 5) * (r : ℝ) ^ ((2 : ℝ) / 5)) / (r : ℝ) := by ring
            _ = 1 := by
              rw [← Real.rpow_add (by linarith only [hr5r]),
                show (3 : ℝ) / 5 + 2 / 5 = 1 by norm_num, Real.rpow_one, div_self (by positivity)]
      calc
        u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * ((p / q) * u ^ (q - p) - 1)
            = (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * (u * ((p / q) * u ^ (q - p) - 1)) := by ring
        _ ≤ (r : ℝ) ^ ((3 : ℝ) / 5) * ((p / q - 1) * (1 + Real.log (((r : ℝ) - 1) / q))) :=
            mul_le_mul (ha2.trans ha3) hu_ub hu_nonneg (by positivity)
        _ = (r : ℝ) ^ ((3 : ℝ) / 5) * (p / q - 1) * (1 + Real.log (((r : ℝ) - 1) / q)) := by ring
        _ ≤ 1 := hr25_prod
    · push Not at hreg2
      set t := 1 - u ^ q
      have ht0 : 0 ≤ t := by linarith only [Real.rpow_le_one hu0.le hu1 hq0.le]
      have ht12 : t ≤ 1 / 2 := by linarith only [hreg2]
      set c := ((r : ℝ) - 1) / (2 * q)
      have ha_exp : (1 + u ^ q) ^ (((r : ℝ) - 1) / q) ≤ (r : ℝ) * Real.exp (-(c * t)) := by
        have hsplit : (1 + u ^ q) ^ (((r : ℝ) - 1) / q) =
            (2 : ℝ) ^ (((r : ℝ) - 1) / q) * ((1 + u ^ q) / 2) ^ (((r : ℝ) - 1) / q) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
        have hhalf : (1 + u ^ q) / 2 ≤ Real.exp (-t / 2) := by
          linarith only [Real.add_one_le_exp (-t / 2)]
        have hpow_half : ((1 + u ^ q) / 2) ^ (((r : ℝ) - 1) / q) ≤ Real.exp (-(c * t)) := by
          have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr
          have hrq0 : 0 ≤ ((r : ℝ) - 1) / q := div_nonneg (by linarith only [hr3r]) hq0.le
          have := Real.rpow_le_rpow (by linarith only [hreg2]) hhalf hrq0
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at this
          refine this.trans_eq ?_; congr 1; simp only [c]; ring
        rw [hsplit, show q = pExp (r - 1) from rfl, two_pow_sub_one_div_pExp hr]
        exact mul_le_mul_of_nonneg_left hpow_half (by positivity)
      have hneg_log : -Real.log (u ^ q) ≤ 2 * t := by
        have h1 : (u ^ q)⁻¹ - 1 ≤ 2 * t := by
          rw [sub_le_iff_le_add, inv_le_comm₀ huq_pos (by positivity),
            show u ^ q = 1 - t by simp [t]]
          have hmul1 : (1 : ℝ) ≤ (2 * t + 1) * (1 - t) := by nlinarith only [ht0, ht12]
          calc
            (2 * t + 1)⁻¹ = (2 * t + 1)⁻¹ * 1 := (mul_one _).symm
            _ ≤ (2 * t + 1)⁻¹ * ((2 * t + 1) * (1 - t)) :=
                mul_le_mul_of_nonneg_left hmul1 (by positivity)
            _ = 1 - t := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        linarith only [Real.log_inv (u ^ q), h1, Real.log_le_sub_one_of_pos (inv_pos.mpr huq_pos)]
      have hu_ub : u * ((p / q) * u ^ (q - p) - 1) ≤ (p / q - 1) * (1 + 2 * t) := by
        rw [hu_mul, ← hp_sub_q_div_r]
        have h2 := mul_le_mul_of_nonneg_left hneg_log (by positivity : 0 ≤ (p - q) / q)
        nlinarith only [hu1qp_le, hu_diff_log, h2, hpq_nn, hp_sub_q_div_r]
      have hc_eq : c = Real.log (r : ℝ) / (2 * Real.log 2) := by
        have hr3r : (3 : ℝ) ≤ r := by exact_mod_cast hr
        simp only [c]; rw [show q = pExp (r - 1) from rfl, pExp_prev_eq (by omega : 2 ≤ r)]
        have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith only [hr3r]
        field_simp
      have hc_lb : ∀ (k : ℕ), 2 ^ k ≤ r → (k : ℝ) / 2 ≤ c := fun k hk ↦ by
        rw [hc_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [log_two_mul_le_log hk]
      have hct : (r : ℝ) * (p / q - 1) * (1 + 2 * t) ≤ 1 + c * t := by
        have hr_pos : (0 : ℝ) < r := by positivity
        by_cases hr16 : 16 ≤ r
        · have hc2 : 2 ≤ c := by have := hc_lb 4 (by omega); norm_num at this; exact this
          have h1 : (r : ℝ) * (p / q - 1) ≤ 1 :=
            (le_div_iff₀' hr_pos).mp (by simpa [one_div] using hp_div_r)
          nlinarith only [hc2, h1, ht0, hpq_nn, hr_pos]
        · by_cases hr4 : r = 3
          · subst hr4
            have hq3 : 5 / 4 < q := pExp_two_bounds.1
            have hrpq : (3 : ℝ) * (p / q - 1) ≤ 3 / 5 := by
              rw [div_sub_one hq0.ne', mul_div_assoc', div_le_iff₀ hq0]
              linarith only [show p = 3 / 2 from pExp_three, hq3]
            have hc34 : 3 / 4 ≤ c := by
              rw [hc_eq, le_div_iff₀ (by positivity)]
              have h3 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((3 : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) (by norm_num)
              rw [Real.log_pow, Real.log_pow] at h3; push_cast at h3; linarith only [h3]
            nlinarith only [hrpq, hc34, ht0, ht12, hpq_nn]
          · have hsm := small_r_p_div_q_sub_one_le (by omega) (by omega : r ≤ 15)
            change (r : ℝ) * (p / q - 1) ≤ _ at hsm
            split_ifs at hsm with hr8
            · have hc32 : 3 / 2 ≤ c := by
                have := hc_lb 3 (by omega); norm_num at this; exact this
              nlinarith only [hsm, hc32, ht0, ht12, hpq_nn, hr_pos]
            · have hc1 : 1 ≤ c := by have := hc_lb 2 (by omega); norm_num at this; exact this
              nlinarith only [hsm, hc1, ht0, ht12, hpq_nn, hr_pos]
      calc
        u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * ((p / q) * u ^ (q - p) - 1)
            = (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * (u * ((p / q) * u ^ (q - p) - 1)) := by ring
        _ ≤ (r : ℝ) * Real.exp (-(c * t)) * ((p / q - 1) * (1 + 2 * t)) :=
            mul_le_mul ha_exp hu_ub hu_nonneg (by positivity)
        _ = Real.exp (-(c * t)) * ((r : ℝ) * (p / q - 1) * (1 + 2 * t)) := by ring
        _ ≤ Real.exp (-(c * t)) * Real.exp (c * t) :=
            mul_le_mul_of_nonneg_left (by linarith only [hct, Real.add_one_le_exp (c * t)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp

end Real
