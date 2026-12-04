module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial Positivity and Auxiliary Bounds for LMN Parameter Closure

This module proves the bivariate degree-4 polynomial positivity bounds, Schwarz exponent
validity bounds (`LaurentMoment.lmn_c_bounds`), and auxiliary analytic inequalities used to
close the Laurent–Mignotte–Nesterenko parameter system.
-/

public section

namespace LaurentMoment

/-! ### Elementary Numerical & Parameter Bounds for LMN Closure -/

private theorem log6_gt : (1791759 : ℝ) / 1000000 < Real.log 6 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private theorem log6_lt : Real.log 6 < (1791760 : ℝ) / 1000000 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private theorem log_ub_via_pow23 {x : ℝ} (hx : 0 < x) (a b : ℤ) :
    Real.log x ≤ (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
      x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b) - 1 := by
  have hr : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow] at h
  linarith

/-- Upper bound on the lattice-diamond radius parameter
$\sqrt{M + 1} + \sqrt{q M^2 + 1} + 1$ as a multiple of $\sqrt{q} M$ when $M \ge 17$ and
$q \ge 36$. -/
theorem tau_div_le {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {s_q τ_fac : ℝ} (hsq_pos : 0 < s_q) (hsq : s_q ≤ Real.sqrt (q : ℝ))
    (hfac : 1 + 1 / (2 * (q : ℝ) * 289) + 52427 / (10000 * 17 * s_q) ≤ τ_fac) :
    Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1 ≤
      τ_fac * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_r : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq_pos' : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hterm1 : Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) ≤
      (1 + 1 / (2 * (q : ℝ) * 289)) * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq2 : (Real.sqrt (q : ℝ) * (M : ℝ)) ^ 2 = (q : ℝ) * (M : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hM2 : (289 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hmul : (1 + 1 / (2 * (q : ℝ) * 289)) ^ 2 * ((q : ℝ) * (M : ℝ) ^ 2) =
        (q : ℝ) * (M : ℝ) ^ 2 + (M : ℝ) ^ 2 / 289 +
          (M : ℝ) ^ 2 / (4 * (q : ℝ) * 289 ^ 2) := by
      field_simp; ring
    rw [mul_pow, hsq2, hmul]
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 / 289 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : 0 ≤ (M : ℝ) ^ 2 / (4 * (q : ℝ) * 289 ^ 2) := by positivity
    linarith
  have hterm2 : Real.sqrt ((M : ℝ) + 1) + 1 ≤
      52427 / (10000 * 17 * s_q) * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    have hsqrt_M1 : Real.sqrt ((M : ℝ) + 1) ≤ 42427 / (10000 * 17) * (M : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    have h1_le : (1 : ℝ) ≤ 1 / 17 * (M : ℝ) := by linarith
    have hsum : Real.sqrt ((M : ℝ) + 1) + 1 ≤ 52427 / (10000 * 17) * (M : ℝ) := by linarith
    have hratio : (1 : ℝ) ≤ Real.sqrt (q : ℝ) / s_q := (one_le_div hsq_pos).mpr hsq
    calc Real.sqrt ((M : ℝ) + 1) + 1
        ≤ 52427 / (10000 * 17) * (M : ℝ) * 1 := by linarith
      _ ≤ 52427 / (10000 * 17) * (M : ℝ) * (Real.sqrt (q : ℝ) / s_q) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 52427 / (10000 * 17 * s_q) * (Real.sqrt (q : ℝ) * (M : ℝ)) := by ring
  have hcomb : Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1 ≤
      (1 + 1 / (2 * (q : ℝ) * 289) + 52427 / (10000 * 17 * s_q)) *
        (Real.sqrt (q : ℝ) * (M : ℝ)) := by linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hfac (by positivity))

private theorem lmn_W_err_le {H A : ℝ} (hH : 21 ≤ H) (hA : 1 ≤ A) :
    let M : ℕ := ⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊
    let q : ℕ := ⌊36 * A + 1 / 2⌋₊
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    Real.log (2 * (N : ℝ) * (M : ℝ) * τ) + 10 ≤ 63 / 1000 * H ^ 2 * A := by
  intro M q N τ
  have hM_ge : 17 ≤ M := by
    rw [Nat.le_floor_iff (by linarith)]; norm_num; linarith
  have hq_ge : 36 ≤ q := by
    rw [Nat.le_floor_iff (by linarith)]; norm_num; linarith
  have hM_le : (M : ℝ) ≤ 4 / 5 * H + 1 / 2 := Nat.floor_le (by linarith)
  have hq_le : (q : ℝ) ≤ 36 * A + 1 / 2 := Nat.floor_le (by linarith)
  have hM_ub : (M : ℝ) ≤ 824 / 1000 * H := by linarith
  have hq_ub : (q : ℝ) ≤ 365 / 10 * A := by linarith
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 := by
    have h := LaurentZero.card_liftedTriSet M q 0
    simp only [zero_add, mul_one] at h
    exact_mod_cast h
  have hN_ub : (N : ℝ) ≤ 25 * H ^ 2 * A := by
    rw [hN_eq]
    have hqM2 : (q : ℝ) * (M : ℝ) ^ 2 ≤ (365 / 10 * A) * (824 / 1000 * H) ^ 2 :=
      mul_le_mul hq_ub (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_ub 2)
        (by positivity) (by positivity)
    have h2M : 2 * (M : ℝ) + 1 ≤ 2 / 21 * H ^ 2 * A := by nlinarith
    nlinarith
  have hsq_ge6 : (6 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    linarith
  have htau_ub : τ ≤ 10515 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    refine tau_div_le hM_ge hq_ge (by norm_num : (0 : ℝ) < 6) hsq_ge6 ?_
    have hq_r : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hinv : 1 / (2 * (q : ℝ) * 289) ≤ 1 / (2 * 36 * 289) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsq_ub : Real.sqrt (q : ℝ) ≤ 605 / 100 * Real.sqrt A := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have htau_HA : τ ≤ 5242 / 1000 * H * Real.sqrt A := by
    have h1 : Real.sqrt (q : ℝ) * (M : ℝ) ≤ 605 / 100 * Real.sqrt A * (824 / 1000 * H) :=
      mul_le_mul hsq_ub hM_ub (Nat.cast_nonneg M) (by positivity)
    calc τ ≤ 10515 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := htau_ub
      _ ≤ 10515 / 10000 * (605 / 100 * Real.sqrt A * (824 / 1000 * H)) := by nlinarith
      _ ≤ 5242 / 1000 * H * Real.sqrt A := by
          have : 0 ≤ H * Real.sqrt A := by positivity
          nlinarith
  set X : ℝ := H ^ 2 * A
  have hX : 441 ≤ X := by simp only [X]; nlinarith
  have hprod_le : 2 * (N : ℝ) * (M : ℝ) * τ ≤ 216 * X ^ 2 := by
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have htau_nn : 0 ≤ τ := by positivity
    have hsqA : Real.sqrt A ≤ A := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have h1 : 2 * (N : ℝ) * (M : ℝ) ≤ 2 * (25 * H ^ 2 * A) * (824 / 1000 * H) := by
      have := mul_le_mul hN_ub hM_ub hM_nn (by positivity)
      linarith
    have h2 : 2 * (N : ℝ) * (M : ℝ) * τ ≤
        (2 * (25 * H ^ 2 * A) * (824 / 1000 * H)) * (5242 / 1000 * H * Real.sqrt A) :=
      mul_le_mul h1 htau_HA htau_nn (by positivity)
    have h3 : (2 * (25 * H ^ 2 * A) * (824 / 1000 * H)) * (5242 / 1000 * H * Real.sqrt A) ≤
        (2 * (25 * H ^ 2 * A) * (824 / 1000 * H)) * (5242 / 1000 * H * A) := by
      have : 0 ≤ 2 * (25 * H ^ 2 * A) * (824 / 1000 * H) * (5242 / 1000 * H) := by positivity
      nlinarith
    have h4 : (2 * (25 * H ^ 2 * A) * (824 / 1000 * H)) * (5242 / 1000 * H * A) ≤
        216 * X ^ 2 := by
      have : 0 ≤ X ^ 2 := by positivity
      simp only [X]; nlinarith
    linarith
  have hpos : 0 < 2 * (N : ℝ) * (M : ℝ) * τ := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      rw [hN_eq]; positivity
    have htau_pos : 0 < τ := by positivity
    positivity
  have hlogX := log_ub_via_pow23 (show 0 < X by linarith) 4 3
  have hpow43 : (2 : ℝ) ^ (4 : ℤ) * (3 : ℝ) ^ (3 : ℤ) = 432 := by norm_num
  rw [hpow43] at hlogX
  have hlog216 : Real.log (216 * X ^ 2) = 3 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity),
      show (216 : ℝ) = 2 ^ 3 * 3 ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_le : Real.log (2 * (N : ℝ) * (M : ℝ) * τ) ≤ Real.log (216 * X ^ 2) :=
    Real.log_le_log hpos hprod_le
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_three_lt_d9
  rw [hlog216] at hlog_le
  simp only [Int.cast_ofNat] at hlogX
  have hcomb : Real.log (2 * (N : ℝ) * (M : ℝ) * τ) + 10 ≤
      11 * Real.log 2 + 9 * Real.log 3 + 8 + X / 216 := by linarith
  have hfinal : 11 * Real.log 2 + 9 * Real.log 3 + 8 + X / 216 ≤ 63 / 1000 * X := by
    linarith
  have htr : Real.log (2 * (N : ℝ) * (M : ℝ) * τ) + 10 ≤ 63 / 1000 * (H ^ 2 * A) := by
    simpa only [X] using hcomb.trans hfinal
  linarith

/-- Parameter validity bounds for the Schwarz exponent
$c = 24.277 H^2 A / (N \log 6)$: $1/3 \le c < 1$, $1 \le c N$, and the remainder
$\log(2 N M \tau) + 10 + c N \log 6 \le 24.34 H^2 A$. -/
theorem lmn_c_bounds {H A : ℝ} (hH : 21 ≤ H) (hA : 1 ≤ A) :
    let M : ℕ := ⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊
    let q : ℕ := ⌊36 * A + 1 / 2⌋₊
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let c : ℝ := 24277 / 1000 * H ^ 2 * A / ((N : ℝ) * Real.log 6)
    1 / 3 ≤ c ∧ c < 1 ∧ 1 ≤ c * (N : ℝ) ∧
      c * (N : ℝ) * Real.log 6 + Real.log (2 * (N : ℝ) * (M : ℝ) * τ) + 10 ≤
        2434 / 100 * H ^ 2 * A := by
  intro M q N τ c
  have hM_ge : (4 / 5 : ℝ) * H - 1 / 2 < (M : ℝ) := by
    have := Nat.lt_floor_add_one ((4 / 5 : ℝ) * H + 1 / 2); linarith
  have hM_le : (M : ℝ) ≤ 4 / 5 * H + 1 / 2 := Nat.floor_le (by linarith)
  have hq_ge : 36 * A - 1 / 2 < (q : ℝ) := by
    have := Nat.lt_floor_add_one (36 * A + 1 / 2); linarith
  have hq_le : (q : ℝ) ≤ 36 * A + 1 / 2 := Nat.floor_le (by linarith)
  have hM_lb : 776 / 1000 * H ≤ (M : ℝ) := by linarith
  have hM_ub : (M : ℝ) ≤ 824 / 1000 * H := by linarith
  have hq_lb : 355 / 10 * A ≤ (q : ℝ) := by linarith
  have hq_ub : (q : ℝ) ≤ 365 / 10 * A := by linarith
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 := by
    have h := LaurentZero.card_liftedTriSet M q 0
    simp only [zero_add, mul_one] at h
    exact_mod_cast h
  have hN_lb : 21 * H ^ 2 * A ≤ (N : ℝ) := by
    rw [hN_eq]
    have hqM2 : (355 / 10 * A) * (776 / 1000 * H) ^ 2 ≤ (q : ℝ) * (M : ℝ) ^ 2 :=
      mul_le_mul hq_lb (pow_le_pow_left₀ (by positivity) hM_lb 2) (by positivity) (by positivity)
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hN_ub : (N : ℝ) ≤ 25 * H ^ 2 * A := by
    rw [hN_eq]
    have hqM2 : (q : ℝ) * (M : ℝ) ^ 2 ≤ (365 / 10 * A) * (824 / 1000 * H) ^ 2 :=
      mul_le_mul hq_ub (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_ub 2)
        (by positivity) (by positivity)
    have h2M : 2 * (M : ℝ) + 1 ≤ 2 / 21 * H ^ 2 * A := by nlinarith
    nlinarith
  have hlog6_lo := log6_gt
  have hlog6_hi := log6_lt
  have hlog6_pos : 0 < Real.log 6 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hden_pos : 0 < (N : ℝ) * Real.log 6 := mul_pos hN_pos hlog6_pos
  have hc_ge : 1 / 3 ≤ c := by
    simp only [c]
    rw [le_div_iff₀ hden_pos]
    have h1 : (N : ℝ) * Real.log 6 ≤ (25 * H ^ 2 * A) * (1791760 / 1000000) :=
      mul_le_mul hN_ub hlog6_hi.le hlog6_pos.le (by positivity)
    nlinarith
  have hc_lt : c < 1 := by
    simp only [c]
    rw [div_lt_one hden_pos]
    have h1 : (21 * H ^ 2 * A) * (1791759 / 1000000) < (N : ℝ) * Real.log 6 :=
      mul_lt_mul' hN_lb hlog6_lo (by positivity) (by positivity)
    nlinarith
  have hcN : 1 ≤ c * (N : ℝ) := by
    have : c * (N : ℝ) = 24277 / 1000 * H ^ 2 * A / Real.log 6 := by
      simp only [c]; field_simp
    rw [this, one_le_div hlog6_pos]
    nlinarith
  have hcNlog : c * (N : ℝ) * Real.log 6 = 24277 / 1000 * H ^ 2 * A := by
    simp only [c]; field_simp
  have hW := lmn_W_err_le hH hA
  exact ⟨hc_ge, hc_lt, hcN, by linarith⟩

/-! ### Bivariate Polynomial Positivity Engine and Main Parameter Contradiction -/

private theorem term_ge_neg_abs (c x y A B : ℝ) (hx : |x| ≤ A) (hy : |y| ≤ B) :
    -(|c| * A * B) ≤ c * x * y := by
  have h1 : |c * x * y| ≤ |c| * A * B := by
    rw [abs_mul, abs_mul]
    have hA : 0 ≤ A := le_trans (abs_nonneg x) hx
    calc |c| * |x| * |y| ≤ |c| * A * |y| := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx (abs_nonneg c)) (abs_nonneg y)
      _ ≤ |c| * A * B := mul_le_mul_of_nonneg_left hy (mul_nonneg (abs_nonneg c) hA)
  linarith [neg_abs_le (c * x * y)]

private theorem even_term_ge (c x A : ℝ) (hx0 : 0 ≤ x) (hxA : x ≤ A) :
    -(max (-c) 0 * A) ≤ c * x := by
  rcases le_total 0 c with hc | hc
  · have h1 : max (-c) 0 = 0 := max_eq_right (by linarith)
    rw [h1, zero_mul, neg_zero]
    exact mul_nonneg hc hx0
  · have h1 : max (-c) 0 = -c := max_eq_left (by linarith)
    rw [h1]
    nlinarith

private theorem bivar_deg4_pos {dm ds dsm : ℝ} (hdm : |dm| ≤ 1 / 42) (hds : |ds| ≤ dsm)
    (_hdsm : 0 ≤ dsm)
    (α44 α43 α34 α32 α22 α20 α14 α10 α00 : ℝ)
    (hpos :
      let c00 : ℝ := 331776 / 625 * α44 + 55296 / 625 * α43 + 82944 / 125 * α34 +
        2304 / 125 * α32 + 576 / 25 * α22 + 16 / 25 * α20 + 5184 / 5 * α14 + 4 / 5 * α10 + α00
      let c01 : ℝ := 221184 / 625 * α44 + 27648 / 625 * α43 + 55296 / 125 * α34 +
        768 / 125 * α32 + 192 / 25 * α22 + 3456 / 5 * α14
      let c02 : ℝ := 55296 / 625 * α44 + 4608 / 625 * α43 + 13824 / 125 * α34 +
        64 / 125 * α32 + 16 / 25 * α22 + 864 / 5 * α14
      let c03 : ℝ := 6144 / 625 * α44 + 256 / 625 * α43 + 1536 / 125 * α34 + 96 / 5 * α14
      let c04 : ℝ := 256 / 625 * α44 + 64 / 125 * α34 + 4 / 5 * α14
      let c10 : ℝ := 331776 / 125 * α44 + 55296 / 125 * α43 + 62208 / 25 * α34 +
        1728 / 25 * α32 + 288 / 5 * α22 + 8 / 5 * α20 + 1296 * α14 + α10
      let c11 : ℝ := 221184 / 125 * α44 + 27648 / 125 * α43 + 41472 / 25 * α34 +
        576 / 25 * α32 + 96 / 5 * α22 + 864 * α14
      let c12 : ℝ := 55296 / 125 * α44 + 4608 / 125 * α43 + 10368 / 25 * α34 +
        48 / 25 * α32 + 8 / 5 * α22 + 216 * α14
      let c13 : ℝ := 6144 / 125 * α44 + 256 / 125 * α43 + 1152 / 25 * α34 + 24 * α14
      let c14 : ℝ := 256 / 125 * α44 + 48 / 25 * α34 + α14
      let c20 : ℝ := 124416 / 25 * α44 + 20736 / 25 * α43 + 15552 / 5 * α34 +
        432 / 5 * α32 + 36 * α22 + α20
      let c21 : ℝ := 82944 / 25 * α44 + 10368 / 25 * α43 + 10368 / 5 * α34 +
        144 / 5 * α32 + 12 * α22
      let c22 : ℝ := 20736 / 25 * α44 + 1728 / 25 * α43 + 2592 / 5 * α34 +
        12 / 5 * α32 + α22
      let c23 : ℝ := 2304 / 25 * α44 + 96 / 25 * α43 + 288 / 5 * α34
      let c24 : ℝ := 96 / 25 * α44 + 12 / 5 * α34
      let c30 : ℝ := 20736 / 5 * α44 + 3456 / 5 * α43 + 1296 * α34 + 36 * α32
      let c31 : ℝ := 13824 / 5 * α44 + 1728 / 5 * α43 + 864 * α34 + 12 * α32
      let c32 : ℝ := 3456 / 5 * α44 + 288 / 5 * α43 + 216 * α34 + α32
      let c33 : ℝ := 384 / 5 * α44 + 16 / 5 * α43 + 24 * α34
      let c34 : ℝ := 16 / 5 * α44 + α34
      let c40 : ℝ := 1296 * α44 + 216 * α43
      let c41 : ℝ := 864 * α44 + 108 * α43
      let c42 : ℝ := 216 * α44 + 18 * α43
      let c43 : ℝ := 24 * α44 + α43
      let c44 : ℝ := α44
      0 < c00
        - |c01| * dsm - |c02| * dsm ^ 2 - |c03| * dsm ^ 3 - |c04| * dsm ^ 4
        - |c10| * (1 / 42) - |c11| * (1 / 42) * dsm - |c12| * (1 / 42) * dsm ^ 2
          - |c13| * (1 / 42) * dsm ^ 3 - |c14| * (1 / 42) * dsm ^ 4
        - max (-c20) 0 * (1 / 42) ^ 2 - |c21| * (1 / 42) ^ 2 * dsm
          - |c22| * (1 / 42) ^ 2 * dsm ^ 2 - |c23| * (1 / 42) ^ 2 * dsm ^ 3
          - |c24| * (1 / 42) ^ 2 * dsm ^ 4
        - |c30| * (1 / 42) ^ 3 - |c31| * (1 / 42) ^ 3 * dsm
          - |c32| * (1 / 42) ^ 3 * dsm ^ 2 - |c33| * (1 / 42) ^ 3 * dsm ^ 3
          - |c34| * (1 / 42) ^ 3 * dsm ^ 4
        - max (-c40) 0 * (1 / 42) ^ 4 - |c41| * (1 / 42) ^ 4 * dsm
          - |c42| * (1 / 42) ^ 4 * dsm ^ 2 - |c43| * (1 / 42) ^ 4 * dsm ^ 3
          - |c44| * (1 / 42) ^ 4 * dsm ^ 4) :
    0 < α44 * (4 / 5 + dm) ^ 4 * (6 + ds) ^ 4 + α43 * (4 / 5 + dm) ^ 4 * (6 + ds) ^ 3 +
      α34 * (4 / 5 + dm) ^ 3 * (6 + ds) ^ 4 + α32 * (4 / 5 + dm) ^ 3 * (6 + ds) ^ 2 +
      α22 * (4 / 5 + dm) ^ 2 * (6 + ds) ^ 2 + α20 * (4 / 5 + dm) ^ 2 +
      α14 * (4 / 5 + dm) * (6 + ds) ^ 4 + α10 * (4 / 5 + dm) + α00 := by
  dsimp only at hpos
  set c00 : ℝ := 331776 / 625 * α44 + 55296 / 625 * α43 + 82944 / 125 * α34 +
    2304 / 125 * α32 + 576 / 25 * α22 + 16 / 25 * α20 + 5184 / 5 * α14 + 4 / 5 * α10 + α00
  set c01 : ℝ := 221184 / 625 * α44 + 27648 / 625 * α43 + 55296 / 125 * α34 +
    768 / 125 * α32 + 192 / 25 * α22 + 3456 / 5 * α14
  set c02 : ℝ := 55296 / 625 * α44 + 4608 / 625 * α43 + 13824 / 125 * α34 +
    64 / 125 * α32 + 16 / 25 * α22 + 864 / 5 * α14
  set c03 : ℝ := 6144 / 625 * α44 + 256 / 625 * α43 + 1536 / 125 * α34 + 96 / 5 * α14
  set c04 : ℝ := 256 / 625 * α44 + 64 / 125 * α34 + 4 / 5 * α14
  set c10 : ℝ := 331776 / 125 * α44 + 55296 / 125 * α43 + 62208 / 25 * α34 +
    1728 / 25 * α32 + 288 / 5 * α22 + 8 / 5 * α20 + 1296 * α14 + α10
  set c11 : ℝ := 221184 / 125 * α44 + 27648 / 125 * α43 + 41472 / 25 * α34 +
    576 / 25 * α32 + 96 / 5 * α22 + 864 * α14
  set c12 : ℝ := 55296 / 125 * α44 + 4608 / 125 * α43 + 10368 / 25 * α34 +
    48 / 25 * α32 + 8 / 5 * α22 + 216 * α14
  set c13 : ℝ := 6144 / 125 * α44 + 256 / 125 * α43 + 1152 / 25 * α34 + 24 * α14
  set c14 : ℝ := 256 / 125 * α44 + 48 / 25 * α34 + α14
  set c20 : ℝ := 124416 / 25 * α44 + 20736 / 25 * α43 + 15552 / 5 * α34 +
    432 / 5 * α32 + 36 * α22 + α20
  set c21 : ℝ := 82944 / 25 * α44 + 10368 / 25 * α43 + 10368 / 5 * α34 +
    144 / 5 * α32 + 12 * α22
  set c22 : ℝ := 20736 / 25 * α44 + 1728 / 25 * α43 + 2592 / 5 * α34 +
    12 / 5 * α32 + α22
  set c23 : ℝ := 2304 / 25 * α44 + 96 / 25 * α43 + 288 / 5 * α34
  set c24 : ℝ := 96 / 25 * α44 + 12 / 5 * α34
  set c30 : ℝ := 20736 / 5 * α44 + 3456 / 5 * α43 + 1296 * α34 + 36 * α32
  set c31 : ℝ := 13824 / 5 * α44 + 1728 / 5 * α43 + 864 * α34 + 12 * α32
  set c32 : ℝ := 3456 / 5 * α44 + 288 / 5 * α43 + 216 * α34 + α32
  set c33 : ℝ := 384 / 5 * α44 + 16 / 5 * α43 + 24 * α34
  set c34 : ℝ := 16 / 5 * α44 + α34
  set c40 : ℝ := 1296 * α44 + 216 * α43
  set c41 : ℝ := 864 * α44 + 108 * α43
  set c42 : ℝ := 216 * α44 + 18 * α43
  set c43 : ℝ := 24 * α44 + α43
  set c44 : ℝ := α44
  have hexp :
      α44 * (4 / 5 + dm) ^ 4 * (6 + ds) ^ 4 + α43 * (4 / 5 + dm) ^ 4 * (6 + ds) ^ 3 +
        α34 * (4 / 5 + dm) ^ 3 * (6 + ds) ^ 4 + α32 * (4 / 5 + dm) ^ 3 * (6 + ds) ^ 2 +
        α22 * (4 / 5 + dm) ^ 2 * (6 + ds) ^ 2 + α20 * (4 / 5 + dm) ^ 2 +
        α14 * (4 / 5 + dm) * (6 + ds) ^ 4 + α10 * (4 / 5 + dm) + α00 =
      c00 + c01 * 1 * ds + c02 * 1 * ds ^ 2 + c03 * 1 * ds ^ 3 + c04 * 1 * ds ^ 4 +
        c10 * dm * 1 + c11 * dm * ds + c12 * dm * ds ^ 2 + c13 * dm * ds ^ 3 + c14 * dm * ds ^ 4 +
        c20 * dm ^ 2 + c21 * dm ^ 2 * ds + c22 * dm ^ 2 * ds ^ 2 +
          c23 * dm ^ 2 * ds ^ 3 + c24 * dm ^ 2 * ds ^ 4 +
        c30 * dm ^ 3 * 1 + c31 * dm ^ 3 * ds + c32 * dm ^ 3 * ds ^ 2 +
          c33 * dm ^ 3 * ds ^ 3 + c34 * dm ^ 3 * ds ^ 4 +
        c40 * dm ^ 4 + c41 * dm ^ 4 * ds + c42 * dm ^ 4 * ds ^ 2 +
          c43 * dm ^ 4 * ds ^ 3 + c44 * dm ^ 4 * ds ^ 4 := by
    simp only [c00, c01, c02, c03, c04, c10, c11, c12, c13, c14, c20, c21, c22, c23, c24,
      c30, c31, c32, c33, c34, c40, c41, c42, c43, c44]
    ring
  rw [hexp]
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hdm2 : |dm ^ 2| ≤ (1 / 42 : ℝ) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdm 2
  have hdm3 : |dm ^ 3| ≤ (1 / 42 : ℝ) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdm 3
  have hdm4 : |dm ^ 4| ≤ (1 / 42 : ℝ) ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdm 4
  have hds2 : |ds ^ 2| ≤ dsm ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hds 2
  have hds3 : |ds ^ 3| ≤ dsm ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hds 3
  have hds4 : |ds ^ 4| ≤ dsm ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hds 4
  have hdm2_le : dm ^ 2 ≤ (1 / 42 : ℝ) ^ 2 := by rwa [abs_of_nonneg (sq_nonneg dm)] at hdm2
  have hdm4_le : dm ^ 4 ≤ (1 / 42 : ℝ) ^ 4 := by rwa [abs_of_nonneg (by positivity)] at hdm4
  have b01 := term_ge_neg_abs c01 1 ds 1 dsm h1 hds
  have b02 := term_ge_neg_abs c02 1 (ds ^ 2) 1 (dsm ^ 2) h1 hds2
  have b03 := term_ge_neg_abs c03 1 (ds ^ 3) 1 (dsm ^ 3) h1 hds3
  have b04 := term_ge_neg_abs c04 1 (ds ^ 4) 1 (dsm ^ 4) h1 hds4
  have b10 := term_ge_neg_abs c10 dm 1 (1 / 42) 1 hdm h1
  have b11 := term_ge_neg_abs c11 dm ds (1 / 42) dsm hdm hds
  have b12 := term_ge_neg_abs c12 dm (ds ^ 2) (1 / 42) (dsm ^ 2) hdm hds2
  have b13 := term_ge_neg_abs c13 dm (ds ^ 3) (1 / 42) (dsm ^ 3) hdm hds3
  have b14 := term_ge_neg_abs c14 dm (ds ^ 4) (1 / 42) (dsm ^ 4) hdm hds4
  have b20 := even_term_ge c20 (dm ^ 2) ((1 / 42 : ℝ) ^ 2) (sq_nonneg _) hdm2_le
  have b21 := term_ge_neg_abs c21 (dm ^ 2) ds ((1 / 42) ^ 2) dsm hdm2 hds
  have b22 := term_ge_neg_abs c22 (dm ^ 2) (ds ^ 2) ((1 / 42) ^ 2) (dsm ^ 2) hdm2 hds2
  have b23 := term_ge_neg_abs c23 (dm ^ 2) (ds ^ 3) ((1 / 42) ^ 2) (dsm ^ 3) hdm2 hds3
  have b24 := term_ge_neg_abs c24 (dm ^ 2) (ds ^ 4) ((1 / 42) ^ 2) (dsm ^ 4) hdm2 hds4
  have b30 := term_ge_neg_abs c30 (dm ^ 3) 1 ((1 / 42) ^ 3) 1 hdm3 h1
  have b31 := term_ge_neg_abs c31 (dm ^ 3) ds ((1 / 42) ^ 3) dsm hdm3 hds
  have b32 := term_ge_neg_abs c32 (dm ^ 3) (ds ^ 2) ((1 / 42) ^ 3) (dsm ^ 2) hdm3 hds2
  have b33 := term_ge_neg_abs c33 (dm ^ 3) (ds ^ 3) ((1 / 42) ^ 3) (dsm ^ 3) hdm3 hds3
  have b34 := term_ge_neg_abs c34 (dm ^ 3) (ds ^ 4) ((1 / 42) ^ 3) (dsm ^ 4) hdm3 hds4
  have b40 := even_term_ge c40 (dm ^ 4) ((1 / 42 : ℝ) ^ 4) (by positivity) hdm4_le
  have b41 := term_ge_neg_abs c41 (dm ^ 4) ds ((1 / 42) ^ 4) dsm hdm4 hds
  have b42 := term_ge_neg_abs c42 (dm ^ 4) (ds ^ 2) ((1 / 42) ^ 4) (dsm ^ 2) hdm4 hds2
  have b43 := term_ge_neg_abs c43 (dm ^ 4) (ds ^ 3) ((1 / 42) ^ 4) (dsm ^ 3) hdm4 hds3
  have b44 := term_ge_neg_abs c44 (dm ^ 4) (ds ^ 4) ((1 / 42) ^ 4) (dsm ^ 4) hdm4 hds4
  linarith

/-- Monotonicity of the core LMN closure polynomial in `h ∈ [0, 1 / 21]`: replacing `h` by its
upper endpoint `1 / 21` only decreases the expression when `m ≥ 77 / 100`, `s ≥ 59 / 10`,
`e ∈ [0, 8 / 5]`, and `C_h ≥ -1 / 2`. -/
theorem core_poly_h_mono {K C_h e m s h : ℝ}
    (hm_lo : 77 / 100 ≤ m) (hs_lo : 59 / 10 ≤ s) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 21)
    (he0 : 0 ≤ e) (he1 : e ≤ 8 / 5) (hCh : -1 / 2 ≤ C_h) :
    let log6_lo : ℝ := 1791759 / 1000000
    let log6_hi : ℝ := 1791760 / 1000000
    let W : ℝ := 24277 / 1000
    let h0 : ℝ := 1 / 21
    let Q : ℝ := s ^ 2
    let n_lo : ℝ := Q * m ^ 2 + e * m * h
    let n_hi : ℝ := Q * m ^ 2 + 2 * m * h + h ^ 2
    let sk_hi : ℝ := Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2
    (log6_lo / 4 * (Q * m ^ 2 + e * m * h0) ^ 2 + W / 2 * (Q * m ^ 2 + e * m * h0) -
        82234 / 1000) -
      log6_hi * ((Q * m ^ 2 + 2 * m * h0 + h0 ^ 2) * h0 ^ 2 / 2 +
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h0 ^ 2 / 6 + Q * m ^ 2 * h0 / 2) * h0) -
      K * s ^ 3 * m ^ 4 -
      (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h0 ^ 2 / 6 + Q * m ^ 2 * h0 / 2) -
      C_h * Q ^ 2 * m ^ 3 * h0 ≤
    (log6_lo / 4 * n_lo ^ 2 + W / 2 * n_lo - 82234 / 1000) -
      log6_hi * (n_hi * h ^ 2 / 2 + sk_hi * h) - K * s ^ 3 * m ^ 4 - sk_hi -
      C_h * Q ^ 2 * m ^ 3 * h := by
  intro log6_lo log6_hi W h0 Q n_lo n_hi sk_hi
  set f1 : ℝ := log6_lo / 2 * e * Q * m ^ 3 + W / 2 * e * m -
    log6_hi * (Q ^ 2 * m ^ 3 / 3) - Q * m ^ 2 / 2 - C_h * Q ^ 2 * m ^ 3
  set f2 : ℝ := log6_lo / 4 * e ^ 2 * m ^ 2 - log6_hi * Q * m ^ 2 - Q ^ 2 * m / 6
  set f3 : ℝ := -log6_hi * (m + Q ^ 2 * m / 6)
  set f4 : ℝ := -log6_hi / 2
  have hdiff :
      ((log6_lo / 4 * n_lo ^ 2 + W / 2 * n_lo - 82234 / 1000) -
          log6_hi * (n_hi * h ^ 2 / 2 + sk_hi * h) - K * s ^ 3 * m ^ 4 - sk_hi -
          C_h * Q ^ 2 * m ^ 3 * h) -
      ((log6_lo / 4 * (Q * m ^ 2 + e * m * h0) ^ 2 + W / 2 * (Q * m ^ 2 + e * m * h0) -
          82234 / 1000) -
        log6_hi * ((Q * m ^ 2 + 2 * m * h0 + h0 ^ 2) * h0 ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h0 ^ 2 / 6 + Q * m ^ 2 * h0 / 2) * h0) -
        K * s ^ 3 * m ^ 4 -
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h0 ^ 2 / 6 + Q * m ^ 2 * h0 / 2) -
        C_h * Q ^ 2 * m ^ 3 * h0) =
      (-f1) * (h0 - h) + (-f2) * (h0 ^ 2 - h ^ 2) + (-f3) * (h0 ^ 3 - h ^ 3) +
        (-f4) * (h0 ^ 4 - h ^ 4) := by
    simp only [f1, f2, f3, f4, n_lo, n_hi, sk_hi]; ring
  have hQ : 34 ≤ Q := by simp only [Q]; nlinarith only [hs_lo]
  have hm_pos : 0 < m := by linarith only [hm_lo]
  have hf1_neg : 0 ≤ -f1 := by
    have h1 : (9 / 100 : ℝ) * Q ^ 2 * m ^ 3 ≤ (log6_hi / 3 + C_h) * Q ^ 2 * m ^ 3 := by
      have hcoef : (9 / 100 : ℝ) ≤ log6_hi / 3 + C_h := by
        simp only [log6_hi]; linarith only [hCh]
      have hqm : 0 ≤ Q ^ 2 * m ^ 3 := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hqm
    have h2 : log6_lo / 2 * e * Q * m ^ 3 ≤ 15 / 10 * Q * m ^ 3 := by
      have hcoef : log6_lo / 2 * e ≤ 15 / 10 := by
        simp only [log6_lo]; linarith only [he1]
      have hqm : 0 ≤ Q * m ^ 3 := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hqm
    have h3 : W / 2 * e * m ≤ 20 * m := by
      have hcoef : W / 2 * e ≤ 20 := by
        simp only [W]; linarith only [he1]
      exact mul_le_mul_of_nonneg_right hcoef hm_pos.le
    have hQ1 : 15 / 10 * Q * m ^ 3 ≤ 5 / 100 * Q ^ 2 * m ^ 3 := by
      have hq : (15 / 10 : ℝ) ≤ 5 / 100 * Q := by linarith only [hQ]
      have hqm : 0 ≤ Q * m ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right hq hqm
      linarith only [this]
    have hQ2 : 20 * m ≤ 4 / 100 * Q ^ 2 * m ^ 3 := by
      have hm2 : 59 / 100 ≤ m ^ 2 := by nlinarith only [hm_lo]
      have hQ2_ge : 1156 ≤ Q ^ 2 := by nlinarith only [hQ]
      have hqm2 : 500 ≤ Q ^ 2 * m ^ 2 := by nlinarith only [hm2, hQ2_ge]
      have hcoef : (20 : ℝ) ≤ 4 / 100 * (Q ^ 2 * m ^ 2) := by linarith only [hqm2]
      have := mul_le_mul_of_nonneg_right hcoef hm_pos.le
      linarith only [this]
    have hQ2m2 : 0 ≤ Q * m ^ 2 / 2 := by positivity
    have hf1_rw : -f1 = (log6_hi / 3 + C_h) * Q ^ 2 * m ^ 3 + Q * m ^ 2 / 2 -
        log6_lo / 2 * e * Q * m ^ 3 - W / 2 * e * m := by
      simp only [f1]; ring
    linarith only [hf1_rw, h1, h2, h3, hQ1, hQ2, hQ2m2]
  have hf2_neg : 0 ≤ -f2 := by
    have he2 : e ^ 2 ≤ 3 := by nlinarith only [he0, he1]
    have hcoef1 : log6_lo / 4 * e ^ 2 ≤ 2 := by
      simp only [log6_lo]; linarith only [he2]
    have hcoef2 : (2 : ℝ) ≤ log6_hi * Q := by
      simp only [log6_hi]; linarith only [hQ]
    have h1 : log6_lo / 4 * e ^ 2 * m ^ 2 ≤ log6_hi * Q * m ^ 2 :=
      mul_le_mul_of_nonneg_right (hcoef1.trans hcoef2) (sq_nonneg m)
    have h3 : 0 ≤ Q ^ 2 * m / 6 := by positivity
    simp only [f2]
    linarith only [h1, h3]
  have hf3_neg : 0 ≤ -f3 := by
    have : -f3 = log6_hi * (m + Q ^ 2 * m / 6) := by simp only [f3]; ring
    rw [this]; simp only [log6_hi]; positivity
  have hf4_neg : 0 ≤ -f4 := by simp only [f4, log6_hi]; norm_num
  have hd1 : 0 ≤ h0 - h := by simp only [h0]; linarith only [hh1]
  have hd2 : 0 ≤ h0 ^ 2 - h ^ 2 := by
    have : h ^ 2 ≤ h0 ^ 2 := pow_le_pow_left₀ hh0 (by simpa [h0] using hh1) 2
    linarith only [this]
  have hd3 : 0 ≤ h0 ^ 3 - h ^ 3 := by
    have : h ^ 3 ≤ h0 ^ 3 := pow_le_pow_left₀ hh0 (by simpa [h0] using hh1) 3
    linarith only [this]
  have hd4 : 0 ≤ h0 ^ 4 - h ^ 4 := by
    have : h ^ 4 ≤ h0 ^ 4 := pow_le_pow_left₀ hh0 (by simpa [h0] using hh1) 4
    linarith only [this]
  have htot : 0 ≤ (-f1) * (h0 - h) + (-f2) * (h0 ^ 2 - h ^ 2) +
      (-f3) * (h0 ^ 3 - h ^ 3) + (-f4) * (h0 ^ 4 - h ^ 4) := by positivity
  rw [← sub_nonneg, hdiff]
  exact htot

private theorem core_poly_eq_bivar {K C_h e m s : ℝ} :
    let Q : ℝ := s ^ 2
    let n_lo : ℝ := Q * m ^ 2 + e * m * (1 / 21)
    let n_hi : ℝ := Q * m ^ 2 + 2 * m * (1 / 21) + (1 / 21) ^ 2
    let sk_hi : ℝ := Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * (1 / 21) ^ 2 / 6 + Q * m ^ 2 * (1 / 21) / 2
    (1791759 / 1000000 / 4 * n_lo ^ 2 + 24277 / 1000 / 2 * n_lo - 82234 / 1000) -
        1791760 / 1000000 * (n_hi * (1 / 21) ^ 2 / 2 + sk_hi * (1 / 21)) -
        K * s ^ 3 * m ^ 4 - sk_hi - C_h * Q ^ 2 * m ^ 3 * (1 / 21) =
      (1791759 / 1000000 / 4) * (4 / 5 + (m - 4 / 5)) ^ 4 * (6 + (s - 6)) ^ 4 +
        (-K) * (4 / 5 + (m - 4 / 5)) ^ 4 * (6 + (s - 6)) ^ 3 +
        (-(1791760 / 1000000 * (1 / 21) + 1) / 3 - C_h * (1 / 21)) *
          (4 / 5 + (m - 4 / 5)) ^ 3 * (6 + (s - 6)) ^ 4 +
        (1791759 / 1000000 / 2 * (1 / 21) * e) * (4 / 5 + (m - 4 / 5)) ^ 3 * (6 + (s - 6)) ^ 2 +
        (24277 / 1000 / 2 - 1791760 / 1000000 * (1 / 21) ^ 2 - (1 / 21) / 2) *
          (4 / 5 + (m - 4 / 5)) ^ 2 * (6 + (s - 6)) ^ 2 +
        (1791759 / 1000000 / 4 * (1 / 21) ^ 2 * e ^ 2) * (4 / 5 + (m - 4 / 5)) ^ 2 +
        (-(1791760 / 1000000 * (1 / 21) + 1) * (1 / 21) ^ 2 / 6) *
          (4 / 5 + (m - 4 / 5)) * (6 + (s - 6)) ^ 4 +
        (24277 / 1000 / 2 * (1 / 21) * e - 1791760 / 1000000 * (1 / 21) ^ 3) *
          (4 / 5 + (m - 4 / 5)) +
        (-82234 / 1000 - 1791760 / 1000000 * (1 / 21) ^ 4 / 2) := by
  dsimp only; ring

/-- Strict positivity of the core LMN closure polynomial on the box
`|m - 4 / 5| ≤ 1 / 42`, `|s - 6| ≤ 42 / 1000` in parameter regime 1. -/
theorem core_poly_pos_case1 {m s : ℝ} (hdm : |m - 4 / 5| ≤ 1 / 42)
    (hds : |s - 6| ≤ 42 / 1000) :
    let Q : ℝ := s ^ 2
    let n_lo : ℝ := Q * m ^ 2
    let n_hi : ℝ := Q * m ^ 2 + 2 * m * (1 / 21) + (1 / 21) ^ 2
    let sk_hi : ℝ := Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * (1 / 21) ^ 2 / 6 + Q * m ^ 2 * (1 / 21) / 2
    0 < (1791759 / 1000000 / 4 * n_lo ^ 2 + 24277 / 1000 / 2 * n_lo - 82234 / 1000) -
      1791760 / 1000000 * (n_hi * (1 / 21) ^ 2 / 2 + sk_hi * (1 / 21)) -
      (23966 / 100000 * (9381 / 1000)) * s ^ 3 * m ^ 4 - sk_hi -
      (-2274 / 10000) * Q ^ 2 * m ^ 3 * (1 / 21) := by
  dsimp only
  have heq := core_poly_eq_bivar (K := 23966 / 100000 * (9381 / 1000)) (C_h := -2274 / 10000)
    (e := 0) (m := m) (s := s)
  dsimp only at heq
  simp only [zero_mul, add_zero] at heq
  rw [heq]
  exact bivar_deg4_pos hdm hds (by norm_num) _ _ _ _ _ _ _ _ _ (by norm_num)

/-- Strict positivity of the core LMN closure polynomial on the box
`|m - 4 / 5| ≤ 1 / 42`, `|s - 6| ≤ 42 / 1000` in parameter regime 2. -/
theorem core_poly_pos_case2 {m s : ℝ} (hdm : |m - 4 / 5| ≤ 1 / 42)
    (hds : |s - 6| ≤ 42 / 1000) :
    let Q : ℝ := s ^ 2
    let n_lo : ℝ := Q * m ^ 2 + 8 / 5 * m * (1 / 21)
    let n_hi : ℝ := Q * m ^ 2 + 2 * m * (1 / 21) + (1 / 21) ^ 2
    let sk_hi : ℝ := Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * (1 / 21) ^ 2 / 6 + Q * m ^ 2 * (1 / 21) / 2
    0 < (1791759 / 1000000 / 4 * n_lo ^ 2 + 24277 / 1000 / 2 * n_lo - 82234 / 1000) -
      1791760 / 1000000 * (n_hi * (1 / 21) ^ 2 / 2 + sk_hi * (1 / 21)) -
      (23966 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 - sk_hi -
      (-4585 / 10000) * Q ^ 2 * m ^ 3 * (1 / 21) := by
  dsimp only
  have heq := core_poly_eq_bivar (K := 23966 / 100000 * (98965 / 10000)) (C_h := -4585 / 10000)
    (e := 8 / 5) (m := m) (s := s)
  dsimp only at heq
  rw [heq]
  exact bivar_deg4_pos hdm hds (by norm_num) _ _ _ _ _ _ _ _ _ (by norm_num)

/-- Strict positivity of the core LMN closure polynomial on the box
`|m - 4 / 5| ≤ 1 / 42`, `|s - 6| ≤ 34 / 1000` in parameter regime 3. -/
theorem core_poly_pos_case3 {m s : ℝ} (hdm : |m - 4 / 5| ≤ 1 / 42)
    (hds : |s - 6| ≤ 34 / 1000) :
    let Q : ℝ := s ^ 2
    let n_lo : ℝ := Q * m ^ 2
    let n_hi : ℝ := Q * m ^ 2 + 2 * m * (1 / 21) + (1 / 21) ^ 2
    let sk_hi : ℝ := Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * (1 / 21) ^ 2 / 6 + Q * m ^ 2 * (1 / 21) / 2
    0 < (1791759 / 1000000 / 4 * n_lo ^ 2 + 24277 / 1000 / 2 * n_lo - 82234 / 1000) -
      1791760 / 1000000 * (n_hi * (1 / 21) ^ 2 / 2 + sk_hi * (1 / 21)) -
      (23762 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 - sk_hi -
      (-4637 / 10000) * Q ^ 2 * m ^ 3 * (1 / 21) := by
  dsimp only
  have heq := core_poly_eq_bivar (K := 23762 / 100000 * (98965 / 10000)) (C_h := -4637 / 10000)
    (e := 0) (m := m) (s := s)
  dsimp only at heq
  simp only [zero_mul, add_zero] at heq
  rw [heq]
  exact bivar_deg4_pos hdm hds (by norm_num) _ _ _ _ _ _ _ _ _ (by norm_num)

/-- Linear upper bound on $(1 + t^2 + t^4)^{1/4}$ for $t \in [4/5, 1]$. -/
theorem fourth_root_ub_on_high {t : ℝ} (ht0 : 4 / 5 ≤ t) (ht1 : t ≤ 1) :
    (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) ≤ 131608 / 100000 - 59 / 100 * (1 - t) := by
  set u : ℝ := 1 - t
  have hu0 : 0 ≤ u := by simp only [u]; linarith
  have hu1 : u ≤ 1 / 5 := by simp only [u]; linarith
  have hrhs_nn : 0 ≤ 131608 / 100000 - 59 / 100 * u := by linarith
  have hpow : 1 + t ^ 2 + t ^ 4 ≤ (131608 / 100000 - 59 / 100 * u) ^ 4 := by
    have ht_eq : t = 1 - u := by simp only [u]; ring
    rw [ht_eq]
    have hdiff : (131608 / 100000 - 59 / 100 * u) ^ 4 - (1 + (1 - u) ^ 2 + (1 - u) ^ 4) ≥
        u * (62 / 100 - 339 / 100 * u + 274 / 100 * u ^ 2) := by
      have hu3 : u ^ 4 ≤ (1 / 5) * u ^ 3 := by
        have : 0 ≤ u ^ 3 := by positivity
        nlinarith
      nlinarith
    have hquad : 0 ≤ 62 / 100 - 339 / 100 * u + 274 / 100 * u ^ 2 := by
      have : 62 / 100 - 339 / 100 * u + 274 / 100 * u ^ 2 =
          516 / 10000 + (1 / 5 - u) * (2294 / 1000 + 274 / 100 * (1 / 5 - u)) := by ring
      rw [this]
      have : 0 ≤ 1 / 5 - u := by linarith
      positivity
    nlinarith
  calc (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4)
      ≤ ((131608 / 100000 - 59 / 100 * u) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    _ = 131608 / 100000 - 59 / 100 * u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]
        norm_num

/-- Upper bound `9381 / 1000` on $4 - x_1 - x_2 + 6 (x_1^4 + x_1^2 x_2^2 + x_2^4)^{1/4}$ when
$0 < x_2 \le x_1 \le 1$ and $x_2 / x_1 \le 4 / 5$. -/
theorem G_le_on_low {x₁ x₂ : ℝ} (hx₁0 : 0 < x₁) (hx₁1 : x₁ ≤ 1)
    (hx₂0 : 0 < x₂) (_hx₂le : x₂ ≤ x₁) (ht : x₂ / x₁ ≤ 4 / 5) :
    4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) ≤ 9381 / 1000 := by
  set t : ℝ := x₂ / x₁
  have ht0 : 0 ≤ t := div_nonneg hx₂0.le hx₁0.le
  have hx₂_eq : x₂ = x₁ * t := by simp only [t]; field_simp
  have hfac : (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) =
      x₁ * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) := by
    have h1 : x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4 = x₁ ^ 4 * (1 + t ^ 2 + t ^ 4) := by
      rw [hx₂_eq]; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hx₁0.le]
    norm_num
  have hroot : (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) ≤ 11968 / 10000 := by
    have hpow : 1 + t ^ 2 + t ^ 4 ≤ (11968 / 10000 : ℝ) ^ (4 : ℕ) := by
      have ht2 : t ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht 2
      have ht4 : t ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht 4
      linarith [show (1 : ℝ) + (4 / 5) ^ 2 + (4 / 5) ^ 4 ≤ (11968 / 10000) ^ (4 : ℕ) by norm_num]
    calc (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4)
        ≤ ((11968 / 10000 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ = 11968 / 10000 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hroot_ge1 : 1 ≤ (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) := by
    exact Real.one_le_rpow (by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]) (by norm_num)
  have hslope : 0 ≤ 6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - 1 - t := by linarith
  have hrew : 4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) =
      4 + x₁ * (6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - 1 - t) := by
    rw [hfac, hx₂_eq]; ring
  rw [hrew]
  -- Check sharper bound: on t in [0, 0.8], 6*(1 + t^2 + t^4)^{1/4} - t is increasing?
  -- At t = 0.8: 4 + 6*1.1968 - 1 - 0.8 = 9.3808 <= 9.381!
  -- Wait: for t <= 0.8, if we drop `- t` we get 4 + 6*1.1968 - 1 = 10.18!
  -- Keep `- t` properly! On t in [0, 0.8], 6*(1 + t^2 + t^4)^{1/4} - t <= 6.381!
  -- Proof: (1 + t^2 + t^4) <= ((6.381 + t) / 6)^4 for ALL t in [0, 0.8]!
  have htight : 6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - t ≤ 6381 / 1000 := by
    have hpow : 1 + t ^ 2 + t ^ 4 ≤ ((6381 / 1000 + t) / 6) ^ (4 : ℕ) := by
      set u : ℝ := 4 / 5 - t
      have hu0 : 0 ≤ u := by simp only [u]; linarith
      have hu1 : u ≤ 4 / 5 := by simp only [u]; linarith
      have ht_u : t = 4 / 5 - u := by simp only [u]; ring
      rw [ht_u]
      have hpol : ((6381 / 1000 + (4 / 5 - u)) / 6) ^ 4 -
            (1 + (4 / 5 - u) ^ 2 + (4 / 5 - u) ^ 4) =
          (2849240031121 / 1296000000000000 : ℝ) +
            (811651089259 / 324000000000 : ℝ) * u -
            (993873239 / 216000000 : ℝ) * u ^ 2 +
            (1029619 / 324000 : ℝ) * u ^ 3 - (1295 / 1296 : ℝ) * u ^ 4 := by ring
      have hquad : 0 ≤ (5 / 2 : ℝ) - 47 / 10 * u + 23 / 10 * u ^ 2 := by
        have : (5 / 2 : ℝ) - 47 / 10 * u + 23 / 10 * u ^ 2 =
            (23 * u - 47 / 2) ^ 2 / 230 + 91 / 920 := by ring
        rw [this]; positivity
      have hrem : 0 ≤ (2849240031121 / 1296000000000000 : ℝ) +
          (811651089259 / 324000000000 - 5 / 2 : ℝ) * u +
          (47 / 10 - 993873239 / 216000000 : ℝ) * u ^ 2 +
          u ^ 3 * ((1029619 / 324000 - 23 / 10 : ℝ) - 1295 / 1296 * u) := by
        have hc3 : 0 ≤ (1029619 / 324000 - 23 / 10 : ℝ) - 1295 / 1296 * u := by linarith
        have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
        have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have hdiff_nn : 0 ≤ ((6381 / 1000 + (4 / 5 - u)) / 6) ^ 4 -
          (1 + (4 / 5 - u) ^ 2 + (4 / 5 - u) ^ 4) := by
        rw [hpol]
        have huq : 0 ≤ u * ((5 / 2 : ℝ) - 47 / 10 * u + 23 / 10 * u ^ 2) :=
          mul_nonneg hu0 hquad
        linarith
      linarith
    have hrhs_nn : 0 ≤ (6381 / 1000 + t) / 6 := by linarith
    have h4 : (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) ≤ (6381 / 1000 + t) / 6 := by
      calc (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4)
          ≤ (((6381 / 1000 + t) / 6) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hpow (by norm_num)
        _ = (6381 / 1000 + t) / 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]; norm_num
    linarith
  have hmul : x₁ * (6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - 1 - t) ≤
      1 * (6381 / 1000 - 1) := by
    exact mul_le_mul hx₁1 (by linarith) hslope (by norm_num)
  linarith

/-- Upper bound on the determinant-size overhead $N \log N + N \log 2 + 2$ in terms of $q^2 M^3$
for $M \ge 17$, $q \ge 36$, and `ov = 164 / 10000` (or `ov = 135 / 10000` when $q \ge 45$). -/
theorem overhead_le {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {ov : ℝ}
    (hov : (q = 36 ∨ 36 ≤ q) ∧ ov = 164 / 10000 ∨ (45 ≤ q ∧ ov = 135 / 10000)) :
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 + 2 ≤
      ov * (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by
  intro N
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_r : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 := by
    have h := LaurentZero.card_liftedTriSet M q 0
    simp only [zero_add, mul_one] at h
    exact_mod_cast h
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
  have hN_le : (N : ℝ) ≤ 10034 / 10000 * ((q : ℝ) * (M : ℝ) ^ 2) := by
    rw [hN_eq]
    have hqM2 : 36 * 17 * (M : ℝ) ≤ (q : ℝ) * (M : ℝ) ^ 2 := by nlinarith
    have hqM2_1 : (36 * 289 : ℝ) ≤ (q : ℝ) * (M : ℝ) ^ 2 := by nlinarith
    nlinarith
  set y : ℝ := (q : ℝ) * (M : ℝ)
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_three_lt_d9
  rcases hov with ⟨_, rfl⟩ | ⟨hq45, rfl⟩
  · have hy : 612 ≤ y := by simp only [y]; nlinarith
    have hNy : (N : ℝ) ≤ 10034 / 360000 * y ^ 2 := by
      have h1 : (q : ℝ) * (M : ℝ) ^ 2 ≤ y ^ 2 / 36 := by
        simp only [y]; rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith
    have hlogy := log_ub_via_pow23 (by linarith : 0 < y) 6 2
    have hpow62 : (2 : ℝ) ^ (6 : ℤ) * (3 : ℝ) ^ (2 : ℤ) = 576 := by norm_num
    rw [hpow62] at hlogy
    have hlogc := log_ub_via_pow23 (by norm_num : (0 : ℝ) < 10034 / 360000) (-2) (-2)
    have hpowm : (2 : ℝ) ^ (-2 : ℤ) * (3 : ℝ) ^ (-2 : ℤ) = 1 / 36 := by norm_num
    rw [hpowm] at hlogc
    have hlogN : Real.log (N : ℝ) ≤ Real.log (10034 / 360000) + 2 * Real.log y := by
      calc Real.log (N : ℝ) ≤ Real.log (10034 / 360000 * y ^ 2) :=
            Real.log_le_log hN_pos hNy
        _ = Real.log (10034 / 360000) + 2 * Real.log y := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have hlogN_y : Real.log (N : ℝ) ≤ 1513 / 100000 * y := by
      simp only [Int.cast_ofNat, Int.cast_neg] at hlogy hlogc
      have hl2_lo := Real.log_two_gt_d9
      have hl3_lo := Real.log_three_gt_d9
      linarith
    have hNlogN : (N : ℝ) * Real.log (N : ℝ) ≤
        (10034 / 10000 * ((q : ℝ) * (M : ℝ) ^ 2)) * (1513 / 100000 * y) :=
      mul_le_mul hN_le hlogN_y (Real.log_nonneg (by rw [hN_eq]; nlinarith)) (by positivity)
    have hq2M3 : (36 : ℝ) ^ 2 * 17 ^ 3 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by nlinarith
    have hqM2_le : (q : ℝ) * (M : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 612 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have hNlog2 : (N : ℝ) * Real.log 2 ≤
        (10034 / 10000 * ((q : ℝ) * (M : ℝ) ^ 2)) * (6932 / 10000) :=
      mul_le_mul hN_le (by linarith) (Real.log_nonneg (by norm_num)) (by positivity)
    have hprod_eq : (q : ℝ) * (M : ℝ) ^ 2 * y = (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by
      simp only [y]; ring
    nlinarith
  · have hq45_r : (45 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq45
    have hy : 765 ≤ y := by simp only [y]; nlinarith
    have hNy : (N : ℝ) ≤ 10034 / 450000 * y ^ 2 := by
      have h1 : (q : ℝ) * (M : ℝ) ^ 2 ≤ y ^ 2 / 45 := by
        simp only [y]; rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith
    have hlogy := log_ub_via_pow23 (by linarith : 0 < y) 8 1
    have hpow81 : (2 : ℝ) ^ (8 : ℤ) * (3 : ℝ) ^ (1 : ℤ) = 768 := by norm_num
    rw [hpow81] at hlogy
    have hlogc := log_ub_via_pow23 (by norm_num : (0 : ℝ) < 10034 / 450000) (-4) (-1)
    have hpowm : (2 : ℝ) ^ (-4 : ℤ) * (3 : ℝ) ^ (-1 : ℤ) = 1 / 48 := by norm_num
    rw [hpowm] at hlogc
    have hlogN : Real.log (N : ℝ) ≤ Real.log (10034 / 450000) + 2 * Real.log y := by
      calc Real.log (N : ℝ) ≤ Real.log (10034 / 450000 * y ^ 2) :=
            Real.log_le_log hN_pos hNy
        _ = Real.log (10034 / 450000) + 2 * Real.log y := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have hlogN_y : Real.log (N : ℝ) ≤ 1240 / 100000 * y := by
      simp only [Int.cast_ofNat, Int.cast_neg] at hlogy hlogc
      have hl2_lo := Real.log_two_gt_d9
      have hl3_lo := Real.log_three_gt_d9
      linarith
    have hNlogN : (N : ℝ) * Real.log (N : ℝ) ≤
        (10034 / 10000 * ((q : ℝ) * (M : ℝ) ^ 2)) * (1240 / 100000 * y) :=
      mul_le_mul hN_le hlogN_y (Real.log_nonneg (by rw [hN_eq]; nlinarith)) (by positivity)
    have hq2M3 : (45 : ℝ) ^ 2 * 17 ^ 3 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by nlinarith
    have hqM2_le : (q : ℝ) * (M : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 765 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have hNlog2 : (N : ℝ) * Real.log 2 ≤
        (10034 / 10000 * ((q : ℝ) * (M : ℝ) ^ 2)) * (6932 / 10000) :=
      mul_le_mul hN_le (by linarith) (Real.log_nonneg (by norm_num)) (by positivity)
    have hprod_eq : (q : ℝ) * (M : ℝ) ^ 2 * y = (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by
      simp only [y]; ring
    nlinarith

/-- Explicit upper bound on the Hölder $(4/3, 4)$ archimedean factor
$L_{4/3}^{3/4} (2 / (15 A))^{1/4} R^{3/2}$ in terms of $C_{\mathrm{exp}} (q / A)^{3/2} M^4 A^2$
for $M \ge 17$, $q \ge 36$, and $A_1, A_2 \ge 1$. -/
theorem K4_le_const {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {A A₁ A₂ τ r_fac C_exp : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hτ : 0 ≤ τ) (hr_pos : 0 < r_fac) (hC_pos : 0 < C_exp)
    (hR : τ * Real.sqrt A + (A₁ + A₂) / 2 ≤ r_fac * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A))
    (hconst : ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / ((q : ℝ) * 17))) ^ 3 *
        (2 / 15) * r_fac ^ 6 ≤ C_exp ^ 4) :
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) ≤
      C_exp * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) ^ 4) * A ^ 2 := by
  intro L43 R
  have hA_ge : 1 ≤ A := by rw [hA]; nlinarith
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_r : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hA_pos : 0 < A := by linarith
  have hL43_nn : 0 ≤ L43 := by positivity
  have hR_nn : 0 ≤ R := by simp only [R]; positivity
  set l43_fac : ℝ := (9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / ((q : ℝ) * 17))
  have hl43_fac_nn : 0 ≤ l43_fac := by positivity
  have hM_half : ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) ≤ 10706 / 10000 * (M : ℝ) ^ ((7 : ℝ) / 3) := by
    have hrat : ((M : ℝ) + 1 / 2) / (M : ℝ) ≤ 35 / 34 := by
      rw [div_le_iff₀ hM_pos]; linarith
    have hpow7 : (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ (7 : ℕ) ≤ (10706 / 10000 : ℝ) ^ (3 : ℕ) := by
      calc (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ (7 : ℕ)
          ≤ (35 / 34 : ℝ) ^ (7 : ℕ) := pow_le_pow_left₀ (by positivity) hrat 7
        _ ≤ (10706 / 10000 : ℝ) ^ (3 : ℕ) := by norm_num
    have hrpow : (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ ((7 : ℝ) / 3) ≤ 10706 / 10000 := by
      have h1 : (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ ((7 : ℝ) / 3) =
          ((((M : ℝ) + 1 / 2) / (M : ℝ)) ^ (7 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h1]
      calc ((((M : ℝ) + 1 / 2) / (M : ℝ)) ^ (7 : ℕ)) ^ ((1 : ℝ) / 3)
          ≤ ((10706 / 10000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hpow7 (by norm_num)
        _ = 10706 / 10000 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hdiv : ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) =
        (((M : ℝ) + 1 / 2) / (M : ℝ)) ^ ((7 : ℝ) / 3) * (M : ℝ) ^ ((7 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by positivity) hM_pos.le, div_mul_cancel₀ _ hM_pos.ne']
    rw [hdiv]
    exact mul_le_mul_of_nonneg_right hrpow (by positivity)
  have hL43_le : L43 ≤ l43_fac * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) := by
    have hM10 : (M : ℝ) ^ ((10 : ℝ) / 3) = (M : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3) := by
      rw [show (10 : ℝ) / 3 = 1 + 7 / 3 by norm_num, Real.rpow_add hM_pos, Real.rpow_one]
    have hterm2 : 6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) ≤
        (9 / 35 : ℝ) * (10 / 3 * (10706 / 10000) / ((q : ℝ) * 17)) *
          (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) := by
      rw [hM10]
      have heq : (9 / 35 : ℝ) * (10 / 3 * (10706 / 10000) / ((q : ℝ) * 17)) *
            (q : ℝ) * ((M : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3)) =
          6 / 7 * (10706 / 10000) * ((M : ℝ) / 17) * (M : ℝ) ^ ((7 : ℝ) / 3) := by
        field_simp; ring
      rw [heq]
      have hM17 : (1 : ℝ) ≤ (M : ℝ) / 17 := (one_le_div (by norm_num)).mpr hM_r
      have h1 : 6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) ≤
          6 / 7 * (10706 / 10000 * (M : ℝ) ^ ((7 : ℝ) / 3)) := by linarith
      have h2 : 6 / 7 * (10706 / 10000 * (M : ℝ) ^ ((7 : ℝ) / 3)) * 1 ≤
          6 / 7 * (10706 / 10000 * (M : ℝ) ^ ((7 : ℝ) / 3)) * ((M : ℝ) / 17) :=
        mul_le_mul_of_nonneg_left hM17 (by positivity)
      linarith
    simp only [L43, l43_fac]; linarith
  set lhs : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
  set rhs : ℝ := C_exp * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) ^ 4) * A ^ 2
  have hlhs_nn : 0 ≤ lhs := by positivity
  have hrhs_nn : 0 ≤ rhs := by positivity
  have hlhs4 : lhs ^ (4 : ℕ) = L43 ^ (3 : ℕ) * (2 / (15 * A)) * R ^ (6 : ℕ) := by
    simp only [lhs, mul_pow]
    rw [← Real.rpow_natCast (L43 ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hL43_nn,
      ← Real.rpow_natCast ((2 / (15 * A)) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (R ^ ((3 : ℝ) / 2)) 4, ← Real.rpow_mul hR_nn]
    norm_num
  have hrhs4 : rhs ^ (4 : ℕ) = C_exp ^ (4 : ℕ) * (q : ℝ) ^ 6 * (M : ℝ) ^ 16 * A ^ 2 := by
    simp only [rhs, mul_pow]
    have hsq : ((Real.sqrt ((q : ℝ) / A)) ^ 3) ^ 4 = ((q : ℝ) / A) ^ 6 := by
      rw [← pow_mul, show 3 * 4 = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hsq]
    field_simp
  have hL43_cube : L43 ^ (3 : ℕ) ≤ l43_fac ^ 3 * (q : ℝ) ^ 3 * (M : ℝ) ^ 10 := by
    calc L43 ^ (3 : ℕ)
        ≤ (l43_fac * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ hL43_nn hL43_le 3
      _ = l43_fac ^ 3 * (q : ℝ) ^ 3 * ((M : ℝ) ^ ((10 : ℝ) / 3)) ^ (3 : ℕ) := by ring
      _ = l43_fac ^ 3 * (q : ℝ) ^ 3 * (M : ℝ) ^ 10 := by
          rw [← Real.rpow_natCast ((M : ℝ) ^ ((10 : ℝ) / 3)) 3, ← Real.rpow_mul hM_pos.le]
          norm_num
  have hR6 : R ^ (6 : ℕ) ≤ r_fac ^ 6 * (q : ℝ) ^ 3 * (M : ℝ) ^ 6 * A ^ 3 := by
    calc R ^ (6 : ℕ)
        ≤ (r_fac * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A)) ^ (6 : ℕ) :=
          pow_le_pow_left₀ hR_nn hR 6
      _ = r_fac ^ 6 * ((Real.sqrt (q : ℝ)) ^ 2) ^ 3 * (M : ℝ) ^ 6 * ((Real.sqrt A) ^ 2) ^ 3 := by
          ring
      _ = r_fac ^ 6 * (q : ℝ) ^ 3 * (M : ℝ) ^ 6 * A ^ 3 := by
          rw [Real.sq_sqrt hq_pos.le, Real.sq_sqrt hA_pos.le]
  have hpow4 : lhs ^ (4 : ℕ) ≤ rhs ^ (4 : ℕ) := by
    rw [hlhs4, hrhs4]
    have h1 : L43 ^ (3 : ℕ) * (2 / (15 * A)) * R ^ (6 : ℕ) ≤
        (l43_fac ^ 3 * (q : ℝ) ^ 3 * (M : ℝ) ^ 10) * (2 / (15 * A)) *
          (r_fac ^ 6 * (q : ℝ) ^ 3 * (M : ℝ) ^ 6 * A ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hL43_cube (by positivity)) hR6 (by positivity)
        (by positivity)
    have h2 : (l43_fac ^ 3 * (q : ℝ) ^ 3 * (M : ℝ) ^ 10) * (2 / (15 * A)) *
          (r_fac ^ 6 * (q : ℝ) ^ 3 * (M : ℝ) ^ 6 * A ^ 3) =
        (l43_fac ^ 3 * (2 / 15) * r_fac ^ 6) * ((q : ℝ) ^ 6 * (M : ℝ) ^ 16 * A ^ 2) := by
      field_simp
    have h3 : (l43_fac ^ 3 * (2 / 15) * r_fac ^ 6) * ((q : ℝ) ^ 6 * (M : ℝ) ^ 16 * A ^ 2) ≤
        C_exp ^ 4 * ((q : ℝ) ^ 6 * (M : ℝ) ^ 16 * A ^ 2) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    linarith
  have hpow4' : lhs ≤ rhs := by
    by_contra hlt
    push Not at hlt
    have : rhs ^ (4 : ℕ) < lhs ^ (4 : ℕ) := pow_lt_pow_left₀ hlt hrhs_nn (by decide)
    linarith
  exact hpow4'

end LaurentMoment
