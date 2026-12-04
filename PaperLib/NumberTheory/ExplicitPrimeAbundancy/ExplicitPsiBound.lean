module

public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaZero
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit Rosser–Schoenfeld Chebyshev `θ` Lower Bound

This module combines the Hann-smoothed explicit formula (`HannExplicitFormula`), the finite-height
Riemann hypothesis up to `T = 9019` (`ZetaFiniteHeight`), Stechkin's explicit zero-free region
(`ZetaZeroFree`), and the Abel-summation zero-sum bounds (`ZetaZeroSums`) to prove the
unconditional explicit lower bound

$$\theta(x) \ge x \left(1 - \frac{1}{2 \log x}\right) \qquad \text{for all } x \ge 750000.$$

The proof splits into two regimes in $u = \log x$:
1. **Regime 1** ($13.52 \le u \le 2000$): a pure-`ℕ` kernel-verified checker over 23 intervals in
   $u$ and 11 dyadic ordinate bands $[9019, 2^{14}, \dots, 2^{24}]$ plus tail $> 2^{24}$.
2. **Regime 2** ($2000 \le u$): a uniform analytical bound with $L = 1 / (4 u)$ and
   $T_0 = 40 u \sqrt{u}$.

## Main declarations

- `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld`:
  `x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x` for `750000 ≤ x`.
-/

open Complex Real

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Pure-`ℕ` kernel verifier for Regime 1 (`13.52 ≤ log x ≤ 2000`) -/

private def divCeil (a b : ℕ) : ℕ := (a + b - 1) / b

private def expNegUbNat (n : ℕ) : ℕ :=
  let P :=
    720 * 8000 ^ 6 + 720 * 8000 ^ 5 * n + 360 * 8000 ^ 4 * n ^ 2 +
    120 * 8000 ^ 3 * n ^ 3 + 30 * 8000 ^ 2 * n ^ 4 + 6 * 8000 * n ^ 5 + n ^ 6
  let q := P / 1887436800000000000
  10 ^ 76 / q ^ 8 + 1

private theorem divCeil_spec {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb_pos]
  have hnat : a ≤ divCeil a b * b := by
    unfold divCeil
    have h1 := Nat.div_add_mod (a + b - 1) b
    rw [mul_comm] at h1
    have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
    omega
  exact_mod_cast hnat

private theorem expNegUbNat_sound {n : ℕ} {y : ℝ} (hy : (n : ℝ) / 1000 ≤ y) :
    Real.exp (-y) ≤ (expNegUbNat n : ℝ) / 10 ^ 12 := by
  set P : ℕ :=
    720 * 8000 ^ 6 + 720 * 8000 ^ 5 * n + 360 * 8000 ^ 4 * n ^ 2 +
    120 * 8000 ^ 3 * n ^ 3 + 30 * 8000 ^ 2 * n ^ 4 + 6 * 8000 * n ^ 5 + n ^ 6
  set q : ℕ := P / 1887436800000000000
  have hP_ge : 720 * 8000 ^ 6 ≤ P := by simp only [P]; omega
  have hq_pos : 0 < q := by
    have : 1887436800000000000 ≤ P := le_trans (by norm_num) hP_ge
    exact Nat.div_pos this (by norm_num)
  have hq_real : (q : ℝ) / 10 ^ 8 ≤ (P : ℝ) / (720 * (8000 : ℝ) ^ 6) := by
    have hmul : q * 1887436800000000000 ≤ P := Nat.div_mul_le_self P 1887436800000000000
    have hmulR : (q : ℝ) * 1887436800000000000 ≤ (P : ℝ) := by exact_mod_cast hmul
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hpoly : (P : ℝ) / (720 * (8000 : ℝ) ^ 6) =
      1 + ((n : ℝ) / 8000) + ((n : ℝ) / 8000) ^ 2 / 2 + ((n : ℝ) / 8000) ^ 3 / 6 +
        ((n : ℝ) / 8000) ^ 4 / 24 + ((n : ℝ) / 8000) ^ 5 / 120 +
        ((n : ℝ) / 8000) ^ 6 / 720 := by
    simp only [P]; push_cast; ring
  have hexp_ge : ((q : ℝ) / 10 ^ 8) ^ 8 ≤ Real.exp ((n : ℝ) / 1000) := by
    refine exp_ge_pow_of_le (by positivity) (by norm_num : 0 < 8) (by positivity) ?_
    have hdiv : ((n : ℝ) / 1000) / (8 : ℕ) = (n : ℝ) / 8000 := by norm_num; ring
    rw [hdiv, ← hpoly]
    exact hq_real
  have hexp_y : ((q : ℝ) / 10 ^ 8) ^ 8 ≤ Real.exp y :=
    hexp_ge.trans (Real.exp_le_exp.mpr hy)
  have hq8_pos : (0 : ℝ) < (q : ℝ) ^ 8 := pow_pos (by exact_mod_cast hq_pos) 8
  have hinv : Real.exp (-y) ≤ 10 ^ 64 / (q : ℝ) ^ 8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    calc 1 / Real.exp y ≤ 1 / ((q : ℝ) / 10 ^ 8) ^ 8 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hexp_y
      _ = 10 ^ 64 / (q : ℝ) ^ 8 := by rw [div_pow]; field_simp [hq8_pos.ne']
  have hnat_ub : (10 ^ 76 : ℝ) / (q : ℝ) ^ 8 ≤ (10 ^ 76 / q ^ 8 + 1 : ℕ) := by
    rw [div_le_iff₀ hq8_pos]
    have h1 : 10 ^ 76 < (10 ^ 76 / q ^ 8 + 1) * q ^ 8 := by
      have hmod := Nat.div_add_mod (10 ^ 76) (q ^ 8)
      have hlt : 10 ^ 76 % q ^ 8 < q ^ 8 := Nat.mod_lt _ (pow_pos hq_pos 8)
      nlinarith
    exact_mod_cast h1.le
  calc Real.exp (-y) ≤ 10 ^ 64 / (q : ℝ) ^ 8 := hinv
    _ = ((10 ^ 76 : ℝ) / (q : ℝ) ^ 8) / 10 ^ 12 := by ring
    _ ≤ (expNegUbNat n : ℝ) / 10 ^ 12 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simpa only [expNegUbNat, P, q] using hnat_ub

private def log2PiLoN : ℕ := 1837870
private def log2PiHiN : ℕ := 1837880
private def fourPiLoN : ℕ := 12566370
private def eighteenPiLoN : ℕ := 56548660

private def s1BandNat (a laLo laHi lbHi : ℕ) : ℕ :=
  divCeil (((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2) * 100) fourPiLoN +
    divCeil ((8 * laHi + 46000000) * 100) a

private def s4BandNat (a b laHi lbLo : ℕ) : ℕ :=
  let aNum := 3 * (laHi - log2PiLoN) + 10 ^ 6
  let bNum := 3 * (lbLo - log2PiHiN) + 10 ^ 6
  divCeil ((aNum * b ^ 3 - bNum * a ^ 3) * 10 ^ 24) (a ^ 3 * b ^ 3 * eighteenPiLoN) +
    divCeil ((8 * laHi + 43000000) * 10 ^ 18) (a ^ 4)

private def s4TailNat (a laHi : ℕ) : ℕ :=
  let aNum := 3 * (laHi - log2PiLoN) + 10 ^ 6
  divCeil (aNum * 10 ^ 24) (a ^ 3 * eighteenPiLoN) +
    divCeil ((8 * laHi + 43000000) * 10 ^ 18) (a ^ 4)

private def cBandNat (lbHi : ℕ) : ℕ := 10 ^ 13 / (966 * lbHi)

private def bandTableFull : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (9019, 16384, 9107000, 9107200, 14 * 693147, 14 * 693148),
    (16384, 32768, 14 * 693147, 14 * 693148, 15 * 693147, 15 * 693148),
    (32768, 65536, 15 * 693147, 15 * 693148, 16 * 693147, 16 * 693148),
    (65536, 131072, 16 * 693147, 16 * 693148, 17 * 693147, 17 * 693148),
    (131072, 262144, 17 * 693147, 17 * 693148, 18 * 693147, 18 * 693148),
    (262144, 524288, 18 * 693147, 18 * 693148, 19 * 693147, 19 * 693148),
    (524288, 1048576, 19 * 693147, 19 * 693148, 20 * 693147, 20 * 693148),
    (1048576, 2097152, 20 * 693147, 20 * 693148, 21 * 693147, 21 * 693148),
    (2097152, 4194304, 21 * 693147, 21 * 693148, 22 * 693147, 22 * 693148),
    (4194304, 8388608, 22 * 693147, 22 * 693148, 23 * 693147, 23 * 693148),
    (8388608, 16777216, 23 * 693147, 23 * 693148, 24 * 693147, 24 * 693148) ]

private def bandContribNat (uLoN lN a b laLo laHi lbLo lbHi : ℕ) : ℕ :=
  let s1 := s1BandNat a laLo laHi lbHi
  let s4 := s4BandNat a b laHi lbLo
  let c := cBandNat lbHi
  let bT :=
    if 628320 < a * lN then
      min s1 (divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)))
    else s1
  divCeil (bT * expNegUbNat (c * uLoN / 10000)) (10 ^ 12)

private def sumBandsNat (uLoN lN : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b, laLo, laHi, lbLo, lbHi) :: rest =>
      bandContribNat uLoN lN a b laLo laHi lbLo lbHi + sumBandsNat uLoN lN rest

private def checkIntervalNat (uLoN uHiN lN : ℕ) : Bool :=
  let termL := divCeil (uHiN * lN) 10
  let eHalf := expNegUbNat (5 * uLoN)
  let termPsi := divCeil (44 * uHiN * eHalf) (10 ^ 9)
  let eOne := expNegUbNat (10 * uLoN)
  let termConst := divCeil (272 * uHiN * eOne) (10 ^ 8)
  let eThreeHalf := expNegUbNat (15 * uLoN)
  let termLeft := divCeil (2 * uHiN * eThreeHalf * (573 * lN + 100000)) (10 ^ 8 * lN)
  let zRH := divCeil (930 * eHalf) (10 ^ 6)
  let zBands := sumBandsNat uLoN lN bandTableFull
  let s4Tail := s4TailNat 16777216 (24 * 693148)
  let zTail := divCeil (79 * 16777216 ^ 2 * s4Tail)
    (10 * lN * ((16777216 * lN) ^ 2 - 628320 ^ 2))
  let termZ := divCeil (4 * uHiN * (zRH + zBands + zTail)) (10 ^ 4)
  (4 ≤ lN) && (lN ≤ 100000) && (termL + termPsi + termConst + termLeft + termZ ≤ 10 ^ 6)

private def checkChain (start stop : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [(uLo, uHi, lN)] => (start == uLo) && (uHi == stop) && checkIntervalNat uLo uHi lN
  | (uLo, uHi, lN) :: rest =>
      (start == uLo) && checkIntervalNat uLo uHi lN && checkChain uHi stop rest

private def intervalTable : List (ℕ × ℕ × ℕ) :=
  [ (1352, 1780, 469), (1780, 8235, 464), (8235, 18705, 393), (18705, 24502, 301),
    (24502, 28409, 260), (28409, 31365, 236), (31365, 33783, 220), (33783, 35888, 207),
    (35888, 37809, 197), (37809, 39644, 188), (39644, 41470, 180), (41470, 43350, 173),
    (43350, 45368, 166), (45368, 47612, 158), (47612, 50208, 151), (50208, 53347, 142),
    (53347, 57322, 133), (57322, 62636, 123), (62636, 70143, 112), (70143, 81300, 99),
    (81300, 97765, 86), (97765, 160010, 46), (160010, 200000, 4) ]

private theorem checkIntervalTable_eq_true :
    checkChain 1352 200000 intervalTable = true := by
  decide

private theorem s1BandNat_sound {a b laLo laHi lbHi : ℕ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hlaLo : (laLo : ℝ) / 10 ^ 6 ≤ Real.log (a : ℝ))
    (hlaHi : Real.log (a : ℝ) ≤ (laHi : ℝ) / 10 ^ 6)
    (hlbHi : Real.log (b : ℝ) ≤ (lbHi : ℝ) / 10 ^ 6)
    (hsub : log2PiHiN ≤ laLo) (hsub2 : (laLo - log2PiHiN) ^ 2 ≤ (lbHi - log2PiLoN) ^ 2) :
    zetaZeroPowSum 1 (a : ℝ) (b : ℝ) ≤ (s1BandNat a laLo laHi lbHi : ℝ) / 10 ^ 8 := by
  have haR : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have h1 := zetaZeroPowSum_one_le haR habR
  have hlog2pi_lo : (log2PiLoN : ℝ) / 10 ^ 6 ≤ Real.log (2 * π) := by
    simp only [log2PiLoN]; norm_num; linarith [log_two_pi_gt]
  have hlog2pi_hi : Real.log (2 * π) ≤ (log2PiHiN : ℝ) / 10 ^ 6 := by
    simp only [log2PiHiN]; norm_num; linarith [log_two_pi_lt]
  have h4pi : (fourPiLoN : ℝ) / 10 ^ 6 ≤ 4 * π := by
    simp only [fourPiLoN]; norm_num; linarith [Real.pi_gt_d20]
  have hlb_sub : Real.log ((b : ℝ) / (2 * π)) ≤ ((lbHi - log2PiLoN : ℕ) : ℝ) / 10 ^ 6 := by
    rw [Real.log_div hb_pos.ne' (by positivity)]
    have hle : log2PiLoN ≤ lbHi := by
      have h1' : (log2PiLoN : ℝ) ≤ (lbHi : ℝ) := by
        have hlog_mono : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos habR
        have : (log2PiLoN : ℝ) ≤ (log2PiHiN : ℝ) := by
          simp only [log2PiLoN, log2PiHiN]; norm_num
        linarith [show (log2PiHiN : ℝ) ≤ (laLo : ℝ) by exact_mod_cast hsub]
      exact_mod_cast h1'
    rw [Nat.cast_sub hle]
    linarith
  have hla_sub : ((laLo - log2PiHiN : ℕ) : ℝ) / 10 ^ 6 ≤ Real.log ((a : ℝ) / (2 * π)) := by
    rw [Real.log_div ha_pos.ne' (by positivity), Nat.cast_sub hsub]
    linarith
  have hlog_a_nn : 0 ≤ Real.log ((a : ℝ) / (2 * π)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_d2]))
  have hlog_b_nn : 0 ≤ Real.log ((b : ℝ) / (2 * π)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_d2]))
  have hdiff_sq :
      (Real.log ((b : ℝ) / (2 * π))) ^ 2 - (Real.log ((a : ℝ) / (2 * π))) ^ 2 ≤
        ((((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2 : ℕ) : ℝ)) / 10 ^ 12 := by
    rw [Nat.cast_sub hsub2]
    push_cast
    have hsq1 : (Real.log ((b : ℝ) / (2 * π))) ^ 2 ≤
        (((lbHi - log2PiLoN : ℕ) : ℝ) / 10 ^ 6) ^ 2 :=
      pow_le_pow_left₀ hlog_b_nn hlb_sub 2
    have hsq2 : (((laLo - log2PiHiN : ℕ) : ℝ) / 10 ^ 6) ^ 2 ≤
        (Real.log ((a : ℝ) / (2 * π))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hla_sub 2
    have hring : (((lbHi - log2PiLoN : ℕ) : ℝ) / 10 ^ 6) ^ 2 -
        (((laLo - log2PiHiN : ℕ) : ℝ) / 10 ^ 6) ^ 2 =
        ((((lbHi - log2PiLoN : ℕ) : ℝ) ^ 2 -
          ((laLo - log2PiHiN : ℕ) : ℝ) ^ 2)) / 10 ^ 12 := by ring
    linarith
  have ht1 :
      ((Real.log ((b : ℝ) / (2 * π))) ^ 2 - (Real.log ((a : ℝ) / (2 * π))) ^ 2) / (4 * π) ≤
        (divCeil (((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2) * 100) fourPiLoN : ℝ) /
          10 ^ 8 := by
    calc ((Real.log ((b : ℝ) / (2 * π))) ^ 2 - (Real.log ((a : ℝ) / (2 * π))) ^ 2) / (4 * π)
        ≤ ((((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2 : ℕ) : ℝ) / 10 ^ 12) /
            ((fourPiLoN : ℝ) / 10 ^ 6) :=
          div_le_div₀ (by positivity) hdiff_sq (by simp only [fourPiLoN]; norm_num) h4pi
      _ = (((((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2) * 100 : ℕ) : ℝ) /
            (fourPiLoN : ℝ)) / 10 ^ 8 := by push_cast; ring
      _ ≤ (divCeil (((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2) * 100) fourPiLoN : ℝ) /
            10 ^ 8 :=
          div_le_div_of_nonneg_right (divCeil_spec (by simp only [fourPiLoN]; norm_num))
            (by positivity)
  have ht2 : 2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) + 4 * (1 / (a : ℝ) - 1 / (b : ℝ)) ≤
      (divCeil ((8 * laHi + 46000000) * 100) a : ℝ) / 10 ^ 8 := by
    have hdrop : 4 * (1 / (a : ℝ) - 1 / (b : ℝ)) ≤ 4 / (a : ℝ) := by
      have : 0 ≤ 4 / (b : ℝ) := by positivity
      linarith [show 4 * (1 / (a : ℝ) - 1 / (b : ℝ)) = 4 / (a : ℝ) - 4 / (b : ℝ) by ring]
    have hcomb : 2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) + 4 / (a : ℝ) ≤
        ((((8 * laHi + 46000000) * 100 : ℕ) : ℝ) / (a : ℝ)) / 10 ^ 8 := by
      have hnum : 8 * Real.log (a : ℝ) + 46 ≤ (8 * (laHi : ℝ) + 46000000) / 10 ^ 6 := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum ha_pos.le
      calc 2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) + 4 / (a : ℝ)
          = (8 * Real.log (a : ℝ) + 46) / (a : ℝ) := by ring
        _ ≤ ((8 * (laHi : ℝ) + 46000000) / 10 ^ 6) / (a : ℝ) := hdiv
        _ = ((((8 * laHi + 46000000) * 100 : ℕ) : ℝ) / (a : ℝ)) / 10 ^ 8 := by push_cast; ring
    exact (by linarith : _ ≤ _).trans
      (div_le_div_of_nonneg_right (divCeil_spec (by omega)) (by positivity))
  have heq : (s1BandNat a laLo laHi lbHi : ℝ) / 10 ^ 8 =
      (divCeil (((lbHi - log2PiLoN) ^ 2 - (laLo - log2PiHiN) ^ 2) * 100) fourPiLoN : ℝ) / 10 ^ 8 +
        (divCeil ((8 * laHi + 46000000) * 100) a : ℝ) / 10 ^ 8 := by
    unfold s1BandNat; push_cast; ring
  linarith [h1, ht1, ht2, heq]

private theorem s4BandNat_sound {a b laHi lbLo : ℕ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hlaHi : Real.log (a : ℝ) ≤ (laHi : ℝ) / 10 ^ 6)
    (hlbLo : (lbLo : ℝ) / 10 ^ 6 ≤ Real.log (b : ℝ))
    (hsub1 : log2PiLoN ≤ laHi) (hsub2 : log2PiHiN ≤ lbLo)
    (hsub3 : (3 * (lbLo - log2PiHiN) + 10 ^ 6) * a ^ 3 ≤
      (3 * (laHi - log2PiLoN) + 10 ^ 6) * b ^ 3) :
    zetaZeroPowSum 4 (a : ℝ) (b : ℝ) ≤ (s4BandNat a b laHi lbLo : ℝ) / 10 ^ 24 := by
  have haR : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have h1 := zetaZeroPowSum_four_le haR habR
  have hlog2pi_lo : (log2PiLoN : ℝ) / 10 ^ 6 ≤ Real.log (2 * π) := by
    simp only [log2PiLoN]; norm_num; linarith [log_two_pi_gt]
  have hlog2pi_hi : Real.log (2 * π) ≤ (log2PiHiN : ℝ) / 10 ^ 6 := by
    simp only [log2PiHiN]; norm_num; linarith [log_two_pi_lt]
  have h18pi : (eighteenPiLoN : ℝ) / 10 ^ 6 ≤ 18 * π := by
    simp only [eighteenPiLoN]; norm_num; linarith [Real.pi_gt_d20]
  set aNum : ℕ := 3 * (laHi - log2PiLoN) + 10 ^ 6
  set bNum : ℕ := 3 * (lbLo - log2PiHiN) + 10 ^ 6
  have hA : 3 * Real.log ((a : ℝ) / (2 * π)) + 1 ≤ (aNum : ℝ) / 10 ^ 6 := by
    rw [Real.log_div ha_pos.ne' (by positivity)]
    have : (aNum : ℝ) = 3 * ((laHi : ℝ) - (log2PiLoN : ℝ)) + 10 ^ 6 := by
      simp only [aNum]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsub1]; norm_num
    linarith
  have hB : (bNum : ℝ) / 10 ^ 6 ≤ 3 * Real.log ((b : ℝ) / (2 * π)) + 1 := by
    rw [Real.log_div hb_pos.ne' (by positivity)]
    have : (bNum : ℝ) = 3 * ((lbLo : ℝ) - (log2PiHiN : ℝ)) + 10 ^ 6 := by
      simp only [bNum]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsub2]; norm_num
    linarith
  have hdiff : (3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (a : ℝ) ^ 3 -
      (3 * Real.log ((b : ℝ) / (2 * π)) + 1) / (b : ℝ) ^ 3 ≤
      (((aNum * b ^ 3 - bNum * a ^ 3 : ℕ) : ℝ)) / ((a : ℝ) ^ 3 * (b : ℝ) ^ 3 * 10 ^ 6) := by
    rw [Nat.cast_sub hsub3]
    have h1' : (3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (a : ℝ) ^ 3 ≤
        ((aNum : ℝ) / 10 ^ 6) / (a : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hA (by positivity)
    have h2' : ((bNum : ℝ) / 10 ^ 6) / (b : ℝ) ^ 3 ≤
        (3 * Real.log ((b : ℝ) / (2 * π)) + 1) / (b : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hB (by positivity)
    have heq : ((aNum : ℝ) / 10 ^ 6) / (a : ℝ) ^ 3 - ((bNum : ℝ) / 10 ^ 6) / (b : ℝ) ^ 3 =
        (((aNum : ℝ) * (b : ℝ) ^ 3 - (bNum : ℝ) * (a : ℝ) ^ 3)) /
          ((a : ℝ) ^ 3 * (b : ℝ) ^ 3 * 10 ^ 6) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    push_cast
    linarith
  have ht1 :
      ((3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (a : ℝ) ^ 3 -
        (3 * Real.log ((b : ℝ) / (2 * π)) + 1) / (b : ℝ) ^ 3) / (18 * π) ≤
      (divCeil ((aNum * b ^ 3 - bNum * a ^ 3) * 10 ^ 24)
        (a ^ 3 * b ^ 3 * eighteenPiLoN) : ℝ) / 10 ^ 24 := by
    calc ((3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (a : ℝ) ^ 3 -
            (3 * Real.log ((b : ℝ) / (2 * π)) + 1) / (b : ℝ) ^ 3) / (18 * π)
        ≤ ((((aNum * b ^ 3 - bNum * a ^ 3 : ℕ) : ℝ)) /
            ((a : ℝ) ^ 3 * (b : ℝ) ^ 3 * 10 ^ 6)) / ((eighteenPiLoN : ℝ) / 10 ^ 6) :=
          div_le_div₀ (by positivity) hdiff (by simp only [eighteenPiLoN]; norm_num) h18pi
      _ = ((((aNum * b ^ 3 - bNum * a ^ 3) * 10 ^ 24 : ℕ) : ℝ) /
            ((a ^ 3 * b ^ 3 * eighteenPiLoN : ℕ) : ℝ)) / 10 ^ 24 := by
          push_cast; field_simp [ha_pos.ne', hb_pos.ne']; ring
      _ ≤ (divCeil ((aNum * b ^ 3 - bNum * a ^ 3) * 10 ^ 24)
            (a ^ 3 * b ^ 3 * eighteenPiLoN) : ℝ) / 10 ^ 24 := by
          refine div_le_div_of_nonneg_right (divCeil_spec ?_) (by positivity)
          have h18pos : 0 < eighteenPiLoN := by simp only [eighteenPiLoN]; norm_num
          exact mul_pos (mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 3)) h18pos
  have ht2 :
      2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) ^ 4 +
        (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤
      (divCeil ((8 * laHi + 43000000) * 10 ^ 18) (a ^ 4) : ℝ) / 10 ^ 24 := by
    have hdrop : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 4 := by positivity
    have hnum : 8 * Real.log (a : ℝ) + 43 ≤ (8 * (laHi : ℝ) + 43000000) / 10 ^ 6 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg ha_pos.le 4)
    have hstep :
        2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) ^ 4 +
          (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤
        ((((8 * laHi + 43000000) * 10 ^ 18 : ℕ) : ℝ) / ((a ^ 4 : ℕ) : ℝ)) / 10 ^ 24 := by
      have heq1 : 2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) ^ 4 + 1 / (a : ℝ) ^ 4 =
          (8 * Real.log (a : ℝ) + 43) / (a : ℝ) ^ 4 := by ring
      have heq2 : ((8 * (laHi : ℝ) + 43000000) / 10 ^ 6) / (a : ℝ) ^ 4 =
          ((((8 * laHi + 43000000) * 10 ^ 18 : ℕ) : ℝ) / ((a ^ 4 : ℕ) : ℝ)) / 10 ^ 24 := by
        push_cast; ring
      linarith
    exact hstep.trans (div_le_div_of_nonneg_right (divCeil_spec (pow_pos (by omega) 4))
      (by positivity))
  have heq : (s4BandNat a b laHi lbLo : ℝ) / 10 ^ 24 =
      (divCeil ((aNum * b ^ 3 - bNum * a ^ 3) * 10 ^ 24)
        (a ^ 3 * b ^ 3 * eighteenPiLoN) : ℝ) / 10 ^ 24 +
        (divCeil ((8 * laHi + 43000000) * 10 ^ 18) (a ^ 4) : ℝ) / 10 ^ 24 := by
    simp only [s4BandNat, aNum, bNum]; push_cast; ring
  linarith [h1, ht1, ht2, heq]

private theorem s4TailNat_sound {a laHi : ℕ} {T : ℝ} (ha : 10 ≤ a) (haT : (a : ℝ) ≤ T)
    (hlaHi : Real.log (a : ℝ) ≤ (laHi : ℝ) / 10 ^ 6) (hsub1 : log2PiLoN ≤ laHi) :
    zetaZeroPowSum 4 (a : ℝ) T ≤ (s4TailNat a laHi : ℝ) / 10 ^ 24 := by
  have haR : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have h1 := zetaZeroPowSum_four_tail_le haR haT
  have hlog2pi_lo : (log2PiLoN : ℝ) / 10 ^ 6 ≤ Real.log (2 * π) := by
    simp only [log2PiLoN]; norm_num; linarith [log_two_pi_gt]
  have h18pi : (eighteenPiLoN : ℝ) / 10 ^ 6 ≤ 18 * π := by
    simp only [eighteenPiLoN]; norm_num; linarith [Real.pi_gt_d20]
  set aNum : ℕ := 3 * (laHi - log2PiLoN) + 10 ^ 6
  have hA : 3 * Real.log ((a : ℝ) / (2 * π)) + 1 ≤ (aNum : ℝ) / 10 ^ 6 := by
    rw [Real.log_div ha_pos.ne' (by positivity)]
    have : (aNum : ℝ) = 3 * ((laHi : ℝ) - (log2PiLoN : ℝ)) + 10 ^ 6 := by
      simp only [aNum]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsub1]; norm_num
    linarith
  have ht1 : (3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (18 * π * (a : ℝ) ^ 3) ≤
      (divCeil (aNum * 10 ^ 24) (a ^ 3 * eighteenPiLoN) : ℝ) / 10 ^ 24 := by
    have hden : ((a : ℝ) ^ 3 * ((eighteenPiLoN : ℝ) / 10 ^ 6)) ≤ 18 * π * (a : ℝ) ^ 3 := by
      nlinarith [pow_pos ha_pos 3]
    calc (3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (18 * π * (a : ℝ) ^ 3)
        ≤ ((aNum : ℝ) / 10 ^ 6) / ((a : ℝ) ^ 3 * ((eighteenPiLoN : ℝ) / 10 ^ 6)) :=
          div_le_div₀ (by positivity) hA (by simp only [eighteenPiLoN]; positivity) hden
      _ = (((aNum * 10 ^ 24 : ℕ) : ℝ) / ((a ^ 3 * eighteenPiLoN : ℕ) : ℝ)) / 10 ^ 24 := by
          push_cast; field_simp [ha_pos.ne']; ring
      _ ≤ (divCeil (aNum * 10 ^ 24) (a ^ 3 * eighteenPiLoN) : ℝ) / 10 ^ 24 := by
          refine div_le_div_of_nonneg_right (divCeil_spec ?_) (by positivity)
          have h18pos : 0 < eighteenPiLoN := by simp only [eighteenPiLoN]; norm_num
          exact mul_pos (pow_pos (by omega) 3) h18pos
  have ht2 : (8 * Real.log (a : ℝ) + 43) / (a : ℝ) ^ 4 ≤
      (divCeil ((8 * laHi + 43000000) * 10 ^ 18) (a ^ 4) : ℝ) / 10 ^ 24 := by
    have hnum : 8 * Real.log (a : ℝ) + 43 ≤ (8 * (laHi : ℝ) + 43000000) / 10 ^ 6 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg ha_pos.le 4)
    have heq2 : ((8 * (laHi : ℝ) + 43000000) / 10 ^ 6) / (a : ℝ) ^ 4 =
        ((((8 * laHi + 43000000) * 10 ^ 18 : ℕ) : ℝ) / ((a ^ 4 : ℕ) : ℝ)) / 10 ^ 24 := by
      push_cast; ring
    rw [heq2] at hdiv
    exact hdiv.trans (div_le_div_of_nonneg_right (divCeil_spec (pow_pos (by omega) 4))
      (by positivity))
  have heq : (s4TailNat a laHi : ℝ) / 10 ^ 24 =
      (divCeil (aNum * 10 ^ 24) (a ^ 3 * eighteenPiLoN) : ℝ) / 10 ^ 24 +
        (divCeil ((8 * laHi + 43000000) * 10 ^ 18) (a ^ 4) : ℝ) / 10 ^ 24 := by
    simp only [s4TailNat, aNum]; push_cast; ring
  linarith [h1, ht1, ht2, heq]

private theorem hann_four_factor_sound {lN a s4 : ℕ} (hl : 0 < lN) (ha : 0 < a)
    (hω : 628320 < a * lN) :
    ((8 * π ^ 2 / ((lN : ℝ) / 10 ^ 5) ^ 3) /
        (1 - (2 * π / (((lN : ℝ) / 10 ^ 5) * (a : ℝ))) ^ 2)) *
        ((s4 : ℝ) / 10 ^ 24) ≤
      (divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)) : ℝ) / 10 ^ 8 := by
  have hl_pos : (0 : ℝ) < lN := by exact_mod_cast hl
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hpi2 : 8 * π ^ 2 ≤ 79 := by
    have hpi : π < 31416 / 10000 := by linarith [Real.pi_lt_d6]
    nlinarith [Real.pi_pos]
  have h2pi : 2 * π ≤ 62832 / 10000 := by linarith [Real.pi_lt_d6]
  have hω_sq : 628320 ^ 2 < (a * lN) ^ 2 := by nlinarith
  have hden_pos : 0 < 10 * lN * ((a * lN) ^ 2 - 628320 ^ 2) :=
    mul_pos (mul_pos (by norm_num) hl) (Nat.sub_pos_of_lt hω_sq)
  have hrat :
      2 * π / (((lN : ℝ) / 10 ^ 5) * (a : ℝ)) ≤ 628320 / ((a : ℝ) * (lN : ℝ)) := by
    have heq : 628320 / ((a : ℝ) * (lN : ℝ)) =
        (62832 / 10000 : ℝ) / (((lN : ℝ) / 10 ^ 5) * (a : ℝ)) := by
      field_simp [hl_pos.ne', ha_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right h2pi (by positivity)
  have hden_ge :
      ((((a * lN) ^ 2 - 628320 ^ 2 : ℕ) : ℝ) / ((a : ℝ) * (lN : ℝ)) ^ 2) ≤
        1 - (2 * π / (((lN : ℝ) / 10 ^ 5) * (a : ℝ))) ^ 2 := by
    rw [Nat.cast_sub hω_sq.le]
    push_cast
    have hsq : (2 * π / (((lN : ℝ) / 10 ^ 5) * (a : ℝ))) ^ 2 ≤
        (628320 / ((a : ℝ) * (lN : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrat 2
    have heq : 1 - (628320 / ((a : ℝ) * (lN : ℝ))) ^ 2 =
        (((a : ℝ) * (lN : ℝ)) ^ 2 - 628320 ^ 2) / ((a : ℝ) * (lN : ℝ)) ^ 2 := by
      field_simp [hl_pos.ne', ha_pos.ne']
    linarith
  have hden_ge_pos :
      0 < ((((a * lN) ^ 2 - 628320 ^ 2 : ℕ) : ℝ) / ((a : ℝ) * (lN : ℝ)) ^ 2) := by
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hω_sq) (by positivity)
  have hnum_le : 8 * π ^ 2 / ((lN : ℝ) / 10 ^ 5) ^ 3 ≤ 79 / ((lN : ℝ) / 10 ^ 5) ^ 3 :=
    div_le_div_of_nonneg_right hpi2 (by positivity)
  have hfrac :
      (8 * π ^ 2 / ((lN : ℝ) / 10 ^ 5) ^ 3) /
          (1 - (2 * π / (((lN : ℝ) / 10 ^ 5) * (a : ℝ))) ^ 2) ≤
        (79 / ((lN : ℝ) / 10 ^ 5) ^ 3) /
          ((((a * lN) ^ 2 - 628320 ^ 2 : ℕ) : ℝ) / ((a : ℝ) * (lN : ℝ)) ^ 2) :=
    div_le_div₀ (by positivity) hnum_le hden_ge_pos hden_ge
  have hstep :
      ((79 / ((lN : ℝ) / 10 ^ 5) ^ 3) /
          ((((a * lN) ^ 2 - 628320 ^ 2 : ℕ) : ℝ) / ((a : ℝ) * (lN : ℝ)) ^ 2)) *
          ((s4 : ℝ) / 10 ^ 24) =
        ((((79 * a ^ 2 * s4 : ℕ) : ℝ) /
          ((10 * lN * ((a * lN) ^ 2 - 628320 ^ 2) : ℕ) : ℝ))) / 10 ^ 8 := by
    set dN : ℕ := (a * lN) ^ 2 - 628320 ^ 2
    have hd_ne : (dN : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hω_sq).ne'
    have hcast1 : ((79 * a ^ 2 * s4 : ℕ) : ℝ) = 79 * (a : ℝ) ^ 2 * (s4 : ℝ) := by
      push_cast; ring
    have hcast2 : ((10 * lN * dN : ℕ) : ℝ) = 10 * (lN : ℝ) * (dN : ℝ) := by push_cast; ring
    rw [hcast1, hcast2]
    field_simp [hl_pos.ne', ha_pos.ne', hd_ne]
  calc ((8 * π ^ 2 / ((lN : ℝ) / 10 ^ 5) ^ 3) /
          (1 - (2 * π / (((lN : ℝ) / 10 ^ 5) * (a : ℝ))) ^ 2)) * ((s4 : ℝ) / 10 ^ 24)
      ≤ ((79 / ((lN : ℝ) / 10 ^ 5) ^ 3) /
          ((((a * lN) ^ 2 - 628320 ^ 2 : ℕ) : ℝ) / ((a : ℝ) * (lN : ℝ)) ^ 2)) *
          ((s4 : ℝ) / 10 ^ 24) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = ((((79 * a ^ 2 * s4 : ℕ) : ℝ) /
          ((10 * lN * ((a * lN) ^ 2 - 628320 ^ 2) : ℕ) : ℝ))) / 10 ^ 8 := hstep
    _ ≤ (divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)) : ℝ) / 10 ^ 8 :=
        div_le_div_of_nonneg_right (divCeil_spec hden_pos) (by positivity)

private theorem bandContribNat_sound {uLoN lN a b laLo laHi lbLo lbHi : ℕ} {x : ℝ}
    (hl : 0 < lN) (hx : 1 < x) (huLo : (uLoN : ℝ) / 100 ≤ Real.log x)
    (ha : 20 ≤ a) (hab : a ≤ b)
    (hlaLo : (laLo : ℝ) / 10 ^ 6 ≤ Real.log (a : ℝ))
    (hlaHi : Real.log (a : ℝ) ≤ (laHi : ℝ) / 10 ^ 6)
    (hlbLo : (lbLo : ℝ) / 10 ^ 6 ≤ Real.log (b : ℝ))
    (hlbHi : Real.log (b : ℝ) ≤ (lbHi : ℝ) / 10 ^ 6)
    (hsub0 : log2PiLoN ≤ laHi) (hsub1 : log2PiHiN ≤ laLo) (hsub2 : log2PiHiN ≤ lbLo)
    (hsub3 : (laLo - log2PiHiN) ^ 2 ≤ (lbHi - log2PiLoN) ^ 2)
    (hsub4 : (3 * (lbLo - log2PiHiN) + 10 ^ 6) * a ^ 3 ≤
      (3 * (laHi - log2PiLoN) + 10 ^ 6) * b ^ 3) :
    zetaZeroBandSum ((lN : ℝ) / 10 ^ 5) x (a : ℝ) (b : ℝ) / x ≤
      (bandContribNat uLoN lN a b laLo laHi lbLo lbHi : ℝ) / 10 ^ 8 := by
  set L : ℝ := (lN : ℝ) / 10 ^ 5
  have hL : 0 < L := by positivity
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  set c : ℕ := cBandNat lbHi
  have hc_le : (c : ℝ) / 10 ^ 5 ≤ 1 / ((966 / 100 : ℝ) * Real.log (b : ℝ)) := by
    have hnat : c * (966 * lbHi) ≤ 10 ^ 13 := Nat.div_mul_le_self (10 ^ 13) (966 * lbHi)
    have hreal : (c : ℝ) * (966 * (lbHi : ℝ)) ≤ 10 ^ 13 := by exact_mod_cast hnat
    have hden_pos : 0 < (966 / 100 : ℝ) * Real.log (b : ℝ) := by
      have : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
      positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hmul : (c : ℝ) * ((966 / 100 : ℝ) * Real.log (b : ℝ)) ≤
        (c : ℝ) * ((966 / 100 : ℝ) * ((lbHi : ℝ) / 10 ^ 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlbHi (by norm_num)) (Nat.cast_nonneg c)
    have hstep : (c : ℝ) * ((966 / 100 : ℝ) * ((lbHi : ℝ) / 10 ^ 6)) =
        ((c : ℝ) * (966 * (lbHi : ℝ))) / 10 ^ 8 := by ring
    linarith [hmul, hstep, hreal]
  have hx_exp : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
      (a : ℝ) < ρ.im → ρ.im ≤ (b : ℝ) →
      x ^ ρ.re / x ≤ Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) := by
    intro ρ hρ ha_im hb_im
    obtain ⟨hre0, _, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have him_pos : 0 < ρ.im := lt_of_le_of_lt (by positivity) ha_im
    have him20 : 20 ≤ |ρ.im| := by
      rw [abs_of_pos him_pos]
      have : (20 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hst := riemannZeta_zero_free_stechkin hζ0 hre0 him20
    rw [abs_of_pos him_pos] at hst
    have hlog_le : Real.log ρ.im ≤ Real.log (b : ℝ) := Real.log_le_log him_pos hb_im
    have hre_le : ρ.re - 1 ≤ -((c : ℝ) / 10 ^ 5) := by
      have h1 : 1 / ((966 / 100 : ℝ) * Real.log (b : ℝ)) ≤
          1 / ((966 / 100 : ℝ) * Real.log ρ.im) := by
        refine one_div_le_one_div_of_le ?_ (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
        have : 0 < Real.log ρ.im :=
          Real.log_pos (by linarith [show (20 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha])
        positivity
      linarith [hst, h1, hc_le]
    have hx_eq : x ^ ρ.re / x = Real.exp ((ρ.re - 1) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx_pos]
      conv_lhs => rhs; rw [← Real.exp_log hx_pos]
      rw [← Real.exp_sub]
      congr 1; ring
    rw [hx_eq]
    have hmul_le := mul_le_mul_of_nonneg_right hre_le hlogx_pos.le
    exact Real.exp_le_exp.mpr (by linarith)
  have heB_le : Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) ≤
      (expNegUbNat (c * uLoN / 10000) : ℝ) / 10 ^ 12 := by
    refine expNegUbNat_sound ?_
    have hdiv : ((c * uLoN / 10000 : ℕ) : ℝ) * 10000 ≤ (c : ℝ) * (uLoN : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (c * uLoN) 10000
    have hmul : (c : ℝ) / 10 ^ 5 * ((uLoN : ℝ) / 100) ≤ (c : ℝ) / 10 ^ 5 * Real.log x :=
      mul_le_mul_of_nonneg_left huLo (by positivity)
    linarith
  have hbd1 : zetaZeroBandSum L x (a : ℝ) (b : ℝ) / x ≤
      ((s1BandNat a laLo laHi lbHi : ℝ) / 10 ^ 8) *
        Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) := by
    rw [div_le_iff₀ hx_pos]
    have hstep : zetaZeroBandSum L x (a : ℝ) (b : ℝ) ≤
        (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x))) *
          zetaZeroPowSum 1 (a : ℝ) (b : ℝ) := by
      refine zetaZeroBandSum_le_powSum (by positivity) fun ρ hρ ha_im hb_im ↦ ?_
      obtain ⟨hre0, _, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
      have him_pos : 0 < ρ.im := lt_of_le_of_lt (by positivity) ha_im
      have hx_bd : x ^ ρ.re ≤ x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) :=
        ((div_le_iff₀ hx_pos).mp (hx_exp ρ hρ ha_im hb_im)).trans_eq (mul_comm _ _)
      have hΦ := norm_hannLaplace_div_le_one_div_im hL hre0.le him_pos
      calc x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
          ≤ (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x))) * (1 / ρ.im) :=
            mul_le_mul hx_bd hΦ (norm_nonneg _) (by positivity)
        _ = (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x))) / ρ.im ^ 1 := by ring
    have hs1 := s1BandNat_sound (by omega) hab hlaLo hlaHi hlbHi hsub1 hsub3
    calc zetaZeroBandSum L x (a : ℝ) (b : ℝ)
        ≤ (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x))) *
            zetaZeroPowSum 1 (a : ℝ) (b : ℝ) := hstep
      _ ≤ (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x))) *
            ((s1BandNat a laLo laHi lbHi : ℝ) / 10 ^ 8) :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = ((s1BandNat a laLo laHi lbHi : ℝ) / 10 ^ 8) *
            Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * x := by ring
  set s1 : ℕ := s1BandNat a laLo laHi lbHi
  set s4 : ℕ := s4BandNat a b laHi lbLo
  set bT : ℕ :=
    if 628320 < a * lN then
      min s1 (divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)))
    else s1
  have hbT_bd : zetaZeroBandSum L x (a : ℝ) (b : ℝ) / x ≤
      ((bT : ℝ) / 10 ^ 8) * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) := by
    by_cases hω : 628320 < a * lN
    · simp only [bT, hω, ↓reduceIte]
      have hωR : 2 * π / L < (a : ℝ) := by
        rw [div_lt_iff₀ hL]
        have h2pi : 2 * π < 62832 / 10000 := by linarith [Real.pi_lt_d6]
        have hlt : (628320 : ℝ) < (a : ℝ) * (lN : ℝ) := by exact_mod_cast hω
        have heq : (a : ℝ) * L = ((a : ℝ) * (lN : ℝ)) / 10 ^ 5 := by simp only [L]; ring
        linarith
      have hbd4 : zetaZeroBandSum L x (a : ℝ) (b : ℝ) / x ≤
          ((divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)) : ℝ) / 10 ^ 8) *
            Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) := by
        rw [div_le_iff₀ hx_pos]
        set F : ℝ := (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * (a : ℝ))) ^ 2)
        have hF_nn : 0 ≤ F := by
          have h1 : 2 * π / (L * (a : ℝ)) < 1 := by
            rw [div_lt_one (by positivity)]; rw [div_lt_iff₀ hL] at hωR; linarith
          have h2 : 0 < 1 - (2 * π / (L * (a : ℝ))) ^ 2 := by
            have h0 : 0 < 2 * π / (L * (a : ℝ)) := by positivity
            nlinarith only [h0, h1]
          positivity
        have hstep4 : zetaZeroBandSum L x (a : ℝ) (b : ℝ) ≤
            (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * F) *
              zetaZeroPowSum 4 (a : ℝ) (b : ℝ) := by
          refine zetaZeroBandSum_le_powSum (by positivity) fun ρ hρ ha_im hb_im ↦ ?_
          obtain ⟨hre0, _, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
          have hx_bd : x ^ ρ.re ≤ x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) :=
            ((div_le_iff₀ hx_pos).mp (hx_exp ρ hρ ha_im hb_im)).trans_eq (mul_comm _ _)
          have hΦ := norm_hannLaplace_div_le_four_pow hL hωR hre0.le ha_im
          calc x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
              ≤ (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x))) * (F / ρ.im ^ 4) :=
                mul_le_mul hx_bd hΦ (norm_nonneg _) (by positivity)
            _ = (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * F) / ρ.im ^ 4 := by ring
        have hs4 := s4BandNat_sound (by omega) hab hlaHi hlbLo hsub0 hsub2 hsub4
        have hfac := hann_four_factor_sound hl (by omega) hω (s4 := s4)
        calc zetaZeroBandSum L x (a : ℝ) (b : ℝ)
            ≤ (x * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * F) *
                ((s4 : ℝ) / 10 ^ 24) :=
              hstep4.trans (mul_le_mul_of_nonneg_left hs4 (by positivity))
          _ = (F * ((s4 : ℝ) / 10 ^ 24)) *
                (Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * x) := by ring
          _ ≤ ((divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)) : ℝ) /
                10 ^ 8) * (Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * x) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = ((divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)) : ℝ) /
                10 ^ 8) * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) * x := by ring
      rcases le_total s1 (divCeil (79 * a ^ 2 * s4) (10 * lN * ((a * lN) ^ 2 - 628320 ^ 2)))
        with hle | hle
      · rw [min_eq_left hle]; exact hbd1
      · rw [min_eq_right hle]; exact hbd4
    · simp only [bT, hω, ↓reduceIte]; exact hbd1
  calc zetaZeroBandSum L x (a : ℝ) (b : ℝ) / x
      ≤ ((bT : ℝ) / 10 ^ 8) * Real.exp (-((c : ℝ) / 10 ^ 5 * Real.log x)) := hbT_bd
    _ ≤ ((bT : ℝ) / 10 ^ 8) * ((expNegUbNat (c * uLoN / 10000) : ℝ) / 10 ^ 12) :=
        mul_le_mul_of_nonneg_left heB_le (by positivity)
    _ = (((bT * expNegUbNat (c * uLoN / 10000) : ℕ) : ℝ) /
          ((10 ^ 12 : ℕ) : ℝ)) / 10 ^ 8 := by
        push_cast; ring
    _ ≤ (divCeil (bT * expNegUbNat (c * uLoN / 10000)) (10 ^ 12) : ℝ) / 10 ^ 8 :=
        div_le_div_of_nonneg_right (divCeil_spec (b := 10 ^ 12) (by norm_num)) (by positivity)

private theorem log_pow_two_bounds (k : ℕ) :
    ((k * 693147 : ℕ) : ℝ) / 10 ^ 6 ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
      Real.log ((2 ^ k : ℕ) : ℝ) ≤ ((k * 693148 : ℕ) : ℝ) / 10 ^ 6 := by
  have heq : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [heq]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · have h1 : (693147 / 10 ^ 6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast
    nlinarith
  · have h2 : Real.log 2 ≤ (693148 / 10 ^ 6 : ℝ) := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith

private theorem sumBandsNat_sound {uLoN lN : ℕ} {x : ℝ} (hl : 0 < lN) (hx : 1 < x)
    (huLo : (uLoN : ℝ) / 100 ≤ Real.log x) :
    zetaZeroBandSum ((lN : ℝ) / 10 ^ 5) x 9019 16777216 / x ≤
      (sumBandsNat uLoN lN bandTableFull : ℝ) / 10 ^ 8 := by
  set L : ℝ := (lN : ℝ) / 10 ^ 5
  have hlog9019_lo : ((9107000 : ℕ) : ℝ) / 10 ^ 6 ≤ Real.log ((9019 : ℕ) : ℝ) := by
    norm_num; linarith [log_9019_gt]
  have hlog9019_hi : Real.log ((9019 : ℕ) : ℝ) ≤ ((9107200 : ℕ) : ℝ) / 10 ^ 6 := by
    norm_num; linarith [log_9019_lt]
  have hlog2 : ∀ k : ℕ,
      ((k * 693147 : ℕ) : ℝ) / 10 ^ 6 ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
        Real.log ((2 ^ k : ℕ) : ℝ) ≤ ((k * 693148 : ℕ) : ℝ) / 10 ^ 6 :=
    log_pow_two_bounds
  have hsplit : zetaZeroBandSum L x 9019 16777216 =
      zetaZeroBandSum L x 9019 16384 + zetaZeroBandSum L x 16384 32768 +
      zetaZeroBandSum L x 32768 65536 + zetaZeroBandSum L x 65536 131072 +
      zetaZeroBandSum L x 131072 262144 + zetaZeroBandSum L x 262144 524288 +
      zetaZeroBandSum L x 524288 1048576 + zetaZeroBandSum L x 1048576 2097152 +
      zetaZeroBandSum L x 2097152 4194304 + zetaZeroBandSum L x 4194304 8388608 +
      zetaZeroBandSum L x 8388608 16777216 := by
    rw [zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 8388608) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 4194304) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 2097152) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 1048576) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 524288) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 262144) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 131072) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 65536) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 32768) (by norm_num),
      zetaZeroBandSum_add (by norm_num) (by norm_num : (9019 : ℝ) ≤ 16384) (by norm_num)]
  have hdyadic : ∀ (k a b : ℕ), 14 ≤ k → a = 2 ^ k → b = 2 ^ (k + 1) →
      log2PiLoN ≤ k * 693148 → log2PiHiN ≤ k * 693147 → log2PiHiN ≤ (k + 1) * 693147 →
      (k * 693147 - log2PiHiN) ^ 2 ≤ ((k + 1) * 693148 - log2PiLoN) ^ 2 →
      (3 * ((k + 1) * 693147 - log2PiHiN) + 10 ^ 6) * a ^ 3 ≤
        (3 * (k * 693148 - log2PiLoN) + 10 ^ 6) * b ^ 3 →
      zetaZeroBandSum L x (a : ℝ) (b : ℝ) / x ≤
        (bandContribNat uLoN lN a b (k * 693147) (k * 693148)
          ((k + 1) * 693147) ((k + 1) * 693148) : ℝ) / 10 ^ 8 := by
    intro k a b hk ha hb h0 h1 h2 h3 h4
    have ha20 : 20 ≤ a := by
      have : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have hab : a ≤ b := by
      rw [ha, hb]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact bandContribNat_sound hl hx huLo ha20 hab
      (ha ▸ (hlog2 k).1) (ha ▸ (hlog2 k).2)
      (hb ▸ (hlog2 (k + 1)).1) (hb ▸ (hlog2 (k + 1)).2) h0 h1 h2 h3 h4
  have hb0 : zetaZeroBandSum L x 9019 16384 / x ≤
      (bandContribNat uLoN lN 9019 16384 9107000 9107200 (14 * 693147) (14 * 693148) : ℝ) /
        10 ^ 8 :=
    bandContribNat_sound (a := 9019) (b := 16384) (laLo := 9107000) (laHi := 9107200)
      (lbLo := 14 * 693147) (lbHi := 14 * 693148) hl hx huLo (by omega) (by omega)
      hlog9019_lo hlog9019_hi (by simpa using (hlog2 14).1) (by simpa using (hlog2 14).2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb1 := hdyadic 14 16384 32768 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb2 := hdyadic 15 32768 65536 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb3 := hdyadic 16 65536 131072 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb4 := hdyadic 17 131072 262144 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb5 := hdyadic 18 262144 524288 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb6 := hdyadic 19 524288 1048576 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb7 := hdyadic 20 1048576 2097152 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb8 := hdyadic 21 2097152 4194304 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb9 := hdyadic 22 4194304 8388608 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb10 := hdyadic 23 8388608 16777216 (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [sumBandsNat, bandTableFull, add_zero, Nat.cast_add]
  rw [hsplit]
  have hdiv : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ : ℝ,
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) / x =
        a₁ / x + a₂ / x + a₃ / x + a₄ / x + a₅ / x + a₆ / x + a₇ / x + a₈ / x +
          a₉ / x + a₁₀ / x + a₁₁ / x := by intros; ring
  rw [hdiv]
  norm_num only at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 ⊢
  linarith only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10]

private theorem checkIntervalNat_sound {uLoN uHiN lN : ℕ} {x : ℝ}
    (hchk : checkIntervalNat uLoN uHiN lN = true) (hx : 750000 ≤ x)
    (huLo : (uLoN : ℝ) / 100 ≤ Real.log x) (huHi : Real.log x ≤ (uHiN : ℝ) / 100) :
    x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x := by
  unfold checkIntervalNat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hl4, hl100k⟩, hRle⟩ := hchk
  set u : ℝ := Real.log x
  set L : ℝ := (lN : ℝ) / 10 ^ 5
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hu_pos : 0 < u := Real.log_pos hx1
  have hL : 0 < L := by positivity
  have hL1 : L ≤ 1 := by
    simp only [L]; rw [div_le_one (by norm_num)]; exact_mod_cast hl100k
  have hL_ge : (4 / 10 ^ 5 : ℝ) ≤ L := by
    simp only [L]; exact div_le_div_of_nonneg_right (by exact_mod_cast hl4) (by norm_num)
  set eHalf : ℕ := expNegUbNat (5 * uLoN)
  set eOne : ℕ := expNegUbNat (10 * uLoN)
  set eThreeHalf : ℕ := expNegUbNat (15 * uLoN)
  set zRH : ℕ := divCeil (930 * eHalf) (10 ^ 6)
  set zBands : ℕ := sumBandsNat uLoN lN bandTableFull
  set s4Tail : ℕ := s4TailNat 16777216 (24 * 693148)
  set zTail : ℕ := divCeil (79 * 16777216 ^ 2 * s4Tail)
    (10 * lN * ((16777216 * lN) ^ 2 - 628320 ^ 2))
  set B : ℝ := x * (((zRH + zBands + zTail : ℕ) : ℝ) / 10 ^ 8)
  have hB : ∀ T : ℝ, 1 ≤ T → zetaZeroSum L x T ≤ B := by
    intro T _
    set T' : ℝ := max 16777216 T
    have hT'_ge : (16777216 : ℝ) ≤ T' := le_max_left _ _
    have hsplit : zetaZeroSum L x T ≤
        zetaZeroBandSum L x 13 9019 + zetaZeroBandSum L x 9019 16777216 +
          zetaZeroBandSum L x 16777216 T' := by
      have h1 := zetaZeroSum_le_bandSum (L := L) hx_pos (le_max_right 16777216 T) (by linarith)
      rw [zetaZeroBandSum_add (by norm_num) (by norm_num : (13 : ℝ) ≤ 16777216) hT'_ge,
        zetaZeroBandSum_add (by norm_num) (by norm_num : (13 : ℝ) ≤ 9019) (by norm_num)] at h1
      exact h1
    have hRH : zetaZeroBandSum L x 13 9019 / x ≤ (zRH : ℝ) / 10 ^ 8 := by
      rw [div_le_iff₀ hx_pos]
      have hstep : zetaZeroBandSum L x 13 9019 ≤
          (x * Real.exp (-u / 2)) * zetaZeroPowSum 1 13 9019 := by
        refine zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ h13 h9019 ↦ ?_
        obtain ⟨hre0, _, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
        have him_pos : 0 < ρ.im := by linarith
        have hre_half : ρ.re = 1 / 2 :=
          (riemannHypothesis_9019 hζ0 hre0 (by rw [abs_of_pos him_pos]; exact h9019)).1
        have hx_half : x ^ ρ.re = x * Real.exp (-u / 2) := by
          rw [hre_half, Real.rpow_def_of_pos hx_pos]
          conv_rhs => lhs; rw [← Real.exp_log hx_pos]
          rw [← Real.exp_add]
          congr 1; simp only [u]; ring
        have hΦ := norm_hannLaplace_div_le_one_div_im hL hre0.le him_pos
        rw [hx_half]
        calc x * Real.exp (-u / 2) * ‖hannLaplace L ρ / ρ‖
            ≤ x * Real.exp (-u / 2) * (1 / ρ.im) :=
              mul_le_mul_of_nonneg_left hΦ (by positivity)
          _ = x * Real.exp (-u / 2) / ρ.im ^ 1 := by ring
      have he_bd : Real.exp (-u / 2) ≤ (eHalf : ℝ) / 10 ^ 12 := by
        rw [show -u / 2 = -(u / 2) by ring]
        refine expNegUbNat_sound ?_
        push_cast; linarith
      calc zetaZeroBandSum L x 13 9019
          ≤ (x * Real.exp (-u / 2)) * (93 / 10) :=
            hstep.trans (mul_le_mul_of_nonneg_left zetaZeroPowSum_13_9019_le (by positivity))
        _ ≤ (x * ((eHalf : ℝ) / 10 ^ 12)) * (93 / 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_bd hx_pos.le) (by norm_num)
        _ = ((((930 * eHalf : ℕ) : ℝ) / ((10 ^ 6 : ℕ) : ℝ)) / 10 ^ 8) * x := by
            push_cast; ring
        _ ≤ ((zRH : ℝ) / 10 ^ 8) * x :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (divCeil_spec (b := 10 ^ 6) (by norm_num))
                (by positivity)) hx_pos.le
    have hBands : zetaZeroBandSum L x 9019 16777216 / x ≤ (zBands : ℝ) / 10 ^ 8 :=
      sumBandsNat_sound (by omega) hx1 huLo
    have hTail : zetaZeroBandSum L x 16777216 T' / x ≤ (zTail : ℝ) / 10 ^ 8 := by
      rw [div_le_iff₀ hx_pos]
      have hωN : 628320 < 16777216 * lN := by nlinarith
      have hωR : 2 * π / L < (16777216 : ℝ) := by
        rw [div_lt_iff₀ hL]
        have h2pi : 2 * π < 62832 / 10000 := by linarith [Real.pi_lt_d6]
        have hlt : (628320 : ℝ) < (16777216 : ℝ) * (lN : ℝ) := by exact_mod_cast hωN
        have heq : (16777216 : ℝ) * L = ((16777216 : ℝ) * (lN : ℝ)) / 10 ^ 5 := by
          simp only [L]; ring
        linarith
      set F : ℝ := (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * 16777216)) ^ 2)
      have hF_nn : 0 ≤ F := by
        have h1 : 2 * π / (L * 16777216) < 1 := by
          rw [div_lt_one (by positivity)]; rw [div_lt_iff₀ hL] at hωR; linarith
        have h2 : 0 < 1 - (2 * π / (L * 16777216)) ^ 2 := by
          have h0 : 0 < 2 * π / (L * 16777216) := by positivity
          nlinarith only [h0, h1]
        positivity
      have hstepT : zetaZeroBandSum L x 16777216 T' ≤
          (x * F) * zetaZeroPowSum 4 16777216 T' := by
        refine zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ ha_im _ ↦ ?_
        obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
        have hx_le : x ^ ρ.re ≤ x := by
          calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hre1.le
            _ = x := Real.rpow_one x
        have hΦ := norm_hannLaplace_div_le_four_pow hL hωR hre0.le ha_im
        calc x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
            ≤ x * (F / ρ.im ^ 4) := mul_le_mul hx_le hΦ (norm_nonneg _) hx_pos.le
          _ = (x * F) / ρ.im ^ 4 := by ring
      have hs4T : zetaZeroPowSum 4 16777216 T' ≤ (s4Tail : ℝ) / 10 ^ 24 := by
        have hlog24 := (log_pow_two_bounds 24).2
        have heq24 : ((2 ^ 24 : ℕ) : ℝ) = ((16777216 : ℕ) : ℝ) := by norm_num
        rw [heq24] at hlog24
        exact s4TailNat_sound (a := 16777216) (laHi := 24 * 693148)
          (by norm_num) hT'_ge hlog24 (by decide)
      have hfac := hann_four_factor_sound (lN := lN) (a := 16777216) (s4 := s4Tail)
        (by omega) (by norm_num) hωN
      calc zetaZeroBandSum L x 16777216 T'
          ≤ (x * F) * ((s4Tail : ℝ) / 10 ^ 24) :=
            hstepT.trans (mul_le_mul_of_nonneg_left hs4T (by positivity))
        _ = (F * ((s4Tail : ℝ) / 10 ^ 24)) * x := by ring
        _ ≤ ((zTail : ℝ) / 10 ^ 8) * x := mul_le_mul_of_nonneg_right hfac hx_pos.le
    have hdiv_all :
        (zetaZeroBandSum L x 13 9019 + zetaZeroBandSum L x 9019 16777216 +
          zetaZeroBandSum L x 16777216 T') / x ≤
        ((zRH + zBands + zTail : ℕ) : ℝ) / 10 ^ 8 := by
      push_cast; linarith [hRH, hBands, hTail,
        show (zetaZeroBandSum L x 13 9019 + zetaZeroBandSum L x 9019 16777216 +
          zetaZeroBandSum L x 16777216 T') / x =
          zetaZeroBandSum L x 13 9019 / x + zetaZeroBandSum L x 9019 16777216 / x +
          zetaZeroBandSum L x 16777216 T' / x by ring]
    exact hsplit.trans (((div_le_iff₀ hx_pos).mp hdiv_all).trans_eq (mul_comm _ _))
  have hpsi := hann_psi_lower_bound hL hL1 hx1.le hB (fun T _ ↦ zetaZeroSum_one_one_le T)
  have hdiff := psi_sub_theta_le_two_point_two_sqrt hx
  have hleft : hannLeftLineBound L x / x ≤ Real.exp (-(3 / 2 : ℝ) * u) * (573 + 1 / L) := by
    rw [hannLeftLineBound_eq]
    have h4pi : 4 * π / L + 2 ≤ 400000 := by
      have h1 : 4 * π / L ≤ 4 * (315 / 100 : ℝ) / (4 / 10 ^ 5) :=
        div_le_div₀ (by positivity) (by linarith [Real.pi_lt_d2]) (by norm_num) hL_ge
      linarith
    have hlog1 : Real.log (4 * π / L + 2) ≤ 13 :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (h4pi.trans exp_13_gt.le)
    have hlog2 : Real.log (4 * π / L) ≤ 13 :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog1
    have hlog2_nn : 0 ≤ Real.log (4 * π / L) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hL]; linarith [Real.pi_gt_three]
    have hcoeff : 40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L ≤
        573 + 1 / L := by nlinarith
    have hxpow : x ^ (-(1 / 2 : ℝ)) / x = Real.exp (-(3 / 2 : ℝ) * u) := by
      rw [Real.rpow_def_of_pos hx_pos]
      conv_lhs => rhs; rw [← Real.exp_log hx_pos]
      rw [← Real.exp_sub]
      congr 1; simp only [u]; ring
    calc x ^ (-(1 / 2 : ℝ)) *
            (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L) / x
        = (x ^ (-(1 / 2 : ℝ)) / x) *
            (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L) := by ring
      _ ≤ Real.exp (-(3 / 2 : ℝ) * u) * (573 + 1 / L) := by
          rw [hxpow]; exact mul_le_mul_of_nonneg_left hcoeff (Real.exp_pos _).le
  have hsqrt_x : Real.sqrt x / x = Real.exp (-u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    conv_lhs => rhs; rw [← Real.exp_log hx_pos]
    rw [← Real.exp_sub]
    congr 1; simp only [u]; ring
  have hinv_x : 1 / x = Real.exp (-u) := by
    rw [Real.exp_neg, Real.exp_log hx_pos, one_div]
  have heHalf : Real.exp (-u / 2) ≤ (eHalf : ℝ) / 10 ^ 12 := by
    rw [show -u / 2 = -(u / 2) by ring]
    exact expNegUbNat_sound (by push_cast; linarith)
  have heOne : Real.exp (-u) ≤ (eOne : ℝ) / 10 ^ 12 :=
    expNegUbNat_sound (by push_cast; linarith)
  have heThree : Real.exp (-(3 / 2 : ℝ) * u) ≤ (eThreeHalf : ℝ) / 10 ^ 12 := by
    rw [show -(3 / 2 : ℝ) * u = -((3 / 2 : ℝ) * u) by ring]
    exact expNegUbNat_sound (by push_cast; linarith)
  have hT1 : 2 * u * (L / 2) ≤ (divCeil (uHiN * lN) 10 : ℝ) / 10 ^ 6 := by
    calc 2 * u * (L / 2) = u * L := by ring
      _ ≤ ((uHiN : ℝ) / 100) * ((lN : ℝ) / 10 ^ 5) :=
          mul_le_mul huHi le_rfl hL.le (by positivity)
      _ = (((uHiN * lN : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) / 10 ^ 6 := by push_cast; ring
      _ ≤ (divCeil (uHiN * lN) 10 : ℝ) / 10 ^ 6 :=
          div_le_div_of_nonneg_right (divCeil_spec (b := 10) (by norm_num)) (by positivity)
  have hT2 : 2 * u * ((22 / 10 : ℝ) * (Real.sqrt x / x)) ≤
      (divCeil (44 * uHiN * eHalf) (10 ^ 9) : ℝ) / 10 ^ 6 := by
    rw [hsqrt_x]
    calc 2 * u * ((22 / 10 : ℝ) * Real.exp (-u / 2))
        ≤ 2 * ((uHiN : ℝ) / 100) * ((22 / 10 : ℝ) * ((eHalf : ℝ) / 10 ^ 12)) := by
          refine mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left heHalf (by norm_num)) (by positivity) (by positivity)
      _ = (((44 * uHiN * eHalf : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 6 := by
          push_cast; ring
      _ ≤ (divCeil (44 * uHiN * eHalf) (10 ^ 9) : ℝ) / 10 ^ 6 :=
          div_le_div_of_nonneg_right (divCeil_spec (b := 10 ^ 9) (by norm_num)) (by positivity)
  have hT3 : 2 * u * (136 / x) ≤ (divCeil (272 * uHiN * eOne) (10 ^ 8) : ℝ) / 10 ^ 6 := by
    have h1 : 136 / x = 136 * Real.exp (-u) := by rw [← hinv_x]; ring
    rw [h1]
    calc 2 * u * (136 * Real.exp (-u))
        ≤ 2 * ((uHiN : ℝ) / 100) * (136 * ((eOne : ℝ) / 10 ^ 12)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left heOne (by norm_num))
            (by positivity) (by positivity)
      _ = (((272 * uHiN * eOne : ℕ) : ℝ) / ((10 ^ 8 : ℕ) : ℝ)) / 10 ^ 6 := by
          push_cast; ring
      _ ≤ (divCeil (272 * uHiN * eOne) (10 ^ 8) : ℝ) / 10 ^ 6 :=
          div_le_div_of_nonneg_right (divCeil_spec (b := 10 ^ 8) (by norm_num)) (by positivity)
  have hT4 : 2 * u * (hannLeftLineBound L x / x) ≤
      (divCeil (2 * uHiN * eThreeHalf * (573 * lN + 100000)) (10 ^ 8 * lN) : ℝ) / 10 ^ 6 := by
    have hl_pos : (0 : ℝ) < lN := by exact_mod_cast (show 0 < lN by omega)
    have hcoeff_eq : 573 + 1 / L = (573 * (lN : ℝ) + 100000) / (lN : ℝ) := by
      simp only [L]; field_simp [hl_pos.ne']; ring
    calc 2 * u * (hannLeftLineBound L x / x)
        ≤ 2 * ((uHiN : ℝ) / 100) * (Real.exp (-(3 / 2 : ℝ) * u) * (573 + 1 / L)) :=
          mul_le_mul (by linarith) hleft (by
            have h0 : 0 ≤ hannLeftLineBound L x := by
              rw [hannLeftLineBound_eq]
              have h4pi_ge : 1 ≤ 4 * π / L :=
                (one_le_div hL).mpr (by linarith [Real.pi_gt_three])
              have h4 : 0 ≤ Real.log (4 * π / L) := Real.log_nonneg h4pi_ge
              have h5 : 0 ≤ Real.log (4 * π / L + 2) := Real.log_nonneg (by linarith)
              positivity
            exact div_nonneg h0 hx_pos.le) (by positivity)
      _ ≤ 2 * ((uHiN : ℝ) / 100) * (((eThreeHalf : ℝ) / 10 ^ 12) * (573 + 1 / L)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right heThree (by positivity)) (by positivity)
      _ = (((2 * uHiN * eThreeHalf * (573 * lN + 100000) : ℕ) : ℝ) /
            ((10 ^ 8 * lN : ℕ) : ℝ)) / 10 ^ 6 := by
          rw [hcoeff_eq]; push_cast; field_simp [hl_pos.ne']; ring
      _ ≤ (divCeil (2 * uHiN * eThreeHalf * (573 * lN + 100000)) (10 ^ 8 * lN) : ℝ) / 10 ^ 6 :=
          div_le_div_of_nonneg_right (divCeil_spec (mul_pos (by norm_num) (by omega)))
            (by positivity)
  have hT5 : 2 * u * (2 * B / x) ≤
      (divCeil (4 * uHiN * (zRH + zBands + zTail)) (10 ^ 4) : ℝ) / 10 ^ 6 := by
    have hBx : 2 * B / x = 2 * (((zRH + zBands + zTail : ℕ) : ℝ) / 10 ^ 8) := by
      simp only [B]; field_simp [hx_pos.ne']
    rw [hBx]
    calc 2 * u * (2 * (((zRH + zBands + zTail : ℕ) : ℝ) / 10 ^ 8))
        ≤ 2 * ((uHiN : ℝ) / 100) * (2 * (((zRH + zBands + zTail : ℕ) : ℝ) / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (((4 * uHiN * (zRH + zBands + zTail) : ℕ) : ℝ) /
            ((10 ^ 4 : ℕ) : ℝ)) / 10 ^ 6 := by
          push_cast; ring
      _ ≤ (divCeil (4 * uHiN * (zRH + zBands + zTail)) (10 ^ 4) : ℝ) / 10 ^ 6 :=
          div_le_div_of_nonneg_right (divCeil_spec (b := 10 ^ 4) (by norm_num)) (by positivity)
  have hR_real :
      (divCeil (uHiN * lN) 10 : ℝ) / 10 ^ 6 +
      (divCeil (44 * uHiN * eHalf) (10 ^ 9) : ℝ) / 10 ^ 6 +
      (divCeil (272 * uHiN * eOne) (10 ^ 8) : ℝ) / 10 ^ 6 +
      (divCeil (2 * uHiN * eThreeHalf * (573 * lN + 100000)) (10 ^ 8 * lN) : ℝ) / 10 ^ 6 +
      (divCeil (4 * uHiN * (zRH + zBands + zTail)) (10 ^ 4) : ℝ) / 10 ^ 6 ≤ 1 := by
    have hleR :
        ((divCeil (uHiN * lN) 10 + divCeil (44 * uHiN * eHalf) (10 ^ 9) +
          divCeil (272 * uHiN * eOne) (10 ^ 8) +
          divCeil (2 * uHiN * eThreeHalf * (573 * lN + 100000)) (10 ^ 8 * lN) +
          divCeil (4 * uHiN * (zRH + zBands + zTail)) (10 ^ 4) : ℕ) : ℝ) ≤ 10 ^ 6 := by
      exact_mod_cast hRle
    push_cast at hleR
    linarith
  have herr_sum :
      2 * u * (L / 2 + (22 / 10 : ℝ) * (Real.sqrt x / x) + 136 / x +
        hannLeftLineBound L x / x + 2 * B / x) ≤ 1 := by
    linarith [hT1, hT2, hT3, hT4, hT5, hR_real]
  have herr_div :
      L / 2 + (22 / 10 : ℝ) * (Real.sqrt x / x) + 136 / x +
        hannLeftLineBound L x / x + 2 * B / x ≤ 1 / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmul_x :
      x * (L / 2) + (22 / 10 : ℝ) * Real.sqrt x + 136 + hannLeftLineBound L x + 2 * B ≤
        x / (2 * u) := by
    have h1 := mul_le_mul_of_nonneg_left herr_div hx_pos.le
    have hlhs_eq :
        x * (L / 2 + (22 / 10 : ℝ) * (Real.sqrt x / x) + 136 / x +
          hannLeftLineBound L x / x + 2 * B / x) =
        x * (L / 2) + (22 / 10 : ℝ) * Real.sqrt x + 136 + hannLeftLineBound L x + 2 * B := by
      field_simp [hx_pos.ne']
    rw [hlhs_eq] at h1
    linarith [show x * (1 / (2 * u)) = x / (2 * u) by ring]
  have h136 : (135 : ℝ) + 2 * (1 / 2) = 136 := by norm_num
  have hgoal_eq : x * (1 - 1 / (2 * u)) = x - x / (2 * u) := by ring
  rw [hgoal_eq]
  linarith [hpsi, hdiff, hmul_x, h136]

private theorem checkChain_sound {x : ℝ} (hx : 750000 ≤ x) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (a b : ℕ),
      checkChain a b L = true →
      (a : ℝ) / 100 ≤ Real.log x →
      Real.log x ≤ (b : ℝ) / 100 →
      x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x
  | [], _, _, hchk, _, _ => by simp [checkChain] at hchk
  | [(uLo, uHi, lN)], a, b, hchk, ha, hb => by
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨rfl, rfl⟩, hint⟩ := hchk
      exact checkIntervalNat_sound hint hx ha hb
  | (uLo, uHi, lN) :: q :: rest, a, b, hchk, ha, hb => by
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨rfl, hint⟩, hrest⟩ := hchk
      rcases le_or_gt (Real.log x) ((uHi : ℝ) / 100) with hle | hgt
      · exact checkIntervalNat_sound hint hx ha hle
      · exact checkChain_sound hx (q :: rest) uHi b hrest hgt.le hb

private theorem theta_ge_regime1 {x : ℝ} (hx : 750000 ≤ x) (hu : Real.log x ≤ 2000) :
    x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x := by
  have huLo : ((1352 : ℕ) : ℝ) / 100 ≤ Real.log x := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 750000) hx
    push_cast
    linarith [log_750000_gt, hlog]
  have huHi : Real.log x ≤ ((200000 : ℕ) : ℝ) / 100 := by norm_num; exact hu
  exact checkChain_sound hx intervalTable 1352 200000 checkIntervalTable_eq_true huLo huHi

/-! ### 2. Uniform analytical proof for Regime 2 (`2000 ≤ log x`) -/

private theorem exp_neg_13_6_le : Real.exp (-(136 / 10 : ℝ)) ≤ 13 / 10000000 := by
  have h1 : Real.exp (-(136 / 10 : ℝ)) ≤ (expNegUbNat 13600 : ℝ) / 10 ^ 12 :=
    expNegUbNat_sound (by norm_num)
  have hnat : expNegUbNat 13600 ≤ 1300000 := by decide
  have hnatR : (expNegUbNat 13600 : ℝ) ≤ 1300000 := by exact_mod_cast hnat
  linarith

private theorem regime2_zero_lo_le {x L T₀ r : ℝ}
    (hx_pos : 0 < x) (hu_pos : 0 < Real.log x) (hL : 0 < L)
    (hr_ge1 : 1 ≤ r) (hu_eq : Real.log x = 2000 * r ^ 8)
    (hT₀_ge : 3520000 ≤ T₀) (hlogT₀_le : Real.log T₀ ≤ (152 / 10 : ℝ) * r)
    (hlogT₀_ge : 15 ≤ Real.log T₀) :
    zetaZeroBandSum L x 13 T₀ ≤ x * ((26 * r ^ 2) * (13 / 10000000 / r ^ 10)) := by
  set u : ℝ := Real.log x
  have hr_pos : 0 < r := by linarith
  have hre_all : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
      13 < ρ.im → ρ.im ≤ T₀ → ρ.re ≤ 1 - 1 / ((966 / 100 : ℝ) * Real.log T₀) := by
    intro ρ hρ h13 hT₀
    obtain ⟨hre0, _, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have him_pos : 0 < ρ.im := by linarith
    by_cases h20 : ρ.im ≤ 20
    · have habs : |ρ.im| ≤ 9019 := by rw [abs_of_pos him_pos]; linarith
      have hrh := (riemannHypothesis_9019 hζ0 hre0 habs).1
      have hinv : 1 / ((966 / 100 : ℝ) * Real.log T₀) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · push Not at h20
      have hst :=
        riemannZeta_zero_free_stechkin hζ0 hre0 (by rw [abs_of_pos him_pos]; linarith)
      rw [abs_of_pos him_pos] at hst
      have hlog_le : Real.log ρ.im ≤ Real.log T₀ := Real.log_le_log him_pos hT₀
      have hinv : 1 / ((966 / 100 : ℝ) * Real.log T₀) ≤
          1 / ((966 / 100 : ℝ) * Real.log ρ.im) := by
        refine one_div_le_one_div_of_le ?_ (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
        have : 0 < Real.log ρ.im := Real.log_pos (by linarith)
        positivity
      linarith
  have hexp_bd : Real.exp (-(u / ((966 / 100 : ℝ) * Real.log T₀))) ≤
      (13 / 10000000 : ℝ) / r ^ 10 := by
    have hw : (136 / 10 : ℝ) * r ^ 7 ≤ u / ((966 / 100 : ℝ) * Real.log T₀) := by
      rw [le_div_iff₀ (by positivity), hu_eq]
      calc (136 / 10 : ℝ) * r ^ 7 * ((966 / 100 : ℝ) * Real.log T₀)
          ≤ (136 / 10 : ℝ) * r ^ 7 * ((966 / 100 : ℝ) * ((152 / 10 : ℝ) * r)) := by
            gcongr
        _ = (19969152 / 10000 : ℝ) * r ^ 8 := by ring
        _ ≤ 2000 * r ^ 8 := by
            exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr_pos.le 8)
    set t : ℝ := r ^ 7 - 1
    have ht_nn : 0 ≤ t := by
      have : 1 ≤ r ^ 7 := one_le_pow₀ hr_ge1
      linarith
    have hr10_le : r ^ 10 ≤ Real.exp ((136 / 10 : ℝ) * t) := by
      have h1 : r ^ 10 ≤ (r ^ 7) ^ 2 := by
        have : r ^ 10 ≤ r ^ 14 := pow_le_pow_right₀ hr_ge1 (by norm_num)
        linarith [show (r ^ 7) ^ 2 = r ^ 14 by ring]
      have h2 : (r ^ 7) ^ 2 = 1 + 2 * t + t ^ 2 := by simp only [t]; ring
      have h3 := Real.sum_le_exp_of_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 136 / 10) ht_nn) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at h3
      norm_num at h3
      nlinarith only [h1, h2, h3, ht_nn]
    have hstep1 : Real.exp (-(u / ((966 / 100 : ℝ) * Real.log T₀))) ≤
        Real.exp (-((136 / 10 : ℝ) * r ^ 7)) := Real.exp_le_exp.mpr (by linarith)
    have hstep2 : Real.exp (-((136 / 10 : ℝ) * r ^ 7)) =
        Real.exp (-(136 / 10 : ℝ)) / Real.exp ((136 / 10 : ℝ) * t) := by
      rw [← Real.exp_sub]; congr 1; simp only [t]; ring
    calc Real.exp (-(u / ((966 / 100 : ℝ) * Real.log T₀)))
        ≤ Real.exp (-(136 / 10 : ℝ)) / Real.exp ((136 / 10 : ℝ) * t) := hstep2 ▸ hstep1
      _ ≤ (13 / 10000000 : ℝ) / r ^ 10 :=
          div_le_div₀ (by norm_num) exp_neg_13_6_le (pow_pos hr_pos 10) hr10_le
  have hband : zetaZeroBandSum L x 13 T₀ ≤
      (x * ((13 / 10000000 : ℝ) / r ^ 10)) * zetaZeroPowSum 1 13 T₀ := by
    refine zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ h13 hT₀ ↦ ?_
    obtain ⟨hre0, _, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have him_pos : 0 < ρ.im := by linarith
    have hx_le : x ^ ρ.re ≤ x * ((13 / 10000000 : ℝ) / r ^ 10) := by
      have heq : x ^ ρ.re = x * Real.exp ((ρ.re - 1) * u) := by
        rw [Real.rpow_def_of_pos hx_pos]
        conv_rhs => lhs; rw [← Real.exp_log hx_pos]
        rw [← Real.exp_add]
        congr 1; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
      have hre := hre_all ρ hρ h13 hT₀
      have h1 : (ρ.re - 1) * u ≤ -(u / ((966 / 100 : ℝ) * Real.log T₀)) := by
        have : ρ.re - 1 ≤ -(1 / ((966 / 100 : ℝ) * Real.log T₀)) := by linarith
        exact (mul_le_mul_of_nonneg_right this hu_pos.le).trans_eq (by ring)
      exact (Real.exp_le_exp.mpr h1).trans hexp_bd
    have hΦ := norm_hannLaplace_div_le_one_div_im hL hre0.le him_pos
    calc x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
        ≤ (x * ((13 / 10000000 : ℝ) / r ^ 10)) * (1 / ρ.im) :=
          mul_le_mul hx_le hΦ (norm_nonneg _) (by positivity)
      _ = (x * ((13 / 10000000 : ℝ) / r ^ 10)) / ρ.im ^ 1 := by ring
  have hS1 : zetaZeroPowSum 1 13 T₀ ≤ 26 * r ^ 2 := by
    have h1 := zetaZeroPowSum_one_le (a := 13) (b := T₀) (by norm_num) (by linarith)
    have hlog_div : Real.log (T₀ / (2 * π)) ≤ Real.log T₀ := by
      rw [Real.log_div (by linarith) (by positivity)]
      linarith [log_two_pi_gt]
    have hlog_div_nn : 0 ≤ Real.log (T₀ / (2 * π)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_d2]))
    have hterm1 : ((Real.log (T₀ / (2 * π))) ^ 2 - (Real.log (13 / (2 * π))) ^ 2) / (4 * π) ≤
        (Real.log T₀) ^ 2 / 12 := by
      have hsq : (Real.log (T₀ / (2 * π))) ^ 2 - (Real.log (13 / (2 * π))) ^ 2 ≤
          (Real.log T₀) ^ 2 := by
        have h1' : (Real.log (T₀ / (2 * π))) ^ 2 ≤ (Real.log T₀) ^ 2 :=
          pow_le_pow_left₀ hlog_div_nn hlog_div 2
        linarith [sq_nonneg (Real.log (13 / (2 * π)))]
      exact div_le_div₀ (sq_nonneg _) hsq (by norm_num) (by linarith [Real.pi_gt_three])
    have hterm2 : 2 * (4 * Real.log 13 + 21) / 13 + 4 * (1 / 13 - 1 / T₀) ≤ 6 := by
      have hdrop : (0 : ℝ) ≤ 4 / T₀ := by positivity
      linarith [log_13_lt, show 4 * (1 / 13 - 1 / T₀) = 4 / 13 - 4 / T₀ by ring]
    have hcomb : (Real.log T₀) ^ 2 / 12 + 6 ≤ (Real.log T₀) ^ 2 / 9 := by
      nlinarith only [hlogT₀_ge]
    have hr2 : (Real.log T₀) ^ 2 / 9 ≤ 26 * r ^ 2 := by
      have hsq : (Real.log T₀) ^ 2 ≤ ((152 / 10 : ℝ) * r) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogT₀_le 2
      nlinarith only [hsq, sq_nonneg r]
    linarith [h1, hterm1, hterm2, hcomb, hr2]
  calc zetaZeroBandSum L x 13 T₀
      ≤ (x * ((13 / 10000000 : ℝ) / r ^ 10)) * (26 * r ^ 2) :=
        hband.trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
    _ = x * ((26 * r ^ 2) * (13 / 10000000 / r ^ 10)) := by ring

private theorem regime2_zero_hi_le {x L u T₀ T' : ℝ}
    (hx1 : 1 < x) (hu_pos : 0 < u) (hL : 0 < L) (hL_eq : L = 1 / (4 * u))
    (hT₀_u : 1760 * u ≤ T₀) (hT₀_ge : 3520000 ≤ T₀) (hT₀_le : T₀ ≤ T')
    (hlogT₀_ge : 15 ≤ Real.log T₀) :
    zetaZeroBandSum L x T₀ T' ≤ x * (6800 * u ^ 3 * (Real.log T₀ / (13 * T₀ ^ 3))) := by
  have hx_pos : 0 < x := by linarith
  have h2pi : 2 * π / L ≤ 26 * u := by
    rw [hL_eq, div_div_eq_mul_div, div_one]
    nlinarith only [Real.pi_lt_d2, hu_pos]
  have hω : 2 * π / L < T₀ := by linarith
  have hF_le : (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * T₀)) ^ 2) ≤ 6800 * u ^ 3 := by
    have hrat : 2 * π / (L * T₀) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [show (1 / 2 : ℝ) * (L * T₀) = L * (T₀ / 2) by ring]
      rw [← div_le_iff₀' hL]
      linarith
    have hden : (3 / 4 : ℝ) ≤ 1 - (2 * π / (L * T₀)) ^ 2 := by
      have hnn : 0 ≤ 2 * π / (L * T₀) := by positivity
      nlinarith only [hrat, hnn]
    have hnum : 8 * π ^ 2 / L ^ 3 ≤ 8 * (315 / 100 : ℝ) ^ 2 * (64 * u ^ 3) := by
      have hpi : π ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
      have hpi2 : π ^ 2 ≤ (315 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le hpi 2
      have hL3 : 1 / L ^ 3 = 64 * u ^ 3 := by
        rw [hL_eq]; field_simp [hu_pos.ne']; ring
      rw [div_eq_mul_one_div, hL3]
      have hu3 : 0 ≤ 64 * u ^ 3 := by positivity
      nlinarith only [hpi2, hu3]
    calc (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * T₀)) ^ 2)
        ≤ (8 * (315 / 100 : ℝ) ^ 2 * (64 * u ^ 3)) / (3 / 4) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ ≤ 6800 * u ^ 3 := by nlinarith only [pow_pos hu_pos 3]
  have hband : zetaZeroBandSum L x T₀ T' ≤
      (x * (6800 * u ^ 3)) * zetaZeroPowSum 4 T₀ T' := by
    refine zetaZeroBandSum_le_powSum (by linarith) fun ρ hρ hT₀ _ ↦ ?_
    obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have hx_le : x ^ ρ.re ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le hre1.le).trans_eq (Real.rpow_one x)
    have hΦ := (norm_hannLaplace_div_le_four_pow hL hω hre0.le hT₀).trans
      (div_le_div_of_nonneg_right hF_le (pow_nonneg (by linarith) 4))
    calc x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
        ≤ x * (6800 * u ^ 3 / ρ.im ^ 4) := mul_le_mul hx_le hΦ (norm_nonneg _) hx_pos.le
      _ = (x * (6800 * u ^ 3)) / ρ.im ^ 4 := by ring
  have hS4 : zetaZeroPowSum 4 T₀ T' ≤ Real.log T₀ / (13 * T₀ ^ 3) := by
    have htail := zetaZeroPowSum_four_tail_le (by linarith) hT₀_le
    have hlog_div : Real.log (T₀ / (2 * π)) ≤ Real.log T₀ := by
      rw [Real.log_div (by linarith) (by positivity)]
      linarith [log_two_pi_gt]
    have hT₀3_pos : 0 < T₀ ^ 3 := pow_pos (by linarith) 3
    have ht1 : (3 * Real.log (T₀ / (2 * π)) + 1) / (18 * π * T₀ ^ 3) ≤
        Real.log T₀ / (14 * T₀ ^ 3) := by
      have hnum : 3 * Real.log (T₀ / (2 * π)) + 1 ≤ 4 * Real.log T₀ := by linarith
      have hden : 56 * T₀ ^ 3 ≤ 18 * π * T₀ ^ 3 := by
        nlinarith only [Real.pi_gt_d2, hT₀3_pos]
      calc (3 * Real.log (T₀ / (2 * π)) + 1) / (18 * π * T₀ ^ 3)
          ≤ (4 * Real.log T₀) / (56 * T₀ ^ 3) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = Real.log T₀ / (14 * T₀ ^ 3) := by ring
    have ht2 : (8 * Real.log T₀ + 43) / T₀ ^ 4 ≤ Real.log T₀ / (100000 * T₀ ^ 3) := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 4) (by positivity)]
      have h1 : 8 * Real.log T₀ + 43 ≤ 12 * Real.log T₀ := by linarith
      have hT3 : (1200000 : ℝ) * T₀ ^ 3 ≤ T₀ ^ 4 := by
        rw [show T₀ ^ 4 = T₀ * T₀ ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hT₀3_pos.le
      calc (8 * Real.log T₀ + 43) * (100000 * T₀ ^ 3)
          ≤ (12 * Real.log T₀) * (100000 * T₀ ^ 3) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.log T₀ * ((1200000 : ℝ) * T₀ ^ 3) := by ring
        _ ≤ Real.log T₀ * T₀ ^ 4 := mul_le_mul_of_nonneg_left hT3 (by linarith)
    have hcomb : Real.log T₀ / (14 * T₀ ^ 3) + Real.log T₀ / (100000 * T₀ ^ 3) ≤
        Real.log T₀ / (13 * T₀ ^ 3) := by
      have hpos : 0 < Real.log T₀ / T₀ ^ 3 := div_pos (by linarith) hT₀3_pos
      have h1 : Real.log T₀ / (14 * T₀ ^ 3) =
          (1 / 14 : ℝ) * (Real.log T₀ / T₀ ^ 3) := by ring
      have h2 : Real.log T₀ / (100000 * T₀ ^ 3) =
          (1 / 100000 : ℝ) * (Real.log T₀ / T₀ ^ 3) := by ring
      have h3 : Real.log T₀ / (13 * T₀ ^ 3) =
          (1 / 13 : ℝ) * (Real.log T₀ / T₀ ^ 3) := by ring
      rw [h1, h2, h3]
      nlinarith only [hpos]
    linarith [htail, ht1, ht2, hcomb]
  calc zetaZeroBandSum L x T₀ T'
      ≤ (x * (6800 * u ^ 3)) * (Real.log T₀ / (13 * T₀ ^ 3)) :=
        hband.trans (mul_le_mul_of_nonneg_left hS4 (by positivity))
    _ = x * (6800 * u ^ 3 * (Real.log T₀ / (13 * T₀ ^ 3))) := by ring

private theorem theta_ge_regime2 {x : ℝ} (hx : 750000 ≤ x) (hu : 2000 ≤ Real.log x) :
    x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x := by
  set u : ℝ := Real.log x
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hu_pos : 0 < u := by linarith
  set L : ℝ := 1 / (4 * u)
  have hL : 0 < L := by positivity
  have hL1 : L ≤ 1 := by simp only [L]; rw [div_le_one (by positivity)]; linarith
  set T₀ : ℝ := 40 * u * Real.sqrt u
  have hsqrt_u_ge : 44 ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 44)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hT₀_u : 1760 * u ≤ T₀ := by simp only [T₀]; nlinarith only [hu_pos, hsqrt_u_ge]
  have hT₀_ge : 3520000 ≤ T₀ := by linarith
  set r : ℝ := (u / 2000) ^ (1 / 8 : ℝ)
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow ((one_le_div (by norm_num)).mpr hu) (by norm_num)
  have hr_pos : 0 < r := by linarith
  have hr8 : r ^ 8 = u / 2000 := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu_eq : u = 2000 * r ^ 8 := by linarith [hr8]
  have hsqrt_u_eq : Real.sqrt u = Real.sqrt 2000 * r ^ 4 := by
    rw [hu_eq, Real.sqrt_mul (by norm_num),
      show r ^ 8 = (r ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hr_pos.le 4)]
  have hsqrt2000_ge : (44 : ℝ) ≤ Real.sqrt 2000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 44)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2000_le : Real.sqrt 2000 ≤ 45 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 45)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlogT₀_le : Real.log T₀ ≤ (152 / 10 : ℝ) * r := by
    have hT₀_eq : T₀ = (40 * 2000 * Real.sqrt 2000) * r ^ 12 := by
      simp only [T₀]; rw [hsqrt_u_eq, hu_eq]; ring
    have hbase : Real.log (40 * 2000 * Real.sqrt 2000) ≤ 152 / 10 := by
      have h1 : 40 * 2000 * Real.sqrt 2000 ≤ 3600000 := by linarith [hsqrt2000_le]
      exact (Real.log_le_iff_le_exp (by positivity)).mpr (h1.trans exp_15_2_gt.le)
    rw [hT₀_eq, Real.log_mul (by positivity) (pow_ne_zero 12 hr_pos.ne'), Real.log_pow]
    have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    push_cast
    nlinarith only [hbase, hlogr, hr_ge1]
  have hlogT₀_ge : 15 ≤ Real.log T₀ := by
    have hexp15 : Real.exp 15 ≤ 3520000 := by
      have h1 : Real.exp 15 ≤ (409 / 160 : ℝ) ^ 16 :=
        exp_le_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith [show (409 / 160 : ℝ) ^ 16 < 3520000 by norm_num]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp15.trans hT₀_ge)
  set B_lo : ℝ := x * ((26 * r ^ 2) * (13 / 10000000 / r ^ 10))
  set B_hi : ℝ := x * (6800 * u ^ 3 * (Real.log T₀ / (13 * T₀ ^ 3)))
  have hB : ∀ T : ℝ, 1 ≤ T → zetaZeroSum L x T ≤ B_lo + B_hi := by
    intro T _
    set T' : ℝ := max T₀ T
    have hsplit : zetaZeroSum L x T ≤
        zetaZeroBandSum L x 13 T₀ + zetaZeroBandSum L x T₀ T' := by
      have h1 := zetaZeroSum_le_bandSum (L := L) hx_pos (le_max_right T₀ T)
        (by linarith [le_max_left T₀ T])
      rw [zetaZeroBandSum_add (by norm_num) (by linarith) (le_max_left T₀ T)] at h1
      exact h1
    have hlo : zetaZeroBandSum L x 13 T₀ ≤ B_lo :=
      regime2_zero_lo_le hx_pos hu_pos hL hr_ge1 hu_eq hT₀_ge hlogT₀_le hlogT₀_ge
    have hhi : zetaZeroBandSum L x T₀ T' ≤ B_hi :=
      regime2_zero_hi_le hx1 hu_pos hL rfl hT₀_u hT₀_ge (le_max_left T₀ T) hlogT₀_ge
    linarith [hsplit, hlo, hhi]
  have hpsi := hann_psi_lower_bound hL hL1 hx1.le hB (fun T _ ↦ zetaZeroSum_one_one_le T)
  have hdiff := psi_sub_theta_le_two_point_two_sqrt hx
  have hT1 : 2 * u * (L / 2) = 1 / 4 := by simp only [L]; field_simp [hu_pos.ne']
  have hT2 : 2 * u * ((22 / 10 : ℝ) * (Real.sqrt x / x)) ≤ 2 / 100 := by
    have hsqrt_x : Real.sqrt x / x = Real.exp (-u / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
      conv_lhs => rhs; rw [← Real.exp_log hx_pos]
      rw [← Real.exp_sub]
      congr 1; ring
    have hexp : (u / 2) ^ 2 / 2 ≤ Real.exp (u / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hinv : Real.exp (-u / 2) ≤ 8 / u ^ 2 := by
      rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg, inv_eq_one_div]
      calc 1 / Real.exp (u / 2) ≤ 1 / ((u / 2) ^ 2 / 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hexp
        _ = 8 / u ^ 2 := by field_simp [hu_pos.ne']; ring
    rw [hsqrt_x]
    calc 2 * u * ((22 / 10 : ℝ) * Real.exp (-u / 2))
        ≤ 2 * u * ((22 / 10 : ℝ) * (8 / u ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by positivity)
      _ = (352 / 10 : ℝ) / u := by field_simp [hu_pos.ne']; ring
      _ ≤ (352 / 10 : ℝ) / 2000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
      _ ≤ 2 / 100 := by norm_num
  have hT3 : 2 * u * (136 / x) ≤ 1 / 100 := by
    have hexp : u ^ 3 / 6 ≤ x := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hsum
      norm_num at hsum
      rw [Real.exp_log hx_pos] at hsum
      have : 0 ≤ u ^ 2 := sq_nonneg u
      linarith
    calc 2 * u * (136 / x) ≤ 2 * u * (136 / (u ^ 3 / 6)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp)
            (by positivity)
      _ = 1632 / u ^ 2 := by field_simp [hu_pos.ne']; ring
      _ ≤ 1632 / 2000 ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hu 2)
      _ ≤ 1 / 100 := by norm_num
  have hT4 : 2 * u * (hannLeftLineBound L x / x) ≤ 3 / 100 := by
    rw [hannLeftLineBound_eq]
    have h4pi : 4 * π / L + 2 ≤ 52 * u := by
      have : 4 * π / L = 16 * π * u := by simp only [L]; field_simp [hu_pos.ne']; ring
      rw [this]; nlinarith only [Real.pi_lt_d2, hu]
    have hlog1 : Real.log (4 * π / L + 2) ≤ 52 * u :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog2 : Real.log (4 * π / L) ≤ 52 * u :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog1
    have hlog2_nn : 0 ≤ Real.log (4 * π / L) :=
      Real.log_nonneg ((one_le_div hL).mpr (by linarith [Real.pi_gt_three]))
    have hlog1_nn : 0 ≤ Real.log (4 * π / L + 2) :=
      hlog2_nn.trans (Real.log_le_log (by positivity) (by linarith))
    have hcoeff_nn :
        0 ≤ 40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L := by
      positivity
    have hcoeff : 40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L ≤
        3000 * u ^ 2 := by
      have hinvL : 1 / L = 4 * u := by simp only [L]; field_simp [hu_pos.ne']
      rw [hinvL]
      nlinarith only [hlog1, hlog2, hlog2_nn, hu]
    have hxpow : x ^ (-(1 / 2 : ℝ)) / x = Real.exp (-(3 / 2 : ℝ) * u) := by
      rw [Real.rpow_def_of_pos hx_pos]
      conv_lhs => rhs; rw [← Real.exp_log hx_pos]
      rw [← Real.exp_sub]
      congr 1; ring
    have hexp5 : u ^ 5 / 16 ≤ Real.exp ((3 / 2 : ℝ) * u) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * u) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hsum
      norm_num at hsum
      have h0 : 0 ≤ ((3 / 2 : ℝ) * u) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ ((3 / 2 : ℝ) * u) ^ 3 := pow_nonneg (by positivity) 3
      have h2 : 0 ≤ ((3 / 2 : ℝ) * u) ^ 4 := pow_nonneg (by positivity) 4
      have h5 : u ^ 5 / 16 ≤ ((3 / 2 : ℝ) * u) ^ 5 / 120 := by
        have : ((3 / 2 : ℝ) * u) ^ 5 / 120 = (243 / 3840 : ℝ) * u ^ 5 := by ring
        rw [this]
        nlinarith only [pow_pos hu_pos 5]
      linarith
    have hinv5 : Real.exp (-(3 / 2 : ℝ) * u) ≤ 16 / u ^ 5 := by
      rw [show -(3 / 2 : ℝ) * u = -((3 / 2 : ℝ) * u) by ring, Real.exp_neg, inv_eq_one_div]
      calc 1 / Real.exp ((3 / 2 : ℝ) * u) ≤ 1 / (u ^ 5 / 16) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hexp5
        _ = 16 / u ^ 5 := by field_simp [hu_pos.ne']
    calc 2 * u * (x ^ (-(1 / 2 : ℝ)) *
            (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L) / x)
        = 2 * u * ((x ^ (-(1 / 2 : ℝ)) / x) *
            (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L)) := by ring
      _ ≤ 2 * u * ((16 / u ^ 5) * (3000 * u ^ 2)) := by
          rw [hxpow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hinv5 hcoeff hcoeff_nn (by positivity)) (by positivity)
      _ = 96000 / u ^ 2 := by field_simp [hu_pos.ne']; ring
      _ ≤ 96000 / 2000 ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hu 2)
      _ ≤ 3 / 100 := by norm_num
  have hT5_lo : 2 * u * (2 * B_lo / x) ≤ 3 / 10 := by
    have heq : 2 * u * (2 * B_lo / x) = 208000 * (13 / 10000000 : ℝ) := by
      simp only [B_lo]; rw [hu_eq]; field_simp [hx_pos.ne', hr_pos.ne']; ring
    rw [heq]; norm_num
  have hT5_hi : 2 * u * (2 * B_hi / x) ≤ 2 / 100 := by
    have hT₀3 : T₀ ^ 3 = 64000 * u ^ 4 * Real.sqrt u := by
      simp only [T₀]
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      calc (40 * u * Real.sqrt u) ^ 3 = 64000 * u ^ 3 * Real.sqrt u ^ 2 * Real.sqrt u := by ring
        _ = 64000 * u ^ 4 * Real.sqrt u := by rw [hsq]; ring
    have heq : 2 * u * (2 * B_hi / x) = (27200 / 832000 : ℝ) * (Real.log T₀ / Real.sqrt u) := by
      simp only [B_hi]
      rw [hT₀3]
      have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      field_simp [hx_pos.ne', hu_pos.ne', hsu]
      ring
    have hrat : Real.log T₀ / Real.sqrt u ≤ (152 / 10 : ℝ) / 44 := by
      have hsu_ge : 44 * r ≤ Real.sqrt u := by
        rw [hsqrt_u_eq]
        have hr4 : r ≤ r ^ 4 := by
          have : r ^ 1 ≤ r ^ 4 := pow_le_pow_right₀ hr_ge1 (by norm_num)
          simpa using this
        nlinarith only [hsqrt2000_ge, hr4, hr_pos]
      calc Real.log T₀ / Real.sqrt u ≤ ((152 / 10 : ℝ) * r) / (44 * r) :=
            div_le_div₀ (by positivity) hlogT₀_le (by positivity) hsu_ge
        _ = (152 / 10 : ℝ) / 44 := by field_simp [hr_pos.ne']
    rw [heq]
    calc (27200 / 832000 : ℝ) * (Real.log T₀ / Real.sqrt u)
        ≤ (27200 / 832000 : ℝ) * ((152 / 10 : ℝ) / 44) :=
          mul_le_mul_of_nonneg_left hrat (by norm_num)
      _ ≤ 2 / 100 := by norm_num
  have herr_sum :
      2 * u * (L / 2 + (22 / 10 : ℝ) * (Real.sqrt x / x) + 136 / x +
        hannLeftLineBound L x / x + 2 * (B_lo + B_hi) / x) ≤ 1 := by
    have hsplitB : 2 * u * (2 * (B_lo + B_hi) / x) =
        2 * u * (2 * B_lo / x) + 2 * u * (2 * B_hi / x) := by ring
    linarith [hT1, hT2, hT3, hT4, hT5_lo, hT5_hi, hsplitB]
  have herr_div :
      L / 2 + (22 / 10 : ℝ) * (Real.sqrt x / x) + 136 / x +
        hannLeftLineBound L x / x + 2 * (B_lo + B_hi) / x ≤ 1 / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmul_x :
      x * (L / 2) + (22 / 10 : ℝ) * Real.sqrt x + 136 + hannLeftLineBound L x +
        2 * (B_lo + B_hi) ≤ x / (2 * u) := by
    have h1 := mul_le_mul_of_nonneg_left herr_div hx_pos.le
    have hlhs_eq :
        x * (L / 2 + (22 / 10 : ℝ) * (Real.sqrt x / x) + 136 / x +
          hannLeftLineBound L x / x + 2 * (B_lo + B_hi) / x) =
        x * (L / 2) + (22 / 10 : ℝ) * Real.sqrt x + 136 + hannLeftLineBound L x +
          2 * (B_lo + B_hi) := by
      field_simp [hx_pos.ne']
    rw [hlhs_eq] at h1
    linarith [show x * (1 / (2 * u)) = x / (2 * u) by ring]
  have h136 : (135 : ℝ) + 2 * (1 / 2) = 136 := by norm_num
  have hgoal_eq : x * (1 - 1 / (2 * u)) = x - x / (2 * u) := by ring
  rw [hgoal_eq]
  linarith [hpsi, hdiff, hmul_x, h136]

/-! ### 3. Main explicit Chebyshev `θ` lower bound -/

/-- **Explicit Rosser–Schoenfeld Chebyshev `θ` lower bound**: for all `x ≥ 750000`,
`x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x`. -/
theorem theta_ge_rosser_schoenfeld {x : ℝ} (hx : 750000 ≤ x) :
    x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x := by
  rcases le_or_gt (Real.log x) 2000 with hle | hgt
  · exact theta_ge_regime1 hx hle
  · exact theta_ge_regime2 hx hgt.le

end

end ExplicitPrimeAbundancy
