module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Floating-Point Binades, ULP Spacing, and IEEE-754 Round-to-Nearest

This module develops radix-2 precision-$p$ floating-point arithmetic, binade ULP spacing, the
IEEE-754 round-to-nearest ties-to-even (RN) model, absorption thresholds around $1$ and $2^k$, and
IEEE-754 binary64 ($p = 53$) constants and numerical bounds, bridging directly to
`FloatingPoint.IsFloatRound` from `PaperLib.NumericalAnalysis.FloatingPoint.Basic`.

## Main declarations

- `FloatingPoint.unitRoundoff`, `FloatingPoint.machineEps`, `FloatingPoint.binadeExponent`,
  `FloatingPoint.binadeUlp`, `FloatingPoint.zpow_binadeExponent_le_abs`,
  `FloatingPoint.abs_lt_zpow_binadeExponent_add_one`,
  `FloatingPoint.half_binadeUlp_le_unitRoundoff_mul_abs`.
- `FloatingPoint.roundEven`, `FloatingPoint.roundEven_neg`, `FloatingPoint.roundEven_mono`,
  `FloatingPoint.abs_roundEven_sub_le_half`, `FloatingPoint.roundEven_nearest`.
- `FloatingPoint.IsBinaryFloat`, `FloatingPoint.rnBinade`, `FloatingPoint.isBinaryFloat_rnBinade`,
  `FloatingPoint.rnBinade_eq_self_of_isBinaryFloat`, `FloatingPoint.abs_rnBinade_sub_le_half_ulp`,
  `FloatingPoint.isFloatRound_rnBinade`, `FloatingPoint.rnBinade_mono`.
- `FloatingPoint.rnBinade_one_add_eq_one_of_le`,
  `FloatingPoint.one_add_machineEps_le_rnBinade_one_add_of_gt`,
  `FloatingPoint.one_lt_rnBinade_one_add_of_gt`,
  `FloatingPoint.isGreatest_rnBinade_one_add_eq_one`,
  `FloatingPoint.isLeast_rnBinade_one_add_eq_self`,
  `FloatingPoint.isLeast_isBinaryFloat_one_add`,
  `FloatingPoint.rnBinade_zpow_two_add_eq_self_of_le`,
  `FloatingPoint.zpow_two_lt_rnBinade_zpow_two_add_of_gt`,
  `FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp`.
- `FloatingPoint.binary64Precision`, `FloatingPoint.binary64UnitRoundoff`,
  `FloatingPoint.binary64MachineEps`, `FloatingPoint.binary64UnitRoundoff_bounds`,
  `FloatingPoint.binary64UnitRoundoff_between_ten_pow`,
  `FloatingPoint.rnBinade_binary64_one_add_ten_pow_neg_sixteen`,
  `FloatingPoint.one_lt_rnBinade_binary64_one_add_ten_pow_neg_eight`,
  `FloatingPoint.exists_isBinaryFloat`, `FloatingPoint.exists_not_isBinaryFloat`.
-/

public section

namespace FloatingPoint

/-! ### Unit roundoff, machine epsilon, and binade ULP -/

section BinadeUlp

/-- Unit roundoff `u = 2 ^ (-p)` for radix-2 precision-`p` floating-point arithmetic. -/
noncomputable def unitRoundoff (p : ℕ) : ℝ := (2 : ℝ) ^ (-(p : ℤ))

theorem unitRoundoff_def (p : ℕ) : unitRoundoff p = (2 : ℝ) ^ (-(p : ℤ)) := by rfl

/-- Machine epsilon `ε_mach = 2 ^ (1 - p)` (the ULP spacing at `1`) for radix-2 precision `p`. -/
noncomputable def machineEps (p : ℕ) : ℝ := (2 : ℝ) ^ (1 - (p : ℤ))

theorem machineEps_def (p : ℕ) : machineEps p = (2 : ℝ) ^ (1 - (p : ℤ)) := by rfl

/-- Machine epsilon is twice the unit roundoff: `machineEps p = 2 * unitRoundoff p`. -/
theorem machineEps_eq_two_mul_unitRoundoff (p : ℕ) : machineEps p = 2 * unitRoundoff p := by
  rw [machineEps_def, unitRoundoff_def, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_one]

/-- Unit roundoff is half of machine epsilon: `unitRoundoff p = machineEps p / 2`. -/
theorem unitRoundoff_eq_half_machineEps (p : ℕ) : unitRoundoff p = machineEps p / 2 := by
  rw [machineEps_eq_two_mul_unitRoundoff]; ring

/-- `unitRoundoff p` is strictly positive for all `p`. -/
theorem unitRoundoff_pos (p : ℕ) : 0 < unitRoundoff p := by rw [unitRoundoff_def]; positivity

/-- `machineEps p` is strictly positive for all `p`. -/
theorem machineEps_pos (p : ℕ) : 0 < machineEps p := by rw [machineEps_def]; positivity

/-- `machineEps p ≤ 1` whenever `1 ≤ p`. -/
theorem machineEps_le_one {p : ℕ} (hp : 1 ≤ p) : machineEps p ≤ 1 := by
  rw [machineEps_def]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- `unitRoundoff p ≤ 1 / 2` whenever `1 ≤ p`. -/
theorem unitRoundoff_le_half {p : ℕ} (hp : 1 ≤ p) : unitRoundoff p ≤ 1 / 2 := by
  rw [unitRoundoff_eq_half_machineEps]; linarith [machineEps_le_one hp]

private lemma two_pow_pred_mul_zpow {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma two_pow_mul_zpow (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma two_pow_pred_mul_machineEps {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℝ) ^ (p - 1) * machineEps p = 1 := by
  simpa [machineEps_def] using two_pow_pred_mul_zpow hp 0

private lemma int_two_pow_pred_mul_machineEps {p : ℕ} (hp : 1 ≤ p) :
    ((2 ^ (p - 1) : ℤ) : ℝ) * machineEps p = 1 := by
  push_cast; exact two_pow_pred_mul_machineEps hp

/-- Dyadic binade exponent `⌊log₂ |x|⌋` of a real number `x` (returning `0` at `x = 0`). -/
noncomputable def binadeExponent (x : ℝ) : ℤ := Int.floor (Real.logb 2 |x|)

theorem binadeExponent_def (x : ℝ) : binadeExponent x = Int.floor (Real.logb 2 |x|) := by rfl

@[simp, grind =] theorem binadeExponent_zero : binadeExponent 0 = 0 := by simp [binadeExponent_def]

@[simp, grind =] theorem binadeExponent_one : binadeExponent 1 = 0 := by simp [binadeExponent_def]

@[simp, grind =] theorem binadeExponent_neg (x : ℝ) : binadeExponent (-x) = binadeExponent x := by
  simp [binadeExponent_def]

@[simp, grind =] theorem binadeExponent_abs (x : ℝ) : binadeExponent |x| = binadeExponent x := by
  simp [binadeExponent_def]

/-- Exact characterization of the binade exponent: for `x ≠ 0`, `binadeExponent x = e` if and only
if `2 ^ e ≤ |x| < 2 ^ (e + 1)`. -/
theorem binadeExponent_eq_iff {x : ℝ} (hx : x ≠ 0) {e : ℤ} :
    binadeExponent x = e ↔ (2 : ℝ) ^ e ≤ |x| ∧ |x| < (2 : ℝ) ^ (e + 1) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [binadeExponent_def, Int.floor_eq_iff, Real.le_logb_iff_rpow_le h2 hxpos,
    Real.logb_lt_iff_lt_rpow h2 hxpos, Real.rpow_intCast,
    show ((e : ℝ) + 1) = ((e + 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]

/-- Lower binade bound: `2 ^ binadeExponent x ≤ |x|` for every `x ≠ 0`. -/
theorem zpow_binadeExponent_le_abs {x : ℝ} (hx : x ≠ 0) : (2 : ℝ) ^ binadeExponent x ≤ |x| :=
  ((binadeExponent_eq_iff hx).mp rfl).1

/-- Upper binade bound: `|x| < 2 ^ (binadeExponent x + 1)` for every `x ≠ 0`. -/
theorem abs_lt_zpow_binadeExponent_add_one {x : ℝ} (hx : x ≠ 0) :
    |x| < (2 : ℝ) ^ (binadeExponent x + 1) :=
  ((binadeExponent_eq_iff hx).mp rfl).2

@[simp, grind =] theorem binadeExponent_zpow_two (k : ℤ) : binadeExponent ((2 : ℝ) ^ k) = k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [binadeExponent_eq_iff hpos.ne', abs_of_pos hpos]
  exact ⟨le_rfl, zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)⟩

/-- Scaling by a power of two shifts `binadeExponent` additively:
`binadeExponent (x * 2 ^ k) = binadeExponent x + k` for `x ≠ 0`. -/
theorem binadeExponent_mul_zpow_two {x : ℝ} (hx : x ≠ 0) (k : ℤ) :
    binadeExponent (x * (2 : ℝ) ^ k) = binadeExponent x + k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [binadeExponent_eq_iff (mul_ne_zero hx hkpos.ne'), abs_mul, abs_of_pos hkpos]
  refine ⟨?_, ?_⟩
  · rw [zpow_add₀ h2ne]; exact mul_le_mul_of_nonneg_right (zpow_binadeExponent_le_abs hx) hkpos.le
  · rw [show binadeExponent x + k + 1 = (binadeExponent x + 1) + k by ring, zpow_add₀ h2ne]
    exact mul_lt_mul_of_pos_right (abs_lt_zpow_binadeExponent_add_one hx) hkpos

/-- Binade ULP (unit in the last place) spacing for radix-2 precision `p` at `x`: `0` at `x = 0`,
and `2 ^ (binadeExponent x + 1 - p)` for `x ≠ 0`. -/
noncomputable def binadeUlp (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ))

theorem binadeUlp_def (p : ℕ) (x : ℝ) :
    binadeUlp p x = if x = 0 then 0 else (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by rfl

@[simp, grind =] theorem binadeUlp_zero (p : ℕ) : binadeUlp p 0 = 0 := by simp [binadeUlp_def]

/-- Evaluation of `binadeUlp` on nonzero inputs. -/
theorem binadeUlp_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    binadeUlp p x = (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by simp [binadeUlp_def, hx]

@[simp, grind =] theorem binadeUlp_one (p : ℕ) : binadeUlp p 1 = machineEps p := by
  rw [binadeUlp_of_ne_zero p one_ne_zero, binadeExponent_one, zero_add, machineEps_def]

@[simp, grind =] theorem binadeUlp_neg (p : ℕ) (x : ℝ) : binadeUlp p (-x) = binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [binadeUlp_of_ne_zero p (neg_ne_zero.mpr hx), binadeUlp_of_ne_zero p hx, binadeExponent_neg]

@[simp, grind =] theorem binadeUlp_abs (p : ℕ) (x : ℝ) : binadeUlp p |x| = binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [binadeUlp_of_ne_zero p (abs_ne_zero.mpr hx), binadeUlp_of_ne_zero p hx, binadeExponent_abs]

/-- `binadeUlp p x` is strictly positive for `x ≠ 0`. -/
theorem binadeUlp_pos (p : ℕ) {x : ℝ} (hx : x ≠ 0) : 0 < binadeUlp p x := by
  rw [binadeUlp_of_ne_zero p hx]; positivity

/-- Factorization `binadeUlp p x = 2 ^ binadeExponent x * machineEps p` for `x ≠ 0`. -/
theorem binadeUlp_eq_zpow_mul_machineEps (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    binadeUlp p x = (2 : ℝ) ^ binadeExponent x * machineEps p := by
  rw [binadeUlp_of_ne_zero p hx, machineEps_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

/-- Scaling property `binadeUlp p (x * 2 ^ k) = binadeUlp p x * 2 ^ k`. -/
theorem binadeUlp_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    binadeUlp p (x * (2 : ℝ) ^ k) = binadeUlp p x * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [binadeUlp_of_ne_zero p (mul_ne_zero hx hkpos.ne'), binadeUlp_of_ne_zero p hx,
      binadeExponent_mul_zpow_two hx k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring

/-- Fundamental half-ULP relative bound: `binadeUlp p x / 2 ≤ unitRoundoff p * |x|` for all `p`
and all `x : ℝ`. -/
theorem half_binadeUlp_le_unitRoundoff_mul_abs (p : ℕ) (x : ℝ) :
    binadeUlp p x / 2 ≤ unitRoundoff p * |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [binadeUlp_eq_zpow_mul_machineEps p hx, machineEps_eq_two_mul_unitRoundoff,
      show (2 : ℝ) ^ binadeExponent x * (2 * unitRoundoff p) / 2 =
        unitRoundoff p * (2 : ℝ) ^ binadeExponent x by ring]
    exact mul_le_mul_of_nonneg_left (zpow_binadeExponent_le_abs hx) (unitRoundoff_pos p).le

end BinadeUlp

/-! ### Round-to-nearest integer (ties to even) -/

section RoundEven

/-- Round a real number `t` to the nearest integer, breaking exact half-integer ties
`t = n + 1 / 2` toward the even integer. -/
noncomputable def roundEven (t : ℝ) : ℤ :=
  if Int.fract t < 1 / 2 then ⌊t⌋
  else if 1 / 2 < Int.fract t then ⌊t⌋ + 1
  else if ⌊t⌋ % 2 = 0 then ⌊t⌋ else ⌊t⌋ + 1

theorem roundEven_def (t : ℝ) :
    roundEven t =
      if Int.fract t < 1 / 2 then ⌊t⌋
      else if 1 / 2 < Int.fract t then ⌊t⌋ + 1
      else if ⌊t⌋ % 2 = 0 then ⌊t⌋ else ⌊t⌋ + 1 := by rfl

@[simp, grind =] theorem roundEven_intCast (n : ℤ) : roundEven (n : ℝ) = n := by
  rw [roundEven_def, Int.fract_intCast]; simp

@[simp, grind =] theorem roundEven_natCast (n : ℕ) : roundEven (n : ℝ) = (n : ℤ) := by
  simpa using roundEven_intCast (n : ℤ)

@[simp, grind =] theorem roundEven_zero : roundEven 0 = 0 := by simpa using roundEven_intCast 0

@[simp, grind =] theorem roundEven_one : roundEven 1 = 1 := by simpa using roundEven_intCast 1

private lemma floor_le_roundEven_and_le_floor_add_one (t : ℝ) :
    ⌊t⌋ ≤ roundEven t ∧ roundEven t ≤ ⌊t⌋ + 1 := by rw [roundEven_def]; split_ifs <;> omega

/-- Exact symmetry of ties-to-even rounding: `roundEven (-t) = -roundEven t`. -/
@[simp, grind =] theorem roundEven_neg (t : ℝ) : roundEven (-t) = -roundEven t := by
  by_cases hf0 : Int.fract t = 0
  · have ht : t = (⌊t⌋ : ℝ) := by linarith [Int.floor_add_fract t]
    conv_lhs => rw [ht, ← Int.cast_neg]
    conv_rhs => rw [ht]
    rw [roundEven_intCast, roundEven_intCast]
  · have hfpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hf0)
    have hflt : Int.fract t < 1 := Int.fract_lt_one t
    have hfl : ⌊-t⌋ = -⌊t⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [Int.floor_add_fract t]
    have hfr : Int.fract (-t) = 1 - Int.fract t := by
      rw [Int.fract, hfl]; push_cast; linarith [Int.floor_add_fract t]
    rw [roundEven_def, roundEven_def, hfl, hfr]
    split_ifs <;> first | omega | linarith

/-- `roundEven` is monotone. -/
theorem roundEven_mono : Monotone roundEven := by
  intro s t hst
  rcases (Int.floor_mono hst).eq_or_lt with heq | hlt
  · have hfr : Int.fract s ≤ Int.fract t := by rw [Int.fract, Int.fract, heq]; linarith
    rw [roundEven_def, roundEven_def, heq]; split_ifs <;> first | omega | linarith
  · linarith [(floor_le_roundEven_and_le_floor_add_one s).2,
      (floor_le_roundEven_and_le_floor_add_one t).1]

/-- Distance bound for `roundEven`: `|roundEven t - t| ≤ 1 / 2` for every real `t`. -/
theorem abs_roundEven_sub_le_half (t : ℝ) : |(roundEven t : ℝ) - t| ≤ 1 / 2 := by
  have hadd := Int.floor_add_fract t
  have hfn := Int.fract_nonneg t
  have hfl := Int.fract_lt_one t
  rw [roundEven_def]
  split_ifs <;> · push_cast; rw [abs_le]; constructor <;> linarith

/-- `roundEven t` is a nearest integer to `t`: `|t - roundEven t| ≤ |t - z|` for every `z : ℤ`. -/
theorem roundEven_nearest (t : ℝ) (z : ℤ) : |t - (roundEven t : ℝ)| ≤ |t - (z : ℝ)| := by
  by_cases hz : z = roundEven t
  · subst hz; exact le_rfl
  · have hhalf : |t - (roundEven t : ℝ)| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_roundEven_sub_le_half t
    have hdiff : (1 : ℝ) ≤ |(z : ℝ) - (roundEven t : ℝ)| := by
      have h1 : ((1 : ℤ) : ℝ) ≤ (|z - roundEven t| : ℝ) := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hz)
      simpa [Int.cast_abs] using h1
    have htri : |(z : ℝ) - (roundEven t : ℝ)| ≤ |t - (z : ℝ)| + |t - (roundEven t : ℝ)| := by
      rw [show (z : ℝ) - (roundEven t : ℝ) = (t - (roundEven t : ℝ)) - (t - (z : ℝ)) by ring,
        add_comm]
      exact abs_sub _ _
    linarith

/-- If `|t - n| < 1 / 2`, then `roundEven t = n`. -/
theorem roundEven_eq_of_abs_sub_lt_half {t : ℝ} {n : ℤ} (h : |t - (n : ℝ)| < 1 / 2) :
    roundEven t = n := by
  rw [abs_lt] at h
  by_cases hge : (n : ℝ) ≤ t
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
    have hfr : Int.fract t < 1 / 2 := by rw [Int.fract, hfl]; linarith
    rw [roundEven_def, ite_eq_left hfr, hfl]
  · have hfl : ⌊t⌋ = n - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : 1 / 2 < Int.fract t := by rw [Int.fract, hfl]; push_cast; linarith
    rw [roundEven_def, ite_eq_right (by linarith), ite_eq_left hfr, hfl]; omega

/-- At an exact half-integer `n + 1 / 2` with `n` even, `roundEven (n + 1 / 2) = n`. -/
theorem roundEven_add_half_of_even {n : ℤ} (hn : Even n) : roundEven ((n : ℝ) + 1 / 2) = n := by
  have hfl : ⌊(n : ℝ) + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hfr : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by rw [Int.fract, hfl]; ring
  rw [roundEven_def, hfr, hfl]; simp [Int.even_iff.mp hn]

/-- If `n` is even and `|t - n| ≤ 1 / 2`, then `roundEven t = n`. -/
theorem roundEven_eq_of_even_of_abs_sub_le_half {t : ℝ} {n : ℤ} (hn : Even n)
    (h : |t - (n : ℝ)| ≤ 1 / 2) : roundEven t = n := by
  rcases h.eq_or_lt with heq | hlt
  · rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
    · rw [show t = (n : ℝ) + 1 / 2 by linarith, roundEven_add_half_of_even hn]
    · have hres := roundEven_add_half_of_even (even_neg.mpr hn)
      rw [show ((-n : ℤ) : ℝ) + 1 / 2 = -t by push_cast; linarith, roundEven_neg] at hres; omega
  · exact roundEven_eq_of_abs_sub_lt_half hlt

/-- If `n + 1 / 2 < t`, then `n + 1 ≤ roundEven t`. -/
theorem add_one_le_roundEven_of_add_half_lt {t : ℝ} {n : ℤ} (h : (n : ℝ) + 1 / 2 < t) :
    n + 1 ≤ roundEven t := by
  rcases (Int.le_floor.mpr (by linarith : (n : ℝ) ≤ t)).eq_or_lt with heq | hlt
  · have hfr : 1 / 2 < Int.fract t := by rw [Int.fract, ← heq]; linarith
    rw [roundEven_def, ite_eq_right (by linarith), ite_eq_left hfr, ← heq]
  · linarith [(floor_le_roundEven_and_le_floor_add_one t).1]

end RoundEven

/-! ### Binary precision-`p` floating-point grid and IEEE-754 round-to-nearest-even -/

section RoundToNearest

/-- A real number `x` belongs to the radix-2 precision-`p` floating-point grid if `x = 0` or
`x = m * 2 ^ (e + 1 - p)` for integers `e, m` with `2 ^ (p - 1) ≤ |m| < 2 ^ p`. -/
def IsBinaryFloat (p : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (e m : ℤ), 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
    x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))

theorem isBinaryFloat_def (p : ℕ) (x : ℝ) :
    IsBinaryFloat p x =
      (x = 0 ∨ ∃ (e m : ℤ), 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
        x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) := by rfl

theorem isBinaryFloat_iff (p : ℕ) (x : ℝ) :
    IsBinaryFloat p x ↔
      x = 0 ∨ ∃ (e m : ℤ), 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
        x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by rfl

/-- Zero is a binary float for every precision `p`. -/
@[simp] theorem isBinaryFloat_zero (p : ℕ) : IsBinaryFloat p 0 := Or.inl rfl

/-- `IsBinaryFloat` is closed under negation. -/
theorem IsBinaryFloat.neg {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) : IsBinaryFloat p (-x) := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨e, -m, by simpa using hlo, by simpa using hhi, by push_cast; ring⟩

@[simp, grind =] theorem isBinaryFloat_neg_iff (p : ℕ) (x : ℝ) :
    IsBinaryFloat p (-x) ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ by simpa using h.neg, IsBinaryFloat.neg⟩

/-- Every power of two `2 ^ k` is a binary float whenever `1 ≤ p`. -/
theorem isBinaryFloat_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) : IsBinaryFloat p ((2 : ℝ) ^ k) := by
  refine Or.inr ⟨k, (2 ^ (p - 1) : ℤ), by simp, ?_, ?_⟩
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.sub_lt hp zero_lt_one)
  · push_cast; exact (two_pow_pred_mul_zpow hp k).symm

/-- `1` is a binary float whenever `1 ≤ p`. -/
theorem isBinaryFloat_one {p : ℕ} (hp : 1 ≤ p) : IsBinaryFloat p 1 := by
  simpa using isBinaryFloat_zpow_two hp 0

/-- `1 + machineEps p` is a binary float whenever `1 ≤ p`. -/
theorem isBinaryFloat_one_add_machineEps {p : ℕ} (hp : 1 ≤ p) :
    IsBinaryFloat p (1 + machineEps p) := by
  rcases hp.eq_or_lt with rfl | hp2
  · rw [show (1 : ℝ) + machineEps 1 = (2 : ℝ) ^ (1 : ℤ) by rw [machineEps_def]; norm_num]
    exact isBinaryFloat_zpow_two le_rfl 1
  · have hnat : ((2 ^ (p - 1) + 1 : ℤ)).natAbs = 2 ^ (p - 1) + 1 := by
      exact_mod_cast Int.natAbs_natCast (2 ^ (p - 1) + 1)
    refine Or.inr ⟨0, (2 ^ (p - 1) + 1 : ℤ), by omega, ?_, ?_⟩
    · rw [hnat]
      have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      have hge2 : 2 ≤ 2 ^ (p - 1) :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · rw [zero_add, ← machineEps_def]; push_cast
      rw [add_mul, one_mul, two_pow_pred_mul_machineEps hp]

/-- Exact IEEE-754 round-to-nearest ties-to-even (RN) projection onto the radix-2 precision-`p`
floating-point grid (ignoring overflow/underflow exponent bounds). -/
noncomputable def rnBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (roundEven (x / binadeUlp p x) : ℝ) * binadeUlp p x

theorem rnBinade_def (p : ℕ) (x : ℝ) :
    rnBinade p x = if x = 0 then 0 else (roundEven (x / binadeUlp p x) : ℝ) * binadeUlp p x := by
  rfl

@[simp, grind =] theorem rnBinade_zero (p : ℕ) : rnBinade p 0 = 0 := by simp [rnBinade_def]

/-- Evaluation of `rnBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem rnBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnBinade p x = (roundEven (x / binadeUlp p x) : ℝ) * binadeUlp p x := by simp [rnBinade_def, hx]

/-- `rnBinade` is an odd function: `rnBinade p (-x) = -rnBinade p x`. -/
@[simp, grind =] theorem rnBinade_neg (p : ℕ) (x : ℝ) : rnBinade p (-x) = -rnBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rnBinade_of_ne_zero p (neg_ne_zero.mpr hx), rnBinade_of_ne_zero p hx,
      binadeUlp_neg, neg_div, roundEven_neg, Int.cast_neg, neg_mul]

/-- Scaling equivariance under powers of two: `rnBinade p (x * 2 ^ k) = rnBinade p x * 2 ^ k`. -/
theorem rnBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnBinade p (x * (2 : ℝ) ^ k) = rnBinade p x * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [rnBinade_of_ne_zero p (mul_ne_zero hx hkpos.ne'), rnBinade_of_ne_zero p hx,
      binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne', mul_assoc]

private lemma rnBinade_pos_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 ^ (p - 1) : ℤ) ≤ roundEven (x / binadeUlp p x) ∧
      roundEven (x / binadeUlp p x) ≤ (2 ^ p : ℤ) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  have hlo_t : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ x / binadeUlp p x := by
    rw [le_div_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']; push_cast; rw [two_pow_pred_mul_zpow hp]
    simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
  have hhi_t : x / binadeUlp p x ≤ ((2 ^ p : ℤ) : ℝ) := by
    rw [div_le_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']; push_cast; rw [two_pow_mul_zpow]
    exact (by simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne' : _ < _).le
  exact ⟨by simpa only [roundEven_intCast] using roundEven_mono hlo_t,
    by simpa only [roundEven_intCast] using roundEven_mono hhi_t⟩

/-- For `1 ≤ p` and `0 < x`, `rnBinade p x` stays in the closed binade
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1)]`. -/
theorem rnBinade_mem_closed_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ rnBinade p x ∧
      rnBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  obtain ⟨hlo, hhi⟩ := rnBinade_pos_bounds hp hx
  rw [rnBinade_of_ne_zero p hx.ne']
  refine ⟨?_, ?_⟩
  · rw [← two_pow_pred_mul_zpow hp (binadeExponent x), ← binadeUlp_of_ne_zero p hx.ne']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu.le
  · rw [← two_pow_mul_zpow p (binadeExponent x), ← binadeUlp_of_ne_zero p hx.ne']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hu.le

private lemma isBinaryFloat_rnBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    IsBinaryFloat p (rnBinade p x) := by
  obtain ⟨hlo, hhi⟩ := rnBinade_pos_bounds hp hx
  set m : ℤ := roundEven (x / binadeUlp p x)
  have hm_nn : 0 ≤ m := le_trans (by positivity) hlo
  have hlo_nat : 2 ^ (p - 1) ≤ m.natAbs := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (2 ^ (p - 1) : ℤ) ≤ m.natAbs)
  have hhi_nat : m.natAbs ≤ 2 ^ p := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (m.natAbs : ℤ) ≤ 2 ^ p)
  rcases hhi_nat.eq_or_lt with heq | hlt
  · have hm_eq : m = (2 ^ p : ℤ) := by
      have : (m.natAbs : ℤ) = (2 ^ p : ℤ) := by exact_mod_cast heq
      omega
    have hval : rnBinade p x = (2 : ℝ) ^ (binadeExponent x + 1) := by
      rw [rnBinade_of_ne_zero p hx.ne']
      change (m : ℝ) * binadeUlp p x = _
      rw [hm_eq, binadeUlp_of_ne_zero p hx.ne']; push_cast; exact two_pow_mul_zpow p _
    rw [hval]; exact isBinaryFloat_zpow_two hp (binadeExponent x + 1)
  · refine Or.inr ⟨binadeExponent x, m, hlo_nat, hlt, ?_⟩
    rw [rnBinade_of_ne_zero p hx.ne']
    change (m : ℝ) * binadeUlp p x = _
    rw [binadeUlp_of_ne_zero p hx.ne']

/-- `rnBinade p x` always lies in the radix-2 precision-`p` floating-point grid for `1 ≤ p`. -/
theorem isBinaryFloat_rnBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnBinade p x) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simpa [rnBinade_neg] using (isBinaryFloat_rnBinade_pos hp (neg_pos.mpr hneg)).neg
  · simp
  · exact isBinaryFloat_rnBinade_pos hp hpos

/-- Every exact binary precision-`p` float is a fixed point of `rnBinade p` when `1 ≤ p`. -/
theorem rnBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : rnBinade p x = x := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hx_ne : (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≠ 0 := mul_ne_zero hm_ne hu_pos.ne'
    have hexp_eq : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hx_ne, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · rw [← two_pow_pred_mul_zpow hp e]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le
      · rw [← two_pow_mul_zpow p e]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos
    rw [rnBinade_of_ne_zero p hx_ne, binadeUlp_of_ne_zero p hx_ne, hexp_eq,
      mul_div_cancel_right₀ _ hu_pos.ne', roundEven_intCast]

/-- Fixed-point characterization for `1 ≤ p`: `rnBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem rnBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    rnBinade p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_rnBinade hp x, rnBinade_eq_self_of_isBinaryFloat hp⟩

/-- `rnBinade p` is idempotent for `1 ≤ p`. -/
theorem rnBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnBinade p (rnBinade p x) = rnBinade p x :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnBinade hp x)

/-- `rnBinade p 1 = 1` whenever `1 ≤ p`. -/
theorem rnBinade_one {p : ℕ} (hp : 1 ≤ p) : rnBinade p 1 = 1 :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_one hp)

/-- `rnBinade p (2 ^ k) = 2 ^ k` whenever `1 ≤ p`. -/
theorem rnBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    rnBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- Half-ULP rounding error bound: `|rnBinade p x - x| ≤ binadeUlp p x / 2` for all `p` and `x`. -/
theorem abs_rnBinade_sub_le_half_ulp (p : ℕ) (x : ℝ) :
    |rnBinade p x - x| ≤ binadeUlp p x / 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    rw [rnBinade_of_ne_zero p hx,
      show (roundEven (x / binadeUlp p x) : ℝ) * binadeUlp p x - x =
        ((roundEven (x / binadeUlp p x) : ℝ) - x / binadeUlp p x) * binadeUlp p x by
        field_simp [hu.ne'],
      abs_mul, abs_of_pos hu, show binadeUlp p x / 2 = 1 / 2 * binadeUlp p x by ring]
    exact mul_le_mul_of_nonneg_right (abs_roundEven_sub_le_half _) hu.le

/-- Bridge to `FloatingPoint.IsFloatRound`: `rnBinade p x` rounds `x` with unit roundoff
`unitRoundoff p = 2 ^ (-p)`. -/
theorem isFloatRound_rnBinade (p : ℕ) (x : ℝ) :
    IsFloatRound (unitRoundoff p) x (rnBinade p x) := by
  by_cases hx : x = 0
  · subst hx; rw [rnBinade_zero]; exact isFloatRound_self (unitRoundoff_pos p).le 0
  · rw [isFloatRound_iff]
    refine ⟨(rnBinade p x - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact le_trans (abs_rnBinade_sub_le_half_ulp p x) (half_binadeUlp_le_unitRoundoff_mul_abs p x)

private lemma rnBinade_mono_pos {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    rnBinade p x ≤ rnBinade p y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hexp_le : binadeExponent x ≤ binadeExponent y := by
    rw [binadeExponent_def, binadeExponent_def, abs_of_pos hx, abs_of_pos hy]
    exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)
  rcases hexp_le.eq_or_lt with heq | hlt
  · have hu_eq : binadeUlp p x = binadeUlp p y := by
      rw [binadeUlp_of_ne_zero p hx.ne', binadeUlp_of_ne_zero p hy.ne', heq]
    have hu : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    rw [rnBinade_of_ne_zero p hx.ne', rnBinade_of_ne_zero p hy.ne', hu_eq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast roundEven_mono (div_le_div_of_nonneg_right hxy hu.le)) hu.le
  · calc rnBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) := (rnBinade_mem_closed_binade hp hx).2
      _ ≤ (2 : ℝ) ^ binadeExponent y :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ ≤ rnBinade p y := (rnBinade_mem_closed_binade hp hy).1

/-- `rnBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnBinade p) := by
  intro x y hxy
  have hnn : ∀ {z : ℝ}, 0 < z → 0 ≤ rnBinade p z := fun hz ↦
    le_trans (by positivity) (rnBinade_mem_closed_binade hp hz).1
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hxle : rnBinade p x ≤ 0 := by
      have := hnn (neg_pos.mpr hxneg); rw [rnBinade_neg] at this; linarith
    rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · have := rnBinade_mono_pos hp (neg_pos.mpr hyneg) (neg_le_neg hxy)
      rw [rnBinade_neg, rnBinade_neg] at this; linarith
    · simpa using hxle
    · linarith [hnn hypos]
  · rcases hxy.eq_or_lt with rfl | hypos
    · exact le_rfl
    · rw [rnBinade_zero]; exact hnn hypos
  · exact rnBinade_mono_pos hp hxpos hxy

end RoundToNearest

/-! ### Absorption thresholds around `1` and `2 ^ k` -/

section Absorption

private lemma binadeUlp_one_add {p : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    binadeUlp p (1 + δ) = machineEps p := by
  have h1pos : 0 < 1 + δ := by linarith
  have hexp : binadeExponent (1 + δ) = 0 := by
    rw [binadeExponent_eq_iff h1pos.ne', abs_of_pos h1pos]; norm_num; constructor <;> linarith
  rw [binadeUlp_of_ne_zero p h1pos.ne', hexp, zero_add, machineEps_def]

/-- Absorption at `1` for `2 ≤ p` and `0 ≤ δ ≤ unitRoundoff p`: `rnBinade p (1 + δ) = 1`. -/
theorem rnBinade_one_add_eq_one_of_le {p : ℕ} (hp : 2 ≤ p) {δ : ℝ}
    (h0 : 0 ≤ δ) (hδ : δ ≤ unitRoundoff p) : rnBinade p (1 + δ) = 1 := by
  have hlt1 : δ < 1 := lt_of_le_of_lt (le_trans hδ (unitRoundoff_le_half (by omega))) (by norm_num)
  have h1pos : 0 < 1 + δ := by linarith
  have heps_pos : 0 < machineEps p := machineEps_pos p
  have hcast := int_two_pow_pred_mul_machineEps (by omega : 1 ≤ p)
  have hdiff_le : |(1 + δ) / machineEps p - ((2 ^ (p - 1) : ℤ) : ℝ)| ≤ 1 / 2 := by
    have hdiv : (1 + δ) / machineEps p - ((2 ^ (p - 1) : ℤ) : ℝ) = δ / machineEps p := by
      rw [add_div, show (1 : ℝ) / machineEps p = ((2 ^ (p - 1) : ℤ) : ℝ) by
        rw [div_eq_iff heps_pos.ne', hcast]]; ring
    rw [hdiv, abs_of_nonneg (div_nonneg h0 heps_pos.le), div_le_iff₀ heps_pos,
      machineEps_eq_two_mul_unitRoundoff]; linarith
  have heven : Even ((2 ^ (p - 1) : ℤ)) := by
    rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']; exact ⟨(2 ^ (p - 2) : ℤ), by ring⟩
  rw [rnBinade_of_ne_zero p h1pos.ne', binadeUlp_one_add h0 hlt1,
    roundEven_eq_of_even_of_abs_sub_le_half heven hdiff_le, hcast]

/-- Sharp threshold above `1` for `1 ≤ p` and `unitRoundoff p < δ`. -/
theorem one_add_machineEps_le_rnBinade_one_add_of_gt {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : unitRoundoff p < δ) : 1 + machineEps p ≤ rnBinade p (1 + δ) := by
  by_cases hlt1 : δ < 1
  · have h0 : 0 < δ := lt_trans (unitRoundoff_pos p) hδ
    have h1pos : 0 < 1 + δ := by linarith
    have heps_pos : 0 < machineEps p := machineEps_pos p
    have ht_gt : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2 < (1 + δ) / machineEps p := by
      rw [lt_div_iff₀ heps_pos, add_mul, int_two_pow_pred_mul_machineEps hp,
        machineEps_eq_two_mul_unitRoundoff]; linarith
    rw [rnBinade_of_ne_zero p h1pos.ne', binadeUlp_one_add h0.le hlt1]
    calc 1 + machineEps p = (((2 ^ (p - 1) : ℤ) + 1 : ℤ) : ℝ) * machineEps p := by
          push_cast; rw [add_mul, one_mul, two_pow_pred_mul_machineEps hp]
      _ ≤ (roundEven ((1 + δ) / machineEps p) : ℝ) * machineEps p := mul_le_mul_of_nonneg_right
          (by exact_mod_cast add_one_le_roundEven_of_add_half_lt ht_gt) heps_pos.le
  · calc 1 + machineEps p ≤ 2 := by linarith [machineEps_le_one hp]
      _ = rnBinade p ((2 : ℝ) ^ (1 : ℤ)) := by rw [rnBinade_zpow_two hp 1, zpow_one]
      _ ≤ rnBinade p (1 + δ) := by rw [zpow_one]; exact rnBinade_mono hp (by linarith)

/-- Strict increase above `1`: for `1 ≤ p` and `unitRoundoff p < δ`, `1 < rnBinade p (1 + δ)`. -/
theorem one_lt_rnBinade_one_add_of_gt {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : unitRoundoff p < δ) :
    1 < rnBinade p (1 + δ) :=
  lt_of_lt_of_le (by linarith [machineEps_pos p])
    (one_add_machineEps_le_rnBinade_one_add_of_gt hp hδ)

/-- Exact characterization of absorption at `1` for `2 ≤ p` and `0 ≤ δ`. -/
theorem rnBinade_one_add_eq_one_iff {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (h0 : 0 ≤ δ) :
    rnBinade p (1 + δ) = 1 ↔ δ ≤ unitRoundoff p :=
  ⟨fun h ↦ by
      by_contra hgt; push Not at hgt
      linarith [one_lt_rnBinade_one_add_of_gt (by omega) hgt],
    rnBinade_one_add_eq_one_of_le hp h0⟩

/-- Exact characterization of strict increase above `1` for `2 ≤ p` and `0 ≤ δ`:
`1 < rnBinade p (1 + δ) ↔ unitRoundoff p < δ`. -/
theorem one_lt_rnBinade_one_add_iff {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (h0 : 0 ≤ δ) :
    1 < rnBinade p (1 + δ) ↔ unitRoundoff p < δ :=
  ⟨fun h ↦ by
      by_contra hle; push Not at hle
      linarith [rnBinade_one_add_eq_one_of_le hp h0 hle],
    one_lt_rnBinade_one_add_of_gt (by omega)⟩

/-- Extremal characterization of unit roundoff: for `2 ≤ p`, `unitRoundoff p` is the greatest
nonnegative `δ` absorbed by `1` under `rnBinade p`. -/
theorem isGreatest_rnBinade_one_add_eq_one {p : ℕ} (hp : 2 ≤ p) :
    IsGreatest {δ : ℝ | 0 ≤ δ ∧ rnBinade p (1 + δ) = 1} (unitRoundoff p) :=
  ⟨⟨(unitRoundoff_pos p).le, rnBinade_one_add_eq_one_of_le hp (unitRoundoff_pos p).le le_rfl⟩,
    fun _ ⟨h0, hEq⟩ ↦ (rnBinade_one_add_eq_one_iff hp h0).mp hEq⟩

/-- Extremal characterization of machine epsilon: for `1 ≤ p`, `machineEps p` is the least positive
`ε` such that `1 + ε` is exact under `rnBinade p` (and hence `1 < rnBinade p (1 + ε)`). -/
theorem isLeast_rnBinade_one_add_eq_self {p : ℕ} (hp : 1 ≤ p) :
    IsLeast {ε : ℝ | 0 < ε ∧ rnBinade p (1 + ε) = 1 + ε} (machineEps p) := by
  refine ⟨⟨machineEps_pos p,
      rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_one_add_machineEps hp)⟩, ?_⟩
  rintro ε ⟨hεpos, hEq⟩
  by_cases hlt1 : ε < 1
  · have h1pos : 0 < 1 + ε := by linarith
    have heps_pos : 0 < machineEps p := machineEps_pos p
    rw [rnBinade_of_ne_zero p h1pos.ne', binadeUlp_one_add hεpos.le hlt1] at hEq
    set m : ℤ := roundEven ((1 + ε) / machineEps p)
    have hmle : (2 ^ (p - 1) : ℤ) + 1 ≤ m := by
      have hmlt : ((2 ^ (p - 1) : ℤ) : ℝ) < (m : ℝ) :=
        lt_of_mul_lt_mul_right (by rw [int_two_pow_pred_mul_machineEps hp, hEq]; linarith)
          heps_pos.le
      have : (2 ^ (p - 1) : ℤ) < m := by exact_mod_cast hmlt
      omega
    have hle : (((2 ^ (p - 1) : ℤ) + 1 : ℤ) : ℝ) * machineEps p ≤ 1 + ε := by
      rw [← hEq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmle) heps_pos.le
    push_cast at hle; rw [add_mul, one_mul, two_pow_pred_mul_machineEps hp] at hle; linarith
  · exact le_trans (machineEps_le_one hp) (by linarith)

/-- Extremal characterization of machine epsilon on the binary grid: for `1 ≤ p`, `machineEps p`
is the least positive `ε` such that `IsBinaryFloat p (1 + ε)`. -/
theorem isLeast_isBinaryFloat_one_add {p : ℕ} (hp : 1 ≤ p) :
    IsLeast {ε : ℝ | 0 < ε ∧ IsBinaryFloat p (1 + ε)} (machineEps p) := by
  have hset : {ε : ℝ | 0 < ε ∧ IsBinaryFloat p (1 + ε)} =
      {ε : ℝ | 0 < ε ∧ rnBinade p (1 + ε) = 1 + ε} := by ext ε; simp [rnBinade_eq_self_iff hp]
  rw [hset]; exact isLeast_rnBinade_one_add_eq_self hp

/-- Absorption around `2 ^ k` for `2 ≤ p`, `k : ℤ`, and `0 ≤ ε ≤ 2 ^ k * unitRoundoff p`. -/
theorem rnBinade_zpow_two_add_eq_self_of_le {p : ℕ} (hp : 2 ≤ p) (k : ℤ) {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε ≤ (2 : ℝ) ^ k * unitRoundoff p) :
    rnBinade p ((2 : ℝ) ^ k + ε) = (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [show (2 : ℝ) ^ k + ε = (1 + ε / (2 : ℝ) ^ k) * (2 : ℝ) ^ k by field_simp [hkpos.ne'],
    rnBinade_mul_zpow_two, rnBinade_one_add_eq_one_of_le hp (div_nonneg h0 hkpos.le)
      ((div_le_iff₀ hkpos).mpr (by rwa [mul_comm])), one_mul]

/-- Sharp step above `2 ^ k` for `1 ≤ p`, `k : ℤ`, and `2 ^ k * unitRoundoff p < ε`. -/
theorem zpow_two_add_mul_machineEps_le_rnBinade_of_gt {p : ℕ} (hp : 1 ≤ p) (k : ℤ) {ε : ℝ}
    (hε : (2 : ℝ) ^ k * unitRoundoff p < ε) :
    (2 : ℝ) ^ k + (2 : ℝ) ^ k * machineEps p ≤ rnBinade p ((2 : ℝ) ^ k + ε) := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [show (2 : ℝ) ^ k + ε = (1 + ε / (2 : ℝ) ^ k) * (2 : ℝ) ^ k by field_simp [hkpos.ne'],
    rnBinade_mul_zpow_two]
  have hle := one_add_machineEps_le_rnBinade_one_add_of_gt hp
    ((lt_div_iff₀ hkpos).mpr (by rwa [mul_comm]))
  calc (2 : ℝ) ^ k + (2 : ℝ) ^ k * machineEps p = (1 + machineEps p) * (2 : ℝ) ^ k := by ring
    _ ≤ rnBinade p (1 + ε / (2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hle hkpos.le

/-- Strict increase above `2 ^ k` for `1 ≤ p`, `k : ℤ`, and `2 ^ k * unitRoundoff p < ε`. -/
theorem zpow_two_lt_rnBinade_zpow_two_add_of_gt {p : ℕ} (hp : 1 ≤ p) (k : ℤ) {ε : ℝ}
    (hε : (2 : ℝ) ^ k * unitRoundoff p < ε) : (2 : ℝ) ^ k < rnBinade p ((2 : ℝ) ^ k + ε) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k * machineEps p := mul_pos (by positivity) (machineEps_pos p)
  linarith [zpow_two_add_mul_machineEps_le_rnBinade_of_gt hp k hε]

/-- **Binade absorption at any grid point**: if `x` is a precision-`p` binary float (`1 ≤ p`) in
`[2^k, 2^(k+1))` and `0 ≤ ε < 2^(k - p)` (strictly less than half the binade ULP), then
`rnBinade p (x + ε) = x`. -/
theorem rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp {p : ℕ} (hp : 1 ≤ p) (k : ℤ)
    {x ε : ℝ} (hx : IsBinaryFloat p x) (hlo : (2 : ℝ) ^ k ≤ x) (hhi : x < (2 : ℝ) ^ (k + 1))
    (hε0 : 0 ≤ ε) (hε : ε < (2 : ℝ) ^ (k - (p : ℤ))) :
    rnBinade p (x + ε) = x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hx_exp : binadeExponent x = k := by
    rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]; exact ⟨hlo, hhi⟩
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by positivity
  have hfix : rnBinade p x = x := rnBinade_eq_self_of_isBinaryFloat hp hx
  rw [rnBinade_of_ne_zero p hx_pos.ne', binadeUlp_of_ne_zero p hx_pos.ne', hx_exp] at hfix
  set m : ℤ := roundEven (x / (2 : ℝ) ^ (k + 1 - (p : ℤ)))
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ p := by
    have hmul : (m : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) <
        (2 : ℝ) ^ p * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
      rw [hfix, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((p : ℤ) + (k + 1 - (p : ℤ))) = k + 1 by ring]
      exact hhi
    exact lt_of_mul_lt_mul_right hmul hu_pos.le
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ p - 1 := by
    have : m < (2 ^ p : ℤ) := by exact_mod_cast hm_lt
    exact_mod_cast (show m ≤ (2 ^ p : ℤ) - 1 by omega)
  have hhalf_u : (2 : ℝ) ^ (k - (p : ℤ)) = (2 : ℝ) ^ (k + 1 - (p : ℤ)) / 2 := by
    rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_one]; ring
  have hxe_lt : x + ε < (2 : ℝ) ^ (k + 1) := by
    have htop : (2 : ℝ) ^ p * (2 : ℝ) ^ (k + 1 - (p : ℤ)) = (2 : ℝ) ^ (k + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have hxm : x ≤ ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
      rw [← hfix]; exact mul_le_mul_of_nonneg_right hm_le hu_pos.le
    linarith [hhalf_u, htop]
  have hxe_pos : 0 < x + ε := by linarith
  have hxe_exp : binadeExponent (x + ε) = k := by
    rw [binadeExponent_eq_iff hxe_pos.ne', abs_of_pos hxe_pos]; exact ⟨by linarith, hxe_lt⟩
  have hdiv : (x + ε) / (2 : ℝ) ^ (k + 1 - (p : ℤ)) - (m : ℝ) =
      ε / (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
    rw [add_div, ← hfix, mul_div_cancel_right₀ _ hu_pos.ne']; ring
  have hdist : |(x + ε) / (2 : ℝ) ^ (k + 1 - (p : ℤ)) - (m : ℝ)| < 1 / 2 := by
    rw [hdiv, abs_of_nonneg (div_nonneg hε0 hu_pos.le), div_lt_iff₀ hu_pos]; linarith [hhalf_u]
  rw [rnBinade_of_ne_zero p hxe_pos.ne', binadeUlp_of_ne_zero p hxe_pos.ne', hxe_exp,
    roundEven_eq_of_abs_sub_lt_half hdist, hfix]

end Absorption

/-! ### IEEE-754 binary64 constants, numerical bounds, and witnesses -/

section Binary64

/-- Significand precision `p = 53` of IEEE-754 binary64 (double precision). -/
def binary64Precision : ℕ := 53

theorem binary64Precision_def : binary64Precision = 53 := by rfl

/-- Unit roundoff `u = 2 ^ (-53)` of IEEE-754 binary64. -/
noncomputable def binary64UnitRoundoff : ℝ := unitRoundoff binary64Precision

theorem binary64UnitRoundoff_def : binary64UnitRoundoff = unitRoundoff 53 := by rfl

/-- Machine epsilon `ε_mach = 2 ^ (-52)` of IEEE-754 binary64. -/
noncomputable def binary64MachineEps : ℝ := machineEps binary64Precision

theorem binary64MachineEps_def : binary64MachineEps = machineEps 53 := by rfl

/-- Exact value `binary64UnitRoundoff = 2 ^ (-53)`. -/
theorem binary64UnitRoundoff_eq : binary64UnitRoundoff = (2 : ℝ) ^ (-53 : ℤ) := by
  rw [binary64UnitRoundoff_def, unitRoundoff_def]; norm_num

/-- Exact value `binary64MachineEps = 2 ^ (-52)`. -/
theorem binary64MachineEps_eq : binary64MachineEps = (2 : ℝ) ^ (-52 : ℤ) := by
  rw [binary64MachineEps_def, machineEps_def]; norm_num

/-- `binary64MachineEps = 2 * binary64UnitRoundoff`. -/
theorem binary64MachineEps_eq_two_mul : binary64MachineEps = 2 * binary64UnitRoundoff :=
  machineEps_eq_two_mul_unitRoundoff 53

/-- Tight decimal enclosure `1.11 * 10 ^ (-16) < binary64UnitRoundoff < 1.12 * 10 ^ (-16)`. -/
theorem binary64UnitRoundoff_bounds :
    (1.11 : ℝ) * 10 ^ (-16 : ℤ) < binary64UnitRoundoff ∧
      binary64UnitRoundoff < (1.12 : ℝ) * 10 ^ (-16 : ℤ) := by
  rw [binary64UnitRoundoff_eq]; norm_num

/-- Order-of-magnitude enclosure `(10 ^ (-8)) ^ 2 < binary64UnitRoundoff < 10 ^ (-8)`. -/
theorem binary64UnitRoundoff_between_ten_pow :
    ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 < binary64UnitRoundoff ∧
      binary64UnitRoundoff < (10 : ℝ) ^ (-8 : ℤ) := by
  rw [binary64UnitRoundoff_eq]; norm_num

/-- Concrete IEEE-754 binary64 absorption witness: `rnBinade 53 (1 + 10 ^ (-16)) = 1`. -/
theorem rnBinade_binary64_one_add_ten_pow_neg_sixteen :
    rnBinade 53 (1 + (10 : ℝ) ^ (-16 : ℤ)) = 1 := by
  refine rnBinade_one_add_eq_one_of_le (by omega) (by positivity) ?_
  have h := binary64UnitRoundoff_bounds.1; rw [binary64UnitRoundoff_def] at h
  exact le_trans (by norm_num : (10 : ℝ) ^ (-16 : ℤ) ≤ (1.11 : ℝ) * 10 ^ (-16 : ℤ)) h.le

/-- Concrete IEEE-754 binary64 non-absorption witness: `1 < rnBinade 53 (1 + 10 ^ (-8))`. -/
theorem one_lt_rnBinade_binary64_one_add_ten_pow_neg_eight :
    1 < rnBinade 53 (1 + (10 : ℝ) ^ (-8 : ℤ)) :=
  one_lt_rnBinade_one_add_of_gt (by omega)
    (by simpa [binary64UnitRoundoff_def] using binary64UnitRoundoff_between_ten_pow.2)

/-- Non-vacuity witness: `1 + 2 ^ (-52)` is a nontrivial IEEE-754 binary64 float. -/
theorem exists_isBinaryFloat : ∃ x : ℝ, x ≠ 0 ∧ x ≠ 1 ∧ IsBinaryFloat 53 x := by
  refine ⟨1 + binary64MachineEps, ?_, ?_, isBinaryFloat_one_add_machineEps (by omega)⟩
  · rw [binary64MachineEps_def]; linarith [machineEps_pos 53]
  · rw [binary64MachineEps_def]; linarith [machineEps_pos 53]

/-- Non-tautology witness: `1 + 2 ^ (-53)` is not an IEEE-754 binary64 float. -/
theorem exists_not_isBinaryFloat : ∃ x : ℝ, ¬ IsBinaryFloat 53 x := by
  refine ⟨1 + binary64UnitRoundoff, fun h ↦ ?_⟩
  have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega) h
  have habs : rnBinade 53 (1 + binary64UnitRoundoff) = 1 :=
    rnBinade_one_add_eq_one_of_le (by omega) (unitRoundoff_pos 53).le le_rfl
  rw [binary64UnitRoundoff_def] at hfix habs; linarith [unitRoundoff_pos 53]

end Binary64

end FloatingPoint
