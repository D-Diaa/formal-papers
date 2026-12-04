module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

/-!
# Ties-to-Odd Rounding and Continuous/Discrete Stochastic Rounding

This module complements `PaperLib.NumericalAnalysis.FloatingPoint.Binade` with ties-to-odd
nearest-integer rounding, exact dyadic-grid and Lebesgue-integral unbiasedness of both ties-to-even
(`roundEven`) and ties-to-odd (`roundOdd`) rounding, continuous integer and binade stochastic
rounding (`stochRoundInt`, `srBinade`), and exact $N$-bit discrete stochastic round-up
probabilities on $[0, 1]$.

## Main declarations

- `FloatingPoint.roundOdd`, `FloatingPoint.roundOdd_neg`, `FloatingPoint.roundOdd_mono`,
  `FloatingPoint.abs_roundOdd_sub_le_half`, `FloatingPoint.roundOdd_nearest`,
  `FloatingPoint.roundOdd_add_half_of_odd`, `FloatingPoint.roundOdd_add_half_of_even`,
  `FloatingPoint.roundEven_add_half_of_odd`, `FloatingPoint.roundEven_add_roundOdd_add_half`,
  `FloatingPoint.roundEven_mem_Icc_zero_two_pow`, `FloatingPoint.roundOdd_mem_Icc_zero_two_pow`.
- `FloatingPoint.sum_roundEven_dyadic`, `FloatingPoint.sum_roundOdd_dyadic`,
  `FloatingPoint.sum_roundEven_dyadic_zero_one`, `FloatingPoint.sum_roundEven_dyadic_zero_one_ne`,
  `FloatingPoint.sum_roundOdd_dyadic_zero_one`, `FloatingPoint.sum_roundOdd_dyadic_zero_one_ne`,
  `FloatingPoint.integral_Icc_roundEven_scale`, `FloatingPoint.integral_Icc_roundOdd_scale`.
- `FloatingPoint.stochRoundInt`, `FloatingPoint.stochRoundInt_eq_floor_add`,
  `FloatingPoint.stochRoundInt_intCast`, `FloatingPoint.abs_stochRoundInt_sub_le_one`,
  `FloatingPoint.integral_Icc_indicator_add_ge_one`, `FloatingPoint.integral_Icc_stochRoundInt`.
- `FloatingPoint.srBinade`, `FloatingPoint.srBinade_mul_zpow_two`,
  `FloatingPoint.isBinaryFloat_srBinade`, `FloatingPoint.srBinade_eq_self_of_isBinaryFloat`,
  `FloatingPoint.abs_srBinade_sub_le_ulp`, `FloatingPoint.integral_Icc_srBinade`.
- `FloatingPoint.sum_srff_indicator_eq_floor`, `FloatingPoint.sum_srf_indicator_eq_floor`.
-/

public section

namespace FloatingPoint

/-! ### Round-to-nearest integer (ties to odd) and midpoint pairing -/

section RoundOdd

/-- Round a real number `t` to the nearest integer, breaking exact half-integer ties
`t = n + 1 / 2` toward the odd integer. -/
noncomputable def roundOdd (t : ℝ) : ℤ :=
  if Int.fract t < 1 / 2 then ⌊t⌋
  else if 1 / 2 < Int.fract t then ⌊t⌋ + 1
  else if ⌊t⌋ % 2 = 1 then ⌊t⌋ else ⌊t⌋ + 1

theorem roundOdd_def (t : ℝ) :
    roundOdd t =
      if Int.fract t < 1 / 2 then ⌊t⌋
      else if 1 / 2 < Int.fract t then ⌊t⌋ + 1
      else if ⌊t⌋ % 2 = 1 then ⌊t⌋ else ⌊t⌋ + 1 := by rfl

@[simp, grind =] theorem roundOdd_intCast (n : ℤ) : roundOdd (n : ℝ) = n := by
  rw [roundOdd_def, Int.fract_intCast]; simp

@[simp, grind =] theorem roundOdd_natCast (n : ℕ) : roundOdd (n : ℝ) = (n : ℤ) := by
  simpa using roundOdd_intCast (n : ℤ)

@[simp, grind =] theorem roundOdd_zero : roundOdd 0 = 0 := by simpa using roundOdd_intCast 0

@[simp, grind =] theorem roundOdd_one : roundOdd 1 = 1 := by simpa using roundOdd_intCast 1

private lemma floor_le_roundOdd_and_le_floor_add_one (t : ℝ) :
    ⌊t⌋ ≤ roundOdd t ∧ roundOdd t ≤ ⌊t⌋ + 1 := by rw [roundOdd_def]; split_ifs <;> omega

/-- Exact odd symmetry of ties-to-odd rounding: `roundOdd (-t) = -roundOdd t`. -/
@[simp, grind =] theorem roundOdd_neg (t : ℝ) : roundOdd (-t) = -roundOdd t := by
  by_cases hf0 : Int.fract t = 0
  · have ht : t = (⌊t⌋ : ℝ) := by linarith [Int.floor_add_fract t]
    conv_lhs => rw [ht, ← Int.cast_neg]
    conv_rhs => rw [ht]
    rw [roundOdd_intCast, roundOdd_intCast]
  · have hfpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hf0)
    have hflt : Int.fract t < 1 := Int.fract_lt_one t
    have hfl : ⌊-t⌋ = -⌊t⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [Int.floor_add_fract t]
    have hfr : Int.fract (-t) = 1 - Int.fract t := by
      rw [Int.fract, hfl]; push_cast; linarith [Int.floor_add_fract t]
    rw [roundOdd_def, roundOdd_def, hfl, hfr]
    split_ifs <;> first | omega | linarith

/-- `roundOdd` is monotone on `ℝ`. -/
theorem roundOdd_mono : Monotone roundOdd := by
  intro s t hst
  rcases (Int.floor_mono hst).eq_or_lt with heq | hlt
  · have hfr : Int.fract s ≤ Int.fract t := by rw [Int.fract, Int.fract, heq]; linarith
    rw [roundOdd_def, roundOdd_def, heq]; split_ifs <;> first | omega | linarith
  · linarith [(floor_le_roundOdd_and_le_floor_add_one s).2,
      (floor_le_roundOdd_and_le_floor_add_one t).1]

/-- Distance bound for `roundOdd`: `|roundOdd t - t| ≤ 1 / 2` for every real `t`. -/
theorem abs_roundOdd_sub_le_half (t : ℝ) : |(roundOdd t : ℝ) - t| ≤ 1 / 2 := by
  have hadd := Int.floor_add_fract t
  have hfn := Int.fract_nonneg t
  have hfl := Int.fract_lt_one t
  rw [roundOdd_def]
  split_ifs <;> · push_cast; rw [abs_le]; constructor <;> linarith

/-- `roundOdd t` is a nearest integer to `t`: `|t - roundOdd t| ≤ |t - z|` for every `z : ℤ`. -/
theorem roundOdd_nearest (t : ℝ) (z : ℤ) : |t - (roundOdd t : ℝ)| ≤ |t - (z : ℝ)| := by
  by_cases hz : z = roundOdd t
  · subst hz; exact le_rfl
  · have hhalf : |t - (roundOdd t : ℝ)| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_roundOdd_sub_le_half t
    have hdiff : (1 : ℝ) ≤ |(z : ℝ) - (roundOdd t : ℝ)| := by
      have h1 : ((1 : ℤ) : ℝ) ≤ (|z - roundOdd t| : ℝ) := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hz)
      simpa [Int.cast_abs] using h1
    have htri : |(z : ℝ) - (roundOdd t : ℝ)| ≤ |t - (z : ℝ)| + |t - (roundOdd t : ℝ)| := by
      rw [show (z : ℝ) - (roundOdd t : ℝ) = (t - (roundOdd t : ℝ)) - (t - (z : ℝ)) by ring,
        add_comm]
      exact abs_sub _ _
    linarith

/-- If `|t - n| < 1 / 2`, then `roundOdd t = n`. -/
theorem roundOdd_eq_of_abs_sub_lt_half {t : ℝ} {n : ℤ} (h : |t - (n : ℝ)| < 1 / 2) :
    roundOdd t = n := by
  rw [abs_lt] at h
  by_cases hge : (n : ℝ) ≤ t
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
    have hfr : Int.fract t < 1 / 2 := by rw [Int.fract, hfl]; linarith
    rw [roundOdd_def, ite_eq_left hfr, hfl]
  · have hfl : ⌊t⌋ = n - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : 1 / 2 < Int.fract t := by rw [Int.fract, hfl]; push_cast; linarith
    rw [roundOdd_def, ite_eq_right (by linarith), ite_eq_left hfr, hfl]; omega

private lemma floor_and_fract_add_half (n : ℤ) :
    ⌊(n : ℝ) + 1 / 2⌋ = n ∧ Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by
  have hfl : ⌊(n : ℝ) + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨hfl, by rw [Int.fract, hfl]; ring⟩

/-- At an exact half-integer `n + 1 / 2` with `n` odd, `roundOdd (n + 1 / 2) = n`. -/
theorem roundOdd_add_half_of_odd {n : ℤ} (hn : Odd n) : roundOdd ((n : ℝ) + 1 / 2) = n := by
  obtain ⟨hfl, hfr⟩ := floor_and_fract_add_half n
  rw [roundOdd_def, hfr, hfl]; simp [Int.odd_iff.mp hn]

/-- At an exact half-integer `n + 1 / 2` with `n` even, `roundOdd (n + 1 / 2) = n + 1`. -/
theorem roundOdd_add_half_of_even {n : ℤ} (hn : Even n) : roundOdd ((n : ℝ) + 1 / 2) = n + 1 := by
  obtain ⟨hfl, hfr⟩ := floor_and_fract_add_half n
  rw [roundOdd_def, hfr, hfl]; simp [Int.even_iff.mp hn]

/-- At an exact half-integer `n + 1 / 2` with `n` odd, `roundEven (n + 1 / 2) = n + 1`. -/
theorem roundEven_add_half_of_odd {n : ℤ} (hn : Odd n) : roundEven ((n : ℝ) + 1 / 2) = n + 1 := by
  obtain ⟨hfl, hfr⟩ := floor_and_fract_add_half n
  rw [roundEven_def, hfr, hfl]; simp [Int.odd_iff.mp hn]

/-- If `n` is odd and `|t - n| ≤ 1 / 2`, then `roundOdd t = n`. -/
theorem roundOdd_eq_of_odd_of_abs_sub_le_half {t : ℝ} {n : ℤ} (hn : Odd n)
    (h : |t - (n : ℝ)| ≤ 1 / 2) : roundOdd t = n := by
  rcases h.eq_or_lt with heq | hlt
  · rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
    · rw [show t = (n : ℝ) + 1 / 2 by linarith, roundOdd_add_half_of_odd hn]
    · have hres := roundOdd_add_half_of_odd (odd_neg.mpr hn)
      rw [show ((-n : ℤ) : ℝ) + 1 / 2 = -t by push_cast; linarith, roundOdd_neg] at hres; omega
  · exact roundOdd_eq_of_abs_sub_lt_half hlt

/-- Exact midpoint pairing: at every half-integer `n + 1 / 2`, `roundEven` and `roundOdd` sum to
`2 * n + 1`, so their average equals `n + 1 / 2` with zero bias. -/
theorem roundEven_add_roundOdd_add_half (n : ℤ) :
    roundEven ((n : ℝ) + 1 / 2) + roundOdd ((n : ℝ) + 1 / 2) = 2 * n + 1 := by
  rcases Int.even_or_odd n with hn | hn
  · rw [roundEven_add_half_of_even hn, roundOdd_add_half_of_even hn]; ring
  · rw [roundEven_add_half_of_odd hn, roundOdd_add_half_of_odd hn]; ring

/-- Whenever `0 ≤ t ≤ 2 ^ N`, `roundEven t` lies in the integer range `[0, 2 ^ N]`. -/
theorem roundEven_mem_Icc_zero_two_pow {N : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ (2 : ℝ) ^ N) :
    0 ≤ roundEven t ∧ roundEven t ≤ (2 ^ N : ℤ) := by
  refine ⟨by simpa only [roundEven_zero] using roundEven_mono h0, ?_⟩
  have hcast : t ≤ ((2 ^ N : ℤ) : ℝ) := by simpa using h1
  simpa only [roundEven_intCast] using roundEven_mono hcast

/-- Whenever `0 ≤ t ≤ 2 ^ N`, `roundOdd t` lies in the integer range `[0, 2 ^ N]`. -/
theorem roundOdd_mem_Icc_zero_two_pow {N : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ (2 : ℝ) ^ N) :
    0 ≤ roundOdd t ∧ roundOdd t ≤ (2 ^ N : ℤ) := by
  refine ⟨by simpa only [roundOdd_zero] using roundOdd_mono h0, ?_⟩
  have hcast : t ≤ ((2 ^ N : ℤ) : ℝ) := by simpa using h1
  simpa only [roundOdd_intCast] using roundOdd_mono hcast

end RoundOdd

/-! ### Dyadic and Lebesgue unbiasedness of `roundEven` and `roundOdd` -/

section DyadicUnbiased

private lemma floor_and_fract_add_two_mul_int (s : ℝ) (K : ℤ) :
    ⌊s + ((2 * K : ℤ) : ℝ)⌋ = ⌊s⌋ + 2 * K ∧
      Int.fract (s + ((2 * K : ℤ) : ℝ)) = Int.fract s := by
  have hfl : ⌊s + ((2 * K : ℤ) : ℝ)⌋ = ⌊s⌋ + 2 * K :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith [Int.floor_le s],
      by push_cast; linarith [Int.lt_floor_add_one s]⟩
  exact ⟨hfl, by rw [Int.fract, Int.fract, hfl]; push_cast; ring⟩

private lemma roundEven_reflect_two_pow {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    roundEven ((2 : ℝ) ^ N - t) + roundEven t = (2 ^ N : ℤ) := by
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  set K : ℤ := (2 ^ (N - 1) : ℤ)
  have h2K : (2 : ℝ) ^ N = ((2 * K : ℤ) : ℝ) := by dsimp only [K]; exact_mod_cast hpow
  obtain ⟨hfl, hfr⟩ := floor_and_fract_add_two_mul_int (-t) K
  have hshift : roundEven (-t + ((2 * K : ℤ) : ℝ)) = roundEven (-t) + 2 * K := by
    rw [roundEven_def, roundEven_def, hfl, hfr]; split_ifs <;> omega
  have h2K_int : (2 ^ N : ℤ) = 2 * K := by dsimp only [K]; exact_mod_cast hpow
  rw [h2K, show ((2 * K : ℤ) : ℝ) - t = -t + ((2 * K : ℤ) : ℝ) by ring, hshift, roundEven_neg,
    h2K_int]
  omega

private lemma roundOdd_reflect_two_pow {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    roundOdd ((2 : ℝ) ^ N - t) + roundOdd t = (2 ^ N : ℤ) := by
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  set K : ℤ := (2 ^ (N - 1) : ℤ)
  have h2K : (2 : ℝ) ^ N = ((2 * K : ℤ) : ℝ) := by dsimp only [K]; exact_mod_cast hpow
  obtain ⟨hfl, hfr⟩ := floor_and_fract_add_two_mul_int (-t) K
  have hshift : roundOdd (-t + ((2 * K : ℤ) : ℝ)) = roundOdd (-t) + 2 * K := by
    rw [roundOdd_def, roundOdd_def, hfl, hfr]; split_ifs <;> omega
  have h2K_int : (2 ^ N : ℤ) = 2 * K := by dsimp only [K]; exact_mod_cast hpow
  rw [h2K, show ((2 * K : ℤ) : ℝ) - t = -t + ((2 * K : ℤ) : ℝ) by ring, hshift, roundOdd_neg,
    h2K_int]
  omega

private lemma sum_dyadic_of_reflect {r : ℝ → ℤ} (hr0 : r 0 = 0) {N : ℕ}
    (hrefl : ∀ t : ℝ, r ((2 : ℝ) ^ N - t) + r t = (2 ^ N : ℤ)) (D : ℕ) :
    (2 : ℝ) ^ (-(D : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ D),
        (r ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) =
      (1 - (2 : ℝ) ^ (-(D : ℤ))) / 2 := by
  set g : ℕ → ℝ := fun i ↦
    (r ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  set M : ℕ := 2 ^ D - 1
  have hM : 2 ^ D = M + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hsplit : ∑ i ∈ Finset.range (2 ^ D), g i = ∑ j ∈ Finset.range M, g (j + 1) := by
    rw [hM, Finset.sum_range_succ', show g 0 = 0 by simp [g, hr0], add_zero]
  set S : ℝ := ∑ j ∈ Finset.range M, g (j + 1)
  have href_sum : ∑ j ∈ Finset.range M, g (M - 1 - j + 1) = S :=
    Finset.sum_range_reflect (fun j ↦ g (j + 1)) M
  have hpair : ∀ j ∈ Finset.range M, g (M - 1 - j + 1) + g (j + 1) = 1 := by
    intro j hj
    have hjlt : j < M := Finset.mem_range.mp hj
    have hidx : (M - 1 - j + 1) + (j + 1) = 2 ^ D := by omega
    have hidx_cast : ((M - 1 - j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ D - ((j + 1 : ℕ) : ℝ) := by
      have hcast : ((M - 1 - j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ D := by
        exact_mod_cast hidx
      linarith
    have hscale : (2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * (2 : ℝ) ^ D = (2 : ℝ) ^ N := by
      rw [← zpow_natCast, ← zpow_add₀ h2ne, show (N : ℤ) - (D : ℤ) + (D : ℤ) = (N : ℤ) by ring,
        zpow_natCast]
    have harg : (2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * ((M - 1 - j + 1 : ℕ) : ℝ) =
        (2 : ℝ) ^ N - (2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * ((j + 1 : ℕ) : ℝ) := by
      rw [hidx_cast, mul_sub, hscale]
    have hr_pair : (r ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * ((M - 1 - j + 1 : ℕ) : ℝ)) : ℝ) +
        (r ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * ((j + 1 : ℕ) : ℝ)) : ℝ) = (2 : ℝ) ^ N := by
      rw [harg]
      exact_mod_cast hrefl ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * ((j + 1 : ℕ) : ℝ))
    dsimp only [g]
    rw [← add_mul, hr_pair, ← zpow_natCast, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero]
  have h2S : S + S = (2 : ℝ) ^ D - 1 := by
    calc S + S = (∑ j ∈ Finset.range M, g (M - 1 - j + 1)) + ∑ j ∈ Finset.range M, g (j + 1) := by
          rw [href_sum]
      _ = ∑ j ∈ Finset.range M, (g (M - 1 - j + 1) + g (j + 1)) := Finset.sum_add_distrib.symm
      _ = ∑ _j ∈ Finset.range M, (1 : ℝ) := Finset.sum_congr rfl hpair
      _ = (M : ℝ) := by simp
      _ = (2 : ℝ) ^ D - 1 := by
          have hM_cast : (2 : ℝ) ^ D = (M : ℝ) + 1 := by exact_mod_cast hM
          linarith
  have hS : S = ((2 : ℝ) ^ D - 1) / 2 := by linarith
  have hzpowD : (2 : ℝ) ^ (-(D : ℤ)) * (2 : ℝ) ^ D = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
  change (2 : ℝ) ^ (-(D : ℤ)) * ∑ i ∈ Finset.range (2 ^ D), g i = _
  rw [hsplit, hS]
  calc (2 : ℝ) ^ (-(D : ℤ)) * (((2 : ℝ) ^ D - 1) / 2)
      = ((2 : ℝ) ^ (-(D : ℤ)) * (2 : ℝ) ^ D - (2 : ℝ) ^ (-(D : ℤ))) / 2 := by ring
    _ = (1 - (2 : ℝ) ^ (-(D : ℤ))) / 2 := by rw [hzpowD]

/-- Exact dyadic-grid unbiasedness of `roundEven`: for `1 ≤ N` and any `D : ℕ`, the uniform
average of `roundEven (2 ^ (N - D) * i) * 2 ^ (-N)` over `0 ≤ i < 2 ^ D` equals
`(1 - 2 ^ (-D)) / 2` (matching the exact unrounded grid average). -/
theorem sum_roundEven_dyadic {N : ℕ} (hN : 1 ≤ N) (D : ℕ) :
    (2 : ℝ) ^ (-(D : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ D),
        (roundEven ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) =
      (1 - (2 : ℝ) ^ (-(D : ℤ))) / 2 :=
  sum_dyadic_of_reflect roundEven_zero (roundEven_reflect_two_pow hN) D

/-- Exact dyadic-grid unbiasedness of `roundOdd`: for `1 ≤ N` and any `D : ℕ`, the uniform
average of `roundOdd (2 ^ (N - D) * i) * 2 ^ (-N)` over `0 ≤ i < 2 ^ D` equals
`(1 - 2 ^ (-D)) / 2`. -/
theorem sum_roundOdd_dyadic {N : ℕ} (hN : 1 ≤ N) (D : ℕ) :
    (2 : ℝ) ^ (-(D : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ D),
        (roundOdd ((2 : ℝ) ^ ((N : ℤ) - (D : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) =
      (1 - (2 : ℝ) ^ (-(D : ℤ))) / 2 :=
  sum_dyadic_of_reflect roundOdd_zero (roundOdd_reflect_two_pow hN) D

/-- Evaluation at `N = 0, D = 1`: the dyadic `roundEven` average equals `0` because `0 + 1 / 2`
ties to the even integer `0`. -/
theorem sum_roundEven_dyadic_zero_one :
    (2 : ℝ) ^ (-(1 : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ 1),
        (roundEven ((2 : ℝ) ^ ((0 : ℤ) - (1 : ℤ)) * (i : ℝ)) : ℝ) *
          (2 : ℝ) ^ (-(0 : ℤ)) = 0 := by
  have hhalf : roundEven (1 / 2 : ℝ) = 0 := by
    simpa using roundEven_add_half_of_even (⟨0, rfl⟩ : Even (0 : ℤ))
  rw [show 2 ^ 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [hhalf]

/-- Sharpness witness for `1 ≤ N` in `sum_roundEven_dyadic`: at `N = 0, D = 1`, the dyadic average
equals `0`, which differs from `(1 - 2 ^ (-1)) / 2 = 1 / 4`. -/
theorem sum_roundEven_dyadic_zero_one_ne :
    (2 : ℝ) ^ (-(1 : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ 1),
        (roundEven ((2 : ℝ) ^ ((0 : ℤ) - (1 : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(0 : ℤ)) ≠
      (1 - (2 : ℝ) ^ (-(1 : ℤ))) / 2 := by
  rw [sum_roundEven_dyadic_zero_one]; norm_num

/-- Evaluation at `N = 0, D = 1`: the dyadic `roundOdd` average equals `1 / 2` because `0 + 1 / 2`
ties to the odd integer `1`. -/
theorem sum_roundOdd_dyadic_zero_one :
    (2 : ℝ) ^ (-(1 : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ 1),
        (roundOdd ((2 : ℝ) ^ ((0 : ℤ) - (1 : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(0 : ℤ)) =
      1 / 2 := by
  have hhalf : roundOdd (1 / 2 : ℝ) = 1 := by
    simpa using roundOdd_add_half_of_even (⟨0, rfl⟩ : Even (0 : ℤ))
  rw [show 2 ^ 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [hhalf]

/-- Sharpness witness for `1 ≤ N` in `sum_roundOdd_dyadic`: at `N = 0, D = 1`, the dyadic average
equals `1 / 2`, which differs from `(1 - 2 ^ (-1)) / 2 = 1 / 4`. -/
theorem sum_roundOdd_dyadic_zero_one_ne :
    (2 : ℝ) ^ (-(1 : ℤ)) *
      ∑ i ∈ Finset.range (2 ^ 1),
        (roundOdd ((2 : ℝ) ^ ((0 : ℤ) - (1 : ℤ)) * (i : ℝ)) : ℝ) * (2 : ℝ) ^ (-(0 : ℤ)) ≠
      (1 - (2 : ℝ) ^ (-(1 : ℤ))) / 2 := by
  rw [sum_roundOdd_dyadic_zero_one]; norm_num

private lemma integral_Icc_scale_of_mono_reflect {r : ℝ → ℤ} (hmono : Monotone r)
    (hr_lt : ∀ {t : ℝ} {n : ℤ}, |t - (n : ℝ)| < 1 / 2 → r t = n)
    (hrefl : ∀ {N : ℕ}, 1 ≤ N → ∀ t : ℝ, r ((2 : ℝ) ^ N - t) + r t = (2 ^ N : ℤ)) (N : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (r (x * (2 : ℝ) ^ N) : ℝ) * (2 : ℝ) ^ (-(N : ℤ))) = 1 / 2 := by
  set g : ℝ → ℝ := fun x ↦ (r (x * (2 : ℝ) ^ N) : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
  have hg_mono : Monotone g := fun a b hab ↦
    mul_le_mul_of_nonneg_right
      (Int.cast_mono (hmono (mul_le_mul_of_nonneg_right hab (by positivity)))) (by positivity)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      hg_mono.intervalIntegrable hg_mono.intervalIntegrable]
    have hleft : (∫ x in (0 : ℝ)..(1 / 2), g x) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : Set.EqOn g (fun _ ↦ (0 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 2)) := by
        intro x hx
        have hr0 : r x = 0 :=
          hr_lt (n := 0) (by rw [Int.cast_zero, sub_zero, abs_lt]; exact ⟨by linarith [hx.1], hx.2⟩)
        simp [g, hr0]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
      simp
    have hright : (∫ x in (1 / 2 : ℝ)..1, g x) = 1 / 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : Set.EqOn g (fun _ ↦ (1 : ℝ)) (Set.Ioo (1 / 2 : ℝ) 1) := by
        intro x hx
        have hr1 : r x = 1 :=
          hr_lt (n := 1) (by rw [Int.cast_one, abs_lt]; constructor <;> linarith [hx.1, hx.2])
        simp [g, hr1]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      simp [intervalIntegral.integral_const]; norm_num
    linarith
  · have hanti : Antitone (fun x ↦ g (1 - x)) := fun a b hab ↦ hg_mono (by linarith)
    have href_int : (∫ x in (0 : ℝ)..1, g (1 - x)) = ∫ x in (0 : ℝ)..1, g x := by simp
    have hpt : ∀ x : ℝ, g (1 - x) + g x = 1 := by
      intro x
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hr_sum : (r ((2 : ℝ) ^ N - x * (2 : ℝ) ^ N) : ℝ) + (r (x * (2 : ℝ) ^ N) : ℝ) =
          (2 : ℝ) ^ N := by exact_mod_cast hrefl hN (x * (2 : ℝ) ^ N)
      dsimp only [g]
      rw [show (1 - x) * (2 : ℝ) ^ N = (2 : ℝ) ^ N - x * (2 : ℝ) ^ N by ring, ← add_mul, hr_sum,
        ← zpow_natCast, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero]
    have h2 : (∫ x in (0 : ℝ)..1, g (1 - x)) + (∫ x in (0 : ℝ)..1, g x) = 1 := by
      rw [← intervalIntegral.integral_add hanti.intervalIntegrable hg_mono.intervalIntegrable]
      simp_rw [hpt]
      simp [intervalIntegral.integral_const]
    linarith

/-- Lebesgue-integral unbiasedness of scaled `roundEven` on `[0, 1]` for every `N : ℕ`
(including `N = 0`, since the single tie point `1 / 2` has Lebesgue measure zero). -/
theorem integral_Icc_roundEven_scale (N : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (roundEven (x * (2 : ℝ) ^ N) : ℝ) * (2 : ℝ) ^ (-(N : ℤ))) =
      1 / 2 :=
  integral_Icc_scale_of_mono_reflect roundEven_mono roundEven_eq_of_abs_sub_lt_half
    roundEven_reflect_two_pow N

/-- Lebesgue-integral unbiasedness of scaled `roundOdd` on `[0, 1]` for every `N : ℕ`. -/
theorem integral_Icc_roundOdd_scale (N : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (roundOdd (x * (2 : ℝ) ^ N) : ℝ) * (2 : ℝ) ^ (-(N : ℤ))) =
      1 / 2 :=
  integral_Icc_scale_of_mono_reflect roundOdd_mono roundOdd_eq_of_abs_sub_lt_half
    roundOdd_reflect_two_pow N

end DyadicUnbiased

/-! ### Continuous and discrete stochastic rounding -/

section StochasticRounding

/-- Continuous stochastic integer rounding: rounds `σ` down to `⌊σ⌋` unless `Int.fract σ + u ≥ 1`,
in which case it rounds up to `⌊σ⌋ + 1`. -/
noncomputable def stochRoundInt (σ u : ℝ) : ℤ :=
  ⌊σ⌋ + if (1 : ℝ) ≤ Int.fract σ + u then 1 else 0

theorem stochRoundInt_def (σ u : ℝ) :
    stochRoundInt σ u = ⌊σ⌋ + if (1 : ℝ) ≤ Int.fract σ + u then 1 else 0 := by rfl

@[simp, grind =] theorem stochRoundInt_zero_right (σ : ℝ) : stochRoundInt σ 0 = ⌊σ⌋ := by
  rw [stochRoundInt_def, add_zero, ite_eq_right (by linarith [Int.fract_lt_one σ]), add_zero]

/-- For every `σ : ℝ` and noise `u ∈ [0, 1]`, `stochRoundInt σ u` agrees with `⌊σ + u⌋`. -/
theorem stochRoundInt_eq_floor_add (σ : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    stochRoundInt σ u = ⌊σ + u⌋ := by
  have hadd := Int.floor_add_fract σ
  have hfn := Int.fract_nonneg σ
  have hfl := Int.fract_lt_one σ
  rw [stochRoundInt_def]
  split_ifs with hge
  · symm
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hu1], by push_cast; linarith [hu1]⟩
  · rw [add_zero]
    symm
    exact Int.floor_eq_iff.mpr ⟨by linarith [hu0], by linarith⟩

/-- Every integer `n : ℤ` is fixed by `stochRoundInt` for all `u ∈ [0, 1)`. -/
theorem stochRoundInt_intCast (n : ℤ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    stochRoundInt (n : ℝ) u = n := by
  rw [stochRoundInt_eq_floor_add (n : ℝ) hu0 hu1.le]
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- One-unit error bound for `stochRoundInt`: for `u ∈ [0, 1]`, `|stochRoundInt σ u - σ| ≤ 1`. -/
theorem abs_stochRoundInt_sub_le_one (σ : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(stochRoundInt σ u : ℝ) - σ| ≤ 1 := by
  rw [stochRoundInt_eq_floor_add σ hu0 hu1, abs_le]
  have hlo := Int.lt_floor_add_one (σ + u)
  have hhi := Int.floor_le (σ + u)
  exact ⟨by linarith, by linarith⟩

/-- Lebesgue expectation of the threshold indicator `1_{δ + u ≥ 1}` over `u ∈ [0, 1]` equals `δ`
for every `δ ∈ [0, 1]`. -/
theorem integral_Icc_indicator_add_ge_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (∫ u in Set.Icc (0 : ℝ) 1, (if (1 : ℝ) ≤ δ + u then (1 : ℝ) else 0)) = δ := by
  set f : ℝ → ℝ := fun u ↦ if (1 : ℝ) ≤ δ + u then (1 : ℝ) else 0
  have hf_mono : Monotone f := by
    intro a b hab; dsimp only [f]; split_ifs <;> linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - δ)
      hf_mono.intervalIntegrable hf_mono.intervalIntegrable]
  have hleft : (∫ u in (0 : ℝ)..(1 - δ), f u) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Set.Ioo (0 : ℝ) (1 - δ)) := by
      intro u hu; dsimp only [f]; rw [ite_eq_right (by linarith [hu.2])]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
    simp
  have hright : (∫ u in (1 - δ)..1, f u) = δ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hcongr : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Set.Ioc (1 - δ) 1) := by
      intro u hu; dsimp only [f]; rw [ite_eq_left (by linarith [hu.1])]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by linarith)]
    simp [intervalIntegral.integral_const]
  linarith

/-- Pointwise unbiasedness of continuous stochastic integer rounding:
`∫ u in [0, 1], stochRoundInt σ u = σ` for every `σ : ℝ`. -/
theorem integral_Icc_stochRoundInt (σ : ℝ) :
    (∫ u in Set.Icc (0 : ℝ) 1, (stochRoundInt σ u : ℝ)) = σ := by
  set f : ℝ → ℝ := fun u ↦ if (1 : ℝ) ≤ Int.fract σ + u then (1 : ℝ) else 0
  have hf_mono : Monotone f := by
    intro a b hab; dsimp only [f]; split_ifs <;> linarith
  have hcast : ∀ u : ℝ, (stochRoundInt σ u : ℝ) = (⌊σ⌋ : ℝ) + f u := by
    intro u; rw [stochRoundInt_def]; split_ifs with h <;> simp [f, h]
  have hf_int : (∫ u in (0 : ℝ)..1, f u) = Int.fract σ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact integral_Icc_indicator_add_ge_one (Int.fract_nonneg σ) (Int.fract_lt_one σ).le
  simp_rw [hcast]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_add intervalIntegrable_const hf_mono.intervalIntegrable, hf_int]
  simp [intervalIntegral.integral_const, Int.floor_add_fract]

/-- Radix-2 precision-`p` binade stochastic rounding of `x` with noise `u`, defined via
sign-magnitude reduction and ULP scaling of `stochRoundInt`. -/
noncomputable def srBinade (p : ℕ) (x u : ℝ) : ℝ :=
  if x = 0 then 0
  else if 0 < x then (stochRoundInt (x / binadeUlp p x) u : ℝ) * binadeUlp p x
  else -((stochRoundInt ((-x) / binadeUlp p x) u : ℝ) * binadeUlp p x)

theorem srBinade_def (p : ℕ) (x u : ℝ) :
    srBinade p x u =
      if x = 0 then 0
      else if 0 < x then (stochRoundInt (x / binadeUlp p x) u : ℝ) * binadeUlp p x
      else -((stochRoundInt ((-x) / binadeUlp p x) u : ℝ) * binadeUlp p x) := by rfl

@[simp, grind =] theorem srBinade_zero (p : ℕ) (u : ℝ) : srBinade p 0 u = 0 := by
  simp [srBinade_def]

/-- Evaluation of `srBinade` on strictly positive inputs. -/
theorem srBinade_of_pos (p : ℕ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    srBinade p x u = (stochRoundInt (x / binadeUlp p x) u : ℝ) * binadeUlp p x := by
  simp [srBinade_def, hx.ne', hx]

/-- Exact odd symmetry in `x`: `srBinade p (-x) u = -srBinade p x u` for all `x, u : ℝ`. -/
@[simp, grind =] theorem srBinade_neg (p : ℕ) (x u : ℝ) :
    srBinade p (-x) u = -srBinade p x u := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hnx : 0 < -x := neg_pos.mpr hneg
    rw [srBinade_of_pos p hnx u, srBinade_def, ite_eq_right hneg.ne,
      ite_eq_right (by linarith), binadeUlp_neg, neg_neg]
  · simp
  · have hnx : -x < 0 := neg_lt_zero.mpr hpos
    rw [srBinade_of_pos p hpos u, srBinade_def, ite_eq_right hnx.ne,
      ite_eq_right (by linarith), neg_neg, binadeUlp_neg]

/-- Power-of-two scaling equivariance: `srBinade p (x * 2 ^ k) u = srBinade p x u * 2 ^ k`. -/
theorem srBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) (u : ℝ) :
    srBinade p (x * (2 : ℝ) ^ k) u = srBinade p x u * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpos_case : ∀ {y : ℝ}, 0 < y →
      srBinade p (y * (2 : ℝ) ^ k) u = srBinade p y u * (2 : ℝ) ^ k := by
    intro y hy
    rw [srBinade_of_pos p (mul_pos hy hkpos) u, srBinade_of_pos p hy u,
      binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne', mul_assoc]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [show x * (2 : ℝ) ^ k = -((-x) * (2 : ℝ) ^ k) by ring, srBinade_neg,
      hpos_case (neg_pos.mpr hneg), ← neg_mul, ← srBinade_neg, neg_neg]
  · simp
  · exact hpos_case hpos

private lemma two_pow_pred_mul_zpow_sr {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma two_pow_mul_zpow_sr (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma isBinaryFloat_srBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : IsBinaryFloat p (srBinade p x u) := by
  have hul : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  set σ : ℝ := x / binadeUlp p x
  have hσ_lo : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ σ := by
    rw [le_div_iff₀ hul, binadeUlp_of_ne_zero p hx.ne']; push_cast
    rw [two_pow_pred_mul_zpow_sr hp]
    simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
  have hσ_hi : σ < (2 : ℝ) ^ p := by
    rw [div_lt_iff₀ hul, binadeUlp_of_ne_zero p hx.ne', two_pow_mul_zpow_sr]
    simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'
  set m : ℤ := stochRoundInt σ u
  have hm_eq : m = ⌊σ + u⌋ := stochRoundInt_eq_floor_add σ hu0 hu1
  have hm_lo : (2 ^ (p - 1) : ℤ) ≤ m := by
    rw [hm_eq]; exact Int.le_floor.mpr (by linarith)
  have hm_hi : m ≤ (2 ^ p : ℤ) := by
    rw [hm_eq]; exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hm_nn : 0 ≤ m := le_trans (by positivity) hm_lo
  have hlo_nat : 2 ^ (p - 1) ≤ m.natAbs := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (2 ^ (p - 1) : ℤ) ≤ m.natAbs)
  have hhi_nat : m.natAbs ≤ 2 ^ p := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (m.natAbs : ℤ) ≤ 2 ^ p)
  rcases hhi_nat.eq_or_lt with heq | hlt
  · have hm_top : m = (2 ^ p : ℤ) := by
      have hcast : (m.natAbs : ℤ) = (2 ^ p : ℤ) := by exact_mod_cast heq
      omega
    have hval : srBinade p x u = (2 : ℝ) ^ (binadeExponent x + 1) := by
      rw [srBinade_of_pos p hx u]
      change (m : ℝ) * binadeUlp p x = _
      rw [hm_top, binadeUlp_of_ne_zero p hx.ne']; push_cast; exact two_pow_mul_zpow_sr p _
    rw [hval]; exact isBinaryFloat_zpow_two hp (binadeExponent x + 1)
  · rw [isBinaryFloat_iff]
    refine Or.inr ⟨binadeExponent x, m, hlo_nat, hlt, ?_⟩
    rw [srBinade_of_pos p hx u]
    change (m : ℝ) * binadeUlp p x = _
    rw [binadeUlp_of_ne_zero p hx.ne']

/-- Grid membership: for `1 ≤ p` and `u ∈ [0, 1]`, `srBinade p x u` lies in the radix-2
precision-`p` floating-point grid `IsBinaryFloat p`. -/
theorem isBinaryFloat_srBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : IsBinaryFloat p (srBinade p x u) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simpa [srBinade_neg] using (isBinaryFloat_srBinade_pos hp (neg_pos.mpr hneg) hu0 hu1).neg
  · simp
  · exact isBinaryFloat_srBinade_pos hp hpos hu0 hu1

private lemma srBinade_eq_self_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hpos : 0 < x) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : srBinade p x u = x := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact absurd rfl hpos.ne'
  · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hpos.ne', abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · rw [← two_pow_pred_mul_zpow_sr hp e]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le
      · rw [← two_pow_mul_zpow_sr p e]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos
    rw [srBinade_of_pos p hpos u, binadeUlp_of_ne_zero p hpos.ne', hexp,
      mul_div_cancel_right₀ _ hu_pos.ne', stochRoundInt_intCast m hu0 hu1]

/-- Exactness on grid points: if `1 ≤ p`, `IsBinaryFloat p x`, and `u ∈ [0, 1)`, then
`srBinade p x u = x`. -/
theorem srBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : srBinade p x u = x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hneg_eq := srBinade_eq_self_pos hp hx.neg (neg_pos.mpr hneg) hu0 hu1
    rw [srBinade_neg] at hneg_eq; linarith
  · simp
  · exact srBinade_eq_self_pos hp hx hpos hu0 hu1

/-- One-ULP error bound for binade stochastic rounding: for all `p : ℕ`, `x : ℝ`, and
`u ∈ [0, 1]`, `|srBinade p x u - x| ≤ binadeUlp p x`. -/
theorem abs_srBinade_sub_le_ulp (p : ℕ) (x : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |srBinade p x u - x| ≤ binadeUlp p x := by
  have hpos_case : ∀ {y : ℝ}, 0 < y → |srBinade p y u - y| ≤ binadeUlp p y := by
    intro y hy
    have hul : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    rw [srBinade_of_pos p hy u,
      show (stochRoundInt (y / binadeUlp p y) u : ℝ) * binadeUlp p y - y =
        ((stochRoundInt (y / binadeUlp p y) u : ℝ) - y / binadeUlp p y) * binadeUlp p y by
        field_simp [hul.ne'],
      abs_mul, abs_of_pos hul]
    conv_rhs => rw [← one_mul (binadeUlp p y)]
    exact mul_le_mul_of_nonneg_right (abs_stochRoundInt_sub_le_one _ hu0 hu1) hul.le
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · calc |srBinade p x u - x| = |-(srBinade p (-x) u - (-x))| := by
          congr 1; rw [srBinade_neg]; ring
      _ = |srBinade p (-x) u - (-x)| := abs_neg _
      _ ≤ binadeUlp p (-x) := hpos_case (neg_pos.mpr hneg)
      _ = binadeUlp p x := binadeUlp_neg p x
  · simp
  · exact hpos_case hpos

/-- Pointwise unbiasedness of radix-2 precision-`p` binade stochastic rounding:
`∫ u in [0, 1], srBinade p x u = x` for all `p : ℕ` and `x : ℝ`. -/
theorem integral_Icc_srBinade (p : ℕ) (x : ℝ) :
    (∫ u in Set.Icc (0 : ℝ) 1, srBinade p x u) = x := by
  have hpos_case : ∀ {y : ℝ}, 0 < y → (∫ u in Set.Icc (0 : ℝ) 1, srBinade p y u) = y := by
    intro y hy
    have hul : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    simp_rw [srBinade_of_pos p hy]
    rw [MeasureTheory.integral_mul_const, integral_Icc_stochRoundInt, div_mul_cancel₀ _ hul.ne']
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · conv_lhs =>
      arg 2; ext u; rw [show x = -(-x) by ring, srBinade_neg]
    rw [MeasureTheory.integral_neg, hpos_case (neg_pos.mpr hneg), neg_neg]
  · simp
  · exact hpos_case hpos

private lemma sum_indicator_ge_eq_floor (M : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < (M : ℝ) + 1) :
    ∑ n ∈ Finset.range M, (if (M : ℝ) ≤ y + (n : ℝ) then (1 : ℝ) else 0) = (⌊y⌋ : ℝ) := by
  have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
  have hfl_le : ⌊y⌋ ≤ (M : ℤ) := Int.floor_le_iff.mpr (by push_cast; exact hy1)
  set K : ℕ := ⌊y⌋.toNat
  have hK_int : (K : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
  have hKM : K ≤ M := by
    have : (K : ℤ) ≤ (M : ℤ) := by rwa [hK_int]
    exact_mod_cast this
  rw [← Finset.sum_range_reflect (fun n ↦ if (M : ℝ) ≤ y + (n : ℝ) then (1 : ℝ) else 0) M]
  have hcongr : ∀ k ∈ Finset.range M,
      (if (M : ℝ) ≤ y + ((M - 1 - k : ℕ) : ℝ) then (1 : ℝ) else 0) =
        if k < K then (1 : ℝ) else 0 := by
    intro k hk
    have hklt : k < M := Finset.mem_range.mp hk
    have hidx : (k + 1) + (M - 1 - k) = M := by omega
    have hidx_cast : (M : ℝ) - ((M - 1 - k : ℕ) : ℝ) = (((k + 1 : ℕ) : ℤ) : ℝ) := by
      have hcast : ((k + 1 : ℕ) : ℝ) + ((M - 1 - k : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hidx
      push_cast at hcast ⊢; linarith
    have hiff : (M : ℝ) ≤ y + ((M - 1 - k : ℕ) : ℝ) ↔ k < K := by
      calc (M : ℝ) ≤ y + ((M - 1 - k : ℕ) : ℝ)
          ↔ (M : ℝ) - ((M - 1 - k : ℕ) : ℝ) ≤ y := sub_le_iff_le_add.symm
        _ ↔ (((k + 1 : ℕ) : ℤ) : ℝ) ≤ y := by rw [hidx_cast]
        _ ↔ ((k + 1 : ℕ) : ℤ) ≤ ⌊y⌋ := (Int.le_floor).symm
        _ ↔ ((k + 1 : ℕ) : ℤ) ≤ (K : ℤ) := by rw [hK_int]
        _ ↔ k + 1 ≤ K := Int.ofNat_le
        _ ↔ k < K := Nat.succ_le_iff
    simp only [hiff]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    show {x ∈ Finset.range M | x < K} = Finset.range K from by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast hK_int

/-- Exact $N$-bit discrete stochastic round-up probability on `[0, 1]` under left-endpoint noise
`u_n = n * 2 ^ (-N)` (`0 ≤ n < 2 ^ N`): the discrete probability equals
`⌊x * 2 ^ N⌋ * 2 ^ (-N)`. -/
theorem sum_srff_indicator_eq_floor (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ (-(N : ℤ)) *
      ∑ n ∈ Finset.range (2 ^ N),
        (if (1 : ℝ) ≤ x + (n : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) then (1 : ℝ) else 0) =
      (⌊x * (2 : ℝ) ^ N⌋ : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hzpow : (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
  have hy0 : 0 ≤ x * (2 : ℝ) ^ N := mul_nonneg hx0 h2pos.le
  have hy1 : x * (2 : ℝ) ^ N < ((2 ^ N : ℕ) : ℝ) + 1 := by
    have hle : x * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N := by
      simpa using mul_le_mul_of_nonneg_right hx1 h2pos.le
    push_cast; linarith
  have hcond : ∀ n : ℕ,
      ((1 : ℝ) ≤ x + (n : ℝ) * (2 : ℝ) ^ (-(N : ℤ))) ↔
        (((2 ^ N : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ N + (n : ℝ)) := by
    intro n
    rw [← mul_le_mul_iff_left₀ h2pos, one_mul, add_mul, mul_assoc, hzpow, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  simp_rw [hcond]
  rw [sum_indicator_ge_eq_floor (2 ^ N) hy0 hy1, mul_comm]

/-- Exact $N$-bit discrete stochastic round-up probability on `[0, 1]` under midpoint noise
`u_n = (n + 1 / 2) * 2 ^ (-N)` (`0 ≤ n < 2 ^ N`): the discrete probability equals
`⌊x * 2 ^ N + 1 / 2⌋ * 2 ^ (-N)`. -/
theorem sum_srf_indicator_eq_floor (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ (-(N : ℤ)) *
      ∑ n ∈ Finset.range (2 ^ N),
        (if (1 : ℝ) ≤ x + ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(N : ℤ)) then (1 : ℝ) else 0) =
      (⌊x * (2 : ℝ) ^ N + 1 / 2⌋ : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hzpow : (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
  have hy0 : 0 ≤ x * (2 : ℝ) ^ N + 1 / 2 := add_nonneg (mul_nonneg hx0 h2pos.le) (by norm_num)
  have hy1 : x * (2 : ℝ) ^ N + 1 / 2 < ((2 ^ N : ℕ) : ℝ) + 1 := by
    have hle : x * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N := by
      simpa using mul_le_mul_of_nonneg_right hx1 h2pos.le
    push_cast; linarith
  have hcond : ∀ n : ℕ,
      ((1 : ℝ) ≤ x + ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(N : ℤ))) ↔
        (((2 ^ N : ℕ) : ℝ) ≤ (x * (2 : ℝ) ^ N + 1 / 2) + (n : ℝ)) := by
    intro n
    rw [← mul_le_mul_iff_left₀ h2pos, one_mul, add_mul, mul_assoc, hzpow, mul_one, Nat.cast_pow,
      Nat.cast_ofNat, show x * (2 : ℝ) ^ N + ((n : ℝ) + 1 / 2) =
        (x * (2 : ℝ) ^ N + 1 / 2) + (n : ℝ) by ring]
  simp_rw [hcond]
  rw [sum_indicator_ge_eq_floor (2 ^ N) hy0 hy1, mul_comm]

end StochasticRounding

end FloatingPoint
