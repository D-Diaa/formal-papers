module

public import PaperLib.NumericalAnalysis.FloatingPoint.FixedPointSlicing

import Mathlib.Tactic.Positivity

/-!
# Radix-$2^t$ Round-to-Nearest Fixed-Point Slicing

This module develops recursive radix-$2^t$ round-to-nearest fixed-point slicing
(`PaperLib.FloatingPoint.rnFixedPointSlice`), built on ties-to-even rounding
(`FloatingPoint.roundEven` from `PaperLib.NumericalAnalysis.FloatingPoint.Binade`) and signed
integer range predicates (`PaperLib.FloatingPoint.IsTwosComplement`,
`PaperLib.FloatingPoint.IsSymSignedInt`, and `PaperLib.FloatingPoint.fixedPointSlice` from
`PaperLib.NumericalAnalysis.FloatingPoint.FixedPointSlicing`).

Whereas truncation-toward-zero slicing maps `|x| < 1` into `IsSymSignedInt t` using a `t`-bit
first slice, `t`-bit round-to-nearest can round `1 - 2 ^ (-(t + 1))` up to `2 ^ t`, overflowing
`IsTwosComplement t`. Using a `(t - 1)`-bit first slice (`roundEven (2 ^ (t - 1) * x)`) followed by
`t`-bit subsequent slices (`roundEven (2 ^ (ℓ * t - 1) * residual)`) keeps every slice in
`IsSymSignedInt t ⊆ IsTwosComplement t` whenever `|x| ≤ 1`, satisfies an exact telescoping
reconstruction identity, achieves reconstruction error at most `2 ^ (-s * t)` after `s ≥ 1`
slices, and strictly improves upon `1`-slice truncation error near `1`.

## Main declarations

- `PaperLib.FloatingPoint.roundEven_pow_two_mul_one_sub_zpow_succ`,
  `PaperLib.FloatingPoint.exists_rn_first_slice_overflow_twosComplement`: $t$-bit first-slice
  overflow of `IsTwosComplement t` at `x = 1 - 2 ^ (-(t + 1))`.
- `PaperLib.FloatingPoint.rnFixedPointSlice` (with `_def`, `_zero`, `_succ`, `_succ_Icc`, `_one`,
  `_neg`, `_zero_arg`): recursive radix-$2^t$ round-to-nearest slicing with `(t - 1)`-bit first
  slice.
- `PaperLib.FloatingPoint.sum_rnFixedPointSlice_eq_roundEven`,
  `PaperLib.FloatingPoint.rnFixedPointSlice_eq_roundEven_sub`: telescoping prefix sum and
  closed-form slice difference formulas.
- `PaperLib.FloatingPoint.abs_rnFixedPointSlice_le_half_pow_of_abs_le_one`,
  `PaperLib.FloatingPoint.isSymSignedInt_rnFixedPointSlice_of_abs_le_one`,
  `PaperLib.FloatingPoint.isTwosComplement_rnFixedPointSlice_of_abs_le_one` (with `_of_abs_lt_one`
  and `_of_two_le` variants).
- `PaperLib.FloatingPoint.abs_sub_sum_rnFixedPointSlice_le` (with `_of_abs_le_one`,
  `_of_abs_lt_one`, `_lt_of_fract_ne_half`, `exists_abs_sub_rnFixedPointSlice_one_eq_pow_neg`, and
  `exists_abs_sub_rnFixedPointSlice_lt_fixedPointSlice`): error bounds and truncation comparison.
-/

public section

namespace PaperLib.FloatingPoint

open _root_.FloatingPoint

private lemma zpow_neg_natCast_mul_pow (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

private lemma pow_mul_zpow_neg_natCast (n : ℕ) : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [mul_comm, zpow_neg_natCast_mul_pow]

private lemma zpow_neg_natCast_lt_one {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ (-(n : ℤ)) < 1 := by
  rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))

private lemma abs_one_sub_zpow_neg_lt_one {n : ℕ} (hn : 1 ≤ n) :
    |1 - (2 : ℝ) ^ (-(n : ℤ))| < 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hlt : (2 : ℝ) ^ (-(n : ℤ)) < 1 := zpow_neg_natCast_lt_one hn
  rw [abs_lt]; constructor <;> linarith

private lemma pow_mul_zpow_neg_eq {a b : ℕ} (c : ℤ) (h : (a : ℤ) + -(b : ℤ) = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ (-(b : ℤ)) = (2 : ℝ) ^ c := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h]

private lemma succ_mul_sub_one_eq {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (k + 1) * t - 1 = t + (k * t - 1) := by
  have hkt : 1 ≤ k * t := Nat.mul_pos hk ht
  have : (k + 1) * t = t + k * t := by ring
  omega

/-! ### Overflow of `t`-bit first-slice round-to-nearest -/

/-- For every `t ≥ 1`, rounding `2 ^ t * (1 - 2 ^ (-(t + 1)))` to nearest even yields `2 ^ t`. -/
theorem roundEven_pow_two_mul_one_sub_zpow_succ {t : ℕ} (ht : 1 ≤ t) :
    roundEven ((2 : ℝ) ^ t * (1 - (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)))) = (2 : ℤ) ^ t := by
  have hmul : (2 : ℝ) ^ t * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) = 1 / 2 := by
    rw [pow_mul_zpow_neg_eq (-1) (by push_cast; omega)]; norm_num
  set n : ℤ := (2 : ℤ) ^ t - 1
  have harg : (2 : ℝ) ^ t * (1 - (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ))) = (n : ℝ) + 1 / 2 := by
    rw [mul_sub, mul_one, hmul]; dsimp [n]; push_cast; ring
  have hfl : ⌊(n : ℝ) + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hfr : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by rw [Int.fract, hfl]; ring
  have heven : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hodd : ¬ n % 2 = 0 := by dsimp [n]; rw [heven]; omega
  rw [harg, roundEven_def, hfr, hfl, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right hodd]
  dsimp [n]; omega

/-- For every `t ≥ 1`, taking `x = 1 - 2 ^ (-(t + 1))` gives `|x| < 1` while
`roundEven (2 ^ t * x) = 2 ^ t`, which overflows `IsTwosComplement t`. -/
theorem exists_rn_first_slice_overflow_twosComplement {t : ℕ} (ht : 1 ≤ t) :
    ∃ x : ℝ, |x| < 1 ∧ roundEven ((2 : ℝ) ^ t * x) = (2 : ℤ) ^ t ∧
      ¬ IsTwosComplement t (roundEven ((2 : ℝ) ^ t * x)) := by
  refine ⟨1 - (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)), abs_one_sub_zpow_neg_lt_one (by omega),
    roundEven_pow_two_mul_one_sub_zpow_succ ht, ?_⟩
  rw [roundEven_pow_two_mul_one_sub_zpow_succ ht, isTwosComplement_iff]; omega

/-! ### Recursive radix-`2 ^ t` round-to-nearest fixed-point slicing -/

/-- Recursive radix-`2 ^ t` round-to-nearest fixed-point slice `d^{rn}_{t, ℓ}(x) ∈ ℤ` of `x : ℝ`,
using a `(t - 1)`-bit first slice (`roundEven (2 ^ (t - 1) * x)` at `ℓ = 1`, `0` at `ℓ = 0`)
and `t`-bit subsequent slices (`roundEven (2 ^ (ℓ * t - 1) * residual)` for `ℓ ≥ 2`). -/
noncomputable def rnFixedPointSlice (t : ℕ) (x : ℝ) : ℕ → ℤ
  | 0 => 0
  | ℓ + 1 => roundEven ((2 : ℝ) ^ ((ℓ + 1) * t - 1) *
      (x - ∑ r ∈ (Finset.range (ℓ + 1)).attach,
        (2 : ℝ) ^ (-((r.1 * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r.1 : ℝ)))
termination_by ℓ => ℓ
decreasing_by exact Finset.mem_range.mp r.2

@[simp, grind =] theorem rnFixedPointSlice_zero (t : ℕ) (x : ℝ) :
    rnFixedPointSlice t x 0 = 0 := by rw [rnFixedPointSlice]

/-- Recursive unfolding of `rnFixedPointSlice` over `Finset.range (ℓ + 1)`. -/
theorem rnFixedPointSlice_succ (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    rnFixedPointSlice t x (ℓ + 1) = roundEven ((2 : ℝ) ^ ((ℓ + 1) * t - 1) *
      (x - ∑ r ∈ Finset.range (ℓ + 1),
        (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ))) := by
  conv_lhs => rw [rnFixedPointSlice]
  rw [Finset.sum_attach (Finset.range (ℓ + 1))
    (fun r ↦ (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ))]

/-- Because `rnFixedPointSlice t x 0 = 0`, summing slices over `Finset.range (s + 1)` coincides
with summing over `Finset.Icc 1 s`. -/
theorem sum_range_succ_rnFixedPointSlice (t : ℕ) (x : ℝ) (s : ℕ) :
    ∑ r ∈ Finset.range (s + 1),
      (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ) =
      ∑ r ∈ Finset.Icc 1 s,
        (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ) := by
  have hset : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]; simp

/-- Recursive unfolding of `rnFixedPointSlice` over `Finset.Icc 1 ℓ`. -/
theorem rnFixedPointSlice_succ_Icc (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    rnFixedPointSlice t x (ℓ + 1) = roundEven ((2 : ℝ) ^ ((ℓ + 1) * t - 1) *
      (x - ∑ r ∈ Finset.Icc 1 ℓ,
        (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ))) := by
  rw [rnFixedPointSlice_succ, sum_range_succ_rnFixedPointSlice]

/-- Piecewise defining equation for `rnFixedPointSlice t x ℓ` over `Finset.Icc 1 (ℓ - 1)`. -/
theorem rnFixedPointSlice_def (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    rnFixedPointSlice t x ℓ =
      if ℓ = 0 then 0
      else roundEven ((2 : ℝ) ^ (ℓ * t - 1) *
        (x - ∑ r ∈ Finset.Icc 1 (ℓ - 1),
          (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ))) := by
  rcases ℓ with _ | k
  · simp
  · simp [rnFixedPointSlice_succ_Icc]

/-- First radix-`2 ^ t` round-to-nearest slice:
`rnFixedPointSlice t x 1 = roundEven (2 ^ (t - 1) * x)`. -/
theorem rnFixedPointSlice_one (t : ℕ) (x : ℝ) :
    rnFixedPointSlice t x 1 = roundEven ((2 : ℝ) ^ (t - 1) * x) := by
  simpa using rnFixedPointSlice_succ_Icc t x 0

/-! ### Symmetry, telescoping identity, and closed-form slice difference -/

/-- Oddness of every slice: `rnFixedPointSlice t (-x) ℓ = -rnFixedPointSlice t x ℓ`. -/
@[simp, grind =] theorem rnFixedPointSlice_neg (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    rnFixedPointSlice t (-x) ℓ = -rnFixedPointSlice t x ℓ := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    rcases ℓ with _ | k
    · simp
    · rw [rnFixedPointSlice_succ, rnFixedPointSlice_succ]
      have hsum : ∑ r ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t (-x) r : ℝ) =
          -∑ r ∈ Finset.range (k + 1),
            (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [ih r (Finset.mem_range.mp hr), Int.cast_neg, mul_neg]
      rw [hsum, sub_neg_eq_add, show -x +
          ∑ r ∈ Finset.range (k + 1),
            (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ) =
          -(x - ∑ r ∈ Finset.range (k + 1),
            (2 : ℝ) ^ (-((r * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x r : ℝ)) by ring,
        mul_neg, roundEven_neg]

/-- Every slice of `0` vanishes: `rnFixedPointSlice t 0 ℓ = 0`. -/
@[simp, grind =] theorem rnFixedPointSlice_zero_arg (t : ℕ) (ℓ : ℕ) :
    rnFixedPointSlice t 0 ℓ = 0 := by
  have h := rnFixedPointSlice_neg t 0 ℓ; rw [neg_zero] at h; omega

private lemma roundEven_sub_intCast_of_even (y : ℝ) {m : ℤ} (hm : Even m) :
    roundEven (y - (m : ℝ)) = roundEven y - m := by
  rw [roundEven_def, roundEven_def, Int.fract_sub_intCast, Int.floor_sub_intCast]
  have hmod : (⌊y⌋ - m) % 2 = 0 ↔ ⌊y⌋ % 2 = 0 := by have := Int.even_iff.mp hm; omega
  split_ifs <;> omega

private lemma roundEven_pow_succ_mul_sub {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (x : ℝ) :
    roundEven ((2 : ℝ) ^ ((k + 1) * t - 1) *
      (x - (2 : ℝ) ^ (-((k * t - 1 : ℕ) : ℤ)) *
        (roundEven ((2 : ℝ) ^ (k * t - 1) * x) : ℝ))) =
      roundEven ((2 : ℝ) ^ ((k + 1) * t - 1) * x) -
        (2 : ℤ) ^ t * roundEven ((2 : ℝ) ^ (k * t - 1) * x) := by
  have hpow : (2 : ℝ) ^ ((k + 1) * t - 1) = (2 : ℝ) ^ t * (2 : ℝ) ^ (k * t - 1) := by
    rw [succ_mul_sub_one_eq ht hk, pow_add]
  have hcancel : (2 : ℝ) ^ t * (2 : ℝ) ^ (k * t - 1) *
      ((2 : ℝ) ^ (-((k * t - 1 : ℕ) : ℤ)) *
        (roundEven ((2 : ℝ) ^ (k * t - 1) * x) : ℝ)) =
      (((2 : ℤ) ^ t * roundEven ((2 : ℝ) ^ (k * t - 1) * x) : ℤ) : ℝ) := by
    rw [← mul_assoc, mul_assoc ((2 : ℝ) ^ t), pow_mul_zpow_neg_natCast, mul_one]; push_cast; ring
  have heven : Even ((2 : ℤ) ^ t * roundEven ((2 : ℝ) ^ (k * t - 1) * x)) := by
    refine ⟨(2 : ℤ) ^ (t - 1) * roundEven ((2 : ℝ) ^ (k * t - 1) * x), ?_⟩
    have hp : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
    rw [hp]; ring
  rw [show (2 : ℝ) ^ ((k + 1) * t - 1) *
        (x - (2 : ℝ) ^ (-((k * t - 1 : ℕ) : ℤ)) *
          (roundEven ((2 : ℝ) ^ (k * t - 1) * x) : ℝ)) =
      (2 : ℝ) ^ ((k + 1) * t - 1) * x -
        (((2 : ℤ) ^ t * roundEven ((2 : ℝ) ^ (k * t - 1) * x) : ℤ) : ℝ) by
        rw [hpow, mul_sub, hcancel],
    roundEven_sub_intCast_of_even _ heven]

/-- Telescoping reconstruction identity for `1 ≤ t` and `1 ≤ s`:
`∑_{ℓ = 1}^s 2 ^ (-(ℓ * t - 1)) d^{rn}_{t, ℓ}(x) =
  2 ^ (-(s * t - 1)) roundEven (2 ^ (s * t - 1) * x)`. -/
theorem sum_rnFixedPointSlice_eq_roundEven {t : ℕ} (ht : 1 ≤ t) (x : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x ℓ : ℝ) =
      (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) * (roundEven ((2 : ℝ) ^ (s * t - 1) * x) : ℝ) := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · simp [rnFixedPointSlice_one]
    · have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      rw [show m + 1 + 1 = m + 2 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih',
        rnFixedPointSlice_succ_Icc t x (m + 1), ih',
        show m + 2 = (m + 1) + 1 from rfl, roundEven_pow_succ_mul_sub ht hm1]
      have hzpow : (2 : ℝ) ^ (-((((m + 1) + 1) * t - 1 : ℕ) : ℤ)) * (2 : ℝ) ^ t =
          (2 : ℝ) ^ (-(((m + 1) * t - 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; rw [succ_mul_sub_one_eq ht hm1]; push_cast; ring
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      linear_combination (roundEven ((2 : ℝ) ^ ((m + 1) * t - 1) * x) : ℝ) * hzpow.symm

/-- Closed-form difference formula for `1 ≤ t` and `2 ≤ ℓ`:
`rnFixedPointSlice t x ℓ` equals
`roundEven (2 ^ (ℓ * t - 1) * x) - 2 ^ t * roundEven (2 ^ ((ℓ - 1) * t - 1) * x)`. -/
theorem rnFixedPointSlice_eq_roundEven_sub {t : ℕ} (ht : 1 ≤ t) (x : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    rnFixedPointSlice t x ℓ = roundEven ((2 : ℝ) ^ (ℓ * t - 1) * x) -
      (2 : ℤ) ^ t * roundEven ((2 : ℝ) ^ ((ℓ - 1) * t - 1) * x) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, rnFixedPointSlice_succ_Icc,
    sum_rnFixedPointSlice_eq_roundEven ht x (by omega : 1 ≤ k),
    roundEven_pow_succ_mul_sub ht (by omega : 1 ≤ k)]

/-! ### Symmetric signed integer and two's complement range bounds -/

private lemma abs_roundEven_le_pow_of_abs_le {m : ℕ} {z : ℝ} (hz : |z| ≤ (2 : ℝ) ^ m) :
    |roundEven z| ≤ (2 : ℤ) ^ m := by
  have hcast : (((2 : ℤ) ^ m : ℤ) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
  have hncast : ((-((2 : ℤ) ^ m) : ℤ) : ℝ) = -((2 : ℝ) ^ m) := by push_cast; ring
  rw [abs_le] at hz ⊢
  exact ⟨by have h := roundEven_mono (hncast ▸ hz.1); rwa [roundEven_intCast] at h,
    by have h := roundEven_mono (hcast ▸ hz.2); rwa [roundEven_intCast] at h⟩

private lemma pow_sub_one_le_pow_sub_one {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℤ) ^ (t - 1) ≤ (2 : ℤ) ^ t - 1 := by
  have heven : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ (t - 1) := one_le_pow₀ (by norm_num)
  omega

/-- Every slice of index `2 ≤ ℓ` satisfies `|rnFixedPointSlice t x ℓ| ≤ 2 ^ (t - 1)` for `1 ≤ t`
and any real input `x`. -/
theorem abs_rnFixedPointSlice_le_half_pow_of_two_le {t : ℕ} (ht : 1 ≤ t) (x : ℝ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : |rnFixedPointSlice t x ℓ| ≤ (2 : ℤ) ^ (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  have hk1 : 1 ≤ k + 1 := by omega
  rw [rnFixedPointSlice_succ_Icc, sum_rnFixedPointSlice_eq_roundEven ht x hk1]
  set w : ℝ := (2 : ℝ) ^ ((k + 1) * t - 1) * x
  have hpow : (2 : ℝ) ^ ((k + 2) * t - 1) = (2 : ℝ) ^ t * (2 : ℝ) ^ ((k + 1) * t - 1) := by
    rw [succ_mul_sub_one_eq ht hk1, pow_add]
  have hcancel : (2 : ℝ) ^ t * (2 : ℝ) ^ ((k + 1) * t - 1) *
      ((2 : ℝ) ^ (-(((k + 1) * t - 1 : ℕ) : ℤ)) * (roundEven w : ℝ)) =
      (2 : ℝ) ^ t * (roundEven w : ℝ) := by
    rw [← mul_assoc, mul_assoc ((2 : ℝ) ^ t), pow_mul_zpow_neg_natCast, mul_one]
  have hhalf : |w - (roundEven w : ℝ)| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_roundEven_sub_le_half w
  have hpowt : (2 : ℝ) ^ t * (1 / 2) = (2 : ℝ) ^ (t - 1) := by
    have : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ht]
    linarith
  have hbound : |(2 : ℝ) ^ t * (w - (roundEven w : ℝ))| ≤ (2 : ℝ) ^ (t - 1) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
    exact (mul_le_mul_of_nonneg_left hhalf (by positivity)).trans hpowt.le
  rw [show (2 : ℝ) ^ ((k + 2) * t - 1) *
        (x - (2 : ℝ) ^ (-(((k + 1) * t - 1 : ℕ) : ℤ)) * (roundEven w : ℝ)) =
      (2 : ℝ) ^ t * (w - (roundEven w : ℝ)) by dsimp [w]; rw [hpow, mul_sub, hcancel]; ring]
  exact abs_roundEven_le_pow_of_abs_le hbound

/-- Every slice of index `2 ≤ ℓ` lies in `IsSymSignedInt t` for `1 ≤ t` and any `x : ℝ`. -/
theorem isSymSignedInt_rnFixedPointSlice_of_two_le {t : ℕ} (ht : 1 ≤ t) (x : ℝ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : IsSymSignedInt t (rnFixedPointSlice t x ℓ) :=
  (isSymSignedInt_iff t _).mpr
    ((abs_rnFixedPointSlice_le_half_pow_of_two_le ht x hℓ).trans (pow_sub_one_le_pow_sub_one ht))

/-- Every slice of index `2 ≤ ℓ` lies in `IsTwosComplement t` for `1 ≤ t` and any `x : ℝ`. -/
theorem isTwosComplement_rnFixedPointSlice_of_two_le {t : ℕ} (ht : 1 ≤ t) (x : ℝ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : IsTwosComplement t (rnFixedPointSlice t x ℓ) :=
  (isSymSignedInt_rnFixedPointSlice_of_two_le ht x hℓ).isTwosComplement

/-- Whenever `1 ≤ t` and `|x| ≤ 1`, every slice satisfies
`|rnFixedPointSlice t x ℓ| ≤ 2 ^ (t - 1)`. -/
theorem abs_rnFixedPointSlice_le_half_pow_of_abs_le_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| ≤ 1) (ℓ : ℕ) : |rnFixedPointSlice t x ℓ| ≤ (2 : ℤ) ^ (t - 1) := by
  rcases ℓ with _ | _ | k
  · simp
  · rw [rnFixedPointSlice_one]
    refine abs_roundEven_le_pow_of_abs_le ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (t - 1))]
    exact mul_le_of_le_one_right (by positivity) hx
  · exact abs_rnFixedPointSlice_le_half_pow_of_two_le ht x (by omega)

/-- Whenever `1 ≤ t` and `|x| < 1`, every slice satisfies
`|rnFixedPointSlice t x ℓ| ≤ 2 ^ (t - 1)`. -/
theorem abs_rnFixedPointSlice_le_half_pow_of_abs_lt_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| < 1) (ℓ : ℕ) : |rnFixedPointSlice t x ℓ| ≤ (2 : ℤ) ^ (t - 1) :=
  abs_rnFixedPointSlice_le_half_pow_of_abs_le_one ht hx.le ℓ

/-- Whenever `1 ≤ t` and `|x| ≤ 1`, every slice belongs to `IsSymSignedInt t`. -/
theorem isSymSignedInt_rnFixedPointSlice_of_abs_le_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| ≤ 1) (ℓ : ℕ) : IsSymSignedInt t (rnFixedPointSlice t x ℓ) :=
  (isSymSignedInt_iff t _).mpr
    ((abs_rnFixedPointSlice_le_half_pow_of_abs_le_one ht hx ℓ).trans
      (pow_sub_one_le_pow_sub_one ht))

/-- Whenever `1 ≤ t` and `|x| < 1`, every slice belongs to `IsSymSignedInt t`. -/
theorem isSymSignedInt_rnFixedPointSlice_of_abs_lt_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| < 1) (ℓ : ℕ) : IsSymSignedInt t (rnFixedPointSlice t x ℓ) :=
  isSymSignedInt_rnFixedPointSlice_of_abs_le_one ht hx.le ℓ

/-- Whenever `1 ≤ t` and `|x| ≤ 1`, every slice belongs to `IsTwosComplement t`. -/
theorem isTwosComplement_rnFixedPointSlice_of_abs_le_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| ≤ 1) (ℓ : ℕ) : IsTwosComplement t (rnFixedPointSlice t x ℓ) :=
  (isSymSignedInt_rnFixedPointSlice_of_abs_le_one ht hx ℓ).isTwosComplement

/-- Whenever `1 ≤ t` and `|x| < 1`, every slice belongs to `IsTwosComplement t`. -/
theorem isTwosComplement_rnFixedPointSlice_of_abs_lt_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| < 1) (ℓ : ℕ) : IsTwosComplement t (rnFixedPointSlice t x ℓ) :=
  isTwosComplement_rnFixedPointSlice_of_abs_le_one ht hx.le ℓ

/-! ### Reconstruction error bounds and comparison with truncation slicing -/

private lemma abs_sub_zpow_mul_roundEven_eq (t s : ℕ) (x : ℝ) :
    |x - (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) * (roundEven ((2 : ℝ) ^ (s * t - 1) * x) : ℝ)| =
      (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) *
        |((2 : ℝ) ^ (s * t - 1) * x) - (roundEven ((2 : ℝ) ^ (s * t - 1) * x) : ℝ)| := by
  have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) := by positivity
  rw [show x - (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) *
        (roundEven ((2 : ℝ) ^ (s * t - 1) * x) : ℝ) =
      (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) *
        ((2 : ℝ) ^ (s * t - 1) * x - (roundEven ((2 : ℝ) ^ (s * t - 1) * x) : ℝ)) by
      rw [mul_sub, ← mul_assoc, zpow_neg_natCast_mul_pow, one_mul],
    abs_mul, abs_of_pos hzpos]

private lemma zpow_neg_sub_one_mul_half {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) * (1 / 2) = (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by
  have hst : 1 ≤ s * t := Nat.mul_pos hs ht
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℤ)) := by norm_num
  rw [hhalf, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega

/-- Round-to-nearest reconstruction error bound for `1 ≤ t` and `1 ≤ s`:
`|x - ∑_{ℓ = 1}^s 2 ^ (-(ℓ * t - 1)) d^{rn}_{t, ℓ}(x)| ≤ 2 ^ (-s * t)`. -/
theorem abs_sub_sum_rnFixedPointSlice_le {t : ℕ} (ht : 1 ≤ t) (x : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    |x - ∑ ℓ ∈ Finset.Icc 1 s,
      (2 : ℝ) ^ (-((ℓ * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by
  have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) := by positivity
  have hhalf : |((2 : ℝ) ^ (s * t - 1) * x) - (roundEven ((2 : ℝ) ^ (s * t - 1) * x) : ℝ)| ≤
      1 / 2 := by rw [abs_sub_comm]; exact abs_roundEven_sub_le_half _
  rw [sum_rnFixedPointSlice_eq_roundEven ht x hs, abs_sub_zpow_mul_roundEven_eq]
  exact (mul_le_mul_of_nonneg_left hhalf hzpos.le).trans (zpow_neg_sub_one_mul_half ht hs).le

/-- Round-to-nearest reconstruction error bound for all `s : ℕ` whenever `1 ≤ t` and `|x| ≤ 1`. -/
theorem abs_sub_sum_rnFixedPointSlice_le_of_abs_le_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| ≤ 1) (s : ℕ) :
    |x - ∑ ℓ ∈ Finset.Icc 1 s,
      (2 : ℝ) ^ (-((ℓ * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simpa using hx
  · exact abs_sub_sum_rnFixedPointSlice_le ht x hs

/-- Round-to-nearest reconstruction error bound for all `s : ℕ` whenever `1 ≤ t` and `|x| < 1`. -/
theorem abs_sub_sum_rnFixedPointSlice_le_of_abs_lt_one {t : ℕ} (ht : 1 ≤ t)
    {x : ℝ} (hx : |x| < 1) (s : ℕ) :
    |x - ∑ ℓ ∈ Finset.Icc 1 s,
      (2 : ℝ) ^ (-((ℓ * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x ℓ : ℝ)| ≤
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) :=
  abs_sub_sum_rnFixedPointSlice_le_of_abs_le_one ht hx.le s

/-- Strict reconstruction error bound `< 2 ^ (-s * t)` whenever `1 ≤ t`, `1 ≤ s`, and
`2 ^ (s * t - 1) * x` is not an exact half-integer (`Int.fract (2 ^ (s * t - 1) * x) ≠ 1 / 2`). -/
theorem abs_sub_sum_rnFixedPointSlice_lt_of_fract_ne_half {t : ℕ} (ht : 1 ≤ t) {x : ℝ}
    {s : ℕ} (hs : 1 ≤ s) (hfr : Int.fract ((2 : ℝ) ^ (s * t - 1) * x) ≠ 1 / 2) :
    |x - ∑ ℓ ∈ Finset.Icc 1 s,
      (2 : ℝ) ^ (-((ℓ * t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x ℓ : ℝ)| <
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by
  set y : ℝ := (2 : ℝ) ^ (s * t - 1) * x
  have hadd := Int.floor_add_fract y
  have hfn := Int.fract_nonneg y
  have hfl := Int.fract_lt_one y
  have hstrict : |y - (roundEven y : ℝ)| < 1 / 2 := by
    rw [roundEven_def]
    split_ifs <;> first
      | (push_cast; rw [abs_lt]; constructor <;> linarith)
      | (exfalso; apply hfr; linarith)
  have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-((s * t - 1 : ℕ) : ℤ)) := by positivity
  rw [sum_rnFixedPointSlice_eq_roundEven ht x hs, abs_sub_zpow_mul_roundEven_eq,
    ← zpow_neg_sub_one_mul_half ht hs]
  exact mul_lt_mul_of_pos_left hstrict hzpos

/-- Sharpness witness on `|x| < 1`: for every `1 ≤ t`, taking `x = 2 ^ (-t)` satisfies `|x| < 1`
and achieves exact equality `|x - 2 ^ (-(t - 1)) d^{rn}_{t, 1}(x)| = 2 ^ (-t)`. -/
theorem exists_abs_sub_rnFixedPointSlice_one_eq_pow_neg {t : ℕ} (ht : 1 ≤ t) :
    ∃ x : ℝ, |x| < 1 ∧
      |x - (2 : ℝ) ^ (-((t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x 1 : ℝ)| =
        (2 : ℝ) ^ (-(t : ℤ)) := by
  refine ⟨(2 : ℝ) ^ (-(t : ℤ)), ?_, ?_⟩
  · rw [abs_of_pos (by positivity)]; exact zpow_neg_natCast_lt_one ht
  · have hmul : (2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ (-(t : ℤ)) = 1 / 2 := by
      rw [pow_mul_zpow_neg_eq (-1) (by omega)]; norm_num
    have hround : roundEven ((2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ (-(t : ℤ))) = 0 := by
      have hev : Even (0 : ℤ) := ⟨0, rfl⟩
      rw [hmul]; simpa using roundEven_add_half_of_even hev
    rw [rnFixedPointSlice_one, hround]; simp

/-- For `t ≥ 1`, there exists `x : ℝ` with `|x| < 1` (namely `x = 1 - 2 ^ (-(t + 2))`) whose
`1`-slice round-to-nearest error is strictly smaller than its `1`-slice truncation error. -/
theorem exists_abs_sub_rnFixedPointSlice_lt_fixedPointSlice {t : ℕ} (ht : 1 ≤ t) :
    ∃ x : ℝ, |x| < 1 ∧
      |x - (2 : ℝ) ^ (-((t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x 1 : ℝ)| <
        |x - (2 : ℝ) ^ (-(t : ℤ)) * (fixedPointSlice t x 1 : ℝ)| := by
  set x : ℝ := 1 - (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))
  have hx_eq : x = 1 - (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) := rfl
  refine ⟨x, abs_one_sub_zpow_neg_lt_one (by omega), ?_⟩
  have hmul1 : (2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) = 1 / 8 := by
    rw [pow_mul_zpow_neg_eq (-3) (by push_cast; omega)]; norm_num
  have hrn1 : rnFixedPointSlice t x 1 = (2 : ℤ) ^ (t - 1) := by
    rw [rnFixedPointSlice_one, show (2 : ℝ) ^ (t - 1) * x =
      (((2 : ℤ) ^ (t - 1) : ℤ) : ℝ) - 1 / 8 by
        rw [hx_eq, mul_sub, mul_one, hmul1]; push_cast; ring]
    apply roundEven_eq_of_abs_sub_lt_half
    rw [show (((2 : ℤ) ^ (t - 1) : ℤ) : ℝ) - 1 / 8 - (((2 : ℤ) ^ (t - 1) : ℤ) : ℝ) =
      -(1 / 8) by ring, abs_neg]; norm_num
  have hrn_term : (2 : ℝ) ^ (-((t - 1 : ℕ) : ℤ)) * (rnFixedPointSlice t x 1 : ℝ) = 1 := by
    rw [hrn1]; push_cast; exact zpow_neg_natCast_mul_pow (t - 1)
  have hmul2 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) = 1 / 4 := by
    rw [pow_mul_zpow_neg_eq (-2) (by push_cast; omega)]; norm_num
  set m : ℤ := (2 : ℤ) ^ t - 1
  have harg2 : (2 : ℝ) ^ t * x = (m : ℝ) + 3 / 4 := by
    rw [hx_eq, mul_sub, mul_one, hmul2]; dsimp [m]; push_cast; ring
  have hm_nonneg : (0 : ℤ) ≤ m := by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num); dsimp [m]; omega
  have htr1 : fixedPointSlice t x 1 = m := by
    rw [fixedPointSlice_one, harg2,
      PaperLib.Real.truncZero_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 3 / 4)]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have htr_term : (2 : ℝ) ^ (-(t : ℤ)) * (fixedPointSlice t x 1 : ℝ) =
      1 - (2 : ℝ) ^ (-(t : ℤ)) := by
    rw [htr1]; dsimp [m]; push_cast; rw [mul_sub, zpow_neg_natCast_mul_pow, mul_one]
  have hrel : (2 : ℝ) ^ (-(t : ℤ)) = 4 * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) := by
    have hfour : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    rw [hfour, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) := by positivity
  rw [hrn_term, htr_term, hx_eq,
    show 1 - (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) - 1 = -((2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) by ring,
    abs_neg, abs_of_pos hpos,
    show 1 - (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) - (1 - (2 : ℝ) ^ (-(t : ℤ))) =
      3 * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) by linarith,
    abs_of_pos (by linarith)]
  linarith

end PaperLib.FloatingPoint
