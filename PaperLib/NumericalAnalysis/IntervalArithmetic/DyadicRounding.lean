/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RatEnclosure
public import PaperLib.Data.Rat.DyadicExpansion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outward Dyadic Endpoint Rounding and Nested Dyadic Interval Enclosures

This module develops outward rounding of rational intervals onto the dyadic grid `2^{-k} ℤ`,
canonical real dyadic brackets, and nested prefix interval enclosures for finite dyadic expansions
in `(0, 1)`. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.dyadicFloorRat`, `PaperLib.dyadicCeilRat`, `PaperLib.dyadicOutwardRound`: directed
  dyadic endpoint rounding with containment, monotonicity, antitone precision nesting, exactness
  on dyadic grids, width inflation bounds `≤ 2 / 2^k` (and `≤ 1 / 2^k` at step `k + 1`), and
  strict inflation sharpness `PaperLib.exists_length_lt_dyadicOutwardRound`.
- `PaperLib.dyadicRealBracket`: canonical width-`2^{-k}` dyadic rational brackets enclosing any
  `x : ℝ` with antitone precision nesting.
- `PaperLib.dyadicPrefixSum`, `PaperLib.dyadicPrefixInterval`, `PaperLib.dyadicSeqPrefix`,
  `PaperLib.dyadicLeadInterval`: nested dyadic prefix and leading-exponent enclosures for dyadic
  rationals in `(0, 1)` with exact lower-endpoint stabilization past `dyadicLastIdx`.
-/

public section

namespace PaperLib

open IntervalArithmetic hiding pow_succ
open scoped BigOperators

section OutwardDyadicRounding

/-- Downward rounding of a rational `q` to the dyadic grid `2^{-k} ℤ`. -/
def dyadicFloorRat (k : ℕ) (q : ℚ) : ℚ := (⌊q * (2 : ℚ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k

/-- Explicit definitional equation for `dyadicFloorRat`. -/
lemma dyadicFloorRat_def (k : ℕ) (q : ℚ) :
    dyadicFloorRat k q = (⌊q * (2 : ℚ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k := by rfl

/-- Upward rounding of a rational `q` to the dyadic grid `2^{-k} ℤ`. -/
def dyadicCeilRat (k : ℕ) (q : ℚ) : ℚ := (⌈q * (2 : ℚ) ^ k⌉ : ℚ) / (2 : ℚ) ^ k

/-- Explicit definitional equation for `dyadicCeilRat`. -/
lemma dyadicCeilRat_def (k : ℕ) (q : ℚ) :
    dyadicCeilRat k q = (⌈q * (2 : ℚ) ^ k⌉ : ℚ) / (2 : ℚ) ^ k := by rfl

/-- `dyadicFloorRat k q` is a lower bound for `q`. -/
theorem dyadicFloorRat_le (k : ℕ) (q : ℚ) : dyadicFloorRat k q ≤ q := by
  rw [dyadicFloorRat_def, div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
  exact Int.floor_le _

/-- Downward dyadic rounding error is strictly less than `2^{-k}`. -/
theorem lt_dyadicFloorRat_add_inv_two_pow (k : ℕ) (q : ℚ) :
    q < dyadicFloorRat k q + (1 : ℚ) / (2 : ℚ) ^ k := by
  rw [dyadicFloorRat_def]
  have hdiv : (⌊q * (2 : ℚ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k =
      ((⌊q * (2 : ℚ) ^ k⌋ : ℚ) + 1) / (2 : ℚ) ^ k := by ring
  rw [hdiv, lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
  exact Int.lt_floor_add_one _

/-- `dyadicCeilRat k q` is an upper bound for `q`. -/
theorem le_dyadicCeilRat (k : ℕ) (q : ℚ) : q ≤ dyadicCeilRat k q := by
  rw [dyadicCeilRat_def, le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
  exact Int.le_ceil _

/-- Upward dyadic rounding error is strictly less than `2^{-k}`. -/
theorem dyadicCeilRat_lt_add_inv_two_pow (k : ℕ) (q : ℚ) :
    dyadicCeilRat k q < q + (1 : ℚ) / (2 : ℚ) ^ k := by
  rw [dyadicCeilRat_def]
  have hrew : q + (1 : ℚ) / (2 : ℚ) ^ k = (q * (2 : ℚ) ^ k + 1) / (2 : ℚ) ^ k := by field_simp
  rw [hrew, div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
  exact Int.ceil_lt_add_one _

/-- `dyadicFloorRat k` is monotone in `q`. -/
theorem dyadicFloorRat_mono (k : ℕ) {p q : ℚ} (h : p ≤ q) :
    dyadicFloorRat k p ≤ dyadicFloorRat k q := by
  rw [dyadicFloorRat_def, dyadicFloorRat_def]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right h hpos.le)) hpos.le

/-- `dyadicCeilRat k` is monotone in `q`. -/
theorem dyadicCeilRat_mono (k : ℕ) {p q : ℚ} (h : p ≤ q) :
    dyadicCeilRat k p ≤ dyadicCeilRat k q := by
  rw [dyadicCeilRat_def, dyadicCeilRat_def]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Int.ceil_mono (mul_le_mul_of_nonneg_right h hpos.le)) hpos.le

/-- Integer-floor division identity relating dyadic scalings at adjacent precisions. -/
theorem floor_two_pow_eq_ediv (k : ℕ) (q : ℚ) :
    ⌊q * (2 : ℚ) ^ k⌋ = ⌊q * (2 : ℚ) ^ (k + 1)⌋ / 2 := by
  have hdiv : q * (2 : ℚ) ^ k = (q * (2 : ℚ) ^ (k + 1)) / ((2 : ℕ) : ℚ) := by
    rw [pow_succ]; push_cast; ring
  rw [hdiv, Int.floor_div_natCast]; rfl

/-- Increasing precision `k ↦ k + 1` raises `dyadicFloorRat`. -/
theorem dyadicFloorRat_le_succ (k : ℕ) (q : ℚ) :
    dyadicFloorRat k q ≤ dyadicFloorRat (k + 1) q := by
  rw [dyadicFloorRat_def, dyadicFloorRat_def]
  have hint : 2 * ⌊q * (2 : ℚ) ^ k⌋ ≤ ⌊q * (2 : ℚ) ^ (k + 1)⌋ := Int.le_floor.mpr <| by
    have hfl : (⌊q * (2 : ℚ) ^ k⌋ : ℚ) ≤ q * (2 : ℚ) ^ k := Int.floor_le _
    push_cast; rw [pow_succ]; linarith
  have hrew : (⌊q * (2 : ℚ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k =
      ((2 : ℚ) * (⌊q * (2 : ℚ) ^ k⌋ : ℚ)) / (2 : ℚ) ^ (k + 1) := by rw [pow_succ]; field_simp
  rw [hrew]; exact div_le_div_of_nonneg_right (by exact_mod_cast hint) (by positivity)

/-- `dyadicFloorRat` is monotone in precision `k`. -/
theorem dyadicFloorRat_mono_prec {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q : ℚ) :
    dyadicFloorRat k₁ q ≤ dyadicFloorRat k₂ q := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (dyadicFloorRat_le_succ _ q)

/-- Increasing precision `k ↦ k + 1` lowers `dyadicCeilRat`. -/
theorem dyadicCeilRat_succ_le (k : ℕ) (q : ℚ) :
    dyadicCeilRat (k + 1) q ≤ dyadicCeilRat k q := by
  rw [dyadicCeilRat_def, dyadicCeilRat_def]
  have hint : ⌈q * (2 : ℚ) ^ (k + 1)⌉ ≤ 2 * ⌈q * (2 : ℚ) ^ k⌉ := Int.ceil_le.mpr <| by
    have hcl : q * (2 : ℚ) ^ k ≤ (⌈q * (2 : ℚ) ^ k⌉ : ℚ) := Int.le_ceil _
    push_cast; rw [pow_succ]; linarith
  have hrew : (⌈q * (2 : ℚ) ^ k⌉ : ℚ) / (2 : ℚ) ^ k =
      ((2 : ℚ) * (⌈q * (2 : ℚ) ^ k⌉ : ℚ)) / (2 : ℚ) ^ (k + 1) := by rw [pow_succ]; field_simp
  rw [hrew]; exact div_le_div_of_nonneg_right (by exact_mod_cast hint) (by positivity)

/-- `dyadicCeilRat` is antitone in precision `k`. -/
theorem dyadicCeilRat_anti_prec {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q : ℚ) :
    dyadicCeilRat k₂ q ≤ dyadicCeilRat k₁ q := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (dyadicCeilRat_succ_le _ q) ih

/-- `dyadicFloorRat k` is exact on dyadic rationals `m / 2^k`. -/
@[simp] theorem dyadicFloorRat_int_div_two_pow (k : ℕ) (m : ℤ) :
    dyadicFloorRat k ((m : ℚ) / (2 : ℚ) ^ k) = (m : ℚ) / (2 : ℚ) ^ k := by
  rw [dyadicFloorRat_def, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ k ≠ 0), Int.floor_intCast]

/-- `dyadicCeilRat k` is exact on dyadic rationals `m / 2^k`. -/
@[simp] theorem dyadicCeilRat_int_div_two_pow (k : ℕ) (m : ℤ) :
    dyadicCeilRat k ((m : ℚ) / (2 : ℚ) ^ k) = (m : ℚ) / (2 : ℚ) ^ k := by
  rw [dyadicCeilRat_def, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ k ≠ 0), Int.ceil_intCast]

/-- Outward rounding of a `RatInterval` onto the dyadic grid `2^{-k} ℤ`. -/
def dyadicOutwardRound (k : ℕ) (I : RatInterval) : RatInterval :=
  ⟨dyadicFloorRat k I.lo, dyadicCeilRat k I.hi,
    le_trans (dyadicFloorRat_le k I.lo) (le_trans I.le (le_dyadicCeilRat k I.hi))⟩

/-- Explicit definitional equation for `dyadicOutwardRound`. -/
lemma dyadicOutwardRound_def (k : ℕ) (I : RatInterval) :
    dyadicOutwardRound k I =
      ⟨dyadicFloorRat k I.lo, dyadicCeilRat k I.hi,
        le_trans (dyadicFloorRat_le k I.lo) (le_trans I.le (le_dyadicCeilRat k I.hi))⟩ := by rfl

/-- Lower endpoint of `dyadicOutwardRound`. -/
@[simp] lemma dyadicOutwardRound_lo (k : ℕ) (I : RatInterval) :
    (dyadicOutwardRound k I).lo = dyadicFloorRat k I.lo := by rfl

/-- Upper endpoint of `dyadicOutwardRound`. -/
@[simp] lemma dyadicOutwardRound_hi (k : ℕ) (I : RatInterval) :
    (dyadicOutwardRound k I).hi = dyadicCeilRat k I.hi := by rfl

/-- Outward dyadic rounding contains the original interval on `NonemptyInterval ℚ`. -/
theorem ofRatInterval_le_dyadicOutwardRound (k : ℕ) (I : RatInterval) :
    ofRatInterval I ≤ ofRatInterval (dyadicOutwardRound k I) :=
  (ratInterval_le_iff_ofRatInterval_le _ _).mp ⟨dyadicFloorRat_le k I.lo, le_dyadicCeilRat k I.hi⟩

/-- Outward dyadic rounding contains the original interval on `NonemptyInterval ℝ`. -/
theorem ofRatIntervalReal_le_dyadicOutwardRound (k : ℕ) (I : RatInterval) :
    ofRatIntervalReal I ≤ ofRatIntervalReal (dyadicOutwardRound k I) :=
  (ofRatIntervalReal_le_iff _ _).mpr (ofRatInterval_le_dyadicOutwardRound k I)

/-- Membership soundness of outward dyadic rounding. -/
theorem mem_dyadicOutwardRound {k : ℕ} {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    (dyadicOutwardRound k I).mem x :=
  mem_of_ofRatInterval_le (ofRatInterval_le_dyadicOutwardRound k I) hx

/-- Inclusion monotonicity of outward dyadic rounding in the input interval. -/
theorem dyadicOutwardRound_mono (k : ℕ) {I J : RatInterval}
    (h : ofRatInterval I ≤ ofRatInterval J) :
    ofRatInterval (dyadicOutwardRound k I) ≤ ofRatInterval (dyadicOutwardRound k J) := by
  rw [← ratInterval_le_iff_ofRatInterval_le] at h ⊢
  exact ⟨dyadicFloorRat_mono k h.1, dyadicCeilRat_mono k h.2⟩

/-- Antitone nesting of outward dyadic rounding across arbitrary precisions `k₁ ≤ k₂`. -/
theorem dyadicOutwardRound_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (I : RatInterval) :
    ofRatInterval (dyadicOutwardRound k₂ I) ≤ ofRatInterval (dyadicOutwardRound k₁ I) :=
  (ratInterval_le_iff_ofRatInterval_le _ _).mp
    ⟨dyadicFloorRat_mono_prec hk I.lo, dyadicCeilRat_anti_prec hk I.hi⟩

/-- Outward dyadic rounding is exact on intervals whose endpoints lie in `2^{-k} ℤ`. -/
theorem dyadicOutwardRound_exact_of_int_div_two_pow (k : ℕ) {I : RatInterval} {m n : ℤ}
    (hlo : I.lo = (m : ℚ) / (2 : ℚ) ^ k) (hhi : I.hi = (n : ℚ) / (2 : ℚ) ^ k) :
    dyadicOutwardRound k I = I := by ext <;> simp [hlo, hhi]

/-- Strict width inflation bound `< 2 / 2^k` for outward dyadic rounding at precision `k`. -/
theorem length_dyadicOutwardRound_lt (k : ℕ) (I : RatInterval) :
    (ofRatInterval (dyadicOutwardRound k I)).length <
      (ofRatInterval I).length + (2 : ℚ) / (2 : ℚ) ^ k := by
  simp only [length_ofRatInterval, dyadicOutwardRound_hi, dyadicOutwardRound_lo]
  have hlo := lt_dyadicFloorRat_add_inv_two_pow k I.lo
  have hhi := dyadicCeilRat_lt_add_inv_two_pow k I.hi
  have htwo : (2 : ℚ) / (2 : ℚ) ^ k = (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k := by ring
  linarith

/-- Non-strict width inflation bound `≤ 2 / 2^k` on `ℚ` for outward dyadic rounding. -/
theorem length_dyadicOutwardRound_le (k : ℕ) (I : RatInterval) :
    (ofRatInterval (dyadicOutwardRound k I)).length ≤
      (ofRatInterval I).length + (2 : ℚ) / (2 : ℚ) ^ k :=
  (length_dyadicOutwardRound_lt k I).le

/-- Width inflation bound `≤ 2 / 2^k` on `ℝ` for outward dyadic rounding. -/
theorem length_dyadicOutwardRound_real_le (k : ℕ) (I : RatInterval) :
    (ofRatIntervalReal (dyadicOutwardRound k I)).length ≤
      (ofRatIntervalReal I).length + (2 : ℝ) / (2 : ℝ) ^ k := by
  have h := Rat.cast_le (K := ℝ).mpr (length_dyadicOutwardRound_le k I)
  simpa only [length_ofRatIntervalReal, length_ofRatInterval, Rat.cast_add, Rat.cast_sub,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Half-step width inflation bound: outward rounding at precision `k + 1` adds at most `1 / 2^k`
to the rational interval width. -/
theorem length_dyadicOutwardRound_succ_le (k : ℕ) (I : RatInterval) :
    (ofRatInterval (dyadicOutwardRound (k + 1) I)).length ≤
      (ofRatInterval I).length + (1 : ℚ) / (2 : ℚ) ^ k := by
  have h := length_dyadicOutwardRound_le (k + 1) I
  have hhalf : (2 : ℚ) / (2 : ℚ) ^ (k + 1) = (1 : ℚ) / (2 : ℚ) ^ k := by
    rw [pow_succ]; field_simp
  rwa [hhalf] at h

/-- Real half-step width inflation bound: outward rounding at precision `k + 1` adds at most
`1 / 2^k` to the real interval width. -/
theorem length_dyadicOutwardRound_succ_real_le (k : ℕ) (I : RatInterval) :
    (ofRatIntervalReal (dyadicOutwardRound (k + 1) I)).length ≤
      (ofRatIntervalReal I).length + (1 : ℝ) / (2 : ℝ) ^ k := by
  have h := Rat.cast_le (K := ℝ).mpr (length_dyadicOutwardRound_succ_le k I)
  simpa only [length_ofRatIntervalReal, length_ofRatInterval, Rat.cast_add, Rat.cast_sub,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Outward dyadic rounding can strictly increase interval width when endpoints are non-dyadic. -/
theorem exists_length_lt_dyadicOutwardRound :
    ∃ I : RatInterval,
      (ofRatInterval I).length < (ofRatInterval (dyadicOutwardRound 1 I)).length := by
  refine ⟨⟨1 / 3, 2 / 3, by norm_num⟩, ?_⟩
  have hfl : dyadicFloorRat 1 (1 / 3 : ℚ) = 0 := by
    have h0 : ⌊(1 / 3 : ℚ) * (2 : ℚ) ^ 1⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    rw [dyadicFloorRat_def, h0]; norm_num
  have hcl : dyadicCeilRat 1 (2 / 3 : ℚ) = 1 := by
    have h2 : ⌈(2 / 3 : ℚ) * (2 : ℚ) ^ 1⌉ = 2 := Int.ceil_eq_iff.mpr (by norm_num)
    rw [dyadicCeilRat_def, h2]; norm_num
  rw [length_ofRatInterval, length_ofRatInterval, dyadicOutwardRound_lo, dyadicOutwardRound_hi,
    hfl, hcl]
  norm_num

/-- Canonical dyadic rational bracket `[⌊2^k x⌋ / 2^k, (⌊2^k x⌋ + 1) / 2^k]` enclosing `x : ℝ`. -/
noncomputable def dyadicRealBracket (k : ℕ) (x : ℝ) : RatInterval :=
  ⟨(⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k,
    (⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k,
    le_add_of_nonneg_right (by positivity)⟩

/-- Explicit definitional equation for `dyadicRealBracket`. -/
lemma dyadicRealBracket_def (k : ℕ) (x : ℝ) :
    dyadicRealBracket k x =
      ⟨(⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k,
        (⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k,
        le_add_of_nonneg_right (by positivity)⟩ := by rfl

/-- Lower endpoint of `dyadicRealBracket`. -/
@[simp] lemma dyadicRealBracket_lo (k : ℕ) (x : ℝ) :
    (dyadicRealBracket k x).lo = (⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k := by rfl

/-- Upper endpoint of `dyadicRealBracket`. -/
@[simp] lemma dyadicRealBracket_hi (k : ℕ) (x : ℝ) :
    (dyadicRealBracket k x).hi =
      (⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k := by rfl

/-- Soundness of `dyadicRealBracket`: every real `x` lies in `dyadicRealBracket k x`. -/
theorem mem_dyadicRealBracket (k : ℕ) (x : ℝ) : (dyadicRealBracket k x).mem x := by
  rw [RatInterval.mem_def, dyadicRealBracket_lo, dyadicRealBracket_hi]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine ⟨by push_cast; exact (div_le_iff₀ hpos).mpr (Int.floor_le _), ?_⟩
  push_cast
  have hrew : (⌊x * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k =
      ((⌊x * (2 : ℝ) ^ k⌋ : ℝ) + 1) / (2 : ℝ) ^ k := by ring
  rw [hrew]; exact (le_div_iff₀ hpos).mpr (Int.lt_floor_add_one _).le

/-- Pointwise absolute distance from `x` to the lower endpoint of `dyadicRealBracket k x`. -/
theorem abs_sub_dyadicRealBracket_lo_le (k : ℕ) (x : ℝ) :
    |x - ((dyadicRealBracket k x).lo : ℝ)| ≤ 1 / (2 : ℝ) ^ k := by
  have hmem := mem_dyadicRealBracket k x
  rw [RatInterval.mem_def, dyadicRealBracket_lo, dyadicRealBracket_hi] at hmem
  rw [dyadicRealBracket_lo, abs_le]; push_cast at hmem ⊢
  exact ⟨by linarith [hmem.1, (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k)], by linarith [hmem.2]⟩

/-- Exact real width `1 / 2^k` of `dyadicRealBracket k x`. -/
theorem length_dyadicRealBracket_real (k : ℕ) (x : ℝ) :
    (ofRatIntervalReal (dyadicRealBracket k x)).length = 1 / (2 : ℝ) ^ k := by
  simp only [length_ofRatIntervalReal, dyadicRealBracket_hi, dyadicRealBracket_lo]; push_cast; ring

/-- One-step nested refinement `dyadicRealBracket (k + 1) x ⊆ dyadicRealBracket k x`. -/
theorem dyadicRealBracket_succ_le (k : ℕ) (x : ℝ) :
    ofRatInterval (dyadicRealBracket (k + 1) x) ≤ ofRatInterval (dyadicRealBracket k x) := by
  rw [← ratInterval_le_iff_ofRatInterval_le, dyadicRealBracket_lo, dyadicRealBracket_lo,
    dyadicRealBracket_hi, dyadicRealBracket_hi]
  have h2k1 : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  have hfl : (⌊x * (2 : ℝ) ^ k⌋ : ℝ) ≤ x * (2 : ℝ) ^ k := Int.floor_le _
  have hlt : x * (2 : ℝ) ^ k < (⌊x * (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo_int : 2 * ⌊x * (2 : ℝ) ^ k⌋ ≤ ⌊x * (2 : ℝ) ^ (k + 1)⌋ :=
    Int.le_floor.mpr (by push_cast; rw [pow_succ]; linarith)
  have hhi_int : ⌊x * (2 : ℝ) ^ (k + 1)⌋ ≤ 2 * ⌊x * (2 : ℝ) ^ k⌋ + 1 := by
    have : ⌊x * (2 : ℝ) ^ (k + 1)⌋ < 2 * ⌊x * (2 : ℝ) ^ k⌋ + 2 :=
      Int.floor_lt.mpr (by push_cast; rw [pow_succ]; linarith)
    omega
  constructor
  · have hrew : (⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k =
        ((2 : ℚ) * (⌊x * (2 : ℝ) ^ k⌋ : ℚ)) / (2 : ℚ) ^ (k + 1) := by rw [pow_succ]; field_simp
    rw [hrew]; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo_int) h2k1.le
  · have hrew1 :
        (⌊x * (2 : ℝ) ^ (k + 1)⌋ : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) =
          ((⌊x * (2 : ℝ) ^ (k + 1)⌋ : ℚ) + 1) / (2 : ℚ) ^ (k + 1) := by ring
    have hrew2 : (⌊x * (2 : ℝ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k =
        ((2 : ℚ) * ((⌊x * (2 : ℝ) ^ k⌋ : ℚ) + 1)) / (2 : ℚ) ^ (k + 1) := by
      rw [pow_succ]; field_simp
    have hhi_q : (⌊x * (2 : ℝ) ^ (k + 1)⌋ : ℚ) ≤ (2 : ℚ) * (⌊x * (2 : ℝ) ^ k⌋ : ℚ) + 1 := by
      exact_mod_cast hhi_int
    rw [hrew1, hrew2]; exact div_le_div_of_nonneg_right (by linarith) h2k1.le

/-- Antitone nesting of `dyadicRealBracket` on `NonemptyInterval ℚ` for `k₁ ≤ k₂`. -/
theorem dyadicRealBracket_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ) :
    ofRatInterval (dyadicRealBracket k₂ x) ≤ ofRatInterval (dyadicRealBracket k₁ x) := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (dyadicRealBracket_succ_le _ x) ih

/-- Antitone nesting of `dyadicRealBracket` on `NonemptyInterval ℝ` for `k₁ ≤ k₂`. -/
theorem dyadicRealBracket_real_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ) :
    ofRatIntervalReal (dyadicRealBracket k₂ x) ≤ ofRatIntervalReal (dyadicRealBracket k₁ x) :=
  (ofRatIntervalReal_le_iff _ _).mpr (dyadicRealBracket_anti hk x)

end OutwardDyadicRounding

section DyadicEnclosures

private lemma dyadicSeqEval_eq_filter_add_filter (s : List ℕ) (p : ℕ → Bool) :
    Rat.dyadicSeqEval s =
      Rat.dyadicSeqEval (s.filter p) + Rat.dyadicSeqEval (s.filter (fun n ↦ !p n)) := by
  induction s with
  | nil => simp [Rat.dyadicSeqEval_nil]
  | cons a t ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Rat.dyadicSeqEval_cons, ih] <;> ring

private lemma dyadicSeqEval_filter_le_succ {s : List ℕ} (hs : s.Nodup) (k : ℕ) :
    Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k + 1))) =
      Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))) +
        if k + 1 ∈ s then (1 : ℚ) / (2 : ℚ) ^ (k + 1) else 0 := by
  induction s with
  | nil => simp [Rat.dyadicSeqEval_nil]
  | cons a t ih =>
    rcases List.nodup_cons.mp hs with ⟨ha_not, ht⟩
    have ih' := ih ht
    by_cases hak : a ≤ k
    · have hak1 : a ≤ k + 1 := Nat.le_succ_of_le hak
      have hne : k + 1 ≠ a := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hak1, ↓reduceIte, hak,
        Rat.dyadicSeqEval_cons, List.mem_cons, hne, false_or, ih']; ring
    · by_cases haeq : a = k + 1
      · subst haeq
        have hnot_le : ¬ (k + 1 ≤ k) := by omega
        simp only [List.filter_cons, decide_eq_true_eq, le_refl, ↓reduceIte, hnot_le,
          Rat.dyadicSeqEval_cons, List.mem_cons, true_or, ha_not] at ih' ⊢
        linarith
      · have hnot_le1 : ¬ (a ≤ k + 1) := by omega
        have hne : k + 1 ≠ a := fun h ↦ haeq h.symm
        simp only [List.filter_cons, decide_eq_true_eq, hnot_le1, ↓reduceIte, hak,
          List.mem_cons, hne, false_or]
        exact ih'

/-- Partial binary sum `∑_{i=1}^k b(i) / 2^i` associated with a digit sequence `b : ℕ → ℕ`. -/
def dyadicPrefixSum (b : ℕ → ℕ) (k : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 k, (b i : ℚ) / (2 : ℚ) ^ i

/-- Explicit definitional equation for `dyadicPrefixSum`. -/
lemma dyadicPrefixSum_def (b : ℕ → ℕ) (k : ℕ) :
    dyadicPrefixSum b k = ∑ i ∈ Finset.Icc 1 k, (b i : ℚ) / (2 : ℚ) ^ i := by rfl

/-- At precision `0`, `dyadicPrefixSum` is `0`. -/
@[simp] lemma dyadicPrefixSum_zero (b : ℕ → ℕ) : dyadicPrefixSum b 0 = 0 := by
  simp [dyadicPrefixSum_def]

/-- Every partial binary sum is nonnegative. -/
theorem dyadicPrefixSum_nonneg (b : ℕ → ℕ) (k : ℕ) : 0 ≤ dyadicPrefixSum b k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- One-step recurrence for `dyadicPrefixSum`. -/
lemma dyadicPrefixSum_succ (b : ℕ → ℕ) (k : ℕ) :
    dyadicPrefixSum b (k + 1) = dyadicPrefixSum b k + (b (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1) := by
  rw [dyadicPrefixSum_def, dyadicPrefixSum_def]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Rational enclosure interval `[dyadicPrefixSum b k, dyadicPrefixSum b k + 1 / 2^k]` for a binary
digit sequence `b` at precision `k`. -/
def dyadicPrefixInterval (b : ℕ → ℕ) (k : ℕ) : RatInterval :=
  ⟨dyadicPrefixSum b k, dyadicPrefixSum b k + (1 : ℚ) / (2 : ℚ) ^ k,
    le_add_of_nonneg_right (by positivity)⟩

/-- Explicit definitional equation for `dyadicPrefixInterval`. -/
lemma dyadicPrefixInterval_def (b : ℕ → ℕ) (k : ℕ) :
    dyadicPrefixInterval b k =
      ⟨dyadicPrefixSum b k, dyadicPrefixSum b k + (1 : ℚ) / (2 : ℚ) ^ k,
        le_add_of_nonneg_right (by positivity)⟩ := by rfl

/-- Lower endpoint of `dyadicPrefixInterval`. -/
@[simp] lemma dyadicPrefixInterval_lo (b : ℕ → ℕ) (k : ℕ) :
    (dyadicPrefixInterval b k).lo = dyadicPrefixSum b k := by rfl

/-- Upper endpoint of `dyadicPrefixInterval`. -/
@[simp] lemma dyadicPrefixInterval_hi (b : ℕ → ℕ) (k : ℕ) :
    (dyadicPrefixInterval b k).hi = dyadicPrefixSum b k + (1 : ℚ) / (2 : ℚ) ^ k := by rfl

/-- Exact real width `1 / 2^k` of `dyadicPrefixInterval b k`. -/
theorem length_dyadicPrefixInterval_real (b : ℕ → ℕ) (k : ℕ) :
    (ofRatIntervalReal (dyadicPrefixInterval b k)).length = 1 / (2 : ℝ) ^ k := by
  simp only [length_ofRatIntervalReal, dyadicPrefixInterval_hi, dyadicPrefixInterval_lo]
  push_cast; ring

/-- Any `{0, 1}`-bounded digit sequence produces nested `dyadicPrefixInterval`s. -/
theorem dyadicPrefixInterval_succ_le_of_le_one {b : ℕ → ℕ} (hb : ∀ n : ℕ, b n ≤ 1) (k : ℕ) :
    ofRatInterval (dyadicPrefixInterval b (k + 1)) ≤ ofRatInterval (dyadicPrefixInterval b k) := by
  rw [← ratInterval_le_iff_ofRatInterval_le, dyadicPrefixInterval_lo, dyadicPrefixInterval_lo,
    dyadicPrefixInterval_hi, dyadicPrefixInterval_hi, dyadicPrefixSum_succ]
  have hbn1 : (b (k + 1) : ℚ) ≤ 1 := by exact_mod_cast hb (k + 1)
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  refine ⟨by linarith [div_nonneg (Nat.cast_nonneg (b (k + 1))) hpos.le], ?_⟩
  have hsum : (b (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) =
      ((b (k + 1) : ℚ) + 1) / (2 : ℚ) ^ (k + 1) := by ring
  have htwo : (1 : ℚ) / (2 : ℚ) ^ k = (2 : ℚ) / (2 : ℚ) ^ (k + 1) := by
    rw [pow_succ]; field_simp
  have hstep : (b (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤
      (1 : ℚ) / (2 : ℚ) ^ k := by
    rw [hsum, htwo]; exact div_le_div_of_nonneg_right (by linarith) hpos.le
  linarith

/-- Rational prefix enclosure interval `[eval(s ≤ k), eval(s ≤ k) + 1 / 2^k]` for a dyadic
exponent sequence `s : List ℕ` at precision `k`. -/
def dyadicSeqPrefix (s : List ℕ) (k : ℕ) : RatInterval :=
  ⟨Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))),
    Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))) + (1 : ℚ) / (2 : ℚ) ^ k,
    le_add_of_nonneg_right (by positivity)⟩

/-- Explicit definitional equation for `dyadicSeqPrefix`. -/
lemma dyadicSeqPrefix_def (s : List ℕ) (k : ℕ) :
    dyadicSeqPrefix s k =
      ⟨Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))),
        Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))) + (1 : ℚ) / (2 : ℚ) ^ k,
        le_add_of_nonneg_right (by positivity)⟩ := by rfl

/-- Lower endpoint of `dyadicSeqPrefix`. -/
@[simp] lemma dyadicSeqPrefix_lo (s : List ℕ) (k : ℕ) :
    (dyadicSeqPrefix s k).lo = Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))) := by rfl

/-- Upper endpoint of `dyadicSeqPrefix`. -/
@[simp] lemma dyadicSeqPrefix_hi (s : List ℕ) (k : ℕ) :
    (dyadicSeqPrefix s k).hi =
      Rat.dyadicSeqEval (s.filter (fun n ↦ decide (n ≤ k))) + (1 : ℚ) / (2 : ℚ) ^ k := by rfl

/-- Exact real width `1 / 2^k` of `dyadicSeqPrefix s k`. -/
theorem length_dyadicSeqPrefix_real (s : List ℕ) (k : ℕ) :
    (ofRatIntervalReal (dyadicSeqPrefix s k)).length = 1 / (2 : ℝ) ^ k := by
  simp only [length_ofRatIntervalReal, dyadicSeqPrefix_hi, dyadicSeqPrefix_lo]; push_cast; ring

/-- For any dyadic exponent sequence `s`, `dyadicSeqPrefix s k` encloses `Rat.dyadicSeqEval s`. -/
theorem dyadicSeqPrefix_mem_of_isDyadicSeq {s : List ℕ} (hs : Rat.IsDyadicSeq s) (k : ℕ) :
    (dyadicSeqPrefix s k).mem (Rat.dyadicSeqEval s : ℝ) := by
  have hsplit := dyadicSeqEval_eq_filter_add_filter s (fun n ↦ decide (n ≤ k))
  have htail_nonneg := Rat.dyadicSeqEval_nonneg (s.filter (fun n ↦ !decide (n ≤ k)))
  have htail_lt :
      Rat.dyadicSeqEval (s.filter (fun n ↦ !decide (n ≤ k))) < (1 : ℚ) / (2 : ℚ) ^ k := by
    refine Rat.dyadicSeqEval_lt_one_div_two_pow (hs.pairwise_lt.filter _) fun m hm ↦ ?_
    have hmem := (List.mem_filter.mp hm).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hmem; exact hmem
  rw [RatInterval.mem_def, dyadicSeqPrefix_lo, dyadicSeqPrefix_hi, Rat.cast_le, Rat.cast_le]
  exact ⟨by linarith, by linarith⟩

/-- For any dyadic exponent sequence `s`, `dyadicSeqPrefix s (k + 1)` refines
`dyadicSeqPrefix s k`. -/
theorem dyadicSeqPrefix_succ_le_of_isDyadicSeq {s : List ℕ} (hs : Rat.IsDyadicSeq s) (k : ℕ) :
    ofRatInterval (dyadicSeqPrefix s (k + 1)) ≤ ofRatInterval (dyadicSeqPrefix s k) := by
  rw [← ratInterval_le_iff_ofRatInterval_le, dyadicSeqPrefix_lo, dyadicSeqPrefix_lo,
    dyadicSeqPrefix_hi, dyadicSeqPrefix_hi, dyadicSeqEval_filter_le_succ hs.nodup k]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  have hhalf : (1 : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) =
      (1 : ℚ) / (2 : ℚ) ^ k := by rw [pow_succ]; field_simp; ring
  split_ifs
  · exact ⟨by linarith [div_nonneg zero_le_one hpos.le], by linarith⟩
  · exact ⟨by linarith, by linarith [div_nonneg zero_le_one hpos.le]⟩

/-- For `r ∈ Rat.dyadicUnitOpen`, the binary prefix sum `dyadicPrefixSum r.dyadicBinSeq k` equals
the filtered sequential evaluation `Rat.dyadicSeqEval (r.dyadicSeq.filter (· ≤ k))`. -/
theorem dyadicPrefixSum_dyadicBinSeq_eq_dyadicSeqEval_filter {r : ℚ}
    (hr : r ∈ Rat.dyadicUnitOpen) (k : ℕ) :
    dyadicPrefixSum r.dyadicBinSeq k =
      Rat.dyadicSeqEval (r.dyadicSeq.filter (fun n ↦ decide (n ≤ k))) := by
  have hnodup := (Rat.isDyadicSeq_dyadicSeq hr).nodup.filter (fun n ↦ decide (n ≤ k))
  rw [← Rat.sum_toFinset_one_div_two_pow_eq_dyadicSeqEval hnodup, dyadicPrefixSum_def]
  have hsub : (r.dyadicSeq.filter (fun n ↦ decide (n ≤ k))).toFinset ⊆ Finset.Icc 1 k := by
    intro i hi
    have hi' := List.mem_filter.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_Icc.mpr ⟨(Rat.isDyadicSeq_dyadicSeq hr).pos hi'.1, decide_eq_true_eq.mp hi'.2⟩
  have hsum_sub :
      ∑ i ∈ Finset.Icc 1 k, (r.dyadicBinSeq i : ℚ) / (2 : ℚ) ^ i =
        ∑ i ∈ (r.dyadicSeq.filter (fun n ↦ decide (n ≤ k))).toFinset,
          (r.dyadicBinSeq i : ℚ) / (2 : ℚ) ^ i := by
    refine (Finset.sum_subset hsub fun i hi_icc hi_not ↦ ?_).symm
    have hnot_seq : i ∉ r.dyadicSeq := fun him ↦
      hi_not (List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨him, decide_eq_true (Finset.mem_Icc.mp hi_icc).2⟩))
    simp [Rat.dyadicBinSeq_apply, hnot_seq]
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Rat.dyadicBinSeq_apply, (List.mem_filter.mp (List.mem_toFinset.mp hi)).1]

/-- Exact equality between the binary prefix interval and the sequential prefix interval for
every `r ∈ Rat.dyadicUnitOpen`. -/
theorem dyadicPrefixInterval_dyadicBinSeq_eq_dyadicSeqPrefix {r : ℚ}
    (hr : r ∈ Rat.dyadicUnitOpen) (k : ℕ) :
    dyadicPrefixInterval r.dyadicBinSeq k = dyadicSeqPrefix r.dyadicSeq k := by
  ext <;> simp [dyadicPrefixSum_dyadicBinSeq_eq_dyadicSeqEval_filter hr k]

/-- Every `r ∈ Rat.dyadicUnitOpen` is enclosed by `dyadicSeqPrefix r.dyadicSeq k` at all
precisions `k : ℕ`. -/
theorem mem_dyadicSeqPrefix_dyadicSeq {r : ℚ} (hr : r ∈ Rat.dyadicUnitOpen) (k : ℕ) :
    (dyadicSeqPrefix r.dyadicSeq k).mem (r : ℝ) := by
  simpa only [Rat.dyadicSeqEval_dyadicSeq hr] using
    dyadicSeqPrefix_mem_of_isDyadicSeq (Rat.isDyadicSeq_dyadicSeq hr) k

/-- One-step nested refinement of `dyadicSeqPrefix r.dyadicSeq` for `r ∈ Rat.dyadicUnitOpen`. -/
theorem dyadicSeqPrefix_dyadicSeq_succ_le {r : ℚ} (hr : r ∈ Rat.dyadicUnitOpen) (k : ℕ) :
    ofRatInterval (dyadicSeqPrefix r.dyadicSeq (k + 1)) ≤
      ofRatInterval (dyadicSeqPrefix r.dyadicSeq k) :=
  dyadicSeqPrefix_succ_le_of_isDyadicSeq (Rat.isDyadicSeq_dyadicSeq hr) k

/-- Antitone nesting of `dyadicSeqPrefix r.dyadicSeq` across arbitrary precisions `k₁ ≤ k₂`. -/
theorem dyadicSeqPrefix_anti {r : ℚ} (hr : r ∈ Rat.dyadicUnitOpen) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ofRatInterval (dyadicSeqPrefix r.dyadicSeq k₂) ≤
      ofRatInterval (dyadicSeqPrefix r.dyadicSeq k₁) := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (dyadicSeqPrefix_dyadicSeq_succ_le hr _) ih

/-- Equivalence-transported enclosure for `Rat.dyadicSeqEquiv`. -/
theorem dyadicSeqPrefix_dyadicSeqEquiv_mem (r : Rat.dyadicUnitOpen) (k : ℕ) :
    (dyadicSeqPrefix (Rat.dyadicSeqEquiv r).1 k).mem (r.1 : ℝ) := by
  simpa only [Rat.dyadicSeqEquiv_apply] using mem_dyadicSeqPrefix_dyadicSeq r.2 k

/-- Once `k ≥ r.dyadicLastIdx`, the binary prefix sum `dyadicPrefixSum r.dyadicBinSeq k`
stabilizes exactly at `r`. -/
theorem dyadicPrefixSum_eq_self_of_dyadicLastIdx_le {r : ℚ} (hr : r ∈ Rat.dyadicUnitOpen)
    {k : ℕ} (hk : r.dyadicLastIdx ≤ k) : dyadicPrefixSum r.dyadicBinSeq k = r := by
  rw [dyadicPrefixSum_dyadicBinSeq_eq_dyadicSeqEval_filter hr k]
  have hfilt : r.dyadicSeq.filter (fun n ↦ decide (n ≤ k)) = r.dyadicSeq := by
    refine List.filter_eq_self.mpr fun n hn ↦ ?_
    have hbin : r.dyadicBinSeq n = 1 := by simp [Rat.dyadicBinSeq_apply, hn]
    exact decide_eq_true (le_trans (Rat.le_dyadicLastIdx_of_dyadicBinSeq_eq_one hr hbin) hk)
  rw [hfilt, Rat.dyadicSeqEval_dyadicSeq hr]

/-- For every dyadic binary digit sequence `b`, every prefix interval `dyadicPrefixInterval b k`
encloses the associated dyadic rational `r = (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1`. -/
theorem mem_dyadicPrefixInterval_of_isDyadicBinSeq {b : ℕ → ℕ} (hb : Rat.IsDyadicBinSeq b)
    (k : ℕ) :
    (dyadicPrefixInterval b k).mem ((Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1 : ℝ) := by
  set r : ℚ := (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1
  have hr : r ∈ Rat.dyadicUnitOpen := (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).2
  have hrb : r.dyadicBinSeq = b := by
    simpa only [r, Rat.dyadicBinSeqEquiv_symm_apply] using hb.dyadicBinSeq_sum_unitSupport
  rw [← hrb, dyadicPrefixInterval_dyadicBinSeq_eq_dyadicSeqPrefix hr k]
  exact mem_dyadicSeqPrefix_dyadicSeq hr k

/-- For every dyadic binary digit sequence `b`, the lower endpoint of `dyadicPrefixInterval b k`
stabilizes at `r = (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1` once `k ≥ r.dyadicLastIdx`. -/
theorem dyadicPrefixInterval_lo_eq_of_isDyadicBinSeq {b : ℕ → ℕ} (hb : Rat.IsDyadicBinSeq b)
    {k : ℕ} (hk : (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1.dyadicLastIdx ≤ k) :
    (dyadicPrefixInterval b k).lo = (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1 := by
  set r : ℚ := (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1
  have hr : r ∈ Rat.dyadicUnitOpen := (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).2
  have hrb : r.dyadicBinSeq = b := by
    simpa only [r, Rat.dyadicBinSeqEquiv_symm_apply] using hb.dyadicBinSeq_sum_unitSupport
  rw [dyadicPrefixInterval_lo, ← hrb]
  exact dyadicPrefixSum_eq_self_of_dyadicLastIdx_le hr hk

/-- For every dyadic binary digit sequence `b`, the singleton interval around
`(Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1` encloses the real series `∑' n, b n / 2^n`. -/
theorem mem_singleton_tsum_of_isDyadicBinSeq {b : ℕ → ℕ} (hb : Rat.IsDyadicBinSeq b) :
    (RatInterval.singleton (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1).mem
      (∑' n : ℕ, (b n : ℝ) / (2 : ℝ) ^ n) := by
  set r : ℚ := (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).1
  have hr : r ∈ Rat.dyadicUnitOpen := (Rat.dyadicBinSeqEquiv.symm ⟨b, hb⟩).2
  have hrb : r.dyadicBinSeq = b := by
    simpa only [r, Rat.dyadicBinSeqEquiv_symm_apply] using hb.dyadicBinSeq_sum_unitSupport
  rw [RatInterval.mem_singleton, ← hrb]
  exact Rat.tsum_dyadicBinSeq_div_two_pow hr

/-- Coarse leading-exponent dyadic bracket `[1 / 2^(r.dyadicLeadExp), 1 / 2^(r.dyadicLeadExp - 1)]`
for any rational `r`. -/
noncomputable def dyadicLeadInterval (r : ℚ) : RatInterval :=
  ⟨(1 : ℚ) / (2 : ℚ) ^ r.dyadicLeadExp, (1 : ℚ) / (2 : ℚ) ^ (r.dyadicLeadExp - 1),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))⟩

/-- Explicit definitional equation for `dyadicLeadInterval`. -/
lemma dyadicLeadInterval_def (r : ℚ) :
    dyadicLeadInterval r =
      ⟨(1 : ℚ) / (2 : ℚ) ^ r.dyadicLeadExp, (1 : ℚ) / (2 : ℚ) ^ (r.dyadicLeadExp - 1),
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))⟩ := by rfl

/-- Lower endpoint of `dyadicLeadInterval`. -/
@[simp] lemma dyadicLeadInterval_lo (r : ℚ) :
    (dyadicLeadInterval r).lo = (1 : ℚ) / (2 : ℚ) ^ r.dyadicLeadExp := by rfl

/-- Upper endpoint of `dyadicLeadInterval`. -/
@[simp] lemma dyadicLeadInterval_hi (r : ℚ) :
    (dyadicLeadInterval r).hi = (1 : ℚ) / (2 : ℚ) ^ (r.dyadicLeadExp - 1) := by rfl

/-- Every `r ∈ Rat.dyadicUnitOpen` is enclosed by its coarse leading-exponent bracket
`dyadicLeadInterval r`. -/
theorem mem_dyadicLeadInterval {r : ℚ} (hr : r ∈ Rat.dyadicUnitOpen) :
    (dyadicLeadInterval r).mem (r : ℝ) := by
  rw [RatInterval.mem_def, dyadicLeadInterval_lo, dyadicLeadInterval_hi, Rat.cast_le, Rat.cast_le]
  refine ⟨Rat.one_div_two_pow_dyadicLeadExp_le hr, ?_⟩
  have hone : 1 ≤ r.dyadicLeadExp := Rat.one_le_dyadicLeadExp hr
  have hlt : Rat.dyadicSeqEval r.dyadicSeq < (1 : ℚ) / (2 : ℚ) ^ (r.dyadicLeadExp - 1) :=
    Rat.dyadicSeqEval_lt_one_div_two_pow (Rat.isDyadicSeq_dyadicSeq hr).pairwise_lt fun m hm ↦ by
      have hle := Rat.dyadicLeadExp_le_of_mem_dyadicSeq hr hm; omega
  rw [Rat.dyadicSeqEval_dyadicSeq hr] at hlt; exact hlt.le

/-- Exact real width `1 / 2^(r.dyadicLeadExp)` of `dyadicLeadInterval r` for
`r ∈ Rat.dyadicUnitOpen`. -/
theorem length_dyadicLeadInterval_real {r : ℚ} (hr : r ∈ Rat.dyadicUnitOpen) :
    (ofRatIntervalReal (dyadicLeadInterval r)).length = 1 / (2 : ℝ) ^ r.dyadicLeadExp := by
  set m : ℕ := r.dyadicLeadExp - 1
  have hm : r.dyadicLeadExp = m + 1 := (Nat.sub_add_cancel (Rat.one_le_dyadicLeadExp hr)).symm
  simp only [length_ofRatIntervalReal, dyadicLeadInterval_hi, dyadicLeadInterval_lo]; push_cast
  change 1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ r.dyadicLeadExp = 1 / (2 : ℝ) ^ r.dyadicLeadExp
  rw [hm, pow_succ]
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Lower-endpoint monotonicity of `dyadicLeadInterval` under `x ≤ y` in `Rat.dyadicUnitOpen`. -/
theorem dyadicLeadInterval_lo_mono {x y : ℚ} (hx : x ∈ Rat.dyadicUnitOpen)
    (hy : y ∈ Rat.dyadicUnitOpen) (hxy : x ≤ y) :
    (dyadicLeadInterval x).lo ≤ (dyadicLeadInterval y).lo :=
  one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Rat.dyadicLeadExp_le_dyadicLeadExp hx hy hxy))

/-- Upper-endpoint monotonicity of `dyadicLeadInterval` under `x ≤ y` in `Rat.dyadicUnitOpen`. -/
theorem dyadicLeadInterval_hi_mono {x y : ℚ} (hx : x ∈ Rat.dyadicUnitOpen)
    (hy : y ∈ Rat.dyadicUnitOpen) (hxy : x ≤ y) :
    (dyadicLeadInterval x).hi ≤ (dyadicLeadInterval y).hi :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (Nat.sub_le_sub_right (Rat.dyadicLeadExp_le_dyadicLeadExp hx hy hxy) 1))

end DyadicEnclosures

end PaperLib
