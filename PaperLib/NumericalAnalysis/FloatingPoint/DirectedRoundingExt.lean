module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Directed Floating-Point Rounding and ULP Brackets

This module develops radix-2 precision-$p$ directed floating-point rounding (`roundDownBinade`,
`roundUpBinade`, `directedRound`) on top of `FloatingPoint.binadeUlp` and
`FloatingPoint.IsBinaryFloat` from `PaperLib.NumericalAnalysis.FloatingPoint.Binade`, proving
negation duality, power-of-two scaling equivariance, binade containment, global monotonicity,
binary-grid closure, fixed-point characterizations, ULP bracket width identities, relative-error
bridges to `FloatingPoint.IsFloatRound` at `FloatingPoint.machineEps`, and IEEE-754 binary64
binade-boundary witnesses under standard Lean axioms.

## Main declarations

- `FloatingPoint.roundDownBinade`, `FloatingPoint.roundUpBinade`, `FloatingPoint.directedRound`,
  and their `_def` / `@[simp, grind =]` evaluation API.
- `FloatingPoint.roundUpBinade_neg`, `FloatingPoint.roundDownBinade_neg`,
  `FloatingPoint.directedRound_neg`, `FloatingPoint.roundDownBinade_mul_zpow_two`,
  `FloatingPoint.roundUpBinade_mul_zpow_two`, `FloatingPoint.directedRound_mul_zpow_two`.
- `FloatingPoint.roundDownBinade_le`, `FloatingPoint.le_roundUpBinade`,
  `FloatingPoint.roundDownBinade_le_roundUpBinade`, `FloatingPoint.roundDownBinade_mem_binade`,
  `FloatingPoint.roundUpBinade_mem_closed_binade`, `FloatingPoint.roundDownBinade_mono`,
  `FloatingPoint.roundUpBinade_mono`, `FloatingPoint.directedRound_mono`.
- `FloatingPoint.isBinaryFloat_roundDownBinade`, `FloatingPoint.isBinaryFloat_roundUpBinade`,
  `FloatingPoint.isBinaryFloat_directedRound`,
  `FloatingPoint.roundDownBinade_eq_self_of_isBinaryFloat`,
  `FloatingPoint.roundUpBinade_eq_self_of_isBinaryFloat`,
  `FloatingPoint.directedRound_eq_self_of_isBinaryFloat`,
  `FloatingPoint.roundDownBinade_eq_self_iff`, `FloatingPoint.roundUpBinade_eq_self_iff`,
  `FloatingPoint.directedRound_eq_self_iff`, `FloatingPoint.roundDownBinade_idem`,
  `FloatingPoint.roundUpBinade_idem`, `FloatingPoint.roundDownBinade_zpow_two`,
  `FloatingPoint.roundUpBinade_zpow_two`, `FloatingPoint.roundUpBinade_eq_roundDownBinade_iff`.
- `FloatingPoint.roundUpBinade_sub_roundDownBinade_le_ulp`,
  `FloatingPoint.roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat`,
  `FloatingPoint.roundUpBinade_sub_roundDownBinade_eq_ulp_of_not_isBinaryFloat`,
  `FloatingPoint.abs_roundDownBinade_sub_le_ulp`,
  `FloatingPoint.abs_roundUpBinade_sub_le_ulp`,
  `FloatingPoint.abs_directedRound_sub_le_ulp`,
  `FloatingPoint.binadeUlp_le_machineEps_mul_abs`,
  `FloatingPoint.isFloatRound_roundDownBinade`, `FloatingPoint.isFloatRound_roundUpBinade`,
  `FloatingPoint.isFloatRound_directedRound`.
- `FloatingPoint.roundUpBinade_binary64_near_two`,
  `FloatingPoint.roundDownBinade_binary64_near_two`,
  `FloatingPoint.roundDownBinade_binary64_near_neg_two`.
-/

public section

namespace FloatingPoint

/-! ### Directed rounding definitions and evaluation API -/

section Definitions

/-- Radix-2 precision-`p` directed rounding toward `-∞` (`RD`), returning `0` at `0` and
`⌊x / binadeUlp p x⌋ * binadeUlp p x` for `x ≠ 0`. -/
noncomputable def roundDownBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (Int.floor (x / binadeUlp p x) : ℝ) * binadeUlp p x

/-- Radix-2 precision-`p` directed rounding toward `+∞` (`RU`), returning `0` at `0` and
`⌈x / binadeUlp p x⌉ * binadeUlp p x` for `x ≠ 0`. -/
noncomputable def roundUpBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (Int.ceil (x / binadeUlp p x) : ℝ) * binadeUlp p x

/-- Radix-2 precision-`p` directed rounding parameterized by direction `up : Bool`
(`true` for round-up `RU`, `false` for round-down `RD`). -/
noncomputable def directedRound (p : ℕ) (up : Bool) (x : ℝ) : ℝ :=
  if up then roundUpBinade p x else roundDownBinade p x

/-- Definitional expansion of `FloatingPoint.roundDownBinade`. -/
theorem roundDownBinade_def (p : ℕ) (x : ℝ) :
    roundDownBinade p x =
      if x = 0 then 0 else (Int.floor (x / binadeUlp p x) : ℝ) * binadeUlp p x := by rfl

/-- Definitional expansion of `FloatingPoint.roundUpBinade`. -/
theorem roundUpBinade_def (p : ℕ) (x : ℝ) :
    roundUpBinade p x =
      if x = 0 then 0 else (Int.ceil (x / binadeUlp p x) : ℝ) * binadeUlp p x := by rfl

/-- Definitional expansion of `FloatingPoint.directedRound`. -/
theorem directedRound_def (p : ℕ) (up : Bool) (x : ℝ) :
    directedRound p up x = if up then roundUpBinade p x else roundDownBinade p x := by rfl

/-- Downward directed rounding fixes `0`. -/
@[simp, grind =] theorem roundDownBinade_zero (p : ℕ) : roundDownBinade p 0 = 0 := by
  simp [roundDownBinade_def]

/-- Upward directed rounding fixes `0`. -/
@[simp, grind =] theorem roundUpBinade_zero (p : ℕ) : roundUpBinade p 0 = 0 := by
  simp [roundUpBinade_def]

/-- Evaluation of `roundDownBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem roundDownBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    roundDownBinade p x = (Int.floor (x / binadeUlp p x) : ℝ) * binadeUlp p x := by
  simp [roundDownBinade_def, hx]

/-- Evaluation of `roundUpBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem roundUpBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    roundUpBinade p x = (Int.ceil (x / binadeUlp p x) : ℝ) * binadeUlp p x := by
  simp [roundUpBinade_def, hx]

/-- `directedRound p true` coincides with `roundUpBinade p`. -/
@[simp, grind =] theorem directedRound_true (p : ℕ) (x : ℝ) :
    directedRound p true x = roundUpBinade p x := by simp [directedRound_def]

/-- `directedRound p false` coincides with `roundDownBinade p`. -/
@[simp, grind =] theorem directedRound_false (p : ℕ) (x : ℝ) :
    directedRound p false x = roundDownBinade p x := by simp [directedRound_def]

/-- Directed rounding in either direction fixes `0`. -/
@[simp, grind =] theorem directedRound_zero (p : ℕ) (up : Bool) :
    directedRound p up 0 = 0 := by cases up <;> simp

end Definitions

/-! ### Negation duality and power-of-two scaling -/

section SymmetryScaling

/-- Negation duality for upward directed rounding: `roundUpBinade p (-x) = -roundDownBinade p x`. -/
@[simp, grind =] theorem roundUpBinade_neg (p : ℕ) (x : ℝ) :
    roundUpBinade p (-x) = -roundDownBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [roundUpBinade_of_ne_zero p (neg_ne_zero.mpr hx), roundDownBinade_of_ne_zero p hx,
      binadeUlp_neg, neg_div, Int.ceil_neg, Int.cast_neg, neg_mul]

/-- Negation duality for downward directed rounding:
`roundDownBinade p (-x) = -roundUpBinade p x`. -/
@[simp, grind =] theorem roundDownBinade_neg (p : ℕ) (x : ℝ) :
    roundDownBinade p (-x) = -roundUpBinade p x := by
  have h := roundUpBinade_neg p (-x)
  rw [neg_neg] at h
  linarith

/-- Negation duality for parameterized directed rounding: negating the input flips the rounding
direction and negates the output. -/
@[simp, grind =] theorem directedRound_neg (p : ℕ) (up : Bool) (x : ℝ) :
    directedRound p up (-x) = -directedRound p (!up) x := by
  cases up <;> simp

/-- Scaling equivariance of `roundDownBinade` under powers of two. -/
theorem roundDownBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    roundDownBinade p (x * (2 : ℝ) ^ k) = roundDownBinade p x * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [roundDownBinade_of_ne_zero p (mul_ne_zero hx hkpos.ne'),
      roundDownBinade_of_ne_zero p hx, binadeUlp_mul_zpow_two,
      mul_div_mul_right _ _ hkpos.ne', mul_assoc]

/-- Scaling equivariance of `roundUpBinade` under powers of two. -/
theorem roundUpBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    roundUpBinade p (x * (2 : ℝ) ^ k) = roundUpBinade p x * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [roundUpBinade_of_ne_zero p (mul_ne_zero hx hkpos.ne'),
      roundUpBinade_of_ne_zero p hx, binadeUlp_mul_zpow_two,
      mul_div_mul_right _ _ hkpos.ne', mul_assoc]

/-- Scaling equivariance of `directedRound` under powers of two. -/
theorem directedRound_mul_zpow_two (p : ℕ) (up : Bool) (x : ℝ) (k : ℤ) :
    directedRound p up (x * (2 : ℝ) ^ k) = directedRound p up x * (2 : ℝ) ^ k := by
  cases up
  · simp [roundDownBinade_mul_zpow_two]
  · simp [roundUpBinade_mul_zpow_two]

end SymmetryScaling

/-! ### Bracketing, binade bounds, and monotonicity -/

section BracketingMonotonicity

private lemma two_pow_pred_mul_zpow {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

private lemma two_pow_mul_zpow (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

/-- Lower bracket inequality: `roundDownBinade p x ≤ x` for all `p` and `x`. -/
theorem roundDownBinade_le (p : ℕ) (x : ℝ) : roundDownBinade p x ≤ x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    rw [roundDownBinade_of_ne_zero p hx]
    calc (Int.floor (x / binadeUlp p x) : ℝ) * binadeUlp p x
        ≤ (x / binadeUlp p x) * binadeUlp p x :=
          mul_le_mul_of_nonneg_right (Int.floor_le _) hu.le
      _ = x := div_mul_cancel₀ x hu.ne'

/-- Upper bracket inequality: `x ≤ roundUpBinade p x` for all `p` and `x`. -/
theorem le_roundUpBinade (p : ℕ) (x : ℝ) : x ≤ roundUpBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    rw [roundUpBinade_of_ne_zero p hx]
    calc x = (x / binadeUlp p x) * binadeUlp p x := (div_mul_cancel₀ x hu.ne').symm
      _ ≤ (Int.ceil (x / binadeUlp p x) : ℝ) * binadeUlp p x :=
          mul_le_mul_of_nonneg_right (Int.le_ceil _) hu.le

/-- Directed rounding bracket ordering: `roundDownBinade p x ≤ roundUpBinade p x`. -/
theorem roundDownBinade_le_roundUpBinade (p : ℕ) (x : ℝ) :
    roundDownBinade p x ≤ roundUpBinade p x :=
  le_trans (roundDownBinade_le p x) (le_roundUpBinade p x)

private lemma div_binadeUlp_pos_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    ((2 ^ (p - 1) : ℤ) : ℝ) ≤ x / binadeUlp p x ∧ x / binadeUlp p x < ((2 ^ p : ℤ) : ℝ) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']
    push_cast
    rw [two_pow_pred_mul_zpow hp]
    simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
  · rw [div_lt_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']
    push_cast
    rw [two_pow_mul_zpow]
    simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'

private lemma floor_pos_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 ^ (p - 1) : ℤ) ≤ Int.floor (x / binadeUlp p x) ∧
      Int.floor (x / binadeUlp p x) < (2 ^ p : ℤ) := by
  obtain ⟨hlo, hhi⟩ := div_binadeUlp_pos_bounds hp hx
  exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩

private lemma ceil_pos_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 ^ (p - 1) : ℤ) ≤ Int.ceil (x / binadeUlp p x) ∧
      Int.ceil (x / binadeUlp p x) ≤ (2 ^ p : ℤ) := by
  obtain ⟨hlo, hhi⟩ := div_binadeUlp_pos_bounds hp hx
  exact ⟨by exact_mod_cast le_trans hlo (Int.le_ceil _), Int.ceil_le.mpr hhi.le⟩

/-- For `1 ≤ p` and `0 < x`, `roundDownBinade p x` lies in
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1))`. -/
theorem roundDownBinade_mem_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ roundDownBinade p x ∧
      roundDownBinade p x < (2 : ℝ) ^ (binadeExponent x + 1) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  obtain ⟨hlo, hhi⟩ := floor_pos_bounds hp hx
  rw [roundDownBinade_of_ne_zero p hx.ne']
  refine ⟨?_, ?_⟩
  · rw [← two_pow_pred_mul_zpow hp (binadeExponent x), ← binadeUlp_of_ne_zero p hx.ne']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu.le
  · rw [← two_pow_mul_zpow p (binadeExponent x), ← binadeUlp_of_ne_zero p hx.ne']
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu

/-- For `1 ≤ p` and `0 < x`, `roundUpBinade p x` stays in the closed binade
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1)]`. -/
theorem roundUpBinade_mem_closed_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ roundUpBinade p x ∧
      roundUpBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  obtain ⟨hlo, hhi⟩ := ceil_pos_bounds hp hx
  rw [roundUpBinade_of_ne_zero p hx.ne']
  refine ⟨?_, ?_⟩
  · rw [← two_pow_pred_mul_zpow hp (binadeExponent x), ← binadeUlp_of_ne_zero p hx.ne']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu.le
  · rw [← two_pow_mul_zpow p (binadeExponent x), ← binadeUlp_of_ne_zero p hx.ne']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hu.le

private lemma binadeExponent_le_of_pos_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    binadeExponent x ≤ binadeExponent y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [binadeExponent_def, binadeExponent_def, abs_of_pos hx, abs_of_pos hy]
  exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)

private lemma roundDownBinade_mono_pos {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : roundDownBinade p x ≤ roundDownBinade p y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rcases (binadeExponent_le_of_pos_le hx hxy).eq_or_lt with heq | hlt
  · have hu_eq : binadeUlp p x = binadeUlp p y := by
      rw [binadeUlp_of_ne_zero p hx.ne', binadeUlp_of_ne_zero p hy.ne', heq]
    have hu : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    rw [roundDownBinade_of_ne_zero p hx.ne', roundDownBinade_of_ne_zero p hy.ne', hu_eq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right hxy hu.le)) hu.le
  · calc roundDownBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) :=
          (roundDownBinade_mem_binade hp hx).2.le
      _ ≤ (2 : ℝ) ^ binadeExponent y :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ ≤ roundDownBinade p y := (roundDownBinade_mem_binade hp hy).1

private lemma roundUpBinade_mono_pos {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : roundUpBinade p x ≤ roundUpBinade p y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rcases (binadeExponent_le_of_pos_le hx hxy).eq_or_lt with heq | hlt
  · have hu_eq : binadeUlp p x = binadeUlp p y := by
      rw [binadeUlp_of_ne_zero p hx.ne', binadeUlp_of_ne_zero p hy.ne', heq]
    have hu : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    rw [roundUpBinade_of_ne_zero p hx.ne', roundUpBinade_of_ne_zero p hy.ne', hu_eq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Int.ceil_mono (div_le_div_of_nonneg_right hxy hu.le)) hu.le
  · calc roundUpBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) :=
          (roundUpBinade_mem_closed_binade hp hx).2
      _ ≤ (2 : ℝ) ^ binadeExponent y :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ ≤ roundUpBinade p y := (roundUpBinade_mem_closed_binade hp hy).1

/-- `roundDownBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem roundDownBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (roundDownBinade p) := by
  intro x y hxy
  have hnn_dn : ∀ {z : ℝ}, 0 < z → 0 ≤ roundDownBinade p z := fun hz ↦
    le_trans (by positivity) (roundDownBinade_mem_binade hp hz).1
  have hnn_up : ∀ {z : ℝ}, 0 < z → 0 ≤ roundUpBinade p z := fun hz ↦
    le_trans (by positivity) (roundUpBinade_mem_closed_binade hp hz).1
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hxle : roundDownBinade p x ≤ 0 := by
      have hpos := hnn_up (neg_pos.mpr hxneg)
      have hneg := roundUpBinade_neg p x
      linarith
    rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · have hpos := roundUpBinade_mono_pos hp (neg_pos.mpr hyneg) (neg_le_neg hxy)
      rw [roundUpBinade_neg, roundUpBinade_neg] at hpos
      linarith
    · rw [roundDownBinade_zero]
      exact hxle
    · linarith [hnn_dn hypos]
  · rcases hxy.eq_or_lt with rfl | hypos
    · exact le_rfl
    · rw [roundDownBinade_zero]; exact hnn_dn hypos
  · exact roundDownBinade_mono_pos hp hxpos hxy

/-- `roundUpBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem roundUpBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (roundUpBinade p) := by
  intro x y hxy
  have hdn := roundDownBinade_mono hp (neg_le_neg hxy)
  rw [roundDownBinade_neg, roundDownBinade_neg] at hdn
  linarith

/-- `directedRound p up` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem directedRound_mono {p : ℕ} (hp : 1 ≤ p) (up : Bool) : Monotone (directedRound p up) := by
  intro x y hxy
  cases up
  · exact roundDownBinade_mono hp hxy
  · exact roundUpBinade_mono hp hxy

end BracketingMonotonicity

/-! ### Binary grid membership and fixed points -/

section GridMembership

private lemma isBinaryFloat_roundDownBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    IsBinaryFloat p (roundDownBinade p x) := by
  obtain ⟨hlo, hhi⟩ := floor_pos_bounds hp hx
  set m : ℤ := Int.floor (x / binadeUlp p x)
  have hm_nn : 0 ≤ m := le_trans (by positivity) hlo
  have hlo_nat : 2 ^ (p - 1) ≤ m.natAbs := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (2 ^ (p - 1) : ℤ) ≤ m.natAbs)
  have hhi_nat : m.natAbs < 2 ^ p := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (m.natAbs : ℤ) < 2 ^ p)
  rw [isBinaryFloat_iff]
  refine Or.inr ⟨binadeExponent x, m, hlo_nat, hhi_nat, ?_⟩
  rw [roundDownBinade_of_ne_zero p hx.ne']
  change (m : ℝ) * binadeUlp p x = _
  rw [binadeUlp_of_ne_zero p hx.ne']

private lemma isBinaryFloat_roundUpBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    IsBinaryFloat p (roundUpBinade p x) := by
  obtain ⟨hlo, hhi⟩ := ceil_pos_bounds hp hx
  set m : ℤ := Int.ceil (x / binadeUlp p x)
  have hm_nn : 0 ≤ m := le_trans (by positivity) hlo
  have hlo_nat : 2 ^ (p - 1) ≤ m.natAbs := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (2 ^ (p - 1) : ℤ) ≤ m.natAbs)
  have hhi_nat : m.natAbs ≤ 2 ^ p := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (m.natAbs : ℤ) ≤ 2 ^ p)
  rcases hhi_nat.eq_or_lt with heq | hlt
  · have hm_eq : m = (2 ^ p : ℤ) := by
      have hm_z : (m.natAbs : ℤ) = (2 ^ p : ℤ) := by exact_mod_cast heq
      omega
    have hval : roundUpBinade p x = (2 : ℝ) ^ (binadeExponent x + 1) := by
      rw [roundUpBinade_of_ne_zero p hx.ne']
      change (m : ℝ) * binadeUlp p x = _
      rw [hm_eq, binadeUlp_of_ne_zero p hx.ne']
      push_cast
      exact two_pow_mul_zpow p _
    rw [hval]
    exact isBinaryFloat_zpow_two hp (binadeExponent x + 1)
  · rw [isBinaryFloat_iff]
    refine Or.inr ⟨binadeExponent x, m, hlo_nat, hlt, ?_⟩
    rw [roundUpBinade_of_ne_zero p hx.ne']
    change (m : ℝ) * binadeUlp p x = _
    rw [binadeUlp_of_ne_zero p hx.ne']

/-- `roundDownBinade p x` lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_roundDownBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (roundDownBinade p x) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [show roundDownBinade p x = -roundUpBinade p (-x) by rw [roundUpBinade_neg, neg_neg]]
    exact (isBinaryFloat_roundUpBinade_pos hp (neg_pos.mpr hneg)).neg
  · simp
  · exact isBinaryFloat_roundDownBinade_pos hp hpos

/-- `roundUpBinade p x` lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_roundUpBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (roundUpBinade p x) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [show roundUpBinade p x = -roundDownBinade p (-x) by rw [roundDownBinade_neg, neg_neg]]
    exact (isBinaryFloat_roundDownBinade_pos hp (neg_pos.mpr hneg)).neg
  · simp
  · exact isBinaryFloat_roundUpBinade_pos hp hpos

/-- `directedRound p up x` lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_directedRound {p : ℕ} (hp : 1 ≤ p) (up : Bool) (x : ℝ) :
    IsBinaryFloat p (directedRound p up x) := by
  cases up
  · exact isBinaryFloat_roundDownBinade hp x
  · exact isBinaryFloat_roundUpBinade hp x

private lemma isBinaryFloat_nonzero_div_ulp {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    ∃ m : ℤ, x / binadeUlp p x = (m : ℝ) := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact absurd rfl hne
  · have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hx_ne : (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≠ 0 := mul_ne_zero hm_ne hu_pos.ne'
    have hexp_eq : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hx_ne, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · rw [← two_pow_pred_mul_zpow hp e]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le
      · rw [← two_pow_mul_zpow p e]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos
    refine ⟨m, ?_⟩
    rw [binadeUlp_of_ne_zero p hx_ne, hexp_eq, mul_div_cancel_right₀ _ hu_pos.ne']

/-- Every exact binary precision-`p` float is a fixed point of `roundDownBinade p` when `1 ≤ p`. -/
theorem roundDownBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : roundDownBinade p x = x := by
  by_cases hne : x = 0
  · simp [hne]
  · obtain ⟨m, hm⟩ := isBinaryFloat_nonzero_div_ulp hp hx hne
    have hu : binadeUlp p x ≠ 0 := (binadeUlp_pos p hne).ne'
    rw [roundDownBinade_of_ne_zero p hne, hm, Int.floor_intCast, ← hm, div_mul_cancel₀ _ hu]

/-- Every exact binary precision-`p` float is a fixed point of `roundUpBinade p` when `1 ≤ p`. -/
theorem roundUpBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : roundUpBinade p x = x := by
  by_cases hne : x = 0
  · simp [hne]
  · obtain ⟨m, hm⟩ := isBinaryFloat_nonzero_div_ulp hp hx hne
    have hu : binadeUlp p x ≠ 0 := (binadeUlp_pos p hne).ne'
    rw [roundUpBinade_of_ne_zero p hne, hm, Int.ceil_intCast, ← hm, div_mul_cancel₀ _ hu]

/-- Every exact binary precision-`p` float is a fixed point of `directedRound p up` when
`1 ≤ p`. -/
theorem directedRound_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (up : Bool) {x : ℝ}
    (hx : IsBinaryFloat p x) : directedRound p up x = x := by
  cases up
  · exact roundDownBinade_eq_self_of_isBinaryFloat hp hx
  · exact roundUpBinade_eq_self_of_isBinaryFloat hp hx

/-- Fixed-point characterization for `roundDownBinade`: for `1 ≤ p`,
`roundDownBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem roundDownBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    roundDownBinade p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_roundDownBinade hp x, roundDownBinade_eq_self_of_isBinaryFloat hp⟩

/-- Fixed-point characterization for `roundUpBinade`: for `1 ≤ p`,
`roundUpBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem roundUpBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    roundUpBinade p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_roundUpBinade hp x, roundUpBinade_eq_self_of_isBinaryFloat hp⟩

/-- Fixed-point characterization for `directedRound`: for `1 ≤ p`,
`directedRound p up x = x ↔ IsBinaryFloat p x`. -/
theorem directedRound_eq_self_iff {p : ℕ} (hp : 1 ≤ p) (up : Bool) {x : ℝ} :
    directedRound p up x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_directedRound hp up x, directedRound_eq_self_of_isBinaryFloat hp up⟩

/-- `roundDownBinade p` is idempotent for `1 ≤ p`. -/
theorem roundDownBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    roundDownBinade p (roundDownBinade p x) = roundDownBinade p x :=
  roundDownBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_roundDownBinade hp x)

/-- `roundUpBinade p` is idempotent for `1 ≤ p`. -/
theorem roundUpBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    roundUpBinade p (roundUpBinade p x) = roundUpBinade p x :=
  roundUpBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_roundUpBinade hp x)

/-- `roundDownBinade p (2 ^ k) = 2 ^ k` whenever `1 ≤ p`. -/
theorem roundDownBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    roundDownBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundDownBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- `roundUpBinade p (2 ^ k) = 2 ^ k` whenever `1 ≤ p`. -/
theorem roundUpBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    roundUpBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundUpBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- Collapse of the directed-rounding bracket characterizes `IsBinaryFloat p x` for `1 ≤ p`. -/
theorem roundUpBinade_eq_roundDownBinade_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    roundUpBinade p x = roundDownBinade p x ↔ IsBinaryFloat p x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hdn : roundDownBinade p x = x :=
      le_antisymm (roundDownBinade_le p x) (h ▸ le_roundUpBinade p x)
    exact (roundDownBinade_eq_self_iff hp).mp hdn
  · rw [roundUpBinade_eq_self_of_isBinaryFloat hp hx,
      roundDownBinade_eq_self_of_isBinaryFloat hp hx]

end GridMembership

/-! ### Bracket width and relative error bounds -/

section WidthErrorBounds

/-- The directed-rounding bracket width is always at most `binadeUlp p x`. -/
theorem roundUpBinade_sub_roundDownBinade_le_ulp (p : ℕ) (x : ℝ) :
    roundUpBinade p x - roundDownBinade p x ≤ binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    have hceil : Int.ceil (x / binadeUlp p x) ≤ Int.floor (x / binadeUlp p x) + 1 :=
      Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
    have hdiff :
        (Int.ceil (x / binadeUlp p x) : ℝ) - (Int.floor (x / binadeUlp p x) : ℝ) ≤ 1 := by
      exact_mod_cast
        (by omega : Int.ceil (x / binadeUlp p x) - Int.floor (x / binadeUlp p x) ≤ 1)
    rw [roundUpBinade_of_ne_zero p hx, roundDownBinade_of_ne_zero p hx, ← sub_mul]
    calc ((Int.ceil (x / binadeUlp p x) : ℝ) - (Int.floor (x / binadeUlp p x) : ℝ)) *
          binadeUlp p x
        ≤ 1 * binadeUlp p x := mul_le_mul_of_nonneg_right hdiff hu.le
      _ = binadeUlp p x := one_mul _

/-- For `1 ≤ p` and `x` outside `IsBinaryFloat p`, `roundUpBinade p x` equals
`roundDownBinade p x + binadeUlp p x`. -/
theorem roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : ¬ IsBinaryFloat p x) :
    roundUpBinade p x = roundDownBinade p x + binadeUlp p x := by
  have hne : x ≠ 0 := by rintro rfl; exact hx (isBinaryFloat_zero p)
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hne
  have hlt : roundDownBinade p x < x :=
    lt_of_le_of_ne (roundDownBinade_le p x) (mt (roundDownBinade_eq_self_iff hp).mp hx)
  have hfl_lt : (Int.floor (x / binadeUlp p x) : ℝ) < x / binadeUlp p x := by
    rw [roundDownBinade_of_ne_zero p hne] at hlt
    exact (lt_div_iff₀ hu).mpr hlt
  have hceil_ge : Int.floor (x / binadeUlp p x) + 1 ≤ Int.ceil (x / binadeUlp p x) := by
    have hlt_ceil : Int.floor (x / binadeUlp p x) < Int.ceil (x / binadeUlp p x) := by
      exact_mod_cast lt_of_lt_of_le hfl_lt (Int.le_ceil _)
    omega
  have hceil_le : Int.ceil (x / binadeUlp p x) ≤ Int.floor (x / binadeUlp p x) + 1 :=
    Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
  have hceil_eq : Int.ceil (x / binadeUlp p x) = Int.floor (x / binadeUlp p x) + 1 :=
    le_antisymm hceil_le hceil_ge
  rw [roundUpBinade_of_ne_zero p hne, roundDownBinade_of_ne_zero p hne, hceil_eq]
  push_cast; ring

/-- Exact bracket width on non-grid inputs: for `1 ≤ p` and `¬ IsBinaryFloat p x`,
`roundUpBinade p x - roundDownBinade p x = binadeUlp p x`. -/
theorem roundUpBinade_sub_roundDownBinade_eq_ulp_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : ¬ IsBinaryFloat p x) :
    roundUpBinade p x - roundDownBinade p x = binadeUlp p x := by
  rw [roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat hp hx]
  ring

/-- One-ULP absolute rounding error bound for `roundDownBinade`. -/
theorem abs_roundDownBinade_sub_le_ulp (p : ℕ) (x : ℝ) :
    |roundDownBinade p x - x| ≤ binadeUlp p x := by
  have hle := roundDownBinade_le p x
  have hup := le_roundUpBinade p x
  have hwid := roundUpBinade_sub_roundDownBinade_le_ulp p x
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- One-ULP absolute rounding error bound for `roundUpBinade`. -/
theorem abs_roundUpBinade_sub_le_ulp (p : ℕ) (x : ℝ) :
    |roundUpBinade p x - x| ≤ binadeUlp p x := by
  have hle := roundDownBinade_le p x
  have hup := le_roundUpBinade p x
  have hwid := roundUpBinade_sub_roundDownBinade_le_ulp p x
  rw [abs_of_nonneg (sub_nonneg.mpr hup)]
  linarith

/-- One-ULP absolute rounding error bound for `directedRound`. -/
theorem abs_directedRound_sub_le_ulp (p : ℕ) (up : Bool) (x : ℝ) :
    |directedRound p up x - x| ≤ binadeUlp p x := by
  cases up
  · exact abs_roundDownBinade_sub_le_ulp p x
  · exact abs_roundUpBinade_sub_le_ulp p x

/-- Relative ULP bound in terms of machine epsilon: `binadeUlp p x ≤ machineEps p * |x|`. -/
theorem binadeUlp_le_machineEps_mul_abs (p : ℕ) (x : ℝ) :
    binadeUlp p x ≤ machineEps p * |x| := by
  have hhalf := half_binadeUlp_le_unitRoundoff_mul_abs p x
  rw [machineEps_eq_two_mul_unitRoundoff]
  linarith

private lemma isFloatRound_of_abs_sub_le_ulp {p : ℕ} {x y : ℝ}
    (h0 : x = 0 → y = 0) (herr : |y - x| ≤ binadeUlp p x) :
    IsFloatRound (machineEps p) x y := by
  by_cases hx : x = 0
  · rw [hx, h0 hx]; exact isFloatRound_self (machineEps_pos p).le 0
  · rw [isFloatRound_iff]
    refine ⟨(y - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact le_trans herr (binadeUlp_le_machineEps_mul_abs p x)

/-- Bridge to `FloatingPoint.IsFloatRound`: `roundDownBinade p x` rounds `x` with relative error
at most `machineEps p = 2 ^ (1 - p)`. -/
theorem isFloatRound_roundDownBinade (p : ℕ) (x : ℝ) :
    IsFloatRound (machineEps p) x (roundDownBinade p x) :=
  isFloatRound_of_abs_sub_le_ulp (fun hx ↦ by simp [hx]) (abs_roundDownBinade_sub_le_ulp p x)

/-- Bridge to `FloatingPoint.IsFloatRound`: `roundUpBinade p x` rounds `x` with relative error
at most `machineEps p = 2 ^ (1 - p)`. -/
theorem isFloatRound_roundUpBinade (p : ℕ) (x : ℝ) :
    IsFloatRound (machineEps p) x (roundUpBinade p x) :=
  isFloatRound_of_abs_sub_le_ulp (fun hx ↦ by simp [hx]) (abs_roundUpBinade_sub_le_ulp p x)

/-- Bridge to `FloatingPoint.IsFloatRound`: `directedRound p up x` rounds `x` with relative error
at most `machineEps p = 2 ^ (1 - p)`. -/
theorem isFloatRound_directedRound (p : ℕ) (up : Bool) (x : ℝ) :
    IsFloatRound (machineEps p) x (directedRound p up x) := by
  cases up
  · exact isFloatRound_roundDownBinade p x
  · exact isFloatRound_roundUpBinade p x

end WidthErrorBounds

/-! ### IEEE-754 binary64 binade-boundary witnesses -/

section Binary64BoundaryWitnesses

private lemma binadeUlp_binary64_near_two :
    binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) = (2 : ℝ) ^ (-52 : ℤ) := by
  have hxpos : 0 < 2 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hexp : binadeExponent (2 - (2 : ℝ) ^ (-53 : ℤ)) = 0 := by
    rw [binadeExponent_eq_iff hxpos.ne', abs_of_pos hxpos]
    norm_num
  rw [binadeUlp_of_ne_zero 53 hxpos.ne', hexp]
  norm_num

/-- Top-of-binade boundary witness: `roundUpBinade 53 (2 - 2 ^ (-53)) = 2`, hitting the next
binade power of two while remaining in `IsBinaryFloat 53`. -/
theorem roundUpBinade_binary64_near_two :
    roundUpBinade 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) = 2 := by
  have hxpos : 0 < 2 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hdiv : (2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) =
      ((2 ^ 53 : ℤ) : ℝ) - 1 / 2 := by
    rw [binadeUlp_binary64_near_two]; norm_num
  have hcl : Int.ceil
      ((2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ))) = (2 ^ 53 : ℤ) := by
    rw [hdiv, Int.ceil_eq_iff]
    norm_num
  rw [roundUpBinade_of_ne_zero 53 hxpos.ne', hcl, binadeUlp_binary64_near_two]
  norm_num

/-- Matching downward rounding at `2 - 2 ^ (-53)` evaluates to `2 - 2 ^ (-52)`. -/
theorem roundDownBinade_binary64_near_two :
    roundDownBinade 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) = 2 - (2 : ℝ) ^ (-52 : ℤ) := by
  have hxpos : 0 < 2 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hdiv : (2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) =
      ((2 ^ 53 - 1 : ℤ) : ℝ) + 1 / 2 := by
    rw [binadeUlp_binary64_near_two]; norm_num
  have hfl : Int.floor
      ((2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ))) =
      (2 ^ 53 - 1 : ℤ) := by
    rw [hdiv, Int.floor_eq_iff]
    norm_num
  rw [roundDownBinade_of_ne_zero 53 hxpos.ne', hfl, binadeUlp_binary64_near_two]
  norm_num

/-- Negative top-of-binade boundary witness: `roundDownBinade 53 (-(2 - 2 ^ (-53))) = -2`,
hitting `-2 ^ (e + 1)` when `Int.floor` reaches `-2 ^ p` near `-2`. -/
theorem roundDownBinade_binary64_near_neg_two :
    roundDownBinade 53 (-(2 - (2 : ℝ) ^ (-53 : ℤ))) = -2 := by
  rw [roundDownBinade_neg, roundUpBinade_binary64_near_two]

end Binary64BoundaryWitnesses

end FloatingPoint
