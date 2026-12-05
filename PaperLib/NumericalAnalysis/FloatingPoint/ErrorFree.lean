module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval

import Mathlib.Tactic.Positivity

/-!
# Sterbenz's Theorem, Directed Rounding, and Error-Free Multiplication

This module develops algebraic closure properties of the radix-2 precision-`p` binary
floating-point grid `FloatingPoint.IsBinaryFloat`, Sterbenz's exact subtraction theorem with
1-ULP boundary sharpness, IEEE-754 directed rounding modes (`rnDown`, `rnUp`, `rnZero`) with
outward-rounded real intervals (`outwardInterval`), and fused multiply-add (`fma`) error-free
transformations for floating-point multiplication (`twoProdFMA`).

## Main declarations

- `FloatingPoint.isBinaryFloat_mul_zpow_two_iff`, `FloatingPoint.IsBinaryFloat.zpow_two_mul`,
  `FloatingPoint.IsBinaryFloat.abs`, `FloatingPoint.IsBinaryFloat.exists_significand_of_ne_zero`,
  `FloatingPoint.IsBinaryFloat.mono`, `FloatingPoint.IsBinaryFloat.mul_exact`,
  `FloatingPoint.rnBinade_mul_eq_mul_of_add_le`.
- `FloatingPoint.IsBinaryFloat.sub_of_sterbenz`, `FloatingPoint.rnBinade_sub_eq_sub_of_sterbenz`,
  `FloatingPoint.IsBinaryFloat.sub_of_abs_sub_le`,
  `FloatingPoint.rnBinade_sub_eq_sub_of_abs_sub_le`,
  `FloatingPoint.exists_not_isBinaryFloat_sub_outside_sterbenz`.
- `FloatingPoint.rnDown`, `FloatingPoint.rnUp`, `FloatingPoint.rnZero`,
  `FloatingPoint.isBinaryFloat_rnDown`, `FloatingPoint.isBinaryFloat_rnUp`,
  `FloatingPoint.isBinaryFloat_rnZero`, `FloatingPoint.isGreatest_rnDown`,
  `FloatingPoint.isLeast_rnUp`, `FloatingPoint.rnDown_mono`, `FloatingPoint.rnUp_mono`,
  `FloatingPoint.rnZero_mono`, `FloatingPoint.abs_rnDown_sub_le_binadeUlp`,
  `FloatingPoint.abs_rnUp_sub_le_binadeUlp`, `FloatingPoint.abs_rnZero_sub_le_binadeUlp`,
  `FloatingPoint.isFloatRound_rnDown`, `FloatingPoint.isFloatRound_rnUp`,
  `FloatingPoint.isFloatRound_rnZero`, `FloatingPoint.outwardInterval`,
  `FloatingPoint.mem_outwardInterval_of_mem`, `FloatingPoint.outwardInterval_tight`.
- `FloatingPoint.fma`, `FloatingPoint.twoProdFMA`,
  `FloatingPoint.isBinaryFloat_mul_sub_rnBinade_mul`, `FloatingPoint.fma_neg_rnBinade_mul`,
  `FloatingPoint.rnBinade_mul_add_fma_neg_rnBinade_mul`,
  `FloatingPoint.abs_fma_neg_rnBinade_mul_le_half_ulp`,
  `FloatingPoint.abs_fma_neg_rnBinade_mul_le`, `FloatingPoint.twoProdFMA_fst_add_snd`.
-/

public section

namespace FloatingPoint

/-! ### Grid scaling, dyadic multiples, precision monotonicity, and exact products -/

section GridClosure

private lemma two_pow_pred_mul_zpow {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma two_pow_mul_zpow (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma binadeExponent_mono_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    binadeExponent x ≤ binadeExponent y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [binadeExponent_def, binadeExponent_def, abs_of_pos hx, abs_of_pos hy]
  exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)

private lemma exists_pow_two_mul_mem_binade {p n : ℕ} (hp : 1 ≤ p) (hn0 : 0 < n)
    (hn : n < 2 ^ p) :
    ∃ s : ℕ, 2 ^ (p - 1) ≤ 2 ^ s * n ∧ 2 ^ s * n < 2 ^ p := by
  by_cases hlo : 2 ^ (p - 1) ≤ n
  · exact ⟨0, by simpa using hlo, by simpa using hn⟩
  · have h2p : 2 * 2 ^ (p - 1) = 2 ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    obtain ⟨s, hs1, hs2⟩ :=
      exists_pow_two_mul_mem_binade hp (by omega) (by omega : 2 * n < 2 ^ p)
    exact ⟨s + 1, by rw [pow_succ]; linarith, by rw [pow_succ]; linarith⟩
termination_by 2 ^ p - n
decreasing_by omega

private lemma IsBinaryFloat.mul_zpow_two {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) := by
  rw [isBinaryFloat_iff] at hx ⊢
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl (zero_mul _)
  · refine Or.inr ⟨e + k, m, hlo, hhi, ?_⟩
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring

/-- `IsBinaryFloat p` is closed under left multiplication by any integer power of two `2 ^ k`. -/
theorem IsBinaryFloat.zpow_two_mul {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) (k : ℤ) :
    IsBinaryFloat p ((2 : ℝ) ^ k * x) := by rw [mul_comm]; exact hx.mul_zpow_two k

/-- Scaling invariance of `IsBinaryFloat p` under powers of two. -/
theorem isBinaryFloat_mul_zpow_two_iff (p : ℕ) (x : ℝ) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) ↔ IsBinaryFloat p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_zpow_two k⟩
  have hk := h.mul_zpow_two (-k)
  rwa [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one] at hk

/-- `IsBinaryFloat p` is closed under absolute value. -/
theorem IsBinaryFloat.abs {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) : IsBinaryFloat p |x| := by
  rcases le_or_gt 0 x with h | h; · rwa [abs_of_nonneg h]
  rw [abs_of_neg h]; exact hx.neg

/-- Membership in `IsBinaryFloat p` depends only on `|x|`. -/
@[simp, grind =] theorem isBinaryFloat_abs_iff (p : ℕ) (x : ℝ) :
    IsBinaryFloat p |x| ↔ IsBinaryFloat p x := by
  refine ⟨fun h ↦ ?_, IsBinaryFloat.abs⟩
  rcases le_or_gt 0 x with h0 | h0; · rwa [abs_of_nonneg h0] at h
  rw [abs_of_neg h0] at h; simpa using h.neg

/-- Canonical binade significand representation of a nonzero precision-`p` binary float (`1 ≤ p`):
`x = m * 2 ^ (binadeExponent x + 1 - p)` with `2 ^ (p - 1) ≤ m.natAbs < 2 ^ p`. -/
theorem IsBinaryFloat.exists_significand_of_ne_zero {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    ∃ m : ℤ, 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
      x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact False.elim (hne rfl)
  · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hne, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact ⟨by rw [← two_pow_pred_mul_zpow hp e]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le,
        by rw [← two_pow_mul_zpow p e]
           exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos⟩
    exact ⟨m, hlo, hhi, by rw [hexp]⟩

private lemma isBinaryFloat_int_mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {M : ℤ}
    (hM : M.natAbs ≤ 2 ^ p) (d : ℤ) :
    IsBinaryFloat p ((M : ℝ) * (2 : ℝ) ^ d) := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  · rcases hM.eq_or_lt with heq | hlt
    · have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have htabs : (M.natAbs : ℤ) = (2 ^ p : ℤ) := by exact_mod_cast heq
      rcases Int.natAbs_eq M with hm | hm
      · rw [show M = (2 ^ p : ℤ) by omega]; push_cast
        rw [← zpow_natCast, ← zpow_add₀ h2ne]; exact isBinaryFloat_zpow_two hp ((p : ℤ) + d)
      · rw [show M = -(2 ^ p : ℤ) by omega]; push_cast
        rw [neg_mul, ← zpow_natCast, ← zpow_add₀ h2ne]
        exact (isBinaryFloat_zpow_two hp ((p : ℤ) + d)).neg
    · obtain ⟨s, hs_lo, hs_hi⟩ := exists_pow_two_mul_mem_binade hp (Int.natAbs_pos.mpr hM0) hlt
      rw [isBinaryFloat_iff]
      refine Or.inr ⟨d - (s : ℤ) + (p : ℤ) - 1, (2 ^ s : ℤ) * M,
        by simpa [Int.natAbs_mul] using hs_lo, by simpa [Int.natAbs_mul] using hs_hi, ?_⟩
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      push_cast
      rw [show d - (s : ℤ) + (p : ℤ) - 1 + 1 - (p : ℤ) = -(s : ℤ) + d by ring,
        zpow_add₀ h2ne, ← zpow_natCast]
      calc (M : ℝ) * (2 : ℝ) ^ d
          = (2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (-(s : ℤ)) * (M : ℝ) * (2 : ℝ) ^ d := by
            rw [← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, one_mul]
        _ = (2 : ℝ) ^ (s : ℤ) * (M : ℝ) * ((2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ d) := by ring

/-- Widening significand precision preserves binary floating-point representability:
if `p ≤ q` and `IsBinaryFloat p x`, then `IsBinaryFloat q x`. -/
theorem IsBinaryFloat.mono {p q : ℕ} (hpq : p ≤ q) {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat q x := by
  rw [isBinaryFloat_iff] at hx ⊢
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl rfl
  · have hp : 1 ≤ p := by
      by_contra hp0
      rw [show p = 0 by omega] at hlo hhi
      omega
    refine Or.inr ⟨e, m * (2 ^ (q - p) : ℤ), ?_, ?_, ?_⟩
    · rw [Int.natAbs_mul, show (2 ^ (q - p) : ℤ).natAbs = 2 ^ (q - p) by simp]
      conv_lhs => rw [show q - 1 = (p - 1) + (q - p) by omega, pow_add]
      exact Nat.mul_le_mul_right _ hlo
    · rw [Int.natAbs_mul, show (2 ^ (q - p) : ℤ).natAbs = 2 ^ (q - p) by simp]
      conv_rhs => rw [show q = p + (q - p) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (q - p))
    · push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega

/-- Exact mixed-precision multiplication: the product of a precision-`p` float and a precision-`q`
float (`1 ≤ p`, `1 ≤ q`) is an exact precision-`r` float whenever `p + q ≤ r`. -/
theorem IsBinaryFloat.mul_exact {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpr : p + q ≤ r)
    {x y : ℝ} (hx : IsBinaryFloat p x) (hy : IsBinaryFloat q y) :
    IsBinaryFloat r (x * y) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · obtain ⟨mx, _, hhix, hxeq⟩ := hx.exists_significand_of_ne_zero hp hx0
      obtain ⟨my, _, hhiy, hyeq⟩ := hy.exists_significand_of_ne_zero hq hy0
      have hprod : x * y = ((mx * my : ℤ) : ℝ) *
          (2 : ℝ) ^ (binadeExponent x + binadeExponent y + 2 - (p : ℤ) - (q : ℤ)) := by
        conv_lhs => rw [hxeq, hyeq]
        push_cast
        rw [show (mx : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) *
            ((my : ℝ) * (2 : ℝ) ^ (binadeExponent y + 1 - (q : ℤ))) =
            (mx : ℝ) * (my : ℝ) * ((2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) *
              (2 : ℝ) ^ (binadeExponent y + 1 - (q : ℤ))) by ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring
      rw [hprod]
      refine isBinaryFloat_int_mul_zpow_two (by omega) ?_ _
      calc (mx * my).natAbs = mx.natAbs * my.natAbs := Int.natAbs_mul mx my
        _ ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul hhix.le hhiy.le
        _ = 2 ^ (p + q) := (pow_add 2 p q).symm
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hpr

/-- Mixed-precision product incurs zero rounding error at precision `r` when `p + q ≤ r`. -/
theorem rnBinade_mul_eq_mul_of_add_le {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpr : p + q ≤ r)
    {x y : ℝ} (hx : IsBinaryFloat p x) (hy : IsBinaryFloat q y) :
    rnBinade r (x * y) = x * y :=
  rnBinade_eq_self_of_isBinaryFloat (by omega) (hx.mul_exact hp hq hpr hy)

end GridClosure

/-! ### Sterbenz's exact subtraction theorem and boundary sharpness -/

section Sterbenz

/-- **Sterbenz's theorem**: if `x` and `y` are precision-`p` binary floats (`1 ≤ p`) satisfying
`y / 2 ≤ x ≤ 2 * y`, then `x - y` is an exact precision-`p` binary float. -/
theorem IsBinaryFloat.sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    IsBinaryFloat p (x - y) := by
  rcases (by linarith : 0 ≤ y).eq_or_lt with rfl | hy_pos
  · rw [show x = 0 by linarith]; simp
  · have hx_pos : 0 < x := by linarith
    obtain ⟨mx, _, hhix, hxeq⟩ := hx.exists_significand_of_ne_zero hp hx_pos.ne'
    obtain ⟨my, _, hhiy, hyeq⟩ := hy.exists_significand_of_ne_zero hp hy_pos.ne'
    set ex : ℤ := binadeExponent x
    set ey : ℤ := binadeExponent y
    have hux_pos : (0 : ℝ) < (2 : ℝ) ^ (ex + 1 - (p : ℤ)) := by positivity
    have huy_pos : (0 : ℝ) < (2 : ℝ) ^ (ey + 1 - (p : ℤ)) := by positivity
    have hmx_pos : 0 < mx := by
      exact_mod_cast (pos_of_mul_pos_left (hxeq ▸ hx_pos) hux_pos.le)
    have hmy_pos : 0 < my := by
      exact_mod_cast (pos_of_mul_pos_left (hyeq ▸ hy_pos) huy_pos.le)
    have hmx_lt : mx < (2 ^ p : ℤ) := by
      have : (mx.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hhix
      omega
    have hmy_lt : my < (2 ^ p : ℤ) := by
      have : (my.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hhiy
      omega
    have hex_lo : ey - 1 ≤ ex := by
      have hy2 : y / 2 = y * (2 : ℝ) ^ (-1 : ℤ) := by norm_num; ring
      have hle := binadeExponent_mono_pos (by positivity) (hy2 ▸ hlo)
      rw [binadeExponent_mul_zpow_two hy_pos.ne' (-1)] at hle; omega
    have hex_hi : ex ≤ ey + 1 := by
      have h2y : 2 * y = y * (2 : ℝ) ^ (1 : ℤ) := by norm_num; ring
      have hle := binadeExponent_mono_pos hx_pos (h2y ▸ hhi)
      rw [binadeExponent_mul_zpow_two hy_pos.ne' 1] at hle; omega
    rcases (by omega : ex = ey ∨ ex = ey - 1 ∨ ex = ey + 1) with heq | hsub1 | hadd1
    · rw [show x - y = ((mx - my : ℤ) : ℝ) * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) by
        rw [hxeq, hyeq, heq]; push_cast; ring]
      exact isBinaryFloat_int_mul_zpow_two hp (by omega) _
    · have huy_eq : (2 : ℝ) ^ (ey + 1 - (p : ℤ)) = 2 * (2 : ℝ) ^ (ex + 1 - (p : ℤ)) := by
        rw [show ey + 1 - (p : ℤ) = 1 + (ex + 1 - (p : ℤ)) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have hm_le : my ≤ mx := by
        have hreal : (my : ℝ) * (2 : ℝ) ^ (ex + 1 - (p : ℤ)) ≤
            (mx : ℝ) * (2 : ℝ) ^ (ex + 1 - (p : ℤ)) := by
          calc (my : ℝ) * (2 : ℝ) ^ (ex + 1 - (p : ℤ)) = y / 2 := by rw [hyeq, huy_eq]; ring
            _ ≤ x := hlo
            _ = (mx : ℝ) * (2 : ℝ) ^ (ex + 1 - (p : ℤ)) := hxeq
        exact_mod_cast le_of_mul_le_mul_right hreal hux_pos
      rw [show x - y = ((mx - 2 * my : ℤ) : ℝ) * (2 : ℝ) ^ (ex + 1 - (p : ℤ)) by
        rw [hxeq, hyeq, huy_eq]; push_cast; ring]
      exact isBinaryFloat_int_mul_zpow_two hp (by omega) _
    · have hux_eq : (2 : ℝ) ^ (ex + 1 - (p : ℤ)) = 2 * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) := by
        rw [show ex + 1 - (p : ℤ) = 1 + (ey + 1 - (p : ℤ)) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have hm_le : mx ≤ my := by
        have hreal : (2 * (mx : ℝ)) * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) ≤
            (2 * (my : ℝ)) * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) := by
          calc (2 * (mx : ℝ)) * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) = x := by rw [hxeq, hux_eq]; ring
            _ ≤ 2 * y := hhi
            _ = (2 * (my : ℝ)) * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) := by rw [hyeq]; ring
        have h2m : 2 * (mx : ℝ) ≤ 2 * (my : ℝ) := le_of_mul_le_mul_right hreal huy_pos
        exact_mod_cast (by linarith : (mx : ℝ) ≤ (my : ℝ))
      rw [show x - y = ((2 * mx - my : ℤ) : ℝ) * (2 : ℝ) ^ (ey + 1 - (p : ℤ)) by
        rw [hxeq, hyeq, hux_eq]; push_cast; ring]
      exact isBinaryFloat_int_mul_zpow_two hp (by omega) _

/-- Benign cancellation under round-to-nearest-even: whenever `1 ≤ p`, `IsBinaryFloat p x`,
`IsBinaryFloat p y`, and `y / 2 ≤ x ≤ 2 * y`, `rnBinade p (x - y) = x - y`. -/
theorem rnBinade_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnBinade p (x - y) = x - y :=
  rnBinade_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Two-sided signed Sterbenz theorem: if `x` and `y` are precision-`p` floats (`1 ≤ p`) with
`|x - y| ≤ |x|` and `|x - y| ≤ |y|`, then `x - y` is an exact precision-`p` float. -/
theorem IsBinaryFloat.sub_of_abs_sub_le {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y)
    (hxle : |x - y| ≤ |x|) (hyle : |x - y| ≤ |y|) :
    IsBinaryFloat p (x - y) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_le] at hyle
    rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_le] at hxle
    exact hx.sub_of_sterbenz hp hy (by linarith) (by linarith)
  · rw [abs_of_neg hy0, abs_le] at hyle
    rw [abs_of_nonpos (by linarith : x ≤ 0), abs_le] at hxle
    simpa [sub_eq_add_neg, add_comm] using
      (hx.neg.sub_of_sterbenz hp hy.neg (by linarith) (by linarith)).neg

/-- Two-sided signed Sterbenz exactness under `rnBinade`: if `1 ≤ p`, `IsBinaryFloat p x`,
`IsBinaryFloat p y`, `|x - y| ≤ |x|`, and `|x - y| ≤ |y|`, then `rnBinade p (x - y) = x - y`. -/
theorem rnBinade_sub_eq_sub_of_abs_sub_le {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y)
    (hxle : |x - y| ≤ |x|) (hyle : |x - y| ≤ |y|) :
    rnBinade p (x - y) = x - y :=
  rnBinade_eq_self_of_isBinaryFloat hp (hx.sub_of_abs_sub_le hp hy hxle hyle)

/-- The floating-point predecessor `1 - unitRoundoff p` of `1` belongs to `IsBinaryFloat p`
for every `1 ≤ p`. -/
theorem isBinaryFloat_one_sub_unitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    IsBinaryFloat p (1 - unitRoundoff p) := by
  have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have h2p : 2 * 2 ^ (p - 1) = 2 ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  rw [isBinaryFloat_iff]
  refine Or.inr ⟨-1, ((2 ^ p - 1 : ℕ) : ℤ), by rw [Int.natAbs_natCast]; omega,
    by rw [Int.natAbs_natCast]; omega, ?_⟩
  rw [unitRoundoff_def, show (-1 : ℤ) + 1 - (p : ℤ) = -(p : ℤ) by ring, Int.cast_natCast,
    Nat.cast_sub (by omega : 1 ≤ 2 ^ p)]; push_cast
  rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero]

/-- `1 + unitRoundoff p` does not belong to `IsBinaryFloat p` for any `1 ≤ p`. -/
theorem not_isBinaryFloat_one_add_unitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsBinaryFloat p (1 + unitRoundoff p) := fun h ↦ by
  have hle := (isLeast_isBinaryFloat_one_add hp).2 ⟨unitRoundoff_pos p, h⟩
  linarith [machineEps_eq_two_mul_unitRoundoff p, unitRoundoff_pos p]

/-- Sharpness of Sterbenz's theorem up to 1 ULP: for every `1 ≤ p`, there exist precision-`p`
binary floats `x = 2` and `y = 1 - unitRoundoff p` such that `y / 2 ≤ x` and
`x = 2 * y + machineEps p` (exceeding `2 * y` by a single ULP), while `x - y` is not a
precision-`p` binary float. -/
theorem exists_not_isBinaryFloat_sub_outside_sterbenz {p : ℕ} (hp : 1 ≤ p) :
    ∃ x y : ℝ, IsBinaryFloat p x ∧ IsBinaryFloat p y ∧ y / 2 ≤ x ∧
      x = 2 * y + machineEps p ∧ ¬ IsBinaryFloat p (x - y) :=
  ⟨2, 1 - unitRoundoff p, by simpa using isBinaryFloat_zpow_two hp 1,
    isBinaryFloat_one_sub_unitRoundoff hp, by linarith [unitRoundoff_pos p],
    by rw [machineEps_eq_two_mul_unitRoundoff]; ring,
    by rw [show (2 : ℝ) - (1 - unitRoundoff p) = 1 + unitRoundoff p by ring]
       exact not_isBinaryFloat_one_add_unitRoundoff hp⟩

end Sterbenz

/-! ### IEEE-754 directed rounding modes and outward interval enclosures -/

section DirectedRounding

/-- IEEE-754 directed rounding toward `-∞` (`roundTowardNegative`) onto the radix-2 precision-`p`
floating-point grid. -/
noncomputable def rnDown (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x

theorem rnDown_def (p : ℕ) (x : ℝ) :
    rnDown p x = if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x := by rfl

@[simp, grind =] theorem rnDown_zero (p : ℕ) : rnDown p 0 = 0 := by simp [rnDown_def]

/-- Evaluation of `rnDown` on nonzero inputs. -/
theorem rnDown_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnDown p x = (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x := by simp [rnDown_def, hx]

/-- IEEE-754 directed rounding toward `+∞` (`roundTowardPositive`) onto the radix-2 precision-`p`
floating-point grid. -/
noncomputable def rnUp (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x

theorem rnUp_def (p : ℕ) (x : ℝ) :
    rnUp p x = if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x := by rfl

@[simp, grind =] theorem rnUp_zero (p : ℕ) : rnUp p 0 = 0 := by simp [rnUp_def]

/-- Evaluation of `rnUp` on nonzero inputs. -/
theorem rnUp_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnUp p x = (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x := by simp [rnUp_def, hx]

/-- IEEE-754 directed rounding toward `0` (`roundTowardZero` / truncation) onto the radix-2
precision-`p` floating-point grid. -/
noncomputable def rnZero (p : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then rnDown p x else rnUp p x

theorem rnZero_def (p : ℕ) (x : ℝ) :
    rnZero p x = if 0 ≤ x then rnDown p x else rnUp p x := by rfl

@[simp, grind =] theorem rnZero_zero (p : ℕ) : rnZero p 0 = 0 := by simp [rnZero_def]

/-- For `0 ≤ x`, `rnZero p x` agrees with `rnDown p x`. -/
theorem rnZero_of_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : rnZero p x = rnDown p x := by
  simp [rnZero_def, hx]

/-- For `x ≤ 0`, `rnZero p x` agrees with `rnUp p x`. -/
theorem rnZero_of_nonpos (p : ℕ) {x : ℝ} (hx : x ≤ 0) : rnZero p x = rnUp p x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · simp [rnZero_def, not_le.mpr hlt]

/-- Sign duality: rounding `-x` toward `+∞` negates rounding `x` toward `-∞`. -/
@[simp, grind =] theorem rnUp_neg (p : ℕ) (x : ℝ) : rnUp p (-x) = -rnDown p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rnUp_of_ne_zero p (neg_ne_zero.mpr hx), rnDown_of_ne_zero p hx,
      binadeUlp_neg, neg_div, Int.ceil_neg, Int.cast_neg, neg_mul]

/-- Sign duality: rounding `-x` toward `-∞` negates rounding `x` toward `+∞`. -/
@[simp, grind =] theorem rnDown_neg (p : ℕ) (x : ℝ) : rnDown p (-x) = -rnUp p x := by
  have h := rnUp_neg p (-x); rw [neg_neg] at h; linarith

/-- Oddness of truncation: `rnZero p (-x) = -rnZero p x`. -/
@[simp, grind =] theorem rnZero_neg (p : ℕ) (x : ℝ) : rnZero p (-x) = -rnZero p x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [rnZero_of_nonneg p (by linarith : 0 ≤ -x), rnZero_of_nonpos p hneg.le, rnDown_neg]
  · simp
  · rw [rnZero_of_nonpos p (by linarith : -x ≤ 0), rnZero_of_nonneg p hpos.le, rnUp_neg]

/-- Power-of-two scaling equivariance of `rnDown`. -/
theorem rnDown_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnDown p (x * (2 : ℝ) ^ k) = rnDown p x * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [rnDown_of_ne_zero p (mul_ne_zero hx hkpos.ne'), rnDown_of_ne_zero p hx,
      binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne', mul_assoc]

/-- Power-of-two scaling equivariance of `rnUp`. -/
theorem rnUp_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnUp p (x * (2 : ℝ) ^ k) = rnUp p x * (2 : ℝ) ^ k := by
  have h := rnDown_mul_zpow_two p (-x) k; rw [neg_mul, rnDown_neg, rnDown_neg] at h; linarith

/-- Power-of-two scaling equivariance of `rnZero`. -/
theorem rnZero_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnZero p (x * (2 : ℝ) ^ k) = rnZero p x * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [rnZero_of_nonneg p (mul_nonneg hx hkpos.le), rnZero_of_nonneg p hx, rnDown_mul_zpow_two]
  · rw [rnZero_of_nonpos p (mul_nonpos_of_nonpos_of_nonneg hx.le hkpos.le),
      rnZero_of_nonpos p hx.le, rnUp_mul_zpow_two]

/-- Lower enclosure bound: `rnDown p x ≤ x` for all `p` and `x`. -/
theorem rnDown_le (p : ℕ) (x : ℝ) : rnDown p x ≤ x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rnDown_of_ne_zero p hx, ← le_div_iff₀ (binadeUlp_pos p hx)]; exact Int.floor_le _

/-- Upper enclosure bound: `x ≤ rnUp p x` for all `p` and `x`. -/
theorem le_rnUp (p : ℕ) (x : ℝ) : x ≤ rnUp p x := by
  have h := rnDown_le p (-x); rw [rnDown_neg] at h; linarith

private lemma floor_le_roundEven_and_le_ceil (t : ℝ) :
    ⌊t⌋ ≤ roundEven t ∧ roundEven t ≤ ⌈t⌉ := by
  refine ⟨?_, ?_⟩
  · rw [roundEven_def]; split_ifs <;> omega
  · by_cases hint : Int.fract t = 0
    · have ht : t = (⌊t⌋ : ℝ) := by linarith [Int.floor_add_fract t]
      conv_lhs => rw [ht]
      conv_rhs => rw [ht]
      simp
    · have hceil : ⌈t⌉ = ⌊t⌋ + 1 := by
        have hfpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hint)
        rw [Int.ceil_eq_iff]; push_cast
        exact ⟨by linarith [Int.floor_add_fract t],
          by linarith [Int.floor_add_fract t, Int.fract_lt_one t]⟩
      rw [hceil, roundEven_def]; split_ifs <;> omega

/-- `rnDown p x ≤ rnBinade p x` for all `p` and `x`. -/
theorem rnDown_le_rnBinade (p : ℕ) (x : ℝ) : rnDown p x ≤ rnBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    rw [rnDown_of_ne_zero p hx, rnBinade_of_ne_zero p hx]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (floor_le_roundEven_and_le_ceil _).1) hu.le

/-- `rnBinade p x ≤ rnUp p x` for all `p` and `x`. -/
theorem rnBinade_le_rnUp (p : ℕ) (x : ℝ) : rnBinade p x ≤ rnUp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    rw [rnBinade_of_ne_zero p hx, rnUp_of_ne_zero p hx]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (floor_le_roundEven_and_le_ceil _).2) hu.le

/-- `rnDown p x ≤ rnZero p x` for all `p` and `x`. -/
theorem rnDown_le_rnZero (p : ℕ) (x : ℝ) : rnDown p x ≤ rnZero p x := by
  rw [rnZero_def]; split_ifs; · exact le_rfl
  exact le_trans (rnDown_le p x) (le_rnUp p x)

/-- `rnZero p x ≤ rnUp p x` for all `p` and `x`. -/
theorem rnZero_le_rnUp (p : ℕ) (x : ℝ) : rnZero p x ≤ rnUp p x := by
  rw [rnZero_def]; split_ifs; · exact le_trans (rnDown_le p x) (le_rnUp p x)
  exact le_rfl

/-- Strict 1-ULP error bound for `rnDown` at nonzero `x`: `x - rnDown p x < binadeUlp p x`. -/
theorem sub_rnDown_lt_binadeUlp (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x - rnDown p x < binadeUlp p x := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
  have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / binadeUlp p x)) hu
  rw [div_mul_cancel₀ _ hu.ne', add_mul, one_mul, ← rnDown_of_ne_zero p hx] at hmul; linarith

/-- Strict 1-ULP error bound for `rnUp` at nonzero `x`: `rnUp p x - x < binadeUlp p x`. -/
theorem rnUp_sub_lt_binadeUlp (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnUp p x - x < binadeUlp p x := by
  have h := sub_rnDown_lt_binadeUlp p (neg_ne_zero.mpr hx)
  rw [rnDown_neg, binadeUlp_neg] at h; linarith

/-- Faithful 1-ULP absolute error bound for `rnDown`: `|rnDown p x - x| ≤ binadeUlp p x`. -/
theorem abs_rnDown_sub_le_binadeUlp (p : ℕ) (x : ℝ) : |rnDown p x - x| ≤ binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_of_nonpos (by linarith [rnDown_le p x]), neg_sub]
    exact (sub_rnDown_lt_binadeUlp p hx).le

/-- Faithful 1-ULP absolute error bound for `rnUp`: `|rnUp p x - x| ≤ binadeUlp p x`. -/
theorem abs_rnUp_sub_le_binadeUlp (p : ℕ) (x : ℝ) : |rnUp p x - x| ≤ binadeUlp p x := by
  have h := abs_rnDown_sub_le_binadeUlp p (-x)
  rwa [rnDown_neg, binadeUlp_neg, show -rnUp p x - -x = -(rnUp p x - x) by ring, abs_neg] at h

/-- Faithful 1-ULP absolute error bound for `rnZero`: `|rnZero p x - x| ≤ binadeUlp p x`. -/
theorem abs_rnZero_sub_le_binadeUlp (p : ℕ) (x : ℝ) : |rnZero p x - x| ≤ binadeUlp p x := by
  rw [rnZero_def]; split_ifs; · exact abs_rnDown_sub_le_binadeUlp p x
  exact abs_rnUp_sub_le_binadeUlp p x

private lemma isFloatRound_of_abs_sub_le_binadeUlp {p : ℕ} {x r : ℝ} (h0 : x = 0 → r = 0)
    (herr : |r - x| ≤ binadeUlp p x) : IsFloatRound (machineEps p) x r := by
  by_cases hx : x = 0
  · rw [hx, h0 hx]; exact isFloatRound_self (machineEps_pos p).le 0
  · rw [isFloatRound_iff]
    refine ⟨(r - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx), machineEps_eq_two_mul_unitRoundoff]
    linarith [herr, half_binadeUlp_le_unitRoundoff_mul_abs p x]

/-- Relative error bridge: `rnDown p x` satisfies `IsFloatRound (machineEps p) x (rnDown p x)`. -/
theorem isFloatRound_rnDown (p : ℕ) (x : ℝ) : IsFloatRound (machineEps p) x (rnDown p x) :=
  isFloatRound_of_abs_sub_le_binadeUlp (fun h ↦ by simp [h]) (abs_rnDown_sub_le_binadeUlp p x)

/-- Relative error bridge: `rnUp p x` satisfies `IsFloatRound (machineEps p) x (rnUp p x)`. -/
theorem isFloatRound_rnUp (p : ℕ) (x : ℝ) : IsFloatRound (machineEps p) x (rnUp p x) :=
  isFloatRound_of_abs_sub_le_binadeUlp (fun h ↦ by simp [h]) (abs_rnUp_sub_le_binadeUlp p x)

/-- Relative error bridge: `rnZero p x` satisfies `IsFloatRound (machineEps p) x (rnZero p x)`. -/
theorem isFloatRound_rnZero (p : ℕ) (x : ℝ) : IsFloatRound (machineEps p) x (rnZero p x) :=
  isFloatRound_of_abs_sub_le_binadeUlp (fun h ↦ by simp [h]) (abs_rnZero_sub_le_binadeUlp p x)

private lemma rnDown_significand_bounds (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    -((2 ^ p : ℕ) : ℤ) ≤ ⌊x / binadeUlp p x⌋ ∧ ⌊x / binadeUlp p x⌋ < ((2 ^ p : ℕ) : ℤ) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
  have habs_lt : |x / binadeUlp p x| < (((2 ^ p : ℕ) : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos hu, div_lt_iff₀ hu, binadeUlp_of_ne_zero p hx]
    push_cast; rw [two_pow_mul_zpow]; exact abs_lt_zpow_binadeExponent_add_one hx
  rw [abs_lt] at habs_lt
  exact ⟨Int.le_floor.mpr (by rw [Int.cast_neg]; exact habs_lt.1.le),
    by exact_mod_cast (lt_of_le_of_lt (Int.floor_le _) habs_lt.2)⟩

/-- `rnDown p x` always lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnDown {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnDown p x) := by
  by_cases hx : x = 0
  · simp [hx]
  · set m : ℤ := ⌊x / binadeUlp p x⌋
    obtain ⟨hlo, hhi⟩ := rnDown_significand_bounds p hx
    have heq : rnDown p x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
      rw [rnDown_of_ne_zero p hx]; change (m : ℝ) * binadeUlp p x = _
      rw [binadeUlp_of_ne_zero p hx]
    rw [heq]; exact isBinaryFloat_int_mul_zpow_two hp (by omega) _

/-- `rnUp p x` always lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnUp {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnUp p x) := by
  have h := (isBinaryFloat_rnDown hp (-x)).neg; rwa [rnDown_neg, neg_neg] at h

/-- `rnZero p x` always lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnZero {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnZero p x) := by
  rw [rnZero_def]; split_ifs; · exact isBinaryFloat_rnDown hp x
  exact isBinaryFloat_rnUp hp x

/-- Extremal characterization of `rnDown`: for `1 ≤ p`, `rnDown p x` is the greatest precision-`p`
binary float less than or equal to `x`. -/
theorem isGreatest_rnDown {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsGreatest {f : ℝ | IsBinaryFloat p f ∧ f ≤ x} (rnDown p x) := by
  refine ⟨⟨isBinaryFloat_rnDown hp x, rnDown_le p x⟩, ?_⟩
  rintro f ⟨hf, hfx⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hf_neg : f < 0 := lt_of_le_of_lt hfx hx_neg
    have hux : 0 < binadeUlp p x := binadeUlp_pos p hx_neg.ne
    have hex_le : binadeExponent x ≤ binadeExponent f := by
      have h := binadeExponent_mono_pos (neg_pos.mpr hx_neg) (neg_le_neg hfx)
      rwa [binadeExponent_neg, binadeExponent_neg] at h
    rcases hex_le.eq_or_lt with heq | hlt
    · obtain ⟨mf, _, _, hfeq⟩ := hf.exists_significand_of_ne_zero hp hf_neg.ne
      rw [← heq, ← binadeUlp_of_ne_zero p hx_neg.ne] at hfeq
      have hmf_le : mf ≤ ⌊x / binadeUlp p x⌋ :=
        Int.le_floor.mpr ((le_div_iff₀ hux).mpr (hfeq ▸ hfx))
      rw [hfeq, rnDown_of_ne_zero p hx_neg.ne]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmf_le) hux.le
    · have hrn_ge : -(2 : ℝ) ^ (binadeExponent x + 1) ≤ rnDown p x := by
        set m : ℤ := ⌊x / binadeUlp p x⌋
        have hlo : -((2 ^ p : ℕ) : ℤ) ≤ m := (rnDown_significand_bounds p hx_neg.ne).1
        have heq : rnDown p x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
          rw [rnDown_of_ne_zero p hx_neg.ne]; change (m : ℝ) * binadeUlp p x = _
          rw [binadeUlp_of_ne_zero p hx_neg.ne]
        rw [heq, ← two_pow_mul_zpow p (binadeExponent x), ← neg_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
      have hf_le : f ≤ -(2 : ℝ) ^ (binadeExponent x + 1) := by
        have h1 : (2 : ℝ) ^ (binadeExponent x + 1) ≤ (2 : ℝ) ^ binadeExponent f :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have h2 := zpow_binadeExponent_le_abs hf_neg.ne
        rw [abs_of_neg hf_neg] at h2; linarith
      exact le_trans hf_le hrn_ge
  · simpa using hfx
  · have hux : 0 < binadeUlp p x := binadeUlp_pos p hx_pos.ne'
    have hrn_ge : (2 : ℝ) ^ binadeExponent x ≤ rnDown p x := by
      have hlo_t : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ x / binadeUlp p x := by
        rw [le_div_iff₀ hux, binadeUlp_of_ne_zero p hx_pos.ne']
        push_cast
        rw [two_pow_pred_mul_zpow hp]
        simpa [abs_of_pos hx_pos] using zpow_binadeExponent_le_abs hx_pos.ne'
      have hm_lo : (2 ^ (p - 1) : ℤ) ≤ ⌊x / binadeUlp p x⌋ := Int.le_floor.mpr hlo_t
      rw [rnDown_of_ne_zero p hx_pos.ne', ← two_pow_pred_mul_zpow hp (binadeExponent x),
        ← binadeUlp_of_ne_zero p hx_pos.ne']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_lo) hux.le
    rcases le_or_gt f 0 with hf_np | hf_pos
    · exact le_trans hf_np (le_trans (by positivity) hrn_ge)
    · have hex_le : binadeExponent f ≤ binadeExponent x := binadeExponent_mono_pos hf_pos hfx
      rcases hex_le.eq_or_lt with heq | hlt
      · obtain ⟨mf, _, _, hfeq⟩ := hf.exists_significand_of_ne_zero hp hf_pos.ne'
        rw [heq, ← binadeUlp_of_ne_zero p hx_pos.ne'] at hfeq
        have hmf_le : mf ≤ ⌊x / binadeUlp p x⌋ :=
          Int.le_floor.mpr ((le_div_iff₀ hux).mpr (hfeq ▸ hfx))
        rw [hfeq, rnDown_of_ne_zero p hx_pos.ne']
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmf_le) hux.le
      · calc f ≤ (2 : ℝ) ^ (binadeExponent f + 1) :=
              (by simpa [abs_of_pos hf_pos] using abs_lt_zpow_binadeExponent_add_one hf_pos.ne' :
                f < _).le
          _ ≤ (2 : ℝ) ^ binadeExponent x :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          _ ≤ rnDown p x := hrn_ge

/-- Extremal characterization of `rnUp`: for `1 ≤ p`, `rnUp p x` is the least precision-`p`
binary float greater than or equal to `x`. -/
theorem isLeast_rnUp {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsLeast {f : ℝ | IsBinaryFloat p f ∧ x ≤ f} (rnUp p x) := by
  refine ⟨⟨isBinaryFloat_rnUp hp x, le_rnUp p x⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
  have h := (isGreatest_rnDown hp (-x)).2 ⟨hf.neg, neg_le_neg hxf⟩
  rw [rnDown_neg] at h; linarith

/-- Galois-connection inequality for `rnDown` (`1 ≤ p`): for `IsBinaryFloat p f`,
`f ≤ rnDown p x ↔ f ≤ x`. -/
theorem le_rnDown_iff {p : ℕ} (hp : 1 ≤ p) {f x : ℝ} (hf : IsBinaryFloat p f) :
    f ≤ rnDown p x ↔ f ≤ x :=
  ⟨fun h ↦ le_trans h (rnDown_le p x), fun h ↦ (isGreatest_rnDown hp x).2 ⟨hf, h⟩⟩

/-- Galois-connection inequality for `rnUp` (`1 ≤ p`): for `IsBinaryFloat p f`,
`rnUp p x ≤ f ↔ x ≤ f`. -/
theorem rnUp_le_iff {p : ℕ} (hp : 1 ≤ p) {x f : ℝ} (hf : IsBinaryFloat p f) :
    rnUp p x ≤ f ↔ x ≤ f :=
  ⟨fun h ↦ le_trans (le_rnUp p x) h, fun h ↦ (isLeast_rnUp hp x).2 ⟨hf, h⟩⟩

/-- Every precision-`p` binary float is a fixed point of `rnDown p` (`1 ≤ p`). -/
theorem rnDown_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    rnDown p x = x :=
  le_antisymm (rnDown_le p x) ((isGreatest_rnDown hp x).2 ⟨hx, le_rfl⟩)

/-- Fixed-point characterization for `rnDown p` (`1 ≤ p`). -/
theorem rnDown_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} : rnDown p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_rnDown hp x, rnDown_eq_self_of_isBinaryFloat hp⟩

/-- `rnDown p` is idempotent whenever `1 ≤ p`. -/
theorem rnDown_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnDown p (rnDown p x) = rnDown p x :=
  rnDown_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnDown hp x)

/-- Every precision-`p` binary float is a fixed point of `rnUp p` (`1 ≤ p`). -/
theorem rnUp_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    rnUp p x = x :=
  le_antisymm ((isLeast_rnUp hp x).2 ⟨hx, le_rfl⟩) (le_rnUp p x)

/-- Fixed-point characterization for `rnUp p` (`1 ≤ p`). -/
theorem rnUp_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} : rnUp p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_rnUp hp x, rnUp_eq_self_of_isBinaryFloat hp⟩

/-- `rnUp p` is idempotent whenever `1 ≤ p`. -/
theorem rnUp_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnUp p (rnUp p x) = rnUp p x :=
  rnUp_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnUp hp x)

/-- Every precision-`p` binary float is a fixed point of `rnZero p` (`1 ≤ p`). -/
theorem rnZero_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    rnZero p x = x := by
  rw [rnZero_def]; split_ifs; · exact rnDown_eq_self_of_isBinaryFloat hp hx
  exact rnUp_eq_self_of_isBinaryFloat hp hx

/-- Fixed-point characterization for `rnZero p` (`1 ≤ p`). -/
theorem rnZero_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} : rnZero p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_rnZero hp x, rnZero_eq_self_of_isBinaryFloat hp⟩

/-- `rnZero p` is idempotent whenever `1 ≤ p`. -/
theorem rnZero_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnZero p (rnZero p x) = rnZero p x :=
  rnZero_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnZero hp x)

/-- `rnDown p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnDown_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnDown p) :=
  fun x _ hxy ↦ (isGreatest_rnDown hp _).2 ⟨isBinaryFloat_rnDown hp x, le_trans (rnDown_le p x) hxy⟩

/-- `rnUp p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnUp_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnUp p) :=
  fun _ y hxy ↦ (isLeast_rnUp hp _).2 ⟨isBinaryFloat_rnUp hp y, le_trans hxy (le_rnUp p y)⟩

/-- `rnZero p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnZero_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnZero p) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [rnZero_of_nonneg p hx0, rnZero_of_nonneg p (le_trans hx0 hxy)]
    exact rnDown_mono hp hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · rw [rnZero_of_nonpos p hx0.le, rnZero_of_nonpos p hy0]
      exact rnUp_mono hp hxy
    · rw [rnZero_of_nonpos p hx0.le, rnZero_of_nonneg p hy0.le]
      calc rnUp p x ≤ rnUp p 0 := rnUp_mono hp hx0.le
        _ = rnDown p 0 := by simp
        _ ≤ rnDown p y := rnDown_mono hp hy0.le

/-- Sterbenz exactness under `rnDown`: for `1 ≤ p`, `IsBinaryFloat p x`, `IsBinaryFloat p y`, and
`y / 2 ≤ x ≤ 2 * y`, `rnDown p (x - y) = x - y`. -/
theorem rnDown_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnDown p (x - y) = x - y :=
  rnDown_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Sterbenz exactness under `rnUp`: for `1 ≤ p`, `IsBinaryFloat p x`, `IsBinaryFloat p y`, and
`y / 2 ≤ x ≤ 2 * y`, `rnUp p (x - y) = x - y`. -/
theorem rnUp_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnUp p (x - y) = x - y :=
  rnUp_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Sterbenz exactness under `rnZero`: for `1 ≤ p`, `IsBinaryFloat p x`, `IsBinaryFloat p y`, and
`y / 2 ≤ x ≤ 2 * y`, `rnZero p (x - y) = x - y`. -/
theorem rnZero_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnZero p (x - y) = x - y :=
  rnZero_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Ordering invariant for outward-rounded endpoints: `lo ≤ hi` implies
`rnDown p lo ≤ rnUp p hi`. -/
theorem rnDown_le_rnUp_of_le (p : ℕ) {lo hi : ℝ} (h : lo ≤ hi) : rnDown p lo ≤ rnUp p hi :=
  le_trans (rnDown_le p lo) (le_trans h (le_rnUp p hi))

/-- Outward-rounded endpoint soundness: for `lo ≤ hi`, `[rnDown p lo, rnUp p hi]` encloses
`Set.Icc lo hi`. -/
theorem mem_mk_rnDown_rnUp_of_mem_Icc (p : ℕ) {lo hi x : ℝ} (h : lo ≤ hi)
    (hx : x ∈ Set.Icc lo hi) :
    (NumericalAnalysis.RealInterval.mk (rnDown p lo) (rnUp p hi)
      (rnDown_le_rnUp_of_le p h)).mem x :=
  ⟨le_trans (rnDown_le p lo) hx.1, le_trans hx.2 (le_rnUp p hi)⟩

/-- Outward-rounded precision-`p` floating-point interval `[rnDown p I.lo, rnUp p I.hi]` enclosing
a real closed interval `I`. -/
noncomputable def outwardInterval (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    NumericalAnalysis.RealInterval :=
  ⟨rnDown p I.lo, rnUp p I.hi, rnDown_le_rnUp_of_le p I.le⟩

theorem outwardInterval_def (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    outwardInterval p I = ⟨rnDown p I.lo, rnUp p I.hi, rnDown_le_rnUp_of_le p I.le⟩ := by rfl

@[simp, grind =] theorem outwardInterval_lo (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    (outwardInterval p I).lo = rnDown p I.lo := by rfl

@[simp, grind =] theorem outwardInterval_hi (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    (outwardInterval p I).hi = rnUp p I.hi := by rfl

/-- Soundness of outward interval rounding: `outwardInterval p I` encloses every `x` in `I`. -/
theorem mem_outwardInterval_of_mem (p : ℕ) {I : NumericalAnalysis.RealInterval} {x : ℝ}
    (hx : I.mem x) : (outwardInterval p I).mem x :=
  ⟨le_trans (rnDown_le p I.lo) hx.1, le_trans hx.2 (le_rnUp p I.hi)⟩

/-- The lower endpoint of `outwardInterval p I` lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_outwardInterval_lo {p : ℕ} (hp : 1 ≤ p)
    (I : NumericalAnalysis.RealInterval) : IsBinaryFloat p (outwardInterval p I).lo :=
  isBinaryFloat_rnDown hp I.lo

/-- The upper endpoint of `outwardInterval p I` lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_outwardInterval_hi {p : ℕ} (hp : 1 ≤ p)
    (I : NumericalAnalysis.RealInterval) : IsBinaryFloat p (outwardInterval p I).hi :=
  isBinaryFloat_rnUp hp I.hi

/-- Tightness of `outwardInterval`: for `1 ≤ p`, any interval `J` with precision-`p` float
endpoints enclosing `I` satisfies `J.lo ≤ (outwardInterval p I).lo` and
`(outwardInterval p I).hi ≤ J.hi`. -/
theorem outwardInterval_tight {p : ℕ} (hp : 1 ≤ p) {I J : NumericalAnalysis.RealInterval}
    (hlo : IsBinaryFloat p J.lo) (hhi : IsBinaryFloat p J.hi)
    (hsub : ∀ x : ℝ, I.mem x → J.mem x) :
    J.lo ≤ (outwardInterval p I).lo ∧ (outwardInterval p I).hi ≤ J.hi :=
  ⟨(le_rnDown_iff hp hlo).mpr (hsub I.lo I.mem_lo).1,
    (rnUp_le_iff hp hhi).mpr (hsub I.hi I.mem_hi).2⟩

end DirectedRounding

/-! ### Fused multiply-add (`fma`) and error-free multiplication (`twoProdFMA`) -/

section FMA

/-- IEEE-754 fused multiply-add (`FMA`) at radix-2 precision `p`: evaluates `a * b + c` exactly in
`ℝ` and applies a single round-to-nearest-even projection `rnBinade p`. -/
noncomputable def fma (p : ℕ) (a b c : ℝ) : ℝ := rnBinade p (a * b + c)

theorem fma_def (p : ℕ) (a b c : ℝ) : fma p a b c = rnBinade p (a * b + c) := by rfl

@[simp, grind =] theorem fma_zero_left (p : ℕ) (b c : ℝ) : fma p 0 b c = rnBinade p c := by
  simp [fma_def]

@[simp, grind =] theorem fma_zero_right (p : ℕ) (a c : ℝ) : fma p a 0 c = rnBinade p c := by
  simp [fma_def]

@[simp, grind =] theorem fma_add_zero (p : ℕ) (a b : ℝ) : fma p a b 0 = rnBinade p (a * b) := by
  simp [fma_def]

/-- Multiplicative commutativity in the first two arguments of `fma`. -/
theorem fma_comm (p : ℕ) (a b c : ℝ) : fma p a b c = fma p b a c := by
  rw [fma_def, fma_def, mul_comm]

@[simp, grind =] theorem fma_neg_left_neg (p : ℕ) (a b c : ℝ) :
    fma p (-a) b (-c) = -fma p a b c := by
  rw [fma_def, fma_def, show -a * b + -c = -(a * b + c) by ring, rnBinade_neg]

/-- `fma p a b c` always belongs to `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_fma {p : ℕ} (hp : 1 ≤ p) (a b c : ℝ) : IsBinaryFloat p (fma p a b c) :=
  isBinaryFloat_rnBinade hp (a * b + c)

/-- `fma p a b c` rounds `a * b + c` with single-rounding relative error `unitRoundoff p`. -/
theorem isFloatRound_fma (p : ℕ) (a b c : ℝ) :
    IsFloatRound (unitRoundoff p) (a * b + c) (fma p a b c) :=
  isFloatRound_rnBinade p (a * b + c)

/-- FMA-based multiplication error-free transformation returning `(s, e)` with
`s = rnBinade p (a * b)` and `e = fma p a b (-s)`. -/
noncomputable def twoProdFMA (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  (rnBinade p (a * b), fma p a b (-rnBinade p (a * b)))

theorem twoProdFMA_def (p : ℕ) (a b : ℝ) :
    twoProdFMA p a b = (rnBinade p (a * b), fma p a b (-rnBinade p (a * b))) := by rfl

@[simp, grind =] theorem twoProdFMA_fst (p : ℕ) (a b : ℝ) :
    (twoProdFMA p a b).1 = rnBinade p (a * b) := by rfl

@[simp, grind =] theorem twoProdFMA_snd (p : ℕ) (a b : ℝ) :
    (twoProdFMA p a b).2 = fma p a b (-rnBinade p (a * b)) := by rfl

/-- Exactness of the product rounding residual: for `1 ≤ p` and precision-`p` binary floats `a, b`,
the exact rounding residual `a * b - rnBinade p (a * b)` is itself an exact precision-`p` binary
float. -/
theorem isBinaryFloat_mul_sub_rnBinade_mul {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (a * b - rnBinade p (a * b)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · obtain ⟨ma, hloa, hhia, haeq⟩ := ha.exists_significand_of_ne_zero hp ha0
      obtain ⟨mb, hlob, hhib, hbeq⟩ := hb.exists_significand_of_ne_zero hp hb0
      set ea : ℤ := binadeExponent a
      set eb : ℤ := binadeExponent b
      set d : ℤ := ea + eb + 2 - 2 * (p : ℤ)
      have hprod_eq : a * b = ((ma * mb : ℤ) : ℝ) * (2 : ℝ) ^ d := by
        conv_lhs => rw [haeq, hbeq]
        push_cast
        rw [show (ma : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) *
            ((mb : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ))) =
            (ma : ℝ) * (mb : ℝ) * ((2 : ℝ) ^ (ea + 1 - (p : ℤ)) *
              (2 : ℝ) ^ (eb + 1 - (p : ℤ))) by ring, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; omega
      rcases hp.eq_or_lt with rfl | hp2
      · have hab_fl : IsBinaryFloat 1 (a * b) := by
          rw [hprod_eq]
          refine isBinaryFloat_int_mul_zpow_two le_rfl ?_ d
          rw [Int.natAbs_mul, show ma.natAbs = 1 by omega, show mb.natAbs = 1 by omega]; norm_num
        rw [rnBinade_eq_self_of_isBinaryFloat le_rfl hab_fl, sub_self]; exact isBinaryFloat_zero 1
      · have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hab_lo : (2 : ℝ) ^ (ea + eb) ≤ |a * b| := by
          rw [abs_mul, zpow_add₀ h2ne]
          exact mul_le_mul (zpow_binadeExponent_le_abs ha0) (zpow_binadeExponent_le_abs hb0)
            (by positivity) (by positivity)
        have hab_hi : |a * b| < (2 : ℝ) ^ (ea + eb + 2) := by
          rw [abs_mul, show ea + eb + 2 = (ea + 1) + (eb + 1) by ring, zpow_add₀ h2ne]
          exact mul_lt_mul'' (abs_lt_zpow_binadeExponent_add_one ha0)
            (abs_lt_zpow_binadeExponent_add_one hb0) (abs_nonneg a) (abs_nonneg b)
        have hexp_lo : ea + eb ≤ binadeExponent (a * b) := by
          by_contra hlt; have h1 := abs_lt_zpow_binadeExponent_add_one hab0
          have h2 : (2 : ℝ) ^ (binadeExponent (a * b) + 1) ≤ (2 : ℝ) ^ (ea + eb) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          linarith
        have hexp_hi : binadeExponent (a * b) ≤ ea + eb + 1 := by
          by_contra hgt; have h1 := zpow_binadeExponent_le_abs hab0
          have h2 : (2 : ℝ) ^ (ea + eb + 2) ≤ (2 : ℝ) ^ binadeExponent (a * b) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          linarith
        obtain ⟨s, hs1, hsp, hs_eq⟩ : ∃ s : ℕ, 1 ≤ s ∧ s ≤ p ∧
            binadeExponent (a * b) + 1 - (p : ℤ) = d + (s : ℤ) := by
          rcases (by omega : binadeExponent (a * b) = ea + eb ∨
              binadeExponent (a * b) = ea + eb + 1) with h0 | h1
          · exact ⟨p - 1, by omega, by omega, by omega⟩
          · exact ⟨p, by omega, le_rfl, by omega⟩
        have hd_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hulp_eq : binadeUlp p (a * b) = ((2 ^ s : ℤ) : ℝ) * (2 : ℝ) ^ d := by
          rw [binadeUlp_of_ne_zero p hab0, hs_eq, add_comm d, zpow_add₀ h2ne, zpow_natCast]
          push_cast; rfl
        set q : ℤ := roundEven ((a * b) / binadeUlp p (a * b))
        set K : ℤ := ma * mb - q * (2 ^ s : ℤ)
        have hres_eq : a * b - rnBinade p (a * b) = (K : ℝ) * (2 : ℝ) ^ d := by
          rw [rnBinade_of_ne_zero p hab0]
          change a * b - (q : ℝ) * binadeUlp p (a * b) = (K : ℝ) * (2 : ℝ) ^ d
          rw [hulp_eq, hprod_eq]; push_cast [K]; ring
        have hhalf_ulp : binadeUlp p (a * b) / 2 = ((2 ^ (s - 1) : ℕ) : ℝ) * (2 : ℝ) ^ d := by
          rw [hulp_eq]; push_cast
          have hpow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          rw [hpow]; ring
        have hK_le : |(K : ℝ)| ≤ ((2 ^ (s - 1) : ℕ) : ℝ) := by
          have herr := abs_rnBinade_sub_le_half_ulp p (a * b)
          rw [abs_sub_comm, hres_eq, abs_mul, abs_of_pos hd_pos, hhalf_ulp] at herr
          exact le_of_mul_le_mul_right herr hd_pos
        have hK_nat : K.natAbs ≤ 2 ^ p := by
          have h1 : (K.natAbs : ℝ) ≤ ((2 ^ (s - 1) : ℕ) : ℝ) := by
            rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          exact le_trans (by exact_mod_cast h1) (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [hres_eq]; exact isBinaryFloat_int_mul_zpow_two hp hK_nat d

/-- Exact error recovery via FMA: for `1 ≤ p` and `IsBinaryFloat p a`, `IsBinaryFloat p b`,
`fma p a b (-rnBinade p (a * b)) = a * b - rnBinade p (a * b)`. -/
theorem fma_neg_rnBinade_mul {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    fma p a b (-rnBinade p (a * b)) = a * b - rnBinade p (a * b) := by
  rw [fma_def, ← sub_eq_add_neg]
  exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_mul_sub_rnBinade_mul hp ha hb)

/-- Error-free multiplication decomposition: for `1 ≤ p` and `IsBinaryFloat p a`,
`IsBinaryFloat p b`, `rnBinade p (a * b) + fma p a b (-rnBinade p (a * b)) = a * b`. -/
theorem rnBinade_mul_add_fma_neg_rnBinade_mul {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    rnBinade p (a * b) + fma p a b (-rnBinade p (a * b)) = a * b := by
  rw [fma_neg_rnBinade_mul hp ha hb]; ring

/-- Half-ULP magnitude bound on the FMA product error term (`1 ≤ p`). -/
theorem abs_fma_neg_rnBinade_mul_le_half_ulp {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |fma p a b (-rnBinade p (a * b))| ≤ binadeUlp p (a * b) / 2 := by
  rw [fma_neg_rnBinade_mul hp ha hb, abs_sub_comm]; exact abs_rnBinade_sub_le_half_ulp p (a * b)

/-- Unit-roundoff relative magnitude bound on the FMA product error term (`1 ≤ p`). -/
theorem abs_fma_neg_rnBinade_mul_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |fma p a b (-rnBinade p (a * b))| ≤ unitRoundoff p * |a * b| :=
  le_trans (abs_fma_neg_rnBinade_mul_le_half_ulp hp ha hb)
    (half_binadeUlp_le_unitRoundoff_mul_abs p (a * b))

/-- The leading component `(twoProdFMA p a b).1` belongs to `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_twoProdFMA_fst {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    IsBinaryFloat p (twoProdFMA p a b).1 := isBinaryFloat_rnBinade hp (a * b)

/-- The error component `(twoProdFMA p a b).2` belongs to `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_twoProdFMA_snd {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    IsBinaryFloat p (twoProdFMA p a b).2 := isBinaryFloat_fma hp a b (-rnBinade p (a * b))

/-- Exact sum identity `(twoProdFMA p a b).1 + (twoProdFMA p a b).2 = a * b` for precision-`p`
binary floats `a, b` (`1 ≤ p`). -/
theorem twoProdFMA_fst_add_snd {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (twoProdFMA p a b).1 + (twoProdFMA p a b).2 = a * b :=
  rnBinade_mul_add_fma_neg_rnBinade_mul hp ha hb

/-- Half-ULP bound on `(twoProdFMA p a b).2` for precision-`p` floats `a, b` (`1 ≤ p`). -/
theorem abs_twoProdFMA_snd_le_half_ulp {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |(twoProdFMA p a b).2| ≤ binadeUlp p (a * b) / 2 :=
  abs_fma_neg_rnBinade_mul_le_half_ulp hp ha hb

/-- Relative error bound on `(twoProdFMA p a b).2` for precision-`p` floats `a, b` (`1 ≤ p`). -/
theorem abs_twoProdFMA_snd_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |(twoProdFMA p a b).2| ≤ unitRoundoff p * |a * b| := abs_fma_neg_rnBinade_mul_le hp ha hb

end FMA

end FloatingPoint
