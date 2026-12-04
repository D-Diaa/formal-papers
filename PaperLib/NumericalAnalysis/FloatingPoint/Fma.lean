module

public import PaperLib.NumericalAnalysis.FloatingPoint.ExactSub

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Fused Multiply-Add, Error-Free Multiplication, and Kahan's `ab - cd` Algorithm

This module develops IEEE-754 fused multiply-add (FMA) arithmetic on the radix-2 precision-$p$
floating-point grid, the Boldo–Muller / Dekker error-free transformation of floating-point
multiplication (`TwoProd` via FMA), and Kahan's FMA algorithm for accurate evaluation of
$a b - c d$ with sharp ULP and relative error bounds and worst-case attainment (Jeannerod, Louvet,
and Muller 2013):

1. **IEEE-754 fused multiply-add (`fmaBinade`)**: single-rounding evaluation
   $\mathrm{rn}_p(a b + c)$, symmetry and zero-input `@[simp, grind =]` rules, grid membership,
   half-ULP and `IsFloatRound` error bounds, and exactness on `IsBinaryFloat p`.
2. **Error-free transformation of multiplication (`TwoProd` via FMA)**: for $p \ge 1$ and
   $a, b \in \mathbb{F}_p$, the rounding residual $a b - \mathrm{rn}_p(a b)$ lies in
   $\mathbb{F}_p$ (`isBinaryFloat_mul_sub_rnBinade`, `isBinaryFloat_mul_add_rnBinade_neg`), so a
   single FMA recovers it without error (`fmaBinade_mul_sub_rnBinade_eq`,
   `fmaBinade_mul_add_rnBinade_neg_eq`, `rnBinade_mul_add_fmaBinade_eq`).
3. **Kahan's `ab - cd` algorithm (`kahanAbMinusCd`)**: given $w = \mathrm{rn}_p(-c d)$, computes
   $\mathrm{rn}_p(\mathrm{fma}_p(a, b, w) - \mathrm{fma}_p(c, d, w))$, with operand-swap and sign
   symmetries and exact cancellation when $a b = c d$.
4. **Jeannerod–Louvet–Muller error bounds and attainment**: for $p \ge 2$ and
   $a, b, c, d \in \mathbb{F}_p$, the absolute error of `kahanAbMinusCd` is at most
   $\frac{3}{2}\,\mathrm{ulp}_p(a b - c d)$ (`abs_kahanAbMinusCd_sub_le_three_halves_ulp`) and at
   most $2 u_p |a b - c d|$ (`abs_kahanAbMinusCd_sub_le_two_mul_unitRoundoff`), and for every
   $p \ge 3$ the $\frac{3}{2}\,\mathrm{ulp}_p$ bound is attained with equality on explicit inputs in
   $\mathbb{F}_p$ (`exists_kahanAbMinusCd_err_eq_three_halves_ulp`).

## Main declarations

- `FloatingPoint.fmaBinade`, `FloatingPoint.fmaBinade_def`, `FloatingPoint.fmaBinade_comm`,
  `FloatingPoint.fmaBinade_neg`, `FloatingPoint.fmaBinade_neg_right`,
  `FloatingPoint.fmaBinade_zero_left`, `FloatingPoint.fmaBinade_zero_right`,
  `FloatingPoint.fmaBinade_add_zero`, `FloatingPoint.isBinaryFloat_fmaBinade`,
  `FloatingPoint.abs_fmaBinade_sub_le_half_ulp`, `FloatingPoint.isFloatRound_fmaBinade`,
  `FloatingPoint.fmaBinade_eq_self_of_isBinaryFloat`, `FloatingPoint.fmaBinade_eq_self_iff`.
- `FloatingPoint.isBinaryFloat_mul_sub_rnBinade`,
  `FloatingPoint.isBinaryFloat_mul_add_rnBinade_neg`,
  `FloatingPoint.fmaBinade_mul_sub_rnBinade_eq`,
  `FloatingPoint.fmaBinade_mul_add_rnBinade_neg_eq`,
  `FloatingPoint.rnBinade_mul_add_fmaBinade_eq`.
- `FloatingPoint.kahanAbMinusCd`, `FloatingPoint.kahanAbMinusCd_def`,
  `FloatingPoint.isBinaryFloat_kahanAbMinusCd`, `FloatingPoint.kahanAbMinusCd_swap_left`,
  `FloatingPoint.kahanAbMinusCd_swap_right`, `FloatingPoint.kahanAbMinusCd_neg`,
  `FloatingPoint.kahanAbMinusCd_eq_zero_of_mul_eq`.
- `FloatingPoint.fma_exact_or_abs_le_of_binadeExponent_ge`,
  `FloatingPoint.abs_kahanAbMinusCd_sub_le_three_halves_ulp`,
  `FloatingPoint.abs_kahanAbMinusCd_sub_le_two_mul_unitRoundoff`,
  `FloatingPoint.exists_kahanAbMinusCd_err_eq_three_halves_ulp`,
  `FloatingPoint.exists_kahanAbMinusCd_err_eq_three_halves_ulp_binary16`,
  `FloatingPoint.exists_kahanAbMinusCd_err_eq_three_halves_ulp_binary32`,
  `FloatingPoint.exists_kahanAbMinusCd_err_eq_three_halves_ulp_binary64`.
-/

public section

namespace FloatingPoint

/-! ### IEEE-754 fused multiply-add (`fmaBinade`) -/

section Fma

/-- IEEE-754 fused multiply-add `rn_p(a * b + c)` in radix-2 precision `p`, computing `a * b + c`
with a single round-to-nearest ties-to-even rounding. -/
noncomputable def fmaBinade (p : ℕ) (a b c : ℝ) : ℝ :=
  rnBinade p (a * b + c)

theorem fmaBinade_def (p : ℕ) (a b c : ℝ) :
    fmaBinade p a b c = rnBinade p (a * b + c) := by rfl

/-- Commutativity of the multiplied operands in `fmaBinade`. -/
theorem fmaBinade_comm (p : ℕ) (a b c : ℝ) :
    fmaBinade p a b c = fmaBinade p b a c := by
  rw [fmaBinade_def, fmaBinade_def, mul_comm]

@[simp, grind =] theorem fmaBinade_neg (p : ℕ) (a b c : ℝ) :
    fmaBinade p (-a) b (-c) = -fmaBinade p a b c := by
  rw [fmaBinade_def, fmaBinade_def, show -a * b + -c = -(a * b + c) by ring, rnBinade_neg]

@[simp, grind =] theorem fmaBinade_neg_right (p : ℕ) (a b c : ℝ) :
    fmaBinade p a (-b) (-c) = -fmaBinade p a b c := by
  rw [fmaBinade_def, fmaBinade_def, show a * -b + -c = -(a * b + c) by ring, rnBinade_neg]

@[simp, grind =] theorem fmaBinade_zero_left (p : ℕ) (b c : ℝ) :
    fmaBinade p 0 b c = rnBinade p c := by
  rw [fmaBinade_def, zero_mul, zero_add]

@[simp, grind =] theorem fmaBinade_zero_right (p : ℕ) (a c : ℝ) :
    fmaBinade p a 0 c = rnBinade p c := by
  rw [fmaBinade_def, mul_zero, zero_add]

@[simp, grind =] theorem fmaBinade_add_zero (p : ℕ) (a b : ℝ) :
    fmaBinade p a b 0 = rnBinade p (a * b) := by
  rw [fmaBinade_def, add_zero]

/-- `fmaBinade p a b c` always belongs to `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_fmaBinade {p : ℕ} (hp : 1 ≤ p) (a b c : ℝ) :
    IsBinaryFloat p (fmaBinade p a b c) := by
  rw [fmaBinade_def]; exact isBinaryFloat_rnBinade hp (a * b + c)

/-- Half-ULP rounding error bound for `fmaBinade`:
`|fmaBinade p a b c - (a * b + c)| ≤ binadeUlp p (a * b + c) / 2`. -/
theorem abs_fmaBinade_sub_le_half_ulp (p : ℕ) (a b c : ℝ) :
    |fmaBinade p a b c - (a * b + c)| ≤ binadeUlp p (a * b + c) / 2 := by
  rw [fmaBinade_def]; exact abs_rnBinade_sub_le_half_ulp p (a * b + c)

/-- Bridge to `FloatingPoint.IsFloatRound`: `fmaBinade p a b c` rounds `a * b + c` with relative
error at most `unitRoundoff p = 2 ^ (-p)`. -/
theorem isFloatRound_fmaBinade (p : ℕ) (a b c : ℝ) :
    IsFloatRound (unitRoundoff p) (a * b + c) (fmaBinade p a b c) := by
  rw [fmaBinade_def]; exact isFloatRound_rnBinade p (a * b + c)

/-- When `1 ≤ p` and the exact value `a * b + c` already lies in `IsBinaryFloat p`,
`fmaBinade p a b c` evaluates `a * b + c` with zero rounding error. -/
theorem fmaBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {a b c : ℝ}
    (h : IsBinaryFloat p (a * b + c)) : fmaBinade p a b c = a * b + c := by
  rw [fmaBinade_def]; exact rnBinade_eq_self_of_isBinaryFloat hp h

theorem fmaBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {a b c : ℝ} :
    fmaBinade p a b c = a * b + c ↔ IsBinaryFloat p (a * b + c) := by
  rw [fmaBinade_def, rnBinade_eq_self_iff hp]

end Fma

/-! ### Boldo–Muller / Dekker error-free transformation of multiplication (`TwoProd` via FMA) -/

section TwoProd

private lemma two_pow_pred_mul_zpow_fma {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma two_pow_mul_zpow_fma (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma int_mul_zpow_of_le {m : ℤ} {k j : ℤ} (hkj : k ≤ j) :
    ∃ M : ℤ, (m : ℝ) * (2 : ℝ) ^ j = (M : ℝ) * (2 : ℝ) ^ k := by
  set d : ℕ := (j - k).toNat
  have hj : j = (d : ℤ) + k := by omega
  refine ⟨m * 2 ^ d, ?_⟩
  rw [hj, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; ring

private lemma isBinaryFloat_ne_zero_rep {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    ∃ m : ℤ, 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
      x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, hxeq⟩
  · exact absurd rfl hx0
  · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hexp : binadeExponent x = e := by
      rw [binadeExponent_eq_iff hx0, hxeq, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · rw [← two_pow_pred_mul_zpow_fma hp e]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le
      · rw [← two_pow_mul_zpow_fma p e]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos
    exact ⟨m, hlo, hhi, by rw [hexp]; exact hxeq⟩

private lemma mul_isBinaryFloat_eq_int_mul_zpow {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) {k : ℤ}
    (hk : a * b ≠ 0 → k ≤ binadeExponent (a * b) + 1 - 2 * (p : ℤ)) :
    ∃ M : ℤ, a * b = (M : ℝ) * (2 : ℝ) ^ k := by
  by_cases hab0 : a * b = 0
  · exact ⟨0, by simp [hab0]⟩
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    obtain ⟨ma, _, _, ha_eq⟩ := isBinaryFloat_ne_zero_rep hp ha ha0
    obtain ⟨mb, _, _, hb_eq⟩ := isBinaryFloat_ne_zero_rep hp hb hb0
    set ea : ℤ := binadeExponent a
    set eb : ℤ := binadeExponent b
    set eab : ℤ := binadeExponent (a * b)
    have heab_lt : (2 : ℝ) ^ eab < (2 : ℝ) ^ (ea + eb + 2) := calc
      (2 : ℝ) ^ eab ≤ |a * b| := zpow_binadeExponent_le_abs hab0
      _ = |a| * |b| := abs_mul a b
      _ < (2 : ℝ) ^ (ea + 1) * (2 : ℝ) ^ (eb + 1) :=
          mul_lt_mul'' (abs_lt_zpow_binadeExponent_add_one ha0)
            (abs_lt_zpow_binadeExponent_add_one hb0) (abs_nonneg a) (abs_nonneg b)
      _ = (2 : ℝ) ^ (ea + eb + 2) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have heab_le : eab ≤ ea + eb + 1 := by
      have hlt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp heab_lt
      omega
    have hprod : a * b = ((ma * mb : ℤ) : ℝ) * (2 : ℝ) ^ (ea + eb + 2 - 2 * (p : ℤ)) := by
      rw [ha_eq, hb_eq]; push_cast
      rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
    rw [hprod]
    exact int_mul_zpow_of_le (le_trans (hk hab0) (by omega))

private lemma rnBinade_eq_int_mul_zpow (p : ℕ) (x : ℝ) {k : ℤ}
    (hk : x ≠ 0 → k ≤ binadeExponent x + 1 - (p : ℤ)) :
    ∃ M : ℤ, rnBinade p x = (M : ℝ) * (2 : ℝ) ^ k := by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, by simp⟩
  · rw [rnBinade_of_ne_zero p hx0, binadeUlp_of_ne_zero p hx0]
    exact int_mul_zpow_of_le (hk hx0)

private lemma isBinaryFloat_of_int_mul_zpow_of_abs_lt {p : ℕ} (hp : 1 ≤ p) (k : ℤ) {x : ℝ}
    (hm : ∃ M : ℤ, x = (M : ℝ) * (2 : ℝ) ^ k) (hlt : |x| < (2 : ℝ) ^ (k + (p : ℤ))) :
    IsBinaryFloat p x := by
  obtain ⟨M, rfl⟩ := hm
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have habs_M : |(M : ℝ)| = (M.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [abs_mul, habs_M, abs_of_pos hk_pos, add_comm,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast] at hlt
  have hM_lt : (M.natAbs : ℝ) < ((2 ^ p : ℕ) : ℝ) := by
    simpa using lt_of_mul_lt_mul_right hlt hk_pos.le
  exact isBinaryFloat_int_mul_zpow hp k (by exact_mod_cast hM_lt)

/-- **Boldo–Muller / Dekker error-free product residual (`TwoProd`)**: for `1 ≤ p` and binary
precision-`p` floats `a` and `b`, the exact multiplication rounding error
`a * b - rnBinade p (a * b)` is itself representable in `IsBinaryFloat p`. -/
theorem isBinaryFloat_mul_sub_rnBinade {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (a * b - rnBinade p (a * b)) := by
  by_cases hab0 : a * b = 0
  · rw [hab0, rnBinade_zero, sub_zero]; exact isBinaryFloat_zero p
  · set eab : ℤ := binadeExponent (a * b)
    set k : ℤ := eab + 1 - 2 * (p : ℤ)
    obtain ⟨m1, hm1⟩ := mul_isBinaryFloat_eq_int_mul_zpow hp ha hb (k := k) (fun _ ↦ le_rfl)
    obtain ⟨m2, hm2⟩ := rnBinade_eq_int_mul_zpow p (a * b) (k := k) (fun _ ↦ by omega)
    refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp k
      ⟨m1 - m2, by rw [hm2, hm1]; push_cast; ring⟩ ?_
    have hulp_pos : 0 < binadeUlp p (a * b) := binadeUlp_pos p hab0
    calc |a * b - rnBinade p (a * b)|
        = |rnBinade p (a * b) - a * b| := abs_sub_comm _ _
      _ ≤ binadeUlp p (a * b) / 2 := abs_rnBinade_sub_le_half_ulp p (a * b)
      _ < binadeUlp p (a * b) := by linarith
      _ = (2 : ℝ) ^ (k + (p : ℤ)) := by
          rw [binadeUlp_of_ne_zero p hab0]; congr 1; dsimp [k]; ring

/-- Negated-product variant of `TwoProd`: for `1 ≤ p`, `IsBinaryFloat p a`, and
`IsBinaryFloat p b`, `a * b + rnBinade p (-(a * b))` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_mul_add_rnBinade_neg {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (a * b + rnBinade p (-(a * b))) := by
  rw [rnBinade_neg, ← sub_eq_add_neg]; exact isBinaryFloat_mul_sub_rnBinade hp ha hb

/-- **Exact `TwoProd` residual via FMA**: for `1 ≤ p`, `IsBinaryFloat p a`, and
`IsBinaryFloat p b`, `fmaBinade p a b (-rnBinade p (a * b)) = a * b - rnBinade p (a * b)`. -/
theorem fmaBinade_mul_sub_rnBinade_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    fmaBinade p a b (-rnBinade p (a * b)) = a * b - rnBinade p (a * b) := by
  have hexact : IsBinaryFloat p (a * b + -rnBinade p (a * b)) := by
    rw [← sub_eq_add_neg]; exact isBinaryFloat_mul_sub_rnBinade hp ha hb
  rw [fmaBinade_eq_self_of_isBinaryFloat hp hexact, sub_eq_add_neg]

/-- **Negated-product `TwoProd` via FMA**: for `1 ≤ p`, `IsBinaryFloat p a`, and
`IsBinaryFloat p b`, `fmaBinade p a b (rnBinade p (-(a * b))) = a * b + rnBinade p (-(a * b))`. -/
theorem fmaBinade_mul_add_rnBinade_neg_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    fmaBinade p a b (rnBinade p (-(a * b))) = a * b + rnBinade p (-(a * b)) :=
  fmaBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_mul_add_rnBinade_neg hp ha hb)

/-- Exact `TwoProd` decomposition `rnBinade p (a * b) + fmaBinade p a b (-rnBinade p (a * b)) =
a * b` for `1 ≤ p` and `a, b ∈ IsBinaryFloat p`. -/
theorem rnBinade_mul_add_fmaBinade_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    rnBinade p (a * b) + fmaBinade p a b (-rnBinade p (a * b)) = a * b := by
  rw [fmaBinade_mul_sub_rnBinade_eq hp ha hb]; ring

end TwoProd

/-! ### Kahan's accurate `ab - cd` algorithm (`kahanAbMinusCd`) -/

section KahanAlgorithm

/-- Kahan's FMA algorithm for accurate evaluation of `a * b - c * d` in radix-2 precision `p`:
sets `w := rnBinade p (-(c * d))` and returns
`rnBinade p (fmaBinade p a b w - fmaBinade p c d w)`. -/
noncomputable def kahanAbMinusCd (p : ℕ) (a b c d : ℝ) : ℝ :=
  let w := rnBinade p (-(c * d))
  rnBinade p (fmaBinade p a b w - fmaBinade p c d w)

theorem kahanAbMinusCd_def (p : ℕ) (a b c d : ℝ) :
    kahanAbMinusCd p a b c d =
      let w := rnBinade p (-(c * d))
      rnBinade p (fmaBinade p a b w - fmaBinade p c d w) := by rfl

/-- `kahanAbMinusCd p a b c d` always belongs to `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_kahanAbMinusCd {p : ℕ} (hp : 1 ≤ p) (a b c d : ℝ) :
    IsBinaryFloat p (kahanAbMinusCd p a b c d) := by
  rw [kahanAbMinusCd_def]; exact isBinaryFloat_rnBinade hp _

/-- `kahanAbMinusCd` is invariant under swapping `a` and `b`. -/
theorem kahanAbMinusCd_swap_left (p : ℕ) (a b c d : ℝ) :
    kahanAbMinusCd p b a c d = kahanAbMinusCd p a b c d := by
  rw [kahanAbMinusCd_def, kahanAbMinusCd_def]; dsimp only; rw [fmaBinade_comm p b a]

/-- `kahanAbMinusCd` is invariant under swapping `c` and `d`. -/
theorem kahanAbMinusCd_swap_right (p : ℕ) (a b c d : ℝ) :
    kahanAbMinusCd p a b d c = kahanAbMinusCd p a b c d := by
  rw [kahanAbMinusCd_def, kahanAbMinusCd_def]; dsimp only
  rw [show d * c = c * d by ring, fmaBinade_comm p d c]

/-- Simultaneous negation of `a` and `c` negates `kahanAbMinusCd`:
`kahanAbMinusCd p (-a) b (-c) d = -kahanAbMinusCd p a b c d`. -/
theorem kahanAbMinusCd_neg (p : ℕ) (a b c d : ℝ) :
    kahanAbMinusCd p (-a) b (-c) d = -kahanAbMinusCd p a b c d := by
  rw [kahanAbMinusCd_def, kahanAbMinusCd_def]; dsimp only
  rw [show -(-c * d) = -(-(c * d)) by ring, rnBinade_neg, fmaBinade_neg, fmaBinade_neg,
    show -fmaBinade p a b (rnBinade p (-(c * d))) - -fmaBinade p c d (rnBinade p (-(c * d))) =
      -(fmaBinade p a b (rnBinade p (-(c * d))) - fmaBinade p c d (rnBinade p (-(c * d)))) by ring,
    rnBinade_neg]

/-- Exact zero preservation: whenever `a * b = c * d`, `kahanAbMinusCd p a b c d = 0` without
catastrophic cancellation error. -/
theorem kahanAbMinusCd_eq_zero_of_mul_eq (p : ℕ) {a b c d : ℝ} (h : a * b = c * d) :
    kahanAbMinusCd p a b c d = 0 := by
  rw [kahanAbMinusCd_def]; dsimp only
  rw [fmaBinade_def, fmaBinade_def, h, sub_self, rnBinade_zero]

end KahanAlgorithm

/-! ### Jeannerod–Louvet–Muller sharp error bounds and attainment for `kahanAbMinusCd` -/

section JeannerodLouvetMuller

private lemma binadeUlp_le_of_abs_lt (p : ℕ) {x : ℝ} {k : ℤ} (h : |x| < (2 : ℝ) ^ k) :
    binadeUlp p x ≤ (2 : ℝ) ^ (k - (p : ℤ)) := by
  by_cases hx0 : x = 0
  · rw [hx0, binadeUlp_zero]; positivity
  · rw [binadeUlp_of_ne_zero p hx0]
    have hlt_pow : (2 : ℝ) ^ binadeExponent x < (2 : ℝ) ^ k :=
      lt_of_le_of_lt (zpow_binadeExponent_le_abs hx0) h
    have hexp_lt : binadeExponent x < k :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma abs_rnBinade_sub_le_of_abs_lt (p : ℕ) {x : ℝ} {k : ℤ} (h : |x| < (2 : ℝ) ^ k) :
    |rnBinade p x - x| ≤ (2 : ℝ) ^ (k - (p : ℤ)) / 2 :=
  le_trans (abs_rnBinade_sub_le_half_ulp p x)
    (div_le_div_of_nonneg_right (binadeUlp_le_of_abs_lt p h) (by norm_num))

private lemma abs_add_rnBinade_neg_le (p : ℕ) {x : ℝ} (hx0 : x ≠ 0) :
    |x + rnBinade p (-x)| ≤ (2 : ℝ) ^ (binadeExponent x - (p : ℤ)) := by
  have h1 := abs_rnBinade_sub_le_half_ulp p x
  rw [binadeUlp_of_ne_zero p hx0,
    show (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) / 2 =
      (2 : ℝ) ^ (binadeExponent x - (p : ℤ)) by
      rw [show binadeExponent x + 1 - (p : ℤ) = 1 + (binadeExponent x - (p : ℤ)) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring] at h1
  rwa [rnBinade_neg, show x + -rnBinade p x = -(rnBinade p x - x) by ring, abs_neg]

private lemma zpow_add_two_sub_eq_two_mul (e : ℤ) (p : ℕ) :
    (2 : ℝ) ^ (e + 2 - (p : ℤ)) = 2 * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  rw [show e + 2 - (p : ℤ) = 1 + (e + 1 - (p : ℤ)) by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

private lemma ulp_le_half_zpow {p : ℕ} (hp : 2 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ e / 2 := by
  have hle : (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (e - 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have he1 : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e / 2 := by
    rw [show e - 1 = e + (-1 : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  linarith

/-- Key exactness dichotomy (Jeannerod–Louvet–Muller, Lemma 4.2) for positive `c * d`: when
`binadeExponent (a * b - c * d) + p + 1 ≤ binadeExponent (c * d)` (`2 ≤ p`), either
`a * b + rnBinade p (-(c * d))` is exact in `IsBinaryFloat p` or its magnitude does not exceed
`|a * b - c * d|`. -/
private lemma fma_exact_or_abs_le_pos {p : ℕ} (hp : 2 ≤ p) {a b c d : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hcd_pos : 0 < c * d) (hex0 : a * b - c * d ≠ 0)
    (hecd : binadeExponent (a * b - c * d) + (p : ℤ) + 1 ≤ binadeExponent (c * d)) :
    IsBinaryFloat p (a * b + rnBinade p (-(c * d))) ∨
      |a * b + rnBinade p (-(c * d))| ≤ |a * b - c * d| := by
  set ex : ℝ := a * b - c * d
  set ecd : ℤ := binadeExponent (c * d)
  set w : ℝ := rnBinade p (-(c * d))
  have hp1 : 1 ≤ p := by omega
  have hcd0 : c * d ≠ 0 := hcd_pos.ne'
  have hex_lt : |ex| < (2 : ℝ) ^ (ecd - (p : ℤ)) :=
    lt_of_lt_of_le (abs_lt_zpow_binadeExponent_add_one hex0)
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have hcd_lo : (2 : ℝ) ^ ecd ≤ c * d := by
    simpa [abs_of_pos hcd_pos] using zpow_binadeExponent_le_abs hcd0
  have hquarter : (2 : ℝ) ^ (ecd - (p : ℤ)) ≤ (2 : ℝ) ^ ecd / 4 := by
    have hle : (2 : ℝ) ^ (ecd - (p : ℤ)) ≤ (2 : ℝ) ^ (ecd - 2) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have he2 : (2 : ℝ) ^ (ecd - 2) = (2 : ℝ) ^ ecd / 4 := by
      rw [show ecd - 2 = ecd + (-2 : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num; ring
    linarith
  have hab_pos : 0 < a * b := by
    have hex_ge : -(2 : ℝ) ^ (ecd - (p : ℤ)) < ex := (abs_lt.mp hex_lt).1
    have hcd_pos_zpow : (0 : ℝ) < (2 : ℝ) ^ ecd := by positivity
    have hab_eq : a * b = c * d + ex := by dsimp [ex]; ring
    linarith
  by_cases heab : ecd ≤ binadeExponent (a * b)
  · left
    set k : ℤ := ecd + 1 - 2 * (p : ℤ)
    obtain ⟨m1, hm1⟩ := mul_isBinaryFloat_eq_int_mul_zpow hp1 ha hb (k := k) (fun _ ↦ by omega)
    obtain ⟨m2, hm2⟩ := rnBinade_eq_int_mul_zpow p (-(c * d)) (k := k)
      (fun _ ↦ by rw [binadeExponent_neg]; omega)
    refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1 k
      ⟨m1 + m2, by dsimp [w]; rw [hm2, hm1]; push_cast; ring⟩ ?_
    have herr_le : |c * d + w| ≤ (2 : ℝ) ^ (ecd - (p : ℤ)) := abs_add_rnBinade_neg_le p hcd0
    have hdecomp : a * b + w = ex + (c * d + w) := by dsimp [ex]; ring
    calc |a * b + w| = |ex + (c * d + w)| := by rw [hdecomp]
      _ ≤ |ex| + |c * d + w| := abs_add_le _ _
      _ < 2 * (2 : ℝ) ^ (ecd - (p : ℤ)) := by linarith
      _ = (2 : ℝ) ^ (k + (p : ℤ)) := by
          rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; dsimp [k]; ring
  · right
    have hab_lt : a * b < (2 : ℝ) ^ ecd := calc
      a * b = |a * b| := (abs_of_pos hab_pos).symm
      _ < (2 : ℝ) ^ (binadeExponent (a * b) + 1) :=
          abs_lt_zpow_binadeExponent_add_one hab_pos.ne'
      _ ≤ (2 : ℝ) ^ ecd := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hcd_eps_le : c * d - (2 : ℝ) ^ ecd ≤ (2 : ℝ) ^ ecd * unitRoundoff p := by
      have hex_neg : |ex| = c * d - a * b := by
        dsimp [ex]; rw [abs_of_neg (by linarith)]; ring
      have hu_eq : (2 : ℝ) ^ ecd * unitRoundoff p = (2 : ℝ) ^ (ecd - (p : ℤ)) := by
        rw [unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
      linarith
    have hrn_cd : rnBinade p (c * d) = (2 : ℝ) ^ ecd := by
      conv_lhs => rw [show c * d = (2 : ℝ) ^ ecd + (c * d - (2 : ℝ) ^ ecd) by ring]
      exact rnBinade_zpow_two_add_eq_self_of_le hp ecd (sub_nonneg.mpr hcd_lo) hcd_eps_le
    have hw_eq : w = -(2 : ℝ) ^ ecd := by dsimp [w]; rw [rnBinade_neg, hrn_cd]
    rw [hw_eq, show a * b + -(2 : ℝ) ^ ecd = a * b - (2 : ℝ) ^ ecd by ring,
      abs_of_neg (by linarith), show |ex| = c * d - a * b by
        dsimp [ex]; rw [abs_of_neg (by linarith)]; ring]
    linarith

/-- **Jeannerod–Louvet–Muller exactness dichotomy** (Lemma 4.2): for `2 ≤ p` and
`a, b ∈ IsBinaryFloat p`, if `c * d ≠ 0`, `a * b - c * d ≠ 0`, and
`binadeExponent (a * b - c * d) + p + 1 ≤ binadeExponent (c * d)`, then either
`a * b + rnBinade p (-(c * d))` is exact in `IsBinaryFloat p` or its magnitude does not exceed
`|a * b - c * d|`. -/
theorem fma_exact_or_abs_le_of_binadeExponent_ge {p : ℕ} (hp : 2 ≤ p) {a b c d : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hcd0 : c * d ≠ 0) (hex0 : a * b - c * d ≠ 0)
    (hecd : binadeExponent (a * b - c * d) + (p : ℤ) + 1 ≤ binadeExponent (c * d)) :
    IsBinaryFloat p (a * b + rnBinade p (-(c * d))) ∨
      |a * b + rnBinade p (-(c * d))| ≤ |a * b - c * d| := by
  rcases lt_or_gt_of_ne hcd0 with hcd_neg | hcd_pos
  · have hpos : 0 < (-c) * d := by linarith
    have hex0' : (-a) * b - (-c) * d ≠ 0 := by
      rw [show (-a) * b - (-c) * d = -(a * b - c * d) by ring]; exact neg_ne_zero.mpr hex0
    have hecd' : binadeExponent ((-a) * b - (-c) * d) + (p : ℤ) + 1 ≤
        binadeExponent ((-c) * d) := by
      rw [show (-a) * b - (-c) * d = -(a * b - c * d) by ring, binadeExponent_neg,
        show (-c) * d = -(c * d) by ring, binadeExponent_neg]; exact hecd
    have hres := fma_exact_or_abs_le_pos hp ha.neg hb hpos hex0' hecd'
    have hsum : (-a) * b + rnBinade p (-((-c) * d)) = -(a * b + rnBinade p (-(c * d))) := by
      rw [show -((-c) * d) = -(-(c * d)) by ring, rnBinade_neg]; ring
    rwa [hsum, isBinaryFloat_neg_iff, abs_neg,
      show (-a) * b - (-c) * d = -(a * b - c * d) by ring, abs_neg] at hres
  · exact fma_exact_or_abs_le_pos hp ha hb hcd_pos hex0 hecd

private lemma abs_kahanAbMinusCd_sub_le_three_halves_ulp_pos {p : ℕ} (hp : 2 ≤ p) {a b c d : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hc : IsBinaryFloat p c) (hd : IsBinaryFloat p d) (hex_pos : 0 < a * b - c * d) :
    |kahanAbMinusCd p a b c d - (a * b - c * d)| ≤
      (3 / 2) * binadeUlp p (a * b - c * d) := by
  have hp1 : 1 ≤ p := by omega
  set ex : ℝ := a * b - c * d
  set e : ℤ := binadeExponent ex
  set U : ℝ := (2 : ℝ) ^ (e + 1 - (p : ℤ))
  set w : ℝ := rnBinade p (-(c * d))
  set f : ℝ := fmaBinade p a b w
  set y : ℝ := f - fmaBinade p c d w
  have hex0 : ex ≠ 0 := hex_pos.ne'
  have hU_eq : binadeUlp p ex = U := binadeUlp_of_ne_zero p hex0
  have hU_pos : 0 < U := by positivity
  have hex_lo : (2 : ℝ) ^ e ≤ ex := by
    simpa [abs_of_pos hex_pos] using zpow_binadeExponent_le_abs hex0
  have hex_hi : ex < (2 : ℝ) ^ (e + 1) := by
    simpa [abs_of_pos hex_pos] using abs_lt_zpow_binadeExponent_add_one hex0
  have hU_le_half : U ≤ (2 : ℝ) ^ e / 2 := ulp_le_half_zpow hp e
  have he_cd : fmaBinade p c d w = c * d + w := fmaBinade_mul_add_rnBinade_neg_eq hp1 hc hd
  set δf : ℝ := f - (a * b + w)
  have hy_eq : y = ex + δf := by dsimp [y, δf, ex]; rw [he_cd]; ring
  have hz_eq : kahanAbMinusCd p a b c d = rnBinade p y := by rfl
  rw [hz_eq, hU_eq]
  by_cases hcase1 : |a * b + w| < (2 : ℝ) ^ (e + 1)
  · have hδf : |δf| ≤ U / 2 := by
      dsimp [δf, f]; rw [fmaBinade_def]; exact abs_rnBinade_sub_le_of_abs_lt p hcase1
    have hy_lt : |y| < (2 : ℝ) ^ (e + 2) := by
      have he2 : (2 : ℝ) ^ (e + 2) = 2 * (2 : ℝ) ^ (e + 1) := by
        rw [show e + 2 = 1 + (e + 1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have he1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
        rw [show e + 1 = 1 + e by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      calc |y| = |ex + δf| := by rw [hy_eq]
        _ ≤ |ex| + |δf| := abs_add_le _ _
        _ = ex + |δf| := by rw [abs_of_pos hex_pos]
        _ < (2 : ℝ) ^ (e + 2) := by linarith
    have hδz : |rnBinade p y - y| ≤ U := by
      have h1 := abs_rnBinade_sub_le_of_abs_lt p hy_lt
      rwa [zpow_add_two_sub_eq_two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h1
    calc |rnBinade p y - ex| = |(rnBinade p y - y) + δf| := by rw [hy_eq]; ring_nf
      _ ≤ |rnBinade p y - y| + |δf| := abs_add_le _ _
      _ ≤ (3 / 2) * U := by linarith
  · by_cases hcase2 : |a * b + w| < (2 : ℝ) ^ (e + 2)
    · have hδf : |δf| ≤ U := by
        dsimp [δf, f]; rw [fmaBinade_def]
        have h1 := abs_rnBinade_sub_le_of_abs_lt p hcase2
        rwa [zpow_add_two_sub_eq_two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          at h1
      by_cases hy_lt1 : |y| < (2 : ℝ) ^ (e + 1)
      · have hδz : |rnBinade p y - y| ≤ U / 2 := abs_rnBinade_sub_le_of_abs_lt p hy_lt1
        calc |rnBinade p y - ex| = |(rnBinade p y - y) + δf| := by rw [hy_eq]; ring_nf
          _ ≤ |rnBinade p y - y| + |δf| := abs_add_le _ _
          _ ≤ (3 / 2) * U := by linarith
      · have hδf_bounds : -U ≤ δf ∧ δf ≤ U := abs_le.mp hδf
        have hy_pos : 0 < y := by linarith
        have hy_ge : (2 : ℝ) ^ (e + 1) ≤ y := by rw [abs_of_pos hy_pos] at hy_lt1; linarith
        have hy_eps_le : y - (2 : ℝ) ^ (e + 1) ≤ (2 : ℝ) ^ (e + 1) * unitRoundoff p := by
          have hu_eq : (2 : ℝ) ^ (e + 1) * unitRoundoff p = U := by
            rw [unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
          linarith
        have hrn_y : rnBinade p y = (2 : ℝ) ^ (e + 1) := by
          rw [show y = (2 : ℝ) ^ (e + 1) + (y - (2 : ℝ) ^ (e + 1)) by ring]
          exact rnBinade_zpow_two_add_eq_self_of_le hp (e + 1) (by linarith) hy_eps_le
        rw [hrn_y, abs_of_pos (by linarith)]; linarith
    · have habw_ge : (2 : ℝ) ^ (e + 2) ≤ |a * b + w| := by linarith
      have herr_gt : (2 : ℝ) ^ (e + 1) < |c * d + w| := by
        have he2 : (2 : ℝ) ^ (e + 2) = 2 * (2 : ℝ) ^ (e + 1) := by
          rw [show e + 2 = 1 + (e + 1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        have htri : |a * b + w| ≤ ex + |c * d + w| := by
          rw [show a * b + w = ex + (c * d + w) by dsimp [ex]; ring]
          exact le_trans (abs_add_le _ _) (by rw [abs_of_pos hex_pos])
        linarith
      have hcd0 : c * d ≠ 0 := by
        intro h0
        dsimp [w] at herr_gt
        rw [h0, neg_zero, rnBinade_zero, add_zero, abs_zero] at herr_gt
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (e + 1) by positivity]
      have hecd_ge : binadeExponent (a * b - c * d) + (p : ℤ) + 1 ≤ binadeExponent (c * d) := by
        have hlt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
          (lt_of_lt_of_le herr_gt (abs_add_rnBinade_neg_le p hcd0))
        dsimp [e, ex] at hlt; omega
      rcases fma_exact_or_abs_le_of_binadeExponent_ge hp ha hb hcd0 hex0 hecd_ge with
        hexact | habs_le
      · have hδf0 : δf = 0 := by
          dsimp [δf, f]; rw [fmaBinade_eq_self_of_isBinaryFloat hp1 hexact, sub_self]
        rw [hy_eq, hδf0, add_zero]
        calc |rnBinade p ex - ex| ≤ binadeUlp p ex / 2 := abs_rnBinade_sub_le_half_ulp p ex
          _ = U / 2 := by rw [hU_eq]
          _ ≤ (3 / 2) * U := by linarith
      · have he1_lt_e2 : (2 : ℝ) ^ (e + 1) < (2 : ℝ) ^ (e + 2) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        rw [abs_of_pos hex_pos] at habs_le
        linarith

/-- **Jeannerod–Louvet–Muller `3 / 2` ULP bound for Kahan's `ab - cd` algorithm**: for `2 ≤ p` and
`a, b, c, d ∈ IsBinaryFloat p`,
`|kahanAbMinusCd p a b c d - (a * b - c * d)| ≤ (3 / 2) * binadeUlp p (a * b - c * d)`. -/
theorem abs_kahanAbMinusCd_sub_le_three_halves_ulp {p : ℕ} (hp : 2 ≤ p) {a b c d : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hc : IsBinaryFloat p c) (hd : IsBinaryFloat p d) :
    |kahanAbMinusCd p a b c d - (a * b - c * d)| ≤
      (3 / 2) * binadeUlp p (a * b - c * d) := by
  rcases lt_trichotomy (a * b - c * d) 0 with hneg | hzero | hpos
  · have hpos' : 0 < (-a) * b - (-c) * d := by linarith
    have hbound := abs_kahanAbMinusCd_sub_le_three_halves_ulp_pos hp ha.neg hb hc.neg hd hpos'
    rwa [kahanAbMinusCd_neg, show (-a) * b - (-c) * d = -(a * b - c * d) by ring,
      binadeUlp_neg, show -kahanAbMinusCd p a b c d - -(a * b - c * d) =
        -(kahanAbMinusCd p a b c d - (a * b - c * d)) by ring, abs_neg] at hbound
  · rw [kahanAbMinusCd_eq_zero_of_mul_eq p (sub_eq_zero.mp hzero), hzero, sub_zero, abs_zero,
      binadeUlp_zero, mul_zero]
  · exact abs_kahanAbMinusCd_sub_le_three_halves_ulp_pos hp ha hb hc hd hpos

private lemma abs_kahanAbMinusCd_sub_le_ulp_of_lt_three_halves {p : ℕ} (hp : 2 ≤ p) {a b c d : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hc : IsBinaryFloat p c) (hd : IsBinaryFloat p d) (hex_pos : 0 < a * b - c * d)
    (hex_lt_32 : a * b - c * d < (3 / 2) * (2 : ℝ) ^ binadeExponent (a * b - c * d)) :
    |kahanAbMinusCd p a b c d - (a * b - c * d)| ≤ binadeUlp p (a * b - c * d) := by
  have hp1 : 1 ≤ p := by omega
  set ex : ℝ := a * b - c * d
  set e : ℤ := binadeExponent ex
  set U : ℝ := (2 : ℝ) ^ (e + 1 - (p : ℤ))
  set w : ℝ := rnBinade p (-(c * d))
  set f : ℝ := fmaBinade p a b w
  set y : ℝ := f - fmaBinade p c d w
  have hex0 : ex ≠ 0 := hex_pos.ne'
  have hU_eq : binadeUlp p ex = U := binadeUlp_of_ne_zero p hex0
  have hU_pos : 0 < U := by positivity
  have hU_le_half : U ≤ (2 : ℝ) ^ e / 2 := ulp_le_half_zpow hp e
  have he1_eq : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
    rw [show e + 1 = 1 + e by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have he_cd : fmaBinade p c d w = c * d + w := fmaBinade_mul_add_rnBinade_neg_eq hp1 hc hd
  set δf : ℝ := f - (a * b + w)
  have hy_eq : y = ex + δf := by dsimp [y, δf, ex]; rw [he_cd]; ring
  have hz_eq : kahanAbMinusCd p a b c d = rnBinade p y := by rfl
  rw [hz_eq, hU_eq]
  by_cases habw_lt1 : |a * b + w| < (2 : ℝ) ^ (e + 1)
  · have hδf : |δf| ≤ U / 2 := by
      dsimp [δf, f]; rw [fmaBinade_def]; exact abs_rnBinade_sub_le_of_abs_lt p habw_lt1
    have hy_lt1 : |y| < (2 : ℝ) ^ (e + 1) := calc
      |y| = |ex + δf| := by rw [hy_eq]
      _ ≤ |ex| + |δf| := abs_add_le _ _
      _ = ex + |δf| := by rw [abs_of_pos hex_pos]
      _ < (2 : ℝ) ^ (e + 1) := by linarith
    have hδz : |rnBinade p y - y| ≤ U / 2 := abs_rnBinade_sub_le_of_abs_lt p hy_lt1
    calc |rnBinade p y - ex| = |(rnBinade p y - y) + δf| := by rw [hy_eq]; ring_nf
      _ ≤ |rnBinade p y - y| + |δf| := abs_add_le _ _
      _ ≤ U := by linarith
  · have habw_ge1 : (2 : ℝ) ^ (e + 1) ≤ |a * b + w| := by linarith
    have hcd0 : c * d ≠ 0 := by
      intro h0
      have hab_eq : a * b = ex := by dsimp [ex]; linarith
      dsimp [w] at habw_ge1
      rw [h0, neg_zero, rnBinade_zero, add_zero, hab_eq, abs_of_pos hex_pos] at habw_ge1
      linarith
    set ecd : ℤ := binadeExponent (c * d)
    have herr_le : |c * d + w| ≤ (2 : ℝ) ^ (ecd - (p : ℤ)) := abs_add_rnBinade_neg_le p hcd0
    have hecd_ge_ep : e + (p : ℤ) ≤ ecd := by
      by_contra hlt_ep
      have herr_small : |c * d + w| ≤ (2 : ℝ) ^ e / 2 := by
        have h1 : (2 : ℝ) ^ (ecd - (p : ℤ)) ≤ (2 : ℝ) ^ (e - 1) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have h2 : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e / 2 := by
          rw [show e - 1 = e + (-1 : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num; ring
        linarith
      have htri : |a * b + w| ≤ ex + |c * d + w| := by
        rw [show a * b + w = ex + (c * d + w) by dsimp [ex]; ring]
        exact le_trans (abs_add_le _ _) (by rw [abs_of_pos hex_pos])
      linarith
    rcases hecd_ge_ep.eq_or_lt with hecd_eq | hecd_gt
    · have herr_le_e : |c * d + w| ≤ (2 : ℝ) ^ e := by
        rwa [← hecd_eq, add_sub_cancel_right] at herr_le
      have habw_lt2 : |a * b + w| < (2 : ℝ) ^ (e + 2) := by
        have he2_eq : (2 : ℝ) ^ (e + 2) = 4 * (2 : ℝ) ^ e := by
          rw [show e + 2 = 2 + e by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have htri : |a * b + w| ≤ ex + |c * d + w| := by
          rw [show a * b + w = ex + (c * d + w) by dsimp [ex]; ring]
          exact le_trans (abs_add_le _ _) (by rw [abs_of_pos hex_pos])
        linarith
      have hδf : |δf| ≤ U := by
        dsimp [δf, f]; rw [fmaBinade_def]
        have h1 := abs_rnBinade_sub_le_of_abs_lt p habw_lt2
        rwa [zpow_add_two_sub_eq_two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          at h1
      have hy_lt1 : |y| < (2 : ℝ) ^ (e + 1) := calc
        |y| = |ex + δf| := by rw [hy_eq]
        _ ≤ |ex| + |δf| := abs_add_le _ _
        _ = ex + |δf| := by rw [abs_of_pos hex_pos]
        _ < (2 : ℝ) ^ (e + 1) := by linarith
      have habw0 : a * b + w ≠ 0 := by
        intro h0; rw [h0, abs_zero] at habw_ge1
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (e + 1) by positivity]
      have habw_exp_ge : e + 1 ≤ binadeExponent (a * b + w) := by
        have hlt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
          (lt_of_le_of_lt habw_ge1 (abs_lt_zpow_binadeExponent_add_one habw0))
        omega
      set k : ℤ := e + 1 - (p : ℤ)
      obtain ⟨m1, hm1⟩ := mul_isBinaryFloat_eq_int_mul_zpow hp1 hc hd (k := k)
        (fun _ ↦ by dsimp [k]; omega)
      obtain ⟨m2, hm2⟩ := rnBinade_eq_int_mul_zpow p (-(c * d)) (k := k)
        (fun _ ↦ by rw [binadeExponent_neg]; dsimp [k]; omega)
      obtain ⟨m3, hm3⟩ := rnBinade_eq_int_mul_zpow p (a * b + w) (k := k)
        (fun _ ↦ by dsimp [k]; omega)
      have hy_float : IsBinaryFloat p y := by
        refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1 k ⟨m3 - m1 - m2, ?_⟩
          (by simpa [show k + (p : ℤ) = e + 1 by dsimp [k]; ring] using hy_lt1)
        dsimp [y, f]; rw [fmaBinade_def, he_cd]; dsimp [w] at hm3 ⊢
        rw [hm3, hm2, hm1]; push_cast; ring
      rw [rnBinade_eq_self_of_isBinaryFloat hp1 hy_float]
      simpa [hy_eq] using hδf
    · have hecd_ge1 : binadeExponent (a * b - c * d) + (p : ℤ) + 1 ≤ binadeExponent (c * d) := by
        dsimp [e, ex, ecd] at hecd_gt; omega
      rcases fma_exact_or_abs_le_of_binadeExponent_ge hp ha hb hcd0 hex0 hecd_ge1 with
        hexact | habs_le
      · have hδf0 : δf = 0 := by
          dsimp [δf, f]; rw [fmaBinade_eq_self_of_isBinaryFloat hp1 hexact, sub_self]
        rw [hy_eq, hδf0, add_zero]
        calc |rnBinade p ex - ex| ≤ binadeUlp p ex / 2 := abs_rnBinade_sub_le_half_ulp p ex
          _ = U / 2 := by rw [hU_eq]
          _ ≤ U := by linarith
      · rw [abs_of_pos hex_pos] at habs_le; linarith

/-- **Jeannerod–Louvet–Muller `2 u` relative error bound for Kahan's `ab - cd` algorithm**: for
`2 ≤ p` and `a, b, c, d ∈ IsBinaryFloat p`,
`|kahanAbMinusCd p a b c d - (a * b - c * d)| ≤ 2 * unitRoundoff p * |a * b - c * d|`. -/
theorem abs_kahanAbMinusCd_sub_le_two_mul_unitRoundoff {p : ℕ} (hp : 2 ≤ p) {a b c d : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hc : IsBinaryFloat p c) (hd : IsBinaryFloat p d) :
    |kahanAbMinusCd p a b c d - (a * b - c * d)| ≤
      2 * unitRoundoff p * |a * b - c * d| := by
  have hpos_case : ∀ {a' b' c' d' : ℝ},
      IsBinaryFloat p a' → IsBinaryFloat p b' → IsBinaryFloat p c' → IsBinaryFloat p d' →
      0 < a' * b' - c' * d' →
      |kahanAbMinusCd p a' b' c' d' - (a' * b' - c' * d')| ≤
        2 * unitRoundoff p * |a' * b' - c' * d'| := by
    intro a' b' c' d' ha' hb' hc' hd' hex_pos
    set ex : ℝ := a' * b' - c' * d'
    set e : ℤ := binadeExponent ex
    have hex0 : ex ≠ 0 := hex_pos.ne'
    have hex_lo : (2 : ℝ) ^ e ≤ ex := by
      simpa [abs_of_pos hex_pos] using zpow_binadeExponent_le_abs hex0
    have hulp_eq : binadeUlp p ex = 2 * unitRoundoff p * (2 : ℝ) ^ e := by
      rw [binadeUlp_of_ne_zero p hex0, unitRoundoff_def,
        show 2 * (2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ e =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ e by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
    rw [abs_of_pos hex_pos]
    by_cases hlt : ex < (3 / 2) * (2 : ℝ) ^ e
    · calc |kahanAbMinusCd p a' b' c' d' - ex|
          ≤ binadeUlp p ex :=
            abs_kahanAbMinusCd_sub_le_ulp_of_lt_three_halves hp ha' hb' hc' hd' hex_pos hlt
        _ = 2 * unitRoundoff p * (2 : ℝ) ^ e := hulp_eq
        _ ≤ 2 * unitRoundoff p * ex := by nlinarith
    · calc |kahanAbMinusCd p a' b' c' d' - ex|
          ≤ (3 / 2) * binadeUlp p ex :=
            abs_kahanAbMinusCd_sub_le_three_halves_ulp hp ha' hb' hc' hd'
        _ = 2 * unitRoundoff p * ((3 / 2) * (2 : ℝ) ^ e) := by rw [hulp_eq]; ring
        _ ≤ 2 * unitRoundoff p * ex := by nlinarith
  rcases lt_trichotomy (a * b - c * d) 0 with hneg | hzero | hpos
  · have hpos' : 0 < (-a) * b - (-c) * d := by linarith
    have hbound := hpos_case ha.neg hb hc.neg hd hpos'
    rwa [kahanAbMinusCd_neg, show (-a) * b - (-c) * d = -(a * b - c * d) by ring,
      abs_neg, show -kahanAbMinusCd p a b c d - -(a * b - c * d) =
        -(kahanAbMinusCd p a b c d - (a * b - c * d)) by ring, abs_neg] at hbound
  · rw [kahanAbMinusCd_eq_zero_of_mul_eq p (sub_eq_zero.mp hzero), hzero, sub_zero, abs_zero,
      mul_zero]
  · exact hpos_case ha hb hc hd hpos

/-- **Sharpness / attainment of the `3 / 2` ULP bound** (Jeannerod–Louvet–Muller 2013): for every
significand precision `3 ≤ p`, there exist explicit binary floats `a, b, c, d ∈ IsBinaryFloat p`
with `a * b - c * d ≠ 0` attaining exact equality
`|kahanAbMinusCd p a b c d - (a * b - c * d)| = (3 / 2) * binadeUlp p (a * b - c * d)`. -/
theorem exists_kahanAbMinusCd_err_eq_three_halves_ulp {p : ℕ} (hp : 3 ≤ p) :
    ∃ a b c d : ℝ, IsBinaryFloat p a ∧ IsBinaryFloat p b ∧
      IsBinaryFloat p c ∧ IsBinaryFloat p d ∧ a * b - c * d ≠ 0 ∧
      |kahanAbMinusCd p a b c d - (a * b - c * d)| =
        (3 / 2) * binadeUlp p (a * b - c * d) := by
  set u : ℝ := unitRoundoff p
  set a : ℝ := (1 + machineEps p) / 2
  set b : ℝ := 1 + machineEps p
  set d : ℝ := 1 - u
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le_eighth : u ≤ 1 / 8 := by
    dsimp [u]; rw [unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 8 := by norm_num
  have heps : machineEps p = 2 * u := machineEps_eq_two_mul_unitRoundoff p
  have hpow_u : (2 : ℝ) ^ p * u = 1 := by
    dsimp [u]
    rw [unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  have hp_split2 : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
    conv_lhs => rw [show p = (p - 2) + 2 by omega, pow_add]
    norm_num; ring
  have hb_fl : IsBinaryFloat p b := isBinaryFloat_one_add_machineEps hp1
  have ha_fl : IsBinaryFloat p a := by
    rw [isBinaryFloat_iff]
    rcases (isBinaryFloat_iff p b).mp hb_fl with h0 | ⟨e, m, hlo, hhi, hbeq⟩
    · exact Or.inl (by dsimp [a, b] at h0 ⊢; linarith)
    · refine Or.inr ⟨e - 1, m, hlo, hhi, ?_⟩
      dsimp [a]; rw [show (1 + machineEps p) / 2 = b * (2 : ℝ) ^ (-1 : ℤ) by
        dsimp [b]; norm_num; ring, hbeq, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; ring
  have hd_fl : IsBinaryFloat p d := by
    have hval : d = ((2 ^ p - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(p : ℤ)) := by
      dsimp [d, u]; rw [← unitRoundoff_def]; push_cast
      change 1 - u = ((2 : ℝ) ^ p - 1) * u; linarith [hpow_u]
    have hpow_pos : (0 : ℤ) < 2 ^ p := by positivity
    have hlt : (((2 ^ p - 1 : ℤ).natAbs : ℤ)) < (2 ^ p : ℤ) := by
      rw [Int.natAbs_of_nonneg (by omega)]; omega
    rw [hval]; exact isBinaryFloat_int_mul_zpow hp1 (-(p : ℤ)) (by exact_mod_cast hlt)
  have ha_eq : a = 1 / 2 + u := by dsimp [a]; rw [heps]; ring
  have hb_eq : b = 1 + 2 * u := by dsimp [b]; rw [heps]
  have hab_eq : a * b = 1 / 2 + 2 * u + 2 * u ^ 2 := by rw [ha_eq, hb_eq]; ring
  have hcd_eq : a * d = 1 / 2 + u / 2 - u ^ 2 := by rw [ha_eq]; dsimp [d]; ring
  have hex_eq : a * b - a * d = (3 / 2) * u + 3 * u ^ 2 := by rw [hab_eq, hcd_eq]; ring
  have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu_sq_le : u ^ 2 ≤ u / 8 := by nlinarith
  have hex_pos : 0 < a * b - a * d := by linarith
  have hu_zpow : u = (2 : ℝ) ^ (-(p : ℤ)) := unitRoundoff_def p
  have h2u_zpow : 2 * u = (2 : ℝ) ^ (-(p : ℤ) + 1) := by
    rw [hu_zpow, add_comm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hex_exp : binadeExponent (a * b - a * d) = -(p : ℤ) := by
    rw [binadeExponent_eq_iff hex_pos.ne', abs_of_pos hex_pos, ← hu_zpow, ← h2u_zpow]
    exact ⟨by linarith, by linarith⟩
  have h2u2_zpow : 2 * u ^ 2 = (2 : ℝ) ^ (-(p : ℤ) + 1 - (p : ℤ)) := by
    rw [hu_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (2 : ℝ) * (2 : ℝ) ^ (-(p : ℤ) + -(p : ℤ)) =
        (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(p : ℤ) + -(p : ℤ)) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  have hex_ulp : binadeUlp p (a * b - a * d) = 2 * u ^ 2 := by
    rw [binadeUlp_of_ne_zero p hex_pos.ne', hex_exp, ← h2u2_zpow]
  have hw_eq : rnBinade p (-(a * d)) = -1 / 2 := by
    rw [rnBinade_neg, show a * d = (2 : ℝ) ^ (-1 : ℤ) + (u / 2 - u ^ 2) by
      rw [hcd_eq]; norm_num; ring]
    have hrn : rnBinade p ((2 : ℝ) ^ (-1 : ℤ) + (u / 2 - u ^ 2)) = (2 : ℝ) ^ (-1 : ℤ) :=
      rnBinade_zpow_two_add_eq_self_of_le hp2 (-1) (by linarith)
        (by change u / 2 - u ^ 2 ≤ (2 : ℝ) ^ (-1 : ℤ) * u; norm_num; linarith)
    rw [hrn]; norm_num
  have hf_eq : fmaBinade p a b (-1 / 2) = 2 * u := by
    rw [fmaBinade_def, hab_eq, show 1 / 2 + 2 * u + 2 * u ^ 2 + -1 / 2 =
      (2 : ℝ) ^ (-(p : ℤ) + 1) + 2 * u ^ 2 by rw [← h2u_zpow]; ring]
    have hrn := rnBinade_zpow_two_add_eq_self_of_le hp2 (-(p : ℤ) + 1) (by positivity)
      (show 2 * u ^ 2 ≤ (2 : ℝ) ^ (-(p : ℤ) + 1) * unitRoundoff p by
        rw [← h2u_zpow]; change 2 * u ^ 2 ≤ 2 * u * u; linarith)
    rw [hrn, ← h2u_zpow]
  have he_cd_eq : fmaBinade p a d (-1 / 2) = u / 2 - u ^ 2 := by
    have h1 := fmaBinade_mul_add_rnBinade_neg_eq hp1 ha_fl hd_fl
    rw [hw_eq] at h1; rw [h1, hcd_eq]; ring
  set y : ℝ := (3 / 2) * u + u ^ 2
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_exp : binadeExponent y = -(p : ℤ) := by
    rw [binadeExponent_eq_iff hy_pos.ne', abs_of_pos hy_pos, ← hu_zpow, ← h2u_zpow]
    exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hy_ulp : binadeUlp p y = 2 * u ^ 2 := by
    rw [binadeUlp_of_ne_zero p hy_pos.ne', hy_exp, ← h2u2_zpow]
  have hy_div : y / (2 * u ^ 2) = ((3 * 2 ^ (p - 2) : ℤ) : ℝ) + 1 / 2 := by
    have hpow2_u : (2 : ℝ) ^ (p - 2) * (4 * u) = 1 := by
      rw [show (2 : ℝ) ^ (p - 2) * (4 * u) = 4 * (2 : ℝ) ^ (p - 2) * u by ring,
        ← hp_split2, hpow_u]
    rw [div_eq_iff (by positivity : 2 * u ^ 2 ≠ 0)]; push_cast; dsimp [y]
    calc (3 / 2) * u + u ^ 2
        = 3 * ((2 : ℝ) ^ (p - 2) * (4 * u)) * (u / 2) + u ^ 2 := by rw [hpow2_u]; ring
      _ = (3 * (2 : ℝ) ^ (p - 2) + 1 / 2) * (2 * u ^ 2) := by ring
  have heven_n : Even ((3 * 2 ^ (p - 2) : ℤ)) := by
    rw [show p - 2 = (p - 3) + 1 by omega, pow_succ']
    exact ⟨3 * (2 : ℤ) ^ (p - 3), by ring⟩
  have hz_eq : kahanAbMinusCd p a b a d = (3 / 2) * u := by
    rw [kahanAbMinusCd_def]; dsimp only
    rw [hw_eq, hf_eq, he_cd_eq, show 2 * u - (u / 2 - u ^ 2) = y by dsimp [y]; ring,
      rnBinade_of_ne_zero p hy_pos.ne', hy_ulp, hy_div, roundEven_add_half_of_even heven_n]
    push_cast
    calc 3 * (2 : ℝ) ^ (p - 2) * (2 * u ^ 2)
        = (3 / 2) * ((2 : ℝ) ^ p * u) * u := by rw [hp_split2]; ring
      _ = (3 / 2) * u := by rw [hpow_u]; ring
  refine ⟨a, b, a, d, ha_fl, hb_fl, ha_fl, hd_fl, hex_pos.ne', ?_⟩
  rw [hz_eq, hex_ulp, hex_eq, show (3 / 2) * u - ((3 / 2) * u + 3 * u ^ 2) = -(3 * u ^ 2) by ring,
    abs_neg, abs_of_pos (by positivity)]
  ring

/-- IEEE-754 binary16 (`p = 11`) attainment of the `(3 / 2) * binadeUlp` error bound for
`kahanAbMinusCd`. -/
theorem exists_kahanAbMinusCd_err_eq_three_halves_ulp_binary16 :
    ∃ a b c d : ℝ, IsBinaryFloat 11 a ∧ IsBinaryFloat 11 b ∧
      IsBinaryFloat 11 c ∧ IsBinaryFloat 11 d ∧ a * b - c * d ≠ 0 ∧
      |kahanAbMinusCd 11 a b c d - (a * b - c * d)| =
        (3 / 2) * binadeUlp 11 (a * b - c * d) :=
  exists_kahanAbMinusCd_err_eq_three_halves_ulp (by omega)

/-- IEEE-754 binary32 (`p = 24`) attainment of the `(3 / 2) * binadeUlp` error bound for
`kahanAbMinusCd`. -/
theorem exists_kahanAbMinusCd_err_eq_three_halves_ulp_binary32 :
    ∃ a b c d : ℝ, IsBinaryFloat 24 a ∧ IsBinaryFloat 24 b ∧
      IsBinaryFloat 24 c ∧ IsBinaryFloat 24 d ∧ a * b - c * d ≠ 0 ∧
      |kahanAbMinusCd 24 a b c d - (a * b - c * d)| =
        (3 / 2) * binadeUlp 24 (a * b - c * d) :=
  exists_kahanAbMinusCd_err_eq_three_halves_ulp (by omega)

/-- IEEE-754 binary64 (`p = 53`) attainment of the `(3 / 2) * binadeUlp` error bound for
`kahanAbMinusCd`. -/
theorem exists_kahanAbMinusCd_err_eq_three_halves_ulp_binary64 :
    ∃ a b c d : ℝ, IsBinaryFloat binary64Precision a ∧ IsBinaryFloat binary64Precision b ∧
      IsBinaryFloat binary64Precision c ∧ IsBinaryFloat binary64Precision d ∧
      a * b - c * d ≠ 0 ∧
      |kahanAbMinusCd binary64Precision a b c d - (a * b - c * d)| =
        (3 / 2) * binadeUlp binary64Precision (a * b - c * d) := by
  rw [binary64Precision_def]
  exact exists_kahanAbMinusCd_err_eq_three_halves_ulp (by omega)

end JeannerodLouvetMuller

end FloatingPoint
