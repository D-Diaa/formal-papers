module

public import PaperLib.NumberTheory.NonzeroSquares.Basic

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.NumberTheory.SumFourSquares

/-!
# Dubouis's Theorem for Four Nonzero Squares

This module defines the four-nonzero-square exceptional set `Nat.isDubouisFourExceptional`,
establishes $4$-adic descent, representability of $4^r m$ for odd $m$ and $r \ge 1$, and
non-representability of every exceptional integer, proves Euler's doubling identity, the
quaternion-square identity, and the $(2, 1, 1, 0)$ norm identity to represent $2c^2$ and $6c^2$
for odd $c \ge 3$, and deduces **Dubouis's theorem for four nonzero squares** via the
Gauss–Legendre three-square theorem.

## Main declarations

* `two_mul_sum_four_squares_eq`, `sum_four_squares_sq_eq`, `six_mul_sum_four_squares_eq`:
  Euler's doubling identity, the quaternion-square norm identity, and the $(2, 1, 1, 0)$
  quaternion norm identity over any commutative ring.
* `Nat.isDubouisFourExceptional`, `Nat.isDubouisFourExceptional_def`,
  `Nat.isDubouisFourExceptional_iff`, `Nat.pos_of_isDubouisFourExceptional`,
  `Nat.not_isDubouisFourExceptional_zero`, `Nat.isDubouisFourExceptional_one`,
  `Nat.isDubouisFourExceptional_fortyOne`, `Nat.isDubouisFourExceptional_two_mul_four_pow`,
  `Nat.isDubouisFourExceptional_six_mul_four_pow`,
  `Nat.isDubouisFourExceptional_fourteen_mul_four_pow`,
  `Nat.not_isDubouisFourExceptional_four_mul_of_odd`,
  `Nat.not_isDubouisFourExceptional_four_pow_mul_of_odd`,
  `Nat.mod_four_eq_two_mul_four_pow_isDubouisFourExceptional_iff`:
  the four-nonzero-square exceptional set
  $\{1, 3, 5, 9, 11, 17, 29, 41\} \cup
  \{2 \cdot 4^r, 6 \cdot 4^r, 14 \cdot 4^r : r \in \mathbb{N}\}$
  and its membership and dyadic criteria.
* `Nat.isSumNonzeroSquares_four_of_eight_dvd`,
  `Nat.four_pow_mul_isSumNonzeroSquares_four_iff`,
  `Nat.isSumNonzeroSquares_four_four_pow_mul_of_odd`,
  `Nat.not_isSumNonzeroSquares_four_of_isDubouisFourExceptional`:
  $8$-divisibility descent, $4$-adic equivalence for $m \equiv 2 \pmod{4}$, representability of
  $4^r m$ for odd $m$ and $r \ge 1$, and non-representability of exceptional integers.
* `Nat.isSumNonzeroSquares_four_two_mul_sq_of_odd`,
  `Nat.isSumNonzeroSquares_four_six_mul_sq_of_odd`:
  representability of $2c^2$ and $6c^2$ as sums of four nonzero squares for odd $c \ge 3$.
* `Nat.isSumNonzeroSquares_four_of_not_isDubouisFourExceptional`,
  `Nat.isSumNonzeroSquares_four_iff_not_isDubouisFourExceptional`, `Nat.sumNonzeroSquaresSet_four`,
  `Nat.not_isSumNonzeroSquares_fortyOne_four`, `Nat.not_isSumNonzeroSquares_two_mul_four_pow_four`,
  `Nat.isSumNonzeroSquares_fortyThree_four`, `Nat.isSumNonzeroSquares_fortyTwo_four`:
  Dubouis's theorem for four nonzero squares and concrete sharpness witnesses.
-/

@[expose] public section

section AlgebraicIdentities

/-- Euler's doubling identity for sums of four squares over any commutative ring. -/
theorem two_mul_sum_four_squares_eq {R : Type*} [CommRing R] (a b c d : R) :
    2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
      (a + b) ^ 2 + (a - b) ^ 2 + (c + d) ^ 2 + (c - d) ^ 2 := by
  ring

/-- The quaternion-square norm identity expressing `(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2` as a
sum of four squares over any commutative ring. -/
theorem sum_four_squares_sq_eq {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 =
      (a ^ 2 - b ^ 2 - c ^ 2 - d ^ 2) ^ 2 +
        (2 * a * b) ^ 2 + (2 * a * c) ^ 2 + (2 * a * d) ^ 2 := by
  ring

/-- The `(2, 1, 1, 0)` quaternion norm identity for `6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)` over any
commutative ring. -/
theorem six_mul_sum_four_squares_eq {R : Type*} [CommRing R] (a b c d : R) :
    6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
      (2 * a - b - c) ^ 2 + (a + 2 * b + d) ^ 2 + (a + 2 * c - d) ^ 2 +
        (2 * d + c - b) ^ 2 := by
  ring

end AlgebraicIdentities

namespace Nat

/-! ### Four-nonzero-square exceptional set -/

/-- A natural number `n` belongs to the four-nonzero-square exceptional set if either
`n ∈ {1, 3, 5, 9, 11, 17, 29, 41}` or `n = 2 * 4 ^ r`, `6 * 4 ^ r`, or `14 * 4 ^ r` for some
`r : ℕ`. -/
def isDubouisFourExceptional (n : ℕ) : Prop :=
  n ∈ ({1, 3, 5, 9, 11, 17, 29, 41} : Finset ℕ) ∨
    ∃ r : ℕ, n = 2 * 4 ^ r ∨ n = 6 * 4 ^ r ∨ n = 14 * 4 ^ r

/-- Defining formula for `Nat.isDubouisFourExceptional`. -/
theorem isDubouisFourExceptional_def (n : ℕ) :
    n.isDubouisFourExceptional =
      (n ∈ ({1, 3, 5, 9, 11, 17, 29, 41} : Finset ℕ) ∨
        ∃ r : ℕ, n = 2 * 4 ^ r ∨ n = 6 * 4 ^ r ∨ n = 14 * 4 ^ r) :=
  rfl

/-- Characterization of `Nat.isDubouisFourExceptional`. -/
@[simp, grind =]
theorem isDubouisFourExceptional_iff (n : ℕ) :
    n.isDubouisFourExceptional ↔
      n ∈ ({1, 3, 5, 9, 11, 17, 29, 41} : Finset ℕ) ∨
        ∃ r : ℕ, n = 2 * 4 ^ r ∨ n = 6 * 4 ^ r ∨ n = 14 * 4 ^ r :=
  Iff.rfl

/-- Every four-nonzero-square exceptional natural number is strictly positive. -/
theorem pos_of_isDubouisFourExceptional {n : ℕ} (hn : n.isDubouisFourExceptional) : 0 < n := by
  rw [isDubouisFourExceptional_iff] at hn
  rcases hn with hmem | ⟨r, rfl | rfl | rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  all_goals positivity

/-- `0` is not in the four-nonzero-square exceptional set. -/
theorem not_isDubouisFourExceptional_zero : ¬ isDubouisFourExceptional 0 :=
  fun h ↦ Nat.lt_irrefl 0 (pos_of_isDubouisFourExceptional h)

/-- `1` is in the four-nonzero-square exceptional set. -/
theorem isDubouisFourExceptional_one : isDubouisFourExceptional 1 := Or.inl (by decide)

/-- `41` is in the four-nonzero-square exceptional set. -/
theorem isDubouisFourExceptional_fortyOne : isDubouisFourExceptional 41 := Or.inl (by decide)

/-- `2 * 4 ^ r` is in the four-nonzero-square exceptional set for every `r : ℕ`. -/
theorem isDubouisFourExceptional_two_mul_four_pow (r : ℕ) :
    isDubouisFourExceptional (2 * 4 ^ r) := Or.inr ⟨r, Or.inl rfl⟩

/-- `6 * 4 ^ r` is in the four-nonzero-square exceptional set for every `r : ℕ`. -/
theorem isDubouisFourExceptional_six_mul_four_pow (r : ℕ) :
    isDubouisFourExceptional (6 * 4 ^ r) := Or.inr ⟨r, Or.inr (Or.inl rfl)⟩

/-- `14 * 4 ^ r` is in the four-nonzero-square exceptional set for every `r : ℕ`. -/
theorem isDubouisFourExceptional_fourteen_mul_four_pow (r : ℕ) :
    isDubouisFourExceptional (14 * 4 ^ r) := Or.inr ⟨r, Or.inr (Or.inr rfl)⟩

private lemma not_four_pow_mul_odd_eq_mul_four_pow {a m r k : ℕ}
    (ha : a % 4 = 2) (hm : Odd m) : 4 ^ r * m ≠ a * 4 ^ k := by
  induction r generalizing k with
  | zero =>
    intro h; simp only [pow_zero, one_mul] at h
    exact (Nat.not_odd_iff_even.mpr
      (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (by omega) _))) (h ▸ hm)
  | succ r ih =>
    intro h
    rcases k with _ | k
    · have h4 : 4 ∣ a := ⟨4 ^ r * m, by
        simp only [pow_zero, mul_one] at h; rw [← h, pow_succ']; ring⟩
      omega
    · exact ih (Nat.mul_left_cancel (by decide : 0 < 4)
        (by calc 4 * (4 ^ r * m) = 4 ^ (r + 1) * m := by rw [pow_succ']; ring
          _ = a * 4 ^ (k + 1) := h
          _ = 4 * (a * 4 ^ k) := by rw [pow_succ']; ring))

/-- For odd `m` and `1 ≤ r`, `4 ^ r * m` is not in the four-nonzero-square exceptional set. -/
theorem not_isDubouisFourExceptional_four_pow_mul_of_odd {m r : ℕ} (hm : Odd m) (hr : 1 ≤ r) :
    ¬ isDubouisFourExceptional (4 ^ r * m) := by
  rw [isDubouisFourExceptional_iff]
  rintro (hmem | ⟨k, hk | hk | hk⟩)
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    have heven : (4 ^ (r' + 1) * m) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨2 * 4 ^ r' * m, by rw [pow_succ']; ring⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · exact not_four_pow_mul_odd_eq_mul_four_pow (by decide) hm hk
  · exact not_four_pow_mul_odd_eq_mul_four_pow (by decide) hm hk
  · exact not_four_pow_mul_odd_eq_mul_four_pow (by decide) hm hk

/-- For odd `m`, `4 * m` is not in the four-nonzero-square exceptional set. -/
theorem not_isDubouisFourExceptional_four_mul_of_odd {m : ℕ} (hm : Odd m) :
    ¬ isDubouisFourExceptional (4 * m) := by
  simpa using not_isDubouisFourExceptional_four_pow_mul_of_odd hm (r := 1) le_rfl

private lemma eq_of_mod_four_eq_two_mul_four_pow_eq {m a r k : ℕ}
    (hm : m % 4 = 2) (ha : a % 4 = 2) (h : m * 4 ^ r = a * 4 ^ k) : m = a := by
  induction r generalizing k with
  | zero =>
    rcases k with _ | k
    · simpa using h
    · have h4 : 4 ∣ m := ⟨a * 4 ^ k, by simp only [pow_zero, mul_one] at h; rw [h, pow_succ']; ring⟩
      omega
  | succ r ih =>
    rcases k with _ | k
    · have h4 : 4 ∣ a := ⟨m * 4 ^ r, by
        simp only [pow_zero, mul_one] at h; rw [← h, pow_succ']; ring⟩
      omega
    · exact ih (Nat.mul_left_cancel (by decide : 0 < 4)
        (by calc 4 * (m * 4 ^ r) = m * 4 ^ (r + 1) := by rw [pow_succ']; ring
          _ = a * 4 ^ (k + 1) := h
          _ = 4 * (a * 4 ^ k) := by rw [pow_succ']; ring))

/-- For `m ≡ 2 (mod 4)` and `r : ℕ`, `m * 4 ^ r` belongs to the four-nonzero-square exceptional
set if and only if `m ∈ {2, 6, 14}`. -/
theorem mod_four_eq_two_mul_four_pow_isDubouisFourExceptional_iff {m : ℕ}
    (hm : m % 4 = 2) (r : ℕ) :
    isDubouisFourExceptional (m * 4 ^ r) ↔ m = 2 ∨ m = 6 ∨ m = 14 := by
  constructor
  · rw [isDubouisFourExceptional_iff]
    rintro (hmem | ⟨k, hk | hk | hk⟩)
    · have heven : (m * 4 ^ r) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by omega : 2 ∣ m) _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
    · exact Or.inl (eq_of_mod_four_eq_two_mul_four_pow_eq hm (by decide) hk)
    · exact Or.inr (Or.inl (eq_of_mod_four_eq_two_mul_four_pow_eq hm (by decide) hk))
    · exact Or.inr (Or.inr (eq_of_mod_four_eq_two_mul_four_pow_eq hm (by decide) hk))
  · rintro (rfl | rfl | rfl)
    · exact isDubouisFourExceptional_two_mul_four_pow r
    · exact isDubouisFourExceptional_six_mul_four_pow r
    · exact isDubouisFourExceptional_fourteen_mul_four_pow r

/-! ### $4$-adic descent and non-representability of exceptional integers -/

private lemma sq_mod_four_eq (t : ℕ) : t ^ 2 % 4 = t % 2 := by
  have hdiv : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  have hsq : t ^ 2 = 4 * ((t / 2) ^ 2 + (t / 2) * (t % 2)) + (t % 2) ^ 2 := by
    conv_lhs => rw [hdiv]
    ring
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> rw [hsq, ht] <;> norm_num

/-- If `8 ∣ n` and `n` is a sum of four nonzero squares, then `n / 4` is also a sum of four
nonzero squares. -/
theorem isSumNonzeroSquares_four_of_eight_dvd {n : ℕ} (h8 : 8 ∣ n)
    (hn : n.IsSumNonzeroSquares 4) : (n / 4).IsSumNonzeroSquares 4 := by
  rw [isSumNonzeroSquares_four_iff] at hn ⊢
  rcases hn with ⟨a, b, c, d, ha, hb, hc, hd, habcd⟩
  have ha4 := sq_mod_four_eq a
  have hb4 := sq_mod_four_eq b
  have hc4 := sq_mod_four_eq c
  have hd4 := sq_mod_four_eq d
  have hn8 : n % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  have ha2 : a % 2 = 0 := by
    by_contra hane
    have ha8 := odd_sq_emod_eight (Nat.odd_iff.mpr (by omega : a % 2 = 1))
    have hb8 := odd_sq_emod_eight (Nat.odd_iff.mpr (by omega : b % 2 = 1))
    have hc8 := odd_sq_emod_eight (Nat.odd_iff.mpr (by omega : c % 2 = 1))
    have hd8 := odd_sq_emod_eight (Nat.odd_iff.mpr (by omega : d % 2 = 1))
    omega
  obtain ⟨a', rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
  obtain ⟨b', rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : b % 2 = 0)
  obtain ⟨c', rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : c % 2 = 0)
  obtain ⟨d', rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : d % 2 = 0)
  refine ⟨a', b', c', d', by omega, by omega, by omega, by omega,
    Nat.mul_left_cancel (by decide : 0 < 4) ?_⟩
  have : 4 * (n / 4) = n := Nat.mul_div_cancel' (dvd_trans (by decide : 4 ∣ 8) h8)
  linarith [habcd, show (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 + (2 * d') ^ 2 =
    4 * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2) by ring]

/-- For `m ≡ 2 (mod 4)` and `r : ℕ`, `m * 4 ^ r` is a sum of four nonzero squares if and only if
`m` is a sum of four nonzero squares. -/
theorem four_pow_mul_isSumNonzeroSquares_four_iff {m r : ℕ} (hm : m % 4 = 2) :
    (m * 4 ^ r).IsSumNonzeroSquares 4 ↔ m.IsSumNonzeroSquares 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · intro h
      have h8 : 8 ∣ m * 4 ^ (r + 1) :=
        (by decide : 8 = 2 * 4) ▸ Nat.mul_dvd_mul (by omega : 2 ∣ m) ⟨4 ^ r, by rw [pow_succ']⟩
      have hdiv : m * 4 ^ (r + 1) / 4 = m * 4 ^ r := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
      exact ih.mp (hdiv ▸ isSumNonzeroSquares_four_of_eight_dvd h8 h)
    · intro h
      have hmul := (ih.mpr h).mul_sq (d := 2) (by decide)
      rwa [show 2 ^ 2 * (m * 4 ^ r) = m * 4 ^ (r + 1) by rw [pow_succ]; ring] at hmul

private lemma int_ne_zero_of_odd {x : ℤ} (hx : Odd x) : x ≠ 0 := by
  have := Int.odd_iff.mp hx; omega

private lemma odd_natAbs_of_odd {x : ℤ} (hx : Odd x) : Odd x.natAbs := by
  rw [Nat.odd_iff]; have := Int.odd_iff.mp hx; omega

private lemma isSumNonzeroSquares_four_of_int {n : ℕ} (a b c d : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ)) : n.IsSumNonzeroSquares 4 := by
  refine isSumNonzeroSquares_four_iff.mpr
    ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, Int.natAbs_pos.mpr ha, Int.natAbs_pos.mpr hb,
      Int.natAbs_pos.mpr hc, Int.natAbs_pos.mpr hd, ?_⟩
  rw [← Int.natCast_inj]; push_cast; simpa only [sq_abs] using h

/-- For every odd natural number `m` and `r ≥ 1`, `4 ^ r * m` is a sum of four nonzero squares. -/
theorem isSumNonzeroSquares_four_four_pow_mul_of_odd {m r : ℕ} (hm : Odd m) (hr : 1 ≤ r) :
    (4 ^ r * m).IsSumNonzeroSquares 4 := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three k
  have h4m : (4 * (2 * k + 1)).IsSumNonzeroSquares 4 := by
    refine isSumNonzeroSquares_four_of_int x y z 1
      (int_ne_zero_of_odd hx) (int_ne_zero_of_odd hy) (int_ne_zero_of_odd hz) (by decide) ?_
    push_cast; linarith [hxyz]
  have hmul := h4m.mul_sq (d := 2 ^ (r - 1)) (Nat.two_pow_pos (r - 1))
  rwa [show (2 ^ (r - 1)) ^ 2 * (4 * (2 * k + 1)) = 4 ^ r * (2 * k + 1) by
    rw [← pow_mul, mul_comm (r - 1) 2, pow_mul, show 2 ^ 2 = 4 by decide]
    calc 4 ^ (r - 1) * (4 * (2 * k + 1)) = 4 ^ (r - 1 + 1) * (2 * k + 1) := by
          rw [pow_succ]; ring
      _ = 4 ^ r * (2 * k + 1) := by rw [Nat.sub_add_cancel hr]] at hmul

private lemma not_isSumNonzeroSquares_six_four : ¬ IsSumNonzeroSquares 6 4 := by
  rw [isSumNonzeroSquares_four_iff]
  rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
  have : a = 1 := by nlinarith
  have : b = 1 := by nlinarith
  have : c = 1 := by nlinarith
  have : d = 1 := by nlinarith
  subst_vars; omega

private lemma three_eq_three_or_six_le {m : ℕ} (hm : m.IsSumNonzeroSquares 3) :
    m = 3 ∨ 6 ≤ m := by
  rw [isSumNonzeroSquares_three_iff] at hm
  rcases hm with ⟨a, b, c, ha, hb, hc, rfl⟩
  by_cases h1 : a = 1 ∧ b = 1 ∧ c = 1
  · left; rcases h1 with ⟨rfl, rfl, rfl⟩; decide
  · right
    have : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by omega
    rcases this with h | h | h <;> nlinarith

private lemma not_isSumNonzeroSquares_five_three : ¬ IsSumNonzeroSquares 5 3 := by
  intro h
  rcases three_eq_three_or_six_le h with h3 | h6 <;> omega

private lemma le_two_of_add_three_sq_eq_fourteen (x y z w : ℕ)
    (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 14) : x ≤ 2 := by
  by_contra hx2
  have hx3 : x = 3 := by nlinarith
  subst hx3
  exact not_isSumNonzeroSquares_five_three
    (isSumNonzeroSquares_three_iff.mpr ⟨y, z, w, hy, hz, hw, by omega⟩)

private lemma sq_mod_three_eq_one_of_le_two {x : ℕ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    x ^ 2 % 3 = 1 := by
  rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> decide

private lemma not_isSumNonzeroSquares_fourteen_four : ¬ IsSumNonzeroSquares 14 4 := by
  rw [isSumNonzeroSquares_four_iff]
  rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
  have ha3 := sq_mod_three_eq_one_of_le_two ha
    (le_two_of_add_three_sq_eq_fourteen a b c d hb hc hd h)
  have hb3 := sq_mod_three_eq_one_of_le_two hb
    (le_two_of_add_three_sq_eq_fourteen b a c d ha hc hd (by linarith))
  have hc3 := sq_mod_three_eq_one_of_le_two hc
    (le_two_of_add_three_sq_eq_fourteen c a b d ha hb hd (by linarith))
  have hd3 := sq_mod_three_eq_one_of_le_two hd
    (le_two_of_add_three_sq_eq_fourteen d a b c ha hb hc (by linarith))
  omega

private lemma exists_sq_add_four_mul_three_sq (x y z w n : ℕ)
    (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hx1 : x % 2 = 1) (hy0 : y % 2 = 0) (hz0 : z % 2 = 0) (hw0 : w % 2 = 0)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) :
    ∃ u m : ℕ, Odd u ∧ m.IsSumNonzeroSquares 3 ∧ u ^ 2 + 4 * m = n := by
  obtain ⟨y', rfl⟩ := Nat.dvd_of_mod_eq_zero hy0
  obtain ⟨z', rfl⟩ := Nat.dvd_of_mod_eq_zero hz0
  obtain ⟨w', rfl⟩ := Nat.dvd_of_mod_eq_zero hw0
  refine ⟨x, y' ^ 2 + z' ^ 2 + w' ^ 2, Nat.odd_iff.mpr hx1,
    isSumNonzeroSquares_three_iff.mpr ⟨y', z', w', by omega, by omega, by omega, rfl⟩, by linarith⟩

private lemma isSumNonzeroSquares_four_mod_four_eq_one_decomp {n : ℕ} (hn4 : n % 4 = 1)
    (hn : n.IsSumNonzeroSquares 4) :
    ∃ x m : ℕ, Odd x ∧ m.IsSumNonzeroSquares 3 ∧ x ^ 2 + 4 * m = n := by
  rw [isSumNonzeroSquares_four_iff] at hn
  rcases hn with ⟨a, b, c, d, ha, hb, hc, hd, habcd⟩
  have ha4 := sq_mod_four_eq a; have hb4 := sq_mod_four_eq b
  have hc4 := sq_mod_four_eq c; have hd4 := sq_mod_four_eq d
  have hsum : a % 2 + b % 2 + c % 2 + d % 2 = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
      · exact exists_sq_add_four_mul_three_sq d a b c n ha hb hc
          (by omega) ha0 hb0 hc0 (by linarith)
      · exact exists_sq_add_four_mul_three_sq c a b d n ha hb hd
          hc1 ha0 hb0 (by omega) (by linarith)
    · exact exists_sq_add_four_mul_three_sq b a c d n ha hc hd
        hb1 ha0 (by omega) (by omega) (by linarith)
  · exact exists_sq_add_four_mul_three_sq a b c d n hb hc hd
      ha1 (by omega) (by omega) (by omega) habcd

private lemma not_isSumNonzeroSquares_eight_three : ¬ IsSumNonzeroSquares 8 3 := by
  rw [isSumNonzeroSquares_three_iff]
  rintro ⟨a, b, c, ha, hb, hc, h⟩
  have ha4 := sq_mod_four_eq a; have hb4 := sq_mod_four_eq b; have hc4 := sq_mod_four_eq c
  have : 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c := ⟨by omega, by omega, by omega⟩
  nlinarith

private lemma not_isSumNonzeroSquares_ten_three : ¬ IsSumNonzeroSquares 10 3 := by
  rw [isSumNonzeroSquares_three_iff]
  rintro ⟨a, b, c, ha, hb, hc, h⟩
  have ha3 := sq_mod_three_eq_one_of_le_two ha (by nlinarith)
  have hb3 := sq_mod_three_eq_one_of_le_two hb (by nlinarith)
  have hc3 := sq_mod_three_eq_one_of_le_two hc (by nlinarith)
  omega

private lemma not_isSumNonzeroSquares_eleven_four : ¬ IsSumNonzeroSquares 11 4 := by
  rw [isSumNonzeroSquares_four_iff]
  rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
  have ha4 := sq_mod_four_eq a; have hb4 := sq_mod_four_eq b
  have hc4 := sq_mod_four_eq c; have hd4 := sq_mod_four_eq d
  have ha8 := sq_emod_eight_mem a; have hb8 := sq_emod_eight_mem b
  have hc8 := sq_emod_eight_mem c; have hd8 := sq_emod_eight_mem d
  have not_three_odd : ∀ u v w e : ℕ, 0 < e → e % 2 = 0 →
      u ^ 2 % 8 = 1 → v ^ 2 % 8 = 1 → w ^ 2 % 8 = 1 →
      u ^ 2 + v ^ 2 + w ^ 2 + e ^ 2 = 11 → False := by
    intro u v w e he0 he2 hu hv hw heq
    have he4 : e ≤ 2 := by
      have : 1 ≤ u ^ 2 ∧ 1 ≤ v ^ 2 ∧ 1 ≤ w ^ 2 := by omega
      nlinarith
    rw [(by omega : e = 2)] at heq; omega
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · exact not_three_odd b c d a ha ha0 (by omega) (by omega) (by omega) (by linarith)
  · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · exact not_three_odd a c d b hb hb0 (by omega) (by omega) (by omega) (by linarith)
    · rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
      · exact not_three_odd a b d c hc hc0 (by omega) (by omega) (by omega) (by linarith)
      · exact not_three_odd a b c d hd (by omega) (by omega) (by omega) (by omega) h

private lemma not_isSumNonzeroSquares_mod_four_eq_one {n : ℕ} (hn4 : n % 4 = 1)
    (hcheck : ∀ x m : ℕ, Odd x → m.IsSumNonzeroSquares 3 → x ^ 2 + 4 * m = n → False) :
    ¬ n.IsSumNonzeroSquares 4 := by
  intro h
  obtain ⟨x, m, hx, hm, hxm⟩ := isSumNonzeroSquares_four_mod_four_eq_one_decomp hn4 h
  exact hcheck x m hx hm hxm

private lemma not_isSumNonzeroSquares_small_odd_four {n : ℕ}
    (hn : n ∈ ({1, 3, 5, 9, 11, 17, 29, 41} : Finset ℕ)) : ¬ n.IsSumNonzeroSquares 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact IsSumNonzeroSquares.not_of_lt (by decide)
  · exact IsSumNonzeroSquares.not_of_lt (by decide)
  · rw [isSumNonzeroSquares_four_iff]
    rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; omega
  · exact not_isSumNonzeroSquares_mod_four_eq_one rfl fun x m hx hm hxm ↦ by
      have := hm.le; have := hx.pos; nlinarith
  · exact not_isSumNonzeroSquares_eleven_four
  · exact not_isSumNonzeroSquares_mod_four_eq_one rfl fun x m hx hm hxm ↦ by
      have := hm.le; have := Nat.odd_iff.mp hx
      have hx1 : x = 1 := by
        by_contra hne
        have : 3 ≤ x := by omega
        nlinarith
      subst hx1; rcases three_eq_three_or_six_le hm with h3 | h6 <;> omega
  · exact not_isSumNonzeroSquares_mod_four_eq_one rfl fun x m hx hm hxm ↦ by
      have := hm.le; have : x ≤ 4 := by nlinarith
      have := Nat.odd_iff.mp hx
      rcases (by omega : x = 1 ∨ x = 3) with rfl | rfl
      · obtain ⟨a, b, c, _, _, _, habc⟩ :=
          isSumNonzeroSquares_three_iff.mp ((by omega : m = 7) ▸ hm)
        exact isThreeSquareExceptional_seven.not_isSumThreeSquares
          ((isSumThreeSquares_iff 7).mpr ⟨a, b, c, habc⟩)
      · rcases three_eq_three_or_six_le hm with h3 | h6 <;> omega
  · exact not_isSumNonzeroSquares_mod_four_eq_one rfl fun x m hx hm hxm ↦ by
      have := hm.le; have : x ≤ 5 := by nlinarith
      have := Nat.odd_iff.mp hx
      rcases (by omega : x = 1 ∨ x = 3 ∨ x = 5) with rfl | rfl | rfl
      · exact not_isSumNonzeroSquares_ten_three ((by omega : m = 10) ▸ hm)
      · exact not_isSumNonzeroSquares_eight_three ((by omega : m = 8) ▸ hm)
      · rcases three_eq_three_or_six_le hm with h3 | h6 <;> omega

/-- No element of the four-nonzero-square exceptional set is a sum of four nonzero squares. -/
theorem not_isSumNonzeroSquares_four_of_isDubouisFourExceptional {n : ℕ}
    (hn : n.isDubouisFourExceptional) : ¬ n.IsSumNonzeroSquares 4 := by
  rw [isDubouisFourExceptional_iff] at hn
  rcases hn with hmem | ⟨r, rfl | rfl | rfl⟩
  · exact not_isSumNonzeroSquares_small_odd_four hmem
  · rw [four_pow_mul_isSumNonzeroSquares_four_iff (by decide)]
    exact IsSumNonzeroSquares.not_of_lt (by decide)
  · rw [four_pow_mul_isSumNonzeroSquares_four_iff (by decide)]
    exact not_isSumNonzeroSquares_six_four
  · rw [four_pow_mul_isSumNonzeroSquares_four_iff (by decide)]
    exact not_isSumNonzeroSquares_fourteen_four

/-! ### Representations of $2c^2$ and $6c^2$ for odd $c \ge 3$ -/

private lemma swap2_sq (x y : ℕ) :
    ∃ a b : ℕ, b ≤ a ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ a ^ 2 + b ^ 2 = x ^ 2 + y ^ 2 := by
  rcases le_total y x with h | h
  · exact ⟨x, y, h, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨y, x, h, Or.inr ⟨rfl, rfl⟩, add_comm _ _⟩

private lemma exists_sorted_four_squares_eq (n : ℕ) :
    ∃ u v w t : ℕ, t ≤ w ∧ w ≤ v ∧ v ≤ u ∧ u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2 = n := by
  obtain ⟨a, b, c, d, h0⟩ := Nat.sum_four_squares n
  obtain ⟨a₁, b₁, h1, _, hs1⟩ := swap2_sq a b
  obtain ⟨c₁, d₁, h2, _, hs2⟩ := swap2_sq c d
  obtain ⟨u, c₂, h3, ho3, hs3⟩ := swap2_sq a₁ c₁
  obtain ⟨b₂, t, h4, ho4, hs4⟩ := swap2_sq b₁ d₁
  obtain ⟨v, w, h5, ho5, hs5⟩ := swap2_sq b₂ c₂
  exact ⟨u, v, w, t, by omega, h5, by omega, by linarith⟩

private lemma add_ne_zero_of_odd_even {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    a + b ≠ 0 := by omega

private lemma sub_ne_zero_of_odd_even {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    a - b ≠ 0 := by omega

private lemma add_two_mul_add_ne_zero {a b c : ℤ} (ha : a % 2 = 1) (hc : c % 2 = 0) :
    a + 2 * b + c ≠ 0 := by omega

private lemma add_two_mul_sub_ne_zero {a b c : ℤ} (ha : a % 2 = 1) (hc : c % 2 = 0) :
    a + 2 * b - c ≠ 0 := by omega

private lemma two_and_six_mul_prime_sq_case1 {p u v : ℕ}
    (hp_odd : Odd p) (hv_pos : 1 ≤ v) (hvu : v ≤ u) (huv : u ^ 2 + v ^ 2 = p) :
    (2 * p ^ 2).IsSumNonzeroSquares 4 ∧ (6 * p ^ 2).IsSumNonzeroSquares 4 := by
  have hvu_lt : v < u := by
    by_contra hge
    rw [(by omega : u = v)] at huv
    exact (Nat.not_odd_iff_even.mpr ⟨v ^ 2, huv.symm⟩) hp_odd
  let A : ℤ := (u : ℤ) ^ 2 - (v : ℤ) ^ 2
  let B : ℤ := 2 * ((u : ℤ) * (v : ℤ))
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast lt_of_lt_of_le hv_pos hvu
  have hv_posZ : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv_pos
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hp_int : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast huv
  have hp_mod2 : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hp_odd
  have hAB_sq : A ^ 2 + B ^ 2 = (p : ℤ) ^ 2 := by
    calc A ^ 2 + B ^ 2 = ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) ^ 2 := by dsimp only [A, B]; ring
      _ = (p : ℤ) ^ 2 := by rw [hp_int]
  have hA_mod2 : A % 2 = 1 := by
    rw [show A = (p : ℤ) - 2 * (v : ℤ) ^ 2 by dsimp only [A]; linarith [hp_int]]; omega
  have hB_mod2 : B % 2 = 0 := by dsimp only [B]; omega
  constructor
  · refine isSumNonzeroSquares_four_of_int A A B B
      hA_pos.ne' hA_pos.ne' hB_pos.ne' hB_pos.ne' ?_
    push_cast; linarith [hAB_sq]
  · refine isSumNonzeroSquares_four_of_int (2 * A) (A + B) (A - B) (2 * B)
      (by linarith [hA_pos]) (add_ne_zero_of_odd_even hA_mod2 hB_mod2)
      (sub_ne_zero_of_odd_even hA_mod2 hB_mod2) (by linarith [hB_pos]) ?_
    have h6 := six_mul_sum_four_squares_eq A 0 0 B
    push_cast
    linarith [hAB_sq, h6, show (2 * A - 0 - 0) ^ 2 + (A + 2 * 0 + B) ^ 2 +
      (A + 2 * 0 - B) ^ 2 + (2 * B + 0 - 0) ^ 2 =
      (2 * A) ^ 2 + (A + B) ^ 2 + (A - B) ^ 2 + (2 * B) ^ 2 by ring]

private lemma two_and_six_mul_prime_sq_case2 {p u v w : ℕ}
    (hp_odd : Odd p) (hw_pos : 0 < w) (hwv : w ≤ v) (hvu : v ≤ u)
    (huvw : u ^ 2 + v ^ 2 + w ^ 2 = p) :
    (2 * p ^ 2).IsSumNonzeroSquares 4 ∧ (6 * p ^ 2).IsSumNonzeroSquares 4 := by
  have hv_posZ : (0 : ℤ) < (v : ℤ) := by exact_mod_cast lt_of_lt_of_le hw_pos hwv
  have hu_posZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast lt_of_lt_of_le hw_pos (le_trans hwv hvu)
  have hw_posZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw_pos
  have hp_int : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast huvw
  have hp_mod2 : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hp_odd
  let A : ℤ := (u : ℤ) ^ 2 - (v : ℤ) ^ 2 - (w : ℤ) ^ 2
  have hA_mod2 : A % 2 = 1 := by
    rw [show A = (p : ℤ) - 2 * ((v : ℤ) ^ 2 + (w : ℤ) ^ 2) by dsimp only [A]; linarith [hp_int]]
    omega
  constructor
  · let B : ℤ := 2 * ((u : ℤ) * (v : ℤ))
    let C : ℤ := 2 * ((u : ℤ) * (w : ℤ))
    have hB_mod2 : B % 2 = 0 := by dsimp only [B]; omega
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hq : A ^ 2 + B ^ 2 + C ^ 2 = (p : ℤ) ^ 2 := by
      have hid := sum_four_squares_sq_eq (u : ℤ) (v : ℤ) (w : ℤ) 0
      rw [show (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 + 0 ^ 2 = (p : ℤ) by simpa using hp_int]
        at hid
      dsimp only [A, B, C]; linarith [hid]
    have h2 := two_mul_sum_four_squares_eq A B C 0
    refine isSumNonzeroSquares_four_of_int (A + B) (A - B) C C
      (add_ne_zero_of_odd_even hA_mod2 hB_mod2) (sub_ne_zero_of_odd_even hA_mod2 hB_mod2)
      hC_pos.ne' hC_pos.ne' ?_
    push_cast; linarith [hq, h2, show (C + 0) ^ 2 + (C - 0) ^ 2 = C ^ 2 + C ^ 2 by ring]
  · have hcase2_sign : ∀ y z : ℤ, y ^ 2 = (v : ℤ) ^ 2 → z ^ 2 = (w : ℤ) ^ 2 →
        2 * A - 2 * ((u : ℤ) * y) ≠ 0 → 2 * (2 * ((u : ℤ) * z)) - 2 * ((u : ℤ) * y) ≠ 0 →
        (6 * p ^ 2).IsSumNonzeroSquares 4 := by
      intro y z hy2 hz2 h2AB h2CB
      let B := 2 * ((u : ℤ) * y); let C := 2 * ((u : ℤ) * z)
      have hC_mod2 : C % 2 = 0 := by dsimp only [C]; omega
      have hq : A ^ 2 + B ^ 2 + C ^ 2 = (p : ℤ) ^ 2 := by
        have hid := sum_four_squares_sq_eq (u : ℤ) y z 0
        rw [show (u : ℤ) ^ 2 + y ^ 2 + z ^ 2 + 0 ^ 2 = (p : ℤ) by
          rw [hy2, hz2]; simpa using hp_int] at hid
        rw [← show A = (u : ℤ) ^ 2 - y ^ 2 - z ^ 2 by rw [hy2, hz2]] at hid
        dsimp only [B, C]; linarith [hid]
      have h6 := six_mul_sum_four_squares_eq A B 0 C
      refine isSumNonzeroSquares_four_of_int
        (2 * A - B) (A + 2 * B + C) (A - C) (2 * C - B) h2AB
        (add_two_mul_add_ne_zero hA_mod2 hC_mod2) (sub_ne_zero_of_odd_even hA_mod2 hC_mod2)
        h2CB ?_
      push_cast; linarith [hq, h6]
    have huv_pos : 0 < 2 * ((u : ℤ) * (v : ℤ)) := by positivity
    have huw_pos : 0 < 2 * ((u : ℤ) * (w : ℤ)) := by positivity
    rcases lt_or_gt_of_ne (by omega : A ≠ 0) with hA_neg | hA_pos
    · exact hcase2_sign (v : ℤ) (-(w : ℤ)) rfl (by ring) (by linarith) (by linarith)
    · exact hcase2_sign (-(v : ℤ)) (w : ℤ) (by ring) rfl (by linarith) (by linarith)

private lemma two_and_six_mul_prime_sq_case3 {p u v w t : ℕ}
    (hp_odd : Odd p) (ht_pos : 0 < t) (htw : t ≤ w) (hwv : w ≤ v) (hvu : v ≤ u)
    (huvwt : u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2 = p) :
    (2 * p ^ 2).IsSumNonzeroSquares 4 ∧ (6 * p ^ 2).IsSumNonzeroSquares 4 := by
  have htu_lt : t < u := by
    by_contra hge
    rw [(by omega : u = t), (by omega : v = t), (by omega : w = t)] at huvwt
    exact (Nat.not_odd_iff_even.mpr ⟨2 * t ^ 2, by rw [← huvwt]; ring⟩) hp_odd
  have ht_posZ : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht_pos
  have hw_posZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast lt_of_lt_of_le ht_pos htw
  have hv_posZ : (0 : ℤ) < (v : ℤ) := by exact_mod_cast lt_of_lt_of_le ht_pos (le_trans htw hwv)
  have hu_posZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast lt_of_lt_of_le ht_pos (by omega)
  have hp_int : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 + (t : ℤ) ^ 2 = (p : ℤ) := by
    exact_mod_cast huvwt
  have hp_v : (v : ℤ) ^ 2 + (w : ℤ) ^ 2 + (u : ℤ) ^ 2 + (t : ℤ) ^ 2 = (p : ℤ) := by
    linarith [hp_int]
  have hp_mod2 : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hp_odd
  let A : ℤ := (v : ℤ) ^ 2 - (w : ℤ) ^ 2 - (u : ℤ) ^ 2 - (t : ℤ) ^ 2
  have hA_mod2 : A % 2 = 1 := by
    rw [show A = 2 * (v : ℤ) ^ 2 - (p : ℤ) by dsimp only [A]; linarith [hp_int]]; omega
  constructor
  · let B : ℤ := 2 * ((v : ℤ) * (w : ℤ))
    let C : ℤ := 2 * ((v : ℤ) * (u : ℤ))
    let D : ℤ := 2 * ((v : ℤ) * (t : ℤ))
    have hB_mod2 : B % 2 = 0 := by dsimp only [B]; omega
    have hCD_pos : 0 < C + D := by dsimp only [C, D]; positivity
    have hCD_sub_pos : 0 < C - D := by
      have : (t : ℤ) < (u : ℤ) := by exact_mod_cast htu_lt
      dsimp only [C, D]; nlinarith
    have hq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (p : ℤ) ^ 2 := by
      have hid := sum_four_squares_sq_eq (v : ℤ) (w : ℤ) (u : ℤ) (t : ℤ)
      rw [hp_v] at hid; dsimp only [A, B, C, D]; linarith [hid]
    have h2 := two_mul_sum_four_squares_eq A B C D
    refine isSumNonzeroSquares_four_of_int (A + B) (A - B) (C + D) (C - D)
      (add_ne_zero_of_odd_even hA_mod2 hB_mod2) (sub_ne_zero_of_odd_even hA_mod2 hB_mod2)
      hCD_pos.ne' hCD_sub_pos.ne' ?_
    push_cast; linarith [hq, h2]
  · have hcase3_sign : ∀ y z s : ℤ, y ^ 2 = (w : ℤ) ^ 2 → z ^ 2 = (u : ℤ) ^ 2 →
        s ^ 2 = (t : ℤ) ^ 2 → 2 * A - 2 * ((v : ℤ) * y) - 2 * ((v : ℤ) * z) ≠ 0 →
        2 * (2 * ((v : ℤ) * s)) + 2 * ((v : ℤ) * z) - 2 * ((v : ℤ) * y) ≠ 0 →
        (6 * p ^ 2).IsSumNonzeroSquares 4 := by
      intro y z s hy2 hz2 hs2 hfirst hfourth
      let B := 2 * ((v : ℤ) * y); let C := 2 * ((v : ℤ) * z); let D := 2 * ((v : ℤ) * s)
      have hD_mod2 : D % 2 = 0 := by dsimp only [D]; omega
      have hq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (p : ℤ) ^ 2 := by
        have hid := sum_four_squares_sq_eq (v : ℤ) y z s
        rw [show (v : ℤ) ^ 2 + y ^ 2 + z ^ 2 + s ^ 2 = (p : ℤ) by
          rw [hy2, hz2, hs2]; exact hp_v] at hid
        rw [← show A = (v : ℤ) ^ 2 - y ^ 2 - z ^ 2 - s ^ 2 by rw [hy2, hz2, hs2]] at hid
        dsimp only [B, C, D]; linarith [hid]
      have h6 := six_mul_sum_four_squares_eq A B C D
      refine isSumNonzeroSquares_four_of_int
        (2 * A - B - C) (A + 2 * B + D) (A + 2 * C - D) (2 * D + C - B) hfirst
        (add_two_mul_add_ne_zero hA_mod2 hD_mod2)
        (add_two_mul_sub_ne_zero hA_mod2 hD_mod2) hfourth ?_
      push_cast; linarith [hq, h6]
    have hvw_pos : 0 < 2 * ((v : ℤ) * (w : ℤ)) := by positivity
    have hvu_pos : 0 < 2 * ((v : ℤ) * (u : ℤ)) := by positivity
    have hvt_pos : 0 < 2 * ((v : ℤ) * (t : ℤ)) := by positivity
    rcases lt_or_gt_of_ne (by omega : A ≠ 0) with hA_neg | hA_pos
    · by_cases hwu : w = u
      · exact hcase3_sign (w : ℤ) (u : ℤ) (t : ℤ) rfl rfl rfl (by linarith) (by rw [hwu]; linarith)
      · have : (w : ℤ) < (u : ℤ) := by exact_mod_cast lt_of_le_of_ne (le_trans hwv hvu) hwu
        have hvw_lt : 2 * ((v : ℤ) * (w : ℤ)) < 2 * ((v : ℤ) * (u : ℤ)) := by nlinarith
        exact hcase3_sign (w : ℤ) (u : ℤ) (t : ℤ) rfl rfl rfl (by linarith) (by linarith)
    · by_cases hwu : w = u
      · exact hcase3_sign (-(w : ℤ)) (-(u : ℤ)) (t : ℤ) (by ring) (by ring) rfl
          (by linarith) (by rw [hwu]; linarith)
      · have : (w : ℤ) < (u : ℤ) := by exact_mod_cast lt_of_le_of_ne (le_trans hwv hvu) hwu
        have hvw_lt : 2 * ((v : ℤ) * (w : ℤ)) < 2 * ((v : ℤ) * (u : ℤ)) := by nlinarith
        exact hcase3_sign (-(w : ℤ)) (-(u : ℤ)) (-(t : ℤ)) (by ring) (by ring) (by ring)
          (by linarith) (by linarith)

private lemma two_and_six_mul_prime_sq_isSumNonzeroSquares_four {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) :
    (2 * p ^ 2).IsSumNonzeroSquares 4 ∧ (6 * p ^ 2).IsSumNonzeroSquares 4 := by
  obtain ⟨u, v, w, t, htw, hwv, hvu, huvwt⟩ := exists_sorted_four_squares_eq p
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    rw [(by omega : v = 0), (by omega : w = 0), (by omega : t = 0)] at huvwt
    have hp_eq : u ^ 2 = p := by simpa using huvwt
    rcases hp.eq_one_or_self_of_dvd u ⟨u, by rw [← hp_eq, sq]⟩ with hu1 | hup
    · rw [hu1] at hp_eq; exact hp.ne_one (by simpa using hp_eq.symm)
    · rw [hup] at hp_eq; have hp2 : 2 ≤ p := hp.two_le; nlinarith
  rcases eq_or_lt_of_le (Nat.zero_le t) with ht0 | ht_pos
  · subst ht0
    rcases eq_or_lt_of_le (Nat.zero_le w) with hw0 | hw_pos
    · subst hw0
      exact two_and_six_mul_prime_sq_case1 hp_odd hv_pos hvu (by simpa using huvwt)
    · exact two_and_six_mul_prime_sq_case2 hp_odd hw_pos hwv hvu (by simpa using huvwt)
  · exact two_and_six_mul_prime_sq_case3 hp_odd ht_pos htw hwv hvu huvwt

private lemma two_and_six_mul_sq_isSumNonzeroSquares_four_of_odd {c : ℕ}
    (hc_odd : Odd c) (hc3 : 3 ≤ c) :
    (2 * c ^ 2).IsSumNonzeroSquares 4 ∧ (6 * c ^ 2).IsSumNonzeroSquares 4 := by
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d, hd⟩ := Nat.minFac_dvd c
  have hd_pos : 0 < d := by by_contra hd0; rw [(by omega : d = 0), mul_zero] at hd; omega
  obtain ⟨h2p, h6p⟩ :=
    two_and_six_mul_prime_sq_isSumNonzeroSquares_four hp (hc_odd.of_dvd_nat (Nat.minFac_dvd c))
  constructor
  · have hmul := h2p.mul_sq (d := d) hd_pos
    rwa [show d ^ 2 * (2 * p ^ 2) = 2 * c ^ 2 by rw [hd]; ring] at hmul
  · have hmul := h6p.mul_sq (d := d) hd_pos
    rwa [show d ^ 2 * (6 * p ^ 2) = 6 * c ^ 2 by rw [hd]; ring] at hmul

/-- For every odd `c ≥ 3`, `2 * c ^ 2` is a sum of four nonzero squares. -/
theorem isSumNonzeroSquares_four_two_mul_sq_of_odd {c : ℕ} (hc_odd : Odd c) (hc3 : 3 ≤ c) :
    (2 * c ^ 2).IsSumNonzeroSquares 4 :=
  (two_and_six_mul_sq_isSumNonzeroSquares_four_of_odd hc_odd hc3).1

/-- For every odd `c ≥ 3`, `6 * c ^ 2` is a sum of four nonzero squares. -/
theorem isSumNonzeroSquares_four_six_mul_sq_of_odd {c : ℕ} (hc_odd : Odd c) (hc3 : 3 ≤ c) :
    (6 * c ^ 2).IsSumNonzeroSquares 4 :=
  (two_and_six_mul_sq_isSumNonzeroSquares_four_of_odd hc_odd hc3).2

/-! ### Dubouis's theorem for four nonzero squares -/

private lemma exists_four_pow_mul_not_four_dvd {n : ℕ} (hn : 0 < n) :
    ∃ r m : ℕ, 0 < m ∧ ¬ 4 ∣ m ∧ n = 4 ^ r * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      obtain ⟨r, m, hm_pos, hm4, hk_eq⟩ := ih k (by omega) (by omega)
      refine ⟨r + 1, m, hm_pos, hm4, ?_⟩
      rw [hk_eq, pow_succ']; ring
    · exact ⟨0, n, hn, h4, by simp⟩

private lemma isSumNonzeroSquares_four_of_four_mul_eight_add_three_add_sq {n k w : ℕ}
    (hw : 0 < w) (hn : n = 4 * (8 * k + 3) + w ^ 2) : n.IsSumNonzeroSquares 4 := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three k
  refine isSumNonzeroSquares_four_of_int (2 * x) (2 * y) (2 * z) (w : ℤ)
    (mul_ne_zero (by decide) (int_ne_zero_of_odd hx))
    (mul_ne_zero (by decide) (int_ne_zero_of_odd hy))
    (mul_ne_zero (by decide) (int_ne_zero_of_odd hz))
    (by exact_mod_cast hw.ne') ?_
  have hcast : (n : ℤ) = 4 * (8 * (k : ℤ) + 3) + (w : ℤ) ^ 2 := by exact_mod_cast hn
  linarith [hxyz, hcast, show (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 + (w : ℤ) ^ 2 =
    4 * (x ^ 2 + y ^ 2 + z ^ 2) + (w : ℤ) ^ 2 by ring]

private lemma isSumNonzeroSquares_four_of_four_mul_eight_add_six_add_sq {n k w : ℕ}
    (hw : 0 < w) (hn : n = 4 * (8 * k + 6) + w ^ 2) : n.IsSumNonzeroSquares 4 := by
  obtain ⟨x, y, z, hxyz⟩ :=
    (isSumThreeSquares_iff _).mp (isSumThreeSquares_of_mod_four_eq_two (m := 8 * k + 6) (by omega))
  have hpos : ∀ t u v : ℕ, t ^ 2 + u ^ 2 + v ^ 2 = 8 * k + 6 → 0 < t := by
    intro t u v htuv
    have hu8 := sq_emod_eight_mem u; have hv8 := sq_emod_eight_mem v
    by_contra ht0; rw [(by omega : t = 0)] at htuv; omega
  refine isSumNonzeroSquares_four_iff.mpr ⟨2 * x, 2 * y, 2 * z, w,
    by have := hpos x y z hxyz; omega, by have := hpos y x z (by linarith); omega,
    by have := hpos z x y (by linarith); omega, hw, ?_⟩
  linarith [hn, hxyz, show (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 + w ^ 2 =
    4 * (x ^ 2 + y ^ 2 + z ^ 2) + w ^ 2 by ring]

private lemma isSumNonzeroSquares_four_of_eight_add_three_add_sq {n k w : ℕ}
    (hw : 0 < w) (hn : n = 8 * k + 3 + w ^ 2) : n.IsSumNonzeroSquares 4 := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three k
  refine isSumNonzeroSquares_four_of_int x y z (w : ℤ)
    (int_ne_zero_of_odd hx) (int_ne_zero_of_odd hy) (int_ne_zero_of_odd hz)
    (by exact_mod_cast hw.ne') ?_
  have hcast : (n : ℤ) = 8 * (k : ℤ) + 3 + (w : ℤ) ^ 2 := by exact_mod_cast hn
  linarith [hxyz, hcast]

private lemma isSumNonzeroSquares_four_odd_case {n : ℕ} (hn_odd : Odd n)
    (hn_not : ¬ n.isDubouisFourExceptional) : n.IsSumNonzeroSquares 4 := by
  have hne : ∀ e ∈ ({1, 3, 5, 9, 11, 17, 29, 41} : Finset ℕ), n ≠ e :=
    fun e he h ↦ hn_not (Or.inl (h ▸ he))
  have h1 := hne 1 (by decide); have h3 := hne 3 (by decide); have h5 := hne 5 (by decide)
  have h9 := hne 9 (by decide); have h11 := hne 11 (by decide); have h17 := hne 17 (by decide)
  have h29 := hne 29 (by decide); have h41 := hne 41 (by decide)
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn_odd
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with hn8 | hn8 | hn8 | hn8
  · rcases (by omega : n % 32 = 1 ∨ n % 32 = 9 ∨ n % 32 = 17 ∨ n % 32 = 25) with
        hn32 | hn32 | hn32 | hn32
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_six_add_sq (w := 3) (k := (n - 33) / 32)
        (by decide) (by omega)
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_six_add_sq (w := 7) (k := (n - 73) / 32)
        (by decide) (by omega)
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_six_add_sq (w := 5) (k := (n - 49) / 32)
        (by decide) (by omega)
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_six_add_sq (w := 1) (k := (n - 25) / 32)
        (by decide) (by omega)
  · exact isSumNonzeroSquares_four_of_eight_add_three_add_sq (w := 4) (k := (n - 19) / 8)
      (by decide) (by omega)
  · rcases (by omega : n % 32 = 5 ∨ n % 32 = 13 ∨ n % 32 = 21 ∨ n % 32 = 29) with
        hn32 | hn32 | hn32 | hn32
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_three_add_sq
        (w := 5) (k := (n - 37) / 32) (by decide) (by omega)
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_three_add_sq
        (w := 1) (k := (n - 13) / 32) (by decide) (by omega)
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_three_add_sq
        (w := 3) (k := (n - 21) / 32) (by decide) (by omega)
    · exact isSumNonzeroSquares_four_of_four_mul_eight_add_three_add_sq
        (w := 7) (k := (n - 61) / 32) (by decide) (by omega)
  · exact isSumNonzeroSquares_four_of_eight_add_three_add_sq (w := 2) (k := (n - 7) / 8)
      (by decide) (by omega)

private lemma two_mul_isSumNonzeroSquares_four_of_sq_add_even_sq {m' a e b c : ℕ}
    (ha_odd : Odd a) (he_pos : 0 < e) (he_even : Even e) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hbc : b ≠ c) (hsum : a ^ 2 + e ^ 2 + b ^ 2 + c ^ 2 = m') :
    (2 * m').IsSumNonzeroSquares 4 := by
  have hae : (a : ℤ) - (e : ℤ) ≠ 0 := fun h ↦
    (Nat.not_odd_iff_even.mpr he_even) ((by omega : a = e) ▸ ha_odd)
  have hae_add : (a : ℤ) + (e : ℤ) ≠ 0 := by have := ha_odd.pos; omega
  refine isSumNonzeroSquares_four_of_int
    ((a : ℤ) + (e : ℤ)) ((a : ℤ) - (e : ℤ)) ((b : ℤ) + (c : ℤ)) ((b : ℤ) - (c : ℤ))
    hae_add hae (by omega) (by omega) ?_
  have h2 := two_mul_sum_four_squares_eq (a : ℤ) (e : ℤ) (b : ℤ) (c : ℤ)
  have hcast : (a : ℤ) ^ 2 + (e : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (m' : ℤ) := by
    exact_mod_cast hsum
  push_cast; linarith [h2, hcast]

private lemma two_mul_isSumNonzeroSquares_four_of_three_odd_sq_add {m' e : ℕ}
    (he_pos : 0 < e) (he_even : Even e)
    (hodd : ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 + e ^ 2 = m')
    (hneq : ¬ ∃ u : ℕ, 3 * u ^ 2 + e ^ 2 = m') :
    (2 * m').IsSumNonzeroSquares 4 := by
  obtain ⟨x, y, z, hx, hy, hz, hsum⟩ := hodd
  by_cases hyz : y = z
  · by_cases hxy : x = y
    · exact absurd ⟨x, by rw [← hsum, hxy, hyz]; ring⟩ hneq
    · exact two_mul_isSumNonzeroSquares_four_of_sq_add_even_sq
        hz he_pos he_even hx.pos hy.pos hxy (by linarith [hsum])
  · exact two_mul_isSumNonzeroSquares_four_of_sq_add_even_sq
      hx he_pos he_even hy.pos hz.pos hyz (by linarith [hsum])

private lemma exists_three_odd_sq_add_sq_eq {m' e : ℕ}
    (hm_eq : m' = 8 * ((m' - (e ^ 2 + 3)) / 8) + 3 + e ^ 2) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 + e ^ 2 = m' := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ :=
    exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three ((m' - (e ^ 2 + 3)) / 8)
  refine ⟨x.natAbs, y.natAbs, z.natAbs, odd_natAbs_of_odd hx, odd_natAbs_of_odd hy,
    odd_natAbs_of_odd hz, ?_⟩
  rw [← Int.natCast_inj]; push_cast; simp only [sq_abs]
  have hm_cast : (m' : ℤ) = 8 * (((m' - (e ^ 2 + 3)) / 8 : ℕ) : ℤ) + 3 + (e : ℤ) ^ 2 := by
    exact_mod_cast hm_eq
  linarith [hxyz, hm_cast]

private lemma exists_sorted_three_squares_eq {n : ℕ} (hn : n.IsSumThreeSquares) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨a, b, c, h⟩ := (isSumThreeSquares_iff n).mp hn
  obtain ⟨a₁, b₁, h1, _, hs1⟩ := swap2_sq a b
  obtain ⟨x, c₁, h2, ho2, hs2⟩ := swap2_sq a₁ c
  obtain ⟨y, z, h3, ho3, hs3⟩ := swap2_sq b₁ c₁
  exact ⟨x, y, z, h3, by omega, by linarith⟩

private lemma two_mul_isSumNonzeroSquares_four_of_three_sq {m' a b c : ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hab : a ≠ b)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = m') : (2 * m').IsSumNonzeroSquares 4 := by
  refine isSumNonzeroSquares_four_of_int
    ((a : ℤ) + (b : ℤ)) ((a : ℤ) - (b : ℤ)) (c : ℤ) (c : ℤ)
    (by omega) (by omega) (by omega) (by omega) ?_
  have h2 := two_mul_sum_four_squares_eq (a : ℤ) (b : ℤ) (c : ℤ) 0
  have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (m' : ℤ) := by exact_mod_cast hsum
  push_cast; linarith [h2, hcast, show ((c : ℤ) + 0) ^ 2 + ((c : ℤ) - 0) ^ 2 =
    (c : ℤ) ^ 2 + (c : ℤ) ^ 2 by ring]

private lemma odd_of_mul_sq_eq_odd {k x m : ℕ} (hm : Odd m) (h : k * x ^ 2 = m) : Odd x := by
  by_contra hx
  obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hx
  exact (Nat.not_odd_iff_even.mpr ⟨2 * k * t ^ 2, by rw [← h]; ring⟩) hm

private lemma isSumNonzeroSquares_four_two_mul_odd_case {m' : ℕ}
    (hm'_odd : Odd m') (hne1 : m' ≠ 1) (hne3 : m' ≠ 3) (hne7 : m' ≠ 7) :
    (2 * m').IsSumNonzeroSquares 4 := by
  have hm'2 : m' % 2 = 1 := Nat.odd_iff.mp hm'_odd
  by_cases hm'7 : m' % 8 = 7
  · have hodd1 := exists_three_odd_sq_add_sq_eq (m' := m') (e := 2) (by omega)
    by_cases h3u : ∃ u : ℕ, 3 * u ^ 2 + 4 = m'
    · obtain ⟨u, hu⟩ := h3u
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ 5 ≤ u ∨ u = 4) with
          rfl | rfl | rfl | rfl | hu5 | rfl
      · omega
      · omega
      · omega
      · rw [(by omega : m' = 31)]
        exact isSumNonzeroSquares_four_iff.mpr
          ⟨6, 4, 3, 1, by decide, by decide, by decide, by decide, by decide⟩
      · have hm'79 : 79 ≤ m' := by nlinarith
        have hodd2 := exists_three_odd_sq_add_sq_eq (m' := m') (e := 6) (by omega)
        exact two_mul_isSumNonzeroSquares_four_of_three_odd_sq_add
          (e := 6) (by decide) (by decide) hodd2 (fun ⟨v, hv⟩ ↦ by omega)
      · omega
    · exact two_mul_isSumNonzeroSquares_four_of_three_odd_sq_add
        (e := 2) (by decide) (by decide) hodd1 h3u
  · have hnot_ex : ¬ m'.IsThreeSquareExceptional := by
      rw [isThreeSquareExceptional_iff_mod_eight_eq_seven (by omega)]
      exact hm'7
    obtain ⟨x, y, z, hzy, hyx, hxyz⟩ :=
      exists_sorted_three_squares_eq (isSumThreeSquares_of_not_isThreeSquareExceptional hnot_ex)
    rcases eq_or_lt_of_le (Nat.zero_le z) with hz0 | hz_pos
    · subst hz0
      rcases eq_or_lt_of_le (Nat.zero_le y) with hy0 | hy_pos
      · subst hy0
        have hx_sq : x ^ 2 = m' := by simpa using hxyz
        have hx_odd := odd_of_mul_sq_eq_odd (k := 1) hm'_odd (by simpa using hx_sq)
        have hx3 : 3 ≤ x := by
          have := Nat.odd_iff.mp hx_odd; by_contra hlt; rw [(by omega : x = 1)] at hx_sq; omega
        rw [← hx_sq]
        exact isSumNonzeroSquares_four_two_mul_sq_of_odd hx_odd hx3
      · refine isSumNonzeroSquares_four_iff.mpr
          ⟨x, x, y, y, by omega, by omega, hy_pos, hy_pos, ?_⟩
        linarith [hxyz]
    · have hy_pos : 0 < y := lt_of_lt_of_le hz_pos hzy
      have hx_pos : 0 < x := lt_of_lt_of_le hy_pos hyx
      by_cases hxy : x = y
      · by_cases hyz : y = z
        · have hz_sq : 3 * z ^ 2 = m' := by rw [← hxyz, hxy, hyz]; ring
          have hz_odd := odd_of_mul_sq_eq_odd hm'_odd hz_sq
          have hz3 : 3 ≤ z := by
            have := Nat.odd_iff.mp hz_odd; by_contra hlt; rw [(by omega : z = 1)] at hz_sq; omega
          rw [← hz_sq, show 2 * (3 * z ^ 2) = 6 * z ^ 2 by ring]
          exact isSumNonzeroSquares_four_six_mul_sq_of_odd hz_odd hz3
        · exact two_mul_isSumNonzeroSquares_four_of_three_sq
            hy_pos hz_pos hx_pos hyz (by linarith [hxyz])
      · exact two_mul_isSumNonzeroSquares_four_of_three_sq hx_pos hy_pos hz_pos hxy hxyz

/-- Every positive natural number outside the four-nonzero-square exceptional set is a sum of four
nonzero squares. -/
theorem isSumNonzeroSquares_four_of_not_isDubouisFourExceptional {n : ℕ} (hn_pos : 0 < n)
    (hn_not : ¬ n.isDubouisFourExceptional) : n.IsSumNonzeroSquares 4 := by
  obtain ⟨r, m, hm_pos, hm4, rfl⟩ := exists_four_pow_mul_not_four_dvd hn_pos
  rcases (by omega : (m % 4 = 1 ∨ m % 4 = 3) ∨ m % 4 = 2) with hm_odd_rem | hm2
  · have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using isSumNonzeroSquares_four_odd_case hm_odd (by simpa using hn_not)
    · exact isSumNonzeroSquares_four_four_pow_mul_of_odd hm_odd hr
  · rw [mul_comm (4 ^ r) m, four_pow_mul_isSumNonzeroSquares_four_iff hm2]
    have hnot_ex : ¬ (m * 4 ^ r).isDubouisFourExceptional := by rwa [mul_comm]
    rw [mod_four_eq_two_mul_four_pow_isDubouisFourExceptional_iff hm2 r] at hnot_ex
    let m' := m / 2
    have hm_eq : m = 2 * m' := by omega
    have hm'_odd : Odd m' := Nat.odd_iff.mpr (by omega)
    rw [hm_eq]
    exact isSumNonzeroSquares_four_two_mul_odd_case hm'_odd
      (fun h ↦ hnot_ex (Or.inl (by omega)))
      (fun h ↦ hnot_ex (Or.inr (Or.inl (by omega))))
      (fun h ↦ hnot_ex (Or.inr (Or.inr (by omega))))

/-- **Dubouis's theorem for four nonzero squares**: a positive natural number `n` is a sum of four
nonzero squares if and only if `n` does not belong to `Nat.isDubouisFourExceptional`. -/
theorem isSumNonzeroSquares_four_iff_not_isDubouisFourExceptional {n : ℕ} (hn : 0 < n) :
    n.IsSumNonzeroSquares 4 ↔ ¬ n.isDubouisFourExceptional :=
  ⟨fun h hex ↦ not_isSumNonzeroSquares_four_of_isDubouisFourExceptional hex h,
    isSumNonzeroSquares_four_of_not_isDubouisFourExceptional hn⟩

/-- Set form of Dubouis's theorem for four nonzero squares:
`sumNonzeroSquaresSet 4 = {n | 0 < n ∧ ¬ n.isDubouisFourExceptional}`. -/
theorem sumNonzeroSquaresSet_four :
    sumNonzeroSquaresSet 4 = {n : ℕ | 0 < n ∧ ¬ n.isDubouisFourExceptional} := by
  ext n; rw [mem_sumNonzeroSquaresSet]
  exact ⟨fun h ↦ ⟨h.pos (by decide),
      (isSumNonzeroSquares_four_iff_not_isDubouisFourExceptional (h.pos (by decide))).mp h⟩,
    fun ⟨hn, hex⟩ ↦ (isSumNonzeroSquares_four_iff_not_isDubouisFourExceptional hn).mpr hex⟩

/-- `41` is not a sum of four nonzero squares (largest odd exception in Dubouis's theorem for
`m = 4`). -/
theorem not_isSumNonzeroSquares_fortyOne_four : ¬ Nat.IsSumNonzeroSquares 41 4 :=
  not_isSumNonzeroSquares_four_of_isDubouisFourExceptional isDubouisFourExceptional_fortyOne

/-- For every `r : ℕ`, `2 * 4 ^ r` is not a sum of four nonzero squares. -/
theorem not_isSumNonzeroSquares_two_mul_four_pow_four (r : ℕ) :
    ¬ Nat.IsSumNonzeroSquares (2 * 4 ^ r) 4 :=
  not_isSumNonzeroSquares_four_of_isDubouisFourExceptional
    (isDubouisFourExceptional_two_mul_four_pow r)

/-- `43 = 5 ^ 2 + 4 ^ 2 + 1 ^ 2 + 1 ^ 2` is a sum of four nonzero squares. -/
theorem isSumNonzeroSquares_fortyThree_four : Nat.IsSumNonzeroSquares 43 4 :=
  isSumNonzeroSquares_four_iff.mpr
    ⟨5, 4, 1, 1, by decide, by decide, by decide, by decide, by decide⟩

/-- `42 = 6 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2` is a sum of four nonzero squares. -/
theorem isSumNonzeroSquares_fortyTwo_four : Nat.IsSumNonzeroSquares 42 4 :=
  isSumNonzeroSquares_four_iff.mpr
    ⟨6, 2, 1, 1, by decide, by decide, by decide, by decide, by decide⟩

end Nat
