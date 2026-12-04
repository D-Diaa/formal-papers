module

public import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Defs

import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Reduction
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Dickson's Exceptional Sets for Diagonal Ternary Quadratic Forms

This module determines the exact exceptional sets for the five positive-definite diagonal ternary
quadratic forms $x^2 + y^2 + z^2$, $x^2 + y^2 + 2z^2$, $x^2 + 2y^2 + 3z^2$, $x^2 + 3y^2 + 3z^2$,
and $x^2 + y^2 + 3z^2$, together with odd-tail parity refinements used in polygonal-number
decompositions. The $(1, 1, 1)$, $(1, 1, 2)$, and $(1, 2, 3)$ cases follow from the Gauss–Legendre
three-square theorem (`PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre`), while
the $(1, 1, 3)$ and $(1, 3, 3)$ cases combine bordered determinant-$3$ matrices, Dirichlet primes
in arithmetic progressions, Jacobi reciprocity, and Hermite's determinant-$3$ reduction
(`PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Reduction`).

## Main declarations

- `Nat.diagTernaryExceptionalSet_one_one_one`:
  $E(x^2 + y^2 + z^2) = \{4^k(8l + 7) \mid k, l \in \mathbb{N}\}$.
- `Nat.exists_odd_sq_add_two_mul_sq_add_six_mul_sq_eq_twenty_four_mul_add_nine`:
  representation of $24n + 9$ as $u^2 + 2v^2 + 6w^2$ with $u, v, w$ odd.
- `Nat.isDiagTernaryRepr_one_one_two_iff`, `Nat.isDiagTernaryRepr_one_two_three_iff`,
  `Nat.isDiagTernaryRepr_one_two_three_iff_six_mul`, `Nat.diagTernaryExceptionalSet_one_one_two`,
  `Nat.diagTernaryExceptionalSet_one_two_three`:
  reduction of $(1, 1, 2)$ and $(1, 2, 3)$ to three squares and their exact exceptional sets.
- `Nat.four_mul_isDiagTernaryRepr_one_one_three_iff`,
  `Nat.isDiagTernaryRepr_one_three_three_iff_three_mul`,
  `Nat.isDiagTernaryRepr_one_one_three_iff_three_mul`,
  `Nat.diagTernaryExceptionalSet_one_three_three`, `Nat.diagTernaryExceptionalSet_one_one_three`,
  `Nat.exists_odd_sq_add_sq_add_three_mul_sq_eq_four_mul`,
  `Nat.exists_odd_sq_add_sq_add_three_mul_sq_eq_twenty_four_mul_add_eight`:
  $4$-adic and $3$-adic reductions, Dickson's exceptional sets for $(1, 3, 3)$ and $(1, 1, 3)$,
  and odd-tail parity refinements for $x^2 + y^2 + 3z^2$.
-/

@[expose] public section

open scoped Matrix

section DicksonExceptionalSets

namespace Int

private lemma sq_emod_three_and_zero_iff (x : ℤ) :
    (x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1) ∧ (x ^ 2 % 3 = 0 → x % 3 = 0) := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  interval_cases x % 3 <;> decide

private lemma sq_emod_three_eq_zero_or_one_int (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 :=
  (sq_emod_three_and_zero_iff x).1

private lemma emod_three_eq_zero_of_sq_emod_three_eq_zero {x : ℤ} (hx : x ^ 2 % 3 = 0) :
    x % 3 = 0 := (sq_emod_three_and_zero_iff x).2 hx

private lemma exists_sign_emod_four {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) (r : ℤ)
    (hr : r = 0 ∨ r = 2) :
    ∃ y' : ℤ, (y' = y ∨ y' = -y) ∧ y' ^ 2 = y ^ 2 ∧ y' % 2 = 1 ∧
      (x - y') % 4 = r ∧ (x + 3 * y') % 4 = r ∧ (x + y') % 4 = (2 - r) % 4 := by
  by_cases h : (x - y) % 4 = r
  · exact ⟨y, Or.inl rfl, rfl, hy, h, by omega, by omega⟩
  · refine ⟨-y, Or.inr rfl, by ring, by omega, ?_, ?_, ?_⟩ <;> rcases hr with rfl | rfl <;> omega

private lemma exists_eq_or_eq_neg_sub_emod_three {u b : ℤ} (h : (u ^ 2 + 2 * b ^ 2) % 3 = 0) :
    ∃ b' : ℤ, b' ^ 2 = b ^ 2 ∧ (u - b') % 3 = 0 ∧ (u + 2 * b') % 3 = 0 := by
  by_cases h0 : (u - b) % 3 = 0
  · exact ⟨b, rfl, h0, by omega⟩
  · refine ⟨-b, by ring, ?_, ?_⟩
    all_goals
      have hm : (u % 3 * (u % 3) + 2 * (b % 3 * (b % 3))) % 3 = 0 := by
        simpa [sq, Int.add_emod, Int.mul_emod] using h
      have := Int.emod_nonneg u (by decide : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 3)
      have := Int.emod_nonneg b (by decide : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 3)
      interval_cases hu : u % 3 <;> interval_cases hb : b % 3 <;> omega

end Int

namespace Nat

/-- The exceptional set of $x^2 + y^2 + z^2$ is $\{4^k(8l + 7) \mid k, l \in \mathbb{N}\}$. -/
theorem diagTernaryExceptionalSet_one_one_one :
    diagTernaryExceptionalSet 1 1 1 = {n : ℕ | ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)} := by
  ext n
  rw [mem_diagTernaryExceptionalSet_iff, Set.mem_ofPred_eq, ← isThreeSquareExceptional_iff,
    isDiagTernaryRepr_one_one_one_iff, isSumThreeSquares_iff_not_isThreeSquareExceptional, not_not]

/-- For every $n \in \mathbb{N}$, there exist odd integers $u, v, w \in \mathbb{Z}$ such that
$u^2 + 2v^2 + 6w^2 = 24n + 9$. -/
theorem exists_odd_sq_add_two_mul_sq_add_six_mul_sq_eq_twenty_four_mul_add_nine (n : ℕ) :
    ∃ u v w : ℤ, Odd u ∧ Odd v ∧ Odd w ∧ u ^ 2 + 2 * v ^ 2 + 6 * w ^ 2 = 24 * (n : ℤ) + 9 := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three n
  obtain ⟨u, v, w, hu, hv, hw, huvw⟩ :=
    Int.exists_odd_sq_add_two_mul_sq_add_six_mul_sq_of_odd hx hy hz
  exact ⟨u, v, w, hu, hv, hw, by linarith only [hxyz, huvw]⟩

/-- A natural number $m$ is represented by $x^2 + y^2 + 2z^2$ if and only if $2m$ is a sum of
three squares. -/
theorem isDiagTernaryRepr_one_one_two_iff (m : ℕ) :
    IsDiagTernaryRepr 1 1 2 m ↔ (2 * m).IsSumThreeSquares := by
  rw [isDiagTernaryRepr_iff, isSumThreeSquares_iff_int]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨x + y, x - y, 2 * z, ?_⟩, fun ⟨a, b, c, habc_raw⟩ ↦ ?_⟩
  · push_cast at h ⊢; linarith [h, show (x + y) ^ 2 + (x - y) ^ 2 + (2 * z) ^ 2 =
      2 * (x ^ 2 + y ^ 2 + 2 * z ^ 2) by ring]
  · have habc : a ^ 2 + b ^ 2 + c ^ 2 = 2 * (m : ℤ) := by push_cast at habc_raw; linarith
    have ha4 := Int.sq_emod_four a
    have hb4 := Int.sq_emod_four b
    have hc4 := Int.sq_emod_four c
    suffices hpair : ∃ u v w : ℤ, u % 2 = v % 2 ∧ w % 2 = 0 ∧ u ^ 2 + v ^ 2 + w ^ 2 = 2 * (m : ℤ) by
      obtain ⟨u, v, w, huv, hw, huvw⟩ := hpair
      obtain ⟨z, rfl⟩ := Int.dvd_of_emod_eq_zero hw
      refine ⟨(u + v) / 2, (u - v) / 2, z, ?_⟩
      have hux : 2 * ((u + v) / 2) = u + v := by omega
      have huy : 2 * ((u - v) / 2) = u - v := by omega
      have hid : 4 * (((u + v) / 2) ^ 2 + ((u - v) / 2) ^ 2 + 2 * z ^ 2) =
          (2 * ((u + v) / 2)) ^ 2 + (2 * ((u - v) / 2)) ^ 2 + 2 * (2 * z) ^ 2 := by ring
      rw [hux, huy, show (u + v) ^ 2 + (u - v) ^ 2 + 2 * (2 * z) ^ 2 =
        2 * (u ^ 2 + v ^ 2 + (2 * z) ^ 2) by ring, huvw] at hid
      push_cast; linarith only [hid]
    rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
    · exact ⟨a, b, c, by omega, by omega, habc⟩
    · exact ⟨b, c, a, by omega, by omega, by linarith⟩
    · exact ⟨a, c, b, by omega, by omega, by linarith⟩
    · exact ⟨a, b, c, by omega, by omega, habc⟩

/-- A natural number $n$ is represented by $x^2 + 2y^2 + 3z^2$ if and only if $3n$ is represented
by $x^2 + y^2 + 2z^2$. -/
theorem isDiagTernaryRepr_one_two_three_iff (n : ℕ) :
    IsDiagTernaryRepr 1 2 3 n ↔ IsDiagTernaryRepr 1 1 2 (3 * n) := by
  rw [isDiagTernaryRepr_iff, isDiagTernaryRepr_iff]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨x + 2 * y, 3 * z, x - y, ?_⟩, fun ⟨a, c, b, h⟩ ↦ ?_⟩
  · push_cast at h ⊢
    linarith [h, three_mul_sq_add_two_mul_sq x y,
      show (x + 2 * y) ^ 2 + (3 * z) ^ 2 + 2 * (x - y) ^ 2 =
        ((x + 2 * y) ^ 2 + 2 * (x - y) ^ 2) + 9 * z ^ 2 by ring]
  · push_cast at h
    have hacb : a ^ 2 + c ^ 2 + 2 * b ^ 2 = 3 * (n : ℤ) := by linarith
    have ha3 := Int.sq_emod_three_eq_zero_or_one_int a
    have hc3 := Int.sq_emod_three_eq_zero_or_one_int c
    have hb3 := Int.sq_emod_three_eq_zero_or_one_int b
    suffices hswap : ∃ u w : ℤ, w % 3 = 0 ∧ u ^ 2 + 2 * b ^ 2 + w ^ 2 = 3 * (n : ℤ) by
      obtain ⟨u, w, hw3, huwb⟩ := hswap
      obtain ⟨z, rfl⟩ := Int.dvd_of_emod_eq_zero hw3
      have hub3 : (u ^ 2 + 2 * b ^ 2) % 3 = 0 := by
        have : (3 * z) ^ 2 = 9 * z ^ 2 := by ring
        omega
      obtain ⟨b'', hb''_sq, hdiff3, hsum3⟩ := Int.exists_eq_or_eq_neg_sub_emod_three hub3
      obtain ⟨x, hx⟩ := Int.dvd_of_emod_eq_zero hsum3
      obtain ⟨y, hy⟩ := Int.dvd_of_emod_eq_zero hdiff3
      refine ⟨x, -y, z, ?_⟩
      push_cast
      have hid := three_mul_sq_add_two_mul_sq u b''
      rw [hx, hy, hb''_sq] at hid
      linarith [huwb, hid, show (3 * x) ^ 2 + 2 * (3 * y) ^ 2 = 9 * (x ^ 2 + 2 * y ^ 2) by ring,
        show (3 * z) ^ 2 = 9 * z ^ 2 by ring, show (-y) ^ 2 = y ^ 2 by ring]
    rcases hc3 with hc0 | hc1
    · exact ⟨a, c, Int.emod_three_eq_zero_of_sq_emod_three_eq_zero hc0, by linarith⟩
    · exact ⟨c, a, Int.emod_three_eq_zero_of_sq_emod_three_eq_zero (by omega), by linarith⟩

/-- A natural number $n$ is represented by $x^2 + 2y^2 + 3z^2$ if and only if $6n$ is a sum of
three squares. -/
theorem isDiagTernaryRepr_one_two_three_iff_six_mul (n : ℕ) :
    IsDiagTernaryRepr 1 2 3 n ↔ (6 * n).IsSumThreeSquares := by
  rw [isDiagTernaryRepr_one_two_three_iff, isDiagTernaryRepr_one_one_two_iff,
    show 2 * (3 * n) = 6 * n by ring]

/-- Dickson's exceptional set for $x^2 + y^2 + 2z^2$:
$E(x^2 + y^2 + 2z^2) = \{4^k(16l + 14) \mid k, l \in \mathbb{N}\}$. -/
theorem diagTernaryExceptionalSet_one_one_two :
    diagTernaryExceptionalSet 1 1 2 = {m : ℕ | ∃ k l : ℕ, m = 4 ^ k * (16 * l + 14)} := by
  ext m
  rw [mem_diagTernaryExceptionalSet_iff, Set.mem_ofPred_eq, isDiagTernaryRepr_one_one_two_iff,
    isSumThreeSquares_iff_not_isThreeSquareExceptional, not_not, isThreeSquareExceptional_iff]
  refine ⟨fun ⟨j, l, hj⟩ ↦ ?_, fun ⟨k, l, hm⟩ ↦ ⟨k + 1, l, by rw [hm, pow_succ']; ring⟩⟩
  rcases j with _ | k
  · omega
  · exact ⟨k, l, Nat.mul_left_cancel (by decide : 0 < 2) (by rw [pow_succ'] at hj; linarith)⟩

/-- Dickson's exceptional set for $x^2 + 2y^2 + 3z^2$:
$E(x^2 + 2y^2 + 3z^2) = \{4^k(16l + 10) \mid k, l \in \mathbb{N}\}$. -/
theorem diagTernaryExceptionalSet_one_two_three :
    diagTernaryExceptionalSet 1 2 3 = {n : ℕ | ∃ k l : ℕ, n = 4 ^ k * (16 * l + 10)} := by
  ext n
  rw [mem_diagTernaryExceptionalSet_iff, Set.mem_ofPred_eq, isDiagTernaryRepr_one_two_three_iff,
    ← mem_diagTernaryExceptionalSet_iff, diagTernaryExceptionalSet_one_one_two, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, l, hk⟩ ↦ ?_, fun ⟨k, l, hn⟩ ↦ ⟨k, 3 * l + 1, by rw [hn]; ring⟩⟩
  have h4k_mod : 4 ^ k % 3 = 1 := by
    clear hk; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hmul_mod : (4 ^ k * (16 * l + 14)) % 3 = 0 := by omega
  rw [Nat.mul_mod, h4k_mod, one_mul, Nat.mod_mod] at hmul_mod
  have hl_eq : l = 3 * (l / 3) + 1 := by omega
  refine ⟨k, l / 3, Nat.mul_left_cancel (by decide : 0 < 3) (hk.trans ?_)⟩
  conv_lhs => rw [hl_eq]
  ring

/-- For $m \in \mathbb{N}$, $4m$ is represented by $x^2 + y^2 + 3z^2$ if and only if $m$ is. -/
theorem four_mul_isDiagTernaryRepr_one_one_three_iff (m : ℕ) :
    IsDiagTernaryRepr 1 1 3 (4 * m) ↔ IsDiagTernaryRepr 1 1 3 m := by
  refine ⟨?_, fun h ↦ by simpa using h.sq_mul 2⟩
  rw [isDiagTernaryRepr_iff, isDiagTernaryRepr_iff]
  rintro ⟨x, y, z, h⟩
  have hxyz : x ^ 2 + y ^ 2 + 3 * z ^ 2 = 4 * (m : ℤ) := by push_cast at h; linarith
  have hx4 := Int.sq_emod_four x
  have hy4 := Int.sq_emod_four y
  have hz4 := Int.sq_emod_four z
  rcases Int.emod_two_eq_zero_or_one z with hz0 | hz1
  · obtain ⟨x', rfl⟩ := Int.dvd_of_emod_eq_zero (by omega : x % 2 = 0)
    obtain ⟨y', rfl⟩ := Int.dvd_of_emod_eq_zero (by omega : y % 2 = 0)
    obtain ⟨z', rfl⟩ := Int.dvd_of_emod_eq_zero hz0
    refine ⟨x', y', z', ?_⟩
    push_cast
    linarith [hxyz, show (2 * x') ^ 2 + (2 * y') ^ 2 + 3 * (2 * z') ^ 2 =
      4 * (x' ^ 2 + y' ^ 2 + 3 * z' ^ 2) by ring]
  · suffices hswap : ∃ s t : ℤ, s % 2 = 1 ∧ t % 2 = 0 ∧
        s ^ 2 + t ^ 2 + 3 * z ^ 2 = 4 * (m : ℤ) by
      obtain ⟨s, t, hs1, ht2, hst⟩ := hswap
      obtain ⟨t', rfl⟩ := Int.dvd_of_emod_eq_zero ht2
      obtain ⟨z', _, hz'_sq, _, hdiff4, hsum4, _⟩ := Int.exists_sign_emod_four
        hs1 hz1 0 (Or.inl rfl)
      obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hsum4
      obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero hdiff4
      refine ⟨u, t', v, ?_⟩
      push_cast
      have hid := four_mul_sq_add_three_mul_sq_eq_add s z'
      rw [hu, hv, hz'_sq] at hid
      linarith [hst, hid, show (4 * u) ^ 2 + 3 * (4 * v) ^ 2 = 16 * (u ^ 2 + 3 * v ^ 2) by ring,
        show (2 * t') ^ 2 = 4 * t' ^ 2 by ring]
    rcases (by omega : (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1)) with
      ⟨hx1, hy0⟩ | ⟨hx0, hy1⟩
    · exact ⟨x, y, hx1, hy0, hxyz⟩
    · exact ⟨y, x, hy1, hx0, by linarith⟩

/-- A natural number $m$ is represented by $x^2 + 3y^2 + 3z^2$ if and only if $3m$ is represented
by $x^2 + y^2 + 3z^2$. -/
theorem isDiagTernaryRepr_one_three_three_iff_three_mul (m : ℕ) :
    IsDiagTernaryRepr 1 3 3 m ↔ IsDiagTernaryRepr 1 1 3 (3 * m) := by
  rw [isDiagTernaryRepr_iff, isDiagTernaryRepr_iff]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨3 * y, 3 * z, x, ?_⟩, fun ⟨a, b, c, h⟩ ↦ ?_⟩
  · push_cast at h ⊢
    linarith [h, show (3 * y) ^ 2 + (3 * z) ^ 2 + 3 * x ^ 2 =
      3 * (x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2) by ring]
  · have habc : a ^ 2 + b ^ 2 + 3 * c ^ 2 = 3 * (m : ℤ) := by push_cast at h; linarith
    have ha3 := Int.sq_emod_three_eq_zero_or_one_int a
    have hb3 := Int.sq_emod_three_eq_zero_or_one_int b
    obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_three_eq_zero_of_sq_emod_three_eq_zero (by omega : a ^ 2 % 3 = 0))
    obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_three_eq_zero_of_sq_emod_three_eq_zero (by omega : b ^ 2 % 3 = 0))
    refine ⟨c, a', b', ?_⟩
    push_cast
    linarith [habc, show (3 * a') ^ 2 + (3 * b') ^ 2 + 3 * c ^ 2 =
      3 * (c ^ 2 + 3 * a' ^ 2 + 3 * b' ^ 2) by ring]

/-- A natural number $m$ is represented by $x^2 + y^2 + 3z^2$ if and only if $3m$ is represented
by $x^2 + 3y^2 + 3z^2$. -/
theorem isDiagTernaryRepr_one_one_three_iff_three_mul (m : ℕ) :
    IsDiagTernaryRepr 1 1 3 m ↔ IsDiagTernaryRepr 1 3 3 (3 * m) := by
  rw [isDiagTernaryRepr_iff, isDiagTernaryRepr_iff]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨3 * z, x, y, ?_⟩, fun ⟨a, b, c, h⟩ ↦ ?_⟩
  · push_cast at h ⊢
    linarith [h, show (3 * z) ^ 2 + 3 * x ^ 2 + 3 * y ^ 2 =
      3 * (x ^ 2 + y ^ 2 + 3 * z ^ 2) by ring]
  · have habc : a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = 3 * (m : ℤ) := by push_cast at h; linarith
    have ha3 := Int.sq_emod_three_eq_zero_or_one_int a
    obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_three_eq_zero_of_sq_emod_three_eq_zero (by omega : a ^ 2 % 3 = 0))
    refine ⟨b, c, a', ?_⟩
    push_cast
    linarith [habc, show (3 * a') ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 =
      3 * (b ^ 2 + c ^ 2 + 3 * a' ^ 2) by ring]

private lemma adjugate_ternaryBordered_two_two (m a b c : ℤ) :
    (Matrix.ternaryBordered m a b c).adjugate 2 2 = a * b - c ^ 2 := by
  rw [Matrix.adjugate_fin_three]
  simp only [Fin.isValue, Matrix.ternaryBordered_one_one, Matrix.ternaryBordered_two_two,
    Matrix.ternaryBordered_one_two, Matrix.ternaryBordered_two_one, mul_one,
    Matrix.ternaryBordered_zero_one, Matrix.ternaryBordered_zero_two, add_zero, zero_mul, sub_zero,
    Matrix.ternaryBordered_one_zero, Matrix.ternaryBordered_two_zero, mul_zero,
    Matrix.ternaryBordered_zero_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, sub_right_inj]
  ring

private lemma adjugate_diagonal_one_one_three :
    (Matrix.diagonal ![1, 1, (3 : ℤ)]).adjugate = Matrix.diagonal ![3, 3, (1 : ℤ)] := by
  ext i j; rw [Matrix.adjugate_fin_three]; fin_cases i <;> fin_cases j <;> simp

private lemma dotProduct_mulVec_ternaryBordered_pos_of_det_eq_three {m a b c : ℤ}
    (ha : 0 < a) (hq : 0 < a * b - c ^ 2) (hdet : m * (a * b - c ^ 2) - a = 3)
    {v : Fin 3 → ℤ} (hv : v ≠ 0) :
    0 < dotProduct v ((Matrix.ternaryBordered m a b c).mulVec v) := by
  set q := a * b - c ^ 2
  have hid : a * q * dotProduct v ((Matrix.ternaryBordered m a b c).mulVec v) =
      q * (a * v 0 + c * v 1) ^ 2 + (q * v 1 + a * v 2) ^ 2 + 3 * a * v 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      Matrix.ternaryBordered_zero_zero, Matrix.ternaryBordered_zero_one,
      Matrix.ternaryBordered_zero_two, Matrix.ternaryBordered_one_zero,
      Matrix.ternaryBordered_one_one, Matrix.ternaryBordered_one_two,
      Matrix.ternaryBordered_two_zero, Matrix.ternaryBordered_two_one,
      Matrix.ternaryBordered_two_two]
    dsimp only [q]; linear_combination a * v 2 ^ 2 * hdet
  by_contra! hle
  have hnonpos : a * q * dotProduct v ((Matrix.ternaryBordered m a b c).mulVec v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hq).le hle
  rw [hid] at hnonpos
  have ht1 : 0 ≤ q * (a * v 0 + c * v 1) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  have ht2 : 0 ≤ (q * v 1 + a * v 2) ^ 2 := sq_nonneg _
  have hz0 : v 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 2)])
  rw [hz0] at hnonpos ht2
  have hy0 : v 1 = 0 := by
    have : q * v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 2)])
    nlinarith
  rw [hy0] at hnonpos
  have hx0 : v 0 = 0 := by
    have : a * v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a * v 0)])
    nlinarith
  exact hv (by ext i; fin_cases i <;> simp [hx0, hy0, hz0])

private lemma isDiagTernaryRepr_four_mul_and_one_three_three_of_bordered
    {k q : ℕ} {a b c : ℤ} (hq : 0 < q) (ha : 0 < a)
    (hq_eq : a * b - c ^ 2 = (q : ℤ)) (hdet : 4 * (k : ℤ) * (q : ℤ) - a = 3) :
    IsDiagTernaryRepr 1 1 3 (4 * k) ∧ IsDiagTernaryRepr 1 3 3 q := by
  set B := Matrix.ternaryBordered (4 * (k : ℤ)) a b c
  have hdet' : (4 * (k : ℤ)) * (a * b - c ^ 2) - a = 3 := hq_eq ▸ hdet
  have hB_det : B.det = 3 := by rw [Matrix.det_ternaryBordered, hdet']
  have hB_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (B.mulVec v) :=
    fun _ hv ↦ dotProduct_mulVec_ternaryBordered_pos_of_det_eq_three ha
      (by rw [hq_eq]; exact_mod_cast hq) hdet' hv
  have hB_prim : ∃ u : Fin 3 → ℤ, (¬ ∀ i : Fin 3, (2 : ℤ) ∣ u i) ∧
      (4 : ℤ) ∣ dotProduct u (B.mulVec u) := by
    refine ⟨![0, 0, 1], fun h ↦ by obtain ⟨t, ht⟩ := h 2; simp at ht; omega, ⟨(k : ℤ), ?_⟩⟩
    simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  obtain ⟨R, _, hR⟩ := Matrix.exists_transpose_mul_diagonal_one_one_three_mul_of_isSymm_det_eq_three
    (Matrix.isSymm_ternaryBordered (4 * (k : ℤ)) a b c) hB_pos hB_det hB_prim
  constructor
  · rw [isDiagTernaryRepr_iff]
    refine ⟨R 0 2, R 1 2, R 2 2, ?_⟩
    have h22 := congr_fun (congr_fun hR 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, Fin.reduceEq, Matrix.ternaryBordered_two_two] at h22
    push_cast
    linarith [h22, show (R 0 2 * 1 + R 1 2 * 0 + R 2 2 * 0) * R 0 2 +
      (R 0 2 * 0 + R 1 2 * 1 + R 2 2 * 0) * R 1 2 +
      (R 0 2 * 0 + R 1 2 * 0 + R 2 2 * 3) * R 2 2 =
      R 0 2 ^ 2 + R 1 2 ^ 2 + 3 * R 2 2 ^ 2 by ring]
  · rw [isDiagTernaryRepr_iff]
    have hadj : B.adjugate = R.adjugate * Matrix.diagonal ![3, 3, (1 : ℤ)] * R.adjugateᵀ := by
      calc B.adjugate = (Rᵀ * Matrix.diagonal ![1, 1, 3] * R).adjugate :=
            congr_arg Matrix.adjugate hR.symm
        _ = R.adjugate * ((Matrix.diagonal ![1, 1, 3]).adjugate * Rᵀ.adjugate) := by
            rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
        _ = R.adjugate * Matrix.diagonal ![3, 3, 1] * R.adjugateᵀ := by
            rw [adjugate_diagonal_one_one_three, Matrix.adjugate_transpose, Matrix.mul_assoc]
    refine ⟨R.adjugate 2 2, R.adjugate 2 0, R.adjugate 2 1, ?_⟩
    have h22 := congr_fun (congr_fun hadj 2) 2
    rw [adjugate_ternaryBordered_two_two, hq_eq] at h22
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, Fin.reduceEq] at h22
    push_cast
    linarith [h22, show (R.adjugate 2 0 * 3 + R.adjugate 2 1 * 0 + R.adjugate 2 2 * 0) *
      R.adjugate 2 0 + (R.adjugate 2 0 * 0 + R.adjugate 2 1 * 3 + R.adjugate 2 2 * 0) *
      R.adjugate 2 1 + (R.adjugate 2 0 * 0 + R.adjugate 2 1 * 0 + R.adjugate 2 2 * 1) *
      R.adjugate 2 2 =
      R.adjugate 2 2 ^ 2 + 3 * R.adjugate 2 0 ^ 2 + 3 * R.adjugate 2 1 ^ 2 by ring]

private lemma jacobiSym_neg_three_of_odd {k : ℕ} (hk : Odd k) :
    jacobiSym (-3 : ℤ) k = jacobiSym (k : ℤ) 3 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hk) with hk1 | hk3
  · rw [show (-3 : ℤ) = -(3 : ℤ) by rfl, jacobiSym.neg _ hk, ZMod.χ₄_nat_one_mod_four hk1,
      one_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) hk1]
  · rw [show (-3 : ℤ) = -(3 : ℤ) by rfl, jacobiSym.neg _ hk, ZMod.χ₄_nat_three_mod_four hk3,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) hk3]; ring

private lemma jacobiSym_three_right_of_mod_three_eq_one {k : ℕ} (hk : k % 3 = 1) :
    jacobiSym (k : ℤ) 3 = 1 := by
  rw [jacobiSym.mod_left' (show (k : ℤ) % (3 : ℕ) = (1 : ℤ) % (3 : ℕ) by omega),
    jacobiSym.one_left]

private lemma jacobiSym_three_right_of_mod_three_eq_two {k : ℕ} (hk : k % 3 = 2) :
    jacobiSym (k : ℤ) 3 = -1 := by
  rw [jacobiSym.mod_left' (show (k : ℤ) % (3 : ℕ) = (-1 : ℤ) % (3 : ℕ) by omega),
    jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four (by decide)]

private lemma jacobiSym_of_add_three_eq_four_mul {k q p : ℕ} (hp_odd : Odd p) (hp4 : p % 4 = 1)
    (hnot4 : ¬ 4 ∣ k) (hq : p + 3 = 4 * k * q) :
    jacobiSym (k : ℤ) p = jacobiSym (k : ℤ) 3 := by
  rcases Nat.even_or_odd k with ⟨k', rfl⟩ | hk_odd
  · rw [show k' + k' = 2 * k' by ring] at hnot4 hq ⊢
    have hk'_odd : Odd k' := (Nat.even_or_odd k').resolve_left fun ⟨s, hs⟩ ↦
      hnot4 ⟨s, by rw [hs]; ring⟩
    have hp8 : p % 8 = 5 := by
      have : p + 3 = 8 * (k' * q) := by linarith
      omega
    have h2p : jacobiSym 2 p = -1 := by
      rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]; simp [show p % 2 ≠ 0 by omega, hp8]
    have hp_mod : (p : ℤ) % (k' : ℤ) = (-3 : ℤ) % (k' : ℤ) := by
      have hk_int : (p : ℤ) + 3 = 4 * (2 * (k' : ℤ)) * (q : ℤ) := by exact_mod_cast hq
      rw [show (p : ℤ) = -3 + (k' : ℤ) * (8 * (q : ℤ)) by linarith, Int.add_mul_emod_self_left]
    have h23 : jacobiSym (2 : ℤ) 3 = -1 := jacobiSym_three_right_of_mod_three_eq_two rfl
    rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.mul_left 2, h2p, h23,
      jacobiSym.quadratic_reciprocity_one_mod_four' hk'_odd hp4,
      jacobiSym.mod_left' hp_mod, jacobiSym_neg_three_of_odd hk'_odd]
  · have hp_mod : (p : ℤ) % (k : ℤ) = (-3 : ℤ) % (k : ℤ) := by
      have hk_int : (p : ℤ) + 3 = 4 * (k : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [show (p : ℤ) = -3 + (k : ℤ) * (4 * (q : ℤ)) by linarith, Int.add_mul_emod_self_left]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hk_odd hp4,
      jacobiSym.mod_left' hp_mod, jacobiSym_neg_three_of_odd hk_odd]

private lemma exists_dvd_sq_add_of_jacobiSym_eq_one {q : ℤ} {p : ℕ} (hp : p.Prime)
    (hJ : jacobiSym (-q) p = 1) : ∃ b c : ℤ, (p : ℤ) * b - c ^ 2 = q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hdvd : (p : ℤ) ∣ (r.val : ℤ) ^ 2 + q := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]; simp
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, (r.val : ℤ), by linarith⟩

private lemma coprime_four_mul_sub_three {n : ℕ} (hn_pos : 0 < n) (hn3 : ¬ 3 ∣ n) :
    (4 * n - 3).Coprime n ∧ (4 * n - 3).Coprime (3 * n) := by
  have hn_mod : n % 3 ≠ 0 := fun h0 ↦ hn3 (Nat.dvd_of_mod_eq_zero h0)
  have hc3 : (4 * n - 3).Coprime 3 :=
    ((Nat.prime_three.coprime_iff_not_dvd).2 fun ⟨k, hk⟩ ↦ by omega).symm
  have hcn : (4 * n - 3).Coprime n := by
    have hd1 := Nat.gcd_dvd_left (4 * n - 3) n
    have hd4 : Nat.gcd (4 * n - 3) n ∣ 4 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 4
    have hd3 : Nat.gcd (4 * n - 3) n ∣ 3 :=
      (Nat.dvd_add_right hd1).mp (by rwa [show 4 * n - 3 + 3 = 4 * n by omega])
    have := Nat.le_of_dvd (by decide) hd3
    have := Nat.pos_of_dvd_of_pos hd3 (by decide)
    have := Nat.gcd_dvd_right (4 * n - 3) n
    rw [Nat.coprime_iff_gcd_eq_one]
    interval_cases g : Nat.gcd (4 * n - 3) n <;> simp_all
  exact ⟨hcn, hc3.mul_right hcn⟩

private lemma isDiagTernaryRepr_one_three_three_of_mod_three_eq_one {m₀ : ℕ}
    (hnot4 : ¬ 4 ∣ m₀) (hm3 : m₀ % 3 = 1) : IsDiagTernaryRepr 1 3 3 m₀ := by
  rcases eq_or_ne m₀ 1 with rfl | hm_ne
  · exact ⟨1, 0, 0, by norm_num⟩
  · have hr_cop : (4 * m₀ - 3).Coprime m₀ :=
      (coprime_four_mul_sub_three (by omega) (by omega)).1
    obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
      exists_prime_gt_and_emod_four_mul_eq (m := m₀) (r := 4 * m₀ - 3) (by omega) (by omega) hr_cop
    have hp_dvd : 4 * m₀ ∣ p + 3 := Nat.dvd_of_mod_eq_zero <| by
      rw [Nat.add_mod, hp_rem, show 4 * m₀ - 3 + 3 % (4 * m₀) = 4 * m₀ by
        rw [Nat.mod_eq_of_lt (by omega)]; omega, Nat.mod_self]
    obtain ⟨μ, hμ⟩ := hp_dvd
    have hdet : 4 * (μ : ℤ) * (m₀ : ℤ) - (p : ℤ) = 3 := by
      have : (p : ℤ) + 3 = 4 * (m₀ : ℤ) * (μ : ℤ) := by exact_mod_cast hμ
      linarith
    have hJm : jacobiSym (-(m₀ : ℤ)) p = 1 := by
      rw [jacobiSym.neg (m₀ : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
        jacobiSym_of_add_three_eq_four_mul hp_odd hp4 hnot4 hμ,
        jacobiSym_three_right_of_mod_three_eq_one hm3]
    obtain ⟨b, c, hbc⟩ := exists_dvd_sq_add_of_jacobiSym_eq_one hp hJm
    exact (isDiagTernaryRepr_four_mul_and_one_three_three_of_bordered (k := μ) (q := m₀)
      (by omega) (by exact_mod_cast hp.pos) hbc hdet).2

private lemma isDiagTernaryRepr_one_one_three_of_not_three_dvd {n : ℕ}
    (hnot4 : ¬ 4 ∣ n) (hn3 : ¬ 3 ∣ n) : IsDiagTernaryRepr 1 1 3 n := by
  have hr_cop : (4 * n - 3).Coprime (3 * n) := (coprime_four_mul_sub_three (by omega) hn3).2
  obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
    exists_prime_gt_and_emod_four_mul_eq (m := 3 * n) (r := 4 * n - 3) (by omega) (by omega) hr_cop
  have hp_dvd : 4 * n ∣ p + 3 := Nat.dvd_of_mod_eq_zero <| by
    have hdvd4n : 4 * n ∣ 4 * (3 * n) := ⟨3, by ring⟩
    have hp4n : p % (4 * n) = 4 * n - 3 := by
      rw [← Nat.mod_mod_of_dvd p hdvd4n, hp_rem, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mod, hp4n, show 4 * n - 3 + 3 % (4 * n) = 4 * n by
      rcases eq_or_ne n 1 with rfl | h1
      · decide
      · rw [Nat.mod_eq_of_lt (by omega)]; omega, Nat.mod_self]
  obtain ⟨q, hq⟩ := hp_dvd
  have hp3 : p % 3 = n % 3 := by
    have : p % 3 = (4 * n - 3) % 3 := by
      rw [← Nat.mod_mod_of_dvd p (⟨4 * n, by ring⟩ : 3 ∣ 4 * (3 * n)), hp_rem]
    omega
  have hdet : 4 * (n : ℤ) * (q : ℤ) - (p : ℤ) = 3 := by
    have : (p : ℤ) + 3 = 4 * (n : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  have hJq : jacobiSym (-(q : ℤ)) p = 1 := by
    rw [jacobiSym.neg (q : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
    have hmod_p : ((4 * (n : ℤ)) ^ 2 * (q : ℤ)) % (p : ℤ) = (4 * (3 * (n : ℤ))) % (p : ℤ) := by
      rw [show (4 * (n : ℤ)) ^ 2 * (q : ℤ) = 4 * (3 * (n : ℤ)) + (p : ℤ) * (4 * (n : ℤ)) by
        linear_combination 4 * (n : ℤ) * hdet, Int.add_mul_emod_self_left]
    have hJ_rhs : jacobiSym (4 * (3 * (n : ℤ))) p = 1 := by
      rw [show 4 * (3 * (n : ℤ)) = (2 : ℤ) ^ 2 * (3 * (n : ℤ)) by ring,
        jacobiSym.mul_left, jacobiSym.pow_left]
      have h2_sq : jacobiSym 2 p ^ 2 = 1 := by
        rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp only [show ¬ p % 2 = 0 by omega, ↓reduceIte]
        split_ifs <;> norm_num
      rw [h2_sq, one_mul, jacobiSym.mul_left, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four' (a := 3) (by decide) hp4,
        jacobiSym_of_add_three_eq_four_mul hp_odd hp4 hnot4 hq]
      rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hn1 | hn2
      · rw [jacobiSym_three_right_of_mod_three_eq_one (by omega),
          jacobiSym_three_right_of_mod_three_eq_one hn1]; norm_num
      · rw [jacobiSym_three_right_of_mod_three_eq_two (by omega),
          jacobiSym_three_right_of_mod_three_eq_two hn2]; norm_num
    have hJprod : jacobiSym (4 * (n : ℤ)) p ^ 2 * jacobiSym (q : ℤ) p = 1 := by
      rw [← jacobiSym.pow_left, ← jacobiSym.mul_left, jacobiSym.mod_left' hmod_p, hJ_rhs]
    have hJq_le : jacobiSym (q : ℤ) p ≤ 1 :=
      Int.le_of_dvd zero_lt_one ⟨jacobiSym (4 * (n : ℤ)) p ^ 2, by rw [mul_comm, hJprod]⟩
    nlinarith [sq_nonneg (jacobiSym (4 * (n : ℤ)) p)]
  obtain ⟨b, c, hbc⟩ := exists_dvd_sq_add_of_jacobiSym_eq_one hp hJq
  exact (four_mul_isDiagTernaryRepr_one_one_three_iff n).mp
    (isDiagTernaryRepr_four_mul_and_one_three_three_of_bordered (k := n) (q := q)
      (by rcases eq_or_ne q 0 with rfl | hq0 <;> omega) (by exact_mod_cast hp.pos) hbc hdet).1

private lemma not_isDiagTernaryRepr_one_three_three_of_mod_three_eq_two {m : ℕ}
    (hm3 : m % 3 = 2) : ¬ IsDiagTernaryRepr 1 3 3 m := by
  rw [isDiagTernaryRepr_iff]
  rintro ⟨x, y, z, h⟩
  have hx3 := Int.sq_emod_three_eq_zero_or_one_int x
  have : x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by push_cast at h; linarith
  omega

private lemma nine_mul_isDiagTernaryRepr_one_three_three_iff (m : ℕ) :
    IsDiagTernaryRepr 1 3 3 (9 * m) ↔ IsDiagTernaryRepr 1 3 3 m := by
  rw [show 9 * m = 3 * (3 * m) by ring, ← isDiagTernaryRepr_one_one_three_iff_three_mul,
    ← isDiagTernaryRepr_one_three_three_iff_three_mul]

private lemma not_isDiagTernaryRepr_one_three_three_nine_pow_mul (k l : ℕ) :
    ¬ IsDiagTernaryRepr 1 3 3 (9 ^ k * (3 * l + 2)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact not_isDiagTernaryRepr_one_three_three_of_mod_three_eq_two (by omega)
  | succ k ih => rwa [pow_succ', mul_assoc, nine_mul_isDiagTernaryRepr_one_three_three_iff]

private lemma isDiagTernaryRepr_one_three_three_of_forall_ne :
    ∀ m : ℕ, (∀ k l : ℕ, m ≠ 9 ^ k * (3 * l + 2)) → IsDiagTernaryRepr 1 3 3 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hne
    rcases eq_or_ne m 0 with rfl | hm0
    · exact isDiagTernaryRepr_zero 1 3 3
    · by_cases hm4 : 4 ∣ m
      · obtain ⟨m', rfl⟩ := hm4
        have hm'_ne : ∀ k l : ℕ, m' ≠ 9 ^ k * (3 * l + 2) := fun k l h_eq ↦
          hne k (4 * l + 2) (by rw [h_eq]; ring)
        simpa using (ih m' (by omega) hm'_ne).sq_mul 2
      · have hlt3 : m % 3 < 3 := Nat.mod_lt m (by decide)
        interval_cases h3 : m % 3
        · obtain ⟨m1, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
          by_cases hm1_3 : 3 ∣ m1
          · obtain ⟨m2, rfl⟩ := hm1_3
            have h9 : 3 * (3 * m2) = 9 * m2 := by ring
            rw [h9, nine_mul_isDiagTernaryRepr_one_three_three_iff]
            exact ih m2 (by omega) fun k l heq ↦
              hne (k + 1) l (by rw [h9, heq, pow_succ']; ring)
          · rw [← isDiagTernaryRepr_one_one_three_iff_three_mul]
            exact isDiagTernaryRepr_one_one_three_of_not_three_dvd (by omega) hm1_3
        · exact isDiagTernaryRepr_one_three_three_of_mod_three_eq_one hm4 h3
        · exact (hne 0 (m / 3) (by omega)).elim

/-- Dickson's exceptional set for $x^2 + 3y^2 + 3z^2$:
$E(x^2 + 3y^2 + 3z^2) = \{9^k(3l + 2) \mid k, l \in \mathbb{N}\}$. -/
theorem diagTernaryExceptionalSet_one_three_three :
    diagTernaryExceptionalSet 1 3 3 = {n : ℕ | ∃ k l : ℕ, n = 9 ^ k * (3 * l + 2)} := by
  ext n
  rw [mem_diagTernaryExceptionalSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hnot ↦ ?_,
    fun ⟨k, l, hn⟩ ↦ hn ▸ not_isDiagTernaryRepr_one_three_three_nine_pow_mul k l⟩
  by_contra! hne
  exact hnot (isDiagTernaryRepr_one_three_three_of_forall_ne n hne)

/-- Dickson's exceptional set for $x^2 + y^2 + 3z^2$:
$E(x^2 + y^2 + 3z^2) = \{9^k(9l + 6) \mid k, l \in \mathbb{N}\}$. -/
theorem diagTernaryExceptionalSet_one_one_three :
    diagTernaryExceptionalSet 1 1 3 = {n : ℕ | ∃ k l : ℕ, n = 9 ^ k * (9 * l + 6)} := by
  ext n
  rw [mem_diagTernaryExceptionalSet_iff, Set.mem_ofPred_eq,
    isDiagTernaryRepr_one_one_three_iff_three_mul, ← mem_diagTernaryExceptionalSet_iff,
    diagTernaryExceptionalSet_one_three_three, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, l, hj⟩ ↦ ?_, fun ⟨k, l, hn⟩ ↦ ⟨k + 1, l, by rw [hn, pow_succ']; ring⟩⟩
  rcases j with _ | k
  · omega
  · exact ⟨k, l, Nat.mul_left_cancel (by decide : 0 < 3) (by rw [pow_succ'] at hj; linarith)⟩

private lemma exists_odd_sq_add_sq_add_three_mul_sq_of_not_four_dvd {m : ℕ}
    (hnot4 : ¬ 4 ∣ m) (hrep : IsDiagTernaryRepr 1 1 3 m) :
    ∃ u v w : ℤ, Odd w ∧ u ^ 2 + v ^ 2 + 3 * w ^ 2 = 4 * (m : ℤ) := by
  rw [isDiagTernaryRepr_iff] at hrep
  obtain ⟨a, b, c, habc_raw⟩ := hrep
  have habc : a ^ 2 + b ^ 2 + 3 * c ^ 2 = (m : ℤ) := by push_cast at habc_raw; linarith
  suffices hdiff : ∃ x y z : ℤ, (x - z) % 2 = 1 ∧ x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ) by
    obtain ⟨x, y, z, hxz, hxyz⟩ := hdiff
    refine ⟨2 * y, x + 3 * z, x - z, Int.odd_iff.mpr hxz, ?_⟩
    linarith [hxyz, four_mul_sq_add_three_mul_sq_eq_add x z,
      show (2 * y) ^ 2 + (x + 3 * z) ^ 2 + 3 * (x - z) ^ 2 =
        4 * y ^ 2 + ((x + 3 * z) ^ 2 + 3 * (x - z) ^ 2) by ring]
  rcases Int.emod_two_eq_zero_or_one c with hc0 | hc1
  · rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
    · rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
      · obtain ⟨ka, rfl⟩ := Int.dvd_of_emod_eq_zero ha0
        obtain ⟨kb, rfl⟩ := Int.dvd_of_emod_eq_zero hb0
        obtain ⟨kc, rfl⟩ := Int.dvd_of_emod_eq_zero hc0
        have : 4 * (ka ^ 2 + kb ^ 2 + 3 * kc ^ 2) = (m : ℤ) := by
          linarith [habc, show (2 * ka) ^ 2 + (2 * kb) ^ 2 + 3 * (2 * kc) ^ 2 =
            4 * (ka ^ 2 + kb ^ 2 + 3 * kc ^ 2) by ring]
        exact (hnot4 (Nat.dvd_of_mod_eq_zero (by omega))).elim
      · exact ⟨b, a, c, by omega, by linarith⟩
    · exact ⟨a, b, c, by omega, habc⟩
  · rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
    · exact ⟨a, b, c, by omega, habc⟩
    · rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
      · exact ⟨b, a, c, by omega, by linarith⟩
      · obtain ⟨c', _, hc'_sq, _, hdiff4, hsum4, _⟩ :=
          Int.exists_sign_emod_four ha1 hc1 0 (Or.inl rfl)
        set x₁ := (a + 3 * c') / 2
        set z₁ := (a - c') / 2
        have hx₁_2 : 2 * x₁ = a + 3 * c' := by dsimp only [x₁]; omega
        have hz₁_2 : 2 * z₁ = a - c' := by dsimp only [z₁]; omega
        have h4 : 4 * (x₁ ^ 2 + 3 * z₁ ^ 2) = (2 * x₁) ^ 2 + 3 * (2 * z₁) ^ 2 := by ring
        rw [hx₁_2, hz₁_2, ← four_mul_sq_add_three_mul_sq_eq_add, hc'_sq] at h4
        exact ⟨b, x₁, z₁, by dsimp only [z₁]; omega, by linarith⟩

/-- For every positive $m \in \mathbb{N}$ represented by $x^2 + y^2 + 3z^2$, there exist
$u, v, w \in \mathbb{Z}$ with $w$ odd such that $u^2 + v^2 + 3w^2 = 4m$. -/
theorem exists_odd_sq_add_sq_add_three_mul_sq_eq_four_mul {m : ℕ}
    (hm : 0 < m) (hrep : IsDiagTernaryRepr 1 1 3 m) :
    ∃ u v w : ℤ, Odd w ∧ u ^ 2 + v ^ 2 + 3 * w ^ 2 = 4 * (m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm4 : 4 ∣ m
    · obtain ⟨m', rfl⟩ := hm4
      obtain ⟨u, v, w, hw_odd, huvw⟩ := ih m' (by omega) (by omega)
        ((four_mul_isDiagTernaryRepr_one_one_three_iff m').mp hrep)
      have hw1 : w % 2 = 1 := Int.odd_iff.mp hw_odd
      have hw4 := Int.odd_sq_emod_eight hw_odd
      have hu4 := Int.sq_emod_four u
      have hv4 := Int.sq_emod_four v
      suffices hswap : ∃ s t : ℤ, t % 2 = 0 ∧ s ^ 2 + t ^ 2 + 3 * w ^ 2 = 4 * (m' : ℤ) by
        obtain ⟨s, t, ht0, hst⟩ := hswap
        refine ⟨2 * s, t + 3 * w, t - w, Int.odd_iff.mpr (by omega), ?_⟩
        push_cast
        linarith [hst, four_mul_sq_add_three_mul_sq_eq_add t w,
          show (2 * s) ^ 2 + (t + 3 * w) ^ 2 + 3 * (t - w) ^ 2 =
            4 * s ^ 2 + ((t + 3 * w) ^ 2 + 3 * (t - w) ^ 2) by ring]
      rcases (by omega : u % 2 = 0 ∨ v % 2 = 0) with hu0 | hv0
      · exact ⟨v, u, hu0, by linarith⟩
      · exact ⟨u, v, hv0, huvw⟩
    · exact exists_odd_sq_add_sq_add_three_mul_sq_of_not_four_dvd hm4 hrep

/-- For every $n \in \mathbb{N}$, there exist $u, v, w \in \mathbb{Z}$ with $w$ odd such that
$u^2 + v^2 + 3w^2 = 24n + 8$. -/
theorem exists_odd_sq_add_sq_add_three_mul_sq_eq_twenty_four_mul_add_eight (n : ℕ) :
    ∃ u v w : ℤ, Odd w ∧ u ^ 2 + v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 8 := by
  have hrep : IsDiagTernaryRepr 1 1 3 (6 * n + 2) := by
    by_contra hnot
    have hmem : 6 * n + 2 ∈ diagTernaryExceptionalSet 1 1 3 := hnot
    rw [diagTernaryExceptionalSet_one_one_three, Set.mem_ofPred_eq] at hmem
    obtain ⟨k, l, hk⟩ := hmem
    rcases k with _ | k
    · omega
    · have : (6 * n + 2) % 3 = 0 := by
        rw [hk, pow_succ', mul_assoc, show 9 * (9 ^ k * (9 * l + 6)) =
          3 * (3 * (9 ^ k * (9 * l + 6))) by ring, Nat.mul_mod_right]
      omega
  obtain ⟨u, v, w, hw, huvw⟩ :=
    exists_odd_sq_add_sq_add_three_mul_sq_eq_four_mul (m := 6 * n + 2) (by omega) hrep
  exact ⟨u, v, w, hw, by push_cast at huvw; linarith⟩

end Nat

end DicksonExceptionalSets
