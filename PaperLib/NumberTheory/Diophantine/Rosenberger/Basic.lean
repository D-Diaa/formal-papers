/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Int.NatPrime
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Generalized Markov–Rosenberger Equations and the Ternary Equation $x^2 + 3y^2 = z^2$

This module formalizes Rosenberger's classification of generalized Markov equations
`a * x^2 + b * y^2 + c * z^2 = d * x * y * z` with positive pairwise coprime integer
coefficients `1 ≤ a ≤ b ≤ c` dividing `d` admitting positive integer solutions, together with
the Abdelalim–Dyani parametric characterization of positive integer solutions to
`x^2 + 3 * y^2 = z^2`.

Every declaration in this module uses only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Generalized Markov–Rosenberger equations and cases**:
  `PaperLib.Rosenberger.IsRosenbergerEquation`,
  `PaperLib.Rosenberger.isRosenbergerEquation_def`,
  `PaperLib.Rosenberger.isRosenbergerEquation_iff`,
  `PaperLib.Rosenberger.HasPosRosenbergerSol`,
  `PaperLib.Rosenberger.hasPosRosenbergerSol_def`,
  `PaperLib.Rosenberger.hasPosRosenbergerSol_iff`,
  `PaperLib.Rosenberger.IsRosenbergerCase`,
  `PaperLib.Rosenberger.isRosenbergerCase_def`,
  `PaperLib.Rosenberger.isRosenbergerCase_iff`.
- **Positive and negative witnesses**:
  `PaperLib.Rosenberger.isRosenbergerEquation_of_isRosenbergerCase`,
  `PaperLib.Rosenberger.hasPosRosenbergerSol_of_isRosenbergerCase`,
  `PaperLib.Rosenberger.not_hasPosRosenbergerSol_two_pow`,
  `PaperLib.Rosenberger.not_hasPosRosenbergerSol_one_one_one_two`.
- **Rosenberger's theorem**:
  `PaperLib.Rosenberger.hasPosRosenbergerSol_iff_isRosenbergerCase`.
- **Non-coprimality for $R_4$ and $R_5$**:
  `PaperLib.Rosenberger.three_dvd_of_r4`,
  `PaperLib.Rosenberger.not_pairwise_coprime_of_r4`,
  `PaperLib.Rosenberger.even_of_r5`,
  `PaperLib.Rosenberger.not_pairwise_coprime_of_r5`.
- **Ternary Diophantine equation $x^2 + 3y^2 = z^2$**:
  `PaperLib.Rosenberger.exists_param_of_sq_add_three_mul_sq_eq_sq`,
  `PaperLib.Rosenberger.exists_param_of_sq_add_three_mul_sq_eq_sq_int`.
-/

public section

namespace PaperLib.Rosenberger

/-! ### 1. Generalized Markov–Rosenberger equations and the six solvable cases -/

/-- A tuple `(a, b, c, d)` of integers defines a *generalized Markov–Rosenberger equation*
`a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z` when `1 ≤ a ≤ b ≤ c`, the coefficients
`a`, `b`, `c` are pairwise coprime, and each of `a`, `b`, `c` divides `d`. -/
@[expose]
def IsRosenbergerEquation (a b c d : ℤ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c ∧
    a ∣ d ∧ b ∣ d ∧ c ∣ d

/-- Definitional equality for `PaperLib.Rosenberger.IsRosenbergerEquation`. -/
lemma isRosenbergerEquation_def (a b c d : ℤ) :
    IsRosenbergerEquation a b c d =
      (1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c ∧
        a ∣ d ∧ b ∣ d ∧ c ∣ d) :=
  rfl

/-- Unfolding characterization of `PaperLib.Rosenberger.IsRosenbergerEquation`. -/
@[grind =]
theorem isRosenbergerEquation_iff {a b c d : ℤ} :
    IsRosenbergerEquation a b c d ↔
      1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c ∧
        a ∣ d ∧ b ∣ d ∧ c ∣ d :=
  Iff.rfl

/-- The equation `a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z` admits a positive integer
solution `(x, y, z)` with `0 < x`, `0 < y`, and `0 < z`. -/
@[expose]
def HasPosRosenbergerSol (a b c d : ℤ) : Prop :=
  ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z

/-- Definitional equality for `PaperLib.Rosenberger.HasPosRosenbergerSol`. -/
lemma hasPosRosenbergerSol_def (a b c d : ℤ) :
    HasPosRosenbergerSol a b c d =
      (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z) :=
  rfl

/-- Unfolding characterization of `PaperLib.Rosenberger.HasPosRosenbergerSol`. -/
@[grind =]
theorem hasPosRosenbergerSol_iff {a b c d : ℤ} :
    HasPosRosenbergerSol a b c d ↔
      ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z :=
  Iff.rfl

/-- The six Markov–Rosenberger coefficient tuples `(1, 1, 1, 3)` (`M`), `(1, 1, 2, 4)` (`R1`),
`(1, 2, 3, 6)` (`R2`), `(1, 1, 5, 5)` (`R3`), `(1, 1, 1, 1)` (`R4`), and `(1, 1, 2, 2)` (`R5`). -/
@[expose]
def IsRosenbergerCase (a b c d : ℤ) : Prop :=
  (a, b, c, d) = (1, 1, 1, 3) ∨
    (a, b, c, d) = (1, 1, 2, 4) ∨
    (a, b, c, d) = (1, 2, 3, 6) ∨
    (a, b, c, d) = (1, 1, 5, 5) ∨
    (a, b, c, d) = (1, 1, 1, 1) ∨
    (a, b, c, d) = (1, 1, 2, 2)

/-- Definitional equality for `PaperLib.Rosenberger.IsRosenbergerCase`. -/
lemma isRosenbergerCase_def (a b c d : ℤ) :
    IsRosenbergerCase a b c d =
      ((a, b, c, d) = (1, 1, 1, 3) ∨
        (a, b, c, d) = (1, 1, 2, 4) ∨
        (a, b, c, d) = (1, 2, 3, 6) ∨
        (a, b, c, d) = (1, 1, 5, 5) ∨
        (a, b, c, d) = (1, 1, 1, 1) ∨
        (a, b, c, d) = (1, 1, 2, 2)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Rosenberger.IsRosenbergerCase`. -/
@[simp, grind =]
theorem isRosenbergerCase_iff {a b c d : ℤ} :
    IsRosenbergerCase a b c d ↔
      (a, b, c, d) = (1, 1, 1, 3) ∨
        (a, b, c, d) = (1, 1, 2, 4) ∨
        (a, b, c, d) = (1, 2, 3, 6) ∨
        (a, b, c, d) = (1, 1, 5, 5) ∨
        (a, b, c, d) = (1, 1, 1, 1) ∨
        (a, b, c, d) = (1, 1, 2, 2) :=
  Iff.rfl

/-! ### 2. Positive and negative witnesses -/

/-- Every one of the six Markov–Rosenberger coefficient tuples satisfies the standing conditions of
`PaperLib.Rosenberger.IsRosenbergerEquation`. -/
theorem isRosenbergerEquation_of_isRosenbergerCase {a b c d : ℤ} (h : IsRosenbergerCase a b c d) :
    IsRosenbergerEquation a b c d := by
  rw [isRosenbergerCase_iff] at h
  rcases h with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using h
  · exact ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, isCoprime_one_left,
      isCoprime_one_left, one_dvd _, one_dvd _, one_dvd _⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, isCoprime_one_left,
      isCoprime_one_left, one_dvd _, one_dvd _, ⟨2, by norm_num⟩⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, isCoprime_one_left,
      ⟨-1, 1, by norm_num⟩, one_dvd _, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, isCoprime_one_left,
      isCoprime_one_left, one_dvd _, one_dvd _, dvd_rfl⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, isCoprime_one_left,
      isCoprime_one_left, one_dvd _, one_dvd _, one_dvd _⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, isCoprime_one_left,
      isCoprime_one_left, one_dvd _, one_dvd _, dvd_rfl⟩

/-- Every one of the six Markov–Rosenberger equations has a positive integer solution: `(1, 1, 1)`
for `M`, `R1`, `R2`, `(1, 2, 1)` for `R3`, `(3, 3, 3)` for `R4`, and `(2, 2, 2)` for `R5`. -/
theorem hasPosRosenbergerSol_of_isRosenbergerCase {a b c d : ℤ} (h : IsRosenbergerCase a b c d) :
    HasPosRosenbergerSol a b c d := by
  rw [isRosenbergerCase_iff] at h
  rcases h with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using h
  · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For every `m : ℕ`, the equation `x ^ 2 + y ^ 2 + z ^ 2 = 2 ^ (m + 1) * x * y * z` has no
positive integer solution, proved by `2`-adic infinite descent. -/
theorem not_hasPosRosenbergerSol_two_pow (m : ℕ) :
    ¬ HasPosRosenbergerSol 1 1 1 ((2 : ℤ) ^ (m + 1)) := by
  rw [hasPosRosenbergerSol_iff]
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  have hdesc : ∀ n : ℕ, ∀ m : ℕ, ∀ x y z : ℤ,
      x.toNat = n → 0 < x → 0 < y → 0 < z →
      1 * x ^ 2 + 1 * y ^ 2 + 1 * z ^ 2 = (2 : ℤ) ^ (m + 1) * x * y * z → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m x y z hxn hx hy hz heq
      have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      have hsum_even : (x ^ 2 + y ^ 2 + z ^ 2) % 2 = 0 := by
        have heq2 : x ^ 2 + y ^ 2 + z ^ 2 = 2 * ((2 : ℤ) ^ m * x * y * z) := by
          linear_combination heq + (x * y * z) * hpow
        omega
      have hx2 := Int.sq_emod_two x
      have hy2 := Int.sq_emod_two y
      have hz2 := Int.sq_emod_two z
      have hsum2 : (x % 2 + y % 2 + z % 2) % 2 = 0 := by
        have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 2 =
            (x ^ 2 % 2 + y ^ 2 % 2 + z ^ 2 % 2) % 2 := by
          omega
        omega
      have hprod_even : (2 : ℤ) ∣ x * y * z := by
        have hcase : x % 2 = 0 ∨ y % 2 = 0 ∨ z % 2 = 0 := by omega
        rcases hcase with h2x | h2y | h2z
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h2x) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h2y) _) _
        · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h2z) _
      obtain ⟨q, hq⟩ := hprod_even
      have hsum_mod4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
        have heq4 : x ^ 2 + y ^ 2 + z ^ 2 = 4 * ((2 : ℤ) ^ m * q) := by
          calc x ^ 2 + y ^ 2 + z ^ 2
            _ = 1 * x ^ 2 + 1 * y ^ 2 + 1 * z ^ 2 := by ring
            _ = (2 : ℤ) ^ (m + 1) * x * y * z := heq
            _ = 2 * (2 : ℤ) ^ m * (x * y * z) := by rw [hpow]; ring
            _ = 2 * (2 : ℤ) ^ m * (2 * q) := by rw [hq]
            _ = 4 * ((2 : ℤ) ^ m * q) := by ring
        omega
      have hx4 := Int.sq_emod_four x
      have hy4 := Int.sq_emod_four y
      have hz4 := Int.sq_emod_four z
      have hsum4 : (x % 2 + y % 2 + z % 2) % 4 = 0 := by
        have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 =
            (x ^ 2 % 4 + y ^ 2 % 4 + z ^ 2 % 4) % 4 := by
          omega
        omega
      have h2x : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero (by omega)
      have h2y : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero (by omega)
      have h2z : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨x', rfl⟩ := h2x
      obtain ⟨y', rfl⟩ := h2y
      obtain ⟨z', rfl⟩ := h2z
      have hlt : x'.toNat < n := by omega
      have hpow2 : (2 : ℤ) ^ (m + 1 + 1) = 2 * (2 : ℤ) ^ (m + 1) := by ring
      have heq4' : 4 * (1 * x' ^ 2 + 1 * y' ^ 2 + 1 * z' ^ 2) =
          4 * ((2 : ℤ) ^ (m + 1 + 1) * x' * y' * z') := by
        calc 4 * (1 * x' ^ 2 + 1 * y' ^ 2 + 1 * z' ^ 2)
          _ = 1 * (2 * x') ^ 2 + 1 * (2 * y') ^ 2 + 1 * (2 * z') ^ 2 := by ring
          _ = (2 : ℤ) ^ (m + 1) * (2 * x') * (2 * y') * (2 * z') := heq
          _ = 4 * (2 * (2 : ℤ) ^ (m + 1) * x' * y' * z') := by ring
          _ = 4 * ((2 : ℤ) ^ (m + 1 + 1) * x' * y' * z') := by rw [← hpow2]
      have heq' : 1 * x' ^ 2 + 1 * y' ^ 2 + 1 * z' ^ 2 =
          (2 : ℤ) ^ (m + 1 + 1) * x' * y' * z' := by
        linarith
      exact ih x'.toNat hlt (m + 1) x' y' z' rfl (by omega) (by omega) (by omega) heq'
  exact hdesc x.toNat m x y z rfl hx hy hz heq

/-- Negative witness: `x ^ 2 + y ^ 2 + z ^ 2 = 2 * x * y * z` has no positive integer
solution. -/
theorem not_hasPosRosenbergerSol_one_one_one_two : ¬ HasPosRosenbergerSol 1 1 1 2 := by
  simpa using not_hasPosRosenbergerSol_two_pow 0

/-! ### 3. Rosenberger's Theorem -/

/-- Vieta minimality bound for a sorted generalized Markov–Rosenberger solution `0 < u ≤ v ≤ w`
minimizing the last coordinate under the Vieta involution in the last coordinate. -/
private lemma rosenberger_sorted_bound {p q r k u v w : ℤ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w)
    (heq : p * u ^ 2 + q * v ^ 2 + r * w ^ 2 = k * (p * q * r) * u * v * w)
    (hmin : ∀ w' : ℤ, 0 < w' →
      p * u ^ 2 + q * v ^ 2 + r * w' ^ 2 = k * (p * q * r) * u * v * w' → w ≤ w') :
    k * (p * q * r) * u ≤ p + q + r := by
  let w' : ℤ := k * p * q * u * v - w
  have hw_mul : r * w * w' = p * u ^ 2 + q * v ^ 2 := by
    dsimp [w']
    linear_combination -heq
  have hpuv_pos : 0 < p * u ^ 2 + q * v ^ 2 := by nlinarith
  have hrw_pos : 0 < r * w := by nlinarith
  have hw'_pos : 0 < w' := pos_of_mul_pos_right (hw_mul ▸ hpuv_pos) hrw_pos.le
  have heq' : p * u ^ 2 + q * v ^ 2 + r * w' ^ 2 = k * (p * q * r) * u * v * w' := by
    dsimp [w']
    linear_combination heq
  have hw_le : w ≤ w' := hmin w' hw'_pos heq'
  have hprod : 0 ≤ r * (v - w) * (v - w') := by
    have h1 : v - w ≤ 0 := by linarith
    have h2 : v - w' ≤ 0 := by linarith
    have h3 : 0 ≤ (v - w) * (v - w') := mul_nonneg_of_nonpos_of_nonpos h1 h2
    nlinarith
  have hid : r * (v - w) * (v - w') =
      r * v ^ 2 - k * (p * q * r) * u * v ^ 2 + p * u ^ 2 + q * v ^ 2 := by
    dsimp [w']
    linear_combination -heq
  have hu2_le : u ^ 2 ≤ v ^ 2 := by nlinarith
  have hv2_pos : 0 < v ^ 2 := by nlinarith
  have hmul : k * (p * q * r) * u * v ^ 2 ≤ (p + q + r) * v ^ 2 := by nlinarith
  nlinarith

/-- If four integers `≥ 1` have product `1`, each equals `1`. -/
private lemma eq_one_of_mul_four_eq_one {k a b x : ℤ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 1 ≤ x) (h : k * a * b * x = 1) :
    k = 1 ∧ a = 1 ∧ b = 1 ∧ x = 1 := by
  have hab : 1 ≤ a * b := by nlinarith
  have habx : 1 ≤ a * b * x := by nlinarith
  have hk1 : k = 1 := by nlinarith
  subst hk1
  have hbx : 1 ≤ b * x := by nlinarith
  have ha1 : a = 1 := by nlinarith
  subst ha1
  have hb1 : b = 1 := by nlinarith
  have hx1 : x = 1 := by nlinarith
  exact ⟨rfl, rfl, hb1, hx1⟩

/-- Helper for `rosenberger_coeff_one_one_c`: case `x = 1` and `2 ≤ z`. -/
private lemma rosenberger_coeff_one_one_c_of_fst_one {c y z : ℤ}
    (hc : 1 ≤ c) (hy : 0 < y) (hz : 2 ≤ z)
    (heq : 1 * 1 ^ 2 + 1 * y ^ 2 + c * z ^ 2 = c * 1 * y * z)
    (hmin : ∀ x' y' z' : ℤ, 0 < x' → 0 < y' → 0 < z' →
      1 * x' ^ 2 + 1 * y' ^ 2 + c * z' ^ 2 = c * x' * y' * z' → 1 + y + z ≤ x' + y' + z') :
    IsRosenbergerCase 1 1 c c := by
  let z' : ℤ := y - z
  have hz_mul : c * z * z' = 1 + y ^ 2 := by
    dsimp [z']
    linear_combination -heq
  have hcz_pos : 0 < c * z := by nlinarith
  have hz'_pos : 0 < z' := pos_of_mul_pos_right (hz_mul ▸ by positivity) hcz_pos.le
  have heq_z : 1 * 1 ^ 2 + 1 * y ^ 2 + c * z' ^ 2 = c * 1 * y * z' := by
    dsimp [z']
    linear_combination heq
  have hz_le : z ≤ z' := by linarith [hmin 1 y z' zero_lt_one hy hz'_pos heq_z]
  have h2zy : 2 * z ≤ y := by
    dsimp [z'] at hz_le
    linarith
  let y' : ℤ := c * z - y
  have hy_mul : y * y' = 1 + c * z ^ 2 := by
    dsimp [y']
    linear_combination -heq
  have hy'_pos : 0 < y' := by nlinarith [sq_nonneg z]
  have heq_y : 1 * 1 ^ 2 + 1 * y' ^ 2 + c * z ^ 2 = c * 1 * y' * z := by
    dsimp [y']
    linear_combination heq
  have hy_le : y ≤ y' := by linarith [hmin 1 y' z zero_lt_one hy'_pos (by omega) heq_y]
  have hquad : 0 ≤ (2 * z - y) * (2 * z - y') :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hid : (2 * z - y) * (2 * z - y') = (4 - c) * z ^ 2 + 1 := by
    dsimp [y']
    linear_combination -heq
  have hz2_le : 4 ≤ z ^ 2 := by nlinarith
  have hc_le : c ≤ 4 := by
    by_contra hc_gt
    have hc5 : 5 ≤ c := by omega
    nlinarith
  interval_cases c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exfalso
    have hmod : ∀ u : ZMod 3, 1 + u ^ 2 ≠ 0 := by decide
    have hcast : ((1 * 1 ^ 2 + 1 * y ^ 2 + 3 * z ^ 2 : ℤ) : ZMod 3) =
        ((3 * 1 * y * z : ℤ) : ZMod 3) := congrArg Int.cast heq
    push_cast at hcast
    have hz0 : (1 : ZMod 3) + (y : ZMod 3) ^ 2 = 0 := by
      simpa [show (3 : ZMod 3) = 0 from rfl] using hcast
    exact hmod (y : ZMod 3) hz0
  · exfalso
    have hsq : (y - 2 * z) ^ 2 + 1 = 0 := by linear_combination heq
    nlinarith [sq_nonneg (y - 2 * z)]

/-- Minimal-sum descent for `1 * x ^ 2 + 1 * y ^ 2 + c * z ^ 2 = c * x * y * z`: classifies
`(1, 1, c, c)` with `1 ≤ c`. -/
private lemma rosenberger_coeff_one_one_c {c x y z : ℤ}
    (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : 1 * x ^ 2 + 1 * y ^ 2 + c * z ^ 2 = c * x * y * z)
    (hmin : ∀ x' y' z' : ℤ, 0 < x' → 0 < y' → 0 < z' →
      1 * x' ^ 2 + 1 * y' ^ 2 + c * z' ^ 2 = c * x' * y' * z' → x + y + z ≤ x' + y' + z')
    (h1 : x = 1 ∨ y = 1 ∨ z = 1) :
    IsRosenbergerCase 1 1 c c := by
  by_cases hz1 : z = 1
  · subst hz1
    wlog hxy : x ≤ y generalizing x y
    · exact this hy hx (by linear_combination heq)
        (fun x' y' z' hx' hy' hz' heq' ↦ by
          have := hmin y' x' z' hy' hx' hz' (by linear_combination heq')
          linarith)
        (by
          rcases h1 with h1 | h1 | h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr rfl))
        (by omega)
    by_cases hx1 : x = 1
    · subst hx1
      have hc_eq : c * (y - 1) = y ^ 2 + 1 := by linear_combination -heq
      have hy_gt : 1 < y := by nlinarith
      have hdiv2 : y - 1 ∣ 2 := by
        refine ⟨c - (y + 1), ?_⟩
        linear_combination -hc_eq
      have hy_le : y - 1 ≤ 2 := Int.le_of_dvd (by norm_num) hdiv2
      have hy_cases : y = 2 ∨ y = 3 := by omega
      rcases hy_cases with rfl | rfl
      · have hc5 : c = 5 := by linarith
        subst hc5
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hc5 : c = 5 := by linarith
        subst hc5
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have hx2 : 2 ≤ x := by omega
      let y' : ℤ := c * x - y
      have hy_mul : y * y' = x ^ 2 + c := by
        dsimp [y']
        linear_combination -heq
      have hy'_pos : 0 < y' := by nlinarith
      have heq' : 1 * x ^ 2 + 1 * y' ^ 2 + c * 1 ^ 2 = c * x * y' * 1 := by
        dsimp [y']
        linear_combination heq
      have hy_le : y ≤ y' := by linarith [hmin x y' 1 hx hy'_pos zero_lt_one heq']
      have hquad : 0 ≤ (x - y) * (x - y') :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hid : (x - y) * (x - y') = (2 - c) * x ^ 2 + c := by
        dsimp [y']
        linear_combination -heq
      have hx2_le : 4 ≤ x ^ 2 := by nlinarith
      have hc_le : c ≤ 2 := by
        by_contra hc_gt
        have hc3 : 3 ≤ c := by omega
        nlinarith
      have hc12 : c = 1 ∨ c = 2 := by omega
      rcases hc12 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · have hz2 : 2 ≤ z := by omega
    have hxy1 : x = 1 ∨ y = 1 := by
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hz1
    rcases hxy1 with rfl | rfl
    · exact rosenberger_coeff_one_one_c_of_fst_one hc hy hz2 heq hmin
    · exact rosenberger_coeff_one_one_c_of_fst_one hc hx hz2 (by linear_combination heq)
        (fun x' y' z' hx' hy' hz' heq' ↦ by
          have := hmin y' x' z' hy' hx' hz' (by linear_combination heq')
          linarith)

/-- Case `k * a * b * x₁ = 2` of Rosenberger's theorem. -/
private lemma rosenberger_case_two {a b c d k x₁ x₀ y₀ z₀ : ℤ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcop_bc : IsCoprime b c)
    (hk : 1 ≤ k) (hx₁ : 1 ≤ x₁) (hk_eq : d = a * b * c * k)
    (hle_abc : k * (a * b * c) * x₁ ≤ a + b + c) (h2 : k * a * b * x₁ = 2)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 < z₀)
    (heq₀ : a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2 = d * x₀ * y₀ * z₀) :
    IsRosenbergerCase a b c d := by
  have hkx_ge : 1 ≤ k * x₁ := by nlinarith
  have hbkx_ge : 1 ≤ b * (k * x₁) := by nlinarith
  have ha_le : a ≤ 2 := by nlinarith
  have ha_cases : a = 1 ∨ a = 2 := by omega
  rcases ha_cases with rfl | rfl
  · have hb_le : b ≤ 2 := by nlinarith
    have hb_cases : b = 1 ∨ b = 2 := by omega
    rcases hb_cases with rfl | rfl
    · have hkx2 : k * x₁ = 2 := by linarith
      have hc_le : c ≤ 2 := by nlinarith
      have hc_cases : c = 1 ∨ c = 2 := by omega
      have hk_le : k ≤ 2 := by nlinarith
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hc_cases with rfl | rfl
      · rcases hk_cases with rfl | rfl
        · have hd1 : d = 1 := by linear_combination hk_eq
          subst hd1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exfalso
          have hd2 : d = 2 := by linear_combination hk_eq
          subst hd2
          exact not_hasPosRosenbergerSol_one_one_one_two ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, heq₀⟩
      · rcases hk_cases with rfl | rfl
        · have hd2 : d = 2 := by linear_combination hk_eq
          subst hd2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · have hd4 : d = 4 := by linear_combination hk_eq
          subst hd4
          exact Or.inr (Or.inl rfl)
    · have hk1 : k = 1 := by nlinarith
      subst hk1
      have hx1 : x₁ = 1 := by nlinarith
      subst hx1
      have hc_le : c ≤ 3 := by nlinarith
      have hc_cases : c = 2 ∨ c = 3 := by omega
      rcases hc_cases with rfl | rfl
      · exfalso
        have hu : IsUnit (2 : ℤ) := hcop_bc.isUnit_of_dvd' dvd_rfl dvd_rfl
        rcases Int.isUnit_iff.mp hu with h | h <;> omega
      · have hd6 : d = 6 := by linear_combination hk_eq
        subst hd6
        exact Or.inr (Or.inr (Or.inl rfl))
  · exfalso
    have hb2 : 2 ≤ b := hab
    have h2b : 4 ≤ 2 * b := by omega
    nlinarith

/-- Case `k * a * b * x₁ = 3` of Rosenberger's theorem. -/
private lemma rosenberger_case_three {a b c d k x₁ : ℤ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcop_ab : IsCoprime a b)
    (hk : 1 ≤ k) (hx₁ : 1 ≤ x₁) (hk_eq : d = a * b * c * k)
    (hle_abc : k * (a * b * c) * x₁ ≤ a + b + c) (h3 : k * a * b * x₁ = 3) :
    IsRosenbergerCase a b c d := by
  have habc_eq : a + b + c = 3 * c := by
    have hmul : k * (a * b * c) * x₁ = (k * a * b * x₁) * c := by ring
    rw [hmul, h3] at hle_abc
    omega
  have hbc_eq : b = c := by omega
  have hac_eq : a = c := by omega
  subst hbc_eq hac_eq
  have hu : IsUnit a := hcop_ab.isUnit_of_dvd' dvd_rfl dvd_rfl
  have ha_eq : a = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> omega
  subst ha_eq
  have hkx3 : k * x₁ = 3 := by linarith
  have hk_le : k ≤ 3 := by nlinarith
  interval_cases k
  · have hd1 : d = 1 := by linear_combination hk_eq
    subst hd1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exfalso; omega
  · have hd3 : d = 3 := by linear_combination hk_eq
    subst hd3
    exact Or.inl rfl

/-- **Rosenberger's Theorem.** A generalized Markov–Rosenberger equation
`a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z` (with `1 ≤ a ≤ b ≤ c` pairwise coprime
and dividing `d`) admits a positive integer solution if and only if `(a, b, c, d)` is one of the
six tuples `M = (1, 1, 1, 3)`, `R1 = (1, 1, 2, 4)`, `R2 = (1, 2, 3, 6)`, `R3 = (1, 1, 5, 5)`,
`R4 = (1, 1, 1, 1)`, or `R5 = (1, 1, 2, 2)`. -/
theorem hasPosRosenbergerSol_iff_isRosenbergerCase {a b c d : ℤ}
    (hEq : IsRosenbergerEquation a b c d) :
    HasPosRosenbergerSol a b c d ↔ IsRosenbergerCase a b c d := by
  refine ⟨fun hsol ↦ ?_, hasPosRosenbergerSol_of_isRosenbergerCase⟩
  obtain ⟨ha1, hab, hbc, hcop_ab, hcop_ac, hcop_bc, had, hbd, hcd⟩ :=
    isRosenbergerEquation_iff.mp hEq
  have hcop_abc : IsCoprime (a * b) c := hcop_ac.mul_left hcop_bc
  have habc_dvd : a * b * c ∣ d := hcop_abc.mul_dvd (hcop_ab.mul_dvd had hbd) hcd
  obtain ⟨k, hk_eq⟩ := habc_dvd
  rw [hasPosRosenbergerSol_iff] at hsol
  obtain ⟨xinit, yinit, zinit, hxinit, hyinit, hzinit, heq_init⟩ := hsol
  have hd_pos : 0 < d := by
    have hlhs : 0 < a * xinit ^ 2 + b * yinit ^ 2 + c * zinit ^ 2 := by nlinarith
    have hxyz_pos : 0 < xinit * yinit * zinit := mul_pos (mul_pos hxinit hyinit) hzinit
    have heq_init' : d * (xinit * yinit * zinit) = a * xinit ^ 2 + b * yinit ^ 2 + c * zinit ^ 2 :=
      by linear_combination -heq_init
    exact pos_of_mul_pos_left (heq_init' ▸ hlhs) hxyz_pos.le
  have hk_pos : 1 ≤ k := by
    have habc_pos : 0 < a * b * c :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact pos_of_mul_pos_right (hk_eq ▸ hd_pos) habc_pos.le
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * x * y * z ∧ (x + y + z).toNat = n
  have hex : ∃ n, P n := ⟨(xinit + yinit + zinit).toNat,
    xinit, yinit, zinit, hxinit, hyinit, hzinit, heq_init, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, heq₀, hn₀⟩ := Nat.find_spec hex
  have hmin : ∀ x' y' z' : ℤ, 0 < x' → 0 < y' → 0 < z' →
      a * x' ^ 2 + b * y' ^ 2 + c * z' ^ 2 = d * x' * y' * z' →
      x₀ + y₀ + z₀ ≤ x' + y' + z' := by
    intro x' y' z' hx' hy' hz' heq'
    have hle : n₀ ≤ (x' + y' + z').toNat :=
      Nat.find_min' hex ⟨x', y', z', hx', hy', hz', heq', rfl⟩
    omega
  have heq₀' : a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2 = k * (a * b * c) * x₀ * y₀ * z₀ := by
    rw [hk_eq] at heq₀
    linear_combination heq₀
  have hbound : ∃ x₁ : ℤ, 0 < x₁ ∧ k * (a * b * c) * x₁ ≤ a + b + c ∧
      (x₁ = x₀ ∨ x₁ = y₀ ∨ x₁ = z₀) := by
    rcases le_total x₀ y₀ with hxy | hyx
    · rcases le_total y₀ z₀ with hyz | hzy
      · refine ⟨x₀, hx₀, ?_, Or.inl rfl⟩
        exact rosenberger_sorted_bound (p := a) (q := b) (r := c) (k := k)
          ha1 (by linarith) (by linarith) hx₀ hxy hyz
          heq₀' fun z' hz' heq' ↦ by
            have := hmin x₀ y₀ z' hx₀ hy₀ hz' (by rw [hk_eq]; linear_combination heq')
            linarith
      · rcases le_total x₀ z₀ with hxz | hzx
        · refine ⟨x₀, hx₀, ?_, Or.inl rfl⟩
          have hle := rosenberger_sorted_bound (p := a) (q := c) (r := b) (k := k)
            ha1 (by linarith) (by linarith) hx₀ hxz hzy
            (by linear_combination heq₀') fun y' hy' heq' ↦ by
              have := hmin x₀ y' z₀ hx₀ hy' hz₀ (by rw [hk_eq]; linear_combination heq')
              linarith
          rw [show k * (a * c * b) * x₀ = k * (a * b * c) * x₀ by ring] at hle
          linarith
        · refine ⟨z₀, hz₀, ?_, Or.inr (Or.inr rfl)⟩
          have hle := rosenberger_sorted_bound (p := c) (q := a) (r := b) (k := k)
            (by linarith) ha1 (by linarith) hz₀ hzx hxy
            (by linear_combination heq₀') fun y' hy' heq' ↦ by
              have := hmin x₀ y' z₀ hx₀ hy' hz₀ (by rw [hk_eq]; linear_combination heq')
              linarith
          rw [show k * (c * a * b) * z₀ = k * (a * b * c) * z₀ by ring] at hle
          linarith
    · rcases le_total x₀ z₀ with hxz | hzx
      · refine ⟨y₀, hy₀, ?_, Or.inr (Or.inl rfl)⟩
        have hle := rosenberger_sorted_bound (p := b) (q := a) (r := c) (k := k)
          (by linarith) ha1 (by linarith) hy₀ hyx hxz
          (by linear_combination heq₀') fun z' hz' heq' ↦ by
            have := hmin x₀ y₀ z' hx₀ hy₀ hz' (by rw [hk_eq]; linear_combination heq')
            linarith
        rw [show k * (b * a * c) * y₀ = k * (a * b * c) * y₀ by ring] at hle
        linarith
      · rcases le_total y₀ z₀ with hyz | hzy
        · refine ⟨y₀, hy₀, ?_, Or.inr (Or.inl rfl)⟩
          have hle := rosenberger_sorted_bound (p := b) (q := c) (r := a) (k := k)
            (by linarith) (by linarith) ha1 hy₀ hyz hzx
            (by linear_combination heq₀') fun x' hx' heq' ↦ by
              have := hmin x' y₀ z₀ hx' hy₀ hz₀ (by rw [hk_eq]; linear_combination heq')
              linarith
          rw [show k * (b * c * a) * y₀ = k * (a * b * c) * y₀ by ring] at hle
          linarith
        · refine ⟨z₀, hz₀, ?_, Or.inr (Or.inr rfl)⟩
          have hle := rosenberger_sorted_bound (p := c) (q := b) (r := a) (k := k)
            (by linarith) (by linarith) ha1 hz₀ hzy hyx
            (by linear_combination heq₀') fun x' hx' heq' ↦ by
              have := hmin x' y₀ z₀ hx' hy₀ hz₀ (by rw [hk_eq]; linear_combination heq')
              linarith
          rw [show k * (c * b * a) * z₀ = k * (a * b * c) * z₀ by ring] at hle
          linarith
  obtain ⟨x₁, hx₁, hle_abc, hx₁_mem⟩ := hbound
  have hc_pos : 0 < c := by linarith
  have hle_3c : k * (a * b) * x₁ * c ≤ 3 * c := by
    calc k * (a * b) * x₁ * c = k * (a * b * c) * x₁ := by ring
      _ ≤ a + b + c := hle_abc
      _ ≤ 3 * c := by linarith
  have hle3 : k * a * b * x₁ ≤ 3 := by nlinarith
  have hpos1 : 1 ≤ k * a * b * x₁ := by
    have hab_ge : 1 ≤ a * b := by nlinarith
    have hkx_ge : 1 ≤ k * x₁ := by nlinarith
    nlinarith
  have hval : k * a * b * x₁ = 1 ∨ k * a * b * x₁ = 2 ∨ k * a * b * x₁ = 3 := by omega
  rcases hval with h1 | h2 | h3
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      eq_one_of_mul_four_eq_one hk_pos ha1 (by linarith) hx₁ h1
    have hdc : d = c := by linear_combination hk_eq
    subst hdc
    refine rosenberger_coeff_one_one_c hc_pos hx₀ hy₀ hz₀ heq₀ hmin ?_
    rcases hx₁_mem with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · exact rosenberger_case_two ha1 hab hbc hcop_bc hk_pos hx₁ hk_eq hle_abc h2 hx₀ hy₀ hz₀ heq₀
  · exact rosenberger_case_three ha1 hab hbc hcop_ab hk_pos hx₁ hk_eq hle_abc h3

/-! ### 4. Non-coprimality of solutions to $R_4$ and $R_5$ -/

/-- Every integer solution `(x, y, z)` to `R4`: `x ^ 2 + y ^ 2 + z ^ 2 = x * y * z` has all three
coordinates divisible by `3`. -/
theorem three_dvd_of_r4 {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z := by
  have hmod : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 + c ^ 2 = a * b * c → a = 0 ∧ b = 0 ∧ c = 0 := by
    decide
  have hcast : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 3) = ((x * y * z : ℤ) : ZMod 3) :=
    congrArg Int.cast h
  push_cast at hcast
  obtain ⟨hx, hy, hz⟩ := hmod x y z hcast
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy,
    (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz⟩

/-- No integer solution `(x, y, z)` to `R4`: `x ^ 2 + y ^ 2 + z ^ 2 = x * y * z` has pairwise
coprime coordinates. -/
theorem not_pairwise_coprime_of_r4 {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    ¬ (IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z) := by
  rintro ⟨hxy, -, -⟩
  obtain ⟨hx, hy, -⟩ := three_dvd_of_r4 h
  have hu : IsUnit (3 : ℤ) := hxy.isUnit_of_dvd' hx hy
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- Every integer solution `(x, y, z)` to `R5`: `x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * x * y * z` has all
three coordinates even. -/
theorem even_of_r5 {x y z : ℤ} (h : x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * x * y * z) :
    Even x ∧ Even y ∧ Even z := by
  have hmod : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + 2 * c ^ 2 = 2 * a * b * c →
      2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 := by
    decide
  have hcast : ((x ^ 2 + y ^ 2 + 2 * z ^ 2 : ℤ) : ZMod 4) = ((2 * x * y * z : ℤ) : ZMod 4) :=
    congrArg Int.cast h
  push_cast at hcast
  obtain ⟨hx, hy, hz⟩ := hmod x y z hcast
  have hx' : (4 : ℤ) ∣ 2 * x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) 4).mp (by push_cast; exact hx)
  have hy' : (4 : ℤ) ∣ 2 * y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * y) 4).mp (by push_cast; exact hy)
  have hz' : (4 : ℤ) ∣ 2 * z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * z) 4).mp (by push_cast; exact hz)
  exact ⟨even_iff_two_dvd.mpr (by omega), even_iff_two_dvd.mpr (by omega),
    even_iff_two_dvd.mpr (by omega)⟩

/-- No integer solution `(x, y, z)` to `R5`: `x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * x * y * z` has
pairwise coprime coordinates. -/
theorem not_pairwise_coprime_of_r5 {x y z : ℤ} (h : x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * x * y * z) :
    ¬ (IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z) := by
  rintro ⟨hxy, -, -⟩
  obtain ⟨hx, hy, -⟩ := even_of_r5 h
  have hu : IsUnit (2 : ℤ) :=
    hxy.isUnit_of_dvd' (even_iff_two_dvd.mp hx) (even_iff_two_dvd.mp hy)
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-! ### 5. Parametric characterization of $x^2 + 3y^2 = z^2$ -/

/-- Coprime positive integers `u, v` whose product is a square `w ^ 2` are themselves squares
`u = a ^ 2` and `v = b ^ 2` with `w = a * b`. -/
private lemma exists_sq_eq_of_mul_eq_sq_of_coprime {u v w : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huv : Nat.Coprime u v) (h : u * v = w ^ 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ u = a ^ 2 ∧ v = b ^ 2 ∧ w = a * b := by
  let a := u.gcd w
  let b := v.gcd w
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left w hu
  have hb_pos : 0 < b := Nat.gcd_pos_of_pos_left w hv
  have hgcd_sq : ∀ p q : ℕ, 0 < p → (p.gcd q) ^ 2 = (p ^ 2).gcd (q ^ 2) := by
    intro p q hp
    let d := p.gcd q
    have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
    have hpd : d ∣ p := Nat.gcd_dvd_left p q
    have hqd : d ∣ q := Nat.gcd_dvd_right p q
    have hcop : Nat.Coprime (p / d) (q / d) := Nat.coprime_div_gcd_div_gcd hd
    have hcop2 : Nat.Coprime ((p / d) ^ 2) ((q / d) ^ 2) := (hcop.pow 2 2)
    have hp_eq : p ^ 2 = d ^ 2 * (p / d) ^ 2 := by
      calc p ^ 2 = (d * (p / d)) ^ 2 := by rw [Nat.mul_div_cancel' hpd]
        _ = d ^ 2 * (p / d) ^ 2 := by ring
    have hq_eq : q ^ 2 = d ^ 2 * (q / d) ^ 2 := by
      calc q ^ 2 = (d * (q / d)) ^ 2 := by rw [Nat.mul_div_cancel' hqd]
        _ = d ^ 2 * (q / d) ^ 2 := by ring
    rw [hp_eq, hq_eq, Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]
  have hau : a ^ 2 = u := by
    rw [hgcd_sq u w hu, ← h, sq, Nat.gcd_mul_left, huv.gcd_eq_one, mul_one]
  have hbv : b ^ 2 = v := by
    rw [hgcd_sq v w hv, ← h, mul_comm u v, sq, Nat.gcd_mul_left, huv.symm.gcd_eq_one, mul_one]
  have hw_sq : (a * b) ^ 2 = w ^ 2 := by
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ = u * v := by rw [hau, hbv]
      _ = w ^ 2 := h
  have hw_eq : w = a * b := (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hw_sq.symm
  have hab_cop : Nat.Coprime a b := by
    rw [← hau, ← hbv] at huv
    exact ((Nat.coprime_pow_left_iff (n := 2) (by norm_num) a b).mp
      ((Nat.coprime_pow_right_iff (n := 2) (by norm_num) (a ^ 2) b).mp huv))
  exact ⟨a, b, ha_pos, hb_pos, hab_cop, hau.symm, hbv.symm, hw_eq⟩

/-- Primitive case (`Nat.Coprime x y`) of the parametrization of `x ^ 2 + 3 * y ^ 2 = z ^ 2` over
`ℕ`. -/
private lemma exists_param_of_sq_add_three_mul_sq_eq_sq_coprime {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hcop : Nat.Coprime x y)
    (h : x ^ 2 + 3 * y ^ 2 = z ^ 2) :
    ∃ k s t : ℕ, 0 < k ∧ 0 < s ∧ 0 < t ∧ Nat.Coprime s t ∧
      2 * (x : ℤ) = (k : ℤ) * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| ∧
      y = k * s * t ∧
      2 * z = k * (s ^ 2 + 3 * t ^ 2) ∧
      (¬ (Even s ↔ Even t) → Even k) := by
  have hxz : x < z := by nlinarith
  have hcop_xz : Nat.Coprime x z := by
    by_contra hnc
    obtain ⟨p, hp, hpx, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpy2 : p ∣ 3 * y ^ 2 := by
      have h3y : 3 * y ^ 2 = z ^ 2 - x ^ 2 := by omega
      rw [h3y]
      have hx2_le_z2 : x ^ 2 ≤ z ^ 2 := by nlinarith
      have hsub : z ^ 2 - x ^ 2 = (z - x) * (z + x) := by
        zify [hx2_le_z2, hxz.le]; ring
      rw [hsub]
      exact dvd_mul_of_dvd_right (dvd_add hpz hpx) _
    rcases hp.dvd_mul.mp hpy2 with hp3 | hpy
    · have hp3_eq : p = 3 := ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hp3).symm
      subst hp3_eq
      have h9 : 9 ∣ 3 * y ^ 2 := by
        have h9x : 9 ∣ x ^ 2 := pow_dvd_pow_of_dvd hpx 2
        have h9z : 9 ∣ z ^ 2 := pow_dvd_pow_of_dvd hpz 2
        have h3y : 3 * y ^ 2 = z ^ 2 - x ^ 2 := by omega
        rw [h3y]
        exact Nat.dvd_sub h9z h9x
      have h3y : 3 ∣ y := hp.dvd_of_dvd_pow (by omega : 3 ∣ y ^ 2)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx h3y)
    · exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx (hp.dvd_of_dvd_pow hpy))
  let d := (z - x).gcd (z + x)
  have hd_dvd_two : d ∣ 2 := by
    have hd1 : d ∣ z - x := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ z + x := Nat.gcd_dvd_right _ _
    have hd_2z : d ∣ 2 * z := by
      have hsum : (z - x) + (z + x) = 2 * z := by omega
      rw [← hsum]
      exact Nat.dvd_add hd1 hd2
    have hd_2x : d ∣ 2 * x := by
      have hdiff : (z + x) - (z - x) = 2 * x := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hd2 hd1
    have hgcd2 : (2 * x).gcd (2 * z) = 2 := by
      rw [Nat.gcd_mul_left, hcop_xz.gcd_eq_one, mul_one]
    rw [← hgcd2]
    exact Nat.dvd_gcd hd_2x hd_2z
  have hprod : (z - x) * (z + x) = 3 * y ^ 2 := by
    have hz_int : (x : ℤ) ^ 2 + 3 * (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast h
    zify [hxz.le]
    linear_combination -hz_int
  have hd_cases : d = 1 ∨ d = 2 := by
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd_le : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_dvd_two
    omega
  have hpar_eq : ∀ s t : ℕ, Even (s ^ 2 + 3 * t ^ 2) → (Even s ↔ Even t) := by
    intro s t heven_sum
    rw [Nat.even_add, Nat.even_pow' (by norm_num), Nat.even_mul,
      Nat.even_pow' (by norm_num)] at heven_sum
    simp only [show ¬Even 3 by decide, false_or] at heven_sum
    exact heven_sum
  rcases hd_cases with hd1 | hd2
  · have hcop_pm : Nat.Coprime (z - x) (z + x) := Nat.coprime_iff_gcd_eq_one.mpr hd1
    have h3_dvd : 3 ∣ z - x ∨ 3 ∣ z + x := Nat.prime_three.dvd_mul.mp ⟨y ^ 2, hprod⟩
    rcases h3_dvd with ⟨u, hu⟩ | ⟨v, hv⟩
    · have hu_pos : 0 < u := by omega
      have huv : u * (z + x) = y ^ 2 := by rw [hu] at hprod; linarith
      have hcop_uz : Nat.Coprime u (z + x) :=
        hcop_pm.coprime_dvd_left ⟨3, by rw [hu, mul_comm]⟩
      obtain ⟨t, s, ht, hs, hts_cop, hu_eq, hzx_eq, hy_eq⟩ :=
        exists_sq_eq_of_mul_eq_sq_of_coprime hu_pos (by omega) hcop_uz huv
      have h2x : 2 * (x : ℤ) = |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| := by
        have hx_pos : (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 = 2 * (x : ℤ) := by
          zify [hxz.le] at hu hzx_eq hu_eq
          linarith
        rw [abs_of_pos (by omega)]
        linarith
      refine ⟨1, s, t, zero_lt_one, hs, ht, hts_cop.symm, by simpa using h2x,
        by rw [hy_eq]; ring, by omega, fun hdiff ↦
          absurd (hpar_eq s t ⟨z, by omega⟩) hdiff⟩
    · have hv_pos : 0 < v := by omega
      have huv : (z - x) * v = y ^ 2 := by rw [hv] at hprod; linarith
      have hcop_zv : Nat.Coprime (z - x) v :=
        hcop_pm.coprime_dvd_right ⟨3, by rw [hv, mul_comm]⟩
      obtain ⟨s, t, hs, ht, hst_cop, hzx_eq, hv_eq, hy_eq⟩ :=
        exists_sq_eq_of_mul_eq_sq_of_coprime (by omega) hv_pos hcop_zv huv
      have h2x : 2 * (x : ℤ) = |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| := by
        have hx_neg : (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 = -(2 * (x : ℤ)) := by
          zify [hxz.le] at hv hzx_eq hv_eq
          linarith
        rw [abs_of_neg (by omega)]
        linarith
      refine ⟨1, s, t, zero_lt_one, hs, ht, hst_cop, by simpa using h2x,
        by rw [hy_eq]; ring, by omega, fun hdiff ↦
          absurd (hpar_eq s t ⟨z, by omega⟩) hdiff⟩
  · obtain ⟨A, hA⟩ : 2 ∣ z - x := hd2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨B, hB⟩ : 2 ∣ z + x := hd2 ▸ Nat.gcd_dvd_right _ _
    have hA_pos : 0 < A := by omega
    have hB_pos : 0 < B := by omega
    have hcop_AB : Nat.Coprime A B := by
      have hgcd_AB : A.gcd B = 1 := by
        have hmul : 2 * A.gcd B = 2 := by
          rw [← Nat.gcd_mul_left, ← hA, ← hB]
          exact hd2
        omega
      exact Nat.coprime_iff_gcd_eq_one.mpr hgcd_AB
    have h4AB : 4 * (A * B) = 3 * y ^ 2 := by
      calc 4 * (A * B) = (2 * A) * (2 * B) := by ring
        _ = (z - x) * (z + x) := by rw [hA, hB]
        _ = 3 * y ^ 2 := hprod
    have h2y : 2 ∣ y := by
      have h2y2 : 2 ∣ 3 * y ^ 2 := ⟨2 * (A * B), by omega⟩
      rcases Nat.prime_two.dvd_mul.mp h2y2 with h23 | h2y2'
      · exfalso; omega
      · exact Nat.prime_two.dvd_of_dvd_pow h2y2'
    obtain ⟨y₁, hy₁⟩ := h2y
    have hy₁_pos : 0 < y₁ := by omega
    have hAB : A * B = 3 * y₁ ^ 2 := by
      rw [hy₁] at h4AB
      linarith
    have h3_dvd : 3 ∣ A ∨ 3 ∣ B := Nat.prime_three.dvd_mul.mp ⟨y₁ ^ 2, hAB⟩
    rcases h3_dvd with ⟨u, hu⟩ | ⟨v, hv⟩
    · have hu_pos : 0 < u := by omega
      have huB : u * B = y₁ ^ 2 := by
        rw [hu] at hAB
        linarith
      have hcop_uB : Nat.Coprime u B :=
        hcop_AB.coprime_dvd_left ⟨3, by rw [hu, mul_comm]⟩
      obtain ⟨t, s, ht, hs, hts_cop, hu_eq, hB_eq, hy₁_eq⟩ :=
        exists_sq_eq_of_mul_eq_sq_of_coprime hu_pos hB_pos hcop_uB huB
      have h2x : 2 * (x : ℤ) = (2 : ℤ) * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| := by
        have hx_pos : (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 = (x : ℤ) := by
          zify [hxz.le] at hA hB hu hB_eq hu_eq
          linarith
        rw [abs_of_pos (by omega)]
        linarith
      refine ⟨2, s, t, by norm_num, hs, ht, hts_cop.symm, h2x,
        by rw [hy₁, hy₁_eq]; ring, by omega, fun _ ↦ ⟨1, rfl⟩⟩
    · have hv_pos : 0 < v := by omega
      have hAv : A * v = y₁ ^ 2 := by
        rw [hv] at hAB
        linarith
      have hcop_Av : Nat.Coprime A v :=
        hcop_AB.coprime_dvd_right ⟨3, by rw [hv, mul_comm]⟩
      obtain ⟨s, t, hs, ht, hst_cop, hA_eq, hv_eq, hy₁_eq⟩ :=
        exists_sq_eq_of_mul_eq_sq_of_coprime hA_pos hv_pos hcop_Av hAv
      have h2x : 2 * (x : ℤ) = (2 : ℤ) * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| := by
        have hx_neg : (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 = -(x : ℤ) := by
          zify [hxz.le] at hA hB hv hA_eq hv_eq
          linarith
        rw [abs_of_neg (by omega)]
        linarith
      refine ⟨2, s, t, by norm_num, hs, ht, hst_cop, h2x,
        by rw [hy₁, hy₁_eq]; ring, by omega, fun _ ↦ ⟨1, rfl⟩⟩

/-- **Abdelalim–Dyani parametrization of $x^2 + 3y^2 = z^2$ (natural-number form).**
For any positive natural numbers `x, y, z` satisfying `x ^ 2 + 3 * y ^ 2 = z ^ 2`, there exist
positive natural numbers `k, s, t` with `Nat.Coprime s t` such that
`2 * x = k * |s ^ 2 - 3 * t ^ 2|`, `y = k * s * t`, `2 * z = k * (s ^ 2 + 3 * t ^ 2)`, and `k` is
even whenever `s` and `t` have opposite parity. -/
theorem exists_param_of_sq_add_three_mul_sq_eq_sq {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ^ 2 + 3 * y ^ 2 = z ^ 2) :
    ∃ k s t : ℕ, 0 < k ∧ 0 < s ∧ 0 < t ∧ Nat.Coprime s t ∧
      2 * (x : ℤ) = (k : ℤ) * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| ∧
      y = k * s * t ∧
      2 * z = k * (s ^ 2 + 3 * t ^ 2) ∧
      (¬ (Even s ↔ Even t) → Even k) := by
  let g := x.gcd y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgy : g ∣ y := Nat.gcd_dvd_right x y
  have hgz : g ∣ z := by
    have hg2z2 : g ^ 2 ∣ z ^ 2 := by
      rw [← h]
      exact dvd_add (pow_dvd_pow_of_dvd hgx 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgy 2) 3)
    exact (Nat.pow_dvd_pow_iff (by norm_num)).mp hg2z2
  obtain ⟨x₀, hx₀_eq⟩ := hgx
  obtain ⟨y₀, hy₀_eq⟩ := hgy
  obtain ⟨z₀, hz₀_eq⟩ := hgz
  have hcop : Nat.Coprime x₀ y₀ := by
    have hx₀' : x₀ = x / g := by rw [hx₀_eq, Nat.mul_div_cancel_left _ hg_pos]
    have hy₀' : y₀ = y / g := by rw [hy₀_eq, Nat.mul_div_cancel_left _ hg_pos]
    rw [hx₀', hy₀']
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have heq₀ : x₀ ^ 2 + 3 * y₀ ^ 2 = z₀ ^ 2 := by
    have hmul : g ^ 2 * (x₀ ^ 2 + 3 * y₀ ^ 2) = g ^ 2 * z₀ ^ 2 := by
      calc g ^ 2 * (x₀ ^ 2 + 3 * y₀ ^ 2) = (g * x₀) ^ 2 + 3 * (g * y₀) ^ 2 := by ring
        _ = x ^ 2 + 3 * y ^ 2 := by rw [← hx₀_eq, ← hy₀_eq]
        _ = z ^ 2 := h
        _ = (g * z₀) ^ 2 := by rw [hz₀_eq]
        _ = g ^ 2 * z₀ ^ 2 := by ring
    exact Nat.mul_left_cancel (pow_pos hg_pos 2) hmul
  have hx₀_pos : 0 < x₀ := Nat.pos_of_mul_pos_left (hx₀_eq ▸ hx)
  have hy₀_pos : 0 < y₀ := Nat.pos_of_mul_pos_left (hy₀_eq ▸ hy)
  have hz₀_pos : 0 < z₀ := Nat.pos_of_mul_pos_left (hz₀_eq ▸ hz)
  obtain ⟨k₀, s, t, hk₀, hs, ht, hst_cop, h2x₀, hy₀', h2z₀, hpar⟩ :=
    exists_param_of_sq_add_three_mul_sq_eq_sq_coprime hx₀_pos hy₀_pos hz₀_pos hcop heq₀
  refine ⟨g * k₀, s, t, mul_pos hg_pos hk₀, hs, ht, hst_cop, ?_, ?_, ?_, ?_⟩
  · rw [hx₀_eq]
    push_cast
    calc 2 * ((g : ℤ) * (x₀ : ℤ))
      _ = (g : ℤ) * (2 * (x₀ : ℤ)) := by ring
      _ = (g : ℤ) * ((k₀ : ℤ) * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2|) := by rw [h2x₀]
      _ = ((g * k₀ : ℕ) : ℤ) * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| := by push_cast; ring
  · rw [hy₀_eq, hy₀']; ring
  · rw [hz₀_eq]
    calc 2 * (g * z₀) = g * (2 * z₀) := by ring
      _ = g * (k₀ * (s ^ 2 + 3 * t ^ 2)) := by rw [h2z₀]
      _ = g * k₀ * (s ^ 2 + 3 * t ^ 2) := by ring
  · intro hdiff
    exact Nat.even_mul.mpr (Or.inr (hpar hdiff))

/-- **Abdelalim–Dyani parametrization of $x^2 + 3y^2 = z^2$ (integer form).**
For any positive integers `x, y, z : ℤ` satisfying `x ^ 2 + 3 * y ^ 2 = z ^ 2`, there exist
positive integers `k, s, t : ℤ` with `IsCoprime s t` such that
`2 * x = k * |s ^ 2 - 3 * t ^ 2|`, `y = k * s * t`, `2 * z = k * (s ^ 2 + 3 * t ^ 2)`, and `k` is
even whenever `s` and `t` have opposite parity. -/
theorem exists_param_of_sq_add_three_mul_sq_eq_sq_int {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ^ 2 + 3 * y ^ 2 = z ^ 2) :
    ∃ k s t : ℤ, 0 < k ∧ 0 < s ∧ 0 < t ∧ IsCoprime s t ∧
      2 * x = k * |s ^ 2 - 3 * t ^ 2| ∧
      y = k * s * t ∧
      2 * z = k * (s ^ 2 + 3 * t ^ 2) ∧
      (¬ (Even s ↔ Even t) → Even k) := by
  have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hy' : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
  have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  have hnat : x.toNat ^ 2 + 3 * y.toNat ^ 2 = z.toNat ^ 2 := by
    zify
    rw [hx', hy', hz']
    exact h
  obtain ⟨k, s, t, hk, hs, ht, hcop, h2x, hy_eq, h2z, hpar⟩ :=
    exists_param_of_sq_add_three_mul_sq_eq_sq (by omega) (by omega) (by omega) hnat
  refine ⟨(k : ℤ), (s : ℤ), (t : ℤ), by omega, by omega, by omega,
    Int.isCoprime_iff_nat_coprime.mpr hcop, ?_, ?_, ?_, ?_⟩
  · simpa [hx'] using h2x
  · have hy_nat : (y.toNat : ℤ) = (k : ℤ) * (s : ℤ) * (t : ℤ) := by exact_mod_cast hy_eq
    rwa [hy'] at hy_nat
  · have hz_nat : 2 * (z.toNat : ℤ) = (k : ℤ) * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) := by
      exact_mod_cast h2z
    rwa [hz'] at hz_nat
  · intro hdiff
    have hdiff_nat : ¬ (Even s ↔ Even t) := by
      simpa [Int.even_natCast] using hdiff
    exact (Int.even_natCast k).mpr (hpar hdiff_nat)

end PaperLib.Rosenberger
