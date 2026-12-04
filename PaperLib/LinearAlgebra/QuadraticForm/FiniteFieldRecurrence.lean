module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-Class Counting Formulas and Recurrences for Finite-Field Quadratic Forms

Closed-form natural-number and rational formulas for the counts of odd-corank and signed
even-corank quadratic forms on `Fin m → F` (`q = |F|`), together with their two-step hyperplane
recurrence identities over `ℚ` and exact-division bridges back to `ℕ`.

## Main declarations

- `QuadraticForm.quadFormOddRankCount`, `QuadraticForm.quadFormOddRankCount_def`: natural-number
  count of odd-corank (`2 * ℓ + 1`) quadratic forms.
- `QuadraticForm.quadFormMidpointCount`, `QuadraticForm.quadFormMidpointCount_def`,
  `QuadraticForm.quadFormMidpointCount_eq_add_sum`: total count of midpoint-weight quadratic forms.
- `QuadraticForm.quadFormOffMidpointCount`, `QuadraticForm.quadFormOffMidpointCount_def`:
  natural-number count of signed even-corank (`2 * j`, sign `τ ∈ {1, -1}`) quadratic forms.
- `QuadraticForm.quadFormOddRankRat`, `QuadraticForm.quadFormOddRankRat_def`,
  `QuadraticForm.quadFormOffMidpointRat`, `QuadraticForm.quadFormOffMidpointRat_def`:
  rational-valued versions of the closed-form rank-class formulas.
- `QuadraticForm.quadFormOddRankRat_succ_zero`, `QuadraticForm.quadFormOddRankRat_succ_pos`,
  `QuadraticForm.quadFormOffMidpointRat_succ_one`,
  `QuadraticForm.quadFormOffMidpointRat_succ_ge_two`: hyperplane recurrence identities over `ℚ`.
- `QuadraticForm.nat_eq_quadFormOddRankCount_of_rat`,
  `QuadraticForm.nat_eq_quadFormOffMidpointCount_of_rat`: exact-division lifts from `ℚ` to `ℕ`.
-/

public section

open Finset

namespace QuadraticForm

/-- Number of quadratic forms on `Fin m → F` (`q = |F|`) of odd radical corank `2 * ℓ + 1`. -/
def quadFormOddRankCount (q m ℓ : ℕ) : ℕ :=
  if 2 * ℓ + 1 ≤ m then
    q ^ (ℓ ^ 2 + ℓ) * (∏ i ∈ Finset.Icc (m - 2 * ℓ) m, (q ^ i - 1)) /
      (∏ i ∈ Finset.Icc 1 ℓ, (q ^ (2 * i) - 1))
  else 0

/-- Definitional unfolding of `QuadraticForm.quadFormOddRankCount`. -/
theorem quadFormOddRankCount_def (q m ℓ : ℕ) :
    quadFormOddRankCount q m ℓ =
      if 2 * ℓ + 1 ≤ m then
        q ^ (ℓ ^ 2 + ℓ) * (∏ i ∈ Finset.Icc (m - 2 * ℓ) m, (q ^ i - 1)) /
          (∏ i ∈ Finset.Icc 1 ℓ, (q ^ (2 * i) - 1))
      else 0 := by rfl

/-- Vanishing of `quadFormOddRankCount q m ℓ` when `m < 2 * ℓ + 1`. -/
@[simp]
theorem quadFormOddRankCount_of_lt {q m ℓ : ℕ} (h : m < 2 * ℓ + 1) :
    quadFormOddRankCount q m ℓ = 0 := by
  rw [quadFormOddRankCount_def]; simp [Nat.not_le.mpr h]

/-- Total number of quadratic forms on `Fin m → F` (`q = |F|`) of midpoint Hamming weight
`q ^ m - q ^ (m - 1)` (all odd radical coranks `2 * ℓ + 1 ≤ m`). -/
def quadFormMidpointCount (q m : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range ((m + 1) / 2), quadFormOddRankCount q m ℓ

/-- Definitional unfolding of `QuadraticForm.quadFormMidpointCount`. -/
theorem quadFormMidpointCount_def (q m : ℕ) :
    quadFormMidpointCount q m =
      ∑ ℓ ∈ Finset.range ((m + 1) / 2), quadFormOddRankCount q m ℓ := by rfl

/-- In dimension `0`, there are zero midpoint quadratic forms. -/
@[simp]
theorem quadFormMidpointCount_zero (q : ℕ) : quadFormMidpointCount q 0 = 0 := by
  simp [quadFormMidpointCount]

/-- Split `quadFormMidpointCount q m` (`1 ≤ m`) into the rank-`1` term `q ^ m - 1` plus the sum
over `1 ≤ ℓ ≤ (m - 1) / 2`. -/
theorem quadFormMidpointCount_eq_add_sum {q m : ℕ} (hm : 1 ≤ m) :
    quadFormMidpointCount q m =
      (q ^ m - 1) + ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2), quadFormOddRankCount q m ℓ := by
  have hr : Finset.range ((m + 1) / 2) = insert 0 (Finset.Icc 1 ((m - 1) / 2)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [quadFormMidpointCount_def, hr, Finset.sum_insert (by simp)]
  congr 1
  simp [quadFormOddRankCount_def, hm]

/-- Number of signed even-corank quadratic forms on `Fin m → F` (`q = |F|`) of radical corank
`2 * j` (`1 ≤ j`, `2 * j ≤ m`) and sign `τ ∈ {1, -1}`. -/
def quadFormOffMidpointCount (q m j : ℕ) (τ : ℤ) : ℕ :=
  if 1 ≤ j ∧ 2 * j ≤ m then
    q ^ (j ^ 2) * (if τ = 1 then q ^ j + 1 else if τ = -1 then q ^ j - 1 else 0) *
      (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (q ^ i - 1)) /
      (2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1))
  else 0

/-- Definitional unfolding of `QuadraticForm.quadFormOffMidpointCount`. -/
theorem quadFormOffMidpointCount_def (q m j : ℕ) (τ : ℤ) :
    quadFormOffMidpointCount q m j τ =
      if 1 ≤ j ∧ 2 * j ≤ m then
        q ^ (j ^ 2) * (if τ = 1 then q ^ j + 1 else if τ = -1 then q ^ j - 1 else 0) *
          (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (q ^ i - 1)) /
          (2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1))
      else 0 := by rfl

/-- Vanishing of `quadFormOffMidpointCount` at `j = 0`. -/
@[simp]
theorem quadFormOffMidpointCount_zero_j (q m : ℕ) (τ : ℤ) :
    quadFormOffMidpointCount q m 0 τ = 0 := by
  simp [quadFormOffMidpointCount]

/-- Vanishing of `quadFormOffMidpointCount` when `m < 2 * j`. -/
@[simp]
theorem quadFormOffMidpointCount_of_lt {q m j : ℕ} (τ : ℤ) (h : m < 2 * j) :
    quadFormOffMidpointCount q m j τ = 0 := by
  rw [quadFormOffMidpointCount_def]; simp [Nat.not_le.mpr h]

/-- Rational-valued closed form corresponding to `quadFormOddRankCount`. -/
def quadFormOddRankRat (q : ℚ) (m ℓ : ℕ) : ℚ :=
  if 2 * ℓ + 1 ≤ m then
    q ^ (ℓ ^ 2 + ℓ) * (∏ i ∈ Finset.Icc (m - 2 * ℓ) m, (q ^ i - 1)) /
      (∏ i ∈ Finset.Icc 1 ℓ, (q ^ (2 * i) - 1))
  else 0

/-- Definitional unfolding of `QuadraticForm.quadFormOddRankRat`. -/
theorem quadFormOddRankRat_def (q : ℚ) (m ℓ : ℕ) :
    quadFormOddRankRat q m ℓ =
      if 2 * ℓ + 1 ≤ m then
        q ^ (ℓ ^ 2 + ℓ) * (∏ i ∈ Finset.Icc (m - 2 * ℓ) m, (q ^ i - 1)) /
          (∏ i ∈ Finset.Icc 1 ℓ, (q ^ (2 * i) - 1))
      else 0 := by rfl

/-- Vanishing of `quadFormOddRankRat q m ℓ` when `m < 2 * ℓ + 1`. -/
@[simp]
theorem quadFormOddRankRat_of_lt {q : ℚ} {m ℓ : ℕ} (h : m < 2 * ℓ + 1) :
    quadFormOddRankRat q m ℓ = 0 := by
  rw [quadFormOddRankRat_def]; simp [Nat.not_le.mpr h]

/-- Rational-valued closed form corresponding to `quadFormOffMidpointCount`. -/
def quadFormOffMidpointRat (q : ℚ) (m j : ℕ) (τ : ℤ) : ℚ :=
  if 1 ≤ j ∧ 2 * j ≤ m then
    q ^ (j ^ 2) * (q ^ j + τ) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (q ^ i - 1)) /
      (2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1))
  else 0

/-- Definitional unfolding of `QuadraticForm.quadFormOffMidpointRat`. -/
theorem quadFormOffMidpointRat_def (q : ℚ) (m j : ℕ) (τ : ℤ) :
    quadFormOffMidpointRat q m j τ =
      if 1 ≤ j ∧ 2 * j ≤ m then
        q ^ (j ^ 2) * (q ^ j + τ) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (q ^ i - 1)) /
          (2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1))
      else 0 := by rfl

/-- Vanishing of `quadFormOffMidpointRat` at `j = 0`. -/
@[simp]
theorem quadFormOffMidpointRat_zero_j (q : ℚ) (m : ℕ) (τ : ℤ) :
    quadFormOffMidpointRat q m 0 τ = 0 := by
  simp [quadFormOffMidpointRat]

/-- Vanishing of `quadFormOffMidpointRat` when `m < 2 * j`. -/
@[simp]
theorem quadFormOffMidpointRat_of_lt {q : ℚ} {m j : ℕ} (τ : ℤ) (h : m < 2 * j) :
    quadFormOffMidpointRat q m j τ = 0 := by
  rw [quadFormOffMidpointRat_def]; simp [Nat.not_le.mpr h]

private lemma prod_Icc_bot {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a ≤ b) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc a b, f k = f a * ∏ k ∈ Finset.Icc (a + 1) b, f k := by
  have h : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.prod_insert (by simp)]

private lemma rat_pow_two_sub_one_pos {q : ℚ} (hq : 2 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    0 < q ^ (2 * i) - 1 := by
  have h1 : (1 : ℚ) < q := by linarith
  have h2 : (1 : ℚ) < q ^ (2 * i) := one_lt_pow₀ h1 (by omega)
  linarith

private lemma rat_prod_den_ne_zero {q : ℚ} (hq : 2 ≤ q) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1)) ≠ 0 :=
  ne_of_gt <| Finset.prod_pos fun _ hi ↦ rat_pow_two_sub_one_pos hq (Finset.mem_Icc.mp hi).1

/-- Base rational recurrence (`ℓ = 0`) for `quadFormOddRankRat`. -/
theorem quadFormOddRankRat_succ_zero (q : ℚ) (m : ℕ) :
    (q - 1) + quadFormOddRankRat q m 0 * q = quadFormOddRankRat q (m + 1) 0 := by
  dsimp only [quadFormOddRankRat]
  rcases m with _ | m
  · simp
  · split_ifs <;> first | omega | (simp; ring)

/-- Inductive rational recurrence (`1 ≤ ℓ`) for `quadFormOddRankRat`. -/
theorem quadFormOddRankRat_succ_pos {q : ℚ} (hq : 2 ≤ q) (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    quadFormOddRankRat q m (ℓ - 1) * ((q ^ m - q ^ (2 * ℓ - 1)) * q) +
      (quadFormOffMidpointRat q m ℓ 1 + quadFormOffMidpointRat q m ℓ (-1)) *
        (q ^ (2 * ℓ) * (q - 1)) +
      quadFormOddRankRat q m ℓ * q ^ (2 * ℓ + 1) = quadFormOddRankRat q (m + 1) ℓ := by
  by_cases hm : 2 * ℓ ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓ).symm⟩
    obtain ⟨s, hs⟩ : ∃ s, m = 2 * k + 2 + s := ⟨m - (2 * k + 2), by omega⟩
    subst hs
    set P := ∏ i ∈ Finset.Icc (s + 2) (2 * k + 2 + s), (q ^ i - 1)
    set D' := ∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1)
    have hD'_ne : D' ≠ 0 := rat_prod_den_ne_zero hq k
    have hd_last : q ^ (2 * (k + 1)) - 1 ≠ 0 := ne_of_gt (rat_pow_two_sub_one_pos hq (by omega))
    have hD : (∏ i ∈ Finset.Icc 1 (k + 1), (q ^ (2 * i) - 1)) =
        D' * (q ^ (2 * (k + 1)) - 1) :=
      Finset.prod_Icc_succ_top (by omega) (fun i ↦ q ^ (2 * i) - 1)
    have hO1 : quadFormOddRankRat q (2 * k + 2 + s) k = q ^ (k ^ 2 + k) * P / D' := by
      dsimp only [quadFormOddRankRat]; split_ifs
      · simp only [show 2 * k + 2 + s - 2 * k = s + 2 by omega]; rfl
      · omega
    have hE : ∀ τ : ℤ, quadFormOffMidpointRat q (2 * k + 2 + s) (k + 1) τ =
        q ^ ((k + 1) ^ 2) * (q ^ (k + 1) + τ) * ((q ^ (s + 1) - 1) * P) /
          (2 * (D' * (q ^ (2 * (k + 1)) - 1))) := fun τ ↦ by
      dsimp only [quadFormOffMidpointRat]; split_ifs
      · rw [hD, show 2 * k + 2 + s - 2 * (k + 1) + 1 = s + 1 by omega, prod_Icc_bot (by omega)]
      · omega
    have hO2 : quadFormOddRankRat q (2 * k + 2 + s) (k + 1) =
        q ^ ((k + 1) ^ 2 + (k + 1)) * ((q ^ s - 1) * ((q ^ (s + 1) - 1) * P)) /
          (D' * (q ^ (2 * (k + 1)) - 1)) := by
      dsimp only [quadFormOddRankRat]; split_ifs with hm'
      · rw [hD, show 2 * k + 2 + s - 2 * (k + 1) = s by omega,
          prod_Icc_bot (by omega), prod_Icc_bot (by omega)]
      · have hs0 : s = 0 := by omega
        subst hs0; simp
    have hRHS : quadFormOddRankRat q (2 * k + 2 + s + 1) (k + 1) =
        q ^ ((k + 1) ^ 2 + (k + 1)) * ((q ^ (s + 1) - 1) * P * (q ^ (2 * k + 3 + s) - 1)) /
          (D' * (q ^ (2 * (k + 1)) - 1)) := by
      dsimp only [quadFormOddRankRat]; split_ifs
      · rw [hD, show 2 * k + 2 + s + 1 - 2 * (k + 1) = s + 1 by omega,
          show 2 * k + 2 + s + 1 = (2 * k + 2 + s) + 1 by omega,
          Finset.prod_Icc_succ_top (by omega), prod_Icc_bot (by omega),
          show 2 * k + 2 + s + 1 = 2 * k + 3 + s by omega]
      · omega
    rw [show (k + 1) - 1 = k by omega, hO1, hE 1, hE (-1), hO2, hRHS,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    field_simp [hD'_ne, hd_last]
    rw [show (k + 1) ^ 2 + (k + 1) = (k ^ 2 + k) + (2 * k + 2) by ring,
      show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring,
      show 2 * (k + 1) = 2 * k + 2 by ring,
      show 2 * k + 2 + s = s + (2 * k + 2) by ring,
      show 2 * k + 3 + s = s + (2 * k + 3) by ring]
    simp only [pow_add, pow_succ, pow_zero, one_mul, Int.cast_one, Int.cast_neg]; ring
  · dsimp only [quadFormOddRankRat, quadFormOffMidpointRat]
    by_cases hm1 : 2 * ℓ - 1 ≤ m
    · have hm_eq : m = 2 * ℓ - 1 := by omega
      subst hm_eq
      split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | ring

/-- Base rational recurrence (`j = 1`) for `quadFormOffMidpointRat`. -/
theorem quadFormOffMidpointRat_succ_one {q : ℚ} (hq : 2 ≤ q) (m : ℕ) {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1) :
    (if τ = 1 then (q ^ m - 1) * q else 0) + quadFormOffMidpointRat q m 1 τ * q ^ 2 +
      quadFormOddRankRat q m 0 * (q * (q - 1) / 2) =
      quadFormOffMidpointRat q (m + 1) 1 τ := by
  rcases m with _ | m
  · dsimp only [quadFormOddRankRat, quadFormOffMidpointRat]; simp
  · have hd_ne : q ^ 2 - 1 ≠ 0 := by
      simpa using ne_of_gt (rat_pow_two_sub_one_pos hq (le_rfl : 1 ≤ 1))
    have hO : quadFormOddRankRat q (m + 1) 0 = q ^ (m + 1) - 1 := by
      dsimp only [quadFormOddRankRat]; split_ifs
      · simp
      · omega
    have hE : quadFormOffMidpointRat q (m + 1) 1 τ =
        q * (q + τ) * ((q ^ m - 1) * (q ^ (m + 1) - 1)) / (2 * (q ^ 2 - 1)) := by
      dsimp only [quadFormOffMidpointRat]; split_ifs with hm2
      · rw [show m + 1 - 2 * 1 + 1 = m by omega, prod_Icc_bot (by omega),
          Finset.Icc_self, Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton]; ring
      · have hm0 : m = 0 := by omega
        subst hm0; simp
    have hRHS : quadFormOffMidpointRat q (m + 2) 1 τ =
        q * (q + τ) * ((q ^ (m + 1) - 1) * (q ^ (m + 2) - 1)) / (2 * (q ^ 2 - 1)) := by
      dsimp only [quadFormOffMidpointRat]; split_ifs
      · rw [show m + 1 + 1 - 2 * 1 + 1 = m + 1 by omega, prod_Icc_bot (by omega),
          show m + 1 + 1 = m + 2 by omega,
          Finset.Icc_self, Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton]; ring
      · omega
    rw [hO, hE, hRHS]
    rcases hτ with rfl | rfl <;>
      simp only [↓reduceIte, show (-1 : ℤ) = 1 ↔ False by decide, Int.cast_one, Int.cast_neg,
        pow_succ] <;> field_simp [hd_ne] <;> ring

/-- Inductive rational recurrence (`2 ≤ j`) for `quadFormOffMidpointRat`. -/
theorem quadFormOffMidpointRat_succ_ge_two {q : ℚ} (hq : 2 ≤ q) (m : ℕ) {j : ℕ} (hj : 2 ≤ j)
    (τ : ℤ) :
    quadFormOffMidpointRat q m (j - 1) τ * ((q ^ m - q ^ (2 * j - 2)) * q) +
      quadFormOffMidpointRat q m j τ * q ^ (2 * j) +
      quadFormOddRankRat q m (j - 1) * (q ^ (2 * j - 2) * (q * (q - 1) / 2)) =
      quadFormOffMidpointRat q (m + 1) j τ := by
  by_cases hm : 2 * j - 1 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, m = 2 * k + 3 + s := ⟨m - (2 * k + 3), by omega⟩
    subst hs
    set P := ∏ i ∈ Finset.Icc (s + 2) (2 * k + 3 + s), (q ^ i - 1)
    set D' := ∏ i ∈ Finset.Icc 1 (k + 1), (q ^ (2 * i) - 1)
    have hD'_ne : D' ≠ 0 := rat_prod_den_ne_zero hq (k + 1)
    have hd_last : q ^ (2 * (k + 2)) - 1 ≠ 0 := ne_of_gt (rat_pow_two_sub_one_pos hq (by omega))
    have hD : (∏ i ∈ Finset.Icc 1 (k + 2), (q ^ (2 * i) - 1)) =
        D' * (q ^ (2 * (k + 2)) - 1) :=
      Finset.prod_Icc_succ_top (by omega) (fun i ↦ q ^ (2 * i) - 1)
    have hE1 : quadFormOffMidpointRat q (2 * k + 3 + s) (k + 1) τ =
        q ^ ((k + 1) ^ 2) * (q ^ (k + 1) + τ) * P / (2 * D') := by
      dsimp only [quadFormOffMidpointRat]; split_ifs
      · simp only [show 2 * k + 3 + s - 2 * (k + 1) + 1 = s + 2 by omega]; rfl
      · omega
    have hO : quadFormOddRankRat q (2 * k + 3 + s) (k + 1) =
        q ^ ((k + 1) ^ 2 + (k + 1)) * ((q ^ (s + 1) - 1) * P) / D' := by
      dsimp only [quadFormOddRankRat]; split_ifs
      · rw [show 2 * k + 3 + s - 2 * (k + 1) = s + 1 by omega, prod_Icc_bot (by omega)]
      · omega
    have hE2 : quadFormOffMidpointRat q (2 * k + 3 + s) (k + 2) τ =
        q ^ ((k + 2) ^ 2) * (q ^ (k + 2) + τ) * ((q ^ s - 1) * ((q ^ (s + 1) - 1) * P)) /
          (2 * (D' * (q ^ (2 * (k + 2)) - 1))) := by
      dsimp only [quadFormOffMidpointRat]; split_ifs with hm'
      · rw [hD, show 2 * k + 3 + s - 2 * (k + 2) + 1 = s by omega,
          prod_Icc_bot (by omega), prod_Icc_bot (by omega)]
      · have hs0 : s = 0 := by omega
        subst hs0; simp
    have hRHS : quadFormOffMidpointRat q (2 * k + 3 + s + 1) (k + 2) τ =
        q ^ ((k + 2) ^ 2) * (q ^ (k + 2) + τ) *
          ((q ^ (s + 1) - 1) * P * (q ^ (2 * k + 4 + s) - 1)) /
          (2 * (D' * (q ^ (2 * (k + 2)) - 1))) := by
      dsimp only [quadFormOffMidpointRat]; split_ifs
      · rw [hD, show 2 * k + 3 + s + 1 - 2 * (k + 2) + 1 = s + 1 by omega,
          show 2 * k + 3 + s + 1 = (2 * k + 3 + s) + 1 by omega,
          Finset.prod_Icc_succ_top (by omega), prod_Icc_bot (by omega),
          show 2 * k + 3 + s + 1 = 2 * k + 4 + s by omega]
      · omega
    rw [show k + 2 - 1 = k + 1 by omega, hE1, hO, hE2, hRHS,
      show 2 * (k + 2) - 2 = 2 * k + 2 by omega]
    field_simp [hD'_ne, hd_last]
    rw [show 2 * (k + 2) = 2 * k + 4 by ring,
      show (k + 2) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) by ring,
      show (k + 1) ^ 2 + (k + 1) = k ^ 2 + 3 * k + 2 by ring,
      show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring,
      show 2 * k + 3 + s = s + (2 * k + 3) by ring,
      show 2 * k + 4 + s = s + (2 * k + 4) by ring]
    simp only [pow_add, pow_succ, pow_zero, one_mul]; ring
  · dsimp only [quadFormOddRankRat, quadFormOffMidpointRat]
    by_cases hm1 : 2 * j - 2 ≤ m
    · have hm_eq : m = 2 * j - 2 := by omega
      subst hm_eq
      split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | ring

/-- Exact-division bridge extracting `N = quadFormOddRankCount q m ℓ` in `ℕ` from its
rational equality over `ℚ` when `2 ≤ q`. -/
theorem nat_eq_quadFormOddRankCount_of_rat {N q m ℓ : ℕ} (hq : 2 ≤ q)
    (hN : (N : ℚ) = quadFormOddRankRat (q : ℚ) m ℓ) : N = quadFormOddRankCount q m ℓ := by
  dsimp only [quadFormOddRankRat, quadFormOddRankCount] at hN ⊢
  split_ifs at hN ⊢ with hle
  · set num := q ^ (ℓ ^ 2 + ℓ) * ∏ i ∈ Finset.Icc (m - 2 * ℓ) m, (q ^ i - 1)
    set den := ∏ i ∈ Finset.Icc 1 ℓ, (q ^ (2 * i) - 1)
    have hpow_ge : ∀ i : ℕ, 1 ≤ q ^ i := fun i ↦ Nat.one_le_pow i q (by omega)
    have hden_pos : 0 < den := Finset.prod_pos fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      have : 1 < q ^ (2 * i) := Nat.one_lt_pow (by omega) (by omega)
      omega
    have hnum_cast : (num : ℚ) =
        (q : ℚ) ^ (ℓ ^ 2 + ℓ) * ∏ i ∈ Finset.Icc (m - 2 * ℓ) m, ((q : ℚ) ^ i - 1) := by
      dsimp only [num]; push_cast
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hpow_ge i)]; simp
    have hden_cast : (den : ℚ) = ∏ i ∈ Finset.Icc 1 ℓ, ((q : ℚ) ^ (2 * i) - 1) := by
      dsimp only [den]; push_cast
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hpow_ge (2 * i))]; simp
    rw [← hnum_cast, ← hden_cast] at hN
    have hmul : N * den = num := by
      exact_mod_cast (eq_div_iff (Nat.cast_ne_zero.mpr hden_pos.ne')).mp hN
    rw [← hmul, Nat.mul_div_cancel N hden_pos]
  · exact_mod_cast hN

/-- Exact-division bridge extracting `N = quadFormOffMidpointCount q m j τ` (`τ ∈ {1, -1}`) in `ℕ`
from its rational equality over `ℚ` when `2 ≤ q`. -/
theorem nat_eq_quadFormOffMidpointCount_of_rat {N q m j : ℕ} {τ : ℤ} (hq : 2 ≤ q)
    (hτ : τ = 1 ∨ τ = -1) (hN : (N : ℚ) = quadFormOffMidpointRat (q : ℚ) m j τ) :
    N = quadFormOffMidpointCount q m j τ := by
  have hpow_ge : ∀ i : ℕ, 1 ≤ q ^ i := fun i ↦ Nat.one_le_pow i q (by omega)
  have hden_pos : 0 < 2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1) :=
    Nat.mul_pos (by omega) <| Finset.prod_pos fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      have : 1 < q ^ (2 * i) := Nat.one_lt_pow (by omega) (by omega)
      omega
  have hden_cast : ((2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1) : ℕ) : ℚ) =
      2 * ∏ i ∈ Finset.Icc 1 j, ((q : ℚ) ^ (2 * i) - 1) := by
    push_cast; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hpow_ge (2 * i))]; simp
  rcases hτ with rfl | rfl
  · by_cases hle : 1 ≤ j ∧ 2 * j ≤ m
    · dsimp only [quadFormOffMidpointRat, quadFormOffMidpointCount] at hN ⊢
      split_ifs at hN ⊢ <;> try omega
      set num := q ^ (j ^ 2) * (q ^ j + 1) * ∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (q ^ i - 1)
      set den := 2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1)
      have hnum_cast : (num : ℚ) = (q : ℚ) ^ (j ^ 2) * ((q : ℚ) ^ j + (1 : ℤ)) *
          ∏ i ∈ Finset.Icc (m - 2 * j + 1) m, ((q : ℚ) ^ i - 1) := by
        dsimp only [num]; push_cast; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hpow_ge i)]; simp
      rw [← hnum_cast, ← hden_cast] at hN
      have hmul : N * den = num := by
        exact_mod_cast (eq_div_iff (Nat.cast_ne_zero.mpr hden_pos.ne')).mp hN
      change N = num / den; rw [← hmul, Nat.mul_div_cancel N hden_pos]
    · dsimp only [quadFormOffMidpointRat, quadFormOffMidpointCount] at hN ⊢
      split_ifs at hN ⊢; exact_mod_cast hN
  · by_cases hle : 1 ≤ j ∧ 2 * j ≤ m
    · dsimp only [quadFormOffMidpointRat, quadFormOffMidpointCount] at hN ⊢
      simp only [show ((-1 : ℤ) = 1) ↔ False by decide, ↓reduceIte]
      split_ifs at hN ⊢
      set num := q ^ (j ^ 2) * (q ^ j - 1) * ∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (q ^ i - 1)
      set den := 2 * ∏ i ∈ Finset.Icc 1 j, (q ^ (2 * i) - 1)
      have hnum_cast : (num : ℚ) = (q : ℚ) ^ (j ^ 2) * ((q : ℚ) ^ j + ((-1 : ℤ) : ℚ)) *
          ∏ i ∈ Finset.Icc (m - 2 * j + 1) m, ((q : ℚ) ^ i - 1) := by
        dsimp only [num]; push_cast; rw [Nat.cast_sub (hpow_ge j)]
        congr 1
        · simp [sub_eq_add_neg]
        · exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hpow_ge i)]; simp
      rw [← hnum_cast, ← hden_cast] at hN
      have hmul : N * den = num := by
        exact_mod_cast (eq_div_iff (Nat.cast_ne_zero.mpr hden_pos.ne')).mp hN
      change N = num / den; rw [← hmul, Nat.mul_div_cancel N hden_pos]
    · dsimp only [quadFormOffMidpointRat, quadFormOffMidpointCount] at hN ⊢
      split_ifs at hN ⊢; exact_mod_cast hN

end QuadraticForm
