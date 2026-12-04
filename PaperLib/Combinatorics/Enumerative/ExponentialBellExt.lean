module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.LinearCombination

/-!
# Partial and Complete Exponential Bell Polynomials

This module develops the algebraic and enumerative theory of the *partial* and *complete
exponential Bell polynomials* $B_{n, k}(x_1, \dots, x_{n-k+1})$ and $B_n(x_1, \dots, x_n)$ over
arbitrary commutative semirings, together with the sub-leading Bell remainder
$B_n^{\mathrm{rem}}(x)$ and the factorial and partition-multiplicity bridges to partial ordinary
Bell polynomials over characteristic-zero fields.

## Main declarations

- `Combinatorics.partialExpBell`, `Combinatorics.partialExpBell_def`,
  `Combinatorics.partialExpBell_zero_zero`, `Combinatorics.partialExpBell_succ_zero`,
  `Combinatorics.partialExpBell_zero_succ`, `Combinatorics.partialExpBell_succ_succ`,
  `Combinatorics.partialExpBell_eq_zero_of_lt`, `Combinatorics.partialExpBell_self`,
  `Combinatorics.partialExpBell_one`, `Combinatorics.partialExpBell_congr`,
  `Combinatorics.partialExpBell_smul`, `Combinatorics.map_partialExpBell`:
  triangular recurrence definition, boundary/diagonal/first-column evaluations, sharp support
  congruence, homogeneity, and ring homomorphism compatibility over commutative semirings.
- `Combinatorics.completeExpBell`, `Combinatorics.completeExpBell_def`,
  `Combinatorics.completeExpBell_zero`, `Combinatorics.completeExpBell_one`,
  `Combinatorics.completeExpBell_two`, `Combinatorics.completeExpBell_three`,
  `Combinatorics.completeExpBell_succ`, `Combinatorics.completeExpBell_eq_add_sum`,
  `Combinatorics.completeExpBell_congr`, `Combinatorics.map_completeExpBell`,
  `Combinatorics.completeExpBellRem`, `Combinatorics.completeExpBellRem_def`,
  `Combinatorics.completeExpBellRem_zero`, `Combinatorics.completeExpBellRem_one`,
  `Combinatorics.completeExpBell_eq_add_rem`, `Combinatorics.completeExpBellRem_two`,
  `Combinatorics.completeExpBellRem_three`, `Combinatorics.completeExpBellRem_congr`,
  `Combinatorics.map_completeExpBellRem`:
  complete exponential Bell polynomials, low-order evaluations, complete recurrence, leading-term
  decomposition $B_n(x) = x_n + B_n^{\mathrm{rem}}(x)$, and strict sub-leading support congruence.
- `Combinatorics.partialExpBell_eq_factorial_div_mul_ordBellPoly`,
  `Combinatorics.partialExpBell_eq_sum_multiplicity`:
  factorial bridge to `ordBellPoly` and explicit partition-multiplicity sum over any
  characteristic-zero field.
-/

public section

namespace Combinatorics

/-! ### Partial and complete exponential Bell polynomials over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The partial exponential Bell polynomial $B_{n, k}(x_1, \dots, x_{n-k+1})$ evaluated on a
$1$-indexed sequence `x : ℕ → R` (with `x 0` unused), defined recursively by
$B_{0, 0}(x) = 1$, $B_{n+1, 0}(x) = B_{0, k+1}(x) = 0$, and
$B_{n+1, k+1}(x) = \sum_{j=0}^{n} \binom{n}{j} x_{j+1} B_{n-j, k}(x)$. -/
def partialExpBell : ℕ → ℕ → (ℕ → R) → R
  | 0, 0, _ => 1
  | _ + 1, 0, _ => 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, x =>
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * partialExpBell (n - j) k x

/-- Definitional pattern-matching unfolding of `partialExpBell`. -/
theorem partialExpBell_def (n k : ℕ) (x : ℕ → R) :
    partialExpBell n k x =
      match n, k with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, _ + 1 => 0
      | m + 1, l + 1 =>
        ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * x (j + 1) * partialExpBell (m - j) l x := by
  cases n <;> cases k <;> rfl

/-- Base value $B_{0, 0}(x) = 1$. -/
theorem partialExpBell_zero_zero (x : ℕ → R) : partialExpBell 0 0 x = 1 := by rfl

/-- Boundary vanishing $B_{n + 1, 0}(x) = 0$. -/
@[simp] theorem partialExpBell_succ_zero (n : ℕ) (x : ℕ → R) :
    partialExpBell (n + 1) 0 x = 0 := by rfl

/-- Boundary vanishing $B_{0, k + 1}(x) = 0$. -/
@[simp] theorem partialExpBell_zero_succ (k : ℕ) (x : ℕ → R) :
    partialExpBell 0 (k + 1) x = 0 := by rfl

/-- Triangular recurrence formula for $B_{n + 1, k + 1}(x)$. -/
theorem partialExpBell_succ_succ (n k : ℕ) (x : ℕ → R) :
    partialExpBell (n + 1) (k + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * partialExpBell (n - j) k x := by
  rfl

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem partialExpBell_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    partialExpBell n k x = 0 := by
  induction k generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    cases n with
    | zero => exact partialExpBell_zero_succ k x
    | succ n =>
      rw [partialExpBell_succ_succ]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ih (by omega), mul_zero]

/-- Diagonal evaluation: $B_{n, n}(x) = x_1^n$. -/
@[simp] theorem partialExpBell_self (n : ℕ) (x : ℕ → R) :
    partialExpBell n n x = x 1 ^ n := by
  induction n with
  | zero => rw [partialExpBell_zero_zero, pow_zero]
  | succ n ih =>
    rw [partialExpBell_succ_succ, Finset.sum_eq_single 0]
    · simp [ih, pow_succ']
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [partialExpBell_eq_zero_of_lt (by omega), mul_zero]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- First-column evaluation: $B_{n, 1}(x) = x_n$ for $n \ge 1$. -/
theorem partialExpBell_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    partialExpBell n 1 x = x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [partialExpBell_succ_succ, Finset.sum_eq_single m]
  · simp
  · intro j hj hjm
    rw [Finset.mem_range] at hj
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - j by omega)
    rw [hr, partialExpBell_succ_zero, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Sharp support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_{n - k + 1}$. -/
theorem partialExpBell_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    partialExpBell n k x = partialExpBell n k y := by
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hkn : k ≤ n
      · rw [partialExpBell_succ_succ, partialExpBell_succ_succ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        by_cases hjk : n - j < k
        · rw [partialExpBell_eq_zero_of_lt hjk, partialExpBell_eq_zero_of_lt hjk,
            mul_zero, mul_zero]
        · have hx : x (j + 1) = y (j + 1) := h (j + 1) (Nat.succ_pos j) (by omega)
          have hsub : partialExpBell (n - j) k x = partialExpBell (n - j) k y :=
            ih fun m hm1 hm2 ↦ h m hm1 (by omega)
          rw [hx, hsub]
      · rw [partialExpBell_eq_zero_of_lt (by omega), partialExpBell_eq_zero_of_lt (by omega)]

/-- Homogeneity in the variable sequence: $B_{n, k}(c x) = c^k B_{n, k}(x)$. -/
theorem partialExpBell_smul (n k : ℕ) (c : R) (x : ℕ → R) :
    partialExpBell n k (fun j ↦ c * x j) = c ^ k * partialExpBell n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [partialExpBell_succ_succ, partialExpBell_succ_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih, pow_succ']; ring

/-- Ring homomorphism compatibility of `partialExpBell`. -/
theorem map_partialExpBell {S : Type*} [CommSemiring S] (f : R →+* S) (n k : ℕ) (x : ℕ → R) :
    f (partialExpBell n k x) = partialExpBell n k (fun m ↦ f (x m)) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [partialExpBell_succ_succ, partialExpBell_succ_succ, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ih]

private theorem partialExpBell_three_two (x : ℕ → R) :
    partialExpBell 3 2 x = 3 * x 1 * x 2 := by
  rw [partialExpBell_succ_succ, show Finset.range 3 = {0, 1, 2} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [show (2 - 0 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl]
  rw [partialExpBell_one (by decide), partialExpBell_self, partialExpBell_zero_succ]
  norm_num; ring

/-- The complete exponential Bell polynomial $B_n(x_1, \dots, x_n) = \sum_{k=0}^{n} B_{n, k}(x)$
over any commutative semiring. -/
def completeExpBell (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.range (n + 1), partialExpBell n k x

/-- Definitional unfolding of `completeExpBell`. -/
theorem completeExpBell_def (n : ℕ) (x : ℕ → R) :
    completeExpBell n x = ∑ k ∈ Finset.range (n + 1), partialExpBell n k x := by rfl

/-- Zeroth complete exponential Bell polynomial: $B_0(x) = 1$. -/
@[simp] theorem completeExpBell_zero (x : ℕ → R) : completeExpBell 0 x = 1 := by
  simp [completeExpBell]

/-- First complete exponential Bell polynomial: $B_1(x) = x_1$. -/
@[simp] theorem completeExpBell_one (x : ℕ → R) : completeExpBell 1 x = x 1 := by
  rw [completeExpBell, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Second complete exponential Bell polynomial: $B_2(x) = x_1^2 + x_2$. -/
theorem completeExpBell_two (x : ℕ → R) : completeExpBell 2 x = x 1 ^ 2 + x 2 := by
  rw [completeExpBell, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [partialExpBell_succ_zero, partialExpBell_one (by decide), partialExpBell_self]
  ring

/-- Third complete exponential Bell polynomial: $B_3(x) = x_1^3 + 3 x_1 x_2 + x_3$. -/
theorem completeExpBell_three (x : ℕ → R) :
    completeExpBell 3 x = x 1 ^ 3 + 3 * x 1 * x 2 + x 3 := by
  rw [completeExpBell, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [partialExpBell_succ_zero, partialExpBell_one (by decide),
    partialExpBell_three_two, partialExpBell_self]
  ring

/-- Complete exponential Bell recurrence:
$B_{n+1}(x) = \sum_{j=0}^{n} \binom{n}{j} x_{j+1} B_{n-j}(x)$. -/
theorem completeExpBell_succ (n : ℕ) (x : ℕ → R) :
    completeExpBell (n + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * completeExpBell (n - j) x := by
  rw [completeExpBell_def, Finset.sum_range_succ', partialExpBell_succ_zero, add_zero]
  simp_rw [partialExpBell_succ_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.mul_sum, completeExpBell_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_
  rw [Finset.mem_range] at hk hknot
  exact partialExpBell_eq_zero_of_lt (by omega) x

/-- Leading-term decomposition of the complete exponential Bell polynomial:
for $n \ge 1$, $B_n(x) = x_n + \sum_{k=2}^{n} B_{n, k}(x)$. -/
theorem completeExpBell_eq_add_sum {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    completeExpBell n x = x n + ∑ k ∈ Finset.Icc 2 n, partialExpBell n k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [completeExpBell_def, Finset.sum_range_succ', partialExpBell_succ_zero, add_zero,
    Finset.sum_range_succ', partialExpBell_one (Nat.succ_pos m), add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab; exact Nat.add_right_cancel hab
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-- Support congruence for `completeExpBell`: $B_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem completeExpBell_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    completeExpBell n x = completeExpBell n y := by
  rw [completeExpBell_def, completeExpBell_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  cases k with
  | zero => cases n <;> rfl
  | succ k => exact partialExpBell_congr fun m hm1 hm2 ↦ h m hm1 (by omega)

/-- Ring homomorphism compatibility of `completeExpBell`. -/
theorem map_completeExpBell {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (completeExpBell n x) = completeExpBell n (fun m ↦ f (x m)) := by
  rw [completeExpBell_def, completeExpBell_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_partialExpBell f n k x

/-- The Bell remainder $B_n^{\mathrm{rem}}(x) = \sum_{k=2}^{n} B_{n, k}(x)$ obtained by
removing the linear leading term $x_n$ from $B_n(x)$; it depends only on $x_1, \dots, x_{n-1}$. -/
def completeExpBellRem (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.Icc 2 n, partialExpBell n k x

/-- Definitional unfolding of `completeExpBellRem`. -/
theorem completeExpBellRem_def (n : ℕ) (x : ℕ → R) :
    completeExpBellRem n x = ∑ k ∈ Finset.Icc 2 n, partialExpBell n k x := by rfl

/-- Zeroth Bell remainder: $B_0^{\mathrm{rem}}(x) = 0$. -/
@[simp] theorem completeExpBellRem_zero (x : ℕ → R) : completeExpBellRem 0 x = 0 := by
  simp [completeExpBellRem]

/-- First Bell remainder: $B_1^{\mathrm{rem}}(x) = 0$. -/
@[simp] theorem completeExpBellRem_one (x : ℕ → R) : completeExpBellRem 1 x = 0 := by
  simp [completeExpBellRem]

/-- Decomposition $B_n(x) = x_n + B_n^{\mathrm{rem}}(x)$ for $n \ge 1$. -/
theorem completeExpBell_eq_add_rem {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    completeExpBell n x = x n + completeExpBellRem n x :=
  completeExpBell_eq_add_sum hn x

/-- Second Bell remainder: $B_2^{\mathrm{rem}}(x) = x_1^2$. -/
theorem completeExpBellRem_two (x : ℕ → R) : completeExpBellRem 2 x = x 1 ^ 2 := by
  simp [completeExpBellRem]

/-- Third Bell remainder: $B_3^{\mathrm{rem}}(x) = x_1^3 + 3 x_1 x_2$. -/
theorem completeExpBellRem_three (x : ℕ → R) :
    completeExpBellRem 3 x = x 1 ^ 3 + 3 * x 1 * x 2 := by
  rw [completeExpBellRem, show Finset.Icc 2 3 = {2, 3} by decide]
  rw [Finset.sum_pair (by decide), partialExpBell_three_two, partialExpBell_self]
  ring

/-- Strict sub-leading support congruence: $B_n^{\mathrm{rem}}(x)$ depends only on
$x_1, \dots, x_{n-1}$. -/
theorem completeExpBellRem_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m < n → x m = y m) :
    completeExpBellRem n x = completeExpBellRem n y := by
  rw [completeExpBellRem_def, completeExpBellRem_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact partialExpBell_congr fun m hm1 hm2 ↦ h m hm1 (by omega)

/-- Ring homomorphism compatibility of `completeExpBellRem`. -/
theorem map_completeExpBellRem {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (completeExpBellRem n x) = completeExpBellRem n (fun m ↦ f (x m)) := by
  rw [completeExpBellRem_def, completeExpBellRem_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_partialExpBell f n k x

end CommSemiring

/-! ### Bridge to partial ordinary Bell polynomials and partition-multiplicity sums -/

section FieldBridge

private theorem sum_Icc_mul_ordBellPoly {R : Type*} [CommSemiring R]
    (k N : ℕ) (y : ℕ → R) :
    (k + 1 : R) * ∑ m ∈ Finset.Icc 1 N, (m : R) * y m * ordBellPoly (N - m) k y =
      (N : R) * ordBellPoly N (k + 1) y := by
  induction k generalizing N with
  | zero =>
    cases N with
    | zero => simp
    | succ N =>
      rw [Nat.cast_zero, zero_add, one_mul, ordBellPoly_one (Nat.succ_pos N)]
      rw [Finset.sum_eq_single (N + 1)]
      · simp
      · intro m hm hmn
        rw [Finset.mem_Icc] at hm
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N + 1 - m by omega)
        rw [hr, ordBellPoly_succ_zero, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos N, le_rfl⟩) h
  | succ k ih =>
    cases N with
    | zero => simp
    | succ N =>
      conv_rhs => rw [ordBellPoly_succ_succ, Finset.mul_sum]
      have hsplit : ∑ b ∈ Finset.Icc 1 (N + 1),
          ((N + 1 : ℕ) : R) * (y b * ordBellPoly (N + 1 - b) (k + 1) y) =
          (∑ b ∈ Finset.Icc 1 (N + 1),
            y b * (((N + 1 - b : ℕ) : R) * ordBellPoly (N + 1 - b) (k + 1) y)) +
          ∑ b ∈ Finset.Icc 1 (N + 1),
            (b : R) * y b * ordBellPoly (N + 1 - b) (k + 1) y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_Icc] at hb
        have hadd : ((N + 1 : ℕ) : R) = ((N + 1 - b : ℕ) : R) + (b : R) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hb.2]
        rw [hadd]; ring
      rw [hsplit]
      have hswap : ∑ b ∈ Finset.Icc 1 (N + 1),
          y b * (((N + 1 - b : ℕ) : R) * ordBellPoly (N + 1 - b) (k + 1) y) =
          (k + 1 : R) * ∑ m ∈ Finset.Icc 1 (N + 1),
            (m : R) * y m * ordBellPoly (N + 1 - m) (k + 1) y := by
        simp_rw [← ih]
        simp_rw [Finset.mul_sum]
        have h1 : ∀ b ∈ Finset.Icc 1 (N + 1),
            ∑ m ∈ Finset.Icc 1 (N + 1 - b),
              y b * ((k + 1 : R) * ((m : R) * y m * ordBellPoly (N + 1 - b - m) k y)) =
            ∑ m ∈ Finset.Icc 1 (N + 1),
              if m ≤ N + 1 - b then
                (k + 1 : R) * (y b * ((m : R) * y m * ordBellPoly (N + 1 - b - m) k y))
              else 0 := fun b hb ↦ by
          rw [Finset.mem_Icc] at hb
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun m _ ↦ m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · intro a _ c _ hac; exact hac
          · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
            exact ⟨m, Finset.mem_Icc.mpr ⟨hm.1.1, hm.2⟩, rfl⟩
          · intro m _; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have h2 : ∑ b ∈ Finset.Icc 1 (N + 1),
            (if m ≤ N + 1 - b then
              (k + 1 : R) * (y b * ((m : R) * y m * ordBellPoly (N + 1 - b - m) k y))
            else 0) =
            (k + 1 : R) * ((m : R) * y m *
              ∑ b ∈ Finset.Icc 1 (N + 1 - m), y b * ordBellPoly (N + 1 - m - b) k y) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_bij (fun b _ ↦ b) ?_ ?_ ?_ ?_
          · intro b hb; rw [Finset.mem_filter, Finset.mem_Icc] at hb
            exact Finset.mem_Icc.mpr ⟨hb.1.1, by omega⟩
          · intro a _ c _ hac; exact hac
          · intro b hb; rw [Finset.mem_Icc] at hb
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, by omega⟩, by omega⟩, rfl⟩
          · intro b hb; rw [Finset.mem_filter, Finset.mem_Icc] at hb
            rw [show N + 1 - b - m = N + 1 - m - b by omega]; ring
        rw [h2]
        have hord : ∑ b ∈ Finset.Icc 1 (N + 1 - m), y b * ordBellPoly (N + 1 - m - b) k y =
            ordBellPoly (N + 1 - m) (k + 1) y := by
          by_cases hmtop : m = N + 1
          · subst hmtop; simp
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N + 1 - m by omega)
            rw [hr, ordBellPoly_succ_succ]
        rw [hord]
      rw [hswap]
      rw [show ((k + 1 : ℕ) : R) = (k : R) + 1 by push_cast; rfl, add_mul, one_mul,
        Finset.mul_sum]

private theorem ordBellPoly_congr_sharp {R : Type*} [CommSemiring R] {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    ordBellPoly n k x = ordBellPoly n k y := by
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hkn : k ≤ n
      · rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        by_cases hjk : n + 1 - j < k
        · rw [ordBellPoly_eq_zero_of_lt hjk, ordBellPoly_eq_zero_of_lt hjk, mul_zero, mul_zero]
        · have hx : x j = y j := h j hj.1 (by omega)
          have hsub : ordBellPoly (n + 1 - j) k x = ordBellPoly (n + 1 - j) k y :=
            ih fun m hm1 hm2 ↦ h m hm1 (by omega)
          rw [hx, hsub]
      · rw [ordBellPoly_eq_zero_of_lt (by omega), ordBellPoly_eq_zero_of_lt (by omega)]

variable {R : Type*} [Field R] [CharZero R]

/-- Bridge between partial exponential Bell polynomials and partial ordinary Bell polynomials
over any characteristic-zero field:
$B_{n, k}(x) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, x_2 / 2!, \dots)$. -/
theorem partialExpBell_eq_factorial_div_mul_ordBellPoly (n k : ℕ) (x : ℕ → R) :
    partialExpBell n k x =
      (n.factorial : R) / (k.factorial : R) *
        ordBellPoly n k (fun j ↦ x j / (j.factorial : R)) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      let y : ℕ → R := fun j ↦ x j / (j.factorial : R)
      rw [partialExpBell_succ_succ]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : R) * x (j + 1) * partialExpBell (n - j) k x =
          (n.factorial : R) / (k.factorial : R) *
            (((j + 1 : ℕ) : R) * y (j + 1) * ordBellPoly (n - j) k y) := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [ih (n - j)]
        have hch : (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R) =
            (n.factorial : R) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp hj)
        have hk_ne : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hj_ne : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hjp_ne : (((j + 1).factorial : ℕ) : R) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
        have hfacj : ((j + 1).factorial : R) = ((j + 1 : ℕ) : R) * (j.factorial : R) := by
          exact_mod_cast Nat.factorial_succ j
        dsimp only [y]
        field_simp
        rw [hfacj]
        linear_combination (x (j + 1) * ordBellPoly (n - j) k fun m ↦ x m / (m.factorial : R)) *
          ((j + 1 : ℕ) : R) * hch
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hshift : ∑ j ∈ Finset.range (n + 1),
          ((j + 1 : ℕ) : R) * y (j + 1) * ordBellPoly (n - j) k y =
          ∑ m ∈ Finset.Icc 1 (n + 1), (m : R) * y m * ordBellPoly (n + 1 - m) k y := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
        · intro a _ b _ hab; exact Nat.succ.inj hab
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rw [show n + 1 - (j + 1) = n - j by omega]
      rw [hshift]
      have heuler := sum_Icc_mul_ordBellPoly k (n + 1) y
      have hk1_ne : (k + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk_ne : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1f : (((k + 1).factorial : ℕ) : R) = (k + 1 : R) * (k.factorial : R) := by
        exact_mod_cast Nat.factorial_succ k
      have hn1f : (((n + 1).factorial : ℕ) : R) = ((n + 1 : ℕ) : R) * (n.factorial : R) := by
        exact_mod_cast Nat.factorial_succ n
      have hsum_eq : ∑ m ∈ Finset.Icc 1 (n + 1), (m : R) * y m * ordBellPoly (n + 1 - m) k y =
          ((n + 1 : ℕ) : R) / (k + 1 : R) * ordBellPoly (n + 1) (k + 1) y := by
        field_simp [hk1_ne]
        rw [mul_comm, heuler]
      rw [hsum_eq, hn1f, hk1f]
      dsimp only [y]
      field_simp

/-- Explicit partition-multiplicity expansion of the partial exponential Bell polynomial over any
characteristic-zero field: for $1 \le k \le n$,
$$B_{n, k}(x) = \sum_{\substack{j : \mathrm{Fin}(n - k + 1) \to \{0, \dots, k\} \\
  \sum j_i = k,\; \sum (i+1) j_i = n}}
  \frac{n!}{\prod_i j_i!} \prod_i \left(\frac{x_{i+1}}{(i+1)!}\right)^{j_i}.$$ -/
theorem partialExpBell_eq_sum_multiplicity {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℕ → R) :
    partialExpBell n k x =
      ∑ j ∈ (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ Finset.range (k + 1)).filter
          (fun j ↦ (∑ i, j i) = k ∧ (∑ i, (i.val + 1) * j i) = n),
        (n.factorial : R) / (∏ i, ((j i).factorial : R)) *
          ∏ i, (x (i.val + 1) / ((i.val + 1).factorial : R)) ^ (j i) := by
  let y : ℕ → R := fun m ↦ x m / (m.factorial : R)
  let z : ℕ → R := fun m ↦ if m ≤ n - k + 1 then y m else 0
  rw [partialExpBell_eq_factorial_div_mul_ordBellPoly]
  have hord_congr : ordBellPoly n k y = ordBellPoly n k z :=
    ordBellPoly_congr_sharp fun m _ hm2 ↦ by simp [z, hm2]
  rw [hord_congr, ← Polynomial.coeff_pow_sum_Icc_of_le z (le_refl n) k]
  have hpoly_eq : ∑ m ∈ Finset.Icc 1 n, Polynomial.C (z m) * Polynomial.X ^ m =
      ∑ i : Fin (n - k + 1), Polynomial.C (y (i.val + 1)) * Polynomial.X ^ (i.val + 1) := by
    have hsub : Finset.Icc 1 (n - k + 1) ⊆ Finset.Icc 1 n := by
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        have hval := congrArg Fin.val hab
        dsimp only at hval; omega
      · intro i _
        exact ⟨i.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩,
          Fin.ext (Nat.add_sub_cancel i.val 1)⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        simp [z, hm.2, Nat.sub_add_cancel hm.1]
    · intro m hm hmnot
      rw [Finset.mem_Icc] at hm hmnot
      have hmgt : ¬ m ≤ n - k + 1 := fun hle ↦ hmnot ⟨hm.1, hle⟩
      simp [z, hmgt]
  rw [hpoly_eq, Finset.sum_pow_eq_sum_piAntidiag]
  have hcoeff :
      (∑ j ∈ (Finset.univ : Finset (Fin (n - k + 1))).piAntidiag k,
        (Nat.multinomial Finset.univ j : Polynomial R) *
          ∏ i : Fin (n - k + 1),
            (Polynomial.C (y (i.val + 1)) * Polynomial.X ^ (i.val + 1)) ^ (j i)).coeff n =
      ∑ j ∈ ((Finset.univ : Finset (Fin (n - k + 1))).piAntidiag k).filter
          (fun j ↦ (∑ i, (i.val + 1) * j i) = n),
        (Nat.multinomial Finset.univ j : R) * ∏ i : Fin (n - k + 1), y (i.val + 1) ^ (j i) := by
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : ∏ i : Fin (n - k + 1),
        (Polynomial.C (y (i.val + 1)) * Polynomial.X ^ (i.val + 1)) ^ (j i) =
        Polynomial.C (∏ i : Fin (n - k + 1), y (i.val + 1) ^ (j i)) *
          Polynomial.X ^ (∑ i : Fin (n - k + 1), (i.val + 1) * j i) := by
      simp_rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, Finset.prod_mul_distrib,
        ← map_prod, ← Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← mul_assoc]
    have hnat_mul : (Nat.multinomial Finset.univ j : Polynomial R) *
        Polynomial.C (∏ i : Fin (n - k + 1), y (i.val + 1) ^ (j i)) =
        Polynomial.C ((Nat.multinomial Finset.univ j : R) *
          ∏ i : Fin (n - k + 1), y (i.val + 1) ^ (j i)) := by
      simp
    rw [hnat_mul, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [hcoeff, Finset.mul_sum]
  have hfilter : ((Finset.univ : Finset (Fin (n - k + 1))).piAntidiag k).filter
      (fun j ↦ (∑ i, (i.val + 1) * j i) = n) =
      (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ Finset.range (k + 1)).filter
        (fun j ↦ (∑ i, j i) = k ∧ (∑ i, (i.val + 1) * j i) = n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff,
      and_true, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨hsum, hwt⟩
      refine ⟨fun i ↦ ?_, hsum, hwt⟩
      have hle : j i ≤ k := by
        calc j i ≤ Finset.univ.sum j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          _ = k := hsum
      omega
    · rintro ⟨_, hsum, hwt⟩
      exact ⟨hsum, hwt⟩
  rw [hfilter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  have hspec : (∏ i : Fin (n - k + 1), (j i).factorial) * Nat.multinomial Finset.univ j =
      k.factorial := by
    simpa [hj.2.1] using Nat.multinomial_spec Finset.univ j
  have hspecR : (∏ i : Fin (n - k + 1), ((j i).factorial : R)) *
      (Nat.multinomial Finset.univ j : R) = (k.factorial : R) := by
    have hcast : (((∏ i : Fin (n - k + 1), (j i).factorial) *
        Nat.multinomial Finset.univ j : ℕ) : R) = (k.factorial : R) := by
      exact_mod_cast hspec
    simpa [Nat.cast_mul, Nat.cast_prod] using hcast
  have hk_ne : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprod_ne : (∏ i : Fin (n - k + 1), ((j i).factorial : R)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j i))
  have hmult_ne : (Nat.multinomial Finset.univ j : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ j).ne'
  have hcoeff_eq : (n.factorial : R) / (k.factorial : R) * (Nat.multinomial Finset.univ j : R) =
      (n.factorial : R) / (∏ i : Fin (n - k + 1), ((j i).factorial : R)) := by
    rw [← hspecR]
    field_simp [hprod_ne, hmult_ne]
  rw [← mul_assoc, hcoeff_eq]

end FieldBridge

end Combinatorics
