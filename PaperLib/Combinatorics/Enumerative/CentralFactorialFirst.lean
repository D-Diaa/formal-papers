module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Even Central Factorial Polynomials and Central Factorial Numbers of Both Kinds

This module develops the even central factorial polynomials
$x^{[2m]} = \prod_{i=0}^{m-1} (x^2 - i^2)$, the integral even-index central factorial numbers of
the first kind $t(2m, 2k) \in \mathbb{Z}$ and second kind $T(2m, 2j) \in \mathbb{Z}$, their mutual
triangular matrix inversion, and the exact bridge to `centralFactorialSecond (2 * m) (2 * j)`.

## Main declarations

- `CentralFactorial.evenPoly`, `CentralFactorial.evenPoly_zero`, `CentralFactorial.evenPoly_succ`,
  `CentralFactorial.evenPoly_eq_prod`, `CentralFactorial.map_evenPoly`: the even central factorial
  polynomials $x^{[2m]} \in R[X]$ over any commutative ring $R$.
- `CentralFactorial.evenFirst`, `CentralFactorial.evenFirst_eq_zero_of_lt`,
  `CentralFactorial.evenFirst_self`, `CentralFactorial.evenFirst_one_right`,
  `CentralFactorial.evenPoly_eq_sum_evenFirst`, `CentralFactorial.coeff_two_mul_evenPoly`:
  integral central factorial numbers of the first kind $t(2m, 2k)$ and the polynomial expansion of
  $x^{[2m]}$.
- `CentralFactorial.evenSecond`, `CentralFactorial.evenSecond_eq_zero_of_lt`,
  `CentralFactorial.evenSecond_self`, `CentralFactorial.X_pow_two_mul_eq_sum_evenSecond`:
  integral central factorial numbers of the second kind $T(2m, 2j)$ and the expansion of $X^{2m}$
  in the basis $\{x^{[2j]}\}_{0 \le j \le m}$.
- `CentralFactorial.sum_evenSecond_mul_evenFirst`,
  `CentralFactorial.sum_evenFirst_mul_evenSecond`,
  `CentralFactorial.sum_Icc_evenFirst_mul_evenSecond`,
  `CentralFactorial.sum_Icc_evenSecond_mul_evenFirst`: two-sided triangular matrix orthogonality
  relations between $t(2m, 2k)$ and $T(2k, 2j)$.
- `CentralFactorial.cast_evenSecond_eq_centralFactorialSecond`: exact rational identity
  $(T_{\mathbb{Z}}(2m, 2j) : \mathbb{Q}) = T(2m, 2j)$.
-/

public section

namespace CentralFactorial

open Finset Polynomial

/-! ### Even central factorial polynomials -/

section EvenPoly

variable (R : Type*) [CommRing R]

/-- The even central factorial polynomial $x^{[2m]} = \prod_{i=0}^{m-1} (X^2 - i^2) \in R[X]$ over
a commutative ring $R$, with $x^{[0]} = 1$ and $x^{[2(m+1)]} = x^{[2m]}(X^2 - m^2)$. -/
@[expose]
noncomputable def evenPoly : ℕ → R[X]
  | 0 => 1
  | m + 1 => evenPoly m * (X ^ 2 - C ((m : R) ^ 2))

/-- Definitional base case $x^{[0]} = 1$. -/
theorem evenPoly_def_zero : evenPoly R 0 = 1 := rfl

@[simp, grind =]
theorem evenPoly_zero : evenPoly R 0 = 1 := rfl

@[simp, grind =]
theorem evenPoly_succ (m : ℕ) :
    evenPoly R (m + 1) = evenPoly R m * (X ^ 2 - C ((m : R) ^ 2)) := rfl

/-- Explicit product representation $x^{[2m]} = \prod_{i=0}^{m-1} (X^2 - i^2)$. -/
theorem evenPoly_eq_prod (m : ℕ) :
    evenPoly R m = ∏ i ∈ range m, (X ^ 2 - C ((i : R) ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [evenPoly_succ, ih, prod_range_succ]

variable {R}

/-- Naturality of `evenPoly` under ring homomorphisms. -/
@[simp]
theorem map_evenPoly {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    (evenPoly R m).map f = evenPoly S m := by
  induction m with
  | zero => simp
  | succ m ih => simp [evenPoly_succ, ih]

end EvenPoly

/-! ### Even central factorial numbers of the first kind -/

/-- Even-index central factorial numbers of the first kind $t(2m, 2k) \in \mathbb{Z}$, defined by
$t(0, 0) = 1$, $t(0, 2(k+1)) = 0$, $t(2(m+1), 0) = 0$, and
$t(2(m+1), 2(k+1)) = t(2m, 2k) - m^2 t(2m, 2(k+1))$. -/
@[expose]
def evenFirst : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => evenFirst m k - (m : ℤ) ^ 2 * evenFirst m (k + 1)

/-- Base value $t(0, 0) = 1$. -/
theorem evenFirst_def_zero : evenFirst 0 0 = 1 := rfl

@[simp, grind =]
theorem evenFirst_zero_zero : evenFirst 0 0 = 1 := rfl

@[simp, grind =]
theorem evenFirst_zero_succ (k : ℕ) : evenFirst 0 (k + 1) = 0 := rfl

@[simp, grind =]
theorem evenFirst_succ_zero (m : ℕ) : evenFirst (m + 1) 0 = 0 := rfl

@[simp, grind =]
theorem evenFirst_succ_succ (m k : ℕ) :
    evenFirst (m + 1) (k + 1) = evenFirst m k - (m : ℤ) ^ 2 * evenFirst m (k + 1) := rfl

/-- Vanishing above the diagonal: $t(2m, 2k) = 0$ for $m < k$. -/
theorem evenFirst_eq_zero_of_lt {m k : ℕ} (h : m < k) : evenFirst m k = 0 := by
  induction m generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rfl
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    rw [evenFirst_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
      ih (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]
    ring

/-- Unitriangularity on the diagonal: $t(2m, 2m) = 1$ for all $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem evenFirst_self (m : ℕ) : evenFirst m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evenFirst_succ_succ, ih, evenFirst_eq_zero_of_lt (Nat.lt_succ_self m)]
    ring

/-- Closed formula for the first column: for $m \ge 1$,
$t(2m, 2) = (-1)^{m-1} ((m - 1)!)^2$. -/
theorem evenFirst_one_right {m : ℕ} (hm : 1 ≤ m) :
    evenFirst m 1 = (-1 : ℤ) ^ (m - 1) * ((m - 1).factorial : ℤ) ^ 2 := by
  cases m with
  | zero => omega
  | succ n =>
    clear hm
    induction n with
    | zero => simp
    | succ n ih =>
      rw [evenFirst_succ_succ, evenFirst_succ_zero, ih]
      simp only [Nat.add_sub_cancel, zero_sub, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

/-- Polynomial expansion $x^{[2m]} = \sum_{k=0}^{m} t(2m, 2k) X^{2k}$ over any commutative ring
$R$. -/
theorem evenPoly_eq_sum_evenFirst (R : Type*) [CommRing R] (m : ℕ) :
    evenPoly R m = ∑ k ∈ range (m + 1), C (evenFirst m k : R) * X ^ (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [evenPoly_succ, ih, mul_sub, sum_mul, sum_mul]
    have h1 :
        ∑ k ∈ range (m + 1), C (evenFirst m k : R) * X ^ (2 * k) * X ^ 2 =
          ∑ k ∈ range (m + 1), C (evenFirst m k : R) * X ^ (2 * (k + 1)) :=
      sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have h0 : (m : R) ^ 2 * (evenFirst m 0 : R) = 0 := by
      cases m <;> simp
    have h2 :
        ∑ k ∈ range (m + 1), C (evenFirst m k : R) * X ^ (2 * k) * C ((m : R) ^ 2) =
          ∑ k ∈ range m, C ((m : R) ^ 2 * (evenFirst m (k + 1) : R)) * X ^ (2 * (k + 1)) := by
      rw [sum_range_succ']
      have hbase : C (evenFirst m 0 : R) * X ^ (2 * 0) * C ((m : R) ^ 2) = 0 := by
        rw [Nat.mul_zero, pow_zero, mul_one, ← C_mul, mul_comm, h0, C_0]
      rw [hbase, add_zero]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_right_comm, ← C_mul, mul_comm (evenFirst m (k + 1) : R)]
    rw [h1, h2, sum_range_succ' _ (m + 1), evenFirst_succ_zero, Int.cast_zero, C_0, zero_mul,
      add_zero, sum_range_succ (fun k ↦ C (evenFirst m k : R) * X ^ (2 * (k + 1))) m,
      sum_range_succ (fun k ↦ C (evenFirst (m + 1) (k + 1) : R) * X ^ (2 * (k + 1))) m]
    have hsub :
        (∑ k ∈ range m, C (evenFirst m k : R) * X ^ (2 * (k + 1)) +
            C (evenFirst m m : R) * X ^ (2 * (m + 1))) -
          ∑ k ∈ range m, C ((m : R) ^ 2 * (evenFirst m (k + 1) : R)) * X ^ (2 * (k + 1)) =
        (∑ k ∈ range m,
            (C (evenFirst m k : R) * X ^ (2 * (k + 1)) -
              C ((m : R) ^ 2 * (evenFirst m (k + 1) : R)) * X ^ (2 * (k + 1)))) +
          C (evenFirst m m : R) * X ^ (2 * (m + 1)) := by
      rw [sum_sub_distrib]
      abel
    rw [hsub]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [← sub_mul, ← C_sub, evenFirst_succ_succ]
      push_cast
      rfl
    · rw [evenFirst_self, evenFirst_self]

/-- Even-degree coefficient extraction $[X^{2k}] x^{[2m]} = t(2m, 2k)$. -/
@[simp]
theorem coeff_two_mul_evenPoly (R : Type*) [CommRing R] (m k : ℕ) :
    (evenPoly R m).coeff (2 * k) = (evenFirst m k : R) := by
  rw [evenPoly_eq_sum_evenFirst R m, finsetSum_coeff]
  by_cases hkm : k ≤ m
  · rw [sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h; omega
    · intro hk
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hkm)) hk
  · rw [evenFirst_eq_zero_of_lt (Nat.lt_of_not_ge hkm), Int.cast_zero, sum_eq_zero]
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    intro h; omega

/-- Odd-degree coefficients of $x^{[2m]}$ vanish. -/
@[simp]
theorem coeff_two_mul_add_one_evenPoly (R : Type*) [CommRing R] (m k : ℕ) :
    (evenPoly R m).coeff (2 * k + 1) = 0 := by
  rw [evenPoly_eq_sum_evenFirst R m, finsetSum_coeff]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right_iff]
  intro h; omega

/-! ### Even central factorial numbers of the second kind -/

/-- Even-index central factorial numbers of the second kind $T(2m, 2j) \in \mathbb{Z}$, defined by
$T(0, 0) = 1$, $T(0, 2(j+1)) = 0$, $T(2(m+1), 0) = 0$, and
$T(2(m+1), 2(j+1)) = T(2m, 2j) + (j + 1)^2 T(2m, 2(j+1))$. -/
@[expose]
def evenSecond : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, j + 1 => evenSecond m j + ((j + 1 : ℕ) : ℤ) ^ 2 * evenSecond m (j + 1)

/-- Base value $T(0, 0) = 1$. -/
theorem evenSecond_def_zero : evenSecond 0 0 = 1 := rfl

@[simp, grind =]
theorem evenSecond_zero_zero : evenSecond 0 0 = 1 := rfl

@[simp, grind =]
theorem evenSecond_zero_succ (j : ℕ) : evenSecond 0 (j + 1) = 0 := rfl

@[simp, grind =]
theorem evenSecond_succ_zero (m : ℕ) : evenSecond (m + 1) 0 = 0 := rfl

@[simp, grind =]
theorem evenSecond_succ_succ (m j : ℕ) :
    evenSecond (m + 1) (j + 1) =
      evenSecond m j + ((j + 1 : ℕ) : ℤ) ^ 2 * evenSecond m (j + 1) := rfl

/-- Vanishing above the diagonal: $T(2m, 2j) = 0$ for $m < j$. -/
theorem evenSecond_eq_zero_of_lt {m j : ℕ} (h : m < j) : evenSecond m j = 0 := by
  induction m generalizing j with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rfl
  | succ m ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    rw [evenSecond_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
      ih (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self j))]
    ring

/-- Unitriangularity on the diagonal: $T(2m, 2m) = 1$ for all $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem evenSecond_self (m : ℕ) : evenSecond m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evenSecond_succ_succ, ih, evenSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
    ring

/-- First column evaluation: $T(2m, 2) = 1$ for all $m \ge 1$. -/
theorem evenSecond_succ_one (m : ℕ) : evenSecond (m + 1) 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evenSecond_succ_succ, evenSecond_succ_zero, ih]
    ring

/-- Expansion $X^{2m} = \sum_{j=0}^{m} T(2m, 2j) x^{[2j]}$ in $R[X]$ over any commutative ring
$R$. -/
theorem X_pow_two_mul_eq_sum_evenSecond (R : Type*) [CommRing R] (m : ℕ) :
    (X : R[X]) ^ (2 * m) = ∑ j ∈ range (m + 1), C (evenSecond m j : R) * evenPoly R j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (X : R[X]) ^ (2 * (m + 1)) = (X : R[X]) ^ (2 * m) * X ^ 2 := by
      rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]
    rw [hpow, ih, sum_mul]
    have hstep (j : ℕ) :
        evenPoly R j * X ^ 2 = evenPoly R (j + 1) + C ((j : R) ^ 2) * evenPoly R j := by
      rw [evenPoly_succ]
      ring
    simp_rw [mul_assoc, hstep, mul_add, sum_add_distrib]
    have h2 :
        ∑ j ∈ range (m + 1), C (evenSecond m j : R) * (C ((j : R) ^ 2) * evenPoly R j) =
          ∑ j ∈ range m,
            C (((j + 1 : ℕ) : R) ^ 2 * (evenSecond m (j + 1) : R)) * evenPoly R (j + 1) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, C_0,
        zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← C_mul, mul_comm (evenSecond m (j + 1) : R), Nat.cast_add, Nat.cast_one]
    rw [h2, sum_range_succ' _ (m + 1), evenSecond_succ_zero, Int.cast_zero, C_0, zero_mul,
      add_zero, sum_range_succ (fun j ↦ C (evenSecond m j : R) * evenPoly R (j + 1)) m,
      sum_range_succ (fun j ↦ C (evenSecond (m + 1) (j + 1) : R) * evenPoly R (j + 1)) m]
    have hadd :
        (∑ j ∈ range m, C (evenSecond m j : R) * evenPoly R (j + 1) +
            C (evenSecond m m : R) * evenPoly R (m + 1)) +
          ∑ j ∈ range m,
            C (((j + 1 : ℕ) : R) ^ 2 * (evenSecond m (j + 1) : R)) * evenPoly R (j + 1) =
        (∑ j ∈ range m,
            (C (evenSecond m j : R) * evenPoly R (j + 1) +
              C (((j + 1 : ℕ) : R) ^ 2 * (evenSecond m (j + 1) : R)) * evenPoly R (j + 1))) +
          C (evenSecond m m : R) * evenPoly R (m + 1) := by
      rw [add_right_comm, ← sum_add_distrib]
    rw [hadd]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← C_add, evenSecond_succ_succ]
      push_cast
      rfl
    · rw [evenSecond_self, evenSecond_self]

/-! ### Mutual matrix orthogonality and inversion -/

/-- Orthogonality relation $\sum_{j=0}^{m} T(2m, 2j) t(2j, 2k) = \delta_{m, k}$. -/
theorem sum_evenSecond_mul_evenFirst (m k : ℕ) :
    (∑ j ∈ range (m + 1), evenSecond m j * evenFirst j k) = if m = k then 1 else 0 := by
  have h := congrArg (·.coeff (2 * k)) (X_pow_two_mul_eq_sum_evenSecond ℤ m)
  rw [coeff_X_pow, finsetSum_coeff] at h
  have hmk : (2 * k = 2 * m) ↔ m = k := by omega
  rw [if_congr hmk rfl rfl] at h
  refine (sum_congr rfl fun j _ ↦ ?_).symm.trans h.symm
  rw [coeff_C_mul, coeff_two_mul_evenPoly]
  rfl

/-- Restricted-interval orthogonality $\sum_{j=k}^{m} T(2m, 2j) t(2j, 2k) = \delta_{m, k}$. -/
theorem sum_Icc_evenSecond_mul_evenFirst (m k : ℕ) :
    (∑ j ∈ Icc k m, evenSecond m j * evenFirst j k) = if m = k then 1 else 0 := by
  by_cases hkm : k ≤ m
  · rw [← sum_evenSecond_mul_evenFirst m k]
    refine sum_subset (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
      fun j hj hnot ↦ ?_
    have hjk : j < k := by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [mem_Icc] at hnot
      omega
    rw [evenFirst_eq_zero_of_lt hjk, mul_zero]
  · have hemp : Icc k m = ∅ := Icc_eq_empty hkm
    have hne : m ≠ k := by omega
    simp [hemp, hne]

/-- Dual orthogonality relation $\sum_{k=0}^{m} t(2m, 2k) T(2k, 2j) = \delta_{m, j}$. -/
theorem sum_evenFirst_mul_evenSecond (m j : ℕ) :
    (∑ k ∈ range (m + 1), evenFirst m k * evenSecond k j) = if m = j then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let S : ℕ → ℤ := fun r ↦
      (∑ k ∈ range (m + 1), evenFirst r k * evenSecond k j) - if r = j then 1 else 0
    have hS_eq (r : ℕ) (hrm : r ≤ m) :
        S r = (∑ k ∈ range (r + 1), evenFirst r k * evenSecond k j) - if r = j then 1 else 0 := by
      dsimp [S]
      congr 1
      refine (sum_subset (range_mono (Nat.succ_le_succ hrm)) fun k hk hnot ↦ ?_).symm
      have hrk : r < k := by rw [mem_range] at hk hnot; omega
      rw [evenFirst_eq_zero_of_lt hrk, zero_mul]
    have hconv : ∑ r ∈ range (m + 1), evenSecond m r * S r = 0 := by
      dsimp [S]
      simp_rw [mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm]
      have h1 :
          (∑ k ∈ range (m + 1), ∑ r ∈ range (m + 1),
              evenSecond m r * (evenFirst r k * evenSecond k j)) =
            evenSecond m j := by
        calc
          (∑ k ∈ range (m + 1), ∑ r ∈ range (m + 1),
              evenSecond m r * (evenFirst r k * evenSecond k j))
            = ∑ k ∈ range (m + 1),
                (∑ r ∈ range (m + 1), evenSecond m r * evenFirst r k) * evenSecond k j := by
                refine sum_congr rfl fun k _ ↦ ?_
                rw [sum_mul]
                exact sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm
          _ = ∑ k ∈ range (m + 1), (if m = k then 1 else 0) * evenSecond k j := by
                refine sum_congr rfl fun k _ ↦ ?_
                rw [sum_evenSecond_mul_evenFirst]
          _ = evenSecond m j := by simp
      have h2 :
          (∑ x ∈ range (m + 1), evenSecond m x * if x = j then 1 else 0) = evenSecond m j := by
        by_cases hjm : j ≤ m
        · rw [sum_eq_single j]
          · simp
          · intro x _ hxj; simp [hxj]
          · intro hj; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hjm)) hj
        · rw [evenSecond_eq_zero_of_lt (Nat.lt_of_not_ge hjm), sum_eq_zero]
          intro x hx
          have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
          have hne : x ≠ j := by omega
          simp [hne]
      rw [h1, h2, sub_self]
    rw [sum_range_succ] at hconv
    have hlt_zero : ∑ r ∈ range m, evenSecond m r * S r = 0 := by
      refine sum_eq_zero fun r hr ↦ ?_
      have hrm : r < m := mem_range.mp hr
      rw [hS_eq r hrm.le, ih r hrm, sub_self, mul_zero]
    rw [hlt_zero, zero_add, evenSecond_self, one_mul, hS_eq m le_rfl] at hconv
    exact sub_eq_zero.mp hconv

/-- Restricted-interval dual orthogonality $\sum_{k=j}^{m} t(2m, 2k) T(2k, 2j) = \delta_{m, j}$. -/
theorem sum_Icc_evenFirst_mul_evenSecond (m j : ℕ) :
    (∑ k ∈ Icc j m, evenFirst m k * evenSecond k j) = if m = j then 1 else 0 := by
  by_cases hjm : j ≤ m
  · rw [← sum_evenFirst_mul_evenSecond m j]
    refine sum_subset (fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
      fun k hk hnot ↦ ?_
    have hkj : k < j := by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [mem_Icc] at hnot
      omega
    rw [evenSecond_eq_zero_of_lt hkj, mul_zero]
  · have hemp : Icc j m = ∅ := Icc_eq_empty hjm
    have hne : m ≠ j := by omega
    simp [hemp, hne]

/-! ### Bridge to `centralFactorialSecond` -/

private lemma centralFactorialSecond_even_step (m j : ℕ) :
    centralFactorialSecond (2 * (m + 1)) (2 * (j + 1)) =
      centralFactorialSecond (2 * m) (2 * j) +
        ((j + 1 : ℕ) : ℚ) ^ 2 * centralFactorialSecond (2 * m) (2 * (j + 1)) := by
  set r := 2 * (j + 1)
  have hr_def : r = 2 * j + 2 := rfl
  have hsub :
      centralFactorialSecond (2 * (m + 1)) r -
          ((j + 1 : ℕ) : ℚ) ^ 2 * centralFactorialSecond (2 * m) r =
        (r.factorial : ℚ)⁻¹ *
          ∑ k ∈ range (r + 1),
            (-1 : ℚ) ^ (r - k) * (r.choose k : ℚ) *
              ((k : ℚ) - ((j + 1 : ℕ) : ℚ)) ^ (2 * m) *
              ((k : ℚ) * ((k : ℚ) - (r : ℚ))) := by
    rw [centralFactorialSecond_def, centralFactorialSecond_def, ← mul_assoc,
      mul_comm (((j + 1 : ℕ) : ℚ) ^ 2), mul_assoc, ← mul_sub, mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    have hhalf : (r : ℚ) / 2 = ((j + 1 : ℕ) : ℚ) := by
      rw [hr_def]; push_cast; ring
    rw [hhalf, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    have hquad :
        ((k : ℚ) - ((j + 1 : ℕ) : ℚ)) ^ 2 - ((j + 1 : ℕ) : ℚ) ^ 2 =
          (k : ℚ) * ((k : ℚ) - (r : ℚ)) := by
      rw [hr_def]; push_cast; ring
    linear_combination
      (-1 : ℚ) ^ (r - k) * (r.choose k : ℚ) * ((k : ℚ) - ((j + 1 : ℕ) : ℚ)) ^ (2 * m) * hquad
  suffices hgoal :
      centralFactorialSecond (2 * (m + 1)) r -
          ((j + 1 : ℕ) : ℚ) ^ 2 * centralFactorialSecond (2 * m) r =
        centralFactorialSecond (2 * m) (2 * j) by linarith
  rw [hsub, hr_def, sum_range_succ _ (2 * j + 2)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sub_self, mul_zero, add_zero]
  rw [sum_range_succ' _ (2 * j + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [centralFactorialSecond_def, mul_sum, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ 2 * j := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have hchoose :
      ((2 * j + 2).choose (s + 1) : ℚ) * ((s + 1 : ℕ) : ℚ) *
          (((s + 1 : ℕ) : ℚ) - ((2 * j + 2 : ℕ) : ℚ)) =
        -(((2 * j + 2 : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) * ((2 * j).choose s : ℚ)) := by
    have hc1 : (2 * j + 2).choose (s + 1) * (s + 1) = (2 * j + 2) * (2 * j + 1).choose s := by
      linarith [Nat.add_one_mul_choose_eq (2 * j + 1) s]
    have hc2 : (2 * j + 1).choose s * (2 * j + 1 - s) = (2 * j + 1) * (2 * j).choose s := by
      have hsub_le : s ≤ 2 * j + 1 := by omega
      have hsymm1 := Nat.choose_symm hsub_le
      have hsymm2 := Nat.choose_symm hs_le
      have hstep := Nat.add_one_mul_choose_eq (2 * j) (2 * j - s)
      rw [show 2 * j + 1 - s = 2 * j - s + 1 by omega] at hsymm1 ⊢
      calc
        (2 * j + 1).choose s * (2 * j - s + 1)
          = (2 * j + 1).choose (2 * j - s + 1) * (2 * j - s + 1) := by rw [hsymm1]
        _ = (2 * j + 1) * (2 * j).choose (2 * j - s) := hstep.symm
        _ = (2 * j + 1) * (2 * j).choose s := by rw [hsymm2]
    have hc1q : ((2 * j + 2).choose (s + 1) : ℚ) * ((s + 1 : ℕ) : ℚ) =
        ((2 * j + 2 : ℕ) : ℚ) * ((2 * j + 1).choose s : ℚ) := by exact_mod_cast hc1
    have hc2q : ((2 * j + 1).choose s : ℚ) * (((2 * j + 1 : ℕ) : ℚ) - (s : ℚ)) =
        ((2 * j + 1 : ℕ) : ℚ) * ((2 * j).choose s : ℚ) := by
      rw [← Nat.cast_sub (by omega : s ≤ 2 * j + 1)]
      exact_mod_cast hc2
    have hdiff : ((s + 1 : ℕ) : ℚ) - ((2 * j + 2 : ℕ) : ℚ) =
        -(((2 * j + 1 : ℕ) : ℚ) - (s : ℚ)) := by push_cast; ring
    rw [hc1q, hdiff, mul_neg, mul_assoc, hc2q]
    ring
  have hfac :
      (((2 * j + 2).factorial : ℚ)⁻¹) *
          (-(((2 * j + 2 : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) * ((2 * j).choose s : ℚ))) =
        -(((2 * j).factorial : ℚ)⁻¹ * ((2 * j).choose s : ℚ)) := by
    have hf0 : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf1 : ((2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hf2 : ((2 * j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [show (2 * j + 2).factorial = (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial) by
      simp [Nat.factorial_succ]]
    push_cast
    field_simp [hf0, hf1, hf2]
  have hsign : (-1 : ℚ) ^ (2 * j + 2 - (s + 1)) = -((-1 : ℚ) ^ (2 * j - s)) := by
    rw [show 2 * j + 2 - (s + 1) = (2 * j - s) + 1 by omega, pow_succ]
    ring
  have hbase : ((s + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ) = (s : ℚ) - ((2 * j : ℕ) : ℚ) / 2 := by
    push_cast; ring
  have hcast_r : (2 : ℚ) * (j : ℚ) + 2 = ((2 * j + 2 : ℕ) : ℚ) := by push_cast; ring
  have hcast_j : (j : ℚ) + (1 : ℕ) = ((j + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hcast_r, hcast_j]
  calc
    (((2 * j + 2).factorial : ℚ)⁻¹) *
        ((-1 : ℚ) ^ (2 * j + 2 - (s + 1)) * ((2 * j + 2).choose (s + 1) : ℚ) *
          (((s + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) ^ (2 * m) *
          (((s + 1 : ℕ) : ℚ) * (((s + 1 : ℕ) : ℚ) - ((2 * j + 2 : ℕ) : ℚ))))
      = (((2 * j + 2).factorial : ℚ)⁻¹ *
          (((2 * j + 2).choose (s + 1) : ℚ) * ((s + 1 : ℕ) : ℚ) *
            (((s + 1 : ℕ) : ℚ) - ((2 * j + 2 : ℕ) : ℚ)))) *
        ((-1 : ℚ) ^ (2 * j + 2 - (s + 1)) *
          (((s + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) ^ (2 * m)) := by ring
    _ = (((2 * j).factorial : ℚ)⁻¹) *
          ((-1 : ℚ) ^ (2 * j - s) * ((2 * j).choose s : ℚ) *
            ((s : ℚ) - ((2 * j : ℕ) : ℚ) / 2) ^ (2 * m)) := by
          rw [hchoose, hfac, hsign, hbase]
          push_cast
          ring

/-- Exact equality $(T_{\mathbb{Z}}(2m, 2j) : \mathbb{Q}) = T(2m, 2j)$ with
`centralFactorialSecond (2 * m) (2 * j)`, proving in particular that all even-index central
factorial numbers of the second kind are integers. -/
theorem cast_evenSecond_eq_centralFactorialSecond (m j : ℕ) :
    (evenSecond m j : ℚ) = centralFactorialSecond (2 * m) (2 * j) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp [centralFactorialSecond_eq_zero_of_lt (show 0 < 2 * (j + 1) by omega)]
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [evenSecond_succ_succ, centralFactorialSecond_even_step, ← ih j, ← ih (j + 1)]
      push_cast
      ring

end CentralFactorial
