/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Characteristic-Free Two-Parameter $(\rho, q)$-Numbers

Over an arbitrary semiring or commutative ring $A$, this module develops characteristic-free
two-parameter $(\rho, q)$-integers $[n]_{\rho, q} = \sum_{i=0}^{n-1} \rho^{n-1-i} q^i$,
$(\rho, q)$-factorials $[n]_{\rho, q}!$, and Gaussian $(\rho, q)$-binomial coefficients
$\binom{n}{k}_{\rho, q}$, without dividing by $\rho - q$. Over a commutative ring they satisfy
$(\rho - q) [n]_{\rho, q} = \rho^n - q^n$, symmetry $[n]_{\rho, q} = [n]_{q, \rho}$, the
addition law $[m + n]_{\rho, q} = \rho^n [m]_{\rho, q} + q^m [n]_{\rho, q}$, multiplicativity
$[m n]_{\rho, q} = [m]_{\rho, q} [n]_{\rho^m, q^m}$, and the binomial-factorial identity; at
$\rho = 1$ they reduce to `QAnalogue.qInt`, `QAnalogue.qFactorial`, and `QAnalogue.qBinom`.

## Main declarations

* `PaperLib.QAnalogue.rhoQInt`, `PaperLib.QAnalogue.rhoQFactorial`,
  `PaperLib.QAnalogue.rhoQBinom`.
* `PaperLib.QAnalogue.rhoQInt_comm`, `PaperLib.QAnalogue.rhoQInt_self`,
  `PaperLib.QAnalogue.rhoQInt_add`, `PaperLib.QAnalogue.rhoQInt_mul`,
  `PaperLib.QAnalogue.rhoQInt_mul_sub`, `PaperLib.QAnalogue.sub_mul_rhoQInt`,
  `PaperLib.QAnalogue.rhoQInt_eq_pow_mul_qInt`,
  `PaperLib.QAnalogue.rhoQBinom_mul_rhoQFactorial`.
-/

public section

open QAnalogue

namespace PaperLib.QAnalogue

section RhoQSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- Characteristic-free $(\rho, q)$-integer $[n]_{\rho, q} = \sum_{i = 0}^{n - 1} \rho^{n - 1 - i}
q^i$ in a semiring `A`. -/
@[expose] def rhoQInt (ρ q : A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, ρ ^ (n - 1 - i) * q ^ i

/-- Definitional unfolding of `PaperLib.QAnalogue.rhoQInt`. -/
theorem rhoQInt_def (ρ q : A) (n : ℕ) :
    rhoQInt ρ q n = ∑ i ∈ Finset.range n, ρ ^ (n - 1 - i) * q ^ i := rfl

@[simp, grind =] theorem rhoQInt_zero (ρ q : A) : rhoQInt ρ q 0 = 0 := by simp [rhoQInt_def]

@[simp, grind =] theorem rhoQInt_one_right (ρ q : A) : rhoQInt ρ q 1 = 1 := by simp [rhoQInt_def]

@[simp, grind =] theorem rhoQInt_one_left (q : A) (n : ℕ) : rhoQInt (1 : A) q n = qInt q n := by
  simp [rhoQInt_def, qInt_def]

@[simp, grind =] theorem rhoQInt_right_one (ρ : A) (n : ℕ) : rhoQInt ρ (1 : A) n = qInt ρ n := by
  rw [rhoQInt_def, qInt_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n - 1 - (n - 1 - i) = i := by omega
  simp [hsub]

/-- Right-step recurrence $[n + 1]_{\rho, q} = \rho [n]_{\rho, q} + q^n$ in a semiring `A`. -/
theorem rhoQInt_succ (ρ q : A) (n : ℕ) : rhoQInt ρ q (n + 1) = ρ * rhoQInt ρ q n + q ^ n := by
  rw [rhoQInt_def, Finset.sum_range_succ, rhoQInt_def, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [← mul_assoc, ← pow_succ', show n - 1 - i + 1 = n - i by omega]

theorem map_rhoQInt (f : A →+* B) (ρ q : A) (n : ℕ) :
    f (rhoQInt ρ q n) = rhoQInt (f ρ) (f q) n := by
  simp [rhoQInt_def]

/-- Characteristic-free $(\rho, q)$-factorial $[n]_{\rho, q}! = \prod_{i=1}^n [i]_{\rho, q}$. -/
@[expose] def rhoQFactorial (ρ q : A) : ℕ → A
  | 0 => 1
  | n + 1 => rhoQFactorial ρ q n * rhoQInt ρ q (n + 1)

@[simp, grind =] theorem rhoQFactorial_zero (ρ q : A) : rhoQFactorial ρ q 0 = 1 := rfl

theorem rhoQFactorial_succ (ρ q : A) (n : ℕ) :
    rhoQFactorial ρ q (n + 1) = rhoQFactorial ρ q n * rhoQInt ρ q (n + 1) := rfl

@[simp, grind =] theorem rhoQFactorial_one_right (ρ q : A) : rhoQFactorial ρ q 1 = 1 := by
  simp [rhoQFactorial_succ]

@[simp, grind =] theorem rhoQFactorial_one_left (q : A) (n : ℕ) :
    rhoQFactorial (1 : A) q n = qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rhoQFactorial_succ, qFactorial_succ, ih, rhoQInt_one_left]

theorem map_rhoQFactorial (f : A →+* B) (ρ q : A) (n : ℕ) :
    f (rhoQFactorial ρ q n) = rhoQFactorial (f ρ) (f q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [rhoQFactorial_succ, ih, map_rhoQInt]

/-- Characteristic-free Gaussian $(\rho, q)$-binomial coefficient via the $(\rho, q)$-Pascal
recurrence. -/
@[expose] def rhoQBinom (ρ q : A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ρ ^ (n - k) * rhoQBinom ρ q n k + q ^ (k + 1) * rhoQBinom ρ q n (k + 1)

@[simp, grind =] theorem rhoQBinom_zero_right (ρ q : A) (n : ℕ) : rhoQBinom ρ q n 0 = 1 := by
  cases n <;> rfl

@[simp, grind =] theorem rhoQBinom_zero_left_succ (ρ q : A) (k : ℕ) :
    rhoQBinom ρ q 0 (k + 1) = 0 := rfl

theorem rhoQBinom_succ_succ (ρ q : A) (n k : ℕ) :
    rhoQBinom ρ q (n + 1) (k + 1) =
      ρ ^ (n - k) * rhoQBinom ρ q n k + q ^ (k + 1) * rhoQBinom ρ q n (k + 1) := rfl

@[simp, grind =] theorem rhoQBinom_eq_zero_of_lt (ρ q : A) {n k : ℕ} (h : n < k) :
    rhoQBinom ρ q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      simp [rhoQBinom_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk)]

@[simp, grind =] theorem rhoQBinom_self (ρ q : A) (n : ℕ) : rhoQBinom ρ q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [rhoQBinom_succ_succ, ih]

@[simp, grind =] theorem rhoQBinom_one_left (q : A) (n k : ℕ) :
    rhoQBinom (1 : A) q n k = qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [rhoQBinom_succ_succ, one_pow, one_mul, ih k, ih (k + 1), qBinom_succ_succ, add_comm]

end RhoQSemiring

section RhoQCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Symmetry $[n]_{\rho, q} = [n]_{q, \rho}$ in a commutative semiring `A`. -/
theorem rhoQInt_comm (ρ q : A) (n : ℕ) : rhoQInt ρ q n = rhoQInt q ρ n := by
  rw [rhoQInt_def, rhoQInt_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n - 1 - (n - 1 - i) = i := by omega
  rw [hsub, mul_comm]

/-- Left-step recurrence $[n + 1]_{\rho, q} = \rho^n + q [n]_{\rho, q}$ in a commutative
semiring `A`. -/
theorem rhoQInt_succ' (ρ q : A) (n : ℕ) : rhoQInt ρ q (n + 1) = ρ ^ n + q * rhoQInt ρ q n := by
  rw [rhoQInt_comm, rhoQInt_succ, rhoQInt_comm, add_comm]

/-- Diagonal specialization $[n]_{\rho, \rho} = n \rho^{n - 1}$. -/
theorem rhoQInt_self (ρ : A) (n : ℕ) : rhoQInt ρ ρ n = (n : A) * ρ ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [rhoQInt_def, Nat.add_sub_cancel]
    have hconst : ∀ i ∈ Finset.range (m + 1), ρ ^ (m - i) * ρ ^ i = ρ ^ m := fun i hi ↦ by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Addition law $[m + n]_{\rho, q} = \rho^n [m]_{\rho, q} + q^m [n]_{\rho, q}$. -/
theorem rhoQInt_add (ρ q : A) (m n : ℕ) :
    rhoQInt ρ q (m + n) = ρ ^ n * rhoQInt ρ q m + q ^ m * rhoQInt ρ q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, rhoQInt_succ, ih, rhoQInt_succ, mul_add, pow_succ', mul_assoc ρ (ρ ^ n),
      mul_left_comm ρ (q ^ m), mul_add, ← pow_add, add_assoc]

/-- Multiplicativity $[m n]_{\rho, q} = [m]_{\rho, q} [n]_{\rho^m, q^m}$. -/
theorem rhoQInt_mul (ρ q : A) (m n : ℕ) :
    rhoQInt ρ q (m * n) = rhoQInt ρ q m * rhoQInt (ρ ^ m) (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, rhoQInt_add, ih, rhoQInt_succ, pow_mul]
    ring

/-- Fundamental binomial-factorial identity
$\binom{n}{k}_{\rho, q} [k]_{\rho, q}! [n-k]_{\rho, q}! = [n]_{\rho, q}!$ for $k \le n$. -/
theorem rhoQBinom_mul_rhoQFactorial (ρ q : A) :
    ∀ {n k : ℕ}, k ≤ n →
      rhoQBinom ρ q n k * rhoQFactorial ρ q k * rhoQFactorial ρ q (n - k) = rhoQFactorial ρ q n
  | n, 0, _ => by simp
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    rcases eq_or_lt_of_le hk with heq | hlt
    · have hk_eq : k = n := by omega
      subst hk_eq; simp
    · have hle1 : k ≤ n := by omega
      have hle2 : k + 1 ≤ n := by omega
      have ih1 := rhoQBinom_mul_rhoQFactorial ρ q hle1
      have ih2 := rhoQBinom_mul_rhoQFactorial ρ q hle2
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hsum_idx : (k + 1) + (n - k) = n + 1 := by omega
      rw [rhoQBinom_succ_succ, add_mul, add_mul, Nat.succ_sub_succ]
      have t1 : ρ ^ (n - k) * rhoQBinom ρ q n k * rhoQFactorial ρ q (k + 1) *
          rhoQFactorial ρ q (n - k) =
          rhoQFactorial ρ q n * (ρ ^ (n - k) * rhoQInt ρ q (k + 1)) := by
        rw [rhoQFactorial_succ ρ q k]
        calc
          ρ ^ (n - k) * rhoQBinom ρ q n k * (rhoQFactorial ρ q k * rhoQInt ρ q (k + 1)) *
              rhoQFactorial ρ q (n - k)
            = (rhoQBinom ρ q n k * rhoQFactorial ρ q k * rhoQFactorial ρ q (n - k)) *
                (ρ ^ (n - k) * rhoQInt ρ q (k + 1)) := by ring
          _ = rhoQFactorial ρ q n * (ρ ^ (n - k) * rhoQInt ρ q (k + 1)) := by rw [ih1]
      have t2 : q ^ (k + 1) * rhoQBinom ρ q n (k + 1) * rhoQFactorial ρ q (k + 1) *
          rhoQFactorial ρ q (n - k) =
          rhoQFactorial ρ q n * (q ^ (k + 1) * rhoQInt ρ q (n - k)) := by
        rw [hsub, rhoQFactorial_succ ρ q (n - (k + 1)), ← hsub]
        calc
          q ^ (k + 1) * rhoQBinom ρ q n (k + 1) * rhoQFactorial ρ q (k + 1) *
              (rhoQFactorial ρ q (n - (k + 1)) * rhoQInt ρ q (n - k))
            = (rhoQBinom ρ q n (k + 1) * rhoQFactorial ρ q (k + 1) *
                rhoQFactorial ρ q (n - (k + 1))) * (q ^ (k + 1) * rhoQInt ρ q (n - k)) := by ring
          _ = rhoQFactorial ρ q n * (q ^ (k + 1) * rhoQInt ρ q (n - k)) := by rw [ih2]
      rw [t1, t2, ← mul_add, ← rhoQInt_add, hsum_idx, rhoQFactorial_succ]

end RhoQCommSemiring

section RhoQRingField

/-- Right telescoping identity $[n]_{\rho, q} (\rho - q) = \rho^n - q^n$ in a commutative ring. -/
theorem rhoQInt_mul_sub {A : Type*} [CommRing A] (ρ q : A) (n : ℕ) :
    rhoQInt ρ q n * (ρ - q) = ρ ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rhoQInt_succ, add_mul, mul_assoc, ih, pow_succ', pow_succ']
    ring

/-- Left telescoping identity $(\rho - q) [n]_{\rho, q} = \rho^n - q^n$ in a commutative ring. -/
theorem sub_mul_rhoQInt {A : Type*} [CommRing A] (ρ q : A) (n : ℕ) :
    (ρ - q) * rhoQInt ρ q n = ρ ^ n - q ^ n := by
  rw [mul_comm, rhoQInt_mul_sub]

/-- Reduction $[n]_{\rho, q} = \rho^{n - 1} [n]_{q / \rho}$ for $\rho \ne 0$ and $n \ge 1$. -/
theorem rhoQInt_eq_pow_mul_qInt {K : Type*} [Field K] {ρ : K} (hρ : ρ ≠ 0) (q : K)
    {n : ℕ} (hn : 1 ≤ n) :
    rhoQInt ρ q n = ρ ^ (n - 1) * qInt (q / ρ) n := by
  rw [rhoQInt_def, qInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [div_pow, mul_div_assoc', mul_comm (ρ ^ (n - 1)), ← mul_div_assoc',
    ← show ρ ^ (n - 1 - i) * ρ ^ i = ρ ^ (n - 1) by rw [← pow_add, Nat.sub_add_cancel (by omega)],
    mul_div_cancel_right₀ _ (pow_ne_zero i hρ), mul_comm]

end RhoQRingField

end PaperLib.QAnalogue
