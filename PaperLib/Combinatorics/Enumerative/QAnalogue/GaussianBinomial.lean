module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Tactic.Ring

/-!
# Canonical $q$-Numbers, $q$-Factorials, Finite $q$-Pochhammer Symbols, and Gaussian Binomials

This module establishes the canonical enumerative-combinatorics $q$-analogue suite in
`Combinatorics.QAnalogue`, bridging `PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial`
and `PaperLib.RingTheory.HabiroRing.QAnalogue` over arbitrary associative unital semirings and
commutative rings without dividing by $1 - q$.

## Main declarations

- `Combinatorics.QAnalogue.qNat`: the $q$-integer $[n]_q = \sum_{i = 0}^{n - 1} q^i$ over any
  semiring $R$, together with recurrences, addition/multiplication laws, ring-homomorphism
  naturality, commutation with $q$, telescoping identities over rings, and positivity over
  $\mathbb{N}$.
- `Combinatorics.QAnalogue.qFact`: the $q$-factorial $[n]_q! = \prod_{k = 1}^{n} [k]_q$ over any
  commutative semiring $R$, with recurrences, specialization at $q = 1$, naturality, and
  positivity over $\mathbb{N}$.
- `Combinatorics.QAnalogue.qPochhammerFin`: the finite $q$-Pochhammer symbol
  $(a; q)_n = \prod_{k = 0}^{n - 1} (1 - a q^k)$ over any commutative ring $R$, with shift
  identities, naturality, and factorization $(q; q)_n = (1 - q)^n [n]_q!$.
- `Combinatorics.QAnalogue.qChoosePoly`, `Combinatorics.QAnalogue.qChoose`: the universal
  Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in \mathbb{N}[X]$ defined by the $q$-Pascal
  recurrence and its canonical evaluation $\binom{n}{k}_q$ in any semiring $R$.
- `Combinatorics.QAnalogue.qChoose_succ_succ`, `Combinatorics.QAnalogue.qChoose_succ_succ_dual`,
  `Combinatorics.QAnalogue.map_qChoose`, `Combinatorics.QAnalogue.qChoose_eval_one`,
  `Combinatorics.QAnalogue.qChoose_symm`, `Combinatorics.QAnalogue.qChoose_mul_qFact_mul_qFact`:
  both $q$-Pascal recurrences, ring-homomorphism naturality, $q = 1$ specialization, reflection
  symmetry, and the denominator-cleared $q$-factorial product formula.
- `Combinatorics.QAnalogue.monic_qChoosePoly`, `Combinatorics.QAnalogue.natDegree_qChoosePoly`,
  `Combinatorics.QAnalogue.monic_qChoose_X`, `Combinatorics.QAnalogue.natDegree_qChoose_X`,
  `Combinatorics.QAnalogue.coeff_qChoose_X_nonneg`: monicity, exact degree $k (n - k)$, and
  coefficient nonnegativity of the Gaussian $q$-binomial polynomials.
-/

public section

namespace Combinatorics.QAnalogue

section QNat

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The $q$-analogue of a natural number $n \in \mathbb{N}$ in a semiring `R`, defined by the
finite geometric sum $[n]_q = \sum_{i = 0}^{n - 1} q^i$. -/
def qNat (q : R) (n : ℕ) : R := ∑ i ∈ Finset.range n, q ^ i

/-- Explicit unfolding of `Combinatorics.QAnalogue.qNat` as a finite geometric sum. -/
theorem qNat_def (q : R) (n : ℕ) : qNat q n = ∑ i ∈ Finset.range n, q ^ i := by rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qNat` with `QAnalogue.qInt`. -/
theorem qNat_eq_habiro_qInt (q : R) (n : ℕ) : qNat q n = _root_.QAnalogue.qInt q n := by rfl

/-- Base case $[0]_q = 0$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_zero (q : R) : qNat q 0 = 0 := by simp [qNat_def]

/-- Evaluation $[1]_q = 1$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_one_right (q : R) : qNat q 1 = 1 := by simp [qNat_def]

/-- Specialization $[n]_1 = n$ at $q = 1$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_one_left (n : ℕ) : qNat (1 : R) n = (n : R) := by simp [qNat_def]

/-- Specialization $[n + 1]_0 = 1$ at $q = 0$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_zero_left_succ (n : ℕ) : qNat (0 : R) (n + 1) = 1 := by
  rw [qNat_def, Finset.sum_range_succ']
  simp

/-- Right-step recurrence $[n + 1]_q = [n]_q + q^n$ in a semiring `R`. -/
theorem qNat_succ (q : R) (n : ℕ) : qNat q (n + 1) = qNat q n + q ^ n :=
  _root_.QAnalogue.qInt_succ q n

/-- Left-step recurrence $[n + 1]_q = 1 + q [n]_q$ in a semiring `R`. -/
theorem qNat_succ' (q : R) (n : ℕ) : qNat q (n + 1) = 1 + q * qNat q n :=
  _root_.QAnalogue.qInt_succ' q n

/-- Addition law $[m + n]_q = [m]_q + q^m [n]_q$ in a semiring `R`. -/
theorem qNat_add (q : R) (m n : ℕ) : qNat q (m + n) = qNat q m + q ^ m * qNat q n :=
  _root_.QAnalogue.qInt_add q m n

/-- Multiplicative composition law $[m n]_q = [m]_q [n]_{q^m}$ in a semiring `R`. -/
theorem qNat_mul (q : R) (m n : ℕ) : qNat q (m * n) = qNat q m * qNat (q ^ m) n :=
  _root_.QAnalogue.qInt_mul q m n

/-- Every semiring homomorphism preserves `Combinatorics.QAnalogue.qNat`. -/
theorem map_qNat (f : R →+* S) (q : R) (n : ℕ) : f (qNat q n) = qNat (f q) n :=
  _root_.QAnalogue.map_qInt f q n

/-- In any semiring `R`, $q$ commutes multiplicatively with $[n]_q$. -/
theorem commute_qNat (q : R) (n : ℕ) : Commute q (qNat q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qNat_succ]
    exact ih.add_right ((Commute.refl q).pow_right n)

/-- Left telescoping identity $(1 - q) [n]_q = 1 - q^n$ in any ring `A`. -/
theorem one_sub_mul_qNat {A : Type*} [Ring A] (q : A) (n : ℕ) :
    (1 - q) * qNat q n = 1 - q ^ n :=
  _root_.QAnalogue.one_sub_mul_qInt q n

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ in any ring `A`. -/
theorem qNat_mul_sub_one {A : Type*} [Ring A] (q : A) (n : ℕ) :
    qNat q n * (q - 1) = q ^ n - 1 :=
  _root_.QAnalogue.qInt_mul_sub_one q n

/-- For natural numbers $q, n \in \mathbb{N}$ with $n > 0$, $[n]_q > 0$. -/
theorem qNat_pos (q : ℕ) {n : ℕ} (hn : 0 < n) : 0 < qNat q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [qNat_succ']
  exact Nat.add_pos_left Nat.one_pos _

end QNat

section QFact

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The $q$-factorial $[n]_q! = \prod_{k = 1}^{n} [k]_q$ over a commutative semiring `R`. -/
def qFact (q : R) (n : ℕ) : R := ∏ k ∈ Finset.Icc 1 n, qNat q k

/-- Explicit unfolding of `Combinatorics.QAnalogue.qFact` as a product over `Finset.Icc 1 n`. -/
theorem qFact_def (q : R) (n : ℕ) : qFact q n = ∏ k ∈ Finset.Icc 1 n, qNat q k := by rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qFact` with `QAnalogue.qFactorial`. -/
theorem qFact_eq_habiro_qFactorial (q : R) (n : ℕ) :
    qFact q n = _root_.QAnalogue.qFactorial q n :=
  (_root_.QAnalogue.qFactorial_eq_prod_Icc q n).symm

/-- Base case $[0]_q! = 1$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem qFact_zero (q : R) : qFact q 0 = 1 := by simp [qFact_def]

/-- Evaluation $[1]_q! = 1$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem qFact_one_right (q : R) : qFact q 1 = 1 := by simp [qFact_def]

/-- Step recurrence $[n + 1]_q! = [n]_q! [n + 1]_q$ in a commutative semiring `R`. -/
theorem qFact_succ (q : R) (n : ℕ) : qFact q (n + 1) = qFact q n * qNat q (n + 1) := by
  rw [qFact_eq_habiro_qFactorial, qFact_eq_habiro_qFactorial, qNat_eq_habiro_qInt,
    _root_.QAnalogue.qFactorial_succ]

/-- Product representation $[n]_q! = \prod_{k = 0}^{n - 1} [k + 1]_q$ over `Finset.range n`. -/
theorem qFact_eq_prod_range (q : R) (n : ℕ) :
    qFact q n = ∏ k ∈ Finset.range n, qNat q (k + 1) := by
  rw [qFact_eq_habiro_qFactorial, _root_.QAnalogue.qFactorial_def]
  rfl

/-- Specialization $[n]_1! = n!$ at $q = 1$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem qFact_one_left (n : ℕ) : qFact (1 : R) n = (n.factorial : R) := by
  rw [qFact_eq_habiro_qFactorial, _root_.QAnalogue.qFactorial_one_left]

/-- Every semiring homomorphism between commutative semirings preserves `qFact`. -/
theorem map_qFact (f : R →+* S) (q : R) (n : ℕ) : f (qFact q n) = qFact (f q) n := by
  rw [qFact_eq_habiro_qFactorial, qFact_eq_habiro_qFactorial, _root_.QAnalogue.map_qFactorial]

/-- For all natural numbers $q, n \in \mathbb{N}$, $[n]_q! > 0$. -/
theorem qFact_pos (q n : ℕ) : 0 < qFact q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFact_succ]
    exact Nat.mul_pos ih (qNat_pos q (Nat.succ_pos n))

end QFact

section QPochhammerFin

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The finite $q$-Pochhammer symbol $(a; q)_n = \prod_{k = 0}^{n - 1} (1 - a q^k)$ over a
commutative ring `R`. -/
def qPochhammerFin (a q : R) (n : ℕ) : R := ∏ k ∈ Finset.range n, (1 - a * q ^ k)

/-- Explicit unfolding of `Combinatorics.QAnalogue.qPochhammerFin`. -/
theorem qPochhammerFin_def (a q : R) (n : ℕ) :
    qPochhammerFin a q n = ∏ k ∈ Finset.range n, (1 - a * q ^ k) := by rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qPochhammerFin` with `QAnalogue.qPochhammer`. -/
theorem qPochhammerFin_eq_habiro (a q : R) (n : ℕ) :
    qPochhammerFin a q n = _root_.QAnalogue.qPochhammer a q n := by rfl

/-- Empty product base case $(a; q)_0 = 1$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_zero (a q : R) : qPochhammerFin a q 0 = 1 := by
  simp [qPochhammerFin_def]

/-- Length-one evaluation $(a; q)_1 = 1 - a$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_one (a q : R) : qPochhammerFin a q 1 = 1 - a := by
  simp [qPochhammerFin_def]

/-- Right-step recurrence $(a; q)_{n + 1} = (a; q)_n (1 - a q^n)$ in a commutative ring `R`. -/
theorem qPochhammerFin_succ (a q : R) (n : ℕ) :
    qPochhammerFin a q (n + 1) = qPochhammerFin a q n * (1 - a * q ^ n) :=
  _root_.QAnalogue.qPochhammer_succ_right a q n

/-- Left-step recurrence $(a; q)_{n + 1} = (1 - a) (a q; q)_n$ in a commutative ring `R`. -/
theorem qPochhammerFin_succ_left (a q : R) (n : ℕ) :
    qPochhammerFin a q (n + 1) = (1 - a) * qPochhammerFin (a * q) q n :=
  _root_.QAnalogue.qPochhammer_succ_left a q n

/-- Shift-product identity $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$ in a commutative ring `R`. -/
theorem qPochhammerFin_add (a q : R) (m n : ℕ) :
    qPochhammerFin a q (m + n) = qPochhammerFin a q m * qPochhammerFin (a * q ^ m) q n :=
  _root_.QAnalogue.qPochhammer_add a q m n

/-- Specialization $(0; q)_n = 1$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_zero_left (q : R) (n : ℕ) : qPochhammerFin 0 q n = 1 := by
  simp [qPochhammerFin_def]

/-- Specialization $(a; 1)_n = (1 - a)^n$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_one_right (a : R) (n : ℕ) : qPochhammerFin a 1 n = (1 - a) ^ n := by
  simp [qPochhammerFin_def]

/-- Every ring homomorphism between commutative rings preserves `qPochhammerFin`. -/
theorem map_qPochhammerFin (f : R →+* S) (a q : R) (n : ℕ) :
    f (qPochhammerFin a q n) = qPochhammerFin (f a) (f q) n :=
  _root_.QAnalogue.map_qPochhammer f a q n

/-- Factorization $(q; q)_n = (1 - q)^n [n]_q!$ relating the finite $q$-Pochhammer symbol and the
$q$-factorial in a commutative ring `R`. -/
theorem qPochhammerFin_self_eq_one_sub_pow_mul_qFact (q : R) (n : ℕ) :
    qPochhammerFin q q n = (1 - q) ^ n * qFact q n := by
  rw [qPochhammerFin_eq_habiro, qFact_eq_habiro_qFactorial,
    _root_.QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]

end QPochhammerFin

section QChoosePolyAndEval

open scoped Polynomial

/-- The universal Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in \mathbb{N}[X]$, defined by
the $q$-Pascal recursion $\binom{n}{0}_X = 1$, $\binom{0}{k + 1}_X = 0$, and
$\binom{n + 1}{k + 1}_X = X^{k + 1} \binom{n}{k + 1}_X + \binom{n}{k}_X$. -/
noncomputable def qChoosePoly : ℕ → ℕ → ℕ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1) + qChoosePoly n k

/-- Explicit structural unfolding of `Combinatorics.QAnalogue.qChoosePoly`. -/
theorem qChoosePoly_def (n k : ℕ) :
    qChoosePoly n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 => Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1) + qChoosePoly n k := by
  cases n <;> cases k <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_X = 1$ in $\mathbb{N}[X]$. -/
@[simp, grind =]
theorem qChoosePoly_zero_right (n : ℕ) : qChoosePoly n 0 = 1 := by cases n <;> rfl

/-- Left-zero boundary value $\binom{0}{k + 1}_X = 0$ in $\mathbb{N}[X]$. -/
@[grind =]
theorem qChoosePoly_zero_left_succ (k : ℕ) : qChoosePoly 0 (k + 1) = 0 := by rfl

/-- Primary $q$-Pascal recurrence for `Combinatorics.QAnalogue.qChoosePoly` in $\mathbb{N}[X]$. -/
theorem qChoosePoly_succ_succ (n k : ℕ) :
    qChoosePoly (n + 1) (k + 1) =
      Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1) + qChoosePoly n k := by rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qChoosePoly` with `QAnalogue.polyQBinom ℕ`. -/
theorem qChoosePoly_eq_habiro_polyQBinom (n k : ℕ) :
    qChoosePoly n k = _root_.QAnalogue.polyQBinom ℕ n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [qChoosePoly_zero_left_succ, _root_.QAnalogue.polyQBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qChoosePoly_succ_succ, _root_.QAnalogue.polyQBinom_succ_succ, ih (k + 1), ih k]

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ in any associative unital semiring `R`,
defined as the canonical evaluation of the universal polynomial `qChoosePoly n k` at `q : R`. -/
noncomputable def qChoose {R : Type*} [Semiring R] (q : R) (n k : ℕ) : R :=
  Polynomial.aeval q (qChoosePoly n k)

/-- Explicit unfolding of `Combinatorics.QAnalogue.qChoose` via `Polynomial.aeval`. -/
theorem qChoose_def {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = Polynomial.aeval q (qChoosePoly n k) := by rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qChoose` with `QAnalogue.qBinom`. -/
theorem qChoose_eq_habiro_qBinom {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = _root_.QAnalogue.qBinom q n k := by
  rw [qChoose_def, qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.aeval_polyQBinom]

/-- Bridge identifying `Combinatorics.QAnalogue.qChoose` with the linear-algebraic `qBinom`. -/
theorem qChoose_eq_qBinom {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qChoose_def]
    | succ k => simp [qChoose_def, qChoosePoly_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => simp [qChoose_def]
    | succ k =>
      rw [qChoose_def, qChoosePoly_succ_succ, map_add, map_mul, map_pow, Polynomial.aeval_X,
        ← qChoose_def, ← qChoose_def, ih (k + 1), ih k, qBinom_succ_succ]

end QChoosePolyAndEval

section SemiringIdentities

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_zero_right (q : R) (n : ℕ) : qChoose q n 0 = 1 := by
  simp [qChoose_def]

/-- Left-zero boundary value $\binom{0}{k + 1}_q = 0$ in any semiring `R`. -/
@[grind =]
theorem qChoose_zero_left_succ (q : R) (k : ℕ) : qChoose q 0 (k + 1) = 0 := by
  simp [qChoose_def, qChoosePoly_zero_left_succ]

/-- Primary $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q + \binom{n}{k}_q$ in any semiring `R`. -/
theorem qChoose_succ_succ (q : R) (n k : ℕ) :
    qChoose q (n + 1) (k + 1) = q ^ (k + 1) * qChoose q n (k + 1) + qChoose q n k := by
  rw [qChoose_eq_habiro_qBinom, qChoose_eq_habiro_qBinom, qChoose_eq_habiro_qBinom,
    _root_.QAnalogue.qBinom_succ_succ]

/-- Dual $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_q = q^{n - k} \binom{n}{k}_q + \binom{n}{k + 1}_q$ in any semiring `R`. -/
theorem qChoose_succ_succ_dual (q : R) (n k : ℕ) :
    qChoose q (n + 1) (k + 1) = q ^ (n - k) * qChoose q n k + qChoose q n (k + 1) := by
  rw [qChoose_eq_qBinom, qChoose_eq_qBinom, qChoose_eq_qBinom, qBinom_succ_succ_dual]

/-- Vanishing above the diagonal: $\binom{n}{k}_q = 0$ whenever $n < k$. -/
@[simp, grind =]
theorem qChoose_eq_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : qChoose q n k = 0 := by
  rw [qChoose_eq_habiro_qBinom, _root_.QAnalogue.qBinom_eq_zero_of_lt q h]

/-- Diagonal evaluation $\binom{n}{n}_q = 1$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_self (q : R) (n : ℕ) : qChoose q n n = 1 := by
  rw [qChoose_eq_habiro_qBinom, _root_.QAnalogue.qBinom_self]

/-- First column evaluation $\binom{n}{1}_q = [n]_q$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_one_right (q : R) (n : ℕ) : qChoose q n 1 = qNat q n := by
  rw [qChoose_eq_habiro_qBinom, qNat_eq_habiro_qInt, _root_.QAnalogue.qBinom_one_right]

/-- Ring-homomorphism naturality: every semiring homomorphism $f : R \to+* S$ satisfies
$f\bigl(\binom{n}{k}_q\bigr) = \binom{n}{k}_{f(q)}$. -/
theorem map_qChoose (f : R →+* S) (q : R) (n k : ℕ) :
    f (qChoose q n k) = qChoose (f q) n k := by
  rw [qChoose_eq_habiro_qBinom, qChoose_eq_habiro_qBinom, _root_.QAnalogue.map_qBinom]

/-- Specialization at $q = 1$: $\binom{n}{k}_1 = \binom{n}{k}$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_eval_one (n k : ℕ) : qChoose (1 : R) n k = (n.choose k : R) := by
  rw [qChoose_eq_habiro_qBinom, _root_.QAnalogue.qBinom_one_left]

/-- Specialization at $q = 0$: $\binom{n}{k}_0 = 1$ if $k \le n$ and $0$ otherwise. -/
theorem qChoose_eval_zero (n k : ℕ) : qChoose (0 : R) n k = if k ≤ n then 1 else 0 := by
  rw [qChoose_eq_qBinom, qBinom_zero_eq_ite]

/-- Reflection symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for $k \le n$ in any semiring `R`. -/
theorem qChoose_symm (q : R) {n k : ℕ} (h : k ≤ n) : qChoose q n (n - k) = qChoose q n k := by
  rw [qChoose_eq_habiro_qBinom, qChoose_eq_habiro_qBinom, _root_.QAnalogue.qBinom_sub_self q h]

/-- In any semiring `R`, $q$ commutes multiplicatively with $\binom{n}{k}_q$. -/
theorem commute_qChoose (q : R) (n k : ℕ) : Commute q (qChoose q n k) := by
  rw [qChoose_eq_qBinom]
  exact commute_qBinom q n k

/-- For natural numbers $q, n, k \in \mathbb{N}$ with $k \le n$, $\binom{n}{k}_q > 0$. -/
theorem qChoose_pos (q : ℕ) {n k : ℕ} (h : k ≤ n) : 0 < qChoose q n k := by
  rw [qChoose_eq_qBinom]
  exact Nat.qBinom_pos q h

end SemiringIdentities

section CommSemiringIdentities

variable {R : Type*} [CommSemiring R]

/-- Multiplicative $q$-factorial formula over any commutative semiring `R`: for $k \le n$,
$\binom{n}{k}_q [k]_q! [n - k]_q! = [n]_q!$. -/
theorem qChoose_mul_qFact_mul_qFact (q : R) {n k : ℕ} (h : k ≤ n) :
    qChoose q n k * qFact q k * qFact q (n - k) = qFact q n := by
  rw [qChoose_eq_habiro_qBinom, qFact_eq_habiro_qFactorial, qFact_eq_habiro_qFactorial,
    qFact_eq_habiro_qFactorial, _root_.QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q h]

/-- Absorption identity $\binom{n + 1}{k + 1}_q [k + 1]_q = [n + 1]_q \binom{n}{k}_q$ in any
commutative semiring `R`. -/
theorem qChoose_succ_mul_qNat (q : R) (n k : ℕ) :
    qChoose q (n + 1) (k + 1) * qNat q (k + 1) = qNat q (n + 1) * qChoose q n k := by
  rw [qChoose_eq_habiro_qBinom, qChoose_eq_habiro_qBinom, qNat_eq_habiro_qInt, qNat_eq_habiro_qInt,
    _root_.QAnalogue.qBinom_succ_mul_qInt]

/-- Dual absorption identity $\binom{n + 1}{k}_q [n + 1 - k]_q = [n + 1]_q \binom{n}{k}_q$ in any
commutative semiring `R`. -/
theorem qChoose_mul_qNat_sub (q : R) (n k : ℕ) :
    qChoose q (n + 1) k * qNat q (n + 1 - k) = qNat q (n + 1) * qChoose q n k := by
  rw [qChoose_eq_habiro_qBinom, qChoose_eq_habiro_qBinom, qNat_eq_habiro_qInt, qNat_eq_habiro_qInt,
    _root_.QAnalogue.qBinom_mul_qInt_sub]

end CommSemiringIdentities

section PolynomialStructure

open scoped Polynomial

/-- Vanishing of `qChoosePoly n k` when $n < k$. -/
@[simp, grind =]
theorem qChoosePoly_eq_zero_of_lt {n k : ℕ} (h : n < k) : qChoosePoly n k = 0 := by
  rw [qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.polyQBinom_def,
    _root_.QAnalogue.qBinom_eq_zero_of_lt _ h]

/-- Diagonal evaluation $\binom{n}{n}_X = 1$ in $\mathbb{N}[X]$. -/
@[simp, grind =]
theorem qChoosePoly_self (n : ℕ) : qChoosePoly n n = 1 := by
  rw [qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.polyQBinom_def,
    _root_.QAnalogue.qBinom_self]

/-- First column evaluation $\binom{n}{1}_X = [n]_X$ in $\mathbb{N}[X]$. -/
@[simp, grind =]
theorem qChoosePoly_one_right (n : ℕ) : qChoosePoly n 1 = qNat (Polynomial.X : ℕ[X]) n := by
  rw [qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.polyQBinom_def,
    _root_.QAnalogue.qBinom_one_right, qNat_eq_habiro_qInt]

/-- Dual $q$-Pascal recurrence for `qChoosePoly` in $\mathbb{N}[X]$. -/
theorem qChoosePoly_succ_succ_dual (n k : ℕ) :
    qChoosePoly (n + 1) (k + 1) =
      Polynomial.X ^ (n - k) * qChoosePoly n k + qChoosePoly n (k + 1) := by
  rw [qChoosePoly_eq_habiro_polyQBinom, qChoosePoly_eq_habiro_polyQBinom,
    qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.polyQBinom_def,
    _root_.QAnalogue.polyQBinom_def, _root_.QAnalogue.polyQBinom_def,
    _root_.QAnalogue.qBinom_succ_succ', add_comm]

/-- Reflection symmetry $\binom{n}{n - k}_X = \binom{n}{k}_X$ for $k \le n$ in $\mathbb{N}[X]$. -/
theorem qChoosePoly_symm {n k : ℕ} (h : k ≤ n) : qChoosePoly n (n - k) = qChoosePoly n k := by
  rw [qChoosePoly_eq_habiro_polyQBinom, qChoosePoly_eq_habiro_polyQBinom,
    _root_.QAnalogue.polyQBinom_def, _root_.QAnalogue.polyQBinom_def,
    _root_.QAnalogue.qBinom_sub_self _ h]

/-- Evaluating `qChoosePoly n k` at $1 \in \mathbb{N}$ gives $\binom{n}{k}$. -/
@[simp, grind =]
theorem qChoosePoly_eval_one (n k : ℕ) : (qChoosePoly n k).eval 1 = n.choose k := by
  rw [qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.polyQBinom_eval_one, Nat.cast_id]

/-- For $k \le n$, the constant term of $\binom{n}{k}_X \in \mathbb{N}[X]$ is $1$. -/
@[simp, grind =]
theorem qChoosePoly_coeff_zero {n k : ℕ} (h : k ≤ n) : (qChoosePoly n k).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, qChoosePoly_eq_habiro_polyQBinom,
    _root_.QAnalogue.eval_polyQBinom, ← qChoose_eq_habiro_qBinom, qChoose_eval_zero]
  simp [h]

private theorem monic_and_natDegree_qChoosePoly :
    ∀ n k : ℕ, k ≤ n →
      (qChoosePoly n k).Monic ∧ (qChoosePoly n k).natDegree = k * (n - k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [Polynomial.monic_one]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [Polynomial.monic_one]
    | succ k =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hkn
      · simp [Polynomial.monic_one]
      · have hk1 : k + 1 ≤ n := hkn
        have hk0 : k ≤ n := Nat.le_of_lt hkn
        obtain ⟨hm1, hd1⟩ := ih (k + 1) hk1
        obtain ⟨hm2, hd2⟩ := ih k hk0
        have hmX : (Polynomial.X ^ (k + 1) : ℕ[X]).Monic := Polynomial.monic_X_pow (k + 1)
        have hmp1 : (Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1)).Monic := hmX.mul hm1
        have hdp1 :
            (Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1)).natDegree =
              (k + 1) * (n + 1 - (k + 1)) := by
          rw [hmX.natDegree_mul hm1, Polynomial.natDegree_X_pow, hd1]
          have hsub1 : n + 1 - (k + 1) = n - k := by omega
          have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
          rw [hsub1, hsub2, mul_add, mul_one, add_comm]
        have hlt :
            (qChoosePoly n k).natDegree <
              (Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1)).natDegree := by
          rw [hd2, hdp1]
          have hsub : n + 1 - (k + 1) = n - k := by omega
          have hpos : 0 < n - k := by omega
          rw [hsub, add_mul, one_mul]
          exact Nat.lt_add_of_pos_right hpos
        have hdeg_lt :
            (qChoosePoly n k).degree <
              (Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1)).degree := by
          have hne : Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1) ≠ 0 := hmp1.ne_zero
          rw [Polynomial.degree_eq_natDegree hne]
          exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
        refine ⟨?_, ?_⟩
        · rw [qChoosePoly_succ_succ]
          exact hmp1.add_of_left hdeg_lt
        · rw [qChoosePoly_succ_succ, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdp1]

/-- For every $k \le n$, the universal Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in \mathbb{N}[X]$ is monic. -/
theorem monic_qChoosePoly {n k : ℕ} (h : k ≤ n) : (qChoosePoly n k).Monic :=
  (monic_and_natDegree_qChoosePoly n k h).1

/-- For every $k \le n$, the universal Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in \mathbb{N}[X]$ has exact degree $k (n - k)$. -/
theorem natDegree_qChoosePoly {n k : ℕ} (h : k ≤ n) :
    (qChoosePoly n k).natDegree = k * (n - k) :=
  (monic_and_natDegree_qChoosePoly n k h).2

/-- For every $k \le n$, the leading coefficient of $\binom{n}{k}_X \in \mathbb{N}[X]$ is $1$. -/
@[simp, grind =]
theorem qChoosePoly_leadingCoeff {n k : ℕ} (h : k ≤ n) : (qChoosePoly n k).leadingCoeff = 1 :=
  (monic_qChoosePoly h).leadingCoeff

/-- Over any semiring `R`, mapping `qChoosePoly n k` along `Nat.castRingHom R` produces the
polynomial Gaussian $q$-binomial $\binom{n}{k}_X \in R[X]$. -/
theorem map_qChoosePoly_eq_qChoose_X (R : Type*) [Semiring R] (n k : ℕ) :
    (qChoosePoly n k).map (Nat.castRingHom R) = qChoose (Polynomial.X : R[X]) n k := by
  rw [qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.map_polyQBinom,
    qChoose_eq_habiro_qBinom, _root_.QAnalogue.polyQBinom_def]

/-- Over any semiring `R`, for $k \le n$, the Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in R[X]$ is monic. -/
theorem monic_qChoose_X (R : Type*) [Semiring R] {n k : ℕ} (h : k ≤ n) :
    (qChoose (Polynomial.X : R[X]) n k).Monic := by
  rw [← map_qChoosePoly_eq_qChoose_X]
  exact (monic_qChoosePoly h).map (Nat.castRingHom R)

/-- Over any nontrivial semiring `R`, for $k \le n$, the Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in R[X]$ has exact degree $k (n - k)$. -/
theorem natDegree_qChoose_X (R : Type*) [Semiring R] [Nontrivial R] {n k : ℕ} (h : k ≤ n) :
    (qChoose (Polynomial.X : R[X]) n k).natDegree = k * (n - k) := by
  rw [← map_qChoosePoly_eq_qChoose_X]
  refine le_antisymm ?_ ?_
  · calc ((qChoosePoly n k).map (Nat.castRingHom R)).natDegree
        ≤ (qChoosePoly n k).natDegree := Polynomial.natDegree_map_le
      _ = k * (n - k) := natDegree_qChoosePoly h
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map, ← natDegree_qChoosePoly h, ← Polynomial.leadingCoeff,
      qChoosePoly_leadingCoeff h, map_one]
    exact one_ne_zero

/-- Every coefficient of $\binom{n}{k}_X \in R[X]$ is the natural-number cast of the corresponding
coefficient of `qChoosePoly n k` in $\mathbb{N}[X]$. -/
theorem coeff_qChoose_X_eq_natCast (R : Type*) [Semiring R] (n k d : ℕ) :
    (qChoose (Polynomial.X : R[X]) n k).coeff d = ((qChoosePoly n k).coeff d : R) := by
  rw [← map_qChoosePoly_eq_qChoose_X, Polynomial.coeff_map, eq_natCast]

/-- Every coefficient of $\binom{n}{k}_X \in R[X]$ is nonnegative in any ordered semiring `R`. -/
theorem coeff_qChoose_X_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n k d : ℕ) : 0 ≤ (qChoose (Polynomial.X : R[X]) n k).coeff d := by
  rw [coeff_qChoose_X_eq_natCast]
  exact Nat.cast_nonneg _

end PolynomialStructure

section Witnesses

open scoped Polynomial

/-- Concrete evaluation witness: $[4]_2 = 1 + 2 + 4 + 8 = 15$. -/
theorem qNat_two_four : qNat (2 : ℕ) 4 = 15 := by
  rw [qNat_def]
  decide

/-- Concrete evaluation witness: $[3]_2! = [1]_2 [2]_2 [3]_2 = 1 \cdot 3 \cdot 7 = 21$. -/
theorem qFact_two_three : qFact (2 : ℕ) 3 = 21 := by
  rw [qFact_def]
  simp only [qNat_def]
  decide

/-- Concrete evaluation witness: $\binom{4}{2}_2 = 35$ (the number of $2$-planes in
$\mathbb{F}_2^4$). -/
theorem qChoose_two_four_two : qChoose (2 : ℕ) 4 2 = 35 := by
  rw [qChoose_eq_qBinom]
  exact qBinom_two_four_two

/-- Concrete polynomial witness: $\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4$ in
$\mathbb{N}[X]$. -/
theorem qChoosePoly_four_two :
    qChoosePoly 4 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
      Polynomial.X ^ 4 := by
  simp only [qChoosePoly_succ_succ, qChoosePoly_zero_right, qChoosePoly_zero_left_succ,
    qChoosePoly_self]
  ring

/-- Concrete finite $q$-Pochhammer witness over $\mathbb{Z}$:
$(2; 2)_3 = (1 - 2)(1 - 4)(1 - 8) = -21$. -/
theorem qPochhammerFin_two_three : qPochhammerFin (2 : ℤ) 2 3 = -21 := by
  rw [qPochhammerFin_def]
  decide

end Witnesses

end Combinatorics.QAnalogue
