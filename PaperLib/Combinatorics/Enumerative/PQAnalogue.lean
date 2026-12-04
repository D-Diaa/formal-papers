module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Mathlib.Algebra.Algebra.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Characteristic-Free $(p, q)$-Analogues and the Polynomial $(p, q)$-Derivative

Over an arbitrary semiring or commutative ring, $(p, q)$-analogues generalize the $q$-analogues
of `PaperLib.RingTheory.HabiroRing.QAnalogue` by introducing a second homogeneous parameter $p$
while avoiding division by $p - q$ or by $(p, q)$-factorials. At $p = 1$ (and symmetrically at
$q = 1$), all constructions specialize directly to `QAnalogue`. This module also develops the
zero-extended $\mathbb{Z}$-indexed $(p, q)$-integers `PaperLib.PQAnalogue.pqIntZ`, connects
polynomial $(p, q)$-operations to `QAnalogue.polyQScale` and `QAnalogue.polyQDeriv`, and proves
the Potter--Schützenberger $q$-binomial theorem in noncommutative algebras under standard Lean
axioms.

## Main declarations

- `PaperLib.PQAnalogue.pqInt`, `PaperLib.PQAnalogue.pqIntZ`: characteristic-free $(p, q)$-integers
  $[n]_{p, q} = \sum_{i = 0}^{n - 1} p^{n - 1 - i} q^i$ and their zero-extended
  $\mathbb{Z}$-indexed form over any semiring, with recurrences, $p \leftrightarrow q$ symmetry,
  addition/splitting/multiplicative laws, $q$-integer doubling
  `PaperLib.PQAnalogue.qInt_two_mul`, functoriality, and telescoping identities.
- `PaperLib.PQAnalogue.pqFactorial`: characteristic-free $(p, q)$-factorials $[n]_{p, q}!$ over
  any semiring, together with product formulas and symmetry over commutative semirings.
- `PaperLib.PQAnalogue.pqBinom`: $(p, q)$-binomial coefficients $\binom{n}{k}_{p, q}$ over any
  semiring, with Pascal recurrences, boundary values, semiring and commutative symmetry
  (`PaperLib.PQAnalogue.pqBinom_sub_self_semiring`, `PaperLib.PQAnalogue.pqBinom_sub_self`),
  absorption (`PaperLib.PQAnalogue.pqBinom_succ_mul_pqInt`), and denominator-cleared factorial
  identities.
- `PaperLib.PQAnalogue.polyPQDeriv`: the $R$-linear $(p, q)$-derivative $D_{p, q}$ on $R[X]$,
  intertwined with the canonical scaling algebra endomorphism `QAnalogue.polyQScale`
  ($\sigma_p(f) = f(p X)$), compatible with `QAnalogue.polyQDeriv`
  (`PaperLib.PQAnalogue.polyPQDeriv_one_left`, `PaperLib.PQAnalogue.polyPQDeriv_one_right`),
  satisfying the $(p, q)$-Leibniz rule, $(p, q)$-Weyl commutation identities
  (`PaperLib.PQAnalogue.polyPQDeriv_mul_X_sub_q_X_mul_polyPQDeriv`), and the difference quotient
  formula $(p - q) X D_{p, q} f = \sigma_p(f) - \sigma_q(f)$.
- `PaperLib.PQAnalogue.add_pow_of_mul_eq_smul`: the Potter--Schützenberger $q$-binomial expansion
  of $(x + y)^m$ in a (possibly noncommutative) $R$-algebra $A$ under $x y = q \cdot (y x)$.

## References

- R. Chakrabarti and R. Jagannathan, "A $(p, q)$-oscillator realization of two-parameter quantum
  algebras", *J. Phys. A: Math. Gen.* (1991), DOI `10.1088/0305-4470/24/13/002`.
- V. Kac and P. Cheung, *Quantum Calculus*, Springer-Verlag, New York (2002),
  DOI `10.1007/978-1-4613-0071-7`.
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*, Cambridge University Press (2004),
  DOI `10.1017/cbo9780511526251`.
- M. Wachs and D. White, "$p, q$-Stirling numbers and set partition statistics",
  *J. Combin. Theory Ser. A* (1991), DOI `10.1016/0097-3165(91)90020-h`.
- A. Z. Broder, "The $r$-Stirling numbers", *Discrete Math.* (1984),
  DOI `10.1016/0012-365x(84)90161-4`.
-/

public section

namespace PaperLib.PQAnalogue

/-! ### Twin-basic $(p, q)$-integers -/

section PQIntSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The characteristic-free $(p, q)$-integer
$[n]_{p, q} = \sum_{i = 0}^{n - 1} p^{n - 1 - i} q^i$ in a semiring `A`. -/
def pqInt (p q : A) (n : ℕ) : A := ∑ i ∈ Finset.range n, p ^ (n - 1 - i) * q ^ i

/-- Explicit unfolding of `PaperLib.PQAnalogue.pqInt` as a finite sum over `Finset.range n`. -/
lemma pqInt_def (p q : A) (n : ℕ) :
    pqInt p q n = ∑ i ∈ Finset.range n, p ^ (n - 1 - i) * q ^ i := by rfl

/-- Base case $[0]_{p, q} = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqInt_zero (p q : A) : pqInt p q 0 = 0 := by simp [pqInt_def]

/-- Evaluation $[1]_{p, q} = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqInt_one_right (p q : A) : pqInt p q 1 = 1 := by simp [pqInt_def]

/-- Evaluation $[2]_{p, q} = p + q$ in a semiring `A`. -/
lemma pqInt_two_right (p q : A) : pqInt p q 2 = p + q := by
  rw [pqInt_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Specialization $[n]_{1, q} = [n]_q$ at $p = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqInt_one_left (q : A) (n : ℕ) : pqInt 1 q n = QAnalogue.qInt q n := by
  simp [pqInt_def, QAnalogue.qInt_def]

/-- Specialization $[n]_{p, 1} = [n]_p$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqInt_one_right_param (p : A) (n : ℕ) :
    pqInt p 1 n = QAnalogue.qInt p n := by
  rw [pqInt_def, QAnalogue.qInt_def]
  simp only [one_pow, mul_one]
  exact Finset.sum_range_reflect (fun i ↦ p ^ i) n

/-- Specialization $[n]_{1, 1} = n$ at $p = q = 1$ in a semiring `A`. -/
@[grind =] lemma pqInt_one_one (n : ℕ) : pqInt (1 : A) 1 n = (n : A) := by
  rw [pqInt_one_left, QAnalogue.qInt_one_left]

/-- Specialization $[n]_{0, q} = 0$ for $n = 0$ and $q^{n - 1}$ for $n \ge 1$. -/
lemma pqInt_zero_left (q : A) (n : ℕ) :
    pqInt 0 q n = if n = 0 then 0 else q ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.succ_sub_one, pqInt_def]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi him
      have him' : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) him
      have hne : m - i ≠ 0 := Nat.sub_ne_zero_of_lt him'
      simp [zero_pow hne]
    · intro hm
      exact absurd (Finset.self_mem_range_succ m) hm

/-- Specialization $[n]_{p, 0} = p^{n - 1}$ for $n \ge 1$ in a semiring `A`. -/
lemma pqInt_zero_right (p : A) {n : ℕ} (hn : 1 ≤ n) : pqInt p 0 n = p ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pqInt_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [zero_pow hi0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- Left-step recurrence $[n + 1]_{p, q} = p [n]_{p, q} + q^n$ in any semiring `A`. -/
@[grind =] lemma pqInt_succ_left (p q : A) (n : ℕ) :
    pqInt p q (n + 1) = p * pqInt p q n + q ^ n := by
  rw [pqInt_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    pqInt_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hexp : n - i = (n - 1 - i) + 1 := by omega
  rw [hexp, pow_succ', mul_assoc]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqInt`. -/
lemma map_pqInt (f : A →+* B) (p q : A) (n : ℕ) : f (pqInt p q n) = pqInt (f p) (f q) n := by
  simp [pqInt_def]

/-- Doubling formula $[2 k]_q = (1 + q) [k]_{q^2}$ for $q$-integers in a semiring `A`. -/
theorem qInt_two_mul (q : A) (k : ℕ) :
    QAnalogue.qInt q (2 * k) = (1 + q) * QAnalogue.qInt (q ^ 2) k := by
  rw [QAnalogue.qInt_mul, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

/-- Zero-extended $\mathbb{Z}$-indexed $(p, q)$-integer $[z]_{p, q}$ over a semiring `A`,
agreeing with `PaperLib.PQAnalogue.pqInt` on $z \ge 0$ and vanishing on $z < 0$. -/
def pqIntZ (p q : A) (z : ℤ) : A := if 0 ≤ z then pqInt p q z.toNat else 0

/-- Explicit unfolding of `PaperLib.PQAnalogue.pqIntZ`. -/
lemma pqIntZ_def (p q : A) (z : ℤ) :
    pqIntZ p q z = if 0 ≤ z then pqInt p q z.toNat else 0 := by rfl

/-- On natural numbers $n \in \mathbb{N}$, `PaperLib.PQAnalogue.pqIntZ` agrees with
`PaperLib.PQAnalogue.pqInt`. -/
@[simp, grind =] lemma pqIntZ_natCast (p q : A) (n : ℕ) :
    pqIntZ p q (n : ℤ) = pqInt p q n := by
  simp [pqIntZ_def]

/-- Vanishing of `PaperLib.PQAnalogue.pqIntZ` on negative integers $z < 0$. -/
@[simp, grind =] lemma pqIntZ_of_lt_zero (p q : A) {z : ℤ} (hz : z < 0) :
    pqIntZ p q z = 0 := by
  rw [pqIntZ_def, ite_eq_right_iff.mpr]
  omega

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqIntZ`. -/
theorem map_pqIntZ (f : A →+* B) (p q : A) (z : ℤ) :
    f (pqIntZ p q z) = pqIntZ (f p) (f q) z := by
  rw [pqIntZ_def, pqIntZ_def]
  split_ifs <;> simp [map_pqInt]

end PQIntSemiring

section PQIntRing

/-- At $p = q = 1$, `PaperLib.PQAnalogue.pqIntZ` recovers $(z : A)$ for $0 \le z$ in a ring
`A`. -/
theorem pqIntZ_one_one_of_nonneg {A : Type*} [Ring A] {z : ℤ} (hz : 0 ≤ z) :
    pqIntZ (1 : A) 1 z = (z : A) := by
  rw [pqIntZ_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h), pqInt_one_one, ← Int.cast_natCast,
    Int.toNat_of_nonneg hz]

end PQIntRing

section PQIntCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Parameter symmetry $[n]_{p, q} = [n]_{q, p}$ in a commutative semiring `A`. -/
lemma pqInt_comm (p q : A) (n : ℕ) : pqInt p q n = pqInt q p n := by
  rw [pqInt_def, pqInt_def, ← Finset.sum_range_reflect (fun i ↦ q ^ (n - 1 - i) * p ^ i) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n - 1 - (n - 1 - i) = i := by omega
  rw [hsub, mul_comm]

/-- Right-step recurrence $[n + 1]_{p, q} = p^n + q [n]_{p, q}$ in a commutative semiring `A`. -/
@[grind =] lemma pqInt_succ_right (p q : A) (n : ℕ) :
    pqInt p q (n + 1) = p ^ n + q * pqInt p q n := by
  rw [pqInt_comm, pqInt_succ_left, pqInt_comm q p n, add_comm]

/-- Addition law $[m + n]_{p, q} = p^n [m]_{p, q} + q^m [n]_{p, q}$ in a commutative semiring
`A`. -/
lemma pqInt_add (p q : A) (m n : ℕ) :
    pqInt p q (m + n) = p ^ n * pqInt p q m + q ^ m * pqInt p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, pqInt_succ_left, ih, pqInt_succ_left, mul_add, ← mul_assoc, ← pow_succ',
      mul_left_comm p (q ^ m), pow_add q m n, mul_add, add_assoc]

/-- Index-splitting law $[n]_{p, q} = p^{n - k} [k]_{p, q} + q^k [n - k]_{p, q}$ for $k \le n$
in a commutative semiring `A`. -/
lemma pqInt_split (p q : A) {k n : ℕ} (h : k ≤ n) :
    pqInt p q n = p ^ (n - k) * pqInt p q k + q ^ k * pqInt p q (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pqInt_add]

/-- Multiplicative composition $[m n]_{p, q} = [m]_{p, q} [n]_{p^m, q^m}$ in a commutative
semiring `A`. -/
theorem pqInt_mul (p q : A) (m n : ℕ) :
    pqInt p q (m * n) = pqInt p q m * pqInt (p ^ m) (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pqInt_add, ih, pqInt_succ_left, ← pow_mul]
    ring

/-- Scaling specialization $[n + 1]_{q^2, q} = q^n [n + 1]_q$ in a commutative semiring `A`. -/
theorem pqInt_q_sq_one (q : A) (n : ℕ) :
    pqInt (q ^ 2) q (n + 1) = q ^ n * QAnalogue.qInt q (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      pqInt (q ^ 2) q (n + 2) = q ^ 2 * (q ^ n * QAnalogue.qInt q (n + 1)) + q ^ (n + 1) := by
        rw [pqInt_succ_left, ih]
      _ = q ^ (n + 1) * (1 + q * QAnalogue.qInt q (n + 1)) := by ring
      _ = q ^ (n + 1) * QAnalogue.qInt q (n + 2) := by rw [← QAnalogue.qInt_succ']

end PQIntCommSemiring

section PQIntCommRing

variable {A : Type*} [CommRing A]

/-- Left telescoping identity $(p - q) [n]_{p, q} = p^n - q^n$ in a commutative ring `A`. -/
lemma sub_mul_pqInt (p q : A) (n : ℕ) : (p - q) * pqInt p q n = p ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqInt_succ_left, mul_add, mul_left_comm, ih]
    ring

/-- Right telescoping identity $[n]_{p, q} (p - q) = p^n - q^n$ in a commutative ring `A`. -/
lemma pqInt_mul_sub (p q : A) (n : ℕ) : pqInt p q n * (p - q) = p ^ n - q ^ n := by
  rw [mul_comm, sub_mul_pqInt]

end PQIntCommRing

/-! ### $(p, q)$-Factorials -/

section PQFactorialSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The $(p, q)$-factorial $[n]_{p, q}! = \prod_{i = 1}^n [i]_{p, q}$ defined recursively in a
semiring `A`. -/
def pqFactorial (p q : A) : ℕ → A
  | 0 => 1
  | n + 1 => pqFactorial p q n * pqInt p q (n + 1)

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.pqFactorial` in a semiring `A`. -/
lemma pqFactorial_def (p q : A) (n : ℕ) :
    pqFactorial p q n =
      match n with
      | 0 => 1
      | n + 1 => pqFactorial p q n * pqInt p q (n + 1) := by
  cases n <;> rfl

/-- Base case $[0]_{p, q}! = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqFactorial_zero (p q : A) : pqFactorial p q 0 = 1 := by rfl

/-- Step recurrence $[n + 1]_{p, q}! = [n]_{p, q}! [n + 1]_{p, q}$ in a semiring `A`. -/
@[grind =] lemma pqFactorial_succ (p q : A) (n : ℕ) :
    pqFactorial p q (n + 1) = pqFactorial p q n * pqInt p q (n + 1) := by rfl

/-- Evaluation $[1]_{p, q}! = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqFactorial_one_right (p q : A) : pqFactorial p q 1 = 1 := by
  simp [pqFactorial_succ]

/-- Specialization $[n]_{1, q}! = [n]_q!$ at $p = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqFactorial_one_left (q : A) (n : ℕ) :
    pqFactorial 1 q n = QAnalogue.qFactorial q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pqFactorial_succ, ih, pqInt_one_left, QAnalogue.qFactorial_succ]

/-- Specialization $[n]_{p, 1}! = [n]_p!$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqFactorial_one_right_param (p : A) (n : ℕ) :
    pqFactorial p 1 n = QAnalogue.qFactorial p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pqFactorial_succ, ih, pqInt_one_right_param, QAnalogue.qFactorial_succ]

/-- Specialization $[n]_{1, 1}! = n!$ at $p = q = 1$ in a semiring `A`. -/
@[grind =] lemma pqFactorial_one_one (n : ℕ) :
    pqFactorial (1 : A) 1 n = (n.factorial : A) := by
  rw [pqFactorial_one_left, QAnalogue.qFactorial_one_left]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqFactorial`. -/
lemma map_pqFactorial (f : A →+* B) (p q : A) (n : ℕ) :
    f (pqFactorial p q n) = pqFactorial (f p) (f q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pqFactorial_succ, ih, map_pqInt]

end PQFactorialSemiring

section PQFactorialCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Product representation $[n]_{p, q}! = \prod_{i = 0}^{n - 1} [i + 1]_{p, q}$ over
`Finset.range n` in a commutative semiring `A`. -/
lemma pqFactorial_eq_prod_range (p q : A) (n : ℕ) :
    pqFactorial p q n = ∏ i ∈ Finset.range n, pqInt p q (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pqFactorial_succ, ih, Finset.prod_range_succ]

/-- Product representation $[n]_{p, q}! = \prod_{i \in [1, n]} [i]_{p, q}$ over `Finset.Icc 1 n`
in a commutative semiring `A`. -/
lemma pqFactorial_eq_prod_Icc (p q : A) (n : ℕ) :
    pqFactorial p q n = ∏ i ∈ Finset.Icc 1 n, pqInt p q i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pqFactorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Parameter symmetry $[n]_{p, q}! = [n]_{q, p}!$ in a commutative semiring `A`. -/
lemma pqFactorial_comm (p q : A) (n : ℕ) : pqFactorial p q n = pqFactorial q p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pqFactorial_succ, ih, pqInt_comm, pqFactorial_succ]

end PQFactorialCommSemiring

/-! ### $(p, q)$-Binomial coefficients -/

section PQBinomSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The $(p, q)$-binomial coefficient $\binom{n}{k}_{p, q}$ defined recursively in a semiring `A`
by $\binom{n}{0}_{p, q} = 1$, $\binom{0}{k + 1}_{p, q} = 0$, and
$\binom{n + 1}{k + 1}_{p, q} = q^{k + 1} \binom{n}{k + 1}_{p, q} + p^{n - k} \binom{n}{k}_{p, q}$.
-/
def pqBinom (p q : A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.pqBinom` in a semiring `A`. -/
lemma pqBinom_def (p q : A) (n k : ℕ) :
    pqBinom p q n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 =>
        q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k := by
  cases n <;> cases k <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_{p, q} = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqBinom_zero_right (p q : A) (n : ℕ) : pqBinom p q n 0 = 1 := by
  cases n <;> rfl

/-- Left-zero boundary value $\binom{0}{k + 1}_{p, q} = 0$ in a semiring `A`. -/
@[grind =] lemma pqBinom_zero_left_succ (p q : A) (k : ℕ) :
    pqBinom p q 0 (k + 1) = 0 := by rfl

/-- Primary $(p, q)$-Pascal recurrence
$\binom{n + 1}{k + 1}_{p, q} = q^{k + 1} \binom{n}{k + 1}_{p, q} + p^{n - k} \binom{n}{k}_{p, q}$
in a semiring `A`. -/
@[grind =] lemma pqBinom_succ_succ (p q : A) (n k : ℕ) :
    pqBinom p q (n + 1) (k + 1) =
      q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k := by rfl

/-- Vanishing of $\binom{n}{k}_{p, q}$ for $n < k$ in a semiring `A`. -/
@[simp, grind =] lemma pqBinom_eq_zero_of_lt (p q : A) {n k : ℕ} (h : n < k) :
    pqBinom p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact pqBinom_zero_left_succ p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [pqBinom_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero, mul_zero, add_zero]

/-- Diagonal evaluation $\binom{n}{n}_{p, q} = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqBinom_self (p q : A) (n : ℕ) : pqBinom p q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, pqBinom_eq_zero_of_lt p q (Nat.lt_succ_self n), mul_zero, zero_add,
      Nat.sub_self, pow_zero, one_mul, ih]

/-- Specialization $\binom{n}{k}_{1, q} = \binom{n}{k}_q$ at $p = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqBinom_one_left (q : A) (n k : ℕ) :
    pqBinom 1 q n k = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [pqBinom_succ_succ, ih, QAnalogue.qBinom_succ_succ]

/-- Specialization $\binom{n}{k}_{p, 1} = \binom{n}{k}_p$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqBinom_one_right_param (p : A) (n k : ℕ) :
    pqBinom p 1 n k = QAnalogue.qBinom p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [pqBinom_succ_succ, ih, QAnalogue.qBinom_succ_succ']

/-- Specialization $\binom{n}{k}_{1, 1} = \binom{n}{k}$ at $p = q = 1$ in a semiring `A`. -/
@[grind =] lemma pqBinom_one_one (n k : ℕ) :
    pqBinom (1 : A) 1 n k = (Nat.choose n k : A) := by
  rw [pqBinom_one_left, QAnalogue.qBinom_one_left]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqBinom`. -/
lemma map_pqBinom (f : A →+* B) (p q : A) (n k : ℕ) :
    f (pqBinom p q n k) = pqBinom (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [pqBinom_succ_succ, ih]

/-- Evaluation $\binom{n}{1}_{p, q} = [n]_{q, p}$ in any (possibly noncommutative) semiring `A`.
-/
lemma pqBinom_one_right_semiring (p q : A) (n : ℕ) : pqBinom p q n 1 = pqInt q p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, ih, pqBinom_zero_right, pow_one, Nat.sub_zero, mul_one,
      pqInt_succ_left]

/-- Reflection symmetry $\binom{n}{n - k}_{p, q} = \binom{n}{k}_{q, p}$ for $k \le n$ in any
(possibly noncommutative) semiring `A`. -/
theorem pqBinom_sub_self_semiring (p q : A) {n k : ℕ} (hk : k ≤ n) :
    pqBinom p q n (n - k) = pqBinom q p n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp
      · have hr1 : r + 1 ≤ n := by omega
        rw [show n + 1 - (r + 1) = (n - (r + 1)) + 1 by omega, pqBinom_succ_succ,
          show n - (r + 1) + 1 = n - r by omega, show n - (n - (r + 1)) = r + 1 by omega,
          ih (Nat.le_of_succ_le hr1), ih hr1, add_comm, ← pqBinom_succ_succ]

end PQBinomSemiring

section PQBinomCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Evaluation $\binom{n}{1}_{p, q} = [n]_{p, q}$ in a commutative semiring `A`. -/
@[simp, grind =] lemma pqBinom_one_right (p q : A) (n : ℕ) :
    pqBinom p q n 1 = pqInt p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, ih, pqBinom_zero_right, pow_one, mul_one, Nat.sub_zero, add_comm,
      pqInt_succ_right]

/-- Dual $(p, q)$-Pascal recurrence
$\binom{n + 1}{k + 1}_{p, q} = p^{k + 1} \binom{n}{k + 1}_{p, q} + q^{n - k} \binom{n}{k}_{p, q}$
in a commutative semiring `A`. -/
theorem pqBinom_succ_succ' (p q : A) (n k : ℕ) :
    pqBinom p q (n + 1) (k + 1) =
      p ^ (k + 1) * pqBinom p q n (k + 1) + q ^ (n - k) * pqBinom p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    rcases le_or_gt (n + 1) k with hge | hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp
      · have hgt1 : n + 1 < k + 1 := by omega
        have hgt2 : n + 2 < k + 1 := by omega
        rw [pqBinom_eq_zero_of_lt p q hgt2, pqBinom_eq_zero_of_lt p q hgt1,
          pqBinom_eq_zero_of_lt p q hgt, mul_zero, mul_zero, add_zero]
    · cases k with
      | zero =>
        rw [pqBinom_one_right, pqBinom_one_right, pqBinom_zero_right, Nat.sub_zero, mul_one,
          pow_one, pqInt_succ_left]
      | succ r =>
        have hexp1 : (r + 2) + (n - (r + 1)) = n + 1 := by omega
        have hexp2 : (n - r) + (r + 1) = n + 1 := by omega
        have hsub : n + 1 - (r + 1) = n - r := by omega
        have hq1 : q ^ (r + 2) * q ^ (n - (r + 1)) = q ^ (n + 1) := by rw [← pow_add, hexp1]
        have hp1 : p ^ (n - r) * p ^ (r + 1) = p ^ (n + 1) := by rw [← pow_add, hexp2]
        have hp2 : p ^ (r + 2) * p ^ (n - (r + 1)) = p ^ (n + 1) := by rw [← pow_add, hexp1]
        have hq2 : q ^ (n - r) * q ^ (r + 1) = q ^ (n + 1) := by rw [← pow_add, hexp2]
        calc
          pqBinom p q (n + 2) (r + 2)
            = q ^ (r + 2) * pqBinom p q (n + 1) (r + 2) +
                p ^ (n - r) * pqBinom p q (n + 1) (r + 1) := by
              rw [pqBinom_succ_succ, hsub]
          _ = q ^ (r + 2) *
                  (p ^ (r + 2) * pqBinom p q n (r + 2) +
                    q ^ (n - (r + 1)) * pqBinom p q n (r + 1)) +
                p ^ (n - r) *
                  (p ^ (r + 1) * pqBinom p q n (r + 1) + q ^ (n - r) * pqBinom p q n r) := by
              rw [ih (r + 1), ih r]
          _ = p ^ (r + 2) * q ^ (r + 2) * pqBinom p q n (r + 2) +
                (q ^ (r + 2) * q ^ (n - (r + 1)) + p ^ (n - r) * p ^ (r + 1)) *
                  pqBinom p q n (r + 1) +
                p ^ (n - r) * q ^ (n - r) * pqBinom p q n r := by ring
          _ = p ^ (r + 2) * q ^ (r + 2) * pqBinom p q n (r + 2) +
                (p ^ (r + 2) * p ^ (n - (r + 1)) + q ^ (n - r) * q ^ (r + 1)) *
                  pqBinom p q n (r + 1) +
                p ^ (n - r) * q ^ (n - r) * pqBinom p q n r := by
              rw [hq1, hp1, hp2, hq2, add_comm (q ^ (n + 1)) (p ^ (n + 1))]
          _ = p ^ (r + 2) *
                  (q ^ (r + 2) * pqBinom p q n (r + 2) +
                    p ^ (n - (r + 1)) * pqBinom p q n (r + 1)) +
                q ^ (n - r) *
                  (q ^ (r + 1) * pqBinom p q n (r + 1) + p ^ (n - r) * pqBinom p q n r) := by
              ring
          _ = p ^ (r + 2) * pqBinom p q (n + 1) (r + 2) +
                q ^ (n + 1 - (r + 1)) * pqBinom p q (n + 1) (r + 1) := by
              rw [← pqBinom_succ_succ, ← pqBinom_succ_succ, hsub]

/-- Parameter symmetry $\binom{n}{k}_{p, q} = \binom{n}{k}_{q, p}$ in a commutative semiring
`A`. -/
theorem pqBinom_comm (p q : A) (n k : ℕ) : pqBinom p q n k = pqBinom q p n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [pqBinom_succ_succ, ih (k + 1), ih k, ← pqBinom_succ_succ']

/-- Symmetry $\binom{n}{n - k}_{p, q} = \binom{n}{k}_{p, q}$ for $k \le n$ in a commutative
semiring `A`. -/
theorem pqBinom_sub_self (p q : A) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n (n - k) = pqBinom p q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp
      · have hr1 : r + 1 ≤ n := by omega
        have hr0 : r ≤ n := Nat.le_of_succ_le hr1
        have hsub : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
        have hsub2 : n - (r + 1) + 1 = n - r := by omega
        have hsub3 : n - (n - (r + 1)) = r + 1 := by omega
        rw [hsub, pqBinom_succ_succ', hsub2, ih hr0, ih hr1, hsub3, add_comm, ← pqBinom_succ_succ]

/-- Absorption identity $\binom{n + 1}{k + 1}_{p, q} [k + 1]_{p, q} = [n + 1]_{p, q}
\binom{n}{k}_{p, q}$ in a commutative semiring `A`. -/
theorem pqBinom_succ_mul_pqInt (p q : A) (n k : ℕ) :
    pqBinom p q (n + 1) (k + 1) * pqInt p q (k + 1) = pqInt p q (n + 1) * pqBinom p q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ r =>
      rw [pqBinom_eq_zero_of_lt p q (by omega : 1 < r + 2), zero_mul, pqBinom_zero_left_succ,
        mul_zero]
  | succ d ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases le_or_gt r d with hrd | hgt
      · calc
          pqBinom p q (d + 2) (r + 2) * pqInt p q (r + 2)
            = p ^ (r + 2) * (pqBinom p q (d + 1) (r + 2) * pqInt p q (r + 2)) +
                q ^ (d - r) * p * (pqBinom p q (d + 1) (r + 1) * pqInt p q (r + 1)) +
                (q ^ (d - r) * q ^ (r + 1)) * pqBinom p q (d + 1) (r + 1) := by
              rw [pqBinom_succ_succ', show d + 1 - (r + 1) = d - r by omega,
                pqInt_succ_left p q (r + 1)]
              ring
          _ = p * pqInt p q (d + 1) *
                (p ^ (r + 1) * pqBinom p q d (r + 1) + q ^ (d - r) * pqBinom p q d r) +
                q ^ (d + 1) * pqBinom p q (d + 1) (r + 1) := by
              rw [ih (r + 1), ih r, ← pow_add, show d - r + (r + 1) = d + 1 by omega,
                pow_succ' p (r + 1)]
              ring
          _ = pqInt p q (d + 2) * pqBinom p q (d + 1) (r + 1) := by
              rw [← pqBinom_succ_succ', pqInt_succ_left p q (d + 1)]
              ring
      · rw [pqBinom_eq_zero_of_lt p q (by omega : d + 2 < r + 2),
          pqBinom_eq_zero_of_lt p q (by omega : d + 1 < r + 1), zero_mul, mul_zero]

/-- Denominator-cleared $(p, q)$-factorial identity
$\binom{n}{k}_{p, q} ([k]_{p, q}! [n - k]_{p, q}!) = [n]_{p, q}!$ for $k \le n$ in a commutative
semiring `A`. -/
theorem pqBinom_mul_pqFactorial (p q : A) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n k * (pqFactorial p q k * pqFactorial p q (n - k)) = pqFactorial p q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : k = n := by omega
        simp
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := Nat.le_of_succ_le hk1
        have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - (k + 1) + 1 = n - k := by omega
        have hfk : pqFactorial p q (k + 1) = pqFactorial p q k * pqInt p q (k + 1) :=
          pqFactorial_succ p q k
        have hfnk : pqFactorial p q (n + 1 - (k + 1)) =
            pqFactorial p q (n - (k + 1)) * pqInt p q (n - k) := by
          rw [hsub1, pqFactorial_succ, hsub2]
        calc
          pqBinom p q (n + 1) (k + 1) *
              (pqFactorial p q (k + 1) * pqFactorial p q (n + 1 - (k + 1)))
            = q ^ (k + 1) *
                  (pqBinom p q n (k + 1) *
                    (pqFactorial p q (k + 1) * pqFactorial p q (n - (k + 1)))) *
                  pqInt p q (n - k) +
                p ^ (n - k) * (pqBinom p q n k * (pqFactorial p q k * pqFactorial p q (n - k))) *
                  pqInt p q (k + 1) := by
              rw [pqBinom_succ_succ, add_mul]
              congr 1
              · rw [hfnk]
                ring
              · rw [show n + 1 - (k + 1) = n - k by omega, hfk]
                ring
          _ = pqFactorial p q n *
                (p ^ (n - k) * pqInt p q (k + 1) + q ^ (k + 1) * pqInt p q (n - k)) := by
              rw [ih hk1, ih hk0]
              ring
          _ = pqFactorial p q (n + 1) := by
              rw [← pqInt_add, show k + 1 + (n - k) = n + 1 by omega, pqFactorial_succ]

/-- Left-associated denominator-cleared $(p, q)$-factorial identity
$\binom{n}{k}_{p, q} [k]_{p, q}! [n - k]_{p, q}! = [n]_{p, q}!$ for $k \le n$ in a commutative
semiring `A`. -/
theorem pqBinom_mul_pqFactorial_mul_pqFactorial (p q : A) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n k * pqFactorial p q k * pqFactorial p q (n - k) = pqFactorial p q n := by
  rw [mul_assoc, pqBinom_mul_pqFactorial p q h]

end PQBinomCommSemiring

/-! ### Polynomial $(p, q)$-scaling and the $(p, q)$-derivative -/

section PolyPQOperations

open scoped Polynomial

variable {R : Type*} [CommSemiring R]

/-- Coefficient formula $(\sigma_p f)_k = p^k f_k$ for `QAnalogue.polyQScale`. -/
@[simp, grind =] lemma coeff_polyQScale (p : R) (f : R[X]) (k : ℕ) :
    (QAnalogue.polyQScale p f).coeff k = p ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihf, ihg, mul_add]
  | monomial n a =>
    rw [QAnalogue.polyQScale_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      ring
    · simp

/-- At $p = 1$, `QAnalogue.polyQScale` is the identity $R$-algebra endomorphism of $R[X]$. -/
@[simp, grind =] theorem polyQScale_one_eq_id :
    QAnalogue.polyQScale (1 : R) = AlgHom.id R R[X] := by
  ext
  simp

/-- Monomial power scaling $\sigma_p(X^n) = p^n X^n$ for `QAnalogue.polyQScale`. -/
@[simp, grind =] lemma polyQScale_X_pow (p : R) (n : ℕ) :
    QAnalogue.polyQScale p ((Polynomial.X : R[X]) ^ n) =
      Polynomial.C (p ^ n) * Polynomial.X ^ n := by
  rw [map_pow, QAnalogue.polyQScale_X, mul_pow, Polynomial.C_pow]

/-- Composition of scalings satisfies $\sigma_{p_1}(\sigma_{p_2} f) = \sigma_{p_1 p_2} f$. -/
lemma polyQScale_comp_mul (p₁ p₂ : R) (f : R[X]) :
    QAnalogue.polyQScale p₁ (QAnalogue.polyQScale p₂ f) = QAnalogue.polyQScale (p₁ * p₂) f := by
  ext k
  simp [mul_pow, mul_assoc]

/-- Scaling relation $\sigma_p(X f) = p \cdot (X \sigma_p(f))$ for `QAnalogue.polyQScale` in
$R[X]$. -/
theorem polyQScale_mul_X (p : R) (f : R[X]) :
    QAnalogue.polyQScale p (Polynomial.X * f) = p • (Polynomial.X * QAnalogue.polyQScale p f) := by
  rw [map_mul, QAnalogue.polyQScale_X, mul_assoc, Polynomial.smul_eq_C_mul]

/-- The $R$-linear $(p, q)$-derivative $D_{p, q}$ on `R[X]`, sending $a X^n$ to
$a [n]_{p, q} X^{n - 1}$. -/
noncomputable def polyPQDeriv (p q : R) : R[X] →ₗ[R] R[X] where
  toFun f := f.sum fun n a ↦ Polynomial.C (a * pqInt p q n) * Polynomial.X ^ (n - 1)
  map_add' f g := by
    refine Polynomial.sum_add_index f g
      (fun n a ↦ Polynomial.C (a * pqInt p q n) * Polynomial.X ^ (n - 1)) ?_ ?_
    · intro n
      simp
    · intro n a b
      simp [add_mul]
  map_smul' c f := by
    simp only [RingHom.id_apply, Polynomial.sum_def, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Finset.smul_sum]
    rw [Finset.sum_subset (Polynomial.support_smul c f)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, mul_assoc]
    · intro n _ hns
      have hc : c * f.coeff n = 0 := by
        simpa [Polynomial.mem_support_iff] using hns
      simp [hc]

/-- Explicit unfolding of `PaperLib.PQAnalogue.polyPQDeriv` as a `Polynomial.sum`. -/
lemma polyPQDeriv_def (p q : R) (f : R[X]) :
    polyPQDeriv p q f = f.sum fun n a ↦ Polynomial.C (a * pqInt p q n) * Polynomial.X ^ (n - 1) :=
  by rfl

/-- Action of `PaperLib.PQAnalogue.polyPQDeriv` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma polyPQDeriv_monomial (p q : R) (n : ℕ) (a : R) :
    polyPQDeriv p q (Polynomial.monomial n a) =
      Polynomial.monomial (n - 1) (a * pqInt p q n) := by
  rw [polyPQDeriv_def, Polynomial.sum_monomial_index]
  · exact Polynomial.C_mul_X_pow_eq_monomial
  · simp

/-- Coefficient formula $(D_{p, q} f)_k = f_{k + 1} [k + 1]_{p, q}$ for
`PaperLib.PQAnalogue.polyPQDeriv`. -/
@[simp, grind =] lemma coeff_polyPQDeriv (p q : R) (f : R[X]) (k : ℕ) :
    (polyPQDeriv p q f).coeff k = f.coeff (k + 1) * pqInt p q (k + 1) := by
  rw [polyPQDeriv_def, Polynomial.coeff_sum, Polynomial.sum_def]
  have hterm : ∀ n : ℕ,
      (Polynomial.C (f.coeff n * pqInt p q n) * Polynomial.X ^ (n - 1)).coeff k =
        if n = k + 1 then f.coeff (k + 1) * pqInt p q (k + 1) else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · omega
      · omega
      · rfl
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp [Polynomial.notMem_support_iff.mp hk]

/-- Constant polynomials have zero $(p, q)$-derivative. -/
@[simp, grind =] lemma polyPQDeriv_C (p q c : R) : polyPQDeriv p q (Polynomial.C c) = 0 := by
  ext k
  simp

/-- The $(p, q)$-derivative of the indeterminate $X$ is $1$. -/
@[simp, grind =] lemma polyPQDeriv_X (p q : R) : polyPQDeriv p q Polynomial.X = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- Monomial power rule $D_{p, q}(X^n) = [n]_{p, q} X^{n - 1}$. -/
@[simp, grind =] lemma polyPQDeriv_X_pow (p q : R) (n : ℕ) :
    polyPQDeriv p q (Polynomial.X ^ n) = Polynomial.C (pqInt p q n) * Polynomial.X ^ (n - 1) := by
  ext k
  cases n with
  | zero => simp [Polynomial.coeff_one]
  | succ m =>
    rw [coeff_polyPQDeriv, Nat.succ_sub_one, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · obtain rfl : k = m := Nat.succ.inj h1
      simp
    · omega
    · omega
    · simp

/-- Symmetry $D_{p, q} = D_{q, p}$ of the polynomial $(p, q)$-derivative. -/
lemma polyPQDeriv_comm (p q : R) : polyPQDeriv p q = polyPQDeriv q p := by
  ext1 f
  ext k
  simp [pqInt_comm]

/-- At $p = 1$, `PaperLib.PQAnalogue.polyPQDeriv` reduces pointwise to `QAnalogue.polyQDeriv`. -/
@[grind =] lemma polyPQDeriv_one_left_apply (q : R) (f : R[X]) :
    polyPQDeriv (1 : R) q f = QAnalogue.polyQDeriv q f := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => rw [map_add, map_add, ihg, ihh]
  | monomial n a => rw [polyPQDeriv_monomial, QAnalogue.polyQDeriv_monomial, pqInt_one_left]

/-- At $p = 1$, `PaperLib.PQAnalogue.polyPQDeriv` coincides with the Jackson $q$-derivative
`QAnalogue.polyQDeriv`. -/
@[simp, grind =] theorem polyPQDeriv_one_left (q : R) :
    polyPQDeriv (1 : R) q = QAnalogue.polyQDeriv q :=
  LinearMap.ext (polyPQDeriv_one_left_apply q)

/-- At $q = 1$, `PaperLib.PQAnalogue.polyPQDeriv` coincides with the Jackson $p$-derivative
`QAnalogue.polyQDeriv`. -/
@[simp, grind =] theorem polyPQDeriv_one_right (p : R) :
    polyPQDeriv p (1 : R) = QAnalogue.polyQDeriv p := by
  rw [polyPQDeriv_comm, polyPQDeriv_one_left]

/-- Weyl shift identity $D_{p, q}(X f) = q X D_{p, q}(f) + \sigma_p(f)$. -/
theorem polyPQDeriv_X_mul (p q : R) (f : R[X]) :
    polyPQDeriv p q (Polynomial.X * f) =
      q • (Polynomial.X * polyPQDeriv p q f) + QAnalogue.polyQScale p f := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    simp only [Polynomial.coeff_add, coeff_polyPQDeriv, Polynomial.coeff_X_mul,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_polyQScale, pqInt_succ_right]
    ring

/-- Commutation of $D_{p, q}$ with `QAnalogue.polyQScale`:
$D_{p, q}(\sigma_p(f)) = p\,\sigma_p(D_{p, q} f)$. -/
theorem polyPQDeriv_polyQScale (p q : R) (f : R[X]) :
    polyPQDeriv p q (QAnalogue.polyQScale p f) =
      p • QAnalogue.polyQScale p (polyPQDeriv p q f) := by
  ext k
  simp [pow_succ', mul_assoc]

/-- The $(p, q)$-Leibniz rule:
$D_{p, q}(f g) = (D_{p, q} f) \cdot \sigma_p(g) + \sigma_q(f) \cdot (D_{p, q} g)$. -/
theorem polyPQDeriv_mul (p q : R) (f g : R[X]) :
    polyPQDeriv p q (f * g) =
      polyPQDeriv p q f * QAnalogue.polyQScale p g +
        QAnalogue.polyQScale q f * polyPQDeriv p q g := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.smul_eq_C_mul, polyPQDeriv_C, zero_mul, zero_add, map_smul,
      QAnalogue.polyQScale_C, ← Polynomial.smul_eq_C_mul]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, map_add, map_add, add_mul, add_mul]
    ring
  | monomial n a ih =>
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
        Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by
      rw [pow_succ', ← mul_assoc, mul_comm (Polynomial.C a) Polynomial.X, mul_assoc]
    rw [hmul, mul_assoc, polyPQDeriv_X_mul, ih, polyPQDeriv_X_mul, polyQScale_mul_X]
    simp only [map_mul, Polynomial.smul_eq_C_mul, mul_add, add_mul]
    ring

end PolyPQOperations

section PolyPQOperationsRing

open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- Difference-quotient identity $(p - q) X D_{p, q} f = \sigma_p(f) - \sigma_q(f)$ over any
commutative ring `R`. -/
theorem sub_mul_X_mul_polyPQDeriv (p q : R) (f : R[X]) :
    (Polynomial.C p - Polynomial.C q) * Polynomial.X * polyPQDeriv p q f =
      QAnalogue.polyQScale p f - QAnalogue.polyQScale q f := by
  ext k
  cases k with
  | zero => simp [mul_assoc]
  | succ m =>
    rw [mul_assoc, Polynomial.coeff_sub, coeff_polyQScale, coeff_polyQScale,
      ← Polynomial.C_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_polyPQDeriv]
    calc
      (p - q) * (f.coeff (m + 1) * pqInt p q (m + 1))
        = f.coeff (m + 1) * ((p - q) * pqInt p q (m + 1)) := by ring
      _ = f.coeff (m + 1) * (p ^ (m + 1) - q ^ (m + 1)) := by rw [sub_mul_pqInt]
      _ = p ^ (m + 1) * f.coeff (m + 1) - q ^ (m + 1) * f.coeff (m + 1) := by ring

/-- Operator $q$-commutation relation
$D_{p, q}(X f) - q \cdot (X D_{p, q}(f)) = \sigma_p(f)$ over any commutative ring `R`. -/
theorem polyPQDeriv_mul_X_sub_q_X_mul_polyPQDeriv (p q : R) (f : R[X]) :
    polyPQDeriv p q (Polynomial.X * f) - q • (Polynomial.X * polyPQDeriv p q f) =
      QAnalogue.polyQScale p f := by
  rw [polyPQDeriv_X_mul, add_sub_cancel_left]

end PolyPQOperationsRing

/-! ### The Potter--Schützenberger noncommutative $q$-binomial theorem -/

section PotterQBinomial

private lemma mul_pow_of_mul_eq_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {q : R} {x y : A} (hxy : x * y = q • (y * x)) (k : ℕ) :
    x * y ^ k = (q ^ k) • (y ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x * y ^ (k + 1) = ((q ^ k) • (y ^ k * x)) * y := by rw [pow_succ, ← mul_assoc, ih]
      _ = (q ^ k) • (q • (y ^ k * (y * x))) := by
        rw [smul_mul_assoc, mul_assoc, hxy, mul_smul_comm]
      _ = (q ^ (k + 1)) • (y ^ (k + 1) * x) := by
        rw [smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

/-- The Potter--Schützenberger $q$-binomial theorem: if $x, y$ in a (possibly noncommutative)
$R$-algebra $A$ satisfy the $q$-commutation relation $x y = q \cdot (y x)$, then
$(x + y)^m = \sum_{\ell = 0}^m \binom{m}{\ell}_q \cdot (y^{m - \ell} x^\ell)$. -/
theorem add_pow_of_mul_eq_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {q : R} {x y : A} (hxy : x * y = q • (y * x)) (m : ℕ) :
    (x + y) ^ m =
      ∑ ℓ ∈ Finset.range (m + 1), QAnalogue.qBinom q m ℓ • (y ^ (m - ℓ) * x ^ ℓ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hx : ∑ ℓ ∈ Finset.range (m + 1),
          x * (QAnalogue.qBinom q m ℓ • (y ^ (m - ℓ) * x ^ ℓ)) =
        ∑ ℓ ∈ Finset.range (m + 1),
          (q ^ (m - ℓ) * QAnalogue.qBinom q m ℓ) • (y ^ (m - ℓ) * x ^ (ℓ + 1)) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc, mul_pow_of_mul_eq_smul hxy (m - ℓ), smul_mul_assoc,
        mul_assoc, ← pow_succ', smul_smul, mul_comm (QAnalogue.qBinom q m ℓ)]
    have hy : ∑ ℓ ∈ Finset.range (m + 1),
          y * (QAnalogue.qBinom q m ℓ • (y ^ (m - ℓ) * x ^ ℓ)) =
        (∑ ℓ ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m (ℓ + 1) • (y ^ (m - ℓ) * x ^ (ℓ + 1))) +
          y ^ (m + 1) := by
      rw [Finset.sum_range_succ' _ m]
      simp only [QAnalogue.qBinom_zero_right, Nat.sub_zero, pow_zero, mul_one, one_smul,
        ← pow_succ']
      congr 1
      rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
        zero_smul, add_zero]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓlt : ℓ < m := Finset.mem_range.mp hℓ
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ', show m - (ℓ + 1) + 1 = m - ℓ by omega]
    rw [hx, hy, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1)]
    simp only [QAnalogue.qBinom_zero_right, Nat.sub_zero, pow_zero, mul_one, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, ← add_smul, add_comm, ← QAnalogue.qBinom_succ_succ']

end PotterQBinomial

/-! ### Concrete verification examples -/

section Witness

open scoped Polynomial

-- Concrete non-vacuity and separation checks over `ℤ`, `ℤ[X]`, and `Module.End ℤ ℤ[X]`.
example :
    pqInt (2 : ℤ) 3 4 = 65 ∧
      pqIntZ (2 : ℤ) 3 4 = 65 ∧
      pqIntZ (2 : ℤ) 3 (-1) = 0 ∧
      pqFactorial (2 : ℤ) 3 4 = 6175 ∧
      pqBinom (2 : ℤ) 3 4 2 = 247 ∧
      pqInt (2 : ℤ) 3 2 ≠ QAnalogue.qInt (3 : ℤ) 2 ∧
      polyPQDeriv (2 : ℤ) 3 (Polynomial.X ^ 4) = Polynomial.C 65 * Polynomial.X ^ 3 := by
  have hint4 : pqInt (2 : ℤ) 3 4 = 65 := by
    rw [pqInt_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hintz4 : pqIntZ (2 : ℤ) 3 4 = 65 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, pqIntZ_natCast]
    exact hint4
  have hintzneg : pqIntZ (2 : ℤ) 3 (-1) = 0 :=
    pqIntZ_of_lt_zero 2 3 (by norm_num)
  have hint2 : pqInt (2 : ℤ) 3 2 = 5 := by
    rw [pqInt_two_right]
    norm_num
  have hqint2 : QAnalogue.qInt (3 : ℤ) 2 = 4 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
    norm_num
  have hfac4 : pqFactorial (2 : ℤ) 3 4 = 6175 := by
    have h2 : pqInt (2 : ℤ) 3 2 = 5 := hint2
    have h3 : pqInt (2 : ℤ) 3 3 = 19 := by
      rw [pqInt_succ_left, h2]
      norm_num
    rw [pqFactorial_succ, pqFactorial_succ, pqFactorial_succ, pqFactorial_one_right,
      h2, h3, hint4]
    norm_num
  have hbin : pqBinom (2 : ℤ) 3 4 2 = 247 := by
    have h31 : pqBinom (2 : ℤ) 3 3 1 = 19 := by
      rw [pqBinom_one_right, pqInt_succ_left, hint2]
      norm_num
    have h32 : pqBinom (2 : ℤ) 3 3 2 = 19 := by
      have h21 : pqBinom (2 : ℤ) 3 2 1 = 5 := by rw [pqBinom_one_right, hint2]
      rw [pqBinom_succ_succ, pqBinom_self, h21]
      norm_num
    rw [pqBinom_succ_succ, h32, h31]
    norm_num
  refine ⟨hint4, hintz4, hintzneg, hfac4, hbin, ?_, ?_⟩
  · rw [hint2, hqint2]
    norm_num
  · rw [polyPQDeriv_X_pow, hint4]

example :
    let x : Module.End ℤ ℤ[X] := (QAnalogue.polyQScale (2 : ℤ)).toLinearMap
    let y : Module.End ℤ ℤ[X] := LinearMap.mulLeft ℤ (Polynomial.X : ℤ[X])
    x * y ≠ y * x ∧
      (x + y) ^ 2 =
        ∑ ℓ ∈ Finset.range 3,
          QAnalogue.qBinom (2 : ℤ) 2 ℓ • (y ^ (2 - ℓ) * x ^ ℓ) := by
  intro x y
  have hxy : x * y = (2 : ℤ) • (y * x) := by
    refine LinearMap.ext fun f ↦ polyQScale_mul_X 2 f
  refine ⟨?_, add_pow_of_mul_eq_smul hxy 2⟩
  intro h
  have hcoeff := congrArg (fun φ : Module.End ℤ ℤ[X] ↦ (φ 1).coeff 1) h
  simp [x, y] at hcoeff

end Witness

end PaperLib.PQAnalogue
