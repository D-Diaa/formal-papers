module

public import PaperLib.Combinatorics.TypeBStirling.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Type B $q$-Stirling Numbers of the Second Kind and $q$-Double Factorials

This module develops the ordered classical type B Stirling numbers of the second kind
$S_B^o(n, k) = (2k)!!\, S_B(n, k)$, characteristic-free $q$-double factorials $[m]_q!!$ over
arbitrary semirings, the Sagan--Swanson type B $q$-Stirling numbers of the second kind
$S_B[n, k]$ and their ordered counterparts $S_B^o[n, k] = [2k]_q!!\, S_B[n, k]$, universal
polynomials $S_{B, X}[n, k] \in A[X]$ and integer coefficient nonnegativity, specializations at
$q = 1$ and $q = 0$, and the Sagan--Swanson odd $q$-integer power expansion over commutative rings.

## Main declarations

- `Nat.orderedStirlingSecondB`: ordered type B Stirling numbers of the second kind
  $S_B^o(n, k) = (2k)!!\, S_B(n, k) = 2^k k!\, S_B(n, k)$, with boundary, diagonal, vanishing, and
  triangular recurrence identities.
- `QAnalogue.qDoubleFactorial`: characteristic-free $q$-double factorials $[m]_q!!$ over any
  semiring, with two-step recurrence, homomorphism preservation, and $q = 1$ specialization to
  `Nat.doubleFactorial`.
- `QAnalogue.qStirlingSecondB`, `QAnalogue.polyQStirlingSecondB`: Sagan--Swanson type B
  $q$-Stirling numbers of the second kind $S_B[n, k]$ over any semiring and their universal
  polynomials $S_{B, X}[n, k] \in A[X]$, with specializations at $q = 1$ (`Nat.stirlingSecondB`)
  and $q = 0$ (`Nat.choose`) and integer coefficient nonnegativity
  `QAnalogue.coeff_polyQStirlingSecondB_nonneg`.
- `QAnalogue.orderedQStirlingSecondB`: ordered type B $q$-Stirling numbers of the second kind
  $S_B^o[n, k] = [2k]_q!!\, S_B[n, k]$, with $q = 1$ specialization and triangular $q$-recurrence
  `QAnalogue.orderedQStirlingSecondB_succ_succ`.
- `QAnalogue.pow_eq_sum_qStirlingSecondB`,
  `QAnalogue.qInt_two_mul_add_one_pow_eq_sum_qStirlingSecondB`: Sagan--Swanson odd $q$-integer
  power expansions over any commutative ring.
-/

@[expose] public section

/-! ### Classical ordered type B Stirling numbers of the second kind -/

namespace Nat

/-- Ordered type B Stirling number of the second kind
$S_B^o(n, k) = (2k)!!\, S_B(n, k) \in \mathbb{N}$. -/
def orderedStirlingSecondB (n k : ℕ) : ℕ :=
  (2 * k).doubleFactorial * stirlingSecondB n k

/-- Unfolding identity for `Nat.orderedStirlingSecondB`. -/
theorem orderedStirlingSecondB_def (n k : ℕ) :
    orderedStirlingSecondB n k = (2 * k).doubleFactorial * stirlingSecondB n k :=
  rfl

/-- Base value $S_B^o(0, 0) = 1$. -/
@[simp, grind =]
theorem orderedStirlingSecondB_zero_zero : orderedStirlingSecondB 0 0 = 1 :=
  rfl

/-- Boundary vanishing $S_B^o(0, k + 1) = 0$. -/
@[simp, grind =]
theorem orderedStirlingSecondB_zero_succ (k : ℕ) : orderedStirlingSecondB 0 (k + 1) = 0 := by
  simp [orderedStirlingSecondB_def]

/-- Column-zero successor evaluation $S_B^o(n + 1, 0) = 1$. -/
@[simp, grind =]
theorem orderedStirlingSecondB_succ_zero (n : ℕ) : orderedStirlingSecondB (n + 1) 0 = 1 :=
  rfl

/-- Column-zero evaluation $S_B^o(n, 0) = 1$ for all $n \in \mathbb{N}$. -/
theorem orderedStirlingSecondB_zero_right (n : ℕ) : orderedStirlingSecondB n 0 = 1 := by
  cases n <;> rfl

/-- Ordered type B Stirling numbers of the second kind vanish above the main diagonal ($n < k$). -/
theorem orderedStirlingSecondB_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    orderedStirlingSecondB n k = 0 := by
  rw [orderedStirlingSecondB_def, stirlingSecondB_eq_zero_of_lt h, mul_zero]

/-- Main-diagonal evaluation $S_B^o(n, n) = (2n)!!$. -/
@[simp, grind =]
theorem orderedStirlingSecondB_self (n : ℕ) :
    orderedStirlingSecondB n n = (2 * n).doubleFactorial := by
  rw [orderedStirlingSecondB_def, stirlingSecondB_self, mul_one]

/-- Hyperoctahedral factorial factorization $S_B^o(n, k) = 2^k k!\, S_B(n, k)$. -/
theorem orderedStirlingSecondB_eq_two_pow_mul_factorial_mul (n k : ℕ) :
    orderedStirlingSecondB n k = 2 ^ k * k.factorial * stirlingSecondB n k := by
  rw [orderedStirlingSecondB_def, doubleFactorial_two_mul]

/-- Triangular recurrence
$S_B^o(n + 1, k + 1) = (2k + 2)\, S_B^o(n, k) + (2(k + 1) + 1)\, S_B^o(n, k + 1)$. -/
theorem orderedStirlingSecondB_succ_succ (n k : ℕ) :
    orderedStirlingSecondB (n + 1) (k + 1) =
      (2 * k + 2) * orderedStirlingSecondB n k +
        (2 * (k + 1) + 1) * orderedStirlingSecondB n (k + 1) := by
  rw [orderedStirlingSecondB_def, orderedStirlingSecondB_def, orderedStirlingSecondB_def,
    stirlingSecondB_succ_succ, show 2 * (k + 1) = 2 * k + 2 from rfl, doubleFactorial_add_two]
  ring

end Nat

/-! ### Characteristic-free $q$-double factorials and type B $q$-Stirling numbers -/

namespace QAnalogue

section QDoubleFactorialSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- Characteristic-free $q$-double factorial $[n]_q!! \in A$ over a semiring `A`, defined by
$[0]_q!! = 1$, $[1]_q!! = 1$, and $[n + 2]_q!! = [n + 2]_q [n]_q!!$. -/
def qDoubleFactorial (q : A) : ℕ → A
  | 0 => 1
  | 1 => 1
  | n + 2 => qInt q (n + 2) * qDoubleFactorial q n

/-- Pattern-matching characterization of `QAnalogue.qDoubleFactorial`. -/
theorem qDoubleFactorial_def (q : A) (n : ℕ) :
    qDoubleFactorial q n =
      match n with
      | 0 => 1
      | 1 => 1
      | n + 2 => qInt q (n + 2) * qDoubleFactorial q n := by
  rcases n with _ | _ | n <;> rfl

/-- Base case $[0]_q!! = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qDoubleFactorial_zero (q : A) : qDoubleFactorial q 0 = 1 :=
  rfl

/-- Base case $[1]_q!! = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qDoubleFactorial_one (q : A) : qDoubleFactorial q 1 = 1 :=
  rfl

/-- Two-step recurrence $[n + 2]_q!! = [n + 2]_q [n]_q!!$ in a semiring `A`. -/
@[simp, grind =]
theorem qDoubleFactorial_add_two (q : A) (n : ℕ) :
    qDoubleFactorial q (n + 2) = qInt q (n + 2) * qDoubleFactorial q n :=
  rfl

/-- Even-index step $[2(k + 1)]_q!! = [2k + 2]_q [2k]_q!!$ in a semiring `A`. -/
theorem qDoubleFactorial_two_mul_succ (q : A) (k : ℕ) :
    qDoubleFactorial q (2 * (k + 1)) = qInt q (2 * k + 2) * qDoubleFactorial q (2 * k) :=
  rfl

/-- Every semiring homomorphism preserves `QAnalogue.qDoubleFactorial`. -/
theorem map_qDoubleFactorial (f : A →+* B) (q : A) (n : ℕ) :
    f (qDoubleFactorial q n) = qDoubleFactorial (f q) n :=
  match n with
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by simp [map_qInt, map_qDoubleFactorial f q n]

/-- Specialization $[n]_1!! = n!!$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qDoubleFactorial_one_left (n : ℕ) :
    qDoubleFactorial (1 : A) n = (n.doubleFactorial : A) :=
  match n with
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [qDoubleFactorial_add_two, qInt_one_left, qDoubleFactorial_one_left n,
      Nat.doubleFactorial_add_two, Nat.cast_mul]

end QDoubleFactorialSemiring

section QStirlingSecondBSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The Sagan--Swanson type B $q$-Stirling number of the second kind $S_B[n, k] \in A$ over a
semiring `A`, defined by $S_B[0, 0] = 1$, $S_B[0, k + 1] = 0$, $S_B[n + 1, 0] = 1$, and
$S_B[n + 1, k + 1] = S_B[n, k] + [2(k + 1) + 1]_q S_B[n, k + 1]$. -/
def qStirlingSecondB (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
    qStirlingSecondB q n k + qInt q (2 * (k + 1) + 1) * qStirlingSecondB q n (k + 1)

/-- Pattern-matching characterization of `QAnalogue.qStirlingSecondB`. -/
theorem qStirlingSecondB_def (q : A) (n k : ℕ) :
    qStirlingSecondB q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 1
      | n + 1, k + 1 =>
        qStirlingSecondB q n k + qInt q (2 * (k + 1) + 1) * qStirlingSecondB q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S_B[0, 0] = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qStirlingSecondB_zero_zero (q : A) : qStirlingSecondB q 0 0 = 1 :=
  rfl

/-- Boundary vanishing $S_B[0, k + 1] = 0$ in a semiring `A`. -/
@[simp, grind =]
theorem qStirlingSecondB_zero_succ (q : A) (k : ℕ) : qStirlingSecondB q 0 (k + 1) = 0 :=
  rfl

/-- Column-zero boundary evaluation $S_B[n + 1, 0] = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qStirlingSecondB_succ_zero (q : A) (n : ℕ) : qStirlingSecondB q (n + 1) 0 = 1 :=
  rfl

/-- Column-zero evaluation $S_B[n, 0] = 1$ for all $n \in \mathbb{N}$ in a semiring `A`. -/
theorem qStirlingSecondB_zero_right (q : A) (n : ℕ) : qStirlingSecondB q n 0 = 1 := by
  cases n <;> rfl

/-- Triangular recurrence
$S_B[n + 1, k + 1] = S_B[n, k] + [2(k + 1) + 1]_q S_B[n, k + 1]$ in a semiring `A`. -/
@[simp, grind =]
theorem qStirlingSecondB_succ_succ (q : A) (n k : ℕ) :
    qStirlingSecondB q (n + 1) (k + 1) =
      qStirlingSecondB q n k + qInt q (2 * (k + 1) + 1) * qStirlingSecondB q n (k + 1) :=
  rfl

/-- Type B $q$-Stirling numbers of the second kind vanish above the main diagonal ($n < k$). -/
theorem qStirlingSecondB_eq_zero_of_lt (q : A) {n k : ℕ} (h : n < k) :
    qStirlingSecondB q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [qStirlingSecondB_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, add_zero]

/-- Main-diagonal evaluation $S_B[n, n] = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qStirlingSecondB_self (q : A) (n : ℕ) : qStirlingSecondB q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qStirlingSecondB_succ_succ, ih, qStirlingSecondB_eq_zero_of_lt q (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- Every semiring homomorphism preserves `QAnalogue.qStirlingSecondB`. -/
theorem map_qStirlingSecondB (f : A →+* B) (q : A) (n k : ℕ) :
    f (qStirlingSecondB q n k) = qStirlingSecondB (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih, map_qInt]

/-- Specialization $S_B[n, k]\rvert_{q = 1} = S_B(n, k)$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem qStirlingSecondB_one_left (n k : ℕ) :
    qStirlingSecondB (1 : A) n k = (Nat.stirlingSecondB n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih]

private lemma qInt_zero_left_succ (m : ℕ) : qInt (0 : A) (m + 1) = 1 := by
  rw [qInt_succ', zero_mul, add_zero]

/-- Specialization $S_B[n, k]\rvert_{q = 0} = \binom{n}{k}$ at $q = 0$ in a semiring `A`. -/
theorem qStirlingSecondB_zero_left (n k : ℕ) :
    qStirlingSecondB (0 : A) n k = (n.choose k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qStirlingSecondB_succ_succ, qInt_zero_left_succ, one_mul, ih k, ih (k + 1),
        ← Nat.cast_add, ← Nat.choose_succ_succ]

end QStirlingSecondBSemiring

section PolyQStirlingSecondB
open scoped Polynomial

variable (A : Type*) [Semiring A]

/-- The universal polynomial type B $q$-Stirling number of the second kind
$S_{B, X}[n, k] \in A[X]$ over a semiring `A`. -/
noncomputable def polyQStirlingSecondB (n k : ℕ) : A[X] :=
  qStirlingSecondB Polynomial.X n k

/-- Unfolding identity for `QAnalogue.polyQStirlingSecondB`. -/
theorem polyQStirlingSecondB_def (n k : ℕ) :
    polyQStirlingSecondB A n k = qStirlingSecondB (Polynomial.X : A[X]) n k :=
  rfl

end PolyQStirlingSecondB

section EvalMapPolyQStirlingSecondB
open scoped Polynomial

/-- Evaluating `QAnalogue.polyQStirlingSecondB` at $q \in A$ recovers $S_B[n, k]$ over a
commutative semiring `A`. -/
@[simp, grind =]
theorem eval_polyQStirlingSecondB {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    (polyQStirlingSecondB A n k).eval q = qStirlingSecondB q n k := by
  simpa [polyQStirlingSecondB_def] using
    map_qStirlingSecondB (Polynomial.evalRingHom q) (Polynomial.X : A[X]) n k

/-- Mapping `QAnalogue.polyQStirlingSecondB` along a semiring homomorphism $f : A \to+* B$ gives
`QAnalogue.polyQStirlingSecondB` over `B`. -/
@[simp, grind =]
theorem map_polyQStirlingSecondB {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (n k : ℕ) :
    (polyQStirlingSecondB A n k).map f = polyQStirlingSecondB B n k := by
  simpa [polyQStirlingSecondB_def] using
    map_qStirlingSecondB (Polynomial.mapRingHom f) (Polynomial.X : A[X]) n k

/-- Algebra evaluation of `QAnalogue.polyQStirlingSecondB` at $q \in B$ recovers $S_B[n, k]$. -/
@[simp, grind =]
theorem aeval_polyQStirlingSecondB {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
    (q : B) (n k : ℕ) :
    Polynomial.aeval q (polyQStirlingSecondB A n k) = qStirlingSecondB q n k := by
  simpa [polyQStirlingSecondB_def] using
    map_qStirlingSecondB (Polynomial.aeval q).toRingHom (Polynomial.X : A[X]) n k

/-- Every coefficient of $S_{B, X}[n, k] \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_polyQStirlingSecondB_nonneg (n k d : ℕ) :
    0 ≤ (polyQStirlingSecondB ℤ n k).coeff d := by
  rw [← map_polyQStirlingSecondB (Nat.castRingHom ℤ) n k, Polynomial.coeff_map]
  exact Nat.cast_nonneg _

end EvalMapPolyQStirlingSecondB

section OrderedQStirlingSecondBSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The ordered type B $q$-Stirling number of the second kind
$S_B^o[n, k] = [2k]_q!!\, S_B[n, k] \in A$ over a semiring `A`. -/
def orderedQStirlingSecondB (q : A) (n k : ℕ) : A :=
  qDoubleFactorial q (2 * k) * qStirlingSecondB q n k

/-- Unfolding identity for `QAnalogue.orderedQStirlingSecondB`. -/
theorem orderedQStirlingSecondB_def (q : A) (n k : ℕ) :
    orderedQStirlingSecondB q n k = qDoubleFactorial q (2 * k) * qStirlingSecondB q n k :=
  rfl

/-- Base value $S_B^o[0, 0] = 1$ in a semiring `A`. -/
@[simp high, grind =]
theorem orderedQStirlingSecondB_zero_zero (q : A) : orderedQStirlingSecondB q 0 0 = 1 := by
  simp [orderedQStirlingSecondB_def]

/-- Boundary vanishing $S_B^o[0, k + 1] = 0$ in a semiring `A`. -/
@[simp, grind =]
theorem orderedQStirlingSecondB_zero_succ (q : A) (k : ℕ) :
    orderedQStirlingSecondB q 0 (k + 1) = 0 := by
  simp [orderedQStirlingSecondB_def]

/-- Column-zero successor evaluation $S_B^o[n + 1, 0] = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem orderedQStirlingSecondB_succ_zero (q : A) (n : ℕ) :
    orderedQStirlingSecondB q (n + 1) 0 = 1 := by
  simp [orderedQStirlingSecondB_def]

/-- Column-zero evaluation $S_B^o[n, 0] = 1$ for all $n \in \mathbb{N}$ in a semiring `A`. -/
theorem orderedQStirlingSecondB_zero_right (q : A) (n : ℕ) :
    orderedQStirlingSecondB q n 0 = 1 := by
  simp [orderedQStirlingSecondB_def, qStirlingSecondB_zero_right]

/-- Ordered type B $q$-Stirling numbers vanish above the main diagonal ($n < k$). -/
theorem orderedQStirlingSecondB_eq_zero_of_lt (q : A) {n k : ℕ} (h : n < k) :
    orderedQStirlingSecondB q n k = 0 := by
  rw [orderedQStirlingSecondB_def, qStirlingSecondB_eq_zero_of_lt q h, mul_zero]

/-- Main-diagonal evaluation $S_B^o[n, n] = [2n]_q!!$ in a semiring `A`. -/
@[simp, grind =]
theorem orderedQStirlingSecondB_self (q : A) (n : ℕ) :
    orderedQStirlingSecondB q n n = qDoubleFactorial q (2 * n) := by
  rw [orderedQStirlingSecondB_def, qStirlingSecondB_self, mul_one]

/-- Every semiring homomorphism preserves `QAnalogue.orderedQStirlingSecondB`. -/
theorem map_orderedQStirlingSecondB (f : A →+* B) (q : A) (n k : ℕ) :
    f (orderedQStirlingSecondB q n k) = orderedQStirlingSecondB (f q) n k := by
  rw [orderedQStirlingSecondB_def, orderedQStirlingSecondB_def, map_mul, map_qDoubleFactorial,
    map_qStirlingSecondB]

/-- Specialization $S_B^o[n, k]\rvert_{q = 1} = S_B^o(n, k)$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =]
theorem orderedQStirlingSecondB_one_left (n k : ℕ) :
    orderedQStirlingSecondB (1 : A) n k = (Nat.orderedStirlingSecondB n k : A) := by
  rw [orderedQStirlingSecondB_def, qDoubleFactorial_one_left, qStirlingSecondB_one_left,
    ← Nat.cast_mul, ← Nat.orderedStirlingSecondB_def]

end OrderedQStirlingSecondBSemiring

section OrderedQStirlingSecondBCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Triangular recurrence
$S_B^o[n + 1, k + 1] = [2k + 2]_q S_B^o[n, k] + [2(k + 1) + 1]_q S_B^o[n, k + 1]$ over a
commutative semiring `A`. -/
theorem orderedQStirlingSecondB_succ_succ (q : A) (n k : ℕ) :
    orderedQStirlingSecondB q (n + 1) (k + 1) =
      qInt q (2 * k + 2) * orderedQStirlingSecondB q n k +
        qInt q (2 * (k + 1) + 1) * orderedQStirlingSecondB q n (k + 1) := by
  rw [orderedQStirlingSecondB_def, orderedQStirlingSecondB_def, orderedQStirlingSecondB_def,
    qStirlingSecondB_succ_succ, qDoubleFactorial_two_mul_succ]
  ring

end OrderedQStirlingSecondBCommSemiring

/-! ### Sagan--Swanson odd $q$-integer power expansion -/

section OddQIntPowerExpansion

variable {R : Type*} [CommRing R]

/-- Sagan--Swanson odd $q$-integer falling-product expansion over a commutative ring `R`:
for all $q, x \in R$ and $n \in \mathbb{N}$,
$x^n = \sum_{k = 0}^n S_B[n, k] \prod_{j = 0}^{k - 1} (x - [2j + 1]_q)$. -/
theorem pow_eq_sum_qStirlingSecondB (q x : R) (n : ℕ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1),
      qStirlingSecondB q n k * ∏ j ∈ Finset.range k, (x - qInt q (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P : ℕ → R := fun k ↦ ∏ j ∈ Finset.range k, (x - qInt q (2 * j + 1))
    have hstep : x ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1), qStirlingSecondB q n k * P (k + 1) +
          ∑ k ∈ Finset.range (n + 1),
            (qInt q (2 * k + 1) * qStirlingSecondB q n k) * P k := by
      rw [pow_succ, ih, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show P (k + 1) = P k * (x - qInt q (2 * k + 1)) from Finset.prod_range_succ _ k]
      ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1), (qInt q (2 * k + 1) * qStirlingSecondB q n k) * P k =
          qStirlingSecondB q (n + 1) 0 * P 0 +
            ∑ k ∈ Finset.range (n + 1),
              (qInt q (2 * (k + 1) + 1) * qStirlingSecondB q n (k + 1)) * P (k + 1) := by
      have htop :
          (qInt q (2 * (n + 1) + 1) * qStirlingSecondB q n (n + 1)) * P (n + 1) = 0 := by
        rw [qStirlingSecondB_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, zero_mul]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1),
        Finset.sum_range_succ'
          (fun k ↦ (qInt q (2 * k + 1) * qStirlingSecondB q n k) * P k) (n + 1),
        add_comm]
      congr 1
      simp [qStirlingSecondB_zero_right]
    rw [hstep, hshift, ← add_assoc, add_comm (∑ k ∈ Finset.range (n + 1), _), add_assoc,
      ← Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦ qStirlingSecondB q (n + 1) k * P k) (n + 1), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qStirlingSecondB_succ_succ, add_mul]

/-- Odd $q$-integer power specialization over a commutative ring `R`:
$[2m + 1]_q^n = \sum_{k = 0}^n S_B[n, k] \prod_{j = 0}^{k - 1} ([2m + 1]_q - [2j + 1]_q)$. -/
theorem qInt_two_mul_add_one_pow_eq_sum_qStirlingSecondB (q : R) (m n : ℕ) :
    qInt q (2 * m + 1) ^ n = ∑ k ∈ Finset.range (n + 1),
      qStirlingSecondB q n k *
        ∏ j ∈ Finset.range k, (qInt q (2 * m + 1) - qInt q (2 * j + 1)) :=
  pow_eq_sum_qStirlingSecondB q (qInt q (2 * m + 1)) n

end OddQIntPowerExpansion

/-! ### Concrete small-parameter evaluations and witnesses -/

section ConcreteWitnesses

/-- Explicit evaluation $S_B[2, 1] = 2 + q + q^2$ in any semiring `A`. -/
theorem qStirlingSecondB_two_one {A : Type*} [Semiring A] (q : A) :
    qStirlingSecondB q 2 1 = 2 + q + q ^ 2 := by
  rw [qStirlingSecondB_succ_succ, qStirlingSecondB_succ_zero, qStirlingSecondB_self, mul_one,
    qInt_succ, qInt_succ, qInt_one_right, pow_one, ← add_assoc, ← add_assoc, one_add_one_eq_two]

section CommSemiringWitnesses

variable {A : Type*} [CommSemiring A]

/-- Explicit evaluation $S_B[3, 1] = 3 + 3q + 4q^2 + 2q^3 + q^4$ in any commutative semiring `A`. -/
theorem qStirlingSecondB_three_one (q : A) :
    qStirlingSecondB q 3 1 = 3 + 3 * q + 4 * q ^ 2 + 2 * q ^ 3 + q ^ 4 := by
  rw [qStirlingSecondB_succ_succ, qStirlingSecondB_succ_zero, qStirlingSecondB_two_one,
    qInt_succ, qInt_succ, qInt_one_right, pow_one]
  ring

/-- Explicit evaluation $S_B[3, 2] = 3 + 2q + 2q^2 + q^3 + q^4$ in any commutative semiring `A`. -/
theorem qStirlingSecondB_three_two (q : A) :
    qStirlingSecondB q 3 2 = 3 + 2 * q + 2 * q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [qStirlingSecondB_succ_succ, qStirlingSecondB_two_one, qStirlingSecondB_self, mul_one,
    qInt_succ, qInt_succ, qInt_succ, qInt_succ, qInt_one_right, pow_one]
  ring

/-- Explicit evaluation $S_B^o[2, 1] = 2 + 3q + 2q^2 + q^3$ in any commutative semiring `A`. -/
theorem orderedQStirlingSecondB_two_one (q : A) :
    orderedQStirlingSecondB q 2 1 = 2 + 3 * q + 2 * q ^ 2 + q ^ 3 := by
  rw [orderedQStirlingSecondB_def, qDoubleFactorial_add_two, qDoubleFactorial_zero, mul_one,
    qInt_succ, qInt_one_right, pow_one, qStirlingSecondB_two_one]
  ring

end CommSemiringWitnesses

/-- Non-vacuity witness showing $S_B[2, 1] \ne S_B^o[2, 1]$ at $q = 2$ in $\mathbb{Z}$
($8 \ne 24$). -/
theorem qStirlingSecondB_ne_orderedQStirlingSecondB_witness :
    qStirlingSecondB (2 : ℤ) 2 1 ≠ orderedQStirlingSecondB (2 : ℤ) 2 1 := by
  rw [qStirlingSecondB_two_one, orderedQStirlingSecondB_two_one]
  norm_num

end ConcreteWitnesses

end QAnalogue
