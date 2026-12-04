module

public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.Polynomial.Monic

/-!
# $q$-Fibonomial Coefficients and Fibonacci $q$-Factorials

Over an arbitrary semiring, $q$-Fibonomial coefficients $\binom{n}{k}_q^F$ must be defined without
dividing by $1 - q$ or by Fibonacci $q$-factorials $[F_n]_q^!$, since $[F_m]_q$ vanishes at roots
of unity and in positive characteristic. This module constructs the characteristic-free Fibonacci
factorials $F_n^!$, Fibonacci $q$-factorials $[F_n]_q^!$, $q$-Fibonomial coefficients
$\binom{n}{k}_q^F$, and their universal polynomial realizations in $R[X]$.

## Main declarations

- `PaperLib.QFibonomial.fibFactorial`, `PaperLib.QFibonomial.succ_le_fib_add_two`: Fibonacci
  factorials $F_n^! = \prod_{i = 1}^n F_i$ and the growth bound $n + 1 \le F_{n + 2}$.
- `PaperLib.QFibonomial.qFibFactorial`, `PaperLib.QFibonomial.polyQFibFactorial`:
  characteristic-free Fibonacci $q$-factorials $[F_n]_q^!$ and universal polynomials
  $[F_n]_X^! \in R[X]$, with monicity, regularity, and exact degree formulas.
- `PaperLib.QFibonomial.isPalindromicAt_polyQInt`,
  `PaperLib.QFibonomial.isLefschetzAt_polyQInt`,
  `PaperLib.QFibonomial.isPalindromicAt_polyQFibFactorial`: palindromicity and Lefschetz properties
  for $[m]_X$ and $[F_n]_X^!$.
- `PaperLib.QFibonomial.qFibonomial`, `PaperLib.QFibonomial.polyQFibonomial`:
  characteristic-free $q$-Fibonomial coefficients $\binom{n}{k}_q^F$ and universal polynomials
  $\binom{n}{k}_X^F \in R[X]$, with factorial clearing, symmetry, symmetric $(m + n + 1)$ Pascal
  recurrences, monicity, regularity, exact degrees, positivity, and palindromicity.
- `PaperLib.QFibonomial.QFibonomialUnimodalConjecture`: canonical predicate for the
  Bergeron–Ceballos–Küstner (2020) unimodality conjecture for $\binom{m + n}{n}_X^F$.
- `PaperLib.QFibonomial.polyQFibonomial_four_two`,
  `PaperLib.QFibonomial.isLefschetzAt_polyQFibonomial_four_two`,
  `PaperLib.QFibonomial.polyQFibonomial_two_three`,
  `PaperLib.QFibonomial.not_monic_polyQFibonomial_two_three`: concrete evaluation, Lefschetz,
  vanishing, and non-monicity witnesses over $\mathbb{Z}[X]$.

## References

- N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial numbers*,
  SIGMA 16 (2020), 076. DOI: 10.3842/sigma.2020.076.
- B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52. DOI: 10.1515/integ.2010.052.
- T. Amdeberhan, X. Chen, V. H. Moll, and B. E. Sagan, *Generalized Fibonacci polynomials and
  Fibonomial coefficients*, Ann. Comb. 18 (2014), 541–562. DOI: 10.1007/s00026-014-0242-9.
- H. W. Gould, *The bracket function and Fontené-Ward generalized binomial coefficients with
  application to Fibonomial coefficients*, Fibonacci Quart. 7 (1969), 23–40.
  DOI: 10.1080/00150517.1969.12431177.
-/

public section

namespace PaperLib.QFibonomial

open _root_.QAnalogue

section FibFactorial

/-- The Fibonacci factorial $F_n^! = \prod_{i = 1}^n F_i$ defined recursively on $\mathbb{N}$. -/
def fibFactorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => fibFactorial n * Nat.fib (n + 1)

/-- Explicit pattern-matching unfolding of `PaperLib.QFibonomial.fibFactorial`. -/
lemma fibFactorial_def (n : ℕ) :
    fibFactorial n =
      match n with
      | 0 => 1
      | n + 1 => fibFactorial n * Nat.fib (n + 1) := by
  cases n <;> rfl

/-- Base case $F_0^! = 1$. -/
@[simp, grind =] lemma fibFactorial_zero : fibFactorial 0 = 1 := by rfl

/-- Step recurrence $F_{n + 1}^! = F_n^! F_{n + 1}$. -/
@[grind =] lemma fibFactorial_succ (n : ℕ) :
    fibFactorial (n + 1) = fibFactorial n * Nat.fib (n + 1) := by rfl

/-- Evaluation $F_1^! = 1$. -/
@[simp, grind =] lemma fibFactorial_one : fibFactorial 1 = 1 := by simp [fibFactorial_succ]

/-- Every Fibonacci factorial $F_n^!$ is strictly positive. -/
theorem fibFactorial_pos (n : ℕ) : 0 < fibFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fibFactorial_succ]
    exact Nat.mul_pos ih (Nat.fib_pos.mpr (Nat.succ_pos n))

/-- Product representation $F_n^! = \prod_{i = 0}^{n - 1} F_{i + 1}$ over `Finset.range n`. -/
lemma fibFactorial_eq_prod_range (n : ℕ) :
    fibFactorial n = ∏ i ∈ Finset.range n, Nat.fib (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [fibFactorial_succ, ih, Finset.prod_range_succ]

/-- Product representation $F_n^! = \prod_{i \in [1, n]} F_i$ over `Finset.Icc 1 n`. -/
lemma fibFactorial_eq_prod_Icc (n : ℕ) :
    fibFactorial n = ∏ i ∈ Finset.Icc 1 n, Nat.fib i := by
  induction n with
  | zero => simp
  | succ n ih => rw [fibFactorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Growth bound $n + 1 \le F_{n + 2}$ for all $n \in \mathbb{N}$. -/
theorem succ_le_fib_add_two (n : ℕ) : n + 1 ≤ Nat.fib (n + 2) := by
  have h := Nat.le_fib_add_one (n + 2)
  omega

end FibFactorial

section QFibFactorialSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The Fibonacci $q$-factorial $[F_n]_q^! = \prod_{i = 1}^n [F_i]_q$ defined recursively in a
semiring `A`. -/
def qFibFactorial (q : A) : ℕ → A
  | 0 => 1
  | n + 1 => qFibFactorial q n * qInt q (Nat.fib (n + 1))

/-- Explicit pattern-matching unfolding of `PaperLib.QFibonomial.qFibFactorial` in a
semiring `A`. -/
lemma qFibFactorial_def (q : A) (n : ℕ) :
    qFibFactorial q n =
      match n with
      | 0 => 1
      | n + 1 => qFibFactorial q n * qInt q (Nat.fib (n + 1)) := by
  cases n <;> rfl

/-- Base case $[F_0]_q^! = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFibFactorial_zero (q : A) : qFibFactorial q 0 = 1 := by rfl

/-- Step recurrence $[F_{n + 1}]_q^! = [F_n]_q^! [F_{n + 1}]_q$ in a semiring `A`. -/
@[grind =] lemma qFibFactorial_succ (q : A) (n : ℕ) :
    qFibFactorial q (n + 1) = qFibFactorial q n * qInt q (Nat.fib (n + 1)) := by rfl

/-- Evaluation $[F_1]_q^! = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFibFactorial_one_right (q : A) : qFibFactorial q 1 = 1 := by
  simp [qFibFactorial_succ]

/-- Specialization $[F_n]_1^! = F_n^!$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFibFactorial_one_left (n : ℕ) :
    qFibFactorial (1 : A) n = (fibFactorial n : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFibFactorial_succ, ih, qInt_one_left, fibFactorial_succ, Nat.cast_mul]

/-- Every ring homomorphism between semirings preserves `PaperLib.QFibonomial.qFibFactorial`. -/
lemma map_qFibFactorial (f : A →+* B) (q : A) (n : ℕ) :
    f (qFibFactorial q n) = qFibFactorial (f q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [qFibFactorial_succ, ih, map_qInt]

end QFibFactorialSemiring

section QFibFactorialCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Product representation $[F_n]_q^! = \prod_{i = 0}^{n - 1} [F_{i + 1}]_q$ over `Finset.range n`
in a commutative semiring `A`. -/
lemma qFibFactorial_eq_prod_range (q : A) (n : ℕ) :
    qFibFactorial q n = ∏ i ∈ Finset.range n, qInt q (Nat.fib (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFibFactorial_succ, ih, Finset.prod_range_succ]

/-- Product representation $[F_n]_q^! = \prod_{i \in [1, n]} [F_i]_q$ over `Finset.Icc 1 n` in a
commutative semiring `A`. -/
lemma qFibFactorial_eq_prod_Icc (q : A) (n : ℕ) :
    qFibFactorial q n = ∏ i ∈ Finset.Icc 1 n, qInt q (Nat.fib i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFibFactorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

end QFibFactorialCommSemiring

section PolyQFibFactorial
open scoped _root_.Polynomial

/-- The universal polynomial Fibonacci $q$-factorial $[F_n]_X^! = \prod_{i = 1}^n [F_i]_X \in R[X]$
over a semiring `R`. -/
noncomputable def polyQFibFactorial (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  qFibFactorial (Polynomial.X : R[X]) n

/-- Explicit unfolding of `PaperLib.QFibonomial.polyQFibFactorial` in terms of
`PaperLib.QFibonomial.qFibFactorial`. -/
lemma polyQFibFactorial_def (R : Type*) [Semiring R] (n : ℕ) :
    polyQFibFactorial R n = qFibFactorial (Polynomial.X : R[X]) n := by rfl

/-- Base case $[F_0]_X^! = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQFibFactorial_zero (R : Type*) [Semiring R] :
    polyQFibFactorial R 0 = 1 := by rfl

/-- Evaluation $[F_1]_X^! = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQFibFactorial_one (R : Type*) [Semiring R] :
    polyQFibFactorial R 1 = 1 := qFibFactorial_one_right _

/-- Step recurrence $[F_{n + 1}]_X^! = [F_n]_X^! [F_{n + 1}]_X$ in $R[X]$. -/
@[grind =] lemma polyQFibFactorial_succ (R : Type*) [Semiring R] (n : ℕ) :
    polyQFibFactorial R (n + 1) = polyQFibFactorial R n * polyQInt R (Nat.fib (n + 1)) := by rfl

/-- Evaluating `PaperLib.QFibonomial.polyQFibFactorial` at $q \in R$ recovers
`PaperLib.QFibonomial.qFibFactorial` over a commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQFibFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (polyQFibFactorial R n).eval q = qFibFactorial q n := by
  simpa [polyQFibFactorial_def] using
    map_qFibFactorial (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n

/-- Algebra evaluation of `PaperLib.QFibonomial.polyQFibFactorial` at $q \in A$ recovers
`PaperLib.QFibonomial.qFibFactorial`. -/
@[simp, grind =] lemma aeval_polyQFibFactorial {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (q : A) (n : ℕ) :
    Polynomial.aeval q (polyQFibFactorial R n) = qFibFactorial q n := by
  simpa [polyQFibFactorial_def] using
    map_qFibFactorial (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n

/-- Mapping `PaperLib.QFibonomial.polyQFibFactorial` along a ring homomorphism $f : R \to+* S$
gives `PaperLib.QFibonomial.polyQFibFactorial` over `S`. -/
@[simp, grind =] lemma map_polyQFibFactorial {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) :
    (polyQFibFactorial R n).map f = polyQFibFactorial S n := by
  simpa [polyQFibFactorial_def] using
    map_qFibFactorial (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n

private lemma monic_polyQInt_semiring (R : Type*) [Semiring R] {m : ℕ} (hm : 0 < m) :
    (polyQInt R m).Monic := by
  have hZ : (polyQInt ℤ m).Monic := monic_polyQInt ℤ hm
  have hN : (polyQInt ℕ m).Monic := by
    refine Polynomial.monic_of_injective (f := Nat.castRingHom ℤ) Nat.cast_injective ?_
    simpa [map_polyQInt] using hZ
  rw [← map_polyQInt (Nat.castRingHom R) m]
  exact hN.map (Nat.castRingHom R)

private lemma natDegree_polyQInt_semiring (R : Type*) [Semiring R] [Nontrivial R]
    {m : ℕ} (hm : 0 < m) :
    (polyQInt R m).natDegree = m - 1 := by
  have hZ : (polyQInt ℤ m).natDegree = m - 1 := natDegree_polyQInt ℤ hm
  have hN_mon : (polyQInt ℕ m).Monic := monic_polyQInt_semiring ℕ hm
  have hN : (polyQInt ℕ m).natDegree = m - 1 := by
    rw [← hZ, ← map_polyQInt (Nat.castRingHom ℤ) m, hN_mon.natDegree_map (Nat.castRingHom ℤ)]
  rw [← map_polyQInt (Nat.castRingHom R) m, hN_mon.natDegree_map (Nat.castRingHom R), hN]

private lemma exists_max_ne_coeff {R : Type*} [Semiring R] {p q : R[X]} (hne : p ≠ q) :
    ∃ d, p.coeff d ≠ q.coeff d ∧ ∀ j, d < j → p.coeff j = q.coeff j := by
  classical
  let S : Finset ℕ := (p.support ∪ q.support).filter fun k ↦ p.coeff k ≠ q.coeff k
  have hmemS : ∀ {k}, p.coeff k ≠ q.coeff k → k ∈ S := fun {k} hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (by_cases (fun hp : p.coeff k = 0 ↦
      Or.inr (Polynomial.mem_support_iff.mpr (by simpa [hp] using Ne.symm hk)))
      fun hp ↦ Or.inl (Polynomial.mem_support_iff.mpr hp)), hk⟩
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hne (by
      ext k
      exact by_contra fun hk ↦ by
        have hm := hmemS hk
        rw [hempty] at hm
        exact Finset.notMem_empty k hm)
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun j hj ↦ ?_⟩
  by_contra hjne
  exact (not_le_of_gt hj) (Finset.le_max' S j (hmemS hjne))

private lemma monic_isRegular_of_isCancelAdd {R : Type*} [Semiring R] [IsCancelAdd R]
    {p : R[X]} (hp : p.Monic) : IsRegular p := by
  classical
  refine ⟨fun q r hqr ↦ by_contra fun hne ↦ ?_, fun q r hqr ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨d, hd, htop⟩ := exists_max_ne_coeff hne
    have hc := congrArg (fun f ↦ f.coeff (p.natDegree + d)) hqr
    have hm : (p.natDegree, d) ∈ Finset.antidiagonal (p.natDegree + d) :=
      Finset.mem_antidiagonal.mpr rfl
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      ← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm] at hc
    have he : ∑ x ∈ (Finset.antidiagonal (p.natDegree + d)).erase (p.natDegree, d),
          p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (p.natDegree + d)).erase (p.natDegree, d),
          p.coeff x.1 * r.coeff x.2 := Finset.sum_congr rfl fun x hx ↦ by
      have hs := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      rcases lt_or_gt_of_ne (fun h ↦ Finset.ne_of_mem_erase hx (Prod.ext h (by omega))) with
        hlt | hgt
      · rw [htop x.2 (by omega)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_mul]
    rw [he] at hc
    have hlc := add_right_cancel hc
    rw [← Polynomial.leadingCoeff, hp.leadingCoeff, one_mul, one_mul] at hlc
    exact hd hlc
  · obtain ⟨d, hd, htop⟩ := exists_max_ne_coeff hne
    have hc := congrArg (fun f ↦ f.coeff (d + p.natDegree)) hqr
    have hm : (d, p.natDegree) ∈ Finset.antidiagonal (d + p.natDegree) :=
      Finset.mem_antidiagonal.mpr rfl
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      ← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm] at hc
    have he : ∑ x ∈ (Finset.antidiagonal (d + p.natDegree)).erase (d, p.natDegree),
          q.coeff x.1 * p.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (d + p.natDegree)).erase (d, p.natDegree),
          r.coeff x.1 * p.coeff x.2 := Finset.sum_congr rfl fun x hx ↦ by
      have hs := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      rcases lt_or_gt_of_ne (fun h ↦ Finset.ne_of_mem_erase hx (Prod.ext (by omega) h)) with
        hlt | hgt
      · rw [htop x.1 (by omega)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
    rw [he] at hc
    have hlc := add_right_cancel hc
    rw [← Polynomial.leadingCoeff, hp.leadingCoeff, mul_one, mul_one] at hlc
    exact hd hlc

/-- Every polynomial Fibonacci $q$-factorial $[F_n]_X^! \in R[X]$ is monic over any semiring `R`. -/
theorem monic_polyQFibFactorial (R : Type*) [Semiring R] (n : ℕ) :
    (polyQFibFactorial R n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_one
  | succ n ih =>
    rw [polyQFibFactorial_succ]
    exact ih.mul (monic_polyQInt_semiring R (Nat.fib_pos.mpr (Nat.succ_pos n)))

/-- Every polynomial Fibonacci $q$-factorial $[F_n]_X^! \in R[X]$ is regular over any semiring `R`
with additive cancellation (in particular, over $\mathbb{N}$ and over any ring). -/
theorem isRegular_polyQFibFactorial (R : Type*) [Semiring R] [IsCancelAdd R] (n : ℕ) :
    IsRegular (polyQFibFactorial R n) :=
  monic_isRegular_of_isCancelAdd (monic_polyQFibFactorial R n)

/-- Over a nontrivial semiring `R`, the polynomial Fibonacci $q$-factorial $[F_n]_X^! \in R[X]$ has
exact degree $F_{n + 2} - 1 - n$. -/
@[simp, grind =] theorem natDegree_polyQFibFactorial (R : Type*) [Semiring R] [Nontrivial R]
    (n : ℕ) :
    (polyQFibFactorial R n).natDegree = Nat.fib (n + 2) - 1 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    have hmon_int : (polyQInt R (Nat.fib (n + 1))).Monic := monic_polyQInt_semiring R hpos
    rw [polyQFibFactorial_succ, (monic_polyQFibFactorial R n).natDegree_mul hmon_int, ih,
      natDegree_polyQInt_semiring R hpos]
    have hle : n + 1 ≤ Nat.fib (n + 2) := succ_le_fib_add_two n
    have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    rw [show n + 1 + 2 = n + 3 by rfl]
    omega

end PolyQFibFactorial

section PalindromicityPolyQIntAndFactorial
open scoped _root_.Polynomial

/-- Every polynomial $q$-integer $[m]_X \in R[X]$ is palindromic at formal degree $m - 1$ over any
semiring `R`. -/
theorem isPalindromicAt_polyQInt (R : Type*) [Semiring R] (m : ℕ) :
    PaperLib.Polynomial.IsPalindromicAt (m - 1) (polyQInt R m) := by
  cases m with
  | zero =>
    rw [Nat.zero_sub, polyQInt_zero]
    exact PaperLib.Polynomial.IsPalindromicAt.zero 0
  | succ k =>
    have hset : Finset.range (k + 1) = Finset.Icc 0 k := by
      ext i
      simp
    have heq : polyQInt R (k + 1) = PaperLib.Polynomial.symmInterval R k 0 := by
      rw [polyQInt_def, qInt_def, PaperLib.Polynomial.symmInterval_def, tsub_zero, hset]
    rw [Nat.succ_sub_one, heq]
    exact PaperLib.Polynomial.isPalindromicAt_symmInterval R k 0

/-- Over any ordered semiring `R`, the polynomial $q$-integer $[m]_X \in R[X]$ is Lefschetz at
formal degree $m - 1$. -/
theorem isLefschetzAt_polyQInt (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (m : ℕ) :
    PaperLib.Polynomial.IsLefschetzAt (m - 1) (polyQInt R m) := by
  cases m with
  | zero =>
    rw [Nat.zero_sub, polyQInt_zero]
    exact PaperLib.Polynomial.IsLefschetzAt.zero 0
  | succ k =>
    have hset : Finset.range (k + 1) = Finset.Icc 0 k := by
      ext i
      simp
    have heq : polyQInt R (k + 1) = PaperLib.Polynomial.symmInterval R k 0 := by
      rw [polyQInt_def, qInt_def, PaperLib.Polynomial.symmInterval_def, tsub_zero, hset]
    rw [Nat.succ_sub_one, heq]
    exact PaperLib.Polynomial.isLefschetzAt_symmInterval (Nat.zero_le k)

/-- Over any semiring `R`, the polynomial Fibonacci $q$-factorial $[F_n]_X^! \in R[X]$ is
palindromic at formal degree $F_{n + 2} - 1 - n$. -/
theorem isPalindromicAt_polyQFibFactorial (R : Type*) [Semiring R] (n : ℕ) :
    PaperLib.Polynomial.IsPalindromicAt (Nat.fib (n + 2) - 1 - n) (polyQFibFactorial R n) := by
  induction n with
  | zero =>
    have hdeg : Nat.fib 2 - 1 - 0 = 0 := by simp
    rw [polyQFibFactorial_zero, hdeg]
    exact PaperLib.Polynomial.IsPalindromicAt.one_zero
  | succ n ih =>
    have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    have hle : n + 1 ≤ Nat.fib (n + 2) := succ_le_fib_add_two n
    have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have hdeg :
        (Nat.fib (n + 2) - 1 - n) + (Nat.fib (n + 1) - 1) = Nat.fib (n + 3) - 1 - (n + 1) := by
      omega
    rw [polyQFibFactorial_succ, ← hdeg]
    exact ih.mul (isPalindromicAt_polyQInt R (Nat.fib (n + 1)))

end PalindromicityPolyQIntAndFactorial

section QFibonomialSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The characteristic-free $q$-Fibonomial coefficient $\binom{n}{k}_q^F$ in a semiring `A`,
defined recursively by $\binom{n}{0}_q^F = 1$, $\binom{0}{k + 1}_q^F = 0$, and for $k \le n$,
$\binom{n + 1}{k + 1}_q^F = [F_{n - k + 1}]_{q^{F_{k + 1}}} \binom{n}{k}_q^F +
q^{F_{n - k + 1} F_{k + 1}} [F_k]_{q^{F_{n - k}}} \binom{n}{k + 1}_q^F$ (and $0$ when $k > n$). -/
def qFibonomial (q : A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    if k ≤ n then
      qInt (q ^ Nat.fib (k + 1)) (Nat.fib (n - k + 1)) * qFibonomial q n k +
        q ^ (Nat.fib (n - k + 1) * Nat.fib (k + 1)) *
          qInt (q ^ Nat.fib (n - k)) (Nat.fib k) * qFibonomial q n (k + 1)
    else 0

/-- Explicit pattern-matching unfolding of `PaperLib.QFibonomial.qFibonomial` in a semiring `A`. -/
lemma qFibonomial_def (q : A) (n k : ℕ) :
    qFibonomial q n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 =>
        if k ≤ n then
          qInt (q ^ Nat.fib (k + 1)) (Nat.fib (n - k + 1)) * qFibonomial q n k +
            q ^ (Nat.fib (n - k + 1) * Nat.fib (k + 1)) *
              qInt (q ^ Nat.fib (n - k)) (Nat.fib k) * qFibonomial q n (k + 1)
        else 0 := by
  cases n <;> cases k <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_q^F = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFibonomial_zero_right (q : A) (n : ℕ) :
    qFibonomial q n 0 = 1 := by
  cases n <;> rfl

/-- Left-zero boundary value $\binom{0}{k + 1}_q^F = 0$ in a semiring `A`. -/
@[grind =] lemma qFibonomial_zero_left_succ (q : A) (k : ℕ) :
    qFibonomial q 0 (k + 1) = 0 := by rfl

/-- Primary $q$-Fibonomial Pascal recurrence for $\binom{n + 1}{k + 1}_q^F$ in a semiring `A`. -/
lemma qFibonomial_succ_succ (q : A) (n k : ℕ) :
    qFibonomial q (n + 1) (k + 1) =
      if k ≤ n then
        qInt (q ^ Nat.fib (k + 1)) (Nat.fib (n - k + 1)) * qFibonomial q n k +
          q ^ (Nat.fib (n - k + 1) * Nat.fib (k + 1)) *
            qInt (q ^ Nat.fib (n - k)) (Nat.fib k) * qFibonomial q n (k + 1)
      else 0 := by rfl

/-- Vanishing of $\binom{n}{k}_q^F$ for $n < k$ in a semiring `A`. -/
@[simp, grind =] lemma qFibonomial_eq_zero_of_lt (q : A) {n k : ℕ} (h : n < k) :
    qFibonomial q n k = 0 := by
  cases n with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    exact qFibonomial_zero_left_succ q k
  | succ n =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    rw [qFibonomial_succ_succ, ite_eq_right (by omega)]

/-- Diagonal evaluation $\binom{n}{n}_q^F = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFibonomial_self (q : A) (n : ℕ) : qFibonomial q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFibonomial_succ_succ, ite_eq_left le_rfl, Nat.sub_self, Nat.zero_add, Nat.fib_one,
      qInt_one_right, one_mul, ih, qFibonomial_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero,
      add_zero]

/-- Evaluation $\binom{n}{1}_q^F = [F_n]_q$ for all $n \in \mathbb{N}$ in a semiring `A`. -/
@[simp, grind =] lemma qFibonomial_one_right (q : A) (n : ℕ) :
    qFibonomial q n 1 = qInt q (Nat.fib n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [qFibonomial_succ_succ, ite_eq_left (Nat.zero_le n), Nat.sub_zero, Nat.fib_one, pow_one,
      qFibonomial_zero_right, mul_one, Nat.fib_zero, qInt_zero, mul_zero, zero_mul, add_zero]

/-- Every ring homomorphism between semirings preserves $q$-Fibonomial coefficients. -/
lemma map_qFibonomial (f : A →+* B) (q : A) (n k : ℕ) :
    f (qFibonomial q n k) = qFibonomial (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases h : k ≤ n
      · simp [qFibonomial_succ_succ, h, ih, map_qInt]
      · simp [qFibonomial_succ_succ, h]

end QFibonomialSemiring

section PolyQFibonomialSemiring
open scoped _root_.Polynomial

variable (R : Type*) [Semiring R]

/-- The universal polynomial $q$-Fibonomial coefficient $\binom{n}{k}_X^F \in R[X]$ over a
semiring `R`. -/
noncomputable def polyQFibonomial (n k : ℕ) : R[X] := qFibonomial (Polynomial.X : R[X]) n k

/-- Explicit unfolding of `PaperLib.QFibonomial.polyQFibonomial` in terms of
`PaperLib.QFibonomial.qFibonomial`. -/
lemma polyQFibonomial_def (n k : ℕ) :
    polyQFibonomial R n k = qFibonomial (Polynomial.X : R[X]) n k := by rfl

/-- Right-zero boundary value $\binom{n}{0}_X^F = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQFibonomial_zero_right (n : ℕ) :
    polyQFibonomial R n 0 = 1 := qFibonomial_zero_right _ n

/-- Left-zero boundary value $\binom{0}{k + 1}_X^F = 0$ in $R[X]$. -/
@[grind =] lemma polyQFibonomial_zero_left_succ (k : ℕ) :
    polyQFibonomial R 0 (k + 1) = 0 := by rfl

/-- Primary $q$-Fibonomial Pascal recurrence for `PaperLib.QFibonomial.polyQFibonomial` in
$R[X]$. -/
lemma polyQFibonomial_succ_succ (n k : ℕ) :
    polyQFibonomial R (n + 1) (k + 1) =
      if k ≤ n then
        qInt ((Polynomial.X : R[X]) ^ Nat.fib (k + 1)) (Nat.fib (n - k + 1)) *
            polyQFibonomial R n k +
          (Polynomial.X : R[X]) ^ (Nat.fib (n - k + 1) * Nat.fib (k + 1)) *
            qInt ((Polynomial.X : R[X]) ^ Nat.fib (n - k)) (Nat.fib k) *
            polyQFibonomial R n (k + 1)
      else 0 := by rfl

/-- Vanishing of `PaperLib.QFibonomial.polyQFibonomial` for $n < k$ in $R[X]$. -/
@[simp, grind =] lemma polyQFibonomial_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    polyQFibonomial R n k = 0 := qFibonomial_eq_zero_of_lt _ h

/-- Diagonal evaluation $\binom{n}{n}_X^F = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQFibonomial_self (n : ℕ) :
    polyQFibonomial R n n = 1 := qFibonomial_self _ n

/-- Evaluation $\binom{n}{1}_X^F = [F_n]_X$ in $R[X]$. -/
@[simp, grind =] lemma polyQFibonomial_one_right (n : ℕ) :
    polyQFibonomial R n 1 = polyQInt R (Nat.fib n) := qFibonomial_one_right _ n

end PolyQFibonomialSemiring

section EvalMapPolyQFibonomial
open scoped _root_.Polynomial

/-- Evaluating `PaperLib.QFibonomial.polyQFibonomial` at $q \in R$ recovers
`PaperLib.QFibonomial.qFibonomial` over a commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQFibonomial {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    (polyQFibonomial R n k).eval q = qFibonomial q n k := by
  simpa [polyQFibonomial_def] using
    map_qFibonomial (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n k

/-- Algebra evaluation of `PaperLib.QFibonomial.polyQFibonomial` at $q \in A$ recovers
`PaperLib.QFibonomial.qFibonomial`. -/
@[simp, grind =] lemma aeval_polyQFibonomial {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (q : A) (n k : ℕ) :
    Polynomial.aeval q (polyQFibonomial R n k) = qFibonomial q n k := by
  simpa [polyQFibonomial_def] using
    map_qFibonomial (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n k

/-- Mapping `PaperLib.QFibonomial.polyQFibonomial` along a ring homomorphism $f : R \to+* S$
gives `PaperLib.QFibonomial.polyQFibonomial` over `S`. -/
@[simp, grind =] lemma map_polyQFibonomial {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n k : ℕ) :
    (polyQFibonomial R n k).map f = polyQFibonomial S n k := by
  simpa [polyQFibonomial_def] using
    map_qFibonomial (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n k

/-- Over any semiring `R`, `polyQFibonomial R n k` is the base change of `polyQFibonomial ℕ n k`
along `Nat.castRingHom R`. -/
lemma polyQFibonomial_eq_map_nat (R : Type*) [Semiring R] (n k : ℕ) :
    polyQFibonomial R n k = (polyQFibonomial ℕ n k).map (Nat.castRingHom R) :=
  (map_polyQFibonomial (Nat.castRingHom R) n k).symm

end EvalMapPolyQFibonomial

section QFibonomialIdentities
open scoped _root_.Polynomial

/-- Denominator-cleared Fibonacci $q$-factorial identity in a commutative semiring `A`:
for $k \le n$, $\binom{n}{k}_q^F ([F_k]_q^! [F_{n - k}]_q^!) = [F_n]_q^!$. -/
theorem qFibonomial_mul_qFibFactorial {A : Type*} [CommSemiring A] (q : A) {n k : ℕ}
    (h : k ≤ n) :
    qFibonomial q n k * (qFibFactorial q k * qFibFactorial q (n - k)) = qFibFactorial q n := by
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
        have hfnk : qFibFactorial q (n + 1 - (k + 1)) =
            qFibFactorial q (n - (k + 1)) * qInt q (Nat.fib (n - k)) := by
          rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, qFibFactorial_succ,
            show n - (k + 1) + 1 = n - k by omega]
        have hfib : Nat.fib (k + 1) * Nat.fib (n - k + 1) + Nat.fib (n - k) * Nat.fib k =
            Nat.fib (n + 1) := by
          have hf := Nat.fib_add k (n - k)
          rw [show k + (n - k) + 1 = n + 1 by omega] at hf
          rw [hf, add_comm, mul_comm (Nat.fib k), mul_comm (Nat.fib (k + 1))]
        calc
          qFibonomial q (n + 1) (k + 1) *
              (qFibFactorial q (k + 1) * qFibFactorial q (n + 1 - (k + 1)))
            = (qInt q (Nat.fib (k + 1)) * qInt (q ^ Nat.fib (k + 1)) (Nat.fib (n - k + 1))) *
                (qFibonomial q n k * (qFibFactorial q k * qFibFactorial q (n - k))) +
              q ^ (Nat.fib (k + 1) * Nat.fib (n - k + 1)) *
                (qInt q (Nat.fib (n - k)) * qInt (q ^ Nat.fib (n - k)) (Nat.fib k)) *
                (qFibonomial q n (k + 1) *
                  (qFibFactorial q (k + 1) * qFibFactorial q (n - (k + 1)))) := by
              rw [qFibonomial_succ_succ, ite_eq_left hk0, add_mul]
              congr 1
              · rw [show n + 1 - (k + 1) = n - k by omega, qFibFactorial_succ]; ring
              · rw [hfnk, mul_comm (Nat.fib (n - k + 1)) (Nat.fib (k + 1))]; ring
          _ = qFibFactorial q n * (qInt q (Nat.fib (k + 1) * Nat.fib (n - k + 1)) +
                q ^ (Nat.fib (k + 1) * Nat.fib (n - k + 1)) *
                  qInt q (Nat.fib (n - k) * Nat.fib k)) := by
              rw [← qInt_mul, ← qInt_mul, ih hk0, ih hk1]; ring
          _ = qFibFactorial q (n + 1) := by rw [← qInt_add, hfib, qFibFactorial_succ]

/-- Complement symmetry $\binom{n}{n - k}_q^F = \binom{n}{k}_q^F$ for $k \le n$ in any
semiring `A`. -/
theorem qFibonomial_sub_self {A : Type*} [Semiring A] (q : A) {n k : ℕ} (h : k ≤ n) :
    qFibonomial q n (n - k) = qFibonomial q n k := by
  have hZ : polyQFibonomial ℤ n (n - k) = polyQFibonomial ℤ n k := by
    have hreg : IsRegular (polyQFibFactorial ℤ k * polyQFibFactorial ℤ (n - k)) :=
      (isRegular_polyQFibFactorial ℤ k).mul (isRegular_polyQFibFactorial ℤ (n - k))
    apply hreg.right
    have h1 :
        polyQFibonomial ℤ n (n - k) * (polyQFibFactorial ℤ k * polyQFibFactorial ℤ (n - k)) =
          polyQFibFactorial ℤ n := by
      have hmul := qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) (Nat.sub_le n k)
      rw [Nat.sub_sub_self h, mul_comm (qFibFactorial (Polynomial.X : ℤ[X]) (n - k))] at hmul
      simpa [polyQFibonomial_def, polyQFibFactorial_def] using hmul
    have h2 :
        polyQFibonomial ℤ n k * (polyQFibFactorial ℤ k * polyQFibFactorial ℤ (n - k)) =
          polyQFibFactorial ℤ n := by
      simpa [polyQFibonomial_def, polyQFibFactorial_def] using
        qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) h
    exact h1.trans h2.symm
  have hN : polyQFibonomial ℕ n (n - k) = polyQFibonomial ℕ n k := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa [map_polyQFibonomial] using hZ
  have hA := congrArg (Polynomial.aeval q) hN
  simpa only [aeval_polyQFibonomial] using hA

/-- Symmetric right-step $(m + n + 1)$ $q$-Fibonomial Pascal recurrence in a semiring `A`:
$\binom{m + n + 1}{n + 1}_q^F = [F_{m + 1}]_{q^{F_{n + 1}}} \binom{m + n}{n}_q^F +
q^{F_{m + 1} F_{n + 1}} [F_n]_{q^{F_m}} \binom{m + n}{n + 1}_q^F$. -/
theorem qFibonomial_add_succ_right {A : Type*} [Semiring A] (q : A) (m n : ℕ) :
    qFibonomial q (m + n + 1) (n + 1) =
      qInt (q ^ Nat.fib (n + 1)) (Nat.fib (m + 1)) * qFibonomial q (m + n) n +
        q ^ (Nat.fib (m + 1) * Nat.fib (n + 1)) *
          qInt (q ^ Nat.fib m) (Nat.fib n) * qFibonomial q (m + n) (n + 1) := by
  rw [qFibonomial_succ_succ, ite_eq_left (Nat.le_add_left n m), Nat.add_sub_cancel]

/-- Symmetric left-step $(m + n + 1)$ $q$-Fibonomial Pascal recurrence in a semiring `A`:
$\binom{m + n + 1}{m + 1}_q^F = [F_{n + 1}]_{q^{F_{m + 1}}} \binom{m + n}{m}_q^F +
q^{F_{n + 1} F_{m + 1}} [F_m]_{q^{F_n}} \binom{m + n}{m + 1}_q^F$. -/
theorem qFibonomial_add_succ_left {A : Type*} [Semiring A] (q : A) (m n : ℕ) :
    qFibonomial q (m + n + 1) (m + 1) =
      qInt (q ^ Nat.fib (m + 1)) (Nat.fib (n + 1)) * qFibonomial q (m + n) m +
        q ^ (Nat.fib (n + 1) * Nat.fib (m + 1)) *
          qInt (q ^ Nat.fib n) (Nat.fib m) * qFibonomial q (m + n) (m + 1) := by
  rw [add_comm m n]
  exact qFibonomial_add_succ_right q n m

/-- Dual $(m + n + 1)$ $q$-Fibonomial Pascal recurrence in a semiring `A`:
$\binom{m + n + 1}{n + 1}_q^F = q^{F_m F_n} [F_{m + 1}]_{q^{F_{n + 1}}} \binom{m + n}{n}_q^F +
[F_n]_{q^{F_m}} \binom{m + n}{n + 1}_q^F$. -/
theorem qFibonomial_add_succ_dual {A : Type*} [Semiring A] (q : A) (m n : ℕ) :
    qFibonomial q (m + n + 1) (n + 1) =
      q ^ (Nat.fib m * Nat.fib n) *
          qInt (q ^ Nat.fib (n + 1)) (Nat.fib (m + 1)) * qFibonomial q (m + n) n +
        qInt (q ^ Nat.fib m) (Nat.fib n) * qFibonomial q (m + n) (n + 1) := by
  have hZ : polyQFibonomial ℤ (m + n + 1) (n + 1) =
      (Polynomial.X : ℤ[X]) ^ (Nat.fib m * Nat.fib n) *
          qInt ((Polynomial.X : ℤ[X]) ^ Nat.fib (n + 1)) (Nat.fib (m + 1)) *
            polyQFibonomial ℤ (m + n) n +
        qInt ((Polynomial.X : ℤ[X]) ^ Nat.fib m) (Nat.fib n) *
          polyQFibonomial ℤ (m + n) (n + 1) := by
    apply ((isRegular_polyQFibFactorial ℤ (n + 1)).mul (isRegular_polyQFibFactorial ℤ m)).right
    dsimp only
    let B := polyQFibonomial ℤ
    let F := polyQFibFactorial ℤ
    let x : ℤ[X] := Polynomial.X
    have hlhs : B (m + n + 1) (n + 1) * (F (n + 1) * F m) = F (m + n + 1) := by
      simpa [B, F, polyQFibonomial_def, polyQFibFactorial_def,
        show m + n + 1 - (n + 1) = m by omega] using
        qFibonomial_mul_qFibFactorial x (by omega : n + 1 ≤ m + n + 1)
    have hr1 : B (m + n) n * (F n * F m) = F (m + n) := by
      simpa [B, F, polyQFibonomial_def, polyQFibFactorial_def, Nat.add_sub_cancel] using
        qFibonomial_mul_qFibFactorial x (Nat.le_add_left n m)
    change B (m + n + 1) (n + 1) * (F (n + 1) * F m) = _
    rw [hlhs, add_mul]
    cases m with
    | zero => simp [F]
    | succ m' =>
      have hr2 : B (m' + n + 1) (n + 1) * (F (n + 1) * F m') = F (m' + n + 1) := by
        simpa [B, F, polyQFibonomial_def, polyQFibFactorial_def,
          show m' + n + 1 - (n + 1) = m' by omega] using
          qFibonomial_mul_qFibFactorial x (by omega : n + 1 ≤ m' + n + 1)
      have hfib : Nat.fib (m' + 1) * Nat.fib n + Nat.fib (n + 1) * Nat.fib (m' + 2) =
          Nat.fib (m' + n + 2) := by
        have hf := Nat.fib_add n (m' + 1)
        rw [show n + (m' + 1) + 1 = m' + n + 2 by omega] at hf
        rw [hf, mul_comm (Nat.fib n), mul_comm (Nat.fib (n + 1))]
      rw [show m' + 1 + n = m' + n + 1 by omega] at hr1 ⊢
      rw [show m' + 1 + 1 = m' + 2 by rfl]
      rw [show x ^ (Nat.fib (m' + 1) * Nat.fib n) *
            qInt (x ^ Nat.fib (n + 1)) (Nat.fib (m' + 2)) * B (m' + n + 1) n *
            (F (n + 1) * F (m' + 1)) =
          x ^ (Nat.fib (m' + 1) * Nat.fib n) *
            (polyQInt ℤ (Nat.fib (n + 1)) * qInt (x ^ Nat.fib (n + 1)) (Nat.fib (m' + 2))) *
            (B (m' + n + 1) n * (F n * F (m' + 1))) by
          dsimp only [F]; rw [polyQFibFactorial_succ ℤ n]; ring,
        show qInt (x ^ Nat.fib (m' + 1)) (Nat.fib n) * B (m' + n + 1) (n + 1) *
            (F (n + 1) * F (m' + 1)) =
          (polyQInt ℤ (Nat.fib (m' + 1)) * qInt (x ^ Nat.fib (m' + 1)) (Nat.fib n)) *
            (B (m' + n + 1) (n + 1) * (F (n + 1) * F m')) by
          dsimp only [F]; rw [polyQFibFactorial_succ ℤ m']; ring,
        polyQInt_def, polyQInt_def, ← qInt_mul, ← qInt_mul, hr1, hr2,
        show m' + n + 1 + 1 = m' + n + 2 by rfl, show F (m' + n + 2) =
          F (m' + n + 1) * polyQInt ℤ (Nat.fib (m' + n + 2)) from polyQFibFactorial_succ ℤ _,
        polyQInt_def, ← hfib, qInt_add]
      ring
  let xN : ℕ[X] := Polynomial.X
  have hN : polyQFibonomial ℕ (m + n + 1) (n + 1) =
      xN ^ (Nat.fib m * Nat.fib n) * qInt (xN ^ Nat.fib (n + 1)) (Nat.fib (m + 1)) *
          polyQFibonomial ℕ (m + n) n +
        qInt (xN ^ Nat.fib m) (Nat.fib n) * polyQFibonomial ℕ (m + n) (n + 1) := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    have hm1 := map_qInt (Polynomial.mapRingHom (Nat.castRingHom ℤ))
      (xN ^ Nat.fib (n + 1)) (Nat.fib (m + 1))
    have hm2 := map_qInt (Polynomial.mapRingHom (Nat.castRingHom ℤ)) (xN ^ Nat.fib m) (Nat.fib n)
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_pow, xN, Polynomial.map_X] at hm1 hm2
    simpa [xN, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_polyQFibonomial,
      hm1, hm2] using hZ
  have hA := congrArg (Polynomial.aeval q) hN
  have ha1 := map_qInt (Polynomial.aeval q).toRingHom (xN ^ Nat.fib (n + 1)) (Nat.fib (m + 1))
  have ha2 := map_qInt (Polynomial.aeval q).toRingHom (xN ^ Nat.fib m) (Nat.fib n)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, xN, Polynomial.aeval_X] at ha1 ha2
  simpa only [xN, map_add, map_mul, map_pow, Polynomial.aeval_X, aeval_polyQFibonomial,
    ha1, ha2] using hA

end QFibonomialIdentities

section PolyQFibonomialProperties
open scoped _root_.Polynomial

private lemma monic_polyQFibonomial_nat {n k : ℕ} (h : k ≤ n) :
    (polyQFibonomial ℕ n k).Monic := by
  have hprod :
      polyQFibonomial ℤ n k * (polyQFibFactorial ℤ k * polyQFibFactorial ℤ (n - k)) =
        polyQFibFactorial ℤ n := by
    simpa [polyQFibonomial_def, polyQFibFactorial_def] using
      qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) h
  have hfac : (polyQFibFactorial ℤ k * polyQFibFactorial ℤ (n - k)).Monic :=
    (monic_polyQFibFactorial ℤ k).mul (monic_polyQFibFactorial ℤ (n - k))
  have hZ : (polyQFibonomial ℤ n k).Monic :=
    hfac.of_mul_monic_right (hprod.symm ▸ monic_polyQFibFactorial ℤ n)
  refine Polynomial.monic_of_injective (f := Nat.castRingHom ℤ) Nat.cast_injective ?_
  simpa [map_polyQFibonomial] using hZ

/-- For $k \le n$, the universal $q$-Fibonomial polynomial $\binom{n}{k}_X^F \in R[X]$ is monic
over any semiring `R`. -/
theorem monic_polyQFibonomial (R : Type*) [Semiring R] {n k : ℕ} (h : k ≤ n) :
    (polyQFibonomial R n k).Monic := by
  rw [polyQFibonomial_eq_map_nat]
  exact (monic_polyQFibonomial_nat h).map (Nat.castRingHom R)

/-- For $k \le n$, the universal $q$-Fibonomial polynomial $\binom{n}{k}_X^F \in R[X]$ is a regular
element over any semiring `R` with additive cancellation (in particular, over $\mathbb{N}$ and over
any ring). -/
theorem isRegular_polyQFibonomial (R : Type*) [Semiring R] [IsCancelAdd R] {n k : ℕ}
    (h : k ≤ n) :
    IsRegular (polyQFibonomial R n k) :=
  monic_isRegular_of_isCancelAdd (monic_polyQFibonomial R h)

/-- Over a nontrivial semiring `R`, the universal $q$-Fibonomial polynomial
$\binom{m + n}{n}_X^F \in R[X]$ has exact degree $F_{m + n + 2} + 1 - F_{m + 2} - F_{n + 2}$. -/
theorem natDegree_polyQFibonomial (R : Type*) [Semiring R] [Nontrivial R] (m n : ℕ) :
    (polyQFibonomial R (m + n) n).natDegree =
      Nat.fib (m + n + 2) + 1 - Nat.fib (m + 2) - Nat.fib (n + 2) := by
  have hdegZ : (polyQFibonomial ℤ (m + n) n).natDegree =
      Nat.fib (m + n + 2) + 1 - Nat.fib (m + 2) - Nat.fib (n + 2) := by
    have hprod : polyQFibonomial ℤ (m + n) n * (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) =
        polyQFibFactorial ℤ (m + n) := by
      simpa [polyQFibonomial_def, polyQFibFactorial_def, Nat.add_sub_cancel] using
        qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) (Nat.le_add_left n m)
    have hdeg := congrArg Polynomial.natDegree hprod
    rw [(monic_polyQFibonomial ℤ (Nat.le_add_left n m)).natDegree_mul
        ((monic_polyQFibFactorial ℤ n).mul (monic_polyQFibFactorial ℤ m)),
      (monic_polyQFibFactorial ℤ n).natDegree_mul (monic_polyQFibFactorial ℤ m),
      natDegree_polyQFibFactorial, natDegree_polyQFibFactorial,
      natDegree_polyQFibFactorial] at hdeg
    have hm := succ_le_fib_add_two m
    have hn := succ_le_fib_add_two n
    have hmn := succ_le_fib_add_two (m + n)
    omega
  have hdegN : (polyQFibonomial ℕ (m + n) n).natDegree =
      Nat.fib (m + n + 2) + 1 - Nat.fib (m + 2) - Nat.fib (n + 2) := by
    rw [← hdegZ, ← map_polyQFibonomial (Nat.castRingHom ℤ) (m + n) n,
      (monic_polyQFibonomial_nat (Nat.le_add_left n m)).natDegree_map (Nat.castRingHom ℤ)]
  rw [polyQFibonomial_eq_map_nat,
    (monic_polyQFibonomial_nat (Nat.le_add_left n m)).natDegree_map (Nat.castRingHom R), hdegN]

/-- For $k \le n$, the constant term of $\binom{n}{k}_X^F \in R[X]$ equals $1$ over any
semiring `R`. -/
theorem coeff_zero_polyQFibonomial (R : Type*) [Semiring R] {n k : ℕ} (h : k ≤ n) :
    (polyQFibonomial R n k).coeff 0 = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ h
      have hpos1 : 0 < Nat.fib (n - k + 1) := Nat.fib_pos.mpr (Nat.succ_pos (n - k))
      have hpos2 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
      have hq0 : (qInt ((Polynomial.X : R[X]) ^ Nat.fib (k + 1)) (Nat.fib (n - k + 1))).coeff 0 =
          1 := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos1.ne'
        rw [hr, qInt_succ', Polynomial.coeff_add, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)),
          Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, ite_eq_right hpos2.ne'.symm,
          zero_mul, add_zero]
      have hx0 : ((Polynomial.X : R[X]) ^ (Nat.fib (n - k + 1) * Nat.fib (k + 1))).coeff 0 =
          0 := by
        rw [Polynomial.coeff_X_pow, ite_eq_right (Nat.mul_pos hpos1 hpos2).ne'.symm]
      rw [polyQFibonomial_succ_succ, ite_eq_left hk, Polynomial.coeff_add,
        Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
        hq0, ih hk, hx0, zero_mul, zero_mul, one_mul, add_zero]

/-- Every coefficient of $\binom{n}{k}_X^F \in R[X]$ is nonnegative over any ordered
semiring `R`. -/
theorem coeff_nonneg_polyQFibonomial (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n k i : ℕ) :
    0 ≤ (polyQFibonomial R n k).coeff i := by
  rw [polyQFibonomial_eq_map_nat, Polynomial.coeff_map]
  simp

/-- Over any semiring `R`, the universal $q$-Fibonomial polynomial
$\binom{m + n}{n}_X^F \in R[X]$ is palindromic at formal degree
$F_{m + n + 2} + 1 - F_{m + 2} - F_{n + 2}$. -/
theorem isPalindromicAt_polyQFibonomial (R : Type*) [Semiring R] (m n : ℕ) :
    PaperLib.Polynomial.IsPalindromicAt
      (Nat.fib (m + n + 2) + 1 - Nat.fib (m + 2) - Nat.fib (n + 2))
      (polyQFibonomial R (m + n) n) := by
  let d : ℕ := Nat.fib (m + n + 2) + 1 - Nat.fib (m + 2) - Nat.fib (n + 2)
  have hd_nat : (polyQFibonomial ℕ (m + n) n).natDegree = d := natDegree_polyQFibonomial ℕ m n
  have hZ : PaperLib.Polynomial.IsPalindromicAt d (polyQFibonomial ℤ (m + n) n) := by
    let dn : ℕ := Nat.fib (n + 2) - 1 - n
    let dm : ℕ := Nat.fib (m + 2) - 1 - m
    let dmn : ℕ := Nat.fib (m + n + 2) - 1 - (m + n)
    have hd_Z : (polyQFibonomial ℤ (m + n) n).natDegree = d := natDegree_polyQFibonomial ℤ m n
    have hprod : polyQFibonomial ℤ (m + n) n *
          (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) = polyQFibFactorial ℤ (m + n) := by
      simpa [polyQFibonomial_def, polyQFibFactorial_def, Nat.add_sub_cancel] using
        qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) (Nat.le_add_left n m)
    have hq_pal :
        PaperLib.Polynomial.IsPalindromicAt (dn + dm)
          (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) :=
      (isPalindromicAt_polyQFibFactorial ℤ n).mul (isPalindromicAt_polyQFibFactorial ℤ m)
    have hdeg_sum : d + (dn + dm) = dmn := by
      have hdeg := congrArg Polynomial.natDegree hprod
      rw [(monic_polyQFibonomial ℤ (Nat.le_add_left n m)).natDegree_mul
          ((monic_polyQFibFactorial ℤ n).mul (monic_polyQFibFactorial ℤ m)),
        (monic_polyQFibFactorial ℤ n).natDegree_mul (monic_polyQFibFactorial ℤ m),
        hd_Z, natDegree_polyQFibFactorial, natDegree_polyQFibFactorial,
        natDegree_polyQFibFactorial] at hdeg
      exact hdeg
    have hreg := (isRegular_polyQFibFactorial ℤ n).mul (isRegular_polyQFibFactorial ℤ m)
    refine PaperLib.Polynomial.isPalindromicAt_iff.mpr ⟨hd_Z.le, hreg.right ?_⟩
    calc
      (polyQFibonomial ℤ (m + n) n).reflect d * (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m)
        = (polyQFibonomial ℤ (m + n) n).reflect d *
            (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m).reflect (dn + dm) := by
            rw [hq_pal.reflect_eq]
      _ = (polyQFibonomial ℤ (m + n) n *
            (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m)).reflect (d + (dn + dm)) :=
          (Polynomial.reflect_mul _ _ hd_Z.le hq_pal.natDegree_le).symm
      _ = polyQFibonomial ℤ (m + n) n * (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) := by
          rw [hprod, hdeg_sum, (isPalindromicAt_polyQFibFactorial ℤ (m + n)).reflect_eq]
  have hN : PaperLib.Polynomial.IsPalindromicAt d (polyQFibonomial ℕ (m + n) n) := by
    refine PaperLib.Polynomial.isPalindromicAt_iff.mpr
      ⟨hd_nat.le, Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_⟩
    rw [← Polynomial.reflect_map, map_polyQFibonomial, hZ.reflect_eq]
  rw [polyQFibonomial_eq_map_nat]
  exact hN.map (Nat.castRingHom R)

/-- Over any semiring `R`, the universal $q$-Fibonomial polynomial
$\binom{m + n}{n}_X^F \in R[X]$ is palindromic at its own `natDegree`. -/
theorem isPalindromicAt_natDegree_polyQFibonomial (R : Type*) [Semiring R] (m n : ℕ) :
    PaperLib.Polynomial.IsPalindromicAt
      (polyQFibonomial R (m + n) n).natDegree (polyQFibonomial R (m + n) n) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (polyQFibonomial R (m + n) n) 0]
    exact PaperLib.Polynomial.IsPalindromicAt.zero _
  · rw [natDegree_polyQFibonomial]
    exact isPalindromicAt_polyQFibonomial R m n

end PolyQFibonomialProperties

section Conjecture
open scoped _root_.Polynomial

/-- **Bergeron–Ceballos–Küstner Unimodality Conjecture** (2020, Conjecture 2.5): for every
$m, n \in \mathbb{N}$, the coefficient sequence of the $q$-Fibonomial polynomial
$\binom{m + n}{n}_X^F \in \mathbb{Z}[X]$ is unimodal.

Reference: N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial
numbers*, SIGMA 16 (2020), 076, Conjecture 2.5. -/
def QFibonomialUnimodalConjecture : Prop :=
  ∀ m n : ℕ,
    IsUnimodalFin
      (fun i : Fin ((polyQFibonomial ℤ (m + n) n).natDegree + 1) ↦
        (polyQFibonomial ℤ (m + n) n).coeff i)

/-- Definitional equality for `PaperLib.QFibonomial.QFibonomialUnimodalConjecture`. -/
lemma qFibonomialUnimodalConjecture_def :
    QFibonomialUnimodalConjecture = ∀ m n : ℕ, IsUnimodalFin
      (fun i : Fin ((polyQFibonomial ℤ (m + n) n).natDegree + 1) ↦
        (polyQFibonomial ℤ (m + n) n).coeff i) := by rfl

/-- Unfolding equivalence for `PaperLib.QFibonomial.QFibonomialUnimodalConjecture`. -/
lemma qFibonomialUnimodalConjecture_iff :
    QFibonomialUnimodalConjecture ↔ ∀ m n : ℕ, IsUnimodalFin
      (fun i : Fin ((polyQFibonomial ℤ (m + n) n).natDegree + 1) ↦
        (polyQFibonomial ℤ (m + n) n).coeff i) := by exact Iff.rfl

end Conjecture

section ConcreteWitnesses
open scoped _root_.Polynomial

/-- Concrete evaluation witness: $\binom{4}{2}_X^F = 1 + 2 X + 2 X^2 + X^3 \in \mathbb{Z}[X]$. -/
theorem polyQFibonomial_four_two :
    polyQFibonomial ℤ 4 2 = 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have h32 : polyQFibonomial ℤ 3 2 = 1 + Polynomial.X := by
    rw [polyQFibonomial_succ_succ, ite_eq_left (by decide),
      show (2 : ℕ) - 1 + 1 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
      polyQFibonomial_one_right, polyQFibonomial_self, Nat.fib_two, Nat.fib_one, pow_one,
      qInt_one_right, polyQInt_def, qInt_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  rw [polyQFibonomial_succ_succ, ite_eq_left (by decide),
    show (3 : ℕ) - 1 + 1 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
    polyQFibonomial_one_right, h32, Nat.fib_two, Nat.fib_one,
    show Nat.fib 3 = 2 by decide, pow_one, qInt_one_right, polyQInt_def, qInt_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

/-- Positive Lefschetz witness: $\binom{4}{2}_X^F \in \mathbb{Z}[X]$ is Lefschetz at degree $3$. -/
theorem isLefschetzAt_polyQFibonomial_four_two :
    PaperLib.Polynomial.IsLefschetzAt 3 (polyQFibonomial ℤ 4 2) := by
  have h2 := isLefschetzAt_polyQInt ℤ 2
  have h3 := isLefschetzAt_polyQInt ℤ 3
  have hmul := h2.mul h3
  have heq : polyQInt ℤ 2 * polyQInt ℤ 3 = polyQFibonomial ℤ 4 2 := by
    rw [polyQInt_def, polyQInt_def, qInt_def, qInt_def, polyQFibonomial_four_two]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  simpa [heq] using hmul

/-- Concrete vanishing witness: $\binom{2}{3}_X^F = 0 \in \mathbb{Z}[X]$. -/
theorem polyQFibonomial_two_three : polyQFibonomial ℤ 2 3 = 0 :=
  polyQFibonomial_eq_zero_of_lt ℤ (by decide)

/-- Negative monicity witness: $\binom{2}{3}_X^F \in \mathbb{Z}[X]$ is not monic. -/
theorem not_monic_polyQFibonomial_two_three : ¬ (polyQFibonomial ℤ 2 3).Monic := by
  rw [polyQFibonomial_two_three]
  exact Polynomial.not_monic_zero

end ConcreteWitnesses

end PaperLib.QFibonomial
