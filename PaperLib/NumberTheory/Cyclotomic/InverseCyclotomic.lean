module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Inverse Cyclotomic Polynomials and Explicit Cyclotomic Bézout Identities

This module develops two complementary chapters in the algebraic arithmetic of cyclotomic
polynomials under standard Lean axioms:

1. **Moree's inverse cyclotomic polynomials** (`Polynomial.inverseCyclotomic`, Moree 2009): for
   $n \in \mathbb{N}$ and a commutative ring $R$, the polynomial
   $\Psi_n(X) = \prod_{d \mid n,\, d < n} \Phi_d(X)$ is the product over proper divisors of $n$.
   For $n > 0$ it satisfies $\Psi_n(X)\,\Phi_n(X) = X^n - 1$, is monic of degree $n - \varphi(n)$,
   and over any integral domain $R$ its roots are the non-primitive $n$-th roots of unity in $R$.
2. **Pairwise coprimality and Dresden's explicit Bézout polynomials** (Dresden 2012): over any
   characteristic-zero field $K$ (and any field in which $m$ and $n$ are invertible), $\Phi_m(X)$
   and $\Phi_n(X)$ are coprime whenever $m \ne n$. Refining abstract coprimality,
   `Polynomial.dresdenDivLeft`, `Polynomial.dresdenDivRight`, `Polynomial.dresdenNondivLeft`, and
   `Polynomial.dresdenNondivRight` give explicit quotient polynomials satisfying
   $\Phi_m A + \Phi_n B = 1$ in both the divisible regime $m \mid n$ ($0 < m < n$, over
   characteristic-zero fields via $\Phi_{n/m}(1) \ne 0$) and the non-divisible regime $m \nmid n$,
   $n \nmid m$ (over arbitrary commutative rings including $\mathbb{Z}$), together with degree
   formulas and a counterexample showing that $-X^d$ in the non-divisible numerator cannot be
   replaced by $(-X)^d$ when $d = \gcd(m, n)$ is even.

## Main declarations

- **Inverse cyclotomic polynomials**: `Polynomial.inverseCyclotomic`,
  `Polynomial.inverseCyclotomic_mul_cyclotomic`, `Polynomial.inverseCyclotomic_prime_pow_succ`,
  `Polynomial.inverseCyclotomic_eq_X_pow_sub_one_div`, `Polynomial.monic_inverseCyclotomic`,
  `Polynomial.natDegree_inverseCyclotomic`, `Polynomial.isCoprime_cyclotomic_inverseCyclotomic`,
  `Polynomial.separable_inverseCyclotomic`, `Polynomial.eval_inverseCyclotomic_eq_zero_iff`,
  `Polynomial.eval_inverseCyclotomic_ne_zero_of_isPrimitiveRoot`.
- **Pairwise cyclotomic coprimality**: `Polynomial.isCoprime_cyclotomic_of_neZero`,
  `Polynomial.isCoprime_cyclotomic`, `Polynomial.isCoprime_cyclotomic_pow`.
- **Evaluations at $1$ and expansion divisibilities**: `Polynomial.eval_one_cyclotomic_eq_ite`,
  `Polynomial.eval_one_cyclotomic_of_ne_one`, `Polynomial.eval_one_cyclotomic_ne_zero`,
  `Polynomial.eval_one_cyclotomic_div_ne_zero`,
  `Polynomial.X_pow_sub_one_dvd_expand_sub_eval_one`,
  `Polynomial.cyclotomic_dvd_expand_sub_eval_one`,
  `Polynomial.cyclotomic_mul_dvd_expand_cyclotomic`,
  `Polynomial.cyclotomic_dvd_expand_cyclotomic_div`.
- **Dresden's explicit Bézout polynomials and sharpness**: `Polynomial.dresdenDivLeft`,
  `Polynomial.dresdenDivRight`, `Polynomial.mul_dresdenDivLeft_add_mul_dresdenDivRight`,
  `Polynomial.natDegree_dresdenDivLeft`, `Polynomial.natDegree_dresdenDivRight`,
  `Polynomial.exists_pos_gcd_add_mul_eq_mul`, `Polynomial.dresdenNondivLeft`,
  `Polynomial.dresdenNondivRight`,
  `Polynomial.mul_dresdenNondivLeft_add_mul_dresdenNondivRight_of_not_dvd`,
  `Polynomial.mul_dresdenNondivLeft_add_mul_dresdenNondivRight`,
  `Polynomial.cyclotomic_four_six_neg_X_pow_bezout_ne_one`.
-/

public section

namespace Polynomial

/-! ### Internal monic-division and divisor helpers -/

private lemma mul_divByMonic_of_dvd {R : Type*} [CommRing R] {q p : R[X]}
    (hq : q.Monic) (hdvd : q ∣ p) : q * (p /ₘ q) = p := by
  simpa [(modByMonic_eq_zero_iff_dvd hq).mpr hdvd] using modByMonic_add_div p q

private lemma eq_of_monic_mul_eq {R : Type*} [CommRing R] {q p₁ p₂ : R[X]}
    (hq : q.Monic) (h : q * p₁ = q * p₂) : p₁ = p₂ := by
  have hdiv := congr_arg (· /ₘ q) h
  rwa [mul_divByMonic_cancel_left p₁ hq, mul_divByMonic_cancel_left p₂ hq] at hdiv

private lemma monic_X_pow_sub_one_mul_cyclotomic {R : Type*} [CommRing R] {d : ℕ}
    (hd : 0 < d) (m : ℕ) : ((X ^ d - 1 : R[X]) * cyclotomic m R).Monic :=
  (monic_X_pow_sub_one hd.ne').mul (cyclotomic.monic m R)

private lemma cyclotomic_four (R : Type*) [CommRing R] : cyclotomic 4 R = X ^ 2 + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using
    cyclotomic_prime_pow_eq_geom_sum (R := R) (n := 1) Nat.prime_two

private lemma properDivisors_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1)).properDivisors = (p ^ k).divisors := by
  ext d; rw [Nat.mem_properDivisors, Nat.mem_divisors]
  refine ⟨fun ⟨hdvd, hlt⟩ ↦ ⟨?_, pow_ne_zero k hp.ne_zero⟩, fun ⟨hdvd, _⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hik : i ≤ k := by
      by_contra! hgt; exact hlt.ne (by rw [show i = k + 1 by omega])
    exact pow_dvd_pow p hik
  · exact ⟨hdvd.trans (pow_dvd_pow p (Nat.le_succ k)),
      (Nat.le_of_dvd (pow_pos hp.pos k) hdvd).trans_lt
        (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))⟩

/-! ### Moree's inverse cyclotomic polynomials -/

/-- Moree's $n$-th inverse cyclotomic polynomial
$\Psi_n(X) = \prod_{d \mid n,\, d < n} \Phi_d(X)$ over a commutative ring $R$. -/
noncomputable def inverseCyclotomic (n : ℕ) (R : Type*) [CommRing R] : R[X] :=
  ∏ d ∈ n.properDivisors, cyclotomic d R

/-- Definitional unfolding of `Polynomial.inverseCyclotomic` over `n.properDivisors`. -/
theorem inverseCyclotomic_def (n : ℕ) (R : Type*) [CommRing R] :
    inverseCyclotomic n R = ∏ d ∈ n.properDivisors, cyclotomic d R := by rfl

/-- At $n = 0$, the inverse cyclotomic polynomial equals $1$. -/
@[simp, grind =] theorem inverseCyclotomic_zero (R : Type*) [CommRing R] :
    inverseCyclotomic 0 R = 1 := by simp [inverseCyclotomic_def]

/-- At $n = 1$, the inverse cyclotomic polynomial equals $1$. -/
@[simp, grind =] theorem inverseCyclotomic_one (R : Type*) [CommRing R] :
    inverseCyclotomic 1 R = 1 := by simp [inverseCyclotomic_def]

/-- For a prime $p$, the inverse cyclotomic polynomial is $\Psi_p(X) = X - 1$. -/
theorem inverseCyclotomic_of_prime {p : ℕ} (hp : p.Prime) (R : Type*) [CommRing R] :
    inverseCyclotomic p R = X - 1 := by
  rw [inverseCyclotomic_def, hp.properDivisors, Finset.prod_singleton, cyclotomic_one]

/-- Typeclass-indexed `simp` form of $\Psi_p(X) = X - 1$ for a prime $p$. -/
@[simp, grind =] theorem inverseCyclotomic_prime (p : ℕ) (R : Type*) [CommRing R]
    [hp : Fact p.Prime] : inverseCyclotomic p R = X - 1 :=
  inverseCyclotomic_of_prime hp.out R

/-- At $n = 2$, $\Psi_2(X) = X - 1$. -/
theorem inverseCyclotomic_two (R : Type*) [CommRing R] : inverseCyclotomic 2 R = X - 1 :=
  inverseCyclotomic_of_prime Nat.prime_two R

/-- At $n = 3$, $\Psi_3(X) = X - 1$. -/
theorem inverseCyclotomic_three (R : Type*) [CommRing R] : inverseCyclotomic 3 R = X - 1 :=
  inverseCyclotomic_of_prime Nat.prime_three R

/-- For any prime $p$ and $k \in \mathbb{N}$, $\Psi_{p^{k+1}}(X) = X^{p^k} - 1$. -/
theorem inverseCyclotomic_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ)
    (R : Type*) [CommRing R] : inverseCyclotomic (p ^ (k + 1)) R = X ^ (p ^ k) - 1 := by
  rw [inverseCyclotomic_def, properDivisors_prime_pow_succ hp k,
    prod_cyclotomic_eq_X_pow_sub_one (pow_pos hp.pos k) R]

/-- Ring homomorphisms commute with `Polynomial.inverseCyclotomic`. -/
@[simp, grind =] theorem map_inverseCyclotomic (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : map f (inverseCyclotomic n R) = inverseCyclotomic n S := by
  rw [inverseCyclotomic_def, inverseCyclotomic_def, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun d _ ↦ map_cyclotomic d f

/-- Mapping $\Psi_n \in \mathbb{Z}[X]$ along `Int.castRingHom R` recovers $\Psi_n$ over $R$. -/
theorem map_int_inverseCyclotomic (n : ℕ) (R : Type*) [CommRing R] :
    map (Int.castRingHom R) (inverseCyclotomic n ℤ) = inverseCyclotomic n R :=
  map_inverseCyclotomic n (Int.castRingHom R)

/-- Complementary factorization $\Psi_n(X)\,\Phi_n(X) = X^n - 1$ for $n > 0$. -/
theorem inverseCyclotomic_mul_cyclotomic {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    inverseCyclotomic n R * cyclotomic n R = X ^ n - 1 := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hn R, ← Nat.cons_self_properDivisors hn.ne',
    Finset.prod_cons, mul_comm, inverseCyclotomic_def]

/-- Commuted complementary factorization $\Phi_n(X)\,\Psi_n(X) = X^n - 1$ for $n > 0$. -/
theorem cyclotomic_mul_inverseCyclotomic {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    cyclotomic n R * inverseCyclotomic n R = X ^ n - 1 := by
  rw [mul_comm, inverseCyclotomic_mul_cyclotomic hn R]

/-- Every inverse cyclotomic polynomial $\Psi_n(X)$ divides $X^n - 1$. -/
theorem inverseCyclotomic_dvd_X_pow_sub_one (n : ℕ) (R : Type*) [CommRing R] :
    inverseCyclotomic n R ∣ X ^ n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact ⟨cyclotomic n R, (inverseCyclotomic_mul_cyclotomic (Nat.pos_of_ne_zero hn) R).symm⟩

/-- For any proper divisor $d$ of $n$, $\Phi_d(X)$ divides $\Psi_n(X)$. -/
theorem cyclotomic_dvd_inverseCyclotomic {d n : ℕ} (hd : d ∈ n.properDivisors)
    (R : Type*) [CommRing R] : cyclotomic d R ∣ inverseCyclotomic n R := by
  rw [inverseCyclotomic_def]; exact Finset.dvd_prod_of_mem _ hd

/-- If $m \mid n$ and $m \ne n$ with $n > 0$, then $X^m - 1$ divides $\Psi_n(X)$. -/
theorem X_pow_sub_one_dvd_inverseCyclotomic {n m : ℕ} (hn : 0 < n) (hm : m ∣ n) (hmn : m ≠ n)
    (R : Type*) [CommRing R] : X ^ m - 1 ∣ inverseCyclotomic n R := by
  rw [inverseCyclotomic_def]; exact X_pow_sub_one_dvd_prod_cyclotomic R hn hm hmn

/-- Every inverse cyclotomic polynomial is monic. -/
theorem monic_inverseCyclotomic (n : ℕ) (R : Type*) [CommRing R] :
    (inverseCyclotomic n R).Monic := by
  rw [inverseCyclotomic_def]; exact monic_prod_of_monic _ _ fun d _ ↦ cyclotomic.monic d R

/-- Over a nontrivial commutative ring, $\Psi_n(X) \ne 0$. -/
theorem inverseCyclotomic_ne_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    inverseCyclotomic n R ≠ 0 := (monic_inverseCyclotomic n R).ne_zero

/-- Quotient representation $\Psi_n(X) = (X^n - 1) /_{\mathrm{m}} \Phi_n(X)$ for $n > 0$. -/
theorem inverseCyclotomic_eq_X_pow_sub_one_div {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    inverseCyclotomic n R = (X ^ n - 1) /ₘ cyclotomic n R := by
  rw [← cyclotomic_mul_inverseCyclotomic hn R,
    mul_divByMonic_cancel_left _ (cyclotomic.monic n R)]

/-- Quotient representation $\Phi_n(X) = (X^n - 1) /_{\mathrm{m}} \Psi_n(X)$ for $n > 0$. -/
theorem cyclotomic_eq_X_pow_sub_one_div_inverseCyclotomic {n : ℕ} (hn : 0 < n)
    (R : Type*) [CommRing R] : cyclotomic n R = (X ^ n - 1) /ₘ inverseCyclotomic n R := by
  rw [← inverseCyclotomic_mul_cyclotomic hn R,
    mul_divByMonic_cancel_left _ (monic_inverseCyclotomic n R)]

/-- Over a nontrivial commutative ring, $\deg(\Psi_n) = n - \varphi(n)$ for $n > 0$. -/
@[simp, grind =] theorem natDegree_inverseCyclotomic {n : ℕ} (hn : 0 < n)
    (R : Type*) [CommRing R] [Nontrivial R] :
    (inverseCyclotomic n R).natDegree = n - n.totient := by
  rw [inverseCyclotomic_eq_X_pow_sub_one_div hn R, natDegree_divByMonic _ (cyclotomic.monic n R),
    show (X ^ n - 1 : R[X]) = X ^ n - C 1 by simp, natDegree_X_pow_sub_C, natDegree_cyclotomic]

/-- Degree of $\Psi_n(X)$ in `WithBot ℕ` over a nontrivial commutative ring for $n > 0$. -/
theorem degree_inverseCyclotomic {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] [Nontrivial R] :
    (inverseCyclotomic n R).degree = ((n - n.totient : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (inverseCyclotomic_ne_zero n R), natDegree_inverseCyclotomic hn R]

/-- For $n > 1$, $\Psi_n(1) = 0$ since $\Phi_1(X) = X - 1$ divides $\Psi_n(X)$. -/
@[simp, grind =] theorem eval_one_inverseCyclotomic_of_one_lt {n : ℕ} (hn : 1 < n)
    (R : Type*) [CommRing R] : (inverseCyclotomic n R).eval 1 = 0 := by
  have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩
  obtain ⟨q, hq⟩ := cyclotomic_dvd_inverseCyclotomic h1 R
  rw [hq, eval_mul, cyclotomic_one, eval_sub, eval_X, eval_one, sub_self, zero_mul]

/-- At $n = 6$, Moree's inverse cyclotomic polynomial is $\Psi_6(X) = X^4 + X^3 - X - 1$. -/
theorem inverseCyclotomic_six (R : Type*) [CommRing R] :
    inverseCyclotomic 6 R = X ^ 4 + X ^ 3 - X - 1 := by
  apply eq_of_monic_mul_eq (cyclotomic.monic 6 R)
  rw [cyclotomic_mul_inverseCyclotomic (by decide : 0 < 6) R, cyclotomic_six R]; ring

/-! ### Coprimality, separability, and root characterization of `inverseCyclotomic` -/

/-- When $n$ is invertible in $R$, $\Phi_n(X)$ and $\Psi_n(X)$ are coprime in $R[X]$. -/
theorem isCoprime_cyclotomic_inverseCyclotomic {R : Type*} [CommRing R] {n : ℕ}
    (hn : IsUnit (n : R)) : IsCoprime (cyclotomic n R) (inverseCyclotomic n R) := by
  rw [inverseCyclotomic_def]; exact isCoprime_cyclotomic_prod_properDivisors hn

/-- Symmetric form: when $n$ is invertible in $R$, $\Psi_n(X)$ and $\Phi_n(X)$ are coprime. -/
theorem isCoprime_inverseCyclotomic_cyclotomic {R : Type*} [CommRing R] {n : ℕ}
    (hn : IsUnit (n : R)) : IsCoprime (inverseCyclotomic n R) (cyclotomic n R) :=
  (isCoprime_cyclotomic_inverseCyclotomic hn).symm

/-- Over a field $K$ in which $(n : K) \ne 0$, $\Psi_n(X)$ is separable. -/
theorem separable_inverseCyclotomic (n : ℕ) (K : Type*) [Field K] [NeZero (n : K)] :
    (inverseCyclotomic n K).Separable := by
  have hsep : (X ^ n - C (1 : K)).Separable :=
    separable_X_pow_sub_C (1 : K) (NeZero.ne (n : K)) one_ne_zero
  rw [C_1] at hsep
  exact hsep.of_dvd (inverseCyclotomic_dvd_X_pow_sub_one n K)

/-- Over an integral domain $R$, every non-primitive $n$-th root of unity ($n > 0$) is a root of
$\Psi_n(X)$. -/
theorem eval_inverseCyclotomic_eq_zero_of_pow_eq_one {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0 < n) {ζ : R} (hpow : ζ ^ n = 1) (hnprim : ¬ IsPrimitiveRoot ζ n) :
    (inverseCyclotomic n R).eval ζ = 0 := by
  have hd_pos : 0 < orderOf ζ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hd_dvd : orderOf ζ ∣ n := orderOf_dvd_of_pow_eq_one hpow
  have hprim_d : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hd_ne : orderOf ζ ≠ n := fun heq ↦ hnprim (heq ▸ hprim_d)
  have hd_mem : orderOf ζ ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hd_dvd, lt_of_le_of_ne (Nat.le_of_dvd hn hd_dvd) hd_ne⟩
  have hroot : (cyclotomic (orderOf ζ) R).eval ζ = 0 := hprim_d.isRoot_cyclotomic hd_pos
  obtain ⟨q, hq⟩ := cyclotomic_dvd_inverseCyclotomic hd_mem R
  rw [hq, eval_mul, hroot, zero_mul]

/-- Exact root characterization of Moree's inverse cyclotomic polynomial over any integral domain:
for $n > 0$, $\Psi_n(\zeta) = 0$ if and only if $\zeta^n = 1$ and $\zeta$ is not a primitive
$n$-th root of unity. -/
theorem eval_inverseCyclotomic_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0 < n) {ζ : R} :
    (inverseCyclotomic n R).eval ζ = 0 ↔ ζ ^ n = 1 ∧ ¬ IsPrimitiveRoot ζ n := by
  refine ⟨fun heval ↦ ?_, fun ⟨hpow, hnprim⟩ ↦
    eval_inverseCyclotomic_eq_zero_of_pow_eq_one hn hpow hnprim⟩
  have hprod := congr_arg (eval ζ) (inverseCyclotomic_mul_cyclotomic hn R)
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, heval, zero_mul] at hprod
  refine ⟨sub_eq_zero.mp hprod.symm, fun hprim ↦ ?_⟩
  rw [inverseCyclotomic_def, eval_prod, Finset.prod_eq_zero_iff] at heval
  obtain ⟨d, hd_mem, hd_eval⟩ := heval
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_mem
  obtain ⟨q, hq⟩ := cyclotomic.dvd_X_pow_sub_one d R
  have hd_pow_sub := congr_arg (eval ζ) hq
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, hd_eval, zero_mul] at hd_pow_sub
  exact hd_lt.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd_dvd hn)
    (hprim.dvd_of_pow_eq_one d (sub_eq_zero.mp hd_pow_sub)))

/-- `Polynomial.IsRoot` formulation of the root characterization of $\Psi_n(X)$ ($n > 0$). -/
theorem isRoot_inverseCyclotomic_iff {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0 < n) {ζ : R} :
    (inverseCyclotomic n R).IsRoot ζ ↔ ζ ^ n = 1 ∧ ¬ IsPrimitiveRoot ζ n :=
  eval_inverseCyclotomic_eq_zero_iff hn

/-- Over any integral domain, no primitive $n$-th root of unity is a root of $\Psi_n(X)$. -/
theorem eval_inverseCyclotomic_ne_zero_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n) : (inverseCyclotomic n R).eval ζ ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact fun heval ↦ ((eval_inverseCyclotomic_eq_zero_iff (Nat.pos_of_ne_zero hn)).mp heval).2 hζ

/-! ### Pairwise coprimality of cyclotomic polynomials -/

/-- Over any field $K$ in which $(m : K) \ne 0$ and $(n : K) \ne 0$, distinct cyclotomic
polynomials $\Phi_m(X)$ and $\Phi_n(X)$ ($m \ne n$) are coprime. -/
theorem isCoprime_cyclotomic_of_neZero {K : Type*} [Field K] {m n : ℕ}
    [NeZero (m : K)] [NeZero (n : K)] (hmn : m ≠ n) :
    IsCoprime (cyclotomic m K) (cyclotomic n K) := by
  have hmK : (m : K) ≠ 0 := NeZero.ne (m : K)
  have hnK : (n : K) ≠ 0 := NeZero.ne (n : K)
  have hm0 : m ≠ 0 := by rintro rfl; exact hmK Nat.cast_zero
  have hn0 : n ≠ 0 := by rintro rfl; exact hnK Nat.cast_zero
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  have hsub : ({m, n} : Finset ℕ) ⊆ (m * n).divisors := fun d hd ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hdm | hdn
    · rw [hdm]; exact Nat.mem_divisors.mpr ⟨dvd_mul_right m n, hmn0⟩
    · rw [hdn]; exact Nat.mem_divisors.mpr ⟨dvd_mul_left n m, hmn0⟩
  have hdvd : cyclotomic m K * cyclotomic n K ∣ X ^ (m * n) - 1 := by
    rw [← Finset.prod_pair (f := fun d ↦ cyclotomic d K) hmn,
      ← prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero hmn0) K]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hmnK : ((m * n : ℕ) : K) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hmK hnK
  have hsep : (X ^ (m * n) - C (1 : K)).Separable :=
    separable_X_pow_sub_C (1 : K) hmnK one_ne_zero
  rw [C_1] at hsep
  exact (hsep.of_dvd hdvd).isCoprime

/-- Over any characteristic-zero field $K$, distinct cyclotomic polynomials $\Phi_m(X)$ and
$\Phi_n(X)$ ($m \ne n$) are coprime. -/
theorem isCoprime_cyclotomic {K : Type*} [Field K] [CharZero K] {m n : ℕ} (hmn : m ≠ n) :
    IsCoprime (cyclotomic m K) (cyclotomic n K) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [isCoprime_one_left]
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [isCoprime_one_right]
    · have : NeZero (m : K) := ⟨Nat.cast_ne_zero.mpr hm0⟩
      have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr hn0⟩
      exact isCoprime_cyclotomic_of_neZero hmn

/-- Over any characteristic-zero field $K$, arbitrary powers $\Phi_m(X)^a$ and $\Phi_n(X)^b$ of
distinct cyclotomic polynomials ($m \ne n$) are coprime. -/
theorem isCoprime_cyclotomic_pow {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (hmn : m ≠ n) (a b : ℕ) : IsCoprime (cyclotomic m K ^ a) (cyclotomic n K ^ b) :=
  (isCoprime_cyclotomic hmn).pow

/-! ### Cyclotomic evaluations at $1$ and polynomial expansion divisibilities -/

/-- Exact evaluation formula for $\Phi_k(1)$ over any commutative ring $R$:
$\Phi_1(1) = 0$, $\Phi_{p^r}(1) = p$ for every prime power $k = p^r$ ($r \ge 1$, where
$p = \mathrm{minFac}(k)$), and $\Phi_k(1) = 1$ otherwise. -/
theorem eval_one_cyclotomic_eq_ite {R : Type*} [CommRing R] (k : ℕ) :
    (cyclotomic k R).eval 1 =
      if k = 1 then 0 else if IsPrimePow k then (k.minFac : R) else 1 := by
  split_ifs with hk1 hpp
  · subst hk1; simp
  · obtain ⟨r, _, hr_pos, hk_eq⟩ := (isPrimePow_nat_iff_bounded_log_minFac k).mp hpp
    have : Fact k.minFac.Prime := ⟨Nat.minFac_prime hk1⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
    conv_lhs => rw [hk_eq]
    exact eval_one_cyclotomic_prime_pow m
  · refine eval_one_cyclotomic_not_prime_pow fun {p} hp r hpr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [pow_zero] at hpr; exact hk1 hpr.symm
    · exact hpp ((isPrimePow_nat_iff k).mpr ⟨p, r, hp, Nat.pos_of_ne_zero hr0, hpr⟩)

/-- For $k \ne 1$, $\Phi_k(1)$ equals $\mathrm{minFac}(k)$ when $k$ is a prime power and $1$
otherwise. -/
theorem eval_one_cyclotomic_of_ne_one {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 1) :
    (cyclotomic k R).eval 1 = if IsPrimePow k then (k.minFac : R) else 1 := by
  rw [eval_one_cyclotomic_eq_ite, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

/-- Over any characteristic-zero commutative ring $R$, $\Phi_k(1) \ne 0$ for every $k \ne 1$. -/
theorem eval_one_cyclotomic_ne_zero {R : Type*} [CommRing R] [CharZero R] {k : ℕ} (hk : k ≠ 1) :
    (cyclotomic k R).eval 1 ≠ 0 := by
  rw [eval_one_cyclotomic_of_ne_one hk]
  split_ifs with hpp
  · exact Nat.cast_ne_zero.mpr (Nat.minFac_prime hk).ne_zero
  · exact one_ne_zero

/-- If $0 < m$, $m < n$, and $m \mid n$, then $\Phi_{n/m}(1) \ne 0$ over any characteristic-zero
commutative ring $R$. -/
theorem eval_one_cyclotomic_div_ne_zero {R : Type*} [CommRing R] [CharZero R] {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (hdvd : m ∣ n) : (cyclotomic (n / m) R).eval 1 ≠ 0 := by
  refine eval_one_cyclotomic_ne_zero fun hdiv1 ↦ ?_
  have hmul := Nat.div_mul_cancel hdvd
  rw [hdiv1, one_mul] at hmul; exact (hm.trans hmn).ne' (by omega)

/-- For every $P \in R[X]$ and $m \in \mathbb{N}$, $X^m - 1$ divides $P(X^m) - P(1)$. -/
theorem X_pow_sub_one_dvd_expand_sub_eval_one {R : Type*} [CommRing R] (m : ℕ) (P : R[X]) :
    X ^ m - 1 ∣ P.expand R m - C (P.eval 1) := by
  obtain ⟨q, hq⟩ := (X_sub_C_dvd_sub_C_eval : X - C (1 : R) ∣ P - C (P.eval 1))
  refine ⟨expand R m q, ?_⟩
  simpa [map_sub, map_mul, expand_X, expand_C] using congr_arg (expand R m) hq

/-- For every $P \in R[X]$ and $m \in \mathbb{N}$, $\Phi_m(X)$ divides $P(X^m) - P(1)$. -/
theorem cyclotomic_dvd_expand_sub_eval_one {R : Type*} [CommRing R] (m : ℕ) (P : R[X]) :
    cyclotomic m R ∣ P.expand R m - C (P.eval 1) :=
  (cyclotomic.dvd_X_pow_sub_one m R).trans (X_pow_sub_one_dvd_expand_sub_eval_one m P)

/-- For any $m > 0$ and $k \in \mathbb{N}$ over a commutative ring $R$, $\Phi_{km}(X)$ divides
$\Phi_k(X^m)$. -/
theorem cyclotomic_mul_dvd_expand_cyclotomic {R : Type*} [CommRing R] {m : ℕ}
    (hm : 0 < m) (k : ℕ) : cyclotomic (k * m) R ∣ (cyclotomic k R).expand R m := by
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      set m' := m / p
      have hm_eq : m' * p = m := Nat.div_mul_cancel hpm
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
      obtain ⟨q, hq⟩ := ih m' (Nat.div_lt_self hm hp.one_lt) hm'_pos k
      have hdvd_ih : (cyclotomic (k * m') R).expand R p ∣ (cyclotomic k R).expand R m :=
        ⟨expand R p q, by
          have hmap := congr_arg (expand R p) hq
          rwa [map_mul, expand_expand, mul_comm p m', hm_eq] at hmap⟩
      have hdvd_step : cyclotomic (k * m' * p) R ∣ (cyclotomic (k * m') R).expand R p := by
        by_cases hpkm : p ∣ k * m'
        · rw [cyclotomic_expand_eq_cyclotomic hp hpkm R]
        · rw [cyclotomic_expand_eq_cyclotomic_mul hp hpkm R]; exact dvd_mul_right _ _
      rw [mul_assoc, hm_eq] at hdvd_step
      exact hdvd_step.trans hdvd_ih

/-- Whenever $m > 0$ and $m \mid n$, $\Phi_n(X)$ divides $\Phi_{n/m}(X^m)$ over any commutative
ring $R$. -/
theorem cyclotomic_dvd_expand_cyclotomic_div {R : Type*} [CommRing R] {m n : ℕ}
    (hm : 0 < m) (hdvd : m ∣ n) : cyclotomic n R ∣ (cyclotomic (n / m) R).expand R m := by
  simpa [Nat.div_mul_cancel hdvd] using cyclotomic_mul_dvd_expand_cyclotomic hm (n / m)

/-! ### Dresden's Bézout polynomials: divisible regime ($m \mid n$, $0 < m < n$) -/

/-- Left Bézout cofactor for $\Phi_m(X)$ and $\Phi_n(X)$ in Dresden's divisible regime
($m \mid n$, $0 < m < n$): $A_{m,n}(X) = -(\Phi_{n/m}(X^m) - \Phi_{n/m}(1))\,\Phi_{n/m}(1)^{-1}
/_{\mathrm{m}} \Phi_m(X)$. -/
noncomputable def dresdenDivLeft (K : Type*) [Field K] (m n : ℕ) : K[X] :=
  (-((cyclotomic (n / m) K).expand K m - C ((cyclotomic (n / m) K).eval 1)) *
    C ((cyclotomic (n / m) K).eval 1)⁻¹) /ₘ cyclotomic m K

/-- Definitional unfolding of `Polynomial.dresdenDivLeft`. -/
theorem dresdenDivLeft_def (K : Type*) [Field K] (m n : ℕ) :
    dresdenDivLeft K m n =
      (-((cyclotomic (n / m) K).expand K m - C ((cyclotomic (n / m) K).eval 1)) *
        C ((cyclotomic (n / m) K).eval 1)⁻¹) /ₘ cyclotomic m K := by rfl

/-- Right Bézout cofactor for $\Phi_m(X)$ and $\Phi_n(X)$ in Dresden's divisible regime
($m \mid n$, $0 < m < n$): $B_{m,n}(X) = \Phi_{n/m}(X^m)\,\Phi_{n/m}(1)^{-1} /_{\mathrm{m}}
\Phi_n(X)$. -/
noncomputable def dresdenDivRight (K : Type*) [Field K] (m n : ℕ) : K[X] :=
  ((cyclotomic (n / m) K).expand K m * C ((cyclotomic (n / m) K).eval 1)⁻¹) /ₘ cyclotomic n K

/-- Definitional unfolding of `Polynomial.dresdenDivRight`. -/
theorem dresdenDivRight_def (K : Type*) [Field K] (m n : ℕ) :
    dresdenDivRight K m n =
      ((cyclotomic (n / m) K).expand K m * C ((cyclotomic (n / m) K).eval 1)⁻¹) /ₘ
        cyclotomic n K := by rfl

/-- Exact product identity $\Phi_m(X)\,A_{m,n}(X) = -(\Phi_{n/m}(X^m) - \Phi_{n/m}(1))\,
\Phi_{n/m}(1)^{-1}$ over any field $K$. -/
theorem cyclotomic_mul_dresdenDivLeft (K : Type*) [Field K] (m n : ℕ) :
    cyclotomic m K * dresdenDivLeft K m n =
      -((cyclotomic (n / m) K).expand K m - C ((cyclotomic (n / m) K).eval 1)) *
        C ((cyclotomic (n / m) K).eval 1)⁻¹ := by
  rw [dresdenDivLeft_def]
  exact mul_divByMonic_of_dvd (cyclotomic.monic m K)
    ((cyclotomic_dvd_expand_sub_eval_one m (cyclotomic (n / m) K)).neg_right.mul_right _)

/-- Exact product identity $\Phi_n(X)\,B_{m,n}(X) = \Phi_{n/m}(X^m)\,\Phi_{n/m}(1)^{-1}$ whenever
$m > 0$ and $m \mid n$. -/
theorem cyclotomic_mul_dresdenDivRight {K : Type*} [Field K] {m n : ℕ}
    (hm : 0 < m) (hdvd : m ∣ n) :
    cyclotomic n K * dresdenDivRight K m n =
      (cyclotomic (n / m) K).expand K m * C ((cyclotomic (n / m) K).eval 1)⁻¹ := by
  rw [dresdenDivRight_def]
  exact mul_divByMonic_of_dvd (cyclotomic.monic n K)
    ((cyclotomic_dvd_expand_cyclotomic_div hm hdvd).mul_right _)

/-- Dresden's explicit Bézout identity in the divisible regime: over any characteristic-zero field
$K$, if $0 < m$, $m < n$, and $m \mid n$, then
$\Phi_m(X)\,A_{m,n}(X) + \Phi_n(X)\,B_{m,n}(X) = 1$. -/
theorem mul_dresdenDivLeft_add_mul_dresdenDivRight {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hdvd : m ∣ n) :
    cyclotomic m K * dresdenDivLeft K m n + cyclotomic n K * dresdenDivRight K m n = 1 := by
  have hc : (cyclotomic (n / m) K).eval 1 ≠ 0 := eval_one_cyclotomic_div_ne_zero hm hmn hdvd
  rw [cyclotomic_mul_dresdenDivLeft, cyclotomic_mul_dresdenDivRight hm hdvd]
  have hring :
      -((cyclotomic (n / m) K).expand K m - C ((cyclotomic (n / m) K).eval 1)) *
          C ((cyclotomic (n / m) K).eval 1)⁻¹ +
        (cyclotomic (n / m) K).expand K m * C ((cyclotomic (n / m) K).eval 1)⁻¹ =
      C ((cyclotomic (n / m) K).eval 1 * ((cyclotomic (n / m) K).eval 1)⁻¹) := by
    rw [C_mul]; ring
  rw [hring, mul_inv_cancel₀ hc, C_1]

/-- Exact degree of `Polynomial.dresdenDivLeft` for $0 < m < n$ and $m \mid n$ over a
characteristic-zero field: $\deg(A_{m,n}) = \varphi(n / m)\,m - \varphi(m)$. -/
theorem natDegree_dresdenDivLeft {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (hdvd : m ∣ n) :
    (dresdenDivLeft K m n).natDegree = (n / m).totient * m - m.totient := by
  have hc : (cyclotomic (n / m) K).eval 1 ≠ 0 := eval_one_cyclotomic_div_ne_zero hm hmn hdvd
  have hdeg_exp : ((cyclotomic (n / m) K).expand K m).natDegree = (n / m).totient * m := by
    rw [natDegree_expand, natDegree_cyclotomic]
  have hpos_exp : 0 < ((cyclotomic (n / m) K).expand K m).natDegree := by
    rw [hdeg_exp]; exact Nat.mul_pos (Nat.totient_pos.mpr (Nat.div_pos hmn.le hm)) hm
  have hdeg_sub :
      ((cyclotomic (n / m) K).expand K m - C ((cyclotomic (n / m) K).eval 1)).natDegree =
        (n / m).totient * m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa [natDegree_C] using hpos_exp), hdeg_exp]
  rw [dresdenDivLeft_def, natDegree_divByMonic _ (cyclotomic.monic m K),
    natDegree_mul_C (inv_ne_zero hc), natDegree_neg, hdeg_sub, natDegree_cyclotomic]

/-- Exact degree of `Polynomial.dresdenDivRight` for $0 < m < n$ and $m \mid n$ over a
characteristic-zero field: $\deg(B_{m,n}) = \varphi(n / m)\,m - \varphi(n)$. -/
theorem natDegree_dresdenDivRight {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (hdvd : m ∣ n) :
    (dresdenDivRight K m n).natDegree = (n / m).totient * m - n.totient := by
  have hc : (cyclotomic (n / m) K).eval 1 ≠ 0 := eval_one_cyclotomic_div_ne_zero hm hmn hdvd
  rw [dresdenDivRight_def, natDegree_divByMonic _ (cyclotomic.monic n K),
    natDegree_mul_C (inv_ne_zero hc), natDegree_expand, natDegree_cyclotomic,
    natDegree_cyclotomic]

/-! ### Dresden's Bézout polynomials: non-divisible regime ($m \nmid n$, $n \nmid m$) -/

/-- For any positive natural numbers $m, n > 0$, there exist strictly positive natural numbers
$s, t > 0$ such that $\gcd(m, n) + m t = n s$. -/
theorem exists_pos_gcd_add_mul_eq_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ m.gcd n + m * t = n * s := by
  set a : ℤ := m.gcdA n
  set b : ℤ := m.gcdB n
  set k : ℤ := |a| + |b| + 1
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hk0 : (0 : ℤ) ≤ k := by have := abs_nonneg a; have := abs_nonneg b; linarith
  have hsZ : (1 : ℤ) ≤ b + k * (m : ℤ) := by
    have := le_mul_of_one_le_right hk0 hmZ
    have := neg_abs_le b; have := abs_nonneg a; linarith
  have htZ : (1 : ℤ) ≤ -a + k * (n : ℤ) := by
    have := le_mul_of_one_le_right hk0 hnZ
    have := le_abs_self a; have := abs_nonneg b; linarith
  set s := (b + k * (m : ℤ)).toNat
  set t := (-a + k * (n : ℤ)).toNat
  refine ⟨s, t, by omega, by omega, ?_⟩
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith),
    Nat.gcd_eq_gcd_ab m n]
  ring

/-- If $d$ is a proper divisor of $m$, then $(X^d - 1)\,\Phi_m(X)$ divides $X^{m k} - 1$ for every
$k \in \mathbb{N}$ over any commutative ring $R$. -/
theorem X_pow_sub_one_mul_cyclotomic_dvd_X_pow_mul_sub_one {R : Type*} [CommRing R]
    {d m : ℕ} (hd : d ∈ m.properDivisors) (k : ℕ) :
    (X ^ d - 1) * cyclotomic m R ∣ X ^ (m * k) - 1 := by
  have hdvd2 : (X : R[X]) ^ m - 1 ∣ (X ^ m) ^ k - 1 ^ k := sub_dvd_pow_sub_pow (X ^ m) 1 k
  rw [← pow_mul, one_pow] at hdvd2
  exact (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R hd).trans hdvd2

/-- Left Bézout cofactor in Dresden's non-divisible regime over a commutative ring $R$:
$A_{m,d,t}(X) = (-X^d\,(X^{m t} - 1)) /_{\mathrm{m}} ((X^d - 1)\,\Phi_m(X))$. -/
noncomputable def dresdenNondivLeft (R : Type*) [CommRing R] (m d t : ℕ) : R[X] :=
  (-X ^ d * (X ^ (m * t) - 1)) /ₘ ((X ^ d - 1) * cyclotomic m R)

/-- Definitional unfolding of `Polynomial.dresdenNondivLeft`. -/
theorem dresdenNondivLeft_def (R : Type*) [CommRing R] (m d t : ℕ) :
    dresdenNondivLeft R m d t =
      (-X ^ d * (X ^ (m * t) - 1)) /ₘ ((X ^ d - 1) * cyclotomic m R) := by rfl

/-- Right Bézout cofactor in Dresden's non-divisible regime over a commutative ring $R$:
$B_{n,d,s}(X) = (X^{n s} - 1) /_{\mathrm{m}} ((X^d - 1)\,\Phi_n(X))$. -/
noncomputable def dresdenNondivRight (R : Type*) [CommRing R] (n d s : ℕ) : R[X] :=
  (X ^ (n * s) - 1) /ₘ ((X ^ d - 1) * cyclotomic n R)

/-- Definitional unfolding of `Polynomial.dresdenNondivRight`. -/
theorem dresdenNondivRight_def (R : Type*) [CommRing R] (n d s : ℕ) :
    dresdenNondivRight R n d s =
      (X ^ (n * s) - 1) /ₘ ((X ^ d - 1) * cyclotomic n R) := by rfl

/-- Ring homomorphisms commute with `Polynomial.dresdenNondivLeft` when $d > 0$. -/
@[simp, grind =] theorem map_dresdenNondivLeft {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    map f (dresdenNondivLeft R m d t) = dresdenNondivLeft S m d t := by
  rw [dresdenNondivLeft_def, dresdenNondivLeft_def,
    map_divByMonic f (monic_X_pow_sub_one_mul_cyclotomic hd m)]
  simp [map_cyclotomic]

/-- Ring homomorphisms commute with `Polynomial.dresdenNondivRight` when $d > 0$. -/
@[simp, grind =] theorem map_dresdenNondivRight {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) {d : ℕ} (hd : 0 < d) (s : ℕ) :
    map f (dresdenNondivRight R n d s) = dresdenNondivRight S n d s := by
  rw [dresdenNondivRight_def, dresdenNondivRight_def,
    map_divByMonic f (monic_X_pow_sub_one_mul_cyclotomic hd n)]
  simp [map_cyclotomic]

/-- Numerator recovery for `Polynomial.dresdenNondivLeft` ($d \mid m$, $d < m$). -/
theorem X_pow_sub_one_mul_cyclotomic_mul_dresdenNondivLeft {R : Type*} [CommRing R]
    {m d : ℕ} (hd : d ∈ m.properDivisors) (t : ℕ) :
    (X ^ d - 1) * cyclotomic m R * dresdenNondivLeft R m d t = -X ^ d * (X ^ (m * t) - 1) := by
  rw [dresdenNondivLeft_def]
  exact mul_divByMonic_of_dvd
    (monic_X_pow_sub_one_mul_cyclotomic (Nat.pos_of_mem_properDivisors hd) m)
    ((X_pow_sub_one_mul_cyclotomic_dvd_X_pow_mul_sub_one hd t).mul_left (-X ^ d))

/-- Numerator recovery for `Polynomial.dresdenNondivRight` ($d \mid n$, $d < n$). -/
theorem X_pow_sub_one_mul_cyclotomic_mul_dresdenNondivRight {R : Type*} [CommRing R]
    {n d : ℕ} (hd : d ∈ n.properDivisors) (s : ℕ) :
    (X ^ d - 1) * cyclotomic n R * dresdenNondivRight R n d s = X ^ (n * s) - 1 := by
  rw [dresdenNondivRight_def]
  exact mul_divByMonic_of_dvd
    (monic_X_pow_sub_one_mul_cyclotomic (Nat.pos_of_mem_properDivisors hd) n)
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_mul_sub_one hd s)

/-- Dresden's explicit Bézout identity over any commutative ring $R$ (including $\mathbb{Z}$ and
any field) when neither $m \mid n$ nor $n \mid m$: if $m, n > 0$ and $\gcd(m, n) + m t = n s$,
then $\Phi_m(X)\,A_{m,d,t}(X) + \Phi_n(X)\,B_{n,d,s}(X) = 1$ with $d = \gcd(m, n)$. -/
theorem mul_dresdenNondivLeft_add_mul_dresdenNondivRight_of_not_dvd {R : Type*} [CommRing R]
    {m n s t : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : ¬ m ∣ n) (hnm : ¬ n ∣ m)
    (hbez : m.gcd n + m * t = n * s) :
    cyclotomic m R * dresdenNondivLeft R m (m.gcd n) t +
      cyclotomic n R * dresdenNondivRight R n (m.gcd n) s = 1 := by
  set d := m.gcd n
  have hdm : d ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_left m n,
    lt_of_le_of_ne (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) fun h ↦
      hmn (h ▸ Nat.gcd_dvd_right m n)⟩
  have hdn : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_right m n,
    lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) fun h ↦
      hnm (h ▸ Nat.gcd_dvd_left m n)⟩
  apply eq_of_monic_mul_eq (monic_X_pow_sub_one (Nat.gcd_pos_of_pos_left n hm).ne')
  calc
    (X ^ d - 1) * (cyclotomic m R * dresdenNondivLeft R m d t +
        cyclotomic n R * dresdenNondivRight R n d s)
      = (X ^ d - 1) * cyclotomic m R * dresdenNondivLeft R m d t +
          (X ^ d - 1) * cyclotomic n R * dresdenNondivRight R n d s := by ring
    _ = -X ^ d * (X ^ (m * t) - 1) + (X ^ (n * s) - 1) := by
        rw [X_pow_sub_one_mul_cyclotomic_mul_dresdenNondivLeft hdm t,
          X_pow_sub_one_mul_cyclotomic_mul_dresdenNondivRight hdn s]
    _ = -X ^ (d + m * t) + X ^ d + X ^ (n * s) - 1 := by rw [pow_add]; ring
    _ = (X ^ d - 1) * 1 := by rw [hbez]; ring

/-- Ordered form of Dresden's non-divisible Bézout identity ($0 < m < n$, $m \nmid n$, and
$\gcd(m, n) + m t = n s$) over any commutative ring $R$. -/
theorem mul_dresdenNondivLeft_add_mul_dresdenNondivRight {R : Type*} [CommRing R]
    {m n s t : ℕ} (hm : 0 < m) (hmn_lt : m < n) (hmn : ¬ m ∣ n)
    (hbez : m.gcd n + m * t = n * s) :
    cyclotomic m R * dresdenNondivLeft R m (m.gcd n) t +
      cyclotomic n R * dresdenNondivRight R n (m.gcd n) s = 1 :=
  mul_dresdenNondivLeft_add_mul_dresdenNondivRight_of_not_dvd hm (hm.trans hmn_lt) hmn
    (fun h ↦ hmn_lt.not_ge (Nat.le_of_dvd hm h)) hbez

/-! ### Concrete evaluations and sharpness counterexample -/

/-- Explicit evaluation of Dresden's divisible left cofactor at $(m, n) = (2, 4)$ over
$\mathbb{Q}$: $A_{2,4}(X) = -\tfrac{1}{2}(X - 1)$. -/
theorem dresdenDivLeft_two_four : dresdenDivLeft ℚ 2 4 = -(2 : ℚ)⁻¹ • (X - 1) := by
  apply eq_of_monic_mul_eq (cyclotomic.monic 2 ℚ)
  rw [cyclotomic_mul_dresdenDivLeft, show 4 / 2 = 2 by rfl, cyclotomic_two]
  simp only [map_add, map_one, expand_X, eval_add, eval_X, eval_one, Algebra.smul_def, map_neg]
  norm_num; ring

/-- Explicit evaluation of Dresden's divisible right cofactor at $(m, n) = (2, 4)$ over
$\mathbb{Q}$: $B_{2,4}(X) = \tfrac{1}{2}$. -/
theorem dresdenDivRight_two_four : dresdenDivRight ℚ 2 4 = C (2 : ℚ)⁻¹ := by
  apply eq_of_monic_mul_eq (cyclotomic.monic 4 ℚ)
  rw [cyclotomic_mul_dresdenDivRight (by decide : 0 < 2) (by decide : 2 ∣ 4),
    show 4 / 2 = 2 by rfl, cyclotomic_four ℚ, cyclotomic_two]
  simp only [map_add, map_one, expand_X, eval_add, eval_X, eval_one]; norm_num

/-- Explicit evaluation of Dresden's non-divisible left cofactor at $(m, d, t) = (4, 2, 1)$:
$A_{4,2,1}(X) = -X^2$. -/
theorem dresdenNondivLeft_four_two_one (R : Type*) [CommRing R] :
    dresdenNondivLeft R 4 2 1 = -X ^ 2 := by
  have hd : 2 ∈ (4 : ℕ).properDivisors := by decide
  apply eq_of_monic_mul_eq (monic_X_pow_sub_one_mul_cyclotomic (by decide : 0 < 2) 4)
  rw [X_pow_sub_one_mul_cyclotomic_mul_dresdenNondivLeft hd 1, cyclotomic_four R]; ring

/-- Explicit evaluation of Dresden's non-divisible right cofactor at $(n, d, s) = (6, 2, 1)$:
$B_{6,2,1}(X) = X^2 + X + 1$. -/
theorem dresdenNondivRight_six_two_one (R : Type*) [CommRing R] :
    dresdenNondivRight R 6 2 1 = X ^ 2 + X + 1 := by
  have hd : 2 ∈ (6 : ℕ).properDivisors := by decide
  apply eq_of_monic_mul_eq (monic_X_pow_sub_one_mul_cyclotomic (by decide : 0 < 2) 6)
  rw [X_pow_sub_one_mul_cyclotomic_mul_dresdenNondivRight hd 1, cyclotomic_six R]; ring

/-- Sharpness of $-X^d$ versus $(-X)^d$ in Dresden's non-divisible Bézout formula: at
$m = 4$, $n = 6$, $d = \gcd(4, 6) = 2$, $s = 1$, and $t = 1$ (satisfying $2 + 4 \cdot 1 =
6 \cdot 1$), replacing $-X^d$ with $(-X)^d$ yields $2 X^4 + 2 X^2 + 1 \ne 1$ over any
characteristic-zero commutative ring $R$. -/
theorem cyclotomic_four_six_neg_X_pow_bezout_ne_one {R : Type*} [CommRing R] [CharZero R] :
    cyclotomic 4 R * (((-X) ^ 2 * (X ^ (4 * 1) - 1)) /ₘ ((X ^ 2 - 1) * cyclotomic 4 R)) +
      cyclotomic 6 R * dresdenNondivRight R 6 2 1 ≠ 1 := by
  have hquot : (((-X : R[X]) ^ 2 * (X ^ (4 * 1) - 1)) /ₘ ((X ^ 2 - 1) * cyclotomic 4 R)) =
      X ^ 2 := by
    have hnum : (-X : R[X]) ^ 2 * (X ^ (4 * 1) - 1) =
        ((X ^ 2 - 1) * cyclotomic 4 R) * X ^ 2 := by rw [cyclotomic_four R]; ring
    rw [hnum, mul_divByMonic_cancel_left _ (monic_X_pow_sub_one_mul_cyclotomic (by decide) 4)]
  intro heq
  rw [hquot, dresdenNondivRight_six_two_one R, cyclotomic_four R, cyclotomic_six R] at heq
  have heval := congr_arg (eval (1 : R)) heq
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at heval
  norm_num at heval

end Polynomial
