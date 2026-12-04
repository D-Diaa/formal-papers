/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euler-System Norm Compatibility Across Tame Conductors

Formalizes the algebraic and arithmetic theory of tame-prime Euler-system norm compatibility across
squarefree conductors, proved strictly from standard Lean axioms:

1. **Tame Primes and Squarefree Tame Conductors**:
   defines `normCompIsTamePrime M N ℓ n q` ($q$ prime, $\gcd(q, M N \ell) = 1$,
   $q \equiv 1 \pmod{\ell^n}$) and `normCompIsTameConductor M N ℓ n r` ($r > 0$ squarefree, all
   prime factors tame), and establishes full divisibility, coprimality, prime-factorization, and
   level-lowering arithmetic.
2. **Euler Factor Polynomials and Frobenius Operators**:
   defines the degree-two Euler factor $P_q(X) = 1 - a_q X + q^w X^2$ (`normCompEulerFactorPoly`),
   the cyclotomic specialization $P_q(X) = 1 - \chi(q) q^{-1} X$ (`normCompCyclotomicEulerPoly`),
   and the group-ring evaluation $P_q(\mathrm{Frob}_q^{-1}) \in R[G]$ (`normCompEulerFactorAlg`),
   proving multiplicative splitting into linear factors, augmentation evaluation at $X = 1$,
   trivial-Frobenius action, and tame-prime congruences modulo $\ell^n$.
3. **Telescoping Norm Identities, Galois Equivariance, and Congruence at $q$**:
   proves by induction on squarefree prime factorizations that single-prime norm compatibility
   $N_{K(rq)/K(r)}(c(rq)) = P_q(\mathrm{Frob}_q^{-1}) \cdot c(r)$ telescopes across arbitrary
   nested tame divisors $d \mid r$ to
   $N_{K(r)/K(d)}(c(r)) = \bigl(\prod_{q \mid r/d} P_q(\mathrm{Frob}_q^{-1})\bigr) \cdot c(d)$,
   preserves $\mathrm{Gal}(K(r)/K)$-equivariance and fixed-point subgroups, and yields both the
   cohomological cyclic-trace congruence
   $d_q c(rq) \equiv \mathrm{Res}(P_q(\mathrm{Frob}_q^{-1}) c(r)) \pmod{\sigma_q - 1}$ and the
   exact group-ring augmentation congruence
   $c(rq) \equiv P_q(\mathrm{Frob}_q^{-1}) c(r) \pmod{\sigma_q - 1}$.
4. **Zero-Hypothesis Ground Realizations ($\ell = 11$, $q \in \{23, 67\}$) and Sharpness Suite**:
   instantiates a nontrivial norm-compatible system over $\mathbb{Z}/11\mathbb{Z}$ across all four
   divisors of $r = 23 \cdot 67 = 1541$ with degree-two and cyclotomic Euler factors, and proves
   sharp counterexamples for non-tame primes, non-squarefree conductors, perturbed norm classes,
   and mismatched Euler coefficients.

## References

* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290.
* V. A. Kolyvagin, *Euler systems*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math.
  **87**, Birkhäuser, 1990, pp. 435–483.
* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. **168** (2004), no. 799.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapters I, VIII.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147**, Princeton Univ. Press, 2000, Chapters II,
  IV.
-/

public section

noncomputable section

open Polynomial Submodule
open scoped BigOperators Pointwise Polynomial

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Tame Primes and Squarefree Tame Conductors -/

section TameConductors

/-- A prime $q$ is a **tame Euler-system prime** of level $\ell^n$ away from $M N \ell$ when $q$
is prime, $\gcd(q, M N \ell) = 1$, and $q \equiv 1 \pmod{\ell^n}$. -/
@[expose]
def normCompIsTamePrime (M N ℓ n q : ℕ) : Prop :=
  q.Prime ∧ Nat.Coprime q (M * N * ℓ) ∧ q ≡ 1 [MOD ℓ ^ n]

/-- A natural number $r$ is a **tame Euler-system conductor** of level $\ell^n$ away from
$M N \ell$ when $r$ is nonzero and squarefree and every prime divisor of $r$ is a tame prime. -/
@[expose]
def normCompIsTameConductor (M N ℓ n r : ℕ) : Prop :=
  Squarefree r ∧ r ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ r → normCompIsTamePrime M N ℓ n q

private lemma normComp_dvd_sub_one_of_modEq_one {m q : ℕ} (hq : 1 ≤ q) (h : q ≡ 1 [MOD m]) :
    m ∣ q - 1 :=
  (Nat.modEq_iff_dvd' hq).mp h.symm

/-- **Arithmetic Properties of Tame Primes**:
every tame prime $q$ at level $\ell^n$ satisfies $\ell^n \mid (q - 1)$, individual coprimality to
$M$, $N$, and $\ell$, downward level compatibility ($n' \le n$), and (for prime $\ell$ with
$n \ge 1$) $\ell \nmid q$ and $\ell^n < q$. -/
theorem normComp_tamePrime_arithmetic {M N ℓ n q : ℕ} (hq : normCompIsTamePrime M N ℓ n q) :
    ℓ ^ n ∣ q - 1 ∧
      Nat.Coprime q M ∧ Nat.Coprime q N ∧ Nat.Coprime q ℓ ∧
      (∀ n' ≤ n, normCompIsTamePrime M N ℓ n' q) ∧
      (ℓ.Prime → ¬ (ℓ ∣ q) ∧ ℓ ^ n < q) := by
  rcases hq with ⟨hqp, hcop, hmod⟩
  have h1 : 1 ≤ q := hqp.one_le
  have hdvd : ℓ ^ n ∣ q - 1 := normComp_dvd_sub_one_of_modEq_one h1 hmod
  have hcopMN : Nat.Coprime q (M * N) := (Nat.coprime_mul_iff_right.mp hcop).1
  have hcopℓ : Nat.Coprime q ℓ := (Nat.coprime_mul_iff_right.mp hcop).2
  have hcopM : Nat.Coprime q M := (Nat.coprime_mul_iff_right.mp hcopMN).1
  have hcopN : Nat.Coprime q N := (Nat.coprime_mul_iff_right.mp hcopMN).2
  refine ⟨hdvd, hcopM, hcopN, hcopℓ, ?_, ?_⟩
  · intro n' hn'
    exact ⟨hqp, hcop, hmod.of_dvd (Nat.pow_dvd_pow ℓ hn')⟩
  · intro hℓ
    have hnd : ¬ (ℓ ∣ q) := by
      intro hd
      have h1' : ℓ ∣ Nat.gcd q ℓ := Nat.dvd_gcd hd dvd_rfl
      rw [hcopℓ.gcd_eq_one] at h1'
      exact hℓ.not_dvd_one h1'
    have hq1_pos : 0 < q - 1 := by
      have h2 : 2 ≤ q := hqp.two_le
      omega
    have hle : ℓ ^ n ≤ q - 1 := Nat.le_of_dvd hq1_pos hdvd
    exact ⟨hnd, by omega⟩

private lemma normComp_squarefree_prod_primeFactors {r : ℕ} (hsq : Squarefree r) (hr : r ≠ 0) :
    ∏ q ∈ r.primeFactors, q = r := by
  have hpow := Nat.prod_primeFactors_pow_factorization hr
  refine (Finset.prod_congr rfl fun q hq ↦ ?_).trans hpow.symm
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
  have hpos : 0 < r.factorization q := hqp.factorization_pos_of_dvd hr hqdvd
  have hlt : r.factorization q < 2 := by
    by_contra hge
    have h2 : 2 ≤ r.factorization q := Nat.le_of_not_lt hge
    have hsqd : q * q ∣ r := by
      rw [← sq]
      exact (hqp.pow_dvd_iff_le_factorization hr).mpr h2
    exact hqp.ne_one (Nat.isUnit_iff.mp (hsq q hsqd))
  have heq : r.factorization q = 1 := by omega
  rw [heq, pow_one]

/-- **Structure and Closure of Squarefree Tame Conductors**:
1. $1$ is always a tame conductor, and every tame prime $q$ is a tame conductor.
2. Multiplying a tame conductor $r$ by a tame prime $q \nmid r$ yields a tame conductor $r q$ with
   $\gcd(r, q) = 1$ and $\mathrm{primeFactors}(r q) = \{q\} \cup \mathrm{primeFactors}(r)$.
3. Every divisor $d \mid r$ of a tame conductor $r$ gives a coprime splitting $r = d \cdot (r / d)$
   into tame conductors whose prime-factor sets partition $\mathrm{primeFactors}(r)$. -/
theorem normComp_tameConductor_basic_api (M N ℓ n : ℕ) :
    normCompIsTameConductor M N ℓ n 1 ∧
      (∀ q, normCompIsTamePrime M N ℓ n q → normCompIsTameConductor M N ℓ n q) ∧
      (∀ r q, normCompIsTameConductor M N ℓ n r → normCompIsTamePrime M N ℓ n q → ¬ q ∣ r →
        Nat.Coprime r q ∧ normCompIsTameConductor M N ℓ n (r * q) ∧
          (r * q).primeFactors = insert q r.primeFactors) ∧
      (∀ r d, normCompIsTameConductor M N ℓ n r → d ∣ r →
        normCompIsTameConductor M N ℓ n d ∧
          normCompIsTameConductor M N ℓ n (r / d) ∧
          Nat.Coprime d (r / d) ∧
          d * (r / d) = r ∧
          r.primeFactors = d.primeFactors ∪ (r / d).primeFactors ∧
          Disjoint d.primeFactors (r / d).primeFactors) := by
  refine ⟨⟨squarefree_one, one_ne_zero, fun q hqp hq1 ↦ absurd hq1 hqp.not_dvd_one⟩, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨hq.1.squarefree, hq.1.ne_zero, fun p hp hpd ↦ ?_⟩
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.1).mp hpd
    rwa [hpeq]
  · intro r q hr hq hnd
    have hcop : Nat.Coprime r q := (hq.1.coprime_iff_not_dvd.mpr hnd).symm
    have hsq : Squarefree (r * q) := by
      intro x hx
      have h1 : x ∣ r * q := (dvd_mul_left x x).trans hx
      have hx_eq : x = Nat.gcd x r * Nat.gcd x q :=
        (Nat.gcd_eq_left h1).symm.trans (hcop.gcd_mul x)
      have hu1 : IsUnit (Nat.gcd x r) := by
        refine hr.1 (Nat.gcd x r) ?_
        have hcop_q : Nat.Coprime (Nat.gcd x r * Nat.gcd x r) q :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right x r)).mul_left
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right x r))
        have hmul_dvd : Nat.gcd x r * Nat.gcd x r ∣ r * q :=
          (mul_dvd_mul (Nat.gcd_dvd_left x r) (Nat.gcd_dvd_left x r)).trans hx
        exact hcop_q.dvd_of_dvd_mul_right hmul_dvd
      have hu2 : IsUnit (Nat.gcd x q) := by
        refine hq.1.squarefree (Nat.gcd x q) ?_
        have hcop_r : Nat.Coprime (Nat.gcd x q * Nat.gcd x q) r :=
          (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x q)).mul_left
            (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x q))
        have hmul_dvd : Nat.gcd x q * Nat.gcd x q ∣ r * q :=
          (mul_dvd_mul (Nat.gcd_dvd_left x q) (Nat.gcd_dvd_left x q)).trans hx
        exact hcop_r.dvd_of_dvd_mul_left hmul_dvd
      rw [hx_eq]
      exact hu1.mul hu2
    have hne : r * q ≠ 0 := mul_ne_zero hr.2.1 hq.1.ne_zero
    have htame : normCompIsTameConductor M N ℓ n (r * q) := by
      refine ⟨hsq, hne, fun p hp hpd ↦ ?_⟩
      rcases hp.dvd_mul.mp hpd with hpr | hpq
      · exact hr.2.2 p hp hpr
      · rwa [(Nat.prime_dvd_prime_iff_eq hp hq.1).mp hpq]
    have hpf : (r * q).primeFactors = insert q r.primeFactors := by
      rw [Nat.primeFactors_mul hr.2.1 hq.1.ne_zero, hq.1.primeFactors,
        Finset.union_comm, Finset.singleton_union]
    exact ⟨hcop, htame, hpf⟩
  · intro r d hr hd
    have hmul : d * (r / d) = r := Nat.mul_div_cancel' hd
    have hd_ne : d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact hr.2.1 hmul.symm
    have hq_ne : r / d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hr.2.1 hmul.symm
    have hq_dvd : r / d ∣ r := ⟨d, by rw [mul_comm, hmul]⟩
    have hsq_d : Squarefree d := hr.1.squarefree_of_dvd hd
    have hsq_q : Squarefree (r / d) := hr.1.squarefree_of_dvd hq_dvd
    have hcop : Nat.Coprime d (r / d) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      have hg_dvd_d : Nat.gcd d (r / d) ∣ d := Nat.gcd_dvd_left d (r / d)
      have hg_dvd_q : Nat.gcd d (r / d) ∣ r / d := Nat.gcd_dvd_right d (r / d)
      have hsq_g : Nat.gcd d (r / d) * Nat.gcd d (r / d) ∣ r := by
        calc Nat.gcd d (r / d) * Nat.gcd d (r / d)
            ∣ d * (r / d) := mul_dvd_mul hg_dvd_d hg_dvd_q
          _ = r := hmul
      have hunit : IsUnit (Nat.gcd d (r / d)) := hr.1 _ hsq_g
      exact hne1 (Nat.isUnit_iff.mp hunit)
    have htame_d : normCompIsTameConductor M N ℓ n d :=
      ⟨hsq_d, hd_ne, fun p hp hpd ↦ hr.2.2 p hp (hpd.trans hd)⟩
    have htame_q : normCompIsTameConductor M N ℓ n (r / d) :=
      ⟨hsq_q, hq_ne, fun p hp hpq ↦ hr.2.2 p hp (hpq.trans hq_dvd)⟩
    have hpf : r.primeFactors = d.primeFactors ∪ (r / d).primeFactors := by
      conv_lhs => rw [← hmul]
      exact Nat.primeFactors_mul hd_ne hq_ne
    have hdisj : Disjoint d.primeFactors (r / d).primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpd hpq
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpd
      have h1 : p ∣ Nat.gcd d (r / d) :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpd) (Nat.dvd_of_mem_primeFactors hpq)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    exact ⟨htame_d, htame_q, hcop, hmul, hpf, hdisj⟩

/-- **Unique Prime-Factorization Bijection for Tame Conductors**:
every tame conductor $r$ equals $\prod_{q \in \mathrm{primeFactors}(r)} q$ with all factors tame;
conversely, any finite set $S$ of tame primes multiplies to a tame conductor whose prime-factor
set is $S$. -/
theorem normComp_tameConductor_prod_primeFactors (M N ℓ n : ℕ) :
    (∀ r, normCompIsTameConductor M N ℓ n r →
      (∏ q ∈ r.primeFactors, q) = r ∧ ∀ q ∈ r.primeFactors, normCompIsTamePrime M N ℓ n q) ∧
      (∀ S : Finset ℕ, (∀ q ∈ S, normCompIsTamePrime M N ℓ n q) →
        normCompIsTameConductor M N ℓ n (∏ q ∈ S, q) ∧
          (∏ q ∈ S, q).primeFactors = S) := by
  refine ⟨fun r hr ↦ ⟨normComp_squarefree_prod_primeFactors hr.1 hr.2.1,
    fun q hq ↦ hr.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)⟩, ?_⟩
  intro S
  induction S using Finset.cons_induction with
  | empty =>
    intro _
    exact ⟨(normComp_tameConductor_basic_api M N ℓ n).1, by simp⟩
  | cons q S hqS ih =>
    intro hS
    have hq : normCompIsTamePrime M N ℓ n q := hS q (Finset.mem_cons_self q S)
    have hS' : ∀ p ∈ S, normCompIsTamePrime M N ℓ n p :=
      fun p hp ↦ hS p (Finset.mem_cons_of_mem hp)
    obtain ⟨hcondS, hpfS⟩ := ih hS'
    have hnd : ¬ q ∣ ∏ p ∈ S, p := by
      intro hd
      have hmem : q ∈ (∏ p ∈ S, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq.1, hd, hcondS.2.1⟩
      rw [hpfS] at hmem
      exact hqS hmem
    obtain ⟨_, hcond_mul, hpf_mul⟩ :=
      (normComp_tameConductor_basic_api M N ℓ n).2.2.1 (∏ p ∈ S, p) q hcondS hq hnd
    rw [Finset.prod_cons, mul_comm]
    refine ⟨hcond_mul, ?_⟩
    rw [hpf_mul, hpfS, Finset.cons_eq_insert]

end TameConductors

/-! ### 2. Euler Factor Polynomials and Frobenius Operators in $R[G]$ -/

section EulerFactorOperators

/-- Degree-two Euler factor polynomial $P_q(X) = 1 - a_q X + q^w X^2 \in R[X]$. -/
@[expose]
def normCompEulerFactorPoly {R : Type*} [CommRing R] (a_q : R) (q w : ℕ) : R[X] :=
  1 - Polynomial.C a_q * Polynomial.X + Polynomial.C ((q : R) ^ w) * Polynomial.X ^ 2

/-- Cyclotomic character Euler factor specialization
$P_q(X) = 1 - \chi(q) q^{-1} X \in R[X]$. -/
@[expose]
def normCompCyclotomicEulerPoly {R : Type*} [CommRing R] (chi_q qInv : R) : R[X] :=
  1 - Polynomial.C (chi_q * qInv) * Polynomial.X

/-- Group-ring Euler factor operator $P_q(\mathrm{Frob}_q^{-1}) \in R[G]$ obtained by evaluating
$P_q(X) \in R[X]$ at $[\mathrm{Frob}_q^{-1}] \in R[G]$. -/
@[expose]
def normCompEulerFactorAlg {R G : Type*} [CommRing R] [CommGroup G]
    (P : R[X]) (frob : G) : MonoidAlgebra R G :=
  Polynomial.aeval (MonoidAlgebra.single frob⁻¹ (1 : R)) P

/-- Product of group-ring Euler factor operators $\prod_{q \mid m} P_q(\mathrm{Frob}_q^{-1})$
indexed over the distinct prime factors of $m$. -/
@[expose]
def normCompEulerFactorProd {R G : Type*} [CommRing R] [CommGroup G]
    (P : ℕ → R[X]) (frob : ℕ → G) (m : ℕ) : MonoidAlgebra R G :=
  ∏ q ∈ m.primeFactors, normCompEulerFactorAlg (P q) (frob q)

/-- Evaluating the constant polynomial $1$ at any $\mathrm{Frob}_q^{-1}$ yields $1 \in R[G]$. -/
@[simp]
theorem normComp_eulerFactorAlg_one {R G : Type*} [CommRing R] [CommGroup G] (frob : G) :
    normCompEulerFactorAlg (1 : R[X]) frob = 1 :=
  map_one _

/-- The Euler-factor product over conductor $1$ is $1 \in R[G]$. -/
@[simp]
theorem normComp_eulerFactorProd_one {R G : Type*} [CommRing R] [CommGroup G]
    (P : ℕ → R[X]) (frob : ℕ → G) :
    normCompEulerFactorProd P frob 1 = 1 := by
  simp [normCompEulerFactorProd]

/-- Evaluation at $X = 1$ of the degree-two Euler factor polynomial. -/
@[simp]
theorem normComp_eulerFactorPoly_eval_one {R : Type*} [CommRing R] (a_q : R) (q w : ℕ) :
    (normCompEulerFactorPoly a_q q w).eval 1 = 1 - a_q + (q : R) ^ w := by
  simp [normCompEulerFactorPoly]

/-- Evaluation at $X = 1$ of the cyclotomic Euler factor polynomial. -/
@[simp]
theorem normComp_cyclotomicEulerPoly_eval_one {R : Type*} [CommRing R] (chi_q qInv : R) :
    (normCompCyclotomicEulerPoly chi_q qInv).eval 1 = 1 - chi_q * qInv := by
  simp [normCompCyclotomicEulerPoly]

/-- Exact $(X - 1)$-factorization of $P_q(X) - P_q(1)$ for degree-two and cyclotomic Euler
factors. -/
theorem normComp_eulerFactorPoly_sub_eval_one {R : Type*} [CommRing R]
    (a_q chi_q qInv : R) (q w : ℕ) :
    normCompEulerFactorPoly a_q q w - Polynomial.C ((normCompEulerFactorPoly a_q q w).eval 1) =
        (Polynomial.X - 1) *
          (Polynomial.C ((q : R) ^ w) * Polynomial.X + Polynomial.C ((q : R) ^ w - a_q)) ∧
      normCompCyclotomicEulerPoly chi_q qInv -
          Polynomial.C ((normCompCyclotomicEulerPoly chi_q qInv).eval 1) =
        (Polynomial.X - 1) * (-Polynomial.C (chi_q * qInv)) := by
  refine ⟨?_, ?_⟩
  · rw [normComp_eulerFactorPoly_eval_one, normCompEulerFactorPoly]
    simp only [map_add, map_sub, map_one]
    ring
  · rw [normComp_cyclotomicEulerPoly_eval_one, normCompCyclotomicEulerPoly]
    simp only [map_sub, map_one]
    ring

private lemma normComp_algebraMap_mul_single {R G : Type*} [CommRing R] [CommGroup G]
    (a : R) (g : G) :
    algebraMap R (MonoidAlgebra R G) a * MonoidAlgebra.single g (1 : R) =
      MonoidAlgebra.single g a := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private lemma normComp_single_one_pow {R G : Type*} [CommRing R] [CommGroup G]
    (g : G) (k : ℕ) :
    (MonoidAlgebra.single g (1 : R)) ^ k = MonoidAlgebra.single (g ^ k) (1 : R) := by
  induction k with
  | zero => simp [MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, pow_succ]

/-- **Explicit Formula, Multiplicativity, and Linear Factorization of Euler Factors**:
evaluates `normCompEulerFactorAlg` on both $P_q(X) = 1 - a_q X + q^w X^2$ and
$P_q(X) = 1 - \chi(q) q^{-1} X$, proves multiplicativity in $P$, and factors the degree-two Euler
factor into two degree-one factors whenever $a_q = \alpha + \beta$ and $q^w = \alpha \beta$. -/
theorem normComp_eulerFactorAlg_spec {R G : Type*} [CommRing R] [CommGroup G]
    (a_q chi_q qInv : R) (q w : ℕ) (frob : G) (P₁ P₂ : R[X]) :
    normCompEulerFactorAlg (normCompEulerFactorPoly a_q q w) frob =
      1 - MonoidAlgebra.single frob⁻¹ a_q +
        MonoidAlgebra.single (frob⁻¹ ^ 2) ((q : R) ^ w) ∧
      normCompEulerFactorAlg (normCompCyclotomicEulerPoly chi_q qInv) frob =
        1 - MonoidAlgebra.single frob⁻¹ (chi_q * qInv) ∧
      normCompEulerFactorAlg (P₁ * P₂) frob =
        normCompEulerFactorAlg P₁ frob * normCompEulerFactorAlg P₂ frob ∧
      normCompEulerFactorAlg (1 : R[X]) frob = 1 ∧
      (∀ α β : R, a_q = α + β → (q : R) ^ w = α * β →
        normCompEulerFactorPoly a_q q w =
          (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X) ∧
        normCompEulerFactorAlg (normCompEulerFactorPoly a_q q w) frob =
          (1 - MonoidAlgebra.single frob⁻¹ α) * (1 - MonoidAlgebra.single frob⁻¹ β)) := by
  have hdeg2 : normCompEulerFactorAlg (normCompEulerFactorPoly a_q q w) frob =
      1 - MonoidAlgebra.single frob⁻¹ a_q + MonoidAlgebra.single (frob⁻¹ ^ 2) ((q : R) ^ w) := by
    simp only [normCompEulerFactorAlg, normCompEulerFactorPoly, map_add, map_sub, map_one,
      map_mul, aeval_C, aeval_X, map_pow, normComp_single_one_pow]
    rw [← map_pow (algebraMap R (MonoidAlgebra R G)), normComp_algebraMap_mul_single,
      normComp_algebraMap_mul_single]
  have hcyc : normCompEulerFactorAlg (normCompCyclotomicEulerPoly chi_q qInv) frob =
      1 - MonoidAlgebra.single frob⁻¹ (chi_q * qInv) := by
    simp only [normCompEulerFactorAlg, normCompCyclotomicEulerPoly, map_sub, map_one, map_mul,
      aeval_C, aeval_X]
    rw [← map_mul (algebraMap R (MonoidAlgebra R G)), normComp_algebraMap_mul_single]
  refine ⟨hdeg2, hcyc, map_mul _ P₁ P₂, map_one _, ?_⟩
  intro α β hsum hprod
  have hpoly : normCompEulerFactorPoly a_q q w =
      (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X) := by
    rw [normCompEulerFactorPoly, hsum, hprod, map_add, map_mul]
    ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  simp only [normCompEulerFactorAlg, map_mul, map_sub, map_one, aeval_C, aeval_X,
    normComp_algebraMap_mul_single]

/-- **Augmentation, Invariant Action, and Tame Congruence of Euler Factors**:
1. $P_q(1) = 1 - a_q + q^w$ and for cyclotomic factors $P_q(1) = 1 - \chi(q) q^{-1}$.
2. The augmentation homomorphism $\varepsilon : R[G] \to R$ sends $P(\mathrm{Frob}_q^{-1})$ to
   $P(1)$.
3. Whenever $\mathrm{Frob}_q$ acts trivially on $x$ in an $R[G]$-module,
   $P(\mathrm{Frob}_q^{-1}) \cdot x = P(1) \cdot x$.
4. Modulo $\ell^n$ (i.e. when $(\ell^n : R) = 0$) at any tame prime $q \equiv 1 \pmod{\ell^n}$,
   $(q : R) = 1$, $P_q(1) = 2 - a_q$, and $q^{-1} = 1$ so the cyclotomic Euler factor satisfies
   $P_q(1) = 1 - \chi(q)$. -/
theorem normComp_eulerFactor_tame_specialization {R G M : Type*} [CommRing R] [CommGroup G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] [Module R M]
    [IsScalarTower R (MonoidAlgebra R G) M]
    (a_q chi_q qInv : R) (q w ℓ n : ℕ) (frob : G) (P : R[X]) :
    (normCompEulerFactorPoly a_q q w).eval 1 = 1 - a_q + (q : R) ^ w ∧
      (normCompCyclotomicEulerPoly chi_q qInv).eval 1 = 1 - chi_q * qInv ∧
      MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : G →* R)
          (fun _ _ ↦ Commute.all _ _) (normCompEulerFactorAlg P frob) = P.eval 1 ∧
      (∀ x : M, MonoidAlgebra.single frob (1 : R) • x = x →
        normCompEulerFactorAlg P frob • x = P.eval 1 • x) ∧
      (q ≡ 1 [MOD ℓ ^ n] → ((ℓ ^ n : ℕ) : R) = 0 →
        (q : R) = 1 ∧ (q : R) ^ w = 1 ∧
          (normCompEulerFactorPoly a_q q w).eval 1 = 2 - a_q ∧
          ((q : R) * qInv = 1 →
            qInv = 1 ∧ (normCompCyclotomicEulerPoly chi_q qInv).eval 1 = 1 - chi_q)) := by
  have hev1 : (normCompEulerFactorPoly a_q q w).eval 1 = 1 - a_q + (q : R) ^ w := by
    simp [normCompEulerFactorPoly]
  have hev2 : (normCompCyclotomicEulerPoly chi_q qInv).eval 1 = 1 - chi_q * qInv := by
    simp [normCompCyclotomicEulerPoly]
  have haug : MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : G →* R)
      (fun _ _ ↦ Commute.all _ _) (normCompEulerFactorAlg P frob) = P.eval 1 := by
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [normCompEulerFactorAlg, map_add, eval_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial k c =>
      simp only [normCompEulerFactorAlg, aeval_monomial, eval_monomial, one_pow, mul_one,
        normComp_single_one_pow, normComp_algebraMap_mul_single,
        MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply, mul_one]
  refine ⟨hev1, hev2, haug, ?_, ?_⟩
  · intro x hfix
    have hinv : MonoidAlgebra.single frob⁻¹ (1 : R) • x = x := by
      have h1 : MonoidAlgebra.single frob⁻¹ (1 : R) •
          (MonoidAlgebra.single frob (1 : R) • x) = x := by
        rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
          ← MonoidAlgebra.one_def, one_smul]
      rwa [hfix] at h1
    have hpow : ∀ k : ℕ, (MonoidAlgebra.single frob⁻¹ (1 : R)) ^ k • x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, ih, hinv]
    clear haug
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [normCompEulerFactorAlg, map_add, eval_add, add_smul] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial k c =>
      simp only [normCompEulerFactorAlg, aeval_monomial, eval_monomial, one_pow, mul_one]
      rw [mul_smul, hpow k, algebraMap_smul]
  · intro hmod hchar
    have hq_eq : (q : R) = 1 := by
      by_cases hq0 : q = 0
      · subst hq0
        have hd : ℓ ^ n ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod.symm
        rcases hd with ⟨k, hk⟩
        have h10 : (1 : R) = 0 := by
          have := congrArg (fun t : ℕ ↦ (t : R)) hk
          simpa [Nat.cast_mul, hchar] using this
        simp [h10]
      · have hd : ℓ ^ n ∣ q - 1 :=
          normComp_dvd_sub_one_of_modEq_one (Nat.one_le_iff_ne_zero.mpr hq0) hmod
        rcases hd with ⟨k, hk⟩
        have hqadd : q = 1 + ℓ ^ n * k := by omega
        have := congrArg (fun t : ℕ ↦ (t : R)) hqadd
        simpa [Nat.cast_add, Nat.cast_mul, hchar] using this
    have hqw : (q : R) ^ w = 1 := by rw [hq_eq, one_pow]
    refine ⟨hq_eq, hqw, ?_, ?_⟩
    · rw [hev1, hqw]; ring
    · intro hqi
      have hqi' : qInv = 1 := by rwa [hq_eq, one_mul] at hqi
      refine ⟨hqi', ?_⟩
      rw [hev2, hqi', mul_one]

/-- **Multiplicativity of Euler Factor Products Across Coprime and Nested Conductors**:
1. $\prod_{q \mid 1} P_q(\mathrm{Frob}_q^{-1}) = 1$ and for prime $q$,
   $\prod_{p \mid q} P_p(\mathrm{Frob}_p^{-1}) = P_q(\mathrm{Frob}_q^{-1})$.
2. For coprime nonzero $m_1, m_2$, the product splits as
   $\prod_{q \mid m_1 m_2} = \bigl(\prod_{q \mid m_1}\bigr) \bigl(\prod_{q \mid m_2}\bigr)$.
3. For nested tame conductors $d_1 \mid d_2 \mid d_3$,
   $\bigl(\prod_{q \mid d_3 / d_2}\bigr) \bigl(\prod_{q \mid d_2 / d_1}\bigr) =
   \prod_{q \mid d_3 / d_1}$. -/
theorem normComp_eulerFactorProd_mul_coprime {R G : Type*} [CommRing R] [CommGroup G]
    (P : ℕ → R[X]) (frob : ℕ → G) :
    normCompEulerFactorProd P frob 1 = 1 ∧
      (∀ q, q.Prime → normCompEulerFactorProd P frob q = normCompEulerFactorAlg (P q) (frob q)) ∧
      (∀ m₁ m₂, m₁ ≠ 0 → m₂ ≠ 0 → Nat.Coprime m₁ m₂ →
        normCompEulerFactorProd P frob (m₁ * m₂) =
          normCompEulerFactorProd P frob m₁ * normCompEulerFactorProd P frob m₂) ∧
      (∀ M N ℓ n d₁ d₂ d₃, normCompIsTameConductor M N ℓ n d₃ → d₁ ∣ d₂ → d₂ ∣ d₃ →
        normCompEulerFactorProd P frob (d₃ / d₂) * normCompEulerFactorProd P frob (d₂ / d₁) =
          normCompEulerFactorProd P frob (d₃ / d₁)) := by
  have hcop_mul : ∀ m₁ m₂, m₁ ≠ 0 → m₂ ≠ 0 → Nat.Coprime m₁ m₂ →
      normCompEulerFactorProd P frob (m₁ * m₂) =
        normCompEulerFactorProd P frob m₁ * normCompEulerFactorProd P frob m₂ := by
    intro m₁ m₂ hm₁ hm₂ hcop
    have hdisj : Disjoint m₁.primeFactors m₂.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp₁
      have h1 : p ∣ Nat.gcd m₁ m₂ :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    simp only [normCompEulerFactorProd, Nat.primeFactors_mul hm₁ hm₂, Finset.prod_union hdisj]
  refine ⟨by simp [normCompEulerFactorProd],
    fun q hq ↦ by simp [normCompEulerFactorProd, hq.primeFactors], hcop_mul, ?_⟩
  intro M N ℓ n d₁ d₂ d₃ hd₃ h₁₂ h₂₃
  have h₁₃ : d₁ ∣ d₃ := h₁₂.trans h₂₃
  obtain ⟨hd₂, hq₃₂, _, hmul₃₂, _, _⟩ :=
    (normComp_tameConductor_basic_api M N ℓ n).2.2.2 d₃ d₂ hd₃ h₂₃
  obtain ⟨hd₁, hq₂₁, _, hmul₂₁, _, _⟩ :=
    (normComp_tameConductor_basic_api M N ℓ n).2.2.2 d₂ d₁ hd₂ h₁₂
  obtain ⟨_, hq₃₁, _, hmul₃₁, _, _⟩ :=
    (normComp_tameConductor_basic_api M N ℓ n).2.2.2 d₃ d₁ hd₃ h₁₃
  have hmul_div : (d₃ / d₂) * (d₂ / d₁) = d₃ / d₁ := by
    have hcancel : d₁ * ((d₃ / d₂) * (d₂ / d₁)) = d₁ * (d₃ / d₁) := by
      calc d₁ * ((d₃ / d₂) * (d₂ / d₁))
          = (d₁ * (d₂ / d₁)) * (d₃ / d₂) := by ring
        _ = d₂ * (d₃ / d₂) := by rw [hmul₂₁]
        _ = d₃ := hmul₃₂
        _ = d₁ * (d₃ / d₁) := hmul₃₁.symm
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd₁.2.1) hcancel
  have hcop_q : Nat.Coprime (d₃ / d₂) (d₂ / d₁) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hsqd : Nat.gcd (d₃ / d₂) (d₂ / d₁) * Nat.gcd (d₃ / d₂) (d₂ / d₁) ∣ d₃ / d₁ := by
      rw [← hmul_div]
      exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact hne1 (Nat.isUnit_iff.mp (hq₃₁.1 _ hsqd))
  rw [← hcop_mul (d₃ / d₂) (d₂ / d₁) hq₃₂.2.1 hq₂₁.2.1 hcop_q, hmul_div]

end EulerFactorOperators

/-! ### 3. Telescoping Norm Identities, Galois Equivariance, and Congruence at $q$ -/

section NormCompatibilitySystem

/-- **Telescoping Euler-System Norm Compatibility Across Nested Tame Divisors**:
given an abstract family of $R[G]$-modules $H(r)$ indexed by conductors $r$, transitive
$R[G]$-equivariant norm maps $N_{r/d} : H(r) \to H(d)$ ($d \mid r$), and cohomology classes
$c(r) \in H(r)$ satisfying single-prime norm compatibility
$N_{rq/r}(c(rq)) = P_q(\mathrm{Frob}_q^{-1}) \cdot c(r)$ at every tame prime $q \nmid r$,
the norm along ANY nested pair of tame conductors $d \mid r$ telescopes exactly to
$$N_{r/d}(c(r)) = \Bigl(\prod_{q \mid r/d} P_q(\mathrm{Frob}_q^{-1})\Bigr) \cdot c(d).$$ -/
theorem normComp_telescoping_norm_dvd {R G : Type*} [CommRing R] [CommGroup G]
    (M N₀ ℓ n : ℕ)
    (H : ℕ → Type*) [∀ r, AddCommGroup (H r)]
    [∀ r, Module (MonoidAlgebra R G) (H r)]
    (normMap : ∀ {d r : ℕ}, d ∣ r → H r →ₗ[MonoidAlgebra R G] H d)
    (hN_id : ∀ r, normMap (dvd_refl r) = LinearMap.id)
    (hN_comp : ∀ {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃),
      (normMap h₁₂).comp (normMap h₂₃) = normMap (h₁₂.trans h₂₃))
    (P : ℕ → R[X]) (frob : ℕ → G) (c : ∀ r : ℕ, H r)
    (hnorm : ∀ r q, normCompIsTameConductor M N₀ ℓ n r →
      normCompIsTamePrime M N₀ ℓ n q → ¬ q ∣ r →
      normMap (dvd_mul_right r q) (c (r * q)) = normCompEulerFactorAlg (P q) (frob q) • c r) :
    ∀ {d r : ℕ} (hdr : d ∣ r), normCompIsTameConductor M N₀ ℓ n r →
      normMap hdr (c r) = normCompEulerFactorProd P frob (r / d) • c d := by
  suffices hmain : ∀ k : ℕ, ∀ {d r : ℕ} (hdr : d ∣ r),
      normCompIsTameConductor M N₀ ℓ n r → (r / d).primeFactors.card = k →
      normMap hdr (c r) = normCompEulerFactorProd P frob (r / d) • c d from
    fun {d r} hdr hr ↦ hmain (r / d).primeFactors.card hdr hr rfl
  intro k
  induction k with
  | zero =>
    intro d r hdr hr hcard
    obtain ⟨_, hq_tame, _, hmul, _, _⟩ :=
      (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.2 r d hr hdr
    have hpf_empty : (r / d).primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hq_one : r / d = 1 := by
      have hprod := (normComp_tameConductor_prod_primeFactors M N₀ ℓ n).1 (r / d) hq_tame
      rw [hpf_empty, Finset.prod_empty] at hprod
      exact hprod.1.symm
    have hdeq : d = r := by rw [← hmul, hq_one, mul_one]
    subst hdeq
    rw [hq_one, (normComp_eulerFactorProd_mul_coprime (R := R) P frob).1, one_smul,
      hN_id d, LinearMap.id_apply]
  | succ k ih =>
    intro d r hdr hr hcard
    obtain ⟨_, _, _, hmul, _, _⟩ :=
      (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.2 r d hr hdr
    have hnonempty : (r / d).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hq_mem⟩ := hnonempty
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_quot : q ∣ r / d := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_dvd_r : q ∣ r := by
      rw [← hmul]
      exact dvd_mul_of_dvd_right hq_dvd_quot d
    have hqtame : normCompIsTamePrime M N₀ ℓ n q := hr.2.2 q hqp hq_dvd_r
    let r' : ℕ := r / q
    have hr'_mul : r' * q = r := by
      rw [mul_comm]
      exact Nat.mul_div_cancel' hq_dvd_r
    have hr'_dvd : r' ∣ r := ⟨q, hr'_mul.symm⟩
    obtain ⟨hr'_tame, _, hcop_rq, _, _, _⟩ :=
      (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.2 r r' hr hr'_dvd
    have hnd_q : ¬ q ∣ r' := by
      intro hqr'
      have hsqq : q * q ∣ r := by
        rw [← hr'_mul]
        exact mul_dvd_mul_right hqr' q
      exact hqp.ne_one (Nat.isUnit_iff.mp (hr.1 q hsqq))
    have hd_dvd_r' : d ∣ r' := by
      rcases hq_dvd_quot with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul_q : q * (d * t) = q * r' := by
        calc q * (d * t) = d * (q * t) := by ring
          _ = d * (r / d) := by rw [ht]
          _ = r := hmul
          _ = q * r' := by rw [mul_comm, hr'_mul]
      exact (Nat.eq_of_mul_eq_mul_left hqp.pos hmul_q).symm
    have hquot_mul : (r' / d) * q = r / d := by
      have hcancel : d * ((r' / d) * q) = d * (r / d) := by
        calc d * ((r' / d) * q) = (d * (r' / d)) * q := by ring
          _ = r' * q := by rw [Nat.mul_div_cancel' hd_dvd_r']
          _ = r := hr'_mul
          _ = d * (r / d) := hmul.symm
      have hd_pos : 0 < d := by
        have hd_ne : d ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; exact hr.2.1 hmul.symm
        exact Nat.pos_of_ne_zero hd_ne
      exact Nat.eq_of_mul_eq_mul_left hd_pos hcancel
    have hnd_q_quot : ¬ q ∣ r' / d := by
      intro hq_div
      exact hnd_q (hq_div.trans (Nat.div_dvd_of_dvd hd_dvd_r'))
    obtain ⟨_, hq'_tame, _, _, _, _⟩ :=
      (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.2 r' d hr'_tame hd_dvd_r'
    obtain ⟨hcop_qq', _, hpf_quot⟩ :=
      (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.1 (r' / d) q hq'_tame hqtame hnd_q_quot
    have hq_not_mem : q ∉ (r' / d).primeFactors := by
      intro hm
      exact hnd_q_quot (Nat.dvd_of_mem_primeFactors hm)
    have hcard' : (r' / d).primeFactors.card = k := by
      rw [← hquot_mul, hpf_quot, Finset.card_insert_of_notMem hq_not_mem] at hcard
      omega
    have hcomp_step : normMap hdr (c r) = normMap hd_dvd_r' (normMap hr'_dvd (c r)) := by
      have hc := congrArg (fun f : H r →ₗ[MonoidAlgebra R G] H d ↦ f (c r))
        (hN_comp hd_dvd_r' hr'_dvd)
      exact hc.symm
    have hsingle : normMap hr'_dvd (c r) = normCompEulerFactorAlg (P q) (frob q) • c r' := by
      have haux : ∀ {t : ℕ}, r' * q = t → ∀ (hd : r' ∣ t),
          normMap hd (c t) = normCompEulerFactorAlg (P q) (frob q) • c r' := by
        rintro _ rfl _
        exact hnorm r' q hr'_tame hqtame hnd_q
      exact haux hr'_mul hr'_dvd
    have hih := ih hd_dvd_r' hr'_tame hcard'
    rw [hcomp_step, hsingle, LinearMap.map_smul, hih, smul_smul, ← hquot_mul,
      (normComp_eulerFactorProd_mul_coprime (R := R) P frob).2.2.1
        (r' / d) q hq'_tame.2.1 hqp.ne_zero hcop_qq',
      (normComp_eulerFactorProd_mul_coprime (R := R) P frob).2.1 q hqp, mul_comm]

/-- **Base Norm Descent, Chain Factorization, and Galois Equivariance**:
under single-prime norm compatibility:
1. $N_{r/1}(c(r)) = \bigl(\prod_{q \mid r} P_q(\mathrm{Frob}_q^{-1})\bigr) \cdot c(1)$;
2. for nested tame conductors $d_1 \mid d_2 \mid d_3$,
   $N_{d_2/d_1}(N_{d_3/d_2}(c(d_3))) =
   \bigl(\prod_{q \mid d_3/d_2}\bigr) \bigl(\prod_{q \mid d_2/d_1}\bigr) \cdot c(d_1) =
   \bigl(\prod_{q \mid d_3/d_1}\bigr) \cdot c(d_1)$;
3. for every $g \in G$ and $d \mid r$ tame,
   $N_{r/d}([g] \cdot c(r)) = [g] \cdot N_{r/d}(c(r)) =
   \bigl(\prod_{q \mid r/d} P_q(\mathrm{Frob}_q^{-1})\bigr) \cdot ([g] \cdot c(d))$;
4. if $K \le G$ fixes $c(d)$, then $K$ fixes $N_{r/d}(c(r))$; and if every $\mathrm{Frob}_q$
   ($q \mid r / d$) fixes $c(d)$, then
   $N_{r/d}(c(r)) = \bigl(\prod_{q \mid r/d} P_q(1)\bigr) \cdot c(d)$. -/
theorem normComp_galois_equivariance_and_fixed {R G : Type*} [CommRing R] [CommGroup G]
    (M N₀ ℓ n : ℕ)
    (H : ℕ → Type*) [∀ r, AddCommGroup (H r)]
    [∀ r, Module (MonoidAlgebra R G) (H r)]
    [∀ r, Module R (H r)]
    [∀ r, IsScalarTower R (MonoidAlgebra R G) (H r)]
    (normMap : ∀ {d r : ℕ}, d ∣ r → H r →ₗ[MonoidAlgebra R G] H d)
    (hN_id : ∀ r, normMap (dvd_refl r) = LinearMap.id)
    (hN_comp : ∀ {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃),
      (normMap h₁₂).comp (normMap h₂₃) = normMap (h₁₂.trans h₂₃))
    (P : ℕ → R[X]) (frob : ℕ → G) (c : ∀ r : ℕ, H r)
    (hnorm : ∀ r q, normCompIsTameConductor M N₀ ℓ n r →
      normCompIsTamePrime M N₀ ℓ n q → ¬ q ∣ r →
      normMap (dvd_mul_right r q) (c (r * q)) = normCompEulerFactorAlg (P q) (frob q) • c r) :
    (∀ r, normCompIsTameConductor M N₀ ℓ n r →
      normMap (one_dvd r) (c r) = normCompEulerFactorProd P frob r • c 1) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃),
        normCompIsTameConductor M N₀ ℓ n d₃ →
        normMap h₁₂ (normMap h₂₃ (c d₃)) =
          normCompEulerFactorProd P frob (d₃ / d₂) •
            (normCompEulerFactorProd P frob (d₂ / d₁) • c d₁) ∧
          normMap h₁₂ (normMap h₂₃ (c d₃)) =
            normCompEulerFactorProd P frob (d₃ / d₁) • c d₁) ∧
      (∀ {d r : ℕ} (hdr : d ∣ r), normCompIsTameConductor M N₀ ℓ n r → ∀ g : G,
        normMap hdr (MonoidAlgebra.single g (1 : R) • c r) =
          MonoidAlgebra.single g (1 : R) • normMap hdr (c r) ∧
          normMap hdr (MonoidAlgebra.single g (1 : R) • c r) =
            normCompEulerFactorProd P frob (r / d) •
              (MonoidAlgebra.single g (1 : R) • c d)) ∧
      (∀ {d r : ℕ} (hdr : d ∣ r), normCompIsTameConductor M N₀ ℓ n r →
        (∀ K : Subgroup G, (∀ k ∈ K, MonoidAlgebra.single k (1 : R) • c d = c d) →
          ∀ k ∈ K, MonoidAlgebra.single k (1 : R) • normMap hdr (c r) = normMap hdr (c r)) ∧
        ((∀ q ∈ (r / d).primeFactors,
            MonoidAlgebra.single (frob q) (1 : R) • c d = c d) →
          normMap hdr (c r) = (∏ q ∈ (r / d).primeFactors, (P q).eval 1) • c d)) := by
  have htel : ∀ {d r : ℕ} (hdr : d ∣ r), normCompIsTameConductor M N₀ ℓ n r →
      normMap hdr (c r) = normCompEulerFactorProd P frob (r / d) • c d :=
    fun hdr hr ↦ normComp_telescoping_norm_dvd M N₀ ℓ n H normMap hN_id hN_comp P frob c hnorm
      hdr hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have h := htel (one_dvd r) hr
    rwa [Nat.div_one] at h
  · intro d₁ d₂ d₃ h₁₂ h₂₃ hd₃
    have h13 : normMap h₁₂ (normMap h₂₃ (c d₃)) = normMap (h₁₂.trans h₂₃) (c d₃) :=
      congrArg (fun f : H d₃ →ₗ[MonoidAlgebra R G] H d₁ ↦ f (c d₃)) (hN_comp h₁₂ h₂₃)
    have hprod := (normComp_eulerFactorProd_mul_coprime (R := R) P frob).2.2.2
      M N₀ ℓ n d₁ d₂ d₃ hd₃ h₁₂ h₂₃
    rw [h13, htel (h₁₂.trans h₂₃) hd₃]
    exact ⟨by rw [smul_smul, hprod], rfl⟩
  · intro d r hdr hr g
    have hlin : normMap hdr (MonoidAlgebra.single g (1 : R) • c r) =
        MonoidAlgebra.single g (1 : R) • normMap hdr (c r) := LinearMap.map_smul _ _ _
    refine ⟨hlin, ?_⟩
    rw [hlin, htel hdr hr, smul_smul, mul_comm, ← smul_smul]
  · intro d r hdr hr
    refine ⟨?_, ?_⟩
    · intro K hK k hk
      rw [htel hdr hr, smul_smul, mul_comm, ← smul_smul, hK k hk]
    · intro hfix
      rw [htel hdr hr, normCompEulerFactorProd]
      have hind : ∀ S : Finset ℕ,
          (∀ q ∈ S, MonoidAlgebra.single (frob q) (1 : R) • c d = c d) →
          (∏ q ∈ S, normCompEulerFactorAlg (P q) (frob q)) • c d =
            (∏ q ∈ S, (P q).eval 1) • c d := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _; simp
        | cons q S hqS ihS =>
          intro hS
          rw [Finset.prod_cons, Finset.prod_cons, mul_smul,
            ihS (fun p hp ↦ hS p (Finset.mem_cons_of_mem hp)),
            ← algebraMap_smul (MonoidAlgebra R G) (∏ x ∈ S, (P x).eval 1), smul_smul, mul_comm,
            ← smul_smul,
            (normComp_eulerFactor_tame_specialization (R := R) (G := G) (M := H d)
              0 0 0 0 0 0 0 (frob q) (P q)).2.2.2.1 (c d) (hS q (Finset.mem_cons_self q S)),
            algebraMap_smul, smul_smul, mul_comm]
      exact hind (r / d).primeFactors hfix

/-- **Cyclic Trace Congruence at $q$ Modulo $(\sigma_q - 1)$**:
in a cyclic step $K(rq)/K(r)$ with generator $\sigma_q$ of order dividing $d_q$, the group-ring
norm $N_q = \sum_{i=0}^{d_q - 1} [\sigma_q^i]$ and derivative
$D_q = \sum_{i=0}^{d_q - 1} i [\sigma_q^i]$ satisfy
$([\sigma_q] - 1) D_q = d_q - N_q$, so whenever $\mathrm{Res}(N_{rq/r}(x)) = N_q \cdot x$ and
$N_{rq/r}(c(rq)) = P_q(\mathrm{Frob}_q^{-1}) \cdot c(r)$:
1. $d_q \cdot c(rq) - \mathrm{Res}(P_q(\mathrm{Frob}_q^{-1}) \cdot c(r)) =
   ([\sigma_q] - 1) \cdot (D_q \cdot c(rq)) \in ([\sigma_q] - 1) \cdot H(rq)$;
2. if $d_q$ is a unit $u \in R^\times$ (in particular if $(d_q : R) = 1$), then
   $c(rq) \equiv u^{-1} \mathrm{Res}(P_q(\mathrm{Frob}_q^{-1}) \cdot c(r))
   \pmod{[\sigma_q] - 1}$. -/
theorem normComp_cyclic_trace_congruence_at_q {R G : Type*} [CommRing R] [CommGroup G]
    {Hr Hrq : Type*} [AddCommGroup Hr] [Module (MonoidAlgebra R G) Hr]
    [AddCommGroup Hrq] [Module (MonoidAlgebra R G) Hrq]
    [Module R Hrq] [IsScalarTower R (MonoidAlgebra R G) Hrq]
    (normStep : Hrq →ₗ[MonoidAlgebra R G] Hr)
    (resStep : Hr →ₗ[MonoidAlgebra R G] Hrq)
    (P_q : R[X]) (frob_q σ_q : G) (d_q : ℕ) (hσ : σ_q ^ d_q = 1)
    (cr : Hr) (crq : Hrq)
    (htrace : ∀ x : Hrq, resStep (normStep x) =
      (∑ i ∈ Finset.range d_q, MonoidAlgebra.single (σ_q ^ i) (1 : R)) • x)
    (hnorm : normStep crq = normCompEulerFactorAlg P_q frob_q • cr) :
    let Nq : MonoidAlgebra R G :=
      ∑ i ∈ Finset.range d_q, MonoidAlgebra.single (σ_q ^ i) (1 : R)
    let Dq : MonoidAlgebra R G :=
      ∑ i ∈ Finset.range d_q, MonoidAlgebra.single (σ_q ^ i) (i : R)
    let augQ : Ideal (MonoidAlgebra R G) := Ideal.span {MonoidAlgebra.single σ_q (1 : R) - 1}
    (MonoidAlgebra.single σ_q (1 : R) - 1) * Dq = (d_q : R) • (1 : MonoidAlgebra R G) - Nq ∧
      (d_q : R) • crq - resStep (normCompEulerFactorAlg P_q frob_q • cr) =
        (MonoidAlgebra.single σ_q (1 : R) - 1) • (Dq • crq) ∧
      (d_q : R) • crq - resStep (normCompEulerFactorAlg P_q frob_q • cr) ∈
        augQ • (⊤ : Submodule (MonoidAlgebra R G) Hrq) ∧
      (∀ u : Rˣ, (u : R) = (d_q : R) →
        crq - ((u⁻¹ : Rˣ) : R) • resStep (normCompEulerFactorAlg P_q frob_q • cr) ∈
          augQ • (⊤ : Submodule (MonoidAlgebra R G) Hrq)) ∧
      ((d_q : R) = 1 →
        crq - resStep (normCompEulerFactorAlg P_q frob_q • cr) ∈
          augQ • (⊤ : Submodule (MonoidAlgebra R G) Hrq)) := by
  dsimp only
  set Nq : MonoidAlgebra R G :=
    ∑ i ∈ Finset.range d_q, MonoidAlgebra.single (σ_q ^ i) (1 : R)
  set Dq : MonoidAlgebra R G :=
    ∑ i ∈ Finset.range d_q, MonoidAlgebra.single (σ_q ^ i) (i : R)
  set augQ : Ideal (MonoidAlgebra R G) := Ideal.span {MonoidAlgebra.single σ_q (1 : R) - 1}
  have htel : (MonoidAlgebra.single σ_q (1 : R) - 1) * Dq =
      (d_q : R) • (1 : MonoidAlgebra R G) - Nq := by
    cases d_q with
    | zero => simp [Nq, Dq]
    | succ m =>
      rw [sub_mul, one_mul]
      simp only [Nq, Dq]
      rw [Finset.mul_sum]
      have hL : (∑ i ∈ Finset.range (m + 1),
          MonoidAlgebra.single σ_q (1 : R) * MonoidAlgebra.single (σ_q ^ i) (i : R)) =
          (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (i : R)) +
            MonoidAlgebra.single (1 : G) (m : R) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ']
        · rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ', hσ]
      have hR : (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (σ_q ^ i) (i : R)) =
          ∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) ((i : R) + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, MonoidAlgebra.single_zero, add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_succ]
      have hN : (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (σ_q ^ i) (1 : R)) =
          (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (1 : R)) +
            MonoidAlgebra.single (1 : G) (1 : R) := by
        rw [Finset.sum_range_succ', pow_zero]
      have hdiff :
          (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (i : R)) -
            (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) ((i : R) + 1)) =
          -(∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (1 : R)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← MonoidAlgebra.single_neg, ← MonoidAlgebra.single_sub]
        congr 1
        ring
      have hone_smul : ((m + 1 : ℕ) : R) • (1 : MonoidAlgebra R G) =
          MonoidAlgebra.single (1 : G) (m : R) + MonoidAlgebra.single (1 : G) (1 : R) := by
        rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, Nat.cast_succ,
          MonoidAlgebra.single_add]
      rw [hL, hR, hN, hone_smul]
      calc (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (i : R)) +
              MonoidAlgebra.single (1 : G) (m : R) -
              (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) ((i : R) + 1))
          = ((∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (i : R)) -
              (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) ((i : R) + 1))) +
              MonoidAlgebra.single (1 : G) (m : R) := by abel
        _ = -(∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (1 : R)) +
              MonoidAlgebra.single (1 : G) (m : R) := by rw [hdiff]
        _ = MonoidAlgebra.single (1 : G) (m : R) + MonoidAlgebra.single (1 : G) (1 : R) -
              ((∑ i ∈ Finset.range m, MonoidAlgebra.single (σ_q ^ (i + 1)) (1 : R)) +
                MonoidAlgebra.single (1 : G) (1 : R)) := by abel
  have hact : (d_q : R) • crq - resStep (normCompEulerFactorAlg P_q frob_q • cr) =
      (MonoidAlgebra.single σ_q (1 : R) - 1) • (Dq • crq) := by
    rw [← hnorm, htrace crq, smul_smul, htel, sub_smul, smul_assoc, one_smul]
  have hmem : (d_q : R) • crq - resStep (normCompEulerFactorAlg P_q frob_q • cr) ∈
      augQ • (⊤ : Submodule (MonoidAlgebra R G) Hrq) := by
    rw [hact]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  refine ⟨htel, hact, hmem, ?_, ?_⟩
  · intro u hu
    have hsmul : ((u⁻¹ : Rˣ) : R) •
        ((d_q : R) • crq - resStep (normCompEulerFactorAlg P_q frob_q • cr)) =
        crq - ((u⁻¹ : Rˣ) : R) • resStep (normCompEulerFactorAlg P_q frob_q • cr) := by
      rw [smul_sub, smul_smul, ← hu, Units.inv_mul, one_smul]
    rw [← hsmul]
    exact Submodule.smul_of_tower_mem _ ((u⁻¹ : Rˣ) : R) hmem
  · intro hd1
    simpa [hd1] using hmem

private lemma normComp_single_pow_sub_one_mem_span {R G : Type*} [CommRing R] [CommGroup G]
    (σ : G) (k : ℕ) :
    MonoidAlgebra.single (σ ^ k) (1 : R) - 1 ∈
      Ideal.span {MonoidAlgebra.single σ (1 : R) - 1} := by
  induction k with
  | zero => simp [MonoidAlgebra.one_def]
  | succ k ih =>
    have hdecomp : MonoidAlgebra.single (σ ^ (k + 1)) (1 : R) - 1 =
        MonoidAlgebra.single (σ ^ k) (1 : R) * (MonoidAlgebra.single σ (1 : R) - 1) +
          (MonoidAlgebra.single (σ ^ k) (1 : R) - 1) := by
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, pow_succ]
      abel
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) ih

private lemma normComp_single_zpow_sub_one_mem_span {R G : Type*} [CommRing R] [CommGroup G]
    (σ : G) (k : ℤ) :
    MonoidAlgebra.single (σ ^ k) (1 : R) - 1 ∈
      Ideal.span {MonoidAlgebra.single σ (1 : R) - 1} := by
  cases k with
  | ofNat n =>
    simpa using normComp_single_pow_sub_one_mem_span (R := R) σ n
  | negSucc n =>
    have hpos := normComp_single_pow_sub_one_mem_span (R := R) σ (n + 1)
    have hmul : -MonoidAlgebra.single (σ ^ Int.negSucc n) (1 : R) *
        (MonoidAlgebra.single (σ ^ (n + 1)) (1 : R) - 1) =
        MonoidAlgebra.single (σ ^ Int.negSucc n) (1 : R) - 1 := by
      rw [neg_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, zpow_negSucc,
        inv_mul_cancel, ← MonoidAlgebra.one_def]
      abel
    rw [← hmul]
    exact Ideal.mul_mem_left _ _ hpos

/-- **Group-Ring Augmentation Congruence at $q$: $c(rq) \equiv P_q(\mathrm{Frob}_q^{-1}) c(r)
\pmod{\sigma_q - 1}$**:
for an idempotent Galois projection $\pi_q : G \to G$ ($\pi_q \circ \pi_q = \pi_q$) whose kernel
is cyclic generated by $\sigma_q$, the induced group-ring norm homomorphism
$\pi_q^* : R[G] \to R[G]$ has exact kernel $(\sigma_q - 1) \subset R[G]$. Consequently, every
group-ring Euler system satisfying $\pi_q^*(c(rq)) = P_q(\mathrm{Frob}_q^{-1}) c(r)$ with
$\pi_q^*(c(r)) = c(r)$ and $\pi_q(\mathrm{Frob}_q) = \mathrm{Frob}_q$ satisfies the exact
congruence
$$c(rq) - P_q(\mathrm{Frob}_q^{-1}) \cdot c(r) \in (\sigma_q - 1) R[G].$$ -/
theorem normComp_groupRing_augmentation_congruence_at_q {R G : Type*} [CommRing R] [CommGroup G]
    (π_q : G →* G) (hπ_idem : ∀ g : G, π_q (π_q g) = π_q g)
    (σ_q : G) (hker : π_q.ker = Subgroup.zpowers σ_q) :
    let πAlg : MonoidAlgebra R G →+* MonoidAlgebra R G := MonoidAlgebra.mapDomainRingHom R π_q
    RingHom.ker πAlg = Ideal.span {MonoidAlgebra.single σ_q (1 : R) - 1} ∧
      (∀ (P_q : R[X]) (frob_q : G) (cr crq : MonoidAlgebra R G),
        π_q frob_q = frob_q → πAlg cr = cr →
        πAlg crq = normCompEulerFactorAlg P_q frob_q * cr →
        crq - normCompEulerFactorAlg P_q frob_q * cr ∈
          Ideal.span {MonoidAlgebra.single σ_q (1 : R) - 1}) := by
  dsimp only
  set πAlg : MonoidAlgebra R G →+* MonoidAlgebra R G := MonoidAlgebra.mapDomainRingHom R π_q
  have hσ_ker : π_q σ_q = 1 := by
    have hmem : σ_q ∈ π_q.ker := by rw [hker]; exact Subgroup.mem_zpowers σ_q
    exact hmem
  have hker_eq : RingHom.ker πAlg = Ideal.span {MonoidAlgebra.single σ_q (1 : R) - 1} := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hsub : x = x - πAlg x := by rw [hx, sub_zero]
      rw [hsub]
      clear hx hsub
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b iha ihb =>
        have hlin : (a + b) - πAlg (a + b) = (a - πAlg a) + (b - πAlg b) := by
          rw [map_add]; abel
        rw [hlin]
        exact Ideal.add_mem _ iha ihb
      | single g a =>
        have hpi : πAlg (MonoidAlgebra.single g a) = MonoidAlgebra.single (π_q g) a := by
          simp [πAlg, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rw [hpi]
        have hquot_ker : g * (π_q g)⁻¹ ∈ π_q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_idem g, mul_inv_cancel]
        rw [hker] at hquot_ker
        rcases Subgroup.mem_zpowers_iff.mp hquot_ker with ⟨k, hk⟩
        have hg_eq : g = π_q g * σ_q ^ k := by
          rw [hk, mul_comm, inv_mul_cancel_right]
        have hfact : MonoidAlgebra.single g a - MonoidAlgebra.single (π_q g) a =
            MonoidAlgebra.single (π_q g) a * (MonoidAlgebra.single (σ_q ^ k) (1 : R) - 1) := by
          rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, ← hg_eq]
        rw [hfact]
        exact Ideal.mul_mem_left _ _ (normComp_single_zpow_sub_one_mem_span (R := R) σ_q k)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one]
      have h1 : πAlg (MonoidAlgebra.single σ_q (1 : R)) = 1 := by
        simp [πAlg, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, hσ_ker,
          MonoidAlgebra.one_def]
      rw [h1, sub_self]
  refine ⟨hker_eq, ?_⟩
  intro P_q frob_q cr crq hfrob hcr hnorm
  have hP_fix : πAlg (normCompEulerFactorAlg P_q frob_q) =
      normCompEulerFactorAlg P_q frob_q := by
    clear hnorm
    induction P_q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [normCompEulerFactorAlg, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial k c =>
      simp only [normCompEulerFactorAlg, aeval_monomial, normComp_single_one_pow,
        normComp_algebraMap_mul_single, πAlg, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, map_pow, map_inv, hfrob]
  rw [← hker_eq, RingHom.mem_ker, map_sub, map_mul, hP_fix, hcr, hnorm, sub_self]

end NormCompatibilitySystem

/-! ### 4. Zero-Hypothesis Ground Realizations ($\ell = 11$, $q \in \{23, 67\}$) & Sharpness -/

section GroundAndSharpness

/-- Concrete abelian tame Galois group $(\mathbb{Z}/11\mathbb{Z}) \times (\mathbb{Z}/11\mathbb{Z})$
for the $\ell = 11$, $q \in \{23, 67\}$ ground realization. -/
abbrev normCompG11 : Type := Multiplicative (ZMod 11) × Multiplicative (ZMod 11)

/-- Projection onto the first cyclic factor $\mathbb{Z}/11\mathbb{Z}$ of `normCompG11`. -/
@[expose]
def normCompProjFirst : normCompG11 →* normCompG11 where
  toFun g := (g.1, 1)
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- Projection onto the second cyclic factor $\mathbb{Z}/11\mathbb{Z}$ of `normCompG11`. -/
@[expose]
def normCompProjSecond : normCompG11 →* normCompG11 where
  toFun g := (1, g.2)
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- Trivial projection to the base group $1 \le$ `normCompG11`. -/
@[expose]
def normCompProjBase : normCompG11 →* normCompG11 where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

/-- Pointwise evaluation of `normCompProjFirst`. -/
@[simp]
theorem normComp_projFirst_apply (g : normCompG11) : normCompProjFirst g = (g.1, 1) :=
  rfl

/-- Pointwise evaluation of `normCompProjSecond`. -/
@[simp]
theorem normComp_projSecond_apply (g : normCompG11) : normCompProjSecond g = (1, g.2) :=
  rfl

/-- Pointwise evaluation of `normCompProjBase`. -/
@[simp]
theorem normComp_projBase_apply (g : normCompG11) : normCompProjBase g = 1 :=
  rfl

private lemma normComp_projFirst_ker :
    normCompProjFirst.ker =
      Subgroup.zpowers ((1, Multiplicative.ofAdd (1 : ZMod 11)) : normCompG11) := by
  ext ⟨a, b⟩
  simp only [MonoidHom.mem_ker, normCompProjFirst, MonoidHom.coe_mk, OneHom.coe_mk,
    Prod.ext_iff, Prod.fst_one, Prod.snd_one, and_true, Subgroup.mem_zpowers_iff]
  constructor
  · intro ha
    refine ⟨(Multiplicative.toAdd b).val, ?_, ?_⟩
    · simp [ha]
    · change Multiplicative.ofAdd ((Multiplicative.toAdd b).val • (1 : ZMod 11)) = b
      simp [nsmul_eq_mul]
  · rintro ⟨k, hk1, _⟩
    simpa using hk1.symm

private lemma normComp_projSecond_ker :
    normCompProjSecond.ker =
      Subgroup.zpowers ((Multiplicative.ofAdd (1 : ZMod 11), 1) : normCompG11) := by
  ext ⟨a, b⟩
  simp only [MonoidHom.mem_ker, normCompProjSecond, MonoidHom.coe_mk, OneHom.coe_mk,
    Prod.ext_iff, Prod.fst_one, Prod.snd_one, true_and, Subgroup.mem_zpowers_iff]
  constructor
  · intro hb
    refine ⟨(Multiplicative.toAdd a).val, ?_, ?_⟩
    · change Multiplicative.ofAdd ((Multiplicative.toAdd a).val • (1 : ZMod 11)) = a
      simp [nsmul_eq_mul]
    · simp [hb]
  · rintro ⟨k, _, hk2⟩
    simpa using hk2.symm

/-- **Zero-Hypothesis Ground Realization at $\ell = 11$, $q \in \{23, 67\}$**:
verifies that $23 \equiv 67 \equiv 1 \pmod{11}$ are tame primes away from $3 \cdot 5 \cdot 11$
with squarefree tame conductor $r = 23 \cdot 67 = 1541$, constructs a genuine nonzero
norm-compatible system across all four divisors $\{1, 23, 67, 1541\}$ over
$(\mathbb{Z}/11\mathbb{Z})[G]$ ($G = \mathbb{Z}/11\mathbb{Z} \times \mathbb{Z}/11\mathbb{Z}$)
combining a degree-two Euler factor $P_{23}(X) = 1 - 3 X + 23^2 X^2$ with a cyclotomic Euler
factor $P_{67}(X) = 1 - 4 \cdot 67^{-1} X$, and certifies single-prime norms, exact telescoping
at $r = 1541$, nonvanishing of the base norm, exact congruences modulo $(\sigma_q - 1)$, and
linear Euler-factor splitting $(1 - 2 X)(1 - 6 X) = 1 - 8 X + 23^2 X^2$ in
$(\mathbb{Z}/11\mathbb{Z})[X]$. -/
theorem normComp_ground_ell11_q23_q67 :
    Nat.Prime 11 ∧
      normCompIsTamePrime 3 5 11 1 23 ∧
      normCompIsTamePrime 3 5 11 1 67 ∧
      normCompIsTameConductor 3 5 11 1 1541 ∧
      (1541 : ℕ).primeFactors = {23, 67} ∧
      (normCompEulerFactorPoly (8 : ZMod 11) 23 2 =
        (1 - Polynomial.C (2 : ZMod 11) * Polynomial.X) *
          (1 - Polynomial.C (6 : ZMod 11) * Polynomial.X)) ∧
      (let P23 : (ZMod 11)[X] := normCompEulerFactorPoly (3 : ZMod 11) 23 2
       let P67 : (ZMod 11)[X] := normCompCyclotomicEulerPoly (4 : ZMod 11) (1 : ZMod 11)
       let σ23 : normCompG11 := (Multiplicative.ofAdd (1 : ZMod 11), 1)
       let σ67 : normCompG11 := (1, Multiplicative.ofAdd (1 : ZMod 11))
       let frob23 : normCompG11 := (1, 1)
       let frob67 : normCompG11 := (1, 1)
       let e23 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P23 frob23
       let e67 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P67 frob67
       let c1 : MonoidAlgebra (ZMod 11) normCompG11 := 1
       let c23 : MonoidAlgebra (ZMod 11) normCompG11 :=
         e23 * c1 + (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1)
       let c67 : MonoidAlgebra (ZMod 11) normCompG11 :=
         e67 * c1 + (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1)
       let c1541 : MonoidAlgebra (ZMod 11) normCompG11 :=
         e67 * c23 + e23 * (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1) +
           (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) *
             (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1)
       let π23 := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjSecond
       let π67 := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjFirst
       let πBase := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjBase
       c1 ≠ 0 ∧ c23 ≠ 0 ∧ c67 ≠ 0 ∧ c1541 ≠ 0 ∧
         π23 c23 = e23 * c1 ∧
         π67 c67 = e67 * c1 ∧
         π67 c1541 = e67 * c23 ∧
         π23 c1541 = e23 * c67 ∧
         πBase c1541 = e23 * e67 * c1 ∧
         πBase c1541 ≠ 0 ∧
         c1541 - e67 * c23 ∈ Ideal.span {MonoidAlgebra.single σ67 (1 : ZMod 11) - 1} ∧
         c1541 - e23 * c67 ∈ Ideal.span {MonoidAlgebra.single σ23 (1 : ZMod 11) - 1}) := by
  have h11 : Nat.Prime 11 := by decide
  have h23 : normCompIsTamePrime 3 5 11 1 23 := ⟨by decide, by decide, by decide⟩
  have h67 : normCompIsTamePrime 3 5 11 1 67 := ⟨by decide, by decide, by decide⟩
  have hcond23 := (normComp_tameConductor_basic_api 3 5 11 1).2.1 23 h23
  have hnd : ¬ (67 ∣ 23) := by decide
  obtain ⟨_, hcond1541, hpf1541⟩ :=
    (normComp_tameConductor_basic_api 3 5 11 1).2.2.1 23 67 hcond23 h67 hnd
  have hpf_eq : (1541 : ℕ).primeFactors = {23, 67} := by
    have hmul : 23 * 67 = 1541 := by norm_num
    rw [← hmul, hpf1541, (by decide : Nat.Prime 23).primeFactors, Finset.pair_comm]
  have hsplit : normCompEulerFactorPoly (8 : ZMod 11) 23 2 =
      (1 - Polynomial.C (2 : ZMod 11) * Polynomial.X) *
        (1 - Polynomial.C (6 : ZMod 11) * Polynomial.X) :=
    ((normComp_eulerFactorAlg_spec (R := ZMod 11) (G := normCompG11)
      8 0 0 23 2 1 1 1).2.2.2.2 2 6 (by decide) (by decide)).1
  refine ⟨h11, h23, h67, by simpa using hcond1541, hpf_eq, hsplit, ?_⟩
  dsimp only
  set P23 : (ZMod 11)[X] := normCompEulerFactorPoly (3 : ZMod 11) 23 2
  set P67 : (ZMod 11)[X] := normCompCyclotomicEulerPoly (4 : ZMod 11) (1 : ZMod 11)
  set σ23 : normCompG11 := (Multiplicative.ofAdd (1 : ZMod 11), 1)
  set σ67 : normCompG11 := (1, Multiplicative.ofAdd (1 : ZMod 11))
  set e23 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P23 1
  set e67 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P67 1
  set c1 : MonoidAlgebra (ZMod 11) normCompG11 := 1
  set c23 : MonoidAlgebra (ZMod 11) normCompG11 :=
    e23 * c1 + (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1)
  set c67 : MonoidAlgebra (ZMod 11) normCompG11 :=
    e67 * c1 + (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1)
  set c1541 : MonoidAlgebra (ZMod 11) normCompG11 :=
    e67 * c23 + e23 * (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1) +
      (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) *
        (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1)
  set π23 := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjSecond
  set π67 := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjFirst
  set πBase := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjBase
  have he23_val : e23 = MonoidAlgebra.single (1 : normCompG11) (10 : ZMod 11) := by
    have hspec := (normComp_eulerFactorAlg_spec (R := ZMod 11) (G := normCompG11)
      (3 : ZMod 11) 0 0 23 2 (1 : normCompG11) 1 1).1
    change e23 = _ at hspec
    rw [hspec, inv_one, one_pow, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub,
      ← MonoidAlgebra.single_add]
    rfl
  have he67_val : e67 = MonoidAlgebra.single (1 : normCompG11) (8 : ZMod 11) := by
    have hspec := (normComp_eulerFactorAlg_spec (R := ZMod 11) (G := normCompG11)
      0 (4 : ZMod 11) (1 : ZMod 11) 0 0 (1 : normCompG11) 1 1).2.1
    change e67 = _ at hspec
    rw [hspec, inv_one, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub]
    rfl
  have hπ23_single : ∀ g a, π23 (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (normCompProjSecond g) a := fun g a ↦ by
    simp [π23, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have hπ67_single : ∀ g a, π67 (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (normCompProjFirst g) a := fun g a ↦ by
    simp [π67, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have hπB_single : ∀ g a, πBase (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (1 : normCompG11) a := fun g a ↦ by
    simp [πBase, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      normCompProjBase]
  have hπ23_σ23 : π23 (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) = 0 := by
    rw [map_sub, map_one, hπ23_single]
    change MonoidAlgebra.single (1 : normCompG11) (1 : ZMod 11) - 1 = 0
    rw [← MonoidAlgebra.one_def, sub_self]
  have hπ67_σ67 : π67 (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1) = 0 := by
    rw [map_sub, map_one, hπ67_single]
    change MonoidAlgebra.single (1 : normCompG11) (1 : ZMod 11) - 1 = 0
    rw [← MonoidAlgebra.one_def, sub_self]
  have hπ23_σ67 : π23 (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1) =
      MonoidAlgebra.single σ67 (1 : ZMod 11) - 1 := by
    rw [map_sub, map_one, hπ23_single]; rfl
  have hπ67_σ23 : π67 (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) =
      MonoidAlgebra.single σ23 (1 : ZMod 11) - 1 := by
    rw [map_sub, map_one, hπ67_single]; rfl
  have hπ23_e23 : π23 e23 = e23 := by rw [he23_val, hπ23_single]; rfl
  have hπ23_e67 : π23 e67 = e67 := by rw [he67_val, hπ23_single]; rfl
  have hπ67_e23 : π67 e23 = e23 := by rw [he23_val, hπ67_single]; rfl
  have hπ67_e67 : π67 e67 = e67 := by rw [he67_val, hπ67_single]; rfl
  have hπB_σ23 : πBase (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) = 0 := by
    rw [map_sub, map_one, hπB_single, ← MonoidAlgebra.one_def, sub_self]
  have hπB_σ67 : πBase (MonoidAlgebra.single σ67 (1 : ZMod 11) - 1) = 0 := by
    rw [map_sub, map_one, hπB_single, ← MonoidAlgebra.one_def, sub_self]
  have hπB_e23 : πBase e23 = e23 := by rw [he23_val, hπB_single]
  have hπB_e67 : πBase e67 = e67 := by rw [he67_val, hπB_single]
  have hn23 : π23 c23 = e23 * c1 := by
    simp only [c23, map_add, map_mul, hπ23_e23, map_one, hπ23_σ23, add_zero, c1]
  have hn67 : π67 c67 = e67 * c1 := by
    simp only [c67, map_add, map_mul, hπ67_e67, map_one, hπ67_σ67, add_zero, c1]
  have hn1541_23 : π67 c1541 = e67 * c23 := by
    have hπ67_c23 : π67 c23 = c23 := by
      simp only [c23, map_add, map_mul, hπ67_e23, map_one, hπ67_σ23, c1]
    simp only [c1541, map_add, map_mul, hπ67_e67, hπ67_c23, hπ67_e23, hπ67_σ67, mul_zero, add_zero]
  have hn1541_67 : π23 c1541 = e23 * c67 := by
    simp only [c1541, map_add, map_mul, hπ23_e67, hn23, hπ23_e23, hπ23_σ67, hπ23_σ23, zero_mul,
      add_zero, c67]
    ring
  have hnBase : πBase c1541 = e23 * e67 * c1 := by
    have hπB_c23 : πBase c23 = e23 * c1 := by
      simp only [c23, map_add, map_mul, hπB_e23, map_one, hπB_σ23, add_zero, c1]
    simp only [c1541, map_add, map_mul, hπB_e67, hπB_c23, hπB_e23, hπB_σ67, mul_zero, add_zero, c1]
    ring
  have haug_ne : ∀ a : ZMod 11, a ≠ 0 →
      MonoidAlgebra.single (1 : normCompG11) a ≠ 0 := by
    intro a ha h0
    have h1 := congrArg (MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod 11))
      (1 : normCompG11 →* ZMod 11) (fun _ _ ↦ Commute.all _ _)) h0
    simp only [MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply, mul_one,
      map_zero] at h1
    exact ha h1
  have hbase_ne : πBase c1541 ≠ 0 := by
    rw [hnBase, he23_val, he67_val, mul_one, MonoidAlgebra.single_mul_single, one_mul]
    exact haug_ne ((10 : ZMod 11) * 8) (by decide)
  have hc1_ne : c1 ≠ 0 := by
    rw [show c1 = MonoidAlgebra.single (1 : normCompG11) (1 : ZMod 11) from MonoidAlgebra.one_def]
    exact haug_ne 1 (by decide)
  have hc1541_ne : c1541 ≠ 0 := fun h0 ↦ hbase_ne (by rw [h0, map_zero])
  have hπB_comp_67 : ∀ x, πBase (π67 x) = πBase x := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | single g a => rw [hπ67_single, hπB_single, hπB_single]
  have hπB_comp_23 : ∀ x, πBase (π23 x) = πBase x := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | single g a => rw [hπ23_single, hπB_single, hπB_single]
  have hc23_ne : c23 ≠ 0 := fun h0 ↦ by
    have h1 := hn1541_23
    rw [h0, mul_zero] at h1
    exact hbase_ne (by rw [← hπB_comp_67 c1541, h1, map_zero])
  have hc67_ne : c67 ≠ 0 := fun h0 ↦ by
    have h1 := hn1541_67
    rw [h0, mul_zero] at h1
    exact hbase_ne (by rw [← hπB_comp_23 c1541, h1, map_zero])
  have hπ67_c23_fix : π67 c23 = c23 := by
    simp only [c23, map_add, map_mul, hπ67_e23, map_one, hπ67_σ23, c1]
  have hπ23_c67_fix : π23 c67 = c67 := by
    simp only [c67, map_add, map_mul, hπ23_e67, map_one, hπ23_σ67, c1]
  have hcong67 : c1541 - e67 * c23 ∈
      Ideal.span {MonoidAlgebra.single σ67 (1 : ZMod 11) - 1} :=
    (normComp_groupRing_augmentation_congruence_at_q (R := ZMod 11)
      normCompProjFirst (fun g ↦ by ext <;> simp [normCompProjFirst])
      σ67 normComp_projFirst_ker).2 P67 1 c23 c1541 rfl hπ67_c23_fix hn1541_23
  have hcong23 : c1541 - e23 * c67 ∈
      Ideal.span {MonoidAlgebra.single σ23 (1 : ZMod 11) - 1} :=
    (normComp_groupRing_augmentation_congruence_at_q (R := ZMod 11)
      normCompProjSecond (fun g ↦ by ext <;> simp [normCompProjSecond])
      σ23 normComp_projSecond_ker).2 P23 1 c67 c1541 rfl hπ23_c67_fix hn1541_67
  exact ⟨hc1_ne, hc23_ne, hc67_ne, hc1541_ne, hn23, hn67, hn1541_23, hn1541_67, hnBase, hbase_ne,
    hcong67, hcong23⟩

/-- **Sharpness Suite for Tame-Conductor Euler-System Norm Compatibility**:
proves four sharp obstructions at $\ell = 11$:
1. non-tame primes ($q = 13 \not\equiv 1 \pmod{11}$ and $q = 11$ not coprime to
   $3 \cdot 5 \cdot 11$) fail `normCompIsTamePrime`;
2. non-squarefree conductors ($r = 23^2 = 529$) fail `normCompIsTameConductor` even though $23$ is
   tame;
3. perturbing $c(23)$ by a unit outside $\ker(\pi_{23}^*)$ breaks both single-prime norm
   compatibility and the congruence modulo $(\sigma_{23} - 1)$;
4. changing the Euler coefficient $a_{23}$ from $3$ to $4$ breaks both the single-prime norm at
   $23$ and the telescoping norm at $r = 1541$. -/
theorem normComp_sharpness_suite :
    ¬ normCompIsTamePrime 3 5 11 1 13 ∧
      ¬ normCompIsTamePrime 3 5 11 1 11 ∧
      ¬ normCompIsTameConductor 3 5 11 1 529 ∧
      (let P23 : (ZMod 11)[X] := normCompEulerFactorPoly (3 : ZMod 11) 23 2
       let P23' : (ZMod 11)[X] := normCompEulerFactorPoly (4 : ZMod 11) 23 2
       let P67 : (ZMod 11)[X] := normCompCyclotomicEulerPoly (4 : ZMod 11) (1 : ZMod 11)
       let σ23 : normCompG11 := (Multiplicative.ofAdd (1 : ZMod 11), 1)
       let e23 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P23 1
       let e23' : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P23' 1
       let e67 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P67 1
       let π23 := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjSecond
       let c23_bad : MonoidAlgebra (ZMod 11) normCompG11 :=
         e23 + (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) + 1
       π23 c23_bad ≠ e23 * 1 ∧
         c23_bad - e23 * 1 ∉ Ideal.span {MonoidAlgebra.single σ23 (1 : ZMod 11) - 1} ∧
         e23 ≠ e23' ∧
         e23 * e67 ≠ e23' * e67) := by
  have h13 : ¬ normCompIsTamePrime 3 5 11 1 13 :=
    fun h ↦ (by decide : ¬ (13 ≡ 1 [MOD 11 ^ 1])) h.2.2
  have h11 : ¬ normCompIsTamePrime 3 5 11 1 11 :=
    fun h ↦ (by decide : ¬ Nat.Coprime 11 (3 * 5 * 11)) h.2.1
  have h529 : ¬ normCompIsTameConductor 3 5 11 1 529 := fun h ↦ by
    have hsq : 23 * 23 ∣ 529 := by decide
    have hu : IsUnit (23 : ℕ) := h.1 23 hsq
    exact (by decide : ¬ IsUnit (23 : ℕ)) hu
  refine ⟨h13, h11, h529, ?_⟩
  dsimp only
  set P23 : (ZMod 11)[X] := normCompEulerFactorPoly (3 : ZMod 11) 23 2
  set P23' : (ZMod 11)[X] := normCompEulerFactorPoly (4 : ZMod 11) 23 2
  set P67 : (ZMod 11)[X] := normCompCyclotomicEulerPoly (4 : ZMod 11) (1 : ZMod 11)
  set σ23 : normCompG11 := (Multiplicative.ofAdd (1 : ZMod 11), 1)
  set e23 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P23 1
  set e23' : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P23' 1
  set e67 : MonoidAlgebra (ZMod 11) normCompG11 := normCompEulerFactorAlg P67 1
  set π23 := MonoidAlgebra.mapDomainRingHom (ZMod 11) normCompProjSecond
  set c23_bad : MonoidAlgebra (ZMod 11) normCompG11 :=
    e23 + (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) + 1
  have he23_val : e23 = MonoidAlgebra.single (1 : normCompG11) (10 : ZMod 11) := by
    have hspec := (normComp_eulerFactorAlg_spec (R := ZMod 11) (G := normCompG11)
      (3 : ZMod 11) 0 0 23 2 (1 : normCompG11) 1 1).1
    change e23 = _ at hspec
    rw [hspec, inv_one, one_pow, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub,
      ← MonoidAlgebra.single_add]
    rfl
  have he23'_val : e23' = MonoidAlgebra.single (1 : normCompG11) (9 : ZMod 11) := by
    have hspec := (normComp_eulerFactorAlg_spec (R := ZMod 11) (G := normCompG11)
      (4 : ZMod 11) 0 0 23 2 (1 : normCompG11) 1 1).1
    change e23' = _ at hspec
    rw [hspec, inv_one, one_pow, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub,
      ← MonoidAlgebra.single_add]
    rfl
  have he67_val : e67 = MonoidAlgebra.single (1 : normCompG11) (8 : ZMod 11) := by
    have hspec := (normComp_eulerFactorAlg_spec (R := ZMod 11) (G := normCompG11)
      0 (4 : ZMod 11) (1 : ZMod 11) 0 0 (1 : normCompG11) 1 1).2.1
    change e67 = _ at hspec
    rw [hspec, inv_one, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub]
    rfl
  have hπ23_single : ∀ g a, π23 (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (normCompProjSecond g) a := fun g a ↦ by
    simp [π23, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have hπ23_σ23 : π23 (MonoidAlgebra.single σ23 (1 : ZMod 11) - 1) = 0 := by
    rw [map_sub, map_one, hπ23_single]
    change MonoidAlgebra.single (1 : normCompG11) (1 : ZMod 11) - 1 = 0
    rw [← MonoidAlgebra.one_def, sub_self]
  have hπ23_e23 : π23 e23 = e23 := by rw [he23_val, hπ23_single]; rfl
  have haug_inj : ∀ a b : ZMod 11, a ≠ b →
      MonoidAlgebra.single (1 : normCompG11) a ≠ MonoidAlgebra.single (1 : normCompG11) b := by
    intro a b hab heq
    have h1 := congrArg (MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod 11))
      (1 : normCompG11 →* ZMod 11) (fun _ _ ↦ Commute.all _ _)) heq
    simp only [MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply,
      mul_one] at h1
    exact hab h1
  have hbad_norm : π23 c23_bad ≠ e23 * 1 := by
    intro heq
    have h1 : e23 + 1 = e23 := by
      simpa only [c23_bad, map_add, map_one, hπ23_e23, hπ23_σ23, add_zero, mul_one] using heq
    have h10 : (1 : MonoidAlgebra (ZMod 11) normCompG11) = 0 := by
      have := congrArg (fun x ↦ x - e23) h1
      simpa using this
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_zero (m := (1 : normCompG11))] at h10
    exact haug_inj 1 0 (by decide) h10
  have hbad_cong : c23_bad - e23 * 1 ∉
      Ideal.span {MonoidAlgebra.single σ23 (1 : ZMod 11) - 1} := by
    have hker := (normComp_groupRing_augmentation_congruence_at_q (R := ZMod 11)
      normCompProjSecond (fun g ↦ by ext <;> simp [normCompProjSecond])
      σ23 normComp_projSecond_ker).1
    intro hmem
    rw [← hker, RingHom.mem_ker, map_sub, map_mul, hπ23_e23, map_one] at hmem
    exact hbad_norm (sub_eq_zero.mp hmem)
  have he_ne : e23 ≠ e23' := by
    rw [he23_val, he23'_val]
    exact haug_inj 10 9 (by decide)
  have hprod_ne : e23 * e67 ≠ e23' * e67 := by
    rw [he23_val, he23'_val, he67_val, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul]
    exact haug_inj ((10 : ZMod 11) * 8) ((9 : ZMod 11) * 8) (by decide)
  exact ⟨hbad_norm, hbad_cong, he_ne, hprod_ne⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
