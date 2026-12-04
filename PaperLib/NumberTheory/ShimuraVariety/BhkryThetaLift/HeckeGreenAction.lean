/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hecke Operator Algebra on Kudla–Rapoport Degrees and Archimedean Green Mode Sums

This module develops the classical integer-weight (`k ≥ 1`), nebentypus-`χ` Hecke operator algebra
acting on arithmetic Fourier-coefficient sequences, its exact action on local and global
Kudla–Rapoport finite intersection degrees, and its analytic action on archimedean Kudla Green mode
series, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Classical Hecke operators and Hecke algebra identities**: Defines the prime Hecke operator
   `heckeOpPrime p k χ a` with `(T_p a)(n) = a(p n) + χ(p) p^(k-1) 1_{p ∣ n} a(n / p)`, the
   prime-power Hecke operator `heckeOpPow p r k χ a`, and the general multiplicative Hecke
   operator `heckeOp m k χ a` over any commutative ring `R` (specializing seamlessly to `ℂ` and
   `ℝ`). Proves linearity, commutativity `T_p ∘ T_q = T_q ∘ T_p` for all distinct primes `p ≠ q`
   (and coprime integers), coprime multiplicativity `T_m ∘ T_l = T_{m l}`, the exact prime-power
   recurrence `T_{p^(r+2)} = T_p ∘ T_{p^(r+1)} - χ(p) p^(k-1) T_{p^r}`, and explicit quantitative
   preservation of polynomial growth `‖a n‖ ≤ C * n ^ r`.
2. **Exact Hecke action on Kudla–Rapoport multiplicities and finite degrees**: Establishes the
   exact local weight-1 eigenrelation on `krSplitMult` (and the global divisor function `τ(n)`)
   and the exact local weight-2 inhomogeneous recurrence `T_p(m_in(p, v_p(·))) = (p + 1) m_in + 1`
   on `krInertMult`. Lifts these to global exact formulas for `heckeOpPrime` applied to
   `krSplitFiniteDegree` and `krInertFiniteDegree` at all valuations `v_p(n) = 0, 1, ≥ 2` and
   prime powers `p^r`, with explicit `0`-binder evaluations at `p = 2, 3, 5, 7`.
3. **Hecke action on archimedean Kudla Green mode sums**: Defines `archimedeanGreenTerm m y :=
   E₁(4π m y)`, the finite-mode truncation `archimedeanHeckeGreenFiniteSum`, and the infinite
   series `archimedeanHeckeGreenSum`, proving Hecke commutativity on Green tails, exact shift-plus-
   scaling decomposition `∑ a(p m) E₁(4π m y) + χ(p) p^(k-1) G_a(p y)`, summability, explicit
   uniform `O(exp (-(4π y)) / y)` decay, and two-sided mode bounds via `ArchimedeanGreenDecay`.
4. **Closed realizations and sharp counterexamples**: Records `0`-binder concrete realizations at
   `p = 2, 3, 5, 7` and `k = 2, 3`, together with sharp counterexamples showing that dropping
   coprimality, dropping the `p ∣ n` divisibility guard, or dropping primality breaks Hecke
   commutativity or multiplicativity.

## Main definitions

* `heckeOpPrime`, `heckeOpPow`, `heckeOp`: classical prime, prime-power, and general Hecke
  operators of weight `k` and nebentypus `χ` on coefficient sequences `ℕ → R`.
* `archimedeanGreenTerm`, `archimedeanHeckeGreenFiniteSum`, `archimedeanHeckeGreenSum`:
  individual archimedean Kudla Green mode `E₁(4π m y)` and finite/series Hecke–Green sums.
* `heckeOpNaive`: unguarded naive operator omitting the `p ∣ n` divisibility test (for
  counterexamples).

## Main results

* `heckeOpPrime_add`, `heckeOpPrime_smul`, `heckeOpPrime_comm`, `heckeOp_mul_coprime`,
  `heckeOpPow_succ_succ`: linearity, commutativity, coprime multiplicativity, and prime-power
  recurrence of the Hecke algebra.
* `norm_heckeOpPrime_le`, `abs_heckeOpPrime_le`, `norm_heckeOpPow_le`: explicit quantitative
  preservation of polynomial growth under Hecke operators.
* `heckeOpPrime_divisors_card`, `heckeOpPrime_krInertMult_factorization`,
  `heckeOpPrime_krSplitFiniteDegree_val_ge_two`, `heckeOpPrime_krInertFiniteDegree_val_ge_two`:
  exact Hecke actions on Kudla–Rapoport split/inert local multiplicities and global finite degrees.
* `archimedeanHeckeGreenSum_eq_add`, `abs_archimedeanHeckeGreenSum_le_of_ge`,
  `isBigO_archimedeanHeckeGreenSum`: exact scaling decomposition and uniform `O(e^{-4π y} / y)`
  exponential decay of Hecke-transformed archimedean Green series.
* `heckeOpPrime_comm_counterexample_not_coprime`, `heckeOpNaive_comm_counterexample`,
  `heckeOpPrime_mul_counterexample_same_prime`, `heckeOpPrime_ne_heckeOp_four`: sharp `0`-binder
  counterexamples.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton University Press (1971), Chapter 3.

## Tags

Hecke operator, Kudla-Rapoport, Shimura variety, archimedean Green function, arithmetic degree,
theta lift
-/

public noncomputable section

open Asymptotics Finset Filter
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift

/-! ### 1. Classical Weight-`k`, Nebentypus-`χ` Hecke Operators and Algebra Identities -/

section HeckeAlgebra

/-- Classical prime Hecke operator `T_p` of integer weight `k ≥ 1` and nebentypus `χ` acting on an
arithmetic coefficient sequence `a : ℕ → R`:
`(T_p a)(n) = a(p n) + χ(p) * p^(k - 1) * (if p ∣ n then a(n / p) else 0)`.
The exponent `k - 1` uses natural-number subtraction and represents the classical weight-`k`
Hecke factor on the domain `k ≥ 1`. -/
@[expose]
def heckeOpPrime {R : Type*} [CommRing R] (p k : ℕ) (χ : ℕ → R) (a : ℕ → R) (n : ℕ) : R :=
  a (p * n) + χ p * (p : R) ^ (k - 1) * if p ∣ n then a (n / p) else 0

/-- Pointwise evaluation formula for `heckeOpPrime` at integer weight `k ≥ 1`. -/
theorem heckeOpPrime_apply {R : Type*} [CommRing R] {p k : ℕ} (hk : 1 ≤ k)
    (χ a : ℕ → R) (n : ℕ) :
    heckeOpPrime p k χ a n =
      a (p * n) + χ p * (p : R) ^ (k - 1) * if p ∣ n then a (n / p) else 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Classical prime-power Hecke operator `T_{p,r}^{pow}` of integer weight `k ≥ 1` and nebentypus
`χ` acting on `a : ℕ → R`:
`(T_{p,r}^{pow} a)(n) = ∑_{j=0}^r 1_{p^j ∣ n} * (χ p)^j * (p^(k - 1))^j * a(p^(r - j) * (n / p^j))`.
The exponent `k - 1` uses natural-number subtraction and represents the classical weight-`k`
Hecke factor on the domain `k ≥ 1`. -/
@[expose]
def heckeOpPow {R : Type*} [CommRing R] (p r k : ℕ) (χ : ℕ → R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (r + 1),
    if p ^ j ∣ n then
      (χ p) ^ j * ((p : R) ^ (k - 1)) ^ j * a (p ^ (r - j) * (n / p ^ j))
    else 0

/-- Classical general Hecke operator `T_m` of integer weight `k ≥ 1` and nebentypus `χ` acting on
`a : ℕ → R`:
`(T_m a)(n) = ∑_{d ∣ gcd(m, n)} χ(d) * d^(k - 1) * a(m * n / d^2)`.
The exponent `k - 1` uses natural-number subtraction and represents the classical weight-`k`
Hecke factor on the domain `k ≥ 1`. -/
@[expose]
def heckeOp {R : Type*} [CommRing R] (m k : ℕ) (χ : ℕ → R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ d ∈ (Nat.gcd m n).divisors, χ d * (d : R) ^ (k - 1) * a (m * n / d ^ 2)

/-- Vanishing of `heckeOpPrime` on the zero sequence. -/
@[simp]
theorem heckeOpPrime_zero {R : Type*} [CommRing R] (p k : ℕ) (χ : ℕ → R) :
    heckeOpPrime p k χ (0 : ℕ → R) = 0 := by
  funext n
  simp [heckeOpPrime]

/-- Additivity of `heckeOpPrime` in the coefficient sequence. -/
theorem heckeOpPrime_add {R : Type*} [CommRing R] (p k : ℕ) (χ a b : ℕ → R) :
    heckeOpPrime p k χ (a + b) = heckeOpPrime p k χ a + heckeOpPrime p k χ b := by
  funext n
  simp only [heckeOpPrime, Pi.add_apply]
  split_ifs <;> ring

/-- Scalar homogeneity of `heckeOpPrime` in the coefficient sequence. -/
theorem heckeOpPrime_smul {R : Type*} [CommRing R] (p k : ℕ) (χ : ℕ → R) (c : R) (a : ℕ → R) :
    heckeOpPrime p k χ (fun n ↦ c * a n) = fun n ↦ c * heckeOpPrime p k χ a n := by
  funext n
  simp only [heckeOpPrime]
  split_ifs <;> ring

/-- Additivity of `heckeOpPow` in the coefficient sequence. -/
theorem heckeOpPow_add {R : Type*} [CommRing R] (p r k : ℕ) (χ a b : ℕ → R) :
    heckeOpPow p r k χ (a + b) = heckeOpPow p r k χ a + heckeOpPow p r k χ b := by
  funext n
  simp only [heckeOpPow, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Scalar homogeneity of `heckeOpPow` in the coefficient sequence. -/
theorem heckeOpPow_smul {R : Type*} [CommRing R] (p r k : ℕ) (χ : ℕ → R) (c : R) (a : ℕ → R) :
    heckeOpPow p r k χ (fun n ↦ c * a n) = fun n ↦ c * heckeOpPow p r k χ a n := by
  funext n
  simp only [heckeOpPow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Additivity of `heckeOp` in the coefficient sequence. -/
theorem heckeOp_add {R : Type*} [CommRing R] (m k : ℕ) (χ a b : ℕ → R) :
    heckeOp m k χ (a + b) = heckeOp m k χ a + heckeOp m k χ b := by
  funext n
  simp only [heckeOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Scalar homogeneity of `heckeOp` in the coefficient sequence. -/
theorem heckeOp_smul {R : Type*} [CommRing R] (m k : ℕ) (χ : ℕ → R) (c : R) (a : ℕ → R) :
    heckeOp m k χ (fun n ↦ c * a n) = fun n ↦ c * heckeOp m k χ a n := by
  funext n
  simp only [heckeOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Base case `r = 0`: `heckeOpPow p 0 k χ a = a`. -/
@[simp]
theorem heckeOpPow_zero {R : Type*} [CommRing R] (p k : ℕ) (χ a : ℕ → R) :
    heckeOpPow p 0 k χ a = a := by
  funext n
  simp [heckeOpPow]

/-- Degree-1 case `r = 1`: `heckeOpPow p 1 k χ a = heckeOpPrime p k χ a`. -/
@[simp]
theorem heckeOpPow_one {R : Type*} [CommRing R] (p k : ℕ) (χ a : ℕ → R) :
    heckeOpPow p 1 k χ a = heckeOpPrime p k χ a := by
  funext n
  simp only [heckeOpPow, heckeOpPrime, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, pow_zero, one_dvd, ↓reduceIte, one_mul, Nat.sub_zero, pow_one,
    Nat.div_one, Nat.sub_self]
  split_ifs <;> ring

/-- Identity case `m = 1` of `heckeOp`: `(T_1 a)(n) = χ(1) * a(n)`. -/
theorem heckeOp_one {R : Type*} [CommRing R] (k : ℕ) (χ a : ℕ → R) (n : ℕ) :
    heckeOp 1 k χ a n = χ 1 * a n := by
  simp [heckeOp]

/-- Exact identification `heckeOp p = heckeOpPrime p` for every prime `p` when `χ 1 = 1`. -/
theorem heckeOp_prime {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) {χ : ℕ → R}
    (hχ1 : χ 1 = 1) (a : ℕ → R) :
    heckeOp p k χ a = heckeOpPrime p k χ a := by
  funext n
  unfold heckeOp heckeOpPrime
  by_cases hpn : p ∣ n
  · have hgcd : Nat.gcd p n = p := Nat.gcd_eq_left hpn
    have hdiv : p.divisors = {1, p} := hp.divisors
    rw [hgcd, hdiv, Finset.sum_pair hp.ne_one.symm]
    simp only [hpn, ↓reduceIte]
    have hq : p * n / p ^ 2 = n / p := by
      rcases hpn with ⟨t, rfl⟩
      rw [show p * (p * t) = p ^ 2 * t by ring, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2),
        Nat.mul_div_cancel_left _ hp.pos]
    simp only [hχ1, Nat.cast_one, one_pow, mul_one, one_mul, Nat.div_one, hq]
  · have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hpn
    rw [hcop.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton]
    simp [hpn, hχ1]

/-- Exact identification `heckeOp (p ^ r) = heckeOpPow p r` for every prime `p` and character
satisfying `χ (p ^ j) = (χ p) ^ j`. -/
theorem heckeOp_prime_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (r k : ℕ) {χ : ℕ → R}
    (hχp : ∀ j : ℕ, χ (p ^ j) = (χ p) ^ j) (a : ℕ → R) :
    heckeOp (p ^ r) k χ a = heckeOpPow p r k χ a := by
  funext n
  unfold heckeOp heckeOpPow
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.gcd_zero_right, Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hχp j, mul_zero, Nat.zero_div, dvd_zero, ↓reduceIte, Nat.cast_pow,
      ← pow_mul, mul_comm j (k - 1)]
  · set v : ℕ := min r (n.factorization p)
    have hgcd : Nat.gcd (p ^ r) n = p ^ v := by
      refine Nat.dvd_antisymm ?_ ?_
      · have h1 : Nat.gcd (p ^ r) n ∣ p ^ r := Nat.gcd_dvd_left _ _
        rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨j, hjr, hj_eq⟩
        rw [hj_eq]
        have hj_dvd_n : p ^ j ∣ n := hj_eq ▸ Nat.gcd_dvd_right _ _
        have hjv : j ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hj_dvd_n
        exact Nat.pow_dvd_pow p (le_min hjr hjv)
      · exact Nat.dvd_gcd (Nat.pow_dvd_pow p (min_le_left _ _))
          ((hp.pow_dvd_iff_le_factorization hn0).mpr (min_le_right _ _))
    rw [hgcd, Nat.sum_divisors_prime_pow hp]
    have hfilter :
        ∑ j ∈ Finset.range (r + 1),
          (if p ^ j ∣ n then
            (χ p) ^ j * ((p : R) ^ (k - 1)) ^ j * a (p ^ (r - j) * (n / p ^ j))
          else 0) =
        ∑ j ∈ Finset.range (v + 1),
          (χ p) ^ j * ((p : R) ^ (k - 1)) ^ j * a (p ^ (r - j) * (n / p ^ j)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, hp.pow_dvd_iff_le_factorization hn0, v]
      omega
    rw [hfilter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : j ≤ r := le_trans hjv (min_le_left _ _)
    have hjn : p ^ j ∣ n :=
      (hp.pow_dvd_iff_le_factorization hn0).mpr (le_trans hjv (min_le_right _ _))
    have hdiv_eq : p ^ r * n / (p ^ j) ^ 2 = p ^ (r - j) * (n / p ^ j) := by
      rcases hjn with ⟨t, rfl⟩
      have hpr : p ^ r = p ^ (r - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hjr]
      have hnum : p ^ r * (p ^ j * t) = (p ^ j) ^ 2 * (p ^ (r - j) * t) := by
        rw [hpr]
        ring
      have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      rw [hnum, Nat.mul_div_cancel_left _ (pow_pos hpj_pos 2),
        Nat.mul_div_cancel_left _ hpj_pos]
    rw [hχp j, hdiv_eq, Nat.cast_pow, ← pow_mul, mul_comm j (k - 1), pow_mul]

/-- **Hecke prime commutativity for coprime indices**: `T_p ∘ T_q = T_q ∘ T_p` whenever
`Nat.Coprime p q`, `0 < p`, and `0 < q`, for arbitrary `k : ℕ`, `χ : ℕ → R`, and `a : ℕ → R`. -/
theorem heckeOpPrime_comm_coprime {R : Type*} [CommRing R] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (k : ℕ) (χ a : ℕ → R) :
    heckeOpPrime p k χ (heckeOpPrime q k χ a) = heckeOpPrime q k χ (heckeOpPrime p k χ a) := by
  funext n
  unfold heckeOpPrime
  have hdvd_pq : q ∣ p * n ↔ q ∣ n := hcop.symm.dvd_mul_left
  have hdvd_qp : p ∣ q * n ↔ p ∣ n := hcop.dvd_mul_left
  have hmul_comm : q * (p * n) = p * (q * n) := by ring
  by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
  · have hq_np : q ∣ n / p := by
      rcases hpn with ⟨t, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp]
      exact hcop.symm.dvd_mul_left.mp hqn
    have hp_nq : p ∣ n / q := by
      rcases hqn with ⟨s, rfl⟩
      rw [Nat.mul_div_cancel_left _ hq]
      exact hcop.dvd_mul_left.mp hpn
    have h1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have h2 : q * (n / p) = q * n / p := (Nat.mul_div_assoc q hpn).symm
    have h3 : n / p / q = n / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p q]
    simp only [hdvd_pq.mpr hqn, hpn, hq_np, hdvd_qp.mpr hpn, hqn, hp_nq, ↓reduceIte,
      hmul_comm, h1, h2, h3]
    ring
  · have hq_np : ¬ q ∣ n / p := fun h ↦ hqn (dvd_trans h (Nat.div_dvd_of_dvd hpn))
    have h2 : q * (n / p) = q * n / p := (Nat.mul_div_assoc q hpn).symm
    simp only [mt hdvd_pq.mp hqn, hpn, hq_np, hdvd_qp.mpr hpn, hqn, ↓reduceIte, hmul_comm, h2]
    ring
  · have hp_nq : ¬ p ∣ n / q := fun h ↦ hpn (dvd_trans h (Nat.div_dvd_of_dvd hqn))
    have h1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    simp only [hdvd_pq.mpr hqn, hpn, mt hdvd_qp.mp hpn, hqn, hp_nq, ↓reduceIte, hmul_comm, h1]
    ring
  · simp only [mt hdvd_pq.mp hqn, hpn, mt hdvd_qp.mp hpn, hqn, ↓reduceIte, hmul_comm]
    ring

/-- **Hecke commutativity at distinct primes**: for all distinct primes `p ≠ q`,
`heckeOpPrime p k χ (heckeOpPrime q k χ a) = heckeOpPrime q k χ (heckeOpPrime p k χ a)`. -/
theorem heckeOpPrime_comm {R : Type*} [CommRing R] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (k : ℕ) (χ a : ℕ → R) :
    heckeOpPrime p k χ (heckeOpPrime q k χ a) = heckeOpPrime q k χ (heckeOpPrime p k χ a) :=
  heckeOpPrime_comm_coprime hp.pos hq.pos ((Nat.coprime_primes hp hq).mpr hpq) k χ a

/-- **Hecke prime-power recurrence**: for every `p ≥ 1`, `r : ℕ`, and weight `k ≥ 1`,
`T_{p,r+2}^{pow} = T_p^{prime} ∘ T_{p,r+1}^{pow} - χ(p) * p^(k - 1) * T_{p,r}^{pow}`. -/
theorem heckeOpPow_succ_succ {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p) (r : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (χ a : ℕ → R) (n : ℕ) :
    heckeOpPow p (r + 2) k χ a n =
      heckeOpPrime p k χ (heckeOpPow p (r + 1) k χ a) n -
        χ p * (p : R) ^ (k - 1) * heckeOpPow p r k χ a n := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  set c : R := χ p * (p : R) ^ k'
  have hpow_c : ∀ j : ℕ, (χ p) ^ j * ((p : R) ^ k') ^ j = c ^ j := fun j ↦
    (mul_pow (χ p) ((p : R) ^ k') j).symm
  have hfirst :
      heckeOpPow p (r + 1) (k' + 1) χ a (p * n) =
        a (p ^ (r + 2) * n) + c * heckeOpPow p r (k' + 1) χ a n := by
    unfold heckeOpPow
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_dvd, ↓reduceIte, one_mul, Nat.sub_zero, Nat.div_one,
      Nat.add_sub_cancel]
    have hhead : a (p ^ (r + 1) * (p * n)) = a (p ^ (r + 2) * n) := by
      congr 1
      rw [pow_succ]
      ring
    rw [hhead, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdvd_iff : p ^ (j + 1) ∣ p * n ↔ p ^ j ∣ n := by
      rw [pow_succ', mul_dvd_mul_iff_left hp_pos.ne']
    by_cases hjn : p ^ j ∣ n
    · simp only [hdvd_iff.mpr hjn, hjn, ↓reduceIte]
      have hdiv : p * n / p ^ (j + 1) = n / p ^ j := by
        rw [pow_succ', Nat.mul_div_mul_left _ _ hp_pos]
      rw [Nat.succ_sub_succ, hdiv, hpow_c (j + 1), hpow_c j, pow_succ']
      ring
    · simp only [mt hdvd_iff.mp hjn, hjn, ↓reduceIte, mul_zero]
  have hsplit_lhs :
      heckeOpPow p (r + 2) (k' + 1) χ a n =
        a (p ^ (r + 2) * n) +
          c * (if p ∣ n then heckeOpPow p (r + 1) (k' + 1) χ a (n / p) else 0) := by
    unfold heckeOpPow
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_dvd, ↓reduceIte, one_mul, Nat.sub_zero, Nat.div_one,
      Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdvd_iff : p ^ (j + 1) ∣ n ↔ p ^ j ∣ n / p := by
        rcases hpn with ⟨t, rfl⟩
        rw [Nat.mul_div_cancel_left _ hp_pos, pow_succ', mul_dvd_mul_iff_left hp_pos.ne']
      by_cases hjn : p ^ j ∣ n / p
      · simp only [hdvd_iff.mpr hjn, hjn, ↓reduceIte]
        have hdiv : n / p ^ (j + 1) = n / p / p ^ j := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [Nat.succ_sub_succ, hdiv, hpow_c (j + 1), hpow_c j, pow_succ']
        ring
      · simp only [mt hdvd_iff.mp hjn, hjn, ↓reduceIte, mul_zero]
    · simp only [hpn, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hndvd : ¬ p ^ (j + 1) ∣ n :=
        fun h ↦ hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) h)
      simp only [hndvd, ↓reduceIte]
  unfold heckeOpPrime
  rw [hfirst, hsplit_lhs]
  simp only [Nat.add_sub_cancel, c]
  ring

/-- **Coprime multiplicativity of general Hecke operators**: for coprime `m, l ≥ 1` and any
multiplicative nebentypus `χ` (`χ (x * y) = χ x * χ y` for coprime `x, y`),
`heckeOp m k χ (heckeOp l k χ a) = heckeOp (m * l) k χ a`. -/
theorem heckeOp_mul_coprime {R : Type*} [CommRing R] {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0)
    (hcop : Nat.Coprime m l) (k : ℕ) {χ : ℕ → R}
    (hχ_mul : ∀ x y : ℕ, Nat.Coprime x y → χ (x * y) = χ x * χ y) (a : ℕ → R) :
    heckeOp m k χ (heckeOp l k χ a) = heckeOp (m * l) k χ a := by
  funext n
  unfold heckeOp
  have hgcd_cop : Nat.Coprime (Nat.gcd m n) (Nat.gcd l n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left m n)).coprime_dvd_right (Nat.gcd_dvd_left l n)
  have hgcd_mul : Nat.gcd (m * l) n = Nat.gcd m n * Nat.gcd l n := by
    rw [Nat.gcd_comm, hcop.gcd_mul, Nat.gcd_comm n m, Nat.gcd_comm n l]
  have hinner :
      ∀ d₁ ∈ (Nat.gcd m n).divisors,
        Nat.gcd l (m * n / d₁ ^ 2) = Nat.gcd l n := by
    intro d₁ hd₁
    have hd₁_m : d₁ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd₁) (Nat.gcd_dvd_left m n)
    have hd₁_n : d₁ ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd₁) (Nat.gcd_dvd_right m n)
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_m (Nat.pos_of_ne_zero hm)
    rcases hd₁_m with ⟨m', hm'⟩
    rcases hd₁_n with ⟨n', hn'⟩
    have hdiv_eq : m * n / d₁ ^ 2 = m' * n' := by
      have hnum : m * n = d₁ ^ 2 * (m' * n') := by
        rw [hm', hn']
        ring
      rw [hnum, Nat.mul_div_cancel_left _ (pow_pos hd₁_pos 2)]
    have hcop_m' : Nat.Coprime l m' :=
      hcop.symm.coprime_dvd_right ⟨d₁, by rw [hm', mul_comm]⟩
    have hcop_d₁ : Nat.Coprime l d₁ :=
      hcop.symm.coprime_dvd_right ⟨m', hm'⟩
    rw [hdiv_eq, Nat.gcd_comm l (m' * n'), hcop_m'.symm.gcd_mul_left_cancel,
      Nat.gcd_comm n' l, hn', Nat.gcd_comm l (d₁ * n'), hcop_d₁.symm.gcd_mul_left_cancel,
      Nat.gcd_comm]
  have hstep1 :
      ∑ d₁ ∈ (Nat.gcd m n).divisors,
        χ d₁ * (d₁ : R) ^ (k - 1) *
          ∑ d₂ ∈ (Nat.gcd l (m * n / d₁ ^ 2)).divisors,
            χ d₂ * (d₂ : R) ^ (k - 1) * a (l * (m * n / d₁ ^ 2) / d₂ ^ 2) =
      ∑ p ∈ (Nat.gcd m n).divisors ×ˢ (Nat.gcd l n).divisors,
        χ (p.1 * p.2) * ((p.1 * p.2 : ℕ) : R) ^ (k - 1) *
          a (m * l * n / (p.1 * p.2) ^ 2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    rw [hinner d₁ hd₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₁_m : d₁ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd₁) (Nat.gcd_dvd_left m n)
    have hd₂_l : d₂ ∣ l := dvd_trans (Nat.dvd_of_mem_divisors hd₂) (Nat.gcd_dvd_left l n)
    have hcop_d : Nat.Coprime d₁ d₂ :=
      (hcop.coprime_dvd_left hd₁_m).coprime_dvd_right hd₂_l
    have hdiv_arg : l * (m * n / d₁ ^ 2) / d₂ ^ 2 = m * l * n / (d₁ * d₂) ^ 2 := by
      have hd₁_n : d₁ ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd₁) (Nat.gcd_dvd_right m n)
      have hd₁sq : d₁ ^ 2 ∣ m * n := by
        rw [sq]
        exact mul_dvd_mul hd₁_m hd₁_n
      rw [← Nat.mul_div_assoc l hd₁sq, Nat.div_div_eq_div_mul, ← mul_pow]
      congr 1
      ring
    rw [hχ_mul d₁ d₂ hcop_d, Nat.cast_mul, mul_pow, hdiv_arg]
    ring
  rw [hstep1, hgcd_mul]
  have hgcd_m_ne : Nat.gcd m n ≠ 0 := by
    intro h0
    exact hm (Nat.gcd_eq_zero_iff.mp h0).1
  have hgcd_l_ne : Nat.gcd l n ≠ 0 := by
    intro h0
    exact hl (Nat.gcd_eq_zero_iff.mp h0).1
  refine Finset.sum_nbij' (fun p ↦ p.1 * p.2)
    (fun d ↦ (Nat.gcd d (Nat.gcd m n), Nat.gcd d (Nat.gcd l n))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp1)
      (Nat.dvd_of_mem_divisors hp2), mul_ne_zero hgcd_m_ne hgcd_l_ne⟩
  · intro d _
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hgcd_m_ne⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hgcd_l_ne⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hd1 : p.1 ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hp1
    have hd2 : p.2 ∣ Nat.gcd l n := Nat.dvd_of_mem_divisors hp2
    have hcop2 : Nat.Coprime p.2 (Nat.gcd m n) := hgcd_cop.symm.coprime_dvd_left hd2
    have hcop1 : Nat.Coprime p.1 (Nat.gcd l n) := hgcd_cop.coprime_dvd_left hd1
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hcop2.gcd_mul_right_cancel, Nat.gcd_eq_left hd1]
    · dsimp only
      rw [hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left hd2]
  · intro d hd
    have hdd : d ∣ Nat.gcd m n * Nat.gcd l n := Nat.dvd_of_mem_divisors hd
    rw [← hgcd_cop.gcd_mul, Nat.gcd_eq_left hdd]
  · intro _ _
    rfl

/-- Commutativity of general coprime Hecke operators `T_m ∘ T_l = T_l ∘ T_m`. -/
theorem heckeOp_comm_coprime {R : Type*} [CommRing R] {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0)
    (hcop : Nat.Coprime m l) (k : ℕ) {χ : ℕ → R}
    (hχ_mul : ∀ x y : ℕ, Nat.Coprime x y → χ (x * y) = χ x * χ y) (a : ℕ → R) :
    heckeOp m k χ (heckeOp l k χ a) = heckeOp l k χ (heckeOp m k χ a) := by
  rw [heckeOp_mul_coprime hm hl hcop k hχ_mul a,
    heckeOp_mul_coprime hl hm hcop.symm k hχ_mul a, mul_comm m l]

end HeckeAlgebra

/-! ### 2. Quantitative Preservation of Polynomial Growth -/

section PolynomialGrowth

/-- Explicit quantitative polynomial-growth preservation for `heckeOpPrime` on complex sequences
at integer weight `k ≥ 1`: if `‖a m‖ ≤ C * m ^ r` for all `m ≥ 1`, then
`‖(T_p a)(m)‖ ≤ C * (p ^ r + ‖χ p‖ * p ^ (k - 1)) * m ^ r` for all `m ≥ 1`. -/
theorem norm_heckeOpPrime_le {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (χ a : ℕ → ℂ) {C : ℝ}
    {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    ∀ m : ℕ, 1 ≤ m →
      ‖heckeOpPrime p k χ a m‖ ≤
        C * ((p : ℝ) ^ r + ‖χ p‖ * (p : ℝ) ^ (k - 1)) * (m : ℝ) ^ r := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hC : 0 ≤ C := by
    have h1 := ha 1 le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (norm_nonneg _) h1
  intro m hm
  unfold heckeOpPrime
  have hpm1 : 1 ≤ p * m := Nat.mul_le_mul hp hm
  have hterm1 : ‖a (p * m)‖ ≤ C * (p : ℝ) ^ r * (m : ℝ) ^ r := by
    calc
      ‖a (p * m)‖ ≤ C * ((p * m : ℕ) : ℝ) ^ r := ha (p * m) hpm1
      _ = C * (p : ℝ) ^ r * (m : ℝ) ^ r := by
        rw [Nat.cast_mul, mul_pow]
        ring
  have hterm2 :
      ‖χ p * (p : ℂ) ^ k' * (if p ∣ m then a (m / p) else 0)‖ ≤
        C * (‖χ p‖ * (p : ℝ) ^ k') * (m : ℝ) ^ r := by
    by_cases hpm : p ∣ m
    · simp only [hpm, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast]
      have hdiv_pos : 1 ≤ m / p := by
        rcases hpm with ⟨t, rfl⟩
        have ht : 1 ≤ t := by
          by_contra ht0
          have ht' : t = 0 := by omega
          subst ht'
          omega
        rw [Nat.mul_div_cancel_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)]
        exact ht
      have hdiv_le : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m p
      have hpow_le : ((m / p : ℕ) : ℝ) ^ r ≤ (m : ℝ) ^ r := by gcongr
      calc
        ‖χ p‖ * (p : ℝ) ^ k' * ‖a (m / p)‖
            ≤ ‖χ p‖ * (p : ℝ) ^ k' * (C * ((m / p : ℕ) : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left (ha (m / p) hdiv_pos) (by positivity)
        _ ≤ ‖χ p‖ * (p : ℝ) ^ k' * (C * (m : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC) (by positivity)
        _ = C * (‖χ p‖ * (p : ℝ) ^ k') * (m : ℝ) ^ r := by ring
    · simp only [hpm, ↓reduceIte, mul_zero, norm_zero]
      positivity
  calc
    ‖a (p * m) + χ p * (p : ℂ) ^ k' * (if p ∣ m then a (m / p) else 0)‖
        ≤ ‖a (p * m)‖ + ‖χ p * (p : ℂ) ^ k' * (if p ∣ m then a (m / p) else 0)‖ :=
          norm_add_le _ _
    _ ≤ C * (p : ℝ) ^ r * (m : ℝ) ^ r + C * (‖χ p‖ * (p : ℝ) ^ k') * (m : ℝ) ^ r :=
          add_le_add hterm1 hterm2
    _ = C * ((p : ℝ) ^ r + ‖χ p‖ * (p : ℝ) ^ k') * (m : ℝ) ^ r := by ring

/-- Explicit quantitative polynomial-growth preservation for `heckeOpPrime` on real sequences
at integer weight `k ≥ 1`: if `|a m| ≤ C * m ^ r` for all `m ≥ 1`, then
`|(T_p a)(m)| ≤ C * (p ^ r + |χ p| * p ^ (k - 1)) * m ^ r` for all `m ≥ 1`. -/
theorem abs_heckeOpPrime_le {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (χ a : ℕ → ℝ) {C : ℝ}
    {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) :
    ∀ m : ℕ, 1 ≤ m →
      |heckeOpPrime p k χ a m| ≤
        C * ((p : ℝ) ^ r + |χ p| * (p : ℝ) ^ (k - 1)) * (m : ℝ) ^ r := by
  have haC : ∀ m : ℕ, 1 ≤ m → ‖(a m : ℂ)‖ ≤ C * (m : ℝ) ^ r := by
    intro m hm
    simpa [Complex.norm_real, Real.norm_eq_abs] using ha m hm
  intro m hm
  have hC := norm_heckeOpPrime_le hp hk (fun n ↦ (χ n : ℂ)) (fun n ↦ (a n : ℂ)) haC m hm
  have hcast :
      heckeOpPrime p k (fun n ↦ (χ n : ℂ)) (fun n ↦ (a n : ℂ)) m =
        ((heckeOpPrime p k χ a m : ℝ) : ℂ) := by
    unfold heckeOpPrime
    split_ifs <;> push_cast <;> rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hC
  exact hC

/-- Explicit quantitative polynomial-growth preservation for prime-power Hecke operators
`heckeOpPow p s k χ` on complex sequences (`p ≥ 1`, weight `k ≥ 1`). -/
theorem norm_heckeOpPow_le {p : ℕ} (hp : 1 ≤ p) (s : ℕ) {k : ℕ} (hk : 1 ≤ k) (χ a : ℕ → ℂ)
    {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    ∀ m : ℕ, 1 ≤ m →
      ‖heckeOpPow p s k χ a m‖ ≤
        (C * ∑ j ∈ Finset.range (s + 1),
          ‖χ p‖ ^ j * ((p : ℝ) ^ (k - 1)) ^ j * (p : ℝ) ^ ((s - j) * r)) * (m : ℝ) ^ r := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hC : 0 ≤ C := by
    have h1 := ha 1 le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (norm_nonneg _) h1
  intro m hm
  unfold heckeOpPow
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hjm : p ^ j ∣ m
  · simp only [hjm, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast]
    have hdiv_pos : 1 ≤ m / p ^ j := by
      rcases hjm with ⟨t, rfl⟩
      have ht : 1 ≤ t := by
        by_contra ht0
        have ht' : t = 0 := by omega
        subst ht'
        omega
      rw [Nat.mul_div_cancel_left _ (pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hp) j)]
      exact ht
    have harg_pos : 1 ≤ p ^ (s - j) * (m / p ^ j) :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ hp) hdiv_pos
    have hdiv_le : ((m / p ^ j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m (p ^ j)
    have ha_le :
        ‖a (p ^ (s - j) * (m / p ^ j))‖ ≤ C * (p : ℝ) ^ ((s - j) * r) * (m : ℝ) ^ r := by
      calc
        ‖a (p ^ (s - j) * (m / p ^ j))‖
            ≤ C * ((p ^ (s - j) * (m / p ^ j) : ℕ) : ℝ) ^ r := ha _ harg_pos
        _ = C * ((p : ℝ) ^ (s - j)) ^ r * ((m / p ^ j : ℕ) : ℝ) ^ r := by
              rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
              ring
        _ ≤ C * ((p : ℝ) ^ (s - j)) ^ r * (m : ℝ) ^ r := by gcongr
        _ = C * (p : ℝ) ^ ((s - j) * r) * (m : ℝ) ^ r := by rw [← pow_mul]
    calc
      ‖χ p‖ ^ j * ((p : ℝ) ^ k') ^ j * ‖a (p ^ (s - j) * (m / p ^ j))‖
          ≤ ‖χ p‖ ^ j * ((p : ℝ) ^ k') ^ j * (C * (p : ℝ) ^ ((s - j) * r) * (m : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ = C * (‖χ p‖ ^ j * ((p : ℝ) ^ k') ^ j * (p : ℝ) ^ ((s - j) * r)) * (m : ℝ) ^ r := by
            ring
  · simp only [hjm, ↓reduceIte, norm_zero]
    positivity

end PolynomialGrowth

/-! ### 3. Exact Hecke Action on Kudla–Rapoport Multiplicities and Finite Degrees -/

section KudlaRapoportHecke

private theorem krSplitMult_eq (k : ℕ) : krSplitMult k = k + 1 :=
  rfl

private theorem krSplitFiniteDegree_eq (m : ℕ) :
    krSplitFiniteDegree m = krFiniteDegree (fun _ k ↦ (krSplitMult k : ℝ)) m :=
  rfl

private theorem krInertFiniteDegree_eq (m : ℕ) :
    krInertFiniteDegree m = krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) m :=
  rfl

/-- Exact local weight-1 Hecke eigenrelation on `krSplitMult`: for `v ≥ 1`,
`krSplitMult (v + 1) + krSplitMult (v - 1) = 2 * krSplitMult v`. -/
theorem krSplitMult_hecke_step {v : ℕ} (hv : 1 ≤ v) :
    krSplitMult (v + 1) + krSplitMult (v - 1) = 2 * krSplitMult v := by
  simp only [krSplitMult_eq]
  omega

/-- Exact local weight-1 Hecke eigenrelation on `n ↦ krSplitMult (n.factorization p)` for every
prime `p` and every `n ≥ 1` (eigenvalue `2 = krSplitMult 1`). -/
theorem heckeOpPrime_krSplitMult_factorization {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) (fun m ↦ (krSplitMult (m.factorization p) : ℝ)) n =
      2 * (krSplitMult (n.factorization p) : ℝ) := by
  unfold heckeOpPrime
  dsimp only
  have hfac_mul : (p * n).factorization p = n.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization_self, add_comm]
  by_cases hpn : p ∣ n
  · simp only [hpn, ↓reduceIte, hfac_mul]
    have hv : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp (by simpa using hpn)
    have hfac_div : (n / p).factorization p = n.factorization p - 1 := by
      rcases hpn with ⟨t, rfl⟩
      have ht : t ≠ 0 := right_ne_zero_of_mul hn
      rw [Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_mul hp.ne_zero ht,
        Finsupp.add_apply, hp.factorization_self, Nat.add_sub_cancel_left]
    rw [hfac_div]
    have hstep :
        (krSplitMult (n.factorization p + 1) : ℝ) + (krSplitMult (n.factorization p - 1) : ℝ) =
          2 * (krSplitMult (n.factorization p) : ℝ) := by
      exact_mod_cast krSplitMult_hecke_step hv
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
    exact hstep
  · simp only [hpn, ↓reduceIte, hfac_mul]
    have hv0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
    simp [hv0, krSplitMult_eq]

/-- Exact global weight-1 Hecke eigenrelation on the divisor count
`τ(n) = n.divisors.card = ∏_{q ∣ n} krSplitMult (v_q(n))`: `(T_p τ)(n) = 2 * τ(n)` for every
prime `p` and every `n ≥ 1`. -/
theorem heckeOpPrime_divisors_card {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) (fun m ↦ (m.divisors.card : ℝ)) n =
      2 * (n.divisors.card : ℝ) := by
  have hcard_mul_cop : ∀ a b : ℕ, Nat.Coprime a b → (a * b).divisors.card =
      a.divisors.card * b.divisors.card := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · rw [← prod_krSplitMult_factorization (mul_ne_zero ha hb),
          ← prod_krSplitMult_factorization ha, ← prod_krSplitMult_factorization hb,
          Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]
        congr 1
        · refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqb : q ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hq
          have hbf : b.factorization q = 0 := by
            by_contra hne
            exact hqb (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
              Nat.dvd_of_factorization_pos hne, hb⟩)
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hbf, add_zero]
        · refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqa : q ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hq
          have haf : a.factorization q = 0 := by
            by_contra hne
            exact hqa (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
              Nat.dvd_of_factorization_pos hne, ha⟩)
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply, haf, zero_add]
  set v : ℕ := n.factorization p
  have hpv_dvd : p ^ v ∣ n := Nat.ordProj_dvd n p
  set m : ℕ := n / p ^ v
  have hn_eq : n = p ^ v * m := (Nat.mul_div_cancel' hpv_dvd).symm
  have hpm_not_dvd : ¬ p ∣ m := by
    intro hpm
    have hpow_dvd : p ^ (v + 1) ∣ n := by
      rcases hpm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hn_eq, ht, pow_succ]
      ring
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hpow_dvd
    omega
  have hcop_pow : ∀ j : ℕ, Nat.Coprime (p ^ j) m := fun j ↦
    (hp.coprime_iff_not_dvd.mpr hpm_not_dvd).pow_left j
  have hcard_pow : ∀ j : ℕ, (p ^ j).divisors.card = j + 1 := fun j ↦ by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hcard_n : n.divisors.card = (v + 1) * m.divisors.card := by
    rw [hn_eq, hcard_mul_cop _ _ (hcop_pow v), hcard_pow v]
  have hcard_pn : (p * n).divisors.card = (v + 2) * m.divisors.card := by
    have hpn_eq : p * n = p ^ (v + 1) * m := by
      rw [hn_eq, pow_succ']
      ring
    rw [hpn_eq, hcard_mul_cop _ _ (hcop_pow (v + 1)), hcard_pow (v + 1)]
  unfold heckeOpPrime
  dsimp only
  by_cases hpn : p ∣ n
  · simp only [hpn, ↓reduceIte]
    have hv_pos : 1 ≤ v := (hp.pow_dvd_iff_le_factorization hn).mp (by simpa using hpn)
    have hdiv_eq : n / p = p ^ (v - 1) * m := by
      have h1 : n = p * (p ^ (v - 1) * m) := by
        rw [hn_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hv_pos]
      rw [h1, Nat.mul_div_cancel_left _ hp.pos]
    have hcard_div : (n / p).divisors.card = v * m.divisors.card := by
      rw [hdiv_eq, hcard_mul_cop _ _ (hcop_pow (v - 1)), hcard_pow (v - 1),
        Nat.sub_add_cancel hv_pos]
    rw [hcard_pn, hcard_div, hcard_n]
    push_cast
    ring
  · simp only [hpn, ↓reduceIte]
    have hv0 : v = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
    rw [hcard_pn, hcard_n, hv0]
    push_cast
    ring

/-- Exact local weight-2 inhomogeneous Hecke recurrence for `krInertMult`:
for every `p : ℕ` and `v ≥ 1`,
`krInertMult p (v + 1) + p * krInertMult p (v - 1) = (p + 1) * krInertMult p v + 1`. -/
theorem krInertMult_hecke_step (p : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    krInertMult p (v + 1) + p * krInertMult p (v - 1) = (p + 1) * krInertMult p v + 1 := by
  have h1 := krInertMult_succ p v
  have h2 := krInertMult_succ p (v - 1)
  rw [Nat.sub_add_cancel hv] at h2
  rw [add_mul, one_mul]
  omega

/-- Exact local weight-2 Hecke action on `n ↦ krInertMult p (n.factorization p)` valid for EVERY
prime `p` and EVERY `n ≥ 1`:
`(T_p(m_in(p, v_p(·))))(n) = (p + 1) * m_in(p, v_p(n)) + 1`. -/
theorem heckeOpPrime_krInertMult_factorization {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    heckeOpPrime p 2 (fun _ ↦ (1 : ℝ)) (fun m ↦ (krInertMult p (m.factorization p) : ℝ)) n =
      ((p : ℝ) + 1) * (krInertMult p (n.factorization p) : ℝ) + 1 := by
  unfold heckeOpPrime
  dsimp only
  have hfac_mul : (p * n).factorization p = n.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization_self, add_comm]
  by_cases hpn : p ∣ n
  · simp only [hpn, ↓reduceIte, hfac_mul]
    have hv : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp (by simpa using hpn)
    have hfac_div : (n / p).factorization p = n.factorization p - 1 := by
      rcases hpn with ⟨t, rfl⟩
      have ht : t ≠ 0 := right_ne_zero_of_mul hn
      rw [Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_mul hp.ne_zero ht,
        Finsupp.add_apply, hp.factorization_self, Nat.add_sub_cancel_left]
    rw [hfac_div]
    have hstep :
        (krInertMult p (n.factorization p + 1) : ℝ) +
            (p : ℝ) * (krInertMult p (n.factorization p - 1) : ℝ) =
          ((p : ℝ) + 1) * (krInertMult p (n.factorization p) : ℝ) + 1 := by
      exact_mod_cast krInertMult_hecke_step p hv
    simp only [Nat.reduceSub, pow_one, one_mul]
    exact hstep
  · simp only [hpn, ↓reduceIte, hfac_mul]
    have hv0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
    rw [hv0, zero_add, krInertMult_one, krInertMult_zero]
    push_cast
    ring

/-- General prime-shift identity for `krFiniteDegree`: shifting `n ↦ p * n` updates only the
`p`-local contribution. -/
theorem krFiniteDegree_mul_prime (localMult : ℕ → ℕ → ℝ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    krFiniteDegree localMult (p * n) =
      krFiniteDegree localMult n +
        Real.log (p : ℝ) *
          (localMult p (n.factorization p + 1) -
            if n.factorization p = 0 then 0 else localMult p (n.factorization p)) := by
  set v : ℕ := n.factorization p
  have hpv_dvd : p ^ v ∣ n := Nat.ordProj_dvd n p
  set m : ℕ := n / p ^ v
  have hn_eq : n = p ^ v * m := (Nat.mul_div_cancel' hpv_dvd).symm
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hn_eq
    exact hn hn_eq
  have hpm_not_dvd : ¬ p ∣ m := by
    intro hpm
    have hpow_dvd : p ^ (v + 1) ∣ n := by
      rcases hpm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hn_eq, ht, pow_succ]
      ring
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hpow_dvd
    omega
  have hcop : ∀ j : ℕ, Nat.Coprime (p ^ j) m := fun j ↦
    (hp.coprime_iff_not_dvd.mpr hpm_not_dvd).pow_left j
  have hpn_eq : p * n = p ^ (v + 1) * m := by
    rw [hn_eq, pow_succ']
    ring
  rw [hpn_eq, krFiniteDegree_mul_coprime localMult (pow_ne_zero _ hp.ne_zero) hm_ne (hcop (v + 1)),
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero v)]
  by_cases hv0 : v = 0
  · have hnm : n = m := by simpa [hv0] using hn_eq
    simp only [hv0, ↓reduceIte, hnm]
    ring
  · simp only [hv0, ↓reduceIte]
    have hdn : krFiniteDegree localMult n =
        Real.log (p : ℝ) * localMult p v + krFiniteDegree localMult m := by
      rw [hn_eq, krFiniteDegree_mul_coprime localMult (pow_ne_zero _ hp.ne_zero) hm_ne (hcop v),
        krFiniteDegree_prime_pow localMult hp hv0]
    rw [hdn]
    ring

/-- General prime-division identity for `krFiniteDegree`: when `p ∣ n` (`n ≠ 0`), dividing `n` by
`p` updates only the `p`-local contribution. -/
theorem krFiniteDegree_div_prime (localMult : ℕ → ℕ → ℝ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpn : p ∣ n) :
    krFiniteDegree localMult (n / p) =
      krFiniteDegree localMult n +
        Real.log (p : ℝ) *
          ((if n.factorization p = 1 then 0 else localMult p (n.factorization p - 1)) -
            localMult p (n.factorization p)) := by
  rcases hpn with ⟨t, rfl⟩
  have ht : t ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.mul_div_cancel_left _ hp.pos]
  have hfac : (p * t).factorization p = t.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero ht, Finsupp.add_apply, hp.factorization_self, add_comm]
  have hshift := krFiniteDegree_mul_prime localMult hp ht
  rw [hfac, Nat.add_sub_cancel]
  by_cases ht0 : t.factorization p = 0
  · simp only [ht0, zero_add, ↓reduceIte]
    simp only [ht0, ↓reduceIte] at hshift
    linarith
  · have hne1 : t.factorization p + 1 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    simp only [ht0, ↓reduceIte] at hshift
    linarith

/-- Exact weight-1 Hecke action on `krSplitFiniteDegree` when `¬ p ∣ n` (`n ≠ 0`):
`(T_p D_sp)(n) = D_sp(n) + 2 * log p`. -/
theorem heckeOpPrime_krSplitFiniteDegree_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpn : ¬ p ∣ n) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree n =
      krSplitFiniteDegree n + 2 * Real.log (p : ℝ) := by
  have hv0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
  unfold heckeOpPrime
  simp_rw [krSplitFiniteDegree_eq]
  rw [krFiniteDegree_mul_prime _ hp hn]
  simp only [hpn, hv0, ↓reduceIte, zero_add, krSplitMult_eq, Nat.cast_add, Nat.cast_one,
    sub_zero, mul_zero, add_zero]
  ring

/-- Exact weight-1 Hecke action on `krSplitFiniteDegree` when `v_p(n) = 1`:
`(T_p D_sp)(n) = 2 * D_sp(n) - log p`. -/
theorem heckeOpPrime_krSplitFiniteDegree_val_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hv1 : n.factorization p = 1) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree n =
      2 * krSplitFiniteDegree n - Real.log (p : ℝ) := by
  have hpn : p ∣ n := by
    have := (hp.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization p by omega)
    simpa using this
  unfold heckeOpPrime
  simp_rw [krSplitFiniteDegree_eq]
  rw [krFiniteDegree_mul_prime _ hp hn, krFiniteDegree_div_prime _ hp hn hpn]
  simp only [hpn, hv1, ↓reduceIte, Nat.one_ne_zero, Nat.sub_self, pow_zero, mul_one,
    one_mul, krSplitMult_eq]
  norm_num
  ring

/-- Exact weight-1 Hecke eigenrelation on `krSplitFiniteDegree` whenever `v_p(n) ≥ 2`:
`(T_p D_sp)(n) = 2 * D_sp(n)`. -/
theorem heckeOpPrime_krSplitFiniteDegree_val_ge_two {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hv2 : 2 ≤ n.factorization p) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree n =
      2 * krSplitFiniteDegree n := by
  have hpn : p ∣ n := by
    have := (hp.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization p by omega)
    simpa using this
  have hne0 : n.factorization p ≠ 0 := by omega
  have hne1 : n.factorization p ≠ 1 := by omega
  unfold heckeOpPrime
  simp_rw [krSplitFiniteDegree_eq]
  rw [krFiniteDegree_mul_prime _ hp hn, krFiniteDegree_div_prime _ hp hn hpn]
  simp only [hpn, hne0, hne1, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, one_mul]
  have hstep :
      (krSplitMult (n.factorization p + 1) : ℝ) + (krSplitMult (n.factorization p - 1) : ℝ) =
        2 * (krSplitMult (n.factorization p) : ℝ) := by
    exact_mod_cast krSplitMult_hecke_step (show 1 ≤ n.factorization p by omega)
  have hmul :
      Real.log (p : ℝ) *
          ((krSplitMult (n.factorization p + 1) : ℝ) + (krSplitMult (n.factorization p - 1) : ℝ)) =
        Real.log (p : ℝ) * (2 * (krSplitMult (n.factorization p) : ℝ)) := by
    rw [hstep]
  linarith

/-- Exact weight-2 Hecke action on `krInertFiniteDegree` when `¬ p ∣ n` (`n ≠ 0`):
`(T_p D_in)(n) = D_in(n) + (p + 2) * log p`. -/
theorem heckeOpPrime_krInertFiniteDegree_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpn : ¬ p ∣ n) :
    heckeOpPrime p 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree n =
      krInertFiniteDegree n + ((p : ℝ) + 2) * Real.log (p : ℝ) := by
  have hv0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
  unfold heckeOpPrime
  simp_rw [krInertFiniteDegree_eq]
  rw [krFiniteDegree_mul_prime _ hp hn]
  simp only [hpn, hv0, ↓reduceIte, zero_add, krInertMult_one]
  push_cast
  ring

/-- Exact weight-2 Hecke action on `krInertFiniteDegree` when `v_p(n) = 1`:
`(T_p D_in)(n) = (p + 1) * D_in(n) - (p - 1) * log p`. -/
theorem heckeOpPrime_krInertFiniteDegree_val_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hv1 : n.factorization p = 1) :
    heckeOpPrime p 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree n =
      ((p : ℝ) + 1) * krInertFiniteDegree n - ((p : ℝ) - 1) * Real.log (p : ℝ) := by
  have hpn : p ∣ n := by
    have := (hp.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization p by omega)
    simpa using this
  unfold heckeOpPrime
  simp_rw [krInertFiniteDegree_eq]
  rw [krFiniteDegree_mul_prime _ hp hn, krFiniteDegree_div_prime _ hp hn hpn]
  simp only [hpn, hv1, ↓reduceIte, Nat.one_ne_zero, Nat.reduceSub, pow_one, one_mul,
    show 1 + 1 = 2 by rfl, krInertMult_two, krInertMult_one]
  push_cast
  ring

/-- Exact weight-2 Hecke inhomogeneous eigenrelation on `krInertFiniteDegree` whenever
`v_p(n) ≥ 2`: `(T_p D_in)(n) = (p + 1) * D_in(n) + log p`. -/
theorem heckeOpPrime_krInertFiniteDegree_val_ge_two {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hv2 : 2 ≤ n.factorization p) :
    heckeOpPrime p 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree n =
      ((p : ℝ) + 1) * krInertFiniteDegree n + Real.log (p : ℝ) := by
  have hpn : p ∣ n := by
    have := (hp.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization p by omega)
    simpa using this
  have hne0 : n.factorization p ≠ 0 := by omega
  have hne1 : n.factorization p ≠ 1 := by omega
  unfold heckeOpPrime
  simp_rw [krInertFiniteDegree_eq]
  rw [krFiniteDegree_mul_prime _ hp hn, krFiniteDegree_div_prime _ hp hn hpn]
  simp only [hpn, hne0, hne1, ↓reduceIte, Nat.reduceSub, pow_one, one_mul]
  have hstep :
      (krInertMult p (n.factorization p + 1) : ℝ) +
          (p : ℝ) * (krInertMult p (n.factorization p - 1) : ℝ) =
        ((p : ℝ) + 1) * (krInertMult p (n.factorization p) : ℝ) + 1 := by
    exact_mod_cast krInertMult_hecke_step p (show 1 ≤ n.factorization p by omega)
  have hmul :
      Real.log (p : ℝ) *
          ((krInertMult p (n.factorization p + 1) : ℝ) +
            (p : ℝ) * (krInertMult p (n.factorization p - 1) : ℝ)) =
        Real.log (p : ℝ) * (((p : ℝ) + 1) * (krInertMult p (n.factorization p) : ℝ) + 1) := by
    rw [hstep]
  linarith

/-- Prime-power specialization of `heckeOpPrime` on `krSplitFiniteDegree` for `r ≥ 2`. -/
theorem heckeOpPrime_krSplitFiniteDegree_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree (p ^ r) =
      2 * krSplitFiniteDegree (p ^ r) := by
  refine heckeOpPrime_krSplitFiniteDegree_val_ge_two hp (pow_ne_zero r hp.ne_zero) ?_
  simpa [hp.factorization_pow] using hr

/-- Prime-power specialization of `heckeOpPrime` on `krInertFiniteDegree` for `r ≥ 2`. -/
theorem heckeOpPrime_krInertFiniteDegree_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    heckeOpPrime p 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree (p ^ r) =
      ((p : ℝ) + 1) * krInertFiniteDegree (p ^ r) + Real.log (p : ℝ) := by
  refine heckeOpPrime_krInertFiniteDegree_val_ge_two hp (pow_ne_zero r hp.ne_zero) ?_
  simpa [hp.factorization_pow] using hr

end KudlaRapoportHecke

/-! ### 4. Hecke Action on Archimedean Kudla Green Mode Sums -/

section ArchimedeanHeckeGreen

/-- Individual `m`-th archimedean Kudla Green kernel mode `E₁(4π m y)`. -/
@[expose]
def archimedeanGreenTerm (m : ℕ) (y : ℝ) : ℝ :=
  expIntegralOne (4 * Real.pi * (m : ℝ) * y)

/-- Pointwise evaluation `archimedeanGreenTerm m y = expIntegralOne (4 * π * m * y)`. -/
theorem archimedeanGreenTerm_eq (m : ℕ) (y : ℝ) :
    archimedeanGreenTerm m y = expIntegralOne (4 * Real.pi * (m : ℝ) * y) :=
  rfl

/-- Non-negativity of `archimedeanGreenTerm m y` for all `m : ℕ` and `y : ℝ`. -/
theorem archimedeanGreenTerm_nonneg (m : ℕ) (y : ℝ) : 0 ≤ archimedeanGreenTerm m y :=
  expIntegralOne_nonneg _

/-- Strict positivity `0 < archimedeanGreenTerm m y` for `1 ≤ m` and `0 < y`. -/
theorem archimedeanGreenTerm_pos {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    0 < archimedeanGreenTerm m y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact expIntegralOne_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy)

/-- Two-sided sandwich bound for `archimedeanGreenTerm m y` (`1 ≤ m`, `0 < y`). -/
theorem archimedeanGreenTerm_sandwich {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y + 1) ≤
        archimedeanGreenTerm m y ∧
      archimedeanGreenTerm m y ≤
        Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact expIntegralOne_sandwich (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy)

/-- Exact scaling invariance `archimedeanGreenTerm (p * m) y = archimedeanGreenTerm m (p * y)`. -/
theorem archimedeanGreenTerm_mul_left (p m : ℕ) (y : ℝ) :
    archimedeanGreenTerm (p * m) y = archimedeanGreenTerm m ((p : ℝ) * y) := by
  unfold archimedeanGreenTerm
  congr 1
  push_cast
  ring

/-- Derivative of `y ↦ archimedeanGreenTerm m y` at `y > 0`:
`d/dy E₁(4π m y) = -exp (-(4π m y)) / y`. -/
theorem hasDerivAt_archimedeanGreenTerm {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ archimedeanGreenTerm m t)
      (-(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y)) y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hc_pos : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y := mul_pos hc_pos hy
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * (m : ℝ) * t) (4 * Real.pi * (m : ℝ)) y := by
    simpa using (hasDerivAt_id y).const_mul (4 * Real.pi * (m : ℝ))
  have hcomp := (hasDerivAt_expIntegralOne ht_pos).comp y hlin
  have hval :
      -(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) *
          (4 * Real.pi * (m : ℝ)) =
        -(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y) := by
    field_simp [hc_pos.ne', hy.ne']
  rw [hval] at hcomp
  exact hcomp

/-- Identification of `archimedeanGreenTail` as a sum over `archimedeanGreenTerm`. -/
theorem archimedeanGreenTail_eq_tsum_term (a : ℕ → ℝ) (y : ℝ) :
    archimedeanGreenTail a y = ∑' m : ℕ, a (m + 1) * archimedeanGreenTerm (m + 1) y :=
  rfl

/-- Finite-mode archimedean Hecke–Green pairing sum (modes `1 ≤ m ≤ N`, integer weight `k ≥ 1`). -/
@[expose]
def archimedeanHeckeGreenFiniteSum (p k : ℕ) (χ a : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, heckeOpPrime p k χ a (m + 1) * archimedeanGreenTerm (m + 1) y

/-- Infinite-series archimedean Hecke–Green pairing sum `G_{T_p^{prime} a}(y)` (weight `k ≥ 1`). -/
@[expose]
def archimedeanHeckeGreenSum (p k : ℕ) (χ a : ℕ → ℝ) (y : ℝ) : ℝ :=
  archimedeanGreenTail (heckeOpPrime p k χ a) y

/-- Hecke commutativity on archimedean Green tails for distinct primes `p ≠ q`. -/
theorem archimedeanGreenTail_heckeOpPrime_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (k : ℕ) (χ a : ℕ → ℝ) (y : ℝ) :
    archimedeanGreenTail (heckeOpPrime p k χ (heckeOpPrime q k χ a)) y =
      archimedeanGreenTail (heckeOpPrime q k χ (heckeOpPrime p k χ a)) y := by
  rw [heckeOpPrime_comm hp hq hpq]

/-- Summability of the archimedean Hecke–Green series for every `y > 0` and weight `k ≥ 1`
whenever `a` has polynomial growth `|a m| ≤ C * m ^ r` (`m ≥ 1`). -/
theorem summable_archimedeanHeckeGreenSum {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (χ : ℕ → ℝ)
    {a : ℕ → ℝ} {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ ↦ heckeOpPrime p k χ a (m + 1) * archimedeanGreenTerm (m + 1) y) :=
  summable_archimedeanGreenTail (abs_heckeOpPrime_le hp hk χ a ha) hy

/-- Convergence of the finite-mode Hecke–Green truncations to `archimedeanHeckeGreenSum`
(weight `k ≥ 1`). -/
theorem tendsto_archimedeanHeckeGreenFiniteSum {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    (χ : ℕ → ℝ) {a : ℕ → ℝ} {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun N : ℕ ↦ archimedeanHeckeGreenFiniteSum p k χ a N y) atTop
      (𝓝 (archimedeanHeckeGreenSum p k χ a y)) :=
  (summable_archimedeanHeckeGreenSum hp hk χ ha hy).hasSum.tendsto_sum_nat

/-- Exact Hecke shift-plus-scaling decomposition on archimedean Green series (weight `k ≥ 1`):
`G_{T_p^{prime} a}(y) = ∑_{m=1}^∞ a(p m) E₁(4π m y) + χ(p) p^(k-1) G_a(p y)`. -/
theorem archimedeanHeckeGreenSum_eq_add {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (χ : ℕ → ℝ)
    {a : ℕ → ℝ} {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r)
    {y : ℝ} (hy : 0 < y) :
    archimedeanHeckeGreenSum p k χ a y =
      (∑' m : ℕ, a (p * (m + 1)) * archimedeanGreenTerm (m + 1) y) +
        χ p * (p : ℝ) ^ (k - 1) * archimedeanGreenTail a ((p : ℝ) * y) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have ha_shift : ∀ m : ℕ, 1 ≤ m → |a (p * m)| ≤ (C * (p : ℝ) ^ r) * (m : ℝ) ^ r := by
    intro m hm
    calc
      |a (p * m)| ≤ C * ((p * m : ℕ) : ℝ) ^ r := ha (p * m) (Nat.mul_le_mul hp hm)
      _ = (C * (p : ℝ) ^ r) * (m : ℝ) ^ r := by
        rw [Nat.cast_mul, mul_pow]
        ring
  have hsum1 : Summable (fun m : ℕ ↦ a (p * (m + 1)) * archimedeanGreenTerm (m + 1) y) :=
    summable_archimedeanGreenTail ha_shift hy
  have hsum_tail :
      Summable (fun m : ℕ ↦ a (m + 1) * archimedeanGreenTerm (m + 1) ((p : ℝ) * y)) :=
    summable_archimedeanGreenTail ha (mul_pos hp_rpos hy)
  let g : ℕ → ℝ := fun n ↦
    (if p ∣ n + 1 then a ((n + 1) / p) else 0) * archimedeanGreenTerm (n + 1) y
  let emb : ℕ → ℕ := fun m ↦ p * (m + 1) - 1
  have hemb_inj : Function.Injective emb := by
    intro m₁ m₂ h
    dsimp only [emb] at h
    have h1 : 1 ≤ p * (m₁ + 1) := Nat.mul_le_mul hp (Nat.succ_pos _)
    have h2 : 1 ≤ p * (m₂ + 1) := Nat.mul_le_mul hp (Nat.succ_pos _)
    have heq : p * (m₁ + 1) = p * (m₂ + 1) := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp_pos heq)
  have hcomp : g ∘ emb = fun m ↦ a (m + 1) * archimedeanGreenTerm (m + 1) ((p : ℝ) * y) := by
    funext m
    have hge1 : 1 ≤ p * (m + 1) := Nat.mul_le_mul hp (Nat.succ_pos _)
    have hsucc : emb m + 1 = p * (m + 1) := Nat.sub_add_cancel hge1
    simp only [Function.comp_apply, g, hsucc, dvd_mul_right, ↓reduceIte,
      Nat.mul_div_cancel_left _ hp_pos, archimedeanGreenTerm_mul_left]
  have hsupp : Function.support g ⊆ Set.range emb := by
    intro n hn
    have hpn : p ∣ n + 1 := by
      by_contra hnot
      exact hn (by simp [g, hnot])
    rcases hpn with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      by_contra ht0
      have ht' : t = 0 := by omega
      rw [ht', mul_zero] at ht
      omega
    refine ⟨t - 1, ?_⟩
    change p * (t - 1 + 1) - 1 = n
    rw [Nat.sub_add_cancel ht_pos, ← ht]
    omega
  have hg_zero : ∀ x ∉ Set.range emb, g x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hsupp hne)
  have hg_sum : Summable g := by
    rw [← hemb_inj.summable_iff hg_zero, hcomp]
    exact hsum_tail
  have hg_tsum : ∑' n : ℕ, g n = archimedeanGreenTail a ((p : ℝ) * y) := by
    rw [← hemb_inj.tsum_eq hsupp]
    exact congrArg tsum hcomp
  unfold archimedeanHeckeGreenSum
  have hsplit :
      (fun m : ℕ ↦ heckeOpPrime p (k' + 1) χ a (m + 1) * archimedeanGreenTerm (m + 1) y) =
        fun m : ℕ ↦
          a (p * (m + 1)) * archimedeanGreenTerm (m + 1) y +
            χ p * (p : ℝ) ^ k' * g m := by
    funext m
    simp only [heckeOpPrime, Nat.add_sub_cancel, g]
    ring
  rw [archimedeanGreenTail_eq_tsum_term, hsplit, hsum1.tsum_add (hg_sum.mul_left _),
    tsum_mul_left, hg_tsum, Nat.add_sub_cancel]

/-- Explicit uniform exponential decay bound for `archimedeanHeckeGreenSum p k χ a` (weight
`k ≥ 1`) whenever `y ≥ (r + 1) * log 2 / (4 * π)`. -/
theorem abs_archimedeanHeckeGreenSum_le_of_ge {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    (χ : ℕ → ℝ) {a : ℕ → ℝ} {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r)
    {y : ℝ} (hy_ge : ((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi) ≤ y) :
    |archimedeanHeckeGreenSum p k χ a y| ≤
      (C * ((p : ℝ) ^ r + |χ p| * (p : ℝ) ^ (k - 1)) / (2 * Real.pi)) *
        (Real.exp (-(4 * Real.pi * y)) / y) :=
  abs_archimedeanGreenTail_le_of_ge (abs_heckeOpPrime_le hp hk χ a ha) hy_ge

/-- Uniform `O(exp (-(4 * π * y)) / y)` decay of `archimedeanHeckeGreenSum p k χ a` as `y → ∞`
(weight `k ≥ 1`). -/
theorem isBigO_archimedeanHeckeGreenSum {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (χ : ℕ → ℝ)
    {a : ℕ → ℝ} {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) :
    (fun y : ℝ ↦ archimedeanHeckeGreenSum p k χ a y)
      =O[atTop] (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y)) / y) :=
  isBigO_archimedeanGreenTail (abs_heckeOpPrime_le hp hk χ a ha)

/-- Exponential vanishing `archimedeanHeckeGreenSum p k χ a y → 0` as `y → ∞` (weight `k ≥ 1`). -/
theorem tendsto_archimedeanHeckeGreenSum_zero {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    (χ : ℕ → ℝ) {a : ℕ → ℝ} {C : ℝ} {r : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) :
    Tendsto (archimedeanHeckeGreenSum p k χ a) atTop (𝓝 0) :=
  tendsto_archimedeanGreenTail_zero (abs_heckeOpPrime_le hp hk χ a ha)

/-- Exact two-sided mode sandwich for the `m`-th term of the archimedean Hecke–Green series. -/
theorem archimedeanHeckeGreenTerm_sandwich (p k : ℕ) (χ a : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ} (hy : 0 < y) :
    |heckeOpPrime p k χ a m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y + 1) ≤
      |heckeOpPrime p k χ a m * archimedeanGreenTerm m y| ∧
    |heckeOpPrime p k χ a m * archimedeanGreenTerm m y| ≤
      |heckeOpPrime p k χ a m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  have hs := archimedeanGreenTerm_sandwich hm hy
  have hpos := archimedeanGreenTerm_pos hm hy
  rw [abs_mul, abs_of_pos hpos, mul_div_assoc, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hs.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)⟩

/-- Exact positive lower mode bound for `archimedeanHeckeGreenSum` (weight `k ≥ 1`) whenever
`a ≥ 0` and `χ p ≥ 0`: any single mode `m ≥ 1` lower-bounds the full Green sum. -/
theorem le_archimedeanHeckeGreenSum_of_nonneg {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {χ a : ℕ → ℝ} (hχ : 0 ≤ χ p) (ha_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n) {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → |a n| ≤ C * (n : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    heckeOpPrime p k χ a m * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y + 1) ≤
      archimedeanHeckeGreenSum p k χ a y := by
  have hsum := summable_archimedeanHeckeGreenSum hp hk χ ha hy
  have hnn : ∀ j : ℕ, 0 ≤ heckeOpPrime p k χ a (j + 1) * archimedeanGreenTerm (j + 1) y := by
    intro j
    have hcoeff : 0 ≤ heckeOpPrime p k χ a (j + 1) := by
      unfold heckeOpPrime
      have h1 : 0 ≤ a (p * (j + 1)) := ha_nn _ (Nat.mul_le_mul hp (Nat.succ_pos _))
      have h2 : 0 ≤ χ p * (p : ℝ) ^ (k - 1) * (if p ∣ j + 1 then a ((j + 1) / p) else 0) := by
        by_cases hdiv : p ∣ j + 1
        · simp only [hdiv, ↓reduceIte]
          have hq_pos : 1 ≤ (j + 1) / p := by
            rcases hdiv with ⟨t, ht⟩
            have ht_pos : 1 ≤ t := by
              by_contra h0
              have ht0 : t = 0 := by omega
              rw [ht0, mul_zero] at ht
              omega
            rw [ht, Nat.mul_div_cancel_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)]
            exact ht_pos
          exact mul_nonneg (mul_nonneg hχ (by positivity)) (ha_nn _ hq_pos)
        · simp only [hdiv, ↓reduceIte, mul_zero, le_refl]
      linarith
    exact mul_nonneg hcoeff (archimedeanGreenTerm_nonneg _ _)
  have hterm_le :
      heckeOpPrime p k χ a m * archimedeanGreenTerm m y ≤ archimedeanHeckeGreenSum p k χ a y := by
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hle := hsum.le_tsum (m - 1) (fun j _ ↦ hnn j)
    rw [hm_eq] at hle
    exact hle
  have hcoeff_m : 0 ≤ heckeOpPrime p k χ a m := by
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hpos := archimedeanGreenTerm_pos hm hy
    have h := hnn (m - 1)
    rw [hm_eq] at h
    exact nonneg_of_mul_nonneg_left h hpos
  calc
    heckeOpPrime p k χ a m * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y + 1)
        = heckeOpPrime p k χ a m *
            (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y + 1)) := by
          rw [mul_div_assoc]
    _ ≤ heckeOpPrime p k χ a m * archimedeanGreenTerm m y :=
          mul_le_mul_of_nonneg_left (archimedeanGreenTerm_sandwich hm hy).1 hcoeff_m
    _ ≤ archimedeanHeckeGreenSum p k χ a y := hterm_le

end ArchimedeanHeckeGreen

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteAndCounterexamples

/-- Closed `0`-binder evaluation `krInertFiniteDegree 7 = 9 * Real.log 7`. -/
theorem krInertFiniteDegree_seven : krInertFiniteDegree 7 = 9 * Real.log 7 := by
  rw [krInertFiniteDegree_eq, krFiniteDegree_prime _ (by decide : Nat.Prime 7), krInertMult_one]
  norm_num
  ring

/-- Closed `0`-binder evaluation `krSplitFiniteDegree 7 = 2 * Real.log 7`. -/
theorem krSplitFiniteDegree_seven : krSplitFiniteDegree 7 = 2 * Real.log 7 := by
  rw [krSplitFiniteDegree_eq, krFiniteDegree_prime _ (by decide : Nat.Prime 7)]
  simp only [krSplitMult_eq]
  norm_num
  ring

/-- Closed `0`-binder Hecke action on `krInertFiniteDegree` at `p = 2, 3, 5, 7`:
`(T_p D_in)(p) = (p + 1) D_in(p) - (p - 1) log p` with explicit closed values
`11 log 2`, `18 log 3`, `38 log 5`, `66 log 7`. -/
theorem heckeOpPrime_krInertFiniteDegree_primes_concrete :
    heckeOpPrime 2 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 2 = 11 * Real.log 2 ∧
      heckeOpPrime 3 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 3 = 18 * Real.log 3 ∧
      heckeOpPrime 5 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 5 = 38 * Real.log 5 ∧
      heckeOpPrime 7 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 7 = 66 * Real.log 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heckeOpPrime_krInertFiniteDegree_val_one Nat.prime_two (by norm_num)
      Nat.prime_two.factorization_self, krInertFiniteDegree_two]
    norm_num
    ring
  · rw [heckeOpPrime_krInertFiniteDegree_val_one Nat.prime_three (by norm_num)
      Nat.prime_three.factorization_self, krInertFiniteDegree_three]
    norm_num
    ring
  · rw [heckeOpPrime_krInertFiniteDegree_val_one Nat.prime_five (by norm_num)
      Nat.prime_five.factorization_self, krInertFiniteDegree_five]
    norm_num
    ring
  · have hp7 : Nat.Prime 7 := by decide
    rw [heckeOpPrime_krInertFiniteDegree_val_one hp7 (by norm_num) hp7.factorization_self,
      krInertFiniteDegree_seven]
    norm_num
    ring

/-- Closed `0`-binder Hecke action on `krInertFiniteDegree` at prime squares `p^2` (`p = 2, 3`):
`(T_2 D_in)(4) = 34 log 2` and `(T_3 D_in)(9) = 73 log 3`. -/
theorem heckeOpPrime_krInertFiniteDegree_squares_concrete :
    heckeOpPrime 2 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 4 = 34 * Real.log 2 ∧
      heckeOpPrime 3 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 9 = 73 * Real.log 3 := by
  constructor
  · have h := heckeOpPrime_krInertFiniteDegree_prime_pow Nat.prime_two (r := 2) le_rfl
    norm_num at h
    rw [h, krInertFiniteDegree_four]
    ring
  · have h := heckeOpPrime_krInertFiniteDegree_prime_pow Nat.prime_three (r := 2) le_rfl
    norm_num at h
    rw [h, krInertFiniteDegree_nine]
    ring

/-- Closed `0`-binder Hecke action on `krSplitFiniteDegree` at `p = 2` (`n = 2, 4`):
`(T_2 D_sp)(2) = 3 log 2` and `(T_2 D_sp)(4) = 6 log 2 = 2 D_sp(4)`. -/
theorem heckeOpPrime_krSplitFiniteDegree_two_concrete :
    heckeOpPrime 2 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree 2 = 3 * Real.log 2 ∧
      heckeOpPrime 2 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree 4 = 6 * Real.log 2 := by
  constructor
  · rw [heckeOpPrime_krSplitFiniteDegree_val_one Nat.prime_two (by norm_num)
      Nat.prime_two.factorization_self, krSplitFiniteDegree_two]
    norm_num
    ring
  · have h := heckeOpPrime_krSplitFiniteDegree_prime_pow Nat.prime_two (r := 2) le_rfl
    norm_num at h
    rw [h, krSplitFiniteDegree_four]
    ring

/-- Closed `0`-binder realization of Hecke commutativity for `(p, q) = (2, 3)` at weight `k = 2`
and `(p, q) = (3, 5)` at weight `k = 3` on the divisor sequence `n ↦ (n.divisors.card : ℂ)`. -/
theorem heckeOpPrime_concrete_comm_weights_two_three :
    heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ))
        (heckeOpPrime 3 2 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n.divisors.card : ℂ))) 6 =
      heckeOpPrime 3 2 (fun _ ↦ (1 : ℂ))
        (heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n.divisors.card : ℂ))) 6 ∧
    heckeOpPrime 3 3 (fun _ ↦ (1 : ℂ))
        (heckeOpPrime 5 3 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n.divisors.card : ℂ))) 15 =
      heckeOpPrime 5 3 (fun _ ↦ (1 : ℂ))
        (heckeOpPrime 3 3 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n.divisors.card : ℂ))) 15 := by
  refine ⟨?_, ?_⟩
  · exact congrFun (heckeOpPrime_comm Nat.prime_two Nat.prime_three (by norm_num) 2 _ _) 6
  · exact congrFun (heckeOpPrime_comm Nat.prime_three Nat.prime_five (by norm_num) 3 _ _) 15

/-- Closed `0`-binder realization of the prime-power recurrence `T_{p^2} = T_p ∘ T_p - p^(k-1) T_1`
at `(p, k) = (2, 2)` and `(p, k) = (5, 3)`. -/
theorem heckeOpPow_concrete_recurrence_weights_two_three :
    heckeOpPow 2 2 2 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℂ)) 2 =
      heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ))
        (heckeOpPrime 2 2 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℂ))) 2 - 2 * (2 : ℂ) ∧
    heckeOpPow 5 2 3 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℂ)) 5 =
      heckeOpPrime 5 3 (fun _ ↦ (1 : ℂ))
        (heckeOpPrime 5 3 (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℂ))) 5 - 25 * (5 : ℂ) := by
  constructor
  · have h := heckeOpPow_succ_succ (p := 2) (by norm_num) 0 (k := 2) (by norm_num)
      (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℂ)) 2
    simpa [heckeOpPow_one, heckeOpPow_zero] using h
  · have h := heckeOpPow_succ_succ (p := 5) (by norm_num) 0 (k := 3) (by norm_num)
      (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℂ)) 5
    have h25 : (1 : ℂ) * ((5 : ℂ) ^ (3 - 1)) = 25 := by norm_num
    simpa [heckeOpPow_one, heckeOpPow_zero, h25] using h

/-- Sharp counterexample: dropping coprimality (`p = 2, q = 4`) breaks `heckeOpPrime`
commutativity (evaluating to `4 ≠ 0` on the indicator `δ₁` at `n = 2`). -/
theorem heckeOpPrime_comm_counterexample_not_coprime :
    let a : ℕ → ℤ := fun n ↦ if n = 1 then 1 else 0
    heckeOpPrime 2 2 (fun _ ↦ (1 : ℤ)) (heckeOpPrime 4 2 (fun _ ↦ (1 : ℤ)) a) 2 ≠
      heckeOpPrime 4 2 (fun _ ↦ (1 : ℤ)) (heckeOpPrime 2 2 (fun _ ↦ (1 : ℤ)) a) 2 := by
  dsimp only [heckeOpPrime]
  norm_num

/-- Naive unguarded Hecke operator for integer weight `k ≥ 1` omitting the `p ∣ n` divisibility
test (using truncating natural-number division `n / p` unconditionally; the exponent `k - 1`
represents the weight-`k` factor on `k ≥ 1`). -/
@[expose]
def heckeOpNaive {R : Type*} [CommRing R] (p k : ℕ) (χ : ℕ → R) (a : ℕ → R) (n : ℕ) : R :=
  a (p * n) + χ p * (p : R) ^ (k - 1) * a (n / p)

/-- Sharp counterexample: dropping the `p ∣ n` divisibility guard breaks Hecke commutativity even
for distinct primes `p = 2, q = 3` (evaluating to `3 ≠ 0` on `δ₁` at `n = 2`). -/
theorem heckeOpNaive_comm_counterexample :
    let a : ℕ → ℤ := fun n ↦ if n = 1 then 1 else 0
    heckeOpNaive 2 2 (fun _ ↦ (1 : ℤ)) (heckeOpNaive 3 2 (fun _ ↦ (1 : ℤ)) a) 2 ≠
      heckeOpNaive 3 2 (fun _ ↦ (1 : ℤ)) (heckeOpNaive 2 2 (fun _ ↦ (1 : ℤ)) a) 2 := by
  dsimp only [heckeOpNaive]
  norm_num

/-- Sharp counterexample: dropping `p ≠ q` breaks multiplicativity `T_p ∘ T_q = T_{p q}` at
`p = q = 2`, weight `k = 2` (since `T_2(T_2 δ₁)(1) = 2 ≠ 0 = T_4(δ₁)(1)`). -/
theorem heckeOpPrime_mul_counterexample_same_prime :
    let a : ℕ → ℤ := fun n ↦ if n = 1 then 1 else 0
    heckeOpPrime 2 2 (fun _ ↦ (1 : ℤ)) (heckeOpPrime 2 2 (fun _ ↦ (1 : ℤ)) a) 1 ≠
      heckeOp 4 2 (fun _ ↦ (1 : ℤ)) a 1 := by
  have hdiv : (Nat.gcd 4 1).divisors = {1} := by decide
  dsimp only [heckeOpPrime, heckeOp]
  rw [hdiv]
  norm_num

/-- Sharp counterexample: dropping `p.Prime` breaks the identity `heckeOpPrime p = heckeOp p` at
`p = 4`, weight `k = 2` (the prime formula misses the intermediate divisor `d = 2`). -/
theorem heckeOpPrime_ne_heckeOp_four :
    let a : ℕ → ℤ := fun n ↦ if n = 2 then 1 else 0
    heckeOpPrime 4 2 (fun _ ↦ (1 : ℤ)) a 2 ≠ heckeOp 4 2 (fun _ ↦ (1 : ℤ)) a 2 := by
  have hdiv : (Nat.gcd 4 2).divisors = {1, 2} := by decide
  dsimp only [heckeOpPrime, heckeOp]
  rw [hdiv]
  norm_num

end ConcreteAndCounterexamples

end PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
