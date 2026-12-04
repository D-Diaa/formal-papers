/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Cyclotomic.Evaluation

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Arithmetic and Prime-Divisor Iteration of the Third Cyclotomic Polynomial

This module develops the elementary congruence arithmetic, divisor-sum divisibility, and iterated
prime-factor dynamics of the third cyclotomic polynomial $\Phi_3(x) = x^2 + x + 1$ evaluated at
natural numbers via `Nat.cyclotomicEval 3 x`, together with the Gallardo–Rahavandrainy good-prime
predicate `PaperLib.Nat.IsCyclotomicThreeGood` and open conjecture
`PaperLib.Nat.CyclotomicThreeGoodConjecture`, all proved under standard Lean axioms.

Key components:
* **Arithmetic of $\Phi_3(x) = x^2 + x + 1$**: universal positivity and oddness, congruences modulo
  $3$, $5$, $7$, and $9$ ($3 \mid \Phi_3(x) \iff x \equiv 1 \pmod 3$, $5 \nmid \Phi_3(x)$,
  $7 \mid \Phi_3(x) \iff x \bmod 7 \in \{2, 4\}$, $9 \nmid \Phi_3(x)$), impossibility of pure powers
  of $3$ ($\Phi_3(x) \ne 3^m$ for $x > 1$), congruence $q \equiv 1 \pmod 6$ (hence $q \ge 7$) for
  all prime divisors $q \ne 3$ of $\Phi_3(x)$, and $\Phi_3(q) \mid \sigma_1(q^e)$ whenever $q$ is
  prime and $3 \mid e + 1$.
* **Iterated prime-divisor sets and good primes**: the one-step prime-divisor operator
  `PaperLib.Nat.cyclotomicThreePrimeStep x` (prime divisors $q \ne 3$ of $\Phi_3(x)$, nonempty for
  $x \ge 2$), cumulative iterates `PaperLib.Nat.cyclotomicThreeIter n p`, inductive invariance and
  composition laws, `PaperLib.Nat.IsCyclotomicThreeGood p`, equivalence with the $x > 7$-restricted
  iteration `PaperLib.Nat.cyclotomicThreeIterGtSeven`, the canonical `Prop` predicate
  `PaperLib.Nat.CyclotomicThreeGoodConjecture`, and concrete benchmarks ($7$, $9$, $11$, $31$).

## Main definitions

- `PaperLib.Nat.cyclotomicThreePrimeStep`: one-step $\Phi_3$-prime divisor set
  $\{q \text{ prime} : q \ne 3 \land q \mid \Phi_3(x)\}$.
- `PaperLib.Nat.cyclotomicThreeIter`: cumulative $n$-step $\Phi_3$-prime iteration set $S_n(p)$.
- `PaperLib.Nat.IsCyclotomicThreeGood`: Gallardo–Rahavandrainy $\Phi_3$-good prime predicate.
- `PaperLib.Nat.cyclotomicThreeIterGtSeven`: $> 7$-restricted $\Phi_3$-prime iteration set
  $S_n^{>7}(p)$.
- `PaperLib.Nat.CyclotomicThreeGoodConjecture`: Gallardo–Rahavandrainy open conjecture that every
  prime $p > 7$ is $\Phi_3$-good.

## Main results

- `PaperLib.Nat.cyclotomicEval_three`, `PaperLib.Nat.cyclotomicEval_three_pos`,
  `PaperLib.Nat.odd_cyclotomicEval_three`, `PaperLib.Nat.three_dvd_cyclotomicEval_three_iff`,
  `PaperLib.Nat.not_five_dvd_cyclotomicEval_three`,
  `PaperLib.Nat.seven_dvd_cyclotomicEval_three_iff`,
  `PaperLib.Nat.not_nine_dvd_cyclotomicEval_three`,
  `PaperLib.Nat.not_cyclotomicEval_three_eq_three_pow`,
  `PaperLib.Nat.Prime.cyclotomicEval_three_ne_three_pow`,
  `PaperLib.Nat.mod_three_eq_one_of_prime_dvd_cyclotomicEval_three`,
  `PaperLib.Nat.mod_six_eq_one_of_prime_dvd_cyclotomicEval_three`,
  `PaperLib.Nat.seven_le_of_prime_dvd_cyclotomicEval_three`,
  `PaperLib.Nat.cyclotomicEval_three_dvd_sigma_one_prime_pow`: arithmetic and prime-divisor laws for
  $\Phi_3(x)$.
- `PaperLib.Nat.cyclotomicThreePrimeStep_nonempty`, `PaperLib.Nat.cyclotomicThreeIter_induction`,
  `PaperLib.Nat.cyclotomicThreeIter_subset_of_mem`: prime-divisor step and cumulative iteration
  operator APIs.
- `PaperLib.Nat.isCyclotomicThreeGood_iff`, `PaperLib.Nat.isCyclotomicThreeGood_of_mod_seven`,
  `PaperLib.Nat.isCyclotomicThreeGood_of_mem_step`,
  `PaperLib.Nat.isCyclotomicThreeGood_iff_cyclotomicThreeIterGtSeven`: $\Phi_3$-good prime
  properties and equivalence with the $> 7$-restricted iteration.
- `PaperLib.Nat.cyclotomicThreeGoodConjecture_iff_exists`,
  `PaperLib.Nat.not_isCyclotomicThreeGood_seven`, `PaperLib.Nat.not_isCyclotomicThreeGood_nine`,
  `PaperLib.Nat.isCyclotomicThreeGood_eleven`, `PaperLib.Nat.isCyclotomicThreeGood_thirty_one`:
  conjecture characterization and concrete benchmarks.

## References

- Luis H. Gallardo and Olivier Rahavandrainy, *On odd perfect numbers of special forms*,
  *Aportaciones Matemáticas. Investigación* **20** (2011), 109–115, `Zbl 1287.11006`,
  `ISBN 978-607-02-2543-7`.
- G. G. Dandapat, John L. Hunsucker, and Carl Pomerance, *Some new results on odd perfect numbers*,
  *Pacific Journal of Mathematics* **57** (1975), 359–364, `doi:10.2140/pjm.1975.57.359`.
- Richard K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Problem Books in Mathematics,
  Springer, 2004, `doi:10.1007/978-0-387-26677-0`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

open _root_.Nat

namespace PaperLib.Nat

open scoped ArithmeticFunction.sigma

section Arithmetic

/-- Explicit formula $\lvert \Phi_3(x) \rvert = x^2 + x + 1$ for every $x \in \mathbb{N}$. -/
@[simp, grind =]
theorem cyclotomicEval_three (x : ℕ) : cyclotomicEval 3 x = x ^ 2 + x + 1 := by
  rw [cyclotomicEval_def, Polynomial.cyclotomic_three]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  exact_mod_cast Int.natAbs_natCast (x ^ 2 + x + 1)

/-- For every natural number $x$, $\Phi_3(x) = x^2 + x + 1$ is strictly positive. -/
theorem cyclotomicEval_three_pos (x : ℕ) : 0 < cyclotomicEval 3 x := by
  rw [cyclotomicEval_three]
  positivity

/-- For every natural number $x$, $\Phi_3(x) \ne 0$. -/
theorem cyclotomicEval_three_ne_zero (x : ℕ) : cyclotomicEval 3 x ≠ 0 :=
  (cyclotomicEval_three_pos x).ne'

/-- For every natural number $x$, $\Phi_3(x) = x^2 + x + 1$ is odd. -/
theorem odd_cyclotomicEval_three (x : ℕ) : Odd (cyclotomicEval 3 x) := by
  rw [cyclotomicEval_three, show x ^ 2 + x + 1 = x * (x + 1) + 1 by ring]
  obtain ⟨k, hk⟩ := even_mul_succ_self x
  exact ⟨k, by omega⟩

private lemma cyclotomicEval_three_mod (x m : ℕ) :
    cyclotomicEval 3 x % m = ((x % m) ^ 2 + x % m + 1) % m := by
  rw [cyclotomicEval_three, add_mod, add_mod (x ^ 2), pow_mod]
  simp [add_mod]

/-- $3$ divides $\Phi_3(x)$ if and only if $x \equiv 1 \pmod 3$. -/
theorem three_dvd_cyclotomicEval_three_iff {x : ℕ} :
    3 ∣ cyclotomicEval 3 x ↔ x % 3 = 1 := by
  rw [dvd_iff_mod_eq_zero, cyclotomicEval_three_mod]
  have hlt : x % 3 < 3 := mod_lt x (by decide)
  interval_cases x % 3 <;> decide

/-- $5$ never divides $\Phi_3(x)$ for any $x \in \mathbb{N}$. -/
theorem not_five_dvd_cyclotomicEval_three (x : ℕ) : ¬ 5 ∣ cyclotomicEval 3 x := by
  rw [dvd_iff_mod_eq_zero, cyclotomicEval_three_mod]
  have hlt : x % 5 < 5 := mod_lt x (by decide)
  interval_cases x % 5 <;> decide

/-- $7$ divides $\Phi_3(x)$ if and only if $x \bmod 7 \in \{2, 4\}$. -/
theorem seven_dvd_cyclotomicEval_three_iff {x : ℕ} :
    7 ∣ cyclotomicEval 3 x ↔ x % 7 = 2 ∨ x % 7 = 4 := by
  rw [dvd_iff_mod_eq_zero, cyclotomicEval_three_mod]
  have hlt : x % 7 < 7 := mod_lt x (by decide)
  interval_cases x % 7 <;> decide

/-- $9$ never divides $\Phi_3(x)$ for any $x \in \mathbb{N}$. -/
theorem not_nine_dvd_cyclotomicEval_three (x : ℕ) : ¬ 9 ∣ cyclotomicEval 3 x := by
  rw [dvd_iff_mod_eq_zero, cyclotomicEval_three_mod]
  have hlt : x % 9 < 9 := mod_lt x (by decide)
  interval_cases x % 9 <;> decide

/-- For every $x > 1$ and $m \in \mathbb{N}$, $\Phi_3(x) \ne 3^m$. -/
theorem not_cyclotomicEval_three_eq_three_pow {x m : ℕ} (hx : 1 < x) :
    cyclotomicEval 3 x ≠ 3 ^ m := by
  intro heq
  rcases m with _ | _ | m
  · rw [cyclotomicEval_three, pow_zero] at heq
    nlinarith
  · rw [cyclotomicEval_three, pow_one] at heq
    nlinarith
  · refine not_nine_dvd_cyclotomicEval_three x ?_
    rw [heq, show (9 : ℕ) = 3 ^ 2 from rfl]
    exact pow_dvd_pow 3 (by omega)

/-- For every prime $p$ and $m \in \mathbb{N}$, $\Phi_3(p) \ne 3^m$. -/
theorem Prime.cyclotomicEval_three_ne_three_pow {p m : ℕ} (hp : p.Prime) :
    cyclotomicEval 3 p ≠ 3 ^ m :=
  not_cyclotomicEval_three_eq_three_pow hp.one_lt

/-- Every prime divisor $q \ne 3$ of $\Phi_3(x)$ satisfies $q \equiv 1 \pmod 3$. -/
theorem mod_three_eq_one_of_prime_dvd_cyclotomicEval_three {x q : ℕ} (hq : q.Prime)
    (hne : q ≠ 3) (hdvd : q ∣ cyclotomicEval 3 x) : q % 3 = 1 := by
  rcases lt_or_ge 1 x with hx | hx
  · have hq3 : ¬ q ∣ 3 := fun h ↦ hne ((prime_dvd_prime_iff_eq hq prime_three).mp h)
    have hord : orderOf (x : ZMod q) = 3 :=
      orderOf_zmod_eq_of_prime_dvd_cyclotomicEval_of_not_dvd hq hx hdvd hq3
    have : Fact q.Prime := ⟨hq⟩
    have hx0 : (x : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, orderOf_zero] at hord
      omega
    have h3_dvd : 3 ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
    have hq2 := hq.two_le
    omega
  · interval_cases x
    · rw [cyclotomicEval_three] at hdvd
      exact absurd hdvd hq.not_dvd_one
    · rw [cyclotomicEval_three] at hdvd
      exact absurd ((prime_dvd_prime_iff_eq hq prime_three).mp hdvd) hne

/-- Every prime divisor $q \ne 3$ of $\Phi_3(x)$ satisfies $q \equiv 1 \pmod 6$. -/
theorem mod_six_eq_one_of_prime_dvd_cyclotomicEval_three {x q : ℕ} (hq : q.Prime)
    (hne : q ≠ 3) (hdvd : q ∣ cyclotomicEval 3 x) : q % 6 = 1 := by
  have hmod3 := mod_three_eq_one_of_prime_dvd_cyclotomicEval_three hq hne hdvd
  have hodd : q % 2 = 1 := odd_iff.mp ((odd_cyclotomicEval_three x).of_dvd_nat hdvd)
  omega

/-- Every prime divisor $q \ne 3$ of $\Phi_3(x)$ satisfies $7 \le q$. -/
theorem seven_le_of_prime_dvd_cyclotomicEval_three {x q : ℕ} (hq : q.Prime)
    (hne : q ≠ 3) (hdvd : q ∣ cyclotomicEval 3 x) : 7 ≤ q := by
  have hmod6 := mod_six_eq_one_of_prime_dvd_cyclotomicEval_three hq hne hdvd
  have hq2 := hq.two_le
  omega

/-- For any prime $q$ and exponent $e$ with $3 \mid e + 1$, $\Phi_3(q) \mid \sigma_1(q^e)$. -/
theorem cyclotomicEval_three_dvd_sigma_one_prime_pow {q e : ℕ} (hq : q.Prime) (he : 3 ∣ e + 1) :
    cyclotomicEval 3 q ∣ σ 1 (q ^ e) := by
  have haux : ∀ m : ℕ, cyclotomicEval 3 q ∣ σ 1 (q ^ (3 * m + 2)) := by
    intro m
    induction m with
    | zero =>
      rw [mul_zero, zero_add, ArithmeticFunction.sigma_prime_pow_succ hq 1,
        ArithmeticFunction.sigma_prime_pow_succ hq 0, pow_zero, ArithmeticFunction.sigma_one,
        pow_one, cyclotomicEval_three]
      exact ⟨1, by ring⟩
    | succ m ih =>
      have hstep : 3 * (m + 1) + 2 = (3 * m + 2) + 1 + 1 + 1 := by omega
      rw [hstep, ArithmeticFunction.sigma_prime_pow_succ hq,
        ArithmeticFunction.sigma_prime_pow_succ hq, ArithmeticFunction.sigma_prime_pow_succ hq,
        pow_one]
      have hlin :
          q * (q * (q * σ 1 (q ^ (3 * m + 2)) + 1) + 1) + 1 =
            q ^ 3 * σ 1 (q ^ (3 * m + 2)) + cyclotomicEval 3 q := by
        rw [cyclotomicEval_three]
        ring
      rw [hlin]
      exact dvd_add (dvd_mul_of_dvd_right ih (q ^ 3)) dvd_rfl
  obtain ⟨k, hk⟩ := he
  rcases k with _ | m
  · omega
  · rw [show e = 3 * m + 2 by omega]
    exact haux m

end Arithmetic

section IterationAndGoodPrimes

/-- One-step $\Phi_3$-prime divisor set
$T(x) = \{q \text{ prime} : q \ne 3 \land q \mid \Phi_3(x)\}$ for $x \in \mathbb{N}$. -/
noncomputable def cyclotomicThreePrimeStep (x : ℕ) : Finset ℕ :=
  (cyclotomicEval 3 x).primeFactors.erase 3

/-- Definitional unfolding of `PaperLib.Nat.cyclotomicThreePrimeStep`. -/
theorem cyclotomicThreePrimeStep_def (x : ℕ) :
    cyclotomicThreePrimeStep x = (cyclotomicEval 3 x).primeFactors.erase 3 := by
  rfl

/-- Membership characterization for `PaperLib.Nat.cyclotomicThreePrimeStep`: $q \in T(x)$ iff $q$
is a prime distinct from $3$ dividing $\Phi_3(x)$. -/
@[grind =]
theorem mem_cyclotomicThreePrimeStep_iff {q x : ℕ} :
    q ∈ cyclotomicThreePrimeStep x ↔ q.Prime ∧ q ≠ 3 ∧ q ∣ cyclotomicEval 3 x := by
  rw [cyclotomicThreePrimeStep_def, Finset.mem_erase, mem_primeFactors]
  simp only [cyclotomicEval_three_ne_zero, ne_eq, not_false_eq_true, and_true]
  tauto

/-- At $x = 0$, `PaperLib.Nat.cyclotomicThreePrimeStep 0` is empty. -/
@[simp, grind =]
theorem cyclotomicThreePrimeStep_zero : cyclotomicThreePrimeStep 0 = ∅ := by
  ext q
  simp only [mem_cyclotomicThreePrimeStep_iff, cyclotomicEval_three, Finset.notMem_empty,
    iff_false, not_and]
  intro hq _ hdvd
  exact hq.not_dvd_one hdvd

/-- At $x = 1$, `PaperLib.Nat.cyclotomicThreePrimeStep 1` is empty. -/
@[simp, grind =]
theorem cyclotomicThreePrimeStep_one : cyclotomicThreePrimeStep 1 = ∅ := by
  ext q
  simp only [mem_cyclotomicThreePrimeStep_iff, cyclotomicEval_three, one_pow, Finset.notMem_empty,
    iff_false, not_and]
  intro hq hne hdvd
  exact hne ((prime_dvd_prime_iff_eq hq prime_three).mp hdvd)

/-- Every member of `PaperLib.Nat.cyclotomicThreePrimeStep x` is prime. -/
theorem prime_of_mem_cyclotomicThreePrimeStep {q x : ℕ} (hq : q ∈ cyclotomicThreePrimeStep x) :
    q.Prime :=
  (mem_cyclotomicThreePrimeStep_iff.mp hq).1

/-- Every member of `PaperLib.Nat.cyclotomicThreePrimeStep x` is distinct from $3$. -/
theorem ne_three_of_mem_cyclotomicThreePrimeStep {q x : ℕ} (hq : q ∈ cyclotomicThreePrimeStep x) :
    q ≠ 3 :=
  (mem_cyclotomicThreePrimeStep_iff.mp hq).2.1

/-- Every member of `PaperLib.Nat.cyclotomicThreePrimeStep x` is distinct from $5$. -/
theorem ne_five_of_mem_cyclotomicThreePrimeStep {q x : ℕ} (hq : q ∈ cyclotomicThreePrimeStep x) :
    q ≠ 5 := by
  rintro rfl
  exact not_five_dvd_cyclotomicEval_three x (mem_cyclotomicThreePrimeStep_iff.mp hq).2.2

/-- Every member of `PaperLib.Nat.cyclotomicThreePrimeStep x` satisfies $q \equiv 1 \pmod 6$. -/
theorem mod_six_eq_one_of_mem_cyclotomicThreePrimeStep {q x : ℕ}
    (hq : q ∈ cyclotomicThreePrimeStep x) : q % 6 = 1 := by
  obtain ⟨hpr, hne, hdvd⟩ := mem_cyclotomicThreePrimeStep_iff.mp hq
  exact mod_six_eq_one_of_prime_dvd_cyclotomicEval_three hpr hne hdvd

/-- Every member of `PaperLib.Nat.cyclotomicThreePrimeStep x` satisfies $7 \le q$. -/
theorem seven_le_of_mem_cyclotomicThreePrimeStep {q x : ℕ}
    (hq : q ∈ cyclotomicThreePrimeStep x) : 7 ≤ q := by
  obtain ⟨hpr, hne, hdvd⟩ := mem_cyclotomicThreePrimeStep_iff.mp hq
  exact seven_le_of_prime_dvd_cyclotomicEval_three hpr hne hdvd

/-- $7$ belongs to `PaperLib.Nat.cyclotomicThreePrimeStep x` iff $x \bmod 7 \in \{2, 4\}$. -/
theorem seven_mem_cyclotomicThreePrimeStep_iff {x : ℕ} :
    7 ∈ cyclotomicThreePrimeStep x ↔ x % 7 = 2 ∨ x % 7 = 4 := by
  rw [mem_cyclotomicThreePrimeStep_iff, seven_dvd_cyclotomicEval_three_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by decide, by decide, h⟩⟩

/-- For every $x \ge 2$, `PaperLib.Nat.cyclotomicThreePrimeStep x` is nonempty (since $\Phi_3(x)$ is
never a power of $3$). -/
theorem cyclotomicThreePrimeStep_nonempty {x : ℕ} (hx : 2 ≤ x) :
    (cyclotomicThreePrimeStep x).Nonempty := by
  set n := ordCompl[3] (cyclotomicEval 3 x)
  have hne0 : cyclotomicEval 3 x ≠ 0 := cyclotomicEval_three_ne_zero x
  have hn_ne1 : n ≠ 1 := by
    intro hn1
    have hprod : ordProj[3] (cyclotomicEval 3 x) * n = cyclotomicEval 3 x :=
      ordProj_mul_ordCompl_eq_self (cyclotomicEval 3 x) 3
    rw [hn1, mul_one] at hprod
    exact not_cyclotomicEval_three_eq_three_pow (by omega : 1 < x) hprod.symm
  have hpr : n.minFac.Prime := minFac_prime hn_ne1
  have hdvd : n.minFac ∣ cyclotomicEval 3 x :=
    (minFac_dvd n).trans (ordCompl_dvd (cyclotomicEval 3 x) 3)
  have hne3 : n.minFac ≠ 3 := fun h3 ↦ by
    have h3_dvd : 3 ∣ n := h3 ▸ minFac_dvd n
    exact not_dvd_ordCompl prime_three hne0 h3_dvd
  exact ⟨n.minFac, mem_cyclotomicThreePrimeStep_iff.mpr ⟨hpr, hne3, hdvd⟩⟩

/-- Cumulative $n$-step $\Phi_3$-prime iteration set $S_n(p)$, defined recursively by
$S_0(p) = \{p\}$ and $S_{n+1}(p) = S_n(p) \cup \bigcup_{x \in S_n(p)} T(x)$. -/
noncomputable def cyclotomicThreeIter : ℕ → ℕ → Finset ℕ
  | 0, p => {p}
  | n + 1, p =>
    cyclotomicThreeIter n p ∪ (cyclotomicThreeIter n p).biUnion cyclotomicThreePrimeStep

/-- Base step $S_0(p) = \{p\}$ of `PaperLib.Nat.cyclotomicThreeIter`. -/
@[simp, grind =]
theorem cyclotomicThreeIter_zero (p : ℕ) : cyclotomicThreeIter 0 p = {p} := by
  rfl

/-- Recursive step of `PaperLib.Nat.cyclotomicThreeIter`. -/
@[simp, grind =]
theorem cyclotomicThreeIter_succ (n p : ℕ) :
    cyclotomicThreeIter (n + 1) p =
      cyclotomicThreeIter n p ∪ (cyclotomicThreeIter n p).biUnion cyclotomicThreePrimeStep := by
  rfl

/-- The starting seed $p$ belongs to `PaperLib.Nat.cyclotomicThreeIter n p` for all $n$. -/
theorem mem_cyclotomicThreeIter_self (n p : ℕ) : p ∈ cyclotomicThreeIter n p := by
  induction n with
  | zero => simp
  | succ n ih => exact Finset.mem_union_left _ ih

/-- `PaperLib.Nat.cyclotomicThreeIter n p` is nonempty for all $n, p \in \mathbb{N}$. -/
theorem cyclotomicThreeIter_nonempty (n p : ℕ) : (cyclotomicThreeIter n p).Nonempty :=
  ⟨p, mem_cyclotomicThreeIter_self n p⟩

/-- One-step monotonicity $S_n(p) \subseteq S_{n+1}(p)$. -/
theorem cyclotomicThreeIter_subset_succ (n p : ℕ) :
    cyclotomicThreeIter n p ⊆ cyclotomicThreeIter (n + 1) p :=
  Finset.subset_union_left

/-- Monotonicity of `PaperLib.Nat.cyclotomicThreeIter` in the step index $n$. -/
@[gcongr]
theorem cyclotomicThreeIter_mono {m n : ℕ} (h : m ≤ n) (p : ℕ) :
    cyclotomicThreeIter m p ⊆ cyclotomicThreeIter n p := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (cyclotomicThreeIter_subset_succ k p)

/-- Inductive invariance principle for `PaperLib.Nat.cyclotomicThreeIter`: any predicate holding at
$p$ and preserved under `PaperLib.Nat.cyclotomicThreePrimeStep` holds on all of
`PaperLib.Nat.cyclotomicThreeIter n p`. -/
theorem cyclotomicThreeIter_induction {P : ℕ → Prop} {p : ℕ} (hp : P p)
    (hstep : ∀ ⦃x q : ℕ⦄, P x → q ∈ cyclotomicThreePrimeStep x → P q) (n : ℕ) {q : ℕ}
    (hq : q ∈ cyclotomicThreeIter n p) : P q := by
  induction n generalizing q with
  | zero =>
    rw [cyclotomicThreeIter_zero, Finset.mem_singleton] at hq
    exact hq ▸ hp
  | succ n ih =>
    rw [cyclotomicThreeIter_succ, Finset.mem_union, Finset.mem_biUnion] at hq
    rcases hq with hq | ⟨x, hx, hxq⟩
    · exact ih hq
    · exact hstep (ih hx) hxq

/-- Primality preservation: if $p$ is prime, every $q \in S_n(p)$ is prime. -/
theorem prime_of_mem_cyclotomicThreeIter {n p q : ℕ} (hp : p.Prime)
    (hq : q ∈ cyclotomicThreeIter n p) : q.Prime :=
  cyclotomicThreeIter_induction hp
    (fun _ _ _ hxq ↦ prime_of_mem_cyclotomicThreePrimeStep hxq) n hq

/-- Lower-bound preservation: if $7 \le p$, every $q \in S_n(p)$ satisfies $7 \le q$. -/
theorem seven_le_of_mem_cyclotomicThreeIter {n p q : ℕ} (hp : 7 ≤ p)
    (hq : q ∈ cyclotomicThreeIter n p) : 7 ≤ q :=
  cyclotomicThreeIter_induction (P := (7 ≤ ·)) hp
    (fun _ _ _ hxq ↦ seven_le_of_mem_cyclotomicThreePrimeStep hxq) n hq

/-- Exclusion of $3$ and $5$: if $p \ne 3$ and $p \ne 5$, every $q \in S_n(p)$ satisfies
$q \ne 3$ and $q \ne 5$. -/
theorem ne_three_and_ne_five_of_mem_cyclotomicThreeIter {n p q : ℕ} (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hq : q ∈ cyclotomicThreeIter n p) : q ≠ 3 ∧ q ≠ 5 :=
  cyclotomicThreeIter_induction (P := fun r ↦ r ≠ 3 ∧ r ≠ 5) ⟨hp3, hp5⟩
    (fun _ _ _ hxq ↦
      ⟨ne_three_of_mem_cyclotomicThreePrimeStep hxq,
        ne_five_of_mem_cyclotomicThreePrimeStep hxq⟩)
    n hq

/-- Step composition for `PaperLib.Nat.cyclotomicThreeIter`: if $q \in S_m(p)$, then
$S_n(q) \subseteq S_{m+n}(p)$. -/
theorem cyclotomicThreeIter_subset_of_mem {m n p q : ℕ} (hq : q ∈ cyclotomicThreeIter m p) :
    cyclotomicThreeIter n q ⊆ cyclotomicThreeIter (m + n) p := by
  induction n with
  | zero =>
    simpa [cyclotomicThreeIter_zero] using hq
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, cyclotomicThreeIter_succ, cyclotomicThreeIter_succ]
    refine Finset.union_subset (ih.trans Finset.subset_union_left) fun z hz ↦ ?_
    obtain ⟨x, hx, hxz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, ih hx, hxz⟩)

/-- Gallardo–Rahavandrainy good-prime predicate: a natural number $p$ is $\Phi_3$-good if $p$ is a
prime strictly greater than $7$ and some iterate $S_n(p)$ contains a number congruent to $2$ or $4$
modulo $7$. -/
def IsCyclotomicThreeGood (p : ℕ) : Prop :=
  p.Prime ∧ 7 < p ∧ ∃ n : ℕ, ∃ q ∈ cyclotomicThreeIter n p, q % 7 = 2 ∨ q % 7 = 4

/-- Definitional unfolding of `PaperLib.Nat.IsCyclotomicThreeGood`. -/
theorem isCyclotomicThreeGood_def (p : ℕ) :
    IsCyclotomicThreeGood p =
      (p.Prime ∧ 7 < p ∧ ∃ n : ℕ, ∃ q ∈ cyclotomicThreeIter n p, q % 7 = 2 ∨ q % 7 = 4) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Nat.IsCyclotomicThreeGood`. -/
theorem isCyclotomicThreeGood_iff {p : ℕ} :
    IsCyclotomicThreeGood p ↔
      p.Prime ∧ 7 < p ∧ ∃ n : ℕ, ∃ q ∈ cyclotomicThreeIter n p, q % 7 = 2 ∨ q % 7 = 4 := by
  rfl

/-- Every $\Phi_3$-good natural number is prime. -/
theorem IsCyclotomicThreeGood.prime {p : ℕ} (h : IsCyclotomicThreeGood p) : p.Prime :=
  h.1

/-- Every $\Phi_3$-good natural number strictly exceeds $7$. -/
theorem IsCyclotomicThreeGood.seven_lt {p : ℕ} (h : IsCyclotomicThreeGood p) : 7 < p :=
  h.2.1

/-- Any prime $p > 7$ with $p \bmod 7 \in \{2, 4\}$ is immediately $\Phi_3$-good (at step
$n = 0$). -/
theorem isCyclotomicThreeGood_of_mod_seven {p : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hmod : p % 7 = 2 ∨ p % 7 = 4) : IsCyclotomicThreeGood p :=
  ⟨hp, h7, 0, p, by simp, hmod⟩

/-- Transitivity of $\Phi_3$-goodness along `PaperLib.Nat.cyclotomicThreeIter`: if $p > 7$ is
prime and $q \in S_m(p)$ is $\Phi_3$-good, then $p$ is $\Phi_3$-good. -/
theorem isCyclotomicThreeGood_of_mem_iter {m p q : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hq : q ∈ cyclotomicThreeIter m p) (hgood : IsCyclotomicThreeGood q) :
    IsCyclotomicThreeGood p := by
  obtain ⟨_, _, n, r, hr, hrmod⟩ := hgood
  exact ⟨hp, h7, m + n, r, cyclotomicThreeIter_subset_of_mem hq hr, hrmod⟩

/-- One-step propagation of $\Phi_3$-goodness: if $p > 7$ is prime and some
$q \in \mathrm{cyclotomicThreePrimeStep}\ p$ is $\Phi_3$-good, then $p$ is $\Phi_3$-good. -/
theorem isCyclotomicThreeGood_of_mem_step {p q : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hq : q ∈ cyclotomicThreePrimeStep p) (hgood : IsCyclotomicThreeGood q) :
    IsCyclotomicThreeGood p := by
  refine isCyclotomicThreeGood_of_mem_iter (m := 1) hp h7 ?_ hgood
  rw [cyclotomicThreeIter_succ, cyclotomicThreeIter_zero]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_singleton_self p, hq⟩)

/-- Restricted $\Phi_3$-prime iteration expanding `PaperLib.Nat.cyclotomicThreePrimeStep x` only at
elements $x > 7$. -/
noncomputable def cyclotomicThreeIterGtSeven : ℕ → ℕ → Finset ℕ
  | 0, p => {p}
  | n + 1, p =>
    cyclotomicThreeIterGtSeven n p ∪
      ((cyclotomicThreeIterGtSeven n p).filter (7 < ·)).biUnion cyclotomicThreePrimeStep

/-- Base step $S_0^{>7}(p) = \{p\}$ of `PaperLib.Nat.cyclotomicThreeIterGtSeven`. -/
@[simp, grind =]
theorem cyclotomicThreeIterGtSeven_zero (p : ℕ) : cyclotomicThreeIterGtSeven 0 p = {p} := by
  rfl

/-- Recursive step of `PaperLib.Nat.cyclotomicThreeIterGtSeven`. -/
@[simp, grind =]
theorem cyclotomicThreeIterGtSeven_succ (n p : ℕ) :
    cyclotomicThreeIterGtSeven (n + 1) p =
      cyclotomicThreeIterGtSeven n p ∪
        ((cyclotomicThreeIterGtSeven n p).filter (7 < ·)).biUnion cyclotomicThreePrimeStep := by
  rfl

/-- `PaperLib.Nat.cyclotomicThreeIterGtSeven n p` is always a subset of
`PaperLib.Nat.cyclotomicThreeIter n p`. -/
theorem cyclotomicThreeIterGtSeven_subset_cyclotomicThreeIter (n p : ℕ) :
    cyclotomicThreeIterGtSeven n p ⊆ cyclotomicThreeIter n p := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [cyclotomicThreeIterGtSeven_succ, cyclotomicThreeIter_succ]
    refine Finset.union_subset (ih.trans Finset.subset_union_left) fun z hz ↦ ?_
    obtain ⟨x, hx, hxz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, ih (Finset.mem_of_mem_filter x hx), hxz⟩)

private lemma notMem_seven_cyclotomicThreeIter_of_not_mod_seven {n p : ℕ} (h7 : 7 < p)
    (hnone : ∀ k < n, ∀ y ∈ cyclotomicThreeIter k p, ¬ (y % 7 = 2 ∨ y % 7 = 4)) :
    7 ∉ cyclotomicThreeIter n p := by
  induction n with
  | zero =>
    rw [cyclotomicThreeIter_zero, Finset.mem_singleton]
    omega
  | succ n ih =>
    rw [cyclotomicThreeIter_succ, Finset.mem_union, Finset.mem_biUnion]
    rintro (hmem | ⟨y, hy, hy7⟩)
    · exact ih (fun k hk ↦ hnone k (lt_succ_of_lt hk)) hmem
    · exact hnone n (lt_succ_self n) y hy (seven_mem_cyclotomicThreePrimeStep_iff.mp hy7)

private lemma cyclotomicThreeIterGtSeven_eq_of_not_mod_seven {n p : ℕ} (h7 : 7 < p)
    (hnone : ∀ k < n, ∀ y ∈ cyclotomicThreeIter k p, ¬ (y % 7 = 2 ∨ y % 7 = 4)) :
    cyclotomicThreeIterGtSeven n p = cyclotomicThreeIter n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih_eq := ih (fun k hk ↦ hnone k (lt_succ_of_lt hk))
    rw [cyclotomicThreeIterGtSeven_succ, cyclotomicThreeIter_succ, ih_eq]
    have hnot7 : 7 ∉ cyclotomicThreeIter n p :=
      notMem_seven_cyclotomicThreeIter_of_not_mod_seven h7
        (fun k hk ↦ hnone k (lt_succ_of_lt hk))
    have hfilt : (cyclotomicThreeIter n p).filter (7 < ·) = cyclotomicThreeIter n p := by
      refine Finset.filter_eq_self.mpr fun z hz ↦ ?_
      have hle : 7 ≤ z := seven_le_of_mem_cyclotomicThreeIter h7.le hz
      have hne : z ≠ 7 := fun heq ↦ hnot7 (heq ▸ hz)
      omega
    rw [hfilt]

/-- Equivalence of `PaperLib.Nat.IsCyclotomicThreeGood` with the $> 7$-restricted prime-divisor
iteration `PaperLib.Nat.cyclotomicThreeIterGtSeven`: since $7$ enters
`PaperLib.Nat.cyclotomicThreePrimeStep y` only when $y \bmod 7 \in \{2, 4\}$, the unrestricted and
$> 7$-restricted iterations agree up to the first hitting step. -/
theorem isCyclotomicThreeGood_iff_cyclotomicThreeIterGtSeven {p : ℕ} :
    IsCyclotomicThreeGood p ↔
      p.Prime ∧ 7 < p ∧
        ∃ n : ℕ, ∃ q ∈ cyclotomicThreeIterGtSeven n p, q % 7 = 2 ∨ q % 7 = 4 := by
  rw [isCyclotomicThreeGood_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun h7 ↦ ⟨fun hex ↦ ?_, fun ⟨n, q, hq, hmod⟩ ↦
    ⟨n, q, cyclotomicThreeIterGtSeven_subset_cyclotomicThreeIter n p hq, hmod⟩⟩
  classical
  set m := _root_.Nat.find hex
  obtain ⟨q, hq, hmod⟩ := _root_.Nat.find_spec hex
  have hnone : ∀ k < m, ∀ y ∈ cyclotomicThreeIter k p, ¬ (y % 7 = 2 ∨ y % 7 = 4) :=
    fun k hk y hy hymod ↦ _root_.Nat.find_min hex hk ⟨y, hy, hymod⟩
  exact ⟨m, q, (cyclotomicThreeIterGtSeven_eq_of_not_mod_seven h7 hnone).symm ▸ hq, hmod⟩

end IterationAndGoodPrimes

section ConjectureAndBenchmarks

/-- Gallardo–Rahavandrainy open conjecture on iterated $\Phi_3$ prime divisors (L. H. Gallardo and
O. Rahavandrainy, *On odd perfect numbers of special forms*,
*Aportaciones Matemáticas Investigación* 20 (2011), 109–115): every prime number $p > 7$ satisfies
`PaperLib.Nat.IsCyclotomicThreeGood p`. -/
def CyclotomicThreeGoodConjecture : Prop :=
  ∀ ⦃p : ℕ⦄, p.Prime → 7 < p → IsCyclotomicThreeGood p

/-- Definitional unfolding of `PaperLib.Nat.CyclotomicThreeGoodConjecture`. -/
theorem cyclotomicThreeGoodConjecture_def :
    CyclotomicThreeGoodConjecture = (∀ ⦃p : ℕ⦄, p.Prime → 7 < p → IsCyclotomicThreeGood p) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Nat.CyclotomicThreeGoodConjecture`. -/
theorem cyclotomicThreeGoodConjecture_iff :
    CyclotomicThreeGoodConjecture ↔ ∀ ⦃p : ℕ⦄, p.Prime → 7 < p → IsCyclotomicThreeGood p := by
  rfl

/-- Explicit existential characterization of `PaperLib.Nat.CyclotomicThreeGoodConjecture`. -/
theorem cyclotomicThreeGoodConjecture_iff_exists :
    CyclotomicThreeGoodConjecture ↔
      ∀ ⦃p : ℕ⦄, p.Prime → 7 < p →
        ∃ n : ℕ, ∃ q ∈ cyclotomicThreeIter n p, q % 7 = 2 ∨ q % 7 = 4 := by
  rw [cyclotomicThreeGoodConjecture_iff]
  exact forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_right fun h7 ↦ by
    simp [isCyclotomicThreeGood_iff, hp, h7]

/-- Boundary non-example: $7$ is not $\Phi_3$-good (violating $7 < p$). -/
theorem not_isCyclotomicThreeGood_seven : ¬ IsCyclotomicThreeGood 7 := by
  rw [isCyclotomicThreeGood_iff]
  omega

/-- Composite non-example: $9$ is not $\Phi_3$-good (violating primality despite
$9 \equiv 2 \pmod 7$ and $7 < 9$). -/
theorem not_isCyclotomicThreeGood_nine : ¬ IsCyclotomicThreeGood 9 := by
  rw [isCyclotomicThreeGood_iff]
  rintro ⟨hpr, _⟩
  exact absurd hpr (by decide)

/-- Step-$0$ benchmark: $11$ is $\Phi_3$-good since $11 \equiv 4 \pmod 7$. -/
theorem isCyclotomicThreeGood_eleven : IsCyclotomicThreeGood 11 :=
  isCyclotomicThreeGood_of_mod_seven (by decide) (by decide) (Or.inr (by decide))

/-- Step-$1$ benchmark: $31$ is $\Phi_3$-good since $\Phi_3(31) = 993 = 3 \cdot 331$ with $331$
prime and $331 \equiv 2 \pmod 7$. -/
theorem isCyclotomicThreeGood_thirty_one : IsCyclotomicThreeGood 31 := by
  have h331_pr : _root_.Nat.Prime 331 := by norm_num
  have h331_step : 331 ∈ cyclotomicThreePrimeStep 31 :=
    mem_cyclotomicThreePrimeStep_iff.mpr
      ⟨h331_pr, by decide, ⟨3, by rw [cyclotomicEval_three]; norm_num⟩⟩
  have h331_good : IsCyclotomicThreeGood 331 :=
    isCyclotomicThreeGood_of_mod_seven h331_pr (by decide) (Or.inl (by decide))
  exact isCyclotomicThreeGood_of_mem_step (by decide) (by decide) h331_step h331_good

end ConjectureAndBenchmarks

end PaperLib.Nat
