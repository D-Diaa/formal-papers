/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Nat.Squarefree

/-!
# Lehmer's Totient Conjecture and Elementary Divisibility Obstructions

This module formulates Lehmer's totient conjecture (`Nat.LehmerTotientConjecture`) and its
multiplier-indexed variant (`Nat.LehmerTotientConjectureAt`), establishes their equivalence for
multipliers $k \ge 2$, and proves Lehmer's elementary parity, squarefreeness, and prime-factor
obstructions together with the unconditional $k = 1$ base case and boundary sharpness witnesses
under standard Lean axioms.

## Main definitions

- `Nat.LehmerTotientConjecture`: the open conjecture that every integer $n \ge 2$ with
  $\varphi(n) \mid n - 1$ is prime.
- `Nat.LehmerTotientConjectureAt`: the fixed-multiplier form $k\varphi(n) \ne n - 1$ for
  composite $n \ge 2$.

## Main results

- `Nat.mul_totient_ne_sub_one_of_prime`, `Nat.lehmerTotientConjecture_iff_forall_at`,
  `Nat.LehmerTotientConjecture.at`, `Nat.LehmerTotientConjectureAt.mul_totient_ne_sub_one`: prime
  exclusion and equivalence between `LehmerTotientConjecture` and `LehmerTotientConjectureAt k`
  for all $k \ge 2$.
- `Nat.odd_of_totient_dvd_sub_one_of_not_prime`, `Nat.squarefree_of_totient_dvd_sub_one`,
  `Nat.two_le_card_primeFactors_of_totient_dvd_sub_one_of_not_prime`: Lehmer's elementary
  necessary conditions that any composite solution of $\varphi(n) \mid n - 1$ must be odd,
  squarefree, and divisible by at least two distinct primes.
- `Nat.lehmerTotientConjectureAt_one`, `Nat.not_lehmerTotient_of_one_le`,
  `Nat.not_forall_prime_mul_totient_ne_sub_one_of_one_le`, `Nat.not_totient_dvd_sub_one_nine`:
  unconditional $k = 1$ base case and sharpness witnesses for the hypothesis bounds $n \ge 2$ and
  $k \ge 2$.

## References

- D. H. Lehmer, *On Euler's totient function*, *Bull. Amer. Math. Soc.* **38** (1932), 745–751.

## Tags

Euler totient, Lehmer totient conjecture, squarefree, prime factors
-/

namespace Nat

public section

section LehmerTotientConjecture

/-! ### 1. Lehmer's Totient Conjecture and Fixed-Multiplier Equivalence -/

/-- **Lehmer's Totient Conjecture** (open; D. H. Lehmer, *Bull. Amer. Math. Soc.* **38** (1932),
745–751): every integer $n \ge 2$ satisfying $\varphi(n) \mid n - 1$ is prime. -/
@[expose] def LehmerTotientConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → n.totient ∣ n - 1 → n.Prime

/-- Definitional equality for `Nat.LehmerTotientConjecture`. -/
theorem lehmerTotientConjecture_def :
    LehmerTotientConjecture = (∀ n : ℕ, 2 ≤ n → n.totient ∣ n - 1 → n.Prime) :=
  rfl

/-- Unfolding characterization of `Nat.LehmerTotientConjecture`. -/
@[simp, grind =]
theorem lehmerTotientConjecture_iff :
    LehmerTotientConjecture ↔ ∀ n : ℕ, 2 ≤ n → n.totient ∣ n - 1 → n.Prime :=
  Iff.rfl

/-- **Fixed-multiplier Lehmer Totient Conjecture** at multiplier $k \in \mathbb{N}$: no composite
integer $n \ge 2$ satisfies $k \varphi(n) = n - 1$. -/
@[expose] def LehmerTotientConjectureAt (k : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → k * n.totient ≠ n - 1

/-- Definitional equality for `Nat.LehmerTotientConjectureAt`. -/
theorem lehmerTotientConjectureAt_def (k : ℕ) :
    LehmerTotientConjectureAt k = (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → k * n.totient ≠ n - 1) :=
  rfl

/-- Unfolding characterization of `Nat.LehmerTotientConjectureAt`. -/
@[simp, grind =]
theorem lehmerTotientConjectureAt_iff (k : ℕ) :
    LehmerTotientConjectureAt k ↔ ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → k * n.totient ≠ n - 1 :=
  Iff.rfl

/-- For any prime $n$ and multiplier $k \ge 2$, the equation $k\varphi(n) = n - 1$ has no
solution. -/
theorem mul_totient_ne_sub_one_of_prime {k n : ℕ} (hk : 2 ≤ k) (hn : n.Prime) :
    k * n.totient ≠ n - 1 := by
  rw [Nat.totient_prime hn]
  have h2 : 2 ≤ n := hn.two_le
  have hmul : 2 * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right (n - 1) hk
  omega

/-- Equivalence between `Nat.LehmerTotientConjecture` and `Nat.LehmerTotientConjectureAt k` for
all multipliers $k \ge 2$. -/
theorem lehmerTotientConjecture_iff_forall_at :
    LehmerTotientConjecture ↔ ∀ k : ℕ, 2 ≤ k → LehmerTotientConjectureAt k := by
  refine ⟨fun hL k _ n hn hnp heq ↦ ?_, fun h n hn hdvd ↦ ?_⟩
  · exact hnp (hL n hn ⟨k, by rw [← heq, mul_comm]⟩)
  · by_contra hnp
    obtain ⟨m, hm⟩ := hdvd
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · have hm_zero : m = 0 := by omega
      subst hm_zero
      omega
    · rw [mul_one] at hm
      exact hnp ((Nat.totient_eq_iff_prime (by omega)).mp hm.symm)
    · exact h m hm2 n hn hnp (by rw [mul_comm, ← hm])

/-- Specialization of `Nat.LehmerTotientConjecture` to any multiplier $k \ge 2$. -/
theorem LehmerTotientConjecture.at (hL : LehmerTotientConjecture) {k : ℕ} (hk : 2 ≤ k) :
    LehmerTotientConjectureAt k :=
  lehmerTotientConjecture_iff_forall_at.mp hL k hk

/-- Under `Nat.LehmerTotientConjectureAt k` with $k \ge 2$, the equation $k\varphi(n) = n - 1$ has
no solution $n \ge 2$ at all (prime or composite). -/
theorem LehmerTotientConjectureAt.mul_totient_ne_sub_one {k : ℕ} (hk : 2 ≤ k)
    (hLk : LehmerTotientConjectureAt k) {n : ℕ} (hn : 2 ≤ n) :
    k * n.totient ≠ n - 1 := by
  by_cases hnp : n.Prime
  · exact mul_totient_ne_sub_one_of_prime hk hnp
  · exact hLk n hn hnp

/-! ### 2. Lehmer's Elementary Necessary Conditions for Composite Solutions -/

/-- Any composite integer $n \ge 2$ satisfying $\varphi(n) \mid n - 1$ must be odd. -/
theorem odd_of_totient_dvd_sub_one_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hdvd : n.totient ∣ n - 1) : Odd n := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hn2 : 2 < n := lt_of_le_of_ne hn (by rintro rfl; exact hnp Nat.prime_two)
  have hphi_even : Even n.totient := Nat.totient_even hn2
  obtain ⟨a, ha⟩ := dvd_trans (even_iff_two_dvd.mp hphi_even) hdvd
  obtain ⟨b, hb⟩ := even_iff_two_dvd.mp heven
  omega

/-- Any integer $n \ge 2$ satisfying $\varphi(n) \mid n - 1$ is squarefree. -/
theorem squarefree_of_totient_dvd_sub_one {n : ℕ} (hn : 2 ≤ n)
    (hdvd : n.totient ∣ n - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2_dvd
  have hp2 : p ^ 2 ∣ n := by simpa [sq] using hp2_dvd
  have hphi_p2 : (p ^ 2).totient ∣ n.totient := Nat.totient_dvd_of_dvd hp2
  rw [Nat.totient_prime_pow hp (by decide)] at hphi_p2
  simp only [Nat.add_one_sub_one, pow_one] at hphi_p2
  have hp_dvd_sub : p ∣ n - 1 := dvd_trans (dvd_mul_right p (p - 1)) (dvd_trans hphi_p2 hdvd)
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by decide)) hp2
  have hp_dvd_one : p ∣ 1 := by
    have hsub := Nat.dvd_sub hp_dvd_n hp_dvd_sub
    rwa [Nat.sub_sub_self (by omega)] at hsub
  exact hp.not_dvd_one hp_dvd_one

/-- Any composite integer $n \ge 2$ satisfying $\varphi(n) \mid n - 1$ has at least two distinct
prime factors. -/
theorem two_le_card_primeFactors_of_totient_dvd_sub_one_of_not_prime {n : ℕ} (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) (hdvd : n.totient ∣ n - 1) : 2 ≤ n.primeFactors.card := by
  have hsq : Squarefree n := squarefree_of_totient_dvd_sub_one hn hdvd
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  by_contra hlt
  have hcard1 : n.primeFactors.card = 1 := by
    have hpos := Finset.card_pos.mpr hne
    omega
  obtain ⟨p, hp_pf⟩ := Finset.card_eq_one.mp hcard1
  have hp_mem : p ∈ n.primeFactors := hp_pf ▸ Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hfac_le := (Nat.squarefree_iff_factorization_le_one (by omega : n ≠ 0)).mp hsq p
  have hfac_pos : 1 ≤ n.factorization p :=
    hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  have hfac_eq : n.factorization p = 1 := by omega
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization, hp_pf, Finset.prod_singleton,
    hfac_eq, pow_one] at hprod
  exact hnp (hprod ▸ hp)

/-! ### 3. Base Case $k = 1$ and Sharpness Witnesses -/

/-- Unconditional $k = 1$ base case: `Nat.LehmerTotientConjectureAt 1` holds under standard Lean
axioms, since no composite integer $n \ge 2$ satisfies $\varphi(n) = n - 1$. -/
theorem lehmerTotientConjectureAt_one : LehmerTotientConjectureAt 1 := by
  intro n hn hnp heq
  rw [one_mul] at heq
  exact hnp ((Nat.totient_eq_iff_prime (by omega)).mp heq)

/-- Sharpness witness for the lower bound $n \ge 2$ in `Nat.LehmerTotientConjecture`: at $n = 1$,
$\varphi(1) = 1 \mid 1 - 1 = 0$, yet $1$ is not prime. -/
theorem not_lehmerTotient_of_one_le :
    ¬ (∀ n : ℕ, 1 ≤ n → n.totient ∣ n - 1 → n.Prime) := by
  intro h
  exact (by decide : ¬ Nat.Prime 1) (h 1 le_rfl (by decide))

/-- Sharpness witness for the multiplier bound $k \ge 2$ in
`Nat.mul_totient_ne_sub_one_of_prime`: at $k = 1$ and any prime (witnessed by $n = 2$),
$1 \cdot \varphi(2) = 2 - 1$. -/
theorem not_forall_prime_mul_totient_ne_sub_one_of_one_le :
    ¬ (∀ k n : ℕ, 1 ≤ k → n.Prime → k * n.totient ≠ n - 1) := by
  intro h
  exact h 1 2 le_rfl Nat.prime_two (by decide)

/-- Non-prime counterexample to $\varphi(n) \mid n - 1$ at the smallest odd composite $n = 9$:
$\varphi(9) = 6 \nmid 8$, illustrating the squarefree obstruction. -/
theorem not_totient_dvd_sub_one_nine :
    2 ≤ (9 : ℕ) ∧ ¬ (9 : ℕ).Prime ∧ ¬ (9 : ℕ).totient ∣ 9 - 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [show (9 : ℕ) = 3 ^ 2 by rfl, Nat.totient_prime_pow Nat.prime_three (by decide)]
  decide

end LehmerTotientConjecture

end

end Nat
