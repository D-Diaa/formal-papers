/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Prime.PrimePowerAP
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Linnik Bounds, Conditional GRH Prime-in-Progression Exponents, and Xylouris's Theorem

This module complements `PaperLib.NumberTheory.Prime.PrimePowerAP` and
`PaperLib.NumberTheory.Padics.RubanNorm` with:

1. **Base-case witnesses and hypothesis-sharpness counterexamples (under standard Lean axioms)**
   (unmarked, zero megatheorem axioms): concrete witnesses at $q = 2$ and $q = 4$ for both
   `PaperLib.Nat.XylourisLinnikBoundAt` (`PaperLib.Nat.xylourisLinnikBoundAt_two`,
   `PaperLib.Nat.xylourisLinnikBoundAt_four`) and the peer-reviewed $L = 5.18$ bound
   (`PaperLib.Nat.exists_prime_modEq_le_rpow_xylouris_two`,
   `PaperLib.Nat.exists_prime_modEq_le_rpow_xylouris_four`), concrete odd prime-power base-case
   witnesses at $(C, p, N, L) \in \{(1, 3, 1, 2), (1, 3, 2, 2), (1, 5, 1, 2)\}$
   (`PaperLib.Nat.primeInPrimePowerAPBoundAt_three_one_two`,
   `PaperLib.Nat.primeInPrimePowerAPBoundAt_three_two_two`,
   `PaperLib.Nat.primeInPrimePowerAPBoundAt_five_one_two`), threshold sharpness
   `PaperLib.Nat.not_xylourisLinnikBoundAt_one` and
   `PaperLib.Nat.not_exists_const_prime_modEq_le_rpow_zero`, exponent sharpness
   `PaperLib.Nat.not_exists_threshold_prime_modEq_le_self`,
   `PaperLib.Nat.not_exists_const_prime_modEq_le_rpow_of_lt_one`,
   `PaperLib.Nat.not_primeInAPBound_of_lt_one`, and
   `PaperLib.Nat.not_exists_primeInPrimePowerAPBound_le_one` showing every valid Linnik exponent
   satisfies $L > 1$ (even with an arbitrary multiplicative constant $C > 0$), and unit-radix
   obstructions `PaperLib.Nat.not_primeInPrimePowerAPBoundAt_one` and
   `PaperLib.Nat.not_admissiblePrimePowerAPExponent_one`.
2. **Conditional Generalized Riemann Hypothesis Linnik theorem (under standard Lean axioms)**
   (unmarked, zero megatheorem axioms): assuming `GeneralizedRiemannHypothesis`, for every
   $\delta > 0$ there exists $Q_0 \ge 2$ such that every coprime residue class modulo $q \ge Q_0$
   contains a prime $l \le q^{2 + \delta}$
   (`PaperLib.Nat.exists_prime_modEq_le_rpow_of_generalizedRiemannHypothesis`), yielding
   `PaperLib.Nat.primeInAPBound_of_generalizedRiemannHypothesis` and
   `PaperLib.Nat.primeInPrimePowerAPBound_of_generalizedRiemannHypothesis` for every $L > 2$,
   `PaperLib.Nat.admissiblePrimePowerAPExponent_of_generalizedRiemannHypothesis` for every
   $\tau \in (0, 1 / 2)$, and conditional Ruban $p$-adic unit approximation up to exponent $1 / 2$.
3. **Canonical peer-reviewed megatheorem pillar**:
   - `PaperLib.Nat.xylourisLinnikBound`: Xylouris's peer-reviewed general-modulus Linnik bound
     $l \le C \cdot q^{5.18}$ for all $q \ge 2$ (T. Xylouris, *On the least prime in an arithmetic
     progression and estimates for the zeros of Dirichlet $L$-functions*, *Acta Arithmetica* 150
     (2011), no. 1, 65–91, Theorem 1).
4. **Standard megatheorem corollaries** (all tagged `@[megatheorem_corollary]`): discharging
   the conditional reductions in `PaperLib.NumberTheory.Prime.PrimePowerAP` via
   `PaperLib.Nat.xylourisLinnikBound` to obtain `PaperLib.Nat.primeInAPBound_xylouris`,
   `PaperLib.Nat.primeInPrimePowerAPBound_xylouris`, asymptotic bounds $l < q^L$ ($L > 5.18$),
   admissible exponents $\tau < 1 / 5.18$ for all primes, together with Ruban $p$-adic
   fractional-norm unit approximations.

## Main results

- `PaperLib.Nat.not_xylourisLinnikBoundAt_one`, `PaperLib.Nat.xylourisLinnikBoundAt_two`,
  `PaperLib.Nat.xylourisLinnikBoundAt_four`,
  `PaperLib.Nat.exists_prime_modEq_le_rpow_xylouris_two`,
  `PaperLib.Nat.exists_prime_modEq_le_rpow_xylouris_four`,
  `PaperLib.Nat.primeInPrimePowerAPBoundAt_three_one_two`,
  `PaperLib.Nat.primeInPrimePowerAPBoundAt_three_two_two`,
  `PaperLib.Nat.primeInPrimePowerAPBoundAt_five_one_two`,
  `PaperLib.Nat.not_exists_const_prime_modEq_le_rpow_zero`,
  `PaperLib.Nat.not_exists_threshold_prime_modEq_le_self`,
  `PaperLib.Nat.not_exists_const_prime_modEq_le_rpow_of_lt_one`,
  `PaperLib.Nat.not_primeInAPBound_of_lt_one`,
  `PaperLib.Nat.not_exists_primeInPrimePowerAPBound_le_one`,
  `PaperLib.Nat.not_primeInPrimePowerAPBoundAt_one`,
  `PaperLib.Nat.not_admissiblePrimePowerAPExponent_one`
- `PaperLib.Nat.exists_prime_modEq_le_rpow_of_generalizedRiemannHypothesis`,
  `PaperLib.Nat.primeInAPBound_of_generalizedRiemannHypothesis`,
  `PaperLib.Nat.primeInPrimePowerAPBound_of_generalizedRiemannHypothesis`,
  `PaperLib.Nat.admissiblePrimePowerAPExponent_of_generalizedRiemannHypothesis`,
  `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg_of_generalizedRiemannHypothesis`
- `PaperLib.Nat.xylourisLinnikBound`
- `PaperLib.Nat.primeInAPBound_xylouris`,
  `PaperLib.Nat.exists_threshold_prime_modEq_lt_rpow_of_gt_xylouris`,
  `PaperLib.Nat.primeInAPBound_of_gt_xylouris`,
  `PaperLib.Nat.primeInPrimePowerAPBound_xylouris`,
  `PaperLib.Nat.primeInPrimePowerAPBound_of_gt_xylouris`,
  `PaperLib.Nat.admissiblePrimePowerAPExponent_of_lt_inv_xylouris`,
  `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg_of_lt_inv_xylouris`

## References

- T. Xylouris, *On the least prime in an arithmetic progression and estimates for the zeros of
  Dirichlet $L$-functions*, *Acta Arithmetica* 150 (2011), no. 1, 65–91, Theorem 1,
  DOI: `10.4064/aa150-1-4`.
-/

public section

open Finset

namespace PaperLib.Nat

/-! ### 1. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardLeanAxiomsWitnesses

/-- Threshold-sharpness obstruction at $(C, q) = (1, 1)$: `PaperLib.Nat.XylourisLinnikBoundAt 1 1`
is false because $1 \cdot 1^5 = 1$ admits no prime $l \le 1$, showing that $Q_0 \ge 2$ is necessary
in `PaperLib.Nat.PrimeInAPBound` and `PaperLib.Nat.xylourisLinnikBound`. -/
theorem not_xylourisLinnikBoundAt_one : ¬ XylourisLinnikBoundAt 1 1 := fun h ↦ by
  obtain ⟨l, hl_prime, _, hl_le⟩ := (xylourisLinnikBoundAt_iff.mp h) 1 (Nat.coprime_one_left 1)
  have : (l : ℝ) ≤ 1 := hl_le.trans_eq (by norm_num)
  have : l ≤ 1 := by exact_mod_cast this
  exact absurd hl_prime.two_le (by omega)

/-- Base-case witness at $(C, q) = (1, 2)$: every odd residue class modulo $2$ is represented by
the prime $3 \le 1 \cdot 2^5 = 32$. -/
theorem xylourisLinnikBoundAt_two : XylourisLinnikBoundAt 1 2 := by
  rw [xylourisLinnikBoundAt_iff]
  intro a ha
  refine ⟨3, Nat.prime_three, ?_, by norm_num⟩
  rw [Nat.ModEq]
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · exact False.elim (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp ha.symm)
      (Nat.dvd_of_mod_eq_zero h0))
  · rw [h1]

/-- Base-case witness at $(C, q) = (1, 4)$: the coprime residue classes $1, 3 \pmod 4$ are
represented by the primes $5, 3 \le 1 \cdot 4^5 = 1024$. -/
theorem xylourisLinnikBoundAt_four : XylourisLinnikBoundAt 1 4 := by
  rw [xylourisLinnikBoundAt_iff]
  intro a ha
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hcop : (a % 4).Coprime 4 := by rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  interval_cases hr : a % 4
  · exfalso; revert hcop; decide
  · exact ⟨5, Nat.prime_five, by rw [Nat.ModEq, hr], by norm_num⟩
  · exfalso; revert hcop; decide
  · exact ⟨3, Nat.prime_three, by rw [Nat.ModEq, hr], by norm_num⟩

/-- Base-case witness for `PaperLib.Nat.xylourisLinnikBound` at $q = 2$ with $C = 1$: every odd
residue class modulo $2$ is represented by $3 \le 2^5 \le 1 \cdot 2^{5.18}$. -/
theorem exists_prime_modEq_le_rpow_xylouris_two (a : ℕ) (ha : a.Coprime 2) :
    ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD 2] ∧ (l : ℝ) ≤ 1 * (2 : ℝ) ^ (5.18 : ℝ) := by
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ :=
    (xylourisLinnikBoundAt_iff.mp xylourisLinnikBoundAt_two) a ha
  refine ⟨l, hl_prime, hl_mod, ?_⟩
  rw [one_mul] at hl_le ⊢
  rw [← Real.rpow_natCast] at hl_le
  exact hl_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- Base-case witness for `PaperLib.Nat.xylourisLinnikBound` at $q = 4$ with $C = 1$: every coprime
residue class modulo $4$ is represented by a prime $l \le 4^5 \le 1 \cdot 4^{5.18}$. -/
theorem exists_prime_modEq_le_rpow_xylouris_four (a : ℕ) (ha : a.Coprime 4) :
    ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD 4] ∧ (l : ℝ) ≤ 1 * (4 : ℝ) ^ (5.18 : ℝ) := by
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ :=
    (xylourisLinnikBoundAt_iff.mp xylourisLinnikBoundAt_four) a ha
  refine ⟨l, hl_prime, hl_mod, ?_⟩
  rw [one_mul] at hl_le ⊢
  rw [← Real.rpow_natCast] at hl_le
  exact hl_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

private lemma exists_prime_modEq_le_of_forall_lt {q B : ℕ} (hq : 0 < q)
    (hfin : ∀ r < q, r.Coprime q → ∃ l : ℕ, l.Prime ∧ l ≤ B ∧ l % q = r)
    {a : ℕ} (ha : a.Coprime q) : ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ l ≤ B := by
  obtain ⟨l, hl_prime, hl_le, hl_mod⟩ := hfin (a % q) (Nat.mod_lt a hq)
    (by rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm])
  exact ⟨l, hl_prime, hl_mod, hl_le⟩

/-- Concrete odd prime-power base-case witness at $(C, p, N, L) = (1, 3, 1, 2)$: coprime classes
modulo $3^1$ are represented by primes in $\{2, 7\} \le 9 = 1 \cdot 3^{2 \cdot 1}$. -/
theorem primeInPrimePowerAPBoundAt_three_one_two : PrimeInPrimePowerAPBoundAt 1 3 1 2 := by
  rw [primeInPrimePowerAPBoundAt_iff]
  have hfin : ∀ r < 3, r.Coprime 3 →
      ∃ l ∈ ({2, 7} : Finset ℕ), l.Prime ∧ l ≤ 9 ∧ l % 3 = r := by decide
  intro a ha
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := exists_prime_modEq_le_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) (by simpa using ha)
  refine ⟨l, hl_prime, by simpa using hl_mod, ?_⟩
  exact (show (l : ℝ) ≤ (9 : ℝ) by exact_mod_cast hl_le).trans_eq (by norm_num)

/-- Concrete odd prime-power base-case witness at $(C, p, N, L) = (1, 3, 2, 2)$: coprime classes
modulo $3^2 = 9$ are represented by primes in $\{2, 5, 7, 13, 17, 19\} \le 81 = 1 \cdot 3^4$. -/
theorem primeInPrimePowerAPBoundAt_three_two_two : PrimeInPrimePowerAPBoundAt 1 3 2 2 := by
  rw [primeInPrimePowerAPBoundAt_iff]
  have hfin : ∀ r < 9, r.Coprime 9 →
      ∃ l ∈ ({2, 5, 7, 13, 17, 19} : Finset ℕ), l.Prime ∧ l ≤ 81 ∧ l % 9 = r := by decide
  intro a ha
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := exists_prime_modEq_le_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) (by simpa using ha)
  refine ⟨l, hl_prime, by simpa using hl_mod, ?_⟩
  exact (show (l : ℝ) ≤ (81 : ℝ) by exact_mod_cast hl_le).trans_eq (by norm_num)

/-- Concrete odd prime-power base-case witness at $(C, p, N, L) = (1, 5, 1, 2)$: coprime classes
modulo $5^1$ are represented by primes in $\{2, 3, 11, 19\} \le 25 = 1 \cdot 5^{2 \cdot 1}$. -/
theorem primeInPrimePowerAPBoundAt_five_one_two : PrimeInPrimePowerAPBoundAt 1 5 1 2 := by
  rw [primeInPrimePowerAPBoundAt_iff]
  have hfin : ∀ r < 5, r.Coprime 5 →
      ∃ l ∈ ({2, 3, 11, 19} : Finset ℕ), l.Prime ∧ l ≤ 25 ∧ l % 5 = r := by decide
  intro a ha
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := exists_prime_modEq_le_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) (by simpa using ha)
  refine ⟨l, hl_prime, by simpa using hl_mod, ?_⟩
  exact (show (l : ℝ) ≤ (25 : ℝ) by exact_mod_cast hl_le).trans_eq (by norm_num)

/-- Modulus-sharpness counterexample for `PaperLib.Nat.xylourisLinnikBound` at $q = 0$: no constant
$C$ can witness a prime $l \equiv 1 \pmod 0$ since $l \equiv 1 \pmod 0$ forces $l = 1$. -/
theorem not_exists_const_prime_modEq_le_rpow_zero (C : ℝ) :
    ¬ ∀ a : ℕ, a.Coprime 0 →
        ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD 0] ∧ (l : ℝ) ≤ C * (0 : ℝ) ^ (5.18 : ℝ) := by
  intro h
  obtain ⟨l, hl_prime, hl_mod, _⟩ := h 1 (Nat.coprime_one_left 0)
  rw [Nat.modEq_zero_iff] at hl_mod
  exact Nat.not_prime_one (hl_mod ▸ hl_prime)

/-- Exponent-sharpness counterexample for general Linnik bounds: no threshold $Q_0$ can guarantee a
prime $l \equiv a \pmod q$ with $l \le q$, since at $a = 1$ and $q \ge 2$ the unique positive
integer $\le q$ congruent to $1 \pmod q$ is $1$, which is not prime. -/
theorem not_exists_threshold_prime_modEq_le_self :
    ¬ ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ a : ℕ, a.Coprime q →
      ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ l ≤ q := by
  rintro ⟨Q₀, hQ₀⟩
  set q := max Q₀ 2
  have hq2 : 2 ≤ q := le_max_right Q₀ 2
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hQ₀ q (le_max_left Q₀ 2) 1 (Nat.coprime_one_left q)
  have hl2 : 2 ≤ l := hl_prime.two_le
  rcases lt_or_eq_of_le hl_le with hlt | rfl
  · rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq2] at hl_mod
    omega
  · rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt hq2] at hl_mod
    omega

/-- Exponent-sharpness counterexample for `PaperLib.Nat.PrimeInAPBound`: for any real
$L < 1$, no asymptotic Linnik bound holds at exponent $L$ (even with an arbitrary constant
$C > 0$ and threshold $Q_0 \in \mathbb{N}$). -/
theorem not_primeInAPBound_of_lt_one {L : ℝ} (hL : L < 1) : ¬ PrimeInAPBound L := by
  intro hBound
  obtain ⟨C, hC_pos, Q₀, hQ₀⟩ := primeInAPBound_iff.mp hBound
  have hδ : 0 < 1 - L := sub_pos.mpr hL
  set q : ℕ := max (max Q₀ 2) (⌈C ^ (1 / (1 - L))⌉₊ + 1)
  have hQ₀_le : Q₀ ≤ q := (le_max_left Q₀ 2).trans (le_max_left _ _)
  have hq2 : 2 ≤ q := (le_max_right Q₀ 2).trans (le_max_left _ _)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hQ₀ q hQ₀_le 1 (Nat.coprime_one_left q)
  have hl_gt_q : q < l := by
    by_contra! hle
    have hl2 : 2 ≤ l := hl_prime.two_le
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq2] at hl_mod
      omega
    · rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt hq2] at hl_mod
      omega
  have hq_gt : C ^ (1 / (1 - L)) < (q : ℝ) := by
    have h1 : C ^ (1 / (1 - L)) < (⌈C ^ (1 / (1 - L))⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil _).trans_lt (by linarith)
    have h2 : (⌈C ^ (1 / (1 - L))⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast le_max_right _ _
    exact h1.trans_le h2
  have hC_lt : C < (q : ℝ) ^ (1 - L) := by
    have h := Real.rpow_lt_rpow (by positivity) hq_gt hδ
    rwa [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hCq_lt : C * (q : ℝ) ^ L < (q : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hq_pos L)
    rwa [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one] at hmul
  have hl_gt_real : (q : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hl_gt_q
  linarith

/-- Sublinear-exponent sharpness counterexample for `PaperLib.Nat.xylourisLinnikBound`: for any
$L < 1$, no constant $C > 0$ can satisfy $l \le C \cdot q^L$ for all $q \ge 2$ and $\gcd(a, q) = 1$,
since any prime $l \equiv 1 \pmod q$ satisfies $l \ge q + 1 > C \cdot q^L$ for sufficiently large
$q$. -/
theorem not_exists_const_prime_modEq_le_rpow_of_lt_one {L : ℝ} (hL : L < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ q ≥ (2 : ℕ), ∀ a : ℕ, a.Coprime q →
      ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ L :=
  fun ⟨C, hC_pos, hbound⟩ ↦
    not_primeInAPBound_of_lt_one hL (primeInAPBound_iff.mpr ⟨C, hC_pos, 2, hbound⟩)

/-- Exponent-sharpness counterexample for prime-power Linnik bounds: for every radix $p \ge 2$, no
Linnik exponent $L \le 1$ satisfies `PaperLib.Nat.PrimeInPrimePowerAPBound p L` (even with an
arbitrary constant $C > 0$). -/
theorem not_exists_primeInPrimePowerAPBound_le_one {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ L ≤ (1 : ℝ), PrimeInPrimePowerAPBound p L := by
  rintro ⟨L, hL, hBound⟩
  obtain ⟨C, hC_pos, N₀, hN₀⟩ := primeInPrimePowerAPBound_iff.mp hBound
  set B : ℝ :=
    max (max 4 (16 * C ^ 2 * (p : ℝ) ^ 2)) (Real.exp (4 * Real.log 4 * C * (p : ℝ) + 1))
  set N : ℕ := max (max N₀ 1) (⌈B / C⌉₊ + 1)
  have hN₀_le : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  set x : ℝ := C * (p : ℝ) ^ N
  have hx_gt_B : B < x := by
    have hBC_lt : B / C < (N : ℝ) := by
      have h1 : B / C ≤ (⌈B / C⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈B / C⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      exact h1.trans_lt h2
    have hN_lt_pN : N < p ^ N :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp N)
    have hN_lt_real : (N : ℝ) < (p : ℝ) ^ N := by exact_mod_cast hN_lt_pN
    simpa [x, mul_comm] using (div_lt_iff₀ hC_pos).mp (hBC_lt.trans hN_lt_real)
  have hx_ge4 : 4 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_gt_B.le
  have hx_ge16 : 16 * C ^ 2 * (p : ℝ) ^ 2 ≤ x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hx_gt_B.le
  have hx_ge_exp : Real.exp (4 * Real.log 4 * C * (p : ℝ) + 1) ≤ x :=
    (le_max_right _ _).trans hx_gt_B.le
  have hx_pos : 0 < x := by linarith
  set P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  have hcop : ∀ k : Fin (p ^ (N - 1)), (1 + k.1 * p).Coprime (p ^ N) := by
    intro k
    refine Nat.Coprime.pow_right N ?_
    refine Nat.coprime_of_dvd fun q hq hqa hqp ↦ ?_
    exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hqp k.1)).mp hqa)
  have hwitness : ∀ k : Fin (p ^ (N - 1)), ∃ l ∈ P, l % (p ^ N) = 1 + k.1 * p := by
    intro k
    obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hN₀ N hN₀_le (1 + k.1 * p) (hcop k)
    have hpow_le : (p : ℝ) ^ (L * (N : ℝ)) ≤ (p : ℝ) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp1
        (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hl_le_x : (l : ℝ) ≤ x :=
      hl_le.trans (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
    have hl_mem : l ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hl_le_x), hl_prime⟩
    have ha_lt : 1 + k.1 * p < p ^ N := by
      have hk1 : k.1 + 1 ≤ p ^ (N - 1) := k.isLt
      calc 1 + k.1 * p < p + k.1 * p := by omega
        _ = (k.1 + 1) * p := by ring
        _ ≤ p ^ (N - 1) * p := Nat.mul_le_mul_right p hk1
        _ = p ^ N := by rw [← pow_succ, Nat.sub_add_cancel hN1]
    refine ⟨l, hl_mem, ?_⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt] at hl_mod
    exact hl_mod
  choose f hf_mem hf_mod using hwitness
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hfeq
    have hmod : 1 + k₁.1 * p = 1 + k₂.1 * p := by rw [← hf_mod k₁, ← hf_mod k₂, hfeq]
    have hmul : k₁.1 * p = k₂.1 * p := by omega
    exact Fin.ext (Nat.mul_right_cancel (by omega : 0 < p) hmul)
  have hP_ge : p ^ (N - 1) ≤ P.card := by
    have himg : (Finset.univ : Finset (Fin (p ^ (N - 1)))).image f ⊆ P := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨k, _, rfl⟩
      exact hf_mem k
    calc p ^ (N - 1)
        = (Finset.univ : Finset (Fin (p ^ (N - 1)))).card := by simp
      _ = ((Finset.univ : Finset (Fin (p ^ (N - 1)))).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ P.card := Finset.card_le_card himg
  set P_lo : Finset ℕ := P.filter (fun l ↦ l ≤ ⌊Real.sqrt x⌋₊)
  set S : Finset ℕ := P.filter (fun l ↦ ⌊Real.sqrt x⌋₊ < l)
  have hP_split : P.card = P_lo.card + S.card := by
    have hdisj : Disjoint P_lo S := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : P_lo ∪ S = P := by
      ext l
      simp only [P_lo, S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt l ⌊Real.sqrt x⌋₊ with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hPlo_le : (P_lo.card : ℝ) ≤ Real.sqrt x := by
    have hsub : P_lo ⊆ Finset.Ioc 0 ⌊Real.sqrt x⌋₊ := by
      intro l hl
      obtain ⟨hlP, hle⟩ := Finset.mem_filter.mp hl
      obtain ⟨_, hl_prime⟩ := Finset.mem_filter.mp hlP
      exact Finset.mem_Ioc.mpr ⟨hl_prime.pos, hle⟩
    have hcard : P_lo.card ≤ ⌊Real.sqrt x⌋₊ :=
      (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc 0 _)
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.sqrt_nonneg x))
  have hp_pow_split : (p : ℝ) ^ N = (p : ℝ) * (p : ℝ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
  have hsqrt_le : Real.sqrt x ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (N - 1) := by
    have h16 : 16 * C * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ N := by
      have hmul : C * (16 * C * (p : ℝ) ^ 2) ≤ C * (p : ℝ) ^ N := by
        calc C * (16 * C * (p : ℝ) ^ 2) = 16 * C ^ 2 * (p : ℝ) ^ 2 := by ring
          _ ≤ x := hx_ge16
      exact le_of_mul_le_mul_left hmul hC_pos
    have h4x_sq : 4 * x * (p : ℝ) ^ 2 ≤ ((p : ℝ) ^ (N - 1)) ^ 2 * (p : ℝ) ^ 2 := by
      calc 4 * x * (p : ℝ) ^ 2
          = (4 * C * (p : ℝ) ^ 2) * (p : ℝ) ^ N := by dsimp only [x]; ring
        _ ≤ (p : ℝ) ^ N * (p : ℝ) ^ N := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [sq_nonneg (p : ℝ)]
        _ = ((p : ℝ) ^ (N - 1)) ^ 2 * (p : ℝ) ^ 2 := by rw [hp_pow_split]; ring
    have h4x_le : 4 * x ≤ ((p : ℝ) ^ (N - 1)) ^ 2 :=
      le_of_mul_le_mul_right h4x_sq (sq_pos_of_pos hp_pos)
    have hx_le_sq : x ≤ ((1 / 2 : ℝ) * (p : ℝ) ^ (N - 1)) ^ 2 := by linarith
    calc Real.sqrt x ≤ Real.sqrt (((1 / 2 : ℝ) * (p : ℝ) ^ (N - 1)) ^ 2) :=
          Real.sqrt_le_sqrt hx_le_sq
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ (N - 1) := Real.sqrt_sq (by positivity)
  have hlogx_gt : 4 * Real.log 4 * C * (p : ℝ) < Real.log x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rw [Real.log_exp] at hlog
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hS_lt : (S.card : ℝ) < (1 / 2 : ℝ) * (p : ℝ) ^ (N - 1) := by
    have hsum_lo : (S.card : ℝ) * (Real.log x / 2) ≤ ∑ l ∈ S, Real.log (l : ℝ) := by
      calc (S.card : ℝ) * (Real.log x / 2)
          = ∑ _l ∈ S, (Real.log x / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ l ∈ S, Real.log (l : ℝ) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl_gt : Real.sqrt x < (l : ℝ) :=
              Nat.lt_of_floor_lt (Finset.mem_filter.mp hl).2
            have hsqrt_log : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
            rw [← hsqrt_log]
            exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hl_gt.le
    have hsum_theta : ∑ l ∈ S, Real.log (l : ℝ) ≤ Chebyshev.theta x := by
      have hSP : S ⊆ P := Finset.filter_subset _ _
      have hle_P : ∑ l ∈ S, Real.log (l : ℝ) ≤ ∑ l ∈ P, Real.log (l : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSP fun l hl _ ↦
          Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hl).2.one_le)
      refine hle_P.trans_eq ?_
      rw [Chebyshev.theta_eq_sum_Icc]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [P, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc, Nat.zero_le, true_and]
    have htheta_ub : Chebyshev.theta x ≤ Real.log 4 * x :=
      Chebyshev.theta_le_log4_mul_x hx_pos.le
    have hS_mul : (S.card : ℝ) * (Real.log x / 2) ≤ Real.log 4 * x :=
      hsum_lo.trans (hsum_theta.trans htheta_ub)
    have hS_div : (S.card : ℝ) ≤ (2 * Real.log 4 * x) / Real.log x := by
      rw [le_div_iff₀ hlogx_pos]
      linarith
    have hdiv_lt : (2 * Real.log 4 * x) / Real.log x < (1 / 2 : ℝ) * (p : ℝ) ^ (N - 1) := by
      rw [div_lt_iff₀ hlogx_pos]
      have h4log4_eq : 2 * Real.log 4 * x =
          (4 * Real.log 4 * C * (p : ℝ)) * ((1 / 2 : ℝ) * (p : ℝ) ^ (N - 1)) := by
        dsimp only [x]
        rw [hp_pow_split]
        ring
      rw [h4log4_eq]
      exact (mul_lt_mul_of_pos_right hlogx_gt
        (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (pow_pos hp_pos (N - 1)))).trans_eq
        (mul_comm (Real.log x) _)
    exact hS_div.trans_lt hdiv_lt
  have hP_lt : (P.card : ℝ) < (p : ℝ) ^ (N - 1) := by
    have hP_cast : (P.card : ℝ) = (P_lo.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hP_split
    linarith [hPlo_le.trans hsqrt_le]
  have hP_ge_real : (p : ℝ) ^ (N - 1) ≤ (P.card : ℝ) := by exact_mod_cast hP_ge
  linarith

/-- Non-tautology obstruction at the unit radix $p = 1$ with constant $C < 2$:
`PaperLib.Nat.PrimeInPrimePowerAPBoundAt C 1 N L` fails for every $N \in \mathbb{N}$ and
$L \in \mathbb{R}$ because $C \cdot 1^{L N} = C < 2$. -/
theorem not_primeInPrimePowerAPBoundAt_one {C : ℝ} (hC : C < 2) (N : ℕ) (L : ℝ) :
    ¬ PrimeInPrimePowerAPBoundAt C 1 N L := by
  intro h
  obtain ⟨l, hl_prime, _, hl_le⟩ := (primeInPrimePowerAPBoundAt_iff.mp h) 1 (Nat.coprime_one_left _)
  rw [Nat.cast_one, Real.one_rpow, mul_one] at hl_le
  linarith [show (2 : ℝ) ≤ l from Nat.ofNat_le_cast.mpr hl_prime.two_le]

/-- Non-tautology obstruction at the unit radix $p = 1$:
`PaperLib.Nat.AdmissiblePrimePowerAPExponent 1 τ` is false for every $\tau \in \mathbb{R}$ because
$1^K = 1 < 2$. -/
theorem not_admissiblePrimePowerAPExponent_one (τ : ℝ) :
    ¬ AdmissiblePrimePowerAPExponent 1 τ := by
  intro h
  obtain ⟨K₀, _, hK₀⟩ := admissiblePrimePowerAPExponent_iff.mp h
  obtain ⟨l, hl_prime, hl_le, _⟩ := hK₀ K₀ le_rfl 1 (Nat.coprime_one_left _)
  rw [one_pow] at hl_le
  exact absurd hl_prime.two_le (by omega)

end StandardLeanAxiomsWitnesses

/-! ### 2. Conditional GRH Linnik Bound ($L = 2 + \delta$, $0 < \tau < 1 / 2$) (under standard Lean
  axioms) -/

section ConditionalGRHLinnik

private lemma norm_dirichletCharacter_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : ZMod q) : ‖χ z‖ ≤ 1 := by
  by_cases hz : IsUnit z
  · obtain ⟨u, rfl⟩ := hz
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_pos.ne').le
  · rw [MulChar.map_nonunit χ hz, norm_zero]
    exact zero_le_one

private lemma sum_log_not_coprime_primes_le_log {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ) :
    ∑ p ∈ S.filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime q), Real.log p ≤ Real.log q := by
  have hsub : S.filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime q) ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨_, hp_prime, hncop⟩ := Finset.mem_filter.mp hp
    have hdvd : p ∣ q := by
      by_contra hndvd
      exact hncop ((hp_prime.coprime_iff_not_dvd).mpr hndvd)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
  have hle1 : ∑ p ∈ S.filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime q), Real.log p ≤
      ∑ p ∈ q.primeFactors, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hprod_le_real : ∏ p ∈ q.primeFactors, (p : ℝ) ≤ q := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hprod_le
  rw [← Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    at hle1
  exact hle1.trans (Real.log_le_log hprod_pos hprod_le_real)

private lemma weightedTheta_progression_lower_bound {q a : ℕ} [NeZero q] (hq1 : 1 ≤ q)
    (ha : a.Coprime q) {x C : ℝ} (hC_nn : 0 ≤ C) (hx0 : 0 < x)
    (hwt : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖DirichletCharacter.weightedTheta x χ‖ ≤ C * x ^ (1 / 2 : ℝ) * Real.log q) :
    Chebyshev.weightedTheta x - Real.log q -
        (q : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log q) ≤
      (q.totient : ℝ) *
        ∑ p ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ p ≡ a [MOD q]),
          (1 - (p : ℝ) / x) * Real.log p := by
  classical
  set P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  set P_mod : Finset ℕ := P.filter (fun p : ℕ ↦ p ≡ a [MOD q])
  set S : ℝ := ∑ p ∈ P_mod, (1 - (p : ℝ) / x) * Real.log p
  set u : ZMod q := (a : ZMod q)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hu_inv : IsUnit u⁻¹ :=
    isUnit_iff_exists.mpr ⟨u, ZMod.inv_mul_of_unit u hu, ZMod.mul_inv_of_unit u hu⟩
  have horth : ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * DirichletCharacter.weightedTheta x χ =
      (((q.totient : ℝ) * S : ℝ) : ℂ) := by
    simp_rw [DirichletCharacter.weightedTheta_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ p ∈ P,
        (∑ χ : DirichletCharacter ℂ q,
          χ u⁻¹ * (((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ))) =
        if p ≡ a [MOD q] then
          (((q.totient : ℝ) * ((1 - (p : ℝ) / x) * Real.log p) : ℝ) : ℂ)
        else 0 := by
      intro p _
      calc ∑ χ : DirichletCharacter ℂ q,
              χ u⁻¹ * (((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ))
          = (((1 - (p : ℝ) / x : ℝ) : ℂ) * (Real.log p : ℂ)) *
              ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ (p : ZMod q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ ↦ by ring
        _ = (((1 - (p : ℝ) / x : ℝ) : ℂ) * (Real.log p : ℂ)) *
              (if u = (p : ZMod q) then (q.totient : ℂ) else 0) := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (p : ZMod q)]
        _ = if p ≡ a [MOD q] then
              (((q.totient : ℝ) * ((1 - (p : ℝ) / x) * Real.log p) : ℝ) : ℂ) else 0 := by
            have heq : (u = (p : ZMod q)) ↔ p ≡ a [MOD q] := by
              rw [eq_comm, ZMod.natCast_eq_natCast_iff]
            split_ifs with h1 h2 h2
            · push_cast; ring
            · exact absurd (heq.mp h1) h2
            · exact absurd (heq.mpr h2) h1
            · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    simp only [S, P_mod, Finset.mul_sum, Complex.ofReal_sum]
  have hre_eq : (q.totient : ℝ) * S =
      ((1 : DirichletCharacter ℂ q) u⁻¹ *
        DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ q)).re +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        (χ u⁻¹ * DirichletCharacter.weightedTheta x χ).re := by
    have hre := congrArg Complex.re horth
    rw [Complex.ofReal_re, Complex.re_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))] at hre
    exact hre.symm
  have hprinc : Chebyshev.weightedTheta x - Real.log q ≤
      ((1 : DirichletCharacter ℂ q) u⁻¹ *
        DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ q)).re := by
    rw [MulChar.one_apply hu_inv, one_mul, DirichletCharacter.weightedTheta_def, Complex.re_sum]
    have hsplit : Chebyshev.weightedTheta x -
        (∑ p ∈ P, (((1 - (p : ℝ) / x : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) p *
          (Real.log p : ℂ)).re) =
        ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime q),
          (1 - (p : ℝ) / x) * Real.log p := by
      rw [Chebyshev.weightedTheta_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ P,
          (1 - (p : ℝ) / x) * Real.log p -
            (((1 - (p : ℝ) / x : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) p *
              (Real.log p : ℂ)).re =
          if ¬ p.Coprime q then (1 - (p : ℝ) / x) * Real.log p else 0 := by
        intro p _
        split_ifs with hncp
        · have hp_unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hncp
          simp only [MulChar.one_apply hp_unit, mul_one, ← Complex.ofReal_mul,
            Complex.ofReal_re, sub_self]
        · have hp_nunit : ¬ IsUnit (p : ZMod q) := fun hu' ↦
            hncp ((ZMod.isUnit_iff_coprime p q).mp hu')
          simp only [MulChar.map_nonunit _ hp_nunit, mul_zero, zero_mul, Complex.zero_re, sub_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
    have hbad_le : ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime q),
        (1 - (p : ℝ) / x) * Real.log p ≤ Real.log q := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (sum_log_not_coprime_primes_le_log hq1 (Finset.Iic ⌊x⌋₊))
      obtain ⟨_, hp_prime, _⟩ := Finset.mem_filter.mp hp
      have hw1 : 1 - (p : ℝ) / x ≤ 1 := sub_le_self 1 (by positivity)
      calc (1 - (p : ℝ) / x) * Real.log p ≤ 1 * Real.log p :=
            mul_le_mul_of_nonneg_right hw1
              (Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_le))
        _ = Real.log p := one_mul _
    linarith
  have hnonprinc : -((q : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log q)) ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        (χ u⁻¹ * DirichletCharacter.weightedTheta x χ).re := by
    have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        -(C * x ^ (1 / 2 : ℝ) * Real.log q) ≤
          (χ u⁻¹ * DirichletCharacter.weightedTheta x χ).re := by
      intro χ hχ
      have hnorm : ‖χ u⁻¹ * DirichletCharacter.weightedTheta x χ‖ ≤
          C * x ^ (1 / 2 : ℝ) * Real.log q := by
        rw [norm_mul]
        calc ‖χ u⁻¹‖ * ‖DirichletCharacter.weightedTheta x χ‖
            ≤ 1 * (C * x ^ (1 / 2 : ℝ) * Real.log q) :=
              mul_le_mul (norm_dirichletCharacter_le_one χ u⁻¹)
                (hwt χ (Finset.mem_erase.mp hχ).1) (norm_nonneg _) zero_le_one
          _ = C * x ^ (1 / 2 : ℝ) * Real.log q := one_mul _
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1]
    have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) ≤ q := by
      have hc1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card ≤
          (Finset.univ : Finset (DirichletCharacter ℂ q)).card := Finset.card_erase_le
      have hc2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
      exact_mod_cast (hc1.trans_eq hc2).trans (Nat.totient_le q)
    calc -((q : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log q))
        ≤ -((((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
            (C * x ^ (1 / 2 : ℝ) * Real.log q)) := by
          gcongr
      _ = ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            -(C * x ^ (1 / 2 : ℝ) * Real.log q) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            (χ u⁻¹ * DirichletCharacter.weightedTheta x χ).re :=
          Finset.sum_le_sum hterm
  linarith

/-- **Conditional Linnik theorem under the Generalized Riemann Hypothesis** (standard Lean axioms
only): assuming `GeneralizedRiemannHypothesis`, for every $\delta > 0$ there exists $Q_0 \ge 2$
such that for every modulus $q \ge Q_0$ and every $a \in \mathbb{N}$ coprime to $q$, there exists a
prime $l \equiv a \pmod q$ satisfying $l \le q^{2 + \delta}$. -/
theorem exists_prime_modEq_le_rpow_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q ≥ Q₀, ∀ a : ℕ, a.Coprime q →
      ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ (q : ℝ) ^ (2 + δ) := by
  classical
  obtain ⟨C, hC_pos, hwt⟩ :=
    DirichletCharacter.exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis
      (σ₀ := 1 / 2) le_rfl (by norm_num)
  obtain ⟨X₀, hX₀_ge, hw_lo⟩ := Chebyshev.exists_weightedTheta_ge_quarter_self
  set M : ℝ := 16 * (1 + C) / δ
  have hM_pos : 0 < M := by positivity
  set Q₀ : ℕ := max 3 (max (⌈M ^ (4 / δ)⌉₊ + 1) ⌈X₀⌉₊)
  refine ⟨Q₀, le_trans (by decide : 2 ≤ 3) (le_max_left _ _), fun q hq a ha ↦ ?_⟩
  have hq3 : 3 ≤ q := (le_max_left _ _).trans hq
  have : NeZero q := ⟨by omega⟩
  have hq_pos : 0 < (q : ℝ) := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  set x : ℝ := (q : ℝ) ^ (2 + δ)
  have hx_ge_q : (q : ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : (1 : ℝ) ≤ 2 + δ)
  have hx_X₀ : X₀ ≤ x := by
    have hq_X₀ : X₀ ≤ (q : ℝ) := (Nat.le_ceil X₀).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
    exact hq_X₀.trans hx_ge_q
  have hx2 : 2 ≤ x := hX₀_ge.trans hx_X₀
  have hx_pos : 0 < x := by linarith
  set P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  set P_mod : Finset ℕ := P.filter (fun p : ℕ ↦ p ≡ a [MOD q])
  set S : ℝ := ∑ p ∈ P_mod, (1 - (p : ℝ) / x) * Real.log p
  have hQRH : DirichletCharacter.ModQuasiRiemannHypothesis q (1 / 2) :=
    hGRH.modQuasiRiemannHypothesis q le_rfl
  have h_orth_princ := weightedTheta_progression_lower_bound (by omega) ha hC_pos.le hx_pos
    (fun χ hχ_ne ↦ hwt q hq3 hQRH χ hχ_ne x hx2)
  have hS_pos_mul : 0 < (q.totient : ℝ) * S := by
    have hmain_lo : x / 4 ≤ Chebyshev.weightedTheta x := hw_lo x hx_X₀
    have hx_half : (q : ℝ) * x ^ (1 / 2 : ℝ) = (q : ℝ) ^ (2 + δ / 2) := by
      dsimp only [x]
      rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_one_add' hq_pos.le (by linarith)]
      ring_nf
    have hlogq_bd : Real.log q ≤ (4 / δ) * (q : ℝ) ^ (δ / 4) := by
      have h := Real.log_le_rpow_div hq_pos.le (by positivity : 0 < δ / 4)
      linarith [show (q : ℝ) ^ (δ / 4) / (δ / 4) = (4 / δ) * (q : ℝ) ^ (δ / 4) by ring]
    have h1_le_pow : 1 ≤ (q : ℝ) ^ (2 + δ / 2) :=
      Real.one_le_rpow hq1 (by linarith)
    have herr_bd : Real.log q + (q : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log q) ≤
        (4 * (1 + C) / δ) * (q : ℝ) ^ (2 + 3 * δ / 4) := by
      have hfactor : Real.log q + (q : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log q) =
          (1 + C * ((q : ℝ) * x ^ (1 / 2 : ℝ))) * Real.log q := by ring
      rw [hfactor, hx_half]
      have h1C : 1 + C * (q : ℝ) ^ (2 + δ / 2) ≤ (1 + C) * (q : ℝ) ^ (2 + δ / 2) := by
        nlinarith
      calc (1 + C * (q : ℝ) ^ (2 + δ / 2)) * Real.log q
          ≤ ((1 + C) * (q : ℝ) ^ (2 + δ / 2)) * ((4 / δ) * (q : ℝ) ^ (δ / 4)) :=
            mul_le_mul h1C hlogq_bd (Real.log_nonneg hq1) (by positivity)
        _ = (4 * (1 + C) / δ) * ((q : ℝ) ^ (2 + δ / 2) * (q : ℝ) ^ (δ / 4)) := by ring
        _ = (4 * (1 + C) / δ) * (q : ℝ) ^ (2 + 3 * δ / 4) := by
            rw [← Real.rpow_add hq_pos]; ring_nf
    have hq_gt_M : M ^ (4 / δ) < (q : ℝ) := by
      have hceil_lt : M ^ (4 / δ) < (⌈M ^ (4 / δ)⌉₊ : ℝ) + 1 :=
        (Nat.le_ceil _).trans_lt (by linarith)
      have hle_q : (⌈M ^ (4 / δ)⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hq)
      exact hceil_lt.trans_le hle_q
    have hM_lt_qpow : M < (q : ℝ) ^ (δ / 4) := by
      have h := Real.rpow_lt_rpow (by positivity) hq_gt_M (by positivity : 0 < δ / 4)
      rwa [← Real.rpow_mul hM_pos.le,
        show (4 / δ) * (δ / 4) = 1 from by field_simp [hδ.ne'], Real.rpow_one] at h
    have hx4_gt : (4 * (1 + C) / δ) * (q : ℝ) ^ (2 + 3 * δ / 4) < x / 4 := by
      have hx_split : x / 4 = (1 / 4) * (q : ℝ) ^ (δ / 4) * (q : ℝ) ^ (2 + 3 * δ / 4) := by
        dsimp only [x]
        rw [mul_assoc, ← Real.rpow_add hq_pos]
        ring_nf
      rw [hx_split]
      have hquarter : 4 * (1 + C) / δ < (1 / 4) * (q : ℝ) ^ (δ / 4) := by
        have hid : 4 * (1 + C) / δ = (1 / 4) * M := by dsimp only [M]; ring
        linarith
      exact mul_lt_mul_of_pos_right hquarter (by positivity)
    linarith
  have htot_pos : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hS_pos_mul; exact lt_irrefl 0 hS_pos_mul
  obtain ⟨l, hl_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS_ne
  obtain ⟨hlP, hl_mod⟩ := Finset.mem_filter.mp hl_mem
  obtain ⟨hl_iic, hl_prime⟩ := Finset.mem_filter.mp hlP
  exact ⟨l, hl_prime, hl_mod,
    (Nat.cast_le.mpr (Finset.mem_Iic.mp hl_iic)).trans (Nat.floor_le hx_pos.le)⟩

/-- Under `GeneralizedRiemannHypothesis`, `PaperLib.Nat.PrimeInAPBound L` holds for every real
exponent $L > 2$. -/
theorem primeInAPBound_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {L : ℝ} (hL : 2 < L) :
    PrimeInAPBound L := by
  rw [primeInAPBound_iff]
  obtain ⟨Q₀, _, hQ₀⟩ :=
    exists_prime_modEq_le_rpow_of_generalizedRiemannHypothesis hGRH (sub_pos.mpr hL)
  refine ⟨1, zero_lt_one, Q₀, fun q hq a ha ↦ ?_⟩
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hQ₀ q hq a ha
  exact ⟨l, hl_prime, hl_mod, hl_le.trans_eq (by rw [one_mul]; congr 1; ring)⟩

/-- Under `GeneralizedRiemannHypothesis`, `PaperLib.Nat.PrimeInPrimePowerAPBound p L` holds for
every radix $p \ge 2$ and every exponent $L > 2$. -/
theorem primeInPrimePowerAPBound_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {p : ℕ} (hp : 2 ≤ p) {L : ℝ} (hL : 2 < L) :
    PrimeInPrimePowerAPBound p L :=
  primeInPrimePowerAPBound_of_primeInAPBound hp
    (primeInAPBound_of_generalizedRiemannHypothesis hGRH hL)

/-- Under `GeneralizedRiemannHypothesis`, every real exponent $0 < \tau < 1 / 2$ is an admissible
prime-power progression exponent at any prime $p$. -/
theorem admissiblePrimePowerAPExponent_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {p : ℕ} [hp : Fact p.Prime] {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 2) :
    AdmissiblePrimePowerAPExponent p τ := by
  set L : ℝ := (2 + 1 / τ) / 2
  have h1_gt : 2 < 1 / τ := by
    rw [lt_div_iff₀ hτ_pos]; linarith
  have hL_gt2 : 2 < L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hτ_lt_invL : τ < 1 / L := by
    rw [lt_div_iff₀ hL_pos]
    have hmul : (1 / τ) * τ = 1 := one_div_mul_cancel hτ_pos.ne'
    have h2 : L * τ = τ + 1 / 2 := by
      dsimp only [L]; calc ((2 + 1 / τ) / 2) * τ = τ + ((1 / τ) * τ) / 2 := by ring
        _ = τ + 1 / 2 := by rw [hmul]
    linarith
  exact admissiblePrimePowerAPExponent_of_primeInPrimePowerAPBound hL_pos hτ_pos hτ_lt_invL
    (primeInPrimePowerAPBound_of_generalizedRiemannHypothesis hGRH hp.out.two_le hL_gt2)

/-- Conditional Ruban $p$-adic unit approximation under `GeneralizedRiemannHypothesis`: for any
prime $p$ and any $0 < \tau < 1 / 2$, there exists $K_0 > 0$ such that for all $K \ge K_0$ and
$\alpha \in U_p$, some prime $l \le p^K$ satisfies
$\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau}$. -/
theorem exists_prime_fracNorm_lt_rpow_neg_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {p : ℕ} [Fact p.Prime] {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 2) :
    ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ α ∈ PaperLib.PadicInt.unitSet p,
      ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
        PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) :=
  exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponent hτ_pos.le
    (admissiblePrimePowerAPExponent_of_generalizedRiemannHypothesis hGRH hτ_pos hτ_lt)

end ConditionalGRHLinnik

/-! ### 3. Canonical Megatheorem Pillar -/

section Megatheorems

/-- **Xylouris's bound on Linnik's constant** (Triantafyllos Xylouris, *On the least prime in an
arithmetic progression and estimates for the zeros of Dirichlet $L$-functions*, *Acta Arithmetica*
150 (2011), no. 1, 65–91, Theorem 1, DOI: `10.4064/aa150-1-4`): there exists an absolute constant
$C > 0$ such that for all moduli $q \ge 2$ and all $a \in \mathbb{N}$ coprime to $q$, there exists
a prime $l \equiv a \pmod q$ satisfying $l \le C \cdot q^{5.18}$. -/
megatheorem xylourisLinnikBound :
    ∃ C : ℝ, 0 < C ∧ ∀ q ≥ (2 : ℕ), ∀ a : ℕ, a.Coprime q →
      ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ (5.18 : ℝ)

end Megatheorems

/-! ### 4. Standard Megatheorem Corollaries -/

section MegatheoremCorollaries

/-- Xylouris's general-modulus Linnik bound packaged as `PaperLib.Nat.PrimeInAPBound 5.18`
(via `PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem primeInAPBound_xylouris : PrimeInAPBound (5.18 : ℝ) := by
  rw [primeInAPBound_iff]
  obtain ⟨C, hC_pos, hXyl⟩ := xylourisLinnikBound
  exact ⟨C, hC_pos, 2, hXyl⟩

/-- General-modulus Linnik bound with any exponent $L > 5.18$ (via
`PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem primeInAPBound_of_gt_xylouris {L : ℝ} (hL : 5.18 < L) : PrimeInAPBound L :=
  primeInAPBound_xylouris.mono hL.le

/-- Existence of a threshold $Q_0 \ge 2$ beyond which every coprime residue class modulo
$q \ge Q_0$ contains a prime $l < q^L$, for every $L > 5.18$ (via
`PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem exists_threshold_prime_modEq_lt_rpow_of_gt_xylouris {L : ℝ} (hL : 5.18 < L) :
    ∃ Q₀ ≥ (2 : ℕ), ∀ q ≥ Q₀, ∀ a : ℕ, a.Coprime q →
      ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) < (q : ℝ) ^ L := by
  obtain ⟨C, hC_pos, hXyl⟩ := xylourisLinnikBound
  have hδ : 0 < L - 5.18 := sub_pos.mpr hL
  set Q₀ : ℕ := max 2 (⌈C ^ (1 / (L - 5.18))⌉₊ + 1)
  refine ⟨Q₀, le_max_left _ _, fun q hq a ha ↦ ?_⟩
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hXyl q hq2 a ha
  have hq_gt : C ^ (1 / (L - 5.18)) < (q : ℝ) := by
    have h1 : C ^ (1 / (L - 5.18)) < (⌈C ^ (1 / (L - 5.18))⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil _).trans_lt (by linarith)
    have h2 : (⌈C ^ (1 / (L - 5.18))⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by
      exact_mod_cast (le_max_right 2 _).trans hq
    exact h1.trans_le h2
  have hC_lt : C < (q : ℝ) ^ (L - 5.18) := by
    have h := Real.rpow_lt_rpow (by positivity) hq_gt hδ
    rwa [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hmul : C * (q : ℝ) ^ (5.18 : ℝ) < (q : ℝ) ^ L := by
    have h := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hq_pos (5.18 : ℝ))
    rwa [← Real.rpow_add hq_pos, sub_add_cancel] at h
  exact ⟨l, hl_prime, hl_mod, hl_le.trans_lt hmul⟩

/-- Prime-power Linnik bound at Xylouris's exponent $L = 5.18$ for every radix $p \ge 2$ (via
`PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem primeInPrimePowerAPBound_xylouris {p : ℕ} (hp : 2 ≤ p) :
    PrimeInPrimePowerAPBound p (5.18 : ℝ) :=
  primeInPrimePowerAPBound_of_primeInAPBound hp primeInAPBound_xylouris

/-- Prime-power Linnik bound with any exponent $L > 5.18$ for every radix $p \ge 2$ (via
`PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem primeInPrimePowerAPBound_of_gt_xylouris {p : ℕ} (hp : 2 ≤ p) {L : ℝ} (hL : 5.18 < L) :
    PrimeInPrimePowerAPBound p L := by
  rw [primeInPrimePowerAPBound_iff]
  obtain ⟨Q₀, _, hQ₀⟩ := exists_threshold_prime_modEq_lt_rpow_of_gt_xylouris hL
  refine ⟨1, zero_lt_one, Q₀, fun N hN a ha ↦ ?_⟩
  have hq : Q₀ ≤ p ^ N :=
    hN.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hp N))
  obtain ⟨l, hl_prime, hl_mod, hl_lt⟩ := hQ₀ (p ^ N) hq a ha
  refine ⟨l, hl_prime, hl_mod, hl_lt.le.trans_eq ?_⟩
  rw [one_mul, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]

/-- Admissibility of every exponent $0 < \tau < 1 / 5.18$ for every prime $p$, including $p = 2$
(via `PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem admissiblePrimePowerAPExponent_of_lt_inv_xylouris {p : ℕ} [hp : Fact p.Prime] {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 5.18) :
    AdmissiblePrimePowerAPExponent p τ := by
  set L : ℝ := (5.18 + 1 / τ) / 2
  have h1_gt : (5.18 : ℝ) < 1 / τ := by
    rw [lt_div_iff₀ hτ_pos]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 5.18)).mp hτ_lt]
  have hL_gt : (5.18 : ℝ) < L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hτ_lt_invL : τ < 1 / L := by
    rw [lt_div_iff₀ hL_pos]
    have hmul : (1 / τ) * τ = 1 := one_div_mul_cancel hτ_pos.ne'
    have h2 : L * τ = (5.18 / 2) * τ + 1 / 2 := by
      dsimp only [L]
      calc ((5.18 + 1 / τ) / 2) * τ = (5.18 / 2) * τ + ((1 / τ) * τ) / 2 := by ring
        _ = (5.18 / 2) * τ + 1 / 2 := by rw [hmul]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 5.18)).mp hτ_lt]
  exact admissiblePrimePowerAPExponent_of_primeInPrimePowerAPBound hL_pos hτ_pos hτ_lt_invL
    (primeInPrimePowerAPBound_of_gt_xylouris hp.out.two_le hL_gt)

/-- Ruban $p$-adic unit approximation for every prime $p$ and every $0 < \tau < 1 / 5.18$ (via
`PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem exists_prime_fracNorm_lt_rpow_neg_of_lt_inv_xylouris {p : ℕ} [Fact p.Prime] {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 5.18) :
    ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ α ∈ PaperLib.PadicInt.unitSet p,
      ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
        PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) :=
  exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponent hτ_pos.le
    (admissiblePrimePowerAPExponent_of_lt_inv_xylouris hτ_pos hτ_lt)

end MegatheoremCorollaries

end PaperLib.Nat
