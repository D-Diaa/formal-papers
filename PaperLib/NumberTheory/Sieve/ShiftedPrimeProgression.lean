/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.NumberTheory.Sieve.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Sieve.SelbergWeights

/-!
# Shifted-Prime Progressions via the Two-Dimensional Selberg Sieve

This module develops the two-dimensional Selberg upper-bound sieve for integers `m ∈ [1, X]`
avoiding `m ≡ 0 [MOD p]` for all primes `p ≤ z` and `m ≡ a [MOD p]` for all odd primes
`p ≤ z` not dividing `a` outside a finite exceptional prime set `H`, building on
`PaperLib.NumberTheory.Sieve.Basic` and `PaperLib.NumberTheory.Sieve.SelbergWeights`.

As an application, we establish an unconditional polynomial bound on the number of primes
`q ∤ a` admitting many primes `p ≡ a [MOD q]`, avoiding Dirichlet $L$-functions and Linnik's
theorem under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.shiftedForbidden`: the two-dimensional forbidden congruence predicate
  modulo `p` for shift `a` and exceptional set `H`.
* `PaperLib.NumberTheory.shiftedOmega`, `PaperLib.NumberTheory.shiftedOmegaProd`,
  `PaperLib.NumberTheory.shiftedNu`: the local congruence counts and multiplicative density.
* `PaperLib.NumberTheory.shiftedSiftKey`, `PaperLib.NumberTheory.shiftedSieve`: the Selberg
  `BoundingSieve` instance for the shifted-prime two-dimensional sieve on `[1, X]`.

## Main results

* `PaperLib.NumberTheory.abs_shiftedSieve_rem_le`: remainder bound
  `|(shiftedSieve X z a H).rem d| ≤ shiftedOmegaProd a H d`.
* `PaperLib.NumberTheory.shiftedSieve_rem_lcm_sum_le`,
  `PaperLib.NumberTheory.shiftedSieve_errSum_le`:
  divisor-sum error bounds `≤ (D * (1 + log D)) ^ 2`.
* `PaperLib.NumberTheory.shiftedSieve_selbergSum_ge`: lower bound on the Selberg main-term
  denominator in terms of `(log L) ^ 2` and `∏_{p ∈ {2} ∪ H ∪ primeFactors a} (1 - p⁻¹)`.
* `PaperLib.NumberTheory.shiftedSieve_siftedSum_le`,
  `PaperLib.NumberTheory.card_Icc_filter_not_shiftedForbidden_le`: general two-dimensional
  Selberg upper-bound sieve for shifted primes.
* `PaperLib.NumberTheory.exists_poly_bound_primes_modEq`: for every `a ≥ 1` and `q₀, p₀ : ℕ`,
  there exists `K ≥ 1` such that for all `n₁, n₂ : ℕ`, at least `n₁` primes
  `q ∈ [q₀, (max n₁ n₂ + 2) ^ K]` with `q ∤ a` each admit at least `n₂` primes
  `p ∈ [p₀, (max n₁ n₂ + 2) ^ K]` satisfying `p ≡ a [MOD q]`.
* `PaperLib.NumberTheory.exists_poly_bound_odd_primes_modEq_two`: specialization to `a = 2`.

## References

* H. Halberstam and H.-E. Richert (1974), *Sieve Methods*, London Mathematical Society Monographs
  no. 4, Academic Press, Chapter 3 (`ISBN:0-12-318250-6`).
* H. Iwaniec and E. Kowalski (2004), *Analytic Number Theory*, Colloquium Publications, vol. 53,
  American Mathematical Society, Chapter 7 (`doi:10.1090/coll/053`).
-/

public section

namespace PaperLib.NumberTheory

open Finset ArithmeticFunction
open scoped BigOperators

/-! ### Small Elementary Helpers -/

private lemma squarefree_coprime_of_mul {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.isUnit_iff.mp (h (a.gcd b) (mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))

private lemma sum_le_sum_of_injOn {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (φ : α → β)
    (hmaps : ∀ a ∈ s, φ a ∈ t) (hinj : Set.InjOn φ s)
    (hg : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (φ a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  exact calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, g (φ a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image φ, g b := (Finset.sum_image (fun _ ha _ hb h ↦ hinj ha hb h)).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun b hb _ ↦ hg b hb)

private lemma prod_primeFactors_eq_self_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hfac : ∏ p ∈ d.primeFactors, p ^ (d.factorization p) = d := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hd0
  conv_rhs => rw [← hfac]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hle : d.factorization p ≤ 1 := by
    by_contra hgt
    have hsqp : p * p ∣ d := by
      rw [← sq]
      exact (Nat.pow_dvd_pow p (by omega : 2 ≤ d.factorization p)).trans (Nat.ordProj_dvd d p)
    exact hp_pr.prime.not_isUnit (hd p hsqp)
  have hge : 1 ≤ d.factorization p := Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hp))
  simp [show d.factorization p = 1 by omega]

private lemma prime_mem_of_dvd_prod_primes {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hdvd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpt
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (hS a (Finset.mem_insert_self _ _))).mp hpa
      exact heq ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) hpt)

private lemma prod_primesLE_squarefree (z : ℕ) : Squarefree (∏ p ∈ Nat.primesLE z, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hp_mem : p ∈ Nat.primesLE z :=
    prime_mem_of_dvd_prod_primes hp (fun _ hq ↦ Nat.prime_of_mem_primesLE hq)
      (dvd_trans (dvd_mul_right p p) hsq)
  rw [← Finset.mul_prod_erase _ _ hp_mem] at hsq
  have hdvd_rest : p ∣ ∏ q ∈ (Nat.primesLE z).erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  exact (Finset.notMem_erase p _)
    (prime_mem_of_dvd_prod_primes hp
      (fun _ hq ↦ Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hq)) hdvd_rest)

/-! ### Two-Dimensional Selberg Sieve for Shifted Primes -/

/-- Forbidden congruence condition modulo `p` for the two-dimensional shifted-prime sieve:
either `m ≡ 0 [MOD p]`, or `p ≥ 3`, `¬ p ∣ a`, `p ∉ H`, and `m ≡ a [MOD p]`. -/
@[expose] def shiftedForbidden (a : ℕ) (H : Finset ℕ) (p m : ℕ) : Prop :=
  m ≡ 0 [MOD p] ∨ (3 ≤ p ∧ ¬ p ∣ a ∧ p ∉ H ∧ m ≡ a [MOD p])

/-- Decidability of `PaperLib.NumberTheory.shiftedForbidden`. -/
instance instDecidableShiftedForbidden (a : ℕ) (H : Finset ℕ) (p m : ℕ) :
    Decidable (shiftedForbidden a H p m) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Unfolding characterization of `PaperLib.NumberTheory.shiftedForbidden`. -/
lemma shiftedForbidden_iff (a : ℕ) (H : Finset ℕ) (p m : ℕ) :
    shiftedForbidden a H p m ↔ m ≡ 0 [MOD p] ∨ (3 ≤ p ∧ ¬ p ∣ a ∧ p ∉ H ∧ m ≡ a [MOD p]) := by
  rfl

/-- Local number of forbidden residue classes modulo `p` for shift `a` and exceptional set `H`:
`2` when `p ≥ 3`, `¬ p ∣ a`, and `p ∉ H`, and `1` otherwise. -/
def shiftedOmega (a : ℕ) (H : Finset ℕ) (p : ℕ) : ℕ :=
  if 3 ≤ p ∧ ¬ p ∣ a ∧ p ∉ H then 2 else 1

/-- Definitional unfolding of `PaperLib.NumberTheory.shiftedOmega`. -/
lemma shiftedOmega_def (a : ℕ) (H : Finset ℕ) (p : ℕ) :
    shiftedOmega a H p = if 3 ≤ p ∧ ¬ p ∣ a ∧ p ∉ H then 2 else 1 := by rfl

/-- Positivity `1 ≤ shiftedOmega a H p`. -/
lemma one_le_shiftedOmega (a : ℕ) (H : Finset ℕ) (p : ℕ) : 1 ≤ shiftedOmega a H p := by
  unfold shiftedOmega; split_ifs <;> omega

/-- Upper bound `shiftedOmega a H p ≤ 2`. -/
lemma shiftedOmega_le_two (a : ℕ) (H : Finset ℕ) (p : ℕ) : shiftedOmega a H p ≤ 2 := by
  unfold shiftedOmega; split_ifs <;> omega

/-- Multiplicative extension `∏ p ∈ d.primeFactors, shiftedOmega a H p` of the local residue
count. -/
def shiftedOmegaProd (a : ℕ) (H : Finset ℕ) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, shiftedOmega a H p

/-- Definitional unfolding of `PaperLib.NumberTheory.shiftedOmegaProd`. -/
lemma shiftedOmegaProd_def (a : ℕ) (H : Finset ℕ) (d : ℕ) :
    shiftedOmegaProd a H d = ∏ p ∈ d.primeFactors, shiftedOmega a H p := by rfl

/-- Evaluation `shiftedOmegaProd a H 1 = 1`. -/
@[simp] lemma shiftedOmegaProd_one (a : ℕ) (H : Finset ℕ) : shiftedOmegaProd a H 1 = 1 := by
  simp [shiftedOmegaProd]

/-- Submultiplicativity of `shiftedOmegaProd` under least common multiple. -/
lemma shiftedOmegaProd_lcm_le (a : ℕ) (H : Finset ℕ) {d₁ d₂ : ℕ} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    shiftedOmegaProd a H (Nat.lcm d₁ d₂) ≤ shiftedOmegaProd a H d₁ * shiftedOmegaProd a H d₂ := by
  have hsub : (Nat.lcm d₁ d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    rw [Finset.mem_union]
    rcases hp_pr.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd_mul d₁ d₂)) with
      h | h
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp_pr, h, h1⟩)
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp_pr, h, h2⟩)
  have hge1 : ∀ p, 1 ≤ shiftedOmega a H p := one_le_shiftedOmega a H
  have hunion : (∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, shiftedOmega a H p) *
      (∏ p ∈ d₁.primeFactors ∩ d₂.primeFactors, shiftedOmega a H p) =
      shiftedOmegaProd a H d₁ * shiftedOmegaProd a H d₂ :=
    Finset.prod_union_inter
  have hinter_pos : 1 ≤ ∏ p ∈ d₁.primeFactors ∩ d₂.primeFactors, shiftedOmega a H p :=
    Finset.one_le_prod fun p _ ↦ hge1 p
  calc shiftedOmegaProd a H (Nat.lcm d₁ d₂)
      ≤ ∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, shiftedOmega a H p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun p _ _ ↦ hge1 p
    _ ≤ (∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, shiftedOmega a H p) *
          (∏ p ∈ d₁.primeFactors ∩ d₂.primeFactors, shiftedOmega a H p) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ = shiftedOmegaProd a H d₁ * shiftedOmegaProd a H d₂ := hunion

/-- Divisor-count upper bound `shiftedOmegaProd a H d ≤ d.divisors.card` for `d ≥ 1`. -/
lemma shiftedOmegaProd_le_card_divisors (a : ℕ) (H : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) :
    shiftedOmegaProd a H d ≤ d.divisors.card := by
  have hle2 : shiftedOmegaProd a H d ≤ 2 ^ d.primeFactors.card := by
    calc shiftedOmegaProd a H d
        ≤ ∏ _p ∈ d.primeFactors, 2 := Finset.prod_le_prod fun p _ ↦ shiftedOmega_le_two a H p
      _ = 2 ^ d.primeFactors.card := Finset.prod_const _
  refine hle2.trans ?_
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S ↦ ∏ p ∈ S, p) ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have hd_prod : ∏ p ∈ d.primeFactors, p ∣ d := by
      have hfac : ∏ p ∈ d.primeFactors, p ^ (d.factorization p) = d := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
      conv_rhs => rw [← hfac]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      have hge : 1 ≤ d.factorization p := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hp))
      simpa using Nat.pow_dvd_pow p hge
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hS).trans hd_prod
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only at heq
    ext p
    have hiff : ∀ S ⊆ d.primeFactors, p ∈ S ↔ p.Prime ∧ p ∣ ∏ q ∈ S, q := fun S hS ↦
      ⟨fun hpS ↦ ⟨Nat.prime_of_mem_primeFactors (hS hpS), Finset.dvd_prod_of_mem _ hpS⟩,
       fun ⟨hp_pr, hdvd⟩ ↦ prime_mem_of_dvd_prod_primes hp_pr
         (fun _ hq ↦ Nat.prime_of_mem_primeFactors (hS hq)) hdvd⟩
    rw [hiff S₁ hS₁, hiff S₂ hS₂, heq]

/-- Multiplicative local density `ν(d) = ∏_{p ∣ d} shiftedOmega a H p / p` (`0` at `d = 0`). -/
noncomputable def shiftedNu (a : ℕ) (H : Finset ℕ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else ∏ p ∈ d.primeFactors, ((shiftedOmega a H p : ℝ) / (p : ℝ))
  map_zero' := rfl

/-- Evaluation of `PaperLib.NumberTheory.shiftedNu` at `d : ℕ`. -/
lemma shiftedNu_apply (a : ℕ) (H : Finset ℕ) (d : ℕ) :
    shiftedNu a H d =
      if d = 0 then 0 else ∏ p ∈ d.primeFactors, ((shiftedOmega a H p : ℝ) / (p : ℝ)) := by rfl

/-- Multiplicativity of `PaperLib.NumberTheory.shiftedNu`. -/
lemma shiftedNu_isMultiplicative (a : ℕ) (H : Finset ℕ) : (shiftedNu a H).IsMultiplicative := by
  refine ⟨by simp [shiftedNu], fun {x y} hcop ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [shiftedNu]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [shiftedNu]
  simp only [shiftedNu, ArithmeticFunction.coe_mk, mul_eq_zero, hx, hy, or_self, ↓reduceIte]
  rw [Nat.primeFactors_mul hx hy, Finset.prod_union hcop.disjoint_primeFactors]

/-- Product of all primes `p ≤ z` whose forbidden congruence holds for `m`. -/
def shiftedSiftKey (z a : ℕ) (H : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesLE z).filter (fun p ↦ shiftedForbidden a H p m), p

/-- Definitional unfolding of `PaperLib.NumberTheory.shiftedSiftKey`. -/
lemma shiftedSiftKey_def (z a : ℕ) (H : Finset ℕ) (m : ℕ) :
    shiftedSiftKey z a H m =
      ∏ p ∈ (Nat.primesLE z).filter (fun p ↦ shiftedForbidden a H p m), p := by rfl

/-- Characterization `shiftedSiftKey z a H m = 1` as avoiding all forbidden congruences up to
`z`. -/
lemma shiftedSiftKey_eq_one_iff (z a : ℕ) (H : Finset ℕ) (m : ℕ) :
    shiftedSiftKey z a H m = 1 ↔ ∀ p ∈ Nat.primesLE z, ¬ shiftedForbidden a H p m := by
  constructor
  · intro h1 p hp hforb
    have hp_mem : p ∈ (Nat.primesLE z).filter (fun q ↦ shiftedForbidden a H q m) :=
      Finset.mem_filter.mpr ⟨hp, hforb⟩
    have hdvd : p ∣ shiftedSiftKey z a H m := Finset.dvd_prod_of_mem _ hp_mem
    rw [h1] at hdvd
    exact (Nat.prime_of_mem_primesLE hp).not_dvd_one hdvd
  · intro hall
    unfold shiftedSiftKey
    exact Finset.prod_eq_one fun p hp ↦
      False.elim (hall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)

private lemma dvd_shiftedSiftKey_iff {z a : ℕ} {H : Finset ℕ} {d m : ℕ}
    (hd : d ∣ ∏ p ∈ Nat.primesLE z, p) :
    d ∣ shiftedSiftKey z a H m ↔ ∀ p ∈ d.primeFactors, shiftedForbidden a H p m := by
  have hsq_d : Squarefree d := (prod_primesLE_squarefree z).squarefree_of_dvd hd
  constructor
  · intro hdm p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_mem := prime_mem_of_dvd_prod_primes hp_pr
      (fun _ hq ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1)
      ((Nat.dvd_of_mem_primeFactors hp).trans hdm)
    exact (Finset.mem_filter.mp hp_mem).2
  · intro hall
    rw [← prod_primeFactors_eq_self_of_squarefree hsq_d]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_mem := prime_mem_of_dvd_prod_primes hp_pr (fun _ hq ↦ Nat.prime_of_mem_primesLE hq)
      ((Nat.dvd_of_mem_primeFactors hp).trans hd)
    exact Finset.mem_filter.mpr ⟨hp_mem, hall p hp⟩

/-- Mathlib `BoundingSieve` instance for the two-dimensional shifted-prime sieve on `[1, X]`
up to prime level `z`, with shift `a` and exceptional prime set `H`. -/
noncomputable def shiftedSieve (X z a : ℕ) (H : Finset ℕ) : BoundingSieve where
  support := (Finset.Icc 1 X).image (shiftedSiftKey z a H)
  prodPrimes := ∏ p ∈ Nat.primesLE z, p
  prodPrimes_squarefree := prod_primesLE_squarefree z
  weights k := (((Finset.Icc 1 X).filter fun m ↦ shiftedSiftKey z a H m = k).card : ℝ)
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := (X : ℝ)
  nu := shiftedNu a H
  nu_mult := shiftedNu_isMultiplicative a H
  nu_pos_of_prime p hp _ := by
    simp only [shiftedNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte,
      hp.primeFactors, Finset.prod_singleton]
    have hω : 0 < (shiftedOmega a H p : ℝ) := by unfold shiftedOmega; split_ifs <;> positivity
    exact div_pos hω (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp _ := by
    simp only [shiftedNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte,
      hp.primeFactors, Finset.prod_singleton]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    unfold shiftedOmega
    split_ifs with h
    · exact_mod_cast (by omega : 2 < p)
    · exact_mod_cast hp.one_lt

/-- The sieving product of `shiftedSieve X z a H` is `∏ p ∈ Nat.primesLE z, p`. -/
lemma shiftedSieve_prodPrimes (X z a : ℕ) (H : Finset ℕ) :
    (shiftedSieve X z a H).prodPrimes = ∏ p ∈ Nat.primesLE z, p := by rfl

/-- The total mass of `shiftedSieve X z a H` is `(X : ℝ)`. -/
lemma shiftedSieve_totalMass (X z a : ℕ) (H : Finset ℕ) :
    (shiftedSieve X z a H).totalMass = (X : ℝ) := by rfl

/-- The local density of `shiftedSieve X z a H` is `shiftedNu a H`. -/
lemma shiftedSieve_nu (X z a : ℕ) (H : Finset ℕ) :
    (shiftedSieve X z a H).nu = shiftedNu a H := by rfl

/-- Identification of `(shiftedSieve X z a H).siftedSum` with the number of integers `m ∈ [1, X]`
avoiding all forbidden congruences modulo primes `p ≤ z`. -/
theorem shiftedSieve_siftedSum_eq (X z a : ℕ) (H : Finset ℕ) :
    (shiftedSieve X z a H).siftedSum =
      (((Finset.Icc 1 X).filter fun m ↦
        ∀ p ∈ Nat.primesLE z, ¬ shiftedForbidden a H p m).card : ℝ) := by
  set s := shiftedSieve X z a H
  have hkey_dvd : ∀ m, shiftedSiftKey z a H m ∣ s.prodPrimes := fun m ↦
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 X)
    (t := (Finset.Icc 1 X).image (shiftedSiftKey z a H)) (g := shiftedSiftKey z a H)
    (f := fun m ↦ if shiftedSiftKey z a H m = 1 then (1 : ℝ) else 0)
    (fun m hm ↦ Finset.mem_image_of_mem _ hm)
  have hsum_lhs : s.siftedSum =
      ∑ k ∈ (Finset.Icc 1 X).image (shiftedSiftKey z a H),
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m ↦ shiftedSiftKey z a H m = k),
          if shiftedSiftKey z a H m = 1 then (1 : ℝ) else 0 := by
    rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite]
    simp only [s, shiftedSieve]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
    by_cases h1 : shiftedSiftKey z a H m = 1
    · have hcop : Nat.Coprime (∏ p ∈ Nat.primesLE z, p) (shiftedSiftKey z a H m) := by
        rw [h1]; exact Nat.coprime_one_right _
      rw [ite_eq_left hcop, Finset.sum_congr rfl fun x hx ↦
        ite_eq_left (by rwa [(Finset.mem_filter.mp hx).2])]
      simp
    · have hncop : ¬ Nat.Coprime (∏ p ∈ Nat.primesLE z, p) (shiftedSiftKey z a H m) := fun hcop ↦
        h1 (by
          have hcop' : Nat.Coprime s.prodPrimes (shiftedSiftKey z a H m) := hcop
          rw [← Nat.gcd_eq_right (hkey_dvd m), hcop'.gcd_eq_one])
      rw [ite_eq_right hncop, Finset.sum_congr rfl fun x hx ↦
        ite_eq_right (by rwa [(Finset.mem_filter.mp hx).2])]
      simp
  rw [hsum_lhs, hfib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext m
  simp only [Finset.mem_filter, shiftedSiftKey_eq_one_iff]

private lemma abs_card_filter_mod_sub_div_le_one {X d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |((((Finset.Icc 1 X).filter fun m ↦ m % d = r).card : ℝ) - (X : ℝ) / (d : ℝ))| ≤ 1 := by
  set S := (Finset.Icc 1 X).filter fun m ↦ m % d = r
  have hlo : X / d ≤ S.card := by
    let f : ℕ → ℕ := fun j ↦ if r = 0 then (j + 1) * d else j * d + r
    have hmaps : ∀ j ∈ Finset.range (X / d), f j ∈ S := by
      intro j hj
      have hj_lt : j < X / d := Finset.mem_range.mp hj
      have hmul : (X / d) * d ≤ X := Nat.div_mul_le_self X d
      simp only [S, Finset.mem_filter, Finset.mem_Icc, f]
      split_ifs with hr0
      · subst hr0; exact ⟨⟨by nlinarith, by nlinarith⟩, Nat.mul_mod_left (j + 1) d⟩
      · refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hinj : Set.InjOn f (Finset.range (X / d)) := by
      intro j₁ _ j₂ _ heq
      simp only [f] at heq
      split_ifs at heq with hr0
      · have := Nat.eq_of_mul_eq_mul_right hd heq; omega
      · exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  have hhi : S.card ≤ X / d + 1 := by
    have hcard := Finset.card_le_card_of_injOn (s := S) (t := Finset.range (X / d + 1)) (· / d)
      (fun m hm ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1).2))))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        dsimp only at heq
        have hr1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
        have hr2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
        rw [← Nat.div_add_mod m₁ d, ← Nat.div_add_mod m₂ d, heq, hr1, hr2])
    simpa using hcard
  have hq_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
    exact_mod_cast Nat.div_mul_le_self X d
  have hdiv_le : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
    have hlt : X < (X / d + 1) * d := by
      have := Nat.div_add_mod X d; have := Nat.mod_lt X hd; nlinarith
    have hle : (X : ℝ) ≤ ((X / d + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hlt.le
    push_cast at hle; linarith
  have hlo' : ((X / d : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlo
  have hhi' : (S.card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]; constructor <;> linarith

private lemma card_forbidden_residues {a : ℕ} {H : Finset ℕ} {d : ℕ} (hd : Squarefree d) :
    ((Finset.range d).filter fun r ↦ ∀ p ∈ d.primeFactors, shiftedForbidden a H p r).card =
      shiftedOmegaProd a H d := by
  induction hcard : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      rw [← prod_primeFactors_eq_self_of_squarefree hd, Finset.card_eq_zero.mp hcard,
        Finset.prod_empty]
    subst hd1; simp [shiftedOmegaProd]
  | succ k ih =>
    have hd0 : d ≠ 0 := hd.ne_zero
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
    have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    set m := d / p
    have hdm : p * m = d := Nat.mul_div_cancel' hpd
    have hsq_pm : Squarefree (p * m) := hdm ▸ hd
    have hcop : Nat.Coprime p m := squarefree_coprime_of_mul hsq_pm
    have hsq_m : Squarefree m := hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    have hm0 : m ≠ 0 := hsq_m.ne_zero
    have hpf_split : d.primeFactors = insert p m.primeFactors := by
      rw [← hdm, Nat.primeFactors_mul hp_pr.ne_zero hm0, hp_pr.primeFactors,
        Finset.singleton_union]
    have hp_notmem_m : p ∉ m.primeFactors := fun hm ↦
      hp_pr.prime.not_isUnit (hsq_pm p (mul_dvd_mul_left p (Nat.dvd_of_mem_primeFactors hm)))
    have hm_card : m.primeFactors.card = k := by
      rw [hpf_split, Finset.card_insert_of_notMem hp_notmem_m] at hcard; omega
    set Rp := (Finset.range p).filter fun r ↦ shiftedForbidden a H p r
    set Rm := (Finset.range m).filter fun r ↦ ∀ q ∈ m.primeFactors, shiftedForbidden a H q r
    set Rd := (Finset.range d).filter fun r ↦ ∀ q ∈ d.primeFactors, shiftedForbidden a H q r
    have hbij : Rd.card = (Rp ×ˢ Rm).card := by
      refine Finset.card_bij (fun r _ ↦ (r % p, r % m)) ?_ ?_ ?_
      · intro r hr
        simp only [Rd, Finset.mem_filter, Finset.mem_range] at hr
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r hp_pr.pos), ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r hm0.bot_lt), fun q hq ↦ ?_⟩⟩
        · rcases hr.2 p hp_mem with h0 | ⟨h3, hnotd, hnotH, h2⟩
          · exact Or.inl ((Nat.mod_modEq r p).trans h0)
          · exact Or.inr ⟨h3, hnotd, hnotH, (Nat.mod_modEq r p).trans h2⟩
        · have hrm_mod : r % m ≡ r [MOD q] :=
            (Nat.mod_modEq r m).of_dvd (Nat.dvd_of_mem_primeFactors hq)
          rcases hr.2 q (hpf_split ▸ Finset.mem_insert_of_mem hq) with h0 | ⟨h3, hnotd, hnotH, h2⟩
          · exact Or.inl (hrm_mod.trans h0)
          · exact Or.inr ⟨h3, hnotd, hnotH, hrm_mod.trans h2⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Rd, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        have hd_eq : r₁ ≡ r₂ [MOD d] := hdm ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        change r₁ % d = r₂ % d at hd_eq
        rwa [Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hd_eq
      · intro ab hab
        simp only [Finset.mem_product, Rp, Rm, Finset.mem_filter, Finset.mem_range] at hab
        let crt := Nat.chineseRemainder hcop ab.1 ab.2
        refine ⟨crt.val % d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd0.bot_lt),
          fun q hq ↦ ?_⟩, Prod.ext ?_ ?_⟩
        · rw [hpf_split, Finset.mem_insert] at hq
          rcases hq with hqp | hqm
          · rw [hqp]
            have hc : crt.val % d ≡ ab.1 [MOD p] :=
              ((Nat.mod_modEq crt.val d).of_dvd hpd).trans crt.property.1
            rcases hab.1.2 with h0 | ⟨h3, hnotd, hnotH, h2⟩
            · exact Or.inl (hc.trans h0)
            · exact Or.inr ⟨h3, hnotd, hnotH, hc.trans h2⟩
          · have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hqm
            have hc : crt.val % d ≡ ab.2 [MOD q] :=
              ((Nat.mod_modEq crt.val d).of_dvd (hq_dvd_m.trans (Nat.div_dvd_of_dvd hpd))).trans
                (crt.property.2.of_dvd hq_dvd_m)
            rcases hab.2.2 q hqm with h0 | ⟨h3, hnotd, hnotH, h2⟩
            · exact Or.inl (hc.trans h0)
            · exact Or.inr ⟨h3, hnotd, hnotH, hc.trans h2⟩
        · have hc : (crt.val % d) % p = ab.1 % p :=
            ((Nat.mod_modEq crt.val d).of_dvd hpd).trans crt.property.1
          rwa [Nat.mod_eq_of_lt hab.1.1] at hc
        · have hc : (crt.val % d) % m = ab.2 % m :=
            ((Nat.mod_modEq crt.val d).of_dvd (Nat.div_dvd_of_dvd hpd)).trans crt.property.2
          rwa [Nat.mod_eq_of_lt hab.2.1] at hc
    have hRp : Rp.card = shiftedOmega a H p := by
      unfold shiftedOmega
      split_ifs with hcond
      · have hmod_ne0 : 0 ≠ a % p := fun h0 ↦ hcond.2.1 (Nat.dvd_of_mod_eq_zero h0.symm)
        have hRp_eq : Rp = {0, a % p} := by
          ext r
          dsimp only [Rp]
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, h0 | ⟨_, _, _, ha_mod⟩⟩
            · left; change r % p = 0 % p at h0
              rw [Nat.mod_eq_of_lt hr, Nat.zero_mod] at h0; exact h0
            · right; change r % p = a % p at ha_mod
              rwa [Nat.mod_eq_of_lt hr] at ha_mod
          · rintro (rfl | rfl)
            · exact ⟨hp_pr.pos, Or.inl rfl⟩
            · exact ⟨Nat.mod_lt a hp_pr.pos, Or.inr ⟨hcond.1, hcond.2.1, hcond.2.2,
                Nat.mod_modEq a p⟩⟩
        rw [hRp_eq, Finset.card_pair hmod_ne0]
      · have hRp_eq : Rp = {0} := by
          ext r
          dsimp only [Rp]
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, h0 | ⟨h3, hnotd, hnotH, _⟩⟩
            · change r % p = 0 % p at h0
              rw [Nat.mod_eq_of_lt hr, Nat.zero_mod] at h0; exact h0
            · exact False.elim (hcond ⟨h3, hnotd, hnotH⟩)
          · rintro rfl; exact ⟨hp_pr.pos, Or.inl rfl⟩
        rw [hRp_eq]; decide
    rw [hbij, Finset.card_product, hRp, ih hsq_m hm_card]
    simp only [shiftedOmegaProd, hpf_split, Finset.prod_insert hp_notmem_m]

/-- Remainder bound `|(shiftedSieve X z a H).rem d| ≤ shiftedOmegaProd a H d` for `d ∣ P`. -/
theorem abs_shiftedSieve_rem_le {X z a : ℕ} {H : Finset ℕ} {d : ℕ}
    (hd : d ∣ (shiftedSieve X z a H).prodPrimes) :
    |(shiftedSieve X z a H).rem d| ≤ (shiftedOmegaProd a H d : ℝ) := by
  set s := shiftedSieve X z a H
  have hsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hd_pos : 0 < d := hd0.bot_lt
  set Rd := (Finset.range d).filter fun r ↦ ∀ p ∈ d.primeFactors, shiftedForbidden a H p r
  have hmult : s.multSum d =
      ∑ r ∈ Rd, ((((Finset.Icc 1 X).filter fun m ↦ m % d = r).card : ℝ)) := by
    have h1 : s.multSum d =
        (((Finset.Icc 1 X).filter fun m ↦ d ∣ shiftedSiftKey z a H m).card : ℝ) := by
      simp only [BoundingSieve.multSum, s, shiftedSieve]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 X)
        (t := (Finset.Icc 1 X).image (shiftedSiftKey z a H)) (g := shiftedSiftKey z a H)
        (f := fun m ↦ if d ∣ shiftedSiftKey z a H m then (1 : ℝ) else 0)
        (fun m hm ↦ Finset.mem_image_of_mem _ hm)
      rw [← Finset.sum_boole, ← hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hdk
      · rw [Finset.sum_congr rfl (fun m hm ↦ ite_eq_left (by rwa [(Finset.mem_filter.mp hm).2]))]
        simp
      · rw [Finset.sum_congr rfl (fun m hm ↦ ite_eq_right (by rwa [(Finset.mem_filter.mp hm).2]))]
        simp
    rw [h1]
    have hset : ((Finset.Icc 1 X).filter fun m ↦ d ∣ shiftedSiftKey z a H m) =
        (Finset.Icc 1 X).filter fun m ↦ m % d ∈ Rd := by
      ext m
      simp only [Finset.mem_filter, dvd_shiftedSiftKey_iff hd, Rd, Finset.mem_range,
        Nat.mod_lt m hd_pos, true_and]
      refine ⟨fun ⟨hm, hall⟩ ↦ ⟨hm, fun p hp ↦ ?_⟩, fun ⟨hm, hall⟩ ↦ ⟨hm, fun p hp ↦ ?_⟩⟩
      · have hmod := (Nat.mod_modEq m d).of_dvd (Nat.dvd_of_mem_primeFactors hp)
        rcases hall p hp with h0 | ⟨h3, hnotd, hnotH, h2⟩
        · exact Or.inl (hmod.trans h0)
        · exact Or.inr ⟨h3, hnotd, hnotH, hmod.trans h2⟩
      · have hmod := ((Nat.mod_modEq m d).of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm
        rcases hall p hp with h0 | ⟨h3, hnotd, hnotH, h2⟩
        · exact Or.inl (hmod.trans h0)
        · exact Or.inr ⟨h3, hnotd, hnotH, hmod.trans h2⟩
    rw [hset]
    have hfib2 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 X).filter (fun m ↦ m % d ∈ Rd))
      (t := Rd) (g := (· % d)) (f := fun _ ↦ (1 : ℝ)) (fun m hm ↦ (Finset.mem_filter.mp hm).2)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib2
    rw [← hfib2]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext m; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, _⟩, hmr⟩ ↦ ⟨hm, hmr⟩, fun ⟨hm, hmr⟩ ↦ ⟨⟨hm, hmr ▸ hr⟩, hmr⟩⟩
  have hmain : s.nu d * s.totalMass = ∑ _r ∈ Rd, (X : ℝ) / (d : ℝ) := by
    have hnu_eq : s.nu d = (shiftedOmegaProd a H d : ℝ) / (d : ℝ) := by
      simp only [s, shiftedSieve, shiftedNu, ArithmeticFunction.coe_mk, hd0, ↓reduceIte,
        shiftedOmegaProd, Nat.cast_prod, Finset.prod_div_distrib]
      congr 1
      rw [← Nat.cast_prod, prod_primeFactors_eq_self_of_squarefree hsq]
    rw [hnu_eq, Finset.sum_const, nsmul_eq_mul, card_forbidden_residues hsq]
    simp only [s, shiftedSieve]; ring
  rw [BoundingSieve.rem, hmult, hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ Rd, ((((Finset.Icc 1 X).filter fun m ↦ m % d = r).card : ℝ) - (X : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ Rd, |((((Finset.Icc 1 X).filter fun m ↦ m % d = r).card : ℝ) - (X : ℝ) / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Rd, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦
        abs_card_filter_mod_sub_div_le_one hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (shiftedOmegaProd a H d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_forbidden_residues hsq]

/-- Double divisor-sum remainder bound for `shiftedSieve X z a H` up to level `D ≥ 1`. -/
theorem shiftedSieve_rem_lcm_sum_le {X z D a : ℕ} {H : Finset ℕ} (hD : 1 ≤ D) :
    ∑ d₁ ∈ (shiftedSieve X z a H).prodPrimes.divisors with d₁ ≤ D,
      ∑ d₂ ∈ (shiftedSieve X z a H).prodPrimes.divisors with d₂ ≤ D,
        |(shiftedSieve X z a H).rem (d₁.lcm d₂)| ≤
      ((D : ℝ) * (1 + Real.log D)) ^ 2 := by
  set s := shiftedSieve X z a H
  set P := s.prodPrimes
  calc ∑ d₁ ∈ P.divisors with d₁ ≤ D,
        ∑ d₂ ∈ P.divisors with d₂ ≤ D, |s.rem (d₁.lcm d₂)|
      ≤ ∑ d₁ ∈ P.divisors with d₁ ≤ D, ∑ d₂ ∈ P.divisors with d₂ ≤ D,
          (shiftedOmegaProd a H d₁ : ℝ) * (shiftedOmegaProd a H d₂ : ℝ) := by
        refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
        have hd1P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
        have hd2P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
        have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₁).1
        have hd2_pos : 0 < d₂ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₂).1
        refine (abs_shiftedSieve_rem_le (Nat.lcm_dvd hd1P hd2P)).trans ?_
        exact_mod_cast shiftedOmegaProd_lcm_le a H hd1_pos.ne' hd2_pos.ne'
    _ ≤ ∑ d₁ ∈ Finset.Icc 1 D, ∑ d₂ ∈ Finset.Icc 1 D,
          (shiftedOmegaProd a H d₁ : ℝ) * (shiftedOmegaProd a H d₂ : ℝ) := by
        have hsub : P.divisors.filter (· ≤ D) ⊆ Finset.Icc 1 D := fun d hd ↦
          Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
        refine (Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ by positivity).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity
    _ = (∑ d ∈ Finset.Icc 1 D, (shiftedOmegaProd a H d : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d₁ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ((D : ℝ) * (1 + Real.log D)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          ((Finset.sum_le_sum fun d hd ↦
            Nat.cast_le.mpr (shiftedOmegaProd_le_card_divisors a H (Finset.mem_Icc.mp hd).1)).trans
            (sum_card_divisors_Icc_le hD)) 2

/-- Selberg error-sum bound `(shiftedSieve X z a H).errSum (lambdaSquared (selbergWeight D)) ≤
(D * (1 + log D)) ^ 2` for `D ≥ 1`. -/
theorem shiftedSieve_errSum_le {X z D a : ℕ} {H : Finset ℕ} (hD : 1 ≤ D) :
    (shiftedSieve X z a H).errSum
      (BoundingSieve.lambdaSquared ((shiftedSieve X z a H).selbergWeight D)) ≤
        ((D : ℝ) * (1 + Real.log D)) ^ 2 := by
  set s := shiftedSieve X z a H
  set w := s.selbergWeight D
  have hw_le1 : ∀ d, |w d| ≤ 1 := fun d ↦ s.abs_selbergWeight_le_one D d
  have hw_zero : ∀ d, D < d → w d = 0 := fun d hd ↦ s.selbergWeight_eq_zero_of_lt hd
  set P := s.prodPrimes
  calc ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
      ≤ ∑ d ∈ P.divisors,
          (∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
            if d = Nat.lcm d₁ d₂ then |w d₁| * |w d₂| else 0) * |s.rem d| := by
        refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [BoundingSieve.lambdaSquared]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_))
        split_ifs
        · rw [abs_mul]
        · simp
    _ = ∑ d ∈ P.divisors, ∑ d₁ ∈ P.divisors, ∑ d₂ ∈ P.divisors,
          if d = Nat.lcm d₁ d₂ then |w d₁| * |w d₂| * |s.rem d| else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_mem := Nat.mem_divisors.mp hd
        have hsub : d.divisors = P.divisors.filter (· ∣ d) :=
          (Nat.divisors_filter_dvd_of_dvd hd_mem.2 hd_mem.1).symm
        rw [Finset.sum_mul, hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        split_ifs with hd1
        · rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
          by_cases hd2 : d₂ ∣ d <;> by_cases hlcm : d = Nat.lcm d₁ d₂
          · rw [ite_eq_left hd2, ite_eq_left hlcm, ite_eq_left hlcm]
          · rw [ite_eq_left hd2, ite_eq_right hlcm, ite_eq_right hlcm, zero_mul]
          · exact False.elim (hd2 (hlcm ▸ Nat.dvd_lcm_right d₁ d₂))
          · rw [ite_eq_right hd2, ite_eq_right hlcm]
        · symm
          refine Finset.sum_eq_zero fun d₂ _ ↦
            ite_eq_right fun (hlcm : d = Nat.lcm d₁ d₂) ↦ hd1 (hlcm ▸ Nat.dvd_lcm_left d₁ d₂)
    _ = ∑ d₁ ∈ P.divisors, ∑ d₂ ∈ P.divisors, |w d₁| * |w d₂| * |s.rem (Nat.lcm d₁ d₂)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
        have hlcm_mem : Nat.lcm d₁ d₂ ∈ P.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁)
            (Nat.dvd_of_mem_divisors hd₂), s.prodPrimes_ne_zero⟩
        rw [Finset.sum_eq_single (Nat.lcm d₁ d₂)]
        · simp
        · intro d _ hne; exact ite_eq_right hne
        · intro h; exact False.elim (h hlcm_mem)
    _ ≤ ∑ d₁ ∈ P.divisors with d₁ ≤ D,
          ∑ d₂ ∈ P.divisors with d₂ ≤ D, |s.rem (Nat.lcm d₁ d₂)| := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun d₁ _ ↦ ?_
        by_cases h1 : d₁ ≤ D
        · rw [ite_eq_left h1, Finset.sum_filter]
          refine Finset.sum_le_sum fun d₂ _ ↦ ?_
          by_cases h2 : d₂ ≤ D
          · rw [ite_eq_left h2]
            have hw12 : |w d₁| * |w d₂| ≤ 1 := by
              nlinarith [hw_le1 d₁, hw_le1 d₂, abs_nonneg (w d₁), abs_nonneg (w d₂)]
            calc |w d₁| * |w d₂| * |s.rem (Nat.lcm d₁ d₂)|
                ≤ 1 * |s.rem (Nat.lcm d₁ d₂)| :=
                  mul_le_mul_of_nonneg_right hw12 (abs_nonneg _)
              _ = _ := one_mul _
          · rw [ite_eq_right h2, hw_zero d₂ (by omega), abs_zero, mul_zero, zero_mul]
        · rw [ite_eq_right h1]
          exact le_of_eq (Finset.sum_eq_zero fun d₂ _ ↦ by
            rw [hw_zero d₁ (by omega), abs_zero, zero_mul, zero_mul])
    _ ≤ ((D : ℝ) * (1 + Real.log D)) ^ 2 := shiftedSieve_rem_lcm_sum_le hD

/-! ### Lower Bound on `selbergSum` -/

private lemma sum_range_inv_pow_split (p : ℝ) (L : ℕ) :
    ∑ a ∈ Finset.range (L + 1), (p ^ a)⁻¹ = 1 + ∑ a ∈ Finset.Icc 1 L, (p ^ a)⁻¹ := by
  rw [Finset.sum_range_succ', pow_zero, inv_one, add_comm]
  congr 1
  refine Finset.sum_bij (fun a _ ↦ a + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos a, Nat.succ_le_of_lt (Finset.mem_range.mp ha)⟩
  · intro _ _ _ _ h; omega
  · intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_Icc_inv_pow_le {p : ℕ} (hp : 2 ≤ p) (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom0 := geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp_gt1)) (L + 1)
  have hgeom : ∑ a ∈ Finset.range (L + 1), ((p : ℝ) ^ a)⁻¹ =
      (1 - ((p : ℝ)⁻¹) ^ (L + 1)) / (1 - (p : ℝ)⁻¹) := by
    have hcongr : ∑ a ∈ Finset.range (L + 1), ((p : ℝ) ^ a)⁻¹ =
        ∑ a ∈ Finset.range (L + 1), ((p : ℝ)⁻¹) ^ a :=
      Finset.sum_congr rfl fun a _ ↦ (inv_pow (p : ℝ) a).symm
    rw [hcongr, hgeom0, ← neg_div_neg_eq, neg_sub, neg_sub]
  have h0 := sum_range_inv_pow_split (p : ℝ) L
  have hle : (1 - ((p : ℝ)⁻¹) ^ (L + 1)) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)).le
    linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) (L + 1)]
  have h1 : 1 / (1 - (p : ℝ)⁻¹) - 1 = ((p : ℝ) - 1)⁻¹ := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := hsub_pos.ne'
    field_simp; ring
  linarith

private lemma sq_sum_range_inv_pow_sub_one_le {p : ℕ} (hp : 3 ≤ p) (L : ℕ) :
    (∑ a ∈ Finset.range (L + 1), ((p : ℝ) ^ a)⁻¹) ^ 2 - 1 ≤ 2 / ((p : ℝ) - 2) := by
  have hp_ge3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : ∑ a ∈ Finset.range (L + 1), ((p : ℝ) ^ a)⁻¹ ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [sum_range_inv_pow_split]
    have hle := sum_Icc_inv_pow_le (by omega : 2 ≤ p) L
    have heq : 1 + ((p : ℝ) - 1)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsq : (∑ a ∈ Finset.range (L + 1), ((p : ℝ) ^ a)⁻¹) ^ 2 - 1 ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 := by
    have hnonneg : 0 ≤ ∑ a ∈ Finset.range (L + 1), ((p : ℝ) ^ a)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith [pow_le_pow_left₀ hnonneg h1 2]
  refine hsq.trans ?_
  have hsub1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsub2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hdiff : 2 / ((p : ℝ) - 2) + 1 - ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 =
      (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by
    field_simp; ring
  have hpos : 0 ≤ (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by positivity
  linarith

/-- Lower bound on the Selberg denominator `(shiftedSieve X z a H).selbergSum D` for `a ≥ 1`,
`L ≥ 1`, `L ^ 2 ≤ z`, `L ^ 2 ≤ D`, and a finite set `H` of primes. -/
theorem shiftedSieve_selbergSum_ge {X z D L a : ℕ} {H : Finset ℕ}
    (ha : 1 ≤ a) (hL : 1 ≤ L) (hLz : L ^ 2 ≤ z) (hLD : L ^ 2 ≤ D)
    (hH_prime : ∀ p ∈ H, p.Prime) :
    Real.log L ^ 2 * (∏ p ∈ insert 2 (H ∪ a.primeFactors), (1 - (p : ℝ)⁻¹)) ≤
      (shiftedSieve X z a H).selbergSum D := by
  set s := shiftedSieve X z a H
  set H₂ := insert 2 (H ∪ a.primeFactors)
  have hH2_prime : ∀ p ∈ H₂, p.Prime := fun p hp ↦
    (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ Nat.prime_two) fun hp' ↦
      (Finset.mem_union.mp hp').elim (hH_prime p) Nat.prime_of_mem_primeFactors
  set A := (Finset.Icc 1 L).filter fun m ↦ ∀ p ∈ m.primeFactors, p ∉ H₂
  have hA_lower : (∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹) * (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹)) ≤
      ∑ m ∈ A, (m : ℝ)⁻¹ := by
    have hprod_pos : 0 < ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹) := Finset.prod_pos fun p hp ↦
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hH2_prime p hp).one_lt))
    suffices hmul : ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ ≤
        (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹)⁻¹) * ∑ m ∈ A, (m : ℝ)⁻¹ by
      rw [Finset.prod_inv_distrib] at hmul
      calc (∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹) * (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹))
          ≤ ((∏ p ∈ H₂, (1 - (p : ℝ)⁻¹))⁻¹ * ∑ m ∈ A, (m : ℝ)⁻¹) *
              (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_right hmul hprod_pos.le
        _ = ∑ m ∈ A, (m : ℝ)⁻¹ := by
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
    set E := Fintype.piFinset fun _p : H₂ ↦ Finset.range (L + 1)
    have hsplit_sum : ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ ≤
        ∑ e ∈ E, ∑ m₂ ∈ A, (∏ p : H₂, (((p : ℕ) : ℝ) ^ (e p))⁻¹) * (m₂ : ℝ)⁻¹ := by
      rw [← Finset.sum_product']
      let φ : ℕ → ((p : H₂) → ℕ) × ℕ := fun m ↦
        (fun p ↦ m.factorization p.1, m / ∏ p ∈ m.primeFactors ∩ H₂, p ^ (m.factorization p))
      have hdiv_eq : ∀ m ∈ Finset.Icc 1 L,
          (∏ p ∈ m.primeFactors ∩ H₂, p ^ (m.factorization p)) ∣ m ∧
          (∏ p : H₂, (p : ℕ) ^ (m.factorization p.1)) * (φ m).2 = m := by
        intro m hm
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        have hfac : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
          simpa only [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hm0
        have h1 : ∏ p ∈ m.primeFactors ∩ H₂, p ^ (m.factorization p) =
            ∏ p : H₂, (p : ℕ) ^ (m.factorization p.1) := by
          conv_rhs => rw [Finset.prod_coe_sort H₂ (fun p ↦ p ^ (m.factorization p))]
          refine Finset.prod_subset Finset.inter_subset_right fun p hp hnot ↦ ?_
          have hnot_pf : p ∉ m.primeFactors := fun hmp ↦ hnot (Finset.mem_inter.mpr ⟨hmp, hp⟩)
          simp [Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hnot_pf)]
        have hdvd : ∏ p ∈ m.primeFactors ∩ H₂, p ^ (m.factorization p) ∣ m := by
          conv_rhs => rw [← hfac]
          exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left
        exact ⟨hdvd, by rw [← h1]; exact Nat.mul_div_cancel' hdvd⟩
      refine sum_le_sum_of_injOn φ ?_ ?_ (fun _ _ ↦ by positivity) ?_
      · intro m hm
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hm_le : m ≤ L := (Finset.mem_Icc.mp hm).2
        obtain ⟨_, hmul⟩ := hdiv_eq m hm
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_range.mpr ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans hm_le⟩,
            fun q hq hqH2 ↦ ?_⟩⟩
        · have hpow := Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p.1)
          have hlt : m.factorization p.1 < p.1 ^ m.factorization p.1 :=
            Nat.lt_pow_self (hH2_prime p.1 p.2).one_lt
          dsimp only [φ]
          omega
        · by_contra h0; have : (φ m).2 = 0 := by omega
          rw [this, mul_zero] at hmul; omega
        · have hm2_pos : 0 < (φ m).2 := by
            by_contra h0; have : (φ m).2 = 0 := by omega
            rw [this, mul_zero] at hmul; omega
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hprod_pos : 0 < ∏ p : H₂, (p : ℕ) ^ (m.factorization p.1) :=
            Finset.prod_pos fun p _ ↦ pow_pos (hH2_prime p.1 p.2).pos _
          have hv := congrArg (fun n ↦ n.factorization q) hmul
          rw [Nat.factorization_mul hprod_pos.ne' hm2_pos.ne', Finsupp.coe_add, Pi.add_apply] at hv
          have hv_prod : (∏ p : H₂, (p : ℕ) ^ (m.factorization p.1)).factorization q =
              m.factorization q := by
            rw [Nat.factorization_prod (fun p _ ↦ pow_ne_zero _ (hH2_prime p.1 p.2).ne_zero),
              Finset.sum_apply', Finset.sum_eq_single (⟨q, hqH2⟩ : H₂)]
            · rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                hq_pr.factorization_self, mul_one]
            · intro p _ hne
              have hp_not_dvd : ¬ q ∣ p.1 := fun hdvd ↦ hne (Subtype.ext
                ((Nat.prime_dvd_prime_iff_eq hq_pr (hH2_prime p.1 p.2)).mp hdvd).symm)
              rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd hp_not_dvd, mul_zero]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          exact (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq)) (by omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [← (hdiv_eq m₁ hm₁).2, ← (hdiv_eq m₂ hm₂).2, congrArg Prod.snd heq]
        congr 1
        exact Finset.prod_congr rfl fun p _ ↦
          congrArg (p.1 ^ ·) (congrFun (congrArg Prod.fst heq) p)
      · intro m hm
        have hmulR : (m : ℝ) =
            (∏ p : H₂, ((p : ℕ) : ℝ) ^ (m.factorization p.1)) * ((φ m).2 : ℝ) := by
          exact_mod_cast (hdiv_eq m hm).2.symm
        rw [hmulR, mul_inv, Finset.prod_inv_distrib]
    refine hsplit_sum.trans ?_
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hpi : ∑ i ∈ E, ∏ p : H₂, (((p : ℕ) : ℝ) ^ i p)⁻¹ =
        ∏ p : H₂, ∑ k ∈ Finset.range (L + 1), (((p : ℕ) : ℝ) ^ k)⁻¹ :=
      (Finset.prod_univ_sum (t := fun _ : H₂ ↦ Finset.range (L + 1))
        (f := fun (p : H₂) (k : ℕ) ↦ (((p : ℕ) : ℝ) ^ k)⁻¹)).symm
    rw [hpi, ← Finset.prod_coe_sort H₂ (fun p ↦ (1 - (p : ℝ)⁻¹)⁻¹)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p _ ↦ ?_
    have hp_pr := hH2_prime p.1 p.2
    rw [sum_range_inv_pow_split]
    have hle := sum_Icc_inv_pow_le hp_pr.two_le L
    have heq : 1 + (((p : ℕ) : ℝ) - 1)⁻¹ = (1 - ((p : ℝ)⁻¹))⁻¹ := by
      have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp_pr.two_le
        linarith
      field_simp; ring
    linarith
  have h2d : (∑ m₁ ∈ Finset.Icc 1 L, (m₁ : ℝ)⁻¹) * (∑ m₂ ∈ A, (m₂ : ℝ)⁻¹) ≤
      s.selbergSum D := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    set rad : ℕ × ℕ → ℕ := fun m ↦ ∏ p ∈ (m.1 * m.2).primeFactors, p
    have hrad_mem : ∀ m ∈ (Finset.Icc 1 L) ×ˢ A,
        rad m ∈ s.prodPrimes.divisors.filter fun d ↦ d ≤ D := by
      intro m hm
      simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_Icc] at hm
      have hprod_pos : 0 < m.1 * m.2 := Nat.mul_pos hm.1.1 hm.2.1.1
      have hprod_le_sq : m.1 * m.2 ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm.1.2 hm.2.1.2
      have hprod_le_z : m.1 * m.2 ≤ z := hprod_le_sq.trans hLz
      have hprod_le_D : m.1 * m.2 ≤ D := hprod_le_sq.trans hLD
      have hrad_dvd_prod : rad m ∣ m.1 * m.2 := by
        have hfac : ∏ p ∈ (m.1 * m.2).primeFactors, p ^ ((m.1 * m.2).factorization p) =
            m.1 * m.2 := by
          simpa only [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hprod_pos.ne'
        rw [← hfac]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hge : 1 ≤ (m.1 * m.2).factorization p := Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp))
        simpa using Nat.pow_dvd_pow p hge
      have hrad_dvd_P : rad m ∣ s.prodPrimes := by
        change (∏ p ∈ (m.1 * m.2).primeFactors, p) ∣ ∏ p ∈ Nat.primesLE z, p
        refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦
          Nat.mem_primesLE.mpr
            ⟨(Nat.le_of_dvd hprod_pos (Nat.dvd_of_mem_primeFactors hp)).trans hprod_le_z,
             Nat.prime_of_mem_primeFactors hp⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, s.prodPrimes_ne_zero⟩,
        (Nat.le_of_dvd hprod_pos hrad_dvd_prod).trans hprod_le_D⟩
    rw [s.selbergSum_def, ← Finset.sum_fiberwise_of_maps_to hrad_mem]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hd0 : d ≠ 0 := (s.squarefree_of_dvd_prodPrimes hdP).ne_zero
    let allowed : ℕ → Finset (ℕ × ℕ) := fun p ↦
      if p ∈ H₂ then (Finset.Icc 1 L) ×ˢ {0}
      else ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).erase (0, 0)
    set E := Fintype.piFinset fun p : d.primeFactors ↦ allowed p.1
    have hfiber_le :
        ∑ m ∈ ((Finset.Icc 1 L) ×ˢ A).filter (fun m ↦ rad m = d),
          (m.1 : ℝ)⁻¹ * (m.2 : ℝ)⁻¹ ≤
        ∑ e ∈ E, ∏ p : d.primeFactors,
          (((p : ℕ) : ℝ) ^ (e p).1)⁻¹ * (((p : ℕ) : ℝ) ^ (e p).2)⁻¹ := by
      let ψ : ℕ × ℕ → (p : d.primeFactors) → ℕ × ℕ :=
        fun m p ↦ (m.1.factorization p.1, m.2.factorization p.1)
      have hpf_eq : ∀ m ∈ ((Finset.Icc 1 L) ×ˢ A).filter (fun m ↦ rad m = d),
          (m.1 * m.2).primeFactors = d.primeFactors := by
        intro m hm
        have hrad_eq : ∏ p ∈ (m.1 * m.2).primeFactors, p = d := (Finset.mem_filter.mp hm).2
        ext p
        exact ⟨fun hp ↦ Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, hrad_eq ▸ Finset.dvd_prod_of_mem _ hp, hd0⟩,
          fun hp ↦ prime_mem_of_dvd_prod_primes (Nat.prime_of_mem_primeFactors hp)
            (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq)
            (hrad_eq.symm ▸ Nat.dvd_of_mem_primeFactors hp)⟩
      refine sum_le_sum_of_injOn ψ ?_ ?_ (fun _ _ ↦ by positivity) ?_
      · intro m hm
        have hpf := hpf_eq m hm
        have hm_mem := (Finset.mem_filter.mp hm).1
        simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_Icc] at hm_mem
        rw [Fintype.mem_piFinset]; intro p
        have hp_pr := Nat.prime_of_mem_primeFactors p.2
        have hv1_le : m.1.factorization p.1 ≤ L := by
          have h1 := Nat.le_of_dvd hm_mem.1.1 (Nat.ordProj_dvd m.1 p.1)
          have h2 : m.1.factorization p.1 < p.1 ^ m.1.factorization p.1 :=
            Nat.lt_pow_self hp_pr.one_lt
          omega
        have hv2_le : m.2.factorization p.1 ≤ L := by
          have h1 := Nat.le_of_dvd hm_mem.2.1.1 (Nat.ordProj_dvd m.2 p.1)
          have h2 : m.2.factorization p.1 < p.1 ^ m.2.factorization p.1 :=
            Nat.lt_pow_self hp_pr.one_lt
          omega
        have hsum_pos : 0 < m.1.factorization p.1 + m.2.factorization p.1 := by
          have hp_mem : p.1 ∈ (m.1 * m.2).primeFactors := by rw [hpf]; exact p.2
          have hne0 : (m.1 * m.2).factorization p.1 ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization]
            exact hp_mem
          rw [Nat.factorization_mul (by omega : m.1 ≠ 0) (by omega : m.2 ≠ 0),
            Finsupp.coe_add, Pi.add_apply] at hne0
          omega
        dsimp only [allowed, ψ]
        split_ifs with hpH2
        · have hv2_0 : m.2.factorization p.1 = 0 := by
            by_contra hne0
            exact hm_mem.2.2 p.1 (Nat.support_factorization m.2 ▸ Finsupp.mem_support_iff.mpr hne0)
              hpH2
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hv1_le⟩,
            Finset.mem_singleton.mpr hv2_0⟩
        · refine Finset.mem_erase.mpr ⟨fun h00 ↦ ?_, Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
          have h1 := congrArg Prod.fst h00; have h2 := congrArg Prod.snd h00; omega
      · intro m₁ hm₁ m₂ hm₂ heq
        have hpf1 := hpf_eq m₁ hm₁; have hpf2 := hpf_eq m₂ hm₂
        have hm1_mem := (Finset.mem_filter.mp hm₁).1; have hm2_mem := (Finset.mem_filter.mp hm₂).1
        simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_Icc] at hm1_mem hm2_mem
        have hfac_eq : ∀ (x y : ℕ), 0 < x → 0 < y →
            x.primeFactors ⊆ d.primeFactors → y.primeFactors ⊆ d.primeFactors →
            (∀ p : d.primeFactors, x.factorization p.1 = y.factorization p.1) → x = y := by
          intro x y hx hy hsx hsy hall
          have hdx : ∏ p ∈ d.primeFactors, p ^ (x.factorization p) = x := by
            have hfx : ∏ p ∈ x.primeFactors, p ^ (x.factorization p) = x := by
              simpa only [Finsupp.prod, Nat.support_factorization] using
                Nat.prod_factorization_pow_eq_self hx.ne'
            conv_rhs => rw [← hfx]
            symm
            refine Finset.prod_subset hsx fun p _ hnot ↦ ?_
            simp [Finsupp.notMem_support_iff.mp (Nat.support_factorization x ▸ hnot)]
          have hdy : ∏ p ∈ d.primeFactors, p ^ (y.factorization p) = y := by
            have hfy : ∏ p ∈ y.primeFactors, p ^ (y.factorization p) = y := by
              simpa only [Finsupp.prod, Nat.support_factorization] using
                Nat.prod_factorization_pow_eq_self hy.ne'
            conv_rhs => rw [← hfy]
            symm
            refine Finset.prod_subset hsy fun p _ hnot ↦ ?_
            simp [Finsupp.notMem_support_iff.mp (Nat.support_factorization y ▸ hnot)]
          rw [← hdx, ← hdy]
          exact Finset.prod_congr rfl fun p hp ↦ by rw [hall ⟨p, hp⟩]
        exact Prod.ext
          (hfac_eq m₁.1 m₂.1 hm1_mem.1.1 hm2_mem.1.1
            (by
              rw [← hpf1, Nat.primeFactors_mul (by omega) (by omega)]
              exact Finset.subset_union_left)
            (by
              rw [← hpf2, Nat.primeFactors_mul (by omega) (by omega)]
              exact Finset.subset_union_left)
            fun p ↦ congrArg Prod.fst (congrFun heq p))
          (hfac_eq m₁.2 m₂.2 hm1_mem.2.1.1 hm2_mem.2.1.1
            (by
              rw [← hpf1, Nat.primeFactors_mul (by omega) (by omega)]
              exact Finset.subset_union_right)
            (by
              rw [← hpf2, Nat.primeFactors_mul (by omega) (by omega)]
              exact Finset.subset_union_right)
            fun p ↦ congrArg Prod.snd (congrFun heq p))
      · intro m hm
        have hpf := hpf_eq m hm
        have hm_mem := (Finset.mem_filter.mp hm).1
        simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_Icc] at hm_mem
        have hprod_of : ∀ x : ℕ, 0 < x → x.primeFactors ⊆ d.primeFactors →
            (x : ℝ) = ∏ p : d.primeFactors, ((p : ℕ) : ℝ) ^ (x.factorization p.1) := by
          intro x hx hsub
          have hfx : ∏ p ∈ x.primeFactors, p ^ (x.factorization p) = x := by
            simpa only [Finsupp.prod, Nat.support_factorization] using
              Nat.prod_factorization_pow_eq_self hx.ne'
          have hnat : x = ∏ p : d.primeFactors, p.1 ^ (x.factorization p.1) := by
            conv_rhs => rw [Finset.prod_coe_sort d.primeFactors (fun p ↦ p ^ (x.factorization p))]
            conv_lhs => rw [← hfx]
            refine Finset.prod_subset hsub fun p _ hnot ↦ ?_
            simp [Finsupp.notMem_support_iff.mp (Nat.support_factorization x ▸ hnot)]
          exact_mod_cast hnat
        rw [hprod_of m.1 hm_mem.1.1
            (by
              rw [← hpf, Nat.primeFactors_mul (by omega) (by omega)]
              exact Finset.subset_union_left),
          hprod_of m.2 hm_mem.2.1.1
            (by
              rw [← hpf, Nat.primeFactors_mul (by omega) (by omega)]
              exact Finset.subset_union_right),
          ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine hfiber_le.trans ?_
    have hpi : ∑ e ∈ E, ∏ p : d.primeFactors,
          (((p : ℕ) : ℝ) ^ (e p).1)⁻¹ * (((p : ℕ) : ℝ) ^ (e p).2)⁻¹ =
        ∏ p : d.primeFactors, ∑ ab ∈ allowed p.1,
          (((p : ℕ) : ℝ) ^ ab.1)⁻¹ * (((p : ℕ) : ℝ) ^ ab.2)⁻¹ :=
      (Finset.prod_univ_sum (t := fun p : d.primeFactors ↦ allowed p.1)
        (f := fun (p : d.primeFactors) (ab : ℕ × ℕ) ↦
          (((p : ℕ) : ℝ) ^ ab.1)⁻¹ * (((p : ℕ) : ℝ) ^ ab.2)⁻¹)).symm
    rw [hpi, s.selbergTerms_apply, ← s.prod_primeFactors_nu hdP,
      ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort d.primeFactors]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p _ ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors p.2
    have hnu_p : s.nu p.1 = (shiftedOmega a H p.1 : ℝ) / (p.1 : ℝ) := by
      simp [s, shiftedSieve, shiftedNu, hp_pr.ne_zero, hp_pr.primeFactors]
    rw [hnu_p]
    dsimp only [allowed]
    split_ifs with hpH2
    · have hω1 : shiftedOmega a H p.1 = 1 := by
        unfold shiftedOmega
        rcases Finset.mem_insert.mp hpH2 with h2 | hp'
        · rw [ite_eq_right]; omega
        · rcases Finset.mem_union.mp hp' with hpH | hpa
          · rw [ite_eq_right]; exact fun h ↦ h.2.2 hpH
          · rw [ite_eq_right]; exact fun h ↦ h.2.1 (Nat.dvd_of_mem_primeFactors hpa)
      rw [hω1, Nat.cast_one]
      have hsimp : (1 / (p.1 : ℝ)) * (1 - 1 / (p.1 : ℝ))⁻¹ = ((p.1 : ℝ) - 1)⁻¹ := by
        have hp0 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
        have hp1 : (p.1 : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_pr.two_le
          linarith
        field_simp
      rw [hsimp, Finset.sum_product]
      simp only [Finset.sum_singleton, pow_zero, inv_one, mul_one]
      exact sum_Icc_inv_pow_le hp_pr.two_le L
    · have hp_ne2 : p.1 ≠ 2 := fun h ↦ hpH2 (h ▸ Finset.mem_insert_self 2 _)
      have hp_ge3 : 3 ≤ p.1 := by have := hp_pr.two_le; omega
      have hp_notH : p.1 ∉ H := fun h ↦ hpH2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hp_not_dvd : ¬ p.1 ∣ a := fun hdvd ↦ hpH2 (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, by omega⟩)))
      have hω2 : shiftedOmega a H p.1 = 2 := by
        unfold shiftedOmega; exact ite_eq_left ⟨hp_ge3, hp_not_dvd, hp_notH⟩
      rw [hω2, Nat.cast_ofNat]
      have hsimp : (2 / (p.1 : ℝ)) * (1 - 2 / (p.1 : ℝ))⁻¹ = 2 / ((p.1 : ℝ) - 2) := by
        have hp0 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
        have hp2 : (p.1 : ℝ) - 2 ≠ 0 := by
          have : (3 : ℝ) ≤ p.1 := by exact_mod_cast hp_ge3
          linarith
        field_simp
      rw [hsimp]
      have h00_mem : (0, 0) ∈ (Finset.range (L + 1)) ×ˢ (Finset.range (L + 1)) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L),
          Finset.mem_range.mpr (Nat.succ_pos L)⟩
      have herase : ∑ ab ∈ ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).erase (0, 0),
            (((p : ℕ) : ℝ) ^ ab.1)⁻¹ * (((p : ℕ) : ℝ) ^ ab.2)⁻¹ =
          (∑ a ∈ Finset.range (L + 1), (((p : ℕ) : ℝ) ^ a)⁻¹) ^ 2 - 1 := by
        have hadd := Finset.add_sum_erase ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1)))
          (fun ab : ℕ × ℕ ↦ (((p : ℕ) : ℝ) ^ ab.1)⁻¹ * (((p : ℕ) : ℝ) ^ ab.2)⁻¹) h00_mem
        have hfull : ∑ ab ∈ (Finset.range (L + 1)) ×ˢ (Finset.range (L + 1)),
            (((p : ℕ) : ℝ) ^ ab.1)⁻¹ * (((p : ℕ) : ℝ) ^ ab.2)⁻¹ =
            (∑ a ∈ Finset.range (L + 1), (((p : ℕ) : ℝ) ^ a)⁻¹) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
        simp only [pow_zero, inv_one, mul_one] at hadd
        linarith
      rw [herase]
      exact sq_sum_range_inv_pow_sub_one_le hp_ge3 L
  have hH_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hprod_nonneg : 0 ≤ ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hH2_prime p hp).pos))
  calc Real.log L ^ 2 * (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹))
      ≤ (∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹) ^ 2 * (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hL)) (log_le_sum_inv_Icc hL) 2)
          hprod_nonneg
    _ = (∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹) *
          ((∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹) * (∏ p ∈ H₂, (1 - (p : ℝ)⁻¹))) := by ring
    _ ≤ (∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹) * (∑ m ∈ A, (m : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hA_lower hH_nonneg
    _ ≤ s.selbergSum D := h2d

/-! ### General Two-Dimensional Selberg Sieve Upper Bound -/

/-- Two-dimensional Selberg sieve upper bound on `(shiftedSieve X z a H).siftedSum` for `a ≥ 1`,
`L ≥ 2`, `L ^ 2 ≤ z`, `L ^ 2 ≤ D`, and a finite set `H` of primes. -/
theorem shiftedSieve_siftedSum_le {X z D L a : ℕ} {H : Finset ℕ}
    (ha : 1 ≤ a) (hL : 2 ≤ L) (hLz : L ^ 2 ≤ z) (hLD : L ^ 2 ≤ D)
    (hH_prime : ∀ p ∈ H, p.Prime) :
    (shiftedSieve X z a H).siftedSum ≤
      (X : ℝ) / (Real.log L ^ 2 * ∏ p ∈ insert 2 (H ∪ a.primeFactors), (1 - (p : ℝ)⁻¹)) +
        ((D : ℝ) * (1 + Real.log D)) ^ 2 := by
  set s := shiftedSieve X z a H
  have hD : 1 ≤ D := by nlinarith [show 1 ≤ L by omega]
  have hsieve := s.siftedSum_le_div_selbergSum_add hD
  have herr := shiftedSieve_rem_lcm_sum_le (X := X) (z := z) (D := D) (a := a) (H := H) hD
  have hG := shiftedSieve_selbergSum_ge (X := X) (z := z) (D := D) ha (by omega : 1 ≤ L) hLz hLD
    hH_prime
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hprod_pos : 0 < ∏ p ∈ insert 2 (H ∪ a.primeFactors), (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp ↦ sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · norm_num
    · rcases Finset.mem_union.mp hp' with hpH | hpa
      · exact_mod_cast (hH_prime p hpH).one_lt
      · exact_mod_cast (Nat.prime_of_mem_primeFactors hpa).one_lt
  have hdenom_pos :
      0 < Real.log (L : ℝ) ^ 2 * ∏ p ∈ insert 2 (H ∪ a.primeFactors), (1 - (p : ℝ)⁻¹) :=
    mul_pos (sq_pos_of_pos hlogL_pos) hprod_pos
  have hdiv :
      (X : ℝ) / s.selbergSum D ≤
        (X : ℝ) / (Real.log (L : ℝ) ^ 2 *
          ∏ p ∈ insert 2 (H ∪ a.primeFactors), (1 - (p : ℝ)⁻¹)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg X) hdenom_pos hG
  have htm : s.totalMass = (X : ℝ) := rfl
  rw [htm] at hsieve
  linarith

/-- Two-dimensional Selberg upper bound on the count of integers `m ∈ [1, X]` avoiding all
forbidden congruences modulo primes `p ≤ z`. -/
theorem card_Icc_filter_not_shiftedForbidden_le {X z D L a : ℕ} {H : Finset ℕ}
    (ha : 1 ≤ a) (hL : 2 ≤ L) (hLz : L ^ 2 ≤ z) (hLD : L ^ 2 ≤ D)
    (hH_prime : ∀ p ∈ H, p.Prime) :
    (((Finset.Icc 1 X).filter fun m ↦ ∀ p ∈ Nat.primesLE z, ¬ shiftedForbidden a H p m).card : ℝ) ≤
      (X : ℝ) / (Real.log L ^ 2 * ∏ p ∈ insert 2 (H ∪ a.primeFactors), (1 - (p : ℝ)⁻¹)) +
        ((D : ℝ) * (1 + Real.log D)) ^ 2 := by
  rw [← shiftedSieve_siftedSum_eq]
  exact shiftedSieve_siftedSum_le ha hL hLz hLD hH_prime

/-! ### Polynomial Bound for Shifted-Prime Progressions -/

/-- For every `a ≥ 1` and lower bounds `q₀, p₀ : ℕ`, there exists an exponent `K ≥ 1` such that
for all `n₁, n₂ : ℕ`, there are at least `n₁` primes `q ∈ [q₀, (max n₁ n₂ + 2) ^ K]` with
`¬ q ∣ a`, each admitting at least `n₂` primes `p ∈ [p₀, (max n₁ n₂ + 2) ^ K]` satisfying
`p ≡ a [MOD q]`.

Proved unconditionally under standard Lean axioms by combining the two-dimensional Selberg upper
bound sieve with elementary Mertens and Chebyshev bounds. -/
theorem exists_poly_bound_primes_modEq {a : ℕ} (ha : 1 ≤ a) (q₀ p₀ : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n₁ n₂ : ℕ,
      n₁ ≤ ((Finset.Icc q₀ ((max n₁ n₂ + 2) ^ K)).filter fun q ↦
        q.Prime ∧ ¬ q ∣ a ∧ n₂ ≤ ((Finset.Icc p₀ ((max n₁ n₂ + 2) ^ K)).filter
          fun p ↦ p.Prime ∧ p ≡ a [MOD q]).card).card := by
  set c₁ : ℝ := Real.exp (-8)
  have hc₁_pos : 0 < c₁ := Real.exp_pos _
  set B : ℕ := q₀ + a.primeFactors.card + 2
  set R : ℕ := 6 * B ^ 2 + 2
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (240 * (R : ℝ) / c₁)
  set m := max m₀ (max 6 (q₀ + p₀))
  have hm_ge6 : 6 ≤ m := (le_max_left 6 _).trans (le_max_right _ _)
  have hm_geqp : q₀ + p₀ ≤ m := (le_max_right 6 _).trans (le_max_right _ _)
  have hm_gt : 240 * (R : ℝ) / c₁ < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ _)
  refine ⟨8 * m, by omega, fun n₁ n₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁_pos
  · exact Nat.zero_le _
  set N : ℕ := max n₁ n₂ + 2
  have hN_ge3 : 3 ≤ N := by dsimp only [N]; omega
  generalize hX_def : N ^ (8 * m) = X
  set L := N ^ m
  set D := L ^ 2
  have hX_eq : X = L ^ 8 := by rw [← hX_def]; dsimp only [L]; rw [← pow_mul, mul_comm]
  have hL_ge : 3 ^ 6 ≤ L :=
    (Nat.pow_le_pow_right (by decide) hm_ge6).trans (Nat.pow_le_pow_left hN_ge3 m)
  have hL_pos : 1 ≤ L := by omega
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; nlinarith
  have hD_le_X : D ≤ X := by
    rw [hX_eq]; dsimp only [D]; exact Nat.pow_le_pow_right hL_pos (by decide)
  have hD_ge_qp : q₀ + p₀ ≤ D := by
    have h1 : q₀ + p₀ < 3 ^ (q₀ + p₀) := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ (q₀ + p₀) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm_geqp
    have h3 : 3 ^ m ≤ L := Nat.pow_le_pow_left hN_ge3 m
    have h4 : L ≤ D := by dsimp only [D]; nlinarith
    omega
  by_contra hlt_all
  push Not at hlt_all
  set G := (Finset.Icc q₀ D).filter fun q ↦
    q.Prime ∧ ¬ q ∣ a ∧ n₂ ≤ ((Finset.Icc p₀ X).filter fun p ↦ p.Prime ∧ p ≡ a [MOD q]).card
  have hG_lt : G.card < n₁ :=
    lt_of_le_of_lt (Finset.card_le_card fun q hq ↦ by
      simp only [G, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.trans hD_le_X⟩, hq.2⟩) hlt_all
  set H := Nat.primesLE (q₀ - 1) ∪ G
  have hH_prime : ∀ q ∈ H, q.Prime := fun q hq ↦
    (Finset.mem_union.mp hq).elim Nat.prime_of_mem_primesLE
      (fun h ↦ (Finset.mem_filter.mp h).2.1)
  set H₂ := insert 2 (H ∪ a.primeFactors)
  have hH2_prime : ∀ q ∈ H₂, q.Prime := fun q hq ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ Nat.prime_two) fun hq' ↦
      (Finset.mem_union.mp hq').elim (hH_prime q) Nat.prime_of_mem_primeFactors
  have hH2_card : H₂.card + 1 ≤ B * N := by
    have h_ins : H₂.card ≤ (H ∪ a.primeFactors).card + 1 := Finset.card_insert_le 2 _
    have h_ua : (H ∪ a.primeFactors).card ≤ H.card + a.primeFactors.card :=
      Finset.card_union_le _ _
    have h_ug : H.card ≤ (Nat.primesLE (q₀ - 1)).card + G.card := Finset.card_union_le _ _
    have h_q0 : (Nat.primesLE (q₀ - 1)).card ≤ q₀ :=
      (Nat.card_primesLE_le (q₀ - 1)).trans (Nat.sub_le q₀ 1)
    have h_sum : H₂.card + 1 ≤ B + N := by
      dsimp only [B, N]
      omega
    have h_mul : B + N ≤ B * N := by
      have hB2 : 2 ≤ B := by dsimp only [B]; omega
      nlinarith
    exact h_sum.trans h_mul
  -- 1. Chebyshev lower bound on `P₀ = primes in (D, X]`.
  set P₀ := (Finset.Icc (D + 1) X).filter Nat.Prime
  have hP0_lower : (X : ℝ) / (3 * Real.log X) - (D : ℝ) - 1 ≤ (P₀.card : ℝ) := by
    have hcheb := Nat.le_log_mul_card_primesLE X
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h1; linarith
    have hX_ge : (3 : ℝ) ^ 8 ≤ (X : ℝ) := by
      have : 3 ^ 8 ≤ X := by rw [hX_eq]; exact Nat.pow_le_pow_left (by omega : 3 ≤ L) 8
      exact_mod_cast this
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log X := by
      calc (1 : ℝ) = 2 * (1 / 2) := by ring
        _ ≤ 2 * Real.log 2 := by linarith
        _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; ring
        _ ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    have hnatlog_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log X := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlog := Real.log_le_log (pow_pos zero_lt_two _) hpow
      rw [Real.log_pow] at hlog; nlinarith
    have hpi_nonneg : (0 : ℝ) ≤ ((Nat.primesLE X).card : ℝ) + 1 :=
      add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hchebR : (X : ℝ) ≤ (3 * Real.log X) * (((Nat.primesLE X).card : ℝ) + 1) := by
      have h1 : (X : ℝ) ≤ ((Nat.log 2 X : ℝ) + 1) * (((Nat.primesLE X).card : ℝ) + 1) := by
        exact_mod_cast hcheb
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hpi_nonneg)
    have hpiX : (X : ℝ) / (3 * Real.log X) - 1 ≤ ((Nat.primesLE X).card : ℝ) := by
      have := (div_le_iff₀' (by linarith : 0 < 3 * Real.log X)).mpr hchebR; linarith
    have hpi_split : (Nat.primesLE X).card ≤ D + P₀.card := by
      have hsub : Nat.primesLE X ⊆ Nat.primesLE D ∪ P₀ := by
        intro p hp
        obtain ⟨hp_le, hp_pr⟩ := Nat.mem_primesLE.mp hp
        rw [Finset.mem_union]
        by_cases hDle : p ≤ D
        · exact Or.inl (Nat.mem_primesLE.mpr ⟨hDle, hp_pr⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le⟩, hp_pr⟩)
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_right (Nat.card_primesLE_le D) _)
    have hpi_splitR : ((Nat.primesLE X).card : ℝ) ≤ (D : ℝ) + (P₀.card : ℝ) := by
      exact_mod_cast hpi_split
    linarith
  -- 2. Partition `P₀` into primes with a bad `q ∈ [q₀, D] \ G` and primes surviving the sieve.
  have hP0_upper : (P₀.card : ℝ) ≤
      (D : ℝ) * (n₂ : ℝ) + (shiftedSieve X D a H).siftedSum := by
    set BadQ := (Finset.Icc q₀ D).filter fun q ↦ q.Prime ∧ ¬ q ∣ a ∧ q ∉ G
    set Bset := P₀.filter fun p ↦ ∃ q ∈ BadQ, p ≡ a [MOD q]
    set Sset := P₀.filter fun p ↦ ∀ q ∈ BadQ, ¬ (p ≡ a [MOD q])
    have hP0_le : P₀.card ≤ Bset.card + Sset.card :=
      (Finset.card_le_card fun p hp ↦ by
        rw [Finset.mem_union]
        by_cases h : ∃ q ∈ BadQ, p ≡ a [MOD q]
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)
        · push Not at h; exact Or.inr (Finset.mem_filter.mpr ⟨hp, h⟩)).trans
        (Finset.card_union_le _ _)
    have hB_le : Bset.card ≤ D * n₂ := by
      have hsubB : Bset ⊆ BadQ.biUnion fun q ↦
          (Finset.Icc p₀ X).filter fun p ↦ p.Prime ∧ p ≡ a [MOD q] := by
        intro p hp
        obtain ⟨hpP0, q, hqBad, hmod⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIcc, hpPr⟩ := Finset.mem_filter.mp hpP0
        have hp_ge_p0 : p₀ ≤ p := by have := (Finset.mem_Icc.mp hpIcc).1; omega
        exact Finset.mem_biUnion.mpr ⟨q, hqBad, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_ge_p0, (Finset.mem_Icc.mp hpIcc).2⟩, hpPr, hmod⟩⟩
      calc Bset.card
          ≤ ∑ q ∈ BadQ, ((Finset.Icc p₀ X).filter fun p ↦ p.Prime ∧ p ≡ a [MOD q]).card :=
            (Finset.card_le_card hsubB).trans Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ BadQ, n₂ := Finset.sum_le_sum fun q hq ↦ by
            have hq_filt := Finset.mem_filter.mp hq
            have hnotG := hq_filt.2.2.2; simp only [G, Finset.mem_filter] at hnotG
            have : ¬ n₂ ≤ ((Finset.Icc p₀ X).filter fun p ↦ p.Prime ∧ p ≡ a [MOD q]).card :=
              fun hge ↦ hnotG ⟨hq_filt.1, hq_filt.2.1, hq_filt.2.2.1, hge⟩
            omega
        _ = BadQ.card * n₂ := by simp
        _ ≤ D * n₂ := Nat.mul_le_mul_right n₂ (by
            have hsub : BadQ ⊆ Finset.Icc 1 D := fun q hq ↦ by
              have hq_pr := (Finset.mem_filter.mp hq).2.1
              have hq_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
              exact Finset.mem_Icc.mpr ⟨hq_pr.pos, hq_le⟩
            simpa using Finset.card_le_card hsub)
    have hS_le : (Sset.card : ℝ) ≤ (shiftedSieve X D a H).siftedSum := by
      rw [shiftedSieve_siftedSum_eq]
      refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
      obtain ⟨hpP0, hnoBad⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpIcc, hpPr⟩ := Finset.mem_filter.mp hpP0
      have hp_gt_D : D < p := (Finset.mem_Icc.mp hpIcc).1
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hpIcc).2⟩, fun q hq hforb ↦ ?_⟩
      obtain ⟨hq_le_D, hq_pr⟩ := Nat.mem_primesLE.mp hq
      rcases hforb with h0 | ⟨_, hq_notd, hqnotH, ha_mod⟩
      · have heq := (Nat.prime_dvd_prime_iff_eq hq_pr hpPr).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      · have hq_not_lt : ¬ q ≤ q₀ - 1 := fun hle ↦
          hqnotH (Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hle, hq_pr⟩))
        have hq_geq0 : q₀ ≤ q := by omega
        have hq_notG : q ∉ G := fun hqG ↦ hqnotH (Finset.mem_union_right _ hqG)
        exact hnoBad q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_geq0, hq_le_D⟩,
          hq_pr, hq_notd, hq_notG⟩) ha_mod
    have hP0R : (P₀.card : ℝ) ≤ (Bset.card : ℝ) + (Sset.card : ℝ) := by exact_mod_cast hP0_le
    have hBR : (Bset.card : ℝ) ≤ (D : ℝ) * (n₂ : ℝ) := by exact_mod_cast hB_le
    linarith
  -- 3. Apply the two-dimensional Selberg upper bound and Mertens lower bound.
  have hsieve := shiftedSieve_siftedSum_le (X := X) (z := D) (D := D) (L := L) (a := a)
    (H := H) ha (by omega : 2 ≤ L) le_rfl le_rfl hH_prime
  set M := (H₂.card + 1) * (2 * Nat.log 2 (H₂.card + 1) + 4)
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; nlinarith
  have hprod_ge_M : ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹) :=
    prod_primesLE_one_sub_inv_le_of_card_le hH2_prime hM_ge2 (Nat.le_card_primesLE_mul_log H₂.card)
  have hMert := exp_neg_eight_div_log_le_prod_primesLE hM_ge2
  have hM_le_powR : M ≤ N ^ R := by
    have hlog_le : Nat.log 2 (H₂.card + 1) ≤ H₂.card + 1 := (Nat.log_lt_self 2 (by omega)).le
    have h1 : M ≤ (H₂.card + 1) * (2 * (H₂.card + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * (H₂.card + 1) + 4 ≤ 6 * (H₂.card + 1) := by omega
    have h3 : (H₂.card + 1) * (6 * (H₂.card + 1)) ≤ (B * N) * (6 * (B * N)) :=
      Nat.mul_le_mul hH2_card (Nat.mul_le_mul_left 6 hH2_card)
    have h4 : (B * N) * (6 * (B * N)) = 6 * B ^ 2 * N ^ 2 := by ring
    have h5 : 6 * B ^ 2 ≤ N ^ (6 * B ^ 2) := by
      have hlt : 6 * B ^ 2 < 3 ^ (6 * B ^ 2) := Nat.lt_pow_self (by decide : 1 < 3)
      exact hlt.le.trans (Nat.pow_le_pow_left hN_ge3 _)
    calc M ≤ (H₂.card + 1) * (2 * (H₂.card + 1) + 4) := h1
      _ ≤ (H₂.card + 1) * (6 * (H₂.card + 1)) := Nat.mul_le_mul_left _ h2
      _ ≤ 6 * B ^ 2 * N ^ 2 := h4 ▸ h3
      _ ≤ N ^ (6 * B ^ 2) * N ^ 2 := Nat.mul_le_mul_right _ h5
      _ = N ^ R := by dsimp only [R]; rw [← pow_add]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM_le : Real.log (M : ℝ) ≤ (R : ℝ) * Real.log (N : ℝ) := by
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_le_R : (M : ℝ) ≤ (N : ℝ) ^ R := by
      rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hM_le_powR
    exact (Real.log_le_log hM_posR hM_le_R).trans_eq (Real.log_pow (N : ℝ) R)
  have hprod_ge : c₁ / ((R : ℝ) * Real.log (N : ℝ)) ≤ ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹) :=
    (div_le_div_of_nonneg_left hc₁_pos.le hlogM_pos hlogM_le).trans (hMert.trans hprod_ge_M)
  have hlogL : Real.log (L : ℝ) = (m : ℝ) * Real.log (N : ℝ) := by
    dsimp only [L]; rw [Nat.cast_pow, Real.log_pow]
  have hlogD : Real.log (D : ℝ) = 2 * Real.log (L : ℝ) := by
    dsimp only [D]; rw [Nat.cast_pow, Real.log_pow]; ring
  have hlogX : Real.log (X : ℝ) = 8 * Real.log (L : ℝ) := by
    rw [hX_eq, Nat.cast_pow, Real.log_pow]; ring
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by dsimp only [R]; omega : 0 < R)
  have hlogL_pos : 0 < Real.log (L : ℝ) := by rw [hlogL]; exact mul_pos hm_posR hlogN_pos
  have hdenom_ge : (c₁ * (m : ℝ) / (R : ℝ)) * Real.log (L : ℝ) ≤
      Real.log (L : ℝ) ^ 2 * ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹) := by
    have hstep := mul_le_mul_of_nonneg_left hprod_ge (sq_nonneg (Real.log (L : ℝ)))
    have hsimp : Real.log (L : ℝ) ^ 2 * (c₁ / ((R : ℝ) * Real.log (N : ℝ))) =
        (c₁ * (m : ℝ) / (R : ℝ)) * Real.log (L : ℝ) := by
      rw [hlogL]; field_simp [hlogN_pos.ne', hR_pos.ne']
    exact le_of_eq_of_le hsimp.symm hstep
  have hmain_le :
      (X : ℝ) / (Real.log (L : ℝ) ^ 2 * ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹)) ≤
        ((R : ℝ) / (c₁ * (m : ℝ))) * ((X : ℝ) / Real.log (L : ℝ)) := by
    have hdenom_pos : 0 < (c₁ * (m : ℝ) / (R : ℝ)) * Real.log (L : ℝ) :=
      mul_pos (div_pos (mul_pos hc₁_pos hm_posR) hR_pos) hlogL_pos
    calc (X : ℝ) / (Real.log (L : ℝ) ^ 2 * ∏ p ∈ H₂, (1 - (p : ℝ)⁻¹))
        ≤ (X : ℝ) / ((c₁ * (m : ℝ) / (R : ℝ)) * Real.log (L : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg X) hdenom_pos hdenom_ge
      _ = ((R : ℝ) / (c₁ * (m : ℝ))) * ((X : ℝ) / Real.log (L : ℝ)) := by
          field_simp [hc₁_pos.ne', hR_pos.ne', hm_posR.ne', hlogL_pos.ne']
  have hL_ge729 : (729 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hlogL_le_L : Real.log (L : ℝ) ≤ (L : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hD_eq : (D : ℝ) = (L : ℝ) ^ 2 := by dsimp only [D]; push_cast; ring
  have hX_eqR : (X : ℝ) = (L : ℝ) ^ 8 := by rw [hX_eq]; push_cast; ring
  have herr_le : ((D : ℝ) * (1 + Real.log (D : ℝ))) ^ 2 ≤ 9 * (L : ℝ) ^ 6 := by
    have h2 : 1 + Real.log (D : ℝ) ≤ 3 * (L : ℝ) := by rw [hlogD]; linarith
    have h3 : (D : ℝ) * (1 + Real.log (D : ℝ)) ≤ 3 * (L : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)).trans_eq (by rw [hD_eq]; ring)
    have h4 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D)
      (by linarith [hlogD, hlogL_pos])) h3 2
    linarith
  have hn₂_le_L : (n₂ : ℝ) ≤ (L : ℝ) := by
    have h1 : n₂ ≤ N := by dsimp only [N]; omega
    exact_mod_cast h1.trans (Nat.le_self_pow (by omega) N)
  have hlow_le : (D : ℝ) + 1 + (D : ℝ) * (n₂ : ℝ) + ((D : ℝ) * (1 + Real.log (D : ℝ))) ^ 2 ≤
      12 * (L : ℝ) ^ 6 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
    have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by decide)
    have hL3 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by decide)
    have hDn : (D : ℝ) * (n₂ : ℝ) ≤ (L : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_left hn₂_le_L (Nat.cast_nonneg D)).trans_eq (by rw [hD_eq]; ring)
    have h1L : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ hL1
    linarith
  -- 4. Derive the final contradiction.
  have hcomb : (X : ℝ) / (24 * Real.log (L : ℝ)) ≤
      ((R : ℝ) / (c₁ * (m : ℝ))) * ((X : ℝ) / Real.log (L : ℝ)) + 12 * (L : ℝ) ^ 6 := by
    have h24 : 3 * Real.log (X : ℝ) = 24 * Real.log (L : ℝ) := by rw [hlogX]; ring
    rw [h24] at hP0_lower; linarith
  have hmul24 := mul_le_mul_of_nonneg_right hcomb (by linarith : 0 ≤ 24 * Real.log (L : ℝ))
  have hlhs : (X : ℝ) / (24 * Real.log (L : ℝ)) * (24 * Real.log (L : ℝ)) = (L : ℝ) ^ 8 := by
    rw [div_mul_cancel₀ _ (by linarith), hX_eqR]
  have hrhs1 :
      ((R : ℝ) / (c₁ * (m : ℝ))) * ((X : ℝ) / Real.log (L : ℝ)) * (24 * Real.log (L : ℝ)) =
        (24 * (R : ℝ) / (c₁ * (m : ℝ))) * (L : ℝ) ^ 8 := by
    rw [hX_eqR]; field_simp [hlogL_pos.ne', hc₁_pos.ne', hm_posR.ne']
  have hcoeff_lt : 24 * (R : ℝ) / (c₁ * (m : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (mul_pos hc₁_pos hm_posR) (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hc₁_pos).mp hm_gt
    linarith
  have hterm1 : (24 * (R : ℝ) / (c₁ * (m : ℝ))) * (L : ℝ) ^ 8 < (1 / 2) * (L : ℝ) ^ 8 :=
    mul_lt_mul_of_pos_right hcoeff_lt (pow_pos (by linarith) 8)
  have hterm2 : 12 * (L : ℝ) ^ 6 * (24 * Real.log (L : ℝ)) < (1 / 2) * (L : ℝ) ^ 8 := by
    have hlog24 : 24 * Real.log (L : ℝ) ≤ 24 * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hlogL_le_L (by norm_num)
    have h1 : 12 * (L : ℝ) ^ 6 * (24 * Real.log (L : ℝ)) ≤ 288 * (L : ℝ) ^ 7 :=
      (mul_le_mul_of_nonneg_left hlog24 (by positivity)).trans_eq (by ring)
    have h2 : (288 : ℝ) < (1 / 2) * (L : ℝ) := by linarith
    have h3 : 288 * (L : ℝ) ^ 7 < (1 / 2) * (L : ℝ) ^ 8 :=
      (mul_lt_mul_of_pos_right h2 (pow_pos (by linarith) 7)).trans_eq (by ring)
    exact h1.trans_lt h3
  linarith

/-- Specialization of `PaperLib.NumberTheory.exists_poly_bound_primes_modEq` to shift `2`:
there exist integers `C ≥ 1` and `K ≥ 1` such that for every `n : ℕ`, there are at least `n` odd
primes `q ∈ [5, C * (n + 2) ^ K]`, each having at least `n` odd primes `p ∈ [3, C * (n + 2) ^ K]`
satisfying `p ≡ 2 [MOD q]`. -/
theorem exists_poly_bound_odd_primes_modEq_two :
    ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧ ∀ n : ℕ,
      n ≤ ((Finset.Icc 5 (C * (n + 2) ^ K)).filter fun q ↦
        q.Prime ∧ n ≤ ((Finset.Icc 3 (C * (n + 2) ^ K)).filter
          (fun p ↦ p.Prime ∧ p ≡ 2 [MOD q])).card).card := by
  obtain ⟨K, hK, hmain⟩ := exists_poly_bound_primes_modEq (by decide : 1 ≤ 2) 5 3
  refine ⟨1, K, le_rfl, hK, fun n ↦ ?_⟩
  have h := hmain n n
  simp only [max_self, one_mul] at h ⊢
  exact h.trans (Finset.card_le_card fun q hq ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨hq.1, hq.2.1, hq.2.2.2⟩)

end PaperLib.NumberTheory
