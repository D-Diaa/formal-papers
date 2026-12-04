/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Iterated Fermat-Quotient Polynomials, Modified Mahler Basis, and Shifted Digit Carries

This module develops iterated Fermat-quotient (Artin–Schreier) polynomials, the associated
modified Mahler polynomial and continuous `ℤ_[p]`-valued basis elements, and the shifted base-`p`
digit-exceedance invariant `D(m, n)` used in refined `p`-adic operator-matrix valuation bounds:

1. **Iterated Fermat-quotient polynomials** (`PadicInt.fermatIterPoly`, `PadicInt.fermatIterMap`):
   defined recursively over `ℚ` by `f₀(z) = z` and `f_{i+1}(z) = (f_i(z)^p - f_i(z)) / p`, with
   exact degree `p^i`, leading coefficient `((p : ℚ)^(∑_{j < i} p^j))⁻¹`, monomial support
   congruent to `1` modulo `p - 1`, and continuous `ℤ_[p]`-valued evaluation `fermatIterMap p i`
   satisfying `p * f_{i+1}(x) = f_i(x)^p - f_i(x)` for all `x ∈ ℤ_[p]`.
2. **Modified Mahler polynomials and continuous functions** (`PadicInt.modifiedMahlerPoly`,
   `PadicInt.modifiedMahlerExp`, `PadicInt.modifiedMahlerMap`): for the base-`p` expansion
   `n = ∑_{i ≥ 0} n_i p^i`, the product `m_n(z) = ∏_{i ≥ 0} f_i(z)^{n_i}` has exact degree `n`,
   leading coefficient `((p : ℚ)^(modifiedMahlerExp p n))⁻¹` with
   `(p - 1) * modifiedMahlerExp p n + ∑_i n_i = n`, monomial support congruent to `n` modulo
   `p - 1`, and continuous `ℤ_[p]`-valued evaluation `modifiedMahlerMap p n`.
3. **Shifted base-`p` digit-exceedance count** (`PadicInt.shiftedDigitExceed`): counts indices
   `i ≥ 0` where `(m / p^i) % p < (n / p^(i + 1)) % p`, establishing the one-step carry bound
   `D(m, n) ≤ D(m + 1, n) + 1` and the monotonicity inequality `D(m, n) + m ≤ D(ℓ, n) + ℓ` for all
   `m ≤ ℓ` and `p ≥ 2`.

## Main declarations

* `PadicInt.fermatIterPoly`, `PadicInt.fermatIterPoly_natDegree`,
  `PadicInt.fermatIterPoly_leadingCoeff`, `PadicInt.fermatIterPoly_coeff_modeq`.
* `PadicInt.fermatIterStep`, `PadicInt.fermatIterMap`, `PadicInt.coe_fermatIterMap_eq_aeval`,
  `PadicInt.mul_prime_fermatIterMap_succ`.
* `PadicInt.modifiedMahlerExp`, `PadicInt.sub_one_mul_modifiedMahlerExp_add_digitSum`,
  `PadicInt.modifiedMahlerPoly`, `PadicInt.modifiedMahlerPoly_natDegree`,
  `PadicInt.modifiedMahlerPoly_leadingCoeff`, `PadicInt.modifiedMahlerPoly_coeff_modeq`,
  `PadicInt.modifiedMahlerMap`, `PadicInt.coe_modifiedMahlerMap_eq_aeval`.
* `PadicInt.shiftedDigitExceed`, `PadicInt.shiftedDigitExceed_le_succ_add_one`,
  `PadicInt.shiftedDigitExceed_add_mono`.
-/

public section

open Polynomial

namespace PadicInt

/-! ### 1. Iterated Fermat-quotient polynomials over `ℚ` -/

/-- The `i`-th iterated Fermat-quotient polynomial over `ℚ`, defined by `f₀(z) = z` and
`f_{i+1}(z) = (f_i(z)^p - f_i(z)) / p`. -/
noncomputable def fermatIterPoly (p : ℕ) : ℕ → Polynomial ℚ
  | 0 => X
  | i + 1 => (fermatIterPoly p i ^ p - fermatIterPoly p i) * C (p : ℚ)⁻¹

@[simp]
theorem fermatIterPoly_zero (p : ℕ) : fermatIterPoly p 0 = X := by rfl

@[simp]
theorem fermatIterPoly_succ (p i : ℕ) :
    fermatIterPoly p (i + 1) = (fermatIterPoly p i ^ p - fermatIterPoly p i) * C (p : ℚ)⁻¹ := by
  rfl

@[simp]
theorem fermatIterPoly_eval_zero (p : ℕ) (hp : 1 ≤ p) (i : ℕ) :
    (fermatIterPoly p i).eval 0 = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp0 : p ≠ 0 := by omega
    simp [ih, zero_pow hp0]

private lemma geom_sum_sub_one {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    (p - 1) * (∑ j ∈ Finset.range i, p ^ j) = p ^ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp
    have h2 : 1 ≤ p ^ i * p := Nat.mul_pos h1 hp
    zify [hp, h1, h2]
    ring

private lemma mod_sub_one_eq_one {p : ℕ} (hp : 2 ≤ p) : p ≡ 1 [MOD (p - 1)] := by
  change p % (p - 1) = 1 % (p - 1)
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  have hadd : k + 2 = 1 + 1 * (k + 1) := by omega
  rw [hsub, hadd, Nat.add_mul_mod_self_right]

/-- Degree and nonvanishing of `fermatIterPoly p i` for `p ≥ 2`. -/
theorem fermatIterPoly_natDegree_and_ne_zero {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    (fermatIterPoly p i).natDegree = p ^ i ∧ fermatIterPoly p i ≠ 0 := by
  induction i with
  | zero =>
    exact ⟨by simp, X_ne_zero⟩
  | succ i ih =>
    rcases ih with ⟨hdeg, _⟩
    have hp_pos : 0 < p := by omega
    have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcinv_ne : (p : ℚ)⁻¹ ≠ 0 := inv_ne_zero hp_q_ne
    have hdeg_pow : (fermatIterPoly p i ^ p).natDegree = p * p ^ i := by
      rw [natDegree_pow, hdeg]
    have hlt_deg : (fermatIterPoly p i).natDegree < (fermatIterPoly p i ^ p).natDegree := by
      rw [hdeg, hdeg_pow]
      have hpow_pos : 0 < p ^ i := pow_pos hp_pos i
      nlinarith
    have hdeg_sub : (fermatIterPoly p i ^ p - fermatIterPoly p i).natDegree = p ^ (i + 1) := by
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt_deg),
        hdeg_pow, pow_succ']
    have hsub_ne : fermatIterPoly p i ^ p - fermatIterPoly p i ≠ 0 := by
      intro h0
      have heq : fermatIterPoly p i ^ p = fermatIterPoly p i := sub_eq_zero.mp h0
      have := congrArg Polynomial.natDegree heq
      omega
    refine ⟨?_, ?_⟩
    · rw [fermatIterPoly_succ, natDegree_mul hsub_ne (C_ne_zero.mpr hcinv_ne), hdeg_sub,
        natDegree_C, add_zero]
    · exact mul_ne_zero hsub_ne (C_ne_zero.mpr hcinv_ne)

/-- For `p ≥ 2`, `fermatIterPoly p i` is nonzero. -/
theorem fermatIterPoly_ne_zero {p : ℕ} (hp : 2 ≤ p) (i : ℕ) : fermatIterPoly p i ≠ 0 :=
  (fermatIterPoly_natDegree_and_ne_zero hp i).2

/-- For `p ≥ 2`, `fermatIterPoly p i` has exact degree `p ^ i`. -/
@[simp]
theorem fermatIterPoly_natDegree {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    (fermatIterPoly p i).natDegree = p ^ i :=
  (fermatIterPoly_natDegree_and_ne_zero hp i).1

/-- Exact leading coefficient `((p : ℚ) ^ (∑_{j < i} p^j))⁻¹` of `fermatIterPoly p i`. -/
theorem fermatIterPoly_leadingCoeff {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    (fermatIterPoly p i).leadingCoeff = ((p : ℚ) ^ (∑ j ∈ Finset.range i, p ^ j))⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp_pos : 0 < p := by omega
    have hdeg := fermatIterPoly_natDegree hp i
    have hdeg_pow : (fermatIterPoly p i ^ p).natDegree = p * p ^ i := by
      rw [natDegree_pow, hdeg]
    have hlt : (fermatIterPoly p i).natDegree < p * p ^ i := by
      rw [hdeg]
      have : 0 < p ^ i := pow_pos hp_pos i
      nlinarith
    have hdeg_sub : (fermatIterPoly p i ^ p - fermatIterPoly p i).natDegree = p * p ^ i := by
      rw [sub_eq_add_neg,
        natDegree_add_eq_left_of_natDegree_lt (by simpa [hdeg_pow] using hlt), hdeg_pow]
    have hlc_sub : (fermatIterPoly p i ^ p - fermatIterPoly p i).leadingCoeff =
        (fermatIterPoly p i ^ p).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg_sub, hdeg_pow, coeff_sub,
        coeff_eq_zero_of_natDegree_lt hlt, sub_zero]
    rw [fermatIterPoly_succ, leadingCoeff_mul, leadingCoeff_C, hlc_sub, leadingCoeff_pow, ih,
      Finset.sum_range_succ]
    have hsum : p * ∑ j ∈ Finset.range i, p ^ j + 1 = (∑ j ∈ Finset.range i, p ^ j) + p ^ i := by
      clear ih hlc_sub hdeg_sub hlt hdeg_pow hdeg
      induction i with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add, pow_succ']
        omega
    rw [← inv_pow, ← pow_mul, mul_comm _ p, ← inv_pow, ← pow_succ, hsum, inv_pow]

private lemma coeff_pow_modeq_of_modeq {p : ℕ} {f : Polynomial ℚ}
    (hf : ∀ m, f.coeff m ≠ 0 → m % (p - 1) = 1 % (p - 1) ∧ 1 ≤ m) :
    ∀ k : ℕ, ∀ m : ℕ, (f ^ k).coeff m ≠ 0 → m % (p - 1) = k % (p - 1) ∧ k ≤ m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero, coeff_one] at hm
    split_ifs at hm with h0
    · subst h0; exact ⟨by simp, le_rfl⟩
    · exact False.elim (hm rfl)
  | succ k ih =>
    intro m hm
    rw [pow_succ, coeff_mul] at hm
    obtain ⟨ab, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have ha_ne : (f ^ k).coeff ab.1 ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : f.coeff ab.2 ≠ 0 := right_ne_zero_of_mul hab_ne
    have hab_sum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab_mem
    obtain ⟨ha_mod, ha_le⟩ := ih ab.1 ha_ne
    obtain ⟨hb_mod, hb_le⟩ := hf ab.2 hb_ne
    subst hab_sum
    refine ⟨?_, by omega⟩
    rw [Nat.add_mod, ha_mod, hb_mod, ← Nat.add_mod]

/-- Every nonzero monomial of `fermatIterPoly p i` has positive degree congruent to `1`
modulo `p - 1`. -/
theorem fermatIterPoly_coeff_modeq {p : ℕ} (hp : 2 ≤ p) (i m : ℕ)
    (hm : (fermatIterPoly p i).coeff m ≠ 0) : m ≡ 1 [MOD (p - 1)] ∧ 1 ≤ m := by
  induction i generalizing m with
  | zero =>
    rw [fermatIterPoly_zero, coeff_X] at hm
    split_ifs at hm with h1
    · subst h1; exact ⟨Nat.ModEq.refl 1, le_rfl⟩
    · exact False.elim (hm rfl)
  | succ i ih =>
    rw [fermatIterPoly_succ, coeff_mul_C] at hm
    have hsub : (fermatIterPoly p i ^ p - fermatIterPoly p i).coeff m ≠ 0 :=
      left_ne_zero_of_mul hm
    rw [coeff_sub] at hsub
    by_cases hpow : (fermatIterPoly p i ^ p).coeff m ≠ 0
    · obtain ⟨hmod, hle⟩ := coeff_pow_modeq_of_modeq ih p m hpow
      exact ⟨Nat.ModEq.trans hmod (mod_sub_one_eq_one hp), by omega⟩
    · push Not at hpow
      rw [hpow, zero_sub, neg_ne_zero] at hsub
      exact ih m hsub

/-! ### 2. Continuous `ℤ_[p]`-valued realization of iterated Fermat quotients -/

section PadicRealization
variable (p : ℕ) [Fact p.Prime]

private lemma norm_pow_sub_self_div_prime_le_one (x : ℤ_[p]) :
    ‖(((x : ℚ_[p]) ^ p - (x : ℚ_[p])) / (p : ℚ_[p]))‖ ≤ 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hzmod : PadicInt.toZMod (x ^ p - x) = 0 := by
    rw [map_sub, map_pow, ZMod.pow_card, sub_self]
  have hdvd : (p : ℤ_[p]) ∣ x ^ p - x := (PadicInt.toZMod_eq_zero_iff_dvd (x ^ p - x)).mp hzmod
  rcases hdvd with ⟨y, hy⟩
  have hcast : ((x ^ p - x : ℤ_[p]) : ℚ_[p]) = (((p : ℤ_[p]) * y : ℤ_[p]) : ℚ_[p]) :=
    congrArg (algebraMap ℤ_[p] ℚ_[p]) hy
  push_cast at hcast
  have hq : ((x : ℚ_[p]) ^ p - (x : ℚ_[p])) / (p : ℚ_[p]) = (y : ℚ_[p]) := by
    rw [hcast, mul_div_cancel_left₀ _ hp_ne]
  rw [hq]
  exact PadicInt.norm_le_one y

/-- Single-step continuous Fermat-quotient map `x ↦ (x^p - x) / p` on `ℤ_[p]`. -/
noncomputable def fermatIterStep : C(ℤ_[p], ℤ_[p]) where
  toFun x :=
    ⟨((x : ℚ_[p]) ^ p - (x : ℚ_[p])) / (p : ℚ_[p]), norm_pow_sub_self_div_prime_le_one p x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

@[simp]
theorem coe_fermatIterStep_apply (x : ℤ_[p]) :
    ((fermatIterStep p x : ℤ_[p]) : ℚ_[p]) =
      ((x : ℚ_[p]) ^ p - (x : ℚ_[p])) / (p : ℚ_[p]) := by rfl

/-- The `i`-th iterated Fermat-quotient continuous map `C(ℤ_[p], ℤ_[p])`. -/
noncomputable def fermatIterMap : ℕ → C(ℤ_[p], ℤ_[p])
  | 0 => ContinuousMap.id ℤ_[p]
  | i + 1 => (fermatIterStep p).comp (fermatIterMap i)

@[simp]
theorem fermatIterMap_zero : fermatIterMap p 0 = ContinuousMap.id ℤ_[p] := by rfl

@[simp]
theorem fermatIterMap_succ (i : ℕ) :
    fermatIterMap p (i + 1) = (fermatIterStep p).comp (fermatIterMap p i) := by rfl

/-- In `ℚ_[p]`, `fermatIterMap p i x` agrees with `aeval (x : ℚ_[p]) (fermatIterPoly p i)`. -/
theorem coe_fermatIterMap_eq_aeval (i : ℕ) (x : ℤ_[p]) :
    ((fermatIterMap p i x : ℤ_[p]) : ℚ_[p]) = aeval (x : ℚ_[p]) (fermatIterPoly p i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [fermatIterMap_succ, ContinuousMap.comp_apply, coe_fermatIterStep_apply, ih,
      fermatIterPoly_succ, map_mul, map_sub, map_pow, aeval_C, map_inv₀, map_natCast,
      div_eq_mul_inv]

/-- Recurrence `p * f_{i+1}(x) = f_i(x)^p - f_i(x)` in `ℤ_[p]`. -/
theorem mul_prime_fermatIterMap_succ (i : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) * fermatIterMap p (i + 1) x = (fermatIterMap p i x) ^ p - fermatIterMap p i x := by
  have hp_prime : p.Prime := Fact.out
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  ext
  change ((p : ℤ_[p]) * fermatIterMap p (i + 1) x : ℚ_[p]) =
    (((fermatIterMap p i x) ^ p - fermatIterMap p i x : ℤ_[p]) : ℚ_[p])
  push_cast
  rw [fermatIterMap_succ, ContinuousMap.comp_apply, coe_fermatIterStep_apply,
    mul_div_cancel₀ _ hp_ne]

end PadicRealization

/-! ### 3. Modified Mahler basis polynomials and base-`p` digit sums -/

private lemma sum_digits_range_mul_pow (p n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ((n / p ^ i) % p) * p ^ i) + (n / p ^ (n + 1)) * p ^ (n + 1) =
      n := by
  have hrec : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, ((n / p ^ i) % p) * p ^ i) + (n / p ^ k) * p ^ k = n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hdiv : n / p ^ k = (n / p ^ k) % p + p * (n / p ^ (k + 1)) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact (Nat.mod_add_div (n / p ^ k) p).symm
      calc
        (∑ i ∈ Finset.range k, ((n / p ^ i) % p) * p ^ i) +
            ((n / p ^ k) % p) * p ^ k + (n / p ^ (k + 1)) * p ^ (k + 1)
          = (∑ i ∈ Finset.range k, ((n / p ^ i) % p) * p ^ i) +
              ((n / p ^ k) % p + p * (n / p ^ (k + 1))) * p ^ k := by
              rw [pow_succ]; ring
        _ = (∑ i ∈ Finset.range k, ((n / p ^ i) % p) * p ^ i) + (n / p ^ k) * p ^ k := by
              rw [← hdiv]
        _ = n := ih
  exact hrec (n + 1)

private lemma div_pow_succ_self_eq_zero {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    n / p ^ (n + 1) = 0 := by
  apply Nat.div_eq_of_lt
  calc
    n < n + 1 := Nat.lt_succ_self n
    _ ≤ 2 ^ (n + 1) := by
      clear hp
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        omega
    _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp (n + 1)

private lemma sum_digits_mul_pow_eq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((n / p ^ i) % p) * p ^ i = n := by
  have h := sum_digits_range_mul_pow p n
  rw [div_pow_succ_self_eq_zero hp n, zero_mul, add_zero] at h
  exact h

/-- Denominator exponent `∑_{i ≤ n} ((n / p^i) % p) * (∑_{j < i} p^j)` of the leading coefficient
of the `n`-th modified Mahler polynomial. -/
def modifiedMahlerExp (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ((n / p ^ i) % p) * (∑ j ∈ Finset.range i, p ^ j)

@[simp]
theorem modifiedMahlerExp_zero (p : ℕ) : modifiedMahlerExp p 0 = 0 := by
  simp [modifiedMahlerExp]

/-- Legendre-type identity `(p - 1) * modifiedMahlerExp p n + ∑_{i ≤ n} ((n / p^i) % p) = n`. -/
theorem sub_one_mul_modifiedMahlerExp_add_digitSum {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p - 1) * modifiedMahlerExp p n + ∑ i ∈ Finset.range (n + 1), (n / p ^ i) % p = n := by
  unfold modifiedMahlerExp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (p - 1) * (((n / p ^ i) % p) * ∑ j ∈ Finset.range i, p ^ j) + (n / p ^ i) % p =
        ((n / p ^ i) % p) * p ^ i := by
    intro i _
    have hg := geom_sum_sub_one (by omega : 1 ≤ p) i
    have hpow : 1 ≤ p ^ i := Nat.one_le_pow i p (by omega)
    calc
      (p - 1) * (((n / p ^ i) % p) * ∑ j ∈ Finset.range i, p ^ j) + (n / p ^ i) % p
        = ((n / p ^ i) % p) * ((p - 1) * ∑ j ∈ Finset.range i, p ^ j + 1) := by ring
      _ = ((n / p ^ i) % p) * (p ^ i - 1 + 1) := by rw [hg]
      _ = ((n / p ^ i) % p) * p ^ i := by rw [Nat.sub_add_cancel hpow]
  rw [Finset.sum_congr rfl hterm]
  exact sum_digits_mul_pow_eq hp n

/-- The `n`-th modified Mahler polynomial `m_n(z) = ∏_{i=0}^n f_i(z)^{(n / p^i) % p}` over `ℚ`. -/
noncomputable def modifiedMahlerPoly (p n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range (n + 1), fermatIterPoly p i ^ ((n / p ^ i) % p)

theorem modifiedMahlerPoly_eq (p n : ℕ) :
    modifiedMahlerPoly p n =
      ∏ i ∈ Finset.range (n + 1), fermatIterPoly p i ^ ((n / p ^ i) % p) := by
  rfl

@[simp]
theorem modifiedMahlerPoly_zero (p : ℕ) : modifiedMahlerPoly p 0 = 1 := by
  simp [modifiedMahlerPoly]

/-- For `p ≥ 2`, `modifiedMahlerPoly p n` is nonzero. -/
theorem modifiedMahlerPoly_ne_zero {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    modifiedMahlerPoly p n ≠ 0 := by
  unfold modifiedMahlerPoly
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (fermatIterPoly_ne_zero hp i)

/-- For `p ≥ 2`, `modifiedMahlerPoly p n` has exact degree `n`. -/
@[simp]
theorem modifiedMahlerPoly_natDegree {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (modifiedMahlerPoly p n).natDegree = n := by
  unfold modifiedMahlerPoly
  rw [natDegree_prod _ _ (fun i _ ↦ pow_ne_zero _ (fermatIterPoly_ne_zero hp i))]
  simp_rw [natDegree_pow, fermatIterPoly_natDegree hp]
  exact sum_digits_mul_pow_eq hp n

/-- Exact leading coefficient `((p : ℚ) ^ (modifiedMahlerExp p n))⁻¹` of
`modifiedMahlerPoly p n`. -/
theorem modifiedMahlerPoly_leadingCoeff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (modifiedMahlerPoly p n).leadingCoeff = ((p : ℚ) ^ modifiedMahlerExp p n)⁻¹ := by
  unfold modifiedMahlerPoly modifiedMahlerExp
  rw [leadingCoeff_prod]
  simp_rw [leadingCoeff_pow, fermatIterPoly_leadingCoeff hp, ← inv_pow, ← pow_mul]
  clear hp
  induction (Finset.range (n + 1)) using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, ← pow_add,
      mul_comm ((n / p ^ a) % p)]

/-- Every nonzero monomial of `modifiedMahlerPoly p n` has degree congruent to `n`
modulo `p - 1`. -/
theorem modifiedMahlerPoly_coeff_modeq {p : ℕ} (hp : 2 ≤ p) (n m : ℕ)
    (hm : (modifiedMahlerPoly p n).coeff m ≠ 0) : m ≡ n [MOD (p - 1)] := by
  unfold modifiedMahlerPoly at hm
  have hprod : ∀ s : Finset ℕ, ∀ m : ℕ,
      (∏ i ∈ s, fermatIterPoly p i ^ ((n / p ^ i) % p)).coeff m ≠ 0 →
        m ≡ (∑ i ∈ s, ((n / p ^ i) % p) * p ^ i) [MOD (p - 1)] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm0
      rw [Finset.prod_empty, coeff_one] at hm0
      split_ifs at hm0 with h0
      · subst h0; simp [Nat.ModEq]
      · exact False.elim (hm0 rfl)
    | @insert a s has ih =>
      intro m hm_ins
      rw [Finset.prod_insert has, coeff_mul] at hm_ins
      obtain ⟨uv, huv_mem, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ins
      have hu_ne := left_ne_zero_of_mul huv_ne
      have hv_ne := right_ne_zero_of_mul huv_ne
      have huv_eq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv_mem
      obtain ⟨hu_mod, _⟩ := coeff_pow_modeq_of_modeq (fermatIterPoly_coeff_modeq hp a)
        ((n / p ^ a) % p) uv.1 hu_ne
      have hv_mod := ih uv.2 hv_ne
      have hpow_one : p ^ a ≡ 1 [MOD (p - 1)] := by
        simpa using (mod_sub_one_eq_one hp).pow a
      have hu_mod' : uv.1 ≡ ((n / p ^ a) % p) * p ^ a [MOD (p - 1)] := by
        calc
          uv.1 ≡ (n / p ^ a) % p [MOD (p - 1)] := hu_mod
          _ = ((n / p ^ a) % p) * 1 := (mul_one _).symm
          _ ≡ ((n / p ^ a) % p) * p ^ a [MOD (p - 1)] :=
              (Nat.ModEq.refl _).mul hpow_one.symm
      rw [← huv_eq, Finset.sum_insert has]
      exact hu_mod'.add hv_mod
  simpa [sum_digits_mul_pow_eq hp n] using hprod (Finset.range (n + 1)) m hm

/-- The `n`-th modified Mahler continuous function `C(ℤ_[p], ℤ_[p])`. -/
noncomputable def modifiedMahlerMap (p : ℕ) [Fact p.Prime] (n : ℕ) : C(ℤ_[p], ℤ_[p]) :=
  ∏ i ∈ Finset.range (n + 1), fermatIterMap p i ^ ((n / p ^ i) % p)

@[simp]
theorem modifiedMahlerMap_zero (p : ℕ) [Fact p.Prime] : modifiedMahlerMap p 0 = 1 := by
  ext x
  simp [modifiedMahlerMap]

private lemma coe_mul_zp (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    ((a * b : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) * (b : ℚ_[p]) :=
  PadicInt.coe_mul a b

private lemma coe_pow_zp (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (d : ℕ) :
    ((a ^ d : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) ^ d :=
  PadicInt.coe_pow a d

/-- In `ℚ_[p]`, `modifiedMahlerMap p n x` agrees with
`aeval (x : ℚ_[p]) (modifiedMahlerPoly p n)`. -/
theorem coe_modifiedMahlerMap_eq_aeval (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    ((modifiedMahlerMap p n x : ℤ_[p]) : ℚ_[p]) = aeval (x : ℚ_[p]) (modifiedMahlerPoly p n) := by
  unfold modifiedMahlerMap modifiedMahlerPoly
  have hprod : ∀ s : Finset ℕ,
      (((∏ i ∈ s, fermatIterMap p i ^ ((n / p ^ i) % p) : C(ℤ_[p], ℤ_[p])) x : ℤ_[p]) : ℚ_[p]) =
        aeval (x : ℚ_[p]) (∏ i ∈ s, fermatIterPoly p i ^ ((n / p ^ i) % p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, ContinuousMap.mul_apply, map_mul,
        coe_mul_zp, ih, ContinuousMap.pow_apply, coe_pow_zp, coe_fermatIterMap_eq_aeval, map_pow]
  exact hprod (Finset.range (n + 1))

/-! ### 4. Shifted base-`p` digit-exceedance count `D(m, n)` -/

/-- Number of base-`p` positions `i ≥ 0` where `(m / p^i) % p < (n / p^(i + 1)) % p`. -/
def shiftedDigitExceed (p m n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)).card

@[simp]
theorem shiftedDigitExceed_zero_right (p m : ℕ) : shiftedDigitExceed p m 0 = 0 := by
  simp [shiftedDigitExceed]

/-- When `n < p` (for `p ≥ 2`), all shifted digits `(n / p^(i + 1)) % p` vanish, so
`shiftedDigitExceed p m n = 0`. -/
theorem shiftedDigitExceed_of_lt {p m n : ℕ} (hp : 2 ≤ p) (hn : n < p) :
    shiftedDigitExceed p m n = 0 := by
  unfold shiftedDigitExceed
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hlt : n < p ^ (i + 1) := by
    calc
      n < p ^ 1 := by simpa using hn
      _ ≤ p ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  simp [Nat.div_eq_of_lt hlt]

private lemma exists_max_pow_dvd {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ s q : ℕ, k = p ^ s * q ∧ 1 ≤ q ∧ q % p ≠ 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hmod : k % p = 0
    · have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨k', rfl⟩
      have hk'_pos : 1 ≤ k' := by
        rcases k' with _ | k'
        · simp at hk
        · omega
      have hk'_lt : k' < p * k' := by nlinarith
      obtain ⟨s, q, hsq, hq1, hqp⟩ := ih k' hk'_lt hk'_pos
      refine ⟨s + 1, q, ?_, hq1, hqp⟩
      rw [hsq, pow_succ']
      ring
    · exact ⟨0, k, by simp, hk, hmod⟩

/-- One-step carry inequality `D(m, n) ≤ D(m + 1, n) + 1` for `p ≥ 2`. -/
theorem shiftedDigitExceed_le_succ_add_one {p : ℕ} (hp : 2 ≤ p) (m n : ℕ) :
    shiftedDigitExceed p m n ≤ shiftedDigitExceed p (m + 1) n + 1 := by
  unfold shiftedDigitExceed
  obtain ⟨s, q, hsq, hq1, hqp⟩ := exists_max_pow_dvd hp (m + 1) (by omega)
  set F_m := (Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)
  set F_succ := (Finset.range (n + 1)).filter
    (fun i ↦ ((m + 1) / p ^ i) % p < (n / p ^ (i + 1)) % p)
  have hsub : F_m ⊆ insert s F_succ := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨hi_range, hi_lt⟩
    rcases lt_trichotomy i s with his | rfl | hsi
    · exfalso
      set r := s - i - 1
      have hs_split : s = (i + 1) + r := by omega
      have hp1 : 1 ≤ p := by omega
      have hps1 : 1 ≤ p ^ r * q :=
        Nat.mul_pos (Nat.one_le_pow r p hp1) hq1
      have hpi1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp1
      have hm_eq : m = p ^ i * (p * (p ^ r * q - 1) + (p - 1)) + (p ^ i - 1) := by
        have h1 : p ^ s * q = p ^ i * p * (p ^ r * q) := by
          rw [hs_split, pow_add, pow_succ]
          ring
        zify [hp1, hps1, hpi1] at h1 hsq ⊢
        linarith
      have hrem_lt : p ^ i - 1 < p ^ i := Nat.sub_lt hpi1 zero_lt_one
      have hdiv_i : m / p ^ i = p * (p ^ r * q - 1) + (p - 1) := by
        rw [hm_eq, Nat.mul_add_div hpi1, Nat.div_eq_of_lt hrem_lt, add_zero]
      have hmod_i : (m / p ^ i) % p = p - 1 := by
        have hcomm : p * (p ^ r * q - 1) + (p - 1) =
            (p - 1) + (p ^ r * q - 1) * p := by ring
        rw [hdiv_i, hcomm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hrhs_lt : (n / p ^ (i + 1)) % p < p := Nat.mod_lt _ (by omega)
      omega
    · exact Finset.mem_insert_self i F_succ
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨hi_range, ?_⟩
      have hi_split : i = s + (i - s) := by omega
      have hdiv_succ : (m + 1) / p ^ i = q / p ^ (i - s) := by
        have hpi_eq : p ^ i = p ^ s * p ^ (i - s) := by rw [← pow_add, ← hi_split]
        rw [hsq, hpi_eq, Nat.mul_div_mul_left _ _ (pow_pos (by omega) s)]
      have hq_not_dvd : ¬ (p ^ (i - s) ∣ q) := by
        intro hdvd
        have hp_dvd_pow : p ∣ p ^ (i - s) := dvd_pow_self p (by omega)
        exact hqp (Nat.mod_eq_zero_of_dvd (dvd_trans hp_dvd_pow hdvd))
      have hq_rem_pos : 1 ≤ q % p ^ (i - s) := by
        rcases Nat.eq_zero_or_pos (q % p ^ (i - s)) with h0 | hpos
        · exact False.elim (hq_not_dvd (Nat.dvd_of_mod_eq_zero h0))
        · exact hpos
      have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
      have hm_eq : m = p ^ i * (q / p ^ (i - s)) +
          (p ^ s * (q % p ^ (i - s) - 1) + (p ^ s - 1)) := by
        have hq_div := (Nat.div_add_mod q (p ^ (i - s))).symm
        have h1 : p ^ s * q = p ^ i * (q / p ^ (i - s)) + p ^ s * (q % p ^ (i - s)) := by
          calc
            p ^ s * q = p ^ s * (p ^ (i - s) * (q / p ^ (i - s)) + q % p ^ (i - s)) := by
              rw [← hq_div]
            _ = (p ^ s * p ^ (i - s)) * (q / p ^ (i - s)) + p ^ s * (q % p ^ (i - s)) := by ring
            _ = p ^ i * (q / p ^ (i - s)) + p ^ s * (q % p ^ (i - s)) := by
              rw [← pow_add, ← hi_split]
        zify [hq_rem_pos, hps_pos] at h1 hsq ⊢
        linarith
      have htail_lt : p ^ s * (q % p ^ (i - s) - 1) + (p ^ s - 1) < p ^ i := by
        have hmod_lt : q % p ^ (i - s) < p ^ (i - s) :=
          Nat.mod_lt q (pow_pos (by omega) (i - s))
        have hle : q % p ^ (i - s) - 1 + 1 ≤ p ^ (i - s) := by
          rw [Nat.sub_add_cancel hq_rem_pos]
          exact le_of_lt hmod_lt
        have hstrict : p ^ s * (q % p ^ (i - s) - 1) + (p ^ s - 1) <
            p ^ s * (q % p ^ (i - s) - 1 + 1) := by
          zify [hps_pos]
          linarith
        calc
          p ^ s * (q % p ^ (i - s) - 1) + (p ^ s - 1)
            < p ^ s * (q % p ^ (i - s) - 1 + 1) := hstrict
          _ ≤ p ^ s * p ^ (i - s) := Nat.mul_le_mul_left (p ^ s) hle
          _ = p ^ i := by rw [← pow_add, ← hi_split]
      have hpi_pos : 0 < p ^ i := pow_pos (by omega) i
      have hdiv_m : m / p ^ i = q / p ^ (i - s) := by
        rw [hm_eq, Nat.mul_add_div hpi_pos, Nat.div_eq_of_lt htail_lt, add_zero]
      rwa [hdiv_succ, ← hdiv_m]
  calc
    F_m.card ≤ (insert s F_succ).card := Finset.card_le_card hsub
    _ ≤ F_succ.card + 1 := Finset.card_insert_le s F_succ

/-- Monotonicity of `shiftedDigitExceed p m n + m` in `m` (`m ≤ ℓ`) for `p ≥ 2`. -/
theorem shiftedDigitExceed_add_mono {p m ℓ : ℕ} (hp : 2 ≤ p) (hmℓ : m ≤ ℓ) (n : ℕ) :
    shiftedDigitExceed p m n + m ≤ shiftedDigitExceed p ℓ n + ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmℓ
  induction d with
  | zero => simp
  | succ d ih =>
    change shiftedDigitExceed p m n + m ≤ shiftedDigitExceed p (m + d + 1) n + (m + (d + 1))
    have hstep := shiftedDigitExceed_le_succ_add_one hp (m + d) n
    omega

end PadicInt
