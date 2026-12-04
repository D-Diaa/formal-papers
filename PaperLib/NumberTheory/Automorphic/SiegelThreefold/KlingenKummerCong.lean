/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicMeas
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Kummer–Carlitz Congruences for Generalized Bernoulli Numbers

Textbook formalization of the Carlitz–von Staudt–Clausen $\ell$-integrality criteria and
Kummer–Carlitz congruences for ordinary and generalized Bernoulli numbers under standard axioms:

1. **Twisted Bernoulli Measures $\mu_\chi$**: bounded, norm-compatible masses on $\mathbb{Z}_\ell$
   for nontrivial $\chi \bmod M$ ($\gcd(M, \ell) = 1$) with Riemann-sum convergence to
   $B_{k, \chi} / k$ and $(1 - \chi(\ell) \ell^{k - 1}) B_{k, \chi} / k$.
2. **Carlitz–von Staudt–Clausen $\ell$-Integrality & Exact Pole**: $\|B_{k, \chi} / k\| \le 1$
   for nontrivial $\chi \bmod M$ ($\gcd(M, \ell) = 1$), $\|(B_k / k : \mathbb{Q}_\ell)\| \le 1$
   when $(\ell - 1) \nmid k$, and $(\ell - 1) \mid k \iff v_\ell(B_k) = -1$ for even $k \ge 2$.
3. **Kummer–Carlitz Congruences**: $\|(1 - \chi(\ell) \ell^{k - 1}) B_{k, \chi} / k -
   (1 - \chi(\ell) \ell^{k' - 1}) B_{k', \chi} / k'\| \le \ell^{-(r + 1)}$ whenever
   $k \equiv k' \pmod{(\ell - 1)\ell^r}$ and $(\ell - 1) \nmid k$ (or $\chi \neq 1$).
4. **Ground Realizations & Sharpness Suite**: $\ell \in \{11, 19, 37, 691\}$,
   $k \in \{2, 4, 6, 12\}$, $\chi_{-3}, \chi_5$, and sharpness checks.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 5 and 12.
* L. Carlitz, *Arithmetic properties of generalized Bernoulli numbers*, J. Reine Angew. Math.
  **202** (1959), 174–182.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped AbstractMeasure BigOperators Polynomial

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Unregularized Twisted Bernoulli Measure $\mu_\chi$ and Riemann Sums -/

section TwistedMeasure

private lemma kc_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private lemma kc_ultra_norm_sub_le_max {α : Type*} [SeminormedAddCommGroup α]
    [IsUltrametricDist α] (x y : α) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma kc_ultra_norm_sum_le {ι α : Type*} [SeminormedAddCommGroup α]
    [IsUltrametricDist α] (s : Finset ι) (f : ι → α) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma kc_norm_ratCast_eq {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (q : ℚ) :
    ‖(algebraMap ℚ K q)‖ = ‖(q : ℚ_[ℓ])‖ := by
  have hcomp : algebraMap ℚ K q = algebraMap ℚ_[ℓ] K (q : ℚ_[ℓ]) := by
    have h := RingHom.congr_fun
      (Subsingleton.elim (algebraMap ℚ K) ((algebraMap ℚ_[ℓ] K).comp (algebraMap ℚ ℚ_[ℓ]))) q
    simp [eq_ratCast] at h ⊢
  rw [hcomp, norm_algebraMap']

private lemma kc_norm_intCast_le_one {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (z : ℤ) : ‖(z : K)‖ ≤ 1 := by
  rw [show (z : K) = algebraMap ℚ K (z : ℚ) by simp, kc_norm_ratCast_eq (ℓ := ℓ), Rat.cast_intCast]
  exact Padic.norm_int_le_one z

private lemma kc_norm_natCast_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] {n : ℕ} (hn : Nat.Coprime n ℓ) : ‖(n : K)‖ = 1 := by
  rw [show (n : K) = algebraMap ℚ K (n : ℚ) by simp, kc_norm_ratCast_eq (ℓ := ℓ),
    Rat.cast_natCast, Padic.norm_natCast_eq_one_iff]
  exact hn.symm

private lemma kc_norm_prime_pow {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (n : ℕ) :
    ‖((ℓ ^ n : ℕ) : K)‖ = ((ℓ : ℝ)⁻¹) ^ n := by
  rw [show ((ℓ ^ n : ℕ) : K) = algebraMap ℚ K ((ℓ ^ n : ℕ) : ℚ) by simp,
    kc_norm_ratCast_eq (ℓ := ℓ), Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p]

private lemma kc_norm_dirichletChar_le_one {M : ℕ} [NeZero M] {K : Type*} [NormedField K]
    (χ : DirichletCharacter K M) (a : ZMod M) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : ‖χ (u : ZMod M)‖ ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one, norm_one]
    by_contra hgt
    linarith [one_lt_pow₀ (lt_of_not_ge hgt) (Nat.ne_of_gt (Fintype.card_pos (α := (ZMod M)ˣ)))]
  · rw [χ.map_nonunit hu, norm_zero]; norm_num

private lemma kc_padic_norm_eq_zpow {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ} (hq : q ≠ 0) :
    ‖(q : ℚ_[ℓ])‖ = (ℓ : ℝ) ^ (-padicValRat ℓ q) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast]

private lemma kc_padic_norm_le_one_iff_val_nonneg {ℓ : ℕ} [Fact ℓ.Prime] (q : ℚ) :
    ‖(q : ℚ_[ℓ])‖ ≤ 1 ↔ 0 ≤ padicValRat ℓ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [kc_padic_norm_eq_zpow hq, ← zpow_zero (ℓ : ℝ),
      zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt : (1 : ℝ) < ℓ)]
    omega

private lemma kc_padic_norm_eq_prime_iff {ℓ : ℕ} [Fact ℓ.Prime] (q : ℚ) :
    ‖(q : ℚ_[ℓ])‖ = (ℓ : ℝ) ↔ padicValRat ℓ q = -1 := by
  have hℓ : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · have hq : q ≠ 0 := fun h0 ↦ by rw [h0, Rat.cast_zero, norm_zero] at h; linarith
    have heq := (zpow_right_strictMono₀ hℓ).injective
      (by rw [← kc_padic_norm_eq_zpow hq, h, zpow_one] :
        (ℓ : ℝ) ^ (-padicValRat ℓ q) = (ℓ : ℝ) ^ (1 : ℤ)); omega
  · have hq : q ≠ 0 := fun h0 ↦ by rw [h0, padicValRat.zero] at hv; omega
    rw [kc_padic_norm_eq_zpow hq, hv]; simp

/-- The $\ell$-adic Euler factor $1 - \chi(\ell) \ell^{k - 1}$ attached to a Dirichlet character
$\chi \bmod M$, prime $\ell$, and weight $k \ge 1$. -/
@[expose] def kummerCongEulerFactor {M : ℕ} {K : Type*} [CommRing K]
    (χ : DirichletCharacter K M) (ℓ k : ℕ) : K :=
  1 - χ (ℓ : ZMod M) * (ℓ : K) ^ (k - 1)

/-- Explicit characterization of the Euler factor `kummerCongEulerFactor`. -/
theorem kummerCong_eulerFactor_apply {M : ℕ} {K : Type*} [CommRing K]
    (χ : DirichletCharacter K M) (ℓ k : ℕ) :
    kummerCongEulerFactor χ ℓ k = 1 - χ (ℓ : ZMod M) * (ℓ : K) ^ (k - 1) := rfl

/-- At modulus $1$, the trivial character has Euler factor $1 - \ell^{k - 1}$. -/
@[simp]
theorem kummerCong_eulerFactor_modOne {K : Type*} [CommRing K]
    (χ : DirichletCharacter K 1) (ℓ k : ℕ) :
    kummerCongEulerFactor χ ℓ k = 1 - (ℓ : K) ^ (k - 1) := by
  rw [kummerCongEulerFactor, χ.level_one, Subsingleton.elim (ℓ : ZMod 1) 1, map_one, one_mul]

/-- The unregularized twisted Bernoulli distribution mass
$\mu_\chi(a + \ell^n \mathbb{Z}_\ell) = \frac{1}{M} \sum_{r = 0}^{M - 1} r \chi(a + r \ell^n)$
for a Dirichlet character $\chi \bmod M$ and clopen ball $a + \ell^n \mathbb{Z}_\ell$. -/
@[expose] def kummerCongTwistedMass {ℓ M : ℕ} {K : Type*} [Field K]
    (χ : DirichletCharacter K M) (n : ℕ) (a : ZMod (ℓ ^ n)) : K :=
  (M : K)⁻¹ * ∑ r ∈ Finset.range M, (r : K) * χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M)

private lemma sum_shift_char_eq_zero {ℓ M : ℕ} [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [Field K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1)
    (n : ℕ) (a : ZMod (ℓ ^ n)) :
    ∑ r ∈ Finset.range M, χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) = 0 := by
  have hunit : ((ℓ ^ n : ℕ) : ZMod M) * ((ℓ ^ n : ℕ) : ZMod M)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (ℓ ^ n) M).mpr (hM.symm.pow_left n))
  let e : ZMod M ≃ ZMod M :=
    ⟨fun x ↦ (a.val : ZMod M) + x * ((ℓ ^ n : ℕ) : ZMod M),
      fun y ↦ (y - (a.val : ZMod M)) * ((ℓ ^ n : ℕ) : ZMod M)⁻¹,
      fun x ↦ by dsimp only; rw [add_sub_cancel_left, mul_assoc, hunit, mul_one],
      fun y ↦ by
        dsimp only; rw [mul_assoc, mul_comm _ ((ℓ ^ n : ℕ) : ZMod M), hunit, mul_one,
          add_sub_cancel]⟩
  have hbij : ∑ r ∈ Finset.range M, χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) =
      ∑ x : ZMod M, χ (e x) :=
    Finset.sum_bij (fun r _ ↦ (r : ZMod M)) (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at hv)
      (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
      (fun r _ ↦ by simp only [e, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_mul])
  rw [hbij, Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- **Exact $B_1$-Sum Formula for $\mu_\chi$**: for any nontrivial $\chi \bmod M$ with
$\gcd(M, \ell) = 1$, the constant and $a / (M \ell^n)$ terms cancel identically, giving
$\mu_\chi(a + \ell^n \mathbb{Z}_\ell) =
\sum_{r = 0}^{M - 1} \chi(a + r \ell^n) B_1\!\left(\frac{a + r \ell^n}{M \ell^n}\right)$. -/
theorem kummerCong_twistedMass_eq_bernoulliOne_sum {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [Field K] [CharZero K]
    {χ : DirichletCharacter K M} (hχ : χ ≠ 1) (n : ℕ) (a : ZMod (ℓ ^ n)) :
    kummerCongTwistedMass χ n a =
      ∑ r ∈ Finset.range M,
        χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) *
          algebraMap ℚ K ((Polynomial.bernoulli 1).eval
            (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) := by
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hsplit : ∀ r : ℕ,
      (Polynomial.bernoulli 1).eval
          (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ)) =
        (r : ℚ) / (M : ℚ) + ((a.val : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ) - 1 / 2) := fun r ↦ by
    simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    push_cast; field_simp [hMQ, hℓQ]; ring
  simp_rw [hsplit, map_add (algebraMap ℚ K), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_shift_char_eq_zero hM hχ n a, zero_mul, add_zero]
  rw [kummerCongTwistedMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_div₀ (algebraMap ℚ K), map_natCast (algebraMap ℚ K), map_natCast (algebraMap ℚ K),
    div_eq_mul_inv]; ring

/-- At level $n = 0$, the twisted measure mass recovers $B_{1, \chi}$. -/
@[simp]
theorem kummerCong_twistedMass_zero_level {ℓ M : ℕ} [NeZero M] {K : Type*} [Field K]
    [CharZero K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1) :
    kummerCongTwistedMass (ℓ := ℓ) χ 0 (0 : ZMod (ℓ ^ 0)) = χ.generalizedBernoulli 1 := by
  have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [kummerCongTwistedMass, inv_mul_eq_iff_eq_mul₀ hM0,
    DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hχ]
  have hv0 : (0 : ZMod (ℓ ^ 0)).val = 0 := rfl
  rw [hv0, pow_zero]
  refine Finset.sum_bij (fun r _ ↦ (r : ZMod M)) (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at hv)
    (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
    (fun r hr ↦ by
      simp only [zero_add, mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr), mul_comm])

/-- **$\ell$-Adic Boundedness of $\mu_\chi$**: whenever $\gcd(M, \ell) = 1$, every ball mass
$\mu_\chi(a + \ell^n \mathbb{Z}_\ell)$ lies in the closed unit ball of $K$. -/
theorem kummerCong_twistedMass_norm_le_one {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] (χ : DirichletCharacter K M) (n : ℕ) (a : ZMod (ℓ ^ n)) :
    ‖kummerCongTwistedMass χ n a‖ ≤ 1 := by
  rw [kummerCongTwistedMass, norm_mul, norm_inv, kc_norm_natCast_eq_one hM, inv_one, one_mul]
  refine kc_ultra_norm_sum_le _ _ zero_le_one fun r _ ↦ ?_
  rw [norm_mul]
  exact kc_mul_le_one (by simpa using kc_norm_intCast_le_one (ℓ := ℓ) (K := K) (r : ℤ))
    (norm_nonneg _) (kc_norm_dirichletChar_le_one χ _)

private lemma sum_range_mul_reindex {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, f (i + j * m) =
      ∑ t ∈ Finset.range (m * n), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib, ih, Nat.mul_succ,
      Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [add_comm, mul_comm]

/-- **Norm-Compatibility of $\mu_\chi$**: for any nontrivial $\chi \bmod M$ with
$\gcd(M, \ell) = 1$, the masses $\mu_\chi$ satisfy
$\sum_{j = 0}^{\ell - 1} \mu_\chi(a + j \ell^n + \ell^{n + 1} \mathbb{Z}_\ell) =
\mu_\chi(a + \ell^n \mathbb{Z}_\ell)$. -/
theorem kummerCong_twistedMass_isNormCompat {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [Field K] [CharZero K]
    {χ : DirichletCharacter K M} (hχ : χ ≠ 1) :
    padicMeasIsNormCompat ℓ (kummerCongTwistedMass χ) := by
  intro n a
  have hℓ : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hlt : ∀ j ∈ Finset.range ℓ, a.val + j * ℓ ^ n < ℓ ^ (n + 1) := fun j hj ↦ by
    calc a.val + j * ℓ ^ n < ℓ ^ n + j * ℓ ^ n := Nat.add_lt_add_right (ZMod.val_lt a) _
      _ = (j + 1) * ℓ ^ n := by ring
      _ ≤ ℓ * ℓ ^ n := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
      _ = ℓ ^ (n + 1) := by rw [pow_succ']
  simp_rw [kummerCong_twistedMass_eq_bernoulliOne_sum hM hχ]
  rw [show ∑ j ∈ Finset.range ℓ, ∑ r ∈ Finset.range M,
        χ ((((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))).val + r * ℓ ^ (n + 1) : ℕ) : ZMod M) *
          algebraMap ℚ K ((Polynomial.bernoulli 1).eval
            (((((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))).val + r * ℓ ^ (n + 1) : ℕ) : ℚ) /
              ((M * ℓ ^ (n + 1) : ℕ) : ℚ))) =
      ∑ t ∈ Finset.range (ℓ * M), χ ((a.val + t * ℓ ^ n : ℕ) : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli 1).eval
          (((a.val + t * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ (n + 1) : ℕ) : ℚ))) by
    rw [← sum_range_mul_reindex ℓ M]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ZMod.val_natCast_of_lt (hlt j hj),
      show a.val + j * ℓ ^ n + r * ℓ ^ (n + 1) = a.val + (j + r * ℓ) * ℓ ^ n by
        rw [pow_succ']; ring], mul_comm ℓ M, ← sum_range_mul_reindex M ℓ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hper : ∀ j : ℕ, χ ((a.val + (r + j * M) * ℓ ^ n : ℕ) : ZMod M) =
      χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) := fun j ↦ by
    congr 1; push_cast; rw [ZMod.natCast_self]; ring
  simp_rw [hper, ← Finset.mul_sum, ← map_sum (algebraMap ℚ K)]; congr 2
  have hraabe := padicMeas_bernoulliRaabe_rat hℓ 1
    (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))
  rw [pow_one] at hraabe; rw [← mul_left_cancel₀ hℓQ hraabe]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; push_cast; rw [pow_succ']; field_simp [hℓQ, hMQ]; ring

/-- **Level-Lifting Identity for Generalized Bernoulli Numbers**: for every nontrivial
$\chi \bmod M$ with $\gcd(M, \ell) = 1$, $k \ge 1$, and $n \ge 0$,
$B_{k, \chi} = \sum_{a \in \mathbb{Z}/\ell^n\mathbb{Z}} \sum_{r = 0}^{M - 1}
(M \ell^n)^{k - 1} \chi(a + r \ell^n) B_k\!\left(\frac{a + r \ell^n}{M \ell^n}\right)$. -/
theorem kummerCong_level_sum_generalizedBernoulli {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    {K : Type*} [Field K] [CharZero K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ a : ZMod (ℓ ^ n), ∑ r ∈ Finset.range M,
        ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) * χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) *
          algebraMap ℚ K ((Polynomial.bernoulli k).eval
            (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) =
      χ.generalizedBernoulli k := by
  have hℓn_ne : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hℓnQ : ((ℓ ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓn_ne
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let _ : NeZero (ℓ ^ n) := ⟨hℓn_ne⟩
  rw [show ∑ a : ZMod (ℓ ^ n), ∑ r ∈ Finset.range M, ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) *
        χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) * algebraMap ℚ K ((Polynomial.bernoulli k).eval
          (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) =
      ∑ t ∈ Finset.range (M * ℓ ^ n), ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) * χ (t : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli k).eval ((t : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) by
    rw [mul_comm M (ℓ ^ n), ← sum_range_mul_reindex (ℓ ^ n) M]
    exact Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
      (fun _ _ _ _ h ↦ ZMod.val_injective (ℓ ^ n) h)
      (fun j hj ↦ ⟨(j : ZMod (ℓ ^ n)), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩) (fun _ _ ↦ rfl),
    ← sum_range_mul_reindex M (ℓ ^ n),
    show χ.generalizedBernoulli k = ∑ r ∈ Finset.range M, (M : K) ^ (k - 1) * χ (r : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli k).eval ((r : ℚ) / (M : ℚ))) by
      have hM1 : M ≠ 1 := fun h1 ↦ hχ (χ.level_one' h1)
      rw [DirichletCharacter.generalizedBernoulli_def,
        show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast, map_pow, map_natCast,
        Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
        (fun _ _ _ _ h ↦ ZMod.val_injective M h)
        (fun r hr ↦ ⟨(r : ZMod M), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩) fun a _ ↦ ?_
      by_cases ha : a = 0
      · subst ha; simp [χ.map_zero' hM1]
      · simp only [ha, ↓reduceIte, ZMod.natCast_zmod_val, mul_assoc]]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hper : ∀ j : ℕ, χ ((r + j * M : ℕ) : ZMod M) = χ (r : ZMod M) := fun j ↦ by
    congr 1; push_cast; rw [ZMod.natCast_self]; ring
  simp_rw [hper, ← Finset.mul_sum, ← map_sum (algebraMap ℚ K)]
  rw [show ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) =
      (M : K) ^ (k - 1) * algebraMap ℚ K (((ℓ ^ n : ℕ) : ℚ) ^ (k - 1)) by
      rw [Nat.cast_mul, mul_pow, map_pow, map_natCast],
    show (M : K) ^ (k - 1) * algebraMap ℚ K (((ℓ ^ n : ℕ) : ℚ) ^ (k - 1)) *
      χ (r : ZMod M) * algebraMap ℚ K (∑ j ∈ Finset.range (ℓ ^ n),
        (Polynomial.bernoulli k).eval (((r + j * M : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) =
      (M : K) ^ (k - 1) * χ (r : ZMod M) * algebraMap ℚ K (((ℓ ^ n : ℕ) : ℚ) ^ (k - 1) *
        ∑ j ∈ Finset.range (ℓ ^ n),
          (Polynomial.bernoulli k).eval (((r + j * M : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) by
    rw [map_mul (algebraMap ℚ K)]; ring]
  congr 2
  have hraabe := padicMeas_bernoulliRaabe_rat hℓn_ne k ((r : ℚ) / (M : ℚ))
  rw [show ((ℓ ^ n : ℕ) : ℚ) ^ k = ((ℓ ^ n : ℕ) : ℚ) * ((ℓ ^ n : ℕ) : ℚ) ^ (k - 1) by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one], mul_assoc] at hraabe
  rw [← mul_left_cancel₀ hℓnQ hraabe]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; field_simp [hMQ, hℓnQ]

/-- **Sieved Level-Lifting Identity**: summing only over unit residue classes
$a \in (\mathbb{Z}/\ell^{n + 1}\mathbb{Z})^\times$ inserts the Euler factor
$1 - \chi(\ell) \ell^{k - 1}$. -/
theorem kummerCong_sieved_level_sum_generalizedBernoulli {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    {K : Type*} [Field K] [CharZero K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ a.val),
        ∑ r ∈ Finset.range M,
          ((M * ℓ ^ (n + 1) : ℕ) : K) ^ (k - 1) *
            χ ((a.val + r * ℓ ^ (n + 1) : ℕ) : ZMod M) *
            algebraMap ℚ K ((Polynomial.bernoulli k).eval
              (((a.val + r * ℓ ^ (n + 1) : ℕ) : ℚ) / ((M * ℓ ^ (n + 1) : ℕ) : ℚ))) =
      kummerCongEulerFactor χ ℓ k * χ.generalizedBernoulli k := by
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  let F : ZMod (ℓ ^ (n + 1)) → K := fun a ↦
    ∑ r ∈ Finset.range M, ((M * ℓ ^ (n + 1) : ℕ) : K) ^ (k - 1) *
      χ ((a.val + r * ℓ ^ (n + 1) : ℕ) : ZMod M) *
      algebraMap ℚ K ((Polynomial.bernoulli k).eval
        (((a.val + r * ℓ ^ (n + 1) : ℕ) : ℚ) / ((M * ℓ ^ (n + 1) : ℕ) : ℚ)))
  change ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ a.val), F a = _
  have hsplit : ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ a.val), F a +
      ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ℓ ∣ a.val), F a =
      ∑ a : ZMod (ℓ ^ (n + 1)), F a := by
    rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ ℓ ∣ a.val) F
  have htot : ∑ a : ZMod (ℓ ^ (n + 1)), F a = χ.generalizedBernoulli k :=
    kummerCong_level_sum_generalizedBernoulli hχ hk (n + 1)
  have hlt_mul : ∀ b : ZMod (ℓ ^ n), ℓ * b.val < ℓ ^ (n + 1) := fun b ↦ by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hℓ_pos
  have hdvd_sum :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ℓ ∣ a.val), F a =
        χ (ℓ : ZMod M) * (ℓ : K) ^ (k - 1) * χ.generalizedBernoulli k := by
    have hbij : ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ℓ ∣ a.val), F a =
        ∑ b : ZMod (ℓ ^ n), F ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) :=
      (Finset.sum_bij (fun b _ ↦ ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))))
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [ZMod.val_natCast_of_lt (hlt_mul b)]; exact dvd_mul_right ℓ b.val⟩)
        (fun b₁ _ b₂ _ h ↦ by
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (hlt_mul b₁), ZMod.val_natCast_of_lt (hlt_mul b₂)] at hv
          exact ZMod.val_injective (ℓ ^ n) (Nat.eq_of_mul_eq_mul_left hℓ_pos hv))
        (fun a ha ↦ by
          obtain ⟨q, hq⟩ := (Finset.mem_filter.mp ha).2
          have hqlt : q < ℓ ^ n := by
            have ha_lt := ZMod.val_lt a; rw [hq, pow_succ'] at ha_lt
            exact Nat.lt_of_mul_lt_mul_left ha_lt
          exact ⟨(q : ZMod (ℓ ^ n)), Finset.mem_univ _,
            by rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, ← kummerCong_level_sum_generalizedBernoulli (ℓ := ℓ) hχ hk n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ZMod.val_natCast_of_lt (hlt_mul b)]
    have harg : ℓ * b.val + r * ℓ ^ (n + 1) = ℓ * (b.val + r * ℓ ^ n) := by rw [pow_succ']; ring
    have hfrac : (((ℓ * b.val + r * ℓ ^ (n + 1) : ℕ) : ℚ) / ((M * ℓ ^ (n + 1) : ℕ) : ℚ)) =
        (((b.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ)) := by
      rw [harg]; push_cast; rw [pow_succ']; field_simp [hℓQ]
    rw [hfrac, harg, Nat.cast_mul ℓ (b.val + r * ℓ ^ n), map_mul χ,
      show ((M * ℓ ^ (n + 1) : ℕ) : K) ^ (k - 1) =
        (ℓ : K) ^ (k - 1) * ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) by
      rw [pow_succ', mul_left_comm M ℓ, Nat.cast_mul, mul_pow]]; ring
  rw [kummerCongEulerFactor, sub_mul, one_mul, ← hdvd_sum, ← htot]
  exact eq_sub_of_add_eq hsplit

private lemma kc_bernoulli_eval_div_expand {N : ℕ} (hNQ : (N : ℚ) ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (t : ℚ) :
    (N : ℚ) ^ (k - 1) * (Polynomial.bernoulli k).eval (t / (N : ℚ)) =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℚ) * _root_.bernoulli j *
        t ^ (k - j) * (N : ℚ) ^ ((j : ℤ) - 1) := by
  rw [Polynomial.bernoulli_def]
  change (N : ℚ) ^ (k - 1) * Polynomial.evalRingHom (t / (N : ℚ)) (∑ _ ∈ _, _) = _
  rw [map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - 1 - j = k - j by omega, Polynomial.coe_evalRingHom,
    Polynomial.eval_monomial, show k - (k - j) = j by omega, Nat.choose_symm hjle, div_pow,
    ← show (N : ℚ) ^ (k - 1) / (N : ℚ) ^ (k - j) = (N : ℚ) ^ ((j : ℤ) - 1) by
      rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hNQ]
      congr 1; omega]; ring

private lemma twisted_term_taylor_bound {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (a : ZMod (ℓ ^ n)) :
    ‖(∑ r ∈ Finset.range M, ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) *
          χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) *
          algebraMap ℚ K ((Polynomial.bernoulli k).eval
            (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ)))) -
        (k : K) * (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ n a‖ ≤
      ((ℓ : ℝ)⁻¹) ^ n * (∑ j ∈ Finset.range (k + 1), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ + 1) := by
  have hℓn_ne : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hMℓnQ : ((M * ℓ ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne M) hℓn_ne)
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  set C : ℝ := ∑ j ∈ Finset.range (k + 1), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ + 1
  have hC0 : 0 ≤ C := by positivity
  have h1C : (1 : ℝ) ≤ C := by
    linarith [Finset.sum_nonneg (s := Finset.range (k + 1))
      (fun j _ ↦ norm_nonneg (_root_.bernoulli j : ℚ_[ℓ]))]
  have hBjC : ∀ j ∈ Finset.range (k + 1), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ ≤ C := fun j hj ↦ by
    have hs := Finset.single_le_sum (f := fun i ↦ ‖(_root_.bernoulli i : ℚ_[ℓ])‖)
      (fun _ _ ↦ norm_nonneg _) hj; linarith
  have h01 : Finset.range (k + 1) =
      insert 0 (insert 1 ((Finset.range (k + 1)).filter (fun j ↦ 2 ≤ j))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
  have h0_k1 : Finset.range k = insert 0 ((Finset.range k).filter (fun i ↦ 1 ≤ i)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
  let P : ℕ → ℚ := fun r ↦ ((M * ℓ ^ n : ℕ) : ℚ) ^ (k - 1) *
    (Polynomial.bernoulli k).eval (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))
  let const0 : ℚ := (a.val : ℚ) ^ k / ((M * ℓ ^ n : ℕ) : ℚ) +
    (k : ℚ) * _root_.bernoulli 1 * (a.val : ℚ) ^ (k - 1)
  let R : ℕ → ℚ := fun r ↦
    (∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 2 ≤ i), ((k.choose i : ℕ) : ℚ) *
      (a.val : ℚ) ^ (k - i) * (r : ℚ) ^ i * ((ℓ : ℚ) ^ n) ^ (i - 2) / (M : ℚ)) +
    (k : ℚ) * _root_.bernoulli 1 * (∑ i ∈ (Finset.range k).filter (fun i ↦ 1 ≤ i),
      (((k - 1).choose i : ℕ) : ℚ) * (a.val : ℚ) ^ (k - 1 - i) * (r : ℚ) ^ i *
        ((ℓ : ℚ) ^ n) ^ (i - 1)) +
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ 2 ≤ j), ((k.choose j : ℕ) : ℚ) *
      _root_.bernoulli j * ((a.val + r * ℓ ^ n : ℕ) : ℚ) ^ (k - j) * (M : ℚ) ^ (j - 1) *
        ((ℓ : ℚ) ^ n) ^ (j - 2))
  have hP_eq : ∀ r : ℕ, P r = const0 + (k : ℚ) * (a.val : ℚ) ^ (k - 1) * (r : ℚ) / (M : ℚ) +
      ((ℓ : ℚ) ^ n) * R r := fun r ↦ by
    dsimp only [P]
    rw [kc_bernoulli_eval_div_expand hMℓnQ hk, h01,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, _root_.bernoulli_zero, one_mul, Nat.sub_zero,
      CharP.cast_eq_zero, zero_sub, zpow_neg_one, Nat.choose_one_right, sub_self, zpow_zero,
      mul_one]
    have hpow_k : ((a.val + r * ℓ ^ n : ℕ) : ℚ) ^ k = (a.val : ℚ) ^ k +
        (k : ℚ) * (a.val : ℚ) ^ (k - 1) * ((r : ℚ) * (ℓ : ℚ) ^ n) + ((ℓ : ℚ) ^ n) ^ 2 *
          ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 2 ≤ i), ((k.choose i : ℕ) : ℚ) *
            (a.val : ℚ) ^ (k - i) * (r : ℚ) ^ i * ((ℓ : ℚ) ^ n) ^ (i - 2) := by
      push_cast; conv_lhs =>
        rw [add_comm (a.val : ℚ), add_pow, h01, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
        Nat.choose_one_right, pow_one]
      rw [show ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 2 ≤ i),
            ((r : ℚ) * (ℓ : ℚ) ^ n) ^ i * (a.val : ℚ) ^ (k - i) * ((k.choose i : ℕ) : ℚ) =
          ((ℓ : ℚ) ^ n) ^ 2 * ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 2 ≤ i),
            ((k.choose i : ℕ) : ℚ) * (a.val : ℚ) ^ (k - i) * (r : ℚ) ^ i *
              ((ℓ : ℚ) ^ n) ^ (i - 2) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mul_pow, show ((ℓ : ℚ) ^ n) ^ i = ((ℓ : ℚ) ^ n) ^ 2 * ((ℓ : ℚ) ^ n) ^ (i - 2) by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hi).2]]; ring]; ring
    have hpow_k1 : ((a.val + r * ℓ ^ n : ℕ) : ℚ) ^ (k - 1) = (a.val : ℚ) ^ (k - 1) +
        (ℓ : ℚ) ^ n * ∑ i ∈ (Finset.range k).filter (fun i ↦ 1 ≤ i),
          (((k - 1).choose i : ℕ) : ℚ) * (a.val : ℚ) ^ (k - 1 - i) * (r : ℚ) ^ i *
            ((ℓ : ℚ) ^ n) ^ (i - 1) := by
      push_cast; conv_lhs =>
        rw [add_comm (a.val : ℚ), add_pow, show k - 1 + 1 = k by omega, h0_k1,
          Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one]
      rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_filter.mp hi).2
      rw [mul_pow, show ((ℓ : ℚ) ^ n) ^ i = (ℓ : ℚ) ^ n * ((ℓ : ℚ) ^ n) ^ (i - 1) by
        conv_lhs => rw [← Nat.add_sub_of_le hi1, pow_add, pow_one]]; ring
    have htail : ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ 2 ≤ j), ((k.choose j : ℕ) : ℚ) *
          _root_.bernoulli j * ((a.val + r * ℓ ^ n : ℕ) : ℚ) ^ (k - j) *
          ((M * ℓ ^ n : ℕ) : ℚ) ^ ((j : ℤ) - 1) =
        (ℓ : ℚ) ^ n * ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ 2 ≤ j), ((k.choose j : ℕ) : ℚ) *
          _root_.bernoulli j * ((a.val + r * ℓ ^ n : ℕ) : ℚ) ^ (k - j) * (M : ℚ) ^ (j - 1) *
          ((ℓ : ℚ) ^ n) ^ (j - 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      rw [show ((M * ℓ ^ n : ℕ) : ℚ) ^ ((j : ℤ) - 1) =
          (M : ℚ) ^ (j - 1) * ((ℓ : ℚ) ^ n * ((ℓ : ℚ) ^ n) ^ (j - 2)) by
        rw [show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast, Nat.cast_mul,
          Nat.cast_pow, mul_pow]
        congr 1; conv_lhs => rw [show j - 1 = 1 + (j - 2) by omega, pow_add, pow_one]]; ring
    rw [hpow_k, hpow_k1, htail]; simp only [const0, R, Nat.cast_mul, Nat.cast_pow,
      ← Finset.sum_div]; field_simp [hMQ, hℓQ]; ring
  have hR_norm : ∀ r : ℕ, ‖algebraMap ℚ K (R r)‖ ≤ C := fun r ↦ by
    rw [kc_norm_ratCast_eq (ℓ := ℓ)]; dsimp only [R]; push_cast
    have h1 : ‖∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 2 ≤ i),
        ((k.choose i : ℕ) : ℚ_[ℓ]) * (a.val : ℚ_[ℓ]) ^ (k - i) * (r : ℚ_[ℓ]) ^ i *
          ((ℓ : ℚ_[ℓ]) ^ n) ^ (i - 2) / (M : ℚ_[ℓ])‖ ≤ C :=
      kc_ultra_norm_sum_le _ _ hC0 fun i _ ↦ by
        rw [norm_div, (Padic.norm_natCast_eq_one_iff (p := ℓ) (n := M)).mpr hM.symm, div_one,
          show ((k.choose i : ℕ) : ℚ_[ℓ]) * (a.val : ℚ_[ℓ]) ^ (k - i) * (r : ℚ_[ℓ]) ^ i *
            ((ℓ : ℚ_[ℓ]) ^ n) ^ (i - 2) = (((k.choose i : ℤ) * (a.val : ℤ) ^ (k - i) *
              (r : ℤ) ^ i * ((ℓ : ℤ) ^ n) ^ (i - 2) : ℤ) : ℚ_[ℓ]) by push_cast; rfl]
        exact (Padic.norm_int_le_one _).trans h1C
    have h2 : ‖(k : ℚ_[ℓ]) * (_root_.bernoulli 1 : ℚ_[ℓ]) *
        ∑ i ∈ (Finset.range k).filter (fun i ↦ 1 ≤ i), (((k - 1).choose i : ℕ) : ℚ_[ℓ]) *
          (a.val : ℚ_[ℓ]) ^ (k - 1 - i) * (r : ℚ_[ℓ]) ^ i * ((ℓ : ℚ_[ℓ]) ^ n) ^ (i - 1)‖ ≤ C := by
      rw [show (k : ℚ_[ℓ]) * (_root_.bernoulli 1 : ℚ_[ℓ]) *
          ∑ i ∈ (Finset.range k).filter (fun i ↦ 1 ≤ i), (((k - 1).choose i : ℕ) : ℚ_[ℓ]) *
            (a.val : ℚ_[ℓ]) ^ (k - 1 - i) * (r : ℚ_[ℓ]) ^ i * ((ℓ : ℚ_[ℓ]) ^ n) ^ (i - 1) =
          (_root_.bernoulli 1 : ℚ_[ℓ]) * (((k : ℤ) * ∑ i ∈ (Finset.range k).filter (fun i ↦ 1 ≤ i),
            ((k - 1).choose i : ℤ) * (a.val : ℤ) ^ (k - 1 - i) * (r : ℤ) ^ i *
            ((ℓ : ℤ) ^ n) ^ (i - 1) : ℤ) : ℚ_[ℓ]) by push_cast; ring, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)).trans
        (hBjC 1 (Finset.mem_range.mpr (by omega)))
    have h3 : ‖∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ 2 ≤ j), ((k.choose j : ℕ) : ℚ_[ℓ]) *
        (_root_.bernoulli j : ℚ_[ℓ]) * ((a.val : ℚ_[ℓ]) + (r : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ n) ^ (k - j) *
        (M : ℚ_[ℓ]) ^ (j - 1) * ((ℓ : ℚ_[ℓ]) ^ n) ^ (j - 2)‖ ≤ C :=
      kc_ultra_norm_sum_le _ _ hC0 fun j hj ↦ by
        rw [show ((k.choose j : ℕ) : ℚ_[ℓ]) * (_root_.bernoulli j : ℚ_[ℓ]) *
            ((a.val : ℚ_[ℓ]) + (r : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ n) ^ (k - j) * (M : ℚ_[ℓ]) ^ (j - 1) *
            ((ℓ : ℚ_[ℓ]) ^ n) ^ (j - 2) = (_root_.bernoulli j : ℚ_[ℓ]) * (((k.choose j : ℤ) *
              ((a.val : ℤ) + (r : ℤ) * (ℓ : ℤ) ^ n) ^ (k - j) * (M : ℤ) ^ (j - 1) *
              ((ℓ : ℤ) ^ n) ^ (j - 2) : ℤ) : ℚ_[ℓ]) by push_cast; ring, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)).trans
          (hBjC j (Finset.mem_filter.mp hj).1)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)
  have hdiff :
      (∑ r ∈ Finset.range M, ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) *
          χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) * algebraMap ℚ K ((Polynomial.bernoulli k).eval
            (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ)))) -
        (k : K) * (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ n a =
      ((ℓ ^ n : ℕ) : K) *
        ∑ r ∈ Finset.range M, χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) * algebraMap ℚ K (R r) := by
    rw [show ∑ r ∈ Finset.range M, ((M * ℓ ^ n : ℕ) : K) ^ (k - 1) *
          χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) * algebraMap ℚ K ((Polynomial.bernoulli k).eval
            (((a.val + r * ℓ ^ n : ℕ) : ℚ) / ((M * ℓ ^ n : ℕ) : ℚ))) =
        ∑ r ∈ Finset.range M, χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) * algebraMap ℚ K (P r) by
      exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [P]; rw [map_mul (algebraMap ℚ K), map_pow (algebraMap ℚ K),
          map_natCast (algebraMap ℚ K)]; ring]
    simp_rw [hP_eq, map_add (algebraMap ℚ K), map_div₀ (algebraMap ℚ K), map_mul (algebraMap ℚ K),
      map_pow (algebraMap ℚ K), map_natCast (algebraMap ℚ K), mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_shift_char_eq_zero hM hχ n a, zero_mul, zero_add]
    rw [show ∑ r ∈ Finset.range M, χ ((a.val + r * ℓ ^ n : ℕ) : ZMod M) *
          ((k : K) * (a.val : K) ^ (k - 1) * (r : K) / (M : K)) =
        (k : K) * (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ n a by
      rw [kummerCongTwistedMass, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [div_eq_mul_inv]; ring,
      add_sub_cancel_left, Finset.mul_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hdiff, norm_mul, kc_norm_prime_pow]
  refine mul_le_mul_of_nonneg_left (kc_ultra_norm_sum_le _ _ hC0 fun r _ ↦ ?_) (by positivity)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (kc_norm_dirichletChar_le_one χ _)).trans (hR_norm r)

private lemma tendsto_of_taylor_subset {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    (lvl : ℕ → ℕ) (hlvl : ∀ n, n ≤ lvl n) (S : ∀ n, Finset (ZMod (ℓ ^ lvl n))) (L : K)
    (hL : ∀ n, ∑ a ∈ S n, ∑ r ∈ Finset.range M, ((M * ℓ ^ lvl n : ℕ) : K) ^ (k - 1) *
        χ ((a.val + r * ℓ ^ lvl n : ℕ) : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli k).eval
          (((a.val + r * ℓ ^ lvl n : ℕ) : ℚ) / ((M * ℓ ^ lvl n : ℕ) : ℚ))) = L) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ S n, (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ (lvl n) a)
      atTop (nhds (L / (k : K))) := by
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkn_pos : 0 < ‖(k : K)‖ := norm_pos_iff.mpr hk0
  rw [Metric.tendsto_atTop]; intro ε hε
  set C : ℝ := ∑ j ∈ Finset.range (k + 1), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ + 1
  have hC_pos : 0 < C := by positivity
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos hε hkn_pos) hC_pos)
    (inv_lt_one_of_one_lt₀ hℓ_gt1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hmul : ‖(k : K)‖ * ‖L / (k : K) -
      ∑ a ∈ S n, (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ (lvl n) a‖ ≤
      ((ℓ : ℝ)⁻¹) ^ lvl n * C := by
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hk0, ← hL n, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine kc_ultra_norm_sum_le _ _ (by positivity) fun a _ ↦ ?_
    rw [← mul_assoc]; exact twisted_term_taylor_bound hM hχ hk (lvl n) a
  have hle := (le_div_iff₀' hkn_pos).mpr hmul
  have hpow : ((ℓ : ℝ)⁻¹) ^ lvl n ≤ ((ℓ : ℝ)⁻¹) ^ N :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hℓ_gt1.le) (hn.trans (hlvl n))
  calc ‖L / (k : K) - ∑ a ∈ S n, (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ (lvl n) a‖
      ≤ ((ℓ : ℝ)⁻¹) ^ N * C / ‖(k : K)‖ := hle.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hC_pos.le) hkn_pos.le)
    _ < (ε * ‖(k : K)‖ / C) * C / ‖(k : K)‖ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hN hC_pos) hkn_pos
    _ = ε := by field_simp [hC_pos.ne', hkn_pos.ne']

/-- **Twisted Riemann-Sum Convergence (Unsieved)**: for any nontrivial $\chi \bmod M$ with
$\gcd(M, \ell) = 1$ and $k \ge 1$,
$\sum_{a \in \mathbb{Z}/\ell^n\mathbb{Z}} \tilde{a}^{k - 1} \mu_\chi(a + \ell^n \mathbb{Z}_\ell)
\to B_{k, \chi} / k$ in $K$. -/
theorem kummerCong_riemannSum_tendsto_generalizedBernoulli {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ ∑ a : ZMod (ℓ ^ n), (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ n a)
      atTop (nhds (χ.generalizedBernoulli k / (k : K))) :=
  tendsto_of_taylor_subset hM hχ hk id (fun _ ↦ le_rfl) (fun _ ↦ Finset.univ)
    (χ.generalizedBernoulli k) (kummerCong_level_sum_generalizedBernoulli hχ hk)

/-- **Twisted Riemann-Sum Convergence (Sieved / Unit-Restricted)**: summing over units
$a \in (\mathbb{Z}/\ell^{n + 1}\mathbb{Z})^\times$ converges to
$(1 - \chi(\ell) \ell^{k - 1}) B_{k, \chi} / k$. -/
theorem kummerCong_sieved_riemannSum_tendsto {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ ∑ a ∈ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ a.val),
        (a.val : K) ^ (k - 1) * kummerCongTwistedMass χ (n + 1) a)
      atTop (nhds (kummerCongEulerFactor χ ℓ k * χ.generalizedBernoulli k / (k : K))) :=
  tendsto_of_taylor_subset hM hχ hk (· + 1) (fun n ↦ Nat.le_succ n)
    (fun n ↦ Finset.univ.filter (fun a : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ a.val))
    (kummerCongEulerFactor χ ℓ k * χ.generalizedBernoulli k)
    (kummerCong_sieved_level_sum_generalizedBernoulli hχ hk)

end TwistedMeasure

/-! ### 2. Carlitz–von Staudt–Clausen $\ell$-Integrality Criteria and Exact Pole -/

section IntegralityAndVonStaudtClausen

/-- **Carlitz $\ell$-Integrality Criterion (Nontrivial Characters)**: for any prime $\ell$, any
nontrivial Dirichlet character $\chi$ of modulus $M$ coprime to $\ell$, and every $k \ge 1$,
$\|B_{k, \chi} / k\| \le 1$. -/
theorem kummerCong_carlitz_integrality_nontrivial {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖χ.generalizedBernoulli k / (k : K)‖ ≤ 1 := by
  refine le_of_tendsto (kummerCong_riemannSum_tendsto_generalizedBernoulli hM hχ hk).norm
    (Eventually.of_forall fun n ↦ kc_ultra_norm_sum_le _ _ zero_le_one fun a _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact kc_mul_le_one (pow_le_one₀ (norm_nonneg _)
      (by simpa using kc_norm_intCast_le_one (ℓ := ℓ) (K := K) (a.val : ℤ)))
    (norm_nonneg _) (kummerCong_twistedMass_norm_le_one hM χ n a)

/-- **Carlitz $\ell$-Integrality for Nontrivial Primitive Odd and Even Characters**: every
nontrivial primitive odd or even character $\chi \bmod M$ with $\gcd(M, \ell) = 1$ satisfies
$\|B_{k, \chi} / k\| \le 1$ for all $k \ge 1$. -/
theorem kummerCong_carlitz_integrality_primitive_odd_even {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (_hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (_hpar : χ.Odd ∨ χ.Even) {k : ℕ} (hk : 1 ≤ k) :
    ‖χ.generalizedBernoulli k / (k : K)‖ ≤ 1 :=
  kummerCong_carlitz_integrality_nontrivial hM hχ hk

private lemma exists_coprime_one_sub_pow_norm_one {ℓ k : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ (ℓ - 1) ∣ k) :
    ∃ c : ℕ, Nat.Coprime c ℓ ∧ ‖((1 - (c : ℚ) ^ k : ℚ) : ℚ_[ℓ])‖ = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  let c : ℕ := (g : ZMod ℓ).val
  have hcop : Nat.Coprime c ℓ :=
    (ZMod.isUnit_iff_coprime c ℓ).mp (by rw [ZMod.natCast_zmod_val]; exact g.isUnit)
  refine ⟨c, hcop, ?_⟩
  have hord : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : ℓ.Prime)]
  have hck_ne : (1 : ZMod ℓ) - (c : ZMod ℓ) ^ k ≠ 0 := fun h0 ↦
    hndvd (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← ZMod.natCast_zmod_val (g : ZMod ℓ)]
      exact (sub_eq_zero.mp h0).symm)))
  have hndvd_z : ¬ (ℓ : ℤ) ∣ 1 - (c : ℤ) ^ k := fun hd ↦ hck_ne (by
    have hmod : ((1 - (c : ℤ) ^ k : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simpa using hmod)
  have hcop_abs : Nat.Coprime (1 - (c : ℤ) ^ k).natAbs ℓ :=
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr fun hd ↦
      hndvd_z (Int.natCast_dvd.mpr hd)).symm
  have hnorm_abs : ‖(((1 - (c : ℤ) ^ k).natAbs : ℕ) : ℚ_[ℓ])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := ℓ)).mpr hcop_abs.symm
  rw [show ((1 - (c : ℚ) ^ k : ℚ) : ℚ_[ℓ]) = ((1 - (c : ℤ) ^ k : ℤ) : ℚ_[ℓ]) by push_cast; rfl]
  rcases Int.natAbs_eq (1 - (c : ℤ) ^ k) with h | h
  · rw [h, Int.cast_natCast, hnorm_abs]
  · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg, hnorm_abs]

/-- **Von Staudt–Clausen $\ell$-Integrality for the Trivial Character**: whenever $k \ge 1$ and
$(\ell - 1) \nmid k$, both $\|(B_k / k : \mathbb{Q}_\ell)\| \le 1$ and
$0 \le v_\ell(B_k / k)$. -/
theorem kummerCong_vonStaudtClausen_integrality_trivial {ℓ k : ℕ} [Fact ℓ.Prime]
    (hk : 1 ≤ k) (hndvd : ¬ (ℓ - 1) ∣ k) :
    ‖((_root_.bernoulli k / (k : ℚ) : ℚ) : ℚ_[ℓ])‖ ≤ 1 ∧
      0 ≤ padicValRat ℓ (_root_.bernoulli k / (k : ℚ)) := by
  obtain ⟨c, hc, hc_norm⟩ := exists_coprime_one_sub_pow_norm_one (ℓ := ℓ) hndvd
  have hmom := padicMeas_mazurMeasure_moment (ℓ := ℓ) hc (k - 1)
  rw [Nat.sub_add_cancel hk, show (((k - 1 : ℕ) : ℚ) + 1) = (k : ℚ) by
    exact_mod_cast Nat.sub_add_cancel hk] at hmom
  have hnorm_le : ‖(((1 - (c : ℚ) ^ k) * _root_.bernoulli k / (k : ℚ) : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
    rw [← hmom, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  rw [mul_div_assoc, Rat.cast_mul, norm_mul, hc_norm, one_mul] at hnorm_le
  exact ⟨hnorm_le, (kc_padic_norm_le_one_iff_val_nonneg _).mp hnorm_le⟩

private lemma multiplicity_le_sub_two {ℓ m : ℕ} [Fact ℓ.Prime] (hm : 2 ≤ m)
    (hcase : 3 ≤ ℓ ∨ 3 ≤ m) : multiplicity ℓ m ≤ m - 2 := by
  have hbound : ∀ b : ℕ, 2 ≤ b → (b = 3 ∧ 3 ≤ ℓ ∨ b = 4 ∧ 2 ≤ ℓ) →
      ∀ n : ℕ, b ≤ n → n ≤ ℓ ^ (n - 2) := fun b hb hbase n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      rcases hbase with ⟨rfl, h3⟩ | ⟨rfl, h2⟩
      · simp; omega
      · rw [show 4 - 2 = 2 by decide]; nlinarith
    | succ t ht ih =>
      rw [show t + 1 - 2 = (t - 2) + 1 by omega, pow_succ']
      exact (show t + 1 ≤ 2 * t by omega).trans
        ((Nat.mul_le_mul_right t (Fact.out : ℓ.Prime).two_le).trans (Nat.mul_le_mul_left ℓ ih))
  have hle_pow : ℓ ^ multiplicity ℓ m ≤ ℓ ^ (m - 2) → multiplicity ℓ m ≤ m - 2 :=
    (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).mp
  rcases hcase with hℓ3 | hm3
  · rcases eq_or_ne m 2 with rfl | hm2
    · rw [multiplicity_eq_zero_of_not_dvd fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega]
    · exact hle_pow ((Nat.le_of_dvd (by omega) (pow_multiplicity_dvd ℓ m)).trans
        (hbound 3 (by decide) (Or.inl ⟨rfl, hℓ3⟩) m (by omega)))
  · rcases eq_or_ne m 3 with rfl | hm3ne
    · rcases eq_or_ne ℓ 3 with rfl | hℓ3
      · rw [Nat.multiplicity_self (by decide)]
      · rw [multiplicity_eq_zero_of_not_dvd fun h ↦ hℓ3 (((Nat.dvd_prime
          (by decide : Nat.Prime 3)).mp h).resolve_left (Fact.out : ℓ.Prime).ne_one)]; omega
    · exact hle_pow ((Nat.le_of_dvd (by omega) (pow_multiplicity_dvd ℓ m)).trans
        (hbound 4 (by decide) (Or.inr ⟨rfl, (Fact.out : ℓ.Prime).two_le⟩) m (by omega)))

private lemma norm_prime_pow_div_le_one {ℓ m : ℕ} [Fact ℓ.Prime] (hm : m ≠ 0)
    (hval : multiplicity ℓ m ≤ m - 2) :
    ‖(((ℓ : ℚ) ^ (m - 2) / (m : ℚ) : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast, norm_div, norm_pow,
    Padic.norm_p]
  have hm_norm : ‖(m : ℚ_[ℓ])‖ = (ℓ : ℝ) ^ (-(multiplicity ℓ m : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm), Padic.valuation_natCast]
  rw [hm_norm, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_sub₀
    (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℝ) ≠ 0)]
  have hℓ : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  rw [← zpow_zero (ℓ : ℝ), zpow_le_zpow_iff_right₀ hℓ]; omega

private lemma faulhaber_bernoulli_diff (ℓ k : ℕ) [Fact ℓ.Prime] :
    ((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ)) - _root_.bernoulli k =
      ∑ j ∈ Finset.range k, ((k.choose j : ℕ) : ℚ) * ((ℓ : ℚ) * _root_.bernoulli j) *
        ((ℓ : ℚ) ^ (k - 1 - j) / ((k + 1 - j : ℕ) : ℚ)) := by
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub ℓ k
  have hpoly : (Polynomial.bernoulli (k + 1)).eval (ℓ : ℚ) - _root_.bernoulli (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (((k + 1).choose j : ℕ) : ℚ) * _root_.bernoulli j *
        (ℓ : ℚ) ^ (k + 1 - j) := by
    rw [Polynomial.bernoulli_def]
    change Polynomial.evalRingHom (ℓ : ℚ)
      (∑ i ∈ Finset.range (k + 2), Polynomial.monomial i
        (_root_.bernoulli (k + 1 - i) * (((k + 1).choose i : ℕ) : ℚ))) - _ = _
    rw [map_sum, ← Finset.sum_range_reflect, Finset.sum_range_succ,
      show k + 2 - 1 - (k + 1) = 0 by omega, Nat.sub_zero, Polynomial.coe_evalRingHom,
      Polynomial.eval_monomial, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
    rw [show k + 2 - 1 - j = k + 1 - j by omega, Polynomial.eval_monomial,
      show k + 1 - (k + 1 - j) = j by omega, Nat.choose_symm hjle]; ring
  have hsum : (∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ) =
      ∑ j ∈ Finset.range (k + 1), (((k + 1).choose j : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
        _root_.bernoulli j * (ℓ : ℚ) ^ (k - j) := by
    rw [show ∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k =
        ((Polynomial.bernoulli (k + 1)).eval (ℓ : ℚ) - _root_.bernoulli (k + 1)) /
          ((k + 1 : ℕ) : ℚ) by rw [eq_div_iff hk1, mul_comm]; exact_mod_cast hfaul,
      hpoly, div_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show (ℓ : ℚ) ^ (k + 1 - j) = (ℓ : ℚ) * (ℓ : ℚ) ^ (k - j) by
      rw [show k + 1 - j = 1 + (k - j) by omega, pow_add, pow_one]]
    field_simp [hℓQ, hk1]
  rw [hsum, Finset.sum_range_succ]
  simp only [Nat.choose_succ_self_right, Nat.sub_self, pow_zero, mul_one,
    div_self hk1, one_mul, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hch : (k + 1).choose j * (k + 1 - j) = k.choose j * (k + 1) := by
    have h1 := Nat.add_one_mul_choose_eq k (k - j)
    rw [show k - j + 1 = k + 1 - j by omega, Nat.choose_symm (by omega : j ≤ k),
      Nat.choose_symm (by omega : j ≤ k + 1)] at h1; linarith
  have hchQ : (((k + 1).choose j : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) =
      ((k.choose j : ℕ) : ℚ) / ((k + 1 - j : ℕ) : ℚ) := by
    rw [div_eq_div_iff hk1 (Nat.cast_ne_zero.mpr (by omega))]; exact_mod_cast hch
  rw [hchQ, show (ℓ : ℚ) ^ (k - j) = (ℓ : ℚ) * (ℓ : ℚ) ^ (k - 1 - j) by
    rw [show k - j = 1 + (k - 1 - j) by omega, pow_add, pow_one]]; ring

private lemma sum_pow_mod_prime (ℓ k : ℕ) [Fact ℓ.Prime] (hk : 1 ≤ k) :
    ((∑ a ∈ Finset.range ℓ, a ^ k : ℕ) : ZMod ℓ) = if (ℓ - 1) ∣ k then -1 else 0 := by
  have hsum_zmod : ((∑ a ∈ Finset.range ℓ, a ^ k : ℕ) : ZMod ℓ) =
      ∑ u : (ZMod ℓ)ˣ, ((u : ZMod ℓ) ^ k) := by
    rw [Nat.cast_sum, show Finset.range ℓ = Finset.range ((ℓ - 1) + 1) by
      rw [Nat.sub_add_cancel (Fact.out : ℓ.Prime).pos], Finset.sum_range_succ',
      zero_pow (by omega), Nat.cast_zero, add_zero]
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 ((a + 1 : ℕ) : ZMod ℓ) (by
        have hlt : a + 1 < ℓ := Nat.add_lt_of_lt_sub (Finset.mem_range.mp ha)
        intro h0
        have := Nat.le_of_dvd (Nat.succ_pos a) ((ZMod.natCast_eq_zero_iff (a + 1) ℓ).mp h0); omega))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have h1 : a₁ + 1 < ℓ := Nat.add_lt_of_lt_sub (Finset.mem_range.mp ha₁)
        have h2 : a₂ + 1 < ℓ := Nat.add_lt_of_lt_sub (Finset.mem_range.mp ha₂)
        have hv := congrArg (fun u : (ZMod ℓ)ˣ ↦ (u : ZMod ℓ).val) h
        simp only [Units.val_mk0, ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        omega)
      (fun u _ ↦ by
        have hpos : 0 < (u : ZMod ℓ).val := Nat.pos_of_ne_zero fun h0 ↦ u.ne_zero
          (by rw [← ZMod.natCast_zmod_val (u : ZMod ℓ), h0, Nat.cast_zero])
        refine ⟨(u : ZMod ℓ).val - 1,
          Finset.mem_range.mpr (by have := ZMod.val_lt (u : ZMod ℓ); omega), Units.ext ?_⟩
        simp [Nat.sub_add_cancel hpos]) (fun a _ ↦ by simp)
  rw [hsum_zmod]
  by_cases hd : (ℓ - 1) ∣ k
  · rw [ite_eq_left hd]
    have hone : ∀ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) ^ k = 1 := fun u ↦ by
      obtain ⟨d, rfl⟩ := hd
      rw [pow_mul, ← Units.val_pow_eq_pow_val,
        show ℓ - 1 = Fintype.card (ZMod ℓ)ˣ by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : ℓ.Prime)],
        pow_card_eq_one, Units.val_one, one_pow]
    simp_rw [hone]; rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : ℓ.Prime), nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fact.out : ℓ.Prime).pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · rw [ite_eq_right hd]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
    have hord : orderOf g = ℓ - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : ℓ.Prime)]
    have hgk_ne : (g : ZMod ℓ) ^ k - 1 ≠ 0 := fun h0 ↦
      hd (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]; exact sub_eq_zero.mp h0)))
    have hshift : (g : ZMod ℓ) ^ k * ∑ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) ^ k =
        ∑ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) ^ k := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u ↦ by simp [mul_pow]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left hgk_ne

/-- **Exact Von Staudt–Clausen Theorem & Pole Characterization**: for every prime $\ell$ and
every even $k \ge 2$:
1. $\ell B_k \in \mathbb{Z}_\ell$, and $B_k - \frac{1}{\ell} \sum_{a = 0}^{\ell - 1} a^k \in
   \mathbb{Z}_\ell$;
2. $(\ell - 1) \mid k \iff \|(B_k : \mathbb{Q}_\ell)\| = \ell \iff v_\ell(B_k) = -1$. -/
theorem kummerCong_vonStaudtClausen_pole_exact {ℓ k : ℕ} [Fact ℓ.Prime]
    (hk_even : Even k) (hk_ne : k ≠ 0) :
    ‖(((ℓ : ℚ) * _root_.bernoulli k : ℚ) : ℚ_[ℓ])‖ ≤ 1 ∧
      ‖(((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ) - _root_.bernoulli k : ℚ) :
        ℚ_[ℓ])‖ ≤ 1 ∧
      ((ℓ - 1) ∣ k ↔ ‖(_root_.bernoulli k : ℚ_[ℓ])‖ = (ℓ : ℝ)) ∧
      ((ℓ - 1) ∣ k ↔ padicValRat ℓ (_root_.bernoulli k) = -1) := by
  have hall : ∀ n : ℕ, ‖(((ℓ : ℚ) * _root_.bernoulli n : ℚ) : ℚ_[ℓ])‖ ≤ 1 ∧
      (Even n → n ≠ 0 →
        ‖(((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ n) / (ℓ : ℚ) - _root_.bernoulli n : ℚ) :
          ℚ_[ℓ])‖ ≤ 1) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hdiff_even : Even n → n ≠ 0 →
          ‖(((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ n) / (ℓ : ℚ) - _root_.bernoulli n : ℚ) :
            ℚ_[ℓ])‖ ≤ 1 := fun hneven hn0 ↦ by
        rw [faulhaber_bernoulli_diff ℓ n, Rat.cast_sum]
        refine kc_ultra_norm_sum_le _ _ zero_le_one fun j hj ↦ ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [Rat.cast_mul, Rat.cast_mul, norm_mul, norm_mul]
        have hch : ‖((n.choose j : ℕ) : ℚ_[ℓ])‖ ≤ 1 := by
          simpa using Padic.norm_int_le_one (p := ℓ) (n.choose j : ℤ)
        have hℓB : ‖(((ℓ : ℚ) * _root_.bernoulli j : ℚ) : ℚ_[ℓ])‖ ≤ 1 := (ih j hjlt).1
        by_cases hspec : ℓ = 2 ∧ j = n - 1
        · obtain ⟨rfl, rfl⟩ := hspec
          by_cases hn2 : n = 2
          · subst hn2; norm_num [_root_.bernoulli_one, Padic.norm_p (p := 2)]
          · obtain ⟨t, rfl⟩ := hneven
            have hj_odd : Odd (t + t - 1) := ⟨t - 1, by omega⟩
            rw [_root_.bernoulli_eq_zero_of_odd hj_odd (by omega), mul_zero, Rat.cast_zero,
              norm_zero, mul_zero, zero_mul]; norm_num
        · have hcase : 3 ≤ ℓ ∨ 3 ≤ n + 1 - j := by
            have := (Fact.out : ℓ.Prime).two_le; by_cases h2 : ℓ = 2 <;> omega
          have hfrac := norm_prime_pow_div_le_one (ℓ := ℓ) (m := n + 1 - j) (by omega)
            (multiplicity_le_sub_two (by omega) hcase)
          rw [show n + 1 - j - 2 = n - 1 - j by omega] at hfrac
          exact kc_mul_le_one (kc_mul_le_one hch (norm_nonneg _) hℓB) (norm_nonneg _) hfrac
      refine ⟨?_, hdiff_even⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [_root_.bernoulli_zero, mul_one, Rat.cast_natCast, Padic.norm_p]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_le)
      · rcases Nat.even_or_odd n with hneven | hnodd
        · have hℓp : ‖(ℓ : ℚ_[ℓ])‖ ≤ 1 := by
            rw [Padic.norm_p]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_le)
          have hsum_le : ‖(((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ n) : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
            rw [show (((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ n) : ℚ) : ℚ_[ℓ]) =
              (((∑ a ∈ Finset.range ℓ, a ^ n : ℕ) : ℤ) : ℚ_[ℓ]) by push_cast; rfl]
            exact Padic.norm_int_le_one _
          have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
          rw [show ((ℓ : ℚ) * _root_.bernoulli n : ℚ) = (∑ a ∈ Finset.range ℓ, (a : ℚ) ^ n) -
              (ℓ : ℚ) * ((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ n) / (ℓ : ℚ) - _root_.bernoulli n) by
            field_simp [hℓQ]; ring, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
          refine (kc_ultra_norm_sub_le_max _ _).trans (max_le hsum_le ?_)
          rw [norm_mul]; exact kc_mul_le_one hℓp (norm_nonneg _) (hdiff_even hneven hn0)
        · rcases eq_or_ne n 1 with rfl | hn1
          · rw [_root_.bernoulli_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_neg,
              Rat.cast_one, Rat.cast_ofNat, norm_mul, norm_div, norm_neg, norm_one, Padic.norm_p]
            by_cases h2 : ℓ = 2
            · subst h2
              rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num
            · have h2n : ‖(2 : ℚ_[ℓ])‖ = 1 := by
                rw [show (2 : ℚ_[ℓ]) = ((2 : ℕ) : ℚ_[ℓ]) by norm_num,
                  Padic.norm_natCast_eq_one_iff]
                exact (Nat.coprime_primes (Fact.out : ℓ.Prime) Nat.prime_two).mpr h2
              rw [h2n, div_one, mul_one]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_le)
          · rw [_root_.bernoulli_eq_zero_of_odd hnodd (by omega), mul_zero, Rat.cast_zero,
              norm_zero]; norm_num
  have h1 := (hall k).1; have h2 := (hall k).2 hk_even hk_ne
  set S : ℕ := ∑ a ∈ Finset.range ℓ, a ^ k
  have hS_cast : ((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) =
      (((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ) : ℚ) : ℚ_[ℓ]) := by
    simp only [S]; push_cast; rfl
  have hiff_norm : (ℓ - 1) ∣ k ↔ ‖(_root_.bernoulli k : ℚ_[ℓ])‖ = (ℓ : ℝ) := by
    have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    by_cases hd : (ℓ - 1) ∣ k
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hd⟩
      have hS_mod : (S : ZMod ℓ) = -1 := by
        simpa [S, ite_eq_left hd] using sum_pow_mod_prime ℓ k (by omega)
      have hS_ndvd : ¬ ℓ ∣ S := fun h0 ↦ neg_ne_zero.mpr (one_ne_zero (α := ZMod ℓ))
        (hS_mod.symm.trans ((ZMod.natCast_eq_zero_iff S ℓ).mpr h0))
      have hS_norm : ‖((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ])‖ = (ℓ : ℝ) := by
        rw [norm_div, Rat.cast_natCast, Padic.norm_p,
          (Padic.norm_natCast_eq_one_iff (p := ℓ) (n := S)).mpr
            ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hS_ndvd), one_div, inv_inv]
      have hlt : ‖-(((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ) -
          _root_.bernoulli k : ℚ) : ℚ_[ℓ])‖ < ‖((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ])‖ := by
        rw [norm_neg, hS_norm]; exact h2.trans_lt hℓ_gt1
      rw [show (_root_.bernoulli k : ℚ_[ℓ]) = ((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) +
          -(((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ) - _root_.bernoulli k : ℚ) : ℚ_[ℓ]) by
            rw [hS_cast, Rat.cast_sub]; ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
        max_eq_left hlt.le, hS_norm]
    · refine ⟨fun h ↦ (hd h).elim, fun hnorm ↦ False.elim ?_⟩
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff S ℓ).mp (by
        simpa [S, ite_eq_right hd] using sum_pow_mod_prime ℓ k (by omega))
      have hS_le : ‖((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ])‖ ≤ 1 := by
        rw [show ((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) = (q : ℚ_[ℓ]) by
          rw [Rat.cast_natCast, hq, Nat.cast_mul,
            mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)]]
        exact_mod_cast Padic.norm_int_le_one (p := ℓ) (q : ℤ)
      have hBk_le : ‖(_root_.bernoulli k : ℚ_[ℓ])‖ ≤ 1 := by
        rw [show (_root_.bernoulli k : ℚ_[ℓ]) = ((S : ℚ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) -
          (((∑ a ∈ Finset.range ℓ, (a : ℚ) ^ k) / (ℓ : ℚ) - _root_.bernoulli k : ℚ) : ℚ_[ℓ]) by
            rw [hS_cast, Rat.cast_sub]; ring]
        exact (kc_ultra_norm_sub_le_max _ _).trans (max_le hS_le h2)
      linarith
  exact ⟨h1, h2, hiff_norm, hiff_norm.trans (kc_padic_norm_eq_prime_iff _)⟩

end IntegralityAndVonStaudtClausen

/-! ### 3. Kummer–Carlitz Congruences for Generalized and Ordinary Bernoulli Numbers -/

section KummerCarlitzCongruences

private lemma nat_pow_sub_pow_dvd_prime_pow {ℓ r a k k' : ℕ} [Fact ℓ.Prime]
    (ha : ¬ ℓ ∣ a) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hcong : k ≡ k' [MOD (ℓ - 1) * ℓ ^ r]) :
    ((ℓ ^ (r + 1) : ℕ) : ℤ) ∣ (a : ℤ) ^ (k - 1) - (a : ℤ) ^ (k' - 1) := by
  have htot : Nat.totient (ℓ ^ (r + 1)) = (ℓ - 1) * ℓ ^ r := by
    rw [Nat.totient_prime_pow (Fact.out : ℓ.Prime) (Nat.succ_pos r), Nat.succ_sub_one, mul_comm]
  have hcop : Nat.Coprime a (ℓ ^ (r + 1)) :=
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr ha).symm.pow_right _
  have heuler : ((a : ZMod (ℓ ^ (r + 1))) ^ ((ℓ - 1) * ℓ ^ r)) = 1 := by
    have h := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime a hcop))
    simpa [htot, ZMod.coe_unitOfCoprime] using h
  have hzmod : ((a : ZMod (ℓ ^ (r + 1))) ^ (k - 1)) = (a : ZMod (ℓ ^ (r + 1))) ^ (k' - 1) := by
    rcases le_total k k' with hle | hle
    · obtain ⟨d, hd⟩ : ((ℓ - 1) * ℓ ^ r) ∣ (k' - k) := (Nat.modEq_iff_dvd' hle).mp hcong
      rw [show k' - 1 = (k - 1) + ((ℓ - 1) * ℓ ^ r) * d by omega,
        pow_add (a : ZMod (ℓ ^ (r + 1))), pow_mul (a : ZMod (ℓ ^ (r + 1))), heuler,
        one_pow, mul_one]
    · obtain ⟨d, hd⟩ : ((ℓ - 1) * ℓ ^ r) ∣ (k - k') := (Nat.modEq_iff_dvd' hle).mp hcong.symm
      rw [show k - 1 = (k' - 1) + ((ℓ - 1) * ℓ ^ r) * d by omega,
        pow_add (a : ZMod (ℓ ^ (r + 1))), pow_mul (a : ZMod (ℓ ^ (r + 1))), heuler,
        one_pow, mul_one]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hzmod, sub_self]

private lemma norm_pow_sub_pow_le {ℓ r a k k' : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (ha : ¬ ℓ ∣ a) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hcong : k ≡ k' [MOD (ℓ - 1) * ℓ ^ r]) :
    ‖(a : K) ^ (k - 1) - (a : K) ^ (k' - 1)‖ ≤ ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
  obtain ⟨q, hq⟩ := nat_pow_sub_pow_dvd_prime_pow ha hk hk' hcong
  have hcast : (a : K) ^ (k - 1) - (a : K) ^ (k' - 1) = ((ℓ ^ (r + 1) : ℕ) : K) * (q : K) := by
    exact_mod_cast hq
  rw [hcast, norm_mul, kc_norm_prime_pow]
  exact mul_le_of_le_one_right (by positivity) (kc_norm_intCast_le_one (ℓ := ℓ) q)

/-- **Kummer–Carlitz Congruence (Nontrivial Dirichlet Characters)**: for every prime $\ell$,
nontrivial $\chi \bmod M$ with $\gcd(M, \ell) = 1$, $r \in \mathbb{N}$, and weights $k, k' \ge 1$
satisfying $k \equiv k' \pmod{(\ell - 1)\ell^r}$,
$\|(1 - \chi(\ell) \ell^{k - 1}) B_{k, \chi} / k -
  (1 - \chi(\ell) \ell^{k' - 1}) B_{k', \chi} / k'\| \le \ell^{-(r + 1)}$. -/
theorem kummerCong_generalized_kummer_carlitz {ℓ M r k k' : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {χ : DirichletCharacter K M} (hχ : χ ≠ 1)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hcong : k ≡ k' [MOD (ℓ - 1) * ℓ ^ r]) :
    ‖kummerCongEulerFactor χ ℓ k * χ.generalizedBernoulli k / (k : K) -
        kummerCongEulerFactor χ ℓ k' * χ.generalizedBernoulli k' / (k' : K)‖ ≤
      ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
  have hlim := ((kummerCong_sieved_riemannSum_tendsto hM hχ hk).sub
    (kummerCong_sieved_riemannSum_tendsto hM hχ hk')).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine kc_ultra_norm_sum_le _ _ (by positivity) fun a ha ↦ ?_
  rw [← sub_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (kummerCong_twistedMass_norm_le_one hM χ (n + 1) a)).trans
    (norm_pow_sub_pow_le (Finset.mem_filter.mp ha).2 hk hk' hcong)

/-- **Kummer Congruence for Ordinary Bernoulli Numbers (Trivial Character)**: whenever
$k, k' \ge 1$, $(\ell - 1) \nmid k$, and $k \equiv k' \pmod{(\ell - 1)\ell^r}$,
$\|(1 - \ell^{k - 1}) B_k / k - (1 - \ell^{k' - 1}) B_{k'} / k'\|_\ell \le \ell^{-(r + 1)}$. -/
theorem kummerCong_trivial_kummer {ℓ r k k' : ℕ} [Fact ℓ.Prime]
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hndvd : ¬ (ℓ - 1) ∣ k)
    (hcong : k ≡ k' [MOD (ℓ - 1) * ℓ ^ r]) :
    ‖((((1 - (ℓ : ℚ) ^ (k - 1)) * _root_.bernoulli k / (k : ℚ) -
        (1 - (ℓ : ℚ) ^ (k' - 1)) * _root_.bernoulli k' / (k' : ℚ)) : ℚ) : ℚ_[ℓ])‖ ≤
      ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
  obtain ⟨c, hc, hc_norm⟩ := exists_coprime_one_sub_pow_norm_one (ℓ := ℓ) hndvd
  have hndvd' : ¬ (ℓ - 1) ∣ k' := fun hd ↦ hndvd
    ((Nat.ModEq.dvd_iff (hcong.of_dvd (dvd_mul_right _ _)) dvd_rfl).mpr hd)
  have hBk'_le :
      ‖(((1 - (ℓ : ℚ) ^ (k' - 1)) * _root_.bernoulli k' / (k' : ℚ) : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
    rw [mul_div_assoc, Rat.cast_mul, norm_mul]
    have heul : ‖((1 - (ℓ : ℚ) ^ (k' - 1) : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
      rw [show ((1 - (ℓ : ℚ) ^ (k' - 1) : ℚ) : ℚ_[ℓ]) =
        (((1 - (ℓ : ℤ) ^ (k' - 1) : ℤ) : ℚ_[ℓ])) by push_cast; rfl]
      exact Padic.norm_int_le_one _
    exact kc_mul_le_one heul (norm_nonneg _)
      (kummerCong_vonStaudtClausen_integrality_trivial hk' hndvd').1
  let μ := padicMeasMazurMeasure ℓ c hc
  have hmom_u : ∀ m : ℕ, 1 ≤ m →
      (((AbstractMeasure.unitRestriction μ) (ContinuousMap.id ℤ_[ℓ] ^ (m - 1)) : ℤ_[ℓ]) :
          ℚ_[ℓ]) =
        (((1 - (c : ℚ) ^ m) * (1 - (ℓ : ℚ) ^ (m - 1)) *
          _root_.bernoulli m / (m : ℚ) : ℚ) : ℚ_[ℓ]) := fun m hm ↦ by
    have hu := padicMeas_mazurUnitMeasure_moment hc (m - 1)
    rw [Nat.sub_add_cancel hm, show (((m - 1 : ℕ) : ℚ) + 1) = (m : ℚ) by
      exact_mod_cast Nat.sub_add_cancel hm] at hu
    rw [← hu]; congr 1
    rw [padicMeas_mazurUnitMeasure_eq, ← AbstractMeasure.map_unitsVal_restrictUnits,
      AbstractMeasure.map_apply]; congr 1
  have hdiff_reg :
      ‖(((AbstractMeasure.unitRestriction μ)
          (ContinuousMap.id ℤ_[ℓ] ^ (k - 1) - ContinuousMap.id ℤ_[ℓ] ^ (k' - 1)) :
          ℤ_[ℓ]) : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
    have hlim := ((((continuous_subtype_val : Continuous fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])).tendsto
      _).comp (padicMeas_riemannSum_tendsto (AbstractMeasure.unitRestriction μ)
        (ContinuousMap.id ℤ_[ℓ] ^ (k - 1) - ContinuousMap.id ℤ_[ℓ] ^ (k' - 1)))).norm).comp
          (tendsto_add_atTop_nat 1)
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    change ‖((∑ a : ZMod (ℓ ^ (n + 1)),
      ((a.val : ℤ_[ℓ]) ^ (k - 1) - (a.val : ℤ_[ℓ]) ^ (k' - 1)) *
        padicMeasBallMass (AbstractMeasure.unitRestriction μ) (n + 1) a : ℤ_[ℓ]) : ℚ_[ℓ])‖ ≤ _
    rw [PadicInt.coe_sum]
    refine kc_ultra_norm_sum_le _ _ (by positivity) fun a _ ↦ ?_
    rw [PadicInt.coe_mul, norm_mul]
    by_cases hda : ℓ ∣ a.val
    · rw [(padicMeas_ballMass_unitRestriction μ).2.1 n a hda, PadicInt.coe_zero, norm_zero,
        mul_zero]; positivity
    · refine (mul_le_of_le_one_right (norm_nonneg _)
        (by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _)).trans ?_
      rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_natCast]
      exact norm_pow_sub_pow_le hda hk hk' hcong
  have hpow_c : ‖(((c : ℚ) ^ k - (c : ℚ) ^ k' : ℚ) : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
    have hc_ndvd : ¬ ℓ ∣ c := fun hd ↦ (Fact.out : ℓ.Prime).ne_one (Nat.dvd_one.mp (by
      rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hd dvd_rfl))
    have hmul : (((c : ℚ) ^ k - (c : ℚ) ^ k' : ℚ) : ℚ_[ℓ]) =
        (c : ℚ_[ℓ]) * ((c : ℚ_[ℓ]) ^ (k - 1) - (c : ℚ_[ℓ]) ^ (k' - 1)) := by
      push_cast
      rw [mul_sub, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hk, Nat.sub_add_cancel hk']
    rw [hmul, norm_mul, (Padic.norm_natCast_eq_one_iff (p := ℓ) (n := c)).mpr hc.symm, one_mul]
    exact norm_pow_sub_pow_le (ℓ := ℓ) (K := ℚ_[ℓ]) hc_ndvd hk hk' hcong
  set Ak : ℚ := (1 - (ℓ : ℚ) ^ (k - 1)) * _root_.bernoulli k / (k : ℚ)
  set Ak' : ℚ := (1 - (ℓ : ℚ) ^ (k' - 1)) * _root_.bernoulli k' / (k' : ℚ)
  have hreg_eq : (((AbstractMeasure.unitRestriction μ)
        (ContinuousMap.id ℤ_[ℓ] ^ (k - 1) - ContinuousMap.id ℤ_[ℓ] ^ (k' - 1)) : ℤ_[ℓ]) :
          ℚ_[ℓ]) =
      ((1 - (c : ℚ) ^ k : ℚ) : ℚ_[ℓ]) * (Ak : ℚ_[ℓ]) -
        ((1 - (c : ℚ) ^ k' : ℚ) : ℚ_[ℓ]) * (Ak' : ℚ_[ℓ]) := by
    rw [map_sub, PadicInt.coe_sub, hmom_u k hk, hmom_u k' hk']; simp only [Ak, Ak']; push_cast; ring
  rw [hreg_eq] at hdiff_reg
  have hnorm_fac := congrArg norm (show ((1 - (c : ℚ) ^ k : ℚ) : ℚ_[ℓ]) * ((Ak - Ak' : ℚ) : ℚ_[ℓ]) =
      (((1 - (c : ℚ) ^ k : ℚ) : ℚ_[ℓ]) * (Ak : ℚ_[ℓ]) -
        ((1 - (c : ℚ) ^ k' : ℚ) : ℚ_[ℓ]) * (Ak' : ℚ_[ℓ])) +
        (((c : ℚ) ^ k - (c : ℚ) ^ k' : ℚ) : ℚ_[ℓ]) * (Ak' : ℚ_[ℓ]) by push_cast; ring)
  rw [norm_mul, hc_norm, one_mul] at hnorm_fac
  rw [show (((1 - (ℓ : ℚ) ^ (k - 1)) * _root_.bernoulli k / (k : ℚ) -
      (1 - (ℓ : ℚ) ^ (k' - 1)) * _root_.bernoulli k' / (k' : ℚ) : ℚ) : ℚ_[ℓ]) =
      ((Ak - Ak' : ℚ) : ℚ_[ℓ]) by rfl, hnorm_fac]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiff_reg ?_)
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hBk'_le).trans hpow_c

/-- **Unified Kummer–Carlitz Congruence**: for every prime $\ell$, modulus $M$ coprime to $\ell$,
character $\chi \bmod M$ (either nontrivial, or trivial at modulus $1$), $r \in \mathbb{N}$, and
weights $k, k' \ge 1$ with $k \equiv k' \pmod{(\ell - 1)\ell^r}$ and $(\ell - 1) \nmid k$ (when
$\chi = 1$),
$\|(1 - \chi(\ell) \ell^{k - 1}) B_{k, \chi} / k -
  (1 - \chi(\ell) \ell^{k' - 1}) B_{k', \chi} / k'\| \le \ell^{-(r + 1)}$. -/
theorem kummerCong_unified_kummer_carlitz {ℓ M r k k' : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] (χ : DirichletCharacter K M) (hχ_or : χ ≠ 1 ∨ M = 1)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hndvd : ¬ (ℓ - 1) ∣ k)
    (hcong : k ≡ k' [MOD (ℓ - 1) * ℓ ^ r]) :
    ‖kummerCongEulerFactor χ ℓ k * χ.generalizedBernoulli k / (k : K) -
        kummerCongEulerFactor χ ℓ k' * χ.generalizedBernoulli k' / (k' : K)‖ ≤
      ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
  rcases hχ_or with hne | rfl
  · exact kummerCong_generalized_kummer_carlitz hM hne hk hk' hcong
  · rw [kummerCong_eulerFactor_modOne, kummerCong_eulerFactor_modOne,
      DirichletCharacter.generalizedBernoulli_modOne,
      DirichletCharacter.generalizedBernoulli_modOne]
    have hterm : ∀ m : ℕ,
        (1 - (ℓ : K) ^ (m - 1)) * algebraMap ℚ K (_root_.bernoulli' m) / (m : K) =
          algebraMap ℚ K ((1 - (ℓ : ℚ) ^ (m - 1)) * _root_.bernoulli m / (m : ℚ)) := fun m ↦ by
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · rw [← _root_.bernoulli_eq_bernoulli'_of_ne_one hm1]; simp
    rw [hterm k, hterm k', ← map_sub, kc_norm_ratCast_eq (ℓ := ℓ)]
    exact kummerCong_trivial_kummer hk hk' hndvd hcong

end KummerCarlitzCongruences

/-! ### 4. Zero-Hypothesis Ground Realizations and Sharpness Suite -/

section GroundAndSharpness

private lemma bernoulli_even_values_2_to_12 :
    _root_.bernoulli 2 = 1 / 6 ∧ _root_.bernoulli 4 = -1 / 30 ∧
      _root_.bernoulli 6 = 1 / 42 ∧ _root_.bernoulli 8 = -1 / 30 ∧
      _root_.bernoulli 10 = 5 / 66 ∧ _root_.bernoulli 12 = -691 / 2730 := by
  have h2 : _root_.bernoulli 2 = 1 / 6 := by rw [_root_.bernoulli_two]; norm_num
  have ho : ∀ m, Odd m → 1 < m → _root_.bernoulli m = 0 :=
    fun _ h1 h2 ↦ _root_.bernoulli_eq_zero_of_odd h1 h2
  have h3 := ho 3 (by decide) (by decide); have h5 := ho 5 (by decide) (by decide)
  have h7 := ho 7 (by decide) (by decide); have h9 := ho 9 (by decide) (by decide)
  have h11 := ho 11 (by decide) (by decide)
  have h4 : _root_.bernoulli 4 = -1 / 30 := by
    have hs := _root_.sum_bernoulli 5
    simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one, h2, h3] at hs
    norm_num [Nat.choose] at hs; linarith
  have h6 : _root_.bernoulli 6 = 1 / 42 := by
    have hs := _root_.sum_bernoulli 7
    simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one, h2, h3, h4, h5] at hs
    norm_num [Nat.choose] at hs; linarith
  have h8 : _root_.bernoulli 8 = -1 / 30 := by
    have hs := _root_.sum_bernoulli 9
    simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one, h2, h3, h4, h5, h6,
      h7] at hs; norm_num [Nat.choose] at hs; linarith
  have h10 : _root_.bernoulli 10 = 5 / 66 := by
    have hs := _root_.sum_bernoulli 11
    simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one, h2, h3, h4, h5, h6,
      h7, h8, h9] at hs; norm_num [Nat.choose] at hs; linarith
  have h12 : _root_.bernoulli 12 = -691 / 2730 := by
    have hs := _root_.sum_bernoulli 13
    simp only [show (13 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one, h2, h3, h4, h5, h6,
      h7, h8, h9, h10, h11] at hs; norm_num [Nat.choose] at hs; linarith
  exact ⟨h2, h4, h6, h8, h10, h12⟩

/-- **Zero-Hypothesis Ground Realization ($\ell = 11, 19, 37, 691$; $k = 2, 4, 6, 12$)**:
exact values of $B_k / k$, $\ell$-integrality across all four primes and four weights, the
irregular prime valuation $v_{691}(B_{12}/12) = 1$, and the Kummer congruence
$(1 - 11) B_2 / 2 \equiv (1 - 11^{11}) B_{12} / 12 \pmod{11}$. -/
theorem kummerCong_ground_bernoulli_weights_2_4_6_12 :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    have _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    have _ : Fact (Nat.Prime 691) := ⟨by norm_num⟩
    _root_.bernoulli 2 / 2 = 1 / 12 ∧ _root_.bernoulli 4 / 4 = -1 / 120 ∧
      _root_.bernoulli 6 / 6 = 1 / 252 ∧ _root_.bernoulli 12 / 12 = -691 / 32760 ∧
      (∀ k ∈ ({2, 4, 6, 12} : Finset ℕ),
        0 ≤ padicValRat 11 (_root_.bernoulli k / k) ∧
        0 ≤ padicValRat 19 (_root_.bernoulli k / k) ∧
        0 ≤ padicValRat 37 (_root_.bernoulli k / k) ∧
        0 ≤ padicValRat 691 (_root_.bernoulli k / k)) ∧
      padicValRat 691 (_root_.bernoulli 12 / 12) = 1 ∧
      ‖((((1 - (11 : ℚ) ^ 1) * _root_.bernoulli 2 / 2 -
          (1 - (11 : ℚ) ^ 11) * _root_.bernoulli 12 / 12) : ℚ) : ℚ_[11])‖ ≤
        (11 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  have hB := bernoulli_even_values_2_to_12
  refine ⟨by rw [hB.1]; norm_num, by rw [hB.2.1]; norm_num, by rw [hB.2.2.1]; norm_num,
    by rw [hB.2.2.2.2.2]; norm_num, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      exact ⟨(kummerCong_vonStaudtClausen_integrality_trivial (by decide) (by decide)).2,
        (kummerCong_vonStaudtClausen_integrality_trivial (by decide) (by decide)).2,
        (kummerCong_vonStaudtClausen_integrality_trivial (by decide) (by decide)).2,
        (kummerCong_vonStaudtClausen_integrality_trivial (by decide) (by decide)).2⟩
  · rw [hB.2.2.2.2.2, show (-691 / 2730 : ℚ) / 12 = -(691 : ℚ) / (32760 : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.neg,
      show (691 : ℚ) = ((691 : ℕ) : ℚ) by norm_num,
      show (32760 : ℚ) = ((32760 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat, padicValRat.of_nat, Nat.multiplicity_self (by norm_num),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 691 ∣ 32760)]; norm_num
  · simpa using kummerCong_trivial_kummer (ℓ := 11) (r := 0) (k := 2) (k' := 12)
      (by decide) (by decide) (by decide) (by decide)

/-- **Zero-Hypothesis Ground Realization (Nontrivial Characters $\chi_{-3}$ and $\chi_5$ at
$\ell = 11$)**: exact generalized Bernoulli quotients, Carlitz $11$-integrality for all $k \ge 1$,
and the Kummer–Carlitz congruence for $\chi_{-3}$ between $k = 1$ and $k' = 11$ mod $11$. -/
theorem kummerCong_ground_nontrivial_ell11 :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (5 : ℤ).natAbs := ⟨by decide⟩
    let χ3 := TauCeti.kroneckerChar ℚ_[11] (-3) (by decide) (by decide)
    let χ5 := TauCeti.kroneckerChar ℚ_[11] 5 (by decide) (by decide)
    χ3.generalizedBernoulli 1 = (-1 / 3 : ℚ_[11]) ∧
      χ3.generalizedBernoulli 3 / 3 = (2 / 9 : ℚ_[11]) ∧
      χ5.generalizedBernoulli 2 / 2 = (2 / 5 : ℚ_[11]) ∧
      (∀ k : ℕ, 1 ≤ k → ‖χ3.generalizedBernoulli k / (k : ℚ_[11])‖ ≤ 1 ∧
        ‖χ5.generalizedBernoulli k / (k : ℚ_[11])‖ ≤ 1) ∧
      ‖kummerCongEulerFactor χ3 11 1 * χ3.generalizedBernoulli 1 / 1 -
          kummerCongEulerFactor χ3 11 11 * χ3.generalizedBernoulli 11 / 11‖ ≤
        (11 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (5 : ℤ).natAbs := ⟨by decide⟩
  let χ3 := TauCeti.kroneckerChar ℚ_[11] (-3) (by decide) (by decide)
  let χ5 := TauCeti.kroneckerChar ℚ_[11] 5 (by decide) (by decide)
  have hχ3_neg : χ3 (-1) = -1 := by rw [TauCeti.kroneckerChar_neg_one]; norm_num
  have hχ5_neg : χ5 (-1) = 1 := by rw [TauCeti.kroneckerChar_neg_one]; norm_num
  have hχ5_2 : χ5 (2 : ZMod (5 : ℤ).natAbs) = -1 := by
    have hk := TauCeti.kroneckerChar_natCast (R := ℚ_[11]) (D := 5) (by decide) (by decide) 2
    have h8 : ZMod.χ₈ (5 : ZMod 8) = -1 := by decide
    simpa [χ5, TauCeti.kroneckerSym_two_right, h8] using hk
  have hχ3_ne : χ3 ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun f : DirichletCharacter ℚ_[11] (-3 : ℤ).natAbs ↦ f (-1)) h1
    rw [hχ3_neg, MulChar.one_apply isUnit_neg_one] at h; norm_num at h
  have hχ5_ne : χ5 ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun f : DirichletCharacter ℚ_[11] (5 : ℤ).natAbs ↦
      f (2 : ZMod (5 : ℤ).natAbs)) h1
    rw [hχ5_2, MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), by decide⟩)] at h
    norm_num at h
  have hB1_3 : χ3.generalizedBernoulli 1 = (-1 / 3 : ℚ_[11]) := by simp [χ3, eq_ratCast]
  have hsum_range : ∀ {N : ℕ} [NeZero N] (f : ZMod N → ℚ_[11]),
      ∑ a : ZMod N, f a = ∑ r ∈ Finset.range N, f (r : ZMod N) := fun f ↦
    Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
      (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
      (fun r hr ↦ ⟨(r : ZMod _), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
      (fun a _ ↦ by rw [ZMod.natCast_zmod_val])
  have hB3p : ∀ x : ℚ,
      (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + x / 2 := fun x ↦ by
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.eval_add, Polynomial.eval_monomial]
    norm_num [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
      _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide), Nat.choose]; ring
  have hB3_3 : χ3.generalizedBernoulli 3 / 3 = (2 / 9 : ℚ_[11]) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ3 (by decide),
      hsum_range, show Finset.range (-3 : ℤ).natAbs = Finset.range 3 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Nat.cast_zero, Nat.cast_one, χ3.map_zero' (by decide), map_one χ3,
      show χ3 ((2 : ℕ) : ZMod (-3 : ℤ).natAbs) = -1 by
        rw [show ((2 : ℕ) : ZMod (-3 : ℤ).natAbs) = -1 by decide]; exact hχ3_neg,
      show (1 : ZMod (-3 : ℤ).natAbs).val = 1 by decide,
      show ((2 : ℕ) : ZMod (-3 : ℤ).natAbs).val = 2 by decide, zero_mul, zero_add,
      hB3p, hB3p, eq_ratCast, eq_ratCast]; norm_num
  have hB2_5 : χ5.generalizedBernoulli 2 / 2 = (2 / 5 : ℚ_[11]) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ5 (by decide),
      hsum_range, show Finset.range (5 : ℤ).natAbs = Finset.range 5 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hB2p : ∀ x : ℚ, (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := fun x ↦ by
      rw [Polynomial.bernoulli_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.eval_add, Polynomial.eval_monomial]
      norm_num [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, Nat.choose]; ring
    rw [Nat.cast_zero, Nat.cast_one, χ5.map_zero' (by decide), map_one χ5,
      show χ5 ((2 : ℕ) : ZMod (5 : ℤ).natAbs) = -1 by exact_mod_cast hχ5_2,
      show χ5 ((3 : ℕ) : ZMod (5 : ℤ).natAbs) = -1 by
        rw [show ((3 : ℕ) : ZMod (5 : ℤ).natAbs) = -1 * 2 by decide, map_mul, hχ5_neg, hχ5_2,
          one_mul],
      show χ5 ((4 : ℕ) : ZMod (5 : ℤ).natAbs) = 1 by
        rw [show ((4 : ℕ) : ZMod (5 : ℤ).natAbs) = -1 by decide]; exact hχ5_neg,
      show (1 : ZMod (5 : ℤ).natAbs).val = 1 by decide,
      show ((2 : ℕ) : ZMod (5 : ℤ).natAbs).val = 2 by decide,
      show ((3 : ℕ) : ZMod (5 : ℤ).natAbs).val = 3 by decide,
      show ((4 : ℕ) : ZMod (5 : ℤ).natAbs).val = 4 by decide, zero_mul, zero_add,
      hB2p, hB2p, hB2p, hB2p, eq_ratCast, eq_ratCast, eq_ratCast, eq_ratCast]; norm_num
  refine ⟨hB1_3, hB3_3, hB2_5, fun k hk ↦
    ⟨kummerCong_carlitz_integrality_nontrivial (ℓ := 11) (by decide) hχ3_ne hk,
      kummerCong_carlitz_integrality_nontrivial (ℓ := 11) (by decide) hχ5_ne hk⟩, ?_⟩
  simpa [χ3] using kummerCong_generalized_kummer_carlitz (ℓ := 11) (r := 0) (k := 1) (k' := 11)
    (by decide) hχ3_ne (by decide) (by decide) (by decide)

/-- **Sharpness Suite (Von Staudt–Clausen Poles & Conductor-Not-Coprime Pole)**:
1. When $(\ell - 1) \mid k$ at $(\ell, k) \in \{(5, 4), (7, 6), (13, 12)\}$,
   $v_\ell(B_k) = -1$ and $\|(B_k / k : \mathbb{Q}_\ell)\| = \ell > 1$;
2. When $\ell \mid M$ ($\ell = 3, M = 3, \chi_{-3}$), $\|B_{1, \chi_{-3}}\|_3 = 3 > 1$. -/
theorem kummerCong_sharpness_vonStaudtClausen_poles :
    have _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have _ : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
    padicValRat 5 (_root_.bernoulli 4) = -1 ∧ padicValRat 7 (_root_.bernoulli 6) = -1 ∧
      padicValRat 13 (_root_.bernoulli 12) = -1 ∧
      1 < ‖((_root_.bernoulli 4 / 4 : ℚ) : ℚ_[5])‖ ∧
      1 < ‖((_root_.bernoulli 6 / 6 : ℚ) : ℚ_[7])‖ ∧
      1 < ‖((_root_.bernoulli 12 / 12 : ℚ) : ℚ_[13])‖ ∧
      ‖(TauCeti.kroneckerChar ℚ_[3] (-3) (by decide) (by decide)).generalizedBernoulli 1‖ =
        (3 : ℝ) := by
  have _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
  have hpole : ∀ (ℓ k : ℕ) [Fact ℓ.Prime], Even k → k ≠ 0 → (ℓ - 1) ∣ k → Nat.Coprime ℓ k →
      padicValRat ℓ (_root_.bernoulli k) = -1 ∧ 1 < ‖((_root_.bernoulli k / k : ℚ) : ℚ_[ℓ])‖ :=
    fun ℓ k _ he hn hd hc ↦ by
      have h := kummerCong_vonStaudtClausen_pole_exact (ℓ := ℓ) (k := k) he hn
      refine ⟨h.2.2.2.mp hd, ?_⟩
      rw [Rat.cast_div, Rat.cast_natCast, norm_div, h.2.2.1.mp hd,
        (Padic.norm_natCast_eq_one_iff (p := ℓ) (n := k)).mpr hc, div_one]
      exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have h5 := hpole 5 4 (by decide) (by decide) (by decide) (by decide)
  have h7 := hpole 7 6 (by decide) (by decide) (by decide) (by decide)
  have h13 := hpole 13 12 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h5.1, h7.1, h13.1, h5.2, h7.2, h13.2, ?_⟩
  rw [DirichletCharacter.generalizedBernoulli_one_kroneckerChar_neg_three (R := ℚ_[3]), eq_ratCast,
    show ((-1 / 3 : ℚ) : ℚ_[3]) = -(1 : ℚ_[3]) / ((3 : ℕ) : ℚ_[3]) by push_cast; norm_num,
    norm_div, norm_neg, norm_one, Padic.norm_p]; norm_num

/-- **Sharpness Suite (Euler-Factor Omission & Wrong Congruence Modulus)**:
1. Omitting the Euler factor $1 - \chi_{-3}(11) 11^{k - 1}$ breaks the mod-$11$ congruence between
   $k = 1$ and $k' = 11$: $\|B_{1, \chi_{-3}} / 1 - B_{11, \chi_{-3}} / 11\|_{11} = 1 > 11^{-1}$;
2. Taking $k = 2 \not\equiv 6 \pmod{10}$ at $\ell = 11$ breaks the Kummer congruence:
   $\|(1 - 11) B_2 / 2 - (1 - 11^5) B_6 / 6\|_{11} = 1 > 11^{-1}$. -/
theorem kummerCong_sharpness_euler_factor_and_modulus :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
    let χ3 := TauCeti.kroneckerChar ℚ_[11] (-3) (by decide) (by decide)
    ‖χ3.generalizedBernoulli 1 / 1 - χ3.generalizedBernoulli 11 / 11‖ = 1 ∧
      ‖((((1 - (11 : ℚ) ^ 1) * _root_.bernoulli 2 / 2 -
          (1 - (11 : ℚ) ^ 5) * _root_.bernoulli 6 / 6) : ℚ) : ℚ_[11])‖ = 1 := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
  let χ3 := TauCeti.kroneckerChar ℚ_[11] (-3) (by decide) (by decide)
  have hg := kummerCong_ground_nontrivial_ell11
  refine ⟨?_, ?_⟩
  · have hχ3_11 : χ3 ((11 : ℕ) : ZMod (-3 : ℤ).natAbs) = -1 := by
      rw [show ((11 : ℕ) : ZMod (-3 : ℤ).natAbs) = -1 by decide,
        TauCeti.kroneckerChar_neg_one]; norm_num
    have hcong : ‖2 * χ3.generalizedBernoulli 1 -
        (1 + (11 : ℚ_[11]) ^ 10) * (χ3.generalizedBernoulli 11 / 11)‖ ≤ (11 : ℝ)⁻¹ := by
      have h := hg.2.2.2.2
      rw [show kummerCongEulerFactor χ3 11 1 = 2 by rw [kummerCongEulerFactor, hχ3_11]; norm_num,
        show kummerCongEulerFactor χ3 11 11 = 1 + (11 : ℚ_[11]) ^ 10 by
          rw [kummerCongEulerFactor, hχ3_11]; ring, div_one, mul_div_assoc] at h; exact h
    have hpow10 : ‖(11 : ℚ_[11]) ^ 10 * (χ3.generalizedBernoulli 11 / 11)‖ ≤ (11 : ℝ)⁻¹ := by
      rw [norm_mul, norm_pow, show (11 : ℚ_[11]) = ((11 : ℕ) : ℚ_[11]) by norm_num, Padic.norm_p]
      refine (mul_le_of_le_one_right (by positivity) (hg.2.2.2.1 11 (by decide)).1).trans ?_
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (11 : ℝ)⁻¹)
        (by norm_num : (11 : ℝ)⁻¹ ≤ 1) (by decide : 1 ≤ 10)
    have hsmall : ‖2 * χ3.generalizedBernoulli 1 - χ3.generalizedBernoulli 11 / 11‖ ≤
        (11 : ℝ)⁻¹ := by
      rw [show 2 * χ3.generalizedBernoulli 1 - χ3.generalizedBernoulli 11 / 11 =
          (2 * χ3.generalizedBernoulli 1 -
            (1 + (11 : ℚ_[11]) ^ 10) * (χ3.generalizedBernoulli 11 / 11)) +
          (11 : ℚ_[11]) ^ 10 * (χ3.generalizedBernoulli 11 / 11) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hcong hpow10)
    have hB1_norm : ‖-χ3.generalizedBernoulli 1‖ = 1 := by
      rw [norm_neg, hg.1, norm_div, norm_neg, norm_one,
        show (3 : ℚ_[11]) = ((3 : ℕ) : ℚ_[11]) by norm_num,
        (Padic.norm_natCast_eq_one_iff (p := 11) (n := 3)).mpr (by decide), div_one]
    have hlt : ‖2 * χ3.generalizedBernoulli 1 - χ3.generalizedBernoulli 11 / 11‖ <
        ‖-χ3.generalizedBernoulli 1‖ := by rw [hB1_norm]; exact hsmall.trans_lt (by norm_num)
    rw [show χ3.generalizedBernoulli 1 / 1 - χ3.generalizedBernoulli 11 / 11 =
        (-χ3.generalizedBernoulli 1) +
          (2 * χ3.generalizedBernoulli 1 - χ3.generalizedBernoulli 11 / 11) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
      max_eq_left hlt.le, hB1_norm]
  · have hB := bernoulli_even_values_2_to_12
    rw [hB.1, hB.2.2.1,
      show (((1 - (11 : ℚ) ^ 1) * (1 / 6) / 2 - (1 - (11 : ℚ) ^ 5) * (1 / 42) / 6 : ℚ) :
        ℚ_[11]) = ((40210 : ℕ) : ℚ_[11]) / ((63 : ℕ) : ℚ_[11]) by push_cast; norm_num, norm_div,
      (Padic.norm_natCast_eq_one_iff (p := 11) (n := 40210)).mpr (by decide),
      (Padic.norm_natCast_eq_one_iff (p := 11) (n := 63)).mpr (by decide), div_one]

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
