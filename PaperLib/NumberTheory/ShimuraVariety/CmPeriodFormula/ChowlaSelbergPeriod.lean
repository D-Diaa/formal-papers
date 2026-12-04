/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chowla–Selberg CM Period Formula and Lerch–Kronecker Logarithmic Gamma Identity

This module formalizes the classical Chowla–Selberg CM period formula for imaginary quadratic
fields `K = ℚ(√D)` and the Lerch–Kronecker logarithmic Gamma identity for odd quadratic Dirichlet
`L`-functions at `s = 0`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Primitive quadratic Kronecker characters (`kroneckerSym`, `kroneckerDirichletChar`)**:
   fundamental discriminants `D ∈ ℤ`, complete multiplicativity, quadratic-reciprocity
   factorization, periodicity modulo `|D|`, oddness `χ_D(|D| - a) = -χ_D(a)` for `D < 0`
   (versus evenness for `D > 0`), zero-sum orthogonality, and primitivity (`conductor = |D|`).
2. **Dirichlet class number sum (`dirichletLZero`, `quadDirichletLZero`)**:
   `L(0, χ) = -(1 / N) ∑_{a = 1}^{N - 1} a χ(a)`, half-range pairing for odd weights, vanishing
   for even zero-sum weights, and non-vanishing of `DirichletCharacter.LFunction χ_D 0`.
3. **Lerch Hurwitz zeta derivative & Euler reflection pairing**:
   `ζ'(0, x) = log Γ(x) - (1 / 2) log (2π)` with shift recurrence, Euler reflection, Legendre
   duplication, half-range odd Gamma-reflection pairing, and even-character collapse.
4. **Chowla–Selberg CM period (`chowlaSelbergPeriod`)**:
   `Ω_K = (2π)^{-1/2} |D|^{-1/4} exp((1 / (2 L(0, χ_D))) ∑ χ_D(a) log Γ(a / |D|))`, positivity
   `0 < Ω_K`, logarithmic identities relating `log Ω_K` and `L'(0, χ_D) / L(0, χ_D)`,
   Gamma-product form, and analytic derivative bridge to Mathlib's `DirichletCharacter.LFunction`.
5. **Closed evaluations (`D = -3, -4, -7, -8`), `0`-binder realizations, and counterexamples**.

## References

* S. Chowla and A. Selberg, *On Epstein's zeta-function*, J. Reine Angew. Math. **227** (1967),
  86–110.
* B. H. Gross, *On the periods of abelian integrals and a formula of Chowla and Selberg*,
  Invent. Math. **45** (1978), 193–211.
* M. Lerch, *Sur quelques formules relatives au nombre des classes*, Bull. Sci. Math. (2) **21**
  (1897), 290–304.

## Tags

Chowla-Selberg formula, CM period, Lerch formula, Kronecker symbol, quadratic Dirichlet character,
Hurwitz zeta function, Euler reflection formula, imaginary quadratic field
-/

public noncomputable section

open scoped BigOperators Real
open Finset

namespace PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula

/-! ### 1. Fundamental Discriminants and the Primitive Kronecker Character -/

section KroneckerCharacter

/-- An integer `D` is a **fundamental discriminant** if `D ≠ 1` and either `D ≡ 1 (mod 4)` is
squarefree, or `4 ∣ D` with `D / 4 ≡ 2` or `3 (mod 4)` squarefree. -/
@[expose]
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  D ≠ 1 ∧
    ((D % 4 = 1 ∧ Squarefree D) ∨
      (D % 4 = 0 ∧ (D / 4 % 4 = 2 ∨ D / 4 % 4 = 3) ∧ Squarefree (D / 4)))

/-- An **imaginary quadratic fundamental discriminant** is a negative fundamental discriminant. -/
@[expose]
def IsImagQuadDisc (D : ℤ) : Prop :=
  IsFundamentalDiscriminant D ∧ D < 0

/-- Every fundamental discriminant is nonzero. -/
theorem IsFundamentalDiscriminant.ne_zero {D : ℤ} (hD : IsFundamentalDiscriminant D) : D ≠ 0 := by
  rintro rfl
  rcases hD.2 with ⟨h1, _⟩ | ⟨_, _, hsq⟩
  · simp at h1
  · simp at hsq

/-- Every fundamental discriminant satisfies `3 ≤ D.natAbs`. -/
theorem IsFundamentalDiscriminant.three_le_natAbs {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    3 ≤ D.natAbs := by
  have := hD.ne_zero; have := hD.1; rcases hD.2 with ⟨h1, _⟩ | ⟨h4, h23, _⟩ <;> omega

/-- Every fundamental discriminant has `NeZero D.natAbs`. -/
theorem IsFundamentalDiscriminant.neZero_natAbs {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩

/-- The Kronecker symbol `(D / 2)` at the prime `2`, realized by `ZMod.χ₈ (D : ZMod 8)`. -/
@[expose]
def kroneckerTwo (D : ℤ) : ℤ := ZMod.χ₈ (D : ZMod 8)

/-- Explicit mod-`8` evaluation of `kroneckerTwo`. -/
theorem kroneckerTwo_eq_if (D : ℤ) :
    kroneckerTwo D = if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1 := by
  simpa [kroneckerTwo] using ZMod.χ₈_int_eq_if_mod_eight D

/-- The **Kronecker symbol** `(D / n)` for `D : ℤ` and `n : ℕ`. -/
@[expose]
def kroneckerSym (D : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then (if D.natAbs = 1 then 1 else 0)
  else kroneckerTwo D ^ (n.factorization 2) * jacobiSym D (ordCompl[2] n)

/-- Value of `kroneckerSym D 1`. -/
@[simp]
theorem kroneckerSym_one (D : ℤ) : kroneckerSym D 1 = 1 := by
  simp [kroneckerSym, jacobiSym.one_right]

/-- Complete multiplicativity of `kroneckerSym D` on all `ℕ` whenever `D.natAbs ≠ 1`. -/
theorem kroneckerSym_mul {D : ℤ} (hD : D.natAbs ≠ 1) (a b : ℕ) :
    kroneckerSym D (a * b) = kroneckerSym D a * kroneckerSym D b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [kroneckerSym, hD]
  · rcases eq_or_ne b 0 with rfl | hb
    · simp [kroneckerSym, hD]
    · unfold kroneckerSym
      simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte]
      rw [Nat.ordCompl_mul,
        jacobiSym.mul_right' D (Nat.ordCompl_pos 2 ha).ne' (Nat.ordCompl_pos 2 hb).ne',
        Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]; ring

/-- `kroneckerSym D n` takes values in `{-1, 0, 1}`. -/
theorem kroneckerSym_trichotomy (D : ℤ) (n : ℕ) :
    kroneckerSym D n = 0 ∨ kroneckerSym D n = 1 ∨ kroneckerSym D n = -1 := by
  unfold kroneckerSym; split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · have hp : kroneckerTwo D ^ n.factorization 2 = 0 ∨
        kroneckerTwo D ^ n.factorization 2 = 1 ∨ kroneckerTwo D ^ n.factorization 2 = -1 := by
      rcases (show kroneckerTwo D = 0 ∨ kroneckerTwo D = 1 ∨ kroneckerTwo D = -1 by
        rw [kroneckerTwo_eq_if]; split_ifs <;> simp) with h | h | h
      · rw [h]; rcases eq_or_ne (n.factorization 2) 0 with hk | hk <;> simp [hk, zero_pow]
      · simp [h]
      · rw [h]; rcases Nat.even_or_odd (n.factorization 2) with he | ho
        · exact Or.inr (Or.inl he.neg_one_pow)
        · exact Or.inr (Or.inr ho.neg_one_pow)
    rcases hp with h | h | h <;> rcases jacobiSym.trichotomy D (ordCompl[2] n) with j | j | j <;>
      simp [h, j]

/-- For odd `m` and nonzero `D ≡ 1 (mod 4)`, `J(D | m) = J(m | D.natAbs)`. -/
private theorem jacobiSym_disc_one_mod_four {D : ℤ} (hD0 : D ≠ 0) (hD4 : D % 4 = 1)
    {m : ℕ} (hm : Odd m) :
    jacobiSym D m = jacobiSym (m : ℤ) D.natAbs := by
  have hd_odd : Odd D.natAbs := by rw [Nat.odd_iff]; omega
  rcases lt_or_gt_of_ne hD0 with hneg | hpos
  · conv_lhs => rw [show D = -(D.natAbs : ℤ) by omega]
    rw [jacobiSym.neg _ hm, jacobiSym.quadratic_reciprocity hd_odd hm]
    have hq : (-1 : ℤ) ^ (D.natAbs / 2 * (m / 2)) = ZMod.χ₄ (m : ZMod 4) := by
      rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm), pow_mul,
        (show Odd (D.natAbs / 2) by rw [Nat.odd_iff]; omega).neg_one_pow]
    have hsq : ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (m : ZMod 4) = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; simp only [Nat.odd_iff.mp hm, Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hq, ← mul_assoc, hsq, one_mul]
  · conv_lhs => rw [show D = (D.natAbs : ℤ) by omega]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hm

private def discTwoMod (D : ℤ) : ℕ :=
  if D % 4 = 1 then 1 else if D % 8 = 0 then 8 else 4

private def discOddPart (D : ℤ) : ℕ :=
  D.natAbs / discTwoMod D

private def discTwoChar (D : ℤ) (n : ℕ) : ℤ :=
  if D % 4 = 1 then 1
  else if D % 8 = 0 then
    if D / 8 % 4 = 1 then ZMod.χ₈ (n : ZMod 8) else ZMod.χ₈' (n : ZMod 8)
  else ZMod.χ₄ (n : ZMod 4)

private theorem disc_decomp {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    discTwoMod D * discOddPart D = D.natAbs ∧ Odd (discOddPart D) ∧
      Squarefree (discOddPart D) := by
  unfold discOddPart discTwoMod
  rcases hD.2 with ⟨h1, hsq⟩ | ⟨h4, h23, hsq⟩
  · exact ⟨by simp [h1], by simp only [h1, ↓reduceIte, Nat.div_one, Nat.odd_iff]; omega,
      by simpa [h1] using Int.squarefree_natAbs.mpr hsq⟩
  · have hnot1 : D % 4 ≠ 1 := by omega
    have hsqQ : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsq
    simp only [hnot1, ↓reduceIte]
    rcases h23 with h2 | h3
    · simp only [show D % 8 = 0 by omega, ↓reduceIte]
      exact ⟨by omega, by rw [Nat.odd_iff]; omega, hsqQ.squarefree_of_dvd ⟨2, by omega⟩⟩
    · simp only [show D % 8 ≠ 0 by omega, ↓reduceIte]
      exact ⟨by omega, by rw [Nat.odd_iff]; omega,
        by rwa [show D.natAbs / 4 = (D / 4).natAbs by omega]⟩

private theorem kroneckerSym_eq_twoChar_mul_jacobi {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (n : ℕ) :
    kroneckerSym D n = discTwoChar D n * jacobiSym (n : ℤ) (discOddPart D) := by
  have hD0 := hD.ne_zero; have h3 := hD.three_le_natAbs; have hD1 : D.natAbs ≠ 1 := by omega
  rcases hD.2 with ⟨h1, _⟩ | ⟨h4, h23, _⟩
  · rw [show discTwoChar D n = 1 by simp [discTwoChar, h1], one_mul,
      show discOddPart D = D.natAbs by simp [discOddPart, discTwoMod, h1]]
    have hd_odd : Odd D.natAbs := by rw [Nat.odd_iff]; omega
    rcases eq_or_ne n 0 with rfl | hn
    · simp [kroneckerSym, hD1, jacobiSym.zero_left (by omega : 1 < D.natAbs)]
    · have h2 : kroneckerTwo D = jacobiSym 2 D.natAbs := by
        rw [jacobiSym.at_two hd_odd]
        rcases lt_or_gt_of_ne hD0 with hneg | hpos
        · conv_lhs => rw [show D = -(D.natAbs : ℤ) by omega]
          simp only [kroneckerTwo, Int.cast_neg, Int.cast_natCast]
          rw [show -(D.natAbs : ZMod 8) = (-1 : ZMod 8) * (D.natAbs : ZMod 8) by ring,
            map_mul, show ZMod.χ₈ (-1 : ZMod 8) = 1 by decide, one_mul]
        · conv_lhs => rw [show D = (D.natAbs : ℤ) by omega]
          simp [kroneckerTwo]
      have hom : Odd (ordCompl[2] n) :=
        Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two hn; omega)
      unfold kroneckerSym
      simp only [hn, ↓reduceIte, h2, jacobiSym_disc_one_mod_four hD0 h1 hom]
      conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left]
  · have hD2 : D % 2 = 0 := by omega
    have hnot1 : D % 4 ≠ 1 := by omega
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn_odd
    · have hL : kroneckerSym D (k + k) = 0 := by
        rcases eq_or_ne (k + k) 0 with h0 | hne0
        · simp [kroneckerSym, h0, hD1]
        · have hpos : 0 < (k + k).factorization 2 :=
            (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hne0).mp ⟨k, by ring⟩
          unfold kroneckerSym
          simp only [hne0, ↓reduceIte, kroneckerTwo_eq_if, hD2, zero_pow hpos.ne', zero_mul]
      have hR : discTwoChar D (k + k) = 0 := by
        unfold discTwoChar; simp only [hnot1, ↓reduceIte]
        split_ifs
        · rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [show (k + k) % 2 = 0 by omega]
        · rw [ZMod.χ₈'_nat_eq_if_mod_eight]; simp [show (k + k) % 2 = 0 by omega]
        · rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show (k + k) % 2 = 0 by omega]
      rw [hL, hR, zero_mul]
    · have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn_odd
      have hfac : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hn_odd; omega)
      rw [show kroneckerSym D n = jacobiSym D n by simp [kroneckerSym, hn0, hfac],
        ← jacobiSym.div_four_left h4 (Nat.odd_iff.mp hn_odd)]
      rcases h23 with h2 | h3'
      · have h8 : D % 8 = 0 := by omega
        rw [show discOddPart D = (D / 8).natAbs by
          simp only [discOddPart, discTwoMod, hnot1, h8, ↓reduceIte]; omega]
        unfold discTwoChar; simp only [hnot1, h8, ↓reduceIte]
        rcases (show D / 8 % 4 = 1 ∨ D / 8 % 4 = 3 by omega) with hq1 | hq3
        · simp only [hq1, ↓reduceIte]
          rw [show D / 4 = 2 * (D / 8) by omega, jacobiSym.mul_left, jacobiSym.at_two hn_odd,
            jacobiSym_disc_one_mod_four (by omega) hq1 hn_odd]
        · simp only [show D / 8 % 4 ≠ 1 by omega, ↓reduceIte]
          rw [show D / 4 = (-2) * (-(D / 8)) by omega, jacobiSym.mul_left,
            jacobiSym.at_neg_two hn_odd,
            jacobiSym_disc_one_mod_four (by omega) (by omega) hn_odd, Int.natAbs_neg]
      · have h8 : D % 8 ≠ 0 := by omega
        rw [show discOddPart D = (D / 4).natAbs by
          simp only [discOddPart, discTwoMod, hnot1, h8, ↓reduceIte]; omega]
        unfold discTwoChar; simp only [hnot1, h8, ↓reduceIte]
        have hq_odd : Odd (D / 4).natAbs := by rw [Nat.odd_iff]; omega
        rcases lt_or_gt_of_ne (by omega : D / 4 ≠ 0) with hneg | hpos
        · conv_lhs => rw [show D / 4 = -((D / 4).natAbs : ℤ) by omega]
          rw [jacobiSym.neg _ hn_odd,
            jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hn_odd]
        · conv_lhs => rw [show D / 4 = ((D / 4).natAbs : ℤ) by omega]
          rw [jacobiSym.quadratic_reciprocity hq_odd hn_odd,
            show (-1 : ℤ) ^ ((D / 4).natAbs / 2 * (n / 2)) = ZMod.χ₄ (n : ZMod 4) by
              rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn_odd), pow_mul,
                (show Odd ((D / 4).natAbs / 2) by rw [Nat.odd_iff]; omega).neg_one_pow]]

private theorem discTwoChar_mod {D : ℤ} (n : ℕ) :
    discTwoChar D (n % discTwoMod D) = discTwoChar D n := by
  unfold discTwoChar discTwoMod
  split_ifs
  · rfl
  · exact (ZMod.χ₈_nat_mod_eight n).symm
  · rw [ZMod.χ₈'_nat_eq_if_mod_eight, ZMod.χ₈'_nat_eq_if_mod_eight,
      Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8), Nat.mod_mod]
  · exact (ZMod.χ₄_nat_mod_four n).symm

/-- **Periodicity of `kroneckerSym D`**: `kroneckerSym D n` depends only on `n % D.natAbs`. -/
theorem kroneckerSym_mod_natAbs {D : ℤ} (hD : IsFundamentalDiscriminant D) (n : ℕ) :
    kroneckerSym D n = kroneckerSym D (n % D.natAbs) := by
  have hmul := (disc_decomp hD).1
  rw [kroneckerSym_eq_twoChar_mul_jacobi hD, kroneckerSym_eq_twoChar_mul_jacobi hD]
  congr 1
  · rw [← discTwoChar_mod n, ← discTwoChar_mod (n % D.natAbs),
      Nat.mod_mod_of_dvd n ⟨discOddPart D, hmul.symm⟩]
  · rw [jacobiSym.mod_left (n : ℤ), jacobiSym.mod_left ((n % D.natAbs : ℕ) : ℤ),
      ← Int.natCast_emod, ← Int.natCast_emod,
      Nat.mod_mod_of_dvd n ⟨discTwoMod D, by rw [mul_comm, hmul]⟩]

/-- `kroneckerSym D (D.natAbs - 1) = -1` if `D < 0` and `+1` if `D > 0`. -/
theorem kroneckerSym_natAbs_sub_one {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    kroneckerSym D (D.natAbs - 1) = if D < 0 then -1 else 1 := by
  have h3 := hD.three_le_natAbs; have ⟨hmul, hod, _⟩ := disc_decomp hD
  rw [kroneckerSym_eq_twoChar_mul_jacobi hD]
  have hmodd : ((D.natAbs - 1 : ℕ) : ℤ) % (discOddPart D : ℤ) = (-1 : ℤ) % (discOddPart D : ℤ) := by
    have hmulZ : (discOddPart D : ℤ) * (discTwoMod D : ℤ) = (D.natAbs : ℤ) := by
      rw [mul_comm]; exact_mod_cast hmul
    rw [show ((D.natAbs - 1 : ℕ) : ℤ) = (-1) + (discOddPart D : ℤ) * (discTwoMod D : ℤ) by omega,
      Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hmodd, jacobiSym.at_neg_one hod, ZMod.χ₄_nat_eq_if_mod_four]
  simp only [Nat.odd_iff.mp hod, Nat.one_ne_zero, ↓reduceIte]
  unfold discTwoChar discOddPart discTwoMod
  rcases hD.2 with ⟨h1, _⟩ | ⟨h4, h23, _⟩
  · simp only [h1, ↓reduceIte, Nat.div_one, one_mul]; split_ifs <;> omega
  · have hnot1 : D % 4 ≠ 1 := by omega
    simp only [hnot1, ↓reduceIte]
    rcases h23 with h2 | h3'
    · have h8 : D % 8 = 0 := by omega
      simp only [h8, ↓reduceIte,
        show ZMod.χ₈ ((D.natAbs - 1 : ℕ) : ZMod 8) = 1 by
          rw [ZMod.χ₈_nat_eq_if_mod_eight, show (D.natAbs - 1) % 2 = 1 by omega,
            show (D.natAbs - 1) % 8 = 7 by omega]; decide,
        show ZMod.χ₈' ((D.natAbs - 1 : ℕ) : ZMod 8) = -1 by
          rw [ZMod.χ₈'_nat_eq_if_mod_eight, show (D.natAbs - 1) % 2 = 1 by omega,
            show (D.natAbs - 1) % 8 = 7 by omega]; decide]
      split_ifs <;> omega
    · simp only [show D % 8 ≠ 0 by omega, ↓reduceIte,
        ZMod.χ₄_nat_three_mod_four (by omega : (D.natAbs - 1) % 4 = 3)]
      split_ifs <;> omega

/-- **Reflection symmetry of `kroneckerSym D`**: for fundamental `D` and `a < D.natAbs`,
`kroneckerSym D (D.natAbs - a) = (if D < 0 then -1 else 1) * kroneckerSym D a`. -/
theorem kroneckerSym_sub_eq_sign_mul {D : ℤ} (hD : IsFundamentalDiscriminant D) {a : ℕ}
    (ha : a < D.natAbs) :
    kroneckerSym D (D.natAbs - a) = (if D < 0 then -1 else 1) * kroneckerSym D a := by
  have hD1 : D.natAbs ≠ 1 := by have := hD.three_le_natAbs; omega
  have hmod : ((D.natAbs - 1) * a) % D.natAbs = (D.natAbs - a) % D.natAbs := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rw [show (D.natAbs - 1) * a = (D.natAbs - a) + D.natAbs * (a - 1) by
        zify [show 1 ≤ D.natAbs by omega, ha.le, show 1 ≤ a by omega]; ring,
        Nat.add_mul_mod_self_left]
  calc kroneckerSym D (D.natAbs - a)
      = kroneckerSym D (((D.natAbs - 1) * a) % D.natAbs) := by
        rw [kroneckerSym_mod_natAbs hD, hmod]
    _ = kroneckerSym D (D.natAbs - 1) * kroneckerSym D a := by
        rw [← kroneckerSym_mod_natAbs hD, kroneckerSym_mul hD1]
    _ = (if D < 0 then -1 else 1) * kroneckerSym D a := by rw [kroneckerSym_natAbs_sub_one hD]

/-- **Oddness of `kroneckerSym D`** for imaginary quadratic `D < 0`: `χ_D(|D| - a) = -χ_D(a)`. -/
theorem kroneckerSym_sub_eq_neg {D : ℤ} (hD : IsImagQuadDisc D) {a : ℕ} (ha : a < D.natAbs) :
    kroneckerSym D (D.natAbs - a) = -kroneckerSym D a := by
  rw [kroneckerSym_sub_eq_sign_mul hD.1 ha]; simp [hD.2]

/-- **Evenness of `kroneckerSym D`** for real quadratic `D > 0`: `χ_D(|D| - a) = χ_D(a)`. -/
theorem kroneckerSym_sub_eq_self {D : ℤ} (hD : IsFundamentalDiscriminant D) (hpos : 0 < D)
    {a : ℕ} (ha : a < D.natAbs) :
    kroneckerSym D (D.natAbs - a) = kroneckerSym D a := by
  rw [kroneckerSym_sub_eq_sign_mul hD ha]; simp [not_lt.mpr hpos.le]

/-- When `2 ∣ D.natAbs` and `D` is fundamental, `kroneckerSym D (D.natAbs / 2) = 0`. -/
theorem kroneckerSym_half_eq_zero {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (heven : Even D.natAbs) :
    kroneckerSym D (D.natAbs / 2) = 0 := by
  have h4 : D % 4 = 0 := by
    rcases hD.2 with ⟨h1, _⟩ | ⟨h0, _, _⟩
    · rcases heven with ⟨k, hk⟩; omega
    · exact h0
  have hhalf : D.natAbs / 2 ≠ 0 := by have := hD.three_le_natAbs; omega
  have hfac : 0 < (D.natAbs / 2).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hhalf).mp (by omega)
  unfold kroneckerSym
  simp only [hhalf, ↓reduceIte, kroneckerTwo_eq_if, show D % 2 = 0 by omega,
    zero_pow hfac.ne', zero_mul]

/-- For a fundamental discriminant `D`, `kroneckerSym D n = 0 ↔ ¬ Nat.Coprime n D.natAbs`. -/
theorem kroneckerSym_eq_zero_iff_not_coprime {D : ℤ} (hD : IsFundamentalDiscriminant D) (n : ℕ) :
    kroneckerSym D n = 0 ↔ ¬ Nat.Coprime n D.natAbs := by
  have ⟨hmul, hod, _⟩ := disc_decomp hD
  have : NeZero (discOddPart D) := ⟨by rcases hod with ⟨k, hk⟩; omega⟩
  rw [kroneckerSym_eq_twoChar_mul_jacobi hD, mul_eq_zero, jacobiSym.eq_zero_iff_not_coprime,
    Int.gcd_natCast_natCast, ← hmul, Nat.coprime_mul_iff_right, not_and_or, Nat.Coprime]
  have hcop2 : ¬ Nat.Coprime n 2 ↔ n % 2 = 0 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, not_not,
      Nat.dvd_iff_mod_eq_zero]
  suffices discTwoChar D n = 0 ↔ ¬ Nat.Coprime n (discTwoMod D) by rw [this]
  unfold discTwoChar discTwoMod; split_ifs
  · simp
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, show (8 : ℕ) = 2 ^ 3 by norm_num,
      Nat.coprime_pow_right_iff (by norm_num), hcop2]; split_ifs <;> simp_all
  · rw [ZMod.χ₈'_nat_eq_if_mod_eight, show (8 : ℕ) = 2 ^ 3 by norm_num,
      Nat.coprime_pow_right_iff (by norm_num), hcop2]; split_ifs <;> simp_all
  · rw [ZMod.χ₄_nat_eq_if_mod_four, show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.coprime_pow_right_iff (by norm_num), hcop2]; split_ifs <;> simp_all

/-- The complex-valued **Kronecker Dirichlet character** `χ_D : DirichletCharacter ℂ D.natAbs`. -/
@[expose]
def kroneckerDirichletChar (D : ℤ) (hD : IsFundamentalDiscriminant D) :
    DirichletCharacter ℂ D.natAbs where
  toFun a := (kroneckerSym D a.val : ℂ)
  map_one' := by
    have := hD.three_le_natAbs; rw [ZMod.val_one'' (by omega), kroneckerSym_one, Int.cast_one]
  map_mul' a b := by
    have hD1 : D.natAbs ≠ 1 := by have := hD.three_le_natAbs; omega
    have : NeZero D.natAbs := hD.neZero_natAbs
    rw [ZMod.val_mul, ← kroneckerSym_mod_natAbs hD, kroneckerSym_mul hD1, Int.cast_mul]
  map_nonunit' a ha := by
    have : NeZero D.natAbs := hD.neZero_natAbs
    rw [(kroneckerSym_eq_zero_iff_not_coprime hD a.val).mpr fun hcop ↦
      ha (by simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val D.natAbs).mpr hcop),
      Int.cast_zero]

/-- Evaluation of `kroneckerDirichletChar D hD` on `n : ℕ`. -/
theorem kroneckerDirichletChar_natCast {D : ℤ} (hD : IsFundamentalDiscriminant D) (n : ℕ) :
    kroneckerDirichletChar D hD (n : ZMod D.natAbs) = (kroneckerSym D n : ℂ) := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  change (kroneckerSym D (n : ZMod D.natAbs).val : ℂ) = _
  rw [ZMod.val_natCast, ← kroneckerSym_mod_natAbs hD]

/-- `kroneckerDirichletChar D hD` is a quadratic character. -/
theorem kroneckerDirichletChar_isQuadratic {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    (kroneckerDirichletChar D hD).IsQuadratic := fun a ↦ by
  change (kroneckerSym D a.val : ℂ) = 0 ∨ (kroneckerSym D a.val : ℂ) = 1 ∨
    (kroneckerSym D a.val : ℂ) = -1
  rcases kroneckerSym_trichotomy D a.val with h | h | h <;> simp [h]

private theorem kroneckerDirichletChar_neg_one {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    kroneckerDirichletChar D hD (-1) = ((if D < 0 then -1 else 1 : ℤ) : ℂ) := by
  have : NeZero D.natAbs := hD.neZero_natAbs; have h3 := hD.three_le_natAbs
  rw [show (-1 : ZMod D.natAbs) = ((D.natAbs - 1 : ℕ) : ZMod D.natAbs) by
      rw [Nat.cast_sub (by omega : 1 ≤ D.natAbs), ZMod.natCast_self, zero_sub, Nat.cast_one],
    kroneckerDirichletChar_natCast, kroneckerSym_natAbs_sub_one hD]

/-- For `D < 0`, `kroneckerDirichletChar D hD` is an odd Dirichlet character. -/
theorem kroneckerDirichletChar_odd {D : ℤ} (hD : IsImagQuadDisc D) :
    (kroneckerDirichletChar D hD.1).Odd := by
  rw [DirichletCharacter.Odd, kroneckerDirichletChar_neg_one hD.1]; simp [hD.2]

/-- For `D > 0`, `kroneckerDirichletChar D hD` is an even Dirichlet character. -/
theorem kroneckerDirichletChar_even {D : ℤ} (hD : IsFundamentalDiscriminant D) (hpos : 0 < D) :
    (kroneckerDirichletChar D hD).Even := by
  rw [DirichletCharacter.Even, kroneckerDirichletChar_neg_one hD]; simp [not_lt.mpr hpos.le]

private theorem exists_primitivity_unit {D : ℤ} (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hpD : p ∣ D.natAbs) :
    ∃ u : ℕ, Nat.Coprime u D.natAbs ∧ u ≡ 1 [MOD D.natAbs / p] ∧ kroneckerSym D u = -1 := by
  have ⟨hmul, hod, hsq⟩ := disc_decomp hD
  have h2nd : ¬ 2 ∣ discOddPart D := by have := Nat.odd_iff.mp hod; omega
  have cop_mod : ∀ {x y m : ℕ}, x ≡ y [MOD m] → Nat.Coprime y m → Nat.Coprime x m :=
    fun hxy hy ↦ by rwa [Nat.Coprime, hxy.gcd_eq]
  have jac_one : ∀ {x m : ℕ}, x ≡ 1 [MOD m] → jacobiSym (x : ℤ) m = 1 := fun {x _} hx ↦ by
    rw [jacobiSym.mod_left (x : ℤ), ← Int.natCast_emod, hx, Int.natCast_emod, Nat.cast_one,
      ← jacobiSym.mod_left (1 : ℤ), jacobiSym.one_left]
  rcases eq_or_ne p 2 with rfl | hp2
  · have hnot1 : D % 4 ≠ 1 := fun h1 ↦
      (Nat.not_even_iff_odd.mpr (by rw [Nat.odd_iff]; omega : Odd D.natAbs))
        (even_iff_two_dvd.mpr hpD)
    have hcop2d : Nat.Coprime 2 (discOddPart D) := Nat.prime_two.coprime_iff_not_dvd.mpr h2nd
    have hcop_2_d : Nat.Coprime (discTwoMod D) (discOddPart D) := by
      unfold discTwoMod; simp only [hnot1, ↓reduceIte]; split_ifs
      · simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using hcop2d.pow_left 3
      · simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2d.pow_left 2
    let r : ℕ := if D % 8 = 0 then 5 else 3
    obtain ⟨u, hu2, hud⟩ := Nat.chineseRemainder hcop_2_d r 1
    have hucop_d := cop_mod hud (Nat.coprime_one_left _)
    by_cases h8 : D % 8 = 0
    · have htm : discTwoMod D = 8 := by simp [discTwoMod, hnot1, h8]
      have hu8 : u ≡ 5 [MOD 8] := by simpa [htm, r, h8] using hu2
      have hu8e : u % 8 = 5 := hu8
      refine ⟨u, by rw [← hmul, htm]; exact (cop_mod hu8 (by decide)).mul_right hucop_d, ?_, ?_⟩
      · rw [show D.natAbs / 2 = 4 * discOddPart D by rw [← hmul, htm]; omega]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (by
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2d.pow_left 2)).mp
          ⟨(hu8.of_dvd (by decide : 4 ∣ 8)).trans (by decide), hud⟩
      · rw [kroneckerSym_eq_twoChar_mul_jacobi hD, jac_one hud, mul_one]
        unfold discTwoChar; simp only [hnot1, h8, ↓reduceIte]; split_ifs
        · rw [ZMod.χ₈_nat_mod_eight, hu8e]; decide
        · rw [ZMod.χ₈'_nat_eq_if_mod_eight, show u % 2 = 1 by omega, hu8e]; decide
    · have htm : discTwoMod D = 4 := by simp [discTwoMod, hnot1, h8]
      have hu4 : u ≡ 3 [MOD 4] := by simpa [htm, r, h8] using hu2
      have hu4e : u % 4 = 3 := hu4
      refine ⟨u, by rw [← hmul, htm]; exact (cop_mod hu4 (by decide)).mul_right hucop_d, ?_, ?_⟩
      · rw [show D.natAbs / 2 = 2 * discOddPart D by rw [← hmul, htm]; omega]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2d).mp
          ⟨(hu4.of_dvd (by decide : 2 ∣ 4)).trans (by decide), hud⟩
      · rw [kroneckerSym_eq_twoChar_mul_jacobi hD, jac_one hud, mul_one]
        unfold discTwoChar; simp only [hnot1, h8, ↓reduceIte]
        rw [ZMod.χ₄_nat_mod_four, hu4e]; decide
  · have hp_not_two : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hcop_p_tm : Nat.Coprime p (discTwoMod D) := by
      unfold discTwoMod; split_ifs
      · exact Nat.coprime_one_right _
      · exact (hp.coprime_iff_not_dvd.mpr hp_not_two).pow_right 3
      · exact (hp.coprime_iff_not_dvd.mpr hp_not_two).pow_right 2
    have hpd : p ∣ discOddPart D := by rw [← hmul] at hpD; exact hcop_p_tm.dvd_of_dvd_mul_left hpD
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨w, hw⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (fun h2 ↦ by rw [ZMod.ringChar_zmod_n] at h2; exact hp2 h2)
    have hr : jacobiSym (w.val : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym p (w.val : ℤ), legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hw
    have hcop_p_m : Nat.Coprime p (D.natAbs / p) := hp.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦
      hp.not_isUnit (hsq p ((hcop_p_tm.mul_left hcop_p_tm).dvd_of_dvd_mul_left
        ⟨t, by rw [hmul, ← Nat.mul_div_cancel' hpD, ht]; ring⟩))
    obtain ⟨u, hu_p, hu_m⟩ := Nat.chineseRemainder hcop_p_m w.val 1
    have hrcop : Nat.Coprime w.val p := by
      have : NeZero p := ⟨hp.ne_zero⟩
      have h := (jacobiSym.eq_zero_iff_not_coprime (a := (w.val : ℤ)) (b := p)).not.mp
        (by rw [hr]; decide)
      rwa [not_not, Int.gcd_natCast_natCast] at h
    refine ⟨u, by rw [← Nat.mul_div_cancel' hpD]; exact
      (cop_mod hu_p hrcop).mul_right (cop_mod hu_m (Nat.coprime_one_left _)), hu_m, ?_⟩
    rw [kroneckerSym_eq_twoChar_mul_jacobi hD]
    have htm_dvd : discTwoMod D ∣ D.natAbs / p := by
      rcases hpd with ⟨q, hq⟩
      exact ⟨q, Nat.eq_of_mul_eq_mul_left hp.pos
        (by rw [Nat.mul_div_cancel' hpD, ← hmul, hq]; ring)⟩
    have htc1 : discTwoChar D u = 1 := by
      rw [← discTwoChar_mod u, hu_m.of_dvd htm_dvd]
      unfold discTwoChar discTwoMod; split_ifs <;> decide
    have hdp_pos : discOddPart D / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (by rcases hod with ⟨k, hk⟩; omega)) hpd)
        hp.pos).ne'
    have hdp_dvd : discOddPart D / p ∣ D.natAbs / p :=
      ⟨discTwoMod D, Nat.eq_of_mul_eq_mul_left hp.pos (by
        rw [Nat.mul_div_cancel' hpD, ← hmul, ← mul_assoc, Nat.mul_div_cancel' hpd, mul_comm])⟩
    rw [htc1, one_mul, ← Nat.mul_div_cancel' hpd,
      jacobiSym.mul_right' (u : ℤ) hp.ne_zero hdp_pos, jac_one (hu_m.of_dvd hdp_dvd), mul_one,
      jacobiSym.mod_left (u : ℤ) p, ← Int.natCast_emod, hu_p, Int.natCast_emod,
      ← jacobiSym.mod_left (w.val : ℤ) p, hr]

/-- **Primitivity of the Kronecker character**: for every fundamental discriminant `D`,
`kroneckerDirichletChar D hD` is primitive (`conductor = D.natAbs`). -/
theorem kroneckerDirichletChar_isPrimitive {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    (kroneckerDirichletChar D hD).IsPrimitive := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  rw [DirichletCharacter.isPrimitive_def]
  set f := (kroneckerDirichletChar D hD).conductor
  have hfdvd : f ∣ D.natAbs := DirichletCharacter.conductor_dvd_level _
  refine le_antisymm (Nat.le_of_dvd (NeZero.pos _) hfdvd) ?_
  by_contra hlt; push Not at hlt
  have hfpos : 0 < f := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _)
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by
    have := Nat.mul_div_cancel' hfdvd; nlinarith [hfpos] : 1 < D.natAbs / f).ne'
  have hpD : p ∣ D.natAbs := dvd_trans hpq (Nat.div_dvd_of_dvd hfdvd)
  have hf_dvd_div : f ∣ D.natAbs / p := by
    rcases hpq with ⟨t, ht⟩
    exact ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos (by
      rw [Nat.mul_div_cancel' hpD, ← Nat.mul_div_cancel' hfdvd, ht]; ring)⟩
  obtain ⟨u, hucop, hum, hukron⟩ := exists_primitivity_unit hD hp hpD
  have hker := ((kroneckerDirichletChar D hD).factorsThrough_iff_ker_unitsMap hfdvd).mp
    (DirichletCharacter.factorsThrough_conductor _)
  have hu_unit : IsUnit (u : ZMod D.natAbs) := (ZMod.isUnit_iff_coprime u D.natAbs).mpr hucop
  have hmem : hu_unit.unit ∈ (ZMod.unitsMap hfdvd).ker := by
    rw [MonoidHom.mem_ker]; apply Units.ext
    change ZMod.castHom hfdvd (ZMod f) (u : ZMod D.natAbs) = 1
    rw [map_natCast, ← Nat.cast_one (R := ZMod f), ZMod.natCast_eq_natCast_iff]
    exact hum.of_dvd hf_dvd_div
  have hval1 : kroneckerDirichletChar D hD (u : ZMod D.natAbs) = 1 := by
    rw [DirichletCharacter.toUnitHom_eq_char' _ hu_unit, hker hmem, Units.val_one]
  rw [kroneckerDirichletChar_natCast, hukron] at hval1; norm_num at hval1

/-- Every fundamental discriminant's Kronecker character is nontrivial (`χ_D ≠ 1`). -/
theorem kroneckerDirichletChar_ne_one {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    kroneckerDirichletChar D hD ≠ 1 := fun h1 ↦ by
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hprim := kroneckerDirichletChar_isPrimitive hD
  rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
  have := hD.three_le_natAbs; omega

private theorem sum_zmod_eq_Ico {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (g : ZMod N → α) (hg0 : g 0 = 0) :
    ∑ j : ZMod N, g j = ∑ a ∈ Finset.Ico 1 N, g (a : ZMod N) := by
  have hr : ∑ j : ZMod N, g j = ∑ a ∈ Finset.range N, g (a : ZMod N) :=
    (Finset.sum_bij (fun (a : ℕ) _ ↦ (a : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ ha₁ _ ha₂ heq ↦ by
        have h1 := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at h1)
      (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
      (fun _ _ ↦ rfl)).symm
  have hNpos : 0 < N := NeZero.pos N
  rw [hr, show Finset.range N = insert 0 (Finset.Ico 1 N) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), Nat.cast_zero, hg0, zero_add]

/-- **Orthogonality / zero-sum identity**: `∑_{a = 1}^{|D| - 1} χ_D(a) = 0`. -/
theorem sum_kroneckerSym_eq_zero {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    ∑ a ∈ Finset.Ico 1 D.natAbs, (kroneckerSym D a : ℝ) = 0 := by
  have : NeZero D.natAbs := hD.neZero_natAbs; have h3 := hD.three_le_natAbs
  have hsumC : ∑ x : ZMod D.natAbs, kroneckerDirichletChar D hD x = 0 :=
    MulChar.sum_eq_zero_of_ne_one (kroneckerDirichletChar_ne_one hD)
  rw [sum_zmod_eq_Ico _ ((kroneckerDirichletChar D hD).map_zero' (by omega))] at hsumC
  simpa [kroneckerDirichletChar_natCast hD] using congrArg Complex.re hsumC

end KroneckerCharacter

/-! ### 2. Dirichlet Class Number Sum `L(0, χ_D)` and Non-Vanishing -/

section DirichletLZero

/-- The **Dirichlet class number sum** `L(0, χ) = -(1 / N) ∑_{a = 1}^{N - 1} a χ(a)`. -/
@[expose]
def dirichletLZero (N : ℕ) (χ : ℕ → ℤ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ a ∈ Finset.Ico 1 N, (a : ℝ) * (χ a : ℝ)

/-- The quadratic Dirichlet `L`-value `L(0, χ_D)` at `s = 0` for discriminant `D`. -/
@[expose]
def quadDirichletLZero (D : ℤ) : ℝ :=
  dirichletLZero D.natAbs (kroneckerSym D)

/-- **Half-range pairing lemma** on `Ico 1 N`: if `f (N / 2) = 0` for even `N`, then
`∑_{a = 1}^{N - 1} f a = ∑_{a = 1}^{⌊(N - 1)/2⌋} (f a + f (N - a))`. -/
theorem sum_Ico_eq_half_range_add {N : ℕ} (f : ℕ → ℝ) (hmid : Even N → f (N / 2) = 0) :
    ∑ a ∈ Finset.Ico 1 N, f a =
      ∑ a ∈ Finset.Ico 1 ((N - 1) / 2 + 1), (f a + f (N - a)) := by
  set M := (N - 1) / 2
  have hcompl_eq :
      ∑ a ∈ Finset.Ico 1 (M + 1), f (N - a) = ∑ b ∈ Finset.Ico (N - M) N, f b :=
    Finset.sum_bij (fun a _ ↦ N - a) (fun _ ha ↦ by rw [Finset.mem_Ico] at ha ⊢; omega)
      (fun _ ha₁ _ ha₂ _ ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb ↦ by
        rw [Finset.mem_Ico] at hb; exact ⟨N - b, Finset.mem_Ico.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_add_distrib, hcompl_eq]
  rcases Nat.even_or_odd N with hev | hodd
  · rcases eq_or_ne N 0 with rfl | hN0
    · simp [M]
    · have hM : M + 1 = N / 2 := by rcases hev with ⟨k, rfl⟩; omega
      have hNM : N - M = N / 2 + 1 := by rcases hev with ⟨k, rfl⟩; omega
      rw [show Finset.Ico 1 N = Finset.Ico 1 (N / 2) ∪ ({N / 2} ∪ Finset.Ico (N / 2 + 1) N) by
            ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at h1 h2; omega),
        Finset.sum_union (by rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega),
        Finset.sum_singleton, hmid hev, zero_add, ← hNM, ← hM]
  · have hNM : M + 1 = N - M := by rcases hodd with ⟨k, rfl⟩; omega
    rw [show Finset.Ico 1 N = Finset.Ico 1 (M + 1) ∪ Finset.Ico (N - M) N by
          ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [Finset.mem_Ico] at h1 h2; omega)]

/-- **Half-range formula for `dirichletLZero`**: for any odd weight `χ`,
`L(0, χ) = (1 / N) ∑_{a = 1}^{⌊(N - 1)/2⌋} (N - 2a) χ(a)`. -/
theorem dirichletLZero_eq_half_range {N : ℕ} {χ : ℕ → ℤ}
    (hodd : ∀ a, 1 ≤ a → a < N → χ (N - a) = -χ a)
    (hmid : Even N → χ (N / 2) = 0) :
    dirichletLZero N χ =
      (1 / (N : ℝ)) * ∑ a ∈ Finset.Ico 1 ((N - 1) / 2 + 1),
        ((N : ℝ) - 2 * (a : ℝ)) * (χ a : ℝ) := by
  unfold dirichletLZero
  rw [sum_Ico_eq_half_range_add (fun a ↦ (a : ℝ) * (χ a : ℝ)) (fun hev ↦ by simp [hmid hev]),
    neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha
  have haN : a < N := by omega
  rw [hodd a ha.1 haN, Nat.cast_sub haN.le, Int.cast_neg]; ring

/-- **Hurwitz-at-`0` representation**: when `∑_{a = 1}^{N - 1} χ(a) = 0`,
`L(0, χ) = ∑_{a = 1}^{N - 1} χ(a) (1 / 2 - a / N)`. -/
theorem dirichletLZero_eq_half_sub_sum {N : ℕ} {χ : ℕ → ℤ}
    (hsum : ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) = 0) :
    dirichletLZero N χ =
      ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) * (1 / 2 - (a : ℝ) / (N : ℝ)) := by
  have h1 : ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) * (1 / 2 - (a : ℝ) / (N : ℝ)) =
      (1 / 2) * (∑ a ∈ Finset.Ico 1 N, (χ a : ℝ)) -
        (1 / (N : ℝ)) * ∑ a ∈ Finset.Ico 1 N, (a : ℝ) * (χ a : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, hsum, mul_zero, zero_sub, dirichletLZero, neg_mul]

/-- **Even-character vanishing of `dirichletLZero`**: for any even zero-sum weight `χ`,
`L(0, χ) = 0`. -/
theorem dirichletLZero_eq_zero_of_even {N : ℕ} {χ : ℕ → ℤ}
    (heven : ∀ a, 1 ≤ a → a < N → χ (N - a) = χ a)
    (hsum : ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) = 0) :
    dirichletLZero N χ = 0 := by
  unfold dirichletLZero
  have hrev : ∑ a ∈ Finset.Ico 1 N, (a : ℝ) * (χ a : ℝ) =
      ∑ a ∈ Finset.Ico 1 N, ((N - a : ℕ) : ℝ) * (χ (N - a) : ℝ) :=
    Finset.sum_bij (fun a _ ↦ N - a) (fun _ ha ↦ by rw [Finset.mem_Ico] at ha ⊢; omega)
      (fun _ ha₁ _ ha₂ _ ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb ↦ by
        rw [Finset.mem_Ico] at hb; exact ⟨N - b, Finset.mem_Ico.mpr (by omega), by omega⟩)
      (fun _ ha ↦ by rw [Finset.mem_Ico] at ha; rw [Nat.sub_sub_self ha.2.le])
  have h2 : 2 * ∑ a ∈ Finset.Ico 1 N, (a : ℝ) * (χ a : ℝ) =
      (N : ℝ) * ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) := by
    rw [two_mul]; nth_rw 2 [hrev]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [Finset.mem_Ico] at ha; rw [heven a ha.1 ha.2, Nat.cast_sub ha.2.le]; ring
  rw [hsum, mul_zero] at h2
  rw [show ∑ a ∈ Finset.Ico 1 N, (a : ℝ) * (χ a : ℝ) = 0 by linarith, mul_zero]

/-- For every real quadratic fundamental discriminant `D > 0`, `quadDirichletLZero D = 0`. -/
theorem quadDirichletLZero_eq_zero_of_pos {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (hpos : 0 < D) : quadDirichletLZero D = 0 :=
  dirichletLZero_eq_zero_of_even
    (fun _ _ ha ↦ kroneckerSym_sub_eq_self hD hpos ha) (sum_kroneckerSym_eq_zero hD)

/-- **Analytic non-vanishing at `s = 0`**: for every imaginary quadratic fundamental discriminant
`D < 0`, Mathlib's `DirichletCharacter.LFunction (kroneckerDirichletChar D hD.1) 0` is nonzero. -/
theorem LFunction_kronecker_zero_ne_zero {D : ℤ} (hD : IsImagQuadDisc D) [NeZero D.natAbs] :
    DirichletCharacter.LFunction (kroneckerDirichletChar D hD.1) 0 ≠ 0 := by
  set χ := kroneckerDirichletChar D hD.1
  have hprim : χ.IsPrimitive := kroneckerDirichletChar_isPrimitive hD.1
  have hq : χ.IsQuadratic := kroneckerDirichletChar_isQuadratic hD.1
  have hinv : χ⁻¹ = χ := by
    ext u; rw [MulChar.inv_apply_eq_inv']; rcases hq (u : ZMod D.natAbs) with h | h | h <;> simp [h]
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0
      (Or.inr (by have := hD.1.three_le_natAbs; omega)),
    (kroneckerDirichletChar_odd hD).gammaFactor_def, zero_add, Complex.Gammaℝ_one, div_one]
  have hfe := hprim.completedLFunction_one_sub 1; rw [sub_self, hinv] at hfe; rw [hfe]
  have hcomp1 : DirichletCharacter.completedLFunction χ 1 ≠ 0 := fun hc0 ↦
    DirichletCharacter.LFunction_apply_one_ne_zero (kroneckerDirichletChar_ne_one hD.1) (by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero),
        hc0, zero_div])
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs))))
    (DirichletCharacter.rootNumber_ne_zero hprim)) hcomp1

end DirichletLZero

/-! ### 3. Lerch Hurwitz Zeta Derivative and Exact Euler Reflection Pairing -/

section LerchAndReflection

/-- **Lerch's Hurwitz zeta derivative at `s = 0`** (Lerch 1897):
`ζ'(0, x) = log Γ(x) - (1 / 2) log (2π)` for `x > 0`. -/
@[expose]
def lerchHurwitzZetaDerivZero (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x) - (1 / 2) * Real.log (2 * Real.pi)

/-- Normalization at `x = 1`: `ζ'(0, 1) = -(1 / 2) log (2π)`. -/
@[simp]
theorem lerchHurwitzZetaDerivZero_one :
    lerchHurwitzZetaDerivZero 1 = -(1 / 2) * Real.log (2 * Real.pi) := by
  simp [lerchHurwitzZetaDerivZero, Real.Gamma_one]

/-- **Shift recurrence** for `ζ'(0, x)` (`x > 0`): `ζ'(0, x + 1) = ζ'(0, x) + log x`. -/
theorem lerchHurwitzZetaDerivZero_add_one {x : ℝ} (hx : 0 < x) :
    lerchHurwitzZetaDerivZero (x + 1) = lerchHurwitzZetaDerivZero x + Real.log x := by
  unfold lerchHurwitzZetaDerivZero
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']; ring

/-- Pointwise Euler reflection sum for `log Γ(x) + log Γ(1 - x)` on `(0, 1)`. -/
theorem log_Gamma_add_log_Gamma_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (Real.Gamma x) + Real.log (Real.Gamma (1 - x)) =
      Real.log Real.pi - Real.log (Real.sin (Real.pi * x)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hlog := congrArg Real.log (Real.Gamma_mul_Gamma_one_sub x)
  rwa [Real.log_mul (Real.Gamma_pos_of_pos hx0).ne' (Real.Gamma_pos_of_pos h1x).ne',
    Real.log_div Real.pi_pos.ne' hsin.ne'] at hlog

/-- Pointwise Euler reflection difference for `log Γ(x) - log Γ(1 - x)` on `(0, 1)`. -/
private theorem log_Gamma_sub_log_Gamma_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (Real.Gamma x) - Real.log (Real.Gamma (1 - x)) =
      2 * Real.log (Real.Gamma x) - Real.log Real.pi + Real.log (Real.sin (Real.pi * x)) := by
  linarith [log_Gamma_add_log_Gamma_one_sub hx0 hx1]

/-- **Euler reflection identity for `ζ'(0, x)`**: for `0 < x < 1`,
`ζ'(0, x) + ζ'(0, 1 - x) = -log (2 sin (π x))`. -/
theorem lerchHurwitzZetaDerivZero_add_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    lerchHurwitzZetaDerivZero x + lerchHurwitzZetaDerivZero (1 - x) =
      -Real.log (2 * Real.sin (Real.pi * x)) := by
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  unfold lerchHurwitzZetaDerivZero
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_mul two_ne_zero hsin.ne']
  linarith [log_Gamma_add_log_Gamma_one_sub hx0 hx1]

/-- **Legendre duplication identity for `ζ'(0, x)`**: for `x > 0`,
`ζ'(0, x) + ζ'(0, x + 1 / 2) = ζ'(0, 2 x) + (1 / 2 - 2 x) log 2`. -/
theorem lerchHurwitzZetaDerivZero_add_half {x : ℝ} (hx : 0 < x) :
    lerchHurwitzZetaDerivZero x + lerchHurwitzZetaDerivZero (x + 1 / 2) =
      lerchHurwitzZetaDerivZero (2 * x) + (1 / 2 - 2 * x) * Real.log 2 := by
  have hx2 : 0 < 2 * x := by positivity
  have hxh : 0 < x + 1 / 2 := by positivity
  have hlog := congrArg Real.log (Real.Gamma_mul_Gamma_add_half_of_pos hx)
  rw [Real.log_mul (Real.Gamma_pos_of_pos hx).ne' (Real.Gamma_pos_of_pos hxh).ne',
    Real.log_mul (mul_pos (Real.Gamma_pos_of_pos hx2) (Real.rpow_pos_of_pos two_pos _)).ne'
      (Real.sqrt_pos.mpr Real.pi_pos).ne',
    Real.log_mul (Real.Gamma_pos_of_pos hx2).ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.log_rpow two_pos, Real.log_sqrt Real.pi_pos.le] at hlog
  unfold lerchHurwitzZetaDerivZero; rw [Real.log_mul two_ne_zero Real.pi_ne_zero]; linarith

/-- **Convexity** of `lerchHurwitzZetaDerivZero` on `(0, ∞)`. -/
theorem convexOn_lerchHurwitzZetaDerivZero :
    ConvexOn ℝ (Set.Ioi 0) lerchHurwitzZetaDerivZero :=
  (Real.convexOn_log_Gamma.add
    (convexOn_const (-(1 / 2) * Real.log (2 * Real.pi)) (convex_Ioi (0 : ℝ)))).congr
    fun _ _ ↦ by simp only [Pi.add_apply, Function.comp_apply, lerchHurwitzZetaDerivZero]; ring

/-- The **Lerch weighted logarithmic Gamma sum** `∑_{a = 1}^{N - 1} χ(a) log Γ(a / N)`. -/
@[expose]
def lerchLogGammaSum (N : ℕ) (χ : ℕ → ℤ) : ℝ :=
  ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) * Real.log (Real.Gamma ((a : ℝ) / (N : ℝ)))

/-- **Exact Euler reflection pairing for odd weights**:
`∑_{a = 1}^{N - 1} χ(a) log Γ(a / N) =`
`∑_{a = 1}^{⌊(N - 1)/2⌋} χ(a) (2 log Γ(a / N) - log π + log sin (π a / N))`. -/
theorem lerchLogGammaSum_eq_half_range_reflection {N : ℕ} {χ : ℕ → ℤ}
    (hodd : ∀ a, 1 ≤ a → a < N → χ (N - a) = -χ a) (hmid : Even N → χ (N / 2) = 0) :
    lerchLogGammaSum N χ =
      ∑ a ∈ Finset.Ico 1 ((N - 1) / 2 + 1),
        (χ a : ℝ) * (2 * Real.log (Real.Gamma ((a : ℝ) / (N : ℝ))) -
          Real.log Real.pi + Real.log (Real.sin (Real.pi * ((a : ℝ) / (N : ℝ))))) := by
  unfold lerchLogGammaSum
  rw [sum_Ico_eq_half_range_add
    (fun a ↦ (χ a : ℝ) * Real.log (Real.Gamma ((a : ℝ) / (N : ℝ)))) (fun h ↦ by simp [hmid h])]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha; have haN : a < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hodd a ha.1 haN, Int.cast_neg, Nat.cast_sub haN.le, sub_div, div_self hNpos.ne', neg_mul,
    ← sub_eq_add_neg, ← mul_sub,
    log_Gamma_sub_log_Gamma_one_sub (div_pos (Nat.cast_pos.mpr (by omega)) hNpos)
      ((div_lt_one hNpos).mpr (Nat.cast_lt.mpr haN))]

/-- **Even-character collapse of the weighted `log Γ` sum**: for even weights `χ`, all `log Γ`
terms cancel via Euler reflection, leaving a pure sine sum. -/
theorem lerchLogGammaSum_eq_half_range_sin_of_even {N : ℕ} {χ : ℕ → ℤ}
    (heven : ∀ a, 1 ≤ a → a < N → χ (N - a) = χ a) (hmid : Even N → χ (N / 2) = 0) :
    lerchLogGammaSum N χ =
      ∑ a ∈ Finset.Ico 1 ((N - 1) / 2 + 1),
        (χ a : ℝ) * (Real.log Real.pi - Real.log (Real.sin (Real.pi * ((a : ℝ) / (N : ℝ))))) := by
  unfold lerchLogGammaSum
  rw [sum_Ico_eq_half_range_add
    (fun a ↦ (χ a : ℝ) * Real.log (Real.Gamma ((a : ℝ) / (N : ℝ)))) (fun h ↦ by simp [hmid h])]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha; have haN : a < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [heven a ha.1 haN, Nat.cast_sub haN.le, sub_div, div_self hNpos.ne', ← mul_add,
    log_Gamma_add_log_Gamma_one_sub (div_pos (Nat.cast_pos.mpr (by omega)) hNpos)
      ((div_lt_one hNpos).mpr (Nat.cast_lt.mpr haN))]

end LerchAndReflection

/-! ### 4. Lerch `L'(0, χ_D)` Identity, Mathlib `LFunction` Bridge, and Chowla–Selberg Period -/

section ChowlaSelbergPeriodSection

/-- The **Lerch–Kronecker derivative** `L'(0, χ)`:
`L'(0, χ) = -(log N) L(0, χ) + ∑_{a = 1}^{N - 1} χ(a) ζ'(0, a / N)`. -/
@[expose]
def dirichletLDerivZero (N : ℕ) (χ : ℕ → ℤ) : ℝ :=
  -(Real.log (N : ℝ)) * dirichletLZero N χ +
    ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) * lerchHurwitzZetaDerivZero ((a : ℝ) / (N : ℝ))

/-- The quadratic Dirichlet `L`-derivative `L'(0, χ_D)` at `s = 0`. -/
@[expose]
def quadDirichletLDerivZero (D : ℤ) : ℝ :=
  dirichletLDerivZero D.natAbs (kroneckerSym D)

/-- The logarithmic derivative `L'(0, χ_D) / L(0, χ_D)` at `s = 0`. -/
@[expose]
def quadLogDerivZero (D : ℤ) : ℝ :=
  quadDirichletLDerivZero D / quadDirichletLZero D

/-- **Cancellation of `-(1 / 2) log (2π)` in `L'(0, χ)`** when `∑_{a = 1}^{N - 1} χ(a) = 0`. -/
theorem dirichletLDerivZero_eq_logGammaSum {N : ℕ} {χ : ℕ → ℤ}
    (hsum : ∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) = 0) :
    dirichletLDerivZero N χ =
      -(Real.log (N : ℝ)) * dirichletLZero N χ + lerchLogGammaSum N χ := by
  unfold dirichletLDerivZero lerchHurwitzZetaDerivZero lerchLogGammaSum; congr 1
  rw [show ∑ a ∈ Finset.Ico 1 N,
        (χ a : ℝ) * (Real.log (Real.Gamma ((a : ℝ) / (N : ℝ))) - (1 / 2) * Real.log (2 * Real.pi)) =
      (∑ a ∈ Finset.Ico 1 N, (χ a : ℝ) * Real.log (Real.Gamma ((a : ℝ) / (N : ℝ)))) -
        (∑ a ∈ Finset.Ico 1 N, (χ a : ℝ)) * ((1 / 2) * Real.log (2 * Real.pi)) by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hsum, zero_mul, sub_zero]

/-- Specialization of `dirichletLDerivZero_eq_logGammaSum` to any fundamental discriminant `D`. -/
theorem quadDirichletLDerivZero_eq_logGammaSum {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    quadDirichletLDerivZero D =
      -(Real.log (D.natAbs : ℝ)) * quadDirichletLZero D +
        lerchLogGammaSum D.natAbs (kroneckerSym D) :=
  dirichletLDerivZero_eq_logGammaSum (sum_kroneckerSym_eq_zero hD)

/-- **Analytic derivative of Mathlib's `DirichletCharacter.LFunction χ` at `s = 0`**. -/
theorem hasDerivAt_dirichletLFunction_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    HasDerivAt (DirichletCharacter.LFunction χ)
      (-(Complex.log (N : ℂ)) *
          (∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0) +
        ∑ j : ZMod N, χ j * deriv (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)) 0) 0 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s)) (-(Complex.log (N : ℂ))) 0 := by
    simpa [neg_zero, Complex.cpow_zero] using
      HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg
        (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have h2 : HasDerivAt
      (fun s : ℂ ↦ ∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s)
      (∑ j : ZMod N, χ j * deriv (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)) 0) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((HurwitzZeta.differentiableAt_hurwitzZeta (ZMod.toAddCircle j)
        zero_ne_one).hasDerivAt).const_mul (χ j)
  change HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s) *
    ∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s) _ 0
  simpa [neg_zero, Complex.cpow_zero, one_mul] using h1.fun_mul h2

/-- **Bridge from Mathlib's `DirichletCharacter.LFunction` to `dirichletLDerivZero`**:
under the Hurwitz value `ζ(0, a/N) = 1/2 - a/N` and Lerch derivative `ζ'(0, a/N)` on `1 ≤ a < N`,
`deriv (DirichletCharacter.LFunction χ) 0 = (dirichletLDerivZero N χℤ : ℂ)`. -/
theorem deriv_dirichletLFunction_zero_eq_lerch {N : ℕ} [NeZero N] (hN : 1 < N)
    (χ : DirichletCharacter ℂ N) (χℤ : ℕ → ℤ)
    (hχ_cast : ∀ a : ℕ, χ (a : ZMod N) = (χℤ a : ℂ))
    (hsum : ∑ a ∈ Finset.Ico 1 N, (χℤ a : ℝ) = 0)
    (hζ0 : ∀ a ∈ Finset.Ico 1 N,
      HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (a : ZMod N)) 0 =
        ((1 / 2 - (a : ℝ) / (N : ℝ) : ℝ) : ℂ))
    (hζ' : ∀ a ∈ Finset.Ico 1 N,
      deriv (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (a : ZMod N))) 0 =
        (lerchHurwitzZetaDerivZero ((a : ℝ) / (N : ℝ)) : ℂ)) :
    deriv (DirichletCharacter.LFunction χ) 0 = (dirichletLDerivZero N χℤ : ℂ) := by
  have hχ0 : χ 0 = 0 := χ.map_zero' hN.ne'
  rw [(hasDerivAt_dirichletLFunction_zero χ).deriv,
    sum_zmod_eq_Ico (fun j ↦ χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0) (by simp [hχ0]),
    sum_zmod_eq_Ico (fun j ↦ χ j * deriv (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)) 0)
      (by simp [hχ0]),
    show ∑ a ∈ Finset.Ico 1 N,
        χ (a : ZMod N) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (a : ZMod N)) 0 =
        (dirichletLZero N χℤ : ℂ) by
      rw [dirichletLZero_eq_half_sub_sum hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [hχ_cast a, hζ0 a ha, Complex.ofReal_mul, Complex.ofReal_intCast],
    show ∑ a ∈ Finset.Ico 1 N,
        χ (a : ZMod N) * deriv (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (a : ZMod N))) 0 =
        ↑(∑ a ∈ Finset.Ico 1 N, (χℤ a : ℝ) * lerchHurwitzZetaDerivZero ((a : ℝ) / (N : ℝ))) by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [hχ_cast a, hζ' a ha, Complex.ofReal_mul, Complex.ofReal_intCast],
    dirichletLDerivZero, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg N)]
  push_cast; ring

/-- The **Chowla–Selberg CM period** `Ω_K` for an imaginary quadratic discriminant `D < 0`:
`Ω_K = (2π)^{-1/2} |D|^{-1/4} exp((1 / (2 L(0, χ_D))) ∑_{a = 1}^{|D| - 1} χ_D(a) log Γ(a/|D|))`. -/
@[expose]
def chowlaSelbergPeriod (D : ℤ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (D.natAbs : ℝ) ^ (-(1 / 4 : ℝ)) *
    Real.exp (lerchLogGammaSum D.natAbs (kroneckerSym D) / (2 * quadDirichletLZero D))

/-- **Strict positivity** of the Chowla–Selberg CM period `0 < Ω_K` for every `D ≠ 0`. -/
theorem chowlaSelbergPeriod_pos {D : ℤ} (hD : D ≠ 0) : 0 < chowlaSelbergPeriod D := by
  have : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD)
  unfold chowlaSelbergPeriod; positivity

/-- **Logarithmic evaluation** of `chowlaSelbergPeriod D` for `D ≠ 0`. -/
theorem log_chowlaSelbergPeriod {D : ℤ} (hD : D ≠ 0) :
    Real.log (chowlaSelbergPeriod D) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 4 : ℝ) * Real.log (D.natAbs : ℝ) +
        lerchLogGammaSum D.natAbs (kroneckerSym D) / (2 * quadDirichletLZero D) := by
  have hN : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold chowlaSelbergPeriod
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h2pi, Real.log_rpow hN, Real.log_exp]; ring

/-- **Chowla–Selberg logarithmic derivative identity**:
`log Ω_K = (1 / 2) (L'(0, χ_D) / L(0, χ_D)) + (1 / 4) log |D| - (1 / 2) log (2π)`. -/
theorem log_chowlaSelbergPeriod_eq_logDeriv {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (hL0 : 0 < quadDirichletLZero D) :
    Real.log (chowlaSelbergPeriod D) =
      (1 / 2 : ℝ) * quadLogDerivZero D + (1 / 4 : ℝ) * Real.log (D.natAbs : ℝ) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  rw [log_chowlaSelbergPeriod hD.ne_zero, quadLogDerivZero,
    quadDirichletLDerivZero_eq_logGammaSum hD]
  field_simp [hL0.ne']; ring

/-- **Lerch–Chowla–Selberg inversion**:
`L'(0, χ_D) / L(0, χ_D) = 2 log Ω_K - (1 / 2) log |D| + log (2π)`. -/
theorem quadLogDerivZero_eq_log_chowlaSelbergPeriod {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (hL0 : 0 < quadDirichletLZero D) :
    quadLogDerivZero D =
      2 * Real.log (chowlaSelbergPeriod D) - (1 / 2 : ℝ) * Real.log (D.natAbs : ℝ) +
        Real.log (2 * Real.pi) := by
  linarith [log_chowlaSelbergPeriod_eq_logDeriv hD hL0]

/-- **Faltings-height form of the Chowla–Selberg identity**:
`-(1 / 2) (L'(0, χ_D) / L(0, χ_D)) - (1 / 4) log |D| - (1 / 2) log (2π) = -log (2π Ω_K)`. -/
theorem neg_log_two_pi_mul_chowlaSelbergPeriod {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (hL0 : 0 < quadDirichletLZero D) :
    -(1 / 2 : ℝ) * quadLogDerivZero D - (1 / 4 : ℝ) * Real.log (D.natAbs : ℝ) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod D) := by
  rw [Real.log_mul (by positivity) (chowlaSelbergPeriod_pos hD.ne_zero).ne',
    log_chowlaSelbergPeriod_eq_logDeriv hD hL0]; ring

/-- **Gamma-product form of the Chowla–Selberg CM period**:
`Ω_K = (2π)^{-1/2} |D|^{-1/4} ∏_{a = 1}^{|D| - 1} Γ(a / |D|)^{χ_D(a) / (2 L(0, χ_D))}`. -/
theorem chowlaSelbergPeriod_eq_rpow_prod {D : ℤ} (hD : D ≠ 0) :
    chowlaSelbergPeriod D =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (D.natAbs : ℝ) ^ (-(1 / 4 : ℝ)) *
        ∏ a ∈ Finset.Ico 1 D.natAbs,
          (Real.Gamma ((a : ℝ) / (D.natAbs : ℝ))) ^
            ((kroneckerSym D a : ℝ) / (2 * quadDirichletLZero D)) := by
  unfold chowlaSelbergPeriod lerchLogGammaSum; congr 1; rw [Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha
  rw [Real.rpow_def_of_pos (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD)))), mul_div_right_comm, mul_comm (Real.log _)]

end ChowlaSelbergPeriodSection

/-! ### 5. Exact Closed Evaluations for `D = -3, -4, -7, -8` -/

section ConcreteEvaluations

/-- Fundamental discriminant check for `D = -3`. -/
theorem isImagQuadDisc_neg_three : IsImagQuadDisc (-3) :=
  ⟨⟨by decide, Or.inl ⟨by decide, Int.squarefree_natAbs.mp
    (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree⟩⟩, by decide⟩

/-- Fundamental discriminant check for `D = -4`. -/
theorem isImagQuadDisc_neg_four : IsImagQuadDisc (-4) :=
  ⟨⟨by decide, Or.inr ⟨by decide, Or.inr (by decide), Int.squarefree_natAbs.mp squarefree_one⟩⟩,
    by decide⟩

/-- Fundamental discriminant check for `D = -7`. -/
theorem isImagQuadDisc_neg_seven : IsImagQuadDisc (-7) :=
  ⟨⟨by decide, Or.inl ⟨by decide, Int.squarefree_natAbs.mp
    (Nat.prime_iff.mp (by decide : Nat.Prime 7)).squarefree⟩⟩, by decide⟩

/-- Fundamental discriminant check for `D = -8`. -/
theorem isImagQuadDisc_neg_eight : IsImagQuadDisc (-8) :=
  ⟨⟨by decide, Or.inr ⟨by decide, Or.inl (by decide), Int.squarefree_natAbs.mp
    (Nat.prime_iff.mp (by decide : Nat.Prime 2)).squarefree⟩⟩, by decide⟩

/-- Explicit values of `kroneckerSym (-3)` on `{1, 2}`. -/
theorem kroneckerSym_neg_three_evals :
    kroneckerSym (-3) 1 = 1 ∧ kroneckerSym (-3) 2 = -1 :=
  ⟨kroneckerSym_one (-3), by
    simp [kroneckerSym, Nat.Prime.factorization_self Nat.prime_two, jacobiSym.one_right,
      kroneckerTwo_eq_if]⟩

/-- Explicit values of `kroneckerSym (-4)` on `{1, 2, 3}`. -/
theorem kroneckerSym_neg_four_evals :
    kroneckerSym (-4) 1 = 1 ∧ kroneckerSym (-4) 2 = 0 ∧ kroneckerSym (-4) 3 = -1 := by
  have hf : ∀ n : ℕ, kroneckerSym (-4) n = ZMod.χ₄ (n : ZMod 4) := fun n ↦ by
    rw [kroneckerSym_eq_twoChar_mul_jacobi isImagQuadDisc_neg_four.1,
      show discTwoChar (-4) n = ZMod.χ₄ (n : ZMod 4) by simp [discTwoChar],
      show discOddPart (-4) = 1 by decide, jacobiSym.one_right, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hf, ZMod.χ₄_nat_eq_if_mod_four] <;> decide

/-- Explicit values of `kroneckerSym (-7)` on `{1, 2, 3, 4, 5, 6}`. -/
theorem kroneckerSym_neg_seven_evals :
    kroneckerSym (-7) 1 = 1 ∧ kroneckerSym (-7) 2 = 1 ∧ kroneckerSym (-7) 3 = -1 ∧
    kroneckerSym (-7) 4 = 1 ∧ kroneckerSym (-7) 5 = -1 ∧ kroneckerSym (-7) 6 = -1 := by
  have hf : ∀ n : ℕ, kroneckerSym (-7) n = jacobiSym (n : ℤ) 7 := fun n ↦ by
    rw [kroneckerSym_eq_twoChar_mul_jacobi isImagQuadDisc_neg_seven.1,
      show discTwoChar (-7) n = 1 by simp [discTwoChar],
      show discOddPart (-7) = 7 by decide, one_mul]
  have j2 : jacobiSym 2 7 = 1 := by
    rw [jacobiSym.at_two (by decide : Odd 7), ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have j6 : jacobiSym 6 7 = -1 := by
    rw [jacobiSym.mod_left' (show (6 : ℤ) % (7 : ℕ) = (-1 : ℤ) % (7 : ℕ) by decide),
      jacobiSym.at_neg_one (by decide : Odd 7), ZMod.χ₄_nat_eq_if_mod_four]; decide
  have j4 : jacobiSym 4 7 = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left, j2]; norm_num
  have j3 : jacobiSym 3 7 = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, jacobiSym.quadratic_reciprocity (by decide) (by decide),
      jacobiSym.mod_left' (show ((7 : ℕ) : ℤ) % (3 : ℕ) = (1 : ℤ) % (3 : ℕ) by decide),
      jacobiSym.one_left]; norm_num
  have j5 : jacobiSym 5 7 = -1 := by
    have h := jacobiSym.mul_left 2 5 7
    rw [jacobiSym.mod_left' (show (2 * 5 : ℤ) % (7 : ℕ) = (3 : ℤ) % (7 : ℕ) by decide),
      j3, j2, one_mul] at h; exact h.symm
  simp only [hf]; exact ⟨jacobiSym.one_left 7, j2, j3, j4, j5, j6⟩

/-- Explicit values of `kroneckerSym (-8)` on `{1, 2, 3, 4, 5, 6, 7}`. -/
theorem kroneckerSym_neg_eight_evals :
    kroneckerSym (-8) 1 = 1 ∧ kroneckerSym (-8) 2 = 0 ∧ kroneckerSym (-8) 3 = 1 ∧
    kroneckerSym (-8) 4 = 0 ∧ kroneckerSym (-8) 5 = -1 ∧ kroneckerSym (-8) 6 = 0 ∧
    kroneckerSym (-8) 7 = -1 := by
  have hf : ∀ n : ℕ, kroneckerSym (-8) n = ZMod.χ₈' (n : ZMod 8) := fun n ↦ by
    rw [kroneckerSym_eq_twoChar_mul_jacobi isImagQuadDisc_neg_eight.1,
      show discTwoChar (-8) n = ZMod.χ₈' (n : ZMod 8) by simp [discTwoChar],
      show discOddPart (-8) = 1 by decide, jacobiSym.one_right, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hf, ZMod.χ₈'_nat_eq_if_mod_eight] <;> decide

/-- Exact Dirichlet class number value `L(0, χ_{-3}) = 1 / 3`. -/
theorem quadDirichletLZero_neg_three : quadDirichletLZero (-3) = 1 / 3 := by
  have ⟨h1, h2⟩ := kroneckerSym_neg_three_evals
  unfold quadDirichletLZero dirichletLZero
  rw [show (-3 : ℤ).natAbs = 3 by decide, show Finset.Ico 1 3 = {1, 2} by decide]
  simp [h1, h2]; norm_num

/-- Exact Dirichlet class number value `L(0, χ_{-4}) = 1 / 2`. -/
theorem quadDirichletLZero_neg_four : quadDirichletLZero (-4) = 1 / 2 := by
  have ⟨h1, h2, h3⟩ := kroneckerSym_neg_four_evals
  unfold quadDirichletLZero dirichletLZero
  rw [show (-4 : ℤ).natAbs = 4 by decide, show Finset.Ico 1 4 = {1, 2, 3} by decide]
  simp [h1, h2, h3]; norm_num

/-- Exact Dirichlet class number value `L(0, χ_{-7}) = 1`. -/
theorem quadDirichletLZero_neg_seven : quadDirichletLZero (-7) = 1 := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := kroneckerSym_neg_seven_evals
  unfold quadDirichletLZero dirichletLZero
  rw [show (-7 : ℤ).natAbs = 7 by decide, show Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} by decide]
  simp [h1, h2, h3, h4, h5, h6]; norm_num

/-- Exact Dirichlet class number value `L(0, χ_{-8}) = 1`. -/
theorem quadDirichletLZero_neg_eight : quadDirichletLZero (-8) = 1 := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := kroneckerSym_neg_eight_evals
  unfold quadDirichletLZero dirichletLZero
  rw [show (-8 : ℤ).natAbs = 8 by decide, show Finset.Ico 1 8 = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp [h1, h2, h3, h4, h5, h6, h7]; norm_num

/-- Elementary trigonometric identity `sin (π / 8) * sin (3 * π / 8) = √2 / 4`. -/
theorem sin_pi_div_eight_mul_sin_three_pi_div_eight :
    Real.sin (Real.pi / 8) * Real.sin (3 * Real.pi / 8) = Real.sqrt 2 / 4 := by
  have h1 := Real.cos_sub (3 * Real.pi / 8) (Real.pi / 8)
  have h2 := Real.cos_add (3 * Real.pi / 8) (Real.pi / 8)
  rw [show 3 * Real.pi / 8 - Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four] at h1
  rw [show 3 * Real.pi / 8 + Real.pi / 8 = Real.pi / 2 by ring, Real.cos_pi_div_two] at h2
  linarith

/-- Elementary trigonometric identity `sin (π / 7) * sin (2 * π / 7) * sin (3 * π / 7) = √7 / 8`. -/
theorem sin_pi_div_seven_mul_sin_two_mul_sin_three :
    Real.sin (Real.pi / 7) * Real.sin (2 * Real.pi / 7) * Real.sin (3 * Real.pi / 7) =
      Real.sqrt 7 / 8 := by
  set t := Real.pi / 7 with ht
  have hs : ∀ k : ℝ, 0 < k → k < 7 → 0 < Real.sin (k * t) := fun k _ hk7 ↦
    Real.sin_pos_of_pos_of_lt_pi (by rw [ht]; positivity) (by rw [ht]; nlinarith [Real.pi_pos])
  have hs1 : 0 < Real.sin t := by simpa using hs 1 (by norm_num) (by norm_num)
  have hs2 := hs 2 (by norm_num) (by norm_num); have hs3 := hs 3 (by norm_num) (by norm_num)
  set a := 2 * Real.cos (2 * t); set b := 2 * Real.cos (4 * t); set c := 2 * Real.cos (6 * t)
  have hcc : ∀ x y : ℝ,
      (2 * Real.cos x) * (2 * Real.cos y) = 2 * Real.cos (x + y) + 2 * Real.cos (x - y) :=
    fun x y ↦ by rw [Real.cos_add, Real.cos_sub]; ring
  have hcs : ∀ x y : ℝ, 2 * Real.cos x * Real.sin y = Real.sin (x + y) - Real.sin (x - y) :=
    fun x y ↦ by rw [Real.sin_add, Real.sin_sub]; ring
  have hsum : a + b + c = -1 := by
    have h1 := hcs (2 * t) t; have h2 := hcs (4 * t) t; have h3 := hcs (6 * t) t
    rw [show 2 * t + t = 3 * t by ring, show 2 * t - t = t by ring] at h1
    rw [show 4 * t + t = 5 * t by ring, show 4 * t - t = 3 * t by ring] at h2
    rw [show 6 * t + t = Real.pi by rw [ht]; ring, show 6 * t - t = 5 * t by ring,
      Real.sin_pi] at h3
    exact mul_right_cancel₀ hs1.ne' (by linarith)
  have hab : a * b = c + a := by
    simpa [show 2 * t + 4 * t = 6 * t by ring, show 2 * t - 4 * t = -(2 * t) by ring, Real.cos_neg]
      using hcc (2 * t) (4 * t)
  have hbc : b * c = a + b := by
    have h := hcc (4 * t) (6 * t)
    rw [show 4 * t + 6 * t = 2 * Real.pi - 4 * t by rw [ht]; ring, Real.cos_two_pi_sub,
      show 4 * t - 6 * t = -(2 * t) by ring, Real.cos_neg] at h; linarith
  have hca : c * a = b + c := by
    have h := hcc (6 * t) (2 * t)
    rw [show 6 * t + 2 * t = 2 * Real.pi - 6 * t by rw [ht]; ring, Real.cos_two_pi_sub,
      show 6 * t - 2 * t = 4 * t by ring] at h; linarith
  have ha2 : a * a = 2 + b := by
    have h := hcc (2 * t) (2 * t)
    rw [show 2 * t + 2 * t = 4 * t by ring, sub_self, Real.cos_zero] at h; linarith
  have habc : a * b * c = 1 := by
    calc a * b * c = a * (a + b) := by rw [mul_assoc, hbc]
      _ = (2 + b) + (c + a) := by rw [mul_add, ha2, hab]
      _ = 1 := by linarith
  have hsq : (8 * (Real.sin t * Real.sin (2 * t) * Real.sin (3 * t))) ^ 2 = 7 := by
    have hs_sq : ∀ x : ℝ, 4 * Real.sin x ^ 2 = 2 - 2 * Real.cos (2 * x) :=
      fun x ↦ by linarith [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x]
    rw [show (8 * (Real.sin t * Real.sin (2 * t) * Real.sin (3 * t))) ^ 2 =
        (4 * Real.sin t ^ 2) * (4 * Real.sin (2 * t) ^ 2) * (4 * Real.sin (3 * t) ^ 2) by ring,
      hs_sq t, hs_sq (2 * t), hs_sq (3 * t),
      show 2 * (2 * t) = 4 * t by ring, show 2 * (3 * t) = 6 * t by ring]
    change (2 - a) * (2 - b) * (2 - c) = 7
    rw [show (2 - a) * (2 - b) * (2 - c) =
      8 - 4 * (a + b + c) + 2 * (a * b + b * c + c * a) - a * b * c by ring, habc, hab, hbc, hca]
    linarith
  have hsqrt : 8 * (Real.sin t * Real.sin (2 * t) * Real.sin (3 * t)) = Real.sqrt 7 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * (Real.sin t * Real.sin (2 * t) * Real.sin (3 * t))),
      hsq]
  rw [show 2 * Real.pi / 7 = 2 * t by rw [ht]; ring,
    show 3 * Real.pi / 7 = 3 * t by rw [ht]; ring]; linarith

/-- **Closed Chowla–Selberg CM period for `D = -3`**:
`Ω_{ℚ(√-3)} = √3 * Γ(1 / 3)^3 / (4 π^2)`. -/
theorem chowlaSelbergPeriod_neg_three :
    chowlaSelbergPeriod (-3) = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi ^ 2) := by
  have hD := isImagQuadDisc_neg_three
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  apply Real.log_injOn_pos (chowlaSelbergPeriod_pos hD.1.ne_zero) (Set.mem_Ioi.mpr (by positivity))
  rw [log_chowlaSelbergPeriod hD.1.ne_zero, quadDirichletLZero_neg_three,
    lerchLogGammaSum_eq_half_range_reflection
      (fun _ _ ha ↦ kroneckerSym_sub_eq_neg hD ha) (kroneckerSym_half_eq_zero hD.1),
    show (-3 : ℤ).natAbs = 3 by decide, show Finset.Ico 1 ((3 - 1) / 2 + 1) = {1} by decide,
    Finset.sum_singleton, kroneckerSym_neg_three_evals.1,
    show Real.sin (Real.pi * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = Real.sqrt 3 / 2 by
      rw [show Real.pi * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.pi / 3 by norm_num; ring,
        Real.sin_pi_div_three],
    Int.cast_one, Nat.cast_ofNat, Nat.cast_one, one_mul,
    Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' (pow_pos hg 3).ne',
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.log_pow,
    Real.log_mul (by norm_num) (pow_pos Real.pi_pos 2).ne', Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring

/-- **Closed Chowla–Selberg CM period for `D = -4`**:
`Ω_{ℚ(i)} = Γ(1 / 4)^2 / (2 π)^{3 / 2}`. -/
theorem chowlaSelbergPeriod_neg_four :
    chowlaSelbergPeriod (-4) = Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi) ^ (3 / 2 : ℝ) := by
  have hD := isImagQuadDisc_neg_four
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  apply Real.log_injOn_pos (chowlaSelbergPeriod_pos hD.1.ne_zero) (Set.mem_Ioi.mpr (by positivity))
  rw [log_chowlaSelbergPeriod hD.1.ne_zero, quadDirichletLZero_neg_four,
    lerchLogGammaSum_eq_half_range_reflection
      (fun _ _ ha ↦ kroneckerSym_sub_eq_neg hD ha) (kroneckerSym_half_eq_zero hD.1),
    show (-4 : ℤ).natAbs = 4 by decide, show Finset.Ico 1 ((4 - 1) / 2 + 1) = {1} by decide,
    Finset.sum_singleton, kroneckerSym_neg_four_evals.1,
    show Real.sin (Real.pi * (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) = Real.sqrt 2 / 2 by
      rw [show Real.pi * (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = Real.pi / 4 by norm_num; ring,
        Real.sin_pi_div_four],
    Int.cast_one, Nat.cast_ofNat, Nat.cast_one, one_mul,
    Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_div (pow_pos hg 2).ne' (Real.rpow_pos_of_pos h2pi _).ne', Real.log_pow,
    Real.log_rpow h2pi, Real.log_mul two_ne_zero Real.pi_ne_zero,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring

/-- **Closed Chowla–Selberg CM period for `D = -7`**:
`Ω_{ℚ(√-7)} = Γ(1 / 7) Γ(2 / 7) Γ(4 / 7) / (4 π^2)`. -/
theorem chowlaSelbergPeriod_neg_seven :
    chowlaSelbergPeriod (-7) =
      Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * Real.pi ^ 2) := by
  have hD := isImagQuadDisc_neg_seven
  have hg : ∀ x : ℝ, 0 < x → 0 < Real.Gamma x := fun _ ↦ Real.Gamma_pos_of_pos
  have hg1 := hg (1 / 7) (by norm_num); have hg2 := hg (2 / 7) (by norm_num)
  have hg4 := hg (4 / 7) (by norm_num)
  apply Real.log_injOn_pos (chowlaSelbergPeriod_pos hD.1.ne_zero) (Set.mem_Ioi.mpr (by positivity))
  rw [log_chowlaSelbergPeriod hD.1.ne_zero, quadDirichletLZero_neg_seven]
  have ⟨c1, c2, c3, c4, c5, c6⟩ := kroneckerSym_neg_seven_evals
  have hS : lerchLogGammaSum 7 (kroneckerSym (-7)) =
      Real.log (Real.Gamma (1 / 7)) + Real.log (Real.Gamma (2 / 7)) +
        Real.log (Real.Gamma (4 / 7)) - Real.log (Real.Gamma (6 / 7)) -
        Real.log (Real.Gamma (5 / 7)) - Real.log (Real.Gamma (3 / 7)) := by
    unfold lerchLogGammaSum; rw [show Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} by decide]
    simp [c1, c2, c3, c4, c5, c6]; ring
  have hr1 := log_Gamma_sub_log_Gamma_one_sub (x := 1 / 7) (by norm_num) (by norm_num)
  have hr2 := log_Gamma_sub_log_Gamma_one_sub (x := 2 / 7) (by norm_num) (by norm_num)
  have hr4 := log_Gamma_sub_log_Gamma_one_sub (x := 4 / 7) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 7 = 6 / 7 by norm_num,
    show Real.pi * (1 / 7 : ℝ) = Real.pi / 7 by ring] at hr1
  rw [show (1 : ℝ) - 2 / 7 = 5 / 7 by norm_num,
    show Real.pi * (2 / 7 : ℝ) = 2 * Real.pi / 7 by ring] at hr2
  rw [show (1 : ℝ) - 4 / 7 = 3 / 7 by norm_num,
    show Real.sin (Real.pi * (4 / 7 : ℝ)) = Real.sin (3 * Real.pi / 7) by
      rw [show Real.pi * (4 / 7 : ℝ) = Real.pi - 3 * Real.pi / 7 by ring, Real.sin_pi_sub]] at hr4
  have hs1p := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi / 7)
    (by linarith [Real.pi_pos])
  have hs2p := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi / 7)
    (by linarith [Real.pi_pos])
  have hs3p := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 3 * Real.pi / 7)
    (by linarith [Real.pi_pos])
  have hlogsin : Real.log (Real.sin (Real.pi / 7)) + Real.log (Real.sin (2 * Real.pi / 7)) +
      Real.log (Real.sin (3 * Real.pi / 7)) = (1 / 2 : ℝ) * Real.log 7 - 3 * Real.log 2 := by
    rw [← Real.log_mul hs1p.ne' hs2p.ne', ← Real.log_mul (mul_pos hs1p hs2p).ne' hs3p.ne',
      sin_pi_div_seven_mul_sin_two_mul_sin_three,
      Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 7),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num; ring
  rw [show (-7 : ℤ).natAbs = 7 by decide, hS, Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_div (by positivity) (by positivity), Real.log_mul (mul_pos hg1 hg2).ne' hg4.ne',
    Real.log_mul hg1.ne' hg2.ne', Real.log_mul (by norm_num) (pow_pos Real.pi_pos 2).ne',
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith

/-- **Closed Chowla–Selberg CM period for `D = -8`**:
`Ω_{ℚ(√-2)} = Γ(1 / 8) Γ(3 / 8) / (4 π^{3 / 2})`. -/
theorem chowlaSelbergPeriod_neg_eight :
    chowlaSelbergPeriod (-8) =
      Real.Gamma (1 / 8) * Real.Gamma (3 / 8) / (4 * Real.pi ^ (3 / 2 : ℝ)) := by
  have hD := isImagQuadDisc_neg_eight
  have hg1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 8)
  have hg3 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 8)
  apply Real.log_injOn_pos (chowlaSelbergPeriod_pos hD.1.ne_zero) (Set.mem_Ioi.mpr (by positivity))
  rw [log_chowlaSelbergPeriod hD.1.ne_zero, quadDirichletLZero_neg_eight,
    lerchLogGammaSum_eq_half_range_reflection
      (fun _ _ ha ↦ kroneckerSym_sub_eq_neg hD ha) (kroneckerSym_half_eq_zero hD.1),
    show (-8 : ℤ).natAbs = 8 by decide, show Finset.Ico 1 ((8 - 1) / 2 + 1) = {1, 2, 3} by decide]
  have ⟨c1, c2, c3, _, _, _, _⟩ := kroneckerSym_neg_eight_evals
  have hs1p := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi / 8)
    (by linarith [Real.pi_pos])
  have hs3p := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 3 * Real.pi / 8)
    (by linarith [Real.pi_pos])
  have hlogsin : Real.log (Real.sin (Real.pi * ((1 : ℝ) / 8))) +
      Real.log (Real.sin (Real.pi * ((3 : ℝ) / 8))) = -(3 / 2 : ℝ) * Real.log 2 := by
    rw [show Real.pi * ((1 : ℝ) / 8) = Real.pi / 8 by ring,
      show Real.pi * ((3 : ℝ) / 8) = 3 * Real.pi / 8 by ring,
      ← Real.log_mul hs1p.ne' hs3p.ne', sin_pi_div_eight_mul_sin_three_pi_div_eight,
      Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    c1, c2, c3, Int.cast_one, Int.cast_zero, Nat.cast_ofNat, Nat.cast_one, one_mul, zero_mul]
  rw [show Real.log (8 : ℝ) = 3 * Real.log 2 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num,
    Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_div (mul_pos hg1 hg3).ne' (by positivity),
    Real.log_mul hg1.ne' hg3.ne',
    Real.log_mul (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    Real.log_rpow Real.pi_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith

end ConcreteEvaluations

/-! ### 6. Closed `0`-Binder Concrete Realizations (`D = -3, -4, -7, -8`) -/

section ConcreteRealizations

private theorem realization_of_eval {D : ℤ} {L₀ Ω₀ : ℝ} (hD : IsImagQuadDisc D)
    (hL : quadDirichletLZero D = L₀) (hLpos : 0 < L₀)
    (hΩ : chowlaSelbergPeriod D = Ω₀) :
    IsImagQuadDisc D ∧
    (kroneckerDirichletChar D hD.1).IsPrimitive ∧
    kroneckerSym D (D.natAbs - 1) = -kroneckerSym D 1 ∧
    quadDirichletLZero D = L₀ ∧
    0 < chowlaSelbergPeriod D ∧
    chowlaSelbergPeriod D = Ω₀ ∧
    quadLogDerivZero D =
      2 * Real.log (chowlaSelbergPeriod D) - (1 / 2 : ℝ) * Real.log (D.natAbs : ℝ) +
        Real.log (2 * Real.pi) :=
  ⟨hD, kroneckerDirichletChar_isPrimitive hD.1,
    kroneckerSym_sub_eq_neg hD (by have := hD.1.three_le_natAbs; omega),
    hL, chowlaSelbergPeriod_pos hD.1.ne_zero, hΩ,
    quadLogDerivZero_eq_log_chowlaSelbergPeriod hD.1 (hL ▸ hLpos)⟩

/-- **Closed `0`-binder realization for `D = -3` (`ℚ(√-3)`)**. -/
theorem realization_neg_three :
    IsImagQuadDisc (-3) ∧ (kroneckerDirichletChar (-3) isImagQuadDisc_neg_three.1).IsPrimitive ∧
    kroneckerSym (-3) 2 = -kroneckerSym (-3) 1 ∧ quadDirichletLZero (-3) = 1 / 3 ∧
    0 < chowlaSelbergPeriod (-3) ∧
    chowlaSelbergPeriod (-3) = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi ^ 2) ∧
    quadLogDerivZero (-3) =
      2 * Real.log (chowlaSelbergPeriod (-3)) - (1 / 2) * Real.log 3 + Real.log (2 * Real.pi) := by
  simpa [show (-3 : ℤ).natAbs = 3 by decide] using realization_of_eval isImagQuadDisc_neg_three
    quadDirichletLZero_neg_three (by norm_num) chowlaSelbergPeriod_neg_three

/-- **Closed `0`-binder realization for `D = -4` (`ℚ(i)`)**. -/
theorem realization_neg_four :
    IsImagQuadDisc (-4) ∧ (kroneckerDirichletChar (-4) isImagQuadDisc_neg_four.1).IsPrimitive ∧
    kroneckerSym (-4) 3 = -kroneckerSym (-4) 1 ∧ quadDirichletLZero (-4) = 1 / 2 ∧
    0 < chowlaSelbergPeriod (-4) ∧
    chowlaSelbergPeriod (-4) = Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi) ^ (3 / 2 : ℝ) ∧
    quadLogDerivZero (-4) =
      2 * Real.log (chowlaSelbergPeriod (-4)) - (1 / 2) * Real.log 4 + Real.log (2 * Real.pi) := by
  simpa [show (-4 : ℤ).natAbs = 4 by decide] using realization_of_eval isImagQuadDisc_neg_four
    quadDirichletLZero_neg_four (by norm_num) chowlaSelbergPeriod_neg_four

/-- **Closed `0`-binder realization for `D = -7` (`ℚ(√-7)`)**. -/
theorem realization_neg_seven :
    IsImagQuadDisc (-7) ∧ (kroneckerDirichletChar (-7) isImagQuadDisc_neg_seven.1).IsPrimitive ∧
    kroneckerSym (-7) 6 = -kroneckerSym (-7) 1 ∧ quadDirichletLZero (-7) = 1 ∧
    0 < chowlaSelbergPeriod (-7) ∧
    chowlaSelbergPeriod (-7) =
      Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * Real.pi ^ 2) ∧
    quadLogDerivZero (-7) =
      2 * Real.log (chowlaSelbergPeriod (-7)) - (1 / 2) * Real.log 7 + Real.log (2 * Real.pi) := by
  simpa [show (-7 : ℤ).natAbs = 7 by decide] using realization_of_eval isImagQuadDisc_neg_seven
    quadDirichletLZero_neg_seven (by norm_num) chowlaSelbergPeriod_neg_seven

/-- **Closed `0`-binder realization for `D = -8` (`ℚ(√-2)`)**. -/
theorem realization_neg_eight :
    IsImagQuadDisc (-8) ∧ (kroneckerDirichletChar (-8) isImagQuadDisc_neg_eight.1).IsPrimitive ∧
    kroneckerSym (-8) 7 = -kroneckerSym (-8) 1 ∧ quadDirichletLZero (-8) = 1 ∧
    0 < chowlaSelbergPeriod (-8) ∧
    chowlaSelbergPeriod (-8) =
      Real.Gamma (1 / 8) * Real.Gamma (3 / 8) / (4 * Real.pi ^ (3 / 2 : ℝ)) ∧
    quadLogDerivZero (-8) =
      2 * Real.log (chowlaSelbergPeriod (-8)) - (1 / 2) * Real.log 8 + Real.log (2 * Real.pi) := by
  simpa [show (-8 : ℤ).natAbs = 8 by decide] using realization_of_eval isImagQuadDisc_neg_eight
    quadDirichletLZero_neg_eight (by norm_num) chowlaSelbergPeriod_neg_eight

end ConcreteRealizations

/-! ### 7. Sharp Counterexamples -/

section SharpCounterexamples

/-- Fundamental discriminant check for the real quadratic discriminant `D = 5`. -/
theorem isFundamentalDiscriminant_five : IsFundamentalDiscriminant 5 :=
  ⟨by decide, Or.inl ⟨by decide, Int.squarefree_natAbs.mp
    (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree⟩⟩

/-- Fundamental discriminant check for the real quadratic discriminant `D = 8`. -/
theorem isFundamentalDiscriminant_eight : IsFundamentalDiscriminant 8 :=
  ⟨by decide, Or.inr ⟨by decide, Or.inl (by decide), Int.squarefree_natAbs.mp
    (Nat.prime_iff.mp (by decide : Nat.Prime 2)).squarefree⟩⟩

/-- **Sharp Counterexample 1 (Even character collapses weighted `log Γ` pairing and `L(0, χ)`)**:
for `χ_5` (`χ_5(-1) = +1`), `L(0, χ_5) = 0`, and Euler reflection cancels all `log Γ` terms in
`lerchLogGammaSum 5 (kroneckerSym 5)`, leaving `log (sin (2π / 5) / sin (π / 5))`. -/
theorem counterexample_even_char_collapses_logGamma_pairing :
    kroneckerDirichletChar 5 isFundamentalDiscriminant_five (-1) = 1 ∧
    quadDirichletLZero 5 = 0 ∧
    lerchLogGammaSum 5 (kroneckerSym 5) =
      Real.log (Real.sin (2 * Real.pi / 5) / Real.sin (Real.pi / 5)) := by
  have h5 := isFundamentalDiscriminant_five
  have hf : ∀ n : ℕ, kroneckerSym 5 n = jacobiSym (n : ℤ) 5 := fun n ↦ by
    rw [kroneckerSym_eq_twoChar_mul_jacobi h5, show discTwoChar 5 n = 1 by simp [discTwoChar],
      show discOddPart 5 = 5 by decide, one_mul]
  have c1 : kroneckerSym 5 1 = 1 := by rw [hf]; exact jacobiSym.one_left 5
  have c2 : kroneckerSym 5 2 = -1 := by
    rw [hf, Nat.cast_ofNat, jacobiSym.at_two (by decide : Odd 5),
      ZMod.χ₈_nat_eq_if_mod_eight]; decide
  refine ⟨kroneckerDirichletChar_even h5 (by decide),
    quadDirichletLZero_eq_zero_of_pos h5 (by decide), ?_⟩
  rw [show (5 : ℕ) = (5 : ℤ).natAbs by decide, lerchLogGammaSum_eq_half_range_sin_of_even
    (fun _ _ ha ↦ kroneckerSym_sub_eq_self h5 (by decide) ha) (kroneckerSym_half_eq_zero h5),
    show (5 : ℤ).natAbs = 5 by decide, show Finset.Ico 1 ((5 - 1) / 2 + 1) = {1, 2} by decide]
  have hs1 : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, c1, c2, Int.cast_one, Int.cast_neg, Nat.cast_one, Nat.cast_ofNat]
  rw [show Real.pi * ((1 : ℝ) / 5) = Real.pi / 5 by ring,
    show Real.pi * ((2 : ℝ) / 5) = 2 * Real.pi / 5 by ring, Real.log_div hs2.ne' hs1.ne']; ring

/-- **Sharp Counterexample 2 (Non-fundamental discriminants fail primitive conductor)**:
`D = -12`, `-9`, and `-27` fail `IsFundamentalDiscriminant`, and lifting `χ_{-3}` to the
non-fundamental modulus `12 = |-12|` yields an imprimitive character of conductor `3 ≠ 12`. -/
theorem counterexample_nonfundamental_discriminant_imprimitive :
    ¬ IsFundamentalDiscriminant (-12) ∧ ¬ IsFundamentalDiscriminant (-9) ∧
    ¬ IsFundamentalDiscriminant (-27) ∧
    ¬ (DirichletCharacter.changeLevel (by decide : 3 ∣ 12)
        (kroneckerDirichletChar (-3) isImagQuadDisc_neg_three.1)).IsPrimitive ∧
    (DirichletCharacter.changeLevel (by decide : 3 ∣ 12)
        (kroneckerDirichletChar (-3) isImagQuadDisc_neg_three.1)).conductor = 3 := by
  have hn12 : ¬ IsFundamentalDiscriminant (-12) := by rintro ⟨_, ⟨h1, _⟩ | ⟨_, h23, _⟩⟩ <;> omega
  have hn9 : ¬ IsFundamentalDiscriminant (-9) := by rintro ⟨_, ⟨h1, _⟩ | ⟨h0, _, _⟩⟩ <;> omega
  have hn27 : ¬ IsFundamentalDiscriminant (-27) := by
    rintro ⟨_, ⟨_, hsq⟩ | ⟨h0, _, _⟩⟩
    · exact (by decide : ¬ IsUnit (3 : ℤ)) (hsq 3 ⟨-3, by norm_num⟩)
    · omega
  set χ3 := kroneckerDirichletChar (-3) isImagQuadDisc_neg_three.1
  set χ12 := DirichletCharacter.changeLevel (by decide : 3 ∣ 12) χ3
  have hne1 : χ12 ≠ 1 := fun h1 ↦
    kroneckerDirichletChar_ne_one isImagQuadDisc_neg_three.1
      ((DirichletCharacter.changeLevel_eq_one_iff (by decide : 3 ∣ 12)).mp h1)
  have hle : χ12.conductor ≤ 3 := Nat.sInf_le (DirichletCharacter.changeLevel_factorsThrough χ3 _)
  have hne0 : χ12.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ12
  have hne1c : χ12.conductor ≠ 1 := fun h1 ↦
    hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  have hne2 : χ12.conductor ≠ 2 := fun h2 ↦ by
    rcases (h2 ▸ DirichletCharacter.factorsThrough_conductor χ12) with ⟨_, χ2, hχ2⟩
    have htriv2 : χ2 = 1 := by
      ext u; have hu : (u : ZMod 2) = 1 := by fin_cases u; rfl
      simp [hu]
    rw [htriv2, DirichletCharacter.changeLevel_one] at hχ2; exact hne1 hχ2
  have heq3 : χ12.conductor = 3 := by omega
  exact ⟨hn12, hn9, hn27, by rw [DirichletCharacter.isPrimitive_def, heq3]; decide, heq3⟩

/-- **Sharp Counterexample 3 (Real quadratic `D > 0` breaks oddness)**:
for `D = 5` and `D = 8`, `χ_D(-1) = 1 ≠ -1`, `χ_D(|D| - 1) = 1 ≠ -χ_D(1)`, and `L(0, χ_D) = 0`. -/
theorem counterexample_real_quadratic_breaks_oddness :
    IsFundamentalDiscriminant 5 ∧ (0 : ℤ) < 5 ∧
    kroneckerSym 5 (5 - 1) ≠ -kroneckerSym 5 1 ∧
    kroneckerDirichletChar 5 isFundamentalDiscriminant_five (-1) ≠ -1 ∧
    IsFundamentalDiscriminant 8 ∧ (0 : ℤ) < 8 ∧
    kroneckerSym 8 (8 - 1) ≠ -kroneckerSym 8 1 ∧ quadDirichletLZero 8 = 0 := by
  have h5 := isFundamentalDiscriminant_five; have h8 := isFundamentalDiscriminant_eight
  have h5v : kroneckerSym 5 (5 - 1) = 1 := by
    simpa [show (5 : ℤ).natAbs = 5 by decide] using kroneckerSym_natAbs_sub_one h5
  have h8v : kroneckerSym 8 (8 - 1) = 1 := by
    simpa [show (8 : ℤ).natAbs = 8 by decide] using kroneckerSym_natAbs_sub_one h8
  exact ⟨h5, by decide, by rw [h5v, kroneckerSym_one]; decide,
    by rw [kroneckerDirichletChar_even h5 (by decide)]; norm_num,
    h8, by decide, by rw [h8v, kroneckerSym_one]; decide,
    quadDirichletLZero_eq_zero_of_pos h8 (by decide)⟩

end SharpCounterexamples

end PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
