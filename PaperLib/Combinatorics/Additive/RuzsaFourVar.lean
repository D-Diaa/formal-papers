module

public import PaperLib.Combinatorics.Additive.RuzsaGenus
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Tactic.LinarithCast
import PaperLib.Combinatorics.Additive.ThreeVarBehrend
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Ruzsa's Lower Bound for Four-Variable Genus-One Linear Equations

This module develops the extremal combinatorics of four-variable translation-invariant integer
linear equations `a * x₁ + b * x₂ = c * y₁ + d * y₂` (`0 < a, b, c, d`, `a + b = c + d`):

1. **Genus dichotomy for positive four-variable equations (`Additive.fourVarCoeffs`,
   `Additive.not_isGenusOneEq_fourVarCoeffs_iff`)**: proves that for positive integers
   `a, b, c, d` with `a + b = c + d`, `![a, b, -c, -d]` fails to have genus one if and only if
   `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`.
2. **Ruzsa's four-variable lower bound (`Additive.exists_fourVar_genusOne_avoiding_bound`)**:
   proves under standard Lean axioms that every genus-one equation
   `a * x₁ + b * x₂ = c * y₁ + d * y₂` (`0 < a, b, c, d`, `a + b = c + d`) satisfies
   `(N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log N)) ≤`
   `(avoidingEqNum (fourVarCoeffs a b c d) N : ℝ)` for all sufficiently large `N`, via modular
   parabola embedding, quadratic-residue prime selection from Siegel–Walfisz when `a * b * c * d`
   is non-square, and simultaneous shift-averaging of two three-variable Behrend sets
   (`Additive.exists_threeVar_genusOne_avoiding`) when `a * b * c * d` is a square.

## Main declarations

* `Additive.fourVarCoeffs`: canonical coefficient tuple `![(a : ℤ), b, -c, -d]` for
  `a * x₁ + b * x₂ = c * y₁ + d * y₂`.
* `Additive.isTranslationInvariantEq_fourVarCoeffs`,
  `Additive.not_isGenusOneEq_fourVarCoeffs_iff`: translation-invariance and genus-two dichotomy.
* `Additive.exists_fourVar_genusOne_avoiding_bound`: Ruzsa's `N ^ (1 / 2) * exp (-α √(log N))`
  avoidance bound for every four-variable genus-one equation.
* `Additive.avoidingEqNum_fourVar_genusTwo_le_one`,
  `Additive.avoidingEqNum_one_two_two_one_le_one`: sharpness witnesses showing genus-two equations
  collapse to `≤ 1` under all-equal triviality.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive

/-! ### 1. Coefficient tuple and genus dichotomy for four-variable equations -/

section FourVarBasics

/-- Integer coefficient tuple `![(a : ℤ), (b : ℤ), -(c : ℤ), -(d : ℤ)]` representing the
four-variable equation `a * x₁ + b * x₂ = c * y₁ + d * y₂`. -/
def fourVarCoeffs (a b c d : ℕ) : Fin 4 → ℤ :=
  ![(a : ℤ), (b : ℤ), -(c : ℤ), -(d : ℤ)]

lemma fourVarCoeffs_def (a b c d : ℕ) :
    fourVarCoeffs a b c d = ![(a : ℤ), (b : ℤ), -(c : ℤ), -(d : ℤ)] := rfl

@[simp, grind =]
lemma fourVarCoeffs_apply (a b c d : ℕ) (i : Fin 4) :
    fourVarCoeffs a b c d i = (![(a : ℤ), (b : ℤ), -(c : ℤ), -(d : ℤ)] : Fin 4 → ℤ) i := rfl

lemma isTranslationInvariantEq_fourVarCoeffs {a b c d : ℕ} (h : a + b = c + d) :
    IsTranslationInvariantEq (fourVarCoeffs a b c d) := by
  rw [isTranslationInvariantEq_iff, Fin.sum_univ_four]
  simp only [fourVarCoeffs_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma satisfiesLinearEq_fourVarCoeffs_iff (a b c d : ℕ) (y : Fin 4 → ℤ) :
    SatisfiesLinearEq (fourVarCoeffs a b c d) y ↔
      (a : ℤ) * y 0 + (b : ℤ) * y 1 = (c : ℤ) * y 2 + (d : ℤ) * y 3 := by
  rw [satisfiesLinearEq_iff, Fin.sum_univ_four]
  simp only [fourVarCoeffs_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- For positive integers `a, b, c, d` with `a + b = c + d`, the equation `fourVarCoeffs a b c d`
fails to have genus one if and only if `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`. -/
theorem not_isGenusOneEq_fourVarCoeffs_iff {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d) :
    ¬ IsGenusOneEq (fourVarCoeffs a b c d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [isGenusOneEq_iff]
  have htr : ∑ i : Fin 4, fourVarCoeffs a b c d i = 0 :=
    isTranslationInvariantEq_fourVarCoeffs hsum
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨T, hTne, hTuniv, hTsum⟩ := hnot htr
    have hcard : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by
      have h1 : 1 ≤ T.card := Finset.card_pos.mpr hTne
      have h3 : T.card < 4 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hTuniv)
        simpa using this
      omega
    rcases hcard with h1 | h2 | h3
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hTsum
      fin_cases i <;> simp [fourVarCoeffs_apply] at hTsum <;> omega
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.sum_pair hij] at hTsum
      fin_cases i <;> fin_cases j <;> simp_all [fourVarCoeffs_apply] <;> omega
    · have hTc_card : Tᶜ.card = 1 := by
        have hadd := Finset.card_add_card_compl T
        rw [Fintype.card_fin] at hadd
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hTc_card
      have hcompl : ∑ k ∈ Tᶜ, fourVarCoeffs a b c d k = 0 := by
        have htot := Finset.sum_add_sum_compl T (fourVarCoeffs a b c d)
        rw [hTsum, zero_add, htr] at htot
        exact htot
      rw [hi, Finset.sum_singleton] at hcompl
      fin_cases i <;> simp [fourVarCoeffs_apply] at hcompl <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · intro h
      have := h.2 {0, 2} ⟨0, by simp⟩ (by decide)
      simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), fourVarCoeffs_apply] at this
    · intro h
      have := h.2 {0, 3} ⟨0, by simp⟩ (by decide)
      simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), fourVarCoeffs_apply] at this

end FourVarBasics

/-! ### 2. Primes in arithmetic progressions with quadratic non-residue -/

section PrimeNonResidue

/-- If `D : ℕ` is positive and not a square, there exists a prime factor `q ∈ D.primeFactors`
with odd exponent `D.factorization q`. -/
private lemma exists_prime_factor_odd_factorization {D : ℕ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    ∃ q ∈ D.primeFactors, Odd (D.factorization q) := by
  by_contra h
  push Not at h
  apply hns
  have hev : ∀ q, Even (D.factorization q) := fun q ↦ by
    by_cases hq : q ∈ D.primeFactors
    · exact h q hq
    · have hnotin : q ∉ D.factorization.support := by rwa [Nat.support_factorization]
      rw [Finsupp.notMem_support_iff.mp hnotin]
      exact ⟨0, rfl⟩
  choose k hk using hev
  let r : ℕ := ∏ q ∈ D.primeFactors, q ^ k q
  refine ⟨r, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hD.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  dsimp only [r]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← pow_add, hk q]

private lemma coprime_of_modEq_coprime {a b m : ℕ} (hmod : a ≡ b [MOD m]) (hcop : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec m a, show a % m = b % m from hmod,
    ← Nat.gcd_rec m b, Nat.gcd_comm]
  exact hcop

/-- For every non-square `D > 0`, there exist `Q > 0` and `r` coprime to `Q` such that every
prime `p ≡ r [MOD Q]` satisfies `¬ IsSquare (D : ZMod p)`. -/
private lemma exists_modEq_nonsquare_zmod {D : ℕ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    ∃ Q r : ℕ, 0 < Q ∧ Nat.Coprime r Q ∧
      ∀ p : ℕ, p.Prime → p ≡ r [MOD Q] → ¬ IsSquare (D : ZMod p) := by
  classical
  obtain ⟨q, hq_mem, hq_odd⟩ := exists_prime_factor_odd_factorization hD hns
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  let S : Finset ℕ := D.primeFactors.erase 2
  have hs_prime : ∀ s ∈ S, s.Prime ∧ s ≠ 2 := fun s hs ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.erase_subset _ _ hs), (Finset.mem_erase.mp hs).1⟩
  have hex_res : ∀ s : ℕ, ∃ a : ℕ,
      (s ∈ S → Nat.Coprime a s ∧ (s = q → ∀ [Fact s.Prime], ¬ IsSquare (a : ZMod s)) ∧
        (s ≠ q → a = 1)) := fun s ↦ by
    by_cases hs : s ∈ S
    · obtain ⟨hs_p, hs_ne2⟩ := hs_prime s hs
      by_cases hsq : s = q
      · have : Fact s.Prime := ⟨hs_p⟩
        have hchar : ringChar (ZMod s) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hs_ne2
        obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hchar
        have hu0 : u ≠ 0 := fun h0 ↦ hu (by rw [h0]; exact ⟨0, by ring⟩)
        have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦
          hu0 (by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero])
        have hu_lt : u.val < s := ZMod.val_lt u
        have hcop : Nat.Coprime u.val s :=
          (hs_p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu_pos hu_lt)).symm
        refine ⟨u.val, fun _ ↦ ⟨hcop, fun _ ↦ ?_, fun hne ↦ absurd hsq hne⟩⟩
        intro _
        simpa using hu
      · refine ⟨1, fun _ ↦ ⟨Nat.coprime_one_left s, fun heq ↦ absurd heq hsq, fun _ ↦ rfl⟩⟩
    · exact ⟨1, fun hmem ↦ absurd hmem hs⟩
  choose res hres using hex_res
  have hs_ne0 : ∀ s ∈ S, s ≠ 0 := fun s hs ↦ (hs_prime s hs).1.ne_zero
  have hs_pair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := fun x hx y hy hxy ↦
    (Nat.coprime_primes (hs_prime x hx).1 (hs_prime y hy).1).mpr hxy
  obtain ⟨r_odd, hr_odd⟩ := Nat.chineseRemainderOfFinset res id S hs_ne0 hs_pair
  let M_odd : ℕ := ∏ s ∈ S, s
  have hM_pos : 0 < M_odd := Finset.prod_pos fun s hs ↦ Nat.pos_of_ne_zero (hs_ne0 s hs)
  have hcop_8_M : Nat.Coprime 8 M_odd := by
    refine Nat.Coprime.prod_right fun s hs ↦ ?_
    obtain ⟨hs_p, hs_ne2⟩ := hs_prime s hs
    have h2s : Nat.Coprime 2 s := Nat.coprime_two_left.mpr (hs_p.odd_of_ne_two hs_ne2)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2s.pow_left 3
  let a8 : ℕ := if q = 2 then 5 else 1
  have ha8_cop : Nat.Coprime a8 8 := by dsimp only [a8]; split_ifs <;> decide
  obtain ⟨r, hr8, hrM⟩ := Nat.chineseRemainder hcop_8_M a8 r_odd
  let Q : ℕ := 8 * M_odd
  refine ⟨Q, r, Nat.mul_pos (by decide) hM_pos, ?_, fun p hp hp_mod hsqD ↦ ?_⟩
  · refine Nat.Coprime.mul_right (coprime_of_modEq_coprime hr8 ha8_cop) ?_
    refine Nat.Coprime.prod_right fun s hs ↦ ?_
    have hrs : r ≡ res s [MOD s] :=
      (hrM.of_dvd (Finset.dvd_prod_of_mem _ hs)).trans (hr_odd s hs)
    exact coprime_of_modEq_coprime hrs (hres s hs).1
  · have : Fact p.Prime := ⟨hp⟩
    have hp8 : p % 8 = a8 := by
      have hm8 : p ≡ a8 [MOD 8] := (hp_mod.of_dvd ⟨M_odd, rfl⟩).trans hr8
      rw [Nat.ModEq] at hm8
      have hlt : a8 < 8 := by dsimp only [a8]; split_ifs <;> decide
      rwa [Nat.mod_eq_of_lt hlt] at hm8
    have hp4 : p % 4 = 1 := by
      dsimp only [a8] at hp8
      split_ifs at hp8 <;> omega
    have hp_ne2 : p ≠ 2 := by omega
    have hmod_S : ∀ s ∈ S, p ≡ res s [MOD s] := fun s hsS ↦
      (hp_mod.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hsS) 8)).trans
        ((hrM.of_dvd (Finset.dvd_prod_of_mem _ hsS)).trans (hr_odd s hsS))
    have hpf_ne0 : ∀ s ∈ D.primeFactors, (s : ZMod p) ≠ 0 := fun s hs_mem hs0 ↦ by
      have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
      have hdvd : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp hs0
      by_cases hs2 : s = 2
      · subst hs2; have := Nat.le_of_dvd two_pos hdvd; have := hp.two_le; omega
      · have hsS : s ∈ S := Finset.mem_erase.mpr ⟨hs2, hs_mem⟩
        have hp_cop : Nat.Coprime p s := coprime_of_modEq_coprime (hmod_S s hsS) (hres s hsS).left
        have hps : p = s := (hs_p.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
        subst hps; rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hp_cop; exact hp.ne_one hp_cop
    have hfactor_sq : ∀ s ∈ D.primeFactors.erase q, IsSquare ((s : ZMod p) ^ D.factorization s) :=
      fun s hs ↦ by
      have hs_mem := Finset.erase_subset _ _ hs
      have hsq_ne : s ≠ q := (Finset.mem_erase.mp hs).left
      have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
      have hs_sq1 : IsSquare (s : ZMod p) := by
        by_cases hs2 : s = 2
        · subst hs2
          have hq_ne2 : q ≠ 2 := hsq_ne.symm
          have hp8_eq : p % 8 = 1 := by
            dsimp only [a8] at hp8
            rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne2] at hp8
          exact (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inl hp8_eq)
        · have hsS : s ∈ S := Finset.mem_erase.mpr ⟨hs2, hs_mem⟩
          have hrs : p ≡ 1 [MOD s] := (hres s hsS).right.right hsq_ne ▸ hmod_S s hsS
          have : Fact s.Prime := ⟨hs_p⟩
          rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hs2]
          have hp_eq : (p : ZMod s) = 1 := by
            rw [← ZMod.natCast_eq_natCast_iff] at hrs; simpa using hrs
          rw [hp_eq]; exact ⟨1, by ring⟩
      exact hs_sq1.pow _
    have hunit_prod : (∏ s ∈ D.primeFactors.erase q, (s : ZMod p) ^ D.factorization s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs ↦ pow_ne_zero _ (hpf_ne0 s (Finset.erase_subset _ _ hs))
    obtain ⟨u, hu⟩ := Finset.isSquare_prod _ hfactor_sq
    have hu_ne : u ≠ 0 := fun h0 ↦ hunit_prod (by rw [hu, h0, mul_zero])
    obtain ⟨k, hk⟩ := hq_odd
    have hq_ne0 : (q : ZMod p) ≠ 0 := hpf_ne0 q hq_mem
    have hD_cast : (D : ZMod p) =
        (q : ZMod p) * ((q : ZMod p) ^ k * u) * ((q : ZMod p) ^ k * u) := by
      have hfac :
          D = q ^ D.factorization q * ∏ s ∈ D.primeFactors.erase q, s ^ D.factorization s := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hD.ne']
        rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ hq_mem]
      have hDc : (D : ZMod p) =
          (q : ZMod p) ^ D.factorization q *
            ∏ s ∈ D.primeFactors.erase q, (s : ZMod p) ^ D.factorization s := by
        have hcon := congrArg (Nat.cast (R := ZMod p)) hfac
        simpa using hcon
      rw [hDc, hk, pow_add, pow_one, pow_mul, hu]
      ring
    obtain ⟨w, hw⟩ := hsqD
    have hw_eq :
        (q : ZMod p) = (w * ((q : ZMod p) ^ k * u)⁻¹) * (w * ((q : ZMod p) ^ k * u)⁻¹) := by
      have hku_ne : (q : ZMod p) ^ k * u ≠ 0 := mul_ne_zero (pow_ne_zero k hq_ne0) hu_ne
      calc (q : ZMod p)
          = (q : ZMod p) * (((q : ZMod p) ^ k * u) * ((q : ZMod p) ^ k * u) *
              (((q : ZMod p) ^ k * u) * ((q : ZMod p) ^ k * u))⁻¹) := by
              rw [mul_inv_cancel₀ (mul_ne_zero hku_ne hku_ne), mul_one]
        _ = (D : ZMod p) * (((q : ZMod p) ^ k * u) * ((q : ZMod p) ^ k * u))⁻¹ := by
              rw [hD_cast]; ring
        _ = (w * w) * (((q : ZMod p) ^ k * u)⁻¹ * ((q : ZMod p) ^ k * u)⁻¹) := by
              rw [hw, mul_inv]
        _ = (w * ((q : ZMod p) ^ k * u)⁻¹) * (w * ((q : ZMod p) ^ k * u)⁻¹) := by ring
    have hq_sq : IsSquare (q : ZMod p) := ⟨w * ((q : ZMod p) ^ k * u)⁻¹, hw_eq⟩
    by_cases hq2 : q = 2
    · subst hq2
      have hp8_eq : p % 8 = 5 := by
        dsimp only [a8] at hp8
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hp8
      have hnot2 : ¬ IsSquare (2 : ZMod p) := by
        rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
      exact hnot2 hq_sq
    · have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hq2, hq_mem⟩
      have hrq : p ≡ res q [MOD q] := hmod_S q hqS
      have : Fact q.Prime := ⟨hq_prime⟩
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2] at hq_sq
      have hp_eq : (p : ZMod q) = (res q : ZMod q) := by rwa [ZMod.natCast_eq_natCast_iff]
      rw [hp_eq] at hq_sq
      exact (hres q hqS).right.left rfl hq_sq

/-- Elementary polylog bound `Real.log x ≤ 8 * x ^ (1 / 8)` for `x ≥ 1`. -/
private lemma log_le_eight_rpow_one_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log x = 8 * Real.log (x ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  linarith

/-- For fixed `Q ≥ 1` and `r` coprime to `Q`, every sufficiently large `X` admits a prime
`p ∈ Finset.Ioc (X / 2) X` with `p ≡ r [MOD Q]`. -/
private lemma exists_prime_modEq_Ioc {Q r : ℕ} (hQ : 1 ≤ Q) (hcop : Nat.Coprime r Q) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ p ∈ Finset.Ioc (X / 2) X, p.Prime ∧ p ≡ r [MOD Q] := by
  obtain ⟨C, _, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap 1 zero_lt_one
  have hφ_pos : 0 < Q.totient := Nat.totient_pos.mpr hQ
  have hφR : (0 : ℝ) < (Q.totient : ℝ) := by cast_linarith only [hφ_pos]
  let T₁ : ℕ := Nat.ceil (Real.exp (max (Q : ℝ) (12 * C * (Q.totient : ℝ))))
  let T₂ : ℕ := (500 * Q.totient) ^ 4
  refine ⟨max 6 (max (2 * T₁) T₂), fun X hX ↦ ?_⟩
  have hX6 : 6 ≤ X := le_trans (le_max_left _ _) hX
  have hX2_ge_T1 : T₁ ≤ X / 2 := by
    have : 2 * T₁ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
    omega
  have hX_ge_T2 : T₂ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX2_3 : 3 ≤ X / 2 := by omega
  have hX3 : 3 ≤ X := by omega
  have hlogX2 : max (Q : ℝ) (12 * C * (Q.totient : ℝ)) ≤ Real.log ((X / 2 : ℕ) : ℝ) := by
    have hexp : Real.exp (max (Q : ℝ) (12 * C * (Q.totient : ℝ))) ≤ ((X / 2 : ℕ) : ℝ) :=
      (Nat.ceil_le).mp hX2_ge_T1
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp)
  have hlog_mono : Real.log ((X / 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by cast_linarith only [hX2_3]) (Nat.cast_le.mpr (Nat.div_le_self X 2))
  have hQ_log2 : (Q : ℝ) ≤ (Real.log ((X / 2 : ℕ) : ℝ)) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact le_trans (le_max_left _ _) hlogX2
  have hQ_log : (Q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) := by
    rw [Real.rpow_one] at hQ_log2 ⊢; exact hQ_log2.trans hlog_mono
  have hsw_X := hSW X Q r hX3 hQ hQ_log hcop
  have hsw_X2 := hSW (X / 2) Q r hX2_3 hQ hQ_log2 hcop
  rw [Real.rpow_one] at hsw_X hsw_X2
  let SX : ℝ := ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ n % Q = r % Q),
    ArithmeticFunction.vonMangoldt n
  let SX2 : ℝ := ∑ n ∈ (Finset.Icc 1 (X / 2)).filter (fun n ↦ n % Q = r % Q),
    ArithmeticFunction.vonMangoldt n
  have herr_of : ∀ {m : ℕ}, 3 ≤ m → 12 * C * (Q.totient : ℝ) ≤ Real.log (m : ℝ) →
      C * (m : ℝ) / Real.log (m : ℝ) ≤ (m : ℝ) / (12 * (Q.totient : ℝ)) := fun {m} hm3 hlog_ge ↦ by
    rw [div_le_div_iff₀ (Real.log_pos (by cast_linarith only [hm3])) (by positivity)]
    nlinarith only [hlog_ge, Nat.cast_nonneg (α := ℝ) m]
  have herr_X := herr_of hX3 ((le_max_right _ _).trans (hlogX2.trans hlog_mono))
  have herr_X2 := herr_of hX2_3 ((le_max_right _ _).trans hlogX2)
  have hSX_lb : (X : ℝ) / (Q.totient : ℝ) - (X : ℝ) / (12 * (Q.totient : ℝ)) ≤ SX := by
    have := (abs_sub_le_iff.mp hsw_X).right
    dsimp only [SX]; linarith only [this, herr_X]
  have hSX2_ub : SX2 ≤
      ((X / 2 : ℕ) : ℝ) / (Q.totient : ℝ) + ((X / 2 : ℕ) : ℝ) / (12 * (Q.totient : ℝ)) := by
    have := (abs_sub_le_iff.mp hsw_X2).left
    dsimp only [SX2]; linarith only [this, herr_X2]
  have hX2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by cast_linarith only [Nat.mul_div_le X 2]
  have hdiff_lb : (X : ℝ) / (3 * (Q.totient : ℝ)) ≤ SX - SX2 := by
    have h1 : ((X / 2 : ℕ) : ℝ) / (Q.totient : ℝ) ≤ (X : ℝ) / (2 * (Q.totient : ℝ)) := by
      rw [show (X : ℝ) / (2 * (Q.totient : ℝ)) = ((X : ℝ) / 2) / (Q.totient : ℝ) by ring]
      exact div_le_div_of_nonneg_right hX2_le (by positivity)
    have h2 : ((X / 2 : ℕ) : ℝ) / (12 * (Q.totient : ℝ)) ≤ (X : ℝ) / (24 * (Q.totient : ℝ)) := by
      rw [show (X : ℝ) / (24 * (Q.totient : ℝ)) = ((X : ℝ) / 2) / (12 * (Q.totient : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hX2_le (by positivity)
    have halg : (X : ℝ) / (3 * (Q.totient : ℝ)) ≤
        ((X : ℝ) / (Q.totient : ℝ) - (X : ℝ) / (12 * (Q.totient : ℝ))) -
          ((X : ℝ) / (2 * (Q.totient : ℝ)) + (X : ℝ) / (24 * (Q.totient : ℝ))) := by
      have hpos : (0 : ℝ) ≤ (X : ℝ) / (Q.totient : ℝ) := by positivity
      linarith [show ((X : ℝ) / (Q.totient : ℝ) - (X : ℝ) / (12 * (Q.totient : ℝ))) -
          ((X : ℝ) / (2 * (Q.totient : ℝ)) + (X : ℝ) / (24 * (Q.totient : ℝ))) =
          (9 / 24 : ℝ) * ((X : ℝ) / (Q.totient : ℝ)) by ring,
        show (X : ℝ) / (3 * (Q.totient : ℝ)) = (8 / 24 : ℝ) * ((X : ℝ) / (Q.totient : ℝ)) by ring]
    linarith
  let I : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun n ↦ n % Q = r % Q)
  have hdiff_eq : SX - SX2 = ∑ n ∈ I, ArithmeticFunction.vonMangoldt n := by
    have hsplit : (Finset.Icc 1 X).filter (fun n ↦ n % Q = r % Q) =
        (Finset.Icc 1 (X / 2)).filter (fun n ↦ n % Q = r % Q) ∪ I := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, I]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (X / 2)).filter (fun n ↦ n % Q = r % Q)) I := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, I] at hn1 hn2
      omega
    rw [show SX = ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ n % Q = r % Q),
        ArithmeticFunction.vonMangoldt n from rfl, hsplit, Finset.sum_union hdisj]
    dsimp only [SX2]; ring
  let P_prop : Finset ℕ := I.filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)
  let P_prime : Finset ℕ := I.filter (fun n ↦ n.Prime)
  have hsum_split : ∑ n ∈ I, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ P_prime, ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ P_prop, ArithmeticFunction.vonMangoldt n) := by
    have h1 : ∀ n ∈ I, ArithmeticFunction.vonMangoldt n =
        (if n.Prime then ArithmeticFunction.vonMangoldt n else 0) +
          (if IsPrimePow n ∧ ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0) := fun n _ ↦ by
      by_cases hp : n.Prime
      · simp [hp]
      · by_cases hpp : IsPrimePow n
        · simp [hp, hpp]
        · rw [ArithmeticFunction.vonMangoldt_apply]; simp [hp, hpp]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hP_prop_ub : ∑ n ∈ P_prop, ArithmeticFunction.vonMangoldt n <
      (X : ℝ) / (3 * (Q.totient : ℝ)) := by
    let B : Finset ℕ := ((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))).image
      (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2)
    have hsub : P_prop ⊆ B := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨⟨_, hnX⟩, _⟩, hpp, hnp⟩ := hn
      obtain ⟨p, k, hp_p, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp only [pow_one] at hnp; exact hnp hp_p
      have hp2 : 2 ≤ p := hp_p.two_le
      have hp_sqrt : p ≤ Nat.sqrt X := by
        rw [Nat.le_sqrt, ← sq]
        exact le_trans (Nat.pow_le_pow_right hp_p.pos hk2) hnX
      have hk_log : k ≤ Nat.log 2 X := by
        refine Nat.le_log_of_pow_le (by decide) ?_
        exact le_trans (Nat.pow_le_pow_left hp2 k) hnX
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp2, hp_sqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hk_log⟩⟩, rfl⟩
    have hcard_B : #B ≤ Nat.sqrt X * Nat.log 2 X := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      have : Nat.sqrt X + 1 - 2 ≤ Nat.sqrt X := by omega
      have : Nat.log 2 X + 1 - 2 ≤ Nat.log 2 X := by omega
      exact Nat.mul_le_mul ‹_› ‹_›
    have hcard_P : #P_prop ≤ Nat.sqrt X * Nat.log 2 X := (Finset.card_le_card hsub).trans hcard_B
    have hterm_le : ∀ n ∈ P_prop,
        ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨⟨hn_lo, hnX⟩, _⟩, _⟩ := hn
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by cast_linarith only [hn_lo]) (Nat.cast_le.mpr hnX))
    have hsum_le : ∑ n ∈ P_prop, ArithmeticFunction.vonMangoldt n ≤
        (Nat.sqrt X * Nat.log 2 X : ℕ) * Real.log (X : ℝ) := by
      calc ∑ n ∈ P_prop, ArithmeticFunction.vonMangoldt n
          ≤ ∑ _n ∈ P_prop, Real.log (X : ℝ) := Finset.sum_le_sum hterm_le
        _ = (#P_prop : ℝ) * Real.log (X : ℝ) := by simp
        _ ≤ ((Nat.sqrt X * Nat.log 2 X : ℕ) : ℝ) * Real.log (X : ℝ) := by gcongr
    have hsqrt_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le X
    have hlog2_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 X : ℕ) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at h1
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [h1, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by cast_linarith only [hX3]
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have hlog_rpow := log_le_eight_rpow_one_eighth hX1
    have hrpow_prod : (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (8 * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 2) =
        128 * (X : ℝ) ^ (3 / 4 : ℝ) := by
      calc (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (8 * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 2)
          = 128 * ((X : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℝ)) := by
              rw [Real.rpow_ofNat]; ring
        _ = 128 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ = 128 * (X : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; norm_num
    have hX14 : (500 * (Q.totient : ℝ)) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hT2 : ((500 * Q.totient : ℝ) ^ 4) ≤ (X : ℝ) := by
        dsimp only [T₂] at hX_ge_T2; cast_linarith only [hX_ge_T2]
      calc (500 * (Q.totient : ℝ))
          = (((500 * (Q.totient : ℝ)) ^ 4) ^ (1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hT2 (by norm_num)
    have hstrict : 128 * (X : ℝ) ^ (3 / 4 : ℝ) < (X : ℝ) / (3 * (Q.totient : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul : 384 * (Q.totient : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) <
          (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
        have hlt : 384 * (Q.totient : ℝ) < (X : ℝ) ^ (1 / 4 : ℝ) := by linarith
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      have hsum1 : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (128 * (X : ℝ) ^ (3 / 4 : ℝ)) * (3 * (Q.totient : ℝ))
          = 384 * (Q.totient : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ < (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := hmul
        _ = (X : ℝ) := hsum1
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    calc ∑ n ∈ P_prop, ArithmeticFunction.vonMangoldt n
        ≤ (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) * Real.log (X : ℝ) := by
            push_cast at hsum_le; exact hsum_le
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by gcongr
      _ = (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (8 * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 2) := by gcongr
      _ = 128 * (X : ℝ) ^ (3 / 4 : ℝ) := hrpow_prod
      _ < (X : ℝ) / (3 * (Q.totient : ℝ)) := hstrict
  have hP_prime_pos : 0 < ∑ n ∈ P_prime, ArithmeticFunction.vonMangoldt n := by
    linarith only [hdiff_lb, hdiff_eq, hsum_split, hP_prop_ub]
  obtain ⟨p, hp_mem⟩ : P_prime.Nonempty := Finset.nonempty_of_ne_empty fun hem ↦ by
    rw [hem, Finset.sum_empty] at hP_prime_pos; exact lt_irrefl 0 hP_prime_pos
  rw [Finset.mem_filter, Finset.mem_filter] at hp_mem
  exact ⟨p, hp_mem.left.left, hp_mem.right, hp_mem.left.right⟩

end PrimeNonResidue

/-! ### 4. Ruzsa's `N ^ (1 / 2) * exp (-α * √(log N))` lower bound -/

section RuzsaFourVarBound

/-- Algebraic quadratic elimination identity for four-variable linear equations `a + b = c + d`
when `a u₀ + b u₁ = c u₂` and `a u₀^2 + b u₁^2 = c u₂^2` in any commutative ring. -/
private lemma four_var_quadratic_elim {R : Type*} [CommRing R] {a b c d u₀ u₁ u₂ : R}
    (hsum : a + b = c + d) (hlin : a * u₀ + b * u₁ = c * u₂)
    (hquad : a * u₀ ^ 2 + b * u₁ ^ 2 = c * u₂ ^ 2) :
    (2 * a * (c - a) * u₀ - 2 * a * b * u₁) ^ 2 - 4 * a * b * c * d * u₁ ^ 2 = 0 := by
  have hc2 : c * (a * u₀ ^ 2 + b * u₁ ^ 2) - (c * u₂) ^ 2 = 0 := by rw [hquad]; ring
  have hlin' : c * u₂ - (a * u₀ + b * u₁) = 0 := sub_eq_zero.mpr hlin.symm
  have hsum' : a + b - c - d = 0 := by rw [sub_sub, hsum, sub_self]
  calc (2 * a * (c - a) * u₀ - 2 * a * b * u₁) ^ 2 - 4 * a * b * c * d * u₁ ^ 2
      = (2 * a * (c - a) * u₀ - 2 * a * b * u₁) ^ 2 - 4 * a * b * c * d * u₁ ^ 2
          - 4 * a * (c - a) * (c * (a * u₀ ^ 2 + b * u₁ ^ 2) - (c * u₂) ^ 2)
          - 4 * a * (c - a) * (c * u₂ + (a * u₀ + b * u₁)) * (c * u₂ - (a * u₀ + b * u₁))
          - 4 * a * b * c * u₁ ^ 2 * (a + b - c - d) := by
            rw [hc2, hlin', hsum']; ring
    _ = 0 := by ring

/-- Extract exact linear equation `L = 0` and remainder `R = 0` from
`((S + 1) * p : ℤ) * L + R = 0` with `|R| < (S + 1) * p`. -/
private lemma int_linear_mod_zero {M L R : ℤ} (hM : 0 ≤ M) (hcomb : M * L + R = 0)
    (hR : |R| < M) : L = 0 ∧ R = 0 := by
  have hL : L = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |L| := Int.one_le_abs hne
    have hge : M ≤ |R| := by
      calc M ≤ M * |L| := le_mul_of_one_le_right hM h1
        _ = |M * L| := by rw [abs_mul, abs_of_nonneg hM]
        _ = |-R| := by congr 1; linarith
        _ = |R| := abs_neg R
    linarith
  exact ⟨hL, by rw [hL, mul_zero, zero_add] at hcomb; exact hcomb⟩

/-- Modular parabola embedding `t ↦ 1 + (S + 1) * p * t + (t ^ 2 % p)` into `Finset.Icc 1 N`. -/
private lemma modular_parabola_decode {a b c d S p N : ℕ} (hS : S = a + b)
    (hsum : a + b = c + d) (hp : 0 < p) (hN : 1 + (S + 1) * p ^ 2 ≤ N)
    {T : Finset ℕ} (hT : ∀ t ∈ T, t < p) :
    let Φ : ℕ → ℤ := fun t ↦ ((1 + (S + 1) * p * t + t ^ 2 % p : ℕ) : ℤ)
    let V : Finset ℤ := T.image Φ
    V ⊆ Finset.Icc (1 : ℤ) N ∧ #V = #T ∧
      ∀ y : Fin 4 → ℤ, (∀ i, y i ∈ V) → SatisfiesLinearEq (fourVarCoeffs a b c d) y →
        ∃ t : Fin 4 → ℕ, (∀ i, t i ∈ T ∧ y i = Φ (t i)) ∧
          (a : ℤ) * (t 0 : ℤ) + (b : ℤ) * (t 1 : ℤ) =
            (c : ℤ) * (t 2 : ℤ) + (d : ℤ) * (t 3 : ℤ) ∧
          (a : ZMod p) * (t 0 : ZMod p) ^ 2 + (b : ZMod p) * (t 1 : ZMod p) ^ 2 =
            (c : ZMod p) * (t 2 : ZMod p) ^ 2 + (d : ZMod p) * (t 3 : ZMod p) ^ 2 := by
  intro Φ V
  have hsub : V ⊆ Finset.Icc (1 : ℤ) N := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have htp : t < p := hT t ht
    have hmod : t ^ 2 % p < p := Nat.mod_lt _ hp
    have hle : 1 + (S + 1) * p * t + t ^ 2 % p ≤ N := by
      have h1 : t ≤ p - 1 := Nat.le_pred_of_lt htp
      have h2 : (S + 1) * p * t ≤ (S + 1) * p * (p - 1) := Nat.mul_le_mul_left _ h1
      have h3 : (S + 1) * p * (p - 1) + p ≤ (S + 1) * p ^ 2 := by
        calc (S + 1) * p * (p - 1) + p
            ≤ (S + 1) * p * (p - 1) + (S + 1) * p := Nat.add_le_add_left
                (Nat.le_mul_of_pos_left p (Nat.succ_pos S)) _
          _ = (S + 1) * p * ((p - 1) + 1) := by ring
          _ = (S + 1) * p ^ 2 := by rw [Nat.sub_add_cancel hp, sq]; ring
      omega
    exact Finset.mem_Icc.mpr ⟨by dsimp only [Φ]; omega, by dsimp only [Φ]; exact_mod_cast hle⟩
  have hcard : #V = #T := Finset.card_image_of_injOn fun t₁ _ t₂ _ heq ↦ by
    have h1 : t₁ ^ 2 % p < (S + 1) * p :=
      lt_of_lt_of_le (Nat.mod_lt _ hp) (Nat.le_mul_of_pos_left p (Nat.succ_pos S))
    have h2 : t₂ ^ 2 % p < (S + 1) * p :=
      lt_of_lt_of_le (Nat.mod_lt _ hp) (Nat.le_mul_of_pos_left p (Nat.succ_pos S))
    have heqN : (S + 1) * p * t₁ + t₁ ^ 2 % p = (S + 1) * p * t₂ + t₂ ^ 2 % p := by
      dsimp only [Φ] at heq; omega
    have hq1 := Nat.mul_add_div (Nat.mul_pos (Nat.succ_pos S) hp) t₁ (t₁ ^ 2 % p)
    have hq2 := Nat.mul_add_div (Nat.mul_pos (Nat.succ_pos S) hp) t₂ (t₂ ^ 2 % p)
    rw [Nat.div_eq_of_lt h1, add_zero] at hq1
    rw [Nat.div_eq_of_lt h2, add_zero] at hq2
    rw [← hq1, ← hq2, heqN]
  refine ⟨hsub, hcard, fun y hy hsol ↦ ?_⟩
  choose t ht hy_eq using fun i : Fin 4 ↦ Finset.mem_image.mp (hy i)
  have hlin : (a : ℤ) * y 0 + (b : ℤ) * y 1 = (c : ℤ) * y 2 + (d : ℤ) * y 3 :=
    (satisfiesLinearEq_fourVarCoeffs_iff a b c d y).mp hsol
  rw [← hy_eq 0, ← hy_eq 1, ← hy_eq 2, ← hy_eq 3] at hlin
  let L : ℤ := (a : ℤ) * t 0 + (b : ℤ) * t 1 - (c : ℤ) * t 2 - (d : ℤ) * t 3
  let R : ℤ := (a : ℤ) * (t 0 ^ 2 % p : ℕ) + (b : ℤ) * (t 1 ^ 2 % p : ℕ) -
    (c : ℤ) * (t 2 ^ 2 % p : ℕ) - (d : ℤ) * (t 3 ^ 2 % p : ℕ)
  have hcomb : ((S + 1) * p : ℤ) * L + R = 0 := by
    simp only [Φ, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hlin
    have hsumZ : (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ) := by exact_mod_cast hsum
    linear_combination hlin - hsumZ
  have hR_bd : |R| < ((S + 1) * p : ℤ) := by
    have hpair : ∀ (x y r₁ r₂ : ℕ), x + y = S → r₁ < p → r₂ < p →
        (0 : ℤ) ≤ (x : ℤ) * r₁ + y * r₂ ∧
          (x : ℤ) * r₁ + y * r₂ ≤ (S : ℤ) * ((p : ℤ) - 1) := fun x y r₁ r₂ hxy hr₁ hr₂ ↦ by
      have hxyZ : (x : ℤ) + y = S := by exact_mod_cast hxy
      exact ⟨by positivity, by nlinarith only [hxyZ, hr₁, hr₂]⟩
    have ha_bd := hpair a b (t 0 ^ 2 % p) (t 1 ^ 2 % p) hS.symm (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    have hc_bd := hpair c d (t 2 ^ 2 % p) (t 3 ^ 2 % p) (hS.trans hsum).symm
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    have hSp : (S : ℤ) * ((p : ℤ) - 1) < ((S + 1) * p : ℤ) := by
      have hp_posZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
      nlinarith only [hp_posZ, Nat.cast_nonneg (α := ℤ) S]
    rw [abs_lt]
    constructor <;> dsimp only [R] <;>
      linarith only [ha_bd.left, ha_bd.right, hc_bd.left, hc_bd.right, hSp]
  obtain ⟨hL0, hR0⟩ := int_linear_mod_zero (by positivity) hcomb hR_bd
  refine ⟨t, fun i ↦ ⟨ht i, (hy_eq i).symm⟩, by dsimp only [L] at hL0; linarith only [hL0], ?_⟩
  have hR_zmod : (R : ZMod p) = 0 := by rw [hR0, Int.cast_zero]
  have hR_zmod' :
      (a : ZMod p) * (t 0 : ZMod p) ^ 2 + (b : ZMod p) * (t 1 : ZMod p) ^ 2 -
        (c : ZMod p) * (t 2 : ZMod p) ^ 2 - (d : ZMod p) * (t 3 : ZMod p) ^ 2 = 0 := by
    dsimp only [R] at hR_zmod
    push_cast at hR_zmod
    simpa only [ZMod.natCast_mod, Nat.cast_pow] using hR_zmod
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact hR_zmod')

/-- Common elimination step in `ZMod p` from an integer linear solution `t` and a quadratic
congruence modulo `p`. -/
private lemma zmod_parabola_elim_identity {a b c d p : ℕ} (hsum : a + b = c + d)
    (t : Fin 4 → ℕ)
    (hlin : (a : ℤ) * (t 0 : ℤ) + (b : ℤ) * (t 1 : ℤ) =
      (c : ℤ) * (t 2 : ℤ) + (d : ℤ) * (t 3 : ℤ))
    (hquad : (a : ZMod p) * (t 0 : ZMod p) ^ 2 + (b : ZMod p) * (t 1 : ZMod p) ^ 2 =
      (c : ZMod p) * (t 2 : ZMod p) ^ 2 + (d : ZMod p) * (t 3 : ZMod p) ^ 2) :
    let u₀ : ℤ := (t 0 : ℤ) - t 3
    let u₁ : ℤ := (t 1 : ℤ) - t 3
    ((2 * (a : ℤ) * ((c : ℤ) - a) * u₀ - 2 * (a : ℤ) * b * u₁ : ℤ) : ZMod p) ^ 2 -
      ((4 * (a : ℤ) * b * c * d : ℤ) : ZMod p) * (u₁ : ZMod p) ^ 2 = 0 := by
  intro u₀ u₁
  let u₂ : ℤ := (t 2 : ℤ) - t 3
  have hsumZ : (a : ZMod p) + (b : ZMod p) = (c : ZMod p) + (d : ZMod p) := by
    have hcon := congrArg (Nat.cast (R := ZMod p)) hsum
    simpa only [Nat.cast_add] using hcon
  have hlin_mod : (a : ZMod p) * (t 0 : ZMod p) + (b : ZMod p) * (t 1 : ZMod p) =
      (c : ZMod p) * (t 2 : ZMod p) + (d : ZMod p) * (t 3 : ZMod p) := by
    have hcon := congrArg (Int.cast (R := ZMod p)) hlin
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcon
  have hlinZ : (a : ZMod p) * (u₀ : ZMod p) + (b : ZMod p) * (u₁ : ZMod p) =
      (c : ZMod p) * (u₂ : ZMod p) := by
    dsimp only [u₀, u₁, u₂]; push_cast
    linear_combination hlin_mod - (t 3 : ZMod p) * hsumZ
  have hquadZ : (a : ZMod p) * (u₀ : ZMod p) ^ 2 + (b : ZMod p) * (u₁ : ZMod p) ^ 2 =
      (c : ZMod p) * (u₂ : ZMod p) ^ 2 := by
    dsimp only [u₀, u₁, u₂]; push_cast
    linear_combination hquad - 2 * (t 3 : ZMod p) * hlin_mod + (t 3 : ZMod p) ^ 2 * hsumZ
  have hpow := four_var_quadratic_elim hsumZ hlinZ hquadZ
  push_cast
  exact hpow

/-- Common parameter inequality relating `(N : ℝ) ^ (1 / 2)` to `p` when
`X = Nat.sqrt ((N - 1) / (S + 1))`, `X / 2 < p`, `2 ≤ S`, `2 ≤ X`, and `1 ≤ N`. -/
private lemma rpow_half_le_mul_prime {S N p X : ℕ} (hS : 2 ≤ S)
    (hX_def : X = Nat.sqrt ((N - 1) / (S + 1))) (hN1 : 1 ≤ N) (hX2 : 2 ≤ X) (hp_gt : X / 2 < p) :
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * (S : ℝ) * (p : ℝ) := by
  have hlt_sq : (N - 1) / (S + 1) < (X + 1) ^ 2 := by
    rw [hX_def, sq]; exact Nat.lt_succ_sqrt ((N - 1) / (S + 1))
  have hN_lt : N - 1 < (S + 1) * (X + 1) ^ 2 := by
    have hdiv := Nat.lt_mul_div_succ (N - 1) (Nat.succ_pos S)
    calc N - 1 < (S + 1) * ((N - 1) / (S + 1) + 1) := hdiv
      _ ≤ (S + 1) * (X + 1) ^ 2 := Nat.mul_le_mul_left _ hlt_sq
  have hN_le : N ≤ (S + 1) * (X + 1) ^ 2 := by omega
  have hS1_le : S + 1 ≤ S ^ 2 := by nlinarith only [hS]
  have hN_bd : N ≤ 16 * S ^ 2 * p ^ 2 := by
    calc N ≤ (S + 1) * (X + 1) ^ 2 := hN_le
      _ ≤ S ^ 2 * (4 * p) ^ 2 := by gcongr; omega
      _ = 16 * S ^ 2 * p ^ 2 := by ring
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity),
    show (4 * (S : ℝ) * (p : ℝ)) ^ 2 = 16 * (S : ℝ) ^ 2 * (p : ℝ) ^ 2 by ring]
  cast_linarith only [hN_bd]

private lemma four_var_all_equal_of_t013 {a b c d : ℕ} (hc : 0 < c) (hsum : a + b = c + d)
    {t : Fin 4 → ℕ}
    (hlin : (a : ℤ) * (t 0 : ℤ) + (b : ℤ) * (t 1 : ℤ) =
      (c : ℤ) * (t 2 : ℤ) + (d : ℤ) * (t 3 : ℤ))
    (ht03 : t 0 = t 3) (ht13 : t 1 = t 3) {Φ : ℕ → ℤ} {y : Fin 4 → ℤ}
    (hy : ∀ i, y i = Φ (t i)) (hnt : ∃ i j : Fin 4, y i ≠ y j) : False := by
  have ht23 : t 2 = t 3 := by
    have hsumZ : (a : ℤ) + b = c + d := by exact_mod_cast hsum
    have hlin' : (c : ℤ) * (t 2 : ℤ) = (c : ℤ) * (t 3 : ℤ) := by
      rw [ht03, ht13] at hlin
      linear_combination (t 3 : ℤ) * hsumZ - hlin
    have hcZ : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
    exact_mod_cast mul_left_cancel₀ hcZ hlin'
  have hall : ∀ i : Fin 4, y i = y 3 := fun i ↦ by
    rw [hy i, hy 3]
    fin_cases i <;> dsimp
    · rw [ht03]
    · rw [ht13]
    · rw [ht23]
  obtain ⟨i, j, hij⟩ := hnt
  exact hij ((hall i).trans (hall j).symm)

private lemma int_eq_zero_of_zmod_prime_and_abs_lt {p : ℕ} (z : ℤ)
    (hz : (z : ZMod p) = 0) (hlt : |z| < (p : ℤ)) : z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨q, hq⟩ := hz
  by_contra hne
  have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs (fun hq0 ↦ hne (by rw [hq, hq0, mul_zero]))
  have hle : (p : ℤ) ≤ |z| := by
    rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg p) hq1
  linarith only [hlt, hle]

private lemma int_lin_comb_three_eq_zero {u v w x y z B m : ℤ} {p : ℕ}
    (huvw : u + v + w = 0) (hu : |u| ≤ B) (hv : |v| ≤ 2 * B) (hw : |w| ≤ 2 * B)
    (hx0 : 0 ≤ x) (hxm : x ≤ m) (hy0 : 0 ≤ y) (hym : y ≤ m) (hz0 : 0 ≤ z) (hzm : z ≤ m)
    (h5 : 5 * B * m < (p : ℤ))
    (hmod : ((u * (x - z) + v * (y - z) : ℤ) : ZMod p) = 0) :
    u * x + v * y + w * z = 0 := by
  have heq : u * (x - z) + v * (y - z) = u * x + v * y + w * z := by
    linear_combination -z * huvw
  rw [heq] at hmod
  have h0 : |u * x| ≤ B * m := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_mul hu hxm hx0 (le_trans (abs_nonneg u) hu)
  have h1 : |v * y| ≤ 2 * B * m := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul hv hym hy0 (le_trans (abs_nonneg v) hv)
  have h2 : |w * z| ≤ 2 * B * m := by
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul hw hzm hz0 (le_trans (abs_nonneg w) hw)
  have hbd : |u * x + v * y + w * z| < (p : ℤ) := by
    have habs : |u * x + v * y + w * z| ≤ |u * x| + |v * y| + |w * z| :=
      (abs_add_le (u * x + v * y) (w * z)).trans (add_le_add (abs_add_le (u * x) (v * y)) le_rfl)
    linarith only [habs, h0, h1, h2, h5]
  exact int_eq_zero_of_zmod_prime_and_abs_lt _ hmod hbd

/-- Square case `a * b * c * d = k ^ 2` of Ruzsa's lower bound. -/
private lemma exists_fourVar_genusOne_avoiding_bound_sq {a b c d k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hk_eq : k ^ 2 = a * b * c * d) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log N)) ≤
        (avoidingEqNum (fourVarCoeffs a b c d) N : ℝ) := by
  let S : ℕ := a + b
  have hS_pos : 0 < S := by omega
  have hS_ge2 : 2 ≤ S := by omega
  have hS3_ge8 : 8 ≤ S ^ 3 := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_left hS_ge2 3
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hk_eq
    have : 0 < a * b * c * d := by positivity
    omega
  have hk_le_S2 : k ≤ S ^ 2 := by
    have h1 : a * b ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : c * d ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hD_le : k ^ 2 ≤ (S ^ 2) ^ 2 := calc k ^ 2 = (a * b) * (c * d) := by rw [hk_eq]; ring
      _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul h1 h2
      _ = (S ^ 2) ^ 2 := (sq _).symm
    nlinarith only [hD_le, hk_pos]
  have hsumZ : (a : ℤ) + b = c + d := by exact_mod_cast hsum
  have hab_ne_k : (a : ℤ) * b ≠ (k : ℤ) := fun heq ↦ by
    have heqN : a * b = k := by exact_mod_cast heq
    have hprod : a * b = c * d := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) (by
      calc (a * b) * (a * b) = k ^ 2 := by rw [heqN, sq]
        _ = a * b * c * d := hk_eq
        _ = (a * b) * (c * d) := by ring)
    have h0 : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
      have hprodZ : (a : ℤ) * b = c * d := by exact_mod_cast hprod
      linear_combination (a : ℤ) * hsumZ - hprodZ
    rcases mul_eq_zero.mp h0 with h | h <;> [exact hac_ne (by omega); exact had_ne (by omega)]
  have had_ne_k : (a : ℤ) * d ≠ (k : ℤ) := fun heq ↦ by
    have heqN : a * d = k := by exact_mod_cast heq
    have hprod : a * d = b * c := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hd) (by
      calc (a * d) * (a * d) = k ^ 2 := by rw [heqN, sq]
        _ = a * b * c * d := hk_eq
        _ = (a * d) * (b * c) := by ring)
    have h0 : ((a : ℤ) - c) * ((c : ℤ) + d) = 0 := by
      have hprodZ : (a : ℤ) * d = b * c := by exact_mod_cast hprod
      linear_combination (c : ℤ) * hsumZ + hprodZ
    rcases mul_eq_zero.mp h0 with h | h
    · exact hac_ne (by omega)
    · omega
  let u₀ : ℤ := (a : ℤ) * ((c : ℤ) - a)
  let v₁ : ℤ := -((a : ℤ) * b + k)
  let w₁ : ℤ := (a : ℤ) * b + k - u₀
  let v₂ : ℤ := -((a : ℤ) * b - k)
  let w₂ : ℤ := (a : ℤ) * b - k - u₀
  have hw₁_eq : w₁ = (a : ℤ) * d + k := by dsimp only [w₁, u₀]; linear_combination (a : ℤ) * hsumZ
  have hw₂_eq : w₂ = (a : ℤ) * d - k := by dsimp only [w₂, u₀]; linear_combination (a : ℤ) * hsumZ
  have hu₀_ne : u₀ ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr ha.ne') (by omega)
  have hv₁_ne : v₁ ≠ 0 := by
    have : (0 : ℤ) < (a : ℤ) * b + k := by positivity
    dsimp only [v₁]; omega
  have hw₁_ne : w₁ ≠ 0 := by
    have : (0 : ℤ) < (a : ℤ) * d + k := by positivity
    rw [hw₁_eq]; omega
  have hv₂_ne : v₂ ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hab_ne_k)
  have hw₂_ne : w₂ ≠ 0 := by rw [hw₂_eq]; exact sub_ne_zero.mpr had_ne_k
  obtain ⟨C₁, hC₁, hbeh₁⟩ :=
    exists_threeVar_genusOne_avoiding u₀ v₁ w₁ hu₀_ne hv₁_ne hw₁_ne (by dsimp only [w₁]; ring)
  obtain ⟨C₂, hC₂, hbeh₂⟩ :=
    exists_threeVar_genusOne_avoiding u₀ v₂ w₂ hu₀_ne hv₂_ne hw₂_ne (by dsimp only [w₂]; ring)
  let K₀ : ℝ := 96 * (S : ℝ) ^ 4
  have hK₀_ge : 1 ≤ K₀ := by
    have hS4 : (1 : ℝ) ≤ (S : ℝ) ^ 4 := one_le_pow₀ (by cast_linarith only [hS_pos])
    dsimp only [K₀]; linarith only [hS4]
  let α : ℝ := C₁ + C₂ + Real.log K₀ + 1
  have hα_pos : 0 < α := by
    have hlogK := Real.log_nonneg hK₀_ge
    dsimp only [α]; linarith only [hC₁, hC₂, hlogK]
  let X₀ : ℕ := 16 * S ^ 3
  let N₀ : ℕ := max (Nat.ceil (Real.exp 1)) (1 + (S + 1) * X₀ ^ 2)
  refine ⟨α, hα_pos, N₀, fun N hN ↦ ?_⟩
  have hN_exp : Real.exp 1 ≤ (N : ℝ) := Nat.ceil_le.mp (le_trans (le_max_left _ _) hN)
  have hN_sq : 1 + (S + 1) * X₀ ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ 1 + (S + 1) * X₀ ^ 2) hN_sq
  let X : ℕ := Nat.sqrt ((N - 1) / (S + 1))
  have hX_ge : X₀ ≤ X := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < S + 1)]
    calc X₀ * X₀ * (S + 1) = (S + 1) * X₀ ^ 2 := by ring
      _ ≤ N - 1 := by omega
  have hX₀_ge128 : 128 ≤ X₀ := by dsimp only [X₀]; omega
  have hX_ge_2 : 2 ≤ X := by omega
  have hX2_ne0 : X / 2 ≠ 0 := by omega
  obtain ⟨p, hp_prime, hp_gt, hp_le_2⟩ := Nat.exists_prime_lt_and_le_two_mul (X / 2) hX2_ne0
  have hp_le_X : p ≤ X := le_trans hp_le_2 (by omega)
  have hp_pos : 0 < p := hp_prime.pos
  have hp_gt_8S3 : 8 * S ^ 3 < p := by
    have hS3_le : 8 * S ^ 3 ≤ X₀ / 2 := by dsimp only [X₀]; omega
    omega
  have hN_bd : 1 + (S + 1) * p ^ 2 ≤ N := by
    have hp_sq : p ^ 2 ≤ (N - 1) / (S + 1) := by rw [sq]; exact Nat.le_sqrt.mp hp_le_X
    have hmul : (S + 1) * p ^ 2 ≤ N - 1 := calc (S + 1) * p ^ 2 = p ^ 2 * (S + 1) := by ring
      _ ≤ (N - 1) / (S + 1) * (S + 1) := Nat.mul_le_mul_right _ hp_sq
      _ ≤ N - 1 := Nat.div_mul_le_self _ _
    omega
  let m : ℕ := p / (4 * S ^ 3)
  have hm_ge2 : 2 ≤ m := by
    dsimp only [m]
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 4 * S ^ 3)]
    omega
  have hm_ge1 : 1 ≤ m := by omega
  have hm_lt_p : 4 * S ^ 3 * m ≤ p := Nat.mul_div_le p (4 * S ^ 3)
  have hp_lt_m1 : p < 4 * S ^ 3 * (m + 1) := Nat.lt_mul_div_succ p (by positivity)
  have hp_le_8S3m : p ≤ 8 * S ^ 3 * m := by nlinarith only [hp_lt_m1, hm_ge1]
  have hm_le_p : m ≤ p := Nat.div_le_self _ _
  have hm_le_N : m ≤ N := by
    have hX_sq : X ^ 2 ≤ N := by
      rw [sq]
      exact le_trans (Nat.sqrt_le _) (le_trans (Nat.div_le_self _ _) (by omega))
    have hX_le_sq : X ≤ X ^ 2 := by nlinarith only [hX_ge_2]
    omega
  obtain ⟨A₁, hA₁_sub, hA₁_av, hA₁_card⟩ := hbeh₁ m hm_ge1
  obtain ⟨A₂, hA₂_sub, hA₂_av, hA₂_card⟩ := hbeh₂ m hm_ge1
  let Sys : Fin 2 → Fin 1 → Fin 3 → ℤ :=
    fun r _ ↦ if r = 0 then ![u₀, v₁, w₁] else ![u₀, v₂, w₂]
  have hSys_triv : ∀ r : Fin 2, IsTranslationInvariantSystem (Sys r) := fun r _ ↦ by
    rw [isTranslationInvariantEq_iff, Fin.sum_univ_three]
    fin_cases r
    · change u₀ + v₁ + w₁ = 0
      dsimp only [w₁]; ring
    · change u₀ + v₂ + w₂ = 0
      dsimp only [w₂]; ring
  let R : Fin 2 → Finset ℤ := fun r ↦ if r = 0 then A₁ else A₂
  have hR_sub : ∀ r : Fin 2, R r ⊆ Finset.Icc (1 : ℤ) m := fun r ↦ by
    fin_cases r <;> dsimp only [R] <;> simp [hA₁_sub, hA₂_sub]
  have hR_av : ∀ r : Fin 2, AvoidsLinearSystem (R r) (Sys r) := fun r y hy hsol ↦ by
    fin_cases r
    · exact hA₁_av y (by simpa [R] using hy) ⟨by simpa [Sys] using hsol.1 0, hsol.2⟩
    · exact hA₂_av y (by simpa [R] using hy) ⟨by simpa [Sys] using hsol.1 0, hsol.2⟩
  obtain ⟨A, hA_sub, hA_av, hA_prod, _⟩ :=
    exists_finset_avoiding_systems_of_sub Sys hSys_triv hR_sub hR_av
  let T : Finset ℕ := A.image Int.toNat
  have hT_lt : ∀ t ∈ T, t < p := fun t ht ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    have hzIcc := Finset.mem_Icc.mp (hA_sub hz)
    have htm : z.toNat ≤ m := by omega
    have hm_lt : m < p := by nlinarith only [hm_lt_p, hS3_ge8, hm_ge1]
    exact lt_of_le_of_lt htm hm_lt
  have hT_memA : ∀ t ∈ T, (t : ℤ) ∈ A ∧ t ≤ m := fun t ht ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    have hzIcc := Finset.mem_Icc.mp (hA_sub hz)
    have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
    exact ⟨hzn ▸ hz, by omega⟩
  have hT_card : #T = #A := Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hz1 := Finset.mem_Icc.mp (hA_sub hz₁)
    have hz2 := Finset.mem_Icc.mp (hA_sub hz₂)
    omega
  let Φ : ℕ → ℤ := fun t ↦ ((1 + (S + 1) * p * t + t ^ 2 % p : ℕ) : ℤ)
  let V : Finset ℤ := T.image Φ
  obtain ⟨hV_sub, hV_card, hV_dec⟩ := modular_parabola_decode rfl hsum hp_pos hN_bd hT_lt
  change V ⊆ Finset.Icc (1 : ℤ) N at hV_sub
  change #V = #T at hV_card
  have hV_av : AvoidsLinearEq V (fourVarCoeffs a b c d) := fun y hy hsol ↦ by
    obtain ⟨t, ht, hlin, hquad⟩ := hV_dec y hy hsol.1
    have hzmod := zmod_parabola_elim_identity hsum t hlin hquad
    let z₀ : ℤ := (t 0 : ℤ) - t 3
    let z₁ : ℤ := (t 1 : ℤ) - t 3
    have : Fact p.Prime := ⟨hp_prime⟩
    have h4_ne : (4 : ZMod p) ≠ 0 := by
      intro h40
      have hdvd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 p).mp h40)
      omega
    have hfact :
        (4 : ZMod p) * (((u₀ * z₀ + v₁ * z₁ : ℤ) : ZMod p) *
          ((u₀ * z₀ + v₂ * z₁ : ℤ) : ZMod p)) = 0 := by
      have hk_cast :
          ((4 * (a : ℤ) * b * c * d : ℤ) : ZMod p) = (4 : ZMod p) * (k : ZMod p) ^ 2 := by
        have hk_int : (4 : ℤ) * (a : ℤ) * b * c * d = 4 * (k : ℤ) ^ 2 := by
          have : (k : ℤ) ^ 2 = (a : ℤ) * b * c * d := by exact_mod_cast hk_eq
          linarith only [this]
        rw [hk_int]; push_cast; ring
      have hlhs : ((u₀ * z₀ + v₁ * z₁ : ℤ) : ZMod p) * ((u₀ * z₀ + v₂ * z₁ : ℤ) : ZMod p) *
            (4 : ZMod p) =
          ((2 * (a : ℤ) * ((c : ℤ) - a) * z₀ - 2 * (a : ℤ) * b * z₁ : ℤ) : ZMod p) ^ 2 -
            ((4 * (a : ℤ) * b * c * d : ℤ) : ZMod p) * (z₁ : ZMod p) ^ 2 := by
        rw [hk_cast]
        dsimp only [u₀, v₁, v₂]
        push_cast
        ring
      rw [mul_comm (4 : ZMod p), hlhs]
      exact hzmod
    have hor : ((u₀ * z₀ + v₁ * z₁ : ℤ) : ZMod p) = 0 ∨
        ((u₀ * z₀ + v₂ * z₁ : ℤ) : ZMod p) = 0 :=
      mul_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left h4_ne)
    have ht_le : ∀ i : Fin 4, (t i : ℤ) ≤ (m : ℤ) := fun i ↦ by
      exact_mod_cast (hT_memA (t i) (ht i).1).2
    have ht_nn : ∀ i : Fin 4, (0 : ℤ) ≤ (t i : ℤ) := fun _ ↦ Nat.cast_nonneg _
    have hu₀_bd : |u₀| ≤ (S : ℤ) ^ 2 := by
      have hca : |(c : ℤ) - a| ≤ (S : ℤ) := by rw [abs_le]; constructor <;> omega
      have ha_le : (a : ℤ) ≤ (S : ℤ) := by omega
      rw [show u₀ = (a : ℤ) * ((c : ℤ) - a) from rfl, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg a)]
      calc (a : ℤ) * |(c : ℤ) - a| ≤ (S : ℤ) * (S : ℤ) := by gcongr
        _ = (S : ℤ) ^ 2 := (sq _).symm
    have h5S2_lt : 5 * (S : ℤ) ^ 2 * (m : ℤ) < (p : ℤ) := by
      have h5 : 5 * S ^ 2 < 4 * S ^ 3 := by nlinarith only [hS_ge2]
      have h5m : 5 * S ^ 2 * m < p := by nlinarith only [h5, hm_ge1, hm_lt_p]
      exact_mod_cast h5m
    have hkill : ∀ (v w : ℤ), u₀ + v + w = 0 → |v| ≤ 2 * (S : ℤ) ^ 2 → |w| ≤ 2 * (S : ℤ) ^ 2 →
        ((u₀ * z₀ + v * z₁ : ℤ) : ZMod p) = 0 →
        u₀ * (t 0 : ℤ) + v * (t 1 : ℤ) + w * (t 3 : ℤ) = 0 := fun v w hvw hv_bd hw_bd hz ↦
      int_lin_comb_three_eq_zero hvw hu₀_bd hv_bd hw_bd
        (ht_nn 0) (ht_le 0) (ht_nn 1) (ht_le 1) (ht_nn 3) (ht_le 3) h5S2_lt hz
    have hab_le_S2 : (a : ℤ) * b ≤ (S : ℤ) ^ 2 := by
      have haS : (a : ℤ) ≤ (S : ℤ) := by omega
      have hbS : (b : ℤ) ≤ (S : ℤ) := by omega
      nlinarith only [haS, hbS]
    have had_le_S2 : (a : ℤ) * d ≤ (S : ℤ) ^ 2 := by
      have haS : (a : ℤ) ≤ (S : ℤ) := by omega
      have hdS : (d : ℤ) ≤ (S : ℤ) := by omega
      nlinarith only [haS, hdS]
    have hk_le_S2Z : (k : ℤ) ≤ (S : ℤ) ^ 2 := by exact_mod_cast hk_le_S2
    have htwo : u₀ * (t 0 : ℤ) + v₁ * (t 1 : ℤ) + w₁ * (t 3 : ℤ) = 0 ∨
        u₀ * (t 0 : ℤ) + v₂ * (t 1 : ℤ) + w₂ * (t 3 : ℤ) = 0 := by
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
      have hpm_bd : ∀ {x : ℤ}, 0 ≤ x → x ≤ (S : ℤ) ^ 2 →
          |x + k| ≤ 2 * (S : ℤ) ^ 2 ∧ |x - k| ≤ 2 * (S : ℤ) ^ 2 := fun hx0 hxS ↦
        ⟨abs_le.mpr ⟨by linarith only [hx0, hxS, hk_le_S2Z, hk_nn],
            by linarith only [hxS, hk_le_S2Z]⟩,
         abs_le.mpr ⟨by linarith only [hx0, hxS, hk_le_S2Z],
            by linarith only [hxS, hk_le_S2Z, hk_nn]⟩⟩
      exact hor.imp
        (fun hz1 ↦ hkill v₁ w₁ (by dsimp only [w₁]; ring)
          ((abs_neg _).trans_le (hpm_bd (by positivity) hab_le_S2).left)
          (hw₁_eq ▸ (hpm_bd (by positivity) had_le_S2).left) hz1)
        (fun hz2 ↦ hkill v₂ w₂ (by dsimp only [w₂]; ring)
          ((abs_neg _).trans_le (hpm_bd (by positivity) hab_le_S2).right)
          (hw₂_eq ▸ (hpm_bd (by positivity) had_le_S2).right) hz2)
    let yt : Fin 3 → ℤ := ![(t 0 : ℤ), (t 1 : ℤ), (t 3 : ℤ)]
    have hyt_mem : ∀ i : Fin 3, yt i ∈ A := fun i ↦ by
      fin_cases i <;> dsimp only [yt] <;> exact (hT_memA _ (ht _).left).left
    have hkill_idx : ∀ (idx : Fin 2), SatisfiesLinearSystem (Sys idx) yt → t 0 = t 3 ∧ t 1 = t 3 :=
      fun idx hsat ↦ by
        by_contra hne
        apply hA_av idx yt hyt_mem ⟨hsat, ?_⟩
        by_cases h03 : t 0 = t 3
        · refine ⟨1, 2, fun heq ↦ hne ⟨h03, ?_⟩⟩
          change (t 1 : ℤ) = (t 3 : ℤ) at heq; exact Int.ofNat.inj heq
        · refine ⟨0, 2, fun heq ↦ h03 ?_⟩
          change (t 0 : ℤ) = (t 3 : ℤ) at heq; exact Int.ofNat.inj heq
    have ht013 : t 0 = t 3 ∧ t 1 = t 3 := htwo.elim
      (fun h1 ↦ hkill_idx 0 fun _ ↦ by
        rw [satisfiesLinearEq_iff, Fin.sum_univ_three]; simpa [Sys, yt, add_assoc] using h1)
      (fun h2 ↦ hkill_idx 1 fun _ ↦ by
        rw [satisfiesLinearEq_iff, Fin.sum_univ_three]; simpa [Sys, yt, add_assoc] using h2)
    exact four_var_all_equal_of_t013 hc hsum hlin ht013.left ht013.right (Φ := Φ)
      (fun i ↦ (ht i).right) hsol.right
  have hm_posR : (0 : ℝ) < (m : ℝ) := by cast_linarith only [hm_ge1]
  have hprod_lb :
      (m : ℝ) ^ 2 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))) ≤
        (#A₁ : ℝ) * (#A₂ : ℝ) := by
    have hmul := mul_le_mul hA₁_card hA₂_card (by positivity) (by positivity)
    calc (m : ℝ) ^ 2 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ)))
        = ((m : ℝ) * Real.exp (-C₁ * Real.sqrt (Real.log (m : ℝ)))) *
            ((m : ℝ) * Real.exp (-C₂ * Real.sqrt (Real.log (m : ℝ)))) := by
            have hexp_eq : Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))) =
                Real.exp (-C₁ * Real.sqrt (Real.log (m : ℝ))) *
                  Real.exp (-C₂ * Real.sqrt (Real.log (m : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_eq]; ring
      _ ≤ (#A₁ : ℝ) * (#A₂ : ℝ) := hmul
  have hA_prod' : (#A₁ : ℝ) * (#A₂ : ℝ) ≤ (#A : ℝ) * (2 * (m : ℝ) + 1) := by
    have h1 := hA_prod (by decide)
    rw [Fin.prod_univ_two] at h1
    simpa [R] using h1
  have hm21 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by cast_linarith only [hm_ge1]
  have hA_lb :
      (m : ℝ) / 3 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))) ≤ (#A : ℝ) := by
    have hmul : (m : ℝ) * ((m : ℝ) / 3 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ)))) ≤
        (m : ℝ) * (#A : ℝ) := by
      calc (m : ℝ) * ((m : ℝ) / 3 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))))
          = ((m : ℝ) ^ 2 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ)))) / 3 := by ring
        _ ≤ ((#A₁ : ℝ) * (#A₂ : ℝ)) / 3 := div_le_div_of_nonneg_right hprod_lb (by norm_num)
        _ ≤ ((#A : ℝ) * (2 * (m : ℝ) + 1)) / 3 := div_le_div_of_nonneg_right hA_prod' (by norm_num)
        _ ≤ ((#A : ℝ) * (3 * (m : ℝ))) / 3 := by gcongr
        _ = (m : ℝ) * (#A : ℝ) := by ring
    exact le_of_mul_le_mul_left hmul hm_posR
  have hp_rpow := rpow_half_le_mul_prime hS_ge2 rfl hN1 hX_ge_2 hp_gt
  have hN_le_Km : (N : ℝ) ^ (1 / 2 : ℝ) / K₀ ≤ (m : ℝ) / 3 := by
    have hp_leR : (p : ℝ) ≤ 8 * (S : ℝ) ^ 3 * (m : ℝ) := by cast_linarith only [hp_le_8S3m]
    have hK₀_pos : 0 < K₀ := by positivity
    rw [div_le_div_iff₀ hK₀_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ 32 * (S : ℝ) ^ 4 * (m : ℝ) := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * (S : ℝ) * (p : ℝ) := hp_rpow
        _ ≤ 4 * (S : ℝ) * (8 * (S : ℝ) ^ 3 * (m : ℝ)) := by gcongr
        _ = 32 * (S : ℝ) ^ 4 * (m : ℝ) := by ring
    dsimp only [K₀]
    linarith only [h1]
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hm_posR (Nat.cast_le.mpr hm_le_N)
  have hsqrtm_le : Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_le_sqrt hlogm_le
  have hlogN1 : 1 ≤ Real.log (N : ℝ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hN_exp)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) :=
    (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt hlogN1)
  have hexp_le : Real.exp (-α * Real.sqrt (Real.log (N : ℝ))) ≤
      K₀⁻¹ * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))) := by
    have hK₀_pos : 0 < K₀ := by positivity
    have hK₀_inv : K₀⁻¹ = Real.exp (-Real.log K₀) := by rw [Real.exp_neg, Real.exp_log hK₀_pos]
    rw [hK₀_inv, ← Real.exp_add, Real.exp_le_exp]
    have hlogK := Real.log_nonneg hK₀_ge
    have hmul_log : Real.log K₀ ≤ Real.log K₀ * Real.sqrt (Real.log (N : ℝ)) :=
      le_mul_of_one_le_right hlogK hsqrt_ge1
    have hmul_C : (C₁ + C₂) * Real.sqrt (Real.log (m : ℝ)) ≤
        (C₁ + C₂) * Real.sqrt (Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrtm_le (by linarith only [hC₁, hC₂])
    dsimp only [α]
    nlinarith only [hmul_log, hmul_C, hsqrt_ge1]
  have hV_lb : (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ))) ≤ (#V : ℝ) := by
    rw [hV_card, hT_card]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ)))
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) *
            (K₀⁻¹ * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ)))) := by gcongr
      _ = ((N : ℝ) ^ (1 / 2 : ℝ) / K₀) * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))) := by
            ring
      _ ≤ (m : ℝ) / 3 * Real.exp (-(C₁ + C₂) * Real.sqrt (Real.log (m : ℝ))) := by gcongr
      _ ≤ (#A : ℝ) := hA_lb
  exact hV_lb.trans (Nat.cast_le.mpr (le_avoidingEqNum_of_subset hV_sub hV_av))


/-- Nonsquare case `¬ IsSquare (a * b * c * d)` of Ruzsa's lower bound. -/
private lemma exists_fourVar_genusOne_avoiding_bound_nonsq {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d) (hac_ne : a ≠ c)
    (hns : ¬ IsSquare (a * b * c * d)) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log N)) ≤
        (avoidingEqNum (fourVarCoeffs a b c d) N : ℝ) := by
  let S : ℕ := a + b
  have hS_ge2 : 2 ≤ S := by omega
  let D : ℕ := a * b * c * d
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd
  obtain ⟨Q, r, hQ_pos, hcop, hns_mod⟩ := exists_modEq_nonsquare_zmod hD_pos hns
  obtain ⟨X₀, hSWp⟩ := exists_prime_modEq_Ioc hQ_pos hcop
  let α : ℝ := Real.log (4 * (S : ℝ)) + 1
  have hα_pos : 0 < α := by
    have h2 : 0 ≤ Real.log (4 * (S : ℝ)) := Real.log_nonneg (by cast_linarith only [hS_ge2])
    dsimp only [α]; linarith only [h2]
  let X₀_min : ℕ := max (max X₀ 2) (2 * S + 4)
  let N₀ : ℕ := max (Nat.ceil (Real.exp 1)) (1 + (S + 1) * X₀_min ^ 2)
  refine ⟨α, hα_pos, N₀, fun N hN ↦ ?_⟩
  have hN_exp : Real.exp 1 ≤ (N : ℝ) := Nat.ceil_le.mp (le_trans (le_max_left _ _) hN)
  have hN_sq : 1 + (S + 1) * X₀_min ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ 1 + (S + 1) * X₀_min ^ 2) hN_sq
  let X : ℕ := Nat.sqrt ((N - 1) / (S + 1))
  have hX_ge : X₀_min ≤ X := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < S + 1)]
    calc X₀_min * X₀_min * (S + 1) = (S + 1) * X₀_min ^ 2 := by ring
      _ ≤ N - 1 := by omega
  have hX_ge_X0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
  have hX_ge_2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
  have hX_ge_S : 2 * S + 4 ≤ X := le_trans (le_max_right _ _) hX_ge
  obtain ⟨p, hp_Ioc, hp_prime, hp_mod⟩ := hSWp X hX_ge_X0
  have hp_gt : X / 2 < p := (Finset.mem_Ioc.mp hp_Ioc).1
  have hp_le_X : p ≤ X := (Finset.mem_Ioc.mp hp_Ioc).2
  have hp_gt_S2 : S + 2 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  have hN_bd : 1 + (S + 1) * p ^ 2 ≤ N := by
    have hp_sq : p ^ 2 ≤ (N - 1) / (S + 1) := by rw [sq]; exact Nat.le_sqrt.mp hp_le_X
    have hmul : (S + 1) * p ^ 2 ≤ N - 1 := calc (S + 1) * p ^ 2 = p ^ 2 * (S + 1) := by ring
      _ ≤ (N - 1) / (S + 1) * (S + 1) := Nat.mul_le_mul_right _ hp_sq
      _ ≤ N - 1 := Nat.div_mul_le_self _ _
    omega
  let T : Finset ℕ := Finset.range p
  let Φ : ℕ → ℤ := fun t ↦ ((1 + (S + 1) * p * t + t ^ 2 % p : ℕ) : ℤ)
  let V : Finset ℤ := T.image Φ
  obtain ⟨hV_sub, hV_card, hV_dec⟩ :=
    modular_parabola_decode rfl hsum hp_pos hN_bd (fun t ht ↦ Finset.mem_range.mp ht)
  change V ⊆ Finset.Icc (1 : ℤ) N at hV_sub
  change #V = #T at hV_card
  have hV_av : AvoidsLinearEq V (fourVarCoeffs a b c d) := fun y hy hsol ↦ by
    obtain ⟨t, ht, hlin, hquad⟩ := hV_dec y hy hsol.1
    have hzmod := zmod_parabola_elim_identity hsum t hlin hquad
    let z₀ : ℤ := (t 0 : ℤ) - t 3
    let z₁ : ℤ := (t 1 : ℤ) - t 3
    have : Fact p.Prime := ⟨hp_prime⟩
    have hns_p : ¬ IsSquare (D : ZMod p) := hns_mod p hp_prime hp_mod
    have hz1_0 : (z₁ : ZMod p) = 0 := by
      by_contra hz1_ne
      have h2p : (2 : ZMod p) ≠ 0 := by
        intro h20
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20)
        omega
      let w : ZMod p :=
        ((2 * (a : ℤ) * ((c : ℤ) - a) * z₀ - 2 * (a : ℤ) * b * z₁ : ℤ) : ZMod p) *
          (2 * (z₁ : ZMod p))⁻¹
      have h2z : 2 * (z₁ : ZMod p) ≠ 0 := mul_ne_zero h2p hz1_ne
      have hw_sq : (D : ZMod p) = w * w := by
        have hzmod' :
            ((2 * (a : ℤ) * ((c : ℤ) - a) * z₀ - 2 * (a : ℤ) * b * z₁ : ℤ) : ZMod p) ^ 2 =
              (D : ZMod p) * (2 * (z₁ : ZMod p)) ^ 2 := by
          have h4D : ((4 * (a : ℤ) * b * c * d : ℤ) : ZMod p) * (z₁ : ZMod p) ^ 2 =
              (D : ZMod p) * (2 * (z₁ : ZMod p)) ^ 2 := by
            dsimp only [D]; push_cast; ring
          rw [← h4D]; exact sub_eq_zero.mp hzmod
        have hinv :
            ((2 * (z₁ : ZMod p)) ^ 2)⁻¹ = (2 * (z₁ : ZMod p))⁻¹ * (2 * (z₁ : ZMod p))⁻¹ := by
          rw [sq, mul_inv]
        calc (D : ZMod p)
            = (D : ZMod p) * (2 * (z₁ : ZMod p)) ^ 2 * ((2 * (z₁ : ZMod p)) ^ 2)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h2z), mul_one]
          _ = ((2 * (a : ℤ) * ((c : ℤ) - a) * z₀ - 2 * (a : ℤ) * b * z₁ : ℤ) : ZMod p) ^ 2 *
                ((2 * (z₁ : ZMod p))⁻¹ * (2 * (z₁ : ZMod p))⁻¹) := by
                rw [← hzmod', hinv]
          _ = w * w := by dsimp only [w]; rw [sq]; ring
      exact hns_p ⟨w, hw_sq⟩
    have hz0_0 : (z₀ : ZMod p) = 0 := by
      change ((2 * (a : ℤ) * ((c : ℤ) - a) * z₀ - 2 * (a : ℤ) * b * z₁ : ℤ) : ZMod p) ^ 2 -
          ((4 * (a : ℤ) * b * c * d : ℤ) : ZMod p) * (z₁ : ZMod p) ^ 2 = 0 at hzmod
      rw [hz1_0, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sq_eq_zero_iff] at hzmod
      push_cast at hzmod
      rw [hz1_0, mul_zero, sub_zero] at hzmod
      have h2a_ne : (2 : ZMod p) * (a : ZMod p) * ((c : ZMod p) - (a : ZMod p)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · intro h20
          have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20); omega
        · intro ha0; have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp ha0); omega
        · intro hca0
          have hcaS : |(c : ℤ) - a| ≤ (S : ℤ) := by rw [abs_le]; constructor <;> omega
          have hca0' : ((c : ℤ) - a : ℤ) = 0 :=
            int_eq_zero_of_zmod_prime_and_abs_lt _ (by push_cast; exact hca0) (by omega)
          exact hac_ne (by omega)
      exact (mul_eq_zero.mp hzmod).resolve_left h2a_ne
    have hti3 : ∀ i : Fin 4, (((t i : ℤ) - t 3 : ℤ) : ZMod p) = 0 → t i = t 3 := fun i hz ↦ by
      have hmod : (t i : ZMod p) = (t 3 : ZMod p) := sub_eq_zero.mp (by push_cast at hz; exact hz)
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (ht i).left),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (ht 3).left)] at hmod
      exact hmod
    exact four_var_all_equal_of_t013 hc hsum hlin (hti3 0 hz0_0) (hti3 1 hz1_0) (Φ := Φ)
      (fun i ↦ (ht i).right) hsol.right
  have hp_rpow := rpow_half_le_mul_prime hS_ge2 rfl hN1 hX_ge_2 hp_gt
  have hlogN1 : 1 ≤ Real.log (N : ℝ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hN_exp)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) :=
    (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt hlogN1)
  have hexp_le : (4 * (S : ℝ)) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ))) ≤ 1 := by
    have h4S_pos : 0 < 4 * (S : ℝ) := by positivity
    rw [← Real.exp_log h4S_pos, ← Real.exp_add, Real.exp_le_one_iff]
    have hmul := le_mul_of_one_le_right
      (Real.log_nonneg (by cast_linarith only [hS_ge2] : (1 : ℝ) ≤ 4 * (S : ℝ))) hsqrt_ge1
    have hα_def : α = Real.log (4 * (S : ℝ)) + 1 := rfl
    nlinarith only [hmul, hsqrt_ge1, hα_def]
  have hV_lb : (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ))) ≤ (#V : ℝ) := by
    rw [hV_card, Finset.card_range p]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ)))
        ≤ (4 * (S : ℝ) * (p : ℝ)) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ))) := by gcongr
      _ = (p : ℝ) * (4 * (S : ℝ) * Real.exp (-α * Real.sqrt (Real.log (N : ℝ)))) := by ring
      _ ≤ (p : ℝ) * 1 := by gcongr
      _ = (p : ℝ) := mul_one _
  exact hV_lb.trans (Nat.cast_le.mpr (le_avoidingEqNum_of_subset hV_sub hV_av))

/-- **Ruzsa's lower bound for four-variable genus-one equations**: for positive integers
`a, b, c, d` with `a + b = c + d` defining a genus-one equation `a * x₁ + b * x₂ = c * y₁ + d * y₂`,
there exist `α > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`,
`(N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log N)) ≤`
`(avoidingEqNum (fourVarCoeffs a b c d) N : ℝ)`. -/
theorem exists_fourVar_genusOne_avoiding_bound {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d)
    (hgen : IsGenusOneEq (fourVarCoeffs a b c d)) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt (Real.log N)) ≤
        (avoidingEqNum (fourVarCoeffs a b c d) N : ℝ) := by
  have hnot_g2 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) :=
    (not_isGenusOneEq_fourVarCoeffs_iff ha hb hc hd hsum).not.mp (not_not.mpr hgen)
  have hac_ne : a ≠ c := fun h ↦ hnot_g2 (Or.inl ⟨h, by omega⟩)
  have had_ne : a ≠ d := fun h ↦ hnot_g2 (Or.inr ⟨h, by omega⟩)
  by_cases hsqD : IsSquare (a * b * c * d)
  · obtain ⟨k, hk⟩ := hsqD
    exact exists_fourVar_genusOne_avoiding_bound_sq ha hb hc hd hsum hac_ne had_ne
      (by rw [sq, hk])
  · exact exists_fourVar_genusOne_avoiding_bound_nonsq ha hb hc hd hsum hac_ne hsqD

end RuzsaFourVarBound

/-! ### 5. Sharpness witnesses for genus-two four-variable equations -/

section Sharpness

/-- Every four-variable genus-two equation (`(a = c ∧ b = d) ∨ (a = d ∧ b = c)`) collapses to
`avoidingEqNum (fourVarCoeffs a b c d) m ≤ 1` under all-equal triviality. -/
theorem avoidingEqNum_fourVar_genusTwo_le_one {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d)
    (hg2 : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) (m : ℕ) :
    avoidingEqNum (fourVarCoeffs a b c d) m ≤ 1 :=
  avoidingEqNum_le_one_of_not_isGenusOneEq (isTranslationInvariantEq_fourVarCoeffs hsum)
    ((not_isGenusOneEq_fourVarCoeffs_iff ha hb hc hd hsum).mpr hg2) m

/-- Concrete asymmetric genus-two sharpness witness `x₁ + 2 * x₂ = 2 * y₁ + y₂`: every subset
avoiding nontrivial solutions under all-equal triviality has cardinality at most `1`. -/
theorem avoidingEqNum_one_two_two_one_le_one (m : ℕ) :
    avoidingEqNum (fourVarCoeffs 1 2 2 1) m ≤ 1 :=
  avoidingEqNum_fourVar_genusTwo_le_one (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr ⟨rfl, rfl⟩) m

end Sharpness

end Additive
