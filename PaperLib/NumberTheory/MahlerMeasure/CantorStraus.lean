/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.Height.Absolute

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The Cantor–Straus Confluent Vandermonde Inequality for Mahler Measures

This module establishes the algebraic-analytic core of the Cantor–Straus confluent Vandermonde
method for effective lower bounds on the Mahler measure of algebraic numbers, together with the
Capelli prime-power degree-drop reduction and an explicit lower bound in degree two. All results
are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.log_mahlerMeasure_ge_log_three_halves_of_natDegree_eq_two`: every quadratic algebraic
  non-root-of-unity satisfies $\log(3/2) \le \log M(x)$.
* `PaperLib.exists_lower_degree_mahlerMeasure_le_of_prime_pow_degree_lt`: Capelli's degree-drop
  reduction when $[\mathbb{Q}(x^p) : \mathbb{Q}] < [\mathbb{Q}(x) : \mathbb{Q}]$ for a prime $p$.
* `PaperLib.cantorStraus_log_mahlerMeasure_ineq`: the Cantor–Straus confluent Vandermonde
  inequality relating $\log M(\alpha)$ to sums over a finite set of primes $\mathcal{P}$ and an
  auxiliary multiplicity parameter $m \ge 1$.

## References

* D. G. Cantor and E. G. Straus, "On a conjecture of D. H. Lehmer", *Acta Arithmetica* **42**
  (1982), no. 1, 97–100, DOI: `10.4064/aa-42-1-97-100`; correction, *Acta Arithmetica* **42**
  (1983), no. 3, 327.
* P. M. Voutier, "An effective lower bound for the height of algebraic numbers", *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, DOI: `10.4064/aa-74-1-81-95`.
-/

public section

open Finset Module NumberField Polynomial
open scoped Nat

namespace PaperLib

/-! ### Elementary divisibility and combinatorial helpers -/

private lemma int_dvd_of_cast_eq_mul_isIntegral {a : ℤ} {n : ℕ} (hn : 0 < n) {s : ℂ}
    (hs : IsIntegral ℤ s) (heq : (a : ℂ) = (n : ℂ) * s) : (n : ℤ) ∣ a := by
  let q : ℚ := (a : ℚ) / (n : ℚ)
  have hq_cast : (q : ℂ) = s := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply mul_left_cancel₀ hn0
    rw [← heq]
    simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    field_simp [hn0]
  have hq_int : IsIntegral ℤ q := by
    have h1 : IsIntegral ℤ (algebraMap ℚ ℂ q) := by simpa [hq_cast] using hs
    exact isIntegral_algebraMap_iff.mp h1
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨b, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : (a : ℚ) = (n : ℚ) * (b : ℚ) := by
    have hq_eq : (b : ℚ) = (a : ℚ) / (n : ℚ) := hb
    field_simp [hn0] at hq_eq
    linarith
  exact_mod_cast hmul

private lemma sum_range_choose_eq (N t : ℕ) :
    ∑ j ∈ range N, j.choose t = N.choose (t + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_range_choose_sq_le (N t : ℕ) :
    (∑ j ∈ range N, ((j.choose t : ℝ)) ^ 2) ≤
      ((N : ℝ) / ((t : ℝ) + 1)) * ((N : ℝ) ^ t / (t ! : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hchoose_le : ∀ j ∈ range N, (j.choose t : ℝ) ≤ ((N - 1).choose t : ℝ) := fun j hj => by
    exact_mod_cast Nat.choose_le_choose t (Nat.le_sub_one_of_lt (mem_range.mp hj))
  have h1 : (∑ j ∈ range N, ((j.choose t : ℝ)) ^ 2) ≤
      ((N - 1).choose t : ℝ) * ∑ j ∈ range N, (j.choose t : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hchoose_le j hj) (Nat.cast_nonneg _)
  have hsum : ∑ j ∈ range N, (j.choose t : ℝ) = (N.choose (t + 1) : ℝ) := by
    exact_mod_cast sum_range_choose_eq N t
  have hrec : (N.choose (t + 1) : ℝ) = ((N : ℝ) / ((t : ℝ) + 1)) * ((N - 1).choose t : ℝ) := by
    have hnat : N.choose (t + 1) * (t + 1) = N * (N - 1).choose t := by
      cases N with
      | zero => omega
      | succ k =>
        simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq k t).symm
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff ht1.ne']
    have hcast : (N.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = (N : ℝ) * ((N - 1).choose t : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hch_bound : ((N - 1).choose t : ℝ) ≤ (N : ℝ) ^ t / (t ! : ℝ) := by
    have hfac : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    rw [le_div_iff₀ hfac]
    have hnat : (N - 1).choose t * t ! ≤ N ^ t := by
      calc (N - 1).choose t * t ! = (N - 1).descFactorial t := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ (N - 1) ^ t := Nat.descFactorial_le_pow (N - 1) t
        _ ≤ N ^ t := Nat.pow_le_pow_left (Nat.sub_le N 1) t
    exact_mod_cast hnat
  calc (∑ j ∈ range N, ((j.choose t : ℝ)) ^ 2)
      ≤ ((N - 1).choose t : ℝ) * (N.choose (t + 1) : ℝ) := hsum ▸ h1
    _ = ((N : ℝ) / ((t : ℝ) + 1)) * ((N - 1).choose t : ℝ) ^ 2 := by rw [hrec]; ring
    _ ≤ ((N : ℝ) / ((t : ℝ) + 1)) * ((N : ℝ) ^ t / (t ! : ℝ)) ^ 2 := by
        gcongr

/-! ### Explicit quadratic lower bound -/

/-- **Explicit Mahler-measure lower bound in degree two.** Every algebraic number $x$ of degree
$2$ over $\mathbb{Q}$ in a characteristic-zero field that is not a root of unity satisfies
$\log(3/2) \le \log M(x)$. -/
theorem log_mahlerMeasure_ge_log_three_halves_of_natDegree_eq_two {F : Type*} [Field F]
    [CharZero F] {x : F} (hx : IsAlgebraic ℚ x) (hd : (minpoly ℚ x).natDegree = 2)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    Real.log (3 / 2 : ℝ) ≤ Real.log (TauCeti.mahlerMeasure x) := by
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  refine Real.log_le_log h32 ?_
  set P : ℤ[X] := TauCeti.primitiveMinpoly x
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos x
  by_cases hlc2 : 2 ≤ P.leadingCoeff
  · have h2 : (2 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast hlc2
    exact (by norm_num : (3 / 2 : ℝ) ≤ 2).trans (h2.trans (TauCeti.leadingCoeff_le_mahlerMeasure x))
  have hlc1 : P.leadingCoeff = 1 := by omega
  have hmon : P.Monic := hlc1
  have hdegP : P.natDegree = 2 := by rw [TauCeti.natDegree_primitiveMinpoly, hd]
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hmon.map _
  have hPc_deg : Pc.natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegP]
  have hroots_card : Pc.roots.card = 2 := by
    rw [IsAlgClosed.splits Pc |>.natDegree_eq_card_roots |>.symm, hPc_deg]
  obtain ⟨z₁, z₂, hroots_eq⟩ := Multiset.card_eq_two.mp hroots_card
  have hPc_fac : Pc = (X - C z₁) * (X - C z₂) := by
    have hsp := (IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPc_mon
    rw [hroots_eq] at hsp
    simpa [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_singleton] using hsp
  have hM_eq : TauCeti.mahlerMeasure x = max 1 ‖z₁‖ * max 1 ‖z₂‖ := by
    rw [TauCeti.mahlerMeasure_def, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    change ‖Pc.leadingCoeff‖ * (Pc.roots.map fun a => max 1 ‖a‖).prod = _
    rw [hPc_mon.leadingCoeff, norm_one, one_mul, hroots_eq]
    simp
  set b : ℤ := P.coeff 1
  set c : ℤ := P.coeff 0
  have hb_eq : z₁ + z₂ = -(b : ℂ) := by
    have hc1 : Pc.coeff 1 = (b : ℂ) := by simp [Pc, b]
    have hfac1 : ((X - C z₁) * (X - C z₂)).coeff 1 = -(z₁ + z₂) := by
      simp [sub_eq_add_neg, add_mul, mul_add, coeff_X, coeff_C]; ring
    rw [hPc_fac, hfac1] at hc1
    linear_combination -hc1
  have hc_eq : z₁ * z₂ = (c : ℂ) := by
    have hc0 : Pc.coeff 0 = (c : ℂ) := by simp [Pc, c]
    have hfac0 : ((X - C z₁) * (X - C z₂)).coeff 0 = z₁ * z₂ := by simp [coeff_mul]
    rw [hPc_fac, hfac0] at hc0
    exact hc0
  have hx0 : x ≠ 0 := by rintro rfl; rw [minpoly.zero, natDegree_X] at hd; omega
  have hM_gt_one : 1 < TauCeti.mahlerMeasure x := by
    refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure x) (Ne.symm fun hm => ?_)
    rcases (TauCeti.mahlerMeasure_eq_one_iff hx).mp hm with rfl | ⟨n, hn, hxn⟩
    · exact hx0 rfl
    · exact hnot n hn hxn
  have hP_irr : Irreducible P := TauCeti.irreducible_primitiveMinpoly hx
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hP_irr.isUnit_or_isUnit hQ with h | h
    · exact not_isUnit_X h
    · have hQ0 : Q ≠ 0 := by rintro rfl; simp only [mul_zero] at hQ; exact hmon.ne_zero hQ
      have hQdeg : Q.natDegree = 1 := by
        rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hdegP; omega
      have := Polynomial.natDegree_eq_zero_of_isUnit h; omega
  have hmax_le_M : max ‖z₁‖ ‖z₂‖ ≤ TauCeti.mahlerMeasure x := by
    rw [hM_eq]
    rcases le_total ‖z₁‖ ‖z₂‖ with h | h
    · rw [max_eq_right h]
      calc ‖z₂‖ = 1 * ‖z₂‖ := (one_mul _).symm
        _ ≤ max 1 ‖z₁‖ * max 1 ‖z₂‖ :=
            mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
    · rw [max_eq_left h]
      calc ‖z₁‖ = ‖z₁‖ * 1 := (mul_one _).symm
        _ ≤ max 1 ‖z₁‖ * max 1 ‖z₂‖ :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) zero_le_one (by positivity)
  by_cases hc2 : 2 ≤ |c|
  · have hnorm_prod : (2 : ℝ) ≤ ‖z₁‖ * ‖z₂‖ := by
      rw [← norm_mul, hc_eq, Complex.norm_intCast]; exact_mod_cast hc2
    have hM_ge : ‖z₁‖ * ‖z₂‖ ≤ TauCeti.mahlerMeasure x := by
      rw [hM_eq]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
    linarith
  have hc_cases : c = 1 ∨ c = -1 := by rcases abs_cases c with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hre_sum : z₁.re + z₂.re = -(b : ℝ) := by simpa using congrArg Complex.re hb_eq
  have him_sum : z₁.im + z₂.im = 0 := by simpa using congrArg Complex.im hb_eq
  have hre_mul : z₁.re * z₂.re - z₁.im * z₂.im = (c : ℝ) := by
    simpa using congrArg Complex.re hc_eq
  have him_mul : z₁.re * z₂.im + z₁.im * z₂.re = 0 := by
    simpa using congrArg Complex.im hc_eq
  rcases hc_cases with hc1 | hcm1
  · by_cases hb3 : 3 ≤ |b|
    · have htri : (3 : ℝ) ≤ ‖z₁‖ + ‖z₂‖ := by
        have h1 : (3 : ℝ) ≤ ‖-(b : ℂ)‖ := by
          rw [norm_neg, Complex.norm_intCast]; exact_mod_cast hb3
        exact (hb_eq ▸ h1).trans (norm_add_le z₁ z₂)
      have hmax : (3 / 2 : ℝ) ≤ max ‖z₁‖ ‖z₂‖ := by
        rcases le_total ‖z₁‖ ‖z₂‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      exact hmax.trans hmax_le_M
    · exfalso
      have hb_le : (b : ℝ) ^ 2 ≤ 4 := by
        have hbi : b ^ 2 ≤ 4 := by nlinarith [abs_le.mp (show |b| ≤ 2 by omega)]
        exact_mod_cast hbi
      rw [hc1, Int.cast_one] at hre_mul
      have hnorm1 : ‖z₁‖ = 1 := by
        have hnsq : Complex.normSq z₁ = 1 := by
          rw [Complex.normSq_apply]
          by_cases him : z₁.im = 0
          · have him2 : z₂.im = 0 := by linarith
            rw [him, him2, mul_zero, sub_zero] at hre_mul
            have hdisc : (z₁.re - z₂.re) ^ 2 = (b : ℝ) ^ 2 - 4 := by
              linear_combination (z₁.re + z₂.re - (b : ℝ)) * hre_sum - 4 * hre_mul
            have hsq0 : (z₁.re - z₂.re) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
            have heq : z₁.re = z₂.re := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
            rw [← heq] at hre_mul; nlinarith
          · have heq_re : z₁.re = z₂.re := by
              have hfac : z₁.im * (z₂.re - z₁.re) = 0 := by
                linear_combination him_mul - z₁.re * him_sum
              rcases mul_eq_zero.mp hfac with h | h
              · exact absurd h him
              · linarith
            have hz2im : z₂.im = -z₁.im := by linarith
            rw [← heq_re, hz2im] at hre_mul; nlinarith
        rw [Complex.norm_def, hnsq, Real.sqrt_one]
      have hnorm2 : ‖z₂‖ = 1 := by
        have hmul : ‖z₁‖ * ‖z₂‖ = 1 := by rw [← norm_mul, hc_eq, hc1]; simp
        rwa [hnorm1, one_mul] at hmul
      rw [hM_eq, hnorm1, hnorm2] at hM_gt_one
      norm_num at hM_gt_one
  · rw [hcm1, Int.cast_neg, Int.cast_one] at hre_mul
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hP_eq : P = X ^ 2 - 1 := by
        ext n
        rcases n with _ | _ | _ | n
        · simp [c, hcm1]
        · simp [b, hb0, coeff_one]
        · have h2 : P.coeff 2 = 1 := by rw [← hdegP]; exact hmon.leadingCoeff
          simp [h2, coeff_one]
        · have hgt : P.natDegree < n + 3 := by omega
          simp [coeff_eq_zero_of_natDegree_lt hgt, coeff_one]
      have hPx : aeval x P = 0 := TauCeti.aeval_primitiveMinpoly hx
      rw [hP_eq] at hPx
      exact hnot 2 (by decide) (sub_eq_zero.mp (by simpa using hPx))
    have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ b ^ 2 := by nlinarith [Int.one_le_abs hb_ne, sq_abs b]
      exact_mod_cast this
    have him1 : z₁.im = 0 := by
      by_contra him
      have heq_re : z₁.re = z₂.re := by
        have hfac : z₁.im * (z₂.re - z₁.re) = 0 := by
          linear_combination him_mul - z₁.re * him_sum
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd h him
        · linarith
      have hz2im : z₂.im = -z₁.im := by linarith
      rw [← heq_re, hz2im] at hre_mul
      nlinarith [sq_nonneg z₁.re, sq_nonneg z₁.im]
    have him2 : z₂.im = 0 := by linarith
    have hprod_re : z₁.re * z₂.re = -1 := by rw [him1, him2] at hre_mul; linarith
    have hnorm1 : ‖z₁‖ = |z₁.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him1]; simp [Real.sqrt_mul_self_eq_abs]
    have hnorm2 : ‖z₂‖ = |z₂.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him2]; simp [Real.sqrt_mul_self_eq_abs]
    set t : ℝ := max |z₁.re| |z₂.re|
    have hprod_abs : |z₁.re| * |z₂.re| = 1 := by rw [← abs_mul, hprod_re]; norm_num
    have ht_ge_one : 1 ≤ t := by
      by_contra hlt
      push Not at hlt
      have h1 : |z₁.re| < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : |z₂.re| < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
      nlinarith [abs_nonneg z₁.re, abs_nonneg z₂.re]
    have hdiff_sq : (t - t⁻¹) ^ 2 = (b : ℝ) ^ 2 := by
      have hpair : (t - t⁻¹) ^ 2 = (|z₁.re| - |z₂.re|) ^ 2 := by
        rcases le_total |z₁.re| |z₂.re| with hle | hle
        · have ht : t = |z₂.re| := max_eq_right hle
          have hinv : t⁻¹ = |z₁.re| := (eq_inv_of_mul_eq_one_left (ht ▸ hprod_abs)).symm
          rw [hinv, ht]; ring
        · have ht : t = |z₁.re| := max_eq_left hle
          have hinv : t⁻¹ = |z₂.re| := (eq_inv_of_mul_eq_one_right (ht ▸ hprod_abs)).symm
          rw [hinv, ht]
      rw [hpair, sub_sq, sq_abs, sq_abs, mul_assoc, hprod_abs]
      have hsq : (z₁.re + z₂.re) ^ 2 = (-(b : ℝ)) ^ 2 := congrArg (· ^ 2) hre_sum
      nlinarith [hsq, hprod_re]
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
    have ht_inv_le : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht_ge_one).trans ht_ge_one
    have ht_quad : 1 ≤ t - t⁻¹ := by nlinarith [hdiff_sq, hb1]
    have ht_sq : 0 ≤ t ^ 2 - t - 1 := by
      have hmul := mul_le_mul_of_nonneg_left ht_quad ht_pos.le
      rw [mul_sub, mul_inv_cancel₀ ht_pos.ne'] at hmul
      nlinarith
    have ht_ge : (3 / 2 : ℝ) ≤ max ‖z₁‖ ‖z₂‖ := by
      rw [hnorm1, hnorm2]
      change (3 / 2 : ℝ) ≤ t
      nlinarith
    exact ht_ge.trans hmax_le_M

/-! ### Capelli prime-power degree-drop reduction -/

/-- **Capelli prime-power degree-drop reduction.** If $x \in \mathbb{C}$ is algebraic over
$\mathbb{Q}$ of degree $d \ge 2$, is not a root of unity, and satisfies
$[\mathbb{Q}(x^p) : \mathbb{Q}] < d$ for a prime $p$, then there exists an algebraic element
$y \in \mathbb{C}$ with $y \ne 0$, $y^n \ne 1$ for all $n \ge 1$,
$1 \le [\mathbb{Q}(y) : \mathbb{Q}] < d$, and $\log M(y) \le \log M(x)$. -/
theorem exists_lower_degree_mahlerMeasure_le_of_prime_pow_degree_lt {x : ℂ}
    (hx : IsAlgebraic ℚ x) (hd : 2 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) {p : ℕ} (hp : p.Prime)
    (hlt : (minpoly ℚ (x ^ p)).natDegree < (minpoly ℚ x).natDegree) :
    ∃ y : ℂ, IsAlgebraic ℚ y ∧ y ≠ 0 ∧ (∀ n : ℕ, 0 < n → y ^ n ≠ 1) ∧
      1 ≤ (minpoly ℚ y).natDegree ∧ (minpoly ℚ y).natDegree < (minpoly ℚ x).natDegree ∧
      Real.log (TauCeti.mahlerMeasure y) ≤ Real.log (TauCeti.mahlerMeasure x) := by
  have hx_int : IsIntegral ℚ x := hx.isIntegral
  have hxp_int : IsIntegral ℚ (x ^ p) := hx_int.pow p
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [minpoly.zero, natDegree_X] at hd
    omega
  have hxp0 : x ^ p ≠ 0 := pow_ne_zero p hx0
  have hxp_not : ∀ n : ℕ, 0 < n → (x ^ p) ^ n ≠ 1 := fun n hn h => by
    rw [← pow_mul] at h
    exact hnot (p * n) (Nat.mul_pos hp.pos hn) h
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {x ^ p}
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {x}
  have hKL : K ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact IntermediateField.pow_mem L (IntermediateField.mem_adjoin_simple_self ℚ x) p
  have hfinK : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hxp_int
  have hfinL : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hx_int
  have hdimK : finrank ℚ K = (minpoly ℚ (x ^ p)).natDegree :=
    IntermediateField.adjoin.finrank hxp_int
  have hdimL : finrank ℚ L = (minpoly ℚ x).natDegree :=
    IntermediateField.adjoin.finrank hx_int
  have hdp_pos : 0 < (minpoly ℚ (x ^ p)).natDegree := minpoly.natDegree_pos hxp_int
  let xK : ℂ := x
  have hxK_int : IsIntegral K xK := hx_int.tower_top
  set f : K[X] := minpoly K xK
  set r : ℕ := f.natDegree
  have hfinLK : finrank K (IntermediateField.adjoin K {xK}) = r :=
    IntermediateField.adjoin.finrank hxK_int
  have hL_eq : L = (IntermediateField.adjoin K {xK}).restrictScalars ℚ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact IntermediateField.mem_adjoin_simple_self K xK
    · intro z hz
      have hle : IntermediateField.adjoin K {xK} ≤ IntermediateField.extendScalars hKL := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact IntermediateField.mem_adjoin_simple_self ℚ x
      exact hle hz
  have htower : (minpoly ℚ (x ^ p)).natDegree * r = (minpoly ℚ x).natDegree := by
    have h1 := Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {xK})
    rw [hdimK, hfinLK] at h1
    have h2 : finrank ℚ (IntermediateField.adjoin K {xK}) = finrank ℚ L := by
      have heq : (IntermediateField.adjoin K {xK}).restrictScalars ℚ = L := hL_eq.symm
      rw [← heq]; rfl
    rw [h2, hdimL] at h1; exact h1
  have hr_ge_two : 2 ≤ r := by
    by_contra hr1
    have hr_pos : 0 < r := minpoly.natDegree_pos hxK_int
    have hr_eq : r = 1 := by omega
    rw [hr_eq, mul_one] at htower; omega
  let xpK : K := ⟨x ^ p, IntermediateField.mem_adjoin_simple_self ℚ (x ^ p)⟩
  have hf_dvd : f ∣ X ^ p - C xpK := minpoly.dvd K xK (by simp [xpK, xK])
  have hf_mon : f.Monic := minpoly.monic hxK_int
  have hr_le_p : r ≤ p := by
    have hdeg_rhs : (X ^ p - C xpK : K[X]).natDegree = p := by
      rw [natDegree_sub_C, natDegree_X_pow]
    have hne_rhs : (X ^ p - C xpK : K[X]) ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hdeg_rhs, natDegree_zero] at this
      exact hp.ne_zero this
    rw [← hdeg_rhs]
    exact Polynomial.natDegree_le_of_dvd hf_dvd hne_rhs
  rcases eq_or_lt_of_le hr_le_p with hrp | hr_lt_p
  · -- Subcase 1: r = p, so y = x ^ p has the exact same Mahler measure.
    refine ⟨x ^ p, hxp_int.isAlgebraic, hxp0, hxp_not, hdp_pos, hlt, ?_⟩
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
      TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁, NumberField.absLogHeight₁_pow,
      ← htower, hrp]
    push_cast; ring_nf; rfl
  · -- Subcase 2: 2 ≤ r < p, construct y ∈ K with y ^ p = x ^ p via Bézout.
    set fc : ℂ[X] := f.map (algebraMap K ℂ)
    have hfc_mon : fc.Monic := hf_mon.map _
    have hfc_deg : fc.natDegree = r := by
      rw [natDegree_map_eq_of_injective (algebraMap K ℂ).injective]
    have hfc_dvd : fc ∣ X ^ p - C (x ^ p) := by
      simpa [fc, xpK] using Polynomial.map_dvd (algebraMap K ℂ) hf_dvd
    let c0K : K := (-1 : K) ^ r * f.coeff 0
    have hc0_eq : (c0K : ℂ) = fc.roots.prod := by
      have hsp := (IsAlgClosed.splits fc).eq_prod_roots_of_monic hfc_mon
      have heval0 := congrArg (Polynomial.eval 0) hsp
      simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X,
        eval_C, zero_sub] at heval0
      have hneg : (fc.roots.map fun a => -a).prod = (-1 : ℂ) ^ fc.roots.card * fc.roots.prod := by
        rw [show (fun a : ℂ => -a) = (fun a : ℂ => (-1 : ℂ) * a) by ext a; ring]
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
      rw [hneg, (IsAlgClosed.splits fc).natDegree_eq_card_roots.symm, hfc_deg] at heval0
      have hc0_eval : fc.eval 0 = (f.coeff 0 : ℂ) := by
        rw [← coeff_zero_eq_eval_zero]; simp [fc]
      rw [hc0_eval] at heval0
      calc (c0K : ℂ) = (-1 : ℂ) ^ r * (f.coeff 0 : ℂ) := by simp [c0K]
        _ = (-1 : ℂ) ^ r * ((-1 : ℂ) ^ r * fc.roots.prod) := by rw [heval0]
        _ = ((-1 : ℂ) * (-1 : ℂ)) ^ r * fc.roots.prod := by rw [← mul_assoc, ← mul_pow]
        _ = fc.roots.prod := by norm_num
    have hc0_pow : (c0K : ℂ) ^ p = (x ^ p) ^ r := by
      rw [hc0_eq, ← show (fc.roots.map (fun z => z ^ p)).prod = fc.roots.prod ^ p from
        Multiset.prod_hom fc.roots (powMonoidHom (α := ℂ) p)]
      have hmap : fc.roots.map (fun z => z ^ p) = Multiset.replicate r (x ^ p) := by
        have hcard : fc.roots.card = r := by
          rw [← (IsAlgClosed.splits fc).natDegree_eq_card_roots, hfc_deg]
        rw [Multiset.eq_replicate]
        refine ⟨by simp [hcard], fun w hw => ?_⟩
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
        have hfz : fc.eval z = 0 := (Polynomial.mem_roots hfc_mon.ne_zero).mp hz
        obtain ⟨g, hg⟩ := hfc_dvd
        have hsub : (X ^ p - C (x ^ p)).eval z = 0 := by rw [hg, eval_mul, hfz, zero_mul]
        simpa [sub_eq_zero] using hsub
      rw [hmap, Multiset.prod_replicate]
    have hc0_ne : c0K ≠ 0 := by
      intro h0
      have h0c : (c0K : ℂ) = 0 := by simp [h0]
      rw [h0c, zero_pow hp.ne_zero] at hc0_pow
      exact pow_ne_zero r hxp0 hc0_pow.symm
    have hcop : Nat.Coprime r p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hr_lt_p)).symm
    let u : ℤ := Nat.gcdA r p
    let v : ℤ := Nat.gcdB r p
    have hbez : (r : ℤ) * u + (p : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab r p
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h.symm
    let yK : K := c0K ^ u * xpK ^ v
    let y : ℂ := yK
    have hyp : y ^ p = x ^ p := by
      have hy_val : y = (c0K : ℂ) ^ u * (x ^ p) ^ v := by
        change K.val (c0K ^ u * xpK ^ v) = _
        rw [map_mul, map_zpow₀, map_zpow₀]; rfl
      calc y ^ p = ((c0K : ℂ) ^ u * (x ^ p) ^ v) ^ p := by rw [hy_val]
        _ = ((c0K : ℂ) ^ p) ^ u * (x ^ p) ^ ((p : ℤ) * v) := by
            rw [mul_pow, ← zpow_natCast ((c0K : ℂ) ^ u), ← zpow_mul, mul_comm u (p : ℤ),
              zpow_mul, zpow_natCast, ← zpow_natCast ((x ^ p) ^ v), ← zpow_mul, mul_comm v (p : ℤ)]
        _ = ((x ^ p) ^ r) ^ u * (x ^ p) ^ ((p : ℤ) * v) := by rw [hc0_pow]
        _ = (x ^ p) ^ ((r : ℤ) * u + (p : ℤ) * v) := by
            rw [← zpow_natCast (x ^ p), ← zpow_mul, zpow_add₀ hxp0]
        _ = x ^ p := by rw [hbez, zpow_one]
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, zero_pow hp.ne_zero] at hyp; exact hxp0 hyp.symm
    have hy_not : ∀ n : ℕ, 0 < n → y ^ n ≠ 1 := fun n hn h => by
      have h1 : (y ^ p) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
      rw [hyp] at h1; exact hxp_not n hn h1
    have hy_int : IsIntegral ℚ y := (Algebra.IsIntegral.isIntegral yK).map K.val
    have hy_deg_pos : 1 ≤ (minpoly ℚ y).natDegree := minpoly.natDegree_pos hy_int
    have hy_deg_le : (minpoly ℚ y).natDegree ≤ (minpoly ℚ (x ^ p)).natDegree := by
      have hsub : IntermediateField.adjoin ℚ {y} ≤ K := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz; rcases Set.mem_singleton_iff.mp hz with rfl; exact yK.2
      have hle : finrank ℚ (IntermediateField.adjoin ℚ {y}) ≤ finrank ℚ K :=
        Submodule.finrank_mono (show (IntermediateField.adjoin ℚ {y}).toSubmodule ≤ K.toSubmodule
          from hsub)
      rwa [IntermediateField.adjoin.finrank hy_int, hdimK] at hle
    have hh_eq : absLogHeight₁ y = absLogHeight₁ x := by
      have h1 : (p : ℝ) * absLogHeight₁ y = (p : ℝ) * absLogHeight₁ x := by
        rw [← NumberField.absLogHeight₁_pow, ← NumberField.absLogHeight₁_pow, hyp]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
    have hh_nonneg : 0 ≤ absLogHeight₁ x := by
      have hlog : 0 ≤ Real.log (TauCeti.mahlerMeasure x) :=
        Real.log_nonneg (TauCeti.one_le_mahlerMeasure x)
      rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁] at hlog
      have hdx : (0 : ℝ) < ((minpoly ℚ x).natDegree : ℝ) :=
        Nat.cast_pos.mpr (minpoly.natDegree_pos hx_int)
      exact nonneg_of_mul_nonneg_right hlog hdx
    refine ⟨y, hy_int.isAlgebraic, hy0, hy_not, hy_deg_pos, lt_of_le_of_lt hy_deg_le hlt, ?_⟩
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
      TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁, hh_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt (lt_of_le_of_lt hy_deg_le hlt)))
      hh_nonneg

/-! ### Prime-power minimal polynomials and mod-$p$ congruence -/

private lemma minpoly_int_prime_pow_roots_and_cong {α : ℂ} (hα_int : IsIntegral ℤ α)
    {d : ℕ} (hd_eq : (minpoly ℚ α).natDegree = d)
    {αs : Fin d → ℂ} (hP_fac : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i)))
    {p : ℕ} (hp : p.Prime) (hdeg_p : (minpoly ℚ (α ^ p)).natDegree = d) :
    (minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ p)) ∧
      ∀ j : ℕ, (p : ℤ) ∣ (minpoly ℤ (α ^ p)).coeff j - (minpoly ℤ α).coeff j := by
  set P : ℤ[X] := minpoly ℤ α
  set Pp : ℤ[X] := minpoly ℤ (α ^ p)
  have hα_q : IsIntegral ℚ α := hα_int.tower_top
  have hαp_int : IsIntegral ℤ (α ^ p) := hα_int.pow p
  have hαp_q : IsIntegral ℚ (α ^ p) := hαp_int.tower_top
  have hP_mon : P.Monic := minpoly.monic hα_int
  have hPp_mon : Pp.Monic := minpoly.monic hαp_int
  have hP_mapQ : P.map (Int.castRingHom ℚ) = minpoly ℚ α := by
    simpa [P, algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
  have hPp_mapQ : Pp.map (Int.castRingHom ℚ) = minpoly ℚ (α ^ p) := by
    simpa [Pp, algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαp_int).symm
  have hP_deg : P.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) P, hP_mapQ,
      hd_eq]
  have hPp_deg : Pp.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) Pp, hPp_mapQ,
      hdeg_p]
  -- Step 1: ℚ(α^p) = ℚ(α), so α = g(α^p) for some g ∈ ℚ[X], hence i ↦ αs i ^ p is injective.
  have hsub : IntermediateField.adjoin ℚ {α ^ p} ≤ IntermediateField.adjoin ℚ {α} := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z rfl
    exact IntermediateField.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℚ α) p
  have hfin_eq : finrank ℚ (IntermediateField.adjoin ℚ {α ^ p}) =
      finrank ℚ (IntermediateField.adjoin ℚ {α}) := by
    rw [IntermediateField.adjoin.finrank hαp_q, IntermediateField.adjoin.finrank hα_q, hdeg_p,
      hd_eq]
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hα_q
  have htop : IntermediateField.adjoin ℚ {α ^ p} = IntermediateField.adjoin ℚ {α} := by
    have hmod : (IntermediateField.adjoin ℚ {α ^ p}).toSubmodule =
        (IntermediateField.adjoin ℚ {α}).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hsub hfin_eq
    ext z
    exact SetLike.ext_iff.mp hmod z
  have hα_mem : α ∈ IntermediateField.adjoin ℚ {α ^ p} := by
    rw [htop]
    exact IntermediateField.mem_adjoin_simple_self ℚ α
  have hmem_alg : α ∈ Algebra.adjoin ℚ ({α ^ p} : Set ℂ) := by
    have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαp_q.isAlgebraic
    exact heq ▸ hα_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_alg
  obtain ⟨g, hg⟩ := hmem_alg
  have hg' : aeval (α ^ p) g = α := hg
  have hg_dvd : minpoly ℚ α ∣ g.comp (X ^ p) - X := by
    refine minpoly.dvd ℚ α ?_
    simp [aeval_comp, hg']
  have hαs_rootP : ∀ i : Fin d, aeval (αs i) (minpoly ℚ α) = 0 := fun i => by
    have h1 : (P.map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
      rw [hP_fac, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, hP_mapQ] at h1
    simpa [aeval_def, eval_map] using h1
  have hg_inv : ∀ i : Fin d, aeval (αs i ^ p) g = αs i := fun i => by
    obtain ⟨q, hq⟩ := hg_dvd
    have h0 : aeval (αs i) (g.comp (X ^ p) - X) = 0 := by
      rw [hq, map_mul, hαs_rootP i, zero_mul]
    simpa [aeval_comp, sub_eq_zero] using h0
  have hαs_inj : Function.Injective αs := by
    have hsep : (P.map (Int.castRingHom ℂ)).Separable := by
      have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.map_map, hP_mapQ]
      exact (minpoly.irreducible hα_q).separable.map
    rw [hP_fac] at hsep
    intro i j hij
    by_contra hne
    have hdup : ¬ ((univ : Finset (Fin d)).val.map αs).Nodup := by
      rw [Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
      push Not
      exact ⟨i, mem_univ i, j, mem_univ j, hij, hne⟩
    have hroots : (∏ k : Fin d, (X - C (αs k))).roots = (univ : Finset (Fin d)).val.map αs := by
      have h1 : (∏ k : Fin d, (X - C (αs k))) =
          (((univ : Finset (Fin d)).val.map αs).map fun a => X - C a).prod := by
        rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]; rfl
      rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
    exact hdup (hroots ▸ Polynomial.nodup_roots hsep)
  have hpow_inj : Function.Injective (fun i : Fin d => αs i ^ p) := fun i j hij => by
    have hij' : αs i ^ p = αs j ^ p := hij
    exact hαs_inj (by rw [← hg_inv i, ← hg_inv j, hij'])
  -- Step 2: Every αs i ^ p is a root of Pp, so Pp.map ℂ = ∏ i, (X - C (αs i ^ p)).
  have hPp_dvd : P ∣ Pp.comp (X ^ p) := by
    refine minpoly.isIntegrallyClosed_dvd hα_int ?_
    simp [aeval_comp, Pp, minpoly.aeval]
  have hPp_root : ∀ i : Fin d, (Pp.map (Int.castRingHom ℂ)).eval (αs i ^ p) = 0 := fun i => by
    obtain ⟨q, hq⟩ := hPp_dvd
    have h1 : ((Pp.comp (X ^ p)).map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
      rw [hq, Polynomial.map_mul, eval_mul, hP_fac, eval_prod,
        prod_eq_zero (mem_univ i) (by simp), zero_mul]
    simpa [Polynomial.map_comp, eval_comp] using h1
  have hPp_fac : Pp.map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ p)) := by
    set Q : ℂ[X] := ∏ i, (X - C (αs i ^ p))
    have hQ_mon : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hQ_deg : Q.natDegree = d := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hQ_dvd : Q ∣ Pp.map (Int.castRingHom ℂ) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hPp_root i)
      intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hpow_inj.ne hij)))
    obtain ⟨R, hR⟩ := hQ_dvd
    have hPpc_mon : (Pp.map (Int.castRingHom ℂ)).Monic := hPp_mon.map _
    have hPpc_deg : (Pp.map (Int.castRingHom ℂ)).natDegree = d := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hPp_deg]
    have hR0 : R ≠ 0 := by rintro rfl; rw [mul_zero] at hR; exact hPpc_mon.ne_zero hR
    have hR_deg : R.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hR
      rw [hPpc_deg, natDegree_mul hQ_mon.ne_zero hR0, hQ_deg] at this; omega
    have hR_lc : R.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hR
      rw [hPpc_mon.leadingCoeff, leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul] at this
      exact this.symm
    have hR1 : R = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
      have : R.coeff 0 = 1 := by rw [← hR_deg]; exact hR_lc
      simp [this]
    rw [hR, hR1, mul_one]
  refine ⟨hPp_fac, fun j => ?_⟩
  -- Step 3: Reduce P and Pp modulo p in (integralClosure ℤ ℂ) / (p).
  let S := integralClosure ℤ ℂ
  have hαs_mem : ∀ i : Fin d, αs i ∈ S := fun i => by
    refine ⟨P, hP_mon, ?_⟩
    have h1 : (P.map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
      rw [hP_fac, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    simpa [aeval_def, eval_map] using h1
  let β : Fin d → S := fun i => ⟨αs i, hαs_mem i⟩
  have hhom : (algebraMap S ℂ).comp (algebraMap ℤ S) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have hPS_fac : P.map (algebraMap ℤ S) = ∏ i, (X - C (β i)) := by
    apply Polynomial.map_injective (algebraMap S ℂ) Subtype.val_injective
    rw [Polynomial.map_map, hhom, Polynomial.map_prod]
    simpa [β] using hP_fac
  have hPpS_fac : Pp.map (algebraMap ℤ S) = ∏ i, (X - C (β i ^ p)) := by
    apply Polynomial.map_injective (algebraMap S ℂ) Subtype.val_injective
    rw [Polynomial.map_map, hhom, Polynomial.map_prod]
    simpa [β] using hPp_fac
  let I : Ideal S := Ideal.span {(p : S)}
  let qS : S →+* S ⧸ I := Ideal.Quotient.mk I
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (S ⧸ I) p := by
    refine ⟨fun n => ?_⟩
    rw [show (n : S ⧸ I) = qS (n : S) by simp, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      have hcast : ((n : ℤ) : ℂ) = (p : ℂ) * (s : ℂ) := by
        simpa using congrArg (algebraMap S ℂ) hs
      exact_mod_cast int_dvd_of_cast_eq_mul_isIntegral hp.pos s.2 hcast
    · rintro ⟨k, rfl⟩
      exact ⟨(k : S), by push_cast; rfl⟩
  have hfro : (Pp.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) =
      (P.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) := by
    have hL : (Pp.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) =
        ∏ i : Fin d, (X ^ p - C (qS (β i)) ^ p) := by
      rw [← Polynomial.map_map, hPpS_fac, Polynomial.map_prod, Polynomial.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp [sub_comp, X_comp, C_comp, map_pow]
    have hR : (P.map (qS.comp (algebraMap ℤ S))) ^ p =
        ∏ i : Fin d, (X ^ p - C (qS (β i)) ^ p) := by
      rw [← Polynomial.map_map, hPS_fac, Polynomial.map_prod, ← Finset.prod_pow]
      refine prod_congr rfl fun i _ => ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [sub_pow_char (R := (S ⧸ I)[X]) _ _]
    have hexp : (P.map (qS.comp (algebraMap ℤ S))) ^ p =
        (P.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) := by
      have h1 := Polynomial.map_frobenius_expand (R := S ⧸ I) p (P.map (qS.comp (algebraMap ℤ S)))
      have hmap_fro : (P.map (qS.comp (algebraMap ℤ S))).map (frobenius (S ⧸ I) p) =
          P.map (qS.comp (algebraMap ℤ S)) := by
        ext k; simp only [coeff_map, RingHom.comp_apply]
        have heq_int : qS (algebraMap ℤ S (P.coeff k)) = ((P.coeff k : ℤ) : S ⧸ I) := by simp
        rw [heq_int, map_intCast]
      rw [← h1, Polynomial.map_expand, hmap_fro, Polynomial.expand_eq_comp_X_pow]
    rw [hL, ← hR, hexp]
  have hcoeff_eq := congrArg (fun f => f.coeff (j * p)) hfro
  have hcoeff_comp : ∀ (Q : (S ⧸ I)[X]), (Q.comp (X ^ p)).coeff (j * p) = Q.coeff j := fun Q => by
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand_mul hp.pos]
  rw [hcoeff_comp, hcoeff_comp] at hcoeff_eq
  simp only [coeff_map, RingHom.comp_apply] at hcoeff_eq
  have hmemI : algebraMap ℤ S (Pp.coeff j - P.coeff j) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub]; exact sub_eq_zero.mpr hcoeff_eq
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmemI
  have hcast : ((Pp.coeff j - P.coeff j : ℤ) : ℂ) = (p : ℂ) * (s : ℂ) := by
    simpa using congrArg (algebraMap S ℂ) hs
  exact int_dvd_of_cast_eq_mul_isIntegral hp.pos s.2 hcast

/-! ### Resultant divisibility and norm lower bounds -/

private lemma resultant_prod_X_sub_C_left {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (s : Finset ι) (r : ι → R) (g : R[X]) :
    (∏ i ∈ s, (X - C (r i))).resultant g s.card g.natDegree = ∏ i ∈ s, g.eval (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hdeg1 : (X - C (r a)).natDegree = 1 := natDegree_X_sub_C _
    have hdeg2 : (∏ i ∈ s, (X - C (r i))).natDegree = s.card := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [show s.card + 1 = 1 + s.card by omega]
    rw [Polynomial.resultant_mul_left_of_natDegree_le (le_of_eq hdeg1) (le_of_eq hdeg2) le_rfl]
    rw [Polynomial.resultant_X_sub_C_left _ _ _ le_rfl, ih]

private lemma norm_prod_sub_ge_one_of_monic_int_discr {P : ℤ[X]} (hP : P.Monic) {d : ℕ}
    (_hdeg : P.natDegree = d) {r : Fin d → ℂ} (hr_inj : Function.Injective r)
    (hfac : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i))) :
    (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i)‖ := by
  have hdiscr : (P.discr : ℂ) = (∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i)) ^ 2 := by
    have h1 : (P.discr : ℂ) = (P.map (Int.castRingHom ℂ)).discr := by
      simpa using (hP.discr_map (Int.castRingHom ℂ)).symm
    rw [h1, hfac, Polynomial.discr_prod_X_sub_C, ← Finset.prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine prod_congr rfl fun j _ => by ring
  have hne : (P.discr : ℂ) ≠ 0 := by
    rw [hdiscr]
    refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_)
    exact hr_inj.ne (Finset.mem_Ioi.mp hj).ne'
  have hdiscr_ne : P.discr ≠ 0 := by exact_mod_cast hne
  have hnorm_sq : (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i)‖ ^ 2 := by
    rw [← norm_pow, ← hdiscr, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hdiscr_ne
  nlinarith [norm_nonneg (∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i))]

private lemma resultant_int_eq_prod_eval {P Q : ℤ[X]} {d : ℕ}
    (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r : Fin d → ℂ}
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i))) :
    (P.resultant Q d d : ℂ) = ∏ i : Fin d, (Q.map (Int.castRingHom ℂ)).eval (r i) := by
  have hmap := Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℂ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) P)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Q)
  rw [hdegP, hdegQ] at hmap
  change (Int.castRingHom ℂ) (P.resultant Q d d) = _
  rw [← hmap, hfacP]
  have hQdegc : (Q.map (Int.castRingHom ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegQ]
  have hres := resultant_prod_X_sub_C_left (univ : Finset (Fin d)) r (Q.map (Int.castRingHom ℂ))
  simpa [hQdegc] using hres

private lemma resultant_int_eq_sign_prod_sub {P Q : ℤ[X]} {d : ℕ}
    (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r s : Fin d → ℂ}
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (hfacQ : Q.map (Int.castRingHom ℂ) = ∏ j, (X - C (s j))) :
    (P.resultant Q d d : ℂ) = (-1 : ℂ) ^ (d * d) * ∏ i : Fin d, ∏ j : Fin d, (s j - r i) := by
  rw [resultant_int_eq_prod_eval hdegP hdegQ hfacP, hfacQ]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  calc ∏ i : Fin d, ∏ j : Fin d, (r i - s j)
      = ∏ i : Fin d, ∏ j : Fin d, ((-1 : ℂ) * (s j - r i)) :=
          prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
    _ = ∏ i : Fin d, ((-1 : ℂ) ^ d * ∏ j : Fin d, (s j - r i)) :=
          prod_congr rfl fun i _ => by rw [Finset.prod_mul_distrib, prod_const]; simp
    _ = (-1 : ℂ) ^ (d * d) * ∏ i : Fin d, ∏ j : Fin d, (s j - r i) := by
          rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]

private lemma norm_prod_sub_ge_one_of_monic_int_resultant {P Q : ℤ[X]}
    {d : ℕ} (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r s : Fin d → ℂ}
    (hdisj : ∀ i j, r i ≠ s j)
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (hfacQ : Q.map (Int.castRingHom ℂ) = ∏ j, (X - C (s j))) :
    (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
  have hres_eq := resultant_int_eq_sign_prod_sub hdegP hdegQ hfacP hfacQ
  have hres_ne : P.resultant Q d d ≠ 0 := by
    intro h0
    have h0c : (P.resultant Q d d : ℂ) = 0 := by simp [h0]
    rw [hres_eq] at h0c
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj i j).symm)) h0c
  have hnorm : ‖(P.resultant Q d d : ℂ)‖ = ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
    rw [hres_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hnorm, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hres_ne

private lemma norm_prod_sub_ge_prime_pow_of_cong {P Q : ℤ[X]} (hP : P.Monic)
    {d : ℕ} (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r s : Fin d → ℂ}
    (hdisj : ∀ i j, r i ≠ s j)
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (hfacQ : Q.map (Int.castRingHom ℂ) = ∏ j, (X - C (s j)))
    {p : ℕ} (hp : p.Prime) (hcong : ∀ j : ℕ, (p : ℤ) ∣ Q.coeff j - P.coeff j) :
    ((p : ℝ) ^ d) ≤ ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
  let H : ℤ[X] := ∑ k ∈ range (max P.natDegree Q.natDegree + 1),
    monomial k ((Q.coeff k - P.coeff k) / (p : ℤ))
  have hQP : Q - P = C (p : ℤ) * H := by
    ext k
    have hHcoeff : H.coeff k = ∑ b ∈ range (max P.natDegree Q.natDegree + 1),
        (monomial b ((Q.coeff b - P.coeff b) / (p : ℤ))).coeff k := by
      simp [H]
    rw [coeff_sub, coeff_C_mul, hHcoeff]
    by_cases hk : k < max P.natDegree Q.natDegree + 1
    · rw [Finset.sum_eq_single k (fun b _ hbk => by simp [coeff_monomial, hbk])
        (fun h => absurd (mem_range.mpr hk) h)]
      rw [coeff_monomial_same]
      exact (Int.mul_ediv_cancel' (hcong k)).symm
    · rw [Finset.sum_eq_zero fun b hb => by
        have hbk : b ≠ k := by rintro rfl; exact hk (mem_range.mp hb)
        simp [coeff_monomial, hbk]]
      rw [mul_zero, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have hres_eq := resultant_int_eq_prod_eval hdegP hdegQ hfacP
  have heval_Q : ∀ i : Fin d, (Q.map (Int.castRingHom ℂ)).eval (r i) =
      (p : ℂ) * (H.map (Int.castRingHom ℂ)).eval (r i) := fun i => by
    have hPi : (P.map (Int.castRingHom ℂ)).eval (r i) = 0 := by
      rw [hfacP, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    have hsub := congrArg (fun f : ℤ[X] => (f.map (Int.castRingHom ℂ)).eval (r i)) hQP
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_mul,
      eval_C, hPi, sub_zero] at hsub
    simpa using hsub
  have hr_int : ∀ i : Fin d, IsIntegral ℤ (r i) := fun i => by
    refine ⟨P, hP, ?_⟩
    have h1 : (P.map (Int.castRingHom ℂ)).eval (r i) = 0 := by
      rw [hfacP, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    simpa [aeval_def, eval_map] using h1
  have hH_prod_int : IsIntegral ℤ (∏ i : Fin d, (H.map (Int.castRingHom ℂ)).eval (r i)) := by
    refine IsIntegral.prod _ fun i _ => ?_
    let ri : integralClosure ℤ ℂ := ⟨r i, hr_int i⟩
    have h1 : (H.map (Int.castRingHom ℂ)).eval (r i) = (aeval ri H : ℂ) := by
      change (H.map (Int.castRingHom ℂ)).eval (r i) = (integralClosure ℤ ℂ).val (aeval ri H)
      rw [← Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val ri H]
      simp [ri, aeval_def, eval_map]
    rw [h1]
    exact (aeval ri H).2
  have hcast_eq : ((P.resultant Q d d : ℤ) : ℂ) =
      ((p ^ d : ℕ) : ℂ) * ∏ i : Fin d, (H.map (Int.castRingHom ℂ)).eval (r i) := by
    rw [hres_eq]
    simp_rw [heval_Q]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
    push_cast; rfl
  have hdvd : ((p ^ d : ℕ) : ℤ) ∣ P.resultant Q d d :=
    int_dvd_of_cast_eq_mul_isIntegral (pow_pos hp.pos d) hH_prod_int hcast_eq
  have hres_prod := resultant_int_eq_sign_prod_sub hdegP hdegQ hfacP hfacQ
  have hres_ne : P.resultant Q d d ≠ 0 := by
    intro h0
    have h0c : (P.resultant Q d d : ℂ) = 0 := by simp [h0]
    rw [hres_prod] at h0c
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj i j).symm)) h0c
  have hdvd_abs : ((p ^ d : ℕ) : ℤ) ∣ |P.resultant Q d d| := by
    rcases abs_choice (P.resultant Q d d) with h | h <;> rw [h]
    · exact hdvd
    · exact dvd_neg.mpr hdvd
  have habs_ge : ((p ^ d : ℕ) : ℤ) ≤ |P.resultant Q d d| :=
    Int.le_of_dvd (abs_pos.mpr hres_ne) hdvd_abs
  have hnorm : ‖(P.resultant Q d d : ℂ)‖ = ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
    rw [hres_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hnorm, Complex.norm_intCast]
  exact_mod_cast habs_ge

/-! ### Main Cantor–Straus confluent Vandermonde inequality -/

/-- **Cantor–Straus confluent Vandermonde inequality.** Let $\alpha \in \mathbb{C}$ be an
algebraic integer of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$ that is nonzero and not
a root of unity. For any integer $m \ge 1$ and any nonempty finite set $\mathcal{P}$ of primes
such that $[\mathbb{Q}(\alpha^p) : \mathbb{Q}] = d$ for every $p \in \mathcal{P}$, setting
$k = |\mathcal{P}|$ and $N = d(m + k)$, we have
$$m \sum_{p \in \mathcal{P}} \log p
  \le \frac{m^2 + k}{2} \log N - \sum_{t=0}^{m-1} \log(t!) - \frac{1}{2} \log(m!)
      + (m + k)\left(m + \sum_{p \in \mathcal{P}} p\right) \log M(\alpha).$$ -/
theorem cantorStraus_log_mahlerMeasure_ineq {α : ℂ} (hα_int : IsIntegral ℤ α)
    (hα0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {Pset : Finset ℕ} (hP_ne : Pset.Nonempty) (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hdeg_eq : ∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    let d := (minpoly ℚ α).natDegree
    let k := Pset.card
    let N := d * (m + k)
    (m : ℝ) * (∑ p ∈ Pset, Real.log (p : ℝ)) ≤
      (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) -
        (∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) -
        Real.log ((m ! : ℕ) : ℝ) / 2 +
        ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + ∑ p ∈ Pset, (p : ℝ)) *
          Real.log (TauCeti.mahlerMeasure α) := by
  intro d k N
  have hα_q : IsIntegral ℚ α := hα_int.tower_top
  have hd_pos : 0 < d := minpoly.natDegree_pos hα_q
  have hk_pos : 0 < k := hP_ne.card_pos
  have hN_pos : 0 < N := Nat.mul_pos hd_pos (by omega)
  -- Enumerate the d distinct complex roots of P = minpoly ℤ α.
  set P : ℤ[X] := minpoly ℤ α
  have hP_mon : P.Monic := minpoly.monic hα_int
  have hP_mapQ : P.map (Int.castRingHom ℚ) = minpoly ℚ α := by
    simpa [P, algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
  have hP_deg : P.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) P, hP_mapQ]
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hP_mon.map _
  have hPc_deg : Pc.natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hP_deg]
  have hroots_card : Pc.roots.card = d := by
    rw [← (IsAlgClosed.splits Pc).natDegree_eq_card_roots, hPc_deg]
  let αs : Fin d → ℂ := fun i => Pc.roots.toList.get ⟨i.1, by simp [hroots_card]⟩
  have hms : Pc.roots = (univ : Finset (Fin d)).val.map αs := by
    have h2 : Pc.roots.toList = (List.finRange d).map αs :=
      List.ext_get (by simp [hroots_card]) fun i _ _ => by simp [αs]
    rw [← Multiset.coe_toList Pc.roots, h2, ← Multiset.map_coe]
    rfl
  have hPc_fac : Pc = ∏ i : Fin d, (X - C (αs i)) := by
    rw [(IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPc_mon, hms, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    rfl
  have hαs_inj : Function.Injective αs := by
    have hsep : Pc.Separable := by
      have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
        RingHom.ext_int _ _
      rw [show Pc = (minpoly ℚ α).map (algebraMap ℚ ℂ) by
        rw [← hP_mapQ, Polynomial.map_map, ← hcomp]]
      exact (minpoly.irreducible hα_q).separable.map
    have hndL : Pc.roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact Polynomial.nodup_roots hsep)
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hndL) hij))
  -- Mahler measure equals ∏ i, max 1 ‖αs i‖.
  have hM_eq : TauCeti.mahlerMeasure α = ∏ i : Fin d, max 1 ‖αs i‖ := by
    have hprim : TauCeti.primitiveMinpoly α = P := TauCeti.primitiveMinpoly_eq_minpoly_int hα_int
    rw [TauCeti.mahlerMeasure_def, hprim, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    change ‖Pc.leadingCoeff‖ * (Pc.roots.map fun a => max 1 ‖a‖).prod = _
    rw [hPc_mon.leadingCoeff, norm_one, one_mul, hms, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    rfl
  have hlogM_eq : Real.log (TauCeti.mahlerMeasure α) = ∑ i : Fin d, Real.log (max 1 ‖αs i‖) := by
    rw [hM_eq, Real.log_prod fun i _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne']
  -- Maximum root modulus R > 1 by Kronecker's theorem.
  have hM_gt_one : 1 < TauCeti.mahlerMeasure α := by
    refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure α) (Ne.symm fun hm1 => ?_)
    rcases (TauCeti.mahlerMeasure_eq_one_iff hα_q.isAlgebraic).mp hm1 with rfl | ⟨n, hn, hxn⟩
    · exact hα0 rfl
    · exact hnot n hn hxn
  have hR_gt_one : ∃ i₀ : Fin d, 1 < ‖αs i₀‖ := by
    by_contra hall
    push Not at hall
    have hle1 : TauCeti.mahlerMeasure α ≤ 1 := by
      rw [hM_eq]
      exact Finset.prod_le_one₀ (fun i _ => (by positivity : (0 : ℝ) ≤ max 1 ‖αs i‖))
        fun i _ => max_le le_rfl (hall i)
    linarith
  -- Order the primes in Pset strictly: ps : Fin k → ℕ.
  let ps : Fin k → ℕ := fun u => Pset.orderEmbOfFin rfl u
  have hps_mem : ∀ u : Fin k, ps u ∈ Pset := fun u => Pset.orderEmbOfFin_mem rfl u
  have hps_prime : ∀ u : Fin k, (ps u).Prime := fun u => hP_prime _ (hps_mem u)
  have hps_strict : StrictMono ps := (Pset.orderEmbOfFin rfl).strictMono
  have hps_sum_log : ∑ u : Fin k, Real.log (ps u : ℝ) = ∑ p ∈ Pset, Real.log (p : ℝ) := by
    have h1 : ∑ u : Fin k, Real.log (ps u : ℝ) = ∑ p : Pset, Real.log (p.1 : ℝ) :=
      Fintype.sum_equiv (Pset.orderIsoOfFin rfl) _ _ fun _ => rfl
    exact h1.trans (Finset.sum_coe_sort Pset (fun p => Real.log (p : ℝ)))
  have hps_sum_val : ∑ u : Fin k, (ps u : ℝ) = ∑ p ∈ Pset, (p : ℝ) := by
    have h1 : ∑ u : Fin k, (ps u : ℝ) = ∑ p : Pset, (p.1 : ℝ) :=
      Fintype.sum_equiv (Pset.orderIsoOfFin rfl) _ _ fun _ => rfl
    exact h1.trans (Finset.sum_coe_sort Pset (fun p => (p : ℝ)))
  -- For each u : Fin k, get factorization and mod-(ps u) congruence of Pp u.
  let Pp : Fin k → ℤ[X] := fun u => minpoly ℤ (α ^ ps u)
  have hPp_mon : ∀ u : Fin k, (Pp u).Monic := fun u => minpoly.monic (hα_int.pow (ps u))
  have hPp_deg : ∀ u : Fin k, (Pp u).natDegree = d := fun u => by
    have hmapQ : (Pp u).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps u) := by
      simpa [Pp, algebraMap_int_eq] using
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps u))).symm
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (Pp u), hmapQ]
    exact hdeg_eq _ (hps_mem u)
  have hPp_info : ∀ u : Fin k,
      (Pp u).map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - C (αs i ^ ps u)) ∧
      ∀ j : ℕ, (ps u : ℤ) ∣ (Pp u).coeff j - P.coeff j := fun u =>
    minpoly_int_prime_pow_roots_and_cong hα_int rfl hPc_fac (hps_prime u) (hdeg_eq _ (hps_mem u))
  have hPp_fac : ∀ u : Fin k,
      (Pp u).map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - C (αs i ^ ps u)) :=
    fun u => (hPp_info u).1
  have hPp_cong : ∀ u : Fin k, ∀ j : ℕ, (ps u : ℤ) ∣ (Pp u).coeff j - P.coeff j :=
    fun u => (hPp_info u).2
  -- Disjointness of root sets via maximum modulus R > 1.
  have hmax_root : ∀ (n : ℕ), ∃ i : Fin d, ∀ j : Fin d, ‖αs j ^ n‖ ≤ ‖αs i ^ n‖ := fun n => by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ (fun j : Fin d => ‖αs j‖)
      ⟨⟨0, hd_pos⟩, mem_univ _⟩
    exact ⟨i, fun j => by
      rw [norm_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi j (mem_univ _)) n⟩
  have hdisj_P_Pp : ∀ u : Fin k, ∀ i j : Fin d, αs i ≠ αs j ^ ps u := by
    intro u i j heq
    -- Both P and Pp u are irreducible over ℚ and share the root αs i, so P = Pp u.
    have hP_irrQ : Irreducible (minpoly ℚ α) := minpoly.irreducible hα_q
    have hPp_irrQ : Irreducible (minpoly ℚ (α ^ ps u)) :=
      minpoly.irreducible (hα_int.pow (ps u)).tower_top
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    have hroot1 : aeval (αs i) (minpoly ℚ α) = 0 := by
      have h1 : Pc.eval (αs i) = 0 := by
        rw [hPc_fac, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
      rw [show Pc = (minpoly ℚ α).map (algebraMap ℚ ℂ) by
        rw [← hP_mapQ, Polynomial.map_map, ← hcomp]] at h1
      simpa [aeval_def, eval_map] using h1
    have hroot2 : aeval (αs i) (minpoly ℚ (α ^ ps u)) = 0 := by
      have h1 : ((Pp u).map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
        rw [heq, hPp_fac u, eval_prod]; exact prod_eq_zero (mem_univ j) (by simp)
      have hmapQ : (Pp u).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps u) := by
        simpa [Pp, algebraMap_int_eq] using
          (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps u))).symm
      rw [hcomp, ← Polynomial.map_map, hmapQ] at h1
      simpa [aeval_def, eval_map] using h1
    have hpoly_eq : minpoly ℚ α = minpoly ℚ (α ^ ps u) := by
      have h1 := minpoly.eq_of_irreducible_of_monic hP_irrQ hroot1 (minpoly.monic hα_q)
      have h2 := minpoly.eq_of_irreducible_of_monic hPp_irrQ hroot2
        (minpoly.monic (hα_int.pow (ps u)).tower_top)
      exact h1.trans h2.symm
    have hC_eq : Pc = (Pp u).map (Int.castRingHom ℂ) := by
      have hmapQ : (Pp u).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps u) := by
        simpa [Pp, algebraMap_int_eq] using
          (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps u))).symm
      rw [show Pc = (minpoly ℚ α).map (algebraMap ℚ ℂ) by
        rw [← hP_mapQ, Polynomial.map_map, ← hcomp], hpoly_eq, ← hmapQ, Polynomial.map_map, ← hcomp]
    -- Compare maximum root modulus: R = R ^ (ps u), contradicting R > 1 and ps u ≥ 2.
    obtain ⟨i₀, hi₀⟩ := hR_gt_one
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image univ (fun l : Fin d => ‖αs l‖)
      ⟨i₀, mem_univ _⟩
    have hR1 : 1 < ‖αs imax‖ := lt_of_lt_of_le hi₀ (himax i₀ (mem_univ _))
    have hroot_in : ((Pp u).map (Int.castRingHom ℂ)).eval (αs imax ^ ps u) = 0 := by
      rw [hPp_fac u, eval_prod]; exact prod_eq_zero (mem_univ imax) (by simp)
    rw [← hC_eq, hPc_fac, eval_prod, Finset.prod_eq_zero_iff] at hroot_in
    obtain ⟨l, _, hl⟩ := hroot_in
    have heql : αs imax ^ ps u = αs l := sub_eq_zero.mp (by simpa using hl)
    have hle : ‖αs imax‖ ^ ps u ≤ ‖αs imax‖ := by
      rw [← norm_pow, heql]
      exact himax l (mem_univ _)
    have hgt : ‖αs imax‖ < ‖αs imax‖ ^ ps u := by
      calc ‖αs imax‖ = ‖αs imax‖ ^ 1 := (pow_one _).symm
        _ < ‖αs imax‖ ^ ps u := pow_lt_pow_right₀ hR1 (hps_prime u).one_lt
    linarith
  have hdisj_Pp_Pp : ∀ u v : Fin k, u < v → ∀ i j : Fin d, αs i ^ ps u ≠ αs j ^ ps v := by
    intro u v huv i j heq
    have hpu_irrQ : Irreducible (minpoly ℚ (α ^ ps u)) :=
      minpoly.irreducible (hα_int.pow (ps u)).tower_top
    have hpv_irrQ : Irreducible (minpoly ℚ (α ^ ps v)) :=
      minpoly.irreducible (hα_int.pow (ps v)).tower_top
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    have hmapQ_u : (Pp u).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps u) := by
      simpa [Pp, algebraMap_int_eq] using
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps u))).symm
    have hmapQ_v : (Pp v).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps v) := by
      simpa [Pp, algebraMap_int_eq] using
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps v))).symm
    have hroot1 : aeval (αs i ^ ps u) (minpoly ℚ (α ^ ps u)) = 0 := by
      have h1 : ((Pp u).map (Int.castRingHom ℂ)).eval (αs i ^ ps u) = 0 := by
        rw [hPp_fac u, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
      rw [hcomp, ← Polynomial.map_map, hmapQ_u] at h1
      simpa [aeval_def, eval_map] using h1
    have hroot2 : aeval (αs i ^ ps u) (minpoly ℚ (α ^ ps v)) = 0 := by
      have h1 : ((Pp v).map (Int.castRingHom ℂ)).eval (αs i ^ ps u) = 0 := by
        rw [heq, hPp_fac v, eval_prod]; exact prod_eq_zero (mem_univ j) (by simp)
      rw [hcomp, ← Polynomial.map_map, hmapQ_v] at h1
      simpa [aeval_def, eval_map] using h1
    have hpoly_eq : minpoly ℚ (α ^ ps u) = minpoly ℚ (α ^ ps v) := by
      have h1 := minpoly.eq_of_irreducible_of_monic hpu_irrQ hroot1
        (minpoly.monic (hα_int.pow (ps u)).tower_top)
      have h2 := minpoly.eq_of_irreducible_of_monic hpv_irrQ hroot2
        (minpoly.monic (hα_int.pow (ps v)).tower_top)
      exact h1.trans h2.symm
    have hC_eq : (Pp u).map (Int.castRingHom ℂ) = (Pp v).map (Int.castRingHom ℂ) := by
      rw [hcomp, ← Polynomial.map_map, hmapQ_u, hpoly_eq, ← hmapQ_v, Polynomial.map_map, ← hcomp]
    obtain ⟨i₀, hi₀⟩ := hR_gt_one
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image univ (fun l : Fin d => ‖αs l‖)
      ⟨i₀, mem_univ _⟩
    have hR1 : 1 < ‖αs imax‖ := lt_of_lt_of_le hi₀ (himax i₀ (mem_univ _))
    have hroot_in : ((Pp v).map (Int.castRingHom ℂ)).eval (αs imax ^ ps v) = 0 := by
      rw [hPp_fac v, eval_prod]; exact prod_eq_zero (mem_univ imax) (by simp)
    rw [← hC_eq, hPp_fac u, eval_prod, Finset.prod_eq_zero_iff] at hroot_in
    obtain ⟨l, _, hl⟩ := hroot_in
    have heql : αs imax ^ ps v = αs l ^ ps u := sub_eq_zero.mp (by simpa using hl)
    have hle : ‖αs imax‖ ^ ps v ≤ ‖αs imax‖ ^ ps u := by
      rw [← norm_pow, heql, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (himax l (mem_univ _)) (ps u)
    have hgt : ‖αs imax‖ ^ ps u < ‖αs imax‖ ^ ps v :=
      pow_lt_pow_right₀ hR1 (hps_strict huv)
    linarith
  -- Construct the confluent Vandermonde matrix V of size N = d * (m + k).
  let rtot : ℕ := (k + 1) * d
  let nodeIdx : Fin (k + 1) × Fin d ≃ Fin rtot := finProdFinEquiv
  let a : Fin rtot → ℂ := fun idx =>
    let (b, i) := nodeIdx.symm idx
    if h : b.1 = 0 then αs i else αs i ^ ps ⟨b.1 - 1, by omega⟩
  let mult : Fin rtot → ℕ := fun idx =>
    let (b, _) := nodeIdx.symm idx
    if b.1 = 0 then m else 1
  have hsum_mult : ∑ idx : Fin rtot, mult idx = N := by
    rw [← Equiv.sum_comp nodeIdx]
    simp only [mult, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ b : Fin (k + 1), ∑ _ : Fin d, (if b.1 = 0 then m else 1) =
        (∑ _ : Fin d, m) + ∑ u : Fin k, ∑ _ : Fin d, 1 := by
      rw [Fin.sum_univ_succ]
      simp
    rw [hsplit]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, N]
    ring
  set V := Matrix.confluentVandermonde a mult
  -- Step 4: Lower bound on ‖V.det‖ via det_confluentVandermonde and resultant/discriminant bounds.
  have hdet_lb : (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) ≤ ‖V.det‖ := by
    have hdet := Matrix.det_confluentVandermonde a mult
    rw [show V.det = ∏ idx₁ : Fin rtot, ∏ idx₂ : Fin rtot,
      if idx₁ < idx₂ then (a idx₂ - a idx₁) ^ (mult idx₁ * mult idx₂) else 1 from hdet]
    rw [norm_prod]
    simp_rw [norm_prod]
    -- Reindex by (b₁, i₁) and (b₂, i₂) using order-preserving lex equivalence!
    have hord : ∀ x y : Fin (k + 1) × Fin d,
        nodeIdx x < nodeIdx y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ => by
      change i₁.1 + d * b₁.1 < i₂.1 + d * b₂.1 ↔ b₁.1 < b₂.1 ∨ (b₁ = b₂ ∧ i₁.1 < i₂.1)
      constructor
      · intro h
        by_cases h1 : b₁.1 < b₂.1
        · exact Or.inl h1
        · by_cases h2 : b₁.1 = b₂.1
          · exact Or.inr ⟨Fin.ext h2, by nlinarith⟩
          · exfalso
            have : b₂.1 + 1 ≤ b₁.1 := by omega
            nlinarith [i₁.isLt, i₂.isLt]
      · rintro (h1 | ⟨h1, h2⟩)
        · have : b₁.1 + 1 ≤ b₂.1 := h1
          nlinarith [i₁.isLt, i₂.isLt]
        · rw [h1]; nlinarith
    have hone_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ),
        (∀ i ∈ s, 1 ≤ g i) → 1 ≤ ∏ i ∈ s, g i := fun s g hg => by
      simpa using Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hg
    rw [← Equiv.prod_comp nodeIdx]
    simp_rw [← Equiv.prod_comp nodeIdx]
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type]
    -- Split outer block b₁ into b₁ = 0 and b₁ = u.succ:
    rw [Fin.prod_univ_succ]
    -- First, the b₁ = 0 block splits inner b₂ into b₂ = 0 (D₁) and b₂ = u.succ (D₂):
    have hD1_ge : (1 : ℝ) ≤ ∏ i₁ : Fin d, ∏ i₂ : Fin d,
        ‖if nodeIdx (0, i₁) < nodeIdx (0, i₂) then
          (a (nodeIdx (0, i₂)) - a (nodeIdx (0, i₁))) ^
            (mult (nodeIdx (0, i₁)) * mult (nodeIdx (0, i₂))) else 1‖ := by
      have heq : (∏ i₁ : Fin d, ∏ i₂ : Fin d,
          ‖if nodeIdx (0, i₁) < nodeIdx (0, i₂) then
            (a (nodeIdx (0, i₂)) - a (nodeIdx (0, i₁))) ^
              (mult (nodeIdx (0, i₁)) * mult (nodeIdx (0, i₂))) else 1‖) =
          ‖∏ i₁ : Fin d, ∏ i₂ ∈ Ioi i₁, (αs i₂ - αs i₁)‖ ^ (m * m) := by
        rw [norm_prod, ← Finset.prod_pow]
        refine prod_congr rfl fun i₁ _ => ?_
        rw [norm_prod, ← Finset.prod_pow,
          show (Ioi i₁ : Finset (Fin d)) = univ.filter (i₁ < ·) by ext x; simp,
          Finset.prod_filter]
        refine prod_congr rfl fun i₂ _ => ?_
        by_cases hlt : i₁ < i₂
        · have ho : nodeIdx (0, i₁) < nodeIdx (0, i₂) := (hord _ _).mpr (Or.inr ⟨rfl, hlt⟩)
          simp [ho, hlt, a, mult, norm_pow]
        · have ho : ¬ nodeIdx (0, i₁) < nodeIdx (0, i₂) := fun h => by
            rcases (hord _ _).mp h with h1 | ⟨_, h2⟩
            · exact lt_irrefl _ h1
            · exact hlt h2
          simp [ho, hlt]
      rw [heq]
      exact one_le_pow₀ (norm_prod_sub_ge_one_of_monic_int_discr hP_mon hP_deg hαs_inj hPc_fac)
    have hD2_ge : (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) ≤
        ∏ u : Fin k, ∏ i₁ : Fin d, ∏ i₂ : Fin d,
          ‖if nodeIdx (0, i₁) < nodeIdx (u.succ, i₂) then
            (a (nodeIdx (u.succ, i₂)) - a (nodeIdx (0, i₁))) ^
              (mult (nodeIdx (0, i₁)) * mult (nodeIdx (u.succ, i₂))) else 1‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u _ => ?_
      have heq : (∏ i₁ : Fin d, ∏ i₂ : Fin d,
          ‖if nodeIdx (0, i₁) < nodeIdx (u.succ, i₂) then
            (a (nodeIdx (u.succ, i₂)) - a (nodeIdx (0, i₁))) ^
              (mult (nodeIdx (0, i₁)) * mult (nodeIdx (u.succ, i₂))) else 1‖) =
          ‖∏ i₁ : Fin d, ∏ i₂ : Fin d, (αs i₂ ^ ps u - αs i₁)‖ ^ m := by
        rw [norm_prod, ← Finset.prod_pow]
        refine prod_congr rfl fun i₁ _ => ?_
        rw [norm_prod, ← Finset.prod_pow]
        refine prod_congr rfl fun i₂ _ => ?_
        have ho : nodeIdx (0, i₁) < nodeIdx (u.succ, i₂) :=
          (hord _ _).mpr (Or.inl (Fin.succ_pos u))
        simp [ho, a, mult, norm_pow]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity)
        (norm_prod_sub_ge_prime_pow_of_cong hP_mon hP_deg (hPp_deg u)
          (hdisj_P_Pp u) hPc_fac (hPp_fac u) (hps_prime u) (hPp_cong u)) m
    have hD34_ge : (1 : ℝ) ≤ ∏ u : Fin k, ∏ i₁ : Fin d, ∏ b₂ : Fin (k + 1), ∏ i₂ : Fin d,
        ‖if nodeIdx (u.succ, i₁) < nodeIdx (b₂, i₂) then
          (a (nodeIdx (b₂, i₂)) - a (nodeIdx (u.succ, i₁))) ^
            (mult (nodeIdx (u.succ, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖ := by
      -- Pull b₂ outside i₁ so we can group by (u, b₂)!
      have hcomm : (∏ u : Fin k, ∏ i₁ : Fin d, ∏ b₂ : Fin (k + 1), ∏ i₂ : Fin d,
          ‖if nodeIdx (u.succ, i₁) < nodeIdx (b₂, i₂) then
            (a (nodeIdx (b₂, i₂)) - a (nodeIdx (u.succ, i₁))) ^
              (mult (nodeIdx (u.succ, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖) =
          ∏ u : Fin k, ∏ b₂ : Fin (k + 1), ∏ i₁ : Fin d, ∏ i₂ : Fin d,
            ‖if nodeIdx (u.succ, i₁) < nodeIdx (b₂, i₂) then
              (a (nodeIdx (b₂, i₂)) - a (nodeIdx (u.succ, i₁))) ^
                (mult (nodeIdx (u.succ, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖ := by
        refine prod_congr rfl fun u _ => Finset.prod_comm
      rw [hcomm]
      refine hone_prod _ _ fun u _ => hone_prod _ _ fun b₂ _ => ?_
      refine Fin.cases ?_ (fun v => ?_) b₂
      · -- b₂ = 0 < u.succ: every condition is false, product of 1s.
        refine hone_prod _ _ fun i₁ _ => hone_prod _ _ fun i₂ _ => ?_
        have hno : ¬ nodeIdx (u.succ, i₁) < nodeIdx (0, i₂) := fun h => by
          rcases (hord _ _).mp h with h1 | ⟨h1, _⟩
          · exact Nat.not_lt_zero _ h1
          · exact Fin.succ_ne_zero u h1
        simp [hno]
      · rcases lt_trichotomy u v with huv | rfl | hvu
        · -- u < v: resultant of Pp u and Pp v.
          have heq : (∏ i₁ : Fin d, ∏ i₂ : Fin d,
              ‖if nodeIdx (u.succ, i₁) < nodeIdx (v.succ, i₂) then
                (a (nodeIdx (v.succ, i₂)) - a (nodeIdx (u.succ, i₁))) ^
                  (mult (nodeIdx (u.succ, i₁)) * mult (nodeIdx (v.succ, i₂))) else 1‖) =
              ‖∏ i₁ : Fin d, ∏ i₂ : Fin d, (αs i₂ ^ ps v - αs i₁ ^ ps u)‖ := by
            rw [norm_prod]
            refine prod_congr rfl fun i₁ _ => ?_
            rw [norm_prod]
            refine prod_congr rfl fun i₂ _ => ?_
            have ho : nodeIdx (u.succ, i₁) < nodeIdx (v.succ, i₂) :=
              (hord _ _).mpr (Or.inl (Fin.succ_lt_succ_iff.mpr huv))
            simp [ho, a, mult]
          rw [heq]
          exact norm_prod_sub_ge_one_of_monic_int_resultant
            (hPp_deg u) (hPp_deg v) (hdisj_Pp_Pp u v huv) (hPp_fac u) (hPp_fac v)
        · -- u = v: discriminant of Pp u.
          have hpow_inj : Function.Injective (fun i : Fin d => αs i ^ ps u) := by
            have hsep : ((Pp u).map (Int.castRingHom ℂ)).Separable := by
              have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
                RingHom.ext_int _ _
              have hmapQ : (Pp u).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps u) := by
                simpa [Pp, algebraMap_int_eq] using
                  (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps u))).symm
              rw [hcomp, ← Polynomial.map_map, hmapQ]
              exact (minpoly.irreducible (hα_int.pow (ps u)).tower_top).separable.map
            rw [hPp_fac u] at hsep
            intro i₁ i₂ heq_pow
            by_contra hne
            have hroots : (∏ l : Fin d, (X - C (αs l ^ ps u))).roots =
                (univ : Finset (Fin d)).val.map (fun l => αs l ^ ps u) := by
              have hprod : (∏ l : Fin d, (X - C (αs l ^ ps u))) =
                  (((univ : Finset (Fin d)).val.map (fun l => αs l ^ ps u)).map
                    fun r => X - C r).prod := by
                rw [Multiset.map_map]; rfl
              rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
            have hnd := hroots ▸ Polynomial.nodup_roots hsep
            exact hne ((Multiset.nodup_map_iff_inj_on (Finset.nodup _)).mp hnd
              i₁ (mem_univ i₁) i₂ (mem_univ i₂) heq_pow)
          have heq : (∏ i₁ : Fin d, ∏ i₂ : Fin d,
              ‖if nodeIdx (u.succ, i₁) < nodeIdx (u.succ, i₂) then
                (a (nodeIdx (u.succ, i₂)) - a (nodeIdx (u.succ, i₁))) ^
                  (mult (nodeIdx (u.succ, i₁)) * mult (nodeIdx (u.succ, i₂))) else 1‖) =
              ‖∏ i₁ : Fin d, ∏ i₂ ∈ Ioi i₁, (αs i₂ ^ ps u - αs i₁ ^ ps u)‖ := by
            rw [norm_prod]
            refine prod_congr rfl fun i₁ _ => ?_
            rw [norm_prod,
              show (Ioi i₁ : Finset (Fin d)) = univ.filter (i₁ < ·) by ext x; simp,
              Finset.prod_filter]
            refine prod_congr rfl fun i₂ _ => ?_
            by_cases hlt : i₁ < i₂
            · have ho : nodeIdx (u.succ, i₁) < nodeIdx (u.succ, i₂) :=
                (hord _ _).mpr (Or.inr ⟨rfl, hlt⟩)
              simp [ho, hlt, a, mult]
            · have hno : ¬ nodeIdx (u.succ, i₁) < nodeIdx (u.succ, i₂) := fun h => by
                rcases (hord _ _).mp h with h1 | ⟨_, h2⟩
                · exact lt_irrefl _ h1
                · exact hlt h2
              simp [hno, hlt]
          rw [heq]
          exact norm_prod_sub_ge_one_of_monic_int_discr (hPp_mon u) (hPp_deg u) hpow_inj (hPp_fac u)
        · -- v < u: every condition is false, product of 1s.
          refine hone_prod _ _ fun i₁ _ => hone_prod _ _ fun i₂ _ => ?_
          have hno : ¬ nodeIdx (u.succ, i₁) < nodeIdx (v.succ, i₂) := fun h => by
            rcases (hord _ _).mp h with h1 | ⟨h1, _⟩
            · exact lt_asymm (Fin.succ_lt_succ_iff.mpr hvu) h1
            · exact hvu.ne (Fin.succ_inj.mp h1).symm
          simp [hno]
    -- Combine D1, D2, D34!
    have hsplit0 : (∏ i₁ : Fin d, ∏ b₂ : Fin (k + 1), ∏ i₂ : Fin d,
        ‖if nodeIdx (0, i₁) < nodeIdx (b₂, i₂) then
          (a (nodeIdx (b₂, i₂)) - a (nodeIdx (0, i₁))) ^
            (mult (nodeIdx (0, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖) =
        (∏ i₁ : Fin d, ∏ i₂ : Fin d,
          ‖if nodeIdx (0, i₁) < nodeIdx (0, i₂) then
            (a (nodeIdx (0, i₂)) - a (nodeIdx (0, i₁))) ^
              (mult (nodeIdx (0, i₁)) * mult (nodeIdx (0, i₂))) else 1‖) *
        (∏ u : Fin k, ∏ i₁ : Fin d, ∏ i₂ : Fin d,
          ‖if nodeIdx (0, i₁) < nodeIdx (u.succ, i₂) then
            (a (nodeIdx (u.succ, i₂)) - a (nodeIdx (0, i₁))) ^
              (mult (nodeIdx (0, i₁)) * mult (nodeIdx (u.succ, i₂))) else 1‖) := by
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_comm
    rw [hsplit0]
    have hpos_lhs : 0 ≤ ∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m := by positivity
    calc ∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m
        = 1 * (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hD1_ge hD2_ge hpos_lhs (by positivity))
          hD34_ge zero_le_one (by positivity)
  -- Step 5: Upper bound on ‖V.det‖ via Hadamard's inequality.
  have hhad : ‖V.det‖ ≤ ∏ ρ : Fin (∑ idx, mult idx), ‖WithLp.toLp 2 (V ρ)‖ :=
    Matrix.norm_det_le_prod_norm_toLp V
  -- Bound each Euclidean row norm ‖WithLp.toLp 2 (V (finSigmaFinEquiv ⟨idx, t⟩))‖.
  have hrow_le : ∀ (idx : Fin rtot) (t : Fin (mult idx)),
      ‖WithLp.toLp 2 (V (finSigmaFinEquiv ⟨idx, t⟩))‖ ≤
        max 1 ‖a idx‖ ^ N *
          Real.sqrt ((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ)) := by
    intro idx t
    have hnorm_sq : ‖WithLp.toLp 2 (V (finSigmaFinEquiv ⟨idx, t⟩))‖ ^ 2 =
        ∑ j : Fin (∑ idx, mult idx), ‖V (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hbound_sq : ‖WithLp.toLp 2 (V (finSigmaFinEquiv ⟨idx, t⟩))‖ ^ 2 ≤
        (max 1 ‖a idx‖ ^ N *
          Real.sqrt ((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ))) ^ 2 := by
      rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hterm : ∀ j : Fin (∑ idx, mult idx), ‖V (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2 ≤
          (max 1 ‖a idx‖ ^ N) ^ 2 * ((j.1.choose t.1 : ℝ)) ^ 2 := fun j => by
        change ‖Matrix.confluentVandermonde a mult (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2 ≤ _
        rw [Matrix.confluentVandermonde_finSigmaFinEquiv, norm_mul, norm_natCast, norm_pow,
          mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← pow_mul, ← pow_mul]
        have hle1 : ‖a idx‖ ≤ max 1 ‖a idx‖ := le_max_right _ _
        have hexp : (j.1 - t.1) * 2 ≤ N * 2 := by omega
        exact (pow_le_pow_left₀ (norm_nonneg _) hle1 _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hexp)
      calc ∑ j : Fin (∑ idx, mult idx), ‖V (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2
          ≤ ∑ j : Fin (∑ idx, mult idx), (max 1 ‖a idx‖ ^ N) ^ 2 * ((j.1.choose t.1 : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (max 1 ‖a idx‖ ^ N) ^ 2 * ∑ j : Fin (∑ idx, mult idx), ((j.1.choose t.1 : ℝ)) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (max 1 ‖a idx‖ ^ N) ^ 2 * ∑ j ∈ range N, ((j.choose t.1 : ℝ)) ^ 2 := by
            congr 1
            rw [Fin.sum_univ_eq_sum_range (fun j => ((j.choose t.1 : ℝ)) ^ 2), hsum_mult]
        _ ≤ (max 1 ‖a idx‖ ^ N) ^ 2 *
              (((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_range_choose_sq_le N t.1) (sq_nonneg _)
        _ = (max 1 ‖a idx‖ ^ N) ^ 2 * ((N : ℝ) / ((t.1 : ℝ) + 1)) *
              ((N : ℝ) ^ t.1 / (t.1 ! : ℝ)) ^ 2 := by ring
    exact le_of_sq_le_sq hbound_sq (by positivity)
  have hprod_le : ‖V.det‖ ≤ ∏ idx : Fin rtot, ∏ t : Fin (mult idx),
      (max 1 ‖a idx‖ ^ N *
        Real.sqrt ((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ))) := by
    refine hhad.trans ?_
    rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma]
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      fun idx _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => hrow_le idx t
  -- Step 6: Take logarithms of both sides and simplify!
  have hlb_pos : 0 < ∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m := by
    refine Finset.prod_pos fun u _ => pow_pos (pow_pos ?_ d) m
    exact_mod_cast (hps_prime u).pos
  have hlog_ineq := Real.log_le_log hlb_pos (hdet_lb.trans hprod_le)
  have hlog_lhs : Real.log (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) =
      (d : ℝ) * ((m : ℝ) * ∑ p ∈ Pset, Real.log (p : ℝ)) := by
    rw [Real.log_prod fun u _ => (pow_pos (pow_pos (Nat.cast_pos.mpr (hps_prime u).pos) d) m).ne']
    simp_rw [Real.log_pow]
    rw [← hps_sum_log, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun u _ => by ring
  have hterm_pos : ∀ (idx : Fin rtot) (t : Fin (mult idx)),
      0 < max 1 ‖a idx‖ ^ N *
        Real.sqrt ((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ)) := fun idx t => by
    have h1 : (0 : ℝ) < max 1 ‖a idx‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h3 : (0 : ℝ) < (t.1 ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hlog_rhs : Real.log (∏ idx : Fin rtot, ∏ t : Fin (mult idx),
      (max 1 ‖a idx‖ ^ N *
        Real.sqrt ((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ)))) =
      (d : ℝ) * ((((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) -
        (∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) -
        Real.log ((m ! : ℕ) : ℝ) / 2 +
        ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + ∑ p ∈ Pset, (p : ℝ)) *
          Real.log (TauCeti.mahlerMeasure α)) := by
    rw [Real.log_prod fun idx _ => (Finset.prod_pos fun t _ => hterm_pos idx t).ne']
    simp_rw [Real.log_prod fun t _ => (hterm_pos _ t).ne']
    have hterm_log : ∀ (idx : Fin rtot) (t : Fin (mult idx)),
        Real.log (max 1 ‖a idx‖ ^ N *
          Real.sqrt ((N : ℝ) / ((t.1 : ℝ) + 1)) * ((N : ℝ) ^ t.1 / (t.1 ! : ℝ))) =
        (N : ℝ) * Real.log (max 1 ‖a idx‖) +
          ((1 / 2 : ℝ) + (t.1 : ℝ)) * Real.log (N : ℝ) -
          Real.log ((t.1 : ℝ) + 1) / 2 - Real.log ((t.1 ! : ℕ) : ℝ) := fun idx t => by
      have h1 : (0 : ℝ) < max 1 ‖a idx‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h3 : (0 : ℝ) < (t.1 : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < (t.1 ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Real.log_mul (mul_pos (pow_pos h1 N) (Real.sqrt_pos.mpr (div_pos h2 h3))).ne'
          (div_pos (pow_pos h2 t.1) h4).ne',
        Real.log_mul (pow_pos h1 N).ne' (Real.sqrt_pos.mpr (div_pos h2 h3)).ne',
        Real.log_pow, Real.log_sqrt (div_pos h2 h3).le, Real.log_div h2.ne' h3.ne',
        Real.log_div (pow_pos h2 t.1).ne' h4.ne', Real.log_pow]
      ring
    simp_rw [hterm_log]
    rw [← Equiv.sum_comp nodeIdx, Fintype.sum_prod_type, Fin.sum_univ_succ]
    -- Compute block b = 0 (multiplicity m) and blocks b = u.succ (multiplicity 1).
    have hsum_t_cast : ∑ t ∈ range m, ((1 / 2 : ℝ) + (t : ℝ)) = (m : ℝ) ^ 2 / 2 := by
      have h1 : ∑ t ∈ range m, (t : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have hnat : 2 * ∑ t ∈ range m, t = m * (m - 1) := by
          simpa [mul_comm] using Finset.sum_range_id_mul_two m
        have hcast : ((2 * ∑ t ∈ range m, t : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub hm] at hcast
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, h1]
      ring
    have hsum_log_succ : ∑ t ∈ range m, Real.log ((t : ℝ) + 1) = Real.log ((m ! : ℕ) : ℝ) := by
      rw [← Real.log_prod (f := fun t : ℕ => (t : ℝ) + 1) fun t _ => by positivity]
      congr 1
      have hnat : ∏ t ∈ range m, (t + 1) = m ! := Finset.prod_range_add_one_eq_factorial m
      exact_mod_cast hnat
    have hfin_sum : ∀ {n₁ n₂ : ℕ} (_h : n₁ = n₂) (g : ℕ → ℝ),
        ∑ t : Fin n₁, g t.1 = ∑ t ∈ range n₂, g t := by
      rintro _ _ rfl g; exact Fin.sum_univ_eq_sum_range g _
    have hblk0 : (∑ i : Fin d, ∑ t : Fin (mult (nodeIdx (0, i))),
        ((N : ℝ) * Real.log (max 1 ‖a (nodeIdx (0, i))‖) +
          ((1 / 2 : ℝ) + (t.1 : ℝ)) * Real.log (N : ℝ) -
          Real.log ((t.1 : ℝ) + 1) / 2 - Real.log ((t.1 ! : ℕ) : ℝ))) =
        (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α) +
          (d : ℝ) * (((m : ℝ) ^ 2 / 2) * Real.log (N : ℝ) -
            Real.log ((m ! : ℕ) : ℝ) / 2 - ∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) := by
      have hinner : ∀ i : Fin d, (∑ t : Fin (mult (nodeIdx (0, i))),
          ((N : ℝ) * Real.log (max 1 ‖a (nodeIdx (0, i))‖) +
            ((1 / 2 : ℝ) + (t.1 : ℝ)) * Real.log (N : ℝ) -
            Real.log ((t.1 : ℝ) + 1) / 2 - Real.log ((t.1 ! : ℕ) : ℝ))) =
          (m : ℝ) * ((N : ℝ) * Real.log (max 1 ‖αs i‖)) +
            (((m : ℝ) ^ 2 / 2) * Real.log (N : ℝ) -
              Real.log ((m ! : ℕ) : ℝ) / 2 - ∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) := fun i => by
        simp only [a, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte]
        rw [hfin_sum (by simp [mult] : mult (nodeIdx (0, i)) = m) (fun t =>
          (N : ℝ) * Real.log (max 1 ‖αs i‖) + ((1 / 2 : ℝ) + (t : ℝ)) * Real.log (N : ℝ) -
            Real.log ((t : ℝ) + 1) / 2 - Real.log ((t ! : ℕ) : ℝ))]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_div, hsum_t_cast, hsum_log_succ]
        ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hM : ∑ i : Fin d, (m : ℝ) * ((N : ℝ) * Real.log (max 1 ‖αs i‖)) =
          (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
        rw [hlogM_eq, Finset.mul_sum]
        refine sum_congr rfl fun i _ => by ring
      rw [hM]
    have hblk1 : (∑ u : Fin k, ∑ i : Fin d, ∑ t : Fin (mult (nodeIdx (u.succ, i))),
        ((N : ℝ) * Real.log (max 1 ‖a (nodeIdx (u.succ, i))‖) +
          ((1 / 2 : ℝ) + (t.1 : ℝ)) * Real.log (N : ℝ) -
          Real.log ((t.1 : ℝ) + 1) / 2 - Real.log ((t.1 ! : ℕ) : ℝ))) =
        (N : ℝ) * (∑ p ∈ Pset, (p : ℝ)) * Real.log (TauCeti.mahlerMeasure α) +
          (d : ℝ) * (((k : ℝ) / 2) * Real.log (N : ℝ)) := by
      have hinner : ∀ (u : Fin k) (i : Fin d),
          (∑ t : Fin (mult (nodeIdx (u.succ, i))),
            ((N : ℝ) * Real.log (max 1 ‖a (nodeIdx (u.succ, i))‖) +
              ((1 / 2 : ℝ) + (t.1 : ℝ)) * Real.log (N : ℝ) -
              Real.log ((t.1 : ℝ) + 1) / 2 - Real.log ((t.1 ! : ℕ) : ℝ))) =
          (N : ℝ) * (ps u : ℝ) * Real.log (max 1 ‖αs i‖) + (1 / 2 : ℝ) * Real.log (N : ℝ) := by
        intro u i
        simp only [a, Equiv.symm_apply_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
        rw [hfin_sum (by simp [mult] : mult (nodeIdx (u.succ, i)) = 1) (fun t =>
          (N : ℝ) * Real.log (max 1 ‖αs i ^ ps u‖) + ((1 / 2 : ℝ) + (t : ℝ)) * Real.log (N : ℝ) -
            Real.log ((t : ℝ) + 1) / 2 - Real.log ((t ! : ℕ) : ℝ)), Finset.sum_range_one]
        simp only [Nat.cast_zero, add_zero, zero_add, Real.log_one, zero_div, sub_zero,
          Nat.factorial_zero, Nat.cast_one, norm_pow]
        have hmax_pow : max (1 : ℝ) (‖αs i‖ ^ ps u) = max (1 : ℝ) ‖αs i‖ ^ ps u := by
          rcases le_total (1 : ℝ) ‖αs i‖ with h | h
          · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
          · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
        rw [hmax_pow, Real.log_pow]
        ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hM : ∑ u : Fin k, ∑ i : Fin d, (N : ℝ) * (ps u : ℝ) * Real.log (max 1 ‖αs i‖) =
          (N : ℝ) * (∑ p ∈ Pset, (p : ℝ)) * Real.log (TauCeti.mahlerMeasure α) := by
        rw [← hps_sum_val, Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun u _ => by rw [hlogM_eq, Finset.mul_sum]
      rw [hM]; ring
    rw [hblk0, hblk1, show (N : ℝ) = (d : ℝ) * ((m : ℝ) + (k : ℝ)) by simp [N]]; ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  exact le_of_mul_le_mul_left hlog_ineq (Nat.cast_pos.mpr hd_pos)

end PaperLib
