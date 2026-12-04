/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeIsom
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hecke Relations, Spinor and Standard Hecke Polynomials for $\mathrm{GSp}_4$

Computes the explicit Satake images of the secondary and degree-$2$ Hecke operators $T_1(p^2)$ and
$T_0(p^2)$, proves the fundamental quadratic Hecke relation
$T(p)^2 = T_0(p^2) + (p + 1) T_1(p^2) + (p + 1)(p^2 + 1) R_p$ in
$\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$, and defines the degree-$4$ spinor Hecke
polynomial $Q_p^{\mathrm{spin}}(X)$ and degree-$5$ standard Hecke polynomial
$Q_p^{\mathrm{std}}(X)$, proving their exact Satake factorizations and palindromic /
anti-palindromic functional symmetries unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `gsp4SpinorPoly`, `gsp4StandardPoly`.

## Main results

* `satakeTransform_T1p2`, `gsp4Hecke_Tp_sq`, `satakeTransform_T0p2`.
* `gsp4SpinorPoly_eq`, `gsp4SpinorPoly_coeff_zero`, `gsp4SpinorPoly_satake_factor`,
  `gsp4SpinorPoly_functional_symm`.
* `gsp4StandardPoly_eq`, `gsp4StandardPoly_coeff_zero`, `gsp4StandardPoly_satake_factor`,
  `gsp4StandardPoly_functional_symm`.

## References

* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*,
  Russian Math. Surveys **29** (1974), no. 3, 45--116, doi:10.1070/rm1974v029n03abeh001285.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, 1987, doi:10.1007/978-3-642-70341-6.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, 2007, doi:10.1007/978-3-540-73324-9.

## Tags

Hecke polynomials, spinor Euler factor, standard Euler factor, quadratic Hecke relation, GSp(4)
-/

public section

open Matrix Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Secondary Hecke Operator $T_1(p^2)$ and Quadratic Hecke Relation -/

section SecondaryGenerators

private lemma t1p2_minor2_bound {p : ℕ} [Fact p.Prime] (a c1 c2 c3 : ℚ_[p])
    (ha : ‖a‖ = (p : ℝ)⁻¹) (h1 : ‖c1‖ ≤ 1) (h2 : ‖c2‖ ≤ 1) (h3 : ‖c3‖ ≤ 1)
    (hd : ‖c1 * c3 - c2 * c2‖ ≤ (p : ℝ) ^ (-1 : ℤ)) :
    ∀ i1 i2 j1 j2 : Fin 4,
      ‖cartanMinor2 (cartanMat4 (cartanVec4 a 0 c1 c2) (cartanVec4 0 a c2 c3)
        (cartanVec4 0 0 a 0) (cartanVec4 0 0 0 a)) i1 i2 j1 j2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hp1.le)
  have hz : (p : ℝ) ^ (-1 : ℤ) = (p : ℝ)⁻¹ := by rw [zpow_neg, zpow_one]
  let M := cartanMat4 (cartanVec4 a 0 c1 c2) (cartanVec4 0 a c2 c3)
    (cartanVec4 0 0 a 0) (cartanVec4 0 0 0 a)
  have hM1 : ∀ i j : Fin 4, ‖M i j‖ ≤ 1 := fun i j ↦ by
    simp only [M, cartanMat4_apply]
    fin_cases i <;> fin_cases j <;>
      simp [cartanVec4_eval, ha, h1, h2, h3, inv_le_one_of_one_le₀ hp1.le]
  have hMs : ∀ i j : Fin 4, ¬(i.val < 2 ∧ 2 ≤ j.val) → ‖M i j‖ ≤ (p : ℝ)⁻¹ := fun i j h ↦ by
    simp only [M, cartanMat4_apply]
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; exact h ⟨by decide, by decide⟩) | simp [cartanVec4_eval, ha, hinv_nn]
  have hprod : ∀ i j k l : Fin 4,
      (¬(i.val < 2 ∧ 2 ≤ j.val) ∨ ¬(k.val < 2 ∧ 2 ≤ l.val)) →
      ‖M i j * M k l‖ ≤ (p : ℝ)⁻¹ := fun i j k l h ↦ by
    rw [norm_mul]
    rcases h with h' | h'
    · exact le_trans (mul_le_mul (hMs i j h') (hM1 k l) (norm_nonneg _) hinv_nn) (by rw [mul_one])
    · exact le_trans (mul_le_mul (hM1 i j) (hMs k l h') (norm_nonneg _) zero_le_one)
        (by rw [one_mul])
  rw [hz]; intro i1 i2 j1 j2; rw [cartanMinor2_eq]
  by_cases hblk : i1.val < 2 ∧ i2.val < 2 ∧ 2 ≤ j1.val ∧ 2 ≤ j2.val
  · have hd1 : ‖c1 * c3 - c2 * c2‖ ≤ (p : ℝ)⁻¹ := hz ▸ hd
    have hd' : ‖c2 * c2 - c1 * c3‖ ≤ (p : ℝ)⁻¹ := by
      rw [show c2 * c2 - c1 * c3 = -(c1 * c3 - c2 * c2) by ring, norm_neg]; exact hd1
    have hd2 : ‖c3 * c1 - c2 * c2‖ ≤ (p : ℝ)⁻¹ := by rw [mul_comm c3 c1]; exact hd1
    have hd3 : ‖c2 * c2 - c3 * c1‖ ≤ (p : ℝ)⁻¹ := by rw [mul_comm c3 c1]; exact hd'
    have hcm : ∀ x y : ℚ_[p], ‖x * y - y * x‖ ≤ (p : ℝ)⁻¹ := fun x y ↦ by
      rw [mul_comm y x, sub_self, norm_zero]; exact hinv_nn
    have hi1 : i1 = 0 ∨ i1 = 1 := by fin_cases i1 <;> simp at hblk ⊢
    have hi2 : i2 = 0 ∨ i2 = 1 := by fin_cases i2 <;> simp at hblk ⊢
    have hj1 : j1 = 2 ∨ j1 = 3 := by fin_cases j1 <;> simp at hblk ⊢
    have hj2 : j2 = 2 ∨ j2 = 3 := by fin_cases j2 <;> simp at hblk ⊢
    rcases hi1 with rfl | rfl <;> rcases hi2 with rfl | rfl <;>
      rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
      (simp only [cartanMat4_apply, cartanVec4_eval, Fin.isValue, sub_self, norm_zero];
       first | exact hinv_nn | exact hd1 | exact hd2 | exact hd' | exact hd3 | exact hcm _ _)
  · rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · exact hprod i1 j1 i2 j2 (by
        by_contra h; push Not at h; exact hblk ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩)
    · rw [norm_neg]; exact hprod i1 j2 i2 j1 (by
        by_contra h; push Not at h; exact hblk ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩)

private lemma satakeCoeff_T1p2_central (p : ℕ) [Fact p.Prime] :
    satakeCoeff p (gsp4HeckeT1p2 p) ⟨1, 1, 2⟩ =
      ((p : ℚ) ^ (-1 : ℤ)) * (1 - (p : ℚ) ^ (-2 : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let v1 : CartanDomCochar := ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  let v0 : CartanDomCochar := ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  have hB2 : ∀ (x s1 s2 s3 : ℚ_[p]),
      (gsp4HeckeT1p2 p).toFun (cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat x s1 s2 s3) ≠ 0 →
        ‖x‖ ≤ (p : ℝ) ^ 1 ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * 1) ∧
        ‖s2‖ ≤ (p : ℝ) ^ 1 ∧ ‖s3‖ ≤ (p : ℝ) ^ 1 := by
    intro x s1 s2 s3 hne
    rw [(gsp4Hecke_generators_eq p).2.2.2.1, gsp4HeckeBasis_apply] at hne
    have hinv : cartanDomInvariant p
        (cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat x s1 s2 s3) = v1 := by
      by_contra hnot; exact hne (by simp [v1, hnot])
    rcases ((cartanDomInvariant_laws p _).2.1 v1).mp hinv with ⟨k1, hk1, k2, hk2, heq⟩
    have hentry : ∀ i j : Fin 4,
        ‖(cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat x s1 s2 s3).mat i j‖ ≤ 1 := by
      rw [heq]; simpa [v1] using cartan_entry_norm_mul_compact hk1 hk2
        (zpow_nonneg (zero_le_one.trans hp1.le) _) (cartanCocharMat_entry_norm_le v1.isDom)
    have hpe : ∀ z : ℚ_[p],
        ‖((cartanPrimeUnit p ^ (1 : ℤ) : ℚ_[p]ˣ) : ℚ_[p]) * z‖ ≤ 1 →
        ‖z‖ ≤ (p : ℝ) ^ 1 := fun z hz ↦ by
      rw [norm_mul, cartan_norm_primeUnit_zpow, zpow_neg, zpow_one] at hz
      have := mul_le_mul_of_nonneg_left hz (zero_lt_one.trans hp1).le
      rwa [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hp1).ne', one_mul, mul_one,
        ← pow_one (p : ℝ)] at this
    have hx : ‖x‖ ≤ (p : ℝ) ^ 1 := hpe x (by simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat,
      cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four] using hentry 0 1)
    have hs2 : ‖s2‖ ≤ (p : ℝ) ^ 1 := hpe s2 (by simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat,
      cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four] using hentry 1 2)
    have hs3 : ‖s3‖ ≤ (p : ℝ) ^ 1 := hpe s3 (by simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat,
      cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four] using hentry 1 3)
    have hs1 : ‖s1‖ ≤ (p : ℝ) ^ (2 * 1) := by
      have h02 := hpe (s1 + x * s2) (by simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat,
        cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four] using hentry 0 2)
      rw [show s1 = (s1 + x * s2) + -(x * s2) by ring]
      refine (Padic.nonarchimedean _ _).trans
        (max_le (le_trans h02 (pow_le_pow_right₀ hp1.le (by omega))) ?_)
      rw [norm_neg, norm_mul, show (p : ℝ) ^ (2 * 1) = (p : ℝ) ^ 1 * (p : ℝ) ^ 1 by ring]
      exact mul_le_mul hx hs2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hp1.le) _)
    exact ⟨hx, hs1, hs2, hs3⟩
  have hchar : ∀ (x : Fin (p ^ 1)) (s1 : Fin (p ^ (2 * 1))) (s2 s3 : Fin (p ^ 1)),
      cartanDomInvariant p (cartanCocharMat p ⟨1, 1, 2⟩ *
        cartanUnipMat (satakePadicRep p 1 x) (satakePadicRep p (2 * 1) s1)
          (satakePadicRep p 1 s2) (satakePadicRep p 1 s3)) = v1 ↔
      x.val = 0 ∧ p ∣ s1.val ∧
      ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
      (p : ℤ) ∣ (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2) := by
    intro x s1 s2 s3
    let ux := satakePadicRep p 1 x; let u1 := satakePadicRep p (2 * 1) s1
    let u2 := satakePadicRep p 1 s2; let u3 := satakePadicRep p 1 s3
    let pi1 : ℚ_[p] := (cartanPrimeUnit p : ℚ_[p])
    have hnorm_p1 : ‖pi1‖ = (p : ℝ)⁻¹ := by simpa [pi1] using cartan_norm_primeUnit_zpow p 1
    have hp_cancel : pi1 * ((cartanPrimeUnit p ^ (-1 : ℤ) : ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
      simp only [pi1, zpow_neg, zpow_one, Units.val_inv_eq_inv_val]
      exact mul_inv_cancel₀ (cartanPrimeUnit p).ne_zero
    have h2e : pi1 * u2 = (s2.val : ℚ_[p]) := by
      simp only [u2, satakePadicRep_eq, Nat.cast_one]
      rw [mul_comm (s2.val : ℚ_[p]), ← mul_assoc, hp_cancel, one_mul]
    have h3e : pi1 * u3 = (s3.val : ℚ_[p]) := by
      simp only [u3, satakePadicRep_eq, Nat.cast_one]
      rw [mul_comm (s3.val : ℚ_[p]), ← mul_assoc, hp_cancel, one_mul]
    have h1e_of : ∀ q1 : ℕ, s1.val = p * q1 → pi1 * u1 = (q1 : ℚ_[p]) := fun q1 hq1 ↦ by
      have hu1_eq : u1 = (q1 : ℚ_[p]) * ((cartanPrimeUnit p ^ (-1 : ℤ) : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [u1, satakePadicRep_eq, hq1, Nat.cast_mul, mul_comm (p : ℚ_[p]), mul_assoc]
        congr 1; rw [← cartanPrimeUnit_val p]
        simp only [Nat.cast_ofNat, Nat.cast_one, mul_one]
        rw [zpow_neg, zpow_neg, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
          Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, sq,
          mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (cartanPrimeUnit p).ne_zero, one_mul]
      rw [hu1_eq, mul_comm (q1 : ℚ_[p]), ← mul_assoc, hp_cancel, one_mul]
    have hzero_iff : ∀ m : Fin (p ^ 1), ‖satakePadicRep p 1 m‖ ≤ 1 ↔ m.val = 0 := fun m ↦ by
      have h := (satakePadicRep_existsUnique 1).2.1 m ⟨0, pow_pos hp.pos 1⟩
      rw [show satakePadicRep p 1 ⟨0, pow_pos hp.pos 1⟩ = 0 by rw [satakePadicRep_eq]; simp,
        sub_zero] at h
      exact h.trans ⟨fun hm ↦ congrArg Fin.val hm, fun hv ↦ Fin.ext hv⟩
    have h_div_iff : ‖u1‖ ≤ (p : ℝ) ^ 1 ↔ p ∣ s1.val := by
      simp only [u1, satakePadicRep_eq, norm_mul, cartan_norm_primeUnit_zpow, neg_neg, zpow_natCast]
      have h1 : ‖(s1.val : ℚ_[p])‖ * (p : ℝ) ^ (2 * 1) ≤ (p : ℝ) ^ 1 ↔
          ‖(s1.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
        rw [show (p : ℝ) ^ (-(1 : ℕ) : ℤ) = (p : ℝ)⁻¹ by simp,
          show (p : ℝ) ^ (2 * 1) = (p : ℝ) ^ 2 by ring, pow_one]
        constructor
        · intro h
          have h2 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (pow_pos hp_pos 2).le)
          rwa [mul_assoc, mul_inv_cancel₀ (pow_pos hp_pos 2).ne', mul_one,
            show (p : ℝ) * ((p : ℝ) ^ 2)⁻¹ = (p : ℝ)⁻¹ by field_simp [hp_pos.ne']] at h2
        · intro h
          have h2 := mul_le_mul_of_nonneg_right h (pow_pos hp_pos 2).le
          rwa [show (p : ℝ)⁻¹ * (p : ℝ) ^ 2 = (p : ℝ) by field_simp [hp_pos.ne']] at h2
      rw [h1, show (s1.val : ℚ_[p]) = ((s1.val : ℤ) : ℚ_[p]) by norm_cast,
        Padic.norm_int_le_pow_iff_dvd, pow_one]; exact_mod_cast Iff.rfl
    constructor
    · intro hinv
      rcases ((cartanDomInvariant_laws p _).2.1 v1).mp hinv with ⟨k1, hk1, k2, hk2, heq⟩
      have hentry : ∀ i j : Fin 4,
          ‖(cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat ux u1 u2 u3).mat i j‖ ≤ 1 := by
        rw [heq]; simpa [v1] using cartan_entry_norm_mul_compact hk1 hk2
          (zpow_nonneg (zero_le_one.trans hp1.le) _) (cartanCocharMat_entry_norm_le v1.isDom)
      have hmin : ∀ i1 i2 j1 j2 : Fin 4,
          ‖cartanMinor2 (cartanCocharMat p ⟨1, 1, 2⟩ *
            cartanUnipMat ux u1 u2 u3).mat i1 i2 j1 j2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
        rw [heq]; simpa [v1] using cartan_minor2_norm_mul_compact hk1 hk2
          (cartanCocharMat_minor2_norm_le v1.isDom)
      have hx0 : x.val = 0 := by
        have hm := hmin 0 3 1 2; rw [cartanMinor2_eq] at hm
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_neg,
          norm_neg, norm_mul, zpow_one] at hm
        have hux2 : ‖ux‖ ^ 2 ≤ (p : ℝ) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
          have h1 : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖ux‖ ^ 2 ≤ (p : ℝ)⁻¹ := by
            rw [zpow_neg, zpow_one, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one,
              show ‖(cartanPrimeUnit p : ℚ_[p])‖ = (p : ℝ)⁻¹ from hnorm_p1] at hm
            linarith [show ((p : ℝ)⁻¹ * ‖ux‖) * ((p : ℝ)⁻¹ * ‖ux‖) =
              (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖ux‖ ^ 2 by ring]
          have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos hp_pos 2).le
          have hl : (p : ℝ) ^ 2 * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖ux‖ ^ 2) =
              ‖ux‖ ^ 2 := by field_simp [hp_pos.ne']
          have hr : (p : ℝ) ^ 2 * (p : ℝ)⁻¹ = (p : ℝ) := by field_simp [hp_pos.ne']
          rwa [hl, hr] at h2
        have hux_le1 : ‖ux‖ ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hux_nz : ux ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          rw [Padic.norm_eq_zpow_neg_valuation hux_nz] at hgt hux2
          have hv : (0 : ℤ) < -ux.valuation := by
            rw [← zpow_zero (p : ℝ)] at hgt; exact (zpow_lt_zpow_iff_right₀ hp1).mp hgt
          have hgep : (p : ℝ) ≤ (p : ℝ) ^ (-ux.valuation) := by
            have h1z : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ (-ux.valuation) :=
              zpow_le_zpow_right₀ hp1.le (by omega)
            rwa [zpow_one] at h1z
          nlinarith
        exact (hzero_iff x).mp hux_le1
      have hux0 : ux = 0 := by simp only [ux, satakePadicRep_eq, hx0, Nat.cast_zero, zero_mul]
      have hs1_dvd : p ∣ s1.val := by
        have h02 := hentry 0 2
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, hux0, norm_mul, zpow_one] at h02
        have h02' : (p : ℝ)⁻¹ * ‖u1‖ ≤ 1 := by simpa [pi1, hnorm_p1] using h02
        have hu1_le : ‖u1‖ ≤ (p : ℝ) ^ 1 := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
          have := mul_le_mul_of_nonneg_left h02' hp_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one, ← pow_one (p : ℝ)] at this
        exact h_div_iff.mp hu1_le
      have hnz : ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) := by
        rintro ⟨e1, e2, e3⟩
        have hu : cartanUnipMat ux u1 u2 u3 = 1 := by
          simp only [ux, u1, u2, u3, satakePadicRep_eq, hx0, e1, e2, e3, Nat.cast_zero, zero_mul]
          exact (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1
        have hinv0 : cartanDomInvariant p (cartanCocharMat p v0.val) = v1 := by
          have h := hinv; change cartanDomInvariant p (cartanCocharMat p ⟨1, 1, 2⟩ *
            cartanUnipMat ux u1 u2 u3) = v1 at h
          rw [hu, mul_one] at h; exact h
        rw [(cartanDomInvariant_laws p 1).2.2.2.1 v0] at hinv0
        have := congrArg (fun u : CartanDomCochar ↦ u.val.a) hinv0
        simp [v0, v1] at this
      have hdet : (p : ℤ) ∣
          (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2) := by
        have hm := hmin 0 1 2 3; rw [cartanMinor2_eq] at hm
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, hux0, zpow_one] at hm
        rcases hs1_dvd with ⟨q1, hq1⟩
        have hq1_eq : s1.val / p = q1 := by rw [hq1, Nat.mul_div_right _ hp.pos]
        have hprod_eq : pi1 * u1 * (pi1 * u3) - pi1 * u2 * (pi1 * u2) =
            (((q1 : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2 : ℤ) : ℚ_[p]) := by
          rw [h1e_of q1 hq1, h2e, h3e]; push_cast; ring
        change ‖pi1 * u1 * (pi1 * u3) - pi1 * u2 * (pi1 * u2)‖ ≤ _ at hm
        rw [hprod_eq] at hm
        have hd := (Padic.norm_int_le_pow_iff_dvd ((q1 : ℤ) * (s3.val : ℤ) -
          (s2.val : ℤ) ^ 2) 1).mp (by simpa using hm)
        simpa [hq1_eq, pow_one] using hd
      exact ⟨hx0, hs1_dvd, hnz, hdet⟩
    · rintro ⟨hx0, hs1_dvd, hnz, hdet⟩
      have hux0 : ux = 0 := by simp only [ux, satakePadicRep_eq, hx0, Nat.cast_zero, zero_mul]
      rcases hs1_dvd with ⟨q1, hq1⟩
      have hq1_eq : s1.val / p = q1 := by rw [hq1, Nat.mul_div_right _ hp.pos]
      rw [hq1_eq] at hdet
      let g := cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat ux u1 u2 u3
      let v := cartanDomInvariant p g
      have h1e : pi1 * u1 = (q1 : ℚ_[p]) := h1e_of q1 hq1
      have hnat_le : ∀ n : ℕ, ‖(n : ℚ_[p])‖ ≤ 1 := fun n ↦ by
        simpa using Padic.norm_int_le_one (p := p) (n : ℤ)
      have hgmat : g.mat = cartanMat4 (cartanVec4 pi1 0 (q1 : ℚ_[p]) (s2.val : ℚ_[p]))
          (cartanVec4 0 pi1 (s2.val : ℚ_[p]) (s3.val : ℚ_[p]))
          (cartanVec4 0 0 pi1 0) (cartanVec4 0 0 0 pi1) := by
        ext i j
        simp only [g, cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, hux0, zpow_one]
        fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval, pi1, h1e, h2e, h3e]
      have hentry_g : ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1 := fun i j ↦ by
        rw [hgmat]; simp only [cartanMat4_apply]
        fin_cases i <;> fin_cases j <;>
          simp [cartanVec4_eval, hnat_le, hnorm_p1, inv_le_one_of_one_le₀ hp1.le]
      have hdet_norm :
          ‖(q1 : ℚ_[p]) * (s3.val : ℚ_[p]) - (s2.val : ℚ_[p]) * (s2.val : ℚ_[p])‖ ≤
            (p : ℝ) ^ (-1 : ℤ) := by
        have h := (Padic.norm_int_le_pow_iff_dvd ((q1 : ℤ) * (s3.val : ℤ) -
          (s2.val : ℤ) ^ 2) 1).mpr (by simpa [pow_one] using hdet)
        simpa [sq] using h
      have hmin_g : ∀ i1 i2 j1 j2 : Fin 4,
          ‖cartanMinor2 g.mat i1 i2 j1 j2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
        rw [hgmat]
        exact t1p2_minor2_bound pi1 (q1 : ℚ_[p]) (s2.val : ℚ_[p]) (s3.val : ℚ_[p])
          hnorm_p1 (hnat_le q1) (hnat_le s2.val) (hnat_le s3.val) hdet_norm
      rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
      have hv_sim : v.val.c = 2 := by
        have htv : cartanCocharMat p v.val = k1⁻¹ * g * k2⁻¹ := by
          change g = k1 * cartanCocharMat p v.val * k2 at hgeq; rw [hgeq]; group
        have hs : ‖((cartanCocharMat p v.val).sim : ℚ_[p])‖ =
            ‖((k1⁻¹ * g * k2⁻¹).sim : ℚ_[p])‖ := by rw [htv]
        have hk1i :=
          (cartanCompactSubgroup_mem_iff k1⁻¹).mp ((cartanCompactSubgroup p).inv_mem hk1)
        have hk2i :=
          (cartanCompactSubgroup_mem_iff k2⁻¹).mp ((cartanCompactSubgroup p).inv_mem hk2)
        simp only [g, cartanGSp4_mul_sim, cartanCocharMat_sim, cartanUnipMat_sim, Units.val_mul,
          norm_mul, hk1i.1, hk2i.1, mul_one, one_mul, cartan_norm_primeUnit_zpow] at hs
        have := (zpow_right_strictMono₀ hp1).injective hs; omega
      have htv_eq : cartanCocharMat p v.val = k1⁻¹ * g * k2⁻¹ := by
        change g = k1 * cartanCocharMat p v.val * k2 at hgeq; rw [hgeq]; group
      have hva : v.val.a ≤ 2 := by
        have h := cartan_entry_norm_mul_compact ((cartanCompactSubgroup p).inv_mem hk1)
          ((cartanCompactSubgroup p).inv_mem hk2) zero_le_one hentry_g 2 2
        rw [← htv_eq, cartanCocharMat_mat_apply] at h
        simp only [cartanVec4_eval, ↓reduceIte, cartan_norm_primeUnit_zpow, neg_sub] at h
        rw [← zpow_zero (p : ℝ)] at h
        have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
      have hvab : v.val.a + v.val.b ≤ 3 := by
        have h := cartan_minor2_norm_mul_compact ((cartanCompactSubgroup p).inv_mem hk1)
          ((cartanCompactSubgroup p).inv_mem hk2) hmin_g 2 3 2 3
        rw [← htv_eq, cartanMinor2_eq] at h
        simp only [cartanCocharMat_mat_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq, mul_zero,
          sub_zero, norm_mul, cartan_norm_primeUnit_zpow,
          ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h
        have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
      have hv_ne0 : v ≠ v0 := by
        intro heq
        have htv0 : cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat ux u1 u2 u3 =
            k1 * cartanCocharMat p ⟨1, 1, 2⟩ * k2 := by
          change cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat ux u1 u2 u3 =
            k1 * cartanCocharMat p v.val * k2 at hgeq
          rwa [heq] at hgeq
        have hu_mem : cartanUnipMat ux u1 u2 u3 ∈ cartanCompactSubgroup p := by
          have hcomm : cartanCocharMat p ⟨1, 1, 2⟩ * k1 =
              k1 * cartanCocharMat p ⟨1, 1, 2⟩ := by
            ext1
            · ext i j
              simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                cartanCocharMat_mat_apply]
              fin_cases i <;> fin_cases j <;>
                (simp [cartanVec4_eval, show (2 : ℤ) - 1 = 1 by norm_num]; ring)
            · simp [cartanGSp4_mul_sim, mul_comm]
          have hEq : cartanUnipMat ux u1 u2 u3 = k1 * k2 := by
            have h1 : cartanCocharMat p ⟨1, 1, 2⟩ * cartanUnipMat ux u1 u2 u3 =
                cartanCocharMat p ⟨1, 1, 2⟩ * (k1 * k2) := by
              rw [← mul_assoc, hcomm]; exact htv0
            exact mul_left_cancel h1
          rw [hEq]; exact (cartanCompactSubgroup p).mul_mem hk1 hk2
        rw [cartanUnipMat_mem_compact_iff] at hu_mem
        have e2 : s2.val = 0 := (hzero_iff s2).mp hu_mem.2.2.1
        have e3 : s3.val = 0 := (hzero_iff s3).mp hu_mem.2.2.2
        have e1 : s1.val = 0 := by
          have h0eq : satakePadicRep p (2 * 1) ⟨0, pow_pos hp.pos _⟩ = 0 := by
            rw [satakePadicRep_eq]; simp
          have h := ((satakePadicRep_existsUnique (2 * 1)).2.1 s1 ⟨0, pow_pos hp.pos _⟩).mp
            (by rw [h0eq, sub_zero]; exact hu_mem.2.1)
          exact congrArg Fin.val h
        exact hnz ⟨e1, e2, e3⟩
      have hvdom := (cartanIsDominant_iff v.val).mp v.isDom
      change v = v1
      exact CartanDomCochar.ext (by
        ext
        · by_contra hne
          exact hv_ne0 (CartanDomCochar.ext (by ext <;> dsimp only [v0, v1] at * <;> omega))
        · dsimp only [v1]; omega
        · exact hv_sim)
  rw [satake_coeff_eq_box_sum (gsp4HeckeT1p2 p) ⟨1, 1, 2⟩ hB2]
  dsimp only [v1] at hchar
  simp_rw [(gsp4Hecke_generators_eq p).2.2.2.1, gsp4HeckeBasis_apply, hchar]
  have hcount : (∑ x : Fin (p ^ 1), ∑ s1 : Fin (p ^ (2 * 1)), ∑ s2 : Fin (p ^ 1),
      ∑ s3 : Fin (p ^ 1),
        if x.val = 0 ∧ p ∣ s1.val ∧ ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
           (p : ℤ) ∣ (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2)
        then (1 : ℚ) else 0) = (p : ℚ) ^ 2 - 1 := by
    have hx0_sum : (∑ x : Fin (p ^ 1), ∑ s1 : Fin (p ^ (2 * 1)), ∑ s2 : Fin (p ^ 1),
        ∑ s3 : Fin (p ^ 1),
          if x.val = 0 ∧ p ∣ s1.val ∧ ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
             (p : ℤ) ∣ (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2)
          then (1 : ℚ) else 0) =
        ∑ s1 : Fin (p ^ (2 * 1)), ∑ s2 : Fin (p ^ 1), ∑ s3 : Fin (p ^ 1),
          if p ∣ s1.val ∧ ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
             (p : ℤ) ∣ (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2)
          then (1 : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨0, pow_pos hp.pos 1⟩]
      · simp only [true_and]
      · intro x _ hne; have hx0 : x.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [hx0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hx0_sum]
    have hs1_sum : (∑ s1 : Fin (p ^ (2 * 1)), ∑ s2 : Fin (p ^ 1), ∑ s3 : Fin (p ^ 1),
        if p ∣ s1.val ∧ ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
           (p : ℤ) ∣ (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2)
        then (1 : ℚ) else 0) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        if ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0) ∧
           (p : ℤ) ∣ ((a.val : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2)
        then (1 : ℚ) else 0 := by
      have hsub : (∑ s1 : Fin (p ^ (2 * 1)), ∑ s2 : Fin (p ^ 1), ∑ s3 : Fin (p ^ 1),
          if p ∣ s1.val ∧ ¬(s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
             (p : ℤ) ∣ (((s1.val / p : ℕ) : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2)
          then (1 : ℚ) else 0) =
        ∑ a : Fin p, ∑ s2 : Fin (p ^ 1), ∑ s3 : Fin (p ^ 1),
          if ¬(a.val = 0 ∧ s2.val = 0 ∧ s3.val = 0) ∧
             (p : ℤ) ∣ ((a.val : ℤ) * (s3.val : ℤ) - (s2.val : ℤ) ^ 2)
          then (1 : ℚ) else 0 := by
        let ι : Fin p → Fin (p ^ (2 * 1)) := fun a ↦
          ⟨p * a.val, by calc p * a.val < p * p := Nat.mul_lt_mul_of_pos_left a.isLt hp.pos
            _ = p ^ (2 * 1) := by ring⟩
        rw [← Finset.sum_subset (s₁ := Finset.univ.image ι) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a1 _ a2 _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos
            (congrArg Fin.val h)))]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s2 _ ↦
            Finset.sum_congr rfl fun s3 _ ↦ ?_
          simp only [dvd_mul_right, Nat.mul_div_right _ hp.pos, ι, mul_eq_zero, hp.ne_zero,
            false_or, true_and]
        · intro s1 _ hnot
          have hndvd : ¬p ∣ s1.val := by
            rintro ⟨a, ha⟩
            have hlt := s1.isLt; rw [ha, show p ^ (2 * 1) = p * p by ring] at hlt
            exact hnot (Finset.mem_image.mpr
              ⟨⟨a, Nat.lt_of_mul_lt_mul_left hlt⟩, Finset.mem_univ _, Fin.ext ha.symm⟩)
          simp [hndvd]
      rw [hsub]
      refine Finset.sum_congr rfl fun a _ ↦ Fintype.sum_equiv (finCongr (pow_one p)) _ _ fun s2 ↦
        Fintype.sum_equiv (finCongr (pow_one p)) _ _ fun s3 ↦ by simp
    rw [hs1_sum]
    have ha0 : (∑ b : Fin p, ∑ c : Fin p,
        if ¬((0 : ℕ) = 0 ∧ b.val = 0 ∧ c.val = 0) ∧
           (p : ℤ) ∣ (((0 : ℕ) : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2)
        then (1 : ℚ) else 0) = (p : ℚ) - 1 := by
      have hb0 : ∀ b : Fin p, (∑ c : Fin p,
          if ¬((0 : ℕ) = 0 ∧ b.val = 0 ∧ c.val = 0) ∧
             (p : ℤ) ∣ (((0 : ℕ) : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2)
          then (1 : ℚ) else 0) = if b.val = 0 then (p : ℚ) - 1 else 0 := by
        intro b
        by_cases hbz : b.val = 0
        · simp only [hbz, ↓reduceIte, true_and, Nat.cast_zero, zero_mul, sq, sub_zero, dvd_zero,
            and_true]
          have hsum_c : (∑ c : Fin p, if ¬c.val = 0 then (1 : ℚ) else 0) = (p : ℚ) - 1 := by
            have h1 : (∑ c : Fin p, if ¬c.val = 0 then (1 : ℚ) else 0) +
                (∑ c : Fin p, if c.val = 0 then (1 : ℚ) else 0) = (p : ℚ) := by
              rw [← Finset.sum_add_distrib]
              simp_rw [show ∀ c : Fin p,
                (if ¬c.val = 0 then (1 : ℚ) else 0) + (if c.val = 0 then 1 else 0) = 1 from
                fun c ↦ by by_cases hc : c.val = 0 <;> simp [hc]]; simp
            have h3 : (∑ c : Fin p, if c.val = 0 then (1 : ℚ) else 0) = 1 := by
              rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
              · simp
              · intro c _ hne; have : c.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            linarith
          exact hsum_c
        · simp only [hbz, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hndvd : ¬(p : ℤ) ∣ -((b.val : ℤ) ^ 2) := by
            intro hd
            have h1 : p ∣ b.val * b.val := by
              have : (p : ℤ) ∣ (b.val : ℤ) * (b.val : ℤ) := by rw [← sq]; exact dvd_neg.mp hd
              exact_mod_cast this
            have h3 : p ∣ b.val := (hp.dvd_mul.mp h1).elim id id
            exact hbz (Nat.eq_zero_of_dvd_of_lt h3 b.isLt)
          simp [hndvd]
      rw [Finset.sum_congr rfl fun b _ ↦ hb0 b]
      rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
      · simp
      · intro b _ hne; have : b.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hanz : ∀ a : Fin p, a.val ≠ 0 →
        (∑ b : Fin p, ∑ c : Fin p,
          if ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0) ∧
             (p : ℤ) ∣ ((a.val : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2)
          then (1 : ℚ) else 0) = (p : ℚ) := by
      intro a haz
      have hcop : Nat.Coprime a.val p :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ haz (Nat.eq_zero_of_dvd_of_lt h a.isLt)).symm
      have hb1 : ∀ b : Fin p, (∑ c : Fin p,
          if ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0) ∧
             (p : ℤ) ∣ ((a.val : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2)
          then (1 : ℚ) else 0) = 1 := by
        intro b
        have hex : ∃ c0 : Fin p,
            (p : ℤ) ∣ ((a.val : ℤ) * (c0.val : ℤ) - (b.val : ℤ) ^ 2) := by
          have hg := Nat.gcd_eq_gcd_ab a.val p
          rw [hcop.gcd_eq_one] at hg
          let M : ℤ := Nat.gcdA a.val p * (b.val : ℤ) ^ 2
          let x0 : ℤ := M % (p : ℤ)
          have hx0_nn : 0 ≤ x0 := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
          have hx0_lt : x0 < (p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
          refine ⟨⟨x0.toNat, by omega⟩, ?_⟩; rw [Int.toNat_of_nonneg hx0_nn]
          have hmod : (p : ℤ) ∣ (x0 - M) :=
            ⟨-(M / (p : ℤ)), by have h := Int.emod_add_mul_ediv M (p : ℤ); linarith⟩
          have h2 : (a.val : ℤ) * M - (b.val : ℤ) ^ 2 =
              (p : ℤ) * (-(Nat.gcdB a.val p * (b.val : ℤ) ^ 2)) := by
            have : (a.val : ℤ) * Nat.gcdA a.val p - 1 = -(p : ℤ) * Nat.gcdB a.val p := by
              push_cast at hg; linarith
            dsimp only [M]; linear_combination (b.val : ℤ) ^ 2 * this
          rcases hmod with ⟨q, hq⟩
          refine ⟨(a.val : ℤ) * q - Nat.gcdB a.val p * (b.val : ℤ) ^ 2, ?_⟩
          linear_combination (a.val : ℤ) * hq + h2
        rcases hex with ⟨c0, hc0⟩
        rw [Finset.sum_eq_single c0]
        · simp [haz, hc0]
        · intro c _ hne
          have hndvd : ¬(p : ℤ) ∣ ((a.val : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2) := by
            intro hc
            have hdiff : (p : ℤ) ∣ (a.val : ℤ) * ((c.val : ℤ) - (c0.val : ℤ)) := by
              have hsub := dvd_sub hc hc0
              rwa [show (a.val : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2 -
                ((a.val : ℤ) * (c0.val : ℤ) - (b.val : ℤ) ^ 2) =
                (a.val : ℤ) * ((c.val : ℤ) - (c0.val : ℤ)) by ring] at hsub
            have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            have hd2 : (p : ℤ) ∣ ((c.val : ℤ) - (c0.val : ℤ)) := by
              rcases hp_int.dvd_or_dvd hdiff with hpa | hpc
              · exfalso
                have hpa' : p ∣ a.val := by exact_mod_cast hpa
                exact haz (Nat.eq_zero_of_dvd_of_lt hpa' a.isLt)
              · exact hpc
            rcases hd2 with ⟨q, hq⟩
            have hlt1 : (c.val : ℤ) < (p : ℤ) := by exact_mod_cast c.isLt
            have hlt2 : (c0.val : ℤ) < (p : ℤ) := by exact_mod_cast c0.isLt
            have hq0 : q = 0 := by
              by_contra hqne; rcases lt_or_gt_of_ne hqne with hlt | hgt
              · linarith [show (p : ℤ) * q ≤ -(p : ℤ) by nlinarith]
              · linarith [show (p : ℤ) ≤ (p : ℤ) * q by nlinarith]
            subst hq0; exact hne (Fin.ext (by omega))
          simp [hndvd]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hb1]; simp
    have hsplit_a : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        if ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0) ∧
           (p : ℤ) ∣ ((a.val : ℤ) * (c.val : ℤ) - (b.val : ℤ) ^ 2)
        then (1 : ℚ) else 0) =
      (∑ _a : Fin p, (p : ℚ)) - ∑ a : Fin p, if a.val = 0 then (1 : ℚ) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases haz : a.val = 0
      · rw [show (if a.val = 0 then (1 : ℚ) else 0) = 1 by simp [haz], haz]; exact ha0
      · rw [show (if a.val = 0 then (1 : ℚ) else 0) = 0 by simp [haz], sub_zero]; exact hanz a haz
    have h1 : (∑ a : Fin p, if a.val = 0 then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem ⟨0, hp.pos⟩ (Finset.mem_univ _)
        (fun a _ hne ↦ by simp [show a.val ≠ 0 from fun h ↦ hne (Fin.ext h)])]; simp
    rw [hsplit_a, h1]; simp; ring
  rw [hcount, show (-(2 * 1 + 1) : ℤ) = -(3 : ℕ) from rfl,
    show (-1 : ℤ) = -(1 : ℕ) from rfl, show (-2 : ℤ) = -(2 : ℕ) from rfl]
  simp only [zpow_neg, zpow_natCast]; field_simp [hp0]

/-- Explicit Satake image of the secondary Hecke operator $T_1(p^2)$:
$\mathcal{S}(T_1(p^2)) = p^{-1} X_0^2 \bigl(X_1 + X_2 + X_1^2 X_2 + X_1 X_2^2 +
(1 - p^{-2}) X_1 X_2\bigr)$. -/
theorem satakeTransform_T1p2 (p : ℕ) [Fact p.Prime] :
    satakeTransform p (gsp4HeckeT1p2 p) =
      ((p : ℚ) ^ (-1 : ℤ)) • (satakeX0 ℚ ^ 2 *
        (satakeX1 ℚ + satakeX2 ℚ + satakeX1 ℚ ^ 2 * satakeX2 ℚ +
          satakeX1 ℚ * satakeX2 ℚ ^ 2 +
          (1 - (p : ℚ) ^ (-2 : ℤ)) • (satakeX1 ℚ * satakeX2 ℚ))) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v1 : CartanDomCochar := ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  let v0 : CartanDomCochar := ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  rcases satakeInvariant_eq_sum_orbitSum
    (satakeTransform_weyl_invariant p (gsp4HeckeT1p2 p)) with ⟨s, hs⟩
  have hcoeff_dom : ∀ u : CartanDomCochar,
      (satakeTransform p (gsp4HeckeT1p2 p)).coeff u.val =
        if u = v1 then (p : ℚ) ^ (-1 : ℤ)
        else if u = v0 then ((p : ℚ) ^ (-1 : ℤ)) * (1 - (p : ℚ) ^ (-2 : ℤ))
        else 0 := by
    intro u
    rw [satakeTransform_coeff]
    by_cases hu1 : u = v1
    · subst hu1; simp only [↓reduceIte, (gsp4Hecke_generators_eq p).2.2.2.1]
      change satakeCoeff p (gsp4HeckeBasis p v1) v1.val = (p : ℚ) ^ (-1 : ℤ)
      rw [satakeCoeff_dom_leading]; simp [v1]
    · by_cases hu0 : u = v0
      · subst hu0; simp only [hu1, ↓reduceIte]; exact satakeCoeff_T1p2_central p
      · simp only [hu1, hu0, ↓reduceIte]
        by_contra hne
        rw [(gsp4Hecke_generators_eq p).2.2.2.1] at hne
        have hsup := satakeCoeff_dom_support hne
        have hudom := (cartanIsDominant_iff u.val).mp u.isDom
        have : u.val.a = 2 ∧ u.val.b = 1 ∨ u.val.a = 1 ∧ u.val.b = 1 := by
          dsimp only [v1] at *; omega
        rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hu1 (CartanDomCochar.ext (by ext <;> [exact ha; exact hb; exact hsup.1]))
        · exact hu0 (CartanDomCochar.ext (by ext <;> [exact ha; exact hb; exact hsup.1]))
  have horb1 : satakeOrbitSum ℚ v1.val =
      satakeX0 ℚ ^ 2 * (satakeX1 ℚ + satakeX2 ℚ + satakeX1 ℚ ^ 2 * satakeX2 ℚ +
        satakeX1 ℚ * satakeX2 ℚ ^ 2) := by
    have hmul : satakeX0 ℚ ^ 2 * (satakeX1 ℚ + satakeX2 ℚ + satakeX1 ℚ ^ 2 * satakeX2 ℚ +
        satakeX1 ℚ * satakeX2 ℚ ^ 2) =
        satakeMon ℚ ⟨1, 0, 2⟩ + satakeMon ℚ ⟨0, 1, 2⟩ +
        satakeMon ℚ ⟨2, 1, 2⟩ + satakeMon ℚ ⟨1, 2, 2⟩ := by
      have hx := satakeX_identities ℚ
      rw [hx.1, hx.2.1, hx.2.2.1]; ring_nf
      have hsq : ∀ v : CartanCochar, satakeMon ℚ v ^ 2 = satakeMon ℚ (v + v) := fun v ↦ by
        rw [sq, (satakeMon_mul_one ℚ v v).1]
      simp only [hsq ⟨0, 0, 1⟩, hsq ⟨1, 0, 0⟩, hsq ⟨0, 1, 0⟩, (satakeMon_mul_one ℚ _ _).1]
      have e1 : (⟨0, 0, 1⟩ + ⟨0, 0, 1⟩ + ⟨1, 0, 0⟩ : CartanCochar) = ⟨1, 0, 2⟩ := by ext <;> simp
      have e2 : (⟨0, 0, 1⟩ + ⟨0, 0, 1⟩ + ⟨0, 1, 0⟩ : CartanCochar) = ⟨0, 1, 2⟩ := by ext <;> simp
      have e3 : (⟨0, 0, 1⟩ + ⟨0, 0, 1⟩ + (⟨1, 0, 0⟩ + ⟨1, 0, 0⟩) + ⟨0, 1, 0⟩ : CartanCochar) =
          ⟨2, 1, 2⟩ := by ext <;> simp
      have e4 : (⟨1, 0, 2⟩ + (⟨0, 1, 0⟩ + ⟨0, 1, 0⟩) : CartanCochar) =
          ⟨1, 2, 2⟩ := by ext <;> simp
      rw [e1, e2, e3, e4]; ring
    rw [hmul]
    apply AddMonoidAlgebra.ext; ext u
    rw [(satakeOrbitSum_mem_invariant ℚ v1.val).2]
    simp only [AddMonoidAlgebra.coeff_add, (satakeMon_mul_one ℚ _ 0).2.2,
      AddMonoidAlgebra.coeff_single]
    have hiff : (∃ w : CartanWeyl, w • v1.val = u) ↔
        u = ⟨1, 0, 2⟩ ∨ u = ⟨0, 1, 2⟩ ∨ u = ⟨2, 1, 2⟩ ∨ u = ⟨1, 2, 2⟩ := by
      constructor
      · rintro ⟨w, rfl⟩; cases w <;> simp [v1, cartanWeyl_smul_eval]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨.s212, by ext <;> simp [v1, cartanWeyl_smul_eval]⟩
        · exact ⟨.w0, by ext <;> simp [v1, cartanWeyl_smul_eval]⟩
        · exact ⟨.e, by ext <;> simp [v1, cartanWeyl_smul_eval]⟩
        · exact ⟨.s1, by ext <;> simp [v1, cartanWeyl_smul_eval]⟩
    have horb_mem : u = ⟨1, 0, 2⟩ ∨ u = ⟨0, 1, 2⟩ ∨ u = ⟨2, 1, 2⟩ ∨ u = ⟨1, 2, 2⟩ ∨
        (u ≠ ⟨1, 0, 2⟩ ∧ u ≠ ⟨0, 1, 2⟩ ∧ u ≠ ⟨2, 1, 2⟩ ∧ u ≠ ⟨1, 2, 2⟩) := by tauto
    rcases horb_mem with rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
    · simp [hiff]
    · simp [hiff]
    · simp [hiff]
    · simp [hiff]
    · have hno : ¬∃ w : CartanWeyl, w • v1.val = u := by
        rw [hiff]; push Not; exact ⟨h1, h2, h3, h4⟩
      simp [h1.symm, h2.symm, h3.symm, h4.symm, hno]
  have horb0 : satakeOrbitSum ℚ v0.val = satakeX0 ℚ ^ 2 * (satakeX1 ℚ * satakeX2 ℚ) := by
    have hmon : satakeX0 ℚ ^ 2 * (satakeX1 ℚ * satakeX2 ℚ) = satakeMon ℚ ⟨1, 1, 2⟩ := by
      rw [sq, (satakeX_identities ℚ).1, (satakeX_identities ℚ).2.1,
        (satakeX_identities ℚ).2.2.1, (satakeMon_mul_one ℚ _ _).1,
        (satakeMon_mul_one ℚ _ _).1, (satakeMon_mul_one ℚ _ _).1]
      congr 1
    rw [hmon]; apply AddMonoidAlgebra.ext; ext u
    rw [(satakeOrbitSum_mem_invariant ℚ v0.val).2, (satakeMon_mul_one ℚ _ 0).2.2,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hfix : ∀ w : CartanWeyl, w • v0.val = v0.val := fun w ↦ by
      cases w <;> ext <;> simp [v0, cartanWeyl_smul_eval]
    simp only [hfix, exists_const, v0]
  have hcomb : satakeTransform p (gsp4HeckeT1p2 p) =
      ((p : ℚ) ^ (-1 : ℤ)) • satakeOrbitSum ℚ v1.val +
      (((p : ℚ) ^ (-1 : ℤ)) * (1 - (p : ℚ) ^ (-2 : ℤ))) • satakeOrbitSum ℚ v0.val := by
    have hne01 : v0 ≠ v1 := fun h ↦ by
      have := congrArg (fun u : CartanDomCochar ↦ u.val.a) h; simp [v0, v1] at this
    have hmem_s : ∀ u : CartanDomCochar,
        (satakeTransform p (gsp4HeckeT1p2 p)).coeff u.val ≠ 0 → u ∈ s := fun u hu ↦ by
      by_contra hnot
      apply hu; rw [hs, satakeLaurent_coeff_sum]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        (satakeOrbitSum_mem_invariant ℚ x.val).2]
      have hno : ¬∃ w : CartanWeyl, w • x.val = u.val := by
        rintro ⟨w, hw⟩
        have hsp := (Classical.choose_spec (cartan_existsUnique_dominant_conjugate x.val)).2
        have hxeq : x = u := CartanDomCochar.ext
          ((hsp x.val ⟨x.isDom, .e, by ext <;> simp [cartanWeyl_smul_eval]⟩).trans
            (hsp u.val ⟨u.isDom, w, hw⟩).symm)
        exact hnot (hxeq ▸ hx)
      simp [hno]
    have hv1_in : v1 ∈ s := hmem_s v1 (by
      rw [hcoeff_dom v1]; simp only [↓reduceIte]; exact zpow_ne_zero _ hp0)
    have hv0_in : v0 ∈ s := hmem_s v0 (by
      rw [hcoeff_dom v0]; simp only [hne01, ↓reduceIte]
      have hne_fac : (1 : ℚ) - (p : ℚ) ^ (-2 : ℤ) ≠ 0 := by
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        have hsq : (p : ℚ) ^ (-2 : ℤ) = ((p : ℚ) ^ 2)⁻¹ := by
          rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
        rw [hsq, sub_ne_zero]; exact ne_of_gt (inv_lt_one_of_one_lt₀ (by nlinarith))
      exact mul_ne_zero (zpow_ne_zero _ hp0) hne_fac)
    rw [hs, ← Finset.sum_subset (s₁ := {v1, v0}) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)]
    · rw [Finset.sum_pair hne01.symm, hcoeff_dom v1, hcoeff_dom v0]; simp [hne01]
    · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hcoeff_dom x]; simp [hx.1, hx.2]
  rw [hcomb, horb1, horb0]
  conv_rhs => rw [mul_add, mul_smul_comm, smul_add, smul_smul]

/-- Quadratic Hecke relation in $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$:
$T(p)^2 = T_0(p^2) + (p + 1) T_1(p^2) + (p + 1)(p^2 + 1) R_p$. -/
theorem gsp4Hecke_Tp_sq (p : ℕ) [Fact p.Prime] :
    gsp4HeckeTp p ^ 2 =
      gsp4HeckeT0p2 p + ((p : ℚ) + 1) • gsp4HeckeT1p2 p +
        (((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1)) • gsp4HeckeRp p := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let v0 : CartanDomCochar := ⟨⟨2, 2, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  let v1 : CartanDomCochar := ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  let v2 : CartanDomCochar := ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  let vTp : CartanDomCochar := ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  have hTp_iff : ∀ g : CartanGSp4 ℚ_[p],
      cartanDomInvariant p g = vTp ↔
        ‖(g.sim : ℚ_[p])‖ = (p : ℝ)⁻¹ ∧ ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1 := by
    intro g
    constructor
    · intro hinv
      rcases ((cartanDomInvariant_laws p g).2.1 vTp).mp hinv with ⟨k1, hk1, k2, hk2, hgeq⟩
      have hk1' := (cartanCompactSubgroup_mem_iff k1).mp hk1
      have hk2' := (cartanCompactSubgroup_mem_iff k2).mp hk2
      refine ⟨?_, ?_⟩
      · rw [hgeq]
        have hnp1 : ‖((cartanPrimeUnit p ^ vTp.val.c : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
          rw [cartan_norm_primeUnit_zpow]; simp [vTp]
        simp only [cartanGSp4_mul_sim, cartanCocharMat_sim, Units.val_mul, norm_mul, hk1'.1,
          hk2'.1, mul_one, one_mul, hnp1]
      · rw [hgeq]
        have hle := cartan_entry_norm_mul_compact hk1 hk2
          (zpow_nonneg (zero_le_one.trans hp1.le) _) (cartanCocharMat_entry_norm_le vTp.isDom)
        have h0 : (p : ℝ) ^ (vTp.val.a - vTp.val.c) = 1 := by simp [vTp]
        simpa [h0] using hle
    · rintro ⟨hsim, hentry⟩
      let v := cartanDomInvariant p g
      rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
      have htv : cartanCocharMat p v.val = k1⁻¹ * g * k2⁻¹ := by
        change g = k1 * cartanCocharMat p v.val * k2 at hgeq; rw [hgeq]; group
      have hk1i :=
        (cartanCompactSubgroup_mem_iff k1⁻¹).mp ((cartanCompactSubgroup p).inv_mem hk1)
      have hk2i :=
        (cartanCompactSubgroup_mem_iff k2⁻¹).mp ((cartanCompactSubgroup p).inv_mem hk2)
      have hvc : v.val.c = 1 := by
        have hs : ‖((cartanCocharMat p v.val).sim : ℚ_[p])‖ =
            ‖((k1⁻¹ * g * k2⁻¹).sim : ℚ_[p])‖ := by rw [htv]
        simp only [cartanGSp4_mul_sim, cartanCocharMat_sim, Units.val_mul, norm_mul, hk1i.1,
          hk2i.1, mul_one, one_mul, hsim, cartan_norm_primeUnit_zpow] at hs
        rw [← zpow_neg_one] at hs
        have := (zpow_right_strictMono₀ hp1).injective hs; omega
      have hva : v.val.a ≤ 1 := by
        have h := cartan_entry_norm_mul_compact ((cartanCompactSubgroup p).inv_mem hk1)
          ((cartanCompactSubgroup p).inv_mem hk2) zero_le_one hentry 2 2
        rw [← htv, cartanCocharMat_mat_apply] at h
        simp only [cartanVec4_eval, ↓reduceIte, cartan_norm_primeUnit_zpow, neg_sub] at h
        rw [← zpow_zero (p : ℝ)] at h
        have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
      have hvdom := (cartanIsDominant_iff v.val).mp v.isDom
      change v = vTp
      exact CartanDomCochar.ext (by ext <;> dsimp only [vTp] <;> omega)
  have hsupp_sq : ∀ v : CartanDomCochar,
      (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v.val) ≠ 0 →
        v = v0 ∨ v = v1 ∨ v = v2 := by
    intro v hne
    rw [sq, (gsp4Hecke_algebra_apply _ _ 0 _).2.2.2.2.2.2] at hne
    have hex : ∃ q : GSp4LeftCoset p, gsp4ConvTerm (gsp4HeckeTp p) (gsp4HeckeTp p)
        (cartanCocharMat p v.val) q ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by simp [hall])
    rcases hex with ⟨q, hq⟩
    induction q using Quotient.inductionOn' with
    | h x =>
      rw [(gsp4ConvTerm_spec _ _ _ x).1, (gsp4Hecke_generators_eq p).2.2.1,
        gsp4HeckeBasis_apply, gsp4HeckeBasis_apply] at hq
      have hx1 : cartanDomInvariant p x = vTp := by by_contra h; exact hq (by simp [vTp, h])
      have hx2 : cartanDomInvariant p (x⁻¹ * cartanCocharMat p v.val) = vTp := by
        by_contra h; exact hq (by simp [vTp, h])
      have h1 := (hTp_iff x).mp hx1
      have h2 := (hTp_iff (x⁻¹ * cartanCocharMat p v.val)).mp hx2
      have hprod : cartanCocharMat p v.val = x * (x⁻¹ * cartanCocharMat p v.val) := by group
      have hvc : v.val.c = 2 := by
        have hs : ‖((cartanCocharMat p v.val).sim : ℚ_[p])‖ =
            ‖((x * (x⁻¹ * cartanCocharMat p v.val)).sim : ℚ_[p])‖ := by rw [← hprod]
        rw [cartanGSp4_mul_sim, Units.val_mul, norm_mul, h1.1, h2.1, cartanCocharMat_sim,
          cartan_norm_primeUnit_zpow, ← zpow_neg_one, ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at hs
        have := (zpow_right_strictMono₀ hp1).injective hs; omega
      have hva : v.val.a ≤ 2 := by
        have h := cartan_padic_sum_fin4_le (B := 1) (fun k : Fin 4 ↦ x.mat 2 k *
            (x⁻¹ * cartanCocharMat p v.val).mat k 2) (fun k ↦ by
          rw [norm_mul]
          exact le_trans (mul_le_mul (h1.2 2 k) (h2.2 k 2) (norm_nonneg _) zero_le_one)
            (by norm_num))
        have he22 : (cartanCocharMat p v.val).mat 2 2 =
            ∑ k : Fin 4, x.mat 2 k * (x⁻¹ * cartanCocharMat p v.val).mat k 2 := by
          conv_lhs => rw [hprod]
          rfl
        rw [← he22, cartanCocharMat_mat_apply] at h
        simp only [cartanVec4_eval, ↓reduceIte, cartan_norm_primeUnit_zpow, neg_sub] at h
        rw [← zpow_zero (p : ℝ)] at h
        have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
      have hvdom := (cartanIsDominant_iff v.val).mp v.isDom
      have hcases : (v.val.a = 2 ∧ v.val.b = 2) ∨ (v.val.a = 2 ∧ v.val.b = 1) ∨
          (v.val.a = 1 ∧ v.val.b = 1) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (CartanDomCochar.ext (by ext <;> [exact ha; exact hb; exact hvc]))
      · exact Or.inr (Or.inl (CartanDomCochar.ext (by ext <;> [exact ha; exact hb; exact hvc])))
      · exact Or.inr (Or.inr (CartanDomCochar.ext (by ext <;> [exact ha; exact hb; exact hvc])))
  have hdec : gsp4HeckeTp p ^ 2 =
      (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v0.val) • gsp4HeckeT0p2 p +
      (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v1.val) • gsp4HeckeT1p2 p +
      (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v2.val) • gsp4HeckeRp p := by
    ext g
    have hbi : (gsp4HeckeTp p ^ 2).toFun g =
        (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p (cartanDomInvariant p g).val) := by
      rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
      conv_lhs => rw [hgeq]
      exact (gsp4HeckeTp p ^ 2).biInv k1 hk1 k2 hk2 _
    have hadd_g : ∀ f1 f2 : GSp4Hecke p, (f1 + f2).toFun g = f1.toFun g + f2.toFun g :=
      fun f1 f2 ↦ (gsp4Hecke_algebra_apply f1 f2 0 g).2.2.2.1
    have hsmul_g : ∀ (r : ℚ) (f1 : GSp4Hecke p), (r • f1).toFun g = r * f1.toFun g :=
      fun r f1 ↦ (gsp4Hecke_algebra_apply f1 0 r g).2.2.2.2.2.1
    rw [hbi]
    simp only [hadd_g, hsmul_g, (gsp4Hecke_generators_eq p).1, (gsp4Hecke_generators_eq p).2.2.2.1,
      (gsp4Hecke_generators_eq p).2.2.2.2, gsp4HeckeBasis_apply]
    by_cases hzero :
        (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p (cartanDomInvariant p g).val) = 0
    · rw [hzero]
      by_cases hg0 : cartanDomInvariant p g = v0
      · rw [hg0] at hzero ⊢; simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff, hzero]
      · by_cases hg1 : cartanDomInvariant p g = v1
        · rw [hg1] at hzero ⊢
          simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff, hzero]
        · by_cases hg2 : cartanDomInvariant p g = v2
          · rw [hg2] at hzero ⊢
            simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff, hzero]
          · simp [show cartanDomInvariant p g ≠ ⟨⟨2, 2, 2⟩,
                (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ from hg0,
              show cartanDomInvariant p g ≠ ⟨⟨2, 1, 2⟩,
                (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ from hg1,
              show cartanDomInvariant p g ≠ ⟨⟨1, 1, 2⟩,
                (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ from hg2]
    · rcases hsupp_sq (cartanDomInvariant p g) hzero with hg0 | hg1 | hg2
      · rw [hg0]; simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff]
      · rw [hg1]; simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff]
      · rw [hg2]; simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff]
  have hc0 : (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v0.val) = 1 := by
    have hsat := congrArg (fun f : GSp4Hecke p ↦ (satakeTransform p f).coeff v0.val) hdec
    rw [map_pow, satakeTransform_Tp, map_add, map_add, map_smul, map_smul, map_smul,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, satakeTransform_coeff, satakeTransform_coeff, satakeTransform_coeff,
      (gsp4Hecke_generators_eq p).2.2.2.2] at hsat
    have h0_lead : satakeCoeff p (gsp4HeckeBasis p v0) v0.val = 1 := by
      rw [satakeCoeff_dom_leading]; simp [v0]
    have h1_0 : satakeCoeff p (gsp4HeckeT1p2 p) v0.val = 0 := by
      by_contra hne; rw [(gsp4Hecke_generators_eq p).2.2.2.1] at hne
      have hsup := satakeCoeff_dom_support hne; dsimp only [v0] at hsup; omega
    have h2_0 : satakeCoeff p (gsp4HeckeRp p) v0.val = 0 := by
      by_contra hne; rw [(gsp4Hecke_generators_eq p).1] at hne
      have hsup := satakeCoeff_dom_support hne; dsimp only [v0] at hsup; omega
    have hLHS :
        ((satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ)) ^ 2).coeff v0.val = 1 := by
      let us : Fin 4 → CartanCochar := ![⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩]
      have htp1 : satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ) =
          ∑ i : Fin 4, satakeMon ℚ (us i) := by
        have hx := satakeX_identities ℚ
        rw [Fin.sum_univ_four, hx.1, hx.2.1, hx.2.2.1]
        dsimp only [us]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring_nf; repeat rw [(satakeMon_mul_one ℚ _ _).1]
        rw [show (⟨0, 0, 1⟩ + ⟨1, 0, 0⟩ : CartanCochar) = ⟨1, 0, 1⟩ by ext <;> simp,
          show (⟨0, 0, 1⟩ + ⟨0, 1, 0⟩ : CartanCochar) = ⟨0, 1, 1⟩ by ext <;> simp,
          show (⟨1, 0, 1⟩ + ⟨0, 1, 0⟩ : CartanCochar) = ⟨1, 1, 1⟩ by ext <;> simp]; ring
      rw [htp1, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, (satakeMon_mul_one ℚ _ _).1, satakeLaurent_coeff_sum,
        (satakeMon_mul_one ℚ _ 0).2.2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four, us, v0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, CartanCochar.ext_iff, cartanCochar_add_a,
        cartanCochar_add_b, cartanCochar_add_c]; norm_num
    rw [hLHS, h1_0, h2_0, show satakeCoeff p (gsp4HeckeBasis p
      ⟨⟨2, 2, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩) v0.val = 1 from h0_lead]
      at hsat
    linarith
  have hc2 : (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v2.val) =
      ((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1) := by
    rw [sq, (gsp4Hecke_algebra_apply _ _ 0 _).2.2.2.2.2.2]
    have hterm : ∀ q : GSp4LeftCoset p,
        gsp4ConvTerm (gsp4HeckeTp p) (gsp4HeckeTp p) (cartanCocharMat p v2.val) q =
          gsp4HeckeCoset (gsp4HeckeTp p) q := fun q ↦ by
      induction q using Quotient.inductionOn' with
      | h x =>
        rw [(gsp4ConvTerm_spec _ _ _ x).1, (gsp4HeckeCoset_spec _ x).1,
          (gsp4Hecke_generators_eq p).2.2.1, gsp4HeckeBasis_apply, gsp4HeckeBasis_apply]
        by_cases hx : cartanDomInvariant p x = vTp
        · have hx_lit : cartanDomInvariant p x =
              ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ := hx
          simp only [hx_lit, ↓reduceIte, one_mul]
          have hx' : cartanDomInvariant p (x⁻¹ * cartanCocharMat p v2.val) = vTp := by
            rcases ((cartanDomInvariant_laws p x).2.1 vTp).mp hx with ⟨k1, hk1, k2, hk2, hxeq⟩
            rw [(cartanDomInvariant_laws p _).2.1 vTp]
            have hcomm : cartanCocharMat p v2.val * k1⁻¹ =
                k1⁻¹ * cartanCocharMat p v2.val := by
              ext1
              · ext i j
                simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                  cartanCocharMat_mat_apply, v2]
                fin_cases i <;> fin_cases j <;>
                  (simp [cartanVec4_eval, show (2 : ℤ) - 1 = 1 by norm_num]; ring)
              · simp [cartanGSp4_mul_sim, mul_comm]
            have hw0 : cartanWeylMat ℚ_[p] .w0 *
                (cartanCocharMat p (-vTp.val) * cartanCocharMat p v2.val) *
                (cartanWeylMat ℚ_[p] .w0)⁻¹ = cartanCocharMat p vTp.val := by
              rw [← (cartanCocharMat_hom p _ _).2.1, cartanWeylMat_conj_cochar]; rfl
            refine ⟨k2⁻¹ * (cartanWeylMat ℚ_[p] .w0)⁻¹,
              (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hk2)
                ((cartanCompactSubgroup p).inv_mem (cartanWeylMat_mem_compact .w0)),
              cartanWeylMat ℚ_[p] .w0 * k1⁻¹,
              (cartanCompactSubgroup p).mul_mem (cartanWeylMat_mem_compact .w0)
                ((cartanCompactSubgroup p).inv_mem hk1), ?_⟩
            rw [hxeq, mul_inv_rev, mul_inv_rev, ← (cartanCocharMat_hom p vTp.val 0).2.2.1,
              mul_assoc, mul_assoc, ← hcomm, ← mul_assoc (cartanCocharMat p (-vTp.val))]
            calc k2⁻¹ * (cartanCocharMat p (-vTp.val) * cartanCocharMat p v2.val * k1⁻¹)
                = (k2⁻¹ * (cartanWeylMat ℚ_[p] .w0)⁻¹) *
                  (cartanWeylMat ℚ_[p] .w0 *
                    (cartanCocharMat p (-vTp.val) * cartanCocharMat p v2.val) *
                    (cartanWeylMat ℚ_[p] .w0)⁻¹) *
                  (cartanWeylMat ℚ_[p] .w0 * k1⁻¹) := by group
              _ = _ := by rw [hw0]
          have hx'_lit : cartanDomInvariant p (x⁻¹ * cartanCocharMat p v2.val) =
              ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ := hx'
          simp [hx'_lit]
        · have hx_lit : cartanDomInvariant p x ≠
              ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ := hx
          simp [hx_lit]
    simp_rw [hterm]
    rw [← satakeTransform_eval_vol, satakeTransform_Tp, map_mul, map_mul, map_add, map_add,
      map_one, (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
      (satakeEval_generators _ _ _ 0).2.2.2.1]
    simp only [Units.val_one, Units.val_pow_eq_pow_val, satakeUnitP_val]; ring
  have hc1 : (gsp4HeckeTp p ^ 2).toFun (cartanCocharMat p v1.val) = (p : ℚ) + 1 := by
    classical
    rw [sq, (gsp4Hecke_algebra_apply _ _ 0 _).2.2.2.2.2.2]
    let img : Fin (p ^ 1) → GSp4LeftCoset p := fun m ↦
      ((cartanCocharMat p ⟨1, 1, 1⟩ * cartanUnipMat 0 0 0 (satakePadicRep p 1 m) :
        CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
    let hits : Finset (GSp4LeftCoset p) :=
      insert ((cartanCocharMat p ⟨1, 0, 1⟩ : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
        (Finset.univ.image img)
    have hsupp : Function.support (gsp4ConvTerm (gsp4HeckeTp p) (gsp4HeckeTp p)
        (cartanCocharMat p v1.val)) ⊆ (hits : Set _) := by
      intro q hq
      induction q using Quotient.inductionOn' with
      | h g =>
        rw [Function.mem_support, (gsp4ConvTerm_spec _ _ _ g).1, (gsp4Hecke_generators_eq p).2.2.1,
          gsp4HeckeBasis_apply, gsp4HeckeBasis_apply] at hq
        have hg1 : cartanDomInvariant p g = vTp := by by_contra h; exact hq (by simp [vTp, h])
        have hg2 : cartanDomInvariant p (g⁻¹ * cartanCocharMat p v1.val) = vTp := by
          by_contra h; exact hq (by simp [vTp, h])
        rcases cartan_iwasawa_decomp g with ⟨w, x, s1, s2, s3, k, hk, hgeq⟩
        have htu1 :
            cartanDomInvariant p (cartanCocharMat p w * cartanUnipMat x s1 s2 s3) = vTp := by
          have h := (cartanDomInvariant_laws p
            (cartanCocharMat p w * cartanUnipMat x s1 s2 s3)).2.2.1
            1 (cartanCompactSubgroup p).one_mem k hk
          rw [one_mul, ← hgeq, hg1] at h; exact h.symm
        have htu2 : cartanDomInvariant p
            ((cartanCocharMat p w * cartanUnipMat x s1 s2 s3)⁻¹ *
              cartanCocharMat p v1.val) = vTp := by
          have h := (cartanDomInvariant_laws p
            ((cartanCocharMat p w * cartanUnipMat x s1 s2 s3)⁻¹ *
              cartanCocharMat p v1.val)).2.2.1
            k⁻¹ ((cartanCompactSubgroup p).inv_mem hk) 1 (cartanCompactSubgroup p).one_mem
          have hEq : k⁻¹ * ((cartanCocharMat p w * cartanUnipMat x s1 s2 s3)⁻¹ *
              cartanCocharMat p v1.val) * 1 = g⁻¹ * cartanCocharMat p v1.val := by
            rw [hgeq]; group
          rw [hEq, hg2] at h; exact h.symm
        have hb := cartan_doubleCoset_iwasawa_bounds htu1
        have hm1 := ((hTp_iff _).mp htu1).2
        have hm2 := ((hTp_iff _).mp htu2).2
        have hwa1 : w.a = 1 := by
          have h22 := hm2 2 2
          rw [mul_inv_rev, ← (cartanCocharMat_hom p w 0).2.2.1,
            (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2] at h22
          simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
            cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
            ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, one_mul,
            v1, cartanCochar_neg_a, cartanCochar_neg_c, norm_mul, cartan_norm_primeUnit_zpow,
            ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h22
          rw [← zpow_zero (p : ℝ)] at h22
          have := (zpow_le_zpow_iff_right₀ hp1).mp h22; dsimp only [vTp] at hb; omega
        have hwb_cases : w.b = 0 ∨ w.b = 1 := by dsimp only [vTp] at hb; omega
        have hwc : w.c = 1 := hb.1
        have hpe1 : ∀ z : ℚ_[p], ‖(cartanPrimeUnit p : ℚ_[p]) * z‖ ≤ 1 →
            ‖z‖ ≤ (p : ℝ) ^ 1 := fun z hz ↦ by
          have hnp : ‖(cartanPrimeUnit p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
            simpa using cartan_norm_primeUnit_zpow p 1
          rw [norm_mul, hnp] at hz
          have := mul_le_mul_of_nonneg_left hz (zero_lt_one.trans hp1).le
          rwa [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hp1).ne', one_mul, mul_one,
            ← pow_one (p : ℝ)] at this
        rcases hwb_cases with hwb0 | hwb1
        · have hw_eq : w = ⟨1, 0, 1⟩ := by ext <;> assumption
          subst hw_eq
          have hprod_t : (cartanCocharMat p ⟨1, 0, 1⟩)⁻¹ * cartanCocharMat p v1.val =
              cartanCocharMat p ⟨1, 1, 1⟩ := by
            rw [← (cartanCocharMat_hom p ⟨1, 0, 1⟩ 0).2.2.1,
              ← (cartanCocharMat_hom p _ _).2.1]; rfl
          have hs2_le : ‖s2‖ ≤ 1 := by
            simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval,
              Matrix.mul_apply, Fin.sum_univ_four] using hm1 1 2
          have hs3_le : ‖s3‖ ≤ 1 := by
            simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval,
              Matrix.mul_apply, Fin.sum_univ_four] using hm1 1 3
          have hx_le : ‖x‖ ≤ 1 := by
            have h32 := hm2 3 2
            rw [mul_inv_rev, mul_assoc, hprod_t,
              (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2] at h32
            simpa [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply,
              cartanVec4_eval] using h32
          have hs1_le : ‖s1‖ ≤ 1 := by
            have h02 := hm2 0 2
            rw [mul_inv_rev, mul_assoc, hprod_t,
              (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2] at h02
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one,
              sub_self, zpow_zero, Units.val_one] at h02
            have hsimp : -(s1 + 2 * x * s2 + x ^ 2 * s3) + -x * -(s2 + x * s3) =
                -(s1 + x * s2) := by ring
            rw [hsimp, norm_neg] at h02
            rw [show s1 = (s1 + x * s2) + -(x * s2) by ring]
            refine (Padic.nonarchimedean _ _).trans (max_le h02 ?_)
            rw [norm_neg, norm_mul]
            exact le_trans (mul_le_mul hx_le hs2_le (norm_nonneg _) zero_le_one) (by norm_num)
          have hu_mem : cartanUnipMat x s1 s2 s3 ∈ cartanCompactSubgroup p :=
            (cartanUnipMat_mem_compact_iff x s1 s2 s3).mpr ⟨hx_le, hs1_le, hs2_le, hs3_le⟩
          have hqeq : Quotient.mk'' g =
              ((cartanCocharMat p ⟨1, 0, 1⟩ : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) := by
            symm
            exact QuotientGroup.eq.mpr (by
              have hrel : (cartanCocharMat p ⟨1, 0, 1⟩)⁻¹ * g =
                  cartanUnipMat x s1 s2 s3 * k := by rw [hgeq]; group
              rw [hrel]; exact (cartanCompactSubgroup p).mul_mem hu_mem hk)
          exact Finset.mem_coe.mpr (by rw [hqeq]; exact Finset.mem_insert_self _ _)
        · have hw_eq : w = ⟨1, 1, 1⟩ := by ext <;> assumption
          subst hw_eq
          have hprod_t : (cartanCocharMat p ⟨1, 1, 1⟩)⁻¹ * cartanCocharMat p v1.val =
              cartanCocharMat p ⟨1, 0, 1⟩ := by
            rw [← (cartanCocharMat_hom p ⟨1, 1, 1⟩ 0).2.2.1,
              ← (cartanCocharMat_hom p _ _).2.1]; rfl
          have hx_le : ‖x‖ ≤ 1 := by
            simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval,
              Matrix.mul_apply, Fin.sum_univ_four, norm_neg] using hm1 3 2
          have hs3_le : ‖s3‖ ≤ (p : ℝ) ^ 1 := hpe1 s3 (by
            simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval,
              Matrix.mul_apply, Fin.sum_univ_four] using hm1 1 3)
          rcases ((satakePadicRep_existsUnique 1).2.2 s3 hs3_le).exists with ⟨m, hm⟩
          let r := satakePadicRep p 1 m
          have h2_le : ‖s2 + x * s3‖ ≤ 1 := by
            have h12 := hm2 1 2
            rw [mul_inv_rev, mul_assoc, hprod_t,
              (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2] at h12
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one,
              sub_self, zpow_zero, Units.val_one] at h12
            rwa [show -(s2 + x * s3) = -(s2 + x * s3) from rfl, norm_neg] at h12
          have h1_le : ‖s1 + x * s2‖ ≤ 1 := by
            have h02 := hm2 0 2
            rw [mul_inv_rev, mul_assoc, hprod_t,
              (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2] at h02
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one,
              sub_self, zpow_zero, Units.val_one] at h02
            have hsimp : -(s1 + 2 * x * s2 + x ^ 2 * s3) + -x * -(s2 + x * s3) =
                -(s1 + x * s2) := by ring
            rwa [hsimp, norm_neg] at h02
          have hs2r_le : ‖s2 + x * r‖ ≤ 1 := by
            rw [show s2 + x * r = (s2 + x * s3) + -(x * (s3 - r)) by ring]
            refine (Padic.nonarchimedean _ _).trans (max_le h2_le ?_)
            rw [norm_neg, norm_mul]
            exact le_trans (mul_le_mul hx_le hm (norm_nonneg _) zero_le_one) (by norm_num)
          have hs1r_le : ‖s1 - x ^ 2 * r‖ ≤ 1 := by
            rw [show s1 - x ^ 2 * r = (s1 + x * s2) + -(x * (s2 + x * r)) by ring]
            refine (Padic.nonarchimedean _ _).trans (max_le h1_le ?_)
            rw [norm_neg, norm_mul]
            exact le_trans (mul_le_mul hx_le hs2r_le (norm_nonneg _) zero_le_one) (by norm_num)
          have hu0_mem : (cartanUnipMat 0 0 0 r)⁻¹ * cartanUnipMat x s1 s2 s3 ∈
              cartanCompactSubgroup p := by
            rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 r 0 0 0 0).2.2]
            simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
            rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 (-r) x s1 s2 s3).2.1,
              cartanUnipMat_mem_compact_iff]
            refine ⟨by simpa using hx_le, ?_, ?_, ?_⟩
            · convert hs1r_le using 2; ring
            · convert hs2r_le using 2; ring
            · convert hm using 2; ring
          refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, QuotientGroup.eq.mpr ?_⟩))
          rw [show (cartanCocharMat p ⟨1, 1, 1⟩ * cartanUnipMat 0 0 0 r)⁻¹ * g =
            ((cartanUnipMat 0 0 0 r)⁻¹ * cartanUnipMat x s1 s2 s3) * k by rw [hgeq]; group]
          exact (cartanCompactSubgroup p).mul_mem hu0_mem hk
    have hval1 : ∀ q ∈ hits,
        gsp4ConvTerm (gsp4HeckeTp p) (gsp4HeckeTp p) (cartanCocharMat p v1.val) q = 1 := by
      intro q hq
      have hnorm_p1 : ‖(cartanPrimeUnit p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
        simpa using cartan_norm_primeUnit_zpow p 1
      have hpinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
      rcases Finset.mem_insert.mp hq with rfl | him
      · rw [(gsp4ConvTerm_spec _ _ _ _).1, (gsp4Hecke_generators_eq p).2.2.1,
          gsp4HeckeBasis_apply, gsp4HeckeBasis_apply]
        have h1 : cartanDomInvariant p (cartanCocharMat p ⟨1, 0, 1⟩) = vTp := by
          rw [hTp_iff]; refine ⟨by simp [cartanCocharMat_sim, hnorm_p1], fun i j ↦ ?_⟩
          simp only [cartanCocharMat_mat_apply]
          fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval, hnorm_p1, hpinv_le]
        have h2 : cartanDomInvariant p
            ((cartanCocharMat p ⟨1, 0, 1⟩)⁻¹ * cartanCocharMat p v1.val) = vTp := by
          have hprod : (cartanCocharMat p ⟨1, 0, 1⟩)⁻¹ * cartanCocharMat p v1.val =
              cartanCocharMat p vTp.val := by
            rw [← (cartanCocharMat_hom p ⟨1, 0, 1⟩ 0).2.2.1, ← (cartanCocharMat_hom p _ _).2.1]
            rfl
          rw [hprod, (cartanDomInvariant_laws p 1).2.2.2.1 vTp]
        dsimp only [vTp] at h1 h2; simp [h1, h2]
      · rcases Finset.mem_image.mp him with ⟨m, _, rfl⟩
        dsimp only [img]
        rw [(gsp4ConvTerm_spec _ _ _ _).1, (gsp4Hecke_generators_eq p).2.2.1,
          gsp4HeckeBasis_apply, gsp4HeckeBasis_apply]
        let r := satakePadicRep p 1 m
        have hr_le : ‖r‖ ≤ (p : ℝ) ^ 1 := (satakePadicRep_existsUnique 1).1 m
        have hpr_le : (p : ℝ)⁻¹ * ‖r‖ ≤ 1 := by
          calc (p : ℝ)⁻¹ * ‖r‖ ≤ (p : ℝ)⁻¹ * (p : ℝ) ^ 1 :=
                mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr (zero_le_one.trans hp1.le))
            _ = 1 := by rw [pow_one, inv_mul_cancel₀ (zero_lt_one.trans hp1).ne']
        have h1 : cartanDomInvariant p
            (cartanCocharMat p ⟨1, 1, 1⟩ * cartanUnipMat 0 0 0 r) = vTp := by
          rw [hTp_iff]
          refine ⟨by simp [cartanGSp4_mul_sim, cartanCocharMat_sim, cartanUnipMat_sim, hnorm_p1],
            fun i j ↦ ?_⟩
          simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
            cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply]
          fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval, hnorm_p1, hpinv_le, hpr_le]
        have h2 : cartanDomInvariant p
            ((cartanCocharMat p ⟨1, 1, 1⟩ * cartanUnipMat 0 0 0 r)⁻¹ *
              cartanCocharMat p v1.val) = vTp := by
          have hprod : (cartanCocharMat p ⟨1, 1, 1⟩ * cartanUnipMat 0 0 0 r)⁻¹ *
              cartanCocharMat p v1.val =
              cartanUnipMat 0 0 0 (-r) * cartanCocharMat p ⟨1, 0, 1⟩ := by
            rw [mul_inv_rev, mul_assoc, ← (cartanCocharMat_hom p ⟨1, 1, 1⟩ 0).2.2.1,
              ← (cartanCocharMat_hom p _ _).2.1,
              (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 r 0 0 0 0).2.2]
            congr 1
            · congr 1 <;> ring
          rw [hprod, hTp_iff]
          refine ⟨by simp [cartanGSp4_mul_sim, cartanCocharMat_sim, cartanUnipMat_sim, hnorm_p1],
            fun i j ↦ ?_⟩
          simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
            cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply]
          fin_cases i <;> fin_cases j <;>
            simp [cartanVec4_eval, hnorm_p1, hpinv_le, mul_comm ‖r‖, hpr_le]
        dsimp only [vTp, r] at h1 h2; rw [h1, h2]; simp
    have hnotmem : ((cartanCocharMat p ⟨1, 0, 1⟩ : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) ∉
        Finset.univ.image img := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨m, _, heq⟩
      have hiw := congrArg (cartanIwasawaCochar p) heq
      have h1 : cartanIwasawaCochar p (img m) = ⟨1, 1, 1⟩ :=
        (cartanIwasawaCochar_laws p ⟨1, 1, 1⟩ 0 0 0 (satakePadicRep p 1 m) 1).2.1
      have h2 : cartanIwasawaCochar p
          ((cartanCocharMat p ⟨1, 0, 1⟩ : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) =
            ⟨1, 0, 1⟩ := by
        simpa [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1] using
          (cartanIwasawaCochar_laws p ⟨1, 0, 1⟩ 0 0 0 0 1).2.1
      rw [h1, h2] at hiw
      have := congrArg CartanCochar.b hiw; simp at this
    have himg_inj : Function.Injective img := by
      intro m1 m2 heq
      have hmem := QuotientGroup.eq.mp heq
      have hrel : (cartanCocharMat p ⟨1, 1, 1⟩ *
            cartanUnipMat 0 0 0 (satakePadicRep p 1 m1))⁻¹ *
          (cartanCocharMat p ⟨1, 1, 1⟩ * cartanUnipMat 0 0 0 (satakePadicRep p 1 m2)) =
          cartanUnipMat 0 0 0 (satakePadicRep p 1 m2 - satakePadicRep p 1 m1) := by
        have h1 : (cartanUnipMat 0 0 0 (satakePadicRep p 1 m1))⁻¹ *
            cartanUnipMat 0 0 0 (satakePadicRep p 1 m2) =
            cartanUnipMat 0 0 0 (satakePadicRep p 1 m2 - satakePadicRep p 1 m1) := by
          rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 _ 0 0 0 0).2.2]
          simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
          rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 _ 0 0 0 _).2.1]
          congr 1 <;> ring
        rw [← h1]; group
      rw [hrel, cartanUnipMat_mem_compact_iff] at hmem
      exact ((satakePadicRep_existsUnique 1).2.1 m1 m2).mp (by
        rw [show satakePadicRep p 1 m1 - satakePadicRep p 1 m2 =
          -(satakePadicRep p 1 m2 - satakePadicRep p 1 m1) by ring, norm_neg]
        exact hmem.2.2.2)
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_congr rfl hval1, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ himg_inj, Finset.card_univ, Fintype.card_fin, pow_one]
    push_cast; ring
  rw [hdec, hc0, one_smul, hc1, hc2]

/-- Explicit Satake image of $T_0(p^2)$ deduced from `gsp4Hecke_Tp_sq`. -/
theorem satakeTransform_T0p2 (p : ℕ) [Fact p.Prime] :
    satakeTransform p (gsp4HeckeT0p2 p) =
      (satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ)) ^ 2 -
      ((p : ℚ) + 1) • satakeTransform p (gsp4HeckeT1p2 p) -
      (((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1)) • satakeTransform p (gsp4HeckeRp p) := by
  have h := congrArg (satakeTransform p) (gsp4Hecke_Tp_sq p)
  rw [map_pow, satakeTransform_Tp, map_add, map_add, map_smul, map_smul] at h
  linear_combination -h

end SecondaryGenerators

/-! ### 2. Degree-$4$ Spinor and Degree-$5$ Standard Hecke Polynomials -/

section HeckePolynomials

/-- Degree-$4$ spinor Hecke polynomial $Q_p^{\mathrm{spin}}(X) \in \mathcal{H}(\mathrm{GSp}_4,
K_p)[X]$:
$Q_p^{\mathrm{spin}}(X) = 1 - T(p) X + \bigl(p T_1(p^2) + (p^3 + p) R_p\bigr) X^2
- p^3 R_p T(p) X^3 + p^6 R_p^2 X^4$. -/
noncomputable def gsp4SpinorPoly (p : ℕ) [Fact p.Prime] : Polynomial (GSp4Hecke p) :=
  1 - C (gsp4HeckeTp p) * X +
    C ((p : ℚ) • gsp4HeckeT1p2 p + ((p : ℚ) ^ 3 + (p : ℚ)) • gsp4HeckeRp p) * X ^ 2 -
    C (((p : ℚ) ^ 3) • (gsp4HeckeRp p * gsp4HeckeTp p)) * X ^ 3 +
    C (((p : ℚ) ^ 6) • gsp4HeckeRp p ^ 2) * X ^ 4

/-- Explicit formula for `gsp4SpinorPoly`. -/
theorem gsp4SpinorPoly_eq (p : ℕ) [Fact p.Prime] :
    gsp4SpinorPoly p =
      1 - C (gsp4HeckeTp p) * X +
        C ((p : ℚ) • gsp4HeckeT1p2 p + ((p : ℚ) ^ 3 + (p : ℚ)) • gsp4HeckeRp p) * X ^ 2 -
        C (((p : ℚ) ^ 3) • (gsp4HeckeRp p * gsp4HeckeTp p)) * X ^ 3 +
        C (((p : ℚ) ^ 6) • gsp4HeckeRp p ^ 2) * X ^ 4 := by rfl

/-- Constant term of the degree-$4$ spinor Hecke polynomial. -/
@[simp]
theorem gsp4SpinorPoly_coeff_zero (p : ℕ) [Fact p.Prime] :
    (gsp4SpinorPoly p).coeff 0 = 1 := by
  rw [gsp4SpinorPoly_eq]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]
  simp

/-- Exact Satake factorization of the degree-$4$ spinor Hecke polynomial:
$\mathcal{S}(Q_p^{\mathrm{spin}}(X)) = (1 - X_0 X)(1 - X_0 X_1 X)(1 - X_0 X_2 X)
(1 - X_0 X_1 X_2 X)$. -/
theorem gsp4SpinorPoly_satake_factor (p : ℕ) [Fact p.Prime] :
    (gsp4SpinorPoly p).map (satakeTransform p).toRingHom =
      (1 - C (satakeX0 ℚ) * X) * (1 - C (satakeX0 ℚ * satakeX1 ℚ) * X) *
      (1 - C (satakeX0 ℚ * satakeX2 ℚ) * X) *
      (1 - C (satakeX0 ℚ * satakeX1 ℚ * satakeX2 ℚ) * X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc2 : satakeTransform p
      ((p : ℚ) • gsp4HeckeT1p2 p + ((p : ℚ) ^ 3 + (p : ℚ)) • gsp4HeckeRp p) =
      satakeX0 ℚ ^ 2 * (satakeX1 ℚ + satakeX2 ℚ + satakeX1 ℚ ^ 2 * satakeX2 ℚ +
        satakeX1 ℚ * satakeX2 ℚ ^ 2 + 2 • (satakeX1 ℚ * satakeX2 ℚ)) := by
    rw [map_add, map_smul, map_smul, satakeTransform_T1p2, (satakeTransform_Rp p).1,
      smul_smul, smul_smul,
      show (p : ℚ) * (p : ℚ) ^ (-1 : ℤ) = 1 by field_simp [hp0], one_smul]
    have hcoeff :
        (1 - (p : ℚ) ^ (-2 : ℤ)) +
          ((p : ℚ) ^ 3 + (p : ℚ)) * (p : ℚ) ^ (-3 : ℤ) = 2 := by
      field_simp [hp0]; ring
    rw [mul_add, mul_smul_comm, add_assoc, mul_assoc (satakeX0 ℚ ^ 2) (satakeX1 ℚ), ← add_smul,
      hcoeff]
    simp only [two_smul]; ring
  have hc3 : satakeTransform p (((p : ℚ) ^ 3) • (gsp4HeckeRp p * gsp4HeckeTp p)) =
      satakeX0 ℚ ^ 3 * satakeX1 ℚ * satakeX2 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ) := by
    rw [map_smul, map_mul, (satakeTransform_Rp p).1, satakeTransform_Tp, smul_mul_assoc, smul_smul,
      show (p : ℚ) ^ 3 * (p : ℚ) ^ (-3 : ℤ) = 1 by field_simp [hp0], one_smul]; ring
  have hc4 : satakeTransform p (((p : ℚ) ^ 6) • gsp4HeckeRp p ^ 2) =
      satakeX0 ℚ ^ 4 * satakeX1 ℚ ^ 2 * satakeX2 ℚ ^ 2 := by
    rw [map_smul, map_pow, (satakeTransform_Rp p).1, smul_pow, smul_smul,
      show (p : ℚ) ^ 6 * ((p : ℚ) ^ (-3 : ℤ)) ^ 2 = 1 by field_simp [hp0], one_smul]; ring
  rw [gsp4SpinorPoly_eq]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, satakeTransform_Tp, hc2, hc3, hc4]
  simp only [two_smul, map_add, map_mul, map_pow, map_one]; ring

/-- Palindromic functional symmetry of the spinor Hecke polynomial:
$c_{4 - j} = (p^3 R_p)^{2 - j} c_j$ for $j \in \{0, 1, 2\}$. -/
theorem gsp4SpinorPoly_functional_symm (p : ℕ) [Fact p.Prime] :
    (gsp4SpinorPoly p).coeff 4 =
      (((p : ℚ) ^ 3) • gsp4HeckeRp p) ^ 2 * (gsp4SpinorPoly p).coeff 0 ∧
    (gsp4SpinorPoly p).coeff 3 =
      (((p : ℚ) ^ 3) • gsp4HeckeRp p) * (gsp4SpinorPoly p).coeff 1 ∧
    (gsp4SpinorPoly p).coeff 0 = 1 := by
  have hq := gsp4SpinorPoly_eq p; have h0 := gsp4SpinorPoly_coeff_zero p
  have h1 : (gsp4SpinorPoly p).coeff 1 = -gsp4HeckeTp p := by
    rw [hq]; simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp
  have h3 : (gsp4SpinorPoly p).coeff 3 = -(((p : ℚ) ^ 3) • (gsp4HeckeRp p * gsp4HeckeTp p)) := by
    rw [hq]; simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp
  have h4 : (gsp4SpinorPoly p).coeff 4 = ((p : ℚ) ^ 6) • gsp4HeckeRp p ^ 2 := by
    rw [hq]; simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp
  exact ⟨by rw [h4, h0, mul_one, smul_pow]; congr 1; ring,
    by rw [h3, h1, mul_neg, smul_mul_assoc], h0⟩

/-- Degree-$5$ standard Hecke polynomial $Q_p^{\mathrm{std}}(X) \in \mathcal{H}(\mathrm{GSp}_4,
K_p)[X]$:
$Q_p^{\mathrm{std}}(X) = (1 - X)(1 - A_1 X + A_2 X^2 - A_1 X^3 + X^4)$ with
$A_1 = p^{-2} R_p^{-1} T_1(p^2) - (1 - p^{-2})$ and
$A_2 = p^{-3} R_p^{-1} T(p)^2 - 2 A_1 - 2$. -/
noncomputable def gsp4StandardPoly (p : ℕ) [Fact p.Prime] : Polynomial (GSp4Hecke p) :=
  let A1 : GSp4Hecke p :=
    ((p : ℚ) ^ (-2 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeT1p2 p) -
      (1 - (p : ℚ) ^ (-2 : ℤ)) • (1 : GSp4Hecke p)
  let A2 : GSp4Hecke p :=
    ((p : ℚ) ^ (-3 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeTp p ^ 2) - (2 : ℚ) • A1 -
      (2 : ℚ) • (1 : GSp4Hecke p)
  (1 - X) * (1 - C A1 * X + C A2 * X ^ 2 - C A1 * X ^ 3 + X ^ 4)

/-- Explicit formula for `gsp4StandardPoly`. -/
theorem gsp4StandardPoly_eq (p : ℕ) [Fact p.Prime] :
    let A1 : GSp4Hecke p :=
      ((p : ℚ) ^ (-2 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeT1p2 p) -
        (1 - (p : ℚ) ^ (-2 : ℤ)) • (1 : GSp4Hecke p)
    let A2 : GSp4Hecke p :=
      ((p : ℚ) ^ (-3 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeTp p ^ 2) - (2 : ℚ) • A1 -
        (2 : ℚ) • (1 : GSp4Hecke p)
    gsp4StandardPoly p =
      (1 - X) * (1 - C A1 * X + C A2 * X ^ 2 - C A1 * X ^ 3 + X ^ 4) := by rfl

/-- Anti-palindromic functional symmetry of the degree-$5$ standard Hecke polynomial:
$c_{5 - j} = -c_j$ for all $j \in \{0, 1, 2, 3, 4, 5\}$. -/
theorem gsp4StandardPoly_functional_symm (p : ℕ) [Fact p.Prime] :
    (gsp4StandardPoly p).coeff 5 = -(gsp4StandardPoly p).coeff 0 ∧
    (gsp4StandardPoly p).coeff 4 = -(gsp4StandardPoly p).coeff 1 ∧
    (gsp4StandardPoly p).coeff 3 = -(gsp4StandardPoly p).coeff 2 ∧
    (gsp4StandardPoly p).coeff 0 = 1 := by
  rw [gsp4StandardPoly_eq]
  set A1 : GSp4Hecke p :=
    ((p : ℚ) ^ (-2 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeT1p2 p) -
      (1 - (p : ℚ) ^ (-2 : ℤ)) • (1 : GSp4Hecke p)
  set A2 : GSp4Hecke p :=
    ((p : ℚ) ^ (-3 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeTp p ^ 2) - (2 : ℚ) • A1 -
      (2 : ℚ) • (1 : GSp4Hecke p)
  have hexp : (1 - X) * (1 - C A1 * X + C A2 * X ^ 2 - C A1 * X ^ 3 + X ^ 4) =
      1 + C (-(A1 + 1)) * X + C (A2 + A1) * X ^ 2 + C (-(A2 + A1)) * X ^ 3 +
      C (A1 + 1) * X ^ 4 + C (-1 : GSp4Hecke p) * X ^ 5 := by
    simp only [map_neg, map_add, map_one]; ring
  rw [hexp]
  refine ⟨by simp only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp,
    by simp only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp,
    by simp only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp,
    by simp only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; simp⟩

/-- Constant term of the degree-$5$ standard Hecke polynomial. -/
@[simp]
theorem gsp4StandardPoly_coeff_zero (p : ℕ) [Fact p.Prime] :
    (gsp4StandardPoly p).coeff 0 = 1 :=
  (gsp4StandardPoly_functional_symm p).2.2.2

/-- Explicit Satake factorization of the degree-$5$ standard Hecke polynomial:
$\mathcal{S}(Q_p^{\mathrm{std}}(X)) = (1 - X)(1 - X_1 X)(1 - X_1^{-1} X)
(1 - X_2 X)(1 - X_2^{-1} X)$. -/
theorem gsp4StandardPoly_satake_factor (p : ℕ) [Fact p.Prime] :
    (gsp4StandardPoly p).map (satakeTransform p).toRingHom =
      (1 - X) * (1 - C (satakeX1 ℚ) * X) * (1 - C (satakeX1Inv ℚ) * X) *
      (1 - C (satakeX2 ℚ) * X) * (1 - C (satakeX2Inv ℚ) * X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hx := (satakeX_identities ℚ).2.2.2.2.2.2
  have hA1 : satakeTransform p (((p : ℚ) ^ (-2 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeT1p2 p) -
        (1 - (p : ℚ) ^ (-2 : ℤ)) • (1 : GSp4Hecke p)) =
      satakeX1 ℚ + satakeX1Inv ℚ + satakeX2 ℚ + satakeX2Inv ℚ := by
    rw [map_sub, map_smul, map_smul, map_mul, map_one, (satakeTransform_Rp p).2.1,
      satakeTransform_T1p2]
    rw [smul_mul_smul_comm, smul_smul, show (p : ℚ) ^ (-2 : ℤ) * ((p : ℚ) ^ (3 : ℤ) *
      (p : ℚ) ^ (-1 : ℤ)) = 1 by field_simp [hp0], one_smul]
    have hprod : (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ) *
        (satakeX0 ℚ ^ 2 * (satakeX1 ℚ + satakeX2 ℚ + satakeX1 ℚ ^ 2 * satakeX2 ℚ +
          satakeX1 ℚ * satakeX2 ℚ ^ 2 +
          (1 - (p : ℚ) ^ (-2 : ℤ)) • (satakeX1 ℚ * satakeX2 ℚ))) =
        satakeX2Inv ℚ + satakeX1Inv ℚ + satakeX1 ℚ + satakeX2 ℚ +
          (1 - (p : ℚ) ^ (-2 : ℤ)) • (1 : SatakeLaurent ℚ) := by
      have h0 : satakeX0Inv ℚ ^ 2 * satakeX0 ℚ ^ 2 = 1 := by
        linear_combination (satakeX0 ℚ * satakeX0Inv ℚ + 1) * hx.1
      have h12 : satakeX1Inv ℚ * satakeX2Inv ℚ * (satakeX1 ℚ * satakeX2 ℚ) = 1 := by
        linear_combination satakeX2 ℚ * satakeX2Inv ℚ * hx.2.1 + hx.2.2
      rw [mul_add (satakeX0 ℚ ^ 2), mul_add, mul_smul_comm, mul_smul_comm,
        show satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ *
            (satakeX0 ℚ ^ 2 * (satakeX1 ℚ * satakeX2 ℚ)) =
            (satakeX0Inv ℚ ^ 2 * satakeX0 ℚ ^ 2) *
              (satakeX1Inv ℚ * satakeX2Inv ℚ * (satakeX1 ℚ * satakeX2 ℚ)) by ring,
        h0, h12, one_mul]
      linear_combination (satakeX0 ℚ * satakeX0Inv ℚ + 1) * (satakeX2Inv ℚ + satakeX1Inv ℚ +
        satakeX1 ℚ + satakeX2 ℚ) * hx.1 +
        satakeX0Inv ℚ ^ 2 * satakeX0 ℚ ^ 2 *
          ((satakeX2Inv ℚ + satakeX2 ℚ * satakeX2Inv ℚ * (satakeX1 ℚ + satakeX2 ℚ)) * hx.2.1 +
            (satakeX1Inv ℚ + satakeX1 ℚ + satakeX2 ℚ) * hx.2.2)
    rw [hprod]; ring
  have hA2 : satakeTransform p
      (((p : ℚ) ^ (-3 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeTp p ^ 2) -
        (2 : ℚ) • (((p : ℚ) ^ (-2 : ℤ)) • (gsp4HeckeRpInv p * gsp4HeckeT1p2 p) -
          (1 - (p : ℚ) ^ (-2 : ℤ)) • (1 : GSp4Hecke p)) - (2 : ℚ) • (1 : GSp4Hecke p)) =
      (satakeX1 ℚ + satakeX1Inv ℚ) * (satakeX2 ℚ + satakeX2Inv ℚ) + 2 := by
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_mul, map_pow, map_one, hA1,
      (satakeTransform_Rp p).2.1, satakeTransform_Tp, smul_mul_assoc, smul_smul,
      show (p : ℚ) ^ (-3 : ℤ) * (p : ℚ) ^ (3 : ℤ) = 1 by field_simp [hp0], one_smul]
    have htp : (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ) *
        (satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ)) ^ 2 =
        (satakeX1 ℚ + satakeX1Inv ℚ + 2) * (satakeX2 ℚ + satakeX2Inv ℚ + 2) := by
      have h0 : satakeX0Inv ℚ ^ 2 * satakeX0 ℚ ^ 2 = 1 := by
        linear_combination (satakeX0 ℚ * satakeX0Inv ℚ + 1) * hx.1
      have h1 : satakeX1Inv ℚ * (1 + satakeX1 ℚ) ^ 2 = satakeX1 ℚ + satakeX1Inv ℚ + 2 := by
        linear_combination (2 + satakeX1 ℚ) * hx.2.1
      have h2 : satakeX2Inv ℚ * (1 + satakeX2 ℚ) ^ 2 = satakeX2 ℚ + satakeX2Inv ℚ + 2 := by
        linear_combination (2 + satakeX2 ℚ) * hx.2.2
      rw [show (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ) *
        (satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ)) ^ 2 =
        (satakeX0Inv ℚ ^ 2 * satakeX0 ℚ ^ 2) * (satakeX1Inv ℚ * (1 + satakeX1 ℚ) ^ 2) *
        (satakeX2Inv ℚ * (1 + satakeX2 ℚ) ^ 2) by ring, h0, one_mul, h1, h2]
    rw [htp, show (2 : ℚ) • (satakeX1 ℚ + satakeX1Inv ℚ + satakeX2 ℚ + satakeX2Inv ℚ) =
      2 * (satakeX1 ℚ + satakeX1Inv ℚ + satakeX2 ℚ + satakeX2Inv ℚ) by
        rw [two_smul, two_mul],
      show (2 : ℚ) • (1 : SatakeLaurent ℚ) = 2 by rw [two_smul]; norm_num]
    ring
  rw [gsp4StandardPoly_eq]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hA1, hA2]
  have hfac : (1 - C (satakeX1 ℚ) * X) * (1 - C (satakeX1Inv ℚ) * X) *
      ((1 - C (satakeX2 ℚ) * X) * (1 - C (satakeX2Inv ℚ) * X)) =
      1 - C (satakeX1 ℚ + satakeX1Inv ℚ + satakeX2 ℚ + satakeX2Inv ℚ) * X +
      C ((satakeX1 ℚ + satakeX1Inv ℚ) * (satakeX2 ℚ + satakeX2Inv ℚ) + 2) * X ^ 2 -
      C (satakeX1 ℚ + satakeX1Inv ℚ + satakeX2 ℚ + satakeX2Inv ℚ) * X ^ 3 + X ^ 4 := by
    have h1 : (1 - C (satakeX1 ℚ) * X) * (1 - C (satakeX1Inv ℚ) * X) =
        1 - C (satakeX1 ℚ + satakeX1Inv ℚ) * X + X ^ 2 := by
      have hc : C (satakeX1 ℚ) * C (satakeX1Inv ℚ) = 1 := by rw [← map_mul, hx.2.1, map_one]
      simp only [map_add]; linear_combination X ^ 2 * hc
    have h2 : (1 - C (satakeX2 ℚ) * X) * (1 - C (satakeX2Inv ℚ) * X) =
        1 - C (satakeX2 ℚ + satakeX2Inv ℚ) * X + X ^ 2 := by
      have hc : C (satakeX2 ℚ) * C (satakeX2Inv ℚ) = 1 := by rw [← map_mul, hx.2.2, map_one]
      simp only [map_add]; linear_combination X ^ 2 * hc
    rw [h1, h2]; simp only [map_add, map_mul, map_ofNat]; ring
  rw [← hfac]; ring

end HeckePolynomials

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
