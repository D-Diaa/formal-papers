/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Diagonal

import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

/-!
# Padé Approximants and Hankel Determinantal Formulas

This module develops univariate `[p/q]`-Padé approximants `PowerSeries.IsPadeApproximant` over
arbitrary commutative rings `R` and fields `K`, explicit Hankel determinantal denominators and
numerators `PowerSeries.padeHankelDen` and `PowerSeries.padeHankelNum` built directly from
`PaperLib.NumberWall.hankelMatrix` and `PaperLib.NumberWall.hankelDet`, existence and leading
error formulas when `PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0`,
factorial–exponential coefficient norm bounds over `ℤ`, and concrete witnesses on `(1 - X)⁻¹`,
`(1 - X)⁻¹ + X ^ 2`, and the Chebyshev moment series. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PowerSeries.IsPadeApproximant`: predicate characterizing univariate `[p/q]`-Padé approximants
  `(P, Q)` to a formal power series `f : R⟦X⟧` over a commutative ring `R`.
* `PowerSeries.padeHankelDen`: explicit degree-`n` Hankel determinantal Padé denominator `Q_n`
  built from the last column of the adjugate of
  `PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0`.
* `PowerSeries.padeHankelNum`: explicit degree-`≤ n - 1` Hankel determinantal Padé numerator `P_n`
  obtained by truncating `(padeHankelDen f n : R⟦X⟧) * f` below degree `n`.

## Main results

* `PowerSeries.isUnit_coe_iff_isUnit_coeff_zero`,
  `PowerSeries.isUnit_coe_iff_coeff_zero_ne_zero`,
  `PowerSeries.isPadeApproximant_iff_div_coeff_eq_zero`,
  `PowerSeries.IsPadeApproximant.poly_mul_eq`, `PowerSeries.IsPadeApproximant.coe_mul_inv_eq`:
  unit characterization `IsUnit (Q : K⟦X⟧) ↔ Q.coeff 0 ≠ 0`, rational power-series equivalence
  over a field `K`, and cross-product/rational uniqueness of `[p/q]`-Padé approximants.
* `PowerSeries.coeff_padeHankelDen`, `PowerSeries.coeff_zero_padeHankelDen`,
  `PowerSeries.coeff_padeHankelDen_mul_add`,
  `PowerSeries.coeff_padeHankelDen_mul_sub_padeHankelNum_of_lt`,
  `PowerSeries.coeff_padeHankelDen_mul_sub_padeHankelNum_two_mul`,
  `PowerSeries.isPadeApproximant_padeHankel_of_isUnit`:
  adjugate annihilation identities, `(2 * n)`-th remainder Hankel determinant formula, and
  existence of `[(n - 1)/n]`-Padé approximants over commutative rings.
* `PowerSeries.isPadeApproximant_C_inv_mul_padeHankel`,
  `PowerSeries.coeff_sub_padeHankel_mul_inv_two_mul`,
  `PowerSeries.exists_isPadeApproximant_sub_one_of_hankelDet_ne_zero`:
  existence of normalized `[(n - 1)/n]`-Padé approximants over a field `K` under
  `PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0`, with `(2 * n)`-th error
  `Δ_{n + 1} / Δ_n`.
* `PowerSeries.abs_coeff_padeHankelDen_le`, `PowerSeries.abs_coeff_padeHankelNum_le`:
  integer coefficient norm bounds `|(padeHankelDen (PowerSeries.mk c) n).coeff j| ≤ n! * M ^ n`
  and `|(padeHankelNum (PowerSeries.mk c) n).coeff k| ≤ (n + 1) * n! * M ^ (n + 1)`.
* `PowerSeries.isPadeApproximant_inv_one_sub_X_zero_one`,
  `PowerSeries.not_isPadeApproximant_padeHankel_inv_one_sub_X_two`,
  `PowerSeries.isPadeApproximant_inv_one_sub_X_add_X_sq_one_two`,
  `PowerSeries.exists_forall_hankelDet_ne_zero_rat`,
  `PowerSeries.exists_forall_isPadeApproximant_rat`:
  concrete witnesses on `(1 - X)⁻¹`, `(1 - X)⁻¹ + X ^ 2`, and the Chebyshev moment series.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., Cambridge University Press,
  1996, doi:10.1017/cbo9780511530074.
* A. Bultheel, *Laurent Series and their Padé Approximations*, Birkhäuser, Basel, 1987,
  doi:10.1007/978-3-0348-9306-0.
* C. Krattenthaler, *Advanced Determinant Calculus*, in *The Andrews Festschrift*,
  Springer-Verlag, Berlin, 2001, doi:10.1007/978-3-642-56513-7_17.
* H. S. Wall, *Analytic Theory of Continued Fractions*, Dover Publications, Mineola, NY, 2018,
  ISBN 978-0-486-83044-5.

## Tags

Padé approximant, formal power series, Hankel determinant, Hankel matrix, adjugate
-/

public section

open PaperLib.Polynomial

open scoped Polynomial PowerSeries Nat

namespace PowerSeries

/-! ### 1. Padé approximant predicate and uniqueness -/

section PadeApproximant

variable {R : Type*} [CommRing R]

/-- A pair `(P, Q)` of polynomials in `R[X]` is a `[p/q]`-Padé approximant to a formal power
series `f : R⟦X⟧` if `P.natDegree ≤ p`, `Q.natDegree ≤ q`, `Q.coeff 0` is a unit in `R`, and
`((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0` for all `k ≤ p + q`. -/
@[expose] def IsPadeApproximant (f : R⟦X⟧) (p q : ℕ) (P Q : R[X]) : Prop :=
  P.natDegree ≤ p ∧ Q.natDegree ≤ q ∧ IsUnit (Q.coeff 0) ∧
    ∀ k : ℕ, k ≤ p + q → ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0

/-- Definitional equation for `PowerSeries.IsPadeApproximant`. -/
theorem isPadeApproximant_def (f : R⟦X⟧) (p q : ℕ) (P Q : R[X]) :
    IsPadeApproximant f p q P Q =
      (P.natDegree ≤ p ∧ Q.natDegree ≤ q ∧ IsUnit (Q.coeff 0) ∧
        ∀ k : ℕ, k ≤ p + q → ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0) :=
  rfl

@[simp, grind =]
theorem isPadeApproximant_iff (f : R⟦X⟧) (p q : ℕ) (P Q : R[X]) :
    IsPadeApproximant f p q P Q ↔
      P.natDegree ≤ p ∧ Q.natDegree ≤ q ∧ IsUnit (Q.coeff 0) ∧
        ∀ k : ℕ, k ≤ p + q → ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0 :=
  Iff.rfl

/-- Numerator degree bound extracted from `PowerSeries.IsPadeApproximant`. -/
theorem IsPadeApproximant.natDegree_num_le {f : R⟦X⟧} {p q : ℕ} {P Q : R[X]}
    (h : IsPadeApproximant f p q P Q) : P.natDegree ≤ p :=
  h.1

/-- Denominator degree bound extracted from `PowerSeries.IsPadeApproximant`. -/
theorem IsPadeApproximant.natDegree_den_le {f : R⟦X⟧} {p q : ℕ} {P Q : R[X]}
    (h : IsPadeApproximant f p q P Q) : Q.natDegree ≤ q :=
  h.2.1

/-- Constant-term unit condition extracted from `PowerSeries.IsPadeApproximant`. -/
theorem IsPadeApproximant.isUnit_coeff_zero {f : R⟦X⟧} {p q : ℕ} {P Q : R[X]}
    (h : IsPadeApproximant f p q P Q) : IsUnit (Q.coeff 0) :=
  h.2.2.1

/-- Coefficient vanishing of `(Q : R⟦X⟧) * f - (P : R⟦X⟧)` up to degree `p + q`. -/
theorem IsPadeApproximant.mul_sub_coeff_eq_zero {f : R⟦X⟧} {p q : ℕ} {P Q : R[X]}
    (h : IsPadeApproximant f p q P Q) {k : ℕ} (hk : k ≤ p + q) :
    ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0 :=
  h.2.2.2 k hk

/-- A polynomial `Q : R[X]` coerced to `R⟦X⟧` is a unit if and only if `Q.coeff 0` is a unit in
`R`. -/
theorem isUnit_coe_iff_isUnit_coeff_zero (Q : R[X]) :
    IsUnit (Q : R⟦X⟧) ↔ IsUnit (Q.coeff 0) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]

/-- For any `[p/q]`-Padé approximant `(P, Q)` to `f`, `(Q : R⟦X⟧)` is a unit in `R⟦X⟧`. -/
theorem IsPadeApproximant.isUnit_coe {f : R⟦X⟧} {p q : ℕ} {P Q : R[X]}
    (h : IsPadeApproximant f p q P Q) : IsUnit (Q : R⟦X⟧) :=
  (isUnit_coe_iff_isUnit_coeff_zero Q).mpr h.isUnit_coeff_zero

private lemma coeff_mul_eq_zero_of_le {N : ℕ} (h g : R⟦X⟧)
    (hg : ∀ j ≤ N, g.coeff j = 0) {k : ℕ} (hk : k ≤ N) :
    (h * g).coeff k = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hg (k - j) (by omega), mul_zero]

/-- Cross-product uniqueness of `[p/q]`-Padé approximants over any commutative ring `R`: any two
`[p/q]`-Padé approximants `(P₁, Q₁)` and `(P₂, Q₂)` to `f : R⟦X⟧` satisfy `P₁ * Q₂ = P₂ * Q₁`. -/
theorem IsPadeApproximant.poly_mul_eq {f : R⟦X⟧} {p q : ℕ} {P₁ Q₁ P₂ Q₂ : R[X]}
    (h₁ : IsPadeApproximant f p q P₁ Q₁) (h₂ : IsPadeApproximant f p q P₂ Q₂) :
    P₁ * Q₂ = P₂ * Q₁ := by
  have hdeg : (P₁ * Q₂ - P₂ * Q₁).natDegree ≤ p + q := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add h₁.natDegree_num_le h₂.natDegree_den_le)
    · exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add h₂.natDegree_num_le h₁.natDegree_den_le)
  have hid : ((P₁ * Q₂ - P₂ * Q₁ : R[X]) : R⟦X⟧) =
      (Q₁ : R⟦X⟧) * ((Q₂ : R⟦X⟧) * f - (P₂ : R⟦X⟧)) -
        (Q₂ : R⟦X⟧) * ((Q₁ : R⟦X⟧) * f - (P₁ : R⟦X⟧)) := by
    change Polynomial.coeToPowerSeries.ringHom (P₁ * Q₂ - P₂ * Q₁) = _
    rw [map_sub, map_mul, map_mul]
    change (P₁ : R⟦X⟧) * (Q₂ : R⟦X⟧) - (P₂ : R⟦X⟧) * (Q₁ : R⟦X⟧) = _
    ring
  rw [← sub_eq_zero]
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ≤ p + q
  · rw [← Polynomial.coeff_coe, hid, map_sub,
      coeff_mul_eq_zero_of_le (Q₁ : R⟦X⟧) _ (fun j hj ↦ h₂.mul_sub_coeff_eq_zero hj) hk,
      coeff_mul_eq_zero_of_le (Q₂ : R⟦X⟧) _ (fun j hj ↦ h₁.mul_sub_coeff_eq_zero hj) hk,
      sub_zero]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))

end PadeApproximant

section PadeField

variable {K : Type*} [Field K]

/-- Over a field `K`, a polynomial `Q : K[X]` coerced to `K⟦X⟧` is a unit if and only if
`Q.coeff 0 ≠ 0`. -/
theorem isUnit_coe_iff_coeff_zero_ne_zero (Q : K[X]) :
    IsUnit (Q : K⟦X⟧) ↔ Q.coeff 0 ≠ 0 := by
  rw [isUnit_coe_iff_isUnit_coeff_zero, isUnit_iff_ne_zero]

/-- Over a field `K`, `(P, Q)` is a `[p/q]`-Padé approximant to `f : K⟦X⟧` if and only if
`P.natDegree ≤ p`, `Q.natDegree ≤ q`, `Q.coeff 0 ≠ 0`, and
`(f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff k = 0` for all `k ≤ p + q`. -/
theorem isPadeApproximant_iff_div_coeff_eq_zero (f : K⟦X⟧) (p q : ℕ) (P Q : K[X]) :
    IsPadeApproximant f p q P Q ↔
      P.natDegree ≤ p ∧ Q.natDegree ≤ q ∧ Q.coeff 0 ≠ 0 ∧
        ∀ k : ℕ, k ≤ p + q → (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff k = 0 := by
  rw [isPadeApproximant_iff, isUnit_iff_ne_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hq0 ↦ ?_
  have hconst : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  constructor
  · intro hc k hk
    have hid : f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ =
        (Q : K⟦X⟧)⁻¹ * ((Q : K⟦X⟧) * f - (P : K⟦X⟧)) := by
      rw [mul_sub, ← mul_assoc, PowerSeries.inv_mul_cancel _ hconst, one_mul,
        mul_comm (P : K⟦X⟧)]
    rw [hid]
    exact coeff_mul_eq_zero_of_le (Q : K⟦X⟧)⁻¹ _ hc hk
  · intro hc k hk
    have hid : (Q : K⟦X⟧) * f - (P : K⟦X⟧) =
        (Q : K⟦X⟧) * (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹) := by
      rw [mul_sub, mul_left_comm (Q : K⟦X⟧), PowerSeries.mul_inv_cancel _ hconst, mul_one]
    rw [hid]
    exact coeff_mul_eq_zero_of_le (Q : K⟦X⟧) _ hc hk

/-- Rational power-series error vanishing up to degree `p + q` for a `[p/q]`-Padé approximant
over a field `K`. -/
theorem IsPadeApproximant.sub_mul_inv_coeff_eq_zero {f : K⟦X⟧} {p q : ℕ} {P Q : K[X]}
    (h : IsPadeApproximant f p q P Q) {k : ℕ} (hk : k ≤ p + q) :
    (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff k = 0 :=
  ((isPadeApproximant_iff_div_coeff_eq_zero f p q P Q).mp h).2.2.2 k hk

/-- Over a field `K`, any two `[p/q]`-Padé approximants `(P₁, Q₁)` and `(P₂, Q₂)` to `f : K⟦X⟧`
induce the same rational power series `(P₁ : K⟦X⟧) * (Q₁ : K⟦X⟧)⁻¹ = (P₂ : K⟦X⟧) * (Q₂ : K⟦X⟧)⁻¹`.
-/
theorem IsPadeApproximant.coe_mul_inv_eq {f : K⟦X⟧} {p q : ℕ} {P₁ Q₁ P₂ Q₂ : K[X]}
    (h₁ : IsPadeApproximant f p q P₁ Q₁) (h₂ : IsPadeApproximant f p q P₂ Q₂) :
    (P₁ : K⟦X⟧) * (Q₁ : K⟦X⟧)⁻¹ = (P₂ : K⟦X⟧) * (Q₂ : K⟦X⟧)⁻¹ := by
  have hq1 : PowerSeries.constantCoeff (Q₁ : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact h₁.isUnit_coeff_zero.ne_zero
  have hq2 : PowerSeries.constantCoeff (Q₂ : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact h₂.isUnit_coeff_zero.ne_zero
  have hmul : (P₁ : K⟦X⟧) * (Q₂ : K⟦X⟧) = (P₂ : K⟦X⟧) * (Q₁ : K⟦X⟧) := by
    simpa only [Polynomial.coe_mul] using congrArg ((↑) : K[X] → K⟦X⟧) (h₁.poly_mul_eq h₂)
  calc
    (P₁ : K⟦X⟧) * (Q₁ : K⟦X⟧)⁻¹
      = (P₁ : K⟦X⟧) * ((Q₂ : K⟦X⟧) * (Q₂ : K⟦X⟧)⁻¹) * (Q₁ : K⟦X⟧)⁻¹ := by
        rw [PowerSeries.mul_inv_cancel _ hq2, mul_one]
    _ = ((P₁ : K⟦X⟧) * (Q₂ : K⟦X⟧)) * (Q₂ : K⟦X⟧)⁻¹ * (Q₁ : K⟦X⟧)⁻¹ := by ring
    _ = ((P₂ : K⟦X⟧) * (Q₁ : K⟦X⟧)) * (Q₂ : K⟦X⟧)⁻¹ * (Q₁ : K⟦X⟧)⁻¹ := by rw [hmul]
    _ = (P₂ : K⟦X⟧) * ((Q₁ : K⟦X⟧) * (Q₁ : K⟦X⟧)⁻¹) * (Q₂ : K⟦X⟧)⁻¹ := by ring
    _ = (P₂ : K⟦X⟧) * (Q₂ : K⟦X⟧)⁻¹ := by rw [PowerSeries.mul_inv_cancel _ hq1, mul_one]

end PadeField

/-! ### 2. Hankel determinantal Padé denominator and numerator over commutative rings -/

section HankelPade

variable {R : Type*} [CommRing R]

/-- Hankel determinantal Padé denominator polynomial `Q_n ∈ R[X]` associated with `f : R⟦X⟧`,
defined from the last column of the adjugate of
`PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0` in reversed degree order
`n - j`. -/
@[expose] noncomputable def padeHankelDen (f : R⟦X⟧) (n : ℕ) : R[X] :=
  let A := PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0
  ∑ j : Fin (n + 1), Polynomial.monomial (n - (j : ℕ)) (A.adjugate j (Fin.last n))

/-- Definitional equation for `PowerSeries.padeHankelDen`. -/
theorem padeHankelDen_def (f : R⟦X⟧) (n : ℕ) :
    padeHankelDen f n =
      ∑ j : Fin (n + 1), Polynomial.monomial (n - (j : ℕ))
        ((PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0).adjugate j
          (Fin.last n)) :=
  rfl

/-- Coefficient formula for `PowerSeries.padeHankelDen`. -/
theorem coeff_padeHankelDen (f : R⟦X⟧) (n k : ℕ) :
    (padeHankelDen f n).coeff k =
      if hk : k ≤ n then
        (PaperLib.NumberWall.hankelMatrix (fun m ↦ f.coeff m) (n + 1) 0).adjugate
          ⟨n - k, by omega⟩ (Fin.last n)
      else 0 := by
  rw [padeHankelDen_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨n - k, by omega⟩]
    · simp [show n - (n - k) = k by omega]
    · intro j _ hj
      rw [ite_eq_right]
      intro hjk
      exact hj (Fin.ext (by dsimp; omega))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]
    intro hjk
    omega

/-- Degree bound `(padeHankelDen f n).natDegree ≤ n`. -/
theorem natDegree_padeHankelDen_le (f : R⟦X⟧) (n : ℕ) :
    (padeHankelDen f n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_padeHankelDen, dite_eq_right (by omega)]

/-- The constant term of `PowerSeries.padeHankelDen f n` is
`PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0`. -/
@[simp, grind =]
theorem coeff_zero_padeHankelDen (f : R⟦X⟧) (n : ℕ) :
    (padeHankelDen f n).coeff 0 = PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 := by
  rw [coeff_padeHankelDen, dite_eq_left (Nat.zero_le n)]
  have hidx : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (Nat.sub_zero n)
  rw [hidx, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul, PaperLib.NumberWall.hankelDet_def]
  congr 1
  ext p q
  simp [Fin.succAbove_last]

/-- Matrix-adjugate expression for the `(n + i)`-th coefficient (`i ≤ n`) of
`(padeHankelDen f n : R⟦X⟧) * f`. -/
theorem coeff_padeHankelDen_mul_add_eq_mul_adjugate (f : R⟦X⟧) (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    ((padeHankelDen f n : R⟦X⟧) * f).coeff (n + i) =
      (PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0 *
        (PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0).adjugate)
          ⟨i, Nat.lt_succ_of_le hi⟩ (Fin.last n) := by
  let A := PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) (n + 1) 0
  have hcoe : (padeHankelDen f n : R⟦X⟧) =
      ∑ j : Fin (n + 1),
        PowerSeries.monomial (n - (j : ℕ)) (A.adjugate j (Fin.last n)) := by
    change Polynomial.coeToPowerSeries.ringHom (padeHankelDen f n) = _
    rw [padeHankelDen_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Polynomial.coe_monomial (n - (j : ℕ)) (A.adjugate j (Fin.last n))
  rw [hcoe, Finset.sum_mul, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmon : PowerSeries.monomial (n - (j : ℕ)) (A.adjugate j (Fin.last n)) =
      PowerSeries.C (A.adjugate j (Fin.last n)) * (PowerSeries.X : R⟦X⟧) ^ (n - (j : ℕ)) := by
    ext m
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
  rw [hmon, mul_assoc, PowerSeries.coeff_C_mul,
    show n + i = (i + (j : ℕ)) + (n - (j : ℕ)) by omega,
    PowerSeries.coeff_X_pow_mul, mul_comm]
  simp [A, PaperLib.NumberWall.hankelMatrix_apply]

/-- For `i ≤ n`, `((padeHankelDen f n : R⟦X⟧) * f).coeff (n + i)` vanishes when `i < n` and
equals `PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0` when `i = n`. -/
theorem coeff_padeHankelDen_mul_add (f : R⟦X⟧) (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    ((padeHankelDen f n : R⟦X⟧) * f).coeff (n + i) =
      if i = n then PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0 else 0 := by
  rw [coeff_padeHankelDen_mul_add_eq_mul_adjugate f n hi, Matrix.mul_adjugate, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, PaperLib.NumberWall.hankelDet_def]
  have hfin : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) = Fin.last n ↔ i = n := by
    simp [Fin.ext_iff]
  by_cases hin : i = n
  · rw [ite_eq_left (hfin.mpr hin), ite_eq_left hin, mul_one]
  · rw [ite_eq_right (mt hfin.mp hin), ite_eq_right hin, mul_zero]

/-- Hankel determinantal Padé numerator polynomial `P_n ∈ R[X]` associated with `f : R⟦X⟧`,
obtained by truncating `(padeHankelDen f n : R⟦X⟧) * f` below degree `n`. -/
@[expose] noncomputable def padeHankelNum (f : R⟦X⟧) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n, Polynomial.monomial k (((padeHankelDen f n : R⟦X⟧) * f).coeff k)

/-- Definitional equation for `PowerSeries.padeHankelNum`. -/
theorem padeHankelNum_def (f : R⟦X⟧) (n : ℕ) :
    padeHankelNum f n =
      ∑ k ∈ Finset.range n,
        Polynomial.monomial k (((padeHankelDen f n : R⟦X⟧) * f).coeff k) :=
  rfl

/-- Coefficient extraction for `PowerSeries.padeHankelNum`. -/
@[simp, grind =]
theorem coeff_padeHankelNum (f : R⟦X⟧) (n k : ℕ) :
    (padeHankelNum f n).coeff k =
      if k < n then ((padeHankelDen f n : R⟦X⟧) * f).coeff k else 0 := by
  rw [padeHankelNum_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      exact ite_eq_right hj
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right (by omega)

/-- Degree bound `(padeHankelNum f n).natDegree ≤ n - 1`. -/
theorem natDegree_padeHankelNum_le (f : R⟦X⟧) (n : ℕ) :
    (padeHankelNum f n).natDegree ≤ n - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_padeHankelNum, ite_eq_right (by omega)]

/-- Vanishing of `((padeHankelDen f n : R⟦X⟧) * f - (padeHankelNum f n : R⟦X⟧)).coeff k` for
all `k < 2 * n`. -/
theorem coeff_padeHankelDen_mul_sub_padeHankelNum_of_lt (f : R⟦X⟧) (n : ℕ) {k : ℕ}
    (hk : k < 2 * n) :
    ((padeHankelDen f n : R⟦X⟧) * f - (padeHankelNum f n : R⟦X⟧)).coeff k = 0 := by
  rw [map_sub, Polynomial.coeff_coe, coeff_padeHankelNum]
  by_cases hkn : k < n
  · rw [ite_eq_left hkn, sub_self]
  · rw [ite_eq_right hkn, sub_zero, show k = n + (k - n) by omega,
      coeff_padeHankelDen_mul_add f n (by omega), ite_eq_right (by omega)]

/-- Evaluation of the `(2 * n)`-th remainder coefficient of `(padeHankelDen f n, padeHankelNum f n)`
at `PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0`. -/
theorem coeff_padeHankelDen_mul_sub_padeHankelNum_two_mul (f : R⟦X⟧) (n : ℕ) :
    ((padeHankelDen f n : R⟦X⟧) * f - (padeHankelNum f n : R⟦X⟧)).coeff (2 * n) =
      PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0 := by
  rw [map_sub, Polynomial.coeff_coe, coeff_padeHankelNum, ite_eq_right (by omega), sub_zero,
    show 2 * n = n + n by omega, coeff_padeHankelDen_mul_add f n le_rfl, ite_eq_left rfl]

/-- Over any commutative ring `R`, if `1 ≤ n` and
`PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0` is a unit, then
`(padeHankelNum f n, padeHankelDen f n)` is an `[(n - 1)/n]`-Padé approximant to `f`. -/
theorem isPadeApproximant_padeHankel_of_isUnit (f : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n)
    (hdet : IsUnit (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0)) :
    IsPadeApproximant f (n - 1) n (padeHankelNum f n) (padeHankelDen f n) := by
  refine ⟨natDegree_padeHankelNum_le f n, natDegree_padeHankelDen_le f n, ?_, fun k hk ↦ ?_⟩
  · rwa [coeff_zero_padeHankelDen]
  · exact coeff_padeHankelDen_mul_sub_padeHankelNum_of_lt f n (by omega)

end HankelPade

/-! ### 3. Existence and error formula over a field -/

section HankelPadeField

variable {K : Type*} [Field K]

private lemma C_mul_padeHankelDen_mul_sub_C_mul_padeHankelNum (f : K⟦X⟧) (n : ℕ) (c : K) :
    ((Polynomial.C c * padeHankelDen f n : K[X]) : K⟦X⟧) * f -
        ((Polynomial.C c * padeHankelNum f n : K[X]) : K⟦X⟧) =
      PowerSeries.C c * ((padeHankelDen f n : K⟦X⟧) * f - (padeHankelNum f n : K⟦X⟧)) := by
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C]
  ring

/-- Normalized Hankel determinantal polynomials `(C Δ_n⁻¹ * padeHankelNum f n, C Δ_n⁻¹ *
padeHankelDen f n)` form an `[(n - 1)/n]`-Padé approximant over a field `K` whenever `1 ≤ n` and
`Δ_n = PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0`. -/
theorem isPadeApproximant_C_inv_mul_padeHankel (f : K⟦X⟧) {n : ℕ} (hn : 1 ≤ n)
    (hdet : PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0) :
    IsPadeApproximant f (n - 1) n
      (Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0)⁻¹ * padeHankelNum f n)
      (Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0)⁻¹ *
        padeHankelDen f n) := by
  have hP : (Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0)⁻¹ *
      padeHankelNum f n).natDegree ≤ n - 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_padeHankelNum_le f n)
  have hQ : (Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0)⁻¹ *
      padeHankelDen f n).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_padeHankelDen_le f n)
  have hQ0 : (Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0)⁻¹ *
      padeHankelDen f n).coeff 0 = 1 := by
    rw [Polynomial.coeff_C_mul, coeff_zero_padeHankelDen, inv_mul_cancel₀ hdet]
  refine ⟨hP, hQ, hQ0 ▸ isUnit_one, fun k hk ↦ ?_⟩
  rw [C_mul_padeHankelDen_mul_sub_C_mul_padeHankelNum, PowerSeries.coeff_C_mul,
    coeff_padeHankelDen_mul_sub_padeHankelNum_of_lt f n (by omega), mul_zero]

/-- Exact `(2 * n)`-th Padé remainder coefficient for the normalized Hankel determinantal
approximants over a field `K`. -/
theorem coeff_sub_padeHankel_mul_inv_two_mul (f : K⟦X⟧) (n : ℕ)
    (hdet : PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0) :
    let d := PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0
    let P : K[X] := Polynomial.C d⁻¹ * padeHankelNum f n
    let Q : K[X] := Polynomial.C d⁻¹ * padeHankelDen f n
    (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff (2 * n) =
      PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0 / d := by
  intro d P Q
  have hQ0 : Q.coeff 0 = 1 := by
    dsimp [Q, d]
    rw [Polynomial.coeff_C_mul, coeff_zero_padeHankelDen, inv_mul_cancel₀ hdet]
  have hconst : PowerSeries.constantCoeff (Q : K⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, hQ0]
  have hinv0 : (Q : K⟦X⟧)⁻¹.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hconst,
      inv_one]
  let E : K⟦X⟧ := (Q : K⟦X⟧) * f - (P : K⟦X⟧)
  have hE_eq : E = PowerSeries.C d⁻¹ *
      ((padeHankelDen f n : K⟦X⟧) * f - (padeHankelNum f n : K⟦X⟧)) :=
    C_mul_padeHankelDen_mul_sub_C_mul_padeHankelNum f n d⁻¹
  have hE_lt : ∀ j < 2 * n, E.coeff j = 0 := fun j hj ↦ by
    rw [hE_eq, PowerSeries.coeff_C_mul, coeff_padeHankelDen_mul_sub_padeHankelNum_of_lt f n hj,
      mul_zero]
  have hE_top : E.coeff (2 * n) =
      PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0 / d := by
    rw [hE_eq, PowerSeries.coeff_C_mul, coeff_padeHankelDen_mul_sub_padeHankelNum_two_mul,
      div_eq_inv_mul]
  have hmul : f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = (Q : K⟦X⟧)⁻¹ * E := by
    dsimp [E]
    rw [mul_sub, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hconst]; exact one_ne_zero),
      one_mul, mul_comm (P : K⟦X⟧)]
  rw [hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0]
  · rw [hinv0, one_mul, Nat.sub_zero, hE_top]
  · intro a ha ha0
    rw [Finset.mem_range] at ha
    rw [hE_lt (2 * n - a) (by omega), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ (2 * n))) hmem

/-- Over a field `K`, if `1 ≤ n` and
`PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0`, then there exist polynomials
`P, Q : K[X]` forming an `[(n - 1)/n]`-Padé approximant to `f` with `Q.coeff 0 = 1` whose
rational approximation error in degree `2 * n` equals
`PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0 /
  PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0`. -/
theorem exists_isPadeApproximant_sub_one_of_hankelDet_ne_zero (f : K⟦X⟧) {n : ℕ}
    (hn : 1 ≤ n) (hdet : PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0) :
    ∃ P Q : K[X], IsPadeApproximant f (n - 1) n P Q ∧ Q.coeff 0 = 1 ∧
      (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff (2 * n) =
        PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) (n + 1) 0 /
          PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 := by
  let d := PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0
  refine ⟨Polynomial.C d⁻¹ * padeHankelNum f n, Polynomial.C d⁻¹ * padeHankelDen f n,
    isPadeApproximant_C_inv_mul_padeHankel f hn hdet, ?_,
    coeff_sub_padeHankel_mul_inv_two_mul f n hdet⟩
  rw [Polynomial.coeff_C_mul, coeff_zero_padeHankelDen, inv_mul_cancel₀ hdet]

end HankelPadeField

/-! ### 4. Integer coefficient norm bounds -/

section IntBounds

private lemma abs_det_le_factorial_mul_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {M : ℤ}
    (hB : ∀ i j : Fin n, |B i j| ≤ M) :
    |B.det| ≤ (n ! : ℤ) * M ^ n := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, B (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc
          ∏ i : Fin n, |B (σ i) i|
            ≤ ∏ _i : Fin n, M := by
              gcongr with i
              exact hB (σ i) i
          _ = M ^ n := by simp
    _ = (n ! : ℤ) * M ^ n := by simp [Fintype.card_perm]

/-- Coefficient norm bound for `PowerSeries.padeHankelDen (PowerSeries.mk c) n` over `ℤ`:
if `|c k| ≤ M` for all `k`, then every coefficient of `padeHankelDen (PowerSeries.mk c) n` has
absolute value at most `n! * M ^ n`. -/
theorem abs_coeff_padeHankelDen_le (c : ℕ → ℤ) {M : ℤ} (hM : ∀ k : ℕ, |c k| ≤ M)
    (n j : ℕ) :
    |(padeHankelDen (PowerSeries.mk c) n).coeff j| ≤ (n ! : ℤ) * M ^ n := by
  have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (hM 0)
  rw [coeff_padeHankelDen]
  split_ifs with hjn
  · rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul]
    have hsign :
        |(-1 : ℤ) ^ ((Fin.last n : ℕ) + ((⟨n - j, by omega⟩ : Fin (n + 1)) : ℕ))| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hsign, one_mul]
    refine abs_det_le_factorial_mul_pow _ fun p q ↦ ?_
    simp only [Matrix.submatrix_apply, PaperLib.NumberWall.hankelMatrix_apply, PowerSeries.coeff_mk]
    exact hM _
  · rw [abs_zero]
    positivity

/-- Coefficient norm bound for `PowerSeries.padeHankelNum (PowerSeries.mk c) n` over `ℤ`:
if `|c k| ≤ M` for all `k`, then every coefficient of `padeHankelNum (PowerSeries.mk c) n` has
absolute value at most `(n + 1) * n! * M ^ (n + 1)`. -/
theorem abs_coeff_padeHankelNum_le (c : ℕ → ℤ) {M : ℤ} (hM : ∀ k : ℕ, |c k| ≤ M)
    (n k : ℕ) :
    |(padeHankelNum (PowerSeries.mk c) n).coeff k| ≤
      ((n : ℤ) + 1) * (n ! : ℤ) * M ^ (n + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (hM 0)
  have hfac_nonneg : (0 : ℤ) ≤ (n ! : ℤ) * M ^ (n + 1) := by positivity
  rw [coeff_padeHankelNum]
  split_ifs with hkn
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (k + 1),
          |((padeHankelDen (PowerSeries.mk c) n : ℤ⟦X⟧)).coeff j *
            (PowerSeries.mk c).coeff (k - j)|
        ≤ ∑ _j ∈ Finset.range (k + 1), (n ! : ℤ) * M ^ (n + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Polynomial.coeff_coe, abs_mul, PowerSeries.coeff_mk, pow_succ, ← mul_assoc]
          exact mul_le_mul (abs_coeff_padeHankelDen_le c hM n j) (hM (k - j))
            (abs_nonneg _) (by positivity)
      _ = ((k : ℤ) + 1) * ((n ! : ℤ) * M ^ (n + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ((n : ℤ) + 1) * (n ! : ℤ) * M ^ (n + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ n + 1))
            hfac_nonneg
  · rw [abs_zero]
    positivity

end IntBounds

/-! ### 5. Concrete witnesses -/

section Witnesses

private lemma inv_one_sub_X_eq_mk :
    (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ = PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ) := by
  refine (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr ?_
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n <;> simp

/-- For `f = (1 - X)⁻¹` in `ℚ⟦X⟧`, the `1 × 1` Hankel determinant is `1`. -/
theorem hankelDet_inv_one_sub_X_one :
    PaperLib.NumberWall.hankelDet (fun k ↦ ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹).coeff k) 1 0 = 1 := by
  rw [inv_one_sub_X_eq_mk, PaperLib.NumberWall.hankelDet_def, Matrix.det_unique]
  simp

/-- The `[0/1]` Hankel denominator of `(1 - X)⁻¹` in `ℚ[X]` is `1 - X`. -/
theorem padeHankelDen_inv_one_sub_X_one :
    padeHankelDen (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ 1 = 1 - Polynomial.X := by
  rw [inv_one_sub_X_eq_mk, padeHankelDen_def, Fin.sum_univ_two]
  have hA : PaperLib.NumberWall.hankelMatrix
      (fun k ↦ (PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ)).coeff k) 2 0 =
      !![(1 : ℚ), 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, Matrix.adjugate_fin_two_of]
  ext k
  rcases k with _ | _ | k <;>
    simp [Polynomial.coeff_monomial, Polynomial.coeff_one, Polynomial.coeff_X]

/-- The `[0/1]` Hankel numerator of `(1 - X)⁻¹` in `ℚ[X]` is `1`. -/
theorem padeHankelNum_inv_one_sub_X_one :
    padeHankelNum (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ 1 = 1 := by
  rw [padeHankelNum_def, Finset.sum_range_one, padeHankelDen_inv_one_sub_X_one]
  have hc0 : (((1 - Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹).coeff 0 = 1 :=
    by
      rw [inv_one_sub_X_eq_mk, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul,
        one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, sub_zero]
  rw [hc0]
  simp

/-- Positive witness: `(1, 1 - X)` is a `[0/1]`-Padé approximant to `(1 - X)⁻¹` in `ℚ⟦X⟧`. -/
theorem isPadeApproximant_inv_one_sub_X_zero_one :
    IsPadeApproximant (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ 0 1 1 (1 - Polynomial.X) := by
  have h := isPadeApproximant_C_inv_mul_padeHankel (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ (n := 1) le_rfl
    (by rw [hankelDet_inv_one_sub_X_one]; exact one_ne_zero)
  simpa [hankelDet_inv_one_sub_X_one, padeHankelNum_inv_one_sub_X_one,
    padeHankelDen_inv_one_sub_X_one] using h

/-- For `f = (1 - X)⁻¹` in `ℚ⟦X⟧`, the `2 × 2` Hankel determinant vanishes identically. -/
theorem hankelDet_inv_one_sub_X_two :
    PaperLib.NumberWall.hankelDet (fun k ↦ ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹).coeff k) 2 0 = 0 := by
  rw [inv_one_sub_X_eq_mk, PaperLib.NumberWall.hankelDet_def, Matrix.det_fin_two]
  simp

/-- Negative witness: because `hankelDet (fun k ↦ ((1 - X)⁻¹).coeff k) 2 0 = 0`, the degree-`2`
Hankel polynomials `(padeHankelNum _ 2, padeHankelDen _ 2)` fail `IsPadeApproximant` at `0`. -/
theorem not_isPadeApproximant_padeHankel_inv_one_sub_X_two :
    ¬ IsPadeApproximant (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ 1 2
      (padeHankelNum (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ 2)
      (padeHankelDen (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ 2) := by
  intro h
  have hu := h.isUnit_coeff_zero
  rw [coeff_zero_padeHankelDen, hankelDet_inv_one_sub_X_two] at hu
  exact not_isUnit_zero hu

private lemma inv_one_sub_X_add_X_sq_eq_mk :
    (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ + PowerSeries.X ^ 2 =
      PowerSeries.mk fun k : ℕ ↦ if k = 2 then (2 : ℚ) else 1 := by
  rw [inv_one_sub_X_eq_mk]
  ext k
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

/-- Nonvanishing `2 × 2` Hankel determinant for `(1 - X)⁻¹ + X ^ 2`: `Δ₂ = 1`. -/
theorem hankelDet_inv_one_sub_X_add_X_sq_two :
    PaperLib.NumberWall.hankelDet
      (fun k ↦ ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ + PowerSeries.X ^ 2).coeff k) 2 0 = 1 := by
  rw [inv_one_sub_X_add_X_sq_eq_mk, PaperLib.NumberWall.hankelDet_def, Matrix.det_fin_two]
  norm_num

/-- Nonvanishing `3 × 3` Hankel determinant for `(1 - X)⁻¹ + X ^ 2`: `Δ₃ = -4`. -/
theorem hankelDet_inv_one_sub_X_add_X_sq_three :
    PaperLib.NumberWall.hankelDet
      (fun k ↦ ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ + PowerSeries.X ^ 2).coeff k) 3 0 = -4 := by
  rw [inv_one_sub_X_add_X_sq_eq_mk, PaperLib.NumberWall.hankelDet_def, Matrix.det_fin_three]
  norm_num

/-- Explicit degree-`2` Hankel denominator of `(1 - X)⁻¹ + X ^ 2`: `1 + X - 3 X ^ 2`. -/
theorem padeHankelDen_inv_one_sub_X_add_X_sq_two :
    padeHankelDen ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ + PowerSeries.X ^ 2) 2 =
      1 + Polynomial.X - 3 * Polynomial.X ^ 2 := by
  rw [inv_one_sub_X_add_X_sq_eq_mk, padeHankelDen_def, Fin.sum_univ_three]
  have hA : PaperLib.NumberWall.hankelMatrix
      (fun k ↦ (PowerSeries.mk fun m : ℕ ↦ if m = 2 then (2 : ℚ) else 1).coeff k) 3 0 =
      !![(1 : ℚ), 1, 2; 1, 2, 1; 2, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, Matrix.adjugate_fin_three_of]
  ext k
  rcases k with _ | _ | _ | k <;>
    norm_num [Polynomial.coeff_monomial, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]

/-- Explicit degree-`2` Hankel numerator of `(1 - X)⁻¹ + X ^ 2`: `1 + 2 X`. -/
theorem padeHankelNum_inv_one_sub_X_add_X_sq_two :
    padeHankelNum ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ + PowerSeries.X ^ 2) 2 =
      1 + 2 * Polynomial.X := by
  rw [padeHankelNum_def, Finset.sum_range_succ, Finset.sum_range_one,
    padeHankelDen_inv_one_sub_X_add_X_sq_two, inv_one_sub_X_add_X_sq_eq_mk]
  have hmul0 : (((1 + Polynomial.X - 3 * Polynomial.X ^ 2 : ℚ[X]) : ℚ⟦X⟧) *
      PowerSeries.mk fun k : ℕ ↦ if k = 2 then (2 : ℚ) else 1).coeff 0 = 1 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp
  have hmul1 : (((1 + Polynomial.X - 3 * Polynomial.X ^ 2 : ℚ[X]) : ℚ⟦X⟧) *
      PowerSeries.mk fun k : ℕ ↦ if k = 2 then (2 : ℚ) else 1).coeff 1 = 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, Polynomial.coeff_coe, Polynomial.coeff_coe,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    norm_num [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [hmul0, hmul1]
  ext k
  rcases k with _ | _ | k <;>
    simp [Polynomial.coeff_monomial, Polynomial.coeff_one, Polynomial.coeff_X]

/-- Concrete `[1/2]`-Padé approximant witness for `f = (1 - X)⁻¹ + X ^ 2` with nonzero
degree-`4` error `Δ₃ / Δ₂ = -4`. -/
theorem isPadeApproximant_inv_one_sub_X_add_X_sq_one_two :
    let f : ℚ⟦X⟧ := (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ + PowerSeries.X ^ 2
    let P : ℚ[X] := 1 + 2 * Polynomial.X
    let Q : ℚ[X] := 1 + Polynomial.X - 3 * Polynomial.X ^ 2
    IsPadeApproximant f 1 2 P Q ∧ (f - (P : ℚ⟦X⟧) * (Q : ℚ⟦X⟧)⁻¹).coeff 4 = -4 := by
  intro f P Q
  have hP : P = Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) 2 0)⁻¹ *
      padeHankelNum f 2 := by
    rw [hankelDet_inv_one_sub_X_add_X_sq_two, inv_one, map_one, one_mul,
      padeHankelNum_inv_one_sub_X_add_X_sq_two]
  have hQ : Q = Polynomial.C (PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) 2 0)⁻¹ *
      padeHankelDen f 2 := by
    rw [hankelDet_inv_one_sub_X_add_X_sq_two, inv_one, map_one, one_mul,
      padeHankelDen_inv_one_sub_X_add_X_sq_two]
  have hne : PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) 2 0 ≠ 0 := by
    rw [hankelDet_inv_one_sub_X_add_X_sq_two]
    exact one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [hP, hQ]
    simpa using isPadeApproximant_C_inv_mul_padeHankel f (n := 2) (by decide) hne
  · have herr := coeff_sub_padeHankel_mul_inv_two_mul f 2 hne
    rw [hankelDet_inv_one_sub_X_add_X_sq_two, hankelDet_inv_one_sub_X_add_X_sq_three,
      padeHankelNum_inv_one_sub_X_add_X_sq_two,
      padeHankelDen_inv_one_sub_X_add_X_sq_two] at herr
    simpa [P, Q] using herr

/-- All-orders nonvanishing Hankel witness over `ℚ`: the Chebyshev second-kind moment generating
series `∑ k, chebyshevUFunctional (X ^ k) X ^ k` has
`PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0` for every `n : ℕ`. -/
theorem exists_forall_hankelDet_ne_zero_rat :
    ∃ f : ℚ⟦X⟧, ∀ n : ℕ, PaperLib.NumberWall.hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0 := by
  let f : ℚ⟦X⟧ := PowerSeries.mk fun k ↦ PaperLib.Polynomial.chebyshevUFunctional (Polynomial.X ^ k)
  refine ⟨f, fun n ↦ ?_⟩
  have hmat : PaperLib.NumberWall.hankelMatrix (fun k ↦ f.coeff k) n 0 =
      PaperLib.Polynomial.hankelMatrix PaperLib.Polynomial.chebyshevUFunctional n := by
    ext p q
    simp [f, PaperLib.NumberWall.hankelMatrix_apply, PaperLib.Polynomial.hankelMatrix_apply]
  rw [PaperLib.NumberWall.hankelDet_def, hmat]
  exact PaperLib.Polynomial.isQuasiDefinite_chebyshevUFunctional.det_ne_zero n

/-- All-orders Padé existence witness over `ℚ`: there exists `f : ℚ⟦X⟧` admitting a normalized
`[(n - 1)/n]`-Padé approximant `(P, Q)` with `Q.coeff 0 = 1` for every `n ≥ 1`. -/
theorem exists_forall_isPadeApproximant_rat :
    ∃ f : ℚ⟦X⟧, ∀ n : ℕ, 1 ≤ n →
      ∃ P Q : ℚ[X], IsPadeApproximant f (n - 1) n P Q ∧ Q.coeff 0 = 1 := by
  obtain ⟨f, hf⟩ := exists_forall_hankelDet_ne_zero_rat
  refine ⟨f, fun n hn ↦ ?_⟩
  obtain ⟨P, Q, hP, hQ0, -⟩ := exists_isPadeApproximant_sub_one_of_hankelDet_ne_zero f hn (hf n)
  exact ⟨P, Q, hP, hQ0⟩

end Witnesses

end PowerSeries
