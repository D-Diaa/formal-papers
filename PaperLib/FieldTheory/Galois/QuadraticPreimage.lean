/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Polynomial.Wronskian

import PaperLib.FieldTheory.Galois.GeometricMonodromy
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Quadratic Preimage Discriminants, Irreducibility Stability, and Fiber Products

This module develops the stability theory of quadratic rational preimage compositions
$\Phi_m(f; P, Q)$ (`Polynomial.homComp`), building on
`PaperLib.Dynamics.Polynomial.RationalIterate`,
`PaperLib.FieldTheory.Galois.GeometricMonodromy`, and
`TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot`. All results are proved unconditionally
under standard Lean axioms:

1. `PaperLib.Polynomial.quadDisc` and `PaperLib.Polynomial.quadPreimageDisc`: completing the
   square, quadratic irreducibility away from characteristic $2$, the homogenized Wronskian
   identity `homComp 2 (quadPreimageDisc P Q) P Q = (wronskian P Q) ^ 2`, and critical-value
   factorizations.
2. Non-monic irreducible `AdjoinRoot` norms
   (`PaperLib.AdjoinRoot.norm_algebraMap_sub_root_of_irreducible`) and critical-value norm
   products.
3. Stability criteria for irreducibility of `homComp f.natDegree f P Q` (`iff` away from
   characteristic $2$), even-cardinality root-fiber product identities, and rational realizations
   contrasting stem fields and splitting fields on $X^4 - 2$ over $\mathbb{Q}$.

## Main definitions

* `PaperLib.Polynomial.quadDisc`: the quadratic discriminant
  `f.coeff 1 ^ 2 - 4 * f.coeff 2 * f.coeff 0` of `f : R[X]`.
* `PaperLib.Polynomial.quadPreimageDisc`: the quadratic preimage discriminant polynomial
  $(p_1 - q_1 X)^2 - 4(p_2 - q_2 X)(p_0 - q_0 X) \in R[X]$.

## Main results

* `PaperLib.Polynomial.irreducible_of_natDegree_eq_two_iff_not_isSquare_quadDisc`,
  `PaperLib.Polynomial.homComp_quadPreimageDisc_eq_wronskian_sq`,
  `PaperLib.Polynomial.exists_quadPreimageDisc_eq_criticalValue_prod_of_finite_of_finite`,
  `PaperLib.Polynomial.exists_quadPreimageDisc_eq_criticalValue_prod_of_quadDisc_eq_zero`:
  quadratic irreducibility, homogenized Wronskian identity, and critical-value factorizations.
* `PaperLib.AdjoinRoot.norm_algebraMap_sub_root_of_irreducible`,
  `PaperLib.AdjoinRoot.norm_root_sub_algebraMap_of_irreducible`,
  `PaperLib.AdjoinRoot.norm_root_sub_algebraMap_of_irreducible_of_even`,
  `PaperLib.AdjoinRoot.norm_eval_quadPreimageDisc_mul_of_irreducible`: field norm formulas for
  linear and critical-value factors in `AdjoinRoot f`.
* `PaperLib.Polynomial.irreducible_homComp_of_not_isSquare_quadPreimageDisc`,
  `PaperLib.Polynomial.irreducible_homComp_iff_not_isSquare_quadPreimageDisc`,
  `PaperLib.Polynomial.irreducible_homComp_iff_of_two_le_natDegree`,
  `PaperLib.Polynomial.irreducible_homComp_of_not_isSquare_prod_quadPreimageDisc`,
  `PaperLib.Polynomial.forall_not_isSquare_quadPreimageDisc_of_not_isSquare_prod`: quadratic
  preimage irreducibility stability and even-fiber discriminant product bridges.
* `PaperLib.Polynomial.not_isSquare_neg_root_sq_X_pow_four_sub_two`,
  `PaperLib.Polynomial.isSquare_neg_sq_in_splittingField_X_pow_four_sub_two`: stem-vs-splitting
  dichotomy for $X^4 - 2$ over $\mathbb{Q}$.

## References

* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York, ISBN
  0-7167-1933-9, MR1009787.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. V--VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* R. W. K. Odoni, *The Galois theory of iterates and composites of polynomials*, Proc. London Math.
  Soc. (3) **51** (1985), 385--414.

## Tags

Galois theory, quadratic preimage, discriminant, Wronskian, irreducibility stability, adjoin root
-/

public section

open scoped Polynomial

/-! ### Quadratic discriminant and preimage discriminant polynomial -/

namespace PaperLib

namespace Polynomial

open _root_.Polynomial

section QuadraticDiscriminantAndWronskian

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L] [Algebra K L]

/-- The quadratic discriminant `f.coeff 1 ^ 2 - 4 * f.coeff 2 * f.coeff 0` of `f : R[X]`. -/
@[expose] def quadDisc (f : R[X]) : R := f.coeff 1 ^ 2 - 4 * f.coeff 2 * f.coeff 0

/-- `PaperLib.Polynomial.quadDisc f` agrees with `discrim (f.coeff 2) (f.coeff 1) (f.coeff 0)`. -/
@[simp, grind =] lemma quadDisc_eq_discrim (f : R[X]) :
    quadDisc f = discrim (f.coeff 2) (f.coeff 1) (f.coeff 0) := rfl

/-- Compatibility of `PaperLib.Polynomial.quadDisc` with `Polynomial.map`. -/
theorem map_quadDisc (φ : R →+* S) (f : R[X]) : φ (quadDisc f) = quadDisc (f.map φ) := by
  simp [discrim, map_ofNat]

/-- Scaling `f` by `C c` scales `PaperLib.Polynomial.quadDisc` by `c ^ 2`. -/
theorem quadDisc_C_mul (c : R) (f : R[X]) : quadDisc (C c * f) = c ^ 2 * quadDisc f := by
  simp only [quadDisc_eq_discrim, discrim, coeff_C_mul]; ring

private lemma eq_quad_of_natDegree_le_two {f : R[X]} (hf : f.natDegree ≤ 2) :
    f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, mul_one]; ring

private lemma eval_eq_of_natDegree_le_two {f : R[X]} (hf : f.natDegree ≤ 2) (x : R) :
    f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  conv_lhs => rw [eq_quad_of_natDegree_le_two hf]
  simp

/-- Completing-the-square identity `(2 * f_2 * x + f_1) ^ 2 = quadDisc f + 4 * f_2 * f(x)`. -/
lemma sq_two_mul_coeff_two_add_coeff_one {f : R[X]} (hf : f.natDegree ≤ 2) (x : R) :
    (2 * f.coeff 2 * x + f.coeff 1) ^ 2 = quadDisc f + 4 * f.coeff 2 * f.eval x := by
  rw [eval_eq_of_natDegree_le_two hf, quadDisc_eq_discrim, discrim]; ring

/-- If `f : R[X]` of `natDegree ≤ 2` has a root `x : R`, then `IsSquare (quadDisc f)`. -/
lemma isSquare_quadDisc_of_eval_eq_zero {f : R[X]} (hf : f.natDegree ≤ 2) {x : R}
    (hx : f.eval x = 0) : IsSquare (quadDisc f) := by
  refine ⟨2 * f.coeff 2 * x + f.coeff 1, ?_⟩
  have h := sq_two_mul_coeff_two_add_coeff_one hf x; rw [hx, mul_zero, add_zero, sq] at h
  exact h.symm

/-- Outside characteristic `2`, `f` (`natDegree ≤ 2`, `f_2 ≠ 0`) has a root iff `IsSquare` disc. -/
lemma exists_eval_eq_zero_iff_isSquare_quadDisc (hchar : ringChar K ≠ 2) {f : K[X]}
    (hf : f.natDegree ≤ 2) (hf2 : f.coeff 2 ≠ 0) :
    (∃ x : K, f.eval x = 0) ↔ IsSquare (quadDisc f) := by
  have : NeZero (2 : K) := ⟨Ring.two_ne_zero hchar⟩
  simpa only [eval_eq_of_natDegree_le_two hf, quadDisc_eq_discrim] using
    (splits_quadratic_iff_exists_root hf2).symm.trans splits_quadratic_iff_isSquare

/-- When `ringChar K ≠ 2` and `f.natDegree = 2`, `Irreducible f ↔ ¬ IsSquare (quadDisc f)`. -/
theorem irreducible_of_natDegree_eq_two_iff_not_isSquare_quadDisc (hchar : ringChar K ≠ 2)
    {f : K[X]} (hf : f.natDegree = 2) : Irreducible f ↔ ¬ IsSquare (quadDisc f) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hf2 : f.coeff 2 ≠ 0 := by rw [← hf, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf0
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem, ← exists_eval_eq_zero_iff_isSquare_quadDisc hchar hf.le hf2]
  simp [mem_roots hf0]

/-- Evaluating `homComp d p A B` at `x : S` when `aeval x B = 0` yields `p_d * (aeval x A) ^ d`. -/
lemma aeval_homComp_of_aeval_right_eq_zero [Algebra R S] (d : ℕ) (p A B : R[X]) {x : S}
    (hB : aeval x B = 0) :
    aeval x (homComp d p A B) = algebraMap R S (p.coeff d) * (aeval x A) ^ d := by
  rw [homComp_def, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi hid; rw [Finset.mem_range_succ_iff] at hi; simp [hB, zero_pow (by omega : d - i ≠ 0)]
  · simp

/-- Evaluating `homComp d p A B` at `x : L` when `p.natDegree ≤ d` and `aeval x B ≠ 0`. -/
lemma aeval_homComp_of_aeval_right_ne_zero [Algebra R L] {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d)
    (A B : R[X]) {x : L} (hB : aeval x B ≠ 0) :
    aeval x (homComp d p A B) = (aeval x B) ^ d * aeval (aeval x A / aeval x B) p := by
  conv_rhs => rw [p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hp)]
  rw [homComp_def, map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range_succ_iff] at hi
  simp only [aeval_monomial, map_mul, map_pow, aeval_C, div_pow]
  have hpow : (aeval x B) ^ d = (aeval x B) ^ i * (aeval x B) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have hdiv := mul_div_cancel₀ ((aeval x A) ^ i) (pow_ne_zero i hB)
  linear_combination algebraMap R L (p.coeff i) * (aeval x B) ^ (d - i) * hdiv.symm -
    algebraMap R L (p.coeff i) * ((aeval x A) ^ i / (aeval x B) ^ i) * hpow

/-- Preimage discriminant `(p_1 - q_1 X)^2 - 4 * (p_2 - q_2 X) * (p_0 - q_0 X) ∈ R[X]`. -/
@[expose] noncomputable def quadPreimageDisc (P Q : R[X]) : R[X] :=
  (C (P.coeff 1) - C (Q.coeff 1) * X) ^ 2 -
    4 * (C (P.coeff 2) - C (Q.coeff 2) * X) * (C (P.coeff 0) - C (Q.coeff 0) * X)

/-- Definitional unfolding of `PaperLib.Polynomial.quadPreimageDisc`. -/
@[grind =] lemma quadPreimageDisc_def (P Q : R[X]) :
    quadPreimageDisc P Q = (C (P.coeff 1) - C (Q.coeff 1) * X) ^ 2 -
      4 * (C (P.coeff 2) - C (Q.coeff 2) * X) * (C (P.coeff 0) - C (Q.coeff 0) * X) := rfl

/-- Compatibility of `PaperLib.Polynomial.quadPreimageDisc` with `Polynomial.map`. -/
theorem map_quadPreimageDisc (φ : R →+* S) (P Q : R[X]) :
    (quadPreimageDisc P Q).map φ = quadPreimageDisc (P.map φ) (Q.map φ) := by
  simp [quadPreimageDisc_def]

/-- Evaluating `quadPreimageDisc P Q` at `β : S` gives `quadDisc (P - β Q)`. -/
theorem aeval_quadPreimageDisc [Algebra R S] (P Q : R[X]) (β : S) :
    aeval β (quadPreimageDisc P Q) =
      quadDisc (P.map (algebraMap R S) - C β * Q.map (algebraMap R S)) := by
  simp only [quadPreimageDisc_def, discrim, map_sub, map_pow, map_mul, map_ofNat, aeval_C,
    aeval_X, quadDisc_eq_discrim, coeff_sub, coeff_map, coeff_C_mul]
  ring

/-- Evaluating `PaperLib.Polynomial.quadPreimageDisc P Q` at `0` recovers
`PaperLib.Polynomial.quadDisc P`. -/
@[simp, grind =] lemma eval_zero_quadPreimageDisc (P Q : R[X]) :
    (quadPreimageDisc P Q).eval 0 = quadDisc P := by simp [quadPreimageDisc_def, discrim]

/-- Constant coefficient of `PaperLib.Polynomial.quadPreimageDisc P Q` equals
`PaperLib.Polynomial.quadDisc P`. -/
@[simp, grind =] lemma coeff_zero_quadPreimageDisc (P Q : R[X]) :
    (quadPreimageDisc P Q).coeff 0 = quadDisc P := by
  rw [coeff_zero_eq_eval_zero, eval_zero_quadPreimageDisc]

private lemma quadPreimageDisc_expand (P Q : R[X]) : quadPreimageDisc P Q = C (quadDisc Q) * X ^ 2 +
      C (-2 * P.coeff 1 * Q.coeff 1 + 4 * P.coeff 2 * Q.coeff 0 + 4 * Q.coeff 2 * P.coeff 0) * X +
      C (quadDisc P) := by
  simp only [quadPreimageDisc_def, quadDisc_eq_discrim, discrim, C_sub, C_add, C_mul, C_pow, C_neg,
    C_ofNat]; ring

/-- The linear coefficient of `PaperLib.Polynomial.quadPreimageDisc P Q`. -/
lemma coeff_one_quadPreimageDisc (P Q : R[X]) : (quadPreimageDisc P Q).coeff 1 =
      -2 * P.coeff 1 * Q.coeff 1 + 4 * P.coeff 2 * Q.coeff 0 + 4 * Q.coeff 2 * P.coeff 0 := by
  rw [quadPreimageDisc_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Quadratic coefficient of `PaperLib.Polynomial.quadPreimageDisc P Q` equals
`PaperLib.Polynomial.quadDisc Q`. -/
@[simp, grind =] lemma coeff_two_quadPreimageDisc (P Q : R[X]) :
    (quadPreimageDisc P Q).coeff 2 = quadDisc Q := by
  rw [quadPreimageDisc_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

private lemma quadPreimageDisc_eq_quad (P Q : R[X]) : quadPreimageDisc P Q =
      C (quadDisc Q) * X ^ 2 + C ((quadPreimageDisc P Q).coeff 1) * X + C (quadDisc P) := by
  rw [coeff_one_quadPreimageDisc, ← quadPreimageDisc_expand]

/-- `(quadPreimageDisc P Q).natDegree ≤ 2` for all `P, Q : R[X]`. -/
lemma natDegree_quadPreimageDisc_le (P Q : R[X]) : (quadPreimageDisc P Q).natDegree ≤ 2 := by
  rw [quadPreimageDisc_eq_quad P Q]; compute_degree

/-- Quadratic expansion of `wronskian P Q = P * Q' - P' * Q` for `natDegree ≤ 2`. -/
lemma wronskian_eq_of_natDegree_le_two {P Q : R[X]} (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2) :
    wronskian P Q = C (P.coeff 1 * Q.coeff 2 - P.coeff 2 * Q.coeff 1) * X ^ 2 +
      C (2 * (P.coeff 0 * Q.coeff 2 - P.coeff 2 * Q.coeff 0)) * X +
      C (P.coeff 0 * Q.coeff 1 - P.coeff 1 * Q.coeff 0) := by
  have hP_eq := eq_quad_of_natDegree_le_two hP; have hQ_eq := eq_quad_of_natDegree_le_two hQ
  set p2 := P.coeff 2; set p1 := P.coeff 1; set p0 := P.coeff 0
  set q2 := Q.coeff 2; set q1 := Q.coeff 1; set q0 := Q.coeff 0; rw [wronskian, hP_eq, hQ_eq]
  simp only [sq, derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, add_zero,
    mul_one, C_sub, C_mul, C_ofNat]; ring

/-- Universal Wronskian identity `homComp 2 (quadPreimageDisc P Q) P Q = (wronskian P Q) ^ 2`. -/
theorem homComp_quadPreimageDisc_eq_wronskian_sq {P Q : R[X]}
    (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2) :
    homComp 2 (quadPreimageDisc P Q) P Q = (wronskian P Q) ^ 2 := by
  have hP_eq := eq_quad_of_natDegree_le_two hP; have hQ_eq := eq_quad_of_natDegree_le_two hQ
  rw [homComp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, coeff_zero_quadPreimageDisc, coeff_one_quadPreimageDisc,
    coeff_two_quadPreimageDisc, wronskian_eq_of_natDegree_le_two hP hQ]
  simp only [quadDisc_eq_discrim, discrim]
  set p2 := P.coeff 2; set p1 := P.coeff 1; set p0 := P.coeff 0
  set q2 := Q.coeff 2; set q1 := Q.coeff 1; set q0 := Q.coeff 0; rw [hP_eq, hQ_eq]
  simp only [C_sub, C_add, C_mul, C_pow, C_neg, C_ofNat]; ring

/-- Rational evaluation `(Q(a))^2 * Δ_{P,Q}(P(a)/Q(a)) = (W(P,Q)(a))^2` when `Q(a) ≠ 0`. -/
theorem mul_aeval_quadPreimageDisc_div_eq_aeval_wronskian_sq {P Q : K[X]}
    (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2) {a : L} (hQa : aeval a Q ≠ 0) :
    (aeval a Q) ^ 2 * aeval (aeval a P / aeval a Q) (quadPreimageDisc P Q) =
      (aeval a (wronskian P Q)) ^ 2 := by
  rw [← aeval_homComp_of_aeval_right_ne_zero (natDegree_quadPreimageDisc_le P Q) P Q hQa,
    homComp_quadPreimageDisc_eq_wronskian_sq hP hQ, map_pow]

/-- Critical-value polynomial factorization of `quadPreimageDisc P Q` when `v₁ ≠ v₂` are roots. -/
theorem map_quadPreimageDisc_eq_mul_X_sub_C_of_finite_of_finite {P Q : K[X]}
    (hΔ_ne : quadPreimageDisc P Q ≠ 0) {v₁ v₂ : L} (hv_ne : v₁ ≠ v₂)
    (hr1 : aeval v₁ (quadPreimageDisc P Q) = 0) (hr2 : aeval v₂ (quadPreimageDisc P Q) = 0) :
    (quadPreimageDisc P Q).map (algebraMap K L) =
      (X - C v₁) * (X - C v₂) * C (algebraMap K L (quadDisc Q)) := by
  set Δ := (quadPreimageDisc P Q).map (algebraMap K L)
  have hΔ0 : Δ ≠ 0 := _root_.Polynomial.map_ne_zero hΔ_ne
  have hd1 : X - C v₁ ∣ Δ := dvd_iff_isRoot.mpr (by simpa [Δ, aeval_def, eval_map] using hr1)
  have hd2 : X - C v₂ ∣ Δ := dvd_iff_isRoot.mpr (by simpa [Δ, aeval_def, eval_map] using hr2)
  obtain ⟨U, hU⟩ := (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hv_ne).isUnit).mul_dvd hd1 hd2
  have hU0 : U ≠ 0 := by rintro rfl; exact hΔ0 (by simpa using hU)
  have hΔ_deg : Δ.natDegree ≤ 2 := (natDegree_map _).trans_le (natDegree_quadPreimageDisc_le P Q)
  have hprod_deg : ((X - C v₁) * (X - C v₂)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero v₁) (X_sub_C_ne_zero v₂)]; simp
  have hU_deg : U.natDegree = 0 := by
    have := natDegree_mul (mul_ne_zero (X_sub_C_ne_zero v₁) (X_sub_C_ne_zero v₂)) hU0
    rw [← hU, hprod_deg] at this; omega
  rw [eq_C_of_natDegree_eq_zero hU_deg] at hU
  have hc2 : Δ.coeff 2 = U.coeff 0 := by
    rw [hU, show (X - C v₁) * (X - C v₂) * C (U.coeff 0) = C (U.coeff 0) * X ^ 2 -
      C (U.coeff 0 * (v₁ + v₂)) * X + C (U.coeff 0 * v₁ * v₂) by simp only [C_add, C_mul]; ring]
    simp
  rwa [← hc2, coeff_map, coeff_two_quadPreimageDisc] at hU

private lemma quadDisc_ne_zero_of_aeval_quadPreimageDisc_eq_zero_of_ne {P Q : K[X]}
    (hΔ_ne : quadPreimageDisc P Q ≠ 0) {v₁ v₂ : L} (hv_ne : v₁ ≠ v₂)
    (hr1 : aeval v₁ (quadPreimageDisc P Q) = 0) (hr2 : aeval v₂ (quadPreimageDisc P Q) = 0) :
    quadDisc Q ≠ 0 := fun h0 ↦ by
  have hfac := map_quadPreimageDisc_eq_mul_X_sub_C_of_finite_of_finite hΔ_ne hv_ne hr1 hr2
  rw [h0, map_zero, C_0, mul_zero] at hfac; exact _root_.Polynomial.map_ne_zero hΔ_ne hfac

/-- Critical-value evaluation in degree `2` (`v₁ ≠ v₂`). -/
theorem aeval_quadPreimageDisc_eq_quadDisc_mul_sub_mul_sub_of_ne {P Q : K[X]}
    (hΔ_ne : quadPreimageDisc P Q ≠ 0) {v₁ v₂ : L} (hv_ne : v₁ ≠ v₂)
    (hr1 : aeval v₁ (quadPreimageDisc P Q) = 0) (hr2 : aeval v₂ (quadPreimageDisc P Q) = 0)
    (β : L) :
    aeval β (quadPreimageDisc P Q) = algebraMap K L (quadDisc Q) * (v₁ - β) * (v₂ - β) := by
  have hev := congr_arg (eval β)
    (map_quadPreimageDisc_eq_mul_X_sub_C_of_finite_of_finite hΔ_ne hv_ne hr1 hr2)
  simp only [eval_map, ← aeval_def, eval_mul, eval_sub, eval_X, eval_C] at hev ⊢
  linear_combination hev

/-- Critical-value factorization in degree `2` (`v₁ ≠ v₂`). -/
theorem exists_quadPreimageDisc_eq_criticalValue_prod_of_finite_of_finite {P Q : K[X]}
    (hΔ_ne : quadPreimageDisc P Q ≠ 0) {v₁ v₂ : L} (hv_ne : v₁ ≠ v₂)
    (hr1 : aeval v₁ (quadPreimageDisc P Q) = 0) (hr2 : aeval v₂ (quadPreimageDisc P Q) = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ β : L,
      aeval β (quadPreimageDisc P Q) = algebraMap K L c * (v₁ - β) * (v₂ - β) :=
  ⟨quadDisc Q, quadDisc_ne_zero_of_aeval_quadPreimageDisc_eq_zero_of_ne hΔ_ne hv_ne hr1 hr2,
    aeval_quadPreimageDisc_eq_quadDisc_mul_sub_mul_sub_of_ne hΔ_ne hv_ne hr1 hr2⟩

private lemma neg_coeff_one_quadPreimageDisc_ne_zero_of_quadDisc_eq_zero {P Q : K[X]}
    (hΔ_ne : quadPreimageDisc P Q ≠ 0) (hqD : quadDisc Q = 0)
    {v : L} (hr : aeval v (quadPreimageDisc P Q) = 0) : -(quadPreimageDisc P Q).coeff 1 ≠ 0 := by
  set c₁ := (quadPreimageDisc P Q).coeff 1
  have hΔ_lin : quadPreimageDisc P Q = C c₁ * X + C (quadDisc P) := by
    rw [quadPreimageDisc_eq_quad P Q, hqD, C_0, zero_mul, zero_add]
  refine neg_ne_zero.mpr fun hc0 ↦ hΔ_ne ?_
  rw [hc0, C_0, zero_mul, zero_add] at hΔ_lin
  have hp0 : quadDisc P = 0 := by
    rwa [hΔ_lin, aeval_C, map_eq_zero_iff _ (RingHom.injective _)] at hr
  rwa [hp0, C_0] at hΔ_lin

/-- Critical-value evaluation in degree `1` (`quadDisc Q = 0`). -/
theorem aeval_quadPreimageDisc_eq_neg_coeff_one_mul_sub_of_quadDisc_eq_zero {P Q : K[X]}
    (hqD : quadDisc Q = 0) {v : L} (hr : aeval v (quadPreimageDisc P Q) = 0) (β : L) :
    aeval β (quadPreimageDisc P Q) =
      -algebraMap K L ((quadPreimageDisc P Q).coeff 1) * (v - β) := by
  set c₁ := (quadPreimageDisc P Q).coeff 1
  have hΔ_lin : quadPreimageDisc P Q = C c₁ * X + C (quadDisc P) := by
    rw [quadPreimageDisc_eq_quad P Q, hqD, C_0, zero_mul, zero_add]
  have hp_eq : algebraMap K L (quadDisc P) = -algebraMap K L c₁ * v := by
    rw [hΔ_lin, map_add, map_mul, aeval_C, aeval_X, aeval_C] at hr; linear_combination hr
  rw [hΔ_lin]; simp only [map_add, map_mul, aeval_C, aeval_X, hp_eq]; ring

/-- Critical-value factorization in degree `1` (`quadDisc Q = 0`). -/
theorem exists_quadPreimageDisc_eq_criticalValue_prod_of_quadDisc_eq_zero {P Q : K[X]}
    (hΔ_ne : quadPreimageDisc P Q ≠ 0) (hqD : quadDisc Q = 0)
    {v : L} (hr : aeval v (quadPreimageDisc P Q) = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ β : L, aeval β (quadPreimageDisc P Q) = algebraMap K L c * (v - β) :=
  ⟨-(quadPreimageDisc P Q).coeff 1,
    neg_coeff_one_quadPreimageDisc_ne_zero_of_quadDisc_eq_zero hΔ_ne hqD hr, fun β ↦ by
      rw [map_neg, aeval_quadPreimageDisc_eq_neg_coeff_one_mul_sub_of_quadDisc_eq_zero hqD hr β]⟩

end QuadraticDiscriminantAndWronskian

end Polynomial

/-! ### Non-monic irreducible `AdjoinRoot` field norm formulas -/

namespace AdjoinRoot

open _root_.AdjoinRoot

section NormFormulas

variable {K : Type*} [Field K] {f : K[X]}

private lemma finrank_adjoinRoot (hf : f ≠ 0) :
    Module.finrank K (_root_.AdjoinRoot f) = f.natDegree :=
  (_root_.AdjoinRoot.powerBasis hf).finrank.trans (_root_.AdjoinRoot.powerBasis_dim hf)

/-- For irreducible `f : K[X]` and `t : K`, `Algebra.norm K (t - root f) = f(t) / lc(f)`. -/
theorem norm_algebraMap_sub_root_of_irreducible (hf : Irreducible f) (t : K) :
    Algebra.norm K (algebraMap K (_root_.AdjoinRoot f) t - _root_.AdjoinRoot.root f) =
      f.eval t / f.leadingCoeff := by
  have : Fact (Irreducible f) := ⟨hf⟩
  let pb := _root_.AdjoinRoot.powerBasis hf.ne_zero
  have hgen : pb.gen = _root_.AdjoinRoot.root f := _root_.AdjoinRoot.powerBasis_gen hf.ne_zero
  have hchar : (Algebra.leftMulMatrix pb.basis pb.gen).charpoly =
      f * _root_.Polynomial.C f.leadingCoeff⁻¹ := by
    rw [charpoly_leftMulMatrix, hgen]; exact (minpoly.eq_of_irreducible hf (by simp)).symm
  rw [Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes]
  change (Matrix.scalar (Fin pb.dim) t - Algebra.leftMulMatrix pb.basis pb.gen).det = _
  rw [← Matrix.eval_charpoly, hchar, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    div_eq_mul_inv]

/-- Norm `Algebra.norm K (root f - t) = (-1) ^ f.natDegree * (f(t) / lc(f))` for irreducible `f`. -/
theorem norm_root_sub_algebraMap_of_irreducible (hf : Irreducible f) (t : K) :
    Algebra.norm K (_root_.AdjoinRoot.root f - algebraMap K (_root_.AdjoinRoot f) t) =
      (-1) ^ f.natDegree * (f.eval t / f.leadingCoeff) := by
  rw [show _root_.AdjoinRoot.root f - algebraMap K (_root_.AdjoinRoot f) t =
      algebraMap K (_root_.AdjoinRoot f) (-1) *
        (algebraMap K (_root_.AdjoinRoot f) t - _root_.AdjoinRoot.root f) by
      rw [map_neg, map_one, neg_one_mul, neg_sub],
    map_mul, Algebra.norm_algebraMap, finrank_adjoinRoot hf.ne_zero,
    norm_algebraMap_sub_root_of_irreducible hf]

/-- When `Even f.natDegree`, `Algebra.norm K (root f - t) = f(t) / lc(f)`. -/
theorem norm_root_sub_algebraMap_of_irreducible_of_even (hf : Irreducible f)
    (heven : Even f.natDegree) (t : K) :
    Algebra.norm K (_root_.AdjoinRoot.root f - algebraMap K (_root_.AdjoinRoot f) t) =
      f.eval t / f.leadingCoeff := by
  rw [norm_root_sub_algebraMap_of_irreducible hf, heven.neg_one_pow, one_mul]

/-- Norm of `c * (root f - v₁)` in `AdjoinRoot f`. -/
theorem norm_eval_quadPreimageDisc_of_irreducible (hf : Irreducible f) (c v₁ : K) :
    Algebra.norm K (algebraMap K (_root_.AdjoinRoot f) c *
      (_root_.AdjoinRoot.root f - algebraMap K (_root_.AdjoinRoot f) v₁)) =
      (-1) ^ f.natDegree * c ^ f.natDegree * (f.eval v₁ / f.leadingCoeff) := by
  rw [map_mul, Algebra.norm_algebraMap, finrank_adjoinRoot hf.ne_zero,
    norm_root_sub_algebraMap_of_irreducible hf]; ring

/-- Norm of `c * (v₁ - root f)` in `AdjoinRoot f`. -/
theorem norm_eval_quadPreimageDisc_sub_of_irreducible (hf : Irreducible f) (c v₁ : K) :
    Algebra.norm K (algebraMap K (_root_.AdjoinRoot f) c *
      (algebraMap K (_root_.AdjoinRoot f) v₁ - _root_.AdjoinRoot.root f)) =
      c ^ f.natDegree * (f.eval v₁ / f.leadingCoeff) := by
  rw [map_mul, Algebra.norm_algebraMap, finrank_adjoinRoot hf.ne_zero,
    norm_algebraMap_sub_root_of_irreducible hf]

/-- Norm of `c * (v₁ - root f) * (v₂ - root f)` in `AdjoinRoot f`. -/
theorem norm_eval_quadPreimageDisc_mul_of_irreducible (hf : Irreducible f) (c v₁ v₂ : K) :
    Algebra.norm K (algebraMap K (_root_.AdjoinRoot f) c *
      (algebraMap K (_root_.AdjoinRoot f) v₁ - _root_.AdjoinRoot.root f) *
      (algebraMap K (_root_.AdjoinRoot f) v₂ - _root_.AdjoinRoot.root f)) =
      c ^ f.natDegree * (f.eval v₁ * f.eval v₂ / f.leadingCoeff ^ 2) := by
  rw [map_mul, norm_eval_quadPreimageDisc_sub_of_irreducible hf,
    norm_algebraMap_sub_root_of_irreducible hf]; ring

/-- Non-squareness of `1 - root f` in `AdjoinRoot f` when `f(1) / lc(f)` is not a square in `K`. -/
theorem not_isSquare_one_sub_root_of_not_isSquare_div (hf : Irreducible f)
    (h1 : ¬ IsSquare (f.eval 1 / f.leadingCoeff)) :
    ¬ IsSquare (1 - _root_.AdjoinRoot.root f) :=
  fun hsq ↦ h1 <| (by simpa using norm_algebraMap_sub_root_of_irreducible hf 1 :
    Algebra.norm K (1 - _root_.AdjoinRoot.root f) = f.eval 1 / f.leadingCoeff) ▸
      hsq.map (Algebra.norm K)

end NormFormulas

end AdjoinRoot

/-! ### Stability criterion for irreducibility of quadratic preimages -/

namespace Polynomial

open _root_.Polynomial

section QuadraticPreimageStability

variable {R K E : Type*} [CommRing R] [Field K]

private lemma coeff_two_mul_homComp {P Q : R[X]} (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2)
    (m : ℕ) (f : R[X]) : (homComp m f P Q).coeff (2 * m) =
      ∑ i ∈ Finset.range (m + 1), f.coeff i * (P.coeff 2) ^ i * (Q.coeff 2) ^ (m - i) := by
  rw [homComp_def, finsetSum_coeff]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range_succ_iff] at hi
  have hpi : (P ^ i).natDegree ≤ i * 2 := natDegree_pow_le_of_le i hP
  have hqi : (Q ^ (m - i)).natDegree ≤ (m - i) * 2 := natDegree_pow_le_of_le (m - i) hQ
  rw [mul_assoc, coeff_C_mul, show 2 * m = i * 2 + (m - i) * 2 by omega,
    coeff_mul_add_eq_of_natDegree_le hpi hqi, coeff_pow_of_natDegree_le hP,
    coeff_pow_of_natDegree_le hQ, ← mul_assoc]

private lemma root_eq_algebraMap_of_eval_eq_zero {f : K[X]} (hf : Irreducible f) {r : K}
    (hev : f.eval r = 0) :
    f.natDegree = 1 ∧ _root_.AdjoinRoot.root f = algebraMap K (_root_.AdjoinRoot f) r := by
  have : Fact (Irreducible f) := ⟨hf⟩; obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hev
  have hu : IsUnit g := (hf.isUnit_or_isUnit hg).resolve_left (not_isUnit_X_sub_C r)
  have hg_deg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hf_deg : f.natDegree = 1 := by
    rw [hg, natDegree_mul (X_sub_C_ne_zero r) hu.ne_zero, natDegree_X_sub_C, hg_deg, add_zero]
  have hroot : aeval (_root_.AdjoinRoot.root f) ((X - C r) * g) = 0 := by rw [← hg]; simp
  rw [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero] at hroot
  have hg_ne : aeval (_root_.AdjoinRoot.root f) g ≠ 0 := by
    rw [eq_C_of_natDegree_eq_zero hg_deg, aeval_C, map_ne_zero_iff _ (RingHom.injective _)]
    exact fun h0 ↦ hu.ne_zero (by rw [eq_C_of_natDegree_eq_zero hg_deg, h0, C_0])
  exact ⟨hf_deg, sub_eq_zero.mp (hroot.resolve_right hg_ne)⟩

/-- Automatic nonvanishing of `P_2 - β Q_2` in `AdjoinRoot f` when `2 ≤ f.natDegree`. -/
lemma aeval_root_coeff_two_sub_ne_zero_of_two_le_natDegree {P Q f : K[X]}
    (h : IsRationalMapPair 2 P Q) (hf : Irreducible f) (hf_deg : 2 ≤ f.natDegree) :
    algebraMap K (_root_.AdjoinRoot f) (P.coeff 2) -
      _root_.AdjoinRoot.root f * algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0 := by
  have : Fact (Irreducible f) := ⟨hf⟩; intro h0
  by_cases hq2 : Q.coeff 2 = 0
  · rw [hq2, map_zero, mul_zero, sub_zero, map_eq_zero_iff _ (RingHom.injective _)] at h0
    exact h.coeff_ne_zero.resolve_right (not_not.mpr hq2) h0
  · have hq2_map : algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hq2
    have hroot :
        _root_.AdjoinRoot.root f = algebraMap K (_root_.AdjoinRoot f) (P.coeff 2 / Q.coeff 2) := by
      rw [map_div₀, eq_div_iff hq2_map]; linear_combination -h0
    have haev : aeval (_root_.AdjoinRoot.root f) f = 0 := by simp
    rw [hroot, aeval_algebraMap_apply, map_eq_zero_iff _ (RingHom.injective _),
      coe_aeval_eq_eval] at haev
    have hdeg1 := (root_eq_algebraMap_of_eval_eq_zero hf haev).1; omega

/-- Exact degree `2 * f.natDegree` of `homComp f.natDegree f P Q` when `P_2 - β Q_2 ≠ 0`. -/
lemma natDegree_homComp_two_of_sub_ne_zero {P Q f : K[X]} (h : IsRationalMapPair 2 P Q)
    (hf : Irreducible f) (hlead : algebraMap K (_root_.AdjoinRoot f) (P.coeff 2) -
      _root_.AdjoinRoot.root f * algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0) :
    (homComp f.natDegree f P Q).natDegree = 2 * f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩; set m := f.natDegree
  have hle : (homComp m f P Q).natDegree ≤ 2 * m := by
    simpa [mul_comm] using natDegree_homComp_le m f h.natDegree_left_le h.natDegree_right_le
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  rw [coeff_two_mul_homComp h.natDegree_left_le h.natDegree_right_le m f,
    show ∑ i ∈ Finset.range (m + 1), f.coeff i * (P.coeff 2) ^ i * (Q.coeff 2) ^ (m - i) =
      aeval (0 : K) (homComp m f (C (P.coeff 2)) (C (Q.coeff 2))) by simp [homComp_def]]
  by_cases hq2 : Q.coeff 2 = 0
  · rw [aeval_homComp_of_aeval_right_eq_zero m f _ _ (by simp [hq2])]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, aeval_C]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
      (pow_ne_zero m (h.coeff_ne_zero.resolve_right (not_not.mpr hq2)))
  · rw [aeval_homComp_of_aeval_right_ne_zero (le_refl m) (C (P.coeff 2)) (C (Q.coeff 2))
      (by simpa using hq2)]
    simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, coe_aeval_eq_eval]
    refine mul_ne_zero (pow_ne_zero m hq2) fun hev0 ↦ hlead ?_
    have hroot := (root_eq_algebraMap_of_eval_eq_zero hf hev0).2
    have hq2_map : algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hq2
    rw [hroot, map_div₀, div_mul_cancel₀ _ hq2_map, sub_self]

private lemma aeval_right_ne_zero_of_aeval_homComp_eq_zero [Field E] [Algebra K E]
    {P Q f : K[X]} (h : IsRationalMapPair 2 P Q) (hf0 : f ≠ 0)
    {α : E} (hFα : aeval α (homComp f.natDegree f P Q) = 0) : aeval α Q ≠ 0 := fun hq0 ↦ by
  have h1 := aeval_homComp_of_aeval_right_eq_zero f.natDegree f P Q hq0; rw [hFα] at h1
  have hfm : algebraMap K E (f.coeff f.natDegree) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr (leadingCoeff_ne_zero.mpr hf0)
  have hp0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1.symm).resolve_left hfm)
  exact (aeval_ne_zero_of_isCoprime h.isCoprime α).elim (· hp0) (· hq0)

private lemma aeval_div_eq_zero_of_aeval_homComp_eq_zero [Field E] [Algebra K E]
    {P Q f : K[X]} (h : IsRationalMapPair 2 P Q) (hf0 : f ≠ 0)
    {α : E} (hFα : aeval α (homComp f.natDegree f P Q) = 0) :
    aeval (aeval α P / aeval α Q) f = 0 := by
  have hqa := aeval_right_ne_zero_of_aeval_homComp_eq_zero h hf0 hFα
  have h1 := aeval_homComp_of_aeval_right_ne_zero (le_refl f.natDegree) P Q hqa; rw [hFα] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero f.natDegree hqa)

private lemma aeval_homComp_eq_zero_of_aeval_sub_mul_eq_zero [Field E] [Algebra K E]
    {P Q f : K[X]} (hcop : IsCoprime P Q) {β' α : E}
    (hfβ : aeval β' f = 0) (hrel : aeval α P - β' * aeval α Q = 0) :
    aeval α (homComp f.natDegree f P Q) = 0 := by
  have hqa : aeval α Q ≠ 0 := fun hq0 ↦ (aeval_ne_zero_of_isCoprime hcop α).elim
    (· (by rw [sub_eq_zero.mp hrel, hq0, mul_zero])) (· hq0)
  rw [aeval_homComp_of_aeval_right_ne_zero (le_refl f.natDegree) P Q hqa,
    (div_eq_iff hqa).mpr (sub_eq_zero.mp hrel), hfβ, mul_zero]

private lemma exists_irreducible_dvd_natDegree_le_of_not_irreducible {F : K[X]} {m : ℕ}
    (hm : 1 ≤ m) (hdeg : F.natDegree = 2 * m) (hred : ¬ Irreducible F) :
    ∃ g : K[X], Irreducible g ∧ g ∣ F ∧ g.natDegree ≤ m := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hdeg; omega
  have hF_nu : ¬ IsUnit F := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff, not_and_or, not_not] at hred; rcases hred with hu | hfac
  · exact False.elim (hF_nu hu)
  · push Not at hfac; obtain ⟨a, b, rfl, ha_nu, hb_nu⟩ := hfac
    have ha0 : a ≠ 0 := fun h0 ↦ hF0 (by simp [h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hF0 (by simp [h0])
    have hab := (natDegree_mul ha0 hb0).symm.trans hdeg
    have hpick : ∀ c : K[X], ¬ IsUnit c → c ≠ 0 → c ∣ a * b → c.natDegree ≤ m →
        ∃ g : K[X], Irreducible g ∧ g ∣ a * b ∧ g.natDegree ≤ m := fun c hnu hc0 hd hc_le ↦ by
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hc0
      exact ⟨g, hg_irr, dvd_trans hg_dvd hd,
        (_root_.Polynomial.natDegree_le_of_dvd hg_dvd hc0).trans hc_le⟩
    exact (le_total a.natDegree b.natDegree).elim
      (fun _ ↦ hpick a ha_nu ha0 (dvd_mul_right a b) (by omega))
      (fun _ ↦ hpick b hb_nu hb0 (dvd_mul_left b a) (by omega))

private lemma exists_aeval_sub_mul_eq_zero_in_adjoinRoot_of_irreducible_dvd
    {P Q f g : K[X]} (h : IsRationalMapPair 2 P Q) (hf : Irreducible f) (hg_irr : Irreducible g)
    (hg_dvd : g ∣ homComp f.natDegree f P Q) (hg_deg : g.natDegree ≤ f.natDegree) :
    ∃ α₀ : _root_.AdjoinRoot f, aeval α₀ P - _root_.AdjoinRoot.root f * aeval α₀ Q = 0 := by
  have : Fact (Irreducible f) := ⟨hf⟩; have : Fact (Irreducible g) := ⟨hg_irr⟩
  -- Step 1: lift `K[X]/(f) →ₐ[K] K[X]/(g)` sending `root f ↦ P(root g) / Q(root g)`
  set α := _root_.AdjoinRoot.root g
  have hFα : aeval α (homComp f.natDegree f P Q) = 0 := by
    rcases hg_dvd with ⟨u, hu⟩
    rw [hu, map_mul, _root_.AdjoinRoot.aeval_eq, _root_.AdjoinRoot.mk_self, zero_mul]
  have hqa := aeval_right_ne_zero_of_aeval_homComp_eq_zero h hf.ne_zero hFα
  let φ : _root_.AdjoinRoot f →ₐ[K] _root_.AdjoinRoot g :=
    _root_.AdjoinRoot.liftAlgHom f (Algebra.ofId K _) (aeval α P / aeval α Q) (by
      simpa [aeval_def] using aeval_div_eq_zero_of_aeval_homComp_eq_zero h hf.ne_zero hFα)
  -- Step 2: surjectivity from `deg g ≤ deg f` and injectivity of `φ`
  have : FiniteDimensional K (_root_.AdjoinRoot f) :=
    PowerBasis.finite (_root_.AdjoinRoot.powerBasis hf.ne_zero)
  have : FiniteDimensional K (_root_.AdjoinRoot g) :=
    PowerBasis.finite (_root_.AdjoinRoot.powerBasis hg_irr.ne_zero)
  have hfin_f := AdjoinRoot.finrank_adjoinRoot hf.ne_zero
  have hfin_g := AdjoinRoot.finrank_adjoinRoot hg_irr.ne_zero
  have hφ_inj : Function.Injective φ.toLinearMap := RingHom.injective φ.toRingHom
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hrange : LinearMap.range φ.toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hφ_inj).trans (by omega))
  -- Step 3: pull back `α` to a preimage `α₀ : AdjoinRoot f` satisfying `P(α₀) - root f * Q(α₀) = 0`
  obtain ⟨α₀, hα₀⟩ := LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top (x := α))
  refine ⟨α₀, (map_eq_zero_iff φ hφ_inj).mp ?_⟩
  rw [map_sub, map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply]
  change aeval (φ.toLinearMap α₀) P - φ (_root_.AdjoinRoot.root f) * aeval (φ.toLinearMap α₀) Q = 0
  rw [hα₀]; dsimp only [φ]
  rw [_root_.AdjoinRoot.liftAlgHom_root, div_mul_cancel₀ _ hqa, sub_self]

private lemma natDegree_map_sub_C_mul_map_le {P Q : K[X]} (h : IsRationalMapPair 2 P Q) (f : K[X]) :
    (P.map (algebraMap K (_root_.AdjoinRoot f)) -
      C (_root_.AdjoinRoot.root f) * Q.map (algebraMap K (_root_.AdjoinRoot f))).natDegree ≤ 2 :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans h.natDegree_left_le)
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans h.natDegree_right_le)))

private lemma eval_map_sub_C_mul_map (P Q f : K[X]) (α : _root_.AdjoinRoot f) :
    (P.map (algebraMap K (_root_.AdjoinRoot f)) -
      C (_root_.AdjoinRoot.root f) * Q.map (algebraMap K (_root_.AdjoinRoot f))).eval α =
      aeval α P - _root_.AdjoinRoot.root f * aeval α Q := by
  rw [eval_sub, eval_mul, eval_C, eval_map_algebraMap, eval_map_algebraMap]

/-- Sufficiency (arbitrary characteristic): `¬ IsSquare Δ_{P,Q}(root f)` implies irreducibility. -/
theorem irreducible_homComp_of_not_isSquare_quadPreimageDisc {P Q f : K[X]}
    (h : IsRationalMapPair 2 P Q) (hf : Irreducible f)
    (hlead : algebraMap K (_root_.AdjoinRoot f) (P.coeff 2) -
      _root_.AdjoinRoot.root f * algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0)
    (hnsq : ¬ IsSquare (aeval (_root_.AdjoinRoot.root f) (quadPreimageDisc P Q))) :
    Irreducible (homComp f.natDegree f P Q) := by
  have : Fact (Irreducible f) := ⟨hf⟩; by_contra hred
  obtain ⟨g, hg_irr, hg_dvd, hg_deg⟩ := exists_irreducible_dvd_natDegree_le_of_not_irreducible
    (Irreducible.natDegree_pos hf) (natDegree_homComp_two_of_sub_ne_zero h hf hlead) hred
  obtain ⟨α₀, hrel_f⟩ :=
    exists_aeval_sub_mul_eq_zero_in_adjoinRoot_of_irreducible_dvd h hf hg_irr hg_dvd hg_deg
  exact hnsq <| aeval_quadPreimageDisc P Q (_root_.AdjoinRoot.root f) ▸
    isSquare_quadDisc_of_eval_eq_zero (natDegree_map_sub_C_mul_map_le h f)
      ((eval_map_sub_C_mul_map P Q f α₀).trans hrel_f)

private lemma natDegree_minpoly_le_of_mem_adjoinRoot {f : K[X]} (hf : Irreducible f)
    (α : _root_.AdjoinRoot f) : (minpoly K α).natDegree ≤ f.natDegree := by
  let pb := _root_.AdjoinRoot.powerBasis hf.ne_zero
  have : FiniteDimensional K (_root_.AdjoinRoot f) := PowerBasis.finite pb
  have : Module.Free K (_root_.AdjoinRoot f) := Module.Free.of_basis pb.basis
  exact (minpoly.natDegree_le α).trans_eq (AdjoinRoot.finrank_adjoinRoot hf.ne_zero)

/-- Exact `iff` outside characteristic `2`: `Irreducible (homComp ...)` iff `¬ IsSquare Δ_{P,Q}`. -/
theorem irreducible_homComp_iff_not_isSquare_quadPreimageDisc (hchar : ringChar K ≠ 2)
    {P Q f : K[X]} (h : IsRationalMapPair 2 P Q) (hf : Irreducible f)
    (hlead : algebraMap K (_root_.AdjoinRoot f) (P.coeff 2) -
      _root_.AdjoinRoot.root f * algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0) :
    Irreducible (homComp f.natDegree f P Q) ↔
      ¬ IsSquare (aeval (_root_.AdjoinRoot.root f) (quadPreimageDisc P Q)) := by
  refine ⟨fun hF_irr hsq ↦ ?_, irreducible_homComp_of_not_isSquare_quadPreimageDisc h hf hlead⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have : FiniteDimensional K (_root_.AdjoinRoot f) :=
    PowerBasis.finite (_root_.AdjoinRoot.powerBasis hf.ne_zero)
  have hm : 1 ≤ f.natDegree := Irreducible.natDegree_pos hf; set F := homComp f.natDegree f P Q
  have hF_deg : F.natDegree = 2 * f.natDegree := natDegree_homComp_two_of_sub_ne_zero h hf hlead
  -- Step 1: extract a root `α : AdjoinRoot f` of `P(Y) - root f * Q(Y)` from `IsSquare Δ_{P,Q}`
  have hQβ_c2 : (P.map (algebraMap K (_root_.AdjoinRoot f)) -
      C (_root_.AdjoinRoot.root f) * Q.map (algebraMap K (_root_.AdjoinRoot f))).coeff 2 ≠ 0 := by
    simpa using hlead
  have hchar_f : ringChar (_root_.AdjoinRoot f) ≠ 2 :=
    Algebra.ringChar_eq K (_root_.AdjoinRoot f) ▸ hchar
  rw [aeval_quadPreimageDisc, ← exists_eval_eq_zero_iff_isSquare_quadDisc hchar_f
    (natDegree_map_sub_C_mul_map_le h f) hQβ_c2] at hsq
  obtain ⟨α, hα⟩ := hsq
  -- Step 2: `minpoly K α` divides `F` with degree `≤ f.natDegree < 2 * f.natDegree`
  have hFα : aeval α F = 0 := aeval_homComp_eq_zero_of_aeval_sub_mul_eq_zero h.isCoprime (by simp)
    ((eval_map_sub_C_mul_map P Q f α).symm.trans hα)
  have hmin_irr : Irreducible (minpoly K α) := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hmin_deg := natDegree_minpoly_le_of_mem_adjoinRoot hf α
  rcases minpoly.dvd K α hFα with ⟨u, hu⟩; rcases hF_irr.isUnit_or_isUnit hu with hu1 | hu2
  · exact hmin_irr.not_isUnit hu1
  · have hdeg_eq : F.natDegree = (minpoly K α).natDegree := by
      rw [hu, natDegree_mul hmin_irr.ne_zero hu2.ne_zero, natDegree_eq_zero_of_isUnit hu2, add_zero]
    omega

/-- Exact `iff` criterion when `ringChar K ≠ 2` and `2 ≤ f.natDegree`. -/
theorem irreducible_homComp_iff_of_two_le_natDegree
    (hchar : ringChar K ≠ 2) {P Q f : K[X]} (h : IsRationalMapPair 2 P Q) (hf : Irreducible f)
    (hf_deg : 2 ≤ f.natDegree) : Irreducible (homComp f.natDegree f P Q) ↔
      ¬ IsSquare (aeval (_root_.AdjoinRoot.root f) (quadPreimageDisc P Q)) :=
  irreducible_homComp_iff_not_isSquare_quadPreimageDisc hchar h hf
    (aeval_root_coeff_two_sub_ne_zero_of_two_le_natDegree h hf hf_deg)

/-- Extension-root sufficiency: `¬ IsSquare Δ_{P,Q}(β)` at a root `β : E` implies irreducibility. -/
theorem irreducible_homComp_of_not_isSquare_quadPreimageDisc_in_extension [Field E] [Algebra K E]
    {P Q f : K[X]} (h : IsRationalMapPair 2 P Q) (hf : Irreducible f)
    (hlead : algebraMap K (_root_.AdjoinRoot f) (P.coeff 2) -
      _root_.AdjoinRoot.root f * algebraMap K (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0)
    {β : E} (hβ : aeval β f = 0) (hnsq : ¬ IsSquare (aeval β (quadPreimageDisc P Q))) :
    Irreducible (homComp f.natDegree f P Q) := by
  refine irreducible_homComp_of_not_isSquare_quadPreimageDisc h hf hlead fun hsq ↦ hnsq ?_
  let φ : _root_.AdjoinRoot f →ₐ[K] E :=
    _root_.AdjoinRoot.liftAlgHom f (Algebra.ofId K E) β (by simpa [aeval_def] using hβ)
  have hφ : φ (aeval (_root_.AdjoinRoot.root f) (quadPreimageDisc P Q)) =
      aeval β (quadPreimageDisc P Q) := by
    rw [← aeval_algHom_apply, _root_.AdjoinRoot.liftAlgHom_root]
  exact hφ ▸ hsq.map φ.toMonoidHom

end QuadraticPreimageStability

/-! ### Even-cardinality root-fiber product identities -/

section EvenFiberProducts

private lemma isCoprime_X_sub_C_of_eval_ne_zero {E : Type*} [Field E] {P : E[X]} {a : E}
    (ha : P.eval a ≠ 0) : IsCoprime (X - C a) P := by
  obtain ⟨Q, hQ⟩ : X - C a ∣ P - C (P.eval a) := X_sub_C_dvd_sub_C_eval
  refine ⟨-C (P.eval a)⁻¹ * Q, C (P.eval a)⁻¹, ?_⟩
  have hsub : P - (X - C a) * Q = C (P.eval a) := by linear_combination hQ
  calc -C (P.eval a)⁻¹ * Q * (X - C a) + C (P.eval a)⁻¹ * P
      = C (P.eval a)⁻¹ * (P - (X - C a) * Q) := by ring
    _ = 1 := by rw [hsub, ← C_mul, inv_mul_cancel₀ ha, C_1]

private lemma prod_X_sub_C_dvd_of_injective {ι E : Type*} [Field E] {G : E[X]} {β : ι → E}
    (hβ_inj : Function.Injective β) (S : Finset ι) (hroot : ∀ x ∈ S, G.eval (β x) = 0) :
    (∏ x ∈ S, (X - C (β x))) ∣ G := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x₀ S₀ hx₀ ih =>
    rw [Finset.prod_insert hx₀]
    have hev_ne : (∏ x ∈ S₀, (X - C (β x))).eval (β x₀) ≠ 0 := by
      rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun x hx ↦ by
        rw [eval_sub, eval_X, eval_C, sub_ne_zero]; exact fun heq ↦ hx₀ (hβ_inj heq ▸ hx)
    exact (isCoprime_X_sub_C_of_eval_ne_zero hev_ne).mul_dvd
      (dvd_iff_isRoot.mpr (hroot x₀ (Finset.mem_insert_self x₀ S₀)))
      (ih fun x hx ↦ hroot x (Finset.mem_insert_of_mem hx))

variable {K₀ E ι : Type*} [Field K₀] [Field E] [Algebra K₀ E] [Fintype ι]

private lemma algebraMap_leadingCoeff_ne_zero {g : K₀[X]} (hg0 : g ≠ 0) :
    algebraMap K₀ E g.leadingCoeff ≠ 0 :=
  (map_ne_zero_iff _ (RingHom.injective _)).mpr (leadingCoeff_ne_zero.mpr hg0)

private lemma algebraMap_pow_div_leadingCoeff_ne_zero {g : K₀[X]} (hg0 : g ≠ 0) {c : K₀}
    (hc : c ≠ 0) (m : ℕ) : algebraMap K₀ E (c ^ m / g.leadingCoeff) ≠ 0 :=
  (map_ne_zero_iff _ (RingHom.injective _)).mpr
    (div_ne_zero (pow_ne_zero m hc) (leadingCoeff_ne_zero.mpr hg0))

/-- Complete linear factorization over an injective root family `β : ι → E` (`|ι| = deg g`). -/
theorem eq_C_leadingCoeff_mul_prod_of_injective_of_card_eq_natDegree {g : K₀[X]} (hg0 : g ≠ 0)
    (hcard : Fintype.card ι = g.natDegree) {β : ι → E} (hβ_inj : Function.Injective β)
    (hroot : ∀ x : ι, aeval (β x) g = 0) :
    g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)) := by
  classical
  set G := g.map (algebraMap K₀ E); set P := ∏ x : ι, (X - C (β x))
  have hG0 : G ≠ 0 := _root_.Polynomial.map_ne_zero hg0
  obtain ⟨U, hU⟩ : P ∣ G := prod_X_sub_C_dvd_of_injective hβ_inj Finset.univ fun x _ ↦ by
    simpa [G, eval_map, ← aeval_def] using hroot x
  have hP_mon : P.Monic := monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C (β x)
  have hP_deg : P.natDegree = g.natDegree := by
    dsimp only [P]; rw [natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C (β x)]; simp [hcard]
  have hU0 : U ≠ 0 := by rintro rfl; exact hG0 (by simpa using hU)
  have hU_deg : U.natDegree = 0 := by
    have := natDegree_mul hP_mon.ne_zero hU0
    rw [← hU, natDegree_map (algebraMap K₀ E), hP_deg] at this; omega
  have hU_eq : U = C (algebraMap K₀ E g.leadingCoeff) := by
    rw [eq_C_of_natDegree_eq_zero hU_deg]; have hlead := congr_arg leadingCoeff hU
    rw [leadingCoeff_mul, hP_mon.leadingCoeff, one_mul, show U.leadingCoeff = U.coeff 0 by
      rw [leadingCoeff, hU_deg], leadingCoeff_map (algebraMap K₀ E)] at hlead
    rw [← hlead]
  rw [hU, hU_eq, mul_comm]

private lemma prod_algebraMap_sub_eq_eval_div_leadingCoeff {g : K₀[X]} (hg0 : g ≠ 0) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) =
      C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x))) (v : K₀) :
    ∏ x : ι, (algebraMap K₀ E v - β x) = algebraMap K₀ E (g.eval v / g.leadingCoeff) := by
  have hev := congr_arg (eval (algebraMap K₀ E v)) hsplit
  rw [eval_map, ← aeval_def, aeval_algebraMap_apply, coe_aeval_eq_eval, eval_mul, eval_C,
    eval_prod] at hev
  simp only [eval_sub, eval_X, eval_C] at hev
  rw [map_div₀, eq_div_iff (algebraMap_leadingCoeff_ne_zero hg0), mul_comm]; exact hev.symm

private lemma prod_sub_algebraMap_eq_eval_div_leadingCoeff_of_card_eq_two_mul {g : K₀[X]}
    (hg0 : g ≠ 0) {m : ℕ} (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) =
      C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x))) (v : K₀) :
    ∏ x : ι, (β x - algebraMap K₀ E v) = algebraMap K₀ E (g.eval v / g.leadingCoeff) := by
  simp_rw [show ∀ x : ι, β x - algebraMap K₀ E v = (-1 : E) * (algebraMap K₀ E v - β x) from
      fun _ ↦ by ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, pow_mul,
    neg_one_sq, one_pow, one_mul, prod_algebraMap_sub_eq_eval_div_leadingCoeff hg0 hsplit v]

/-- Degree-`1` fiber product formula for `C c * (X - C v₁)` over an even-cardinality root fiber. -/
theorem prod_aeval_linear_sub_of_card_eq_two_mul {g : K₀[X]} (hg0 : g ≠ 0) {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)))
    (c v₁ : K₀) : ∏ x : ι, aeval (β x) (C c * (X - C v₁)) =
      algebraMap K₀ E (g.leadingCoeff * g.eval v₁) *
        (algebraMap K₀ E (c ^ m / g.leadingCoeff)) ^ 2 := by
  simp only [map_mul, map_sub, aeval_C, aeval_X, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, hcard,
    prod_sub_algebraMap_eq_eval_div_leadingCoeff_of_card_eq_two_mul hg0 hcard hsplit v₁, map_div₀,
    map_pow]
  rw [mul_comm 2 m, pow_mul]; field_simp [algebraMap_leadingCoeff_ne_zero (E := E) hg0]

/-- Degree-`1` fiber product formula for `C c * (C v₁ - X)` over an even-cardinality root fiber. -/
theorem prod_aeval_sub_linear_of_card_eq_two_mul {g : K₀[X]} (hg0 : g ≠ 0) {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)))
    (c v₁ : K₀) : ∏ x : ι, aeval (β x) (C c * (C v₁ - X)) =
      algebraMap K₀ E (g.leadingCoeff * g.eval v₁) *
        (algebraMap K₀ E (c ^ m / g.leadingCoeff)) ^ 2 := by
  simp_rw [show ∀ x : ι, aeval (β x) (C c * (C v₁ - X)) =
      (-1 : E) * aeval (β x) (C c * (X - C v₁)) from
      fun _ ↦ by simp only [map_mul, map_sub, aeval_C, aeval_X]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, pow_mul, neg_one_sq,
    one_pow, one_mul, prod_aeval_linear_sub_of_card_eq_two_mul hg0 hcard hsplit c v₁]

/-- Degree-`2` fiber product formula for `C c * (X - C v₁) * (X - C v₂)` over an even root fiber. -/
theorem prod_aeval_quad_of_card_eq_two_mul {g : K₀[X]} (hg0 : g ≠ 0) {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)))
    (c v₁ v₂ : K₀) : ∏ x : ι, aeval (β x) (C c * (X - C v₁) * (X - C v₂)) =
      algebraMap K₀ E (g.eval v₁ * g.eval v₂) * (algebraMap K₀ E (c ^ m / g.leadingCoeff)) ^ 2 := by
  simp only [map_mul, map_sub, aeval_C, aeval_X, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, hcard,
    prod_sub_algebraMap_eq_eval_div_leadingCoeff_of_card_eq_two_mul hg0 hcard hsplit v₁,
    prod_sub_algebraMap_eq_eval_div_leadingCoeff_of_card_eq_two_mul hg0 hcard hsplit v₂, map_div₀,
    map_pow]
  rw [mul_comm 2 m, pow_mul]; field_simp [algebraMap_leadingCoeff_ne_zero (E := E) hg0]

/-- Squareness `iff` for `∏ x, aeval (β x) (C c * (X - C v₁))` when `c ≠ 0`. -/
theorem isSquare_prod_aeval_linear_sub_iff {g : K₀[X]} (hg0 : g ≠ 0) {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)))
    {c : K₀} (hc : c ≠ 0) (v₁ : K₀) : IsSquare (∏ x : ι, aeval (β x) (C c * (X - C v₁))) ↔
      IsSquare (algebraMap K₀ E (g.leadingCoeff * g.eval v₁)) := by
  rw [prod_aeval_linear_sub_of_card_eq_two_mul hg0 hcard hsplit c v₁]
  exact _root_.isSquare_mul_sq_iff (algebraMap_pow_div_leadingCoeff_ne_zero hg0 hc m)

/-- Squareness `iff` for `∏ x, aeval (β x) (C c * (C v₁ - X))` when `c ≠ 0`. -/
theorem isSquare_prod_aeval_sub_linear_iff {g : K₀[X]} (hg0 : g ≠ 0) {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)))
    {c : K₀} (hc : c ≠ 0) (v₁ : K₀) : IsSquare (∏ x : ι, aeval (β x) (C c * (C v₁ - X))) ↔
      IsSquare (algebraMap K₀ E (g.leadingCoeff * g.eval v₁)) := by
  rw [prod_aeval_sub_linear_of_card_eq_two_mul hg0 hcard hsplit c v₁]
  exact _root_.isSquare_mul_sq_iff (algebraMap_pow_div_leadingCoeff_ne_zero hg0 hc m)

/-- Squareness `iff` for `∏ x, aeval (β x) (C c * (X - C v₁) * (X - C v₂))` when `c ≠ 0`. -/
theorem isSquare_prod_aeval_quad_iff {g : K₀[X]} (hg0 : g ≠ 0) {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {β : ι → E}
    (hsplit : g.map (algebraMap K₀ E) = C (algebraMap K₀ E g.leadingCoeff) * ∏ x : ι, (X - C (β x)))
    {c : K₀} (hc : c ≠ 0) (v₁ v₂ : K₀) :
    IsSquare (∏ x : ι, aeval (β x) (C c * (X - C v₁) * (X - C v₂))) ↔
      IsSquare (algebraMap K₀ E (g.eval v₁ * g.eval v₂)) := by
  rw [prod_aeval_quad_of_card_eq_two_mul hg0 hcard hsplit c v₁ v₂]
  exact _root_.isSquare_mul_sq_iff (algebraMap_pow_div_leadingCoeff_ne_zero hg0 hc m)

private lemma exists_root_not_isSquare_quadPreimageDisc_of_not_isSquare_prod
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {P Q : A[X]} {β : ι → B}
    (hnsq : ¬ IsSquare (∏ x : ι, aeval (β x) (quadPreimageDisc P Q))) :
    ∃ x : ι, ¬ IsSquare (aeval (β x) (quadPreimageDisc P Q)) := by
  by_contra! hall; choose r hr using hall
  exact hnsq ⟨∏ x : ι, r x, by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun x _ ↦ hr x⟩

/-- Irreducibility of `homComp` from non-squareness of the fiber discriminant product. -/
theorem irreducible_homComp_of_not_isSquare_prod_quadPreimageDisc {P Q f : K₀[X]}
    (hPQ : IsRationalMapPair 2 P Q) (hf : Irreducible f)
    (hlead : algebraMap K₀ (_root_.AdjoinRoot f) (P.coeff 2) -
      _root_.AdjoinRoot.root f * algebraMap K₀ (_root_.AdjoinRoot f) (Q.coeff 2) ≠ 0)
    {β : ι → E} (hroot : ∀ x : ι, aeval (β x) f = 0)
    (hnsq : ¬ IsSquare (∏ x : ι, aeval (β x) (quadPreimageDisc P Q))) :
    Irreducible (homComp f.natDegree f P Q) :=
  let ⟨x, hx⟩ := exists_root_not_isSquare_quadPreimageDisc_of_not_isSquare_prod hnsq
  irreducible_homComp_of_not_isSquare_quadPreimageDisc_in_extension hPQ hf hlead (hroot x) hx

/-- Bridge with `GeometricMonodromy`: non-squareness of the fiber product forces pointwise
non-squareness across the irreducible root fiber in a normal extension `E / K₀`. -/
theorem forall_not_isSquare_quadPreimageDisc_of_not_isSquare_prod {H : Type*} [Group H]
    [MulAction H ι] [Normal K₀ E] {f : K₀[X]} (hf : Irreducible f) {β : ι → E}
    (hβ_inj : Function.Injective β) (hroot : ∀ x : ι, aeval (β x) f = 0)
    {ρ : (E ≃ₐ[K₀] E) →* H} (hcompat : ∀ (σ : E ≃ₐ[K₀] E) (x : ι), β (ρ σ • x) = σ (β x))
    {P Q : K₀[X]} (hnsq : ¬ IsSquare (∏ x : ι, aeval (β x) (quadPreimageDisc P Q))) (x₀ : ι) :
    ¬ IsSquare (aeval (β x₀) (quadPreimageDisc P Q)) :=
  IntermediateField.not_isSquare_aeval_of_not_isSquare_prod hf hβ_inj hroot hcompat hnsq x₀

end EvenFiberProducts

/-! ### Explicit rational realizations and stem-vs.-splitting dichotomy on `X^4 - 2` -/

/-- `8 : ℚ` is not a square in `ℚ`. -/
theorem not_isSquare_eight_rat : ¬ IsSquare (8 : ℚ) := by
  rw [← Int.cast_ofNat 8, Rat.isSquare_intCast_iff]; rintro ⟨k, hk⟩
  exact (by decide : ∀ z : ZMod 3, z * z ≠ 8) (k : ZMod 3)
    (by simpa using (congr_arg (Int.cast : ℤ → ZMod 3) hk).symm)

/-- `X ^ 2 - C (2 : ℚ)` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_sq_sub_two : Irreducible (X ^ 2 - C (2 : ℚ) : ℚ[X]) := by
  rw [irreducible_of_natDegree_eq_two_iff_not_isSquare_quadDisc (by simp) (by compute_degree!)]
  exact (show quadDisc (X ^ 2 - C (2 : ℚ) : ℚ[X]) = 8 by simp [discrim]; norm_num) ▸
    not_isSquare_eight_rat

/-- `(X ^ 2, 1)` is a rational map pair of formal degree `2` over `ℚ`. -/
theorem isRationalMapPair_X_sq_one : IsRationalMapPair 2 (X ^ 2 : ℚ[X]) 1 := by
  rw [isRationalMapPair_iff]; exact ⟨Or.inr one_ne_zero, by simp, 0, 1, by ring⟩

/-- In `AdjoinRoot (X ^ 2 - C (2 : ℚ))`, `Δ_{X^2, 1}(root) = 4 * root` is not a square. -/
theorem not_isSquare_aeval_root_quadPreimageDisc_X_sq_one :
    ¬ IsSquare (aeval (_root_.AdjoinRoot.root (X ^ 2 - C (2 : ℚ) : ℚ[X]))
      (quadPreimageDisc (X ^ 2 : ℚ[X]) 1)) := by
  set g : ℚ[X] := X ^ 2 - C 2
  have hg_mon : g.Monic := by dsimp only [g]; monicity!
  set α := _root_.AdjoinRoot.root g
  have hα2 : α ^ 2 = 2 := by
    have hr : aeval α (X ^ 2 - C (2 : ℚ)) = 0 := by change aeval α g = 0; simp [α]
    rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] at hr; exact hr
  have haev : aeval α (quadPreimageDisc (X ^ 2 : ℚ[X]) 1) =
      (_root_.AdjoinRoot.of g 0 - α) ^ 3 * (_root_.AdjoinRoot.of g (-2) - α) *
        (_root_.AdjoinRoot.of g 2 - α) := by
    rw [show quadPreimageDisc (X ^ 2 : ℚ[X]) 1 = C 4 * X by
      simp [quadPreimageDisc_def, coeff_one, ← C_ofNat]]
    simp only [map_mul, map_ofNat, aeval_X, map_zero, map_neg]
    linear_combination (α ^ 3 - 2 * α) * hα2
  have hnorm : Algebra.norm ℚ (aeval α (quadPreimageDisc (X ^ 2 : ℚ[X]) 1)) = -32 := by
    rw [haev, map_mul, map_mul, map_pow, _root_.AdjoinRoot.norm_algebraMap_sub_root hg_mon 0,
      _root_.AdjoinRoot.norm_algebraMap_sub_root hg_mon (-2),
      _root_.AdjoinRoot.norm_algebraMap_sub_root hg_mon 2]
    simp only [g, eval_sub, eval_pow, eval_X, eval_C]
    norm_num
  intro hsq; obtain ⟨r, hr⟩ := hsq.map (Algebra.norm ℚ); rw [hnorm] at hr; nlinarith [sq_nonneg r]

private lemma homComp_X_sq_sub_two_X_sq_one :
    homComp 2 (X ^ 2 - C (2 : ℚ) : ℚ[X]) (X ^ 2 : ℚ[X]) 1 = X ^ 4 - C (2 : ℚ) := by
  rw [homComp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num; ring

private lemma monic_X_pow_four_sub_two : (X ^ 4 - C (2 : ℚ) : ℚ[X]).Monic := by monicity!

private lemma natDegree_X_pow_four_sub_two : (X ^ 4 - C (2 : ℚ) : ℚ[X]).natDegree = 4 := by
  compute_degree!

private lemma pow_four_eq_two_of_aeval_X_pow_four_sub_two_eq_zero {A : Type*} [CommRing A]
    [Algebra ℚ A] {β : A} (hβ : aeval β (X ^ 4 - C (2 : ℚ) : ℚ[X]) = 0) : β ^ 4 = 2 := by
  rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] at hβ; exact hβ

/-- `X ^ 4 - C (2 : ℚ)` is irreducible in `ℚ[X]` as `homComp 2 (X ^ 2 - 2) (X ^ 2) 1`. -/
theorem irreducible_X_pow_four_sub_two : Irreducible (X ^ 4 - C (2 : ℚ) : ℚ[X]) := by
  set g : ℚ[X] := X ^ 2 - C 2; have hg_irr : Irreducible g := irreducible_X_sq_sub_two
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hlead : algebraMap ℚ (_root_.AdjoinRoot g) ((X ^ 2 : ℚ[X]).coeff 2) -
      _root_.AdjoinRoot.root g * algebraMap ℚ (_root_.AdjoinRoot g) ((1 : ℚ[X]).coeff 2) ≠ 0 := by
    have : Fact (Irreducible g) := ⟨hg_irr⟩; simp [coeff_one]
  have hirr := irreducible_homComp_of_not_isSquare_quadPreimageDisc
    isRationalMapPair_X_sq_one hg_irr hlead not_isSquare_aeval_root_quadPreimageDisc_X_sq_one
  rwa [hg_deg, homComp_X_sq_sub_two_X_sq_one] at hirr

private lemma sq_sum_eq_of_pow_four_eq_two {A : Type*} [CommRing A] [Algebra ℚ A]
    {β : A} (hβ4 : β ^ 4 = 2) (c0 c1 c2 c3 : ℚ) :
    (algebraMap ℚ A c0 + algebraMap ℚ A c1 * β + algebraMap ℚ A c2 * β ^ 2 +
      algebraMap ℚ A c3 * β ^ 3) ^ 2 = algebraMap ℚ A (c0 ^ 2 + 4 * c1 * c3 + 2 * c2 ^ 2) +
      algebraMap ℚ A (2 * c0 * c1 + 4 * c2 * c3) * β +
      algebraMap ℚ A (2 * c0 * c2 + c1 ^ 2 + 2 * c3 ^ 2) * β ^ 2 +
      algebraMap ℚ A (2 * c0 * c3 + 2 * c1 * c2) * β ^ 3 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  linear_combination (2 * algebraMap ℚ A c1 * algebraMap ℚ A c3 + algebraMap ℚ A c2 ^ 2 +
    2 * algebraMap ℚ A c2 * algebraMap ℚ A c3 * β + algebraMap ℚ A c3 ^ 2 * β ^ 2) * hβ4

private lemma false_of_X_pow_four_sub_two_repr_eq {c0 c1 c2 c3 : ℚ}
    (hrepr0 : c0 ^ 2 + 4 * c1 * c3 + 2 * c2 ^ 2 = 0) (hrepr1 : 2 * c0 * c1 + 4 * c2 * c3 = 0)
    (hrepr2 : 2 * c0 * c2 + c1 ^ 2 + 2 * c3 ^ 2 = -1) (hrepr3 : 2 * c0 * c3 + 2 * c1 * c2 = 0) :
    False := by
  have h_id : c2 * (c1 ^ 2 - 2 * c3 ^ 2) = 0 := by
    linear_combination c1 / 2 * hrepr3 - c3 / 2 * hrepr1
  rcases mul_eq_zero.mp h_id with hc2 | hc13
  · rw [hc2] at hrepr2; nlinarith [sq_nonneg c1, sq_nonneg c3]
  · by_cases hc3 : c3 = 0
    · rw [hc3] at hrepr0 hrepr2; nlinarith [sq_nonneg (c0 + c2), sq_nonneg c2, sq_nonneg c1]
    · refine not_isSquare_eight_rat ⟨2 * c1 / c3, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc3 hc3)]; linear_combination -4 * hc13

/-- Stem-field dichotomy: `-(AdjoinRoot.root (X ^ 4 - 2)) ^ 2` is not a square over `ℚ`. -/
theorem not_isSquare_neg_root_sq_X_pow_four_sub_two :
    ¬ IsSquare (-(_root_.AdjoinRoot.root (X ^ 4 - C (2 : ℚ) : ℚ[X])) ^ 2) := by
  set f : ℚ[X] := X ^ 4 - C 2; have hf : Irreducible f := irreducible_X_pow_four_sub_two
  have : Fact (Irreducible f) := ⟨hf⟩; set β := _root_.AdjoinRoot.root f; rintro ⟨s, hs⟩
  have hβ4 : β ^ 4 = 2 :=
    pow_four_eq_two_of_aeval_X_pow_four_sub_two_eq_zero (by change aeval β f = 0; simp [β])
  -- Step 1: expand `s` in the power basis `{1, β, β ^ 2, β ^ 3}` of `AdjoinRoot (X ^ 4 - 2)`
  let pb := _root_.AdjoinRoot.powerBasis hf.ne_zero
  have hdim : pb.dim = 4 :=
    (_root_.AdjoinRoot.powerBasis_dim hf.ne_zero).trans natDegree_X_pow_four_sub_two
  set e := finCongr hdim.symm; set c : Fin 4 → ℚ := fun i ↦ pb.basis.repr s (e i)
  have hb (i : Fin 4) : pb.basis (e i) = β ^ (i : ℕ) := by
    have hgen : pb.gen = β := _root_.AdjoinRoot.powerBasis_gen hf.ne_zero
    simp [e, PowerBasis.basis_eq_pow, hgen]
  have hs_sum : s = algebraMap ℚ (_root_.AdjoinRoot f) (c 0) +
      algebraMap ℚ (_root_.AdjoinRoot f) (c 1) * β +
      algebraMap ℚ (_root_.AdjoinRoot f) (c 2) * β ^ 2 +
      algebraMap ℚ (_root_.AdjoinRoot f) (c 3) * β ^ 3 := by
    have hrepr := (pb.basis.sum_repr s).symm.trans
      (Equiv.sum_comp e fun j ↦ pb.basis.repr s j • pb.basis j).symm
    rw [Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3] at hrepr; simpa [Algebra.smul_def, c] using hrepr
  -- Step 2: equate coefficients of `s ^ 2 = -β ^ 2` along the power basis
  have hlin : (-1 : ℚ) • pb.basis (e 2) =
      (c 0 ^ 2 + 4 * c 1 * c 3 + 2 * c 2 ^ 2) • pb.basis (e 0) +
      (2 * c 0 * c 1 + 4 * c 2 * c 3) • pb.basis (e 1) +
      (2 * c 0 * c 2 + c 1 ^ 2 + 2 * c 3 ^ 2) • pb.basis (e 2) +
      (2 * c 0 * c 3 + 2 * c 1 * c 2) • pb.basis (e 3) := by
    rw [hb 0, hb 1, hb 2, hb 3, Fin.val_two, neg_one_smul, hs, ← sq, hs_sum,
      sq_sum_eq_of_pow_four_eq_two hβ4]
    simp [Algebra.smul_def]
  -- Step 3: derive a contradiction from the resulting rational quadratic system
  have hrepr (k : Fin 4) := congr_arg (fun x ↦ pb.basis.repr x (e k)) hlin
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    pb.basis.repr_self, Finsupp.single_apply, e.injective.eq_iff] at hrepr
  exact false_of_X_pow_four_sub_two_repr_eq (by simpa using (hrepr 0).symm)
    (by simpa using (hrepr 1).symm) (by simpa using (hrepr 2).symm) (by simpa using (hrepr 3).symm)

/-- Splitting dichotomy: `-β ^ 2` is a square in `E` whenever `X ^ 4 - 2` splits in `E`. -/
theorem isSquare_neg_sq_of_aeval_X_pow_four_sub_two_eq_zero {E : Type*} [Field E] [Algebra ℚ E]
    (hsplit : ((X ^ 4 - C (2 : ℚ) : ℚ[X]).map (algebraMap ℚ E)).Splits)
    {β : E} (hβ : aeval β (X ^ 4 - C (2 : ℚ) : ℚ[X]) = 0) : IsSquare (-β ^ 2) := by
  set f : ℚ[X] := X ^ 4 - C 2
  have hβ4 : β ^ 4 = 2 := pow_four_eq_two_of_aeval_X_pow_four_sub_two_eq_zero hβ
  set g : E[X] := X ^ 2 + C (β ^ 2)
  have h_dvd : g ∣ (f.map (algebraMap ℚ E)) := ⟨X ^ 2 - C (β ^ 2), by
    dsimp only [f, g]
    rw [_root_.Polynomial.map_sub, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
      _root_.Polynomial.map_C, map_ofNat (algebraMap ℚ E) 2,
      ← show (C (β ^ 2) : E[X]) ^ 2 = C 2 by rw [sq, ← C_mul, ← sq, ← pow_mul, hβ4]]
    ring⟩
  have hg_splits : g.Splits := hsplit.of_dvd
    ((_root_.Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr
      monic_X_pow_four_sub_two.ne_zero) h_dvd
  have hg_deg : g.degree ≠ 0 := by
    have hnat : g.natDegree = 2 := by dsimp only [g]; compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat)]; simp [hnat]
  obtain ⟨γ, hγ⟩ := hg_splits.exists_eval_eq_zero hg_deg
  dsimp only [g] at hγ; rw [eval_add, eval_pow, eval_X, eval_C] at hγ
  exact ⟨γ, by linear_combination -hγ⟩

/-- Existence of a root in `(X ^ 4 - C (2 : ℚ)).SplittingField`. -/
theorem exists_root_in_splittingField_X_pow_four_sub_two :
    ∃ β : (X ^ 4 - C (2 : ℚ)).SplittingField, aeval β (X ^ 4 - C (2 : ℚ)) = 0 := by
  set f : ℚ[X] := X ^ 4 - C 2
  have hf_deg : (f.map (algebraMap ℚ f.SplittingField)).degree ≠ 0 := by
    have hnat : (f.map (algebraMap ℚ f.SplittingField)).natDegree = 4 :=
      (natDegree_map _).trans natDegree_X_pow_four_sub_two
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat)]; simp [hnat]
  obtain ⟨β₀, hβ₀⟩ := (SplittingField.splits f).exists_eval_eq_zero hf_deg
  rw [eval_map, ← aeval_def] at hβ₀; exact ⟨β₀, hβ₀⟩

/-- In `(X ^ 4 - C (2 : ℚ)).SplittingField`, `-β ^ 2` is a square for every root `β`. -/
theorem isSquare_neg_sq_in_splittingField_X_pow_four_sub_two
    (β : (X ^ 4 - C (2 : ℚ)).SplittingField) (hβ : aeval β (X ^ 4 - C (2 : ℚ)) = 0) :
    IsSquare (-β ^ 2) :=
  isSquare_neg_sq_of_aeval_X_pow_four_sub_two_eq_zero
    (SplittingField.splits (X ^ 4 - C (2 : ℚ))) hβ

end Polynomial

end PaperLib
