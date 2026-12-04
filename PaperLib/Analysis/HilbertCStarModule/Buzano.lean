/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Modular Buzano Inequality on Hilbert `C*`-Modules

This module proves the modular Buzano inequality of Khosravi, Drnovšek, and Moslehian for
Hilbert `C*`-modules (`CStarModule A E`) over unital and non-unital `C*`-algebras, together with
idempotent generalizations, spectral-order formulations, commutative specializations, equality on
unit elements, and a noncommutative sharpness counterexample showing why the factor order in the
`A`-valued inner-product product is essential.

In Mathlib's `CStarModule A E` convention, scalar action `a • y` is `A`-linear in the second
argument (`⟪x, a • y⟫_A = a * ⟪x, y⟫_A`) and conjugate-`A`-linear in the first
(`⟪a • x, y⟫_A = ⟪x, y⟫_A * star a`). When `⟪z, z⟫_A` is idempotent in `A` (in particular when
`⟪z, z⟫_A = 1` in a unital `C*`-algebra), the reflection `w ↦ (2 : ℝ) • (⟪z, w⟫_A • z) - w`
preserves the `A`-valued inner square `⟪w, w⟫_A` and hence is norm-preserving, yielding
`‖⟪z, x⟫_A * ⟪y, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2`.

## Main declarations

* `CStarModule.projection_smul_eq_self`, `CStarModule.inner_mul_projection_eq`: when `⟪z, z⟫_A`
  is idempotent in `A`, `⟪z, z⟫_A • z = z` and `⟪z, w⟫_A * ⟪z, z⟫_A = ⟪z, w⟫_A`.
* `CStarModule.inner_reflection_self_eq`, `CStarModule.norm_reflection_eq`: the Householder-type
  reflection `w ↦ (2 : ℝ) • (⟪z, w⟫_A • z) - w` preserves `⟪w, w⟫_A` and `‖w‖`.
* `CStarModule.norm_inner_mul_inner_le_of_isIdempotentElem`,
  `CStarModule.norm_inner_mul_inner_swap_le_of_isIdempotentElem`: modular Buzano inequality for
  any element `z` whose self-inner product `⟪z, z⟫_A` is idempotent.
* `CStarModule.norm_inner_mul_inner_le`, `CStarModule.norm_inner_mul_inner_swap_le`: modular
  Buzano inequality for unit-inner-product elements (`⟪z, z⟫_A = 1`).
* `CStarModule.norm_inner_mul_inner_comm_le`: commutative `C*`-algebra specialization bounding
  `‖⟪x, z⟫_A * ⟪z, y⟫_A‖`.
* `CStarModule.inner_mul_inner_star_le_algebraMap`: spectral-order square form of the modular
  Buzano inequality in `A`.
* `CStarModule.norm_inner_mul_inner_eq_self`: sharpness / equality at `x = y = z` when
  `⟪z, z⟫_A = 1` in a nontrivial unital `C*`-algebra.
* `CStarModule.exists_reversed_inner_mul_gt_buzano`: concrete noncommutative `2 × 2` matrix
  Hilbert `C*`-module witness showing that reversing the multiplication order to
  `⟪x, z⟫_A * ⟪z, y⟫_A` violates the Buzano bound (`1 > 1 / 2`).
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra WithCStarModule

namespace CStarModule

/-! ### Rank-One Idempotent Action and Isometric Reflection -/

section IdempotentBuzano

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- If `⟪z, z⟫_A` is idempotent in `A`, then `⟪z, z⟫_A • z = z`. -/
theorem projection_smul_eq_self {z : E} (hz : IsIdempotentElem ⟪z, z⟫_A) :
    ⟪z, z⟫_A • z = z := by
  rw [← sub_eq_zero, ← CStarModule.inner_self (A := A)]
  have hp_sa : star ⟪z, z⟫_A = ⟪z, z⟫_A := CStarModule.star_inner z z
  have hp2 : ⟪z, z⟫_A * ⟪z, z⟫_A = ⟪z, z⟫_A := hz
  calc ⟪⟪z, z⟫_A • z - z, ⟪z, z⟫_A • z - z⟫_A
      = ⟪z, z⟫_A * (⟪z, z⟫_A * star ⟪z, z⟫_A) - ⟪z, z⟫_A * ⟪z, z⟫_A
          - ⟪z, z⟫_A * star ⟪z, z⟫_A + ⟪z, z⟫_A := by
        simp only [inner_sub_right, inner_sub_left, inner_op_smul_right, inner_op_smul_left,
          mul_sub]
        abel
    _ = 0 := by
        rw [hp_sa, hp2, hp2]
        abel

/-- If `⟪z, z⟫_A` is idempotent in `A`, then `⟪z, w⟫_A * ⟪z, z⟫_A = ⟪z, w⟫_A` for every
`w : E`. -/
theorem inner_mul_projection_eq {z : E} (hz : IsIdempotentElem ⟪z, z⟫_A) (w : E) :
    ⟪z, w⟫_A * ⟪z, z⟫_A = ⟪z, w⟫_A := by
  calc ⟪z, w⟫_A * ⟪z, z⟫_A
      = ⟪z, w⟫_A * star ⟪z, z⟫_A := by rw [CStarModule.star_inner]
    _ = ⟪⟪z, z⟫_A • z, w⟫_A := (inner_op_smul_left (a := ⟪z, z⟫_A)).symm
    _ = ⟪z, w⟫_A := by rw [projection_smul_eq_self hz]

/-- For `z : E` with idempotent `⟪z, z⟫_A`, the Householder-type reflection
`w ↦ (2 : ℝ) • (⟪z, w⟫_A • z) - w` preserves the `A`-valued self-inner product `⟪w, w⟫_A`. -/
theorem inner_reflection_self_eq {z : E} (hz : IsIdempotentElem ⟪z, z⟫_A) (w : E) :
    ⟪(2 : ℝ) • (⟪z, w⟫_A • z) - w, (2 : ℝ) • (⟪z, w⟫_A • z) - w⟫_A = ⟪w, w⟫_A := by
  have hzw : ⟪z, w⟫_A * ⟪z, z⟫_A = ⟪z, w⟫_A := inner_mul_projection_eq hz w
  have h1 : ⟪⟪z, w⟫_A • z, ⟪z, w⟫_A • z⟫_A = ⟪z, w⟫_A * ⟪w, z⟫_A := by
    rw [inner_op_smul_right, inner_op_smul_left, ← mul_assoc, hzw, CStarModule.star_inner]
  have h2 : ⟪⟪z, w⟫_A • z, w⟫_A = ⟪z, w⟫_A * ⟪w, z⟫_A := by
    rw [inner_op_smul_left, CStarModule.star_inner]
  have h3 : ⟪w, ⟪z, w⟫_A • z⟫_A = ⟪z, w⟫_A * ⟪w, z⟫_A := inner_op_smul_right
  simp only [inner_sub_right, inner_sub_left, inner_smul_left_real, inner_smul_right_real,
    h1, h2, h3]
  module

/-- For `z : E` with idempotent `⟪z, z⟫_A`, the Householder-type reflection
`w ↦ (2 : ℝ) • (⟪z, w⟫_A • z) - w` is norm-preserving. -/
theorem norm_reflection_eq {z : E} (hz : IsIdempotentElem ⟪z, z⟫_A) (w : E) :
    ‖(2 : ℝ) • (⟪z, w⟫_A • z) - w‖ = ‖w‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := A) w,
    inner_reflection_self_eq hz w]

variable [StarOrderedRing A]

/-- **Modular Buzano inequality (idempotent form)**: if `⟪z, z⟫_A` is idempotent in `A`, then
`‖⟪z, x⟫_A * ⟪y, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2` for all `x y : E`. -/
theorem norm_inner_mul_inner_le_of_isIdempotentElem {z : E}
    (hz : IsIdempotentElem ⟪z, z⟫_A) (x y : E) :
    ‖⟪z, x⟫_A * ⟪y, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 := by
  set u : E := (2 : ℝ) • (⟪z, x⟫_A • z) - x
  have hid : (2 : ℝ) • (⟪z, x⟫_A * ⟪y, z⟫_A) = ⟪y, u⟫_A + ⟪y, x⟫_A := by
    simp only [u, inner_sub_right, inner_smul_right_real, inner_op_smul_right, sub_add_cancel]
  have hnorm_two : ‖(2 : ℝ) • (⟪z, x⟫_A * ⟪y, z⟫_A)‖ = 2 * ‖⟪z, x⟫_A * ⟪y, z⟫_A‖ := by
    rw [norm_smul, Real.norm_ofNat]
  have hnorm_yx : ‖⟪y, x⟫_A‖ = ‖⟪x, y⟫_A‖ := by
    rw [← CStarModule.star_inner x y, norm_star]
  have hcs : ‖⟪y, u⟫_A‖ ≤ ‖y‖ * ‖x‖ := by
    calc ‖⟪y, u⟫_A‖ ≤ ‖y‖ * ‖u‖ := CStarModule.norm_inner_le E
      _ = ‖y‖ * ‖x‖ := by rw [norm_reflection_eq hz x]
  have htri : 2 * ‖⟪z, x⟫_A * ⟪y, z⟫_A‖ ≤ ‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖ := by
    calc 2 * ‖⟪z, x⟫_A * ⟪y, z⟫_A‖
        = ‖⟪y, u⟫_A + ⟪y, x⟫_A‖ := by rw [← hnorm_two, hid]
      _ ≤ ‖⟪y, u⟫_A‖ + ‖⟪y, x⟫_A‖ := norm_add_le _ _
      _ ≤ ‖y‖ * ‖x‖ + ‖⟪x, y⟫_A‖ := by linarith [hcs, hnorm_yx]
      _ = ‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖ := by ring
  linarith

/-- **Modular Buzano inequality (swapped idempotent form)**: if `⟪z, z⟫_A` is idempotent in `A`,
then `‖⟪z, y⟫_A * ⟪x, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2` for all `x y : E`. -/
theorem norm_inner_mul_inner_swap_le_of_isIdempotentElem {z : E}
    (hz : IsIdempotentElem ⟪z, z⟫_A) (x y : E) :
    ‖⟪z, y⟫_A * ⟪x, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 := by
  have h := norm_inner_mul_inner_le_of_isIdempotentElem hz y x
  have hyx : ‖⟪y, x⟫_A‖ = ‖⟪x, y⟫_A‖ := by
    rw [← CStarModule.star_inner x y, norm_star]
  linarith [mul_comm ‖y‖ ‖x‖]

end IdempotentBuzano

/-! ### Unital, Spectral-Order, and Commutative Forms -/

section UnitalBuzano

variable {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- **Modular Buzano inequality** (Khosravi–Drnovšek–Moslehian): for any Hilbert `C*`-module `E`
over a unital `C*`-algebra `A` and any `x y z : E` with `⟪z, z⟫_A = 1`,
`‖⟪z, x⟫_A * ⟪y, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2`. -/
theorem norm_inner_mul_inner_le {z : E} (hz : ⟪z, z⟫_A = 1) (x y : E) :
    ‖⟪z, x⟫_A * ⟪y, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 := by
  refine norm_inner_mul_inner_le_of_isIdempotentElem ?_ x y
  rw [IsIdempotentElem, hz, mul_one]

/-- Swapped-factor modular Buzano inequality for `⟪z, z⟫_A = 1`:
`‖⟪z, y⟫_A * ⟪x, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2`. -/
theorem norm_inner_mul_inner_swap_le {z : E} (hz : ⟪z, z⟫_A = 1) (x y : E) :
    ‖⟪z, y⟫_A * ⟪x, z⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 := by
  refine norm_inner_mul_inner_swap_le_of_isIdempotentElem ?_ x y
  rw [IsIdempotentElem, hz, mul_one]

/-- Spectral-order square form of the modular Buzano inequality: for `⟪z, z⟫_A = 1`,
`(⟪z, x⟫_A * ⟪y, z⟫_A) * star (⟪z, x⟫_A * ⟪y, z⟫_A) ≤
  algebraMap ℝ A (((‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2) ^ 2)`. -/
theorem inner_mul_inner_star_le_algebraMap {z : E} (hz : ⟪z, z⟫_A = 1) (x y : E) :
    (⟪z, x⟫_A * ⟪y, z⟫_A) * star (⟪z, x⟫_A * ⟪y, z⟫_A) ≤
      algebraMap ℝ A (((‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2) ^ 2) := by
  set u : A := ⟪z, x⟫_A * ⟪y, z⟫_A
  have hle : ‖u‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 := norm_inner_mul_inner_le hz x y
  have hsq : ‖u‖ ^ 2 ≤ ((‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) hle 2
  have hmono : algebraMap ℝ A (‖u‖ ^ 2) ≤
      algebraMap ℝ A (((‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2) ^ 2) := by
    rw [← sub_nonneg, ← map_sub]
    exact algebraMap_nonneg A (sub_nonneg.mpr hsq)
  exact (CStarAlgebra.mul_star_le_algebraMap_norm_sq u).trans hmono

end UnitalBuzano

section UnitalEquality

variable {A E : Type*} [CStarAlgebra A] [PartialOrder A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- Equality in the modular Buzano inequality at `x = y = z` when `⟪z, z⟫_A = 1` in a nontrivial
unital `C*`-algebra: both sides equal `1`. -/
theorem norm_inner_mul_inner_eq_self [Nontrivial A] {z : E} (hz : ⟪z, z⟫_A = 1) :
    ‖⟪z, z⟫_A * ⟪z, z⟫_A‖ = (‖z‖ * ‖z‖ + ‖⟪z, z⟫_A‖) / 2 ∧
      ‖⟪z, z⟫_A * ⟪z, z⟫_A‖ = 1 := by
  have hz_norm : ‖z‖ = 1 := by
    rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A), hz, norm_one, Real.sqrt_one]
  rw [hz, mul_one, norm_one, hz_norm]
  constructor <;> norm_num

end UnitalEquality

section CommBuzano

variable {A E : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- Over a commutative unital `C*`-algebra `A`, the modular Buzano inequality holds in the
reversed-slot order `‖⟪x, z⟫_A * ⟪z, y⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2` whenever
`⟪z, z⟫_A = 1`. -/
theorem norm_inner_mul_inner_comm_le {z : E} (hz : ⟪z, z⟫_A = 1) (x y : E) :
    ‖⟪x, z⟫_A * ⟪z, y⟫_A‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 := by
  have hstar : star (⟪z, x⟫_A * ⟪y, z⟫_A) = ⟪x, z⟫_A * ⟪z, y⟫_A := by
    rw [star_mul, CStarModule.star_inner, CStarModule.star_inner, mul_comm]
  rw [← hstar, norm_star]
  exact norm_inner_mul_inner_le hz x y

end CommBuzano

/-! ### Sharpness of Factor Order Over Noncommutative `C*`-Algebras -/

section NoncommutativeSharpness

open scoped Matrix.Norms.L2Operator

private abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable local instance instPartialOrderMat2 : PartialOrder Mat2 :=
  CStarAlgebra.spectralOrder Mat2

private local instance instStarOrderedRingMat2 : StarOrderedRing Mat2 :=
  CStarAlgebra.spectralOrderedRing Mat2

/-- Over a noncommutative unital `C*`-algebra (witnessed by `E = M₂(ℂ) × M₂(ℂ)` as a complete
Hilbert `C*`-module over `A = M₂(ℂ)`), there exist `x y z : E` with `⟪z, z⟫_A = 1`, `‖x‖ = 1`,
`‖y‖ = 1`, and `⟪x, y⟫_A = 0` such that the reversed product satisfies
`‖⟪x, z⟫_A * ⟪z, y⟫_A‖ = 1 > 1 / 2 = (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2`. -/
theorem exists_reversed_inner_mul_gt_buzano :
    ∃ (A E : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (_ : SMul A E) (_ : CStarModule A E) (x y z : E),
      ⟪z, z⟫_A = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_A = 0 ∧
        ‖⟪x, z⟫_A * ⟪z, y⟫_A‖ = 1 ∧
        (‖x‖ * ‖y‖ + ‖⟪x, y⟫_A‖) / 2 < ‖⟪x, z⟫_A * ⟪z, y⟫_A‖ := by
  refine ⟨Mat2, C⋆ᵐᵒᵈ(Mat2, Mat2 × Mat2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let e00 : Mat2 := Matrix.single (0 : Fin 2) 0 1
  let e01 : Mat2 := Matrix.single (0 : Fin 2) 1 1
  let e10 : Mat2 := Matrix.single (1 : Fin 2) 0 1
  let e11 : Mat2 := Matrix.single (1 : Fin 2) 1 1
  have he00_star : star e00 = e00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, Matrix.single]
  have he10_star : star e10 = e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e10, e01, Matrix.single]
  have he01_star : star e01 = e10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e10, e01, Matrix.single]
  have he00_mul_e00 : e00 * e00 = e00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, Matrix.single, Matrix.mul_apply]
  have he10_mul_e01 : e10 * e01 = e11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e10, e01, e11, Matrix.single, Matrix.mul_apply]
  have he00_mul_e01 : e00 * e01 = e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, Matrix.single, Matrix.mul_apply]
  have he01_mul_e10 : e01 * e10 = e00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e00, Matrix.single, Matrix.mul_apply]
  have he00_add_e11 : e00 + e11 = (1 : Mat2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11, Matrix.single]
  have he00_ne : e00 ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [e00, Matrix.single] at h00
  have he00_norm : ‖e00‖ = 1 := by
    have hsq : ‖e00‖ * ‖e00‖ = ‖e00‖ := by
      calc ‖e00‖ * ‖e00‖ = ‖e00 * star e00‖ := CStarRing.norm_self_mul_star.symm
        _ = ‖e00‖ := by rw [he00_star, he00_mul_e00]
    have hpos : 0 < ‖e00‖ := norm_pos_iff.mpr he00_ne
    nlinarith
  have he01_norm : ‖e01‖ = 1 := by
    have hsq : ‖e01‖ * ‖e01‖ = 1 := by
      calc ‖e01‖ * ‖e01‖ = ‖e01 * star e01‖ := CStarRing.norm_self_mul_star.symm
        _ = ‖e00‖ := by rw [he01_star, he01_mul_e10]
        _ = 1 := he00_norm
    have hnn : 0 ≤ ‖e01‖ := norm_nonneg _
    nlinarith
  let x : C⋆ᵐᵒᵈ(Mat2, Mat2 × Mat2) := WithCStarModule.equiv Mat2 (Mat2 × Mat2) |>.symm (e00, 0)
  let y : C⋆ᵐᵒᵈ(Mat2, Mat2 × Mat2) := WithCStarModule.equiv Mat2 (Mat2 × Mat2) |>.symm (0, e00)
  let z : C⋆ᵐᵒᵈ(Mat2, Mat2 × Mat2) := WithCStarModule.equiv Mat2 (Mat2 × Mat2) |>.symm (e00, e10)
  have hzz : ⟪z, z⟫_Mat2 = 1 := by
    rw [WithCStarModule.prod_inner]
    change e00 * star e00 + e10 * star e10 = 1
    rw [he00_star, he00_mul_e00, he10_star, he10_mul_e01, he00_add_e11]
  have hxx : ⟪x, x⟫_Mat2 = e00 := by
    rw [WithCStarModule.prod_inner]
    change e00 * star e00 + 0 * star (0 : Mat2) = e00
    simp [he00_star, he00_mul_e00]
  have hyy : ⟪y, y⟫_Mat2 = e00 := by
    rw [WithCStarModule.prod_inner]
    change 0 * star (0 : Mat2) + e00 * star e00 = e00
    simp [he00_star, he00_mul_e00]
  have hx_norm : ‖x‖ = 1 := by
    rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Mat2), hxx, he00_norm, Real.sqrt_one]
  have hy_norm : ‖y‖ = 1 := by
    rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Mat2), hyy, he00_norm, Real.sqrt_one]
  have hxy : ⟪x, y⟫_Mat2 = 0 := by
    rw [WithCStarModule.prod_inner]
    change 0 * star e00 + e00 * star (0 : Mat2) = 0
    simp
  have hxz : ⟪x, z⟫_Mat2 = e00 := by
    rw [WithCStarModule.prod_inner]
    change e00 * star e00 + e10 * star (0 : Mat2) = e00
    simp [he00_star, he00_mul_e00]
  have hzy : ⟪z, y⟫_Mat2 = e01 := by
    rw [WithCStarModule.prod_inner]
    change 0 * star e00 + e00 * star e10 = e01
    simp [he10_star, he00_mul_e01]
  have hprod : ‖⟪x, z⟫_Mat2 * ⟪z, y⟫_Mat2‖ = 1 := by
    rw [hxz, hzy, he00_mul_e01, he01_norm]
  refine ⟨x, y, z, hzz, hx_norm, hy_norm, hxy, hprod, ?_⟩
  rw [hx_norm, hy_norm, hxy, norm_zero, hprod]
  norm_num

end NoncommutativeSharpness

end CStarModule
