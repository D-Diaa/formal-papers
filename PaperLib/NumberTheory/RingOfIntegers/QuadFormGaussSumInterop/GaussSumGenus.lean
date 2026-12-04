/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaussSum.QuadraticForm
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GaussSum
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Binary Quadratic Form Gram Matrices, Orthogonal Block Gauss Characters, and Mod-p Genus Counts

This module bridges integral binary quadratic forms (`TauCeti.BinaryQuadraticForm`) with the
finite-field symmetric-matrix Gauss sum, punctured Galois sum, and affine-shift fiber count
framework (`PaperLib.NumberTheory.GaussSum.QuadraticForm`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.RingOfIntegers.GaussSumGenus.gramMatrixTwo`: integral twice-Gram matrix
  `!![2 * f.a, f.b; f.b, 2 * f.c]` over any commutative ring `R`, avoiding division by `2`.
* `PaperLib.NumberTheory.RingOfIntegers.GaussSumGenus.gramMatrix`: field Gram matrix
  `!![f.a, 2⁻¹ * f.b; 2⁻¹ * f.b, f.c]` over any field `F`.
* `PaperLib.NumberTheory.RingOfIntegers.GaussSumGenus.gramMatrixMod`: prime-field reduction
  modulo `p` of an integral binary quadratic form's Gram matrix over `ZMod p`.
* `PaperLib.NumberTheory.RingOfIntegers.GaussSumGenus.modRepCount`: number of pairs
  `v : Fin 2 → ZMod p` representing `t : ZMod p` by an integral binary quadratic form `f` mod `p`.

## Main results

* `det_gramMatrixTwo`, `dotProduct_gramMatrixTwo_mulVec`, `gramMatrixTwo_smul`,
  `gramMatrixTwo_map`, `two_smul_gramMatrix`, `det_gramMatrix`, `gramMatrix_smul`,
  `gramMatrix_reflected`: algebraic, congruence, reflection, and base-change identities for
  twice-Gram and field Gram matrices.
* `det_gramMatrixMod_ne_zero_iff`, `rank_gramMatrixMod_eq_two_of_not_dvd`,
  `rank_gramMatrixMod_eq_zero_iff`, `rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_content`,
  `diagQuadChar_gramMatrixMod_eq_legendreSym`: rank stratification and diagonal quadratic
  character of `gramMatrixMod p f`.
* `diagQuadChar_multiplicative_orthSum`, `diagQuadChar_gramMatrixMod_orthSum`: orthogonal block
  multiplicativity of `Matrix.IsSymm.diagQuadChar` for arbitrary finite index types and ranks over
  any odd finite field.
* `puncturedQuadGaussSum_congr_isUnit`, `sum_stdAddChar_binaryForm_eq_legendreSym_mul`,
  `binaryForm_puncturedGaussSum_evaluation`,
  `binaryForm_puncturedGaussSum_of_dvd_discrim_of_not_dvd_content`: congruence invariance, exact
  nondegenerate evaluation, and rank-`1` vanishing of punctured binary quadratic Gauss sums.
* `modRepCount_smul`, `modRepCount_reflected`, `modRepCount_eq_of_not_dvd_discrim`,
  `countAffineShift_gramMatrixMod_eq_modRepCount`, `modRepCount_eq_of_discrim_eq`,
  `puncturedQuadGaussSum_eq_of_discrim_eq`: exact mod-`p` representation counts, affine-shift
  fiber bridge, and genus-level invariance modulo odd primes.

## References

* D. A. Cox, *Primes of the Form $x^2 + n y^2$*, 2nd ed., Wiley, 2013,
  `doi:10.1002/9781118400722`, ISBN 9781118400722.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Springer, 1990, `doi:10.1007/978-1-4757-2103-4`, ISBN 0-387-97329-X.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993,
  `doi:10.1007/978-3-662-02945-9`.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Springer, 1980,
  `doi:10.1007/978-1-4757-5927-3`, ISBN 9781475759297.

## Tags

binary quadratic form, Gram matrix, quadratic Gauss sum, Legendre symbol, genus
-/

public section

namespace PaperLib.NumberTheory.RingOfIntegers.GaussSumGenus

open Finset Matrix TauCeti
open scoped MatrixGroups

private lemma zmod_ne_two_of_invertible {p : ℕ} [Fact p.Prime] [Invertible (2 : ZMod p)] :
    p ≠ 2 := by
  intro h2
  subst h2
  have h0 : (2 : ZMod 2) = 0 := rfl
  have h1 := mul_invOf_self (2 : ZMod 2)
  conv_lhs at h1 => lhs; rw [h0]
  rw [zero_mul] at h1
  exact zero_ne_one h1

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  exact Ring.two_ne_zero hchar

private lemma zmod_ringChar_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

private lemma sl2_coe_isUnit {R : Type*} [CommRing R] (γ : SL(2, R)) :
    IsUnit (γ : Matrix (Fin 2) (Fin 2) R) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [γ.det_coe]; exact isUnit_one)

private lemma diag_one_neg_one_isUnit {R : Type*} [CommRing R] :
    IsUnit (Matrix.diagonal ![(1 : R), -1]) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp)

private lemma mulVec_bijective_of_isUnit {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι R} (hQ : IsUnit Q) : Function.Bijective Q.mulVec := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  exact Function.bijective_iff_has_inverse.mpr ⟨(Q⁻¹).mulVec,
    fun x ↦ by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec],
    fun y ↦ by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mulVec]⟩

/-! ### 1. Gram Matrix API (Integral Twice-Gram & Field Gram) -/

section GramMatrixTwo

variable {R : Type*} [CommRing R]

/-- Integral twice-Gram matrix `!![2 * f.a, f.b; f.b, 2 * f.c]` attached to a binary quadratic
form `f` over any commutative ring `R`, avoiding division by `2`. -/
def gramMatrixTwo (f : BinaryQuadraticForm R) : Matrix (Fin 2) (Fin 2) R :=
  !![2 * f.a, f.b; f.b, 2 * f.c]

/-- Defining matrix formula for `gramMatrixTwo`. -/
theorem gramMatrixTwo_def (f : BinaryQuadraticForm R) :
    gramMatrixTwo f = !![2 * f.a, f.b; f.b, 2 * f.c] := by rfl

/-- Entry `(0, 0)` of `gramMatrixTwo f` is `2 * f.a`. -/
@[simp]
theorem gramMatrixTwo_zero_zero (f : BinaryQuadraticForm R) :
    gramMatrixTwo f 0 0 = 2 * f.a := by rfl

/-- Entry `(0, 1)` of `gramMatrixTwo f` is `f.b`. -/
@[simp]
theorem gramMatrixTwo_zero_one (f : BinaryQuadraticForm R) :
    gramMatrixTwo f 0 1 = f.b := by rfl

/-- Entry `(1, 0)` of `gramMatrixTwo f` is `f.b`. -/
@[simp]
theorem gramMatrixTwo_one_zero (f : BinaryQuadraticForm R) :
    gramMatrixTwo f 1 0 = f.b := by rfl

/-- Entry `(1, 1)` of `gramMatrixTwo f` is `2 * f.c`. -/
@[simp]
theorem gramMatrixTwo_one_one (f : BinaryQuadraticForm R) :
    gramMatrixTwo f 1 1 = 2 * f.c := by rfl

/-- `gramMatrixTwo f` is symmetric over any commutative ring `R`. -/
theorem gramMatrixTwo_isSymm (f : BinaryQuadraticForm R) : (gramMatrixTwo f).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `gramMatrixTwo f` is `-f.discrim`. -/
theorem det_gramMatrixTwo (f : BinaryQuadraticForm R) :
    (gramMatrixTwo f).det = -f.discrim := by
  rw [gramMatrixTwo_def, Matrix.det_fin_two_of, BinaryQuadraticForm.discrim_def, discrim]
  ring

/-- Quadratic evaluation of `gramMatrixTwo f` at `![x, y]` equals `2 * f.eval x y`. -/
theorem dotProduct_gramMatrixTwo_mulVec (f : BinaryQuadraticForm R) (x y : R) :
    ![x, y] ⬝ᵥ gramMatrixTwo f *ᵥ ![x, y] = 2 * f.eval x y := by
  simp only [gramMatrixTwo_def, BinaryQuadraticForm.eval_def, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  ring

/-- Quadratic evaluation of `gramMatrixTwo f` at any `v : Fin 2 → R` equals
`2 * f.eval (v 0) (v 1)`. -/
theorem vec_dotProduct_gramMatrixTwo_mulVec (f : BinaryQuadraticForm R) (v : Fin 2 → R) :
    v ⬝ᵥ gramMatrixTwo f *ᵥ v = 2 * f.eval (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact dotProduct_gramMatrixTwo_mulVec f (v 0) (v 1)

/-- Compatibility of `gramMatrixTwo` with the left action of `SL(2, R)` via congruence by `γ⁻¹`. -/
theorem gramMatrixTwo_smul (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    gramMatrixTwo (γ • f) =
      ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)ᵀ * gramMatrixTwo f *
        ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  simp only [gramMatrixTwo_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, BinaryQuadraticForm.smul_a, BinaryQuadraticForm.smul_b,
      BinaryQuadraticForm.smul_c] <;>
    ring

/-- Reflection of `f` acts on `gramMatrixTwo` by congruence with `diag(1, -1)`. -/
theorem gramMatrixTwo_reflected (f : BinaryQuadraticForm R) :
    gramMatrixTwo f.reflected =
      (Matrix.diagonal ![(1 : R), -1])ᵀ * gramMatrixTwo f * Matrix.diagonal ![(1 : R), -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrixTwo_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Base change along a ring homomorphism `φ : R →+* S` commutes with `gramMatrixTwo`. -/
theorem gramMatrixTwo_map {S : Type*} [CommRing S] (φ : R →+* S) (f : BinaryQuadraticForm R) :
    gramMatrixTwo (f.map φ) = (gramMatrixTwo f).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrixTwo_def, BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
      BinaryQuadraticForm.map_c, map_ofNat]

end GramMatrixTwo

section GramMatrixField

variable {F : Type*} [Field F]

/-- Field Gram matrix `!![f.a, (2 : F)⁻¹ * f.b; (2 : F)⁻¹ * f.b, f.c]` of a binary quadratic
form `f` over a field `F`. -/
def gramMatrix (f : BinaryQuadraticForm F) : Matrix (Fin 2) (Fin 2) F :=
  !![f.a, (2 : F)⁻¹ * f.b; (2 : F)⁻¹ * f.b, f.c]

/-- Defining matrix formula for `gramMatrix`. -/
theorem gramMatrix_def (f : BinaryQuadraticForm F) :
    gramMatrix f = !![f.a, (2 : F)⁻¹ * f.b; (2 : F)⁻¹ * f.b, f.c] := by rfl

/-- Entry `(0, 0)` of `gramMatrix f` is `f.a`. -/
@[simp]
theorem gramMatrix_zero_zero (f : BinaryQuadraticForm F) : gramMatrix f 0 0 = f.a := by rfl

/-- Entry `(0, 1)` of `gramMatrix f` is `(2 : F)⁻¹ * f.b`. -/
@[simp]
theorem gramMatrix_zero_one (f : BinaryQuadraticForm F) :
    gramMatrix f 0 1 = (2 : F)⁻¹ * f.b := by rfl

/-- Entry `(1, 0)` of `gramMatrix f` is `(2 : F)⁻¹ * f.b`. -/
@[simp]
theorem gramMatrix_one_zero (f : BinaryQuadraticForm F) :
    gramMatrix f 1 0 = (2 : F)⁻¹ * f.b := by rfl

/-- Entry `(1, 1)` of `gramMatrix f` is `f.c`. -/
@[simp]
theorem gramMatrix_one_one (f : BinaryQuadraticForm F) : gramMatrix f 1 1 = f.c := by rfl

/-- `gramMatrix f` is symmetric over any field `F`. -/
theorem gramMatrix_isSymm (f : BinaryQuadraticForm F) : (gramMatrix f).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- When `(2 : F) ≠ 0`, `(2 : F) • gramMatrix f = gramMatrixTwo f`. -/
theorem two_smul_gramMatrix (h2 : (2 : F) ≠ 0) (f : BinaryQuadraticForm F) :
    (2 : F) • gramMatrix f = gramMatrixTwo f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramMatrix_def, h2]

/-- When `(2 : F) ≠ 0`, `![x, y] ⬝ᵥ gramMatrix f *ᵥ ![x, y] = f.eval x y`. -/
theorem dotProduct_gramMatrix_mulVec (h2 : (2 : F) ≠ 0) (f : BinaryQuadraticForm F) (x y : F) :
    ![x, y] ⬝ᵥ gramMatrix f *ᵥ ![x, y] = f.eval x y := by
  apply mul_left_cancel₀ h2
  calc (2 : F) * (![x, y] ⬝ᵥ gramMatrix f *ᵥ ![x, y])
      = ![x, y] ⬝ᵥ ((2 : F) • gramMatrix f) *ᵥ ![x, y] := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = ![x, y] ⬝ᵥ gramMatrixTwo f *ᵥ ![x, y] := by rw [two_smul_gramMatrix h2]
    _ = 2 * f.eval x y := dotProduct_gramMatrixTwo_mulVec f x y

/-- When `(2 : F) ≠ 0`, `v ⬝ᵥ gramMatrix f *ᵥ v = f.eval (v 0) (v 1)` for all `v : Fin 2 → F`. -/
theorem vec_dotProduct_gramMatrix_mulVec (h2 : (2 : F) ≠ 0) (f : BinaryQuadraticForm F)
    (v : Fin 2 → F) :
    v ⬝ᵥ gramMatrix f *ᵥ v = f.eval (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact dotProduct_gramMatrix_mulVec h2 f (v 0) (v 1)

/-- When `(2 : F) ≠ 0`, `(gramMatrix f).det = -((4 : F)⁻¹) * f.discrim`. -/
theorem det_gramMatrix (h2 : (2 : F) ≠ 0) (f : BinaryQuadraticForm F) :
    (gramMatrix f).det = -((4 : F)⁻¹) * f.discrim := by
  rw [gramMatrix_def, Matrix.det_fin_two_of, BinaryQuadraticForm.discrim_def, discrim]
  have h4 : (4 : F) = 2 * 2 := by norm_num
  rw [h4]
  field_simp [h2]
  ring

/-- When `(2 : F) ≠ 0`, `SL(2, F)` acts on `gramMatrix` by congruence with `γ⁻¹`. -/
theorem gramMatrix_smul (h2 : (2 : F) ≠ 0) (γ : SL(2, F)) (f : BinaryQuadraticForm F) :
    gramMatrix (γ • f) =
      ((γ⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)ᵀ * gramMatrix f *
        ((γ⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) := by
  let Q : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : SL(2, F))
  apply smul_right_injective (Matrix (Fin 2) (Fin 2) F) h2
  calc (2 : F) • gramMatrix (γ • f)
      = gramMatrixTwo (γ • f) := two_smul_gramMatrix h2 (γ • f)
    _ = Qᵀ * gramMatrixTwo f * Q := gramMatrixTwo_smul γ f
    _ = Qᵀ * ((2 : F) • gramMatrix f) * Q := by rw [two_smul_gramMatrix h2]
    _ = (2 : F) • (Qᵀ * gramMatrix f * Q) := by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Reflection of `f` acts on `gramMatrix f` by congruence with `diag(1, -1)`. -/
theorem gramMatrix_reflected (f : BinaryQuadraticForm F) :
    gramMatrix f.reflected =
      (Matrix.diagonal ![(1 : F), -1])ᵀ * gramMatrix f * Matrix.diagonal ![(1 : F), -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Base change along a field homomorphism `φ : F →+* K` commutes with `gramMatrix`. -/
theorem gramMatrix_map {K : Type*} [Field K] (φ : F →+* K) (f : BinaryQuadraticForm F) :
    gramMatrix (f.map φ) = (gramMatrix f).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix_def, BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
      BinaryQuadraticForm.map_c, map_inv₀, map_ofNat]

end GramMatrixField

section GramMatrixMod

/-- Modulo-`p` Gram matrix of an integral binary quadratic form `f`, obtained by reducing
coefficients along `Int.castRingHom (ZMod p)` and taking `gramMatrix`. -/
def gramMatrixMod (p : ℕ) [Fact p.Prime] (f : BinaryQuadraticForm ℤ) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  gramMatrix (f.map (Int.castRingHom (ZMod p)))

/-- Defining formula for `gramMatrixMod`. -/
theorem gramMatrixMod_def (p : ℕ) [Fact p.Prime] (f : BinaryQuadraticForm ℤ) :
    gramMatrixMod p f = gramMatrix (f.map (Int.castRingHom (ZMod p))) := by
  rfl

/-- `gramMatrixMod p f` is symmetric for every prime `p`. -/
theorem gramMatrixMod_isSymm (p : ℕ) [Fact p.Prime] (f : BinaryQuadraticForm ℤ) :
    (gramMatrixMod p f).IsSymm :=
  gramMatrix_isSymm _

/-- For an odd prime `p`, `v ⬝ᵥ gramMatrixMod p f *ᵥ v` equals the mod-`p` evaluation of `f` at
`(v 0, v 1)`. -/
theorem dotProduct_gramMatrixMod_mulVec {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f : BinaryQuadraticForm ℤ) (v : Fin 2 → ZMod p) :
    v ⬝ᵥ gramMatrixMod p f *ᵥ v = (f.map (Int.castRingHom (ZMod p))).eval (v 0) (v 1) :=
  vec_dotProduct_gramMatrix_mulVec (zmod_two_ne_zero hp) _ v

/-- For an odd prime `p`, `(gramMatrixMod p f).det = -((4 : ZMod p)⁻¹) * (f.discrim : ZMod p)`. -/
theorem det_gramMatrixMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (f : BinaryQuadraticForm ℤ) :
    (gramMatrixMod p f).det = -((4 : ZMod p)⁻¹) * (f.discrim : ZMod p) := by
  rw [gramMatrixMod_def, det_gramMatrix (zmod_two_ne_zero hp), BinaryQuadraticForm.discrim_map,
    Int.coe_castRingHom]

/-- For an odd prime `p`, `(gramMatrixMod p f).det ≠ 0 ↔ ¬ ((p : ℤ) ∣ f.discrim)`. -/
theorem det_gramMatrixMod_ne_zero_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f : BinaryQuadraticForm ℤ) :
    (gramMatrixMod p f).det ≠ 0 ↔ ¬ ((p : ℤ) ∣ f.discrim) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp
  have h4 : -((4 : ZMod p)⁻¹) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero h2 h2))
  rw [det_gramMatrixMod hp, mul_ne_zero_iff, and_iff_right h4,
    ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For an odd prime `p` with `¬ ((p : ℤ) ∣ f.discrim)`, `gramMatrixMod p f` has full rank `2`. -/
theorem rank_gramMatrixMod_eq_two_of_not_dvd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) :
    (gramMatrixMod p f).rank = 2 := by
  have hunit : IsUnit (gramMatrixMod p f) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr ((det_gramMatrixMod_ne_zero_iff hp f).mpr hd).isUnit
  simpa using (gramMatrixMod p f).rank_of_isUnit hunit

/-- For an odd prime `p`, `(gramMatrixMod p f).rank = 0` iff `p` divides the content of `f`. -/
theorem rank_gramMatrixMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f : BinaryQuadraticForm ℤ) :
    (gramMatrixMod p f).rank = 0 ↔ p ∣ f.content := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp
  rw [f.dvd_content_iff p]
  constructor
  · intro hr0
    have h0 : gramMatrixMod p f = 0 := by
      by_contra hne
      have hex : ∃ i j : Fin 2, gramMatrixMod p f i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (Matrix.ext fun i j ↦ hall i j)
      obtain ⟨i, j, hij⟩ := hex
      have h1 : 1 ≤ (gramMatrixMod p f).rank :=
        Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
          ⟨⟨fun _ ↦ i, fun _ _ _ ↦ by subsingleton⟩,
           ⟨fun _ ↦ j, fun _ _ _ ↦ by subsingleton⟩, by
            rw [Matrix.det_fin_one]
            exact hij⟩
      omega
    have h00 : gramMatrixMod p f 0 0 = 0 := by rw [h0]; rfl
    have h01 : gramMatrixMod p f 0 1 = 0 := by rw [h0]; rfl
    have h11 : gramMatrixMod p f 1 1 = 0 := by rw [h0]; rfl
    simp only [gramMatrixMod_def, gramMatrix_zero_zero, gramMatrix_zero_one, gramMatrix_one_one,
      BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b, BinaryQuadraticForm.map_c,
      Int.coe_castRingHom] at h00 h01 h11
    have hb0 : (f.b : ZMod p) = 0 := (mul_eq_zero.mp h01).resolve_left (inv_ne_zero h2)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h00,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h11⟩
  · rintro ⟨ha, hb, hc⟩
    have ha0 : (f.a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    have hb0 : (f.b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
    have hc0 : (f.c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
    have h0 : gramMatrixMod p f = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gramMatrixMod_def, BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
          BinaryQuadraticForm.map_c, ha0, hb0, hc0]
    rw [h0, Matrix.rank_zero]

/-- For an odd prime `p` dividing `f.discrim` but not `f.content`, `gramMatrixMod p f` has rank
`1`. -/
theorem rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_content {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : (p : ℤ) ∣ f.discrim) (hc : ¬ (p ∣ f.content)) :
    (gramMatrixMod p f).rank = 1 := by
  have hle : (gramMatrixMod p f).rank ≤ 2 := by
    simpa using (gramMatrixMod p f).rank_le_card_height
  have hne0 : (gramMatrixMod p f).rank ≠ 0 := by
    rw [ne_eq, rank_gramMatrixMod_eq_zero_iff hp]
    exact hc
  have hne2 : (gramMatrixMod p f).rank ≠ 2 := by
    intro hr2
    have hinj : Function.Injective (gramMatrixMod p f).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hr2)
    have hunit : IsUnit (gramMatrixMod p f) := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hdet : (gramMatrixMod p f).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    exact ((det_gramMatrixMod_ne_zero_iff hp f).mp hdet) hd
  omega

/-- For an odd prime `p` dividing `f.discrim` with `¬ ((p : ℤ) ∣ f.a)`, `gramMatrixMod p f` has
rank `1`. -/
theorem rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_a {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : (p : ℤ) ∣ f.discrim) (ha : ¬ ((p : ℤ) ∣ f.a)) :
    (gramMatrixMod p f).rank = 1 :=
  rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_content hp hd
    fun h ↦ ha ((f.dvd_content_iff p).mp h).1

/-- For an odd prime `p`, `SL(2, ℤ)` acts on `gramMatrixMod p` by congruence with the mod-`p`
reduction of `γ⁻¹`. -/
theorem gramMatrixMod_smul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (γ : SL(2, ℤ))
    (f : BinaryQuadraticForm ℤ) :
    gramMatrixMod p (γ • f) =
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹ : SL(2, ZMod p)) :
          Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ *
        gramMatrixMod p f *
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹ : SL(2, ZMod p)) :
          Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [gramMatrixMod_def, ← BinaryQuadraticForm.smul_map,
    gramMatrix_smul (zmod_two_ne_zero hp), map_inv]
  rfl

/-- Reflection acts on `gramMatrixMod p` by congruence with `diag(1, -1)`. -/
theorem gramMatrixMod_reflected (p : ℕ) [Fact p.Prime] (f : BinaryQuadraticForm ℤ) :
    gramMatrixMod p f.reflected =
      (Matrix.diagonal ![(1 : ZMod p), -1])ᵀ * gramMatrixMod p f *
        Matrix.diagonal ![(1 : ZMod p), -1] := by
  have href : f.reflected.map (Int.castRingHom (ZMod p)) =
      (f.map (Int.castRingHom (ZMod p))).reflected := by
    ext <;> simp [BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
      BinaryQuadraticForm.map_c]
  rw [gramMatrixMod_def, href, gramMatrix_reflected, gramMatrixMod_def]

/-- For an odd prime `p` with `¬ ((p : ℤ) ∣ f.discrim)`, the canonical diagonal quadratic
character of `gramMatrixMod p f` equals `legendreSym p (-f.discrim)`. -/
theorem diagQuadChar_gramMatrixMod_eq_legendreSym {p : ℕ} [Fact p.Prime]
    [Invertible (2 : ZMod p)] {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) :
    (gramMatrixMod_isSymm p f).diagQuadChar = legendreSym p (-f.discrim) := by
  have hp : p ≠ 2 := zmod_ne_two_of_invertible
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp
  have hdet_ne : (gramMatrixMod p f).det ≠ 0 :=
    (det_gramMatrixMod_ne_zero_iff hp f).mpr hd
  rw [(gramMatrixMod_isSymm p f).diagQuadChar_eq_quadraticChar_det hdet_ne, det_gramMatrixMod hp]
  have hdet_eq : -((4 : ZMod p)⁻¹) * (f.discrim : ZMod p) =
      ((2 : ZMod p)⁻¹) ^ 2 * ((-f.discrim : ℤ) : ZMod p) := by
    rw [Int.cast_neg, show (4 : ZMod p) = 2 * 2 by norm_num]
    field_simp [h2]
  rw [hdet_eq, map_mul, quadraticChar_sq_one' (inv_ne_zero h2), one_mul]
  rfl

end GramMatrixMod

/-! ### 2. Orthogonal Block Multiplicativity of `diagQuadChar` -/

section OrthogonalSum

/-- The orthogonal direct sum `Matrix.fromBlocks H₁ 0 0 H₂` of symmetric matrices is symmetric. -/
theorem fromBlocks_zero_isSymm {R ι₁ ι₂ : Type*} [Zero R]
    {H₁ : Matrix ι₁ ι₁ R} {H₂ : Matrix ι₂ ι₂ R} (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) :
    (Matrix.fromBlocks H₁ (0 : Matrix ι₁ ι₂ R) (0 : Matrix ι₂ ι₁ R) H₂).IsSymm :=
  hH₁.fromBlocks Matrix.transpose_zero hH₂

/-- Over any field `F`, the rank of an orthogonal direct sum `fromBlocks H₁ 0 0 H₂` equals
`H₁.rank + H₂.rank`. -/
theorem rank_fromBlocks_zero {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ι₁ ι₁ F) (H₂ : Matrix ι₂ ι₂ F) :
    (Matrix.fromBlocks H₁ (0 : Matrix ι₁ ι₂ F) (0 : Matrix ι₂ ι₁ F) H₂).rank =
      H₁.rank + H₂.rank :=
  Matrix.rank_fromBlocks_zero H₁ H₂

/-- Over `ZMod p`, the quadratic Gauss sum of `fromBlocks H₁ 0 0 H₂` factors as the product of the
Gauss sums of `H₁` and `H₂`. -/
theorem sum_stdAddChar_fromBlocks_zero {p : ℕ} [NeZero p] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (H₁ : Matrix ι₁ ι₁ (ZMod p)) (H₂ : Matrix ι₂ ι₂ (ZMod p)) :
    ∑ x : ι₁ ⊕ ι₂ → ZMod p,
        ZMod.stdAddChar (x ⬝ᵥ Matrix.fromBlocks H₁ 0 0 H₂ *ᵥ x) =
      (∑ x₁ : ι₁ → ZMod p, ZMod.stdAddChar (x₁ ⬝ᵥ H₁ *ᵥ x₁)) *
        (∑ x₂ : ι₂ → ZMod p, ZMod.stdAddChar (x₂ ⬝ᵥ H₂ *ᵥ x₂)) :=
  Matrix.sum_addChar_dotProduct_fromBlocks_zero_zero_mulVec ZMod.stdAddChar H₁ H₂

/-- Over `ZMod p`, the `a`-scaled quadratic Gauss sum of `fromBlocks H₁ 0 0 H₂` factors as the
product of the `a`-scaled Gauss sums of `H₁` and `H₂`. -/
theorem sum_stdAddChar_mul_fromBlocks_zero {p : ℕ} [NeZero p] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (H₁ : Matrix ι₁ ι₁ (ZMod p)) (H₂ : Matrix ι₂ ι₂ (ZMod p)) (a : ZMod p) :
    ∑ x : ι₁ ⊕ ι₂ → ZMod p,
        ZMod.stdAddChar (a * (x ⬝ᵥ Matrix.fromBlocks H₁ 0 0 H₂ *ᵥ x)) =
      (∑ x₁ : ι₁ → ZMod p, ZMod.stdAddChar (a * (x₁ ⬝ᵥ H₁ *ᵥ x₁))) *
        (∑ x₂ : ι₂ → ZMod p, ZMod.stdAddChar (a * (x₂ ⬝ᵥ H₂ *ᵥ x₂))) := by
  have h1 : a • Matrix.fromBlocks H₁ (0 : Matrix ι₁ ι₂ (ZMod p)) 0 H₂ =
      Matrix.fromBlocks (a • H₁) 0 0 (a • H₂) := by
    ext (i | i) (j | j) <;> simp
  have hsum := sum_stdAddChar_fromBlocks_zero (a • H₁) (a • H₂)
  rw [← h1] at hsum
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hsum

/-- **Orthogonal block multiplicativity of `diagQuadChar`**: for any finite field `F` with
`[Invertible (2 : F)]`, finite index types `ι₁`, `ι₂`, and symmetric matrices `H₁`, `H₂` of
arbitrary rank,
`(fromBlocks_zero_isSymm hH₁ hH₂).diagQuadChar = hH₁.diagQuadChar * hH₂.diagQuadChar`. -/
theorem diagQuadChar_multiplicative_orthSum {F ι₁ ι₂ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ F} {H₂ : Matrix ι₂ ι₂ F} (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) :
    (fromBlocks_zero_isSymm hH₁ hH₂).diagQuadChar = hH₁.diagQuadChar * hH₂.diagQuadChar := by
  let ψ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hF : ringChar F ≠ 2 := by
    intro h2
    have h0 : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (by rw [h2])
    have h1 := mul_invOf_self (2 : F)
    conv_lhs at h1 => lhs; rw [h0]
    rw [zero_mul] at h1
    exact zero_ne_one h1
  let H := Matrix.fromBlocks H₁ (0 : Matrix ι₁ ι₂ F) (0 : Matrix ι₂ ι₁ F) H₂
  have hprod := Matrix.sum_addChar_dotProduct_fromBlocks_zero_zero_mulVec ψ H₁ H₂
  rw [(fromBlocks_zero_isSymm hH₁ hH₂).sum_addChar_dotProduct_mulVec_eq_diagQuadChar_mul hψ,
    hH₁.sum_addChar_dotProduct_mulVec_eq_diagQuadChar_mul hψ,
    hH₂.sum_addChar_dotProduct_mulVec_eq_diagQuadChar_mul hψ] at hprod
  have hrank : H.rank = H₁.rank + H₂.rank := rank_fromBlocks_zero H₁ H₂
  have hle₁ : H₁.rank ≤ Fintype.card ι₁ := H₁.rank_le_card_height
  have hle₂ : H₂.rank ≤ Fintype.card ι₂ := H₂.rank_le_card_height
  have hnull : Fintype.card (ι₁ ⊕ ι₂) - H.rank =
      (Fintype.card ι₁ - H₁.rank) + (Fintype.card ι₂ - H₂.rank) := by
    rw [Fintype.card_sum, hrank]
    omega
  set q : ℂ := (Fintype.card F : ℂ)
  set G : ℂ := ∑ t : F, ψ (t ^ 2)
  have hfac_ne : q ^ (Fintype.card (ι₁ ⊕ ι₂) - H.rank) * G ^ H.rank ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (pow_ne_zero _ (FiniteField.sum_addChar_sq_ne_zero hF hψ))
  have hfac_eq : q ^ (Fintype.card (ι₁ ⊕ ι₂) - H.rank) * G ^ H.rank =
      (q ^ (Fintype.card ι₁ - H₁.rank) * G ^ H₁.rank) *
        (q ^ (Fintype.card ι₂ - H₂.rank) * G ^ H₂.rank) := by
    rw [hnull, hrank, pow_add, pow_add]
    ring
  have hcast : ((fromBlocks_zero_isSymm hH₁ hH₂).diagQuadChar : ℂ) =
      (hH₁.diagQuadChar : ℂ) * (hH₂.diagQuadChar : ℂ) :=
    mul_right_cancel₀ hfac_ne (by
      linear_combination hprod -
        (hH₁.diagQuadChar : ℂ) * (hH₂.diagQuadChar : ℂ) * hfac_eq)
  exact_mod_cast hcast

/-- Specialization of `diagQuadChar_multiplicative_orthSum` to the orthogonal sum of two
nondegenerate mod-`p` binary quadratic form Gram matrices: the resulting `diagQuadChar` equals
`legendreSym p (f.discrim * g.discrim)`. -/
theorem diagQuadChar_gramMatrixMod_orthSum {p : ℕ} [Fact p.Prime] [Invertible (2 : ZMod p)]
    {f g : BinaryQuadraticForm ℤ} (hf : ¬ ((p : ℤ) ∣ f.discrim))
    (hg : ¬ ((p : ℤ) ∣ g.discrim)) :
    (fromBlocks_zero_isSymm (gramMatrixMod_isSymm p f) (gramMatrixMod_isSymm p g)).diagQuadChar =
      legendreSym p (f.discrim * g.discrim) := by
  rw [diagQuadChar_multiplicative_orthSum (gramMatrixMod_isSymm p f) (gramMatrixMod_isSymm p g),
    diagQuadChar_gramMatrixMod_eq_legendreSym hf, diagQuadChar_gramMatrixMod_eq_legendreSym hg,
    ← legendreSym.mul, neg_mul_neg]

end OrthogonalSum

/-! ### 3. Congruence Invariance and Exact Evaluation of Punctured Binary Gauss Sums -/

section PuncturedGaussSum

/-- **Congruence invariance of `Matrix.puncturedQuadGaussSum`**: for any unit matrix `Q`,
`puncturedQuadGaussSum (Qᵀ * H * Q) (Qᵀ *ᵥ b) = puncturedQuadGaussSum H b`. -/
theorem puncturedQuadGaussSum_congr_isUnit {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Matrix ι ι (ZMod p)) (b : ι → ZMod p) {Q : Matrix ι ι (ZMod p)}
    (hQ : IsUnit Q) :
    Matrix.puncturedQuadGaussSum (Qᵀ * H * Q) (Qᵀ *ᵥ b) = Matrix.puncturedQuadGaussSum H b := by
  simp only [Matrix.puncturedQuadGaussSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hlin (x : ι → ZMod p) :
      x ⬝ᵥ (Qᵀ * H * Q) *ᵥ x + (Qᵀ *ᵥ b) ⬝ᵥ x =
        (Q *ᵥ x) ⬝ᵥ H *ᵥ (Q *ᵥ x) + b ⬝ᵥ (Q *ᵥ x) := by
    have hq : x ⬝ᵥ (Qᵀ * H * Q) *ᵥ x = (Q *ᵥ x) ⬝ᵥ H *ᵥ (Q *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hb : (Qᵀ *ᵥ b) ⬝ᵥ x = b ⬝ᵥ (Q *ᵥ x) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [hq, hb]
  simp_rw [hlin]
  exact (mulVec_bijective_of_isUnit hQ).sum_comp fun y ↦
    ZMod.stdAddChar (a * (y ⬝ᵥ H *ᵥ y + b ⬝ᵥ y))

/-- Shifted `SL(2, ℤ)` congruence invariance of `Matrix.puncturedQuadGaussSum` on
`gramMatrixMod`. -/
theorem puncturedQuadGaussSum_gramMatrixMod_smul_shifted {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) (b : Fin 2 → ZMod p) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p (γ • f))
        (((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹ : SL(2, ZMod p)) :
            Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ *ᵥ b) =
      Matrix.puncturedQuadGaussSum (gramMatrixMod p f) b := by
  rw [gramMatrixMod_smul hp]
  exact puncturedQuadGaussSum_congr_isUnit (gramMatrixMod p f) b (sl2_coe_isUnit _)

/-- `SL(2, ℤ)` invariance of the unshifted punctured Gauss sum
`puncturedQuadGaussSum (gramMatrixMod p f) 0`. -/
theorem puncturedQuadGaussSum_gramMatrixMod_smul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p (γ • f)) 0 =
      Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 := by
  have h := puncturedQuadGaussSum_gramMatrixMod_smul_shifted hp γ f 0
  rwa [Matrix.mulVec_zero] at h

/-- Reflection invariance of the shifted punctured Gauss sum on `gramMatrixMod`. -/
theorem puncturedQuadGaussSum_gramMatrixMod_reflected_shifted {p : ℕ} [Fact p.Prime]
    (f : BinaryQuadraticForm ℤ) (b : Fin 2 → ZMod p) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p f.reflected)
        ((Matrix.diagonal ![(1 : ZMod p), -1])ᵀ *ᵥ b) =
      Matrix.puncturedQuadGaussSum (gramMatrixMod p f) b := by
  rw [gramMatrixMod_reflected]
  exact puncturedQuadGaussSum_congr_isUnit (gramMatrixMod p f) b diag_one_neg_one_isUnit

/-- Reflection invariance of the unshifted punctured Gauss sum on `gramMatrixMod`. -/
theorem puncturedQuadGaussSum_gramMatrixMod_reflected {p : ℕ} [Fact p.Prime]
    (f : BinaryQuadraticForm ℤ) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p f.reflected) 0 =
      Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 := by
  have h := puncturedQuadGaussSum_gramMatrixMod_reflected_shifted (p := p) f 0
  rwa [Matrix.mulVec_zero] at h

/-- **Unpunctured binary Gauss sum evaluation**: for an odd prime `p` with
`¬ ((p : ℤ) ∣ f.discrim)`,
`∑ x, stdAddChar (x ⬝ᵥ gramMatrixMod p f *ᵥ x) = legendreSym p f.discrim * p`. -/
theorem sum_stdAddChar_gramMatrixMod_eq_legendreSym_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) :
    ∑ x : Fin 2 → ZMod p, ZMod.stdAddChar (x ⬝ᵥ gramMatrixMod p f *ᵥ x) =
      (legendreSym p f.discrim : ℂ) * (p : ℂ) := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (zmod_two_ne_zero hp)
  have hr : (gramMatrixMod p f).rank = 2 * 1 := by
    simpa using rank_gramMatrixMod_eq_two_of_not_dvd hp hd
  have hsum := (gramMatrixMod_isSymm p f).sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul
    (k := 1) hr (a := 1) one_ne_zero
  simp only [one_mul, pow_one, Fintype.card_fin, Nat.reduceSub] at hsum
  rw [hsum, diagQuadChar_gramMatrixMod_eq_legendreSym hd, ← Int.cast_mul, ← legendreSym.mul,
    show (-f.discrim) * (-1 : ℤ) = f.discrim by ring]

/-- **Unpunctured binary quadratic form Gauss sum evaluation** in `f.eval` form: for an odd prime
`p` with `¬ ((p : ℤ) ∣ f.discrim)`, the Gauss sum equals `legendreSym p f.discrim * p`. -/
theorem sum_stdAddChar_binaryForm_eq_legendreSym_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) :
    ∑ v : Fin 2 → ZMod p,
        ZMod.stdAddChar ((f.map (Int.castRingHom (ZMod p))).eval (v 0) (v 1)) =
      (legendreSym p f.discrim : ℂ) * (p : ℂ) := by
  have heq : ∀ v : Fin 2 → ZMod p,
      (f.map (Int.castRingHom (ZMod p))).eval (v 0) (v 1) = v ⬝ᵥ gramMatrixMod p f *ᵥ v :=
    fun v ↦ (dotProduct_gramMatrixMod_mulVec hp f v).symm
  simp_rw [heq]
  exact sum_stdAddChar_gramMatrixMod_eq_legendreSym_mul hp hd

/-- **Exact evaluation of `Matrix.puncturedQuadGaussSum` for a nondegenerate binary quadratic
form**: for an odd prime `p` and `f : BinaryQuadraticForm ℤ` with `¬ ((p : ℤ) ∣ f.discrim)`,
`Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 = (p - 1) * legendreSym p f.discrim * p`. -/
theorem binaryForm_puncturedGaussSum_evaluation {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 =
      ((p : ℂ) - 1) * (legendreSym p f.discrim : ℂ) * (p : ℂ) := by
  have heven : Even (gramMatrixMod p f).rank := by
    rw [rank_gramMatrixMod_eq_two_of_not_dvd hp hd]
    exact ⟨1, rfl⟩
  rw [Matrix.puncturedQuadGaussSum_def]
  simp only [zero_dotProduct, add_zero]
  rw [(gramMatrixMod_isSymm p f).sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_even_rank
      hp heven,
    sum_stdAddChar_gramMatrixMod_eq_legendreSym_mul hp hd, mul_assoc]

/-- **Degenerate rank-1 vanishing**: if an odd prime `p` divides `f.discrim` but not `f.content`,
then `Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 = 0`. -/
theorem binaryForm_puncturedGaussSum_of_dvd_discrim_of_not_dvd_content {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {f : BinaryQuadraticForm ℤ} (hd : (p : ℤ) ∣ f.discrim)
    (hc : ¬ (p ∣ f.content)) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 = 0 := by
  have hodd : Odd (gramMatrixMod p f).rank := by
    rw [rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_content hp hd hc]
    exact ⟨0, rfl⟩
  rw [Matrix.puncturedQuadGaussSum_def]
  simp only [zero_dotProduct, add_zero]
  exact (gramMatrixMod_isSymm p f).sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_odd_rank
    hp hodd

/-- **Degenerate rank-1 vanishing (leading-coefficient form)**: if an odd prime `p` divides
`f.discrim` and `¬ ((p : ℤ) ∣ f.a)`, then `Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 = 0`.
-/
theorem binaryForm_puncturedGaussSum_of_dvd_discrim_of_not_dvd_a {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {f : BinaryQuadraticForm ℤ} (hd : (p : ℤ) ∣ f.discrim)
    (ha : ¬ ((p : ℤ) ∣ f.a)) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 = 0 :=
  binaryForm_puncturedGaussSum_of_dvd_discrim_of_not_dvd_content hp hd
    fun h ↦ ha ((f.dvd_content_iff p).mp h).1

end PuncturedGaussSum

/-! ### 4. Mod-`p` Representation Counts and `countAffineShift` Genus Bridge -/

section ModRepCount

/-- Number of pairs `v : Fin 2 → ZMod p` representing `t : ZMod p` by `f` modulo `p`. -/
noncomputable def modRepCount (p : ℕ) [Fact p.Prime] (f : BinaryQuadraticForm ℤ)
    (t : ZMod p) : ℕ :=
  #{v : Fin 2 → ZMod p | (f.map (Int.castRingHom (ZMod p))).eval (v 0) (v 1) = t}

/-- Defining cardinality formula for `modRepCount`. -/
theorem modRepCount_def (p : ℕ) [Fact p.Prime] (f : BinaryQuadraticForm ℤ) (t : ZMod p) :
    modRepCount p f t =
      #{v : Fin 2 → ZMod p | (f.map (Int.castRingHom (ZMod p))).eval (v 0) (v 1) = t} := by
  rfl

/-- `SL(2, ℤ)` invariance of `modRepCount` for every prime `p`. -/
theorem modRepCount_smul (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (f : BinaryQuadraticForm ℤ) (t : ZMod p) :
    modRepCount p (γ • f) t = modRepCount p f t := by
  let γp : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let Q : Matrix (Fin 2) (Fin 2) (ZMod p) := (γp⁻¹ : SL(2, ZMod p))
  have hbij : Function.Bijective Q.mulVec := mulVec_bijective_of_isUnit (sl2_coe_isUnit _)
  rw [modRepCount_def, modRepCount_def]
  refine Finset.card_bijective Q.mulVec hbij fun v ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heval : ((γ • f).map (Int.castRingHom (ZMod p))).eval (v 0) (v 1) =
      (f.map (Int.castRingHom (ZMod p))).eval ((Q *ᵥ v) 0) ((Q *ᵥ v) 1) := by
    rw [← BinaryQuadraticForm.smul_map, BinaryQuadraticForm.eval_smul]
    have hQ0 : (Q *ᵥ v) 0 = γp 1 1 * v 0 - γp 0 1 * v 1 := by
      simp [Q, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, sub_eq_add_neg]
    have hQ1 : (Q *ᵥ v) 1 = -γp 1 0 * v 0 + γp 0 0 * v 1 := by
      simp [Q, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hQ0, hQ1]
  rw [heval]

/-- Reflection invariance of `modRepCount` for every prime `p`. -/
theorem modRepCount_reflected (p : ℕ) [Fact p.Prime]
    (f : BinaryQuadraticForm ℤ) (t : ZMod p) :
    modRepCount p f.reflected t = modRepCount p f t := by
  let Q : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.diagonal ![1, -1]
  have hbij : Function.Bijective Q.mulVec := mulVec_bijective_of_isUnit diag_one_neg_one_isUnit
  rw [modRepCount_def, modRepCount_def]
  refine Finset.card_bijective Q.mulVec hbij fun v ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have href : f.reflected.map (Int.castRingHom (ZMod p)) =
      (f.map (Int.castRingHom (ZMod p))).reflected := by
    ext <;> simp [BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
      BinaryQuadraticForm.map_c]
  have hQ0 : (Q *ᵥ v) 0 = v 0 := by
    simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQ1 : (Q *ᵥ v) 1 = -(v 1) := by
    simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [href, BinaryQuadraticForm.eval_reflected, hQ0, hQ1]

/-- **Exact mod-`p` representation count formula**: for an odd prime `p` and
`¬ ((p : ℤ) ∣ f.discrim)`,
`(modRepCount p f t : ℤ) = p + legendreSym p f.discrim * (if t = 0 then p - 1 else -1)`. -/
theorem modRepCount_eq_of_not_dvd_discrim {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) (t : ZMod p) :
    (modRepCount p f t : ℤ) =
      (p : ℤ) + legendreSym p f.discrim * (if t = 0 then (p : ℤ) - 1 else -1) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp
  have hdet_ne : (gramMatrixMod p f).det ≠ 0 := (det_gramMatrixMod_ne_zero_iff hp f).mpr hd
  have hcard_eq : modRepCount p f t =
      #{v : Fin 2 → ZMod p | v ⬝ᵥ gramMatrixMod p f *ᵥ v = t} := by
    rw [modRepCount_def]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      dotProduct_gramMatrixMod_mulVec hp f v]
  rw [hcard_eq]
  have hquad := (gramMatrixMod_isSymm p f).card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two
    (zmod_ringChar_ne_two hp) hdet_ne (m := 0) (by simp) t
  have hneg_det : -((gramMatrixMod p f).det) = ((2 : ZMod p)⁻¹) ^ 2 * (f.discrim : ZMod p) := by
    rw [det_gramMatrixMod hp, neg_mul, neg_neg, show (4 : ZMod p) = 2 * 2 by norm_num]
    field_simp [h2]
  simp only [ZMod.card, Nat.mul_zero, zero_add, pow_one, pow_zero, mul_one,
    neg_one_mul] at hquad
  rw [hquad, hneg_det, map_mul, quadraticChar_sq_one' (inv_ne_zero h2), one_mul]
  rfl

/-- **Affine-shift bridge**: for an odd prime `p` with `¬ ((p : ℤ) ∣ f.discrim)`,
`Matrix.IsSymm.countAffineShift (gramMatrixMod p f) c = modRepCount p f c`. -/
theorem countAffineShift_gramMatrixMod_eq_modRepCount {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : BinaryQuadraticForm ℤ} (hd : ¬ ((p : ℤ) ∣ f.discrim)) (c : ZMod p) :
    Matrix.IsSymm.countAffineShift (gramMatrixMod p f) c = modRepCount p f c := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (zmod_two_ne_zero hp)
  have hrank : (gramMatrixMod p f).rank = 2 * 0 + 2 := by
    simpa using rank_gramMatrixMod_eq_two_of_not_dvd hp hd
  have hcnt := (gramMatrixMod_isSymm p f).countAffineShift_of_rank_eq_two_mul_add_two
    (k := 0) hrank c
  rw [hrank, diagQuadChar_gramMatrixMod_eq_legendreSym hd] at hcnt
  simp only [ZMod.card, Nat.mul_zero, zero_add, pow_one, pow_zero, mul_one,
    Nat.reduceDiv, Nat.sub_self, Nat.reduceSub] at hcnt
  have hchi : quadraticChar (ZMod p) (-1 : ZMod p) = legendreSym p (-1) := by
    change quadraticChar (ZMod p) (-1 : ZMod p) = quadraticChar (ZMod p) ((-1 : ℤ) : ZMod p)
    rw [Int.cast_neg, Int.cast_one]
  rw [hchi, ← legendreSym.mul, show (-1 : ℤ) * (-f.discrim) = f.discrim by ring,
    ← modRepCount_eq_of_not_dvd_discrim hp hd c] at hcnt
  exact Nat.cast_injective (R := ℤ) hcnt

/-- **Genus-level representation invariance**: two binary quadratic forms of equal discriminant
coprime to an odd prime `p` have the same `modRepCount` for every residue `t : ZMod p`. -/
theorem modRepCount_eq_of_discrim_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f g : BinaryQuadraticForm ℤ} (hfg : f.discrim = g.discrim)
    (hd : ¬ ((p : ℤ) ∣ f.discrim)) (t : ZMod p) :
    modRepCount p f t = modRepCount p g t := by
  have hgd : ¬ ((p : ℤ) ∣ g.discrim) := hfg ▸ hd
  apply Nat.cast_injective (R := ℤ)
  rw [modRepCount_eq_of_not_dvd_discrim hp hd t, modRepCount_eq_of_not_dvd_discrim hp hgd t, hfg]

/-- **Genus-level Gauss sum invariance**: two binary quadratic forms of equal discriminant coprime
to an odd prime `p` have equal `puncturedQuadGaussSum` modulo `p`. -/
theorem puncturedQuadGaussSum_eq_of_discrim_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f g : BinaryQuadraticForm ℤ} (hfg : f.discrim = g.discrim)
    (hd : ¬ ((p : ℤ) ∣ f.discrim)) :
    Matrix.puncturedQuadGaussSum (gramMatrixMod p f) 0 =
      Matrix.puncturedQuadGaussSum (gramMatrixMod p g) 0 := by
  have hgd : ¬ ((p : ℤ) ∣ g.discrim) := hfg ▸ hd
  rw [binaryForm_puncturedGaussSum_evaluation hp hd,
    binaryForm_puncturedGaussSum_evaluation hp hgd, hfg]

end ModRepCount

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `f = x^2 + y^2` (`D = -4`) modulo `p = 3`. -/
private theorem witness_sumTwoSq_mod_three :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let f : BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩
    f.discrim = -4 ∧
      modRepCount 3 f 0 = 1 ∧
      modRepCount 3 f 1 = 4 ∧
      Matrix.puncturedQuadGaussSum (gramMatrixMod 3 f) 0 = -6 := by
  intro _ f
  have hdisc : f.discrim = -4 := by decide
  have hnd : ¬ ((3 : ℤ) ∣ f.discrim) := by rw [hdisc]; decide
  have hleg : legendreSym 3 f.discrim = -1 := by
    rw [hdisc]
    change quadraticChar (ZMod 3) (-4 : ZMod 3) = -1
    decide
  have h0 : modRepCount 3 f 0 = 1 := by
    have h := modRepCount_eq_of_not_dvd_discrim (p := 3) (by decide) hnd 0
    rw [hleg] at h
    simp only [↓reduceIte] at h
    omega
  have h1 : modRepCount 3 f 1 = 4 := by
    have h := modRepCount_eq_of_not_dvd_discrim (p := 3) (by decide) hnd 1
    rw [hleg] at h
    simp only [one_ne_zero, ↓reduceIte] at h
    omega
  have hpunct : Matrix.puncturedQuadGaussSum (gramMatrixMod 3 f) 0 = -6 := by
    rw [binaryForm_puncturedGaussSum_evaluation (by decide) hnd, hleg]
    norm_num
  exact ⟨hdisc, h0, h1, hpunct⟩

/-- Non-vacuity witness for `f = x^2 + y^2` (`D = -4`) modulo `p = 5`. -/
private theorem witness_sumTwoSq_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let f : BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩
    f.discrim = -4 ∧
      modRepCount 5 f 0 = 9 ∧
      modRepCount 5 f 1 = 4 ∧
      Matrix.puncturedQuadGaussSum (gramMatrixMod 5 f) 0 = 20 := by
  intro _ f
  have hdisc : f.discrim = -4 := by decide
  have hnd : ¬ ((5 : ℤ) ∣ f.discrim) := by rw [hdisc]; decide
  have hleg : legendreSym 5 f.discrim = 1 := by
    rw [hdisc]
    change quadraticChar (ZMod 5) (-4 : ZMod 5) = 1
    decide
  have h0 : modRepCount 5 f 0 = 9 := by
    have h := modRepCount_eq_of_not_dvd_discrim (p := 5) (by decide) hnd 0
    rw [hleg] at h
    simp only [↓reduceIte] at h
    omega
  have h1 : modRepCount 5 f 1 = 4 := by
    have h := modRepCount_eq_of_not_dvd_discrim (p := 5) (by decide) hnd 1
    rw [hleg] at h
    simp only [one_ne_zero, ↓reduceIte] at h
    omega
  have hpunct : Matrix.puncturedQuadGaussSum (gramMatrixMod 5 f) 0 = 20 := by
    rw [binaryForm_puncturedGaussSum_evaluation (by decide) hnd, hleg]
    norm_num
  exact ⟨hdisc, h0, h1, hpunct⟩

/-- Degenerate rank-1 vanishing witness at `p = 3` and nondegenerate witness at `p = 7` for the
Eisenstein form `f = x^2 + xy + y^2` (`D = -3`). -/
private theorem witness_eisenstein_mod_three_and_seven :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let f : BinaryQuadraticForm ℤ := ⟨1, 1, 1⟩
    f.discrim = -3 ∧
      (gramMatrixMod 3 f).rank = 1 ∧
      Matrix.puncturedQuadGaussSum (gramMatrixMod 3 f) 0 = 0 ∧
      legendreSym 7 (-3) = 1 ∧
      modRepCount 7 f 0 = 13 ∧
      modRepCount 7 f 1 = 6 ∧
      Matrix.puncturedQuadGaussSum (gramMatrixMod 7 f) 0 = 42 := by
  intro _ _ f
  have hdisc : f.discrim = -3 := by decide
  have hd3 : (3 : ℤ) ∣ f.discrim := by rw [hdisc]; decide
  have ha3 : ¬ ((3 : ℤ) ∣ f.a) := by decide
  have hr3 : (gramMatrixMod 3 f).rank = 1 :=
    rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_a (by decide) hd3 ha3
  have hp3 : Matrix.puncturedQuadGaussSum (gramMatrixMod 3 f) 0 = 0 :=
    binaryForm_puncturedGaussSum_of_dvd_discrim_of_not_dvd_a (by decide) hd3 ha3
  have hleg7 : legendreSym 7 (-3) = 1 := by
    change quadraticChar (ZMod 7) (-3 : ZMod 7) = 1
    decide
  have hnd7 : ¬ ((7 : ℤ) ∣ f.discrim) := by rw [hdisc]; decide
  have h0 : modRepCount 7 f 0 = 13 := by
    have h := modRepCount_eq_of_not_dvd_discrim (p := 7) (by decide) hnd7 0
    rw [hdisc, hleg7] at h
    simp only [↓reduceIte] at h
    omega
  have h1 : modRepCount 7 f 1 = 6 := by
    have h := modRepCount_eq_of_not_dvd_discrim (p := 7) (by decide) hnd7 1
    rw [hdisc, hleg7] at h
    simp only [one_ne_zero, ↓reduceIte] at h
    omega
  have hp7 : Matrix.puncturedQuadGaussSum (gramMatrixMod 7 f) 0 = 42 := by
    rw [binaryForm_puncturedGaussSum_evaluation (by decide) hnd7, hdisc, hleg7]
    norm_num
  exact ⟨hdisc, hr3, hp3, hleg7, h0, h1, hp7⟩

/-- Concrete mixed-rank (`2 + 1 = 3`) orthogonal block sum witness for
`diagQuadChar_multiplicative_orthSum` on `Fin 2 ⊕ Fin 2` over `ZMod 5`. -/
private theorem witness_orthSum_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide : (2 : ZMod 5) ≠ 0)
    let f : BinaryQuadraticForm ℤ := ⟨1, 1, 1⟩
    let g : BinaryQuadraticForm ℤ := ⟨1, 2, 1⟩
    let H₁ := gramMatrixMod 5 f
    let H₂ := gramMatrixMod 5 g
    let hH₁ := gramMatrixMod_isSymm 5 f
    let hH₂ := gramMatrixMod_isSymm 5 g
    H₁.rank = 2 ∧ H₂.rank = 1 ∧
      (Matrix.fromBlocks H₁ 0 0 H₂).rank = 3 ∧
      hH₁.diagQuadChar = -1 ∧ hH₂.diagQuadChar = 1 ∧
      (fromBlocks_zero_isSymm hH₁ hH₂).diagQuadChar = -1 := by
  intro _ _ f g H₁ H₂ hH₁ hH₂
  have hnd₁ : ¬ ((5 : ℤ) ∣ f.discrim) := by decide
  have hr₁ : H₁.rank = 2 := rank_gramMatrixMod_eq_two_of_not_dvd (by decide) hnd₁
  have hd₂ : (5 : ℤ) ∣ g.discrim := by decide
  have ha₂ : ¬ ((5 : ℤ) ∣ g.a) := by decide
  have hr₂ : H₂.rank = 1 := rank_gramMatrixMod_eq_one_of_dvd_of_not_dvd_a (by decide) hd₂ ha₂
  have hrsum : (Matrix.fromBlocks H₁ 0 0 H₂).rank = 3 := by
    rw [rank_fromBlocks_zero, hr₁, hr₂]
  have hc₁ : hH₁.diagQuadChar = -1 := by
    rw [diagQuadChar_gramMatrixMod_eq_legendreSym hnd₁]
    change quadraticChar (ZMod 5) (3 : ZMod 5) = -1
    decide
  have hc₂ : hH₂.diagQuadChar = 1 := by
    let P : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, -1; 0, 1]
    have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_fin_two_of]; norm_num [P])
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    have hdiag : Pᵀ * H₂ * P = Matrix.diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [P, H₂, g, gramMatrixMod_def, gramMatrix_def, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
          BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b, BinaryQuadraticForm.map_c,
          Int.coe_castRingHom, Int.cast_one, Int.cast_ofNat] <;>
        field_simp [h2] <;> ring
    rw [hH₂.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag]
    decide
  have hcsum : (fromBlocks_zero_isSymm hH₁ hH₂).diagQuadChar = -1 := by
    rw [diagQuadChar_multiplicative_orthSum hH₁ hH₂, hc₁, hc₂]
    norm_num
  exact ⟨hr₁, hr₂, hrsum, hc₁, hc₂, hcsum⟩

end Witnesses

end PaperLib.NumberTheory.RingOfIntegers.GaussSumGenus
