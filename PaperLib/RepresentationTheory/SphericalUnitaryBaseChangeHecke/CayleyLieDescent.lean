module

public import PaperLib.Geometry.Building.UnitaryTree
public import PaperLib.LinearAlgebra.Matrix.SkewSymmetric.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Cayley Transform and Lie Algebra Descent for Unitary Groups

This module develops the algebraic and measure-theoretic Cayley descent from unitary groups to
their Lie algebras, together with the comparison of group and Lie-algebra Weyl discriminants
and endoscopic resultant transfer factors.

## Main results

1. **Unitary Lie algebra**: `UnitaryEndoscopy.IsUnitaryLie`, closure under linear combinations,
   Lie brackets, and conjugation by `BruhatTits.unitaryGroup`, and equivalence with
   `Matrix.IsSkewHermitian` for the standard Hermitian form.
2. **Cayley transform**: `UnitaryEndoscopy.cayleyTransform`, `UnitaryEndoscopy.invCayleyTransform`,
   the bijection `UnitaryEndoscopy.unitaryCayleyEquiv` on `BruhatTits.unitaryGroup`,
   conjugation equivariance, and centralizer identification.
3. **Cayley differential and orbital integral descent**: the exact difference formula
   `UnitaryEndoscopy.cayleyTransform_sub_cayleyTransform`, the Jacobian determinant
   `UnitaryEndoscopy.det_cayleyDifferential`, unit-Jacobian preservation
   `UnitaryEndoscopy.norm_det_cayleyDifferential_eq_one`, and orbital integral descent
   `UnitaryEndoscopy.orbitalIntegral_cayley_descent` (including on right coset spaces).
4. **Weyl discriminants and resultants**: `UnitaryEndoscopy.groupWeylDisc_scalarCayley`,
   `UnitaryEndoscopy.resultant_prod_X_sub_C`,
   `UnitaryEndoscopy.groupEndoscopicCross_scalarCayley`, and
   `UnitaryEndoscopy.transferFactor_cayley_eq_resultant_char`.
5. **Non-vacuity witnesses**: explicit `2 × 2` unitary Cayley witness and `1 × 1` resultant
   transfer-factor witness.

All results are proved under standard Lean axioms.
-/

public section

namespace UnitaryEndoscopy

open Matrix Polynomial
open scoped Matrix Kronecker

/-! ### Private matrix helper lemmas -/

private lemma map_mul_eq {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) (A B : Matrix (Fin n) (Fin n) E) :
    (A * B).map σ = A.map σ * B.map σ := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_one_eq {E : Type*} [CommRing E] {n : ℕ} (σ : E →+* E) :
    (1 : Matrix (Fin n) (Fin n) E).map σ = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_add_eq {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) (A B : Matrix (Fin n) (Fin n) E) :
    (A + B).map σ = A.map σ + B.map σ := by
  ext i j; simp

private lemma map_sub_eq {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) (A B : Matrix (Fin n) (Fin n) E) :
    (A - B).map σ = A.map σ - B.map σ := by
  ext i j; simp

private lemma map_neg_eq {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) (A : Matrix (Fin n) (Fin n) E) :
    (-A).map σ = -(A.map σ) := by
  ext i j; simp

private lemma map_smul_eq {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) (c : E) (A : Matrix (Fin n) (Fin n) E) :
    (c • A).map σ = σ c • A.map σ := by
  ext i j; simp

private lemma det_map_transpose {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) (A : Matrix (Fin n) (Fin n) E) :
    ((A.map σ)ᵀ).det = σ A.det := by
  rw [Matrix.det_transpose]
  exact (RingHom.map_det σ A).symm

private lemma isUnit_det_map_transpose {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) {A : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) :
    IsUnit ((A.map σ)ᵀ).det := by
  rw [det_map_transpose]; exact hA.map σ

private lemma isUnit_det_gl {E : Type*} [CommRing E] {n : ℕ} (u : GL (Fin n) E) :
    IsUnit (u : Matrix (Fin n) (Fin n) E).det :=
  (Matrix.GeneralLinearGroup.det u).isUnit

private lemma mul_left_cancel_of_isUnit_det {E : Type*} [CommRing E] {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) (h : A * B = A * C) : B = C := by
  have h1 := congrArg (A⁻¹ * ·) h
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA] using h1

private lemma mul_right_cancel_of_isUnit_det {E : Type*} [CommRing E] {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) (h : B * A = C * A) : B = C := by
  have h1 := congrArg (· * A⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA] using h1

private lemma nonsing_inv_map_transpose {E : Type*} [CommRing E] {n : ℕ}
    (σ : E →+* E) {A : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) :
    (A⁻¹.map σ)ᵀ = ((A.map σ)ᵀ)⁻¹ := by
  apply mul_left_cancel_of_isUnit_det (isUnit_det_map_transpose σ hA)
  rw [Matrix.mul_nonsing_inv _ (isUnit_det_map_transpose σ hA), ← Matrix.transpose_mul,
    ← map_mul_eq, Matrix.nonsing_inv_mul _ hA, map_one_eq, Matrix.transpose_one]

private lemma isUnit_det_nonsing_inv {E : Type*} [CommRing E] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) : IsUnit (A⁻¹).det :=
  isUnit_iff_exists_inv.mpr ⟨A.det, by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hA,
    Matrix.det_one]⟩

private lemma val_inv_gl {E : Type*} [CommRing E] {n : ℕ} (u : GL (Fin n) E) :
    ((u⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = (u : Matrix (Fin n) (Fin n) E)⁻¹ := by
  apply mul_left_cancel_of_isUnit_det (isUnit_det_gl u)
  rw [Matrix.mul_nonsing_inv _ (isUnit_det_gl u)]
  exact u.mul_inv

private lemma nonsing_inv_conj {E : Type*} [CommRing E] {n : ℕ}
    (u : GL (Fin n) E) {A : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) :
    (u.1 * A * u.1⁻¹)⁻¹ = u.1 * A⁻¹ * u.1⁻¹ := by
  have hu : IsUnit u.1.det := isUnit_det_gl u
  have hdet : IsUnit (u.1 * A * u.1⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hu.mul hA).mul (isUnit_det_nonsing_inv hu)
  apply mul_left_cancel_of_isUnit_det hdet
  rw [Matrix.mul_nonsing_inv _ hdet]
  symm
  calc
    u.1 * A * u.1⁻¹ * (u.1 * A⁻¹ * u.1⁻¹)
        = u.1 * A * (u.1⁻¹ * u.1) * A⁻¹ * u.1⁻¹ := by simp [Matrix.mul_assoc]
    _ = u.1 * (A * A⁻¹) * u.1⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hu]; simp [Matrix.mul_assoc]
    _ = u.1 * u.1⁻¹ := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hu

/-! ### Section 1: Unitary Lie algebra -/

/-- A square matrix `X` lies in the Lie algebra of the unitary group associated with
an involution (or ring endomorphism) `σ` and Hermitian matrix `H` when
`(X.map σ)ᵀ * H + H * X = 0`. -/
def IsUnitaryLie {E : Type*} [Ring E] {n : ℕ}
    (σ : E →+* E) (H X : Matrix (Fin n) (Fin n) E) : Prop :=
  (X.map σ)ᵀ * H + H * X = 0

/-- Definitional unfolding of `IsUnitaryLie`. -/
theorem isUnitaryLie_def {E : Type*} [Ring E] {n : ℕ}
    (σ : E →+* E) (H X : Matrix (Fin n) (Fin n) E) :
    IsUnitaryLie σ H X ↔ (X.map σ)ᵀ * H + H * X = 0 := by
  rfl

/-- The zero matrix lies in the unitary Lie algebra. -/
@[simp]
theorem isUnitaryLie_zero {E : Type*} [Ring E] {n : ℕ}
    (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E) :
    IsUnitaryLie σ H 0 := by
  rw [isUnitaryLie_def]
  have h0 : ((0 : Matrix (Fin n) (Fin n) E).map σ) = 0 := by ext i j; simp
  rw [h0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- The unitary Lie algebra is closed under addition. -/
theorem IsUnitaryLie.add {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X Y : Matrix (Fin n) (Fin n) E}
    (hX : IsUnitaryLie σ H X) (hY : IsUnitaryLie σ H Y) :
    IsUnitaryLie σ H (X + Y) := by
  rw [isUnitaryLie_def] at hX hY ⊢
  rw [map_add_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  calc
    (X.map σ)ᵀ * H + (Y.map σ)ᵀ * H + (H * X + H * Y)
        = ((X.map σ)ᵀ * H + H * X) + ((Y.map σ)ᵀ * H + H * Y) := by abel
    _ = 0 := by rw [hX, hY, add_zero]

/-- The unitary Lie algebra is closed under negation. -/
theorem IsUnitaryLie.neg {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hX : IsUnitaryLie σ H X) :
    IsUnitaryLie σ H (-X) := by
  rw [isUnitaryLie_def] at hX ⊢
  rw [map_neg_eq, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hX, neg_zero]

/-- The unitary Lie algebra is closed under subtraction. -/
theorem IsUnitaryLie.sub {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X Y : Matrix (Fin n) (Fin n) E}
    (hX : IsUnitaryLie σ H X) (hY : IsUnitaryLie σ H Y) :
    IsUnitaryLie σ H (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg

/-- The unitary Lie algebra is closed under scalar multiplication by `σ`-fixed scalars. -/
theorem IsUnitaryLie.smul_of_fixed {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hX : IsUnitaryLie σ H X) {c : E} (hc : σ c = c) :
    IsUnitaryLie σ H (c • X) := by
  rw [isUnitaryLie_def] at hX ⊢
  rw [map_smul_eq, hc, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, hX, smul_zero]

/-- The unitary Lie algebra is closed under the matrix commutator `[X, Y] = X * Y - Y * X`. -/
theorem IsUnitaryLie.lie_bracket {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X Y : Matrix (Fin n) (Fin n) E}
    (hX : IsUnitaryLie σ H X) (hY : IsUnitaryLie σ H Y) :
    IsUnitaryLie σ H (X * Y - Y * X) := by
  rw [isUnitaryLie_def] at hX hY ⊢
  have hX' : (X.map σ)ᵀ * H = -(H * X) := eq_neg_of_add_eq_zero_left hX
  have hY' : (Y.map σ)ᵀ * H = -(H * Y) := eq_neg_of_add_eq_zero_left hY
  have hXY : ((X * Y).map σ)ᵀ * H = H * (Y * X) := by
    rw [map_mul_eq, Matrix.transpose_mul, Matrix.mul_assoc, hX', Matrix.mul_neg,
      ← Matrix.mul_assoc, hY', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hYX : ((Y * X).map σ)ᵀ * H = H * (X * Y) := by
    rw [map_mul_eq, Matrix.transpose_mul, Matrix.mul_assoc, hY', Matrix.mul_neg,
      ← Matrix.mul_assoc, hX', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [map_sub_eq, Matrix.transpose_sub, Matrix.sub_mul, hXY, hYX, Matrix.mul_sub]
  abel

/-- The unitary Lie algebra is stable under conjugation by elements of `BruhatTits.unitaryGroup`. -/
theorem IsUnitaryLie.conj_of_mem_unitaryGroup {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hX : IsUnitaryLie σ H X) {u : GL (Fin n) E}
    (hu : u ∈ BruhatTits.unitaryGroup σ H) :
    IsUnitaryLie σ H (u.1 * X * u.1⁻¹) := by
  rw [isUnitaryLie_def] at hX ⊢
  have hu_eq : (u.1.map σ)ᵀ * H * u.1 = H := (BruhatTits.mem_unitaryGroup_iff).mp hu
  have huinv_eq : (u.1⁻¹.map σ)ᵀ * H * u.1⁻¹ = H := by
    have h := (BruhatTits.mem_unitaryGroup_iff).mp (Subgroup.inv_mem _ hu)
    rwa [val_inv_gl] at h
  have h1 : (u.1.map σ)ᵀ * H = H * u.1⁻¹ := by
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_gl u)] using
      congrArg (· * u.1⁻¹) hu_eq
  have h2 : (u.1⁻¹.map σ)ᵀ * H = H * u.1 := by
    simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_gl u)] using
      congrArg (· * u.1) huinv_eq
  have hX' : (X.map σ)ᵀ * H = -(H * X) := eq_neg_of_add_eq_zero_left hX
  calc
    ((u.1 * X * u.1⁻¹).map σ)ᵀ * H + H * (u.1 * X * u.1⁻¹)
        = (u.1⁻¹.map σ)ᵀ * ((X.map σ)ᵀ * ((u.1.map σ)ᵀ * H)) + H * (u.1 * X * u.1⁻¹) := by
            rw [map_mul_eq, map_mul_eq]
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (u.1⁻¹.map σ)ᵀ * ((X.map σ)ᵀ * H) * u.1⁻¹ + H * (u.1 * X * u.1⁻¹) := by
            rw [h1]; simp [Matrix.mul_assoc]
    _ = -(((u.1⁻¹.map σ)ᵀ * H) * X * u.1⁻¹) + H * (u.1 * X * u.1⁻¹) := by
            rw [hX']; simp [Matrix.mul_assoc]
    _ = -(H * (u.1 * X * u.1⁻¹)) + H * (u.1 * X * u.1⁻¹) := by
            rw [h2]; simp [Matrix.mul_assoc]
    _ = 0 := neg_add_cancel _

/-- For the identity Hermitian form `H = 1` and `σ = starRingEnd E`, `IsUnitaryLie` coincides with
`Matrix.IsSkewHermitian`. -/
theorem isUnitaryLie_one_iff_isSkewHermitian {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) :
    IsUnitaryLie (starRingEnd E) (1 : Matrix (Fin n) (Fin n) E) X ↔ X.IsSkewHermitian := by
  rw [isUnitaryLie_def, Matrix.isSkewHermitian_def, Matrix.mul_one, Matrix.one_mul]
  have hconj : (X.map (starRingEnd E))ᵀ = Xᴴ := by ext i j; rfl
  rw [hconj, add_eq_zero_iff_eq_neg]

/-! ### Section 2: Cayley transform and unitary bijection -/

/-- The matrix Cayley transform `X ↦ (1 + X) * (1 - X)⁻¹`. -/
noncomputable def cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  (1 + X) * (1 - X)⁻¹

/-- Definitional unfolding of `cayleyTransform`. -/
theorem cayleyTransform_def {E : Type*} [CommRing E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) :
    cayleyTransform X = (1 + X) * (1 - X)⁻¹ := by
  rfl

/-- The inverse matrix Cayley transform `g ↦ (g - 1) * (g + 1)⁻¹`. -/
noncomputable def invCayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  (g - 1) * (g + 1)⁻¹

/-- Definitional unfolding of `invCayleyTransform`. -/
theorem invCayleyTransform_def {E : Type*} [CommRing E] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) E) :
    invCayleyTransform g = (g - 1) * (g + 1)⁻¹ := by
  rfl

/-- The Cayley transform maps `0` to `1`. -/
@[simp]
theorem cayleyTransform_zero {E : Type*} [CommRing E] {n : ℕ} :
    cayleyTransform (0 : Matrix (Fin n) (Fin n) E) = 1 := by
  rw [cayleyTransform_def, add_zero, sub_zero]
  exact Matrix.mul_nonsing_inv (1 : Matrix (Fin n) (Fin n) E) (by simp)

/-- The inverse Cayley transform maps `1` to `0`. -/
@[simp]
theorem invCayleyTransform_one {E : Type*} [CommRing E] {n : ℕ} :
    invCayleyTransform (1 : Matrix (Fin n) (Fin n) E) = 0 := by
  rw [invCayleyTransform_def, sub_self, Matrix.zero_mul]

/-- The matrices `1 + X` and `1 - X` commute. -/
theorem commute_one_add_one_sub {E : Type*} [CommRing E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) :
    Commute (1 + X) (1 - X) := by
  change (1 + X) * (1 - X) = (1 - X) * (1 + X)
  noncomm_ring

/-- Alternative factor ordering `cayleyTransform X = (1 - X)⁻¹ * (1 + X)`. -/
theorem cayleyTransform_eq_inv_mul {E : Type*} [CommRing E] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    cayleyTransform X = (1 - X)⁻¹ * (1 + X) := by
  rw [cayleyTransform_def]
  apply mul_left_cancel_of_isUnit_det hX
  apply mul_right_cancel_of_isUnit_det hX
  calc
    (1 - X) * ((1 + X) * (1 - X)⁻¹) * (1 - X)
        = (1 - X) * (1 + X) * ((1 - X)⁻¹ * (1 - X)) := by simp [Matrix.mul_assoc]
    _ = (1 - X) * (1 + X) := by rw [Matrix.nonsing_inv_mul _ hX, Matrix.mul_one]
    _ = (1 + X) * (1 - X) := (commute_one_add_one_sub X).symm
    _ = ((1 - X) * (1 - X)⁻¹) * (1 + X) * (1 - X) := by
          rw [Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]
    _ = (1 - X) * ((1 - X)⁻¹ * (1 + X)) * (1 - X) := by simp [Matrix.mul_assoc]

/-- Right multiplication of `cayleyTransform X` by `1 - X` yields `1 + X`. -/
theorem cayleyTransform_mul_one_sub {E : Type*} [CommRing E] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    cayleyTransform X * (1 - X) = 1 + X := by
  rw [cayleyTransform_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX, Matrix.mul_one]

/-- Left multiplication of `cayleyTransform X` by `1 - X` yields `1 + X`. -/
theorem one_sub_mul_cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    (1 - X) * cayleyTransform X = 1 + X := by
  rw [cayleyTransform_eq_inv_mul hX, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX,
    Matrix.one_mul]

/-- Exact formula `1 + cayleyTransform X = 2 • (1 - X)⁻¹`. -/
theorem one_add_cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    1 + cayleyTransform X = (2 : E) • (1 - X)⁻¹ := by
  rw [cayleyTransform_def]
  calc
    1 + (1 + X) * (1 - X)⁻¹
        = (1 - X) * (1 - X)⁻¹ + (1 + X) * (1 - X)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hX]
    _ = ((1 - X) + (1 + X)) * (1 - X)⁻¹ := by rw [← Matrix.add_mul]
    _ = ((2 : E) • (1 : Matrix (Fin n) (Fin n) E)) * (1 - X)⁻¹ := by
          congr 1; rw [two_smul]; abel
    _ = (2 : E) • (1 - X)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]

/-- Invertibility of `1 + cayleyTransform X` when `2` and `(1 - X).det` are units. -/
theorem isUnit_det_one_add_cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    (h2 : IsUnit (2 : E)) {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    IsUnit (1 + cayleyTransform X).det := by
  rw [one_add_cayleyTransform hX, Matrix.det_smul, Fintype.card_fin]
  exact (h2.pow n).mul (isUnit_det_nonsing_inv hX)

/-- Exact formula `cayleyTransform X - 1 = 2 • (X * (1 - X)⁻¹)`. -/
theorem cayleyTransform_sub_one {E : Type*} [CommRing E] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    cayleyTransform X - 1 = (2 : E) • (X * (1 - X)⁻¹) := by
  rw [cayleyTransform_def]
  calc
    (1 + X) * (1 - X)⁻¹ - 1
        = (1 + X) * (1 - X)⁻¹ - (1 - X) * (1 - X)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hX]
    _ = ((1 + X) - (1 - X)) * (1 - X)⁻¹ := by rw [← Matrix.sub_mul]
    _ = ((2 : E) • X) * (1 - X)⁻¹ := by congr 1; rw [two_smul]; abel
    _ = (2 : E) • (X * (1 - X)⁻¹) := by rw [Matrix.smul_mul]

/-- Exact formula `1 - invCayleyTransform g = 2 • (g + 1)⁻¹`. -/
theorem one_sub_invCayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {g : Matrix (Fin n) (Fin n) E} (hg : IsUnit (1 + g).det) :
    1 - invCayleyTransform g = (2 : E) • (g + 1)⁻¹ := by
  have hg' : IsUnit (g + 1).det := by rwa [add_comm]
  rw [invCayleyTransform_def]
  calc
    1 - (g - 1) * (g + 1)⁻¹
        = (g + 1) * (g + 1)⁻¹ - (g - 1) * (g + 1)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hg']
    _ = ((g + 1) - (g - 1)) * (g + 1)⁻¹ := by rw [← Matrix.sub_mul]
    _ = ((2 : E) • (1 : Matrix (Fin n) (Fin n) E)) * (g + 1)⁻¹ := by
          congr 1; rw [two_smul]; abel
    _ = (2 : E) • (g + 1)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]

/-- Invertibility of `1 - invCayleyTransform g` when `2` and `(1 + g).det` are units. -/
theorem isUnit_det_one_sub_invCayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    (h2 : IsUnit (2 : E)) {g : Matrix (Fin n) (Fin n) E} (hg : IsUnit (1 + g).det) :
    IsUnit (1 - invCayleyTransform g).det := by
  have hg' : IsUnit (g + 1).det := by rwa [add_comm]
  rw [one_sub_invCayleyTransform hg, Matrix.det_smul, Fintype.card_fin]
  exact (h2.pow n).mul (isUnit_det_nonsing_inv hg')

/-- Exact formula `1 + invCayleyTransform g = 2 • (g * (g + 1)⁻¹)`. -/
theorem one_add_invCayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {g : Matrix (Fin n) (Fin n) E} (hg : IsUnit (1 + g).det) :
    1 + invCayleyTransform g = (2 : E) • (g * (g + 1)⁻¹) := by
  have hg' : IsUnit (g + 1).det := by rwa [add_comm]
  rw [invCayleyTransform_def]
  calc
    1 + (g - 1) * (g + 1)⁻¹
        = (g + 1) * (g + 1)⁻¹ + (g - 1) * (g + 1)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hg']
    _ = ((g + 1) + (g - 1)) * (g + 1)⁻¹ := by rw [← Matrix.add_mul]
    _ = ((2 : E) • g) * (g + 1)⁻¹ := by congr 1; rw [two_smul]; abel
    _ = (2 : E) • (g * (g + 1)⁻¹) := by rw [Matrix.smul_mul]

/-- Left inverse property `invCayleyTransform (cayleyTransform X) = X`. -/
theorem invCayleyTransform_cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    (h2 : IsUnit (2 : E)) {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    invCayleyTransform (cayleyTransform X) = X := by
  have h1c : IsUnit (cayleyTransform X + 1).det := by
    rw [add_comm]; exact isUnit_det_one_add_cayleyTransform h2 hX
  apply mul_right_cancel_of_isUnit_det h1c
  rw [invCayleyTransform_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1c, Matrix.mul_one,
    cayleyTransform_sub_one hX, add_comm, one_add_cayleyTransform hX, Matrix.mul_smul]

/-- Right inverse property `cayleyTransform (invCayleyTransform g) = g`. -/
theorem cayleyTransform_invCayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    (h2 : IsUnit (2 : E)) {g : Matrix (Fin n) (Fin n) E} (hg : IsUnit (1 + g).det) :
    cayleyTransform (invCayleyTransform g) = g := by
  have h1i : IsUnit (1 - invCayleyTransform g).det :=
    isUnit_det_one_sub_invCayleyTransform h2 hg
  apply mul_right_cancel_of_isUnit_det h1i
  rw [cayleyTransform_mul_one_sub h1i, one_add_invCayleyTransform hg,
    one_sub_invCayleyTransform hg, Matrix.mul_smul]

/-- For `X` in the unitary Lie algebra of `(σ, H)` with invertible `1 - X`, the Cayley
transform preserves the Hermitian form `H`. -/
theorem sigmaTranspose_cayleyTransform_mul_mul {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hX_lie : IsUnitaryLie σ H X) (hX : IsUnit (1 - X).det) :
    ((cayleyTransform X).map σ)ᵀ * H * cayleyTransform X = H := by
  rw [isUnitaryLie_def] at hX_lie
  have hX' : (X.map σ)ᵀ * H = -(H * X) := eq_neg_of_add_eq_zero_left hX_lie
  have hsub : ((1 - X).map σ)ᵀ * H = H * (1 + X) := by
    rw [map_sub_eq, map_one_eq, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.one_mul, hX', Matrix.mul_add, Matrix.mul_one, sub_neg_eq_add]
  have hadd : ((1 + X).map σ)ᵀ * H = H * (1 - X) := by
    rw [map_add_eq, map_one_eq, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul,
      Matrix.one_mul, hX', Matrix.mul_sub, Matrix.mul_one, ← sub_eq_add_neg]
  apply mul_left_cancel_of_isUnit_det (isUnit_det_map_transpose σ hX)
  apply mul_right_cancel_of_isUnit_det hX
  have hLHS :
      ((1 - X).map σ)ᵀ * (((cayleyTransform X).map σ)ᵀ * H * cayleyTransform X) * (1 - X) =
        ((1 + X).map σ)ᵀ * H * (1 + X) := by
    calc
      ((1 - X).map σ)ᵀ * (((cayleyTransform X).map σ)ᵀ * H * cayleyTransform X) * (1 - X)
          = (((cayleyTransform X * (1 - X)).map σ)ᵀ) * H * (cayleyTransform X * (1 - X)) := by
              rw [map_mul_eq]
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((1 + X).map σ)ᵀ * H * (1 + X) := by rw [cayleyTransform_mul_one_sub hX]
  rw [hLHS, hadd, Matrix.mul_assoc, (commute_one_add_one_sub X).symm, ← Matrix.mul_assoc, ← hsub]

/-- When `H` is nondegenerate, `cayleyTransform X` has unit determinant for every `X` in the
unitary Lie algebra with invertible `1 - X`. -/
theorem isUnit_det_cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hH : IsUnit H.det) (hX_lie : IsUnitaryLie σ H X) (hX : IsUnit (1 - X).det) :
    IsUnit (cayleyTransform X).det := by
  rw [isUnitaryLie_def] at hX_lie
  have hX' : (X.map σ)ᵀ * H = -(H * X) := eq_neg_of_add_eq_zero_left hX_lie
  have hsub : ((1 - X).map σ)ᵀ * H = H * (1 + X) := by
    rw [map_sub_eq, map_one_eq, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.one_mul, hX', Matrix.mul_add, Matrix.mul_one, sub_neg_eq_add]
  have hdet_eq : σ (1 - X).det * H.det = H.det * (1 + X).det := by
    have h := congrArg Matrix.det hsub
    rw [Matrix.det_mul, Matrix.det_mul, det_map_transpose] at h
    exact h
  have h1add : IsUnit (1 + X).det := by
    have hmul : IsUnit (H.det * (1 + X).det) := by
      rw [← hdet_eq]; exact (hX.map σ).mul hH
    exact isUnit_of_mul_isUnit_right hmul
  rw [cayleyTransform_def, Matrix.det_mul]
  exact h1add.mul (isUnit_det_nonsing_inv hX)

/-- The Cayley transform packaged as an element of `GL (Fin n) E` for a nondegenerate Hermitian
form `H`. -/
noncomputable def cayleyTransformGL {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hH : IsUnit H.det) (hX_lie : IsUnitaryLie σ H X) (hX : IsUnit (1 - X).det) :
    GL (Fin n) E :=
  Matrix.GeneralLinearGroup.mk'' (cayleyTransform X) (isUnit_det_cayleyTransform hH hX_lie hX)

/-- The underlying matrix of `cayleyTransformGL` is `cayleyTransform X`. -/
@[simp]
theorem coe_cayleyTransformGL {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hH : IsUnit H.det) (hX_lie : IsUnitaryLie σ H X) (hX : IsUnit (1 - X).det) :
    (cayleyTransformGL hH hX_lie hX : Matrix (Fin n) (Fin n) E) = cayleyTransform X := by
  rfl

/-- `cayleyTransformGL` lands in `BruhatTits.unitaryGroup σ H`. -/
theorem cayleyTransformGL_mem_unitaryGroup {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H X : Matrix (Fin n) (Fin n) E}
    (hH : IsUnit H.det) (hX_lie : IsUnitaryLie σ H X) (hX : IsUnit (1 - X).det) :
    cayleyTransformGL hH hX_lie hX ∈ BruhatTits.unitaryGroup σ H := by
  rw [BruhatTits.mem_unitaryGroup_iff, coe_cayleyTransformGL]
  exact sigmaTranspose_cayleyTransform_mul_mul hX_lie hX

/-- The inverse Cayley transform sends unitary group elements `g` with invertible `1 + g`
into the unitary Lie algebra. -/
theorem isUnitaryLie_invCayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H : Matrix (Fin n) (Fin n) E} {g : GL (Fin n) E}
    (hg : g ∈ BruhatTits.unitaryGroup σ H)
    (hg1 : IsUnit (1 + (g : Matrix (Fin n) (Fin n) E)).det) :
    IsUnitaryLie σ H (invCayleyTransform (g : Matrix (Fin n) (Fin n) E)) := by
  rw [isUnitaryLie_def]
  set M : Matrix (Fin n) (Fin n) E := (g : Matrix (Fin n) (Fin n) E)
  have hM_unit : (M.map σ)ᵀ * H * M = H := (BruhatTits.mem_unitaryGroup_iff).mp hg
  have hM1 : IsUnit (M + 1).det := by rwa [add_comm]
  apply mul_left_cancel_of_isUnit_det (isUnit_det_map_transpose σ hM1)
  apply mul_right_cancel_of_isUnit_det hM1
  rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add ((M + 1).map σ)ᵀ, Matrix.add_mul]
  have hleft :
      ((M + 1).map σ)ᵀ * (((invCayleyTransform M).map σ)ᵀ * H) * (M + 1) =
        ((M - 1).map σ)ᵀ * H * (M + 1) := by
    rw [invCayleyTransform_def, map_mul_eq, Matrix.transpose_mul,
      nonsing_inv_map_transpose σ hM1]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ (isUnit_det_map_transpose σ hM1), Matrix.one_mul]
  have hright :
      ((M + 1).map σ)ᵀ * (H * invCayleyTransform M) * (M + 1) =
        ((M + 1).map σ)ᵀ * H * (M - 1) := by
    rw [invCayleyTransform_def]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hM1, Matrix.mul_one]
  rw [hleft, hright, map_sub_eq, map_add_eq, map_one_eq, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_one]
  calc
    ((M.map σ)ᵀ - 1) * H * (M + 1) + ((M.map σ)ᵀ + 1) * H * (M - 1)
        = ((M.map σ)ᵀ * H * M - H) + ((M.map σ)ᵀ * H * M - H) := by noncomm_ring
    _ = 0 := by rw [hM_unit, sub_self, add_zero]

/-- Bijection via the Cayley transform between regular elements of the unitary Lie algebra
and unitary group elements with invertible `1 + g`. -/
noncomputable def unitaryCayleyEquiv {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H : Matrix (Fin n) (Fin n) E}
    (h2 : IsUnit (2 : E)) (hH : IsUnit H.det) :
    {X : Matrix (Fin n) (Fin n) E // IsUnitaryLie σ H X ∧ IsUnit (1 - X).det} ≃
      {g : BruhatTits.unitaryGroup σ H //
        IsUnit (1 + (g.1 : Matrix (Fin n) (Fin n) E)).det} where
  toFun X :=
    ⟨⟨cayleyTransformGL hH X.2.1 X.2.2, cayleyTransformGL_mem_unitaryGroup hH X.2.1 X.2.2⟩,
      isUnit_det_one_add_cayleyTransform h2 X.2.2⟩
  invFun g :=
    ⟨invCayleyTransform (g.1.1 : Matrix (Fin n) (Fin n) E),
      isUnitaryLie_invCayleyTransform g.1.2 g.2,
      isUnit_det_one_sub_invCayleyTransform h2 g.2⟩
  left_inv X := by
    ext1; exact invCayleyTransform_cayleyTransform h2 X.2.2
  right_inv g := by
    ext1; apply Subtype.ext; apply Units.ext
    exact cayleyTransform_invCayleyTransform h2 g.2

/-- Underlying matrix formula for the forward direction of `unitaryCayleyEquiv`. -/
@[simp]
theorem unitaryCayleyEquiv_apply_val {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H : Matrix (Fin n) (Fin n) E}
    (h2 : IsUnit (2 : E)) (hH : IsUnit H.det)
    (X : {X : Matrix (Fin n) (Fin n) E // IsUnitaryLie σ H X ∧ IsUnit (1 - X).det}) :
    ((unitaryCayleyEquiv h2 hH X).1.1 : Matrix (Fin n) (Fin n) E) = cayleyTransform X.1 := by
  rfl

/-- Underlying matrix formula for the inverse direction of `unitaryCayleyEquiv`. -/
@[simp]
theorem unitaryCayleyEquiv_symm_apply_val {E : Type*} [CommRing E] {n : ℕ}
    {σ : E →+* E} {H : Matrix (Fin n) (Fin n) E}
    (h2 : IsUnit (2 : E)) (hH : IsUnit H.det)
    (g : {g : BruhatTits.unitaryGroup σ H //
      IsUnit (1 + (g.1 : Matrix (Fin n) (Fin n) E)).det}) :
    ((unitaryCayleyEquiv h2 hH).symm g).1 =
      invCayleyTransform (g.1.1 : Matrix (Fin n) (Fin n) E) := by
  rfl

/-- Conjugation equivariance of `cayleyTransform` under `GL (Fin n) E`. -/
theorem cayleyTransform_conj {E : Type*} [CommRing E] {n : ℕ}
    (u : GL (Fin n) E) {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    cayleyTransform (u.1 * X * u.1⁻¹) = u.1 * cayleyTransform X * u.1⁻¹ := by
  have hu : IsUnit u.1.det := isUnit_det_gl u
  have h1sub : 1 - u.1 * X * u.1⁻¹ = u.1 * (1 - X) * u.1⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu]
  have h1add : 1 + u.1 * X * u.1⁻¹ = u.1 * (1 + X) * u.1⁻¹ := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_nonsing_inv _ hu]
  rw [cayleyTransform_def, h1add, h1sub, nonsing_inv_conj u hX, cayleyTransform_def]
  calc
    u.1 * (1 + X) * u.1⁻¹ * (u.1 * (1 - X)⁻¹ * u.1⁻¹)
        = u.1 * (1 + X) * (u.1⁻¹ * u.1) * (1 - X)⁻¹ * u.1⁻¹ := by simp [Matrix.mul_assoc]
    _ = u.1 * ((1 + X) * (1 - X)⁻¹) * u.1⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hu]; simp [Matrix.mul_assoc]

/-- Inverse-conjugation equivariance of `cayleyTransform` under `GL (Fin n) E`. -/
theorem cayleyTransform_conj_inv {E : Type*} [CommRing E] {n : ℕ}
    (u : GL (Fin n) E) {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    cayleyTransform (u.1⁻¹ * X * u.1) = u.1⁻¹ * cayleyTransform X * u.1 := by
  have h := cayleyTransform_conj u⁻¹ hX
  have h1 : ((u⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)⁻¹ = u.1 := by
    rw [← val_inv_gl u⁻¹, inv_inv]
  rw [h1, val_inv_gl u] at h
  exact h

/-- Conjugation equivariance of `invCayleyTransform` under `GL (Fin n) E`. -/
theorem invCayleyTransform_conj {E : Type*} [CommRing E] {n : ℕ}
    (u : GL (Fin n) E) {g : Matrix (Fin n) (Fin n) E} (hg : IsUnit (1 + g).det) :
    invCayleyTransform (u.1 * g * u.1⁻¹) = u.1 * invCayleyTransform g * u.1⁻¹ := by
  have hu : IsUnit u.1.det := isUnit_det_gl u
  have hg' : IsUnit (g + 1).det := by rwa [add_comm]
  have hsub : u.1 * g * u.1⁻¹ - 1 = u.1 * (g - 1) * u.1⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu]
  have hadd : u.1 * g * u.1⁻¹ + 1 = u.1 * (g + 1) * u.1⁻¹ := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_nonsing_inv _ hu]
  rw [invCayleyTransform_def, hsub, hadd, nonsing_inv_conj u hg', invCayleyTransform_def]
  calc
    u.1 * (g - 1) * u.1⁻¹ * (u.1 * (g + 1)⁻¹ * u.1⁻¹)
        = u.1 * (g - 1) * (u.1⁻¹ * u.1) * (g + 1)⁻¹ * u.1⁻¹ := by simp [Matrix.mul_assoc]
    _ = u.1 * ((g - 1) * (g + 1)⁻¹) * u.1⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hu]; simp [Matrix.mul_assoc]

/-- A matrix `u` commutes with `cayleyTransform X` if and only if it commutes with `X`. -/
theorem mem_centralizer_cayleyTransform_iff {E : Type*} [CommRing E] {n : ℕ}
    (h2 : IsUnit (2 : E)) {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det)
    (u : Matrix (Fin n) (Fin n) E) :
    u * cayleyTransform X = cayleyTransform X * u ↔ u * X = X * u := by
  constructor
  · intro hcomm
    have h1 : u * (1 + cayleyTransform X) = (1 + cayleyTransform X) * u := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
    rw [one_add_cayleyTransform hX, Matrix.mul_smul, Matrix.smul_mul] at h1
    rcases h2 with ⟨c, hc⟩
    have hinv : u * (1 - X)⁻¹ = (1 - X)⁻¹ * u := by
      simpa [smul_smul, ← hc] using congrArg (c⁻¹.1 • ·) h1
    have hsub : (1 - X) * u = u * (1 - X) := by
      calc
        (1 - X) * u = (1 - X) * (u * ((1 - X)⁻¹ * (1 - X))) := by
              rw [Matrix.nonsing_inv_mul _ hX, Matrix.mul_one]
        _ = (1 - X) * ((u * (1 - X)⁻¹) * (1 - X)) := by rw [Matrix.mul_assoc]
        _ = (1 - X) * (((1 - X)⁻¹ * u) * (1 - X)) := by rw [hinv]
        _ = ((1 - X) * (1 - X)⁻¹) * u * (1 - X) := by simp [Matrix.mul_assoc]
        _ = u * (1 - X) := by rw [Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at hsub
    have hneg : -(X * u) = -(u * X) := by
      simpa [sub_eq_add_neg, add_assoc] using congrArg (· - u) hsub
    exact (neg_inj.mp hneg).symm
  · intro hcomm
    have hsub : u * (1 - X) = (1 - X) * u := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
    have hadd : u * (1 + X) = (1 + X) * u := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
    have hinv : u * (1 - X)⁻¹ = (1 - X)⁻¹ * u := by
      apply mul_left_cancel_of_isUnit_det hX
      rw [← Matrix.mul_assoc, ← hsub, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX,
        Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]
    rw [cayleyTransform_def, ← Matrix.mul_assoc, hadd, Matrix.mul_assoc, hinv, ← Matrix.mul_assoc]

/-! ### Section 3: Cayley differential, Jacobian determinant, and orbital integral descent -/

/-- Exact algebraic difference identity for the matrix Cayley transform:
`cayleyTransform Y - cayleyTransform X = 2 • ((1 - X)⁻¹ * (Y - X) * (1 - Y)⁻¹)`. -/
theorem cayleyTransform_sub_cayleyTransform {E : Type*} [CommRing E] {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) E}
    (hX : IsUnit (1 - X).det) (hY : IsUnit (1 - Y).det) :
    cayleyTransform Y - cayleyTransform X =
      (2 : E) • ((1 - X)⁻¹ * (Y - X) * (1 - Y)⁻¹) := by
  apply mul_left_cancel_of_isUnit_det hX
  apply mul_right_cancel_of_isUnit_det hY
  have hLHS :
      (1 - X) * (cayleyTransform Y - cayleyTransform X) * (1 - Y) =
        (1 - X) * (1 + Y) - (1 + X) * (1 - Y) := by
    rw [Matrix.mul_sub (1 - X), Matrix.sub_mul _ _ (1 - Y),
      Matrix.mul_assoc (1 - X) (cayleyTransform Y) (1 - Y),
      cayleyTransform_mul_one_sub hY, one_sub_mul_cayleyTransform hX]
  have hRHS :
      (1 - X) * ((2 : E) • ((1 - X)⁻¹ * (Y - X) * (1 - Y)⁻¹)) * (1 - Y) =
        (2 : E) • (Y - X) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      (1 - X) * ((1 - X)⁻¹ * (Y - X) * (1 - Y)⁻¹) * (1 - Y)
          = ((1 - X) * (1 - X)⁻¹) * (Y - X) * ((1 - Y)⁻¹ * (1 - Y)) := by
              simp [Matrix.mul_assoc]
      _ = Y - X := by
            rw [Matrix.mul_nonsing_inv _ hX, Matrix.nonsing_inv_mul _ hY,
              Matrix.one_mul, Matrix.mul_one]
  rw [hLHS, hRHS, two_smul]
  noncomm_ring

/-- The differential of the matrix Cayley transform at `X`, acting by
`Y ↦ 2 • ((1 - X)⁻¹ * Y * (1 - X)⁻¹)`. -/
noncomputable def cayleyDifferential {E : Type*} [CommRing E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n) (Fin n) E →ₗ[E] Matrix (Fin n) (Fin n) E :=
  (2 : E) • ((LinearMap.mulLeft E (1 - X)⁻¹).comp (LinearMap.mulRight E (1 - X)⁻¹))

/-- Evaluation formula for `cayleyDifferential`. -/
@[simp]
theorem cayleyDifferential_apply {E : Type*} [CommRing E] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) E) :
    cayleyDifferential X Y = (2 : E) • ((1 - X)⁻¹ * Y * (1 - X)⁻¹) := by
  simp [cayleyDifferential, Matrix.mul_assoc]

private lemma toMatrix_mulLeft_stdBasis {E : Type*} [CommRing E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) :
    LinearMap.toMatrix (Matrix.stdBasis E (Fin n) (Fin n))
        (Matrix.stdBasis E (Fin n) (Fin n)) (LinearMap.mulLeft E A) =
      A ⊗ₖ (1 : Matrix (Fin n) (Fin n) E) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [LinearMap.toMatrix_apply, Matrix.kroneckerMap_apply]
  have hrepr :
      (Matrix.stdBasis E (Fin n) (Fin n)).repr
          (LinearMap.mulLeft E A (Matrix.stdBasis E (Fin n) (Fin n) (k, l))) (i, j) =
        (A * Matrix.stdBasis E (Fin n) (Fin n) (k, l)) i j := by
    simp [Matrix.stdBasis]
  rw [hrepr, Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [Matrix.stdBasis_eq_single, Matrix.single_apply, Matrix.one_apply, eq_comm]
  · intro r _ hr
    simp [Matrix.stdBasis_eq_single, Ne.symm hr]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma toMatrix_mulRight_stdBasis {E : Type*} [CommRing E] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) :
    LinearMap.toMatrix (Matrix.stdBasis E (Fin n) (Fin n))
        (Matrix.stdBasis E (Fin n) (Fin n)) (LinearMap.mulRight E B) =
      (1 : Matrix (Fin n) (Fin n) E) ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [LinearMap.toMatrix_apply, Matrix.kroneckerMap_apply]
  have hrepr :
      (Matrix.stdBasis E (Fin n) (Fin n)).repr
          (LinearMap.mulRight E B (Matrix.stdBasis E (Fin n) (Fin n) (k, l))) (i, j) =
        (Matrix.stdBasis E (Fin n) (Fin n) (k, l) * B) i j := by
    simp [Matrix.stdBasis]
  rw [hrepr, Matrix.mul_apply, Finset.sum_eq_single l]
  · simp [Matrix.stdBasis_eq_single, Matrix.single_apply, Matrix.one_apply,
      Matrix.transpose_apply, eq_comm]
  · intro r _ hr
    simp [Matrix.stdBasis_eq_single, Ne.symm hr]
  · intro hl; exact (hl (Finset.mem_univ l)).elim

/-- Determinant of left matrix multiplication on `Matrix (Fin n) (Fin n) E`. -/
theorem det_mulLeft_matrix {E : Type*} [CommRing E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) :
    LinearMap.det (LinearMap.mulLeft E A) = A.det ^ n := by
  rw [← LinearMap.det_toMatrix (Matrix.stdBasis E (Fin n) (Fin n)),
    toMatrix_mulLeft_stdBasis, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin]

/-- Determinant of right matrix multiplication on `Matrix (Fin n) (Fin n) E`. -/
theorem det_mulRight_matrix {E : Type*} [CommRing E] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) :
    LinearMap.det (LinearMap.mulRight E B) = B.det ^ n := by
  rw [← LinearMap.det_toMatrix (Matrix.stdBasis E (Fin n) (Fin n)),
    toMatrix_mulRight_stdBasis, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul,
    Matrix.det_transpose, Fintype.card_fin]

/-- Exact Jacobian determinant of `cayleyDifferential X` over a field `E`. -/
theorem det_cayleyDifferential {E : Type*} [Field E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) :
    LinearMap.det (cayleyDifferential X) =
      (2 : E) ^ (n * n) * ((1 - X).det)⁻¹ ^ (2 * n) := by
  have hfinrank : Module.finrank E (Matrix (Fin n) (Fin n) E) = n * n := by
    rw [Module.finrank_eq_card_basis (Matrix.stdBasis E (Fin n) (Fin n)),
      Fintype.card_prod, Fintype.card_fin]
  rw [cayleyDifferential, LinearMap.det_smul, hfinrank, LinearMap.det_comp,
    det_mulLeft_matrix, det_mulRight_matrix, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    ← pow_add, ← two_mul]

/-- Unit-Jacobian preservation for `cayleyDifferential X` with respect to any real-valued
absolute value `v` for which `v 2 = 1` and `v (1 - X).det = 1`. -/
theorem abs_det_cayleyDifferential_eq_one {E : Type*} [Field E] {n : ℕ}
    (v : AbsoluteValue E ℝ) {X : Matrix (Fin n) (Fin n) E}
    (h2 : v (2 : E) = 1) (hX : v (1 - X).det = 1) :
    v (LinearMap.det (cayleyDifferential X)) = 1 := by
  rw [det_cayleyDifferential, map_mul, map_pow, map_pow, map_inv₀, h2, hX, inv_one,
    one_pow, one_pow, mul_one]

/-- Unit-Jacobian preservation for `cayleyDifferential X` over a normed field `E` when
`‖(2 : E)‖ = 1` and `‖(1 - X).det‖ = 1`. -/
theorem norm_det_cayleyDifferential_eq_one {E : Type*} [NormedField E] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) E}
    (h2 : ‖(2 : E)‖ = 1) (hX : ‖(1 - X).det‖ = 1) :
    ‖LinearMap.det (cayleyDifferential X)‖ = 1 := by
  rw [det_cayleyDifferential, norm_mul, norm_pow, norm_pow, norm_inv, h2, hX, inv_one,
    one_pow, one_pow, mul_one]

/-- Exact orbital-integral descent along the Cayley transform for any measure `μ` on an orbit
parameter space `Ω`. -/
theorem orbitalIntegral_cayley_descent {E Ω : Type*} [CommRing E] {n : ℕ}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (u : Ω → GL (Fin n) E) {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det)
    (f : Matrix (Fin n) (Fin n) E → ℂ) :
    ∫ ω, f ((u ω).1⁻¹ * cayleyTransform X * (u ω).1) ∂μ =
      ∫ ω, (f ∘ cayleyTransform) ((u ω).1⁻¹ * X * (u ω).1) ∂μ := by
  congr 1
  ext ω
  simp only [Function.comp_apply, cayleyTransform_conj_inv (u ω) hX]

/-- The centralizer subgroup of a matrix `A` inside a subgroup `G ≤ GL (Fin n) E`. -/
def matrixCentralizerSubgroup {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (A : Matrix (Fin n) (Fin n) E) : Subgroup G where
  carrier := {g : G | (g.1 : Matrix (Fin n) (Fin n) E) * A = A * (g.1 : Matrix (Fin n) (Fin n) E)}
  mul_mem' {a b} ha hb := by
    change (a.1 : Matrix (Fin n) (Fin n) E) * (b.1 : Matrix (Fin n) (Fin n) E) * A =
      A * ((a.1 : Matrix (Fin n) (Fin n) E) * (b.1 : Matrix (Fin n) (Fin n) E))
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) E) * A = A * (1 : Matrix (Fin n) (Fin n) E)
    rw [Matrix.one_mul, Matrix.mul_one]
  inv_mem' {a} ha := by
    change ((a⁻¹ : G).1 : Matrix (Fin n) (Fin n) E) * A =
      A * ((a⁻¹ : G).1 : Matrix (Fin n) (Fin n) E)
    rw [Subgroup.coe_inv, val_inv_gl a.1]
    have ha_det : IsUnit (a.1 : Matrix (Fin n) (Fin n) E).det := isUnit_det_gl a.1
    apply mul_left_cancel_of_isUnit_det ha_det
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha_det, Matrix.one_mul,
      ← Matrix.mul_assoc, ha, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha_det, Matrix.mul_one]

/-- Membership criterion for `matrixCentralizerSubgroup`. -/
@[simp]
theorem mem_matrixCentralizerSubgroup_iff {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (A : Matrix (Fin n) (Fin n) E) (g : G) :
    g ∈ matrixCentralizerSubgroup G A ↔
      (g.1 : Matrix (Fin n) (Fin n) E) * A = A * (g.1 : Matrix (Fin n) (Fin n) E) := by
  rfl

/-- Equality of centralizer subgroups of `cayleyTransform X` and `X` inside any
`G ≤ GL (Fin n) E`. -/
theorem centralizerSubgroup_cayleyTransform_eq {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (h2 : IsUnit (2 : E))
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    matrixCentralizerSubgroup G (cayleyTransform X) = matrixCentralizerSubgroup G X := by
  ext g
  exact mem_centralizer_cayleyTransform_iff h2 hX (g.1 : Matrix (Fin n) (Fin n) E)

/-- The well-defined conjugation map `g ↦ g⁻¹ * A * g` on the right coset space
`C_G(A) \ G` given by `QuotientGroup.rightRel (matrixCentralizerSubgroup G A)`. -/
noncomputable def orbitConjQuot {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (A : Matrix (Fin n) (Fin n) E) :
    Quotient (QuotientGroup.rightRel (matrixCentralizerSubgroup G A)) →
      Matrix (Fin n) (Fin n) E :=
  Quotient.lift
    (fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) E)⁻¹ * A * (g.1 : Matrix (Fin n) (Fin n) E))
    (by
      intro x y hxy
      have hmem : y * x⁻¹ ∈ matrixCentralizerSubgroup G A :=
        (QuotientGroup.rightRel_apply).mp hxy
      rw [mem_matrixCentralizerSubgroup_iff] at hmem
      have hcomm :
          (y.1 : Matrix (Fin n) (Fin n) E) * (x.1 : Matrix (Fin n) (Fin n) E)⁻¹ * A =
            A * ((y.1 : Matrix (Fin n) (Fin n) E) * (x.1 : Matrix (Fin n) (Fin n) E)⁻¹) := by
        simpa [val_inv_gl] using hmem
      have hx_det : IsUnit (x.1 : Matrix (Fin n) (Fin n) E).det := isUnit_det_gl x.1
      have hy_det : IsUnit (y.1 : Matrix (Fin n) (Fin n) E).det := isUnit_det_gl y.1
      have h1 := congrArg (fun M ↦ (y.1 : Matrix (Fin n) (Fin n) E)⁻¹ * M *
        (x.1 : Matrix (Fin n) (Fin n) E)) hcomm
      calc
        (x.1 : Matrix (Fin n) (Fin n) E)⁻¹ * A * (x.1 : Matrix (Fin n) (Fin n) E)
            = (y.1 : Matrix (Fin n) (Fin n) E)⁻¹ *
                ((y.1 : Matrix (Fin n) (Fin n) E) * (x.1 : Matrix (Fin n) (Fin n) E)⁻¹ * A) *
                (x.1 : Matrix (Fin n) (Fin n) E) := by
                simp only [← Matrix.mul_assoc]
                rw [Matrix.nonsing_inv_mul _ hy_det, Matrix.one_mul]
        _ = (y.1 : Matrix (Fin n) (Fin n) E)⁻¹ *
              (A * ((y.1 : Matrix (Fin n) (Fin n) E) * (x.1 : Matrix (Fin n) (Fin n) E)⁻¹)) *
              (x.1 : Matrix (Fin n) (Fin n) E) := h1
        _ = (y.1 : Matrix (Fin n) (Fin n) E)⁻¹ * A * (y.1 : Matrix (Fin n) (Fin n) E) := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.nonsing_inv_mul _ hx_det, Matrix.mul_one])

/-- Evaluation of `orbitConjQuot` on a right coset representative. -/
@[simp]
theorem orbitConjQuot_mk {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (A : Matrix (Fin n) (Fin n) E) (g : G) :
    orbitConjQuot G A (Quotient.mk (QuotientGroup.rightRel (matrixCentralizerSubgroup G A)) g) =
      (g.1 : Matrix (Fin n) (Fin n) E)⁻¹ * A * (g.1 : Matrix (Fin n) (Fin n) E) := by
  rfl

/-- Canonical identification of the right coset spaces `C_G(X) \ G ≃ C_G(cayleyTransform X) \ G`. -/
noncomputable def centralizerQuotEquiv {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (h2 : IsUnit (2 : E))
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det) :
    Quotient (QuotientGroup.rightRel (matrixCentralizerSubgroup G X)) ≃
      Quotient (QuotientGroup.rightRel (matrixCentralizerSubgroup G (cayleyTransform X))) :=
  Quotient.congr (Equiv.refl G) (by
    intro a b
    simp [QuotientGroup.rightRel_apply, centralizerSubgroup_cayleyTransform_eq G h2 hX])

/-- Compatibility of `orbitConjQuot` with `centralizerQuotEquiv` and `cayleyTransform`. -/
theorem orbitConjQuot_centralizerQuotEquiv {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (h2 : IsUnit (2 : E))
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det)
    (q : Quotient (QuotientGroup.rightRel (matrixCentralizerSubgroup G X))) :
    orbitConjQuot G (cayleyTransform X) (centralizerQuotEquiv G h2 hX q) =
      cayleyTransform (orbitConjQuot G X q) := by
  refine Quotient.inductionOn q ?_
  intro g
  change (g.1 : Matrix (Fin n) (Fin n) E)⁻¹ * cayleyTransform X *
      (g.1 : Matrix (Fin n) (Fin n) E) =
    cayleyTransform ((g.1 : Matrix (Fin n) (Fin n) E)⁻¹ * X * (g.1 : Matrix (Fin n) (Fin n) E))
  exact (cayleyTransform_conj_inv g.1 hX).symm

/-- Orbital-integral descent on the right coset space `C_G(X) \ G` under the canonical
identification `C_G(X) \ G ≃ C_G(cayleyTransform X) \ G`. -/
theorem orbitalIntegral_cayley_descent_quotient {E : Type*} [CommRing E] {n : ℕ}
    (G : Subgroup (GL (Fin n) E)) (h2 : IsUnit (2 : E))
    {X : Matrix (Fin n) (Fin n) E} (hX : IsUnit (1 - X).det)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (matrixCentralizerSubgroup G X)))]
    (μ : MeasureTheory.Measure
      (Quotient (QuotientGroup.rightRel (matrixCentralizerSubgroup G X))))
    (f : Matrix (Fin n) (Fin n) E → ℂ) :
    ∫ q, f (orbitConjQuot G (cayleyTransform X) (centralizerQuotEquiv G h2 hX q)) ∂μ =
      ∫ q, (f ∘ cayleyTransform) (orbitConjQuot G X q) ∂μ := by
  congr 1
  ext q
  simp only [Function.comp_apply, orbitConjQuot_centralizerQuotEquiv G h2 hX q]

/-! ### Section 4: Weyl discriminants and resultant transfer-factor reduction -/

/-- The scalar Cayley map `x ↦ (1 + x) * (1 - x)⁻¹`. -/
def scalarCayley {E : Type*} [Field E] (x : E) : E :=
  (1 + x) * (1 - x)⁻¹

/-- Definitional unfolding of `scalarCayley`. -/
theorem scalarCayley_def {E : Type*} [Field E] (x : E) :
    scalarCayley x = (1 + x) * (1 - x)⁻¹ := by
  rfl

/-- The Lie-algebra Weyl discriminant `∏_{i ≠ j} (λ_i - λ_j)`. -/
def lieWeylDisc {E : Type*} [CommRing E] {n : ℕ} (lam : Fin n → E) : E :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (lam i - lam j)

/-- Definitional unfolding of `lieWeylDisc`. -/
theorem lieWeylDisc_def {E : Type*} [CommRing E] {n : ℕ} (lam : Fin n → E) :
    lieWeylDisc lam = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  rfl

/-- The group Weyl discriminant `∏_{i ≠ j} (1 - γ_i γ_j⁻¹)`. -/
def groupWeylDisc {E : Type*} [Field E] {n : ℕ} (γ : Fin n → E) : E :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - γ i * (γ j)⁻¹)

/-- Definitional unfolding of `groupWeylDisc`. -/
theorem groupWeylDisc_def {E : Type*} [Field E] {n : ℕ} (γ : Fin n → E) :
    groupWeylDisc γ = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - γ i * (γ j)⁻¹) := by
  rfl

private lemma scalarCayley_ratio_sub {E : Type*} [Field E] {a b : E}
    (ha : 1 - a ≠ 0) (hb : 1 + b ≠ 0) :
    1 - scalarCayley a * (scalarCayley b)⁻¹ =
      (-1 : E) * (2 : E) * (1 - a)⁻¹ * (1 + b)⁻¹ * (a - b) := by
  rw [scalarCayley_def, scalarCayley_def]
  field_simp [ha, hb]
  ring

private lemma prod_erase_const {E : Type*} [CommMonoid E] {n : ℕ} (f : Fin n → E) :
    (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, f i) = (∏ i : Fin n, f i) ^ (n - 1) := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma prod_erase_swap {E : Type*} [CommMonoid E] {n : ℕ} (g : Fin n → Fin n → E) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, g i j := by
  have h1 :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), g p.1 p.2 := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j; simp [ne_comm]
  have h2 :
      (∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, g i j) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), g p.1 p.2 := by
    rw [Finset.prod_filter, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i; simp
  rw [h1, h2]

/-- Exact comparison between the group Weyl discriminant of `scalarCayley ∘ lam` and the
Lie-algebra Weyl discriminant of `lam`. -/
theorem groupWeylDisc_scalarCayley {E : Type*} [Field E] {n : ℕ} (lam : Fin n → E)
    (hsub : ∀ i, 1 - lam i ≠ 0) (hadd : ∀ i, 1 + lam i ≠ 0) :
    groupWeylDisc (scalarCayley ∘ lam) =
      (2 : E) ^ (n * (n - 1)) * (∏ i : Fin n, (1 - lam i))⁻¹ ^ (n - 1) *
        (∏ i : Fin n, (1 + lam i))⁻¹ ^ (n - 1) * lieWeylDisc lam := by
  rw [groupWeylDisc_def, lieWeylDisc_def]
  have hpt :
      ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        1 - (scalarCayley ∘ lam) i * ((scalarCayley ∘ lam) j)⁻¹ =
          (-1 : E) * (2 : E) * (1 - lam i)⁻¹ * (1 + lam j)⁻¹ * (lam i - lam j) := fun i j _ ↦
    scalarCayley_ratio_sub (hsub i) (hadd j)
  calc
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (1 - (scalarCayley ∘ lam) i * ((scalarCayley ∘ lam) j)⁻¹)
        = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            ((-1 : E) * (2 : E) * (1 - lam i)⁻¹ * (1 + lam j)⁻¹ * (lam i - lam j)) :=
            Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hpt i j hj
    _ = (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (-1 : E)) *
        (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (2 : E)) *
        (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (1 - lam i)⁻¹) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 + lam j)⁻¹) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (lam i - lam j)) := by
          simp only [Finset.prod_mul_distrib]
    _ = (2 : E) ^ (n * (n - 1)) * (∏ i : Fin n, (1 - lam i))⁻¹ ^ (n - 1) *
        (∏ i : Fin n, (1 + lam i))⁻¹ ^ (n - 1) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
          have hneg : (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (-1 : E)) = 1 := by
            rw [prod_erase_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
            exact (Nat.even_mul_pred_self n).neg_one_pow
          have htwo :
              (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (2 : E)) = (2 : E) ^ (n * (n - 1)) := by
            rw [prod_erase_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
          have h1 :
              (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (1 - lam i)⁻¹) =
                (∏ i : Fin n, (1 - lam i))⁻¹ ^ (n - 1) := by
            rw [prod_erase_const, Finset.prod_inv_distrib]
          have h2 :
              (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 + lam j)⁻¹) =
                (∏ i : Fin n, (1 + lam i))⁻¹ ^ (n - 1) := by
            rw [prod_erase_swap (fun _ j ↦ (1 + lam j)⁻¹), prod_erase_const,
              Finset.prod_inv_distrib]
          rw [hneg, htwo, h1, h2, one_mul]

/-- Exact split-polynomial resultant identity:
`resultant (∏ i, (X - C (α i))) (∏ j, (X - C (β j))) n₁ n₂ = ∏ i, ∏ j, (α i - β j)`. -/
theorem resultant_prod_X_sub_C {E : Type*} [CommRing E] {n₁ n₂ : ℕ}
    (α : Fin n₁ → E) (β : Fin n₂ → E) :
    Polynomial.resultant
        (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)))
        (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₁ n₂ =
      ∏ i : Fin n₁, ∏ j : Fin n₂, (α i - β j) := by
  by_cases hE : Nontrivial E
  · have hP1_deg : (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i))).natDegree = n₁ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (α i))]
      simp
    have hP2_deg : (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))).natDegree = n₂ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (β j))]
      simp
    have hlead :
        (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)).leadingCoeff) ≠ 0 := by simp
    have hprod := Polynomial.resultant_prod_left Finset.univ
      (fun i : Fin n₁ ↦ Polynomial.X - Polynomial.C (α i))
      (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₂ hlead hP2_deg.le
    rw [hP1_deg] at hprod
    rw [hprod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.natDegree_X_sub_C,
      Polynomial.resultant_X_sub_C_left _ n₂ (α i) hP2_deg.le,
      Polynomial.eval_prod]
    simp
  · rw [not_nontrivial_iff_subsingleton] at hE
    exact Subsingleton.elim _ _

private lemma scalarCayley_sub_scalarCayley {E : Type*} [Field E] {a b : E}
    (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0) :
    scalarCayley a - scalarCayley b = (2 : E) * (a - b) / ((1 - a) * (1 - b)) := by
  rw [scalarCayley_def, scalarCayley_def]
  field_simp [ha, hb]
  ring

/-- Endoscopic cross-discriminant comparison relating the group-side cross product under
`scalarCayley` to the polynomial resultant of the split characteristic polynomials. -/
theorem groupEndoscopicCross_scalarCayley {E : Type*} [Field E] {n₁ n₂ : ℕ}
    (α : Fin n₁ → E) (β : Fin n₂ → E)
    (hα : ∀ i, 1 - α i ≠ 0) (hβ : ∀ j, 1 - β j ≠ 0) :
    (∏ i : Fin n₁, ∏ j : Fin n₂, (scalarCayley (α i) - scalarCayley (β j))) =
      (2 : E) ^ (n₁ * n₂) *
        Polynomial.resultant
          (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)))
          (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₁ n₂ /
        ((∏ i : Fin n₁, (1 - α i)) ^ n₂ * (∏ j : Fin n₂, (1 - β j)) ^ n₁) := by
  rw [resultant_prod_X_sub_C]
  calc
    ∏ i : Fin n₁, ∏ j : Fin n₂, (scalarCayley (α i) - scalarCayley (β j))
        = ∏ i : Fin n₁, ∏ j : Fin n₂, ((2 : E) * (α i - β j) / ((1 - α i) * (1 - β j))) :=
            Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
              scalarCayley_sub_scalarCayley (hα i) (hβ j)
    _ = (∏ i : Fin n₁, ∏ _j : Fin n₂, (2 : E)) *
          (∏ i : Fin n₁, ∏ j : Fin n₂, (α i - β j)) /
        ((∏ i : Fin n₁, ∏ _j : Fin n₂, (1 - α i)) *
          (∏ _i : Fin n₁, ∏ j : Fin n₂, (1 - β j))) := by
          simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ = (2 : E) ^ (n₁ * n₂) * (∏ i : Fin n₁, ∏ j : Fin n₂, (α i - β j)) /
        ((∏ i : Fin n₁, (1 - α i)) ^ n₂ * (∏ j : Fin n₂, (1 - β j)) ^ n₁) := by
          have h2 : (∏ _i : Fin n₁, ∏ _j : Fin n₂, (2 : E)) = (2 : E) ^ (n₁ * n₂) := by
            simp [← pow_mul, mul_comm]
          have ha :
              (∏ i : Fin n₁, ∏ _j : Fin n₂, (1 - α i)) = (∏ i : Fin n₁, (1 - α i)) ^ n₂ := by
            simp [Finset.prod_pow]
          have hb :
              (∏ _i : Fin n₁, ∏ j : Fin n₂, (1 - β j)) = (∏ j : Fin n₂, (1 - β j)) ^ n₁ := by
            simp
          rw [h2, ha, hb]

/-- Nonvanishing of the group endoscopic cross-discriminant under `scalarCayley` when `2`,
the denominators `1 - α i`, `1 - β j`, and the polynomial resultant are nonzero. -/
theorem groupEndoscopicCross_scalarCayley_ne_zero {E : Type*} [Field E] {n₁ n₂ : ℕ}
    {α : Fin n₁ → E} {β : Fin n₂ → E}
    (h2 : (2 : E) ≠ 0) (hα : ∀ i, 1 - α i ≠ 0) (hβ : ∀ j, 1 - β j ≠ 0)
    (hres : Polynomial.resultant
      (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)))
      (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₁ n₂ ≠ 0) :
    (∏ i : Fin n₁, ∏ j : Fin n₂, (scalarCayley (α i) - scalarCayley (β j))) ≠ 0 := by
  rw [groupEndoscopicCross_scalarCayley α β hα hβ]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ h2) hres) ?_
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j))

/-- Transfer-factor reduction under the Cayley transform: for any multiplicative character
`ω : Eˣ →* ℂˣ` trivial on `2`, `∏ i, (1 - α i)`, and `∏ j, (1 - β j)`, the character
evaluated on the group endoscopic cross-discriminant equals `ω` evaluated on the
Lie-algebra polynomial resultant. -/
theorem transferFactor_cayley_eq_resultant_char {E : Type*} [Field E] {n₁ n₂ : ℕ}
    (ω : Eˣ →* ℂˣ) (α : Fin n₁ → E) (β : Fin n₂ → E)
    (h2 : (2 : E) ≠ 0) (hα : ∀ i, 1 - α i ≠ 0) (hβ : ∀ j, 1 - β j ≠ 0)
    (hres : Polynomial.resultant
      (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)))
      (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₁ n₂ ≠ 0)
    (hω2 : ω (Units.mk0 (2 : E) h2) = 1)
    (hωα : ω (Units.mk0 (∏ i : Fin n₁, (1 - α i))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)) = 1)
    (hωβ : ω (Units.mk0 (∏ j : Fin n₂, (1 - β j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j)) = 1) :
    ω (Units.mk0 (∏ i : Fin n₁, ∏ j : Fin n₂, (scalarCayley (α i) - scalarCayley (β j)))
        (groupEndoscopicCross_scalarCayley_ne_zero h2 hα hβ hres)) =
      ω (Units.mk0
        (Polynomial.resultant
          (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)))
          (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₁ n₂) hres) := by
  set u2 : Eˣ := Units.mk0 (2 : E) h2
  set uα : Eˣ := Units.mk0 (∏ i : Fin n₁, (1 - α i))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)
  set uβ : Eˣ := Units.mk0 (∏ j : Fin n₂, (1 - β j))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j)
  set ures : Eˣ := Units.mk0
    (Polynomial.resultant
      (∏ i : Fin n₁, (Polynomial.X - Polynomial.C (α i)))
      (∏ j : Fin n₂, (Polynomial.X - Polynomial.C (β j))) n₁ n₂) hres
  set ucross : Eˣ := Units.mk0
    (∏ i : Fin n₁, ∏ j : Fin n₂, (scalarCayley (α i) - scalarCayley (β j)))
    (groupEndoscopicCross_scalarCayley_ne_zero h2 hα hβ hres)
  have hu_eq : ucross = u2 ^ (n₁ * n₂) * ures * (uα ^ n₂ * uβ ^ n₁)⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, ucross, u2, ures, uα, uβ]
    rw [groupEndoscopicCross_scalarCayley α β hα hβ, div_eq_mul_inv]
  rw [hu_eq, map_mul, map_mul, map_inv, map_mul, map_pow, map_pow, map_pow,
    hω2, hωα, hωβ]
  simp

/-! ### Section 5: Non-vacuity and sanity witnesses -/

/-- Explicit non-vacuity witness for the unitary Cayley transform on `2 × 2` complex matrices:
there exists a nonzero skew-Hermitian matrix `X` with invertible `1 - X`, nontrivial unitary
Cayley image `cayleyTransformGL`, and exact inverse recovery. -/
theorem exists_fin_two_unitaryCayley_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ)
      (hX_lie : IsUnitaryLie (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) X)
      (hX_det : IsUnit (1 - X).det),
      X ≠ 0 ∧
      X.IsSkewHermitian ∧
      cayleyTransform X ≠ 1 ∧
      cayleyTransformGL (by simp : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det) hX_lie hX_det ∈
        BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      invCayleyTransform (cayleyTransform X) = X := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; -1, 0]
  have hX_lie : IsUnitaryLie (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) X := by
    rw [isUnitaryLie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hdet_val : (1 - X).det = 2 - Complex.I := by
    rw [Matrix.det_fin_two]; simp [X]; ring
  have hdet_ne : (1 - X).det ≠ 0 := by
    rw [hdet_val]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hX_det : IsUnit (1 - X).det := hdet_ne.isUnit
  have hX_ne : X ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [X] at h01
  have h2 : IsUnit (2 : ℂ) := (by norm_num : (2 : ℂ) ≠ 0).isUnit
  have hinv : invCayleyTransform (cayleyTransform X) = X :=
    invCayleyTransform_cayleyTransform h2 hX_det
  have hc_ne : cayleyTransform X ≠ 1 := by
    intro h; apply hX_ne; rw [← hinv, h, invCayleyTransform_one]
  refine ⟨X, hX_lie, hX_det, hX_ne, (isUnitaryLie_one_iff_isSkewHermitian X).mp hX_lie, hc_ne,
    cayleyTransformGL_mem_unitaryGroup (by simp) hX_lie hX_det, hinv⟩

/-- Explicit non-vacuity witness for `resultant_prod_X_sub_C`,
`groupEndoscopicCross_scalarCayley`, and `transferFactor_cayley_eq_resultant_char` in rank
`n₁ = 1, n₂ = 1` over `ℚ` with the nontrivial sign character `ℚˣ →* ℂˣ`. -/
theorem exists_resultant_transferFactor_witness :
    ∃ (ω : ℚˣ →* ℂˣ) (α β : Fin 1 → ℚ)
      (h2 : (2 : ℚ) ≠ 0) (hα : ∀ i, 1 - α i ≠ 0) (hβ : ∀ j, 1 - β j ≠ 0)
      (hres : Polynomial.resultant
        (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
        (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1 ≠ 0),
      Polynomial.resultant
        (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
        (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1 = -2 ∧
      (∏ i : Fin 1, ∏ j : Fin 1, (scalarCayley (α i) - scalarCayley (β j))) = -(1 / 2 : ℚ) ∧
      ω (Units.mk0 (∏ i : Fin 1, ∏ j : Fin 1, (scalarCayley (α i) - scalarCayley (β j)))
          (groupEndoscopicCross_scalarCayley_ne_zero h2 hα hβ hres)) =
        ω (Units.mk0
          (Polynomial.resultant
            (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
            (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1) hres) ∧
      ω (Units.mk0
        (Polynomial.resultant
          (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
          (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1) hres) = -1 := by
  let ω : ℚˣ →* ℂˣ :=
    { toFun := fun q ↦ if (0 : ℚ) < (q : ℚ) then 1 else -1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rcases lt_or_gt_of_ne a.ne_zero with ha_neg | ha_pos <;>
          rcases lt_or_gt_of_ne b.ne_zero with hb_neg | hb_pos
        · have hab : (0 : ℚ) < (a : ℚ) * (b : ℚ) := mul_pos_of_neg_of_neg ha_neg hb_neg
          simp [hab, not_lt.mpr ha_neg.le, not_lt.mpr hb_neg.le]
        · have hab : (a : ℚ) * (b : ℚ) < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
          simp [not_lt.mpr hab.le, not_lt.mpr ha_neg.le, hb_pos]
        · have hab : (a : ℚ) * (b : ℚ) < 0 := mul_neg_of_pos_of_neg ha_pos hb_neg
          simp [not_lt.mpr hab.le, ha_pos, not_lt.mpr hb_neg.le]
        · have hab : (0 : ℚ) < (a : ℚ) * (b : ℚ) := mul_pos ha_pos hb_pos
          simp [hab, ha_pos, hb_pos] }
  let α : Fin 1 → ℚ := fun _ ↦ -3
  let β : Fin 1 → ℚ := fun _ ↦ -1
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hα : ∀ i : Fin 1, 1 - α i ≠ 0 := fun _ ↦ by norm_num [α]
  have hβ : ∀ j : Fin 1, 1 - β j ≠ 0 := fun _ ↦ by norm_num [β]
  have hres_val :
      Polynomial.resultant
        (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
        (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1 = -2 := by
    rw [resultant_prod_X_sub_C]; norm_num [α, β]
  have hres :
      Polynomial.resultant
        (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
        (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1 ≠ 0 := by
    rw [hres_val]; norm_num
  have hcross_val :
      (∏ i : Fin 1, ∏ j : Fin 1, (scalarCayley (α i) - scalarCayley (β j))) = -(1 / 2 : ℚ) := by
    rw [groupEndoscopicCross_scalarCayley α β hα hβ, hres_val]; norm_num [α, β]
  have hω2 : ω (Units.mk0 (2 : ℚ) h2) = 1 := by simp [ω]
  have hωα :
      ω (Units.mk0 (∏ i : Fin 1, (1 - α i))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)) = 1 := by
    change (if (0 : ℚ) < ∏ i : Fin 1, (1 - α i) then (1 : ℂˣ) else -1) = 1
    have hpos : (0 : ℚ) < ∏ i : Fin 1, (1 - α i) := by norm_num [α]
    simp only [hpos, ↓reduceIte]
  have hωβ :
      ω (Units.mk0 (∏ j : Fin 1, (1 - β j))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j)) = 1 := by
    change (if (0 : ℚ) < ∏ j : Fin 1, (1 - β j) then (1 : ℂˣ) else -1) = 1
    have hpos : (0 : ℚ) < ∏ j : Fin 1, (1 - β j) := by norm_num [β]
    simp only [hpos, ↓reduceIte]
  have htf := transferFactor_cayley_eq_resultant_char ω α β h2 hα hβ hres hω2 hωα hωβ
  have hωres :
      ω (Units.mk0
        (Polynomial.resultant
          (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
          (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1) hres) = -1 := by
    have hneg : ¬ (0 : ℚ) <
        Polynomial.resultant
          (∏ i : Fin 1, (Polynomial.X - Polynomial.C (α i)))
          (∏ j : Fin 1, (Polynomial.X - Polynomial.C (β j))) 1 1 := by
      rw [hres_val]; norm_num
    simp [ω, hneg]
  exact ⟨ω, α, β, h2, hα, hβ, hres, hres_val, hcross_val, htf, hωres⟩

end UnitaryEndoscopy

end
