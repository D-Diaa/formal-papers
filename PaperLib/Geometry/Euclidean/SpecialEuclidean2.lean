/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Euclidean Group $SE(2)$, Lie Algebra $\mathfrak{se}(2)$, and Covariant Derivatives

Planar special Euclidean group $SE(2) = \mathbb{R}^2 \rtimes (\mathbb{R}/2\pi\mathbb{Z})$ and its
three-dimensional Lie algebra $\mathfrak{se}(2)$ represented faithfully as $3 \times 3$ homogeneous
matrices, together with the canonical basis, structure constants, adjoint and coadjoint maps,
canonical dual pairing, left-invariant body-frame pullbacks, Maurer--Cartan compatibility
equations, and covariant derivative Leibniz and integration-by-parts identities. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SpecialEuclidean2.hat`, `PaperLib.SpecialEuclidean2.basisVec`,
  `PaperLib.SpecialEuclidean2.bracket`: $3 \times 3$ homogeneous matrix embedding, canonical basis,
  and Lie bracket on $\mathfrak{se}(2, R)$.
* `PaperLib.SpecialEuclidean2.adMat`, `PaperLib.SpecialEuclidean2.ad`,
  `PaperLib.SpecialEuclidean2.pairing`, `PaperLib.SpecialEuclidean2.coadMat`,
  `PaperLib.SpecialEuclidean2.coad`: adjoint and coadjoint representations and canonical dual
  pairing on $\mathfrak{se}(2, R)$.
* `PaperLib.SpecialEuclidean2.SE2Elem`, `PaperLib.SpecialEuclidean2.SE2Elem.toMatrix`,
  `PaperLib.SpecialEuclidean2.se2Frame`: group $SE(2)$ (with rotation angle in `Real.Angle`), its
  faithful $3 \times 3$ homogeneous matrix representation, and moving frame fields along planar
  curves.
* `PaperLib.SpecialEuclidean2.covDeriv`, `PaperLib.SpecialEuclidean2.coadDeriv`,
  `PaperLib.SpecialEuclidean2.pairingC`, `PaperLib.SpecialEuclidean2.adC`,
  `PaperLib.SpecialEuclidean2.coadC`: real and complexified covariant and coadjoint derivatives and
  sesquilinear pairing.

## Main results

* `PaperLib.SpecialEuclidean2.hat_injective`, `PaperLib.SpecialEuclidean2.hat_bracket`,
  `PaperLib.SpecialEuclidean2.bracket_basisVec_zero_one`,
  `PaperLib.SpecialEuclidean2.bracket_basisVec_two_zero`,
  `PaperLib.SpecialEuclidean2.bracket_basisVec_two_one`: Lie algebra isomorphism and structure
  constants.
* `PaperLib.SpecialEuclidean2.ad_eq_mulVec`, `PaperLib.SpecialEuclidean2.pairing_coad`: matrix
  realization of the adjoint map and adjoint-coadjoint duality.
* `PaperLib.SpecialEuclidean2.SE2Elem.toMatrix_one`,
  `PaperLib.SpecialEuclidean2.SE2Elem.toMatrix_mul`,
  `PaperLib.SpecialEuclidean2.SE2Elem.toMatrix_mul_inv`,
  `PaperLib.SpecialEuclidean2.SE2Elem.inv_toMatrix_mul`,
  `PaperLib.SpecialEuclidean2.SE2Elem.toMatrix_injective`: faithful matrix homomorphism and
  left/right matrix inverse identities.
* `PaperLib.SpecialEuclidean2.hasDerivAt_se2Frame`,
  `PaperLib.SpecialEuclidean2.leftMul_bodyComponents`,
  `PaperLib.SpecialEuclidean2.hasDerivAt_leftMul_se2Frame`,
  `PaperLib.SpecialEuclidean2.maurerCartan_of_matrix_eq`,
  `PaperLib.SpecialEuclidean2.maurerCartan_of_coords`,
  `PaperLib.SpecialEuclidean2.maurerCartan_of_contDiff`: frame differentiation, left-invariance of
  body components, and algebraic and $C^2$ Maurer--Cartan equations.
* `PaperLib.SpecialEuclidean2.hasDerivAt_pairing_covDeriv`,
  `PaperLib.SpecialEuclidean2.integral_pairing_coadDeriv_add_covDeriv`,
  `PaperLib.SpecialEuclidean2.pairingC_coadC_real`,
  `PaperLib.SpecialEuclidean2.hasDerivAt_pairingC_covDeriv`: real and complexified covariant
  Leibniz rules and integration by parts.

## References

* R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*,
  CRC Press, 1994, Ch. 2.
* J. M. Selig, *Geometric Fundamentals of Robotics*, 2nd ed., Monographs in Computer Science,
  Springer, New York, 2005 (`doi:10.1007/b138859`), Ch. 3--4.
* S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Springer, New York, 2005
  (`doi:10.1007/0-387-27649-1`), Ch. 8.

## Tags

special Euclidean group, Lie algebra, adjoint representation, coadjoint representation,
Maurer--Cartan equation, covariant derivative
-/

public section

namespace PaperLib.SpecialEuclidean2

/-! ### Section 1: Lie Algebra $\mathfrak{se}(2, R)$, Adjoint, and Coadjoint Representations -/

section LieAlgebra

variable {R : Type*} [CommRing R]

/-- The $3 \times 3$ homogeneous matrix representation of a coordinate vector
`X = (X 0, X 1, X 2)` in $\mathfrak{se}(2, R)$. -/
@[expose] def hat (X : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 0 => X 0
    | 1, 2 => -X 2
    | 2, 0 => X 1
    | 2, 1 => X 2
    | _, _ => 0

/-- Entrywise evaluation of the top row of `hat X`. -/
@[simp]
theorem hat_apply_zero_row (X : Fin 3 → R) (j : Fin 3) : hat X 0 j = 0 := by
  fin_cases j <;> rfl

/-- Entrywise evaluation of `hat X 1 0`. -/
@[simp]
theorem hat_apply_one_zero (X : Fin 3 → R) : hat X 1 0 = X 0 := by rfl

/-- Entrywise evaluation of `hat X 1 1`. -/
@[simp]
theorem hat_apply_one_one (X : Fin 3 → R) : hat X 1 1 = 0 := by rfl

/-- Entrywise evaluation of `hat X 1 2`. -/
@[simp]
theorem hat_apply_one_two (X : Fin 3 → R) : hat X 1 2 = -X 2 := by rfl

/-- Entrywise evaluation of `hat X 2 0`. -/
@[simp]
theorem hat_apply_two_zero (X : Fin 3 → R) : hat X 2 0 = X 1 := by rfl

/-- Entrywise evaluation of `hat X 2 1`. -/
@[simp]
theorem hat_apply_two_one (X : Fin 3 → R) : hat X 2 1 = X 2 := by rfl

/-- Entrywise evaluation of `hat X 2 2`. -/
@[simp]
theorem hat_apply_two_two (X : Fin 3 → R) : hat X 2 2 = 0 := by rfl

/-- Injectivity of the $3 \times 3$ matrix representation `hat` on $\mathfrak{se}(2, R)$. -/
theorem hat_injective : Function.Injective (hat (R := R)) := by
  intro X Y h
  ext i
  fin_cases i
  · exact congr_fun (congr_fun h 1) 0
  · exact congr_fun (congr_fun h 2) 0
  · exact congr_fun (congr_fun h 2) 1

/-- Canonical basis vectors $b_0, b_1, b_2$ of $\mathfrak{se}(2, R)$ (translational generators
$b_0, b_1$ and rotational generator $b_2$). -/
@[expose] def basisVec (α : Fin 3) : Fin 3 → R := fun i ↦ if i = α then 1 else 0

/-- Coordinate evaluation of `basisVec α`. -/
@[simp]
theorem basisVec_apply (α i : Fin 3) : basisVec (R := R) α i = if i = α then 1 else 0 := by rfl

/-- Coordinate Lie bracket $[X, Y]$ on $\mathfrak{se}(2, R)$ induced by matrix commutation. -/
@[expose] def bracket (X Y : Fin 3 → R) : Fin 3 → R :=
  ![-X 2 * Y 1 + X 1 * Y 2, X 2 * Y 0 - X 0 * Y 2, 0]

/-- Zero-th coordinate of `bracket X Y`. -/
@[simp]
theorem bracket_apply_zero (X Y : Fin 3 → R) : bracket X Y 0 = -X 2 * Y 1 + X 1 * Y 2 := by rfl

/-- First coordinate of `bracket X Y`. -/
@[simp]
theorem bracket_apply_one (X Y : Fin 3 → R) : bracket X Y 1 = X 2 * Y 0 - X 0 * Y 2 := by rfl

/-- Second coordinate of `bracket X Y`. -/
@[simp]
theorem bracket_apply_two (X Y : Fin 3 → R) : bracket X Y 2 = 0 := by rfl

/-- Structure constant $[b_0, b_1] = 0$ in $\mathfrak{se}(2, R)$. -/
theorem bracket_basisVec_zero_one :
    bracket (basisVec (R := R) 0) (basisVec (R := R) 1) = 0 := by
  ext i; fin_cases i <;> simp [bracket, basisVec]

/-- Structure constant $[b_2, b_0] = b_1$ in $\mathfrak{se}(2, R)$. -/
theorem bracket_basisVec_two_zero :
    bracket (basisVec (R := R) 2) (basisVec (R := R) 0) = basisVec (R := R) 1 := by
  ext i; fin_cases i <;> simp [bracket, basisVec]

/-- Structure constant $[b_2, b_1] = -b_0$ in $\mathfrak{se}(2, R)$. -/
theorem bracket_basisVec_two_one :
    bracket (basisVec (R := R) 2) (basisVec (R := R) 1) = -basisVec (R := R) 0 := by
  ext i; fin_cases i <;> simp [bracket, basisVec]

/-- `hat` intertwines the coordinate bracket with the $3 \times 3$ matrix commutator
`hat X * hat Y - hat Y * hat X`. -/
theorem hat_bracket (X Y : Fin 3 → R) :
    hat (bracket X Y) = hat X * hat Y - hat Y * hat X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hat, bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;>
    ring

/-- Matrix representation $(\mathrm{ad}_X)_{\alpha\beta}$ of the adjoint action on
$\mathfrak{se}(2, R)$. -/
@[expose] def adMat (X : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -X 2
    | 0, 2 => X 1
    | 1, 0 => X 2
    | 1, 2 => -X 0
    | _, _ => 0

/-- Adjoint linear map $\mathrm{ad}_X(Y) = [X, Y]$ on $\mathfrak{se}(2, R)$. -/
def ad (X : Fin 3 → R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun := bracket X
  map_add' Y Z := by
    ext i
    fin_cases i <;>
      simp only [bracket, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;>
      ring
  map_smul' c Y := by
    ext i
    fin_cases i <;>
      simp only [bracket, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one] <;>
      ring

/-- Evaluation of the adjoint linear map `ad X Y = bracket X Y`. -/
@[simp]
theorem ad_apply (X Y : Fin 3 → R) : ad X Y = bracket X Y := by rfl

/-- Matrix-vector formula $\mathrm{ad}_X(Y) = (\mathrm{ad}_X) Y$. -/
theorem ad_eq_mulVec (X Y : Fin 3 → R) : ad X Y = Matrix.mulVec (adMat X) Y := by
  ext i
  fin_cases i <;>
    simp only [ad_apply, adMat, bracket, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;>
    ring

/-- Canonical dual pairing $\langle \sigma, X \rangle = \sum_{\alpha} \sigma_\alpha X_\alpha$
between $\mathfrak{se}(2, R)^*$ and $\mathfrak{se}(2, R)$. -/
@[expose] def pairing (σ X : Fin 3 → R) : R :=
  σ 0 * X 0 + σ 1 * X 1 + σ 2 * X 2

/-- Definitional expansion of `pairing`. -/
theorem pairing_def (σ X : Fin 3 → R) :
    pairing σ X = σ 0 * X 0 + σ 1 * X 1 + σ 2 * X 2 := by rfl

/-- Matrix representation $(\mathrm{ad}_X^*)_{\alpha\beta} = -(\mathrm{ad}_X)_{\beta\alpha}$
of the coadjoint operator on $\mathfrak{se}(2, R)^*$. -/
@[expose] def coadMat (X : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  -(adMat X).transpose

/-- Coadjoint linear map $\mathrm{ad}_X^* : \mathfrak{se}(2, R)^* \to \mathfrak{se}(2, R)^*$. -/
def coad (X : Fin 3 → R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Matrix.mulVecLin (coadMat X)

/-- Zero-th coordinate of `coad X σ`. -/
@[simp]
theorem coad_apply_zero (X σ : Fin 3 → R) : coad X σ 0 = -X 2 * σ 1 := by
  simp [coad, coadMat, adMat, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Function.swap]

/-- First coordinate of `coad X σ`. -/
@[simp]
theorem coad_apply_one (X σ : Fin 3 → R) : coad X σ 1 = X 2 * σ 0 := by
  simp [coad, coadMat, adMat, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Function.swap]

/-- Second coordinate of `coad X σ`. -/
@[simp]
theorem coad_apply_two (X σ : Fin 3 → R) : coad X σ 2 = -X 1 * σ 0 + X 0 * σ 1 := by
  simp only [coad, coadMat, adMat, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Fin.isValue, neg_mul]
  ring

/-- Defining duality identity $\langle \mathrm{ad}_X^* \sigma, Y \rangle =
-\langle \sigma, \mathrm{ad}_X Y \rangle$ on $\mathfrak{se}(2, R)$. -/
theorem pairing_coad (X σ Y : Fin 3 → R) :
    pairing (coad X σ) Y = -pairing σ (ad X Y) := by
  simp only [pairing, coad_apply_zero, coad_apply_one, coad_apply_two,
    ad_apply, bracket_apply_zero, bracket_apply_one, bracket_apply_two]
  ring

end LieAlgebra

/-! ### Section 2: Group $SE(2)$, Left-Invariance, and Maurer--Cartan Compatibility -/

section GroupAndKinematics

/-- An element of the planar special Euclidean group
$SE(2) = \mathbb{R}^2 \rtimes (\mathbb{R}/2\pi\mathbb{Z}) \cong \mathbb{R}^2 \rtimes SO(2)$,
parameterized by translation `(x, y) ∈ ℝ²` and rotation angle `θ : Real.Angle`. -/
@[ext]
structure SE2Elem where
  /-- Horizontal translation coordinate. -/
  x : ℝ
  /-- Vertical translation coordinate. -/
  y : ℝ
  /-- Planar rotation angle modulo $2\pi$. -/
  θ : Real.Angle

/-- The $3 \times 3$ homogeneous matrix representation $\varphi(x, y, \theta) \in SL_3(\mathbb{R})$
of an element of $SE(2)$. -/
@[expose] noncomputable def SE2Elem.toMatrix (g : SE2Elem) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 0 => g.x
    | 1, 1 => g.θ.cos
    | 1, 2 => -g.θ.sin
    | 2, 0 => g.y
    | 2, 1 => g.θ.sin
    | 2, 2 => g.θ.cos
    | _, _ => 0

/-- Semidirect product group structure $\mathbb{R}^2 \rtimes SO(2)$ on `SE2Elem`. -/
noncomputable instance instGroupSE2Elem : Group SE2Elem where
  one := ⟨0, 0, 0⟩
  mul g h :=
    ⟨g.x + g.θ.cos * h.x - g.θ.sin * h.y,
     g.y + g.θ.sin * h.x + g.θ.cos * h.y,
     g.θ + h.θ⟩
  inv g :=
    ⟨-(g.θ.cos * g.x + g.θ.sin * g.y),
     g.θ.sin * g.x - g.θ.cos * g.y,
     -g.θ⟩
  mul_assoc a b c := by
    ext
    · change (a.x + a.θ.cos * b.x - a.θ.sin * b.y) +
        (a.θ + b.θ).cos * c.x - (a.θ + b.θ).sin * c.y =
        a.x + a.θ.cos * (b.x + b.θ.cos * c.x - b.θ.sin * c.y) -
        a.θ.sin * (b.y + b.θ.sin * c.x + b.θ.cos * c.y)
      rw [Real.Angle.cos_add, Real.Angle.sin_add]; ring
    · change (a.y + a.θ.sin * b.x + a.θ.cos * b.y) +
        (a.θ + b.θ).sin * c.x + (a.θ + b.θ).cos * c.y =
        a.y + a.θ.sin * (b.x + b.θ.cos * c.x - b.θ.sin * c.y) +
        a.θ.cos * (b.y + b.θ.sin * c.x + b.θ.cos * c.y)
      rw [Real.Angle.cos_add, Real.Angle.sin_add]; ring
    · exact add_assoc a.θ b.θ c.θ
  one_mul a := by
    ext
    · change 0 + (0 : Real.Angle).cos * a.x - (0 : Real.Angle).sin * a.y = a.x
      simp [Real.Angle.cos_zero, Real.Angle.sin_zero]
    · change 0 + (0 : Real.Angle).sin * a.x + (0 : Real.Angle).cos * a.y = a.y
      simp [Real.Angle.cos_zero, Real.Angle.sin_zero]
    · exact zero_add a.θ
  mul_one a := by
    ext
    · change a.x + a.θ.cos * 0 - a.θ.sin * 0 = a.x; simp
    · change a.y + a.θ.sin * 0 + a.θ.cos * 0 = a.y; simp
    · exact add_zero a.θ
  inv_mul_cancel a := by
    ext
    · change -(a.θ.cos * a.x + a.θ.sin * a.y) +
        (-a.θ).cos * a.x - (-a.θ).sin * a.y = 0
      rw [Real.Angle.cos_neg, Real.Angle.sin_neg]
      ring
    · change (a.θ.sin * a.x - a.θ.cos * a.y) +
        (-a.θ).sin * a.x + (-a.θ).cos * a.y = 0
      rw [Real.Angle.cos_neg, Real.Angle.sin_neg]
      ring
    · exact neg_add_cancel a.θ

/-- Horizontal translation coordinate of the identity `1 : SE2Elem`. -/
@[simp]
theorem SE2Elem.one_x : (1 : SE2Elem).x = 0 := by rfl

/-- Vertical translation coordinate of the identity `1 : SE2Elem`. -/
@[simp]
theorem SE2Elem.one_y : (1 : SE2Elem).y = 0 := by rfl

/-- Rotation angle of the identity `1 : SE2Elem`. -/
@[simp]
theorem SE2Elem.one_θ : (1 : SE2Elem).θ = 0 := by rfl

/-- Horizontal translation coordinate of the group product `g * h` in `SE2Elem`. -/
@[simp]
theorem SE2Elem.mul_x (g h : SE2Elem) :
    (g * h).x = g.x + g.θ.cos * h.x - g.θ.sin * h.y := by rfl

/-- Vertical translation coordinate of the group product `g * h` in `SE2Elem`. -/
@[simp]
theorem SE2Elem.mul_y (g h : SE2Elem) :
    (g * h).y = g.y + g.θ.sin * h.x + g.θ.cos * h.y := by rfl

/-- Rotation angle of the group product `g * h` in `SE2Elem`. -/
@[simp]
theorem SE2Elem.mul_θ (g h : SE2Elem) : (g * h).θ = g.θ + h.θ := by rfl

/-- Horizontal translation coordinate of the group inverse `g⁻¹` in `SE2Elem`. -/
@[simp]
theorem SE2Elem.inv_x (g : SE2Elem) :
    g⁻¹.x = -(g.θ.cos * g.x + g.θ.sin * g.y) := by rfl

/-- Vertical translation coordinate of the group inverse `g⁻¹` in `SE2Elem`. -/
@[simp]
theorem SE2Elem.inv_y (g : SE2Elem) :
    g⁻¹.y = g.θ.sin * g.x - g.θ.cos * g.y := by rfl

/-- Rotation angle of the group inverse `g⁻¹` in `SE2Elem`. -/
@[simp]
theorem SE2Elem.inv_θ (g : SE2Elem) : g⁻¹.θ = -g.θ := by rfl

/-- `SE2Elem.toMatrix` sends the identity element to the $3 \times 3$ identity matrix. -/
theorem SE2Elem.toMatrix_one : (1 : SE2Elem).toMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SE2Elem.toMatrix, Real.Angle.cos_zero, Real.Angle.sin_zero]

/-- `SE2Elem.toMatrix` is a homomorphism into $3 \times 3$ real matrices. -/
theorem SE2Elem.toMatrix_mul (g h : SE2Elem) :
    (g * h).toMatrix = g.toMatrix * h.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SE2Elem.toMatrix, SE2Elem.mul_x, SE2Elem.mul_y, SE2Elem.mul_θ,
      Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Real.Angle.cos_add, Real.Angle.sin_add] <;>
    ring

/-- Right matrix inverse identity `g.toMatrix * g⁻¹.toMatrix = 1` for `SE2Elem.toMatrix`. -/
theorem SE2Elem.toMatrix_mul_inv (g : SE2Elem) :
    g.toMatrix * g⁻¹.toMatrix = 1 := by
  rw [← SE2Elem.toMatrix_mul, mul_inv_cancel, SE2Elem.toMatrix_one]

/-- Left matrix inverse identity `g⁻¹.toMatrix * g.toMatrix = 1` for `SE2Elem.toMatrix`. -/
theorem SE2Elem.inv_toMatrix_mul (g : SE2Elem) :
    g⁻¹.toMatrix * g.toMatrix = 1 := by
  rw [← SE2Elem.toMatrix_mul, inv_mul_cancel, SE2Elem.toMatrix_one]

/-- Faithfulness (injectivity) of the $3 \times 3$ homogeneous matrix representation
`SE2Elem.toMatrix` on $SE(2)$. -/
theorem SE2Elem.toMatrix_injective : Function.Injective SE2Elem.toMatrix := by
  intro g₁ g₂ h
  have hx : g₁.x = g₂.x := congr_fun (congr_fun h 1) 0
  have hy : g₁.y = g₂.y := congr_fun (congr_fun h 2) 0
  have hcos : g₁.θ.cos = g₂.θ.cos := congr_fun (congr_fun h 1) 1
  have hsin : g₁.θ.sin = g₂.θ.sin := congr_fun (congr_fun h 2) 1
  ext
  · exact hx
  · exact hy
  · rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hcos with hθ | hθ
    · exact hθ
    · rw [hθ, Real.Angle.sin_neg] at hsin
      have hsin0 : g₂.θ.sin = 0 := by linarith
      rcases Real.Angle.sin_eq_zero_iff.mp hsin0 with h0 | hpi
      · rw [hθ, h0, neg_zero]
      · rw [hθ, hpi, Real.Angle.neg_coe_pi]

/-- The $3 \times 3$ matrix-valued frame field $\varphi(u)$ induced by planar curve
coordinates $(x(u), y(u), \theta(u))$. -/
@[expose] noncomputable def se2Frame (x y θ : ℝ → ℝ) (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (⟨x u, y u, (θ u : Real.Angle)⟩ : SE2Elem).toMatrix

/-- Evaluation of `se2Frame` as `(⟨x u, y u, (θ u : Real.Angle)⟩ : SE2Elem).toMatrix`. -/
@[simp]
theorem se2Frame_apply (x y θ : ℝ → ℝ) (u : ℝ) :
    se2Frame x y θ u = (⟨x u, y u, (θ u : Real.Angle)⟩ : SE2Elem).toMatrix := by rfl

/-- Differentiation of a moving $SE(2)$ frame $\partial_u \varphi = \varphi\,\widehat{E}$
in terms of body-frame strain/velocity components `E = ![h₁, h₂, κ]`. -/
theorem hasDerivAt_se2Frame {x y θ : ℝ → ℝ} {u h₁ h₂ κ : ℝ}
    (hx : HasDerivAt x (h₁ * Real.cos (θ u) - h₂ * Real.sin (θ u)) u)
    (hy : HasDerivAt y (h₁ * Real.sin (θ u) + h₂ * Real.cos (θ u)) u)
    (hθ : HasDerivAt θ κ u) (i j : Fin 3) :
    HasDerivAt (fun s ↦ se2Frame x y θ s i j)
      ((se2Frame x y θ u * hat ![h₁, h₂, κ]) i j) u := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ u) * κ) u :=
    (Real.hasDerivAt_cos (θ u)).comp u hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ u) * κ) u :=
    (Real.hasDerivAt_sin (θ u)).comp u hθ
  fin_cases i <;> fin_cases j <;>
    simp only [se2Frame, SE2Elem.toMatrix, hat, Matrix.of_apply, Matrix.mul_apply,
      Real.Angle.cos_coe, Real.Angle.sin_coe, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      zero_mul, mul_zero, add_zero, zero_add]
  · exact hasDerivAt_const u (1 : ℝ)
  · exact hasDerivAt_const u (0 : ℝ)
  · exact hasDerivAt_const u (0 : ℝ)
  · exact hx.congr_deriv (by ring)
  · convert hcos using 1; simp [Matrix.vecHead, Matrix.vecTail]
  · convert hsin.neg using 1; simp [Matrix.vecHead, Matrix.vecTail]
  · exact hy.congr_deriv (by ring)
  · exact hsin
  · convert hcos using 1; simp [Matrix.vecHead, Matrix.vecTail]

/-- Left-invariance of body-frame components under rigid Euclidean transformations
$\varphi \mapsto g \varphi$ for a constant $g \in SE(2)$: left-multiplying the moving frame
`(x(s), y(s), θ(s))` by `g` yields a lifted frame with angle `g.θ.toReal + θ(s)` and identical
body-frame components `(h₁, h₂, κ)`. -/
theorem leftMul_bodyComponents (g : SE2Elem) {x y θ : ℝ → ℝ} {u h₁ h₂ κ : ℝ}
    (hx : HasDerivAt x (h₁ * Real.cos (θ u) - h₂ * Real.sin (θ u)) u)
    (hy : HasDerivAt y (h₁ * Real.sin (θ u) + h₂ * Real.cos (θ u)) u)
    (hθ : HasDerivAt θ κ u) :
    HasDerivAt (fun s ↦ (g * ⟨x s, y s, (θ s : Real.Angle)⟩).x)
        (h₁ * Real.cos (g.θ.toReal + θ u) - h₂ * Real.sin (g.θ.toReal + θ u)) u ∧
      HasDerivAt (fun s ↦ (g * ⟨x s, y s, (θ s : Real.Angle)⟩).y)
        (h₁ * Real.sin (g.θ.toReal + θ u) + h₂ * Real.cos (g.θ.toReal + θ u)) u ∧
      HasDerivAt (fun s ↦ g.θ.toReal + θ s) κ u := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ((hx.const_mul g.θ.cos).const_add g.x).sub (hy.const_mul g.θ.sin)
    have h1' : HasDerivAt (fun s ↦ (g * ⟨x s, y s, (θ s : Real.Angle)⟩).x)
        (g.θ.cos * (h₁ * Real.cos (θ u) - h₂ * Real.sin (θ u)) -
          g.θ.sin * (h₁ * Real.sin (θ u) + h₂ * Real.cos (θ u))) u :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h1'.congr_deriv ?_
    rw [Real.cos_add, Real.sin_add, Real.Angle.cos_toReal, Real.Angle.sin_toReal]
    ring
  · have h2 := ((hx.const_mul g.θ.sin).const_add g.y).add (hy.const_mul g.θ.cos)
    have h2' : HasDerivAt (fun s ↦ (g * ⟨x s, y s, (θ s : Real.Angle)⟩).y)
        (g.θ.sin * (h₁ * Real.cos (θ u) - h₂ * Real.sin (θ u)) +
          g.θ.cos * (h₁ * Real.sin (θ u) + h₂ * Real.cos (θ u))) u :=
      h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h2'.congr_deriv ?_
    rw [Real.cos_add, Real.sin_add, Real.Angle.cos_toReal, Real.Angle.sin_toReal]
    ring
  · simpa using hθ.const_add g.θ.toReal

/-- Matrix-level left-invariance of the moving-frame differential equation: if
$\partial_u \varphi = \varphi\,\widehat{E}$, then for any constant $g \in SE(2)$,
$\partial_u (g\,\varphi) = (g\,\varphi)\,\widehat{E}$. -/
theorem hasDerivAt_leftMul_se2Frame (g : SE2Elem) {x y θ : ℝ → ℝ} {u h₁ h₂ κ : ℝ}
    (hx : HasDerivAt x (h₁ * Real.cos (θ u) - h₂ * Real.sin (θ u)) u)
    (hy : HasDerivAt y (h₁ * Real.sin (θ u) + h₂ * Real.cos (θ u)) u)
    (hθ : HasDerivAt θ κ u) (i j : Fin 3) :
    HasDerivAt (fun s ↦ (g.toMatrix * se2Frame x y θ s) i j)
      ((g.toMatrix * se2Frame x y θ u * hat ![h₁, h₂, κ]) i j) u := by
  obtain ⟨hx', hy', hθ'⟩ := leftMul_bodyComponents g hx hy hθ
  have hframe : ∀ s, g.toMatrix * se2Frame x y θ s =
      se2Frame (fun r ↦ (g * ⟨x r, y r, (θ r : Real.Angle)⟩).x)
        (fun r ↦ (g * ⟨x r, y r, (θ r : Real.Angle)⟩).y)
        (fun r ↦ g.θ.toReal + θ r) s := by
    intro s
    rw [se2Frame_apply, se2Frame_apply, ← SE2Elem.toMatrix_mul]
    congr 1
    ext <;> simp [Real.Angle.coe_add, Real.Angle.coe_toReal]
  have hderiv := hasDerivAt_se2Frame hx' hy' hθ' i j
  rw [← hframe u] at hderiv
  exact hderiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congr_fun (congr_fun (hframe s) i) j)

/-- Purely algebraic cancellation step for the matrix Maurer--Cartan equation over a commutative
ring `R`: if a left-invertible $3 \times 3$ matrix `Φ` satisfies
`Φ * (hat V * hat E + hat dE) = Φ * (hat E * hat V + hat dV)`, then `dE = dV + ad E V`. -/
theorem maurerCartan_of_matrix_eq {R : Type*} [CommRing R]
    {Φ Φinv : Matrix (Fin 3) (Fin 3) R} {E V dE dV : Fin 3 → R}
    (hinv : Φinv * Φ = 1)
    (heq : Φ * (hat V * hat E + hat dE) = Φ * (hat E * hat V + hat dV)) :
    dE = dV + ad E V := by
  have hcancel : hat V * hat E + hat dE = hat E * hat V + hat dV := by
    have hmul := congr_arg (Φinv * ·) heq
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.one_mul] at hmul
    exact hmul
  have hhat_eq : hat dE = hat (dV + ad E V) := by
    have hlin : hat (dV + ad E V) = hat dV + hat (bracket E V) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hat, bracket]
    rw [hlin, hat_bracket]
    calc
      hat dE = (hat V * hat E + hat dE) - hat V * hat E := by abel
      _ = (hat E * hat V + hat dV) - hat V * hat E := by rw [hcancel]
      _ = hat dV + (hat E * hat V - hat V * hat E) := by abel
  exact hat_injective hhat_eq

/-- Coordinate-level Maurer--Cartan compatibility for a $C^2$ planar frame $(x, y, \theta)$:
if $\partial_u \varphi = \varphi\,\widehat{E}$ and $\partial_t \varphi = \varphi\,\widehat{V}$
with equal mixed second partials of $(x, y, \theta)$, then
$\partial_t E = \partial_u V + \mathrm{ad}_E V$. -/
theorem maurerCartan_of_coords {E V dE dV : Fin 3 → ℝ} {θ Ω κ : ℝ}
    (hx_mix :
      dE 0 * Real.cos θ - dE 1 * Real.sin θ - Ω * (E 0 * Real.sin θ + E 1 * Real.cos θ) =
        dV 0 * Real.cos θ - dV 1 * Real.sin θ - κ * (V 0 * Real.sin θ + V 1 * Real.cos θ))
    (hy_mix :
      dE 0 * Real.sin θ + dE 1 * Real.cos θ + Ω * (E 0 * Real.cos θ - E 1 * Real.sin θ) =
        dV 0 * Real.sin θ + dV 1 * Real.cos θ + κ * (V 0 * Real.cos θ - V 1 * Real.sin θ))
    (hθ_mix : dE 2 = dV 2)
    (hE2 : E 2 = κ) (hV2 : V 2 = Ω) :
    dE = dV + ad E V := by
  ext i
  fin_cases i
  · change dE 0 = dV 0 + (-E 2 * V 1 + E 1 * V 2)
    rw [hE2, hV2]
    have h1 := congr_arg (Real.cos θ * ·) hx_mix
    have h2 := congr_arg (Real.sin θ * ·) hy_mix
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination h1 + h2 + (-dE 0 + dV 0 + Ω * E 1 - κ * V 1) * hcs
  · change dE 1 = dV 1 + (E 2 * V 0 - E 0 * V 2)
    rw [hE2, hV2]
    have h1 := congr_arg (-Real.sin θ * ·) hx_mix
    have h2 := congr_arg (Real.cos θ * ·) hy_mix
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination h1 + h2 + (-dE 1 + dV 1 - Ω * E 0 + κ * V 0) * hcs
  · change dE 2 = dV 2 + 0
    linarith

private lemma mixed_partial_symm {f : ℝ × ℝ → ℝ} {fx : ℝ → ℝ} {fy : ℝ → ℝ}
    {dfx_t dfy_u : ℝ} {u t : ℝ}
    (hf : ContDiffAt ℝ 2 f (u, t))
    (hfx : ∀ᶠ τ in nhds t, HasDerivAt (fun s ↦ f (s, τ)) (fx τ) u)
    (hfy : ∀ᶠ s in nhds u, HasDerivAt (fun τ ↦ f (s, τ)) (fy s) t)
    (hfx_t : HasDerivAt fx dfx_t t)
    (hfy_u : HasDerivAt fy dfy_u u) :
    dfx_t = dfy_u := by
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hdiff1 : ∀ᶠ p in nhds (u, t), DifferentiableAt ℝ f p :=
    (hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hdiff2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (u, t)) (u, t) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have heq_fx : (fun τ ↦ fx τ) =ᶠ[nhds t] fun τ ↦ fderiv ℝ f (u, τ) (1, 0) := by
    have htend : Filter.Tendsto (fun τ ↦ (u, τ)) (nhds t) (nhds (u, t)) :=
      tendsto_const_nhds.prodMk_nhds Filter.tendsto_id
    filter_upwards [hfx, htend.eventually hdiff1] with τ hτ hdiff
    have hcomp : HasDerivAt (fun s ↦ f (s, τ)) (fderiv ℝ f (u, τ) (1, 0)) u := by
      have harg : HasDerivAt (fun s : ℝ ↦ (s, τ)) (1, 0) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u τ)
      simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt u harg
    exact hτ.unique hcomp
  have hderiv_fx : HasDerivAt (fun τ ↦ fderiv ℝ f (u, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (u, t) (0, 1) (1, 0)) t := by
    have harg : HasDerivAt (fun τ : ℝ ↦ (u, τ)) (0, 1) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
    have hdf : HasDerivAt (fun τ ↦ fderiv ℝ f (u, τ)) (fderiv ℝ (fderiv ℝ f) (u, t) (0, 1)) t :=
      hdiff2.comp_hasDerivAt t harg
    exact ContinuousLinearMap.apply ℝ ℝ (1, 0) |>.hasFDerivAt.comp_hasDerivAt t hdf
  have h_eq1 : dfx_t = fderiv ℝ (fderiv ℝ f) (u, t) (0, 1) (1, 0) :=
    hfx_t.unique (hderiv_fx.congr_of_eventuallyEq heq_fx)
  have heq_fy : (fun s ↦ fy s) =ᶠ[nhds u] fun s ↦ fderiv ℝ f (s, t) (0, 1) := by
    have htend : Filter.Tendsto (fun s ↦ (s, t)) (nhds u) (nhds (u, t)) :=
      Filter.tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hfy, htend.eventually hdiff1] with s hs hdiff
    have hcomp : HasDerivAt (fun τ ↦ f (s, τ)) (fderiv ℝ f (s, t) (0, 1)) t := by
      have harg : HasDerivAt (fun τ : ℝ ↦ (s, τ)) (0, 1) t :=
        (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt t harg
    exact hs.unique hcomp
  have hderiv_fy : HasDerivAt (fun s ↦ fderiv ℝ f (s, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (u, t) (1, 0) (0, 1)) u := by
    have harg : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
    have hdf : HasDerivAt (fun s ↦ fderiv ℝ f (s, t)) (fderiv ℝ (fderiv ℝ f) (u, t) (1, 0)) u :=
      hdiff2.comp_hasDerivAt u harg
    exact ContinuousLinearMap.apply ℝ ℝ (0, 1) |>.hasFDerivAt.comp_hasDerivAt u hdf
  have h_eq2 : dfy_u = fderiv ℝ (fderiv ℝ f) (u, t) (1, 0) (0, 1) :=
    hfy_u.unique (hderiv_fy.congr_of_eventuallyEq heq_fy)
  rw [h_eq1, h_eq2]
  exact hsymm.eq (0, 1) (1, 0)

/-- Maurer--Cartan compatibility equation $\partial_t E = \partial_u V + \mathrm{ad}_E V$
for a $C^2$ planar moving frame $(x(u, t), y(u, t), \theta(u, t))$ with body-frame
velocities $E(u, t)$ along $u$ and $V(u, t)$ along $t$, proved directly from symmetry of
mixed second partial derivatives. -/
theorem maurerCartan_of_contDiff
    {x y θ : ℝ × ℝ → ℝ} {E V : ℝ → ℝ → Fin 3 → ℝ} {dE dV : Fin 3 → ℝ} {u t : ℝ}
    (hx : ContDiffAt ℝ 2 x (u, t)) (hy : ContDiffAt ℝ 2 y (u, t))
    (hθ : ContDiffAt ℝ 2 θ (u, t))
    (hxu : ∀ᶠ τ in nhds t, HasDerivAt (fun s ↦ x (s, τ))
      (E u τ 0 * Real.cos (θ (u, τ)) - E u τ 1 * Real.sin (θ (u, τ))) u)
    (hyu : ∀ᶠ τ in nhds t, HasDerivAt (fun s ↦ y (s, τ))
      (E u τ 0 * Real.sin (θ (u, τ)) + E u τ 1 * Real.cos (θ (u, τ))) u)
    (hθu : ∀ᶠ τ in nhds t, HasDerivAt (fun s ↦ θ (s, τ)) (E u τ 2) u)
    (hxt : ∀ᶠ s in nhds u, HasDerivAt (fun τ ↦ x (s, τ))
      (V s t 0 * Real.cos (θ (s, t)) - V s t 1 * Real.sin (θ (s, t))) t)
    (hyt : ∀ᶠ s in nhds u, HasDerivAt (fun τ ↦ y (s, τ))
      (V s t 0 * Real.sin (θ (s, t)) + V s t 1 * Real.cos (θ (s, t))) t)
    (hθt : ∀ᶠ s in nhds u, HasDerivAt (fun τ ↦ θ (s, τ)) (V s t 2) t)
    (hE_deriv : ∀ i, HasDerivAt (fun τ ↦ E u τ i) (dE i) t)
    (hV_deriv : ∀ i, HasDerivAt (fun s ↦ V s t i) (dV i) u) :
    dE = dV + ad (E u t) (V u t) := by
  have hθ_t_self : HasDerivAt (fun τ ↦ θ (u, τ)) (V u t 2) t := hθt.self_of_nhds
  have hθ_u_self : HasDerivAt (fun s ↦ θ (s, t)) (E u t 2) u := hθu.self_of_nhds
  have hcos_t : HasDerivAt (fun τ ↦ Real.cos (θ (u, τ)))
      (-Real.sin (θ (u, t)) * V u t 2) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (θ (u, t))).comp t hθ_t_self
  have hsin_t : HasDerivAt (fun τ ↦ Real.sin (θ (u, τ)))
      (Real.cos (θ (u, t)) * V u t 2) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (θ (u, t))).comp t hθ_t_self
  have hcos_u : HasDerivAt (fun s ↦ Real.cos (θ (s, t)))
      (-Real.sin (θ (u, t)) * E u t 2) u := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (θ (u, t))).comp u hθ_u_self
  have hsin_u : HasDerivAt (fun s ↦ Real.sin (θ (s, t)))
      (Real.cos (θ (u, t)) * E u t 2) u := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (θ (u, t))).comp u hθ_u_self
  have hx_lhs : HasDerivAt
      (fun τ ↦ E u τ 0 * Real.cos (θ (u, τ)) - E u τ 1 * Real.sin (θ (u, τ)))
      (dE 0 * Real.cos (θ (u, t)) - dE 1 * Real.sin (θ (u, t)) -
        V u t 2 * (E u t 0 * Real.sin (θ (u, t)) + E u t 1 * Real.cos (θ (u, t)))) t := by
    refine (((hE_deriv 0).mul hcos_t).sub ((hE_deriv 1).mul hsin_t)).congr_deriv ?_
    ring
  have hx_rhs : HasDerivAt
      (fun s ↦ V s t 0 * Real.cos (θ (s, t)) - V s t 1 * Real.sin (θ (s, t)))
      (dV 0 * Real.cos (θ (u, t)) - dV 1 * Real.sin (θ (u, t)) -
        E u t 2 * (V u t 0 * Real.sin (θ (u, t)) + V u t 1 * Real.cos (θ (u, t)))) u := by
    refine (((hV_deriv 0).mul hcos_u).sub ((hV_deriv 1).mul hsin_u)).congr_deriv ?_
    ring
  have hy_lhs : HasDerivAt
      (fun τ ↦ E u τ 0 * Real.sin (θ (u, τ)) + E u τ 1 * Real.cos (θ (u, τ)))
      (dE 0 * Real.sin (θ (u, t)) + dE 1 * Real.cos (θ (u, t)) +
        V u t 2 * (E u t 0 * Real.cos (θ (u, t)) - E u t 1 * Real.sin (θ (u, t)))) t := by
    refine (((hE_deriv 0).mul hsin_t).add ((hE_deriv 1).mul hcos_t)).congr_deriv ?_
    ring
  have hy_rhs : HasDerivAt
      (fun s ↦ V s t 0 * Real.sin (θ (s, t)) + V s t 1 * Real.cos (θ (s, t)))
      (dV 0 * Real.sin (θ (u, t)) + dV 1 * Real.cos (θ (u, t)) +
        E u t 2 * (V u t 0 * Real.cos (θ (u, t)) - V u t 1 * Real.sin (θ (u, t)))) u := by
    refine (((hV_deriv 0).mul hsin_u).add ((hV_deriv 1).mul hcos_u)).congr_deriv ?_
    ring
  have hx_mix := mixed_partial_symm hx hxu hxt hx_lhs hx_rhs
  have hy_mix := mixed_partial_symm hy hyu hyt hy_lhs hy_rhs
  have hθ_mix := mixed_partial_symm hθ hθu hθt (hE_deriv 2) (hV_deriv 2)
  exact maurerCartan_of_coords hx_mix hy_mix hθ_mix rfl rfl

example :
    let E : ℝ → ℝ → Fin 3 → ℝ := fun u τ ↦ ![Real.cos (u + τ), -Real.sin (u + τ), 1]
    let V : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ ![Real.sin (s + t), Real.cos (s + t), 1]
    let dE : Fin 3 → ℝ := ![-Real.sin 2, -Real.cos 2, 0]
    let dV : Fin 3 → ℝ := ![Real.cos 2, -Real.sin 2, 0]
    dE = dV + ad (E 1 1) (V 1 1) := by
  intro E V dE dV
  refine maurerCartan_of_contDiff (x := fun p ↦ p.1) (y := fun p ↦ p.2)
    (θ := fun p ↦ p.1 + p.2) (E := E) (V := V) (dE := dE) (dV := dV) (u := 1) (t := 1)
    contDiff_fst.contDiffAt contDiff_snd.contDiffAt
    (contDiff_fst.add contDiff_snd).contDiffAt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_id (1 : ℝ)).congr_deriv ?_
    dsimp [E]
    linear_combination -(Real.cos_sq_add_sin_sq (1 + τ))
  · refine Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_const (1 : ℝ) τ).congr_deriv ?_
    dsimp [E]
    ring
  · exact Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_id (1 : ℝ)).add_const τ
  · refine Filter.Eventually.of_forall fun s ↦ (hasDerivAt_const (1 : ℝ) s).congr_deriv ?_
    dsimp [V]
    ring
  · refine Filter.Eventually.of_forall fun s ↦ (hasDerivAt_id (1 : ℝ)).congr_deriv ?_
    dsimp [V]
    linear_combination -(Real.sin_sq_add_cos_sq (s + 1))
  · exact Filter.Eventually.of_forall fun s ↦ (hasDerivAt_id (1 : ℝ)).const_add s
  · intro i
    fin_cases i
    · have h := (Real.hasDerivAt_cos ((1 : ℝ) + 1)).comp (1 : ℝ) ((hasDerivAt_id 1).const_add 1)
      simpa [E, dE, Function.comp_def, one_add_one_eq_two] using h
    · have h := ((Real.hasDerivAt_sin ((1 : ℝ) + 1)).comp (1 : ℝ)
        ((hasDerivAt_id 1).const_add 1)).fun_neg
      simpa [E, dE, Function.comp_def, one_add_one_eq_two] using h
    · simpa [E, dE] using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  · intro i
    fin_cases i
    · have h := (Real.hasDerivAt_sin _).comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).add_const 1)
      simpa [V, dV, Function.comp_def, one_add_one_eq_two] using h
    · have h := (Real.hasDerivAt_cos _).comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).add_const 1)
      simpa [V, dV, Function.comp_def, one_add_one_eq_two] using h
    · simpa [V, dV] using hasDerivAt_const (1 : ℝ) (1 : ℝ)

end GroupAndKinematics

/-! ### Section 3: Covariant Derivatives and Leibniz Rules on $\mathfrak{se}(2)$ -/

section CovariantDerivative

/-- Pointwise covariant derivative $\mathcal{D}_E X = X' + \mathrm{ad}_E X$ on
$\mathfrak{se}(2)$-valued fields. -/
@[expose] def covDeriv (E X dX : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dX + ad E X

/-- Pointwise dual covariant derivative $\mathcal{D}_E^* \sigma = \sigma' + \mathrm{ad}_E^* \sigma$
on $\mathfrak{se}(2)^*$-valued fields. -/
@[expose] def coadDeriv (E σ dσ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dσ + coad E σ

/-- Covariant Leibniz rule
$\frac{d}{du}\langle \sigma(u), X(u) \rangle = \langle \mathcal{D}_E^* \sigma(u), X(u) \rangle +
\langle \sigma(u), \mathcal{D}_E X(u) \rangle$ on $\mathfrak{se}(2)$. -/
theorem hasDerivAt_pairing_covDeriv {σ X : ℝ → Fin 3 → ℝ} {E dσ dX : Fin 3 → ℝ} {u : ℝ}
    (hσ : ∀ i, HasDerivAt (fun s ↦ σ s i) (dσ i) u)
    (hX : ∀ i, HasDerivAt (fun s ↦ X s i) (dX i) u) :
    HasDerivAt (fun s ↦ pairing (σ s) (X s))
      (pairing (coadDeriv E (σ u) dσ) (X u) + pairing (σ u) (covDeriv E (X u) dX)) u := by
  have h0 := (hσ 0).mul (hX 0)
  have h1 := (hσ 1).mul (hX 1)
  have h2 := (hσ 2).mul (hX 2)
  have hsum : HasDerivAt (fun s ↦ pairing (σ s) (X s))
      ((dσ 0 * X u 0 + σ u 0 * dX 0) + (dσ 1 * X u 1 + σ u 1 * dX 1) +
        (dσ 2 * X u 2 + σ u 2 * dX 2)) u := (h0.add h1).add h2
  refine hsum.congr_deriv ?_
  simp only [pairing, coadDeriv, covDeriv, Pi.add_apply, coad_apply_zero, coad_apply_one,
    coad_apply_two, ad_apply, bracket_apply_zero, bracket_apply_one, bracket_apply_two]
  ring

/-- Integrated covariant integration-by-parts formula on $[a, b]$:
$\int_a^b (\langle \mathcal{D}_E^* \sigma, X \rangle + \langle \sigma, \mathcal{D}_E X \rangle)\,du$
equals $\langle \sigma(b), X(b) \rangle - \langle \sigma(a), X(a) \rangle$. -/
theorem integral_pairing_coadDeriv_add_covDeriv {σ X E dσ dX : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hσ : ∀ u ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ σ s i) (dσ u i) u)
    (hX : ∀ u ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ X s i) (dX u i) u)
    (hint : IntervalIntegrable
      (fun u ↦ pairing (coadDeriv (E u) (σ u) (dσ u)) (X u) +
        pairing (σ u) (covDeriv (E u) (X u) (dX u))) MeasureTheory.volume a b) :
    (∫ u in a..b, (pairing (coadDeriv (E u) (σ u) (dσ u)) (X u) +
      pairing (σ u) (covDeriv (E u) (X u) (dX u)))) =
      pairing (σ b) (X b) - pairing (σ a) (X a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_pairing_covDeriv
      (hσ u (Set.uIcc_of_le hab ▸ hu)) (hX u (Set.uIcc_of_le hab ▸ hu))) hint

/-- Sesquilinear pairing $\langle \sigma, X \rangle_{\mathbb{C}} =
\sum_{\alpha} \overline{\sigma_\alpha} X_\alpha$ on complexified $\mathfrak{se}(2)_{\mathbb{C}}$. -/
@[expose] def pairingC (σ X : Fin 3 → ℂ) : ℂ :=
  star (σ 0) * X 0 + star (σ 1) * X 1 + star (σ 2) * X 2

/-- Complexified adjoint action $\mathrm{ad}_E : \mathfrak{se}(2)_{\mathbb{C}} \to
\mathfrak{se}(2)_{\mathbb{C}}$. -/
@[expose] def adC (E X : Fin 3 → ℂ) : Fin 3 → ℂ :=
  bracket E X

/-- Complexified coadjoint action $\mathrm{ad}_E^* : \mathfrak{se}(2)_{\mathbb{C}}^* \to
\mathfrak{se}(2)_{\mathbb{C}}^*$. -/
@[expose] def coadC (E σ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-E 2 * σ 1, E 2 * σ 0, -E 1 * σ 0 + E 0 * σ 1]

/-- Complexified duality identity for real $E \in \mathfrak{se}(2, \mathbb{R})$:
$\langle \mathrm{ad}_E^* \sigma, Y \rangle_{\mathbb{C}} =
-\langle \sigma, \mathrm{ad}_E Y \rangle_{\mathbb{C}}$. -/
theorem pairingC_coadC_real (E : Fin 3 → ℝ) (σ Y : Fin 3 → ℂ) :
    pairingC (coadC (fun i ↦ (E i : ℂ)) σ) Y =
      -pairingC σ (adC (fun i ↦ (E i : ℂ)) Y) := by
  simp only [pairingC, coadC, adC, bracket, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, star_add, star_neg, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  ring

private lemma hasDerivAt_star_of_hasDerivAt {f : ℝ → ℂ} {df : ℂ} {u : ℝ}
    (hf : HasDerivAt f df u) :
    HasDerivAt (fun s ↦ star (f s)) (star df) u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine hf.congr' (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hreal : star (s - u) = s - u := star_trivial _
  rw [← norm_star (f s - f u - (s - u) • df), star_sub, star_sub, star_smul, hreal]

/-- Complexified covariant Leibniz rule for real background deformation $E(u)$:
$\frac{d}{du}\langle \sigma(u), X(u) \rangle_{\mathbb{C}} =
\langle \sigma'(u) + \mathrm{ad}_{E(u)}^* \sigma(u), X(u) \rangle_{\mathbb{C}} +
\langle \sigma(u), X'(u) + \mathrm{ad}_{E(u)} X(u) \rangle_{\mathbb{C}}$. -/
theorem hasDerivAt_pairingC_covDeriv {σ X : ℝ → Fin 3 → ℂ} {dσ dX : Fin 3 → ℂ}
    {E : Fin 3 → ℝ} {u : ℝ}
    (hσ : ∀ i, HasDerivAt (fun s ↦ σ s i) (dσ i) u)
    (hX : ∀ i, HasDerivAt (fun s ↦ X s i) (dX i) u) :
    HasDerivAt (fun s ↦ pairingC (σ s) (X s))
      (pairingC (dσ + coadC (fun i ↦ (E i : ℂ)) (σ u)) (X u) +
        pairingC (σ u) (dX + adC (fun i ↦ (E i : ℂ)) (X u))) u := by
  have hc0 := hasDerivAt_star_of_hasDerivAt (hσ 0)
  have hc1 := hasDerivAt_star_of_hasDerivAt (hσ 1)
  have hc2 := hasDerivAt_star_of_hasDerivAt (hσ 2)
  have hsum : HasDerivAt (fun s ↦ pairingC (σ s) (X s))
      ((star (dσ 0) * X u 0 + star (σ u 0) * dX 0) +
        (star (dσ 1) * X u 1 + star (σ u 1) * dX 1) +
        (star (dσ 2) * X u 2 + star (σ u 2) * dX 2)) u :=
    ((hc0.mul (hX 0)).add (hc1.mul (hX 1))).add (hc2.mul (hX 2))
  refine hsum.congr_deriv ?_
  simp only [pairingC, coadC, adC, bracket, Pi.add_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, star_add, star_neg, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  ring

end CovariantDerivative

end PaperLib.SpecialEuclidean2
