/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pinned Dual Involutions and Endoscopic Centralizer Algebra for $\mathrm{U}(3)$

Under standard Lean axioms, this module develops the dual-group matrix algebra for endoscopy on
quasi-split unitary groups in three variables, following Rogawski (1990, §§1.9, 4.8, 15.1):
pinned dual involutions on $\mathrm{GL}_3(R)$, $\mathrm{GL}_2(R)$, and
$\mathrm{GL}_2(R) \times R^\times$, the endoscopic semisimple element
$s_H = \mathrm{diag}(1, -1, 1)$, its exact centralizer $\widehat{H}$ away from characteristic
$2$, and the sign-discrepancy twist matrix $n_0 = \mathrm{diag}(1, 1, -1)$.

## Main definitions

- `glInvTranspose`: inverse-transpose automorphism $g \mapsto ({}^t g)^{-1}$ on $\mathrm{GL}_n(R)$.
- `diagGL3`, `diagGL2`, `scalarGL2`, `scalarGL3`, `rootUnip3Upper01`, `rootUnip3Upper12`,
  `rootUnip2Upper01`: diagonal tori, scalar matrices, and simple-root unipotent subgroups.
- `rogawskiPhi3`, `dualInvolution3`, `antiDiagPhi3`, `unpinnedDualInvolution3`, `rogawskiJ2`,
  `dualInvolution2`, `dualInvolutionH`: pinned dual involutions on $\mathrm{GL}_3(R)$,
  $\mathrm{GL}_2(R)$, and $\mathrm{GL}_2(R) \times R^\times$.
- `endoscopicElem3`, `endoscopicEmbedHat`, `endoscopicTwistMat`: endoscopic semisimple element
  $s_H = \mathrm{diag}(1, -1, 1)$, centralizer embedding
  $\iota : \mathrm{GL}_2(R) \times R^\times \hookrightarrow \mathrm{GL}_3(R)$, and twist matrix
  $n_0 = \mathrm{diag}(1, 1, -1)$.

## Main results

- `dualInvolution3_involutive`, `dualInvolution3_det`, `dualInvolution3_diag`,
  `dualInvolution3_upperTriangular`, `dualInvolution3_rootUnip01`,
  `dualInvolution3_rootUnip12`, `unpinnedDualInvolution3_rootUnip01_ne`: properties and
  pinning sharpness of $\theta_3$.
- `dualInvolution2_eq_det_inv_smul`, `dualInvolution2_involutive`, `dualInvolution2_diag`,
  `dualInvolution2_rootUnip01`, `dualInvolutionH_involutive`: rank-2 dual involution laws.
- `comm_endoscopicElem3_iff_mem_range`, `endoscopicElem3_zmod2_eq_one`,
  `rootUnip3Upper01_zmod2_comm_and_not_mem_range`: exact centralizer theorem when $2 \in R^\times$
  and characteristic-$2$ sharpness.
- `endoscopicTwistMat_conj_dualInvolution3`, `endoscopicTwistMat_mul_dualInvolution3_self`,
  `endoscopicTwistMat_mul_dualInvolution3_self_ne_one`: sign-discrepancy conjugation identity and
  non-trivial cocycle coboundary.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies, vol. 123, Princeton University Press, 1990, ISBN 978-1-4008-8244-1,
  DOI `10.1515/9781400882441`, §§1.9, 4.8, 15.1.
-/

public section

noncomputable section

open Matrix

namespace PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy

/-! ### 1. Inverse-Transpose, Diagonal Tori, Scalars, and Root Unipotents -/

/-- Inverse-transpose automorphism $g \mapsto ({}^t g)^{-1}$ on $\mathrm{GL}_n(R)$. -/
def glInvTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] : GL n R ≃* GL n R where
  toFun g :=
    ⟨(↑g⁻¹ : Matrix n n R)ᵀ, (g : Matrix n n R)ᵀ,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  invFun g :=
    ⟨(↑g⁻¹ : Matrix n n R)ᵀ, (g : Matrix n n R)ᵀ,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  left_inv g := by
    apply Units.ext
    change ((g : Matrix n n R)ᵀ)ᵀ = (g : Matrix n n R)
    exact Matrix.transpose_transpose _
  right_inv g := by
    apply Units.ext
    change ((g : Matrix n n R)ᵀ)ᵀ = (g : Matrix n n R)
    exact Matrix.transpose_transpose _
  map_mul' g h := by
    apply Units.ext
    change (↑(g * h)⁻¹ : Matrix n n R)ᵀ = (↑g⁻¹ : Matrix n n R)ᵀ * (↑h⁻¹ : Matrix n n R)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Matrix value of `glInvTranspose`. -/
theorem glInvTranspose_val {n : Type*} [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] (g : GL n R) :
    (glInvTranspose R g : Matrix n n R) = (↑g⁻¹ : Matrix n n R)ᵀ := by
  rfl

/-- `glInvTranspose` is involutive. -/
theorem glInvTranspose_involutive {n : Type*} [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] : Function.Involutive (glInvTranspose (n := n) R) := fun g =>
  (glInvTranspose R).left_inv g

/-- Determinant of `glInvTranspose R g` is `(det g)⁻¹`. -/
theorem glInvTranspose_det {n : Type*} [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] (g : GL n R) :
    Matrix.GeneralLinearGroup.det (glInvTranspose R g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change ((↑g⁻¹ : Matrix n n R)ᵀ).det = (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)
  rw [Matrix.det_transpose]
  change (Matrix.GeneralLinearGroup.det g⁻¹ : R) =
    (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)
  rw [map_inv]

/-- Diagonal matrix $\mathrm{diag}(a, b, c) \in \mathrm{GL}_3(R)$. -/
def diagGL3 {R : Type*} [CommRing R] (a b c : Rˣ) : GL (Fin 3) R :=
  ⟨Matrix.diagonal ![(a : R), (b : R), (c : R)],
    Matrix.diagonal ![(↑a⁻¹ : R), (↑b⁻¹ : R), (↑c⁻¹ : R)],
    by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp,
    by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩

/-- Underlying matrix of `diagGL3`. -/
theorem diagGL3_val {R : Type*} [CommRing R] (a b c : Rˣ) :
    (diagGL3 a b c : Matrix (Fin 3) (Fin 3) R) =
      Matrix.diagonal ![(a : R), (b : R), (c : R)] := by
  rfl

/-- Inverse of `diagGL3`. -/
theorem diagGL3_inv {R : Type*} [CommRing R] (a b c : Rˣ) :
    (diagGL3 a b c)⁻¹ = diagGL3 a⁻¹ b⁻¹ c⁻¹ := by
  apply Units.ext
  rfl

/-- Product of `diagGL3` matrices. -/
theorem diagGL3_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : Rˣ) :
    diagGL3 a₁ b₁ c₁ * diagGL3 a₂ b₂ c₂ = diagGL3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  apply Units.ext
  rw [Units.val_mul, diagGL3_val, diagGL3_val, diagGL3_val, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `diagGL3`. -/
theorem diagGL3_det {R : Type*} [CommRing R] (a b c : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagGL3 a b c) = a * b * c := by
  apply Units.ext
  change (diagGL3 a b c : Matrix (Fin 3) (Fin 3) R).det = (a : R) * (b : R) * (c : R)
  rw [diagGL3_val, Matrix.det_diagonal]
  simp [Fin.prod_univ_three, mul_assoc]

/-- Diagonal matrix $\mathrm{diag}(a, b) \in \mathrm{GL}_2(R)$. -/
def diagGL2 {R : Type*} [CommRing R] (a b : Rˣ) : GL (Fin 2) R :=
  ⟨Matrix.diagonal ![(a : R), (b : R)],
    Matrix.diagonal ![(↑a⁻¹ : R), (↑b⁻¹ : R)],
    by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp,
    by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩

/-- Underlying matrix of `diagGL2`. -/
theorem diagGL2_val {R : Type*} [CommRing R] (a b : Rˣ) :
    (diagGL2 a b : Matrix (Fin 2) (Fin 2) R) = Matrix.diagonal ![(a : R), (b : R)] := by
  rfl

/-- Inverse of `diagGL2`. -/
theorem diagGL2_inv {R : Type*} [CommRing R] (a b : Rˣ) :
    (diagGL2 a b)⁻¹ = diagGL2 a⁻¹ b⁻¹ := by
  apply Units.ext
  rfl

/-- Determinant of `diagGL2`. -/
theorem diagGL2_det {R : Type*} [CommRing R] (a b : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagGL2 a b) = a * b := by
  apply Units.ext
  change (diagGL2 a b : Matrix (Fin 2) (Fin 2) R).det = (a : R) * (b : R)
  rw [diagGL2_val, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

/-- Scalar embedding $u \mapsto u I_2 \in \mathrm{GL}_2(R)$. -/
def scalarGL2 {R : Type*} [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun u := diagGL2 u u
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val]
  map_mul' u v := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix value of `scalarGL2`. -/
theorem scalarGL2_val {R : Type*} [CommRing R] (u : Rˣ) :
    (scalarGL2 u : Matrix (Fin 2) (Fin 2) R) = (u : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL2, diagGL2_val]

/-- Multiplying on the left by `scalarGL2 u` scales every matrix entry by `u`. -/
theorem scalarGL2_mul_val {R : Type*} [CommRing R] (u : Rˣ) (h : GL (Fin 2) R) :
    ((scalarGL2 u * h : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (u : R) • (h : Matrix (Fin 2) (Fin 2) R) := by
  rw [Matrix.GeneralLinearGroup.coe_mul, scalarGL2_val, smul_mul_assoc, one_mul]

/-- `scalarGL2 u` is central in $\mathrm{GL}_2(R)$. -/
theorem scalarGL2_mul_comm {R : Type*} [CommRing R] (u : Rˣ) (h : GL (Fin 2) R) :
    scalarGL2 u * h = h * scalarGL2 u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, scalarGL2_val,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- `scalarGL2` is injective. -/
theorem scalarGL2_injective {R : Type*} [CommRing R] :
    Function.Injective (scalarGL2 (R := R)) := by
  intro u v huv
  have h00 : (scalarGL2 u : Matrix (Fin 2) (Fin 2) R) 0 0 =
      (scalarGL2 v : Matrix (Fin 2) (Fin 2) R) 0 0 := by rw [huv]
  simp only [scalarGL2_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact Units.ext h00

/-- Scalar embedding $u \mapsto u I_3 \in \mathrm{GL}_3(R)$. -/
def scalarGL3 {R : Type*} [CommRing R] : Rˣ →* GL (Fin 3) R where
  toFun u := diagGL3 u u u
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL3_val]
  map_mul' u v := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_mul, diagGL3_val, diagGL3_val, diagGL3_val,
      Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Matrix value of `scalarGL3`. -/
theorem scalarGL3_val {R : Type*} [CommRing R] (u : Rˣ) :
    (scalarGL3 u : Matrix (Fin 3) (Fin 3) R) = (u : R) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL3, diagGL3_val]

/-- `scalarGL3 u` is central in $\mathrm{GL}_3(R)$. -/
theorem scalarGL3_mul_comm {R : Type*} [CommRing R] (u : Rˣ) (g : GL (Fin 3) R) :
    scalarGL3 u * g = g * scalarGL3 u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, scalarGL3_val,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- `scalarGL3` is injective. -/
theorem scalarGL3_injective {R : Type*} [CommRing R] :
    Function.Injective (scalarGL3 (R := R)) := by
  intro u v huv
  have h00 : (scalarGL3 u : Matrix (Fin 3) (Fin 3) R) 0 0 =
      (scalarGL3 v : Matrix (Fin 3) (Fin 3) R) 0 0 := by rw [huv]
  simp only [scalarGL3_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact Units.ext h00

/-- Simple-root unipotent element $I_3 + t E_{01} \in \mathrm{GL}_3(R)$. -/
def rootUnip3Upper01 {R : Type*} [CommRing R] (t : R) : GL (Fin 3) R :=
  ⟨!![1, t, 0; 0, 1, 0; 0, 0, 1], !![1, -t, 0; 0, 1, 0; 0, 0, 1],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Simple-root unipotent element $I_3 + t E_{12} \in \mathrm{GL}_3(R)$. -/
def rootUnip3Upper12 {R : Type*} [CommRing R] (t : R) : GL (Fin 3) R :=
  ⟨!![1, 0, 0; 0, 1, t; 0, 0, 1], !![1, 0, 0; 0, 1, -t; 0, 0, 1],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Simple-root unipotent element $I_2 + t E_{01} \in \mathrm{GL}_2(R)$. -/
def rootUnip2Upper01 {R : Type*} [CommRing R] (t : R) : GL (Fin 2) R :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Matrix value of `rootUnip3Upper01`. -/
theorem rootUnip3Upper01_val {R : Type*} [CommRing R] (t : R) :
    (rootUnip3Upper01 t : Matrix (Fin 3) (Fin 3) R) = !![1, t, 0; 0, 1, 0; 0, 0, 1] := by
  rfl

/-- Matrix value of `rootUnip3Upper12`. -/
theorem rootUnip3Upper12_val {R : Type*} [CommRing R] (t : R) :
    (rootUnip3Upper12 t : Matrix (Fin 3) (Fin 3) R) = !![1, 0, 0; 0, 1, t; 0, 0, 1] := by
  rfl

/-- Matrix value of `rootUnip2Upper01`. -/
theorem rootUnip2Upper01_val {R : Type*} [CommRing R] (t : R) :
    (rootUnip2Upper01 t : Matrix (Fin 2) (Fin 2) R) = !![1, t; 0, 1] := by
  rfl

/-! ### 2. Pinned Dual Involutions on $\mathrm{GL}_3(R)$ and $\mathrm{GL}_2(R) \times R^\times$ -/

/-- Rogawski's anti-diagonal pinning matrix
$\Phi_3 = \mathrm{antidiag}(1, -1, 1) \in \mathrm{GL}_3(R)$. -/
def rogawskiPhi3 (R : Type*) [CommRing R] : GL (Fin 3) R :=
  ⟨!![0, 0, 1; 0, -1, 0; 1, 0, 0], !![0, 0, 1; 0, -1, 0; 1, 0, 0],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Underlying matrix of `rogawskiPhi3`. -/
theorem rogawskiPhi3_val (R : Type*) [CommRing R] :
    (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) = !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  rfl

/-- $\Phi_3^2 = 1$. -/
@[simp]
theorem rogawskiPhi3_sq (R : Type*) [CommRing R] :
    rogawskiPhi3 R * rogawskiPhi3 R = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rogawskiPhi3_val, Matrix.mul_apply, Fin.sum_univ_three]

/-- $\Phi_3^{-1} = \Phi_3$. -/
@[simp]
theorem rogawskiPhi3_inv (R : Type*) [CommRing R] :
    (rogawskiPhi3 R)⁻¹ = rogawskiPhi3 R := by
  apply Units.ext
  rfl

/-- $\Phi_3^{\mathsf{T}} = \Phi_3$. -/
theorem rogawskiPhi3_transpose (R : Type*) [CommRing R] :
    (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R)ᵀ =
      (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rogawskiPhi3_val]

/-- $\det(\Phi_3) = 1$ in $R^\times$. -/
theorem rogawskiPhi3_det (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup.det (rogawskiPhi3 R) = 1 := by
  apply Units.ext
  change (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R).det = 1
  rw [rogawskiPhi3_val, Matrix.det_fin_three]
  simp

/-- Pinned dual involution $\theta_3(g) = \Phi_3 ({}^t g)^{-1} \Phi_3^{-1}$ on
$\mathrm{GL}_3(R)$. -/
def dualInvolution3 (R : Type*) [CommRing R] : GL (Fin 3) R ≃* GL (Fin 3) R :=
  (glInvTranspose R).trans (MulAut.conj (rogawskiPhi3 R))

/-- Explicit formula for `dualInvolution3`. -/
theorem dualInvolution3_apply (R : Type*) [CommRing R] (g : GL (Fin 3) R) :
    dualInvolution3 R g = rogawskiPhi3 R * glInvTranspose R g * (rogawskiPhi3 R)⁻¹ := by
  rfl

/-- $\theta_3(\theta_3(g)) = g$. -/
@[simp]
theorem dualInvolution3_dualInvolution3 (R : Type*) [CommRing R] (g : GL (Fin 3) R) :
    dualInvolution3 R (dualInvolution3 R g) = g := by
  apply Units.ext
  change (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) *
      (↑(rogawskiPhi3 R * glInvTranspose R g * (rogawskiPhi3 R)⁻¹)⁻¹ :
        Matrix (Fin 3) (Fin 3) R)ᵀ *
      (↑(rogawskiPhi3 R)⁻¹ : Matrix (Fin 3) (Fin 3) R) = (g : Matrix (Fin 3) (Fin 3) R)
  have hinv : (rogawskiPhi3 R * glInvTranspose R g * (rogawskiPhi3 R)⁻¹)⁻¹ =
      rogawskiPhi3 R * (glInvTranspose R g)⁻¹ * rogawskiPhi3 R := by
    simp [mul_assoc]
  rw [hinv, Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    rogawskiPhi3_transpose, rogawskiPhi3_inv]
  have hgt :
      (↑(glInvTranspose R g)⁻¹ : Matrix (Fin 3) (Fin 3) R)ᵀ = (g : Matrix (Fin 3) (Fin 3) R) := by
    change ((g : Matrix (Fin 3) (Fin 3) R)ᵀ)ᵀ = (g : Matrix (Fin 3) (Fin 3) R)
    exact Matrix.transpose_transpose _
  rw [hgt, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hsq : (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) *
      (rogawskiPhi3 R : Matrix (Fin 3) (Fin 3) R) = 1 := by
    rw [← Units.val_mul, rogawskiPhi3_sq, Units.val_one]
  rw [hsq, one_mul, Matrix.mul_assoc, hsq, mul_one]

/-- `dualInvolution3` is an involution. -/
theorem dualInvolution3_involutive (R : Type*) [CommRing R] :
    Function.Involutive (dualInvolution3 R) :=
  dualInvolution3_dualInvolution3 R

/-- $\det(\theta_3(g)) = (\det g)^{-1}$. -/
theorem dualInvolution3_det (R : Type*) [CommRing R] (g : GL (Fin 3) R) :
    Matrix.GeneralLinearGroup.det (dualInvolution3 R g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  rw [dualInvolution3_apply, map_mul, map_mul, rogawskiPhi3_inv, rogawskiPhi3_det,
    glInvTranspose_det, one_mul, mul_one]

/-- Action of $\theta_3$ on diagonal matrices:
$\theta_3(\mathrm{diag}(a,b,c)) = \mathrm{diag}(c^{-1},b^{-1},a^{-1})$. -/
theorem dualInvolution3_diag {R : Type*} [CommRing R] (a b c : Rˣ) :
    dualInvolution3 R (diagGL3 a b c) = diagGL3 c⁻¹ b⁻¹ a⁻¹ := by
  apply Units.ext
  rw [dualInvolution3_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, rogawskiPhi3_inv, rogawskiPhi3_val, glInvTranspose_val,
    diagGL3_inv, diagGL3_val, diagGL3_val, Matrix.diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]

/-- $\theta_3$ preserves upper-triangular matrices in $\mathrm{GL}_3(R)$. -/
theorem dualInvolution3_upperTriangular {R : Type*} [CommRing R] (g : GL (Fin 3) R)
    (hUT : ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) R) i j = 0) :
    ∀ i j : Fin 3, j < i → (dualInvolution3 R g : Matrix (Fin 3) (Fin 3) R) i j = 0 := by
  have h10 : (g : Matrix (Fin 3) (Fin 3) R) 1 0 = 0 := hUT 1 0 (by decide)
  have h20 : (g : Matrix (Fin 3) (Fin 3) R) 2 0 = 0 := hUT 2 0 (by decide)
  have h21 : (g : Matrix (Fin 3) (Fin 3) R) 2 1 = 0 := hUT 2 1 (by decide)
  have hdet : IsUnit ((g : Matrix (Fin 3) (Fin 3) R) 0 0 *
      (g : Matrix (Fin 3) (Fin 3) R) 1 1 * (g : Matrix (Fin 3) (Fin 3) R) 2 2) := by
    have hd : (g : Matrix (Fin 3) (Fin 3) R).det = (g : Matrix (Fin 3) (Fin 3) R) 0 0 *
        (g : Matrix (Fin 3) (Fin 3) R) 1 1 * (g : Matrix (Fin 3) (Fin 3) R) 2 2 := by
      rw [Matrix.det_fin_three, h10, h20, h21]
      ring
    rw [← hd]
    exact (Matrix.GeneralLinearGroup.det g).isUnit
  have hu0 : IsUnit ((g : Matrix (Fin 3) (Fin 3) R) 0 0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet)
  have hu1 : IsUnit ((g : Matrix (Fin 3) (Fin 3) R) 1 1) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hdet)
  have hu2 : IsUnit ((g : Matrix (Fin 3) (Fin 3) R) 2 2) :=
    isUnit_of_mul_isUnit_right hdet
  rcases hu0 with ⟨a, ha⟩
  rcases hu1 with ⟨b, hb⟩
  rcases hu2 with ⟨c, hc⟩
  set x := (g : Matrix (Fin 3) (Fin 3) R) 0 1
  set y := (g : Matrix (Fin 3) (Fin 3) R) 1 2
  set z := (g : Matrix (Fin 3) (Fin 3) R) 0 2
  let M : Matrix (Fin 3) (Fin 3) R :=
    !![(↑a⁻¹ : R), -(↑a⁻¹ : R) * (↑b⁻¹ : R) * x,
        (↑a⁻¹ : R) * (↑b⁻¹ : R) * (↑c⁻¹ : R) * (x * y - (b : R) * z);
       0, (↑b⁻¹ : R), -(↑b⁻¹ : R) * (↑c⁻¹ : R) * y;
       0, 0, (↑c⁻¹ : R)]
  have ha1 : (a : R) * (↑a⁻¹ : R) = 1 := Units.mul_inv a
  have hb1 : (b : R) * (↑b⁻¹ : R) = 1 := Units.mul_inv b
  have hmul : (g : Matrix (Fin 3) (Fin 3) R) * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M, Matrix.mul_apply, Fin.sum_univ_three, ← ha]
    · suffices -((a : R) * ((↑a⁻¹ : R) * (↑b⁻¹ : R) * x)) + x * (↑b⁻¹ : R) = 0 by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, ← ha, ← hb, ← hc]
      rw [← mul_assoc, ← mul_assoc, ha1, one_mul]
      ring
    · suffices (a : R) * ((↑a⁻¹ : R) * (↑b⁻¹ : R) * (↑c⁻¹ : R) * (x * y - (b : R) * z)) +
          -(x * ((↑b⁻¹ : R) * (↑c⁻¹ : R) * y)) + z * (↑c⁻¹ : R) = 0 by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, ← ha, ← hb, ← hc]
      calc
        (a : R) * ((↑a⁻¹ : R) * (↑b⁻¹ : R) * (↑c⁻¹ : R) * (x * y - (b : R) * z)) +
            -(x * ((↑b⁻¹ : R) * (↑c⁻¹ : R) * y)) + z * (↑c⁻¹ : R)
            = ((a : R) * (↑a⁻¹ : R)) * (↑b⁻¹ : R) * (↑c⁻¹ : R) * (x * y) -
              ((a : R) * (↑a⁻¹ : R)) * ((b : R) * (↑b⁻¹ : R)) * (↑c⁻¹ : R) * z -
              x * (↑b⁻¹ : R) * (↑c⁻¹ : R) * y + z * (↑c⁻¹ : R) := by ring
        _ = 0 := by rw [ha1, hb1]; ring
    · simp [M, Matrix.mul_apply, Fin.sum_univ_three, h10, ← hb]
    · simp [M, Matrix.mul_apply, Fin.sum_univ_three, h10, ← hb]
    · suffices -((b : R) * ((↑b⁻¹ : R) * (↑c⁻¹ : R) * y)) + y * (↑c⁻¹ : R) = 0 by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, ← ha, ← hb, ← hc]
      rw [← mul_assoc, ← mul_assoc, hb1, one_mul]
      ring
    · simp [M, Matrix.mul_apply, Fin.sum_univ_three, h20, h21, ← hc]
    · simp [M, Matrix.mul_apply, Fin.sum_univ_three, h20, h21, ← hc]
    · simp [M, Matrix.mul_apply, Fin.sum_univ_three, h20, h21, ← hc]
  have hginv : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) = M := by
    calc
      (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R)
          = (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * ((g : Matrix (Fin 3) (Fin 3) R) * M) := by
            rw [hmul, mul_one]
      _ = ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * (g : Matrix (Fin 3) (Fin 3) R)) * M := by
            rw [Matrix.mul_assoc]
      _ = M := by rw [Units.inv_mul, one_mul]
  have hMT : Mᵀ =
      !![(↑a⁻¹ : R), 0, 0;
         -(↑a⁻¹ : R) * (↑b⁻¹ : R) * x, (↑b⁻¹ : R), 0;
         (↑a⁻¹ : R) * (↑b⁻¹ : R) * (↑c⁻¹ : R) * (x * y - (b : R) * z),
          -(↑b⁻¹ : R) * (↑c⁻¹ : R) * y, (↑c⁻¹ : R)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro i j hij
  rw [dualInvolution3_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, rogawskiPhi3_inv, rogawskiPhi3_val, glInvTranspose_val,
    hginv, hMT]
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- $\theta_3$ sends the simple-root unipotent $I_3 + t E_{01}$ to $I_3 + t E_{12}$. -/
theorem dualInvolution3_rootUnip01 {R : Type*} [CommRing R] (t : R) :
    dualInvolution3 R (rootUnip3Upper01 t) = rootUnip3Upper12 t := by
  apply Units.ext
  rw [dualInvolution3_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, rogawskiPhi3_inv, rogawskiPhi3_val, glInvTranspose_val]
  have hinv : ((↑(rootUnip3Upper01 t)⁻¹ : Matrix (Fin 3) (Fin 3) R))ᵀ =
      !![1, 0, 0; -t, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hinv, rootUnip3Upper12_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- $\theta_3$ sends the simple-root unipotent $I_3 + t E_{12}$ to $I_3 + t E_{01}$. -/
theorem dualInvolution3_rootUnip12 {R : Type*} [CommRing R] (t : R) :
    dualInvolution3 R (rootUnip3Upper12 t) = rootUnip3Upper01 t := by
  rw [← dualInvolution3_rootUnip01 t, dualInvolution3_dualInvolution3]

/-- Anti-diagonal permutation matrix $\mathrm{antidiag}(1, 1, 1) \in \mathrm{GL}_3(R)$ without the
middle minus sign. -/
def antiDiagPhi3 (R : Type*) [CommRing R] : GL (Fin 3) R :=
  ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Matrix value of `antiDiagPhi3`. -/
theorem antiDiagPhi3_val (R : Type*) [CommRing R] :
    (antiDiagPhi3 R : Matrix (Fin 3) (Fin 3) R) = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  rfl

/-- Unpinned dual involution $g \mapsto J_3 ({}^t g)^{-1} J_3^{-1}$ using `antiDiagPhi3`. -/
def unpinnedDualInvolution3 (R : Type*) [CommRing R] : GL (Fin 3) R ≃* GL (Fin 3) R :=
  (glInvTranspose R).trans (MulAut.conj (antiDiagPhi3 R))

/-- Evaluation formula for `unpinnedDualInvolution3`. -/
theorem unpinnedDualInvolution3_apply (R : Type*) [CommRing R] (g : GL (Fin 3) R) :
    unpinnedDualInvolution3 R g = antiDiagPhi3 R * glInvTranspose R g * (antiDiagPhi3 R)⁻¹ := by
  rfl

/-- Replacing $-1$ by $+1$ in the $(1, 1)$ entry negates the pinned root parameter $t$. -/
theorem unpinnedDualInvolution3_rootUnip01 {R : Type*} [CommRing R] (t : R) :
    unpinnedDualInvolution3 R (rootUnip3Upper01 t) = rootUnip3Upper12 (-t) := by
  apply Units.ext
  rw [unpinnedDualInvolution3_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, antiDiagPhi3_val, glInvTranspose_val]
  have hinv : ((↑(rootUnip3Upper01 t)⁻¹ : Matrix (Fin 3) (Fin 3) R))ᵀ =
      !![1, 0, 0; -t, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hanti : (↑(antiDiagPhi3 R)⁻¹ : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, 1; 0, 1, 0; 1, 0, 0] := rfl
  rw [hinv, hanti, rootUnip3Upper12_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Sharpness of the middle minus sign in $\Phi_3$: whenever $2 t \neq 0$, the unpinned involution
fails to preserve the Chevalley pinning. -/
theorem unpinnedDualInvolution3_rootUnip01_ne {R : Type*} [CommRing R] {t : R}
    (ht : (2 : R) * t ≠ 0) :
    unpinnedDualInvolution3 R (rootUnip3Upper01 t) ≠ rootUnip3Upper12 t := by
  rw [unpinnedDualInvolution3_rootUnip01]
  intro h
  have h12 : (rootUnip3Upper12 (-t) : Matrix (Fin 3) (Fin 3) R) 1 2 =
      (rootUnip3Upper12 t : Matrix (Fin 3) (Fin 3) R) 1 2 := by rw [h]
  change -t = t at h12
  apply ht
  calc
    (2 : R) * t = t + t := by ring
    _ = t - (-t) := by ring
    _ = t - t := by rw [h12]
    _ = 0 := sub_self t

/-- Rank-2 symplectic pinning matrix $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def rogawskiJ2 (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Underlying matrix of `rogawskiJ2`. -/
theorem rogawskiJ2_val (R : Type*) [CommRing R] :
    (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) = !![0, 1; -1, 0] := by
  rfl

/-- $J_2^2 = -I_2$ in $\mathrm{GL}_2(R)$. -/
theorem rogawskiJ2_sq (R : Type*) [CommRing R] :
    rogawskiJ2 R * rogawskiJ2 R = scalarGL2 (-1) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rogawskiJ2_val, scalarGL2_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix form of $J_2^2 = -I_2$. -/
theorem rogawskiJ2_val_sq (R : Type*) [CommRing R] :
    (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) *
      (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) = -1 := by
  rw [← Units.val_mul, rogawskiJ2_sq, scalarGL2_val]
  simp

/-- $J_2^{\mathsf{T}} = -J_2$. -/
theorem rogawskiJ2_transpose (R : Type*) [CommRing R] :
    (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R)ᵀ = -(rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rogawskiJ2_val]

/-- $\det(J_2) = 1$ in $R^\times$. -/
theorem rogawskiJ2_det (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup.det (rogawskiJ2 R) = 1 := by
  apply Units.ext
  change (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R).det = 1
  rw [rogawskiJ2_val, Matrix.det_fin_two]
  simp

/-- $J_2^{-1} = -J_2$ in $\mathrm{GL}_2(R)$. -/
theorem rogawskiJ2_inv (R : Type*) [CommRing R] :
    (rogawskiJ2 R)⁻¹ = scalarGL2 (-1) * rogawskiJ2 R := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rogawskiJ2, scalarGL2_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix form of $J_2^{-1} = -J_2$. -/
theorem rogawskiJ2_inv_val (R : Type*) [CommRing R] :
    (↑(rogawskiJ2 R)⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      -(rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) := by
  rw [rogawskiJ2_inv, scalarGL2_mul_val]
  simp

/-- Pinned dual involution $\theta_2(h) = J_2 ({}^t h)^{-1} J_2^{-1}$ on $\mathrm{GL}_2(R)$. -/
def dualInvolution2 (R : Type*) [CommRing R] : GL (Fin 2) R ≃* GL (Fin 2) R :=
  (glInvTranspose R).trans (MulAut.conj (rogawskiJ2 R))

/-- Explicit formula for `dualInvolution2`. -/
theorem dualInvolution2_apply (R : Type*) [CommRing R] (h : GL (Fin 2) R) :
    dualInvolution2 R h = rogawskiJ2 R * glInvTranspose R h * (rogawskiJ2 R)⁻¹ := by
  rfl

/-- Rank-2 identity $\theta_2(h) = (\det h)^{-1} h$ in $\mathrm{GL}_2(R)$. -/
theorem dualInvolution2_eq_scalar_mul (R : Type*) [CommRing R] (h : GL (Fin 2) R) :
    dualInvolution2 R h = scalarGL2 (Matrix.GeneralLinearGroup.det h)⁻¹ * h := by
  have hprod : (dualInvolution2 R h)⁻¹ * (scalarGL2 (Matrix.GeneralLinearGroup.det h)⁻¹ * h) = 1 :=
    by
    apply Units.ext
    have h1 : (↑(dualInvolution2 R h)⁻¹ : Matrix (Fin 2) (Fin 2) R) =
        (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) * (h : Matrix (Fin 2) (Fin 2) R)ᵀ *
          (↑(rogawskiJ2 R)⁻¹ : Matrix (Fin 2) (Fin 2) R) := by
      have hi : (dualInvolution2 R h)⁻¹ =
          rogawskiJ2 R * (glInvTranspose R h)⁻¹ * (rogawskiJ2 R)⁻¹ := by
        rw [dualInvolution2_apply]
        simp [mul_assoc]
      rw [hi, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
      rfl
    rw [Matrix.GeneralLinearGroup.coe_mul, scalarGL2_mul_val, mul_smul_comm, h1]
    have hmul : (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) * (h : Matrix (Fin 2) (Fin 2) R)ᵀ *
        (↑(rogawskiJ2 R)⁻¹ : Matrix (Fin 2) (Fin 2) R) * (h : Matrix (Fin 2) (Fin 2) R) =
        (Matrix.GeneralLinearGroup.det h : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      change (rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) * (h : Matrix (Fin 2) (Fin 2) R)ᵀ *
          (↑(rogawskiJ2 R)⁻¹ : Matrix (Fin 2) (Fin 2) R) * (h : Matrix (Fin 2) (Fin 2) R) =
        (h : Matrix (Fin 2) (Fin 2) R).det • (1 : Matrix (Fin 2) (Fin 2) R)
      rw [Matrix.det_fin_two, rogawskiJ2_inv_val, rogawskiJ2_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring
    rw [hmul, smul_smul]
    have hinv : ((Matrix.GeneralLinearGroup.det h)⁻¹ : Rˣ).val *
        (Matrix.GeneralLinearGroup.det h : R) = 1 := Units.inv_mul _
    rw [hinv, one_smul, Units.val_one]
  exact eq_of_inv_mul_eq_one hprod

/-- Matrix form of the rank-2 identity $\theta_2(h) = (\det h)^{-1} \cdot h$. -/
theorem dualInvolution2_eq_det_inv_smul (R : Type*) [CommRing R] (h : GL (Fin 2) R) :
    (dualInvolution2 R h : Matrix (Fin 2) (Fin 2) R) =
      ((Matrix.GeneralLinearGroup.det h)⁻¹ : Rˣ).val • (h : Matrix (Fin 2) (Fin 2) R) := by
  rw [dualInvolution2_eq_scalar_mul, scalarGL2_mul_val]

/-- Determinant of $\theta_2(h)$ is $(\det h)^{-1}$. -/
theorem dualInvolution2_det (R : Type*) [CommRing R] (h : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.det (dualInvolution2 R h) =
      (Matrix.GeneralLinearGroup.det h)⁻¹ := by
  rw [dualInvolution2_apply, map_mul, map_mul, map_inv, rogawskiJ2_det, glInvTranspose_det]
  simp

/-- $\theta_2$ acts by inversion on scalar matrices. -/
theorem dualInvolution2_scalarGL2 {R : Type*} [CommRing R] (u : Rˣ) :
    dualInvolution2 R (scalarGL2 u) = scalarGL2 u⁻¹ := by
  rw [dualInvolution2_eq_scalar_mul]
  have hd : Matrix.GeneralLinearGroup.det (scalarGL2 u) = u * u := by
    apply Units.ext
    change (scalarGL2 u : Matrix (Fin 2) (Fin 2) R).det = (u : R) * (u : R)
    rw [scalarGL2_val, Matrix.det_fin_two]
    simp
  rw [hd, _root_.mul_inv_rev, map_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- $\theta_2(\theta_2(h)) = h$. -/
@[simp]
theorem dualInvolution2_dualInvolution2 (R : Type*) [CommRing R] (h : GL (Fin 2) R) :
    dualInvolution2 R (dualInvolution2 R h) = h := by
  rw [dualInvolution2_eq_scalar_mul, dualInvolution2_det, inv_inv,
    dualInvolution2_eq_scalar_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- `dualInvolution2` is an involution. -/
theorem dualInvolution2_involutive (R : Type*) [CommRing R] :
    Function.Involutive (dualInvolution2 R) :=
  dualInvolution2_dualInvolution2 R

/-- Action of $\theta_2$ on diagonal matrices:
$\theta_2(\mathrm{diag}(a,b)) = \mathrm{diag}(b^{-1}, a^{-1})$. -/
theorem dualInvolution2_diag {R : Type*} [CommRing R] (a b : Rˣ) :
    dualInvolution2 R (diagGL2 a b) = diagGL2 b⁻¹ a⁻¹ := by
  apply Units.ext
  rw [dualInvolution2_eq_det_inv_smul, diagGL2_det]
  ext i j
  fin_cases i <;> fin_cases j
  · change (↑(a * b)⁻¹ : R) * (a : R) = (↑b⁻¹ : R)
    rw [← Units.val_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  · simp [diagGL2_val]
  · simp [diagGL2_val]
  · change (↑(a * b)⁻¹ : R) * (b : R) = (↑a⁻¹ : R)
    rw [← Units.val_mul, _root_.mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]

/-- $\theta_2$ fixes the simple-root unipotent $I_2 + t E_{01}$. -/
theorem dualInvolution2_rootUnip01 {R : Type*} [CommRing R] (t : R) :
    dualInvolution2 R (rootUnip2Upper01 t) = rootUnip2Upper01 t := by
  rw [dualInvolution2_eq_scalar_mul]
  have hd : Matrix.GeneralLinearGroup.det (rootUnip2Upper01 t) = 1 := by
    apply Units.ext
    change (rootUnip2Upper01 t : Matrix (Fin 2) (Fin 2) R).det = 1
    rw [rootUnip2Upper01_val, Matrix.det_fin_two]
    simp
  rw [hd, inv_one, map_one, one_mul]

/-- Dual involution $\theta_H(h, z) = (\theta_2(h), z^{-1})$ on
$\widehat{H} = \mathrm{GL}_2(R) \times R^\times$. -/
def dualInvolutionH (R : Type*) [CommRing R] :
    (GL (Fin 2) R × Rˣ) ≃* (GL (Fin 2) R × Rˣ) where
  toFun x := (dualInvolution2 R x.1, x.2⁻¹)
  invFun x := (dualInvolution2 R x.1, x.2⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    ext <;> simp [mul_comm]

/-- Component evaluation of `dualInvolutionH`. -/
theorem dualInvolutionH_apply (R : Type*) [CommRing R] (h : GL (Fin 2) R) (z : Rˣ) :
    dualInvolutionH R (h, z) = (dualInvolution2 R h, z⁻¹) := by
  rfl

/-- $\theta_H(\theta_H(x)) = x$. -/
@[simp]
theorem dualInvolutionH_dualInvolutionH (R : Type*) [CommRing R] (x : GL (Fin 2) R × Rˣ) :
    dualInvolutionH R (dualInvolutionH R x) = x :=
  (dualInvolutionH R).left_inv x

/-- `dualInvolutionH` is an involution. -/
theorem dualInvolutionH_involutive (R : Type*) [CommRing R] :
    Function.Involutive (dualInvolutionH R) :=
  dualInvolutionH_dualInvolutionH R

/-! ### 3. Endoscopic Element $s_H$, Centralizer $\widehat{H}$, and Twist Matrix $n_0$ -/

/-- Endoscopic semisimple element $s_H = \mathrm{diag}(1, -1, 1) \in \mathrm{GL}_3(R)$. -/
def endoscopicElem3 (R : Type*) [CommRing R] : GL (Fin 3) R :=
  diagGL3 1 (-1) 1

/-- Matrix value of `endoscopicElem3`. -/
theorem endoscopicElem3_val (R : Type*) [CommRing R] :
    (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) = Matrix.diagonal ![1, -1, 1] := by
  rfl

/-- $s_H^2 = 1$. -/
@[simp]
theorem endoscopicElem3_sq (R : Type*) [CommRing R] :
    endoscopicElem3 R * endoscopicElem3 R = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endoscopicElem3_val, Matrix.mul_apply, Fin.sum_univ_three]

/-- $s_H^{-1} = s_H$. -/
@[simp]
theorem endoscopicElem3_inv (R : Type*) [CommRing R] :
    (endoscopicElem3 R)⁻¹ = endoscopicElem3 R := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endoscopicElem3, diagGL3_inv, diagGL3_val]

/-- $\det(s_H) = -1$ in $R^\times$. -/
theorem endoscopicElem3_det (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup.det (endoscopicElem3 R) = -1 := by
  rw [endoscopicElem3, diagGL3_det]
  simp

/-- $\theta_3(s_H) = s_H$. -/
theorem dualInvolution3_endoscopicElem3 (R : Type*) [CommRing R] :
    dualInvolution3 R (endoscopicElem3 R) = endoscopicElem3 R := by
  rw [endoscopicElem3, dualInvolution3_diag]
  simp

private def endoscopicEmbedMat {R : Type*} [CommRing R]
    (h : Matrix (Fin 2) (Fin 2) R) (z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![h 0 0, 0, h 0 1; 0, z, 0; h 1 0, 0, h 1 1]

private theorem endoscopicEmbedMat_one {R : Type*} [CommRing R] :
    endoscopicEmbedMat (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endoscopicEmbedMat]

private theorem endoscopicEmbedMat_mul {R : Type*} [CommRing R]
    (h₁ h₂ : Matrix (Fin 2) (Fin 2) R) (z₁ z₂ : R) :
    endoscopicEmbedMat (h₁ * h₂) (z₁ * z₂) =
      endoscopicEmbedMat h₁ z₁ * endoscopicEmbedMat h₂ z₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endoscopicEmbedMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Endoscopic dual embedding $\iota : \mathrm{GL}_2(R) \times R^\times \to \mathrm{GL}_3(R)$. -/
def endoscopicEmbedHat (R : Type*) [CommRing R] :
    (GL (Fin 2) R × Rˣ) →* GL (Fin 3) R where
  toFun x :=
    ⟨endoscopicEmbedMat (x.1 : Matrix (Fin 2) (Fin 2) R) (x.2 : R),
      endoscopicEmbedMat (↑x.1⁻¹ : Matrix (Fin 2) (Fin 2) R) (↑x.2⁻¹ : R),
      by rw [← endoscopicEmbedMat_mul, Units.mul_inv, Units.mul_inv, endoscopicEmbedMat_one],
      by rw [← endoscopicEmbedMat_mul, Units.inv_mul, Units.inv_mul, endoscopicEmbedMat_one]⟩
  map_one' := by
    apply Units.ext
    exact endoscopicEmbedMat_one
  map_mul' x y := by
    apply Units.ext
    exact endoscopicEmbedMat_mul _ _ _ _

/-- Underlying matrix of `endoscopicEmbedHat`. -/
theorem endoscopicEmbedHat_val (R : Type*) [CommRing R] (h : GL (Fin 2) R) (z : Rˣ) :
    (endoscopicEmbedHat R (h, z) : Matrix (Fin 3) (Fin 3) R) =
      !![(h : Matrix (Fin 2) (Fin 2) R) 0 0, 0, (h : Matrix (Fin 2) (Fin 2) R) 0 1;
         0, (z : R), 0;
         (h : Matrix (Fin 2) (Fin 2) R) 1 0, 0, (h : Matrix (Fin 2) (Fin 2) R) 1 1] := by
  rfl

/-- `endoscopicEmbedHat` maps `(diagGL2 a b, z)` to `diagGL3 a z b`. -/
theorem endoscopicEmbedHat_diagGL2 {R : Type*} [CommRing R] (a b z : Rˣ) :
    endoscopicEmbedHat R (diagGL2 a b, z) = diagGL3 a z b := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endoscopicEmbedHat_val, diagGL2_val, diagGL3_val]

/-- `endoscopicEmbedHat` is injective. -/
theorem endoscopicEmbedHat_injective (R : Type*) [CommRing R] :
    Function.Injective (endoscopicEmbedHat R) := by
  rintro ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ heq
  have hmat : (endoscopicEmbedHat R (h₁, z₁) : Matrix (Fin 3) (Fin 3) R) =
      (endoscopicEmbedHat R (h₂, z₂) : Matrix (Fin 3) (Fin 3) R) := by rw [heq]
  have hz : (z₁ : R) = (z₂ : R) := by
    have := congr_fun (congr_fun hmat 1) 1
    simpa [endoscopicEmbedHat_val] using this
  have hh : h₁ = h₂ := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [endoscopicEmbedHat_val] using congr_fun (congr_fun hmat 0) 0
    · simpa [endoscopicEmbedHat_val] using congr_fun (congr_fun hmat 0) 2
    · simpa [endoscopicEmbedHat_val] using congr_fun (congr_fun hmat 2) 0
    · simpa [endoscopicEmbedHat_val] using congr_fun (congr_fun hmat 2) 2
  exact Prod.ext hh (Units.ext hz)

/-- $\det(\iota(h, z)) = (\det h) z$. -/
theorem endoscopicEmbedHat_det (R : Type*) [CommRing R] (h : GL (Fin 2) R) (z : Rˣ) :
    Matrix.GeneralLinearGroup.det (endoscopicEmbedHat R (h, z)) =
      Matrix.GeneralLinearGroup.det h * z := by
  apply Units.ext
  change (endoscopicEmbedHat R (h, z) : Matrix (Fin 3) (Fin 3) R).det =
    (h : Matrix (Fin 2) (Fin 2) R).det * (z : R)
  rw [endoscopicEmbedHat_val, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- $\mathrm{tr}(\iota(h, z)) = \mathrm{tr}(h) + z$. -/
theorem endoscopicEmbedHat_trace (R : Type*) [CommRing R] (h : GL (Fin 2) R) (z : Rˣ) :
    Matrix.trace (endoscopicEmbedHat R (h, z) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.trace (h : Matrix (Fin 2) (Fin 2) R) + (z : R) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two, endoscopicEmbedHat_val]
  ring

/-- Every element in the image of `endoscopicEmbedHat` commutes with $s_H$. -/
theorem endoscopicEmbedHat_comm_endoscopicElem3 (R : Type*) [CommRing R]
    (x : GL (Fin 2) R × Rˣ) :
    endoscopicEmbedHat R x * endoscopicElem3 R =
      endoscopicElem3 R * endoscopicEmbedHat R x := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endoscopicEmbedHat, endoscopicEmbedMat, endoscopicElem3_val, Matrix.mul_apply,
      Fin.sum_univ_three]

private theorem entry_eq_zero_of_comm_endoscopicElem3 {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) {A : Matrix (Fin 3) (Fin 3) R}
    (hcomm : A * (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) =
      (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) * A) :
    A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 2 1 = 0 := by
  have hcancel : ∀ x : R, -x = x → x = 0 := fun x hx => by
    have h2x : x * (2 : R) = 0 := by
      calc
        x * (2 : R) = x + x := by ring
        _ = x + (-x) := by rw [hx]
        _ = 0 := add_neg_cancel x
    exact h2.mul_left_eq_zero.mp h2x
  refine ⟨hcancel _ ?_, hcancel _ ?_, hcancel _ ?_, hcancel _ ?_⟩
  · simpa [endoscopicElem3_val, Matrix.mul_apply, Fin.sum_univ_three] using
      congr_fun (congr_fun hcomm 0) 1
  · simpa [endoscopicElem3_val, Matrix.mul_apply, Fin.sum_univ_three] using
      (congr_fun (congr_fun hcomm 1) 0).symm
  · simpa [endoscopicElem3_val, Matrix.mul_apply, Fin.sum_univ_three] using
      (congr_fun (congr_fun hcomm 1) 2).symm
  · simpa [endoscopicElem3_val, Matrix.mul_apply, Fin.sum_univ_three] using
      congr_fun (congr_fun hcomm 2) 1

/-- Exact centralizer theorem: when $2 \in R^\times$, the centralizer of $s_H$ in $\mathrm{GL}_3(R)$
coincides with the image of
$\iota : \mathrm{GL}_2(R) \times R^\times \hookrightarrow \mathrm{GL}_3(R)$. -/
theorem comm_endoscopicElem3_iff_mem_range {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (g : GL (Fin 3) R) :
    g * endoscopicElem3 R = endoscopicElem3 R * g ↔ g ∈ Set.range (endoscopicEmbedHat R) := by
  constructor
  · intro hcomm
    have hcomm_val : (g : Matrix (Fin 3) (Fin 3) R) *
        (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) =
        (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) * (g : Matrix (Fin 3) (Fin 3) R) := by
      rw [← Units.val_mul, ← Units.val_mul, hcomm]
    have hcomm_inv : g⁻¹ * endoscopicElem3 R = endoscopicElem3 R * g⁻¹ := by
      calc
        g⁻¹ * endoscopicElem3 R = g⁻¹ * (endoscopicElem3 R * g) * g⁻¹ := by
          rw [mul_assoc (g⁻¹), mul_assoc (endoscopicElem3 R), mul_inv_cancel, mul_one]
        _ = g⁻¹ * (g * endoscopicElem3 R) * g⁻¹ := by rw [hcomm]
        _ = endoscopicElem3 R * g⁻¹ := by
          rw [← mul_assoc (g⁻¹), inv_mul_cancel, one_mul]
    have hcomm_inv_val : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) *
        (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) =
        (endoscopicElem3 R : Matrix (Fin 3) (Fin 3) R) * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) := by
      rw [← Units.val_mul, ← Units.val_mul, hcomm_inv]
    obtain ⟨g01, g10, g12, g21⟩ := entry_eq_zero_of_comm_endoscopicElem3 h2 hcomm_val
    obtain ⟨i01, i10, i12, i21⟩ := entry_eq_zero_of_comm_endoscopicElem3 h2 hcomm_inv_val
    let A : Matrix (Fin 2) (Fin 2) R :=
      !![(g : Matrix (Fin 3) (Fin 3) R) 0 0, (g : Matrix (Fin 3) (Fin 3) R) 0 2;
         (g : Matrix (Fin 3) (Fin 3) R) 2 0, (g : Matrix (Fin 3) (Fin 3) R) 2 2]
    let B : Matrix (Fin 2) (Fin 2) R :=
      !![(↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0, (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 2;
         (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 2 0, (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 2 2]
    have hg_mul : (g : Matrix (Fin 3) (Fin 3) R) * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) = 1 :=
      Units.mul_inv g
    have hinv_mul : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * (g : Matrix (Fin 3) (Fin 3) R) = 1 :=
      Units.inv_mul g
    have hAB : A * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, g01, i10] using
          congr_fun (congr_fun hg_mul 0) 0
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, g01, i12] using
          congr_fun (congr_fun hg_mul 0) 2
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, g21, i10] using
          congr_fun (congr_fun hg_mul 2) 0
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, g21, i12] using
          congr_fun (congr_fun hg_mul 2) 2
    have hBA : B * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, i01, g10] using
          congr_fun (congr_fun hinv_mul 0) 0
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, i01, g12] using
          congr_fun (congr_fun hinv_mul 0) 2
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, i21, g10] using
          congr_fun (congr_fun hinv_mul 2) 0
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, i21, g12] using
          congr_fun (congr_fun hinv_mul 2) 2
    have hz1 : (g : Matrix (Fin 3) (Fin 3) R) 1 1 * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := by
      have h11 := congr_fun (congr_fun hg_mul 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, g10, g12] at h11
      simpa using h11
    have hz2 : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1 * (g : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := by
      have h11 := congr_fun (congr_fun hinv_mul 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, i10, i12] at h11
      simpa using h11
    refine ⟨(⟨A, B, hAB, hBA⟩, ⟨(g : Matrix (Fin 3) (Fin 3) R) 1 1,
      (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1, hz1, hz2⟩), ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [endoscopicEmbedHat_val, A, g01, g10, g12, g21]
  · rintro ⟨x, rfl⟩
    exact endoscopicEmbedHat_comm_endoscopicElem3 R x

/-- Characteristic-$2$ degeneracy: $s_H = 1$ over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem endoscopicElem3_zmod2_eq_one : endoscopicElem3 (ZMod 2) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Characteristic-$2$ sharpness: $I_3 + E_{01} \in \mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})$ commutes
with $s_H$ yet lies outside the image of $\iota$. -/
theorem rootUnip3Upper01_zmod2_comm_and_not_mem_range :
    rootUnip3Upper01 (1 : ZMod 2) * endoscopicElem3 (ZMod 2) =
        endoscopicElem3 (ZMod 2) * rootUnip3Upper01 (1 : ZMod 2) ∧
      rootUnip3Upper01 (1 : ZMod 2) ∉ Set.range (endoscopicEmbedHat (ZMod 2)) := by
  refine ⟨by rw [endoscopicElem3_zmod2_eq_one, mul_one, one_mul], ?_⟩
  rintro ⟨⟨h, z⟩, hx⟩
  have h01 : (endoscopicEmbedHat (ZMod 2) (h, z) : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 =
      (rootUnip3Upper01 (1 : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 := by rw [hx]
  simp only [endoscopicEmbedHat_val, rootUnip3Upper01_val, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  exact zero_ne_one h01

/-- Sign-discrepancy twist matrix $n_0 = \mathrm{diag}(1, 1, -1) \in \mathrm{GL}_3(R)$. -/
def endoscopicTwistMat (R : Type*) [CommRing R] : GL (Fin 3) R :=
  diagGL3 1 1 (-1)

/-- Matrix value of `endoscopicTwistMat`. -/
theorem endoscopicTwistMat_val (R : Type*) [CommRing R] :
    (endoscopicTwistMat R : Matrix (Fin 3) (Fin 3) R) = Matrix.diagonal ![1, 1, -1] := by
  rfl

/-- $n_0^2 = 1$. -/
@[simp]
theorem endoscopicTwistMat_sq (R : Type*) [CommRing R] :
    endoscopicTwistMat R * endoscopicTwistMat R = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endoscopicTwistMat_val, Matrix.mul_apply, Fin.sum_univ_three]

/-- $n_0^{-1} = n_0$. -/
@[simp]
theorem endoscopicTwistMat_inv (R : Type*) [CommRing R] :
    (endoscopicTwistMat R)⁻¹ = endoscopicTwistMat R := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endoscopicTwistMat, diagGL3_inv, diagGL3_val]

private theorem endoscopicTwistMat_mul_phi3 (R : Type*) [CommRing R] :
    ((endoscopicTwistMat R * rogawskiPhi3 R : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, 1; 0, -1, 0; -1, 0, 0] := by
  rw [Matrix.GeneralLinearGroup.coe_mul, endoscopicTwistMat_val, rogawskiPhi3_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem phi3_inv_mul_twistMat_inv (R : Type*) [CommRing R] :
    (((rogawskiPhi3 R)⁻¹ * (endoscopicTwistMat R)⁻¹ : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, -1; 0, -1, 0; 1, 0, 0] := by
  rw [Matrix.GeneralLinearGroup.coe_mul, rogawskiPhi3_inv, endoscopicTwistMat_inv,
    rogawskiPhi3_val, endoscopicTwistMat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Sign-discrepancy conjugation identity:
$n_0 \cdot \theta_3(\iota(h, z)) \cdot n_0^{-1} = \iota(\theta_H(h, z))$. -/
theorem endoscopicTwistMat_conj_dualInvolution3 (R : Type*) [CommRing R]
    (x : GL (Fin 2) R × Rˣ) :
    endoscopicTwistMat R * dualInvolution3 R (endoscopicEmbedHat R x) *
      (endoscopicTwistMat R)⁻¹ = endoscopicEmbedHat R (dualInvolutionH R x) := by
  rcases x with ⟨h, z⟩
  apply Units.ext
  have hT : (endoscopicEmbedMat (↑h⁻¹ : Matrix (Fin 2) (Fin 2) R) (↑z⁻¹ : R))ᵀ =
      endoscopicEmbedMat (↑h⁻¹ : Matrix (Fin 2) (Fin 2) R)ᵀ (↑z⁻¹ : R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hL : ((endoscopicTwistMat R * dualInvolution3 R (endoscopicEmbedHat R (h, z)) *
        (endoscopicTwistMat R)⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      ((endoscopicTwistMat R * rogawskiPhi3 R : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
        endoscopicEmbedMat (↑h⁻¹ : Matrix (Fin 2) (Fin 2) R)ᵀ (↑z⁻¹ : R) *
        (((rogawskiPhi3 R)⁻¹ * (endoscopicTwistMat R)⁻¹ : GL (Fin 3) R) :
          Matrix (Fin 3) (Fin 3) R) := by
    have hinv_e : (↑(endoscopicEmbedHat R (h, z))⁻¹ : Matrix (Fin 3) (Fin 3) R) =
        endoscopicEmbedMat (↑h⁻¹ : Matrix (Fin 2) (Fin 2) R) (↑z⁻¹ : R) := rfl
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      dualInvolution3_apply, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul, glInvTranspose_val, hinv_e, hT,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]
  have hR : (endoscopicEmbedHat R (dualInvolutionH R (h, z)) : Matrix (Fin 3) (Fin 3) R) =
      endoscopicEmbedMat ((rogawskiJ2 R : Matrix (Fin 2) (Fin 2) R) *
        (↑h⁻¹ : Matrix (Fin 2) (Fin 2) R)ᵀ *
        (↑(rogawskiJ2 R)⁻¹ : Matrix (Fin 2) (Fin 2) R)) (↑z⁻¹ : R) := rfl
  rw [hL, hR, endoscopicTwistMat_mul_phi3, phi3_inv_mul_twistMat_inv,
    rogawskiJ2_inv_val, rogawskiJ2_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endoscopicEmbedMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct]

/-- Coboundary identity $n_0 \cdot \theta_3(n_0) = \iota(-I_2, 1)$. -/
theorem endoscopicTwistMat_mul_dualInvolution3_self (R : Type*) [CommRing R] :
    endoscopicTwistMat R * dualInvolution3 R (endoscopicTwistMat R) =
      endoscopicEmbedHat R (scalarGL2 (-1), 1) := by
  rw [endoscopicTwistMat, dualInvolution3_diag]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagGL3_val, endoscopicEmbedHat_val, scalarGL2_val, Matrix.mul_apply, Fin.sum_univ_three]

/-- Whenever $-1 \neq 1$ in $R^\times$, $n_0 \cdot \theta_3(n_0) \neq 1$. -/
theorem endoscopicTwistMat_mul_dualInvolution3_self_ne_one {R : Type*} [CommRing R]
    (hneg : (-1 : Rˣ) ≠ 1) :
    endoscopicTwistMat R * dualInvolution3 R (endoscopicTwistMat R) ≠ 1 := by
  rw [endoscopicTwistMat_mul_dualInvolution3_self]
  intro h
  rw [← map_one (endoscopicEmbedHat R)] at h
  have h1 : (scalarGL2 (-1 : Rˣ), (1 : Rˣ)) = (1, 1) := endoscopicEmbedHat_injective R h
  have h2 : scalarGL2 (-1 : Rˣ) = scalarGL2 (1 : Rˣ) := by
    simpa using congr_arg Prod.fst h1
  exact hneg (scalarGL2_injective h2)

end PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy
