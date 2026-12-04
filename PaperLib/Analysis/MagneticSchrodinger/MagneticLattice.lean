/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.PlanarCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Magnetic Lattices, Automorphy Cocycles, and Lowest Landau Level Theta Functions

Develops planar lattice shape parameterizations on `UpperHalfPlane`, magnetic automorphy cocycles
with Chern-number flux quantization, magnetic-translation covariance of covariant derivatives, and
lowest Landau level Jacobi theta functions on `EuclideanSpace ℝ (Fin 2)`. All results are proved
under standard Lean axioms.

## Main declarations

* `MagneticSchrodinger.latticeShapeMatrix`, `MagneticSchrodinger.latticeShapeMatrixInv`,
  `MagneticSchrodinger.latticeShapeLinearMap`, `MagneticSchrodinger.latticeShapeEquiv`,
  `MagneticSchrodinger.latticeShapePullback`: unimodular shape map `m_τ`, Lebesgue measure
  preservation, and exact chain-rule identities for `partialDeriv`.
* `MagneticSchrodinger.latticeBasis`, `MagneticSchrodinger.rescaledLatticeBasis`,
  `MagneticSchrodinger.planarLattice`, `MagneticSchrodinger.fundamentalParallelogram`,
  `MagneticSchrodinger.hexagonalShape`, `MagneticSchrodinger.squareShape`: planar lattice bases,
  covolume identities, lattice subgroups, fundamental parallelograms, and modular shapes.
* `MagneticSchrodinger.IsAutomorphyExponent`, `MagneticSchrodinger.cocycleChern`,
  `MagneticSchrodinger.IsMagneticPhaseOffset`, `MagneticSchrodinger.magneticCocycle`,
  `MagneticSchrodinger.canonicalMagneticPhaseOffset`: automorphy cocycles, integer Chern numbers,
  and canonical phase offsets under flux quantization.
* `MagneticSchrodinger.IsLatticePeriodic`, `MagneticSchrodinger.IsMagneticEquivariant`,
  `MagneticSchrodinger.IsLandauPotentialEquivariant`,
  `MagneticSchrodinger.lowestLandauGaussian`, `MagneticSchrodinger.lowestLandauTheta`: magnetic
  equivariance, covariance of `magDeriv`/`magDbar`, Gaussian intertwining, and evenness,
  annihilation, and magnetic equivariance of `lowestLandauTheta`.
-/

public section

noncomputable section

open Matrix
open scoped Topology

namespace MagneticSchrodinger

/-! ### Section 1: Planar Lattice Shape Parameterization and Fundamental Domains -/

private theorem inv_sqrt_im_mul_im (τ : UpperHalfPlane) :
    (Real.sqrt τ.im)⁻¹ * τ.im = Real.sqrt τ.im := by
  calc
    (Real.sqrt τ.im)⁻¹ * τ.im
        = (Real.sqrt τ.im)⁻¹ * (Real.sqrt τ.im * Real.sqrt τ.im) := by
            rw [Real.mul_self_sqrt τ.im_pos.le]
    _ = Real.sqrt τ.im := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr τ.im_pos).ne', one_mul]

private theorem inv_sqrt_im_mul_self_mul_im (τ : UpperHalfPlane) :
    (Real.sqrt τ.im)⁻¹ * ((Real.sqrt τ.im)⁻¹ * τ.im) = 1 := by
  rw [inv_sqrt_im_mul_im, inv_mul_cancel₀ (Real.sqrt_pos.mpr τ.im_pos).ne']

/-- Unimodular `2 × 2` shape matrix `m_τ = (Im τ)^{-1/2} [[1, Re τ], [0, Im τ]]`. -/
def latticeShapeMatrix (τ : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.sqrt τ.im)⁻¹, (Real.sqrt τ.im)⁻¹ * τ.re; 0, (Real.sqrt τ.im)⁻¹ * τ.im]

theorem latticeShapeMatrix_def (τ : UpperHalfPlane) :
    latticeShapeMatrix τ =
      !![(Real.sqrt τ.im)⁻¹, (Real.sqrt τ.im)⁻¹ * τ.re; 0, (Real.sqrt τ.im)⁻¹ * τ.im] := by rfl

@[simp]
theorem latticeShapeMatrix_apply (τ : UpperHalfPlane) (i j : Fin 2) :
    latticeShapeMatrix τ i j =
      (!![(Real.sqrt τ.im)⁻¹, (Real.sqrt τ.im)⁻¹ * τ.re; 0, (Real.sqrt τ.im)⁻¹ * τ.im]) i j := by
  rfl

/-- Explicit inverse `m_τ⁻¹ = (Im τ)^{-1/2} [[Im τ, -Re τ], [0, 1]]` of `latticeShapeMatrix τ`. -/
def latticeShapeMatrixInv (τ : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.sqrt τ.im)⁻¹ * τ.im, -((Real.sqrt τ.im)⁻¹ * τ.re); 0, (Real.sqrt τ.im)⁻¹]

theorem latticeShapeMatrixInv_def (τ : UpperHalfPlane) :
    latticeShapeMatrixInv τ =
      !![(Real.sqrt τ.im)⁻¹ * τ.im, -((Real.sqrt τ.im)⁻¹ * τ.re); 0, (Real.sqrt τ.im)⁻¹] := by rfl

@[simp]
theorem latticeShapeMatrixInv_apply (τ : UpperHalfPlane) (i j : Fin 2) :
    latticeShapeMatrixInv τ i j =
      (!![(Real.sqrt τ.im)⁻¹ * τ.im, -((Real.sqrt τ.im)⁻¹ * τ.re); 0, (Real.sqrt τ.im)⁻¹]) i j :=
  by rfl

/-- The lattice shape matrix has unit determinant. -/
theorem det_latticeShapeMatrix (τ : UpperHalfPlane) : (latticeShapeMatrix τ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [latticeShapeMatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero]
  exact inv_sqrt_im_mul_self_mul_im τ

/-- Right inverse identity `m_τ * m_τ⁻¹ = I`. -/
theorem latticeShapeMatrix_mul_inv (τ : UpperHalfPlane) :
    latticeShapeMatrix τ * latticeShapeMatrixInv τ = 1 := by
  have h1 := inv_sqrt_im_mul_self_mul_im τ
  have h2 : ((Real.sqrt τ.im)⁻¹ * τ.im) * (Real.sqrt τ.im)⁻¹ = 1 := by rw [mul_comm]; exact h1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h1]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_neg, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h2]

/-- Left inverse identity `m_τ⁻¹ * m_τ = I`. -/
theorem latticeShapeMatrixInv_mul (τ : UpperHalfPlane) :
    latticeShapeMatrixInv τ * latticeShapeMatrix τ = 1 := by
  have h1 := inv_sqrt_im_mul_self_mul_im τ
  have h2 : ((Real.sqrt τ.im)⁻¹ * τ.im) * (Real.sqrt τ.im)⁻¹ = 1 := by rw [mul_comm]; exact h1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h2]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h1]

private def matrixToEuclideanCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (Matrix.toLin' M).toContinuousLinearMap).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private theorem matrixToEuclideanCLM_comp (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    matrixToEuclideanCLM M (matrixToEuclideanCLM N x) = matrixToEuclideanCLM (M * N) x := by
  ext i
  change (M *ᵥ (N *ᵥ fun k ↦ x k)) i = ((M * N) *ᵥ fun k ↦ x k) i
  rw [Matrix.mulVec_mulVec]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` given by `latticeShapeMatrix τ`. -/
def latticeShapeLinearMap (τ : UpperHalfPlane) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matrixToEuclideanCLM (latticeShapeMatrix τ)

theorem latticeShapeLinearMap_def (τ : UpperHalfPlane) :
    latticeShapeLinearMap τ =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (Matrix.toLin' (latticeShapeMatrix τ)).toContinuousLinearMap).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap := by rfl

@[simp]
theorem latticeShapeLinearMap_zero (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    latticeShapeLinearMap τ x 0 =
      (Real.sqrt τ.im)⁻¹ * x 0 + (Real.sqrt τ.im)⁻¹ * τ.re * x 1 := by
  change (latticeShapeMatrix τ *ᵥ fun k ↦ x k) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem latticeShapeLinearMap_one (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    latticeShapeLinearMap τ x 1 = (Real.sqrt τ.im)⁻¹ * τ.im * x 1 := by
  change (latticeShapeMatrix τ *ᵥ fun k ↦ x k) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin 2)` induced by
`latticeShapeMatrix τ`. -/
def latticeShapeEquiv (τ : UpperHalfPlane) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse
    (latticeShapeLinearMap τ)
    (matrixToEuclideanCLM (latticeShapeMatrixInv τ))
    (fun x ↦ by
      change matrixToEuclideanCLM (latticeShapeMatrixInv τ)
        (matrixToEuclideanCLM (latticeShapeMatrix τ) x) = x
      rw [matrixToEuclideanCLM_comp, latticeShapeMatrixInv_mul]
      ext i; change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun k ↦ x k) i = x i; simp)
    (fun x ↦ by
      change matrixToEuclideanCLM (latticeShapeMatrix τ)
        (matrixToEuclideanCLM (latticeShapeMatrixInv τ) x) = x
      rw [matrixToEuclideanCLM_comp, latticeShapeMatrix_mul_inv]
      ext i; change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun k ↦ x k) i = x i; simp)

theorem latticeShapeEquiv_toContinuousLinearMap (τ : UpperHalfPlane) :
    (latticeShapeEquiv τ).toContinuousLinearMap = latticeShapeLinearMap τ := by rfl

@[simp]
theorem latticeShapeEquiv_apply (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    latticeShapeEquiv τ x = latticeShapeLinearMap τ x := by rfl

@[simp]
theorem latticeShapeEquiv_symm_zero (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    (latticeShapeEquiv τ).symm x 0 =
      (Real.sqrt τ.im)⁻¹ * τ.im * x 0 - (Real.sqrt τ.im)⁻¹ * τ.re * x 1 := by
  change (latticeShapeMatrixInv τ *ᵥ fun k ↦ x k) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp]
theorem latticeShapeEquiv_symm_one (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    (latticeShapeEquiv τ).symm x 1 = (Real.sqrt τ.im)⁻¹ * x 1 := by
  change (latticeShapeMatrixInv τ *ᵥ fun k ↦ x k) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The lattice shape equivalence preserves Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_latticeShapeEquiv (τ : UpperHalfPlane) :
    MeasureTheory.MeasurePreserving (latticeShapeEquiv τ)
      MeasureTheory.volume MeasureTheory.volume := by
  refine ⟨(latticeShapeEquiv τ).continuous.measurable, ?_⟩
  ext s hs
  rw [MeasureTheory.Measure.map_apply (latticeShapeEquiv τ).continuous.measurable hs]
  have hpre := MeasureTheory.Measure.addHaar_preimage_linearEquiv
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))))
    (latticeShapeEquiv τ).toLinearEquiv s
  have hdet_inv : (latticeShapeMatrixInv τ).det = 1 := by
    have hmul := congrArg Matrix.det (latticeShapeMatrix_mul_inv τ)
    rwa [Matrix.det_mul, det_latticeShapeMatrix, one_mul, Matrix.det_one] at hmul
  have hdet : LinearMap.det ((latticeShapeEquiv τ).toLinearEquiv.symm :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv
    have hconj : ((latticeShapeEquiv τ).toLinearEquiv.symm :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        e.toLinearMap.comp ((Matrix.toLin' (latticeShapeMatrixInv τ)).comp e.symm.toLinearMap) := by
      ext x i; rfl
    rw [hconj, LinearMap.det_conj, LinearMap.det_toLin', hdet_inv]
  change MeasureTheory.volume ((latticeShapeEquiv τ).toLinearEquiv ⁻¹' s) = _
  rw [hpre, hdet, abs_one, ENNReal.ofReal_one, one_mul]

/-- Pullback of a function along the lattice shape equivalence: `M_τ f (x) = f (m_τ x)`. -/
def latticeShapePullback {E : Type*} (τ : UpperHalfPlane)
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  f (latticeShapeEquiv τ x)

theorem latticeShapePullback_def {E : Type*} (τ : UpperHalfPlane) :
    (latticeShapePullback (E := E) τ) = fun f x ↦ f (latticeShapeEquiv τ x) := by rfl

@[simp]
theorem latticeShapePullback_apply {E : Type*} (τ : UpperHalfPlane)
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) :
    latticeShapePullback τ f x = f (latticeShapeEquiv τ x) := by rfl

private theorem partialDeriv_comp_cle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (e x)) (j : Fin 2) :
    partialDeriv j (fun y ↦ f (e y)) x = fderiv ℝ f (e x) (e (EuclideanSpace.single j 1)) := by
  have hcomp : HasFDerivAt (fun y ↦ f (e y)) ((fderiv ℝ f (e x)).comp e.toContinuousLinearMap) x :=
    hf.hasFDerivAt.comp x e.hasFDerivAt
  simp only [partialDeriv_apply, hcomp.fderiv]; rfl

/-- First coordinate partial derivative of a lattice-shape pullback. -/
theorem partialDeriv_zero_latticeShapePullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : UpperHalfPlane) {f : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (latticeShapeEquiv τ x)) :
    partialDeriv 0 (latticeShapePullback τ f) x =
      (Real.sqrt τ.im)⁻¹ • partialDeriv 0 f (latticeShapeEquiv τ x) := by
  have hv : latticeShapeEquiv τ (EuclideanSpace.single 0 1) =
      (Real.sqrt τ.im)⁻¹ • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [latticeShapePullback_def, partialDeriv_comp_cle (latticeShapeEquiv τ) hf 0, hv, map_smul,
    partialDeriv_apply]

/-- Second coordinate partial derivative of a lattice-shape pullback. -/
theorem partialDeriv_one_latticeShapePullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : UpperHalfPlane) {f : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (latticeShapeEquiv τ x)) :
    partialDeriv 1 (latticeShapePullback τ f) x =
      ((Real.sqrt τ.im)⁻¹ * τ.re) • partialDeriv 0 f (latticeShapeEquiv τ x) +
        Real.sqrt τ.im • partialDeriv 1 f (latticeShapeEquiv τ x) := by
  have hv : latticeShapeEquiv τ (EuclideanSpace.single 1 1) =
      ((Real.sqrt τ.im)⁻¹ * τ.re) • EuclideanSpace.single 0 1 +
        Real.sqrt τ.im • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single, inv_sqrt_im_mul_im]
  rw [latticeShapePullback_def, partialDeriv_comp_cle (latticeShapeEquiv τ) hf 1, hv, map_add,
    map_smul, map_smul, partialDeriv_apply, partialDeriv_apply]

/-- Conjugated first partial derivative under `latticeShapePullback τ`:
`M_τ (∂_0 (M_τ⁻¹ f)) x = √(Im τ) • ∂_0 f x`. -/
theorem partialDeriv_zero_latticeShapePullback_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (τ : UpperHalfPlane) {f : EuclideanSpace ℝ (Fin 2) → E}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    latticeShapePullback τ (partialDeriv 0 (fun y ↦ f ((latticeShapeEquiv τ).symm y))) x =
      Real.sqrt τ.im • partialDeriv 0 f x := by
  have hsymm := (latticeShapeEquiv τ).symm_apply_apply x
  have hv : (latticeShapeEquiv τ).symm (EuclideanSpace.single 0 1) =
      Real.sqrt τ.im • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single, inv_sqrt_im_mul_im]
  rw [latticeShapePullback_apply, partialDeriv_comp_cle (latticeShapeEquiv τ).symm (by rwa [hsymm]),
    hsymm, hv, map_smul, partialDeriv_apply]

/-- Conjugated second partial derivative under `latticeShapePullback τ`:
`M_τ (∂_1 (M_τ⁻¹ f)) x = (-(√(Im τ))⁻¹ * Re τ) • ∂_0 f x + (√(Im τ))⁻¹ • ∂_1 f x`. -/
theorem partialDeriv_one_latticeShapePullback_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (τ : UpperHalfPlane) {f : EuclideanSpace ℝ (Fin 2) → E}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    latticeShapePullback τ (partialDeriv 1 (fun y ↦ f ((latticeShapeEquiv τ).symm y))) x =
      (-((Real.sqrt τ.im)⁻¹ * τ.re)) • partialDeriv 0 f x +
        (Real.sqrt τ.im)⁻¹ • partialDeriv 1 f x := by
  have hsymm := (latticeShapeEquiv τ).symm_apply_apply x
  have hv : (latticeShapeEquiv τ).symm (EuclideanSpace.single 1 1) =
      (-((Real.sqrt τ.im)⁻¹ * τ.re)) • EuclideanSpace.single 0 1 +
        (Real.sqrt τ.im)⁻¹ • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [latticeShapePullback_apply, partialDeriv_comp_cle (latticeShapeEquiv τ).symm (by rwa [hsymm]),
    hsymm, hv, map_add, map_smul, map_smul, partialDeriv_apply, partialDeriv_apply]

/-- Planar lattice basis `(b₀, b₁)` with `b₀ = (r, 0)` and `b₁ = (r Re τ, r Im τ)`. -/
def latticeBasis (r : ℝ) (τ : UpperHalfPlane) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r * τ.re, r * τ.im]

theorem latticeBasis_def (r : ℝ) (τ : UpperHalfPlane) :
    latticeBasis r τ = fun j : Fin 2 ↦
      match j with
      | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r, 0]
      | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r * τ.re, r * τ.im] := by
  ext j i; fin_cases j <;> rfl

@[simp]
theorem latticeBasis_zero_coord (r : ℝ) (τ : UpperHalfPlane) (i : Fin 2) :
    latticeBasis r τ 0 i = (![r, 0] : Fin 2 → ℝ) i := by rfl

@[simp]
theorem latticeBasis_one_coord (r : ℝ) (τ : UpperHalfPlane) (i : Fin 2) :
    latticeBasis r τ 1 i = (![r * τ.re, r * τ.im] : Fin 2 → ℝ) i := by rfl

/-- Oriented covolume of `latticeBasis r τ` equals `r² Im τ`. -/
theorem cross2D_latticeBasis (r : ℝ) (τ : UpperHalfPlane) :
    cross2D (fun i ↦ latticeBasis r τ 0 i) (fun i ↦ latticeBasis r τ 1 i) = r ^ 2 * τ.im := by
  simp only [cross2D_apply, latticeBasis_zero_coord, latticeBasis_one_coord,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Lattice basis rescaled to oriented covolume `2π`. -/
abbrev rescaledLatticeBasis (τ : UpperHalfPlane) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  latticeBasis (Real.sqrt (2 * Real.pi / τ.im)) τ

/-- The rescaled lattice basis has oriented covolume `2π`. -/
theorem cross2D_rescaledLatticeBasis (τ : UpperHalfPlane) :
    cross2D (fun i ↦ rescaledLatticeBasis τ 0 i) (fun i ↦ rescaledLatticeBasis τ 1 i) =
      2 * Real.pi := by
  rw [cross2D_latticeBasis, Real.sq_sqrt (div_nonneg (by positivity) τ.im_pos.le),
    div_mul_cancel₀ _ τ.im_ne_zero]

/-- Additive lattice subgroup generated by `b : Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
def planarLattice (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
  AddSubgroup.closure (Set.range b)

theorem planarLattice_def (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    planarLattice b = AddSubgroup.closure (Set.range b) := by rfl

/-- Each generator lies in `planarLattice b`. -/
theorem mem_planarLattice_basis (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    b i ∈ planarLattice b :=
  AddSubgroup.subset_closure ⟨i, rfl⟩

/-- Every integer linear combination of `b 0` and `b 1` lies in `planarLattice b`. -/
theorem zsmul_add_zsmul_mem_planarLattice (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) (m₀ m₁ : ℤ) :
    m₀ • b 0 + m₁ • b 1 ∈ planarLattice b :=
  add_mem (zsmul_mem (mem_planarLattice_basis b 0) m₀) (zsmul_mem (mem_planarLattice_basis b 1) m₁)

/-- Membership in `planarLattice b` characterizes integer combinations of `b 0` and `b 1`. -/
theorem mem_planarLattice_iff (b : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ planarLattice b ↔ ∃ m₀ m₁ : ℤ, x = m₀ • b 0 + m₁ • b 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨m₀, m₁, hx⟩ ↦ hx ▸ zsmul_add_zsmul_mem_planarLattice b m₀ m₁⟩
  let S : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {y | ∃ m₀ m₁ : ℤ, y = m₀ • b 0 + m₁ • b 1}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun ⟨m₀, m₁, hm⟩ ⟨p₀, p₁, hp⟩ ↦
        ⟨m₀ + p₀, m₁ + p₁, by rw [hm, hp, add_zsmul, add_zsmul]; abel⟩
      neg_mem' := fun ⟨m₀, m₁, hm⟩ ↦ ⟨-m₀, -m₁, by rw [hm, neg_zsmul, neg_zsmul]; abel⟩ }
  have hsub : planarLattice b ≤ S := by
    rw [planarLattice_def, AddSubgroup.closure_le]
    rintro y ⟨i, rfl⟩; fin_cases i
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  exact hsub hx

/-- Half-open fundamental parallelogram spanned by `b 0` and `b 1`. -/
def fundamentalParallelogram (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : Fin 2 → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧ x = t 0 • b 0 + t 1 • b 1}

theorem fundamentalParallelogram_def (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    fundamentalParallelogram b =
      {x | ∃ t : Fin 2 → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧ x = t 0 • b 0 + t 1 • b 1} := by rfl

theorem mem_fundamentalParallelogram_iff (b : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fundamentalParallelogram b ↔
      ∃ t : Fin 2 → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧ x = t 0 • b 0 + t 1 • b 1 := by rfl

/-- Hexagonal (triangular) lattice shape parameter `τ_hex = 1/2 + i √3 / 2`. -/
def hexagonalShape : UpperHalfPlane :=
  ⟨((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I, by simp⟩

@[simp]
theorem hexagonalShape_re : hexagonalShape.re = 1 / 2 := by
  change (((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).re = 1 / 2; simp

@[simp]
theorem hexagonalShape_im : hexagonalShape.im = Real.sqrt 3 / 2 := by
  change (((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).im = Real.sqrt 3 / 2; simp

/-- The hexagonal lattice shape parameter equals `exp(i π / 3)`. -/
theorem coe_hexagonalShape_eq_exp :
    (hexagonalShape : ℂ) = Complex.exp (Complex.I * Real.pi / 3) := by
  have harg : Complex.I * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  rfl

/-- The hexagonal lattice shape parameter belongs to `ModularGroup.fd`. -/
theorem hexagonalShape_mem_fd : hexagonalShape ∈ ModularGroup.fd := by
  refine ⟨?_, by rw [hexagonalShape_re]; norm_num⟩
  rw [Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexagonalShape_re, hexagonalShape_im]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Square lattice shape parameter `τ_sq = i`. -/
abbrev squareShape : UpperHalfPlane := UpperHalfPlane.I

/-- The square lattice shape parameter belongs to `ModularGroup.fd`. -/
theorem squareShape_mem_fd : squareShape ∈ ModularGroup.fd := ModularGroup.I_mem_fd

/-! ### Section 2: Magnetic Automorphy Cocycles, Chern Number, and Flux Quantization -/

/-- Cocycle condition (modulo `2π ℤ`) for a real automorphy exponent `γ : L → ℝ² → ℝ`. -/
abbrev IsAutomorphyExponent (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (γ : L → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ s t : L, ∀ x : EuclideanSpace ℝ (Fin 2),
    ∃ k : ℤ,
      γ (s + t) x - γ s (x + (t : EuclideanSpace ℝ (Fin 2))) - γ t x = 2 * Real.pi * (k : ℝ)

/-- Topological Chern-number ratio associated with an automorphy exponent `γ` and `j₁, j₂ ∈ L`. -/
def cocycleChern {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    (γ : L → EuclideanSpace ℝ (Fin 2) → ℝ) (j₁ j₂ : L) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (γ j₂ (x + (j₁ : EuclideanSpace ℝ (Fin 2))) + γ j₁ x -
    γ j₁ (x + (j₂ : EuclideanSpace ℝ (Fin 2))) - γ j₂ x) / (2 * Real.pi)

theorem cocycleChern_def {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    (γ : L → EuclideanSpace ℝ (Fin 2) → ℝ) (j₁ j₂ : L) :
    cocycleChern γ j₁ j₂ =
      fun x ↦
        (γ j₂ (x + (j₁ : EuclideanSpace ℝ (Fin 2))) + γ j₁ x -
          γ j₁ (x + (j₂ : EuclideanSpace ℝ (Fin 2))) - γ j₂ x) / (2 * Real.pi) := by rfl

@[simp]
theorem cocycleChern_apply {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    (γ : L → EuclideanSpace ℝ (Fin 2) → ℝ) (j₁ j₂ : L) (x : EuclideanSpace ℝ (Fin 2)) :
    cocycleChern γ j₁ j₂ x =
      (γ j₂ (x + (j₁ : EuclideanSpace ℝ (Fin 2))) + γ j₁ x -
        γ j₁ (x + (j₂ : EuclideanSpace ℝ (Fin 2))) - γ j₂ x) / (2 * Real.pi) := by rfl

/-- Every automorphy exponent has an integer Chern number at every point `x`. -/
theorem cocycleChern_mem_int {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {γ : L → EuclideanSpace ℝ (Fin 2) → ℝ} (hγ : IsAutomorphyExponent L γ)
    (j₁ j₂ : L) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ n : ℤ, cocycleChern γ j₁ j₂ x = (n : ℝ) := by
  obtain ⟨k₁, hk₁⟩ := hγ j₂ j₁ x
  obtain ⟨k₂, hk₂⟩ := hγ j₁ j₂ x
  rw [add_comm j₂ j₁] at hk₁
  refine ⟨k₂ - k₁, ?_⟩
  simp only [cocycleChern_apply]
  have hnum : γ j₂ (x + (j₁ : EuclideanSpace ℝ (Fin 2))) + γ j₁ x -
      γ j₁ (x + (j₂ : EuclideanSpace ℝ (Fin 2))) - γ j₂ x = 2 * Real.pi * ((k₂ - k₁ : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hnum, mul_div_cancel_left₀ _ (by positivity)]

/-- Phase-offset compatibility condition for a magnetic automorphy cocycle at field strength `β`. -/
abbrev IsMagneticPhaseOffset (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) (β : ℝ)
    (c : L → ℝ) : Prop :=
  ∀ s t : L, ∃ k : ℤ,
    c (s + t) - c s - c t -
      (β / 2) * cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i)
        (fun i ↦ (t : EuclideanSpace ℝ (Fin 2)) i) = 2 * Real.pi * (k : ℝ)

/-- Symmetric-gauge magnetic automorphy exponent `γ_s(x) = (β / 2) (s × x) + c(s)`. -/
def magneticCocycle {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))} (β : ℝ) (c : L → ℝ)
    (s : L) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (β / 2) * cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i) (fun i ↦ x i) + c s

theorem magneticCocycle_def {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))} (β : ℝ) (c : L → ℝ) :
    magneticCocycle (L := L) β c = fun (s : L) (x : EuclideanSpace ℝ (Fin 2)) ↦
      (β / 2) * cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i) (fun i ↦ x i) + c s := by rfl

@[simp]
theorem magneticCocycle_apply {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))} (β : ℝ) (c : L → ℝ)
    (s : L) (x : EuclideanSpace ℝ (Fin 2)) :
    magneticCocycle β c s x =
      (β / 2) * cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i) (fun i ↦ x i) + c s := by rfl

/-- `magneticCocycle β c` is an automorphy exponent iff `c` is a magnetic phase offset. -/
theorem isAutomorphyExponent_magneticCocycle_iff {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    (β : ℝ) (c : L → ℝ) :
    IsAutomorphyExponent L (magneticCocycle β c) ↔ IsMagneticPhaseOffset L β c := by
  have halg : ∀ (s t : L) (x : EuclideanSpace ℝ (Fin 2)),
      magneticCocycle β c (s + t) x -
          magneticCocycle β c s (x + (t : EuclideanSpace ℝ (Fin 2))) -
          magneticCocycle β c t x =
        c (s + t) - c s - c t -
          (β / 2) * cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i)
            (fun i ↦ (t : EuclideanSpace ℝ (Fin 2)) i) := fun s t x ↦ by
    simp only [magneticCocycle_apply, cross2D_apply, AddSubgroup.coe_add, PiLp.add_apply]; ring
  exact ⟨fun h s t ↦ by simpa only [halg s t 0] using h s t 0,
    fun h s t x ↦ by simpa only [halg s t x] using h s t⟩

/-- The Chern number of `magneticCocycle β c` equals `-(β (j₁ × j₂)) / (2π)`. -/
theorem cocycleChern_magneticCocycle {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))} (β : ℝ)
    (c : L → ℝ) (j₁ j₂ : L) (x : EuclideanSpace ℝ (Fin 2)) :
    cocycleChern (magneticCocycle β c) j₁ j₂ x =
      -(β * cross2D (fun i ↦ (j₁ : EuclideanSpace ℝ (Fin 2)) i)
        (fun i ↦ (j₂ : EuclideanSpace ℝ (Fin 2)) i)) / (2 * Real.pi) := by
  simp only [cocycleChern_apply, magneticCocycle_apply, cross2D_apply, PiLp.add_apply]; ring

/-- Canonical magnetic phase offset `c(m₀ b₀ + m₁ b₁) = (β / 2) m₀ m₁ (b₀ × b₁)` expressed
explicitly via cross products with the basis vectors. -/
def canonicalMagneticPhaseOffset (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (s : planarLattice b) : ℝ :=
  (β / (2 * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i))) *
    cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i) (fun i ↦ b 1 i) *
    cross2D (fun i ↦ b 0 i) (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i)

theorem canonicalMagneticPhaseOffset_def (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    canonicalMagneticPhaseOffset b β = fun (s : planarLattice b) ↦
      (β / (2 * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i))) *
        cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i) (fun i ↦ b 1 i) *
        cross2D (fun i ↦ b 0 i) (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i) := by rfl

/-- Evaluation of `canonicalMagneticPhaseOffset` on `m₀ • b 0 + m₁ • b 1`. -/
theorem canonicalMagneticPhaseOffset_zsmul_add_zsmul {b : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) ≠ 0) (β : ℝ) (m₀ m₁ : ℤ) :
    canonicalMagneticPhaseOffset b β
        ⟨m₀ • b 0 + m₁ • b 1, zsmul_add_zsmul_mem_planarLattice b m₀ m₁⟩ =
      (β / 2) * (m₀ : ℝ) * (m₁ : ℝ) * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) := by
  have h1 : cross2D (fun i ↦ (m₀ • b 0 + m₁ • b 1) i) (fun i ↦ b 1 i) =
      (m₀ : ℝ) * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) := by
    simp only [← Int.cast_smul_eq_zsmul ℝ, cross2D_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have h2 : cross2D (fun i ↦ b 0 i) (fun i ↦ (m₀ • b 0 + m₁ • b 1) i) =
      (m₁ : ℝ) * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) := by
    simp only [← Int.cast_smul_eq_zsmul ℝ, cross2D_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  rw [canonicalMagneticPhaseOffset_def]; dsimp only; rw [h1, h2]; field_simp [hdet]

/-- Under integer flux quantization `β (b₀ × b₁) = 2π n`, `canonicalMagneticPhaseOffset b β` is a
magnetic phase offset on `planarLattice b`. -/
theorem isMagneticPhaseOffset_canonicalMagneticPhaseOffset {b : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) ≠ 0) {β : ℝ} {n : ℤ}
    (hflux : β * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) = 2 * Real.pi * (n : ℝ)) :
    IsMagneticPhaseOffset (planarLattice b) β (canonicalMagneticPhaseOffset b β) := by
  intro s t
  obtain ⟨m₀, m₁, hm⟩ := (mem_planarLattice_iff b s).mp s.2
  obtain ⟨p₀, p₁, hp⟩ := (mem_planarLattice_iff b t).mp t.2
  have hs : s = ⟨m₀ • b 0 + m₁ • b 1, zsmul_add_zsmul_mem_planarLattice b m₀ m₁⟩ := Subtype.ext hm
  have ht : t = ⟨p₀ • b 0 + p₁ • b 1, zsmul_add_zsmul_mem_planarLattice b p₀ p₁⟩ := Subtype.ext hp
  have hst : s + t = ⟨(m₀ + p₀) • b 0 + (m₁ + p₁) • b 1,
      zsmul_add_zsmul_mem_planarLattice b (m₀ + p₀) (m₁ + p₁)⟩ :=
    Subtype.ext (by simp only [AddSubgroup.coe_add, hm, hp, add_zsmul]; abel)
  have hcross : cross2D (fun i ↦ (s : EuclideanSpace ℝ (Fin 2)) i)
      (fun i ↦ (t : EuclideanSpace ℝ (Fin 2)) i) =
      ((m₀ : ℝ) * (p₁ : ℝ) - (m₁ : ℝ) * (p₀ : ℝ)) * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) := by
    simp only [hm, hp, ← Int.cast_smul_eq_zsmul ℝ, cross2D_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  refine ⟨n * m₁ * p₀, ?_⟩
  rw [hst, hs, ht, canonicalMagneticPhaseOffset_zsmul_add_zsmul hdet,
    canonicalMagneticPhaseOffset_zsmul_add_zsmul hdet,
    canonicalMagneticPhaseOffset_zsmul_add_zsmul hdet, ← hs, ← ht, hcross]
  push_cast; linear_combination (m₁ : ℝ) * (p₀ : ℝ) * hflux

/-- Existence of a magnetic phase offset on `planarLattice b` under integer flux quantization. -/
theorem exists_magneticPhaseOffset_of_flux_quant {b : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) ≠ 0) {β : ℝ} {n : ℤ}
    (hflux : β * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) = 2 * Real.pi * (n : ℝ)) :
    ∃ c : planarLattice b → ℝ, IsMagneticPhaseOffset (planarLattice b) β c :=
  ⟨canonicalMagneticPhaseOffset b β,
    isMagneticPhaseOffset_canonicalMagneticPhaseOffset hdet hflux⟩

/-! ### Section 3: Magnetic Lattice Equivariance and Lowest Landau Level Theta Functions -/

/-- Periodicity of a function under translations by a lattice `L`. -/
abbrev IsLatticePeriodic {E : Type*} (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → E) : Prop :=
  ∀ s : L, ∀ x : EuclideanSpace ℝ (Fin 2), f (x + (s : EuclideanSpace ℝ (Fin 2))) = f x

/-- Magnetic equivariance of a `ℂ`-vector-space-valued function with automorphy exponent `γ`. -/
abbrev IsMagneticEquivariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (γ : L → EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2) → E) : Prop :=
  ∀ s : L, ∀ x : EuclideanSpace ℝ (Fin 2),
    f (x + (s : EuclideanSpace ℝ (Fin 2))) = Complex.exp (Complex.I * (γ s x : ℂ)) • f x

/-- The pointwise norm of a magnetically equivariant function is lattice-periodic. -/
theorem isLatticePeriodic_norm_of_isMagneticEquivariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {γ : L → EuclideanSpace ℝ (Fin 2) → ℝ} {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IsMagneticEquivariant L γ f) :
    IsLatticePeriodic L (fun x ↦ ‖f x‖) := fun s x ↦ by
  simp only [hf s x, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Magnetic-translation equivariance of a real vector potential `A` at constant field `b`. -/
abbrev IsLandauPotentialEquivariant (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) (b : ℝ)
    (A : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) : Prop :=
  ∀ s : L, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
    A (x + (s : EuclideanSpace ℝ (Fin 2))) i =
      A x i + (b / 2) * symplecticJVec (fun k ↦ (s : EuclideanSpace ℝ (Fin 2)) k) i

/-- The symmetric-gauge Landau potential satisfies `IsLandauPotentialEquivariant`. -/
theorem landauPotential_isLandauPotentialEquivariant
    (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) (b : ℝ) :
    IsLandauPotentialEquivariant L b (landauPotential b) := fun s x i ↦ by
  fin_cases i <;> simp <;> ring

private def magneticCocycleLinearPart {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    (b : ℝ) (s : L) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (b / 2) • ((s : EuclideanSpace ℝ (Fin 2)) 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
    (s : EuclideanSpace ℝ (Fin 2)) 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

private theorem hasFDerivAt_magneticCocycle {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    (b : ℝ) (c : L → ℝ) (s : L) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (magneticCocycle b c s) (magneticCocycleLinearPart b s) x := by
  have heq : magneticCocycle b c s = fun y ↦ magneticCocycleLinearPart b s y + c s := by
    ext y; simp only [magneticCocycle_apply, cross2D_apply, magneticCocycleLinearPart,
      smul_apply, sub_apply, smul_eq_mul]; rfl
  rw [heq]
  exact (magneticCocycleLinearPart b s).hasFDerivAt.add_const (c s)

/-- Magnetic-translation covariance of `magDeriv`: if `A` is Landau-potential equivariant and `f`
is magnetically equivariant for `magneticCocycle b c`, then `magDeriv A j f` transforms with the
same magnetic phase factor. -/
theorem magDeriv_magnetic_covariant {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))} {b : ℝ}
    {c : L → ℝ} {A : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)} {s : L}
    (hA : IsLandauPotentialEquivariant L b A)
    (hf : IsMagneticEquivariant L (magneticCocycle b c) f)
    (hdiff : DifferentiableAt ℝ f (x + (s : EuclideanSpace ℝ (Fin 2)))) (j : Fin 2) :
    magDeriv A j f (x + (s : EuclideanSpace ℝ (Fin 2))) =
      Complex.exp (Complex.I * (magneticCocycle b c s x : ℂ)) * magDeriv A j f x := by
  have hγ_has := hasFDerivAt_magneticCocycle b c s x
  have hγ : DifferentiableAt ℝ (magneticCocycle b c s) x := hγ_has.differentiableAt
  have hshift_diff : DifferentiableAt ℝ (fun y ↦ f (y + (s : EuclideanSpace ℝ (Fin 2)))) x :=
    hdiff.comp x ((differentiableAt_id).add (differentiableAt_const _))
  have hfx : DifferentiableAt ℝ f x := by
    have hinv : f = fun y ↦
        Complex.exp (-(Complex.I * (magneticCocycle b c s y : ℂ))) *
          f (y + (s : EuclideanSpace ℝ (Fin 2))) := by
      ext y
      have hy := hf s y; simp only [smul_eq_mul] at hy
      rw [hy, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hγC : DifferentiableAt ℝ (fun y ↦ (magneticCocycle b c s y : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hγ
    have hexp : DifferentiableAt ℝ
        (fun y ↦ Complex.exp (-(Complex.I * (magneticCocycle b c s y : ℂ)))) x :=
      ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).differentiableAt.comp x
        ((differentiableAt_const Complex.I).mul hγC).neg
    rw [hinv]; exact hexp.mul hshift_diff
  have hgrad : grad2D (magneticCocycle b c s) x j =
      (b / 2) * symplecticJVec (fun k ↦ (s : EuclideanSpace ℝ (Fin 2)) k) j := by
    simp only [grad2D_apply, partialDeriv_apply, hγ_has.fderiv, magneticCocycleLinearPart,
      smul_apply, sub_apply, smul_eq_mul]
    fin_cases j <;> simp [EuclideanSpace.proj, EuclideanSpace.single]
  have hshift_eq : (fun y ↦ f (y + (s : EuclideanSpace ℝ (Fin 2)))) =
      fun y ↦ Complex.exp (Complex.I * (magneticCocycle b c s y : ℂ)) * f y :=
    funext fun y ↦ by simpa only [smul_eq_mul] using hf s y
  have hAeq : A (x + (s : EuclideanSpace ℝ (Fin 2))) j =
      (A x + grad2D (magneticCocycle b c s) x) j := by
    simp only [Pi.add_apply, hgrad]; exact hA s x j
  rw [← magDeriv_gauge_covariant A hγ hfx j]
  simp only [magDeriv_apply, ← hAeq]
  have htr : partialDeriv j (fun y ↦ f (y + (s : EuclideanSpace ℝ (Fin 2)))) x =
      partialDeriv j f (x + (s : EuclideanSpace ℝ (Fin 2))) := by
    simp only [partialDeriv_apply, fderiv_comp_add_right]
  rw [← htr, hshift_eq]
  simpa only [smul_eq_mul] using congrArg (fun z ↦ partialDeriv j _ x - _ * z) (hf s x)

/-- Magnetic-translation covariance of `magDbar`. -/
theorem magDbar_magnetic_covariant {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))} {b : ℝ}
    {c : L → ℝ} {A : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)} {s : L}
    (hA : IsLandauPotentialEquivariant L b A)
    (hf : IsMagneticEquivariant L (magneticCocycle b c) f)
    (hdiff : DifferentiableAt ℝ f (x + (s : EuclideanSpace ℝ (Fin 2)))) :
    magDbar A f (x + (s : EuclideanSpace ℝ (Fin 2))) =
      Complex.exp (Complex.I * (magneticCocycle b c s x : ℂ)) * magDbar A f x := by
  simp only [magDbar_apply, magDeriv_magnetic_covariant hA hf hdiff]; ring

/-- Lowest Landau level Gaussian factor `exp((n / 2) (i x₀ x₁ - x₁²))` for field strength `n`. -/
def lowestLandauGaussian (n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (((n : ℂ) / 2) * (Complex.I * (x 0 : ℂ) * (x 1 : ℂ) - (x 1 : ℂ) ^ 2))

theorem lowestLandauGaussian_def (n : ℝ) :
    lowestLandauGaussian n = fun x ↦
      Complex.exp (((n : ℂ) / 2) * (Complex.I * (x 0 : ℂ) * (x 1 : ℂ) - (x 1 : ℂ) ^ 2)) := by rfl

@[simp]
theorem lowestLandauGaussian_apply (n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lowestLandauGaussian n x =
      Complex.exp (((n : ℂ) / 2) * (Complex.I * (x 0 : ℂ) * (x 1 : ℂ) - (x 1 : ℂ) ^ 2)) := by rfl

/-- The lowest Landau level Gaussian factor is even: `G_n(-x) = G_n(x)`. -/
theorem lowestLandauGaussian_neg (n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lowestLandauGaussian n (-x) = lowestLandauGaussian n x := by
  simp only [lowestLandauGaussian_apply, PiLp.neg_apply, Complex.ofReal_neg]; congr 1; ring

/-- Intertwining identity for `magDbar (landauPotential n)` with `lowestLandauGaussian n`:
`∂̄_{a^n}(G_n · θ)(x) = G_n(x) (∂₀ θ(x) + i ∂₁ θ(x))`. -/
theorem magDbar_lowestLandauGaussian_mul (n : ℝ) {θ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hθ : DifferentiableAt ℝ θ x) :
    magDbar (landauPotential n) (fun y ↦ lowestLandauGaussian n y * θ y) x =
      lowestLandauGaussian n x * (partialDeriv 0 θ x + Complex.I * partialDeriv 1 θ x) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun y ↦ ((n : ℂ) / 2) * (Complex.I * p₀ y * p₁ y - p₁ y * p₁ y)
  let Lφ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    ((n : ℂ) / 2) • ((Complex.I * p₁ x) • p₀ + (Complex.I * p₀ x - 2 * p₁ x) • p₁)
  have hφ_has : HasFDerivAt φ Lφ x := by
    have hmul : HasFDerivAt (fun y ↦ Complex.I * p₀ y * p₁ y)
        ((Complex.I * p₀ x) • p₁ + p₁ x • (Complex.I • p₀)) x :=
      (p₀.hasFDerivAt.const_mul Complex.I).mul p₁.hasFDerivAt
    have hsq : HasFDerivAt (fun y ↦ p₁ y * p₁ y) (p₁ x • p₁ + p₁ x • p₁) x :=
      p₁.hasFDerivAt.mul p₁.hasFDerivAt
    have hsub := (hmul.sub hsq).const_mul ((n : ℂ) / 2)
    have hLeq : ((n : ℂ) / 2) • (((Complex.I * p₀ x) • p₁ + p₁ x • (Complex.I • p₀)) -
        (p₁ x • p₁ + p₁ x • p₁)) = Lφ := by ext v; simp [Lφ, p₀, p₁]; ring
    rwa [hLeq] at hsub
  have hexp_has : HasFDerivAt (lowestLandauGaussian n) (lowestLandauGaussian n x • Lφ) x := by
    have hG : lowestLandauGaussian n = fun y ↦ Complex.exp (φ y) := by
      ext y; simp [lowestLandauGaussian_apply, φ, p₀, p₁, sq]
    have h1 := ((Complex.hasDerivAt_exp (φ x)).hasFDerivAt.restrictScalars ℝ).comp x hφ_has
    have hLeq : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (φ x))).restrictScalars
        ℝ).comp Lφ = lowestLandauGaussian n x • Lφ := by
      ext v; simp [lowestLandauGaussian_apply, φ, p₀, p₁, sq, mul_comm]
    rw [hLeq] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun hG y)
  have hpd_G : ∀ j : Fin 2, partialDeriv j (lowestLandauGaussian n) x =
      lowestLandauGaussian n x * (if j = 0 then ((n : ℂ) / 2) * (Complex.I * (x 1 : ℂ))
        else ((n : ℂ) / 2) * (Complex.I * (x 0 : ℂ) - 2 * (x 1 : ℂ))) := fun j ↦ by
    simp only [partialDeriv_apply, hexp_has.fderiv, Lφ, smul_apply, add_apply, smul_eq_mul]
    fin_cases j <;> simp [p₀, p₁, EuclideanSpace.proj, EuclideanSpace.single]
  simp only [magDbar_apply, magDeriv_apply, landauPotential_zero, landauPotential_one]
  rw [partialDeriv_mul hexp_has.differentiableAt hθ 0,
    partialDeriv_mul hexp_has.differentiableAt hθ 1, hpd_G 0, hpd_G 1]
  simp only [ite_true, one_ne_zero, ite_false]; push_cast; ring

/-- Lowest Landau level Jacobi theta function on `EuclideanSpace ℝ (Fin 2)`. -/
def lowestLandauTheta (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  lowestLandauGaussian 1 x *
    jacobiTheta₂ (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (Real.sqrt (2 * Real.pi / τ.im) : ℂ)) τ

theorem lowestLandauTheta_def (τ : UpperHalfPlane) :
    lowestLandauTheta τ = fun x ↦ lowestLandauGaussian 1 x *
      jacobiTheta₂ (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (Real.sqrt (2 * Real.pi / τ.im) : ℂ))
        τ := by rfl

@[simp]
theorem lowestLandauTheta_apply (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    lowestLandauTheta τ x = lowestLandauGaussian 1 x *
      jacobiTheta₂ (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (Real.sqrt (2 * Real.pi / τ.im) : ℂ))
        τ := by rfl

/-- The lowest Landau level theta function is even: `θ_τ(-x) = θ_τ(x)`. -/
theorem lowestLandauTheta_neg (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    lowestLandauTheta τ (-x) = lowestLandauTheta τ x := by
  simp only [lowestLandauTheta_apply, lowestLandauGaussian_neg, PiLp.neg_apply, Complex.ofReal_neg]
  have hneg :
      (-(x 0 : ℂ) + Complex.I * -(x 1 : ℂ)) / (Real.sqrt (2 * Real.pi / τ.im) : ℂ) =
        -(((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (Real.sqrt (2 * Real.pi / τ.im) : ℂ)) := by ring
  rw [hneg, jacobiTheta₂_neg_left]

/-- The lowest Landau level theta function lies in the kernel of `magDbar (landauPotential 1)`. -/
theorem magDbar_lowestLandauTheta (τ : UpperHalfPlane) (x : EuclideanSpace ℝ (Fin 2)) :
    magDbar (landauPotential 1) (lowestLandauTheta τ) x = 0 := by
  let r : ℂ := (Real.sqrt (2 * Real.pi / τ.im) : ℂ)
  let zCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    r⁻¹ • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
  have hz_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      zCLM y = ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / r := fun y ↦ by
    change r⁻¹ * ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) = _; ring
  have hθ_has : HasFDerivAt (fun y ↦ jacobiTheta₂ (zCLM y) τ)
      (((ContinuousLinearMap.toSpanSingleton ℂ (jacobiTheta₂' (zCLM x) τ)).restrictScalars
        ℝ).comp zCLM) x :=
    ((hasDerivAt_jacobiTheta₂_fst (zCLM x) τ.im_pos).hasFDerivAt.restrictScalars ℝ).comp x
      zCLM.hasFDerivAt
  have hθ_eq : lowestLandauTheta τ =
      fun y ↦ lowestLandauGaussian 1 y * jacobiTheta₂ (zCLM y) τ := by
    ext y; simp only [lowestLandauTheta_apply, hz_eq]; rfl
  rw [hθ_eq, magDbar_lowestLandauGaussian_mul 1 hθ_has.differentiableAt]
  have hpd0 : partialDeriv 0 (fun y ↦ jacobiTheta₂ (zCLM y) τ) x =
      r⁻¹ * jacobiTheta₂' (zCLM x) τ := by
    rw [partialDeriv_apply, hθ_has.fderiv]
    change zCLM (EuclideanSpace.single 0 1) * jacobiTheta₂' (zCLM x) τ = _
    rw [hz_eq]; simp [EuclideanSpace.single]
  have hpd1 : partialDeriv 1 (fun y ↦ jacobiTheta₂ (zCLM y) τ) x =
      (Complex.I * r⁻¹) * jacobiTheta₂' (zCLM x) τ := by
    rw [partialDeriv_apply, hθ_has.fderiv]
    change zCLM (EuclideanSpace.single 1 1) * jacobiTheta₂' (zCLM x) τ = _
    rw [hz_eq]
    have h1 : (((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 : ℂ) +
        Complex.I * ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 : ℂ)) / r =
        Complex.I * r⁻¹ := by simp [EuclideanSpace.single]; ring
    rw [h1]
  rw [hpd0, hpd1]
  linear_combination lowestLandauGaussian 1 x * r⁻¹ * jacobiTheta₂' (zCLM x) τ * Complex.I_mul_I

private theorem lowestLandauTheta_add_basis_zero (τ : UpperHalfPlane)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lowestLandauTheta τ (x + rescaledLatticeBasis τ 0) =
      Complex.exp (Complex.I *
        ((1 / 2 : ℝ) * cross2D (fun i ↦ rescaledLatticeBasis τ 0 i) (fun i ↦ x i) : ℂ)) *
        lowestLandauTheta τ x := by
  set r : ℝ := Real.sqrt (2 * Real.pi / τ.im)
  have hrC : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (by positivity) τ.im_pos)).ne'
  simp only [lowestLandauTheta_apply, lowestLandauGaussian_apply,
    PiLp.add_apply, latticeBasis_zero_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
    cross2D_apply, add_zero, zero_mul, sub_zero]
  have hz : (((x 0 + r : ℝ) : ℂ) + Complex.I * (x 1 : ℂ)) / (r : ℂ) =
      (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (r : ℂ)) + 1 := by
    push_cast; field_simp [hrC]; ring
  rw [hz, jacobiTheta₂_add_left, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private theorem lowestLandauTheta_add_basis_one (τ : UpperHalfPlane)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lowestLandauTheta τ (x + rescaledLatticeBasis τ 1) =
      Complex.exp (Complex.I *
        ((1 / 2 : ℝ) * cross2D (fun i ↦ rescaledLatticeBasis τ 1 i) (fun i ↦ x i) : ℂ)) *
        lowestLandauTheta τ x := by
  set r : ℝ := Real.sqrt (2 * Real.pi / τ.im) with hr_def
  have hrC : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (by positivity) τ.im_pos)).ne'
  have hpiC : (Real.pi : ℂ) = (r : ℂ) ^ 2 * (τ.im : ℂ) / 2 := by
    have h := congrArg (fun a : ℝ ↦ (a : ℂ)) (cross2D_rescaledLatticeBasis τ)
    rw [cross2D_latticeBasis] at h; rw [← hr_def] at h; push_cast at h; linear_combination -h / 2
  simp only [lowestLandauTheta_apply, lowestLandauGaussian_apply, PiLp.add_apply,
    latticeBasis_one_coord, Matrix.cons_val_zero, Matrix.cons_val_one, cross2D_apply, ← hr_def]
  have hz : (((x 0 + r * τ.re : ℝ) : ℂ) + Complex.I * ((x 1 + r * τ.im : ℝ) : ℂ)) / (r : ℂ) =
      (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (r : ℂ)) + (τ : ℂ) := by
    rw [← UpperHalfPlane.re_add_im τ]; push_cast; field_simp [hrC]; ring
  rw [hz, jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← UpperHalfPlane.re_add_im τ, hpiC]; push_cast; field_simp [hrC]
  ring_nf; simp [Complex.I_sq]

/-- The lowest Landau level theta function is magnetically equivariant on the rescaled lattice
`planarLattice (rescaledLatticeBasis τ)` with the canonical phase offset at unit field. -/
theorem lowestLandauTheta_isMagneticEquivariant (τ : UpperHalfPlane) :
    IsMagneticEquivariant (planarLattice (rescaledLatticeBasis τ))
      (magneticCocycle 1 (canonicalMagneticPhaseOffset (rescaledLatticeBasis τ) 1))
      (lowestLandauTheta τ) := by
  let b := rescaledLatticeBasis τ
  let c := canonicalMagneticPhaseOffset b 1
  let γ := magneticCocycle 1 c
  have hdet : cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) ≠ 0 := by
    rw [cross2D_rescaledLatticeBasis]; positivity
  have hflux : (1 : ℝ) * cross2D (fun i ↦ b 0 i) (fun i ↦ b 1 i) = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
    rw [cross2D_rescaledLatticeBasis]; simp
  have hcoc := (isAutomorphyExponent_magneticCocycle_iff 1 c).mpr
    (isMagneticPhaseOffset_canonicalMagneticPhaseOffset hdet hflux)
  have hexp_add : ∀ (s t : planarLattice b) (x : EuclideanSpace ℝ (Fin 2)),
      Complex.exp (Complex.I * (γ (s + t) x : ℂ)) =
        Complex.exp (Complex.I * (γ s (x + (t : EuclideanSpace ℝ (Fin 2))) : ℂ)) *
          Complex.exp (Complex.I * (γ t x : ℂ)) := fun s t x ↦ by
    obtain ⟨k, hk⟩ := hcoc s t x
    rw [← Complex.exp_add]
    have hdiff : Complex.I * (γ (s + t) x : ℂ) =
        Complex.I * (γ s (x + (t : EuclideanSpace ℝ (Fin 2))) : ℂ) +
          Complex.I * (γ t x : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hkC := congrArg (fun a : ℝ ↦ Complex.I * (a : ℂ)) hk
      push_cast at hkC; linear_combination hkC
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hγ0 : ∀ x, γ ⟨0, zero_mem _⟩ x = 0 := fun x ↦ by
    have hc0 : c ⟨0, zero_mem _⟩ = 0 := by
      simpa [c] using canonicalMagneticPhaseOffset_zsmul_add_zsmul hdet 1 0 0
    simp [γ, magneticCocycle_apply, cross2D_apply, hc0]
  let S : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {v | ∃ hv : v ∈ planarLattice b, ∀ x,
        lowestLandauTheta τ (x + v) = Complex.exp (Complex.I * (γ ⟨v, hv⟩ x : ℂ)) *
          lowestLandauTheta τ x}
      zero_mem' := ⟨zero_mem _, fun x ↦ by simp [hγ0 x]⟩
      add_mem' := fun {u v} ⟨hu, hfu⟩ ⟨hv, hfv⟩ ↦ ⟨add_mem hu hv, fun x ↦ by
        have hsum : x + (u + v) = (x + v) + u := by abel
        rw [hsum, hfu (x + v), hfv x, ← mul_assoc]
        simpa using congrArg (· * lowestLandauTheta τ x) (hexp_add ⟨u, hu⟩ ⟨v, hv⟩ x).symm⟩
      neg_mem' := fun {u} ⟨hu, hfu⟩ ↦ ⟨neg_mem hu, fun x ↦ by
        have hstep := hexp_add ⟨u, hu⟩ ⟨-u, neg_mem hu⟩ x
        have hcancel : (⟨u, hu⟩ : planarLattice b) + ⟨-u, neg_mem hu⟩ = ⟨0, zero_mem _⟩ :=
          Subtype.ext (add_neg_cancel u)
        rw [hcancel, hγ0 x, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hstep
        have heval := hfu (x + -u)
        have hx : (x + -u) + u = x := by abel
        rw [hx] at heval
        calc lowestLandauTheta τ (x + -u)
            = 1 * lowestLandauTheta τ (x + -u) := (one_mul _).symm
          _ = (Complex.exp (Complex.I * (γ ⟨u, hu⟩ (x + -u) : ℂ)) *
                Complex.exp (Complex.I * (γ ⟨-u, neg_mem hu⟩ x : ℂ))) *
                lowestLandauTheta τ (x + -u) := by rw [← hstep]
          _ = Complex.exp (Complex.I * (γ ⟨-u, neg_mem hu⟩ x : ℂ)) *
                (Complex.exp (Complex.I * (γ ⟨u, hu⟩ (x + -u) : ℂ)) *
                  lowestLandauTheta τ (x + -u)) := by ring
          _ = Complex.exp (Complex.I * (γ ⟨-u, neg_mem hu⟩ x : ℂ)) *
                lowestLandauTheta τ x := by rw [← heval]⟩ }
  have hsub : planarLattice b ≤ S := by
    rw [planarLattice_def, AddSubgroup.closure_le]
    rintro v ⟨i, rfl⟩; fin_cases i
    · refine ⟨mem_planarLattice_basis b 0, fun x ↦ ?_⟩
      have hc0 : c ⟨b 0, mem_planarLattice_basis b 0⟩ = 0 := by
        simpa [c] using canonicalMagneticPhaseOffset_zsmul_add_zsmul hdet 1 1 0
      simpa [γ, magneticCocycle_apply, hc0, b] using lowestLandauTheta_add_basis_zero τ x
    · refine ⟨mem_planarLattice_basis b 1, fun x ↦ ?_⟩
      have hc1 : c ⟨b 1, mem_planarLattice_basis b 1⟩ = 0 := by
        simpa [c] using canonicalMagneticPhaseOffset_zsmul_add_zsmul hdet 1 0 1
      simpa [γ, magneticCocycle_apply, hc1, b] using lowestLandauTheta_add_basis_one τ x
  intro s x; obtain ⟨_, hs⟩ := hsub s.2; simpa only [smul_eq_mul] using hs x

end MagneticSchrodinger

end
