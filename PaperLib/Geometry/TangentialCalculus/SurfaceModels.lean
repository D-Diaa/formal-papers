/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.TangentialCalculus.SurfaceAtlas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Surface Models and Curved `IsCompactOrientedC2Surface` Constructors

This module develops concrete ambient normal extensions and `IsCompactOrientedC2Surface`
constructors for standard benchmark geometries in `ℝ³`:

* Flat horizontal plane `{z = 0}` (`planeNormal`) and unit sphere $\mathbb{S}^2$ (`sphereNormal`,
  `sphereUnitNormal`), with explicit Weingarten maps, mean curvatures (`0` and `2`), and tangential
  projector surface divergences (`0` and `-2 • x`).
* Smooth Monge graphs `z = h(x, y)` over compact rectangles (`mongeGraphChart`,
  `isCompactOrientedC2Surface_mongeGraph`), covering flat plates, parabolic vaults, and hyperbolic
  paraboloid shells.
* Closed vertical circular cylinders of radius `R > 0` with periodic angular seam (`θ = 0, 2π`) and
  top/bottom circular rims (`circularCylinderChart`, `isCompactOrientedC2Surface_circularCylinder`).
* Doubly curved upper unit-sphere patches (`upperSphereGraphChart`,
  `isCompactOrientedC2Surface_upperSpherePatch`).

## Main declarations

* `TangentialCalculus.planeNormal`, `TangentialCalculus.sphereNormal`,
  `TangentialCalculus.sphereUnitNormal`: canonical flat-plane and unit-sphere normal extensions and
  extrinsic curvature identities.
* `TangentialCalculus.mongeGraphChart`, `TangentialCalculus.isCompactOrientedC2Surface_mongeGraph`:
  Monge graph chart and `IsCompactOrientedC2Surface` constructor.
* `TangentialCalculus.circularCylinderChart`,
  `TangentialCalculus.isCompactOrientedC2Surface_circularCylinder`: periodic circular cylinder chart
  and `IsCompactOrientedC2Surface` constructor.
* `TangentialCalculus.upperSphereGraphChart`,
  `TangentialCalculus.isCompactOrientedC2Surface_upperSpherePatch`: upper unit-sphere patch chart
  and `IsCompactOrientedC2Surface` constructor.
-/

@[expose] public section

open Function Matrix MeasureTheory Measure PaperLib Set WithLp
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace TangentialCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Canonical surface models: flat horizontal plane and unit sphere -/

section CanonicalModels

/-! #### Flat horizontal plane `{z = 0}` -/

/-- Constant upward unit normal field `n₀(x) = (0, 0, 1)` of the horizontal plane `{z = 0}`. -/
def planeNormal : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![0, 0, 1]

theorem planeNormal_def (x : Fin 3 → ℝ) : planeNormal x = ![0, 0, 1] := rfl

/-- `planeNormal x` coincides with the third standard basis vector `Pi.single 2 1`. -/
theorem planeNormal_eq_single (x : Fin 3 → ℝ) :
    planeNormal x = Pi.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [planeNormal_def]

/-- `planeNormal x` is a unit normal at every point `x : Fin 3 → ℝ`. -/
theorem isUnitNormal_planeNormal (x : Fin 3 → ℝ) : IsUnitNormal (planeNormal x) := by
  rw [isUnitNormal_def, planeNormal_eq_single, dotProduct_single]
  simp

/-- The tangential projector of the horizontal plane is `diag(1, 1, 0)`. -/
theorem tangentProj_planeNormal (x : Fin 3 → ℝ) :
    tangentProj (planeNormal x) = Matrix.diagonal ![1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangentProj_apply, planeNormal_def, Matrix.diagonal]

/-- The Weingarten map of the horizontal plane vanishes identically. -/
@[simp]
theorem weingartenMap_planeNormal_eq_zero (x : Fin 3 → ℝ) :
    weingartenMap planeNormal x = 0 := by
  rw [weingartenMap_def]
  exact dirVecSurfaceGrad_const (planeNormal x) ![0, 0, 1] x

/-- The mean curvature of the horizontal plane is `0`. -/
@[simp]
theorem meanCurvature_planeNormal_eq_zero (x : Fin 3 → ℝ) :
    meanCurvature planeNormal x = 0 := by
  rw [meanCurvature_def, weingartenMap_planeNormal_eq_zero, trace_zero]

/-- The Weingarten map of the horizontal plane is a Weingarten-type matrix. -/
theorem isWeingartenMatrix_weingartenMap_planeNormal (x : Fin 3 → ℝ) :
    IsWeingartenMatrix (planeNormal x) (weingartenMap planeNormal x) := by
  rw [weingartenMap_planeNormal_eq_zero]
  exact isWeingartenMatrix_zero (planeNormal x)

/-- The tangential projector of the horizontal plane is divergence-free. -/
@[simp]
theorem tensorSurfaceDiv_tangentProj_planeNormal (x : Fin 3 → ℝ) :
    tensorSurfaceDiv (planeNormal x) (fun y ↦ tangentProj (planeNormal y)) x = 0 := by
  rw [tensorSurfaceDiv_tangentProj (isUnitNormal_planeNormal x) (differentiableAt_const _),
    meanCurvature_planeNormal_eq_zero, neg_zero, zero_smul]

/-- Explicit coordinate formula for `scalarTangentialGrad` on the horizontal plane. -/
theorem scalarTangentialGrad_planeNormal (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    scalarTangentialGrad (planeNormal x) u x =
      ![fderiv ℝ u x (Pi.single 0 1), fderiv ℝ u x (Pi.single 1 1), 0] := by
  ext i
  rw [scalarTangentialGrad_def, tangentProj_planeNormal]
  fin_cases i <;> simp [mulVec, dotProduct, Matrix.diagonal]

/-- Explicit coordinate formula for `vecSurfaceDiv` on the horizontal plane:
`div_{Γ₀} q(x) = ∂₀ q₀(x) + ∂₁ q₁(x)`. -/
theorem vecSurfaceDiv_planeNormal (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    vecSurfaceDiv (planeNormal x) q x =
      fderiv ℝ (fun y ↦ q y 0) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ q y 1) x (Pi.single 1 1) := by
  rw [vecSurfaceDiv_eq_sum_scalarTangentialGrad, Fin.sum_univ_three]
  simp [scalarTangentialGrad_planeNormal]

/-- Explicit row-wise formula for `tensorSurfaceDiv` on the horizontal plane. -/
theorem tensorSurfaceDiv_planeNormal (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    tensorSurfaceDiv (planeNormal x) A x i =
      fderiv ℝ (fun y ↦ A y i 0) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ A y i 1) x (Pi.single 1 1) := by
  rw [tensorSurfaceDiv_apply, vecSurfaceDiv_planeNormal]

/-! #### Unit sphere `𝕊²` -/

/-- Unnormalized radial ambient extension `ñ(x) = x` of the outward unit normal on `𝕊²`. -/
def sphereNormal (x : Fin 3 → ℝ) : Fin 3 → ℝ := x

theorem sphereNormal_def (x : Fin 3 → ℝ) : sphereNormal x = x := rfl

/-- Normalized outward unit normal field `n(x) = x / ‖x‖` on `ℝ³ \ {0}`. -/
def sphereUnitNormal (x : Fin 3 → ℝ) : Fin 3 → ℝ := implicitUnitNormal x

theorem sphereUnitNormal_def (x : Fin 3 → ℝ) : sphereUnitNormal x = implicitUnitNormal x := rfl

/-- For every nonzero `x : Fin 3 → ℝ`, `sphereUnitNormal x` is a unit normal vector. -/
theorem isUnitNormal_sphereUnitNormal {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    IsUnitNormal (sphereUnitNormal x) :=
  isUnitNormal_implicitUnitNormal hx

/-- On the unit sphere `IsUnitNormal x`, `sphereUnitNormal x = x`. -/
theorem sphereUnitNormal_eq_self {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    sphereUnitNormal x = x :=
  implicitUnitNormal_of_isUnitNormal hx

/-- The Weingarten map of the radial extension `sphereNormal` equals `tangentProj x`. -/
theorem weingartenMap_sphereNormal (x : Fin 3 → ℝ) :
    weingartenMap sphereNormal x = tangentProj x := by
  rw [weingartenMap_def, dirVecSurfaceGrad_def, sphereNormal_def]
  change ambientJacobian (fun y ↦ y) x * tangentProj x = tangentProj x
  rw [ambientJacobian_id, Matrix.one_mul]

/-- At any point `x` on the unit sphere, the mean curvature of `sphereNormal` is `2`. -/
theorem meanCurvature_sphereNormal {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    meanCurvature sphereNormal x = 2 := by
  rw [meanCurvature_def, weingartenMap_sphereNormal, trace_tangentProj_eq_two hx]

/-- At any point `x` on the unit sphere, `weingartenMap sphereNormal x` is a Weingarten-type
matrix. -/
theorem isWeingartenMatrix_weingartenMap_sphere {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    IsWeingartenMatrix (sphereNormal x) (weingartenMap sphereNormal x) := by
  rw [sphereNormal_def, weingartenMap_sphereNormal]
  exact isWeingartenMatrix_tangentProj hx

private lemma dotProduct_self_pos_of_ne {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < dotProduct x x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
    fun h0 ↦ hx (dotProduct_self_eq_zero.mp h0.symm)

private lemma hasFDerivAt_dotProduct_self (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ dotProduct y y)
      (∑ i : Fin 3, (2 * x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) x := by
  have hsum : (fun y : Fin 3 → ℝ ↦ dotProduct y y) =
      fun y ↦ ∑ i : Fin 3, y i * y i := rfl
  rw [hsum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hp : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
  convert hp.mul hp using 1
  ext h
  simp [two_mul, add_mul]

private lemma hasFDerivAt_inv_sqrt_dotProduct {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ (Real.sqrt (dotProduct y y))⁻¹)
      ((-(Real.sqrt (dotProduct x x))⁻¹ ^ 3) •
        (∑ i : Fin 3, x i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) x := by
  have hpos : 0 < dotProduct x x := dotProduct_self_pos_of_ne hx
  have hsq_pos : 0 < Real.sqrt (dotProduct x x) := Real.sqrt_pos.mpr hpos
  have hsq_ne : Real.sqrt (dotProduct x x) ≠ 0 := hsq_pos.ne'
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sqrt (dotProduct y y))
      ((1 / (2 * Real.sqrt (dotProduct x x))) •
        (∑ i : Fin 3, (2 * x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun y : Fin 3 → ℝ ↦ dotProduct y y) x
      (Real.hasDerivAt_sqrt hpos.ne') (hasFDerivAt_dotProduct_self x)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (Real.sqrt (dotProduct y y))⁻¹)
      ((-((Real.sqrt (dotProduct x x)) ^ 2)⁻¹) •
        ((1 / (2 * Real.sqrt (dotProduct x x))) •
          (∑ i : Fin 3, (2 * x i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i))) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun y : Fin 3 → ℝ ↦ Real.sqrt (dotProduct y y)) x
      (hasDerivAt_inv hsq_ne) h1
  convert h2 using 1
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hsq_ne]

/-- The ambient gradient of `y ↦ (Real.sqrt (y ⬝ᵥ y))⁻¹` at `x ≠ 0` is `-‖x‖⁻³ • x`. -/
theorem ambientGrad_inv_sqrt_dotProduct {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ambientGrad (fun y ↦ (Real.sqrt (dotProduct y y))⁻¹) x =
      (-(Real.sqrt (dotProduct x x))⁻¹ ^ 3) • x := by
  ext j
  rw [ambientGrad_apply, (hasFDerivAt_inv_sqrt_dotProduct hx).fderiv]
  simp [Pi.single_apply]

/-- The normalized sphere normal `sphereUnitNormal` is Fréchet differentiable at every `x ≠ 0`. -/
theorem differentiableAt_sphereUnitNormal {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ sphereUnitNormal x := by
  have heq : sphereUnitNormal = fun y ↦ (Real.sqrt (dotProduct y y))⁻¹ • y :=
    funext fun y ↦ sphereUnitNormal_def y
  rw [heq]
  exact (hasFDerivAt_inv_sqrt_dotProduct hx).differentiableAt.fun_smul differentiableAt_id

/-- The ambient Jacobian of `sphereUnitNormal` at `x ≠ 0` is `‖x‖⁻¹ • tangentProj (n(x))`. -/
theorem ambientJacobian_sphereUnitNormal {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ambientJacobian sphereUnitNormal x =
      (Real.sqrt (dotProduct x x))⁻¹ • tangentProj (sphereUnitNormal x) := by
  have heq : sphereUnitNormal = fun y ↦ (Real.sqrt (dotProduct y y))⁻¹ • y :=
    funext fun y ↦ sphereUnitNormal_def y
  have hid : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y) x := differentiableAt_id
  rw [heq, ambientJacobian_scalar_mul (hasFDerivAt_inv_sqrt_dotProduct hx).differentiableAt hid,
    ambientJacobian_id, ambientGrad_inv_sqrt_dotProduct hx]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, tangentProj_apply]
  ring

/-- The Weingarten map of the normalized sphere normal at `x ≠ 0` is
`‖x‖⁻¹ • tangentProj (sphereUnitNormal x)`. -/
theorem weingartenMap_sphereUnitNormal {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    weingartenMap sphereUnitNormal x =
      (Real.sqrt (dotProduct x x))⁻¹ • tangentProj (sphereUnitNormal x) := by
  rw [weingartenMap_def, dirVecSurfaceGrad_def, ambientJacobian_sphereUnitNormal hx,
    smul_mul_assoc, tangentProj_mul_tangentProj (isUnitNormal_sphereUnitNormal hx)]

/-- On the unit sphere `IsUnitNormal x`, `weingartenMap sphereUnitNormal x = tangentProj x`. -/
theorem weingartenMap_sphereUnitNormal_of_isUnitNormal {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    weingartenMap sphereUnitNormal x = tangentProj x := by
  rw [weingartenMap_sphereUnitNormal hx.ne_zero, hx.sqrt_dotProduct, inv_one, one_smul,
    sphereUnitNormal_eq_self hx]

/-- On the unit sphere `IsUnitNormal x`, `meanCurvature sphereUnitNormal x = 2`. -/
theorem meanCurvature_sphereUnitNormal_of_isUnitNormal {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    meanCurvature sphereUnitNormal x = 2 := by
  rw [meanCurvature_def, weingartenMap_sphereUnitNormal_of_isUnitNormal hx,
    trace_tangentProj_eq_two hx]

/-- On the unit sphere `IsUnitNormal x`, `weingartenMap sphereUnitNormal x` is a Weingarten-type
matrix. -/
theorem isWeingartenMatrix_weingartenMap_sphereUnitNormal {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    IsWeingartenMatrix (sphereUnitNormal x) (weingartenMap sphereUnitNormal x) := by
  rw [sphereUnitNormal_eq_self hx, weingartenMap_sphereUnitNormal_of_isUnitNormal hx]
  exact isWeingartenMatrix_tangentProj hx

/-- On the unit sphere `IsUnitNormal x`, the surface divergence of the tangential projector is
`div_{𝕊²} P(x) = -2 • x`. -/
theorem tensorSurfaceDiv_tangentProj_sphereUnitNormal {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    tensorSurfaceDiv (sphereUnitNormal x) (fun y ↦ tangentProj (sphereUnitNormal y)) x =
      -(2 : ℝ) • x := by
  rw [tensorSurfaceDiv_tangentProj (isUnitNormal_sphereUnitNormal hx.ne_zero)
    (differentiableAt_sphereUnitNormal hx.ne_zero),
    meanCurvature_sphereUnitNormal_of_isUnitNormal hx, sphereUnitNormal_eq_self hx, neg_smul]

end CanonicalModels

/-! ### 2. Canonical Curved-Surface `IsCompactOrientedC2Surface` Constructors -/

section CurvedConstructors

private abbrev proj2 (α : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α

private lemma toLp3_coord_decomp (f₀ f₁ f₂ : ℝ² → ℝ) :
    (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) =
      fun q ↦ f₀ q • (EuclideanSpace.single 0 1 : ℝ³) +
        f₁ q • (EuclideanSpace.single 1 1 : ℝ³) +
        f₂ q • (EuclideanSpace.single 2 1 : ℝ³) := by
  funext q; ext k; fin_cases k <;> simp

private lemma contDiffOn_toLp3_coords {f₀ f₁ f₂ : ℝ² → ℝ} {U : Set ℝ²} {n : WithTop ℕ∞}
    (h₀ : ContDiffOn ℝ n f₀ U) (h₁ : ContDiffOn ℝ n f₁ U) (h₂ : ContDiffOn ℝ n f₂ U) :
    ContDiffOn ℝ n (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) U := by
  rw [toLp3_coord_decomp]
  exact ((h₀.smul contDiffOn_const).add (h₁.smul contDiffOn_const)).add (h₂.smul contDiffOn_const)

private lemma hasFDerivAt_toLp3_coords {f₀ f₁ f₂ : ℝ² → ℝ} {L₀ L₁ L₂ : ℝ² →L[ℝ] ℝ} {ξ : ℝ²}
    (h₀ : HasFDerivAt f₀ L₀ ξ) (h₁ : HasFDerivAt f₁ L₁ ξ) (h₂ : HasFDerivAt f₂ L₂ ξ) :
    HasFDerivAt (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q])
      ((L₀.smulRight (EuclideanSpace.single 0 1 : ℝ³) +
        L₁.smulRight (EuclideanSpace.single 1 1 : ℝ³)) +
        L₂.smulRight (EuclideanSpace.single 2 1 : ℝ³)) ξ := by
  rw [toLp3_coord_decomp]
  exact ((h₀.smul_const _).fun_add (h₁.smul_const _)).fun_add (h₂.smul_const _)

/-- Monge graph parametrization `σ_h(ξ) = (ξ₀, ξ₁, h(ξ))` in `ℝ³` over `ℝ²`. -/
def mongeGraphChart (h : ℝ² → ℝ) (ξ : ℝ²) : ℝ³ :=
  toLp 2 ![ξ 0, ξ 1, h ξ]

theorem mongeGraphChart_def (h : ℝ² → ℝ) (ξ : ℝ²) :
    mongeGraphChart h ξ = toLp 2 ![ξ 0, ξ 1, h ξ] := rfl

@[simp]
theorem mongeGraphChart_apply_zero (h : ℝ² → ℝ) (ξ : ℝ²) :
    (mongeGraphChart h ξ).ofLp 0 = ξ 0 := rfl

@[simp]
theorem mongeGraphChart_apply_one (h : ℝ² → ℝ) (ξ : ℝ²) :
    (mongeGraphChart h ξ).ofLp 1 = ξ 1 := rfl

@[simp]
theorem mongeGraphChart_apply_two (h : ℝ² → ℝ) (ξ : ℝ²) :
    (mongeGraphChart h ξ).ofLp 2 = h ξ := rfl

/-- Ambient upward unit normal extension for the Monge graph `z = h(x, y)`:
`mongeGraphNormalField h x = implicitUnitNormal ![-∂₀h(x₀, x₁), -∂₁h(x₀, x₁), 1]`. -/
def mongeGraphNormalField (h : ℝ² → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  implicitUnitNormal
    ![-Curvilinear.partialDeriv 0 h (toLp 2 ![x 0, x 1]),
      -Curvilinear.partialDeriv 1 h (toLp 2 ![x 0, x 1]), 1]

theorem mongeGraphNormalField_def (h : ℝ² → ℝ) (x : Fin 3 → ℝ) :
    mongeGraphNormalField h x =
      implicitUnitNormal
        ![-Curvilinear.partialDeriv 0 h (toLp 2 ![x 0, x 1]),
          -Curvilinear.partialDeriv 1 h (toLp 2 ![x 0, x 1]), 1] := rfl

/-- Ambient boundary conormal field for a Monge graph over `[a 0, b 0] × [a 1, b 1]`: projects
`x : Fin 3 → ℝ` to `ξ = (x₀, x₁) ∈ ℝ²` and evaluates `boxSideConormal` on the active edge. -/
def mongeGraphBdryConormal (h : ℝ² → ℝ) (a b : Fin 2 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ξ : ℝ² := toLp 2 ![x 0, x 1]
  if x 0 = b 0 then boxSideConormal (mongeGraphChart h) 0 ξ
  else if x 0 = a 0 then boxSideConormal (mongeGraphChart h) 1 ξ
  else if x 1 = b 1 then boxSideConormal (mongeGraphChart h) 2 ξ
  else boxSideConormal (mongeGraphChart h) 3 ξ

theorem mongeGraphBdryConormal_def (h : ℝ² → ℝ) (a b : Fin 2 → ℝ) (x : Fin 3 → ℝ) :
    mongeGraphBdryConormal h a b x =
      let ξ : ℝ² := toLp 2 ![x 0, x 1]
      if x 0 = b 0 then boxSideConormal (mongeGraphChart h) 0 ξ
      else if x 0 = a 0 then boxSideConormal (mongeGraphChart h) 1 ξ
      else if x 1 = b 1 then boxSideConormal (mongeGraphChart h) 2 ξ
      else boxSideConormal (mongeGraphChart h) 3 ξ := rfl

private lemma paramTangent_mongeGraphChart {h : ℝ² → ℝ} {ξ : ℝ²} (hh : DifferentiableAt ℝ h ξ)
    (α : Fin 2) :
    ParametricSurface.paramTangent (mongeGraphChart h) ξ α =
      if α = 0 then toLp 2 ![1, 0, Curvilinear.partialDeriv 0 h ξ]
      else toLp 2 ![0, 1, Curvilinear.partialDeriv 1 h ξ] := by
  have hd := hasFDerivAt_toLp3_coords ((proj2 0).hasFDerivAt (x := ξ))
    ((proj2 1).hasFDerivAt (x := ξ)) hh.hasFDerivAt
  have hfn : mongeGraphChart h = fun q ↦ toLp 2 ![proj2 0 q, proj2 1 q, h q] := rfl
  rw [ParametricSurface.paramTangent_def, hfn, hd.fderiv]
  fin_cases α <;> ext k <;> fin_cases k <;> simp [proj2, Curvilinear.partialDeriv_eq_fderiv]

/-- At any differentiable point `ξ`, `normalCross (mongeGraphChart h) ξ` equals
`(-∂₀h(ξ), -∂₁h(ξ), 1)`. -/
theorem normalCross_mongeGraphChart {h : ℝ² → ℝ} {ξ : ℝ²} (hh : DifferentiableAt ℝ h ξ) :
    ParametricSurface.normalCross (mongeGraphChart h) ξ =
      toLp 2 ![-Curvilinear.partialDeriv 0 h ξ, -Curvilinear.partialDeriv 1 h ξ, 1] := by
  rw [ParametricSurface.normalCross_def, paramTangent_mongeGraphChart hh 0,
    paramTangent_mongeGraphChart hh 1]
  ext k; fin_cases k <;> simp [cross_apply]

/-- At any differentiable point `ξ`, `normalCross (mongeGraphChart h) ξ` is strictly nonzero. -/
theorem normalCross_mongeGraphChart_ne_zero {h : ℝ² → ℝ} {ξ : ℝ²} (hh : DifferentiableAt ℝ h ξ) :
    ParametricSurface.normalCross (mongeGraphChart h) ξ ≠ 0 := by
  rw [normalCross_mongeGraphChart hh]
  intro h0
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0
  simp at h2

/-- At any differentiable point `ξ`, the oriented unit normal of `mongeGraphChart h` agrees with
`mongeGraphNormalField h`. -/
theorem unitNormal_mongeGraphChart_eq {h : ℝ² → ℝ} {ξ : ℝ²} (hh : DifferentiableAt ℝ h ξ) :
    (ParametricSurface.unitNormal (mongeGraphChart h) ξ).ofLp =
      mongeGraphNormalField h (mongeGraphChart h ξ).ofLp := by
  have hproj : (toLp 2 ![(mongeGraphChart h ξ).ofLp 0, (mongeGraphChart h ξ).ofLp 1] : ℝ²) = ξ := by
    ext α; fin_cases α <;> simp
  rw [ParametricSurface.unitNormal_def, normalCross_mongeGraphChart hh, mongeGraphNormalField,
    hproj, implicitUnitNormal_def]
  have hnorm : ‖(toLp 2 ![-Curvilinear.partialDeriv 0 h ξ,
      -Curvilinear.partialDeriv 1 h ξ, 1] : ℝ³)‖ =
      Real.sqrt (dotProduct
        ![-Curvilinear.partialDeriv 0 h ξ, -Curvilinear.partialDeriv 1 h ξ, 1]
        ![-Curvilinear.partialDeriv 0 h ξ, -Curvilinear.partialDeriv 1 h ξ, 1]) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hnorm]; rfl

/-- **Smooth Monge graph `IsCompactOrientedC2Surface` constructor**: for any `C³` height function
`h : ℝ² → ℝ` on an open neighborhood `U ⊇ closedParamBox a b` (`a 0 < b 0`, `a 1 < b 1`), its
graph over `[a 0, b 0] × [a 1, b 1]` is a compact oriented `C²` surface. -/
theorem isCompactOrientedC2Surface_mongeGraph {h : ℝ² → ℝ} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hh : ContDiffOn ℝ 3 h U) :
    IsCompactOrientedC2Surface
      (WithLp.ofLp '' (mongeGraphChart h '' closedParamBox a b))
      (WithLp.ofLp '' (mongeGraphChart h '' closedParamBoxBdry a b))
      (mongeGraphNormalField h)
      (mongeGraphBdryConormal h a b) := by
  have hh2 : ContDiffOn ℝ 2 h U := hh.of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 h U := hh.of_le (by norm_num)
  have hσ : ContDiffOn ℝ 2 (mongeGraphChart h) U :=
    contDiffOn_toLp3_coords (proj2 0).contDiff.contDiffOn (proj2 1).contDiff.contDiffOn hh2
  have hnc : ∀ ξ ∈ U, ParametricSurface.normalCross (mongeGraphChart h) ξ ≠ 0 := fun ξ hξ ↦
    normalCross_mongeGraphChart_ne_zero
      ((hh1.contDiffAt (hU.mem_nhds hξ)).differentiableAt one_ne_zero)
  have hinj : InjOn (mongeGraphChart h) (closedParamBox a b) := by
    intro ξ₁ _ ξ₂ _ heq
    ext α; fin_cases α
    · exact congrArg (fun v : ℝ³ ↦ v 0) heq
    · exact congrArg (fun v : ℝ³ ↦ v 1) heq
  have hn_eq : ∀ ξ ∈ U,
      mongeGraphNormalField h (mongeGraphChart h ξ).ofLp =
        (ParametricSurface.unitNormal (mongeGraphChart h) ξ).ofLp := fun ξ hξ ↦
    (unitNormal_mongeGraphChart_eq
      ((hh1.contDiffAt (hU.mem_nhds hξ)).differentiableAt one_ne_zero)).symm
  have hn_diff : ∀ ξ ∈ openParamBox a b,
      DifferentiableAt ℝ (mongeGraphNormalField h) (mongeGraphChart h ξ).ofLp := by
    intro ξ hξ
    have hξU : ξ ∈ U := hsub (openParamBox_subset_closedParamBox a b hξ)
    let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ² :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single 0 1 : ℝ²) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single 1 1 : ℝ²)
    have hπ_val : ∀ x : Fin 3 → ℝ, π₂ x = toLp 2 ![x 0, x 1] := fun x ↦ by
      ext k; fin_cases k <;> simp [π₂]
    have hπ_eq : π₂ (mongeGraphChart h ξ).ofLp = ξ := by
      rw [hπ_val]; ext k; fin_cases k <;> simp
    have hh_at : ContDiffAt ℝ 3 h ξ := hh.contDiffAt (hU.mem_nhds hξU)
    have hpd_diff : ∀ α : Fin 2, DifferentiableAt ℝ (Curvilinear.partialDeriv α h) ξ := fun α ↦ by
      have hf : ContDiffAt ℝ 2 (fderiv ℝ h) ξ := hh_at.fderiv_right (by norm_num)
      have hfn : Curvilinear.partialDeriv α h = fun q ↦ fderiv ℝ h q (EuclideanSpace.single α 1) :=
        funext (Curvilinear.partialDeriv_eq_fderiv α h)
      rw [hfn]
      exact (hf.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
    let gVec : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
      ![-Curvilinear.partialDeriv 0 h (π₂ x), -Curvilinear.partialDeriv 1 h (π₂ x), 1]
    have hg_diff : DifferentiableAt ℝ gVec (mongeGraphChart h ξ).ofLp := by
      rw [differentiableAt_pi]
      refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ ?_))
      · exact ((hπ_eq ▸ hpd_diff 0).comp _ π₂.differentiableAt).neg
      · exact ((hπ_eq ▸ hpd_diff 1).comp _ π₂.differentiableAt).neg
      · rw [Subsingleton.elim j 0]; exact differentiableAt_const 1
    have hg_pos : 0 < dotProduct (gVec (mongeGraphChart h ξ).ofLp)
        (gVec (mongeGraphChart h ξ).ofLp) := by
      simp only [gVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [sq_nonneg (Curvilinear.partialDeriv 0 h (π₂ (mongeGraphChart h ξ).ofLp)),
        sq_nonneg (Curvilinear.partialDeriv 1 h (π₂ (mongeGraphChart h ξ).ofLp))]
    have hnorm_diff : DifferentiableAt ℝ (fun x ↦ (Real.sqrt (dotProduct (gVec x) (gVec x)))⁻¹)
        (mongeGraphChart h ξ).ofLp := by
      have hdot_fn : (fun x ↦ dotProduct (gVec x) (gVec x)) =
          fun x ↦ ∑ i : Fin 3, gVec x i * gVec x i := rfl
      have hdot_d : DifferentiableAt ℝ (fun x ↦ dotProduct (gVec x) (gVec x))
          (mongeGraphChart h ξ).ofLp := by
        rw [hdot_fn]
        exact DifferentiableAt.fun_sum fun i _ ↦
          (differentiableAt_pi.mp hg_diff i).mul (differentiableAt_pi.mp hg_diff i)
      exact (hdot_d.sqrt hg_pos.ne').inv (Real.sqrt_pos.mpr hg_pos).ne'
    have hm_eq : mongeGraphNormalField h =
        fun x ↦ (Real.sqrt (dotProduct (gVec x) (gVec x)))⁻¹ • gVec x := by
      funext x; simp only [mongeGraphNormalField_def, implicitUnitNormal_def, gVec, hπ_val]
    rw [hm_eq]
    exact hnorm_diff.smul hg_diff
  have hnb_eq : ∀ (s : Fin 4), ∀ t ∈ Ioo (boxSideLower a s) (boxSideUpper b s),
      mongeGraphBdryConormal h a b (mongeGraphChart h (boxSideParam a b s t)).ofLp =
        boxSideConormal (mongeGraphChart h) s (boxSideParam a b s t) := by
    intro s t ht
    fin_cases s
    · simp [mongeGraphBdryConormal]
    · have hne : a 0 ≠ b 0 := (hlt 0).ne
      simp [mongeGraphBdryConormal, hne]
    · have hne1 : t ≠ b 0 := ht.2.ne
      have hne2 : t ≠ a 0 := ht.1.ne'
      simp [mongeGraphBdryConormal, hne1, hne2]
    · have hne1 : t ≠ b 0 := ht.2.ne
      have hne2 : t ≠ a 0 := ht.1.ne'
      have hne3 : a 1 ≠ b 1 := (hlt 1).ne
      simp [mongeGraphBdryConormal, hne1, hne2, hne3]
  exact isCompactOrientedC2Surface_singlePatch hlt hU hsub hσ hnc hinj hn_eq hn_diff hnb_eq

/-- Outward-oriented vertical circular cylinder chart `σ_R(θ, z) = (R cos θ, R sin θ, z)` for
`R > 0`, periodic in `θ ∈ [0, 2π]` with height `z ∈ [z₁, z₂]`. -/
def circularCylinderChart (R : ℝ) (ξ : ℝ²) : ℝ³ :=
  toLp 2 ![R * Real.cos (ξ 0), R * Real.sin (ξ 0), ξ 1]

theorem circularCylinderChart_def (R : ℝ) (ξ : ℝ²) :
    circularCylinderChart R ξ = toLp 2 ![R * Real.cos (ξ 0), R * Real.sin (ξ 0), ξ 1] := rfl

@[simp]
theorem circularCylinderChart_apply_zero (R : ℝ) (ξ : ℝ²) :
    (circularCylinderChart R ξ).ofLp 0 = R * Real.cos (ξ 0) := rfl

@[simp]
theorem circularCylinderChart_apply_one (R : ℝ) (ξ : ℝ²) :
    (circularCylinderChart R ξ).ofLp 1 = R * Real.sin (ξ 0) := rfl

@[simp]
theorem circularCylinderChart_apply_two (R : ℝ) (ξ : ℝ²) :
    (circularCylinderChart R ξ).ofLp 2 = ξ 1 := rfl

/-- Outward radial horizontal normal field `n(x) = implicitUnitNormal ![x 0, x 1, 0]` of a vertical
circular cylinder. -/
def circularCylinderNormalField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  implicitUnitNormal ![x 0, x 1, 0]

theorem circularCylinderNormalField_def (x : Fin 3 → ℝ) :
    circularCylinderNormalField x = implicitUnitNormal ![x 0, x 1, 0] := rfl

/-- Top-and-bottom outward boundary conormal field `±e₂` of a vertical circular cylinder on
`z ∈ [z₁, z₂]`: `+e₂` on the top rim `{z = z₂}` and `-e₂` on the bottom rim `{z = z₁}`. -/
def circularCylinderBdryConormal (z₂ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if x 2 = z₂ then ![0, 0, 1] else ![0, 0, -1]

theorem circularCylinderBdryConormal_def (z₂ : ℝ) (x : Fin 3 → ℝ) :
    circularCylinderBdryConormal z₂ x = if x 2 = z₂ then ![0, 0, 1] else ![0, 0, -1] := rfl

private lemma paramTangent_circularCylinderChart (R : ℝ) (ξ : ℝ²) (α : Fin 2) :
    ParametricSurface.paramTangent (circularCylinderChart R) ξ α =
      if α = 0 then toLp 2 ![-R * Real.sin (ξ 0), R * Real.cos (ξ 0), 0]
      else EuclideanSpace.single 2 1 := by
  have hcos : HasFDerivAt (fun q : ℝ² ↦ R * Real.cos (proj2 0 q))
      ((-R * Real.sin (ξ 0)) • proj2 0) ξ := by
    refine (((Real.hasDerivAt_cos (proj2 0 ξ)).const_mul R).comp_hasFDerivAt ξ
      ((proj2 0).hasFDerivAt (x := ξ))).congr_fderiv ?_
    ext v; simp [proj2]
  have hsin : HasFDerivAt (fun q : ℝ² ↦ R * Real.sin (proj2 0 q))
      ((R * Real.cos (ξ 0)) • proj2 0) ξ :=
    (((Real.hasDerivAt_sin (proj2 0 ξ)).const_mul R).comp_hasFDerivAt ξ
      ((proj2 0).hasFDerivAt (x := ξ)))
  have hd := hasFDerivAt_toLp3_coords hcos hsin ((proj2 1).hasFDerivAt (x := ξ))
  have hfn : circularCylinderChart R =
      fun q ↦ toLp 2 ![R * Real.cos (proj2 0 q), R * Real.sin (proj2 0 q), proj2 1 q] := rfl
  rw [ParametricSurface.paramTangent_def, hfn, hd.fderiv]
  fin_cases α <;> ext k <;> fin_cases k <;> simp [proj2]

private lemma normalCross_circularCylinderChart (R : ℝ) (ξ : ℝ²) :
    ParametricSurface.normalCross (circularCylinderChart R) ξ =
      toLp 2 ![R * Real.cos (ξ 0), R * Real.sin (ξ 0), 0] := by
  rw [ParametricSurface.normalCross_def, paramTangent_circularCylinderChart R ξ 0,
    paramTangent_circularCylinderChart R ξ 1]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma norm_normalCross_circularCylinderChart {R : ℝ} (hR : 0 < R) (ξ : ℝ²) :
    ‖ParametricSurface.normalCross (circularCylinderChart R) ξ‖ = R := by
  rw [normalCross_circularCylinderChart]
  refine sq_eq_sq₀ (norm_nonneg _) hR.le |>.mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change (R * Real.cos (ξ 0)) ^ 2 + (R * Real.sin (ξ 0)) ^ 2 + 0 ^ 2 = R ^ 2
  nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]

private lemma differentiableAt_circularCylinderNormalField {R : ℝ} (hR : 0 < R) (ξ : ℝ²) :
    DifferentiableAt ℝ circularCylinderNormalField (circularCylinderChart R ξ).ofLp := by
  let gVec : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0, x 1, 0]
  have hg_diff : DifferentiableAt ℝ gVec (circularCylinderChart R ξ).ofLp := by
    rw [differentiableAt_pi]
    refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ ?_))
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).differentiableAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).differentiableAt
    · rw [Subsingleton.elim j 0]; exact differentiableAt_const 0
  have hg_pos : 0 < dotProduct (gVec (circularCylinderChart R ξ).ofLp)
      (gVec (circularCylinderChart R ξ).ofLp) := by
    have hsq : dotProduct (gVec (circularCylinderChart R ξ).ofLp)
        (gVec (circularCylinderChart R ξ).ofLp) = R ^ 2 := by
      simp only [gVec, circularCylinderChart_apply_zero, circularCylinderChart_apply_one,
        dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
    rw [hsq]; positivity
  have hdot_d : DifferentiableAt ℝ (fun x ↦ dotProduct (gVec x) (gVec x))
      (circularCylinderChart R ξ).ofLp := by
    have hfn : (fun x ↦ dotProduct (gVec x) (gVec x)) =
        fun x ↦ ∑ i : Fin 3, gVec x i * gVec x i := rfl
    rw [hfn]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.mp hg_diff i).mul (differentiableAt_pi.mp hg_diff i)
  have hfn_n : circularCylinderNormalField =
      fun x ↦ (Real.sqrt (dotProduct (gVec x) (gVec x)))⁻¹ • gVec x := rfl
  rw [hfn_n]
  exact ((hdot_d.sqrt hg_pos.ne').inv (Real.sqrt_pos.mpr hg_pos).ne').smul hg_diff

/-- **Closed circular cylinder `IsCompactOrientedC2Surface` constructor** (periodic seam at
`θ = 0, 2π`): for `R > 0` and `z₁ < z₂`, the closed circular cylinder of radius `R` and height
`[z₁, z₂]` is a compact oriented `C²` surface whose boundary consists of the top and bottom
circular rims `{z = z₂}` and `{z = z₁}` with outward conormals `±e₂`. -/
theorem isCompactOrientedC2Surface_circularCylinder {R z₁ z₂ : ℝ} (hR : 0 < R) (hz : z₁ < z₂) :
    IsCompactOrientedC2Surface
      (WithLp.ofLp '' (circularCylinderChart R '' closedParamBox ![0, z₁] ![2 * Real.pi, z₂]))
      (WithLp.ofLp ''
        (circularCylinderChart R '' periodic0ParamBoxBdry ![0, z₁] ![2 * Real.pi, z₂]))
      circularCylinderNormalField
      (circularCylinderBdryConormal z₂) := by
  have hlt : ∀ α : Fin 2, (![0, z₁] : Fin 2 → ℝ) α < (![2 * Real.pi, z₂] : Fin 2 → ℝ) α := by
    intro α; fin_cases α
    · simp [Real.pi_pos]
    · simpa using hz
  have hσ : ContDiffOn ℝ 2 (circularCylinderChart R) univ :=
    contDiffOn_toLp3_coords
      (contDiff_const.mul (Real.contDiff_cos.comp (proj2 0).contDiff)).contDiffOn
      (contDiff_const.mul (Real.contDiff_sin.comp (proj2 0).contDiff)).contDiffOn
      (proj2 1).contDiff.contDiffOn
  have hnc : ∀ ξ ∈ (univ : Set ℝ²),
      ParametricSurface.normalCross (circularCylinderChart R) ξ ≠ 0 := fun ξ _ ↦ by
    rw [← norm_ne_zero_iff, norm_normalCross_circularCylinderChart hR]; exact hR.ne'
  have hinj : InjOn (circularCylinderChart R)
      {ξ : ℝ² | ξ 0 ∈ Ico 0 (2 * Real.pi) ∧ ξ 1 ∈ Icc z₁ z₂} := by
    rintro ξ₁ ⟨⟨hθ₁_0, hθ₁_2pi⟩, -⟩ ξ₂ ⟨⟨hθ₂_0, hθ₂_2pi⟩, -⟩ heq
    have hc0 : R * Real.cos (ξ₁ 0) = R * Real.cos (ξ₂ 0) := congrArg (fun v : ℝ³ ↦ v 0) heq
    have hc1 : R * Real.sin (ξ₁ 0) = R * Real.sin (ξ₂ 0) := congrArg (fun v : ℝ³ ↦ v 1) heq
    have hc2 : ξ₁ 1 = ξ₂ 1 := congrArg (fun v : ℝ³ ↦ v 2) heq
    have hcos_eq : Real.cos (ξ₁ 0) = Real.cos (ξ₂ 0) := mul_left_cancel₀ hR.ne' hc0
    have hsin_eq : Real.sin (ξ₁ 0) = Real.sin (ξ₂ 0) := mul_left_cancel₀ hR.ne' hc1
    have hcos_sub : Real.cos (ξ₁ 0 - ξ₂ 0) = 1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq]
      nlinarith [Real.cos_sq_add_sin_sq (ξ₂ 0)]
    have hθ_eq : ξ₁ 0 = ξ₂ 0 :=
      sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos_sub)
    ext α; fin_cases α
    · exact hθ_eq
    · exact hc2
  have hseam_pt : ∀ t ∈ Icc z₁ z₂,
      circularCylinderChart R (toLp 2 ![2 * Real.pi, t]) =
        circularCylinderChart R (toLp 2 ![0, t]) := by
    intro t _
    ext k; fin_cases k <;> simp [circularCylinderChart, Real.cos_two_pi, Real.sin_two_pi]
  have hseam_tan0 : ∀ t ∈ Ioo z₁ z₂,
      ParametricSurface.paramTangent (circularCylinderChart R) (toLp 2 ![2 * Real.pi, t]) 0 =
        ParametricSurface.paramTangent (circularCylinderChart R) (toLp 2 ![0, t]) 0 := by
    intro t _
    rw [paramTangent_circularCylinderChart, paramTangent_circularCylinderChart]
    ext k; fin_cases k <;> simp [Real.cos_two_pi, Real.sin_two_pi]
  have hseam_tan1 : ∀ t ∈ Ioo z₁ z₂,
      ParametricSurface.paramTangent (circularCylinderChart R) (toLp 2 ![2 * Real.pi, t]) 1 =
        ParametricSurface.paramTangent (circularCylinderChart R) (toLp 2 ![0, t]) 1 := by
    intro t _
    rw [paramTangent_circularCylinderChart, paramTangent_circularCylinderChart]; rfl
  have hunit_cyl : ∀ ξ : ℝ²,
      (ParametricSurface.unitNormal (circularCylinderChart R) ξ).ofLp =
        ![Real.cos (ξ 0), Real.sin (ξ 0), 0] := by
    intro ξ
    rw [ParametricSurface.unitNormal_def, norm_normalCross_circularCylinderChart hR,
      normalCross_circularCylinderChart]
    ext k; fin_cases k
    · change R⁻¹ * (R * Real.cos (ξ 0)) = Real.cos (ξ 0); field_simp [hR.ne']
    · change R⁻¹ * (R * Real.sin (ξ 0)) = Real.sin (ξ 0); field_simp [hR.ne']
    · simp
  have hn_eq : ∀ ξ ∈ (univ : Set ℝ²),
      circularCylinderNormalField (circularCylinderChart R ξ).ofLp =
        (ParametricSurface.unitNormal (circularCylinderChart R) ξ).ofLp := by
    intro ξ _
    rw [hunit_cyl, circularCylinderNormalField, implicitUnitNormal_def]
    have hdot : dotProduct
        ![(circularCylinderChart R ξ).ofLp 0, (circularCylinderChart R ξ).ofLp 1, 0]
        ![(circularCylinderChart R ξ).ofLp 0, (circularCylinderChart R ξ).ofLp 1, 0] = R ^ 2 := by
      simp only [circularCylinderChart_apply_zero, circularCylinderChart_apply_one, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
    rw [hdot, Real.sqrt_sq hR.le]
    ext k; fin_cases k
    · change R⁻¹ * (R * Real.cos (ξ 0)) = Real.cos (ξ 0); field_simp [hR.ne']
    · change R⁻¹ * (R * Real.sin (ξ 0)) = Real.sin (ξ 0); field_simp [hR.ne']
    · simp
  have hn_diff : ∀ ξ ∈ openParamBox ![0, z₁] ![2 * Real.pi, z₂],
      DifferentiableAt ℝ circularCylinderNormalField (circularCylinderChart R ξ).ofLp :=
    fun ξ _ ↦ differentiableAt_circularCylinderNormalField hR ξ
  have hnorm_t0_cyl : ∀ ξ : ℝ²,
      ‖ParametricSurface.paramTangent (circularCylinderChart R) ξ 0‖ = R := fun ξ ↦ by
    rw [paramTangent_circularCylinderChart]; simp only [↓reduceIte]
    refine sq_eq_sq₀ (norm_nonneg _) hR.le |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-R * Real.sin (ξ 0)) ^ 2 + (R * Real.cos (ξ 0)) ^ 2 + 0 ^ 2 = R ^ 2
    nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
  have hnb_top : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      circularCylinderBdryConormal z₂
          (circularCylinderChart R (boxSideParam ![0, z₁] ![2 * Real.pi, z₂] 2 t)).ofLp =
        boxSideConormal (circularCylinderChart R) 2
          (boxSideParam ![0, z₁] ![2 * Real.pi, z₂] 2 t) := by
    intro t _
    let ξ := boxSideParam ![0, z₁] ![2 * Real.pi, z₂] 2 t
    have hc_top : circularCylinderBdryConormal z₂ (circularCylinderChart R ξ).ofLp =
        ![0, 0, 1] := by simp [circularCylinderBdryConormal, ξ]
    rw [hc_top, boxSideConormal_two, hunit_cyl, hnorm_t0_cyl ξ,
      paramTangent_circularCylinderChart, conormal_def]
    simp only [↓reduceIte]
    ext k; fin_cases k
    · simp [cross_apply]
    · simp [cross_apply]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, cross_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hR.ne']
      nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
  have hnb_bot : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      circularCylinderBdryConormal z₂
          (circularCylinderChart R (boxSideParam ![0, z₁] ![2 * Real.pi, z₂] 3 t)).ofLp =
        boxSideConormal (circularCylinderChart R) 3
          (boxSideParam ![0, z₁] ![2 * Real.pi, z₂] 3 t) := by
    intro t _
    let ξ := boxSideParam ![0, z₁] ![2 * Real.pi, z₂] 3 t
    have hc_bot : circularCylinderBdryConormal z₂ (circularCylinderChart R ξ).ofLp =
        ![0, 0, -1] := by simp [circularCylinderBdryConormal, ξ, hz.ne]
    rw [hc_bot, boxSideConormal_three, hunit_cyl, hnorm_t0_cyl ξ,
      paramTangent_circularCylinderChart, conormal_def]
    simp only [↓reduceIte]
    ext k; fin_cases k
    · simp [cross_apply]
    · simp [cross_apply]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, cross_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hR.ne']
      nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
  exact isCompactOrientedC2Surface_periodic0Patch hlt isOpen_univ (subset_univ _) hσ hnc
    (by simpa using hinj) hseam_pt hseam_tan0 hseam_tan1 hn_eq hn_diff hnb_top hnb_bot

/-- Upper unit-sphere Monge height function `h_𝕊²(ξ) = √(1 - ξ₀² - ξ₁²)` on the open unit disk
`{ξ : ℝ² | ξ 0 ^ 2 + ξ 1 ^ 2 < 1}`. -/
def upperSphereHeight (ξ : ℝ²) : ℝ := Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2)

theorem upperSphereHeight_def (ξ : ℝ²) :
    upperSphereHeight ξ = Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2) := rfl

/-- Upper unit-sphere Monge patch chart `σ_𝕊²(ξ) = (ξ₀, ξ₁, √(1 - ξ₀² - ξ₁²))`. -/
def upperSphereGraphChart : ℝ² → ℝ³ := mongeGraphChart upperSphereHeight

theorem upperSphereGraphChart_def :
    upperSphereGraphChart = mongeGraphChart upperSphereHeight := rfl

/-- Every point on `upperSphereGraphChart ξ` with `ξ 0 ^ 2 + ξ 1 ^ 2 < 1` lies on the unit sphere
`IsUnitNormal (upperSphereGraphChart ξ).ofLp`. -/
theorem isUnitNormal_upperSphereGraphChart {ξ : ℝ²} (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 < 1) :
    IsUnitNormal (upperSphereGraphChart ξ).ofLp := by
  have hpos : 0 ≤ 1 - ξ 0 ^ 2 - ξ 1 ^ 2 := by linarith
  rw [isUnitNormal_def, dotProduct, Fin.sum_univ_three, upperSphereGraphChart_def]
  simp only [mongeGraphChart_apply_zero, mongeGraphChart_apply_one, mongeGraphChart_apply_two,
    upperSphereHeight_def]
  have hsq : Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2) * Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2) =
      1 - ξ 0 ^ 2 - ξ 1 ^ 2 := Real.mul_self_sqrt hpos
  nlinarith

/-- On the open unit disk `ξ 0 ^ 2 + ξ 1 ^ 2 < 1`, the outward unit normal of
`upperSphereGraphChart` coincides with `sphereUnitNormal`. -/
theorem sphereUnitNormal_upperSphereGraphChart {ξ : ℝ²} (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 < 1) :
    sphereUnitNormal (upperSphereGraphChart ξ).ofLp =
      (ParametricSurface.unitNormal upperSphereGraphChart ξ).ofLp := by
  have hpos : 0 < 1 - ξ 0 ^ 2 - ξ 1 ^ 2 := by linarith
  have hrad : HasFDerivAt (fun q : ℝ² ↦ 1 - q 0 ^ 2 - q 1 ^ 2)
      ((-2 * ξ 0) • proj2 0 + (-2 * ξ 1) • proj2 1) ξ := by
    have h0 : HasFDerivAt (fun q : ℝ² ↦ q 0 ^ 2) ((2 * ξ 0) • proj2 0) ξ := by
      refine (((proj2 0).hasFDerivAt (x := ξ)).pow 2).congr_fderiv ?_
      ext v; simp [proj2]
    have h1 : HasFDerivAt (fun q : ℝ² ↦ q 1 ^ 2) ((2 * ξ 1) • proj2 1) ξ := by
      refine (((proj2 1).hasFDerivAt (x := ξ)).pow 2).congr_fderiv ?_
      ext v; simp [proj2]
    refine (((hasFDerivAt_const (1 : ℝ) ξ).sub h0).sub h1).congr_fderiv ?_
    ext v; simp [proj2]; ring
  have hh_fderiv : HasFDerivAt upperSphereHeight
      ((1 / (2 * Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2))) •
        ((-2 * ξ 0) • proj2 0 + (-2 * ξ 1) • proj2 1)) ξ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt ξ hrad
  have hsq_pos : 0 < Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2) := Real.sqrt_pos.mpr hpos
  have hpd0 : Curvilinear.partialDeriv 0 upperSphereHeight ξ =
      -ξ 0 / Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2) := by
    have hlin0 : (((-2 * ξ 0) • proj2 0 + (-2 * ξ 1) • proj2 1)
        (EuclideanSpace.single 0 1)) = -2 * ξ 0 := by simp [proj2]
    rw [Curvilinear.partialDeriv_eq_fderiv, hh_fderiv.fderiv, smul_apply, hlin0, smul_eq_mul]
    field_simp [hsq_pos.ne']
  have hpd1 : Curvilinear.partialDeriv 1 upperSphereHeight ξ =
      -ξ 1 / Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2) := by
    have hlin1 : (((-2 * ξ 0) • proj2 0 + (-2 * ξ 1) • proj2 1)
        (EuclideanSpace.single 1 1)) = -2 * ξ 1 := by simp [proj2]
    rw [Curvilinear.partialDeriv_eq_fderiv, hh_fderiv.fderiv, smul_apply, hlin1, smul_eq_mul]
    field_simp [hsq_pos.ne']
  have hnc_eq : ParametricSurface.normalCross upperSphereGraphChart ξ =
      (Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2))⁻¹ • upperSphereGraphChart ξ := by
    rw [upperSphereGraphChart_def, normalCross_mongeGraphChart hh_fderiv.differentiableAt,
      hpd0, hpd1, mongeGraphChart_def, upperSphereHeight_def]
    ext k; fin_cases k
    · change -(-ξ 0 / √(1 - ξ 0 ^ 2 - ξ 1 ^ 2)) = (√(1 - ξ 0 ^ 2 - ξ 1 ^ 2))⁻¹ * ξ 0
      field_simp [hsq_pos.ne']
    · change -(-ξ 1 / √(1 - ξ 0 ^ 2 - ξ 1 ^ 2)) = (√(1 - ξ 0 ^ 2 - ξ 1 ^ 2))⁻¹ * ξ 1
      field_simp [hsq_pos.ne']
    · change (1 : ℝ) = (√(1 - ξ 0 ^ 2 - ξ 1 ^ 2))⁻¹ * √(1 - ξ 0 ^ 2 - ξ 1 ^ 2)
      exact (inv_mul_cancel₀ hsq_pos.ne').symm
  have hnorm_chart : ‖upperSphereGraphChart ξ‖ = 1 := by
    have hu := isUnitNormal_upperSphereGraphChart hξ
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      hu.dotProduct_self, one_pow]
  have hnorm_nc : ‖ParametricSurface.normalCross upperSphereGraphChart ξ‖ =
      (Real.sqrt (1 - ξ 0 ^ 2 - ξ 1 ^ 2))⁻¹ := by
    rw [hnc_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), hnorm_chart, mul_one]
  rw [sphereUnitNormal_eq_self (isUnitNormal_upperSphereGraphChart hξ),
    ParametricSurface.unitNormal_def, hnorm_nc, hnc_eq, smul_smul,
    inv_inv, mul_inv_cancel₀ hsq_pos.ne', one_smul]

/-- **Upper unit-sphere patch `IsCompactOrientedC2Surface` constructor**: for any closed rectangle
`closedParamBox a b` (`a 0 < b 0`, `a 1 < b 1`) contained in the open unit disk
`{ξ : ℝ² | ξ 0 ^ 2 + ξ 1 ^ 2 < 1}`, its spherical graph on `𝕊²` with `sphereUnitNormal` is a
compact oriented `C²` surface. -/
theorem isCompactOrientedC2Surface_upperSpherePatch {a b : Fin 2 → ℝ}
    (hlt : ∀ α, a α < b α)
    (hdisk : ∀ ξ ∈ closedParamBox a b, ξ 0 ^ 2 + ξ 1 ^ 2 < 1) :
    IsCompactOrientedC2Surface
      (WithLp.ofLp '' (upperSphereGraphChart '' closedParamBox a b))
      (WithLp.ofLp '' (upperSphereGraphChart '' closedParamBoxBdry a b))
      sphereUnitNormal
      (mongeGraphBdryConormal upperSphereHeight a b) := by
  let U : Set ℝ² := {ξ : ℝ² | ξ 0 ^ 2 + ξ 1 ^ 2 < 1}
  have hU : IsOpen U :=
    isOpen_lt (((proj2 0).continuous.pow 2).add ((proj2 1).continuous.pow 2)) continuous_const
  have hh3 : ContDiffOn ℝ 3 upperSphereHeight U := fun ξ hξ ↦ by
    have hpos : 0 < 1 - ξ 0 ^ 2 - ξ 1 ^ 2 := by rw [mem_ofPred_eq] at hξ; linarith
    exact (((contDiffAt_const.sub ((proj2 0).contDiff.contDiffAt.pow 2)).sub
      ((proj2 1).contDiff.contDiffAt.pow 2)).sqrt hpos.ne').contDiffWithinAt
  have hh1 : ContDiffOn ℝ 1 upperSphereHeight U := hh3.of_le (by norm_num)
  have hσ : ContDiffOn ℝ 2 upperSphereGraphChart U :=
    contDiffOn_toLp3_coords (proj2 0).contDiff.contDiffOn (proj2 1).contDiff.contDiffOn
      (hh3.of_le (by norm_num))
  have hnc : ∀ ξ ∈ U, ParametricSurface.normalCross upperSphereGraphChart ξ ≠ 0 := fun ξ hξ ↦
    normalCross_mongeGraphChart_ne_zero
      ((hh1.contDiffAt (hU.mem_nhds hξ)).differentiableAt one_ne_zero)
  have hinj : InjOn upperSphereGraphChart (closedParamBox a b) := by
    intro ξ₁ _ ξ₂ _ heq
    ext α; fin_cases α
    · exact congrArg (fun v : ℝ³ ↦ v 0) heq
    · exact congrArg (fun v : ℝ³ ↦ v 1) heq
  have hn_eq : ∀ ξ ∈ U,
      sphereUnitNormal (upperSphereGraphChart ξ).ofLp =
        (ParametricSurface.unitNormal upperSphereGraphChart ξ).ofLp :=
    fun ξ hξ ↦ sphereUnitNormal_upperSphereGraphChart hξ
  have hn_diff : ∀ ξ ∈ openParamBox a b,
      DifferentiableAt ℝ sphereUnitNormal (upperSphereGraphChart ξ).ofLp := fun ξ hξ ↦
    differentiableAt_sphereUnitNormal
      (isUnitNormal_upperSphereGraphChart
        (hdisk ξ (openParamBox_subset_closedParamBox a b hξ))).ne_zero
  have hnb_eq : ∀ (s : Fin 4), ∀ t ∈ Ioo (boxSideLower a s) (boxSideUpper b s),
      mongeGraphBdryConormal upperSphereHeight a b
          (upperSphereGraphChart (boxSideParam a b s t)).ofLp =
        boxSideConormal upperSphereGraphChart s (boxSideParam a b s t) := by
    intro s t ht
    fin_cases s
    · simp [mongeGraphBdryConormal, upperSphereGraphChart_def]
    · have hne : a 0 ≠ b 0 := (hlt 0).ne
      simp [mongeGraphBdryConormal, upperSphereGraphChart_def, hne]
    · have hne1 : t ≠ b 0 := ht.2.ne
      have hne2 : t ≠ a 0 := ht.1.ne'
      simp [mongeGraphBdryConormal, upperSphereGraphChart_def, hne1, hne2]
    · have hne1 : t ≠ b 0 := ht.2.ne
      have hne2 : t ≠ a 0 := ht.1.ne'
      have hne3 : a 1 ≠ b 1 := (hlt 1).ne
      simp [mongeGraphBdryConormal, upperSphereGraphChart_def, hne1, hne2, hne3]
  exact isCompactOrientedC2Surface_singlePatch hlt hU hdisk hσ hnc hinj hn_eq hn_diff hnb_eq

end CurvedConstructors

end TangentialCalculus

end
