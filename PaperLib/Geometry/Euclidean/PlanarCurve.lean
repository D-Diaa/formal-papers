module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Rotations, Frenet Frame, Signed Curvature, Evolute, and Three-Point Curvature Limit

Differential geometry of smooth curves in the oriented Euclidean plane `EuclideanSpace ℝ (Fin 2)`:
quarter-turn isometry `rot90LI`/`rot90CLM`, standard orientation `stdPlanarOrientation`, rotation
family `planarRot` bridged to `Orientation.rotation` with derivative formulas, Frenet frame and
Frenet–Serret equations, signed/unsigned curvature, evolute, direct-isometry and reparametrization
invariance, tangent-angle derivative formula, three-point area/chord curvature limit, and circle
and line witnesses.

## Main declarations

* `EuclideanGeometry.rot90LI`, `EuclideanGeometry.rot90CLM`,
  `EuclideanGeometry.stdPlanarOrientation`, `EuclideanGeometry.planarRot`,
  `EuclideanGeometry.hasDerivAt_planarRot_apply`, `EuclideanGeometry.hasDerivAt_planarRot_clm`,
  `EuclideanGeometry.hasDerivAt_planarRot_symm_clm`.
* `EuclideanGeometry.planarUnitTangent`, `EuclideanGeometry.planarUnitNormal`,
  `EuclideanGeometry.planarSignedCurvature`, `EuclideanGeometry.planarCurvature`,
  `EuclideanGeometry.planarEvolute`, `EuclideanGeometry.hasDerivAt_planarUnitTangent`,
  `EuclideanGeometry.hasDerivAt_planarUnitNormal`.
* `EuclideanGeometry.planarSignedCurvature_const_add_planarRot`,
  `EuclideanGeometry.planarEvolute_const_add_planarRot`,
  `EuclideanGeometry.planarSignedCurvature_comp_of_pos`,
  `EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm`,
  `EuclideanGeometry.tendsto_threePoint_curvature`.
* `EuclideanGeometry.planarSignedCurvature_circle`, `EuclideanGeometry.planarEvolute_circle`,
  `EuclideanGeometry.planarSignedCurvature_line`.
-/

public section

open Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

/-! ### Section 1: Quarter-Turn Isometry, Standard Orientation, and Planar Rotations -/

section PlanarRotations

@[simp]
theorem rot90_zero : rot90 0 = 0 := by ext i; fin_cases i <;> simp

@[simp]
theorem rot90_neg (v : EuclideanSpace ℝ (Fin 2)) : rot90 (-v) = -rot90 v := by
  ext i; fin_cases i <;> simp

theorem rot90_sub (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u - v) = rot90 u - rot90 v := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]

/-- Counterclockwise $90^\circ$ rotation on `EuclideanSpace ℝ (Fin 2)` bundled as a linear
isometry equivalence. -/
noncomputable def rot90LI : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot90
  invFun v := -rot90 v
  map_add' := rot90_add
  map_smul' := rot90_smul
  left_inv v := by simp
  right_inv v := by simp
  norm_map' := norm_rot90

@[simp, grind =]
theorem rot90LI_apply (v : EuclideanSpace ℝ (Fin 2)) : rot90LI v = rot90 v := by rfl

@[simp, grind =]
theorem rot90LI_symm_apply (v : EuclideanSpace ℝ (Fin 2)) : rot90LI.symm v = -rot90 v := by rfl

/-- Counterclockwise $90^\circ$ rotation on `EuclideanSpace ℝ (Fin 2)` bundled as a continuous
linear map. -/
noncomputable def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rot90LI.toContinuousLinearMap

/-- Definitional unfolding of `EuclideanGeometry.rot90CLM`. -/
theorem rot90CLM_def : rot90CLM = rot90LI.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem rot90CLM_apply (v : EuclideanSpace ℝ (Fin 2)) : rot90CLM v = rot90 v := by rfl

/-- The standard orientation on `EuclideanSpace ℝ (Fin 2)` determined by the canonical orthonormal
basis `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
noncomputable def stdPlanarOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- Definitional unfolding of `EuclideanGeometry.stdPlanarOrientation`. -/
theorem stdPlanarOrientation_def :
    stdPlanarOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by rfl

/-- The area form of `stdPlanarOrientation` coincides with `planarCross`. -/
@[simp]
theorem stdPlanarOrientation_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlanarOrientation.areaForm u v = planarCross u v := by
  rw [Orientation.areaForm_to_volumeForm,
    stdPlanarOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two, planarCross_def]
  simp [EuclideanSpace.basisFun_toBasis, Module.Basis.toMatrix_apply, mul_comm]

/-- The right-angle rotation of `stdPlanarOrientation` coincides with `rot90LI`. -/
@[simp]
theorem stdPlanarOrientation_rightAngleRotation :
    stdPlanarOrientation.rightAngleRotation = rot90LI := by
  apply LinearIsometryEquiv.ext; intro v
  apply ext_inner_right ℝ; intro w
  rw [Orientation.inner_rightAngleRotation_left, stdPlanarOrientation_areaForm,
    planarCross_eq_inner_rot90, rot90LI_apply]

theorem stdPlanarOrientation_rightAngleRotation_apply (v : EuclideanSpace ℝ (Fin 2)) :
    stdPlanarOrientation.rightAngleRotation v = rot90 v := by simp

/-- Counterclockwise rotation by angle `φ : ℝ` on `EuclideanSpace ℝ (Fin 2)`, defined directly via
`stdPlanarOrientation.rotation`. -/
noncomputable def planarRot (φ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  stdPlanarOrientation.rotation (φ : Real.Angle)

/-- Definitional unfolding of `EuclideanGeometry.planarRot`. -/
theorem planarRot_def (φ : ℝ) : planarRot φ = stdPlanarOrientation.rotation (φ : Real.Angle) := by
  rfl

/-- Trigonometric frame formula `planarRot φ v = cos φ • v + sin φ • rot90 v`. -/
theorem planarRot_apply (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ v = Real.cos φ • v + Real.sin φ • rot90 v := by
  rw [planarRot_def, Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    stdPlanarOrientation_rightAngleRotation_apply]

@[simp, grind =]
theorem planarRot_apply_zero (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ v 0 = Real.cos φ * v 0 - Real.sin φ * v 1 := by
  rw [planarRot_apply]; simp [sub_eq_add_neg]

@[simp, grind =]
theorem planarRot_apply_one (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ v 1 = Real.sin φ * v 0 + Real.cos φ * v 1 := by
  rw [planarRot_apply]; simp [add_comm]

@[simp]
theorem planarRot_zero : planarRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [planarRot_def, Real.Angle.coe_zero, Orientation.rotation_zero]

@[simp]
theorem planarRot_pi : planarRot π = LinearIsometryEquiv.neg ℝ := by
  rw [planarRot_def, Orientation.rotation_pi]

@[simp]
theorem planarRot_pi_div_two : planarRot (π / 2) = rot90LI := by
  rw [planarRot_def, Orientation.rotation_pi_div_two, stdPlanarOrientation_rightAngleRotation]

theorem planarRot_add (φ ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (φ + ψ) v = planarRot φ (planarRot ψ v) := by
  rw [planarRot_def, planarRot_def, planarRot_def, Real.Angle.coe_add,
    Orientation.rotation_rotation]

@[simp]
theorem planarRot_trans (φ ψ : ℝ) : (planarRot φ).trans (planarRot ψ) = planarRot (ψ + φ) := by
  rw [planarRot_def, planarRot_def, planarRot_def, Real.Angle.coe_add, Orientation.rotation_trans]

@[simp]
theorem planarRot_symm (φ : ℝ) : (planarRot φ).symm = planarRot (-φ) := by
  rw [planarRot_def, planarRot_def, Real.Angle.coe_neg, Orientation.rotation_symm]

theorem planarRot_neg (φ : ℝ) : planarRot (-φ) = (planarRot φ).symm := (planarRot_symm φ).symm

theorem planarRot_comm (φ ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ (planarRot ψ v) = planarRot ψ (planarRot φ v) := by
  rw [← planarRot_add, add_comm, planarRot_add]

theorem planarRot_rot90 (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ (rot90 v) = rot90 (planarRot φ v) := by simpa using planarRot_comm φ (π / 2) v

@[simp]
theorem planarCross_planarRot (φ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (planarRot φ u) (planarRot φ v) = planarCross u v := by
  rw [← stdPlanarOrientation_areaForm, ← stdPlanarOrientation_areaForm, planarRot_def]
  exact stdPlanarOrientation.areaForm_comp_linearIsometryEquiv
    (stdPlanarOrientation.rotation (φ : Real.Angle)) (by simp) u v

/-- Decomposition of `(planarRot φ).toContinuousLinearMap` in terms of `id` and `rot90CLM`. -/
theorem planarRot_toContinuousLinearMap (φ : ℝ) :
    (planarRot φ).toContinuousLinearMap =
      Real.cos φ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        Real.sin φ • rot90CLM := by
  apply ContinuousLinearMap.ext; intro v; simp [planarRot_apply]

/-- Derivative of `φ ↦ planarRot φ v` equals `rot90 (planarRot φ₀ v)`. -/
theorem hasDerivAt_planarRot_apply (φ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun φ ↦ planarRot φ v) (rot90 (planarRot φ₀ v)) φ₀ := by
  rw [show (fun φ ↦ planarRot φ v) = fun φ ↦ Real.cos φ • v + Real.sin φ • rot90 v from
    funext fun φ ↦ planarRot_apply φ v]
  convert ((Real.hasDerivAt_cos φ₀).smul_const v).add
    ((Real.hasDerivAt_sin φ₀).smul_const (rot90 v)) using 1
  rw [planarRot_apply, rot90_add, rot90_smul, rot90_smul, rot90_rot90, smul_neg, ← neg_smul,
    add_comm]

theorem deriv_planarRot_apply (φ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun φ ↦ planarRot φ v) φ₀ = rot90 (planarRot φ₀ v) :=
  (hasDerivAt_planarRot_apply φ₀ v).deriv

/-- Derivative of `φ ↦ (planarRot φ).toContinuousLinearMap` equals
`rot90CLM.comp (planarRot φ₀).toContinuousLinearMap`. -/
theorem hasDerivAt_planarRot_clm (φ₀ : ℝ) :
    HasDerivAt (fun φ ↦ (planarRot φ).toContinuousLinearMap)
      (rot90CLM.comp (planarRot φ₀).toContinuousLinearMap) φ₀ := by
  rw [show (fun φ ↦ (planarRot φ).toContinuousLinearMap) =
      fun φ ↦ Real.cos φ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        Real.sin φ • rot90CLM from funext planarRot_toContinuousLinearMap]
  convert ((Real.hasDerivAt_cos φ₀).smul_const
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).add
    ((Real.hasDerivAt_sin φ₀).smul_const rot90CLM) using 1
  apply ContinuousLinearMap.ext; intro v
  change rot90 (planarRot φ₀ v) = (-Real.sin φ₀) • v + Real.cos φ₀ • rot90 v
  rw [planarRot_apply, rot90_add, rot90_smul, rot90_smul, rot90_rot90, smul_neg, ← neg_smul,
    add_comm]

theorem deriv_planarRot_clm (φ₀ : ℝ) :
    deriv (fun φ ↦ (planarRot φ).toContinuousLinearMap) φ₀ =
      rot90CLM.comp (planarRot φ₀).toContinuousLinearMap := (hasDerivAt_planarRot_clm φ₀).deriv

/-- Derivative of `φ ↦ (planarRot φ).symm.toContinuousLinearMap` equals
`-(rot90CLM.comp (planarRot φ₀).symm.toContinuousLinearMap)`. -/
theorem hasDerivAt_planarRot_symm_clm (φ₀ : ℝ) :
    HasDerivAt (fun φ ↦ (planarRot φ).symm.toContinuousLinearMap)
      (-(rot90CLM.comp (planarRot φ₀).symm.toContinuousLinearMap)) φ₀ := by
  rw [show (fun φ ↦ (planarRot φ).symm.toContinuousLinearMap) =
      (fun φ ↦ (planarRot φ).toContinuousLinearMap) ∘ Neg.neg from
    funext fun φ ↦ by simp [Function.comp_apply]]
  simpa [planarRot_symm] using (hasDerivAt_planarRot_clm (-φ₀)).scomp φ₀ (hasDerivAt_neg φ₀)

theorem deriv_planarRot_symm_clm (φ₀ : ℝ) :
    deriv (fun φ ↦ (planarRot φ).symm.toContinuousLinearMap) φ₀ =
      -(rot90CLM.comp (planarRot φ₀).symm.toContinuousLinearMap) :=
  (hasDerivAt_planarRot_symm_clm φ₀).deriv

end PlanarRotations

/-! ### Section 2: Planar Curve Invariants and Frenet–Serret Equations -/

section PlanarFrenet

/-- The unit tangent vector `‖γ'(t)‖⁻¹ • γ'(t)` of a planar curve `γ` at parameter `t`. -/
noncomputable def planarUnitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := ‖deriv γ t‖⁻¹ • deriv γ t

/-- Definitional unfolding of `EuclideanGeometry.planarUnitTangent`. -/
theorem planarUnitTangent_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarUnitTangent γ t = ‖deriv γ t‖⁻¹ • deriv γ t := by rfl

/-- The unit normal vector `rot90 (planarUnitTangent γ t)` of a planar curve `γ` at `t`. -/
noncomputable def planarUnitNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := rot90 (planarUnitTangent γ t)

/-- Definitional unfolding of `EuclideanGeometry.planarUnitNormal`. -/
theorem planarUnitNormal_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarUnitNormal γ t = rot90 (planarUnitTangent γ t) := by rfl

/-- The signed curvature `planarCross (γ'(t)) (γ''(t)) / ‖γ'(t)‖ ^ 3` of a planar curve `γ` at
parameter `t`. -/
noncomputable def planarSignedCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  planarCross (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3

/-- Definitional unfolding of `EuclideanGeometry.planarSignedCurvature`. -/
theorem planarSignedCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature γ t =
      planarCross (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3 := by rfl

/-- The unsigned curvature `|planarSignedCurvature γ t|` of a planar curve `γ` at parameter `t`. -/
noncomputable def planarCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  |planarSignedCurvature γ t|

/-- Definitional unfolding of `EuclideanGeometry.planarCurvature`. -/
theorem planarCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarCurvature γ t = |planarSignedCurvature γ t| := by rfl

/-- The evolute (center of curvature) `γ(t) + κ(t)⁻¹ • N(t)` of a planar curve `γ` at `t`. -/
noncomputable def planarEvolute (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := γ t + (planarSignedCurvature γ t)⁻¹ • planarUnitNormal γ t

/-- Definitional unfolding of `EuclideanGeometry.planarEvolute`. -/
theorem planarEvolute_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarEvolute γ t = γ t + (planarSignedCurvature γ t)⁻¹ • planarUnitNormal γ t := by rfl

theorem norm_planarUnitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : deriv γ t ≠ 0) :
    ‖planarUnitTangent γ t‖ = 1 := by
  rw [planarUnitTangent_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_planarUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : deriv γ t ≠ 0) :
    ‖planarUnitNormal γ t‖ = 1 := by rw [planarUnitNormal_def, norm_rot90, norm_planarUnitTangent h]

@[simp]
theorem inner_planarUnitTangent_planarUnitNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪planarUnitTangent γ t, planarUnitNormal γ t⟫_ℝ = 0 := by
  rw [planarUnitNormal_def, inner_self_rot90]

@[simp]
theorem inner_planarUnitNormal_planarUnitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪planarUnitNormal γ t, planarUnitTangent γ t⟫_ℝ = 0 := by
  rw [planarUnitNormal_def, inner_rot90_self]

theorem planarCross_planarUnitTangent_planarUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : deriv γ t ≠ 0) : planarCross (planarUnitTangent γ t) (planarUnitNormal γ t) = 1 := by
  rw [planarUnitNormal_def, planarCross_self_rot90, norm_planarUnitTangent h, one_pow]

theorem deriv_eq_norm_smul_planarUnitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : deriv γ t ≠ 0) : deriv γ t = ‖deriv γ t‖ • planarUnitTangent γ t := by
  rw [planarUnitTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

theorem planarCurvature_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ planarCurvature γ t := abs_nonneg _

/-- Expressing signed curvature as the normal acceleration component divided by speed squared. -/
theorem planarSignedCurvature_eq_inner_planarUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : deriv γ t ≠ 0) :
    planarSignedCurvature γ t =
      ⟪planarUnitNormal γ t, deriv (deriv γ) t⟫_ℝ / ‖deriv γ t‖ ^ 2 := by
  have hs : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [planarSignedCurvature_def, planarCross_eq_inner_rot90, planarUnitNormal_def,
    planarUnitTangent_def, rot90_smul, real_inner_smul_left]
  field_simp [hs]

theorem planarUnitTangent_of_norm_deriv_eq_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : ‖deriv γ t‖ = 1) : planarUnitTangent γ t = deriv γ t := by
  rw [planarUnitTangent_def, h, inv_one, one_smul]

theorem planarSignedCurvature_of_norm_deriv_eq_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : ‖deriv γ t‖ = 1) :
    planarSignedCurvature γ t = planarCross (deriv γ t) (deriv (deriv γ) t) := by
  rw [planarSignedCurvature_def, h, one_pow, div_one]

/-- For a unit-speed `C²` curve near `t`, `planarCurvature γ t` equals `‖deriv (deriv γ) t‖`. -/
theorem planarCurvature_of_norm_deriv_eq_one_eventually {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    planarCurvature γ t = ‖deriv (deriv γ) t‖ := by
  have hunit_t : ‖deriv γ t‖ = 1 := hunit.self_of_nhds
  have hd2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hconst : (fun s ↦ ⟪deriv γ s, deriv γ s⟫_ℝ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun s hs ↦ by
      change ⟪deriv γ s, deriv γ s⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have hzero := (hd2.inner ℝ hd2).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst)
  have horth : ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0 := by
    have hcomm : ⟪deriv (deriv γ) t, deriv γ t⟫_ℝ = ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ :=
      real_inner_comm _ _
    linarith
  have hlag := planarCross_sq_add_inner_sq (deriv γ t) (deriv (deriv γ) t)
  rw [horth, hunit_t] at hlag
  rw [planarCurvature_def, planarSignedCurvature_of_norm_deriv_eq_one hunit_t,
    ← Real.sqrt_sq_eq_abs, show planarCross (deriv γ t) (deriv (deriv γ) t) ^ 2 =
      ‖deriv (deriv γ) t‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

/-- First planar Frenet–Serret equation: for a regular `C²` curve at `t`, the derivative of the
unit tangent vector is `(‖γ'(t)‖ * κ(t)) • N(t)`. -/
theorem hasDerivAt_planarUnitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hγ' : deriv γ t ≠ 0) :
    HasDerivAt (planarUnitTangent γ)
      ((‖deriv γ t‖ * planarSignedCurvature γ t) • planarUnitNormal γ t) t := by
  have hs : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr hγ'
  have hd2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hinner : HasDerivAt (fun s ↦ ⟪deriv γ s, deriv γ s⟫_ℝ)
      (2 * ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ) t := by
    convert hd2.inner ℝ hd2 using 1; rw [real_inner_comm (deriv (deriv γ) t) (deriv γ t)]; ring
  have hnorm : HasDerivAt (fun s ↦ ‖deriv γ s‖)
      (⟪deriv γ t, deriv (deriv γ) t⟫_ℝ / ‖deriv γ t‖) t := by
    have hsqrt := (Real.hasDerivAt_sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)).comp t
      hinner
    rw [show ((fun x ↦ Real.sqrt x) ∘ fun s ↦ ⟪deriv γ s, deriv γ s⟫_ℝ) =
        fun s ↦ ‖deriv γ s‖ from funext fun s ↦ by simp [Real.sqrt_sq (norm_nonneg _)]] at hsqrt
    convert hsqrt using 1
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hs.le]; field_simp [hs.ne']
  have hinv : HasDerivAt (fun s ↦ ‖deriv γ s‖⁻¹)
      (-(⟪deriv γ t, deriv (deriv γ) t⟫_ℝ / ‖deriv γ t‖ ^ 3)) t := by
    convert hnorm.inv hs.ne' using 1; field_simp [hs.ne']
  have hT : HasDerivAt (planarUnitTangent γ)
      (‖deriv γ t‖⁻¹ • deriv (deriv γ) t +
        (-(⟪deriv γ t, deriv (deriv γ) t⟫_ℝ / ‖deriv γ t‖ ^ 3)) • deriv γ t) t := hinv.smul hd2
  convert hT using 1
  set v := deriv γ t; set a := deriv (deriv γ) t; set s := ‖v‖
  set T := planarUnitTangent γ t; set N := planarUnitNormal γ t
  have hdecomp : a = ⟪a, T⟫_ℝ • T + ⟪a, N⟫_ℝ • N := by
    simpa only [N, planarUnitNormal_def] using
      eq_inner_smul_add_rot90_of_norm_eq_one (norm_planarUnitTangent hγ') a
  have hv : v = s • T := deriv_eq_norm_smul_planarUnitTangent hγ'
  have hdot : ⟪v, a⟫_ℝ = s * ⟪a, T⟫_ℝ := by
    conv_lhs => rw [hv]
    rw [real_inner_smul_left, real_inner_comm]
  have hκ : s * planarSignedCurvature γ t = s⁻¹ * ⟪a, N⟫_ℝ := by
    rw [planarSignedCurvature_eq_inner_planarUnitNormal hγ', real_inner_comm]
    change s * (⟪a, N⟫_ℝ / s ^ 2) = s⁻¹ * ⟪a, N⟫_ℝ; field_simp [hs.ne']
  rw [hκ, hdot]
  conv_rhs => arg 1; rw [hdecomp]
  conv_rhs => arg 2; rw [hv]
  rw [smul_add, smul_smul, smul_smul, smul_smul, add_right_comm, ← add_smul,
    show s⁻¹ * ⟪a, T⟫_ℝ + -(s * ⟪a, T⟫_ℝ / s ^ 3) * s = 0 by field_simp [hs.ne']; ring,
    zero_smul, zero_add]

/-- Second planar Frenet–Serret equation: for a regular `C²` curve at `t`, the derivative of the
unit normal vector is `-(‖γ'(t)‖ * κ(t)) • T(t)`. -/
theorem hasDerivAt_planarUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hγ' : deriv γ t ≠ 0) :
    HasDerivAt (planarUnitNormal γ)
      (-(‖deriv γ t‖ * planarSignedCurvature γ t) • planarUnitTangent γ t) t := by
  have hcomp := rot90CLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_planarUnitTangent hγ hγ')
  have hfun : (⇑rot90CLM ∘ planarUnitTangent γ) = planarUnitNormal γ := rfl
  rw [hfun] at hcomp
  simpa only [rot90CLM_apply, planarUnitNormal_def, rot90_smul, rot90_rot90, smul_neg, neg_smul]
    using hcomp

/-- Unit-speed first planar Frenet–Serret equation: `T'(t) = κ(t) • N(t)`. -/
theorem hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ‖deriv γ t‖ = 1) :
    HasDerivAt (planarUnitTangent γ) (planarSignedCurvature γ t • planarUnitNormal γ t) t := by
  simpa [hunit] using
    hasDerivAt_planarUnitTangent hγ (norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero))

/-- Unit-speed second planar Frenet–Serret equation: `N'(t) = -κ(t) • T(t)`. -/
theorem hasDerivAt_planarUnitNormal_of_norm_deriv_eq_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ‖deriv γ t‖ = 1) :
    HasDerivAt (planarUnitNormal γ) (-(planarSignedCurvature γ t) • planarUnitTangent γ t) t := by
  simpa [hunit] using
    hasDerivAt_planarUnitNormal hγ (norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero))

end PlanarFrenet

/-! ### Section 3: Rigid-Motion Invariance, Reparametrization, and Tangent-Angle Formula -/

section CurvatureInvariance

/-- Differentiation commutes with direct planar rigid motions unconditionally. -/
theorem deriv_const_add_planarRot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ c + planarRot θ (γ s)) t = planarRot θ (deriv γ t) := by
  by_cases hdiff : DifferentiableAt ℝ γ t
  · have h1 := (planarRot θ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    simpa using (h1.const_add c).deriv
  · have hndiff : ¬DifferentiableAt ℝ (fun s ↦ c + planarRot θ (γ s)) t := fun h ↦ hdiff <| by
      rw [show γ = fun s ↦ (planarRot θ).symm ((c + planarRot θ (γ s)) - c) from
        funext fun s ↦ by rw [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]]
      exact (planarRot θ).symm.toContinuousLinearMap.differentiableAt.comp t
        (h.sub (differentiableAt_const c))
    rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
      map_zero]

theorem planarUnitTangent_const_add_planarRot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarUnitTangent (fun s ↦ c + planarRot θ (γ s)) t =
      planarRot θ (planarUnitTangent γ t) := by
  rw [planarUnitTangent_def, planarUnitTangent_def, deriv_const_add_planarRot,
    LinearIsometryEquiv.norm_map, map_smul]

theorem planarUnitNormal_const_add_planarRot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarUnitNormal (fun s ↦ c + planarRot θ (γ s)) t = planarRot θ (planarUnitNormal γ t) := by
  rw [planarUnitNormal_def, planarUnitNormal_def, planarUnitTangent_const_add_planarRot,
    planarRot_rot90]

/-- Direct-isometry invariance of planar signed curvature. -/
theorem planarSignedCurvature_const_add_planarRot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (fun s ↦ c + planarRot θ (γ s)) t = planarSignedCurvature γ t := by
  have hd2 : deriv (deriv (fun s ↦ c + planarRot θ (γ s))) t = planarRot θ (deriv (deriv γ) t) := by
    rw [show deriv (fun s ↦ c + planarRot θ (γ s)) = fun s ↦ 0 + planarRot θ (deriv γ s) from
      funext fun s ↦ by rw [zero_add, deriv_const_add_planarRot], deriv_const_add_planarRot]
  rw [planarSignedCurvature_def, planarSignedCurvature_def, deriv_const_add_planarRot, hd2,
    planarCross_planarRot, LinearIsometryEquiv.norm_map]

/-- Direct-isometry invariance of unsigned planar curvature. -/
theorem planarCurvature_const_add_planarRot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarCurvature (fun s ↦ c + planarRot θ (γ s)) t = planarCurvature γ t := by
  rw [planarCurvature_def, planarCurvature_def, planarSignedCurvature_const_add_planarRot]

/-- Direct-isometry equivariance of the planar evolute. -/
theorem planarEvolute_const_add_planarRot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarEvolute (fun s ↦ c + planarRot θ (γ s)) t = c + planarRot θ (planarEvolute γ t) := by
  rw [planarEvolute_def, planarEvolute_def, planarSignedCurvature_const_add_planarRot,
    planarUnitNormal_const_add_planarRot, map_add, map_smul, add_assoc]

private lemma planarSignedCurvature_comp_of_ne {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ}
    {v s : ℝ} (hφ' : HasDerivAt φ v s) (hv : v ≠ 0) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) :
    planarSignedCurvature (γ ∘ φ) s = (v / |v|) * planarSignedCurvature γ (φ s) := by
  have hev : deriv (γ ∘ φ) =ᶠ[𝓝 s] fun u ↦ deriv φ u • deriv γ (φ u) := by
    filter_upwards [(hφ.eventually (by norm_num)).mono fun u hu ↦ hu.differentiableAt (by norm_num),
      hφ.continuousAt.eventually
        ((hγ.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num))]
      with u hφu hγu
    exact (hγu.hasDerivAt.scomp u hφu.hasDerivAt).deriv
  have hcomp : HasDerivAt (fun u ↦ deriv φ u • deriv γ (φ u))
      (deriv φ s • (v • deriv (deriv γ) (φ s)) + deriv (deriv φ) s • deriv γ (φ s)) s :=
    (((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).smul
      ((((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).scomp s
        hφ')
  have hd1 : deriv (γ ∘ φ) s = v • deriv γ (φ s) :=
    ((hγ.differentiableAt (by norm_num)).hasDerivAt.scomp s hφ').deriv
  have hd2 : deriv (deriv (γ ∘ φ)) s =
      (v ^ 2) • deriv (deriv γ) (φ s) + deriv (deriv φ) s • deriv γ (φ s) := by
    rw [hev.deriv_eq, hcomp.deriv, hφ'.deriv, smul_smul, sq]
  rw [planarSignedCurvature_def, planarSignedCurvature_def, hd1, hd2, planarCross_add_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_self, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [show v * (v ^ 2 * planarCross (deriv γ (φ s)) (deriv (deriv γ) (φ s))) =
      |v| ^ 2 * (v * planarCross (deriv γ (φ s)) (deriv (deriv γ) (φ s))) by
        linear_combination
          v * planarCross (deriv γ (φ s)) (deriv (deriv γ) (φ s)) * (sq_abs v).symm,
    show |v| ^ 3 * ‖deriv γ (φ s)‖ ^ 3 = |v| ^ 2 * (|v| * ‖deriv γ (φ s)‖ ^ 3) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 (abs_ne_zero.mpr hv)), mul_div_mul_comm]

/-- Positive reparametrization preserves the unit tangent vector. -/
theorem planarUnitTangent_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hγ : DifferentiableAt ℝ γ (φ s)) :
    planarUnitTangent (γ ∘ φ) s = planarUnitTangent γ (φ s) := by
  rw [planarUnitTangent_def, planarUnitTangent_def, (hγ.hasDerivAt.scomp s hφ').deriv, norm_smul,
    Real.norm_of_nonneg hv.le, mul_inv, smul_smul]
  congr 1; field_simp [hv.ne']

/-- Positive reparametrization preserves the unit normal vector. -/
theorem planarUnitNormal_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hγ : DifferentiableAt ℝ γ (φ s)) :
    planarUnitNormal (γ ∘ φ) s = planarUnitNormal γ (φ s) := by
  rw [planarUnitNormal_def, planarUnitNormal_def, planarUnitTangent_comp_of_pos hφ' hv hγ]

/-- Positive `C²` reparametrization invariance of planar signed curvature. -/
theorem planarSignedCurvature_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) :
    planarSignedCurvature (γ ∘ φ) s = planarSignedCurvature γ (φ s) := by
  rw [planarSignedCurvature_comp_of_ne hφ' hv.ne' hφ hγ, abs_of_pos hv, div_self hv.ne', one_mul]

/-- Positive `C²` reparametrization invariance of unsigned planar curvature. -/
theorem planarCurvature_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) : planarCurvature (γ ∘ φ) s = planarCurvature γ (φ s) := by
  rw [planarCurvature_def, planarCurvature_def, planarSignedCurvature_comp_of_pos hφ' hv hφ hγ]

/-- Positive `C²` reparametrization invariance of the planar evolute. -/
theorem planarEvolute_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) : planarEvolute (γ ∘ φ) s = planarEvolute γ (φ s) := by
  rw [planarEvolute_def, planarEvolute_def, Function.comp_apply,
    planarSignedCurvature_comp_of_pos hφ' hv hφ hγ,
    planarUnitNormal_comp_of_pos hφ' hv (hγ.differentiableAt (by norm_num))]

/-- Orientation-reversing `C²` reparametrization negates planar signed curvature. -/
theorem planarSignedCurvature_comp_of_neg {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : v < 0) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) :
    planarSignedCurvature (γ ∘ φ) s = -planarSignedCurvature γ (φ s) := by
  rw [planarSignedCurvature_comp_of_ne hφ' hv.ne hφ hγ, abs_of_neg hv, div_neg, div_self hv.ne,
    neg_one_mul]

/-- Tangent-angle derivative formula from a polar velocity representation
`deriv γ =ᶠ[𝓝 t] fun s ↦ r s • planarRot (θ s) u` with `0 < r t` and `u ≠ 0`. -/
theorem planarSignedCurvature_eq_deriv_angle_div_norm {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {r θ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hvel : deriv γ =ᶠ[𝓝 t] fun s ↦ r s • planarRot (θ s) u)
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t)
    (hr_pos : 0 < r t) (hu : u ≠ 0) :
    planarSignedCurvature γ t = deriv θ t / ‖deriv γ t‖ := by
  have hd1 : deriv γ t = r t • planarRot (θ t) u := hvel.self_of_nhds
  have hsmul : HasDerivAt (fun s ↦ r s • planarRot (θ s) u)
      (r t • (deriv θ t • rot90 (planarRot (θ t) u)) + deriv r t • planarRot (θ t) u) t :=
    hr.hasDerivAt.smul ((hasDerivAt_planarRot_apply (θ t) u).scomp t hθ.hasDerivAt)
  have hd2 : deriv (deriv γ) t =
      r t • (deriv θ t • rot90 (planarRot (θ t) u)) + deriv r t • planarRot (θ t) u := by
    rw [hvel.deriv_eq, hsmul.deriv]
  have hnorm : ‖r t • planarRot (θ t) u‖ = r t * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, LinearIsometryEquiv.norm_map]
  rw [planarSignedCurvature_def, hd1, hd2, planarCross_add_right, planarCross_smul_left,
    planarCross_smul_right, planarCross_smul_right, planarCross_self_rot90,
    planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero, mul_zero, add_zero,
    LinearIsometryEquiv.norm_map, hnorm]
  field_simp [hr_pos.ne', norm_ne_zero_iff.mpr hu]

/-- Tangent-angle derivative formula from a local unit-tangent angle representation
`planarUnitTangent γ =ᶠ[𝓝 t] fun s ↦ planarRot (θ s) u` for a regular `C²` curve. -/
theorem planarSignedCurvature_eq_deriv_angle_div_norm_of_unitTangent
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hγ' : deriv γ t ≠ 0)
    (hT : planarUnitTangent γ =ᶠ[𝓝 t] fun s ↦ planarRot (θ s) u)
    (hθ : DifferentiableAt ℝ θ t) :
    planarSignedCurvature γ t = deriv θ t / ‖deriv γ t‖ := by
  have hrot : HasDerivAt (planarUnitTangent γ) (deriv θ t • planarUnitNormal γ t) t := by
    have h1 := ((hasDerivAt_planarRot_apply (θ t) u).scomp t hθ.hasDerivAt).congr_of_eventuallyEq hT
    simpa [planarUnitNormal_def, hT.self_of_nhds] using h1
  have hNne : planarUnitNormal γ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_planarUnitNormal hγ']; exact one_ne_zero)
  exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hγ') (by
    rw [mul_comm]
    exact smul_left_injective ℝ hNne ((hasDerivAt_planarUnitTangent hγ hγ').unique hrot))

end CurvatureInvariance

/-! ### Section 4: Three-Point Area/Chord Limit (Menger Curvature) -/

section ThreePointLimit

private lemma exists_ordered_triple_of_ne {t₁ t₂ t₃ : ℝ}
    (h₁₂ : t₁ ≠ t₂) (h₂₃ : t₂ ≠ t₃) (h₁₃ : t₁ ≠ t₃) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ ({a, b, c} : Set ℝ) = {t₁, t₂, t₃} := by
  rcases lt_or_gt_of_ne h₁₂ with h₁₂ | h₁₂ <;> rcases lt_or_gt_of_ne h₂₃ with h₂₃ | h₂₃
  · exact ⟨t₁, t₂, t₃, h₁₂, h₂₃, rfl⟩
  · rcases lt_or_gt_of_ne h₁₃ with h₁₃ | h₁₃
    · exact ⟨t₁, t₃, t₂, h₁₃, h₂₃, by ext x; simp; tauto⟩
    · exact ⟨t₃, t₁, t₂, h₁₃, h₁₂, by ext x; simp; tauto⟩
  · rcases lt_or_gt_of_ne h₁₃ with h₁₃ | h₁₃
    · exact ⟨t₂, t₁, t₃, h₁₂, h₁₃, by ext x; simp; tauto⟩
    · exact ⟨t₂, t₃, t₁, h₂₃, h₁₃, by ext x; simp; tauto⟩
  · exact ⟨t₃, t₂, t₁, h₂₃, h₁₂, by ext x; simp; tauto⟩

private lemma exists_second_divided_diff_eq_half_deriv_deriv {f f' f'' : ℝ → ℝ} {t₀ δ t₁ t₂ t₃ : ℝ}
    (hf : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt f' (f'' u) u)
    (ht₁ : t₁ ∈ Metric.ball t₀ δ) (ht₂ : t₂ ∈ Metric.ball t₀ δ) (ht₃ : t₃ ∈ Metric.ball t₀ δ)
    (h₁₂ : t₁ ≠ t₂) (h₂₃ : t₂ ≠ t₃) (h₁₃ : t₁ ≠ t₃) :
    ∃ ξ ∈ Metric.ball t₀ δ,
      ((f t₃ - f t₂) / (t₃ - t₂) - (f t₂ - f t₁) / (t₂ - t₁)) / (t₃ - t₁) = f'' ξ / 2 := by
  set q₁₂ : ℝ := (f t₂ - f t₁) / (t₂ - t₁)
  set c : ℝ := ((f t₃ - f t₂) / (t₃ - t₂) - q₁₂) / (t₃ - t₁)
  set Φ : ℝ → ℝ := fun u ↦ f u - f t₁ - q₁₂ * (u - t₁) - c * ((u - t₁) * (u - t₂))
  set Φ' : ℝ → ℝ := fun u ↦ f' u - q₁₂ - c * ((u - t₂) + (u - t₁))
  have hΦ_d : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt Φ (Φ' u) u := fun u hu ↦ by
    have h1 := ((hasDerivAt_id u).sub_const t₁).const_mul q₁₂
    have h2 := (((hasDerivAt_id u).sub_const t₁).mul ((hasDerivAt_id u).sub_const t₂)).const_mul c
    convert (((hf u hu).sub_const (f t₁)).sub h1).sub h2 using 1
    · rfl
    · simp only [Φ', id_eq]; ring
  have hΦ'_d : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt Φ' (f'' u - 2 * c) u := fun u hu ↦ by
    have h1 := (((hasDerivAt_id u).sub_const t₂).add ((hasDerivAt_id u).sub_const t₁)).const_mul c
    convert ((hf' u hu).sub_const q₁₂).sub h1 using 1
    · rfl
    · ring
  have hΦ₁ : Φ t₁ = 0 := by simp [Φ]
  have hΦ₂ : Φ t₂ = 0 := by
    simp only [Φ, q₁₂, sub_self, mul_zero, sub_zero]; field_simp [sub_ne_zero.mpr h₁₂.symm]; ring
  have hΦ₃ : Φ t₃ = 0 := by
    simp only [Φ, c, q₁₂]
    field_simp [sub_ne_zero.mpr h₁₂.symm, sub_ne_zero.mpr h₂₃.symm, sub_ne_zero.mpr h₁₃.symm]; ring
  obtain ⟨a, b, d, hab, hbd, hset⟩ := exists_ordered_triple_of_ne h₁₂ h₂₃ h₁₃
  have hmem : ∀ x ∈ Set.Icc a d, x ∈ Metric.ball t₀ δ := fun x hx ↦
    (convex_ball t₀ δ).ordConnected.out
      (by rcases (hset ▸ by simp : a ∈ ({t₁, t₂, t₃} : Set ℝ)) with rfl | rfl | rfl <;> assumption)
      (by rcases (hset ▸ by simp : d ∈ ({t₁, t₂, t₃} : Set ℝ)) with rfl | rfl | rfl <;> assumption)
      hx
  have hΦ0 : ∀ x ∈ ({a, b, d} : Set ℝ), Φ x = 0 := fun x hx ↦ by
    rw [hset] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨ξ₁, hξ₁, hΦ'₁⟩ := exists_hasDerivAt_eq_zero hab
    (fun u hu ↦ (hΦ_d u (hmem u ⟨hu.1, hu.2.trans hbd.le⟩)).continuousAt.continuousWithinAt)
    ((hΦ0 a (by simp)).trans (hΦ0 b (by simp)).symm)
    fun u hu ↦ hΦ_d u (hmem u ⟨hu.1.le, hu.2.le.trans hbd.le⟩)
  obtain ⟨ξ₂, hξ₂, hΦ'₂⟩ := exists_hasDerivAt_eq_zero hbd
    (fun u hu ↦ (hΦ_d u (hmem u ⟨hab.le.trans hu.1, hu.2⟩)).continuousAt.continuousWithinAt)
    ((hΦ0 b (by simp)).trans (hΦ0 d (by simp)).symm)
    fun u hu ↦ hΦ_d u (hmem u ⟨hab.le.trans hu.1.le, hu.2.le⟩)
  obtain ⟨ξ, hξ, hΦ''⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1)
    (fun u hu ↦
      (hΦ'_d u (hmem u ⟨hξ₁.1.le.trans hu.1, hu.2.trans hξ₂.2.le⟩)).continuousAt.continuousWithinAt)
    (hΦ'₁.trans hΦ'₂.symm)
    fun u hu ↦ hΦ'_d u (hmem u ⟨hξ₁.1.le.trans hu.1.le, hu.2.le.trans hξ₂.2.le⟩)
  exact ⟨ξ, hmem ξ ⟨hξ₁.1.le.trans hξ.1.le, hξ.2.le.trans hξ₂.2.le⟩, by linarith⟩

private lemma tendsto_first_divided_diff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1))
      (𝓝[{p : ℝ × ℝ | p.1 ≠ p.2}] (t₀, t₀)) (𝓝 (deriv γ t₀)) := by
  have hstrict := hasStrictFDerivAt_iff_isLittleO.mp (hγ.hasStrictDerivAt_deriv (by norm_num))
  rw [Metric.tendsto_nhds]; intro ε hε
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀),
      ‖γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀‖ ≤ (ε / 2) * ‖p.2 - p.1‖ := by
    have hsw : Tendsto (fun p : ℝ × ℝ ↦ (p.2, p.1)) (𝓝 (t₀, t₀)) (𝓝 (t₀, t₀)) :=
      (continuous_snd.prodMk continuous_fst).continuousAt
    exact hsw.eventually (by simpa using hstrict.bound (half_pos hε))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hbound] with p hp hne
  have hsub : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [dist_eq_norm, show (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1) - deriv γ t₀ =
      (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀) by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ hsub, one_smul], norm_smul, norm_inv]
  calc ‖p.2 - p.1‖⁻¹ * ‖γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀‖
      ≤ ‖p.2 - p.1‖⁻¹ * ((ε / 2) * ‖p.2 - p.1‖) := by gcongr
    _ = ε / 2 := by field_simp [norm_ne_zero_iff.mpr hsub]
    _ < ε := half_lt_self hε

private lemma tendsto_second_divided_diff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦
        (p.2.2 - p.1)⁻¹ • ((p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1) -
          (p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1)))
      (𝓝[{p : ℝ × ℝ × ℝ | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}] (t₀, t₀, t₀))
      (𝓝 ((1 / 2 : ℝ) • deriv (deriv γ) t₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hγ_ev : ∀ᶠ u in 𝓝 t₀, HasDerivAt γ (deriv γ u) u ∧
      HasDerivAt (deriv γ) (deriv (deriv γ) u) u ∧
      ‖deriv (deriv γ) u - deriv (deriv γ) t₀‖ < ε := by
    have hcont : ContinuousAt (deriv (deriv γ)) t₀ :=
      ((hγ.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
    filter_upwards [hγ.eventually (by norm_num),
      Metric.tendsto_nhds.mp hcont.tendsto ε hε] with u hu hdist
    exact ⟨(hu.differentiableAt (by norm_num)).hasDerivAt,
      ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt,
      by simpa [dist_eq_norm] using hdist⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hγ_ev
  rw [eventually_nhdsWithin_iff]
  have hmem_nhds : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, t₀, t₀),
      p.1 ∈ Metric.ball t₀ δ ∧ p.2.1 ∈ Metric.ball t₀ δ ∧ p.2.2 ∈ Metric.ball t₀ δ :=
    Filter.Eventually.and
      (continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds t₀ hδ))
      (Filter.Eventually.and
        ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds t₀ hδ))
        ((continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds t₀ hδ)))
  filter_upwards [hmem_nhds] with p ⟨ht₁, ht₂, ht₃⟩ ⟨h₁₂, h₂₃, h₁₃⟩
  set D : EuclideanSpace ℝ (Fin 2) :=
    (p.2.2 - p.1)⁻¹ • ((p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1) -
      (p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1))
  have hcoord : ∀ i : Fin 2, |D i - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) i| < ε / 2 := fun i ↦ by
    let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
    obtain ⟨ξ, hξ, hD_eq⟩ := exists_second_divided_diff_eq_half_deriv_deriv
      (fun u hu ↦ proj.hasFDerivAt.comp_hasDerivAt u (hball u hu).1)
      (fun u hu ↦ proj.hasFDerivAt.comp_hasDerivAt u (hball u hu).2.1)
      ht₁ ht₂ ht₃ h₁₂ h₂₃ h₁₃
    simp only [Function.comp_apply, proj, PiLp.proj_apply] at hD_eq
    rw [show D i = ((γ p.2.2 i - γ p.2.1 i) / (p.2.2 - p.2.1) -
        (γ p.2.1 i - γ p.1 i) / (p.2.1 - p.1)) / (p.2.2 - p.1) by simp [D, div_eq_inv_mul],
      hD_eq, PiLp.smul_apply, smul_eq_mul,
      show deriv (deriv γ) ξ i / 2 - 1 / 2 * deriv (deriv γ) t₀ i =
        (deriv (deriv γ) ξ - deriv (deriv γ) t₀) i / 2 by simp only [PiLp.sub_apply]; ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : |(deriv (deriv γ) ξ - deriv (deriv γ) t₀) i| ≤
        ‖deriv (deriv γ) ξ - deriv (deriv γ) t₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv (deriv γ) ξ - deriv (deriv γ) t₀) i
    linarith [(hball ξ hξ).2.2]
  rw [dist_eq_norm]
  have hsq : ‖D - (1 / 2 : ℝ) • deriv (deriv γ) t₀‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]
    have h0sq : (D 0 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 0) ^ 2 < (ε / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [hcoord 0, abs_nonneg (D 0 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 0)]
    have h1sq : (D 1 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 1) ^ 2 < (ε / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [hcoord 1, abs_nonneg (D 1 - ((1 / 2 : ℝ) • deriv (deriv γ) t₀) 1)]
    nlinarith
  nlinarith [norm_nonneg (D - (1 / 2 : ℝ) • deriv (deriv γ) t₀)]

/-- The filter of pairwise distinct triples approaching `(t₀, t₀, t₀)` is nontrivial, ensuring
non-vacuity of three-point curvature limits. -/
theorem neBot_nhdsWithin_pairwiseDistinct (t₀ : ℝ) :
    (𝓝[{p : ℝ × ℝ × ℝ | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}] (t₀, t₀, t₀)).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t₀, t₀ + ε / 4, t₀ + ε / 2), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, sub_add_cancel_left, abs_neg]
  rw [abs_of_pos (by linarith : 0 < ε / 4), abs_of_pos (by linarith : 0 < ε / 2)]
  exact max_lt hε (max_lt (by linarith) (by linarith))

/-- Three-point area/chord curvature limit (Menger curvature): for a regular `C²` planar curve `γ`
at `t₀`, as `(t₁, t₂, t₃) → (t₀, t₀, t₀)` along pairwise distinct triples, the inscribed-triangle
ratio `2 * |planarCross (γ t₂ - γ t₁) (γ t₃ - γ t₂)| / (‖γ t₂ - γ t₁‖ * ‖γ t₃ - γ t₂‖ *
‖γ t₃ - γ t₁‖)` converges to `planarCurvature γ t₀`. -/
theorem tendsto_threePoint_curvature {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hγ' : deriv γ t₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦
        2 * |planarCross (γ p.2.1 - γ p.1) (γ p.2.2 - γ p.2.1)| /
          (‖γ p.2.1 - γ p.1‖ * ‖γ p.2.2 - γ p.2.1‖ * ‖γ p.2.2 - γ p.1‖))
      (𝓝[{p : ℝ × ℝ × ℝ | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}] (t₀, t₀, t₀))
      (𝓝 (planarCurvature γ t₀)) := by
  set S : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}
  set L := 𝓝[S] (t₀, t₀, t₀)
  let Q (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (b - a)⁻¹ • (γ b - γ a)
  have hpair : ∀ (pr : ℝ × ℝ × ℝ → ℝ × ℝ), Continuous pr → pr (t₀, t₀, t₀) = (t₀, t₀) →
      (∀ p ∈ S, (pr p).1 ≠ (pr p).2) →
      Tendsto (fun p : ℝ × ℝ × ℝ ↦ Q (pr p).1 (pr p).2) L (𝓝 (deriv γ t₀)) :=
    fun pr hpr hpr0 hne ↦ (tendsto_first_divided_diff hγ).comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within pr
        ((hpr0 ▸ hpr.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hne)
  have hQ12 := hpair (fun p ↦ (p.1, p.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) rfl (fun _ hp ↦ hp.1)
  have hQ23 := hpair (fun p ↦ (p.2.1, p.2.2))
    ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)) rfl
    (fun _ hp ↦ hp.2.1)
  have hQ13 := hpair (fun p ↦ (p.1, p.2.2))
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) rfl (fun _ hp ↦ hp.2.2)
  have hcross_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarCross q.1 q.2) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ planarCross q.1 q.2) =
        fun q ↦ ⟪rot90CLM q.1, q.2⟫_ℝ from funext fun q ↦ by rw [planarCross_eq_inner_rot90]; rfl]
    exact (rot90CLM.continuous.comp continuous_fst).inner continuous_snd
  have hnum : Tendsto (fun p : ℝ × ℝ × ℝ ↦
      2 * |planarCross (Q p.1 p.2.1) ((p.2.2 - p.1)⁻¹ • (Q p.2.1 p.2.2 - Q p.1 p.2.1))|)
      L (𝓝 |planarCross (deriv γ t₀) (deriv (deriv γ) t₀)|) := by
    have h1 := ((hcross_cont.continuousAt.tendsto.comp
      (hQ12.prodMk_nhds (tendsto_second_divided_diff hγ))).abs).const_mul 2
    have hlim : 2 * |planarCross (deriv γ t₀) ((1 / 2 : ℝ) • deriv (deriv γ) t₀)| =
        |planarCross (deriv γ t₀) (deriv (deriv γ) t₀)| := by
      rw [planarCross_smul_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    simpa only [Function.comp_def, hlim] using h1
  have hden : Tendsto (fun p : ℝ × ℝ × ℝ ↦ ‖Q p.1 p.2.1‖ * ‖Q p.2.1 p.2.2‖ * ‖Q p.1 p.2.2‖)
      L (𝓝 (‖deriv γ t₀‖ ^ 3)) := by
    simpa only [pow_three, mul_assoc] using (hQ12.norm.mul hQ23.norm).mul hQ13.norm
  have hratio := hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hγ'))
  rw [show |planarCross (deriv γ t₀) (deriv (deriv γ) t₀)| / ‖deriv γ t₀‖ ^ 3 =
      planarCurvature γ t₀ by
    rw [planarCurvature_def, planarSignedCurvature_def, abs_div,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p ⟨h₁₂, h₂₃, h₁₃⟩
  dsimp only [Pi.div_apply, Q]
  have hcross_eq :
      |planarCross ((p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1))
        ((p.2.2 - p.1)⁻¹ • ((p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1) -
          (p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1)))| =
      (|p.2.1 - p.1| * |p.2.2 - p.2.1| * |p.2.2 - p.1|)⁻¹ *
        |planarCross (γ p.2.1 - γ p.1) (γ p.2.2 - γ p.2.1)| := by
    rw [planarCross_smul_right, planarCross_sub_right, planarCross_self, sub_zero,
      planarCross_smul_left, planarCross_smul_right, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv,
      abs_inv]; ring
  have hden_eq :
      ‖(p.2.1 - p.1)⁻¹ • (γ p.2.1 - γ p.1)‖ * ‖(p.2.2 - p.2.1)⁻¹ • (γ p.2.2 - γ p.2.1)‖ *
        ‖(p.2.2 - p.1)⁻¹ • (γ p.2.2 - γ p.1)‖ =
      (|p.2.1 - p.1| * |p.2.2 - p.2.1| * |p.2.2 - p.1|)⁻¹ *
        (‖γ p.2.1 - γ p.1‖ * ‖γ p.2.2 - γ p.2.1‖ * ‖γ p.2.2 - γ p.1‖) := by
    simp only [norm_smul, Real.norm_eq_abs, abs_inv]; ring
  have hfac_ne : (|p.2.1 - p.1| * |p.2.2 - p.2.1| * |p.2.2 - p.1|)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero
      (mul_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr h₁₂.symm))
        (abs_ne_zero.mpr (sub_ne_zero.mpr h₂₃.symm)))
      (abs_ne_zero.mpr (sub_ne_zero.mpr h₁₃.symm)))
  rw [hcross_eq, hden_eq, ← mul_assoc, mul_comm 2, mul_assoc, mul_div_mul_left _ _ hfac_ne]

end ThreePointLimit

/-! ### Section 5: Concrete Circle and Line Witnesses -/

section PlanarCurveWitnesses

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]; exact (hf.smul_const _).add (hg.smul_const _)

private lemma deriv_circle_eq (R : ℝ) :
    deriv (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]) =
      fun s ↦ WithLp.toLp 2 ![-(R * Real.sin s), R * Real.cos s] := funext fun s ↦ by
  simpa [mul_neg] using (hasDerivAt_toLp_fin2
    ((Real.hasDerivAt_cos s).const_mul R) ((Real.hasDerivAt_sin s).const_mul R)).deriv

private lemma norm_deriv_circle_eq {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖WithLp.toLp 2 ![-(R * Real.sin t), R * Real.cos t]‖ = R := by
  have hsq : ‖WithLp.toLp 2 ![-(R * Real.sin t), R * Real.cos t]‖ ^ 2 = R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-(R * Real.sin t), R * Real.cos t])]

/-- Counterclockwise circle `t ↦ (R cos t, R sin t)` of radius `R > 0` has constant signed
curvature `R⁻¹`. -/
theorem planarSignedCurvature_circle {R : ℝ} (hR : 0 < R) (t : ℝ) :
    planarSignedCurvature (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]) t = R⁻¹ := by
  have hd2 : deriv (deriv (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s])) t =
      WithLp.toLp 2 ![-(R * Real.cos t), -(R * Real.sin t)] := by
    rw [deriv_circle_eq]
    simpa [mul_neg] using (hasDerivAt_toLp_fin2
      (((Real.hasDerivAt_sin t).const_mul R).neg) ((Real.hasDerivAt_cos t).const_mul R)).deriv
  rw [planarSignedCurvature_def, hd2, deriv_circle_eq, norm_deriv_circle_eq hR, planarCross_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -(R * Real.sin t) * -(R * Real.sin t) - R * Real.cos t * -(R * Real.cos t) = R ^ 2 by
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t]
  field_simp [hR.ne']

/-- Counterclockwise circle `t ↦ (R cos t, R sin t)` of radius `R > 0` has constant unsigned
curvature `R⁻¹`. -/
theorem planarCurvature_circle {R : ℝ} (hR : 0 < R) (t : ℝ) :
    planarCurvature (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]) t = R⁻¹ := by
  rw [planarCurvature_def, planarSignedCurvature_circle hR, abs_of_pos (inv_pos.mpr hR)]

/-- The evolute of the centered circle `t ↦ (R cos t, R sin t)` (`R > 0`) is identically the
origin `0`. -/
theorem planarEvolute_circle {R : ℝ} (hR : 0 < R) (t : ℝ) :
    planarEvolute (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]) t = 0 := by
  rw [planarEvolute_def, planarSignedCurvature_circle hR, inv_inv, planarUnitNormal_def,
    planarUnitTangent_def, deriv_circle_eq, norm_deriv_circle_eq hR, rot90_smul, smul_smul,
    mul_inv_cancel₀ hR.ne', one_smul]
  ext i; fin_cases i
  · simp [Fin.zero_eta]
  · simp [Fin.mk_one]

/-- Clockwise circle `t ↦ (R cos (-t), R sin (-t))` of radius `R > 0` has constant signed
curvature `-R⁻¹`. -/
theorem planarSignedCurvature_circle_neg {R : ℝ} (hR : 0 < R) (t : ℝ) :
    planarSignedCurvature (fun s ↦ WithLp.toLp 2 ![R * Real.cos (-s), R * Real.sin (-s)]) t =
      -R⁻¹ := by
  have hγ : ContDiffAt ℝ 2 (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]) (-t) := by
    rw [show (fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]) =
        fun s ↦ (R * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (R * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
      ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
    exact (((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
      ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).smul contDiffAt_const))
  simpa [Function.comp_def, planarSignedCurvature_circle hR] using
    planarSignedCurvature_comp_of_neg (hasDerivAt_neg t) (by norm_num : (-1 : ℝ) < 0)
      contDiff_neg.contDiffAt hγ

/-- Every affine line `t ↦ p + t • v` has identically zero signed curvature. -/
theorem planarSignedCurvature_line (p v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (fun s ↦ p + s • v) t = 0 := by
  have hd1 : deriv (fun s ↦ p + s • v) = fun _ ↦ v := funext fun s ↦ by
    have h := ((hasDerivAt_id (s : ℝ)).smul_const v).const_add p
    rw [show (fun s : ℝ ↦ p + s • v) = fun x ↦ p + id x • v from rfl, h.deriv, one_smul]
  rw [planarSignedCurvature_def, hd1, deriv_const, planarCross_zero_right, zero_div]

/-- Every affine line `t ↦ p + t • v` has identically zero unsigned curvature. -/
theorem planarCurvature_line (p v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarCurvature (fun s ↦ p + s • v) t = 0 := by
  rw [planarCurvature_def, planarSignedCurvature_line, abs_zero]

end PlanarCurveWitnesses

end EuclideanGeometry
