module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Orthogonal Curvilinear Coordinate Systems in Dimensions 2, 3, and 4

Explicit coordinate maps, Euclidean norm and focal identities, Jacobian determinants, asymptotic
focal limits (`R → 0⁺` and `R → +∞`), and regularity/degeneracy witnesses for standard orthogonal
curvilinear coordinate systems on `EuclideanSpace ℝ (Fin d)` for `d ∈ {2, 3, 4}`.

## Main declarations

* 2D coordinate maps: `PaperLib.Curvilinear.polar2D`, `PaperLib.Curvilinear.parabolic2D`,
  `PaperLib.Curvilinear.rotatedParabolic2D`, `PaperLib.Curvilinear.elliptic2D`,
  `PaperLib.Curvilinear.shiftedElliptic2D`, `PaperLib.Curvilinear.rotatedElliptic2D`, with `@[simp]`
  coordinate projections, norm/focal identities, and Jacobian determinants.
* 3D coordinate maps: `PaperLib.Curvilinear.spherical3D`, `PaperLib.Curvilinear.parabolic3D`,
  `PaperLib.Curvilinear.prolateSpheroidal3D`, `PaperLib.Curvilinear.shiftedProlateSpheroidal3D`,
  with norm identities and Jacobian determinants.
* 4D coordinate maps: `PaperLib.Curvilinear.doublePolar4D`,
  `PaperLib.Curvilinear.canonicalSpherical4D`, `PaperLib.Curvilinear.euler4D`,
  `PaperLib.Curvilinear.spheroidal4D`, with norm identities and Jacobian determinants.
* Asymptotic limits: `PaperLib.Curvilinear.tendsto_elliptic_radius_zero`,
  `PaperLib.Curvilinear.tendsto_elliptic_angle_zero`,
  `PaperLib.Curvilinear.tendsto_elliptic_parabolic_nu_atTop`,
  `PaperLib.Curvilinear.tendsto_elliptic_parabolic_mu_atTop`.
* Concrete positive and degenerate Jacobian witnesses across 2D, 3D, and 4D systems.
-/

public section

open Filter Topology

namespace PaperLib.Curvilinear

/-! ### Private norm and calculus helpers -/

private theorem norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private theorem norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

private theorem norm_sq_fin4 (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs]

private noncomputable abbrev projCLM {D : ℕ} (j : Fin D) : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private theorem hasFDerivAt_proj {D : ℕ} (j : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y j) (projCLM j) x :=
  (projCLM j).hasFDerivAt

private theorem partialDeriv_of_hasFDerivAt {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {f' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : HasFDerivAt f f' x) (i : Fin D) :
    partialDeriv i f x = f' (EuclideanSpace.single i 1) := by
  rw [partialDeriv_eq_fderiv, hf.fderiv]

private noncomputable def eval2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  a • projCLM 0 + b • projCLM 1

private theorem eval2_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    eval2 a b v = a * v 0 + b * v 1 := by
  simp [eval2, projCLM]

private theorem eval2_single_0 (a b : ℝ) : eval2 a b (EuclideanSpace.single 0 1) = a := by
  simp [eval2_apply]

private theorem eval2_single_1 (a b : ℝ) : eval2 a b (EuclideanSpace.single 1 1) = b := by
  simp [eval2_apply]

private noncomputable def eval3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  a • projCLM 0 + b • projCLM 1 + c • projCLM 2

private theorem eval3_apply (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    eval3 a b c v = a * v 0 + b * v 1 + c * v 2 := by
  simp [eval3, projCLM]

private theorem eval3_single_0 (a b c : ℝ) : eval3 a b c (EuclideanSpace.single 0 1) = a := by
  simp [eval3_apply]

private theorem eval3_single_1 (a b c : ℝ) : eval3 a b c (EuclideanSpace.single 1 1) = b := by
  simp [eval3_apply]

private theorem eval3_single_2 (a b c : ℝ) : eval3 a b c (EuclideanSpace.single 2 1) = c := by
  simp [eval3_apply]

private noncomputable def eval4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  a • projCLM 0 + b • projCLM 1 + c • projCLM 2 + d • projCLM 3

private theorem eval4_apply (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    eval4 a b c d v = a * v 0 + b * v 1 + c * v 2 + d * v 3 := by
  simp [eval4, projCLM]

private theorem eval4_single_0 (a b c d : ℝ) : eval4 a b c d (EuclideanSpace.single 0 1) = a := by
  simp [eval4_apply]

private theorem eval4_single_1 (a b c d : ℝ) : eval4 a b c d (EuclideanSpace.single 1 1) = b := by
  simp [eval4_apply]

private theorem eval4_single_2 (a b c d : ℝ) : eval4 a b c d (EuclideanSpace.single 2 1) = c := by
  simp [eval4_apply]

private theorem eval4_single_3 (a b c d : ℝ) : eval4 a b c d (EuclideanSpace.single 3 1) = d := by
  simp [eval4_apply]

private theorem hasFDerivAt_cos_comp {D : ℕ} {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {u' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ Real.cos (u y)) ((-Real.sin (u x)) • u') x :=
  (Real.hasDerivAt_cos (u x)).comp_hasFDerivAt x hu

private theorem hasFDerivAt_sin_comp {D : ℕ} {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {u' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ Real.sin (u y)) (Real.cos (u x) • u') x :=
  (Real.hasDerivAt_sin (u x)).comp_hasFDerivAt x hu

private theorem hasFDerivAt_cosh_comp {D : ℕ} {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {u' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ Real.cosh (u y)) (Real.sinh (u x) • u') x :=
  (Real.hasDerivAt_cosh (u x)).comp_hasFDerivAt x hu

private theorem hasFDerivAt_sinh_comp {D : ℕ} {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {u' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ Real.sinh (u y)) (Real.cosh (u x) • u') x :=
  (Real.hasDerivAt_sinh (u x)).comp_hasFDerivAt x hu

private theorem hasFDerivAt_sqrt_comp {D : ℕ} {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {u' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hu : HasFDerivAt u u' x) (hux : u x ≠ 0) :
    HasFDerivAt (fun y ↦ Real.sqrt (u y)) ((1 / (2 * Real.sqrt (u x))) • u') x :=
  (Real.hasDerivAt_sqrt hux).comp_hasFDerivAt x hu

private theorem hasFDerivAt_div_const {D : ℕ} {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {u' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hu : HasFDerivAt u u' x) (c : ℝ) :
    HasFDerivAt (fun y ↦ u y / c) (c⁻¹ • u') x := by
  convert hu.mul_const c⁻¹ using 1
  funext y; exact div_eq_mul_inv _ _

private theorem norm_eq_of_sq_eq {v rhs : ℝ} (hsq : v ^ 2 = rhs ^ 2)
    (hv : 0 ≤ v) (hrhs : 0 ≤ rhs) : v = rhs := by
  nlinarith [sq_nonneg (v - rhs), sq_nonneg (v + rhs)]

/-! ### Section 1: 2D Orthogonal Coordinate Systems -/

/-- Two-dimensional polar coordinates `(r, φ) ↦ (r cos φ, r sin φ)`. -/
@[expose] noncomputable def polar2D (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ξ 0 * Real.cos (ξ 1), ξ 0 * Real.sin (ξ 1)]

theorem polar2D_def : polar2D = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ξ 0 * Real.cos (ξ 1), ξ 0 * Real.sin (ξ 1)] := by
  rfl

@[simp] theorem polar2D_apply_0 (ξ : EuclideanSpace ℝ (Fin 2)) :
    polar2D ξ 0 = ξ 0 * Real.cos (ξ 1) := by simp [polar2D]

@[simp] theorem polar2D_apply_1 (ξ : EuclideanSpace ℝ (Fin 2)) :
    polar2D ξ 1 = ξ 0 * Real.sin (ξ 1) := by simp [polar2D]

/-- Two-dimensional parabolic coordinates `(μ, ν) ↦ ((μ² - ν²) / 2, μν)`. -/
@[expose] noncomputable def parabolic2D (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(ξ 0 ^ 2 - ξ 1 ^ 2) / 2, ξ 0 * ξ 1]

theorem parabolic2D_def : parabolic2D = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(ξ 0 ^ 2 - ξ 1 ^ 2) / 2, ξ 0 * ξ 1] := by rfl

@[simp] theorem parabolic2D_apply_0 (ξ : EuclideanSpace ℝ (Fin 2)) :
    parabolic2D ξ 0 = (ξ 0 ^ 2 - ξ 1 ^ 2) / 2 := by simp [parabolic2D]

@[simp] theorem parabolic2D_apply_1 (ξ : EuclideanSpace ℝ (Fin 2)) :
    parabolic2D ξ 1 = ξ 0 * ξ 1 := by simp [parabolic2D]

/-- Rotated two-dimensional parabolic coordinates `(μ̄, ν̄) ↦ (μ̄ν̄, (μ̄² - ν̄²) / 2)`. -/
@[expose] noncomputable def rotatedParabolic2D (ξ : EuclideanSpace ℝ (Fin 2))
  : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ξ 0 * ξ 1, (ξ 0 ^ 2 - ξ 1 ^ 2) / 2]

theorem rotatedParabolic2D_def : rotatedParabolic2D = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ξ 0 * ξ 1, (ξ 0 ^ 2 - ξ 1 ^ 2) / 2] := by rfl

@[simp] theorem rotatedParabolic2D_apply_0 (ξ : EuclideanSpace ℝ (Fin 2)) :
    rotatedParabolic2D ξ 0 = ξ 0 * ξ 1 := by simp [rotatedParabolic2D]

@[simp] theorem rotatedParabolic2D_apply_1 (ξ : EuclideanSpace ℝ (Fin 2)) :
    rotatedParabolic2D ξ 1 = (ξ 0 ^ 2 - ξ 1 ^ 2) / 2 := by simp [rotatedParabolic2D]

/-- Planar elliptic coordinates with focal separation `R`. -/
@[expose] noncomputable def elliptic2D (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
  : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(R / 2) * Real.cosh (ξ 0) * Real.cos (ξ 1), (R / 2) * Real.sinh (ξ 0) * Real.sin (ξ 1)]

theorem elliptic2D_def (R : ℝ) : elliptic2D R = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(R / 2) * Real.cosh (ξ 0) * Real.cos (ξ 1),
        (R / 2) * Real.sinh (ξ 0) * Real.sin (ξ 1)] := by rfl

@[simp] theorem elliptic2D_apply_0 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    elliptic2D R ξ 0 = (R / 2) * Real.cosh (ξ 0) * Real.cos (ξ 1) := by simp [elliptic2D]

@[simp] theorem elliptic2D_apply_1 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    elliptic2D R ξ 1 = (R / 2) * Real.sinh (ξ 0) * Real.sin (ξ 1) := by simp [elliptic2D]

/-- Shifted planar elliptic coordinates with foci at `(0, 0)` and `(R, 0)`. -/
@[expose] noncomputable def shiftedElliptic2D (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(R / 2) * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1),
      (R / 2) * Real.sinh (ξ 0) * Real.sin (ξ 1)]

theorem shiftedElliptic2D_def (R : ℝ) : shiftedElliptic2D R = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(R / 2) * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1),
        (R / 2) * Real.sinh (ξ 0) * Real.sin (ξ 1)] := by rfl

@[simp] theorem shiftedElliptic2D_apply_0 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    shiftedElliptic2D R ξ 0 = (R / 2) * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) := by
  simp [shiftedElliptic2D]

@[simp] theorem shiftedElliptic2D_apply_1 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    shiftedElliptic2D R ξ 1 = (R / 2) * Real.sinh (ξ 0) * Real.sin (ξ 1) := by
  simp [shiftedElliptic2D]

/-- Rotated shifted planar elliptic coordinates by angle `α`. -/
@[expose] noncomputable def rotatedElliptic2D (R α : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(R / 2) * Real.cos α * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) -
        (R / 2) * Real.sin α * Real.sinh (ξ 0) * Real.sin (ξ 1),
      (R / 2) * Real.sin α * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) +
        (R / 2) * Real.cos α * Real.sinh (ξ 0) * Real.sin (ξ 1)]

theorem rotatedElliptic2D_def (R α : ℝ) :
    rotatedElliptic2D R α = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(R / 2) * Real.cos α * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) -
            (R / 2) * Real.sin α * Real.sinh (ξ 0) * Real.sin (ξ 1),
          (R / 2) * Real.sin α * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) +
            (R / 2) * Real.cos α * Real.sinh (ξ 0) * Real.sin (ξ 1)] := by rfl

@[simp] theorem rotatedElliptic2D_apply_0 (R α : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    rotatedElliptic2D R α ξ 0 =
      (R / 2) * Real.cos α * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) -
        (R / 2) * Real.sin α * Real.sinh (ξ 0) * Real.sin (ξ 1) := by
  simp [rotatedElliptic2D]

@[simp] theorem rotatedElliptic2D_apply_1 (R α : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    rotatedElliptic2D R α ξ 1 =
      (R / 2) * Real.sin α * (Real.cosh (ξ 0) * Real.cos (ξ 1) + 1) +
        (R / 2) * Real.cos α * Real.sinh (ξ 0) * Real.sin (ξ 1) := by
  simp [rotatedElliptic2D]

/-! ### Section 2: 3D Orthogonal Coordinate Systems -/

/-- Three-dimensional spherical coordinates `(r, θ, φ)`. -/
@[expose] noncomputable def spherical3D (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2),
      ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2),
      ξ 0 * Real.cos (ξ 1)]

theorem spherical3D_def : spherical3D = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2),
        ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2),
        ξ 0 * Real.cos (ξ 1)] := by rfl

@[simp] theorem spherical3D_apply_0 (ξ : EuclideanSpace ℝ (Fin 3)) :
    spherical3D ξ 0 = ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2) := by simp [spherical3D]

@[simp] theorem spherical3D_apply_1 (ξ : EuclideanSpace ℝ (Fin 3)) :
    spherical3D ξ 1 = ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) := by simp [spherical3D]

@[simp] theorem spherical3D_apply_2 (ξ : EuclideanSpace ℝ (Fin 3)) :
    spherical3D ξ 2 = ξ 0 * Real.cos (ξ 1) := by simp [spherical3D]

/-- Three-dimensional parabolic coordinates `(μ, ν, φ)`. -/
@[expose] noncomputable def parabolic3D (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.sqrt (ξ 0 * ξ 1) * Real.cos (ξ 2),
      Real.sqrt (ξ 0 * ξ 1) * Real.sin (ξ 2),
      (ξ 0 - ξ 1) / 2]

theorem parabolic3D_def : parabolic3D = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.sqrt (ξ 0 * ξ 1) * Real.cos (ξ 2),
        Real.sqrt (ξ 0 * ξ 1) * Real.sin (ξ 2),
        (ξ 0 - ξ 1) / 2] := by rfl

@[simp] theorem parabolic3D_apply_0 (ξ : EuclideanSpace ℝ (Fin 3)) :
    parabolic3D ξ 0 = Real.sqrt (ξ 0 * ξ 1) * Real.cos (ξ 2) := by simp [parabolic3D]

@[simp] theorem parabolic3D_apply_1 (ξ : EuclideanSpace ℝ (Fin 3)) :
    parabolic3D ξ 1 = Real.sqrt (ξ 0 * ξ 1) * Real.sin (ξ 2) := by simp [parabolic3D]

@[simp] theorem parabolic3D_apply_2 (ξ : EuclideanSpace ℝ (Fin 3)) :
    parabolic3D ξ 2 = (ξ 0 - ξ 1) / 2 := by simp [parabolic3D]

/-- Three-dimensional prolate spheroidal coordinates `(ξ, η, φ)` with focal distance `R`. -/
@[expose] noncomputable def prolateSpheroidal3D (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.cos (ξ 2),
      (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.sin (ξ 2),
      (R / 2) * ξ 0 * ξ 1]

theorem prolateSpheroidal3D_def (R : ℝ) :
    prolateSpheroidal3D R = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![(R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.cos (ξ 2),
          (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.sin (ξ 2),
          (R / 2) * ξ 0 * ξ 1] := by rfl

@[simp] theorem prolateSpheroidal3D_apply_0 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    prolateSpheroidal3D R ξ 0 =
      (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.cos (ξ 2) := by
  simp [prolateSpheroidal3D]

@[simp] theorem prolateSpheroidal3D_apply_1 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    prolateSpheroidal3D R ξ 1 =
      (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.sin (ξ 2) := by
  simp [prolateSpheroidal3D]

@[simp] theorem prolateSpheroidal3D_apply_2 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    prolateSpheroidal3D R ξ 2 = (R / 2) * ξ 0 * ξ 1 := by simp [prolateSpheroidal3D]

/-- Shifted three-dimensional prolate spheroidal coordinates with foci `(0, 0, 0)` and
`(0, 0, R)`. -/
@[expose] noncomputable def shiftedProlateSpheroidal3D (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.cos (ξ 2),
      (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.sin (ξ 2),
      (R / 2) * (ξ 0 * ξ 1 + 1)]

theorem shiftedProlateSpheroidal3D_def (R : ℝ) :
    shiftedProlateSpheroidal3D R = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![(R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.cos (ξ 2),
          (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.sin (ξ 2),
          (R / 2) * (ξ 0 * ξ 1 + 1)] := by rfl

@[simp] theorem shiftedProlateSpheroidal3D_apply_0 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    shiftedProlateSpheroidal3D R ξ 0 =
      (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.cos (ξ 2) := by
  simp [shiftedProlateSpheroidal3D]

@[simp] theorem shiftedProlateSpheroidal3D_apply_1 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    shiftedProlateSpheroidal3D R ξ 1 =
      (R / 2) * Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2)) * Real.sin (ξ 2) := by
  simp [shiftedProlateSpheroidal3D]

@[simp] theorem shiftedProlateSpheroidal3D_apply_2 (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    shiftedProlateSpheroidal3D R ξ 2 = (R / 2) * (ξ 0 * ξ 1 + 1) := by
  simp [shiftedProlateSpheroidal3D]

/-! ### Section 3: 4D Orthogonal Coordinate Systems -/

/-- Four-dimensional double polar coordinates `(ρ₁, φ₁, ρ₂, φ₂)`. -/
@[expose] noncomputable def doublePolar4D (ξ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4)
  :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![ξ 0 * Real.cos (ξ 1), ξ 0 * Real.sin (ξ 1), ξ 2 * Real.cos (ξ 3), ξ 2 * Real.sin (ξ 3)]

theorem doublePolar4D_def : doublePolar4D = fun ξ : EuclideanSpace ℝ (Fin 4) ↦
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![ξ 0 * Real.cos (ξ 1), ξ 0 * Real.sin (ξ 1),
        ξ 2 * Real.cos (ξ 3), ξ 2 * Real.sin (ξ 3)] := by rfl

@[simp] theorem doublePolar4D_apply_0 (ξ : EuclideanSpace ℝ (Fin 4)) :
    doublePolar4D ξ 0 = ξ 0 * Real.cos (ξ 1) := by simp [doublePolar4D]

@[simp] theorem doublePolar4D_apply_1 (ξ : EuclideanSpace ℝ (Fin 4)) :
    doublePolar4D ξ 1 = ξ 0 * Real.sin (ξ 1) := by simp [doublePolar4D]

@[simp] theorem doublePolar4D_apply_2 (ξ : EuclideanSpace ℝ (Fin 4)) :
    doublePolar4D ξ 2 = ξ 2 * Real.cos (ξ 3) := by simp [doublePolar4D]

@[simp] theorem doublePolar4D_apply_3 (ξ : EuclideanSpace ℝ (Fin 4)) :
    doublePolar4D ξ 3 = ξ 2 * Real.sin (ξ 3) := by simp [doublePolar4D]

/-- Canonical four-dimensional hyperspherical coordinates `(u, ψ, θ, φ)`. -/
@[expose] noncomputable def canonicalSpherical4D (ξ : EuclideanSpace ℝ (Fin 4))
  : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) * Real.cos (ξ 3),
      ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) * Real.sin (ξ 3),
      ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2),
      ξ 0 * Real.cos (ξ 1)]

theorem canonicalSpherical4D_def : canonicalSpherical4D = fun ξ : EuclideanSpace ℝ (Fin 4) ↦
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) * Real.cos (ξ 3),
        ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) * Real.sin (ξ 3),
        ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2),
        ξ 0 * Real.cos (ξ 1)] := by rfl

@[simp] theorem canonicalSpherical4D_apply_0 (ξ : EuclideanSpace ℝ (Fin 4)) :
    canonicalSpherical4D ξ 0 = ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) * Real.cos (ξ 3) := by
  simp [canonicalSpherical4D]

@[simp] theorem canonicalSpherical4D_apply_1 (ξ : EuclideanSpace ℝ (Fin 4)) :
    canonicalSpherical4D ξ 1 = ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2) * Real.sin (ξ 3) := by
  simp [canonicalSpherical4D]

@[simp] theorem canonicalSpherical4D_apply_2 (ξ : EuclideanSpace ℝ (Fin 4)) :
    canonicalSpherical4D ξ 2 = ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2) := by
  simp [canonicalSpherical4D]

@[simp] theorem canonicalSpherical4D_apply_3 (ξ : EuclideanSpace ℝ (Fin 4)) :
    canonicalSpherical4D ξ 3 = ξ 0 * Real.cos (ξ 1) := by simp [canonicalSpherical4D]

/-- Four-dimensional Euler-angle coordinates `(u, α, β, γ)`. -/
@[expose] noncomputable def euler4D (ξ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![ξ 0 * Real.cos (ξ 2 / 2) * Real.cos ((ξ 1 + ξ 3) / 2),
      ξ 0 * Real.cos (ξ 2 / 2) * Real.sin ((ξ 1 + ξ 3) / 2),
      ξ 0 * Real.sin (ξ 2 / 2) * Real.cos ((ξ 1 - ξ 3) / 2),
      ξ 0 * Real.sin (ξ 2 / 2) * Real.sin ((ξ 1 - ξ 3) / 2)]

theorem euler4D_def : euler4D = fun ξ : EuclideanSpace ℝ (Fin 4) ↦
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![ξ 0 * Real.cos (ξ 2 / 2) * Real.cos ((ξ 1 + ξ 3) / 2),
        ξ 0 * Real.cos (ξ 2 / 2) * Real.sin ((ξ 1 + ξ 3) / 2),
        ξ 0 * Real.sin (ξ 2 / 2) * Real.cos ((ξ 1 - ξ 3) / 2),
        ξ 0 * Real.sin (ξ 2 / 2) * Real.sin ((ξ 1 - ξ 3) / 2)] := by rfl

@[simp] theorem euler4D_apply_0 (ξ : EuclideanSpace ℝ (Fin 4)) :
    euler4D ξ 0 = ξ 0 * Real.cos (ξ 2 / 2) * Real.cos ((ξ 1 + ξ 3) / 2) := by simp [euler4D]

@[simp] theorem euler4D_apply_1 (ξ : EuclideanSpace ℝ (Fin 4)) :
    euler4D ξ 1 = ξ 0 * Real.cos (ξ 2 / 2) * Real.sin ((ξ 1 + ξ 3) / 2) := by simp [euler4D]

@[simp] theorem euler4D_apply_2 (ξ : EuclideanSpace ℝ (Fin 4)) :
    euler4D ξ 2 = ξ 0 * Real.sin (ξ 2 / 2) * Real.cos ((ξ 1 - ξ 3) / 2) := by simp [euler4D]

@[simp] theorem euler4D_apply_3 (ξ : EuclideanSpace ℝ (Fin 4)) :
    euler4D ξ 3 = ξ 0 * Real.sin (ξ 2 / 2) * Real.sin ((ξ 1 - ξ 3) / 2) := by simp [euler4D]

/-- Four-dimensional spheroidal coordinates `(ξ, η, α, γ)` with scale parameter `d`. -/
@[expose] noncomputable def spheroidal4D (d : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![(d / 2) * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) * Real.cos ((ξ 2 + ξ 3) / 2),
      (d / 2) * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) * Real.sin ((ξ 2 + ξ 3) / 2),
      (d / 2) * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) * Real.cos ((ξ 2 - ξ 3) / 2),
      (d / 2) * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) * Real.sin ((ξ 2 - ξ 3) / 2)]

theorem spheroidal4D_def (d : ℝ) : spheroidal4D d = fun ξ : EuclideanSpace ℝ (Fin 4) ↦
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![(d / 2) * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) * Real.cos ((ξ 2 + ξ 3) / 2),
        (d / 2) * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) * Real.sin ((ξ 2 + ξ 3) / 2),
        (d / 2) * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) * Real.cos ((ξ 2 - ξ 3) / 2),
        (d / 2) * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) * Real.sin ((ξ 2 - ξ 3) / 2)] := by rfl

@[simp] theorem spheroidal4D_apply_0 (d : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    spheroidal4D d ξ 0 =
      (d / 2) * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) * Real.cos ((ξ 2 + ξ 3) / 2) := by
  simp [spheroidal4D]

@[simp] theorem spheroidal4D_apply_1 (d : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    spheroidal4D d ξ 1 =
      (d / 2) * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) * Real.sin ((ξ 2 + ξ 3) / 2) := by
  simp [spheroidal4D]

@[simp] theorem spheroidal4D_apply_2 (d : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    spheroidal4D d ξ 2 =
      (d / 2) * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) * Real.cos ((ξ 2 - ξ 3) / 2) := by
  simp [spheroidal4D]

@[simp] theorem spheroidal4D_apply_3 (d : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    spheroidal4D d ξ 3 =
      (d / 2) * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) * Real.sin ((ξ 2 - ξ 3) / 2) := by
  simp [spheroidal4D]

/-! ### Section 4: Norm, Focal, and Coordinate Rotation Identities -/

/-- Squared Euclidean norm of `polar2D ξ` equals `ξ 0 ^ 2`. -/
theorem norm_sq_polar2D (ξ : EuclideanSpace ℝ (Fin 2)) : ‖polar2D ξ‖ ^ 2 = ξ 0 ^ 2 := by
  rw [norm_sq_fin2]
  simp only [polar2D_apply_0, polar2D_apply_1]
  linear_combination ξ 0 ^ 2 * Real.cos_sq_add_sin_sq (ξ 1)

/-- Squared Euclidean norm of `parabolic2D ξ` equals `((ξ 0 ^ 2 + ξ 1 ^ 2) / 2) ^ 2`. -/
theorem norm_sq_parabolic2D (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖parabolic2D ξ‖ ^ 2 = ((ξ 0 ^ 2 + ξ 1 ^ 2) / 2) ^ 2 := by
  rw [norm_sq_fin2]
  simp only [parabolic2D_apply_0, parabolic2D_apply_1]
  ring

/-- Squared Euclidean norm of `rotatedParabolic2D ξ` equals `((ξ 0 ^ 2 + ξ 1 ^ 2) / 2) ^ 2`. -/
theorem norm_sq_rotatedParabolic2D (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖rotatedParabolic2D ξ‖ ^ 2 = ((ξ 0 ^ 2 + ξ 1 ^ 2) / 2) ^ 2 := by
  rw [norm_sq_fin2]
  simp only [rotatedParabolic2D_apply_0, rotatedParabolic2D_apply_1]
  ring

/-- `parabolic2D` equals `rotatedParabolic2D` composed with the `π / 4` coordinate rotation. -/
theorem parabolic2D_comp_rot (ξ : EuclideanSpace ℝ (Fin 2)) :
    rotatedParabolic2D ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(ξ 0 + ξ 1) / Real.sqrt 2, (ξ 0 - ξ 1) / Real.sqrt 2]) = parabolic2D ξ := by
  ext i
  fin_cases i
  · simp [rotatedParabolic2D_apply_0, parabolic2D_apply_0]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · simp [rotatedParabolic2D_apply_1, parabolic2D_apply_1]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring

/-- Distance from the origin focus `(0, 0)` for `shiftedElliptic2D R` when `0 ≤ R`. -/
theorem norm_shiftedElliptic2D {R : ℝ} (hR : 0 ≤ R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖shiftedElliptic2D R ξ‖ = (R / 2) * (Real.cosh (ξ 0) + Real.cos (ξ 1)) := by
  have hsq : ‖shiftedElliptic2D R ξ‖ ^ 2 =
      ((R / 2) * (Real.cosh (ξ 0) + Real.cos (ξ 1))) ^ 2 := by
    rw [norm_sq_fin2]
    simp only [shiftedElliptic2D_apply_0, shiftedElliptic2D_apply_1]
    have hh := Real.cosh_sq_sub_sinh_sq (ξ 0)
    have hc := Real.cos_sq_add_sin_sq (ξ 1)
    linear_combination
      -(R / 2) ^ 2 * Real.sin (ξ 1) ^ 2 * hh + (R / 2) ^ 2 * (Real.cosh (ξ 0) ^ 2 - 1) * hc
  have hsum : 0 ≤ Real.cosh (ξ 0) + Real.cos (ξ 1) := by
    linarith [Real.one_le_cosh (ξ 0), Real.neg_one_le_cos (ξ 1)]
  exact norm_eq_of_sq_eq hsq (norm_nonneg _) (mul_nonneg (by linarith) hsum)

/-- Distance from the second focus `(R, 0)` for `shiftedElliptic2D R` when `0 ≤ R`. -/
theorem norm_sub_focus_shiftedElliptic2D {R : ℝ} (hR : 0 ≤ R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖shiftedElliptic2D R ξ - EuclideanSpace.single 0 R‖ =
      (R / 2) * (Real.cosh (ξ 0) - Real.cos (ξ 1)) := by
  have hsq : ‖shiftedElliptic2D R ξ - EuclideanSpace.single 0 R‖ ^ 2 =
      ((R / 2) * (Real.cosh (ξ 0) - Real.cos (ξ 1))) ^ 2 := by
    rw [norm_sq_fin2]
    have h0 : (EuclideanSpace.single (0 : Fin 2) R) 0 = R := by simp
    have h1 : (EuclideanSpace.single (0 : Fin 2) R) 1 = 0 := by simp
    simp only [PiLp.sub_apply, shiftedElliptic2D_apply_0, shiftedElliptic2D_apply_1, h0, h1,
      sub_zero]
    have hh := Real.cosh_sq_sub_sinh_sq (ξ 0)
    have hc := Real.cos_sq_add_sin_sq (ξ 1)
    linear_combination
      -(R / 2) ^ 2 * Real.sin (ξ 1) ^ 2 * hh + (R / 2) ^ 2 * (Real.cosh (ξ 0) ^ 2 - 1) * hc
  have hdiff : 0 ≤ Real.cosh (ξ 0) - Real.cos (ξ 1) := by
    linarith [Real.one_le_cosh (ξ 0), Real.cos_le_one (ξ 1)]
  exact norm_eq_of_sq_eq hsq (norm_nonneg _) (mul_nonneg (by linarith) hdiff)

/-- Sum of focal distances in `shiftedElliptic2D R` equals `R cosh ξ` for `0 ≤ R`. -/
theorem focal_sum_shiftedElliptic2D {R : ℝ} (hR : 0 ≤ R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖shiftedElliptic2D R ξ‖ + ‖shiftedElliptic2D R ξ - EuclideanSpace.single 0 R‖ =
      R * Real.cosh (ξ 0) := by
  rw [norm_shiftedElliptic2D hR ξ, norm_sub_focus_shiftedElliptic2D hR ξ]
  ring

/-- Difference of focal distances in `shiftedElliptic2D R` equals `R cos η` for `0 ≤ R`. -/
theorem focal_diff_shiftedElliptic2D {R : ℝ} (hR : 0 ≤ R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖shiftedElliptic2D R ξ‖ - ‖shiftedElliptic2D R ξ - EuclideanSpace.single 0 R‖ =
      R * Real.cos (ξ 1) := by
  rw [norm_shiftedElliptic2D hR ξ, norm_sub_focus_shiftedElliptic2D hR ξ]
  ring

/-- Squared Euclidean norm of `spherical3D ξ` equals `ξ 0 ^ 2`. -/
theorem norm_sq_spherical3D (ξ : EuclideanSpace ℝ (Fin 3)) : ‖spherical3D ξ‖ ^ 2 = ξ 0 ^ 2 := by
  rw [norm_sq_fin3]
  simp only [spherical3D_apply_0, spherical3D_apply_1, spherical3D_apply_2]
  linear_combination ξ 0 ^ 2 * Real.sin (ξ 1) ^ 2 * Real.cos_sq_add_sin_sq (ξ 2) +
    ξ 0 ^ 2 * Real.cos_sq_add_sin_sq (ξ 1)

/-- Squared Euclidean norm of `parabolic3D ξ` equals `((ξ 0 + ξ 1) / 2) ^ 2` for `ξ 0, ξ 1 ≥ 0`. -/
theorem norm_sq_parabolic3D {ξ : EuclideanSpace ℝ (Fin 3)} (hμ : 0 ≤ ξ 0) (hν : 0 ≤ ξ 1) :
    ‖parabolic3D ξ‖ ^ 2 = ((ξ 0 + ξ 1) / 2) ^ 2 := by
  rw [norm_sq_fin3]
  simp only [parabolic3D_apply_0, parabolic3D_apply_1, parabolic3D_apply_2]
  have hsq : Real.sqrt (ξ 0 * ξ 1) ^ 2 = ξ 0 * ξ 1 := Real.sq_sqrt (mul_nonneg hμ hν)
  linear_combination Real.sqrt (ξ 0 * ξ 1) ^ 2 * Real.cos_sq_add_sin_sq (ξ 2) + hsq

/-- Squared Euclidean norm of `doublePolar4D ξ` equals `ξ 0 ^ 2 + ξ 2 ^ 2`. -/
theorem norm_sq_doublePolar4D (ξ : EuclideanSpace ℝ (Fin 4)) :
    ‖doublePolar4D ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 2 ^ 2 := by
  rw [norm_sq_fin4]
  simp only [doublePolar4D_apply_0, doublePolar4D_apply_1, doublePolar4D_apply_2,
    doublePolar4D_apply_3]
  linear_combination ξ 0 ^ 2 * Real.cos_sq_add_sin_sq (ξ 1) +
    ξ 2 ^ 2 * Real.cos_sq_add_sin_sq (ξ 3)

/-- Squared Euclidean norm of `canonicalSpherical4D ξ` equals `ξ 0 ^ 2`. -/
theorem norm_sq_canonicalSpherical4D (ξ : EuclideanSpace ℝ (Fin 4)) :
    ‖canonicalSpherical4D ξ‖ ^ 2 = ξ 0 ^ 2 := by
  rw [norm_sq_fin4]
  simp only [canonicalSpherical4D_apply_0, canonicalSpherical4D_apply_1,
    canonicalSpherical4D_apply_2, canonicalSpherical4D_apply_3]
  linear_combination
    ξ 0 ^ 2 * Real.sin (ξ 1) ^ 2 * Real.sin (ξ 2) ^ 2 * Real.cos_sq_add_sin_sq (ξ 3) +
      ξ 0 ^ 2 * Real.sin (ξ 1) ^ 2 * Real.cos_sq_add_sin_sq (ξ 2) +
      ξ 0 ^ 2 * Real.cos_sq_add_sin_sq (ξ 1)

/-- Squared Euclidean norm of `euler4D ξ` equals `ξ 0 ^ 2`. -/
theorem norm_sq_euler4D (ξ : EuclideanSpace ℝ (Fin 4)) : ‖euler4D ξ‖ ^ 2 = ξ 0 ^ 2 := by
  rw [norm_sq_fin4]
  simp only [euler4D_apply_0, euler4D_apply_1, euler4D_apply_2, euler4D_apply_3]
  linear_combination
    ξ 0 ^ 2 * Real.cos (ξ 2 / 2) ^ 2 * Real.cos_sq_add_sin_sq ((ξ 1 + ξ 3) / 2) +
      ξ 0 ^ 2 * Real.sin (ξ 2 / 2) ^ 2 * Real.cos_sq_add_sin_sq ((ξ 1 - ξ 3) / 2) +
      ξ 0 ^ 2 * Real.cos_sq_add_sin_sq (ξ 2 / 2)

/-- Squared Euclidean norm of `spheroidal4D d ξ` equals `d ^ 2 * (ξ 0 + ξ 1) / 2` on `ξ 0 ≥ 1`,
`|ξ 1| ≤ 1`. -/
theorem norm_sq_spheroidal4D (d : ℝ) {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 1 ≤ ξ 0) (hη : |ξ 1| ≤ 1) :
    ‖spheroidal4D d ξ‖ ^ 2 = d ^ 2 * (ξ 0 + ξ 1) / 2 := by
  rw [norm_sq_fin4]
  simp only [spheroidal4D_apply_0, spheroidal4D_apply_1, spheroidal4D_apply_2,
    spheroidal4D_apply_3]
  have hη_b := abs_le.mp hη
  have hs1 : Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) ^ 2 = (ξ 0 + 1) * (1 + ξ 1) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hs2 : Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) ^ 2 = (ξ 0 - 1) * (1 - ξ 1) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  linear_combination
    (d / 2) ^ 2 * Real.sqrt ((ξ 0 + 1) * (1 + ξ 1)) ^ 2 *
        Real.cos_sq_add_sin_sq ((ξ 2 + ξ 3) / 2) +
      (d / 2) ^ 2 * Real.sqrt ((ξ 0 - 1) * (1 - ξ 1)) ^ 2 *
        Real.cos_sq_add_sin_sq ((ξ 2 - ξ 3) / 2) +
      (d / 2) ^ 2 * hs1 + (d / 2) ^ 2 * hs2

/-! ### Section 5: Jacobian Determinants -/

/-- Jacobian determinant of `polar2D` equals the radial coordinate `ξ 0`. -/
theorem jacobianDet_polar2D (ξ : EuclideanSpace ℝ (Fin 2)) : jacobianDet polar2D ξ = ξ 0 := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ polar2D y 0)
      (eval2 (Real.cos (ξ 1)) (-Real.sin (ξ 1) * ξ 0)) ξ := by
    simp only [polar2D_apply_0]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_cos_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval2_apply, projCLM]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ polar2D y 1)
      (eval2 (Real.sin (ξ 1)) (Real.cos (ξ 1) * ξ 0)) ξ := by
    simp only [polar2D_apply_1]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_sin_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval2_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_two]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, eval2_single_0, eval2_single_1]
  linear_combination ξ 0 * Real.cos_sq_add_sin_sq (ξ 1)

/-- Jacobian determinant of `parabolic2D` equals `ξ 0 ^ 2 + ξ 1 ^ 2`. -/
theorem jacobianDet_parabolic2D (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet parabolic2D ξ = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ parabolic2D y 0)
      (eval2 (ξ 0) (-ξ 1)) ξ := by
    simp only [parabolic2D_apply_0]
    convert hasFDerivAt_div_const
      (((hasFDerivAt_proj 0 ξ).pow 2).sub ((hasFDerivAt_proj 1 ξ).pow 2)) 2 using 1
    ext v; simp [eval2_apply, projCLM]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ parabolic2D y 1)
      (eval2 (ξ 1) (ξ 0)) ξ := by
    simp only [parabolic2D_apply_1]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_proj 1 ξ) using 1
    ext v; simp [eval2_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_two]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, eval2_single_0, eval2_single_1]
  ring

/-- Jacobian determinant of `rotatedParabolic2D` equals `-(ξ 0 ^ 2 + ξ 1 ^ 2)`. -/
theorem jacobianDet_rotatedParabolic2D (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet rotatedParabolic2D ξ = -(ξ 0 ^ 2 + ξ 1 ^ 2) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ rotatedParabolic2D y 0)
      (eval2 (ξ 1) (ξ 0)) ξ := by
    simp only [rotatedParabolic2D_apply_0]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_proj 1 ξ) using 1
    ext v; simp [eval2_apply, projCLM]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ rotatedParabolic2D y 1)
      (eval2 (ξ 0) (-ξ 1)) ξ := by
    simp only [rotatedParabolic2D_apply_1]
    convert hasFDerivAt_div_const
      (((hasFDerivAt_proj 0 ξ).pow 2).sub ((hasFDerivAt_proj 1 ξ).pow 2)) 2 using 1
    ext v; simp [eval2_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_two]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, eval2_single_0, eval2_single_1]
  ring

/-- Jacobian determinant of `elliptic2D R` equals `(R / 2) ^ 2 * (cosh² ξ - cos² η)`. -/
theorem jacobianDet_elliptic2D (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet (elliptic2D R) ξ =
      (R / 2) ^ 2 * (Real.cosh (ξ 0) ^ 2 - Real.cos (ξ 1) ^ 2) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ elliptic2D R y 0)
      (eval2 ((R / 2) * Real.sinh (ξ 0) * Real.cos (ξ 1))
        (-(R / 2) * Real.cosh (ξ 0) * Real.sin (ξ 1))) ξ := by
    simp only [elliptic2D_apply_0]
    convert ((hasFDerivAt_cosh_comp (hasFDerivAt_proj 0 ξ)).const_mul (R / 2)).mul
      (hasFDerivAt_cos_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval2_apply, projCLM]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ elliptic2D R y 1)
      (eval2 ((R / 2) * Real.cosh (ξ 0) * Real.sin (ξ 1))
        ((R / 2) * Real.sinh (ξ 0) * Real.cos (ξ 1))) ξ := by
    simp only [elliptic2D_apply_1]
    convert ((hasFDerivAt_sinh_comp (hasFDerivAt_proj 0 ξ)).const_mul (R / 2)).mul
      (hasFDerivAt_sin_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval2_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_two]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, eval2_single_0, eval2_single_1]
  linear_combination
    -(R / 2) ^ 2 * Real.cos (ξ 1) ^ 2 * Real.cosh_sq_sub_sinh_sq (ξ 0) +
      (R / 2) ^ 2 * Real.cosh (ξ 0) ^ 2 * Real.cos_sq_add_sin_sq (ξ 1)

/-- Jacobian determinant of `shiftedElliptic2D R` equals `(R / 2) ^ 2 * (cosh² ξ - cos² η)`. -/
theorem jacobianDet_shiftedElliptic2D (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet (shiftedElliptic2D R) ξ =
      (R / 2) ^ 2 * (Real.cosh (ξ 0) ^ 2 - Real.cos (ξ 1) ^ 2) := by
  have heq : ∀ y : EuclideanSpace ℝ (Fin 2),
      shiftedElliptic2D R y = elliptic2D R y + EuclideanSpace.single 0 (R / 2) := by
    intro y; ext i; fin_cases i
    · simp [shiftedElliptic2D_apply_0, elliptic2D_apply_0]; ring
    · simp [shiftedElliptic2D_apply_1, elliptic2D_apply_1]
  have hmat : jacobianMatrix (shiftedElliptic2D R) ξ = jacobianMatrix (elliptic2D R) ξ := by
    ext i j
    simp only [jacobianMatrix_apply, partialDeriv_eq_fderiv]
    have hfun : (fun y ↦ shiftedElliptic2D R y i) =
        fun y ↦ elliptic2D R y i + (EuclideanSpace.single (0 : Fin 2) (R / 2)) i := by
      funext y; rw [heq y]; rfl
    rw [hfun, fderiv_add_const]
  rw [jacobianDet_eq_det, hmat, ← jacobianDet_eq_det, jacobianDet_elliptic2D]

/-- Jacobian determinant of `spherical3D` equals `r² sin θ`. -/
theorem jacobianDet_spherical3D (ξ : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet spherical3D ξ = ξ 0 ^ 2 * Real.sin (ξ 1) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ spherical3D y 0)
      (eval3 (Real.sin (ξ 1) * Real.cos (ξ 2))
        (ξ 0 * Real.cos (ξ 1) * Real.cos (ξ 2))
        (-ξ 0 * Real.sin (ξ 1) * Real.sin (ξ 2))) ξ := by
    simp only [spherical3D_apply_0]
    convert ((hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_sin_comp (hasFDerivAt_proj 1 ξ))).mul
      (hasFDerivAt_cos_comp (hasFDerivAt_proj 2 ξ)) using 1
    ext v; simp [eval3_apply, projCLM]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ spherical3D y 1)
      (eval3 (Real.sin (ξ 1) * Real.sin (ξ 2))
        (ξ 0 * Real.cos (ξ 1) * Real.sin (ξ 2))
        (ξ 0 * Real.sin (ξ 1) * Real.cos (ξ 2))) ξ := by
    simp only [spherical3D_apply_1]
    convert ((hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_sin_comp (hasFDerivAt_proj 1 ξ))).mul
      (hasFDerivAt_sin_comp (hasFDerivAt_proj 2 ξ)) using 1
    ext v; simp [eval3_apply, projCLM]; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ spherical3D y 2)
      (eval3 (Real.cos (ξ 1)) (-ξ 0 * Real.sin (ξ 1)) 0) ξ := by
    simp only [spherical3D_apply_2]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_cos_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval3_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_three]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, partialDeriv_of_hasFDerivAt h2,
    eval3_single_0, eval3_single_1, eval3_single_2]
  have hθ := Real.cos_sq_add_sin_sq (ξ 1)
  have hφ := Real.cos_sq_add_sin_sq (ξ 2)
  linear_combination
    ξ 0 ^ 2 * Real.sin (ξ 1) * Real.cos (ξ 1) ^ 2 * hφ +
      ξ 0 ^ 2 * Real.sin (ξ 1) ^ 3 * hφ + ξ 0 ^ 2 * Real.sin (ξ 1) * hθ

/-- Jacobian determinant of `prolateSpheroidal3D R` on `{1 < ξ 0, |ξ 1| < 1}` equals
`-(R / 2) ^ 3 * (ξ 0 ^ 2 - ξ 1 ^ 2)`. -/
theorem jacobianDet_prolateSpheroidal3D (R : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : 1 < ξ 0) (hη : |ξ 1| < 1) :
    jacobianDet (prolateSpheroidal3D R) ξ = -(R / 2) ^ 3 * (ξ 0 ^ 2 - ξ 1 ^ 2) := by
  have hη_b := abs_lt.mp hη
  have h1 : 0 < ξ 0 ^ 2 - 1 := by nlinarith
  have h2 : 0 < 1 - ξ 1 ^ 2 := by nlinarith
  have hrad_pos : 0 < (ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2) := mul_pos h1 h2
  set s := Real.sqrt ((ξ 0 ^ 2 - 1) * (1 - ξ 1 ^ 2))
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hrad_pos
  have hs_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.sqrt ((y 0 ^ 2 - 1) * (1 - y 1 ^ 2)))
      (eval3 (ξ 0 * (1 - ξ 1 ^ 2) / s) (-ξ 1 * (ξ 0 ^ 2 - 1) / s) 0) ξ := by
    have hu : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 ^ 2 - 1) * (1 - y 1 ^ 2))
        (eval3 (2 * ξ 0 * (1 - ξ 1 ^ 2)) (-2 * ξ 1 * (ξ 0 ^ 2 - 1)) 0) ξ := by
      have hu0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2 - 1)
          (eval3 (2 * ξ 0) 0 0) ξ := by
        convert ((hasFDerivAt_proj 0 ξ).pow 2).sub_const 1 using 1
        ext v; simp [eval3_apply, projCLM]
      have hu1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - y 1 ^ 2)
          (eval3 0 (-2 * ξ 1) 0) ξ := by
        convert (hasFDerivAt_const 1 ξ).sub ((hasFDerivAt_proj 1 ξ).pow 2) using 1
        ext v; simp [eval3_apply, projCLM]
      convert hu0.mul hu1 using 1
      ext v; simp [eval3_apply]; ring
    convert hasFDerivAt_sqrt_comp hu (ne_of_gt hrad_pos) using 1
    ext v; simp [eval3_apply, s]; ring
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ prolateSpheroidal3D R y 0)
      (eval3 ((R / 2) * (ξ 0 * (1 - ξ 1 ^ 2) / s) * Real.cos (ξ 2))
        ((R / 2) * (-ξ 1 * (ξ 0 ^ 2 - 1) / s) * Real.cos (ξ 2))
        (-(R / 2) * s * Real.sin (ξ 2))) ξ := by
    simp only [prolateSpheroidal3D_apply_0]
    convert (hs_fd.const_mul (R / 2)).mul (hasFDerivAt_cos_comp (hasFDerivAt_proj 2 ξ)) using 1
    ext v; simp [eval3_apply, projCLM, s]; ring
  have h1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ prolateSpheroidal3D R y 1)
      (eval3 ((R / 2) * (ξ 0 * (1 - ξ 1 ^ 2) / s) * Real.sin (ξ 2))
        ((R / 2) * (-ξ 1 * (ξ 0 ^ 2 - 1) / s) * Real.sin (ξ 2))
        ((R / 2) * s * Real.cos (ξ 2))) ξ := by
    simp only [prolateSpheroidal3D_apply_1]
    convert (hs_fd.const_mul (R / 2)).mul (hasFDerivAt_sin_comp (hasFDerivAt_proj 2 ξ)) using 1
    ext v; simp [eval3_apply, projCLM, s]; ring
  have h2' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ prolateSpheroidal3D R y 2)
      (eval3 ((R / 2) * ξ 1) ((R / 2) * ξ 0) 0) ξ := by
    simp only [prolateSpheroidal3D_apply_2]
    convert ((hasFDerivAt_proj 0 ξ).const_mul (R / 2)).mul (hasFDerivAt_proj 1 ξ) using 1
    ext v; simp [eval3_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_three]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1', partialDeriv_of_hasFDerivAt h2',
    eval3_single_0, eval3_single_1, eval3_single_2]
  have hφ := Real.cos_sq_add_sin_sq (ξ 2)
  field_simp [hs_ne]
  linear_combination -R ^ 3 * s ^ 2 * (ξ 0 ^ 2 - ξ 1 ^ 2) * hφ

/-- Jacobian determinant of `shiftedProlateSpheroidal3D R` on `{1 < ξ 0, |ξ 1| < 1}` equals
`-(R / 2) ^ 3 * (ξ 0 ^ 2 - ξ 1 ^ 2)`. -/
theorem jacobianDet_shiftedProlateSpheroidal3D (R : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : 1 < ξ 0) (hη : |ξ 1| < 1) :
    jacobianDet (shiftedProlateSpheroidal3D R) ξ = -(R / 2) ^ 3 * (ξ 0 ^ 2 - ξ 1 ^ 2) := by
  have heq : ∀ y : EuclideanSpace ℝ (Fin 3),
      shiftedProlateSpheroidal3D R y = prolateSpheroidal3D R y + EuclideanSpace.single 2 (R / 2) :=
    by
    intro y; ext i; fin_cases i
    · simp [shiftedProlateSpheroidal3D_apply_0, prolateSpheroidal3D_apply_0]
    · simp [shiftedProlateSpheroidal3D_apply_1, prolateSpheroidal3D_apply_1]
    · simp [shiftedProlateSpheroidal3D_apply_2, prolateSpheroidal3D_apply_2]
      ring
  have hmat : jacobianMatrix (shiftedProlateSpheroidal3D R) ξ =
      jacobianMatrix (prolateSpheroidal3D R) ξ := by
    ext i j
    simp only [jacobianMatrix_apply, partialDeriv_eq_fderiv]
    have hfun : (fun y ↦ shiftedProlateSpheroidal3D R y i) =
        fun y ↦ prolateSpheroidal3D R y i + (EuclideanSpace.single (2 : Fin 3) (R / 2)) i := by
      funext y; rw [heq y]; rfl
    rw [hfun, fderiv_add_const]
  rw [jacobianDet_eq_det, hmat, ← jacobianDet_eq_det, jacobianDet_prolateSpheroidal3D R hξ hη]

/-- Jacobian determinant of `doublePolar4D` equals `ξ 0 * ξ 2`. -/
theorem jacobianDet_doublePolar4D (ξ : EuclideanSpace ℝ (Fin 4)) :
    jacobianDet doublePolar4D ξ = ξ 0 * ξ 2 := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ doublePolar4D y 0)
      (eval4 (Real.cos (ξ 1)) (-ξ 0 * Real.sin (ξ 1)) 0 0) ξ := by
    simp only [doublePolar4D_apply_0]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_cos_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval4_apply, projCLM]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ doublePolar4D y 1)
      (eval4 (Real.sin (ξ 1)) (ξ 0 * Real.cos (ξ 1)) 0 0) ξ := by
    simp only [doublePolar4D_apply_1]
    convert (hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_sin_comp (hasFDerivAt_proj 1 ξ)) using 1
    ext v; simp [eval4_apply, projCLM]; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ doublePolar4D y 2)
      (eval4 0 0 (Real.cos (ξ 3)) (-ξ 2 * Real.sin (ξ 3))) ξ := by
    simp only [doublePolar4D_apply_2]
    convert (hasFDerivAt_proj 2 ξ).mul (hasFDerivAt_cos_comp (hasFDerivAt_proj 3 ξ)) using 1
    ext v; simp [eval4_apply, projCLM]; ring
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ doublePolar4D y 3)
      (eval4 0 0 (Real.sin (ξ 3)) (ξ 2 * Real.cos (ξ 3))) ξ := by
    simp only [doublePolar4D_apply_3]
    convert (hasFDerivAt_proj 2 ξ).mul (hasFDerivAt_sin_comp (hasFDerivAt_proj 3 ξ)) using 1
    ext v; simp [eval4_apply, projCLM]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_four]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, partialDeriv_of_hasFDerivAt h2,
    partialDeriv_of_hasFDerivAt h3, eval4_single_0, eval4_single_1, eval4_single_2, eval4_single_3]
  have h1c := Real.cos_sq_add_sin_sq (ξ 1)
  have h3c := Real.cos_sq_add_sin_sq (ξ 3)
  linear_combination
    ξ 0 * ξ 2 * Real.cos (ξ 3) ^ 2 * h1c + ξ 0 * ξ 2 * Real.sin (ξ 3) ^ 2 * h1c +
      ξ 0 * ξ 2 * h3c

private theorem euler_det_alg (u c s ca sa cb sb : ℝ) (hc : c ^ 2 + s ^ 2 = 1)
    (hca : ca ^ 2 + sa ^ 2 = 1) (hcb : cb ^ 2 + sb ^ 2 = 1) :
    c * ca * ((u / 2 * c * ca) * ((u / 2 * c * cb) * (-(u / 2 * s * cb)) -
          (u / 2 * s * sb) * (u / 2 * c * sb)) -
        (-(u / 2 * s * sa)) * ((-(u / 2 * s * sb)) * (-(u / 2 * s * cb)) -
          (u / 2 * s * sb) * (u / 2 * s * cb)) +
        (u / 2 * c * ca) * ((-(u / 2 * s * sb)) * (u / 2 * c * sb) -
          (u / 2 * c * cb) * (u / 2 * s * cb))) -
      (-(u / 2 * c * sa)) * (c * sa * ((u / 2 * c * cb) * (-(u / 2 * s * cb)) -
          (u / 2 * s * sb) * (u / 2 * c * sb)) -
        (-(u / 2 * s * sa)) * (s * cb * (-(u / 2 * s * cb)) -
          (u / 2 * s * sb) * (s * sb)) +
        (u / 2 * c * ca) * (s * cb * (u / 2 * c * sb) -
          (u / 2 * c * cb) * (s * sb))) +
      (-(u / 2 * s * ca)) * (c * sa * ((-(u / 2 * s * sb)) * (-(u / 2 * s * cb)) -
          (u / 2 * s * sb) * (u / 2 * s * cb)) -
        (u / 2 * c * ca) * (s * cb * (-(u / 2 * s * cb)) -
          (u / 2 * s * sb) * (s * sb)) +
        (u / 2 * c * ca) * (s * cb * (u / 2 * s * cb) -
          (-(u / 2 * s * sb)) * (s * sb))) -
      (-(u / 2 * c * sa)) * (c * sa * ((-(u / 2 * s * sb)) * (u / 2 * c * sb) -
          (u / 2 * c * cb) * (u / 2 * s * cb)) -
        (u / 2 * c * ca) * (s * cb * (u / 2 * c * sb) -
          (u / 2 * c * cb) * (s * sb)) +
        (-(u / 2 * s * sa)) * (s * cb * (u / 2 * s * cb) -
          (-(u / 2 * s * sb)) * (s * sb))) =
      -(u ^ 3 * (2 * s * c)) / 8 := by
  have h1 : (u / 2 * c * cb) * (-(u / 2 * s * cb)) - (u / 2 * s * sb) * (u / 2 * c * sb) =
      -(u ^ 2 / 4 * c * s) := by linear_combination -u ^ 2 / 4 * c * s * hcb
  have h2 : (-(u / 2 * s * sb)) * (-(u / 2 * s * cb)) - (u / 2 * s * sb) * (u / 2 * s * cb) = 0 :=
    by ring
  have h3 : (-(u / 2 * s * sb)) * (u / 2 * c * sb) - (u / 2 * c * cb) * (u / 2 * s * cb) =
      -(u ^ 2 / 4 * c * s) := by linear_combination -u ^ 2 / 4 * c * s * hcb
  have h4 : s * cb * (-(u / 2 * s * cb)) - (u / 2 * s * sb) * (s * sb) = -(u / 2 * s ^ 2) := by
    linear_combination -u / 2 * s ^ 2 * hcb
  have h5 : s * cb * (u / 2 * c * sb) - (u / 2 * c * cb) * (s * sb) = 0 := by ring
  have h6 : s * cb * (u / 2 * s * cb) - (-(u / 2 * s * sb)) * (s * sb) = u / 2 * s ^ 2 := by
    linear_combination u / 2 * s ^ 2 * hcb
  rw [h1, h2, h3, h4, h5, h6]
  linear_combination -(u ^ 3 / 4) * c * s * (c ^ 2 * hca) -
    (u ^ 3 / 4) * c * s * (s ^ 2 * hca) - (u ^ 3 / 4) * c * s * hc

/-- Jacobian determinant of `euler4D` equals `-ξ 0 ^ 3 * sin (ξ 2) / 8`. -/
theorem jacobianDet_euler4D (ξ : EuclideanSpace ℝ (Fin 4)) :
    jacobianDet euler4D ξ = -(ξ 0 ^ 3 * Real.sin (ξ 2)) / 8 := by
  set u := ξ 0; set c := Real.cos (ξ 2 / 2); set s := Real.sin (ξ 2 / 2)
  set ca := Real.cos ((ξ 1 + ξ 3) / 2); set sa := Real.sin ((ξ 1 + ξ 3) / 2)
  set cb := Real.cos ((ξ 1 - ξ 3) / 2); set sb := Real.sin ((ξ 1 - ξ 3) / 2)
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 + y 3) / 2)
      (eval4 0 (1 / 2) 0 (1 / 2)) ξ := by
    convert hasFDerivAt_div_const ((hasFDerivAt_proj 1 ξ).add (hasFDerivAt_proj 3 ξ)) 2 using 1
    ext v; simp [eval4_apply, projCLM]
  have hm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 - y 3) / 2)
      (eval4 0 (1 / 2) 0 (-1 / 2)) ξ := by
    convert hasFDerivAt_div_const ((hasFDerivAt_proj 1 ξ).sub (hasFDerivAt_proj 3 ξ)) 2 using 1
    ext v; simp [eval4_apply, projCLM]; ring
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2 / 2)
      (eval4 0 0 (1 / 2) 0) ξ := by
    convert hasFDerivAt_div_const (hasFDerivAt_proj 2 ξ) 2 using 1
    ext v; simp [eval4_apply, projCLM]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ euler4D y 0)
      (eval4 (c * ca) (-(u / 2 * c * sa)) (-(u / 2 * s * ca)) (-(u / 2 * c * sa))) ξ := by
    simp only [euler4D_apply_0]
    convert ((hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_cos_comp hb)).mul
      (hasFDerivAt_cos_comp hp) using 1
    ext v; simp [eval4_apply, projCLM, u, c, s, ca, sa]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ euler4D y 1)
      (eval4 (c * sa) (u / 2 * c * ca) (-(u / 2 * s * sa)) (u / 2 * c * ca)) ξ := by
    simp only [euler4D_apply_1]
    convert ((hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_cos_comp hb)).mul
      (hasFDerivAt_sin_comp hp) using 1
    ext v; simp [eval4_apply, projCLM, u, c, s, ca, sa]; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ euler4D y 2)
      (eval4 (s * cb) (-(u / 2 * s * sb)) (u / 2 * c * cb) (u / 2 * s * sb)) ξ := by
    simp only [euler4D_apply_2]
    convert ((hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_sin_comp hb)).mul
      (hasFDerivAt_cos_comp hm) using 1
    ext v; simp [eval4_apply, projCLM, u, c, s, cb, sb]; ring
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ euler4D y 3)
      (eval4 (s * sb) (u / 2 * s * cb) (u / 2 * c * sb) (-(u / 2 * s * cb))) ξ := by
    simp only [euler4D_apply_3]
    convert ((hasFDerivAt_proj 0 ξ).mul (hasFDerivAt_sin_comp hb)).mul
      (hasFDerivAt_sin_comp hm) using 1
    ext v; simp [eval4_apply, projCLM, u, c, s, cb, sb]; ring
  rw [jacobianDet_eq_det, Matrix.det_fin_four]
  simp only [jacobianMatrix_apply, partialDeriv_of_hasFDerivAt h0,
    partialDeriv_of_hasFDerivAt h1, partialDeriv_of_hasFDerivAt h2,
    partialDeriv_of_hasFDerivAt h3, eval4_single_0, eval4_single_1, eval4_single_2, eval4_single_3]
  have hsin : Real.sin (ξ 2) = 2 * s * c := by
    rw [show ξ 2 = 2 * (ξ 2 / 2) by ring, Real.sin_two_mul]
  rw [hsin]
  exact euler_det_alg u c s ca sa cb sb
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)

/-! ### Section 6: Asymptotic Focal Limits (`R → 0` and `R → +∞`) -/

/-- In the small-focal-separation limit `R → 0`, the semi-major axis `(r₁ + r₂(R)) / 2`
converges to `r₁ = √(x² + y²)`. -/
theorem tendsto_elliptic_radius_zero (x y : ℝ) :
    Tendsto (fun R : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt ((x - R) ^ 2 + y ^ 2)) / 2)
      (𝓝 0) (𝓝 (Real.sqrt (x ^ 2 + y ^ 2))) := by
  have hr2 : Tendsto (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2))
      (𝓝 0) (𝓝 (Real.sqrt (x ^ 2 + y ^ 2))) := by
    have hcont : Continuous (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2)) := by fun_prop
    simpa using hcont.tendsto 0
  have hsum : Tendsto
      (fun R : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt ((x - R) ^ 2 + y ^ 2)) / 2)
      (𝓝 0) (𝓝 ((Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt (x ^ 2 + y ^ 2)) / 2)) :=
    (tendsto_const_nhds.add hr2).div_const 2
  simpa [add_halves] using hsum

/-- In the punctured small-focal-separation limit `R → 0`, `(r₁ - r₂(R)) / R` converges to
`x / r₁ = cos φ` whenever `(x, y) ≠ (0, 0)`. -/
theorem tendsto_elliptic_angle_zero {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    Tendsto
      (fun R : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2) - Real.sqrt ((x - R) ^ 2 + y ^ 2)) / R)
      (𝓝[≠] 0) (𝓝 (x / Real.sqrt (x ^ 2 + y ^ 2))) := by
  set r₁ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hpos
  have heq :
      (fun R : ℝ ↦ (r₁ - Real.sqrt ((x - R) ^ 2 + y ^ 2)) / R) =ᶠ[𝓝[≠] 0]
        fun R ↦ (2 * x - R) / (r₁ + Real.sqrt ((x - R) ^ 2 + y ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with R hR
    change R ≠ 0 at hR
    have hr₂_nonneg : 0 ≤ Real.sqrt ((x - R) ^ 2 + y ^ 2) := Real.sqrt_nonneg _
    have hden : r₁ + Real.sqrt ((x - R) ^ 2 + y ^ 2) ≠ 0 := by linarith
    have hsq1 : r₁ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hsq2 : Real.sqrt ((x - R) ^ 2 + y ^ 2) ^ 2 = (x - R) ^ 2 + y ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp [hR, hden]
    linear_combination hsq1 - hsq2
  have hr2 : Tendsto (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2)) (𝓝[≠] 0) (𝓝 r₁) := by
    have hcont : Continuous (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2)) := by fun_prop
    have h0 : Tendsto (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2)) (𝓝 0) (𝓝 r₁) := by
      simpa [r₁] using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun R : ℝ ↦ 2 * x - R) (𝓝[≠] 0) (𝓝 (2 * x)) := by
    have h0 : Tendsto (fun R : ℝ ↦ 2 * x - R) (𝓝 0) (𝓝 (2 * x)) := by
      simpa using (tendsto_const_nhds (x := 2 * x)).sub (continuous_id.tendsto 0)
    exact h0.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun R : ℝ ↦ r₁ + Real.sqrt ((x - R) ^ 2 + y ^ 2))
      (𝓝[≠] 0) (𝓝 (2 * r₁)) := by
    simpa [two_mul] using (tendsto_const_nhds (x := r₁)).add hr2
  have hquot := hnum.div hden_lim (by positivity)
  have hlim : (2 * x) / (2 * r₁) = x / r₁ := by field_simp [ne_of_gt hr₁_pos]
  rw [hlim] at hquot
  exact hquot.congr' heq.symm

/-- Right-hand limit `R → 0⁺` version of `tendsto_elliptic_angle_zero`. -/
theorem tendsto_elliptic_angle_zero_nhdsGT {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    Tendsto
      (fun R : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2) - Real.sqrt ((x - R) ^ 2 + y ^ 2)) / R)
      (𝓝[>] 0) (𝓝 (x / Real.sqrt (x ^ 2 + y ^ 2))) :=
  (tendsto_elliptic_angle_zero hpos).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

private theorem tendsto_focal_diff_atTop (x y : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2) - R) atTop (𝓝 (-x)) := by
  have hdiv : Tendsto (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2) / R) atTop (𝓝 1) := by
    have heq : (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2) / R) =ᶠ[atTop]
        fun R ↦ Real.sqrt ((x / R - 1) ^ 2 + (y / R) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hR_ne : R ≠ 0 := ne_of_gt hR
      rw [← Real.sqrt_sq (le_of_lt hR), ← Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hR)]
      congr 1
      field_simp [hR_ne]
    have hxR : Tendsto (fun R : ℝ ↦ x / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hyR : Tendsto (fun R : ℝ ↦ y / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinner : Tendsto (fun R : ℝ ↦ (x / R - 1) ^ 2 + (y / R) ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun R : ℝ ↦ (x / R - 1) ^ 2 + (y / R) ^ 2) atTop
          (𝓝 ((0 - 1 : ℝ) ^ 2 + 0 ^ 2)) :=
        ((hxR.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).add (hyR.pow 2)
      rwa [show ((0 - 1 : ℝ) ^ 2 + 0 ^ 2) = 1 by norm_num] at h0
    simpa using hinner.sqrt.congr' heq.symm
  have heq2 : (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2) - R) =ᶠ[atTop]
      fun R ↦ ((x ^ 2 + y ^ 2) / R - 2 * x) / (Real.sqrt ((x - R) ^ 2 + y ^ 2) / R + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hden_pos : 0 < Real.sqrt ((x - R) ^ 2 + y ^ 2) / R + 1 := by
      have : 0 ≤ Real.sqrt ((x - R) ^ 2 + y ^ 2) / R :=
        div_nonneg (Real.sqrt_nonneg _) (le_of_lt hR)
      linarith
    have hsq : Real.sqrt ((x - R) ^ 2 + y ^ 2) ^ 2 = (x - R) ^ 2 + y ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp [hR_ne, ne_of_gt hden_pos]
    linear_combination hsq
  have hnum : Tendsto (fun R : ℝ ↦ (x ^ 2 + y ^ 2) / R - 2 * x) atTop (𝓝 (-2 * x)) := by
    rw [show (-2 * x : ℝ) = 0 - 2 * x by ring]
    exact ((tendsto_const_nhds (x := x ^ 2 + y ^ 2)).div_atTop tendsto_id).sub
      (tendsto_const_nhds (x := 2 * x))
  have hden : Tendsto (fun R : ℝ ↦ Real.sqrt ((x - R) ^ 2 + y ^ 2) / R + 1) atTop (𝓝 2) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact hdiv.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hquot := hnum.div hden (by norm_num)
  have hlim : (-2 * x) / 2 = -x := by ring
  rw [hlim] at hquot
  exact hquot.congr' heq2.symm

/-- In the large-focal-separation limit `R → +∞`, `r₁ + r₂(R) - R` converges to `r₁ - x`. -/
theorem tendsto_elliptic_parabolic_nu_atTop (x y : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt ((x - R) ^ 2 + y ^ 2) - R)
      atTop (𝓝 (Real.sqrt (x ^ 2 + y ^ 2) - x)) := by
  have h := (tendsto_const_nhds (x := Real.sqrt (x ^ 2 + y ^ 2))).add (tendsto_focal_diff_atTop x y)
  rw [show Real.sqrt (x ^ 2 + y ^ 2) - x = Real.sqrt (x ^ 2 + y ^ 2) + -x by ring]
  exact h.congr fun R ↦ by ring

/-- In the large-focal-separation limit `R → +∞`, `r₁ - r₂(R) + R` converges to `r₁ + x`. -/
theorem tendsto_elliptic_parabolic_mu_atTop (x y : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2) - Real.sqrt ((x - R) ^ 2 + y ^ 2) + R)
      atTop (𝓝 (Real.sqrt (x ^ 2 + y ^ 2) + x)) := by
  have h := (tendsto_const_nhds (x := Real.sqrt (x ^ 2 + y ^ 2))).sub (tendsto_focal_diff_atTop x y)
  rw [show Real.sqrt (x ^ 2 + y ^ 2) + x = Real.sqrt (x ^ 2 + y ^ 2) - -x by ring]
  exact h.congr fun R ↦ by ring

/-! ### Section 7: Positive and Degenerate Jacobian Witnesses -/

/-- Positive witness: `jacobianDet polar2D` at `(2, 0)` equals `2 ≠ 0`. -/
theorem jacobianDet_polar2D_witness_pos :
    jacobianDet polar2D ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]) = 2 ∧
      jacobianDet polar2D ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]) ≠ 0 := by
  rw [jacobianDet_polar2D]; norm_num

/-- Negative (degeneracy) witness: `jacobianDet polar2D` vanishes at `(0, 0)`. -/
theorem jacobianDet_polar2D_witness_zero :
    jacobianDet polar2D ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]) = 0 := by
  rw [jacobianDet_polar2D]; rfl

/-- Positive witness: `jacobianDet (elliptic2D 1)` is strictly positive at `(1, π / 4)`. -/
theorem jacobianDet_elliptic2D_witness_pos :
    0 < jacobianDet (elliptic2D 1) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, Real.pi / 4]) := by
  rw [jacobianDet_elliptic2D]
  have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, Real.pi / 4]) 0 = 1 := by simp
  have h1' : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, Real.pi / 4]) 1 = Real.pi / 4 := by simp
  rw [h0, h1']
  have h1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact mul_pos (by norm_num) (by nlinarith)

/-- Negative (degeneracy) witness: `jacobianDet (elliptic2D 1)` vanishes at `(0, 0)`. -/
theorem jacobianDet_elliptic2D_witness_zero :
    jacobianDet (elliptic2D 1) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]) = 0 := by
  rw [jacobianDet_elliptic2D]; norm_num

/-- Positive witness: `jacobianDet spherical3D` at `(2, π / 2, 0)` equals `4 ≠ 0`. -/
theorem jacobianDet_spherical3D_witness_pos :
    jacobianDet spherical3D ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![2, Real.pi / 2, 0]) = 4 := by
  rw [jacobianDet_spherical3D]; norm_num

/-- Negative (degeneracy) witness: `jacobianDet spherical3D` vanishes at `(1, 0, 0)`. -/
theorem jacobianDet_spherical3D_witness_zero :
    jacobianDet spherical3D ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]) = 0 := by
  rw [jacobianDet_spherical3D]; norm_num

/-- Positive witness: `jacobianDet (prolateSpheroidal3D 2)` at `(2, 0, 0)` equals `-4 ≠ 0`. -/
theorem jacobianDet_prolateSpheroidal3D_witness_pos :
    jacobianDet (prolateSpheroidal3D 2) ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![2, 0, 0]) = -4 :=
  by rw [jacobianDet_prolateSpheroidal3D 2 (by norm_num) (by norm_num)]; norm_num

/-- Positive witness: `jacobianDet doublePolar4D` at `(2, 0, 3, 0)` equals `6 ≠ 0`. -/
theorem jacobianDet_doublePolar4D_witness_pos :
    jacobianDet doublePolar4D ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![2, 0, 3, 0]) = 6 := by
  rw [jacobianDet_doublePolar4D]; norm_num

/-- Negative (degeneracy) witness: `jacobianDet doublePolar4D` vanishes at `(0, 0, 3, 0)`. -/
theorem jacobianDet_doublePolar4D_witness_zero :
    jacobianDet doublePolar4D ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 0, 3, 0]) = 0 := by
  rw [jacobianDet_doublePolar4D]; norm_num

/-- Positive witness: `jacobianDet euler4D` at `(2, 0, π / 2, 0)` equals `-1 ≠ 0`. -/
theorem jacobianDet_euler4D_witness_pos :
    jacobianDet euler4D ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![2, 0, Real.pi / 2, 0]) = -1 := by
  rw [jacobianDet_euler4D]; norm_num

/-- Negative (degeneracy) witness: `jacobianDet euler4D` vanishes at `(2, 0, 0, 0)`. -/
theorem jacobianDet_euler4D_witness_zero :
    jacobianDet euler4D ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![2, 0, 0, 0]) = 0 := by
  rw [jacobianDet_euler4D]; norm_num

end PaperLib.Curvilinear

end
