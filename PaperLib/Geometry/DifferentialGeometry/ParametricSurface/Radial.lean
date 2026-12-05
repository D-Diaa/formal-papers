module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Star-Shaped Radial Surfaces, Two-Chart Spherical Atlas, and Curvature Formulas

This module develops star-shaped radial graphs in `EuclideanSpace ℝ (Fin 3)`, a singularity-free
two-chart spherical atlas related by an explicit `SO(3)` rotation, and closed-form first
fundamental forms, area elements, and sphere curvatures built on
`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic`.

## Main declarations

- `ParametricSurface.radialSurface`, `ParametricSurface.IsRayStarShaped`,
  `ParametricSurface.isRayStarShaped_iff`, `ParametricSurface.isRayStarShaped_radialGraph`,
  `ParametricSurface.isRayStarShaped_sphere_zero`,
  `ParametricSurface.not_isRayStarShaped_singleton_zero`,
  `ParametricSurface.not_isRayStarShaped_offset_sphere`.
- `ParametricSurface.chartADir`, `ParametricSurface.chartBDir`,
  `ParametricSurface.chartADir_mem_sphere`, `ParametricSurface.chartBDir_mem_sphere`,
  `ParametricSurface.chartBTransitionMatrix`, `ParametricSurface.chartBTransitionMatrix_mem_SO3`,
  `ParametricSurface.chartBTransitionEquiv`, `ParametricSurface.chartBDir_eq_transition_chartADir`.
- `ParametricSurface.exists_chartA_or_chartB_mem_Icc`,
  `ParametricSurface.twoChart_sphere_coverage`.
- `ParametricSurface.firstFundForm_radial_of_frame`,
  `ParametricSurface.firstFundForm_det_radial_of_frame`,
  `ParametricSurface.norm_normalCross_radial_of_frame`,
  `ParametricSurface.firstFundForm_radial_chartA`,
  `ParametricSurface.firstFundForm_det_radial_chartA`,
  `ParametricSurface.norm_normalCross_radial_chartA`,
  `ParametricSurface.firstFundForm_radial_chartB`,
  `ParametricSurface.firstFundForm_det_radial_chartB`.
- `ParametricSurface.firstFundForm_sphere_chartA`,
  `ParametricSurface.unitNormal_sphere_chartA`,
  `ParametricSurface.secondFundFormMat_sphere_chartA`,
  `ParametricSurface.weingartenMatrix_sphere_chartA`,
  `ParametricSurface.gaussCurvature_sphere_chartA`.
-/

@[expose] public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Star-shaped radial surfaces and radial graphs -/

section RadialStarShaped

/-- A radial surface parametrization `p ↦ r (p 0, p 1) • dir (p 0, p 1)` in `ℝ³` associated to
a scalar radial profile `r` and direction map `dir`. -/
def radialSurface (r : ℝ × ℝ → ℝ) (dir : ℝ × ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  r (p 0, p 1) • dir (p 0, p 1)

/-- Defining formula for `ParametricSurface.radialSurface`. -/
theorem radialSurface_def (r : ℝ × ℝ → ℝ) (dir : ℝ × ℝ → ℝ³) (p : ℝ²) :
    radialSurface r dir p = r (p 0, p 1) • dir (p 0, p 1) := rfl

@[simp, grind =]
theorem radialSurface_apply (r : ℝ × ℝ → ℝ) (dir : ℝ × ℝ → ℝ³) (p : ℝ²) :
    radialSurface r dir p = r (p 0, p 1) • dir (p 0, p 1) := rfl

/-- A subset `S ⊆ ℝ³` is **ray-star-shaped** about the origin if `0 ∉ S` and every unit ray
`{t • u | t > 0}` (`u ∈ S²`) meets `S` in a unique point. -/
def IsRayStarShaped (S : Set ℝ³) : Prop :=
  (0 : ℝ³) ∉ S ∧ ∀ u : Metric.sphere (0 : ℝ³) 1, ∃! t : ℝ, 0 < t ∧ t • (u : ℝ³) ∈ S

/-- Defining characterization of `ParametricSurface.IsRayStarShaped`. -/
@[simp, grind =]
theorem isRayStarShaped_iff (S : Set ℝ³) :
    IsRayStarShaped S ↔
      (0 : ℝ³) ∉ S ∧ ∀ u : Metric.sphere (0 : ℝ³) 1, ∃! t : ℝ, 0 < t ∧ t • (u : ℝ³) ∈ S :=
  Iff.rfl

/-- Every radial graph `{ρ u • u | u ∈ S²}` of a strictly positive radial function
`ρ : Metric.sphere (0 : ℝ³) 1 → ℝ` is ray-star-shaped about the origin. -/
theorem isRayStarShaped_radialGraph (ρ : Metric.sphere (0 : ℝ³) 1 → ℝ) (hρ : ∀ u, 0 < ρ u) :
    IsRayStarShaped {x : ℝ³ | ∃ u : Metric.sphere (0 : ℝ³) 1, x = ρ u • (u : ℝ³)} := by
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro ⟨u, hu⟩
    have hnorm : (0 : ℝ) = ρ u * ‖(u : ℝ³)‖ := by
      simpa [norm_smul, Real.norm_of_nonneg (hρ u).le] using congrArg norm hu
    have hu1 : ‖(u : ℝ³)‖ = 1 := by simp
    rw [hu1, mul_one] at hnorm; exact (hρ u).ne hnorm
  · refine ⟨ρ u, ⟨hρ u, ⟨u, rfl⟩⟩, ?_⟩
    rintro t ⟨ht, ⟨v, hv⟩⟩
    have hu1 : ‖(u : ℝ³)‖ = 1 := by simp
    have hv1 : ‖(v : ℝ³)‖ = 1 := by simp
    have hnorm : t = ρ v := by
      simpa [norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (hρ v).le,
        hu1, hv1] using congrArg norm hv
    have huv : u = v := Subtype.ext (smul_right_injective ℝ³ (hρ v).ne' (hnorm ▸ hv))
    simpa [huv] using hnorm

/-- **Positive witness.** The sphere `Metric.sphere (0 : ℝ³) R` of radius `R > 0` is
ray-star-shaped. -/
theorem isRayStarShaped_sphere_zero {R : ℝ} (hR : 0 < R) :
    IsRayStarShaped (Metric.sphere (0 : ℝ³) R) := by
  have hset : Metric.sphere (0 : ℝ³) R =
      {x : ℝ³ | ∃ u : Metric.sphere (0 : ℝ³) 1, x = R • (u : ℝ³)} := by
    ext x; simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨⟨R⁻¹ • x, ?_⟩, ?_⟩, ?_⟩
    · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx, inv_mul_cancel₀ hR.ne']
    · simp [smul_smul, mul_inv_cancel₀ hR.ne']
    · rintro ⟨u, rfl⟩; have hu1 : ‖(u : ℝ³)‖ = 1 := by simp
      simp [norm_smul, Real.norm_of_nonneg hR.le, hu1]
  rw [hset]; exact isRayStarShaped_radialGraph (fun _ ↦ R) (fun _ ↦ hR)

/-- **Negative witness (origin).** `{0}` is not ray-star-shaped because it contains `0`. -/
theorem not_isRayStarShaped_singleton_zero : ¬ IsRayStarShaped ({(0 : ℝ³)} : Set ℝ³) :=
  fun h ↦ h.1 (Set.mem_singleton 0)

/-- **Negative witness (offset sphere).** The unit sphere centered at `(2, 0, 0)` avoids `0`
yet is not ray-star-shaped, since the negative `x`-axis ray never meets it. -/
theorem not_isRayStarShaped_offset_sphere :
    ¬ IsRayStarShaped (Metric.sphere (toLp 2 ![2, 0, 0] : ℝ³) 1) := by
  intro h
  let u0 : ℝ³ := toLp 2 ![-1, 0, 0]
  have hu0 : u0 ∈ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [u0, Fin.sum_univ_three]
  rcases h.2 ⟨u0, hu0⟩ with ⟨t, ⟨ht, hmem⟩, _⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hmem
  have hsq : ‖t • u0 - (toLp 2 ![2, 0, 0] : ℝ³)‖ ^ 2 = 1 := by rw [hmem, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_neg, mul_one, mul_zero,
    sub_zero, Real.norm_eq_abs, sq_abs] at hsq
  nlinarith

end RadialStarShaped

/-! ### Chart A & Chart B spherical directions and `SO(3)` chart transition -/

section SphericalCharts

/-- Standard spherical direction map (Chart A, regular away from the `z`-axis poles):
`chartADir θ φ = (sin φ cos θ, sin φ sin θ, cos φ)`. -/
def chartADir (θ φ : ℝ) : ℝ³ :=
  toLp 2 ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ]

/-- Defining formula for `ParametricSurface.chartADir`. -/
theorem chartADir_def (θ φ : ℝ) :
    chartADir θ φ = toLp 2 ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] := rfl

@[simp, grind =] theorem chartADir_apply_zero (θ φ : ℝ) :
    chartADir θ φ 0 = Real.sin φ * Real.cos θ := rfl

@[simp, grind =] theorem chartADir_apply_one (θ φ : ℝ) :
    chartADir θ φ 1 = Real.sin φ * Real.sin θ := rfl

@[simp, grind =] theorem chartADir_apply_two (θ φ : ℝ) :
    chartADir θ φ 2 = Real.cos φ := rfl

/-- Rotated spherical direction map (Chart B, regular away from the `x`-axis poles):
`chartBDir θ φ = (cos φ, sin φ sin θ, -sin φ cos θ)`. -/
def chartBDir (θ φ : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos φ, Real.sin φ * Real.sin θ, -(Real.sin φ * Real.cos θ)]

/-- Defining formula for `ParametricSurface.chartBDir`. -/
theorem chartBDir_def (θ φ : ℝ) :
    chartBDir θ φ = toLp 2 ![Real.cos φ, Real.sin φ * Real.sin θ, -(Real.sin φ * Real.cos θ)] :=
  rfl

@[simp, grind =] theorem chartBDir_apply_zero (θ φ : ℝ) :
    chartBDir θ φ 0 = Real.cos φ := rfl

@[simp, grind =] theorem chartBDir_apply_one (θ φ : ℝ) :
    chartBDir θ φ 1 = Real.sin φ * Real.sin θ := rfl

@[simp, grind =] theorem chartBDir_apply_two (θ φ : ℝ) :
    chartBDir θ φ 2 = -(Real.sin φ * Real.cos θ) := rfl

/-- The `3 × 3` rotation matrix mapping `(x, y, z) ↦ (z, y, -x)` that carries Chart A to
Chart B. -/
def chartBTransitionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then -1 else 0

/-- Defining formula for `ParametricSurface.chartBTransitionMatrix`. -/
theorem chartBTransitionMatrix_def :
    chartBTransitionMatrix = Matrix.of fun i j ↦
      if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then -1 else 0 :=
  rfl

@[simp] theorem chartBTransitionMatrix_apply (i j : Fin 3) :
    chartBTransitionMatrix i j =
      if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then -1 else 0 :=
  rfl

/-- `chartBTransitionMatrix` has determinant `1`. -/
theorem chartBTransitionMatrix_det : chartBTransitionMatrix.det = 1 := by
  rw [Matrix.det_fin_three]; norm_num [chartBTransitionMatrix_apply]

/-- `chartBTransitionMatrix` lies in the special orthogonal group `SO(3)`. -/
theorem chartBTransitionMatrix_mem_SO3 :
    chartBTransitionMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, chartBTransitionMatrix_det⟩
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, chartBTransitionMatrix_apply]

/-- The canonical orientation-preserving linear isometry `ℝ³ ≃ₗᵢ[ℝ] ℝ³` mapping
`(x, y, z) ↦ (z, y, -x)` that intertwines `chartADir` and `chartBDir`. -/
def chartBTransitionEquiv : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ![v 2, v 1, -v 0]
  invFun v := toLp 2 ![-v 2, v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(toLp 2 ![v 2, v 1, -v 0] : ℝ³)‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    have hL : ∑ i : Fin 3, ‖(toLp 2 ![v 2, v 1, -v 0] : ℝ³) i‖ ^ 2 =
        ‖v 2‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 0‖ ^ 2 := by simp [Fin.sum_univ_three]
    have hR : ∑ i : Fin 3, ‖v i‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [hL, hR]; ring

@[simp, grind =] theorem chartBTransitionEquiv_apply (v : ℝ³) :
    chartBTransitionEquiv v = toLp 2 ![v 2, v 1, -v 0] := rfl

@[simp, grind =] theorem chartBTransitionEquiv_symm_apply (v : ℝ³) :
    chartBTransitionEquiv.symm v = toLp 2 ![-v 2, v 1, v 0] := rfl

/-- The action of `chartBTransitionEquiv` equals left multiplication by
`chartBTransitionMatrix`. -/
theorem chartBTransitionEquiv_eq_mulVec (v : ℝ³) :
    ofLp (chartBTransitionEquiv v) = chartBTransitionMatrix *ᵥ ofLp v := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, chartBTransitionMatrix_apply]

/-- Chart B is the image of Chart A under the `SO(3)` rotation `chartBTransitionEquiv`. -/
theorem chartBDir_eq_transition_chartADir (θ φ : ℝ) :
    chartBDir θ φ = chartBTransitionEquiv (chartADir θ φ) := by
  ext i; fin_cases i <;> simp [chartADir_def, chartBDir_def]

/-- Inverse transition from Chart B back to Chart A. -/
theorem chartADir_eq_symm_transition_chartBDir (θ φ : ℝ) :
    chartADir θ φ = chartBTransitionEquiv.symm (chartBDir θ φ) := by
  rw [chartBDir_eq_transition_chartADir, LinearIsometryEquiv.symm_apply_apply]

/-- `chartADir θ φ` has Euclidean norm `1`. -/
@[simp] theorem norm_chartADir (θ φ : ℝ) : ‖chartADir θ φ‖ = 1 := by
  have hsq : ‖chartADir θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, chartADir_apply_zero, chartADir_apply_one,
      chartADir_apply_two, Real.norm_eq_abs, sq_abs]
    calc (Real.sin φ * Real.cos θ) ^ 2 + (Real.sin φ * Real.sin θ) ^ 2 + Real.cos φ ^ 2
        = Real.sin φ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + Real.cos φ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (chartADir θ φ)]

/-- `chartADir θ φ` lies on the unit sphere `S²`. -/
theorem chartADir_mem_sphere (θ φ : ℝ) : chartADir θ φ ∈ Metric.sphere (0 : ℝ³) 1 := by simp

/-- `chartBDir θ φ` has Euclidean norm `1`. -/
@[simp] theorem norm_chartBDir (θ φ : ℝ) : ‖chartBDir θ φ‖ = 1 := by
  rw [chartBDir_eq_transition_chartADir, chartBTransitionEquiv.norm_map, norm_chartADir]

/-- `chartBDir θ φ` lies on the unit sphere `S²`. -/
theorem chartBDir_mem_sphere (θ φ : ℝ) : chartBDir θ φ ∈ Metric.sphere (0 : ℝ³) 1 := by simp

/-- Azimuthal partial derivative `∂_θ chartADir θ φ = (-sin φ sin θ, sin φ cos θ, 0)`. -/
def chartADirDerivTheta (θ φ : ℝ) : ℝ³ :=
  toLp 2 ![-(Real.sin φ * Real.sin θ), Real.sin φ * Real.cos θ, 0]

/-- Defining formula for `ParametricSurface.chartADirDerivTheta`. -/
theorem chartADirDerivTheta_def (θ φ : ℝ) :
    chartADirDerivTheta θ φ =
      toLp 2 ![-(Real.sin φ * Real.sin θ), Real.sin φ * Real.cos θ, 0] := rfl

/-- Colatitude partial derivative `∂_φ chartADir θ φ = (cos φ cos θ, cos φ sin θ, -sin φ)`. -/
def chartADirDerivPhi (θ φ : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, -Real.sin φ]

/-- Defining formula for `ParametricSurface.chartADirDerivPhi`. -/
theorem chartADirDerivPhi_def (θ φ : ℝ) :
    chartADirDerivPhi θ φ =
      toLp 2 ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, -Real.sin φ] := rfl

private lemma hasFDerivAt_chartA (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ chartADir (q 0) (q 1))
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (chartADirDerivTheta (p 0) (p 1)) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (chartADirDerivPhi (p 0) (p 1))) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun q : ℝ² ↦ chartADir (q 0) (q 1)) = fun q ↦
      (Real.sin (P1 q) * Real.cos (P0 q)) • e0 + (Real.sin (P1 q) * Real.sin (P0 q)) • e1 +
        Real.cos (P1 q) • e2 := by
    funext q; ext k; fin_cases k <;> simp [chartADir_def, P0, P1, e0, e1, e2]
  have hsin0 := (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p (P0.hasFDerivAt (x := p))
  have hcos0 := (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p (P0.hasFDerivAt (x := p))
  have hsin1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p (P1.hasFDerivAt (x := p))
  have hcos1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p (P1.hasFDerivAt (x := p))
  have hd := (((hsin1.mul hcos0).smul_const e0).fun_add ((hsin1.mul hsin0).smul_const e1)).fun_add
    (hcos1.smul_const e2)
  have hL :
      ((Real.sin ∘ P1) p • (-Real.sin (p 0)) • P0 +
          (Real.cos ∘ P0) p • Real.cos (p 1) • P1).smulRight e0 +
        ((Real.sin ∘ P1) p • Real.cos (p 0) • P0 +
          (Real.sin ∘ P0) p • Real.cos (p 1) • P1).smulRight e1 +
        ((-Real.sin (p 1)) • P1).smulRight e2 =
      P0.smulRight (chartADirDerivTheta (p 0) (p 1)) +
        P1.smulRight (chartADirDerivPhi (p 0) (p 1)) := by
    ext v k; fin_cases k <;>
      simp [chartADirDerivTheta_def, chartADirDerivPhi_def, P0, P1, e0, e1, e2] <;> ring
  rw [hfun, ← hL]; exact hd

/-- `fun q ↦ chartADir (q 0) (q 1)` is differentiable everywhere. -/
theorem differentiableAt_chartADir (p : ℝ²) :
    DifferentiableAt ℝ (fun q : ℝ² ↦ chartADir (q 0) (q 1)) p :=
  (hasFDerivAt_chartA p).differentiableAt

/-- Coordinate tangent vectors of `chartADir` equal `chartADirDerivTheta` and
`chartADirDerivPhi`. -/
theorem paramTangent_chartADir (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q : ℝ² ↦ chartADir (q 0) (q 1)) p i =
      if i = 0 then chartADirDerivTheta (p 0) (p 1) else chartADirDerivPhi (p 0) (p 1) := by
  rw [paramTangent_def, (hasFDerivAt_chartA p).fderiv]
  fin_cases i <;> ext k <;> simp [chartADirDerivTheta_def, chartADirDerivPhi_def]

/-- Coordinate tangent vectors of `chartBDir` are the `chartBTransitionEquiv` images of those of
`chartADir`. -/
theorem paramTangent_chartBDir (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q : ℝ² ↦ chartBDir (q 0) (q 1)) p i =
      chartBTransitionEquiv (paramTangent (fun q : ℝ² ↦ chartADir (q 0) (q 1)) p i) := by
  have hcomp : (fun q : ℝ² ↦ chartBDir (q 0) (q 1)) =
      chartBTransitionEquiv ∘ fun q : ℝ² ↦ chartADir (q 0) (q 1) :=
    funext fun q ↦ chartBDir_eq_transition_chartADir (q 0) (q 1)
  rw [paramTangent_def, paramTangent_def, hcomp, chartBTransitionEquiv.comp_fderiv]; rfl

/-- `fun q ↦ chartBDir (q 0) (q 1)` is differentiable everywhere. -/
theorem differentiableAt_chartBDir (p : ℝ²) :
    DifferentiableAt ℝ (fun q : ℝ² ↦ chartBDir (q 0) (q 1)) p := by
  have hcomp : (fun q : ℝ² ↦ chartBDir (q 0) (q 1)) =
      fun q ↦ chartBTransitionEquiv (chartADir (q 0) (q 1)) :=
    funext fun q ↦ chartBDir_eq_transition_chartADir (q 0) (q 1)
  rw [hcomp]
  exact (chartBTransitionEquiv : ℝ³ →L[ℝ] ℝ³).differentiableAt.comp p
    (differentiableAt_chartADir p)

/-- Orthogonality of `chartADir` and `∂_θ chartADir`. -/
theorem inner_chartADir_derivTheta (θ φ : ℝ) :
    inner ℝ (chartADir θ φ) (chartADirDerivTheta θ φ) = 0 := by
  have h : inner ℝ (chartADir θ φ) (chartADirDerivTheta θ φ) =
      -(Real.sin φ * Real.sin θ) * (Real.sin φ * Real.cos θ) +
        (Real.sin φ * Real.cos θ) * (Real.sin φ * Real.sin θ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, chartADir_def, chartADirDerivTheta_def]
  rw [h]; ring

/-- Orthogonality of `chartADir` and `∂_φ chartADir`. -/
theorem inner_chartADir_derivPhi (θ φ : ℝ) :
    inner ℝ (chartADir θ φ) (chartADirDerivPhi θ φ) = 0 := by
  have h : inner ℝ (chartADir θ φ) (chartADirDerivPhi θ φ) =
      Real.cos φ * Real.cos θ * (Real.sin φ * Real.cos θ) +
        Real.cos φ * Real.sin θ * (Real.sin φ * Real.sin θ) + -Real.sin φ * Real.cos φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, chartADir_def, chartADirDerivPhi_def]
  rw [h]
  calc Real.cos φ * Real.cos θ * (Real.sin φ * Real.cos θ) +
        Real.cos φ * Real.sin θ * (Real.sin φ * Real.sin θ) + -Real.sin φ * Real.cos φ
      = Real.cos φ * Real.sin φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - Real.sin φ * Real.cos φ := by
        ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Orthogonality of `∂_θ chartADir` and `∂_φ chartADir`. -/
theorem inner_chartADir_derivTheta_derivPhi (θ φ : ℝ) :
    inner ℝ (chartADirDerivTheta θ φ) (chartADirDerivPhi θ φ) = 0 := by
  have h : inner ℝ (chartADirDerivTheta θ φ) (chartADirDerivPhi θ φ) =
      Real.cos φ * Real.cos θ * -(Real.sin φ * Real.sin θ) +
        Real.cos φ * Real.sin θ * (Real.sin φ * Real.cos θ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, chartADirDerivTheta_def, chartADirDerivPhi_def]
  rw [h]; ring

/-- Norm of `∂_θ chartADir θ φ` equals `|sin φ|`. -/
theorem norm_chartADirDerivTheta (θ φ : ℝ) : ‖chartADirDerivTheta θ φ‖ = |Real.sin φ| := by
  have hsq : ‖chartADirDerivTheta θ φ‖ ^ 2 = |Real.sin φ| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    have hsum : ∑ i : Fin 3, ‖chartADirDerivTheta θ φ i‖ ^ 2 =
        (Real.sin φ * Real.sin θ) ^ 2 + (Real.sin φ * Real.cos θ) ^ 2 := by
      simp [Fin.sum_univ_three, chartADirDerivTheta_def]
    rw [hsum]
    calc (Real.sin φ * Real.sin θ) ^ 2 + (Real.sin φ * Real.cos θ) ^ 2
        = Real.sin φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = Real.sin φ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [norm_nonneg (chartADirDerivTheta θ φ), abs_nonneg (Real.sin φ)]

/-- Norm of `∂_φ chartADir θ φ` equals `1`. -/
theorem norm_chartADirDerivPhi (θ φ : ℝ) : ‖chartADirDerivPhi θ φ‖ = 1 := by
  have hsq : ‖chartADirDerivPhi θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 3, ‖chartADirDerivPhi θ φ i‖ ^ 2 =
        (Real.cos φ * Real.cos θ) ^ 2 + (Real.cos φ * Real.sin θ) ^ 2 + Real.sin φ ^ 2 := by
      simp [Fin.sum_univ_three, chartADirDerivPhi_def]
    rw [hsum]
    calc (Real.cos φ * Real.cos θ) ^ 2 + (Real.cos φ * Real.sin θ) ^ 2 + Real.sin φ ^ 2
        = Real.cos φ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + Real.sin φ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (chartADirDerivPhi θ φ)]

end SphericalCharts

/-! ### Singularity-free two-chart spherical coverage on `[φ_min, φ_max]` -/

section TwoChartCoverage

private lemma exists_chartA_of_abs_le_inv_sqrt_two {u : ℝ³}
    (hu : ‖u‖ = 1) (hz : |u 2| ≤ √2 / 2) :
    ∃ θ φ : ℝ, φ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4) ∧ chartADir θ φ = u := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
  have hsqrt_le : √2 / 2 ≤ 1 := by
    have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hz_bounds : -1 ≤ u 2 ∧ u 2 ≤ 1 :=
    ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
  have hpi4 : Real.arccos (√2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  let φ : ℝ := Real.arccos (u 2)
  have hφ_ge : Real.pi / 4 ≤ φ := by rw [← hpi4]; exact Real.arccos_le_arccos (abs_le.mp hz).2
  have hφ_le : φ ≤ 3 * Real.pi / 4 := by
    have harc : Real.pi / 4 ≤ Real.arccos (-u 2) := by
      rw [← hpi4]; exact Real.arccos_le_arccos (by linarith [(abs_le.mp hz).1])
    rw [Real.arccos_neg] at harc; dsimp only [φ]; linarith
  let z : ℂ := ⟨u 0, u 1⟩
  have hsinφ : Real.sin φ = ‖z‖ := by
    have hz_norm : ‖z‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
    rw [Real.sin_arccos, hz_norm]; congr 1; linarith
  refine ⟨Complex.arg z, φ, ⟨hφ_ge, hφ_le⟩, ?_⟩
  ext k; fin_cases k
  · change Real.sin φ * Real.cos (Complex.arg z) = u 0; rw [hsinφ]; exact Complex.norm_mul_cos_arg z
  · change Real.sin φ * Real.sin (Complex.arg z) = u 1; rw [hsinφ]; exact Complex.norm_mul_sin_arg z
  · change Real.cos (Real.arccos (u 2)) = u 2; exact Real.cos_arccos hz_bounds.1 hz_bounds.2

/-- **Two-chart singularity-free coverage of `S²`.** For any colatitude bounds
`φ_min ≤ π / 4` and `3 * π / 4 ≤ φ_max`, every unit vector `u ∈ S²` is represented by
either `chartADir` or `chartBDir` with `φ ∈ [φ_min, φ_max]`. -/
theorem exists_chartA_or_chartB_mem_Icc {φ_min φ_max : ℝ}
    (hmin : φ_min ≤ Real.pi / 4) (hmax : 3 * Real.pi / 4 ≤ φ_max)
    (u : Metric.sphere (0 : ℝ³) 1) :
    (∃ θ φ : ℝ, φ ∈ Set.Icc φ_min φ_max ∧ chartADir θ φ = (u : ℝ³)) ∨
      (∃ θ φ : ℝ, φ ∈ Set.Icc φ_min φ_max ∧ chartBDir θ φ = (u : ℝ³)) := by
  have hu1 : ‖(u : ℝ³)‖ = 1 := by simp
  by_cases hz : |(u : ℝ³) 2| ≤ √2 / 2
  · left; rcases exists_chartA_of_abs_le_inv_sqrt_two hu1 hz with ⟨θ, φ, hφ, heq⟩
    exact ⟨θ, φ, ⟨hmin.trans hφ.1, hφ.2.trans hmax⟩, heq⟩
  · right
    have hx : |(u : ℝ³) 0| ≤ √2 / 2 := by
      have hsum : (u : ℝ³) 0 ^ 2 + (u : ℝ³) 1 ^ 2 + (u : ℝ³) 2 ^ 2 = 1 := by
        have hsq : ‖(u : ℝ³)‖ ^ 2 = 1 := by rw [hu1, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
      have hz_sq : (1 : ℝ) / 2 < (u : ℝ³) 2 ^ 2 := by
        have h1 : (√2 / 2) ^ 2 < |(u : ℝ³) 2| ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg ((u : ℝ³) 2), Real.sqrt_nonneg 2]) (not_le.mp hz)
        rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
      have hx_abs_sq : |(u : ℝ³) 0| ^ 2 ≤ (√2 / 2) ^ 2 := by
        rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ((u : ℝ³) 1)]
      nlinarith [abs_nonneg ((u : ℝ³) 0), Real.sqrt_nonneg 2]
    let v : ℝ³ := chartBTransitionEquiv.symm (u : ℝ³)
    have hv1 : ‖v‖ = 1 := by
      simpa [v] using (chartBTransitionEquiv.symm.norm_map (u : ℝ³)).trans hu1
    rcases exists_chartA_of_abs_le_inv_sqrt_two hv1 (by simpa [v] using hx) with ⟨θ, φ, hφ, heq⟩
    refine ⟨θ, φ, ⟨hmin.trans hφ.1, hφ.2.trans hmax⟩, ?_⟩
    rw [chartBDir_eq_transition_chartADir, heq]
    exact chartBTransitionEquiv.apply_symm_apply (u : ℝ³)

/-- **Two-chart spherical coverage with strict sin positivity.** For any
`0 < φ_min ≤ π / 4` and `3 * π / 4 ≤ φ_max < π`, every unit vector `u ∈ S²` is covered by
Chart A or Chart B on `[φ_min, φ_max]`, and `Real.sin φ > 0` holds uniformly on `[φ_min, φ_max]`.
-/
theorem twoChart_sphere_coverage {φ_min φ_max : ℝ}
    (hmin_pos : 0 < φ_min) (hmin : φ_min ≤ Real.pi / 4)
    (hmax : 3 * Real.pi / 4 ≤ φ_max) (hmax_lt : φ_max < Real.pi) :
    (∀ u : Metric.sphere (0 : ℝ³) 1,
      (∃ θ φ : ℝ, φ ∈ Set.Icc φ_min φ_max ∧ chartADir θ φ = (u : ℝ³)) ∨
        (∃ θ φ : ℝ, φ ∈ Set.Icc φ_min φ_max ∧ chartBDir θ φ = (u : ℝ³))) ∧
    (∀ φ ∈ Set.Icc φ_min φ_max, 0 < Real.sin φ) :=
  ⟨fun u ↦ exists_chartA_or_chartB_mem_Icc hmin hmax u, fun _ hφ ↦
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hmin_pos hφ.1) (lt_of_le_of_lt hφ.2 hmax_lt)⟩

end TwoChartCoverage

/-! ### Closed-form radial metric, determinant, and area element -/

section RadialMetric

/-- Product-rule expansion for the coordinate tangents of a radial surface
`p ↦ r (p 0, p 1) • dir (p 0, p 1)` at a differentiable point `p`. -/
theorem paramTangent_radialSurface {r : ℝ × ℝ → ℝ} {dir : ℝ × ℝ → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p)
    (hdir : DifferentiableAt ℝ (fun q : ℝ² ↦ dir (q 0, q 1)) p) (i : Fin 2) :
    paramTangent (radialSurface r dir) p i =
      fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single i 1) • dir (p 0, p 1) +
        r (p 0, p 1) • paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p i := by
  have hfun : radialSurface r dir = fun q : ℝ² ↦ r (q 0, q 1) • dir (q 0, q 1) := rfl
  rw [paramTangent_def, paramTangent_def, hfun]
  have hd : HasFDerivAt (fun q : ℝ² ↦ r (q 0, q 1) • dir (q 0, q 1))
      (r (p 0, p 1) • fderiv ℝ (fun q : ℝ² ↦ dir (q 0, q 1)) p +
        (fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p).smulRight (dir (p 0, p 1))) p :=
    hr.hasFDerivAt.smul hdir.hasFDerivAt
  rw [hd.fderiv]; simp [add_comm]

/-- **Closed-form radial first fundamental form (general orthogonal spherical frame).** -/
theorem firstFundForm_radial_of_frame {r : ℝ × ℝ → ℝ} {dir : ℝ × ℝ → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p)
    (hdir : DifferentiableAt ℝ (fun q : ℝ² ↦ dir (q 0, q 1)) p)
    (hnorm : ‖dir (p 0, p 1)‖ = 1)
    (hnorm0 : ‖paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0‖ = |Real.sin (p 1)|)
    (hnorm1 : ‖paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1‖ = 1)
    (horth0 : inner ℝ (dir (p 0, p 1)) (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0) = 0)
    (horth1 : inner ℝ (dir (p 0, p 1)) (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1) = 0)
    (horth01 : inner ℝ (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0)
        (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1) = 0) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    firstFundForm (radialSurface r dir) p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then rθ ^ 2 + r0 ^ 2 * Real.sin (p 1) ^ 2
        else if i = 1 ∧ j = 1 then rφ ^ 2 + r0 ^ 2
        else rθ * rφ := by
  intro r0 rθ rφ
  let u := dir (p 0, p 1)
  let u0 := paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0
  let u1 := paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hu00 : inner ℝ u0 u0 = Real.sin (p 1) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hnorm0, sq_abs]
  have hu11 : inner ℝ u1 u1 = 1 := by rw [real_inner_self_eq_norm_sq, hnorm1, one_pow]
  have huu0 : inner ℝ u u0 = 0 := horth0
  have huu1 : inner ℝ u u1 = 0 := horth1
  have hu01 : inner ℝ u0 u1 = 0 := horth01
  have hu0u : inner ℝ u0 u = 0 := by rw [real_inner_comm]; exact horth0
  have hu1u : inner ℝ u1 u = 0 := by rw [real_inner_comm]; exact horth1
  have hu10 : inner ℝ u1 u0 = 0 := by rw [real_inner_comm]; exact horth01
  have ht0 : paramTangent (radialSurface r dir) p 0 = rθ • u + r0 • u0 :=
    paramTangent_radialSurface hr hdir 0
  have ht1 : paramTangent (radialSurface r dir) p 1 = rφ • u + r0 • u1 :=
    paramTangent_radialSurface hr hdir 1
  ext i j; rw [firstFundForm_apply]; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, and_self, and_false, false_and, ht0, ht1, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huu, hu00, hu11, huu0, huu1, hu01, hu0u,
      hu1u, hu10] <;> ring

private lemma det_radial_metric_matrix (r0 rθ rφ s : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then rθ ^ 2 + r0 ^ 2 * s ^ 2
      else if i = 1 ∧ j = 1 then rφ ^ 2 + r0 ^ 2
      else rθ * rφ).det = r0 ^ 2 * (rθ ^ 2 + (rφ ^ 2 + r0 ^ 2) * s ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    and_self, and_true, and_false]
  ring

/-- **Closed-form determinant of the radial first fundamental form.** -/
theorem firstFundForm_det_radial_of_frame {r : ℝ × ℝ → ℝ} {dir : ℝ × ℝ → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p)
    (hdir : DifferentiableAt ℝ (fun q : ℝ² ↦ dir (q 0, q 1)) p)
    (hnorm : ‖dir (p 0, p 1)‖ = 1)
    (hnorm0 : ‖paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0‖ = |Real.sin (p 1)|)
    (hnorm1 : ‖paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1‖ = 1)
    (horth0 : inner ℝ (dir (p 0, p 1)) (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0) = 0)
    (horth1 : inner ℝ (dir (p 0, p 1)) (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1) = 0)
    (horth01 : inner ℝ (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0)
        (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1) = 0) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    (firstFundForm (radialSurface r dir) p).det =
      r0 ^ 2 * (rθ ^ 2 + (rφ ^ 2 + r0 ^ 2) * Real.sin (p 1) ^ 2) := by
  intro r0 rθ rφ
  rw [firstFundForm_radial_of_frame hr hdir hnorm hnorm0 hnorm1 horth0 horth1 horth01]
  exact det_radial_metric_matrix r0 rθ rφ (Real.sin (p 1))

/-- **Closed-form radial metric factor `√|g| = ‖normalCross‖`.** -/
theorem norm_normalCross_radial_of_frame {r : ℝ × ℝ → ℝ} {dir : ℝ × ℝ → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p)
    (hdir : DifferentiableAt ℝ (fun q : ℝ² ↦ dir (q 0, q 1)) p)
    (hnorm : ‖dir (p 0, p 1)‖ = 1)
    (hnorm0 : ‖paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0‖ = |Real.sin (p 1)|)
    (hnorm1 : ‖paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1‖ = 1)
    (horth0 : inner ℝ (dir (p 0, p 1)) (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0) = 0)
    (horth1 : inner ℝ (dir (p 0, p 1)) (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1) = 0)
    (horth01 : inner ℝ (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 0)
        (paramTangent (fun q : ℝ² ↦ dir (q 0, q 1)) p 1) = 0) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    ‖normalCross (radialSurface r dir) p‖ =
      |r0| * √(rθ ^ 2 + (rφ ^ 2 + r0 ^ 2) * Real.sin (p 1) ^ 2) := by
  intro r0 rθ rφ
  rw [norm_normalCross_eq_sqrt_det,
    firstFundForm_det_radial_of_frame hr hdir hnorm hnorm0 hnorm1 horth0 horth1 horth01,
    Real.sqrt_mul (sq_nonneg r0), Real.sqrt_sq_eq_abs]

/-- **Chart A radial first fundamental form.** -/
theorem firstFundForm_radial_chartA {r : ℝ × ℝ → ℝ} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    firstFundForm (radialSurface r (fun q ↦ chartADir q.1 q.2)) p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then rθ ^ 2 + r0 ^ 2 * Real.sin (p 1) ^ 2
        else if i = 1 ∧ j = 1 then rφ ^ 2 + r0 ^ 2
        else rθ * rφ := by
  refine firstFundForm_radial_of_frame hr (differentiableAt_chartADir p) (norm_chartADir _ _)
    ?_ ?_ ?_ ?_ ?_
  · rw [paramTangent_chartADir]; simpa using norm_chartADirDerivTheta (p 0) (p 1)
  · rw [paramTangent_chartADir]; simpa using norm_chartADirDerivPhi (p 0) (p 1)
  · rw [paramTangent_chartADir]; simpa using inner_chartADir_derivTheta (p 0) (p 1)
  · rw [paramTangent_chartADir]; simpa using inner_chartADir_derivPhi (p 0) (p 1)
  · rw [paramTangent_chartADir, paramTangent_chartADir]
    simpa using inner_chartADir_derivTheta_derivPhi (p 0) (p 1)

/-- **Chart A radial metric determinant.** -/
theorem firstFundForm_det_radial_chartA {r : ℝ × ℝ → ℝ} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    (firstFundForm (radialSurface r (fun q ↦ chartADir q.1 q.2)) p).det =
      r0 ^ 2 * (rθ ^ 2 + (rφ ^ 2 + r0 ^ 2) * Real.sin (p 1) ^ 2) := by
  intro r0 rθ rφ; rw [firstFundForm_radial_chartA hr]
  exact det_radial_metric_matrix r0 rθ rφ (Real.sin (p 1))

/-- **Chart A radial area element** for positive radial profile `0 < r (p 0, p 1)`. -/
theorem norm_normalCross_radial_chartA {r : ℝ × ℝ → ℝ} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p) (hpos : 0 < r (p 0, p 1)) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    ‖normalCross (radialSurface r (fun q ↦ chartADir q.1 q.2)) p‖ =
      r0 * √(rθ ^ 2 + (rφ ^ 2 + r0 ^ 2) * Real.sin (p 1) ^ 2) := by
  intro r0 rθ rφ
  rw [norm_normalCross_eq_sqrt_det, firstFundForm_det_radial_chartA hr,
    Real.sqrt_mul (sq_nonneg r0), Real.sqrt_sq hpos.le]

/-- **Chart B radial first fundamental form.** Identical to Chart A by `SO(3)` invariance. -/
theorem firstFundForm_radial_chartB {r : ℝ × ℝ → ℝ} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    firstFundForm (radialSurface r (fun q ↦ chartBDir q.1 q.2)) p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then rθ ^ 2 + r0 ^ 2 * Real.sin (p 1) ^ 2
        else if i = 1 ∧ j = 1 then rφ ^ 2 + r0 ^ 2
        else rθ * rφ := by
  refine firstFundForm_radial_of_frame hr (differentiableAt_chartBDir p) (norm_chartBDir _ _)
    ?_ ?_ ?_ ?_ ?_
  · rw [paramTangent_chartBDir, chartBTransitionEquiv.norm_map, paramTangent_chartADir]
    simpa using norm_chartADirDerivTheta (p 0) (p 1)
  · rw [paramTangent_chartBDir, chartBTransitionEquiv.norm_map, paramTangent_chartADir]
    simpa using norm_chartADirDerivPhi (p 0) (p 1)
  · rw [chartBDir_eq_transition_chartADir, paramTangent_chartBDir,
      chartBTransitionEquiv.inner_map_map, paramTangent_chartADir]
    simpa using inner_chartADir_derivTheta (p 0) (p 1)
  · rw [chartBDir_eq_transition_chartADir, paramTangent_chartBDir,
      chartBTransitionEquiv.inner_map_map, paramTangent_chartADir]
    simpa using inner_chartADir_derivPhi (p 0) (p 1)
  · rw [paramTangent_chartBDir, paramTangent_chartBDir, chartBTransitionEquiv.inner_map_map,
      paramTangent_chartADir, paramTangent_chartADir]
    simpa using inner_chartADir_derivTheta_derivPhi (p 0) (p 1)

/-- **Chart B radial metric determinant.** -/
theorem firstFundForm_det_radial_chartB {r : ℝ × ℝ → ℝ} {p : ℝ²}
    (hr : DifferentiableAt ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p) :
    let r0 := r (p 0, p 1)
    let rθ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 0 1)
    let rφ := fderiv ℝ (fun q : ℝ² ↦ r (q 0, q 1)) p (EuclideanSpace.single 1 1)
    (firstFundForm (radialSurface r (fun q ↦ chartBDir q.1 q.2)) p).det =
      r0 ^ 2 * (rθ ^ 2 + (rφ ^ 2 + r0 ^ 2) * Real.sin (p 1) ^ 2) := by
  intro r0 rθ rφ; rw [firstFundForm_radial_chartB hr]
  exact det_radial_metric_matrix r0 rθ rφ (Real.sin (p 1))

end RadialMetric

/-! ### Constant-radius sphere: fundamental forms, Weingarten map, and `K = 1 / R²` -/

section ConstantSphere

private lemma paramTangent_sphere_chartA (R : ℝ) (p : ℝ²) (i : Fin 2) :
    paramTangent (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p i =
      R • paramTangent (fun q : ℝ² ↦ chartADir (q 0) (q 1)) p i := by
  rw [paramTangent_radialSurface (differentiableAt_const R) (differentiableAt_chartADir p) i,
    fderiv_const_apply]; simp

/-- **First fundamental form of a sphere of radius `R`.** In Chart A coordinates,
`I(θ, φ) = diag(R² sin² φ, R²)`. -/
theorem firstFundForm_sphere_chartA (R : ℝ) (p : ℝ²) :
    firstFundForm (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p =
      Matrix.diagonal ![R ^ 2 * Real.sin (p 1) ^ 2, R ^ 2] := by
  rw [firstFundForm_radial_chartA (r := fun _ ↦ R) (p := p) (differentiableAt_const R)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Normal cross product of a sphere of radius `R`.** In Chart A coordinates `(θ, φ)`,
`∂_θ σ × ∂_φ σ = -(R² sin φ) • chartADir θ φ`. -/
theorem normalCross_sphere_chartA (R : ℝ) (p : ℝ²) :
    normalCross (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p =
      (-(R ^ 2 * Real.sin (p 1))) • chartADir (p 0) (p 1) := by
  rw [normalCross_def, paramTangent_sphere_chartA, paramTangent_sphere_chartA,
    paramTangent_chartADir, paramTangent_chartADir]
  ext k; fin_cases k
  · simp [cross_apply, chartADirDerivTheta_def, chartADirDerivPhi_def]; ring
  · simp [cross_apply, chartADirDerivTheta_def, chartADirDerivPhi_def]; ring
  · have hstep :
        -(R * (Real.sin (p 1) * Real.sin (p 0)) * (R * (Real.cos (p 1) * Real.sin (p 0)))) -
            R * (Real.sin (p 1) * Real.cos (p 0)) * (R * (Real.cos (p 1) * Real.cos (p 0))) =
          -(R ^ 2 * Real.sin (p 1) * Real.cos (p 1)) := by
      calc -(R * (Real.sin (p 1) * Real.sin (p 0)) * (R * (Real.cos (p 1) * Real.sin (p 0)))) -
            R * (Real.sin (p 1) * Real.cos (p 0)) * (R * (Real.cos (p 1) * Real.cos (p 0)))
          = -(R ^ 2 * Real.sin (p 1) * Real.cos (p 1)) *
              (Real.sin (p 0) ^ 2 + Real.cos (p 0) ^ 2) := by ring
        _ = -(R ^ 2 * Real.sin (p 1) * Real.cos (p 1)) := by rw [Real.sin_sq_add_cos_sq, mul_one]
    simpa [cross_apply, chartADirDerivTheta_def, chartADirDerivPhi_def] using hstep

/-- **Unit normal of a sphere of radius `R > 0` for `φ ∈ (0, π)`.** With the standard
`(θ, φ)` ordering (`∂_θ σ × ∂_φ σ`), the Chart A unit normal is the inward radial unit vector
`-chartADir θ φ`. -/
theorem unitNormal_sphere_chartA {R : ℝ} (hR : 0 < R) {p : ℝ²} (hφ : p 1 ∈ Set.Ioo 0 Real.pi) :
    unitNormal (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p =
      -chartADir (p 0) (p 1) := by
  have hcoeff : 0 < R ^ 2 * Real.sin (p 1) :=
    mul_pos (sq_pos_of_pos hR) (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
  rw [unitNormal_def, normalCross_sphere_chartA, norm_smul, norm_chartADir, mul_one,
    Real.norm_eq_abs, abs_neg, abs_of_pos hcoeff, smul_smul, mul_neg,
    inv_mul_cancel₀ hcoeff.ne', neg_one_smul]

private lemma paramSecondDeriv_sphere_chartA (R : ℝ) (p : ℝ²) (i j : Fin 2) :
    inner ℝ (paramSecondDeriv (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p i j)
        (chartADir (p 0) (p 1)) =
      if i = 0 ∧ j = 0 then -(R * Real.sin (p 1) ^ 2)
      else if i = 1 ∧ j = 1 then -R
      else 0 := by
  have hzero : ∀ q : ℝ²,
      inner ℝ (paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q j)
        (chartADir (q 0) (q 1)) = 0 := fun q ↦ by
    rw [paramTangent_sphere_chartA, paramTangent_chartADir, real_inner_smul_left, real_inner_comm]
    fin_cases j <;> simp [inner_chartADir_derivTheta, inner_chartADir_derivPhi]
  have hdiff_t : DifferentiableAt ℝ
      (fun q : ℝ² ↦ paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q j)
      p := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hs0 := Real.differentiable_sin.differentiableAt.comp p P0.differentiableAt
    have hc0 := Real.differentiable_cos.differentiableAt.comp p P0.differentiableAt
    have hs1 := Real.differentiable_sin.differentiableAt.comp p P1.differentiableAt
    have hc1 := Real.differentiable_cos.differentiableAt.comp p P1.differentiableAt
    fin_cases j
    · dsimp only [Fin.zero_eta, Fin.isValue]
      have hfun : (fun q : ℝ² ↦
          paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q 0) =
          fun q ↦ (-(R * (Real.sin (P1 q) * Real.sin (P0 q)))) • EuclideanSpace.single 0 1 +
            (R * (Real.sin (P1 q) * Real.cos (P0 q))) • EuclideanSpace.single 1 1 := by
        funext q; rw [paramTangent_sphere_chartA, paramTangent_chartADir]
        ext k; fin_cases k <;> simp [chartADirDerivTheta_def, P0, P1]
      rw [hfun]
      exact ((((hs1.mul hs0).const_mul R).neg).smul_const _).add
        (((hs1.mul hc0).const_mul R).smul_const _)
    · dsimp only [Fin.mk_one, Fin.isValue]
      have hfun : (fun q : ℝ² ↦
          paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q 1) =
          fun q ↦ (R * (Real.cos (P1 q) * Real.cos (P0 q))) • EuclideanSpace.single 0 1 +
            (R * (Real.cos (P1 q) * Real.sin (P0 q))) • EuclideanSpace.single 1 1 +
            (-(R * Real.sin (P1 q))) • EuclideanSpace.single 2 1 := by
        funext q; rw [paramTangent_sphere_chartA, paramTangent_chartADir]
        ext k; fin_cases k <;> simp [chartADirDerivPhi_def, P0, P1]
      rw [hfun]
      exact ((((hc1.mul hc0).const_mul R).smul_const _).add
        (((hc1.mul hs0).const_mul R).smul_const _)).add (((hs1.const_mul R).neg).smul_const _)
  have hprod := (hdiff_t.hasFDerivAt.inner ℝ (differentiableAt_chartADir p).hasFDerivAt).fderiv
  have hzero_fderiv : fderiv ℝ (fun q : ℝ² ↦
      inner ℝ (paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q j)
        (chartADir (q 0) (q 1))) p = 0 := by
    have : (fun q : ℝ² ↦
        inner ℝ (paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q j)
          (chartADir (q 0) (q 1))) = fun _ ↦ (0 : ℝ) := funext hzero
    rw [this]; exact fderiv_const_apply 0
  have heq := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    (hprod.symm.trans hzero_fderiv)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at heq
  change inner ℝ (paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) p j)
      ((fderiv ℝ (fun q : ℝ² ↦ chartADir (q 0) (q 1)) p) (EuclideanSpace.single i 1)) +
    inner ℝ ((fderiv ℝ (fun q : ℝ² ↦
        paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q j) p)
        (EuclideanSpace.single i 1)) (chartADir (p 0) (p 1)) = 0 at heq
  rw [paramSecondDeriv_def]
  have h1 : inner ℝ
        (fderiv ℝ (fun q : ℝ² ↦
          paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) q j) p
          (EuclideanSpace.single i 1))
        (chartADir (p 0) (p 1)) =
      -inner ℝ (paramTangent (radialSurface (fun _ ↦ R) (fun r ↦ chartADir r.1 r.2)) p j)
        (paramTangent (fun q : ℝ² ↦ chartADir (q 0) (q 1)) p i) := by
    rw [paramTangent_def (fun q : ℝ² ↦ chartADir (q 0) (q 1))]; linarith
  rw [h1, paramTangent_sphere_chartA, real_inner_smul_left, paramTangent_chartADir,
    paramTangent_chartADir]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_self, and_false, false_and, real_inner_self_eq_norm_sq,
    norm_chartADirDerivTheta, norm_chartADirDerivPhi, sq_abs, one_pow, mul_one,
    inner_chartADir_derivTheta_derivPhi, mul_zero, neg_zero]
  rw [real_inner_comm, inner_chartADir_derivTheta_derivPhi]; ring

/-- **Second fundamental form of a sphere of radius `R > 0`.** With the Chart A inward normal
`N = -chartADir θ φ` on `φ ∈ (0, π)`, `II(θ, φ) = diag(R sin² φ, R)`. -/
theorem secondFundFormMat_sphere_chartA {R : ℝ} (hR : 0 < R) {p : ℝ²}
    (hφ : p 1 ∈ Set.Ioo 0 Real.pi) :
    secondFundFormMat (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p =
      Matrix.diagonal ![R * Real.sin (p 1) ^ 2, R] := by
  ext i j
  rw [secondFundFormMat_apply, unitNormal_sphere_chartA hR hφ, inner_neg_right,
    paramSecondDeriv_sphere_chartA]
  fin_cases i <;> fin_cases j <;> simp

/-- **Weingarten matrix of a sphere of radius `R > 0`.** For `φ ∈ (0, π)`,
`W(θ, φ) = -I⁻¹ II = -(R⁻¹) • 1` (relative to the inward normal `N = -chartADir`, whose shape
operator is `R⁻¹ • 1`). -/
theorem weingartenMatrix_sphere_chartA {R : ℝ} (hR : 0 < R) {p : ℝ²}
    (hφ : p 1 ∈ Set.Ioo 0 Real.pi) :
    weingartenMatrix (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p =
      (-R⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsin : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hI := firstFundForm_sphere_chartA R p
  have hdet : IsUnit (firstFundForm
      (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p).det := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by simp [hR.ne', hsin.ne'])
  have hmul :
      firstFundForm (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p *
        ((-R⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      -secondFundFormMat (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p := by
    rw [hI, secondFundFormMat_sphere_chartA hR hφ, Matrix.mul_smul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hR.ne', sq]
    field_simp
  have hinv := congrArg (fun M ↦
    (firstFundForm (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p)⁻¹ * M) hmul
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet] at hinv
  rw [weingartenMatrix_def, Matrix.neg_mul, ← Matrix.mul_neg, ← hinv]

/-- **Constant Gaussian curvature of the round sphere of radius `R > 0`.** For every
`φ ∈ (0, π)`, `gaussCurvature = 1 / R ^ 2`. -/
theorem gaussCurvature_sphere_chartA {R : ℝ} (hR : 0 < R) {p : ℝ²}
    (hφ : p 1 ∈ Set.Ioo 0 Real.pi) :
    gaussCurvature (radialSurface (fun _ ↦ R) (fun q ↦ chartADir q.1 q.2)) p = 1 / R ^ 2 := by
  rw [gaussCurvature_def, weingartenMatrix_sphere_chartA hR hφ, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin]
  field_simp

end ConstantSphere

end ParametricSurface

end
