module

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Planar Mean Value Coordinates and Polygonal Approximate Distance Functions

This module develops Floater's mean value coordinates on planar polygons in
`EuclideanSpace ℝ (Fin 2)`, the Hormann--Floater vector equilibrium and linear precision
identities, polygonal mean value approximate distance functions (ADFs), nested polygon
harmonic R-equivalence, and the single-edge normal-ray boundary derivative analysis.

## Main definitions

* `PaperLib.MeanValuePotential.halfAngleTan`:
  algebraic half-angle tangent $t(u, v) = \omega(u, v) / (\|u\| \|v\| + \langle u, v \rangle)$.
* `PaperLib.MeanValuePotential.rot90CCW`:
  counterclockwise quarter-turn on `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.Polygon.mvcSectorTan`, `PaperLib.Polygon.mvcVertexWeight`,
  `PaperLib.Polygon.mvcTotalWeight`, `PaperLib.Polygon.mvcCoord`:
  Floater's polygonal mean value sector tangents, vertex weights, total weight, and normalized
  coordinates.
* `PaperLib.Polygon.mvcRawADF`, `PaperLib.Polygon.mvcADF`,
  `PaperLib.Polygon.mvcNestedTotalWeight`, `PaperLib.Polygon.mvcNestedADF`:
  polygonal mean value ADFs and nested polygonal domain combined weights and ADFs.
* `PaperLib.MeanValuePotential.edgeNormalRayWeight`,
  `PaperLib.MeanValuePotential.edgeNormalRayPhi`:
  single-edge inward normal-ray weight contribution and desingularized ADF model.

## Main results

* `PaperLib.MeanValuePotential.halfAngleTan_eq_tan_half`:
  trigonometric identification $t(u, v) = \tan(\alpha / 2)$.
* `PaperLib.MeanValuePotential.halfAngleTan_smul_add_unit`,
  `PaperLib.MeanValuePotential.halfAngleTan_smul_add_unit_symm`:
  the Lagrange--Grassmann unit-vector identity underlying Hormann--Floater equilibrium.
* `PaperLib.Polygon.mvcTotalWeight_rotate`, `PaperLib.Polygon.sum_mvcCoord`,
  `PaperLib.Polygon.mvc_vector_equilibrium`, `PaperLib.Polygon.mvc_linear_precision`:
  cyclic invariance, partition of unity, vector equilibrium, and linear precision.
* `PaperLib.Polygon.mvcADF_eq_two_mul_raw`, `PaperLib.Polygon.mvcADF_pos`,
  `PaperLib.MeanValuePotential.tendsto_two_div_atTop`, `PaperLib.Polygon.mvcNestedADF_pos`,
  `PaperLib.Polygon.mvcNestedADF_eq_harmonic`:
  positivity, asymptotic vanishing as $W \to +\infty$, and harmonic-mean R-equivalence for
  nested polygonal domains.
* `PaperLib.MeanValuePotential.tendsto_edgeNormalRayPhi_div_self`,
  `PaperLib.MeanValuePotential.tendsto_edgeNormalRayPhi_one_div_self`,
  `PaperLib.MeanValuePotential.tendsto_edgeNormalRayPhi_two_div_self`,
  `PaperLib.MeanValuePotential.hasDerivWithinAt_edgeNormalRayPhi_zero`:
  desingularized single-edge normal-ray model proving right-hand normal derivative $c / 2$
  ($1 / 2$ for $\phi_{\mathrm{raw}}$ and $1$ for $\phi_{\mathrm{mvc}}$).
* `PaperLib.Polygon.unitSquarePolygon_mvcSectorTan_center`,
  `PaperLib.Polygon.unitSquarePolygon_mvcVertexWeight_center`,
  `PaperLib.Polygon.unitSquarePolygon_mvcTotalWeight_center`,
  `PaperLib.Polygon.unitSquarePolygon_mvcADF_center`,
  `PaperLib.Polygon.unitSquarePolygon_mvcADF_center_pos`,
  `PaperLib.Polygon.unitSquarePolygon_mvc_linear_precision_center`:
  exact evaluation and linear-precision non-vacuity witness at the center $(1 / 2, 1 / 2)$ of
  `Polygon.unitSquarePolygon`.

## References

* M. S. Floater, *Generalized barycentric coordinates and applications*, Acta Numer. 24 (2015),
  161--214, doi:10.1017/s0962492914000129.
* V. Shapiro, *Semi-analytic geometry with R-functions*, Acta Numer. 16 (2007), 239--303,
  doi:10.1017/s096249290631001x.
* A. Rand, A. Gillette, and C. Bajaj, *Interpolation error estimates for mean value coordinates
  over convex polygons*, Adv. Comput. Math. 39 (2013), 327--347,
  doi:10.1007/s10444-012-9282-z.
-/

public section

open EuclideanGeometry
open scoped InnerProductSpace EuclideanGeometry

/-! ### Section 1: Planar Half-Angle Tangents and Quarter-Turn -/

namespace PaperLib.MeanValuePotential

/-- Algebraic half-angle tangent
$t(u, v) = \omega(u, v) / (\|u\| \|v\| + \langle u, v \rangle)$ for planar vectors
$u, v \in \mathbb{R}^2$. -/
noncomputable def halfAngleTan (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stdPlaneOrientation.areaForm u v / (‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ)

/-- Definitional expansion of `PaperLib.MeanValuePotential.halfAngleTan`. -/
theorem halfAngleTan_def (u v : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan u v = stdPlaneOrientation.areaForm u v / (‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ) := by rfl

/-- The half-angle tangent of a vector with itself vanishes. -/
@[simp, grind =] theorem halfAngleTan_self (u : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan u u = 0 := by
  simp [halfAngleTan_def]

/-- The half-angle tangent with `0` on the left vanishes. -/
@[simp, grind =] theorem halfAngleTan_zero_left (v : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan 0 v = 0 := by
  simp [halfAngleTan_def]

/-- The half-angle tangent with `0` on the right vanishes. -/
@[simp, grind =] theorem halfAngleTan_zero_right (u : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan u 0 = 0 := by
  simp [halfAngleTan_def]

/-- Swapping the arguments of `PaperLib.MeanValuePotential.halfAngleTan` negates its value. -/
theorem halfAngleTan_swap (u v : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan v u = -halfAngleTan u v := by
  rw [halfAngleTan_def, halfAngleTan_def, stdPlaneOrientation.areaForm_swap, mul_comm ‖v‖ ‖u‖,
    real_inner_comm, neg_div]

/-- Positive scalar multiplication in the first argument leaves
`PaperLib.MeanValuePotential.halfAngleTan` invariant. -/
theorem halfAngleTan_smul_left {c : ℝ} (hc : 0 < c) (u v : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan (c • u) v = halfAngleTan u v := by
  rw [halfAngleTan_def, halfAngleTan_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hc.le, inner_smul_left, RCLike.conj_to_real]
  have hden : c * ‖u‖ * ‖v‖ + c * ⟪u, v⟫_ℝ = c * (‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ) := by ring
  rw [hden, mul_div_mul_left _ _ hc.ne']

/-- Positive scalar multiplication in the second argument leaves
`PaperLib.MeanValuePotential.halfAngleTan` invariant. -/
theorem halfAngleTan_smul_right {c : ℝ} (hc : 0 < c) (u v : EuclideanSpace ℝ (Fin 2)) :
    halfAngleTan u (c • v) = halfAngleTan u v := by
  rw [halfAngleTan_def, halfAngleTan_def, map_smul, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hc.le, inner_smul_right]
  have hden : ‖u‖ * (c * ‖v‖) + c * ⟪u, v⟫_ℝ = c * (‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ) := by ring
  rw [hden, mul_div_mul_left _ _ hc.ne']

/-- Normalizing nonzero vectors preserves `PaperLib.MeanValuePotential.halfAngleTan`. -/
theorem halfAngleTan_unit {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    halfAngleTan (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = halfAngleTan u v := by
  rw [halfAngleTan_smul_left (inv_pos.mpr (norm_pos_iff.mpr hu)),
    halfAngleTan_smul_right (inv_pos.mpr (norm_pos_iff.mpr hv))]

/-- **Trigonometric identification of the half-angle tangent**: if $u, v \in \mathbb{R}^2$ are
nonzero and satisfy $\langle u, v \rangle = \|u\| \|v\| \cos \alpha$ and
$\omega(u, v) = \|u\| \|v\| \sin \alpha$ with $\cos(\alpha / 2) \ne 0$, then
$t(u, v) = \tan(\alpha / 2)$. -/
theorem halfAngleTan_eq_tan_half {u v : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hdot : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ * Real.cos α)
    (hdet : stdPlaneOrientation.areaForm u v = ‖u‖ * ‖v‖ * Real.sin α)
    (hcos : Real.cos (α / 2) ≠ 0) :
    halfAngleTan u v = Real.tan (α / 2) := by
  have hr : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  have hα : α = 2 * (α / 2) := by ring
  have hsin : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    conv_lhs => rw [hα]
    exact Real.sin_two_mul (α / 2)
  have h1cos : 1 + Real.cos α = 2 * Real.cos (α / 2) ^ 2 := by
    conv_lhs => rw [hα, Real.cos_two_mul]
    ring
  rw [halfAngleTan_def, hdet, hdot, Real.tan_eq_sin_div_cos]
  have hden : ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ * Real.cos α = ‖u‖ * ‖v‖ * (1 + Real.cos α) := by ring
  rw [hden, hsin, h1cos]
  field_simp [hr, hcos]

/-- Counterclockwise quarter-turn $(a, b) \mapsto (-b, a)$ on `EuclideanSpace ℝ (Fin 2)`,
realized as `EuclideanGeometry.stdPlaneOrientation.rightAngleRotation`. -/
noncomputable def rot90CCW : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  stdPlaneOrientation.rightAngleRotation

/-- Definitional expansion of `PaperLib.MeanValuePotential.rot90CCW`. -/
theorem rot90CCW_def : rot90CCW = stdPlaneOrientation.rightAngleRotation := by rfl

/-- Applying `PaperLib.MeanValuePotential.rot90CCW` twice equals negation. -/
@[simp, grind =] theorem rot90CCW_rot90CCW (u : EuclideanSpace ℝ (Fin 2)) :
    rot90CCW (rot90CCW u) = -u :=
  stdPlaneOrientation.rightAngleRotation_rightAngleRotation u

/-- Inner product with `PaperLib.MeanValuePotential.rot90CCW` on the left equals the oriented
area form. -/
@[simp, grind =] theorem inner_rot90CCW_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90CCW u, v⟫_ℝ = stdPlaneOrientation.areaForm u v :=
  stdPlaneOrientation.inner_rightAngleRotation_left u v

/-- Inner product with `PaperLib.MeanValuePotential.rot90CCW` on the right equals the negated
oriented area form. -/
@[simp, grind =] theorem inner_rot90CCW_right (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, rot90CCW v⟫_ℝ = -stdPlaneOrientation.areaForm u v :=
  stdPlaneOrientation.inner_rightAngleRotation_right u v

/-- First coordinate of `PaperLib.MeanValuePotential.rot90CCW u`: `(rot90CCW u) 0 = -u 1`. -/
@[simp, grind =] theorem rot90CCW_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    rot90CCW u 0 = -u 1 := by
  have h := inner_rot90CCW_left u !₂[1, 0]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

/-- Second coordinate of `PaperLib.MeanValuePotential.rot90CCW u`: `(rot90CCW u) 1 = u 0`. -/
@[simp, grind =] theorem rot90CCW_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    rot90CCW u 1 = u 0 := by
  have h := inner_rot90CCW_left u !₂[0, 1]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

/-- First coordinate of the clockwise inverse `rot90CCW.symm u`: `(rot90CCW.symm u) 0 = u 1`. -/
@[simp, grind =] theorem rot90CCW_symm_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    rot90CCW.symm u 0 = u 1 := by
  have h : rot90CCW (rot90CCW.symm u) 1 = u 1 := by simp
  rwa [rot90CCW_apply_one] at h

/-- Second coordinate of the clockwise inverse `rot90CCW.symm u`:
`(rot90CCW.symm u) 1 = -u 0`. -/
@[simp, grind =] theorem rot90CCW_symm_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    rot90CCW.symm u 1 = -u 0 := by
  have h : rot90CCW (rot90CCW.symm u) 0 = u 0 := by simp
  rw [rot90CCW_apply_zero] at h
  linarith

/-- Coordinate action of `PaperLib.MeanValuePotential.rot90CCW` on `!₂[a, b]`. -/
theorem rot90CCW_ofLp (a b : ℝ) : rot90CCW !₂[a, b] = !₂[-b, a] := by
  ext i
  fin_cases i <;> simp

/-- Inverse relation `rot90CCW.symm u = -rot90CCW u`. -/
theorem rot90CCW_symm_apply (u : EuclideanSpace ℝ (Fin 2)) :
    rot90CCW.symm u = -rot90CCW u := by
  ext i
  fin_cases i <;> simp

private lemma norm_sq_eq_sum_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma areaForm_smul_add_of_unit {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    stdPlaneOrientation.areaForm u v • (u + v) =
      (1 + ⟪u, v⟫_ℝ) • rot90CCW (u - v) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq_sum_sq, hu, one_pow]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_eq_sum_sq, hv, one_pow]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      stdPlaneOrientation_areaForm_apply, rot90CCW_apply_zero, PiLp.sub_apply, inner_fin_two]
    linear_combination v 1 * hu2 - u 1 * hv2
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      stdPlaneOrientation_areaForm_apply, rot90CCW_apply_one, PiLp.sub_apply, inner_fin_two]
    linear_combination u 0 * hv2 - v 0 * hu2

/-- **Lagrange--Grassmann unit-vector identity**: for nonzero $u, v \in \mathbb{R}^2$ with
$\|u\| \|v\| + \langle u, v \rangle \ne 0$,
$t(u, v) (\hat{u} + \hat{v}) = (\hat{u} - \hat{v})^{\perp}$ where
$\hat{u} = u / \|u\|$, $\hat{v} = v / \|v\|$, and $(a, b)^{\perp} = (-b, a)$. -/
theorem halfAngleTan_smul_add_unit {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hden : ‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ ≠ 0) :
    halfAngleTan u v • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v) = rot90CCW (‖u‖⁻¹ • u - ‖v‖⁻¹ • v) := by
  set uHat : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
  set vHat : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have huHat : ‖uHat‖ = 1 := by
    simp only [uHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le),
      inv_mul_cancel₀ hnu.ne']
  have hvHat : ‖vHat‖ = 1 := by
    simp only [vHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
      inv_mul_cancel₀ hnv.ne']
  have hdenHat : 1 + ⟪uHat, vHat⟫_ℝ ≠ 0 := by
    have hmul : ‖u‖ * ‖v‖ * (1 + ⟪uHat, vHat⟫_ℝ) = ‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ := by
      simp only [uHat, vHat, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [hnu.ne', hnv.ne']
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hden hmul.symm
  rw [← halfAngleTan_unit hu hv, halfAngleTan_def, huHat, hvHat, one_mul, div_eq_inv_mul,
    mul_smul, areaForm_smul_add_of_unit huHat hvHat, inv_smul_smul₀ hdenHat]

/-- Equivalent clockwise form of `PaperLib.MeanValuePotential.halfAngleTan_smul_add_unit`:
$t(u, v) (\hat{u} + \hat{v}) = J_{\mathrm{cw}}(\hat{v} - \hat{u})$. -/
theorem halfAngleTan_smul_add_unit_symm {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hden : ‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ ≠ 0) :
    halfAngleTan u v • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v) = rot90CCW.symm (‖v‖⁻¹ • v - ‖u‖⁻¹ • u) := by
  rw [halfAngleTan_smul_add_unit hu hv hden, rot90CCW_symm_apply, ← map_neg, neg_sub]

end PaperLib.MeanValuePotential

/-! ### Section 2: Polygonal Mean Value Coordinates and Hormann--Floater Identities -/

namespace PaperLib.Polygon

open PaperLib.MeanValuePotential _root_.Polygon

variable {n : ℕ}

/-- Sector half-angle tangent $t_i(x) = t(P_i - x, P_{i+1} - x)$ for sector $i$ of planar polygon
`P` viewed from `x`. -/
noncomputable def mvcSectorTan (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) : ℝ :=
  halfAngleTan (P i - x) (P (finRotate n i) - x)

/-- Definitional expansion of `PaperLib.Polygon.mvcSectorTan`. -/
theorem mvcSectorTan_def (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    mvcSectorTan P x i = halfAngleTan (P i - x) (P (finRotate n i) - x) := by rfl

/-- Cyclic relabelling `Polygon.rotate` shifts `PaperLib.Polygon.mvcSectorTan` by `finRotate n`. -/
@[simp, grind =] theorem mvcSectorTan_rotate (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    mvcSectorTan P.rotate x i = mvcSectorTan P x (finRotate n i) := by
  simp only [mvcSectorTan_def, rotate_apply]

/-- Floater mean value vertex weight
$w_i(x) = (t_{i-1}(x) + t_i(x)) / \|P_i - x\|$ at vertex `i` of `P`. -/
noncomputable def mvcVertexWeight (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) : ℝ :=
  (mvcSectorTan P x ((finRotate n).symm i) + mvcSectorTan P x i) / ‖P i - x‖

/-- Definitional expansion of `PaperLib.Polygon.mvcVertexWeight`. -/
theorem mvcVertexWeight_def (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    mvcVertexWeight P x i =
      (mvcSectorTan P x ((finRotate n).symm i) + mvcSectorTan P x i) / ‖P i - x‖ := by rfl

/-- Cyclic relabelling `Polygon.rotate` shifts `PaperLib.Polygon.mvcVertexWeight` by
`finRotate n`. -/
@[simp, grind =] theorem mvcVertexWeight_rotate (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    mvcVertexWeight P.rotate x i = mvcVertexWeight P x (finRotate n i) := by
  simp only [mvcVertexWeight_def, mvcSectorTan_rotate, rotate_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

/-- Mean value total weight $W(x) = \sum_{i \in \mathrm{Fin}\,n} w_i(x)$ of planar polygon `P`
at `x`. -/
noncomputable def mvcTotalWeight (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin n, mvcVertexWeight P x i

/-- Definitional expansion of `PaperLib.Polygon.mvcTotalWeight`. -/
theorem mvcTotalWeight_def (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcTotalWeight P x = ∑ i : Fin n, mvcVertexWeight P x i := by rfl

/-- A $0$-vertex polygon has mean value total weight $0$. -/
@[simp, grind =] theorem mvcTotalWeight_zero_vertices (P : Polygon (EuclideanSpace ℝ (Fin 2)) 0)
    (x : EuclideanSpace ℝ (Fin 2)) : mvcTotalWeight P x = 0 := by
  simp [mvcTotalWeight_def]

/-- Cyclic relabelling `Polygon.rotate` preserves `PaperLib.Polygon.mvcTotalWeight`. -/
@[simp, grind =] theorem mvcTotalWeight_rotate (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcTotalWeight P.rotate x = mvcTotalWeight P x := by
  simp only [mvcTotalWeight_def, mvcVertexWeight_rotate]
  exact Equiv.sum_comp (finRotate n) (fun j ↦ mvcVertexWeight P x j)

/-- Normalized Floater mean value coordinate $\lambda_i(x) = w_i(x) / W(x)$ at vertex `i`
of `P`. -/
noncomputable def mvcCoord (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) : ℝ :=
  mvcVertexWeight P x i / mvcTotalWeight P x

/-- Definitional expansion of `PaperLib.Polygon.mvcCoord`. -/
theorem mvcCoord_def (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    mvcCoord P x i = mvcVertexWeight P x i / mvcTotalWeight P x := by rfl

/-- Cyclic relabelling `Polygon.rotate` shifts `PaperLib.Polygon.mvcCoord` by `finRotate n`. -/
@[simp, grind =] theorem mvcCoord_rotate (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    mvcCoord P.rotate x i = mvcCoord P x (finRotate n i) := by
  simp only [mvcCoord_def, mvcVertexWeight_rotate, mvcTotalWeight_rotate]

/-- **Partition of unity**: the normalized mean value coordinates sum to $1$ whenever the total
weight $W(x)$ is nonzero. -/
theorem sum_mvcCoord {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} {x : EuclideanSpace ℝ (Fin 2)}
    (hW : mvcTotalWeight P x ≠ 0) :
    ∑ i : Fin n, mvcCoord P x i = 1 := by
  simp only [mvcCoord_def, ← Finset.sum_div, ← mvcTotalWeight_def]
  exact div_self hW

/-- **Hormann--Floater vector equilibrium identity**: whenever $P_i - x \ne 0$ and
$\|P_i - x\| \|P_{i+1} - x\| + \langle P_i - x, P_{i+1} - x \rangle \ne 0$ for every
$i \in \mathrm{Fin}\,n$, the mean value vertex weights satisfy
$\sum_{i} w_i(x) (P_i - x) = 0$. -/
theorem mvc_vector_equilibrium {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hs : ∀ i : Fin n, P i - x ≠ 0)
    (hden : ∀ i : Fin n,
      ‖P i - x‖ * ‖P (finRotate n i) - x‖ + ⟪P i - x, P (finRotate n i) - x⟫_ℝ ≠ 0) :
    ∑ i : Fin n, mvcVertexWeight P x i • (P i - x) = 0 := by
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ ‖P i - x‖⁻¹ • (P i - x)
  have hsplit : ∑ i : Fin n, mvcVertexWeight P x i • (P i - x) =
      ∑ i : Fin n, mvcSectorTan P x ((finRotate n).symm i) • u i +
        ∑ i : Fin n, mvcSectorTan P x i • u i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mvcVertexWeight_def, div_eq_mul_inv, mul_smul, add_smul]
  have hshift : ∑ i : Fin n, mvcSectorTan P x ((finRotate n).symm i) • u i =
      ∑ i : Fin n, mvcSectorTan P x i • u (finRotate n i) := by
    rw [← Equiv.sum_comp (finRotate n) (fun j ↦ mvcSectorTan P x ((finRotate n).symm j) • u j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
  rw [hsplit, hshift, add_comm, ← Finset.sum_add_distrib]
  have hpair : ∑ i : Fin n, (mvcSectorTan P x i • u i + mvcSectorTan P x i • u (finRotate n i)) =
      ∑ i : Fin n, rot90CCW (u i - u (finRotate n i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, mvcSectorTan_def]
    exact halfAngleTan_smul_add_unit (hs i) (hs (finRotate n i)) (hden i)
  rw [hpair, ← map_sum, Finset.sum_sub_distrib, Equiv.sum_comp (finRotate n) u, sub_self, map_zero]

/-- **Linear precision of Floater mean value coordinates**: whenever $P_i - x \ne 0$,
$\|P_i - x\| \|P_{i+1} - x\| + \langle P_i - x, P_{i+1} - x \rangle \ne 0$ for every
$i \in \mathrm{Fin}\,n$, and $W(x) \ne 0$, the normalized mean value coordinates satisfy
$\sum_{i} \lambda_i(x) P_i = x$. -/
theorem mvc_linear_precision {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hs : ∀ i : Fin n, P i - x ≠ 0)
    (hden : ∀ i : Fin n,
      ‖P i - x‖ * ‖P (finRotate n i) - x‖ + ⟪P i - x, P (finRotate n i) - x⟫_ℝ ≠ 0)
    (hW : mvcTotalWeight P x ≠ 0) :
    ∑ i : Fin n, mvcCoord P x i • P i = x := by
  have heq : ∑ i : Fin n, mvcVertexWeight P x i • P i = mvcTotalWeight P x • x := by
    have h0 := mvc_vector_equilibrium hs hden
    simp_rw [smul_sub] at h0
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← mvcTotalWeight_def, sub_eq_zero] at h0
    exact h0
  calc
    ∑ i : Fin n, mvcCoord P x i • P i
        = ∑ i : Fin n, (mvcTotalWeight P x)⁻¹ • (mvcVertexWeight P x i • P i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mvcCoord_def, div_eq_inv_mul, mul_smul]
    _ = (mvcTotalWeight P x)⁻¹ • ∑ i : Fin n, mvcVertexWeight P x i • P i := by
          rw [Finset.smul_sum]
    _ = x := by rw [heq, inv_smul_smul₀ hW]

/-! ### Section 3: Polygonal Mean Value Approximate Distance Functions -/

/-- Unnormalized polygonal mean value approximate distance function
$\phi_{\mathrm{raw}}(x) = 1 / W(x)$. -/
noncomputable def mvcRawADF (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / mvcTotalWeight P x

/-- Definitional expansion of `PaperLib.Polygon.mvcRawADF`. -/
theorem mvcRawADF_def (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcRawADF P x = 1 / mvcTotalWeight P x := by rfl

/-- Cyclic relabelling `Polygon.rotate` preserves `PaperLib.Polygon.mvcRawADF`. -/
@[simp, grind =] theorem mvcRawADF_rotate (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcRawADF P.rotate x = mvcRawADF P x := by
  simp only [mvcRawADF_def, mvcTotalWeight_rotate]

/-- First-order normalized polygonal mean value approximate distance function
$\phi_{\mathrm{mvc}}(x) = 2 / W(x)$. -/
noncomputable def mvcADF (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 / mvcTotalWeight P x

/-- Definitional expansion of `PaperLib.Polygon.mvcADF`. -/
theorem mvcADF_def (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcADF P x = 2 / mvcTotalWeight P x := by rfl

/-- Cyclic relabelling `Polygon.rotate` preserves `PaperLib.Polygon.mvcADF`. -/
@[simp, grind =] theorem mvcADF_rotate (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcADF P.rotate x = mvcADF P x := by
  simp only [mvcADF_def, mvcTotalWeight_rotate]

/-- The normalized polygonal mean value ADF equals twice the unnormalized ADF. -/
theorem mvcADF_eq_two_mul_raw (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcADF P x = 2 * mvcRawADF P x := by
  rw [mvcADF_def, mvcRawADF_def]
  ring

/-- Positivity of `PaperLib.Polygon.mvcRawADF` whenever the total weight $W(x)$ is positive. -/
theorem mvcRawADF_pos {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} {x : EuclideanSpace ℝ (Fin 2)}
    (hW : 0 < mvcTotalWeight P x) : 0 < mvcRawADF P x :=
  div_pos one_pos hW

/-- Positivity of `PaperLib.Polygon.mvcADF` whenever the total weight $W(x)$ is positive. -/
theorem mvcADF_pos {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} {x : EuclideanSpace ℝ (Fin 2)}
    (hW : 0 < mvcTotalWeight P x) : 0 < mvcADF P x :=
  div_pos zero_lt_two hW

/-- Combined mean value total weight $W_{\mathrm{nest}}(x) = W_{P_{\mathrm{out}}}(x) +
W_{P_{\mathrm{in}}}(x)$ for a nested pair of planar polygons. -/
noncomputable def mvcNestedTotalWeight {m : ℕ}
    (Pout : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (Pin : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mvcTotalWeight Pout x + mvcTotalWeight Pin x

/-- Definitional expansion of `PaperLib.Polygon.mvcNestedTotalWeight`. -/
theorem mvcNestedTotalWeight_def {m : ℕ}
    (Pout : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (Pin : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcNestedTotalWeight Pout Pin x = mvcTotalWeight Pout x + mvcTotalWeight Pin x := by rfl

/-- Normalized mean value ADF $\phi_{\mathrm{nest}}(x) = 2 / W_{\mathrm{nest}}(x)$ for a nested
pair of planar polygons. -/
noncomputable def mvcNestedADF {m : ℕ}
    (Pout : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (Pin : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 / mvcNestedTotalWeight Pout Pin x

/-- Definitional expansion of `PaperLib.Polygon.mvcNestedADF`. -/
theorem mvcNestedADF_def {m : ℕ}
    (Pout : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (Pin : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mvcNestedADF Pout Pin x = 2 / mvcNestedTotalWeight Pout Pin x := by rfl

/-- Positivity of `PaperLib.Polygon.mvcNestedADF` whenever the combined total weight is
positive. -/
theorem mvcNestedADF_pos {m : ℕ}
    {Pout : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Pin : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hW : 0 < mvcNestedTotalWeight Pout Pin x) : 0 < mvcNestedADF Pout Pin x :=
  div_pos zero_lt_two hW

/-- **Harmonic-mean R-equivalence identity**: whenever both component polygons have positive total
weight at `x`, the nested mean value ADF equals
$\phi_{\mathrm{out}}(x) \phi_{\mathrm{in}}(x) / (\phi_{\mathrm{out}}(x) +
\phi_{\mathrm{in}}(x))$. -/
theorem mvcNestedADF_eq_harmonic {m : ℕ}
    {Pout : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Pin : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hOut : 0 < mvcTotalWeight Pout x) (hIn : 0 < mvcTotalWeight Pin x) :
    mvcNestedADF Pout Pin x =
      (mvcADF Pout x * mvcADF Pin x) / (mvcADF Pout x + mvcADF Pin x) := by
  rw [mvcNestedADF_def, mvcNestedTotalWeight_def, mvcADF_def, mvcADF_def]
  have h1 : mvcTotalWeight Pout x ≠ 0 := hOut.ne'
  have h2 : mvcTotalWeight Pin x ≠ 0 := hIn.ne'
  have hsum : mvcTotalWeight Pout x + mvcTotalWeight Pin x ≠ 0 := (add_pos hOut hIn).ne'
  field_simp [h1, h2, hsum]
  ring

end PaperLib.Polygon

/-! ### Section 4: Boundary Asymptotics and Single-Edge Normal-Ray Model -/

namespace PaperLib.MeanValuePotential

/-- As the total mean value weight $W$ tends to $+\infty$, the normalized polygonal ADF $2 / W$
tends to $0$. -/
theorem tendsto_two_div_atTop :
    Filter.Tendsto (fun W : ℝ ↦ (2 : ℝ) / W) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop Filter.tendsto_id

/-- Single-edge inward normal-ray weight contribution at distance $d$ from a flat polygon edge
spanning $(-a, b)$:
$W_{\mathrm{edge}}(d; a, b) = (a / \sqrt{a^2 + d^2} + b / \sqrt{b^2 + d^2}) / d$. -/
noncomputable def edgeNormalRayWeight (a b d : ℝ) : ℝ :=
  (a / √(a ^ 2 + d ^ 2) + b / √(b ^ 2 + d ^ 2)) / d

/-- Definitional expansion of `PaperLib.MeanValuePotential.edgeNormalRayWeight`. -/
theorem edgeNormalRayWeight_def (a b d : ℝ) :
    edgeNormalRayWeight a b d = (a / √(a ^ 2 + d ^ 2) + b / √(b ^ 2 + d ^ 2)) / d := by rfl

/-- Desingularized single-edge normal-ray approximate distance function
$\Phi_c(d) = c / (W_{\mathrm{edge}}(d; a, b) + R(d))$ for $d \ne 0$, with $\Phi_c(0) = 0$. -/
noncomputable def edgeNormalRayPhi (c a b : ℝ) (R : ℝ → ℝ) (d : ℝ) : ℝ :=
  if d = 0 then 0 else c / (edgeNormalRayWeight a b d + R d)

/-- Definitional expansion of `PaperLib.MeanValuePotential.edgeNormalRayPhi`. -/
theorem edgeNormalRayPhi_def (c a b : ℝ) (R : ℝ → ℝ) (d : ℝ) :
    edgeNormalRayPhi c a b R d =
      if d = 0 then 0 else c / (edgeNormalRayWeight a b d + R d) := by rfl

/-- At the boundary edge $d = 0$, `PaperLib.MeanValuePotential.edgeNormalRayPhi` vanishes. -/
@[simp, grind =] theorem edgeNormalRayPhi_zero (c a b : ℝ) (R : ℝ → ℝ) :
    edgeNormalRayPhi c a b R 0 = 0 := by
  simp [edgeNormalRayPhi_def]

/-- For $d \ne 0$, dividing `PaperLib.MeanValuePotential.edgeNormalRayPhi` by $d$ cancels the
$1 / d$ singularity of `PaperLib.MeanValuePotential.edgeNormalRayWeight`. -/
theorem edgeNormalRayPhi_div_self {c a b d : ℝ} {R : ℝ → ℝ} (hd : d ≠ 0) :
    edgeNormalRayPhi c a b R d / d =
      c / (a / √(a ^ 2 + d ^ 2) + b / √(b ^ 2 + d ^ 2) + d * R d) := by
  rw [edgeNormalRayPhi_def]
  simp only [hd, ↓reduceIte, edgeNormalRayWeight_def, div_div]
  congr 1
  field_simp [hd]

/-- **Inward normal derivative along a flat polygon edge**: for any $a, b > 0$ and any remainder
$R$ continuous at $0$, $\Phi_c(d) / d \to c / 2$ as $d \to 0^+$. -/
theorem tendsto_edgeNormalRayPhi_div_self {c a b : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : ContinuousAt R 0) :
    Filter.Tendsto (fun d ↦ edgeNormalRayPhi c a b R d / d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c / 2)) := by
  let g : ℝ → ℝ := fun d ↦ c / (a / √(a ^ 2 + d ^ 2) + b / √(b ^ 2 + d ^ 2) + d * R d)
  have hsqa : √(a ^ 2 + (0 : ℝ) ^ 2) = a := by
    simpa only [sq, mul_zero, add_zero] using Real.sqrt_mul_self ha.le
  have hsqb : √(b ^ 2 + (0 : ℝ) ^ 2) = b := by
    simpa only [sq, mul_zero, add_zero] using Real.sqrt_mul_self hb.le
  have hca : ContinuousAt (fun d : ℝ ↦ a / √(a ^ 2 + d ^ 2)) 0 :=
    continuousAt_const.div
      ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt) (by rw [hsqa]; exact ha.ne')
  have hcb : ContinuousAt (fun d : ℝ ↦ b / √(b ^ 2 + d ^ 2)) 0 :=
    continuousAt_const.div
      ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt) (by rw [hsqb]; exact hb.ne')
  have hden0 : a / √(a ^ 2 + (0 : ℝ) ^ 2) + b / √(b ^ 2 + (0 : ℝ) ^ 2) + 0 * R 0 = 2 := by
    rw [hsqa, hsqb, div_self ha.ne', div_self hb.ne']
    norm_num
  have hcg : ContinuousAt g 0 :=
    continuousAt_const.div ((hca.add hcb).add (continuousAt_id.mul hR)) (by rw [hden0]; norm_num)
  have htg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (c / 2)) := by
    have hval : g 0 = c / 2 := by simp only [g, hden0]
    rw [← hval]
    exact hcg.tendsto.mono_left nhdsWithin_le_nhds
  refine htg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  exact (edgeNormalRayPhi_div_self hd.ne').symm

/-- Specialization $c = 1$: the unnormalized single-edge ADF $\phi_{\mathrm{raw}}$ has inward
normal derivative $1 / 2$ along a flat polygon edge. -/
theorem tendsto_edgeNormalRayPhi_one_div_self {a b : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : ContinuousAt R 0) :
    Filter.Tendsto (fun d ↦ edgeNormalRayPhi 1 a b R d / d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) :=
  tendsto_edgeNormalRayPhi_div_self ha hb hR

/-- Specialization $c = 2$: the normalized single-edge ADF $\phi_{\mathrm{mvc}}$ has unit inward
normal derivative $1$ along a flat polygon edge. -/
theorem tendsto_edgeNormalRayPhi_two_div_self {a b : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : ContinuousAt R 0) :
    Filter.Tendsto (fun d ↦ edgeNormalRayPhi 2 a b R d / d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [← h2]
  exact tendsto_edgeNormalRayPhi_div_self ha hb hR

/-- Right-hand derivative formulation of
`PaperLib.MeanValuePotential.tendsto_edgeNormalRayPhi_div_self`:
`edgeNormalRayPhi c a b R` has derivative `c / 2` within `(0, ∞)` at `0`. -/
theorem hasDerivWithinAt_edgeNormalRayPhi_zero {c a b : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : ContinuousAt R 0) :
    HasDerivWithinAt (edgeNormalRayPhi c a b R) (c / 2) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) :=
    Set.sdiff_singleton_eq_self (show (0 : ℝ) ∉ Set.Ioi 0 by simp)
  rw [hdiff]
  refine (tendsto_edgeNormalRayPhi_div_self (c := c) ha hb hR).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d _
  simp [slope_def_field, edgeNormalRayPhi_zero]

end PaperLib.MeanValuePotential

/-! ### Section 5: Unit-Square Center Evaluation and Non-Vacuity Witness -/

namespace PaperLib.Polygon

open PaperLib.MeanValuePotential _root_.Polygon

private lemma norm_unitSquarePolygon_sub_center (i : Fin 4) :
    ‖unitSquarePolygon i - !₂[(1 / 2 : ℝ), 1 / 2]‖ = 1 / √2 := by
  have hsq : ‖unitSquarePolygon i - !₂[(1 / 2 : ℝ), 1 / 2]‖ ^ 2 = (1 / √2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, one_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    fin_cases i <;>
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  have hpos : (0 : ℝ) ≤ 1 / √2 := by positivity
  nlinarith [norm_nonneg (unitSquarePolygon i - !₂[(1 / 2 : ℝ), 1 / 2]), sq_nonneg
    (‖unitSquarePolygon i - !₂[(1 / 2 : ℝ), 1 / 2]‖ - 1 / √2)]

private lemma inner_unitSquarePolygon_sub_center (i : Fin 4) :
    ⟪unitSquarePolygon i - !₂[(1 / 2 : ℝ), 1 / 2],
      unitSquarePolygon (finRotate 4 i) - !₂[(1 / 2 : ℝ), 1 / 2]⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;>
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, finRotate_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma areaForm_unitSquarePolygon_sub_center (i : Fin 4) :
    stdPlaneOrientation.areaForm
      (unitSquarePolygon i - !₂[(1 / 2 : ℝ), 1 / 2])
      (unitSquarePolygon (finRotate 4 i) - !₂[(1 / 2 : ℝ), 1 / 2]) = 1 / 2 := by
  rw [stdPlaneOrientation_areaForm_apply]
  fin_cases i <;>
    simp only [finRotate_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num

/-- At the center $(1 / 2, 1 / 2)$ of `Polygon.unitSquarePolygon`, every sector half-angle
tangent equals $1$. -/
theorem unitSquarePolygon_mvcSectorTan_center (i : Fin 4) :
    mvcSectorTan unitSquarePolygon !₂[(1 / 2 : ℝ), 1 / 2] i = 1 := by
  rw [mvcSectorTan_def, halfAngleTan_def, areaForm_unitSquarePolygon_sub_center,
    inner_unitSquarePolygon_sub_center, norm_unitSquarePolygon_sub_center,
    norm_unitSquarePolygon_sub_center]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

/-- At the center $(1 / 2, 1 / 2)$ of `Polygon.unitSquarePolygon`, every mean value vertex weight
equals $2 \sqrt{2}$. -/
theorem unitSquarePolygon_mvcVertexWeight_center (i : Fin 4) :
    mvcVertexWeight unitSquarePolygon !₂[(1 / 2 : ℝ), 1 / 2] i = 2 * √2 := by
  rw [mvcVertexWeight_def, unitSquarePolygon_mvcSectorTan_center,
    unitSquarePolygon_mvcSectorTan_center, norm_unitSquarePolygon_sub_center]
  have hsq : √2 ≠ 0 := by positivity
  field_simp [hsq]
  ring

/-- At the center $(1 / 2, 1 / 2)$ of `Polygon.unitSquarePolygon`, the mean value total weight
equals $8 \sqrt{2}$. -/
theorem unitSquarePolygon_mvcTotalWeight_center :
    mvcTotalWeight unitSquarePolygon !₂[(1 / 2 : ℝ), 1 / 2] = 8 * √2 := by
  rw [mvcTotalWeight_def, Fin.sum_univ_four]
  simp only [unitSquarePolygon_mvcVertexWeight_center]
  ring

/-- At the center $(1 / 2, 1 / 2)$ of `Polygon.unitSquarePolygon`, the normalized mean value ADF
equals $1 / (4 \sqrt{2})$. -/
theorem unitSquarePolygon_mvcADF_center :
    mvcADF unitSquarePolygon !₂[(1 / 2 : ℝ), 1 / 2] = 1 / (4 * √2) := by
  rw [mvcADF_def, unitSquarePolygon_mvcTotalWeight_center]
  have hsq : √2 ≠ 0 := by positivity
  field_simp [hsq]
  ring

/-- The normalized mean value ADF of `Polygon.unitSquarePolygon` is strictly positive at the
center $(1 / 2, 1 / 2)$. -/
theorem unitSquarePolygon_mvcADF_center_pos :
    0 < mvcADF unitSquarePolygon !₂[(1 / 2 : ℝ), 1 / 2] := by
  apply mvcADF_pos
  rw [unitSquarePolygon_mvcTotalWeight_center]
  positivity

/-- Non-vacuity witness for `PaperLib.Polygon.mvc_linear_precision`: at the center
$(1 / 2, 1 / 2)$ of `Polygon.unitSquarePolygon`, all hypotheses of Hormann--Floater linear
precision hold and the normalized mean value coordinates reproduce $(1 / 2, 1 / 2)$. -/
theorem unitSquarePolygon_mvc_linear_precision_center :
    ∑ i : Fin 4, mvcCoord unitSquarePolygon !₂[(1 / 2 : ℝ), 1 / 2] i • unitSquarePolygon i =
      !₂[(1 / 2 : ℝ), 1 / 2] := by
  refine mvc_linear_precision (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · rw [← norm_ne_zero_iff, norm_unitSquarePolygon_sub_center]
    positivity
  · rw [norm_unitSquarePolygon_sub_center, norm_unitSquarePolygon_sub_center,
      inner_unitSquarePolygon_sub_center, add_zero]
    positivity
  · rw [unitSquarePolygon_mvcTotalWeight_center]
    positivity

end PaperLib.Polygon
