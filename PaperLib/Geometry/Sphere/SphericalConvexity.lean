module

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Optimization.Conic.SphereProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Geodesics, Exponential Map, Spherical Convexity, and Projections

Intrinsic geodesic geometry, spherical convexity, and metric projections on spheres
`Metric.sphere (0 : E) r` in real inner product spaces `E`:

1. **Intrinsic distance formulas**: arccosine formulas for `Metric.sphericalDist` on `S(E)` and
   `S(E, r)`.
2. **Spherical geodesics, exponential map, and logarithm**: `Metric.sphericalGeodesicVec` /
   `Metric.sphericalGeodesic`, `Metric.sphericalGeodesicVel`, `Metric.sphericalExpVec` /
   `Metric.sphericalExp`, and `Metric.sphericalLogVec` with derivative, norm, and inverse laws.
3. **Radial cones and spherical convexity**: `Metric.radialCone`, `Metric.IsSphericallyConvex`,
   `Metric.isSphericallyConvex_iff_convex_and_pointed`, `Metric.isClosed_radialCone_of_isClosed`,
   and `Metric.not_isSphericallyConvex_closedHemisphere`.
4. **Spherical metric projections**: `Metric.sphericalProj`, chordal and inner-product
   equivalences, Ferreira–Iusem–Németh projections onto proper cones
   (`Metric.sphericalProj_eq_singleton_of_properCone`,
   `Metric.sphericalProj_radius_eq_singleton_of_properCone`), and closed hemisphere projections
   (`Metric.sphericalProj_closedHalfspace_eq_singleton`).
5. **Planar witnesses on `EuclideanSpace ℝ (Fin 2)`**: spherical convexity of the nonnegative
   quadrant on `S¹`, non-convexity of `{x | 0 ≤ x 0}`, and concrete projection witnesses.

## Main declarations

* `Metric.sphericalDist_unit_eq_arccos_inner`, `Metric.sphericalDist_eq_radius_mul_arccos`
* `Metric.sphericalGeodesicVec`, `Metric.sphericalGeodesicVel`, `Metric.sphericalExpVec`,
  `Metric.sphericalLogVec`, `Metric.sphericalGeodesic`, `Metric.sphericalExp`
* `Metric.radialCone`, `Metric.isClosed_radialCone_of_isClosed`, `Metric.radialProperCone`,
  `Metric.IsSphericallyConvex`, `Metric.isSphericallyConvex_iff_convex_and_pointed`,
  `Metric.not_isSphericallyConvex_closedHemisphere`,
  `Metric.not_isSphericallyConvex_closedHemisphere_of_two_le_finrank`
* `Metric.sphericalProj`, `Metric.mem_sphericalProj_iff_norm_sub_sq_le`,
  `Metric.mem_sphericalProj_iff_inner_le`, `Metric.mem_sphericalProj_unit_cone_iff_mem_sphereProj`,
  `Metric.sphericalProj_radius_eq_singleton_of_properCone`,
  `Metric.sphericalProj_eq_singleton_of_properCone`, `Metric.hemisphereProjVec`,
  `Metric.infDist_closedHalfspace_eq`, `Metric.sphericalProj_closedHalfspace_eq_singleton`
* `Metric.isSphericallyConvex_nonnegOrthant_euclideanFinTwo`,
  `Metric.not_isSphericallyConvex_closedHemisphere_euclideanFinTwo`,
  `Metric.sphericalProj_nonnegOrthant_euclideanFinTwo_witness`,
  `Metric.sphericalProj_closedHalfspace_euclideanFinTwo_witness`
-/

public section

open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Metric

/-! ### Intrinsic Distance Formulas on Spheres -/

section DistanceAndHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_inv_smul_eq_one {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

private lemma inner_mem_Icc_of_norm_eq_one {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ⟪u, w⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]; simpa [hu, hw] using abs_real_inner_le_norm u w

private lemma angle_mem_Ioo_of_ne_of_ne_neg {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) :
    InnerProductGeometry.angle u w ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hmem := inner_mem_Icc_of_norm_eq_one hu hw
  have hlt1 : ⟪u, w⟫_ℝ < 1 :=
    lt_of_le_of_ne hmem.2 fun heq ↦ hne ((inner_eq_one_iff_of_norm_eq_one hu hw).1 heq)
  have hgt1 : -1 < ⟪u, w⟫_ℝ := lt_of_le_of_ne hmem.1 fun heq ↦ hant <| by
    have hneg1 : ⟪u, -w⟫_ℝ = 1 := by rw [inner_neg_right, ← heq, neg_neg]
    exact (inner_eq_one_iff_of_norm_eq_one hu (by simpa using hw)).1 hneg1
  rw [InnerProductGeometry.angle, hu, hw, mul_one, div_one]
  exact ⟨Real.arccos_pos.2 hlt1, Real.arccos_lt_pi.2 hgt1⟩

private lemma sin_angle_pos_of_ne_of_ne_neg {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) : 0 < Real.sin (InnerProductGeometry.angle u w) :=
  let h := angle_mem_Ioo_of_ne_of_ne_neg hu hw hne hant; Real.sin_pos_of_pos_of_lt_pi h.1 h.2

/-- On the unit sphere (`r = 1`), `Metric.sphericalDist 1 u w` equals
`Real.arccos ⟪(u : E), (w : E)⟫_ℝ`. -/
theorem sphericalDist_unit_eq_arccos_inner (u w : sphere (0 : E) 1) :
    sphericalDist 1 u w = Real.arccos ⟪(u : E), (w : E)⟫_ℝ := by
  rw [sphericalDist_one, InnerProductGeometry.angle, norm_eq_of_mem_sphere u,
    norm_eq_of_mem_sphere w, mul_one, div_one]

/-- On `sphere (0 : E) r` of positive radius `0 < r`, `Metric.sphericalDist r u w` equals
`r * Real.arccos ⟪r⁻¹ • (u : E), r⁻¹ • (w : E)⟫_ℝ`. -/
theorem sphericalDist_eq_radius_mul_arccos {r : ℝ} (hr : 0 < r) (u w : sphere (0 : E) r) :
    sphericalDist r u w = r * Real.arccos ⟪r⁻¹ • (u : E), r⁻¹ • (w : E)⟫_ℝ := by
  rw [sphericalDist_apply, InnerProductGeometry.angle, mem_sphere_zero_iff_norm.1 u.2,
    mem_sphere_zero_iff_norm.1 w.2, real_inner_smul_left, real_inner_smul_right]
  congr 2; field_simp [hr.ne']

end DistanceAndHelpers

/-! ### Spherical Geodesics, Exponential Map, and Logarithm -/

section GeodesicExpLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Arclength-parametrized geodesic formula on unit vectors `u, w : E` at `t : ℝ`. -/
noncomputable def sphericalGeodesicVec (u w : E) (t : ℝ) : E :=
  (Real.sin (InnerProductGeometry.angle u w))⁻¹ •
    (Real.sin (InnerProductGeometry.angle u w - t) • u + Real.sin t • w)

/-- Definitional unfolding of `Metric.sphericalGeodesicVec`. -/
theorem sphericalGeodesicVec_def (u w : E) (t : ℝ) :
    sphericalGeodesicVec u w t = (Real.sin (InnerProductGeometry.angle u w))⁻¹ •
      (Real.sin (InnerProductGeometry.angle u w - t) • u + Real.sin t • w) := (rfl)

/-- Initial unit-speed tangent velocity `(sin θ)⁻¹ • (w - ⟪u, w⟫_ℝ • u)` of the geodesic from `u`
to `w`, where `θ = InnerProductGeometry.angle u w`. -/
noncomputable def sphericalGeodesicVel (u w : E) : E :=
  (Real.sin (InnerProductGeometry.angle u w))⁻¹ • (w - ⟪u, w⟫_ℝ • u)

/-- Definitional unfolding of `Metric.sphericalGeodesicVel`. -/
theorem sphericalGeodesicVel_def (u w : E) :
    sphericalGeodesicVel u w =
      (Real.sin (InnerProductGeometry.angle u w))⁻¹ • (w - ⟪u, w⟫_ℝ • u) := (rfl)

/-- For unit vectors `u, w`, `Metric.sphericalGeodesicVel u w` equals
`-(Real.cot θ) • u + (Real.sin θ)⁻¹ • w`. -/
theorem sphericalGeodesicVel_eq_neg_cot_smul_add {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    sphericalGeodesicVel u w = -(Real.cot (InnerProductGeometry.angle u w)) • u +
      (Real.sin (InnerProductGeometry.angle u w))⁻¹ • w := by
  rw [sphericalGeodesicVel_def, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hw,
    smul_sub, smul_smul, Real.cot_eq_cos_div_sin, div_eq_inv_mul]; module

/-- For any unit vector `u` and vector `w`, `Metric.sphericalGeodesicVel u w` is orthogonal to
`u`. -/
theorem inner_sphericalGeodesicVel_left {u : E} (hu : ‖u‖ = 1) (w : E) :
    ⟪u, sphericalGeodesicVel u w⟫_ℝ = 0 := by
  rw [sphericalGeodesicVel_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self, mul_zero]

/-- For non-collinear unit vectors `u, w` (`u ≠ w`, `u ≠ -w`), `sphericalGeodesicVel u w` has
unit norm. -/
theorem norm_sphericalGeodesicVel {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) : ‖sphericalGeodesicVel u w‖ = 1 := by
  set θ := InnerProductGeometry.angle u w
  have hsin : 0 < Real.sin θ := sin_angle_pos_of_ne_of_ne_neg hu hw hne hant
  have hcos : ⟪u, w⟫_ℝ = Real.cos θ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hw
  have hcos' : ⟪w, u⟫_ℝ = Real.cos θ := by rw [real_inner_comm, hcos]
  have hsq : ‖w - ⟪u, w⟫_ℝ • u‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sub_sq_real, hw, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, hcos, hcos']; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsub : ‖w - ⟪u, w⟫_ℝ • u‖ = Real.sin θ := by
    nlinarith [norm_nonneg (w - ⟪u, w⟫_ℝ • u), hsin]
  rw [sphericalGeodesicVel_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsin.le),
    hsub, inv_mul_cancel₀ hsin.ne']

/-- At `t = 0`, `Metric.sphericalGeodesicVec u w` evaluates to `u` for `u ≠ ± w`. -/
theorem sphericalGeodesicVec_zero {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) : sphericalGeodesicVec u w 0 = u := by
  simp [sphericalGeodesicVec_def, (sin_angle_pos_of_ne_of_ne_neg hu hw hne hant).ne']

/-- At `t = angle u w`, `Metric.sphericalGeodesicVec u w` evaluates to `w` for `u ≠ ± w`. -/
theorem sphericalGeodesicVec_angle {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) :
    sphericalGeodesicVec u w (InnerProductGeometry.angle u w) = w := by
  simp [sphericalGeodesicVec_def, (sin_angle_pos_of_ne_of_ne_neg hu hw hne hant).ne']

/-- For unit vectors `u, w`, `sphericalGeodesicVec u w` has derivative `sphericalGeodesicVel u w`
at `0`. -/
theorem hasDerivAt_sphericalGeodesicVec_zero {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    HasDerivAt (sphericalGeodesicVec u w) (sphericalGeodesicVel u w) 0 := by
  set θ := InnerProductGeometry.angle u w
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (θ - t)) (-Real.cos θ) 0 := by
    simpa [Real.sin_sub] using ((Real.hasDerivAt_cos 0).const_mul (Real.sin θ)).fun_sub
      ((Real.hasDerivAt_sin 0).const_mul (Real.cos θ))
  have h2 := ((h1.smul_const u).fun_add ((Real.hasDerivAt_sin 0).smul_const w)).const_smul
    (Real.sin θ)⁻¹
  have hvel : (Real.sin θ)⁻¹ • ((-Real.cos θ) • u + Real.cos 0 • w) =
      sphericalGeodesicVel u w := by
    rw [sphericalGeodesicVel_def, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hw,
      Real.cos_zero, one_smul]; congr 1; module
  rw [← hvel]; exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Ambient spherical exponential map at `u : E` applied to tangent vector `v : E`. -/
noncomputable def sphericalExpVec (u v : E) : E :=
  @ite _ (v = 0) (Classical.propDecidable _) u (Real.cos ‖v‖ • u + (Real.sin ‖v‖ / ‖v‖) • v)

/-- Definitional unfolding of `Metric.sphericalExpVec`. -/
theorem sphericalExpVec_def (u v : E) :
    sphericalExpVec u v = @ite _ (v = 0) (Classical.propDecidable _) u
      (Real.cos ‖v‖ • u + (Real.sin ‖v‖ / ‖v‖) • v) := (rfl)

/-- Evaluating `Metric.sphericalExpVec` at `0` returns `u`. -/
@[simp] theorem sphericalExpVec_zero (u : E) : sphericalExpVec u 0 = u := ite_eq_left rfl

/-- For unit `u` and `v` orthogonal to `u`, `Metric.sphericalExpVec u v` has unit norm. -/
theorem norm_sphericalExpVec {u v : E} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ‖sphericalExpVec u v‖ = 1 := by
  classical
  rw [sphericalExpVec_def]; split_ifs with hv
  · exact hu
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hsq : ‖Real.cos ‖v‖ • u + (Real.sin ‖v‖ / ‖v‖) • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero,
        mul_zero, add_zero, norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, mul_pow, sq_abs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnv)]
      exact Real.cos_sq_add_sin_sq ‖v‖
    nlinarith [norm_nonneg (Real.cos ‖v‖ • u + (Real.sin ‖v‖ / ‖v‖) • v)]

/-- For unit `u` and `v` orthogonal to `u`, `⟪u, sphericalExpVec u v⟫_ℝ = cos ‖v‖`. -/
theorem inner_sphericalExpVec_left {u v : E} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ⟪u, sphericalExpVec u v⟫_ℝ = Real.cos ‖v‖ := by
  classical
  rw [sphericalExpVec_def]; split_ifs with hv
  · simp [hv, hu]
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huv, one_pow, mul_one, mul_zero, add_zero]

/-- Along any unit vector `v`, `Metric.sphericalExpVec u (t • v) = cos t • u + sin t • v`. -/
theorem sphericalExpVec_smul_of_norm_eq_one (u : E) {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    sphericalExpVec u (t • v) = Real.cos t • u + Real.sin t • v := by
  classical
  rw [sphericalExpVec_def]; split_ifs with htv
  · simp [(smul_eq_zero.1 htv).resolve_right (fun h ↦ by simp [h] at hv)]
  · have ht0 : t ≠ 0 := fun h ↦ htv (by simp [h])
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, Real.cos_abs, smul_smul]; congr 1
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · rw [abs_of_neg ht, Real.sin_neg]; congr 1; field_simp [ht.ne]
    · rw [abs_of_pos ht]; congr 1; field_simp [ht.ne']

/-- For non-collinear unit vectors `u, w`, `sphericalGeodesicVec u w t` equals
`sphericalExpVec u (t • sphericalGeodesicVel u w)`. -/
theorem sphericalGeodesicVec_eq_sphericalExpVec {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) (t : ℝ) :
    sphericalGeodesicVec u w t = sphericalExpVec u (t • sphericalGeodesicVel u w) := by
  set θ := InnerProductGeometry.angle u w
  have hsin : Real.sin θ ≠ 0 := (sin_angle_pos_of_ne_of_ne_neg hu hw hne hant).ne'
  rw [sphericalExpVec_smul_of_norm_eq_one u (norm_sphericalGeodesicVel hu hw hne hant) t,
    sphericalGeodesicVec_def, sphericalGeodesicVel_def, Real.sin_sub,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hw]
  change (Real.sin θ)⁻¹ • ((Real.sin θ * Real.cos t - Real.cos θ * Real.sin t) • u +
      Real.sin t • w) = Real.cos t • u + Real.sin t • ((Real.sin θ)⁻¹ • (w - Real.cos θ • u))
  simp only [smul_add, smul_sub, sub_smul, smul_smul]
  rw [show (Real.sin θ)⁻¹ * (Real.sin θ * Real.cos t) = Real.cos t by field_simp [hsin],
    show (Real.sin θ)⁻¹ * (Real.cos θ * Real.sin t) =
      Real.sin t * ((Real.sin θ)⁻¹ * Real.cos θ) by ring,
    show (Real.sin θ)⁻¹ * Real.sin t = Real.sin t * (Real.sin θ)⁻¹ by ring]
  module

/-- For non-collinear unit vectors `u, w`, `Metric.sphericalGeodesicVec u w t` has unit norm for
every `t : ℝ`. -/
theorem norm_sphericalGeodesicVec {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hant : u ≠ -w) (t : ℝ) : ‖sphericalGeodesicVec u w t‖ = 1 := by
  rw [sphericalGeodesicVec_eq_sphericalExpVec hu hw hne hant t]
  exact norm_sphericalExpVec hu (by
    rw [real_inner_smul_right, inner_sphericalGeodesicVel_left hu w, mul_zero])

/-- Ambient spherical logarithm at `u : E` of `w : E`. -/
noncomputable def sphericalLogVec (u w : E) : E :=
  @ite _ (w = u) (Classical.propDecidable _) 0
    ((InnerProductGeometry.angle u w / Real.sin (InnerProductGeometry.angle u w)) •
      (w - ⟪u, w⟫_ℝ • u))

/-- Definitional unfolding of `Metric.sphericalLogVec`. -/
theorem sphericalLogVec_def (u w : E) :
    sphericalLogVec u w = @ite _ (w = u) (Classical.propDecidable _) 0
      ((InnerProductGeometry.angle u w / Real.sin (InnerProductGeometry.angle u w)) •
        (w - ⟪u, w⟫_ℝ • u)) := (rfl)

/-- Evaluating `Metric.sphericalLogVec u u` returns `0`. -/
@[simp, grind =] theorem sphericalLogVec_self (u : E) : sphericalLogVec u u = 0 := ite_eq_left rfl

/-- Evaluation of `Metric.sphericalLogVec` at distinct vectors `w ≠ u`. -/
theorem sphericalLogVec_of_ne {u w : E} (hne : w ≠ u) :
    sphericalLogVec u w =
      (InnerProductGeometry.angle u w / Real.sin (InnerProductGeometry.angle u w)) •
        (w - ⟪u, w⟫_ℝ • u) := by
  rw [sphericalLogVec_def, ite_eq_right hne]

/-- For a unit vector `u` and any vector `w`, `Metric.sphericalLogVec u w` is orthogonal to `u`. -/
theorem inner_sphericalLogVec_left {u : E} (hu : ‖u‖ = 1) (w : E) :
    ⟪u, sphericalLogVec u w⟫_ℝ = 0 := by
  classical
  rw [sphericalLogVec_def]
  split_ifs
  · simp
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self, mul_zero]

/-- For a unit vector `u` and any vector `w`, `⟪sphericalLogVec u w, u⟫_ℝ = 0`. -/
theorem inner_sphericalLogVec_right {u : E} (hu : ‖u‖ = 1) (w : E) :
    ⟪sphericalLogVec u w, u⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_sphericalLogVec_left hu w

/-- When `w ≠ u`, `Metric.sphericalLogVec u w = angle u w • Metric.sphericalGeodesicVel u w`. -/
theorem sphericalLogVec_eq_angle_smul_vel {u w : E} (hne : w ≠ u) :
    sphericalLogVec u w = InnerProductGeometry.angle u w • sphericalGeodesicVel u w := by
  rw [sphericalLogVec_of_ne hne, sphericalGeodesicVel_def, div_eq_mul_inv, smul_smul]

/-- For non-antipodal unit vectors `u, w` (`w ≠ -u`), `‖sphericalLogVec u w‖ = angle u w`. -/
theorem norm_sphericalLogVec {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hant : w ≠ -u) :
    ‖sphericalLogVec u w‖ = InnerProductGeometry.angle u w := by
  by_cases hne : w = u
  · subst hne; simp [InnerProductGeometry.angle_self (fun h ↦ by simp [h] at hu : w ≠ 0)]
  · have hant' : u ≠ -w := fun h ↦ hant (by rw [h, neg_neg])
    rw [sphericalLogVec_eq_angle_smul_vel hne, norm_smul,
      Real.norm_of_nonneg (InnerProductGeometry.angle_nonneg u w),
      norm_sphericalGeodesicVel hu hw (fun h ↦ hne h.symm) hant', mul_one]

/-- Inverse relation: for non-antipodal unit vectors `u, w` (`w ≠ -u`),
`sphericalExpVec u (sphericalLogVec u w) = w`. -/
theorem sphericalExpVec_sphericalLogVec {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hant : w ≠ -u) : sphericalExpVec u (sphericalLogVec u w) = w := by
  by_cases hne : w = u
  · subst hne; simp
  · have hant' : u ≠ -w := fun h ↦ hant (by rw [h, neg_neg])
    rw [sphericalLogVec_eq_angle_smul_vel hne,
      ← sphericalGeodesicVec_eq_sphericalExpVec hu hw (fun h ↦ hne h.symm) hant',
      sphericalGeodesicVec_angle hu hw (fun h ↦ hne h.symm) hant']

/-- Cotangent–cosecant formula for `Metric.sphericalLogVec u w` for distinct non-antipodal unit
vectors `u, w`. -/
theorem sphericalLogVec_eq_angle_smul_cot_csc {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : w ≠ u) (_ : w ≠ -u) :
    sphericalLogVec u w = InnerProductGeometry.angle u w •
      (-(Real.cot (InnerProductGeometry.angle u w)) • u +
        (Real.sin (InnerProductGeometry.angle u w))⁻¹ • w) := by
  rw [sphericalLogVec_eq_angle_smul_vel hne, sphericalGeodesicVel_eq_neg_cot_smul_add hu hw]

/-- Bundled minimizing geodesic on `sphere (0 : E) 1` joining distinct non-antipodal points. -/
noncomputable def sphericalGeodesic (u w : sphere (0 : E) 1) (hne : u ≠ w)
    (hant : (u : E) ≠ -(w : E)) (t : ℝ) : sphere (0 : E) 1 :=
  ⟨sphericalGeodesicVec (u : E) (w : E) t,
    mem_sphere_zero_iff_norm.2 (norm_sphericalGeodesicVec (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere w) (Subtype.coe_ne_coe.2 hne) hant t)⟩

/-- Definitional unfolding of `Metric.sphericalGeodesic`. -/
theorem sphericalGeodesic_def (u w : sphere (0 : E) 1) (hne : u ≠ w)
    (hant : (u : E) ≠ -(w : E)) (t : ℝ) :
    sphericalGeodesic u w hne hant t = ⟨sphericalGeodesicVec (u : E) (w : E) t,
      mem_sphere_zero_iff_norm.2 (norm_sphericalGeodesicVec (norm_eq_of_mem_sphere u)
        (norm_eq_of_mem_sphere w) (Subtype.coe_ne_coe.2 hne) hant t)⟩ := (rfl)

/-- Coercing `Metric.sphericalGeodesic u w hne hant t` to `E` gives `sphericalGeodesicVec`. -/
@[simp, grind =] theorem coe_sphericalGeodesic_apply (u w : sphere (0 : E) 1) (hne : u ≠ w)
    (hant : (u : E) ≠ -(w : E)) (t : ℝ) :
    (sphericalGeodesic u w hne hant t : E) = sphericalGeodesicVec (u : E) (w : E) t := (rfl)

/-- At `t = 0`, `Metric.sphericalGeodesic u w hne hant` evaluates to `u`. -/
@[simp] theorem sphericalGeodesic_zero (u w : sphere (0 : E) 1) (hne : u ≠ w)
    (hant : (u : E) ≠ -(w : E)) : sphericalGeodesic u w hne hant 0 = u :=
  Subtype.ext (sphericalGeodesicVec_zero (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere w)
    (Subtype.coe_ne_coe.2 hne) hant)

/-- At `t = InnerProductGeometry.angle (u : E) (w : E)`, `sphericalGeodesic u w` gives `w`. -/
@[simp] theorem sphericalGeodesic_angle (u w : sphere (0 : E) 1) (hne : u ≠ w)
    (hant : (u : E) ≠ -(w : E)) :
    sphericalGeodesic u w hne hant (InnerProductGeometry.angle (u : E) (w : E)) = w :=
  Subtype.ext (sphericalGeodesicVec_angle (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere w)
    (Subtype.coe_ne_coe.2 hne) hant)

/-- Bundled spherical exponential map on `sphere (0 : E) 1`. -/
noncomputable def sphericalExp (u : sphere (0 : E) 1) (v : E) (hv : ⟪(u : E), v⟫_ℝ = 0) :
    sphere (0 : E) 1 :=
  ⟨sphericalExpVec (u : E) v,
    mem_sphere_zero_iff_norm.2 (norm_sphericalExpVec (norm_eq_of_mem_sphere u) hv)⟩

/-- Definitional unfolding of `Metric.sphericalExp`. -/
theorem sphericalExp_def (u : sphere (0 : E) 1) (v : E) (hv : ⟪(u : E), v⟫_ℝ = 0) :
    sphericalExp u v hv = ⟨sphericalExpVec (u : E) v,
      mem_sphere_zero_iff_norm.2 (norm_sphericalExpVec (norm_eq_of_mem_sphere u) hv)⟩ := (rfl)

/-- Coercing `Metric.sphericalExp u v hv` to `E` gives `Metric.sphericalExpVec (u : E) v`. -/
@[simp, grind =] theorem coe_sphericalExp_apply (u : sphere (0 : E) 1) (v : E)
    (hv : ⟪(u : E), v⟫_ℝ = 0) : (sphericalExp u v hv : E) = sphericalExpVec (u : E) v := (rfl)

/-- Evaluating `Metric.sphericalExp` at `0` returns `u`. -/
@[simp] theorem sphericalExp_zero (u : sphere (0 : E) 1) (hv : ⟪(u : E), (0 : E)⟫_ℝ = 0) :
    sphericalExp u 0 hv = u := Subtype.ext (sphericalExpVec_zero (u : E))

/-- On `sphere (0 : E) 1`, `Metric.sphericalExp` inverts `Metric.sphericalLogVec` away from `-u`. -/
theorem sphericalExp_sphericalLogVec {u w : sphere (0 : E) 1} (hant : (w : E) ≠ -(u : E)) :
    sphericalExp u (sphericalLogVec (u : E) (w : E))
        (inner_sphericalLogVec_left (norm_eq_of_mem_sphere u) (w : E)) = w :=
  Subtype.ext (sphericalExpVec_sphericalLogVec (norm_eq_of_mem_sphere u)
    (norm_eq_of_mem_sphere w) hant)

end GeodesicExpLog

/-! ### Radial Cones and Spherical Convexity -/

section SphericalConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial cone generated by `C : Set (sphere (0 : E) 1)`. -/
def radialCone (C : Set (sphere (0 : E) 1)) : Set E :=
  {x | ∃ z : ℝ, 0 ≤ z ∧ ∃ s ∈ C, x = z • (s : E)}

/-- Definitional unfolding of `Metric.radialCone`. -/
theorem radialCone_def (C : Set (sphere (0 : E) 1)) :
    radialCone C = {x | ∃ z : ℝ, 0 ≤ z ∧ ∃ s ∈ C, x = z • (s : E)} := (rfl)

/-- Characterization of membership in `Metric.radialCone C`. -/
@[simp, grind =] theorem mem_radialCone_iff {C : Set (sphere (0 : E) 1)} {x : E} :
    x ∈ radialCone C ↔ ∃ z : ℝ, 0 ≤ z ∧ ∃ s ∈ C, x = z • (s : E) := Iff.rfl

/-- If `C` is nonempty, then `0 ∈ Metric.radialCone C`. -/
theorem zero_mem_radialCone {C : Set (sphere (0 : E) 1)} (hC : C.Nonempty) :
    (0 : E) ∈ radialCone C := let ⟨s, hs⟩ := hC; ⟨0, le_rfl, s, hs, (zero_smul ℝ (s : E)).symm⟩

/-- `Metric.radialCone C` is closed under scaling by nonnegative real numbers. -/
theorem smul_mem_radialCone {C : Set (sphere (0 : E) 1)} {x : E} (hx : x ∈ radialCone C)
    {a : ℝ} (ha : 0 ≤ a) : a • x ∈ radialCone C := by
  obtain ⟨z, hz, s, hs, rfl⟩ := hx; exact ⟨a * z, mul_nonneg ha hz, s, hs, smul_smul a z (s : E)⟩

/-- Every element of `C` coerced to `E` belongs to `Metric.radialCone C`. -/
theorem coe_mem_radialCone {C : Set (sphere (0 : E) 1)} {s : sphere (0 : E) 1} (hs : s ∈ C) :
    (s : E) ∈ radialCone C := ⟨1, zero_le_one, s, hs, (one_smul ℝ (s : E)).symm⟩

private lemma mem_radialCone_iff_of_ne_zero {C : Set (sphere (0 : E) 1)} {x : E} (hx0 : x ≠ 0) :
    x ∈ radialCone C ↔ ∃ hx : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1, ⟨‖x‖⁻¹ • x, hx⟩ ∈ C := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := norm_inv_smul_eq_one hx0
  refine ⟨fun ⟨z, hz, s, hs, hxz⟩ ↦ ?_, fun ⟨hx, hs⟩ ↦
    ⟨‖x‖, hnx.le, ⟨‖x‖⁻¹ • x, hx⟩, hs, (smul_inv_smul₀ hnx.ne' x).symm⟩⟩
  subst hxz
  have hzpos : 0 < z := lt_of_le_of_ne hz fun h ↦ hx0 (by simp [← h])
  have hns : ‖z • (s : E)‖ = z := by
    rw [norm_smul, Real.norm_of_nonneg hz, norm_eq_of_mem_sphere s, mul_one]
  refine ⟨mem_sphere_zero_iff_norm.2 hnorm, ?_⟩
  have heq : (⟨‖z • (s : E)‖⁻¹ • (z • (s : E)),
      mem_sphere_zero_iff_norm.2 hnorm⟩ : sphere (0 : E) 1) = s := by
    apply Subtype.ext; change ‖z • (s : E)‖⁻¹ • (z • (s : E)) = (s : E)
    rw [hns, inv_smul_smul₀ hzpos.ne']
  rwa [heq]

/-- In any real inner product space `E`, if `C : Set (sphere (0 : E) 1)` is closed and nonempty,
then its radial cone `Metric.radialCone C` is closed in `E`. -/
theorem isClosed_radialCone_of_isClosed {C : Set (sphere (0 : E) 1)}
    (hCclosed : IsClosed C) (hCne : C.Nonempty) : IsClosed (radialCone C) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_radialCone hCne
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let s : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hx0)⟩
    have hClosedIm : IsClosed ((Subtype.val : sphere (0 : E) 1 → E) '' C) :=
      (isClosed_sphere.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).1 hCclosed
    have hx_cl : x ∈ closure (radialCone C ∩ {y : E | y ≠ 0}) := by
      rw [mem_closure_iff_nhds] at hx ⊢; intro U hU
      obtain ⟨y, hyU, hy⟩ := hx (U ∩ {y : E | y ≠ 0}) (Filter.inter_mem hU (isOpen_ne.mem_nhds hx0))
      exact ⟨y, hyU.1, hy, hyU.2⟩
    have him_sub : (fun y : E ↦ ‖y‖⁻¹ • y) '' (radialCone C ∩ {y : E | y ≠ 0}) ⊆
        (Subtype.val : sphere (0 : E) 1 → E) '' C := by
      rintro _ ⟨y, ⟨hyC, hy0⟩, rfl⟩
      obtain ⟨hy_sphere, hys⟩ := (mem_radialCone_iff_of_ne_zero hy0).1 hyC
      exact ⟨⟨‖y‖⁻¹ • y, hy_sphere⟩, hys, rfl⟩
    have hs_cl : (s : E) ∈ closure ((Subtype.val : sphere (0 : E) 1 → E) '' C) :=
      closure_mono him_sub (mem_closure_image
        ((continuous_norm.continuousAt.inv₀ hnx.ne').smul continuousAt_id) hx_cl)
    rw [hClosedIm.closure_eq] at hs_cl
    obtain ⟨t, htC, hteq⟩ := hs_cl; rw [Subtype.ext hteq] at htC
    exact (mem_radialCone_iff_of_ne_zero hx0).2 ⟨s.2, htC⟩

/-- A subset `C` of `sphere (0 : E) 1` is spherically convex if it contains every minimizing
geodesic `Metric.sphericalGeodesic u w hne hant t` (`t ∈ [0, angle u w]`) for distinct
non-antipodal `u, w ∈ C`, and every antipodal great semicircle `TauCeti.greatCircle u v h t`
(`t ∈ [0, π]`) whenever `u, -u ∈ C` and `v` is a unit vector orthogonal to `u`. -/
def IsSphericallyConvex (C : Set (sphere (0 : E) 1)) : Prop :=
  (∀ u ∈ C, ∀ w ∈ C, ∀ (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)),
    ∀ t ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle (u : E) (w : E)),
      sphericalGeodesic u w hne hant t ∈ C) ∧
  (∀ u ∈ C, -u ∈ C → ∀ v : sphere (0 : E) 1, ∀ (huv : ⟪(u : E), (v : E)⟫_ℝ = 0),
    ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, TauCeti.greatCircle u v huv t ∈ C)

/-- Definitional unfolding of `Metric.IsSphericallyConvex`. -/
theorem isSphericallyConvex_def (C : Set (sphere (0 : E) 1)) :
    IsSphericallyConvex C =
      ((∀ u ∈ C, ∀ w ∈ C, ∀ (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)),
        ∀ t ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle (u : E) (w : E)),
          sphericalGeodesic u w hne hant t ∈ C) ∧
      (∀ u ∈ C, -u ∈ C → ∀ v : sphere (0 : E) 1, ∀ (huv : ⟪(u : E), (v : E)⟫_ℝ = 0),
        ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, TauCeti.greatCircle u v huv t ∈ C)) := (rfl)

/-- Characterization of `Metric.IsSphericallyConvex`. -/
@[simp, grind =] theorem isSphericallyConvex_iff {C : Set (sphere (0 : E) 1)} :
    IsSphericallyConvex C ↔
      (∀ u ∈ C, ∀ w ∈ C, ∀ (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)),
        ∀ t ∈ Set.Icc (0 : ℝ) (InnerProductGeometry.angle (u : E) (w : E)),
          sphericalGeodesic u w hne hant t ∈ C) ∧
      (∀ u ∈ C, -u ∈ C → ∀ v : sphere (0 : E) 1, ∀ (huv : ⟪(u : E), (v : E)⟫_ℝ = 0),
        ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, TauCeti.greatCircle u v huv t ∈ C) := Iff.rfl

private lemma not_neg_mem_of_isSphericallyConvex {C : Set (sphere (0 : E) 1)}
    (hC : IsSphericallyConvex C) (hCuniv : C ≠ Set.univ) {u : sphere (0 : E) 1} (hu : u ∈ C) :
    -u ∉ C := by
  intro hneg
  obtain ⟨x, hx⟩ : ∃ x : sphere (0 : E) 1, x ∉ C := by
    by_contra hall; push Not at hall; exact hCuniv (Set.eq_univ_iff_forall.2 hall)
  have hxu : (x : E) ≠ (u : E) := fun h ↦ hx (Subtype.ext h ▸ hu)
  have hxnu : (x : E) ≠ -(u : E) := fun h ↦
    hx ((Subtype.ext (h.trans (coe_neg_sphere u).symm) : x = -u) ▸ hneg)
  set p : E := (x : E) - ⟪(u : E), (x : E)⟫_ℝ • (u : E)
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hxeq : (x : E) = ⟪(u : E), (x : E)⟫_ℝ • (u : E) := sub_eq_zero.1 h0
    have hnorm : |⟪(u : E), (x : E)⟫_ℝ| = 1 := by
      simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere u, norm_smul, Real.norm_eq_abs]
        using (congrArg norm hxeq).symm
    rcases abs_eq (zero_le_one' ℝ) |>.1 hnorm with h1 | h1
    · exact hxu (by rw [hxeq, h1, one_smul])
    · exact hxnu (by rw [hxeq, h1, neg_one_smul])
  have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp0
  let v : sphere (0 : E) 1 := ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hp0)⟩
  have huv : ⟪(u : E), (v : E)⟫_ℝ = 0 := by
    change ⟪(u : E), ‖p‖⁻¹ • ((x : E) - ⟪(u : E), (x : E)⟫_ℝ • (u : E))⟫_ℝ = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_one, sub_self, mul_zero]
  set θ := InnerProductGeometry.angle (u : E) (x : E)
  have hIoo := angle_mem_Ioo_of_ne_of_ne_neg (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere x)
    (fun h ↦ hxu h.symm) (fun h ↦ hxnu (by rw [h, neg_neg]))
  have hcos : ⟪(u : E), (x : E)⟫_ℝ = Real.cos θ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere x)
  have hcos' : ⟪(x : E), (u : E)⟫_ℝ = Real.cos θ := by rw [real_inner_comm, hcos]
  have hp_sq : ‖p‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_smul, norm_eq_of_mem_sphere u,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right, hcos, hcos']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hp_eq_sin : ‖p‖ = Real.sin θ := by
    nlinarith [hnp, Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2]
  have hgc_eq : TauCeti.greatCircle u v huv θ = x := Subtype.ext (by
    rw [TauCeti.coe_greatCircle_apply]
    change Real.cos θ • (u : E) + Real.sin θ • (‖p‖⁻¹ • p) = (x : E)
    rw [← hp_eq_sin, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul, ← hcos]; dsimp [p]; module)
  exact hx (hgc_eq ▸ hC.2 u hu hneg v huv θ ⟨hIoo.1.le, hIoo.2.le⟩)

/-- **Cone characterization of spherical convexity**: in any real inner product space `E`, a
nonempty proper subset `C` of the unit sphere (`C.Nonempty` and `C ≠ Set.univ`) is spherically
convex iff `Metric.radialCone C` is convex and pointed (`radialCone C ∩ -(radialCone C) = {0}`).
-/
theorem isSphericallyConvex_iff_convex_and_pointed {C : Set (sphere (0 : E) 1)}
    (hCne : C.Nonempty) (hCuniv : C ≠ Set.univ) :
    IsSphericallyConvex C ↔ Convex ℝ (radialCone C) ∧ (radialCone C ∩ -(radialCone C) = {0}) := by
  constructor
  · intro hC
    have hnoant : ∀ u ∈ C, -u ∉ C := fun _ hu ↦ not_neg_mem_of_isSphericallyConvex hC hCuniv hu
    have hpointed : radialCone C ∩ -(radialCone C) = {0} := by
      rw [Set.eq_singleton_iff_unique_mem]
      refine ⟨⟨zero_mem_radialCone hCne, by simpa using zero_mem_radialCone hCne⟩, fun y hy ↦ ?_⟩
      by_contra hy0
      obtain ⟨a, ha, u, hu, hy_eq⟩ := hy.1; obtain ⟨b, hb, w, hw, hny_eq⟩ := Set.mem_neg.1 hy.2
      have ha0 : a ≠ 0 := fun h ↦ hy0 (by rw [hy_eq, h, zero_smul])
      have hna : a = ‖y‖ := by
        rw [hy_eq, norm_smul, Real.norm_of_nonneg ha, norm_eq_of_mem_sphere u, mul_one]
      have hnb : b = ‖y‖ := by
        rw [← norm_neg y, hny_eq, norm_smul, Real.norm_of_nonneg hb, norm_eq_of_mem_sphere w,
          mul_one]
      have huw : (u : E) = -(w : E) := by
        apply smul_right_injective E ha0; dsimp only
        rw [← hy_eq, smul_neg, hna.trans hnb.symm, ← hny_eq, neg_neg]
      exact hnoant w hw ((Subtype.ext (huw.trans (coe_neg_sphere w).symm) : u = -w) ▸ hu)
    refine ⟨fun x hx y hy c₁ c₂ hc₁ hc₂ _ ↦ ?_, hpointed⟩
    have hadd : ∀ ⦃x y : E⦄, x ∈ radialCone C → y ∈ radialCone C → x + y ∈ radialCone C := by
      intro x y hx hy
      by_cases hx0 : x = 0; · simpa [hx0] using hy
      by_cases hy0 : y = 0; · simpa [hy0] using hx
      obtain ⟨a, ha, u, hu, rfl⟩ := hx; obtain ⟨b, hb, w, hw, rfl⟩ := hy
      have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h ↦ hx0 (by simp [← h]))
      have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h ↦ hy0 (by simp [← h]))
      by_cases huw : u = w
      · subst huw; exact ⟨a + b, add_nonneg ha hb, u, hu, (add_smul a b (u : E)).symm⟩
      · have hant : (u : E) ≠ -(w : E) := fun h ↦
          hnoant w hw ((Subtype.ext (h.trans (coe_neg_sphere w).symm) : u = -w) ▸ hu)
        set θ := InnerProductGeometry.angle (u : E) (w : E)
        have hIoo := angle_mem_Ioo_of_ne_of_ne_neg (norm_eq_of_mem_sphere u)
          (norm_eq_of_mem_sphere w) (Subtype.coe_ne_coe.2 huw) hant
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
        let f : ℝ → ℝ := fun t ↦ b * Real.sin (θ - t) - a * Real.sin t
        have hf0 : 0 < f 0 := by
          simp only [f, sub_zero, Real.sin_zero, mul_zero]; exact mul_pos hb_pos hsin_pos
        have hfθ : f θ < 0 := by
          simp only [f, sub_self, Real.sin_zero, mul_zero, zero_sub, neg_lt_zero]
          exact mul_pos ha_pos hsin_pos
        obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hIoo.1.le
          (by fun_prop : Continuous f).continuousOn ⟨hfθ.le, hf0.le⟩
        have ht₀_lt : t₀ < θ := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by linarith [hfθ, h ▸ ht₀_eq]
        have hsub_pos : 0 < Real.sin (θ - t₀) :=
          Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht₀_lt) (by linarith [hIoo.2, ht₀_mem.1])
        have hbalance : b * Real.sin (θ - t₀) = a * Real.sin t₀ := sub_eq_zero.1 ht₀_eq
        set lam : ℝ := a * Real.sin θ / Real.sin (θ - t₀)
        have hcomb : lam • (sphericalGeodesic u w huw hant t₀ : E) =
            a • (u : E) + b • (w : E) := by
          rw [coe_sphericalGeodesic_apply, sphericalGeodesicVec_def, smul_smul, smul_add,
            smul_smul, smul_smul,
            show lam * (Real.sin θ)⁻¹ * Real.sin (θ - t₀) = a by
              dsimp [lam]; field_simp [hsin_pos.ne', hsub_pos.ne'],
            show lam * (Real.sin θ)⁻¹ * Real.sin t₀ = b by
              dsimp [lam]; field_simp [hsin_pos.ne', hsub_pos.ne']; linarith [hbalance]]
        exact ⟨lam, (div_pos (mul_pos ha_pos hsin_pos) hsub_pos).le,
          sphericalGeodesic u w huw hant t₀, hC.1 u hu w hw huw hant t₀ ht₀_mem, hcomb.symm⟩
    exact hadd (smul_mem_radialCone hx hc₁) (smul_mem_radialCone hy hc₂)
  · rintro ⟨hconv, hpointed⟩
    have hnoant : ∀ u ∈ C, -u ∉ C := fun u hu hnu ↦ by
      have hinter : (u : E) ∈ radialCone C ∩ -(radialCone C) :=
        ⟨coe_mem_radialCone hu, Set.mem_neg.2 (by
          simpa only [coe_neg_sphere] using coe_mem_radialCone hnu)⟩
      rw [hpointed, Set.mem_singleton_iff] at hinter
      have h1 : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
      rw [hinter, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨fun u hu w hw hne hant t ht ↦ ?_, fun u hu hnu ↦ absurd hnu (hnoant u hu)⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simpa using hu
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt; · simpa using hw
    set θ := InnerProductGeometry.angle (u : E) (w : E)
    have hIoo := angle_mem_Ioo_of_ne_of_ne_neg (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere w) (Subtype.coe_ne_coe.2 hne) hant
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
    have hsin1 : 0 < Real.sin (θ - t) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht_lt) (by linarith [hIoo.2])
    have hsin2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (ht_lt.trans hIoo.2)
    set α : ℝ := Real.sin (θ - t) / Real.sin θ; set β : ℝ := Real.sin t / Real.sin θ
    have hsum_pos : 0 < α + β := add_pos (div_pos hsin1 hsin_pos) (div_pos hsin2 hsin_pos)
    have hunit : (α / (α + β)) • (u : E) + (β / (α + β)) • (w : E) ∈ radialCone C :=
      hconv (coe_mem_radialCone hu) (coe_mem_radialCone hw)
        (div_pos (div_pos hsin1 hsin_pos) hsum_pos).le
        (div_pos (div_pos hsin2 hsin_pos) hsum_pos).le (by field_simp [hsum_pos.ne'])
    have hgeo : (sphericalGeodesic u w hne hant t : E) ∈ radialCone C := by
      have hsmul := smul_mem_radialCone hunit hsum_pos.le
      rwa [show (α + β) • ((α / (α + β)) • (u : E) + (β / (α + β)) • (w : E)) =
          (sphericalGeodesic u w hne hant t : E) by
        rw [coe_sphericalGeodesic_apply, sphericalGeodesicVec_def, smul_add, smul_smul, smul_smul,
          smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
          mul_div_cancel₀ _ hsum_pos.ne']; simp only [α, β, div_eq_inv_mul, θ]] at hsmul
    obtain ⟨z, hz, s, hs, hzeq⟩ := hgeo
    have hz1 : z = 1 := by
      have hnorm := congrArg norm hzeq
      rw [norm_eq_of_mem_sphere (sphericalGeodesic u w hne hant t), norm_smul,
        Real.norm_of_nonneg hz, norm_eq_of_mem_sphere s, mul_one] at hnorm; exact hnorm.symm
    have heq_s : sphericalGeodesic u w hne hant t = s := Subtype.ext (by rw [hzeq, hz1, one_smul])
    rwa [heq_s]

/-- Proper cone attached to a closed, nonempty subset `C` of the unit sphere whose radial cone
`Metric.radialCone C` is convex. -/
def radialProperCone (C : Set (sphere (0 : E) 1)) (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hCconv : Convex ℝ (radialCone C)) : ProperCone ℝ E where
  carrier := radialCone C
  zero_mem' := zero_mem_radialCone hCne
  smul_mem' c _ hx := smul_mem_radialCone hx c.2
  add_mem' {x y} hx hy := by
    have h2 := smul_mem_radialCone (hCconv hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [show (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y by module] at h2
  isClosed' := isClosed_radialCone_of_isClosed hCclosed hCne

/-- Underlying set coercion of `Metric.radialProperCone`. -/
@[simp, grind =] theorem coe_radialProperCone (C : Set (sphere (0 : E) 1))
    (hCclosed : IsClosed C) (hCne : C.Nonempty) (hCconv : Convex ℝ (radialCone C)) :
    (radialProperCone C hCclosed hCne hCconv : Set E) = radialCone C := (rfl)

/-- A closed hemisphere `Metric.closedHemisphere a` with `a ≠ 0` is not spherically convex
whenever there exists a nonzero vector orthogonal to `a`. -/
theorem not_isSphericallyConvex_closedHemisphere {a : E} (ha : a ≠ 0)
    (horth : ∃ v : E, v ≠ 0 ∧ ⟪v, a⟫_ℝ = 0) : ¬ IsSphericallyConvex (closedHemisphere a) := by
  intro hconv
  obtain ⟨v, hv0, hva⟩ := horth
  let u : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hv0)⟩
  have hu_mem : u ∈ closedHemisphere a := by
    rw [mem_closedHemisphere]; change 0 ≤ ⟪‖v‖⁻¹ • v, a⟫_ℝ; rw [real_inner_smul_left, hva, mul_zero]
  have hnu_mem : -u ∈ closedHemisphere a := by
    rw [mem_closedHemisphere, coe_neg_sphere, inner_neg_left]
    change 0 ≤ -⟪‖v‖⁻¹ • v, a⟫_ℝ; rw [real_inner_smul_left, hva, mul_zero, neg_zero]
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  let e : sphere (0 : E) 1 := ⟨(-‖a‖⁻¹) • a, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.2 hna.le),
      inv_mul_cancel₀ hna.ne'])⟩
  have he_not : e ∉ closedHemisphere a := by
    rw [mem_closedHemisphere]; change ¬ 0 ≤ ⟪(-‖a‖⁻¹) • a, a⟫_ℝ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, neg_mul, ← mul_assoc,
      inv_mul_cancel₀ hna.ne', one_mul]; linarith
  have hpointed := (isSphericallyConvex_iff_convex_and_pointed ⟨u, hu_mem⟩
    (fun h ↦ he_not (h ▸ Set.mem_univ e))).1 hconv |>.2
  have hinter : (u : E) ∈ radialCone (closedHemisphere a) ∩ -(radialCone (closedHemisphere a)) :=
    ⟨coe_mem_radialCone hu_mem, Set.mem_neg.2 (by
      simpa only [coe_neg_sphere] using coe_mem_radialCone hnu_mem)⟩
  rw [hpointed, Set.mem_singleton_iff] at hinter
  have h1 : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  rw [hinter, norm_zero] at h1; exact zero_ne_one h1

/-- In any real inner product space of dimension at least `2`, `Metric.closedHemisphere a`
around any nonzero vector `a ≠ 0` is not spherically convex. -/
theorem not_isSphericallyConvex_closedHemisphere_of_two_le_finrank {a : E} (ha : a ≠ 0)
    (hdim : 2 ≤ Module.finrank ℝ E) : ¬ IsSphericallyConvex (closedHemisphere a) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
  have hspan : Module.finrank ℝ (ℝ ∙ a) = 1 := finrank_span_singleton ha
  have horth_pos : 0 < Module.finrank ℝ (ℝ ∙ a)ᗮ := by omega
  have horth_nontriv : (ℝ ∙ a)ᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at horth_pos; exact Nat.lt_irrefl 0 horth_pos
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_nontriv
  exact not_isSphericallyConvex_closedHemisphere ha
    ⟨v, hv0, Submodule.mem_orthogonal_singleton_iff_inner_left.1 hv_mem⟩

end SphericalConvexity

/-! ### Spherical Projections onto Spherically Convex Sets and Closed Hemispheres -/

section SphericalProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical metric projection of `z : sphere (0 : E) r` onto `C : Set (sphere (0 : E) r)`. -/
def sphericalProj (r : ℝ) (C : Set (sphere (0 : E) r)) (z : sphere (0 : E) r) :
    Set (sphere (0 : E) r) :=
  {t ∈ C | ∀ w ∈ C, sphericalDist r t z ≤ sphericalDist r w z}

/-- Definitional unfolding of `Metric.sphericalProj`. -/
theorem sphericalProj_def (r : ℝ) (C : Set (sphere (0 : E) r)) (z : sphere (0 : E) r) :
    sphericalProj r C z = {t ∈ C | ∀ w ∈ C, sphericalDist r t z ≤ sphericalDist r w z} := (rfl)

/-- Membership in `Metric.sphericalProj r C z`. -/
@[simp, grind =] theorem mem_sphericalProj_iff {r : ℝ} {C : Set (sphere (0 : E) r)}
    {z t : sphere (0 : E) r} :
    t ∈ sphericalProj r C z ↔ t ∈ C ∧ ∀ w ∈ C, sphericalDist r t z ≤ sphericalDist r w z := Iff.rfl

/-- Every point of `Metric.sphericalProj r C z` belongs to `C`. -/
theorem sphericalProj_subset (r : ℝ) (C : Set (sphere (0 : E) r)) (z : sphere (0 : E) r) :
    sphericalProj r C z ⊆ C := fun _ ht ↦ ht.1

private lemma norm_sub_sq_eq_two_mul_sq_sub_inner {r : ℝ} {w z : sphere (0 : E) r} :
    ‖(w : E) - (z : E)‖ ^ 2 = 2 * (r ^ 2 - ⟪(w : E), (z : E)⟫_ℝ) := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 w.2, mem_sphere_zero_iff_norm.1 z.2]; ring

private lemma inner_div_sq_mem_Icc {r : ℝ} (hr : 0 < r) (w z : sphere (0 : E) r) :
    ⟪(w : E), (z : E)⟫_ℝ / r ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos (sq_pos_of_pos hr), div_le_one (sq_pos_of_pos hr)]
  simpa [mem_sphere_zero_iff_norm.1 w.2, mem_sphere_zero_iff_norm.1 z.2, sq] using
    abs_real_inner_le_norm (w : E) (z : E)

/-- Equivalence between intrinsic spherical projection and inner-product maximization on
`sphere (0 : E) r` (`0 < r`). -/
theorem mem_sphericalProj_iff_inner_le {r : ℝ} (hr : 0 < r)
    {C : Set (sphere (0 : E) r)} {z t : sphere (0 : E) r} :
    t ∈ sphericalProj r C z ↔ t ∈ C ∧ ∀ w ∈ C, ⟪(w : E), (z : E)⟫_ℝ ≤ ⟪(t : E), (z : E)⟫_ℝ := by
  rw [mem_sphericalProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  have hsd (u : sphere (0 : E) r) :
      sphericalDist r u z = r * Real.arccos (⟪(u : E), (z : E)⟫_ℝ / r ^ 2) := by
    rw [sphericalDist_eq_radius_mul_arccos hr, real_inner_smul_left, real_inner_smul_right]
    congr 2; field_simp [hr.ne']
  rw [hsd t, hsd w, mul_le_mul_iff_right₀ hr,
    Real.strictAntiOn_arccos.le_iff_ge (inner_div_sq_mem_Icc hr t z)
      (inner_div_sq_mem_Icc hr w z),
    div_le_div_iff_of_pos_right (sq_pos_of_pos hr)]

/-- Equivalence between intrinsic spherical projection and squared chordal distance minimization
on `sphere (0 : E) r` (`0 < r`). -/
theorem mem_sphericalProj_iff_norm_sub_sq_le {r : ℝ} (hr : 0 < r)
    {C : Set (sphere (0 : E) r)} {z t : sphere (0 : E) r} :
    t ∈ sphericalProj r C z ↔
      t ∈ C ∧ ∀ w ∈ C, ‖(t : E) - (z : E)‖ ^ 2 ≤ ‖(w : E) - (z : E)‖ ^ 2 := by
  rw [mem_sphericalProj_iff_inner_le hr]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [norm_sub_sq_eq_two_mul_sq_sub_inner, norm_sub_sq_eq_two_mul_sq_sub_inner]
  constructor <;> intro h <;> linarith

/-- Bridge between `Metric.sphericalProj 1` onto `{x : sphere (0 : E) 1 | (x : E) ∈ Q}` and
`ProperCone.sphereProj`. -/
theorem mem_sphericalProj_unit_cone_iff_mem_sphereProj (Q : ProperCone ℝ E)
    (z t : sphere (0 : E) 1) :
    t ∈ sphericalProj 1 {x : sphere (0 : E) 1 | (x : E) ∈ Q} z ↔
      (t : E) ∈ Q.sphereProj (z : E) := by
  rw [mem_sphericalProj_iff_norm_sub_sq_le one_pos, ProperCone.mem_sphereProj_iff]
  simp only [Set.mem_ofPred_eq, ProperCone.mem_unitSection_iff, norm_eq_of_mem_sphere t, and_true]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hsq := h ⟨w, mem_sphere_zero_iff_norm.2 hw.2⟩ hw.1
    rw [norm_sub_rev (z : E) (t : E), norm_sub_rev (z : E) w]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  · have hle := h (w : E) ⟨hw, norm_eq_of_mem_sphere w⟩
    rw [norm_sub_rev (t : E) (z : E), norm_sub_rev (w : E) (z : E)]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- General-radius Ferreira–Iusem–Németh spherical projection onto a proper cone section: if
`Q : ProperCone ℝ E` in a real Hilbert space, `0 < r`, `z : sphere (0 : E) r`, and
`Q.proj (z : E) ≠ 0`, then `Metric.sphericalProj r {x | (x : E) ∈ Q} z` is the singleton
`{(r / ‖Q.proj (z : E)‖) • Q.proj (z : E)}`. -/
theorem sphericalProj_radius_eq_singleton_of_properCone [CompleteSpace E]
    (Q : ProperCone ℝ E) {r : ℝ} (hr : 0 < r) (z : sphere (0 : E) r)
    (hz : Q.proj (z : E) ≠ 0) :
    sphericalProj r {x : sphere (0 : E) r | (x : E) ∈ Q} z =
      {⟨(r / ‖Q.proj (z : E)‖) • Q.proj (z : E), mem_sphere_zero_iff_norm.2 (by
        have hnp : 0 < ‖Q.proj (z : E)‖ := norm_pos_iff.2 hz
        rw [norm_smul, Real.norm_of_nonneg (div_pos hr hnp).le, div_mul_cancel₀ _ hnp.ne'])⟩} := by
  set u := Q.proj (z : E)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hz
  let c : sphere (0 : E) r := ⟨(r / ‖u‖) • u, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr hnu).le, div_mul_cancel₀ _ hnu.ne'])⟩
  have hc_mem : (c : E) ∈ Q := Q.smul_mem (Q.proj_mem (z : E)) (div_pos hr hnu).le
  have hzu : ⟪u, (z : E)⟫_ℝ = ‖u‖ ^ 2 := by
    have h1 : ⟪(z : E), u⟫_ℝ = ⟪u, u⟫_ℝ :=
      sub_eq_zero.1 (by simpa [inner_sub_left] using Q.inner_sub_proj_self (z : E))
    rw [real_inner_comm, h1, real_inner_self_eq_norm_sq]
  have hc_inner : ⟪(c : E), (z : E)⟫_ℝ = r * ‖u‖ := by
    change ⟪(r / ‖u‖) • u, (z : E)⟫_ℝ = r * ‖u‖
    rw [real_inner_smul_left, hzu]; field_simp [hnu.ne']
  have hbound : ∀ w : sphere (0 : E) r, (w : E) ∈ Q →
      ⟪(w : E), (z : E)⟫_ℝ ≤ ⟪(w : E), u⟫_ℝ ∧ ⟪(w : E), u⟫_ℝ ≤ r * ‖u‖ := fun w hw ↦ by
    have hpol : ⟪(w : E), (z : E) - u⟫_ℝ ≤ 0 :=
      (ProperCone.mem_polar_iff.1 (Q.sub_proj_mem_polar (z : E))) (w : E) hw
    rw [inner_sub_right] at hpol
    exact ⟨by linarith,
      by simpa [mem_sphere_zero_iff_norm.1 w.2] using real_inner_le_norm (w : E) u⟩
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨(mem_sphericalProj_iff_inner_le hr).2 ⟨hc_mem, fun w hw ↦ ?_⟩, fun t ht ↦ ?_⟩
  · exact (hbound w hw).1.trans ((hbound w hw).2.trans hc_inner.symm.le)
  · obtain ⟨ht_mem, hmax⟩ := (mem_sphericalProj_iff_inner_le hr).1 ht
    have htu : ⟪(t : E), u⟫_ℝ = r * ‖u‖ :=
      le_antisymm (hbound t ht_mem).2 ((hc_inner ▸ hmax c hc_mem).trans (hbound t ht_mem).1)
    have htc : ⟪(t : E), (c : E)⟫_ℝ = r ^ 2 := by
      change ⟪(t : E), (r / ‖u‖) • u⟫_ℝ = r ^ 2
      rw [real_inner_smul_right, htu]; field_simp [hnu.ne']
    have hsq : ‖(t : E) - (c : E)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_eq_two_mul_sq_sub_inner, htc, sub_self, mul_zero]
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)))

/-- **Ferreira–Iusem–Németh spherical projection formula**: in a real Hilbert space, for
`Q : ProperCone ℝ E` and `z : sphere (0 : E) 1` with `Q.proj (z : E) ≠ 0`, setting
`uHat = ‖Q.proj (z : E)‖⁻¹ • Q.proj (z : E)` on `sphere (0 : E) 1`, we have
`Metric.sphericalProj 1 {x | (x : E) ∈ Q} z = {uHat}`, `(uHat : E) ≠ -(z : E)`,
`uHat = Metric.sphericalExp z (Metric.sphericalLogVec (z : E) (uHat : E)) ...`, and when
`uHat ≠ z` the explicit cotangent–cosecant formula for
`Metric.sphericalLogVec (z : E) (uHat : E)`. -/
theorem sphericalProj_eq_singleton_of_properCone [CompleteSpace E]
    (Q : ProperCone ℝ E) (z : sphere (0 : E) 1) (hz : Q.proj (z : E) ≠ 0) :
    let uHat : sphere (0 : E) 1 :=
      ⟨‖Q.proj (z : E)‖⁻¹ • Q.proj (z : E), mem_sphere_zero_iff_norm.2 (by
        have hnp : 0 < ‖Q.proj (z : E)‖ := norm_pos_iff.2 hz
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnp.le), inv_mul_cancel₀ hnp.ne'])⟩
    sphericalProj 1 {x : sphere (0 : E) 1 | (x : E) ∈ Q} z = {uHat} ∧
      (uHat : E) ≠ -(z : E) ∧
      uHat = sphericalExp z (sphericalLogVec (z : E) (uHat : E))
        (inner_sphericalLogVec_left (norm_eq_of_mem_sphere z) (uHat : E)) ∧
      (uHat ≠ z →
        sphericalLogVec (z : E) (uHat : E) =
          sphericalDist 1 z uHat •
            (-(Real.cot (sphericalDist 1 z uHat)) • (z : E) +
              (Real.sin (sphericalDist 1 z uHat))⁻¹ • (uHat : E)) ∧
        (uHat : E) = sphericalExpVec (z : E)
          (sphericalDist 1 z uHat •
            (-(Real.cot (sphericalDist 1 z uHat)) • (z : E) +
              (Real.sin (sphericalDist 1 z uHat))⁻¹ • (uHat : E)))) := by
  intro uHat
  have hnp : 0 < ‖Q.proj (z : E)‖ := norm_pos_iff.2 hz
  have hproj_eq : sphericalProj 1 {x : sphere (0 : E) 1 | (x : E) ∈ Q} z = {uHat} := by
    have hnotpol : (z : E) ∉ Q.polar := fun hpol ↦ hz (ProperCone.proj_eq_zero_iff.2 hpol)
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨(mem_sphericalProj_unit_cone_iff_mem_sphereProj Q z uHat).2 ?_, fun t ht ↦ ?_⟩
    · rw [ProperCone.sphereProj_of_notMem_polar hnotpol, Set.mem_singleton_iff]
    · have ht_sp := (mem_sphericalProj_unit_cone_iff_mem_sphereProj Q z t).1 ht
      rw [ProperCone.sphereProj_of_notMem_polar hnotpol, Set.mem_singleton_iff] at ht_sp
      exact Subtype.ext ht_sp
  have hinner_pos : 0 < ⟪(z : E), (uHat : E)⟫_ℝ := by
    have h1 : ⟪(z : E), Q.proj (z : E)⟫_ℝ = ⟪Q.proj (z : E), Q.proj (z : E)⟫_ℝ :=
      sub_eq_zero.1 (by simpa [inner_sub_left] using Q.inner_sub_proj_self (z : E))
    change 0 < ⟪(z : E), ‖Q.proj (z : E)‖⁻¹ • Q.proj (z : E)⟫_ℝ
    rw [real_inner_smul_right, h1, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnp.ne', one_mul]; exact hnp
  have hant : (uHat : E) ≠ -(z : E) := fun h ↦ by
    have hneg1 : ⟪(z : E), (uHat : E)⟫_ℝ = -1 := by
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
    linarith
  have hexp : uHat = sphericalExp z (sphericalLogVec (z : E) (uHat : E))
      (inner_sphericalLogVec_left (norm_eq_of_mem_sphere z) (uHat : E)) :=
    (sphericalExp_sphericalLogVec hant).symm
  refine ⟨hproj_eq, hant, hexp, fun hne ↦ ?_⟩
  have hlog := sphericalLogVec_eq_angle_smul_cot_csc (norm_eq_of_mem_sphere z)
    (norm_eq_of_mem_sphere uHat) (Subtype.coe_ne_coe.2 hne) hant
  rw [← sphericalDist_one z uHat] at hlog
  have hexp_vec := congrArg Subtype.val hexp
  rw [coe_sphericalExp_apply, hlog] at hexp_vec
  exact ⟨hlog, hexp_vec⟩

/-- Ambient vector formula for spherical projection onto `{x | ⟪x, ℓ⟫_ℝ ≤ 0}`. -/
noncomputable def hemisphereProjVec (ℓ p : E) : E :=
  if ⟪p, ℓ⟫_ℝ ≤ 0 then p else (‖p‖ / ‖p - ⟪p, ℓ⟫_ℝ • ℓ‖) • (p - ⟪p, ℓ⟫_ℝ • ℓ)

/-- Definitional unfolding of `Metric.hemisphereProjVec`. -/
theorem hemisphereProjVec_def (ℓ p : E) :
    hemisphereProjVec ℓ p =
      if ⟪p, ℓ⟫_ℝ ≤ 0 then p else (‖p‖ / ‖p - ⟪p, ℓ⟫_ℝ • ℓ‖) • (p - ⟪p, ℓ⟫_ℝ • ℓ) := (rfl)

/-- `Metric.hemisphereProjVec` preserves the norm of `p` whenever `⟪p, ℓ⟫_ℝ ≤ 0` or
`p - ⟪p, ℓ⟫_ℝ • ℓ ≠ 0`. -/
theorem norm_hemisphereProjVec {ℓ p : E} (hp : ⟪p, ℓ⟫_ℝ ≤ 0 ∨ p - ⟪p, ℓ⟫_ℝ • ℓ ≠ 0) :
    ‖hemisphereProjVec ℓ p‖ = ‖p‖ := by
  rw [hemisphereProjVec_def]
  split_ifs with hle
  · rfl
  · have hnpL : 0 < ‖p - ⟪p, ℓ⟫_ℝ • ℓ‖ := norm_pos_iff.2 (hp.resolve_left hle)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg p) hnpL.le),
      div_mul_cancel₀ _ hnpL.ne']

/-- For any unit vector `ℓ`, `Metric.hemisphereProjVec ℓ p` lies in `{v | ⟪v, ℓ⟫_ℝ ≤ 0}`. -/
theorem inner_hemisphereProjVec_le_zero {ℓ : E} (hℓ : ‖ℓ‖ = 1) (p : E) :
    ⟪hemisphereProjVec ℓ p, ℓ⟫_ℝ ≤ 0 := by
  rw [hemisphereProjVec_def]
  split_ifs with hle
  · exact hle
  · have horth : ⟪p - ⟪p, ℓ⟫_ℝ • ℓ, ℓ⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hℓ, one_pow, mul_one,
        sub_self]
    rw [real_inner_smul_left, horth, mul_zero]

/-- Exact Euclidean distance from `p : E` to `{v : E | ⟪v, ℓ⟫_ℝ ≤ 0}` for unit `ℓ`. -/
theorem infDist_closedHalfspace_eq {ℓ : E} (hℓ : ‖ℓ‖ = 1) (p : E) :
    Metric.infDist p {v : E | ⟪v, ℓ⟫_ℝ ≤ 0} = max ⟪p, ℓ⟫_ℝ 0 := by
  let H : Set E := {v : E | ⟪v, ℓ⟫_ℝ ≤ 0}
  by_cases hle : ⟪p, ℓ⟫_ℝ ≤ 0
  · rw [Metric.infDist_zero_of_mem hle, max_eq_right hle]
  · have hpos : 0 < ⟪p, ℓ⟫_ℝ := lt_of_not_ge hle
    rw [max_eq_left hpos.le]
    refine le_antisymm ?_ ((Metric.le_infDist ⟨0, by simp⟩).2 fun v hv ↦ ?_)
    · have hqH : p - ⟪p, ℓ⟫_ℝ • ℓ ∈ H := by
        change ⟪p - ⟪p, ℓ⟫_ℝ • ℓ, ℓ⟫_ℝ ≤ 0
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hℓ, one_pow, mul_one,
          sub_self]
      have hdist : dist p (p - ⟪p, ℓ⟫_ℝ • ℓ) = ⟪p, ℓ⟫_ℝ := by
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, hℓ, mul_one, Real.norm_of_nonneg hpos.le]
      exact hdist ▸ Metric.infDist_le_dist_of_mem hqH
    · have hv_le : ⟪v, ℓ⟫_ℝ ≤ 0 := hv
      have h1 : ⟪p, ℓ⟫_ℝ ≤ ⟪p - v, ℓ⟫_ℝ := by rw [inner_sub_left]; linarith
      exact h1.trans (by simpa [dist_eq_norm, hℓ] using real_inner_le_norm (p - v) ℓ)

private lemma inner_sub_inner_smul_orth {ℓ : E} (hℓ : ‖ℓ‖ = 1) (x : E) :
    ⟪x - ⟪x, ℓ⟫_ℝ • ℓ, ℓ⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hℓ, one_pow, mul_one,
    sub_self]

private lemma norm_sq_eq_proj_sq_add_inner_sq {ℓ : E} (hℓ : ‖ℓ‖ = 1) (x : E) :
    ‖x‖ ^ 2 = ‖x - ⟪x, ℓ⟫_ℝ • ℓ‖ ^ 2 + ⟪x, ℓ⟫_ℝ ^ 2 := by
  have hx : x = (x - ⟪x, ℓ⟫_ℝ • ℓ) + ⟪x, ℓ⟫_ℝ • ℓ := by abel
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, real_inner_smul_right, inner_sub_inner_smul_orth hℓ x, mul_zero,
    norm_smul, hℓ, mul_one, Real.norm_eq_abs, sq_abs]; ring

private lemma inner_eq_proj_inner_add {ℓ : E} (hℓ : ‖ℓ‖ = 1) (x y : E) :
    ⟪x, y⟫_ℝ = ⟪x - ⟪x, ℓ⟫_ℝ • ℓ, y - ⟪y, ℓ⟫_ℝ • ℓ⟫_ℝ + ⟪x, ℓ⟫_ℝ * ⟪y, ℓ⟫_ℝ := by
  have hx : x = (x - ⟪x, ℓ⟫_ℝ • ℓ) + ⟪x, ℓ⟫_ℝ • ℓ := by abel
  have hy : y = (y - ⟪y, ℓ⟫_ℝ • ℓ) + ⟪y, ℓ⟫_ℝ • ℓ := by abel
  conv_lhs => rw [hx, hy]
  have h1 : ⟪ℓ, y - ⟪y, ℓ⟫_ℝ • ℓ⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_sub_inner_smul_orth hℓ y
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    inner_sub_inner_smul_orth hℓ x, real_inner_smul_left, h1, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hℓ, one_pow]; ring

/-- **Spherical projection onto a closed half-space / hemisphere**: for a unit normal `‖ℓ‖ = 1`,
positive radius `0 < r`, and `p : sphere (0 : E) r` with `(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ ≠ 0`,
letting `c` have vector `Metric.hemisphereProjVec ℓ (p : E)` and
`H = {x : sphere (0 : E) r | ⟪(x : E), ℓ⟫_ℝ ≤ 0}`:
1. `Metric.sphericalProj r H p = {c}`;
2. `⟪(p : E), (c : E)⟫_ℝ = r * ‖if ⟪(p : E), ℓ⟫_ℝ ≤ 0 then (p : E) else`
   `(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖` and `0 < ⟪(p : E), (c : E)⟫_ℝ`;
3. `Metric.infDist (p : E) {v : E | ⟪v, ℓ⟫_ℝ ≤ 0} = max ⟪(p : E), ℓ⟫_ℝ 0` and
   `max ⟪(p : E), ℓ⟫_ℝ 0 = r * Real.sin (InnerProductGeometry.angle (p : E) (c : E))`;
4. `0 < Metric.sphericalDist r p c ↔ 0 < ⟪(p : E), ℓ⟫_ℝ`. -/
theorem sphericalProj_closedHalfspace_eq_singleton {ℓ : E} (hℓ : ‖ℓ‖ = 1)
    {r : ℝ} (hr : 0 < r) (p : sphere (0 : E) r) (hpL : (p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ ≠ 0) :
    let c : sphere (0 : E) r :=
      ⟨hemisphereProjVec ℓ (p : E), mem_sphere_zero_iff_norm.2
        ((norm_hemisphereProjVec (Or.inr hpL)).trans (mem_sphere_zero_iff_norm.1 p.2))⟩
    sphericalProj r {x : sphere (0 : E) r | ⟪(x : E), ℓ⟫_ℝ ≤ 0} p = {c} ∧
      (⟪(p : E), (c : E)⟫_ℝ =
        r * ‖if ⟪(p : E), ℓ⟫_ℝ ≤ 0 then (p : E) else (p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ ∧
        0 < ⟪(p : E), (c : E)⟫_ℝ) ∧
      (Metric.infDist (p : E) {v : E | ⟪v, ℓ⟫_ℝ ≤ 0} = max ⟪(p : E), ℓ⟫_ℝ 0 ∧
        max ⟪(p : E), ℓ⟫_ℝ 0 = r * Real.sin (InnerProductGeometry.angle (p : E) (c : E))) ∧
      (0 < sphericalDist r p c ↔ 0 < ⟪(p : E), ℓ⟫_ℝ) := by
  intro c
  let H : Set (sphere (0 : E) r) := {x : sphere (0 : E) r | ⟪(x : E), ℓ⟫_ℝ ≤ 0}
  have hc_mem : c ∈ H := inner_hemisphereProjVec_le_zero hℓ (p : E)
  have hp_norm : ‖(p : E)‖ = r := mem_sphere_zero_iff_norm.1 p.2
  have hc_norm : ‖(c : E)‖ = r := mem_sphere_zero_iff_norm.1 c.2
  have hinfDist := infDist_closedHalfspace_eq hℓ (p : E)
  by_cases hle : ⟪(p : E), ℓ⟫_ℝ ≤ 0
  · have hcp : c = p := Subtype.ext (by
      change hemisphereProjVec ℓ (p : E) = (p : E); rw [hemisphereProjVec_def, ite_eq_left hle])
    have hproj_eq : sphericalProj r H p = {c} := by
      rw [Set.eq_singleton_iff_unique_mem]
      refine ⟨(mem_sphericalProj_iff_inner_le hr).2 ⟨hc_mem, fun w _ ↦ ?_⟩, fun t ht ↦ ?_⟩
      · rw [hcp]
        simpa [hp_norm, real_inner_self_eq_norm_sq, sq] using real_inner_le_norm (w : E) (p : E)
      · have hle_tp : r ^ 2 ≤ ⟪(t : E), (p : E)⟫_ℝ := by
          simpa [hcp, real_inner_self_eq_norm_sq, hp_norm] using
            ((mem_sphericalProj_iff_inner_le hr).1 ht).2 c hc_mem
        have hsq : ‖(t : E) - (p : E)‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_eq_two_mul_sq_sub_inner]; linarith
        exact (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1
          (by nlinarith [sq_nonneg ‖(t : E) - (p : E)‖])))).trans hcp.symm
    have hinner_eq : ⟪(p : E), (c : E)⟫_ℝ =
        r * ‖if ⟪(p : E), ℓ⟫_ℝ ≤ 0 then (p : E) else (p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := by
      rw [hcp, ite_eq_left hle, hp_norm, real_inner_self_eq_norm_sq, hp_norm, sq]
    have hsin_eq : max ⟪(p : E), ℓ⟫_ℝ 0 =
        r * Real.sin (InnerProductGeometry.angle (p : E) (c : E)) := by
      have hp0 : (p : E) ≠ 0 := fun h0 ↦ hr.ne (by simpa [h0] using hp_norm)
      rw [hcp, max_eq_right hle, InnerProductGeometry.angle_self hp0, Real.sin_zero, mul_zero]
    refine ⟨hproj_eq, ⟨hinner_eq, by rw [hinner_eq, ite_eq_left hle, hp_norm]; exact mul_pos hr hr⟩,
      ⟨hinfDist, hsin_eq⟩, ?_⟩
    rw [hcp, sphericalDist_self hr.le]
    exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (not_lt.2 hle h)⟩
  · have hpos : 0 < ⟪(p : E), ℓ⟫_ℝ := lt_of_not_ge hle
    have hnpL : 0 < ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := norm_pos_iff.2 hpL
    have hc_vec : (c : E) = (r / ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖) •
        ((p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ) := by
      change hemisphereProjVec ℓ (p : E) = _; rw [hemisphereProjVec_def, ite_eq_right hle, hp_norm]
    have hpc_eq : ⟪(p : E), (c : E)⟫_ℝ = r * ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := by
      rw [hc_vec, real_inner_smul_right,
        inner_eq_proj_inner_add hℓ (p : E) ((p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ),
        inner_sub_inner_smul_orth hℓ (p : E), mul_zero, add_zero, zero_smul, sub_zero,
        real_inner_self_eq_norm_sq]; field_simp [hnpL.ne']
    have hprojL_bound : ∀ x : sphere (0 : E) r,
        ⟪(x : E) - ⟪(x : E), ℓ⟫_ℝ • ℓ, (p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ⟫_ℝ ≤
          r * ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := fun x ↦ by
      have hx_norm : ‖(x : E)‖ = r := mem_sphere_zero_iff_norm.1 x.2
      have hx_sq : ‖(x : E) - ⟪(x : E), ℓ⟫_ℝ • ℓ‖ ^ 2 ≤ r ^ 2 := by
        have hpyth := norm_sq_eq_proj_sq_add_inner_sq hℓ (x : E)
        rw [hx_norm] at hpyth; linarith [sq_nonneg ⟪(x : E), ℓ⟫_ℝ]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hr.le).1 hx_sq) hnpL.le)
    have hproj_eq : sphericalProj r H p = {c} := by
      rw [Set.eq_singleton_iff_unique_mem]
      refine ⟨(mem_sphericalProj_iff_inner_le hr).2 ⟨hc_mem, fun w hw ↦ ?_⟩, fun t ht ↦ ?_⟩
      · have hprod : ⟪(w : E), ℓ⟫_ℝ * ⟪(p : E), ℓ⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hw hpos.le
        have hdec := inner_eq_proj_inner_add hℓ (w : E) (p : E)
        have hcp_eq : ⟪(c : E), (p : E)⟫_ℝ = r * ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := by
          rw [real_inner_comm, hpc_eq]
        linarith [hprojL_bound w]
      · obtain ⟨ht_mem, hmax⟩ := (mem_sphericalProj_iff_inner_le hr).1 ht
        have hcp_le : r * ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ ≤ ⟪(t : E), (p : E)⟫_ℝ := by
          rw [← hpc_eq, real_inner_comm]; exact hmax c hc_mem
        have hdec := inner_eq_proj_inner_add hℓ (t : E) (p : E)
        have hprod : ⟪(t : E), ℓ⟫_ℝ * ⟪(p : E), ℓ⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ht_mem hpos.le
        have ht_orth : ⟪(t : E), ℓ⟫_ℝ = 0 :=
          (mul_eq_zero.1 (by linarith [hprojL_bound t])).resolve_right hpos.ne'
        have htpL : ⟪(t : E), (p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ⟫_ℝ =
            r * ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := by
          have hb := hprojL_bound t
          rw [ht_orth, zero_smul, sub_zero] at hb hdec; rw [zero_mul, add_zero] at hdec; linarith
        have htc : ⟪(t : E), (c : E)⟫_ℝ = r ^ 2 := by
          rw [hc_vec, real_inner_smul_right, htpL]; field_simp [hnpL.ne']
        have hsq : ‖(t : E) - (c : E)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_eq_two_mul_sq_sub_inner, htc, sub_self, mul_zero]
        exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)))
    have hinner_eq : ⟪(p : E), (c : E)⟫_ℝ =
        r * ‖if ⟪(p : E), ℓ⟫_ℝ ≤ 0 then (p : E) else (p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ := by
      rw [ite_eq_right hle, hpc_eq]
    have hsin_eq : max ⟪(p : E), ℓ⟫_ℝ 0 =
        r * Real.sin (InnerProductGeometry.angle (p : E) (c : E)) := by
      set θ := InnerProductGeometry.angle (p : E) (c : E)
      have hcos_eq : Real.cos θ = ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ / r := by
        rw [InnerProductGeometry.cos_angle, hp_norm, hc_norm, hpc_eq]; field_simp [hr.ne']
      have hsin_sq : Real.sin θ ^ 2 = (⟪(p : E), ℓ⟫_ℝ / r) ^ 2 := by
        have hpyth : ‖(p : E) - ⟪(p : E), ℓ⟫_ℝ • ℓ‖ ^ 2 + ⟪(p : E), ℓ⟫_ℝ ^ 2 = r ^ 2 := by
          simpa [hp_norm] using (norm_sq_eq_proj_sq_add_inner_sq hℓ (p : E)).symm
        have hcsq := Real.sin_sq_add_cos_sq θ
        rw [hcos_eq] at hcsq; field_simp [hr.ne'] at hcsq ⊢; linarith
      have hsin_val : Real.sin θ = ⟪(p : E), ℓ⟫_ℝ / r := by
        nlinarith [InnerProductGeometry.sin_angle_nonneg (p : E) (c : E), (div_pos hpos hr).le]
      rw [max_eq_left hpos.le, hsin_val, mul_div_cancel₀ _ hr.ne']
    have hdist_iff : 0 < sphericalDist r p c ↔ 0 < ⟪(p : E), ℓ⟫_ℝ := ⟨fun _ ↦ hpos, fun _ ↦ by
      rw [sphericalDist_apply, mul_pos_iff_of_pos_left hr]
      have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle (p : E) (c : E)) :=
        (mul_pos_iff_of_pos_left hr).1 (by rw [← hsin_eq, max_eq_left hpos.le]; exact hpos)
      have hne0 : InnerProductGeometry.angle (p : E) (c : E) ≠ 0 := fun h ↦ by simp [h] at hsin_pos
      exact lt_of_le_of_ne (InnerProductGeometry.angle_nonneg (p : E) (c : E)) hne0.symm⟩
    exact ⟨hproj_eq, ⟨hinner_eq, hpc_eq ▸ mul_pos hr hnpL⟩, ⟨hinfDist, hsin_eq⟩, hdist_iff⟩

end SphericalProjection

/-! ### Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma norm_fin2_eq {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_sq hr]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the nonnegative quadrant on `S¹` is
spherically convex. -/
theorem isSphericallyConvex_nonnegOrthant_euclideanFinTwo :
    IsSphericallyConvex
      {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (x : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)} := by
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {x | (x : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)}
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let p0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨e0, mem_sphere_zero_iff_norm.2 (by simp [e0])⟩
  have hp0_mem : p0 ∈ C := by
    change e0 ∈ ProperCone.nonnegOrthant (Fin 2)
    rw [ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [e0]
  have hnp0_not : -p0 ∉ C := by
    change -e0 ∉ ProperCone.nonnegOrthant (Fin 2)
    rw [ProperCone.mem_nonnegOrthant_iff]; push Not; exact ⟨0, by simp [e0]⟩
  have hcone_eq : radialCone C = (ProperCone.nonnegOrthant (Fin 2) : Set _) := by
    ext x; rw [mem_radialCone_iff, SetLike.mem_coe]
    refine ⟨by rintro ⟨z, hz, s, hs, rfl⟩; exact (ProperCone.nonnegOrthant (Fin 2)).smul_mem hs hz,
      fun hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, le_rfl, p0, hp0_mem, (zero_smul ℝ e0).symm⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      exact ⟨‖x‖, hnx.le, ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hx0)⟩,
        (ProperCone.nonnegOrthant (Fin 2)).smul_mem hx (inv_nonneg.2 hnx.le),
        (smul_inv_smul₀ hnx.ne' x).symm⟩
  rw [isSphericallyConvex_iff_convex_and_pointed ⟨p0, hp0_mem⟩
    (fun h ↦ hnp0_not (h ▸ Set.mem_univ (-p0))), hcone_eq]
  exact ⟨(ProperCone.nonnegOrthant (Fin 2)).convex,
    ProperCone.isSalient_iff_inter_neg_eq_singleton.1
      (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the closed hemisphere `{x | 0 ≤ x 0}` on `S¹`
is not spherically convex. -/
theorem not_isSphericallyConvex_closedHemisphere_euclideanFinTwo :
    ¬ IsSphericallyConvex
      {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 2)) 0} := by
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hset : {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      0 ≤ (x : EuclideanSpace ℝ (Fin 2)) 0} = closedHemisphere a := by
    ext x; rw [mem_closedHemisphere]; simp [a, EuclideanSpace.inner_single_right]
  rw [hset]
  have ha0 : a ≠ 0 := fun h ↦ by
    have h0 : (a : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h]; rfl
    simp [a] at h0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hv0 : v ≠ 0 := fun h ↦ by
    have h1 : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by rw [h]; rfl
    simp [v] at h1
  exact not_isSphericallyConvex_closedHemisphere ha0
    ⟨v, hv0, by simp [v, a, EuclideanSpace.inner_single_right]⟩

/-- Concrete spherical projection witness on `EuclideanSpace ℝ (Fin 2)` onto the nonnegative
quadrant `ProperCone.nonnegOrthant (Fin 2)` from `(3/5, -4/5)`. -/
theorem sphericalProj_nonnegOrthant_euclideanFinTwo_witness :
    ∃ (hz : (!₂[3 / 5, -4 / 5] : EuclideanSpace ℝ (Fin 2)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hc : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      sphericalProj 1 {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
            (x : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)}
          ⟨!₂[3 / 5, -4 / 5], hz⟩ = {⟨!₂[1, 0], hc⟩} := by
  have hz : (!₂[3 / 5, -4 / 5] : EuclideanSpace ℝ (Fin 2)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_fin2_eq zero_le_one (by norm_num))
  have hc : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_fin2_eq zero_le_one (by norm_num))
  refine ⟨hz, hc, ?_⟩
  let z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨!₂[3 / 5, -4 / 5], hz⟩
  have hproj : (ProperCone.nonnegOrthant (Fin 2)).proj (z : EuclideanSpace ℝ (Fin 2)) =
      !₂[3 / 5, 0] := by
    ext i; rw [ProperCone.nonnegOrthant_proj_apply]; fin_cases i <;> norm_num [z]
  have hne : (ProperCone.nonnegOrthant (Fin 2)).proj (z : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦
    by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (hproj.symm.trans h)
       norm_num at h0
  rw [(sphericalProj_eq_singleton_of_properCone (ProperCone.nonnegOrthant (Fin 2)) z hne).1]
  congr 1; apply Subtype.ext
  have hnorm_p : ‖(ProperCone.nonnegOrthant (Fin 2)).proj (z : EuclideanSpace ℝ (Fin 2))‖ =
      3 / 5 := hproj ▸ norm_fin2_eq (by norm_num) (by norm_num)
  change ‖(ProperCone.nonnegOrthant (Fin 2)).proj (z : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
      (ProperCone.nonnegOrthant (Fin 2)).proj (z : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0]
  rw [hnorm_p, hproj]; ext i; fin_cases i <;> norm_num

/-- Concrete spherical hemisphere projection witness on `EuclideanSpace ℝ (Fin 2)`: projecting
`(3/5, 4/5)` onto `{x | x 0 ≤ 0}` yields `(0, 1)` with Euclidean distance `3/5`. -/
theorem sphericalProj_closedHalfspace_euclideanFinTwo_witness :
    ∃ (hp : (!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hc : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      sphericalProj 1 {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
            ⟪(x : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ ≤ 0}
          ⟨!₂[3 / 5, 4 / 5], hp⟩ = {⟨!₂[0, 1], hc⟩} ∧
      Metric.infDist (!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2))
          {v : EuclideanSpace ℝ (Fin 2) |
            ⟪v, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ ≤ 0} = 3 / 5 := by
  have hp : (!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_fin2_eq zero_le_one (by norm_num))
  have hc : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_fin2_eq zero_le_one (by norm_num))
  refine ⟨hp, hc, ?_⟩
  let ℓ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hℓ : ‖ℓ‖ = 1 := by simp [ℓ]
  let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨!₂[3 / 5, 4 / 5], hp⟩
  have hinner_p : ⟪(p : EuclideanSpace ℝ (Fin 2)), ℓ⟫_ℝ = 3 / 5 := by
    simp [p, ℓ, EuclideanSpace.inner_single_right]
  have hpL : (p : EuclideanSpace ℝ (Fin 2)) - ⟪(p : EuclideanSpace ℝ (Fin 2)), ℓ⟫_ℝ • ℓ ≠ 0 := by
    intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [p, ℓ, hinner_p] at h1
  have hthm := sphericalProj_closedHalfspace_eq_singleton hℓ one_pos p hpL
  have hc_vec : hemisphereProjVec ℓ (p : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
    rw [hemisphereProjVec_def, ite_eq_right (by rw [hinner_p]; norm_num),
      mem_sphere_zero_iff_norm.1 p.2]
    have hsub : (p : EuclideanSpace ℝ (Fin 2)) - ⟪(p : EuclideanSpace ℝ (Fin 2)), ℓ⟫_ℝ • ℓ =
        !₂[0, 4 / 5] := by ext i; fin_cases i <;> simp [p, ℓ, hinner_p]
    have hnorm_sub : ‖(p : EuclideanSpace ℝ (Fin 2)) - ⟪(p : EuclideanSpace ℝ (Fin 2)), ℓ⟫_ℝ • ℓ‖ =
        4 / 5 := hsub ▸ norm_fin2_eq (by norm_num) (by norm_num)
    rw [hnorm_sub, hsub]; ext i; fin_cases i <;> norm_num
  exact ⟨by rw [hthm.1]; congr 1; exact Subtype.ext hc_vec,
    by rw [hthm.2.2.1.1, hinner_p]; norm_num⟩

end PlanarWitnesses

end Metric

end
