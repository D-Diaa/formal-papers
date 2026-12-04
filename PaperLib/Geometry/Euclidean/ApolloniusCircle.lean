module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Circles and Spheres of Apollonius and Forward-Ray Interception

Coordinate-free Euclidean affine theory of the locus, center, radius, and harmonic diameter of
spheres of Apollonius in real Euclidean affine spaces, together with the equal-ratio
perpendicular-bisector specialization, affine isometry invariance, the forward-ray interception
cone and tangency right-angle characterization, and explicit planar benchmark witnesses:

* **Apollonius locus, center, radius, sphere, and harmonic diameter**: `Sphere.apolloniusLocus`,
  `Sphere.apolloniusCenter`, `Sphere.apolloniusRadius`, `Sphere.apollonius`, and the internal and
  external harmonic division vertices `Sphere.apolloniusInnerVertex` and
  `Sphere.apolloniusOuterVertex` forming a diameter via `Sphere.isDiameter_apollonius`.
* **Completion of squares, sphere/ball characterizations, equal-ratio limit, and isometries**:
  the identity `Sphere.dist_sq_sub_mul_dist_sq_eq`, exact sphere/ball equivalences
  `Sphere.mem_apollonius_iff`, `Sphere.mem_closedBall_apollonius_iff`,
  `Sphere.mem_ball_apollonius_iff`, and `Sphere.mem_closedBall_apollonius_iff_of_one_lt`, the
  equal-ratio hyperplane identity `Sphere.apolloniusLocus_one` and
  `Sphere.setOf_dist_eq_eq_coe_perpBisector`, and `AffineIsometryEquiv` transport lemmas
  `Sphere.apolloniusCenter_map`, `Sphere.apolloniusRadius_map`, `Sphere.apollonius_map`, and
  `Sphere.mem_apollonius_map_iff`.
* **Forward-ray interception cone and tangency right-angle geometry**: the ray quadratic identity
  `Sphere.ray_apollonius_quad_eq`, the forward-ray cone criterion
  `Sphere.exists_nonneg_ray_mem_closedBall_apollonius_iff`, the unique-interception tangency
  criterion `Sphere.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff`, the tangency and focal
  right-angle specification `Sphere.ray_apollonius_tangent_spec` together with radial-ray
  orthogonality `Sphere.inner_ray_apollonius_tangent_center_eq_zero`, and the strict interior chord
  interval characterization `Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc`.
* **Planar benchmark witnesses**: `Sphere.planar_ray_apollonius_tangent_and_miss_witness` on
  `EuclideanSpace ℝ (Fin 2)` exhibiting unique tangency at `s₀ = 25 / 4` for `z = (3, 4)` and empty
  forward-ray intersection for `z' = (4, 3)` at speed ratio `α = 3 / 5`.

## Main declarations

* `EuclideanGeometry.Sphere.apolloniusLocus`, `EuclideanGeometry.Sphere.apolloniusCenter`,
  `EuclideanGeometry.Sphere.apolloniusRadius`, `EuclideanGeometry.Sphere.apollonius`,
  `EuclideanGeometry.Sphere.apolloniusInnerVertex`,
  `EuclideanGeometry.Sphere.apolloniusOuterVertex`.
* `EuclideanGeometry.Sphere.dist_sq_sub_mul_dist_sq_eq`,
  `EuclideanGeometry.Sphere.mem_apollonius_iff`,
  `EuclideanGeometry.Sphere.mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.Sphere.mem_ball_apollonius_iff`,
  `EuclideanGeometry.Sphere.mem_closedBall_apollonius_iff_of_one_lt`,
  `EuclideanGeometry.Sphere.isDiameter_apollonius`,
  `EuclideanGeometry.Sphere.apolloniusLocus_one`,
  `EuclideanGeometry.Sphere.setOf_dist_eq_eq_coe_perpBisector`,
  `EuclideanGeometry.Sphere.apolloniusCenter_map`,
  `EuclideanGeometry.Sphere.apolloniusRadius_map`,
  `EuclideanGeometry.Sphere.mem_apollonius_map_iff`.
* `EuclideanGeometry.Sphere.ray_apollonius_quad_eq`,
  `EuclideanGeometry.Sphere.exists_nonneg_ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.Sphere.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.Sphere.ray_apollonius_tangent_spec`,
  `EuclideanGeometry.Sphere.inner_ray_apollonius_tangent_center_eq_zero`,
  `EuclideanGeometry.Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc`.
* `EuclideanGeometry.Sphere.planar_ray_apollonius_tangent_and_miss_witness`.
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace EuclideanGeometry

namespace Sphere

/-! ### Section 1: Apollonius Locus, Center, Radius, and Basic API -/

section ApolloniusMetric

variable {P : Type*} [MetricSpace P]

/-- The Apollonius distance-ratio locus `{p : P | dist p z = α * dist p t}` associated with foci
`z, t : P` and ratio `α : ℝ`. -/
def apolloniusLocus (z t : P) (α : ℝ) : Set P :=
  {p : P | dist p z = α * dist p t}

/-- Definitional formula for `Sphere.apolloniusLocus`. -/
theorem apolloniusLocus_def (z t : P) (α : ℝ) :
    apolloniusLocus z t α = {p : P | dist p z = α * dist p t} := by
  rfl

/-- Membership in `Sphere.apolloniusLocus` is characterized by `dist p z = α * dist p t`. -/
@[simp, grind =]
theorem mem_apolloniusLocus_iff {p z t : P} {α : ℝ} :
    p ∈ apolloniusLocus z t α ↔ dist p z = α * dist p t := by
  rfl

/-- The radius `|α| * dist z t / |1 - α ^ 2|` of the Apollonius sphere of `(z, t)` at ratio `α`. -/
noncomputable def apolloniusRadius (z t : P) (α : ℝ) : ℝ :=
  |α| * dist z t / |1 - α ^ 2|

/-- Definitional formula for `Sphere.apolloniusRadius`. -/
theorem apolloniusRadius_def (z t : P) (α : ℝ) :
    apolloniusRadius z t α = |α| * dist z t / |1 - α ^ 2| := by
  rfl

/-- The Apollonius radius is always nonnegative. -/
theorem apolloniusRadius_nonneg (z t : P) (α : ℝ) : 0 ≤ apolloniusRadius z t α :=
  div_nonneg (mul_nonneg (abs_nonneg α) dist_nonneg) (abs_nonneg _)

/-- At ratio `0`, the Apollonius radius vanishes. -/
@[simp, grind =]
theorem apolloniusRadius_zero (z t : P) : apolloniusRadius z t 0 = 0 := by
  simp [apolloniusRadius_def]

/-- For coinciding foci `z = t`, the Apollonius radius vanishes. -/
@[simp, grind =]
theorem apolloniusRadius_same (t : P) (α : ℝ) : apolloniusRadius t t α = 0 := by
  simp [apolloniusRadius_def]

/-- For `0 ≤ α < 1`, the Apollonius radius simplifies to `α * dist z t / (1 - α ^ 2)`. -/
theorem apolloniusRadius_of_nonneg_of_lt_one {z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    apolloniusRadius z t α = α * dist z t / (1 - α ^ 2) := by
  have hsq : α ^ 2 < 1 := sq_lt_one_iff₀ hα₀ |>.mpr hα₁
  rw [apolloniusRadius_def, abs_of_nonneg hα₀, abs_of_pos (sub_pos.mpr hsq)]

/-- For `0 < α`, `1 - α ^ 2 ≠ 0`, and distinct foci `z ≠ t`, the Apollonius radius is strictly
positive. -/
theorem apolloniusRadius_pos {z t : P} {α : ℝ} (hα₀ : 0 < α) (hα : 1 - α ^ 2 ≠ 0)
    (hzt : z ≠ t) : 0 < apolloniusRadius z t α :=
  div_pos (mul_pos (abs_pos.mpr hα₀.ne') (dist_pos.mpr hzt)) (abs_pos.mpr hα)

end ApolloniusMetric

section ApolloniusGeneral

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The center `((α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t)) +ᵥ z` of the Apollonius sphere of foci `z, t`
at ratio `α`. -/
noncomputable def apolloniusCenter (z t : P) (α : ℝ) : P :=
  ((α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t)) +ᵥ z

/-- Definitional formula for `Sphere.apolloniusCenter`. -/
theorem apolloniusCenter_def (z t : P) (α : ℝ) :
    apolloniusCenter z t α = ((α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t)) +ᵥ z := by
  rfl

/-- At ratio `0`, the Apollonius center coincides with the first focus `z`. -/
@[simp, grind =]
theorem apolloniusCenter_zero (z t : P) : apolloniusCenter z t 0 = z := by
  simp [apolloniusCenter_def]

/-- For coinciding foci `z = t`, the Apollonius center equals `t`. -/
@[simp, grind =]
theorem apolloniusCenter_same (t : P) (α : ℝ) : apolloniusCenter t t α = t := by
  simp [apolloniusCenter_def]

/-- Displacement of `apolloniusCenter z t α` from the first focus `z`. -/
theorem apolloniusCenter_vsub_left (z t : P) (α : ℝ) :
    apolloniusCenter z t α -ᵥ z = (α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t) := by
  rw [apolloniusCenter_def, vadd_vsub]

/-- Displacement of `apolloniusCenter z t α` from the second focus `t` when `1 - α ^ 2 ≠ 0`. -/
theorem apolloniusCenter_vsub_right {z t : P} {α : ℝ} (hα : 1 - α ^ 2 ≠ 0) :
    apolloniusCenter z t α -ᵥ t = (1 / (1 - α ^ 2)) • (z -ᵥ t) := by
  calc
    apolloniusCenter z t α -ᵥ t = (apolloniusCenter z t α -ᵥ z) + (z -ᵥ t) :=
      (vsub_add_vsub_cancel _ z t).symm
    _ = (α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t) + (1 : ℝ) • (z -ᵥ t) := by
      rw [apolloniusCenter_vsub_left, one_smul]
    _ = (α ^ 2 / (1 - α ^ 2) + 1) • (z -ᵥ t) := (add_smul _ _ _).symm
    _ = (1 / (1 - α ^ 2)) • (z -ᵥ t) := by
      congr 1
      field_simp [hα]
      ring

/-- Distance from the first focus `z` to `apolloniusCenter z t α`. -/
theorem dist_left_apolloniusCenter (z t : P) (α : ℝ) :
    dist z (apolloniusCenter z t α) = α ^ 2 * dist z t / |1 - α ^ 2| := by
  rw [dist_comm, dist_eq_norm_vsub V, apolloniusCenter_vsub_left, norm_smul, Real.norm_eq_abs,
    abs_div, abs_sq, ← dist_eq_norm_vsub V z t, div_mul_eq_mul_div]

/-- Distance from the second focus `t` to `apolloniusCenter z t α` when `1 - α ^ 2 ≠ 0`. -/
theorem dist_right_apolloniusCenter {z t : P} {α : ℝ} (hα : 1 - α ^ 2 ≠ 0) :
    dist t (apolloniusCenter z t α) = dist z t / |1 - α ^ 2| := by
  rw [dist_comm, dist_eq_norm_vsub V, apolloniusCenter_vsub_right hα, norm_smul, Real.norm_eq_abs,
    abs_div, abs_one, ← dist_eq_norm_vsub V z t, one_div_mul_eq_div]

/-- The Apollonius sphere of foci `z, t : P` at distance ratio `α : ℝ`, with center
`apolloniusCenter z t α` and radius `apolloniusRadius z t α`. -/
noncomputable def apollonius (z t : P) (α : ℝ) : Sphere P :=
  ⟨apolloniusCenter z t α, apolloniusRadius z t α⟩

/-- Definitional formula for `Sphere.apollonius`. -/
theorem apollonius_def (z t : P) (α : ℝ) :
    apollonius z t α = ⟨apolloniusCenter z t α, apolloniusRadius z t α⟩ := by
  rfl

/-- Center projection of `Sphere.apollonius`. -/
@[simp, grind =]
theorem center_apollonius (z t : P) (α : ℝ) :
    (apollonius z t α).center = apolloniusCenter z t α := by
  rfl

/-- Radius projection of `Sphere.apollonius`. -/
@[simp, grind =]
theorem radius_apollonius (z t : P) (α : ℝ) :
    (apollonius z t α).radius = apolloniusRadius z t α := by
  rfl

/-- The internal harmonic division vertex `(α / (1 + α)) • (t -ᵥ z) +ᵥ z` on the segment joining
`z` and `t`. -/
noncomputable def apolloniusInnerVertex (z t : P) (α : ℝ) : P :=
  (α / (1 + α)) • (t -ᵥ z) +ᵥ z

/-- Definitional formula for `Sphere.apolloniusInnerVertex`. -/
theorem apolloniusInnerVertex_def (z t : P) (α : ℝ) :
    apolloniusInnerVertex z t α = (α / (1 + α)) • (t -ᵥ z) +ᵥ z := by
  rfl

/-- The external harmonic division vertex `(α / (1 - α)) • (z -ᵥ t) +ᵥ z` on the line through `z`
and `t`. -/
noncomputable def apolloniusOuterVertex (z t : P) (α : ℝ) : P :=
  (α / (1 - α)) • (z -ᵥ t) +ᵥ z

/-- Definitional formula for `Sphere.apolloniusOuterVertex`. -/
theorem apolloniusOuterVertex_def (z t : P) (α : ℝ) :
    apolloniusOuterVertex z t α = (α / (1 - α)) • (z -ᵥ t) +ᵥ z := by
  rfl

/-! ### Section 2: Completion of Squares, Sphere/Ball Loci, Equal-Ratio Limit, and Isometries -/

/-- Completion-of-squares identity expressing `dist p z ^ 2 - α ^ 2 * dist p t ^ 2` in terms of the
squared distance to `apolloniusCenter z t α` and `apolloniusRadius z t α`. -/
theorem dist_sq_sub_mul_dist_sq_eq {p z t : P} {α : ℝ} (hα : 1 - α ^ 2 ≠ 0) :
    dist p z ^ 2 - α ^ 2 * dist p t ^ 2 =
      (1 - α ^ 2) * (dist p (apolloniusCenter z t α) ^ 2 - apolloniusRadius z t α ^ 2) := by
  let u : V := p -ᵥ z
  let w : V := z -ᵥ t
  have hpt : p -ᵥ t = u + w := (vsub_add_vsub_cancel p z t).symm
  have hpc : p -ᵥ apolloniusCenter z t α = u - (α ^ 2 / (1 - α ^ 2)) • w := by
    rw [← vsub_sub_vsub_cancel_right p (apolloniusCenter z t α) z, apolloniusCenter_vsub_left]
  have hd_pz : dist p z ^ 2 = ‖u‖ ^ 2 := by rw [dist_eq_norm_vsub V p z]
  have hd_pt : dist p t ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := by
    rw [dist_eq_norm_vsub V p t, hpt, norm_add_sq_real]
  have hd_pc : dist p (apolloniusCenter z t α) ^ 2 =
      ‖u‖ ^ 2 - 2 * (α ^ 2 / (1 - α ^ 2)) * ⟪u, w⟫ +
        (α ^ 2 / (1 - α ^ 2)) ^ 2 * ‖w‖ ^ 2 := by
    rw [dist_eq_norm_vsub V p (apolloniusCenter z t α), hpc, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hr_sq : apolloniusRadius z t α ^ 2 = α ^ 2 * ‖w‖ ^ 2 / (1 - α ^ 2) ^ 2 := by
    rw [apolloniusRadius_def, div_pow, mul_pow, sq_abs, sq_abs, dist_eq_norm_vsub V z t]
  rw [hd_pz, hd_pt, hd_pc, hr_sq]
  field_simp [hα]
  ring

/-- For `0 ≤ α` and `1 - α ^ 2 ≠ 0`, a point lies on `apollonius z t α` if and only if its distance
to `z` equals `α` times its distance to `t`. -/
theorem mem_apollonius_iff {p z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα : 1 - α ^ 2 ≠ 0) :
    p ∈ apollonius z t α ↔ dist p z = α * dist p t := by
  rw [mem_sphere, center_apollonius, radius_apollonius,
    ← sq_eq_sq₀ dist_nonneg (apolloniusRadius_nonneg z t α), ← sub_eq_zero,
    ← mul_eq_zero_iff_left hα, ← dist_sq_sub_mul_dist_sq_eq hα, sub_eq_zero, ← mul_pow,
    sq_eq_sq₀ dist_nonneg (mul_nonneg hα₀ dist_nonneg)]

/-- For `0 ≤ α` and `1 - α ^ 2 ≠ 0`, the carrier of `apollonius z t α` coincides with
`apolloniusLocus z t α`. -/
theorem coe_apollonius_eq_apolloniusLocus {z t : P} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : 1 - α ^ 2 ≠ 0) :
    (apollonius z t α : Set P) = apolloniusLocus z t α := by
  ext p
  exact mem_apollonius_iff hα₀ hα

/-- For `0 ≤ α` and `1 - α ^ 2 ≠ 0`, the internal and external harmonic division points
`apolloniusInnerVertex z t α` and `apolloniusOuterVertex z t α` form a diameter of
`apollonius z t α`. -/
theorem isDiameter_apollonius {z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα : 1 - α ^ 2 ≠ 0) :
    (apollonius z t α).IsDiameter (apolloniusInnerVertex z t α) (apolloniusOuterVertex z t α) := by
  have h1p : 0 < 1 + α := by linarith
  have h1m : 1 - α ≠ 0 := fun h ↦ hα (by linear_combination (1 + α) * h)
  refine ⟨?_, ?_⟩
  · rw [mem_apollonius_iff hα₀ hα]
    have hvz : apolloniusInnerVertex z t α -ᵥ z = (α / (1 + α)) • (t -ᵥ z) := by
      rw [apolloniusInnerVertex_def, vadd_vsub]
    have hvt : apolloniusInnerVertex z t α -ᵥ t = (-(1 / (1 + α))) • (t -ᵥ z) := by
      calc
        apolloniusInnerVertex z t α -ᵥ t = (apolloniusInnerVertex z t α -ᵥ z) - (t -ᵥ z) :=
          (vsub_sub_vsub_cancel_right _ t z).symm
        _ = (α / (1 + α)) • (t -ᵥ z) - (1 : ℝ) • (t -ᵥ z) := by rw [hvz, one_smul]
        _ = (α / (1 + α) - 1) • (t -ᵥ z) := (sub_smul _ _ _).symm
        _ = (-(1 / (1 + α))) • (t -ᵥ z) := by
          congr 1
          field_simp [h1p.ne']
          ring
    rw [dist_eq_norm_vsub V _ z, dist_eq_norm_vsub V _ t, hvz, hvt, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hα₀ h1p.le), Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr h1p)]
    ring
  · rw [center_apollonius, ← vsub_eq_zero_iff_eq]
    have hm : midpoint ℝ (apolloniusInnerVertex z t α) (apolloniusOuterVertex z t α) -ᵥ z =
        (2⁻¹ : ℝ) • ((apolloniusInnerVertex z t α -ᵥ z) +
          (apolloniusOuterVertex z t α -ᵥ z)) := by
      rw [midpoint_vsub, invOf_eq_inv, ← smul_add]
    have hinner : apolloniusInnerVertex z t α -ᵥ z = (-(α / (1 + α))) • (z -ᵥ t) := by
      rw [apolloniusInnerVertex_def, vadd_vsub, ← neg_vsub_eq_vsub_rev z t, smul_neg, neg_smul]
    have houter : apolloniusOuterVertex z t α -ᵥ z = (α / (1 - α)) • (z -ᵥ t) := by
      rw [apolloniusOuterVertex_def, vadd_vsub]
    rw [← vsub_sub_vsub_cancel_right _ _ z, hm, hinner, houter, apolloniusCenter_vsub_left,
      ← add_smul, smul_smul, ← sub_smul]
    have hcoef : (2⁻¹ : ℝ) * (-(α / (1 + α)) + α / (1 - α)) - α ^ 2 / (1 - α ^ 2) = 0 := by
      have hfac : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
      rw [hfac]
      field_simp [h1p.ne', h1m]
      ring
    rw [hcoef, zero_smul]

/-- For `0 ≤ α < 1`, a point lies in the closed Apollonius ball if and only if
`dist p z ≤ α * dist p t`. -/
theorem mem_closedBall_apollonius_iff {p z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    p ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      dist p z ≤ α * dist p t := by
  have h1 : 0 < 1 - α ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hα₀ |>.mpr hα₁)
  have hcs := dist_sq_sub_mul_dist_sq_eq (p := p) (z := z) (t := t) h1.ne'
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (apolloniusRadius_nonneg z t α),
    ← sq_le_sq₀ dist_nonneg (mul_nonneg hα₀ dist_nonneg), mul_pow]
  constructor <;> intro h <;> nlinarith

/-- For `0 ≤ α < 1`, a point lies in the open Apollonius ball if and only if
`dist p z < α * dist p t`. -/
theorem mem_ball_apollonius_iff {p z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    p ∈ Metric.ball (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      dist p z < α * dist p t := by
  have h1 : 0 < 1 - α ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hα₀ |>.mpr hα₁)
  have hcs := dist_sq_sub_mul_dist_sq_eq (p := p) (z := z) (t := t) h1.ne'
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (apolloniusRadius_nonneg z t α),
    ← sq_lt_sq₀ dist_nonneg (mul_nonneg hα₀ dist_nonneg), mul_pow]
  constructor <;> intro h <;> nlinarith

/-- For `0 < α < 1` and distinct foci `z ≠ t`, the focus `z` lies strictly inside the open
Apollonius ball. -/
theorem left_mem_ball_apollonius {z t : P} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hzt : z ≠ t) :
    z ∈ Metric.ball (apolloniusCenter z t α) (apolloniusRadius z t α) := by
  rw [mem_ball_apollonius_iff hα₀.le hα₁, dist_self]
  exact mul_pos hα₀ (dist_pos.mpr hzt)

/-- For `0 ≤ α < 1` and distinct foci `z ≠ t`, the focus `t` lies strictly outside the closed
Apollonius ball. -/
theorem right_notMem_closedBall_apollonius {z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hzt : z ≠ t) :
    t ∉ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) := by
  rw [mem_closedBall_apollonius_iff hα₀ hα₁, dist_self, mul_zero, not_le, dist_comm]
  exact dist_pos.mpr hzt

/-- For `1 < α`, the sign of `1 - α ^ 2` flips and the closed Apollonius ball consists of all
points satisfying `α * dist p t ≤ dist p z`. -/
theorem mem_closedBall_apollonius_iff_of_one_lt {p z t : P} {α : ℝ} (hα₁ : 1 < α) :
    p ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      α * dist p t ≤ dist p z := by
  have hα₀ : 0 ≤ α := by linarith
  have h1 : 1 - α ^ 2 < 0 := sub_neg.mpr (by nlinarith)
  have hcs := dist_sq_sub_mul_dist_sq_eq (p := p) (z := z) (t := t) h1.ne
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (apolloniusRadius_nonneg z t α),
    ← sq_le_sq₀ (mul_nonneg hα₀ dist_nonneg) dist_nonneg, mul_pow]
  constructor <;> intro h <;> nlinarith

/-- Equal-ratio perpendicular-bisector identity: at ratio `α = 1`, `apolloniusLocus z t 1` equals
the perpendicular bisector `AffineSubspace.perpBisector z t`. -/
theorem apolloniusLocus_one (z t : P) :
    apolloniusLocus z t 1 = (AffineSubspace.perpBisector z t : Set P) := by
  ext p
  simp [apolloniusLocus_def, AffineSubspace.mem_perpBisector_iff_dist_eq]

/-- Equal-ratio locus `{p : P | dist p z = dist p t}` equals the carrier of
`AffineSubspace.perpBisector z t`. -/
theorem setOf_dist_eq_eq_coe_perpBisector (z t : P) :
    {p : P | dist p z = dist p t} = (AffineSubspace.perpBisector z t : Set P) := by
  simpa only [apolloniusLocus_def, one_mul] using apolloniusLocus_one z t

/-- At ratio `α = 1`, the internal harmonic vertex `apolloniusInnerVertex z t 1` equals the
midpoint `midpoint ℝ z t` on `AffineSubspace.perpBisector z t`. -/
@[simp, grind =]
theorem apolloniusInnerVertex_one (z t : P) :
    apolloniusInnerVertex z t 1 = midpoint ℝ z t := by
  rw [apolloniusInnerVertex_def, midpoint, AffineMap.lineMap_apply, invOf_eq_inv]
  norm_num

section IsometryTransport

variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- Affine isometry equivalences commute with `apolloniusCenter`. -/
@[simp, grind =]
theorem apolloniusCenter_map (e : P ≃ᵃⁱ[ℝ] P₂) (z t : P) (α : ℝ) :
    apolloniusCenter (e z) (e t) α = e (apolloniusCenter z t α) := by
  rw [apolloniusCenter_def, apolloniusCenter_def, e.map_vadd, map_smul, e.map_vsub]

/-- Affine isometry equivalences preserve `apolloniusRadius`. -/
@[simp, grind =]
theorem apolloniusRadius_map (e : P ≃ᵃⁱ[ℝ] P₂) (z t : P) (α : ℝ) :
    apolloniusRadius (e z) (e t) α = apolloniusRadius z t α := by
  simp [apolloniusRadius_def, e.dist_map]

/-- Transport formula for the bundled `apollonius` sphere under an affine isometry equivalence. -/
theorem apollonius_map (e : P ≃ᵃⁱ[ℝ] P₂) (z t : P) (α : ℝ) :
    apollonius (e z) (e t) α = ⟨e (apolloniusCenter z t α), apolloniusRadius z t α⟩ := by
  ext <;> simp

/-- Affine isometry equivalences preserve membership in `apollonius`. -/
@[simp, grind =]
theorem mem_apollonius_map_iff (e : P ≃ᵃⁱ[ℝ] P₂) (p z t : P) (α : ℝ) :
    e p ∈ apollonius (e z) (e t) α ↔ p ∈ apollonius z t α := by
  simp [mem_sphere, e.dist_map]

end IsometryTransport

/-! ### Section 3: Forward-Ray Interception Cone and Tangency Geometry -/

/-- Along the unit ray `s ↦ (s • v) +ᵥ t` (`‖v‖ = 1`), the quantity
`dist ((s • v) +ᵥ t) z ^ 2 - (α * s) ^ 2` expands as the quadratic
`(1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2`. -/
theorem ray_apollonius_quad_eq {z t : P} {α : ℝ} {v : V} (hv : ‖v‖ = 1) (s : ℝ) :
    dist ((s • v) +ᵥ t) z ^ 2 - (α * s) ^ 2 =
      (1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2 := by
  have hvsub : ((s • v) +ᵥ t) -ᵥ z = s • v - (z -ᵥ t) := by
    rw [vadd_vsub_assoc, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
  rw [dist_eq_norm_vsub V ((s • v) +ᵥ t) z, hvsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hv, one_pow, mul_one, real_inner_smul_left, real_inner_comm v (z -ᵥ t),
    ← dist_eq_norm_vsub V z t]
  ring

/-- For `0 ≤ α < 1`, a unit vector `‖v‖ = 1`, and `0 ≤ s`, the ray point `(s • v) +ᵥ t` lies in the
closed Apollonius ball if and only if `dist ((s • v) +ᵥ t) z ≤ α * s`. -/
theorem ray_mem_closedBall_apollonius_iff {z t : P} {α s : ℝ} {v : V} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      dist ((s • v) +ᵥ t) z ≤ α * s := by
  have hdist_t : dist ((s • v) +ᵥ t) t = s := by
    rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hs, hv, mul_one]
  rw [mem_closedBall_apollonius_iff hα₀ hα₁, hdist_t]

/-- Private helper rewriting forward-ray closed-ball membership as nonpositivity of the ray
quadratic when `0 ≤ α < 1`, `‖v‖ = 1`, and `0 ≤ s`. -/
private theorem ray_mem_closedBall_apollonius_iff_quad_nonpos {z t : P} {α s : ℝ} {v : V}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      (1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2 ≤ 0 := by
  rw [ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv hs,
    ← sq_le_sq₀ dist_nonneg (mul_nonneg hα₀ hs), ← sub_nonpos, ray_apollonius_quad_eq hv s]

/-- Forward-ray interception cone characterization: for `0 < α < 1` and a unit vector `‖v‖ = 1`,
some nonnegative ray parameter `s ≥ 0` enters the closed Apollonius ball if and only if
`Real.sqrt (1 - α ^ 2) * dist z t ≤ ⟪z -ᵥ t, v⟫`. -/
theorem exists_nonneg_ray_mem_closedBall_apollonius_iff {z t : P} {α : ℝ} {v : V}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hv : ‖v‖ = 1) :
    (∃ s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α)) ↔
      Real.sqrt (1 - α ^ 2) * dist z t ≤ ⟪z -ᵥ t, v⟫ := by
  let c : ℝ := 1 - α ^ 2
  let A : ℝ := ⟪z -ᵥ t, v⟫
  let D : ℝ := dist z t
  have hc : 0 < c := sub_pos.mpr (sq_lt_one_iff₀ hα₀.le |>.mpr hα₁)
  have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  constructor
  · rintro ⟨s, hs, hmem⟩
    have hq : c * s ^ 2 - 2 * A * s + D ^ 2 ≤ 0 :=
      (ray_mem_closedBall_apollonius_iff_quad_nonpos hα₀.le hα₁ hv hs).mp hmem
    have hcomp : (c * s - A) ^ 2 + (c * D ^ 2 - A ^ 2) ≤ 0 := by
      have hid : (c * s - A) ^ 2 + (c * D ^ 2 - A ^ 2) = c * (c * s ^ 2 - 2 * A * s + D ^ 2) := by
        ring
      nlinarith
    have hdisc : (Real.sqrt c * D) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, hsq_c]
      nlinarith [sq_nonneg (c * s - A)]
    have hA_nonneg : 0 ≤ A := by
      by_contra hA_neg
      push Not at hA_neg
      rcases eq_or_ne z t with rfl | hzt
      · simp [A] at hA_neg
      · have hD_pos : 0 < D := dist_pos.mpr hzt
        nlinarith [sq_nonneg s, sq_pos_of_pos hD_pos]
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hA_nonneg).mp hdisc
  · intro hcone
    have hA_nonneg : 0 ≤ A := le_trans (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hcone
    have hdisc : c * D ^ 2 ≤ A ^ 2 := by
      have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hA_nonneg).mpr hcone
      rwa [mul_pow, hsq_c] at hsq
    refine ⟨A / c, div_nonneg hA_nonneg hc.le, ?_⟩
    rw [ray_mem_closedBall_apollonius_iff_quad_nonpos hα₀.le hα₁ hv (div_nonneg hA_nonneg hc.le)]
    have hid : c * (c * (A / c) ^ 2 - 2 * A * (A / c) + D ^ 2) = c * D ^ 2 - A ^ 2 := by
      field_simp [hc.ne']
      ring
    nlinarith

/-- Forward-ray tangency and focal right-angle specification: when `0 < α < 1`, `‖v‖ = 1`, and
`⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t`, the parameter
`s₀ = dist z t / Real.sqrt (1 - α ^ 2)` is nonnegative, places `(s₀ • v) +ᵥ t` on `apollonius z t α`
at distance `α * s₀` from `z`, is the unique `s ≥ 0` satisfying `dist ((s • v) +ᵥ t) z ≤ α * s`,
and satisfies the right-angle identity `⟪((s₀ • v) +ᵥ t) -ᵥ z, t -ᵥ z⟫ = 0`. -/
theorem ray_apollonius_tangent_spec {z t : P} {α : ℝ} {v : V} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hv : ‖v‖ = 1) (htan : ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t) :
    let s₀ : ℝ := dist z t / Real.sqrt (1 - α ^ 2)
    0 ≤ s₀ ∧
      (s₀ • v) +ᵥ t ∈ apollonius z t α ∧
      dist ((s₀ • v) +ᵥ t) z = α * s₀ ∧
      (∀ s : ℝ, 0 ≤ s → dist ((s • v) +ᵥ t) z ≤ α * s → s = s₀) ∧
      ⟪((s₀ • v) +ᵥ t) -ᵥ z, t -ᵥ z⟫ = 0 := by
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hc : 0 < 1 - α ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hα₀.le |>.mpr hα₁)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hc.le
  let s₀ : ℝ := dist z t / β
  have hs₀ : 0 ≤ s₀ := div_nonneg dist_nonneg hβ_pos.le
  have hquad_zero : dist ((s₀ • v) +ᵥ t) z ^ 2 - (α * s₀) ^ 2 = 0 := by
    rw [ray_apollonius_quad_eq hv s₀, htan]
    dsimp [s₀, β]
    field_simp [hβ_pos.ne']
    rw [Real.sq_sqrt hc.le]
    ring
  have hdist_s₀ : dist ((s₀ • v) +ᵥ t) z = α * s₀ :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg hα₀.le hs₀)).mp (sub_eq_zero.mp hquad_zero)
  have hmem_s₀ : (s₀ • v) +ᵥ t ∈ apollonius z t α := by
    rw [mem_apollonius_iff hα₀.le hc.ne', hdist_s₀]
    have hdt : dist ((s₀ • v) +ᵥ t) t = s₀ := by
      rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hs₀, hv, mul_one]
    rw [hdt]
  refine ⟨hs₀, hmem_s₀, hdist_s₀, ?_, ?_⟩
  · intro s hs hle
    have hq_le : (1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2 ≤ 0 := by
      rw [← ray_apollonius_quad_eq hv s]
      linarith [(sq_le_sq₀ dist_nonneg (mul_nonneg hα₀.le hs)).mpr hle]
    have hsq_le : (β * s - dist z t) ^ 2 ≤ 0 := by
      have hid : (β * s - dist z t) ^ 2 =
          (1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2 := by
        rw [htan]
        dsimp [β]
        calc
          (Real.sqrt (1 - α ^ 2) * s - dist z t) ^ 2 =
              Real.sqrt (1 - α ^ 2) ^ 2 * s ^ 2 -
                2 * (Real.sqrt (1 - α ^ 2) * dist z t) * s + dist z t ^ 2 := by ring
          _ = (1 - α ^ 2) * s ^ 2 - 2 * (Real.sqrt (1 - α ^ 2) * dist z t) * s + dist z t ^ 2 := by
              rw [hβ_sq]
      linarith
    have hlin : β * s = dist z t := by nlinarith [sq_nonneg (β * s - dist z t)]
    exact eq_div_of_mul_eq hβ_pos.ne' (by linarith)
  · have hvsub₁ : ((s₀ • v) +ᵥ t) -ᵥ z = s₀ • v - (z -ᵥ t) := by
      rw [vadd_vsub_assoc, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
    have hvsub₂ : t -ᵥ z = -(z -ᵥ t) := (neg_vsub_eq_vsub_rev z t).symm
    rw [hvsub₁, hvsub₂, inner_neg_right, inner_sub_left, real_inner_smul_left,
      real_inner_comm (z -ᵥ t) v, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V z t, htan]
    dsimp [s₀, β]
    field_simp [hβ_pos.ne']
    ring

/-- At forward-ray tangency `⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t`, the radius vector of
`apollonius z t α` at the point of tangency `((dist z t / Real.sqrt (1 - α ^ 2)) • v) +ᵥ t` is
orthogonal to the ray direction `v`. -/
theorem inner_ray_apollonius_tangent_center_eq_zero {z t : P} {α : ℝ} {v : V} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hv : ‖v‖ = 1) (htan : ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t) :
    let s₀ : ℝ := dist z t / Real.sqrt (1 - α ^ 2)
    ⟪((s₀ • v) +ᵥ t) -ᵥ apolloniusCenter z t α, v⟫ = 0 := by
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hc : 0 < 1 - α ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hα₀.le |>.mpr hα₁)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  let s₀ : ℝ := dist z t / β
  have hvsub : ((s₀ • v) +ᵥ t) -ᵥ apolloniusCenter z t α =
      s₀ • v - (1 / (1 - α ^ 2)) • (z -ᵥ t) := by
    rw [← vsub_sub_vsub_cancel_right ((s₀ • v) +ᵥ t) (apolloniusCenter z t α) t, vadd_vsub,
      apolloniusCenter_vsub_right hc.ne']
  change ⟪((s₀ • v) +ᵥ t) -ᵥ apolloniusCenter z t α, v⟫ = 0
  rw [hvsub, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, htan]
  dsimp [s₀, β]
  field_simp [hc.ne', hβ_pos.ne']
  rw [Real.sq_sqrt hc.le]
  ring

/-- Strict interior forward-ray chord characterization: when `0 < α < 1`, `‖v‖ = 1`, and
`Real.sqrt (1 - α ^ 2) * dist z t < ⟪z -ᵥ t, v⟫`, the entry and exit parameters
`s₁, s₂ = (⟪z -ᵥ t, v⟫ ∓ δ) / (1 - α ^ 2)` with
`δ = Real.sqrt (⟪z -ᵥ t, v⟫ ^ 2 - (1 - α ^ 2) * dist z t ^ 2)` satisfy `0 ≤ s₁ < s₂`, place both
ray points on `apollonius z t α`, and cut out `[s₁, s₂]` as the exact closed-ball interception
interval on `[0, ∞)`. -/
theorem ray_mem_closedBall_apollonius_iff_mem_Icc {z t : P} {α : ℝ} {v : V} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hv : ‖v‖ = 1) (hlt : Real.sqrt (1 - α ^ 2) * dist z t < ⟪z -ᵥ t, v⟫) :
    let c : ℝ := 1 - α ^ 2
    let δ : ℝ := Real.sqrt (⟪z -ᵥ t, v⟫ ^ 2 - c * dist z t ^ 2)
    let s₁ : ℝ := (⟪z -ᵥ t, v⟫ - δ) / c
    let s₂ : ℝ := (⟪z -ᵥ t, v⟫ + δ) / c
    0 ≤ s₁ ∧ s₁ < s₂ ∧
      (s₁ • v) +ᵥ t ∈ apollonius z t α ∧
      (s₂ • v) +ᵥ t ∈ apollonius z t α ∧
      ∀ s : ℝ, 0 ≤ s →
        ((s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
          s ∈ Set.Icc s₁ s₂) := by
  let c : ℝ := 1 - α ^ 2
  let A : ℝ := ⟪z -ᵥ t, v⟫
  let D : ℝ := dist z t
  have hc : 0 < c := sub_pos.mpr (sq_lt_one_iff₀ hα₀.le |>.mpr hα₁)
  have hA_pos : 0 < A := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hlt
  have hdisc_pos : 0 < A ^ 2 - c * D ^ 2 := by
    have hsq := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hA_pos.le).mpr hlt
    rw [mul_pow, Real.sq_sqrt hc.le] at hsq
    linarith
  let δ : ℝ := Real.sqrt (A ^ 2 - c * D ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdisc_pos
  have hδ_sq : δ ^ 2 = A ^ 2 - c * D ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hδ_le_A : δ ≤ A := by
    refine (sq_le_sq₀ hδ_pos.le hA_pos.le).mp ?_
    rw [hδ_sq]
    nlinarith [sq_nonneg D]
  let s₁ : ℝ := (A - δ) / c
  let s₂ : ℝ := (A + δ) / c
  have hs₁_nonneg : 0 ≤ s₁ := div_nonneg (sub_nonneg.mpr hδ_le_A) hc.le
  have hs₂_nonneg : 0 ≤ s₂ := div_nonneg (by linarith) hc.le
  have hs₁₂ : s₁ < s₂ := by
    dsimp [s₁, s₂]
    exact div_lt_div_of_pos_right (by linarith) hc
  have hfac : ∀ s : ℝ, c * (c * s ^ 2 - 2 * A * s + D ^ 2) = c ^ 2 * (s - s₁) * (s - s₂) := by
    intro s
    dsimp [s₁, s₂]
    have h1 : (c * s - A) ^ 2 - δ ^ 2 = c * (c * s ^ 2 - 2 * A * s + D ^ 2) := by
      rw [hδ_sq]
      ring
    have h2 : c ^ 2 * (s - (A - δ) / c) * (s - (A + δ) / c) = (c * s - A) ^ 2 - δ ^ 2 := by
      field_simp [hc.ne']
      ring
    exact h1.symm.trans h2.symm
  have hmem_root : ∀ s : ℝ, 0 ≤ s → (s = s₁ ∨ s = s₂) → (s • v) +ᵥ t ∈ apollonius z t α := by
    intro s hs hroot
    have hq0 : c * s ^ 2 - 2 * A * s + D ^ 2 = 0 := by
      have hmul := hfac s
      rcases hroot with rfl | rfl
      · simp only [sub_self, mul_zero, zero_mul, mul_eq_zero] at hmul
        exact hmul.resolve_left hc.ne'
      · simp only [sub_self, mul_zero, mul_eq_zero] at hmul
        exact hmul.resolve_left hc.ne'
    have hd_z : dist ((s • v) +ᵥ t) z = α * s := by
      refine (sq_eq_sq₀ dist_nonneg (mul_nonneg hα₀.le hs)).mp ?_
      have hray := ray_apollonius_quad_eq (z := z) (t := t) (α := α) hv s
      linarith
    have hd_t : dist ((s • v) +ᵥ t) t = s := by
      rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hs, hv, mul_one]
    rw [mem_apollonius_iff hα₀.le hc.ne', hd_z, hd_t]
  refine ⟨hs₁_nonneg, hs₁₂, hmem_root s₁ hs₁_nonneg (Or.inl rfl),
    hmem_root s₂ hs₂_nonneg (Or.inr rfl), ?_⟩
  intro s hs
  rw [ray_mem_closedBall_apollonius_iff_quad_nonpos hα₀.le hα₁ hv hs, Set.mem_Icc]
  constructor
  · intro hq
    have hprod : c ^ 2 * (s - s₁) * (s - s₂) ≤ 0 := by
      rw [← hfac s]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le hq
    constructor
    · by_contra hlt₁
      push Not at hlt₁
      have hlt₂ : s < s₂ := lt_trans hlt₁ hs₁₂
      have hpos : 0 < c ^ 2 * (s - s₁) * (s - s₂) := by
        have hneg₁ : s - s₁ < 0 := sub_neg.mpr hlt₁
        have hneg₂ : s - s₂ < 0 := sub_neg.mpr hlt₂
        have hpos₁₂ : 0 < (s - s₁) * (s - s₂) := mul_pos_of_neg_of_neg hneg₁ hneg₂
        nlinarith [sq_pos_of_pos hc]
      linarith
    · by_contra hgt₂
      push Not at hgt₂
      have hgt₁ : s₁ < s := lt_trans hs₁₂ hgt₂
      have hpos : 0 < c ^ 2 * (s - s₁) * (s - s₂) := by
        have hpos₁ : 0 < s - s₁ := sub_pos.mpr hgt₁
        have hpos₂ : 0 < s - s₂ := sub_pos.mpr hgt₂
        nlinarith [sq_pos_of_pos hc, mul_pos hpos₁ hpos₂]
      linarith
  · rintro ⟨hs₁_le, hs_le₂⟩
    have hprod : c ^ 2 * (s - s₁) * (s - s₂) ≤ 0 := by
      have hnonneg₁ : 0 ≤ c ^ 2 * (s - s₁) := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs₁_le)
      exact mul_nonpos_of_nonneg_of_nonpos hnonneg₁ (sub_nonpos.mpr hs_le₂)
    have hcq : c * (c * s ^ 2 - 2 * A * s + D ^ 2) ≤ 0 := by rwa [hfac s]
    exact nonpos_of_mul_nonpos_right hcq hc

/-- Unique forward-ray interception characterization: for `0 < α < 1` and a unit vector `‖v‖ = 1`,
there exists a unique `s ≥ 0` on the forward ray entering the closed Apollonius ball if and only if
`⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t`. -/
theorem existsUnique_nonneg_ray_mem_closedBall_apollonius_iff {z t : P} {α : ℝ} {v : V}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hv : ‖v‖ = 1) :
    (∃! s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α)) ↔
      ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t := by
  constructor
  · intro hexu
    rcases hexu with ⟨s, hs, huniq⟩
    have hle : Real.sqrt (1 - α ^ 2) * dist z t ≤ ⟪z -ᵥ t, v⟫ :=
      (exists_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv).mp ⟨s, hs⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨hs₁, hs₁₂, -, -, hIcc⟩ := ray_mem_closedBall_apollonius_iff_mem_Icc hα₀ hα₁ hv hlt
      let c : ℝ := 1 - α ^ 2
      let δ : ℝ := Real.sqrt (⟪z -ᵥ t, v⟫ ^ 2 - c * dist z t ^ 2)
      let s₁ : ℝ := (⟪z -ᵥ t, v⟫ - δ) / c
      let s₂ : ℝ := (⟪z -ᵥ t, v⟫ + δ) / c
      have hs₂ : 0 ≤ s₂ := le_trans hs₁ hs₁₂.le
      have hm₁ : (s₁ • v) +ᵥ t ∈
          Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) :=
        (hIcc s₁ hs₁).mpr ⟨le_rfl, hs₁₂.le⟩
      have hm₂ : (s₂ • v) +ᵥ t ∈
          Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) :=
        (hIcc s₂ hs₂).mpr ⟨hs₁₂.le, le_rfl⟩
      have heq₁ : s₁ = s := huniq s₁ ⟨hs₁, hm₁⟩
      have heq₂ : s₂ = s := huniq s₂ ⟨hs₂, hm₂⟩
      exact False.elim (hs₁₂.ne (heq₁.trans heq₂.symm))
    · exact heq.symm
  · intro htan
    obtain ⟨hs₀, -, hd₀, huniq, -⟩ := ray_apollonius_tangent_spec hα₀ hα₁ hv htan
    let s₀ : ℝ := dist z t / Real.sqrt (1 - α ^ 2)
    have hmem₀ : (s₀ • v) +ᵥ t ∈
        Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) :=
      (ray_mem_closedBall_apollonius_iff hα₀.le hα₁ hv hs₀).mpr hd₀.le
    refine ⟨s₀, ⟨hs₀, hmem₀⟩, ?_⟩
    rintro s ⟨hs, hmem⟩
    exact huniq s hs ((ray_mem_closedBall_apollonius_iff hα₀.le hα₁ hv hs).mp hmem)

end ApolloniusGeneral

/-! ### Section 4: Planar Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Concrete planar benchmark on `EuclideanSpace ℝ (Fin 2)`: with `t = 0`, `z = (3, 4)`,
`z' = (4, 3)`, `α = 3 / 5`, and unit ray direction `v = (0, 1)`, the Apollonius circle of `(z, t)`
has center `(75 / 16, 25 / 4)` and radius `75 / 16`, meets the forward ray `s ↦ (s • v) +ᵥ t`
(`s ≥ 0`) at the unique parameter `s₀ = 25 / 4` where the focal right-angle identity holds, while
for `z' = (4, 3)` no `s ≥ 0` on the forward ray enters the closed Apollonius ball. -/
theorem planar_ray_apollonius_tangent_and_miss_witness :
    let t : EuclideanSpace ℝ (Fin 2) := 0
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let α : ℝ := 3 / 5
    z ≠ t ∧ z' ≠ t ∧ ‖v‖ = 1 ∧
      apolloniusCenter z t α = WithLp.toLp 2 ![75 / 16, 25 / 4] ∧
      apolloniusRadius z t α = 75 / 16 ∧
      (∃! s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α)) ∧
      (((25 / 4 : ℝ) • v) +ᵥ t) ∈ apollonius z t α ∧
      ⟪(((25 / 4 : ℝ) • v) +ᵥ t) -ᵥ z, t -ᵥ z⟫ = 0 ∧
      ¬ ∃ s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z' t α) (apolloniusRadius z' t α) := by
  let t : EuclideanSpace ℝ (Fin 2) := 0
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let α : ℝ := 3 / 5
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  have hzt : z ≠ t := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [z, t] at h0
  have hz't : z' ≠ t := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [z', t] at h0
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two]
  have hdist_z : dist z t = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [PiLp.zero_apply, dist_zero_right, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, t, z]
    norm_num
  have hdist_z' : dist z' t = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [PiLp.zero_apply, dist_zero_right, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, t, z']
    norm_num
  have hsqrt : Real.sqrt (1 - α ^ 2) = 4 / 5 := by
    have h1 : 1 - α ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num [α]
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hinner_z : ⟪z -ᵥ t, v⟫ = 4 := by
    rw [vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [z, t, v, dotProduct, Fin.sum_univ_two]
  have hinner_z' : ⟪z' -ᵥ t, v⟫ = 3 := by
    rw [vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [z', t, v, dotProduct, Fin.sum_univ_two]
  have htan : ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t := by
    rw [hinner_z, hsqrt, hdist_z]
    norm_num
  have hcenter : apolloniusCenter z t α = WithLp.toLp 2 ![75 / 16, 25 / 4] := by
    ext i
    rw [apolloniusCenter_def]
    fin_cases i
    · simp only [vsub_eq_sub, sub_zero, vadd_eq_add, Fin.zero_eta, Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
        α, z, t]
      norm_num
    · simp only [vsub_eq_sub, sub_zero, vadd_eq_add, Fin.mk_one, Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, α, z, t]
      norm_num
  have hradius : apolloniusRadius z t α = 75 / 16 := by
    rw [apolloniusRadius_of_nonneg_of_lt_one hα₀.le hα₁, hdist_z]
    norm_num [α]
  have hexu : ∃! s : ℝ, 0 ≤ s ∧
      (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) :=
    (existsUnique_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv).mpr htan
  obtain ⟨-, hmem_s₀, -, -, horth⟩ := ray_apollonius_tangent_spec hα₀ hα₁ hv htan
  have hs₀_eq : dist z t / Real.sqrt (1 - α ^ 2) = (25 / 4 : ℝ) := by
    rw [hdist_z, hsqrt]
    norm_num
  rw [hs₀_eq] at hmem_s₀ horth
  have hmiss : ¬ ∃ s : ℝ, 0 ≤ s ∧
      (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z' t α) (apolloniusRadius z' t α) := by
    rw [exists_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv, hsqrt, hdist_z', hinner_z']
    norm_num
  exact ⟨hzt, hz't, hv, hcenter, hradius, hexu, hmem_s₀, horth, hmiss⟩

end PlanarWitnesses

end Sphere

end EuclideanGeometry
