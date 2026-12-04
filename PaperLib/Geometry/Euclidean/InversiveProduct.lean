module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Power

import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Inversive Product of Spheres and Transformation Under Sphere Inversion

This module develops the inversive product of two spheres in real metric and inner product
spaces, together with its geometric interpretation at intersection points and its transformation
and invariance laws under sphere inversion, affine isometries, and positive homotheties.

## Main declarations

* `EuclideanGeometry.inversiveProduct`, `EuclideanGeometry.inversiveProduct_def`,
  `EuclideanGeometry.inversiveProduct_symm`, `EuclideanGeometry.inversiveProduct_self`:
  definition, symmetry, and unit self-product for spheres in a metric space.
* `EuclideanGeometry.inversiveProduct_eq_inner_of_mem_inter`,
  `EuclideanGeometry.inversiveProduct_eq_cos_angle_of_mem_inter`,
  `EuclideanGeometry.abs_inversiveProduct_le_one_of_mem_inter`,
  `EuclideanGeometry.inversiveProduct_eq_zero_iff_angle_eq_pi_div_two_of_mem_inter`:
  intersection-angle formulas and Cauchy--Schwarz bound `|I(s₁, s₂)| ≤ 1` for intersecting
  spheres.
* `EuclideanGeometry.Sphere.inversionImage`, `EuclideanGeometry.Sphere.inversionImage_def`,
  `EuclideanGeometry.Sphere.inversionImage_center`,
  `EuclideanGeometry.Sphere.inversionImage_radius`,
  `EuclideanGeometry.inversion_sq_dist_sub_sq_radius_eq`,
  `EuclideanGeometry.inversion_mem_inversionImage_iff`,
  `EuclideanGeometry.Sphere.power_inversionImage_center`,
  `EuclideanGeometry.Sphere.inversionImage_inversionImage`:
  explicit image of a sphere under inversion, quadratic power law, membership equivalence, and
  involutivity.
* `EuclideanGeometry.vsub_inversionImage_center_div_radius`,
  `EuclideanGeometry.vsub_inversionImage_center_div_radius_eq_fderiv`,
  `EuclideanGeometry.inner_fderiv_inversion_unit_eq`,
  `EuclideanGeometry.abs_inner_fderiv_inversion_unit_eq`:
  transformation of radial unit vectors and directional derivatives via hyperplane reflection and
  `fderiv ℝ (inversion p₀ ρ) x`.
* `EuclideanGeometry.inversiveProduct_inversionImage`,
  `EuclideanGeometry.abs_inversiveProduct_inversionImage`,
  `EuclideanGeometry.inversiveProduct_inversionImage_neg_of_inside_outside`,
  `EuclideanGeometry.inversiveProduct_affineIsometry`,
  `EuclideanGeometry.inversiveProduct_homothety`:
  signed and unsigned invariance of the inversive product under sphere inversion, affine
  isometries, and positive homotheties.
* `EuclideanGeometry.exists_orthogonal_spheres_inversiveProduct_witness`,
  `EuclideanGeometry.exists_inversiveProduct_inversionImage_sign_flip_witness`:
  non-degenerate concrete configurations in `EuclideanSpace ℝ (Fin 3)`.
-/

public section

open scoped RealInnerProductSpace

namespace EuclideanGeometry

section MetricSpace

variable {P : Type*} [MetricSpace P]

/-- The inversive product of two spheres `s₁` and `s₂`, defined as
`(s₁.radius ^ 2 + s₂.radius ^ 2 - dist s₁.center s₂.center ^ 2) / (2 * s₁.radius * s₂.radius)`.
When the spheres intersect and have positive radii, this equals the cosine of the angle between
the radial vectors from an intersection point to their centers. -/
noncomputable def inversiveProduct (s₁ s₂ : Sphere P) : ℝ :=
  (s₁.radius ^ 2 + s₂.radius ^ 2 - dist s₁.center s₂.center ^ 2) /
    (2 * s₁.radius * s₂.radius)

/-- Definitional unfolding of `EuclideanGeometry.inversiveProduct`. -/
theorem inversiveProduct_def (s₁ s₂ : Sphere P) :
    inversiveProduct s₁ s₂ =
      (s₁.radius ^ 2 + s₂.radius ^ 2 - dist s₁.center s₂.center ^ 2) /
        (2 * s₁.radius * s₂.radius) := by
  rfl

/-- The inversive product is symmetric in the two spheres. -/
theorem inversiveProduct_symm (s₁ s₂ : Sphere P) :
    inversiveProduct s₁ s₂ = inversiveProduct s₂ s₁ := by
  simp only [inversiveProduct_def, dist_comm s₁.center s₂.center]
  ring

/-- The inversive product of a sphere of nonzero radius with itself equals `1`. -/
@[simp]
theorem inversiveProduct_self {s : Sphere P} (hr : s.radius ≠ 0) :
    inversiveProduct s s = 1 := by
  rw [inversiveProduct_def, dist_self]
  field_simp
  ring

private theorem ne_of_mem_of_power_ne_zero {s : Sphere P} {p₀ x : P}
    (hx : x ∈ s) (hp : s.power p₀ ≠ 0) : x ≠ p₀ := by
  rintro rfl
  apply hp
  rw [Sphere.power, mem_sphere.mp hx, sub_self]

end MetricSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem abs_div_eq_sign {a : ℝ} (ha : a ≠ 0) : |a| / a = Real.sign a := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · rw [abs_of_neg hn, neg_div, div_self hn.ne, Real.sign_of_neg hn]
  · exact (ha rfl).elim
  · rw [abs_of_pos hp, div_self hp.ne', Real.sign_of_pos hp]

private theorem abs_sign_of_ne_zero {a : ℝ} (ha : a ≠ 0) : |Real.sign a| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero a ha with h | h <;> simp [h]

private theorem dist_div_sq_smul_fderiv_inversion {p₀ x : V} {ρ : ℝ}
    (hx : x ≠ p₀) (hρ : ρ ≠ 0) (w : V) :
    (dist x p₀ / ρ) ^ 2 • fderiv ℝ (inversion p₀ ρ) x w =
      (ℝ ∙ (x - p₀))ᗮ.reflection w := by
  rw [fderiv_inversion, smul_apply, smul_smul]
  have hdist : dist x p₀ ≠ 0 := dist_ne_zero.mpr hx
  have hmul : (dist x p₀ / ρ) ^ 2 * (ρ / dist x p₀) ^ 2 = 1 := by
    field_simp
  rw [hmul, one_smul]
  rfl

/-- At any common point `x` of two spheres `s₁` and `s₂` of nonzero radii, the inversive product
equals the normalized inner product `⟪s₁.center - x, s₂.center - x⟫ / (s₁.radius * s₂.radius)`. -/
theorem inversiveProduct_eq_inner_of_mem_inter {s₁ s₂ : Sphere V} {x : V}
    (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    inversiveProduct s₁ s₂ =
      ⟪s₁.center - x, s₂.center - x⟫ / (s₁.radius * s₂.radius) := by
  have h₁ : ‖s₁.center - x‖ = s₁.radius := by
    rw [← dist_eq_norm]
    exact mem_sphere'.mp hx₁
  have h₂ : ‖s₂.center - x‖ = s₂.radius := by
    rw [← dist_eq_norm]
    exact mem_sphere'.mp hx₂
  have hdist : dist s₁.center s₂.center ^ 2 =
      s₁.radius ^ 2 - 2 * ⟪s₁.center - x, s₂.center - x⟫ + s₂.radius ^ 2 := by
    rw [dist_eq_norm, show s₁.center - s₂.center = (s₁.center - x) - (s₂.center - x) by abel,
      norm_sub_sq_real, h₁, h₂]
  rw [inversiveProduct_def, hdist]
  field_simp
  ring

/-- At any common point `x` of two spheres `s₁` and `s₂` of positive radii, the inversive product
equals the cosine of the angle between `s₁.center - x` and `s₂.center - x`. -/
theorem inversiveProduct_eq_cos_angle_of_mem_inter {s₁ s₂ : Sphere V} {x : V}
    (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) (hr₁ : 0 < s₁.radius) (hr₂ : 0 < s₂.radius) :
    inversiveProduct s₁ s₂ =
      Real.cos (InnerProductGeometry.angle (s₁.center - x) (s₂.center - x)) := by
  rw [inversiveProduct_eq_inner_of_mem_inter hx₁ hx₂ hr₁.ne' hr₂.ne',
    InnerProductGeometry.cos_angle, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere'.mp hx₁, mem_sphere'.mp hx₂]

/-- Whenever two spheres of positive radii intersect, their inversive product has absolute value
at most `1`. -/
theorem abs_inversiveProduct_le_one_of_mem_inter {s₁ s₂ : Sphere V} {x : V}
    (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) (hr₁ : 0 < s₁.radius) (hr₂ : 0 < s₂.radius) :
    |inversiveProduct s₁ s₂| ≤ 1 := by
  rw [inversiveProduct_eq_cos_angle_of_mem_inter hx₁ hx₂ hr₁ hr₂]
  exact Real.abs_cos_le_one _

/-- Two intersecting spheres of positive radii have inversive product zero if and only if the
radial vectors at an intersection point are orthogonal (make angle `π / 2`). -/
theorem inversiveProduct_eq_zero_iff_angle_eq_pi_div_two_of_mem_inter {s₁ s₂ : Sphere V} {x : V}
    (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) (hr₁ : 0 < s₁.radius) (hr₂ : 0 < s₂.radius) :
    inversiveProduct s₁ s₂ = 0 ↔
      InnerProductGeometry.angle (s₁.center - x) (s₂.center - x) = Real.pi / 2 := by
  rw [inversiveProduct_eq_cos_angle_of_mem_inter hx₁ hx₂ hr₁ hr₂,
    InnerProductGeometry.cos_eq_zero_iff_angle_eq_pi_div_two]

namespace Sphere

/-- Image sphere of `s` under inversion centered at `p₀` with radius `ρ`, defined whenever
`s.power p₀ ≠ 0` by `center = p₀ + (ρ ^ 2 / s.power p₀) • (s.center - p₀)` and
`radius = (ρ ^ 2 / |s.power p₀|) * s.radius`. -/
noncomputable def inversionImage (s : Sphere V) (p₀ : V) (ρ : ℝ) : Sphere V :=
  ⟨p₀ + (ρ ^ 2 / s.power p₀) • (s.center - p₀), (ρ ^ 2 / |s.power p₀|) * s.radius⟩

/-- Definitional unfolding of `EuclideanGeometry.Sphere.inversionImage`. -/
theorem inversionImage_def (s : Sphere V) (p₀ : V) (ρ : ℝ) :
    s.inversionImage p₀ ρ =
      ⟨p₀ + (ρ ^ 2 / s.power p₀) • (s.center - p₀), (ρ ^ 2 / |s.power p₀|) * s.radius⟩ := by
  rfl

/-- Center of the inversion image `s.inversionImage p₀ ρ`. -/
@[simp, grind =]
theorem inversionImage_center (s : Sphere V) (p₀ : V) (ρ : ℝ) :
    (s.inversionImage p₀ ρ).center = p₀ + (ρ ^ 2 / s.power p₀) • (s.center - p₀) := by
  rfl

/-- Radius of the inversion image `s.inversionImage p₀ ρ`. -/
@[simp, grind =]
theorem inversionImage_radius (s : Sphere V) (p₀ : V) (ρ : ℝ) :
    (s.inversionImage p₀ ρ).radius = (ρ ^ 2 / |s.power p₀|) * s.radius := by
  rfl

/-- Power of the inversion center `p₀` with respect to `s.inversionImage p₀ ρ`. -/
theorem power_inversionImage_center (s : Sphere V) (p₀ : V) (ρ : ℝ) :
    (s.inversionImage p₀ ρ).power p₀ = ρ ^ 4 / s.power p₀ := by
  rw [Sphere.power, inversionImage_center, inversionImage_radius, dist_eq_norm,
    show p₀ - (p₀ + (ρ ^ 2 / s.power p₀) • (s.center - p₀)) =
      (-(ρ ^ 2 / s.power p₀)) • (s.center - p₀) by rw [neg_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow,
    ← dist_eq_norm, dist_comm s.center p₀]
  simp only [mul_pow, div_pow, sq_abs]
  have hp_def : dist p₀ s.center ^ 2 = s.power p₀ + s.radius ^ 2 := by
    rw [Sphere.power]
    ring
  rw [hp_def]
  by_cases hp : s.power p₀ = 0
  · simp [hp]
  · field_simp
    ring

/-- Inversion of a sphere is involutive whenever `ρ ≠ 0` and `s.power p₀ ≠ 0`. -/
theorem inversionImage_inversionImage (s : Sphere V) (p₀ : V) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp : s.power p₀ ≠ 0) :
    (s.inversionImage p₀ ρ).inversionImage p₀ ρ = s := by
  have hp' : (s.inversionImage p₀ ρ).power p₀ = ρ ^ 4 / s.power p₀ :=
    s.power_inversionImage_center p₀ ρ
  ext
  · simp only [inversionImage_center, hp', add_sub_cancel_left, smul_smul]
    have hcoeff : ρ ^ 2 / (ρ ^ 4 / s.power p₀) * (ρ ^ 2 / s.power p₀) = 1 := by
      field_simp
    rw [hcoeff, one_smul]
    abel
  · have habs4 : |ρ ^ 4| = ρ ^ 4 := abs_of_nonneg (by positivity)
    have habs : |s.power p₀| ≠ 0 := abs_ne_zero.mpr hp
    simp only [inversionImage_radius, hp', abs_div, habs4]
    field_simp

end Sphere

/-- Quadratic power transformation identity for a point `y ≠ p₀` under inversion in `(p₀, ρ)`
with respect to a sphere `s` satisfying `s.power p₀ ≠ 0`. -/
theorem inversion_sq_dist_sub_sq_radius_eq {s : Sphere V} {p₀ y : V} (ρ : ℝ)
    (hy : y ≠ p₀) (hp : s.power p₀ ≠ 0) :
    dist (inversion p₀ ρ y) (s.inversionImage p₀ ρ).center ^ 2 -
        (s.inversionImage p₀ ρ).radius ^ 2 =
      (ρ ^ 4 / (s.power p₀ * dist y p₀ ^ 2)) * (dist y s.center ^ 2 - s.radius ^ 2) := by
  let u : V := y - p₀
  let v : V := s.center - p₀
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  have hdist_u : dist y p₀ = ‖u‖ := dist_eq_norm y p₀
  have hinv : inversion p₀ ρ y = p₀ + (ρ / ‖u‖) ^ 2 • u := by
    have hvsub := inversion_vsub_center p₀ ρ y
    simp only [vsub_eq_sub] at hvsub
    calc
      inversion p₀ ρ y = p₀ + (inversion p₀ ρ y - p₀) := by abel
      _ = p₀ + (ρ / ‖u‖) ^ 2 • u := by rw [hvsub, hdist_u]
  have hdiff : inversion p₀ ρ y - (s.inversionImage p₀ ρ).center =
      (ρ / ‖u‖) ^ 2 • u - (ρ ^ 2 / s.power p₀) • v := by
    rw [hinv, Sphere.inversionImage_center]
    abel
  have hv_sq : ‖v‖ ^ 2 = s.power p₀ + s.radius ^ 2 := by
    rw [← dist_eq_norm, dist_comm s.center p₀, Sphere.power]
    ring
  have hy_sq : dist y s.center ^ 2 - s.radius ^ 2 =
      ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + s.power p₀ := by
    rw [dist_eq_norm, show y - s.center = u - v by dsimp [u, v]; abel,
      norm_sub_sq_real, hv_sq]
    ring
  rw [dist_eq_norm, hdiff, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
    Sphere.inversionImage_radius, hdist_u, hy_sq]
  simp only [mul_pow, div_pow, sq_abs]
  rw [hv_sq]
  field_simp
  ring

/-- A point `y` lies on `s` if and only if its inversion `inversion p₀ ρ y` lies on
`s.inversionImage p₀ ρ`, assuming `ρ ≠ 0`, `s.power p₀ ≠ 0`, and `0 ≤ s.radius`. -/
theorem inversion_mem_inversionImage_iff {s : Sphere V} {p₀ y : V} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp : s.power p₀ ≠ 0) (hr : 0 ≤ s.radius) :
    inversion p₀ ρ y ∈ s.inversionImage p₀ ρ ↔ y ∈ s := by
  have hr' : 0 ≤ (s.inversionImage p₀ ρ).radius := by
    rw [Sphere.inversionImage_radius]
    positivity
  by_cases hy : y = p₀
  · rw [hy]
    have hp₀_not_mem : p₀ ∉ s := fun hmem ↦ hp ((s.power_eq_zero_iff_mem_sphere hr).mpr hmem)
    have hinv_p₀ : inversion p₀ ρ p₀ = p₀ := inversion_self p₀ ρ
    have hnot_mem' : p₀ ∉ s.inversionImage p₀ ρ := by
      intro hmem
      rw [mem_sphere', Sphere.inversionImage_center, Sphere.inversionImage_radius,
        dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
        sq_abs, ← dist_eq_norm, dist_comm s.center p₀] at hmem
      have hfac : ρ ^ 2 / |s.power p₀| ≠ 0 := div_ne_zero (pow_ne_zero 2 hρ) (abs_ne_zero.mpr hp)
      have hdist : dist p₀ s.center = s.radius := mul_left_cancel₀ hfac hmem
      exact hp₀_not_mem (mem_sphere.mpr hdist)
    rw [hinv_p₀]
    exact iff_of_false hnot_mem' hp₀_not_mem
  · rw [← Sphere.power_eq_zero_iff_mem_sphere hr', ← Sphere.power_eq_zero_iff_mem_sphere hr,
      Sphere.power, Sphere.power, inversion_sq_dist_sub_sq_radius_eq ρ hy hp]
    have hpref : ρ ^ 4 / (s.power p₀ * dist y p₀ ^ 2) ≠ 0 := by
      refine div_ne_zero (pow_ne_zero 4 hρ) (mul_ne_zero hp ?_)
      exact pow_ne_zero 2 (dist_ne_zero.mpr hy)
    simp [hpref]

/-- Transformation of the inward unit normal vector at `x ∈ s` under inversion: dividing the
radial vector `(s.inversionImage p₀ ρ).center - inversion p₀ ρ x` by the image radius yields
`Real.sign (s.power p₀)` times the reflection of the original unit normal across the hyperplane
`(ℝ ∙ (x - p₀))ᗮ`. -/
theorem vsub_inversionImage_center_div_radius {s : Sphere V} {p₀ x : V} {ρ : ℝ}
    (hx : x ∈ s) (hp : s.power p₀ ≠ 0) (hρ : ρ ≠ 0) (hr : 0 < s.radius) :
    (s.inversionImage p₀ ρ).radius⁻¹ • ((s.inversionImage p₀ ρ).center - inversion p₀ ρ x) =
      Real.sign (s.power p₀) •
        ((ℝ ∙ (x - p₀))ᗮ.reflection (s.radius⁻¹ • (s.center - x))) := by
  let u : V := x - p₀
  let v : V := s.center - p₀
  have hxne : x ≠ p₀ := ne_of_mem_of_power_ne_zero hx hp
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxne)
  have hdist_u : dist x p₀ = ‖u‖ := dist_eq_norm x p₀
  have hv_sq : ‖v‖ ^ 2 = s.power p₀ + s.radius ^ 2 := by
    rw [← dist_eq_norm, dist_comm s.center p₀, Sphere.power]
    ring
  have hinner_uv : 2 * ⟪u, v⟫ = ‖u‖ ^ 2 + s.power p₀ := by
    have hxs : ‖u - v‖ ^ 2 = s.radius ^ 2 := by
      rw [show u - v = x - s.center by dsimp [u, v]; abel, ← dist_eq_norm, mem_sphere.mp hx]
    rw [norm_sub_sq_real, hv_sq] at hxs
    linarith
  have hinner_ucx : 2 * ⟪u, s.center - x⟫ = s.power p₀ - ‖u‖ ^ 2 := by
    have hcx : s.center - x = v - u := by dsimp [u, v]; abel
    rw [hcx, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hrefl : (ℝ ∙ u)ᗮ.reflection (s.center - x) = v - (s.power p₀ / ‖u‖ ^ 2) • u := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hcoeff : 2 * (⟪u, s.center - x⟫ / ‖u‖ ^ 2) = s.power p₀ / ‖u‖ ^ 2 - 1 := by
      have h2 : 2 * (⟪u, s.center - x⟫ / ‖u‖ ^ 2) = (2 * ⟪u, s.center - x⟫) / ‖u‖ ^ 2 := by ring
      rw [h2, hinner_ucx]
      field_simp
    calc
      -(2 • (⟪u, s.center - x⟫ / ‖u‖ ^ 2) • u - (s.center - x))
          = (s.center - x) - (2 * (⟪u, s.center - x⟫ / ‖u‖ ^ 2)) • u := by
            rw [two_smul, ← add_smul, ← two_mul, neg_sub]
      _ = (v - u) - (s.power p₀ / ‖u‖ ^ 2 - 1) • u := by
            rw [hcoeff, show s.center - x = v - u by dsimp [u, v]; abel]
      _ = v - (s.power p₀ / ‖u‖ ^ 2) • u := by
            rw [sub_smul, one_smul]
            abel
  have hinv : inversion p₀ ρ x = p₀ + (ρ / ‖u‖) ^ 2 • u := by
    have hvsub := inversion_vsub_center p₀ ρ x
    simp only [vsub_eq_sub] at hvsub
    calc
      inversion p₀ ρ x = p₀ + (inversion p₀ ρ x - p₀) := by abel
      _ = p₀ + (ρ / ‖u‖) ^ 2 • u := by rw [hvsub, hdist_u]
  have hrad_diff : (s.inversionImage p₀ ρ).center - inversion p₀ ρ x =
      (ρ ^ 2 / s.power p₀) • (v - (s.power p₀ / ‖u‖ ^ 2) • u) := by
    have hc : (ρ ^ 2 / s.power p₀) * (s.power p₀ / ‖u‖ ^ 2) = (ρ / ‖u‖) ^ 2 := by
      field_simp
    symm
    rw [smul_sub, smul_smul, hc, Sphere.inversionImage_center, hinv]
    dsimp [u, v]
    abel
  have hscalar : ((s.inversionImage p₀ ρ).radius)⁻¹ * (ρ ^ 2 / s.power p₀) =
      Real.sign (s.power p₀) * s.radius⁻¹ := by
    rw [Sphere.inversionImage_radius, ← abs_div_eq_sign hp]
    have habs : |s.power p₀| ≠ 0 := abs_ne_zero.mpr hp
    have hrne : s.radius ≠ 0 := hr.ne'
    field_simp
  rw [hrad_diff, smul_smul, hscalar, LinearIsometryEquiv.map_smul, hrefl, smul_smul,
    mul_comm (Real.sign (s.power p₀)) s.radius⁻¹]

/-- Fréchet-derivative form of `vsub_inversionImage_center_div_radius`: the image unit normal
vector equals `Real.sign (s.power p₀) * (dist x p₀ / ρ) ^ 2` applied to the pushforward of the
original unit normal under `fderiv ℝ (inversion p₀ ρ) x`. -/
theorem vsub_inversionImage_center_div_radius_eq_fderiv {s : Sphere V} {p₀ x : V} {ρ : ℝ}
    (hx : x ∈ s) (hp : s.power p₀ ≠ 0) (hρ : ρ ≠ 0) (hr : 0 < s.radius) :
    (s.inversionImage p₀ ρ).radius⁻¹ • ((s.inversionImage p₀ ρ).center - inversion p₀ ρ x) =
      (Real.sign (s.power p₀) * (dist x p₀ / ρ) ^ 2) •
        fderiv ℝ (inversion p₀ ρ) x (s.radius⁻¹ • (s.center - x)) := by
  rw [vsub_inversionImage_center_div_radius hx hp hρ hr, mul_smul,
    dist_div_sq_smul_fderiv_inversion (ne_of_mem_of_power_ne_zero hx hp) hρ]

/-- Normalized pushforward of a vector `u` under `fderiv ℝ (inversion p₀ ρ) x` preserves inner
products with the radial unit normal up to `Real.sign (s.power p₀)`. -/
theorem inner_fderiv_inversion_unit_eq {s : Sphere V} {p₀ x : V} {ρ : ℝ}
    (hx : x ∈ s) (hp : s.power p₀ ≠ 0) (hρ : ρ ≠ 0) (hr : 0 < s.radius) (u : V) :
    ⟪(dist x p₀ / ρ) ^ 2 • fderiv ℝ (inversion p₀ ρ) x u,
        (s.inversionImage p₀ ρ).radius⁻¹ •
          ((s.inversionImage p₀ ρ).center - inversion p₀ ρ x)⟫ =
      Real.sign (s.power p₀) * ⟪u, s.radius⁻¹ • (s.center - x)⟫ := by
  rw [vsub_inversionImage_center_div_radius hx hp hρ hr,
    dist_div_sq_smul_fderiv_inversion (ne_of_mem_of_power_ne_zero hx hp) hρ,
    real_inner_smul_right, LinearIsometryEquiv.inner_map_map]

/-- Absolute value of the inner product between the normalized Fréchet-derivative pushforward of
`u` and the image sphere's radial unit normal is preserved under inversion. -/
theorem abs_inner_fderiv_inversion_unit_eq {s : Sphere V} {p₀ x : V} {ρ : ℝ}
    (hx : x ∈ s) (hp : s.power p₀ ≠ 0) (hρ : ρ ≠ 0) (hr : 0 < s.radius) (u : V) :
    |⟪(dist x p₀ / ρ) ^ 2 • fderiv ℝ (inversion p₀ ρ) x u,
        (s.inversionImage p₀ ρ).radius⁻¹ •
          ((s.inversionImage p₀ ρ).center - inversion p₀ ρ x)⟫| =
      |⟪u, s.radius⁻¹ • (s.center - x)⟫| := by
  rw [inner_fderiv_inversion_unit_eq hx hp hρ hr u, abs_mul, abs_sign_of_ne_zero hp, one_mul]

/-- Transformation of the inversive product under sphere inversion: inverting both spheres
multiplies `inversiveProduct s₁ s₂` by `Real.sign (s₁.power p₀) * Real.sign (s₂.power p₀)`. -/
theorem inversiveProduct_inversionImage (s₁ s₂ : Sphere V) (p₀ : V) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp₁ : s₁.power p₀ ≠ 0) (hp₂ : s₂.power p₀ ≠ 0)
    (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    inversiveProduct (s₁.inversionImage p₀ ρ) (s₂.inversionImage p₀ ρ) =
      Real.sign (s₁.power p₀) * Real.sign (s₂.power p₀) * inversiveProduct s₁ s₂ := by
  let v₁ : V := s₁.center - p₀
  let v₂ : V := s₂.center - p₀
  have hv₁ : ‖v₁‖ ^ 2 = s₁.power p₀ + s₁.radius ^ 2 := by
    rw [← dist_eq_norm, dist_comm s₁.center p₀, Sphere.power]
    ring
  have hv₂ : ‖v₂‖ ^ 2 = s₂.power p₀ + s₂.radius ^ 2 := by
    rw [← dist_eq_norm, dist_comm s₂.center p₀, Sphere.power]
    ring
  have hdist₁₂ : dist s₁.center s₂.center ^ 2 =
      s₁.power p₀ + s₁.radius ^ 2 - 2 * ⟪v₁, v₂⟫ + (s₂.power p₀ + s₂.radius ^ 2) := by
    rw [dist_eq_norm, show s₁.center - s₂.center = v₁ - v₂ by dsimp [v₁, v₂]; abel,
      norm_sub_sq_real, hv₁, hv₂]
  have hdist_img : dist (s₁.inversionImage p₀ ρ).center (s₂.inversionImage p₀ ρ).center ^ 2 =
      (ρ ^ 2 / s₁.power p₀) ^ 2 * (s₁.power p₀ + s₁.radius ^ 2) -
        2 * ((ρ ^ 2 / s₁.power p₀) * (ρ ^ 2 / s₂.power p₀)) * ⟪v₁, v₂⟫ +
        (ρ ^ 2 / s₂.power p₀) ^ 2 * (s₂.power p₀ + s₂.radius ^ 2) := by
    rw [Sphere.inversionImage_center, Sphere.inversionImage_center, dist_eq_norm,
      show (p₀ + (ρ ^ 2 / s₁.power p₀) • v₁) - (p₀ + (ρ ^ 2 / s₂.power p₀) • v₂) =
        (ρ ^ 2 / s₁.power p₀) • v₁ - (ρ ^ 2 / s₂.power p₀) • v₂ by abel,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, hv₁, hv₂]
    simp only [sq_abs]
    ring
  rw [inversiveProduct_def, inversiveProduct_def, Sphere.inversionImage_radius,
    Sphere.inversionImage_radius, hdist_img, hdist₁₂, mul_pow, mul_pow, div_pow, div_pow,
    ← abs_div_eq_sign hp₁, ← abs_div_eq_sign hp₂]
  simp only [sq_abs]
  have habs₁ : |s₁.power p₀| ≠ 0 := abs_ne_zero.mpr hp₁
  have habs₂ : |s₂.power p₀| ≠ 0 := abs_ne_zero.mpr hp₂
  field_simp
  ring

/-- The absolute value of the inversive product is invariant under sphere inversion. -/
theorem abs_inversiveProduct_inversionImage (s₁ s₂ : Sphere V) (p₀ : V) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp₁ : s₁.power p₀ ≠ 0) (hp₂ : s₂.power p₀ ≠ 0)
    (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    |inversiveProduct (s₁.inversionImage p₀ ρ) (s₂.inversionImage p₀ ρ)| =
      |inversiveProduct s₁ s₂| := by
  rw [inversiveProduct_inversionImage s₁ s₂ p₀ hρ hp₁ hp₂ hr₁ hr₂, abs_mul, abs_mul,
    abs_sign_of_ne_zero hp₁, abs_sign_of_ne_zero hp₂, one_mul, one_mul]

/-- When the inversion center `p₀` lies strictly inside `s₁` and strictly outside `s₂`, sphere
inversion negates the inversive product. -/
theorem inversiveProduct_inversionImage_neg_of_inside_outside {s₁ s₂ : Sphere V} {p₀ : V} {ρ : ℝ}
    (h₁ : dist p₀ s₁.center < s₁.radius) (h₂ : s₂.radius < dist p₀ s₂.center)
    (hr₂ : 0 < s₂.radius) (hρ : ρ ≠ 0) :
    inversiveProduct (s₁.inversionImage p₀ ρ) (s₂.inversionImage p₀ ρ) =
      -inversiveProduct s₁ s₂ := by
  have hr₁ : 0 < s₁.radius := dist_nonneg.trans_lt h₁
  have hp₁ : s₁.power p₀ < 0 := (s₁.power_neg_iff_dist_center_lt_radius hr₁.le).mpr h₁
  have hp₂ : 0 < s₂.power p₀ := (s₂.power_pos_iff_radius_lt_dist_center hr₂.le).mpr h₂
  rw [inversiveProduct_inversionImage s₁ s₂ p₀ hρ hp₁.ne hp₂.ne' hr₁.ne' hr₂.ne',
    Real.sign_of_neg hp₁, Real.sign_of_pos hp₂]
  ring

/-- The inversive product is invariant under any affine isometry `f : V →ᵃⁱ[ℝ] W`. -/
theorem inversiveProduct_affineIsometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (f : V →ᵃⁱ[ℝ] W) (s₁ s₂ : Sphere V) :
    inversiveProduct ⟨f s₁.center, s₁.radius⟩ ⟨f s₂.center, s₂.radius⟩ =
      inversiveProduct s₁ s₂ := by
  simp only [inversiveProduct_def, f.dist_map]

/-- The inversive product is invariant under any positive homothety `x ↦ c • x + b` (`0 < c`). -/
theorem inversiveProduct_homothety (s₁ s₂ : Sphere V) {c : ℝ} (hc : 0 < c) (b : V) :
    inversiveProduct ⟨c • s₁.center + b, c * s₁.radius⟩
        ⟨c • s₂.center + b, c * s₂.radius⟩ =
      inversiveProduct s₁ s₂ := by
  have hdist : dist (c • s₁.center + b) (c • s₂.center + b) = c * dist s₁.center s₂.center := by
    rw [dist_eq_norm, show (c • s₁.center + b) - (c • s₂.center + b) =
      c • (s₁.center - s₂.center) by rw [smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← dist_eq_norm]
  rw [inversiveProduct_def, inversiveProduct_def, hdist]
  have hcne : c ≠ 0 := hc.ne'
  field_simp

end InnerProductSpace

section Witnesses

/-- Non-degenerate orthogonal spheres witness in `EuclideanSpace ℝ (Fin 3)`: two intersecting
spheres of positive radii `3` and `4` at distance `5` have inversive product `0` and intersect
orthogonally at `(9 / 5, 12 / 5, 0)`. -/
theorem exists_orthogonal_spheres_inversiveProduct_witness :
    ∃ (s₁ s₂ : Sphere (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)),
      0 < s₁.radius ∧ 0 < s₂.radius ∧ s₁.center ≠ s₂.center ∧
        x ∈ s₁ ∧ x ∈ s₂ ∧ inversiveProduct s₁ s₂ = 0 ∧
        InnerProductGeometry.angle (s₁.center - x) (s₂.center - x) = Real.pi / 2 := by
  let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 0, 0], 3⟩
  let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![5, 0, 0], 4⟩
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![9 / 5, 12 / 5, 0]
  have hne : s₁.center ≠ s₂.center := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h
    simp [s₁, s₂] at h0
  have hx₁ : x ∈ s₁ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      EuclideanSpace.dist_sq_eq]
    simp [s₁, x, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hx₂ : x ∈ s₂ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      EuclideanSpace.dist_sq_eq]
    simp [s₂, x, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hdist : dist s₁.center s₂.center ^ 2 = 25 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [s₁, s₂, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hip : inversiveProduct s₁ s₂ = 0 := by
    rw [inversiveProduct_def, hdist]
    norm_num [s₁, s₂]
  have hang : InnerProductGeometry.angle (s₁.center - x) (s₂.center - x) = Real.pi / 2 :=
    (inversiveProduct_eq_zero_iff_angle_eq_pi_div_two_of_mem_inter hx₁ hx₂
      (by norm_num [s₁]) (by norm_num [s₂])).mp hip
  exact ⟨s₁, s₂, x, by norm_num [s₁], by norm_num [s₂], hne, hx₁, hx₂, hip, hang⟩

/-- Non-degenerate sign-flipping inversion witness in `EuclideanSpace ℝ (Fin 3)`: for two
intersecting spheres of radius `5` at `(0, 0, 0)` and `(6, 0, 0)` and inversion center
`p₀ = (0, 3, 0)` lying strictly inside `s₁` and strictly outside `s₂`, the inversive product
is nonzero (`7 / 25`) and is negated under inversion while preserving the common intersection
point `(3, 4, 0)`. -/
theorem exists_inversiveProduct_inversionImage_sign_flip_witness :
    ∃ (s₁ s₂ : Sphere (EuclideanSpace ℝ (Fin 3)))
      (p₀ x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ),
      0 < s₁.radius ∧ 0 < s₂.radius ∧ s₁.center ≠ s₂.center ∧ ρ ≠ 0 ∧
        dist p₀ s₁.center < s₁.radius ∧ s₂.radius < dist p₀ s₂.center ∧
        x ∈ s₁ ∧ x ∈ s₂ ∧
        inversiveProduct s₁ s₂ ≠ 0 ∧
        inversiveProduct (s₁.inversionImage p₀ ρ) (s₂.inversionImage p₀ ρ) =
          -inversiveProduct s₁ s₂ ∧
        inversion p₀ ρ x ∈ s₁.inversionImage p₀ ρ ∧
        inversion p₀ ρ x ∈ s₂.inversionImage p₀ ρ := by
  let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 0, 0], 5⟩
  let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![6, 0, 0], 5⟩
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 0]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 0]
  have hne : s₁.center ≠ s₂.center := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h
    simp [s₁, s₂] at h0
  have h₁ : dist p₀ s₁.center < s₁.radius := by
    rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.dist_sq_eq]
    simp [s₁, p₀, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have h₂ : s₂.radius < dist p₀ s₂.center := by
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 5) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp [s₂, p₀, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hx₁ : x ∈ s₁ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5),
      EuclideanSpace.dist_sq_eq]
    simp [s₁, x, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hx₂ : x ∈ s₂ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5),
      EuclideanSpace.dist_sq_eq]
    simp [s₂, x, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hdist : dist s₁.center s₂.center ^ 2 = 36 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [s₁, s₂, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hip : inversiveProduct s₁ s₂ ≠ 0 := by
    rw [inversiveProduct_def, hdist]
    norm_num [s₁, s₂]
  have hflip : inversiveProduct (s₁.inversionImage p₀ 1) (s₂.inversionImage p₀ 1) =
      -inversiveProduct s₁ s₂ :=
    inversiveProduct_inversionImage_neg_of_inside_outside h₁ h₂ (by norm_num [s₂]) one_ne_zero
  have hp₁ : s₁.power p₀ ≠ 0 :=
    ((s₁.power_neg_iff_dist_center_lt_radius (by norm_num [s₁])).mpr h₁).ne
  have hp₂ : s₂.power p₀ ≠ 0 :=
    ((s₂.power_pos_iff_radius_lt_dist_center (by norm_num [s₂])).mpr h₂).ne'
  have himg₁ : inversion p₀ 1 x ∈ s₁.inversionImage p₀ 1 :=
    (inversion_mem_inversionImage_iff one_ne_zero hp₁ (by norm_num [s₁])).mpr hx₁
  have himg₂ : inversion p₀ 1 x ∈ s₂.inversionImage p₀ 1 :=
    (inversion_mem_inversionImage_iff one_ne_zero hp₂ (by norm_num [s₂])).mpr hx₂
  exact ⟨s₁, s₂, p₀, x, 1, by norm_num [s₁], by norm_num [s₂], hne, one_ne_zero,
    h₁, h₂, hx₁, hx₂, hip, hflip, himg₁, himg₂⟩

end Witnesses

end EuclideanGeometry
