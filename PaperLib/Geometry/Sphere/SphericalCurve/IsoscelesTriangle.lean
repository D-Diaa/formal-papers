module

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Geometry.Sphere.Triangle
public import PaperLib.Geometry.Sphere.TriangleScaling

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Spherical Isosceles Triangles, Radius-`K⁻¹` Scaling, and Excess Asymptotics

Existence, uniqueness, orientation dichotomy, radius-`K⁻¹` scaling, spherical excess formula,
continuity, and small-base asymptotics for spherical isosceles triangles on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹`.

## Main declarations

All definitions and theorems below live in namespace `PaperLib.InnerProductGeometry`:

- Leg & realizability: `isoscelesSphericalLeg`, `isoscelesSphericalLeg_def`,
  `isoscelesSphericalLeg_zero_left`, `isoscelesSphericalLeg_self`, `sin_isoscelesSphericalLeg`,
  `cos_isoscelesSphericalLeg`, `isoscelesSphericalLeg_pos`, `isoscelesSphericalLeg_lt_pi_div_two`,
  `isSphericalTriangleSides_isoscelesSphericalLeg`, `sphericalTriangleAngle_isoscelesSphericalLeg`.
- Unit-sphere apices & characterization: `isoscelesSphericalApexPos`,
  `isoscelesSphericalApexPos_def`, `isoscelesSphericalApexNeg`, `isoscelesSphericalApexNeg_def`,
  `coe_isoscelesSphericalApexPos`, `coe_isoscelesSphericalApexNeg`,
  `isoscelesSphericalApexPos_tripleProd_pos`, `isoscelesSphericalApexNeg_tripleProd_eq`,
  `isoscelesSphericalApexPos_ne_neg`, `isoscelesSphericalApex_spec`,
  `eq_isoscelesSphericalApexPos_or_neg`, `not_exists_isoscelesSphericalApex_of_lt`,
  `exists_isoscelesSphericalApex_unit_iff`.
- Radius-`K⁻¹` bridge: `sphericalAngle_unitSphereRadial_symm`,
  `exists_two_isoscelesSphericalApex_sphere`, `not_exists_isoscelesSphericalApex_sphere_of_lt`,
  `exists_isoscelesSphericalApex_iff`.
- Excess & asymptotics: `isoscelesSphericalExcess`, `isoscelesSphericalExcess_def`,
  `isoscelesSphericalExcess_self`, `isoscelesSphericalExcess_zero_left`,
  `sphericalExcess_eq_isoscelesSphericalExcess`, `isoscelesSphericalExcess_pos`,
  `continuousOn_isoscelesSphericalExcess`, `continuousOn_isoscelesSphericalExcess_prod`,
  `tendsto_isoscelesSphericalExcess_div_sq`.
-/

public section

open Filter InnerProductGeometry Real Set
open scoped RealInnerProductSpace Topology

namespace PaperLib.InnerProductGeometry
private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

private lemma one_add_cos_eq_two_mul_cos_half_sq (θ : ℝ) : 1 + cos θ = 2 * cos (θ / 2) ^ 2 := by
  have h := cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith

private lemma one_sub_cos_eq_two_mul_sin_half_sq (θ : ℝ) : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
  have h := cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith [sin_sq_add_cos_sq (θ / 2)]

private lemma cos_half_lt_one {θ : ℝ} (h₀ : 0 < θ) (hπ : θ < π) : cos (θ / 2) < 1 := by
  rw [← cos_zero]
  exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma neg_one_lt_cos_of_mem_Ico {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ < π) : -1 < cos θ := by
  rw [← cos_pi]; exact strictAntiOn_cos ⟨h₀, hπ.le⟩ ⟨pi_pos.le, le_rfl⟩ hπ

private lemma le_pi_div_two_iff_cos_nonneg {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ π) :
    θ ≤ π / 2 ↔ 0 ≤ cos θ := by
  refine ⟨fun h ↦ cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩, fun h ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hlt := strictAntiOn_cos ⟨by positivity, by linarith [pi_pos]⟩ ⟨hθ₀, hθπ⟩ hgt
  rw [cos_pi_div_two] at hlt; linarith

private lemma norm_unit_sphere3 (X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ‖X.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp X.2

private lemma inner_self_unit (X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪X.1, X.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_unit_sphere3 X, one_pow]

private lemma inner_unit_sphere3 (X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪X.1, Y.1⟫ = cos (angle X.1 Y.1) := by
  rw [cos_angle, norm_unit_sphere3 X, norm_unit_sphere3 Y, one_mul, div_one]

private lemma inner_sub_inner_smul (X Y Z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪Y.1 - ⟪X.1, Y.1⟫ • X.1, Z.1 - ⟪X.1, Z.1⟫ • X.1⟫ = ⟪Y.1, Z.1⟫ - ⟪X.1, Y.1⟫ * ⟪X.1, Z.1⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_unit]; rw [real_inner_comm Y.1 X.1, real_inner_comm Z.1 X.1]; ring

private lemma norm_sub_inner_smul (X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖Y.1 - ⟪X.1, Y.1⟫ • X.1‖ = sin (angle X.1 Y.1) :=
  eq_of_sq_eq_nonneg (norm_nonneg _) (sin_angle_nonneg _ _) <| by
    rw [← real_inner_self_eq_norm_sq, inner_sub_inner_smul, inner_self_unit, inner_unit_sphere3]
    linarith [sin_sq_add_cos_sq (angle X.1 Y.1)]

private lemma angle_bounds_of_pair_li {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![u.1, v.1]) :
    0 < sin (angle u.1 v.1) ∧ 0 < angle u.1 v.1 ∧ angle u.1 v.1 < π := by
  have hs : 0 < sin (angle u.1 v.1) := by
    rw [← show ‖u.1.cross v.1‖ = sin (angle u.1 v.1) from by rw [EuclideanSpace.cross_def,
      norm_ofLp_crossProduct, norm_unit_sphere3 u, norm_unit_sphere3 v, one_mul, one_mul]]
    exact norm_pos_iff.mpr (EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr hli)
  exact ⟨hs, lt_of_le_of_ne (angle_nonneg _ _) fun h ↦ by simp [← h] at hs,
    lt_of_le_of_ne (angle_le_pi _ _) fun h ↦ by simp [h] at hs⟩

private lemma pair_li_of_triple_li {u v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![u.1, v.1, w.1]) : LinearIndependent ℝ ![u.1, v.1] := by
  convert hli.comp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl

/-! ### 1. Isosceles spherical leg length and side-angle realizability -/

section Leg

/-- Common geodesic leg length `arcsin (sin (d / 2) / sin (α / 2))` of an isosceles spherical
triangle on the unit sphere with base geodesic length `d` and apex angle `α`. -/
@[expose] noncomputable def isoscelesSphericalLeg (d α : ℝ) : ℝ :=
  arcsin (sin (d / 2) / sin (α / 2))

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.isoscelesSphericalLeg`. -/
theorem isoscelesSphericalLeg_def (d α : ℝ) :
    isoscelesSphericalLeg d α = arcsin (sin (d / 2) / sin (α / 2)) := rfl

@[simp, grind =] theorem isoscelesSphericalLeg_zero_left (α : ℝ) :
    isoscelesSphericalLeg 0 α = 0 := by simp [isoscelesSphericalLeg_def]

@[simp, grind =] theorem isoscelesSphericalLeg_self {α : ℝ} (hα : α ∈ Ioo 0 π) :
    isoscelesSphericalLeg α α = π / 2 := by
  have hsin := sin_pos_of_pos_of_lt_pi (by linarith [hα.1] : 0 < α / 2)
    (by linarith [hα.2, pi_pos]); rw [isoscelesSphericalLeg_def, div_self hsin.ne', arcsin_one]

/-- Sine of `isoscelesSphericalLeg d α` equals `sin (d / 2) / sin (α / 2)` for `0 ≤ d ≤ α < π`
with `0 < α`. -/
theorem sin_isoscelesSphericalLeg {d α : ℝ} (hd₀ : 0 ≤ d) (hα₀ : 0 < α) (hdα : d ≤ α)
    (hαπ : α < π) : sin (isoscelesSphericalLeg d α) = sin (d / 2) / sin (α / 2) := by
  have hsα := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : α / 2 < π)
  have hsd := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith [pi_pos])
  have hle : sin (d / 2) ≤ sin (α / 2) := strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    (by linarith)
  rw [isoscelesSphericalLeg_def, sin_arcsin (by linarith [div_nonneg hsd hsα.le])
    ((div_le_one hsα).mpr hle)]

/-- Cosine of `isoscelesSphericalLeg d α`: `√(1 - (sin (d / 2) / sin (α / 2)) ^ 2)`. -/
theorem cos_isoscelesSphericalLeg (d α : ℝ) :
    cos (isoscelesSphericalLeg d α) = √(1 - (sin (d / 2) / sin (α / 2)) ^ 2) := by
  rw [isoscelesSphericalLeg_def, cos_arcsin]

/-- Positivity of `isoscelesSphericalLeg d α` when `0 < d ≤ α < π`. -/
theorem isoscelesSphericalLeg_pos {d α : ℝ} (hd₀ : 0 < d) (hdα : d ≤ α) (hαπ : α < π) :
    0 < isoscelesSphericalLeg d α := by
  rw [isoscelesSphericalLeg_def, arcsin_pos]
  exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))

/-- Strict upper bound `isoscelesSphericalLeg d α < π / 2` when `0 ≤ d < α < π`. -/
theorem isoscelesSphericalLeg_lt_pi_div_two {d α : ℝ} (hd₀ : 0 ≤ d) (hdα : d < α) (hαπ : α < π) :
    isoscelesSphericalLeg d α < π / 2 := by
  have hsα := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : α / 2 < π)
  have hsd := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith [pi_pos])
  have hlt := strictMonoOn_sin ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith : d / 2 < α / 2)
  rw [isoscelesSphericalLeg_def, ← arcsin_one]
  exact arcsin_lt_arcsin (by linarith [div_nonneg hsd hsα.le]) ((div_lt_one hsα).mpr hlt) le_rfl

/-- For `0 < d ≤ α < π`, `(b, b, d)` with `b = isoscelesSphericalLeg d α` satisfies
`IsSphericalTriangleSides`. -/
theorem isSphericalTriangleSides_isoscelesSphericalLeg {d α : ℝ} (hd₀ : 0 < d) (hdα : d ≤ α)
    (hαπ : α < π) :
    IsSphericalTriangleSides (isoscelesSphericalLeg d α) (isoscelesSphericalLeg d α) d := by
  set b := isoscelesSphericalLeg d α; have hb_pos := isoscelesSphericalLeg_pos hd₀ hdα hαπ
  have hb_le : b ≤ π / 2 := arcsin_le_pi_div_two _
  have hsα_lt := strictMonoOn_sin ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos], le_rfl⟩ (by linarith : α / 2 < π / 2); rw [sin_pi_div_two] at hsα_lt
  have hsα_pos := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : α / 2 < π)
  have hsd_pos := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : d / 2 < π)
  have hsin_lt : sin (d / 2) < sin b := by
    rw [show b = isoscelesSphericalLeg d α from rfl,
      sin_isoscelesSphericalLeg hd₀.le (by linarith) hdα hαπ, lt_div_iff₀ hsα_pos]; nlinarith
  have hd_half_lt : d / 2 < b := by
    by_contra hle; push Not at hle
    have := strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], hb_le⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hle; linarith
  rw [isSphericalTriangleSides_iff]
  exact ⟨hb_pos, hb_pos, hd₀, by linarith, by linarith, by linarith, by linarith⟩

/-- For `0 < d ≤ α < π`, `sphericalTriangleAngle b b d = α` where
`b = isoscelesSphericalLeg d α`. -/
theorem sphericalTriangleAngle_isoscelesSphericalLeg {d α : ℝ} (hd₀ : 0 < d) (hdα : d ≤ α)
    (hαπ : α < π) :
    sphericalTriangleAngle (isoscelesSphericalLeg d α) (isoscelesSphericalLeg d α) d = α := by
  set b := isoscelesSphericalLeg d α
  have hsinb := sin_isoscelesSphericalLeg hd₀.le (by linarith) hdα hαπ
  have hsd2_ne := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : d / 2 < π)).ne'
  have hsα_ne := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : α / 2 < π)).ne'
  have hquot : (cos d - cos b * cos b) / (sin b * sin b) = cos α := by
    have hcd : cos d = 1 - 2 * sin (d / 2) ^ 2 := by
      linarith [one_sub_cos_eq_two_mul_sin_half_sq d]
    have hcα : cos α = 1 - 2 * sin (α / 2) ^ 2 := by
      linarith [one_sub_cos_eq_two_mul_sin_half_sq α]
    have hcb : cos b * cos b = 1 - sin b ^ 2 := by linarith [sin_sq_add_cos_sq b]
    rw [hcd, hcα, hcb, show sin b * sin b = sin b ^ 2 by ring, hsinb]
    field_simp [hsd2_ne, hsα_ne]; ring
  rw [sphericalTriangleAngle_def, hquot, arccos_cos (by linarith) hαπ.le]
end Leg

/-! ### 2. Explicit apex construction and characterization on $S^2$ -/

section UnitSphere
private noncomputable def midpointVec (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)

private noncomputable def chordUnitVec (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)

private noncomputable def isoscelesApexVec
    (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (α s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (cos (isoscelesSphericalLeg (angle A.1 B.1) α) / cos (angle A.1 B.1 / 2)) • midpointVec A B +
    (s * (tan (angle A.1 B.1 / 2) / tan (α / 2))) • ((midpointVec A B).cross (chordUnitVec A B))

/-- Explicit positively oriented apex unit vector on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` for base `(A, B)` and apex angle `α`. -/
@[expose] noncomputable def isoscelesSphericalApexPos
    (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (α : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let d := angle A.1 B.1; let M := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)
  let U := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)
  let v := (cos (isoscelesSphericalLeg d α) / cos (d / 2)) • M +
    (tan (d / 2) / tan (α / 2)) • (M.cross U)
  if hv : ‖v‖ = 1 then ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ else A

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.isoscelesSphericalApexPos`. -/
theorem isoscelesSphericalApexPos_def (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (α : ℝ) : isoscelesSphericalApexPos A B α =
      let d := angle A.1 B.1; let M := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)
      let U := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)
      let v := (cos (isoscelesSphericalLeg d α) / cos (d / 2)) • M +
        (tan (d / 2) / tan (α / 2)) • (M.cross U)
      if hv : ‖v‖ = 1 then ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ else A := rfl

/-- Explicit negatively oriented apex unit vector on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` for base `(A, B)` and apex angle `α`. -/
@[expose] noncomputable def isoscelesSphericalApexNeg
    (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (α : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let d := angle A.1 B.1; let M := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)
  let U := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)
  let v := (cos (isoscelesSphericalLeg d α) / cos (d / 2)) • M -
    (tan (d / 2) / tan (α / 2)) • (M.cross U)
  if hv : ‖v‖ = 1 then ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ else A

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.isoscelesSphericalApexNeg`. -/
theorem isoscelesSphericalApexNeg_def (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (α : ℝ) : isoscelesSphericalApexNeg A B α =
      let d := angle A.1 B.1; let M := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)
      let U := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)
      let v := (cos (isoscelesSphericalLeg d α) / cos (d / 2)) • M -
        (tan (d / 2) / tan (α / 2)) • (M.cross U)
      if hv : ‖v‖ = 1 then ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ else A := rfl

private lemma norm_add_base {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    ‖A.1 + B.1‖ = 2 * cos (angle A.1 B.1 / 2) :=
  eq_of_sq_eq_nonneg (norm_nonneg _) (mul_nonneg two_pos.le (cos_nonneg_of_mem_Icc
    ⟨by linarith [angle_nonneg A.1 B.1, pi_pos], by linarith [angle_le_pi A.1 B.1]⟩)) <| by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_self_unit A, inner_self_unit B, real_inner_comm A.1 B.1, inner_unit_sphere3 A B]
    linarith [one_add_cos_eq_two_mul_cos_half_sq (angle A.1 B.1)]

private lemma norm_sub_base {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    ‖B.1 - A.1‖ = 2 * sin (angle A.1 B.1 / 2) :=
  eq_of_sq_eq_nonneg (norm_nonneg _) (mul_nonneg two_pos.le (sin_nonneg_of_nonneg_of_le_pi
    (by linarith [angle_nonneg A.1 B.1]) (by linarith [angle_le_pi A.1 B.1, pi_pos]))) <| by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_unit A, inner_self_unit B, real_inner_comm A.1 B.1, inner_unit_sphere3 A B]
    linarith [one_sub_cos_eq_two_mul_sin_half_sq (angle A.1 B.1)]

private lemma midpoint_frame_orthonormal {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) (hdπ : angle A.1 B.1 < π) :
    let M := midpointVec A B; let U := chordUnitVec A B; let N := M.cross U
    ‖M‖ = 1 ∧ ‖U‖ = 1 ∧ ‖N‖ = 1 ∧ ⟪M, U⟫ = 0 ∧ ⟪M, N⟫ = 0 ∧ ⟪U, N⟫ = 0 ∧
    A.1 = cos (angle A.1 B.1 / 2) • M - sin (angle A.1 B.1 / 2) • U ∧
    B.1 = cos (angle A.1 B.1 / 2) • M + sin (angle A.1 B.1 / 2) • U ∧
    A.1.cross B.1 = sin (angle A.1 B.1) • N := by
  set d := angle A.1 B.1; set M := midpointVec A B; set U := chordUnitVec A B; set N := M.cross U
  have hc_pos : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs_pos := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : d / 2 < π)
  have hadd_pos : 0 < ‖A.1 + B.1‖ := by rw [norm_add_base]; positivity
  have hsub_pos : 0 < ‖B.1 - A.1‖ := by rw [norm_sub_base]; positivity
  have hM : ‖M‖ = 1 := by dsimp [M, midpointVec]; rw [norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hadd_pos.le), inv_mul_cancel₀ hadd_pos.ne']
  have hU : ‖U‖ = 1 := by dsimp [U, chordUnitVec]; rw [norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hsub_pos.le), inv_mul_cancel₀ hsub_pos.ne']
  have hMU : ⟪M, U⟫ = 0 := by dsimp [M, U, midpointVec, chordUnitVec]; rw [real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right, inner_self_unit A,
    inner_self_unit B, real_inner_comm A.1 B.1]; ring
  have hN : ‖N‖ = 1 := eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one <| by
    rw [EuclideanSpace.norm_sq_cross, hM, hU, hMU]; norm_num
  have hAB_sum : A.1 + B.1 = (2 * cos (d / 2)) • M := by
    dsimp [M, midpointVec]; rw [smul_smul, ← norm_add_base, mul_inv_cancel₀ hadd_pos.ne', one_smul]
  have hAB_diff : B.1 - A.1 = (2 * sin (d / 2)) • U := by
    dsimp [U, chordUnitVec]; rw [smul_smul, ← norm_sub_base, mul_inv_cancel₀ hsub_pos.ne', one_smul]
  have hA_eq : A.1 = cos (d / 2) • M - sin (d / 2) • U := by
    rw [show A.1 = (1 / 2 : ℝ) • ((A.1 + B.1) - (B.1 - A.1)) by module, hAB_sum, hAB_diff]; module
  have hB_eq : B.1 = cos (d / 2) • M + sin (d / 2) • U := by
    rw [show B.1 = (1 / 2 : ℝ) • ((A.1 + B.1) + (B.1 - A.1)) by module, hAB_sum, hAB_diff]; module
  have hcross : A.1.cross B.1 = sin d • N := by
    rw [hA_eq, hB_eq, sub_eq_add_neg, ← neg_smul, EuclideanSpace.cross_add_left,
      EuclideanSpace.cross_add_right, EuclideanSpace.cross_add_right,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self,
      EuclideanSpace.cross_self, smul_zero, smul_zero, EuclideanSpace.cross_anticomm M U]
    have hsin2 := sin_two_mul (d / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hsin2
    rw [hsin2]; change _ = _; module
  exact ⟨hM, hU, hN, hMU, EuclideanSpace.inner_self_cross M U,
    EuclideanSpace.inner_cross_self M U, hA_eq, hB_eq, hcross⟩

private lemma frame_expand {M U N v : EuclideanSpace ℝ (Fin 3)} (hM : ‖M‖ = 1) (hU : ‖U‖ = 1)
    (hN : ‖N‖ = 1) (hMU : ⟪M, U⟫ = 0) (hMN : ⟪M, N⟫ = 0) (hUN : ⟪U, N⟫ = 0) :
    v = ⟪M, v⟫ • M + ⟪U, v⟫ • U + ⟪N, v⟫ • N := by
  have hUM : ⟪U, M⟫ = 0 := by rw [real_inner_comm, hMU]
  have hNM : ⟪N, M⟫ = 0 := by rw [real_inner_comm, hMN]
  have hNU : ⟪N, U⟫ = 0 := by rw [real_inner_comm, hUN]
  have hMM : ⟪M, M⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hM, one_pow]
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU, one_pow]
  have hNN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have horth : Orthonormal ℝ ![M, U, N] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp only [↓reduceIte] <;>
      first | exact hMM | exact hUU | exact hNN | exact hMU | exact hMN | exact hUN |
        exact hUM | exact hNM | exact hNU
  set w := v - (⟪M, v⟫ • M + ⟪U, v⟫ • U + ⟪N, v⟫ • N)
  have hw : w ∈ (Submodule.span ℝ (Set.range ![M, U, N]))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
      rw [real_inner_smul_left, hx, mul_zero]) hz
    rintro y ⟨i, rfl⟩; fin_cases i <;> dsimp [w] <;> simp only [inner_sub_right, inner_add_right,
      real_inner_smul_right, hMM, hUU, hNN, hMU, hMN, hUN, hUM, hNM, hNU] <;> ring
  rw [horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp),
    Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw; exact sub_eq_zero.mp hw

private lemma norm_sq_lincomb_MN {M N : EuclideanSpace ℝ (Fin 3)} (hM : ‖M‖ = 1) (hN : ‖N‖ = 1)
    (hMN : ⟪M, N⟫ = 0) (x y : ℝ) : ‖x • M + y • N‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hNM : ⟪N, M⟫ = 0 := by rw [real_inner_comm, hMN]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hM, hN, hMN, hNM]; ring

private lemma inner_base_lincomb {M U N : EuclideanSpace ℝ (Fin 3)} (hM : ‖M‖ = 1)
    (hMU : ⟪M, U⟫ = 0) (hMN : ⟪M, N⟫ = 0) (hUN : ⟪U, N⟫ = 0) (c s x y : ℝ) :
    ⟪c • M + s • U, x • M + y • N⟫ = c * x := by
  have hUM : ⟪U, M⟫ = 0 := by rw [real_inner_comm, hMU]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hM, hMN, hUN, hUM]; ring

private lemma tangent_cos_pos_of_isosc {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) (hisosc : angle A.1 C.1 = angle B.1 C.1) :
    let d := angle A.1 B.1; let M := midpointVec A B; let N := M.cross (chordUnitVec A B)
    let x := ⟪M, C.1⟫; let y := ⟪N, C.1⟫
    C.1 = x • M + y • N ∧ x ^ 2 + y ^ 2 = 1 ∧ y ≠ 0 ∧ ⟪A.1, C.1⟫ = x * cos (d / 2) ∧
    ⟪B.1, C.1⟫ = x * cos (d / 2) ∧ (sphericalAngle C A B ≤ π / 2 ↔ 0 ≤ x) ∧
    cos (sphericalAngle B C A) = (cos d - (x * cos (d / 2)) ^ 2) / (1 - (x * cos (d / 2)) ^ 2) ∧
    0 < 1 - (x * cos (d / 2)) ^ 2 := by
  obtain ⟨hsin_d, hd₀, hdπ⟩ := angle_bounds_of_pair_li (pair_li_of_triple_li hli)
  obtain ⟨hM, hU, hN, hMU, hMN, hUN, hA_eq, hB_eq, hcross⟩ := midpoint_frame_orthonormal hd₀ hdπ
  set d := angle A.1 B.1; set M := midpointVec A B; set U := chordUnitVec A B
  set N := M.cross U; set x := ⟪M, C.1⟫; set y := ⟪N, C.1⟫
  have hAC_eq : ⟪A.1, C.1⟫ = ⟪B.1, C.1⟫ := by
    rw [inner_unit_sphere3 A C, inner_unit_sphere3 B C, hisosc]
  have hUC : ⟪U, C.1⟫ = 0 := by
    dsimp [U, chordUnitVec]; rw [real_inner_smul_left, inner_sub_left, hAC_eq, sub_self, mul_zero]
  have hC_exp : C.1 = x • M + y • N := by
    have hexp := frame_expand hM hU hN hMU hMN hUN (v := C.1)
    rwa [hUC, zero_smul, add_zero] at hexp
  have hxy_sq : x ^ 2 + y ^ 2 = 1 := (norm_sq_lincomb_MN hM hN hMN x y).symm.trans
    (by rw [← hC_exp, norm_unit_sphere3 C, one_pow])
  have htp_eq : EuclideanSpace.tripleProd C.1 A.1 B.1 = y * sin d := by
    rw [EuclideanSpace.tripleProd_def, hcross, hC_exp, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hMN,
      real_inner_self_eq_norm_sq, hN]; ring
  have hli' : LinearIndependent ℝ ![C.1, A.1, B.1] := by
    convert hli.comp ![2, 0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hy_ne : y ≠ 0 := fun hy0 ↦ (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli')
    (by rw [htp_eq, hy0, zero_mul])
  have hAC_val : ⟪A.1, C.1⟫ = x * cos (d / 2) := by
    rw [hA_eq, hC_exp, sub_eq_add_neg, ← neg_smul, inner_base_lincomb hM hMU hMN hUN]; ring
  have hBC_val : ⟪B.1, C.1⟫ = x * cos (d / 2) := hAC_eq.symm.trans hAC_val
  have hCA_val : ⟪C.1, A.1⟫ = x * cos (d / 2) := by rw [real_inner_comm, hAC_val]
  have hCB_val : ⟪C.1, B.1⟫ = x * cos (d / 2) := by rw [real_inner_comm, hBC_val]
  have hcos_d_lt : cos d < 1 := cos_zero ▸ strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hd₀.le, hdπ.le⟩ hd₀
  have hcd2_pos : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have h1mp2_pos : 0 < 1 - (x * cos (d / 2)) ^ 2 := by
    have : x ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hy_ne]
    have : cos (d / 2) ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (d / 2)]
    nlinarith [sq_nonneg x, sq_nonneg (cos (d / 2))]
  have hsin_AC := (angle_bounds_of_pair_li (by
    convert hli.comp ![0, 2] (by decide) using 1; ext i; fin_cases i <;> rfl)).1
  have hbase_iff : sphericalAngle C A B ≤ π / 2 ↔ 0 ≤ x := by
    have hcos_base : cos (sphericalAngle C A B) = x * (cos (d / 2) * (1 - cos d) /
        (sin (angle A.1 C.1) * sin d)) := by
      rw [sphericalAngle_def, cos_angle, norm_sub_inner_smul A C, norm_sub_inner_smul A B,
        inner_sub_inner_smul A C B, hCB_val, hAC_val, inner_unit_sphere3 A B]; ring
    rw [le_pi_div_two_iff_cos_nonneg (by rw [sphericalAngle_def]; exact angle_nonneg _ _)
      (by rw [sphericalAngle_def]; exact angle_le_pi _ _), hcos_base]
    exact mul_nonneg_iff_of_pos_right (div_pos (mul_pos hcd2_pos (by linarith)) (by positivity))
  have hcos_apex : cos (sphericalAngle B C A) =
      (cos d - (x * cos (d / 2)) ^ 2) / (1 - (x * cos (d / 2)) ^ 2) := by
    have hprod : ‖B.1 - ⟪C.1, B.1⟫ • C.1‖ * ‖A.1 - ⟪C.1, A.1⟫ • C.1‖ =
        1 - (x * cos (d / 2)) ^ 2 := eq_of_sq_eq_nonneg (by positivity) h1mp2_pos.le <| by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sub_inner_smul, inner_sub_inner_smul, inner_self_unit B, inner_self_unit A,
        hCB_val, hCA_val]; ring
    rw [sphericalAngle_def, cos_angle, hprod, inner_sub_inner_smul C B A,
      real_inner_comm A.1 B.1, inner_unit_sphere3 A B, hCB_val, hCA_val]; ring
  exact ⟨hC_exp, hxy_sq, hy_ne, hAC_val, hBC_val, hbase_iff, hcos_apex, h1mp2_pos⟩

private lemma isosceles_trig_alg {d α : ℝ} (hd₀ : 0 < d) (hdα : d ≤ α) (hαπ : α < π) :
    (cos (isoscelesSphericalLeg d α) / cos (d / 2)) ^ 2 + (tan (d / 2) / tan (α / 2)) ^ 2 = 1 ∧
    (cos d - cos (isoscelesSphericalLeg d α) ^ 2) /
      (1 - cos (isoscelesSphericalLeg d α) ^ 2) = cos α := by
  have hc_pos : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsd_pos := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : d / 2 < π)
  have hsα_pos := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : α / 2 < π)
  have hcα_pos : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcb2 : cos (isoscelesSphericalLeg d α) ^ 2 = 1 - (sin (d / 2) / sin (α / 2)) ^ 2 := by
    rw [← sin_isoscelesSphericalLeg hd₀.le (by linarith) hdα hαπ]
    linarith [sin_sq_add_cos_sq (isoscelesSphericalLeg d α)]
  have hcos_sq_d : cos (d / 2) ^ 2 = 1 - sin (d / 2) ^ 2 := by linarith [sin_sq_add_cos_sq (d / 2)]
  have hcos_sq_α : cos (α / 2) ^ 2 = 1 - sin (α / 2) ^ 2 := by linarith [sin_sq_add_cos_sq (α / 2)]
  refine ⟨?_, ?_⟩
  · simp only [div_pow, hcb2, tan_eq_sin_div_cos, hcos_sq_d, hcos_sq_α]
    have h1ms : 1 - sin (d / 2) ^ 2 ≠ 0 := hcos_sq_d ▸ (pow_pos hc_pos 2).ne'
    have h1ma : 1 - sin (α / 2) ^ 2 ≠ 0 := hcos_sq_α ▸ (pow_pos hcα_pos 2).ne'
    field_simp [hsα_pos.ne', h1ms, h1ma]; ring
  · have hcd : cos d = 1 - 2 * sin (d / 2) ^ 2 := by linarith [one_sub_cos_eq_two_mul_sin_half_sq d]
    have hcα : cos α = 1 - 2 * sin (α / 2) ^ 2 := by linarith [one_sub_cos_eq_two_mul_sin_half_sq α]
    rw [hcb2, hcd, hcα]; field_simp [hsα_pos.ne', hsd_pos.ne']; ring

private lemma norm_isoscelesApexVec_eq_one {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π)
    {s : ℝ} (hs : s ^ 2 = 1) : ‖isoscelesApexVec A B α s‖ = 1 := by
  obtain ⟨hM, _, hN, _, hMN, _, _, _, _⟩ := midpoint_frame_orthonormal hd₀ (lt_of_le_of_lt hdα hαπ)
  refine eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one ?_; dsimp [isoscelesApexVec]
  rw [norm_sq_lincomb_MN hM hN hMN, mul_pow, hs, one_mul, (isosceles_trig_alg hd₀ hdα hαπ).1,
    one_pow]

private lemma sphere_dite_coe {E : Type*} [NormedAddCommGroup E] (A : Metric.sphere (0 : E) 1)
    {v : E} (hv : ‖v‖ = 1) : (if h : ‖v‖ = 1 then (⟨v, mem_sphere_zero_iff_norm.mpr h⟩ :
      Metric.sphere (0 : E) 1) else A).1 = v := by split_ifs; rfl

/-- Coordinate expansion of `isoscelesSphericalApexPos A B α` in `{M, U, M.cross U}` when
`0 < angle A.1 B.1 ≤ α < π`. -/
theorem coe_isoscelesSphericalApexPos {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π) :
    let d := angle A.1 B.1; let M := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)
    let U := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)
    (isoscelesSphericalApexPos A B α : EuclideanSpace ℝ (Fin 3)) =
      (cos (isoscelesSphericalLeg d α) / cos (d / 2)) • M +
        (tan (d / 2) / tan (α / 2)) • (M.cross U) := by
  have hv := norm_isoscelesApexVec_eq_one hd₀ hdα hαπ (s := 1) (by norm_num)
  rw [isoscelesSphericalApexPos_def]; dsimp only; apply sphere_dite_coe A
  simpa [isoscelesApexVec, midpointVec, chordUnitVec] using hv

/-- Coordinate expansion of `isoscelesSphericalApexNeg A B α` in `{M, U, M.cross U}` when
`0 < angle A.1 B.1 ≤ α < π`. -/
theorem coe_isoscelesSphericalApexNeg {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π) :
    let d := angle A.1 B.1; let M := (‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)
    let U := (‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)
    (isoscelesSphericalApexNeg A B α : EuclideanSpace ℝ (Fin 3)) =
      (cos (isoscelesSphericalLeg d α) / cos (d / 2)) • M -
        (tan (d / 2) / tan (α / 2)) • (M.cross U) := by
  have hv := norm_isoscelesApexVec_eq_one hd₀ hdα hαπ (s := -1) (by norm_num)
  rw [isoscelesSphericalApexNeg_def]; dsimp only; apply sphere_dite_coe A
  simpa [isoscelesApexVec, midpointVec, chordUnitVec, sub_eq_add_neg] using hv

private lemma isoscelesApex_core {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π)
    {s : ℝ} (hs : s ^ 2 = 1) (hC : C.1 = isoscelesApexVec A B α s) :
    LinearIndependent ℝ ![A.1, B.1, C.1] ∧
    angle A.1 C.1 = isoscelesSphericalLeg (angle A.1 B.1) α ∧
    angle B.1 C.1 = isoscelesSphericalLeg (angle A.1 B.1) α ∧
    sphericalAngle C A B ≤ π / 2 ∧ sphericalAngle B C A = α ∧
    EuclideanSpace.tripleProd C.1 A.1 B.1 =
      s * (tan (angle A.1 B.1 / 2) / tan (α / 2)) * sin (angle A.1 B.1) := by
  set d := angle A.1 B.1; have hdπ : d < π := lt_of_le_of_lt hdα hαπ
  obtain ⟨hM, _, hN, hMU, hMN, hUN, hA_eq, hB_eq, hcross⟩ := midpoint_frame_orthonormal hd₀ hdπ
  have hc_pos : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have htp : EuclideanSpace.tripleProd C.1 A.1 B.1 = s * (tan (d / 2) / tan (α / 2)) * sin d := by
    rw [EuclideanSpace.tripleProd_def, hC, hcross]; dsimp [isoscelesApexVec]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hMN, real_inner_self_eq_norm_sq, hN]; ring
  have hli' : LinearIndependent ℝ ![C.1, A.1, B.1] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp <| by
      rw [htp]; refine mul_ne_zero (mul_ne_zero (fun h0 ↦ by rw [h0] at hs; norm_num at hs)
        (div_pos (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))
          (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))).ne')
        (sin_pos_of_pos_of_lt_pi hd₀ hdπ).ne'
  have hli : LinearIndependent ℝ ![A.1, B.1, C.1] := by
    convert hli'.comp ![1, 2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hb_pos := isoscelesSphericalLeg_pos hd₀ hdα hαπ
  have hb_le : isoscelesSphericalLeg d α ≤ π / 2 := arcsin_le_pi_div_two _
  have hAC_in : ⟪A.1, C.1⟫ = cos (isoscelesSphericalLeg d α) := by
    rw [hA_eq, hC, sub_eq_add_neg, ← neg_smul]; dsimp [isoscelesApexVec]
    rw [inner_base_lincomb hM hMU hMN hUN]; dsimp [d]; rw [mul_div_cancel₀ _ hc_pos.ne']
  have hBC_in : ⟪B.1, C.1⟫ = cos (isoscelesSphericalLeg d α) := by
    rw [hB_eq, hC]; dsimp [isoscelesApexVec]; rw [inner_base_lincomb hM hMU hMN hUN]
    dsimp [d]; rw [mul_div_cancel₀ _ hc_pos.ne']
  have hangA : angle A.1 C.1 = isoscelesSphericalLeg d α := by
    rw [InnerProductGeometry.angle, norm_unit_sphere3 A, norm_unit_sphere3 C, mul_one, div_one,
      hAC_in, arccos_cos hb_pos.le (by linarith [pi_pos])]
  have hangB : angle B.1 C.1 = isoscelesSphericalLeg d α := by
    rw [InnerProductGeometry.angle, norm_unit_sphere3 B, norm_unit_sphere3 C, mul_one, div_one,
      hBC_in, arccos_cos hb_pos.le (by linarith [pi_pos])]
  obtain ⟨_, _, _, _, _, hbase_iff, hcos_apex, _⟩ :=
    tangent_cos_pos_of_isosc hli (hangA.trans hangB.symm)
  have hx_val : ⟪midpointVec A B, C.1⟫ = cos (isoscelesSphericalLeg d α) / cos (d / 2) := by
    rw [hC]; dsimp [isoscelesApexVec]; rw [inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hM, hMN]; ring
  have hcos_b_nn : 0 ≤ cos (isoscelesSphericalLeg d α) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hb_le⟩
  exact ⟨hli, hangA, hangB, hbase_iff.mpr (hx_val ▸ div_nonneg hcos_b_nn hc_pos.le),
    injOn_cos (by rw [sphericalAngle_def]; exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩)
      ⟨by linarith, hαπ.le⟩ (by rw [hcos_apex, hx_val, div_mul_cancel₀ _ hc_pos.ne']; exact
        (isosceles_trig_alg hd₀ hdα hαπ).2), htp⟩

/-- Complete geometric specification of `isoscelesSphericalApexPos` and `isoscelesSphericalApexNeg`
when `0 < angle A.1 B.1 ≤ α < π`. -/
theorem isoscelesSphericalApex_spec {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π) :
    let d := angle A.1 B.1
    let C₁ := isoscelesSphericalApexPos A B α; let C₂ := isoscelesSphericalApexNeg A B α
    LinearIndependent ℝ ![A.1, B.1, C₁.1] ∧ LinearIndependent ℝ ![A.1, B.1, C₂.1] ∧
    angle A.1 C₁.1 = isoscelesSphericalLeg d α ∧ angle B.1 C₁.1 = isoscelesSphericalLeg d α ∧
    angle A.1 C₂.1 = isoscelesSphericalLeg d α ∧ angle B.1 C₂.1 = isoscelesSphericalLeg d α ∧
    sphericalAngle C₁ A B ≤ π / 2 ∧ sphericalAngle C₂ A B ≤ π / 2 ∧
    sphericalAngle B C₁ A = α ∧ sphericalAngle B C₂ A = α ∧
    0 < EuclideanSpace.tripleProd C₁.1 A.1 B.1 ∧
    EuclideanSpace.tripleProd C₂.1 A.1 B.1 = -EuclideanSpace.tripleProd C₁.1 A.1 B.1 ∧
    EuclideanSpace.tripleProd C₂.1 A.1 B.1 < 0 ∧ C₁ ≠ C₂ := by
  have h1 : (isoscelesSphericalApexPos A B α).1 = isoscelesApexVec A B α 1 := by
    rw [coe_isoscelesSphericalApexPos hd₀ hdα hαπ]
    dsimp [isoscelesApexVec, midpointVec, chordUnitVec]; rw [one_mul]
  have h2 : (isoscelesSphericalApexNeg A B α).1 = isoscelesApexVec A B α (-1) := by
    rw [coe_isoscelesSphericalApexNeg hd₀ hdα hαπ]
    dsimp [isoscelesApexVec, midpointVec, chordUnitVec]; module
  obtain ⟨hli₁, ha₁, hb₁, hbase₁, hapex₁, htp₁⟩ :=
    isoscelesApex_core hd₀ hdα hαπ (s := 1) (by norm_num) h1
  obtain ⟨hli₂, ha₂, hb₂, hbase₂, hapex₂, htp₂⟩ :=
    isoscelesApex_core hd₀ hdα hαπ (s := -1) (by norm_num) h2
  have hpos : 0 < EuclideanSpace.tripleProd (isoscelesSphericalApexPos A B α).1 A.1 B.1 := by
    rw [htp₁, one_mul]; exact mul_pos (div_pos (tan_pos_of_pos_of_lt_pi_div_two (by linarith)
      (by linarith [lt_of_le_of_lt hdα hαπ])) (tan_pos_of_pos_of_lt_pi_div_two (by linarith)
      (by linarith))) (sin_pos_of_pos_of_lt_pi hd₀ (lt_of_le_of_lt hdα hαπ))
  have hneg_eq : EuclideanSpace.tripleProd (isoscelesSphericalApexNeg A B α).1 A.1 B.1 =
      -EuclideanSpace.tripleProd (isoscelesSphericalApexPos A B α).1 A.1 B.1 := by
    rw [htp₁, htp₂]; ring
  exact ⟨hli₁, hli₂, ha₁, hb₁, ha₂, hb₂, hbase₁, hbase₂, hapex₁, hapex₂, hpos, hneg_eq,
    by linarith, fun heq ↦ by rw [← heq] at hneg_eq; linarith⟩

/-- Positivity of `tripleProd C₁ A B` for `isoscelesSphericalApexPos`. -/
theorem isoscelesSphericalApexPos_tripleProd_pos
    {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π) :
    0 < EuclideanSpace.tripleProd (isoscelesSphericalApexPos A B α).1 A.1 B.1 :=
  (isoscelesSphericalApex_spec hd₀ hdα hαπ).2.2.2.2.2.2.2.2.2.2.1

/-- Negation identity for the scalar triple product of `isoscelesSphericalApexNeg`. -/
theorem isoscelesSphericalApexNeg_tripleProd_eq
    {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π) :
    EuclideanSpace.tripleProd (isoscelesSphericalApexNeg A B α).1 A.1 B.1 =
      -EuclideanSpace.tripleProd (isoscelesSphericalApexPos A B α).1 A.1 B.1 :=
  (isoscelesSphericalApex_spec hd₀ hdα hαπ).2.2.2.2.2.2.2.2.2.2.2.1

/-- Distinctness of `isoscelesSphericalApexPos` and `isoscelesSphericalApexNeg`. -/
theorem isoscelesSphericalApexPos_ne_neg {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd₀ : 0 < angle A.1 B.1) {α : ℝ} (hdα : angle A.1 B.1 ≤ α) (hαπ : α < π) :
    isoscelesSphericalApexPos A B α ≠ isoscelesSphericalApexNeg A B α :=
  (isoscelesSphericalApex_spec hd₀ hdα hαπ).2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma isosceles_angle_ge_base {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) (hisosc : angle A.1 C.1 = angle B.1 C.1) :
    angle A.1 B.1 ≤ sphericalAngle B C A ∧ 0 < sphericalAngle B C A ∧ sphericalAngle B C A < π := by
  obtain ⟨_, hd₀, hdπ⟩ := angle_bounds_of_pair_li (pair_li_of_triple_li hli)
  obtain ⟨_, _, _, _, _, _, hcos_apex, h1mp2_pos⟩ := tangent_cos_pos_of_isosc hli hisosc
  set d := angle A.1 B.1; set p := ⟪midpointVec A B, C.1⟫ * cos (d / 2)
  have h1md : 0 < 1 - cos d := by
    have hlt := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hd₀.le, hdπ.le⟩ hd₀
    rw [cos_zero] at hlt; linarith
  have hcos_le : cos (sphericalAngle B C A) ≤ cos d := by
    rw [hcos_apex, div_le_iff₀ h1mp2_pos]; nlinarith [sq_nonneg p]
  have hsides := IsSphericalTriangleSides.of_linearIndependent hli
  have hang_eq : sphericalAngle B C A =
      sphericalTriangleAngle (angle B.1 C.1) (angle C.1 A.1) (angle A.1 B.1) := by
    rw [sphericalAngle_comm, sphericalAngle_eq_sphericalTriangleAngle hli]
  have hα₀ := hang_eq ▸ sphericalTriangleAngle_pos hsides
  have hαπ := hang_eq ▸ sphericalTriangleAngle_lt_pi hsides
  refine ⟨?_, hα₀, hαπ⟩; by_contra hlt; push Not at hlt
  have hgt := strictAntiOn_cos ⟨hα₀.le, hαπ.le⟩ ⟨hd₀.le, hdπ.le⟩ hlt; linarith

/-- **Uniqueness of the two isosceles spherical apices on $S^2$**: any unit vector `C` forming a
nondegenerate isosceles triangle on base `A, B` with `angle A.1 C.1 = angle B.1 C.1`, base angle
`sphericalAngle C A B ≤ π / 2`, and apex angle `sphericalAngle B C A = α` equals either
`isoscelesSphericalApexPos A B α` or `isoscelesSphericalApexNeg A B α`. -/
theorem eq_isoscelesSphericalApexPos_or_neg
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {α : ℝ}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) (hisosc : angle A.1 C.1 = angle B.1 C.1)
    (hbase : sphericalAngle C A B ≤ π / 2) (hapex : sphericalAngle B C A = α) :
    C = isoscelesSphericalApexPos A B α ∨ C = isoscelesSphericalApexNeg A B α := by
  obtain ⟨_, hd₀, hdπ⟩ := angle_bounds_of_pair_li (pair_li_of_triple_li hli)
  obtain ⟨hdα, hα₀, hαπ⟩ := isosceles_angle_ge_base hli hisosc; rw [hapex] at hdα hα₀ hαπ
  set d := angle A.1 B.1; set M := midpointVec A B; set N := M.cross (chordUnitVec A B)
  set x := ⟪M, C.1⟫; set y := ⟪N, C.1⟫; set p := x * cos (d / 2)
  obtain ⟨hC_exp, hxy_sq, _, _, _, hbase_iff, hcos_apex, h1mp2_pos⟩ :=
    tangent_cos_pos_of_isosc hli hisosc
  change C.1 = x • M + y • N at hC_exp; change x ^ 2 + y ^ 2 = 1 at hxy_sq
  have hc_pos : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsα_pos := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos] : α / 2 < π)
  have hp1 : 1 - p ^ 2 ≠ 0 := by
    have : 1 - p ^ 2 = 1 - (x * cos (d / 2)) ^ 2 := rfl; linarith [h1mp2_pos]
  have hp_sq : p ^ 2 = 1 - (sin (d / 2) / sin (α / 2)) ^ 2 := by
    have h1 := congrArg (fun t ↦ 1 - t) (show (cos d - p ^ 2) / (1 - p ^ 2) = cos α by
      rw [← hcos_apex, hapex])
    rw [one_sub_div hp1, one_sub_cos_eq_two_mul_sin_half_sq α] at h1
    rw [show 1 - p ^ 2 - (cos d - p ^ 2) = 2 * sin (d / 2) ^ 2 by
      linarith [one_sub_cos_eq_two_mul_sin_half_sq d]] at h1
    field_simp [hp1, hsα_pos.ne'] at h1 ⊢; linarith
  have hcosb_sq : cos (isoscelesSphericalLeg d α) ^ 2 = p ^ 2 := by
    rw [← sin_isoscelesSphericalLeg hd₀.le hα₀ hdα hαπ] at hp_sq
    linarith [sin_sq_add_cos_sq (isoscelesSphericalLeg d α)]
  have hx_eq : x = cos (isoscelesSphericalLeg d α) / cos (d / 2) := (eq_div_iff hc_pos.ne').mpr
    (eq_of_sq_eq_nonneg (mul_nonneg (hbase_iff.mp hbase) hc_pos.le)
      (cos_nonneg_of_mem_Icc ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩) hcosb_sq.symm)
  have hy_sq : y ^ 2 = (tan (d / 2) / tan (α / 2)) ^ 2 := by
    have hsum := (isosceles_trig_alg hd₀ hdα hαπ).1; rw [← hx_eq] at hsum; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_pos | hy_neg
  · left; apply Subtype.ext; rw [coe_isoscelesSphericalApexPos hd₀ hdα hαπ]
    exact hC_exp.trans (by rw [hx_eq, hy_pos]; rfl)
  · right; apply Subtype.ext; rw [coe_isoscelesSphericalApexNeg hd₀ hdα hαπ]
    exact hC_exp.trans (by rw [hx_eq, hy_neg]; dsimp [M, N, midpointVec, chordUnitVec]; module)

/-- **Impossibility when `α < angle A.1 B.1`**: no linearly independent spherical isosceles triangle
on base `(A, B)` can have apex angle `α < angle A.1 B.1`. -/
theorem not_exists_isoscelesSphericalApex_of_lt
    {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {α : ℝ} (hαd : α < angle A.1 B.1) :
    ¬ ∃ C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, LinearIndependent ℝ ![A.1, B.1, C.1] ∧
      angle A.1 C.1 = angle B.1 C.1 ∧ sphericalAngle B C A = α := by
  rintro ⟨C, hli, hisosc, hapex⟩; linarith [(isosceles_angle_ge_base hli hisosc).1]

/-- Exact existence equivalence for isosceles spherical triangles on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with `0 < angle A.1 B.1` and `α < π`. -/
theorem exists_isoscelesSphericalApex_unit_iff
    {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hd₀ : 0 < angle A.1 B.1) {α : ℝ}
    (hαπ : α < π) :
    (∃ C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, LinearIndependent ℝ ![A.1, B.1, C.1] ∧
      angle A.1 C.1 = angle B.1 C.1 ∧ sphericalAngle C A B ≤ π / 2 ∧
      sphericalAngle B C A = α) ↔ angle A.1 B.1 ≤ α := by
  refine ⟨fun ⟨C, hli, hisosc, _, hapex⟩ ↦ hapex ▸ (isosceles_angle_ge_base hli hisosc).1,
    fun hdα ↦ ?_⟩
  have hspec := isoscelesSphericalApex_spec hd₀ hdα hαπ
  exact ⟨isoscelesSphericalApexPos A B α, hspec.1, hspec.2.2.1.trans hspec.2.2.2.1.symm,
    hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1⟩
end UnitSphere

/-! ### 3. Radius-`K⁻¹` scaling bridge -/

section RadiusScaling
private lemma linearIndependent_smul_fin3 {c : ℝ} (hc : c ≠ 0) {u v w : EuclideanSpace ℝ (Fin 3)} :
    LinearIndependent ℝ ![c • u, c • v, c • w] ↔ LinearIndependent ℝ ![u, v, w] := by
  have hcomp : ![c • u, c • v, c • w] = (LinearMap.lsmul ℝ _ c) ∘ ![u, v, w] := by
    ext i j; fin_cases i <;> rfl
  rw [hcomp]
  exact LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.mpr (smul_right_injective _ hc))

private lemma angle_unitSphereRadial_symm_eq {K : ℝ} (hK : 0 < K)
    (X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹) :
    angle ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm X).1
      ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm Y).1 =
      K * Metric.sphericalDist K⁻¹ X Y := by
  rw [Metric.sphericalDist_apply, Homeomorph.coe_unitSphereRadial_symm_apply,
    Homeomorph.coe_unitSphereRadial_symm_apply, inv_inv, angle_smul_smul hK.ne', ← mul_assoc,
    mul_inv_cancel₀ hK.ne', one_mul]

private lemma li_unitSphereRadial_iff {K : ℝ} (hK : 0 < K)
    (A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹) :
    let u := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm
    LinearIndependent ℝ ![A.1, B.1, C.1] ↔ LinearIndependent ℝ ![(u A).1, (u B).1, (u C).1] := by
  dsimp only; rw [Homeomorph.coe_unitSphereRadial_symm_apply,
    Homeomorph.coe_unitSphereRadial_symm_apply, Homeomorph.coe_unitSphereRadial_symm_apply,
    inv_inv, linearIndependent_smul_fin3 hK.ne']

private lemma tripleProd_unitSphereRadial {K : ℝ} (hK : 0 < K)
    (A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let r := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)
    EuclideanSpace.tripleProd (r v).1 A.1 B.1 =
      (K⁻¹) ^ 3 * EuclideanSpace.tripleProd v.1 (r.symm A).1 (r.symm B).1 := by
  dsimp only; rw [Homeomorph.coe_unitSphereRadial_apply, Homeomorph.coe_unitSphereRadial_symm_apply,
    Homeomorph.coe_unitSphereRadial_symm_apply, inv_inv]
  have hA : A.1 = K⁻¹ • (K • A.1) := by rw [smul_smul, inv_mul_cancel₀ hK.ne', one_smul]
  have hB : B.1 = K⁻¹ • (K • B.1) := by rw [smul_smul, inv_mul_cancel₀ hK.ne', one_smul]
  conv_lhs => rw [hA, hB]
  rw [EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_def, EuclideanSpace.cross_smul_left,
    EuclideanSpace.cross_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right]; ring

/-- Ambient tangent-projection formula for `sphericalAngle` of radially normalized points on a
sphere of positive radius `K⁻¹`. -/
theorem sphericalAngle_unitSphereRadial_symm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ} (hK : 0 < K) (B A C : Metric.sphere (0 : E) K⁻¹) :
    let u := (Homeomorph.unitSphereRadial E (inv_pos.mpr hK)).symm
    sphericalAngle (u B) (u A) (u C) =
      angle (B.1 - (K ^ 2 * ⟪A.1, B.1⟫) • A.1) (C.1 - (K ^ 2 * ⟪A.1, C.1⟫) • A.1) := by
  dsimp only
  have hBA : K • B.1 - ⟪K • A.1, K • B.1⟫ • (K • A.1) = K • (B.1 - (K ^ 2 * ⟪A.1, B.1⟫) • A.1) := by
    rw [real_inner_smul_left, real_inner_smul_right]; module
  have hCA : K • C.1 - ⟪K • A.1, K • C.1⟫ • (K • A.1) = K • (C.1 - (K ^ 2 * ⟪A.1, C.1⟫) • A.1) := by
    rw [real_inner_smul_left, real_inner_smul_right]; module
  rw [sphericalAngle_def, Homeomorph.coe_unitSphereRadial_symm_apply,
    Homeomorph.coe_unitSphereRadial_symm_apply, Homeomorph.coe_unitSphereRadial_symm_apply,
    inv_inv, hBA, hCA, angle_smul_smul hK.ne']

/-- **Full radius-`K⁻¹` isosceles existence, uniqueness, and opposite-orientation theorem**:
for `K > 0`, `A, B : Metric.sphere 0 K⁻¹` with `0 < Metric.sphericalDist K⁻¹ A B` and
`K * Metric.sphericalDist K⁻¹ A B ≤ α < π`, there exist two distinct apex points `C₁, C₂` on
`Metric.sphere 0 K⁻¹` with legs `K⁻¹ * isoscelesSphericalLeg (K * d) α`, base angle `≤ π / 2`,
apex angle `α`, opposite scalar triple products, and uniqueness (`C = C₁ ∨ C = C₂`). -/
theorem exists_two_isoscelesSphericalApex_sphere {K : ℝ} (hK : 0 < K)
    {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹}
    (hd₀ : 0 < Metric.sphericalDist K⁻¹ A B)
    {α : ℝ} (hdα : K * Metric.sphericalDist K⁻¹ A B ≤ α) (hαπ : α < π) :
    let u := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm
    let d := Metric.sphericalDist K⁻¹ A B
    ∃ C₁ C₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹,
      C₁ ≠ C₂ ∧ LinearIndependent ℝ ![A.1, B.1, C₁.1] ∧ LinearIndependent ℝ ![A.1, B.1, C₂.1] ∧
      Metric.sphericalDist K⁻¹ A C₁ = K⁻¹ * isoscelesSphericalLeg (K * d) α ∧
      Metric.sphericalDist K⁻¹ B C₁ = K⁻¹ * isoscelesSphericalLeg (K * d) α ∧
      Metric.sphericalDist K⁻¹ A C₂ = K⁻¹ * isoscelesSphericalLeg (K * d) α ∧
      Metric.sphericalDist K⁻¹ B C₂ = K⁻¹ * isoscelesSphericalLeg (K * d) α ∧
      sphericalAngle (u C₁) (u A) (u B) ≤ π / 2 ∧ sphericalAngle (u C₂) (u A) (u B) ≤ π / 2 ∧
      sphericalAngle (u B) (u C₁) (u A) = α ∧ sphericalAngle (u B) (u C₂) (u A) = α ∧
      0 < EuclideanSpace.tripleProd C₁.1 A.1 B.1 ∧
      EuclideanSpace.tripleProd C₂.1 A.1 B.1 = -EuclideanSpace.tripleProd C₁.1 A.1 B.1 ∧
      EuclideanSpace.tripleProd C₂.1 A.1 B.1 < 0 ∧
      (∀ C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹,
        LinearIndependent ℝ ![A.1, B.1, C.1] →
        Metric.sphericalDist K⁻¹ A C = Metric.sphericalDist K⁻¹ B C →
        sphericalAngle (u C) (u A) (u B) ≤ π / 2 →
        sphericalAngle (u B) (u C) (u A) = α → C = C₁ ∨ C = C₂) := by
  set r := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK); set u := r.symm
  have hAB := angle_unitSphereRadial_symm_eq hK A B
  obtain ⟨hli₁, hli₂, ha₁, hb₁, ha₂, hb₂, hbase₁, hbase₂, hapex₁, hapex₂, htp₁, htp₂_eq,
    htp₂_neg, hne⟩ := isoscelesSphericalApex_spec (hAB.symm ▸ mul_pos hK hd₀) (hAB.symm ▸ hdα) hαπ
  set v₁ := isoscelesSphericalApexPos (u A) (u B) α
  set v₂ := isoscelesSphericalApexNeg (u A) (u B) α; set C₁ := r v₁; set C₂ := r v₂
  have hr_dist : ∀ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹,
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphericalDist K⁻¹ X (r v) = K⁻¹ * angle (u X).1 v.1 := fun X v ↦ by
    rw [Metric.sphericalDist_apply, Homeomorph.coe_unitSphereRadial_apply]
    have hX : X.1 = K⁻¹ • (u X).1 := by
      rw [Homeomorph.coe_unitSphereRadial_symm_apply, inv_inv, smul_smul,
        inv_mul_cancel₀ hK.ne', one_smul]
    conv_lhs => rw [hX]; rw [angle_smul_smul (inv_pos.mpr hK).ne']
  have hC₁ : u C₁ = v₁ := r.symm_apply_apply v₁; have hC₂ : u C₂ = v₂ := r.symm_apply_apply v₂
  refine ⟨C₁, C₂, fun heq ↦ hne (r.injective heq),
    (li_unitSphereRadial_iff hK A B C₁).mpr (hC₁ ▸ hli₁),
    (li_unitSphereRadial_iff hK A B C₂).mpr (hC₂ ▸ hli₂), by rw [hr_dist A v₁, ha₁, hAB],
    by rw [hr_dist B v₁, hb₁, hAB], by rw [hr_dist A v₂, ha₂, hAB], by rw [hr_dist B v₂, hb₂, hAB],
    hC₁ ▸ hbase₁, hC₂ ▸ hbase₂, hC₁ ▸ hapex₁, hC₂ ▸ hapex₂,
    by rw [tripleProd_unitSphereRadial hK A B v₁]; exact mul_pos (pow_pos (inv_pos.mpr hK) 3) htp₁,
    by rw [tripleProd_unitSphereRadial hK A B v₁, tripleProd_unitSphereRadial hK A B v₂,
      htp₂_eq]; ring,
    by rw [tripleProd_unitSphereRadial hK A B v₂]
       exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hK) 3) htp₂_neg,
    fun C hliC hdistC hbaseC hapexC ↦ ?_⟩
  have hisosc : angle (u A).1 (u C).1 = angle (u B).1 (u C).1 := by
    dsimp only [u]
    rw [angle_unitSphereRadial_symm_eq hK A C, angle_unitSphereRadial_symm_eq hK B C, hdistC]
  rcases eq_isoscelesSphericalApexPos_or_neg ((li_unitSphereRadial_iff hK A B C).mp hliC)
    hisosc hbaseC hapexC with h1 | h2
  · left; exact u.injective (h1.trans hC₁.symm)
  · right; exact u.injective (h2.trans hC₂.symm)

/-- Radius-`K⁻¹` impossibility when `α < K * Metric.sphericalDist K⁻¹ A B`. -/
theorem not_exists_isoscelesSphericalApex_sphere_of_lt
    {K : ℝ} (hK : 0 < K) {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹}
    {α : ℝ} (hαd : α < K * Metric.sphericalDist K⁻¹ A B) :
    let u := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm
    ¬ ∃ C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹, LinearIndependent ℝ ![A.1, B.1, C.1] ∧
      Metric.sphericalDist K⁻¹ A C = Metric.sphericalDist K⁻¹ B C ∧
      sphericalAngle (u B) (u C) (u A) = α := by
  dsimp only; rintro ⟨C, hli, hdist, hapex⟩
  set u := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm
  exact not_exists_isoscelesSphericalApex_of_lt (by rwa [angle_unitSphereRadial_symm_eq hK A B])
    ⟨u C, (li_unitSphereRadial_iff hK A B C).mp hli,
      by rw [angle_unitSphereRadial_symm_eq hK A C, angle_unitSphereRadial_symm_eq hK B C, hdist],
      hapex⟩

/-- **Radius-`K⁻¹` spherical isosceles existence equivalence**: on `Metric.sphere 0 K⁻¹`
(`K > 0`) with `0 < Metric.sphericalDist K⁻¹ A B` and `α < π`, a nondegenerate spherical isosceles
triangle on base `A, B` with base angle `≤ π / 2` and apex angle `α` exists if and only if
`K * Metric.sphericalDist K⁻¹ A B ≤ α`. -/
theorem exists_isoscelesSphericalApex_iff
    {K : ℝ} (hK : 0 < K) {A B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹}
    (hd₀ : 0 < Metric.sphericalDist K⁻¹ A B) {α : ℝ} (hαπ : α < π) :
    let u := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr hK)).symm
    (∃ C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) K⁻¹, LinearIndependent ℝ ![A.1, B.1, C.1] ∧
      Metric.sphericalDist K⁻¹ A C = Metric.sphericalDist K⁻¹ B C ∧
      sphericalAngle (u C) (u A) (u B) ≤ π / 2 ∧
      sphericalAngle (u B) (u C) (u A) = α) ↔ K * Metric.sphericalDist K⁻¹ A B ≤ α := by
  refine ⟨fun ⟨C, hli, hdist, _, hapex⟩ ↦ ?_, fun hdα ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    exact not_exists_isoscelesSphericalApex_sphere_of_lt hK hlt ⟨C, hli, hdist, hapex⟩
  · obtain ⟨C₁, _, _, hli₁, _, hdA₁, hdB₁, _, _, hbase₁, _, hapex₁, _⟩ :=
      exists_two_isoscelesSphericalApex_sphere hK hd₀ hdα hαπ
    exact ⟨C₁, hli₁, hdA₁.trans hdB₁.symm, hbase₁, hapex₁⟩
end RadiusScaling

/-! ### 4. Exact spherical excess formula, continuity, and `d → 0⁺` asymptotics -/

section Excess

/-- Exact spherical excess formula
$2 \arcsin\sqrt{\frac{1 + \cos \alpha}{1 + \cos d}} + \alpha - \pi$
for a spherical isosceles triangle on the unit sphere with base geodesic length `d`, apex angle
`α`, and base angles `≤ π / 2`. -/
@[expose] noncomputable def isoscelesSphericalExcess (d α : ℝ) : ℝ :=
  2 * arcsin (sqrt ((1 + cos α) / (1 + cos d))) + α - π

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.isoscelesSphericalExcess`. -/
theorem isoscelesSphericalExcess_def (d α : ℝ) : isoscelesSphericalExcess d α =
      2 * arcsin (sqrt ((1 + cos α) / (1 + cos d))) + α - π := rfl

@[simp, grind =] theorem isoscelesSphericalExcess_self {α : ℝ} (hα : α ∈ Ioo 0 π) :
    isoscelesSphericalExcess α α = α := by
  have hcos := neg_one_lt_cos_of_mem_Ico hα.1.le hα.2
  rw [isoscelesSphericalExcess_def, div_self (by linarith), sqrt_one, arcsin_one]; ring

@[simp, grind =] theorem isoscelesSphericalExcess_zero_left {α : ℝ} (hα : α ∈ Icc 0 π) :
    isoscelesSphericalExcess 0 α = 0 := by
  have hc_nn : 0 ≤ cos (α / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, pi_pos], by linarith [hα.2]⟩
  have hrad : √((1 + cos α) / (1 + cos 0)) = cos (α / 2) := by
    rw [cos_zero, show (1 : ℝ) + 1 = 2 by norm_num, one_add_cos_eq_two_mul_cos_half_sq α,
      mul_div_cancel_left₀ _ two_ne_zero, sqrt_sq hc_nn]
  rw [isoscelesSphericalExcess_def, hrad, ← sin_pi_div_two_sub,
    arcsin_sin (by linarith [hα.2, pi_pos]) (by linarith [hα.1])]; ring

/-- **Exact spherical excess formula**: every nondegenerate isosceles
spherical triangle `(A, B, C)` on `Metric.sphere 0 1` with `angle A.1 C.1 = angle B.1 C.1`,
base angle `sphericalAngle C A B ≤ π / 2`, and apex angle `sphericalAngle B C A = α` satisfies
`sphericalExcess A B C = isoscelesSphericalExcess (angle A.1 B.1) α`. -/
theorem sphericalExcess_eq_isoscelesSphericalExcess
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {α : ℝ}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) (hisosc : angle A.1 C.1 = angle B.1 C.1)
    (hbase : sphericalAngle C A B ≤ π / 2) (hapex : sphericalAngle B C A = α) :
    sphericalExcess A B C = isoscelesSphericalExcess (angle A.1 B.1) α := by
  obtain ⟨_, hd₀, hdπ⟩ := angle_bounds_of_pair_li (pair_li_of_triple_li hli); set d := angle A.1 B.1
  have hlaws := spherical_law_of_cosines A.1 B.1 C.1 (norm_unit_sphere3 A) (norm_unit_sphere3 B)
    (norm_unit_sphere3 C) hli (angle B.1 C.1) (angle C.1 A.1) (angle A.1 B.1)
    (sphericalAngle B A C) (sphericalAngle C B A) (sphericalAngle A C B) rfl (angle_comm C.1 A.1)
    rfl (sphericalAngle_def B A C) (by rw [sphericalAngle_comm, sphericalAngle_def])
    (sphericalAngle_def A C B)
  have hbase_symm : sphericalAngle B A C = sphericalAngle C B A := by
    have hli_BCA : LinearIndependent ℝ ![B.1, C.1, A.1] := by
      convert hli.comp ![1, 2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
    have hli_CAB : LinearIndependent ℝ ![C.1, A.1, B.1] := by
      convert hli.comp ![2, 0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
    rw [sphericalAngle_eq_sphericalTriangleAngle hli_BCA,
      sphericalAngle_eq_sphericalTriangleAngle hli_CAB, angle_comm C.1 A.1, hisosc,
      sphericalTriangleAngle_comm]
  have h1pd_pos : 0 < 1 + cos d := by
    have hcd2 : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    rw [one_add_cos_eq_two_mul_cos_half_sq d]; positivity
  have hcosα : cos α = -(cos (sphericalAngle C A B)) ^ 2 +
      (sin (sphericalAngle C A B)) ^ 2 * cos d := by
    have hlaw := hlaws.2.2.2.2.2
    rw [sphericalAngle_comm A C B, hapex, ← hbase_symm, sphericalAngle_comm B A C] at hlaw; linarith
  have hsin_β_sq : sin (sphericalAngle C A B) ^ 2 = (1 + cos α) / (1 + cos d) := by
    have hcs := sin_sq_add_cos_sq (sphericalAngle C A B)
    exact (eq_div_iff h1pd_pos.ne').mpr (by linarith :
      sin (sphericalAngle C A B) ^ 2 * (1 + cos d) = 1 + cos α)
  have hsin_β : sin (sphericalAngle C A B) = √((1 + cos α) / (1 + cos d)) :=
    eq_of_sq_eq_nonneg (by rw [sphericalAngle_def]; exact sin_angle_nonneg _ _) (sqrt_nonneg _)
      (by rw [hsin_β_sq, sq_sqrt (div_nonneg (by linarith [neg_one_le_cos α]) h1pd_pos.le)])
  have h0_le : 0 ≤ sphericalAngle C A B := by rw [sphericalAngle_def]; exact angle_nonneg _ _
  have hβ_eq : sphericalAngle C A B = arcsin (√((1 + cos α) / (1 + cos d))) := by
    rw [← hsin_β, arcsin_sin (by linarith [pi_pos]) hbase]
  rw [sphericalExcess_def, ← hbase_symm, sphericalAngle_comm B A C, hβ_eq,
    sphericalAngle_comm A C B, hapex, isoscelesSphericalExcess_def]; ring

/-- Strict positivity of `isoscelesSphericalExcess d α` for `0 < d ≤ α < π`. -/
theorem isoscelesSphericalExcess_pos {d α : ℝ} (hd₀ : 0 < d) (hdα : d ≤ α) (hαπ : α < π) :
    0 < isoscelesSphericalExcess d α := by
  have hdπ : d < π := lt_of_le_of_lt hdα hαπ
  have hcos_d : cos d ∈ Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_cos_of_mem_Ico hd₀.le hdπ,
    cos_zero ▸ strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hd₀.le, hdπ.le⟩ hd₀⟩
  obtain ⟨A₀, B₀, _, hA₀, hB₀, _, _, _, hAB, _, _⟩ := exists_unit_vectors_inner_eq hcos_d
    (by nlinarith [hcos_d.1, hcos_d.2] : 0 < 1 + 2 * 0 * 0 * cos d - 0 ^ 2 - 0 ^ 2 - cos d ^ 2)
  let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨A₀, mem_sphere_zero_iff_norm.mpr hA₀⟩
  let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨B₀, mem_sphere_zero_iff_norm.mpr hB₀⟩
  have hd_eq : angle A.1 B.1 = d := by rw [InnerProductGeometry.angle, hA₀, hB₀, mul_one, div_one,
    show ⟪A.1, B.1⟫ = cos d from hAB, arccos_cos hd₀.le hdπ.le]
  have hspec := isoscelesSphericalApex_spec (hd_eq.symm ▸ hd₀) (hd_eq.symm ▸ hdα) hαπ
  rw [← hd_eq, ← sphericalExcess_eq_isoscelesSphericalExcess hspec.1
    (hspec.2.2.1.trans hspec.2.2.2.1.symm) hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1]
  exact sphericalExcess_pos hspec.1

/-- Joint continuity of `(d, α) ↦ isoscelesSphericalExcess d α` on `0 ≤ d ≤ α < π`. -/
theorem continuousOn_isoscelesSphericalExcess_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ isoscelesSphericalExcess p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < π} := fun p hp ↦ by
  have hcos := neg_one_lt_cos_of_mem_Ico hp.1 (lt_of_le_of_lt hp.2.1 hp.2.2)
  have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ (1 + cos q.2) / (1 + cos q.1)) p :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
  have heq : (fun q : ℝ × ℝ ↦ isoscelesSphericalExcess q.1 q.2) =
      ((fun _ ↦ (2 : ℝ)) * fun q ↦ arcsin √((1 + cos q.2) / (1 + cos q.1))) +
        Prod.snd - fun _ ↦ π := by ext q; exact isoscelesSphericalExcess_def q.1 q.2
  rw [heq]; exact (((continuousAt_const.mul hdiv.sqrt.arcsin).add continuousAt_snd).sub
    continuousAt_const).continuousWithinAt

/-- Continuity of `d ↦ isoscelesSphericalExcess d α` on `[0, α]` whenever `α < π`. -/
theorem continuousOn_isoscelesSphericalExcess {α : ℝ} (hα : α < π) :
    ContinuousOn (fun d ↦ isoscelesSphericalExcess d α) (Icc 0 α) := fun d hd ↦ by
  have hcos := neg_one_lt_cos_of_mem_Ico hd.1 (lt_of_le_of_lt hd.2 hα)
  have hdiv : ContinuousAt (fun t : ℝ ↦ (1 + cos α) / (1 + cos t)) d :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by linarith)
  have heq : (fun t : ℝ ↦ isoscelesSphericalExcess t α) =
      ((fun _ ↦ (2 : ℝ)) * fun t ↦ arcsin √((1 + cos α) / (1 + cos t))) + fun _ ↦ α - π := by
    ext t; simp only [Pi.add_apply, Pi.mul_apply, isoscelesSphericalExcess_def]; ring
  rw [heq]
  exact ((continuousAt_const.mul hdiv.sqrt.arcsin).add continuousAt_const).continuousWithinAt

/-- Small-base asymptotic `isoscelesSphericalExcess d α / d ^ 2 → (1 / 4) * (tan (α / 2))⁻¹`
as `d → 0⁺` for any apex angle `α ∈ (0, π)`. -/
theorem tendsto_isoscelesSphericalExcess_div_sq {α : ℝ} (hα : α ∈ Ioo 0 π) :
    Tendsto (fun d ↦ isoscelesSphericalExcess d α / d ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℝ) * (tan (α / 2))⁻¹)) := by
  set c := cos (α / 2); set s := sin (α / 2)
  have hc_pos : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], by linarith [hα.2]⟩
  have hc_lt : c < 1 := cos_half_lt_one hα.1 hα.2
  have hs_pos : 0 < s := sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, pi_pos])
  let ψ : ℝ → ℝ := fun t ↦ 2 * arcsin (c / t)
  have hψ_deriv : HasDerivAt ψ (-2 * (tan (α / 2))⁻¹) 1 := by
    have harc := (hasDerivAt_arcsin (x := c / 1) (by rw [div_one]; linarith)
      (by rw [div_one]; linarith)).comp 1 (by
        simpa using (hasDerivAt_const (1 : ℝ) c).fun_div (hasDerivAt_id' 1) one_ne_zero)
    refine (harc.const_mul 2).congr_deriv ?_
    have hrt : √(1 - (c / 1) ^ 2) = s := eq_of_sq_eq_nonneg (sqrt_nonneg _) hs_pos.le <| by
      rw [div_one, sq_sqrt (by nlinarith [hc_pos, hc_lt])]; linarith [sin_sq_add_cos_sq (α / 2)]
    rw [hrt, tan_eq_sin_div_cos, inv_div]; dsimp [c, s]; field_simp [hs_pos.ne']
  have hψ_slope : Tendsto (fun t ↦ (ψ t - ψ 1) / (t - 1)) (𝓝[≠] 1)
      (𝓝 (-2 * (tan (α / 2))⁻¹)) := by simpa [slope_fun_def_field] using hψ_deriv.tendsto_slope
  have hcos_nhds : Tendsto (fun d : ℝ ↦ cos (d / 2)) (𝓝[>] 0) (𝓝[≠] 1) := by
    have hc : Continuous fun d : ℝ ↦ cos (d / 2) := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with d hd; exact (cos_half_lt_one hd.1 hd.2).ne
  have hsinc_lim : Tendsto (fun d : ℝ ↦ -(1 / 8 : ℝ) * sinc (d / 4) ^ 2) (𝓝[>] 0)
      (𝓝 (-(1 / 8 : ℝ))) := by
    have hc : Continuous (fun d : ℝ ↦ -(1 / 8 : ℝ) * sinc (d / 4) ^ 2) :=
      continuous_const.mul ((continuous_sinc.comp (continuous_id.div_const 4)).pow 2)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul_lim := (hψ_slope.comp hcos_nhds).mul hsinc_lim
  have hlim_eq : (-2 * (tan (α / 2))⁻¹) * -(1 / 8 : ℝ) = (1 / 4 : ℝ) * (tan (α / 2))⁻¹ := by
    ring
  rw [hlim_eq] at hmul_lim; refine hmul_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with d hd
  have hd0 : 0 < d := hd.1; have hcd2_lt : cos (d / 2) < 1 := cos_half_lt_one hd0 hd.2
  have hcd2 : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hd0, pi_pos], by linarith [hd.2]⟩
  have hψ1 : ψ 1 = π - α := by
    dsimp [ψ]; rw [div_one, show c = sin (π / 2 - α / 2) from (sin_pi_div_two_sub _).symm,
      arcsin_sin (by linarith [hα.2, pi_pos]) (by linarith [hα.1])]; ring
  have hrad : √((1 + cos α) / (1 + cos d)) = c / cos (d / 2) := by
    rw [one_add_cos_eq_two_mul_cos_half_sq α, one_add_cos_eq_two_mul_cos_half_sq d,
      mul_div_mul_left _ _ two_ne_zero, ← div_pow, sqrt_sq (div_nonneg hc_pos.le hcd2.le)]
  have hex_eq : isoscelesSphericalExcess d α = ψ (cos (d / 2)) - ψ 1 := by
    rw [isoscelesSphericalExcess_def, hrad, hψ1]; dsimp [ψ]; ring
  have hsinc_eq : -(1 / 8 : ℝ) * sinc (d / 4) ^ 2 = (cos (d / 2) - 1) / d ^ 2 := by
    rw [sinc_of_ne_zero (by positivity)]
    have hh := one_sub_cos_eq_two_mul_sin_half_sq (d / 2)
    rw [show d / 2 / 2 = d / 4 by ring] at hh; field_simp [hd0.ne']; linarith
  dsimp only [Function.comp_def]; rw [hex_eq, hsinc_eq]
  field_simp [(by linarith : cos (d / 2) - 1 ≠ 0), hd0.ne']
end Excess

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses
private lemma angle_stdBasis_0_1 :
    angle (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      π / 2 := by
  have h01 : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫ = 0 := by simp [EuclideanSpace.inner_single_right]
  rw [InnerProductGeometry.angle, h01, zero_div, arccos_zero]

/-- Positive octant witness: for `A = e₀`, `B = e₁` (`d = π / 2`) and `α = π / 2`, the two
explicit apices are `e₂` and `-e₂`, with `isoscelesSphericalLeg (π / 2) (π / 2) = π / 2`,
`sphericalExcess A B C₁ = isoscelesSphericalExcess (π / 2) (π / 2) = π / 2`, and opposite
orientations. -/
private theorem isoscelesSpherical_octant_witness :
    let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    let C₁ := isoscelesSphericalApexPos A B (π / 2); let C₂ := isoscelesSphericalApexNeg A B (π / 2)
    angle A.1 B.1 = π / 2 ∧ C₁.1 = EuclideanSpace.single 2 1 ∧ C₂.1 = -EuclideanSpace.single 2 1 ∧
    isoscelesSphericalLeg (π / 2) (π / 2) = π / 2 ∧ LinearIndependent ℝ ![A.1, B.1, C₁.1] ∧
    sphericalExcess A B C₁ = π / 2 ∧ isoscelesSphericalExcess (π / 2) (π / 2) = π / 2 ∧
    0 < EuclideanSpace.tripleProd C₁.1 A.1 B.1 ∧
    EuclideanSpace.tripleProd C₂.1 A.1 B.1 = -EuclideanSpace.tripleProd C₁.1 A.1 B.1 := by
  let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hd : angle A.1 B.1 = π / 2 := angle_stdBasis_0_1
  have hd₀ : 0 < angle A.1 B.1 := by rw [hd]; positivity
  have hαπ : π / 2 < π := by linarith [pi_pos]
  have hleg := isoscelesSphericalLeg_self ⟨by positivity, hαπ⟩
  have hspec := isoscelesSphericalApex_spec hd₀ hd.le hαπ
  have hM : ‖A.1 + B.1‖ = √2 := by
    rw [norm_add_base, hd, show π / 2 / 2 = π / 4 by ring, cos_pi_div_four]; ring
  have hU : ‖B.1 - A.1‖ = √2 := by
    rw [norm_sub_base, hd, show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]; ring
  have hcross : ((‖A.1 + B.1‖)⁻¹ • (A.1 + B.1)).cross ((‖B.1 - A.1‖)⁻¹ • (B.1 - A.1)) =
      EuclideanSpace.single 2 1 := by
    rw [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, hM, hU, smul_smul,
      show (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) by
        have hsq := mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith]
    ext i; fin_cases i <;>
      simp [A, B, EuclideanSpace.ofLp_cross, cross_apply, EuclideanSpace.single]; norm_num
  have htan : tan (π / 2 / 2) / tan (π / 2 / 2) = 1 :=
    div_self (tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])).ne'
  have hC₁ : (isoscelesSphericalApexPos A B (π / 2)).1 = EuclideanSpace.single 2 1 := by
    rw [coe_isoscelesSphericalApexPos hd₀ hd.le hαπ, hd, hleg, cos_pi_div_two, zero_div,
      zero_smul, zero_add, htan, one_smul, hcross]
  have hC₂ : (isoscelesSphericalApexNeg A B (π / 2)).1 = -EuclideanSpace.single 2 1 := by
    rw [coe_isoscelesSphericalApexNeg hd₀ hd.le hαπ, hd, hleg, cos_pi_div_two, zero_div,
      zero_smul, zero_sub, htan, one_smul, hcross]
  have hex : sphericalExcess A B (isoscelesSphericalApexPos A B (π / 2)) = π / 2 := by
    rw [sphericalExcess_eq_isoscelesSphericalExcess hspec.1 (hspec.2.2.1.trans hspec.2.2.2.1.symm)
      hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1, hd,
      isoscelesSphericalExcess_self ⟨by positivity, hαπ⟩]
  exact ⟨hd, hC₁, hC₂, hleg, hspec.1, hex, isoscelesSphericalExcess_self ⟨by positivity, hαπ⟩,
    hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Positive non-right-angle witness (`d = π / 2`, `α = 2 * π / 3`): strictly acute leg `< π / 2`
and positive excess matching `isoscelesSphericalExcess`. -/
private theorem isoscelesSpherical_obtuse_apex_witness :
    let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    let C₁ := isoscelesSphericalApexPos A B (2 * π / 3)
    0 < angle A.1 B.1 ∧ angle A.1 B.1 < 2 * π / 3 ∧
    isoscelesSphericalLeg (angle A.1 B.1) (2 * π / 3) < π / 2 ∧
    LinearIndependent ℝ ![A.1, B.1, C₁.1] ∧ sphericalAngle B C₁ A = 2 * π / 3 ∧
    sphericalExcess A B C₁ = isoscelesSphericalExcess (π / 2) (2 * π / 3) ∧
    0 < sphericalExcess A B C₁ := by
  let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hd : angle A.1 B.1 = π / 2 := angle_stdBasis_0_1
  have hd₀ : 0 < angle A.1 B.1 := by rw [hd]; positivity
  have hd_lt : angle A.1 B.1 < 2 * π / 3 := hd ▸ by linarith [pi_pos]
  have hspec := isoscelesSphericalApex_spec hd₀ hd_lt.le (by linarith [pi_pos])
  have hex_eq := sphericalExcess_eq_isoscelesSphericalExcess hspec.1
    (hspec.2.2.1.trans hspec.2.2.2.1.symm) hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1
  rw [hd] at hex_eq; exact ⟨hd₀, hd_lt, isoscelesSphericalLeg_lt_pi_div_two hd₀.le hd_lt
    (by linarith [pi_pos]), hspec.1, hspec.2.2.2.2.2.2.2.2.1, hex_eq, sphericalExcess_pos hspec.1⟩

/-- Negative witness (`d = π / 2`, `α = π / 3`): no linearly independent isosceles spherical
triangle on base `(e₀, e₁)` can have apex angle `π / 3`. -/
private theorem not_exists_isoscelesSpherical_pi_div_three_witness :
    let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    angle A.1 B.1 = π / 2 ∧ ¬ ∃ C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![A.1, B.1, C.1] ∧ angle A.1 C.1 = angle B.1 C.1 ∧
      sphericalAngle B C A = π / 3 := by
  let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  exact ⟨angle_stdBasis_0_1, not_exists_isoscelesSphericalApex_of_lt
    (angle_stdBasis_0_1 ▸ by linarith [pi_pos])⟩
end Witnesses
end PaperLib.InnerProductGeometry
