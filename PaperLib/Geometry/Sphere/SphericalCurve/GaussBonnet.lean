module

public import PaperLib.Geometry.Sphere.SphericalCurve.DarbouxFrame
public import PaperLib.Geometry.Sphere.Triangle

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rodrigues Rotations, Punctured-Sphere Connection, and Spherical Gauss–Bonnet Closing

3D Rodrigues axis rotations (`PaperLib.InnerProductGeometry.axisRot`,
`PaperLib.InnerProductGeometry.axisRotIso`), the stereographic orthonormal frame and area 1-form on
`S² \ {-e₀}` (`PaperLib.InnerProductGeometry.puncturedSphereFrame₁`,
`PaperLib.InnerProductGeometry.puncturedSphereFrame₂`,
`PaperLib.InnerProductGeometry.sphereAreaForm`), complex Darboux holonomy
(`PaperLib.InnerProductGeometry.frameComplexCoord`), geodesic area integral
(`PaperLib.InnerProductGeometry.integral_sphereAreaForm_geodesic_eq_sphericalExcess`), and the
Gauss–Bonnet closing theorem
(`PaperLib.InnerProductGeometry.darbouxFrame_period_eq_axisRot_of_signedArea`) with the equatorial
witness `PaperLib.InnerProductGeometry.darbouxFrame_equator_two_pi_div_three_closes`.

## Main declarations

All definitions and theorems below live in namespace `PaperLib.InnerProductGeometry`:

* `axisRot`, `axisRot_def`, `axisRot_zero`, `axisRot_two_pi`, `axisRot_add`, `axisRot_self`,
  `axisRotIso`, `axisRotIso_apply`, `axisRotIso_zero`, `axisRotIso_two_pi`, `axisRotIso_trans`,
  `axisRotIso_symm`, `axisRotIso_pow_two_pi_div`, `axisRot_eq_of_eq_inner_of_angle`,
  `isRightHandedFrame3_axisRot`, `axisRot_cross3`, `tripleProduct3_axisRot`,
  `eq_of_isRightHandedFrame3_eq`, `eq_of_inner_tripleProduct3_eq`.
* `puncturedSphereFrame₁`, `puncturedSphereFrame₁_def`, `puncturedSphereFrame₁_e₀`,
  `puncturedSphereFrame₂`, `puncturedSphereFrame₂_def`, `puncturedSphereFrame₂_e₀`,
  `sphereAreaForm`, `sphereAreaForm_def`, `sphereAreaForm_smul_right`,
  `isRightHandedFrame3_puncturedSphereFrame`, `sphereAreaForm_greatCircle_through_e₀`,
  `hasDerivAt_puncturedSphereFrame_inner`, `frameComplexCoord`, `frameComplexCoord_def`,
  `norm_frameComplexCoord_eq_one`, `frameComplexCoord_darbouxPos_darbouxTan`,
  `frameComplexCoord_geodesic`, `frameComplexCoord_geodesic_tangent`.
* `integral_sphereAreaForm_geodesic_eq_sphericalExcess`,
  `darbouxFrame_period_eq_axisRot_of_signedArea_mod`,
  `darbouxFrame_period_eq_axisRot_of_signedArea`,
  `darbouxFrame_equator_two_pi_div_three_closes`.
-/

public section

noncomputable section

open Filter InnerProductGeometry intervalIntegral MeasureTheory Set Topology
open scoped Real Interval RealInnerProductSpace EuclideanSpace

namespace PaperLib.InnerProductGeometry

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
local notation "e₂" => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

section RodriguesRotation

private lemma tripleProduct3_eq_tripleProd (u v w : ℝ³) :
    tripleProduct3 u v w = EuclideanSpace.tripleProd u v w := by
  rw [tripleProduct3_def, EuclideanSpace.tripleProd_def, cross3_def, EuclideanSpace.cross_def]

private lemma inner_self_one {u : ℝ³} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

/-- Rodrigues rotation formula around axis `C : ℝ³` by angle `θ : ℝ` applied to `v : ℝ³`. -/
def axisRot (C : ℝ³) (θ : ℝ) (v : ℝ³) : ℝ³ :=
  Real.cos θ • v + Real.sin θ • cross3 C v + ((1 - Real.cos θ) * ⟪C, v⟫) • C

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.axisRot`. -/
lemma axisRot_def (C : ℝ³) (θ : ℝ) (v : ℝ³) : axisRot C θ v =
    Real.cos θ • v + Real.sin θ • cross3 C v + ((1 - Real.cos θ) * ⟪C, v⟫) • C := by rfl

@[simp] theorem axisRot_zero (C v : ℝ³) : axisRot C 0 v = v := by simp [axisRot_def]

@[simp] theorem axisRot_two_pi (C v : ℝ³) : axisRot C (2 * Real.pi) v = v := by simp [axisRot_def]

/-- Integer multiples of `2π` act trivially under `axisRot`. -/
theorem axisRot_int_mul_two_pi (C : ℝ³) (k : ℤ) (v : ℝ³) :
    axisRot C ((k : ℝ) * (2 * Real.pi)) v = v := by
  simp [axisRot_def, show Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 from
    (by simpa [mul_comm] using Real.cos_periodic.int_mul k 0),
    show Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 from
    (by simpa [mul_comm] using Real.sin_periodic.int_mul k 0)]

/-- Additivity of `axisRot C θ` in the vector argument. -/
theorem axisRot_add_right (C : ℝ³) (θ : ℝ) (u v : ℝ³) :
    axisRot C θ (u + v) = axisRot C θ u + axisRot C θ v := by
  simp only [axisRot_def, smul_add, cross3_add_right, inner_add_right, mul_add, add_smul]; module

/-- Scalar homogeneity of `axisRot C θ` in the vector argument. -/
theorem axisRot_smul_right (C : ℝ³) (θ c : ℝ) (v : ℝ³) :
    axisRot C θ (c • v) = c • axisRot C θ v := by
  simp only [axisRot_def, smul_add, cross3_smul_right, real_inner_smul_right, smul_smul]
  rw [mul_comm c (Real.cos θ), mul_comm c (Real.sin θ),
    show (1 - Real.cos θ) * (c * ⟪C, v⟫) = c * ((1 - Real.cos θ) * ⟪C, v⟫) by ring]

/-- Around a unit axis `C`, `axisRot C θ` fixes `C`. -/
theorem axisRot_self {C : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ) : axisRot C θ C = C := by
  rw [axisRot_def, cross3_self, smul_zero, add_zero, inner_self_one hC, mul_one,
    ← add_smul, add_sub_cancel, one_smul]

/-- Around a unit axis `C`, `axisRot C θ` preserves the inner product with `C`. -/
theorem inner_self_axisRot {C : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ) (v : ℝ³) :
    ⟪C, axisRot C θ v⟫ = ⟪C, v⟫ := by
  rw [axisRot_def, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_self_cross3, inner_self_one hC]; ring

/-- Composition law for Rodrigues rotations around a common unit axis `C`. -/
theorem axisRot_add {C : ℝ³} (hC : ‖C‖ = 1) (θ₁ θ₂ : ℝ) (v : ℝ³) :
    axisRot C (θ₁ + θ₂) v = axisRot C θ₁ (axisRot C θ₂ v) := by
  have hcross : cross3 C (axisRot C θ₂ v) =
      Real.cos θ₂ • cross3 C v + (Real.sin θ₂ * ⟪C, v⟫) • C - Real.sin θ₂ • v := by
    rw [axisRot_def, cross3_add_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_smul_right, cross3_self, smul_zero, add_zero, cross3_cross3_right,
      inner_self_one hC, one_smul, smul_sub, smul_smul]; module
  rw [axisRot_def, Real.cos_add, Real.sin_add]
  conv_rhs => rw [axisRot_def, inner_self_axisRot hC θ₂ v, hcross]
  nth_rw 1 [axisRot_def]; simp only [smul_add, smul_sub, smul_smul]; module

/-- Around a unit axis `C`, `axisRot C θ` preserves the Euclidean inner product. -/
theorem inner_axisRot_axisRot {C : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ) (u v : ℝ³) :
    ⟪axisRot C θ u, axisRot C θ v⟫ = ⟪u, v⟫ := by
  have hskew : ⟪u, cross3 C v⟫ + ⟪cross3 C u, v⟫ = 0 := by
    rw [← tripleProduct3_def, tripleProduct3_swap_left, tripleProduct3_eq_inner_cross3_left]; ring
  rw [axisRot_def, axisRot_def]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_self_cross3, inner_cross3_left_self, inner_self_one hC,
    inner_cross3_cross3]; rw [real_inner_comm C u]
  linear_combination (⟪u, v⟫ - ⟪C, u⟫ * ⟪C, v⟫) * Real.sin_sq_add_cos_sq θ +
    (Real.cos θ * Real.sin θ) * hskew

/-- Around a unit axis `C`, `axisRot C θ` preserves Euclidean norms. -/
theorem norm_axisRot {C : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ) (v : ℝ³) : ‖axisRot C θ v‖ = ‖v‖ := by
  nlinarith [norm_nonneg (axisRot C θ v), norm_nonneg v, show ‖axisRot C θ v‖ ^ 2 = ‖v‖ ^ 2 from
    (by simp only [← real_inner_self_eq_norm_sq, inner_axisRot_axisRot hC])]

/-- Rodrigues rotation around a unit axis `C : ℝ³` bundled as `ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
def axisRotIso (C : ℝ³) (hC : ‖C‖ = 1) (θ : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun := axisRot C θ; invFun := axisRot C (-θ)
  map_add' := axisRot_add_right C θ; map_smul' c v := axisRot_smul_right C θ c v
  left_inv v := by rw [← axisRot_add hC (-θ) θ v, neg_add_cancel, axisRot_zero]
  right_inv v := by rw [← axisRot_add hC θ (-θ) v, add_neg_cancel, axisRot_zero]
  norm_map' := norm_axisRot hC θ

@[simp] theorem axisRotIso_apply (C : ℝ³) (hC : ‖C‖ = 1) (θ : ℝ) (v : ℝ³) :
    axisRotIso C hC θ v = axisRot C θ v := by rfl

@[simp] theorem axisRotIso_zero (C : ℝ³) (hC : ‖C‖ = 1) : axisRotIso C hC 0 = 1 :=
  LinearIsometryEquiv.ext fun v ↦ axisRot_zero C v

@[simp] theorem axisRotIso_two_pi (C : ℝ³) (hC : ‖C‖ = 1) :
    axisRotIso C hC (2 * Real.pi) = 1 := LinearIsometryEquiv.ext fun v ↦ axisRot_two_pi C v

@[simp] theorem axisRotIso_symm (C : ℝ³) (hC : ‖C‖ = 1) (θ : ℝ) :
    (axisRotIso C hC θ).symm = axisRotIso C hC (-θ) := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Integer multiples of `2π` give the identity `LinearIsometryEquiv`. -/
theorem axisRotIso_int_mul_two_pi (C : ℝ³) (hC : ‖C‖ = 1) (k : ℤ) :
    axisRotIso C hC ((k : ℝ) * (2 * Real.pi)) = 1 :=
  LinearIsometryEquiv.ext fun v ↦ axisRot_int_mul_two_pi C k v

/-- Composition of `axisRotIso` around the same unit axis adds the angles. -/
theorem axisRotIso_trans (C : ℝ³) (hC : ‖C‖ = 1) (θ₁ θ₂ : ℝ) :
    (axisRotIso C hC θ₁).trans (axisRotIso C hC θ₂) = axisRotIso C hC (θ₁ + θ₂) :=
  LinearIsometryEquiv.ext fun v ↦ by
    simp only [LinearIsometryEquiv.trans_apply, axisRotIso_apply]
    rw [← axisRot_add hC θ₂ θ₁ v, add_comm]

/-- Multiplication of `axisRotIso` around the same unit axis adds the angles. -/
theorem axisRotIso_mul (C : ℝ³) (hC : ‖C‖ = 1) (θ₁ θ₂ : ℝ) :
    axisRotIso C hC θ₁ * axisRotIso C hC θ₂ = axisRotIso C hC (θ₁ + θ₂) :=
  LinearIsometryEquiv.ext fun v ↦ by
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, axisRotIso_apply]
    rw [← axisRot_add hC θ₁ θ₂ v]

/-- Natural powers of `axisRotIso C hC θ` multiply the rotation angle by `n`. -/
theorem axisRotIso_pow (C : ℝ³) (hC : ‖C‖ = 1) (θ : ℝ) (n : ℕ) :
    (axisRotIso C hC θ) ^ n = axisRotIso C hC ((n : ℝ) * θ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, axisRotIso_mul, Nat.cast_succ, add_mul, one_mul]

/-- Rational submultiple `σ * (2π / n)` rotations have order dividing `n` in `ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
theorem axisRotIso_pow_two_pi_div (C : ℝ³) (hC : ‖C‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (n : ℕ) : (axisRotIso C hC (σ * (2 * Real.pi / (n : ℝ)))) ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [axisRotIso_pow, show (n : ℝ) * (σ * (2 * Real.pi / (n : ℝ))) = σ * (2 * Real.pi) by
    field_simp]
  rcases hσ with rfl | rfl
  · simp only [one_mul]; exact axisRotIso_two_pi C hC
  · simpa using axisRotIso_int_mul_two_pi C hC (-1)

/-- Continuous linear map version of `axisRotIso_pow_two_pi_div`. -/
theorem toContinuousLinearMap_axisRotIso_pow_two_pi_div (C : ℝ³) (hC : ‖C‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) :
    ((axisRotIso C hC (σ * (2 * Real.pi / (n : ℝ)))).toContinuousLinearMap) ^ n = 1 := by
  have hpow : ∀ k : ℕ, (axisRotIso C hC (σ * (2 * Real.pi / (n : ℝ)))).toContinuousLinearMap ^ k =
      ((axisRotIso C hC (σ * (2 * Real.pi / (n : ℝ)))) ^ k).toContinuousLinearMap := fun k ↦ by
    induction k with
    | zero => exact ContinuousLinearMap.ext fun _ ↦ rfl
    | succ k ih => rw [pow_succ, ih, pow_succ]; exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hpow n, axisRotIso_pow_two_pi_div C hC hσ n]; exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- Transporting `A` to `B` around an equidistant unit axis `C` by `σ * sphericalAngle B C A`. -/
theorem axisRot_eq_of_eq_inner_of_angle {A B C : Metric.sphere (0 : ℝ³) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) (hinner : ⟪C.1, A.1⟫ = ⟪C.1, B.1⟫) :
    let x := sphericalAngle B C A; let σ : ℝ := if 0 ≤ tripleProduct3 C.1 A.1 B.1 then 1 else -1
    axisRot C.1 (σ * x) A.1 = B.1 := by
  intro x σ; have hA := mem_sphere_zero_iff_norm.1 A.2; have hB := mem_sphere_zero_iff_norm.1 B.2
  have hC := mem_sphere_zero_iff_norm.1 C.2; have hCC := inner_self_one hC
  set c := ⟪C.1, A.1⟫; set wA := A.1 - c • C.1; set wB := B.1 - c • C.1
  have hwA_orth : ⟪C.1, wA⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hCC, mul_one, sub_self]
  have hwB_orth : ⟪C.1, wB⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hCC, mul_one, ← hinner, sub_self]
  have hw_sq : ∀ {P : ℝ³}, ‖P‖ = 1 → ⟪C.1, P⟫ = c → ‖P - c • C.1‖ ^ 2 = 1 - c ^ 2 :=
    fun {P} hP hCP ↦ by rw [norm_sub_sq_real, hP, norm_smul, hC, mul_one, Real.norm_eq_abs,
      sq_abs, real_inner_smul_right, real_inner_comm C.1 P, hCP]; ring
  have hwA_pos : 0 < ‖wA‖ := norm_pos_iff.2 fun h0 ↦ one_ne_zero (Fintype.linearIndependent_iff.1
    hli ![1, 0, -c] (by simpa [Fin.sum_univ_three, wA, neg_smul, ← sub_eq_add_neg] using h0) 0)
  have hw_ne := hwA_pos.ne'
  have hw_norm : ‖wB‖ = ‖wA‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [hw_sq hB hinner.symm, hw_sq hA rfl])
  have hx_eq : x = angle wA wB := by dsimp [x]; rw [sphericalAngle_def, ← hinner, angle_comm]
  let u₁ := ‖wA‖⁻¹ • wA; let u₂ := cross3 C.1 u₁
  have hfr : IsRightHandedFrame3 C.1 u₁ u₂ := (isRightHandedFrame3_iff _ _ _).2 ⟨hC, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwA_pos), inv_mul_cancel₀ hw_ne],
    by simp [u₁, real_inner_smul_right, hwA_orth], rfl⟩
  have hu₁_wB : ⟪u₁, wB⟫ = ‖wA‖ * Real.cos x := by
    rw [real_inner_smul_left, hx_eq, ← cos_angle_mul_norm_mul_norm, hw_norm]; field_simp [hw_ne]
  have hcr : cross3 C.1 wA = cross3 C.1 A.1 := by
    simp [wA, cross3_sub_right, cross3_smul_right, cross3_self]
  have hu₂_wB : ⟪u₂, wB⟫ = tripleProduct3 C.1 A.1 B.1 / ‖wA‖ := by
    rw [tripleProduct3_eq_inner_cross3_left, ← hcr, show ⟪cross3 C.1 wA, B.1⟫ = ⟪cross3 C.1 wA, wB⟫
      from (by dsimp [wB]; rw [inner_sub_right, real_inner_smul_right, inner_cross3_left_self,
        mul_zero, sub_zero]), show u₂ = ‖wA‖⁻¹ • cross3 C.1 wA by simp [u₂, u₁],
      real_inner_smul_left]; field_simp [hw_ne]
  have hwB_exp : wB = ⟪u₁, wB⟫ • u₁ + ⟪u₂, wB⟫ • u₂ := by
    have h := hfr.eq_inner_smul_add wB; rwa [hwB_orth, zero_smul, zero_add] at h
  have hσsq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hu₂_val : ⟪u₂, wB⟫ = σ * (‖wA‖ * Real.sin x) := by
    have hwB_nsq : ‖wB‖ ^ 2 = ⟪u₁, wB⟫ ^ 2 + ⟪u₂, wB⟫ ^ 2 := by
      conv_lhs => rw [hwB_exp, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hfr.inner_n_n, hfr.inner_b_b, hfr.inner_n_b, hfr.inner_b_n]; ring
    have hu₂_sq : (σ * ⟪u₂, wB⟫) ^ 2 = (‖wA‖ * Real.sin x) ^ 2 := by
      rw [hw_norm, hu₁_wB] at hwB_nsq; rw [mul_pow, hσsq, one_mul]
      linear_combination -hwB_nsq - ‖wA‖ ^ 2 * Real.sin_sq_add_cos_sq x
    have hsgn : 0 ≤ σ * ⟪u₂, wB⟫ := by
      rw [hu₂_wB, mul_div_assoc']; refine div_nonneg ?_ hwA_pos.le
      dsimp [σ]; split_ifs <;> linarith
    have heq : σ * ⟪u₂, wB⟫ = ‖wA‖ * Real.sin x := by
      nlinarith [mul_nonneg hwA_pos.le (hx_eq ▸ sin_angle_nonneg _ _)]
    calc ⟪u₂, wB⟫ = σ * (σ * ⟪u₂, wB⟫) := by rw [← mul_assoc, ← sq, hσsq, one_mul]
      _ = σ * (‖wA‖ * Real.sin x) := by rw [heq]
  have hwB_rot : wB = Real.cos (σ * x) • wA + Real.sin (σ * x) • cross3 C.1 A.1 := by
    have hcos_σ : Real.cos (σ * x) = Real.cos x := by dsimp [σ]; split_ifs <;> simp
    have hsin_σ : Real.sin (σ * x) = σ * Real.sin x := by dsimp [σ]; split_ifs <;> simp
    conv_lhs => rw [hwB_exp, hu₁_wB, hu₂_val, ← hcos_σ,
      show σ * (‖wA‖ * Real.sin x) = ‖wA‖ * Real.sin (σ * x) by rw [hsin_σ]; ring]
    simp only [u₁, u₂, cross3_smul_right, hcr, smul_smul]
    rw [mul_right_comm ‖wA‖ (Real.cos (σ * x)) ‖wA‖⁻¹, mul_inv_cancel₀ hw_ne, one_mul,
      mul_right_comm ‖wA‖ (Real.sin (σ * x)) ‖wA‖⁻¹, mul_inv_cancel₀ hw_ne, one_mul]
  rw [axisRot_def, show Real.cos (σ * x) • A.1 + Real.sin (σ * x) • cross3 C.1 A.1 +
      ((1 - Real.cos (σ * x)) * ⟪C.1, A.1⟫) • C.1 = c • C.1 + (Real.cos (σ * x) • wA +
      Real.sin (σ * x) • cross3 C.1 A.1) by dsimp [c, wA]; simp only [smul_sub]; module,
    ← hwB_rot]; dsimp [wB]; abel

/-- Rodrigues rotation around a unit axis preserves the 3D cross product. -/
theorem axisRot_cross3 {C : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ) (u v : ℝ³) :
    axisRot C θ (cross3 u v) = cross3 (axisRot C θ u) (axisRot C θ v) := by
  have hCC := inner_self_one hC; let c := Real.cos θ; let s := Real.sin θ
  let u₀ := u - ⟪C, u⟫ • C; let v₀ := v - ⟪C, v⟫ • C
  have hCu₀ : ⟪C, u₀⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hCC, mul_one, sub_self]
  have hCv₀ : ⟪C, v₀⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hCC, mul_one, sub_self]
  have huv₀_par : cross3 u₀ v₀ = ⟪C, cross3 u₀ v₀⟫ • C := by
    have h := congrArg (cross3 C) (show cross3 C (cross3 u₀ v₀) = 0 by
      simp [cross3_cross3_right, hCu₀, hCv₀])
    rw [cross3_cross3_right, hCC, one_smul, cross3_zero_right] at h
    exact eq_of_sub_eq_zero (neg_eq_zero.1 (by rw [← h]; module))
  have hrot₀ : ∀ w, ⟪C, w⟫ = 0 → axisRot C θ w = c • w + s • cross3 C w := fun w hw ↦ by
    rw [axisRot_def, hw, mul_zero, zero_smul, add_zero]
  have hrot_cross : ∀ w, ⟪C, w⟫ = 0 →
      axisRot C θ (cross3 C w) = c • cross3 C w - s • w := fun w hw ↦ by
    rw [axisRot_def, inner_self_cross3, mul_zero, zero_smul, add_zero, cross3_cross3_right,
      hCC, hw, zero_smul, one_smul, smul_sub]; module
  have hu : u = u₀ + ⟪C, u⟫ • C := by dsimp [u₀]; abel
  have hv : v = v₀ + ⟪C, v⟫ • C := by dsimp [v₀]; abel
  have hcr_uv : cross3 u v = cross3 u₀ v₀ + ⟪C, u⟫ • cross3 C v₀ - ⟪C, v⟫ • cross3 C u₀ := by
    conv_lhs => rw [hu, hv]
    simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, add_zero]
    rw [cross3_anticomm u₀ C]; module
  let u' := c • u₀ + s • cross3 C u₀; let v' := c • v₀ + s • cross3 C v₀
  have hru : axisRot C θ u = u' + ⟪C, u⟫ • C := by
    conv_lhs => rw [hu]
    rw [axisRot_add_right, hrot₀ u₀ hCu₀, axisRot_smul_right, axisRot_self hC]
  have hrv : axisRot C θ v = v' + ⟪C, v⟫ • C := by
    conv_lhs => rw [hv]
    rw [axisRot_add_right, hrot₀ v₀ hCv₀, axisRot_smul_right, axisRot_self hC]
  have hu₀C : ⟪u₀, C⟫ = 0 := by rw [real_inner_comm]; exact hCu₀
  have hmid : cross3 u₀ (cross3 C v₀) + cross3 (cross3 C u₀) v₀ = 0 := by
    rw [cross3_cross3_right, cross3_cross3_left, hu₀C, hCv₀, real_inner_comm v₀ u₀]; module
  have hcc : cross3 (cross3 C u₀) (cross3 C v₀) = cross3 u₀ v₀ := by
    rw [cross3_cross3_right, inner_cross3_left_self, zero_smul, sub_zero,
      ← tripleProduct3_eq_inner_cross3_left, tripleProduct3_def, ← huv₀_par]
  have huv' : cross3 u' v' = (c * c + s * s) • cross3 u₀ v₀ +
      (c * s) • (cross3 u₀ (cross3 C v₀) + cross3 (cross3 C u₀) v₀) := by
    dsimp [u', v']; simp only [cross3_add_left, cross3_add_right, cross3_smul_left,
      cross3_smul_right, hcc, smul_add, smul_smul]
    rw [mul_comm s c]; module
  have hCv' : cross3 C v' = c • cross3 C v₀ - s • v₀ := by
    dsimp [v']; rw [cross3_add_right, cross3_smul_right, cross3_smul_right, cross3_cross3_right,
      hCC, hCv₀, zero_smul, one_smul, smul_sub]; module
  have hu'C : cross3 u' C = -(c • cross3 C u₀ - s • u₀) := by
    dsimp [u']; rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_anticomm u₀ C,
      cross3_cross3_left, hCC, hu₀C, zero_smul, one_smul, smul_sub, smul_neg]; module
  have hL : axisRot C θ (cross3 u v) = cross3 u₀ v₀ + ⟪C, u⟫ • (c • cross3 C v₀ - s • v₀) -
      ⟪C, v⟫ • (c • cross3 C u₀ - s • u₀) := by
    rw [hcr_uv, sub_eq_add_neg, axisRot_add_right, axisRot_add_right, axisRot_smul_right,
      show axisRot C θ (-(⟪C, v⟫ • cross3 C u₀)) = -(⟪C, v⟫ • axisRot C θ (cross3 C u₀)) by
        rw [← neg_smul, axisRot_smul_right, neg_smul],
      hrot_cross u₀ hCu₀, hrot_cross v₀ hCv₀]
    conv_lhs => rw [huv₀_par, axisRot_smul_right, axisRot_self hC, ← huv₀_par]
    abel
  have hR : cross3 (axisRot C θ u) (axisRot C θ v) = (c * c + s * s) • cross3 u₀ v₀ +
      (c * s) • (cross3 u₀ (cross3 C v₀) + cross3 (cross3 C u₀) v₀) +
      ⟪C, u⟫ • (c • cross3 C v₀ - s • v₀) - ⟪C, v⟫ • (c • cross3 C u₀ - s • u₀) := by
    calc cross3 (axisRot C θ u) (axisRot C θ v)
        = cross3 (u' + ⟪C, u⟫ • C) (v' + ⟪C, v⟫ • C) := by rw [hru, hrv]
      _ = cross3 u' v' + ⟪C, u⟫ • cross3 C v' + ⟪C, v⟫ • cross3 u' C +
            (⟪C, u⟫ * ⟪C, v⟫) • cross3 C C := by
          simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right]
          module
      _ = _ := by rw [cross3_self, smul_zero, add_zero, huv', hCv', hu'C]; module
  rw [hL, hR, hmid, smul_zero, add_zero, show c * c + s * s = 1 from
    (by simpa [c, s, sq] using Real.cos_sq_add_sin_sq θ), one_smul]

/-- Rodrigues rotation around a unit axis `C` preserves right-handed orthonormal frames. -/
theorem isRightHandedFrame3_axisRot {C p t b : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ)
    (hf : IsRightHandedFrame3 p t b) :
    IsRightHandedFrame3 (axisRot C θ p) (axisRot C θ t) (axisRot C θ b) :=
  (isRightHandedFrame3_iff _ _ _).2 ⟨(norm_axisRot hC θ p).trans hf.norm_t,
    (norm_axisRot hC θ t).trans hf.norm_n, (inner_axisRot_axisRot hC θ p t).trans hf.inner_t_n,
    by rw [hf.cross3_t_n.symm, axisRot_cross3 hC θ p t]⟩

/-- Rodrigues rotation around a unit axis preserves the scalar triple product. -/
theorem tripleProduct3_axisRot {C : ℝ³} (hC : ‖C‖ = 1) (θ : ℝ) (u v w : ℝ³) :
    tripleProduct3 (axisRot C θ u) (axisRot C θ v) (axisRot C θ w) = tripleProduct3 u v w := by
  rw [tripleProduct3_def, ← axisRot_cross3 hC θ v w, inner_axisRot_axisRot hC, tripleProduct3_def]

/-- **Frame rigidity**: two continuous linear maps sending a right-handed frame `(p₀, t₀, b₀)` to
right-handed frames and agreeing on `p₀` and `t₀` are equal everywhere on `ℝ³`. -/
theorem eq_of_isRightHandedFrame3_eq {p₀ t₀ b₀ : ℝ³} (hf : IsRightHandedFrame3 p₀ t₀ b₀)
    {T S : ℝ³ →L[ℝ] ℝ³} (hT : IsRightHandedFrame3 (T p₀) (T t₀) (T b₀))
    (hS : IsRightHandedFrame3 (S p₀) (S t₀) (S b₀)) (hp : T p₀ = S p₀) (ht : T t₀ = S t₀) :
    T = S := by
  have hb : T b₀ = S b₀ := by rw [← hT.cross3_t_n, hp, ht, hS.cross3_t_n]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  conv_lhs => rw [hf.eq_inner_smul_add v]
  conv_rhs => rw [hf.eq_inner_smul_add v]
  simp only [map_add, map_smul, hp, ht, hb]

/-- A linear map preserving inner products and `tripleProduct3` sends right-handed frames to
right-handed frames. -/
theorem isRightHandedFrame3_map_of_inner_tripleProduct3 {p₀ t₀ b₀ : ℝ³}
    (hf : IsRightHandedFrame3 p₀ t₀ b₀) {T : ℝ³ →L[ℝ] ℝ³}
    (hinner : ∀ u v : ℝ³, ⟪T u, T v⟫ = ⟪u, v⟫)
    (htp : ∀ u v w : ℝ³, tripleProduct3 (T u) (T v) (T w) = tripleProduct3 u v w) :
    IsRightHandedFrame3 (T p₀) (T t₀) (T b₀) := by
  have hnorm : ∀ u : ℝ³, ‖u‖ = 1 → ‖T u‖ = 1 := fun u hu ↦ by
    nlinarith [norm_nonneg (T u), show ‖T u‖ ^ 2 = 1 from
      (by rw [← real_inner_self_eq_norm_sq, hinner u u, real_inner_self_eq_norm_sq, hu, one_pow])]
  have hp := hnorm p₀ hf.norm_t; have ht := hnorm t₀ hf.norm_n
  have hpt : ⟪T p₀, T t₀⟫ = 0 := (hinner p₀ t₀).trans hf.inner_t_n
  have hexp := ((isRightHandedFrame3_iff _ _ _).2 ⟨hp, ht, hpt, rfl⟩).eq_inner_smul_add (T b₀)
  rw [(hinner p₀ b₀).trans hf.inner_t_b, zero_smul, zero_add, (hinner t₀ b₀).trans hf.inner_n_b,
    zero_smul, zero_add, ← tripleProduct3_eq_inner_cross3_left,
    (htp p₀ t₀ b₀).trans hf.tripleProduct3_eq_one, one_smul] at hexp
  exact (isRightHandedFrame3_iff _ _ _).2 ⟨hp, ht, hpt, hexp⟩

/-- **Orientation-preserving isometry rigidity**: two maps preserving inner products and
`tripleProduct3` that agree on the first two vectors of a right-handed frame are equal. -/
theorem eq_of_inner_tripleProduct3_eq {p₀ t₀ b₀ : ℝ³} (hf : IsRightHandedFrame3 p₀ t₀ b₀)
    {T S : ℝ³ →L[ℝ] ℝ³} (hTi : ∀ u v : ℝ³, ⟪T u, T v⟫ = ⟪u, v⟫)
    (hTtp : ∀ u v w : ℝ³, tripleProduct3 (T u) (T v) (T w) = tripleProduct3 u v w)
    (hSi : ∀ u v : ℝ³, ⟪S u, S v⟫ = ⟪u, v⟫)
    (hStp : ∀ u v w : ℝ³, tripleProduct3 (S u) (S v) (S w) = tripleProduct3 u v w)
    (hp : T p₀ = S p₀) (ht : T t₀ = S t₀) : T = S :=
  eq_of_isRightHandedFrame3_eq hf (isRightHandedFrame3_map_of_inner_tripleProduct3 hf hTi hTtp)
    (isRightHandedFrame3_map_of_inner_tripleProduct3 hf hSi hStp) hp ht

end RodriguesRotation

section PuncturedSphereConnection

private lemma continuous_cross3_fn {f g : ℝ → ℝ³} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun r ↦ cross3 (f r) (g r) := by
  let E := EuclideanSpace.equiv (Fin 3) ℝ
  have hc (j : Fin 3) : Continuous fun r ↦ (f r).ofLp j :=
    (continuous_apply j).comp (E.continuous.comp hf)
  have hd (j : Fin 3) : Continuous fun r ↦ (g r).ofLp j :=
    (continuous_apply j).comp (E.continuous.comp hg)
  rw [show (fun r ↦ cross3 (f r) (g r)) =
    fun r ↦ E.symm (fun i ↦ (cross3 (f r) (g r)).ofLp i) from rfl]
  refine E.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1)) |>.congr fun r ↦ (cross3_apply_zero _ _).symm
  · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2)) |>.congr fun r ↦ (cross3_apply_one _ _).symm
  · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0)) |>.congr fun r ↦ (cross3_apply_two _ _).symm

/-- First orthonormal frame vector field on `S² \ {-e₀}` by stereographic transport of `e₁`. -/
def puncturedSphereFrame₁ (x : ℝ³) : ℝ³ := e₁ - (x.ofLp 1 / (1 + x.ofLp 0)) • (x + e₀)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.puncturedSphereFrame₁`. -/
lemma puncturedSphereFrame₁_def (x : ℝ³) :
    puncturedSphereFrame₁ x = e₁ - (x.ofLp 1 / (1 + x.ofLp 0)) • (x + e₀) := by rfl

@[simp] theorem puncturedSphereFrame₁_e₀ : puncturedSphereFrame₁ e₀ = e₁ := by
  simp [puncturedSphereFrame₁_def]

/-- Second orthonormal frame vector field on `S² \ {-e₀}` by stereographic transport of `e₂`. -/
def puncturedSphereFrame₂ (x : ℝ³) : ℝ³ := e₂ - (x.ofLp 2 / (1 + x.ofLp 0)) • (x + e₀)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.puncturedSphereFrame₂`. -/
lemma puncturedSphereFrame₂_def (x : ℝ³) :
    puncturedSphereFrame₂ x = e₂ - (x.ofLp 2 / (1 + x.ofLp 0)) • (x + e₀) := by rfl

@[simp] theorem puncturedSphereFrame₂_e₀ : puncturedSphereFrame₂ e₀ = e₂ := by
  simp [puncturedSphereFrame₂_def]

/-- The spherical area 1-form `ω_x(v) = [e₀, x, v] / (1 + x₀)` on `S² \ {-e₀}`. -/
def sphereAreaForm (x v : ℝ³) : ℝ := tripleProduct3 e₀ x v / (1 + x.ofLp 0)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.sphereAreaForm`. -/
lemma sphereAreaForm_def (x v : ℝ³) :
    sphereAreaForm x v = tripleProduct3 e₀ x v / (1 + x.ofLp 0) := by rfl

@[simp] theorem sphereAreaForm_zero_right (x : ℝ³) : sphereAreaForm x 0 = 0 := by
  simp [sphereAreaForm_def]

/-- Scalar homogeneity of `sphereAreaForm` in the tangent vector `v`. -/
theorem sphereAreaForm_smul_right (x : ℝ³) (c : ℝ) (v : ℝ³) :
    sphereAreaForm x (c • v) = c * sphereAreaForm x v := by
  simp only [sphereAreaForm_def, tripleProduct3_smul_right, mul_div_assoc]

/-- For any unit vector `x ≠ -e₀`, `(x, puncturedSphereFrame₁ x, puncturedSphereFrame₂ x)` is a
right-handed orthonormal frame in `ℝ³`. -/
theorem isRightHandedFrame3_puncturedSphereFrame {x : ℝ³} (hx : ‖x‖ = 1)
    (hx0 : 1 + x.ofLp 0 ≠ 0) :
    IsRightHandedFrame3 x (puncturedSphereFrame₁ x) (puncturedSphereFrame₂ x) := by
  have hxx := inner_self_one hx
  have hsum_sq : ⟪x + e₀, x + e₀⟫ = 2 * (1 + x.ofLp 0) := by
    rw [inner_add_left, inner_add_right, inner_add_right, hxx, real_inner_comm x e₀]
    simp [EuclideanSpace.inner_single_right]; ring
  have hxe₁_norm : ‖puncturedSphereFrame₁ x‖ = 1 := by
    have hsq : ‖puncturedSphereFrame₁ x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, puncturedSphereFrame₁_def, inner_sub_left,
        inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, hsum_sq]
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, inner_add_right]
      field_simp; ring
    nlinarith [norm_nonneg (puncturedSphereFrame₁ x)]
  have hxe₁_orth : ⟪x, puncturedSphereFrame₁ x⟫ = 0 := by
    rw [puncturedSphereFrame₁_def, inner_sub_right, real_inner_smul_right, inner_add_right, hxx]
    simp [EuclideanSpace.inner_single_right]; field_simp; ring
  refine (isRightHandedFrame3_iff _ _ _).2 ⟨hx, hxe₁_norm, hxe₁_orth, ?_⟩
  have hnorm_coords : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = 1 := by
    rw [show x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = ‖x‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three], hx, one_pow]
  ext i; fin_cases i
  · simp [puncturedSphereFrame₂_def, cross3_apply_zero, puncturedSphereFrame₁_def]; field_simp; ring
  · simp [puncturedSphereFrame₂_def, cross3_apply_one, puncturedSphereFrame₁_def]; field_simp; ring
  · simp [puncturedSphereFrame₂_def, cross3_apply_two, puncturedSphereFrame₁_def]
    field_simp; linear_combination -hnorm_coords

/-- The area 1-form vanishes along any differentiable curve lying in a 2-plane containing `e₀`. -/
theorem sphereAreaForm_greatCircle_through_e₀ {p : ℝ → ℝ³} {v : ℝ³}
    (hp : ∀ u, p u ∈ Submodule.span ℝ {e₀, v}) {u : ℝ} (hdiff : DifferentiableAt ℝ p u) :
    sphereAreaForm (p u) (deriv p u) = 0 := by
  let S := Submodule.span ℝ {e₀, v}
  have htend : Tendsto (fun t ↦ (t - u)⁻¹ • (p t - p u)) (𝓝[≠] u) (𝓝 (deriv p u)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt
    rwa [show slope p u = fun t ↦ (t - u)⁻¹ • (p t - p u) from funext (slope_def_module p u)] at h1
  obtain ⟨a₁, b₁, ha₁⟩ := Submodule.mem_span_pair.1 (hp u)
  obtain ⟨a₂, b₂, ha₂⟩ := Submodule.mem_span_pair.1 (S.isClosed_of_finiteDimensional.mem_of_tendsto
    htend (Eventually.of_forall fun t ↦ S.smul_mem _ (S.sub_mem (hp t) (hp u))))
  rw [sphereAreaForm_def, show tripleProduct3 e₀ (p u) (deriv p u) = 0 by
    rw [← ha₁, ← ha₂]; simp [tripleProduct3_add_mid, tripleProduct3_add_right,
      tripleProduct3_smul_mid, tripleProduct3_smul_right], zero_div]

private lemma hasDerivAt_puncturedSphereFrame_coord (i : Fin 3) {x : ℝ → ℝ³} {v : ℝ³} {s : ℝ}
    (hx : HasDerivAt x v s) (hd : 1 + (x s).ofLp 0 ≠ 0) :
    HasDerivAt (fun r ↦ EuclideanSpace.single i 1 - ((x r).ofLp i / (1 + (x r).ofLp 0)) •
        (x r + e₀)) (-(((x s).ofLp i / (1 + (x s).ofLp 0)) • v +
        ((v.ofLp i * (1 + (x s).ofLp 0) - (x s).ofLp i * v.ofLp 0) /
          (1 + (x s).ofLp 0) ^ 2) • (x s + e₀))) s := by
  have hx0 : HasDerivAt (fun r ↦ (x r).ofLp 0) (v.ofLp 0) s := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hx
  have hxi : HasDerivAt (fun r ↦ (x r).ofLp i) (v.ofLp i) s := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hx
  exact (hasDerivAt_const s (EuclideanSpace.single i (1 : ℝ))).sub
    ((hxi.div (hx0.const_add 1) hd).smul (hx.add_const e₀)) |>.congr_deriv (by rw [zero_sub]; rfl)

private lemma inner_deriv_eq_zero_of_norm_eq_one {x : ℝ → ℝ³} {v : ℝ³} {s : ℝ}
    (hx : HasDerivAt x v s) (hnorm : ∀ r, ‖x r‖ = 1) : ⟪x s, v⟫ = 0 := by
  linarith [hx.norm_sq.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by dsimp only; rw [hnorm r, one_pow]))]

/-- **Connection identity** for the stereographic frame on `S² \ {-e₀}`:
`⟪(E₁ ∘ x)'(s), E₂(x(s))⟫ = -ω_{x(s)}(x'(s))`. -/
theorem hasDerivAt_puncturedSphereFrame_inner {x : ℝ → ℝ³} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hnorm : ∀ r, ‖x r‖ = 1) (hd : 1 + (x s).ofLp 0 ≠ 0) :
    ⟪deriv (puncturedSphereFrame₁ ∘ x) s, puncturedSphereFrame₂ (x s)⟫ =
      -sphereAreaForm (x s) (deriv x s) := by
  have hE1' : deriv (puncturedSphereFrame₁ ∘ x) s =
      -(((x s).ofLp 1 / (1 + (x s).ofLp 0)) • deriv x s +
        (((deriv x s).ofLp 1 * (1 + (x s).ofLp 0) - (x s).ofLp 1 * (deriv x s).ofLp 0) /
          (1 + (x s).ofLp 0) ^ 2) • (x s + e₀)) := by
    simpa only [Function.comp_def, puncturedSphereFrame₁_def] using
      (hasDerivAt_puncturedSphereFrame_coord 1 hx.hasDerivAt hd).deriv
  have hsum_sum : ⟪x s + e₀, x s + e₀⟫ = 2 * (1 + (x s).ofLp 0) := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_self_one (hnorm s),
      real_inner_comm (x s) e₀]; simp [EuclideanSpace.inner_single_right]; ring
  have hv_sum : ⟪deriv x s, x s + e₀⟫ = (deriv x s).ofLp 0 := by
    rw [inner_add_right, real_inner_comm (x s) (deriv x s),
      inner_deriv_eq_zero_of_norm_eq_one hx.hasDerivAt hnorm, zero_add]
    simp [EuclideanSpace.inner_single_right]
  have htp : tripleProduct3 e₀ (x s) (deriv x s) =
      (x s).ofLp 1 * (deriv x s).ofLp 2 - (x s).ofLp 2 * (deriv x s).ofLp 1 := by
    rw [tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      dotProduct, Fin.sum_univ_three, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; simp
  rw [hE1', puncturedSphereFrame₂_def, inner_neg_left, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, hsum_sum, hv_sum,
    sphereAreaForm_def, htp]
  simp only [inner_add_left, EuclideanSpace.inner_single_right]; simp; field_simp; ring

/-- Complex tangent coordinate `⟨⟪t, E₁(x)⟫, ⟪t, E₂(x)⟫⟩` of `t` with respect to the
punctured-sphere orthonormal frame at `x`. -/
def frameComplexCoord (x t : ℝ³) : ℂ :=
  ⟨⟪t, puncturedSphereFrame₁ x⟫, ⟪t, puncturedSphereFrame₂ x⟫⟩

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.frameComplexCoord`. -/
lemma frameComplexCoord_def (x t : ℝ³) : frameComplexCoord x t =
    ⟨⟪t, puncturedSphereFrame₁ x⟫, ⟪t, puncturedSphereFrame₂ x⟫⟩ := by rfl

@[simp] theorem frameComplexCoord_e₀_e₁ : frameComplexCoord e₀ e₁ = 1 := by
  apply Complex.ext <;> simp [frameComplexCoord_def, EuclideanSpace.inner_single_left]

/-- For a right-handed frame `(x, t, b)` with `x ≠ -e₀`, `frameComplexCoord x t` lies on the unit
circle. -/
theorem norm_frameComplexCoord_eq_one {x t b : ℝ³} (hf : IsRightHandedFrame3 x t b)
    (hx0 : 1 + x.ofLp 0 ≠ 0) : ‖frameComplexCoord x t‖ = 1 := by
  have hfr := isRightHandedFrame3_puncturedSphereFrame hf.norm_t hx0
  have hexp := hfr.eq_inner_smul_add t
  rw [hf.inner_t_n, zero_smul, zero_add, real_inner_comm t (puncturedSphereFrame₁ x),
    real_inner_comm t (puncturedSphereFrame₂ x)] at hexp
  have hsq : ‖t‖ ^ 2 = ⟪t, puncturedSphereFrame₁ x⟫ ^ 2 + ⟪t, puncturedSphereFrame₂ x⟫ ^ 2 := by
    conv_lhs => rw [hexp, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hfr.inner_n_n, hfr.inner_b_b, hfr.inner_n_b, hfr.inner_b_n]; ring
  have hnsq : ‖frameComplexCoord x t‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, frameComplexCoord_def]
    dsimp only; rw [← sq, ← sq, ← hsq, hf.norm_n, one_pow]
  nlinarith [norm_nonneg (frameComplexCoord x t)]

private lemma frameComplexCoord_cross3 {x t b : ℝ³} (hf : IsRightHandedFrame3 x t b)
    (hx0 : 1 + x.ofLp 0 ≠ 0) : frameComplexCoord x b = Complex.I * frameComplexCoord x t := by
  have hfr := isRightHandedFrame3_puncturedSphereFrame hf.norm_t hx0
  have hexp := hfr.eq_inner_smul_add t
  rw [hf.inner_t_n, zero_smul, zero_add, real_inner_comm t (puncturedSphereFrame₁ x),
    real_inner_comm t (puncturedSphereFrame₂ x)] at hexp
  have hb_exp : b = (-⟪t, puncturedSphereFrame₂ x⟫) • puncturedSphereFrame₁ x +
      ⟪t, puncturedSphereFrame₁ x⟫ • puncturedSphereFrame₂ x := by
    rw [← hf.cross3_t_n]; conv_lhs => rw [hexp]
    rw [cross3_add_right, cross3_smul_right, cross3_smul_right, hfr.cross3_t_n, hfr.cross3_t_b,
      smul_neg, ← neg_smul, add_comm]
  apply Complex.ext <;> simp [frameComplexCoord_def, hb_exp, inner_add_left, real_inner_smul_left,
    hfr.norm_n, hfr.norm_b, hfr.inner_n_b, hfr.inner_b_n]

private lemma eq_of_frameComplexCoord_eq {x u v bu bv : ℝ³} (hx0 : 1 + x.ofLp 0 ≠ 0)
    (hu : IsRightHandedFrame3 x u bu) (hv : IsRightHandedFrame3 x v bv)
    (h : frameComplexCoord x u = frameComplexCoord x v) : u = v := by
  have hfr := isRightHandedFrame3_puncturedSphereFrame hu.norm_t hx0
  have hexp : ∀ w, ⟪x, w⟫ = 0 → w = ⟪w, puncturedSphereFrame₁ x⟫ • puncturedSphereFrame₁ x +
      ⟪w, puncturedSphereFrame₂ x⟫ • puncturedSphereFrame₂ x := fun w hw ↦ by
    have h1 := hfr.eq_inner_smul_add w
    rwa [hw, zero_smul, zero_add, real_inner_comm w (puncturedSphereFrame₁ x),
      real_inner_comm w (puncturedSphereFrame₂ x)] at h1
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [frameComplexCoord_def] at hre him
  rw [hexp u hu.inner_t_n, hexp v hv.inner_t_n, hre, him]

private lemma frameComplexCoord_axisRot_tangent {x t b : ℝ³} (hf : IsRightHandedFrame3 x t b)
    (hx0 : 1 + x.ofLp 0 ≠ 0) (α : ℝ) : frameComplexCoord x (axisRot x α t) =
    Complex.exp (Complex.I * (α : ℂ)) * frameComplexCoord x t := by
  rw [axisRot_def, hf.inner_t_n, mul_zero, zero_smul, add_zero, hf.cross3_t_n]
  have hlin : frameComplexCoord x (Real.cos α • t + Real.sin α • b) =
      (Real.cos α : ℂ) * frameComplexCoord x t + (Real.sin α : ℂ) * frameComplexCoord x b := by
    apply Complex.ext <;> simp only [frameComplexCoord_def, inner_add_left, real_inner_smul_left,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [hlin, frameComplexCoord_cross3 hf hx0, mul_comm Complex.I (α : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Continuity of `sphereAreaForm (p r) (q r)` on a set where `p` avoids `-e₀`. -/
theorem continuousOn_sphereAreaForm_pair {p q : ℝ → ℝ³} {S : Set ℝ}
    (hp : Continuous p) (hq : Continuous q) (hd : ∀ r ∈ S, 1 + (p r).ofLp 0 ≠ 0) :
    ContinuousOn (fun r ↦ sphereAreaForm (p r) (q r)) S := by
  simp_rw [sphereAreaForm_def, tripleProduct3_def]
  exact ContinuousOn.div (continuousOn_const.inner (continuous_cross3_fn hp hq).continuousOn)
    (continuousOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ³ →L[ℝ] ℝ).continuous
      |>.comp_continuousOn hp.continuousOn)) hd

private lemma continuousOn_frameComplexCoord {p t : ℝ → ℝ³} {S : Set ℝ}
    (hp : ContinuousOn p S) (ht : ContinuousOn t S) (hd : ∀ r ∈ S, 1 + (p r).ofLp 0 ≠ 0) :
    ContinuousOn (fun r ↦ frameComplexCoord (p r) (t r)) S := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun r ↦ EuclideanSpace.single i 1 -
      ((p r).ofLp i / (1 + (p r).ofLp 0)) • (p r + e₀)) S := fun i ↦
    continuousOn_const.sub ((((EuclideanSpace.proj (𝕜 := ℝ) i : ℝ³ →L[ℝ] ℝ).continuous
      |>.comp_continuousOn hp).div (continuousOn_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ³ →L[ℝ] ℝ).continuous.comp_continuousOn hp)) hd).smul
      (hp.add continuousOn_const))
  rw [show (fun r ↦ frameComplexCoord (p r) (t r)) =
    fun r ↦ Complex.ofRealCLM ⟪t r, puncturedSphereFrame₁ (p r)⟫ +
      Complex.ofRealCLM ⟪t r, puncturedSphereFrame₂ (p r)⟫ * Complex.I from funext fun r ↦
    Complex.ext (by simp [frameComplexCoord_def]) (by simp [frameComplexCoord_def])]
  exact (Complex.ofRealCLM.continuous.comp_continuousOn (ht.inner (by
    simpa only [puncturedSphereFrame₁_def] using hc 1))).add
    ((Complex.ofRealCLM.continuous.comp_continuousOn (ht.inner (by
      simpa only [puncturedSphereFrame₂_def] using hc 2))).mul continuousOn_const)

private lemma inner_deriv_zero_of_const {f g : ℝ → ℝ³} {f' g' : ℝ³} {s c : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) (hev : ∀ᶠ r in 𝓝 s, ⟪f r, g r⟫ = c) :
    ⟪f s, g'⟫ + ⟪f', g s⟫ = 0 :=
  (hf.inner ℝ hg).unique ((hasDerivAt_const s c).congr_of_eventuallyEq hev)

private lemma hasDerivAt_frameComplexCoord {p t : ℝ → ℝ³} {p' t' : ℝ³} {s : ℝ}
    (hp : HasDerivAt p p' s) (ht : HasDerivAt t t' s) (hp_cont : ContinuousAt p s)
    (hnorm : ∀ r, ‖p r‖ = 1) (hd : 1 + (p s).ofLp 0 ≠ 0) (hpt : ⟪p s, t s⟫ = 0) :
    HasDerivAt (fun r ↦ frameComplexCoord (p r) (t r)) (frameComplexCoord (p s) t' +
      Complex.I * (sphereAreaForm (p s) p' : ℂ) * frameComplexCoord (p s) (t s)) s := by
  let E₁ : ℝ → ℝ³ := fun r ↦ puncturedSphereFrame₁ (p r)
  let E₂ : ℝ → ℝ³ := fun r ↦ puncturedSphereFrame₂ (p r)
  let E₁' := -(((p s).ofLp 1 / (1 + (p s).ofLp 0)) • p' + ((p'.ofLp 1 * (1 + (p s).ofLp 0) -
    (p s).ofLp 1 * p'.ofLp 0) / (1 + (p s).ofLp 0) ^ 2) • (p s + e₀))
  let E₂' := -(((p s).ofLp 2 / (1 + (p s).ofLp 0)) • p' + ((p'.ofLp 2 * (1 + (p s).ofLp 0) -
    (p s).ofLp 2 * p'.ofLp 0) / (1 + (p s).ofLp 0) ^ 2) • (p s + e₀))
  have hE₁ : HasDerivAt E₁ E₁' s := by
    simpa only [E₁, puncturedSphereFrame₁_def] using hasDerivAt_puncturedSphereFrame_coord 1 hp hd
  have hE₂ : HasDerivAt E₂ E₂' s := by
    simpa only [E₂, puncturedSphereFrame₂_def] using hasDerivAt_puncturedSphereFrame_coord 2 hp hd
  have hev : ∀ᶠ r in 𝓝 s, 1 + (p r).ofLp 0 ≠ 0 := (continuousAt_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ³ →L[ℝ] ℝ).continuous.continuousAt.comp hp_cont))
    |>.eventually_ne hd
  have h11 : ⟪E₁', E₁ s⟫ = 0 := by
    have h := inner_deriv_zero_of_const hE₁ hE₁ (hev.mono fun r hr ↦
      (isRightHandedFrame3_puncturedSphereFrame (hnorm r) hr).inner_n_n)
    rw [real_inner_comm E₁' (E₁ s)] at h; linarith
  have h22 : ⟪E₂', E₂ s⟫ = 0 := by
    have h := inner_deriv_zero_of_const hE₂ hE₂ (hev.mono fun r hr ↦
      (isRightHandedFrame3_puncturedSphereFrame (hnorm r) hr).inner_b_b)
    rw [real_inner_comm E₂' (E₂ s)] at h; linarith
  have h12 : ⟪E₁ s, E₂'⟫ = -⟪E₁', E₂ s⟫ := by
    linarith [inner_deriv_zero_of_const hE₁ hE₂ (hev.mono fun r hr ↦
      (isRightHandedFrame3_puncturedSphereFrame (hnorm r) hr).inner_n_b)]
  have hconn : ⟪E₁', E₂ s⟫ = -sphereAreaForm (p s) p' := by
    have h := hasDerivAt_puncturedSphereFrame_inner hp.differentiableAt hnorm hd
    rwa [show puncturedSphereFrame₁ ∘ p = E₁ from rfl, hE₁.deriv, hp.deriv] at h
  have ht_exp : t s = ⟪t s, E₁ s⟫ • E₁ s + ⟪t s, E₂ s⟫ • E₂ s := by
    have h := (isRightHandedFrame3_puncturedSphereFrame (hnorm s) hd).eq_inner_smul_add (t s)
    rwa [hpt, zero_smul, zero_add, real_inner_comm (t s) (E₁ s),
      real_inner_comm (t s) (E₂ s)] at h
  have htE₁ : ⟪t s, E₁'⟫ = -sphereAreaForm (p s) p' * ⟪t s, E₂ s⟫ := by
    conv_lhs => rw [ht_exp]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm E₁' (E₁ s),
      h11, mul_zero, zero_add, real_inner_comm E₁' (E₂ s), hconn]; ring
  have htE₂ : ⟪t s, E₂'⟫ = sphereAreaForm (p s) p' * ⟪t s, E₁ s⟫ := by
    conv_lhs => rw [ht_exp]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h12, real_inner_comm E₂' (E₂ s),
      h22, mul_zero, add_zero, hconn]; ring
  rw [show (fun r ↦ frameComplexCoord (p r) (t r)) = fun r ↦ Complex.ofRealCLM ⟪t r, E₁ r⟫ +
    Complex.ofRealCLM ⟪t r, E₂ r⟫ * Complex.I from funext fun r ↦
    Complex.ext (by simp [frameComplexCoord_def, E₁]) (by simp [frameComplexCoord_def, E₂])]
  refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (ht.inner ℝ hE₁)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (ht.inner ℝ hE₂)).mul_const Complex.I))
    |>.congr_deriv ?_
  apply Complex.ext <;> simp [frameComplexCoord_def] <;> linarith [htE₁, htE₂]

private lemma hasDerivAt_integral_integratingFactor {a b : ℝ} (hab : a ≤ b)
    {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Set.Icc a b))
    {z : ℝ → ℂ} (hz_cont : ContinuousOn z (Set.Icc a b))
    (hz_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt z (Complex.I * (ω s : ℂ) * z s) s) :
    z b = Complex.exp (Complex.I * ((∫ s in a..b, ω s : ℝ) : ℂ)) * z a := by
  let Θ : ℝ → ℝ := fun s ↦ ∫ r in a..s, ω r
  let w : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (Θ s : ℂ)) * z s
  have hΘ_cont : ContinuousOn Θ (Set.Icc a b) := uIcc_of_le hab ▸
    intervalIntegral.continuousOn_primitive_interval' (hω_cont.intervalIntegrable_of_Icc hab)
      left_mem_uIcc
  have hw_cont : ContinuousOn w (Set.Icc a b) := (Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΘ_cont))).mul hz_cont
  have hw_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt w 0 s := fun s hs ↦ by
    have hΘ_d : HasDerivAt Θ (ω s) s := intervalIntegral.integral_hasDerivAt_right
      ((hω_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hω_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      ((hω_cont s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hexp_arg : HasDerivAt (fun r ↦ -Complex.I * (Θ r : ℂ)) (-Complex.I * (ω s : ℂ)) s :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hΘ_d).const_mul (-Complex.I)
        |>.congr_deriv (by simp)
    exact (hexp_arg.cexp.mul (hz_deriv s hs)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw_cont hw_deriv
    (continuousOn_const.intervalIntegrable_of_Icc hab :
      IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume a b)
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero,
    show w a = z a from (by simp [w, Θ])] at hftc
  calc z b = Complex.exp (Complex.I * (Θ b : ℂ)) * w b := by
        dsimp [w]; rw [← mul_assoc, ← Complex.exp_add,
          show Complex.I * (Θ b : ℂ) + -Complex.I * (Θ b : ℂ) = 0 by ring, Complex.exp_zero,
          one_mul]
    _ = Complex.exp (Complex.I * ((∫ s in a..b, ω s : ℝ) : ℂ)) * z a := by rw [hftc]

/-- **Complex Darboux frame holonomy**: along any segment `[a, b]` avoiding `-e₀`, the
punctured-sphere complex coordinate of `darbouxTan κ K` rotates by the integral of `κ + ω(p')`. -/
theorem frameComplexCoord_darbouxPos_darbouxTan {κ : ℝ → ℝ} (hκ : Continuous κ) (K : ℝ)
    {a b : ℝ} (hab : a ≤ b) (havoid : ∀ s ∈ Set.Icc a b, 1 + (darbouxPos κ K s).ofLp 0 ≠ 0) :
    frameComplexCoord (darbouxPos κ K b) (darbouxTan κ K b) =
      Complex.exp (Complex.I * ((∫ s in a..b,
        κ s + sphereAreaForm (darbouxPos κ K s) (K • darbouxTan κ K s) : ℝ) : ℂ)) *
        frameComplexCoord (darbouxPos κ K a) (darbouxTan κ K a) := by
  let p := darbouxPos κ K; let t := darbouxTan κ K; let bvec := darbouxBinorm κ K
  have hp_cont : Continuous p :=
    (continuous_uncurry_darbouxPos hκ).comp (continuous_const.prodMk continuous_id)
  have ht_cont : Continuous t :=
    (continuous_uncurry_darbouxTan hκ).comp (continuous_const.prodMk continuous_id)
  refine hasDerivAt_integral_integratingFactor hab (hκ.continuousOn.add
    (continuousOn_sphereAreaForm_pair hp_cont ((continuous_const : Continuous fun _ : ℝ ↦ K).smul
      ht_cont) havoid))
    (continuousOn_frameComplexCoord hp_cont.continuousOn ht_cont.continuousOn havoid)
    fun s hs ↦ ?_
  have hd := havoid s (Ioo_subset_Icc_self hs); have hfr := isRightHandedFrame3_darbouxFrame hκ K s
  have hzd := hasDerivAt_frameComplexCoord (hasDerivAt_darbouxPos hκ K s)
    (hasDerivAt_darbouxTan hκ K s) hp_cont.continuousAt
    (fun r ↦ (isRightHandedFrame3_darbouxFrame hκ K r).norm_t) hd hfr.inner_t_n
  have hfrE := isRightHandedFrame3_puncturedSphereFrame hfr.norm_t hd
  have hpp : frameComplexCoord (p s) (p s) = 0 := by
    apply Complex.ext <;> [exact hfrE.inner_t_n; exact hfrE.inner_t_b]
  have hlin : frameComplexCoord (p s) ((-K) • p s + κ s • bvec s) =
      (-K : ℂ) * frameComplexCoord (p s) (p s) + (κ s : ℂ) * frameComplexCoord (p s) (bvec s) := by
    apply Complex.ext <;> simp [frameComplexCoord_def, inner_add_left, real_inner_smul_left]
  refine hzd.congr_deriv ?_
  change _ = Complex.I * ↑(κ s + sphereAreaForm (p s) (K • t s)) * frameComplexCoord (p s) (t s)
  rw [hlin, hpp, mul_zero, zero_add, frameComplexCoord_cross3 hfr hd, Complex.ofReal_add, mul_add,
    add_mul]; ring

private lemma hasDerivAt_geodesic (P w : ℝ³) :
    ∀ u, HasDerivAt (fun r ↦ Real.cos r • P + Real.sin r • w)
      ((-Real.sin u) • P + Real.cos u • w) u := fun u ↦
  (((Real.hasDerivAt_cos u).smul_const P).add ((Real.hasDerivAt_sin u).smul_const w)).congr_deriv
    (by simp)

private lemma norm_geodesic {P w : ℝ³} (hP : ‖P‖ = 1) (hw : ‖w‖ = 1) (hPw : ⟪P, w⟫ = 0) (u : ℝ) :
    ‖Real.cos u • P + Real.sin u • w‖ = 1 := by
  have hPw' : ⟪w, P⟫ = 0 := by rw [real_inner_comm P w, hPw]
  have hsq : ‖Real.cos u • P + Real.sin u • w‖ ^ 2 = 1 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_self_one hP, inner_self_one hw, hPw, hPw']
    linear_combination Real.sin_sq_add_cos_sq u
  nlinarith [norm_nonneg (Real.cos u • P + Real.sin u • w)]

/-- **Geodesic parallel-transport holonomy**: along a unit-speed great circle
`γ(u) = cos u • P + sin u • w` on `[0, θ]` avoiding `-e₀`, any tangent parallel vector field
`v(u)` (in particular `γ'(u)`) has its punctured-sphere complex coordinate rotated by
`exp (I * ∫_0^θ ω(γ'(u)))`. -/
theorem frameComplexCoord_geodesic {P w : ℝ³} (hP : ‖P‖ = 1) (hw : ‖w‖ = 1) (hPw : ⟪P, w⟫ = 0)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (havoid : ∀ u ∈ Set.Icc 0 θ, 1 + (Real.cos u • P + Real.sin u • w).ofLp 0 ≠ 0)
    {v : ℝ → ℝ³}
    (hv_tan : ∀ u ∈ Set.Icc 0 θ, ⟪v u, Real.cos u • P + Real.sin u • w⟫ = 0)
    (hv_par : ∀ u ∈ Set.Icc 0 θ, ∃ c : ℝ, HasDerivAt v (c • (Real.cos u • P + Real.sin u • w)) u) :
    let γ : ℝ → ℝ³ := fun u ↦ Real.cos u • P + Real.sin u • w
    frameComplexCoord (γ θ) (v θ) =
      Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..θ, sphereAreaForm (γ u) (deriv γ u) : ℝ) : ℂ)) *
        frameComplexCoord (γ 0) (v 0) := by
  intro γ; let γ' : ℝ → ℝ³ := fun u ↦ (-Real.sin u) • P + Real.cos u • w
  have hγ_d := hasDerivAt_geodesic P w
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hγ'_cont : Continuous γ' := by dsimp [γ']; fun_prop
  have hv_cont : ContinuousOn v (Set.Icc 0 θ) := fun u hu ↦
    let ⟨_, hc⟩ := hv_par u hu; hc.continuousAt.continuousWithinAt
  have hω_eq : (fun u ↦ sphereAreaForm (γ u) (deriv γ u)) = fun u ↦ sphereAreaForm (γ u) (γ' u) :=
    funext fun u ↦ by rw [(hγ_d u).deriv]
  refine hasDerivAt_integral_integratingFactor hθ
    (hω_eq ▸ continuousOn_sphereAreaForm_pair hγ_cont hγ'_cont havoid)
    (continuousOn_frameComplexCoord hγ_cont.continuousOn hv_cont havoid) fun u hu ↦ ?_
  have hu_mem := Ioo_subset_Icc_self hu; have hd := havoid u hu_mem
  obtain ⟨c, hv_d⟩ := hv_par u hu_mem
  have hzd := hasDerivAt_frameComplexCoord (hγ_d u) hv_d hγ_cont.continuousAt
    (norm_geodesic hP hw hPw) hd (by rw [real_inner_comm]; exact hv_tan u hu_mem)
  have hv'_zero : frameComplexCoord (γ u) (c • γ u) = 0 := by
    have hfrE := isRightHandedFrame3_puncturedSphereFrame (norm_geodesic hP hw hPw u) hd
    apply Complex.ext
    · simp only [frameComplexCoord_def, real_inner_smul_left, Complex.zero_re]; dsimp only [γ]
      rw [hfrE.inner_t_n, mul_zero]
    · simp only [frameComplexCoord_def, real_inner_smul_left, Complex.zero_im]; dsimp only [γ]
      rw [hfrE.inner_t_b, mul_zero]
  rw [hv'_zero, zero_add] at hzd
  change HasDerivAt (fun r ↦ frameComplexCoord (γ r) (v r)) _ u at hzd
  rwa [← (hγ_d u).deriv] at hzd

/-- Specialization of `frameComplexCoord_geodesic` to the geodesic tangent `deriv γ`. -/
theorem frameComplexCoord_geodesic_tangent {P w : ℝ³} (hP : ‖P‖ = 1) (hw : ‖w‖ = 1)
    (hPw : ⟪P, w⟫ = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (havoid : ∀ u ∈ Set.Icc 0 θ, 1 + (Real.cos u • P + Real.sin u • w).ofLp 0 ≠ 0) :
    let γ : ℝ → ℝ³ := fun u ↦ Real.cos u • P + Real.sin u • w
    frameComplexCoord (γ θ) (deriv γ θ) =
      Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..θ, sphereAreaForm (γ u) (deriv γ u) : ℝ) : ℂ)) *
        frameComplexCoord (γ 0) (deriv γ 0) := by
  intro γ; have hderiv : deriv γ = fun u ↦ (-Real.sin u) • P + Real.cos u • w :=
    funext fun u ↦ (hasDerivAt_geodesic P w u).deriv
  have hPw' : ⟪w, P⟫ = 0 := by rw [real_inner_comm P w, hPw]
  refine frameComplexCoord_geodesic hP hw hPw hθ havoid ?_ ?_
  · intro u _; simp only [hderiv, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_self_one hP, inner_self_one hw, hPw, hPw']; ring
  · intro u _; refine ⟨-1, ?_⟩; rw [hderiv]
    exact (((Real.hasDerivAt_sin u).neg.smul_const P).add
      ((Real.hasDerivAt_cos u).smul_const w)).congr_deriv (by module)

end PuncturedSphereConnection

section GaussBonnetClosing

private lemma norm_unit_sphere_fin3 (A : Metric.sphere (0 : ℝ³) 1) : ‖A.1‖ = 1 :=
  mem_sphere_zero_iff_norm.1 A.2

private lemma sphericalExcess_swap_last (A B C : Metric.sphere (0 : ℝ³) 1) :
    sphericalExcess A C B = sphericalExcess A B C := by
  rw [sphericalExcess_def, sphericalExcess_def, sphericalAngle_comm C A B,
    sphericalAngle_comm B C A, sphericalAngle_comm A B C]; ring

private lemma linearIndependent_pair_of_triple {X Y Z : ℝ³} (h : LinearIndependent ℝ ![X, Y, Z]) :
    LinearIndependent ℝ ![X, Y] ∧ LinearIndependent ℝ ![Y, Z] ∧ LinearIndependent ℝ ![X, Z] :=
  ⟨by convert h.comp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl,
   by convert h.comp ![1, 2] (by decide) using 1; ext i; fin_cases i <;> rfl,
   by convert h.comp ![0, 2] (by decide) using 1; ext i; fin_cases i <;> rfl⟩

private def geodesicArc (P Q : ℝ³) (r : ℝ) : ℝ³ :=
  Real.cos r • P + Real.sin r • ((Real.sin (angle P Q))⁻¹ • (Q - ⟪P, Q⟫ • P))

private lemma geodesic_unit_vec_props {P Q : ℝ³} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1)
    (hli : LinearIndependent ℝ ![P, Q]) :
    let θ := angle P Q; let w := (Real.sin θ)⁻¹ • (Q - ⟪P, Q⟫ • P)
    0 < θ ∧ θ < Real.pi ∧ 0 < Real.sin θ ∧ ‖w‖ = 1 ∧ ⟪P, w⟫ = 0 ∧
      Real.cos θ • P + Real.sin θ • w = Q := by
  intro θ w; have hcr := EuclideanSpace.cross_ne_zero_iff_linearIndependent.2 hli
  have hsin_pos : 0 < Real.sin θ := by
    rw [show Real.sin θ = ‖EuclideanSpace.cross P Q‖ from (by
      rw [EuclideanSpace.cross_def, norm_ofLp_crossProduct, hP, hQ, one_mul, one_mul])]
    exact norm_pos_iff.2 hcr
  have hθ_pos : 0 < θ := lt_of_le_of_ne (angle_nonneg P Q) fun h0 ↦ by
    rw [← h0, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
  have hθ_lt : θ < Real.pi := lt_of_le_of_ne (angle_le_pi P Q) fun hpi ↦ by
    rw [hpi, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos
  have hcos : ⟪P, Q⟫ = Real.cos θ := by rw [cos_angle, hP, hQ, one_mul, div_one]
  have hw_orth : ⟪P, w⟫ = 0 := by
    dsimp [w]; rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      inner_self_one hP, mul_one, sub_self, mul_zero]
  have hw_norm : ‖w‖ = 1 := by
    have hsub : ‖Q - ⟪P, Q⟫ • P‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hQ, norm_smul, hP, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, real_inner_comm P Q, hcos]; linarith [Real.sin_sq_add_cos_sq θ]
    have hsq : ‖w‖ ^ 2 = 1 := by
      dsimp [w]; rw [norm_smul, mul_pow, hsub, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsin_pos)]
      field_simp [hsin_pos.ne']
    nlinarith [norm_nonneg w]
  exact ⟨hθ_pos, hθ_lt, hsin_pos, hw_norm, hw_orth, by
    dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, hcos]; abel⟩

private lemma one_add_geodesic_zero_pos {B C : Metric.sphere (0 : ℝ³) 1}
    (hli : LinearIndependent ℝ ![e₀, B.1, C.1]) :
    ∀ u : ℝ, 0 < 1 + (geodesicArc B.1 C.1 u).ofLp 0 := by
  intro u; have hB := norm_unit_sphere_fin3 B; have hC := norm_unit_sphere_fin3 C
  obtain ⟨_, _, _, hw_norm, hw_orth, _⟩ :=
    geodesic_unit_vec_props hB hC (linearIndependent_pair_of_triple hli).2.1
  let x := geodesicArc B.1 C.1 u; have hx_norm : ‖x‖ = 1 := norm_geodesic hB hw_norm hw_orth u
  have hx0_ge : -1 ≤ x.ofLp 0 := by
    have h := abs_real_inner_le_norm e₀ x
    rw [show ‖e₀‖ = 1 by simp [PiLp.norm_single], hx_norm, mul_one] at h
    simpa [EuclideanSpace.inner_single_left] using (abs_le.1 h).1
  have hx0_ne : 1 + x.ofLp 0 ≠ 0 := fun h0 ↦ by
    have heq : ⟪e₀, x⟫ = -1 := by
      have : x.ofLp 0 = -1 := by linarith
      simpa [EuclideanSpace.inner_single_left]
    have hsq : ‖x + e₀‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx_norm, show ‖e₀‖ = 1 by simp [PiLp.norm_single],
        real_inner_comm e₀ x, heq]; ring
    have hx_eq : e₀ = -x := eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
    have hw_tp : tripleProduct3 ((Real.sin (angle B.1 C.1))⁻¹ • (C.1 - ⟪B.1, C.1⟫ • B.1))
        B.1 C.1 = 0 := by
      rw [tripleProduct3_smul_left, show C.1 - ⟪B.1, C.1⟫ • B.1 = C.1 + (-⟪B.1, C.1⟫) • B.1 by
        module, tripleProduct3_add_left, tripleProduct3_smul_left, tripleProduct3_self_left,
        tripleProduct3_self_outer, mul_zero, add_zero, mul_zero]
    have htp : tripleProduct3 e₀ B.1 C.1 = 0 := by
      rw [hx_eq]; dsimp [x, geodesicArc]; rw [neg_add, tripleProduct3_add_left, tripleProduct3_def,
        inner_neg_left, real_inner_smul_left, ← tripleProduct3_def, tripleProduct3_self_left,
        tripleProduct3_def, inner_neg_left, real_inner_smul_left, ← tripleProduct3_def, hw_tp]; ring
    rw [tripleProduct3_eq_tripleProd] at htp
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent] at hli; exact hli htp
  exact lt_of_le_of_ne (by linarith) hx0_ne.symm

private lemma geodesic_vanOosterom_im_num {B w : ℝ³} (hB : ‖B‖ = 1) (hw : ⟪B, w⟫ = 0) (u : ℝ) :
    let γ := Real.cos u • B + Real.sin u • w; let γ' := (-Real.sin u) • B + Real.cos u • w
    (1 + ⟪B, γ⟫ + ⟪e₀, γ⟫ + ⟪e₀, B⟫) * tripleProduct3 e₀ B γ' -
        (⟪B, γ'⟫ + ⟪e₀, γ'⟫) * tripleProduct3 e₀ B γ =
      (1 + ⟪B, γ⟫) * (1 + ⟪e₀, B⟫) * tripleProduct3 e₀ γ γ' := by
  intro γ γ'
  have hBγ : ⟪B, γ⟫ = Real.cos u := by
    dsimp [γ]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_self_one hB, hw]; ring
  have hBγ' : ⟪B, γ'⟫ = -Real.sin u := by
    dsimp [γ']; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_self_one hB, hw]; ring
  have he₀γ : ⟪e₀, γ⟫ = Real.cos u * ⟪e₀, B⟫ + Real.sin u * ⟪e₀, w⟫ := by
    dsimp [γ]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have he₀γ' : ⟪e₀, γ'⟫ = -Real.sin u * ⟪e₀, B⟫ + Real.cos u * ⟪e₀, w⟫ := by
    dsimp [γ']; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hI : tripleProduct3 e₀ B γ = Real.sin u * tripleProduct3 e₀ B w := by
    dsimp [γ]; simp only [tripleProduct3_add_right, tripleProduct3_smul_right,
      tripleProduct3_self_right, mul_zero, zero_add]
  have hI' : tripleProduct3 e₀ B γ' = Real.cos u * tripleProduct3 e₀ B w := by
    dsimp [γ']; simp only [tripleProduct3_add_right, tripleProduct3_smul_right,
      tripleProduct3_self_right, mul_zero, zero_add]
  have htp : tripleProduct3 e₀ γ γ' = tripleProduct3 e₀ B w := by
    dsimp [γ, γ']; simp only [tripleProduct3_add_mid, tripleProduct3_add_right,
      tripleProduct3_smul_mid, tripleProduct3_smul_right, tripleProduct3_self_right, mul_zero,
      zero_add, add_zero]
    rw [tripleProduct3_swap_right e₀ w B]
    linear_combination tripleProduct3 e₀ B w * Real.sin_sq_add_cos_sq u
  rw [hBγ, hBγ', he₀γ, he₀γ', hI, hI', htp]
  linear_combination (1 + ⟪e₀, B⟫) * tripleProduct3 e₀ B w * Real.sin_sq_add_cos_sq u

/-- **Spherical triangle area-1-form integral**: along the shorter great-circle arc `γ` from `B` to
`C`, the integral of `sphereAreaForm` equals `± sphericalExcess e₀ B C` according to the sign of
`tripleProduct3 e₀ B.1 C.1`. -/
theorem integral_sphereAreaForm_geodesic_eq_sphericalExcess
    {B C : Metric.sphere (0 : ℝ³) 1} (hli : LinearIndependent ℝ ![e₀, B.1, C.1]) :
    let θ := angle B.1 C.1; let w := (Real.sin θ)⁻¹ • (C.1 - ⟪B.1, C.1⟫ • B.1)
    let γ : ℝ → ℝ³ := fun u ↦ Real.cos u • B.1 + Real.sin u • w
    let A₀ : Metric.sphere (0 : ℝ³) 1 :=
      ⟨e₀, mem_sphere_zero_iff_norm.2 (by simp [PiLp.norm_single])⟩
    ∫ u in (0 : ℝ)..θ, sphereAreaForm (γ u) (deriv γ u) =
      (if 0 ≤ tripleProduct3 e₀ B.1 C.1 then 1 else -1) * sphericalExcess A₀ B C := by
  intro θ w γ A₀; have hB := norm_unit_sphere_fin3 B; have hC := norm_unit_sphere_fin3 C
  obtain ⟨hθ_pos, hθ_lt, hsin_pos, hw_norm, hw_orth, hγ_end⟩ :=
    geodesic_unit_vec_props hB hC (linearIndependent_pair_of_triple hli).2.1
  let γ' : ℝ → ℝ³ := fun u ↦ (-Real.sin u) • B.1 + Real.cos u • w
  have hγ_d := hasDerivAt_geodesic B.1 w; have hγ_norm := norm_geodesic hB hw_norm hw_orth
  have hpos_e₀ : ∀ u, 0 < 1 + (γ u).ofLp 0 := one_add_geodesic_zero_pos hli
  let R : ℝ → ℝ := fun u ↦ 1 + ⟪B.1, γ u⟫ + ⟪e₀, γ u⟫ + ⟪e₀, B.1⟫
  let I : ℝ → ℝ := fun u ↦ tripleProduct3 e₀ B.1 (γ u)
  let R' : ℝ → ℝ := fun u ↦ ⟪B.1, γ' u⟫ + ⟪e₀, γ' u⟫
  let I' : ℝ → ℝ := fun u ↦ tripleProduct3 e₀ B.1 (γ' u)
  let W : ℝ → ℂ := fun u ↦ (R u : ℂ) + (I u : ℂ) * Complex.I
  let W' : ℝ → ℂ := fun u ↦ (R' u : ℂ) + (I' u : ℂ) * Complex.I
  have hW_d : ∀ u, HasDerivAt W (W' u) u := fun u ↦ by
    have hR : HasDerivAt R (R' u) u := ((((hasDerivAt_const u (1 : ℝ)).add
      ((hasDerivAt_const u B.1).inner ℝ (hγ_d u))).add
      ((hasDerivAt_const u e₀).inner ℝ (hγ_d u))).add_const ⟪e₀, B.1⟫).congr_deriv
      (by simp [R', γ'])
    have hI : HasDerivAt I (I' u) u := by
      refine (((hasDerivAt_const u (cross3 e₀ B.1)).inner ℝ (hγ_d u)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ tripleProduct3_eq_inner_cross3_left e₀ B.1 (γ r))).congr_deriv
        ?_
      rw [inner_zero_left, add_zero, ← tripleProduct3_eq_inner_cross3_left]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hR).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hI).mul_const Complex.I)).congr_deriv
      (by simp [W'])
  have htp_ne : tripleProduct3 e₀ B.1 C.1 ≠ 0 := by
    rw [tripleProduct3_eq_tripleProd]
    exact EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.2 hli
  have hW_slit : ∀ u ∈ Set.Icc 0 θ, W u ∈ Complex.slitPlane := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [Complex.mem_slitPlane_iff]; left
      have hB0 : 0 < 1 + B.1.ofLp 0 := by simpa [γ] using hpos_e₀ 0
      change 0 < (W 0).re; rw [show (W 0).re = 2 * (1 + B.1.ofLp 0) by
        simp [W, R, γ, EuclideanSpace.inner_single_left]; ring]; linarith
    · rw [Complex.mem_slitPlane_iff]; right
      have hsin_u := Real.sin_pos_of_pos_of_lt_pi hu_pos (hu.2.trans_lt hθ_lt)
      have hIu : I u = (Real.sin u / Real.sin θ) * tripleProduct3 e₀ B.1 C.1 := by
        dsimp [I, γ, w]; rw [show C.1 - ⟪B.1, C.1⟫ • B.1 = C.1 + (-⟪B.1, C.1⟫) • B.1 by module]
        simp only [tripleProduct3_add_right, tripleProduct3_smul_right, tripleProduct3_self_right,
          mul_zero, zero_add, add_zero]; ring
      change (W u).im ≠ 0; rw [show (W u).im = I u by simp [W], hIu]
      exact mul_ne_zero (div_pos hsin_u hsin_pos).ne' htp_ne
  have hnorm_id : ∀ u, R u ^ 2 + I u ^ 2 =
      2 * (1 + ⟪B.1, γ u⟫) * (1 + ⟪e₀, γ u⟫) * (1 + ⟪e₀, B.1⟫) := fun u ↦ by
    have htp2 := EuclideanSpace.tripleProd_sq_of_norm_one
      (by simp [PiLp.norm_single] : ‖e₀‖ = 1) hB (hγ_norm u)
    rw [← tripleProduct3_eq_tripleProd] at htp2
    have hpoly := two_mul_one_add_prod_sub_sq ⟪B.1, γ u⟫ ⟪e₀, γ u⟫ ⟪e₀, B.1⟫
    rw [real_inner_comm e₀ (γ u)] at htp2; dsimp [R, I]; linarith [htp2, hpoly]
  have him_eq : ∀ u ∈ Set.Icc 0 θ,
      (W' u / W u).im = (1 / 2 : ℝ) * sphereAreaForm (γ u) (deriv γ u) := fun u hu ↦ by
    have h1B : 1 + ⟪B.1, γ u⟫ ≠ 0 := by
      have hBγ : ⟪B.1, γ u⟫ = Real.cos u := by
        dsimp [γ]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_self_one hB, hw_orth]; ring
      rw [hBγ]; have hcos := Real.strictAntiOn_cos ⟨hu.1, (hu.2 : u ≤ θ).trans hθ_lt.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ ((hu.2 : u ≤ θ).trans_lt hθ_lt)
      rw [Real.cos_pi] at hcos; linarith
    have he₀γ_coord : (γ u).ofLp 0 = ⟪e₀, γ u⟫ := by simp [EuclideanSpace.inner_single_left]
    have h1e₀B : 1 + ⟪e₀, B.1⟫ ≠ 0 := by
      rw [← show B.1.ofLp 0 = ⟪e₀, B.1⟫ from (by simp [EuclideanSpace.inner_single_left])]
      simpa [γ, geodesicArc] using (hpos_e₀ 0).ne'
    have h1e₀γ : 1 + ⟪e₀, γ u⟫ ≠ 0 := by rw [← he₀γ_coord]; exact (hpos_e₀ u).ne'
    have him_div : (W' u / W u).im = (R u * I' u - R' u * I u) / (R u ^ 2 + I u ^ 2) := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
      simp only [W, W', Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, Complex.normSq_apply]; ring
    have hnum := geodesic_vanOosterom_im_num hB hw_orth u
    change R u * I' u - R' u * I u =
      (1 + ⟪B.1, γ u⟫) * (1 + ⟪e₀, B.1⟫) * tripleProduct3 e₀ (γ u) (γ' u) at hnum
    rw [him_div, hnum, hnorm_id u, (hγ_d u).deriv, sphereAreaForm_def, he₀γ_coord]
    set a₁ := 1 + ⟪B.1, γ u⟫; set a₂ := 1 + ⟪e₀, B.1⟫; set a₃ := 1 + ⟪e₀, γ u⟫
    set tp := tripleProduct3 e₀ (γ u) (γ' u); field_simp
  have hderiv_half : ∀ u ∈ Set.uIcc 0 θ,
      HasDerivAt (fun r ↦ Complex.arg (W r)) ((1 / 2 : ℝ) * sphereAreaForm (γ u) (deriv γ u)) u :=
    fun u hu ↦ by
      rw [Set.uIcc_of_le hθ_pos.le] at hu
      simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
          ((hW_d u).clog_real (hW_slit u hu))).congr_deriv (him_eq u hu)
  have hint_cont : ContinuousOn (fun u ↦ (1 / 2 : ℝ) * sphereAreaForm (γ u) (deriv γ u))
      (Set.uIcc 0 θ) := by
    rw [show (fun u ↦ (1 / 2 : ℝ) * sphereAreaForm (γ u) (deriv γ u)) =
      fun u ↦ (1 / 2 : ℝ) * sphereAreaForm (γ u) (γ' u) from
      (funext fun u ↦ by rw [(hγ_d u).deriv])]
    exact continuousOn_const.mul (continuousOn_sphereAreaForm_pair (by dsimp [γ]; fun_prop)
      (by dsimp [γ']; fun_prop) fun u _ ↦ (hpos_e₀ u).ne')
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_half hint_cont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, show Complex.arg (W 0) = 0 by
    have hB0 : 0 < 1 + B.1.ofLp 0 := by simpa [γ] using hpos_e₀ 0
    have hW0 : W 0 = ((2 * (1 + B.1.ofLp 0) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [W, R, γ, EuclideanSpace.inner_single_left]; ring
      · simp [W, I, γ]
    rw [hW0, Complex.arg_ofReal_of_nonneg (by linarith)], sub_zero] at hftc
  have hWθ : W θ = ((1 + ⟪B.1, C.1⟫ + ⟪C.1, A₀.1⟫ + ⟪A₀.1, B.1⟫ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd A₀.1 B.1 C.1 : ℂ) * Complex.I := by
    dsimp only [W, R, I, A₀, γ, w]
    rw [hγ_end, real_inner_comm e₀ C.1, tripleProduct3_eq_tripleProd]
  split_ifs with htp_pos
  · have hδ : 0 < EuclideanSpace.tripleProd A₀.1 B.1 C.1 := by
      rw [← tripleProduct3_eq_tripleProd]; exact lt_of_le_of_ne htp_pos htp_ne.symm
    have hargθ := arg_vanOosterom_strackee hδ; rw [← hWθ] at hargθ; linarith
  · push Not at htp_pos
    have hδ : 0 < EuclideanSpace.tripleProd A₀.1 C.1 B.1 := by
      rw [← tripleProduct3_eq_tripleProd, tripleProduct3_swap_right]; linarith
    let z : ℂ := ((1 + ⟪C.1, B.1⟫ + ⟪B.1, A₀.1⟫ + ⟪A₀.1, C.1⟫ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd A₀.1 C.1 B.1 : ℂ) * Complex.I
    have hz_arg := arg_vanOosterom_strackee hδ
    have hWθ_conj : W θ = (starRingEnd ℂ) z := by
      rw [hWθ]; apply Complex.ext
      · simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, Complex.conj_re]
        rw [real_inner_comm C.1 B.1, real_inner_comm B.1 A₀.1, real_inner_comm A₀.1 C.1]; ring
      · simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, Complex.conj_im]
        rw [EuclideanSpace.tripleProd_swap_last]
    have hz_ne : Complex.arg z ≠ Real.pi := fun hpi ↦ by
      rw [hpi, sphericalExcess_swap_last] at hz_arg
      linarith [sphericalExcess_lt_two_pi (A := A₀) (B := B) (C := C) hli]
    have hargθ : Complex.arg (W θ) = -sphericalExcess A₀ B C / 2 := by
      rw [hWθ_conj, Complex.arg_conj, ite_eq_right hz_ne, hz_arg, sphericalExcess_swap_last]; ring
    linarith

private lemma frameComplexCoord_linear_comb {x u₁ u₂ : ℝ³} (c₁ c₂ : ℝ) :
    frameComplexCoord x (c₁ • u₁ + c₂ • u₂) =
      (c₁ : ℂ) * frameComplexCoord x u₁ + (c₂ : ℂ) * frameComplexCoord x u₂ := by
  apply Complex.ext <;> simp [frameComplexCoord_def, inner_add_left, real_inner_smul_left]

private lemma geodesic_deriv_end (P Q : ℝ³) (b : ℝ) (hb : 0 < Real.sin b)
    (hPQ : ⟪P, Q⟫ = Real.cos b) :
    let w := (Real.sin b)⁻¹ • (Q - ⟪P, Q⟫ • P)
    (-Real.sin b) • P + Real.cos b • w = -((Real.sin b)⁻¹ • (P - ⟪Q, P⟫ • Q)) := by
  intro w; dsimp [w]; rw [real_inner_comm P Q, hPQ]; simp only [smul_sub, smul_smul]
  have h1 : -Real.sin b - Real.cos b * ((Real.sin b)⁻¹ * Real.cos b) = -(Real.sin b)⁻¹ := by
    field_simp [hb.ne']; linear_combination -Real.sin_sq_add_cos_sq b
  rw [show (-Real.sin b) • P + ((Real.cos b * (Real.sin b)⁻¹) • Q -
      (Real.cos b * ((Real.sin b)⁻¹ * Real.cos b)) • P) =
      (-Real.sin b - Real.cos b * ((Real.sin b)⁻¹ * Real.cos b)) • P +
      (Real.cos b * (Real.sin b)⁻¹) • Q by module, h1]; module

/-- For `0 < K` and `K * L < π`, `darbouxPos κ K s` avoids `-e₀` on `[0, L]`. -/
theorem darbouxPos_avoid_neg_e₀ {κ : ℝ → ℝ} (hκ : Continuous κ) {K L : ℝ} (hK : 0 < K)
    (hKL : K * L < Real.pi) : ∀ s ∈ Set.Icc 0 L, 1 + (darbouxPos κ K s).ofLp 0 ≠ 0 :=
  fun s hs ↦ by
    have hang : angle e₀ (darbouxPos κ K s) < Real.pi := by
      have h1 := angle_darbouxPos_le hκ hK.le hs.1 (by nlinarith [hs.2])
      rw [darbouxPos_zero] at h1; exact h1.trans_lt (by nlinarith [hs.2])
    have hcos := Real.strictAntiOn_cos ⟨angle_nonneg _ _, hang.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hang
    rw [Real.cos_pi] at hcos
    have hinner : ⟪e₀, darbouxPos κ K s⟫ = Real.cos (angle e₀ (darbouxPos κ K s)) := by
      rw [cos_angle, show ‖e₀‖ = 1 by simp [PiLp.norm_single],
        (isRightHandedFrame3_darbouxFrame hκ K s).norm_t, one_mul, div_one]
    have h0 : (darbouxPos κ K s).ofLp 0 = ⟪e₀, darbouxPos κ K s⟫ := by
      simp [EuclideanSpace.inner_single_left]
    exact ne_of_gt (by linarith)

private lemma geodesic_endpoint_holonomy {P Q : ℝ³} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1)
    (hli : LinearIndependent ℝ ![P, Q])
    (havoid : ∀ r ∈ Set.Icc 0 (angle P Q), 1 + (geodesicArc P Q r).ofLp 0 ≠ 0) :
    let θ := angle P Q; let w := (Real.sin θ)⁻¹ • (Q - ⟪P, Q⟫ • P)
    let u := (Real.sin θ)⁻¹ • (P - ⟪Q, P⟫ • Q)
    frameComplexCoord Q (-u) = Complex.exp (Complex.I *
      ((∫ r in (0 : ℝ)..θ, sphereAreaForm (geodesicArc P Q r) (deriv (geodesicArc P Q) r) : ℝ) :
        ℂ)) * frameComplexCoord P w := by
  intro θ w u
  obtain ⟨hθ_pos, _, hsin_pos, hw_norm, hw_orth, hγ_end⟩ := geodesic_unit_vec_props hP hQ hli
  have hhol := frameComplexCoord_geodesic_tangent hP hw_norm hw_orth hθ_pos.le havoid
  have h_db : deriv (geodesicArc P Q) θ = -u := by
    rw [show geodesicArc P Q = fun r ↦ Real.cos r • P + Real.sin r • w from rfl,
      (hasDerivAt_geodesic P w θ).deriv]
    exact geodesic_deriv_end P Q θ hsin_pos (by rw [cos_angle, hP, hQ, one_mul, div_one])
  have h_d0 : deriv (geodesicArc P Q) 0 = w := by
    rw [show geodesicArc P Q = fun r ↦ Real.cos r • P + Real.sin r • w from rfl]
    simpa using (hasDerivAt_geodesic P w 0).deriv
  have hγθ : geodesicArc P Q θ = Q := hγ_end
  change frameComplexCoord (geodesicArc P Q θ) (deriv (geodesicArc P Q) θ) =
    Complex.exp (Complex.I * ((∫ r in (0 : ℝ)..θ,
      sphereAreaForm (geodesicArc P Q r) (deriv (geodesicArc P Q) r) : ℝ) : ℂ)) *
      frameComplexCoord (geodesicArc P Q 0) (deriv (geodesicArc P Q) 0) at hhol
  rwa [hγθ, h_db, show geodesicArc P Q 0 = P by simp [geodesicArc], h_d0] at hhol

private lemma axisRot_unit_tan_vec {C : ℝ³} (θ s : ℝ) {P Q P' Q' : ℝ³}
    (hP : axisRot C θ P = P') (hQ : axisRot C θ Q = Q') (hinner : ⟪Q, P⟫ = ⟪Q', P'⟫) :
    axisRot C θ (s • (P - ⟪Q, P⟫ • Q)) = s • (P' - ⟪Q', P'⟫ • Q') := by
  rw [axisRot_smul_right, show P - ⟪Q, P⟫ • Q = P + (-⟪Q, P⟫) • Q by module, axisRot_add_right,
    axisRot_smul_right, hP, hQ, hinner]; module

/-- Complex frame coordinate of `axisRot C (σ * x) e₁` at `B` for an isosceles spherical
triangle `A₀ B C` with `A₀ = e₀` and `AC = BC`. -/
theorem frameComplexCoord_rot_eq (A₀ B C : Metric.sphere (0 : ℝ³) 1) (hA0 : A₀.1 = e₀)
    (hli : LinearIndependent ℝ ![A₀.1, B.1, C.1]) (hAC : angle A₀.1 C.1 = angle B.1 C.1) :
    let x := sphericalAngle B C A₀; let σ : ℝ := if 0 ≤ tripleProduct3 C.1 A₀.1 B.1 then 1 else -1
    1 + B.1.ofLp 0 ≠ 0 ∧ axisRot C.1 (σ * x) e₀ = B.1 ∧
      frameComplexCoord B.1 (axisRot C.1 (σ * x) e₁) =
        Complex.exp (Complex.I * ((σ * x - σ * sphericalExcess A₀ B C : ℝ) : ℂ)) := by
  intro x σ; have hB := norm_unit_sphere_fin3 B; have hC := norm_unit_sphere_fin3 C
  have he₀ : ‖e₀‖ = 1 := by simp [PiLp.norm_single]
  have hli0 : LinearIndependent ℝ ![e₀, B.1, C.1] := hA0 ▸ hli
  have hAC0 : angle e₀ C.1 = angle B.1 C.1 := hA0 ▸ hAC
  have hAC_li0 : LinearIndependent ℝ ![e₀, C.1] := (linearIndependent_pair_of_triple hli0).2.2
  have hBC_li : LinearIndependent ℝ ![B.1, C.1] := (linearIndependent_pair_of_triple hli0).2.1
  have hCA_li : LinearIndependent ℝ ![C.1, e₀] := by
    convert hli0.comp ![2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
  let b := angle B.1 C.1
  obtain ⟨hb0_pos, hb0_lt, _, hwAC_norm, hwAC_orth, hγAC_end⟩ :=
    geodesic_unit_vec_props he₀ hC hAC_li0
  have hγAC_avoid : ∀ r ∈ Set.Icc 0 (angle e₀ C.1), 1 + (geodesicArc e₀ C.1 r).ofLp 0 ≠ 0 :=
    fun r hr ↦ by
      have hcos := Real.strictAntiOn_cos ⟨hr.1, (hr.2 : r ≤ angle e₀ C.1).trans hb0_lt.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ ((hr.2 : r ≤ angle e₀ C.1).trans_lt hb0_lt)
      rw [Real.cos_pi] at hcos
      have he₀γ : (geodesicArc e₀ C.1 r).ofLp 0 = Real.cos r := by
        rw [show (geodesicArc e₀ C.1 r).ofLp 0 = ⟪e₀, geodesicArc e₀ C.1 r⟫ from
          (by simp [EuclideanSpace.inner_single_left])]
        dsimp [geodesicArc]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_self_one he₀, hwAC_orth]; ring
      rw [he₀γ]; linarith
  have hC_avoid : 1 + C.1.ofLp 0 ≠ 0 := by
    rw [← hγAC_end]; exact hγAC_avoid (angle e₀ C.1) ⟨hb0_pos.le, le_rfl⟩
  have hγBC_avoid : ∀ r ∈ Set.Icc 0 (angle B.1 C.1), 1 + (geodesicArc B.1 C.1 r).ofLp 0 ≠ 0 :=
    fun r _ ↦ (one_add_geodesic_zero_pos hli0 r).ne'
  have hB_avoid : 1 + B.1.ofLp 0 ≠ 0 := by
    simpa [geodesicArc] using hγBC_avoid 0 ⟨le_rfl, (hAC0 ▸ hb0_pos).le⟩
  have hhol_AC := geodesic_endpoint_holonomy he₀ hC hAC_li0 hγAC_avoid
  have hγAC_zero : ∫ r in (0 : ℝ)..angle e₀ C.1,
      sphereAreaForm (geodesicArc e₀ C.1 r) (deriv (geodesicArc e₀ C.1) r) = 0 := by
    rw [show geodesicArc e₀ C.1 = fun r ↦ Real.cos r • e₀ + Real.sin r •
      ((Real.sin (angle e₀ C.1))⁻¹ • (C.1 - ⟪e₀, C.1⟫ • e₀)) from rfl]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun r _ ↦
      sphereAreaForm_greatCircle_through_e₀ (v := C.1) (fun t ↦ Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _
          (Submodule.subset_span (by simp))))))) (hasDerivAt_geodesic e₀ _ r).differentiableAt),
      intervalIntegral.integral_zero]
  dsimp only at hhol_AC
  rw [hγAC_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hAC0] at hhol_AC
  have hhol_BC := geodesic_endpoint_holonomy hB hC hBC_li hγBC_avoid
  have hexcess := integral_sphereAreaForm_geodesic_eq_sphericalExcess hli0
  have hA_eq : (⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩ : Metric.sphere (0 : ℝ³) 1) = A₀ :=
    Subtype.ext hA0.symm
  have hσ_eq : (if 0 ≤ tripleProduct3 e₀ B.1 C.1 then (1 : ℝ) else -1) = σ := by
    dsimp [σ]; rw [hA0, tripleProduct3_cyclic C.1 e₀ B.1]
  dsimp only at hhol_BC hexcess; rw [hA_eq, hσ_eq] at hexcess
  change ∫ r in (0 : ℝ)..angle B.1 C.1,
    sphereAreaForm (geodesicArc B.1 C.1 r) (deriv (geodesicArc B.1 C.1) r) =
      σ * sphericalExcess A₀ B C at hexcess
  rw [hexcess] at hhol_BC
  let wAC := (Real.sin b)⁻¹ • (C.1 - ⟪e₀, C.1⟫ • e₀)
  let wBC := (Real.sin b)⁻¹ • (C.1 - ⟪B.1, C.1⟫ • B.1)
  let uCA := (Real.sin b)⁻¹ • (e₀ - ⟪C.1, e₀⟫ • C.1)
  let uCB := (Real.sin b)⁻¹ • (B.1 - ⟪C.1, B.1⟫ • C.1)
  have hcos_AC : ⟪e₀, C.1⟫ = Real.cos b := by
    dsimp [b]; rw [← hAC0, cos_angle, he₀, hC, one_mul, div_one]
  have hcos_BC : ⟪B.1, C.1⟫ = Real.cos b := by dsimp [b]; rw [cos_angle, hB, hC, one_mul, div_one]
  have hCA_inner : ⟪C.1, A₀.1⟫ = ⟪C.1, B.1⟫ := by
    rw [hA0, real_inner_comm e₀ C.1, real_inner_comm B.1 C.1, hcos_AC, hcos_BC]
  have hrot_A : axisRot C.1 (σ * x) e₀ = B.1 := by
    have h := axisRot_eq_of_eq_inner_of_angle hli hCA_inner
    change axisRot C.1 (σ * x) A₀.1 = B.1 at h; rwa [hA0] at h
  have hrot_C := axisRot_self hC (σ * x)
  have hrot_uCA : axisRot C.1 (σ * x) uCA = uCB :=
    axisRot_unit_tan_vec (σ * x) (Real.sin b)⁻¹ hrot_A hrot_C (hA0 ▸ hCA_inner)
  have hrot_wAC : axisRot C.1 (σ * x) wAC = wBC :=
    axisRot_unit_tan_vec (σ * x) (Real.sin b)⁻¹ hrot_C hrot_A (hcos_AC.trans hcos_BC.symm)
  obtain ⟨_, _, _, huCA_norm, huCA_orth, _⟩ := geodesic_unit_vec_props hC he₀ hCA_li
  have hfr_C : IsRightHandedFrame3 C.1 uCA (cross3 C.1 uCA) :=
    (isRightHandedFrame3_iff _ _ _).2 ⟨hC,
      by simpa [uCA, show angle C.1 e₀ = b from (by rw [angle_comm, hAC0])] using huCA_norm,
      by simpa [uCA, show angle C.1 e₀ = b from (by rw [angle_comm, hAC0])] using huCA_orth, rfl⟩
  have hcoord_deriv_eq : frameComplexCoord C.1 (-uCB) =
      Complex.exp (Complex.I * ((σ * x : ℝ) : ℂ)) * frameComplexCoord C.1 (-uCA) := by
    have hneg : ∀ v₁ v₂ : ℝ³, frameComplexCoord v₁ (-v₂) = -frameComplexCoord v₁ v₂ :=
      fun v₁ v₂ ↦ by apply Complex.ext <;> simp [frameComplexCoord_def]
    rw [hneg, hneg, ← hrot_uCA, frameComplexCoord_axisRot_tangent hfr_C hC_avoid]; ring
  change frameComplexCoord C.1 (-uCA) = frameComplexCoord e₀ wAC at hhol_AC
  change frameComplexCoord C.1 (-uCB) = Complex.exp (Complex.I *
    ((σ * sphericalExcess A₀ B C : ℝ) : ℂ)) * frameComplexCoord B.1 wBC at hhol_BC
  rw [hhol_AC, hhol_BC] at hcoord_deriv_eq; rw [hAC0] at hwAC_norm hwAC_orth
  let z₀ := frameComplexCoord e₀ wAC
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have hn := norm_frameComplexCoord_eq_one ((isRightHandedFrame3_iff _ _ _).2
      ⟨he₀, hwAC_norm, hwAC_orth, rfl⟩) (by simp)
    change ‖z₀‖ = 1 at hn; rw [h0, norm_zero] at hn; norm_num at hn
  have hbase : IsRightHandedFrame3 e₀ e₁ e₂ := by
    simpa [EuclideanSpace.basisFun_apply] using isRightHandedFrame3_basisFun
  have hwAC_exp : wAC = z₀.re • e₁ + z₀.im • e₂ := by
    have h := hbase.eq_inner_smul_add wAC
    rw [show ⟪e₀, wAC⟫ = 0 from hwAC_orth, zero_smul, zero_add] at h
    simpa [z₀, frameComplexCoord_def, real_inner_comm] using h
  have hfr_rot : IsRightHandedFrame3 B.1 (axisRot C.1 (σ * x) e₁) (axisRot C.1 (σ * x) e₂) := by
    have h1 := isRightHandedFrame3_axisRot hC (σ * x) hbase; rwa [hrot_A] at h1
  have hcoord_wBC : frameComplexCoord B.1 wBC =
      z₀ * frameComplexCoord B.1 (axisRot C.1 (σ * x) e₁) := by
    rw [← hrot_wAC, hwAC_exp, axisRot_add_right, axisRot_smul_right, axisRot_smul_right,
      frameComplexCoord_linear_comb, frameComplexCoord_cross3 hfr_rot hB_avoid]
    conv_rhs => rw [← Complex.re_add_im z₀]
    ring
  rw [hcoord_wBC] at hcoord_deriv_eq; refine ⟨hB_avoid, hrot_A, ?_⟩
  have h_exp : Complex.exp (Complex.I * ((σ * sphericalExcess A₀ B C : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((σ * x - σ * sphericalExcess A₀ B C : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((σ * x : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  apply mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) hz₀_ne)
  rw [mul_assoc, hcoord_deriv_eq, ← h_exp]; ring

/-- Modulo-`2π` variant of `darbouxFrame_period_eq_axisRot_of_signedArea`, allowing the signed
spherical area `(∫_0^L ω) + σ Ω` to differ from `σ x` by an integer multiple of `2π`. -/
theorem darbouxFrame_period_eq_axisRot_of_signedArea_mod
    {κ : ℝ → ℝ} (hκ : Continuous κ) {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hKL : K * L < Real.pi) (hper : Function.Periodic κ L) {m : ℤ}
    (hκ_int : ∫ s in (0 : ℝ)..L, κ s = (2 * Real.pi) * (m : ℝ))
    (C : Metric.sphere (0 : ℝ³) 1)
    (hli : LinearIndependent ℝ ![darbouxPos κ K 0, darbouxPos κ K L, C.1])
    (hAC : angle (darbouxPos κ K 0) C.1 = angle (darbouxPos κ K L) C.1)
    (harea :
      let A : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K 0,
        mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t⟩
      let B : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K L,
        mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K L).norm_t⟩
      let σ : ℝ := if 0 ≤ tripleProduct3 C.1 A.1 B.1 then 1 else -1
      ∃ k : ℤ, (∫ s in (0 : ℝ)..L, sphereAreaForm (darbouxPos κ K s) (K • darbouxTan κ K s)) +
        σ * sphericalExcess A B C = σ * sphericalAngle B C A + (2 * Real.pi) * (k : ℝ)) :
    let A : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K 0,
      mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t⟩
    let B : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K L,
      mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K L).norm_t⟩
    let x : ℝ := sphericalAngle B C A
    let σ : ℝ := if 0 ≤ tripleProduct3 C.1 A.1 B.1 then 1 else -1
    darbouxTan κ K L = axisRot C.1 (σ * x) (darbouxTan κ K 0) ∧
    darbouxFrame κ K L =
      (axisRotIso C.1 (mem_sphere_zero_iff_norm.1 C.2) (σ * x)).toContinuousLinearMap ∧
    (∀ n : ℕ, 1 ≤ n → x = 2 * Real.pi / (n : ℝ) →
      (darbouxFrame κ K L) ^ n = 1 ∧
      (∀ s : ℝ, darbouxFrame κ K (s + (n : ℝ) * L) = darbouxFrame κ K s) ∧
      (∀ s : ℝ, darbouxPos κ K (s + (n : ℝ) * L) = darbouxPos κ K s)) := by
  intro A B x σ; have hA0 : A.1 = e₀ := darbouxPos_zero κ K
  have hC := norm_unit_sphere_fin3 C; have havoid := darbouxPos_avoid_neg_e₀ hκ hK hKL
  let I_curve := ∫ s in (0 : ℝ)..L, sphereAreaForm (darbouxPos κ K s) (K • darbouxTan κ K s)
  have hcurve_cont : ContinuousOn
      (fun s ↦ sphereAreaForm (darbouxPos κ K s) (K • darbouxTan κ K s)) (Set.Icc 0 L) :=
    continuousOn_sphereAreaForm_pair
      ((continuous_uncurry_darbouxPos hκ).comp (continuous_const.prodMk continuous_id))
      ((continuous_const : Continuous fun _ : ℝ ↦ K).smul
        ((continuous_uncurry_darbouxTan hκ).comp (continuous_const.prodMk continuous_id) :
          Continuous (darbouxTan κ K))) havoid
  have hhol_curve : frameComplexCoord B.1 (darbouxTan κ K L) =
      Complex.exp (Complex.I * (I_curve : ℂ)) := by
    rw [frameComplexCoord_darbouxPos_darbouxTan hκ K hL.le havoid,
      intervalIntegral.integral_add (hκ.intervalIntegrable 0 L)
        (hcurve_cont.intervalIntegrable_of_Icc hL.le), hκ_int, Complex.ofReal_add, mul_add,
      Complex.exp_add, Complex.exp_eq_one_iff.2 ⟨m, by push_cast; ring⟩, one_mul,
      show darbouxPos κ K 0 = e₀ from darbouxPos_zero κ K,
      show darbouxTan κ K 0 = e₁ from darbouxTan_zero κ K, frameComplexCoord_e₀_e₁, mul_one]
  obtain ⟨hB_avoid, hrot_A, hcoord_rot⟩ := frameComplexCoord_rot_eq A B C hA0 hli hAC
  obtain ⟨k, hk⟩ := harea
  have harea' : σ * x - σ * sphericalExcess A B C = I_curve + (2 * Real.pi) * ((-k : ℤ) : ℝ) := by
    have ha := hk; dsimp only at ha; push_cast; linarith
  change frameComplexCoord B.1 (axisRot C.1 (σ * x) e₁) =
    Complex.exp (Complex.I * ((σ * x - σ * sphericalExcess A B C : ℝ) : ℂ)) at hcoord_rot
  have hexp_eq : Complex.exp (Complex.I * ((σ * x - σ * sphericalExcess A B C : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (I_curve : ℂ)) := by
    have h1 : Complex.exp (Complex.I * ((2 * Real.pi * ((-k : ℤ) : ℝ) : ℝ) : ℂ)) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨-k, by push_cast; ring⟩
    rw [harea', Complex.ofReal_add, mul_add, Complex.exp_add, h1, mul_one]
  rw [hexp_eq, ← hhol_curve] at hcoord_rot
  have hbase : IsRightHandedFrame3 e₀ e₁ e₂ := by
    simpa [EuclideanSpace.basisFun_apply] using isRightHandedFrame3_basisFun
  have hfr_L := isRightHandedFrame3_darbouxFrame hκ K L
  have hfr_L' : IsRightHandedFrame3 (darbouxFrame κ K L e₀) (darbouxFrame κ K L e₁)
      (darbouxFrame κ K L e₂) := by
    rwa [← darbouxPos_def κ K L, ← darbouxTan_def κ K L, ← darbouxBinorm_def κ K L]
  have hfr_rot : IsRightHandedFrame3 B.1 (axisRot C.1 (σ * x) e₁) (axisRot C.1 (σ * x) e₂) := by
    have h1 := isRightHandedFrame3_axisRot hC (σ * x) hbase; rwa [hrot_A] at h1
  have htan_eq : darbouxTan κ K L = axisRot C.1 (σ * x) (darbouxTan κ K 0) := by
    rw [darbouxTan_zero]; exact eq_of_frameComplexCoord_eq hB_avoid hfr_L hfr_rot hcoord_rot.symm
  have hframe_eq : darbouxFrame κ K L = (axisRotIso C.1 hC (σ * x)).toContinuousLinearMap :=
    eq_of_isRightHandedFrame3_eq hbase hfr_L' (isRightHandedFrame3_axisRot hC (σ * x) hbase)
      (by rw [← darbouxPos_def κ K L]; exact hrot_A.symm)
      (by rw [← darbouxTan_def κ K L, ← darbouxTan_zero κ K]; exact htan_eq)
  refine ⟨htan_eq, hframe_eq, fun n _ hx_eq ↦ ?_⟩
  have hpow : (darbouxFrame κ K L) ^ n = 1 := by
    rw [hframe_eq, show x = 2 * Real.pi / (n : ℝ) from hx_eq]
    exact toContinuousLinearMap_axisRotIso_pow_two_pi_div C.1 hC
      (by dsimp [σ]; split_ifs <;> simp) n
  refine ⟨hpow, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [darbouxFrame_natCast_mul_period hκ hper K s n, hpow]; ext v; simp
  · rw [darbouxPos_def, darbouxPos_def, darbouxFrame_natCast_mul_period hκ hper K s n, hpow]; simp

/-- **Gauss–Bonnet Closing Theorem for spherical curves**:
For a continuous periodic curvature `κ` of period `L > 0` with `K > 0`, `K * L < π`, total geodesic
curvature `2π m` (`m : ℤ`), and a triangle vertex `C` equidistant from `A = p(0) = e₀` and
`B = p(L)` satisfying the signed area identity `(∫_0^L ω) + σ Ω = σ x`, the period propagator
`darbouxFrame κ K L` equals the Rodrigues rotation around `C` by angle `σ x`, and closes in `n`
periods whenever `x = 2π / n`. -/
theorem darbouxFrame_period_eq_axisRot_of_signedArea
    {κ : ℝ → ℝ} (hκ : Continuous κ) {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hKL : K * L < Real.pi) (hper : Function.Periodic κ L) {m : ℤ}
    (hκ_int : ∫ s in (0 : ℝ)..L, κ s = (2 * Real.pi) * (m : ℝ))
    (C : Metric.sphere (0 : ℝ³) 1)
    (hli : LinearIndependent ℝ ![darbouxPos κ K 0, darbouxPos κ K L, C.1])
    (hAC : angle (darbouxPos κ K 0) C.1 = angle (darbouxPos κ K L) C.1)
    (harea :
      let A : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K 0,
        mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t⟩
      let B : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K L,
        mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K L).norm_t⟩
      let σ : ℝ := if 0 ≤ tripleProduct3 C.1 A.1 B.1 then 1 else -1
      (∫ s in (0 : ℝ)..L, sphereAreaForm (darbouxPos κ K s) (K • darbouxTan κ K s)) +
        σ * sphericalExcess A B C = σ * sphericalAngle B C A) :
    let A : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K 0,
      mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t⟩
    let B : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K L,
      mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K L).norm_t⟩
    let x : ℝ := sphericalAngle B C A
    let σ : ℝ := if 0 ≤ tripleProduct3 C.1 A.1 B.1 then 1 else -1
    darbouxTan κ K L = axisRot C.1 (σ * x) (darbouxTan κ K 0) ∧
    darbouxFrame κ K L =
      (axisRotIso C.1 (mem_sphere_zero_iff_norm.1 C.2) (σ * x)).toContinuousLinearMap ∧
    (∀ n : ℕ, 1 ≤ n → x = 2 * Real.pi / (n : ℝ) →
      (darbouxFrame κ K L) ^ n = 1 ∧
      (∀ s : ℝ, darbouxFrame κ K (s + (n : ℝ) * L) = darbouxFrame κ K s) ∧
      (∀ s : ℝ, darbouxPos κ K (s + (n : ℝ) * L) = darbouxPos κ K s)) :=
  darbouxFrame_period_eq_axisRot_of_signedArea_mod hκ hL hK hKL hper hκ_int C hli hAC
    ⟨0, by simpa using harea⟩

end GaussBonnetClosing

section ConcreteWitnesses

/-- **Concrete non-vacuity witness** for `darbouxFrame_period_eq_axisRot_of_signedArea`:
along the equator (`κ ≡ 0`, `K = 1`, `L = 2π / 3`) with polar axis `C = e₂`, all hypotheses hold
and the Darboux frame closes cleanly in `n = 3` periods (while remaining open after `1` period). -/
theorem darbouxFrame_equator_two_pi_div_three_closes :
    (darbouxFrame (fun _ ↦ 0) 1 (2 * Real.pi / 3)) ^ 3 = 1 ∧
    (∀ s : ℝ, darbouxFrame (fun _ ↦ 0) 1 (s + (3 : ℝ) * (2 * Real.pi / 3)) =
      darbouxFrame (fun _ ↦ 0) 1 s) ∧
    (∀ s : ℝ, darbouxPos (fun _ ↦ 0) 1 (s + (3 : ℝ) * (2 * Real.pi / 3)) =
      darbouxPos (fun _ ↦ 0) 1 s) ∧
    darbouxPos (fun _ ↦ 0) 1 (2 * Real.pi / 3) ≠ darbouxPos (fun _ ↦ 0) 1 0 := by
  let κ : ℝ → ℝ := fun _ ↦ 0; let L := 2 * Real.pi / 3; let K : ℝ := 1
  have hκ : Continuous κ := continuous_const; have hL : 0 < L := by positivity
  have hK : 0 < K := one_pos; have hKL : K * L < Real.pi := by dsimp [K, L]; linarith [Real.pi_pos]
  have hper : Function.Periodic κ L := fun _ ↦ rfl
  have hκ_int : ∫ s in (0 : ℝ)..L, κ s = (2 * Real.pi) * ((0 : ℤ) : ℝ) := by simp [κ]
  let C : Metric.sphere (0 : ℝ³) 1 := ⟨e₂, mem_sphere_zero_iff_norm.2 (by simp [PiLp.norm_single])⟩
  have hpos_eq : ∀ s : ℝ, darbouxPos κ K s = Real.cos s • e₀ + Real.sin s • e₁ := fun s ↦ by
    simpa [K, κ] using darbouxPos_zero_curvature_eq 1 s
  have hcos_val : Real.cos L = -(1 / 2 : ℝ) := by
    dsimp [L]; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hB_eq : darbouxPos κ K L = (-(1 / 2 : ℝ)) • e₀ + (√3 / 2 : ℝ) • e₁ := by
    rw [hpos_eq L, hcos_val, show Real.sin L = √3 / 2 from (by
      dsimp [L]; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three])]
  have htp_pos : 0 < tripleProduct3 (darbouxPos κ K 0) (darbouxPos κ K L) C.1 := by
    rw [darbouxPos_zero, hB_eq, tripleProduct3_add_mid, tripleProduct3_smul_mid,
      tripleProduct3_smul_mid, tripleProduct3_self_left, mul_zero, zero_add, show C.1 = e₂ from rfl,
      (by simpa [EuclideanSpace.basisFun_apply] using isRightHandedFrame3_basisFun :
        IsRightHandedFrame3 e₀ e₁ e₂).tripleProduct3_eq_one, mul_one]; positivity
  have hli : LinearIndependent ℝ ![darbouxPos κ K 0, darbouxPos κ K L, C.1] := by
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent, ← tripleProduct3_eq_tripleProd]
    exact htp_pos.ne'
  have hA_C : ⟪darbouxPos κ K 0, C.1⟫ = 0 := by
    rw [darbouxPos_zero]; dsimp [C]; simp [EuclideanSpace.inner_single_left]
  have hB_C : ⟪darbouxPos κ K L, C.1⟫ = 0 := by
    rw [hB_eq]; dsimp [C]; simp [inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
  have hAC : angle (darbouxPos κ K 0) C.1 = angle (darbouxPos κ K L) C.1 := by
    rw [(inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hA_C,
      (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hB_C]
  have hcurve_area : ∫ s in (0 : ℝ)..L,
      sphereAreaForm (darbouxPos κ K s) (K • darbouxTan κ K s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun s _ ↦ by
      rw [← (hasDerivAt_darbouxPos hκ K s).deriv]
      exact sphereAreaForm_greatCircle_through_e₀ (v := e₁) (fun r ↦ by
        rw [hpos_eq r]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
          (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (hasDerivAt_darbouxPos hκ K s).differentiableAt), intervalIntegral.integral_zero]
  let A : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K 0,
    mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t⟩
  let B : Metric.sphere (0 : ℝ³) 1 := ⟨darbouxPos κ K L,
    mem_sphere_zero_iff_norm.2 (isRightHandedFrame3_darbouxFrame hκ K L).norm_t⟩
  have hAB : ⟪A.1, B.1⟫ = -(1 / 2 : ℝ) := by
    change ⟪darbouxPos κ K 0, darbouxPos κ K L⟫ = -(1 / 2 : ℝ)
    rw [darbouxPos_zero, hB_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp [EuclideanSpace.inner_single_left]
  have hσ_one : (if 0 ≤ tripleProduct3 C.1 A.1 B.1 then (1 : ℝ) else -1) = 1 := by
    have : 0 ≤ tripleProduct3 C.1 A.1 B.1 := by rw [tripleProduct3_cyclic]; exact htp_pos.le
    simp [this]
  have hx_eq : sphericalAngle B C A = L := by
    rw [sphericalAngle_def, real_inner_comm B.1 C.1, hB_C, real_inner_comm A.1 C.1, hA_C,
      zero_smul, sub_zero, sub_zero, angle_comm]
    refine Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨hL.le, by dsimp [L]; linarith [Real.pi_pos]⟩ ?_
    rw [cos_angle, norm_unit_sphere_fin3 A, norm_unit_sphere_fin3 B, one_mul, div_one, hAB,
      ← hcos_val]
  have hBAC : sphericalAngle B A C = Real.pi / 2 := by
    rw [sphericalAngle_def, ← inner_eq_zero_iff_angle_eq_pi_div_two]
    change ⟪B.1 - ⟪A.1, B.1⟫ • A.1, C.1 - ⟪A.1, C.1⟫ • A.1⟫ = 0
    rw [show ⟪A.1, C.1⟫ = 0 from hA_C, zero_smul, sub_zero, inner_sub_left, real_inner_smul_left,
      show ⟪B.1, C.1⟫ = 0 from hB_C, show ⟪A.1, C.1⟫ = 0 from hA_C]; ring
  have hCBA : sphericalAngle C B A = Real.pi / 2 := by
    rw [sphericalAngle_def, ← inner_eq_zero_iff_angle_eq_pi_div_two]
    change ⟪C.1 - ⟪B.1, C.1⟫ • B.1, A.1 - ⟪B.1, A.1⟫ • B.1⟫ = 0
    rw [show ⟪B.1, C.1⟫ = 0 from hB_C, zero_smul, sub_zero, inner_sub_right, real_inner_smul_right,
      real_inner_comm A.1 C.1, show ⟪A.1, C.1⟫ = 0 from hA_C, real_inner_comm B.1 C.1,
      show ⟪B.1, C.1⟫ = 0 from hB_C]; ring
  have hmain := darbouxFrame_period_eq_axisRot_of_signedArea hκ hL hK hKL hper hκ_int C hli hAC
    (by dsimp only; rw [hcurve_area, zero_add, hσ_one, one_mul, one_mul, sphericalExcess_def, hBAC,
      hCBA, sphericalAngle_comm A C B, hx_eq]; dsimp [L]; ring)
  rcases hmain.2.2 3 (by decide) (by rw [hx_eq]; rfl) with ⟨hpow, hfr, hpos⟩
  refine ⟨hpow, hfr, hpos, fun heq ↦ ?_⟩
  have h1 := congrArg (fun v : ℝ³ ↦ v.ofLp 0) heq; rw [darbouxPos_zero, hB_eq] at h1
  simp at h1; linarith

end ConcreteWitnesses

end PaperLib.InnerProductGeometry
