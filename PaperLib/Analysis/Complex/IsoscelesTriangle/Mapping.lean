/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.IsoscelesTriangle.Geometry
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.SphericalExtension
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.Mapping
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.SideLength
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Schwarz--Christoffel Mapping and Incomplete Beta Base Formula for Isosceles Triangles

This module constructs the explicit Schwarz--Christoffel conformal map `Complex.isoscelesSCMap k`
from the upper half-plane onto `Complex.isoscelesTriangle k` (for `1 / 2 < k`) at prevertices
`-1 < 0 < 1` with turning exponents `![α(k) - 1, -2 * α(k), α(k) - 1]`, transfers it via an
upper-half-plane Möbius inversion and the Cayley transform to the unit-disc map
`Complex.isoscelesDiscMap k` and boundary homeomorphism `Complex.isoscelesDiscHomeomorph`, and
proves the exact regularized incomplete beta formula along the base `[0, 1]`.

## Main declarations

* `Complex.isoscelesPrevertices`, `Complex.isoscelesExponents`, `Complex.isoscelesBasePoint`,
  `Complex.isoscelesSCMap`, `Complex.differentiableOn_isoscelesSCMap`,
  `Complex.bijOn_isoscelesSCMap`, `Complex.isoscelesVertexAtInfinity_mem_segment`:
  normalized Schwarz--Christoffel map from `UpperHalfPlane.upperHalfPlaneSet` onto
  `Complex.isoscelesTriangle k`.
* `Complex.isoscelesDiscMap`, `Complex.differentiableOn_isoscelesDiscMap`,
  `Complex.continuousOn_isoscelesDiscMap`, `Complex.bijOn_isoscelesDiscMap_ball`,
  `Complex.injOn_isoscelesDiscMap_closedBall`, `Complex.bijOn_isoscelesDiscMap_closedBall`,
  `Complex.isoscelesDiscHomeomorph`: unit-disc conformal map and closure homeomorphism sending
  `-1 ↦ 0`, `-I ↦ 1`, `1 ↦ Complex.isoscelesApex k`.
* `Complex.isoscelesDiscMap_boundaryCayley_eq_regularizedIncompleteBeta`,
  `Complex.isoscelesSCBoundary_inv_one_sub_two_mul_eq_regularizedIncompleteBeta`: exact
  regularized incomplete beta parameterization along `[0, 1]`.
-/

@[expose] public section

namespace Complex

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set TauCeti Topology UpperHalfPlane
open scoped ComplexOrder OnePoint

section SchwarzChristoffel

/-- The three Schwarz--Christoffel prevertices `-1 < 0 < 1` for the isosceles triangle. -/
def isoscelesPrevertices : Fin 3 → ℝ := ![-1, 0, 1]

theorem isoscelesPrevertices_def : isoscelesPrevertices = ![-1, 0, 1] := rfl

@[simp, grind =] theorem isoscelesPrevertices_zero : isoscelesPrevertices 0 = -1 := rfl

@[simp, grind =] theorem isoscelesPrevertices_one : isoscelesPrevertices 1 = 0 := rfl

@[simp, grind =] theorem isoscelesPrevertices_two : isoscelesPrevertices 2 = 1 := rfl

/-- The three Schwarz--Christoffel turning exponents `![α - 1, -2 * α, α - 1]` for `T_k`. -/
noncomputable def isoscelesExponents (k : ℝ) : Fin 3 → ℝ :=
  ![isoscelesExponent k - 1, -2 * isoscelesExponent k, isoscelesExponent k - 1]

theorem isoscelesExponents_def (k : ℝ) : isoscelesExponents k =
    ![isoscelesExponent k - 1, -2 * isoscelesExponent k, isoscelesExponent k - 1] := rfl

@[simp, grind =] theorem isoscelesExponents_zero (k : ℝ) :
    isoscelesExponents k 0 = isoscelesExponent k - 1 := rfl

@[simp, grind =] theorem isoscelesExponents_one (k : ℝ) :
    isoscelesExponents k 1 = -2 * isoscelesExponent k := rfl

@[simp, grind =] theorem isoscelesExponents_two (k : ℝ) :
    isoscelesExponents k 2 = isoscelesExponent k - 1 := rfl

/-- The base point `i` in the upper half-plane used for the Schwarz--Christoffel primitive. -/
noncomputable def isoscelesBasePoint : UpperHalfPlane := ⟨Complex.I, by norm_num⟩

private noncomputable abbrev scV (k : ℝ) :=
  schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint

private noncomputable abbrev scVInf (k : ℝ) :=
  schwarzChristoffelVertexAtInfinity isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint

/-- The affine-normalized Schwarz--Christoffel primitive mapping `ℍ` onto `isoscelesTriangle k`. -/
noncomputable def isoscelesSCMap (k : ℝ) (z : ℂ) : ℂ :=
  (schwarzChristoffelPrimitive isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint z -
    schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2) /
    (schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 0 -
      schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2)

/-- Definitional formula for `Complex.isoscelesSCMap`. -/
theorem isoscelesSCMap_def (k : ℝ) (z : ℂ) :
    isoscelesSCMap k z = (schwarzChristoffelPrimitive isoscelesPrevertices
        (isoscelesExponents k) isoscelesBasePoint z -
      schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2) /
      (schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 0 -
        schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k)
          isoscelesBasePoint 2) := rfl

private lemma strictMono_isoscelesPrevertices : StrictMono isoscelesPrevertices := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_; fin_cases i <;> simp

private lemma isoscelesExponents_mem_Ioo {k : ℝ} (hk : 1 / 2 < k) (i : Fin 3) :
    isoscelesExponents k i ∈ Set.Ioo (-1 : ℝ) 0 := by
  obtain ⟨h0, h1⟩ := isoscelesExponent_mem_Ioo hk
  fin_cases i
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩

private lemma isoscelesExponent_sum_gt_neg_one {k : ℝ} (hk : 1 / 2 < k) (x : ℝ) :
    -1 < ∑ i with isoscelesPrevertices i = x, isoscelesExponents k i := by
  have he := isoscelesExponents_mem_Ioo hk
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp only [isoscelesPrevertices_zero, isoscelesPrevertices_one, isoscelesPrevertices_two]
  rcases eq_or_ne x (-1) with rfl | hm1
  · have h := (he 0).1; simp only [isoscelesExponents_zero] at h
    simpa [show ¬((0 : ℝ) = -1) by norm_num, show ¬((1 : ℝ) = -1) by norm_num] using h
  rcases eq_or_ne x 0 with rfl | h0
  · have h := (he 1).1; simp only [isoscelesExponents_one] at h
    simpa [Ne.symm hm1, show ¬((1 : ℝ) = 0) by norm_num] using h
  rcases eq_or_ne x 1 with rfl | h1
  · have h := (he 2).1; simp only [isoscelesExponents_two] at h
    simpa [Ne.symm hm1, Ne.symm h0] using h
  · simp [Ne.symm hm1, Ne.symm h0, Ne.symm h1]

private lemma sum_isoscelesExponents (k : ℝ) : ∑ i : Fin 3, isoscelesExponents k i = -2 := by
  rw [Fin.sum_univ_three]
  simp only [isoscelesExponents_zero, isoscelesExponents_one, isoscelesExponents_two]; ring

private lemma isoscelesDensity_neg (k x : ℝ) :
    schwarzChristoffelDensity isoscelesPrevertices (isoscelesExponents k) (-x) =
      schwarzChristoffelDensity isoscelesPrevertices (isoscelesExponents k) x := by
  rw [← schwarzChristoffelDensity_neg]
  simp only [schwarzChristoffelDensity_def, Fin.prod_univ_three, isoscelesPrevertices_zero,
    isoscelesPrevertices_one, isoscelesPrevertices_two, isoscelesExponents_zero,
    isoscelesExponents_one, isoscelesExponents_two]
  rw [show x - -(-1 : ℝ) = x - 1 by ring, show x - -(1 : ℝ) = x - -1 by ring,
    show x - -(0 : ℝ) = x - 0 by ring]; ring

private lemma isoscelesSideIntegral_eq (k : ℝ) :
    schwarzChristoffelSideIntegral isoscelesPrevertices (isoscelesExponents k) 0 =
      schwarzChristoffelSideIntegral isoscelesPrevertices (isoscelesExponents k) 1 := by
  rw [schwarzChristoffelSideIntegral_def, schwarzChristoffelSideIntegral_def]
  change ∫ x in (-1 : ℝ)..0, _ = ∫ x in (0 : ℝ)..1, _
  simpa only [neg_zero, isoscelesDensity_neg] using (intervalIntegral.integral_comp_neg
    (schwarzChristoffelDensity isoscelesPrevertices (isoscelesExponents k))
    (a := (0 : ℝ)) (b := 1)).symm

private lemma isoscelesVertex_sub_eq {k : ℝ} (hk : 1 / 2 < k) :
    0 < schwarzChristoffelSideIntegral isoscelesPrevertices (isoscelesExponents k) 1 ∧
      scV k 0 - scV k 2 = ((2 * schwarzChristoffelSideIntegral isoscelesPrevertices
        (isoscelesExponents k) 1 * Real.cos (isoscelesExponent k * Real.pi) : ℝ) : ℂ) ∧
      scV k 1 - scV k 2 = ((schwarzChristoffelSideIntegral isoscelesPrevertices
        (isoscelesExponents k) 1 * Real.cos (isoscelesExponent k * Real.pi) : ℝ) : ℂ) +
        ((schwarzChristoffelSideIntegral isoscelesPrevertices (isoscelesExponents k) 1 *
          Real.sin (isoscelesExponent k * Real.pi) : ℝ) : ℂ) * Complex.I := by
  have he := isoscelesExponents_mem_Ioo hk
  have hL := schwarzChristoffelSideIntegral_pos isoscelesPrevertices (isoscelesExponents k)
    strictMono_isoscelesPrevertices 1 (he 1).1 (he 2).1
  have hv0 := schwarzChristoffelVertex_succ_sub_eq_sideIntegral_mul isoscelesPrevertices
    (isoscelesExponents k) isoscelesBasePoint strictMono_isoscelesPrevertices 0 (he 0).1 (he 1).1
  have hv1 := schwarzChristoffelVertex_succ_sub_eq_sideIntegral_mul isoscelesPrevertices
    (isoscelesExponents k) isoscelesBasePoint strictMono_isoscelesPrevertices 1 (he 1).1 (he 2).1
  have ha0 : schwarzChristoffelEdgeAngle isoscelesPrevertices (isoscelesExponents k) (-1) =
      -(isoscelesExponent k * Real.pi + Real.pi) := by
    rw [schwarzChristoffelEdgeAngle_eq_sum_filter, Finset.sum_filter, Fin.sum_univ_three]
    simp [show (-1 : ℝ) < 0 by norm_num, show (-1 : ℝ) < 1 by norm_num]; ring
  have ha1 : schwarzChristoffelEdgeAngle isoscelesPrevertices (isoscelesExponents k) 0 =
      isoscelesExponent k * Real.pi - Real.pi := by
    rw [schwarzChristoffelEdgeAngle_eq_sum_filter, Finset.sum_filter, Fin.sum_univ_three]
    simp [show ¬((0 : ℝ) < -1) by norm_num, show (0 : ℝ) < 1 by norm_num]; ring
  have he0 : Complex.exp ((schwarzChristoffelEdgeAngle isoscelesPrevertices
      (isoscelesExponents k) (-1) : ℂ) * Complex.I) =
      ((-Real.cos (isoscelesExponent k * Real.pi) : ℝ) : ℂ) +
        ((Real.sin (isoscelesExponent k * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [ha0]
    exact Complex.ext
      (by simp only [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_add_pi,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero])
      (by simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_add_pi, neg_neg,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add])
  have he1 : Complex.exp ((schwarzChristoffelEdgeAngle isoscelesPrevertices
      (isoscelesExponents k) 0 : ℂ) * Complex.I) =
      ((-Real.cos (isoscelesExponent k * Real.pi) : ℝ) : ℂ) -
        ((Real.sin (isoscelesExponent k * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [ha1]
    exact Complex.ext
      (by simp only [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi,
        Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero])
      (by simp only [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi,
        Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_sub])
  rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
    isoscelesPrevertices_zero, isoscelesSideIntegral_eq k] at hv0
  rw [show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
    isoscelesPrevertices_one] at hv1
  have hv0' : scV k 1 - scV k 0 = (schwarzChristoffelSideIntegral isoscelesPrevertices
      (isoscelesExponents k) 1 : ℂ) *
      (((-Real.cos (isoscelesExponent k * Real.pi) : ℝ) : ℂ) +
        ((Real.sin (isoscelesExponent k * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    rw [← he0]; exact hv0
  have hv1' : scV k 2 - scV k 1 = (schwarzChristoffelSideIntegral isoscelesPrevertices
      (isoscelesExponents k) 1 : ℂ) *
      (((-Real.cos (isoscelesExponent k * Real.pi) : ℝ) : ℂ) -
        ((Real.sin (isoscelesExponent k * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    rw [← he1]; exact hv1
  refine ⟨hL, ?_, ?_⟩
  · rw [show scV k 0 - scV k 2 = -((scV k 1 - scV k 0) + (scV k 2 - scV k 1)) by ring, hv0', hv1']
    push_cast; ring
  · rw [← neg_sub (scV k 2), hv1']; push_cast; ring

private lemma isoscelesVertex_zero_sub_two_pos {k : ℝ} (hk : 1 / 2 < k) :
    0 < (scV k 0 - scV k 2).re ∧ (scV k 0 - scV k 2).im = 0 ∧ scV k 0 - scV k 2 ≠ 0 := by
  obtain ⟨hL, h02, -⟩ := isoscelesVertex_sub_eq hk
  have hcpos : 0 < 2 * schwarzChristoffelSideIntegral isoscelesPrevertices
      (isoscelesExponents k) 1 * Real.cos (isoscelesExponent k * Real.pi) := by
    rw [cos_isoscelesExponent_mul_pi hk]; positivity
  rw [h02, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hcpos, rfl, Complex.ofReal_ne_zero.mpr hcpos.ne'⟩

private lemma isoscelesVertex_one_norm_eq_apex {k : ℝ} (hk : 1 / 2 < k) :
    (scV k 1 - scV k 2) / (scV k 0 - scV k 2) = isoscelesApex k := by
  obtain ⟨hL, h02, h12⟩ := isoscelesVertex_sub_eq hk
  have hcos : 0 < Real.cos (isoscelesExponent k * Real.pi) := by
    rw [cos_isoscelesExponent_mul_pi hk]; positivity
  rw [h02, h12]; apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, isoscelesApex_re]
    ring_nf; field_simp [hL.ne', hcos.ne']
  · rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, isoscelesApex_im,
      ← tan_isoscelesExponent_mul_pi_div_two hk, Real.tan_eq_sin_div_cos]
    ring_nf; field_simp [hL.ne', hcos.ne']

private noncomputable def isoscelesAff {k : ℝ} (hk : 1 / 2 < k) : ℂ →ᵃ[ℝ] ℂ :=
  { toFun := fun u => (u - scV k 2) / (scV k 0 - scV k 2)
    linear := (scV k 0 - scV k 2).re⁻¹ • LinearMap.id
    map_vadd' := fun p u => by
      obtain ⟨hre, him, _⟩ := isoscelesVertex_zero_sub_two_pos hk
      set c : ℝ := (scV k 0 - scV k 2).re
      have h02 : scV k 0 - scV k 2 = (c : ℂ) := Complex.ext rfl him
      have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre.ne'
      simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, Complex.real_smul]
      rw [h02, Complex.ofReal_inv]
      field_simp [hc]; ring }

/-- The normalized vertex at infinity lies on the base `segment ℝ 0 1`. -/
theorem isoscelesVertexAtInfinity_mem_segment {k : ℝ} (hk : 1 / 2 < k) :
    (schwarzChristoffelVertexAtInfinity isoscelesPrevertices (isoscelesExponents k)
        isoscelesBasePoint -
      schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2) /
      (schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 0 -
        schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k)
          isoscelesBasePoint 2) ∈ segment ℝ (0 : ℂ) 1 := by
  have hlt := schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero isoscelesPrevertices
    (isoscelesExponents k) isoscelesBasePoint strictMono_isoscelesPrevertices
    (fun i => (isoscelesExponents_mem_Ioo hk i).1) (sum_isoscelesExponents k)
  obtain ⟨_, _, hne⟩ := isoscelesVertex_zero_sub_two_pos hk
  have hv_mem : scVInf k ∈ segment ℝ (scV k 2) (scV k 0) := by
    rw [segment_eq_image_lineMap]; change scV k 2 < scVInf k ∧ scVInf k < scV k 0 at hlt
    have h1 := (Complex.lt_def.mp hlt.1).1; have h2 := (Complex.lt_def.mp hlt.2).1
    have him1 := (Complex.lt_def.mp hlt.1).2; have him2 := (Complex.lt_def.mp hlt.2).2
    refine ⟨(scVInf k - scV k 2).re / (scV k 0 - scV k 2).re,
      ⟨div_nonneg (by simp [Complex.sub_re]; linarith) (by simp [Complex.sub_re]; linarith),
       (div_le_one (by simp [Complex.sub_re]; linarith)).mpr
         (by simp [Complex.sub_re]; linarith)⟩, Complex.ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply_module', Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      field_simp [show (scV k 0).re - (scV k 2).re ≠ 0 by linarith]; ring
    · simp only [AffineMap.lineMap_apply_module', Complex.add_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
      rw [← him2, ← him1, sub_self, mul_zero, zero_add]
  have him_seg : ⇑(isoscelesAff hk) '' segment ℝ (scV k 2) (scV k 0) = segment ℝ 0 1 := by
    rw [image_segment]; congr 1
    · change (scV k 2 - scV k 2) / (scV k 0 - scV k 2) = 0; rw [sub_self, zero_div]
    · change (scV k 0 - scV k 2) / (scV k 0 - scV k 2) = 1; exact div_self hne
  rw [← him_seg]; exact ⟨scVInf k, hv_mem, rfl⟩

/-- `Complex.isoscelesSCMap k` is holomorphic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_isoscelesSCMap (k : ℝ) :
    DifferentiableOn ℂ (isoscelesSCMap k) upperHalfPlaneSet := fun z hz =>
  ((differentiableOn_schwarzChristoffelPrimitive isoscelesPrevertices (isoscelesExponents k)
    isoscelesBasePoint z hz).sub (differentiableWithinAt_const _)).div_const _

/-- For `1 / 2 < k`, `Complex.isoscelesSCMap k` maps `UpperHalfPlane.upperHalfPlaneSet`
bijectively onto `Complex.isoscelesTriangle k`. -/
theorem bijOn_isoscelesSCMap {k : ℝ} (hk : 1 / 2 < k) :
    BijOn (isoscelesSCMap k) upperHalfPlaneSet (isoscelesTriangle k) := by
  have hprim := bijOn_schwarzChristoffelPrimitive_interior_closedConvexHull isoscelesPrevertices
    (isoscelesExponents k) isoscelesBasePoint strictMono_isoscelesPrevertices
    (isoscelesExponents_mem_Ioo hk) (sum_isoscelesExponents k)
  obtain ⟨_, _, hne⟩ := isoscelesVertex_zero_sub_two_pos hk
  have haff_inj : Function.Injective (isoscelesAff hk) := fun u₁ u₂ h =>
    sub_left_inj.mp ((div_left_inj₀ hne).mp h)
  let invFun : ℂ → ℂ := fun t => (scV k 0 - scV k 2) * t + scV k 2
  let hhomeo : ℂ ≃ₜ ℂ :=
    { toFun := isoscelesAff hk, invFun := invFun,
      left_inv := fun u => by
        dsimp [invFun, isoscelesAff]; rw [mul_div_cancel₀ _ hne, sub_add_cancel],
      right_inv := fun t => by
        dsimp [invFun, isoscelesAff]; rw [add_sub_cancel_right, mul_div_cancel_left₀ t hne],
      continuous_toFun := (continuous_id.sub continuous_const).div_const _,
      continuous_invFun := by fun_prop }
  have hboundary_hull : closedConvexHull ℝ ((schwarzChristoffelPolygon isoscelesPrevertices
      (isoscelesExponents k) isoscelesBasePoint).boundary ℝ) =
        convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ) := by
    have hv_seg : scVInf k ∈ segment ℝ (scV k 2) (scV k 0) := by
      have hv_norm := isoscelesVertexAtInfinity_mem_segment hk
      change isoscelesAff hk (scVInf k) ∈ segment ℝ (0 : ℂ) 1 at hv_norm
      have him_inv : invFun '' segment ℝ (0 : ℂ) 1 = segment ℝ (scV k 2) (scV k 0) := by
        ext z; simp only [mem_image, segment_eq_image_lineMap, AffineMap.lineMap_apply_module',
          Complex.real_smul, invFun]
        exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by simp; ring⟩,
          by rintro ⟨t, ht, rfl⟩; exact ⟨(t : ℂ), ⟨t, ht, by simp⟩, by simp; ring⟩⟩
      rw [← him_inv]; exact ⟨_, hv_norm, hhomeo.left_inv (scVInf k)⟩
    have hconv := convex_convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ)
    have hm0 : scV k 0 ∈ convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hm1 : scV k 1 ∈ convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hm2 : scV k 2 ∈ convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hmv := hconv.segment_subset hm2 hm0 hv_seg
    have hsub1 : (schwarzChristoffelPolygon isoscelesPrevertices (isoscelesExponents k)
        isoscelesBasePoint).boundary ℝ ⊆ convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ) := by
      rw [schwarzChristoffelPolygon_boundary]
      refine union_subset (union_subset (iUnion_subset fun i => ?_) ?_) ?_
      · fin_cases i
        · exact hconv.segment_subset hm0 hm1
        · exact hconv.segment_subset hm1 hm2
      · exact hconv.segment_subset hm2 hmv
      · exact hconv.segment_subset hmv hm0
    have hsub2 : ({scV k 0, scV k 1, scV k 2} : Set ℂ) ⊆ (schwarzChristoffelPolygon
        isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint).boundary ℝ := by
      rw [schwarzChristoffelPolygon_boundary]
      simp only [insert_subset_iff, singleton_subset_iff, mem_union, mem_iUnion]
      exact ⟨Or.inl (Or.inl ⟨0, left_mem_segment _ _ _⟩),
        Or.inl (Or.inl ⟨1, left_mem_segment _ _ _⟩), Or.inl (Or.inr (left_mem_segment _ _ _))⟩
    exact (closedConvexHull_min hsub1 hconv
      ((Set.toFinite ({scV k 0, scV k 1, scV k 2} : Set ℂ)).isClosed_convexHull ℝ)).antisymm
      ((convexHull_mono hsub2).trans convexHull_subset_closedConvexHull)
  have h1norm := isoscelesVertex_one_norm_eq_apex hk
  have him_hull : ⇑(isoscelesAff hk) '' convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ) =
      convexHull ℝ ({0, 1, isoscelesApex k} : Set ℂ) := by
    rw [AffineMap.image_convexHull]; congr 1; ext t
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl (by
          change (scV k 0 - scV k 2) / (scV k 0 - scV k 2) = 1; exact div_self hne))
      · exact Or.inr (Or.inr (by
          change (scV k 1 - scV k 2) / (scV k 0 - scV k 2) = _; exact h1norm))
      · exact Or.inl (by
          change (scV k 2 - scV k 2) / (scV k 0 - scV k 2) = 0; rw [sub_self, zero_div])
    · rintro (rfl | rfl | rfl)
      · exact ⟨scV k 2, Or.inr (Or.inr rfl),
          by change (scV k 2 - scV k 2) / (scV k 0 - scV k 2) = 0; rw [sub_self, zero_div]⟩
      · exact ⟨scV k 0, Or.inl rfl,
          by change (scV k 0 - scV k 2) / (scV k 0 - scV k 2) = 1; exact div_self hne⟩
      · exact ⟨scV k 1, Or.inr (Or.inl rfl),
          by change (scV k 1 - scV k 2) / (scV k 0 - scV k 2) = _; exact h1norm⟩
  have him_int : ⇑(isoscelesAff hk) '' interior (closedConvexHull ℝ
      ((schwarzChristoffelPolygon isoscelesPrevertices (isoscelesExponents k)
        isoscelesBasePoint).boundary ℝ)) = isoscelesTriangle k := by
    rw [hboundary_hull]
    have hhi := hhomeo.image_interior (convexHull ℝ ({scV k 0, scV k 1, scV k 2} : Set ℂ))
    change ⇑(isoscelesAff hk) '' interior _ = interior (⇑(isoscelesAff hk) '' _) at hhi
    rw [hhi, him_hull, ← closure_isoscelesTriangle_eq_convexHull hk,
      interior_closure_isoscelesTriangle hk]
  exact (him_int ▸ haff_inj.injOn.bijOn_image).comp hprim

private lemma discToUpperHalfPlanePole_eq_cayley :
    ((1 - 2 * Complex.I) / (1 + 2 * Complex.I) : ℂ) =
      (((1 / 2 : ℝ) : ℂ) - Complex.I) / (((1 / 2 : ℝ) : ℂ) + Complex.I) := by
  have h1 : (1 + 2 * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h; norm_num at this
  have h2 : (((1 / 2 : ℝ) : ℂ) + Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.im h; norm_num at this
  rw [div_eq_div_iff h1 h2]; push_cast; ring

private lemma norm_discToUpperHalfPlanePole :
    ‖((1 - 2 * Complex.I) / (1 + 2 * Complex.I) : ℂ)‖ = 1 := by
  rw [discToUpperHalfPlanePole_eq_cayley, norm_div]
  exact norm_sub_I_div_norm_add_I_ofReal (1 / 2)

private lemma discHalfPlaneMobius_den_ne_zero {ζ : ℂ}
    (hζ : ζ ≠ (1 - 2 * Complex.I) / (1 + 2 * Complex.I)) :
    (1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ ≠ 0 := by
  intro h; apply hζ
  have h12 : (1 + 2 * Complex.I : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; norm_num at this
  rw [eq_div_iff h12]; linear_combination -h

private lemma discHalfPlaneMobius_im {ζ : ℂ} :
    ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)).im =
      2 * (1 - ‖ζ‖ ^ 2) / ‖(1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ‖ ^ 2 := by
  rw [Complex.div_im, div_sub_div_same, Complex.normSq_eq_norm_sq]; congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.sq_norm]; ring

private lemma discHalfPlaneMobius_mem_upperHalfPlaneSet {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) ∈ upperHalfPlaneSet := by
  have hne : ζ ≠ (1 - 2 * Complex.I) / (1 + 2 * Complex.I) := by
    rintro rfl; rw [mem_ball_zero_iff, norm_discToUpperHalfPlanePole] at hζ; norm_num at hζ
  have hsq : ‖ζ‖ ^ 2 < 1 := by have := mem_ball_zero_iff.mp hζ; nlinarith [norm_nonneg ζ]
  rw [upperHalfPlaneSet, mem_ofPred_eq, discHalfPlaneMobius_im]
  exact div_pos (by linarith)
    (sq_pos_of_pos (norm_pos_iff.mpr (discHalfPlaneMobius_den_ne_zero hne)))

private lemma discHalfPlaneMobius_im_nonneg {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    0 ≤ ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)).im := by
  have hsq : ‖ζ‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.mp hζ; nlinarith [norm_nonneg ζ]
  rw [discHalfPlaneMobius_im]; exact div_nonneg (by linarith) (sq_nonneg _)

private lemma discHalfPlaneMobius_boundaryCayley (s : ℝ) (hs : s ≠ 1 / 2) :
    (1 - (((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I))) /
        ((1 - 2 * Complex.I) -
          (1 + 2 * Complex.I) * (((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I))) =
      (((1 - 2 * s)⁻¹ : ℝ) : ℂ) := by
  have hsI : (s : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have h12 : (1 : ℝ) - 2 * s ≠ 0 := fun h => hs (by linarith)
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hnum : 1 - ((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I) =
      (2 * Complex.I) / ((s : ℂ) + Complex.I) := by field_simp; ring
  have hden : (1 - 2 * Complex.I) -
      (1 + 2 * Complex.I) * (((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I)) =
      (2 * Complex.I * ((1 - 2 * s : ℝ) : ℂ)) / ((s : ℂ) + Complex.I) := by
    field_simp; push_cast; ring
  rw [hnum, hden]; push_cast; field_simp [h2I, hsI, Complex.ofReal_ne_zero.mpr h12]

private lemma discHalfPlaneMobius_partial_fraction {ζ : ℂ}
    (hζ : ζ ≠ (1 - 2 * Complex.I) / (1 + 2 * Complex.I)) :
    (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) =
      (1 + 2 * Complex.I)⁻¹ + (4 * Complex.I / (1 + 2 * Complex.I) ^ 2) *
        (((1 - 2 * Complex.I) / (1 + 2 * Complex.I)) - ζ)⁻¹ := by
  have h12 : (1 + 2 * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h; norm_num at this
  have hden := discHalfPlaneMobius_den_ne_zero hζ
  have h1 : (1 - 2 * Complex.I) / (1 + 2 * Complex.I) - ζ =
      ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) / (1 + 2 * Complex.I) := by
    rw [div_sub' h12]
  have hsum : (1 + 2 * Complex.I) * (1 - ζ) =
      ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) + 4 * Complex.I := by ring
  calc (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)
      = ((1 + 2 * Complex.I) * (1 - ζ)) /
          ((1 + 2 * Complex.I) * ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)) :=
        (mul_div_mul_left _ _ h12).symm
    _ = (1 + 2 * Complex.I)⁻¹ + (4 * Complex.I / (1 + 2 * Complex.I) ^ 2) *
          (((1 - 2 * Complex.I) / (1 + 2 * Complex.I)) - ζ)⁻¹ := by
        rw [hsum, add_div, div_mul_cancel_right₀ hden, h1, inv_div, div_mul_div_comm, sq]
        congr 1; rw [div_eq_div_iff (mul_ne_zero h12 hden)
          (mul_ne_zero (mul_ne_zero h12 h12) hden)]; ring

private lemma continuous_discToSphereUpperHalfPlane :
    Continuous (fun ζ : ℂ =>
      if ζ = (1 - 2 * Complex.I) / (1 + 2 * Complex.I) then (∞ : OnePoint ℂ)
      else (((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) : ℂ) : OnePoint ℂ)) := by
  let ζ₀ : ℂ := (1 - 2 * Complex.I) / (1 + 2 * Complex.I)
  let mob : ℂ → ℂ := fun ζ => (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)
  let φ : ℂ → OnePoint ℂ := fun ζ => if ζ = ζ₀ then ∞ else (mob ζ : OnePoint ℂ)
  change Continuous φ
  refine continuous_iff_continuousAt.mpr fun ζ => ?_
  by_cases hζ : ζ = ζ₀
  · subst ζ
    rw [ContinuousAt, show φ ζ₀ = ∞ from ite_eq_left rfl, ← nhdsNE_sup_pure ζ₀, tendsto_sup]
    refine ⟨?_, by rw [tendsto_pure_left]; intro s hs; simpa [φ] using mem_of_mem_nhds hs⟩
    have h12 : (1 + 2 * Complex.I : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h; norm_num at this
    have hc : (4 * Complex.I / (1 + 2 * Complex.I) ^ 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 h12)
    have hsub : Tendsto (fun η : ℂ => ζ₀ - η) (𝓝[≠] ζ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds.sub
        (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun η : ℂ => ζ₀ - η) (𝓝[≠] ζ₀) (𝓝 (ζ₀ - ζ₀))),
        eventually_nhdsWithin_of_forall fun η hη => sub_ne_zero.mpr (Ne.symm hη)⟩
    have hmob_cob : Tendsto mob (𝓝[≠] ζ₀) (cobounded ℂ) :=
      ((tendsto_const_add_cobounded (1 + 2 * Complex.I)⁻¹).comp
        ((tendsto_mul_left_cobounded hc).comp (tendsto_inv₀_nhdsNE_zero.comp hsub))).congr'
        (eventually_nhdsWithin_of_forall fun η hη =>
          (discHalfPlaneMobius_partial_fraction hη).symm)
    exact (tendsto_coe_infty_of_tendsto_cobounded hmob_cob).congr'
      (eventually_nhdsWithin_of_forall fun η hη => by
        rw [mem_compl_singleton_iff] at hη; simp [φ, hη])
  · have hcont_mob : ContinuousAt mob ζ :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (discHalfPlaneMobius_den_ne_zero hζ)
    exact (OnePoint.continuous_coe.continuousAt.comp hcont_mob).congr
      (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hζ) fun η hη => by
        rw [mem_compl_singleton_iff] at hη; simp [φ, hη])

/-- The canonical conformal map from `Metric.ball 0 1` onto `Complex.isoscelesTriangle k`
extended continuously to `Metric.closedBall 0 1`. -/
noncomputable def isoscelesDiscMap (k : ℝ) (ζ : ℂ) : ℂ :=
  ((schwarzChristoffelSphereExtension isoscelesPrevertices (isoscelesExponents k)
      isoscelesBasePoint
      (if ζ = (1 - 2 * Complex.I) / (1 + 2 * Complex.I) then ∞
       else (((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) : ℂ) :
         OnePoint ℂ))).elim 0 id -
    schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2) /
    (schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 0 -
      schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2)

/-- Definitional formula for `Complex.isoscelesDiscMap`. -/
theorem isoscelesDiscMap_def (k : ℝ) (ζ : ℂ) :
    isoscelesDiscMap k ζ = ((schwarzChristoffelSphereExtension isoscelesPrevertices
        (isoscelesExponents k) isoscelesBasePoint
        (if ζ = (1 - 2 * Complex.I) / (1 + 2 * Complex.I) then ∞
         else (((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) : ℂ) :
           OnePoint ℂ))).elim 0 id -
      schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2) /
      (schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 0 -
        schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k)
          isoscelesBasePoint 2) := rfl

private lemma isoscelesDiscMap_eq_scMap_of_mem_ball (k : ℝ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    isoscelesDiscMap k ζ =
      isoscelesSCMap k ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)) := by
  have hne : ζ ≠ (1 - 2 * Complex.I) / (1 + 2 * Complex.I) := by
    rintro rfl; rw [mem_ball_zero_iff, norm_discToUpperHalfPlanePole] at hζ; norm_num at hζ
  rw [isoscelesDiscMap_def, ite_eq_right hne, schwarzChristoffelSphereExtension_coe_of_im_pos _ _ _
    (discHalfPlaneMobius_mem_upperHalfPlaneSet hζ), OnePoint.elim_some, id_eq, isoscelesSCMap_def]

private lemma isoscelesDiscMap_eq_boundary_of_im_eq_zero {k : ℝ} (hk : 1 / 2 < k) {ζ : ℂ}
    (hne : ζ ≠ (1 - 2 * Complex.I) / (1 + 2 * Complex.I))
    (him : ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)).im = 0) :
    isoscelesDiscMap k ζ =
      (schwarzChristoffelBoundary isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint
        ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)).re - scV k 2) /
        (scV k 0 - scV k 2) := by
  have hu_real : ((((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)).re : ℝ) : ℂ) =
      (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) := Complex.ext rfl him.symm
  rw [isoscelesDiscMap_def, ite_eq_right hne, ← hu_real,
    schwarzChristoffelSphereExtension_coe_of_exponent_sum_gt_neg_one _ _ _ _
      (isoscelesExponent_sum_gt_neg_one hk _), OnePoint.elim_some, id_eq, Complex.ofReal_re]

private lemma isoscelesDiscMap_at_pole (k : ℝ) :
    isoscelesDiscMap k ((1 - 2 * Complex.I) / (1 + 2 * Complex.I)) =
      (scVInf k - scV k 2) / (scV k 0 - scV k 2) := by
  rw [isoscelesDiscMap_def, ite_eq_left rfl, schwarzChristoffelSphereExtension_infty,
    ite_eq_left (by rw [sum_isoscelesExponents]; norm_num), OnePoint.elim_some, id_eq]

/-- `Complex.isoscelesDiscMap k` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_isoscelesDiscMap (k : ℝ) :
    DifferentiableOn ℂ (isoscelesDiscMap k) (ball 0 1) := by
  have hdiff_mob : DifferentiableOn ℂ
      (fun ζ : ℂ => (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)) (ball 0 1) :=
    (differentiableOn_const 1 |>.sub differentiableOn_id).div
      (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul differentiableOn_id))
      fun ζ hζ => discHalfPlaneMobius_den_ne_zero fun h => by
        rw [h, mem_ball_zero_iff, norm_discToUpperHalfPlanePole] at hζ; norm_num at hζ
  exact ((differentiableOn_isoscelesSCMap k).comp hdiff_mob fun _ hζ =>
    discHalfPlaneMobius_mem_upperHalfPlaneSet hζ).congr
    fun ζ hζ => isoscelesDiscMap_eq_scMap_of_mem_ball k hζ

/-- For `1 / 2 < k`, `Complex.isoscelesDiscMap k` is continuous on `Metric.closedBall 0 1`. -/
theorem continuousOn_isoscelesDiscMap {k : ℝ} (hk : 1 / 2 < k) :
    ContinuousOn (isoscelesDiscMap k) (closedBall 0 1) := by
  let a := isoscelesPrevertices; let e := isoscelesExponents k; let z₀ := isoscelesBasePoint
  let φ : ℂ → OnePoint ℂ := fun ζ =>
    if ζ = (1 - 2 * Complex.I) / (1 + 2 * Complex.I) then ∞
    else (((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) : ℂ) : OnePoint ℂ)
  have hφ : Continuous φ := continuous_discToSphereUpperHalfPlane
  have hGφ : ContinuousOn (schwarzChristoffelSphereExtension a e z₀ ∘ φ) (closedBall 0 1) :=
    (continuousOn_schwarzChristoffelSphereExtension a e z₀ fun j =>
      (isoscelesExponent_sum_gt_neg_one hk (a j)).le).comp hφ.continuousOn fun ζ hζ => by
        rw [closure_coe_image_upperHalfPlaneSet]
        by_cases hne : ζ = (1 - 2 * Complex.I) / (1 + 2 * Complex.I)
        · simp [φ, hne]
        · simp only [φ, hne, ↓reduceIte, mem_insert_iff, mem_image, OnePoint.coe_ne_infty, false_or]
          exact ⟨_, discHalfPlaneMobius_im_nonneg hζ, rfl⟩
  have hfinite_val : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∃ y : ℂ,
      schwarzChristoffelSphereExtension a e z₀ (φ ζ) = (y : OnePoint ℂ) := by
    intro ζ hζ
    by_cases hne : ζ = (1 - 2 * Complex.I) / (1 + 2 * Complex.I)
    · exact ⟨scVInf k, by simp [φ, hne, schwarzChristoffelSphereExtension_infty,
        sum_isoscelesExponents, e, scVInf, a, z₀]⟩
    · have him := discHalfPlaneMobius_im_nonneg hζ
      rcases him.eq_or_lt with heq | hpos
      · let u := (1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)
        have hreal : (u.re : ℂ) = u := Complex.ext rfl heq
        refine ⟨schwarzChristoffelBoundary a e z₀ u.re, ?_⟩
        simp only [φ, hne, ↓reduceIte]
        rw [show ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)) = (u.re : ℂ) from
          hreal.symm, schwarzChristoffelSphereExtension_coe_of_exponent_sum_gt_neg_one _ _ _ _
            (isoscelesExponent_sum_gt_neg_one hk u.re)]
      · refine ⟨schwarzChristoffelPrimitive a e z₀
            ((1 - ζ) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ)), ?_⟩
        simp only [φ, hne, ↓reduceIte]
        rw [schwarzChristoffelSphereExtension_coe_of_im_pos _ _ _ hpos]
  have hbase : ContinuousOn (fun ζ => (schwarzChristoffelSphereExtension a e z₀ (φ ζ)).elim 0 id)
      (closedBall 0 1) := fun ζ hζ => by
    obtain ⟨y, hy⟩ := hfinite_val ζ hζ
    have helim : ContinuousAt (fun x : OnePoint ℂ => x.elim (0 : ℂ) id) (y : OnePoint ℂ) := by
      rw [ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]; exact tendsto_id
    rw [← hy] at helim; exact helim.tendsto.comp (hGφ ζ hζ)
  exact (hbase.sub continuousOn_const).div_const _

/-- For `1 / 2 < k`, `Complex.isoscelesDiscMap k` maps `Metric.ball 0 1` bijectively onto
`Complex.isoscelesTriangle k`. -/
theorem bijOn_isoscelesDiscMap_ball {k : ℝ} (hk : 1 / 2 < k) :
    BijOn (isoscelesDiscMap k) (ball 0 1) (isoscelesTriangle k) := by
  have hinv_bij : BijOn (fun z : ℂ => (1 - 2 * z)⁻¹) upperHalfPlaneSet upperHalfPlaneSet := by
    refine ⟨fun z (hz : 0 < z.im) => ?_,
      fun z₁ _ z₂ _ h => by have h1 := inv_injective h; linear_combination -h1 / 2,
      fun w (hw : 0 < w.im) => ?_⟩
    · have h12 : (1 - 2 * z).im < 0 := by simpa using hz
      have hne : 1 - 2 * z ≠ 0 := fun h => by rw [h, Complex.zero_im] at h12; exact h12.false
      rw [upperHalfPlaneSet, mem_ofPred_eq, Complex.inv_im]
      exact div_pos (neg_pos.mpr h12) (Complex.normSq_pos.mpr hne)
    · have hne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact hw.false
      refine ⟨(1 - w⁻¹) / 2, ?_, by field_simp; ring⟩
      rw [upperHalfPlaneSet, mem_ofPred_eq]
      simpa [sub_eq_add_neg] using half_pos (im_neg_inv_pos.mpr hw)
  refine ((bijOn_isoscelesSCMap hk).comp
    (hinv_bij.comp bijOn_I_mul_one_add_div_one_sub_ball)).congr fun ζ hζ => ?_
  have hζ1 : ζ ≠ 1 := by rintro rfl; simp at hζ
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  simp only [Function.comp_apply]
  rw [isoscelesDiscMap_eq_scMap_of_mem_ball k hζ, show (1 - ζ) / ((1 - 2 * Complex.I) -
    (1 + 2 * Complex.I) * ζ) = (1 - 2 * (Complex.I * (1 + ζ) / (1 - ζ)))⁻¹ by
    rw [show 1 - 2 * (Complex.I * (1 + ζ) / (1 - ζ)) =
      ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * ζ) / (1 - ζ) by field_simp; ring, inv_div]]

/-- For `1 / 2 < k`, `Complex.isoscelesDiscMap k` is injective on `Metric.closedBall 0 1`. -/
theorem injOn_isoscelesDiscMap_closedBall {k : ℝ} (hk : 1 / 2 < k) :
    InjOn (isoscelesDiscMap k) (closedBall 0 1) :=
  injOn_closedBall_of_isJordanCurve_frontier (differentiableOn_isoscelesDiscMap k)
    (bijOn_isoscelesDiscMap_ball hk).injOn
    ((bijOn_isoscelesDiscMap_ball hk).image_eq ▸ isBounded_isoscelesTriangle hk)
    ((bijOn_isoscelesDiscMap_ball hk).image_eq ▸
      (isJordanDomain_isoscelesTriangle hk).isJordanCurve_frontier)
    (continuousOn_isoscelesDiscMap hk) (fun _ _ => rfl)

/-- For `1 / 2 < k`, `Complex.isoscelesDiscMap k` maps `Metric.closedBall 0 1` bijectively onto
`closure (Complex.isoscelesTriangle k)`. -/
theorem bijOn_isoscelesDiscMap_closedBall {k : ℝ} (hk : 1 / 2 < k) :
    BijOn (isoscelesDiscMap k) (closedBall 0 1) (closure (isoscelesTriangle k)) := by
  have hcl := closure_ball (0 : ℂ) one_ne_zero
  have hbij := bijOn_closure_closure_image (U := ball (0 : ℂ) 1) isBounded_ball
    (hcl ▸ continuousOn_isoscelesDiscMap hk) (fun _ _ => rfl)
    (hcl ▸ injOn_isoscelesDiscMap_closedBall hk)
  rwa [hcl, (bijOn_isoscelesDiscMap_ball hk).image_eq] at hbij

/-- The boundary homeomorphism `Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (isoscelesTriangle k)`. -/
noncomputable def isoscelesDiscHomeomorph {k : ℝ} (hk : 1 / 2 < k) :
    closedBall (0 : ℂ) 1 ≃ₜ closure (isoscelesTriangle k) :=
  (Homeomorph.setCongr (closure_ball (0 : ℂ) one_ne_zero).symm).trans
    ((closureHomeomorph isBounded_ball
      (closure_ball (0 : ℂ) one_ne_zero ▸ continuousOn_isoscelesDiscMap hk) (fun _ _ => rfl)
      (closure_ball (0 : ℂ) one_ne_zero ▸ injOn_isoscelesDiscMap_closedBall hk)).trans
      (Homeomorph.setCongr (congrArg closure (bijOn_isoscelesDiscMap_ball hk).image_eq)))

@[simp]
theorem isoscelesDiscHomeomorph_apply {k : ℝ} (hk : 1 / 2 < k) (ζ : closedBall (0 : ℂ) 1) :
    (isoscelesDiscHomeomorph hk ζ : ℂ) = isoscelesDiscMap k ζ := by
  change ((closureHomeomorph isBounded_ball
    (closure_ball (0 : ℂ) one_ne_zero ▸ continuousOn_isoscelesDiscMap hk) (fun _ _ => rfl)
    (closure_ball (0 : ℂ) one_ne_zero ▸ injOn_isoscelesDiscMap_closedBall hk)
    (Homeomorph.setCongr (closure_ball (0 : ℂ) one_ne_zero).symm ζ) : ℂ)) = _
  exact coe_closureHomeomorph_apply _ _ _ _ _

@[simp]
theorem isoscelesDiscHomeomorph_symm_apply {k : ℝ} (hk : 1 / 2 < k)
    (z : closure (isoscelesTriangle k)) :
    ((isoscelesDiscHomeomorph hk).symm z : ℂ) =
      Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1) z := by
  have hex := (bijOn_isoscelesDiscMap_closedBall hk).surjOn z.2
  have h1 : isoscelesDiscMap k ((isoscelesDiscHomeomorph hk).symm z : ℂ) = (z : ℂ) := by
    rw [← isoscelesDiscHomeomorph_apply hk, Homeomorph.apply_symm_apply]
  exact injOn_isoscelesDiscMap_closedBall hk ((isoscelesDiscHomeomorph hk).symm z).2
    (Function.invFunOn_mem hex) (h1.trans (Function.invFunOn_eq hex).symm)

private lemma ne_pole_of_ne {ζ : ℂ} (h : (1 + 2 * Complex.I) * ζ ≠ 1 - 2 * Complex.I) :
    ζ ≠ (1 - 2 * Complex.I) / (1 + 2 * Complex.I) := by
  intro heq; apply h
  have h12 : (1 + 2 * Complex.I : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; norm_num at this
  rw [heq, mul_div_cancel₀ _ h12]

/-- `Complex.isoscelesDiscMap k` maps `-1` to `0`. -/
@[grind =]
theorem isoscelesDiscMap_neg_one {k : ℝ} (hk : 1 / 2 < k) : isoscelesDiscMap k (-1) = 0 := by
  have hne := ne_pole_of_ne (ζ := -1) (fun h => by have := congrArg Complex.re h; norm_num at this)
  have hmob : (1 - (-1 : ℂ)) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * (-1)) = 1 := by ring_nf
  rw [isoscelesDiscMap_eq_boundary_of_im_eq_zero hk hne (by rw [hmob, Complex.one_im]), hmob,
    Complex.one_re, ← isoscelesPrevertices_two, schwarzChristoffelBoundary_apply_prevertex _ _ _ _
      (isoscelesExponent_sum_gt_neg_one hk _), sub_self, zero_div]

/-- `Complex.isoscelesDiscMap k` maps `-I` to `1`. -/
@[grind =]
theorem isoscelesDiscMap_neg_I {k : ℝ} (hk : 1 / 2 < k) : isoscelesDiscMap k (-Complex.I) = 1 := by
  have hne := ne_pole_of_ne (ζ := -Complex.I)
    (fun h => by have := congrArg Complex.re h; norm_num at this)
  have hmob : (1 - (-Complex.I)) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * (-Complex.I)) =
      -1 := by
    have hden : (1 - 2 * Complex.I) - (1 + 2 * Complex.I) * (-Complex.I) = -1 - Complex.I := by
      ring_nf; simp [Complex.I_sq]; ring
    rw [hden, div_eq_iff (fun h => by have := congrArg Complex.re h; norm_num at this)]; ring
  rw [isoscelesDiscMap_eq_boundary_of_im_eq_zero hk hne (by rw [hmob]; simp), hmob, Complex.neg_re,
    Complex.one_re, ← isoscelesPrevertices_zero, schwarzChristoffelBoundary_apply_prevertex _ _ _ _
      (isoscelesExponent_sum_gt_neg_one hk _), div_self (isoscelesVertex_zero_sub_two_pos hk).2.2]

/-- `Complex.isoscelesDiscMap k` maps `1` to `Complex.isoscelesApex k`. -/
@[grind =]
theorem isoscelesDiscMap_one {k : ℝ} (hk : 1 / 2 < k) : isoscelesDiscMap k 1 = isoscelesApex k := by
  have hne := ne_pole_of_ne (ζ := 1) (fun h => by have := congrArg Complex.im h; norm_num at this)
  have hmob : (1 - (1 : ℂ)) / ((1 - 2 * Complex.I) - (1 + 2 * Complex.I) * 1) = 0 := by simp
  rw [isoscelesDiscMap_eq_boundary_of_im_eq_zero hk hne (by rw [hmob, Complex.zero_im]), hmob,
    Complex.zero_re, ← isoscelesPrevertices_one, schwarzChristoffelBoundary_apply_prevertex _ _ _ _
      (isoscelesExponent_sum_gt_neg_one hk _)]
  exact isoscelesVertex_one_norm_eq_apex hk

end SchwarzChristoffel

section IncompleteBeta

private lemma boundaryCayley_mem_closedBall (s : ℝ) :
    ((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_div, norm_sub_I_div_norm_add_I_ofReal s]

private lemma boundaryCayley_eq_pole_iff (s : ℝ) :
    ((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I) =
      (1 - 2 * Complex.I) / (1 + 2 * Complex.I) ↔ s = 1 / 2 := by
  rw [discToUpperHalfPlanePole_eq_cayley]
  exact ⟨fun h => Complex.ofReal_injective (injOn_sub_I_div_add_I
    (add_I_ne_zero_of_im_nonneg (by simp)) (add_I_ne_zero_of_im_nonneg (by simp)) h),
    fun h => by rw [h]⟩

private lemma isoscelesDiscMap_boundaryCayley_eq_boundary {k : ℝ} (hk : 1 / 2 < k) {s : ℝ}
    (hs : s ≠ 1 / 2) :
    isoscelesDiscMap k (((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I)) =
      (schwarzChristoffelBoundary isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint
        ((1 - 2 * s)⁻¹) - scV k 2) / (scV k 0 - scV k 2) := by
  have hne := mt (boundaryCayley_eq_pole_iff s).mp hs
  have hmob := discHalfPlaneMobius_boundaryCayley s hs
  rw [isoscelesDiscMap_eq_boundary_of_im_eq_zero hk hne (by rw [hmob]; exact Complex.ofReal_im _),
    hmob, Complex.ofReal_re]

private lemma isoscelesDiscMap_boundaryCayley_im_eq_zero {k : ℝ} (hk : 1 / 2 < k) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (isoscelesDiscMap k (((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I))).im = 0 := by
  let a := isoscelesPrevertices; let e := isoscelesExponents k; let z₀ := isoscelesBasePoint
  obtain ⟨_, him_zero, _⟩ := isoscelesVertex_zero_sub_two_pos hk
  have hlt := schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀
    strictMono_isoscelesPrevertices (fun i => (isoscelesExponents_mem_Ioo hk i).1)
    (sum_isoscelesExponents k)
  change scV k 2 < scVInf k ∧ scVInf k < scV k 0 at hlt
  have h02 : scV k 0 - scV k 2 = (((scV k 0 - scV k 2).re : ℝ) : ℂ) := Complex.ext rfl him_zero
  have him_const : ∀ u v' z : ℂ, u.im = v'.im → z ∈ segment ℝ u v' → z.im = u.im := by
    intro u v' z huv hz; rw [segment_eq_image_lineMap] at hz; rcases hz with ⟨t, _, rfl⟩
    simp [AffineMap.lineMap_apply_module', Complex.real_smul, huv]
  rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
  · have hx1 : 1 ≤ (1 - 2 * s)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith [hs.1])
    have him := schwarzChristoffelBoundary_image_Ici a e z₀ (p := 1)
      (isoscelesExponent_sum_gt_neg_one hk 1)
      (fun i _ => by fin_cases i <;> simp [a])
      (by rw [sum_isoscelesExponents]; norm_num)
    have hB1 : schwarzChristoffelBoundary a e z₀ 1 = scV k 2 := by
      rw [← isoscelesPrevertices_two]
      exact schwarzChristoffelBoundary_apply_prevertex a e z₀ 2
        (isoscelesExponent_sum_gt_neg_one hk _)
    have hin : schwarzChristoffelBoundary a e z₀ ((1 - 2 * s)⁻¹) ∈
        segment ℝ (scV k 2) (scVInf k) := by
      have hmem : schwarzChristoffelBoundary a e z₀ ((1 - 2 * s)⁻¹) ∈
          schwarzChristoffelBoundary a e z₀ '' Ici 1 := ⟨_, hx1, rfl⟩
      rw [him, hB1] at hmem; exact hmem.1
    have him_seg := him_const (scV k 2) (scVInf k) _ (Complex.lt_def.mp hlt.1).2 hin
    rw [isoscelesDiscMap_boundaryCayley_eq_boundary hk hs_lt.ne, h02, Complex.div_ofReal_im,
      Complex.sub_im, him_seg, sub_self, zero_div]
  · rw [(boundaryCayley_eq_pole_iff (1 / 2)).mpr rfl, isoscelesDiscMap_at_pole]
    exact him_const 0 1 _ rfl (isoscelesVertexAtInfinity_mem_segment hk)
  · have hx1 : (1 - 2 * s)⁻¹ ≤ -1 := by
      have h2s1 : 1 ≤ (2 * s - 1)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith [hs.2])
      rw [show (1 - 2 * s)⁻¹ = -((2 * s - 1)⁻¹) by rw [neg_inv]; congr 1; ring]; linarith
    have him := schwarzChristoffelBoundary_image_Iic a e z₀ (p := -1)
      (isoscelesExponent_sum_gt_neg_one hk (-1))
      (fun i _ => by fin_cases i <;> simp [a])
      (by rw [sum_isoscelesExponents]; norm_num)
    have hB0 : schwarzChristoffelBoundary a e z₀ (-1) = scV k 0 := by
      rw [← isoscelesPrevertices_zero]
      exact schwarzChristoffelBoundary_apply_prevertex a e z₀ 0
        (isoscelesExponent_sum_gt_neg_one hk _)
    have hin : schwarzChristoffelBoundary a e z₀ ((1 - 2 * s)⁻¹) ∈
        segment ℝ (scVInf k) (scV k 0) := by
      have hmem : schwarzChristoffelBoundary a e z₀ ((1 - 2 * s)⁻¹) ∈
          schwarzChristoffelBoundary a e z₀ '' Iic (-1) := ⟨_, hx1, rfl⟩
      rw [him, hB0, segment_symm] at hmem; exact hmem.1
    have him_seg := him_const (scVInf k) (scV k 0) _ (Complex.lt_def.mp hlt.2).2 hin
    rw [isoscelesDiscMap_boundaryCayley_eq_boundary hk hs_gt.ne', h02, Complex.div_ofReal_im,
      Complex.sub_im, him_seg, ← (Complex.lt_def.mp hlt.1).2, sub_self, zero_div]

private lemma two_div_sq_mul_isoscelesDensity_inv {k s u : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hsq : u ^ 2 = (1 - 2 * s) ^ 2) :
    2 / u ^ 2 * schwarzChristoffelDensity isoscelesPrevertices (isoscelesExponents k) u⁻¹ =
      2 ^ (2 * isoscelesExponent k - 1) *
        (s ^ (isoscelesExponent k - 1) * (1 - s) ^ (isoscelesExponent k - 1)) := by
  let α := isoscelesExponent k
  have hu_inv : 1 < u⁻¹ := (one_lt_inv₀ hu0).mpr hu1
  have hD_inv : schwarzChristoffelDensity isoscelesPrevertices (isoscelesExponents k) u⁻¹ =
      ((u⁻¹) ^ 2 - 1) ^ (α - 1) * (u⁻¹) ^ (-2 * α) := by
    have ht0 : 0 < u⁻¹ := by positivity
    have ht1 : 0 < u⁻¹ - 1 := sub_pos.mpr hu_inv; have htp1 : 0 < u⁻¹ + 1 := by linarith
    rw [schwarzChristoffelDensity_def, Fin.prod_univ_three]
    simp only [isoscelesPrevertices_zero, isoscelesPrevertices_one, isoscelesPrevertices_two,
      isoscelesExponents_zero, isoscelesExponents_one, isoscelesExponents_two, sub_neg_eq_add,
      sub_zero, abs_of_pos htp1, abs_of_pos ht0, abs_of_pos ht1]
    rw [mul_assoc, mul_comm ((u⁻¹) ^ (-2 * α)), ← mul_assoc, ← Real.mul_rpow htp1.le ht1.le,
      show (u⁻¹ + 1) * (u⁻¹ - 1) = (u⁻¹) ^ 2 - 1 by ring]
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  have hu2_inv : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by rw [Real.rpow_neg hu0.le, Real.rpow_two]
  have hpow_u2 : (u ^ 2)⁻¹ ^ (α - 1) = u ^ (2 - 2 * α) := by
    rw [← hu2_inv, ← Real.rpow_mul hu0.le]; congr 1; ring
  have hcomb : u ^ (-2 : ℝ) * u ^ (2 - 2 * α) * u ^ (2 * α) = 1 := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, show (-2 : ℝ) + (2 - 2 * α) + 2 * α = 0 by ring,
      Real.rpow_zero]
  have hdiv : ((u⁻¹) ^ 2 - 1) ^ (α - 1) = (1 - u ^ 2) ^ (α - 1) * u ^ (2 - 2 * α) := by
    rw [show (u⁻¹) ^ 2 - 1 = (1 - u ^ 2) * (u ^ 2)⁻¹ by field_simp [hu0.ne'],
      Real.mul_rpow h1u.le (by positivity), hpow_u2]
  have h4pow : (4 * (s * (1 - s))) ^ (α - 1) =
      2 ^ (2 * α - 2) * (s ^ (α - 1) * (1 - s) ^ (α - 1)) := by
    have hs1' := sub_pos.mpr hs1
    rw [Real.mul_rpow (by norm_num) (mul_pos hs0 hs1').le, Real.mul_rpow hs0.le hs1'.le,
      show (4 : ℝ) ^ (α - 1) = 2 ^ (2 * α - 2) by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 * α - 2) = (2 : ℝ) ^ (2 * α - 1) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (2 * α - 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * α - 2) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (2 * α - 2)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (2 * α - 1) := by congr 1; ring
  have hpow_u : (u⁻¹) ^ (-2 * α) = u ^ (2 * α) := by
    calc (u⁻¹) ^ (-2 * α) = (u ^ (-2 * α))⁻¹ := Real.inv_rpow hu0.le (-2 * α)
      _ = u ^ (-(-2 * α)) := (Real.rpow_neg hu0.le (-2 * α)).symm
      _ = u ^ (2 * α) := by congr 1; ring
  rw [hD_inv, hdiv, hpow_u]
  calc 2 / u ^ 2 * ((1 - u ^ 2) ^ (α - 1) * u ^ (2 - 2 * α) * u ^ (2 * α))
      = 2 * (1 - u ^ 2) ^ (α - 1) * (u ^ (-2 : ℝ) * u ^ (2 - 2 * α) * u ^ (2 * α)) := by
        rw [hu2_inv]; ring
    _ = 2 * (1 - u ^ 2) ^ (α - 1) := by rw [hcomb, mul_one]
    _ = 2 * (4 * (s * (1 - s))) ^ (α - 1) := by rw [show 1 - u ^ 2 = 4 * (s * (1 - s)) by
        rw [hsq]; ring]
    _ = 2 ^ (2 * α - 1) * (s ^ (α - 1) * (1 - s) ^ (α - 1)) := by rw [h4pow, ← mul_assoc, h2pow]

private lemma hasDerivAt_isoscelesBase_of_ne_half {k s : ℝ} (hk : 1 / 2 < k)
    (hs0 : 0 < s) (hs1 : s < 1) (hsne : s ≠ 1 / 2) :
    HasDerivAt
      (fun t : ℝ => (isoscelesDiscMap k (((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I))).re)
      (2 ^ (2 * isoscelesExponent k - 1) / (scV k 0 - scV k 2).re *
        (s ^ (isoscelesExponent k - 1) * (1 - s) ^ (isoscelesExponent k - 1))) s := by
  let a := isoscelesPrevertices; let e := isoscelesExponents k; let z₀ := isoscelesBasePoint
  let B := schwarzChristoffelBoundary a e z₀; let D := schwarzChristoffelDensity a e
  obtain ⟨_, him_zero, _⟩ := isoscelesVertex_zero_sub_two_pos hk
  have h02 : scV k 0 - scV k 2 = (((scV k 0 - scV k 2).re : ℝ) : ℂ) := Complex.ext rfl him_zero
  have h12ne : (1 - 2 * s : ℝ) ≠ 0 := fun h => hsne (by linarith)
  have hB : HasDerivAt B (D ((1 - 2 * s)⁻¹) : ℂ) (1 - 2 * s)⁻¹ := by
    rcases hsne.lt_or_gt with hlt | hgt
    · have hu0 : 0 < 1 - 2 * s := by linarith
      have hfree : ∀ i, e i ≠ 0 → a i ∉ Ioo 1 ((1 - 2 * s)⁻¹ + 1) := fun i _ hi => by
        fin_cases i <;> simp [a] at hi <;> linarith [hi.1]
      have hd := hasDerivAt_schwarzChristoffelBoundary a e z₀ hfree
        ⟨(one_lt_inv₀ hu0).mpr (by linarith), by linarith⟩
      have hang : schwarzChristoffelEdgeAngle a e 1 = 0 :=
        schwarzChristoffelEdgeAngle_eq_zero_of_forall_le a e fun i => by
          fin_cases i <;> simp [a]
      simpa [hang] using hd
    · have hinv_lt : (1 - 2 * s)⁻¹ < -1 := by
        have h2s1 : 1 < (2 * s - 1)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
        rw [show (1 - 2 * s)⁻¹ = -((2 * s - 1)⁻¹) by rw [neg_inv]; congr 1; ring]; linarith
      have hfree : ∀ i, e i ≠ 0 → a i ∉ Ioo ((1 - 2 * s)⁻¹ - 1) (-1) := fun i _ hi => by
        fin_cases i <;> simp [a] at hi <;> linarith [hi.2]
      have hd := hasDerivAt_schwarzChristoffelBoundary a e z₀ hfree ⟨by linarith, hinv_lt⟩
      have hang : schwarzChristoffelEdgeAngle a e ((1 - 2 * s)⁻¹ - 1) = -2 * Real.pi := by
        rw [schwarzChristoffelEdgeAngle_eq_pi_mul_sum_of_forall_lt a e fun i => by
          fin_cases i <;> simp [a] <;> linarith, sum_isoscelesExponents]; ring
      have hexp : Complex.exp ((-2 * Real.pi : ℂ) * Complex.I) = 1 := by
        rw [show (-2 * Real.pi : ℂ) = (((-(2 * Real.pi) : ℝ) : ℂ)) by push_cast; ring]
        exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_pi]; simp)
          (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_two_pi]; simp)
      rw [hang] at hd; push_cast at hd; rw [hexp, mul_one] at hd; exact hd
  have hinv_d : HasDerivAt (fun t : ℝ => (1 - 2 * t)⁻¹) (2 / (1 - 2 * s) ^ 2) s := by
    have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_sub 1
    simpa [Function.comp_def, show 2 / (1 - 2 * s) ^ 2 = -((1 - 2 * s) ^ 2)⁻¹ * (-2) by
      field_simp] using (hasDerivAt_inv h12ne).comp s hlin
  have hBcomp : HasDerivAt (fun t : ℝ => B ((1 - 2 * t)⁻¹))
      (((2 / (1 - 2 * s) ^ 2 * D ((1 - 2 * s)⁻¹) : ℝ) : ℂ)) s := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm, Complex.ofReal_mul] using hB.scomp s hinv_d
  have hnorm : HasDerivAt (fun t : ℝ => (B ((1 - 2 * t)⁻¹) - scV k 2) / (scV k 0 - scV k 2))
      (((2 / (1 - 2 * s) ^ 2 * D ((1 - 2 * s)⁻¹) / (scV k 0 - scV k 2).re : ℝ) : ℂ)) s := by
    convert (hBcomp.sub_const (scV k 2)).div_const (scV k 0 - scV k 2) using 1
    rw [h02]; push_cast; rfl
  have hre : HasDerivAt (fun t : ℝ => ((B ((1 - 2 * t)⁻¹) - scV k 2) / (scV k 0 - scV k 2)).re)
      (2 / (1 - 2 * s) ^ 2 * D ((1 - 2 * s)⁻¹) / (scV k 0 - scV k 2).re) s := by
    convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hnorm using 1
    · rfl
    · rw [Complex.reCLM_apply, Complex.ofReal_re]
  have hD_alg : 2 / (1 - 2 * s) ^ 2 * D ((1 - 2 * s)⁻¹) / (scV k 0 - scV k 2).re =
      2 ^ (2 * isoscelesExponent k - 1) / (scV k 0 - scV k 2).re *
        (s ^ (isoscelesExponent k - 1) * (1 - s) ^ (isoscelesExponent k - 1)) := by
    rcases hsne.lt_or_gt with hlt | hgt
    · rw [two_div_sq_mul_isoscelesDensity_inv hs0 hs1 (by linarith) (by linarith) rfl]; ring
    · have hD_eq : D ((1 - 2 * s)⁻¹) = D ((2 * s - 1)⁻¹) := by
        dsimp only [D]; rw [← isoscelesDensity_neg]; congr 1; rw [neg_inv]; congr 1; ring
      rw [hD_eq, show (1 - 2 * s) ^ 2 = (2 * s - 1) ^ 2 by ring,
        two_div_sq_mul_isoscelesDensity_inv hs0 hs1 (by linarith) (by linarith) (by ring)]; ring
  rw [hD_alg] at hre
  refine hre.congr_of_eventuallyEq ?_
  rcases hsne.lt_or_gt with hlt | hgt
  · filter_upwards [Ioo_mem_nhds hs0 hlt] with t ht
    exact congrArg Complex.re (isoscelesDiscMap_boundaryCayley_eq_boundary hk ht.2.ne)
  · filter_upwards [Ioo_mem_nhds hgt hs1] with t ht
    exact congrArg Complex.re (isoscelesDiscMap_boundaryCayley_eq_boundary hk ht.1.ne')

/-- **Exact incomplete beta parameterization along the triangle base.** For `1 / 2 < k` and
`s ∈ [0, 1]`, evaluating `Complex.isoscelesDiscMap k` at `(s - I) / (s + I)` gives
`TauCeti.regularizedIncompleteBeta α α s`, where `α = Complex.isoscelesExponent k`. -/
theorem isoscelesDiscMap_boundaryCayley_eq_regularizedIncompleteBeta {k s : ℝ} (hk : 1 / 2 < k)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    isoscelesDiscMap k (((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I)) =
      (regularizedIncompleteBeta (isoscelesExponent k) (isoscelesExponent k) s : ℂ) := by
  let α := isoscelesExponent k; have hα := (isoscelesExponent_mem_Ioo hk).1
  set C₀ : ℝ := 2 ^ (2 * α - 1) / (scV k 0 - scV k 2).re
  let f : ℝ → ℝ := fun t => (isoscelesDiscMap k (((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I))).re
  have hcayley : Continuous fun t : ℝ => ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) :=
    continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_sub_I_div_add_I t).comp Complex.continuous_ofReal.continuousAt
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuousOn_univ.mp ((continuousOn_isoscelesDiscMap hk).comp
      hcayley.continuousOn fun t _ => boundaryCayley_mem_closedBall t))
  have hf0 : f 0 = 0 := by simp [f, isoscelesDiscMap_neg_one hk]
  have hf1 : f 1 = 1 := by
    have h1 : ((1 : ℂ) - Complex.I) / ((1 : ℂ) + Complex.I) = -Complex.I := by
      rw [div_eq_iff (fun h => by have := congrArg Complex.re h; norm_num at this)]
      apply Complex.ext <;> simp
    dsimp [f]; rw [h1, isoscelesDiscMap_neg_I hk, Complex.one_re]
  have hII :=
    intervalIntegrable_rpow_mul_one_sub_rpow hα hα ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → uIcc a b ⊆ uIcc 0 1 := fun a b ha hab hb => by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  have hf_int : ∀ x ∈ Icc (0 : ℝ) 1,
      f x = C₀ * ∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (α - 1) := by
    have hleft : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
        f x = C₀ * ∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (α - 1) := fun x hx => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hf_cont.continuousOn
        (fun t ht => hasDerivAt_isoscelesBase_of_ne_half hk ht.1
          (ht.2.trans_le (hx.2.trans (by norm_num))) (ht.2.trans_le hx.2).ne)
        ((hII.mono_set (hsub 0 x le_rfl hx.1 (hx.2.trans (by norm_num)))).const_mul C₀)
      rw [intervalIntegral.integral_const_mul, hf0, sub_zero] at hftc; exact hftc.symm
    intro x hx
    rcases le_total x (1 / 2) with hxle | hxge
    · exact hleft x ⟨hx.1, hxle⟩
    · have hhalf := hleft (1 / 2) ⟨by norm_num, le_rfl⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxge hf_cont.continuousOn
        (fun t ht => hasDerivAt_isoscelesBase_of_ne_half hk (lt_trans (by norm_num) ht.1)
          (ht.2.trans_le hx.2) ht.1.ne')
        ((hII.mono_set (hsub (1 / 2) x (by norm_num) hxge hx.2)).const_mul C₀)
      rw [intervalIntegral.integral_const_mul] at hftc
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
        (hII.mono_set (hsub 0 (1 / 2) le_rfl (by norm_num) (by norm_num)))
        (hII.mono_set (hsub (1 / 2) x (by norm_num) hxge hx.2))
      rw [← hsplit, mul_add, ← hhalf, hftc]; ring
  have hC₀ : C₀ = (beta α α)⁻¹ := by
    have h1 := hf_int 1 ⟨zero_le_one, le_rfl⟩
    rw [hf1, integral_rpow_mul_one_sub_rpow hα hα] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  dsimp [f] at hf_int
  exact Complex.ext (by rw [hf_int s hs, hC₀, regularizedIncompleteBeta_def_of_mem_Icc hα hα hs,
    div_eq_inv_mul, Complex.ofReal_re]) (by rw [isoscelesDiscMap_boundaryCayley_im_eq_zero hk hs,
      Complex.ofReal_im])

/-- Along `[0, 1] \ {1 / 2}`, the normalized Schwarz--Christoffel boundary map at `(1 - 2 * s)⁻¹`
equals `TauCeti.regularizedIncompleteBeta α α s`. -/
theorem isoscelesSCBoundary_inv_one_sub_two_mul_eq_regularizedIncompleteBeta {k s : ℝ}
    (hk : 1 / 2 < k) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s ≠ 1 / 2) :
    (schwarzChristoffelBoundary isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint
      ((1 - 2 * s)⁻¹) -
      schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 2) /
      (schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k) isoscelesBasePoint 0 -
        schwarzChristoffelVertex isoscelesPrevertices (isoscelesExponents k)
          isoscelesBasePoint 2) =
      (regularizedIncompleteBeta (isoscelesExponent k) (isoscelesExponent k) s : ℂ) := by
  rw [← isoscelesDiscMap_boundaryCayley_eq_boundary hk hs']
  exact isoscelesDiscMap_boundaryCayley_eq_regularizedIncompleteBeta hk hs

end IncompleteBeta

end Complex
