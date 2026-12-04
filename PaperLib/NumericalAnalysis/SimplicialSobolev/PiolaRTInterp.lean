module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.AffineSobolev
public import PaperLib.NumericalAnalysis.SimplicialSobolev.ConformingTriangulation
public import PaperLib.NumericalAnalysis.SimplicialSobolev.PoissonLifting
public import PaperLib.NumericalAnalysis.SimplicialSobolev.ReferenceRTInterp

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Physical-Triangle Piola Raviart–Thomas Interpolant and Scaled Bounds

This module develops the contravariant Piola transform on physical triangles, physical-triangle
shape-regular Brezzi–Fortin trace and dual bounds, and the local Piola Brezzi–Fortin
Raviart–Thomas interpolant on conforming planar triangles:

1. **Triangle contravariant Piola transform and scaled Brezzi–Fortin bounds**:
   `trianglePiolaPush`, `trianglePiolaPull`, invariance of `physicalRTSpace k`
   (`trianglePiolaPush_mem_physicalRTSpace_iff`, `trianglePiolaPull_mem_physicalRTSpace_iff`),
   linear equivalence (`trianglePiolaPushRTEquiv`), volume divergence scaling
   (`setIntegral_openTriangle_divVec2_trianglePiolaPush_mul`), edge normal-trace scaling
   (`setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush`), and physical-triangle
   shape-regular trace and dual norm bounds (`exists_triangle_rt_normal_trace_bound`,
   `exists_triangle_brezziFortin_dual_bound`).
2. **Local Piola Brezzi–Fortin interpolant (`localRTInterpL`)**:
   physical edge trace (`triangleFacetTrace`), coordinate Piola pullbacks (`piolaPullCoordW1pL`,
   `piolaPullCoordWkpL`), bounded linear local interpolant `localRTInterpL`, and edge
   normal-trace moment preservation (`setIntegral_triangleEdge_localRTInterpL_mul`).

## Main declarations

* `FiniteElement.SimplicialSobolev.trianglePiolaPush`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPush_def`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPush_zero`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPush_add`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPush_smul`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull_def`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull_zero`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull_add`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull_smul`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull_trianglePiolaPush`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPush_trianglePiolaPull`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPush_mem_physicalRTSpace_iff`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPull_mem_physicalRTSpace_iff`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPushRTEquiv`,
  `FiniteElement.SimplicialSobolev.coe_trianglePiolaPushRTEquiv_apply`,
  `FiniteElement.SimplicialSobolev.coe_trianglePiolaPushRTEquiv_symm_apply`.
* `FiniteElement.SimplicialSobolev.setIntegral_openTriangle_divVec2_trianglePiolaPush_mul`,
  `FiniteElement.SimplicialSobolev.setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush`,
  `FiniteElement.SimplicialSobolev.exists_triangle_rt_normal_trace_bound`,
  `FiniteElement.SimplicialSobolev.exists_triangle_brezziFortin_dual_bound`.
* `FiniteElement.SimplicialSobolev.triangleFacetTrace`,
  `FiniteElement.SimplicialSobolev.piolaPullCoordW1pL`,
  `FiniteElement.SimplicialSobolev.piolaPullCoordWkpL`,
  `FiniteElement.SimplicialSobolev.localRTInterpL`,
  `FiniteElement.SimplicialSobolev.localRTInterpL_def`,
  `FiniteElement.SimplicialSobolev.setIntegral_triangleEdge_localRTInterpL_mul`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Triangle Contravariant Piola Transform, Integral Identities, and Scaled Bounds -/

section TrianglePiola

/-- Contravariant Piola pushforward from the reference triangle to a physical triangle `T`:
`trianglePiolaPush T v_hat = piolaPushVec2 (triangleChart T) v_hat`. -/
def trianglePiolaPush (T : Affine.Triangle ℝ Vec2) (v_hat : Vec2 → Vec2) : Vec2 → Vec2 :=
  piolaPushVec2 (triangleChart T) v_hat

theorem trianglePiolaPush_def (T : Affine.Triangle ℝ Vec2) (v_hat : Vec2 → Vec2) :
    trianglePiolaPush T v_hat = piolaPushVec2 (triangleChart T) v_hat := by rfl

@[simp]
theorem trianglePiolaPush_zero (T : Affine.Triangle ℝ Vec2) :
    trianglePiolaPush T 0 = 0 :=
  piolaPushVec2_zero (triangleChart T)

theorem trianglePiolaPush_add (T : Affine.Triangle ℝ Vec2) (u v : Vec2 → Vec2) :
    trianglePiolaPush T (u + v) = trianglePiolaPush T u + trianglePiolaPush T v :=
  piolaPushVec2_add (triangleChart T) u v

theorem trianglePiolaPush_smul (T : Affine.Triangle ℝ Vec2) (c : ℝ) (v : Vec2 → Vec2) :
    trianglePiolaPush T (c • v) = c • trianglePiolaPush T v :=
  piolaPushVec2_smul (triangleChart T) c v

/-- Contravariant Piola pullback from a physical triangle `T` to the reference triangle:
`trianglePiolaPull T v = piolaPushVec2 (triangleChart T).symm v`. -/
def trianglePiolaPull (T : Affine.Triangle ℝ Vec2) (v : Vec2 → Vec2) : Vec2 → Vec2 :=
  piolaPushVec2 (triangleChart T).symm v

theorem trianglePiolaPull_def (T : Affine.Triangle ℝ Vec2) (v : Vec2 → Vec2) :
    trianglePiolaPull T v = piolaPushVec2 (triangleChart T).symm v := by rfl

@[simp]
theorem trianglePiolaPull_zero (T : Affine.Triangle ℝ Vec2) :
    trianglePiolaPull T 0 = 0 :=
  piolaPushVec2_zero (triangleChart T).symm

theorem trianglePiolaPull_add (T : Affine.Triangle ℝ Vec2) (u v : Vec2 → Vec2) :
    trianglePiolaPull T (u + v) = trianglePiolaPull T u + trianglePiolaPull T v :=
  piolaPushVec2_add (triangleChart T).symm u v

theorem trianglePiolaPull_smul (T : Affine.Triangle ℝ Vec2) (c : ℝ) (v : Vec2 → Vec2) :
    trianglePiolaPull T (c • v) = c • trianglePiolaPull T v :=
  piolaPushVec2_smul (triangleChart T).symm c v

@[simp, grind =]
theorem trianglePiolaPull_trianglePiolaPush (T : Affine.Triangle ℝ Vec2) (v_hat : Vec2 → Vec2) :
    trianglePiolaPull T (trianglePiolaPush T v_hat) = v_hat :=
  piolaPushVec2_symm_apply (triangleChart T) v_hat

@[simp, grind =]
theorem trianglePiolaPush_trianglePiolaPull (T : Affine.Triangle ℝ Vec2) (v : Vec2 → Vec2) :
    trianglePiolaPush T (trianglePiolaPull T v) = v :=
  piolaPushVec2_apply_symm (triangleChart T) v

/-- Invariance of `physicalRTSpace k` under the triangle contravariant Piola pushforward. -/
@[simp]
theorem trianglePiolaPush_mem_physicalRTSpace_iff {k : ℕ} {T : Affine.Triangle ℝ Vec2}
    {v_hat : Vec2 → Vec2} :
    trianglePiolaPush T v_hat ∈ physicalRTSpace k ↔ v_hat ∈ physicalRTSpace k := by
  refine ⟨fun h ↦ ?_, fun h ↦ piolaPushVec2_mem_physicalRTSpace (triangleChart T) h⟩
  have h1 := piolaPushVec2_mem_physicalRTSpace (triangleChart T).symm h
  rwa [← trianglePiolaPull_def, trianglePiolaPull_trianglePiolaPush] at h1

/-- Invariance of `physicalRTSpace k` under the triangle contravariant Piola pullback. -/
@[simp]
theorem trianglePiolaPull_mem_physicalRTSpace_iff {k : ℕ} {T : Affine.Triangle ℝ Vec2}
    {v : Vec2 → Vec2} :
    trianglePiolaPull T v ∈ physicalRTSpace k ↔ v ∈ physicalRTSpace k := by
  rw [← trianglePiolaPush_mem_physicalRTSpace_iff (T := T), trianglePiolaPush_trianglePiolaPull]

/-- Contravariant Piola pushforward on `T` bundled as a linear automorphism of
`physicalRTSpace k`. -/
def trianglePiolaPushRTEquiv (T : Affine.Triangle ℝ Vec2) (k : ℕ) :
    physicalRTSpace k ≃ₗ[ℝ] physicalRTSpace k :=
  piolaPushPhysicalRTEquiv (triangleChart T) k

@[simp, grind =]
theorem coe_trianglePiolaPushRTEquiv_apply (T : Affine.Triangle ℝ Vec2) (k : ℕ)
    (v : physicalRTSpace k) :
    (trianglePiolaPushRTEquiv T k v : Vec2 → Vec2) = trianglePiolaPush T v.1 :=
  coe_piolaPushPhysicalRTEquiv_apply (triangleChart T) k v

@[simp, grind =]
theorem coe_trianglePiolaPushRTEquiv_symm_apply (T : Affine.Triangle ℝ Vec2) (k : ℕ)
    (v : physicalRTSpace k) :
    ((trianglePiolaPushRTEquiv T k).symm v : Vec2 → Vec2) = trianglePiolaPull T v.1 :=
  coe_piolaPushPhysicalRTEquiv_symm_apply (triangleChart T) k v

private lemma affineEquiv_fn_eq (Φ : Vec2 ≃ᵃ[ℝ] Vec2) :
    (Φ : Vec2 → Vec2) = fun x ↦ Φ.linear.toContinuousLinearMap x + Φ 0 :=
  funext fun x ↦ by simpa [vadd_eq_add] using Φ.map_vadd (0 : Vec2) x

private lemma hasFDerivWithinAt_affineEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (s : Set Vec2) (x : Vec2) :
    HasFDerivWithinAt (Φ : Vec2 → Vec2) Φ.linear.toContinuousLinearMap s x := by
  rw [affineEquiv_fn_eq Φ]
  exact (Φ.linear.toContinuousLinearMap.hasFDerivAt.add_const (Φ 0)).hasFDerivWithinAt

private lemma setIntegral_openTriangle_eq_mul_ref (T : Affine.Triangle ℝ Vec2) (g : Vec2 → ℝ) :
    ∫ x in openTriangle T, g x =
      (2 * triangleArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2), g (triangleChart T xhat) := by
  rw [← triangleChart_image_refOpenPolyhedron T,
    integral_image_eq_integral_abs_det_fderiv_smul volume refOpenPolyhedron.isOpen.measurableSet
      (fun xhat _ ↦ hasFDerivWithinAt_affineEquiv (triangleChart T) _ xhat)
      (triangleChart T).injective.injOn g,
    setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_,
    integral_const_mul]
  change |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| • g (triangleChart T xhat) =
    (2 * triangleArea T) * g (triangleChart T xhat)
  rw [abs_det_triangleChart_linear, smul_eq_mul]

private lemma two_mul_area_mul_inv_two_mul_signedArea (T : Affine.Triangle ℝ Vec2) :
    (2 * triangleArea T) * (2 * triangleSignedArea T)⁻¹ = Real.sign (triangleSignedArea T) := by
  have hne : triangleSignedArea T ≠ 0 := triangleSignedArea_ne_zero T
  rw [triangleArea_def, mul_inv, ← mul_assoc, mul_comm (2 : ℝ) |triangleSignedArea T|,
    mul_assoc |triangleSignedArea T|, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, neg_mul, mul_inv_cancel₀ hne]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, mul_inv_cancel₀ hne]

private lemma abs_sign_triangleSignedArea (T : Affine.Triangle ℝ Vec2) :
    |Real.sign (triangleSignedArea T)| = 1 := by
  rcases lt_or_gt_of_ne (triangleSignedArea_ne_zero T) with h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

private lemma sign_triangleSignedArea_ne_zero (T : Affine.Triangle ℝ Vec2) :
    Real.sign (triangleSignedArea T) ≠ 0 := by
  intro h; have := abs_sign_triangleSignedArea T; rw [h, abs_zero] at this; norm_num at this

/-- **Piola volume divergence integral identity** (`\label{thm:ss-triangle-piola-identities}` (i)):
`∫ x in openTriangle T, divVec2 (trianglePiolaPush T v_hat) x * q x =
  Real.sign (triangleSignedArea T) *
    ∫ xhat in refOpenPolyhedron, divVec2 v_hat xhat * q (triangleChart T xhat)`. -/
theorem setIntegral_openTriangle_divVec2_trianglePiolaPush_mul
    (T : Affine.Triangle ℝ Vec2) (v_hat : Vec2 → Vec2) (q : Vec2 → ℝ) :
    ∫ x in openTriangle T, divVec2 (trianglePiolaPush T v_hat) x * q x =
      Real.sign (triangleSignedArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2),
          divVec2 v_hat xhat * q (triangleChart T xhat) := by
  rw [setIntegral_openTriangle_eq_mul_ref T, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
  rw [trianglePiolaPush_def, divVec2_piolaPushVec2, AffineEquiv.symm_apply_apply,
    det_triangleChart_linear, ← two_mul_area_mul_inv_two_mul_signedArea T]
  ring

private lemma setIntegral_openTriangle_inner_trianglePiolaPush
    (T : Affine.Triangle ℝ Vec2) (v_hat r : Vec2 → Vec2) :
    ∫ x in openTriangle T, ⟪trianglePiolaPush T v_hat x, r x⟫_ℝ =
      Real.sign (triangleSignedArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2),
          ⟪v_hat xhat,
            (triangleChart T).linear.toContinuousLinearMap.adjoint
              (r (triangleChart T xhat))⟫_ℝ := by
  rw [setIntegral_openTriangle_eq_mul_ref T, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
  rw [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply,
    det_triangleChart_linear, inner_smul_left, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_inner_right, ← mul_assoc,
    two_mul_area_mul_inv_two_mul_signedArea T]
  rfl

private lemma refFacet_eq_triangleEdge_refTriangle (i : Fin 3) :
    refFacet i = triangleEdge refTriangle i := by
  fin_cases i
  · dsimp only [Fin.zero_eta]
    rw [refFacet_zero, triangleEdge_def, show (0 : Fin 3) + 1 = 1 by decide,
      show (0 : Fin 3) + 2 = 2 by decide, refTriangle_points_one, refTriangle_points_two]
    ext x; simp only [mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc]
    refine ⟨fun ⟨hx0, hx1, hsum⟩ ↦
        ⟨x 1, ⟨hx1, by linarith⟩, by ext j; fin_cases j <;> simp; linarith⟩,
      fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [← htx, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one, smul_eq_mul] <;>
      linarith
  · dsimp only [Fin.mk_one]
    rw [refFacet_one, triangleEdge_def, show (1 : Fin 3) + 1 = 2 by decide,
      show (1 : Fin 3) + 2 = 0 by decide, refTriangle_points_two, refTriangle_points_zero]
    ext x; simp only [mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨1 - x 1, ⟨by linarith [hx1.2], by linarith [hx1.1]⟩,
      by ext j; fin_cases j <;> simp [hx0]⟩, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [← htx, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one, smul_eq_mul] <;>
      linarith
  · dsimp only [Fin.reduceFinMk]
    rw [refFacet_two, triangleEdge_def, show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) + 2 = 1 by decide, refTriangle_points_zero, refTriangle_points_one]
    ext x; simp only [mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, by ext j; fin_cases j <;> simp [hx1]⟩,
      fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp only [← htx, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one, smul_eq_mul] <;>
      linarith

private lemma inner_linear_rot90Vec2 (A : Vec2 →ₗ[ℝ] Vec2) (u w : Vec2) :
    ⟪A u, rot90Vec2 (A w)⟫_ℝ = LinearMap.det A * ⟪u, rot90Vec2 w⟫_ℝ := by
  rw [inner_rot90Vec2_eq_det, inner_rot90Vec2_eq_det]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = vec2 1 0 := by ext j; fin_cases j <;> simp [b]
  have hb1 : b 1 = vec2 0 1 := by ext j; fin_cases j <;> simp [b]
  have hdet : LinearMap.det A =
      A (vec2 1 0) 0 * A (vec2 0 1) 1 - A (vec2 0 1) 0 * A (vec2 1 0) 1 := by
    rw [← LinearMap.det_toMatrix b]
    simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, b, hb0, hb1]; rfl
  have hexp (z : Vec2) : A z = z 0 • A (vec2 1 0) + z 1 • A (vec2 0 1) := by
    conv_lhs => rw [← vec2_eta z, show vec2 (z 0) (z 1) = z 0 • vec2 1 0 + z 1 • vec2 0 1 by
      ext j; fin_cases j <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [hdet, hexp u, hexp w]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma edgeLength_mul_inner_triangleNormal_linear (T : Affine.Triangle ℝ Vec2)
    (i : Fin 3) (u : Vec2) :
    triangleEdgeLength T i * ⟪(triangleChart T).linear u, triangleNormal T i⟫_ℝ =
      (Real.sign (triangleSignedArea T) * (2 * triangleSignedArea T)) *
        (triangleEdgeLength refTriangle i * ⟪u, refNormal i⟫_ℝ) := by
  have hlenT : triangleEdgeLength T i ≠ 0 := triangleEdgeLength_ne_zero T i
  have hlenR : triangleEdgeLength refTriangle i ≠ 0 := triangleEdgeLength_ne_zero refTriangle i
  have hdiff : T.points (i + 2) - T.points (i + 1) =
      (triangleChart T).linear (refTriangle.points (i + 2) - refTriangle.points (i + 1)) := by
    rw [← triangleChart_points T (i + 2), ← triangleChart_points T (i + 1),
      affineEquiv_fn_eq (triangleChart T)]
    simp only [map_sub, LinearMap.coe_toContinuousLinearMap']; abel
  rw [triangleNormal_def T i, inner_smul_right, ← mul_assoc, mul_div_cancel₀ _ hlenT, hdiff]
  change -(triangleSignedArea T).sign *
      ⟪((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) _,
        rot90Vec2 (((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) _)⟫_ℝ = _
  rw [inner_linear_rot90Vec2, det_triangleChart_linear,
    ← triangleNormal_refTriangle_eq_refNormal, triangleNormal_def refTriangle i,
    triangleSignedArea_refTriangle, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    inner_smul_right]
  field_simp [hlenR]

private lemma edgeLength_mul_inner_triangleNormal_piolaPush (T : Affine.Triangle ℝ Vec2)
    (i : Fin 3) (v_hat : Vec2 → Vec2) (yhat : Vec2) :
    triangleEdgeLength T i *
        ⟪trianglePiolaPush T v_hat (triangleChart T yhat), triangleNormal T i⟫_ℝ =
      Real.sign (triangleSignedArea T) *
        (triangleEdgeLength refTriangle i * ⟪v_hat yhat, refNormal i⟫_ℝ) := by
  have hdet : 2 * triangleSignedArea T ≠ 0 :=
    mul_ne_zero two_ne_zero (triangleSignedArea_ne_zero T)
  have hcancel : (2 * triangleSignedArea T)⁻¹ *
      (Real.sign (triangleSignedArea T) * (2 * triangleSignedArea T)) =
      Real.sign (triangleSignedArea T) := by
    rw [mul_comm (Real.sign _), ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  rw [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply,
    det_triangleChart_linear, inner_smul_left, starRingEnd_apply, star_trivial,
    ← mul_assoc, mul_comm (triangleEdgeLength T i) (2 * triangleSignedArea T)⁻¹, mul_assoc,
    edgeLength_mul_inner_triangleNormal_linear, ← mul_assoc, hcancel]

private lemma setIntegral_triangleEdge_eq_mul_refFacet (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (g : Vec2 → ℝ) :
    ∫ y in triangleEdge T i, g y ∂(μHE[1] : Measure Vec2) =
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ∫ yhat in refFacet i, g (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := by
  have habT : T.points (i + 1) ≠ T.points (i + 2) := fun h ↦
    triangleEdgeLength_ne_zero T i (by rw [triangleEdgeLength_def, ← h, sub_self, norm_zero])
  have habR : refTriangle.points (i + 1) ≠ refTriangle.points (i + 2) := fun h ↦
    triangleEdgeLength_ne_zero refTriangle i
      (by rw [triangleEdgeLength_def, ← h, sub_self, norm_zero])
  have hlenR : triangleEdgeLength refTriangle i ≠ 0 := triangleEdgeLength_ne_zero refTriangle i
  rw [triangleEdge_def, refFacet_eq_triangleEdge_refTriangle, triangleEdge_def,
    setIntegral_segment_euclideanHausdorffMeasure_one _ _ habT,
    setIntegral_segment_euclideanHausdorffMeasure_one _ _ habR,
    ← triangleEdgeLength_def, ← triangleEdgeLength_def]
  have hseg (t : ℝ) :
      triangleChart T ((1 - t) • refTriangle.points (i + 1) + t • refTriangle.points (i + 2)) =
        (1 - t) • T.points (i + 1) + t • T.points (i + 2) := by
    simpa only [AffineMap.lineMap_apply_module, AffineEquiv.coe_toAffineMap,
      triangleChart_points] using AffineMap.apply_lineMap (triangleChart T).toAffineMap
        (refTriangle.points (i + 1)) (refTriangle.points (i + 2)) t
  simp_rw [← hseg]
  rw [smul_eq_mul, smul_eq_mul]; field_simp [hlenR]

/-- **Piola edge normal-trace integral identity**
(`\label{thm:ss-triangle-piola-identities}` (ii)):
`∫ y in triangleEdge T i, ⟪trianglePiolaPush T v_hat y, triangleNormal T i⟫_ℝ * p y ∂μHE[1] =
  Real.sign (triangleSignedArea T) *
    ∫ yhat in refFacet i, ⟪v_hat yhat, refNormal i⟫_ℝ * p (triangleChart T yhat) ∂μHE[1]`. -/
theorem setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (v_hat : Vec2 → Vec2) (p : Vec2 → ℝ) :
    ∫ y in triangleEdge T i,
        ⟪trianglePiolaPush T v_hat y, triangleNormal T i⟫_ℝ * p y ∂(μHE[1] : Measure Vec2) =
      Real.sign (triangleSignedArea T) *
        ∫ yhat in refFacet i,
          ⟪v_hat yhat, refNormal i⟫_ℝ * p (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := by
  have hlenR : triangleEdgeLength refTriangle i ≠ 0 := triangleEdgeLength_ne_zero refTriangle i
  rw [setIntegral_triangleEdge_eq_mul_refFacet T i, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_refFacet i) fun yhat _ ↦ ?_
  calc (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        (⟪trianglePiolaPush T v_hat (triangleChart T yhat), triangleNormal T i⟫_ℝ *
          p (triangleChart T yhat))
      = (triangleEdgeLength refTriangle i)⁻¹ *
          ((triangleEdgeLength T i *
            ⟪trianglePiolaPush T v_hat (triangleChart T yhat), triangleNormal T i⟫_ℝ) *
            p (triangleChart T yhat)) := by ring
    _ = (triangleEdgeLength refTriangle i)⁻¹ *
          ((Real.sign (triangleSignedArea T) *
            (triangleEdgeLength refTriangle i * ⟪v_hat yhat, refNormal i⟫_ℝ)) *
            p (triangleChart T yhat)) := by rw [edgeLength_mul_inner_triangleNormal_piolaPush]
    _ = Real.sign (triangleSignedArea T) *
          (⟪v_hat yhat, refNormal i⟫_ℝ * p (triangleChart T yhat)) := by field_simp [hlenR]

private lemma triangleEdgeLength_refTriangle_bounds (i : Fin 3) :
    1 ≤ triangleEdgeLength refTriangle i ∧ triangleEdgeLength refTriangle i ≤ Real.sqrt 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  fin_cases i
  · dsimp only [Fin.zero_eta]
    rw [triangleEdgeLength_def, show (0 : Fin 3) + 2 = 2 by decide,
      show (0 : Fin 3) + 1 = 1 by decide, refTriangle_points_two, refTriangle_points_one,
      show ‖vec2 0 1 - vec2 1 0‖ = Real.sqrt 2 by
        rw [vec2_sub, ← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]; norm_num]
    exact ⟨h1, le_rfl⟩
  · dsimp only [Fin.mk_one]
    rw [triangleEdgeLength_def, show (1 : Fin 3) + 2 = 0 by decide,
      show (1 : Fin 3) + 1 = 2 by decide, refTriangle_points_zero, refTriangle_points_two,
      show ‖vec2 0 0 - vec2 0 1‖ = 1 by
        rw [vec2_sub, ← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]; norm_num]
    exact ⟨le_rfl, h1⟩
  · dsimp only [Fin.reduceFinMk]
    rw [triangleEdgeLength_def, show (2 : Fin 3) + 2 = 1 by decide,
      show (2 : Fin 3) + 1 = 0 by decide, refTriangle_points_one, refTriangle_points_zero,
      show ‖vec2 1 0 - vec2 0 0‖ = 1 by
        rw [vec2_sub, ← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]; norm_num]
    exact ⟨le_rfl, h1⟩

private lemma two_mul_triangleArea_le_diam_sq (T : Affine.Triangle ℝ Vec2) :
    2 * triangleArea T ≤ triangleDiam T ^ 2 := by
  have h1 := triangleArea_le_sqrt_three_div_four_mul_triangleDiam_sq T
  have hsq3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith [sq_nonneg (triangleDiam T)]

private lemma det_triangleChart_symm_linear (T : Affine.Triangle ℝ Vec2) :
    LinearMap.det ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2) =
      (2 * triangleSignedArea T)⁻¹ := by
  have hmul : LinearMap.det (((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2).comp
      ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)) = 1 := by
    rw [show ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2).comp
        ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2) = LinearMap.id by ext u i; simp,
      LinearMap.det_id]
  rw [LinearMap.det_comp, det_triangleChart_linear] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma integrableOn_refOpen_of_cont {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refOpenPolyhedron : Set Vec2) volume :=
  (hf.continuousOn.integrableOn_compact isBounded_refOpenPolyhedron.isCompact_closure).mono_set
    subset_closure

private lemma setIntegral_refOpenPolyhedron_norm_trianglePiolaPull_sq_le
    {σ : ℝ} {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T)
    {v : Vec2 → Vec2} (hv : Continuous v) :
    ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖trianglePiolaPull T v xhat‖ ^ 2 ≤
      (σ ^ 2 / 2) * ∫ x in openTriangle T, ‖v x‖ ^ 2 := by
  have hA_eq := det_triangleChart_symm_linear T
  have hcont_pull : Continuous (trianglePiolaPull T v) := by
    have hfn : trianglePiolaPull T v = fun xhat ↦
        ((LinearMap.det ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ : ℝ) •
          ((triangleChart T).symm.linear.toContinuousLinearMap (v (triangleChart T xhat))) :=
      funext fun xhat ↦ by rw [trianglePiolaPull_def, piolaPushVec2_def]; congr 1
    rw [hfn]; exact (continuous_const (X := Vec2) (Y := ℝ)).smul
      ((triangleChart T).symm.linear.toContinuousLinearMap.continuous.comp
        (hv.comp (contDiff_affineEquiv (triangleChart T)).continuous))
  have hle1 : ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖trianglePiolaPull T v xhat‖ ^ 2 ≤
      ((2 * triangleArea T) ^ 2 * ‖(triangleChart T).symm.linear.toContinuousLinearMap‖ ^ 2) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖v (triangleChart T xhat)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_refOpen_of_cont (hcont_pull.norm.pow 2))
      (integrableOn_refOpen_of_cont (((hv.comp
        (contDiff_affineEquiv (triangleChart T)).continuous).norm.pow 2).const_mul _))
      refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
    have hsymm2 : (triangleChart T).symm.symm = triangleChart T := rfl
    rw [trianglePiolaPull_def, piolaPushVec2_def, hA_eq, inv_inv, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_two, ← triangleArea_def, mul_pow, hsymm2,
      mul_assoc ((2 * triangleArea T) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((triangleChart T).symm.linear.toContinuousLinearMap.le_opNorm _) 2
  have hint_nn : 0 ≤ ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖v (triangleChart T xhat)‖ ^ 2 :=
    setIntegral_nonneg refOpenPolyhedron.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hconst_le : (2 * triangleArea T) ^ 2 *
      ‖(triangleChart T).symm.linear.toContinuousLinearMap‖ ^ 2 ≤
      (σ ^ 2 / 2) * (2 * triangleArea T) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn_lhs : 0 ≤ 2 * triangleArea T * triangleDiam T ^ 2 :=
      mul_nonneg (mul_nonneg two_pos.le (triangleArea_nonneg T)) (sq_nonneg _)
    calc (2 * triangleArea T) ^ 2 * ‖(triangleChart T).symm.linear.toContinuousLinearMap‖ ^ 2
        ≤ (2 * triangleArea T * triangleDiam T ^ 2) *
            (σ / (Real.sqrt 2 * triangleDiam T)) ^ 2 :=
          mul_le_mul (by nlinarith [triangleArea_nonneg T, two_mul_triangleArea_le_diam_sq T])
            (pow_le_pow_left₀ (norm_nonneg _) hreg.opNorm_triangleChart_symm_linear_le 2)
            (sq_nonneg _) hnn_lhs
      _ = (σ ^ 2 / 2) * (2 * triangleArea T) := by
          rw [div_pow, mul_pow, hsq2]; field_simp [(triangleDiam_pos T).ne']
  rw [setIntegral_openTriangle_eq_mul_ref T]
  exact hle1.trans ((mul_le_mul_of_nonneg_right hconst_le hint_nn).trans_eq (mul_assoc _ _ _))

private lemma const_one_mem_polyFunSubmodule (k : ℕ) :
    (fun _ : Vec2 ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule Vec2 k :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), fun _ ↦ by simp⟩

/-- **Physical-triangle $\mathrm{RT}_k$ normal-trace inverse bound**
(`\label{thm:ss-triangle-rt-bounds}` (i)):
for any `k : ℕ` and shape-regularity parameter `σ > 0`, there exists `C > 0` such that on every
`σ`-shape-regular triangle `T`, every `v ∈ physicalRTSpace k`, and every edge `i : Fin 3`,
`∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ ^ 2 ∂μHE[1] ≤
  (C ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖v x‖ ^ 2`. -/
theorem exists_triangle_rt_normal_trace_bound (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ (i : Fin 3) (v : Vec2 → Vec2), v ∈ physicalRTSpace k →
        ∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) ≤
          (C ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖v x‖ ^ 2 := by
  obtain ⟨C_ref, hC_ref, href⟩ := exists_ref_rt_normal_trace_bound k
  let C : ℝ := C_ref * (σ / 2) * Real.sqrt (σ * Real.sqrt 2)
  refine ⟨C, by positivity, fun {T} hreg i v hv ↦ ?_⟩
  let v_hat := trianglePiolaPull T v
  have hv_hat : v_hat ∈ physicalRTSpace k := trianglePiolaPull_mem_physicalRTSpace_iff.mpr hv
  have hv_eq : trianglePiolaPush T v_hat = v := trianglePiolaPush_trianglePiolaPull T v
  have hlenT_ne := (triangleEdgeLength_pos T i).ne'
  have hlenR_ne := (triangleEdgeLength_pos refTriangle i).ne'
  have hedge_eq :
      ∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) =
      (triangleEdgeLength refTriangle i / triangleEdgeLength T i) *
        ∫ yhat in refFacet i, ⟪v_hat yhat, refNormal i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) := by
    rw [← hv_eq, setIntegral_triangleEdge_eq_mul_refFacet T i, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_refFacet i) fun yhat _ ↦ ?_
    have hsq := congrArg (· ^ 2) (edgeLength_mul_inner_triangleNormal_piolaPush T i v_hat yhat)
    have hsign_sq : Real.sign (triangleSignedArea T) ^ 2 = 1 := by
      rw [← sq_abs, abs_sign_triangleSignedArea T, one_pow]
    rw [mul_pow, mul_pow, hsign_sq, one_mul] at hsq
    have hdiv : ⟪trianglePiolaPush T v_hat (triangleChart T yhat), triangleNormal T i⟫_ℝ ^ 2 =
        (triangleEdgeLength refTriangle i ^ 2 * ⟪v_hat yhat, refNormal i⟫_ℝ ^ 2) /
          triangleEdgeLength T i ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hlenT_ne) (by linarith)
    rw [hdiv]; field_simp [hlenT_ne, hlenR_ne]
  have hratio_le : triangleEdgeLength refTriangle i / triangleEdgeLength T i ≤
      (σ * Real.sqrt 2 / 2) / triangleDiam T := by
    calc triangleEdgeLength refTriangle i / triangleEdgeLength T i
        ≤ Real.sqrt 2 / ((2 / σ) * triangleDiam T) :=
          div_le_div₀ (by positivity) (triangleEdgeLength_refTriangle_bounds i).2
            (by have := triangleDiam_pos T; positivity)
            (hreg.two_div_mul_triangleDiam_le_edgeLength i)
      _ = (σ * Real.sqrt 2 / 2) / triangleDiam T := by
          field_simp [hσ.ne', (triangleDiam_pos T).ne']
  have hvol := setIntegral_refOpenPolyhedron_norm_trianglePiolaPull_sq_le hreg
    (contDiff_of_mem_physicalRTSpace hv).continuous
  have hcoeff_nn : 0 ≤ (σ * Real.sqrt 2 / 2) / triangleDiam T := by
    have := triangleDiam_pos T; positivity
  calc ∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2)
      = (triangleEdgeLength refTriangle i / triangleEdgeLength T i) *
          ∫ yhat in refFacet i, ⟪v_hat yhat, refNormal i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) :=
        hedge_eq
    _ ≤ ((σ * Real.sqrt 2 / 2) / triangleDiam T) *
          (C_ref ^ 2 * ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖v_hat xhat‖ ^ 2) :=
        mul_le_mul hratio_le (href i v_hat hv_hat)
          (setIntegral_nonneg (measurableSet_refFacet i) fun _ _ ↦ sq_nonneg _) hcoeff_nn
    _ ≤ ((σ * Real.sqrt 2 / 2) / triangleDiam T) *
          (C_ref ^ 2 * ((σ ^ 2 / 2) * ∫ x in openTriangle T, ‖v x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)) hcoeff_nn
    _ = (C ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖v x‖ ^ 2 := by
        dsimp only [C]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma physical_edge_moment_pullback {k : ℕ} {T : Affine.Triangle ℝ Vec2}
    {v : Vec2 → Vec2} {M : Fin 3 → ℝ} (hM_nn : ∀ i, 0 ≤ M i)
    (hM_edge : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      |∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2)| ≤
        M i * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2)))
    (i : Fin 3) {q_hat : Vec2 → ℝ} (hq_hat : q_hat ∈ Module.polyFunSubmodule Vec2 k) :
    |∫ yhat in refFacet i, ⟪trianglePiolaPull T v yhat, refNormal i⟫_ℝ * q_hat yhat
        ∂(μHE[1] : Measure Vec2)| ≤
      (Real.sqrt (triangleDiam T) * M i) *
        Real.sqrt (∫ yhat in refFacet i, (q_hat yhat) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
  let q : Vec2 → ℝ := q_hat ∘ (triangleChart T).symm
  have heq_int : |∫ yhat in refFacet i, ⟪trianglePiolaPull T v yhat, refNormal i⟫_ℝ * q_hat yhat
        ∂(μHE[1] : Measure Vec2)| =
      |∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2)| := by
    conv_rhs => rw [← trianglePiolaPush_trianglePiolaPull T v]
    rw [setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush, abs_mul,
      abs_sign_triangleSignedArea T, one_mul]
    simp_rw [q, Function.comp_apply, AffineEquiv.symm_apply_apply]
  have hq_norm : Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2)) =
      Real.sqrt (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        Real.sqrt (∫ yhat in refFacet i, (q_hat yhat) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
    rw [setIntegral_triangleEdge_eq_mul_refFacet T i,
      Real.sqrt_mul (div_nonneg (triangleEdgeLength_pos T i).le
        (triangleEdgeLength_pos refTriangle i).le)]
    simp_rw [q, Function.comp_apply, AffineEquiv.symm_apply_apply]
  have hlen_ratio : Real.sqrt (triangleEdgeLength T i / triangleEdgeLength refTriangle i) ≤
      Real.sqrt (triangleDiam T) :=
    Real.sqrt_le_sqrt ((div_le_self (triangleEdgeLength_pos T i).le
      (triangleEdgeLength_refTriangle_bounds i).1).trans (triangleEdgeLength_le_triangleDiam T i))
  have := hM_nn i
  calc |∫ yhat in refFacet i, ⟪trianglePiolaPull T v yhat, refNormal i⟫_ℝ * q_hat yhat
          ∂(μHE[1] : Measure Vec2)|
      = |∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2)| :=
        heq_int
    _ ≤ M i * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2)) :=
        hM_edge i q (comp_affineEquiv_mem_polyFunSubmodule hq_hat (triangleChart T).symm)
    _ = (Real.sqrt (triangleEdgeLength T i / triangleEdgeLength refTriangle i) * M i) *
          Real.sqrt (∫ yhat in refFacet i, (q_hat yhat) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
        rw [hq_norm]; ring
    _ ≤ (Real.sqrt (triangleDiam T) * M i) *
          Real.sqrt (∫ yhat in refFacet i, (q_hat yhat) ^ 2 ∂(μHE[1] : Measure Vec2)) := by gcongr

private lemma adjoint_chart_comp_mem_physicalBDMSpace {k : ℕ} (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    {r : Vec2 → Vec2} (hr : r ∈ physicalBDMSpace k) :
    (fun x ↦ Φ.linear.toContinuousLinearMap.adjoint (r (Φ x))) ∈ physicalBDMSpace k := by
  let Aadj := Φ.linear.toContinuousLinearMap.adjoint
  rcases mem_physicalBDMSpace_iff.mp hr with ⟨hr₀, hr₁⟩
  have hc₀ := comp_affineEquiv_mem_polyFunSubmodule hr₀ Φ
  have hc₁ := comp_affineEquiv_mem_polyFunSubmodule hr₁ Φ
  have hcoord (j : Fin 2) : (fun x ↦ Aadj (r (Φ x)) j) =
      (Aadj (vec2 1 0) j) • (fun x ↦ r (Φ x) 0) +
        (Aadj (vec2 0 1) j) • (fun x ↦ r (Φ x) 1) := by
    ext x
    have hv : r (Φ x) = r (Φ x) 0 • vec2 1 0 + r (Φ x) 1 • vec2 0 1 := by
      ext l; fin_cases l <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  exact mem_physicalBDMSpace_iff.mpr ⟨
    hcoord 0 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hc₀) (Submodule.smul_mem _ _ hc₁),
    hcoord 1 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hc₀) (Submodule.smul_mem _ _ hc₁)⟩

private lemma physical_interior_moment_pullback {k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T)
    {v : Vec2 → Vec2} {M_int : ℝ} (hM_int_nn : 0 ≤ M_int)
    (hM_int : 1 ≤ k → ∀ (r : Vec2 → Vec2), r ∈ physicalBDMSpace (k - 1) →
      |∫ x in openTriangle T, ⟪v x, r x⟫_ℝ| ≤
        M_int * Real.sqrt (∫ x in openTriangle T, ‖r x‖ ^ 2))
    {r_hat : Vec2 → Vec2} (hr_hat : r_hat ∈ physicalBDMSpace (k - 1)) :
    |∫ xhat in (refOpenPolyhedron : Set Vec2), ⟪trianglePiolaPull T v xhat, r_hat xhat⟫_ℝ| ≤
      ((σ / Real.sqrt 2) * M_int) *
        Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r_hat xhat‖ ^ 2) := by
  let BinvAdj := (triangleChart T).symm.linear.toContinuousLinearMap.adjoint
  let r : Vec2 → Vec2 := fun x ↦ BinvAdj (r_hat ((triangleChart T).symm x))
  have hr : r ∈ physicalBDMSpace (k - 1) :=
    adjoint_chart_comp_mem_physicalBDMSpace (triangleChart T).symm hr_hat
  have heq_int : |∫ xhat in (refOpenPolyhedron : Set Vec2),
        ⟪trianglePiolaPull T v xhat, r_hat xhat⟫_ℝ| =
      |∫ x in openTriangle T, ⟪v x, r x⟫_ℝ| := by
    conv_rhs => rw [← trianglePiolaPush_trianglePiolaPull T v,
      setIntegral_openTriangle_inner_trianglePiolaPush]
    have hcongr : ∀ xhat : Vec2,
        (triangleChart T).linear.toContinuousLinearMap.adjoint (r (triangleChart T xhat)) =
          r_hat xhat := fun xhat ↦ by
      dsimp only [r, BinvAdj]; rw [AffineEquiv.symm_apply_apply]
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      congr 1; ext j; simp
    simp_rw [hcongr]; rw [abs_mul, abs_sign_triangleSignedArea T, one_mul]
  have hint_le : ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r (triangleChart T xhat)‖ ^ 2 ≤
      ‖BinvAdj‖ ^ 2 * ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r_hat xhat‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_refOpen_of_cont (((contDiff_of_mem_physicalBDMSpace hr).continuous.comp
        (contDiff_affineEquiv (triangleChart T)).continuous).norm.pow 2))
      (integrableOn_refOpen_of_cont
        ((contDiff_of_mem_physicalBDMSpace hr_hat).continuous.norm.pow 2 |>.const_mul _))
      refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
    dsimp only [r]; rw [AffineEquiv.symm_apply_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (BinvAdj.le_opNorm _) 2
  have hBinvAdj_norm : ‖BinvAdj‖ ≤ σ / (Real.sqrt 2 * triangleDiam T) := by
    dsimp only [BinvAdj]; rw [ContinuousLinearMap.adjoint.norm_map]
    exact hreg.opNorm_triangleChart_symm_linear_le
  have harea_pos : 0 < 2 * triangleArea T := mul_pos two_pos (triangleArea_pos T)
  have hdiam_pos := triangleDiam_pos T
  have harea_sqrt : Real.sqrt (2 * triangleArea T) ≤ triangleDiam T := by
    rw [← Real.sqrt_sq hdiam_pos.le]; exact Real.sqrt_le_sqrt (two_mul_triangleArea_le_diam_sq T)
  have hr_norm : Real.sqrt (∫ x in openTriangle T, ‖r x‖ ^ 2) ≤
      (σ / Real.sqrt 2) *
        Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r_hat xhat‖ ^ 2) := by
    rw [setIntegral_openTriangle_eq_mul_ref T, Real.sqrt_mul harea_pos.le]
    have hsqrt_le : Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2),
          ‖r (triangleChart T xhat)‖ ^ 2) ≤
        ‖BinvAdj‖ * Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r_hat xhat‖ ^ 2) :=
      (Real.sqrt_le_sqrt hint_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])
    calc Real.sqrt (2 * triangleArea T) *
          Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r (triangleChart T xhat)‖ ^ 2)
        ≤ triangleDiam T * ((σ / (Real.sqrt 2 * triangleDiam T)) *
            Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r_hat xhat‖ ^ 2)) :=
          mul_le_mul harea_sqrt (hsqrt_le.trans (mul_le_mul_of_nonneg_right hBinvAdj_norm
            (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _) hdiam_pos.le
      _ = (σ / Real.sqrt 2) *
            Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖r_hat xhat‖ ^ 2) := by
          field_simp [hdiam_pos.ne']
  rw [heq_int]
  exact (hM_int hk r hr).trans ((mul_le_mul_of_nonneg_left hr_norm hM_int_nn).trans_eq (by ring))

private lemma physical_rt_l2_push_scale_le {σ : ℝ} (hσ : 0 < σ)
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T) :
    Real.sqrt (2 * triangleArea T) *
      ((2 * triangleArea T)⁻¹ * ‖(triangleChart T).linear.toContinuousLinearMap‖) ≤
      Real.sqrt σ := by
  have harea_pos : 0 < 2 * triangleArea T := mul_pos two_pos (triangleArea_pos T)
  have hsqrt_lo :
      Real.sqrt 2 * triangleDiam T / Real.sqrt σ ≤ Real.sqrt (2 * triangleArea T) := by
    have h1 := Real.sqrt_le_sqrt (show 2 * triangleDiam T ^ 2 / σ ≤ 2 * triangleArea T by
      have hda := hreg.triangleDiam_sq_div_le_triangleArea
      have h2 : 2 * (triangleDiam T ^ 2 / σ) ≤ 2 * triangleArea T := by linarith
      rwa [← mul_div_assoc] at h2)
    rwa [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (triangleDiam_pos T).le] at h1
  have hsq_eq : Real.sqrt (2 * triangleArea T) * (2 * triangleArea T)⁻¹ =
      (Real.sqrt (2 * triangleArea T))⁻¹ := by
    have h1 : Real.sqrt (2 * triangleArea T) * (Real.sqrt (2 * triangleArea T) ^ 2)⁻¹ =
        (Real.sqrt (2 * triangleArea T))⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr harea_pos).ne']
    rwa [Real.sq_sqrt harea_pos.le] at h1
  calc Real.sqrt (2 * triangleArea T) *
        ((2 * triangleArea T)⁻¹ * ‖(triangleChart T).linear.toContinuousLinearMap‖)
      = (Real.sqrt (2 * triangleArea T))⁻¹ * ‖(triangleChart T).linear.toContinuousLinearMap‖ := by
          rw [← mul_assoc, hsq_eq]
    _ ≤ (Real.sqrt 2 * triangleDiam T / Real.sqrt σ)⁻¹ * (Real.sqrt 2 * triangleDiam T) :=
        mul_le_mul (inv_anti₀ (by have := triangleDiam_pos T; positivity) hsqrt_lo)
          (opNorm_triangleChart_linear_le T) (norm_nonneg _)
          (inv_nonneg.mpr (by have := triangleDiam_pos T; positivity))
    _ = Real.sqrt σ := by
        field_simp [(triangleDiam_pos T).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
          (Real.sqrt_pos.mpr hσ).ne']

private lemma physical_rt_l2_push_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T)
    {v : Vec2 → Vec2} (hv : v ∈ physicalRTSpace k) :
    Real.sqrt (∫ x in openTriangle T, ‖v x‖ ^ 2) ≤
      Real.sqrt σ * Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2),
        ‖trianglePiolaPull T v xhat‖ ^ 2) := by
  let v_hat := trianglePiolaPull T v
  have hv_hat : v_hat ∈ physicalRTSpace k := trianglePiolaPull_mem_physicalRTSpace_iff.mpr hv
  have hv_eq : trianglePiolaPush T v_hat = v := trianglePiolaPush_trianglePiolaPull T v
  have harea_pos : 0 < 2 * triangleArea T := mul_pos two_pos (triangleArea_pos T)
  let B := (triangleChart T).linear.toContinuousLinearMap
  have hint_le : ∫ xhat in (refOpenPolyhedron : Set Vec2),
        ‖trianglePiolaPush T v_hat (triangleChart T xhat)‖ ^ 2 ≤
      ((2 * triangleArea T)⁻¹ * ‖B‖) ^ 2 *
        ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖v_hat xhat‖ ^ 2 := by
    have hcont1 :
        Continuous (fun xhat ↦ ‖trianglePiolaPush T v_hat (triangleChart T xhat)‖ ^ 2) := by
      simp_rw [hv_eq]
      exact ((contDiff_of_mem_physicalRTSpace hv).continuous.comp
        (contDiff_affineEquiv (triangleChart T)).continuous).norm.pow 2
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_refOpen_of_cont hcont1)
      (integrableOn_refOpen_of_cont
        ((contDiff_of_mem_physicalRTSpace hv_hat).continuous.norm.pow 2 |>.const_mul _))
      refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
    rw [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply,
      det_triangleChart_linear, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_two,
      ← triangleArea_def, mul_pow, mul_pow, mul_assoc ((2 * triangleArea T)⁻¹ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (v_hat xhat)) 2
  have hsqrt_le : Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2),
        ‖trianglePiolaPush T v_hat (triangleChart T xhat)‖ ^ 2) ≤
      ((2 * triangleArea T)⁻¹ * ‖B‖) *
        Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖v_hat xhat‖ ^ 2) :=
    (Real.sqrt_le_sqrt hint_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  conv_lhs => rw [← hv_eq]
  rw [setIntegral_openTriangle_eq_mul_ref T, Real.sqrt_mul harea_pos.le]
  exact ((mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (physical_rt_l2_push_scale_le hσ hreg) (Real.sqrt_nonneg _))

/-- **Physical-triangle Brezzi–Fortin dual test bound**
(`\label{thm:ss-triangle-rt-bounds}` (ii)):
for any `k : ℕ` and `σ > 0`, there exists `C > 0` such that on every `σ`-shape-regular triangle
`T`, any `v ∈ physicalRTSpace k` whose edge normal-trace moments against `Module.polyFunSubmodule
Vec2 k` are bounded by `M i` and (when `1 ≤ k`) whose interior `L^2(T)` moments against
`physicalBDMSpace (k - 1)` are bounded by `M_int` satisfies
`Real.sqrt (∫ x in openTriangle T, ‖v x‖ ^ 2) ≤
  C * (Real.sqrt (triangleDiam T) * (∑ i : Fin 3, M i) + if 1 ≤ k then M_int else 0)`. -/
theorem exists_triangle_brezziFortin_dual_bound (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ (v : Vec2 → Vec2), v ∈ physicalRTSpace k →
        ∀ (M : Fin 3 → ℝ) (M_int : ℝ),
          (∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
            |∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2)| ≤
              M i * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2))) →
          (1 ≤ k → ∀ (r : Vec2 → Vec2), r ∈ physicalBDMSpace (k - 1) →
            |∫ x in openTriangle T, ⟪v x, r x⟫_ℝ| ≤
              M_int * Real.sqrt (∫ x in openTriangle T, ‖r x‖ ^ 2)) →
          Real.sqrt (∫ x in openTriangle T, ‖v x‖ ^ 2) ≤
            C * (Real.sqrt (triangleDiam T) * (∑ i : Fin 3, M i) +
              if 1 ≤ k then M_int else 0) := by
  obtain ⟨C_ref, hC_ref, href⟩ := exists_ref_brezziFortin_dual_bound k
  let C : ℝ := C_ref * Real.sqrt σ * max 1 (σ / Real.sqrt 2)
  refine ⟨C, by positivity, fun {T} hreg v hv M M_int hM_edge hM_int ↦ ?_⟩
  have hM_nn : ∀ i : Fin 3, 0 ≤ M i := fun i ↦ by
    have hpos_int : 0 < Real.sqrt (∫ y in triangleEdge T i, (1 : ℝ) ^ 2
        ∂(μHE[1] : Measure Vec2)) := by
      rw [Real.sqrt_pos, one_pow, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, euclideanHausdorffMeasure_one_triangleEdge,
        ENNReal.toReal_ofReal (triangleEdgeLength_pos T i).le]
      exact triangleEdgeLength_pos T i
    exact nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hM_edge i _ (const_one_mem_polyFunSubmodule k))) hpos_int
  have hM_int_nn : 1 ≤ k → 0 ≤ M_int := fun hk ↦ by
    have hpos_int : 0 < Real.sqrt (∫ x in openTriangle T, ‖vec2 1 0‖ ^ 2) := by
      rw [Real.sqrt_pos, setIntegral_const, smul_eq_mul, Measure.real, volume_openTriangle,
        ENNReal.toReal_ofReal (triangleArea_nonneg T)]
      exact mul_pos (triangleArea_pos T) (by rw [norm_vec2_sq]; norm_num)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM_int hk _ (mem_physicalBDMSpace_iff.mpr
      ⟨const_one_mem_polyFunSubmodule (k - 1), Submodule.zero_mem _⟩))) hpos_int
  have href_bd := href (trianglePiolaPull T v) (trianglePiolaPull_mem_physicalRTSpace_iff.mpr hv)
    (fun i ↦ Real.sqrt (triangleDiam T) * M i) ((σ / Real.sqrt 2) * M_int)
    (fun i _ hq ↦ physical_edge_moment_pullback hM_nn hM_edge i hq)
    (fun hk _ hr ↦ physical_interior_moment_pullback hk hreg (hM_int_nn hk) hM_int hr)
  have hsum_bd : (∑ i : Fin 3, Real.sqrt (triangleDiam T) * M i) +
      (if 1 ≤ k then (σ / Real.sqrt 2) * M_int else 0) ≤
      max 1 (σ / Real.sqrt 2) *
        (Real.sqrt (triangleDiam T) * (∑ i : Fin 3, M i) + if 1 ≤ k then M_int else 0) := by
    rw [← Finset.mul_sum]
    set S_edge := Real.sqrt (triangleDiam T) * ∑ i : Fin 3, M i
    have hS_nn : 0 ≤ S_edge :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ ↦ hM_nn i)
    split_ifs with hk
    · have := hM_int_nn hk
      calc S_edge + (σ / Real.sqrt 2) * M_int
          ≤ max 1 (σ / Real.sqrt 2) * S_edge + max 1 (σ / Real.sqrt 2) * M_int :=
            add_le_add (le_mul_of_one_le_left hS_nn (le_max_left 1 _))
              (mul_le_mul_of_nonneg_right (le_max_right 1 _) this)
        _ = max 1 (σ / Real.sqrt 2) * (S_edge + M_int) := (mul_add _ _ _).symm
    · simp only [add_zero]; exact le_mul_of_one_le_left hS_nn (le_max_left 1 _)
  calc Real.sqrt (∫ x in openTriangle T, ‖v x‖ ^ 2)
      ≤ Real.sqrt σ * Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2),
          ‖trianglePiolaPull T v xhat‖ ^ 2) := physical_rt_l2_push_le hσ hreg hv
    _ ≤ Real.sqrt σ * (C_ref * ((∑ i : Fin 3, Real.sqrt (triangleDiam T) * M i) +
          if 1 ≤ k then (σ / Real.sqrt 2) * M_int else 0)) :=
        mul_le_mul_of_nonneg_left href_bd (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt σ * (C_ref * (max 1 (σ / Real.sqrt 2) *
          (Real.sqrt (triangleDiam T) * (∑ i : Fin 3, M i) +
            if 1 ≤ k then M_int else 0))) := by gcongr
    _ = C * (Real.sqrt (triangleDiam T) * (∑ i : Fin 3, M i) +
          if 1 ≤ k then M_int else 0) := by dsimp only [C]; ring

end TrianglePiola

/-! ### 2. Local Piola Brezzi–Fortin Raviart–Thomas Interpolant (`localRTInterpL`) -/

section LocalRTInterp

private lemma inner_vec2_left (a₀ a₁ : ℝ) (u : Vec2) :
    ⟪vec2 a₀ a₁, u⟫_ℝ = a₀ * u 0 + a₁ * u 1 := by
  conv_lhs => rw [← vec2_eta u, inner_vec2]

private lemma triangleChart_preimage_openTriangle (T : Affine.Triangle ℝ Vec2) :
    (refOpenPolyhedron : Set Vec2) = (triangleChart T) ⁻¹' (openTriangleOpens T : Set Vec2) := by
  change (refOpenPolyhedron : Set Vec2) = (triangleChart T) ⁻¹' (openTriangle T)
  rw [← triangleChart_image_refOpenPolyhedron T,
    Set.preimage_image_eq _ (triangleChart T).injective]

private lemma isBounded_openPolyhedron_triangle (T : Affine.Triangle ℝ Vec2) :
    IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) := by
  rw [← openTriangle_eq_openPolyhedron]; exact isBounded_openTriangle T

private def openTriangleW1pToPolyhedronL (T : Affine.Triangle ℝ Vec2) :
    TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      TauCeti.W1p volume (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T)) 2 :=
  compAffineEquivWkpL (AffineEquiv.refl ℝ Vec2)
    (by simp [openTriangle_eq_openPolyhedron T]) 1

/-- Sobolev `H^1(T)` trace operator onto the `i`-th physical edge `triangleEdge T i`. -/
def triangleFacetTrace (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
      rw [one_smul, finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge])).comp
    ((TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_triangle T) i).comp (openTriangleW1pToPolyhedronL T))

private lemma triangleFacetTrace_ae_eq_of_continuousOn (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {w : TauCeti.W1p volume (openTriangleOpens T) 2} {f : Vec2 → ℝ}
    (hf : ContinuousOn f (closure (openTriangle T)))
    (hw : TauCeti.W1p.value w =ᵐ[volume.restrict (openTriangle T)] f) :
    triangleFacetTrace T i w =ᵐ[(μHE[1] : Measure Vec2).restrict (triangleEdge T i)] f := by
  have hcl : ContinuousOn f
      (closure (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))) := by
    rwa [← openTriangle_eq_openPolyhedron]
  have hval : TauCeti.W1p.value (openTriangleW1pToPolyhedronL T w) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))] f := by
    have h1 := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2)
      (by simp [openTriangle_eq_openPolyhedron T] :
        (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) : Set Vec2) =
          (AffineEquiv.refl ℝ Vec2) ⁻¹' (openTriangleOpens T : Set Vec2)) 1 w
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one w] at h1
    simp only [AffineEquiv.refl_apply] at h1
    change TauCeti.W1p.value (openTriangleW1pToPolyhedronL T w) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))]
      TauCeti.W1p.value w at h1
    rw [← openTriangle_eq_openPolyhedron] at h1 ⊢; exact h1.trans hw
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (isBounded_openPolyhedron_triangle T) i hcl hval
  have hlp := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top
    (by rw [one_smul, finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge])
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_triangle T) i (openTriangleW1pToPolyhedronL T w))
  exact hlp.trans (by
    simpa only [finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge] using htr)

private lemma denseRange_restrictL_ofTestFunctionₗ_openTriangle (T : Affine.Triangle ℝ Vec2) :
    DenseRange (fun φ : 𝓓((⊤ : Opens Vec2), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  have heq1 : (openTriangleOpens T : Set Vec2) = (AffineEquiv.refl ℝ Vec2) ⁻¹'
      (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) : Set Vec2) := by
    simp [openTriangle_eq_openPolyhedron T]
  let e : TauCeti.W1p volume
      (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T)) 2 →L[ℝ]
      TauCeti.W1p volume (openTriangleOpens T) 2 :=
    compAffineEquivWkpL (AffineEquiv.refl ℝ Vec2) heq1 1
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2)
    ENNReal.ofNat_ne_top (isBounded_openPolyhedron_triangle T)
  have hcomp : (fun φ : 𝓓((⊤ : Opens Vec2), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      e ∘ (fun φ : 𝓓((⊤ : Opens Vec2), ℝ) ↦
        TauCeti.W1p.restrictL (le_top :
          TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
    ext1 φ; refine TauCeti.W1p.ext_value (Lp.ext ?_)
    let u_φ : TauCeti.W1p volume
        (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T)) 2 :=
      TauCeti.W1p.restrictL (le_top :
        TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have h1 := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : openTriangleOpens T ≤ ⊤) φ
    have h2 := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2) heq1 1 u_φ
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one u_φ] at h2
    simp only [AffineEquiv.refl_apply] at h2
    have h3₀ := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) ≤ ⊤) φ
    have h3 : ∀ᵐ x ∂volume.restrict (openTriangle T),
        (TauCeti.W1p.value u_φ : Vec2 → ℝ) x = φ x := by
      have h3' : ∀ᵐ x ∂volume.restrict
          (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)),
          (TauCeti.W1p.value u_φ : Vec2 → ℝ) x = φ x := h3₀
      rwa [← openTriangle_eq_openPolyhedron] at h3'
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans hx3).symm
  have he_surj : Function.Surjective e := fun v ↦ by
    have heq2 : (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) : Set Vec2) =
        (AffineEquiv.refl ℝ Vec2) ⁻¹' (openTriangleOpens T : Set Vec2) := by
      simp [openTriangle_eq_openPolyhedron T]
    refine ⟨openTriangleW1pToPolyhedronL T v, TauCeti.W1p.ext_value (Lp.ext ?_)⟩
    have ha := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2) heq1 1
      (openTriangleW1pToPolyhedronL T v)
    have hb := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2) heq2 1 v
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one (openTriangleW1pToPolyhedronL T v)] at ha
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one v] at hb
    simp only [AffineEquiv.refl_apply] at ha hb
    change TauCeti.W1p.value (openTriangleW1pToPolyhedronL T v) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))]
      TauCeti.W1p.value v at hb
    rw [← openTriangle_eq_openPolyhedron] at hb
    exact ha.trans hb
  rw [hcomp]; exact he_surj.denseRange.comp hd e.continuous

private lemma memLp_of_continuous_of_isCompact {K : Set Vec2} (hK : IsCompact K)
    {μ : Measure Vec2} [IsFiniteMeasure (μ.restrict K)] {g : Vec2 → ℝ} (hg : Continuous g) :
    MemLp g 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hx ↦ hC x hx))

private lemma isCompact_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsCompact (triangleEdge T i) := by
  rw [triangleEdge_def, segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private instance instIsFiniteMeasureTriangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_triangleEdge]
      exact ENNReal.ofReal_lt_top⟩

private instance instIsFiniteMeasureRefFacet' (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩

private lemma memLp_triangleEdge_of_continuous (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {g : Vec2 → ℝ} (hg : Continuous g) :
    MemLp g 2 ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  memLp_of_continuous_of_isCompact (isCompact_triangleEdge T i) hg

private lemma memLp_refFacet_of_continuous (i : Fin 3) {g : Vec2 → ℝ} (hg : Continuous g) :
    MemLp g 2 ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
  memLp_of_continuous_of_isCompact (isCompact_refFacet i) hg

private lemma integrable_lp_mul_of_memLp {μ : Measure Vec2} (f : Lp ℝ 2 μ) {g : Vec2 → ℝ}
    (hg : MemLp g 2 μ) : Integrable (fun y ↦ f y * g y) μ :=
  (Lp.memLp f).integrable_mul hg

private lemma continuous_lp_mul_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Vec2} (L : X →L[ℝ] Lp ℝ 2 μ) {g : Vec2 → ℝ} (hg : MemLp g 2 μ) :
    Continuous (fun u : X ↦ ∫ y, (L u : Vec2 → ℝ) y * g y ∂μ) := by
  have heq : (fun u : X ↦ ∫ y, (L u : Vec2 → ℝ) y * g y ∂μ) =
      fun u : X ↦ inner ℝ (hg.toLp g) (L u) := by
    ext u; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with y hy; rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]; exact continuous_const.inner L.continuous

private lemma qmp_triangleChart_restrict (T : Affine.Triangle ℝ Vec2) :
    QuasiMeasurePreserving (triangleChart T)
      (volume.restrict (refOpenPolyhedron : Set Vec2))
      (volume.restrict (openTriangle T)) := by
  have hmeas := (contDiff_affineEquiv (triangleChart T)).continuous.measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.restrict_apply hs] at h0
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hs.preimage hmeas)]
  have himg : (triangleChart T) ⁻¹' s ∩ (refOpenPolyhedron : Set Vec2) ⊆
      (triangleChart T) ⁻¹' (s ∩ openTriangle T) := by
    intro xhat ⟨hxs, hx_open⟩
    refine ⟨hxs, ?_⟩
    rw [triangleChart_preimage_openTriangle] at hx_open; exact hx_open
  have heq_img : (triangleChart T) '' ((triangleChart T) ⁻¹' (s ∩ openTriangle T)) =
      s ∩ openTriangle T :=
    Set.image_preimage_eq _ (triangleChart T).surjective
  have hpre0 : volume ((triangleChart T) ⁻¹' (s ∩ openTriangle T)) = 0 := by
    have hvol0 : ∫⁻ _ in (triangleChart T) '' ((triangleChart T) ⁻¹' (s ∩ openTriangle T)),
        (1 : ℝ≥0∞) = 0 := by
      rw [setLIntegral_one, heq_img]; exact h0
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      ((hs.inter (isOpen_openTriangle T).measurableSet).preimage hmeas)
      (fun xhat _ ↦ hasFDerivWithinAt_affineEquiv (triangleChart T) _ xhat)
      (triangleChart T).injective.injOn] at hvol0
    simp only [mul_one] at hvol0
    have hdet_ne :
        ENNReal.ofReal |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| ≠ 0 := by
      rw [abs_det_triangleChart_linear, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos two_pos (triangleArea_pos T)
    rw [setLIntegral_const, mul_eq_zero] at hvol0
    exact hvol0.resolve_left hdet_ne
  exact measure_mono_null himg hpre0

private def pullCoordW1pL (T : Affine.Triangle ℝ Vec2) :
    TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      TauCeti.W1p volume refOpenPolyhedron 2 :=
  compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) 1

private lemma setIntegral_triangleEdge_triangleFacetTrace_mul_eq_ref
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (w : TauCeti.W1p volume (openTriangleOpens T) 2) {g : Vec2 → ℝ} (hg : Continuous g) :
    ∫ y in triangleEdge T i, triangleFacetTrace T i w y * g y ∂(μHE[1] : Measure Vec2) =
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ∫ yhat in refFacet i,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              isBounded_refOpenPolyhedron i (pullCoordW1pL T w) yhat *
            g (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := by
  have hmeas_eq : (μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i) =
      (μHE[1] : Measure Vec2).restrict (refFacet i) := measure_polyhedronFacet_eq_refFacet i
  let T_ref : TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
    (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by rw [one_smul, hmeas_eq])).comp
      ((TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        isBounded_refOpenPolyhedron i).comp (pullCoordW1pL T))
  have hT_ref_ae : ∀ u, T_ref u =ᵐ[(μHE[1] : Measure Vec2).restrict (refFacet i)]
      TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        isBounded_refOpenPolyhedron i (pullCoordW1pL T u) := fun u ↦
    Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top
      (by rw [one_smul, hmeas_eq])
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        isBounded_refOpenPolyhedron i (pullCoordW1pL T u))
  have hrhs_eq : ∀ u, ∫ yhat in refFacet i, T_ref u yhat * g (triangleChart T yhat)
        ∂(μHE[1] : Measure Vec2) =
      ∫ yhat in refFacet i,
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (pullCoordW1pL T u) yhat *
          g (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := fun u ↦ by
    refine integral_congr_ae ?_; filter_upwards [hT_ref_ae u] with yhat hy; rw [hy]
  rw [← hrhs_eq w]
  have hcont₁ : Continuous (fun u : TauCeti.W1p volume (openTriangleOpens T) 2 ↦
      ∫ y in triangleEdge T i, triangleFacetTrace T i u y * g y ∂(μHE[1] : Measure Vec2)) :=
    continuous_lp_mul_integral (μ := (μHE[1] : Measure Vec2).restrict (triangleEdge T i))
      (triangleFacetTrace T i) (memLp_triangleEdge_of_continuous T i hg)
  have hcont₂ : Continuous (fun u : TauCeti.W1p volume (openTriangleOpens T) 2 ↦
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ∫ yhat in refFacet i, T_ref u yhat * g (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2)) :=
    continuous_const.mul (continuous_lp_mul_integral
      (μ := (μHE[1] : Measure Vec2).restrict (refFacet i)) T_ref
      (memLp_refFacet_of_continuous i
        (hg.comp (contDiff_affineEquiv (triangleChart T)).continuous)))
  have h_ind : ∀ u : TauCeti.W1p volume (openTriangleOpens T) 2,
      ∫ y in triangleEdge T i, triangleFacetTrace T i u y * g y ∂(μHE[1] : Measure Vec2) =
        (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
          ∫ yhat in refFacet i, T_ref u yhat * g (triangleChart T yhat)
            ∂(μHE[1] : Measure Vec2) := fun u ↦ by
    refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openTriangle T) u
      (isClosed_eq hcont₁ hcont₂) fun φ ↦ ?_
    let w_φ : TauCeti.W1p volume (openTriangleOpens T) 2 :=
      TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have htrT := triangleFacetTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
        (U := openTriangleOpens T) (p := 2) le_top φ)
    have hval_pull : TauCeti.W1p.value (pullCoordW1pL T w_φ) =ᵐ[
        volume.restrict (refOpenPolyhedron : Set Vec2)] fun xhat ↦ φ (triangleChart T xhat) := by
      have h1 := value_compAffineEquivWkpL_ae (triangleChart T)
        (triangleChart_preimage_openTriangle T) 1 w_φ
      have hv1_in : TauCeti.Wkp.value 1 w_φ = TauCeti.W1p.value w_φ := TauCeti.Wkp.value_one w_φ
      have hv1_out := TauCeti.Wkp.value_one
        ((compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) 1) w_φ)
      simp only [hv1_in, hv1_out] at h1
      exact h1.trans ((qmp_triangleChart_restrict T).ae
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
          (U := openTriangleOpens T) (p := 2) le_top φ))
    have htrR := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2)
      ENNReal.ofNat_ne_top isBounded_refOpenPolyhedron i
      (φ.continuous.comp (contDiff_affineEquiv (triangleChart T)).continuous).continuousOn
      hval_pull
    have heq₁ : ∫ y in triangleEdge T i, triangleFacetTrace T i w_φ y * g y
          ∂(μHE[1] : Measure Vec2) =
        ∫ y in triangleEdge T i, φ y * g y ∂(μHE[1] : Measure Vec2) := by
      refine integral_congr_ae ?_; filter_upwards [htrT] with y hy; rw [hy]
    have heq₂ : ∫ yhat in refFacet i, T_ref w_φ yhat * g (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2) =
        ∫ yhat in refFacet i, φ (triangleChart T yhat) * g (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2) := by
      refine integral_congr_ae ?_
      have htrR' : ∀ᵐ yhat ∂(μHE[1] : Measure Vec2).restrict (refFacet i),
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (pullCoordW1pL T w_φ) yhat =
            φ (triangleChart T yhat) := by
        rw [← measure_polyhedronFacet_eq_refFacet i]
        exact htrR
      filter_upwards [hT_ref_ae w_φ, htrR'] with yhat hy1 hy2; rw [hy1, hy2]
    exact heq₁.trans ((setIntegral_triangleEdge_eq_mul_refFacet T i (fun y ↦ φ y * g y)).trans
      (congrArg ((triangleEdgeLength T i / triangleEdgeLength refTriangle i) * ·) heq₂.symm))
  exact h_ind w

/-- Contravariant Piola pullback on `[H^1(T)]^2 →L[ℝ] [H^1(\hat{T})]^2`. -/
def piolaPullCoordW1pL (T : Affine.Triangle ℝ Vec2) :
    (Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) →L[ℝ]
      (Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) :=
  let J : ℝ := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  ContinuousLinearMap.pi fun j : Fin 2 ↦
    (J * Binv (vec2 1 0) j) • ((pullCoordW1pL T).comp (ContinuousLinearMap.proj (0 : Fin 2))) +
      (J * Binv (vec2 0 1) j) • ((pullCoordW1pL T).comp (ContinuousLinearMap.proj (1 : Fin 2)))

/-- Contravariant Piola pullback on coordinate Sobolev spaces `[W^{m, 2}(T)]^2 →L[ℝ]
`[W^{m, 2}(\hat{T})]^2`. -/
def piolaPullCoordWkpL (T : Affine.Triangle ℝ Vec2) (m : ℕ) :
    (Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) →L[ℝ]
      (Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m) :=
  let J : ℝ := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let pull := compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m
  ContinuousLinearMap.pi fun j : Fin 2 ↦
    (J * Binv (vec2 1 0) j) • (pull.comp (ContinuousLinearMap.proj (0 : Fin 2))) +
      (J * Binv (vec2 0 1) j) • (pull.comp (ContinuousLinearMap.proj (1 : Fin 2)))

private lemma value_piolaPullCoordWkpL_ae (T : Affine.Triangle ℝ Vec2) (m : ℕ)
    (τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    ∀ᵐ xhat ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      vec2 (TauCeti.Wkp.value m (piolaPullCoordWkpL T m τ 0) xhat)
        (TauCeti.Wkp.value m (piolaPullCoordWkpL T m τ 1) xhat) =
        trianglePiolaPull T
          (fun x ↦ vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x)) xhat := by
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let pull := compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m
  have hval (j : Fin 2) : TauCeti.Wkp.value m (piolaPullCoordWkpL T m τ j) =
      (J * Binv (vec2 1 0) j) • TauCeti.Wkp.value m (pull (τ 0)) +
        (J * Binv (vec2 0 1) j) • TauCeti.Wkp.value m (pull (τ 1)) := by
    change TauCeti.Wkp.value m ((J * Binv (vec2 1 0) j) • pull (τ 0) +
      (J * Binv (vec2 0 1) j) • pull (τ 1)) = _
    rw [TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul, TauCeti.Wkp.value_smul]
  filter_upwards [Lp.coeFn_add ((J * Binv (vec2 1 0) 0) • TauCeti.Wkp.value m (pull (τ 0)))
      ((J * Binv (vec2 0 1) 0) • TauCeti.Wkp.value m (pull (τ 1))),
    Lp.coeFn_add ((J * Binv (vec2 1 0) 1) • TauCeti.Wkp.value m (pull (τ 0)))
      ((J * Binv (vec2 0 1) 1) • TauCeti.Wkp.value m (pull (τ 1))),
    Lp.coeFn_smul (J * Binv (vec2 1 0) 0) (TauCeti.Wkp.value m (pull (τ 0))),
    Lp.coeFn_smul (J * Binv (vec2 0 1) 0) (TauCeti.Wkp.value m (pull (τ 1))),
    Lp.coeFn_smul (J * Binv (vec2 1 0) 1) (TauCeti.Wkp.value m (pull (τ 0))),
    Lp.coeFn_smul (J * Binv (vec2 0 1) 1) (TauCeti.Wkp.value m (pull (τ 1))),
    value_compAffineEquivWkpL_ae (triangleChart T) (triangleChart_preimage_openTriangle T) m (τ 0),
    value_compAffineEquivWkpL_ae (triangleChart T) (triangleChart_preimage_openTriangle T) m (τ 1)]
    with xhat ha0 ha1 hs00 hs01 hs10 hs11 hp0 hp1
  have hv_vec : vec2 (TauCeti.Wkp.value m (τ 0) (triangleChart T xhat))
      (TauCeti.Wkp.value m (τ 1) (triangleChart T xhat)) =
      TauCeti.Wkp.value m (τ 0) (triangleChart T xhat) • vec2 1 0 +
        TauCeti.Wkp.value m (τ 1) (triangleChart T xhat) • vec2 0 1 := by
    ext l; fin_cases l <;> simp
  have hcoord (j : Fin 2) : TauCeti.Wkp.value m (piolaPullCoordWkpL T m τ j) xhat =
      J * Binv (vec2 (TauCeti.Wkp.value m (τ 0) (triangleChart T xhat))
        (TauCeti.Wkp.value m (τ 1) (triangleChart T xhat))) j := by
    fin_cases j
    · simp only [Fin.zero_eta]
      rw [hval 0, ha0, Pi.add_apply, hs00, hs01, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, hp0, hp1, hv_vec, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    · simp only [Fin.mk_one]
      rw [hval 1, ha1, Pi.add_apply, hs10, hs11, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, hp0, hp1, hv_vec, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have hsymm2 : (triangleChart T).symm.symm xhat = triangleChart T xhat := rfl
  ext j; fin_cases j
  · simp only [Fin.zero_eta, vec2_zero]
    refine (hcoord 0).trans ?_
    dsimp only [J, Binv]
    rw [trianglePiolaPull_def, piolaPushVec2_def, det_triangleChart_symm_linear, inv_inv, hsymm2,
      PiLp.smul_apply, smul_eq_mul, det_triangleChart_linear]; rfl
  · simp only [Fin.mk_one, vec2_one]
    refine (hcoord 1).trans ?_
    dsimp only [J, Binv]
    rw [trianglePiolaPull_def, piolaPushVec2_def, det_triangleChart_symm_linear, inv_inv, hsymm2,
      PiLp.smul_apply, smul_eq_mul, det_triangleChart_linear]; rfl

/-- **Local Piola Brezzi–Fortin Raviart–Thomas interpolant** (`\label{def:ss-local-rt-interp}`):
defined on `[W^{1, 2}(T)]^2` by pulling back via the contravariant Piola transform
`piolaPullCoordW1pL T`, applying `refRTInterpL k`, and pushing forward via
`trianglePiolaPushRTEquiv T k`. -/
def localRTInterpL (k : ℕ) (T : Affine.Triangle ℝ Vec2) :
    (Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) →L[ℝ] physicalRTSpace k :=
  ((trianglePiolaPushRTEquiv T k).toLinearMap).toContinuousLinearMap.comp
    ((refRTInterpL k).comp (piolaPullCoordW1pL T))

theorem localRTInterpL_def (k : ℕ) (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    (localRTInterpL k T τ : Vec2 → Vec2) =
      trianglePiolaPush T (refRTInterpL k (piolaPullCoordW1pL T τ) : Vec2 → Vec2) := by
  change (((trianglePiolaPushRTEquiv T k).toLinearMap).toContinuousLinearMap
    (refRTInterpL k (piolaPullCoordW1pL T τ)) : Vec2 → Vec2) = _
  rw [LinearMap.coe_toContinuousLinearMap']; exact coe_trianglePiolaPushRTEquiv_apply T k _

private lemma norm_rel_Binv (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (u : Vec2) :
    Real.sign (triangleSignedArea T) *
        (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear u, refNormal i⟫_ℝ) =
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ⟪u, triangleNormal T i⟫_ℝ := by
  have hlenR : triangleEdgeLength refTriangle i ≠ 0 := triangleEdgeLength_ne_zero refTriangle i
  have h1 := edgeLength_mul_inner_triangleNormal_linear T i ((triangleChart T).symm.linear u)
  rw [show (triangleChart T).linear ((triangleChart T).symm.linear u) = u from
    (triangleChart T).linear.apply_symm_apply u] at h1
  rw [det_triangleChart_linear T]
  calc Real.sign (triangleSignedArea T) *
        (2 * triangleSignedArea T * ⟪(triangleChart T).symm.linear u, refNormal i⟫_ℝ)
      = (triangleEdgeLength refTriangle i)⁻¹ *
          (Real.sign (triangleSignedArea T) * (2 * triangleSignedArea T) *
            (triangleEdgeLength refTriangle i *
              ⟪(triangleChart T).symm.linear u, refNormal i⟫_ℝ)) := by field_simp [hlenR]
    _ = (triangleEdgeLength refTriangle i)⁻¹ *
          (triangleEdgeLength T i * ⟪u, triangleNormal T i⟫_ℝ) := by rw [← h1]
    _ = (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
          ⟪u, triangleNormal T i⟫_ℝ := by field_simp [hlenR]

private lemma setIntegral_refFacet_piola_comb_aux (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (g0 g1 f0 f1 : Lp ℝ 2 ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i)))
    (hg0 : g0 = (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 1 0) 0) • f0 +
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 0 1) 0) • f1)
    (hg1 : g1 = (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 1 0) 1) • f0 +
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 0 1) 1) • f1)
    {q : Vec2 → ℝ} (hq_cont : Continuous q) :
    ∫ yhat in refFacet i,
        ⟪vec2 (g0 yhat) (g1 yhat), refNormal i⟫_ℝ * q (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2) =
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear (vec2 1 0), refNormal i⟫_ℝ) *
        ∫ yhat in refFacet i, f0 yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) +
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear (vec2 0 1), refNormal i⟫_ℝ) *
        ∫ yhat in refFacet i, f1 yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := by
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let c0 := J * Binv (vec2 1 0) 0; let d0 := J * Binv (vec2 0 1) 0
  let c1 := J * Binv (vec2 1 0) 1; let d1 := J * Binv (vec2 0 1) 1
  have h0_ae : (g0 : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (refFacet i)]
      fun yhat ↦ c0 * f0 yhat + d0 * f1 yhat := by
    rw [hg0, ← measure_polyhedronFacet_eq_refFacet i]
    filter_upwards [Lp.coeFn_add ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          (triangleChart T).symm.linear (vec2 1 0) 0) • f0)
        ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          (triangleChart T).symm.linear (vec2 0 1) 0) • f1),
      Lp.coeFn_smul (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 1 0) 0) f0,
      Lp.coeFn_smul (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 0 1) 0) f1] with yhat ha hs0 hs1
    rw [ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; rfl
  have h1_ae : (g1 : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (refFacet i)]
      fun yhat ↦ c1 * f0 yhat + d1 * f1 yhat := by
    rw [hg1, ← measure_polyhedronFacet_eq_refFacet i]
    filter_upwards [Lp.coeFn_add ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          (triangleChart T).symm.linear (vec2 1 0) 1) • f0)
        ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          (triangleChart T).symm.linear (vec2 0 1) 1) • f1),
      Lp.coeFn_smul (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 1 0) 1) f0,
      Lp.coeFn_smul (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
        (triangleChart T).symm.linear (vec2 0 1) 1) f1] with yhat ha hs0 hs1
    rw [ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; rfl
  have hqhat_lp := memLp_refFacet_of_continuous i
    (hq_cont.comp (contDiff_affineEquiv (triangleChart T)).continuous)
  have hcongr : ∫ yhat in refFacet i,
        ⟪vec2 (g0 yhat) (g1 yhat), refNormal i⟫_ℝ * q (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2) =
      ∫ yhat in refFacet i,
        ((J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ) * (f0 yhat * q (triangleChart T yhat)) +
          (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ) * (f1 yhat * q (triangleChart T yhat)))
          ∂(μHE[1] : Measure Vec2) := by
    refine integral_congr_ae ?_
    filter_upwards [h0_ae, h1_ae] with yhat h0y h1y
    have hb10 : ⟪Binv (vec2 1 0), refNormal i⟫_ℝ =
        Binv (vec2 1 0) 0 * refNormal i 0 + Binv (vec2 1 0) 1 * refNormal i 1 := by
      conv_lhs => rw [← vec2_eta (Binv (vec2 1 0)), inner_vec2_left]
    have hb01 : ⟪Binv (vec2 0 1), refNormal i⟫_ℝ =
        Binv (vec2 0 1) 0 * refNormal i 0 + Binv (vec2 0 1) 1 * refNormal i 1 := by
      conv_lhs => rw [← vec2_eta (Binv (vec2 0 1)), inner_vec2_left]
    rw [inner_vec2_left, h0y, h1y, hb10, hb01]; dsimp only [c0, d0, c1, d1]; ring
  have hint0 : IntegrableOn (fun yhat ↦ f0 yhat * q (triangleChart T yhat))
      (refFacet i) (μHE[1] : Measure Vec2) := by
    rw [IntegrableOn, ← measure_polyhedronFacet_eq_refFacet i]
    exact integrable_lp_mul_of_memLp f0
      (by rw [measure_polyhedronFacet_eq_refFacet i]; exact hqhat_lp)
  have hint1 : IntegrableOn (fun yhat ↦ f1 yhat * q (triangleChart T yhat))
      (refFacet i) (μHE[1] : Measure Vec2) := by
    rw [IntegrableOn, ← measure_polyhedronFacet_eq_refFacet i]
    exact integrable_lp_mul_of_memLp f1
      (by rw [measure_polyhedronFacet_eq_refFacet i]; exact hqhat_lp)
  rw [hcongr]
  have hadd := integral_add (hint0.const_mul (J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ))
    (hint1.const_mul (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ))
  rw [integral_const_mul, integral_const_mul] at hadd
  exact hadd

private lemma setIntegral_refFacet_piolaPull_linear_aux (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (tr : TauCeti.W1p volume refOpenPolyhedron 2 →ₗ[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet refNormal refOffset i)))
    (u0 u1 : TauCeti.W1p volume refOpenPolyhedron 2) {q : Vec2 → ℝ} (hq_cont : Continuous q) :
    ∫ yhat in refFacet i,
        ⟪vec2
          (tr ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
                (triangleChart T).symm.linear (vec2 1 0) 0) • u0 +
              (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
                (triangleChart T).symm.linear (vec2 0 1) 0) • u1) yhat)
          (tr ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
                (triangleChart T).symm.linear (vec2 1 0) 1) • u0 +
              (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
                (triangleChart T).symm.linear (vec2 0 1) 1) • u1) yhat),
          refNormal i⟫_ℝ * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) =
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear (vec2 1 0), refNormal i⟫_ℝ) *
        ∫ yhat in refFacet i, tr u0 yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) +
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear (vec2 0 1), refNormal i⟫_ℝ) *
        ∫ yhat in refFacet i, tr u1 yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) :=
  setIntegral_refFacet_piola_comb_aux T i _ _ (tr u0) (tr u1)
    (by rw [map_add, map_smul, map_smul]) (by rw [map_add, map_smul, map_smul]) hq_cont

private lemma setIntegral_refFacet_piolaPull_mul (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2)
    {q : Vec2 → ℝ} (hq_cont : Continuous q) :
    Real.sign (triangleSignedArea T) *
      ∫ yhat in refFacet i,
        ⟪vec2 (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (piolaPullCoordW1pL T τ 0) yhat)
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (piolaPullCoordW1pL T τ 1) yhat),
          refNormal i⟫_ℝ * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 1) y * q y ∂(μHE[1] : Measure Vec2) := by
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let tr := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    isBounded_refOpenPolyhedron i
  have hcomb := setIntegral_refFacet_piolaPull_linear_aux T i tr.toLinearMap
    (pullCoordW1pL T (τ 0)) (pullCoordW1pL T (τ 1)) hq_cont
  calc Real.sign (triangleSignedArea T) *
        ∫ yhat in refFacet i,
          ⟪vec2 (tr (piolaPullCoordW1pL T τ 0) yhat) (tr (piolaPullCoordW1pL T τ 1) yhat),
            refNormal i⟫_ℝ * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2)
      = Real.sign (triangleSignedArea T) *
          ((J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ) *
            ∫ yhat in refFacet i, tr (pullCoordW1pL T (τ 0)) yhat * q (triangleChart T yhat)
              ∂(μHE[1] : Measure Vec2) +
          (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ) *
            ∫ yhat in refFacet i, tr (pullCoordW1pL T (τ 1)) yhat * q (triangleChart T yhat)
              ∂(μHE[1] : Measure Vec2)) := congrArg (Real.sign (triangleSignedArea T) * ·) hcomb
    _ = (Real.sign (triangleSignedArea T) * (J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ)) *
          ∫ yhat in refFacet i, tr (pullCoordW1pL T (τ 0)) yhat * q (triangleChart T yhat)
            ∂(μHE[1] : Measure Vec2) +
        (Real.sign (triangleSignedArea T) * (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ)) *
          ∫ yhat in refFacet i, tr (pullCoordW1pL T (τ 1)) yhat * q (triangleChart T yhat)
            ∂(μHE[1] : Measure Vec2) := by ring
    _ = ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
          ((triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
            ∫ yhat in refFacet i, tr (pullCoordW1pL T (τ 0)) yhat * q (triangleChart T yhat)
              ∂(μHE[1] : Measure Vec2)) +
        ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
          ((triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
            ∫ yhat in refFacet i, tr (pullCoordW1pL T (τ 1)) yhat * q (triangleChart T yhat)
              ∂(μHE[1] : Measure Vec2)) :=
        congr_arg₂ (· + ·)
          ((congr_arg (· * _) (norm_rel_Binv T i (vec2 1 0))).trans
            ((mul_assoc _ _ _).trans (mul_left_comm _ _ _)))
          ((congr_arg (· * _) (norm_rel_Binv T i (vec2 0 1))).trans
            ((mul_assoc _ _ _).trans (mul_left_comm _ _ _)))
    _ = ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
          ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
        ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
          ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 1) y * q y
            ∂(μHE[1] : Measure Vec2) :=
        congr_arg₂ (· + ·)
          (congr_arg (⟪vec2 1 0, triangleNormal T i⟫_ℝ * ·)
            (setIntegral_triangleEdge_triangleFacetTrace_mul_eq_ref T i (τ 0) hq_cont).symm)
          (congr_arg (⟪vec2 0 1, triangleNormal T i⟫_ℝ * ·)
            (setIntegral_triangleEdge_triangleFacetTrace_mul_eq_ref T i (τ 1) hq_cont).symm)

/-- **Edge normal-trace moment preservation of `localRTInterpL`**
(`\label{thm:ss-local-rt-interp-props}` (i)). -/
theorem setIntegral_triangleEdge_localRTInterpL_mul (k : ℕ) (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) (i : Fin 3)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ y in triangleEdge T i,
        ⟪(localRTInterpL k T τ : Vec2 → Vec2) y, triangleNormal T i⟫_ℝ * q y
          ∂(μHE[1] : Measure Vec2) =
      ∫ y in triangleEdge T i,
        ⟪vec2 (triangleFacetTrace T i (τ 0) y) (triangleFacetTrace T i (τ 1) y),
          triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) := by
  have hq_hat : (q ∘ triangleChart T) ∈ Module.polyFunSubmodule Vec2 k :=
    comp_affineEquiv_mem_polyFunSubmodule hq (triangleChart T)
  have hq_cont := (contDiff_of_mem_polyFunSubmodule hq).continuous
  have hlhs : ∫ y in triangleEdge T i,
        ⟪(localRTInterpL k T τ : Vec2 → Vec2) y, triangleNormal T i⟫_ℝ * q y
          ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 1) y * q y ∂(μHE[1] : Measure Vec2) := by
    rw [localRTInterpL_def, setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush]
    have hmul := setIntegral_refFacet_refRTInterpL_mul k (piolaPullCoordW1pL T τ) i hq_hat
    simp_rw [Function.comp_apply] at hmul
    rw [hmul]; exact setIntegral_refFacet_piolaPull_mul T i τ hq_cont
  have hrhs : ∫ y in triangleEdge T i,
        ⟪vec2 (triangleFacetTrace T i (τ 0) y) (triangleFacetTrace T i (τ 1) y),
          triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleFacetTrace T i (τ 1) y * q y ∂(μHE[1] : Measure Vec2) := by
    let tr0 : Vec2 → ℝ := triangleFacetTrace T i (τ 0)
    let tr1 : Vec2 → ℝ := triangleFacetTrace T i (τ 1)
    have hfun : (fun y ↦ ⟪vec2 (tr0 y) (tr1 y), triangleNormal T i⟫_ℝ * q y) =
      fun y ↦ ⟪vec2 1 0, triangleNormal T i⟫_ℝ * (tr0 y * q y) +
        ⟪vec2 0 1, triangleNormal T i⟫_ℝ * (tr1 y * q y) := by
      ext y; rw [inner_vec2_left, inner_vec2_left, inner_vec2_left]; ring
    have hint0 : IntegrableOn (fun y ↦ tr0 y * q y) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      (Lp.memLp (triangleFacetTrace T i (τ 0))).integrable_mul
        (memLp_triangleEdge_of_continuous T i hq_cont)
    have hint1 : IntegrableOn (fun y ↦ tr1 y * q y) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      (Lp.memLp (triangleFacetTrace T i (τ 1))).integrable_mul
        (memLp_triangleEdge_of_continuous T i hq_cont)
    change ∫ y in triangleEdge T i, ⟪vec2 (tr0 y) (tr1 y), triangleNormal T i⟫_ℝ * q y
        ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, tr0 y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, tr1 y * q y ∂(μHE[1] : Measure Vec2)
    rw [hfun]
    exact (integral_add (hint0.const_mul (⟪vec2 1 0, triangleNormal T i⟫_ℝ))
      (hint1.const_mul (⟪vec2 0 1, triangleNormal T i⟫_ℝ))).trans
      (by rw [integral_const_mul, integral_const_mul])
  exact hlhs.trans hrhs.symm

end LocalRTInterp

end FiniteElement.SimplicialSobolev

end
