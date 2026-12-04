/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.FourManifold.Geometry
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Circle.AddCircle

import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Quotient Realizations of Hyperbolic Surfaces, Tori, and Klein Bottles

This module constructs concrete orbit-space realizations of closed two-dimensional geometric
factors and embeds their products into the four-dimensional `ℍ² × ℝ²` model geometry
`PaperLib.LowDimTopology.FourDimGeometry.h2ProdR2`:

## Main definitions

* `PaperLib.LowDimTopology.FourManifold.uhpToUhsHomeo`: canonical homeomorphism from
  `UpperHalfPlane` to `TauCeti.UpperHalfSpace ℝ`.
* `PaperLib.LowDimTopology.FourManifold.pslUpperHalfSpaceIsom`: group homomorphism from
  `PSL(2, ℝ)` to the Riemannian isometry group of `TauCeti.UpperHalfSpace ℝ`.
* `PaperLib.LowDimTopology.FourManifold.euclGlideCLM`,
  `PaperLib.LowDimTopology.FourManifold.euclGlideIsom`: Euclidean glide-reflection isometries of
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.LowDimTopology.FourManifold.torusLatSubgroup`,
  `PaperLib.LowDimTopology.FourManifold.torusQuotHomeo`: the integer translation lattice `ℤ²`
  and its quotient homeomorphism to `Circle × Circle`.
* `PaperLib.LowDimTopology.FourManifold.kleinSign`,
  `PaperLib.LowDimTopology.FourManifold.kleinIsom`,
  `PaperLib.LowDimTopology.FourManifold.kleinLatSubgroup`: the discrete glide-reflection lattice
  on `EuclideanSpace ℝ (Fin 2)` whose quotient is the Klein bottle.
* `PaperLib.LowDimTopology.FourManifold.hyperbolicSurfaceUhsGroup`,
  `PaperLib.LowDimTopology.FourManifold.hyperbolicSurfaceUhsQuotHomeo`: realization of a closed
  genus-`g` hyperbolic surface (`g ≥ 2`) as an orbit quotient of `TauCeti.UpperHalfSpace ℝ`.

## Main results

* `PaperLib.LowDimTopology.FourManifold.torusLatSubgroup_properlyDiscontinuous`,
  `PaperLib.LowDimTopology.FourManifold.torusLatSubgroup_isCancel`: proper discontinuity and
  freeness of the `ℤ²` lattice action on `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.LowDimTopology.FourManifold.kleinLatSubgroup_properlyDiscontinuous`,
  `PaperLib.LowDimTopology.FourManifold.kleinLatSubgroup_isCancel`,
  `PaperLib.LowDimTopology.FourManifold.kleinQuot_compactSpace`,
  `PaperLib.LowDimTopology.FourManifold.kleinQuot_prod_not_homologicalOrientation`: proper
  discontinuity, freeness, compactness, and non-orientability of products with the Klein-bottle
  quotient.
* `PaperLib.LowDimTopology.FourManifold.isOpenMap_orbitRel_quotient`,
  `PaperLib.LowDimTopology.FourManifold.hasGeometricStructure4D_h2ProdR2_of_factors`: openness of
  orbit quotient maps and geometric structure on products of two-dimensional orbit quotients.
* `PaperLib.LowDimTopology.FourManifold.hyperbolicSurfaceUhsGroup_properlyDiscontinuous`,
  `PaperLib.LowDimTopology.FourManifold.hyperbolicSurfaceUhsGroup_isCancel`: proper discontinuity
  and freeness of `hyperbolicSurfaceUhsGroup`.

## References

* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983), 401–487,
  doi:10.1112/blms/15.5.401.
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton Math. Ser. 35,
  Princeton Univ. Press (1997), ISBN 0-691-08304-5.
-/

public section

noncomputable section

namespace PaperLib

namespace LowDimTopology

namespace FourManifold

open Bundle Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Metric Real Topology
open scoped ContDiff Manifold MatrixGroups TauCeti

/-! ### 1. Isometries of `TauCeti.UpperHalfSpace ℝ` from `PSL(2, ℝ)` -/

private def complexToLpEquiv : ℂ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun z := WithLp.toLp 2 (z.re, z.im)
  invFun p := ⟨(WithLp.equiv 2 (ℝ × ℝ) p).1, (WithLp.equiv 2 (ℝ × ℝ) p).2⟩
  left_inv z := Complex.ext rfl rfl
  right_inv p := (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl rfl)
  map_add' _ _ := (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl rfl)
  map_smul' r z := (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext (by simp) (by simp))
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 = ‖z‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring

private lemma complexToLpEquiv_snd (z : ℂ) : (complexToLpEquiv z).snd = z.im := rfl

private lemma complexToLpEquiv_symm_im (w : WithLp 2 (ℝ × ℝ)) :
    (complexToLpEquiv.symm w).im = w.snd := rfl

private lemma continuous_uhs_coe :
    Continuous (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace ℝ → WithLp 2 (ℝ × ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmem : x ∈ (chartAt (WithLp 2 (ℝ × ℝ)) x).source := mem_chart_source _ x
  have heq : (chartAt (WithLp 2 (ℝ × ℝ)) x : TauCeti.UpperHalfSpace ℝ → WithLp 2 (ℝ × ℝ)) =
      TauCeti.UpperHalfSpace.coe :=
    funext (TauCeti.UpperHalfSpace.chartAt_apply x)
  rw [← heq]
  exact ((chartAt (WithLp 2 (ℝ × ℝ)) x).continuousOn x hmem).continuousAt
    ((chartAt (WithLp 2 (ℝ × ℝ)) x).open_source.mem_nhds hmem)

private lemma continuous_uhs_mk_comp {α : Type*} [TopologicalSpace α]
    {f : α → WithLp 2 (ℝ × ℝ)} (hf : Continuous f) (hpos : ∀ a, 0 < (f a).snd) :
    Continuous (fun a ↦ TauCeti.UpperHalfSpace.mk (f a) (hpos a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  let y := TauCeti.UpperHalfSpace.mk (f a) (hpos a)
  let e := chartAt (WithLp 2 (ℝ × ℝ)) y
  have hy : y ∈ e.source := mem_chart_source _ y
  have hfa : f a ∈ e.target := by
    rw [← TauCeti.UpperHalfSpace.coe_mk (f a) (hpos a),
      ← TauCeti.UpperHalfSpace.chartAt_apply y y]
    exact e.map_source hy
  have hcont_at : ContinuousAt e.symm (f a) :=
    (e.continuousOn_symm (f a) hfa).continuousAt (e.open_target.mem_nhds hfa)
  have hcomp : ContinuousAt (fun b ↦ e.symm (f b)) a := hcont_at.comp hf.continuousAt
  refine hcomp.congr ?_
  filter_upwards [(e.open_target.preimage hf).mem_nhds hfa] with b hb
  apply TauCeti.UpperHalfSpace.ext
  rw [TauCeti.UpperHalfSpace.coe_mk, ← TauCeti.UpperHalfSpace.chartAt_apply y (e.symm (f b))]
  exact e.right_inv hb

private def uhpToUhsFun (z : UpperHalfPlane) : TauCeti.UpperHalfSpace ℝ :=
  TauCeti.UpperHalfSpace.mk (complexToLpEquiv z) (by
    rw [complexToLpEquiv_snd]; exact z.im_pos)

private lemma coe_uhpToUhsFun (z : UpperHalfPlane) :
    (uhpToUhsFun z).coe = complexToLpEquiv z :=
  TauCeti.UpperHalfSpace.coe_mk _ _

private lemma height_uhpToUhsFun (z : UpperHalfPlane) :
    (uhpToUhsFun z).height = z.im :=
  TauCeti.UpperHalfSpace.height_mk _ _

private def uhsToUhpFun (x : TauCeti.UpperHalfSpace ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk (complexToLpEquiv.symm x.coe) (by
    rw [complexToLpEquiv_symm_im, TauCeti.UpperHalfSpace.snd_coe]; exact x.height_pos)

/-- Canonical homeomorphism between `UpperHalfPlane` and the 2-dimensional Riemannian upper
half-space `TauCeti.UpperHalfSpace ℝ`. -/
def uhpToUhsHomeo : UpperHalfPlane ≃ₜ TauCeti.UpperHalfSpace ℝ where
  toFun := uhpToUhsFun
  invFun := uhsToUhpFun
  left_inv z := by
    apply UpperHalfPlane.ext
    change complexToLpEquiv.symm (uhpToUhsFun z).coe = (z : ℂ)
    rw [coe_uhpToUhsFun, complexToLpEquiv.symm_apply_apply]
  right_inv x := by
    apply TauCeti.UpperHalfSpace.ext
    rw [coe_uhpToUhsFun]
    exact complexToLpEquiv.apply_symm_apply x.coe
  continuous_toFun := continuous_uhs_mk_comp
    (complexToLpEquiv.continuous.comp UpperHalfPlane.continuous_coe) _
  continuous_invFun := UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    (complexToLpEquiv.symm.continuous.comp continuous_uhs_coe)

private lemma pslUhs_writtenInExtChartAt (q : PSL(2, ℝ)) (x : TauCeti.UpperHalfSpace ℝ) :
    writtenInExtChartAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x
      (fun y ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm y)) =ᶠ[𝓝 x.coe]
    fun w ↦ complexToLpEquiv
      ((q • UpperHalfPlane.ofComplex (complexToLpEquiv.symm w) : UpperHalfPlane) : ℂ) := by
  let e := chartAt (WithLp 2 (ℝ × ℝ)) x
  have hx : x.coe ∈ e.target := by
    rw [← TauCeti.UpperHalfSpace.chartAt_apply x x]
    exact e.map_source (mem_chart_source _ x)
  filter_upwards [e.open_target.mem_nhds hx] with w hw
  simp only [writtenInExtChartAt, Function.comp_apply]
  have hcoe : (e.symm w).coe = w := by
    rw [← TauCeti.UpperHalfSpace.chartAt_apply x (e.symm w)]; exact e.right_inv hw
  have hpos : 0 < (complexToLpEquiv.symm w).im := by
    rw [complexToLpEquiv_symm_im, ← hcoe, TauCeti.UpperHalfSpace.snd_coe]
    exact (e.symm w).height_pos
  have hsymm : uhpToUhsHomeo.symm (e.symm w) =
      UpperHalfPlane.ofComplex (complexToLpEquiv.symm w) := by
    apply UpperHalfPlane.ext
    change complexToLpEquiv.symm (e.symm w).coe = _
    rw [hcoe]
    exact (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hpos)).symm
  change (chartAt (WithLp 2 (ℝ × ℝ)) (uhpToUhsHomeo (q • uhpToUhsHomeo.symm x)))
      (uhpToUhsHomeo (q • uhpToUhsHomeo.symm (e.symm w))) = _
  rw [TauCeti.UpperHalfSpace.chartAt_apply, hsymm]
  exact coe_uhpToUhsFun _

private lemma pslUhs_contMDiff (q : PSL(2, ℝ)) :
    ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞
      (fun y ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm y)) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(uhpToUhsHomeo.continuous.comp
    ((continuous_const_smul q).comp uhpToUhsHomeo.symm.continuous)).continuousAt, ?_⟩
  have h1 : ContDiffAt ℂ ∞
      (fun w : ℂ ↦ ((q • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ))
      (complexToLpEquiv.symm x.coe) :=
    (UpperHalfPlane.contMDiffAt_iff
      (f := fun u : UpperHalfPlane ↦ ((q • u : UpperHalfPlane) : ℂ))).mp
      (UpperHalfPlane.contMDiff_coe.contMDiffAt.comp (uhpToUhsHomeo.symm x)
        (contMDiff_const_smul q).contMDiffAt)
  have hcd : ContDiffAt ℝ ∞ (fun w : WithLp 2 (ℝ × ℝ) ↦ complexToLpEquiv
      ((q • UpperHalfPlane.ofComplex (complexToLpEquiv.symm w) : UpperHalfPlane) : ℂ)) x.coe :=
    complexToLpEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp x.coe
      ((h1.restrict_scalars ℝ).comp x.coe
        complexToLpEquiv.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  have hx_ext : extChartAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x x = x.coe := by
    simp [TauCeti.UpperHalfSpace.chartAt_apply]
  rw [hx_ext, show (Set.range (𝓘(ℝ, WithLp 2 (ℝ × ℝ)) : _ → _)) = Set.univ from by simp,
    contDiffWithinAt_univ]
  exact hcd.congr_of_eventuallyEq (pslUhs_writtenInExtChartAt q x)

private def pslUhsIsomFun (q : PSL(2, ℝ)) :
    TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ) where
  toDiffeomorph :=
    { toFun := fun x ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm x)
      invFun := fun x ↦ uhpToUhsHomeo (q⁻¹ • uhpToUhsHomeo.symm x)
      left_inv x := by simp [inv_smul_smul]
      right_inv x := by simp [smul_inv_smul]
      contMDiff_toFun := pslUhs_contMDiff q
      contMDiff_invFun := pslUhs_contMDiff q⁻¹ }
  inner_mfderiv' x v w := by
    rw [TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.inner_def]
    set z := uhpToUhsHomeo.symm x
    have hx_eq : uhpToUhsHomeo z = x := uhpToUhsHomeo.apply_symm_apply x
    have hderiv : ∀ u : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x,
        tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (uhpToUhsHomeo (q • z))
          (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
            (fun y ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm y)) x u) =
        complexToLpEquiv (complexToLpEquiv.symm
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x u) * smulDeriv q z) := by
      intro u
      have hfd1 : HasFDerivAt
          (fun c : ℂ ↦ ((q • (UpperHalfPlane.ofComplex c : UpperHalfPlane) :
            UpperHalfPlane) : ℂ))
          ((ContinuousLinearMap.toSpanSingleton ℂ (smulDeriv q z)).restrictScalars ℝ)
          (complexToLpEquiv.symm x.coe) :=
        (hasStrictDerivAt_coe_smul q z).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hfd : HasFDerivAt
          (fun c : WithLp 2 (ℝ × ℝ) ↦ complexToLpEquiv
            ((q • (UpperHalfPlane.ofComplex (complexToLpEquiv.symm c) : UpperHalfPlane) :
              UpperHalfPlane) : ℂ))
          (complexToLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (((ContinuousLinearMap.toSpanSingleton ℂ (smulDeriv q z)).restrictScalars ℝ).comp
              complexToLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)) x.coe :=
        complexToLpEquiv.toContinuousLinearEquiv.hasFDerivAt.comp x.coe
          (hfd1.comp x.coe complexToLpEquiv.symm.toContinuousLinearEquiv.hasFDerivAt)
      have hmd : MDifferentiableAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
          (fun y ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm y)) x :=
        (pslUhs_contMDiff q x).mdifferentiableAt (by simp)
      rw [hmd.tangentSpaceCastModel_mfderiv_apply,
        show extChartAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x x = x.coe by
          simp [TauCeti.UpperHalfSpace.chartAt_apply],
        (pslUhs_writtenInExtChartAt q x).fderiv_eq, hfd.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (uhpToUhsHomeo (q • z))
          (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
            (fun y ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm y)) x v))
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (uhpToUhsHomeo (q • z))
          (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
            (fun y ↦ uhpToUhsHomeo (q • uhpToUhsHomeo.symm y)) x w)) /
        (uhpToUhsHomeo (q • z)).height ^ 2 =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x v)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x w) / x.height ^ 2
    rw [hderiv v, hderiv w, complexToLpEquiv.inner_map_map, ← complexToLpEquiv.symm.inner_map_map
      (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x v)
      (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x w)]
    rw [show ∀ a b c : ℂ, inner ℝ (a * c) (b * c) = Complex.normSq c * inner ℝ a b from
      fun _ _ _ ↦ by simp [Complex.inner, Complex.normSq_apply]; ring]
    induction q using QuotientGroup.induction_on with | H g =>
    have him : ((QuotientGroup.mk g : PSL(2, ℝ)) • z).im =
        z.im / Complex.normSq (UpperHalfPlane.denom (mapGL ℝ g) (z : ℂ)) := by
      change (g • z).im = _
      rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
        det_mapGL, Units.val_one, abs_one, one_mul]
    have hdn : Complex.normSq (UpperHalfPlane.denom (mapGL ℝ g) (z : ℂ)) ≠ 0 :=
      (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ z)).ne'
    have hiz : z.im ≠ 0 := z.im_ne_zero
    have hx_ht : x.height = z.im := by rw [← hx_eq]; exact height_uhpToUhsFun z
    have hqz_ht : (uhpToUhsHomeo ((QuotientGroup.mk g : PSL(2, ℝ)) • z)).height =
        ((QuotientGroup.mk g : PSL(2, ℝ)) • z).im := height_uhpToUhsFun _
    rw [smulDeriv_coe, map_inv₀, map_pow, hqz_ht, him, hx_ht]
    field_simp

/-- Group homomorphism embedding `PSL(2, ℝ)` into the Riemannian isometry group of
`TauCeti.UpperHalfSpace ℝ`. -/
def pslUpperHalfSpaceIsom :
    PSL(2, ℝ) →* TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ) where
  toFun := pslUhsIsomFun
  map_one' := by
    apply TauCeti.RiemannianIsometry.ext; intro x
    rw [TauCeti.RiemannianIsometry.one_apply]
    change uhpToUhsHomeo ((1 : PSL(2, ℝ)) • uhpToUhsHomeo.symm x) = x; simp
  map_mul' q₁ q₂ := by
    apply TauCeti.RiemannianIsometry.ext; intro x
    rw [TauCeti.RiemannianIsometry.mul_apply]
    change uhpToUhsHomeo ((q₁ * q₂) • uhpToUhsHomeo.symm x) =
      uhpToUhsHomeo (q₁ • uhpToUhsHomeo.symm (uhpToUhsHomeo (q₂ • uhpToUhsHomeo.symm x)))
    simp [mul_smul]

private lemma pslUhsIsom_apply (q : PSL(2, ℝ)) (x : TauCeti.UpperHalfSpace ℝ) :
    pslUpperHalfSpaceIsom q x = uhpToUhsHomeo (q • uhpToUhsHomeo.symm x) := rfl

/-! ### 2. Euclidean Glide Isometries, Two-Torus Lattice, and Klein-Bottle Lattice -/

/-- Orthogonal reflection/identity linear map `(x, y) ↦ (x, s * y)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def euclGlideCLM (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, s * x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r _ := by ext i; fin_cases i <;> simp [PiLp.smul_apply]; ring
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1))

/-- Identity at `s = 1`: `euclGlideCLM 1` is the identity continuous linear map. -/
@[simp]
theorem euclGlideCLM_one :
    euclGlideCLM 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp [euclGlideCLM]

/-- Riemannian isometry of `EuclideanSpace ℝ (Fin 2)` given by `(x, y) ↦ (x + v₀, s * y + v₁)`
when `s ^ 2 = 1`. -/
def euclGlideIsom (s : ℝ) (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toDiffeomorph :=
    { toFun := fun x ↦ euclGlideCLM s x + v
      invFun := fun x ↦ euclGlideCLM s (x - v)
      left_inv x := by
        ext i; fin_cases i
        · simp [euclGlideCLM]
        · calc s * (s * x 1 + v 1 - v 1) = s ^ 2 * x 1 := by ring
            _ = x 1 := by rw [hs, one_mul]
      right_inv x := by
        ext i; fin_cases i
        · simp [euclGlideCLM]
        · calc s * (s * (x 1 - v 1)) + v 1 = s ^ 2 * (x 1 - v 1) + v 1 := by ring
            _ = x 1 := by rw [hs, one_mul]; ring
      contMDiff_toFun := ((euclGlideCLM s).contDiff.add contDiff_const).contMDiff
      contMDiff_invFun :=
        ((euclGlideCLM s).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff }
  inner_mfderiv' x u w := by
    have hfd : HasFDerivAt (fun y ↦ euclGlideCLM s y + v) (euclGlideCLM s) x :=
      (euclGlideCLM s).hasFDerivAt.add_const v
    change inner ℝ
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y ↦ euclGlideCLM s y + v) x u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y ↦ euclGlideCLM s y + v) x w) = inner ℝ u w
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    change inner ℝ ((euclGlideCLM s) (NormedSpace.fromTangentSpace x u))
        ((euclGlideCLM s) (NormedSpace.fromTangentSpace x w)) =
      inner ℝ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x w)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, euclGlideCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc _ = (NormedSpace.fromTangentSpace x w) 0 * (NormedSpace.fromTangentSpace x u) 0 +
          s ^ 2 * ((NormedSpace.fromTangentSpace x w) 1 *
            (NormedSpace.fromTangentSpace x u) 1) := by ring
      _ = _ := by rw [hs, one_mul]

private lemma euclGlideIsom_apply (s : ℝ) (hs : s ^ 2 = 1) (v x : EuclideanSpace ℝ (Fin 2)) :
    euclGlideIsom s hs v x = WithLp.toLp 2 ![x 0 + v 0, s * x 1 + v 1] := by
  ext i; fin_cases i <;> rfl

private lemma euclLat_properlyDiscontinuous
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin 2))]
    (himg : ∀ γ : G, ∃ p : ℤ × ℤ, ∃ s : ℝ, s ^ 2 = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        γ • x = WithLp.toLp 2 ![x 0 + (p.1 : ℝ) / 2, s * x 1 + (p.2 : ℝ)])
    (hinj : ∀ p : ℤ × ℤ, Set.Finite {γ : G | ∃ s : ℝ, s ^ 2 = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        γ • x = WithLp.toLp 2 ![x 0 + (p.1 : ℝ) / 2, s * x 1 + (p.2 : ℝ)]}) :
    ProperlyDiscontinuousSMul G (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  obtain ⟨r₁, hr₁⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨r₂, hr₂⟩ := hL.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let N : ℤ := Int.ceil (2 * (max r₁ 0 + max r₂ 0) + 1)
  let I : Set (ℤ × ℤ) := (Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N)
  have hIfin : I.Finite := (Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)
  refine (hIfin.biUnion fun p _ ↦ hinj p).subset ?_
  rintro γ ⟨y, ⟨x, hxK, rfl⟩, hyL⟩
  obtain ⟨p, s, hs, hact⟩ := himg γ
  have hxnorm : ‖x‖ ≤ max r₁ 0 := (mem_closedBall_zero_iff.1 (hr₁ hxK)).trans (le_max_left _ _)
  have hynorm : ‖γ • x‖ ≤ max r₂ 0 := (mem_closedBall_zero_iff.1 (hr₂ hyL)).trans (le_max_left _ _)
  have h0 : (γ • x) 0 = x 0 + (p.1 : ℝ) / 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hact x)
  have h1 : (γ • x) 1 = s * x 1 + (p.2 : ℝ) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hact x)
  have hsabs : |s| = 1 := by
    have : |s| ^ 2 = 1 := (sq_abs s).trans hs
    nlinarith [abs_nonneg s]
  have hx0 : |x 0| ≤ max r₁ 0 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hxnorm
  have hx1 : |x 1| ≤ max r₁ 0 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hxnorm
  have hy0 : |(γ • x) 0| ≤ max r₂ 0 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (γ • x) 0).trans hynorm
  have hy1 : |(γ • x) 1| ≤ max r₂ 0 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (γ • x) 1).trans hynorm
  have hp1 : |p.1| ≤ N := by
    have ha : |(p.1 : ℝ)| ≤ 2 * (max r₁ 0 + max r₂ 0) := by
      have : |(p.1 : ℝ) / 2| = |(γ • x) 0 - x 0| := by rw [h0]; ring_nf
      have hb : |(p.1 : ℝ) / 2| ≤ max r₁ 0 + max r₂ 0 :=
        this ▸ (abs_sub _ _).trans (by linarith)
      rw [abs_div, abs_two] at hb; linarith
    exact_mod_cast (ha.trans (by linarith)).trans (Int.le_ceil _)
  have hp2 : |p.2| ≤ N := by
    have ha : |(p.2 : ℝ)| ≤ max r₁ 0 + max r₂ 0 := by
      have : |(p.2 : ℝ)| = |(γ • x) 1 - s * x 1| := by rw [h1]; ring_nf
      exact this ▸ (abs_sub _ _).trans (by rw [abs_mul, hsabs, one_mul]; linarith)
    exact_mod_cast (ha.trans (by linarith [le_max_right r₁ 0, le_max_right r₂ 0])).trans
      (Int.le_ceil _)
  exact Set.mem_biUnion ⟨abs_le.1 hp1, abs_le.1 hp2⟩ ⟨s, hs, hact⟩

/-- The integer translation lattice `ℤ²` acting by isometries on `EuclideanSpace ℝ (Fin 2)`. -/
def torusLatSubgroup :
    Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) where
  carrier := Set.range fun p : ℤ × ℤ ↦
    euclGlideIsom 1 (by norm_num) (WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])
  one_mem' := ⟨(0, 0), by
    apply TauCeti.RiemannianIsometry.ext; intro x
    rw [TauCeti.RiemannianIsometry.one_apply, euclGlideIsom_apply]
    ext i; fin_cases i <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    refine ⟨(p₁.1 + p₂.1, p₁.2 + p₂.2), ?_⟩
    apply TauCeti.RiemannianIsometry.ext; intro x
    rw [TauCeti.RiemannianIsometry.mul_apply, euclGlideIsom_apply, euclGlideIsom_apply,
      euclGlideIsom_apply]
    ext i; fin_cases i <;> simp <;> ring
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(-p.1, -p.2), ?_⟩
    apply TauCeti.RiemannianIsometry.ext; intro x
    let f := euclGlideIsom 1 (by norm_num) (WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])
    apply f.toDiffeomorph.injective
    have hmul : f (f⁻¹ x) = (f * f⁻¹) x := (TauCeti.RiemannianIsometry.mul_apply f f⁻¹ x).symm
    change f (euclGlideIsom 1 (by norm_num) _ x) = f (f⁻¹ x)
    rw [hmul, mul_inv_cancel, TauCeti.RiemannianIsometry.one_apply,
      euclGlideIsom_apply, euclGlideIsom_apply]
    ext i; fin_cases i <;> simp

/-- Freeness of the `ℤ²` translation action on `EuclideanSpace ℝ (Fin 2)`. -/
theorem torusLatSubgroup_isCancel :
    IsCancelSMul torusLatSubgroup (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun {γ₁ γ₂ x} h ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := γ₁.2; obtain ⟨p₂, hp₂⟩ := γ₂.2
  rw [Subgroup.smul_def, Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def,
    TauCeti.RiemannianIsometry.smul_def, ← hp₁, ← hp₂, euclGlideIsom_apply,
    euclGlideIsom_apply] at h
  have e0 : p₁.1 = p₂.1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero] at h0
    exact_mod_cast (show (p₁.1 : ℝ) = p₂.1 by linarith)
  have e1 : p₁.2 = p₂.2 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact_mod_cast (show (p₁.2 : ℝ) = p₂.2 by linarith)
  exact Subtype.ext (hp₁.symm.trans ((by rw [e0, e1] : euclGlideIsom 1 (by norm_num)
    (WithLp.toLp 2 ![(p₁.1 : ℝ), (p₁.2 : ℝ)]) =
      euclGlideIsom 1 (by norm_num) (WithLp.toLp 2 ![(p₂.1 : ℝ), (p₂.2 : ℝ)])).trans hp₂))

/-- Proper discontinuity of the `ℤ²` translation action on `EuclideanSpace ℝ (Fin 2)`. -/
theorem torusLatSubgroup_properlyDiscontinuous :
    ProperlyDiscontinuousSMul torusLatSubgroup (EuclideanSpace ℝ (Fin 2)) := by
  refine euclLat_properlyDiscontinuous
    (fun ⟨v, p, hp⟩ ↦ ⟨(2 * p.1, p.2), 1, by norm_num, fun x ↦ by
      rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]
      change v x = _
      rw [← hp, euclGlideIsom_apply]
      ext i; fin_cases i <;> simp⟩)
    (fun p ↦ Set.Subsingleton.finite fun γ₁ ⟨s₁, _, h₁⟩ γ₂ ⟨s₂, _, h₂⟩ ↦ ?_)
  have a₁ := h₁ 0
  have a₂ := h₂ 0
  simp only [PiLp.zero_apply, mul_zero, zero_add] at a₁ a₂
  exact @IsCancelSMul.right_cancel' torusLatSubgroup (EuclideanSpace ℝ (Fin 2)) _
    torusLatSubgroup_isCancel γ₁ γ₂ 0 (a₁.trans a₂.symm)

/-- Canonical homeomorphism `ℝ² / ℤ² ≃ₜ Circle × Circle`. -/
def torusQuotHomeo :
    MulAction.orbitRel.Quotient torusLatSubgroup (EuclideanSpace ℝ (Fin 2)) ≃ₜ Circle × Circle := by
  let q : EuclideanSpace ℝ (Fin 2) → Circle × Circle :=
    fun x ↦ (Circle.exp (2 * Real.pi * x 0), Circle.exp (2 * Real.pi * x 1))
  have hcont_q : Continuous q :=
    (Circle.exp.continuous.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  have hsurj_q : Function.Surjective q := fun (z₁, z₂) ↦ by
    obtain ⟨t₁, rfl⟩ := Circle.exp_surjective z₁
    obtain ⟨t₂, rfl⟩ := Circle.exp_surjective z₂
    refine ⟨WithLp.toLp 2 ![t₁ / (2 * Real.pi), t₂ / (2 * Real.pi)], Prod.ext ?_ ?_⟩ <;>
      dsimp [q] <;> congr 1 <;> field_simp [Real.pi_ne_zero]
  have hopen_q : IsOpenMap q := by
    let eR : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
      { toFun := fun x ↦ (2 * Real.pi * x 0, 2 * Real.pi * x 1)
        invFun := fun p ↦ WithLp.toLp 2 ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
        left_inv x := by
          ext i; fin_cases i <;>
            simp [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
        right_inv p := Prod.ext
          (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero))
          (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero))
        continuous_toFun :=
          (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).prodMk
            (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
        continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_fst.div_const _
          · exact continuous_snd.div_const _) }
    exact ((Circle.isCoveringMap_exp.isOpenMap.prodMap
      Circle.isCoveringMap_exp.isOpenMap).comp eR.isOpenMap)
  have hqm : Topology.IsQuotientMap q := hopen_q.isQuotientMap hcont_q hsurj_q
  have hfib : ∀ x y : EuclideanSpace ℝ (Fin 2),
      q x = q y ↔ MulAction.orbitRel torusLatSubgroup (EuclideanSpace ℝ (Fin 2)) x y := by
    intro x y
    rw [Prod.ext_iff, Circle.exp_eq_exp, Circle.exp_eq_exp]
    constructor
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      refine ⟨⟨euclGlideIsom 1 (by norm_num) (WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]),
        ⟨(m, n), rfl⟩⟩, ?_⟩
      beta_reduce
      rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def, euclGlideIsom_apply]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        have h0 : 2 * Real.pi * x 0 = 2 * Real.pi * (y 0 + m) := by linarith
        exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h0).symm
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
        have h1 : 2 * Real.pi * x 1 = 2 * Real.pi * (y 1 + n) := by linarith
        exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1).symm
    · rintro ⟨g, hyx⟩
      beta_reduce at hyx
      rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def] at hyx
      obtain ⟨p, hp⟩ := g.2
      change g.1 y = x at hyx
      rw [← hp, euclGlideIsom_apply] at hyx
      refine ⟨⟨p.1, ?_⟩, ⟨p.2, ?_⟩⟩
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hyx
        simp only [Matrix.cons_val_zero] at h0
        rw [← h0]; ring
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hyx
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        rw [← h1]; ring
  let qbar : MulAction.orbitRel.Quotient torusLatSubgroup (EuclideanSpace ℝ (Fin 2)) →
      Circle × Circle := Quotient.lift q fun _ _ h ↦ (hfib _ _).2 h
  have hhomeo : IsHomeomorph qbar := isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_quotient_mk'.of_comp_isQuotientMap hqm, fun a b hab ↦
      Quotient.inductionOn₂ a b (fun x y h ↦ Quotient.sound ((hfib x y).1 h)) hab⟩
  exact hhomeo.homeomorph qbar

/-- Parity sign `(-1)^m` used in the Klein-bottle glide reflection lattice. -/
def kleinSign (m : ℤ) : ℝ := if Even m then 1 else -1

/-- Every parity sign squares to `1`. -/
@[simp]
theorem kleinSign_sq (m : ℤ) : kleinSign m ^ 2 = 1 := by
  simp only [kleinSign]; split_ifs <;> norm_num

/-- Parity sign at `0` equals `1`. -/
@[simp]
theorem kleinSign_zero : kleinSign 0 = 1 := by simp [kleinSign]

private lemma kleinSign_add (m₁ m₂ : ℤ) : kleinSign (m₁ + m₂) = kleinSign m₁ * kleinSign m₂ := by
  simp only [kleinSign, Int.even_add]
  by_cases h1 : Even m₁ <;> by_cases h2 : Even m₂ <;> simp [h1, h2]

/-- Generator `(x, y) ↦ (x + m / 2, (-1)^m y + n)` of the Klein-bottle crystallographic group. -/
def kleinIsom (p : ℤ × ℤ) :
    TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  euclGlideIsom (kleinSign p.1) (kleinSign_sq p.1) (WithLp.toLp 2 ![(p.1 : ℝ) / 2, (p.2 : ℝ)])

private lemma kleinIsom_apply (p : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    kleinIsom p x = WithLp.toLp 2 ![x 0 + (p.1 : ℝ) / 2, kleinSign p.1 * x 1 + (p.2 : ℝ)] :=
  euclGlideIsom_apply _ _ _ _

/-- The crystallographic fundamental group of the Klein bottle inside `Isom(ℝ²)`. -/
def kleinLatSubgroup :
    Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) where
  carrier := Set.range kleinIsom
  one_mem' := ⟨(0, 0), by
    apply TauCeti.RiemannianIsometry.ext; intro x
    rw [TauCeti.RiemannianIsometry.one_apply, kleinIsom_apply]
    ext i; fin_cases i <;> simp [kleinSign]⟩
  mul_mem' := by
    rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    refine ⟨(p₁.1 + p₂.1, if Even p₁.1 then p₂.2 + p₁.2 else -p₂.2 + p₁.2), ?_⟩
    apply TauCeti.RiemannianIsometry.ext; intro x
    rw [TauCeti.RiemannianIsometry.mul_apply, kleinIsom_apply, kleinIsom_apply, kleinIsom_apply,
      kleinSign_add]
    ext i; fin_cases i
    · simp; ring
    · simp only [kleinSign, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> push_cast <;> ring
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(-p.1, if Even p.1 then -p.2 else p.2), ?_⟩
    apply TauCeti.RiemannianIsometry.ext; intro x
    apply (kleinIsom p).toDiffeomorph.injective
    have hmul : kleinIsom p ((kleinIsom p)⁻¹ x) = (kleinIsom p * (kleinIsom p)⁻¹) x :=
      (TauCeti.RiemannianIsometry.mul_apply _ _ x).symm
    change kleinIsom p (kleinIsom _ x) = kleinIsom p ((kleinIsom p)⁻¹ x)
    rw [hmul, mul_inv_cancel, TauCeti.RiemannianIsometry.one_apply,
      kleinIsom_apply, kleinIsom_apply]
    ext i; fin_cases i
    · simp; ring
    · simp only [kleinSign, even_neg, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> push_cast <;> ring

/-- Freeness of the Klein-bottle lattice action on `EuclideanSpace ℝ (Fin 2)`. -/
theorem kleinLatSubgroup_isCancel :
    IsCancelSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun {γ₁ γ₂ x} h ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := γ₁.2; obtain ⟨p₂, hp₂⟩ := γ₂.2
  rw [Subgroup.smul_def, Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def,
    TauCeti.RiemannianIsometry.smul_def, ← hp₁, ← hp₂, kleinIsom_apply, kleinIsom_apply] at h
  have e0 : p₁.1 = p₂.1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero] at h0
    exact_mod_cast (show (p₁.1 : ℝ) = p₂.1 by linarith)
  have e1 : p₁.2 = p₂.2 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, e0] at h1
    exact_mod_cast (show (p₁.2 : ℝ) = p₂.2 by linarith)
  exact Subtype.ext (hp₁.symm.trans ((congrArg kleinIsom (Prod.ext e0 e1)).trans hp₂))

/-- Proper discontinuity of the Klein-bottle lattice action on `EuclideanSpace ℝ (Fin 2)`. -/
theorem kleinLatSubgroup_properlyDiscontinuous :
    ProperlyDiscontinuousSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) := by
  refine euclLat_properlyDiscontinuous
    (fun ⟨v, p, hp⟩ ↦ ⟨p, kleinSign p.1, kleinSign_sq p.1, fun x ↦ by
      rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]
      change v x = _
      rw [← hp, kleinIsom_apply]⟩)
    (fun p ↦ Set.Subsingleton.finite fun γ₁ ⟨s₁, _, h₁⟩ γ₂ ⟨s₂, _, h₂⟩ ↦ ?_)
  have a₁ := h₁ 0
  have a₂ := h₂ 0
  simp only [PiLp.zero_apply, mul_zero, zero_add] at a₁ a₂
  exact @IsCancelSMul.right_cancel' kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) _
    kleinLatSubgroup_isCancel γ₁ γ₂ 0 (a₁.trans a₂.symm)

/-- Compactness of the Klein bottle `ℝ² / kleinLatSubgroup`. -/
theorem kleinQuot_compactSpace :
    CompactSpace (MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_⟩
  let f : ℝ × ℝ → MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ Quotient.mk _ (WithLp.toLp 2 ![p.1, p.2])
  have hf : Continuous f := continuous_quotient_mk'.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd))
  have himg : f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective z
    let m : ℤ := -2 * Int.floor (v 0)
    let n : ℤ := -Int.floor (v 1)
    have hm : Even m := ⟨-Int.floor (v 0), by ring⟩
    refine ⟨((v 0 - Int.floor (v 0)), (v 1 - Int.floor (v 1))),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, Quotient.sound ?_⟩
    refine ⟨⟨kleinIsom (m, n), ⟨(m, n), rfl⟩⟩, ?_⟩
    beta_reduce
    rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]
    change kleinIsom (m, n) v = _
    rw [kleinIsom_apply]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, m]; push_cast; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        kleinSign, hm, ↓reduceIte, one_mul, n]; push_cast; ring
  rw [← himg]
  exact ((isCompact_Icc.prod isCompact_Icc).image hf)

/-! ### 3. Product Orbit Quotients and Hyperbolic Surface Quotient Realization -/

/-- The quotient map of a continuous group action is an open map. -/
theorem isOpenMap_orbitRel_quotient {G X : Type*} [TopologicalSpace X] [Group G]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have hpre : Quotient.mk' (s := MulAction.orbitRel G X) ⁻¹'
      (Quotient.mk (MulAction.orbitRel G X) '' U) = ⋃ g : G, (g • ·) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact ⟨g⁻¹, y, hy, by simp [← hg]⟩
    · rintro ⟨g, y, hy, hg⟩
      exact ⟨y, hy, Quotient.sound ⟨g⁻¹, by change g⁻¹ • x = y; simp [← hg]⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun g ↦ (Homeomorph.smul g).isOpenMap U hU

/-- Product of a hyperbolic quotient `M₁ ≃ₜ ℍ² / Γ₁` and a Euclidean quotient `M₂ ≃ₜ ℝ² / Γ₂`
carries a four-dimensional geometric structure modeled on `.h2ProdR2`. -/
theorem hasGeometricStructure4D_h2ProdR2_of_factors
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (Γ₁ : Subgroup (TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)))
    [ProperlyDiscontinuousSMul Γ₁ (TauCeti.UpperHalfSpace ℝ)]
    [IsCancelSMul Γ₁ (TauCeti.UpperHalfSpace ℝ)]
    (Γ₂ : Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
    [ProperlyDiscontinuousSMul Γ₂ (EuclideanSpace ℝ (Fin 2))]
    [IsCancelSMul Γ₂ (EuclideanSpace ℝ (Fin 2))]
    (e₁ : M₁ ≃ₜ MulAction.orbitRel.Quotient Γ₁ (TauCeti.UpperHalfSpace ℝ))
    (e₂ : M₂ ≃ₜ MulAction.orbitRel.Quotient Γ₂ (EuclideanSpace ℝ (Fin 2))) :
    HasGeometricStructure4D (M₁ × M₂) .h2ProdR2 := by
  let hom : Γ₁ × Γ₂ →* TauCeti.Isom (FourDimGeometry.model .h2ProdR2)
      (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun g ↦ g.1.1.prodCongr g.2.1
      map_one' := by
        apply TauCeti.RiemannianIsometry.ext; intro x
        rw [TauCeti.RiemannianIsometry.one_apply, TauCeti.RiemannianIsometry.coe_prodCongr]
        exact Prod.ext (by simp) (by simp)
      map_mul' g₁ g₂ := by
        apply TauCeti.RiemannianIsometry.ext; intro x
        rw [TauCeti.RiemannianIsometry.mul_apply, TauCeti.RiemannianIsometry.coe_prodCongr,
          TauCeti.RiemannianIsometry.coe_prodCongr, TauCeti.RiemannianIsometry.coe_prodCongr]
        exact Prod.ext
          (by change (g₁.1.1 * g₂.1.1) x.1 = _; rw [TauCeti.RiemannianIsometry.mul_apply]; rfl)
          (by change (g₁.2.1 * g₂.2.1) x.2 = _; rw [TauCeti.RiemannianIsometry.mul_apply]; rfl) }
  have hhom : ∀ (a : Γ₁) (b : Γ₂) (z : TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)),
      hom (a, b) z = (a.1 z.1, b.1 z.2) := by
    intro a b z
    change (a.1.prodCongr b.1) z = _
    rw [TauCeti.RiemannianIsometry.coe_prodCongr]; rfl
  let Γ : Subgroup (TauCeti.Isom (FourDimGeometry.model .h2ProdR2)
      (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2))) := hom.range
  have hpd : ProperlyDiscontinuousSMul Γ (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨fun {K L} hK hL ↦ ?_⟩
    have hf₁ := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ₁)
      (hK.image continuous_fst) (hL.image continuous_fst)
    have hf₂ := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ₂)
      (hK.image continuous_snd) (hL.image continuous_snd)
    refine ((hf₁.prod hf₂).image (fun g : Γ₁ × Γ₂ ↦ (⟨hom g, g, rfl⟩ : Γ))).subset ?_
    rintro γ ⟨y, ⟨x, hxK, hy_eq⟩, hyL⟩
    obtain ⟨⟨γ₁, γ₂⟩, hγ⟩ := γ.2
    have hxy : hom (γ₁, γ₂) x = y := by
      change (γ.1 : _ → _) x = y at hy_eq; rwa [← hγ] at hy_eq
    rw [hhom] at hxy
    refine ⟨(γ₁, γ₂), ⟨⟨y.1, ⟨x.1, ⟨x, hxK, rfl⟩, ?_⟩, ⟨y, hyL, rfl⟩⟩,
      ⟨y.2, ⟨x.2, ⟨x, hxK, rfl⟩, ?_⟩, ⟨y, hyL, rfl⟩⟩⟩, Subtype.ext hγ⟩
    · dsimp only; rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]
      exact congrArg Prod.fst hxy
    · dsimp only; rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]
      exact congrArg Prod.snd hxy
  have hcancel : IsCancelSMul Γ (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨fun {γ₁ γ₂ x} h ↦ ?_⟩
    obtain ⟨⟨a₁, b₁⟩, ha₁⟩ := γ₁.2; obtain ⟨⟨a₂, b₂⟩, ha₂⟩ := γ₂.2
    have h' : hom (a₁, b₁) x = hom (a₂, b₂) x := by
      change (γ₁.1 : _ → _) x = γ₂.1 x at h; rwa [← ha₁, ← ha₂] at h
    rw [hhom, hhom, Prod.ext_iff] at h'
    have ea : a₁ = a₂ := @IsCancelSMul.right_cancel' Γ₁ (TauCeti.UpperHalfSpace ℝ) _ _ a₁ a₂ x.1
      (by simp only [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]; exact h'.1)
    have eb : b₁ = b₂ := @IsCancelSMul.right_cancel' Γ₂ (EuclideanSpace ℝ (Fin 2)) _ _ b₁ b₂ x.2
      (by simp only [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]; exact h'.2)
    subst ea eb; exact Subtype.ext (ha₁.symm.trans ha₂)
  let p : (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)) →
      MulAction.orbitRel.Quotient Γ₁ (TauCeti.UpperHalfSpace ℝ) ×
      MulAction.orbitRel.Quotient Γ₂ (EuclideanSpace ℝ (Fin 2)) :=
    Prod.map (Quotient.mk (MulAction.orbitRel Γ₁ _)) (Quotient.mk (MulAction.orbitRel Γ₂ _))
  have hqm : Topology.IsQuotientMap p :=
    (isOpenMap_orbitRel_quotient.prodMap isOpenMap_orbitRel_quotient).isQuotientMap
      (continuous_quotient_mk'.prodMap continuous_quotient_mk')
      (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
  have hfib : ∀ x y : TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2),
      p x = p y ↔
        MulAction.orbitRel Γ (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)) x y := by
    intro x y; dsimp only [p, Prod.map]; rw [Prod.ext_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨γ₁, hγ₁⟩ := Quotient.exact h₁; obtain ⟨γ₂, hγ₂⟩ := Quotient.exact h₂
      exact ⟨⟨hom (γ₁, γ₂), ⟨(γ₁, γ₂), rfl⟩⟩,
        by change hom (γ₁, γ₂) y = x; rw [hhom]; exact Prod.ext hγ₁ hγ₂⟩
    · rintro ⟨⟨γ, ⟨⟨γ₁, γ₂⟩, hγ⟩⟩, hyx⟩
      change (γ : _ → _) y = x at hyx; rw [← hγ, hhom] at hyx
      exact ⟨Quotient.sound ⟨γ₁, congrArg Prod.fst hyx⟩,
        Quotient.sound ⟨γ₂, congrArg Prod.snd hyx⟩⟩
  let qbar : MulAction.orbitRel.Quotient Γ (TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)) →
      MulAction.orbitRel.Quotient Γ₁ (TauCeti.UpperHalfSpace ℝ) ×
      MulAction.orbitRel.Quotient Γ₂ (EuclideanSpace ℝ (Fin 2)) :=
    Quotient.lift p fun _ _ h ↦ (hfib _ _).2 h
  have hhomeo : IsHomeomorph qbar := isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_quotient_mk'.of_comp_isQuotientMap hqm, fun a b hab ↦
      Quotient.inductionOn₂ a b (fun x y h ↦ Quotient.sound ((hfib x y).1 h)) hab⟩
  rw [hasGeometricStructure4D_def]
  exact ⟨Γ, hpd, hcancel, ⟨(e₁.prodCongr e₂).trans (hhomeo.homeomorph qbar).symm⟩⟩

/-- Image of `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg` inside the isometry group of
`TauCeti.UpperHalfSpace ℝ`. -/
def hyperbolicSurfaceUhsGroup {g : ℕ} (hg : 2 ≤ g) :
    Subgroup (TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)) :=
  (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg).map pslUpperHalfSpaceIsom

/-- Proper discontinuity of `hyperbolicSurfaceUhsGroup hg` on `TauCeti.UpperHalfSpace ℝ`. -/
theorem hyperbolicSurfaceUhsGroup_properlyDiscontinuous {g : ℕ} (hg : 2 ≤ g) :
    ProperlyDiscontinuousSMul (hyperbolicSurfaceUhsGroup hg) (TauCeti.UpperHalfSpace ℝ) := by
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  have hf := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg)
    (hK.image uhpToUhsHomeo.symm.continuous) (hL.image uhpToUhsHomeo.symm.continuous)
  refine (hf.image (fun q ↦ (⟨pslUpperHalfSpaceIsom q.1, q.1, q.2, rfl⟩ :
    hyperbolicSurfaceUhsGroup hg))).subset ?_
  rintro γ ⟨y, ⟨x, hxK, hy_eq⟩, hyL⟩
  obtain ⟨q, hqmem, hq⟩ := γ.2
  refine ⟨⟨q, hqmem⟩, ⟨uhpToUhsHomeo.symm y, ⟨uhpToUhsHomeo.symm x, ⟨x, hxK, rfl⟩, ?_⟩,
    ⟨y, hyL, rfl⟩⟩, Subtype.ext hq⟩
  have hy_eq' : pslUpperHalfSpaceIsom q x = y := by
    change (γ.1 : TauCeti.UpperHalfSpace ℝ → TauCeti.UpperHalfSpace ℝ) x = y at hy_eq
    rwa [← hq] at hy_eq
  rw [← hy_eq', pslUhsIsom_apply, uhpToUhsHomeo.symm_apply_apply]; rfl

/-- Freeness of `hyperbolicSurfaceUhsGroup hg` on `TauCeti.UpperHalfSpace ℝ`. -/
theorem hyperbolicSurfaceUhsGroup_isCancel {g : ℕ} (hg : 2 ≤ g) :
    IsCancelSMul (hyperbolicSurfaceUhsGroup hg) (TauCeti.UpperHalfSpace ℝ) := by
  refine ⟨fun {γ₁ γ₂ x} h ↦ ?_⟩
  obtain ⟨q₁, hq₁, hγ₁⟩ := γ₁.2; obtain ⟨q₂, hq₂, hγ₂⟩ := γ₂.2
  have h' : pslUpperHalfSpaceIsom q₁ x = pslUpperHalfSpaceIsom q₂ x := by
    change (γ₁.1 : TauCeti.UpperHalfSpace ℝ → TauCeti.UpperHalfSpace ℝ) x = γ₂.1 x at h
    rwa [← hγ₁, ← hγ₂] at h
  simp only [pslUhsIsom_apply] at h'
  have hqeq : (⟨q₁, hq₁⟩ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) •
      uhpToUhsHomeo.symm x =
      (⟨q₂, hq₂⟩ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) •
        uhpToUhsHomeo.symm x := uhpToUhsHomeo.injective h'
  have hqq := congrArg Subtype.val (IsCancelSMul.right_cancel' _ _ _ hqeq)
  exact Subtype.ext (hγ₁.symm.trans (congrArg pslUpperHalfSpaceIsom hqq |>.trans hγ₂))

/-- Homeomorphism between `TauCeti.UpperHalfPlane.HyperbolicSurface hg` and the corresponding
orbit quotient of `TauCeti.UpperHalfSpace ℝ`. -/
def hyperbolicSurfaceUhsQuotHomeo {g : ℕ} (hg : 2 ≤ g) :
    TauCeti.UpperHalfPlane.HyperbolicSurface hg ≃ₜ
      MulAction.orbitRel.Quotient (hyperbolicSurfaceUhsGroup hg) (TauCeti.UpperHalfSpace ℝ) := by
  let qB : UpperHalfPlane → MulAction.orbitRel.Quotient (hyperbolicSurfaceUhsGroup hg)
      (TauCeti.UpperHalfSpace ℝ) :=
    Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceUhsGroup hg) _) ∘ uhpToUhsHomeo
  have hqmB : Topology.IsQuotientMap qB :=
    (isOpenMap_orbitRel_quotient.comp uhpToUhsHomeo.isOpenMap).isQuotientMap
      (continuous_quotient_mk'.comp uhpToUhsHomeo.continuous)
      (Quotient.mk_surjective.comp uhpToUhsHomeo.surjective)
  have hfibB : ∀ z₁ z₂ : UpperHalfPlane,
      MulAction.orbitRel (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg)
        UpperHalfPlane z₁ z₂ ↔ qB z₁ = qB z₂ := by
    intro z₁ z₂
    constructor
    · rintro ⟨⟨q, hq⟩, hqz⟩
      exact Quotient.sound ⟨⟨pslUpperHalfSpaceIsom q, q, hq, rfl⟩, by
        change (⟨pslUpperHalfSpaceIsom q, _⟩ : hyperbolicSurfaceUhsGroup hg) •
          uhpToUhsHomeo z₂ = uhpToUhsHomeo z₁
        rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]
        change pslUpperHalfSpaceIsom q (uhpToUhsHomeo z₂) = uhpToUhsHomeo z₁
        rw [pslUhsIsom_apply, uhpToUhsHomeo.symm_apply_apply]
        exact congrArg uhpToUhsHomeo hqz⟩
    · intro h
      obtain ⟨⟨γ, q, hq, rfl⟩, hγz⟩ := Quotient.exact h
      refine ⟨⟨q, hq⟩, ?_⟩
      change (⟨pslUpperHalfSpaceIsom q, _⟩ : hyperbolicSurfaceUhsGroup hg) •
        uhpToUhsHomeo z₂ = uhpToUhsHomeo z₁ at hγz
      rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def] at hγz
      change pslUpperHalfSpaceIsom q (uhpToUhsHomeo z₂) = uhpToUhsHomeo z₁ at hγz
      rw [pslUhsIsom_apply, uhpToUhsHomeo.symm_apply_apply] at hγz
      exact uhpToUhsHomeo.injective hγz
  let qbarB := Quotient.lift qB fun _ _ h ↦ (hfibB _ _).1 h
  have hhomeoB : IsHomeomorph qbarB := isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_quotient_mk'.of_comp_isQuotientMap hqmB, fun a b hab ↦
      Quotient.inductionOn₂ a b (fun z₁ z₂ h ↦ Quotient.sound ((hfibB z₁ z₂).2 h)) hab⟩
  exact hhomeoB.homeomorph qbarB

private def complexToEuclidean2 : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := Complex.equivRealProdCLM.symm (v 0, v 1)
  left_inv z := by apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  right_inv v := by ext i; fin_cases i <;> simp [Complex.equivRealProdCLM_symm_apply]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' r z := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact Complex.continuous_re; exact Complex.continuous_im])
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))

private def e22Prod :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun v := (WithLp.toLp 2 ![v 0, v 1], WithLp.toLp 2 ![v 2, v 3])
  left_inv := fun (_, _) ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl)
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' r := fun (u, v) ↦ by
    ext i; fin_cases i <;> simp [PiLp.smul_apply]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;>
      [exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst;
       exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst;
       exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd;
       exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd])
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i <;>
        [exact PiLp.continuous_apply 2 _ 0; exact PiLp.continuous_apply 2 _ 1])).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
        fin_cases i <;>
          [exact PiLp.continuous_apply 2 _ 2; exact PiLp.continuous_apply 2 _ 3]))

private lemma isOpenEmbedding_quotKlein_ball (c : EuclideanSpace ℝ (Fin 2)) :
    IsOpenEmbedding (fun v : {x : EuclideanSpace ℝ (Fin 2) // x ∈ Metric.ball c (1 / 5 : ℝ)} ↦
      Quotient.mk (MulAction.orbitRel kleinLatSubgroup (EuclideanSpace ℝ (Fin 2))) v.1) := by
  have : ProperlyDiscontinuousSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    kleinLatSubgroup_properlyDiscontinuous
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtype_val) ?_
    (isOpenMap_orbitRel_quotient.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap)
  intro x y hxy
  obtain ⟨g, hg⟩ := Quotient.exact hxy
  beta_reduce at hg
  rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def] at hg
  obtain ⟨p, hp⟩ := (g.2 : ∃ p, kleinIsom p = g.1)
  change g.1 y.1 = x.1 at hg
  rw [← hp, kleinIsom_apply] at hg
  have h0 : x.1 0 = y.1 0 + (p.1 : ℝ) / 2 := by
    simpa only [Matrix.cons_val_zero] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg).symm
  have h1 : x.1 1 = kleinSign p.1 * y.1 1 + (p.2 : ℝ) := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg).symm
  have hdist : ‖x.1 - y.1‖ < 2 / 5 := by
    calc ‖x.1 - y.1‖ ≤ ‖x.1 - c‖ + ‖c - y.1‖ := norm_sub_le_norm_sub_add_norm_sub x.1 c y.1
      _ = dist x.1 c + dist y.1 c := by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev c y.1]
      _ < 1 / 5 + 1 / 5 := add_lt_add (Metric.mem_ball.1 x.2) (Metric.mem_ball.1 y.2)
      _ = 2 / 5 := by norm_num
  have hp1_abs : |(p.1 : ℝ)| < 1 := by
    have hc0 : |x.1 0 - y.1 0| ≤ ‖x.1 - y.1‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x.1 - y.1) 0
    have hhalf : |(p.1 : ℝ) / 2| < 2 / 5 := by
      have : (p.1 : ℝ) / 2 = x.1 0 - y.1 0 := by linarith
      rw [this]; exact hc0.trans_lt hdist
    rw [abs_div, abs_two] at hhalf; linarith
  have hp1 : p.1 = 0 := by
    have : -1 < p.1 ∧ p.1 < 1 := abs_lt.1 (by exact_mod_cast hp1_abs)
    omega
  have hp2_abs : |(p.2 : ℝ)| < 1 := by
    have hc1 : |x.1 1 - y.1 1| ≤ ‖x.1 - y.1‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x.1 - y.1) 1
    have hsign : kleinSign p.1 = 1 := by simp [hp1, kleinSign]
    have hp2eq : (p.2 : ℝ) = x.1 1 - y.1 1 := by rw [h1, hsign, one_mul]; ring
    rw [hp2eq]; exact (hc1.trans_lt hdist).trans (by norm_num)
  have hp2 : p.2 = 0 := by
    have : -1 < p.2 ∧ p.2 < 1 := abs_lt.1 (by exact_mod_cast hp2_abs)
    omega
  apply Subtype.ext; ext i; fin_cases i
  · simp [h0, hp1]
  · simp [h1, hp1, hp2, kleinSign]

private lemma homologicalOrientation_ne_neg {X : Type} [TopologicalSpace X] [T2Space X]
    (csX : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) [Nonempty X]
    (o : @TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ csX 4) :
    o ≠ -o := by
  intro hneg
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcontra := DFunLike.congr_fun hneg x₀
  rw [@TauCeti.HomologicalOrientation.neg_apply X (EuclideanSpace ℝ (Fin 4))
    _ _ _ _ _ csX 4 o x₀] at hcontra
  have hne := (@TauCeti.HomologicalOrientation.zsmul_left_injective X
    (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ csX 4 finrank_euclideanSpace_fin o x₀)
    (show (1 : ℤ) • (o x₀).val = (-1 : ℤ) • (o x₀).val by
      rw [one_zsmul, neg_one_zsmul]; exact congrArg Subtype.val hcontra)
  omega

private lemma kleinShift_comap_homologicalOrientation
    (w₀ : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (oR4 : TauCeti.HomologicalOrientation (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) 4) :
    let W := {w : ℂ // w ∈ Metric.ball w₀ r₀}
    let Y := W × EuclideanSpace ℝ (Fin 2)
    let eY : Y → EuclideanSpace ℝ (Fin 4) := fun y ↦ e22Prod (complexToEuclidean2 y.1.1, y.2)
    let heY : IsOpenEmbedding eY :=
      ((complexToEuclidean2.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
        e22Prod.toHomeomorph).isOpenEmbedding.comp
        (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
    let csY : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y :=
      @Topology.IsOpenEmbedding.singletonChartedSpace _ _ _ _
        ⟨⟨⟨w₀, Metric.mem_ball_self hr₀⟩, 0⟩⟩ _ heY
    let τHomeo : Y ≃ₜ Y := Homeomorph.prodCongr (Homeomorph.refl W)
      (kleinIsom (1, 0)).toDiffeomorph.toHomeomorph
    @TauCeti.HomologicalOrientation.comap Y Y (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csY csY 4 τHomeo
        (@TauCeti.HomologicalOrientation.comap Y (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csY inferInstance 4 eY oR4 heY)
        τHomeo.isOpenEmbedding =
      -(@TauCeti.HomologicalOrientation.comap Y (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csY inferInstance 4 eY oR4 heY) := by
  intro W Y eY heY csY τHomeo
  have : Nonempty W := ⟨⟨w₀, Metric.mem_ball_self hr₀⟩⟩
  have : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.1
    ((convex_ball w₀ r₀).isPathConnected ⟨w₀, Metric.mem_ball_self hr₀⟩)
  have : ConnectedSpace Y := inferInstance
  set oY : @TauCeti.HomologicalOrientation Y (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ csY 4 :=
    @TauCeti.HomologicalOrientation.comap Y (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csY inferInstance 4 eY oR4 heY
  rcases (@TauCeti.HomologicalOrientation.eq_or_eq_neg Y (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ csY 4 _ finrank_euclideanSpace_fin oY
      (@TauCeti.HomologicalOrientation.comap Y Y (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csY csY 4 τHomeo oY τHomeo.isOpenEmbedding)) with h | h
  · exfalso
    let U : Set (EuclideanSpace ℝ (Fin 4)) := Set.range eY
    have hUo : IsOpen U := heY.isOpen_range
    let z₀ : Y := (⟨w₀, Metric.mem_ball_self hr₀⟩, 0)
    let x₀ : EuclideanSpace ℝ (Fin 4) := eY z₀
    have hx₀ : x₀ ∈ U := ⟨z₀, rfl⟩
    let F' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, v 2, -v 3]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun r _ ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply]
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i <;>
            [exact PiLp.continuous_apply 2 _ 0; exact PiLp.continuous_apply 2 _ 1;
             exact PiLp.continuous_apply 2 _ 2; exact (PiLp.continuous_apply 2 _ 3).neg]) }
    let shift : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1 / 2, 0]
    let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v ↦ F' v + shift
    have heτ : ∀ y : Y, eY (τHomeo y) = F (eY y) := fun ⟨w, v⟩ ↦ by
      change e22Prod (complexToEuclidean2 w.1, kleinIsom (1, 0) v) = _
      rw [kleinIsom_apply]
      ext i; fin_cases i <;>
        simp [eY, e22Prod, complexToEuclidean2, F, F', shift, kleinSign]
    have hdet : F'.det = -1 := by
      let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      change LinearMap.det F'.toLinearMap = -1
      rw [← LinearMap.det_toMatrix b]
      have hmat : LinearMap.toMatrix b b F'.toLinearMap = Matrix.diagonal ![1, 1, 1, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [b, LinearMap.toMatrix_apply, F', Matrix.diagonal]
      rw [hmat, Matrix.det_diagonal]; simp [Fin.prod_univ_four]
    have hdet_neg : F'.det < 0 := by rw [hdet]; norm_num
    have hf : HasFDerivAt F F' x₀ := F'.hasFDerivAt.add_const shift
    have hfU : ContinuousOn F U := (F'.continuous.add continuous_const).continuousOn
    have hFinj : Function.Injective F := fun a b hab ↦ by
      have hc : ∀ i : Fin 4, F a i = F b i := fun i ↦ congrArg (· i) hab
      ext i; fin_cases i <;> dsimp <;>
        [have hi := hc 0; have hi := hc 1; have hi := hc 2; have hi := hc 3] <;>
        simp [F, F', shift] at hi <;> linarith
    have hfx : ∀ w ∈ U, F w = F x₀ → w = x₀ := fun _ _ hw ↦ hFinj hw
    have hjac := TauCeti.localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (hUo.mem_nhds hx₀) hfU hf hdet_neg.ne hfx 4
    rw [sign_neg hdet_neg, SignType.coe_neg, SignType.coe_one, neg_one_zsmul] at hjac
    have hτ := oR4.localIndex_addRight finrank_euclideanSpace_fin (F x₀ - x₀) x₀
    rw [oR4.localIndex_eq_iff oR4 finrank_euclideanSpace_fin _
      (y := F x₀) (add_sub_cancel _ _) hUo hx₀
      (fun z _ hfz ↦ (add_sub_cancel_right z (F x₀ - x₀)).symm.trans
        ((congrArg (· - (F x₀ - x₀)) (hfz : z + (F x₀ - x₀) = F x₀)).trans
          (sub_sub_cancel _ _)))] at hτ
    have eτ : ContinuousMap.restrict U (ContinuousMap.addRight (F x₀ - x₀)) =
        ⟨fun y : U ↦ F x₀ + (y - x₀), by fun_prop⟩ :=
      ContinuousMap.ext fun y ↦ by
        simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_addRight, ContinuousMap.coe_mk]
        abel
    simp only [eτ, one_smul] at hτ
    have hneg_val :
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (⟨U.domRestrict F, hfU.domRestrict⟩ : C(U, EuclideanSpace ℝ (Fin 4)))
          (S := {⟨x₀, hx₀⟩}) (T := {F x₀}) (fun y hy ↦ Subtype.ext (hfx y y.2 hy)) 4
          ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x₀, hx₀⟩ 4).symm
            (oR4 x₀)).val = -(oR4 (F x₀)).val := by
      have happ := congrArg (fun m ↦ (ModuleCat.Hom.hom m)
        ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x₀, hx₀⟩ 4).symm
          (oR4 x₀)).val) hjac
      rw [ModuleCat.hom_neg, LinearMap.neg_apply] at happ
      exact happ.trans (congrArg Neg.neg hτ)
    let FHomeo : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
      { toFun := F
        invFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, v 2 - 1 / 2, -v 3]
        left_inv := fun v ↦ by ext i; fin_cases i <;> simp [F, F', shift]
        right_inv := fun v ↦ by ext i; fin_cases i <;> simp [F, F', shift]
        continuous_toFun := F'.continuous.add continuous_const
        continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i <;>
            [exact PiLp.continuous_apply 2 _ 0; exact PiLp.continuous_apply 2 _ 1;
             exact (PiLp.continuous_apply 2 _ 2).sub continuous_const;
             exact (PiLp.continuous_apply 2 _ 3).neg]) }
    have hcomp_open : IsOpenEmbedding (U.domRestrict F) :=
      FHomeo.isOpenEmbedding.comp hUo.isOpenEmbedding_subtypeVal
    let g : Y → U := fun y ↦ ⟨eY y, ⟨y, rfl⟩⟩
    have hg : IsOpenEmbedding g :=
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (heY.continuous.subtype_mk _) (fun _ _ hab ↦ heY.injective (congrArg Subtype.val hab))
        fun V hV ↦ by
          rw [isOpen_induced_iff]; refine ⟨eY '' V, heY.isOpenMap V hV, ?_⟩
          ext ⟨u, hu⟩; simp [g, Subtype.ext_iff]
    have : Nonempty U := ⟨⟨x₀, hx₀⟩⟩
    let csU : ChartedSpace (EuclideanSpace ℝ (Fin 4)) U :=
      hUo.isOpenEmbedding_subtypeVal.singletonChartedSpace
    have ho_eq : @TauCeti.HomologicalOrientation.comap U (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU inferInstance 4 Subtype.val oR4
        hUo.isOpenEmbedding_subtypeVal =
        @TauCeti.HomologicalOrientation.comap U (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU inferInstance 4 (U.domRestrict F) oR4
          hcomp_open := by
      have h1 : @TauCeti.HomologicalOrientation.comap Y U (EuclideanSpace ℝ (Fin 4))
          _ _ _ _ _ _ _ csY csU 4 g
          (@TauCeti.HomologicalOrientation.comap U (EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU inferInstance 4 Subtype.val oR4
            hUo.isOpenEmbedding_subtypeVal) hg = oY := by
        rw [@TauCeti.HomologicalOrientation.comap_comap Y U (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ _ _ csY csU inferInstance 4 g oR4 Subtype.val
          hUo.isOpenEmbedding_subtypeVal hg]
      have h2 : @TauCeti.HomologicalOrientation.comap Y U (EuclideanSpace ℝ (Fin 4))
          _ _ _ _ _ _ _ csY csU 4 g
          (@TauCeti.HomologicalOrientation.comap U (EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU inferInstance 4 (U.domRestrict F) oR4
            hcomp_open) hg = oY := by
        rw [@TauCeti.HomologicalOrientation.comap_comap Y U (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ _ _ csY csU inferInstance 4 g oR4
          (U.domRestrict F) hcomp_open hg,
          @TauCeti.HomologicalOrientation.comap_congr Y (EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csY inferInstance 4 _ oR4 _
            (hcomp_open.comp hg) (heY.comp τHomeo.isOpenEmbedding) (funext fun y ↦ (heτ y).symm),
          ← @TauCeti.HomologicalOrientation.comap_comap Y Y (EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ _ _ csY csY inferInstance 4 τHomeo oR4 eY
            heY τHomeo.isOpenEmbedding]
        simpa only [oY] using h
      ext u
      obtain ⟨y, rfl⟩ := (show Function.Surjective g from fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩) u
      have hy3 := DFunLike.congr_fun (h1.trans h2.symm) y
      simp only [@TauCeti.HomologicalOrientation.comap_apply Y U (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csY csU 4 g _ hg y] at hy3
      exact congrArg Subtype.val ((hg.localOrientationEquiv y 4).symm.injective hy3)
    have hloc_eq :
        (hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x₀, hx₀⟩ 4).symm (oR4 x₀) =
        (hcomp_open.localOrientationEquiv ⟨x₀, hx₀⟩ 4).symm
          (oR4 (U.domRestrict F ⟨x₀, hx₀⟩)) := by
      simpa only [@TauCeti.HomologicalOrientation.comap_apply U (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU inferInstance 4] using
        DFunLike.congr_fun ho_eq ⟨x₀, hx₀⟩
    have hpos_val :
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (⟨U.domRestrict F, hfU.domRestrict⟩ : C(U, EuclideanSpace ℝ (Fin 4)))
          (S := {⟨x₀, hx₀⟩}) (T := {F x₀}) (fun y hy ↦ Subtype.ext (hfx y y.2 hy)) 4
          ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x₀, hx₀⟩ 4).symm
            (oR4 x₀)).val = (oR4 (F x₀)).val := by
      rw [hloc_eq]; exact hcomp_open.localHomologyMap_localOrientationEquiv_symm ⟨x₀, hx₀⟩ _ _
    have hne := oR4.zsmul_left_injective finrank_euclideanSpace_fin (F x₀)
      (show (1 : ℤ) • (oR4 (F x₀)).val = (-1 : ℤ) • (oR4 (F x₀)).val by
        rw [one_zsmul, neg_one_zsmul]; exact hpos_val.symm.trans hneg_val)
    omega
  · exact h

private lemma kleinBallOverlapIff
    {B W : Type} [TopologicalSpace B] [TopologicalSpace W] [T2Space W] [PathConnectedSpace W]
    (csY : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (W × EuclideanSpace ℝ (Fin 2)))
    (eY : W × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)) (heY : IsOpenEmbedding eY)
    (w₀ : W) (fW : W → B) (hfW : IsOpenEmbedding fW)
    (tM : T2Space (B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2))))
    (csM : ChartedSpace (EuclideanSpace ℝ (Fin 4))
      (B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2))))
    (o : @TauCeti.HomologicalOrientation
      (B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace ℝ (Fin 4)) _ tM _ _ _ csM 4)
    (oY : @TauCeti.HomologicalOrientation (W × EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ csY 4)
    (ca cb vab : EuclideanSpace ℝ (Fin 2))
    (hva : vab ∈ Metric.ball ca (1 / 5 : ℝ)) (hvb : vab ∈ Metric.ball cb (1 / 5 : ℝ)) :
    let qK : EuclideanSpace ℝ (Fin 2) →
        MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
      Quotient.mk (MulAction.orbitRel kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)))
    let ia : W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball ca (1 / 5 : ℝ)} →
        W × EuclideanSpace ℝ (Fin 2) := Prod.map id Subtype.val
    let ib : W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball cb (1 / 5 : ℝ)} →
        W × EuclideanSpace ℝ (Fin 2) := Prod.map id Subtype.val
    let hia : IsOpenEmbedding ia := IsOpenEmbedding.id.prodMap
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    let hib : IsOpenEmbedding ib := IsOpenEmbedding.id.prodMap
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    let ja : W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball ca (1 / 5 : ℝ)} →
        B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
      Prod.map fW (fun v ↦ qK v.1)
    let jb : W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball cb (1 / 5 : ℝ)} →
        B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
      Prod.map fW (fun v ↦ qK v.1)
    let hja : IsOpenEmbedding ja := hfW.prodMap (isOpenEmbedding_quotKlein_ball ca)
    let hjb : IsOpenEmbedding jb := hfW.prodMap (isOpenEmbedding_quotKlein_ball cb)
    let csA : ChartedSpace (EuclideanSpace ℝ (Fin 4))
        (W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball ca (1 / 5 : ℝ)}) :=
      @Topology.IsOpenEmbedding.singletonChartedSpace _ _ _ _
        ⟨⟨w₀, ⟨ca, Metric.mem_ball_self (by norm_num)⟩⟩⟩ _ (heY.comp hia)
    let csB : ChartedSpace (EuclideanSpace ℝ (Fin 4))
        (W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball cb (1 / 5 : ℝ)}) :=
      @Topology.IsOpenEmbedding.singletonChartedSpace _ _ _ _
        ⟨⟨w₀, ⟨cb, Metric.mem_ball_self (by norm_num)⟩⟩⟩ _ (heY.comp hib)
    @TauCeti.HomologicalOrientation.comap _ _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ tM _ _ _ csA csM 4 ja o hja =
      @TauCeti.HomologicalOrientation.comap _ (W × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csA csY 4 ia oY hia ↔
    @TauCeti.HomologicalOrientation.comap _ _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ tM _ _ _ csB csM 4 jb o hjb =
      @TauCeti.HomologicalOrientation.comap _ (W × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csB csY 4 ib oY hib := by
  intro qK ia ib hia hib ja jb hja hjb csA csB
  have : PathConnectedSpace {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball ca (1 / 5 : ℝ)} :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_ball ca (1 / 5 : ℝ)).isPathConnected ⟨ca, Metric.mem_ball_self (by norm_num)⟩)
  have : PathConnectedSpace {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball cb (1 / 5 : ℝ)} :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_ball cb (1 / 5 : ℝ)).isPathConnected ⟨cb, Metric.mem_ball_self (by norm_num)⟩)
  let Bab :=
    {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball ca (1 / 5 : ℝ) ∩ Metric.ball cb (1 / 5 : ℝ)}
  let ka : W × Bab → W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball ca (1 / 5 : ℝ)} :=
    Prod.map id (fun v ↦ ⟨v.1, v.2.1⟩)
  let kb : W × Bab → W × {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball cb (1 / 5 : ℝ)} :=
    Prod.map id (fun v ↦ ⟨v.1, v.2.2⟩)
  have isOpen_sub : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))}
      (f : Bab → {v : EuclideanSpace ℝ (Fin 2) // v ∈ S}), (∀ v, (f v).1 = v.1) →
      Continuous f → IsOpenEmbedding f := fun f hf hc ↦
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc
      (fun _ _ h ↦ Subtype.ext (by simpa [hf] using congrArg Subtype.val h)) fun V hV ↦ by
        rw [isOpen_induced_iff]
        refine ⟨_,
          (Metric.isOpen_ball.inter Metric.isOpen_ball).isOpenEmbedding_subtypeVal.isOpenMap V hV,
          ?_⟩
        ext ⟨x, hx⟩
        exact ⟨fun ⟨⟨x', hx'⟩, hx'V, hx'eq⟩ ↦
            ⟨⟨x', hx'⟩, hx'V, Subtype.ext ((hf _).trans hx'eq)⟩,
          fun ⟨⟨x', hx'⟩, hx'V, heq⟩ ↦
            ⟨⟨x', hx'⟩, hx'V, (hf _).symm.trans (congrArg Subtype.val heq)⟩⟩
  have hka : IsOpenEmbedding ka := IsOpenEmbedding.id.prodMap
    (isOpen_sub (fun v ↦ ⟨v.1, v.2.1⟩) (fun _ ↦ rfl) (continuous_subtype_val.subtype_mk _))
  have hkb : IsOpenEmbedding kb := IsOpenEmbedding.id.prodMap
    (isOpen_sub (fun v ↦ ⟨v.1, v.2.2⟩) (fun _ ↦ rfl) (continuous_subtype_val.subtype_mk _))
  have : Nonempty (W × Bab) := ⟨⟨w₀, ⟨vab, hva, hvb⟩⟩⟩
  let csU : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (W × Bab) :=
    (heY.comp (hia.comp hka)).singletonChartedSpace
  have hj_eq : (@TauCeti.HomologicalOrientation.comap (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ csU csA 4 ka (@TauCeti.HomologicalOrientation.comap _ _
        (EuclideanSpace ℝ (Fin 4)) _ _ _ tM _ _ _ csA csM 4 ja o hja) hka) =
      (@TauCeti.HomologicalOrientation.comap (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csU csB 4 kb (@TauCeti.HomologicalOrientation.comap _ _
          (EuclideanSpace ℝ (Fin 4)) _ _ _ tM _ _ _ csB csM 4 jb o hjb) hkb) := by
    rw [@TauCeti.HomologicalOrientation.comap_comap (W × Bab) _ _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ tM _ _ _ csU csA csM 4 ka o ja hja hka,
      @TauCeti.HomologicalOrientation.comap_comap (W × Bab) _ _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ tM _ _ _ csU csB csM 4 kb o jb hjb hkb]
  have hi_eq : (@TauCeti.HomologicalOrientation.comap (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ csU csA 4 ka (@TauCeti.HomologicalOrientation.comap _
        (W × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csA csY 4 ia oY
        hia) hka) =
      (@TauCeti.HomologicalOrientation.comap (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csU csB 4 kb (@TauCeti.HomologicalOrientation.comap _
          (W × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csB csY 4 ib oY
          hib) hkb) := by
    rw [@TauCeti.HomologicalOrientation.comap_comap (W × Bab) _ (W × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ _ _ csU csA csY 4 ka oY ia hia hka,
      @TauCeti.HomologicalOrientation.comap_comap (W × Bab) _ (W × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ _ _ csU csB csY 4 kb oY ib hib hkb]
  have hneq := homologicalOrientation_ne_neg csU
  rcases (@TauCeti.HomologicalOrientation.eq_or_eq_neg _ (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ csA 4 _ finrank_euclideanSpace_fin
      (@TauCeti.HomologicalOrientation.comap _ _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ tM _ _ _ csA csM 4 ja o hja)
      (@TauCeti.HomologicalOrientation.comap _ (W × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csA csY 4 ia oY hia)) with ha | ha <;>
    rcases (@TauCeti.HomologicalOrientation.eq_or_eq_neg _ (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ csB 4 _ finrank_euclideanSpace_fin
      (@TauCeti.HomologicalOrientation.comap _ _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ tM _ _ _ csB csM 4 jb o hjb)
      (@TauCeti.HomologicalOrientation.comap _ (W × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csB csY 4 ib oY hib)) with hb | hb
  · exact ⟨fun _ ↦ hb.symm, fun _ ↦ ha.symm⟩
  · exfalso
    have c1 := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × Bab) _
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU csA 4 ka x hka) ha
    have c2 := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × Bab) _
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU csB 4 kb x hkb) hb
    rw [@TauCeti.HomologicalOrientation.comap_neg (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ csU csB 4 kb _ hkb] at c2
    exact hneq _ (c1.trans (hj_eq.trans ((neg_eq_iff_eq_neg.1 c2.symm).trans
      (congrArg Neg.neg hi_eq.symm))))
  · exfalso
    have c1 := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × Bab) _
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU csA 4 ka x hka) ha
    have c2 := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × Bab) _
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU csB 4 kb x hkb) hb
    rw [@TauCeti.HomologicalOrientation.comap_neg (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ csU csA 4 ka _ hka] at c1
    exact hneq _ (c1.trans (congrArg Neg.neg (hj_eq.trans (c2.symm.trans hi_eq.symm))))
  · exact ⟨fun h' ↦ absurd h' (fun hh ↦ hneq _ (by
      have hc := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × Bab) _
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU csA 4 ka x hka) (hh.trans ha)
      rwa [@TauCeti.HomologicalOrientation.comap_neg (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csU csA 4 ka _ hka] at hc)),
      fun h' ↦ absurd h' (fun hh ↦ hneq _ (by
      have hc := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × Bab) _
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csU csB 4 kb x hkb) (hh.trans hb)
      rwa [@TauCeti.HomologicalOrientation.comap_neg (W × Bab) _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ csU csB 4 kb _ hkb] at hc))⟩

/-- Any product `B × K` of a nonempty Hausdorff complex 1-charted space `B` and the Klein bottle
`K = ℝ² / kleinLatSubgroup` admits no four-dimensional homological orientation. -/
theorem kleinQuot_prod_not_homologicalOrientation
    {B : Type} [TopologicalSpace B] [T2Space B] [Nonempty B] [ChartedSpace ℂ B]
    (csM : ChartedSpace (EuclideanSpace ℝ (Fin 4))
      (B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)))) :
    let _ := csM
    have : ProperlyDiscontinuousSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
      kleinLatSubgroup_properlyDiscontinuous
    have : IsCancelSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) := kleinLatSubgroup_isCancel
    IsEmpty (@TauCeti.HomologicalOrientation
      (B × MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ csM 4) := by
  have : ProperlyDiscontinuousSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    kleinLatSubgroup_properlyDiscontinuous
  have : IsCancelSMul kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)) := kleinLatSubgroup_isCancel
  refine ⟨fun o ↦ ?_⟩
  let K := MulAction.orbitRel.Quotient kleinLatSubgroup (EuclideanSpace ℝ (Fin 2))
  let M := B × K; obtain ⟨b₀⟩ := ‹Nonempty B›
  let φ : OpenPartialHomeomorph B ℂ := chartAt ℂ b₀
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ b₀)
    (φ.map_source (mem_chart_source ℂ b₀))
  let W := {w : ℂ // w ∈ Metric.ball (φ b₀) r₀}; let w₀ : W := ⟨φ b₀, Metric.mem_ball_self hr₀⟩
  have hφ_symm : IsOpenEmbedding (fun w : W ↦ φ.symm w.1) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (φ.continuousOn_symm.comp_continuous continuous_subtype_val fun w ↦ hball w.2)
      (fun w₁ w₂ h ↦ Subtype.ext (by
        have h' := congrArg φ h; rwa [φ.right_inv (hball w₁.2), φ.right_inv (hball w₂.2)] at h'))
      fun U hU ↦ by
        have himg : (fun w : W ↦ φ.symm w.1) '' U = φ.source ∩ φ ⁻¹' (Subtype.val '' U) := by
          ext b; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨w, hw, hbw⟩ ↦ hbw ▸ ⟨φ.map_target (hball w.2), w, hw,
              (φ.right_inv (hball w.2)).symm⟩,
            fun ⟨hb, w, hw, hbw⟩ ↦ ⟨w, hw, by rw [hbw, φ.left_inv hb]⟩⟩
        rw [himg]; exact φ.continuousOn.isOpen_inter_preimage φ.open_source
          (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap U hU)
  let Y := W × EuclideanSpace ℝ (Fin 2)
  let eY : Y → EuclideanSpace ℝ (Fin 4) := fun y ↦ e22Prod (complexToEuclidean2 y.1.1, y.2)
  have heY : IsOpenEmbedding eY :=
    ((complexToEuclidean2.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
      e22Prod.toHomeomorph).isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  have : Nonempty Y := ⟨⟨w₀, 0⟩⟩
  let csY : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y := heY.singletonChartedSpace
  obtain ⟨oR4⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin 4)) (E := EuclideanSpace ℝ (Fin 4)) finrank_euclideanSpace_fin
  let oY : @TauCeti.HomologicalOrientation Y (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ csY 4 :=
    @TauCeti.HomologicalOrientation.comap Y (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ csY inferInstance 4 eY oR4 heY
  let τHomeo : Y ≃ₜ Y := Homeomorph.prodCongr (Homeomorph.refl W)
    (kleinIsom (1, 0)).toDiffeomorph.toHomeomorph
  have hoτ : @TauCeti.HomologicalOrientation.comap Y Y (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ csY csY 4 τHomeo oY τHomeo.isOpenEmbedding = -oY :=
    kleinShift_comap_homologicalOrientation (φ b₀) hr₀ oR4
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let B₀ := {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball c₀ (1 / 5 : ℝ)}
  let B₂ := {v : EuclideanSpace ℝ (Fin 2) // v ∈ Metric.ball c₂ (1 / 5 : ℝ)}
  let qK : EuclideanSpace ℝ (Fin 2) → K :=
    Quotient.mk (MulAction.orbitRel kleinLatSubgroup (EuclideanSpace ℝ (Fin 2)))
  let i₀ : W × B₀ → Y := Prod.map id Subtype.val
  let i₂ : W × B₂ → Y := Prod.map id Subtype.val
  have hi₀ : IsOpenEmbedding i₀ :=
    IsOpenEmbedding.id.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have hi₂ : IsOpenEmbedding i₂ :=
    IsOpenEmbedding.id.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let j₀ : W × B₀ → M := Prod.map (fun w : W ↦ φ.symm w.1) (fun v : B₀ ↦ qK v.1)
  let j₂ : W × B₂ → M := Prod.map (fun w : W ↦ φ.symm w.1) (fun v : B₂ ↦ qK v.1)
  have hj₀ : IsOpenEmbedding j₀ := hφ_symm.prodMap (isOpenEmbedding_quotKlein_ball c₀)
  have hj₂ : IsOpenEmbedding j₂ := hφ_symm.prodMap (isOpenEmbedding_quotKlein_ball c₂)
  have : Nonempty (W × B₀) := ⟨⟨w₀, ⟨c₀, Metric.mem_ball_self (by norm_num)⟩⟩⟩
  have : Nonempty (W × B₂) := ⟨⟨w₀, ⟨c₂, Metric.mem_ball_self (by norm_num)⟩⟩⟩
  let cs0 : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (W × B₀) :=
    (heY.comp hi₀).singletonChartedSpace
  let cs2 : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (W × B₂) :=
    (heY.comp hi₂).singletonChartedSpace
  have : PathConnectedSpace W :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_ball (φ b₀) r₀).isPathConnected ⟨_, w₀.2⟩)
  have : PathConnectedSpace B₀ := isPathConnected_iff_pathConnectedSpace.1
    ((convex_ball c₀ (1 / 5 : ℝ)).isPathConnected ⟨c₀, Metric.mem_ball_self (by norm_num)⟩)
  have : PathConnectedSpace B₂ := isPathConnected_iff_pathConnectedSpace.1
    ((convex_ball c₂ (1 / 5 : ℝ)).isPathConnected ⟨c₂, Metric.mem_ball_self (by norm_num)⟩)
  have hv_ball : ∀ a b : ℝ, (a - b) ^ 2 = (1 / 8 : ℝ) ^ 2 →
      WithLp.toLp 2 ![a, 0] ∈ Metric.ball (WithLp.toLp 2 ![b, 0]) (1 / 5 : ℝ) := fun a b hab ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 ![a, 0] - WithLp.toLp 2 ![b, 0]‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hab]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, 0] - WithLp.toLp 2 ![b, 0])]
  let v₀₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 8, 0]
  let v₁₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 8, 0]
  have eq02 := (kleinBallOverlapIff csY eY heY w₀ (fun w : W ↦ φ.symm w.1) hφ_symm inferInstance
    csM o oY c₀ c₁ v₀₁ (hv_ball _ _ (by norm_num)) (hv_ball _ _ (by norm_num))).trans
    (kleinBallOverlapIff csY eY heY w₀ (fun w : W ↦ φ.symm w.1) hφ_symm inferInstance
      csM o oY c₁ c₂ v₁₂ (hv_ball _ _ (by norm_num)) (hv_ball _ _ (by norm_num)))
  have hnorm_mem : ∀ u v ca cb : EuclideanSpace ℝ (Fin 2),
      ‖u - cb‖ ^ 2 = ‖v - ca‖ ^ 2 → v ∈ Metric.ball ca (1 / 5 : ℝ) →
      u ∈ Metric.ball cb (1 / 5 : ℝ) := fun u v ca cb hsq hv ↦ by
    have hv' : ‖v - ca‖ < 1 / 5 := by simpa [dist_eq_norm] using hv
    rw [Metric.mem_ball, dist_eq_norm]
    rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq]
  have ht02_mem : ∀ p : W × B₀, kleinIsom (1, 0) p.2.1 ∈ Metric.ball c₂ (1 / 5 : ℝ) := fun p ↦
    hnorm_mem _ p.2.1 c₀ c₂ (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, kleinIsom_apply]
      simp [Fin.sum_univ_two, c₀, c₂, kleinSign]) p.2.2
  have ht02_inv_mem : ∀ p : W × B₂,
      WithLp.toLp 2 ![p.2.1 0 - 1 / 2, -p.2.1 1] ∈ Metric.ball c₀ (1 / 5 : ℝ) := fun p ↦
    hnorm_mem _ p.2.1 c₂ c₀ (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, c₀, c₂]) p.2.2
  let t₀₂ : W × B₀ ≃ₜ W × B₂ :=
    { toFun := fun p ↦ (p.1, ⟨kleinIsom (1, 0) p.2.1, ht02_mem p⟩)
      invFun := fun p ↦ (p.1, ⟨WithLp.toLp 2 ![p.2.1 0 - 1 / 2, -p.2.1 1], ht02_inv_mem p⟩)
      left_inv := fun (_, _) ↦ Prod.ext rfl (Subtype.ext (by
        ext i; fin_cases i <;> simp [kleinIsom_apply, kleinSign]))
      right_inv := fun (_, _) ↦ Prod.ext rfl (Subtype.ext (by
        ext i; fin_cases i <;> simp [kleinIsom_apply, kleinSign]))
      continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk
        ((kleinIsom (1, 0)).toDiffeomorph.continuous.comp
          (continuous_subtype_val.comp continuous_snd)) ht02_mem)
      continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i <;>
            [exact ((PiLp.continuous_apply 2 _ 0).comp
              (continuous_subtype_val.comp continuous_snd)).sub continuous_const;
             exact ((PiLp.continuous_apply 2 _ 1).comp
              (continuous_subtype_val.comp continuous_snd)).neg])) ht02_inv_mem) }
  let oj0 := @TauCeti.HomologicalOrientation.comap _ M _ _ _ _ _ _ _ _ cs0 csM 4 j₀ o hj₀
  let oj2 := @TauCeti.HomologicalOrientation.comap _ M _ _ _ _ _ _ _ _ cs2 csM 4 j₂ o hj₂
  let oy0 := @TauCeti.HomologicalOrientation.comap _ Y _ _ _ _ _ _ _ _ cs0 csY 4 i₀ oY hi₀
  let oy2 := @TauCeti.HomologicalOrientation.comap _ Y _ _ _ _ _ _ _ _ cs2 csY 4 i₂ oY hi₂
  have hj_shift : (@TauCeti.HomologicalOrientation.comap (W × B₀) (W × B₂)
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ cs0 cs2 4 t₀₂ oj2 t₀₂.isOpenEmbedding) = oj0 := by
    dsimp [oj0, oj2]
    rw [@TauCeti.HomologicalOrientation.comap_comap (W × B₀) (W × B₂) M (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ _ _ cs0 cs2 csM 4 t₀₂ o j₂ hj₂ t₀₂.isOpenEmbedding]
    refine @TauCeti.HomologicalOrientation.comap_congr (W × B₀) M (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ cs0 csM 4 _ o _ _ _ (funext fun ⟨w, v⟩ ↦ Prod.ext rfl
        (Quotient.sound ⟨⟨kleinIsom (1, 0), ⟨(1, 0), rfl⟩⟩, by
          beta_reduce; rw [Subgroup.smul_def, TauCeti.RiemannianIsometry.smul_def]⟩))
  have hi_shift : (@TauCeti.HomologicalOrientation.comap (W × B₀) (W × B₂)
      (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ cs0 cs2 4 t₀₂ oy2 t₀₂.isOpenEmbedding) = -oy0 := by
    dsimp [oy0, oy2]
    rw [@TauCeti.HomologicalOrientation.comap_comap (W × B₀) (W × B₂) Y (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ _ _ cs0 cs2 csY 4 t₀₂ oY i₂ hi₂ t₀₂.isOpenEmbedding]
    have h1 : @TauCeti.HomologicalOrientation.comap (W × B₀) Y (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ cs0 csY 4 (i₂ ∘ t₀₂) oY (hi₂.comp t₀₂.isOpenEmbedding) =
        @TauCeti.HomologicalOrientation.comap (W × B₀) Y (EuclideanSpace ℝ (Fin 4))
          _ _ _ _ _ _ _ cs0 csY 4 i₀ (@TauCeti.HomologicalOrientation.comap Y Y
            (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ csY csY 4 τHomeo oY
            τHomeo.isOpenEmbedding) hi₀ := by
      rw [@TauCeti.HomologicalOrientation.comap_comap (W × B₀) Y Y (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ _ _ cs0 csY csY 4 i₀ oY τHomeo τHomeo.isOpenEmbedding hi₀]
      exact @TauCeti.HomologicalOrientation.comap_congr (W × B₀) Y (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ _ _ cs0 csY 4 _ oY _ _ _ rfl
    rw [h1, hoτ, @TauCeti.HomologicalOrientation.comap_neg (W × B₀) Y (EuclideanSpace ℝ (Fin 4))
      _ _ _ _ _ _ _ cs0 csY 4 i₀ oY hi₀]
  have hcontra : oy0 = -oy0 := by
    rcases (@TauCeti.HomologicalOrientation.eq_or_eq_neg _ (EuclideanSpace ℝ (Fin 4))
        _ _ _ _ _ cs0 4 _ finrank_euclideanSpace_fin oj0 oy0) with h0 | h0
    · have ht := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × B₀) (W × B₂)
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ cs0 cs2 4 t₀₂ x t₀₂.isOpenEmbedding)
        (eq02.1 h0.symm)
      rw [hj_shift, hi_shift] at ht; exact h0.trans ht
    · have h2 : oj2 = -oy2 := by
        rcases (@TauCeti.HomologicalOrientation.eq_or_eq_neg _ (EuclideanSpace ℝ (Fin 4))
            _ _ _ _ _ cs2 4 _ finrank_euclideanSpace_fin oj2 oy2) with h2' | h2'
        · exfalso; have h0' := eq02.2 h2'.symm
          change oj0 = oy0 at h0'; rw [h0'] at h0; exact homologicalOrientation_ne_neg cs0 oy0 h0
        · exact by rw [h2', neg_neg]
      have ht := congrArg (fun x ↦ @TauCeti.HomologicalOrientation.comap (W × B₀) (W × B₂)
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ cs0 cs2 4 t₀₂ x t₀₂.isOpenEmbedding) h2
      rw [hj_shift, @TauCeti.HomologicalOrientation.comap_neg (W × B₀) (W × B₂)
        (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ _ _ cs0 cs2 4 t₀₂ oy2 t₀₂.isOpenEmbedding,
        hi_shift, neg_neg] at ht
      exact h0.trans (congrArg Neg.neg ht)
  exact homologicalOrientation_ne_neg cs0 oy0 hcontra

end FourManifold

end LowDimTopology

end PaperLib

end
