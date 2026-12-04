module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.PiolaRTInterp

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Local Physical-Triangle Trace, Integration by Parts, and Raviart–Thomas Approximation

Develops the physical-triangle edge trace, $W^{1,2}(T)$ integration by parts, contravariant Piola
Sobolev pullbacks, and Raviart–Thomas interpolant `trianglePiolaRTInterpL` on any nondegenerate
planar triangle `T : Affine.Triangle ℝ Vec2`:

1. **Physical-edge Sobolev trace (`triangleEdgeTrace`) and integration by parts**:
   bounded linear trace `TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ] Lp ℝ 2
   (μHE[1].restrict (triangleEdge T i))`, agreement with `ContinuousOn` boundary values
   (`triangleEdgeTrace_ae_eq_of_continuousOn`), and divergence-theorem integration by parts on
   `openTriangle T` (`setIntegral_openTriangle_fderiv_mul_add_inner_grad`).
2. **Contravariant Piola pullbacks (`trianglePiolaPullW1pL`, `trianglePiolaPullWkpL`)** and
   **local Raviart–Thomas interpolant (`trianglePiolaRTInterpL`)**:
   definition via `trianglePiolaPushRTEquiv` and `refRTInterpL`, edge normal-trace moment
   preservation (`setIntegral_triangleEdge_trianglePiolaRTInterpL_mul`), elementwise
   $\mathcal{P}_k$-divergence preservation (`setIntegral_divVec2_trianglePiolaRTInterpL_mul`), and
   $O(h_T^m)$ $L^2(T)$ approximation under $\sigma$-shape-regularity
   (`exists_trianglePiola_rtInterp_approx_bound`).

## Main declarations

* `FiniteElement.SimplicialSobolev.triangleEdgeTrace`,
  `FiniteElement.SimplicialSobolev.triangleEdgeTrace_ae_eq_of_continuousOn`,
  `FiniteElement.SimplicialSobolev.setIntegral_openTriangle_fderiv_mul_add_inner_grad`.
* `FiniteElement.SimplicialSobolev.trianglePiolaPullW1pL`,
  `FiniteElement.SimplicialSobolev.trianglePiolaPullWkpL`,
  `FiniteElement.SimplicialSobolev.trianglePiolaRTInterpL`,
  `FiniteElement.SimplicialSobolev.trianglePiolaRTInterpL_def`.
* `FiniteElement.SimplicialSobolev.setIntegral_triangleEdge_trianglePiolaRTInterpL_mul`,
  `FiniteElement.SimplicialSobolev.setIntegral_divVec2_trianglePiolaRTInterpL_mul`,
  `FiniteElement.SimplicialSobolev.exists_trianglePiola_rtInterp_approx_bound`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section LocalRTApprox

private lemma inner_vec2_left (a₀ a₁ : ℝ) (u : Vec2) :
    ⟪vec2 a₀ a₁, u⟫_ℝ = a₀ * u 0 + a₁ * u 1 := by
  conv_lhs => rw [← vec2_eta u, inner_vec2]

private lemma memLp_of_cont_isBounded {E : Type*} [NormedAddCommGroup E]
    {S : Set Vec2} (hSm : MeasurableSet S) (hSb : IsBounded S)
    {f : Vec2 → E} (hf : Continuous f) : MemLp f 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hSb.isCompact_closure.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hSm).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma isCompact_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsCompact (triangleEdge T i) := by
  rw [triangleEdge_def, segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private instance instIsFiniteMeasureTriangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_triangleEdge]
      exact ENNReal.ofReal_lt_top⟩

private instance instIsFiniteMeasureRefFacet (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩

private lemma memLp_of_continuous_of_isCompact {K : Set Vec2} (hK : IsCompact K)
    {μ : Measure Vec2} [IsFiniteMeasure (μ.restrict K)] {g : Vec2 → ℝ} (hg : Continuous g) :
    MemLp g 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hx ↦ hC x hx))

private lemma memLp_triangleEdge_of_continuous (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {g : Vec2 → ℝ} (hg : Continuous g) :
    MemLp g 2 ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  memLp_of_continuous_of_isCompact (isCompact_triangleEdge T i) hg

private lemma memLp_refFacet_of_continuous (i : Fin 3) {g : Vec2 → ℝ} (hg : Continuous g) :
    MemLp g 2 ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
  memLp_of_continuous_of_isCompact (isCompact_refFacet i) hg

private lemma continuous_lp_mul_integral {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : Measure Vec2} (L : X →L[ℝ] Lp ℝ 2 μ) {g : Vec2 → ℝ}
    (hg : MemLp g 2 μ) :
    Continuous (fun u : X ↦ ∫ y, (L u : Vec2 → ℝ) y * g y ∂μ) := by
  have heq : (fun u : X ↦ ∫ y, (L u : Vec2 → ℝ) y * g y ∂μ) =
      fun u : X ↦ inner ℝ (hg.toLp g) (L u) := by
    ext u; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with y hy; rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]; exact continuous_const.inner L.continuous

private lemma isBounded_openPolyhedron_triangle (T : Affine.Triangle ℝ Vec2) :
    IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) := by
  rw [← openTriangle_eq_openPolyhedron]; exact isBounded_openTriangle T

private lemma triangleChart_preimage_openTriangle (T : Affine.Triangle ℝ Vec2) :
    (refOpenPolyhedron : Set Vec2) = (triangleChart T) ⁻¹' (openTriangleOpens T : Set Vec2) := by
  change (refOpenPolyhedron : Set Vec2) = (triangleChart T) ⁻¹' (openTriangle T)
  rw [← triangleChart_image_refOpenPolyhedron T,
    Set.preimage_image_eq _ (triangleChart T).injective]

private def openTriangleW1pToPolyhedronL (T : Affine.Triangle ℝ Vec2) :
    TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      TauCeti.W1p volume (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T)) 2 :=
  compAffineEquivWkpL (AffineEquiv.refl ℝ Vec2)
    (by simp [openTriangle_eq_openPolyhedron T]) 1

private lemma openTriangleW1pToPolyhedronL_value_ae (T : Affine.Triangle ℝ Vec2)
    (u : TauCeti.W1p volume (openTriangleOpens T) 2) :
    ∀ᵐ x ∂volume.restrict (openTriangle T),
      TauCeti.W1p.value (openTriangleW1pToPolyhedronL T u) x = TauCeti.W1p.value u x := by
  have hve := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2)
    (by simp [openTriangle_eq_openPolyhedron T] :
      (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) : Set Vec2) =
        (AffineEquiv.refl ℝ Vec2) ⁻¹' (openTriangleOpens T : Set Vec2)) 1 u
  rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one u] at hve
  simp only [AffineEquiv.refl_apply] at hve
  have hve0 :
      ∀ᵐ x ∂volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)),
        TauCeti.W1p.value (openTriangleW1pToPolyhedronL T u) x = TauCeti.W1p.value u x := hve
  rwa [← openTriangle_eq_openPolyhedron] at hve0

private lemma openTriangleW1pToPolyhedronL_gradient_ae (T : Affine.Triangle ℝ Vec2)
    (u : TauCeti.W1p volume (openTriangleOpens T) 2) :
    ∀ᵐ x ∂volume.restrict (openTriangle T),
      TauCeti.W1p.gradient (openTriangleW1pToPolyhedronL T u) x = TauCeti.W1p.gradient u x := by
  have heq : (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) : Set Vec2) =
      (AffineEquiv.refl ℝ Vec2) ⁻¹' (openTriangleOpens T : Set Vec2) := by
    simp [openTriangle_eq_openPolyhedron T]
  have hge := gradient_compAffineEquivWkpL_one_ae (AffineEquiv.refl ℝ Vec2) heq u
  have hadj : (AffineEquiv.refl ℝ Vec2).linear.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ Vec2 := by
    ext1 v; refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  simp only [hadj, ContinuousLinearMap.coe_id', id_eq, AffineEquiv.refl_apply] at hge
  have hge0 :
      ∀ᵐ x ∂volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)),
        TauCeti.W1p.gradient (openTriangleW1pToPolyhedronL T u) x =
          TauCeti.W1p.gradient u x := hge
  rwa [← openTriangle_eq_openPolyhedron] at hge0

/-- **Physical-edge $W^{1, 2}$ trace operator** (`\label{def:ss-triangle-edge-trace}`):
continuous linear trace map `TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ] Lp ℝ 2
((μHE[1] : Measure Vec2).restrict (triangleEdge T i))` via `TauCeti.W1p.polyhedronFacetTrace`. -/
def triangleEdgeTrace (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
      rw [one_smul, finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge])).comp
    ((TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_triangle T) i).comp (openTriangleW1pToPolyhedronL T))

/-- Almost-everywhere agreement of `triangleEdgeTrace T i w` with boundary values of any
continuous function on `closure (openTriangle T)` matching `TauCeti.W1p.value w` on
`openTriangle T`. -/
theorem triangleEdgeTrace_ae_eq_of_continuousOn (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {w : TauCeti.W1p volume (openTriangleOpens T) 2} {f : Vec2 → ℝ}
    (hf : ContinuousOn f (closure (openTriangle T)))
    (hw : TauCeti.W1p.value w =ᵐ[volume.restrict (openTriangle T)] f) :
    triangleEdgeTrace T i w =ᵐ[(μHE[1] : Measure Vec2).restrict (triangleEdge T i)] f := by
  have hcl : ContinuousOn f
      (closure (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))) := by
    rwa [← openTriangle_eq_openPolyhedron]
  have hval0 : TauCeti.W1p.value (openTriangleW1pToPolyhedronL T w) =ᵐ[
      volume.restrict (openTriangle T)] f := by
    filter_upwards [openTriangleW1pToPolyhedronL_value_ae T w, hw] with x hx1 hx2
    exact hx1.trans hx2
  have hval : TauCeti.W1p.value (openTriangleW1pToPolyhedronL T w) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))] f := by
    rwa [← openTriangle_eq_openPolyhedron]
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (isBounded_openPolyhedron_triangle T) i hcl hval
  have hlp := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top
    (by rw [one_smul, finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge])
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_triangle T) i (openTriangleW1pToPolyhedronL T w))
  exact hlp.trans (by
    simpa only [finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge] using htr)

/-- **$W^{1, 2}$ integration by parts on an open physical triangle**
(`\label{lem:ss-triangle-w12-ibp}`): for `w ∈ W^{1, 2}(T)`, `φ : Vec2 → ℝ` of class `C^1`, and
`ν : Vec2`, `∫_T (Dφ(x)(ν) * w(x) + φ(x) * ⟪ν, ∇w(x)⟫) =
∑ i : Fin 3, ⟪ν, n_i⟫ * ∫_{e_i} φ * triangleEdgeTrace T i w ∂μHE[1]`. -/
theorem setIntegral_openTriangle_fderiv_mul_add_inner_grad
    (T : Affine.Triangle ℝ Vec2) (w : TauCeti.W1p volume (openTriangleOpens T) 2)
    {φ : Vec2 → ℝ} (hφ : ContDiff ℝ 1 φ) (ν : Vec2) :
    ∫ x in openTriangle T,
        (fderiv ℝ φ x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
          φ x * ⟪ν, (TauCeti.W1p.gradient w : Vec2 → Vec2) x⟫_ℝ) =
      ∑ i : Fin 3, ⟪ν, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, φ y * triangleEdgeTrace T i w y ∂(μHE[1] : Measure Vec2) := by
  have hibp := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) (by simp) (norm_triangleNormal T) (pairwise_ne_triangleNormal T)
    (isBounded_openPolyhedron_triangle T) (openTriangleW1pToPolyhedronL T w) hφ ν
  have hlhs : ∫ x in TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T),
        (fderiv ℝ φ x ν * TauCeti.W1p.value (openTriangleW1pToPolyhedronL T w) x +
          φ x * ⟪ν, TauCeti.W1p.gradient (openTriangleW1pToPolyhedronL T w) x⟫_ℝ) =
      ∫ x in openTriangle T,
        (fderiv ℝ φ x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
          φ x * ⟪ν, (TauCeti.W1p.gradient w : Vec2 → Vec2) x⟫_ℝ) := by
    rw [← openTriangle_eq_openPolyhedron T]; refine integral_congr_ae ?_
    filter_upwards [openTriangleW1pToPolyhedronL_value_ae T w,
      openTriangleW1pToPolyhedronL_gradient_ae T w] with x hv hg
    rw [hv, hg]
  have hterm (j : Fin 3) :
      ∫ y in TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) j,
          φ y * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_openPolyhedron_triangle T) j (openTriangleW1pToPolyhedronL T w) y
          ∂μHE[finrank ℝ Vec2 - 1] =
        ∫ y in triangleEdge T j, φ y * triangleEdgeTrace T j w y ∂(μHE[1] : Measure Vec2) := by
    let tr_p := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_triangle T) j (openTriangleW1pToPolyhedronL T w)
    have hlp := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top
      (by rw [one_smul, finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge]) tr_p
    have hme : ∫ y in TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) j,
          φ y * tr_p y ∂μHE[finrank ℝ Vec2 - 1] =
        ∫ y in triangleEdge T j, φ y * tr_p y ∂(μHE[1] : Measure Vec2) :=
      congrArg (fun μ : Measure Vec2 ↦ ∫ y, φ y * tr_p y ∂μ)
        (by rw [finrank_euclideanSpace_fin, polyhedronFacet_triangle_eq_triangleEdge T j])
    refine hme.trans (integral_congr_ae ?_); filter_upwards [hlp] with y hy
    exact congrArg (φ y * ·) hy.symm
  rw [← hlhs, hibp]; simp_rw [hterm]

private lemma det_triangleChart_symm_inv (T : Affine.Triangle ℝ Vec2) :
    (LinearMap.det ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ =
      LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) := by
  have hm := LinearMap.det_comp ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
    ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  have hid : ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2).comp
      ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2) = LinearMap.id :=
    LinearMap.ext fun z ↦ (triangleChart T).linear.apply_symm_apply z
  rw [hid, LinearMap.det_id] at hm; exact inv_eq_of_mul_eq_one_left hm.symm

private lemma hasFDerivWithinAt_triangleChart (T : Affine.Triangle ℝ Vec2) (s : Set Vec2)
    (x : Vec2) :
    HasFDerivWithinAt (triangleChart T) (triangleChart T).linear.toContinuousLinearMap s x := by
  have hf : HasFDerivAt (fun z : Vec2 ↦ (triangleChart T).linear z + triangleChart T 0)
      (triangleChart T).linear.toContinuousLinearMap x :=
    (triangleChart T).linear.toContinuousLinearMap.hasFDerivAt.add_const (triangleChart T 0)
  have heq : (fun z : Vec2 ↦ (triangleChart T).linear z + triangleChart T 0) =
      (triangleChart T : Vec2 → Vec2) := funext fun z ↦ by
    simpa only [vadd_eq_add, add_zero] using ((triangleChart T).map_vadd (0 : Vec2) z).symm
  exact (heq ▸ hf).hasFDerivWithinAt

private lemma qmp_triangleChart_restrict (T : Affine.Triangle ℝ Vec2) :
    QuasiMeasurePreserving (triangleChart T)
      (volume.restrict (refOpenPolyhedron : Set Vec2))
      (volume.restrict (openTriangle T)) := by
  have hmeas := (contDiff_affineEquiv (triangleChart T)).continuous.measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.restrict_apply hs] at h0
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hs.preimage hmeas)]
  have himg : (triangleChart T) ⁻¹' s ∩ (refOpenPolyhedron : Set Vec2) ⊆
      (triangleChart T) ⁻¹' (s ∩ openTriangle T) := fun xhat ⟨hxs, hx_open⟩ ↦
    ⟨hxs, by rwa [triangleChart_preimage_openTriangle] at hx_open⟩
  have heq_img : (triangleChart T) '' ((triangleChart T) ⁻¹' (s ∩ openTriangle T)) =
      s ∩ openTriangle T := Set.image_preimage_eq _ (triangleChart T).surjective
  have hpre0 : volume ((triangleChart T) ⁻¹' (s ∩ openTriangle T)) = 0 := by
    have hvol0 : ∫⁻ _ in (triangleChart T) '' ((triangleChart T) ⁻¹' (s ∩ openTriangle T)),
        (1 : ℝ≥0∞) = 0 := by rw [setLIntegral_one, heq_img]; exact h0
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      ((hs.inter (isOpen_openTriangle T).measurableSet).preimage hmeas)
      (fun xhat _ ↦ hasFDerivWithinAt_triangleChart T _ xhat)
      (triangleChart T).injective.injOn, setLIntegral_const] at hvol0
    simp only [mul_one] at hvol0
    have hdet_ne :
        ENNReal.ofReal |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| ≠ 0 := by
      rw [abs_det_triangleChart_linear, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos two_pos (triangleArea_pos T)
    exact (mul_eq_zero.mp hvol0).resolve_left hdet_ne
  exact measure_mono_null himg hpre0

private lemma setIntegral_openTriangle_eq_mul_ref (T : Affine.Triangle ℝ Vec2) (f : Vec2 → ℝ) :
    ∫ x in openTriangle T, f x = (2 * triangleArea T) *
      ∫ xhat in (refOpenPolyhedron : Set Vec2), f (triangleChart T xhat) := by
  rw [← triangleChart_image_refOpenPolyhedron T,
    integral_image_eq_integral_abs_det_fderiv_smul volume refOpenPolyhedron.isOpen.measurableSet
      (fun xhat _ ↦ hasFDerivWithinAt_triangleChart T _ xhat)
      (triangleChart T).injective.injOn, ← integral_const_mul]
  refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
  change |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| • f (triangleChart T xhat) =
    (2 * triangleArea T) * f (triangleChart T xhat)
  rw [abs_det_triangleChart_linear, smul_eq_mul]

private lemma denseRange_restrictL_ofTestFunctionₗ_openTriangle (T : Affine.Triangle ℝ Vec2) :
    DenseRange (fun φ : 𝓓((⊤ : Opens Vec2), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  have heq1 : (openTriangleOpens T : Set Vec2) = (AffineEquiv.refl ℝ Vec2) ⁻¹'
      (TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) : Set Vec2) := by
    simp [openTriangle_eq_openPolyhedron T]
  let e := compAffineEquivWkpL (AffineEquiv.refl ℝ Vec2) heq1 1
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
    let u_φ := TauCeti.W1p.restrictL (le_top :
      TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T) ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have h2 := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2) heq1 1 u_φ
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one u_φ] at h2
    simp only [AffineEquiv.refl_apply] at h2
    have h3 : ∀ᵐ x ∂volume.restrict (openTriangle T),
        (TauCeti.W1p.value u_φ : Vec2 → ℝ) x = φ x := by
      have h3' :
          ∀ᵐ x ∂volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)),
          (TauCeti.W1p.value u_φ : Vec2 → ℝ) x = φ x :=
        TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) _ φ
      rwa [← openTriangle_eq_openPolyhedron] at h3'
    filter_upwards [TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : openTriangleOpens T ≤ ⊤) φ, h2, h3] with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans hx3).symm
  have he_surj : Function.Surjective e := fun v ↦ by
    refine ⟨openTriangleW1pToPolyhedronL T v, TauCeti.W1p.ext_value (Lp.ext ?_)⟩
    have ha := value_compAffineEquivWkpL_ae (AffineEquiv.refl ℝ Vec2) heq1 1
      (openTriangleW1pToPolyhedronL T v)
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one (openTriangleW1pToPolyhedronL T v)] at ha
    simp only [AffineEquiv.refl_apply] at ha
    exact ha.trans (openTriangleW1pToPolyhedronL_value_ae T v)
  rw [hcomp]; exact he_surj.denseRange.comp hd e.continuous

private def pullCoordW1pL (T : Affine.Triangle ℝ Vec2) :
    TauCeti.W1p volume (openTriangleOpens T) 2 →L[ℝ]
      TauCeti.W1p volume refOpenPolyhedron 2 :=
  compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) 1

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
  simp_rw [← hseg]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hlenR]

private lemma setIntegral_triangleEdge_triangleEdgeTrace_mul_eq_ref
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (w : TauCeti.W1p volume (openTriangleOpens T) 2) {g : Vec2 → ℝ} (hg : Continuous g) :
    ∫ y in triangleEdge T i, triangleEdgeTrace T i w y * g y ∂(μHE[1] : Measure Vec2) =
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
      ∫ y in triangleEdge T i, triangleEdgeTrace T i u y * g y ∂(μHE[1] : Measure Vec2)) :=
    continuous_lp_mul_integral (μ := (μHE[1] : Measure Vec2).restrict (triangleEdge T i))
      (triangleEdgeTrace T i) (memLp_triangleEdge_of_continuous T i hg)
  have hcont₂ : Continuous (fun u : TauCeti.W1p volume (openTriangleOpens T) 2 ↦
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ∫ yhat in refFacet i, T_ref u yhat * g (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2)) :=
    continuous_const.mul (continuous_lp_mul_integral
      (μ := (μHE[1] : Measure Vec2).restrict (refFacet i)) T_ref
      (memLp_refFacet_of_continuous i
        (hg.comp (contDiff_affineEquiv (triangleChart T)).continuous)))
  refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openTriangle T) w
    (isClosed_eq hcont₁ hcont₂) fun φ ↦ ?_
  let w_φ : TauCeti.W1p volume (openTriangleOpens T) 2 :=
    TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have htrT := triangleEdgeTrace_ae_eq_of_continuousOn T i φ.continuous.continuousOn
    (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
      (U := openTriangleOpens T) (p := 2) le_top φ)
  have hval_pull : TauCeti.W1p.value (pullCoordW1pL T w_φ) =ᵐ[
      volume.restrict (refOpenPolyhedron : Set Vec2)] fun xhat ↦ φ (triangleChart T xhat) := by
    have h1 := value_compAffineEquivWkpL_ae (triangleChart T)
      (triangleChart_preimage_openTriangle T) 1 w_φ
    change TauCeti.Wkp.value 1 (pullCoordW1pL T w_φ) =ᵐ[
        volume.restrict (refOpenPolyhedron : Set Vec2)]
      fun x ↦ TauCeti.Wkp.value 1 w_φ (triangleChart T x) at h1
    rw [TauCeti.Wkp.value_one w_φ, TauCeti.Wkp.value_one (pullCoordW1pL T w_φ)] at h1
    exact h1.trans ((qmp_triangleChart_restrict T).ae
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
        (U := openTriangleOpens T) (p := 2) le_top φ))
  have htrR := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2)
    ENNReal.ofNat_ne_top isBounded_refOpenPolyhedron i
    (φ.continuous.comp (contDiff_affineEquiv (triangleChart T)).continuous).continuousOn
    hval_pull
  have heq₁ : ∫ y in triangleEdge T i, triangleEdgeTrace T i w_φ y * g y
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
      rw [← measure_polyhedronFacet_eq_refFacet i]; exact htrR
    filter_upwards [hT_ref_ae w_φ, htrR'] with yhat hy1 hy2; rw [hy1, hy2]
  exact heq₁.trans ((setIntegral_triangleEdge_eq_mul_refFacet T i (fun y ↦ φ y * g y)).trans
    (congrArg ((triangleEdgeLength T i / triangleEdgeLength refTriangle i) * ·) heq₂.symm))

/-- Contravariant Piola pullback on `[W^{1, 2}(T)]^2 →L[ℝ] [W^{1, 2}(\hat{T})]^2`
(`\label{def:ss-triangle-piola-rt}`). -/
def trianglePiolaPullW1pL (T : Affine.Triangle ℝ Vec2) :
    (Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) →L[ℝ]
      (Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) :=
  let J : ℝ := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  ContinuousLinearMap.pi fun j : Fin 2 ↦
    (J * Binv (vec2 1 0) j) • ((pullCoordW1pL T).comp (ContinuousLinearMap.proj (0 : Fin 2))) +
      (J * Binv (vec2 0 1) j) • ((pullCoordW1pL T).comp (ContinuousLinearMap.proj (1 : Fin 2)))

private lemma trianglePiolaPullW1pL_apply (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) (j : Fin 2) :
    trianglePiolaPullW1pL T τ j =
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ((triangleChart T).symm.linear (vec2 1 0) j)) • pullCoordW1pL T (τ 0) +
        (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ((triangleChart T).symm.linear (vec2 0 1) j)) • pullCoordW1pL T (τ 1) := by
  rfl

/-- Contravariant Piola pullback on `[W^{m, 2}(T)]^2 →L[ℝ] [W^{m, 2}(\hat{T})]^2`
(`\label{def:ss-triangle-piola-rt}`). -/
def trianglePiolaPullWkpL (T : Affine.Triangle ℝ Vec2) (m : ℕ) :
    (Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) →L[ℝ]
      (Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m) :=
  let J : ℝ := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let pull := compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m
  ContinuousLinearMap.pi fun j : Fin 2 ↦
    (J * Binv (vec2 1 0) j) • (pull.comp (ContinuousLinearMap.proj (0 : Fin 2))) +
      (J * Binv (vec2 0 1) j) • (pull.comp (ContinuousLinearMap.proj (1 : Fin 2)))

private lemma trianglePiolaPullWkpL_apply (T : Affine.Triangle ℝ Vec2) (m : ℕ)
    (τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) (j : Fin 2) :
    trianglePiolaPullWkpL T m τ j =
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ((triangleChart T).symm.linear (vec2 1 0) j)) •
          compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m (τ 0) +
        (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ((triangleChart T).symm.linear (vec2 0 1) j)) •
          compAffineEquivWkpL (triangleChart T)
            (triangleChart_preimage_openTriangle T) m (τ 1) := by
  rfl

private lemma value_trianglePiolaPullWkpL_ae (T : Affine.Triangle ℝ Vec2) (m : ℕ)
    (τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    ∀ᵐ xhat ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      vec2 (TauCeti.Wkp.value m (trianglePiolaPullWkpL T m τ 0) xhat)
        (TauCeti.Wkp.value m (trianglePiolaPullWkpL T m τ 1) xhat) =
        trianglePiolaPull T
          (fun x ↦ vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x)) xhat := by
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let pull := compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m
  have hval (j : Fin 2) : TauCeti.Wkp.value m (trianglePiolaPullWkpL T m τ j) =
      (J * Binv (vec2 1 0) j) • TauCeti.Wkp.value m (pull (τ 0)) +
        (J * Binv (vec2 0 1) j) • TauCeti.Wkp.value m (pull (τ 1)) := by
    rw [trianglePiolaPullWkpL_apply, TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul,
      TauCeti.Wkp.value_smul]; rfl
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
  have hsymm : (triangleChart T).symm.symm xhat = triangleChart T xhat := rfl
  ext l; fin_cases l
  · simp only [Fin.zero_eta, vec2_zero, trianglePiolaPull_def, piolaPushVec2_def, hsymm]
    rw [hval 0, ha0, Pi.add_apply, hs00, hs01, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hp0, hp1, hv_vec, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [J, Binv]; simp only [LinearEquiv.coe_coe]; rw [det_triangleChart_symm_inv]; ring
  · simp only [Fin.mk_one, vec2_one, trianglePiolaPull_def, piolaPushVec2_def, hsymm]
    rw [hval 1, ha1, Pi.add_apply, hs10, hs11, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hp0, hp1, hv_vec, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [J, Binv]; simp only [LinearEquiv.coe_coe]; rw [det_triangleChart_symm_inv]; ring

/-- **Local Piola Brezzi–Fortin Raviart–Thomas interpolant** (`\label{def:ss-triangle-piola-rt}`):
defined on `[W^{1, 2}(T)]^2` by pulling back via `trianglePiolaPullW1pL T`, applying
`refRTInterpL k`, and pushing forward via `trianglePiolaPushRTEquiv T k`. -/
def trianglePiolaRTInterpL (k : ℕ) (T : Affine.Triangle ℝ Vec2) :
    (Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) →L[ℝ] physicalRTSpace k :=
  ((trianglePiolaPushRTEquiv T k).toLinearMap).toContinuousLinearMap.comp
    ((refRTInterpL k).comp (trianglePiolaPullW1pL T))

@[simp]
theorem trianglePiolaRTInterpL_def (k : ℕ) (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    (trianglePiolaRTInterpL k T τ : Vec2 → Vec2) =
      trianglePiolaPush T (refRTInterpL k (trianglePiolaPullW1pL T τ) : Vec2 → Vec2) := by
  change (((trianglePiolaPushRTEquiv T k).toLinearMap).toContinuousLinearMap
    (refRTInterpL k (trianglePiolaPullW1pL T τ)) : Vec2 → Vec2) = _
  rw [LinearMap.coe_toContinuousLinearMap']; exact coe_trianglePiolaPushRTEquiv_apply T k _

private lemma norm_rel_Binv (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (u : Vec2) :
    Real.sign (triangleSignedArea T) *
        (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear u, refNormal i⟫_ℝ) =
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ⟪u, triangleNormal T i⟫_ℝ := by
  have hlenR : triangleEdgeLength refTriangle i ≠ 0 := triangleEdgeLength_ne_zero refTriangle i
  have hpush_const : trianglePiolaPush T (fun _ ↦ (triangleChart T).symm.linear u) =
      fun _ ↦ (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ • u := by
    ext x j
    rw [trianglePiolaPush_def, piolaPushVec2_def]
    have hcomp : ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
        ((triangleChart T).symm.linear u) = u := (triangleChart T).linear.apply_symm_apply u
    change ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ •
      ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) ((triangleChart T).symm.linear u)) j = _
    rw [hcomp]
  have hid := setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush T i
    (fun _ ↦ (triangleChart T).symm.linear u) (fun _ ↦ 1)
  rw [hpush_const] at hid
  simp only [mul_one, setIntegral_const, Measure.real, smul_eq_mul,
    euclideanHausdorffMeasure_one_triangleEdge, refFacet_eq_triangleEdge_refTriangle,
    ENNReal.toReal_ofReal (triangleEdgeLength_pos T i).le,
    ENNReal.toReal_ofReal (triangleEdgeLength_pos refTriangle i).le,
    inner_smul_left, starRingEnd_apply, star_trivial] at hid
  have hdet_ne : LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) ≠ 0 := by
    rw [det_triangleChart_linear]; exact mul_ne_zero two_ne_zero (triangleSignedArea_ne_zero T)
  calc Real.sign (triangleSignedArea T) *
        (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ⟪(triangleChart T).symm.linear u, refNormal i⟫_ℝ)
      = (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) /
          triangleEdgeLength refTriangle i) *
          (Real.sign (triangleSignedArea T) * (triangleEdgeLength refTriangle i *
            ⟪(triangleChart T).symm.linear u, refNormal i⟫_ℝ)) := by field_simp [hlenR]
    _ = (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) /
          triangleEdgeLength refTriangle i) *
          (triangleEdgeLength T i *
            ((LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ *
              ⟪u, triangleNormal T i⟫_ℝ)) := by rw [← hid]
    _ = (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
          ⟪u, triangleNormal T i⟫_ℝ := by field_simp [hlenR, hdet_ne]

private lemma setIntegral_refFacet_piola_comb_aux (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (c0 d0 c1 d1 : ℝ)
    (f0 f1 g0 g1 : Lp ℝ 2 ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i)))
    (hg0 : g0 = c0 • f0 + d0 • f1) (hg1 : g1 = c1 • f0 + d1 • f1)
    {q : Vec2 → ℝ} (hq_cont : Continuous q) :
    ∫ yhat in refFacet i,
        ⟪vec2 (g0 yhat) (g1 yhat), refNormal i⟫_ℝ * q (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2) =
      (c0 * refNormal i 0 + c1 * refNormal i 1) *
        ∫ yhat in refFacet i, f0 yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) +
      (d0 * refNormal i 0 + d1 * refNormal i 1) *
        ∫ yhat in refFacet i, f1 yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := by
  have h0_ae : (g0 : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (refFacet i)]
      fun yhat ↦ c0 * f0 yhat + d0 * f1 yhat := by
    rw [hg0, ← measure_polyhedronFacet_eq_refFacet i]
    filter_upwards [Lp.coeFn_add (c0 • f0) (d0 • f1), Lp.coeFn_smul c0 f0, Lp.coeFn_smul d0 f1]
      with yhat ha hs0 hs1
    rw [ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1_ae : (g1 : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (refFacet i)]
      fun yhat ↦ c1 * f0 yhat + d1 * f1 yhat := by
    rw [hg1, ← measure_polyhedronFacet_eq_refFacet i]
    filter_upwards [Lp.coeFn_add (c1 • f0) (d1 • f1), Lp.coeFn_smul c1 f0, Lp.coeFn_smul d1 f1]
      with yhat ha hs0 hs1
    rw [ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hqhat_lp := memLp_refFacet_of_continuous i
    (hq_cont.comp (contDiff_affineEquiv (triangleChart T)).continuous)
  have hcongr : ∫ yhat in refFacet i,
        ⟪vec2 (g0 yhat) (g1 yhat), refNormal i⟫_ℝ * q (triangleChart T yhat)
          ∂(μHE[1] : Measure Vec2) =
      ∫ yhat in refFacet i,
        ((c0 * refNormal i 0 + c1 * refNormal i 1) * (f0 yhat * q (triangleChart T yhat)) +
          (d0 * refNormal i 0 + d1 * refNormal i 1) * (f1 yhat * q (triangleChart T yhat)))
          ∂(μHE[1] : Measure Vec2) := by
    refine integral_congr_ae ?_; filter_upwards [h0_ae, h1_ae] with yhat h0y h1y
    rw [inner_vec2_left, h0y, h1y]; ring
  have hint0 : IntegrableOn (fun yhat ↦ f0 yhat * q (triangleChart T yhat))
      (refFacet i) (μHE[1] : Measure Vec2) := by
    rw [IntegrableOn, ← measure_polyhedronFacet_eq_refFacet i]
    exact (Lp.memLp f0).integrable_mul
      (by rw [measure_polyhedronFacet_eq_refFacet i]; exact hqhat_lp)
  have hint1 : IntegrableOn (fun yhat ↦ f1 yhat * q (triangleChart T yhat))
      (refFacet i) (μHE[1] : Measure Vec2) := by
    rw [IntegrableOn, ← measure_polyhedronFacet_eq_refFacet i]
    exact (Lp.memLp f1).integrable_mul
      (by rw [measure_polyhedronFacet_eq_refFacet i]; exact hqhat_lp)
  rw [hcongr]
  have hadd := integral_add (hint0.const_mul (c0 * refNormal i 0 + c1 * refNormal i 1))
    (hint1.const_mul (d0 * refNormal i 0 + d1 * refNormal i 1))
  rw [integral_const_mul, integral_const_mul] at hadd; exact hadd

private lemma setIntegral_refFacet_piolaPull_mul (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2)
    {q : Vec2 → ℝ} (hq_cont : Continuous q) :
    Real.sign (triangleSignedArea T) *
      ∫ yhat in refFacet i,
        ⟪vec2 (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (trianglePiolaPullW1pL T τ 0) yhat)
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (trianglePiolaPullW1pL T τ 1) yhat),
          refNormal i⟫_ℝ * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleEdgeTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleEdgeTrace T i (τ 1) y * q y ∂(μHE[1] : Measure Vec2) := by
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv := (triangleChart T).symm.linear
  let tr := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    isBounded_refOpenPolyhedron i
  have hg (l : Fin 2) : tr (trianglePiolaPullW1pL T τ l) =
      (J * Binv (vec2 1 0) l) • tr (pullCoordW1pL T (τ 0)) +
        (J * Binv (vec2 0 1) l) • tr (pullCoordW1pL T (τ 1)) := by
    dsimp only [J, Binv]
    have h := congrArg tr (trianglePiolaPullW1pL_apply T τ l)
    simpa only [tr.map_add, tr.map_smul] using h
  have hcomb := setIntegral_refFacet_piola_comb_aux T i
    (J * Binv (vec2 1 0) 0) (J * Binv (vec2 0 1) 0)
    (J * Binv (vec2 1 0) 1) (J * Binv (vec2 0 1) 1)
    (tr (pullCoordW1pL T (τ 0))) (tr (pullCoordW1pL T (τ 1)))
    (tr (trianglePiolaPullW1pL T τ 0)) (tr (trianglePiolaPullW1pL T τ 1)) (hg 0) (hg 1) hq_cont
  have hc_eq : (J * Binv (vec2 1 0) 0) * refNormal i 0 +
      (J * Binv (vec2 1 0) 1) * refNormal i 1 = J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ := by
    rw [show (J * Binv (vec2 1 0) 0) * refNormal i 0 + (J * Binv (vec2 1 0) 1) * refNormal i 1 =
      J * (Binv (vec2 1 0) 0 * refNormal i 0 + Binv (vec2 1 0) 1 * refNormal i 1) by ring,
      ← inner_vec2_left, vec2_eta]
  have hd_eq : (J * Binv (vec2 0 1) 0) * refNormal i 0 +
      (J * Binv (vec2 0 1) 1) * refNormal i 1 = J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ := by
    rw [show (J * Binv (vec2 0 1) 0) * refNormal i 0 + (J * Binv (vec2 0 1) 1) * refNormal i 1 =
      J * (Binv (vec2 0 1) 0 * refNormal i 0 + Binv (vec2 0 1) 1 * refNormal i 1) by ring,
      ← inner_vec2_left, vec2_eta]
  let I (l : Fin 2) := ∫ yhat in refFacet i,
    tr (pullCoordW1pL T (τ l)) yhat * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2)
  have h1 : Real.sign (triangleSignedArea T) * ∫ yhat in refFacet i,
        ⟪vec2 (tr (trianglePiolaPullW1pL T τ 0) yhat) (tr (trianglePiolaPullW1pL T τ 1) yhat),
          refNormal i⟫_ℝ * q (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) =
      Real.sign (triangleSignedArea T) * ((J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ) * I 0 +
        (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ) * I 1) :=
    congrArg (Real.sign (triangleSignedArea T) * ·) (hcomb.trans (congrArg₂ (· + ·)
      (congrArg (· * I 0) hc_eq) (congrArg (· * I 1) hd_eq)))
  have h2 : Real.sign (triangleSignedArea T) * ((J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ) * I 0 +
        (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ) * I 1) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ((triangleEdgeLength T i / triangleEdgeLength refTriangle i) * I 0) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ((triangleEdgeLength T i / triangleEdgeLength refTriangle i) * I 1) := by
    have hr : Real.sign (triangleSignedArea T) * ((J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ) * I 0 +
        (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ) * I 1) =
      (Real.sign (triangleSignedArea T) * (J * ⟪Binv (vec2 1 0), refNormal i⟫_ℝ)) * I 0 +
      (Real.sign (triangleSignedArea T) * (J * ⟪Binv (vec2 0 1), refNormal i⟫_ℝ)) * I 1 := by ring
    exact hr.trans (congrArg₂ (· + ·)
      ((congrArg (· * I 0) (norm_rel_Binv T i (vec2 1 0))).trans
        ((mul_assoc _ _ _).trans (mul_left_comm _ _ _)))
      ((congrArg (· * I 1) (norm_rel_Binv T i (vec2 0 1))).trans
        ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))))
  exact h1.trans (h2.trans (congrArg₂ (· + ·)
    (congrArg (⟪vec2 1 0, triangleNormal T i⟫_ℝ * ·)
      (setIntegral_triangleEdge_triangleEdgeTrace_mul_eq_ref T i (τ 0) hq_cont).symm)
    (congrArg (⟪vec2 0 1, triangleNormal T i⟫_ℝ * ·)
      (setIntegral_triangleEdge_triangleEdgeTrace_mul_eq_ref T i (τ 1) hq_cont).symm)))

/-- **Edge normal-trace moment preservation of `trianglePiolaRTInterpL`**
(`\label{def:ss-triangle-piola-rt}`). -/
theorem setIntegral_triangleEdge_trianglePiolaRTInterpL_mul (k : ℕ) (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) (i : Fin 3)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ y in triangleEdge T i,
        ⟪(trianglePiolaRTInterpL k T τ : Vec2 → Vec2) y, triangleNormal T i⟫_ℝ * q y
          ∂(μHE[1] : Measure Vec2) =
      ∫ y in triangleEdge T i,
        ⟪vec2 (triangleEdgeTrace T i (τ 0) y) (triangleEdgeTrace T i (τ 1) y),
          triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) := by
  have hq_hat : (q ∘ triangleChart T) ∈ Module.polyFunSubmodule Vec2 k :=
    comp_affineEquiv_mem_polyFunSubmodule hq (triangleChart T)
  have hq_cont := (contDiff_of_mem_polyFunSubmodule hq).continuous
  have hlhs : ∫ y in triangleEdge T i,
        ⟪(trianglePiolaRTInterpL k T τ : Vec2 → Vec2) y, triangleNormal T i⟫_ℝ * q y
          ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleEdgeTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleEdgeTrace T i (τ 1) y * q y ∂(μHE[1] : Measure Vec2) := by
    rw [trianglePiolaRTInterpL_def, setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush]
    have hmul := setIntegral_refFacet_refRTInterpL_mul k (trianglePiolaPullW1pL T τ) i hq_hat
    simp_rw [Function.comp_apply] at hmul
    rw [hmul]; exact setIntegral_refFacet_piolaPull_mul T i τ hq_cont
  have hrhs : ∫ y in triangleEdge T i,
        ⟪vec2 (triangleEdgeTrace T i (τ 0) y) (triangleEdgeTrace T i (τ 1) y),
          triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleEdgeTrace T i (τ 0) y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, triangleEdgeTrace T i (τ 1) y * q y ∂(μHE[1] : Measure Vec2) := by
    let tr0 : Vec2 → ℝ := triangleEdgeTrace T i (τ 0)
    let tr1 : Vec2 → ℝ := triangleEdgeTrace T i (τ 1)
    have hfun : (fun y ↦ ⟪vec2 (tr0 y) (tr1 y), triangleNormal T i⟫_ℝ * q y) =
      fun y ↦ ⟪vec2 1 0, triangleNormal T i⟫_ℝ * (tr0 y * q y) +
        ⟪vec2 0 1, triangleNormal T i⟫_ℝ * (tr1 y * q y) := by
      ext y; rw [inner_vec2_left, inner_vec2_left, inner_vec2_left]; ring
    have hint (j : Fin 2) : IntegrableOn (fun y ↦ (triangleEdgeTrace T i (τ j) : Vec2 → ℝ) y * q y)
        (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      (Lp.memLp (triangleEdgeTrace T i (τ j))).integrable_mul
        (memLp_triangleEdge_of_continuous T i hq_cont)
    change ∫ y in triangleEdge T i, ⟪vec2 (tr0 y) (tr1 y), triangleNormal T i⟫_ℝ * q y
        ∂(μHE[1] : Measure Vec2) =
      ⟪vec2 1 0, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, tr0 y * q y ∂(μHE[1] : Measure Vec2) +
      ⟪vec2 0 1, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, tr1 y * q y ∂(μHE[1] : Measure Vec2)
    rw [hfun]
    exact (integral_add ((hint 0).const_mul (⟪vec2 1 0, triangleNormal T i⟫_ℝ))
      ((hint 1).const_mul (⟪vec2 0 1, triangleNormal T i⟫_ℝ))).trans
      (by rw [integral_const_mul, integral_const_mul])
  exact hlhs.trans hrhs.symm

private lemma divVec2_apply_eq_inner_gradient {v : Vec2 → Vec2} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (x : Vec2) :
    divVec2 v x = ⟪∇ (fun y ↦ v y 0) x, vec2 1 0⟫_ℝ + ⟪∇ (fun y ↦ v y 1) x, vec2 0 1⟫_ℝ := by
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 1 0 := by ext j; fin_cases j <;> simp
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = vec2 0 1 := by ext j; fin_cases j <;> simp
  have hc (j : Fin 2) :
      fderiv ℝ (fun y ↦ v y j) x = (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).comp (fderiv ℝ v x) :=
    ((EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hv.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hg (j : Fin 2) :
      ⟪∇ (fun y ↦ v y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        ⟪fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hc j,
      ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, real_inner_comm,
      EuclideanSpace.inner_single_left]; simp
  rw [← he0, ← he1, hg 0, hg 1, divVec2_def,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, real_inner_comm]

private lemma value_pullCoordW1pL_ae (T : Affine.Triangle ℝ Vec2)
    (u : TauCeti.W1p volume (openTriangleOpens T) 2) :
    ∀ᵐ xhat ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      TauCeti.W1p.value (pullCoordW1pL T u) xhat = TauCeti.W1p.value u (triangleChart T xhat) := by
  let u1 : TauCeti.Wkp volume (openTriangleOpens T) 2 1 := u
  have h := value_compAffineEquivWkpL_ae (triangleChart T)
    (triangleChart_preimage_openTriangle T) 1 u1
  have hv1 : TauCeti.Wkp.value 1 u1 = TauCeti.W1p.value u := TauCeti.Wkp.value_one u1
  have hv2 : TauCeti.Wkp.value 1
      (compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) 1 u1) =
      TauCeti.W1p.value (pullCoordW1pL T u) := TauCeti.Wkp.value_one _
  rw [hv1, hv2] at h; filter_upwards [h] with xhat hx; exact hx

private lemma value_trianglePiolaPullW1pL_coord_ae (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) (j : Fin 2) :
    (TauCeti.W1p.value (trianglePiolaPullW1pL T τ j) : Vec2 → ℝ) =ᵐ[
        volume.restrict (refOpenPolyhedron : Set Vec2)] fun xhat ↦
      (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ((triangleChart T).symm.linear (vec2 1 0) j)) *
          TauCeti.W1p.value (pullCoordW1pL T (τ 0)) xhat +
        (LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
          ((triangleChart T).symm.linear (vec2 0 1) j)) *
          TauCeti.W1p.value (pullCoordW1pL T (τ 1)) xhat := by
  let c0 := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
    ((triangleChart T).symm.linear (vec2 1 0) j)
  let c1 := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
    ((triangleChart T).symm.linear (vec2 0 1) j)
  have h0 : TauCeti.W1p.value (trianglePiolaPullW1pL T τ j) =
      TauCeti.W1p.value (c0 • pullCoordW1pL T (τ 0) + c1 • pullCoordW1pL T (τ 1)) :=
    congrArg TauCeti.W1p.value (trianglePiolaPullW1pL_apply T τ j)
  filter_upwards [
    TauCeti.W1p.value_add_ae (c0 • pullCoordW1pL T (τ 0)) (c1 • pullCoordW1pL T (τ 1)),
    TauCeti.W1p.value_smul_ae c0 (pullCoordW1pL T (τ 0)),
    TauCeti.W1p.value_smul_ae c1 (pullCoordW1pL T (τ 1))] with xhat ha hs0 hs1
  exact (congrArg (fun f : Lp ℝ 2 _ ↦ (f : Vec2 → ℝ) xhat) h0).trans
    (ha.trans (congrArg₂ (· + ·) hs0 hs1))

private lemma value_trianglePiolaPullW1pL_ae (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    ∀ᵐ xhat ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      vec2 (TauCeti.W1p.value (trianglePiolaPullW1pL T τ 0) xhat)
        (TauCeti.W1p.value (trianglePiolaPullW1pL T τ 1) xhat) =
        trianglePiolaPull T
          (fun x ↦ vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x)) xhat := by
  filter_upwards [value_trianglePiolaPullW1pL_coord_ae T τ 0,
    value_trianglePiolaPullW1pL_coord_ae T τ 1,
    value_pullCoordW1pL_ae T (τ 0), value_pullCoordW1pL_ae T (τ 1)]
    with xhat ha0 ha1 hp0 hp1
  have hv_vec : vec2 (TauCeti.W1p.value (τ 0) (triangleChart T xhat))
      (TauCeti.W1p.value (τ 1) (triangleChart T xhat)) =
      TauCeti.W1p.value (τ 0) (triangleChart T xhat) • vec2 1 0 +
        TauCeti.W1p.value (τ 1) (triangleChart T xhat) • vec2 0 1 := by
    ext l; fin_cases l <;> simp
  have hsymm : (triangleChart T).symm.symm xhat = triangleChart T xhat := rfl
  ext l; fin_cases l
  · simp only [Fin.zero_eta, vec2_zero, trianglePiolaPull_def, piolaPushVec2_def, hsymm]
    rw [ha0, hp0, hp1, hv_vec, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [det_triangleChart_symm_inv]; ring
  · simp only [Fin.mk_one, vec2_one, trianglePiolaPull_def, piolaPushVec2_def, hsymm]
    rw [ha1, hp0, hp1, hv_vec, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [det_triangleChart_symm_inv]; ring

private def divPullCLM (T : Affine.Triangle ℝ Vec2) :
    (Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) →L[ℝ]
      Lp ℝ 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  HDiv2D.div.comp
    (((smulConstW1pL refOpenPolyhedron (vec2 1 0)).comp
        ((ContinuousLinearMap.proj (0 : Fin 2)).comp (trianglePiolaPullW1pL T))) +
      ((smulConstW1pL refOpenPolyhedron (vec2 0 1)).comp
        ((ContinuousLinearMap.proj (1 : Fin 2)).comp (trianglePiolaPullW1pL T))))

private lemma divPullCLM_apply (T : Affine.Triangle ℝ Vec2)
    (w : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    divPullCLM T w =
      HDiv2D.div (ofCoordW1p (trianglePiolaPullW1pL T w 0) (trianglePiolaPullW1pL T w 1)) := by
  dsimp only [divPullCLM]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.proj_apply, smulConstW1pL_apply]
  rw [← ofCoordW1p_def]

private def divOrigCLM (T : Affine.Triangle ℝ Vec2) :
    (Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) →L[ℝ]
      Lp ℝ 2 (volume.restrict (openTriangleOpens T : Set Vec2)) :=
  HDiv2D.div.comp
    (((smulConstW1pL (openTriangleOpens T) (vec2 1 0)).comp
        (ContinuousLinearMap.proj (0 : Fin 2))) +
      ((smulConstW1pL (openTriangleOpens T) (vec2 0 1)).comp
        (ContinuousLinearMap.proj (1 : Fin 2))))

private lemma divOrigCLM_apply (T : Affine.Triangle ℝ Vec2)
    (w : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    divOrigCLM T w = HDiv2D.div (ofCoordW1p (w 0) (w 1)) := by
  dsimp only [divOrigCLM]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.proj_apply, smulConstW1pL_apply]
  rw [← ofCoordW1p_def]

private lemma piolaPull_testFunction_eq (T : Affine.Triangle ℝ Vec2)
    (φ₀ φ₁ : 𝓓((⊤ : Opens Vec2), ℝ)) (j : Fin 2)
    (hpull_cd : ContDiff ℝ (⊤ : ℕ∞) (trianglePiolaPull T (fun x ↦ vec2 (φ₀ x) (φ₁ x)))) :
    let wφ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2 :=
      ![TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₀),
        TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₁)]
    trianglePiolaPullW1pL T wφ j =
      smoothToWkp refOpenPolyhedron isBounded_refOpenPolyhedron 1
        (⇑(EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ) ∘
          trianglePiolaPull T (fun x ↦ vec2 (φ₀ x) (φ₁ x)))
        ((EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).contDiff.comp hpull_cd) := by
  intro wφ
  let v : Vec2 → Vec2 := fun x ↦ vec2 (φ₀ x) (φ₁ x)
  have hcdj : ContDiff ℝ (⊤ : ℕ∞)
      (⇑(EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ) ∘ trianglePiolaPull T v) :=
    (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).contDiff.comp hpull_cd
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have h_chart (φ_i : 𝓓((⊤ : Opens Vec2), ℝ)) :
      ∀ᵐ xhat ∂volume.restrict (refOpenPolyhedron : Set Vec2),
        TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ_i))
          (triangleChart T xhat) = φ_i (triangleChart T xhat) :=
    (qmp_triangleChart_restrict T).ae (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae
      (mu := volume) (p := 2) (le_top : openTriangleOpens T ≤ ⊤) φ_i)
  have hsm_ae := value_smoothToWkp_ae refOpenPolyhedron isBounded_refOpenPolyhedron 1
    (⇑(EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ) ∘ trianglePiolaPull T v) hcdj
  rw [TauCeti.Wkp.value_one] at hsm_ae
  filter_upwards [value_trianglePiolaPullW1pL_ae T wφ, h_chart φ₀, h_chart φ₁, hsm_ae]
    with xhat hp h0c h1c hsm
  rw [hsm]; have hcoord := congrArg (fun z : Vec2 ↦ z j) hp
  have hsymm : (triangleChart T).symm.symm xhat = triangleChart T xhat := rfl
  have hpiola_eq :
      trianglePiolaPull T
          (fun x ↦ vec2 (TauCeti.W1p.value (wφ 0) x) (TauCeti.W1p.value (wφ 1) x)) xhat =
        trianglePiolaPull T v xhat := by
    have hw0 : TauCeti.W1p.value (wφ 0) (triangleChart T xhat) = φ₀ (triangleChart T xhat) := h0c
    have hw1 : TauCeti.W1p.value (wφ 1) (triangleChart T xhat) = φ₁ (triangleChart T xhat) := h1c
    rw [trianglePiolaPull_def, piolaPushVec2_def, trianglePiolaPull_def, piolaPushVec2_def,
      hsymm, hw0, hw1]
  rw [hpiola_eq] at hcoord
  change _ = (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ) (trianglePiolaPull T v xhat)
  rw [EuclideanSpace.coe_proj]
  fin_cases j
  · simpa only [Fin.zero_eta, vec2_zero] using hcoord
  · simpa only [Fin.mk_one, vec2_one] using hcoord

private lemma setIntegral_div_ofCoordW1p_piolaPull_test (T : Affine.Triangle ℝ Vec2)
    (φ₀ φ₁ : 𝓓((⊤ : Opens Vec2), ℝ)) {q : Vec2 → ℝ} :
    let wφ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2 :=
      ![TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₀),
        TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₁)]
    Real.sign (triangleSignedArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2),
          HDiv2D.div (ofCoordW1p (trianglePiolaPullW1pL T wφ 0)
            (trianglePiolaPullW1pL T wφ 1)) xhat * q (triangleChart T xhat) =
      ∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (wφ 0) (wφ 1)) x * q x := by
  intro wφ
  let v : Vec2 → Vec2 := fun x ↦ vec2 (φ₀ x) (φ₁ x)
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := by
    have heq : v = fun x ↦ φ₀ x • vec2 1 0 + φ₁ x • vec2 0 1 := funext fun x ↦ by
      ext j; fin_cases j <;> simp [v]
    rw [heq]; exact (φ₀.contDiff.smul contDiff_const).add (φ₁.contDiff.smul contDiff_const)
  have hgrad_ae (j : Fin 2) :
      TauCeti.W1p.gradient (wφ j) =ᵐ[volume.restrict (openTriangle T)] ∇ (fun x ↦ v x j) := by
    fin_cases j
    · refine (TauCeti.W1p.gradient_restrictL_ae (le_top : openTriangleOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₀)).trans ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ₀)
    · refine (TauCeti.W1p.gradient_restrictL_ae (le_top : openTriangleOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₁)).trans ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ₁)
  have hdivR_ae : HDiv2D.div (ofCoordW1p (wφ 0) (wφ 1)) =ᵐ[volume.restrict (openTriangle T)]
      divVec2 v := by
    filter_upwards [div_ofCoordW1p_ae (wφ 0) (wφ 1), hgrad_ae 0, hgrad_ae 1] with x hx hg0 hg1
    rw [hx, hg0, hg1, ← divVec2_apply_eq_inner_gradient hv_cd x]
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  have hpull_cd : ContDiff ℝ (⊤ : ℕ∞) (trianglePiolaPull T v) := by
    have heq : trianglePiolaPull T v = fun xhat ↦
        (J * Binv (vec2 1 0) 0 * φ₀ (triangleChart T xhat) +
          J * Binv (vec2 0 1) 0 * φ₁ (triangleChart T xhat)) • vec2 1 0 +
        (J * Binv (vec2 1 0) 1 * φ₀ (triangleChart T xhat) +
          J * Binv (vec2 0 1) 1 * φ₁ (triangleChart T xhat)) • vec2 0 1 := by
      ext xhat j
      have hvx : v (triangleChart T xhat) =
          φ₀ (triangleChart T xhat) • vec2 1 0 + φ₁ (triangleChart T xhat) • vec2 0 1 := by
        ext l; fin_cases l <;> simp [v]
      rw [trianglePiolaPull_def, piolaPushVec2_def]
      change (LinearMap.det ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ •
        Binv (v (triangleChart T xhat)) j = _
      rw [det_triangleChart_symm_inv, hvx, map_add, map_smul, map_smul, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      fin_cases j <;> simp <;> ring
    rw [heq]
    have hφ0c := φ₀.contDiff.comp (contDiff_affineEquiv (triangleChart T))
    have hφ1c := φ₁.contDiff.comp (contDiff_affineEquiv (triangleChart T))
    exact (((contDiff_const.mul hφ0c).add (contDiff_const.mul hφ1c)).smul contDiff_const).add
      (((contDiff_const.mul hφ0c).add (contDiff_const.mul hφ1c)).smul contDiff_const)
  have hdivL_ae :
      HDiv2D.div (ofCoordW1p (trianglePiolaPullW1pL T wφ 0) (trianglePiolaPullW1pL T wφ 1)) =ᵐ[
        volume.restrict (refOpenPolyhedron : Set Vec2)] divVec2 (trianglePiolaPull T v) := by
    have hg (j : Fin 2) : TauCeti.W1p.gradient (trianglePiolaPullW1pL T wφ j) =ᵐ[
          volume.restrict (refOpenPolyhedron : Set Vec2)]
          ∇ (fun xhat ↦ trianglePiolaPull T v xhat j) := by
      rw [piolaPull_testFunction_eq T φ₀ φ₁ j hpull_cd, ← TauCeti.Wkp.iteratedGradient_zero]
      have hiter := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (p := 2) 0
        (smoothToWkp refOpenPolyhedron isBounded_refOpenPolyhedron 1
          (⇑(EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ) ∘ trianglePiolaPull T v)
          ((EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).contDiff.comp hpull_cd))
        (((EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).contDiff.comp hpull_cd).of_le
          (by simp)).contDiffOn
        (value_smoothToWkp_ae refOpenPolyhedron isBounded_refOpenPolyhedron 1 _ _)
      filter_upwards [hiter] with xhat hx; rw [hx, TauCeti.iteratedGradientChain_zero]; rfl
    filter_upwards [div_ofCoordW1p_ae (trianglePiolaPullW1pL T wφ 0)
        (trianglePiolaPullW1pL T wφ 1), hg 0, hg 1] with xhat hx hg0 hg1
    rw [hx, hg0, hg1, ← divVec2_apply_eq_inner_gradient hpull_cd xhat]
  have hL_congr : ∫ xhat in (refOpenPolyhedron : Set Vec2),
        HDiv2D.div (ofCoordW1p (trianglePiolaPullW1pL T wφ 0)
          (trianglePiolaPullW1pL T wφ 1)) xhat * q (triangleChart T xhat) =
      ∫ xhat in (refOpenPolyhedron : Set Vec2),
        divVec2 (trianglePiolaPull T v) xhat * q (triangleChart T xhat) := by
    refine integral_congr_ae ?_; filter_upwards [hdivL_ae] with xhat hx; rw [hx]
  have hR_congr : ∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (wφ 0) (wφ 1)) x * q x =
      ∫ x in openTriangle T, divVec2 v x * q x := by
    refine integral_congr_ae ?_; filter_upwards [hdivR_ae] with x hx; rw [hx]
  rw [hL_congr, hR_congr, ← setIntegral_openTriangle_divVec2_trianglePiolaPush_mul T
    (trianglePiolaPull T v) q, trianglePiolaPush_trianglePiolaPull T v]

private lemma divPullCLM_inner_eq (T : Affine.Triangle ℝ Vec2) {q : Vec2 → ℝ}
    (hq_lpR : MemLp (q ∘ triangleChart T) 2 (volume.restrict (refOpenPolyhedron : Set Vec2)))
    (w : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    Real.sign (triangleSignedArea T) * inner ℝ (hq_lpR.toLp (q ∘ triangleChart T))
        (divPullCLM T w) =
      Real.sign (triangleSignedArea T) * ∫ xhat in (refOpenPolyhedron : Set Vec2),
        HDiv2D.div (ofCoordW1p (trianglePiolaPullW1pL T w 0)
          (trianglePiolaPullW1pL T w 1)) xhat * q (triangleChart T xhat) := by
  have h1 : inner ℝ (hq_lpR.toLp (q ∘ triangleChart T)) (divPullCLM T w) =
      ∫ xhat in (refOpenPolyhedron : Set Vec2),
        (divPullCLM T w : Vec2 → ℝ) xhat * q (triangleChart T xhat) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hq_lpR.coeFn_toLp] with xhat hx
    rw [RCLike.inner_apply, conj_trivial, hx, Function.comp_apply, mul_comm]
  exact (congrArg (Real.sign (triangleSignedArea T) * ·) h1).trans (congrArg
    (fun d : Lp ℝ 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) ↦
      Real.sign (triangleSignedArea T) * ∫ xhat in (refOpenPolyhedron : Set Vec2),
        (d : Vec2 → ℝ) xhat * q (triangleChart T xhat)) (divPullCLM_apply T w))

private lemma divOrigCLM_inner_eq (T : Affine.Triangle ℝ Vec2) {q : Vec2 → ℝ}
    (hq_lpT : MemLp q 2 (volume.restrict (openTriangleOpens T : Set Vec2)))
    (w : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2) :
    inner ℝ (hq_lpT.toLp q) (divOrigCLM T w) =
      ∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (w 0) (w 1)) x * q x := by
  have h1 : inner ℝ (hq_lpT.toLp q) (divOrigCLM T w) =
      ∫ x in (openTriangleOpens T : Set Vec2), (divOrigCLM T w : Vec2 → ℝ) x * q x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hq_lpT.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  exact h1.trans (congrArg (fun d : Lp ℝ 2 (volume.restrict (openTriangleOpens T : Set Vec2)) ↦
    ∫ x in openTriangle T, (d : Vec2 → ℝ) x * q x) (divOrigCLM_apply T w))

private lemma setIntegral_div_ofCoordW1p_piolaPull_half (T : Affine.Triangle ℝ Vec2)
    {q : Vec2 → ℝ} (hq_lpT : MemLp q 2 (volume.restrict (openTriangleOpens T : Set Vec2)))
    (hq_lpR : MemLp (q ∘ triangleChart T) 2 (volume.restrict (refOpenPolyhedron : Set Vec2)))
    (φ₀ : 𝓓((⊤ : Opens Vec2), ℝ)) (w₁ : TauCeti.W1p volume (openTriangleOpens T) 2) :
    let w₀ := TauCeti.W1p.restrictL (le_top : openTriangleOpens T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ₀)
    Real.sign (triangleSignedArea T) * inner ℝ (hq_lpR.toLp (q ∘ triangleChart T))
        (divPullCLM T ![w₀, w₁]) =
      inner ℝ (hq_lpT.toLp q) (divOrigCLM T ![w₀, w₁]) := by
  intro w₀
  have hpi : Continuous (fun w : TauCeti.W1p volume (openTriangleOpens T) 2 ↦ ![w₀, w]) :=
    continuous_pi fun j ↦ match j with | 0 => continuous_const | 1 => continuous_id
  refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openTriangle T) w₁
    (isClosed_eq
      (continuous_const.mul ((continuous_const.inner ((divPullCLM T).continuous.comp hpi))))
      (continuous_const.inner ((divOrigCLM T).continuous.comp hpi)))
    fun φ₁ ↦ ?_
  exact ((divPullCLM_inner_eq T hq_lpR ![w₀, _]).trans
    (setIntegral_div_ofCoordW1p_piolaPull_test T φ₀ φ₁)).trans
    (divOrigCLM_inner_eq T hq_lpT ![w₀, _]).symm

private lemma setIntegral_div_ofCoordW1p_piolaPull_eq {k : ℕ} (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    Real.sign (triangleSignedArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2),
          HDiv2D.div (ofCoordW1p (trianglePiolaPullW1pL T τ 0)
            (trianglePiolaPullW1pL T τ 1)) xhat * q (triangleChart T xhat) =
      ∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (τ 0) (τ 1)) x * q x := by
  have hq_cont := (contDiff_of_mem_polyFunSubmodule hq).continuous
  have hq_lpT : MemLp q 2 (volume.restrict (openTriangleOpens T : Set Vec2)) :=
    memLp_of_cont_isBounded (openTriangleOpens T).isOpen.measurableSet
      (isBounded_openTriangle T) hq_cont
  have hq_lpR : MemLp (q ∘ triangleChart T) 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
    memLp_of_cont_isBounded refOpenPolyhedron.isOpen.measurableSet
      isBounded_refOpenPolyhedron (hq_cont.comp (contDiff_affineEquiv (triangleChart T)).continuous)
  have hpi : Continuous (fun w : TauCeti.W1p volume (openTriangleOpens T) 2 ↦ ![w, τ 1]) :=
    continuous_pi fun j ↦ match j with | 0 => continuous_id | 1 => continuous_const
  have hres : Real.sign (triangleSignedArea T) * inner ℝ (hq_lpR.toLp (q ∘ triangleChart T))
      (divPullCLM T ![τ 0, τ 1]) = inner ℝ (hq_lpT.toLp q) (divOrigCLM T ![τ 0, τ 1]) := by
    refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openTriangle T) (τ 0)
      (isClosed_eq
        (continuous_const.mul (continuous_const.inner ((divPullCLM T).continuous.comp hpi)))
        (continuous_const.inner ((divOrigCLM T).continuous.comp hpi)))
      fun φ₀ ↦ setIntegral_div_ofCoordW1p_piolaPull_half T hq_lpT hq_lpR φ₀ (τ 1)
  have htau_eq : ![τ 0, τ 1] = τ := by ext j; fin_cases j <;> rfl
  rw [htau_eq] at hres
  exact (divPullCLM_inner_eq T hq_lpR τ).symm.trans (hres.trans (divOrigCLM_inner_eq T hq_lpT τ))

/-- **Elementwise $\mathcal{P}_k$-divergence preservation of `trianglePiolaRTInterpL`**
(`\label{thm:ss-local-rt-div-pres}`). -/
theorem setIntegral_divVec2_trianglePiolaRTInterpL_mul (k : ℕ) (T : Affine.Triangle ℝ Vec2)
    (τ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ x in openTriangle T, divVec2 (trianglePiolaRTInterpL k T τ : Vec2 → Vec2) x * q x =
      ∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (τ 0) (τ 1)) x * q x := by
  have hq_hat : (q ∘ triangleChart T) ∈ Module.polyFunSubmodule Vec2 k :=
    comp_affineEquiv_mem_polyFunSubmodule hq (triangleChart T)
  rw [trianglePiolaRTInterpL_def, setIntegral_openTriangle_divVec2_trianglePiolaPush_mul]
  have hmul := setIntegral_divVec2_refRTInterpL_mul k (trianglePiolaPullW1pL T τ) hq_hat
  simp_rw [Function.comp_apply] at hmul
  rw [hmul]; exact setIntegral_div_ofCoordW1p_piolaPull_eq T τ hq

private lemma trianglePiolaPullW1pL_lowerOrderN (T : Affine.Triangle ℝ Vec2) {m : ℕ}
    (hm : 1 ≤ m) (τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    trianglePiolaPullW1pL T (fun j ↦ (lowerOrderN (openTriangleOpens T) hm (τ j) :
        TauCeti.W1p volume (openTriangleOpens T) 2)) =
      fun j ↦ lowerOrderN refOpenPolyhedron hm (trianglePiolaPullWkpL T m τ j) := by
  funext j; apply TauCeti.W1p.ext_value; apply Lp.ext
  let c0 := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
    ((triangleChart T).symm.linear (vec2 1 0) j)
  let c1 := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) *
    ((triangleChart T).symm.linear (vec2 0 1) j)
  let τ1 : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2 :=
    fun l ↦ lowerOrderN (openTriangleOpens T) hm (τ l)
  let pull := compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m
  have h0_wkp : lowerOrderN refOpenPolyhedron hm (trianglePiolaPullWkpL T m τ j) =
      c0 • lowerOrderN refOpenPolyhedron hm (pull (τ 0)) +
        c1 • lowerOrderN refOpenPolyhedron hm (pull (τ 1)) := by
    have h := congrArg (lowerOrderN refOpenPolyhedron hm) (trianglePiolaPullWkpL_apply T m τ j)
    rwa [lowerOrderN_add, lowerOrderN_smul, lowerOrderN_smul] at h
  have hR_val :
      TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (trianglePiolaPullWkpL T m τ j)) =
        c0 • TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ 0))) +
          c1 • TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ 1))) := by
    have h := congrArg (TauCeti.Wkp.value 1) h0_wkp
    rwa [TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul, TauCeti.Wkp.value_smul] at h
  have h_pull_eq (l : Fin 2) :
      (TauCeti.W1p.value (pullCoordW1pL T (τ1 l)) : Vec2 → ℝ) =ᵐ[
          volume.restrict (refOpenPolyhedron : Set Vec2)]
        TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ l))) := by
    filter_upwards [value_pullCoordW1pL_ae T (τ1 l),
      value_compAffineEquivWkpL_ae (triangleChart T)
        (triangleChart_preimage_openTriangle T) m (τ l)] with xhat hp1 hpm
    rw [hp1, ← TauCeti.Wkp.value_one (τ1 l), value_lowerOrderN, value_lowerOrderN, ← hpm]
  filter_upwards [value_trianglePiolaPullW1pL_coord_ae T τ1 j, h_pull_eq 0, h_pull_eq 1,
    Lp.coeFn_add (c0 • TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ 0))))
      (c1 • TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ 1)))),
    Lp.coeFn_smul c0 (TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ 0)))),
    Lp.coeFn_smul c1 (TauCeti.Wkp.value 1 (lowerOrderN refOpenPolyhedron hm (pull (τ 1))))]
    with xhat hLx h0 h1 ha hs0 hs1
  rw [hLx, h0, h1, ← TauCeti.Wkp.value_one (lowerOrderN refOpenPolyhedron hm
    (trianglePiolaPullWkpL T m τ j)), hR_val, ha, Pi.add_apply, hs0, hs1,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma sobolevSeminorm_trianglePiolaPullWkpL_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T)
    (τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) (j : Fin 2) :
    sobolevSeminorm refOpenPolyhedron m m le_rfl (trianglePiolaPullWkpL T m τ j) ≤
      (σ / Real.sqrt 2 * triangleScaleConst σ m) * triangleDiam T ^ m *
        (sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 0) +
          sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 1)) := by
  let J := LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)
  let Binv : Vec2 →ₗ[ℝ] Vec2 := ((triangleChart T).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let pull := compAffineEquivWkpL (triangleChart T) (triangleChart_preimage_openTriangle T) m
  have hdiam_pos := triangleDiam_pos T
  have harea_le : 2 * triangleArea T ≤ triangleDiam T ^ 2 := by
    have h1 := triangleArea_le_sqrt_three_div_four_mul_triangleDiam_sq T
    have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [sq_nonneg (triangleDiam T)]
  have hcoeff_le (e : Vec2) (he : ‖e‖ ≤ 1) :
      |J * Binv e j| ≤ (σ / Real.sqrt 2) * triangleDiam T := by
    rw [abs_mul]
    have hJ : |J| ≤ triangleDiam T ^ 2 := by
      dsimp only [J]; rw [det_triangleChart_linear, abs_mul, abs_two, ← triangleArea_def]
      exact harea_le
    have hB : |Binv e j| ≤ σ / (Real.sqrt 2 * triangleDiam T) := by
      calc |Binv e j| ≤ ‖Binv e‖ := PiLp.norm_apply_le (Binv e) j
        _ ≤ ‖(triangleChart T).symm.linear.toContinuousLinearMap‖ * ‖e‖ :=
            (triangleChart T).symm.linear.toContinuousLinearMap.le_opNorm e
        _ ≤ (σ / (Real.sqrt 2 * triangleDiam T)) * 1 :=
            mul_le_mul hreg.opNorm_triangleChart_symm_linear_le he (norm_nonneg _) (by positivity)
        _ = σ / (Real.sqrt 2 * triangleDiam T) := mul_one _
    calc |J| * |Binv e j| ≤ triangleDiam T ^ 2 * (σ / (Real.sqrt 2 * triangleDiam T)) :=
          mul_le_mul hJ hB (abs_nonneg _) (sq_nonneg _)
      _ = (σ / Real.sqrt 2) * triangleDiam T := by
          field_simp [hdiam_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have he0 : ‖vec2 1 0‖ ≤ 1 := le_of_sq_le_sq (by rw [norm_vec2_sq]; norm_num) zero_le_one
  have he1 : ‖vec2 0 1‖ ≤ 1 := le_of_sq_le_sq (by rw [norm_vec2_sq]; norm_num) zero_le_one
  have hdet_lo : 2 * triangleDiam T ^ 2 / σ ≤
      |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| := by
    rw [abs_det_triangleChart_linear]
    have hda := hreg.triangleDiam_sq_div_le_triangleArea
    linarith [show 2 * (triangleDiam T ^ 2 / σ) = 2 * triangleDiam T ^ 2 / σ by ring]
  have hpull_le (l : Fin 2) : sobolevSeminorm refOpenPolyhedron m m le_rfl (pull (τ l)) ≤
      triangleScaleConst σ m * triangleDiam T ^ m * (triangleDiam T)⁻¹ *
        sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ l) := by
    simpa only [zpow_natCast] using sobolevSeminorm_compAffineEquivWkpL_le_triangleScaleConst_inv
      (triangleChart T) (triangleChart_preimage_openTriangle T) hdiam_pos hσ
      (opNorm_triangleChart_linear_le T) hdet_lo le_rfl (τ l)
  calc sobolevSeminorm refOpenPolyhedron m m le_rfl (trianglePiolaPullWkpL T m τ j)
      ≤ sobolevSeminorm refOpenPolyhedron m m le_rfl ((J * Binv (vec2 1 0) j) • pull (τ 0)) +
          sobolevSeminorm refOpenPolyhedron m m le_rfl ((J * Binv (vec2 0 1) j) • pull (τ 1)) := by
        rw [trianglePiolaPullWkpL_apply]; exact sobolevSeminorm_add_le _ _ _ _ _ _
    _ = |J * Binv (vec2 1 0) j| * sobolevSeminorm refOpenPolyhedron m m le_rfl (pull (τ 0)) +
          |J * Binv (vec2 0 1) j| * sobolevSeminorm refOpenPolyhedron m m le_rfl (pull (τ 1)) := by
        rw [sobolevSeminorm_smul, sobolevSeminorm_smul]
    _ ≤ ((σ / Real.sqrt 2) * triangleDiam T) * (triangleScaleConst σ m * triangleDiam T ^ m *
          (triangleDiam T)⁻¹ * sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 0)) +
        ((σ / Real.sqrt 2) * triangleDiam T) * (triangleScaleConst σ m * triangleDiam T ^ m *
          (triangleDiam T)⁻¹ * sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 1)) :=
        add_le_add (mul_le_mul (hcoeff_le _ he0) (hpull_le 0) (sobolevSeminorm_nonneg _ _ _ _ _)
          (by positivity)) (mul_le_mul (hcoeff_le _ he1) (hpull_le 1)
          (sobolevSeminorm_nonneg _ _ _ _ _) (by positivity))
    _ = (σ / Real.sqrt 2 * triangleScaleConst σ m) * triangleDiam T ^ m *
          (sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 0) +
            sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 1)) := by
        have hcancel : triangleDiam T * (triangleDiam T)⁻¹ = 1 := mul_inv_cancel₀ hdiam_pos.ne'
        calc _ = (σ / Real.sqrt 2 * triangleScaleConst σ m) * triangleDiam T ^ m *
              (triangleDiam T * (triangleDiam T)⁻¹) * (sobolevSeminorm (openTriangleOpens T) m m
                le_rfl (τ 0) + sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 1)) := by ring
          _ = _ := by rw [hcancel, mul_one]

private lemma trianglePiola_push_l2_bound (k m : ℕ) (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T)
    (τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    let τ_hat := trianglePiolaPullWkpL T m τ
    let e_hat : Vec2 → Vec2 := fun xhat ↦
      vec2 (TauCeti.Wkp.value m (τ_hat 0) xhat) (TauCeti.Wkp.value m (τ_hat 1) xhat) -
        (refRTInterpL k (fun j ↦ lowerOrderN refOpenPolyhedron hm (τ_hat j)) : Vec2 → Vec2) xhat
    Real.sqrt (∫ x in openTriangle T,
      ‖vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
        (trianglePiolaRTInterpL k T (fun j ↦ lowerOrderN (openTriangleOpens T) hm (τ j)) :
          Vec2 → Vec2) x‖ ^ 2) ≤
      Real.sqrt σ * Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2), ‖e_hat xhat‖ ^ 2) := by
  intro τ_hat e_hat
  let τ_lo : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2 :=
    fun j ↦ lowerOrderN (openTriangleOpens T) hm (τ j)
  let τhat_lo : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2 :=
    fun j ↦ lowerOrderN refOpenPolyhedron hm (τ_hat j)
  have herr_push_ae : ∀ᵐ xhat ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      vec2 (TauCeti.Wkp.value m (τ 0) (triangleChart T xhat))
        (TauCeti.Wkp.value m (τ 1) (triangleChart T xhat)) -
        (trianglePiolaRTInterpL k T τ_lo : Vec2 → Vec2) (triangleChart T xhat) =
        trianglePiolaPush T e_hat (triangleChart T xhat) := by
    filter_upwards [value_trianglePiolaPullWkpL_ae T m τ] with xhat hp
    have hpush_vec : trianglePiolaPush T
          (fun y ↦ vec2 (TauCeti.Wkp.value m (τ_hat 0) y) (TauCeti.Wkp.value m (τ_hat 1) y))
          (triangleChart T xhat) = vec2 (TauCeti.Wkp.value m (τ 0) (triangleChart T xhat))
            (TauCeti.Wkp.value m (τ 1) (triangleChart T xhat)) := by
      have hid := congrFun (trianglePiolaPush_trianglePiolaPull T
        (fun x ↦ vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x)))
        (triangleChart T xhat)
      rw [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply, hp]
      simpa only [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply] using hid
    have hloc_eq : (trianglePiolaRTInterpL k T τ_lo : Vec2 → Vec2) (triangleChart T xhat) =
        trianglePiolaPush T (refRTInterpL k τhat_lo : Vec2 → Vec2) (triangleChart T xhat) := by
      rw [trianglePiolaRTInterpL_def, trianglePiolaPullW1pL_lowerOrderN T hm τ]
    have hneg_push :
        -(trianglePiolaPush T (refRTInterpL k τhat_lo : Vec2 → Vec2) (triangleChart T xhat)) =
          trianglePiolaPush T (-(refRTInterpL k τhat_lo : Vec2 → Vec2)) (triangleChart T xhat) := by
      rw [show -(refRTInterpL k τhat_lo : Vec2 → Vec2) =
          (-1 : ℝ) • (refRTInterpL k τhat_lo : Vec2 → Vec2) by ext y j; simp,
        trianglePiolaPush_smul]; ext j; simp
    have hadd_push := congrFun (trianglePiolaPush_add T
      (fun y ↦ vec2 (TauCeti.Wkp.value m (τ_hat 0) y) (TauCeti.Wkp.value m (τ_hat 1) y))
      (-(refRTInterpL k τhat_lo : Vec2 → Vec2))) (triangleChart T xhat)
    rw [Pi.add_apply] at hadd_push
    rw [← hpush_vec, hloc_eq, sub_eq_add_neg, hneg_push, ← hadd_push]; congr 1
  have harea_pos : 0 < 2 * triangleArea T := mul_pos two_pos (triangleArea_pos T)
  let B := (triangleChart T).linear.toContinuousLinearMap
  have hint_eq : ∫ x in openTriangle T,
        ‖vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
          (trianglePiolaRTInterpL k T τ_lo : Vec2 → Vec2) x‖ ^ 2 = (2 * triangleArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2),
          ‖trianglePiolaPush T e_hat (triangleChart T xhat)‖ ^ 2 := by
    rw [setIntegral_openTriangle_eq_mul_ref T]; congr 1
    refine integral_congr_ae ?_; filter_upwards [herr_push_ae] with xhat hx; rw [hx]
  have hpt_le : ∀ xhat : Vec2, ‖trianglePiolaPush T e_hat (triangleChart T xhat)‖ ^ 2 ≤
      ((2 * triangleArea T)⁻¹ * ‖B‖) ^ 2 * ‖e_hat xhat‖ ^ 2 := fun xhat ↦ by
    rw [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply,
      det_triangleChart_linear, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_two,
      ← triangleArea_def, mul_pow, mul_pow, mul_assoc ((2 * triangleArea T)⁻¹ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  have hmem_ehat : IntegrableOn (fun xhat ↦ ‖e_hat xhat‖ ^ 2)
      (refOpenPolyhedron : Set Vec2) volume := by
    have hvec : MemLp (fun xhat ↦
        vec2 (TauCeti.Wkp.value m (τ_hat 0) xhat) (TauCeti.Wkp.value m (τ_hat 1) xhat)) 2
        (volume.restrict (refOpenPolyhedron : Set Vec2)) := by
      have hs (f : Lp ℝ 2 (volume.restrict (refOpenPolyhedron : Set Vec2))) (e : Vec2) :
          MemLp (fun x ↦ f x • e) 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).comp_memLp f
      have heq : (fun xhat ↦ vec2 (TauCeti.Wkp.value m (τ_hat 0) xhat)
            (TauCeti.Wkp.value m (τ_hat 1) xhat)) = fun xhat ↦
          TauCeti.Wkp.value m (τ_hat 0) xhat • vec2 1 0 +
            TauCeti.Wkp.value m (τ_hat 1) xhat • vec2 0 1 := by
        ext xhat j; fin_cases j <;> simp
      rw [heq]; exact (hs _ (vec2 1 0)).add (hs _ (vec2 0 1))
    have hrt := memLp_of_cont_isBounded refOpenPolyhedron.isOpen.measurableSet
      isBounded_refOpenPolyhedron
      (contDiff_of_mem_physicalRTSpace (refRTInterpL k τhat_lo).2).continuous
    have h_int := (hvec.sub hrt).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    rw [IntegrableOn]; refine h_int.congr (Eventually.of_forall fun xhat ↦ ?_)
    dsimp only [e_hat, τhat_lo, Pi.sub_apply]; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hint_le : ∫ xhat in (refOpenPolyhedron : Set Vec2),
        ‖trianglePiolaPush T e_hat (triangleChart T xhat)‖ ^ 2 ≤
      ((2 * triangleArea T)⁻¹ * ‖B‖) ^ 2 *
        ∫ xhat in (refOpenPolyhedron : Set Vec2), ‖e_hat xhat‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hmem_ehat.const_mul _) refOpenPolyhedron.isOpen.measurableSet
      fun xhat _ ↦ hpt_le xhat
    have hcont_push : AEStronglyMeasurable
        (fun xhat ↦ ‖trianglePiolaPush T e_hat (triangleChart T xhat)‖ ^ 2)
        (volume.restrict (refOpenPolyhedron : Set Vec2)) := by
      have h_aes : AEStronglyMeasurable
          (fun xhat ↦ ‖vec2 (TauCeti.Wkp.value m (τ 0) (triangleChart T xhat))
              (TauCeti.Wkp.value m (τ 1) (triangleChart T xhat)) -
            (trianglePiolaRTInterpL k T τ_lo : Vec2 → Vec2) (triangleChart T xhat)‖ ^ 2)
          (volume.restrict (refOpenPolyhedron : Set Vec2)) := by
        have hq := qmp_triangleChart_restrict T
        have h0q := (Lp.memLp (TauCeti.Wkp.value m (τ 0))).aestronglyMeasurable
          |>.comp_quasiMeasurePreserving hq
        have h1q := (Lp.memLp (TauCeti.Wkp.value m (τ 1))).aestronglyMeasurable
          |>.comp_quasiMeasurePreserving hq
        have hrt_c := ((contDiff_of_mem_physicalRTSpace
          (trianglePiolaRTInterpL k T τ_lo).2).continuous.comp
          (contDiff_affineEquiv (triangleChart T)).continuous).aestronglyMeasurable
          (μ := volume.restrict (refOpenPolyhedron : Set Vec2))
        exact (((h0q.smul_const (vec2 1 0)).add (h1q.smul_const (vec2 0 1))).congr
          (Eventually.of_forall fun xhat ↦ by ext j; fin_cases j <;> simp)).sub hrt_c |>.norm.pow
          2
      exact h_aes.congr (by filter_upwards [herr_push_ae] with xhat hx; rw [hx])
    exact ⟨hcont_push, HasFiniteIntegral.mono' (hmem_ehat.const_mul _).2
      (Eventually.of_forall fun xhat ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le xhat)⟩
  have hscale : Real.sqrt (2 * triangleArea T) * ((2 * triangleArea T)⁻¹ * ‖B‖) ≤ Real.sqrt σ := by
    have hsqrt_lo :
        Real.sqrt 2 * triangleDiam T / Real.sqrt σ ≤ Real.sqrt (2 * triangleArea T) := by
      have h1 := Real.sqrt_le_sqrt (show 2 * triangleDiam T ^ 2 / σ ≤ 2 * triangleArea T by
        have hda := hreg.triangleDiam_sq_div_le_triangleArea
        linarith [show 2 * (triangleDiam T ^ 2 / σ) = 2 * triangleDiam T ^ 2 / σ by ring])
      rwa [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (triangleDiam_pos T).le] at h1
    have hsq_eq : Real.sqrt (2 * triangleArea T) * (2 * triangleArea T)⁻¹ =
        (Real.sqrt (2 * triangleArea T))⁻¹ := by
      have h1 : Real.sqrt (2 * triangleArea T) * (Real.sqrt (2 * triangleArea T) ^ 2)⁻¹ =
          (Real.sqrt (2 * triangleArea T))⁻¹ := by field_simp [(Real.sqrt_pos.mpr harea_pos).ne']
      rwa [Real.sq_sqrt harea_pos.le] at h1
    calc _ = (Real.sqrt (2 * triangleArea T))⁻¹ * ‖B‖ := by rw [← mul_assoc, hsq_eq]
      _ ≤ (Real.sqrt 2 * triangleDiam T / Real.sqrt σ)⁻¹ * (Real.sqrt 2 * triangleDiam T) :=
          mul_le_mul (inv_anti₀ (by have := triangleDiam_pos T; positivity) hsqrt_lo)
            (opNorm_triangleChart_linear_le T) (norm_nonneg _)
            (inv_nonneg.mpr (by have := triangleDiam_pos T; positivity))
      _ = Real.sqrt σ := by
          field_simp [(triangleDiam_pos T).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hσ).ne']
  rw [hint_eq, Real.sqrt_mul harea_pos.le]
  have hsqrt_le := (Real.sqrt_le_sqrt hint_le).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  exact ((mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _))

/-- **Physical-triangle $W^{m,2}$ $L^2$-approximation bound for `trianglePiolaRTInterpL`**
(`\label{thm:ss-local-rt-approx}`): for `1 ≤ m ≤ k + 1` and `σ > 0`, there exists `C > 0`
such that on every `σ`-shape-regular triangle `T`,
`‖τ - trianglePiolaRTInterpL k T τ‖_{[L^2(T)]^2} ≤ C * triangleDiam T ^ m * |τ|_{[H^m(T)]^2}`. -/
theorem exists_trianglePiola_rtInterp_approx_bound (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ τ : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m,
        Real.sqrt (∫ x in openTriangle T,
          ‖vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
            (trianglePiolaRTInterpL k T (fun j ↦ lowerOrderN (openTriangleOpens T) hm (τ j)) :
              Vec2 → Vec2) x‖ ^ 2) ≤
          C * triangleDiam T ^ m *
            Real.sqrt (sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 0) ^ 2 +
              sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 1) ^ 2) := by
  obtain ⟨C_ref, hC_ref, href⟩ := exists_ref_rtInterp_approx_bound k m hm hmk
  let C : ℝ := Real.sqrt σ * C_ref * (2 * (σ / Real.sqrt 2 * triangleScaleConst σ m))
  have hsc_pos := triangleScaleConst_pos hσ m
  refine ⟨C, by positivity, fun {T} hreg τ ↦ ?_⟩
  let τ_hat := trianglePiolaPullWkpL T m τ
  set s0 := sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 0)
  set s1 := sobolevSeminorm (openTriangleOpens T) m m le_rfl (τ 1)
  let K := (σ / Real.sqrt 2 * triangleScaleConst σ m) * triangleDiam T ^ m
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (div_nonneg hσ.le (Real.sqrt_nonneg _))
    hsc_pos.le) (pow_nonneg (triangleDiam_pos T).le _)
  have hhat_sem_sq :
      Real.sqrt (sobolevSeminorm refOpenPolyhedron m m le_rfl (τ_hat 0) ^ 2 +
          sobolevSeminorm refOpenPolyhedron m m le_rfl (τ_hat 1) ^ 2) ≤
        2 * K * Real.sqrt (s0 ^ 2 + s1 ^ 2) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg zero_le_two hK_nn) (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h0sq := pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
      (sobolevSeminorm_trianglePiolaPullWkpL_le hσ hreg τ 0) 2
    have h1sq := pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
      (sobolevSeminorm_trianglePiolaPullWkpL_le hσ hreg τ 1) 2
    have hsum_sq : (s0 + s1) ^ 2 ≤ 2 * (s0 ^ 2 + s1 ^ 2) := by nlinarith [sq_nonneg (s0 - s1)]
    calc _ ≤ (K * (s0 + s1)) ^ 2 + (K * (s0 + s1)) ^ 2 := add_le_add h0sq h1sq
      _ = 2 * K ^ 2 * (s0 + s1) ^ 2 := by ring
      _ ≤ 2 * K ^ 2 * (2 * (s0 ^ 2 + s1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg zero_le_two (sq_nonneg K))
      _ = (2 * K) ^ 2 * (s0 ^ 2 + s1 ^ 2) := by ring
  calc _ ≤ Real.sqrt σ * Real.sqrt (∫ xhat in (refOpenPolyhedron : Set Vec2),
        ‖vec2 (TauCeti.Wkp.value m (τ_hat 0) xhat) (TauCeti.Wkp.value m (τ_hat 1) xhat) -
          (refRTInterpL k (fun j ↦ lowerOrderN refOpenPolyhedron hm (τ_hat j)) :
            Vec2 → Vec2) xhat‖ ^ 2) := trianglePiola_push_l2_bound k m hm hσ hreg τ
    _ ≤ Real.sqrt σ * (C_ref * Real.sqrt (sobolevSeminorm refOpenPolyhedron m m le_rfl (τ_hat 0) ^ 2
          + sobolevSeminorm refOpenPolyhedron m m le_rfl (τ_hat 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (href τ_hat) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt σ * (C_ref * (2 * K * Real.sqrt (s0 ^ 2 + s1 ^ 2))) := by gcongr
    _ = C * triangleDiam T ^ m * Real.sqrt (s0 ^ 2 + s1 ^ 2) := by dsimp only [C, K]; ring

end LocalRTApprox

end FiniteElement.SimplicialSobolev

end
