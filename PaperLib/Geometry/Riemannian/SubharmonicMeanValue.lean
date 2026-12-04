/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.GeodesicConvex.GeodesicFlow
public import PaperLib.Geometry.Riemannian.HessianComparison
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.NormalChart
import PaperLib.Geometry.Riemannian.ComparisonFunction
import PaperLib.Geometry.Riemannian.SubharmonicKernel
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Subharmonicity of Convex Functions and Mean Value Inequalities

This module proves two foundational analytic results on smooth Riemannian manifolds:

1. **Greene–Wu subharmonicity (`laplaceBeltrami_nonneg_of_isGeodesicConvexFun`)**:
   Every $C^2$ geodesically convex function on a boundaryless Riemannian manifold has positive
   semidefinite Riemannian Hessian and is therefore subharmonic (`0 ≤ laplaceBeltrami I f x`).
2. **Laplacian comparison (`RiemannianGeometry.laplaceBeltrami_dist_ge_curvatureCotangent`)**:
   On a normal ball with radial sectional curvature bounded above by `b`, the Laplacian of
   distance satisfies `((finrank ℝ E : ℝ) - 1) * curvatureCotangent b (dist p z) ≤ Δ (dist p) z`.
3. **Schoen–Yau MVI (`RiemannianGeometry.subharmonic_le_inv_modelBallVolume_mul_integral`)**:
   On a normal ball `B_R(p)` with radial sectional curvature bounded above by `k`, any nonnegative
   $C^2$ subharmonic function satisfies `f p ≤ (modelBallVolume n k R)⁻¹ * ∫_{B_R(p)} f dV`,
   together with an injectivity-radius version and concrete Euclidean witnesses.

## Main declarations

* `RiemannianGeometry.hessian_nonneg_of_isGeodesicConvexFunOn`,
  `RiemannianGeometry.hessian_nonneg_of_isGeodesicConvexFun`
* `RiemannianGeometry.laplaceBeltrami_nonneg_of_isGeodesicConvexFun`
* `RiemannianGeometry.laplaceBeltrami_dist_ge_curvatureCotangent`
* `RiemannianGeometry.subharmonic_le_inv_modelBallVolume_mul_lintegral`,
  `RiemannianGeometry.subharmonic_le_inv_modelBallVolume_mul_integral_of_integrableOn`,
  `RiemannianGeometry.subharmonic_le_inv_modelBallVolume_mul_integral`,
  `RiemannianGeometry.subharmonic_le_inv_modelBallVolume_mul_integral_of_lt_injectivityRadius`
* `RiemannianGeometry.euclidean2_convex_subharmonic_witness`,
  `RiemannianGeometry.euclidean2_subharmonic_meanValue_witness`
-/

public section

open Bundle CovariantDerivative Filter Function GeodesicConvex Manifold MeasureTheory Metric
  Module Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-- Helper: transporting a tangent vector along an equality of base points is the identity on
`E`. -/
private lemma eqRec_tangentSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {y z : M} (h : y = z) (w : TangentSpace I y) :
    (h ▸ w : TangentSpace I z) = w := by
  subst h
  rfl

/-! ### 1. Greene–Wu subharmonicity of geodesically convex functions -/

section GreeneWu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Helper: if `g : ℝ → ℝ` is convex and differentiable on `Icc (-ε) ε` (`0 < ε`) and `deriv g`
has derivative `c` at `0`, then `0 ≤ c`. -/
private lemma nonneg_of_hasDerivAt_deriv_of_convexOn {g : ℝ → ℝ} {ε c : ℝ} (hε : 0 < ε)
    (hconv : ConvexOn ℝ (Icc (-ε) ε) g) (hdiff : ∀ t ∈ Icc (-ε) ε, DifferentiableAt ℝ g t)
    (hc : HasDerivAt (deriv g) c 0) : 0 ≤ c := by
  have hmono : MonotoneOn (deriv g) (Icc (-ε) ε) := ConvexOn.monotoneOn_deriv hconv hdiff
  have htend : Tendsto (fun t : ℝ ↦ (deriv g t - deriv g 0) / t) (𝓝[>] 0) (𝓝 c) := by
    have hslope := hc.tendsto_slope_zero
    refine (hslope.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [div_eq_inv_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  exact div_nonneg (sub_nonneg.mpr (hmono ⟨by linarith, hε.le⟩
    ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le)) ht.1.le

/-- On an open set `U`, if `f : M → ℝ` is geodesically convex on `U` and `C²` at `x ∈ U`, then its
Riemannian Hessian at `x` is positive semidefinite. -/
theorem hessian_nonneg_of_isGeodesicConvexFunOn {U : Set M} (hU : IsOpen U)
    {f : M → ℝ} (hf_conv : IsGeodesicConvexFunOn I U f) {x : M} (hx : x ∈ U)
    (hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f x) (v : TangentSpace I x) :
    0 ≤ hessian I f x v v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let η : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
  have hη0 : η 0 = x := by simp [η]
  have hmd_η : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ η 0 := contMDiffAt_riemannianExp_smul_zero x v
  have hcomp_c2 : ContDiffAt ℝ 2 (f ∘ η) 0 := by
    rw [← contMDiffAt_iff_contDiffAt]
    have hf_eta : ContMDiffAt I 𝓘(ℝ) 2 f (η 0) := by simpa [hη0] using hf_c2
    exact hf_eta.comp 0 (hmd_η.of_le (by simp))
  obtain ⟨u, hu_nhds, hu_cd⟩ := hcomp_c2.contDiffOn (m := (1 : ℕ∞ω)) (by norm_num) (by simp)
  have hmem_nhds :
      ({t : ℝ | η t ∈ U} ∩ {t : ℝ | t ∈ geodesicInterval I M x v}) ∩ interior u ∈ 𝓝 (0 : ℝ) := by
    refine Filter.inter_mem (Filter.inter_mem ?_ ?_) (interior_mem_nhds.mpr hu_nhds)
    · exact hmd_η.continuousAt.preimage_mem_nhds (by simpa [η] using hU.mem_nhds hx)
    · exact isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  have hIcc_sub : Icc (-(ε / 2)) (ε / 2) ⊆
      ({t : ℝ | η t ∈ U} ∩ {t : ℝ | t ∈ geodesicInterval I M x v}) ∩ interior u :=
    fun t ht ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  have hgeo_Icc : IsGeodesicCurveOn I η (Icc (-(ε / 2)) (ε / 2)) := by
    have hmax := (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn
    have hEq : EqOn η (maximalGeodesic I M x v) (Icc (-(ε / 2)) (ε / 2)) := fun t _ ↦
      riemannianExp_smul x v t
    exact (hmax.mono (uniqueDiffOn_Icc (by linarith))
      fun t ht ↦ (hIcc_sub ht).1.2).congr hEq
  have hmaps : MapsTo η (Icc (-(ε / 2)) (ε / 2)) U := fun t ht ↦ (hIcc_sub ht).1.1
  have hconv : ConvexOn ℝ (Icc (-(ε / 2)) (ε / 2)) (f ∘ η) :=
    hf_conv (by linarith) hgeo_Icc hmaps
  have hdiff : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), DifferentiableAt ℝ (f ∘ η) t := fun t ht ↦
    (hu_cd.differentiableOn one_ne_zero).differentiableAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds (hIcc_sub ht).2) interior_subset)
  have hderiv2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf_c2
    (Icc_mem_nhds (by linarith) (by linarith)) hgeo_Icc hη0
  have hvel : (hη0 ▸ curveVelocity I η 0 : TangentSpace I x) = v :=
    (eqRec_tangentSpace hη0 _).trans (by simp [η, curveVelocity_riemannianExp_smul_zero])
  rw [hvel] at hderiv2
  exact nonneg_of_hasDerivAt_deriv_of_convexOn (half_pos hε) hconv hdiff hderiv2

/-- Every globally geodesically convex function `f : M → ℝ` that is `C²` at `x` has positive
semidefinite Riemannian Hessian at `x`. -/
theorem hessian_nonneg_of_isGeodesicConvexFun {f : M → ℝ} (hf_conv : IsGeodesicConvexFun I f)
    {x : M} (hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f x) (v : TangentSpace I x) :
    0 ≤ hessian I f x v v :=
  hessian_nonneg_of_isGeodesicConvexFunOn isOpen_univ hf_conv (mem_univ x) hf_c2 v

/-- **Greene–Wu subharmonicity theorem**: every globally geodesically convex function `f : M → ℝ`
that is `C²` at `x` is subharmonic at `x` (`0 ≤ laplaceBeltrami I f x`). -/
theorem laplaceBeltrami_nonneg_of_isGeodesicConvexFun {f : M → ℝ}
    (hf_conv : IsGeodesicConvexFun I f) {x : M} (hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    0 ≤ laplaceBeltrami I f x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I f x b]
  exact Finset.sum_nonneg fun i _ ↦ hessian_nonneg_of_isGeodesicConvexFun hf_conv hf_c2 (b i)

end GreeneWu

/-! ### 2. Locality helpers and Laplacian comparison for the radial distance -/

section LaplacianComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Diagonal Riemannian Hessian depends only on the local germ of `f` at `x`. -/
private lemma hessian_diag_eq_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hev : f =ᶠ[𝓝 x] g) (v : TangentSpace I x) :
    hessian I f x v v = hessian I g x v v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let η : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
  have hη0 : η 0 = x := by simp [η]
  have hcont : ContinuousAt η 0 := (contMDiffAt_riemannianExp_smul_zero x v).continuousAt
  have hmem : geodesicInterval I M x v ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hgeo : IsGeodesicCurveOn I η (Icc (-(ε / 2)) (ε / 2)) := by
    have hmax := (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn
    have hEq : EqOn η (maximalGeodesic I M x v) (Icc (-(ε / 2)) (ε / 2)) := fun t _ ↦
      riemannianExp_smul x v t
    exact (hmax.mono (uniqueDiffOn_Icc (by linarith)) fun t ht ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2])).congr hEq
  have hvel : (hη0 ▸ curveVelocity I η 0 : TangentSpace I x) = v :=
    (eqRec_tangentSpace hη0 _).trans (by simp [η, curveVelocity_riemannianExp_smul_zero])
  have hf2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf
    (Icc_mem_nhds (by linarith) (by linarith)) hgeo hη0
  have hg2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hg
    (Icc_mem_nhds (by linarith) (by linarith)) hgeo hη0
  rw [hvel] at hf2 hg2
  have hfg_eta : (f ∘ η) =ᶠ[𝓝 (0 : ℝ)] (g ∘ η) :=
    hev.comp_tendsto (hη0 ▸ hcont.tendsto)
  have hderiv_eq : deriv (f ∘ η) =ᶠ[𝓝 (0 : ℝ)] deriv (g ∘ η) := hfg_eta.deriv
  exact hf2.deriv.symm.trans ((hderiv_eq.deriv_eq).trans hg2.deriv)

/-- The Laplace–Beltrami operator depends only on the local germ of `f` at `x`. -/
private lemma laplaceBeltrami_eq_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hev : f =ᶠ[𝓝 x] g) :
    laplaceBeltrami I f x = laplaceBeltrami I g x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I f x b, laplaceBeltrami_eq_sum_hessian I g x b]
  exact Finset.sum_congr rfl fun i _ ↦ hessian_diag_eq_of_eventuallyEq hf hg hev (b i)

/-- **Laplacian comparison theorem for the radial distance**: on a normal ball `Metric.ball p r`
whose radial sectional curvatures are bounded above by `b`, for `z ∈ Metric.ball p r \ {p}`
(with `dist p z < π / √b` when `0 < b`),
`((finrank ℝ E : ℝ) - 1) * curvatureCotangent b (dist p z) ≤ laplaceBeltrami I (dist p) z`. -/
theorem laplaceBeltrami_dist_ge_curvatureCotangent [IsRiemannianManifold I M]
    {p z : M} {r b : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < b → dist p z < Real.pi / Real.sqrt b)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b) :
    ((Module.finrank ℝ E : ℝ) - 1) * curvatureCotangent b (dist p z) ≤
      laplaceBeltrami I (dist p) z := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let bs := stdOrthonormalBasis ℝ (TangentSpace I z)
  rw [laplaceBeltrami_eq_sum_hessian I (dist p) z bs]
  set g : TangentSpace I z := mgradient I (dist p) z
  have hg1 : ‖g‖ = 1 := norm_mgradient_dist_eq_one hU hz hnez
  have hsum_norm :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I z)), ‖bs i‖ ^ 2) =
        (Module.finrank ℝ E : ℝ) := by
    simp [bs.orthonormal.1]
  have hsum_inner :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I z)), (inner ℝ g (bs i)) ^ 2) = 1 := by
    have hparse := bs.sum_inner_mul_inner g g
    have hsq : ∑ i, (inner ℝ g (bs i)) ^ 2 = ∑ i, inner ℝ g (bs i) * inner ℝ (bs i) g :=
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (bs i) g, sq]
    rw [hsq, hparse, real_inner_self_eq_norm_sq, hg1, one_pow]
  have hle :
      (∑ i, curvatureCotangent b (dist p z) * (‖bs i‖ ^ 2 - (inner ℝ g (bs i)) ^ 2)) ≤
        ∑ i, hessian I (dist p) z (bs i) (bs i) :=
    Finset.sum_le_sum fun i _ ↦
      hessian_dist_ge_curvatureCotangent_sub_sq hU hz hnez hdom hK (bs i)
  have hcalc :
      (∑ i, curvatureCotangent b (dist p z) * (‖bs i‖ ^ 2 - (inner ℝ g (bs i)) ^ 2)) =
        ((Module.finrank ℝ E : ℝ) - 1) * curvatureCotangent b (dist p z) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_norm, hsum_inner]
    ring
  rwa [hcalc] at hle

end LaplacianComparison

/-! ### 3. Schoen–Yau mean value inequality for subharmonic functions -/

section SchoenYauMVI

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
/-- Radial test function constructed from a squared-radius profile `h : ℝ → ℝ` on a normal ball
`Metric.ball p r`, extended by `0` outside. -/
private def syRadialFun (p : M) (r : ℝ) (h : ℝ → ℝ) (x : M) : ℝ :=
  @ite ℝ (x ∈ Metric.ball p r) (Classical.propDecidable _)
    (h (‖riemannianLog I M p (Metric.ball 0 r) x‖ ^ 2)) 0

private lemma syRadialFun_eq_of_mem_ball {p x : M} {r : ℝ} {h : ℝ → ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hx : x ∈ Metric.ball p r) :
    syRadialFun I p r h x = h (dist p x ^ 2) := by
  simp [syRadialFun, hx, norm_riemannianLog_eq_dist hU hx]

private lemma syRadialFun_eq_zero_of_le_dist {p x : M} {r s : ℝ} {h : ℝ → ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hs0 : 0 ≤ s) (_hsr : s < r)
    (hh : ∀ u : ℝ, s ^ 2 ≤ u → h u = 0) (hx : s ≤ dist p x) :
    syRadialFun I p r h x = 0 := by
  by_cases hball : x ∈ Metric.ball p r
  · rw [syRadialFun_eq_of_mem_ball hU hball]
    exact hh _ (sq_le_sq' (by linarith [dist_nonneg (x := p) (y := x), hs0]) hx)
  · simp [syRadialFun, hball]

private lemma closedBall_eq_image_riemannianExp {p : M} {r s : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hs0 : 0 ≤ s) (hsr : s < r) :
    Metric.closedBall p s = riemannianExp I M p '' Metric.closedBall 0 s := by
  have hsub : Metric.closedBall (0 : TangentSpace I p) s ⊆ Metric.ball 0 r := fun v hv ↦ by
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hv).trans_lt hsr
  rw [hU.image_riemannianExp_closedBall hsub hs0]
  ext x
  simp [Metric.mem_closedEBall, Metric.mem_closedBall, edist_dist, dist_comm,
    ENNReal.ofReal_le_ofReal_iff hs0]

private lemma ball_eq_image_riemannianExp {p : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (_hr : 0 < r) :
    Metric.ball p r = riemannianExp I M p '' Metric.ball 0 r := by
  rw [hU.image_riemannianExp_ball Subset.rfl]
  ext x
  simp [Metric.mem_ball, dist_comm]

private lemma hasCompactSupport_syRadialFun {p : M} {r s : ℝ} {h : ℝ → ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hs0 : 0 ≤ s) (hsr : s < r)
    (hh : ∀ u : ℝ, s ^ 2 ≤ u → h u = 0) :
    HasCompactSupport (syRadialFun I p r h) := by
  have hsub : Metric.closedBall (0 : TangentSpace I p) s ⊆ expDomain I M p := fun v hv ↦
    hU.subset_expDomain
      (by rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hv).trans_lt hsr)
  have hcomp : IsCompact (Metric.closedBall p s) := by
    rw [closedBall_eq_image_riemannianExp hU hs0 hsr]
    exact isCompact_riemannianExp_image_closedBall p hsub
  refine HasCompactSupport.intro hcomp fun x hx ↦ ?_
  have hlt : s < dist p x := by
    simpa only [Metric.mem_closedBall, not_le, dist_comm] using hx
  exact syRadialFun_eq_zero_of_le_dist hU hs0 hsr hh hlt.le

private lemma contMDiff_syRadialFun {p : M} {r s : ℝ} {h : ℝ → ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hs0 : 0 ≤ s) (hsr : s < r)
    (hh_c2 : ContDiff ℝ 2 h) (hh_zero : ∀ u : ℝ, s ^ 2 ≤ u → h u = 0) :
    ContMDiff I 𝓘(ℝ) 2 (syRadialFun I p r h) := by
  intro x
  by_cases hball : x ∈ Metric.ball p r
  · have hev : syRadialFun I p r h =ᶠ[𝓝 x]
        fun y ↦ h (‖riemannianLog I M p (Metric.ball 0 r) y‖ ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
      simp [syRadialFun, hy]
    have hlog_c2 : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2
        (riemannianLog I M p (Metric.ball 0 r)) x :=
      (hU.contMDiffOn_riemannianLog.contMDiffAt
        (hU.isOpen_image.mem_nhds (mem_image_riemannianExp_ball_of_mem_ball hU hball))).of_le
        (by simp)
    have hsq_c2 : ContMDiffAt I 𝓘(ℝ) 2
        (fun y ↦ ‖riemannianLog I M p (Metric.ball 0 r) y‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp x hlog_c2
    exact (hh_c2.contDiffAt.contMDiffAt.comp x hsq_c2).congr_of_eventuallyEq hev
  · have hs_lt : s < dist p x := by
      have hr_le : r ≤ dist p x := by
        simpa only [Metric.mem_ball, not_lt, dist_comm] using hball
      exact hsr.trans_le hr_le
    have hx_compl : x ∈ (Metric.closedBall p s)ᶜ := by
      simpa [Metric.mem_closedBall, not_le, dist_comm] using hs_lt
    have hev : syRadialFun I p r h =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx_compl] with y hy
      have hy_lt : s < dist p y := by simpa [Metric.mem_closedBall, not_le, dist_comm] using hy
      exact syRadialFun_eq_zero_of_le_dist hU hs0 hsr hh_zero hy_lt.le
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- At the center `p`, `Δ(φ ∘ dist(p, ·)²) p = rhs (dist p p)`. -/
private lemma laplaceBeltrami_syRadialFun_phi_self {r ε δ c : ℝ} {φ rhs : ℝ → ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hord : ε + 3 * δ < r) (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_zero : ∀ u : ℝ, (r - δ) ^ 2 ≤ u → φ u = 0)
    (hφ_aff : ∀ u : ℝ, u < ε ^ 2 → φ u = φ 0 - c * u)
    (hrhs0 : rhs 0 = -2 * (Module.finrank ℝ E : ℝ) * c)
    {p : M} (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    laplaceBeltrami I (syRadialFun I p r φ) p = rhs (dist p p) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hrδ : r - δ < r := by linarith
  let f : M → ℝ := syRadialFun I p r φ
  have hf_c2 : ContMDiff I 𝓘(ℝ) 2 f :=
    contMDiff_syRadialFun hU (by linarith) hrδ hφ_c2 hφ_zero
  have hhess : ∀ v : TangentSpace I p, hessian I f p v v = -2 * c * ‖v‖ ^ 2 := by
    intro v
    let η : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
    have hη0 : η 0 = p := by simp [η]
    have hmd_η : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ η 0 := contMDiffAt_riemannianExp_smul_zero p v
    have hmem : ({t : ℝ | η t ∈ Metric.ball p ε} ∩
        {t : ℝ | t ∈ geodesicInterval I M p v}) ∈ 𝓝 (0 : ℝ) := by
      refine Filter.inter_mem ?_ (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)
      exact hmd_η.continuousAt.preimage_mem_nhds
        (by simpa [η] using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hgeo : IsGeodesicCurveOn I η (Icc (-(δ₀ / 2)) (δ₀ / 2)) := by
      have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn
      have hEq : EqOn η (maximalGeodesic I M p v) (Icc (-(δ₀ / 2)) (δ₀ / 2)) := fun t _ ↦
        riemannianExp_smul p v t
      exact (hmax.mono (uniqueDiffOn_Icc (by linarith)) fun t ht ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [ht.1, ht.2])).2).congr hEq
    have h1 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf_c2.contMDiffAt
      (Icc_mem_nhds (by linarith) (by linarith)) hgeo hη0
    have hvel : (hη0 ▸ curveVelocity I η 0 : TangentSpace I p) = v :=
      (eqRec_tangentSpace hη0 _).trans (by simp [η, curveVelocity_riemannianExp_smul_zero])
    rw [hvel] at h1
    have hεr : ε < r := by linarith
    have hcomp_ev : f ∘ η =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ φ 0 - c * ‖v‖ ^ 2 * t ^ 2 := by
      have hδ₀_pos : 0 < min (δ₀ / 2) (if ‖v‖ = 0 then 1 else ε / (2 * ‖v‖)) := by
        split_ifs with hv0
        · exact lt_min (half_pos hδ₀) one_pos
        · exact lt_min (half_pos hδ₀)
            (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hv0))))
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have htv_norm : ‖t • v‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hv0 : ‖v‖ = 0
        · simp [hv0, hε]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv0)
          have ht2 : |t| < ε / (2 * ‖v‖) := by
            simpa [hv0] using ht.trans_le (min_le_right _ _)
          have := mul_lt_mul_of_pos_right ht2 hv_pos
          have heq : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv0]
          linarith
      have htv_mem : t • v ∈ Metric.ball (0 : TangentSpace I p) r := by
        rw [mem_ball_zero_iff]; exact htv_norm.trans hεr
      have hη_mem : η t ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_comm, hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl htv_mem]
        exact mem_ball_zero_iff.mp htv_mem
      have hdist_eq : dist p (η t) = |t| * ‖v‖ := by
        rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl htv_mem, norm_smul, Real.norm_eq_abs]
      have hsq_lt : dist p (η t) ^ 2 < ε ^ 2 := by
        rw [hdist_eq, ← Real.norm_eq_abs, ← norm_smul]
        exact sq_lt_sq' (by linarith [norm_nonneg (t • v), hε]) htv_norm
      dsimp only [Function.comp_apply, f]
      rw [syRadialFun_eq_of_mem_ball hU hη_mem, hφ_aff _ hsq_lt, hdist_eq, mul_pow, sq_abs]
      ring
    have hd1_ev : deriv (f ∘ η) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ -2 * c * ‖v‖ ^ 2 * t := by
      filter_upwards [hcomp_ev.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ ↦ φ 0 - c * ‖v‖ ^ 2 * s ^ 2)
          (-2 * c * ‖v‖ ^ 2 * t) t := by
        convert (hasDerivAt_const t (φ 0)).sub
          ((hasDerivAt_pow 2 t).const_mul (c * ‖v‖ ^ 2)) using 1
        ring
      exact hd.deriv
    have h2 : HasDerivAt (deriv (f ∘ η)) (-2 * c * ‖v‖ ^ 2) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * c * ‖v‖ ^ 2 * t) (-2 * c * ‖v‖ ^ 2) 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_mul (-2 * c * ‖v‖ ^ 2) using 1
        · funext t; rfl
        · ring
      exact hd.congr_of_eventuallyEq hd1_ev
    exact h1.unique h2
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [laplaceBeltrami_eq_sum_hessian I f p b]
  have hsum : (∑ i : Fin (Module.finrank ℝ (TangentSpace I p)), hessian I f p (b i) (b i)) =
      -2 * (Module.finrank ℝ E : ℝ) * c := by
    simp_rw [hhess, b.orthonormal.1, one_pow, mul_one, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    change (Module.finrank ℝ E : ℝ) * (-2 * c) = -2 * (Module.finrank ℝ E : ℝ) * c
    ring
  rw [hsum, dist_self, hrhs0]

/-- Away from `p` inside `Metric.ball p r`, `Δ(φ ∘ dist(p, ·)²) x ≤ rhs (dist p x)`. -/
private lemma laplaceBeltrami_syRadialFun_phi_le {k r δ : ℝ} {φ rhs : ℝ → ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_zero : ∀ u : ℝ, (r - δ) ^ 2 ≤ u → φ u = 0)
    (hη_d_np : ∀ t : ℝ, 0 < t → deriv (fun s ↦ φ (s ^ 2)) t ≤ 0)
    (h_ode : ∀ t : ℝ, 0 < t → t < r →
      deriv (deriv (fun s ↦ φ (s ^ 2))) t +
        ((Module.finrank ℝ E : ℝ) - 1) * curvatureCotangent k t *
          deriv (fun s ↦ φ (s ^ 2)) t = rhs t)
    {p x : M} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k)
    (hx : x ∈ Metric.ball p r) (hne : x ≠ p) :
    laplaceBeltrami I (syRadialFun I p r φ) x ≤ rhs (dist p x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hrδ : r - δ < r := by linarith
  let f : M → ℝ := syRadialFun I p r φ
  let η : ℝ → ℝ := fun s ↦ φ (s ^ 2)
  have hf_c2 : ContMDiff I 𝓘(ℝ) 2 f := contMDiff_syRadialFun hU (by linarith) hrδ hφ_c2 hφ_zero
  have hdist_pos : 0 < dist p x := dist_pos.mpr hne.symm
  have hdist_lt : dist p x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) x :=
    (contMDiffAt_dist_of_mem_ball_ne hU hx hne).of_le (by simp)
  have hη_c2_all : ContDiff ℝ 2 η := hφ_c2.comp (contDiff_id.pow 2)
  have hη_c2 : ContDiffAt ℝ 2 η (dist p x) := hη_c2_all.contDiffAt
  have hcomp_c2 : ContMDiffAt I 𝓘(ℝ) 2 (η ∘ dist p) x :=
    hη_c2.contMDiffAt.comp x hdist_c2
  have hev : f =ᶠ[𝓝 x] η ∘ dist p := by
    have hmem : Metric.ball p r ∩ ({p}ᶜ : Set M) ∈ 𝓝 x :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx) (isOpen_ne.mem_nhds hne)
    filter_upwards [hmem] with y ⟨hy_ball, _⟩
    dsimp only [Function.comp_apply, f, η]
    exact syRadialFun_eq_of_mem_ball hU hy_ball
  rw [laplaceBeltrami_eq_of_eventuallyEq hf_c2.contMDiffAt hcomp_c2 hev]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I (η ∘ dist p) x b]
  have hsum :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
          hessian I (η ∘ dist p) x (b i) (b i)) =
        deriv η (dist p x) * laplaceBeltrami I (dist p) x + deriv (deriv η) (dist p x) := by
    have hterm : ∀ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        hessian I (η ∘ dist p) x (b i) (b i) =
          deriv η (dist p x) * hessian I (dist p) x (b i) (b i) +
            deriv (deriv η) (dist p x) * (inner ℝ (mgradient I (dist p) x) (b i)) ^ 2 := by
      intro i
      rw [hessian_comp (I := I) hη_c2 hdist_c2 (b i) (b i), ← inner_mgradient, sq]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← laplaceBeltrami_eq_sum_hessian I (dist p) x b]
    have hgrad_sum :
        (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
            (inner ℝ (mgradient I (dist p) x) (b i)) ^ 2) = 1 := by
      have hsq :
          ∑ i, (inner ℝ (mgradient I (dist p) x) (b i)) ^ 2 =
            ∑ i, inner ℝ (mgradient I (dist p) x) (b i) *
              inner ℝ (b i) (mgradient I (dist p) x) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) _, sq]
      rw [hsq, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq,
        norm_mgradient_dist_eq_one hU hx hne, one_pow]
    rw [hgrad_sum, mul_one]
  rw [hsum]
  have hK_x :
      let v := riemannianLog I M p (Metric.ball 0 r) x
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p x),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k := by
    intro v u t ht w hli
    have hv_norm : ‖v‖ = dist p x := norm_riemannianLog_eq_dist hU hx
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hv_norm, inv_mul_cancel₀ hdist_pos.ne']
    exact hK u hu_norm t ⟨ht.1, ht.2.trans hdist_lt⟩ w hli
  have hlap_dist := laplaceBeltrami_dist_ge_curvatureCotangent hU hx hne
    (fun hk ↦ hdist_lt.trans (hdom hk)) hK_x
  have hmul := mul_le_mul_of_nonpos_left hlap_dist (hη_d_np (dist p x) hdist_pos)
  have hode_x := h_ode (dist p x) hdist_pos hdist_lt
  change deriv (deriv η) (dist p x) +
    ((Module.finrank ℝ E : ℝ) - 1) * curvatureCotangent k (dist p x) *
      deriv η (dist p x) = rhs (dist p x) at hode_x
  linarith [hmul, hode_x]

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Core Schoen–Yau mean value inequality on a normal ball within the model-sphere domain
`r < π / √k` (for `k > 0`). -/
private lemma subharmonic_le_inv_modelBallVolume_mul_lintegral_of_dom [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {r k : ℝ} (hr : 0 < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k)
    {f : M → ℝ} (hf_c2 : ContMDiffOn I 𝓘(ℝ) 2 f (Metric.ball p r))
    (hf_nonneg : ∀ x ∈ Metric.ball p r, 0 ≤ f x)
    (hf_sub : ∀ x ∈ Metric.ball p r, 0 ≤ laplaceBeltrami I f x) :
    ENNReal.ofReal (f p) ≤
      ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
        ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rcases (hf_nonneg p (Metric.mem_ball_self hr)).eq_or_lt with hfp0 | hfp_pos
  · simp [← hfp0]
  set n : ℕ := Module.finrank ℝ E
  let e : OrthonormalBasis (Fin n) ℝ (TangentSpace I p) :=
    stdOrthonormalBasis ℝ (TangentSpace I p)
  have hunit_pos : 0 < unitSphereVolume n := unitSphereVolume_pos hdim
  have hmod_vol : modelBallVolume n k r =
      unitSphereVolume n * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) := by
    rw [modelBallVolume_def]
    have hrad : modelBallRadius k r = r := by
      rw [modelBallRadius_def]
      split_ifs with hk
      · rw [max_eq_right hr.le, min_eq_left (hdom hk).le]
      · rw [max_eq_right hr.le]
    rw [hrad]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [curvatureSine_eq_modelSine]
  have hI_r_pos : 0 < ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) := by
    have hvp : 0 < modelBallVolume n k r := modelBallVolume_pos hdim hr
    nlinarith [hmod_vol, hunit_pos, hvp]
  have hunit_haar :
      (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) =
        unitSphereVolume n := by
    rfl
  have hstep_theta : ∀ θ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (θ ^ 5 * f p) ≤
        ENNReal.ofReal (modelBallVolume n k r)⁻¹ *
          ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
    intro θ hθ
    have hf_cont : ContinuousAt f p :=
      (hf_c2.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
    have hf_nhds : ∀ᶠ x in 𝓝 p, θ * f p ≤ f x :=
      hf_cont.eventually (Ici_mem_nhds (by nlinarith [hθ.2, hfp_pos]))
    obtain ⟨ρ₁, hρ₁, hρ₁_imp⟩ := Metric.eventually_nhds_iff.mp hf_nhds
    have hdens_cont : ContinuousAt (normalCoordVolDensity I M p e) 0 :=
      (contDiffOn_normalCoordVolDensity hU e).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hdens_nhds : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        θ ≤ normalCoordVolDensity I M p e y := by
      have h0 : θ < normalCoordVolDensity I M p e 0 := by
        rw [normalCoordVolDensity_zero]
        exact hθ.2
      exact hdens_cont.eventually (Ici_mem_nhds h0)
    obtain ⟨ρ₂, hρ₂, hρ₂_imp⟩ := Metric.eventually_nhds_iff.mp hdens_nhds
    obtain ⟨ε, δ, c, B, φ, rhs, hε0, hερ, hδ, hord, hc, hB_pos, hB_bd, hφ_c2, hφ_nn, hφ_zero,
      hφ_aff, hη_d_np, h_ode, hrhs_cont, hrhs_le_B, hrhs_np, hrhs0, hcore_int⟩ :=
      exists_subharmonicRadialPotential hdim hr hdom hθ.1 hθ.2 (lt_min hρ₁ hρ₂)
    have hερ₁ : ε < ρ₁ := hερ.trans_le (min_le_left _ _)
    have hερ₂ : ε < ρ₂ := hερ.trans_le (min_le_right _ _)
    let s₁ : ℝ := r - δ / 2
    let s₂ : ℝ := r - δ / 4
    have hs_pos : 0 < r - δ := by linarith
    have hrδ_s₁ : r - δ < s₁ := by dsimp [s₁]; linarith
    have hs₁_s₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hs₂_r : s₂ < r := by dsimp [s₂]; linarith
    have hs₁_pos : 0 < s₁ := hs_pos.trans hrδ_s₁
    have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs₁_s₂
    have hε_lt_s₁ : ε < s₁ := by dsimp [s₁]; linarith
    let cutProfile : ℝ → ℝ := fun u ↦ Real.smoothTransition ((s₂ ^ 2 - u) / (s₂ ^ 2 - s₁ ^ 2))
    have hcut_diff : s₂ ^ 2 - s₁ ^ 2 > 0 := by nlinarith
    have hcut_c2 : ContDiff ℝ 2 cutProfile :=
      (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).comp
        ((contDiff_const.sub contDiff_id).div_const _)
    have hcut_one : ∀ u ≤ s₁ ^ 2, cutProfile u = 1 := fun u hu ↦ by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [one_le_div hcut_diff]
      linarith
    have hcut_zero : ∀ u, s₂ ^ 2 ≤ u → cutProfile u = 0 := fun u hu ↦ by
      refine Real.smoothTransition.zero_of_nonpos ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hcut_diff.le
    let χ : M → ℝ := syRadialFun I p r cutProfile
    have hχ_c2 : ContMDiff I 𝓘(ℝ) 2 χ :=
      contMDiff_syRadialFun hU hs₂_pos.le hs₂_r hcut_c2 hcut_zero
    have hχ_nonneg : ∀ x : M, 0 ≤ χ x := fun x ↦ by
      dsimp only [χ, syRadialFun]
      split_ifs
      · exact Real.smoothTransition.nonneg _
      · exact le_rfl
    have hχ_le_one : ∀ x : M, χ x ≤ 1 := fun x ↦ by
      dsimp only [χ, syRadialFun]
      split_ifs
      · exact Real.smoothTransition.le_one _
      · exact zero_le_one
    have hχ_one_ball : ∀ x ∈ Metric.ball p s₁, χ x = 1 := fun x hx ↦ by
      have hx_ball : x ∈ Metric.ball p r :=
        Metric.ball_subset_ball (hs₁_s₂.trans hs₂_r).le hx
      dsimp only [χ]
      rw [syRadialFun_eq_of_mem_ball hU hx_ball]
      refine hcut_one _ ?_
      have hdist : dist p x < s₁ := by simpa only [dist_comm] using Metric.mem_ball.mp hx
      exact sq_le_sq' (by linarith [dist_nonneg (x := p) (y := x), hs₁_pos]) hdist.le
    classical
    let fExt : M → ℝ := fun x ↦ if x ∈ Metric.ball p r then χ x * f x else 0
    have hfExt_c2 : ContMDiff I 𝓘(ℝ) 2 fExt := by
      intro x
      by_cases hx_ball : x ∈ Metric.ball p r
      · have hev : fExt =ᶠ[𝓝 x] fun y ↦ χ y * f y := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
          dsimp only [fExt]
          rw [ite_eq_left hy]
        have hf_at : ContMDiffAt I 𝓘(ℝ) 2 f x :=
          hf_c2.contMDiffAt (Metric.isOpen_ball.mem_nhds hx_ball)
        exact ((hχ_c2.contMDiffAt).mul hf_at).congr_of_eventuallyEq hev
      · have hs₂_lt : s₂ < dist p x := by
          have hr_le : r ≤ dist p x := by
            simpa only [Metric.mem_ball, not_lt, dist_comm] using hx_ball
          exact hs₂_r.trans_le hr_le
        have hx_compl : x ∈ (Metric.closedBall p s₂)ᶜ := by
          simpa [Metric.mem_closedBall, not_le, dist_comm] using hs₂_lt
        have hev : fExt =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx_compl] with y hy
          have hy_lt : s₂ < dist p y := by simpa [Metric.mem_closedBall, not_le, dist_comm] using hy
          have hχ0 : χ y = 0 :=
            syRadialFun_eq_zero_of_le_dist hU hs₂_pos.le hs₂_r hcut_zero hy_lt.le
          dsimp only [fExt]
          rw [hχ0, zero_mul, ite_self]
        exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    have hfExt_nonneg : ∀ x : M, 0 ≤ fExt x := fun x ↦ by
      dsimp only [fExt]
      split_ifs with hx
      · exact mul_nonneg (hχ_nonneg x) (hf_nonneg x hx)
      · exact le_rfl
    have hfExt_le : ∀ x ∈ Metric.ball p r, fExt x ≤ f x := fun x hx ↦ by
      dsimp only [fExt]
      rw [ite_eq_left hx]
      exact mul_le_of_le_one_left (hf_nonneg x hx) (hχ_le_one x)
    have hfExt_eq_ball : ∀ x ∈ Metric.ball p s₁, fExt x = f x := fun x hx ↦ by
      have hx_ball : x ∈ Metric.ball p r :=
        Metric.ball_subset_ball (hs₁_s₂.trans hs₂_r).le hx
      dsimp only [fExt]
      rw [ite_eq_left hx_ball, hχ_one_ball x hx, one_mul]
    have hfExt_lap_nn : ∀ x ∈ Metric.ball p s₁, 0 ≤ laplaceBeltrami I fExt x := fun x hx ↦ by
      have hx_ball : x ∈ Metric.ball p r :=
        Metric.ball_subset_ball (hs₁_s₂.trans hs₂_r).le hx
      have hev : fExt =ᶠ[𝓝 x] f := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact hfExt_eq_ball y hy
      have hlap := laplaceBeltrami_eq_of_eventuallyEq hfExt_c2.contMDiffAt
        (hf_c2.contMDiffAt (Metric.isOpen_ball.mem_nhds hx_ball)) hev
      rw [hlap]
      exact hf_sub x hx_ball
    let ψ : M → ℝ := syRadialFun I p r φ
    have hψ_c2 : ContMDiff I 𝓘(ℝ) 2 ψ :=
      contMDiff_syRadialFun hU hs_pos.le (by linarith) hφ_c2 hφ_zero
    have hψ_comp : HasCompactSupport ψ :=
      hasCompactSupport_syRadialFun hU hs_pos.le (by linarith) hφ_zero
    have hψ_nn : ∀ x : M, 0 ≤ ψ x := fun x ↦ by
      dsimp only [ψ, syRadialFun]
      split_ifs
      · exact hφ_nn _ (sq_nonneg _)
      · exact le_rfl
    have hψ_zero_outside : ∀ x : M, x ∉ Metric.ball p s₁ → ψ x = 0 := fun x hx ↦ by
      have hs_le : r - δ ≤ dist p x := by
        have hs₁_le : s₁ ≤ dist p x := by
          simpa only [Metric.mem_ball, not_lt, dist_comm] using hx
        exact hrδ_s₁.le.trans hs₁_le
      exact syRadialFun_eq_zero_of_le_dist hU hs_pos.le (by linarith) hφ_zero hs_le
    have hcomp_s2 : IsCompact (Metric.closedBall p s₂) := by
      have hsub : Metric.closedBall (0 : TangentSpace I p) s₂ ⊆ expDomain I M p := fun v hv ↦
        hU.subset_expDomain (by
          rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hv).trans_lt hs₂_r)
      rw [closedBall_eq_image_riemannianExp hU hs₂_pos.le hs₂_r]
      exact isCompact_riemannianExp_image_closedBall p hsub
    have hfExt_comp : HasCompactSupport fExt := by
      refine HasCompactSupport.intro hcomp_s2 fun x hx ↦ ?_
      have hlt : s₂ < dist p x := by
        simpa only [Metric.mem_closedBall, not_le, dist_comm] using hx
      have hχ0 : χ x = 0 := syRadialFun_eq_zero_of_le_dist hU hs₂_pos.le hs₂_r hcut_zero hlt.le
      dsimp only [fExt]
      rw [hχ0, zero_mul, ite_self]
    have hgreen := integral_mul_laplaceBeltrami_right_eq_left hψ_c2 hψ_comp hfExt_c2
    have hnonneg_int : 0 ≤ ∫ x, ψ x * laplaceBeltrami I fExt x ∂riemannianVolume I M := by
      refine integral_nonneg fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball p s₁
      · exact mul_nonneg (hψ_nn x) (hfExt_lap_nn x hx)
      · rw [hψ_zero_outside x hx, zero_mul]
        exact le_rfl
    have hle_rhs : ∀ x : M, laplaceBeltrami I ψ x * fExt x ≤ rhs (dist p x) * fExt x := by
      intro x
      by_cases hx : x ∈ Metric.ball p r
      · refine mul_le_mul_of_nonneg_right ?_ (hfExt_nonneg x)
        rcases eq_or_ne x p with rfl | hne
        · exact (laplaceBeltrami_syRadialFun_phi_self hε0 hδ hord hφ_c2 hφ_zero
            hφ_aff hrhs0 hU).le
        · exact laplaceBeltrami_syRadialFun_phi_le hδ (by linarith) hdom hφ_c2 hφ_zero hη_d_np
            h_ode hU hK hx hne
      · dsimp only [fExt]
        rw [ite_eq_right hx, mul_zero, mul_zero]
    have hsupp_fExt : Function.support fExt ⊆ Metric.closedBall p s₂ := fun x hx ↦ by
      by_contra hnc
      have hlt : s₂ < dist p x := by
        simpa only [Metric.mem_closedBall, not_le, dist_comm] using hnc
      have hχ0 : χ x = 0 := syRadialFun_eq_zero_of_le_dist hU hs₂_pos.le hs₂_r hcut_zero hlt.le
      exact hx (by dsimp only [fExt]; rw [hχ0, zero_mul, ite_self])
    have hint_fExt : Integrable fExt (riemannianVolume I M) :=
      hfExt_c2.continuous.integrable_of_hasCompactSupport hfExt_comp
    have hint_lap_fExt :
        Integrable (fun x ↦ laplaceBeltrami I ψ x * fExt x) (riemannianVolume I M) := by
      refine ((continuous_laplaceBeltrami hψ_c2).mul
        hfExt_c2.continuous).integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro hcomp_s2 fun x hx ↦ by
        have : fExt x = 0 := by
          by_contra hne
          exact hx (hsupp_fExt hne)
        simp [this]
    have hint_rhs_fExt :
        Integrable (fun x ↦ rhs (dist p x) * fExt x) (riemannianVolume I M) := by
      refine ((hrhs_cont.comp (continuous_const.dist continuous_id)).mul
        hfExt_c2.continuous).integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro hcomp_s2 fun x hx ↦ by
        have : fExt x = 0 := by
          by_contra hne
          exact hx (hsupp_fExt hne)
        simp [this]
    have hint_neg_fExt :
        Integrable (fun x ↦ (-min 0 (rhs (dist p x))) * fExt x) (riemannianVolume I M) := by
      refine (((continuous_const.min
        (hrhs_cont.comp (continuous_const.dist continuous_id))).neg).mul
        hfExt_c2.continuous).integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro hcomp_s2 fun x hx ↦ by
        have : fExt x = 0 := by
          by_contra hne
          exact hx (hsupp_fExt hne)
        simp [this]
    have hrhs_mono :
        ∫ x, laplaceBeltrami I ψ x * fExt x ∂riemannianVolume I M ≤
          ∫ x, rhs (dist p x) * fExt x ∂riemannianVolume I M :=
      integral_mono hint_lap_fExt hint_rhs_fExt hle_rhs
    have hsplit_rhs : ∀ x : M,
        rhs (dist p x) * fExt x ≤
          B * fExt x - (-min 0 (rhs (dist p x))) * fExt x := fun x ↦ by
      have hdecomp : rhs (dist p x) = min 0 (rhs (dist p x)) + max 0 (rhs (dist p x)) := by
        linarith [min_add_max 0 (rhs (dist p x))]
      have hmax : max 0 (rhs (dist p x)) ≤ B := max_le hB_pos.le (hrhs_le_B (dist p x))
      have h1 : rhs (dist p x) ≤ min 0 (rhs (dist p x)) + B := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (hfExt_nonneg x)
      linarith
    have hreal_bound :
        ∫ x, (-min 0 (rhs (dist p x))) * fExt x ∂riemannianVolume I M ≤
          B * ∫ x, fExt x ∂riemannianVolume I M := by
      have hint_sub :
          Integrable (fun x ↦ B * fExt x - (-min 0 (rhs (dist p x))) * fExt x)
            (riemannianVolume I M) :=
        (hint_fExt.const_mul B).sub hint_neg_fExt
      have hle2 := integral_mono hint_rhs_fExt hint_sub hsplit_rhs
      rw [integral_sub (hint_fExt.const_mul B) hint_neg_fExt, integral_const_mul] at hle2
      linarith [hnonneg_int, hgreen, hrhs_mono, hle2]
    have hneg_ofReal :
        ∫⁻ x, ENNReal.ofReal ((-min 0 (rhs (dist p x))) * fExt x) ∂riemannianVolume I M =
          ENNReal.ofReal (∫ x, (-min 0 (rhs (dist p x))) * fExt x ∂riemannianVolume I M) := by
      symm
      refine ofReal_integral_eq_lintegral_ofReal hint_neg_fExt (ae_of_all _ fun x ↦ ?_)
      exact mul_nonneg (neg_nonneg.mpr (min_le_left _ _)) (hfExt_nonneg x)
    have hfExt_ofReal :
        ∫⁻ x, ENNReal.ofReal (fExt x) ∂riemannianVolume I M =
          ENNReal.ofReal (∫ x, fExt x ∂riemannianVolume I M) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hint_fExt (ae_of_all _ hfExt_nonneg)
    have henn_bound :
        ∫⁻ x in Metric.ball p ε,
            ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M ≤
          ENNReal.ofReal B *
            ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
      have hl1 :
          ∫⁻ x in Metric.ball p ε,
              ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M ≤
            ∫⁻ x, ENNReal.ofReal ((-min 0 (rhs (dist p x))) * fExt x) ∂riemannianVolume I M := by
        calc
          ∫⁻ x in Metric.ball p ε,
              ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M
            = ∫⁻ x in Metric.ball p ε,
                ENNReal.ofReal ((-min 0 (rhs (dist p x))) * fExt x) ∂riemannianVolume I M := by
              refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
              have hdist : dist p x < ε := by simpa only [dist_comm] using Metric.mem_ball.mp hx
              have hx_s1 : x ∈ Metric.ball p s₁ := Metric.ball_subset_ball hε_lt_s₁.le hx
              have hrhs_eq : min 0 (rhs (dist p x)) = rhs (dist p x) :=
                min_eq_right (hrhs_np _ dist_nonneg hdist.le)
              rw [hrhs_eq, hfExt_eq_ball x hx_s1]
          _ ≤ ∫⁻ x, ENNReal.ofReal ((-min 0 (rhs (dist p x))) * fExt x) ∂riemannianVolume I M :=
              setLIntegral_le_lintegral _ _
      have hl2 :
          ∫⁻ x, ENNReal.ofReal (fExt x) ∂riemannianVolume I M ≤
            ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
        have hsupp_ball : Function.support (fun x ↦ ENNReal.ofReal (fExt x)) ⊆ Metric.ball p r := by
          intro x hx
          by_contra hnb
          exact hx (by dsimp only [fExt]; rw [ite_eq_right hnb, ENNReal.ofReal_zero])
        rw [← setLIntegral_eq_of_support_subset hsupp_ball]
        exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
          ENNReal.ofReal_le_ofReal (hfExt_le x hx)
      calc
        ∫⁻ x in Metric.ball p ε,
            ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M
          ≤ ∫⁻ x, ENNReal.ofReal ((-min 0 (rhs (dist p x))) * fExt x) ∂riemannianVolume I M := hl1
        _ = ENNReal.ofReal (∫ x, (-min 0 (rhs (dist p x))) * fExt x ∂riemannianVolume I M) :=
            hneg_ofReal
        _ ≤ ENNReal.ofReal (B * ∫ x, fExt x ∂riemannianVolume I M) :=
            ENNReal.ofReal_le_ofReal hreal_bound
        _ = ENNReal.ofReal B * ENNReal.ofReal (∫ x, fExt x ∂riemannianVolume I M) :=
            ENNReal.ofReal_mul hB_pos.le
        _ = ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (fExt x) ∂riemannianVolume I M := by
            rw [hfExt_ofReal]
        _ ≤ ENNReal.ofReal B *
              ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M :=
            mul_le_mul_of_nonneg_left hl2 bot_le
    have hε_le_r : ε ≤ r := by linarith
    have hUε : IsNormalDomain I M p (Metric.ball 0 ε) :=
      hU.ball (Metric.ball_subset_ball hε_le_r) hε0
    have himg_ε : normalMap I M p e '' Metric.ball 0 ε = Metric.ball p ε := by
      rw [normalMap_image_ball, ball_eq_image_riemannianExp hUε hε0]
    have hlow_f :
        ∫⁻ x in Metric.ball p ε,
            ENNReal.ofReal ((-rhs (dist p x)) * (θ * f p)) ∂riemannianVolume I M ≤
          ∫⁻ x in Metric.ball p ε,
            ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M := by
      refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      have hdist_lt : dist p x < ε := by simpa only [dist_comm] using Metric.mem_ball.mp hx
      have hneg_nn : 0 ≤ -rhs (dist p x) :=
        neg_nonneg.mpr (hrhs_np (dist p x) dist_nonneg hdist_lt.le)
      have hfx : θ * f p ≤ f x := hρ₁_imp (by
        rw [dist_comm]
        exact hdist_lt.trans hερ₁)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfx hneg_nn)
    have hmeas_const :
        Measurable (fun x : M ↦ ENNReal.ofReal ((-rhs (dist p x)) * (θ * f p))) :=
      (ENNReal.continuous_ofReal.comp
        (((hrhs_cont.comp (continuous_const.dist continuous_id)).neg).mul
          continuous_const)).measurable
    have hpull :
        ∫⁻ x in Metric.ball p ε,
            ENNReal.ofReal ((-rhs (dist p x)) * (θ * f p)) ∂riemannianVolume I M =
          ∫⁻ y in Metric.ball 0 ε,
            ENNReal.ofReal (normalCoordVolDensity I M p e y) *
              ENNReal.ofReal ((-rhs ‖y‖) * (θ * f p)) := by
      rw [← himg_ε, setLIntegral_riemannianVolume_normalMap hUε e hmeas_const]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
      have hy_ball : e.repr.symm y ∈ Metric.ball (0 : TangentSpace I p) ε := by
        simpa [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
      have hdist_y : dist p (normalMap I M p e y) = ‖y‖ := by
        rw [normalMap_eq_riemannianExp_repr_symm,
          hUε.dist_riemannianExp_eq_of_mem_ball Subset.rfl hy_ball,
          LinearIsometryEquiv.norm_map]
      rw [hdist_y]
    have hdens_low :
        ENNReal.ofReal (θ * (θ * f p)) *
            ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
              ENNReal.ofReal (-rhs ‖y‖) ≤
          ∫⁻ y in Metric.ball 0 ε,
            ENNReal.ofReal (normalCoordVolDensity I M p e y) *
              ENNReal.ofReal ((-rhs ‖y‖) * (θ * f p)) := by
      have hm_rhs :
          Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (-rhs ‖y‖)) :=
        (ENNReal.continuous_ofReal.comp (hrhs_cont.comp continuous_norm).neg).measurable
      calc
        ENNReal.ofReal (θ * (θ * f p)) *
            ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ENNReal.ofReal (-rhs ‖y‖)
          = ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
              ENNReal.ofReal (θ * (θ * f p)) * ENNReal.ofReal (-rhs ‖y‖) := by
              rw [← lintegral_const_mul _ hm_rhs]
        _ ≤ ∫⁻ y in Metric.ball 0 ε,
              ENNReal.ofReal (normalCoordVolDensity I M p e y) *
                ENNReal.ofReal ((-rhs ‖y‖) * (θ * f p)) := by
              refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
              have hy2 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ :=
                Metric.ball_subset_ball hερ₂.le hy
              have hdens_ge : θ ≤ normalCoordVolDensity I M p e y := hρ₂_imp hy2
              have hprod_ge : θ * (θ * f p) ≤ normalCoordVolDensity I M p e y * (θ * f p) :=
                mul_le_mul_of_nonneg_right hdens_ge (mul_pos hθ.1 hfp_pos).le
              have hneg_nn : 0 ≤ -rhs ‖y‖ :=
                neg_nonneg.mpr (hrhs_np ‖y‖ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le)
              rw [← ENNReal.ofReal_mul (mul_pos hθ.1 (mul_pos hθ.1 hfp_pos)).le,
                ← ENNReal.ofReal_mul (normalCoordVolDensity_nonneg p e y)]
              exact ENNReal.ofReal_le_ofReal (by
                nlinarith [mul_le_mul_of_nonneg_right hprod_ge hneg_nn])
    let gRad : ℝ → ℝ := fun t ↦ if t < ε then max 0 (-rhs t) else 0
    have hgRad_nn : ∀ t : ℝ, 0 ≤ gRad t := fun t ↦ by
      dsimp only [gRad]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hgRad_eq : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < ε → gRad ‖y‖ = -rhs ‖y‖ := fun y hy ↦ by
      dsimp only [gRad]
      rw [ite_eq_left hy, max_eq_right (neg_nonneg.mpr (hrhs_np ‖y‖ (norm_nonneg y) hy.le))]
    have hgRad_zero : ∀ y : EuclideanSpace ℝ (Fin n), ε ≤ ‖y‖ → gRad ‖y‖ = 0 := fun y hy ↦ by
      dsimp only [gRad]
      exact ite_eq_right (not_lt.mpr hy)
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hgRad_int_rad : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) • gRad t) (Ioi 0) volume := by
      have hcont_Icc : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1) * max 0 (-rhs t)) (Icc 0 ε) :=
        ((continuous_id.pow (n - 1)).mul (continuous_const.max hrhs_cont.neg)).continuousOn
      have hint_Ioo : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) • gRad t) (Ioo 0 ε) volume := by
        refine (hcont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_
          measurableSet_Ioo
        intro t ht
        dsimp only [gRad, smul_eq_mul]
        rw [ite_eq_left ht.2]
      have hint_Ici : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) • gRad t) (Ici ε) volume := by
        refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
        dsimp only [gRad, smul_eq_mul]
        rw [ite_eq_right (not_lt.mpr ht), mul_zero]
      rw [← Set.Ioo_union_Ici_eq_Ioi hε0]
      exact hint_Ioo.union hint_Ici
    have hgRad_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ gRad ‖y‖) volume := by
      rw [MeasureTheory.integrable_fun_norm_addHaar (μ := volume), finrank_euclideanSpace_fin]
      exact hgRad_int_rad
    have hball_eq_rad :
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ENNReal.ofReal (-rhs ‖y‖) =
          ENNReal.ofReal (unitSphereVolume n * ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-rhs t)) := by
      have h1 :
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ENNReal.ofReal (-rhs ‖y‖) =
            ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (gRad ‖y‖) := by
        have hsupp :
            Function.support (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (gRad ‖y‖)) ⊆
              Metric.ball 0 ε := by
          intro y hy
          by_contra hnb
          rw [mem_ball_zero_iff, not_lt] at hnb
          exact hy (by simp [hgRad_zero y hnb])
        rw [← setLIntegral_eq_of_support_subset hsupp]
        refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
        rw [hgRad_eq y (mem_ball_zero_iff.mp hy)]
      have h2 :
          ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (gRad ‖y‖) =
            ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin n), gRad ‖y‖) :=
        (ofReal_integral_eq_lintegral_ofReal hgRad_int (ae_of_all _ fun y ↦ hgRad_nn ‖y‖)).symm
      have h3 :
          ∫ y : EuclideanSpace ℝ (Fin n), gRad ‖y‖ =
            unitSphereVolume n * ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-rhs t) := by
        rw [MeasureTheory.integral_fun_norm_addHaar volume gRad, finrank_euclideanSpace_fin,
          nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hunit_haar]
        congr 1
        rw [intervalIntegral.integral_of_le hε0.le]
        have hset : Ioi (0 : ℝ) = Ioc 0 ε ∪ Ioi ε := (Ioc_union_Ioi_eq_Ioi hε0.le).symm
        rw [hset, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (hgRad_int_rad.mono_set Ioc_subset_Ioi_self)
          (hgRad_int_rad.mono_set (Ioi_subset_Ioi hε0.le))]
        have hzero_tail : ∫ t in Ioi ε, t ^ (n - 1) • gRad t = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
          simp [gRad, (mem_Ioi.mp ht).le]
        rw [hzero_tail, add_zero]
        have hae : ∀ᵐ t : ℝ ∂volume, t ≠ ε := ae_iff.mpr (by simp)
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hae] with t hne ht
        have ht_lt : t < ε := lt_of_le_of_ne ht.2 hne
        simp only [gRad, ite_eq_left ht_lt, smul_eq_mul]
        rw [max_eq_right (neg_nonneg.mpr (hrhs_np t ht.1.le ht_lt.le))]
      exact h1.trans (h2.trans (congrArg ENNReal.ofReal h3))
    have hcore_low :
        ENNReal.ofReal (θ ^ 3 * unitSphereVolume n * f p) ≤
          ∫⁻ x in Metric.ball p ε,
            ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M := by
      have hmul_le :
          θ ^ 3 * unitSphereVolume n * f p ≤
            θ * (θ * f p) * (unitSphereVolume n * ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-rhs t)) := by
        have h1 := mul_le_mul_of_nonneg_left hcore_int hunit_pos.le
        have h2 : θ ^ 3 * unitSphereVolume n * f p =
            θ * (θ * f p) * (unitSphereVolume n * θ) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (mul_pos hθ.1 (mul_pos hθ.1 hfp_pos)).le
      calc
        ENNReal.ofReal (θ ^ 3 * unitSphereVolume n * f p)
          ≤ ENNReal.ofReal (θ * (θ * f p) *
              (unitSphereVolume n * ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-rhs t))) :=
            ENNReal.ofReal_le_ofReal hmul_le
        _ = ENNReal.ofReal (θ * (θ * f p)) *
              ENNReal.ofReal (unitSphereVolume n * ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-rhs t)) :=
            ENNReal.ofReal_mul (mul_pos hθ.1 (mul_pos hθ.1 hfp_pos)).le
        _ = ENNReal.ofReal (θ * (θ * f p)) *
              ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ENNReal.ofReal (-rhs ‖y‖) := by
            rw [← hball_eq_rad]
        _ ≤ ∫⁻ y in Metric.ball 0 ε,
              ENNReal.ofReal (normalCoordVolDensity I M p e y) *
                ENNReal.ofReal ((-rhs ‖y‖) * (θ * f p)) := hdens_low
        _ = ∫⁻ x in Metric.ball p ε,
              ENNReal.ofReal ((-rhs (dist p x)) * (θ * f p)) ∂riemannianVolume I M := hpull.symm
        _ ≤ ∫⁻ x in Metric.ball p ε,
              ENNReal.ofReal ((-rhs (dist p x)) * f x) ∂riemannianVolume I M := hlow_f
    have hstep_comb := hcore_low.trans henn_bound
    have hV_pos : 0 < modelBallVolume n k r := modelBallVolume_pos hdim hr
    have hB_scale :
        θ ^ 2 * B / unitSphereVolume n ≤ (modelBallVolume n k r)⁻¹ := by
      have h1 : B / unitSphereVolume n ≤
          (θ ^ 2 * (unitSphereVolume n * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1)))⁻¹ := by
        rw [div_eq_mul_inv]
        calc
          B * (unitSphereVolume n)⁻¹
            ≤ (θ ^ 2 * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1))⁻¹ *
                (unitSphereVolume n)⁻¹ :=
              mul_le_mul_of_nonneg_right hB_bd (inv_nonneg.mpr hunit_pos.le)
          _ = (θ ^ 2 *
                (unitSphereVolume n * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1)))⁻¹ := by
              ring_nf
      rw [← hmod_vol] at h1
      calc
        θ ^ 2 * B / unitSphereVolume n = θ ^ 2 * (B / unitSphereVolume n) := by ring
        _ ≤ θ ^ 2 * (θ ^ 2 * modelBallVolume n k r)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg θ)
        _ = (modelBallVolume n k r)⁻¹ := by field_simp [hθ.1.ne', hV_pos.ne']
    have hmul_scale := mul_le_mul_of_nonneg_left hstep_comb
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (θ ^ 2 / unitSphereVolume n))
    calc
      ENNReal.ofReal (θ ^ 5 * f p)
        = ENNReal.ofReal (θ ^ 2 / unitSphereVolume n) *
            ENNReal.ofReal (θ ^ 3 * unitSphereVolume n * f p) := by
          rw [← ENNReal.ofReal_mul (div_pos (pow_pos hθ.1 2) hunit_pos).le]
          congr 1
          field_simp [hunit_pos.ne']
      _ ≤ ENNReal.ofReal (θ ^ 2 / unitSphereVolume n) *
            (ENNReal.ofReal B *
              ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M) := hmul_scale
      _ = ENNReal.ofReal (θ ^ 2 * B / unitSphereVolume n) *
            ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos (pow_pos hθ.1 2) hunit_pos).le]
          congr 2
          ring
      _ ≤ ENNReal.ofReal (modelBallVolume n k r)⁻¹ *
            ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hB_scale) bot_le
  have htend : Tendsto (fun θ : ℝ ↦ ENNReal.ofReal (θ ^ 5 * f p)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (f p))) := by
    have hpoly : Tendsto (fun θ : ℝ ↦ θ ^ 5 * f p) (𝓝[<] (1 : ℝ)) (𝓝 (f p)) := by
      have hc : Continuous (fun θ : ℝ ↦ θ ^ 5 * f p) := (continuous_pow 5).mul continuous_const
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpoly
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
  exact hstep_theta θ hθ

/-- **Schoen–Yau mean value inequality (`ℝ≥0∞` Lebesgue integral form)**: on any normal geodesic
ball `Metric.ball p r` (`0 < r`) whose radial sectional curvatures along unit-speed radial
geodesics are bounded above by `k`, every nonnegative `C²` subharmonic function `f` satisfies
`ENNReal.ofReal (f p) ≤ ENNReal.ofReal (modelBallVolume (finrank ℝ E) k r)⁻¹ * ∫⁻_{B_r(p)} f dV`. -/
theorem subharmonic_le_inv_modelBallVolume_mul_lintegral [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {r k : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k)
    {f : M → ℝ} (hf_c2 : ContMDiffOn I 𝓘(ℝ) 2 f (Metric.ball p r))
    (hf_nonneg : ∀ x ∈ Metric.ball p r, 0 ≤ f x)
    (hf_sub : ∀ x ∈ Metric.ball p r, 0 ≤ laplaceBeltrami I f x) :
    ENNReal.ofReal (f p) ≤
      ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
        ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
  let R₀ : ℝ := modelBallRadius k r
  have hR₀_pos : 0 < R₀ := modelBallRadius_pos hr
  have hR₀_le : R₀ ≤ r := by
    dsimp only [R₀]
    rw [modelBallRadius_def]
    split_ifs with hk
    · exact (min_le_left _ _).trans (max_eq_right hr.le).le
    · exact (max_eq_right hr.le).le
  have hR₀_dom : 0 < k → R₀ ≤ Real.pi / Real.sqrt k := fun hk ↦ by
    dsimp only [R₀]
    rw [modelBallRadius_def, ite_eq_left hk]
    exact min_le_right _ _
  have hvol_eq : modelBallVolume (Module.finrank ℝ E) k R₀ =
      modelBallVolume (Module.finrank ℝ E) k r := by
    rw [modelBallVolume_def, modelBallVolume_def]
    have hrad : modelBallRadius k R₀ = R₀ := by
      rw [modelBallRadius_def]
      split_ifs with hk
      · rw [max_eq_right hR₀_pos.le, min_eq_left (hR₀_dom hk)]
      · rw [max_eq_right hR₀_pos.le]
    rw [hrad]
  have hs_bound : ∀ s ∈ Ioo (0 : ℝ) R₀,
      ENNReal.ofReal (f p) ≤
        ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k s)⁻¹ *
          ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M := by
    intro s hs
    have hsr : s ≤ r := hs.2.le.trans hR₀_le
    have hdom_s : 0 < k → s < Real.pi / Real.sqrt k := fun hk ↦ hs.2.trans_le (hR₀_dom hk)
    have hUs : IsNormalDomain I M p (Metric.ball 0 s) :=
      hU.ball (Metric.ball_subset_ball hsr) hs.1
    have hKs : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) s,
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k :=
      fun u hu t ht ↦ hK u hu t ⟨ht.1, ht.2.trans_le hsr⟩
    have hball_sub : Metric.ball p s ⊆ Metric.ball p r := Metric.ball_subset_ball hsr
    have h_mvi := subharmonic_le_inv_modelBallVolume_mul_lintegral_of_dom hdim hs.1 hdom_s hUs hKs
      (hf_c2.mono hball_sub) (fun x hx ↦ hf_nonneg x (hball_sub hx))
      (fun x hx ↦ hf_sub x (hball_sub hx))
    exact h_mvi.trans (mul_le_mul_of_nonneg_left (lintegral_mono_set hball_sub) bot_le)
  by_cases hIntTop : ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M = ⊤
  · rw [hIntTop, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (modelBallVolume_pos hdim hr))).ne']
    exact le_top
  have hV_pos : 0 < modelBallVolume (Module.finrank ℝ E) k R₀ := modelBallVolume_pos hdim hR₀_pos
  have htend :
      Tendsto (fun s : ℝ ↦ ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k s)⁻¹ *
          ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M)
        (𝓝[<] R₀)
        (𝓝 (ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
          ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M)) := by
    have hcont_inv : ContinuousAt
        (fun s : ℝ ↦ (modelBallVolume (Module.finrank ℝ E) k s)⁻¹) R₀ :=
      (continuous_modelBallVolume (Module.finrank ℝ E) k).continuousAt.inv₀ hV_pos.ne'
    have h_enn : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k s)⁻¹)
        (𝓝[<] R₀) (𝓝 (ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) k r)⁻¹)) := by
      rw [← hvol_eq]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hcont_inv.tendsto.mono_left nhdsWithin_le_nhds))
    exact ENNReal.Tendsto.mul_const h_enn (Or.inr hIntTop)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hR₀_pos] with s hs
  exact hs_bound s hs

/-- **Schoen–Yau mean value inequality (Bochner integral form for integrable functions)**. -/
theorem subharmonic_le_inv_modelBallVolume_mul_integral_of_integrableOn [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {r k : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k)
    {f : M → ℝ} (hf_c2 : ContMDiffOn I 𝓘(ℝ) 2 f (Metric.ball p r))
    (hf_nonneg : ∀ x ∈ Metric.ball p r, 0 ≤ f x)
    (hf_sub : ∀ x ∈ Metric.ball p r, 0 ≤ laplaceBeltrami I f x)
    (hf_int : IntegrableOn f (Metric.ball p r) (riemannianVolume I M)) :
    f p ≤ (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
      ∫ x in Metric.ball p r, f x ∂riemannianVolume I M := by
  have hlin := subharmonic_le_inv_modelBallVolume_mul_lintegral hdim hr hU hK hf_c2 hf_nonneg hf_sub
  have hae : ∀ᵐ x ∂((riemannianVolume I M).restrict (Metric.ball p r)), 0 ≤ f x :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ hf_nonneg)
  have heq_int : ∫⁻ x in Metric.ball p r, ENNReal.ofReal (f x) ∂riemannianVolume I M =
      ENNReal.ofReal (∫ x in Metric.ball p r, f x ∂riemannianVolume I M) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int hae).symm
  have hV_pos : 0 < modelBallVolume (Module.finrank ℝ E) k r := modelBallVolume_pos hdim hr
  rw [heq_int, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_pos.le)] at hlin
  have hint_nn : 0 ≤ (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
      ∫ x in Metric.ball p r, f x ∂riemannianVolume I M :=
    mul_nonneg (inv_nonneg.mpr hV_pos.le) (setIntegral_nonneg Metric.isOpen_ball.measurableSet
      hf_nonneg)
  exact (ENNReal.ofReal_le_ofReal_iff hint_nn).mp hlin

/-- **Schoen–Yau mean value inequality (Bochner integral form on an open normal neighborhood of
the closed ball)**. -/
theorem subharmonic_le_inv_modelBallVolume_mul_integral [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {r R k : ℝ} (hr : 0 < r) (hrR : r < R)
    (hUR : IsNormalDomain I M p (Metric.ball 0 R))
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k)
    {f : M → ℝ} (hf_c2 : ContMDiffOn I 𝓘(ℝ) 2 f (Metric.ball p r))
    (hf_cont : ContinuousOn f (Metric.closedBall p r))
    (hf_nonneg : ∀ x ∈ Metric.ball p r, 0 ≤ f x)
    (hf_sub : ∀ x ∈ Metric.ball p r, 0 ≤ laplaceBeltrami I f x) :
    f p ≤ (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
      ∫ x in Metric.ball p r, f x ∂riemannianVolume I M := by
  have hUr : IsNormalDomain I M p (Metric.ball 0 r) :=
    hUR.ball (Metric.ball_subset_ball hrR.le) hr
  have hsub : Metric.closedBall (0 : TangentSpace I p) r ⊆ expDomain I M p := fun v hv ↦
    hUR.subset_expDomain (by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hv).trans_lt hrR)
  have hcomp : IsCompact (Metric.closedBall p r) := by
    rw [closedBall_eq_image_riemannianExp hUR hr.le hrR]
    exact isCompact_riemannianExp_image_closedBall p hsub
  have hint : IntegrableOn f (Metric.ball p r) (riemannianVolume I M) :=
    (hf_cont.integrableOn_compact hcomp).mono_set Metric.ball_subset_closedBall
  exact subharmonic_le_inv_modelBallVolume_mul_integral_of_integrableOn hdim hr hUr hK hf_c2
    hf_nonneg hf_sub hint

/-- **Schoen–Yau mean value inequality (`r < inj(M, p)`)**: directly matching Schoen–Yau (1994,
Ch. II, §6) on geodesic balls strictly inside the injectivity radius at `p`. -/
theorem subharmonic_le_inv_modelBallVolume_mul_integral_of_lt_injectivityRadius
    [CompleteSpace M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {r k : ℝ} (hr : 0 < r) (hinj : ENNReal.ofReal r < injectivityRadiusAt I M p)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ k)
    {f : M → ℝ} (hf_c2 : ContMDiffOn I 𝓘(ℝ) 2 f (Metric.ball p r))
    (hf_cont : ContinuousOn f (Metric.closedBall p r))
    (hf_nonneg : ∀ x ∈ Metric.ball p r, 0 ≤ f x)
    (hf_sub : ∀ x ∈ Metric.ball p r, 0 ≤ laplaceBeltrami I f x) :
    f p ≤ (modelBallVolume (Module.finrank ℝ E) k r)⁻¹ *
      ∫ x in Metric.ball p r, f x ∂riemannianVolume I M := by
  obtain ⟨b, _, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hinj
  have hrR : r < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hb1
  have hUR := isNormalDomain_ball_of_lt_injectivityRadiusAt (hr.trans hrR) hb2
  exact subharmonic_le_inv_modelBallVolume_mul_integral hdim hr hrR hUR hK hf_c2 hf_cont
    hf_nonneg hf_sub

end SchoenYauMVI

/-! ### 4. Concrete Euclidean non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Euclidean witness for Greene–Wu subharmonicity**: the quadratic function `x ↦ ‖x‖²` on
`EuclideanSpace ℝ (Fin 2)` is `C^∞`, globally geodesically convex, and satisfies
`0 ≤ laplaceBeltrami (𝓡 2) (fun x ↦ ‖x‖ ^ 2) x` everywhere. -/
theorem euclidean2_convex_subharmonic_witness (x : EuclideanSpace ℝ (Fin 2)) :
    IsGeodesicConvexFun (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ∧
      0 ≤ laplaceBeltrami (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hconv : IsGeodesicConvexFun (𝓡 2) f := by
    intro a b hab γ hγ _
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · refine ⟨convex_Icc a a, fun s hs t ht u v _ _ huv ↦ ?_⟩
      simp only [Icc_self, mem_singleton_iff] at hs ht
      subst hs; subst ht
      simp only [Function.comp_apply, smul_eq_mul]
      rw [← add_mul, huv, one_mul, ← add_mul, huv, one_mul]
    rw [isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc hab_lt)
      isPreconnected_Icc] at hγ
    obtain ⟨p, v₀, hpv⟩ := hγ
    have hconv_f : ConvexOn ℝ univ f := by
      refine ⟨convex_univ, fun y₁ _ y₂ _ u v hu hv huv ↦ ?_⟩
      have hsq1 : ‖y₁‖ ^ 2 = inner ℝ y₁ y₁ := (real_inner_self_eq_norm_sq y₁).symm
      have hsq2 : ‖y₂‖ ^ 2 = inner ℝ y₂ y₂ := (real_inner_self_eq_norm_sq y₂).symm
      have hsq3 : ‖u • y₁ + v • y₂‖ ^ 2 =
          u ^ 2 * inner ℝ y₁ y₁ + 2 * u * v * inner ℝ y₁ y₂ + v ^ 2 * inner ℝ y₂ y₂ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm y₂ y₁]
        ring
      have hsq4 : ‖y₁ - y₂‖ ^ 2 = inner ℝ y₁ y₁ - 2 * inner ℝ y₁ y₂ + inner ℝ y₂ y₂ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right]
        rw [real_inner_comm y₂ y₁]
        ring
      have hdiff : u * ‖y₁‖ ^ 2 + v * ‖y₂‖ ^ 2 - ‖u • y₁ + v • y₂‖ ^ 2 =
          u * v * ‖y₁ - y₂‖ ^ 2 := by
        have hu1 : u = 1 - v := by linarith
        rw [hsq1, hsq2, hsq3, hsq4, hu1]
        ring
      have hnn : 0 ≤ u * v * ‖y₁ - y₂‖ ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
      dsimp only [f, smul_eq_mul]
      linarith
    refine ⟨convex_Icc a b, fun s hs t ht u v hu hv huv ↦ ?_⟩
    have hcomb_mem : u * s + v * t ∈ Icc a b := convex_Icc a b hs ht hu hv huv
    dsimp only [Function.comp_apply, smul_eq_mul]
    rw [hpv hcomb_mem, hpv hs, hpv ht]
    have hpt : p + (u * s + v * t) • v₀ = u • (p + s • v₀) + v • (p + t • v₀) := by
      have : (1 : ℝ) • p = (u + v) • p := by rw [huv]
      calc
        p + (u * s + v * t) • v₀ = (u + v) • p + (u * s + v * t) • v₀ := by rw [← this, one_smul]
        _ = u • (p + s • v₀) + v • (p + t • v₀) := by module
    dsimp only
    rw [hpt]
    exact hconv_f.2 (mem_univ _) (mem_univ _) hu hv huv
  have hf_inf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f := (contDiff_norm_sq ℝ).contMDiff
  have hlap : 0 ≤ laplaceBeltrami (𝓡 2) f x :=
    laplaceBeltrami_nonneg_of_isGeodesicConvexFun hconv (hf_inf.contMDiffAt.of_le (by simp))
  exact ⟨hconv, hf_inf, hlap⟩

/-- **Euclidean witness for the Schoen–Yau mean value inequality**: the positive constant function
`f ≡ 1` on `EuclideanSpace ℝ (Fin 2)` satisfies all hypotheses of
`subharmonic_le_inv_modelBallVolume_mul_integral` on `Metric.ball 0 1` (`k = 0`) and achieves
equality `1 ≤ (modelBallVolume 2 0 1)⁻¹ * ∫ x in Metric.ball 0 1, 1 ∂riemannianVolume (𝓡 2) _`. -/
theorem euclidean2_subharmonic_meanValue_witness :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    ContMDiffOn (𝓡 2) 𝓘(ℝ) 2 f (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball 0 1, 0 ≤ f x) ∧
      (∀ x ∈ Metric.ball 0 1, 0 ≤ laplaceBeltrami (𝓡 2) f x) ∧
      f 0 ≤ (modelBallVolume 2 0 1)⁻¹ *
        ∫ x in Metric.ball 0 1, f x ∂riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := by
  intro _ f
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hUR : IsNormalDomain (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 (Metric.ball 0 2) :=
    isNormalDomain_ball_model_space 0 two_pos
  have hK : ∀ u : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 →
      ∀ t ∈ Ioo (0 : ℝ) 1,
        ∀ w : TangentSpace (𝓡 2) (riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 (t • u)),
          LinearIndependent ℝ ![w, curveVelocity (𝓡 2)
            (fun τ : ℝ ↦ riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 (τ • u)) t] →
          (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection (𝓡 2))
            (riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 (t • u)) w
            (curveVelocity (𝓡 2)
              (fun τ : ℝ ↦ riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 (τ • u)) t) ≤ 0 := by
    intro u _ t _ w hli
    have hconst :=
      CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero
        (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
        (isMetricCompatible_leviCivitaConnection (𝓡 2))
        (fun y ↦ curvatureTensor_leviCivitaConnection_model_space
          (F := EuclideanSpace ℝ (Fin 2)) y)
    exact le_of_eq ((hconst.hasSectionalCurvatureAt _).sectionalCurvature_eq w _ hli)
  have hf_c2 : ContMDiffOn (𝓡 2) 𝓘(ℝ) 2 f (Metric.ball 0 1) := contMDiffOn_const
  have hf_cont : ContinuousOn f (Metric.closedBall 0 1) := continuousOn_const
  have hf_nn : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ f x := fun _ _ ↦ zero_le_one
  have hf_sub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 ≤ laplaceBeltrami (𝓡 2) f x := by
    intro x _
    exact laplaceBeltrami_nonneg_of_isGeodesicConvexFun
      (fun a b _ _ _ _ ↦ convexOn_const (1 : ℝ) (convex_Icc a b))
      (contMDiffAt_const (c := (1 : ℝ)))
  have hmvi := subharmonic_le_inv_modelBallVolume_mul_integral hdim zero_lt_one one_lt_two hUR hK
    hf_c2 hf_cont hf_nn hf_sub
  rw [finrank_euclideanSpace_fin] at hmvi
  exact ⟨hf_c2, hf_nn, hf_sub, hmvi⟩

end Witnesses

end RiemannianGeometry

