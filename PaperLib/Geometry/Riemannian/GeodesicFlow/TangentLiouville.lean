/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.Riemannian.GeodesicFlow.UnitTangent
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.Santalo
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Topology.FiberBundle.Countable

/-!
# Tangent-Bundle Symplectic Form and Liouville Measure

Sphere surface-measure volume identification, the canonical symplectic two-form on the tangent
bundle `TM` of a smooth finite-dimensional Riemannian manifold `(M, g)` pulled back via the metric
Legendre map, identification of the geodesic spray with the Hamiltonian vector field of kinetic
energy, the canonical tangent Liouville measure and its fibered Tonelli disintegration, and
Liouville's theorem for the complete geodesic flow on `TM`, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Riemannian.kineticRiemannianLagrangian`: kinetic energy Lagrangian
  `z ↦ ‖z.2‖ ^ 2 / 2` on `TangentBundle I M`.
* `PaperLib.Geometry.Riemannian.tangentSymplecticForm`: canonical symplectic two-form on
  `TangentBundle I M` pulled back via the metric Legendre map.
* `PaperLib.Geometry.Riemannian.tangentLiouvilleMeasure`: canonical symplectic Liouville measure on
  `TangentBundle I M`.

## Main results

* `PaperLib.Geometry.Riemannian.unitSphereSurfaceMeasure_toReal`,
  `PaperLib.Geometry.Riemannian.unitSphereSurfaceMeasure_eq_ofReal_unitSphereVolume`:
  identification of `unitSphereSurfaceMeasure` with `unitSphereVolume`.
* `PaperLib.Geometry.Riemannian.isSymplectic_tangentSymplecticForm`,
  `PaperLib.Geometry.Riemannian.geodesicSpray_eq_hamiltonianVectorField`: nondegeneracy of the
  tangent symplectic form and identification of `geodesicSpray` with the kinetic-energy Hamiltonian
  vector field.
* `PaperLib.Geometry.Riemannian.secondCountableTopology_tangentBundle`,
  `PaperLib.Geometry.Riemannian.continuous_mk_orthonormalFrame`,
  `PaperLib.Geometry.Riemannian.measurable_of_local_trivialization`: bundle topology, local
  orthonormal framing, and local measurability helpers for `TM`.
* `PaperLib.Geometry.Riemannian.lintegral_tangentLiouvilleMeasure`,
  `PaperLib.Geometry.Riemannian.measurePreserving_completeGeodesicFlow`: fibered Tonelli
  disintegration of `tangentLiouvilleMeasure` and Liouville's theorem for `completeGeodesicFlow`.

## References

* Gabriel P. Paternain (1999), *Geodesic Flows*, Birkhäuser, doi:10.1007/978-1-4612-1600-1.
* Vladimir I. Arnold (1989), *Mathematical Methods of Classical Mechanics*, Springer,
  doi:10.1007/978-1-4757-2063-1.
* Dusa McDuff and Dietmar Salamon (2017), *Introduction to Symplectic Topology*, Oxford University
  Press, doi:10.1093/oso/9780198794899.001.0001.
* Werner Ballmann, Misha Brin, and Patrick Eberlein (1985), *Structure of Manifolds of Nonpositive
  Curvature. I*, Annals of Mathematics, doi:10.2307/1971373.
* Yakov B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*, Russian
  Mathematical Surveys, doi:10.1070/rm1977v032n04abeh001639.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.Integral.GeodesicXRayTransform TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

namespace PaperLib.Geometry.Riemannian

/-! ### Section 1: Sphere surface measure identity -/

section SphereMeasure

/-- The real-valued total mass of `unitSphereSurfaceMeasure n` equals `unitSphereVolume n`. -/
theorem unitSphereSurfaceMeasure_toReal (n : ℕ) :
    (unitSphereSurfaceMeasure n).toReal = unitSphereVolume n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have h0 : Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 0))) = 0 :=
      (Measure.toSphere_eq_zero_iff (μ := (volume : Measure (EuclideanSpace ℝ (Fin 0))))).mpr
        inferInstance
    rw [unitSphereSurfaceMeasure_def, h0]
    change (0 : ℝ) = ((0 : ℕ) : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal
    simp
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn)
    have hmb :=
      (modelBallVolume_def n 0 1).symm.trans (modelBallVolume_zero_curvature hn zero_le_one)
    rw [modelBallRadius_of_nonpos le_rfl zero_le_one] at hmb
    simp only [modelSine_zero_left, integral_pow, Nat.sub_add_cancel hn, zero_pow hn.ne',
      sub_zero, one_pow,
      show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn,
      mul_one_div] at hmb
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [unitSphereSurfaceMeasure_def, Measure.toSphere_apply_univ, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, finrank_euclideanSpace_fin, ← hmb, mul_div_cancel₀ _ hn0]

/-- The surface measure `unitSphereSurfaceMeasure n` equals
`ENNReal.ofReal (unitSphereVolume n)`. -/
theorem unitSphereSurfaceMeasure_eq_ofReal_unitSphereVolume (n : ℕ) :
    unitSphereSurfaceMeasure n = ENNReal.ofReal (unitSphereVolume n) := by
  rw [← unitSphereSurfaceMeasure_toReal,
    ENNReal.ofReal_toReal (unitSphereSurfaceMeasure_lt_top n).ne]

end SphereMeasure

/-! ### Section 2: Canonical symplectic 2-form and Liouville measure on `TM` -/

section TangentSymplectic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian kinetic energy Lagrangian `z ↦ ‖z.2‖ ^ 2 / 2` on `TangentBundle I M`. -/
def kineticRiemannianLagrangian : TangentBundle I M → ℝ :=
  mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0

omit [FiniteDimensional ℝ E] in
/-- Definitional formula for `kineticRiemannianLagrangian`. -/
theorem kineticRiemannianLagrangian_def :
    kineticRiemannianLagrangian I M =
      mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0 := by
  rw [kineticRiemannianLagrangian]

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem kineticRiemannianLagrangian_apply (z : TangentBundle I M) :
    kineticRiemannianLagrangian I M z = 2⁻¹ * ‖z.2‖ ^ 2 := by
  simp [kineticRiemannianLagrangian, mechanicalLagrangian_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

omit [FiniteDimensional ℝ E] in
/-- `kineticRiemannianLagrangian` is smooth. -/
theorem contMDiff_kineticRiemannianLagrangian :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (kineticRiemannianLagrangian I M) :=
  contMDiff_mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff
    contMDiff_const

private theorem isHyperregularLagrangian_kineticRiemannianLagrangian :
    IsHyperregularLagrangian (kineticRiemannianLagrangian I M) := by
  refine isHyperregularLagrangian_mechanicalLagrangian
    (fun x v w ↦ (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).apply_comm x v w) ?_ 0
  intro x v hv
  simpa [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, real_inner_self_eq_norm_sq]
    using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)

/-- The canonical symplectic two-form on the tangent bundle `TangentBundle I M`, pulled back from
the canonical symplectic form of `CotangentBundle I M` via the metric Legendre map. -/
def tangentSymplecticForm : SmoothTwoForm I.tangent (TangentBundle I M) :=
  cartanTwoForm (kineticRiemannianLagrangian I M) (contMDiff_kineticRiemannianLagrangian I M)

omit [FiniteDimensional ℝ E] in
/-- Definitional formula for `tangentSymplecticForm`. -/
theorem tangentSymplecticForm_def :
    tangentSymplecticForm I M =
      cartanTwoForm (kineticRiemannianLagrangian I M)
        (contMDiff_kineticRiemannianLagrangian I M) := by
  rw [tangentSymplecticForm]

omit [FiniteDimensional ℝ E] in
/-- `tangentSymplecticForm` is the pullback of the cotangent symplectic form by the metric
Legendre map. -/
theorem tangentSymplecticForm_eq_mpullback :
    SmoothForm.mpullback (legendreMap (kineticRiemannianLagrangian I M))
        (contMDiff_legendreMap (contMDiff_kineticRiemannianLagrangian I M) le_rfl)
        (CotangentBundle.symplecticForm I M) =
      tangentSymplecticForm I M :=
  mpullback_legendreMap_symplecticForm (contMDiff_kineticRiemannianLagrangian I M)

variable {I M}

/-- On a boundaryless smooth Riemannian manifold, `tangentSymplecticForm I M` is symplectic. -/
theorem isSymplectic_tangentSymplecticForm [I.Boundaryless] :
    (tangentSymplecticForm I M).IsSymplectic :=
  (isHyperregularLagrangian_kineticRiemannianLagrangian I M
    ).isRegularLagrangian.isSymplectic_cartanTwoForm
    (contMDiff_kineticRiemannianLagrangian I M)

omit [FiniteDimensional ℝ E] in
private theorem lagrangianEnergy_kineticRiemannianLagrangian (z : TangentBundle I M) :
    lagrangianEnergy (kineticRiemannianLagrangian I M) z = ‖z.2‖ ^ 2 / 2 := by
  simp only [kineticRiemannianLagrangian, lagrangianEnergy_mechanicalLagrangian,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, real_inner_self_eq_norm_sq,
    Pi.zero_apply, add_zero]
  ring

omit [FiniteDimensional ℝ E] in
private theorem legendreMap_kineticRiemannianLagrangian_inChart
    (z₀ : TangentBundle I M) {z : TangentBundle I M}
    (hz : z.proj ∈ (extChartAt I z₀.proj).source) :
    extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (kineticRiemannianLagrangian I M) z₀)
        (legendreMap (kineticRiemannianLagrangian I M) z) =
      linearLegendreMap
        (kineticLagrangian
          ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).chartMetric z₀.proj))
        (extChartAt I z₀.proj z.proj,
          (trivializationAt E (TangentSpace I) z₀.proj z).2) := by
  set g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  set L := kineticRiemannianLagrangian I M
  set p₀ := legendreMap L z₀
  have hp₀ : p₀.proj = z₀.proj := proj_legendreMap L z₀
  have hz_base : z.proj ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I z₀.proj] using hz
  have hsymm : ((g.chartMetric z₀.proj (extChartAt I z₀.proj z.proj)).toBilinForm).IsSymm :=
    ⟨(g.isSymm_chartMetric ((extChartAt I z₀.proj).map_source hz)).eq⟩
  have hFLz : legendreMap L z = TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (g z.proj z.2) :=
    legendreMap_mechanicalLagrangian (fun x v w ↦ g.apply_comm x v w) 0 z
  rw [hFLz, CotangentBundle.extChartAt_apply, hp₀, linearLegendreMap_kineticLagrangian hsymm]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun w ↦ ?_)
  change ((g z.proj z.2) ∘L (trivializationAt E (TangentSpace I) z₀.proj).symmL ℝ z.proj) w =
    g.chartMetric z₀.proj (extChartAt I z₀.proj z.proj)
      (trivializationAt E (TangentSpace I) z₀.proj z).2 w
  rw [ContinuousLinearMap.comp_apply, g.chartMetric_extChartAt_apply hz]
  have htriv :
      (trivializationAt E (TangentSpace I) z₀.proj).symmL ℝ z.proj w =
        (trivializationAt E (TangentSpace I) z₀.proj).symm z.proj w :=
    (trivializationAt E (TangentSpace I) z₀.proj).symmL_apply (R := ℝ) hz_base w
  have htriv2 :
      (trivializationAt E (TangentSpace I) z₀.proj).symm z.proj
          (trivializationAt E (TangentSpace I) z₀.proj z).2 = z.2 := by
    conv_rhs => rw [← TotalSpace.eta z]
    rw [← (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hz_base, ← (trivializationAt E (TangentSpace I) z₀.proj).symmL_apply
      (R := ℝ) hz_base,
      (trivializationAt E (TangentSpace I) z₀.proj).symmL_continuousLinearMapAt hz_base]
  rw [htriv, htriv2]

/-- **The geodesic spray is the Hamiltonian vector field of kinetic energy.** On a boundaryless
Hausdorff smooth Riemannian manifold, `geodesicSpray I M` equals the Hamiltonian vector field of
`z ↦ ‖z.2‖ ^ 2 / 2` with respect to `tangentSymplecticForm I M`. -/
theorem geodesicSpray_eq_hamiltonianVectorField [I.Boundaryless] [T2Space M] :
    geodesicSpray I M =
      (tangentSymplecticForm I M).hamiltonianVectorField (fun z ↦ ‖z.2‖ ^ 2 / 2) := by
  funext z₀
  set g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  set L := kineticRiemannianLagrangian I M
  have hL : ContMDiff I.tangent 𝓘(ℝ) ∞ L := contMDiff_kineticRiemannianLagrangian I M
  have hhyp : IsHyperregularLagrangian L :=
    isHyperregularLagrangian_kineticRiemannianLagrangian I M
  have hE : (fun z : TangentBundle I M ↦ ‖z.2‖ ^ 2 / 2) = lagrangianEnergy L :=
    funext fun z ↦ (lagrangianEnergy_kineticRiemannianLagrangian z).symm
  rw [hE]
  have hinv := (hhyp.isRegularLagrangian.isLocalDiffeomorph_legendreMap hL).isInvertible_mfderiv
    (by simp) z₀
  apply hinv.injective
  rw [tangentSymplecticForm_def, hhyp.mfderiv_legendreMap_hamiltonianVectorField hL z₀]
  set p₀ := legendreMap L z₀
  set G := g.chartMetric z₀.proj
  set ζ : ℝ → TangentBundle I M := fun s ↦ completeGeodesicFlow I M s z₀
  have hζ0 : ζ 0 = z₀ := completeGeodesicFlow_zero z₀
  have hdom : geodesicInterval I M z₀.proj z₀.2 ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hζ_curve :
      IsMIntegralCurveOn ζ (geodesicSpray I M) (geodesicInterval I M z₀.proj z₀.2) := by
    have hint : maximalIntegralCurveInterval (geodesicSpray I M) z₀ =
        geodesicInterval I M z₀.proj z₀.2 := by
      rw [show z₀ = TotalSpace.mk' E z₀.proj z₀.2 from (TotalSpace.eta z₀).symm,
        maximalIntegralCurveInterval_geodesicSpray]
    intro t ht
    have hmi := isMIntegralCurveOn_maximalIntegralCurve
      (contMDiff_one_geodesicSpray (I := I) (M := M)) t (hint.symm ▸ ht)
    rw [show ζ = maximalIntegralCurve (geodesicSpray I M) z₀ from
      funext fun s ↦ completeGeodesicFlow_def I M s z₀]
    exact hmi.mono (by rw [hint])
  have hζ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent ζ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (geodesicSpray I M z₀)) := by
    have h0 := (hζ_curve 0 zero_mem_geodesicInterval).hasMFDerivAt hdom
    rwa [hζ0] at h0
  have hFL_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L ∘ ζ) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀
          (geodesicSpray I M z₀))) := by
    have hmd := (contMDiff_legendreMap (m := ∞) hL le_rfl z₀).mdifferentiableAt (by simp)
    rw [← hζ0] at hmd
    have hc := hmd.hasMFDerivAt.comp 0 hζ_deriv
    rw [hζ0] at hc
    exact hc.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      change (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀)
        (((1 : ℝ →L[ℝ] ℝ) r) • geodesicSpray I M z₀) =
        ((1 : ℝ →L[ℝ] ℝ) r) •
          (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀) (geodesicSpray I M z₀)
      rw [ContinuousLinearMap.map_smul])
  let q : ℝ → E := fun s ↦ extChartAt I z₀.proj (ζ s).proj
  let v : ℝ → E := fun s ↦ (trivializationAt E (TangentSpace I) z₀.proj (ζ s)).2
  have hζ_deriv' : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent ζ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (geodesicSpray I M (ζ 0))) := by
    rwa [hζ0]
  have hζ_unpacked := (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff
    (F := E) (V := TangentSpace I) (IB := I) (z := ζ) (t := 0)).1 hζ_deriv'
  have hv0 : v 0 = z₀.2 := by
    change (trivializationAt E (TangentSpace I) z₀.proj (ζ 0)).2 = z₀.2
    rw [hζ0]
    conv_lhs => rw [← TotalSpace.eta z₀]
    rw [← (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt_apply_of_mem
      (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' z₀.proj)]
    exact continuousLinearMapAt_trivializationAt_self z₀.proj z₀.2
  have hq0 : q 0 = extChartAt I z₀.proj z₀.proj := by
    simp [q, ζ]
  have hq : HasDerivAt q (v 0) 0 := by
    have h1 := hζ_unpacked.2.1
    rw [hζ0, geodesicSpray_apply] at h1
    simpa only [q, hv0] using h1
  have hv : HasDerivAt v (-christoffelSecondKind G (q 0) (v 0) (v 0)) 0 := by
    have h2 := hζ_unpacked.2.2
    have hlc :=
      ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
        I M
    have hΓ := hlc.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ E)
      (mem_extChartAt_source z₀.proj) (by rw [I.range_eq_univ, interior_univ]; trivial) z₀.2 z₀.2
    rw [hζ0, geodesicSpray_apply, hΓ] at h2
    simpa only [v, hq0, hv0] using h2
  have hG_symm : ∀ᶠ y in 𝓝 (q 0), (G y).toBilinForm.IsSymm := by
    have htgt : (extChartAt I z₀.proj).target ∈ 𝓝 (q 0) := by
      rw [hq0]
      exact extChartAt_target_mem_nhds' (mem_extChartAt_target z₀.proj)
    filter_upwards [htgt] with y hy
    exact ⟨(g.isSymm_chartMetric hy).eq⟩
  have hG_nd : (G (q 0)).toBilinForm.Nondegenerate := by
    rw [hq0]
    exact g.nondegenerate_chartMetric (mem_extChartAt_target z₀.proj)
  have hG_diff : DifferentiableAt ℝ G (q 0) := by
    rw [hq0]
    exact (g.contDiffAt_chartMetric (mem_extChartAt_source z₀.proj)
      (by rw [I.range_eq_univ, interior_univ]; trivial)).differentiableAt (by simp)
  have hlin := (TauCeti.hasDerivAt_linearLegendreMap_kineticLagrangian_iff
    hG_symm hG_nd hG_diff hv).2 ⟨hq, rfl⟩
  have hchart_eq :
      (fun s ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ (legendreMap L (ζ s))) =ᶠ[𝓝 0]
        fun s ↦ linearLegendreMap (kineticLagrangian G) (q s, v s) := by
    have hcont : ContinuousAt (fun s ↦ (ζ s).proj) 0 :=
      (continuous_proj E (TangentSpace I)).continuousAt.comp hζ_unpacked.1
    have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), (ζ s).proj ∈ (extChartAt I z₀.proj).source :=
      hcont.preimage_mem_nhds (by
        rw [hζ0]
        exact extChartAt_source_mem_nhds' (mem_extChartAt_source z₀.proj))
    filter_upwards [hsrc] with s hs
    exact legendreMap_kineticRiemannianLagrangian_inChart z₀ hs
  have hFL_chart : HasDerivAt
      (fun s ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ (legendreMap L (ζ s)))
      (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀
        (geodesicSpray I M z₀)) 0 := by
    have hfl0 : (legendreMap L ∘ ζ) 0 = p₀ := by simp [p₀, hζ0]
    have hcurve := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve hFL_deriv
    rwa [hfl0] at hcurve
  have hvec_eq := (hFL_chart.congr_of_eventuallyEq hchart_eq.symm).unique hlin
  have hp₀ : p₀.proj = z₀.proj := proj_legendreMap L z₀
  have hH_loc : (hhyp.hamiltonian ∘ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm) =ᶠ[
      𝓝 (q 0, G (q 0) (v 0))]
      legendreHamiltonian (kineticLagrangian G) (fun z ↦ (G z.1).inverse z.2) := by
    have hq_tgt : (extChartAt I z₀.proj).target ∈ 𝓝 (q 0) := by
      rw [hq0]
      exact extChartAt_target_mem_nhds' (mem_extChartAt_target z₀.proj)
    have hmem : ((extChartAt I z₀.proj).target ×ˢ (Set.univ : Set (E →L[ℝ] ℝ))) ∈
        𝓝 (q 0, G (q 0) (v 0)) :=
      prod_mem_nhds hq_tgt univ_mem
    filter_upwards [hmem] with w hw
    rcases w with ⟨q', p'⟩
    rcases hw with ⟨hq', -⟩
    have hq'' : q' ∈ (extChartAt I p₀.proj).target := hp₀.symm ▸ hq'
    simp only [Function.comp_apply, CotangentBundle.extChartAt_symm_apply p₀ p' hq'',
      legendreHamiltonian_kineticLagrangian]
    set x := (extChartAt I z₀.proj).symm q'
    have hx_src : x ∈ (extChartAt I z₀.proj).source := (extChartAt I z₀.proj).map_target hq'
    have hx_base : x ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I z₀.proj]
        using hx_src
    set A : TangentSpace I x →L[ℝ] E :=
      (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt ℝ x
    set B : E →L[ℝ] TangentSpace I x :=
      (trivializationAt E (TangentSpace I) z₀.proj).symmL ℝ x
    have hAB : ∀ u : E, A (B u) = u :=
      fun u ↦ (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt_symmL hx_base u
    have hBA : ∀ w : TangentSpace I x, B (A w) = w :=
      fun w ↦ (trivializationAt E (TangentSpace I) z₀.proj).symmL_continuousLinearMapAt hx_base w
    let p_cur : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (p' ∘L A)
    have hham := IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian
      (fun x u w ↦ g.apply_comm x u w) (V := (0 : M → ℝ)) hhyp p_cur
    have hG_inv : (g x).inverse (p' ∘L A) = B ((G q').inverse p') := by
      have hnd_x : (g x).IsInvertible :=
        ContinuousLinearMap.isInvertible_of_separatingLeft (E := TangentSpace I x)
          (g.nondegenerate x).1
      have hnd_q' : (G q').IsInvertible :=
        ContinuousLinearMap.isInvertible_of_separatingLeft (E := E)
          (g.nondegenerate_chartMetric hq').1
      apply hnd_x.injective
      rw [hnd_x.self_apply_inverse]
      ext w
      have hGq' : G q' ((G q').inverse p') (A w) = p' (A w) := by
        rw [hnd_q'.self_apply_inverse]
      change p' (A w) = g x (B ((G q').inverse p')) w
      rw [← hGq']
      simp only [G, ContMDiffNondegenerateMetric.chartMetric_apply g hq']
      rw [← (trivializationAt E (TangentSpace I) z₀.proj).symmL_apply (R := ℝ) hx_base,
        ← (trivializationAt E (TangentSpace I) z₀.proj).symmL_apply (R := ℝ) hx_base (A w)]
      change g x (B ((g.chartMetric z₀.proj q').inverse p')) (B (A w)) =
        g x (B ((g.chartMetric z₀.proj q').inverse p')) w
      rw [hBA w]
    have hpeq : TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ((extChartAt I p₀.proj).symm q')
        (p' ∘L (trivializationAt E (TangentSpace I) p₀.proj).continuousLinearMapAt ℝ
          ((extChartAt I p₀.proj).symm q')) = p_cur := by
      have haux : ∀ (u : M), u = z₀.proj →
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
            ((extChartAt I u).symm q')
            (p' ∘L (trivializationAt E (TangentSpace I) u).continuousLinearMapAt ℝ
              ((extChartAt I u).symm q')) = p_cur := by
        rintro u rfl; rfl
      exact haux p₀.proj hp₀
    refine (congrArg hhyp.hamiltonian hpeq).trans (hham.trans ?_)
    simp only [p_cur, Pi.zero_apply, add_zero]
    rw [hG_inv, ContinuousLinearMap.comp_apply, hAB, div_eq_mul_inv, mul_comm]
  have hlin_pt : linearLegendreMap (kineticLagrangian G) (q 0, v 0) = (q 0, G (q 0) (v 0)) :=
    linearLegendreMap_kineticLagrangian hG_symm.self_of_nhds (v 0)
  have hp₀_chart : extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ p₀ = (q 0, G (q 0) (v 0)) := by
    have h := legendreMap_kineticRiemannianLagrangian_inChart z₀ (mem_extChartAt_source z₀.proj)
    have hq' : q 0 = extChartAt I z₀.proj z₀.proj := hq0
    have hv' : v 0 = (trivializationAt E (TangentSpace I) z₀.proj z₀).2 := by
      simp [v, ζ]
    rw [← hq', ← hv'] at h
    exact h.trans hlin_pt
  have hω_nd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  apply (hω_nd.isInvertible_flat p₀).injective
  ext w
  have hham_eq : SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) p₀
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField hhyp.hamiltonian p₀) w =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) hhyp.hamiltonian p₀ w :=
    (SmoothTwoForm.isHamiltonianVectorField_iff.mp
      (hω_nd.isHamiltonianVectorField_hamiltonianVectorField hhyp.hamiltonian)) p₀ w
  let w' : E × (E →L[ℝ] ℝ) := w
  have hsymp_lin : strongDualCotangentSymplecticForm
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (legendreHamiltonian (kineticLagrangian G) fun z ↦ (G z.1).inverse z.2)
        (q 0, G (q 0) (v 0))) w' =
      fderiv ℝ (legendreHamiltonian (kineticLagrangian G) fun z ↦ (G z.1).inverse z.2)
        (q 0, G (q 0) (v 0)) w' :=
    strongDualCotangentSymplecticForm.apply_hamiltonianVectorField _ _ w'
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, hham_eq,
    CotangentBundle.eval₂_symplecticForm, hvec_eq, hlin_pt]
  change strongDualCotangentSymplecticForm _ w' = _
  rw [hsymp_lin, ← hH_loc.fderiv_eq]
  have hmdH : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) hhyp.hamiltonian p₀ :=
    (hhyp.contMDiff_hamiltonian hL _).mdifferentiableAt (by simp)
  have hm := hmdH.mvfderiv
  rw [(I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).range_eq_univ, fderivWithin_univ, hp₀_chart] at hm
  have hm' : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) hhyp.hamiltonian p₀ w =
      fderiv ℝ (hhyp.hamiltonian ∘ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm)
        (q 0, G (q 0) (v 0)) w' := by
    have hfun : writtenInExtChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) p₀ hhyp.hamiltonian =
        hhyp.hamiltonian ∘ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm := by
      ext z; simp [writtenInExtChartAt]
    rw [hfun] at hm
    exact DFunLike.congr_fun hm w
  exact hm'.symm

end TangentSymplectic

/-! ### Section 2c: Canonical Liouville measure on `TM` and geodesic flow invariance -/

section TangentLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (TangentBundle I M)]
  [BorelSpace (TangentBundle I M)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The tangent bundle of a second-countable finite-dimensional smooth manifold is
second-countable. -/
theorem secondCountableTopology_tangentBundle :
    SecondCountableTopology (TangentBundle I M) := by
  have : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).toHomeomorph.secondCountableTopology
  exact TauCeti.FiberBundle.secondCountableTopology_totalSpace

attribute [local instance] secondCountableTopology_tangentBundle

/-- The canonical symplectic Liouville measure on `TangentBundle I M`. -/
def tangentLiouvilleMeasure : Measure (TangentBundle I M) :=
  let _ : Fact (Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E) :=
    ⟨by rw [Module.finrank_prod, two_mul]⟩
  (tangentSymplecticForm I M).liouvilleMeasure (Module.finrank ℝ E)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Definitional formula for `tangentLiouvilleMeasure`. -/
theorem tangentLiouvilleMeasure_def :
    tangentLiouvilleMeasure I M =
      (let _ : Fact (Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E) :=
        ⟨by rw [Module.finrank_prod, two_mul]⟩
       (tangentSymplecticForm I M).liouvilleMeasure (Module.finrank ℝ E)) := by
  rw [tangentLiouvilleMeasure]

omit [MeasurableSpace M] [BorelSpace M] in
/-- `tangentLiouvilleMeasure` coincides with `(tangentSymplecticForm I M).liouvilleMeasure n`. -/
theorem tangentLiouvilleMeasure_eq_liouvilleMeasure :
    let _ : Fact (Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E) :=
      ⟨by rw [Module.finrank_prod, two_mul]⟩
    tangentLiouvilleMeasure I M =
      (tangentSymplecticForm I M).liouvilleMeasure (Module.finrank ℝ E) := by
  rw [tangentLiouvilleMeasure]

variable {I M}

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem extChartAt_tangent_apply (α : M) {z : TangentBundle I M}
    (_hz : z.proj ∈ (extChartAt I α).source) :
    extChartAt I.tangent (zeroSection E (TangentSpace I) α) z =
      (extChartAt I α z.proj, (trivializationAt E (TangentSpace I) α z).2) := by
  set z₀ := zeroSection E (TangentSpace I) α
  apply Prod.ext
  · rfl
  · change (chartAt (ModelProd H E) z₀ z).2 = (trivializationAt E (TangentSpace I) α z).2
    rw [TangentBundle.coe_chartAt_snd, TangentBundle.trivializationAt_apply_tangentCoordChange]
    rfl

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem extChartAt_tangent_symm_apply (α : M) {q : E} (v : E)
    (hq : q ∈ (extChartAt I α).target) :
    (extChartAt I.tangent (zeroSection E (TangentSpace I) α)).symm (q, v) =
      TotalSpace.mk' E ((extChartAt I α).symm q)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm q) v) := by
  set z₀ := zeroSection E (TangentSpace I) α
  set x := (extChartAt I α).symm q
  have hx : x ∈ (extChartAt I α).source := (extChartAt I α).map_target hq
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I α] using hx
  set z : TangentBundle I M := TotalSpace.mk' E x
    ((trivializationAt E (TangentSpace I) α).symmL ℝ x v)
  have hz_src : z ∈ (extChartAt I.tangent z₀).source := by
    rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
    change x ∈ (chartAt H α).source
    simpa only [extChartAt_source] using hx
  rw [← (extChartAt I.tangent z₀).left_inv hz_src, extChartAt_tangent_apply α hx]
  congr 1
  refine Prod.ext ((extChartAt I α).right_inv hq).symm ?_
  have htriv : (trivializationAt E (TangentSpace I) α z).2 =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x z.2 :=
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply_of_mem (R := ℝ)
      hx_base z.2).symm
  rw [htriv]
  exact ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL hx_base v).symm

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mem_extChartAt_tangent_target_iff [I.Boundaryless] (α : M) (q v : E) :
    (q, v) ∈ (extChartAt I.tangent (zeroSection E (TangentSpace I) α)).target ↔
      q ∈ (extChartAt I α).target := by
  rw [extChartAt_target, I.tangent.range_eq_univ, inter_univ, extChartAt_target, I.range_eq_univ,
    inter_univ]
  change (I.symm q, v) ∈ (chartAt (ModelProd H E) (zeroSection E (TangentSpace I) α)).target ↔
    I.symm q ∈ (chartAt H α).target
  rw [TangentBundle.mem_chart_target_iff]
  rfl

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem abs_inChartAt_cotangent_volumeForm
    (p₀ : CotangentBundle I M) {w : E × (E →L[ℝ] ℝ)}
    (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).target) :
    let b := finBasis ℝ E
    let b' : Basis (Fin (Module.finrank ℝ E)) ℝ (E →L[ℝ] ℝ) :=
      b.dualBasis.map (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ))
    |RoughForm.inChartAt ((CotangentBundle.symplecticForm I M).volumeForm (Module.finrank ℝ E)).1
        p₀ w ((b.prod b').reindex (finSumFinEquiv.trans (finCongr (two_mul _).symm)))| = 1 := by
  set n := Module.finrank ℝ E
  set b := finBasis ℝ E
  set b' : Basis (Fin n) ℝ (E →L[ℝ] ℝ) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ))
  set bp := b.prod b'
  set e₁ := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  set swapD : Fin n ⊕ Fin n ≃ Fin n × Fin 2 :=
    (Equiv.sumComm (Fin n) (Fin n)).trans (SymplecticForm.darbouxIndexEquiv n).symm
  set d : Basis (Fin n × Fin 2) ℝ (E × (E →L[ℝ] ℝ)) := bp.reindex swapD
  set e₂ := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  have hd_fst_fst (i j : Fin n) :
      RoughForm.inChartAt (CotangentBundle.symplecticForm I M).1 p₀ w
        ![d (i, 0), d (j, 0)] = 0 := by
    rw [CotangentBundle.inChartAt_symplecticForm_apply p₀ hw]
    simp [d, bp, swapD, SymplecticForm.darbouxIndexEquiv_apply_zero,
      strongDualCotangentSymplecticForm_apply]
  have hd_fst_snd (i j : Fin n) :
      RoughForm.inChartAt (CotangentBundle.symplecticForm I M).1 p₀ w ![d (i, 0), d (j, 1)] =
        if i = j then 1 else 0 := by
    rw [CotangentBundle.inChartAt_symplecticForm_apply p₀ hw]
    simp only [d, bp, swapD, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      SymplecticForm.darbouxIndexEquiv_apply_zero, SymplecticForm.darbouxIndexEquiv_apply_one,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr, Sum.swap_inl,
      Basis.prod_apply, Sum.elim_inr, Sum.elim_inl, strongDualCotangentSymplecticForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, zero_apply, sub_zero,
      b', Basis.map_apply, LinearMap.coe_toContinuousLinearMap', Basis.dualBasis_apply_self]
  have hinChart_vol :
      RoughForm.inChartAt ((CotangentBundle.symplecticForm I M).volumeForm n).1 p₀ w =
        ((n.factorial : ℝ)⁻¹) •
          (RoughForm.inChartAt (CotangentBundle.symplecticForm I M).1 p₀ w).wedgePow n := by
    let L : (E × (E →L[ℝ] ℝ)) →L[ℝ]
        TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm w) :=
      mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm
        (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w
    let ω₀ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm w) [⋀^Fin 2]→L[ℝ] ℝ :=
      (CotangentBundle.symplecticForm I M).1 ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm w)
    have hcomp : RoughForm.inChartAt (CotangentBundle.symplecticForm I M).1 p₀ w =
        ω₀.compContinuousLinearMap L := by
      ext u
      exact RoughForm.inChartAt_apply _ p₀ w u
    rw [hcomp, ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]
    ext u
    rw [RoughForm.inChartAt_apply, SmoothTwoForm.volumeForm_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  have hval_d :
      RoughForm.inChartAt ((CotangentBundle.symplecticForm I M).volumeForm n).1 p₀ w
          (d.reindex e₂) = 1 := by
    have hval := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv
      (RoughForm.inChartAt (CotangentBundle.symplecticForm I M).1 p₀ w) (m := n) d
      hd_fst_fst hd_fst_snd
    have hd' : ⇑d ∘ e₂.symm = fun r ↦ d (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)) := by
      funext r
      simp only [e₂, Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    rw [hinChart_vol, ContinuousAlternatingMap.smul_apply, Basis.coe_reindex, hd', hval,
      smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  set σ : Equiv.Perm (Fin (2 * n)) := e₁.symm.trans (swapD.trans e₂)
  have hrel : ⇑(bp.reindex e₁) = ⇑(d.reindex e₂) ∘ σ := by
    funext k
    simp [d, σ, Basis.coe_reindex, Function.comp_apply]
  have hsign := (RoughForm.inChartAt ((CotangentBundle.symplecticForm I M).volumeForm n).1 p₀ w
    ).toAlternatingMap.map_perm (d.reindex e₂) σ
  change |((RoughForm.inChartAt ((CotangentBundle.symplecticForm I M).volumeForm n).1 p₀ w
    ).toAlternatingMap (bp.reindex e₁))| = 1
  rw [hrel, hsign, Units.smul_def, zsmul_eq_mul, abs_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap, hval_d, abs_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
private theorem abs_inChartAt_tangent_volumeForm [I.Boundaryless] (α : M) {q : E} (v : E)
    (hq : q ∈ (extChartAt I α).target) :
    let b := finBasis ℝ E
    let e₁ := finSumFinEquiv.trans (finCongr (two_mul (Module.finrank ℝ E)).symm)
    |RoughForm.inChartAt ((tangentSymplecticForm I M).volumeForm (Module.finrank ℝ E)).1
        (zeroSection E (TangentSpace I) α) (q, v) ((b.prod b).reindex e₁)| =
      chartVolumeDensity (I := I) α ((extChartAt I α).symm q) ^ 2 := by
  dsimp only
  set n := Module.finrank ℝ E
  set b := finBasis ℝ E
  set e₁ := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  set z₀ := zeroSection E (TangentSpace I) α
  set L := kineticRiemannianLagrangian I M
  set p₀ := legendreMap L z₀
  set g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  set G := g.chartMetric α
  set x := (extChartAt I α).symm q
  have hx : x ∈ (extChartAt I α).source := (extChartAt I α).map_target hq
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I α] using hx
  set z := (extChartAt I.tangent z₀).symm (q, v)
  have hz_tgt : (q, v) ∈ (extChartAt I.tangent z₀).target :=
    (mem_extChartAt_tangent_target_iff α q v).2 hq
  have hz_src : z ∈ (extChartAt I.tangent z₀).source :=
    (extChartAt I.tangent z₀).map_target hz_tgt
  have hchart_z : extChartAt I.tangent z₀ z = (q, v) :=
    (extChartAt I.tangent z₀).right_inv hz_tgt
  have hp₀_proj : p₀.proj = α := proj_legendreMap L z₀
  have hfz_src : legendreMap L z ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).source := by
    have hz_proj : z.proj = x := by
      rw [show z = _ from extChartAt_tangent_symm_apply α v hq]
    rw [extChartAt_source]
    have hx' : z.proj ∈ (chartAt H p₀.proj).source := by
      rw [hz_proj, hp₀_proj]; simpa only [extChartAt_source] using hx
    simpa [FiberBundle.chartedSpace_chartAt, hom_trivializationAt_apply, proj_legendreMap] using hx'
  have hmd_FL : MDifferentiableAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z :=
    ((contMDiff_legendreMap (m := ∞) (contMDiff_kineticRiemannianLagrangian I M) le_rfl z
      ).mdifferentiableAt (by simp))
  have hvol_pull :
      mpullback I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L)
          ((CotangentBundle.symplecticForm I M).volumeForm n).1 =
        ((tangentSymplecticForm I M).volumeForm n).1 := by
    apply SmoothTwoForm.mpullback_volumeForm
    have h := congrArg Subtype.val (tangentSymplecticForm_eq_mpullback I M)
    rwa [SmoothForm.coe_mpullback] at h
  set b' : Basis (Fin n) ℝ (E →L[ℝ] ℝ) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ))
  let C_lin : (E × E) ≃ₗ[ℝ] E × (E →L[ℝ] ℝ) :=
    (LinearEquiv.refl ℝ E).prodCongr (b.equiv b' (Equiv.refl (Fin n)))
  let C : (E × E) ≃L[ℝ] E × (E →L[ℝ] ℝ) := C_lin.toContinuousLinearEquiv
  have hmap_basis : ((b.prod b).reindex e₁).map C.toLinearEquiv = (b.prod b').reindex e₁ := by
    apply DFunLike.coe_injective
    funext k
    simp only [Basis.map_apply, Basis.reindex_apply, ContinuousLinearEquiv.coe_toLinearEquiv, C,
      C_lin]
    rcases e₁.symm k with i | i
    · simp [Basis.prod_apply]
    · simp [Basis.prod_apply, Basis.equiv_apply]
      rfl
  rw [← hvol_pull, ← hchart_z,
    RoughForm.inChartAt_mpullback_apply_basis_eq_det_mul _ ((b.prod b).reindex e₁) C hz_src
      hfz_src hmd_FL,
    hmap_basis, abs_mul,
    abs_inChartAt_cotangent_volumeForm p₀ ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).map_source
      hfz_src),
    mul_one, hchart_z, I.tangent.range_eq_univ, fderivWithin_univ]
  set Ψ : E × E → E × (E →L[ℝ] ℝ) := fun u ↦ (u.1, G u.1 u.2)
  have hloc : (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ ∘ legendreMap L ∘
      (extChartAt I.tangent z₀).symm) =ᶠ[𝓝 (q, v)] Ψ := by
    have htgt : ((extChartAt I α).target ×ˢ (univ : Set E)) ∈ 𝓝 (q, v) :=
      prod_mem_nhds (extChartAt_target_mem_nhds' hq) univ_mem
    filter_upwards [htgt] with u hu
    rcases u with ⟨q', v'⟩
    have hq' : q' ∈ (extChartAt I α).target := hu.1
    set z' := (extChartAt I.tangent z₀).symm (q', v')
    have hz'_eq := extChartAt_tangent_symm_apply α v' hq'
    have hz'_proj : z'.proj = (extChartAt I α).symm q' := congrArg TotalSpace.proj hz'_eq
    have hz'_src : z'.proj ∈ (extChartAt I z₀.proj).source := by
      rw [hz'_proj]; exact (extChartAt I α).map_target hq'
    have hchart := legendreMap_kineticRiemannianLagrangian_inChart z₀ hz'_src
    have hsymm' : ((G q').toBilinForm).IsSymm := ⟨(g.isSymm_chartMetric hq').eq⟩
    have hq'_eq : extChartAt I z₀.proj z'.proj = q' := by
      rw [hz'_proj]; exact (extChartAt I α).right_inv hq'
    have hv'_eq : (trivializationAt E (TangentSpace I) z₀.proj z').2 = v' := by
      have h1 := extChartAt_tangent_apply α (z := z')
        (by rw [hz'_proj]; exact (extChartAt I α).map_target hq')
      have h2 : extChartAt I.tangent z₀ z' = (q', v') :=
        (extChartAt I.tangent z₀).right_inv ((mem_extChartAt_tangent_target_iff α q' v').2 hq')
      exact (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)
    change extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ (legendreMap L z') = (q', G q' v')
    rw [hchart, hq'_eq, hv'_eq]
    exact linearLegendreMap_kineticLagrangian hsymm' v'
  rw [hloc.fderiv_eq]
  have hG_diff : DifferentiableAt ℝ G q := by
    simpa only [x, (extChartAt I α).right_inv hq] using
      (g.contDiffAt_chartMetric hx (by rw [I.range_eq_univ, interior_univ]; trivial)
        ).differentiableAt (by simp)
  have hΨ_deriv : HasFDerivAt Ψ
      ((ContinuousLinearMap.fst ℝ E E).prod
        ((G q).comp (ContinuousLinearMap.snd ℝ E E) +
          ((fderiv ℝ G q).comp (ContinuousLinearMap.fst ℝ E E)).flip v)) (q, v) :=
    hasFDerivAt_fst.prodMk
      ((hG_diff.hasFDerivAt.comp (q, v) hasFDerivAt_fst).clm_apply hasFDerivAt_snd)
  rw [hΨ_deriv.fderiv, ContinuousLinearMap.det]
  set T : (E × E) →ₗ[ℝ] E × E :=
    ((C.symm : E × (E →L[ℝ] ℝ) →L[ℝ] E × E) ∘L
      ((ContinuousLinearMap.fst ℝ E E).prod
        ((G q).comp (ContinuousLinearMap.snd ℝ E E) +
          ((fderiv ℝ G q).comp (ContinuousLinearMap.fst ℝ E E)).flip v))).toLinearMap
  let Bmat : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b b' (((fderiv ℝ G q).flip v).toLinearMap)
  have hsymm_b (η : E →L[ℝ] ℝ) (i : Fin n) :
      b.repr ((b.equiv b' (Equiv.refl (Fin n))).symm η) i = b'.repr η i := by
    generalize hu : (b.equiv b' (Equiv.refl (Fin n))).symm η = u
    have hη : η = (b.equiv b' (Equiv.refl (Fin n))) u := by
      rw [← hu, LinearEquiv.apply_symm_apply]
    rw [hη]
    conv_rhs => rw [← b.sum_repr u, map_sum]
    simp only [map_smul, Basis.equiv_apply, map_sum, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    change b.repr u i = ∑ x : Fin n, if x = i then b.repr u x else 0
    simp
  have hmat : LinearMap.toMatrix (b.prod b) (b.prod b) T =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Bmat
        (Riemannian.Tensor.chartGramMatrix (I := I) α x) := by
    ext r s
    rcases r with i | i <;> rcases s with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, LinearMap.toMatrix_apply,
        Basis.prod_apply, Sum.elim_inl, Basis.prod_repr_inl]
      change b.repr (b j) i = if i = j then 1 else 0
      rw [Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix_apply,
        Basis.prod_apply, Sum.elim_inr, Basis.prod_repr_inl]
      change b.repr 0 i = 0
      simp
    · simp only [Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply, Basis.prod_apply,
        Sum.elim_inl, Basis.prod_repr_inr]
      have hT : (T (b j, 0)).2 =
          (b.equiv b' (Equiv.refl (Fin n))).symm (((fderiv ℝ G q) (b j)) v) := by
        change (b.equiv b' (Equiv.refl (Fin n))).symm (G q 0 + (fderiv ℝ G q) (b j) v) = _
        rw [map_zero, zero_add]
      change b.repr (T (b j, 0)).2 i = Bmat i j
      rw [hT, hsymm_b]
      simp only [Bmat, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.flip_apply]
    · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, Basis.prod_apply,
        Sum.elim_inr, Basis.prod_repr_inr]
      have hT : (T (0, b j)).2 = (b.equiv b' (Equiv.refl (Fin n))).symm (G q (b j)) := by
        change (b.equiv b' (Equiv.refl (Fin n))).symm (G q (b j) + (fderiv ℝ G q) 0 v) = _
        rw [show (fderiv ℝ G q) 0 = 0 from (fderiv ℝ G q).toLinearMap.map_zero,
          show (0 : E →L[ℝ] E →L[ℝ] ℝ) v = 0 from rfl, add_zero]
      change b.repr (T (0, b j)).2 i = Riemannian.Tensor.chartGramMatrix (I := I) α x i j
      rw [hT, hsymm_b, show b'.repr (G q (b j)) i = G q (b j) (b i) by simp [b', Basis.map_repr]]
      have hGx : G q (b j) (b i) = g x
          ((trivializationAt E (TangentSpace I) α).symmL ℝ x (b j))
          ((trivializationAt E (TangentSpace I) α).symmL ℝ x (b i)) := by
        simpa only [G, x, (extChartAt I α).right_inv hq,
          ← (trivializationAt E (TangentSpace I) α).symmL_apply (R := ℝ) hx_base] using
          g.chartMetric_extChartAt_apply hx (b j) (b i)
      rw [hGx, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, real_inner_comm]
      simp only [Riemannian.Tensor.chartGramMatrix_apply,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, b]
  change |LinearMap.det T| = _
  rw [← LinearMap.det_toMatrix (b.prod b), hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul, ← chartVolumeDensity_sq (I := I) α x, abs_sq]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem lintegral_fiber_symmL_eq_volume (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (h : TangentSpace I x → ℝ≥0∞) :
    let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
    let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    ENNReal.ofReal (chartVolumeDensity (I := I) α x) *
        ∫⁻ v : E, h ((trivializationAt E (TangentSpace I) α).symmL ℝ x v)
          ∂(Module.finBasis ℝ E).addHaar =
      ∫⁻ w : TangentSpace I x, h w ∂(volume : Measure (TangentSpace I x)) := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  set b := Module.finBasis ℝ E
  let L : E ≃L[ℝ] TangentSpace I x :=
    { toLinearEquiv := (trivializationAt E (TangentSpace I) α).linearEquivAt ℝ x hx |>.symm
      continuous_toFun := ((trivializationAt E (TangentSpace I) α).symmL ℝ x).continuous.congr
        fun v ↦ (trivializationAt E (TangentSpace I) α).symmL_apply hx v
      continuous_invFun := ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x
        ).continuous.congr fun w ↦
          (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply_of_mem (R := ℝ) hx w }
  have hL_apply : ∀ v : E, L v = (trivializationAt E (TangentSpace I) α).symmL ℝ x v :=
    fun v ↦ ((trivializationAt E (TangentSpace I) α).symmL_apply hx v).symm
  set b' := b.map L.toLinearEquiv
  set o := stdOrthonormalBasis ℝ (TangentSpace I x) |>.reindex
    (finCongr (TauCeti.finrank_tangentSpace (I := I) x))
  set d := o.toBasis.det b'
  have hgram : Riemannian.Tensor.chartGramMatrix (I := I) α x = Matrix.gram ℝ b' := by
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, Matrix.gram_apply, b',
      Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, hL_apply, b]
  have hρ : chartVolumeDensity (I := I) α x = |d| := by
    rw [chartVolumeDensity_def, hgram, Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul,
      Matrix.det_conjTranspose]
    simp only [RCLike.star_def, conj_trivial, d, Module.Basis.det_apply]
    rw [← sq, Real.sqrt_sq_eq_abs]
    congr 2
  have hd_ne : d ≠ 0 := (o.toBasis.isUnit_det b').ne_zero
  have hmap : Measure.map L b.addHaar =
      ENNReal.ofReal |d|⁻¹ • (volume : Measure (TangentSpace I x)) := by
    rw [Module.Basis.map_addHaar, o.toBasis.addHaar_eq_smul_of_basis b', o.addHaar_eq_volume,
      abs_inv]
  have hL_emb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  simp_rw [← hL_apply]
  rw [← hL_emb.lintegral_map, hmap, lintegral_smul_measure, smul_eq_mul, hρ, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg d), mul_inv_cancel₀ (abs_ne_zero.mpr hd_ne),
    ENNReal.ofReal_one, one_mul]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
/-- The local Gram–Schmidt orthonormal framing on the base set of `trivializationAt α` yields a
continuous map into `TangentBundle I M`. -/
theorem continuous_mk_orthonormalFrame (α : M) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    Continuous fun p : (trivializationAt E (TangentSpace I) α).baseSet ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      (⟨p.1.1, ((trivializationAt E (TangentSpace I) α).orthonormalFrame
        (Module.finBasis ℝ E)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) p.1) p.2⟩ :
        TangentBundle I M) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set c := Module.finBasis ℝ E
  set bV := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  set e := trivializationAt E (TangentSpace I) α
  have hsum : (fun p : e.baseSet × V ↦
      (⟨p.1.1, (e.orthonormalFrame c bV p.1) p.2⟩ : TangentBundle I M)) =
      fun p : e.baseSet × V ↦
        (⟨p.1.1, e.symm p.1.1
          (∑ i, ⟪bV i, p.2⟫_ℝ • (e ⟨p.1.1, e.orthonormalBasis c p.1 i⟩).2)⟩ :
          TangentBundle I M) := by
    funext ⟨y, v⟩
    have h1 := e.orthonormalFrame_apply c bV y v
    have h2 : ∑ i, ⟪bV i, v⟫_ℝ • (e ⟨y.1, e.orthonormalBasis c y i⟩).2 =
        (e ⟨y.1, (e.orthonormalFrame c bV y) v⟩).2 := by
      simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) y.2, h1, map_sum, map_smul]
    rw [h2, e.symm_apply_apply_mk y.2]
  rw [hsum]
  have hcoord : Continuous fun p : e.baseSet × V ↦
      ∑ i, ⟪bV i, p.2⟫_ℝ • (e ⟨p.1.1, e.orthonormalBasis c p.1 i⟩).2 :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const.inner continuous_snd).smul
        ((continuous_snd.comp (e.continuousOn.comp_continuous (e.continuous_orthonormalBasis c i)
          fun y ↦ e.mem_source.2 y.2)).comp continuous_fst)
  exact e.continuousOn_symm.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk hcoord) fun p ↦ ⟨p.1.2, mem_univ _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace (TangentBundle I M)]
  [BorelSpace (TangentBundle I M)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A map out of a second-countable manifold `M` is measurable whenever its restriction to the
base set of every local tangent-bundle trivialization is measurable. -/
theorem measurable_of_local_trivialization {β : Type*} [MeasurableSpace β] {g : M → β}
    (hloc : ∀ α : M, Measurable
      (fun q : (trivializationAt E (TangentSpace I) α).baseSet ↦ g q.1)) :
    Measurable g := by
  obtain ⟨t, ht_cnt, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun α : M ↦ (trivializationAt E (TangentSpace I) α).baseSet)
    fun α ↦ (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α)
  have _ : Countable t := ht_cnt.to_subtype
  let U : t → Set M := fun α ↦ (trivializationAt E (TangentSpace I) α.1).baseSet
  have hU_meas : ∀ α : t, MeasurableSet (U α) :=
    fun α ↦ (trivializationAt E (TangentSpace I) α.1).open_baseSet.measurableSet
  have hU_univ : ⋃ α : t, U α = univ := by rwa [biUnion_eq_iUnion] at hcover
  have hfun : Set.liftCover U (fun α q ↦ g q.1) (fun _ _ _ _ _ ↦ rfl) hU_univ = g := by
    funext p
    exact Set.liftCover_of_mem
      (mem_univ p |> hU_univ.symm.subset |> mem_iUnion.mp |>.choose_spec)
  rw [← hfun]
  exact measurable_liftCover U hU_meas (fun α q ↦ g q.1) (fun α ↦ hloc α.1)
    (fun _ _ _ _ _ ↦ rfl) hU_univ

private theorem measurable_fiberLIntegral_tangent
    {F : TangentBundle I M → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : M ↦
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ v : TangentSpace I p, F ⟨p, v⟩ ∂(volume : Measure (TangentSpace I p))) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  refine measurable_of_local_trivialization (I := I) fun α ↦ ?_
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set bV := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  set e := trivializationAt E (TangentSpace I) α
  have hm_int : Measurable fun y : e.baseSet ↦
      ∫⁻ w : V, F ⟨y.1, (e.orthonormalFrame (Module.finBasis ℝ E) bV y) w⟩
        ∂(volume : Measure V) :=
    (hF.comp (continuous_mk_orthonormalFrame α).measurable).lintegral_prod_right'
  have hfun : (fun y : e.baseSet ↦
      ∫⁻ w : V, F ⟨y.1, (e.orthonormalFrame (Module.finBasis ℝ E) bV y) w⟩
        ∂(volume : Measure V)) =
      fun y : e.baseSet ↦
        (let _ : MeasurableSpace (TangentSpace I y.1) := borel (TangentSpace I y.1)
         have _ : BorelSpace (TangentSpace I y.1) := ⟨rfl⟩
         ∫⁻ v : TangentSpace I y.1, F ⟨y.1, v⟩ ∂(volume : Measure (TangentSpace I y.1))) := by
    funext y
    let _ : MeasurableSpace (TangentSpace I y.1) := borel (TangentSpace I y.1)
    have _ : BorelSpace (TangentSpace I y.1) := ⟨rfl⟩
    set Φ := e.orthonormalFrame (Module.finBasis ℝ E) bV y
    exact Φ.measurePreserving.lintegral_comp_emb Φ.toHomeomorph.measurableEmbedding
      (fun v : TangentSpace I y.1 ↦ F ⟨y.1, v⟩)
  rw [← hfun]
  exact hm_int

/-- **Fibered Tonelli disintegration of the tangent Liouville measure.** For every measurable
`F : TangentBundle I M → ℝ≥0∞`, integrating `F` against `tangentLiouvilleMeasure I M` equals
integrating fiberwise against Lebesgue `volume` on `TangentSpace I p` and then against
`riemannianVolume I M` on `M`. -/
theorem lintegral_tangentLiouvilleMeasure [I.Boundaryless]
    {F : TangentBundle I M → ℝ≥0∞} (hF : Measurable F) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫⁻ z, F z ∂tangentLiouvilleMeasure I M =
      ∫⁻ p : M,
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∫⁻ v : TangentSpace I p, F ⟨p, v⟩ ∂(volume : Measure (TangentSpace I p)))
        ∂TauCeti.riemannianVolume I M := by
  let _ : Fact (Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E) :=
    ⟨by rw [Module.finrank_prod, two_mul]⟩
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have _ : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).toHomeomorph.secondCountableTopology
  -- Define RHS as a genuine Measure on `TangentBundle I M` via `Measure.ofMeasurable`
  let fib (G : TangentBundle I M → ℝ≥0∞) (p : M) : ℝ≥0∞ :=
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    ∫⁻ v : TangentSpace I p, G ⟨p, v⟩ ∂(volume : Measure (TangentSpace I p))
  let m : ∀ s : Set (TangentBundle I M), MeasurableSet s → ℝ≥0∞ :=
    fun s _ ↦ ∫⁻ p : M, fib (s.indicator 1) p ∂TauCeti.riemannianVolume I M
  have hm0 : m ∅ MeasurableSet.empty = 0 := by
    simp [m, fib]
  have hmU : ∀ ⦃f : ℕ → Set (TangentBundle I M)⦄ (h : ∀ i, MeasurableSet (f i)),
      Pairwise (Disjoint on f) → m (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, m (f i) (h i) := by
    intro f hf hdisj
    have hfib_sum : ∀ p : M, fib ((⋃ i, f i).indicator 1) p =
        ∑' i, fib ((f i).indicator 1) p := by
      intro p
      let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
      have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
      have hmk_meas : Measurable (fun v : TangentSpace I p ↦ (⟨p, v⟩ : TangentBundle I M)) :=
        (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p).measurable
      dsimp only [fib]
      have hind : (fun v : TangentSpace I p ↦
            (⋃ i, f i).indicator (1 : TangentBundle I M → ℝ≥0∞) ⟨p, v⟩) =
          fun v ↦ ∑' i, (f i).indicator (1 : TangentBundle I M → ℝ≥0∞) ⟨p, v⟩ := by
        funext v
        by_cases h : ∃ i, (⟨p, v⟩ : TangentBundle I M) ∈ f i
        · rcases h with ⟨i, hi⟩
          rw [indicator_of_mem (mem_iUnion.mpr ⟨i, hi⟩), Pi.one_apply,
            tsum_eq_single i fun j hji ↦
              indicator_of_notMem (Set.disjoint_left.mp (hdisj hji.symm) hi) _,
            indicator_of_mem hi, Pi.one_apply]
        · rw [indicator_of_notMem (by simpa [mem_iUnion] using h)]
          simp [indicator_of_notMem (fun hi ↦ h ⟨_, hi⟩)]
      rw [hind]
      exact lintegral_tsum (f := fun i v ↦ (f i).indicator (1 : TangentBundle I M → ℝ≥0∞) ⟨p, v⟩)
        fun i ↦ ((measurable_const.indicator (hf i)).comp hmk_meas).aemeasurable
    dsimp only [m]
    simp_rw [hfib_sum]
    exact lintegral_tsum fun i ↦
      (measurable_fiberLIntegral_tangent (measurable_const.indicator (hf i))).aemeasurable
  let ν : Measure (TangentBundle I M) := Measure.ofMeasurable m hm0 hmU
  -- Show `tangentLiouvilleMeasure I M = ν` by checking on countable chart cover of `TM`
  have hμ_eq : tangentLiouvilleMeasure I M = ν := by
    obtain ⟨t, ht_cnt, hcover⟩ := LindelofSpace.elim_nhds_subcover
      (fun α : M ↦ (chartAt H α).source) fun α ↦ chart_source_mem_nhds H α
    have hcover_TM : ⋃ α ∈ t, (extChartAt I.tangent (zeroSection E (TangentSpace I) α)).source =
        (univ : Set (TangentBundle I M)) := by
      ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨α, hαt, hzα⟩ := mem_iUnion₂.mp (hcover ▸ mem_univ z.proj)
      refine ⟨α, hαt, ?_⟩
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
      exact hzα
    refine Measure.ext_of_biUnion_eq_univ ht_cnt hcover_TM fun α _ ↦ ?_
    ext s hs
    set z₀ := zeroSection E (TangentSpace I) α
    set U := (extChartAt I.tangent z₀).source
    have hU : MeasurableSet U := (isOpen_extChartAt_source z₀).measurableSet
    have hsU : MeasurableSet (s ∩ U) := hs.inter hU
    have hsub : s ∩ U ⊆ U := inter_subset_right
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      tangentLiouvilleMeasure_def, SmoothTwoForm.liouvilleMeasure_apply_of_subset hsU hsub,
      Measure.ofMeasurable_apply _ hsU]
    let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
    let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
    let _ : MeasurableSpace (E × E) := TauCeti.extChartAtMeasurableSpaceE (E := E × E)
    let _ : BorelSpace (E × E) := TauCeti.extChartAtBorelSpaceE (E := E × E)
    set n := Module.finrank ℝ E
    set b := finBasis ℝ E
    set b₀ := finBasisOfFinrankEq ℝ (E × E)
      (show Module.finrank ℝ (E × E) = 2 * n by rw [Module.finrank_prod, two_mul])
    set e₁ := finSumFinEquiv.trans (finCongr (two_mul n).symm)
    set bp := (b.prod b).reindex e₁
    set φ : RoughForm I.tangent (TangentBundle I M) ℝ (2 * n) :=
      ((tangentSymplecticForm I M).volumeForm n).1
    have hA_meas : @MeasurableSet (E × E) (TauCeti.extChartAtMeasurableSpaceE (E := E × E))
        ((extChartAt I.tangent z₀) '' (s ∩ U)) := hsU.image_extChartAt z₀ hsub
    have hchart_det (y : E × E) : φ.inChartAt z₀ y b₀ = bp.det b₀ * φ.inChartAt z₀ y bp := by
      have h := congr($((φ.inChartAt z₀ y).toAlternatingMap.eq_smul_basis_det bp) b₀)
      rw [smul_apply, smul_eq_mul] at h
      exact h.trans (mul_comm _ _)
    have hdet_cancel : ENNReal.ofReal |(bp.det b₀)⁻¹| * ENNReal.ofReal |bp.det b₀| = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
        inv_mul_cancel₀ (bp.isUnit_det b₀).ne_zero, abs_one, ENNReal.ofReal_one]
    rw [bp.addHaar_eq_smul_of_basis b₀, Measure.restrict_smul, lintegral_smul_measure]
    have hint_det :
        ∫⁻ y in (extChartAt I.tangent z₀) '' (s ∩ U),
            ENNReal.ofReal |φ.inChartAt z₀ y b₀| ∂bp.addHaar =
          ENNReal.ofReal |bp.det b₀| *
            ∫⁻ y in (extChartAt I.tangent z₀) '' (s ∩ U),
              ENNReal.ofReal |φ.inChartAt z₀ y bp| ∂bp.addHaar := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hA_meas fun y _ ↦ ?_
      rw [hchart_det y, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hint_det, smul_eq_mul, ← mul_assoc, hdet_cancel, one_mul]
    -- Now `bp.addHaar = b.addHaar.prod b.addHaar`!
    have hprod_ms : (TauCeti.extChartAtMeasurableSpaceE (E := E × E)) =
        @Prod.instMeasurableSpace E E (TauCeti.extChartAtMeasurableSpaceE (E := E))
          (TauCeti.extChartAtMeasurableSpaceE (E := E)) := by
      let _ : MeasurableSpace (E × E) :=
        @Prod.instMeasurableSpace E E (TauCeti.extChartAtMeasurableSpaceE (E := E))
          (TauCeti.extChartAtMeasurableSpaceE (E := E))
      have hB : BorelSpace (E × E) := Prod.borelSpace
      exact hB.measurable_eq.symm
    have hlintegral_prod_bp : ∀ (G : E × E → ℝ≥0∞),
        @Measurable (E × E) ℝ≥0∞ (TauCeti.extChartAtMeasurableSpaceE (E := E × E)) _ G →
        @lintegral (E × E) (TauCeti.extChartAtMeasurableSpaceE (E := E × E)) bp.addHaar G =
          ∫⁻ q : E, ∫⁻ v : E, G (q, v) ∂b.addHaar ∂b.addHaar := by
      have haux : ∀ (mEE : MeasurableSpace (E × E)) (hB : @BorelSpace (E × E) _ mEE),
          mEE = @Prod.instMeasurableSpace E E _ _ →
          ∀ (G : E × E → ℝ≥0∞), @Measurable (E × E) ℝ≥0∞ mEE _ G →
          let _ := mEE; let _ := hB
          ∫⁻ y : E × E, G y ∂bp.addHaar =
            ∫⁻ q : E, ∫⁻ v : E, G (q, v) ∂b.addHaar ∂b.addHaar := by
        rintro mEE hB rfl G hG
        let _ : MeasurableSpace (E × E) := @Prod.instMeasurableSpace E E _ _
        let _ : BorelSpace (E × E) := hB
        dsimp only [bp]
        rw [Basis.addHaar_reindex (b.prod b) e₁, Basis.prod_addHaar b b,
          lintegral_prod G hG.aemeasurable]
      exact haux _ _ hprod_ms
    have hcont_in : ContinuousOn (fun w : E × E ↦ ENNReal.ofReal |φ.inChartAt z₀ w bp|)
        (extChartAt I.tangent z₀).target :=
      ENNReal.continuous_ofReal.comp_continuousOn (continuous_abs.comp_continuousOn
        ((continuous_eval_const (bp : Fin (2 * n) → E × E)).comp_continuousOn
          (((tangentSymplecticForm I M).volumeForm n).isSmoothForm.of_le bot_le
            |>.continuousOn_inChartAt z₀)))
    have hsub_tgt : (extChartAt I.tangent z₀) '' (s ∩ U) ⊆ (extChartAt I.tangent z₀).target :=
      (extChartAt I.tangent z₀).image_source_eq_target ▸ image_mono hsub
    have hm1 : @Measurable (E × E) ℝ≥0∞ (TauCeti.extChartAtMeasurableSpaceE (E := E × E)) _
        (((extChartAt I.tangent z₀) '' (s ∩ U)).indicator
          (fun w ↦ ENNReal.ofReal |φ.inChartAt z₀ w bp|)) := by
      classical
      exact (hcont_in.mono hsub_tgt).measurable_piecewise continuousOn_const hA_meas
    rw [← lintegral_indicator hA_meas, hlintegral_prod_bp _ hm1]
    -- Compare with `m (s ∩ U) hsU` = `∫⁻ p in (chartAt H α).source, fib ((s ∩ U).indicator 1) p`
    dsimp only [m]
    have hsupp_base : ∀ p ∉ (chartAt H α).source, fib ((s ∩ U).indicator 1) p = 0 := fun p hp ↦ by
      let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
      have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
      dsimp only [fib]
      have hzero (v : TangentSpace I p) :
          (s ∩ U).indicator (1 : TangentBundle I M → ℝ≥0∞) ⟨p, v⟩ = 0 :=
        indicator_of_notMem (fun hmem ↦ hp (by
          have hsrc : (⟨p, v⟩ : TangentBundle I M) ∈ (extChartAt I.tangent z₀).source := hmem.2
          rwa [extChartAt_source, TangentBundle.mem_chart_source_iff] at hsrc)) _
      simp_rw [hzero]; exact lintegral_zero
    have hrhs_restrict :
        ∫⁻ p : M, fib ((s ∩ U).indicator 1) p ∂TauCeti.riemannianVolume I M =
          ∫⁻ p in (chartAt H α).source, fib ((s ∩ U).indicator 1) p
            ∂TauCeti.riemannianVolume I M :=
      (setLIntegral_eq_of_support_subset fun p hp ↦ by
        by_contra hnot; exact hp (hsupp_base p hnot)).symm
    rw [hrhs_restrict,
      TauCeti.setLIntegral_riemannianVolume_of_subset subset_rfl
        (chartAt H α).open_source.measurableSet]
    have himg_src : (extChartAt I α) '' (chartAt H α).source = (extChartAt I α).target := by
      rw [← extChartAt_source I α, PartialEquiv.image_source_eq_target]
    have htarget_meas : @MeasurableSet E (TauCeti.extChartAtMeasurableSpaceE (E := E))
        (extChartAt I α).target := by
      simpa only [Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
        (measurableEmbedding_extChartAt_restrict α).measurableSet_range
    rw [himg_src, ← lintegral_indicator htarget_meas]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ (extChartAt I α).target
    · rw [indicator_of_mem hq]
      set x := (extChartAt I α).symm q
      have hx_src : x ∈ (extChartAt I α).source := (extChartAt I α).map_target hq
      have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I α] using hx_src
      have hslice : ∀ v : E,
          ((extChartAt I.tangent z₀) '' (s ∩ U)).indicator
              (fun w ↦ ENNReal.ofReal |φ.inChartAt z₀ w bp|) (q, v) =
            ENNReal.ofReal (chartVolumeDensity (I := I) α x) *
              (ENNReal.ofReal (chartVolumeDensity (I := I) α x) *
                (s ∩ U).indicator 1 ⟨x, (trivializationAt E (TangentSpace I) α).symmL ℝ x v⟩) := by
        intro v
        set z_qv : TangentBundle I M := ⟨x, (trivializationAt E (TangentSpace I) α).symmL ℝ x v⟩
        have hz_eq : (extChartAt I.tangent z₀).symm (q, v) = z_qv :=
          extChartAt_tangent_symm_apply α v hq
        have hz_tgt : (q, v) ∈ (extChartAt I.tangent z₀).target :=
          (mem_extChartAt_tangent_target_iff α q v).2 hq
        have hmem_iff : (q, v) ∈ (extChartAt I.tangent z₀) '' (s ∩ U) ↔ z_qv ∈ s ∩ U :=
          ⟨fun ⟨z', hz', heq⟩ ↦ by
            have hz'_eq : z' = z_qv := by
              rw [← hz_eq, ← heq, (extChartAt I.tangent z₀).left_inv hz'.2]
            rwa [← hz'_eq],
           fun hz' ↦ ⟨z_qv, hz', by rw [← hz_eq, (extChartAt I.tangent z₀).right_inv hz_tgt]⟩⟩
        by_cases hzs : z_qv ∈ s ∩ U
        · rw [indicator_of_mem (hmem_iff.mpr hzs), indicator_of_mem hzs, Pi.one_apply, mul_one,
            abs_inChartAt_tangent_volumeForm α v hq, sq,
            ENNReal.ofReal_mul (chartVolumeDensity_nonneg α x)]
        · rw [indicator_of_notMem (hmem_iff.not.mpr hzs), indicator_of_notMem hzs,
            mul_zero, mul_zero]
      simp_rw [hslice]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_fiber_symmL_eq_volume α hx_base
        (fun w ↦ (s ∩ U).indicator (1 : TangentBundle I M → ℝ≥0∞) ⟨x, w⟩)
    · rw [indicator_of_notMem hq]
      have hzero (v : E) :
          ((extChartAt I.tangent z₀) '' (s ∩ U)).indicator
            (fun w ↦ ENNReal.ofReal |φ.inChartAt z₀ w bp|) (q, v) = 0 := by
        refine indicator_of_notMem (fun hmem ↦ hq ?_) _
        rcases hmem with ⟨z', hz', heq⟩
        exact (mem_extChartAt_tangent_target_iff α q v).1
          (heq ▸ (extChartAt I.tangent z₀).map_source hz'.2)
      simp_rw [hzero]; simp
  -- Step 2: Deduce `lintegral_tangentLiouvilleMeasure` for arbitrary measurable `F` via induction
  have hmk_meas (p : M) :
      @Measurable (TangentSpace I p) (TangentBundle I M) (borel _) _ (fun v ↦ ⟨p, v⟩) :=
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p).measurable
  rw [hμ_eq]
  refine Measurable.ennreal_induction
    (motive := fun G ↦ ∫⁻ z, G z ∂ν = ∫⁻ p : M, fib G p ∂TauCeti.riemannianVolume I M)
    ?_ ?_ ?_ hF
  · intro c s hs
    rw [lintegral_indicator hs, setLIntegral_const, Measure.ofMeasurable_apply s hs]
    dsimp only [m, fib]
    have h1_meas : Measurable (s.indicator (1 : TangentBundle I M → ℝ≥0∞)) :=
      measurable_const.indicator hs
    rw [← lintegral_const_mul c (measurable_fiberLIntegral_tangent h1_meas)]
    refine lintegral_congr fun p ↦ ?_
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    change c * ∫⁻ v : TangentSpace I p, (s.indicator (1 : TangentBundle I M → ℝ≥0∞) ∘
        fun v : TangentSpace I p ↦ (⟨p, v⟩ : TangentBundle I M)) v = _
    rw [← lintegral_const_mul c (h1_meas.comp (hmk_meas p))]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : (⟨p, v⟩ : TangentBundle I M) ∈ s <;> simp [hv]
  · intro f g _ hf _ hf_eq hg_eq
    simp only [Pi.add_apply]
    rw [lintegral_add_left hf, hf_eq, hg_eq]
    dsimp only [fib]
    rw [← lintegral_add_left (measurable_fiberLIntegral_tangent hf)]
    refine lintegral_congr fun p ↦ ?_
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    exact (lintegral_add_left (hf.comp (hmk_meas p)) _).symm
  · intro f hf hmono hf_eq
    rw [lintegral_iSup hf hmono]
    simp_rw [hf_eq]
    have hfib_mono : Monotone fun i p ↦ fib (f i) p :=
      fun i j hij p ↦ lintegral_mono fun v ↦ hmono hij ⟨p, v⟩
    dsimp only [fib] at hfib_mono ⊢
    rw [← lintegral_iSup (fun i ↦ measurable_fiberLIntegral_tangent (hf i)) hfib_mono]
    refine lintegral_congr fun p ↦ ?_
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    exact (lintegral_iSup (fun i ↦ (hf i).comp (hmk_meas p))
      (fun i j hij v ↦ hmono hij ⟨p, v⟩)).symm

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Liouville's theorem on the tangent bundle `TM`.** On a geodesically complete boundaryless
Hausdorff smooth Riemannian manifold, every time-`t` map of `completeGeodesicFlow` preserves
`tangentLiouvilleMeasure`. -/
theorem measurePreserving_completeGeodesicFlow [I.Boundaryless] [T2Space M]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ) :
    MeasurePreserving (completeGeodesicFlow I M t)
      (tangentLiouvilleMeasure I M) (tangentLiouvilleMeasure I M) := by
  let _ : Fact (Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E) :=
    ⟨by rw [Module.finrank_prod, two_mul]⟩
  have _ : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  set H_kin : TangentBundle I M → ℝ := fun z ↦ ‖z.2‖ ^ 2 / 2
  have hH_smooth : ContMDiff I.tangent 𝓘(ℝ) ∞ H_kin := by
    have h1 := contMDiff_kineticRiemannianLagrangian I M
    exact h1.congr fun z ↦ by rw [kineticRiemannianLagrangian_apply]; ring
  have hspray_eq := geodesicSpray_eq_hamiltonianVectorField (I := I) (M := M)
  have hc_spray : IsCompleteVectorField (geodesicSpray I M) :=
    isCompleteVectorField_iff_maximalIntegralCurveInterval.mpr fun z ↦ by
      rw [show z = TotalSpace.mk' E z.proj z.2 from (TotalSpace.eta z).symm,
        maximalIntegralCurveInterval_geodesicSpray,
        geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp z.proj),
        preimage_univ]
  have hc_ham : IsCompleteVectorField ((tangentSymplecticForm I M).hamiltonianVectorField H_kin) :=
    hspray_eq ▸ hc_spray
  have hσ := isSymplectic_tangentSymplecticForm (I := I) (M := M)
  have hmp := hσ.measurePreserving_globalFlowDiffeomorph_liouvilleMeasure
    (n := Module.finrank ℝ E) hH_smooth hc_ham t
  have hfun_eq : ⇑(globalFlowDiffeomorph hc_ham le_top
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hH_smooth)) t) =
      completeGeodesicFlow I M t := by
    funext z
    rw [globalFlowDiffeomorph_apply, globalFlow_apply, completeGeodesicFlow_def]
    congr 1
    exact hspray_eq.symm
  rwa [hfun_eq, ← tangentLiouvilleMeasure_eq_liouvilleMeasure] at hmp

end TangentLiouville

end PaperLib.Geometry.Riemannian
