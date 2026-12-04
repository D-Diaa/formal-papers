/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow

/-!
# Hamiltonian Formulation of Pseudo-Riemannian Geodesics

This module develops the Lagrangian and Hamiltonian formulation of the geodesic flow of a smooth
symmetric nondegenerate metric `g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary
signature under standard Lean axioms, without assuming positive definiteness.

## Main declarations

In `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `kineticLagrangian`, `kineticLagrangian_def`, `kineticLagrangian_apply`,
  `contMDiff_kineticLagrangian`, `isHyperregularLagrangian_kineticLagrangian`: the kinetic energy
  Lagrangian `z ↦ 2⁻¹ * g z.proj z.2 z.2` on `TangentBundle I M`, its smoothness, and its
  hyperregularity when the model space is finite-dimensional.
* `geodesicHamiltonian`, `geodesicHamiltonian_def`, `geodesicHamiltonian_apply`,
  `contMDiff_geodesicHamiltonian`, `geodesicHamiltonian_legendreMap`: the geodesic Hamiltonian
  `p ↦ 2⁻¹ * p.2 ((g p.proj).inverse p.2)` on `CotangentBundle I M` via the Legendre
  transformation.
* `tangentSymplecticForm`, `tangentSymplecticForm_def`, `tangentSymplecticForm_eq_mpullback`,
  `isSymplectic_tangentSymplecticForm`: the canonical metric-induced symplectic two-form on
  `TangentBundle I M`.
* `geodesicSpray_eq_hamiltonianVectorField`: identification of `g.geodesicSpray` with the
  Hamiltonian vector field of `z ↦ 2⁻¹ * g z.proj z.2 z.2` for `g.tangentSymplecticForm`.
* `isPseudoGeodesicCurve_proj_of_isMIntegralCurve_geodesicHamiltonian`,
  `isPseudoGeodesicCurveFrom_proj_of_isMIntegralCurve_geodesicHamiltonian`,
  `geodesicHamiltonian_eq_initial_of_isMIntegralCurve`: integral curves of the Hamiltonian flow
  of `g.geodesicHamiltonian` on `CotangentBundle I M` project to pseudo-Riemannian geodesics
  and conserve `g.geodesicHamiltonian`.
* `isCompleteVectorField_hamiltonianVectorField_geodesicHamiltonian`,
  `exists_isMIntegralCurve_hamiltonianVectorField_geodesicHamiltonian`,
  `isCompleteVectorField_hamiltonianVectorField_geodesicHamiltonian_iff`: equivalence between
  geodesic completeness of `g` and completeness of the Hamiltonian vector field of
  `g.geodesicHamiltonian`.
* `minkowskiMetric2_isPseudoGeodesicComplete`, `minkowskiMetric2_geodesicHamiltonian_witness`:
  non-vacuity witness on two-dimensional Minkowski space `minkowskiMetric2`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Kinetic Lagrangian and Cartan Two-Form -/

section KineticLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The kinetic energy Lagrangian `z ↦ 2⁻¹ * g z.proj z.2 z.2` on `TangentBundle I M`
associated with a smooth symmetric nondegenerate metric `g`. -/
def kineticLagrangian : TangentBundle I M → ℝ :=
  mechanicalLagrangian (fun x ↦ g x) 0

/-- Definitional formula for `kineticLagrangian`. -/
theorem kineticLagrangian_def :
    g.kineticLagrangian = mechanicalLagrangian (fun x ↦ g x) 0 :=
  (rfl)

/-- Evaluation of `kineticLagrangian` on a tangent vector. -/
@[simp, grind =]
theorem kineticLagrangian_apply (z : TangentBundle I M) :
    g.kineticLagrangian z = 2⁻¹ * g z.proj z.2 z.2 := by
  rw [kineticLagrangian_def, mechanicalLagrangian_apply, Pi.zero_apply, sub_zero]

/-- The kinetic Lagrangian `g.kineticLagrangian` of a smooth nondegenerate metric is smooth. -/
theorem contMDiff_kineticLagrangian :
    ContMDiff I.tangent 𝓘(ℝ) ∞ g.kineticLagrangian :=
  contMDiff_mechanicalLagrangian g.contMDiff contMDiff_const

private theorem lagrangianEnergy_kineticLagrangian (z : TangentBundle I M) :
    lagrangianEnergy g.kineticLagrangian z = 2⁻¹ * g z.proj z.2 z.2 := by
  rw [kineticLagrangian_def, lagrangianEnergy_mechanicalLagrangian, Pi.zero_apply, add_zero]

private theorem legendreMap_kineticLagrangian_inChart
    (z₀ : TangentBundle I M) {z : TangentBundle I M}
    (hz : z.proj ∈ (extChartAt I z₀.proj).source) :
    extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap g.kineticLagrangian z₀)
        (legendreMap g.kineticLagrangian z) =
      linearLegendreMap (TauCeti.kineticLagrangian (g.chartMetric z₀.proj))
        (extChartAt I z₀.proj z.proj,
          (trivializationAt E (TangentSpace I) z₀.proj z).2) := by
  set L := g.kineticLagrangian
  set p₀ := legendreMap L z₀
  have hp₀ : p₀.proj = z₀.proj := proj_legendreMap L z₀
  have hz_base : z.proj ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I z₀.proj] using hz
  have hsymm : ((g.chartMetric z₀.proj (extChartAt I z₀.proj z.proj)).toBilinForm).IsSymm :=
    ⟨(g.isSymm_chartMetric ((extChartAt I z₀.proj).map_source hz)).eq⟩
  have hFLz : legendreMap L z = TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (g z.proj z.2) := by
    rw [show L = mechanicalLagrangian (fun x ↦ g x) 0 from g.kineticLagrangian_def]
    exact legendreMap_mechanicalLagrangian (fun x v w ↦ g.apply_comm x v w) 0 z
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

/-- The canonical symplectic two-form on `TangentBundle I M` induced by `g`, obtained as the
Cartan two-form of `g.kineticLagrangian`. -/
def tangentSymplecticForm : SmoothTwoForm I.tangent (TangentBundle I M) :=
  cartanTwoForm g.kineticLagrangian g.contMDiff_kineticLagrangian

/-- Definitional formula for `tangentSymplecticForm`. -/
theorem tangentSymplecticForm_def :
    g.tangentSymplecticForm =
      cartanTwoForm g.kineticLagrangian g.contMDiff_kineticLagrangian :=
  (rfl)

/-- `g.tangentSymplecticForm` is the pullback of the canonical cotangent symplectic form along
the Legendre map of `g.kineticLagrangian`. -/
theorem tangentSymplecticForm_eq_mpullback :
    SmoothForm.mpullback (legendreMap g.kineticLagrangian)
        (contMDiff_legendreMap g.contMDiff_kineticLagrangian le_rfl)
        (CotangentBundle.symplecticForm I M) =
      g.tangentSymplecticForm :=
  mpullback_legendreMap_symplecticForm g.contMDiff_kineticLagrangian

end KineticLagrangian

/-! ### 2. Hyperregularity, Geodesic Hamiltonian, and Symplecticity -/

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- On a finite-dimensional smooth manifold, the kinetic Lagrangian `g.kineticLagrangian` of any
smooth nondegenerate symmetric metric `g` is hyperregular. -/
theorem isHyperregularLagrangian_kineticLagrangian :
    IsHyperregularLagrangian g.kineticLagrangian := by
  rw [kineticLagrangian_def,
    isHyperregularLagrangian_mechanicalLagrangian_iff (fun x v w ↦ g.apply_comm x v w) 0]
  exact g.isInvertible

/-- The **geodesic Hamiltonian** of a smooth nondegenerate metric `g` on `CotangentBundle I M`,
defined via the Legendre dual of `g.kineticLagrangian`. -/
def geodesicHamiltonian : CotangentBundle I M → ℝ :=
  g.isHyperregularLagrangian_kineticLagrangian.hamiltonian

/-- Definitional formula for `geodesicHamiltonian`. -/
theorem geodesicHamiltonian_def :
    g.geodesicHamiltonian = g.isHyperregularLagrangian_kineticLagrangian.hamiltonian :=
  (rfl)

/-- Explicit quadratic formula for `geodesicHamiltonian` in terms of the inverse metric. -/
@[simp, grind =]
theorem geodesicHamiltonian_apply (p : CotangentBundle I M) :
    g.geodesicHamiltonian p = 2⁻¹ * p.2 ((g p.proj).inverse p.2) := by
  have hL : g.kineticLagrangian = mechanicalLagrangian (fun x ↦ g x) 0 :=
    g.kineticLagrangian_def
  have hhyp_mech : IsHyperregularLagrangian (mechanicalLagrangian (fun x ↦ g x) 0) := by
    rw [← hL]
    exact g.isHyperregularLagrangian_kineticLagrangian
  have hham := IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian
    (fun x v w ↦ g.apply_comm x v w) (V := (0 : M → ℝ)) hhyp_mech p
  have hcast : ∀ (L₁ L₂ : TangentBundle I M → ℝ) (heq : L₁ = L₂)
      (h₁ : IsHyperregularLagrangian L₁) (h₂ : IsHyperregularLagrangian L₂),
      h₁.hamiltonian p = h₂.hamiltonian p := by
    rintro _ _ rfl _ _; rfl
  rw [geodesicHamiltonian_def, hcast _ _ hL _ hhyp_mech, hham, Pi.zero_apply, add_zero]

/-- On Legendre-transformed tangent vectors, `g.geodesicHamiltonian` equals the kinetic
energy `2⁻¹ * g z.proj z.2 z.2`. -/
theorem geodesicHamiltonian_legendreMap (z : TangentBundle I M) :
    g.geodesicHamiltonian (legendreMap g.kineticLagrangian z) = 2⁻¹ * g z.proj z.2 z.2 := by
  rw [geodesicHamiltonian_def, IsHyperregularLagrangian.hamiltonian_legendreMap]
  exact g.lagrangianEnergy_kineticLagrangian z

/-- The geodesic Hamiltonian `g.geodesicHamiltonian` is smooth (`C^∞`) on
`CotangentBundle I M`. -/
theorem contMDiff_geodesicHamiltonian :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ g.geodesicHamiltonian := by
  have hinv : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : CotangentBundle I M ↦ TotalSpace.mk' E p.proj ((g p.proj).inverse p.2)) :=
    (g.contMDiff_inverse.comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id
  have hpair : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fun p : CotangentBundle I M ↦
        TotalSpace.mk' ℝ (E := Trivial M ℝ) p.proj (p.2 ((g p.proj).inverse p.2))) :=
    contMDiff_id.clm_bundle_apply (E₂ := Trivial M ℝ) hinv
  have hscal : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun p : CotangentBundle I M ↦ p.2 ((g p.proj).inverse p.2)) :=
    fun p ↦ (contMDiffAt_totalSpace_iff.1 (hpair p)).2
  have hhalf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ 2⁻¹ * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  exact (hhalf.comp hscal).congr fun p ↦ g.geodesicHamiltonian_apply p

/-- On a boundaryless finite-dimensional smooth manifold, `g.tangentSymplecticForm` is
symplectic. -/
theorem isSymplectic_tangentSymplecticForm [I.Boundaryless] :
    g.tangentSymplecticForm.IsSymplectic := by
  rw [tangentSymplecticForm_def]
  exact g.isHyperregularLagrangian_kineticLagrangian.isRegularLagrangian.isSymplectic_cartanTwoForm
    g.contMDiff_kineticLagrangian

end Hamiltonian

/-! ### 3. Geodesic Spray as Hamiltonian Vector Field -/

section SprayHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **The pseudo-Riemannian geodesic spray is the Hamiltonian vector field of kinetic energy.**
On a boundaryless Hausdorff finite-dimensional smooth manifold, `g.geodesicSpray` equals the
Hamiltonian vector field of `z ↦ 2⁻¹ * g z.proj z.2 z.2` with respect to
`g.tangentSymplecticForm`. -/
theorem geodesicSpray_eq_hamiltonianVectorField [I.Boundaryless] [T2Space M] :
    g.geodesicSpray =
      g.tangentSymplecticForm.hamiltonianVectorField (fun z ↦ 2⁻¹ * g z.proj z.2 z.2) := by
  funext z₀
  set L := g.kineticLagrangian
  have hL : ContMDiff I.tangent 𝓘(ℝ) ∞ L := g.contMDiff_kineticLagrangian
  have hhyp : IsHyperregularLagrangian L := g.isHyperregularLagrangian_kineticLagrangian
  have hE : (fun z : TangentBundle I M ↦ 2⁻¹ * g z.proj z.2 z.2) = lagrangianEnergy L :=
    funext fun z ↦ (g.lagrangianEnergy_kineticLagrangian z).symm
  rw [hE]
  have hinv := (hhyp.isRegularLagrangian.isLocalDiffeomorph_legendreMap hL).isInvertible_mfderiv
    (by simp) z₀
  apply hinv.injective
  rw [tangentSymplecticForm_def, hhyp.mfderiv_legendreMap_hamiltonianVectorField hL z₀]
  set p₀ := legendreMap L z₀
  set G := g.chartMetric z₀.proj
  set ζ : ℝ → TangentBundle I M := maximalIntegralCurve g.geodesicSpray z₀
  have hζ0 : ζ 0 = z₀ := maximalIntegralCurve_zero
  have hint :
      maximalIntegralCurveInterval g.geodesicSpray z₀ =
        g.pseudoGeodesicInterval z₀.proj z₀.2 := by
    rw [show z₀ = TotalSpace.mk' E z₀.proj z₀.2 from (TotalSpace.eta z₀).symm,
      g.maximalIntegralCurveInterval_geodesicSpray]
  have hdom : g.pseudoGeodesicInterval z₀.proj z₀.2 ∈ 𝓝 (0 : ℝ) :=
    (g.isOpen_pseudoGeodesicInterval z₀.proj z₀.2).mem_nhds g.zero_mem_pseudoGeodesicInterval
  have hζ_curve :
      IsMIntegralCurveOn ζ g.geodesicSpray (g.pseudoGeodesicInterval z₀.proj z₀.2) := by
    rw [← hint]
    exact isMIntegralCurveOn_maximalIntegralCurve g.contMDiff_one_geodesicSpray
  have hζ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent ζ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (g.geodesicSpray z₀)) := by
    have h0 := (hζ_curve 0 g.zero_mem_pseudoGeodesicInterval).hasMFDerivAt hdom
    rwa [hζ0] at h0
  have hFL_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L ∘ ζ) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀
          (g.geodesicSpray z₀))) := by
    have hmd := (contMDiff_legendreMap (m := ∞) hL le_rfl z₀).mdifferentiableAt (by simp)
    rw [← hζ0] at hmd
    have hc := hmd.hasMFDerivAt.comp 0 hζ_deriv
    rw [hζ0] at hc
    exact hc.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      change (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀)
        (((1 : ℝ →L[ℝ] ℝ) r) • g.geodesicSpray z₀) =
        ((1 : ℝ →L[ℝ] ℝ) r) •
          (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀) (g.geodesicSpray z₀)
      rw [ContinuousLinearMap.map_smul])
  let q : ℝ → E := fun s ↦ extChartAt I z₀.proj (ζ s).proj
  let v : ℝ → E := fun s ↦ (trivializationAt E (TangentSpace I) z₀.proj (ζ s)).2
  have hζ_deriv' : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent ζ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (g.geodesicSpray (ζ 0))) := by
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
    simp [q, hζ0]
  have hq : HasDerivAt q (v 0) 0 := by
    have haux : ∀ u : TangentBundle I M, u = z₀ →
        HasDerivAt (fun r ↦ extChartAt I u.proj (ζ r).proj) u.2 0 →
        HasDerivAt q (v 0) 0 := by
      rintro _ rfl h
      simpa only [q, hv0] using h
    exact haux (ζ 0) hζ0 hζ_unpacked.2.1
  have hv : HasDerivAt v (-christoffelSecondKind G (q 0) (v 0) (v 0)) 0 := by
    have hlc := g.isLeviCivitaConnection_leviCivitaConnection
    have hΓ := hlc.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ E)
      (mem_extChartAt_source z₀.proj) (by rw [I.range_eq_univ, interior_univ]; trivial) z₀.2 z₀.2
    have haux : ∀ u : TangentBundle I M, u = z₀ →
        HasDerivAt (fun r ↦ (trivializationAt E (TangentSpace I) u.proj (ζ r)).2)
          (-christoffelMap (finBasis ℝ E)
            (g.leviCivitaConnection.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) u.proj).baseSet))
            u.proj u.2 u.2) 0 →
        HasDerivAt v (-christoffelSecondKind G (q 0) (v 0) (v 0)) 0 := by
      rintro _ rfl h
      rw [hΓ] at h
      simpa only [v, hq0, hv0] using h
    exact haux (ζ 0) hζ0 hζ_unpacked.2.2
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
        fun s ↦ linearLegendreMap (TauCeti.kineticLagrangian G) (q s, v s) := by
    have hcont : ContinuousAt (fun s ↦ (ζ s).proj) 0 :=
      (continuous_proj E (TangentSpace I)).continuousAt.comp hζ_unpacked.1
    have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), (ζ s).proj ∈ (extChartAt I z₀.proj).source :=
      hcont.preimage_mem_nhds (by
        rw [hζ0]
        exact extChartAt_source_mem_nhds' (mem_extChartAt_source z₀.proj))
    filter_upwards [hsrc] with s hs
    exact legendreMap_kineticLagrangian_inChart g z₀ hs
  have hFL_chart : HasDerivAt
      (fun s ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ (legendreMap L (ζ s)))
      (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) z₀
        (g.geodesicSpray z₀)) 0 := by
    have hfl0 : (legendreMap L ∘ ζ) 0 = p₀ := by simp [p₀, hζ0]
    have hcurve := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve hFL_deriv
    rwa [hfl0] at hcurve
  have hvec_eq := (hFL_chart.congr_of_eventuallyEq hchart_eq.symm).unique hlin
  have hp₀ : p₀.proj = z₀.proj := proj_legendreMap L z₀
  have hH_loc : (hhyp.hamiltonian ∘ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm) =ᶠ[
      𝓝 (q 0, G (q 0) (v 0))]
      legendreHamiltonian (TauCeti.kineticLagrangian G) (fun z ↦ (G z.1).inverse z.2) := by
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
    have hL_mech : L = mechanicalLagrangian (fun y ↦ g y) 0 := g.kineticLagrangian_def
    have hham := IsHyperregularLagrangian.hamiltonian_mechanicalLagrangian
      (fun x u w ↦ g.apply_comm x u w) (V := (0 : M → ℝ)) (hL_mech ▸ hhyp) p_cur
    have hcast_cur : hhyp.hamiltonian p_cur = (hL_mech ▸ hhyp).hamiltonian p_cur := by
      have haux : ∀ (L₁ L₂ : TangentBundle I M → ℝ) (heq : L₁ = L₂)
          (h₁ : IsHyperregularLagrangian L₁) (h₂ : IsHyperregularLagrangian L₂),
          h₁.hamiltonian p_cur = h₂.hamiltonian p_cur := by
        rintro _ _ rfl _ _; rfl
      exact haux _ _ hL_mech _ _
    have hG_inv : (g x).inverse (p' ∘L A) = B ((G q').inverse p') := by
      have hnd_x : (g x).IsInvertible := g.isInvertible x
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
    refine ((congrArg hhyp.hamiltonian hpeq).trans hcast_cur).trans (hham.trans ?_)
    simp only [p_cur, Pi.zero_apply, add_zero]
    rw [hG_inv, ContinuousLinearMap.comp_apply, hAB, div_eq_mul_inv, mul_comm]
  have hlin_pt :
      linearLegendreMap (TauCeti.kineticLagrangian G) (q 0, v 0) = (q 0, G (q 0) (v 0)) :=
    linearLegendreMap_kineticLagrangian hG_symm.self_of_nhds (v 0)
  have hp₀_chart : extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ p₀ = (q 0, G (q 0) (v 0)) := by
    have h := legendreMap_kineticLagrangian_inChart g z₀ (mem_extChartAt_source z₀.proj)
    have hq' : q 0 = extChartAt I z₀.proj z₀.proj := hq0
    have hv' : v 0 = (trivializationAt E (TangentSpace I) z₀.proj z₀).2 := by
      simp [v, hζ0]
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
        (legendreHamiltonian (TauCeti.kineticLagrangian G) fun z ↦ (G z.1).inverse z.2)
        (q 0, G (q 0) (v 0))) w' =
      fderiv ℝ (legendreHamiltonian (TauCeti.kineticLagrangian G) fun z ↦ (G z.1).inverse z.2)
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

end SprayHamiltonian

/-! ### 4. Cotangent Hamiltonian Flow, Energy Conservation, and Completeness -/

section FlowAndCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Conservation of geodesic energy along cotangent Hamiltonian trajectories.** Along any
integral curve `γ` of the Hamiltonian vector field of `g.geodesicHamiltonian`, the value
`g.geodesicHamiltonian (γ t)` is constant and equals `g.geodesicHamiltonian (γ 0)`. -/
theorem geodesicHamiltonian_eq_initial_of_isMIntegralCurve
    {γ : ℝ → CotangentBundle I M}
    (hγ : IsMIntegralCurve γ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.geodesicHamiltonian))
    (t : ℝ) :
    g.geodesicHamiltonian (γ t) = g.geodesicHamiltonian (γ 0) := by
  have hω := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hX := hω.isHamiltonianVectorField_hamiltonianVectorField g.geodesicHamiltonian
  have hH : ∀ s, MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g.geodesicHamiltonian (γ s) :=
    fun s ↦ (g.contMDiff_geodesicHamiltonian _).mdifferentiableAt (by simp)
  exact hX.apply_eq_of_isMIntegralCurve hγ hH 0 t

/-- **Geodesic projection of cotangent Hamiltonian trajectories.** On a boundaryless Hausdorff
finite-dimensional smooth manifold, the base projection `t ↦ (γ t).proj` of any integral curve
`γ` of the Hamiltonian vector field of `g.geodesicHamiltonian` is an all-time pseudo-Riemannian
geodesic of `g`. -/
theorem isPseudoGeodesicCurve_proj_of_isMIntegralCurve_geodesicHamiltonian
    [I.Boundaryless] [T2Space M]
    {γ : ℝ → CotangentBundle I M}
    (hγ : IsMIntegralCurve γ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.geodesicHamiltonian)) :
    g.IsPseudoGeodesicCurve (fun t ↦ (γ t).proj) := by
  set L := g.kineticLagrangian
  set hL := g.contMDiff_kineticLagrangian
  set hhyp := g.isHyperregularLagrangian_kineticLagrangian
  set Φ := hhyp.legendreDiffeomorph hL
  set ζ : ℝ → TangentBundle I M := Φ.symm ∘ γ
  have hcomp : legendreMap L ∘ ζ = γ := funext fun t ↦
    hhyp.legendreMap_legendreDiffeomorph_symm_apply hL (γ t)
  have hζ : IsMIntegralCurve ζ
      ((cartanTwoForm L hL).hamiltonianVectorField (lagrangianEnergy L)) := by
    rw [← hhyp.isMIntegralCurve_legendreMap_comp_iff hL, hcomp]
    exact hγ
  have hE : lagrangianEnergy L = fun z ↦ 2⁻¹ * g z.proj z.2 z.2 :=
    funext g.lagrangianEnergy_kineticLagrangian
  have hζ_spray : IsMIntegralCurve ζ g.geodesicSpray := by
    rwa [g.geodesicSpray_eq_hamiltonianVectorField, g.tangentSymplecticForm_def, ← hE]
  have hproj : (fun t ↦ (ζ t).proj) = fun t ↦ (γ t).proj := funext fun t ↦
    hhyp.proj_legendreDiffeomorph_symm_apply hL (γ t)
  rw [← hproj, ← g.isPseudoGeodesicCurveOn_univ]
  exact g.isPseudoGeodesicCurveOn_proj_of_isMIntegralCurveOn uniqueDiffOn_univ
    (hζ_spray.isMIntegralCurveOn Set.univ)

/-- **Initial-value geodesic projection of cotangent Hamiltonian trajectories.** If `γ` is an
integral curve of the Hamiltonian vector field of `g.geodesicHamiltonian` starting at `p₀`, its
base projection is a pseudo-Riemannian geodesic starting at `p₀.proj` with initial velocity
`(g p₀.proj).inverse p₀.2`. -/
theorem isPseudoGeodesicCurveFrom_proj_of_isMIntegralCurve_geodesicHamiltonian
    [I.Boundaryless] [T2Space M]
    {γ : ℝ → CotangentBundle I M} {p₀ : CotangentBundle I M}
    (hγ0 : γ 0 = p₀)
    (hγ : IsMIntegralCurve γ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.geodesicHamiltonian)) :
    g.IsPseudoGeodesicCurveFrom (fun t ↦ (γ t).proj) p₀.proj ((g p₀.proj).inverse p₀.2) := by
  set L := g.kineticLagrangian
  set hL := g.contMDiff_kineticLagrangian
  set hhyp := g.isHyperregularLagrangian_kineticLagrangian
  set Φ := hhyp.legendreDiffeomorph hL
  set ζ : ℝ → TangentBundle I M := Φ.symm ∘ γ
  have hcomp : legendreMap L ∘ ζ = γ := funext fun t ↦
    hhyp.legendreMap_legendreDiffeomorph_symm_apply hL (γ t)
  have hζ : IsMIntegralCurve ζ
      ((cartanTwoForm L hL).hamiltonianVectorField (lagrangianEnergy L)) := by
    rw [← hhyp.isMIntegralCurve_legendreMap_comp_iff hL, hcomp]
    exact hγ
  have hE : lagrangianEnergy L = fun z ↦ 2⁻¹ * g z.proj z.2 z.2 :=
    funext g.lagrangianEnergy_kineticLagrangian
  have hζ_spray : IsMIntegralCurve ζ g.geodesicSpray := by
    rwa [g.geodesicSpray_eq_hamiltonianVectorField, g.tangentSymplecticForm_def, ← hE]
  have hproj : (fun t ↦ (ζ t).proj) = fun t ↦ (γ t).proj := funext fun t ↦
    hhyp.proj_legendreDiffeomorph_symm_apply hL (γ t)
  have hleg_inv :
      legendreMap L (TotalSpace.mk' E p₀.proj ((g p₀.proj).inverse p₀.2)) = p₀ := by
    rw [show L = mechanicalLagrangian (fun x ↦ g x) 0 from g.kineticLagrangian_def]
    refine (legendreMap_mechanicalLagrangian (fun x v w ↦ g.apply_comm x v w) 0 _).trans ?_
    exact TotalSpace.ext rfl (heq_of_eq ((g.isInvertible p₀.proj).self_apply_inverse p₀.2))
  have hζ0 : ζ 0 = TotalSpace.mk' E p₀.proj ((g p₀.proj).inverse p₀.2) := by
    dsimp only [ζ]
    rw [Function.comp_apply, hγ0]
    conv_lhs => rw [← hleg_inv]
    exact hhyp.legendreDiffeomorph_symm_apply_legendreMap hL _
  have hlift := g.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (uniqueDiffOn_univ 0 (Set.mem_univ 0)) (hζ_spray.isMIntegralCurveOn Set.univ) (Set.mem_univ 0)
  refine ⟨g.isPseudoGeodesicCurve_proj_of_isMIntegralCurve_geodesicHamiltonian hγ,
    Set.mem_univ 0, ?_⟩
  have hproj0 : (ζ 0).proj = (γ 0).proj := congrFun hproj 0
  rw [← hproj0, ← hproj]
  simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans hζ0

/-- **Global existence of cotangent Hamiltonian trajectories for geodesically complete metrics.**
If `g` is geodesically complete on a boundaryless Hausdorff finite-dimensional smooth manifold, then
every covector `p₀ : CotangentBundle I M` lies on a global integral curve of the Hamiltonian
vector field of `g.geodesicHamiltonian`. -/
theorem exists_isMIntegralCurve_hamiltonianVectorField_geodesicHamiltonian
    [I.Boundaryless] [T2Space M] (hcomp : g.IsPseudoGeodesicComplete)
    (p₀ : CotangentBundle I M) :
    ∃ γ : ℝ → CotangentBundle I M, γ 0 = p₀ ∧
      IsMIntegralCurve γ
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.geodesicHamiltonian) := by
  obtain ⟨c, hc⟩ := g.pseudoGeodesicInterval_eq_univ_iff.mp
    (hcomp p₀.proj ((g p₀.proj).inverse p₀.2))
  set ζ : ℝ → TangentBundle I M := curveVelocityLiftWithin I c Set.univ
  have hζ_spray : IsMIntegralCurve ζ g.geodesicSpray := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    exact (g.isMIntegralCurveOn_curveVelocityLiftWithin_iff uniqueDiffOn_univ
      hc.isPseudoGeodesicCurveOn.contMDiffOn).2 hc.isPseudoGeodesicCurveOn
  have hE : lagrangianEnergy g.kineticLagrangian = fun z ↦ 2⁻¹ * g z.proj z.2 z.2 :=
    funext g.lagrangianEnergy_kineticLagrangian
  have hζ_ham : IsMIntegralCurve ζ
      ((cartanTwoForm g.kineticLagrangian g.contMDiff_kineticLagrangian).hamiltonianVectorField
        (lagrangianEnergy g.kineticLagrangian)) := by
    rwa [hE, ← g.tangentSymplecticForm_def, ← g.geodesicSpray_eq_hamiltonianVectorField]
  refine ⟨legendreMap g.kineticLagrangian ∘ ζ, ?_, ?_⟩
  · have hζ0 : ζ 0 = TotalSpace.mk' E p₀.proj ((g p₀.proj).inverse p₀.2) := by
      simpa only [ζ, curveVelocityLiftWithin_apply] using hc.initial_eq
    rw [Function.comp_apply, hζ0,
      show g.kineticLagrangian = mechanicalLagrangian (fun x ↦ g x) 0 from g.kineticLagrangian_def,
      legendreMap_mechanicalLagrangian (fun x v w ↦ g.apply_comm x v w) 0]
    exact TotalSpace.ext rfl (heq_of_eq ((g.isInvertible p₀.proj).self_apply_inverse p₀.2))
  · exact (g.isHyperregularLagrangian_kineticLagrangian.isMIntegralCurve_legendreMap_comp_iff
      g.contMDiff_kineticLagrangian).2 hζ_ham

/-- **Completeness of the cotangent geodesic Hamiltonian flow.** On a boundaryless Hausdorff
finite-dimensional smooth manifold, if `g` is geodesically complete then the Hamiltonian vector
field of `g.geodesicHamiltonian` on `CotangentBundle I M` is complete. -/
theorem isCompleteVectorField_hamiltonianVectorField_geodesicHamiltonian
    [I.Boundaryless] [T2Space M] (hcomp : g.IsPseudoGeodesicComplete) :
    IsCompleteVectorField
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.geodesicHamiltonian) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve
    (g.exists_isMIntegralCurve_hamiltonianVectorField_geodesicHamiltonian hcomp)

/-- **Equivalence between geodesic completeness and Hamiltonian completeness.** On a boundaryless
Hausdorff finite-dimensional smooth manifold, `g` is geodesically complete if and only if the
Hamiltonian vector field of `g.geodesicHamiltonian` on `CotangentBundle I M` is complete. -/
theorem isCompleteVectorField_hamiltonianVectorField_geodesicHamiltonian_iff
    [I.Boundaryless] [T2Space M] :
    IsCompleteVectorField
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.geodesicHamiltonian) ↔
      g.IsPseudoGeodesicComplete := by
  refine ⟨fun hcomplete ↦ g.isPseudoGeodesicComplete_iff_exists_curveFrom.2 fun p v ↦ ?_,
    g.isCompleteVectorField_hamiltonianVectorField_geodesicHamiltonian⟩
  have hω := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hX_smooth :
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent 1
        (fun q : CotangentBundle I M ↦
          TotalSpace.mk' (E × (E →L[ℝ] ℝ)) q
            ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
              g.geodesicHamiltonian q)) :=
    hω.contMDiff_hamiltonianVectorField (n := 1) (by simp)
      (g.contMDiff_geodesicHamiltonian.of_le (by simp))
  have _ : T2Space (CotangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  let p₀ : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) p (g p v)
  obtain ⟨γ, hγ0, hγ⟩ := hcomplete.exists_isMIntegralCurve hX_smooth p₀
  have hgeo := g.isPseudoGeodesicCurveFrom_proj_of_isMIntegralCurve_geodesicHamiltonian hγ0 hγ
  have hv_eq : (g p₀.proj).inverse p₀.2 = v := by
    apply (g.isInvertible p).injective
    rw [show p₀.proj = p from rfl, (g.isInvertible p).self_apply_inverse]
  exact ⟨fun t ↦ (γ t).proj, by simpa only [hv_eq] using hgeo⟩

end FlowAndCompleteness

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 5. Minkowski Non-Vacuity Witness -/

namespace PseudoRiemannian

open TauCeti TauCeti.Manifold

section Witness

/-- Two-dimensional Minkowski space `(ℝ × ℝ, minkowskiMetric2)` is geodesically complete. -/
theorem minkowskiMetric2_isPseudoGeodesicComplete :
    (minkowskiMetric2 :
      ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ)).IsPseudoGeodesicComplete := by
  rw [ContMDiffNondegenerateMetric.isPseudoGeodesicComplete_iff_exists_curveFrom]
  intro p v
  let v' : ℝ × ℝ := v
  refine ⟨fun t : ℝ ↦ p + t • v', ?_, mem_univ 0, ?_⟩
  · have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • v') v' t := by
      simpa using ((hasDerivAt_id t).smul_const v').const_add p
    have hderiv : deriv (fun t : ℝ ↦ p + t • v') = fun _ : ℝ ↦ v' :=
      funext fun t ↦ (hline t).deriv
    let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hB (a b : ℝ × ℝ) : B a b = a.1 * b.1 - a.2 * b.2 := by simp [B]
    have hchart_const (x z : ℝ × ℝ) : minkowskiMetric2.chartMetric x z = B := by
      refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
      rw [ContMDiffNondegenerateMetric.chartMetric_apply minkowskiMetric2
        (by simp : z ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target)]
      set y := (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm z
      have hsymm (a : ℝ × ℝ) :
          (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).symm y a = a := by
        have hy : y ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).baseSet := by
          simp [TangentBundle.trivializationAt_baseSet]
        rw [← (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).symmL_apply (R := ℝ) hy,
          TangentBundle.symmL_model_space]
        rfl
      rw [hsymm u, hsymm w]
      exact (minkowskiMetric2_apply y u w).trans (hB u w).symm
    have hΓ (x u w : ℝ × ℝ) :
        christoffelMap (finBasis ℝ (ℝ × ℝ))
          (minkowskiMetric2.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).baseSet)) x u w =
          0 := by
      rw [minkowskiMetric2.isLeviCivitaConnection_leviCivitaConnection
          |>.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ (ℝ × ℝ))
            (mem_extChartAt_source x) (by simp) u w,
        christoffelSecondKind_apply,
        (funext (hchart_const x) : minkowskiMetric2.chartMetric x = fun _ : ℝ × ℝ ↦ B)]
      have h1 : christoffelFirstKind (fun _ : ℝ × ℝ ↦ B)
          (extChartAt 𝓘(ℝ, ℝ × ℝ) x x) w u = 0 := by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        rw [christoffelFirstKind_apply]
        simp
      rw [h1, map_zero]
    rw [ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
    refine ⟨?_, fun r _ ↦ ?_⟩
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, derivWithin_univ,
        hderiv, deriv_const', hΓ, add_zero]
  · apply TotalSpace.ext
    · simp
    · refine heq_of_eq ?_
      have hline0 : HasDerivAt (fun s : ℝ ↦ p + s • v') v' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add p
      rw [curveVelocityWithin_univ, curveVelocity_apply, mfderiv_eq_fderiv]
      exact hline0.deriv

/-- **Non-vacuity witness**: two-dimensional Minkowski space `minkowskiMetric2` has a symplectic
`tangentSymplecticForm`, its `geodesicSpray` is the Hamiltonian vector field of kinetic energy, its
cotangent Hamiltonian vector field of `geodesicHamiltonian` is complete, and every covector `p₀`
admits a global Hamiltonian trajectory projecting to a pseudo-Riemannian geodesic and conserving
`minkowskiMetric2.geodesicHamiltonian`. -/
theorem minkowskiMetric2_geodesicHamiltonian_witness :
    minkowskiMetric2.tangentSymplecticForm.IsSymplectic ∧
      minkowskiMetric2.geodesicSpray =
        minkowskiMetric2.tangentSymplecticForm.hamiltonianVectorField
          (fun z ↦ 2⁻¹ * minkowskiMetric2 z.proj z.2 z.2) ∧
      IsCompleteVectorField
        ((CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).hamiltonianVectorField
          minkowskiMetric2.geodesicHamiltonian) ∧
      ∀ p₀ : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
        ∃ γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
          γ 0 = p₀ ∧
          IsMIntegralCurve γ
            ((CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).hamiltonianVectorField
              minkowskiMetric2.geodesicHamiltonian) ∧
          minkowskiMetric2.IsPseudoGeodesicCurve (fun t ↦ (γ t).proj) ∧
          (∀ t : ℝ,
            minkowskiMetric2.geodesicHamiltonian (γ t) =
              minkowskiMetric2.geodesicHamiltonian p₀) := by
  refine ⟨minkowskiMetric2.isSymplectic_tangentSymplecticForm,
    minkowskiMetric2.geodesicSpray_eq_hamiltonianVectorField,
    minkowskiMetric2.isCompleteVectorField_hamiltonianVectorField_geodesicHamiltonian
      minkowskiMetric2_isPseudoGeodesicComplete,
    fun p₀ ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ⟩ :=
    minkowskiMetric2.exists_isMIntegralCurve_hamiltonianVectorField_geodesicHamiltonian
      minkowskiMetric2_isPseudoGeodesicComplete p₀
  refine ⟨γ, hγ0, hγ,
    minkowskiMetric2.isPseudoGeodesicCurve_proj_of_isMIntegralCurve_geodesicHamiltonian hγ,
    fun t ↦ ?_⟩
  simpa only [hγ0] using
    minkowskiMetric2.geodesicHamiltonian_eq_initial_of_isMIntegralCurve hγ t

end Witness

end PseudoRiemannian

end
