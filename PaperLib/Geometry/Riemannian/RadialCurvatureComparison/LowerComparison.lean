/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CartanHadamardPolar
public import PaperLib.Geometry.Riemannian.GuntherComparison
public import PaperLib.Geometry.Riemannian.RadialCurvatureComparison.ComparisonODE

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Radial Lower Comparison Under Upper Sectional Curvature Bounds

Develops variable-curvature radial Jacobi, non-conjugacy, Rauch differential comparison,
geodesic-sphere mean curvature lower bound, radial area-ratio monotonicity, radial area density
lower bound, and exponential Jacobian lower bound under radial sectional curvature upper bounds
`K(γ(t); ·) ≤ -c(t)` with continuous `c ≥ 0` on `[0, ∞)`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* Variable-curvature Jacobi, non-conjugacy, and Rauch comparison (`K(γ(t); ·) ≤ -c(t)`):
  `monotoneOn_inner_alongCurve_sub_radialComparisonLogDeriv_mul_norm_sq`,
  `radialComparisonFunction_mul_norm_le_norm`,
  `lt_firstConjugateTime_of_radialSectionalCurvature_le_neg`,
  `radialComparisonFunction_div_mul_norm_le_norm_mfderiv_riemannianExp`.
* `PaperLib.Geometry.Riemannian.radialComparisonLogDeriv_mul_le_geodesicSphereMeanCurvature`,
  `PaperLib.Geometry.Riemannian.monotoneOn_radialAreaDensity_div_radialComparisonFunction_pow`,
  `PaperLib.Geometry.Riemannian.radialComparisonFunction_pow_le_radialAreaDensity`,
  `PaperLib.Geometry.Riemannian.radialComparisonFunction_div_pow_le_expJacobianDensity`:
  radial mean curvature, area-ratio monotonicity, area density, and Jacobian lower comparison.

## References

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press,
  2006, Section III.4, doi:10.1017/cbo9780511616822.
* L. J. Alías, G. P. Bessa, and M. Dajczer, *The mean curvature of equidistant hypersurfaces*,
  2019 (variable radial curvature comparison framework).

## Tags

Riemannian comparison geometry, Rauch comparison, Jacobi field, non-conjugacy, mean curvature,
radial area density
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

namespace PaperLib.Geometry.Riemannian

section Helpers

private def tCastIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} (hq : q₁ = q₂) : TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

private theorem tCastIso_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tCastIso (I := I) hq u = u := by subst hq; rfl

private def expDerivLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

private theorem continuousOn_normDet_expDerivLM
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ContinuousOn (fun w : TangentSpace I p ↦ (expDerivLM (I := I) p w).normDet)
      (expDomain I M p) := by
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I p)
  let G : TangentSpace I p → Matrix (Fin (Module.finrank ℝ (TangentSpace I p)))
      (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ := fun w ↦ Matrix.of fun i j ↦
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (b0 i),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (b0 j)⟫_ℝ
  let ofMat : (Fin (Module.finrank ℝ (TangentSpace I p)) →
      Fin (Module.finrank ℝ (TangentSpace I p)) → ℝ) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ (TangentSpace I p)))
        (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hG_cont : ContinuousOn G (expDomain I M p) :=
    ofMat.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((contMDiffOn_riemannianExp p).contDiffOn_inner_mfderiv (m := ∞) (by simp)
        (isOpen_expDomain p) (b0 i) (b0 j)).continuousOn)
  have hfun : (fun w ↦ (expDerivLM (I := I) p w).normDet) =
      fun w ↦ Real.sqrt (G w).det := funext fun w ↦ by
    have hsq := LinearMap.normDet_sq_eq_det_gram (expDerivLM (I := I) p w) b0
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← Real.sqrt_sq (LinearMap.normDet_nonneg _), hsq]; rfl
  rw [hfun]
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hG_cont)

private theorem isGeodesicCurveOn_expRay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {v : TangentSpace I p} {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) :
    IsGeodesicCurveOn I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) :=
  ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
    (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr)
    (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom))

private theorem curveVelocityWithin_expRay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {v : TangentSpace I p} {r' r : ℝ} (hr' : 0 < r')
    (hdom : r' • v ∈ expDomain I M p) (hr : r ∈ Icc 0 r') :
    curveVelocityWithin I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r') r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
  have hsub : Icc 0 r' ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hmem : r • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub hr)
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun x : ℝ ↦ x • v) r
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id r).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) :=
    ((contMDiffOn_riemannianExp p).contMDiffAt
      ((isOpen_expDomain p).mem_nhds hmem)).mdifferentiableAt (by simp)
  have hcomp := hexp_d.hasMFDerivAt.comp r hray
  rw [curveVelocityWithin_apply]
  change (mfderivWithin 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun x : ℝ ↦ x • v) (Icc 0 r') r)
    (1 : TangentSpace 𝓘(ℝ, ℝ) r) = _
  rw [hcomp.hasMFDerivWithinAt.mfderivWithin (uniqueDiffOn_Icc hr' r hr).uniqueMDiffWithinAt]
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    ((1 : ℝ) • (v : TangentSpace I p)) = _
  rw [one_smul]

private theorem curveVelocity_eq_within_expRay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {v : TangentSpace I p} {r t : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (ht : t ∈ Icc 0 r) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      curveVelocityWithin I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) t := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_dom : t • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ht)
  rw [curveVelocity_riemannianExp_smul ht_dom, curveVelocityWithin_expRay hr hdom ht]

end Helpers

section RadialLowerComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem curvatureTensor_le_neg_of_radialSectionalCurvature_le_neg
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ}
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {t : ℝ} (ht : t ∈ Ioo 0 r)
    {u : TangentSpace I (riemannianExp I M p (t • v))}
    (hperp : ⟪u, curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) t⟫_ℝ = 0) :
    ⟪(leviCivitaConnection I M).curvatureTensor (riemannianExp I M p (t • v)) u
      (curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) t)
      (curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) t), u⟫_ℝ ≤
      -c t * ‖u‖ ^ 2 := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let γ' := curveVelocityWithin I γ (Icc 0 r) t
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_cc : t ∈ Icc 0 r := Ioo_subset_Icc_self ht
  have ht_dom : t • v ∈ expDomain I M p :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ht_cc)
  have hγ'_eq : γ' = curveVelocity I γ t := (curveVelocity_eq_within_expRay hr hdom ht_cc).symm
  have hnorm_sq_γ' : ‖γ'‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hγ'_eq, curveVelocity_riemannianExp_smul ht_dom]
    exact inner_mfderiv_riemannianExp_unit_radial ht_dom hv
  have hgram : (Matrix.gram ℝ ![u, γ']).det = ‖u‖ ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hnorm_sq_γ', mul_one, hperp, zero_pow two_ne_zero, sub_zero]
  rw [← hgram, mul_comm (-c t)]
  have hbound := ((leviCivitaConnection I M).forall_sectionalCurvature_le_fixed_iff
    (isMetricCompatible_leviCivitaConnection I) (γ t) (curveVelocity I γ t) (-c t)).mp
    (hK t ht) u
  rwa [← hγ'_eq, mul_comm] at hbound

/-- **Variable-curvature Riccati-Jacobi monotonicity**: along `γ(t) = exp_p(t • v)` (`‖v‖ = 1`)
with radial sectional curvature `≤ -c(t)` on `(0, r)`, for any normal Jacobi field `J` on `[0, r]`
with `J(0) = 0` and `⟪DJ(0), γ'(0)⟫ = 0`, the function
`t ↦ ⟪D_t J(t), J(t)⟫ - φ_c(t) * ‖J(t)‖^2` is nondecreasing on `(0, r]`. -/
theorem monotoneOn_inner_alongCurve_sub_radialComparisonLogDeriv_mul_norm_sq
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0)
    (hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0) :
    MonotoneOn (fun t ↦
      ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) t, J t⟫_ℝ -
      radialComparisonLogDeriv c t * ‖J t‖ ^ 2) (Ioc 0 r) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let DJ : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦
    alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t
  let φ : ℝ → ℝ := radialComparisonLogDeriv c
  let f : ℝ → ℝ := fun t ↦ ⟪DJ t, J t⟫_ℝ - φ t * ‖J t‖ ^ 2
  have hperp : ∀ t ∈ Icc 0 r, ⟪J t, curveVelocityWithin I γ (Icc 0 r) t⟫_ℝ = 0 :=
    (hJ.forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_Icc
      (left_mem_Icc.mpr hr.le)).mpr ⟨by simp [hJ0], hDJ0_perp⟩
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hderiv : ∀ t ∈ Ioc 0 r, HasDerivWithinAt f
      ((‖DJ t‖ ^ 2 - ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (J t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t), J t⟫_ℝ) -
        ((c t - φ t ^ 2) * ‖J t‖ ^ 2 + φ t * (2 * ⟪DJ t, J t⟫_ℝ))) (Ioc 0 r) t := by
    intro t ht
    have ht_cc : t ∈ Icc 0 r := Ioc_subset_Icc_self ht
    have hinner := hm.hasDerivWithinAt_inner_alongCurveWithin
      (hJ.isGeodesicCurveOn.mdifferentiableOn t ht_cc)
      (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin ht_cc)
      (hJ.differentiableWithinAt_sectionCoord ht_cc)
    have hD2J : alongCurveWithin (leviCivitaConnection I M) γ DJ (Icc 0 r) t =
        -((leviCivitaConnection I M).curvatureTensor (γ t) (J t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) :=
      hJ.alongCurveWithin_alongCurveWithin_eq ht_cc
    have hinner' : HasDerivWithinAt (fun s ↦ ⟪DJ s, J s⟫_ℝ)
        (‖DJ t‖ ^ 2 - ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (J t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t), J t⟫_ℝ)
        (Ioc 0 r) t := by
      refine (hinner.mono Ioc_subset_Icc_self).congr_deriv ?_
      change ⟪alongCurveWithin (leviCivitaConnection I M) γ DJ (Icc 0 r) t, J t⟫_ℝ +
        ⟪DJ t, DJ t⟫_ℝ = _
      rw [hD2J, inner_neg_left, real_inner_self_eq_norm_sq]
      ring
    have hnorm : HasDerivWithinAt (fun s ↦ ‖J s‖ ^ 2) (2 * ⟪DJ t, J t⟫_ℝ) (Ioc 0 r) t :=
      (hJ.hasDerivWithinAt_norm_sq ht_cc).mono Ioc_subset_Icc_self
    have hφ : HasDerivWithinAt φ (c t - φ t ^ 2) (Ioc 0 r) t :=
      (hasDerivAt_radialComparisonLogDeriv hc hc_nn ht.1).hasDerivWithinAt
    exact hinner'.sub (hφ.mul hnorm)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 r)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have ht_oo : t ∈ Ioo 0 r := by simpa only [interior_Ioc] using ht
  have ht_cc : t ∈ Icc 0 r := Ioo_subset_Icc_self ht_oo
  have hcurv := curvatureTensor_le_neg_of_radialSectionalCurvature_le_neg hv hr hdom hK ht_oo
    (hperp t ht_cc)
  have hsq : 0 ≤ ‖DJ t - φ t • J t‖ ^ 2 := sq_nonneg _
  have hid : ‖DJ t - φ t • J t‖ ^ 2 =
      ‖DJ t‖ ^ 2 - 2 * φ t * ⟪DJ t, J t⟫_ℝ + φ t ^ 2 * ‖J t‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (J t) (DJ t)]
    ring
  linarith

omit [I.Boundaryless] in
/-- Initial vanishing limit `lim_{t → 0⁺} (⟪D_t J(t), J(t)⟫ - φ_c(t) * ‖J(t)‖^2) = 0`. -/
theorem tendsto_inner_alongCurve_sub_radialComparisonLogDeriv_mul_norm_sq_zero
    {p : M} {v : TangentSpace I p} {r : ℝ} (hr : 0 < r)
    (_hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (_hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0) :
    Tendsto (fun t ↦
      ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) t, J t⟫_ℝ -
      radialComparisonLogDeriv c t * ‖J t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let DJ : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦
    alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t
  have h1 : Tendsto (fun t ↦ ⟪DJ t, J t⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousOn (fun t ↦ ⟪DJ t, J t⟫_ℝ) (Icc 0 r) := by
      have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
      have hsub_cont : ContinuousOn (fun t ↦ ⟪DJ t, J t⟫_ℝ) (Icc 0 r) := by
        have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
          (F := E) (V := fun x : M ↦ TangentSpace I x)
        refine ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) ?_
          hJ.contMDiffOn.continuousOn
        let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
        let _ : IsManifold I (0 + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
        let _ : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I :=
          TangentBundle.contMDiffVectorBundle
        exact (CovariantDerivative.contMDiffOn_alongCurveWithin (n := 0)
          (leviCivitaConnection I M) γ J
          (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection
            (m := ∞) (k := ∞) (trivializationAt E (TangentSpace I) x).open_baseSet
            (by simp) (by simp))
          (uniqueDiffOn_Icc hr) (hJ.contMDiffOn.of_le (by norm_num))).continuousOn
      exact hsub_cont
    have hc0 := hcont 0 (left_mem_Icc.mpr hr.le)
    rw [ContinuousWithinAt] at hc0
    have h0 : ⟪DJ 0, J 0⟫_ℝ = 0 := by simp [hJ0]
    rw [h0] at hc0
    exact hc0.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
  have h2 : Tendsto (fun t : ℝ ↦ radialComparisonLogDeriv c t * ‖J t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hslope : Tendsto (fun t : ℝ ↦ ‖J t‖ ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (hJ.hasDerivWithinAt_norm_sq (left_mem_Icc.mpr hr.le))
      rw [hJ0, inner_zero_right, mul_zero] at hd
      have hsub : Tendsto (fun t : ℝ ↦ ‖J t‖ ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
        refine (hd.mono_left (nhdsWithin_le_iff.mpr ?_)).congr' ?_
        · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
          exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩
        · filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope_def_field, hJ0]
      exact hsub
    have hmul := (tendsto_mul_radialComparisonLogDeriv hc).mul hslope
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [radialComparisonLogDeriv_def]
    have ht0 : t ≠ 0 := ne_of_gt ht
    field_simp
  simpa only [sub_zero] using h1.sub h2

/-- Variable-curvature logarithmic-derivative lower bound for normal Jacobi fields:
`φ_c(t) * ‖J(t)‖^2 ≤ ⟪D_t J(t), J(t)⟫` for all `t ∈ (0, r]`. -/
theorem radialComparisonLogDeriv_mul_norm_sq_le_inner_alongCurve
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0)
    (hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0)
    {t : ℝ} (ht : t ∈ Ioc 0 r) :
    radialComparisonLogDeriv c t * ‖J t‖ ^ 2 ≤
      ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) t, J t⟫_ℝ := by
  have hmono := monotoneOn_inner_alongCurve_sub_radialComparisonLogDeriv_mul_norm_sq
    hv hr hdom hc hc_nn hK hJ hJ0 hDJ0_perp
  have hlim := tendsto_inner_alongCurve_sub_radialComparisonLogDeriv_mul_norm_sq_zero
    hr hdom hc hc_nn hJ hJ0
  have h0 : 0 ≤ ⟪alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) t, J t⟫_ℝ -
      radialComparisonLogDeriv c t * ‖J t‖ ^ 2 :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.1) fun s hs ↦
      hmono ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le)
  linarith

/-- Monotonicity of `t ↦ ‖J(t)‖^2 / ψ_c(t)^2` on `(0, r]` under radial sectional curvature
`≤ -c(t)`. -/
theorem monotoneOn_norm_sq_div_radialComparisonFunction_sq
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0)
    (hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0) :
    MonotoneOn (fun t ↦ ‖J t‖ ^ 2 / (radialComparisonFunction c t) ^ 2) (Ioc 0 r) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let ψ := radialComparisonFunction c
  have hderiv : ∀ t ∈ Ioc 0 r,
      HasDerivWithinAt (fun s ↦ ‖J s‖ ^ 2 / (ψ s) ^ 2)
        ((2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ * (ψ t) ^ 2 -
            ‖J t‖ ^ 2 * (2 * ψ t * deriv ψ t)) / ((ψ t) ^ 2) ^ 2) (Ioc 0 r) t := fun t ht ↦ by
    have hnorm := (hJ.hasDerivWithinAt_norm_sq (Ioc_subset_Icc_self ht)).mono Ioc_subset_Icc_self
    have hψ_sq : HasDerivWithinAt (fun s ↦ (ψ s) ^ 2) (2 * ψ t * deriv ψ t) (Ioc 0 r) t := by
      refine (((hasDerivAt_radialComparisonFunction hc t).pow 2).congr_deriv ?_).hasDerivWithinAt
      dsimp only [ψ]; simp
    exact hnorm.div hψ_sq (pow_ne_zero 2 (radialComparisonFunction_pos hc hc_nn ht.1).ne')
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 r)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have ht_oc : t ∈ Ioc 0 r := interior_subset ht
  have hψ_pos : 0 < ψ t := radialComparisonFunction_pos hc hc_nn ht_oc.1
  have hle := radialComparisonLogDeriv_mul_norm_sq_le_inner_alongCurve
    hv hr hdom hc hc_nn hK hJ hJ0 hDJ0_perp ht_oc
  have hnum_eq : 2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ *
        (ψ t) ^ 2 - ‖J t‖ ^ 2 * (2 * ψ t * deriv ψ t) =
      2 * (ψ t) ^ 2 *
        (⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ -
          radialComparisonLogDeriv c t * ‖J t‖ ^ 2) := by
    rw [radialComparisonLogDeriv_def]
    dsimp only [ψ] at hψ_pos ⊢
    have hne : radialComparisonFunction c t ≠ 0 := hψ_pos.ne'
    field_simp
  rw [hnum_eq]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sub_nonneg.mpr hle))
    (sq_nonneg _)

/-- Initial limit of `‖J(t)‖^2 / ψ_c(t)^2` as `t → 0⁺`. -/
theorem tendsto_norm_sq_div_radialComparisonFunction_sq_zero
    {p : M} {v : TangentSpace I p} {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0) :
    Tendsto (fun t ↦ ‖J t‖ ^ 2 / (radialComparisonFunction c t) ^ 2) (𝓝[>] 0)
      (𝓝 (‖alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ^ 2)) := by
  let w : TangentSpace I p := alongCurveWithin (leviCivitaConnection I M)
    (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hJ_eq : ∀ t ∈ Icc 0 r, J t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) :=
    fun t ht ↦ hJ.eq_mfderiv_riemannianExp isPreconnected_Icc hsub (left_mem_Icc.mpr hr.le)
      hJ0 rfl ht
  have hcont_inner : ContinuousOn (fun z : TangentSpace I p ↦
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w⟫_ℝ) (expDomain I M p) :=
    (contMDiffOn_riemannianExp p).contDiffOn_inner_mfderiv (m := 0) (by simp)
      (isOpen_expDomain p) w w |>.continuousOn
  have hnorm_t : Tendsto (fun t : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2)
      (𝓝[>] 0) (𝓝 (‖w‖ ^ 2)) := by
    have h0 : ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w⟫_ℝ = ‖w‖ ^ 2 := by
      rw [zero_smul, mfderiv_riemannianExp_apply_zero, riemannianExp_zero,
        real_inner_self_eq_norm_sq]
    have hcont0 : ContinuousAt (fun t : ℝ ↦
        ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w,
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w⟫_ℝ) 0 :=
      (hcont_inner.continuousAt ((isOpen_expDomain p).mem_nhds (by
        rw [zero_smul]; exact zero_mem_expDomain p))).comp
        (continuous_id.smul continuous_const).continuousAt
    have heq : (fun t : ℝ ↦
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2) =
        fun t : ℝ ↦ ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w,
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w⟫_ℝ :=
      funext fun t ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq, ← h0]
    exact hcont0.tendsto.mono_left nhdsWithin_le_nhds
  have hψ_t : Tendsto (fun t : ℝ ↦ (radialComparisonFunction c t / t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_radialComparisonFunction_div_self hc).pow 2
  have hdiv := hnorm_t.div hψ_t one_ne_zero
  have h0eq : riemannianExp I M p ((0 : ℝ) • v) = p := by rw [zero_smul, riemannianExp_zero]
  have hnorm_w : ‖alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← (tCastIso (I := I) h0eq).norm_map, tCastIso_apply]
  rw [div_one, ← hnorm_w] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  have hJt : J t = L (t • w) := hJ_eq t (Ioo_subset_Icc_self ht)
  change ‖L w‖ ^ 2 / (radialComparisonFunction c t / t) ^ 2 =
    ‖J t‖ ^ 2 / (radialComparisonFunction c t) ^ 2
  rw [hJt, L.map_smul, norm_smul, Real.norm_of_nonneg ht.1.le,
    mul_pow, div_pow, div_div_eq_mul_div, mul_comm]

/-- **Variable-curvature Rauch comparison for normal Jacobi fields**:
under `K(γ(t); ·) ≤ -c(t)` on `(0, r)`, `ψ_c(t) * ‖D_t J(0)‖ ≤ ‖J(t)‖` for all `t ∈ [0, r]`. -/
theorem radialComparisonFunction_mul_norm_le_norm
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0)
    (hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 r) :
    radialComparisonFunction c t * ‖alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ≤ ‖J t‖ := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [radialComparisonFunction_zero hc, hJ0]
  have hmono := monotoneOn_norm_sq_div_radialComparisonFunction_sq
    hv hr hdom hc hc_nn hK hJ hJ0 hDJ0_perp
  have hlim := tendsto_norm_sq_div_radialComparisonFunction_sq_zero hr hdom hc hJ hJ0
  have hle : ‖alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ^ 2 ≤
      ‖J t‖ ^ 2 / (radialComparisonFunction c t) ^ 2 :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun s hs ↦
      hmono ⟨hs.1, hs.2.le.trans ht.2⟩ ⟨ht_pos, ht.2⟩ hs.2.le)
  have hψ_pos : 0 < radialComparisonFunction c t := radialComparisonFunction_pos hc hc_nn ht_pos
  have hmul : (radialComparisonFunction c t * ‖alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖) ^ 2 ≤ ‖J t‖ ^ 2 := by
    rw [mul_pow]
    exact (le_div_iff₀' (pow_pos hψ_pos 2)).mp hle
  exact (sq_le_sq₀ (mul_nonneg hψ_pos.le (norm_nonneg _)) (norm_nonneg _)).mp hmul

/-- **Non-conjugacy under variable radial sectional curvature upper bound**: along
`γ(t) = exp_p(t • v)` with `K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`) on `(0, r)`, no `b ∈ (0, r]` is
conjugate to `0`. -/
theorem not_isConjugateOn_of_radialSectionalCurvature_le_neg
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ}
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {b : ℝ} (hb : b ∈ Ioc 0 r) :
    ¬ IsConjugateOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 b) 0 b := by
  intro hconj
  obtain ⟨_, _, _, J, hJ, hJ0, hJb, t, ht, hJt⟩ := isConjugateOn_iff.mp hconj
  have hsub : Icc 0 b ⊆ geodesicInterval I M p v :=
    (Icc_subset_Icc le_rfl hb.2).trans (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom))
  have hb_dom : b • v ∈ expDomain I M p :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (right_mem_Icc.mpr hb.1.le))
  have hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 b) 0,
    curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 b) 0⟫_ℝ = 0 := by
    have haff := hJ.inner_curveVelocityWithin_eq isPreconnected_Icc (left_mem_Icc.mpr hb.1.le)
      (right_mem_Icc.mpr hb.1.le)
    rw [hJ0, hJb, inner_zero_left, inner_zero_left, zero_add, sub_zero] at haff
    exact (mul_eq_zero.mp haff.symm).resolve_left hb.1.ne'
  have hle := radialComparisonFunction_mul_norm_le_norm
    hv hb.1 hb_dom hc hc_nn (fun s hs ↦ hK s ⟨hs.1, hs.2.trans_le hb.2⟩)
    hJ hJ0 hDJ0_perp (right_mem_Icc.mpr hb.1.le)
  rw [hJb, norm_zero] at hle
  have hψ_pos : 0 < radialComparisonFunction c b := radialComparisonFunction_pos hc hc_nn hb.1
  have hDJ0_zero : alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 b) 0 = 0 :=
    norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hψ_pos) (norm_nonneg _))
  exact hJt (hJ.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero isPreconnected_Icc
    (left_mem_Icc.mpr hb.1.le) hJ0 hDJ0_zero ht)

/-- **Injectivity of `d(exp_p)_{r • v}`** under `K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`) on `(0, r)`. -/
theorem injective_mfderiv_riemannianExp_of_radialSectionalCurvature_le_neg
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp
    (isGeodesicCurveOn_expRay hr hdom) isPreconnected_Icc hsub
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.ne').not_left.mp
    (not_isConjugateOn_of_radialSectionalCurvature_le_neg hv hdom hc hc_nn hK ⟨hr, le_rfl⟩)

/-- **First conjugate time lower bound** `ENNReal.ofReal r < firstConjugateTime I M p v` under
`K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`) on `(0, r)`. -/
theorem lt_firstConjugateTime_of_radialSectionalCurvature_le_neg
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t) :
    ENNReal.ofReal r < firstConjugateTime I M p v := by
  have hle : ENNReal.ofReal r ≤ firstConjugateTime I M p v := by
    rw [firstConjugateTime_def]
    refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    by_contra! htr
    exact not_isConjugateOn_of_radialSectionalCurvature_le_neg hv hdom hc hc_nn hK
      ⟨ht_pos, htr.le⟩ hconj
  exact lt_firstConjugateTime_of_le_of_injective_mfderiv hr hdom hle
    (injective_mfderiv_riemannianExp_of_radialSectionalCurvature_le_neg hv hr hdom hc hc_nn hK)

/-- **Variable-curvature Rauch differential comparison for orthogonal vectors**: for `w ⊥ v`
(`‖v‖ = 1`) and `t ∈ (0, r]`, `(ψ_c(t) / t) * ‖w‖ ≤ ‖d(exp_p)_{t • v}(w)‖`. -/
theorem radialComparisonFunction_div_mul_norm_le_norm_mfderiv_riemannianExp
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t)
    {w : TangentSpace I p} (hw : ⟪w, v⟫_ℝ = 0) {t : ℝ} (ht : t ∈ Ioc 0 r) :
    (radialComparisonFunction c t / t) * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let J : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hJ_geo := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v w
  have hJ : IsJacobiFieldOn I γ J (Icc 0 r) := hJ_geo.mono (uniqueDiffOn_Icc hr) hsub
  have hJ0 : J 0 = 0 := by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (w : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  have hDJ0 : alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) 0 = w := by
    rw [hJ_geo.alongCurveWithin_subset (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le)) hsub
      (left_mem_Icc.mpr hr.le)]
    exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v w
  have hvel0 : (curveVelocityWithin I γ (Icc 0 r) 0 : TangentSpace I p) = v := by
    rw [curveVelocityWithin_expRay hr hdom (left_mem_Icc.mpr hr.le), zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hγ0 : γ 0 = p := by simp [γ]
  have hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) 0,
      curveVelocityWithin I γ (Icc 0 r) 0⟫_ℝ = 0 := by
    rw [← (tCastIso (I := I) hγ0).inner_map_map, tCastIso_apply, tCastIso_apply, hDJ0, hvel0, hw]
  have h1 := radialComparisonFunction_mul_norm_le_norm
    hv hr hdom hc hc_nn hK hJ hJ0 hDJ0_perp (Ioc_subset_Icc_self ht)
  rw [show ‖alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) 0‖ = ‖w‖ from by
    rw [← (tCastIso (I := I) hγ0).norm_map, tCastIso_apply, hDJ0]] at h1
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  have hL : ‖L (t • w)‖ = t * ‖L w‖ := by
    rw [L.map_smul, norm_smul, Real.norm_of_nonneg ht.1.le]
  change radialComparisonFunction c t * ‖w‖ ≤ ‖L (t • w)‖ at h1
  rw [hL] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ ht.1, mul_comm _ t]
  exact h1

/-- **Radial mean curvature lower bound** under `K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`):
`(d - 1) * φ_c(r) ≤ geodesicSphereMeanCurvature I M p v r`. -/
theorem radialComparisonLogDeriv_mul_le_geodesicSphereMeanCurvature
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t) :
    ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c r ≤
      geodesicSphereMeanCurvature I M p v r := by
  rcases eq_or_lt_of_le hdim with hdim1 | _
  · rw [← hdim1, geodesicSphereMeanCurvature_eq_zero_of_finrank_eq_one hdim1.symm hv hdom]
    simp
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) := isGeodesicCurveOn_expRay hr hdom
  have hlt : ENNReal.ofReal r < firstConjugateTime I M p v :=
    lt_firstConjugateTime_of_radialSectionalCurvature_le_neg hv hr hdom hc hc_nn hK
  let m := Module.finrank ℝ E - 1
  have hγ0 : γ 0 = p := by simp [γ]
  let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 r) 0
  have hv₀_eq : tCastIso (I := I) hγ0 v₀ = v := by
    rw [tCastIso_apply]
    change (curveVelocityWithin I γ (Icc 0 r) 0 : TangentSpace I p) = v
    rw [curveVelocityWithin_expRay hr hdom (left_mem_Icc.mpr hr.le), zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← (tCastIso (I := I) hγ0).norm_map, hv₀_eq, hv]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 := finrank_span_singleton hv₀_ne
    have h3 := TauCeti.finrank_tangentSpace (I := I) (γ 0)
    omega
  let bOrth : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ {v₀})ᗮ :=
    (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
  let E_r : Fin m → TangentSpace I (γ r) := fun i ↦
    geodesicParallelSection hγ hr.le (bOrth i).1 r
  have hE_orth : Orthonormal ℝ E_r := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsq : ‖E_r i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪geodesicParallelSection hγ hr.le (bOrth i).1 r,
          geodesicParallelSection hγ hr.le (bOrth i).1 r⟫_ℝ = 1
        rw [inner_geodesicParallelSection hγ hr.le (bOrth i).1 (bOrth i).1
          (right_mem_Icc.mpr hr.le), real_inner_self_eq_norm_sq,
          show ‖(bOrth i : TangentSpace I (γ 0))‖ = 1 from bOrth.orthonormal.1 i, one_pow]
      nlinarith [norm_nonneg (E_r i)]
    · change ⟪geodesicParallelSection hγ hr.le (bOrth i).1 r,
        geodesicParallelSection hγ hr.le (bOrth j).1 r⟫_ℝ = 0
      rw [inner_geodesicParallelSection hγ hr.le (bOrth i).1 (bOrth j).1
        (right_mem_Icc.mpr hr.le)]
      exact bOrth.orthonormal.2 hij
  have hE_perp : ∀ i, ⟪E_r i, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := fun i ↦ by
    have hvr := geodesicParallelSection_curveVelocityWithin hγ hr.le (right_mem_Icc.mpr hr.le)
    change ⟪geodesicParallelSection hγ hr.le (bOrth i).1 r,
      curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0
    rw [← hvr, inner_geodesicParallelSection hγ hr.le (bOrth i).1 v₀ (right_mem_Icc.mpr hr.le),
      real_inner_comm]
    exact (bOrth i).2 v₀ (Submodule.mem_span_singleton_self v₀)
  choose Y hY_jac hY0 hYr _ using fun i : Fin m ↦
    exists_isJacobiFieldOn_of_lt_firstConjugateTime hr hdom hlt (E_r i)
  have hH := geodesicSphereMeanCurvature_eq_sum_geodesicIndexForm hv hr hdom hlt hdim
    (Fintype.card_fin m) E_r hE_orth hE_perp Y hY_jac hY0 hYr
  rw [hH]
  have hterm : ∀ i : Fin m, radialComparisonLogDeriv c r ≤ geodesicIndexForm I γ (Y i) (Y i) 0 r :=
    fun i ↦ by
      have hYi_perp_r : ⟪Y i r, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := by
        rw [hYr i]; exact hE_perp i
      have hDYi0_perp : ⟪alongCurveWithin (leviCivitaConnection I M) γ (Y i) (Icc 0 r) 0,
          curveVelocityWithin I γ (Icc 0 r) 0⟫_ℝ = 0 := by
        have haff := (hY_jac i).inner_curveVelocityWithin_eq isPreconnected_Icc
          (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
        rw [hY0 i, hYi_perp_r, inner_zero_left, zero_add, sub_zero] at haff
        exact (mul_eq_zero.mp haff.symm).resolve_left hr.ne'
      have hle := radialComparisonLogDeriv_mul_norm_sq_le_inner_alongCurve
        hv hr hdom hc hc_nn hK (hY_jac i) (hY0 i) hDYi0_perp ⟨hr, le_rfl⟩
      have hnorm_Yir : ‖Y i r‖ = 1 := by rw [hYr i]; exact hE_orth.1 i
      rw [hnorm_Yir, one_pow, mul_one] at hle
      have hind := (hY_jac i).geodesicIndexForm_eq_sub hr.le
        ((hY_jac i).contMDiffOn.of_le (by norm_num))
      rw [hY0 i, inner_zero_right, sub_zero] at hind
      exact hind ▸ hle
  calc ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c r
      = ∑ _i : Fin m, radialComparisonLogDeriv c r := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          show (m : ℝ) = (Module.finrank ℝ E : ℝ) - 1 by
            dsimp [m]; rw [Nat.cast_sub hdim, Nat.cast_one]]
    _ ≤ ∑ i : Fin m, geodesicIndexForm I γ (Y i) (Y i) 0 r :=
        Finset.sum_le_sum fun i _ ↦ hterm i

/-- **Monotonicity of `𝒜_p(v, t) / ψ_c(t)^(d - 1)`** under `K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`). -/
theorem monotoneOn_radialAreaDensity_div_radialComparisonFunction_pow
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t) :
    MonotoneOn (fun t ↦ radialAreaDensity I M p v t /
      (radialComparisonFunction c t) ^ (Module.finrank ℝ E - 1)) (Ioc 0 r) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hlt_r : ENNReal.ofReal r < firstConjugateTime I M p v :=
    lt_firstConjugateTime_of_radialSectionalCurvature_le_neg hv hr hdom hc hc_nn hK
  let f : ℝ → ℝ := fun t ↦ radialAreaDensity I M p v t /
    (radialComparisonFunction c t) ^ (Module.finrank ℝ E - 1)
  let lf : ℝ → ℝ := fun t ↦ Real.log (f t)
  have hpos : ∀ t ∈ Ioc 0 r,
      0 < radialComparisonFunction c t ∧ 0 < radialAreaDensity I M p v t := fun t ht ↦ by
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩)
    have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt_r
    exact ⟨radialComparisonFunction_pos hc hc_nn ht.1,
      radialAreaDensity_pos_of_lt_firstConjugateTime ht.1 ht_dom ht_lt⟩
  have hderiv : ∀ t ∈ Ioc 0 r, HasDerivAt lf
      (geodesicSphereMeanCurvature I M p v t -
        ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c t) t := fun t ht ↦ by
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩)
    have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt_r
    have hlogA := hasDerivAt_log_radialAreaDensity hv ht.1 ht_dom ht_lt hdim
    have hlogψ : HasDerivAt (fun s ↦
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (radialComparisonFunction c s))
        (((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c t) t := by
      convert ((hasDerivAt_radialComparisonFunction hc t).log
        (hpos t ht).1.ne').const_mul ((Module.finrank ℝ E - 1 : ℕ) : ℝ) using 1
      rw [Nat.cast_sub hdim, Nat.cast_one, radialComparisonLogDeriv_def]
    have hev : lf =ᶠ[𝓝 t] fun s ↦ Real.log (radialAreaDensity I M p v s) -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (radialComparisonFunction c s) := by
      have hev_ψ : ∀ᶠ s in 𝓝 t, 0 < radialComparisonFunction c s :=
        (continuous_radialComparisonFunction hc).continuousAt.eventually
          (Ioi_mem_nhds (hpos t ht).1)
      have hev_rad : ∀ᶠ s in 𝓝 t, 0 < radialAreaDensity I M p v s := by
        have hcont_nd : ContinuousAt (fun s : ℝ ↦
            LinearMap.normDet (expDerivLM (I := I) p (s • v))) t :=
          ContinuousAt.comp (f := fun s : ℝ ↦ s • v)
            (g := fun w : TangentSpace I p ↦ (expDerivLM (I := I) p w).normDet)
            ((continuousOn_normDet_expDerivLM p).continuousAt
              ((isOpen_expDomain p).mem_nhds ht_dom))
            (continuous_id.smul continuous_const).continuousAt
        have hcont_rad : ContinuousAt (fun s : ℝ ↦ radialAreaDensity I M p v s) t :=
          ((continuous_pow (Module.finrank ℝ E - 1)).continuousAt.mul hcont_nd).congr
            (Eventually.of_forall fun s ↦ by
              change s ^ (Module.finrank ℝ E - 1) *
                LinearMap.normDet (expDerivLM (I := I) p (s • v)) = radialAreaDensity I M p v s
              rw [radialAreaDensity_def]; rfl)
        exact hcont_rad.eventually (Ioi_mem_nhds (hpos t ht).2)
      filter_upwards [hev_ψ, hev_rad] with s hs_ψ hs_rad
      simp only [lf, f]
      rw [Real.log_div hs_rad.ne' (pow_ne_zero _ hs_ψ.ne'), Real.log_pow]
    exact (hlogA.sub hlogψ).congr_of_eventuallyEq hev
  have hlf_mono : MonotoneOn lf (Ioc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 r)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_oc : t ∈ Ioc 0 r := interior_subset ht
        rw [(hderiv t ht_oc).deriv]
        have ht_dom : t • v ∈ expDomain I M p :=
          mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht_oc.1.le, ht_oc.2⟩)
        exact sub_nonneg.mpr
          (radialComparisonLogDeriv_mul_le_geodesicSphereMeanCurvature
            hdim hv ht_oc.1 ht_dom hc hc_nn
            fun s hs ↦ hK s ⟨hs.1, hs.2.trans_le ht_oc.2⟩)
  intro a ha b hb hab
  change f a ≤ f b
  have ha_pos : 0 < f a := div_pos (hpos a ha).2 (pow_pos (hpos a ha).1 _)
  have hb_pos : 0 < f b := div_pos (hpos b hb).2 (pow_pos (hpos b hb).1 _)
  rw [← Real.exp_log ha_pos, ← Real.exp_log hb_pos]
  exact Real.exp_le_exp.mpr (hlf_mono ha hb hab)

/-- **Variable-curvature radial area density lower bound**:
`ψ_c(r)^(d - 1) ≤ radialAreaDensity I M p v r` under `K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`). -/
theorem radialComparisonFunction_pow_le_radialAreaDensity
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t) :
    (radialComparisonFunction c r) ^ (Module.finrank ℝ E - 1) ≤ radialAreaDensity I M p v r := by
  have hψ_pos : 0 < radialComparisonFunction c r := radialComparisonFunction_pos hc hc_nn hr
  have hmono := monotoneOn_radialAreaDensity_div_radialComparisonFunction_pow
    hdim hv hr hdom hc hc_nn hK
  have hlim_rad : Tendsto (fun t : ℝ ↦ radialAreaDensity I M p v t /
      (Manifold.modelSine 0 t) ^ (Module.finrank ℝ E - 1)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_radialAreaDensity_div_modelSine_pow_zero p v 0
  have hlim_ψ : Tendsto (fun t : ℝ ↦ (t / radialComparisonFunction c t) ^ (Module.finrank ℝ E - 1))
      (𝓝[>] 0) (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div
      (tendsto_radialComparisonFunction_div_self hc) one_ne_zero
    rw [div_one] at hdiv
    simpa only [one_pow] using (hdiv.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [Pi.div_apply, one_div, inv_div])).pow (Module.finrank ℝ E - 1)
  have hlim : Tendsto (fun t : ℝ ↦ radialAreaDensity I M p v t /
      (radialComparisonFunction c t) ^ (Module.finrank ℝ E - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hmul := hlim_rad.mul hlim_ψ
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Manifold.modelSine_zero_left, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ ht.ne')]
  have h1 : 1 ≤ radialAreaDensity I M p v r /
      (radialComparisonFunction c r) ^ (Module.finrank ℝ E - 1) :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun t ht ↦
      hmono ⟨ht.1, ht.2.le⟩ ⟨hr, le_rfl⟩ ht.2.le)
  exact (one_le_div (pow_pos hψ_pos _)).mp h1

/-- **Variable-curvature exponential Jacobian lower bound**:
`(ψ_c(r) / r)^(d - 1) ≤ expJacobianDensity I M p r v` under `K(γ(t); ·) ≤ -c(t)` (`c ≥ 0`). -/
theorem radialComparisonFunction_div_pow_le_expJacobianDensity
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ -c t) :
    (radialComparisonFunction c r / r) ^ (Module.finrank ℝ E - 1) ≤
      expJacobianDensity I M p r v := by
  have hle := radialComparisonFunction_pow_le_radialAreaDensity hdim hv hr hdom hc hc_nn hK
  rw [radialAreaDensity_eq_pow_mul_expJacobianDensity] at hle
  rw [div_pow]
  exact (div_le_iff₀' (pow_pos hr _)).mpr hle

end RadialLowerComparison

end PaperLib.Geometry.Riemannian

end
