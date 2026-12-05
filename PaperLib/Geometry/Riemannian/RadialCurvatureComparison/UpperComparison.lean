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

/-!
# Radial Upper Comparison Under Lower Radial Curvature Bounds

Develops radial upper comparison before the first conjugate time under radial Ricci lower bounds
`Ric_{γ(t)}(γ'(t), γ'(t)) ≥ -(d - 1) * c(t)` (and the sufficient condition
`K(γ(t); ·) ≥ -c(t)`), establishing geodesic-sphere mean curvature upper comparison, radial
area-ratio antitonicity, and radial area density and exponential Jacobian upper bounds under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Geometry.Riemannian.ricciTensor_ge_of_radialSectionalCurvature_ge_neg`:
  implication from radial sectional curvature lower bound to radial Ricci lower bound.
* `PaperLib.Geometry.Riemannian.geodesicSphereMeanCurvature_le_radialComparisonLogDeriv`,
  `PaperLib.Geometry.Riemannian.antitoneOn_radialAreaDensity_div_radialComparisonFunction_pow`,
  `PaperLib.Geometry.Riemannian.radialAreaDensity_le_radialComparisonFunction_pow`,
  `PaperLib.Geometry.Riemannian.expJacobianDensity_le_radialComparisonFunction_div_pow`:
  radial mean curvature, area-ratio antitonicity, area density, and Jacobian upper comparison.

## References

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press,
  2006, Section III.4, doi:10.1017/cbo9780511616822.
* L. J. Alías, G. P. Bessa, and M. Dajczer, *The mean curvature of equidistant hypersurfaces*,
  2019 (variable radial curvature comparison framework).

## Tags

Riemannian comparison geometry, Ricci curvature, index lemma, mean curvature, radial area density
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

section RadialUpperComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **From radial sectional curvature lower bound to radial Ricci lower bound**: if
`K(γ(t); span{u, γ'(t)}) ≥ -c(t)` for all `u` linearly independent from `γ'(t)` along
`γ(t) = exp_p(t • v)` (`‖v‖ = 1`), then `Ric_{γ(t)}(γ'(t), γ'(t)) ≥ -(d - 1) * c(t)`. -/
theorem ricciTensor_ge_of_radialSectionalCurvature_ge_neg
    (_hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (_hr : 0 < r) (hdom : r • v ∈ expDomain I M p) {c : ℝ → ℝ}
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      -c t ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t))
    {t : ℝ} (ht : t ∈ Ioo 0 r) :
    -((Module.finrank ℝ E : ℝ) - 1) * c t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_dom : t • v ∈ expDomain I M p :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (Ioo_subset_Icc_self ht))
  have hnorm_sq : ‖curveVelocity I γ t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [γ]
    rw [curveVelocity_riemannianExp_smul ht_dom]
    exact inner_mfderiv_riemannianExp_unit_radial ht_dom hv
  have hle := (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature_fixed
    (isMetricCompatible_leviCivitaConnection I) (hK t ht)
  rw [hnorm_sq, mul_one] at hle
  linarith

/-- **Radial mean curvature upper comparison** before the first conjugate time under
`Ric_{γ(t)}(γ'(t), γ'(t)) ≥ -(d - 1) * c(t)` (`c ≥ 0`):
`geodesicSphereMeanCurvature I M p v r ≤ (d - 1) * φ_c(r)`. -/
theorem geodesicSphereMeanCurvature_le_radialComparisonLogDeriv
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hRic : ∀ t ∈ Ioo 0 r, -((Module.finrank ℝ E : ℝ) - 1) * c t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)) :
    geodesicSphereMeanCurvature I M p v r ≤
      ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c r := by
  rcases eq_or_lt_of_le hdim with hdim1 | _
  · rw [← hdim1, geodesicSphereMeanCurvature_eq_zero_of_finrank_eq_one hdim1.symm hv hdom]
    simp
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) := isGeodesicCurveOn_expRay hr hdom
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
  let f0 : Option (Fin m) → TangentSpace I (γ 0) := fun q ↦
    match q with | none => v₀ | some _ => 0
  have hf0 : Orthonormal ℝ (({none} : Set (Option (Fin m))).domRestrict f0) := by
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
    · rcases ha with rfl; exact hv₀_norm
    · rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab
  have hcard_opt : Module.finrank ℝ (TangentSpace I (γ 0)) = Fintype.card (Option (Fin m)) := by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I)]; omega
  obtain ⟨bFull, hbFull_eq⟩ := hf0.exists_orthonormalBasis_extension_of_card_eq hcard_opt
  have hbFull_none : bFull none = v₀ := hbFull_eq none rfl
  let E_par : Fin m → ∀ t, TangentSpace I (γ t) := fun i t ↦
    geodesicParallelSection hγ hr.le (bFull (some i)) t
  have hEr_orth : Orthonormal ℝ (fun i ↦ E_par i r) := by
    let b_r := bFull.map (geodesicParallelEquiv hγ hr.le (right_mem_Icc.mpr hr.le))
    exact ⟨fun i ↦ b_r.orthonormal.1 (some i),
      fun i j hij ↦ b_r.orthonormal.2 (fun h ↦ hij (Option.some.inj h))⟩
  have hEr_perp : ∀ i, ⟪E_par i r, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := fun i ↦ by
    let b_r := bFull.map (geodesicParallelEquiv hγ hr.le (right_mem_Icc.mpr hr.le))
    have hvel : curveVelocityWithin I γ (Icc 0 r) r = b_r none := by
      simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact (geodesicParallelSection_curveVelocityWithin hγ hr.le (right_mem_Icc.mpr hr.le)).symm
    rw [hvel]; exact b_r.orthonormal.2 (Option.some_ne_none i)
  have hY_ex : ∀ i : Fin m, ∃ Yi : ∀ s, TangentSpace I (γ s),
      IsJacobiFieldOn I γ Yi (Icc 0 r) ∧ Yi 0 = 0 ∧ Yi r = E_par i r := fun i ↦
    let ⟨Yi, h1, h2, h3, _⟩ :=
      exists_isJacobiFieldOn_of_lt_firstConjugateTime hr hdom hlt (E_par i r)
    ⟨Yi, h1, h2, h3⟩
  choose Y hY_jac hY0 hYr using hY_ex
  have hH := geodesicSphereMeanCurvature_eq_sum_geodesicIndexForm hv hr hdom hlt hdim
    (Fintype.card_fin m) (fun i ↦ E_par i r) hEr_orth hEr_perp Y hY_jac hY0 hYr
  let ψ := radialComparisonFunction c
  have hψr_pos : 0 < ψ r := radialComparisonFunction_pos hc hc_nn hr
  let φ : ℝ → ℝ := fun t ↦ ψ t / ψ r
  let φ' : ℝ → ℝ := fun t ↦ deriv ψ t / ψ r
  let X : Fin m → ∀ t, TangentSpace I (γ t) := fun i t ↦ φ t • E_par i t
  have hφ_c1 : ContDiff ℝ 1 φ :=
    ((contDiff_radialComparisonFunction hc).of_le (by simp)).div_const (ψ r)
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (hasDerivAt_radialComparisonFunction hc t).div_const (ψ r)
  have hφ'_d : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt φ' (c t * φ t) t := fun t ht ↦ by
    have hd := (hasDerivAt_deriv_radialComparisonFunction_of_nonneg hc ht.1).div_const (ψ r)
    exact hd.congr_deriv (by dsimp only [φ]; ring)
  have hX_sm : ∀ i : Fin m, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (X i t)) (Icc 0 r) := fun i ↦
    (hφ_c1.contMDiff.contMDiffOn).smul_totalSpace
      ((contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))).of_le (by simp))
  have hX0 : ∀ i : Fin m, X i 0 = 0 := fun i ↦ by
    dsimp only [X, φ, ψ]
    rw [radialComparisonFunction_zero hc, zero_div, zero_smul]
  have hXr : ∀ i : Fin m, X i r = E_par i r := fun i ↦ by
    simp [X, φ, div_self hψr_pos.ne']
  have hidx_le : ∀ i : Fin m,
      geodesicIndexForm I γ (Y i) (Y i) 0 r ≤ geodesicIndexForm I γ (X i) (X i) 0 r := fun i ↦
    (geodesicIndexForm_jacobi_le_and_eq_iff hr hdom hlt (hX_sm i) (hX0 i) (hY_jac i) (hY0 i)
      ((hYr i).trans (hXr i).symm)).1
  have hDX : ∀ (i : Fin m) (t : ℝ), t ∈ Icc 0 r →
      alongCurveWithin (leviCivitaConnection I M) γ (X i) (Icc 0 r) t = φ' t • E_par i t :=
    fun i t ht ↦ by
      have hE_coord : DifferentiableWithinAt ℝ
          (sectionCoord ℝ (F := E) γ (E_par i) (γ t)) (Icc 0 r) t :=
        differentiableWithinAt_sectionCoord γ (E_par i)
          (((contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))) t
            ht).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      rw [alongCurveWithin_smul (leviCivitaConnection I M) γ (E_par i) φ (Icc 0 r)
        (hφ_d t).differentiableAt.differentiableWithinAt hE_coord,
        (hφ_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr t ht),
        alongCurveWithin_geodesicParallelSection hγ hr.le (bFull (some i)) ht, smul_zero, add_zero]
  have hE_norm_sq : ∀ (i : Fin m) (t : ℝ), t ∈ Icc 0 r → ⟪E_par i t, E_par i t⟫_ℝ = 1 :=
    fun i t ht ↦ by
      rw [real_inner_self_eq_norm_sq,
        (norm_geodesicParallelSection hγ hr.le (bFull (some i)) ht).trans
          (bFull.orthonormal.1 (some i)), one_pow]
  have hX_eq_int : ∀ i : Fin m, geodesicIndexForm I γ (X i) (X i) 0 r =
      ∫ t in (0 : ℝ)..r, (φ' t ^ 2 - φ t ^ 2 *
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t),
          E_par i t⟫_ℝ) := fun i ↦ by
    rw [geodesicIndexForm_def, uIcc_of_le hr.le]
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc 0 r := uIcc_of_le hr.le ▸ ht_u
    rw [hDX i t ht]
    dsimp only [X]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      hE_norm_sq i t ht]
    ring
  have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 r) t)) (Icc 0 r) :=
    hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
      (curveVelocityLiftWithin_apply γ (Icc 0 r) t).symm
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hint_i : ∀ i : Fin m, IntervalIntegrable (fun t ↦ φ' t ^ 2 - φ t ^ 2 *
      ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t),
        E_par i t⟫_ℝ) volume 0 r := fun i ↦ by
    have hsec := contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))
    have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hsec hvel_sm hvel_sm
    have hcurv_cont : ContinuousOn (fun t ↦
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t),
          E_par i t⟫_ℝ) (Icc 0 r) :=
      ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
        hR.continuousOn hsec.continuousOn
    have hφ_cont : ContinuousOn φ (Icc 0 r) := hφ_c1.continuous.continuousOn
    have hφ'_cont : ContinuousOn φ' (Icc 0 r) :=
      ((continuous_deriv_radialComparisonFunction hc).div_const (ψ r)).continuousOn
    exact ((hφ'_cont.pow 2).sub ((hφ_cont.pow 2).mul hcurv_cont)).intervalIntegrable_of_Icc hr.le
  have hsum_X : ∑ i : Fin m, geodesicIndexForm I γ (X i) (X i) 0 r =
      ∫ t in (0 : ℝ)..r, ((m : ℝ) * φ' t ^ 2 - φ t ^ 2 *
        (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
          (curveVelocity I γ t)) := by
    simp_rw [hX_eq_int, ← intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc 0 r := uIcc_of_le hr.le ▸ ht_u
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    let b_t := bFull.map (geodesicParallelEquiv hγ hr.le ht)
    have hbt_none : b_t none = curveVelocityWithin I γ (Icc 0 r) t := by
      simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact geodesicParallelSection_curveVelocityWithin hγ hr.le ht
    have hric := (leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) b_t
      (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)
    rw [Fintype.sum_option, hbt_none, (leviCivitaConnection I M).curvatureTensor_self,
      LinearMap.zero_apply, inner_zero_right, zero_add] at hric
    rw [curveVelocity_eq_within_expRay hr hdom ht, hric]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, E_par]
    exact real_inner_comm _ _
  have hric_cont : ContinuousOn (fun t ↦
      (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) (Icc 0 r) := by
    have h1 : ∀ i : Fin m, ContinuousOn (fun t ↦
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t),
          E_par i t⟫_ℝ) (Icc 0 r) := fun i ↦
      ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
        (contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
          (contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))) hvel_sm hvel_sm
          ).continuousOn
        (contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))).continuousOn
    have hsum_cont : ∀ s : Finset (Fin m), ContinuousOn (fun t ↦ ∑ i ∈ s,
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t),
          E_par i t⟫_ℝ) (Icc 0 r) := fun s ↦
      Finset.induction_on s (by simpa using continuousOn_const) fun a s ha hs ↦
        ((h1 a).add hs).congr fun _ _ ↦ Finset.sum_insert ha
    refine (hsum_cont Finset.univ).congr fun t ht ↦ ?_
    let b_t := bFull.map (geodesicParallelEquiv hγ hr.le ht)
    have hbt_none : b_t none = curveVelocityWithin I γ (Icc 0 r) t := by
      simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact geodesicParallelSection_curveVelocityWithin hγ hr.le ht
    have hric := (leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) b_t
      (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)
    rw [Fintype.sum_option, hbt_none, (leviCivitaConnection I M).curvatureTensor_self,
      LinearMap.zero_apply, inner_zero_right, zero_add] at hric
    rw [curveVelocity_eq_within_expRay hr hdom ht, hric]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, E_par]
    exact real_inner_comm _ _
  have hint_lhs : IntervalIntegrable (fun t ↦ (m : ℝ) * φ' t ^ 2 - φ t ^ 2 *
      (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) volume 0 r := by
    have hφ_cont : ContinuousOn φ (Icc 0 r) := hφ_c1.continuous.continuousOn
    have hφ'_cont : ContinuousOn φ' (Icc 0 r) :=
      ((continuous_deriv_radialComparisonFunction hc).div_const (ψ r)).continuousOn
    exact ((continuousOn_const.mul (hφ'_cont.pow 2)).sub
      ((hφ_cont.pow 2).mul hric_cont)).intervalIntegrable_of_Icc hr.le
  have hint_rhs : IntervalIntegrable (fun t ↦ (m : ℝ) * (φ' t ^ 2 + c t * φ t ^ 2)) volume 0 r :=
    by
    have hφ_cont : ContinuousOn φ (Icc 0 r) := hφ_c1.continuous.continuousOn
    have hφ'_cont : ContinuousOn φ' (Icc 0 r) :=
      ((continuous_deriv_radialComparisonFunction hc).div_const (ψ r)).continuousOn
    exact (continuousOn_const.mul
      ((hφ'_cont.pow 2).add ((hc.mono Icc_subset_Ici_self).mul (hφ_cont.pow 2)))
      ).intervalIntegrable_of_Icc hr.le
  have hcast : (m : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub hdim, Nat.cast_one]
  have hint_le : ∫ t in (0 : ℝ)..r, ((m : ℝ) * φ' t ^ 2 - φ t ^ 2 *
      (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) ≤
      ∫ t in (0 : ℝ)..r, (m : ℝ) * (φ' t ^ 2 + c t * φ t ^ 2) := by
    rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
    refine integral_mono_ae hint_lhs.1 hint_rhs.1 ?_
    have hIoo : ∀ᵐ t ∂volume.restrict (Ioc 0 r), t ∈ Ioo 0 r := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ t ∂volume, t ≠ r := ae_iff.mpr (by simp)
      filter_upwards [hne] with t ht_ne ht_oc
      exact ⟨ht_oc.1, lt_of_le_of_ne ht_oc.2 ht_ne⟩
    filter_upwards [hIoo] with t ht_oo
    have hR := hRic t ht_oo
    rw [← hcast] at hR
    have hmul : -φ t ^ 2 *
        (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
          (curveVelocity I γ t) ≤
        -φ t ^ 2 * (-(m : ℝ) * c t) := by
      nlinarith [sq_nonneg (φ t)]
    linarith
  have hftc : ∫ t in (0 : ℝ)..r, (m : ℝ) * (φ' t ^ 2 + c t * φ t ^ 2) =
      (m : ℝ) * radialComparisonLogDeriv c r := by
    have hprod : ∫ t in (0 : ℝ)..r, (m : ℝ) * (φ' t ^ 2 + c t * φ t ^ 2) =
        (m : ℝ) * (φ r * φ' r) - (m : ℝ) * (φ 0 * φ' 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [uIcc_of_le hr.le] at ht
        have h1 := ((hφ_d t).mul (hφ'_d t ht)).const_mul (m : ℝ)
        refine h1.congr_deriv ?_
        ring) hint_rhs
    rw [hprod]
    dsimp only [φ, φ', ψ]
    rw [radialComparisonFunction_zero hc, zero_div, zero_mul, mul_zero, sub_zero,
      div_self hψr_pos.ne', one_mul, radialComparisonLogDeriv_def]
  calc geodesicSphereMeanCurvature I M p v r
      = ∑ i : Fin m, geodesicIndexForm I γ (Y i) (Y i) 0 r := hH
    _ ≤ ∑ i : Fin m, geodesicIndexForm I γ (X i) (X i) 0 r :=
        Finset.sum_le_sum fun i _ ↦ hidx_le i
    _ = ∫ t in (0 : ℝ)..r, ((m : ℝ) * φ' t ^ 2 - φ t ^ 2 *
          (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
            (curveVelocity I γ t)) := hsum_X
    _ ≤ ∫ t in (0 : ℝ)..r, (m : ℝ) * (φ' t ^ 2 + c t * φ t ^ 2) := hint_le
    _ = ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c r := by
        rw [hftc, hcast]

/-- **Radial area density ratio antitonicity** before the first conjugate time under
`Ric_{γ(t)}(γ'(t), γ'(t)) ≥ -(d - 1) * c(t)` (`c ≥ 0`):
`t ↦ radialAreaDensity I M p v t / ψ_c(t)^(d - 1)` is nonincreasing on `(0, r]`. -/
theorem antitoneOn_radialAreaDensity_div_radialComparisonFunction_pow
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (_hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hRic : ∀ t ∈ Ioo 0 r, -((Module.finrank ℝ E : ℝ) - 1) * c t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)) :
    AntitoneOn (fun t ↦ radialAreaDensity I M p v t /
      (radialComparisonFunction c t) ^ (Module.finrank ℝ E - 1)) (Ioc 0 r) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  let f : ℝ → ℝ := fun t ↦ radialAreaDensity I M p v t /
    (radialComparisonFunction c t) ^ (Module.finrank ℝ E - 1)
  let lf : ℝ → ℝ := fun t ↦ Real.log (f t)
  have hpos : ∀ t ∈ Ioc 0 r,
      0 < radialComparisonFunction c t ∧ 0 < radialAreaDensity I M p v t := fun t ht ↦ by
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩)
    have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt
    exact ⟨radialComparisonFunction_pos hc hc_nn ht.1,
      radialAreaDensity_pos_of_lt_firstConjugateTime ht.1 ht_dom ht_lt⟩
  have hderiv : ∀ t ∈ Ioc 0 r, HasDerivAt lf
      (geodesicSphereMeanCurvature I M p v t -
        ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c t) t := fun t ht ↦ by
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩)
    have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt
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
  have hlf_anti : AntitoneOn lf (Ioc 0 r) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 r)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_oc : t ∈ Ioc 0 r := interior_subset ht
        rw [(hderiv t ht_oc).deriv]
        have ht_dom : t • v ∈ expDomain I M p :=
          mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht_oc.1.le, ht_oc.2⟩)
        have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
          (ENNReal.ofReal_le_ofReal ht_oc.2).trans_lt hlt
        exact sub_nonpos.mpr
          (geodesicSphereMeanCurvature_le_radialComparisonLogDeriv
            hdim hv ht_oc.1 ht_dom ht_lt hc hc_nn
            fun s hs ↦ hRic s ⟨hs.1, hs.2.trans_le ht_oc.2⟩)
  intro a ha b hb hab
  change f b ≤ f a
  have ha_pos : 0 < f a := div_pos (hpos a ha).2 (pow_pos (hpos a ha).1 _)
  have hb_pos : 0 < f b := div_pos (hpos b hb).2 (pow_pos (hpos b hb).1 _)
  rw [← Real.exp_log ha_pos, ← Real.exp_log hb_pos]
  exact Real.exp_le_exp.mpr (hlf_anti ha hb hab)

/-- **Radial area density upper comparison** before the first conjugate time under
`Ric_{γ(t)}(γ'(t), γ'(t)) ≥ -(d - 1) * c(t)` (`c ≥ 0`):
`radialAreaDensity I M p v r ≤ ψ_c(r)^(d - 1)`. -/
theorem radialAreaDensity_le_radialComparisonFunction_pow
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hRic : ∀ t ∈ Ioo 0 r, -((Module.finrank ℝ E : ℝ) - 1) * c t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)) :
    radialAreaDensity I M p v r ≤ (radialComparisonFunction c r) ^ (Module.finrank ℝ E - 1) := by
  have hψ_pos : 0 < radialComparisonFunction c r := radialComparisonFunction_pos hc hc_nn hr
  have hanti := antitoneOn_radialAreaDensity_div_radialComparisonFunction_pow
    hdim hv hr hdom hlt hc hc_nn hRic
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
  have h1 : radialAreaDensity I M p v r /
      (radialComparisonFunction c r) ^ (Module.finrank ℝ E - 1) ≤ 1 :=
    ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun t ht ↦
      hanti ⟨ht.1, ht.2.le⟩ ⟨hr, le_rfl⟩ ht.2.le)
  exact (div_le_one (pow_pos hψ_pos _)).mp h1

/-- **Radial Jacobian upper comparison** before the first conjugate time under
`Ric_{γ(t)}(γ'(t), γ'(t)) ≥ -(d - 1) * c(t)` (`c ≥ 0`):
`expJacobianDensity I M p r v ≤ (ψ_c(r) / r)^(d - 1)`. -/
theorem expJacobianDensity_le_radialComparisonFunction_div_pow
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t)
    (hRic : ∀ t ∈ Ioo 0 r, -((Module.finrank ℝ E : ℝ) - 1) * c t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)) :
    expJacobianDensity I M p r v ≤
      (radialComparisonFunction c r / r) ^ (Module.finrank ℝ E - 1) := by
  have hle := radialAreaDensity_le_radialComparisonFunction_pow hdim hv hr hdom hlt hc hc_nn hRic
  rw [radialAreaDensity_eq_pow_mul_expJacobianDensity] at hle
  rw [div_pow]
  exact (le_div_iff₀' (pow_pos hr _)).mpr hle

end RadialUpperComparison

end PaperLib.Geometry.Riemannian

end
