/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Orbifold.Chart
public import PaperLib.Geometry.Orbifold.Examples
public import PaperLib.Geometry.Riemannian.ConformalRigidity.Tashiro
public import PaperLib.Geometry.Riemannian.FlatTorus
public import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
public import TauCeti.Analysis.PDE.Yamabe.Quotient
public import TauCeti.Analysis.PDE.Yamabe.Sign
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
public import TauCeti.Analysis.PDE.Yamabe.Uniqueness
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.PDE.Yamabe.ConformalInvariance
import TauCeti.Analysis.PDE.Yamabe.LowerBound
import TauCeti.Analysis.PDE.Yamabe.UpperBound
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.MeasureTheory.Integral.AbsRpow

/-!
# The Conformal Yamabe Invariant, Trichotomy, and Orbifold Riemannian Metrics

Develops the conformal Yamabe invariant on closed Riemannian manifolds and equivariant Riemannian
metrics on Satake orbifold charts under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- Defines `PaperLib.ConformalGeometry.yamabeInvariant` as the infimum of the Yamabe quotient over
  nonzero `C¹` functions and proves equality with the infimum over everywhere-positive `C^∞`
  functions via smooth positive regularization and partition-of-unity mollification.
- Derives conformal invariance (`yamabeInvariant_eq_of_mem_conformalClass`), Aubin's sphere upper
  bound (`yamabeInvariant_le_sphereYamabeConstant`), the scalar curvature sign trichotomy,
  `L^{n/2}` negative-part lower bound, nonpositive conformal uniqueness, and closed-manifold
  Tashiro rigidity bridges.
- Exhibits closed manifold witnesses of all three Yamabe signs: round spheres (`> 0`), the flat
  three-torus `S¹ × S¹ × S¹` (`= 0`), and compact hyperbolic manifolds (`< 0`).
- Defines `PaperLib.ConformalGeometry.OrbifoldRiemannianMetric` on
  `PaperLib.Geometry.OrbifoldChart`, its functorial pullbacks along smooth equivariant
  `PaperLib.Geometry.OrbifoldChartEmbedding`s, Euclidean witnesses, and
  `Equiv.Perm (Fin 2)` (`ℤ/2ℤ`)-invariant reflection-chart metrics on the half-line
  (`PaperLib.Geometry.OrbifoldChart.halfLineReflection` at radii `1` and `1 / 2`).

## Main declarations

- `PaperLib.ConformalGeometry.yamabeInvariant`,
  `PaperLib.ConformalGeometry.sInf_yamabeQuotient_eq_sInf_smooth_pos`,
  `PaperLib.ConformalGeometry.yamabeInvariant_eq_of_mem_conformalClass`,
  `PaperLib.ConformalGeometry.yamabeInvariant_le_sphereYamabeConstant`.
- Scalar curvature sign trichotomy & `L^{n/2}` bound: `yamabeInvariant_pos_of_scalarCurvature_pos`,
  `yamabeInvariant_nonneg_of_scalarCurvature_nonneg`,
  `yamabeInvariant_nonpos_of_integral_scalarCurvature_nonpos`,
  `yamabeInvariant_neg_of_integral_scalarCurvature_neg`,
  `yamabeInvariant_eq_zero_of_scalarCurvature_eq_zero`,
  `neg_integral_scalarCurvature_negPart_rpow_le_yamabeInvariant`.
- Uniqueness & rigidity: `sign_yamabeInvariant_of_conformalLaplacian_eq_mul`,
  `yamabeInvariant_eq_const_of_scalarCurvature_nonpos_rescale`,
  `eq_of_mem_conformalClass_of_scalarCurvature_nonpos_of_volume_eq`,
  `laplaceBeltrami_eq_zero_of_compact_tracelessHessian`, `eq_const_of_compact_tracelessHessian`,
  `exists_riemannianIsometry_euclideanSpace_of_closed_tracelessHessian`.
- Sign witnesses: `yamabeInvariant_sphere_pos`, `yamabeInvariant_torus3_eq_zero`,
  `yamabeInvariant_hyperbolic_eq`, `yamabeInvariant_hyperbolic_neg`.
- Orbifold metrics: `OrbifoldRiemannianMetric`, `.pullback`, `.pullback_id`, `.pullback_comp`,
  `.euclidean`, `.halfLineZMod2Euclidean`, `.halfLineSubZMod2Euclidean`.
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric Module PaperLib.Geometry.Riemannian Set TauCeti
  TauCeti.Manifold TauCeti.Yamabe
open scoped ContDiff Manifold NNReal Topology

namespace PaperLib.ConformalGeometry

private theorem mgradient_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, MDifferentiable I 𝓘(ℝ) (f i)) (x : M) :
    mgradient I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mgradient I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : MDifferentiable I 𝓘(ℝ) (fun y ↦ ∑ i ∈ s, f i y) := by
      rw [show (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i from
        funext fun y ↦ (Finset.sum_apply y s f).symm]
      exact fun y ↦ MDifferentiableAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) y
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, mgradient_add hfa hfs, Pi.add_apply,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem continuous_integrable {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_mvfderiv_extChartAt_bddOn_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {c : M} {T : Set M} (hT : IsCompact T) (hTsrc : T ⊆ (extChartAt I c).source) :
    ∃ B > 0, ∀ x ∈ T, ‖d% (extChartAt I c) x‖ ≤ B := by
  classical
  set φ := extChartAt I c
  have hloc : ∀ x₀ ∈ T, ∃ U ∈ 𝓝 x₀, ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ x ∈ U, ‖d% φ x‖ ≤ B₀ := by
    intro x₀ hx₀
    set ψ := extChartAt I x₀
    set e := trivializationAt E (TangentSpace I) x₀
    obtain ⟨C₀, hC₀, hU₁⟩ :=
      eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
    have hcd : ContDiffAt ℝ 1 (φ ∘ ψ.symm) (ψ x₀) := contMDiffAt_iff_contDiffAt.mp <| by
      have hφ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (ψ.symm (ψ x₀)) := by
        rw [ψ.left_inv (mem_extChartAt_source x₀)]
        exact (contMDiffOn_extChartAt (I := I) (x := c)).contMDiffAt
          (by simpa only [extChartAt_source] using
            (isOpen_extChartAt_source c).mem_nhds (hTsrc hx₀))
      exact (hφ_at.comp (ψ x₀) ((contMDiffOn_extChartAt_symm (I := I) x₀).contMDiffAt
        (extChartAt_target_mem_nhds x₀))).of_le (by simp)
    set D₀ : ℝ := ‖fderiv ℝ (φ ∘ ψ.symm) (ψ x₀)‖ + 1
    have hD₀ : 0 < D₀ := by positivity
    have hU₂ : ∀ᶠ x in 𝓝 x₀,
        ‖fderiv ℝ (φ ∘ ψ.symm) (ψ x)‖ < D₀ ∧ DifferentiableAt ℝ (φ ∘ ψ.symm) (ψ x) :=
      (continuousAt_extChartAt x₀).eventually
        (((continuous_norm.continuousAt.comp (hcd.continuousAt_fderiv one_ne_zero)).eventually
          (gt_mem_nhds (lt_add_one _))).and
          ((hcd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero))
    refine ⟨{x | x ∈ (chartAt H x₀).source ∧ ‖e.continuousLinearMapAt ℝ x‖ < C₀ ∧
        ‖fderiv ℝ (φ ∘ ψ.symm) (ψ x)‖ < D₀ ∧ DifferentiableAt ℝ (φ ∘ ψ.symm) (ψ x)},
      Filter.inter_mem (chart_source_mem_nhds H x₀) (hU₁.and hU₂), D₀ * C₀, mul_pos hD₀ hC₀,
      fun x ⟨hxs, hxC, hxD, hxdiff⟩ ↦
        ContinuousLinearMap.opNorm_le_bound _ (mul_pos hD₀ hC₀).le fun v ↦ ?_⟩
    have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
      (I := I) (x := x₀) (y := x) (by simpa only [ψ, extChartAt_source] using hxs) hxdiff
    rw [mvfderiv_apply_eq_mfderiv_apply, DFunLike.congr_fun hmf v,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hxs]
    have h2 := (ContinuousLinearMap.le_opNorm (e.continuousLinearMapAt ℝ x) v).trans
      (mul_le_mul_of_nonneg_right hxC.le (norm_nonneg v))
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hxD.le h2 (norm_nonneg _) hD₀.le)).trans_eq (by ring)
  choose U hU B₀ hB₀ hBbd using hloc
  obtain ⟨t, ht⟩ := hT.elim_nhds_subcover' (fun x hx ↦ U x hx) (fun x hx ↦ hU x hx)
  refine ⟨1 + ∑ p ∈ t, B₀ p.1 p.2,
    by linarith [Finset.sum_nonneg fun p (_ : p ∈ t) ↦ (hB₀ p.1 p.2).le], fun x hx ↦ ?_⟩
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (ht hx)
  exact (hBbd p.1 p.2 x hxp).trans
    (by linarith [Finset.single_le_sum (fun q _ ↦ (hB₀ q.1 q.2).le) hpt])

private theorem exists_contMDiff_infty_close_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {c : M} {T : Set M} (hT : IsCompact T) (hTsrc : T ⊆ (extChartAt I c).source)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 1 v) {η : ℝ} (hη : 0 < η) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ (∀ x ∈ T, |w x - v x| < η) ∧
      ∀ x ∈ T, ‖mgradient I (w - v) x‖ < η := by
  by_cases hTne : T.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hTne; subst hTne
    exact ⟨0, contMDiff_const, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  set φ := extChartAt I c
  obtain ⟨B, hB, hBbd⟩ := norm_mvfderiv_extChartAt_bddOn_compact (I := I) hT hTsrc
  have hK : IsCompact (φ '' T) := hT.image_of_continuousOn ((continuousOn_extChartAt c).mono hTsrc)
  have hKU : φ '' T ⊆ φ.target := by rintro _ ⟨x, hxT, rfl⟩; exact φ.map_source (hTsrc hxT)
  have hf_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 (v ∘ φ.symm) φ.target :=
    hv.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (n := ∞) c).of_le (by simp))
  have hf_cd : ContDiffOn ℝ ((1 : ℕ∞) : ℕ∞ω) (v ∘ φ.symm) φ.target := by
    simpa only [WithTop.coe_one] using contMDiffOn_iff_contDiffOn.mp hf_cm
  obtain ⟨g, L, hL, hLU, hg, hlim⟩ :=
    hf_cd.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv
      (isOpen_extChartAt_target c) hK hKU
  set η_d : ℝ := η / (B + 1); have hη_d : 0 < η_d := by positivity
  obtain ⟨k, hk0, hk1⟩ :=
    ((Metric.tendstoUniformlyOn_iff.mp (hlim 0 (by simp)) η hη).and
      (Metric.tendstoUniformlyOn_iff.mp (hlim 1 le_rfl) η_d hη_d)).exists
  have hgk_sm : ContDiff ℝ (∞ : ℕ∞ω) (g k) := (hg k).1.of_le (by simp)
  obtain ⟨w, hw_sm, -, -, hw_symm⟩ := exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := c)
    hgk_sm (hL.of_isClosed_subset (isClosed_tsupport _) (hg k).2) ((hg k).2.trans hLU)
  refine ⟨w, hw_sm, fun x hxT ↦ ?_, fun x hxT ↦ ?_⟩
  · have hxφ := hTsrc hxT
    have hw_x : w x = g k (φ x) := by
      have h1 := hw_symm (φ x) (φ.map_source hxφ); rwa [φ.left_inv hxφ] at h1
    rw [hw_x, ← Real.dist_eq, dist_comm, show v x = (v ∘ φ.symm) (φ x) by simp [φ.left_inv hxφ]]
    have h0 := hk0 (φ x) (mem_image_of_mem φ hxT); rw [dist_eq_norm] at h0
    have hle : ‖(iteratedFDeriv ℝ 0 (v ∘ φ.symm) (φ x) -
        iteratedFDeriv ℝ 0 (g k) (φ x)) Fin.elim0‖ ≤
        ‖iteratedFDeriv ℝ 0 (v ∘ φ.symm) (φ x) - iteratedFDeriv ℝ 0 (g k) (φ x)‖ := by
      simpa using (iteratedFDeriv ℝ 0 (v ∘ φ.symm) (φ x) -
        iteratedFDeriv ℝ 0 (g k) (φ x)).le_opNorm Fin.elim0
    simpa [Real.dist_eq, iteratedFDeriv_zero_apply] using hle.trans_lt h0
  · have hxφ := hTsrc hxT
    have hw_ev : (w ∘ φ.symm) =ᶠ[𝓝 (φ x)] g k :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target c).mem_nhds (φ.map_source hxφ)) hw_symm
    have hdiff_w : DifferentiableAt ℝ (w ∘ φ.symm) (φ x) :=
      (hgk_sm.differentiable (by simp) (φ x)).congr_of_eventuallyEq hw_ev
    have hdiff_v : DifferentiableAt ℝ (v ∘ φ.symm) (φ x) :=
      (hf_cd.differentiableOn (by simp)).differentiableAt
        ((isOpen_extChartAt_target c).mem_nhds (φ.map_source hxφ))
    have hdiff_wv : DifferentiableAt ℝ ((w - v) ∘ (extChartAt I c).symm) (extChartAt I c x) :=
      hdiff_w.sub hdiff_v
    have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := c) (y := x)
      hxφ hdiff_wv
    have hbound : ‖d% (w - v) x‖ ≤ ‖fderiv ℝ ((w - v) ∘ φ.symm) (φ x)‖ * ‖d% φ x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ by
        have hcongr : d% (w - v) x ξ = fderiv ℝ ((w - v) ∘ φ.symm) (φ x) (d% φ x ξ) :=
          (mvfderiv_apply_eq_mfderiv_apply (w - v) x ξ).trans ((DFunLike.congr_fun hmf ξ).trans
            (congrArg (fderiv ℝ ((w - v) ∘ φ.symm) (φ x))
              (mvfderiv_apply_eq_mfderiv_apply φ x ξ).symm))
        have hstep1 : ‖fderiv ℝ ((w - v) ∘ φ.symm) (φ x) (d% φ x ξ)‖ ≤
            ‖fderiv ℝ ((w - v) ∘ φ.symm) (φ x)‖ * ‖d% φ x ξ‖ := ContinuousLinearMap.le_opNorm _ _
        have hstep2 : ‖d% φ x ξ‖ ≤ ‖d% φ x‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        rw [hcongr]
        exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (norm_nonneg _))).trans_eq
          (mul_assoc _ _ _).symm
    have hfd_bd : ‖fderiv ℝ ((w - v) ∘ φ.symm) (φ x)‖ ≤ η_d := by
      change ‖fderiv ℝ ((w ∘ φ.symm) - (v ∘ φ.symm)) (φ x)‖ ≤ η_d
      rw [fderiv_sub hdiff_w hdiff_v, hw_ev.fderiv_eq]
      have h1 := hk1 (φ x) (mem_image_of_mem φ hxT); rw [dist_eq_norm] at h1
      refine ContinuousLinearMap.opNorm_le_bound _ hη_d.le fun u ↦ ?_
      have hle : ‖(iteratedFDeriv ℝ 1 (v ∘ φ.symm) (φ x) -
          iteratedFDeriv ℝ 1 (g k) (φ x)) (fun _ ↦ u)‖ ≤
          ‖iteratedFDeriv ℝ 1 (v ∘ φ.symm) (φ x) - iteratedFDeriv ℝ 1 (g k) (φ x)‖ * ‖u‖ := by
        simpa using (iteratedFDeriv ℝ 1 (v ∘ φ.symm) (φ x) -
          iteratedFDeriv ℝ 1 (g k) (φ x)).le_opNorm (fun _ ↦ u)
      rw [sub_apply, norm_sub_rev]
      simpa [iteratedFDeriv_one_apply] using
        hle.trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg u))
    rw [norm_mgradient_eq_norm_mvfderiv]
    refine (hbound.trans (mul_le_mul hfd_bd (hBbd x hxT) (norm_nonneg _) hη_d.le)).trans_lt ?_
    rw [show η_d * B = η * (B / (B + 1)) by dsimp [η_d]; ring]
    exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hη).trans_eq
      (mul_one η)

private theorem exists_contMDiff_infty_close_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [Nonempty M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 1 v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ (∀ x, |w x - v x| < δ) ∧
      ∀ x, ‖mgradient I (w - v) x‖ < δ := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  choose U hU hUfin using fun x : M ↦ ρ.locallyFinite x
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ ↦ hU x
  let J : Finset M := t.biUnion fun x ↦ (hUfin x).toFinset
  have hsum_one (x : M) : ∑ c ∈ J, ρ c x = 1 := by
    rw [← ρ.sum_eq_one (mem_univ x), finsum_eq_sum_of_support_subset]
    intro c hc; by_contra hcJ
    obtain ⟨y, hyt, hyU⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact hcJ (Finset.mem_biUnion.mpr ⟨y, hyt, (hUfin y).mem_toFinset.mpr ⟨x, hc, hyU⟩⟩)
  have hc_bd (c : M) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, ‖mgradient I (ρ c) x‖ ≤ B := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm_mgradient ((ρ c).contMDiff.of_le (by simp))).continuousOn
    exact ⟨‖mgradient I (ρ c) x₀‖, norm_nonneg _, fun x ↦ hx₀ (mem_univ x)⟩
  choose B hB0 hB using hc_bd
  set Mρ : ℝ := 1 + ∑ c ∈ J, B c
  have hMρ : 0 < Mρ := by linarith [Finset.sum_nonneg fun c (_ : c ∈ J) ↦ hB0 c]
  have hMρ_bd (c : M) (hcJ : c ∈ J) (x : M) : ‖mgradient I (ρ c) x‖ ≤ Mρ :=
    (hB c x).trans (by linarith [Finset.single_le_sum (fun d _ ↦ hB0 d) hcJ])
  set η : ℝ := δ / ((J.card + 1 : ℝ) * (Mρ + 2)); have hη : 0 < η := by positivity
  choose w_c hw_sm hw_val hw_grad using fun c (_ : c ∈ J) ↦
    exists_contMDiff_infty_close_on_compact (I := I) (isClosed_tsupport (ρ c)).isCompact
      (by rw [extChartAt_source]; exact hρ c) hv hη
  let w_ext (c : M) : M → ℝ := if hc : c ∈ J then w_c c hc else 0
  have hw_ext_cm (c : M) : ContMDiff I 𝓘(ℝ) ∞ (w_ext c) := by
    by_cases hc : c ∈ J
    · simp only [w_ext, hc, ↓reduceDIte]; exact hw_sm c hc
    · simp only [w_ext, hc, ↓reduceDIte]; exact contMDiff_const
  let w : M → ℝ := fun x ↦ ∑ c ∈ J, ρ c x * w_ext c x
  have hsub_eq (x : M) : (w - v) x = ∑ c ∈ J, ρ c x * (w_ext c x - v x) := by
    simp only [Pi.sub_apply, w, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum_one x, one_mul]
  refine ⟨w, ContMDiff.sum fun c _ ↦ (ρ c).contMDiff.mul (hw_ext_cm c), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← Pi.sub_apply, hsub_eq]
    have hsum_bd : ∑ c ∈ J, |ρ c x * (w_ext c x - v x)| ≤ ∑ c ∈ J, ρ c x * η :=
      Finset.sum_le_sum fun c hc ↦ by
        rw [abs_mul, abs_of_nonneg (ρ.nonneg c x)]
        by_cases h0 : ρ c x = 0
        · simp [h0]
        · simp only [w_ext, hc, ↓reduceDIte]
          exact mul_le_mul_of_nonneg_left (hw_val c hc x (subset_tsupport _ h0)).le (ρ.nonneg c x)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (hsum_bd.trans_lt ?_)
    rw [← Finset.sum_mul, hsum_one x, one_mul]
    exact div_lt_self hδ (by nlinarith [show (0 : ℝ) ≤ J.card from Nat.cast_nonneg _])
  · have hf_md : ∀ c ∈ J, MDifferentiable I 𝓘(ℝ) (fun y ↦ ρ c y * (w_ext c y - v y)) := fun c _ ↦
      (((ρ c).contMDiff.of_le (by simp)).mul
        (((hw_ext_cm c).of_le (by simp)).sub hv)).mdifferentiable one_ne_zero
    rw [show (w - v) = fun y ↦ ∑ c ∈ J, ρ c y * (w_ext c y - v y) from funext hsub_eq,
      mgradient_finset_sum (I := I) J _ hf_md x]
    have hterm_bd (c : M) (hc : c ∈ J) :
        ‖mgradient I (fun y ↦ ρ c y * (w_ext c y - v y)) x‖ ≤ (1 + Mρ) * η := by
      by_cases hxT : x ∈ tsupport (ρ c)
      · have hmul := congrFun (mgradient_mul (I := I)
          (((ρ c).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((((hw_ext_cm c).of_le (by simp)).sub hv).mdifferentiable one_ne_zero)) x
        change mgradient I (fun y ↦ ρ c y * (w_ext c y - v y)) x =
          ρ c x • mgradient I (w_ext c - v) x + (w_ext c x - v x) • mgradient I (ρ c) x at hmul
        simp only [w_ext, hc, ↓reduceDIte] at hmul ⊢
        rw [hmul]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (ρ.nonneg c x), Real.norm_eq_abs, add_mul,
          one_mul, mul_comm Mρ η]
        have := mul_le_mul (ρ.le_one c x) (hw_grad c hc x hxT).le (norm_nonneg _) zero_le_one
        have := mul_le_mul (hw_val c hc x hxT).le (hMρ_bd c hc x) (norm_nonneg _) hη.le
        linarith
      · have hz : (fun y ↦ ρ c y * (w_ext c y - v y)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (ρ c)).isOpen_compl.mem_nhds hxT] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        rw [mgradient_eq_zero_iff.2 (hz.mvfderiv_eq.trans mvfderiv_zero), norm_zero]; positivity
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hterm_bd).trans_lt ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hden_pos : (0 : ℝ) < (J.card + 1 : ℝ) * (Mρ + 2) := by positivity
    have h1 : (J.card : ℝ) * ((1 + Mρ) * η) < (J.card + 1 : ℝ) * ((Mρ + 2) * η) := by
      have : (1 + Mρ) * η < (Mρ + 2) * η := mul_lt_mul_of_pos_right (by linarith) hη
      nlinarith [show (0 : ℝ) ≤ J.card from Nat.cast_nonneg _,
        show 0 ≤ (1 + Mρ) * η by positivity]
    exact h1.trans_eq (by dsimp [η]; field_simp [hden_pos.ne'])

section YamabeInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **conformal Yamabe invariant** of a closed Riemannian manifold `(M, g)`: the infimum of
the Yamabe quotient `Q_g(u)` over all nonzero `C¹` functions `u : M → ℝ`. -/
def yamabeInvariant : ℝ :=
  sInf (yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) 1 u ∧ u ≠ 0})

/-- Unfolding lemma for `PaperLib.ConformalGeometry.yamabeInvariant`. -/
theorem yamabeInvariant_def :
    yamabeInvariant I M =
      sInf (yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) 1 u ∧ u ≠ 0}) := by
  rw [yamabeInvariant]

variable {I M}

/-- In dimension `n > 2`, the Yamabe invariant bounds the Yamabe quotient of every nonzero `C¹`
function from below. -/
theorem yamabeInvariant_le_yamabeQuotient (hn : 2 < finrank ℝ E) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hu0 : u ≠ 0) :
    yamabeInvariant I M ≤ yamabeQuotient I u := by
  rw [yamabeInvariant_def]
  exact csInf_le (bddBelow_image_yamabeQuotient hn) ⟨u, ⟨hu, hu0⟩, rfl⟩

/-- On a nonempty closed manifold, any lower bound for the Yamabe quotient on all nonzero `C¹`
functions is a lower bound for the Yamabe invariant. -/
theorem le_yamabeInvariant_of_forall_le [Nonempty M] {c : ℝ}
    (hc : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u → u ≠ 0 → c ≤ yamabeQuotient I u) :
    c ≤ yamabeInvariant I M := by
  rw [yamabeInvariant_def]
  exact le_csInf ⟨_, ⟨fun _ ↦ (1 : ℝ),
    ⟨contMDiff_const, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary M))⟩, rfl⟩⟩
    fun _ ⟨u, ⟨hu, hu0⟩, huq⟩ ↦ huq ▸ hc u hu hu0

section Regularization

private theorem exists_pos_contMDiff_one_yamabeQuotient_lt [Nonempty M] (hn : 2 < finrank ℝ E)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hu0 : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) 1 v ∧ (∀ x, 0 < v x) ∧
      yamabeQuotient I v < yamabeQuotient I u + ε := by
  let μ := riemannianVolume I M
  let _ : μ.IsOpenPosMeasure := TauCeti.isOpenPosMeasure_riemannianVolume
  set p := criticalExponent (finrank ℝ E)
  set a := conformalCoefficient (finrank ℝ E)
  set S := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  have hp : 0 < p := criticalExponent_pos hn
  have ha : 0 < a := conformalCoefficient_pos hn
  have hS : Continuous S :=
    (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
  set Nu := ∫ x, (a * ‖mgradient I u x‖ ^ 2 + S x * u x ^ 2) ∂μ
  set Du := ∫ x, |u x| ^ p ∂μ
  have hDu : 0 < Du := TauCeti.integral_abs_rpow_pos hu.continuous hu0 hp
  set v : ℝ → M → ℝ := fun δ x ↦ Real.sqrt (u x ^ 2 + δ ^ 2)
  have hv_pos (δ : ℝ) (hδ : δ ≠ 0) (x : M) : 0 < v δ x :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hδ))
  have hv_cm (δ : ℝ) (hδ : δ ≠ 0) : ContMDiff I 𝓘(ℝ) 1 (v δ) := fun x ↦
    (Real.contDiffAt_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_iff.mpr hδ)).ne').contMDiffAt.comp x (((hu x).pow 2).add contMDiffAt_const)
  have hnum_le (δ : ℝ) (hδ : δ ≠ 0) :
      ∫ x, (a * ‖mgradient I (v δ) x‖ ^ 2 + S x * v δ x ^ 2) ∂μ ≤ Nu + δ ^ 2 * ∫ x, S x ∂μ := by
    have hgrad_le (x : M) : ‖mgradient I (v δ) x‖ ^ 2 ≤ ‖mgradient I u x‖ ^ 2 := by
      have hd_rt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + δ ^ 2)) (u x / v δ x) (u x) := by
        refine ((Real.hasDerivAt_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_iff.mpr hδ)).ne').comp (u x)
          (by simpa using (hasDerivAt_pow 2 (u x)).add_const (δ ^ 2))).congr_deriv ?_
        have hvpos := hv_pos δ hδ x; field_simp [hvpos.ne']; rfl
      change ‖mgradient I ((fun t : ℝ ↦ Real.sqrt (t ^ 2 + δ ^ 2)) ∘ u) x‖ ^ 2 ≤
        ‖mgradient I u x‖ ^ 2
      rw [mgradient_comp_hasDerivAt hd_rt ((hu x).mdifferentiableAt one_ne_zero),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
    have hi2 : Integrable (fun x ↦ a * ‖mgradient I u x‖ ^ 2 + S x * u x ^ 2) μ :=
      continuous_integrable ((continuous_const.mul (continuous_norm_sq_mgradient hu)).add
        (hS.mul (hu.continuous.pow 2)))
    have hi3 : Integrable (fun x ↦ δ ^ 2 * S x) μ := continuous_integrable (continuous_const.mul hS)
    refine (integral_mono (continuous_integrable ((continuous_const.mul
      (continuous_norm_sq_mgradient (hv_cm δ hδ))).add (hS.mul ((hv_cm δ hδ).continuous.pow 2))))
      (hi2.add hi3) fun x ↦ ?_).trans_eq
      (by dsimp only [Pi.add_apply]; rw [integral_add hi2 hi3, integral_const_mul])
    have := Real.sq_sqrt (show 0 ≤ u x ^ 2 + δ ^ 2 by positivity)
    change a * ‖mgradient I (v δ) x‖ ^ 2 + S x * (v δ x) ^ 2 ≤ _
    rw [show (v δ x) ^ 2 = u x ^ 2 + δ ^ 2 from this]
    dsimp only [Pi.add_apply]; nlinarith [ha.le, hgrad_le x]
  obtain ⟨xM, -, hxM⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.abs.continuousOn
  have hden_lim : Tendsto (fun δ : ℝ ↦ ∫ x, |v δ x| ^ p ∂μ) (𝓝 0) (𝓝 Du) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.sqrt (|u xM| ^ 2 + 1) ^ p)
      (Eventually.of_forall fun δ ↦ (((hu.continuous.pow 2).add
        continuous_const).sqrt.abs.rpow_const (fun _ ↦ Or.inr hp.le)).aestronglyMeasurable)
      ?_ (continuous_integrable continuous_const) (Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with δ hδ
      refine Eventually.of_forall fun x ↦ ?_
      have hsq_le : u x ^ 2 + δ ^ 2 ≤ |u xM| ^ 2 + 1 := by
        have hx1 : |u x| ≤ |u xM| := hxM (mem_univ x)
        have hδ1 : |δ| ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hδ
        have := sq_le_sq' (by linarith [abs_nonneg (u x)]) hx1
        have := sq_le_sq' (by linarith [abs_nonneg δ]) hδ1
        simp only [sq_abs, one_pow] at *; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hsq_le) hp.le
    · have hinner : Tendsto (fun δ : ℝ ↦ u x ^ 2 + δ ^ 2) (𝓝 0) (𝓝 (u x ^ 2)) := by
        simpa only [zero_pow two_ne_zero, add_zero] using (tendsto_const_nhds (x := u x ^ 2)).add
          ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
      have hsqrt : Tendsto (fun δ : ℝ ↦ |v δ x|) (𝓝 0) (𝓝 |u x|) := by
        have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hinner
        simp only [Function.comp_def, Real.sqrt_sq_eq_abs] at h1
        exact h1.congr fun δ ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm
      exact (continuous_id.rpow_const (fun _ ↦ Or.inr hp.le) |>.continuousAt).tendsto.comp hsqrt
  have hQ_lim : Tendsto (fun δ : ℝ ↦ (Nu + δ ^ 2 * ∫ x, S x ∂μ) / (∫ x, |v δ x| ^ p ∂μ) ^ (2 / p))
      (𝓝 0) (𝓝 (Nu / Du ^ (2 / p))) := by
    have hnum_lim0 : Tendsto (fun δ : ℝ ↦ Nu + δ ^ 2 * ∫ x, S x ∂μ) (𝓝 0) (𝓝 Nu) := by
      simpa only [zero_pow two_ne_zero, zero_mul, add_zero] using (tendsto_const_nhds (x := Nu)).add
        ((((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto).mul
          (tendsto_const_nhds (x := ∫ x, S x ∂μ)))
    exact hnum_lim0.div (hden_lim.rpow_const (Or.inl hDu.ne')) (Real.rpow_pos_of_pos hDu _).ne'
  have hQ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (Nu + δ ^ 2 * ∫ x, S x ∂μ) / (∫ x, |v δ x| ^ p ∂μ) ^ (2 / p) < yamabeQuotient I u + ε := by
    rw [yamabeQuotient_def]
    exact (hQ_lim.mono_left nhdsWithin_le_nhds).eventually_lt_const (lt_add_of_pos_right _ hε)
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := (hQ_ev.and self_mem_nhdsWithin).exists
  have hδ0 : δ ≠ 0 := ne_of_gt hδ_pos
  have hDv : 0 < (∫ x, |v δ x| ^ p ∂μ) ^ (2 / p) := Real.rpow_pos_of_pos
    (TauCeti.integral_abs_rpow_pos (hv_cm δ hδ0).continuous
      (fun h ↦ (hv_pos δ hδ0 (Classical.arbitrary M)).ne' (congrFun h _)) hp) _
  refine ⟨v δ, hv_cm δ hδ0, hv_pos δ hδ0, ?_⟩
  rw [yamabeQuotient_def]
  exact (div_le_div_of_nonneg_right (hnum_le δ hδ0) hDv.le).trans_lt hδ_lt

theorem sInf_yamabeQuotient_eq_sInf_smooth_pos [Nonempty M] [I.Boundaryless]
    (hn : 2 < finrank ℝ E) :
    yamabeInvariant I M =
      sInf (yamabeQuotient I '' {w : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ w ∧ ∀ x, 0 < w x}) := by
  let μ := riemannianVolume I M
  let _ : μ.IsOpenPosMeasure := TauCeti.isOpenPosMeasure_riemannianVolume
  set S_sm := yamabeQuotient I '' {w : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ w ∧ ∀ x, 0 < w x}
  have hsub : S_sm ⊆ yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) 1 u ∧ u ≠ 0} := by
    rintro _ ⟨w, ⟨hw, hw_pos⟩, rfl⟩
    exact ⟨w, ⟨hw.of_le (by simp), fun h ↦ (hw_pos (Classical.arbitrary M)).ne' (congrFun h _)⟩,
      rfl⟩
  refine le_antisymm (csInf_le_csInf (bddBelow_image_yamabeQuotient hn)
    ⟨_, ⟨fun _ ↦ 1, ⟨contMDiff_const, fun _ ↦ one_pos⟩, rfl⟩⟩ hsub) ?_
  rw [yamabeInvariant_def]
  refine le_csInf ⟨_, ⟨fun _ ↦ 1,
      ⟨contMDiff_const, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary M))⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hv_pos, hv_lt⟩ :=
    exists_pos_contMDiff_one_yamabeQuotient_lt hn hu hu0 (half_pos hε)
  choose w hw_cm hw_val hw_grad using fun k : ℕ ↦
    exists_contMDiff_infty_close_one hv (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hv.continuous.continuousOn
  obtain ⟨xM, -, hxM⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hv.continuous.abs.continuousOn
  obtain ⟨xg, -, hxg⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_norm_mgradient hv).continuousOn
  set S := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  have hS : Continuous S :=
    (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
  obtain ⟨xs, -, hxs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS.abs.continuousOn
  set Mv := |v xM|; set Mg := ‖mgradient I v xg‖; set Ms := |S xs|
  set p := criticalExponent (finrank ℝ E); set a := conformalCoefficient (finrank ℝ E)
  have hp : 0 < p := criticalExponent_pos hn; have ha : 0 < a := conformalCoefficient_pos hn
  have hw_grad_eq (k : ℕ) (x : M) :
      mgradient I (w k) x = mgradient I (w k - v) x + mgradient I v x := by
    conv_lhs =>
      rw [show w k = (w k - v) + v by ext y; simp, mgradient_add ((((hw_cm k).of_le
        (by simp)).mdifferentiable one_ne_zero).sub (hv.mdifferentiable one_ne_zero))
        (hv.mdifferentiable one_ne_zero), Pi.add_apply]
  have hw_le (k : ℕ) (x : M) : |w k x| ≤ Mv + 1 := by
    have := (hw_val k x).trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
    have hxM' : |v x| ≤ Mv := hxM (mem_univ x)
    rw [← sub_add_cancel (w k x) (v x)]
    exact (abs_add_le _ _).trans (by linarith)
  have hwg_le (k : ℕ) (x : M) : ‖mgradient I (w k) x‖ ≤ Mg + 1 := by
    have := (hw_grad k x).trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
    have hxg' : ‖mgradient I v x‖ ≤ Mg := hxg (mem_univ x)
    rw [hw_grad_eq k x]; exact (norm_add_le _ _).trans (by linarith)
  have htail {g : ℕ → ℝ} (hg : ∀ k, g k < 1 / ((k : ℝ) + 1)) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ k in atTop, g k < r := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ (hg k).trans ((one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN)⟩
  have hw_tendsto (x : M) : Tendsto (fun k ↦ w k x) atTop (𝓝 (v x)) :=
    Metric.tendsto_nhds.mpr fun r hr ↦ (htail (fun k ↦ hw_val k x) hr).mono fun k hk ↦ by
      rwa [Real.dist_eq]
  have hnum_lim : Tendsto (fun k ↦ ∫ x, (a * ‖mgradient I (w k) x‖ ^ 2 + S x * w k x ^ 2) ∂μ)
      atTop (𝓝 (∫ x, (a * ‖mgradient I v x‖ ^ 2 + S x * v x ^ 2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ a * (Mg + 1) ^ 2 + Ms * (Mv + 1) ^ 2)
      (fun k ↦ ((continuous_const.mul (continuous_norm_sq_mgradient ((hw_cm k).of_le
        (by simp)))).add (hS.mul ((hw_cm k).continuous.pow 2))).aestronglyMeasurable)
      (continuous_integrable continuous_const) (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (by positivity)]; gcongr; exact hwg_le k x
        · rw [abs_mul, abs_pow]; exact mul_le_mul (hxs (mem_univ x))
            (pow_le_pow_left₀ (abs_nonneg _) (hw_le k x) 2) (by positivity) (abs_nonneg _))
      (Eventually.of_forall fun x ↦ ?_)
    have h2 : Tendsto (fun k ↦ ‖mgradient I (w k) x‖) atTop (𝓝 ‖mgradient I v x‖) :=
      Metric.tendsto_nhds.mpr fun r hr ↦ (htail (fun k ↦ hw_grad k x) hr).mono fun k hk ↦ by
        rw [Real.dist_eq, hw_grad_eq k x]
        have := abs_norm_sub_norm_le (mgradient I (w k - v) x + mgradient I v x) (mgradient I v x)
        rw [add_sub_cancel_right] at this; exact this.trans_lt hk
    exact (tendsto_const_nhds.mul (h2.pow 2)).add (tendsto_const_nhds.mul ((hw_tendsto x).pow 2))
  have hden_lim : Tendsto (fun k ↦ ∫ x, |w k x| ^ p ∂μ) atTop (𝓝 (∫ x, |v x| ^ p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (Mv + 1) ^ p)
      (fun k ↦ ((hw_cm k).continuous.abs.rpow_const (fun _ ↦ Or.inr hp.le)).aestronglyMeasurable)
      (continuous_integrable continuous_const) (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hw_le k x) hp.le)
      (Eventually.of_forall fun x ↦ (hw_tendsto x).abs.rpow_const (Or.inr hp.le))
  have hDv : 0 < ∫ x, |v x| ^ p ∂μ := TauCeti.integral_abs_rpow_pos hv.continuous
    (fun h ↦ (hv_pos (Classical.arbitrary M)).ne' (congrFun h _)) hp
  have hQ_lim : Tendsto (fun k ↦ yamabeQuotient I (w k)) atTop (𝓝 (yamabeQuotient I v)) := by
    simp_rw [yamabeQuotient_def]
    exact hnum_lim.div (hden_lim.rpow_const (Or.inl hDv.ne')) (Real.rpow_pos_of_pos hDv _).ne'
  have hpos_ev : ∀ᶠ k in atTop, ∀ x, 0 < w k x := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hv_pos xm)
    exact eventually_atTop.mpr ⟨N, fun k hk x ↦ by
      have hdist := (hw_val k x).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN)
      have hxm' : v xm ≤ v x := hxm (mem_univ x)
      linarith [(abs_lt.mp hdist).1, hxm']⟩
  obtain ⟨k, hk_pos, hk_lt⟩ := (hpos_ev.and (hQ_lim.eventually_lt_const
    (show yamabeQuotient I v < yamabeQuotient I u + ε by linarith))).exists
  exact (csInf_le ((bddBelow_image_yamabeQuotient hn).mono hsub)
    ⟨w k, ⟨hw_cm k, hk_pos⟩, rfl⟩).trans hk_lt.le

end Regularization

/-- **Aubin's upper bound** on the Yamabe invariant: on every nonempty closed Riemannian manifold of
dimension `n > 2`, `Y(M, [g]) ≤ Y(S^n)` (`sphereYamabeConstant n`). -/
theorem yamabeInvariant_le_sphereYamabeConstant [I.Boundaryless] [Nonempty M]
    (hn : 2 < finrank ℝ E) :
    yamabeInvariant I M ≤ sphereYamabeConstant (finrank ℝ E) := by
  refine le_sphereYamabeConstant_of_forall_le_yamabeQuotient (I := I) (M := M) hn
    fun u hu _ _ hpos ↦ ?_
  have hp : 0 < criticalExponent (finrank ℝ E) := criticalExponent_pos hn
  exact yamabeInvariant_le_yamabeQuotient hn (hu.of_le (by simp))
    fun h ↦ by simp [h, hp.ne'] at hpos

/-- Lower bound on the Yamabe invariant in terms of the `L^{n/2}` norm of the negative part of
the scalar curvature. -/
theorem neg_integral_scalarCurvature_negPart_rpow_le_yamabeInvariant [Nonempty M]
    (hn : 2 < finrank ℝ E) :
    -(∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)⁻ ^
        ((finrank ℝ E : ℝ) / 2) ∂riemannianVolume I M) ^ (2 / (finrank ℝ E : ℝ)) ≤
      yamabeInvariant I M :=
  le_yamabeInvariant_of_forall_le fun _ hu _ ↦
    neg_integral_scalarCurvature_negPart_rpow_le_yamabeQuotient hn hu

/-- If a closed Riemannian manifold of dimension `n > 2` has strictly positive scalar curvature,
then its Yamabe invariant is strictly positive. -/
theorem yamabeInvariant_pos_of_scalarCurvature_pos [I.Boundaryless] [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hS : ∀ x, 0 < (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    0 < yamabeInvariant I M :=
  let ⟨_, hC, hbd⟩ := exists_pos_le_yamabeQuotient_of_scalarCurvature_pos hn hS
  hC.trans_le (le_yamabeInvariant_of_forall_le hbd)

/-- If a closed Riemannian manifold has nonnegative scalar curvature, then its Yamabe invariant
is nonnegative. -/
theorem yamabeInvariant_nonneg_of_scalarCurvature_nonneg [Nonempty M]
    (hS : ∀ x, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    0 ≤ yamabeInvariant I M :=
  le_yamabeInvariant_of_forall_le fun u _ _ ↦ yamabeQuotient_nonneg_of_scalarCurvature_nonneg u hS

/-- If the total scalar curvature of a closed Riemannian manifold of dimension `n > 2` is
nonpositive, then its Yamabe invariant is nonpositive. -/
theorem yamabeInvariant_nonpos_of_integral_scalarCurvature_nonpos [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hS : ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
        ∂riemannianVolume I M ≤ 0) :
    yamabeInvariant I M ≤ 0 := by
  refine (yamabeInvariant_le_yamabeQuotient hn contMDiff_const
    (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary M)))).trans ?_
  rw [yamabeQuotient_one]
  exact div_nonpos_of_nonpos_of_nonneg hS (Real.rpow_nonneg riemannianTotalVolume_nonneg _)

/-- If the total scalar curvature of a closed Riemannian manifold of dimension `n > 2` is
strictly negative, then its Yamabe invariant is strictly negative. -/
theorem yamabeInvariant_neg_of_integral_scalarCurvature_neg [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hS : ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
        ∂riemannianVolume I M < 0) :
    yamabeInvariant I M < 0 := by
  refine (yamabeInvariant_le_yamabeQuotient hn contMDiff_const
    (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary M)))).trans_lt ?_
  rw [yamabeQuotient_one]
  exact div_neg_of_neg_of_pos hS (Real.rpow_pos_of_pos riemannianTotalVolume_pos _)

/-- A scalar-flat closed Riemannian manifold of dimension `n > 2` has vanishing Yamabe
invariant. -/
theorem yamabeInvariant_eq_zero_of_scalarCurvature_eq_zero [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hS : ∀ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = 0) :
    yamabeInvariant I M = 0 :=
  le_antisymm (yamabeInvariant_nonpos_of_integral_scalarCurvature_nonpos hn (by simp [hS]))
    (yamabeInvariant_nonneg_of_scalarCurvature_nonneg fun x ↦ (hS x).ge)

/-- For a closed Riemannian manifold of dimension `n > 2` with constant nonpositive scalar
curvature `S ≡ c ≤ 0`, the Yamabe invariant equals `c * Vol(M, g)^(2/n)`. -/
theorem yamabeInvariant_eq_of_scalarCurvature_eq_nonpos [Nonempty M] (hn : 2 < finrank ℝ E)
    {c : ℝ} (hc : c ≤ 0)
    (hS : ∀ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = c) :
    yamabeInvariant I M = c * riemannianTotalVolume I M ^ (2 / (finrank ℝ E : ℝ)) := by
  set n : ℝ := (finrank ℝ E : ℝ); set V : ℝ := riemannianTotalVolume I M
  have hn_pos : 0 < n := by positivity
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  refine le_antisymm ?_ ?_
  · refine (yamabeInvariant_le_yamabeQuotient hn contMDiff_const
      (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary M)))).trans_eq ?_
    rw [yamabeQuotient_one]; simp_rw [hS]
    rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, mul_comm _ c]
    change c * V / V ^ (2 / criticalExponent (finrank ℝ E)) = c * V ^ (2 / n)
    rw [two_div_criticalExponent, mul_div_assoc]
    congr 1
    calc V / V ^ ((n - 2) / n) = V ^ (1 : ℝ) / V ^ ((n - 2) / n) := by rw [Real.rpow_one]
      _ = V ^ (1 - (n - 2) / n) := (Real.rpow_sub hV_pos _ _).symm
      _ = V ^ (2 / n) := by congr 1; field_simp [hn_pos.ne']; ring
  · refine le_trans ?_ (neg_integral_scalarCurvature_negPart_rpow_le_yamabeInvariant hn)
    have hneg : ∀ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)⁻ = -c :=
      fun x ↦ by simp [hS x, hc]
    simp_rw [hneg]
    rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, mul_comm V _]
    change c * V ^ (2 / n) ≤ -(((-c) ^ (n / 2) * V) ^ (2 / n))
    rw [Real.mul_rpow (Real.rpow_nonneg (neg_nonneg.mpr hc) _) hV_pos.le,
      ← Real.rpow_mul (neg_nonneg.mpr hc), show (n / 2) * (2 / n) = 1 by field_simp [hn_pos.ne'],
      Real.rpow_one, neg_mul_eq_neg_mul, neg_neg]

end YamabeInvariant

private theorem riemannianBundle_eq_of_inner_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (rb₁ rb₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
    (h : ∀ x v w, rb₁.g.inner x v w = rb₂.g.inner x v w) : rb₁ = rb₂ := by
  rcases rb₁ with ⟨⟨i₁, _, _, _, _⟩⟩; rcases rb₂ with ⟨⟨i₂, _, _, _, _⟩⟩
  have hi : i₁ = i₂ := by funext x; ext v w; exact h x v w
  subst hi; rfl

private theorem riemannianBundle_g_eq_of_inner_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (rb₁ rb₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
    (h : ∀ x v w, rb₁.g.inner x v w = rb₂.g.inner x v w) :
    @RiemannianBundle.g M (fun x : M ↦ TangentSpace I x) _ _ _ rb₁ =
      @RiemannianBundle.g M (fun x : M ↦ TangentSpace I x) _ _ _ rb₂ := by
  have h1 := riemannianBundle_eq_of_inner_eq rb₁ rb₂ h; subst h1; rfl

section ConformalAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- **Conformal invariance of the Yamabe invariant**: conformally equivalent smooth Riemannian
metrics on a closed manifold of dimension `n > 2` have equal Yamabe invariants. -/
theorem yamabeInvariant_eq_of_mem_conformalClass [Nonempty M] (hn : 2 < finrank ℝ E)
    {g g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg' : g' ∈ g.conformalClass) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
     let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
       IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
     yamabeInvariant I M) =
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
       IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
     yamabeInvariant I M) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [sInf_yamabeQuotient_eq_sInf_smooth_pos hn]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [sInf_yamabeQuotient_eq_sInf_smooth_pos hn]
  exact congrArg sInf (TauCeti.Yamabe.image_yamabeQuotient_eq_of_mem_conformalClass (by omega) hg')

private theorem sign_yamabeInvariant_of_metric_conformalLaplacian [Nonempty M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : 2 < finrank ℝ E) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {c : ℝ}
    (h : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ∀ x, conformalLaplacian I u x = c * u x) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    SignType.sign (yamabeInvariant I M) = SignType.sign c := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  change SignType.sign (yamabeInvariant I M) = SignType.sign c
  have hu0 : u ≠ 0 := fun h0 ↦ (hu_pos (Classical.arbitrary M)).ne' (congrFun h0 _)
  have hq : SignType.sign (yamabeQuotient I u) = SignType.sign c :=
    TauCeti.Yamabe.sign_yamabeQuotient_of_conformalLaplacian_eq_mul hn (hu.of_le (by simp)) hu0 h
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [sign_neg ((yamabeInvariant_le_yamabeQuotient hn (hu.of_le (by simp)) hu0).trans_lt
      (sign_eq_neg_one_iff.mp (hq.trans (sign_neg hc)))), sign_neg hc]
  · have hy_le : yamabeInvariant I M ≤ 0 :=
      (yamabeInvariant_le_yamabeQuotient hn (hu.of_le (by simp)) hu0).trans_eq
        (sign_eq_zero_iff.mp (hq.trans sign_zero))
    have hy_ge : 0 ≤ yamabeInvariant I M := by
      rw [sInf_yamabeQuotient_eq_sInf_smooth_pos hn]
      refine le_csInf ⟨_, ⟨u, ⟨hu, hu_pos⟩, rfl⟩⟩ ?_
      rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      exact g.yamabeQuotient_nonneg_of_conformalLaplacian_eq_mul hn hu hu_pos le_rfl h
        (hw.of_le (by simp)) (HasCompactSupport.of_compactSpace w)
    rw [le_antisymm hy_le hy_ge, sign_zero]
  · obtain ⟨C, hC, hbd⟩ := g.exists_pos_le_yamabeQuotient_of_conformalLaplacian_eq_mul
      hn hu hu_pos hc h
    have hy_pos : 0 < yamabeInvariant I M := by
      refine hC.trans_le ?_
      rw [sInf_yamabeQuotient_eq_sInf_smooth_pos hn]
      refine le_csInf ⟨_, ⟨u, ⟨hu, hu_pos⟩, rfl⟩⟩ ?_
      rintro _ ⟨w, ⟨hw, hw_pos⟩, rfl⟩
      exact hbd w (hw.of_le (by simp)) fun h0 ↦ (hw_pos (Classical.arbitrary M)).ne' (congrFun h0 _)
    rw [sign_pos hy_pos, sign_pos hc]

private theorem sign_yamabeInvariant_of_bundle_eq [Nonempty M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hrb : inst = ⟨g.toRiemannianMetric⟩)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {c : ℝ} (h : ∀ x, conformalLaplacian I u x = c * u x) :
    SignType.sign (yamabeInvariant I M) = SignType.sign c := by
  subst hrb; exact sign_yamabeInvariant_of_metric_conformalLaplacian g hn hu hu_pos h

/-- Sign trichotomy via positive eigenfunctions of the conformal Laplacian: if `L_g u = c u` for a
smooth positive function `u`, then `sign(Y(M, [g])) = sign(c)`. -/
theorem sign_yamabeInvariant_of_conformalLaplacian_eq_mul [Nonempty M]
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {c : ℝ} (h : ∀ x, conformalLaplacian I u x = c * u x) :
    SignType.sign (yamabeInvariant I M) = SignType.sign c := by
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact sign_yamabeInvariant_of_bundle_eq g (riemannianBundle_eq_of_inner_eq _ _ fun x v w ↦
    (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm)
    hn hu hu_pos h

/-- Conformal uniqueness bridge in nonpositive scalar curvature: conformally equivalent constant
scalar curvature metrics with `c ≤ 0` differ by a positive constant rescaling and share the
Yamabe invariant value `c * Vol(M, g)^(2/n)`. -/
theorem yamabeInvariant_eq_const_of_scalarCurvature_nonpos_rescale [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : 2 < finrank ℝ E)
    {g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hconf : g' ∈ g.conformalClass) {c d : ℝ} (hc : c ≤ 0)
    (hg : ∀ x, g.scalarCurvature x = c) (hg' : ∀ x, g'.scalarCurvature x = d) :
    (∃ t, ∃ (ht : 0 < t), g.rescale (fun _ ↦ t) contMDiff_const (fun _ ↦ ht) = g') ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
       yamabeInvariant I M) =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
       c * riemannianTotalVolume I M ^ (2 / (finrank ℝ E : ℝ))) := by
  refine ⟨g.exists_rescale_const_eq_of_mem_conformalClass_of_scalarCurvature_nonpos
    hn hconf hc hg hg', ?_⟩
  rw [yamabeInvariant_eq_of_mem_conformalClass hn hconf]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  refine yamabeInvariant_eq_of_scalarCurvature_eq_nonpos hn hc fun x ↦ ?_
  rw [← g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x, hg x]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Volume-normalized uniqueness of constant nonpositive scalar curvature metrics in a conformal
class on a closed connected manifold of dimension `n > 2`. -/
theorem eq_of_mem_conformalClass_of_scalarCurvature_nonpos_of_volume_eq [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : 2 < finrank ℝ E)
    {g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hconf : g' ∈ g.conformalClass) {c d : ℝ} (hc : c ≤ 0)
    (hg : ∀ x, g.scalarCurvature x = c) (hg' : ∀ x, g'.scalarCurvature x = d)
    (hvol : riemannianTotalVolume I (WithMetric g) = riemannianTotalVolume I (WithMetric g')) :
    g = g' :=
  g.eq_of_mem_conformalClass_of_scalarCurvature_nonpos_of_volume_eq hn hconf hc hg hg' hvol

end ConformalAndUniqueness

section Tashiro

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On a closed connected Riemannian manifold of dimension `n ≥ 3`, any smooth function with
vanishing traceless Hessian and vanishing radial Ricci curvature `Ric(∇v, ∇v) = 0` is harmonic. -/
theorem laplaceBeltrami_eq_zero_of_compact_tracelessHessian [I.Boundaryless] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 3 ≤ finrank ℝ E) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (htrace : ∀ x : M, tracelessHessianSqNorm I v x = 0)
    (hRic_rad : ∀ x : M,
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I v x) (mgradient I v x) = 0) (x : M) :
    laplaceBeltrami I v x = 0 := by
  let _ : NormalSpace M := NormalSpace.of_compactSpace_r1Space
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have hconst : ∀ y : M, laplaceBeltrami I v y = laplaceBeltrami I v x := fun y ↦
    laplaceBeltrami_eq_const_of_isClosedConformalGradient_of_ricci_mgradient_eq_zero hdim
      ((isClosedConformalGradient_iff_tracelessHessianSqNorm I v).mpr ⟨hv, htrace⟩) hRic_rad y x
  have hint0 : ∫ y, laplaceBeltrami I v y ∂riemannianVolume I M = 0 :=
    integral_laplaceBeltrami_eq_zero (hv.of_le (by simp)) (HasCompactSupport.of_compactSpace v)
  simp_rw [hconst] at hint0
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, mul_comm] at hint0
  exact (mul_eq_zero.mp hint0).resolve_right (riemannianTotalVolume_pos (I := I) (M := M)).ne'

/-- On a closed connected Riemannian manifold of dimension `n ≥ 3`, any smooth function with
vanishing traceless Hessian and vanishing radial Ricci curvature `Ric(∇v, ∇v) = 0` is
constant. -/
theorem eq_const_of_compact_tracelessHessian [I.Boundaryless] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 3 ≤ finrank ℝ E) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (htrace : ∀ x : M, tracelessHessianSqNorm I v x = 0)
    (hRic_rad : ∀ x : M,
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I v x) (mgradient I v x) = 0) (x y : M) :
    v x = v y :=
  apply_eq_of_laplaceBeltrami_eq_zero (hv.of_le (by simp))
    (laplaceBeltrami_eq_zero_of_compact_tracelessHessian hdim hv htrace hRic_rad) x y

/-- **Tashiro conformal rigidity bridge**: a complete connected Riemannian manifold of dimension
`n ≥ 3` admitting a closed conformal gradient function `v` with `Ric(∇v, ∇v) = 0` and a point
with `Δv > 0` admits a Riemannian isometry to `EuclideanSpace ℝ (Fin n)` expressing `v` as
a quadratic radial function. -/
theorem exists_riemannianIsometry_euclideanSpace_of_closed_tracelessHessian
    [I.Boundaryless] [T3Space M] [PreconnectedSpace M] [Nonempty M]
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    {n : ℕ} (hdim : finrank ℝ E = n) (hn : 3 ≤ n) {v : M → ℝ}
    (hw : IsClosedConformalGradient I v)
    (hRic_rad : ∀ x : M,
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
        (mgradient I v x) (mgradient I v x) = 0)
    (hpos : ∃ x₀ : M, 0 < laplaceBeltrami I v x₀) :
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    ∃ α : ℝ, ∃ o' : M, ∃ Φ : RiemannianIsometry I (𝓡 n) M (EuclideanSpace ℝ (Fin n)),
      0 < α ∧ mgradient I v o' = 0 ∧ Φ o' = 0 ∧ (∀ x : M, dist o' x = ‖Φ x‖) ∧
        (∀ x : M, laplaceBeltrami I v x = 2 * n * α) ∧
        ∀ x : M, v x = α * dist o' x ^ 2 + v o' := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M := hcomp
  rcases (isClosedConformalGradient_iff_tracelessHessianSqNorm I v).mp hw with ⟨hv, htrace⟩
  exact exists_riemannianIsometry_euclideanSpace_of_tracelessHessianSqNorm_eq_zero
    hdim hn hv htrace hRic_rad hpos

end Tashiro

section SignWitnesses

/-- The round `n`-sphere (`n > 2`) has strictly positive Yamabe invariant. -/
theorem yamabeInvariant_sphere_pos {n : ℕ} (hn : 2 < n) :
    0 < yamabeInvariant (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩⟩
  have _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine yamabeInvariant_pos_of_scalarCurvature_pos
    (by simpa [finrank_euclideanSpace_fin] using hn) fun _ ↦ ?_
  rw [scalarCurvature_sphere]
  have : (2 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- The flat three-torus `S¹ × S¹ × S¹` has vanishing Yamabe invariant. -/
theorem yamabeInvariant_torus3_eq_zero :
    let _ := UnitAddTorus.flatRiemannianBundle 3
    have _ := UnitAddTorus.flatIsContMDiffRiemannianBundle 3
    have _ := UnitAddTorus.flatIsContinuousRiemannianBundle 3
    yamabeInvariant (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3)) = 0 := by
  let _ := UnitAddTorus.flatRiemannianBundle 3
  have _ := UnitAddTorus.flatIsContMDiffRiemannianBundle 3
  have _ := UnitAddTorus.flatIsContinuousRiemannianBundle 3
  refine yamabeInvariant_eq_zero_of_scalarCurvature_eq_zero (by simp) fun x ↦ ?_
  have hrb : RiemannianBundle.g = (UnitAddTorus.flatMetric 3).toRiemannianMetric := by
    rw [UnitAddTorus.flatMetric_eq_ofIsContMDiffRiemannianBundle 3]
    exact riemannianBundle_g_eq_of_inner_eq _
      ⟨(Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (n := ∞)
        (F := Fin 3 → ℝ) (V := fun x : UnitAddTorus (Fin 3) ↦
          TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x)).toRiemannianMetric⟩
      fun z v w ↦
        (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner z v w).symm
  rw [← (UnitAddTorus.flatMetric 3).scalarCurvature_eq_scalarCurvature_leviCivitaConnection hrb x]
  exact UnitAddTorus.scalarCurvature_flatMetric x

/-- On a closed connected hyperbolic manifold of dimension `n > 2`, the Yamabe invariant equals
`-n(n - 1) Vol(M, g)^(2/n)`. -/
theorem yamabeInvariant_hyperbolic_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [Nonempty M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (g : HyperbolicMetric (I := I) (M := M)) (hn : 2 < finrank ℝ E) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    yamabeInvariant I M =
      -((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 1)) *
        riemannianTotalVolume I M ^ (2 / (finrank ℝ E : ℝ)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have _ : NormalSpace M := NormalSpace.of_compactSpace_r1Space
  have hn2 : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  refine yamabeInvariant_eq_of_scalarCurvature_eq_nonpos hn (by nlinarith) fun x ↦ ?_
  rw [← g.metric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x]
  exact g.scalarCurvature_metric x

/-- Every closed connected hyperbolic manifold of dimension `n > 2` has strictly negative Yamabe
invariant. -/
theorem yamabeInvariant_hyperbolic_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [Nonempty M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (g : HyperbolicMetric (I := I) (M := M)) (hn : 2 < finrank ℝ E) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    yamabeInvariant I M < 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  change yamabeInvariant I M < 0
  rw [yamabeInvariant_hyperbolic_eq g hn]
  have hn2 : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  exact mul_neg_of_neg_of_pos (by nlinarith) (Real.rpow_pos_of_pos riemannianTotalVolume_pos _)

end SignWitnesses

section OrbifoldMetrics

/-- An **orbifold Riemannian metric** on a Satake orbifold chart `C` of dimension `dim`: a smooth
Riemannian metric on the open chart domain `C.chartOpens` for which every isotropy group element
acts smoothly by isometries. -/
structure OrbifoldRiemannianMetric {X : Type*} [TopologicalSpace X] {dim : ℕ}
    (C : Geometry.OrbifoldChart X dim) where
  /-- The underlying smooth Riemannian metric on `C.chartOpens`. -/
  metric :
    ContMDiffRiemannianMetric (𝓡 dim) ∞ (EuclideanSpace ℝ (Fin dim))
      (fun x : C.chartOpens ↦ TangentSpace (𝓡 dim) x)
  /-- Each isotropy element acts smoothly on `C.chartOpens`. -/
  smul_contMDiff :
    ∀ γ : C.IsotropyGroup,
      ContMDiff (𝓡 dim) (𝓡 dim) ∞
        (fun x : C.chartOpens ↦
          (⟨(γ • (⟨x.1, x.2⟩ : C.chartSet)).1,
            (γ • (⟨x.1, x.2⟩ : C.chartSet)).2⟩ : C.chartOpens))
  /-- Each isotropy element acts by Riemannian isometries. -/
  smul_isometry :
    ∀ (γ : C.IsotropyGroup) (x : C.chartOpens) (v w : TangentSpace (𝓡 dim) x),
      metric.inner
        ⟨(γ • (⟨x.1, x.2⟩ : C.chartSet)).1, (γ • (⟨x.1, x.2⟩ : C.chartSet)).2⟩
        (mfderiv (𝓡 dim) (𝓡 dim)
          (fun y : C.chartOpens ↦
            (⟨(γ • (⟨y.1, y.2⟩ : C.chartSet)).1,
              (γ • (⟨y.1, y.2⟩ : C.chartSet)).2⟩ : C.chartOpens)) x v)
        (mfderiv (𝓡 dim) (𝓡 dim)
          (fun y : C.chartOpens ↦
            (⟨(γ • (⟨y.1, y.2⟩ : C.chartSet)).1,
              (γ • (⟨y.1, y.2⟩ : C.chartSet)).2⟩ : C.chartOpens)) x w) =
        metric.inner x v w

namespace OrbifoldRiemannianMetric

/-- The pointwise Riemannian inner product of an orbifold Riemannian metric. -/
def inner {X : Type*} [TopologicalSpace X] {dim : ℕ} {C : Geometry.OrbifoldChart X dim}
    (g : OrbifoldRiemannianMetric C) (x : C.chartOpens) (v w : TangentSpace (𝓡 dim) x) : ℝ :=
  g.metric.inner x v w

/-- Unfolding lemma for `PaperLib.ConformalGeometry.OrbifoldRiemannianMetric.inner`. -/
theorem inner_def {X : Type*} [TopologicalSpace X] {dim : ℕ} {C : Geometry.OrbifoldChart X dim}
    (g : OrbifoldRiemannianMetric C) : g.inner = fun x v w ↦ g.metric.inner x v w := by
  funext x v w; rw [inner]

/-- Pointwise evaluation of `PaperLib.ConformalGeometry.OrbifoldRiemannianMetric.inner`. -/
theorem inner_apply {X : Type*} [TopologicalSpace X] {dim : ℕ}
    {C : Geometry.OrbifoldChart X dim} (g : OrbifoldRiemannianMetric C)
    (x : C.chartOpens) (v w : TangentSpace (𝓡 dim) x) :
    g.inner x v w = g.metric.inner x v w := by
  rw [inner_def]

/-- Two orbifold Riemannian metrics on the same chart are equal iff their inner products agree
pointwise. -/
@[ext]
theorem ext {X : Type*} [TopologicalSpace X] {dim : ℕ} {C : Geometry.OrbifoldChart X dim}
    {g₁ g₂ : OrbifoldRiemannianMetric C}
    (h : ∀ (x : C.chartOpens) (v w : TangentSpace (𝓡 dim) x), g₁.inner x v w = g₂.inner x v w) :
    g₁ = g₂ := by
  have hm : g₁.metric = g₂.metric := Bundle.ContMDiffRiemannianMetric.ext fun x v w ↦
    (inner_apply g₁ x v w).symm.trans ((h x v w).trans (inner_apply g₂ x v w))
  cases g₁; cases g₂; congr 1

private theorem metric_inner_congr_equiv {dim₁ dim₂ : ℕ}
    {U₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim₁))}
    {U₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim₂))}
    (g : ContMDiffRiemannianMetric (𝓡 dim₂) ∞ (EuclideanSpace ℝ (Fin dim₂))
      (fun x : U₂ ↦ TangentSpace (𝓡 dim₂) x))
    {φ : U₁ → U₂} {L₁ : U₁ → U₁} {L₂ : U₂ → U₂}
    (hφ : ContMDiff (𝓡 dim₁) (𝓡 dim₂) ∞ φ) (hL₁ : ContMDiff (𝓡 dim₁) (𝓡 dim₁) ∞ L₁)
    (hL₂ : ContMDiff (𝓡 dim₂) (𝓡 dim₂) ∞ L₂) (hcomp : φ ∘ L₁ = L₂ ∘ φ)
    (hiso : ∀ (y : U₂) (v w : TangentSpace (𝓡 dim₂) y),
      g.inner (L₂ y) (mfderiv (𝓡 dim₂) (𝓡 dim₂) L₂ y v) (mfderiv (𝓡 dim₂) (𝓡 dim₂) L₂ y w) =
        g.inner y v w)
    (x : U₁) (v w : TangentSpace (𝓡 dim₁) x) :
    g.inner (φ (L₁ x))
        (mfderiv (𝓡 dim₁) (𝓡 dim₂) φ (L₁ x) (mfderiv (𝓡 dim₁) (𝓡 dim₁) L₁ x v))
        (mfderiv (𝓡 dim₁) (𝓡 dim₂) φ (L₁ x) (mfderiv (𝓡 dim₁) (𝓡 dim₁) L₁ x w)) =
      g.inner (φ x) (mfderiv (𝓡 dim₁) (𝓡 dim₂) φ x v) (mfderiv (𝓡 dim₁) (𝓡 dim₂) φ x w) := by
  have h1 : mfderiv (𝓡 dim₁) (𝓡 dim₂) φ (L₁ x) ∘SL mfderiv (𝓡 dim₁) (𝓡 dim₁) L₁ x =
      mfderiv (𝓡 dim₁) (𝓡 dim₂) (φ ∘ L₁) x :=
    (mfderiv_comp x ((hφ (L₁ x)).mdifferentiableAt (by simp))
      ((hL₁ x).mdifferentiableAt (by simp))).symm
  have h1' (u : TangentSpace (𝓡 dim₁) x) :
      mfderiv (𝓡 dim₁) (𝓡 dim₂) φ (L₁ x) (mfderiv (𝓡 dim₁) (𝓡 dim₁) L₁ x u) =
        mfderiv (𝓡 dim₁) (𝓡 dim₂) (φ ∘ L₁) x u := by
    rw [← ContinuousLinearMap.comp_apply, h1]
  rw [h1' v, h1' w]
  change g.inner ((φ ∘ L₁) x) (mfderiv (𝓡 dim₁) (𝓡 dim₂) (φ ∘ L₁) x v)
    (mfderiv (𝓡 dim₁) (𝓡 dim₂) (φ ∘ L₁) x w) = _
  rw [hcomp, mfderiv_comp x ((hL₂ (φ x)).mdifferentiableAt (by simp))
    ((hφ x).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  exact hiso (φ x) _ _

private theorem metric_inner_congr_id {dim : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim))}
    (g : ContMDiffRiemannianMetric (𝓡 dim) ∞ (EuclideanSpace ℝ (Fin dim))
      (fun x : U ↦ TangentSpace (𝓡 dim) x))
    {φ : U → U} (hφ : φ = id) (x : U) (v w : TangentSpace (𝓡 dim) x) :
    g.inner (φ x) (mfderiv (𝓡 dim) (𝓡 dim) φ x v) (mfderiv (𝓡 dim) (𝓡 dim) φ x w) =
      g.inner x v w := by subst hφ; simp

private theorem metric_inner_congr_comp {dim₁ dim₂ dim₃ : ℕ}
    {U₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim₁))}
    {U₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim₂))}
    {U₃ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim₃))}
    (g : ContMDiffRiemannianMetric (𝓡 dim₃) ∞ (EuclideanSpace ℝ (Fin dim₃))
      (fun x : U₃ ↦ TangentSpace (𝓡 dim₃) x))
    {φ₁₂ : U₁ → U₃} {φ₂ : U₂ → U₃} {φ₁ : U₁ → U₂} (hφ₁₂ : φ₁₂ = φ₂ ∘ φ₁)
    (hφ₂ : ContMDiff (𝓡 dim₂) (𝓡 dim₃) ∞ φ₂) (hφ₁ : ContMDiff (𝓡 dim₁) (𝓡 dim₂) ∞ φ₁)
    (x : U₁) (v w : TangentSpace (𝓡 dim₁) x) :
    g.inner (φ₁₂ x) (mfderiv (𝓡 dim₁) (𝓡 dim₃) φ₁₂ x v) (mfderiv (𝓡 dim₁) (𝓡 dim₃) φ₁₂ x w) =
      g.inner (φ₂ (φ₁ x))
        (mfderiv (𝓡 dim₂) (𝓡 dim₃) φ₂ (φ₁ x) (mfderiv (𝓡 dim₁) (𝓡 dim₂) φ₁ x v))
        (mfderiv (𝓡 dim₂) (𝓡 dim₃) φ₂ (φ₁ x) (mfderiv (𝓡 dim₁) (𝓡 dim₂) φ₁ x w)) := by
  subst hφ₁₂; rw [mfderiv_comp x ((hφ₂ (φ₁ x)).mdifferentiableAt (by simp))
    ((hφ₁ x).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]; rfl

/-- Functorial pullback of an orbifold Riemannian metric along a smooth equivariant immersion of
orbifold charts. -/
def pullback {X : Type*} [TopologicalSpace X] {dim₁ dim₂ : ℕ}
    {C₁ : Geometry.OrbifoldChart X dim₁} {C₂ : Geometry.OrbifoldChart X dim₂}
    (g : OrbifoldRiemannianMetric C₂) (f : Geometry.OrbifoldChartEmbedding C₁ C₂)
    (hf : ContMDiff (𝓡 dim₁) (𝓡 dim₂) ∞
      (fun x : C₁.chartOpens ↦ (⟨(f ⟨x.1, x.2⟩).1, (f ⟨x.1, x.2⟩).2⟩ : C₂.chartOpens)))
    (hinj : ∀ x : C₁.chartOpens, Function.Injective (mfderiv (𝓡 dim₁) (𝓡 dim₂)
      (fun y : C₁.chartOpens ↦ (⟨(f ⟨y.1, y.2⟩).1, (f ⟨y.1, y.2⟩).2⟩ : C₂.chartOpens)) x))
    (hsmul : ∀ γ₁ : C₁.IsotropyGroup, ContMDiff (𝓡 dim₁) (𝓡 dim₁) ∞
      (fun x : C₁.chartOpens ↦
        (⟨(γ₁ • (⟨x.1, x.2⟩ : C₁.chartSet)).1,
          (γ₁ • (⟨x.1, x.2⟩ : C₁.chartSet)).2⟩ : C₁.chartOpens)))
    (hequiv : ∀ γ₁ : C₁.IsotropyGroup, ∃ γ₂ : C₂.IsotropyGroup,
      ∀ x : C₁.chartSet, f (γ₁ • x) = γ₂ • f x) :
    OrbifoldRiemannianMetric C₁ where
  metric := g.metric.pullback
    (fun x : C₁.chartOpens ↦ (⟨(f ⟨x.1, x.2⟩).1, (f ⟨x.1, x.2⟩).2⟩ : C₂.chartOpens)) hf hinj
  smul_contMDiff := hsmul
  smul_isometry := fun γ₁ x v w ↦ by
    obtain ⟨γ₂, hγ⟩ := hequiv γ₁
    let f_op : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f ⟨y.1, y.2⟩).1, (f ⟨y.1, y.2⟩).2⟩
    let L₁ : C₁.chartOpens → C₁.chartOpens :=
      fun y ↦ ⟨(γ₁ • (⟨y.1, y.2⟩ : C₁.chartSet)).1, (γ₁ • (⟨y.1, y.2⟩ : C₁.chartSet)).2⟩
    let L₂ : C₂.chartOpens → C₂.chartOpens :=
      fun z ↦ ⟨(γ₂ • (⟨z.1, z.2⟩ : C₂.chartSet)).1, (γ₂ • (⟨z.1, z.2⟩ : C₂.chartSet)).2⟩
    have hcomp : f_op ∘ L₁ = L₂ ∘ f_op := by
      ext1 y; exact Subtype.ext (congrArg Subtype.val (hγ ⟨y.1, y.2⟩))
    exact (Bundle.ContMDiffRiemannianMetric.pullback_inner g.metric f_op hf hinj (L₁ x) _ _).trans
      ((metric_inner_congr_equiv g.metric hf (hsmul γ₁) (g.smul_contMDiff γ₂) hcomp
        (g.smul_isometry γ₂) x v w).trans
        (Bundle.ContMDiffRiemannianMetric.pullback_inner g.metric f_op hf hinj x v w).symm)

/-- Pointwise inner product formula for
`PaperLib.ConformalGeometry.OrbifoldRiemannianMetric.pullback`. -/
@[simp, grind =]
theorem pullback_inner {X : Type*} [TopologicalSpace X] {dim₁ dim₂ : ℕ}
    {C₁ : Geometry.OrbifoldChart X dim₁} {C₂ : Geometry.OrbifoldChart X dim₂}
    (g : OrbifoldRiemannianMetric C₂) (f : Geometry.OrbifoldChartEmbedding C₁ C₂)
    (hf : ContMDiff (𝓡 dim₁) (𝓡 dim₂) ∞
      (fun x : C₁.chartOpens ↦ (⟨(f ⟨x.1, x.2⟩).1, (f ⟨x.1, x.2⟩).2⟩ : C₂.chartOpens)))
    (hinj : ∀ x : C₁.chartOpens, Function.Injective (mfderiv (𝓡 dim₁) (𝓡 dim₂)
      (fun y : C₁.chartOpens ↦ (⟨(f ⟨y.1, y.2⟩).1, (f ⟨y.1, y.2⟩).2⟩ : C₂.chartOpens)) x))
    (hsmul : ∀ γ₁ : C₁.IsotropyGroup, ContMDiff (𝓡 dim₁) (𝓡 dim₁) ∞
      (fun x : C₁.chartOpens ↦
        (⟨(γ₁ • (⟨x.1, x.2⟩ : C₁.chartSet)).1,
          (γ₁ • (⟨x.1, x.2⟩ : C₁.chartSet)).2⟩ : C₁.chartOpens)))
    (hequiv : ∀ γ₁ : C₁.IsotropyGroup, ∃ γ₂ : C₂.IsotropyGroup,
      ∀ x : C₁.chartSet, f (γ₁ • x) = γ₂ • f x)
    (x : C₁.chartOpens) (v w : TangentSpace (𝓡 dim₁) x) :
    (g.pullback f hf hinj hsmul hequiv).inner x v w =
      g.inner ⟨(f ⟨x.1, x.2⟩).1, (f ⟨x.1, x.2⟩).2⟩
        (mfderiv (𝓡 dim₁) (𝓡 dim₂)
          (fun y : C₁.chartOpens ↦ (⟨(f ⟨y.1, y.2⟩).1, (f ⟨y.1, y.2⟩).2⟩ : C₂.chartOpens)) x v)
        (mfderiv (𝓡 dim₁) (𝓡 dim₂)
          (fun y : C₁.chartOpens ↦ (⟨(f ⟨y.1, y.2⟩).1, (f ⟨y.1, y.2⟩).2⟩ : C₂.chartOpens)) x w) :=
  (inner_apply _ x v w).trans
    ((Bundle.ContMDiffRiemannianMetric.pullback_inner g.metric _ hf hinj x v w).trans
      (inner_apply g _ _ _).symm)

/-- Pulling back an orbifold Riemannian metric along the identity embedding yields the same
metric. -/
theorem pullback_id {X : Type*} [TopologicalSpace X] {dim : ℕ}
    {C : Geometry.OrbifoldChart X dim} (g : OrbifoldRiemannianMetric C)
    (hf : ContMDiff (𝓡 dim) (𝓡 dim) ∞
      (fun x : C.chartOpens ↦
        (⟨(Geometry.OrbifoldChartEmbedding.id C ⟨x.1, x.2⟩).1,
          (Geometry.OrbifoldChartEmbedding.id C ⟨x.1, x.2⟩).2⟩ : C.chartOpens)))
    (hinj : ∀ x : C.chartOpens, Function.Injective (mfderiv (𝓡 dim) (𝓡 dim)
      (fun y : C.chartOpens ↦
        (⟨(Geometry.OrbifoldChartEmbedding.id C ⟨y.1, y.2⟩).1,
          (Geometry.OrbifoldChartEmbedding.id C ⟨y.1, y.2⟩).2⟩ : C.chartOpens)) x))
    (hsmul : ∀ γ : C.IsotropyGroup, ContMDiff (𝓡 dim) (𝓡 dim) ∞
      (fun x : C.chartOpens ↦
        (⟨(γ • (⟨x.1, x.2⟩ : C.chartSet)).1,
          (γ • (⟨x.1, x.2⟩ : C.chartSet)).2⟩ : C.chartOpens)))
    (hequiv : ∀ γ₁ : C.IsotropyGroup, ∃ γ₂ : C.IsotropyGroup,
      ∀ x : C.chartSet, Geometry.OrbifoldChartEmbedding.id C (γ₁ • x) =
        γ₂ • Geometry.OrbifoldChartEmbedding.id C x) :
    g.pullback (Geometry.OrbifoldChartEmbedding.id C) hf hinj hsmul hequiv = g := by
  ext x v w
  have hid : (fun y : C.chartOpens ↦
      (⟨(Geometry.OrbifoldChartEmbedding.id C ⟨y.1, y.2⟩).1,
        (Geometry.OrbifoldChartEmbedding.id C ⟨y.1, y.2⟩).2⟩ : C.chartOpens)) = id := by
    ext1 y; exact Subtype.ext (congrArg Subtype.val (Geometry.OrbifoldChartEmbedding.id_apply C _))
  exact ((inner_apply _ x v w).trans
    (Bundle.ContMDiffRiemannianMetric.pullback_inner g.metric _ hf hinj x v w)).trans
    ((metric_inner_congr_id g.metric hid x v w).trans (inner_apply g x v w).symm)

/-- Pullback of orbifold Riemannian metrics is contravariantly functorial under composition of
smooth equivariant chart embeddings. -/
theorem pullback_comp {X : Type*} [TopologicalSpace X] {dim₁ dim₂ dim₃ : ℕ}
    {C₁ : Geometry.OrbifoldChart X dim₁} {C₂ : Geometry.OrbifoldChart X dim₂}
    {C₃ : Geometry.OrbifoldChart X dim₃} (g : OrbifoldRiemannianMetric C₃)
    (f₂ : Geometry.OrbifoldChartEmbedding C₂ C₃) (f₁ : Geometry.OrbifoldChartEmbedding C₁ C₂)
    (hf₁₂ : ContMDiff (𝓡 dim₁) (𝓡 dim₃) ∞
      (fun x : C₁.chartOpens ↦
        (⟨((f₂.comp f₁) ⟨x.1, x.2⟩).1, ((f₂.comp f₁) ⟨x.1, x.2⟩).2⟩ : C₃.chartOpens)))
    (hinj₁₂ : ∀ x : C₁.chartOpens, Function.Injective (mfderiv (𝓡 dim₁) (𝓡 dim₃)
      (fun y : C₁.chartOpens ↦
        (⟨((f₂.comp f₁) ⟨y.1, y.2⟩).1, ((f₂.comp f₁) ⟨y.1, y.2⟩).2⟩ : C₃.chartOpens)) x))
    (hf₂ : ContMDiff (𝓡 dim₂) (𝓡 dim₃) ∞
      (fun x : C₂.chartOpens ↦ (⟨(f₂ ⟨x.1, x.2⟩).1, (f₂ ⟨x.1, x.2⟩).2⟩ : C₃.chartOpens)))
    (hinj₂ : ∀ x : C₂.chartOpens, Function.Injective (mfderiv (𝓡 dim₂) (𝓡 dim₃)
      (fun y : C₂.chartOpens ↦ (⟨(f₂ ⟨y.1, y.2⟩).1, (f₂ ⟨y.1, y.2⟩).2⟩ : C₃.chartOpens)) x))
    (hf₁ : ContMDiff (𝓡 dim₁) (𝓡 dim₂) ∞
      (fun x : C₁.chartOpens ↦ (⟨(f₁ ⟨x.1, x.2⟩).1, (f₁ ⟨x.1, x.2⟩).2⟩ : C₂.chartOpens)))
    (hinj₁ : ∀ x : C₁.chartOpens, Function.Injective (mfderiv (𝓡 dim₁) (𝓡 dim₂)
      (fun y : C₁.chartOpens ↦ (⟨(f₁ ⟨y.1, y.2⟩).1, (f₁ ⟨y.1, y.2⟩).2⟩ : C₂.chartOpens)) x))
    (hsmul₁ : ∀ γ₁ : C₁.IsotropyGroup, ContMDiff (𝓡 dim₁) (𝓡 dim₁) ∞
      (fun x : C₁.chartOpens ↦
        (⟨(γ₁ • (⟨x.1, x.2⟩ : C₁.chartSet)).1,
          (γ₁ • (⟨x.1, x.2⟩ : C₁.chartSet)).2⟩ : C₁.chartOpens)))
    (hsmul₂ : ∀ γ₂ : C₂.IsotropyGroup, ContMDiff (𝓡 dim₂) (𝓡 dim₂) ∞
      (fun x : C₂.chartOpens ↦
        (⟨(γ₂ • (⟨x.1, x.2⟩ : C₂.chartSet)).1,
          (γ₂ • (⟨x.1, x.2⟩ : C₂.chartSet)).2⟩ : C₂.chartOpens)))
    (hequiv₁₂ : ∀ γ₁ : C₁.IsotropyGroup, ∃ γ₃ : C₃.IsotropyGroup,
      ∀ x : C₁.chartSet, (f₂.comp f₁) (γ₁ • x) = γ₃ • (f₂.comp f₁) x)
    (hequiv₂ : ∀ γ₂ : C₂.IsotropyGroup, ∃ γ₃ : C₃.IsotropyGroup,
      ∀ x : C₂.chartSet, f₂ (γ₂ • x) = γ₃ • f₂ x)
    (hequiv₁ : ∀ γ₁ : C₁.IsotropyGroup, ∃ γ₂ : C₂.IsotropyGroup,
      ∀ x : C₁.chartSet, f₁ (γ₁ • x) = γ₂ • f₁ x) :
    g.pullback (f₂.comp f₁) hf₁₂ hinj₁₂ hsmul₁ hequiv₁₂ =
      (g.pullback f₂ hf₂ hinj₂ hsmul₂ hequiv₂).pullback f₁ hf₁ hinj₁ hsmul₁ hequiv₁ := by
  ext x v w
  let g₂ : C₂.chartOpens → C₃.chartOpens := fun y ↦ ⟨(f₂ ⟨y.1, y.2⟩).1, (f₂ ⟨y.1, y.2⟩).2⟩
  let g₁ : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f₁ ⟨y.1, y.2⟩).1, (f₁ ⟨y.1, y.2⟩).2⟩
  have hcomp : (fun y : C₁.chartOpens ↦
      (⟨((f₂.comp f₁) ⟨y.1, y.2⟩).1, ((f₂.comp f₁) ⟨y.1, y.2⟩).2⟩ : C₃.chartOpens)) = g₂ ∘ g₁ := by
    ext1 y
    exact Subtype.ext (congrArg Subtype.val (Geometry.OrbifoldChartEmbedding.comp_apply _ _ _))
  rw [pullback_inner, pullback_inner, pullback_inner]
  simp only [inner_apply]
  exact metric_inner_congr_comp g.metric hcomp hf₂ hf₁ x v w

/-- The flat Euclidean orbifold Riemannian metric on a trivial open Euclidean chart
`PaperLib.Geometry.OrbifoldChart.ofOpenEuclidean U hU`. -/
def euclidean.{u} {dim : ℕ} (U : Set (EuclideanSpace ℝ (Fin dim))) (hU : IsOpen U) :
    OrbifoldRiemannianMetric (Geometry.OrbifoldChart.ofOpenEuclidean.{u} U hU) where
  metric := ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin dim))).ofLE
    le_top).restrictOpenTangentSpace (Geometry.OrbifoldChart.ofOpenEuclidean.{u} U hU).chartOpens
  smul_contMDiff := fun _ ↦ contMDiff_id
  smul_isometry := fun _ x v w ↦ metric_inner_congr_id _ rfl x v w

/-- The Euclidean orbifold metric restricts on every tangent space to the standard Euclidean
inner product. -/
@[simp, grind =]
theorem euclidean_inner.{u} {dim : ℕ} (U : Set (EuclideanSpace ℝ (Fin dim))) (hU : IsOpen U)
    (x : (Geometry.OrbifoldChart.ofOpenEuclidean.{u} U hU).chartOpens)
    (v w : TangentSpace (𝓡 dim) x) :
    (euclidean.{u} U hU).inner x v w =
      @Inner.inner ℝ (EuclideanSpace ℝ (Fin dim)) _ v w := by
  rw [inner_apply, euclidean]
  change (((((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin dim))).ofLE
    le_top).restrictOpenTangentSpace _).inner x) v) w = _
  rw [Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

private theorem eventually_eq_smul_of_sq_eq (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    (φ : U → U) (hcont : Continuous φ) (hinj : Function.Injective φ)
    (hsq : ∀ x : U, ((φ x).1.ofLp 0) ^ 2 = (x.1.ofLp 0) ^ 2) (x₀ : U) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ᶠ (x : U) in 𝓝 x₀,
        (φ x : EuclideanSpace ℝ (Fin 1)) = s • (x : EuclideanSpace ℝ (Fin 1)) := by
  let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ t
  have hp_cont : Continuous p :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hp_eta (z : EuclideanSpace ℝ (Fin 1)) : p (z.ofLp 0) = z := by ext i; fin_cases i; rfl
  have hp_dist (t s : ℝ) : dist (p t) (p s) = |t - s| := by
    rw [dist_eq_norm, show p t - p s = p (t - s) by ext i; fin_cases i; rfl,
      EuclideanSpace.norm_eq]; simp [p, Real.sqrt_sq_eq_abs]
  have hratio (a b : ℝ) (h0 : (0 : ℝ) ∉ uIcc a b)
      (hmem : ∀ t ∈ uIcc a b, p t ∈ (U : Set (EuclideanSpace ℝ (Fin 1)))) :
      (φ ⟨p b, hmem b right_mem_uIcc⟩).1.ofLp 0 / b =
        (φ ⟨p a, hmem a left_mem_uIcc⟩).1.ofLp 0 / a := by
    let g : uIcc a b → ℝ := fun t ↦ (φ ⟨p t.1, hmem t.1 t.2⟩).1.ofLp 0 / t.1
    have hg_cont : Continuous g :=
      ((((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        (continuous_subtype_val.comp (hcont.comp (Continuous.subtype_mk
          (hp_cont.comp continuous_subtype_val) _))))).div
        continuous_subtype_val fun t (ht : (t : ℝ) = 0) ↦ h0 (ht ▸ t.2)
    have hg_pm (t : uIcc a b) : g t = 1 ∨ g t = -1 := sq_eq_one_iff.mp (by
      dsimp [g]; rw [div_pow, hsq ⟨p t.1, hmem t.1 t.2⟩,
        show (p t.1).ofLp 0 = t.1 from rfl,
        div_self (pow_ne_zero 2 fun (ht : (t : ℝ) = 0) ↦ h0 (ht ▸ t.2))])
    have _ : PreconnectedSpace (uIcc a b) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    by_contra hne
    have h0_mem : (0 : ℝ) ∈ range g := by
      rcases hg_pm ⟨a, left_mem_uIcc⟩ with ha1 | ha1 <;>
        rcases hg_pm ⟨b, right_mem_uIcc⟩ with hb1 | hb1
      · exact absurd (hb1.trans ha1.symm) hne
      · exact intermediate_value_univ ⟨b, right_mem_uIcc⟩ ⟨a, left_mem_uIcc⟩ hg_cont
          (by constructor <;> linarith)
      · exact intermediate_value_univ ⟨a, left_mem_uIcc⟩ ⟨b, right_mem_uIcc⟩ hg_cont
          (by constructor <;> linarith)
      · exact absurd (hb1.trans ha1.symm) hne
    obtain ⟨c, hc⟩ := h0_mem; rcases hg_pm c with h1 | h1 <;> linarith
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp U.isOpen x₀.1 x₀.2
  by_cases ht₀ : x₀.1.ofLp 0 = 0
  · have hx₀_eq : x₀.1 = p 0 := by ext i; fin_cases i; exact ht₀
    have hmem_r {u : ℝ} (hu : |u| < r) : p u ∈ (U : Set (EuclideanSpace ℝ (Fin 1))) :=
      hrU (by rw [mem_ball, hx₀_eq, hp_dist, sub_zero]; exact hu)
    have hmem_u {a b : ℝ} (ha : |a| < r) (hb : |b| < r) :
        ∀ u ∈ uIcc a b, p u ∈ (U : Set (EuclideanSpace ℝ (Fin 1))) := fun u hu ↦
      hmem_r (abs_lt.mpr (by rcases mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).1],
          by linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).2]⟩))
    have hr2 : |r / 2| < r := by rw [abs_of_pos (by positivity)]; linarith
    have hr2' : |-(r / 2)| < r := by rw [abs_neg]; exact hr2
    have hr2pos : (0 : ℝ) < r / 2 := by positivity
    let sPos : ℝ := (φ ⟨p (r / 2), hmem_r hr2⟩).1.ofLp 0 / (r / 2)
    let sNeg : ℝ := (φ ⟨p (-(r / 2)), hmem_r hr2'⟩).1.ofLp 0 / (-(r / 2))
    have hpm (a : ℝ) (ha0 : a ≠ 0) (ha : |a| < r) :
        (φ ⟨p a, hmem_r ha⟩).1.ofLp 0 / a = 1 ∨ (φ ⟨p a, hmem_r ha⟩).1.ofLp 0 / a = -1 :=
      sq_eq_one_iff.mp (by rw [div_pow, hsq, show (p a).ofLp 0 = a from rfl,
        div_self (pow_ne_zero 2 ha0)])
    have hsPos := hpm (r / 2) hr2pos.ne' hr2
    have hsNeg := hpm (-(r / 2)) (neg_ne_zero.mpr hr2pos.ne') hr2'
    have hs_eq : sPos = sNeg := by
      by_contra hne
      have hneg : sNeg = -sPos := by
        dsimp [sPos, sNeg]
        rcases hsPos with h | h <;> rcases hsNeg with k | k
        · exact absurd (h.trans k.symm) hne
        · rw [h, k]
        · rw [h, k]; norm_num
        · exact absurd (h.trans k.symm) hne
      have heq_in : φ ⟨p (r / 2), hmem_r hr2⟩ = φ ⟨p (-(r / 2)), hmem_r hr2'⟩ := Subtype.ext (by
        ext i; fin_cases i
        calc (φ ⟨p (r / 2), hmem_r hr2⟩).1.ofLp 0 = sPos * (r / 2) :=
            (div_mul_cancel₀ _ hr2pos.ne').symm
          _ = sNeg * (-(r / 2)) := by rw [hneg]; ring
          _ = (φ ⟨p (-(r / 2)), hmem_r hr2'⟩).1.ofLp 0 :=
            div_mul_cancel₀ _ (neg_ne_zero.mpr hr2pos.ne'))
      have hpeq := congrArg (fun y : U ↦ y.1.ofLp 0) (hinj heq_in)
      change r / 2 = -(r / 2) at hpeq; linarith
    refine ⟨sPos, hsPos, ?_⟩
    filter_upwards [(isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (mem_ball_self hr)] with x hx
    have hx_lt : |x.1.ofLp 0| < r := by
      have hx' : dist (p (x.1.ofLp 0)) (p 0) < r := by simpa [hp_eta, hx₀_eq] using hx
      rwa [hp_dist, sub_zero] at hx'
    have hcoord : (φ x).1.ofLp 0 = sPos * x.1.ofLp 0 := by
      rcases lt_trichotomy (x.1.ofLp 0) 0 with ht | ht | ht
      · have hrat := hratio (-(r / 2)) (x.1.ofLp 0) (notMem_uIcc_of_gt (by linarith) ht)
          (hmem_u hr2' hx_lt)
        rw [show (⟨p (x.1.ofLp 0), _⟩ : U) = x from Subtype.ext (hp_eta x.1)] at hrat
        exact (div_eq_iff ht.ne).mp (hrat.trans hs_eq.symm)
      · have hx0 : (φ x).1.ofLp 0 = 0 := sq_eq_zero_iff.mp (by simpa [ht] using hsq x)
        rw [ht, hx0, mul_zero]
      · have hrat := hratio (r / 2) (x.1.ofLp 0) (notMem_uIcc_of_lt hr2pos ht)
          (hmem_u hr2 hx_lt)
        rw [show (⟨p (x.1.ofLp 0), _⟩ : U) = x from Subtype.ext (hp_eta x.1)] at hrat
        exact (div_eq_iff ht.ne').mp hrat
    ext i; fin_cases i; simpa [smul_eq_mul] using hcoord
  · let δ : ℝ := min r |x₀.1.ofLp 0|
    have hδ : 0 < δ := lt_min hr (abs_pos.mpr ht₀)
    let s₀ : ℝ := (φ x₀).1.ofLp 0 / x₀.1.ofLp 0
    have hs₀ : s₀ = 1 ∨ s₀ = -1 := sq_eq_one_iff.mp (by
      dsimp [s₀]; rw [div_pow, hsq, div_self (pow_ne_zero 2 ht₀)])
    refine ⟨s₀, hs₀, ?_⟩
    filter_upwards [(isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (mem_ball_self hδ)] with x hx
    have hx_dist : |x.1.ofLp 0 - x₀.1.ofLp 0| < δ := by
      have hx' : dist x.1 x₀.1 < δ := hx
      rwa [← hp_eta x.1, ← hp_eta x₀.1, hp_dist] at hx'
    have hseg (u : ℝ) (hu : u ∈ uIcc (x.1.ofLp 0) (x₀.1.ofLp 0)) : |u - x₀.1.ofLp 0| < δ :=
      ((abs_sub_comm u _).trans_le ((abs_sub_right_of_mem_uIcc hu).trans
        (abs_sub_comm _ _).le)).trans_lt hx_dist
    have hmem_seg (u : ℝ) (hu : u ∈ uIcc (x.1.ofLp 0) (x₀.1.ofLp 0)) :
        p u ∈ (U : Set (EuclideanSpace ℝ (Fin 1))) :=
      hrU (by rw [mem_ball, ← hp_eta x₀.1, hp_dist]; exact (hseg u hu).trans_le (min_le_left _ _))
    have h0_seg : (0 : ℝ) ∉ uIcc (x.1.ofLp 0) (x₀.1.ofLp 0) := fun h0 ↦ by
      have hlt := (hseg 0 h0).trans_le (min_le_right _ _)
      rw [zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
    have hrat := hratio (x.1.ofLp 0) (x₀.1.ofLp 0) h0_seg hmem_seg
    rw [show (⟨p (x.1.ofLp 0), hmem_seg _ left_mem_uIcc⟩ : U) = x from Subtype.ext (hp_eta x.1),
      show (⟨p (x₀.1.ofLp 0), hmem_seg _ right_mem_uIcc⟩ : U) = x₀ from Subtype.ext (hp_eta x₀.1)]
      at hrat
    have hxne : x.1.ofLp 0 ≠ 0 := fun h ↦ h0_seg (h ▸ left_mem_uIcc)
    have hcoord : (φ x).1.ofLp 0 = s₀ * x.1.ofLp 0 := (div_eq_iff hxne).mp hrat.symm
    ext i; fin_cases i; simpa [smul_eq_mul] using hcoord

private theorem halfLine_smul_eventually_eq (C : Geometry.OrbifoldChart Geometry.HalfLine 1)
    (hsq : ∀ (γ : C.IsotropyGroup) (x : C.chartSet),
      ((γ • x).1.ofLp 0) ^ 2 = (x.1.ofLp 0) ^ 2) (γ : C.IsotropyGroup) (x₀ : C.chartOpens) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ (x : C.chartOpens) in 𝓝 x₀,
      ((⟨(γ • (⟨x.1, x.2⟩ : C.chartSet)).1,
        (γ • (⟨x.1, x.2⟩ : C.chartSet)).2⟩ : C.chartOpens) : EuclideanSpace ℝ (Fin 1)) =
        s • (x : EuclideanSpace ℝ (Fin 1)) :=
  eventually_eq_smul_of_sq_eq C.chartOpens
    (fun x ↦ ⟨(γ • (⟨x.1, x.2⟩ : C.chartSet)).1, (γ • (⟨x.1, x.2⟩ : C.chartSet)).2⟩)
    (Continuous.subtype_mk (continuous_subtype_val.comp
      ((continuous_const_smul γ).comp (Continuous.subtype_mk continuous_subtype_val _))) _)
    (fun _ _ hxy ↦ Subtype.ext (congrArg Subtype.val
      (MulAction.injective (β := C.chartSet) γ (Subtype.ext (congrArg Subtype.val hxy)))))
    (fun x ↦ hsq γ ⟨x.1, x.2⟩) x₀

private def halfLineEuclideanOfSqEq (C : Geometry.OrbifoldChart Geometry.HalfLine 1)
    (hsq : ∀ (γ : C.IsotropyGroup) (x : C.chartSet),
      ((γ • x).1.ofLp 0) ^ 2 = (x.1.ofLp 0) ^ 2) :
    OrbifoldRiemannianMetric C where
  metric := ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).ofLE
    le_top).restrictOpenTangentSpace C.chartOpens
  smul_contMDiff := fun γ ↦ (C.contMDiff_smul γ).of_le le_top
  smul_isometry := fun γ x₀ v w ↦ by
    obtain ⟨s, hs_pm, hs⟩ := halfLine_smul_eventually_eq C hsq γ x₀
    let φ : C.chartOpens → C.chartOpens :=
      fun x ↦ ⟨(γ • (⟨x.1, x.2⟩ : C.chartSet)).1, (γ • (⟨x.1, x.2⟩ : C.chartSet)).2⟩
    let toE : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    have hmf (u : TangentSpace (𝓡 1) x₀) : toE (mfderiv (𝓡 1) (𝓡 1) φ x₀ u) = s • toE u := by
      have h1 : toE (mfderiv (𝓡 1) (𝓡 1) (Subtype.val ∘ φ) x₀ u) =
          toE (mfderiv (𝓡 1) (𝓡 1) φ x₀ u) := by
        dsimp only [toE]; exact TauCeti.Manifold.mfderiv_subtype_val_comp_apply u
      let f_sm : C.chartOpens → EuclideanSpace ℝ (Fin 1) :=
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ s • z) ∘ Subtype.val
      have hs_ev : (Subtype.val ∘ φ) =ᶠ[𝓝 x₀] f_sm := hs
      have hmd : HasMFDerivAt (𝓡 1) (𝓡 1) (fun z : EuclideanSpace ℝ (Fin 1) ↦ s • z)
          (x₀ : EuclideanSpace ℝ (Fin 1))
          (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))).const_smul s).hasMFDerivAt
      have h2a : toE (mfderiv (𝓡 1) (𝓡 1) (Subtype.val ∘ φ) x₀ u) =
          toE (mfderiv (𝓡 1) (𝓡 1) f_sm x₀ u) := by
        dsimp only [toE]; exact DFunLike.congr_fun hs_ev.mfderiv_eq u
      have h2b : toE (mfderiv (𝓡 1) (𝓡 1) f_sm x₀ u) = s • toE u := by
        dsimp only [toE, f_sm]
        exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply u).trans
          (DFunLike.congr_fun hmd.mfderiv u)
      exact h1.symm.trans (h2a.trans h2b)
    simp only [Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    change @Inner.inner ℝ (EuclideanSpace ℝ (Fin 1)) _
        (toE (mfderiv (𝓡 1) (𝓡 1) φ x₀ v)) (toE (mfderiv (𝓡 1) (𝓡 1) φ x₀ w)) =
      @Inner.inner ℝ (EuclideanSpace ℝ (Fin 1)) _ (toE v) (toE w)
    rw [hmf v, hmf w, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      show s * s = 1 by rcases hs_pm with rfl | rfl <;> norm_num, one_mul]

/-- The flat Euclidean `Equiv.Perm (Fin 2)` (`ℤ/2ℤ`)-equivariant orbifold Riemannian metric on the
standard half-line orbifold chart
`PaperLib.Geometry.OrbifoldChart.halfLineReflection 1 zero_lt_one`. -/
def halfLineZMod2Euclidean :
    OrbifoldRiemannianMetric (Geometry.OrbifoldChart.halfLineReflection 1 zero_lt_one) :=
  halfLineEuclideanOfSqEq (Geometry.OrbifoldChart.halfLineReflection 1 zero_lt_one) fun γ x ↦ by
    have hp := congrArg Subtype.val
      ((Geometry.OrbifoldChart.halfLineReflection 1 zero_lt_one).proj_smul γ x)
    rwa [Geometry.OrbifoldChart.halfLineReflection_proj_apply 1 zero_lt_one,
      Geometry.OrbifoldChart.halfLineReflection_proj_apply 1 zero_lt_one] at hp

/-- The flat Euclidean `Equiv.Perm (Fin 2)` (`ℤ/2ℤ`)-equivariant orbifold Riemannian metric on the
sub-interval half-line orbifold chart
`PaperLib.Geometry.OrbifoldChart.halfLineReflection (1 / 2) (by norm_num)`. -/
def halfLineSubZMod2Euclidean :
    OrbifoldRiemannianMetric
      (Geometry.OrbifoldChart.halfLineReflection (1 / 2) (by norm_num)) :=
  halfLineEuclideanOfSqEq
    (Geometry.OrbifoldChart.halfLineReflection (1 / 2) (by norm_num)) fun γ x ↦ by
    have hp := congrArg Subtype.val
      ((Geometry.OrbifoldChart.halfLineReflection (1 / 2) (by norm_num)).proj_smul γ x)
    rwa [Geometry.OrbifoldChart.halfLineReflection_proj_apply (1 / 2) (by norm_num),
      Geometry.OrbifoldChart.halfLineReflection_proj_apply (1 / 2) (by norm_num)] at hp

end OrbifoldRiemannianMetric

end OrbifoldMetrics

end PaperLib.ConformalGeometry
