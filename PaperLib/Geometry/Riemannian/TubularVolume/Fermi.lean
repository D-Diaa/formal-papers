/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TubularVolume

import PaperLib.Geometry.Riemannian.CodimOneGauss
import PaperLib.Geometry.Riemannian.DiameterSphere
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.LinearAlgebra.Matrix.Trace.Square
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Fermi Tubular Volume Formula under Constant Mean Curvature

Pure-proof under standard Lean axioms of the Fermi tubular coordinates and the exact tubular
volume formula for
focal-free tubes around closed hypersurfaces with constant mean curvature level sets
(`-Δ s_M = (n - 1) tan s_M`), without assuming global orientability of the hypersurface.

## Main declarations

* `TauCeti.Manifold.isClosedMinimalSubmanifold_of_cmc`
* `TauCeti.Manifold.riemannianVolume_openMetricTube_eq_of_isIsometricEmbedding_of_cmc`
* `TauCeti.Manifold.riemannianVolume_openMetricTube_eq_of_cmc`
* `TauCeti.Manifold.riemannianVolume_openMetricTube_eq_of_isClosedMinimalSubmanifold_of_cmc`
* `TauCeti.Manifold.riemannianVolume_openMetricTube_le_metricTube`
-/

public section

universe u

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 4. Fermi tubular volume formula under constant mean curvature -/

section FermiTubularVolume

private theorem orthonormalBasis_extend_unit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
    (hdim : Module.finrank ℝ V = d + 1) {v : V} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Option (Fin d)) ℝ V, b none = v := by
  have horth_fin : Module.finrank ℝ (Submodule.span ℝ {v})ᗮ = d := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 :=
      finrank_span_singleton fun h ↦ by rw [h, norm_zero] at hv; norm_num at hv
    omega
  let bOrth := (stdOrthonormalBasis ℝ (Submodule.span ℝ {v})ᗮ).reindex (finCongr horth_fin)
  let e : Option (Fin d) → V := Option.elim' v (fun i ↦ (bOrth i).1)
  have he : Orthonormal ℝ e :=
    ⟨fun k ↦ by cases k <;> [exact hv; exact bOrth.orthonormal.1 _], fun k l hkl ↦ by
      cases k <;> cases l
      · exact absurd rfl hkl
      · exact (bOrth _).2 v (Submodule.mem_span_singleton_self v)
      · rw [real_inner_comm]; exact (bOrth _).2 v (Submodule.mem_span_singleton_self v)
      · exact bOrth.orthonormal.2 fun h ↦ hkl (congrArg some h)⟩
  let bRaw := basisOfLinearIndependentOfCardEqFinrank he.linearIndependent
    (by rw [Fintype.card_option, Fintype.card_fin, hdim])
  exact ⟨bRaw.toOrthonormalBasis (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact he),
    by simp [Basis.coe_toOrthonormalBasis, bRaw, coe_basisOfLinearIndependentOfCardEqFinrank, e]⟩

private theorem exists_open_nhds_unitNormal_of_focalFree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    (x₀ : X) :
    ∃ (U : Set X) (w : ∀ x : X, TangentSpace I (f x)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (chartAt (EuclideanSpace ℝ (Fin (n - 1))) x₀).source ∧
      ContMDiffOn (𝓡 (n - 1)) I.tangent 2 (fun x ↦ TotalSpace.mk' E (f x) (w x)) U ∧
      ∀ x ∈ U, w x ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ ∧
        ‖w x‖ = 1 := by
  obtain ⟨_, _, _, hloc_ρ, _⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  obtain ⟨ρ, hρ_cd, hρ_eik⟩ := hloc_ρ (f x₀) (hS ▸ Set.mem_range_self x₀)
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := (3 : ℕ∞ω)) (by simp)).mp
      (hρ_cd.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))))
  obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := _root_.mem_nhds_iff.mp hρ_eik
  let U : Set X :=
    (chartAt (EuclideanSpace ℝ (Fin (n - 1))) x₀).source ∩ f ⁻¹' (V ∩ V₀)
  have hU_open : IsOpen U :=
    (chartAt (EuclideanSpace ℝ (Fin (n - 1))) x₀).open_source.inter
      ((hV_open.inter hV₀_open).preimage hf.contMDiff.continuous)
  have hxU : x₀ ∈ U := ⟨mem_chart_source _ x₀, hxV, hxV₀⟩
  have _ : IsManifold I ((2 : ℕ∞ω) + 1) M :=
    IsManifold.of_le (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  refine ⟨U, fun x ↦ mgradient I ρ (f x), hU_open, hxU, inter_subset_left, ?_,
    fun x hx ↦ ?_⟩
  · intro x hx
    have hρ3 : ContMDiffAt I 𝓘(ℝ) ((2 : ℕ∞ω) + 1) ρ (f x) :=
      (hV_sub hx.2.1).of_le (by norm_num)
    have hG := contMDiffAt_mgradient (n := (2 : ℕ∞ω)) hρ3
    exact (hG.comp x (hf.contMDiff.of_le (by simp)).contMDiffAt).contMDiffWithinAt
  · have heik_x : ∀ᶠ y in 𝓝 (f x),
        ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y| :=
      Filter.eventually_of_mem (hV₀_open.mem_nhds hx.2.2) hV₀_sub
    have hρ1 : ContMDiffAt I 𝓘(ℝ) 1 ρ (f x) :=
      (hV_sub hx.2.1).of_le (by simp)
    exact ⟨mgradient_signedDist_mem_orthogonal (hf.contMDiff.of_le (by simp)) hS hρ1 heik_x,
      (hV₀_sub hx.2.2).1⟩

private theorem contMDiff_normalGeodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (p : M) (v : TangentSpace I p) :
    ContMDiff 𝓘(ℝ) I (∞ : ℕ∞ω) (fun s : ℝ ↦ riemannianExp I M p (s • v)) := by
  have hinterval : geodesicInterval I M p v = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) p),
      Set.preimage_univ]
  rw [show (fun s : ℝ ↦ riemannianExp I M p (s • v)) = maximalGeodesic I M p v from
    funext fun s ↦ riemannianExp_smul p v s]
  exact contMDiffOn_univ.mp <|
    (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v
      |>.isGeodesicCurveOn.contMDiffOn_infty.mono (by rw [hinterval]))

private theorem immersionMeanCurvature_eq_zero_of_cmc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X] [IsManifold (𝓡 (n - 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S)) :
    ∀ x : X, immersionMeanCurvature (𝓡 (n - 1)) I f x = 0 := by
  intro x
  by_cases hn_eq : n = 1
  · subst hn_eq
    rw [immersionMeanCurvature_def]
    exact Finset.sum_eq_zero fun i _ ↦
      Fin.elim0 ((by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin] :
        Module.finrank ℝ (TangentSpace (𝓡 0) x) = 0) ▸ i)
  have _ : T2Space X := hf.isEmbedding.t2Space
  obtain ⟨hδ₀, hsM_cd, _, hloc_ρ, _⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  obtain ⟨ρ, hρ_cd, hρ_eik⟩ := hloc_ρ (f x) (hS ▸ Set.mem_range_self x)
  let ν : TangentSpace I (f x) := mgradient I ρ (f x)
  have hν_orth : ν ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ :=
    mgradient_signedDist_mem_orthogonal (hf.contMDiff.of_le (by simp)) hS
      (hρ_cd.of_le (by simp)) hρ_eik
  have hν_norm : ‖ν‖ = 1 := hρ_eik.self_of_nhds.1
  let γ : ℝ → M := fun s ↦ riemannianExp I M (f x) (s • ν)
  have hγ_cd := contMDiff_normalGeodesic (I := I) (f x) ν
  obtain ⟨ε₀, hε₀, hγ_int, hγ_dist⟩ :=
    normalGeodesic_isMIntegralCurveOn_near_zero (hS ▸ Set.mem_range_self x) hρ_cd hρ_eik
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := (2 : ℕ∞ω)) (by norm_num)).mp
      (hρ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))))
  obtain ⟨G, hG⟩ := (show ContMDiffOn I 𝓘(ℝ) (2 : ℕ∞) ρ V from
    fun y hy ↦ (hV_sub hy).contMDiffWithinAt).exists_contMDiffMap_eventuallyEq
    (hV_open.mem_nhds hpV)
  obtain ⟨V₀, hV₀_sub, hV₀_open, hpV₀⟩ := _root_.mem_nhds_iff.mp hρ_eik
  have hγ0 : γ 0 = f x := by simp [γ]
  have hγ_tend0 : Tendsto γ (𝓝[>] 0) (𝓝 (f x)) := by
    rw [← hγ0]
    exact hγ_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε₁, hε₁, hε₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hγ_cd.continuous.continuousAt.preimage_mem_nhds
      (show (V ∩ V₀) ∈ 𝓝 (γ 0) by
        rw [hγ0]; exact (hV_open.inter hV₀_open).mem_nhds ⟨hpV, hpV₀⟩))
  let ε : ℝ := min (min ε₀ ε₁) δ
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) hδ₀
  have hγ_inV : ∀ s ∈ Ioo (-ε) ε, γ s ∈ V ∩ V₀ := fun s hs ↦
    hε₁_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact abs_lt.mpr
        ⟨by linarith [hs.1, min_le_right ε₀ ε₁, min_le_left (min ε₀ ε₁) δ],
         by linarith [hs.2, min_le_right ε₀ ε₁, min_le_left (min ε₀ ε₁) δ]⟩)
  have hργ_deriv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (ρ ∘ γ) 1 s := fun s hs ↦ by
    have hs_oo : s ∈ Ioo (-ε₀) ε₀ :=
      ⟨by linarith [hs.1, min_le_left ε₀ ε₁, min_le_left (min ε₀ ε₁) δ],
        by linarith [hs.2, min_le_left ε₀ ε₁, min_le_left (min ε₀ ε₁) δ]⟩
    have hvel : curveVelocity I γ s = mgradient I ρ (γ s) := by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
        ((hγ_int s hs_oo).hasMFDerivAt (isOpen_Ioo.mem_nhds hs_oo)).hasMFDerivWithinAt
        uniqueDiffWithinAt_univ
    have h1 := hasDerivAt_comp_curve
      ((hV_sub (hγ_inV s hs).1).mdifferentiableAt two_ne_zero)
      (hasMFDerivAt_curveVelocity (hγ_cd.mdifferentiable (by simp) s))
    rw [hvel, ← inner_mgradient, real_inner_self_eq_norm_sq,
      (hV₀_sub (hγ_inV s hs).2).1, one_pow] at h1
    exact h1
  have hργ_0 : (ρ ∘ γ) 0 = 0 := by
    change ρ (γ 0) = 0; rw [hγ0]
    have hd := hρ_eik.self_of_nhds.2
    rw [Metric.infDist_zero_of_mem (hS ▸ Set.mem_range_self x)] at hd
    exact abs_eq_zero.mp hd.symm
  have hργ_eq : ∀ s ∈ Ioo (-ε) ε, ρ (γ s) = s := fun s hs ↦ by
    let g : ℝ → ℝ := fun r ↦ (ρ ∘ γ) r - id r
    have hg : ∀ t ∈ Ioo (-ε) ε, HasDerivAt g 0 t := fun t ht ↦ by
      simpa only [sub_self] using (hργ_deriv t ht).fun_sub (hasDerivAt_id t)
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg t ht).deriv) hs ⟨neg_lt_zero.mpr hε, hε⟩
    have hg0 : g 0 = 0 := by simp only [g, Function.comp_apply, id_eq, sub_zero]; exact hργ_0
    exact sub_eq_zero.mp (hconst.trans hg0)
  have hS_closed : IsClosed S := hS ▸ hf.isClosedEmbedding.isClosed_range
  have hU_open : IsOpen (openMetricTube M S δ \ S) := (isOpen_openMetricTube S δ).sdiff hS_closed
  have hG_tend : Tendsto (fun s ↦ laplaceBeltrami I G (γ s)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun s ↦ -(((n : ℝ) - 1) * Real.tan s)) (𝓝[>] 0) (𝓝 0) := by
      have htan : ContinuousWithinAt Real.tan (Ioi 0) 0 :=
        (Real.continuousAt_tan.mpr (by simp [Real.cos_zero])).continuousWithinAt
      simpa using (htan.tendsto.const_mul ((n : ℝ) - 1)).neg
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε, hγ_tend0.eventually hG.eventuallyEq_nhds] with s hs hsG
    have hs_oo : s ∈ Ioo (-ε) ε := ⟨by linarith [hs.1], hs.2⟩
    have hs_δ : s ∈ Ioo 0 δ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hs_V := hγ_inV s hs_oo
    have hρ_pos : 0 < ρ (γ s) := by linarith [hs.1, hργ_eq s hs_oo]
    have hsM_eq : (fun z ↦ Metric.infDist z S) =ᶠ[𝓝 (γ s)] ρ :=
      Filter.eventually_of_mem (Filter.inter_mem (hV₀_open.mem_nhds hs_V.2)
        ((hV_sub hs_V.1).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hρ_pos)))
        fun z ⟨hz₀, hz_pos⟩ ↦ by
          change Metric.infDist z S = ρ z
          rw [(hV₀_sub hz₀).2, abs_of_pos hz_pos]
    have hγs_mem : γ s ∈ openMetricTube M S δ \ S := by
      have hd := (hV₀_sub hs_V.2).2
      rw [hργ_eq s hs_oo, abs_of_pos hs.1] at hd
      refine ⟨by simpa [mem_openMetricTube, hd] using hs_δ.2, fun hm ↦ ?_⟩
      rw [Metric.infDist_zero_of_mem hm] at hd; linarith [hs.1]
    have hlap_eq := laplaceBeltrami_congr_of_eventuallyEq (hsG.trans hsM_eq.symm)
      (G.contMDiff.of_le (by simp)).contMDiffAt
      ((hsM_cd.contMDiffAt (hU_open.mem_nhds hγs_mem)).of_le (by simp))
    have hd_s : Metric.infDist (γ s) S = s := by
      rw [(hV₀_sub hs_V.2).2, hργ_eq s hs_oo, abs_of_pos hs.1]
    have hcmc_s := hcmc (γ s) hγs_mem
    rw [hd_s] at hcmc_s
    rw [hlap_eq]
    linarith
  have hG_fx : laplaceBeltrami I G (f x) = 0 :=
    tendsto_nhds_unique
      (((continuous_laplaceBeltrami G.contMDiff).continuousAt.tendsto.comp hγ_tend0))
      hG_tend
  have hρ_lap : laplaceBeltrami I ρ (f x) = 0 :=
    (laplaceBeltrami_congr_of_eventuallyEq hG (G.contMDiff.of_le (by simp)).contMDiffAt
      (hρ_cd.of_le (by simp))).symm.trans hG_fx
  have hcodim : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) + 1 := by
    rw [hn, finrank_euclideanSpace_fin]; omega
  have hcomp_zero : ρ ∘ f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    (hf.contMDiff.continuous.continuousAt.tendsto.eventually hρ_eik).mono fun z ⟨_, hz⟩ ↦ by
      rw [Metric.infDist_zero_of_mem (hS ▸ Set.mem_range_self z)] at hz
      exact abs_eq_zero.mp hz.symm
  have hρ2 : ContMDiffAt I 𝓘(ℝ) 2 ρ (f x) := hρ_cd.of_le (by simp)
  have hlap_tang : laplaceBeltrami (𝓡 (n - 1)) (ρ ∘ f) x = 0 := by
    by_cases h1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))
    · rw [laplaceBeltrami_congr_of_eventuallyEq hcomp_zero
        (hρ2.comp x (hf.contMDiff.of_le (by simp)).contMDiffAt) contMDiffAt_const,
        laplaceBeltrami_const]
    · rw [laplaceBeltrami_eq_sum_hessian (𝓡 (n - 1)) (ρ ∘ f) x
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (n - 1)) x))]
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 ((by
        rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega :
          Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x) = 0) ▸ i)
  have hdecomp := laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
    (hf.isIsometricImmersion.of_le (by simp)) hρ2 hcodim hν_orth hν_norm
  rw [hρ_lap, hlap_tang,
    hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1) hρ2
      (hρ_eik.mono fun _ hy ↦ by dsimp only; rw [hy.1, one_pow]) _,
    zero_add, zero_add, show inner ℝ (mgradient I ρ (f x)) ν = 1 from by
      change inner ℝ ν ν = 1; rw [real_inner_self_eq_norm_sq, hν_norm, one_pow],
    mul_one] at hdecomp
  have hsc_eq : scalarMeanCurvature (𝓡 (n - 1)) I f x ν =
      -inner ℝ (immersionMeanCurvature (𝓡 (n - 1)) I f x) ν := by
    have hdiag : ∀ u, manifoldSecondFundamentalForm (𝓡 (n - 1)) I f x u u =
        immersionSecondFundamentalFormDiag (𝓡 (n - 1)) I f x u := fun u ↦ by
      rw [manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
        (hf.contMDiff.of_le (by simp)).contMDiffAt u, immersionSecondFundamentalFormDiag_def]
    simp only [scalarMeanCurvature_def, scalarSecondFundamentalForm_def, hdiag,
      Finset.sum_neg_distrib]
    rw [← sum_inner, ← immersionMeanCurvature_def]
  have hinner_H : inner ℝ (immersionMeanCurvature (𝓡 (n - 1)) I f x) ν = 0 := by linarith
  have hdim_orth :
      Module.finrank ℝ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hf.isIsometricImmersion x).mpr hcodim
  rw [eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth hν_orth hν_norm
    (immersionMeanCurvature_mem_orthogonal (𝓡 (n - 1)) I f x), hinner_H, zero_smul]

/-- Constant mean curvature `-Δ s_M = (n - 1) tan s_M` on the punctured open focal-free tube around
a compact smooth isometric hypersurface `f : X → M` (`S = Set.range f`) forces `S` to be a closed
minimal hypersurface. -/
theorem isClosedMinimalSubmanifold_of_cmc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X] [IsManifold (𝓡 (n - 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S)) :
    IsClosedMinimalSubmanifold I M (n - 1) S :=
  let _ : T2Space X := hf.isEmbedding.t2Space
  isClosedMinimalSubmanifold_of_isIsometricEmbedding hf hS
    (immersionMeanCurvature_eq_zero_of_cmc hn hn1 hf hS hff hcmc)

private theorem leviCivitaConnection_mgradient_eq_neg_tan_smul_of_cmc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hδπ : δ < Real.pi / 2)
    (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S))
    {y : M} (hy : y ∈ openMetricTube M S δ \ S) {v : TangentSpace I y}
    (hv : inner ℝ v (mgradient I (fun z ↦ Metric.infDist z S) y) = 0) :
    leviCivitaConnection I M (mgradient I (fun z ↦ Metric.infDist z S)) y v =
      (-Real.tan (Metric.infDist y S)) • v := by
  let s_M : M → ℝ := fun z ↦ Metric.infDist z S
  have hS_closed : IsClosed S := hS ▸ hf.isClosedEmbedding.isClosed_range
  have hS_ne : S.Nonempty := ⟨f (Classical.arbitrary X), hS ▸ Set.mem_range_self _⟩
  have hU_open : IsOpen (openMetricTube M S δ \ S) := (isOpen_openMetricTube S δ).sdiff hS_closed
  obtain ⟨hδ₀, hsM_cd, hsM_norm, _, _⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  obtain ⟨F, hF⟩ := hsM_cd.exists_contMDiffMap_eventuallyEq (hU_open.mem_nhds hy)
  have hF_grad : mgradient I F y = mgradient I s_M y := mgradient_eq_of_eventuallyEq hF
  have hF_norm : ‖mgradient I F y‖ = 1 := hF_grad ▸ hsM_norm y hy
  have hF_sq : (fun z ↦ ‖mgradient I F z‖ ^ 2) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    (hF.eventuallyEq_nhds.and (hU_open.mem_nhds hy)).mono fun z ⟨hz, hzU⟩ ↦ by
      dsimp only; rw [mgradient_eq_of_eventuallyEq (I := I) hz, hsM_norm z hzU, one_pow]
  have hF_lap : laplaceBeltrami I F y = laplaceBeltrami I s_M y :=
    laplaceBeltrami_congr_of_eventuallyEq hF (F.contMDiff.of_le (by simp)).contMDiffAt
      ((hsM_cd.contMDiffAt (hU_open.mem_nhds hy)).of_le (by simp))
  obtain ⟨b, hb⟩ := orthonormalBasis_extend_unit (V := TangentSpace I y) (d := n - 1)
    (by rw [TauCeti.finrank_tangentSpace, hn]; omega) hF_norm
  have hhess_none : ∀ w, hessian I F y (b none) w = 0 := fun w ↦ by
    rw [hb]
    exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1)
      (F.contMDiff.of_le (by simp)).contMDiffAt hF_sq w
  have hhess_none_r : ∀ w, hessian I F y w (b none) = 0 := fun w ↦ by
    rw [hessian_symm y (F.contMDiff.of_le (by simp)).contMDiffAt]; exact hhess_none w
  let t : ℝ := s_M y
  have ht_mem : t ∈ Ioo 0 δ :=
    ⟨(hS_closed.notMem_iff_infDist_pos hS_ne).mp hy.2, mem_openMetricTube.mp hy.1⟩
  obtain ⟨x, ν, hν_orth, hν_norm, hγt⟩ :=
    exists_normalGeodesic_of_mem_openMetricTube hn hn1 hf hS hff hy
  obtain ⟨hγ_dist, hγ_vel⟩ :=
    normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff x hν_orth hν_norm
  let γ : ℝ → M := fun s ↦ riemannianExp I M (f x) (s • ν)
  have hγ_cd := contMDiff_normalGeodesic (I := I) (f x) ν
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ_cd.mdifferentiable (by simp) t
  have hcos_ne : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht_mem.1], ht_mem.2.trans hδπ⟩).ne'
  have hmvd : mvfderiv I (laplaceBeltrami I F) y (mgradient I F y) =
      -((n : ℝ) - 1) * (1 + Real.tan t ^ 2) := by
    have hγt_eq : γ t = y := hγt
    have hvel_t : curveVelocity I γ t = mgradient I F y := by
      rw [hF_grad, ← hγt_eq]; exact hγ_vel t ht_mem
    have hcomp_d := hasDerivAt_comp_curve ((contMDiff_laplaceBeltrami (n := 1) (m := ∞) (k := ∞)
      (by simp) (by simp) (F.contMDiff.of_le (by simp))).mdifferentiable one_ne_zero (γ t))
      (hasMFDerivAt_curveVelocity hγ_diff)
    rw [hγt_eq, hvel_t] at hcomp_d
    have htan_d : HasDerivAt (fun s ↦ -(((n : ℝ) - 1) * Real.tan s))
        (-((n : ℝ) - 1) * (1 + Real.tan t ^ 2)) t := by
      have h := ((Real.hasDerivAt_tan hcos_ne).const_mul ((n : ℝ) - 1)).neg
      refine h.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq]
      ring
    have hev : (fun s ↦ laplaceBeltrami I F (γ s)) =ᶠ[𝓝 t]
        fun s ↦ -(((n : ℝ) - 1) * Real.tan s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_mem,
        hγ_diff.continuousAt.tendsto.eventually (by rw [hγt_eq]; exact hF.eventuallyEq_nhds),
        hγ_diff.continuousAt.tendsto.eventually
          (by rw [hγt_eq]; exact hU_open.mem_nhds hy)] with s hs hsF hsU
      have hs_eq := laplaceBeltrami_congr_of_eventuallyEq hsF
        (F.contMDiff.of_le (by simp)).contMDiffAt
        ((hsM_cd.contMDiffAt (hU_open.mem_nhds hsU)).of_le (by simp))
      have hcs := hcmc (γ s) hsU
      change -laplaceBeltrami I s_M (γ s) = ((n : ℝ) - 1) * Real.tan (s_M (γ s)) at hcs
      have hds : s_M (γ s) = s := hγ_dist s (Ioo_subset_Ico_self hs)
      rw [hds] at hcs
      rw [hs_eq]; linarith
    exact (hcomp_d.congr_of_eventuallyEq hev.symm).unique htan_d
  have hboch := laplaceBeltrami_norm_sq_mgradient F.contMDiff y b
  rw [← laplaceBeltrami_congr_of_eventuallyEq hF_sq.symm contMDiffAt_const
      (contMDiffAt_const.congr_of_eventuallyEq hF_sq),
    laplaceBeltrami_const, hmvd] at hboch
  have hRic_y : (n : ℝ) - 1 ≤ (leviCivitaConnection I M).ricciTensor y
      (mgradient I F y) (mgradient I F y) := by
    simpa [hF_norm] using hRic y (mgradient I F y)
  have hsum_opt : ∑ i : Option (Fin (n - 1)), ∑ j : Option (Fin (n - 1)),
      hessian I F y (b i) (b j) ^ 2 =
      ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), hessian I F y (b (some i)) (b (some j)) ^ 2 := by
    rw [Fintype.sum_option]
    simp_rw [hhess_none, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add,
      Fintype.sum_option, hhess_none_r, zero_pow two_ne_zero, zero_add]
  have hsq_le : ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
      hessian I F y (b (some i)) (b (some j)) ^ 2 ≤
      (Fintype.card (Fin (n - 1)) : ℝ) * (-Real.tan t) ^ 2 := by
    rw [← hsum_opt, Fintype.card_fin, Nat.cast_pred hn1, neg_sq]
    linarith
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    fun i j ↦ hessian I F y (b (some i)) (b (some j))
  have hA_tr : A.trace = (Fintype.card (Fin (n - 1)) : ℝ) * (-Real.tan t) := by
    have htr : ∑ i : Fin (n - 1), hessian I F y (b (some i)) (b (some i)) =
        laplaceBeltrami I s_M y := by
      rw [← hF_lap, laplaceBeltrami_eq_sum_hessian I F y b, Fintype.sum_option,
        hhess_none, zero_add]
    have hcmcy := hcmc y hy
    change -laplaceBeltrami I s_M y = ((n : ℝ) - 1) * Real.tan t at hcmcy
    change ∑ i : Fin (n - 1), hessian I F y (b (some i)) (b (some i)) = _
    rw [htr, Fintype.card_fin, Nat.cast_pred hn1]
    linarith
  have hA_eq := Matrix.eq_scalar_of_trace_eq_of_sum_sq_le A (-Real.tan t) hA_tr hsq_le
  have hF_cov : ∀ w, inner ℝ w (mgradient I F y) = 0 →
      leviCivitaConnection I M (mgradient I F) y w = (-Real.tan t) • w := fun w hw ↦ by
    have hw_exp : w = ∑ i : Fin (n - 1), inner ℝ (b (some i)) w • b (some i) := by
      have hrepr := (b.sum_repr' w).symm
      rw [Fintype.sum_option, hb, real_inner_comm, hw, zero_smul, zero_add] at hrepr
      exact hrepr
    have hbasis : ∀ i : Fin (n - 1),
        leviCivitaConnection I M (mgradient I F) y (b (some i)) =
          (-Real.tan t) • b (some i) := fun i ↦ by
      apply b.repr.injective
      ext k
      rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, ← hessian_def,
        inner_smul_right]
      cases k with
      | none =>
        rw [hhess_none_r, real_inner_comm,
          orthonormal_iff_ite.mp b.orthonormal (some i) none, ite_eq_right (by simp), mul_zero]
      | some j =>
        have hij := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ ↦ M i j) hA_eq
        simp only [A, Matrix.scalar_apply, Matrix.diagonal_apply] at hij
        rw [hij, real_inner_comm, orthonormal_iff_ite.mp b.orthonormal (some i) (some j)]
        simp
    calc leviCivitaConnection I M (mgradient I F) y w
        = ∑ i : Fin (n - 1), inner ℝ (b (some i)) w •
            leviCivitaConnection I M (mgradient I F) y (b (some i)) := by
          conv_lhs => rw [hw_exp]
          simp only [map_sum, map_smul]
      _ = ∑ i : Fin (n - 1), inner ℝ (b (some i)) w • ((-Real.tan t) • b (some i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hbasis i]
      _ = (-Real.tan t) • w := by
          conv_rhs => rw [hw_exp]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have hcov_eq : leviCivitaConnection I M (mgradient I F) y v =
      leviCivitaConnection I M (mgradient I s_M) y v := by
    have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M :=
      by simpa using (inferInstance : IsManifold I ∞ M)
    have _ : IsManifold I ((2 : ℕ∞ω) + 1) M :=
      IsManifold.of_le (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
    have hGF : MDiffAt (T% (mgradient I F)) y :=
      (contMDiff_mgradient (n := (∞ : ℕ∞ω)) F.contMDiff).mdifferentiable (by simp) y
    have hGsM_on : ContMDiffOn I I.tangent 2
        (fun z ↦ TotalSpace.mk' E z (mgradient I s_M z)) (openMetricTube M S δ \ S) := by
      intro z hz
      have hz_cd : ContMDiffAt I 𝓘(ℝ) ((2 : ℕ∞ω) + 1) s_M z :=
        (hsM_cd.contMDiffAt (hU_open.mem_nhds hz)).of_le
          (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
      exact (contMDiffAt_mgradient (n := (2 : ℕ∞ω)) hz_cd).contMDiffWithinAt
    have hGsM : MDiffAt (T% (mgradient I s_M)) y :=
      (hGsM_on.contMDiffAt (hU_open.mem_nhds hy)).mdifferentiableAt (by simp)
    have heq_grad : mgradient I F =ᶠ[𝓝 y] mgradient I s_M :=
      hF.eventuallyEq_nhds.mono fun z hz ↦ mgradient_eq_of_eventuallyEq hz
    exact congrArg (· v)
      ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hGF hGsM Filter.univ_mem heq_grad)
  calc leviCivitaConnection I M (mgradient I s_M) y v
      = leviCivitaConnection I M (mgradient I F) y v := hcov_eq.symm
    _ = (-Real.tan t) • v := hF_cov v (by rwa [hF_grad])

private theorem extChartAt_symm_mfderiv_injective_and_density
    {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 d) x)]
    (x₀ : X) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (extChartAt (𝓡 d) x₀).target) :
    let ψ := (extChartAt (𝓡 d) x₀).symm
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ z) ∧
      riemannianJacobian (I := 𝓡 d) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))) ψ z =
        chartVolumeDensity (I := 𝓡 d) x₀ (ψ z) := by
  intro ψ
  let M' := EuclideanSpace ℝ (Fin d)
  have hψ_src : ψ z ∈ (chartAt M' x₀).source := by
    rw [← extChartAt_source (I := 𝓡 d)]; exact (extChartAt (𝓡 d) x₀).map_target hz
  have hinv : (extChartAt (𝓡 d) x₀ ∘ ψ) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with q hq
    exact (extChartAt (𝓡 d) x₀).right_inv hq
  have hd_ext : MDifferentiableAt (𝓡 d) 𝓘(ℝ, M') (extChartAt (𝓡 d) x₀) (ψ z) :=
    (contMDiffAt_extChartAt' (n := (∞ : ℕ∞ω)) hψ_src).mdifferentiableAt (by simp)
  have hd_ψ : MDifferentiableAt 𝓘(ℝ, M') (𝓡 d) ψ z :=
    ((contMDiffOn_extChartAt_symm (n := (∞ : ℕ∞ω)) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)
  have hcomp_id : mfderiv (𝓡 d) 𝓘(ℝ, M') (extChartAt (𝓡 d) x₀) (ψ z) ∘L
      mfderiv 𝓘(ℝ, M') (𝓡 d) ψ z =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, M') z) := by
    have hcomp_mfd := hd_ext.hasMFDerivAt.comp z hd_ψ.hasMFDerivAt
    exact (hcomp_mfd.congr_of_eventuallyEq hinv.symm).mfderiv.symm.trans mfderiv_id
  have hleft : Function.LeftInverse
      (mfderiv (𝓡 d) 𝓘(ℝ, M') (extChartAt (𝓡 d) x₀) (ψ z))
      (mfderiv 𝓘(ℝ, M') (𝓡 d) ψ z) :=
    fun v ↦ by
    change (mfderiv (𝓡 d) 𝓘(ℝ, M') (extChartAt (𝓡 d) x₀) (ψ z) ∘L
      mfderiv 𝓘(ℝ, M') (𝓡 d) ψ z) v = v
    rw [hcomp_id]; rfl
  refine ⟨hleft.injective, ?_⟩
  · have hjac := riemannianJacobian_finBasis_eq_abs_det_mul_chartVolumeDensity
      (I := 𝓡 d) (f := ψ) (x := z) (α := x₀) hψ_src
    have hdet : |(mfderiv (𝓡 d) 𝓘(ℝ, M') (extChartAt (𝓡 d) x₀) (ψ z) ∘L
        mfderiv 𝓘(ℝ, M') (𝓡 d) ψ z).det| = 1 := by
      rw [hcomp_id]
      change |LinearMap.det
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, M') z)).toLinearMap| = 1
      rw [ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
    rw [← one_mul (chartVolumeDensity (I := 𝓡 d) x₀ (ψ z)), ← hdet]
    exact hjac

private theorem fermiChart_jacobi_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X] [IsManifold (𝓡 (n - 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hδπ : δ < Real.pi / 2)
    (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S))
    (x₀ : X) {U : Set X} (hU_open : IsOpen U)
    (hU_chart : U ⊆ (chartAt (EuclideanSpace ℝ (Fin (n - 1))) x₀).source)
    (w : ∀ x : X, TangentSpace I (f x))
    (hw_cd : ContMDiffOn (𝓡 (n - 1)) I.tangent 2 (fun x ↦ TotalSpace.mk' E (f x) (w x)) U)
    (hw_orth : ∀ x ∈ U, w x ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ)
    (hw_norm : ∀ x ∈ U, ‖w x‖ = 1) :
    let E' := EuclideanSpace ℝ (Fin (n - 1))
    let Ω := extChartAt (𝓡 (n - 1)) x₀ '' U
    let ψ := (extChartAt (𝓡 (n - 1)) x₀).symm
    let Φ : E' × ℝ → M := fun q ↦ riemannianExp I M (f (ψ q.1)) (q.2 • w (ψ q.1))
    ContMDiffOn 𝓘(ℝ, E' × ℝ) I 2 Φ (Ω ×ˢ Set.univ) ∧
      ∀ z ∈ Ω, ∀ t ∈ Ioo 0 δ,
        Function.Injective (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t)) ∧
        riemannianJacobian (I := I)
          ((Module.finBasis ℝ E').prod (Basis.singleton (Fin 1) ℝ)) Φ (z, t) =
          (Real.cos t) ^ (n - 1) * chartVolumeDensity (I := 𝓡 (n - 1)) x₀ (ψ z) := by
  intro E' Ω ψ Φ
  have _ : T2Space X := hf.isEmbedding.t2Space
  have _ : IsManifold I ((2 : ℕ∞ω) + 1) M :=
    IsManifold.of_le (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hU_ext : U ⊆ (extChartAt (𝓡 (n - 1)) x₀).source := by
    simpa only [extChartAt_source] using hU_chart
  have hΩ_eq : Ω = (extChartAt (𝓡 (n - 1)) x₀).target ∩ ψ ⁻¹' U := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(extChartAt (𝓡 (n - 1)) x₀).map_source (hU_ext hx), by
        dsimp only [ψ]
        rwa [Set.mem_preimage, (extChartAt (𝓡 (n - 1)) x₀).left_inv (hU_ext hx)]⟩
    · rintro ⟨hz, hzU⟩
      exact ⟨ψ z, hzU, (extChartAt (𝓡 (n - 1)) x₀).right_inv hz⟩
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hU_open
  have hΩ_target : Ω ⊆ (extChartAt (𝓡 (n - 1)) x₀).target := by
    rw [hΩ_eq]; exact inter_subset_left
  have hψ_U : MapsTo ψ Ω U := fun z hz ↦ by
    rw [hΩ_eq] at hz; exact hz.2
  have hψ_cd : ContMDiffOn 𝓘(ℝ, E') (𝓡 (n - 1)) ∞ ψ Ω :=
    (contMDiffOn_extChartAt_symm x₀).mono hΩ_target
  have hΦ_cd : ContMDiffOn 𝓘(ℝ, E' × ℝ) I 2 Φ (Ω ×ˢ Set.univ) := by
    have hfst : ContMDiffOn 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E') 2 Prod.fst (Ω ×ˢ Set.univ) :=
      (contDiff_fst (𝕜 := ℝ) (E := E') (F := ℝ)).contDiffOn.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E' × ℝ) 𝓘(ℝ) 2 Prod.snd (Ω ×ˢ Set.univ) :=
      (contDiff_snd (𝕜 := ℝ) (E := E') (F := ℝ)).contDiffOn.contMDiffOn
    have hw_fst : ContMDiffOn 𝓘(ℝ, E' × ℝ) I.tangent 2
        (fun q : E' × ℝ ↦ TotalSpace.mk' E (f (ψ q.1)) (w (ψ q.1))) (Ω ×ˢ Set.univ) :=
      hw_cd.comp ((hψ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hfst
        fun q hq ↦ hq.1) fun q hq ↦ hψ_U hq.1
    have hσ_cd : ContMDiffOn 𝓘(ℝ, E' × ℝ) I.tangent 2
        (fun q : E' × ℝ ↦ TotalSpace.mk' E (f (ψ q.1)) (q.2 • w (ψ q.1)))
        (Ω ×ˢ Set.univ) :=
      hsnd.smul_totalSpace hw_fst
    refine (contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M).of_le
      (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hσ_cd fun q _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) (M := M) _),
      Set.mem_univ]
  refine ⟨hΦ_cd, fun z hz t ht ↦ ?_⟩
  let s_M : M → ℝ := fun p ↦ Metric.infDist p S
  have hS_closed : IsClosed S := hS ▸ hf.isClosedEmbedding.isClosed_range
  have hU_M_open : IsOpen (openMetricTube M S δ \ S) :=
    (isOpen_openMetricTube S δ).sdiff hS_closed
  obtain ⟨_, hsM_cd, hsM_norm, _, _⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  let γ : ℝ → M := fun s ↦ Φ (z, s)
  have hγ_mem : ∀ s ∈ Ioo 0 δ, γ s ∈ openMetricTube M S δ \ S := fun s hs ↦ by
    obtain ⟨hd, _⟩ := normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff (ψ z)
      (hw_orth _ (hψ_U hz)) (hw_norm _ (hψ_U hz))
    have hds : Metric.infDist (γ s) S = s := hd s (Ioo_subset_Ico_self hs)
    refine ⟨by simpa [mem_openMetricTube, hds] using hs.2, fun hm ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hm] at hds; linarith [hs.1]
  have hγ_vel : ∀ s ∈ Ioo 0 δ, curveVelocity I γ s = mgradient I s_M (γ s) :=
    (normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff (ψ z)
      (hw_orth _ (hψ_U hz)) (hw_norm _ (hψ_U hz))).2
  have hΦ_diff : MDifferentiableAt 𝓘(ℝ, E' × ℝ) I Φ (z, t) :=
    (hΦ_cd.contMDiffAt
      ((hΩ_open.prod isOpen_univ).mem_nhds ⟨hz, Set.mem_univ t⟩)).mdifferentiableAt
      two_ne_zero
  have hrad : mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (0, 1) = mgradient I s_M (γ t) := by
    have hline : HasDerivAt (fun s : ℝ ↦ (z, s)) ((0 : E'), (1 : ℝ)) t :=
      (hasDerivAt_const t (z : E')).prodMk (hasDerivAt_id t)
    have hcv := hΦ_diff.curveVelocity_comp_mfderiv hline
    change curveVelocity I γ t = mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (0, 1) at hcv
    rw [← hcv, hγ_vel t ht]
  have hjacobi : ∀ v₁ v₂ : E',
      inner ℝ (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (v₁, 0))
        (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (v₂, 0)) =
        (Real.cos t) ^ 2 * inner ℝ (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₁)
          (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₂) ∧
      inner ℝ (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (v₁, 0))
        (mgradient I s_M (γ t)) = 0 := by
    intro v₁ v₂
    let F : E' → ℝ → ℝ → M := fun v r s ↦ Φ (z + r • v, s)
    let J : E' → ∀ s : ℝ, TangentSpace I (γ s) := fun v s ↦
      curveVelocity I (fun r ↦ F v r s) 0
    have hF_cd : ∀ v s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
        (fun p : ℝ × ℝ ↦ F v p.1 p.2) (0, s) := fun v s ↦ by
      have haff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E' × ℝ) 2
          (fun p : ℝ × ℝ ↦ (z + p.1 • v, p.2)) (0, s) :=
        contMDiff_iff_contDiff.mpr (by fun_prop) |>.contMDiffAt
      have hΦ_at : ContMDiffAt 𝓘(ℝ, E' × ℝ) I 2 Φ (z + (0 : ℝ) • v, s) := by
        rw [zero_smul, add_zero]
        exact hΦ_cd.contMDiffAt ((hΩ_open.prod isOpen_univ).mem_nhds ⟨hz, Set.mem_univ s⟩)
      exact hΦ_at.comp (0, s) haff
    have hJ_at : ∀ v (s : ℝ),
        J v s = mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, s) (v, 0) := fun v s ↦ by
      let c : ℝ → E' × ℝ := fun r ↦ (z + r • v, s)
      have hc0 : c 0 = (z, s) := by simp [c]
      have hΦ_s : MDifferentiableAt 𝓘(ℝ, E' × ℝ) I Φ (c 0) := by
        rw [hc0]
        exact (hΦ_cd.contMDiffAt
          ((hΩ_open.prod isOpen_univ).mem_nhds ⟨hz, Set.mem_univ s⟩)).mdifferentiableAt
          two_ne_zero
      have hline : HasDerivAt c (v, (0 : ℝ)) 0 := by
        rw [hasDerivAt_iff_hasFDerivAt]
        exact (((hasFDerivAt_const (𝕜 := ℝ) (z : E') (0 : ℝ)).add
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (v : E'))).prodMk
          (hasFDerivAt_const s (0 : ℝ))).congr_fderiv (by ext <;> simp)
      have hcv := hΦ_s.curveVelocity_comp_mfderiv hline
      rw [hc0] at hcv
      exact hcv
    have hJ_orth : ∀ v, ∀ s ∈ Ioo 0 δ, inner ℝ (J v s) (mgradient I s_M (γ s)) = 0 :=
      fun v s hs ↦ by
      have hev_r : ∀ᶠ r in 𝓝 (0 : ℝ), z + r • v ∈ Ω :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa using hΩ_open.mem_nhds hz)
      let c : ℝ → M := fun r ↦ F v r s
      have hc0 : c 0 = γ s := by simp [c, F, γ]
      have hdist_r : (s_M ∘ c) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ s :=
        hev_r.mono fun r hr ↦
          (normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff (ψ (z + r • v))
            (hw_orth _ (hψ_U hr)) (hw_norm _ (hψ_U hr))).1 s (Ioo_subset_Ico_self hs)
      have hc_diff : MDifferentiableAt 𝓘(ℝ) I c 0 :=
        ((hF_cd v s).comp 0 (contMDiff_iff_contDiff.mpr
          (contDiff_prodMk_left (n := 2) s)).contMDiffAt).mdifferentiableAt two_ne_zero
      have hsM_at : MDifferentiableAt I 𝓘(ℝ) s_M (c 0) := by
        rw [hc0]
        exact (hsM_cd.contMDiffAt (hU_M_open.mem_nhds (hγ_mem s hs))).mdifferentiableAt (by simp)
      have hderiv := hasDerivAt_comp_curve hsM_at (hasMFDerivAt_curveVelocity hc_diff)
      have h0 : HasDerivAt (fun _ : ℝ ↦ s) 0 0 := hasDerivAt_const 0 s
      have hderiv0 := (hderiv.congr_of_eventuallyEq hdist_r.symm).unique h0
      rw [hc0] at hderiv0
      change mvfderiv I s_M (γ s) (J v s) = 0 at hderiv0
      rw [← inner_mgradient (I := I)] at hderiv0
      rwa [real_inner_comm]
    have hJ_ode : ∀ v, ∀ s ∈ Ioo 0 δ,
        alongCurve (leviCivitaConnection I M) γ (J v) s = (-Real.tan s) • J v s :=
      fun v s hs ↦ by
      have hev_r : ∀ᶠ r in 𝓝 (0 : ℝ), z + r • v ∈ Ω :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa using hΩ_open.mem_nhds hz)
      have hcurve : ∀ᶠ r in 𝓝 (0 : ℝ),
          curveVelocity I (F v r) s = mgradient I s_M (F v r s) :=
        hev_r.mono fun r hr ↦ (normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff
          (ψ (z + r • v)) (hw_orth _ (hψ_U hr)) (hw_norm _ (hψ_U hr))).2 s hs
      have hF0 : F v 0 = γ := by ext r; simp [F, γ]
      have hsM_g : MDiffAt (T% (mgradient I s_M)) (F v 0 s) := by
        rw [hF0]
        have hz_cd : ContMDiffAt I 𝓘(ℝ) ((2 : ℕ∞ω) + 1) s_M (γ s) :=
          (hsM_cd.contMDiffAt (hU_M_open.mem_nhds (hγ_mem s hs))).of_le
            (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
        exact (contMDiffAt_mgradient (n := (2 : ℕ∞ω)) hz_cd).mdifferentiableAt (by simp)
      have htor : (leviCivitaConnection I M).IsTorsionFree :=
        (isTorsionFree_iff_torsion_eq_zero _).2
          (isLeviCivitaConnection_leviCivitaConnection I).torsion
      have halong := alongCurve_curveVelocity_eq_covariantDerivative
        (leviCivitaConnection I M) htor (hF_cd v s) hsM_g hcurve
      change alongCurve (leviCivitaConnection I M) (F v 0) _ s =
        leviCivitaConnection I M (mgradient I s_M) (F v 0 s)
          (curveVelocity I (fun r ↦ F v r s) 0) at halong
      rw [hF0] at halong
      change alongCurve (leviCivitaConnection I M) γ (J v) s =
        leviCivitaConnection I M (mgradient I s_M) (γ s) (J v s) at halong
      have hds : Metric.infDist (γ s) S = s :=
        (normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff (ψ z)
          (hw_orth _ (hψ_U hz)) (hw_norm _ (hψ_U hz))).1 s (Ioo_subset_Ico_self hs)
      have htan := leviCivitaConnection_mgradient_eq_neg_tan_smul_of_cmc hn hn1 hf hS hδπ hff hRic
        hcmc (hγ_mem s hs) (hJ_orth v s hs)
      rw [hds] at htan
      exact halong.trans htan
    let P : E' → ∀ s : ℝ, TangentSpace I (γ s) := fun v s ↦ (Real.cos s)⁻¹ • J v s
    have hγ_diff_all : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ) I γ r := fun r ↦
      ((hΦ_cd.contMDiffAt
        ((hΩ_open.prod isOpen_univ).mem_nhds ⟨hz, Set.mem_univ r⟩)).comp r
        (contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)).contMDiffAt
        ).mdifferentiableAt two_ne_zero
    have hJ_sec : ∀ v (r : ℝ),
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (J v) (γ r)) r := fun v r ↦ by
      have hF0 : F v 0 = γ := by ext s; simp [F, γ]
      have h := (hF_cd v r).differentiableAt_sectionCoord_curveVelocity_fst
        (x := γ r) (by rw [hF0]; exact FiberBundle.mem_baseSet_trivializationAt E _ _)
      rwa [hF0] at h
    have hcos_pos_Icc : ∀ r ∈ Icc 0 t, 0 < Real.cos r := fun r hr ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hr.1],
        lt_of_le_of_lt hr.2 (ht.2.trans hδπ)⟩
    have hP_sec : ∀ v, ∀ r ∈ Icc 0 t,
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (P v) (γ r)) r := fun v r hr ↦ by
      have hc : DifferentiableAt ℝ (fun s : ℝ ↦ (Real.cos s)⁻¹) r :=
        Real.differentiableAt_cos.inv (hcos_pos_Icc r hr).ne'
      have hsc : sectionCoord ℝ (F := E) γ (P v) (γ r) =
          (fun s : ℝ ↦ (Real.cos s)⁻¹) • sectionCoord ℝ (F := E) γ (J v) (γ r) :=
        sectionCoord_fun_smul (F := E) γ (J v) (fun s : ℝ ↦ (Real.cos s)⁻¹) (γ r)
      rw [hsc]
      exact hc.smul (hJ_sec v r)
    have hP_along : ∀ v, ∀ s ∈ Ioo 0 t,
        alongCurve (leviCivitaConnection I M) γ (P v) s = 0 := fun v s hs ↦ by
      have hcos_ne : Real.cos s ≠ 0 := (hcos_pos_Icc s (Ioo_subset_Icc_self hs)).ne'
      have hc : HasDerivAt (fun r : ℝ ↦ (Real.cos r)⁻¹)
          (Real.tan s * (Real.cos s)⁻¹) s := by
        have h := (Real.hasDerivAt_cos s).inv hcos_ne
        refine h.congr_deriv ?_
        rw [Real.tan_eq_sin_div_cos]
        ring
      rw [alongCurve_smul (leviCivitaConnection I M) γ (J v) _ hc.differentiableAt (hJ_sec v s),
        hc.deriv, hJ_ode v s ⟨hs.1, hs.2.trans ht.2⟩, smul_smul, ← add_smul]
      have hzero : Real.tan s * (Real.cos s)⁻¹ + (Real.cos s)⁻¹ * -Real.tan s = 0 := by ring
      rw [hzero, zero_smul]
    have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
    have hinner_diff : ContinuousOn (fun r ↦ inner ℝ (P v₁ r) (P v₂ r)) (Icc 0 t) :=
      fun r hr ↦ (hmc.differentiableAt_inner (hγ_diff_all r) (hP_sec v₁ r hr)
        (hP_sec v₂ r hr)).continuousAt.continuousWithinAt
    have hinner_hasDeriv : ∀ r ∈ Ioo 0 t,
        HasDerivAt (fun s ↦ inner ℝ (P v₁ s) (P v₂ s)) 0 r := fun r hr ↦ by
      have h1 := hP_sec v₁ r (Ioo_subset_Icc_self hr)
      have h2 := hP_sec v₂ r (Ioo_subset_Icc_self hr)
      have hd := (hmc.differentiableAt_inner (hγ_diff_all r) h1 h2).hasDerivAt
      have hz0 : deriv (fun s ↦ inner ℝ (P v₁ s) (P v₂ s)) r = 0 := by
        rw [hmc.deriv_inner_alongCurve (hγ_diff_all r) h1 h2,
          hP_along v₁ r hr, hP_along v₂ r hr, inner_zero_left, inner_zero_right, add_zero]
      rwa [hz0] at hd
    have hinner_const : inner ℝ (P v₁ t) (P v₂ t) = inner ℝ (P v₁ 0) (P v₂ 0) := by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
        (fun r ↦ inner ℝ (P v₁ r) (P v₂ r)) (fun _ ↦ 0) ht.1 hinner_diff hinner_hasDeriv
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht.1.ne'))
    have hJ0 : ∀ v, J v 0 = mfderiv (𝓡 (n - 1)) I f (ψ z)
        (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v) := fun v ↦ by
      have hF0 : (fun r ↦ F v r 0) = fun r ↦ f (ψ (z + r • v)) := by
        ext r; simp [F, Φ]
      let c : ℝ → E' := fun r ↦ z + r • v
      have hc0 : c 0 = z := by simp [c]
      have hψ_diff : MDifferentiableAt 𝓘(ℝ, E') (𝓡 (n - 1)) ψ (c 0) := by
        rw [hc0]
        exact (hψ_cd.contMDiffAt (hΩ_open.mem_nhds hz)).mdifferentiableAt (by simp)
      have hf_diff : MDifferentiableAt (𝓡 (n - 1)) I f (ψ (c 0)) :=
        hf.contMDiff.mdifferentiable (by simp) _
      have hline : HasDerivAt c v 0 := by
        rw [hasDerivAt_iff_hasFDerivAt]
        exact ((hasFDerivAt_const (𝕜 := ℝ) (z : E') (0 : ℝ)).add
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (v : E'))).congr_fderiv
          (by ext; simp)
      have hcv := (hf_diff.comp (c 0) hψ_diff).curveVelocity_comp_mfderiv hline
      rw [mfderiv_comp (c 0) hf_diff hψ_diff, hc0] at hcv
      change curveVelocity I (fun r ↦ F v r 0) 0 = _
      rw [hF0]
      exact hcv
    have hP0_inner : inner ℝ (P v₁ 0) (P v₂ 0) =
        inner ℝ (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₁)
          (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₂) := by
      have hγ0 : γ 0 = f (ψ z) := by simp [γ, Φ]
      dsimp only [P]
      rw [Real.cos_zero, inv_one, one_smul, one_smul]
      have hinner : ∀ {p₁ p₂ : M} (_ : p₁ = p₂) (u₁ w₁ : TangentSpace I p₁)
          (u₂ w₂ : TangentSpace I p₂), HEq u₁ u₂ → HEq w₁ w₂ →
          inner ℝ u₁ w₁ = inner ℝ u₂ w₂ := by
        rintro p₁ _ rfl u₁ w₁ _ _ ⟨⟩ ⟨⟩; rfl
      refine (hinner hγ0 (J v₁ 0) (J v₂ 0)
        (mfderiv (𝓡 (n - 1)) I f (ψ z) (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₁))
        (mfderiv (𝓡 (n - 1)) I f (ψ z) (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₂))
        (heq_of_eq (hJ0 v₁)) (heq_of_eq (hJ0 v₂))).trans ?_
      exact hf.inner_mfderiv (ψ z) _ _
    have hcos_t_ne : Real.cos t ≠ 0 := (hcos_pos_Icc t ⟨ht.1.le, le_rfl⟩).ne'
    have hPt_inner : inner ℝ (P v₁ t) (P v₂ t) =
        (Real.cos t)⁻¹ ^ 2 * inner ℝ (J v₁ t) (J v₂ t) := by
      simp only [P, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hPt_inner, hP0_inner] at hinner_const
    refine ⟨?_, ?_⟩
    · rw [← hJ_at v₁ t, ← hJ_at v₂ t]
      calc inner ℝ (J v₁ t) (J v₂ t)
          = (Real.cos t) ^ 2 * ((Real.cos t)⁻¹ ^ 2 * inner ℝ (J v₁ t) (J v₂ t)) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcos_t_ne, one_pow, one_mul]
        _ = (Real.cos t) ^ 2 * inner ℝ (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₁)
              (mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z v₂) := by rw [hinner_const]
    · rw [← hJ_at v₁ t]
      exact hJ_orth v₁ t ht
  obtain ⟨hψ_inj, hψ_jac⟩ :=
    extChartAt_symm_mfderiv_injective_and_density x₀ (hΩ_target hz)
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans hδπ⟩
  let D : E' × ℝ →L[ℝ] TangentSpace I (Φ (z, t)) := mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t)
  refine ⟨?_, ?_⟩
  · rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ hD
    let dv : TangentSpace 𝓘(ℝ, E' × ℝ) (z, t) := ((v₁, c₁) : E' × ℝ) - (v₂, c₂)
    have hsub : D dv = 0 := by dsimp only [dv]; rw [D.map_sub, sub_eq_zero]; exact hD
    have hsplit : dv =
        ((v₁ - v₂, (0 : ℝ)) : E' × ℝ) +
          (c₁ - c₂) • ((0, (1 : ℝ)) : E' × ℝ) := by
      apply Prod.ext <;> simp [dv]
    rw [hsplit, D.map_add, D.map_smul] at hsub
    have hD_orth : inner ℝ (D (v₁ - v₂, (0 : ℝ))) (mgradient I s_M (γ t)) = 0 :=
      (hjacobi (v₁ - v₂) 0).2
    have hD_rad : D (0, (1 : ℝ)) = mgradient I s_M (γ t) := hrad
    have hc_eq : c₁ - c₂ = 0 := by
      have h0 := congrArg (fun w ↦ inner ℝ w (mgradient I s_M (γ t))) hsub
      rw [inner_zero_left, inner_add_left, hD_orth, zero_add,
        inner_smul_left, RCLike.conj_to_real, hD_rad, real_inner_self_eq_norm_sq,
        hsM_norm (γ t) (hγ_mem t ht), one_pow, mul_one] at h0
      exact h0
    have hsub' : D (v₁ - v₂, (0 : ℝ)) = 0 := by
      rwa [hc_eq, zero_smul, add_zero] at hsub
    have hv_norm : ‖mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z (v₁ - v₂)‖ ^ 2 = 0 := by
      have h0 := (hjacobi (v₁ - v₂) (v₁ - v₂)).1
      change inner ℝ (D (v₁ - v₂, (0 : ℝ))) (D (v₁ - v₂, (0 : ℝ))) = _ at h0
      rw [hsub', inner_zero_left, real_inner_self_eq_norm_sq] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero 2 hcos_pos.ne')
    have hv_zero : mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z (v₁ - v₂) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm)
    have hv_eq : v₁ - v₂ = 0 := hψ_inj (by rw [hv_zero]; exact (map_zero _).symm)
    exact Prod.ext (sub_eq_zero.mp hv_eq) (sub_eq_zero.mp hc_eq)
  · let b' := Module.finBasis ℝ E'
    let b := b'.prod (Basis.singleton (Fin 1) ℝ)
    let Gψ : Matrix (Fin (Module.finrank ℝ E')) (Fin (Module.finrank ℝ E')) ℝ :=
      Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E') (𝓡 (n - 1)) ψ z (b' i))
    have hb_inl : ∀ i, b (Sum.inl i) = (b' i, (0 : ℝ)) := fun i ↦ by
      simp [b, Basis.prod_apply]
    have hb_inr : ∀ i, b (Sum.inr i) = ((0 : E'), (1 : ℝ)) := fun i ↦ by
      simp [b, Basis.prod_apply]
    have hgram_eq : Matrix.gram ℝ (fun i ↦ D (b i)) =
        Matrix.fromBlocks (((Real.cos t) ^ 2) • Gψ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
          smul_eq_mul, hb_inl]
        exact (hjacobi (b' i) (b' j)).1
      · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          hb_inl, hb_inr]
        change inner ℝ (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (b' i, 0))
          (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (0, 1)) = 0
        rw [hrad]
        exact (hjacobi (b' i) 0).2
      · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          hb_inl, hb_inr]
        change inner ℝ (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (0, 1))
          (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (b' j, 0)) = 0
        rw [hrad, real_inner_comm]
        exact (hjacobi (b' j) 0).2
      · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
          Fin.eq_zero i, Fin.eq_zero j, hb_inr]
        change inner ℝ (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (0, 1))
          (mfderiv 𝓘(ℝ, E' × ℝ) I Φ (z, t) (0, 1)) = 1
        rw [hrad, real_inner_self_eq_norm_sq, hsM_norm (γ t) (hγ_mem t ht), one_pow]
    have hdet_eq : (Matrix.gram ℝ (fun i ↦ D (b i))).det =
        ((Real.cos t) ^ (n - 1)) ^ 2 * Gψ.det := by
      rw [hgram_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_smul,
        Fintype.card_fin,
        show (Real.cos t ^ 2) ^ Module.finrank ℝ E' = ((Real.cos t) ^ (n - 1)) ^ 2 by
          rw [finrank_euclideanSpace_fin]; ring]
    have hψ_dens : Real.sqrt Gψ.det = chartVolumeDensity (I := 𝓡 (n - 1)) x₀ (ψ z) := by
      rw [← hψ_jac, riemannianJacobian_eq_sqrt_det_gram]
    rw [riemannianJacobian_eq_sqrt_det_gram]
    change Real.sqrt (Matrix.gram ℝ (fun i ↦ D (b i))).det = _
    rw [hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hcos_pos.le _), hψ_dens]

/-- **Fermi tubular volume formula (isometric-embedding form).** For a compact smooth isometric
hypersurface `f : X → M` (`S = Set.range f`) with focal-free tube radius `δ ∈ (0, π / 2)` in a
complete Riemannian `n`-manifold with `Ric ≥ (n - 1) g`, if the distance hypersurfaces have
constant mean curvature `-Δ s_M = (n - 1) tan s_M` on `openMetricTube M S δ \ S`, then the
Riemannian volume of `openMetricTube M S δ` equals
`2 * vol(X) * ∫ t in 0..δ, (cos t)^(n - 1)`. -/
theorem riemannianVolume_openMetricTube_eq_of_isIsometricEmbedding_of_cmc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X] [IsManifold (𝓡 (n - 1)) ∞ X]
    [MeasurableSpace X] [BorelSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hδπ : δ < Real.pi / 2)
    (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S)) :
    (riemannianVolume I M).real (openMetricTube M S δ) =
      2 * (riemannianVolume (𝓡 (n - 1)) X).real Set.univ *
        ∫ t in (0 : ℝ)..δ, (Real.cos t) ^ (n - 1) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  obtain ⟨hδ₀, _, _, _, _⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  choose U w hU_open hxU hU_chart hw_cd hw_orth hw_norm using
    fun x₀ : X ↦ exists_open_nhds_unitNormal_of_focalFree hf hS hff x₀
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  let m := s.card
  let x_ : Fin m → X := fun i ↦ (s.equivFin.symm i).1
  have hcover : ⋃ i : Fin m, U (x_ i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx := hs (Set.mem_univ x); simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨x₀, hx₀, hxU₀⟩ := hx
    exact ⟨s.equivFin ⟨x₀, hx₀⟩, by simpa [x_] using hxU₀⟩
  let A : Fin m → Set X := fun i ↦ U (x_ i) \ ⋃ (j : Fin m) (_ : j < i), U (x_ j)
  have hA_sub : ∀ i, A i ⊆ U (x_ i) := fun _ ↦ Set.sdiff_subset
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ (hU_open (x_ i)).measurableSet.diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hU_open (x_ j)).measurableSet)
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_trichotomy i j with h | rfl | h
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h, hxi.1⟩⟩)
    · exact hij rfl
    · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h, hxj.1⟩⟩)
  have hA_union : ⋃ i : Fin m, A i = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ i : Fin m, x ∈ U (x_ i) := by
      have := hcover ▸ Set.mem_univ x; simpa using this
    let Sx : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ x ∈ U (x_ i)
    have hSx : Sx.Nonempty :=
      let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨Sx.min' hSx, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx)).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]; intro j hj hxj
    exact not_lt_of_ge (Finset.min'_le Sx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)) hj
  let w_sig : Fin m → Bool → ∀ x : X, TangentSpace I (f x) := fun i σ x ↦
    (cond σ (1 : ℝ) (-1 : ℝ)) • w (x_ i) x
  have hw_sig_cd : ∀ i σ, ContMDiffOn (𝓡 (n - 1)) I.tangent 2
      (fun x ↦ TotalSpace.mk' E (f x) (w_sig i σ x)) (U (x_ i)) := fun i σ ↦
    (contMDiffOn_const (c := cond σ (1 : ℝ) (-1 : ℝ))).smul_totalSpace (hw_cd (x_ i))
  have hw_sig_orth : ∀ i σ, ∀ x ∈ U (x_ i),
      w_sig i σ x ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ :=
    fun i σ x hx ↦ Submodule.smul_mem _ _ (hw_orth (x_ i) x hx)
  have hw_sig_norm : ∀ i σ, ∀ x ∈ U (x_ i), ‖w_sig i σ x‖ = 1 := fun i σ x hx ↦ by
    simp only [w_sig, norm_smul, Real.norm_eq_abs]; cases σ <;> simp [hw_norm (x_ i) x hx]
  let Ω : Fin m → Set E' := fun i ↦ extChartAt (𝓡 (n - 1)) (x_ i) '' U (x_ i)
  let ψ : Fin m → E' → X := fun i ↦ (extChartAt (𝓡 (n - 1)) (x_ i)).symm
  let Φ : Fin m → Bool → E' × ℝ → M := fun i σ q ↦
    riemannianExp I M (f (ψ i q.1)) (q.2 • w_sig i σ (ψ i q.1))
  let B : Fin m → Set E' := fun i ↦ extChartAt (𝓡 (n - 1)) (x_ i) '' A i
  let T : Fin m → Bool → Set M := fun i σ ↦ Φ i σ '' (B i ×ˢ Ioo 0 δ)
  have hΩ_open : ∀ i, IsOpen (Ω i) := fun i ↦ by
    have hsub : U (x_ i) ⊆ (extChartAt (𝓡 (n - 1)) (x_ i)).source := by
      simpa only [extChartAt_source] using hU_chart (x_ i)
    have heq : Ω i = (extChartAt (𝓡 (n - 1)) (x_ i)).target ∩ ψ i ⁻¹' U (x_ i) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(extChartAt (𝓡 (n - 1)) (x_ i)).map_source (hsub hx), by
          dsimp only [ψ]
          rwa [Set.mem_preimage, (extChartAt (𝓡 (n - 1)) (x_ i)).left_inv (hsub hx)]⟩
      · rintro ⟨hz, hzU⟩
        exact ⟨ψ i z, hzU, (extChartAt (𝓡 (n - 1)) (x_ i)).right_inv hz⟩
    rw [heq]
    exact (continuousOn_extChartAt_symm (x_ i)).isOpen_inter_preimage
      (isOpen_extChartAt_target (x_ i)) (hU_open (x_ i))
  have hψ_U : ∀ i, MapsTo (ψ i) (Ω i) (U (x_ i)) := fun i z ⟨x, hx, hzx⟩ ↦ by
    have hsub : U (x_ i) ⊆ (extChartAt (𝓡 (n - 1)) (x_ i)).source := by
      simpa only [extChartAt_source] using hU_chart (x_ i)
    dsimp only [ψ]; rwa [← hzx, (extChartAt (𝓡 (n - 1)) (x_ i)).left_inv (hsub hx)]
  have hψ_A : ∀ i, MapsTo (ψ i) (B i) (A i) := fun i z ⟨x, hx, hzx⟩ ↦ by
    have hsub : A i ⊆ (extChartAt (𝓡 (n - 1)) (x_ i)).source :=
      (hA_sub i).trans (by simpa only [extChartAt_source] using hU_chart (x_ i))
    dsimp only [ψ]; rwa [← hzx, (extChartAt (𝓡 (n - 1)) (x_ i)).left_inv (hsub hx)]
  have hB_sub_Ω : ∀ i, B i ⊆ Ω i := fun i ↦ Set.image_mono (hA_sub i)
  have hB_diff_open :
      ∀ i, ∃ O₁ O₂ : Set E', IsOpen O₁ ∧ IsOpen O₂ ∧ B i = O₁ \ O₂ :=
    fun i ↦ by
    let U₂ := ⋃ (j : Fin m) (_ : j < i), U (x_ j)
    have hU₂ : IsOpen U₂ := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hU_open (x_ j)
    let O₁ := (extChartAt (𝓡 (n - 1)) (x_ i)).target ∩ ψ i ⁻¹' U (x_ i)
    let O₂ := (extChartAt (𝓡 (n - 1)) (x_ i)).target ∩ ψ i ⁻¹' U₂
    refine ⟨O₁, O₂, (continuousOn_extChartAt_symm (x_ i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (x_ i)) (hU_open (x_ i)),
      (continuousOn_extChartAt_symm (x_ i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (x_ i)) hU₂, ?_⟩
    ext z; constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hsub : U (x_ i) ⊆ (extChartAt (𝓡 (n - 1)) (x_ i)).source := by
        simpa only [extChartAt_source] using hU_chart (x_ i)
      refine ⟨⟨(extChartAt (𝓡 (n - 1)) (x_ i)).map_source (hsub hx1), ?_⟩,
        fun h ↦ hx2 ?_⟩
      · dsimp only [ψ]
        rwa [Set.mem_preimage, (extChartAt (𝓡 (n - 1)) (x_ i)).left_inv (hsub hx1)]
      · have h2 := h.2; dsimp only [ψ] at h2
        rwa [Set.mem_preimage, (extChartAt (𝓡 (n - 1)) (x_ i)).left_inv (hsub hx1)] at h2
    · rintro ⟨⟨hz, hz1⟩, hz2⟩
      exact ⟨ψ i z, ⟨hz1, fun h ↦ hz2 ⟨hz, h⟩⟩,
        (extChartAt (𝓡 (n - 1)) (x_ i)).right_inv hz⟩
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    obtain ⟨O₁, O₂, hO₁, hO₂, hB⟩ := hB_diff_open i
    rw [hB]; exact hO₁.measurableSet.diff hO₂.measurableSet
  have hΩ_tgt : ∀ i, Ω i ⊆ (extChartAt (𝓡 (n - 1)) (x_ i)).target := fun i z hz ↦ by
    rcases hz with ⟨x, hx, rfl⟩
    exact (extChartAt (𝓡 (n - 1)) (x_ i)).map_source
      (by simpa only [extChartAt_source] using hU_chart (x_ i) hx)
  have hdata : ∀ i σ,
      ContMDiffOn 𝓘(ℝ, E' × ℝ) I 2 (Φ i σ) (Ω i ×ˢ Set.univ) ∧
      ∀ z ∈ Ω i, ∀ t ∈ Ioo 0 δ,
        Function.Injective (mfderiv 𝓘(ℝ, E' × ℝ) I (Φ i σ) (z, t)) ∧
        riemannianJacobian (I := I)
          ((Module.finBasis ℝ E').prod (Basis.singleton (Fin 1) ℝ)) (Φ i σ) (z, t) =
          (Real.cos t) ^ (n - 1) * chartVolumeDensity (I := 𝓡 (n - 1)) (x_ i) (ψ i z) :=
    fun i σ ↦ fermiChart_jacobi_data hn hn1 hf hS hδπ hff hRic hcmc (x_ i)
      (hU_open (x_ i)) (hU_chart (x_ i)) (w_sig i σ) (hw_sig_cd i σ) (hw_sig_orth i σ)
      (hw_sig_norm i σ)
  have hΦ_inj : ∀ i σ, InjOn (Φ i σ) (Ω i ×ˢ Ioo 0 δ) := by
    intro i σ ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ heq
    have hq := eq_of_normalGeodesic_eq hn hn1 hf hS hff
      (hw_sig_orth i σ _ (hψ_U i h₁.1)) (hw_sig_norm i σ _ (hψ_U i h₁.1))
      (hw_sig_orth i σ _ (hψ_U i h₂.1)) (hw_sig_norm i σ _ (hψ_U i h₂.1))
      h₁.2 h₂.2 heq
    have hψ_eq : ψ i z₁ = ψ i z₂ := hq.2.1
    have hz_eq : z₁ = z₂ := by
      have hz₁ : z₁ ∈ Ω i := h₁.1
      have hz₂ : z₂ ∈ Ω i := h₂.1
      dsimp only [ψ] at hψ_eq
      rw [← (extChartAt (𝓡 (n - 1)) (x_ i)).right_inv (hΩ_tgt i hz₁),
        ← (extChartAt (𝓡 (n - 1)) (x_ i)).right_inv (hΩ_tgt i hz₂), hψ_eq]
    exact Prod.ext hz_eq hq.1
  let P : ∀ i σ, PartialDiffeomorph 𝓘(ℝ, E' × ℝ) I (E' × ℝ) M 1 := fun i σ ↦
    let hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E' × ℝ) I 1 (Φ i σ) (Ω i ×ˢ Ioo 0 δ) :=
      fun ⟨⟨z, t⟩, hzt⟩ ↦
      isLocalDiffeomorphAt_of_injective_mfderiv
        (((hdata i σ).1.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))).of_le one_le_two)
        ((hΩ_open i).prod isOpen_Ioo) hzt BoundarylessManifold.isInteriorPoint le_rfl
        ((hdata i σ).2 z (Set.mem_prod.mp hzt).1 t (Set.mem_prod.mp hzt).2).1
        (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self, hn]; omega)
    hloc.partialDiffeomorphOfInjOn ((hΩ_open i).prod isOpen_Ioo) (hΦ_inj i σ)
  have hP_src : ∀ i σ, (P i σ).source = Ω i ×ˢ Ioo 0 δ := fun _ _ ↦
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have hP_tgt : ∀ i σ, (P i σ).target = Φ i σ '' (Ω i ×ˢ Ioo 0 δ) := fun _ _ ↦
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  have hP_coe : ∀ i σ, ⇑(P i σ) = Φ i σ := fun _ _ ↦
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
  have hT_meas : ∀ i σ, MeasurableSet (T i σ) := fun i σ ↦ by
    obtain ⟨O₁, O₂, hO₁, hO₂, hB⟩ := hB_diff_open i
    have hTeq : T i σ = (P i σ).target ∩ (P i σ).symm ⁻¹' (B i ×ˢ Ioo 0 δ) := by
      ext y; constructor
      · rintro ⟨q, hq, rfl⟩
        have hq_src : q ∈ (P i σ).source := by rw [hP_src]; exact ⟨hB_sub_Ω i hq.1, hq.2⟩
        rw [← hP_coe i σ]
        refine ⟨(P i σ).map_source hq_src, ?_⟩
        rw [Set.mem_preimage]
        change (P i σ).toPartialEquiv.symm ((P i σ).toPartialEquiv q) ∈ B i ×ˢ Ioo 0 δ
        rwa [(P i σ).toPartialEquiv.left_inv hq_src]
      · rintro ⟨hy, hy_pre⟩
        exact ⟨(P i σ).symm y, hy_pre, by rw [← hP_coe]; exact (P i σ).right_inv hy⟩
    rw [hTeq, hB]
    have hdiff_pre : (P i σ).target ∩ (P i σ).symm ⁻¹' ((O₁ \ O₂) ×ˢ Ioo 0 δ) =
        ((P i σ).target ∩ (P i σ).symm ⁻¹' (O₁ ×ˢ Ioo 0 δ)) \
          ((P i σ).target ∩ (P i σ).symm ⁻¹' (O₂ ×ˢ Ioo 0 δ)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_prod]; tauto
    rw [hdiff_pre]
    have hcont : ContinuousOn (P i σ).symm (P i σ).target :=
      (P i σ).contMDiffOn_invFun.continuousOn
    exact (hcont.isOpen_inter_preimage (P i σ).open_target
      (hO₁.prod isOpen_Ioo)).measurableSet.diff
      (hcont.isOpen_inter_preimage (P i σ).open_target (hO₂.prod isOpen_Ioo)).measurableSet
  have hT_disj : Pairwise (Disjoint on fun p : Fin m × Bool ↦ T p.1 p.2) := by
    rintro ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y hy₁ hy₂
    rcases hy₁ with ⟨⟨z₁, t₁⟩, ⟨hz₁, ht₁⟩, hy₁⟩
    rcases hy₂ with ⟨⟨z₂, t₂⟩, ⟨hz₂, ht₂⟩, hy₂⟩
    have hq := eq_of_normalGeodesic_eq hn hn1 hf hS hff
      (hw_sig_orth i₁ σ₁ _ (hA_sub i₁ (hψ_A i₁ hz₁)))
      (hw_sig_norm i₁ σ₁ _ (hA_sub i₁ (hψ_A i₁ hz₁)))
      (hw_sig_orth i₂ σ₂ _ (hA_sub i₂ (hψ_A i₂ hz₂)))
      (hw_sig_norm i₂ σ₂ _ (hA_sub i₂ (hψ_A i₂ hz₂)))
      ht₁ ht₂ (hy₁.trans hy₂.symm)
    have hψ_eq : ψ i₁ z₁ = ψ i₂ z₂ := hq.2.1
    have hi_eq : i₁ = i₂ := by
      by_contra hne_i
      exact (hA_disj hne_i).le_bot ⟨hψ_A i₁ hz₁, hψ_eq ▸ hψ_A i₂ hz₂⟩
    subst hi_eq
    have htot := hq.2.2
    rw [hψ_eq] at htot
    have hw_eq : w_sig i₁ σ₁ (ψ i₁ z₂) = w_sig i₁ σ₂ (ψ i₁ z₂) :=
      eq_of_heq (TotalSpace.ext_iff.mp htot).2
    have hne_neg : w (x_ i₁) (ψ i₁ z₂) ≠ -w (x_ i₁) (ψ i₁ z₂) := fun heq ↦ by
      have h2 : (2 : ℝ) • w (x_ i₁) (ψ i₁ z₂) = 0 := by
        rw [two_smul, add_eq_zero_iff_eq_neg.mpr heq]
      have hw0 : w (x_ i₁) (ψ i₁ z₂) = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
      have hnrm := hw_norm (x_ i₁) (ψ i₁ z₂) (hA_sub i₁ (hψ_A i₁ hz₂))
      rw [hw0, norm_zero] at hnrm; norm_num at hnrm
    have hσ_eq : σ₁ = σ₂ := by
      cases σ₁ <;> cases σ₂ <;>
        simp only [w_sig, Bool.cond_true, Bool.cond_false, one_smul, neg_smul] at hw_eq
      · rfl
      · exact (hne_neg hw_eq.symm).elim
      · exact (hne_neg hw_eq).elim
      · rfl
    exact hne (Prod.ext rfl hσ_eq)
  have hT_union : (⋃ p : Fin m × Bool, T p.1 p.2) = openMetricTube M S δ \ S := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨i, σ⟩, rfl⟩, ⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain ⟨hd, _⟩ := normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff (ψ i z)
        (hw_sig_orth i σ _ (hA_sub i (hψ_A i hz)))
        (hw_sig_norm i σ _ (hA_sub i (hψ_A i hz)))
      have hds : Metric.infDist (Φ i σ (z, t)) S = t := hd t (Ioo_subset_Ico_self ht)
      refine ⟨by simpa [mem_openMetricTube, hds] using ht.2, fun hm ↦ ?_⟩
      rw [Metric.infDist_zero_of_mem hm] at hds; linarith [ht.1]
    · intro hy
      obtain ⟨x, ν, hν_orth, hν_norm, hγ⟩ :=
        exists_normalGeodesic_of_mem_openMetricTube hn hn1 hf hS hff hy
      have hx_in : x ∈ ⋃ i : Fin m, A i := hA_union ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx_in
      have hcodim : Module.finrank ℝ E =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) + 1 := by
        rw [hn, finrank_euclideanSpace_fin]; omega
      let K := LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap
      have hdim_orth : Module.finrank ℝ Kᗮ = 1 :=
        (finrank_orthogonal_range_mfderiv_eq_one_iff hf.isIsometricImmersion x).mpr hcodim
      have horth_eq := unit_mem_one_dim_eq_or_eq_neg hdim_orth
        (u := (⟨w (x_ i) x, hw_orth (x_ i) x (hA_sub i hi)⟩ : Kᗮ))
        (v := ⟨ν, hν_orth⟩)
        (hw_norm (x_ i) x (hA_sub i hi)) hν_norm
      have ht_mem : Metric.infDist y S ∈ Ioo 0 δ :=
        ⟨(hS ▸ hf.isClosedEmbedding.isClosed_range).notMem_iff_infDist_pos
          ⟨f x, hS ▸ Set.mem_range_self x⟩ |>.mp hy.2, mem_openMetricTube.mp hy.1⟩
      have hx_src : x ∈ (extChartAt (𝓡 (n - 1)) (x_ i)).source := by
        rw [extChartAt_source]; exact hU_chart (x_ i) (hA_sub i hi)
      have hψ_x : ψ i (extChartAt (𝓡 (n - 1)) (x_ i) x) = x :=
        (extChartAt (𝓡 (n - 1)) (x_ i)).left_inv hx_src
      rcases horth_eq with hν_eq | hν_eq
      · have hν_val : ν = w (x_ i) x := congrArg Subtype.val hν_eq
        refine Set.mem_iUnion.mpr ⟨(i, true),
          ⟨(extChartAt (𝓡 (n - 1)) (x_ i) x, Metric.infDist y S),
            ⟨⟨x, hi, rfl⟩, ht_mem⟩, ?_⟩⟩
        dsimp only [Φ, w_sig, Bool.cond_true]
        rw [one_smul, hψ_x, ← hν_val, hγ]
      · have hν_val : ν = -w (x_ i) x := congrArg Subtype.val hν_eq
        refine Set.mem_iUnion.mpr ⟨(i, false),
          ⟨(extChartAt (𝓡 (n - 1)) (x_ i) x, Metric.infDist y S),
            ⟨⟨x, hi, rfl⟩, ht_mem⟩, ?_⟩⟩
        dsimp only [Φ, w_sig, Bool.cond_false]
        rw [neg_one_smul, hψ_x, ← hν_val, hγ]
  let I_cos : ℝ := ∫ t in (0 : ℝ)..δ, (Real.cos t) ^ (n - 1)
  have hI_cos_eq : ∫⁻ t in Ioo 0 δ, ENNReal.ofReal ((Real.cos t) ^ (n - 1)) =
      ENNReal.ofReal I_cos := by
    have hcongr : (volume : Measure ℝ).restrict (Ioo 0 δ) =
        (volume : Measure ℝ).restrict (Ioc 0 δ) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    have hint := ofReal_integral_eq_lintegral_ofReal
      (((Real.continuous_cos.pow (n - 1)).continuousOn.integrableOn_Icc
        (a := (0 : ℝ)) (b := δ) (μ := volume)).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        pow_nonneg (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 hδπ⟩).le _)
    change ENNReal.ofReal (∫ x in Ioc 0 δ, Real.cos x ^ (n - 1)) =
      ∫⁻ x in Ioc 0 δ, ENNReal.ofReal (Real.cos x ^ (n - 1)) at hint
    rw [hcongr, ← hint, ← intervalIntegral.integral_of_le hδ₀.le]
  have hT_vol : ∀ i σ, riemannianVolume I M (T i σ) =
      riemannianVolume (𝓡 (n - 1)) X (A i) * ENNReal.ofReal I_cos := fun i σ ↦ by
    let b' := Module.finBasis ℝ E'
    let b := b'.prod (Basis.singleton (Fin 1) ℝ)
    have hT_sub : T i σ ⊆ (P i σ).target := by
      rw [hP_tgt]; exact Set.image_mono (Set.prod_mono (hB_sub_Ω i) Subset.rfl)
    have h1 : riemannianVolume I M (T i σ) =
        ∫⁻ y in (P i σ).target, (T i σ).indicator (fun _ ↦ 1) y
          ∂riemannianVolume I M := by
      rw [setLIntegral_indicator (hT_meas i σ), setLIntegral_one,
        Set.inter_eq_left.mpr hT_sub]
    rw [h1, (P i σ).setLIntegral_riemannianVolume_eq one_ne_zero b]
    have hsub_dom : B i ×ˢ Ioo 0 δ ⊆ (P i σ).source := by
      rw [hP_src]; exact Set.prod_mono (hB_sub_Ω i) Subset.rfl
    have hprod_meas : MeasurableSet (B i ×ˢ Ioo 0 δ) := (hB_meas i).prod measurableSet_Ioo
    have hcongr_pre :
        ∫⁻ q in (P i σ).source,
          ENNReal.ofReal (riemannianJacobian (I := I) b (P i σ) q) *
            (T i σ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((P i σ) q) ∂b.addHaar =
        ∫⁻ q in (P i σ).source,
          (B i ×ˢ Ioo 0 δ).indicator
            (fun q ↦ ENNReal.ofReal (riemannianJacobian (I := I) b (P i σ) q)) q
          ∂b.addHaar := by
      refine setLIntegral_congr_fun (P i σ).open_source.measurableSet fun q hq ↦ ?_
      rw [hP_src] at hq
      by_cases hqB : q ∈ B i ×ˢ Ioo 0 δ
      · have hmem : (P i σ) q ∈ T i σ := ⟨q, hqB, by rw [hP_coe]⟩
        simp [hmem, hqB]
      · have hnot : (P i σ) q ∉ T i σ := by
          rintro ⟨q', hq', hqq'⟩
          rw [hP_coe] at hqq'
          exact hqB (hΦ_inj i σ (Set.prod_mono (hB_sub_Ω i) Subset.rfl hq') hq hqq' ▸ hq')
        simp [hnot, hqB]
    rw [hcongr_pre, setLIntegral_indicator hprod_meas, Set.inter_eq_left.mpr hsub_dom]
    have hdens_eq : EqOn (fun q ↦ ENNReal.ofReal (riemannianJacobian (I := I) b (P i σ) q))
        (fun q ↦ ENNReal.ofReal (chartVolumeDensity (I := 𝓡 (n - 1)) (x_ i) (ψ i q.1)) *
          ENNReal.ofReal ((Real.cos q.2) ^ (n - 1))) (B i ×ˢ Ioo 0 δ) :=
      fun ⟨z, t⟩ ⟨hz, ht⟩ ↦ by
      have hjac_eq : riemannianJacobian (I := I) b (P i σ) (z, t) =
          riemannianJacobian (I := I) b (Φ i σ) (z, t) := by rw [hP_coe]
      have hcos_nn : 0 ≤ (Real.cos t) ^ (n - 1) :=
        pow_nonneg (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans hδπ⟩).le _
      change ENNReal.ofReal (riemannianJacobian (I := I) b (P i σ) (z, t)) = _
      rw [hjac_eq, ((hdata i σ).2 z (hB_sub_Ω i hz) t ht).2,
        ENNReal.ofReal_mul hcos_nn, mul_comm]
    rw [setLIntegral_congr_fun hprod_meas hdens_eq]
    have hhaar : b.addHaar = b'.addHaar.prod volume := by
      simp only [b, Module.Basis.prod_addHaar, Module.Basis.addHaar_singleton]
    rw [hhaar, ← Measure.prod_restrict]
    have hf₁_meas : AEMeasurable
        (fun z : E' ↦ ENNReal.ofReal (chartVolumeDensity (I := 𝓡 (n - 1)) (x_ i) (ψ i z)))
        (b'.addHaar.restrict (B i)) := by
      have hψ_meas : ContinuousOn
          (fun z ↦ chartVolumeDensity (I := 𝓡 (n - 1)) (x_ i) (ψ i z)) (Ω i) := by
        have hcont_jac := continuousOn_riemannianJacobian (I := 𝓡 (n - 1)) b'
          ((contMDiffOn_extChartAt_symm (x_ i)).mono (hΩ_tgt i)) (hΩ_open i)
        exact hcont_jac.congr fun z hz ↦
          (extChartAt_symm_mfderiv_injective_and_density (x_ i) (hΩ_tgt i hz)).2.symm
      exact (ENNReal.continuous_ofReal.comp_continuousOn hψ_meas).aemeasurable
        (hΩ_open i).measurableSet |>.mono_measure (Measure.restrict_mono (hB_sub_Ω i) le_rfl)
    have hf₂_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((Real.cos t) ^ (n - 1))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_cos.pow (n - 1))).measurable
    rw [lintegral_prod_mul hf₁_meas hf₂_meas.aemeasurable, hI_cos_eq]
    have hX_vol : ∫⁻ z in B i,
        ENNReal.ofReal (chartVolumeDensity (I := 𝓡 (n - 1)) (x_ i) (ψ i z)) ∂b'.addHaar =
        riemannianVolume (𝓡 (n - 1)) X (A i) := by
      have hset := setLIntegral_riemannianVolume_of_subset (I := 𝓡 (n - 1))
        (α := x_ i) (s := A i) ((hA_sub i).trans (hU_chart (x_ i))) (hA_meas i) (fun _ ↦ 1)
      rw [setLIntegral_one] at hset
      simp_rw [mul_one] at hset
      have hms : (borel E' : MeasurableSpace E') =
          (WithLp.measurableSpace 2 (Fin (n - 1) → ℝ)) := BorelSpace.measurable_eq.symm
      have hadd_eq : ∀ (m₁ m₂ : MeasurableSpace E') (_ : m₁ = m₂)
          (hb₁ : @BorelSpace E' _ m₁) (hb₂ : @BorelSpace E' _ m₂)
          (S : Set E') (f : E' → ℝ≥0∞),
          (let _ := m₁; have _ := hb₁; ∫⁻ z in S, f z ∂b'.addHaar) =
          (let _ := m₂; have _ := hb₂; ∫⁻ z in S, f z ∂b'.addHaar) := by
        rintro m₁ _ rfl hb₁ hb₂ S f; rw [Subsingleton.elim hb₁ hb₂]
      exact (hadd_eq _ _ hms.symm inferInstance TauCeti.extChartAtBorelSpaceE
        (B i) _).trans hset.symm
    rw [hX_vol]
  have hS_null : riemannianVolume I M S = 0 := by
    rw [← hS]
    exact riemannianVolume_range_eq_zero_of_finrank_lt (hf.contMDiff.mdifferentiable (by simp))
      (by rw [finrank_euclideanSpace_fin, hn]; omega)
  have hS_sub : S ⊆ openMetricTube M S δ := fun y hy ↦ by
    rw [mem_openMetricTube, Metric.infDist_zero_of_mem hy]; exact hδ₀
  have htube_vol : riemannianVolume I M (openMetricTube M S δ) =
      2 * riemannianVolume (𝓡 (n - 1)) X Set.univ * ENNReal.ofReal I_cos := by
    calc riemannianVolume I M (openMetricTube M S δ)
        = riemannianVolume I M ((openMetricTube M S δ \ S) ∪ S) := by
          rw [Set.sdiff_union_of_subset hS_sub]
      _ = riemannianVolume I M (openMetricTube M S δ \ S) + riemannianVolume I M S :=
          measure_union disjoint_sdiff_self_left
            (hS ▸ hf.isClosedEmbedding.isClosed_range).measurableSet
      _ = riemannianVolume I M (⋃ p : Fin m × Bool, T p.1 p.2) := by
          rw [hS_null, add_zero, hT_union]
      _ = ∑ p : Fin m × Bool, riemannianVolume I M (T p.1 p.2) := by
          rw [measure_iUnion hT_disj (fun p ↦ hT_meas p.1 p.2), tsum_fintype]
      _ = ∑ p : Fin m × Bool,
            riemannianVolume (𝓡 (n - 1)) X (A p.1) * ENNReal.ofReal I_cos :=
          Finset.sum_congr rfl fun p _ ↦ hT_vol p.1 p.2
      _ = (∑ i : Fin m, (2 : ℝ≥0∞) * riemannianVolume (𝓡 (n - 1)) X (A i)) *
            ENNReal.ofReal I_cos := by
          rw [← Finset.sum_mul, Fintype.sum_prod_type]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [two_mul]
      _ = 2 * (∑ i : Fin m, riemannianVolume (𝓡 (n - 1)) X (A i)) * ENNReal.ofReal I_cos := by
          rw [← Finset.mul_sum]
      _ = 2 * riemannianVolume (𝓡 (n - 1)) X Set.univ * ENNReal.ofReal I_cos := by
          have hu := measure_iUnion (μ := riemannianVolume (𝓡 (n - 1)) X) hA_disj hA_meas
          rw [tsum_fintype, hA_union] at hu
          rw [← hu]
  have hI_nn : 0 ≤ I_cos := intervalIntegral.integral_nonneg hδ₀.le fun t ht ↦
    pow_nonneg (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 hδπ⟩).le _
  rw [Measure.real_def, htube_vol, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hI_nn]
  rfl

/-- **Fermi tubular volume formula.** For a compact smooth isometric hypersurface `f : X → M`
(`S = Set.range f`) with focal-free tube radius `δ ∈ (0, π / 2)` in a complete Riemannian
`n`-manifold with `Ric ≥ (n - 1) g`, if `-Δ s_M = (n - 1) tan s_M` on
`openMetricTube M S δ \ S`, then `(riemannianVolume I M).real (openMetricTube M S δ) =
(closedMinimalSubmanifoldVolume I M (n - 1) S / TauCeti.roundSphereVolume (n - 1)) *
modelTubeVolume n δ`. -/
theorem riemannianVolume_openMetricTube_eq_of_cmc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X] [IsManifold (𝓡 (n - 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hδπ : δ < Real.pi / 2)
    (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S)) :
    (riemannianVolume I M).real (openMetricTube M S δ) =
      (closedMinimalSubmanifoldVolume I M (n - 1) S / TauCeti.roundSphereVolume (n - 1)) *
        modelTubeVolume n δ := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 (n - 1)) (n := ∞)
  have hmin := isClosedMinimalSubmanifold_of_cmc hn hn1 hf hS hff hcmc
  have hvol := closedMinimalSubmanifoldVolume_eq_of_isIsometricEmbedding hmin hf hS
  rw [riemannianVolume_openMetricTube_eq_of_isIsometricEmbedding_of_cmc hn hn1 hf hS hδπ hff hRic
    hcmc, hvol, modelTubeVolume_def, unitSphereVolume_eq_roundSphereVolume hn1]
  have hsph : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  field_simp [hsph]

/-- **Fermi tubular volume formula (`IsClosedMinimalSubmanifold` wrapper).** -/
theorem riemannianVolume_openMetricTube_eq_of_isClosedMinimalSubmanifold_of_cmc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ < Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcmc : ∀ y ∈ openMetricTube M S δ \ S,
      -laplaceBeltrami I (fun z ↦ Metric.infDist z S) y =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist y S)) :
    (riemannianVolume I M).real (openMetricTube M S δ) =
      (closedMinimalSubmanifoldVolume I M (n - 1) S / TauCeti.roundSphereVolume (n - 1)) *
        modelTubeVolume n δ := by
  let w := Classical.choice (nonempty_minimalSubmanifoldWitness hmin)
  exact riemannianVolume_openMetricTube_eq_of_cmc hn hn1 w.hf w.hrange hδπ hff hRic hcmc

/-- **Open-to-closed metric tube volume monotonicity.** On a complete Riemannian manifold, the
closed metric tube around a nonempty compact set `S` has finite Riemannian volume, so the open
metric tube volume is at most the closed metric tube volume. -/
theorem riemannianVolume_openMetricTube_le_metricTube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {S : Set M} (hS : IsCompact S) (hne : S.Nonempty) (δ : ℝ) :
    (riemannianVolume I M).real (openMetricTube M S δ) ≤
      (riemannianVolume I M).real (metricTube M S δ) := by
  have _ : ProperSpace M := properSpace_of_completeSpace I
  exact measureReal_mono (openMetricTube_subset_metricTube S δ)
    ((isCompact_metricTube hS hne δ).measure_lt_top).ne

end FermiTubularVolume
end TauCeti.Manifold
end
