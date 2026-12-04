/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BifurcationFlow
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ContinuityOpen
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.MinimizerExist
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SmallTimeUnique
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SmoothBootstrap
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.VerticalPositivity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bando–Mabuchi Continuity Method and Uniqueness of Kähler–Einstein Fano Metrics

Completes Steps B and C of the Bando–Mabuchi (1987) uniqueness proof for Kähler–Einstein metrics
with positive first Chern class (`Ric(σ) = σ`) on a compact connected Hausdorff complex manifold
`M`:

1. `TauCeti.BandoMabuchi.eq_zero_of_continuity_mongeAmpere`:
   Step C (backward continuity along Aubin's path): any smooth Kähler solution `(t₀, φ₀)` of
   `(σ₁ + i∂∂̄ φ₀)^n = exp(-t₀ φ₀) σ₁^n` with `0 < t₀ < 1` must satisfy `φ₀ = 0`.
2. `TauCeti.BandoMabuchi.bandoMabuchi_exists_mem_identityComponent_mpullback_eq_main`:
   full Bando–Mabuchi uniqueness theorem combining Step A (`MinimizerExist`), Step B
   (`BifurcationFlow` + `SmoothBootstrap`), and Step C (`eq_zero_of_continuity_mongeAmpere`),
   together with the `dim_ℂ M = 0` base case (`VerticalPositivity`).
-/

@[expose] public section
noncomputable section

open Bundle Filter Metric Set Topology
open PaperLib.Geometry.Complex (IsKahlerEinstein IsKahlerEinstein.mpullback)
open PaperLib.Diffeomorph (identityComponent)
open scoped ContDiff Manifold Matrix NNReal Real RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section ContinuityMethod

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem ofSmooth_c2Alpha_injective (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (h : ManifoldC2Alpha.ofSmooth A α hα1 φ₁ = ManifoldC2Alpha.ofSmooth A α hα1 φ₂) :
    φ₁ = φ₂ := by
  ext x
  have hx := congrArg (fun f : ManifoldC2Alpha A α ↦ f x) h
  rwa [ManifoldC2Alpha.ofSmooth_apply, ManifoldC2Alpha.ofSmooth_apply] at hx

private theorem ofSmooth_c2Alpha_zero (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ManifoldC2Alpha.ofSmooth A α hα1 (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 :=
  ManifoldC2Alpha.ext fun x ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 0 x

private theorem exists_smooth_of_contOp_eq_zero
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} {u : ManifoldC2Alpha A α}
    (hu_kah : u ∈ kahlerCandidateSet hσ₁ A hα1.le)
    (hu_sol : contOp hσ₁ A hα1.le (t, u) = 0) :
    ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ManifoldC2Alpha.ofSmooth A α hα1.le ψ = u ∧
      (σ₁.perturbedForm ψ).IsKahler E ∧
      ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm ψ) hn x = Real.exp (-t * ψ x) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hpos := (mem_kahlerCandidateSet_iff hσ₁ A hα1.le u).mp hu_kah
  have hsub : volRatioSqOp hσ₁ A hα1.le u -
      ManifoldC0Alpha.exp ((-2 * t) • ManifoldC2Alpha.toC0Alpha A α hα1.le u) = 0 := hu_sol
  have hzero : ManifoldC0Alpha.ofSmooth A α hα1.le (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 :=
    ManifoldC0Alpha.ext fun x ↦ ManifoldC0Alpha.ofSmooth_apply A α hα1.le 0 x
  have hvol : volRatioSqOp hσ₁ A hα1.le u =
      ManifoldC0Alpha.exp ((-2 * t) • ManifoldC2Alpha.toC0Alpha A α hα1.le u +
        ManifoldC0Alpha.ofSmooth A α hα1.le (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) := by
    rw [hzero, add_zero]
    exact sub_eq_zero.mp hsub
  obtain ⟨ψ, hof, hτ, hMA⟩ :=
    exists_smooth_of_volRatioSqOp_eq_exp hσ₁ hn A hα0 hα1 u hpos (-2 * t) 0 hvol
  refine ⟨ψ, hof, hτ, fun x ↦ ?_⟩
  rw [hMA x]
  congr 1
  change (2⁻¹ : ℝ) * (-2 * t * ψ x + 0) = -t * ψ x
  ring

private theorem exists_smooth_local_branch [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : IsKahlerEinstein hσ₁ 1)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φs : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτs : (σ₁.perturbedForm φs).IsKahler E)
    (hMAs : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φs) hn x = Real.exp (-s * φs x)) :
    ∃ (δ r : ℝ) (u : ℝ → ManifoldC2Alpha A α) (u' : ManifoldC2Alpha A α)
      (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      0 < δ ∧ 0 < r ∧
      u s = ManifoldC2Alpha.ofSmooth A α hα1.le φs ∧
      φ s = φs ∧
      HasStrictDerivAt u u' s ∧
      ContinuousOn u (Set.Ioo (s - δ) (s + δ)) ∧
      (∀ t ∈ Set.Ioo (s - δ) (s + δ),
        ManifoldC2Alpha.ofSmooth A α hα1.le (φ t) = u t ∧
        (σ₁.perturbedForm (φ t)).IsKahler E ∧
        ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ t)) hn x = Real.exp (-t * φ t x)) ∧
      (∀ t ∈ Set.Ioo (s - δ) (s + δ), ∀ v : ManifoldC2Alpha A α,
        ‖v - u s‖ < r → contOp hσ₁ A hα1.le (t, v) = 0 → v = u t) := by
  obtain ⟨δ, r, u, u', hδ, hr, hus, hu_strict, hu_cont, hu_kah, hu_sol, huniq⟩ :=
    exists_contOp_local_branch hσ₁ hn hKE₁ A hα0 hα1 hs0 hs1 hτs hMAs
  have hex (t : ℝ) : ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      t ∈ Set.Ioo (s - δ) (s + δ) →
        ManifoldC2Alpha.ofSmooth A α hα1.le ψ = u t ∧
        (σ₁.perturbedForm ψ).IsKahler E ∧
        ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm ψ) hn x = Real.exp (-t * ψ x) := by
    by_cases ht : t ∈ Set.Ioo (s - δ) (s + δ)
    · obtain ⟨ψ, hof, hτ, hMA⟩ :=
        exists_smooth_of_contOp_eq_zero hσ₁ hn A hα0 hα1 (hu_kah t ht) (hu_sol t ht)
      exact ⟨ψ, fun _ ↦ ⟨hof, hτ, hMA⟩⟩
    · exact ⟨φs, fun h ↦ absurd h ht⟩
  choose φ hφ using hex
  have hφs_eq : φ s = φs := by
    have hs_mem : s ∈ Set.Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    exact ofSmooth_c2Alpha_injective A hα1.le ((hφ s hs_mem).1.trans hus)
  exact ⟨δ, r, u, u', φ, hδ, hr, hus, hφs_eq, hu_strict, hu_cont, hφ, huniq⟩

private theorem monotoneOn_archimedeanAubinJ_of_smoothBranch [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : IsKahlerEinstein hσ₁ 1)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {s t₀ : ℝ} (hs0 : 0 < s) (ht₀1 : t₀ < 1)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hcont : ContinuousOn (fun t ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ t)) (Set.Icc s t₀))
    (hsol : ∀ t ∈ Set.Icc s t₀,
      (σ₁.perturbedForm (φ t)).IsKahler E ∧
      ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ t)) hn x = Real.exp (-t * φ t x)) :
    MonotoneOn (fun t ↦ σ₁.archimedeanAubinJ hn 0 (φ t)) (Set.Icc s t₀) := by
  have hloc_data : ∀ t ∈ Set.Icc s t₀,
      ∃ (φ_loc : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (d : ℝ),
        0 ≤ d ∧ φ_loc t = φ t ∧
        HasDerivAt (fun τ ↦ σ₁.archimedeanAubinJ hn 0 (φ_loc τ)) d t ∧
        φ =ᶠ[𝓝[Set.Icc s t₀] t] φ_loc := by
    intro t ht
    have ht0 : 0 < t := hs0.trans_le ht.1
    have ht1 : t < 1 := ht.2.trans_lt ht₀1
    obtain ⟨δ, r, u_loc, u', φ_loc, hδ, hr, hu_t, hφ_t, hu_strict, _, hloc, huniq⟩ :=
      exists_smooth_local_branch hσ₁ hn hKE₁ A hα0 hα1 ht0 ht1 (hsol t ht).1 (hsol t ht).2
    have hioo_nhds : Set.Ioo (t - δ) (t + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hφ_ev : ∀ᶠ τ in 𝓝 t, ManifoldC2Alpha.ofSmooth A α hα1.le (φ_loc τ) = u_loc τ :=
      Filter.eventually_of_mem hioo_nhds fun τ hτ ↦ (hloc τ hτ).1
    have hMA_ev : ∀ᶠ τ in 𝓝 t, ∀ x,
        volumeRatioFun σ₁ (σ₁.perturbedForm (φ_loc τ)) hn x = Real.exp (-τ * φ_loc τ x) :=
      Filter.eventually_of_mem hioo_nhds fun τ hτ ↦ (hloc τ hτ).2.2
    obtain ⟨d, hd0, hd⟩ := hasDerivAt_archimedeanAubinJ_of_c2Alpha_curve hσ₁ hn hKE₁ A hα1.le
      ht1.le hu_strict.hasDerivAt hφ_ev (hφ_t.symm ▸ (hsol t ht).1) hMA_ev
    have hball_ev : ∀ᶠ τ in 𝓝[Set.Icc s t₀] t,
        ‖ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ) - u_loc t‖ < r := by
      have h1 : ∀ᶠ τ in 𝓝[Set.Icc s t₀] t,
          ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ) ∈ Metric.ball (u_loc t) r :=
        (hcont t ht).preimage_mem_nhdsWithin (hu_t ▸ Metric.ball_mem_nhds (u_loc t) hr)
      filter_upwards [h1] with τ hτ
      simpa only [Metric.mem_ball, dist_eq_norm] using hτ
    have hev_eq : φ =ᶠ[𝓝[Set.Icc s t₀] t] φ_loc := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hioo_nhds, hball_ev]
        with τ hτ_icc hτ_ioo hτ_ball
      have hcont_τ : contOp hσ₁ A hα1.le (τ, ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ)) = 0 :=
        (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1.le τ (hsol τ hτ_icc).1).2 (hsol τ hτ_icc).2
      have hu_eq := huniq τ hτ_ioo (ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ)) hτ_ball hcont_τ
      exact ofSmooth_c2Alpha_injective A hα1.le (hu_eq.trans (hloc τ hτ_ioo).1.symm)
    exact ⟨φ_loc, d, hd0, hφ_t, hd, hev_eq⟩
  have hJ_cont : ContinuousOn (fun t ↦ σ₁.archimedeanAubinJ hn 0 (φ t)) (Set.Icc s t₀) := by
    intro t ht
    obtain ⟨φ_loc, _, _, hφ_t, hd, hev⟩ := hloc_data t ht
    have hc_loc : ContinuousWithinAt (fun τ ↦ σ₁.archimedeanAubinJ hn 0 (φ_loc τ))
        (Set.Icc s t₀) t := hd.continuousAt.continuousWithinAt
    refine hc_loc.congr_of_eventuallyEq ?_ (congrArg (σ₁.archimedeanAubinJ hn 0) hφ_t.symm)
    filter_upwards [hev] with τ hτ
    exact congrArg (σ₁.archimedeanAubinJ hn 0) hτ
  have hJ_deriv : ∀ t ∈ interior (Set.Icc s t₀),
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun τ ↦ σ₁.archimedeanAubinJ hn 0 (φ τ)) d t := by
    intro t ht_int
    obtain ⟨φ_loc, d, hd0, _, hd, hev⟩ := hloc_data t (interior_subset ht_int)
    have hnhds : 𝓝[Set.Icc s t₀] t = 𝓝 t :=
      nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ht_int)
    rw [hnhds] at hev
    refine ⟨d, hd0, hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [hev] with τ hτ
    exact congrArg (σ₁.archimedeanAubinJ hn 0) hτ
  refine monotoneOn_of_deriv_nonneg (convex_Icc s t₀) hJ_cont ?_ ?_
  · intro t ht
    obtain ⟨_, _, hd⟩ := hJ_deriv t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd0, hd⟩ := hJ_deriv t ht
    rwa [hd.deriv]

private theorem mem_kahlerCandidateSet_of_tendsto_of_metric_lower_bound
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    {φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ : ∀ k, (σ₁.perturbedForm (φ k)).IsKahler E)
    (hmet : ∀ (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      c₁ * hσ₁.toContMDiffRiemannianMetric.inner x v v ≤
        (hτ k).toContMDiffRiemannianMetric.inner x v v)
    {u₀ : ManifoldC2Alpha A α}
    (hlim : Tendsto (fun k ↦ ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) atTop (𝓝 u₀)) :
    u₀ ∈ kahlerCandidateSet hσ₁ A hα1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [mem_kahlerCandidateSet_iff]
  intro i y
  let x : M := (A.chart i).symm y
  have hentry_lim (a c : Fin (Module.finrank ℝ E)) :
      Tendsto (fun k ↦ chartPerturbedGramAt hσ₁ A hα1 i
          (ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) y a c)
        atTop (𝓝 (chartPerturbedGramAt hσ₁ A hα1 i u₀ y a c)) := by
    have hval (u : ManifoldC2Alpha A α) :
        chartPerturbedGramAt hσ₁ A hα1 i u y a c =
          chartKahlerGramHolder hσ₁ A hα1 i a c y +
            HolderSpace.evalCLM y (chartLeviEntryCLM A α i a c u) := by
      rw [HolderSpace.evalCLM_apply]
      exact HolderSpace.add_apply (chartKahlerGramHolder hσ₁ A hα1 i a c)
        (chartLeviEntryCLM A α i a c u) y
    simp_rw [hval]
    exact tendsto_const_nhds.add
      (((HolderSpace.evalCLM (α := α) (Y := ℝ) y).continuous.comp
        (chartLeviEntryCLM A α i a c).continuous).tendsto u₀ |>.comp hlim)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext a c
    rw [Matrix.conjTranspose_apply, star_trivial]
    have hsym_k (k : ℕ) :
        chartPerturbedGramAt hσ₁ A hα1 i (ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) y c a =
          chartPerturbedGramAt hσ₁ A hα1 i (ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) y a c := by
      rw [chartPerturbedGramAt_ofSmooth hσ₁ A hα1 (hτ k) i y]
      let _ := kahlerRiemannianBundle (hτ k)
      rw [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply,
        real_inner_comm]
    have hlim' : Tendsto (fun k ↦ chartPerturbedGramAt hσ₁ A hα1 i
        (ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) y c a)
        atTop (𝓝 (chartPerturbedGramAt hσ₁ A hα1 i u₀ y a c)) := by
      simpa only [hsym_k] using hentry_lim a c
    exact tendsto_nhds_unique (hentry_lim c a) hlim'
  · let V : TangentSpace 𝓘(ℝ, E) x :=
      ∑ a : Fin (Module.finrank ℝ E),
        v a • Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x
    have hx_src : x ∈ (chartAt E (A.pt i)).source := by
      simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using
        (A.chart i).map_target (A.innerClosedBall_subset_target i y.2)
    have hx_base : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    have hV_ne : V ≠ 0 := by
      intro hV0
      let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
      let b := Module.finBasis ℝ E
      have htrV : ∑ a : Fin (Module.finrank ℝ E), v a • b a = 0 := by
        have h1 : tr.linearEquivAt ℝ x hx_base V = 0 := by rw [hV0, map_zero]
        rw [← h1]
        dsimp only [V]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul]
        congr 1
        have hX : Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x =
            (tr.linearEquivAt ℝ x hx_base).symm (b a) := by
          rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, tr.symmL_apply (R := ℝ) hx_base]
          rfl
        rw [hX, LinearEquiv.apply_symm_apply]
      exact hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v htrV))
    have hquad (ρ : SmoothTwoForm 𝓘(ℝ, E) M) (hρ : ρ.IsKahler E) :
        star v ⬝ᵥ (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
          (kahlerRiemannianBundle hρ) (A.pt i) x).mulVec v =
          hρ.toContMDiffRiemannianMetric.inner x V V := by
      let _ := kahlerRiemannianBundle hρ
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
        Riemannian.Tensor.chartGramMatrix_apply]
      change ∑ a, v a * ∑ c, inner ℝ
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x)
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) c x) * v c =
        inner ℝ V V
      dsimp only [V]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [real_inner_comm]; ring
    have hq_k (k : ℕ) :
        c₁ * hσ₁.toContMDiffRiemannianMetric.inner x V V ≤
          star v ⬝ᵥ (chartPerturbedGramAt hσ₁ A hα1 i
            (ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) y).mulVec v := by
      rw [chartPerturbedGramAt_ofSmooth hσ₁ A hα1 (hτ k) i y, hquad _ (hτ k)]
      exact hmet k x V
    have hsum_tend : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
        (f : Fin (Module.finrank ℝ E) → ℕ → ℝ) (l : Fin (Module.finrank ℝ E) → ℝ),
        (∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) →
        Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, l a)) := by
      intro s f l hfl
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hfl a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hfl b (Finset.mem_insert_of_mem hb))
    have hq_lim : Tendsto (fun k ↦ star v ⬝ᵥ (chartPerturbedGramAt hσ₁ A hα1 i
        (ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) y).mulVec v)
        atTop (𝓝 (star v ⬝ᵥ (chartPerturbedGramAt hσ₁ A hα1 i u₀ y).mulVec v)) := by
      have hsum (M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :
          star v ⬝ᵥ M.mulVec v = ∑ a, v a * ∑ c, M a c * v c := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      simp_rw [hsum]
      exact hsum_tend Finset.univ _ _ fun a _ ↦ tendsto_const_nhds.mul <|
        hsum_tend Finset.univ _ _ fun c _ ↦ (hentry_lim a c).mul tendsto_const_nhds
    have hle : c₁ * hσ₁.toContMDiffRiemannianMetric.inner x V V ≤
        star v ⬝ᵥ (chartPerturbedGramAt hσ₁ A hα1 i u₀ y).mulVec v :=
      ge_of_tendsto hq_lim (Eventually.of_forall hq_k)
    have hinner_pos : 0 < hσ₁.toContMDiffRiemannianMetric.inner x V V := by
      let _ := kahlerRiemannianBundle hσ₁
      exact real_inner_self_pos.mpr hV_ne
    exact lt_of_lt_of_le (mul_pos hc₁ hinner_pos) hle

/-- **Bando–Mabuchi Step C (backward continuity along Aubin's path)**:
on a compact connected Hausdorff Kähler–Einstein(1) manifold `(M, σ₁)` of complex dimension
`n ≥ 1`, any smooth Kähler solution `(t₀, φ₀)` of `(σ₁ + i∂∂̄ φ₀)^n = exp(-t₀ φ₀) σ₁^n` with
`0 < t₀ < 1` must vanish identically (`φ₀ = 0`). -/
theorem eq_zero_of_continuity_mongeAmpere
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ₀ : (σ₁.perturbedForm φ₀).IsKahler E)
    (hMA₀ : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x)) :
    φ₀ = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨A⟩ := exists_precompactAtlas (E := E) (M := M)
  let α : ℝ≥0 := (1 : ℝ≥0) / 2
  let α' : ℝ≥0 := (3 : ℝ≥0) / 4
  have hα0 : (0 : ℝ≥0) < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hα'0 : (0 : ℝ≥0) < α' := by norm_num [α']
  have hα'1 : α' < 1 := by norm_num [α']
  have hαα' : α < α' := by norm_num [α, α']
  let S_branch : Set ℝ :=
    {s ∈ Set.Ioc (0 : ℝ) t₀ |
      ∃ φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        φ t₀ = φ₀ ∧
        ContinuousOn (fun t ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ t)) (Set.Icc s t₀) ∧
        ∀ t ∈ Set.Icc s t₀,
          (σ₁.perturbedForm (φ t)).IsKahler E ∧
          ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ t)) hn x = Real.exp (-t * φ t x)}
  have ht₀_mem : t₀ ∈ S_branch := by
    refine ⟨⟨ht₀0, le_rfl⟩, fun _ ↦ φ₀, rfl, continuousOn_const, fun t ht ↦ ?_⟩
    have ht_eq : t = t₀ := le_antisymm ht.2 ht.1
    subst ht_eq
    exact ⟨hτ₀, hMA₀⟩
  have hS_ne : S_branch.Nonempty := ⟨t₀, ht₀_mem⟩
  have hS_bdd : BddBelow S_branch := ⟨0, fun _ hs ↦ hs.1.1.le⟩
  have hglue : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ t₀ →
      ∀ {φ₁ φ₂ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
        φ₁ b = φ₂ b → φ₂ t₀ = φ₀ →
        ContinuousOn (fun t ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ₁ t)) (Set.Icc a b) →
        ContinuousOn (fun t ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ₂ t)) (Set.Icc b t₀) →
        (∀ t ∈ Set.Icc a b, (σ₁.perturbedForm (φ₁ t)).IsKahler E ∧
          ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ₁ t)) hn x = Real.exp (-t * φ₁ t x)) →
        (∀ t ∈ Set.Icc b t₀, (σ₁.perturbedForm (φ₂ t)).IsKahler E ∧
          ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ₂ t)) hn x = Real.exp (-t * φ₂ t x)) →
        a ∈ S_branch := by
    intro a b ha0 hab hbt₀ φ₁ φ₂ hmatch hφ₂t₀ hc₁ hc₂ hs₁ hs₂
    let φ_ext : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun t ↦ if t < b then φ₁ t else φ₂ t
    refine ⟨⟨ha0, hab.trans hbt₀⟩, φ_ext, ?_, ?_, fun t ht ↦ ?_⟩
    · simp only [φ_ext, not_lt.mpr hbt₀, ↓reduceIte, hφ₂t₀]
    · rw [← Set.Icc_union_Icc_eq_Icc hab hbt₀]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine hc₁.congr fun t ht ↦ ?_
        dsimp only [φ_ext]
        by_cases htb : t < b
        · simp [htb]
        · have hteq : t = b := le_antisymm ht.2 (not_lt.mp htb)
          simp [hteq, hmatch]
      · refine hc₂.congr fun t ht ↦ ?_
        simp only [φ_ext, not_lt.mpr ht.1, ↓reduceIte]
    · dsimp only [φ_ext]
      by_cases htb : t < b
      · simp only [htb, ↓reduceIte]
        exact hs₁ t ⟨ht.1, htb.le⟩
      · simp only [htb, ↓reduceIte]
        exact hs₂ t ⟨not_lt.mp htb, ht.2⟩
  -- Downward openness of `S_branch`.
  have hdown : ∀ s ∈ S_branch, ∃ s' ∈ S_branch, s' < s := by
    intro s ⟨⟨hs0, hst₀⟩, φ, hφt₀, hφ_cont, hφ_sol⟩
    have hs_icc : s ∈ Set.Icc s t₀ := ⟨le_rfl, hst₀⟩
    obtain ⟨δ, _, u_loc, _, φ_loc, hδ, _, _, hφ_loc_s, _, hu_cont, hloc, _⟩ :=
      exists_smooth_local_branch hσ₁ hn hKE₁ A hα0 hα1 hs0 (hst₀.trans_lt ht₀1)
        (hφ_sol s hs_icc).1 (hφ_sol s hs_icc).2
    let s' : ℝ := max (s / 2) (s - δ / 2)
    have hs'0 : 0 < s' := lt_of_lt_of_le (half_pos hs0) (le_max_left _ _)
    have hs'_lt : s' < s := max_lt (half_lt_self hs0) (by linarith)
    have hsub : Set.Icc s' s ⊆ Set.Ioo (s - δ) (s + δ) := fun t ht ↦
      ⟨by linarith [le_max_right (s / 2) (s - δ / 2), ht.1], by linarith [ht.2]⟩
    have hc_loc : ContinuousOn (fun t ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ_loc t))
        (Set.Icc s' s) :=
      (hu_cont.mono hsub).congr fun t ht ↦ (hloc t (hsub ht)).1
    exact ⟨s', hglue hs'0 hs'_lt.le hst₀ hφ_loc_s hφt₀ hc_loc hφ_cont
      (fun t ht ↦ (hloc t (hsub ht)).2) hφ_sol, hs'_lt⟩
  -- Show `sInf S_branch = 0`.
  set B_J : ℝ := σ₁.archimedeanAubinJ hn 0 φ₀
  set s_inf : ℝ := sInf S_branch
  have hs_inf_nn : 0 ≤ s_inf := le_csInf hS_ne fun _ hs ↦ hs.1.1.le
  have hs_inf_le : s_inf ≤ t₀ := csInf_le hS_bdd ht₀_mem
  have hs_inf_zero : s_inf = 0 := by
    by_contra hne
    have hs_inf_pos : 0 < s_inf := lt_of_le_of_ne hs_inf_nn (Ne.symm hne)
    have hs_inf_lt1 : s_inf < 1 := hs_inf_le.trans_lt ht₀1
    have hex_seq (k : ℕ) : ∃ s ∈ S_branch, s < s_inf + ((k : ℝ) + 1)⁻¹ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right s_inf (by positivity))
    choose sk hsk_mem hsk_lt using hex_seq
    have hsk_ge (k : ℕ) : s_inf ≤ sk k := csInf_le hS_bdd (hsk_mem k)
    have hsk_lim : Tendsto sk atTop (𝓝 s_inf) := by
      have hhi : Tendsto (fun k : ℕ ↦ s_inf + ((k : ℝ) + 1)⁻¹) atTop (𝓝 s_inf) := by
        simpa only [add_zero, one_div] using
          (tendsto_const_nhds (x := s_inf)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi hsk_ge
        fun k ↦ (hsk_lt k).le
    choose φk hφk_t₀ hφk_cont hφk_sol using fun k ↦ (hsk_mem k).2
    let ψk (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φk k (sk k)
    have hsk_icc (k : ℕ) : sk k ∈ Set.Icc (sk k) t₀ := ⟨le_rfl, (hsk_mem k).1.2⟩
    have hτk (k : ℕ) : (σ₁.perturbedForm (ψk k)).IsKahler E := (hφk_sol k (sk k) (hsk_icc k)).1
    have hMAk (k : ℕ) : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (ψk k)) hn x =
        Real.exp (-sk k * ψk k x) := (hφk_sol k (sk k) (hsk_icc k)).2
    have hJk (k : ℕ) : σ₁.archimedeanAubinJ hn 0 (ψk k) ≤ B_J := by
      have hmono := monotoneOn_archimedeanAubinJ_of_smoothBranch hσ₁ hn hKE₁ A hα0 hα1
        (hsk_mem k).1.1 ht₀1 (hφk_cont k) (hφk_sol k)
      have hle := hmono (hsk_icc k) ⟨(hsk_mem k).1.2, le_rfl⟩ (hsk_mem k).1.2
      dsimp only at hle
      rwa [hφk_t₀ k] at hle
    obtain ⟨B₀, _, hC0⟩ :=
      exists_uniform_c0_bound_of_continuity_mongeAmpere hσ₁ hn hn1 hKE₁ B_J
    let _ := kahlerRiemannianBundle hσ₁
    let _ := kahlerContMDiffRiemannianBundle hσ₁
    obtain ⟨c₁, _, C_hol, hc₁, _, _, hEst⟩ :=
      exists_c2Alpha_and_metric_bound_of_continuity_mongeAmpere hσ₁ hn hKE₁
        (fun _ _ _ ↦ rfl) A hα'0 hα'1 B₀
    have hψk_est (k : ℕ) :=
      hEst (sk k) (hsk_mem k).1.1.le ((hsk_mem k).1.2.trans ht₀1.le) (ψk k) (hτk k)
        (hC0 (sk k) (hsk_mem k).1.1 ((hsk_mem k).1.2.trans ht₀1.le) (ψk k) (hτk k) (hMAk k)
          (hJk k))
        (hMAk k)
    obtain ⟨u_lim, m, hm, hu_lim⟩ :=
      exists_tendsto_of_bounded_c2Alpha A hαα' (fun k ↦ (hψk_est k).2)
    have hu_lim' : Tendsto (fun k ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k)))
        atTop (𝓝 u_lim) := by
      have heq : (fun k ↦ c2AlphaInclusion A hαα'.le
          (ManifoldC2Alpha.ofSmooth A α' hα'1.le (ψk (m k)))) =
          fun k ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k)) :=
        funext fun k ↦ c2AlphaInclusion_ofSmooth A hαα'.le hα'1.le (ψk (m k))
      rwa [heq] at hu_lim
    have hu_lim_kah : u_lim ∈ kahlerCandidateSet hσ₁ A hα1.le :=
      mem_kahlerCandidateSet_of_tendsto_of_metric_lower_bound hσ₁ A hα1.le hc₁
        (fun k ↦ hτk (m k)) (fun k x v ↦ ((hψk_est (m k)).1 x v).1) hu_lim'
    have hcont_lim : contOp hσ₁ A hα1.le (s_inf, u_lim) = 0 := by
      have hpair : Tendsto (fun k ↦ (sk (m k), ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k))))
          atTop (𝓝 (s_inf, u_lim)) := (hsk_lim.comp hm.tendsto_atTop).prodMk_nhds hu_lim'
      have h1 : Tendsto (fun k ↦ contOp hσ₁ A hα1.le
          (sk (m k), ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k))))
          atTop (𝓝 (contOp hσ₁ A hα1.le (s_inf, u_lim))) :=
        ((contDiff_contOp hσ₁ A hα1.le).continuous.tendsto (s_inf, u_lim)).comp hpair
      have h2 : Tendsto (fun k ↦ contOp hσ₁ A hα1.le
          (sk (m k), ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k))))
          atTop (𝓝 0) := by
        have hzero : (fun k ↦ contOp hσ₁ A hα1.le
            (sk (m k), ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k)))) = fun _ ↦ 0 :=
          funext fun k ↦ (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1.le (sk (m k)) (hτk (m k))).2
            (hMAk (m k))
        rw [hzero]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    obtain ⟨ψ_inf, hψ_inf_of, hψ_inf_kah, hψ_inf_MA⟩ :=
      exists_smooth_of_contOp_eq_zero hσ₁ hn A hα0 hα1 hu_lim_kah hcont_lim
    obtain ⟨δ, r, u_loc, _, φ_loc, hδ, hr, hu_loc_s, _, _, hu_loc_cont, hloc, huniq⟩ :=
      exists_smooth_local_branch hσ₁ hn hKE₁ A hα0 hα1 hs_inf_pos hs_inf_lt1 hψ_inf_kah hψ_inf_MA
    have hu_loc_eq : u_loc s_inf = u_lim := hu_loc_s.trans hψ_inf_of
    have hev_s : ∀ᶠ k in atTop, sk (m k) < s_inf + δ :=
      (hsk_lim.comp hm.tendsto_atTop).eventually (gt_mem_nhds (by linarith))
    have hev_u : ∀ᶠ k in atTop,
        ‖ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k)) - u_loc s_inf‖ < r := by
      have h1 := hu_lim'.eventually (Metric.ball_mem_nhds u_lim hr)
      filter_upwards [h1] with k hk
      simpa only [Metric.mem_ball, dist_eq_norm, hu_loc_eq] using hk
    obtain ⟨k₀, hk₀_s, hk₀_u⟩ := (hev_s.and hev_u).exists
    set s_k := sk (m k₀)
    have hs_k_ioo : s_k ∈ Set.Ioo (s_inf - δ) (s_inf + δ) :=
      ⟨by linarith [hsk_ge (m k₀)], hk₀_s⟩
    have hsol_k₀ : contOp hσ₁ A hα1.le (s_k, ManifoldC2Alpha.ofSmooth A α hα1.le (ψk (m k₀))) = 0 :=
      (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1.le s_k (hτk (m k₀))).2 (hMAk (m k₀))
    have hmatch : φ_loc s_k = φk (m k₀) s_k :=
      ofSmooth_c2Alpha_injective A hα1.le <|
        (hloc s_k hs_k_ioo).1.trans (huniq s_k hs_k_ioo _ hk₀_u hsol_k₀).symm
    have hsub : Set.Icc s_inf s_k ⊆ Set.Ioo (s_inf - δ) (s_inf + δ) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc_loc : ContinuousOn (fun t ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ_loc t))
        (Set.Icc s_inf s_k) :=
      (hu_loc_cont.mono hsub).congr fun t ht ↦ (hloc t (hsub ht)).1
    have hs_inf_mem : s_inf ∈ S_branch :=
      hglue hs_inf_pos (hsk_ge (m k₀)) (hsk_mem (m k₀)).1.2 hmatch (hφk_t₀ (m k₀))
        hc_loc (hφk_cont (m k₀)) (fun t ht ↦ (hloc t (hsub ht)).2) (hφk_sol (m k₀))
    obtain ⟨s', hs'_mem, hs'_lt⟩ := hdown s_inf hs_inf_mem
    exact (csInf_le hS_bdd hs'_mem).not_gt hs'_lt
  -- Finish via `SmallTimeUnique` and connectedness of `Icc s t₀`.
  obtain ⟨δ_small, hδ_small, hsmall⟩ :=
    exists_eq_zero_of_continuity_mongeAmpere_small_t hσ₁ hn hn1 hKE₁ B_J
  have hlt_min : sInf S_branch < min δ_small t₀ := by
    change s_inf < min δ_small t₀
    rw [hs_inf_zero]
    exact lt_min hδ_small ht₀0
  obtain ⟨s, ⟨⟨hs0, hst₀⟩, φ, hφt₀, hφ_cont, hφ_sol⟩, hs_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne hlt_min
  have hJs : σ₁.archimedeanAubinJ hn 0 (φ s) ≤ B_J := by
    have hmono := monotoneOn_archimedeanAubinJ_of_smoothBranch hσ₁ hn hKE₁ A hα0 hα1
      hs0 ht₀1 hφ_cont hφ_sol
    have hle := hmono ⟨le_rfl, hst₀⟩ ⟨hst₀, le_rfl⟩ hst₀
    dsimp only at hle
    rwa [hφt₀] at hle
  have hφs_zero : φ s = 0 :=
    hsmall s hs0 (lt_of_lt_of_le hs_lt (min_le_left _ _)) (φ s)
      (hφ_sol s ⟨le_rfl, hst₀⟩).1 (hφ_sol s ⟨le_rfl, hst₀⟩).2 hJs
  let _ : ConnectedSpace ↥(Set.Icc s t₀) := isConnected_iff_connectedSpace.mp (isConnected_Icc hst₀)
  let Z : Set ↥(Set.Icc s t₀) := {t | φ t.1 = 0}
  have hZ_ne : Z.Nonempty := ⟨⟨s, le_rfl, hst₀⟩, hφs_zero⟩
  have hφ_sub :
      Continuous (fun t : ↥(Set.Icc s t₀) ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ t.1)) :=
    hφ_cont.domRestrict
  have hZ_closed : IsClosed Z := by
    have hpre : Z = (fun t : ↥(Set.Icc s t₀) ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (φ t.1)) ⁻¹'
        {0} := by
      ext t
      simp only [Z, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ h ▸ ofSmooth_c2Alpha_zero A hα1.le,
        fun h ↦ ofSmooth_c2Alpha_injective A hα1.le (h.trans (ofSmooth_c2Alpha_zero A hα1.le).symm)⟩
    rw [hpre]
    exact isClosed_singleton.preimage hφ_sub
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have ht0 : 0 < t.1 := hs0.trans_le t.2.1
    have ht1 : t.1 < 1 := t.2.2.trans_lt ht₀1
    obtain ⟨δ, r, hδ, hr, huniq0⟩ :=
      exists_local_unique_zero_contOp hσ₁ hn hKE₁ A hα0 hα1 ht0 ht1
    have hev_ioo : ∀ᶠ τ : ↥(Set.Icc s t₀) in 𝓝 t, τ.1 ∈ Set.Ioo (t.1 - δ) (t.1 + δ) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith))
    have hev_norm : ∀ᶠ τ : ↥(Set.Icc s t₀) in 𝓝 t,
        ‖ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ.1)‖ < r := by
      have h0 : ManifoldC2Alpha.ofSmooth A α hα1.le (φ t.1) = 0 := by
        change φ t.1 = 0 at ht
        rw [ht]
        exact ofSmooth_c2Alpha_zero A hα1.le
      have h1 := hφ_sub.continuousAt.preimage_mem_nhds
        (h0 ▸ Metric.ball_mem_nhds (0 : ManifoldC2Alpha A α) hr)
      filter_upwards [h1] with τ hτ
      simpa only [mem_preimage, Metric.mem_ball, h0, dist_zero_right] using hτ
    filter_upwards [hev_ioo, hev_norm] with τ hτ_ioo hτ_norm
    have hcont_τ : contOp hσ₁ A hα1.le (τ.1, ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ.1)) = 0 :=
      (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1.le τ.1 (hφ_sol τ.1 τ.2).1).2 (hφ_sol τ.1 τ.2).2
    have h0 := huniq0 τ.1 hτ_ioo (ManifoldC2Alpha.ofSmooth A α hα1.le (φ τ.1)) hτ_norm hcont_τ
    exact ofSmooth_c2Alpha_injective A hα1.le (h0.trans (ofSmooth_c2Alpha_zero A hα1.le).symm)
  have hZ_univ : Z = Set.univ :=
    (isClopen_iff.mp ⟨hZ_closed, hZ_open⟩).resolve_left hZ_ne.ne_empty
  have ht₀_in : (⟨t₀, hst₀, le_rfl⟩ : ↥(Set.Icc s t₀)) ∈ Z := by rw [hZ_univ]; trivial
  exact hφt₀.symm.trans ht₀_in

omit [FiniteDimensional ℂ E] in
private theorem mpullback_inv_mpullback (g : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    let ginv : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M := g⁻¹
    SmoothForm.mpullback ginv (ginv.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
      (SmoothForm.mpullback g (g.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ) = σ := by
  intro ginv
  have hmul : SmoothForm.mpullback (g * ginv)
      ((g * ginv).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ =
      SmoothForm.mpullback ginv (ginv.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (SmoothForm.mpullback g (g.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ) := by
    have hcoe : (⇑(g * ginv) : M → M) = ⇑g ∘ ⇑ginv := Diffeomorph.coe_mul g ginv
    have hd₁ := (g.isLocalDiffeomorph.restrictScalars ℝ).contMDiff.mdifferentiable (by simp)
    have hd₂ := (ginv.isLocalDiffeomorph.restrictScalars ℝ).contMDiff.mdifferentiable (by simp)
    apply SmoothBundleForm.ext_eval₂
    intro x u v
    simp only [SmoothForm.eval₂_mpullback, hcoe, Function.comp_apply,
      mfderiv_comp_apply x (hd₁ (ginv x)) (hd₂ x)]
  rw [← hmul]
  ext x v
  rw [SmoothForm.coe_mpullback, show g * ginv = 1 from mul_inv_cancel g, Diffeomorph.coe_one,
    mpullback_id]

private theorem stepBC_eq_zero_of_bifurcOp
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    {k : ℕ} (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂))
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (c : Fin k → ℝ) (w : ManifoldC2Alpha A α)
    (hkah : (1 - t) • w ∈ kahlerCandidateSet hσ₂ A hα1.le)
    (hbif : bifurcOp hσ₂ A hα1.le (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le)
      (t, c, w) = 0) :
    ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ManifoldC2Alpha.ofSmooth A α hα1.le ψ = (1 - t) • w ∧
      multiFlowPot hσ₁ hσ₂ hKE₂ hn b c +
        compBiholomorph ψ
          (multiHalfGradFlow hσ₂ hKE₂ (fun j ↦ (b j).1) (fun j ↦ (b j).2) c) = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hpos_t := (mem_kahlerCandidateSet_iff hσ₂ A hα1.le _).mp hkah
  have hvol := (bifurcOp_eq_zero_iff hσ₂ A hα1.le
    (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le) ht1.ne c w).mp hbif
  let g_t : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (2 * (1 - t)) • multiFlowPsi hσ₁ hσ₂ hKE₂ hn b c
  have hexp_eq :
      (2 * (1 - t)) • (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le c -
          t • ManifoldC2Alpha.toC0Alpha A α hα1.le w) =
        (-2 * t) • ManifoldC2Alpha.toC0Alpha A α hα1.le ((1 - t) • w) +
          ManifoldC0Alpha.ofSmooth A α hα1.le g_t := by
    refine ManifoldC0Alpha.ext fun x ↦ ?_
    rw [ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.sub_apply, ManifoldC0Alpha.smul_apply,
      ManifoldC0Alpha.add_apply, ManifoldC0Alpha.smul_apply, ManifoldC2Alpha.toC0Alpha_apply,
      ManifoldC2Alpha.toC0Alpha_apply, ManifoldC2Alpha.smul_apply, ManifoldC0Alpha.ofSmooth_apply]
    have hpsi_at : (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le c : M → ℝ) x =
        multiFlowPsi hσ₁ hσ₂ hKE₂ hn b c x :=
      ManifoldC0Alpha.ofSmooth_apply A α hα1.le (multiFlowPsi hσ₁ hσ₂ hKE₂ hn b c) x
    have hg_at : g_t x = (2 * (1 - t)) * multiFlowPsi hσ₁ hσ₂ hKE₂ hn b c x := rfl
    rw [hpsi_at, hg_at]
    ring
  rw [hexp_eq] at hvol
  obtain ⟨ψ, hψ_of, hψ_kah, hψ_MA⟩ :=
    exists_smooth_of_volRatioSqOp_eq_exp hσ₂ hn A hα0 hα1 ((1 - t) • w) hpos_t (-2 * t) g_t hvol
  let Φ_t := multiHalfGradFlow hσ₂ hKE₂ (fun j ↦ (b j).1) (fun j ↦ (b j).2) c
  let φ_pot := multiFlowPot hσ₁ hσ₂ hKE₂ hn b c
  let φ_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ_pot + compBiholomorph ψ Φ_t
  set σ_pull : SmoothTwoForm 𝓘(ℝ, E) M :=
    SmoothForm.mpullback Φ_t (Φ_t.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂
  have hσ_pull : σ_pull.IsKahler E := hσ₂.mpullback_diffeomorph Φ_t
  have hKE_pull : IsKahlerEinstein hσ_pull 1 := hKE₂.mpullback Φ_t
  have hσ_pull_eq : σ_pull = σ₁.perturbedForm φ_pot :=
    (exists_potential_mongeAmpere_of_isKahlerEinstein_one hσ₁ hσ_pull hn hKE₁ hKE_pull).1
  have hpert_eq : σ₁.perturbedForm φ_tilde =
      SmoothForm.mpullback Φ_t (Φ_t.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (σ₂.perturbedForm ψ) := by
    rw [mpullback_perturbedForm Φ_t σ₂ ψ, SmoothTwoForm.perturbedForm_def,
      SmoothTwoForm.perturbedForm_def]
    change σ₁ + realIDelDelBar E φ_tilde = σ_pull + realIDelDelBar E (compBiholomorph ψ Φ_t)
    rw [hσ_pull_eq, SmoothTwoForm.perturbedForm_def]
    dsimp only [φ_tilde]
    rw [map_add, add_assoc]
  have hτ_tilde : (σ₁.perturbedForm φ_tilde).IsKahler E := by
    rw [hpert_eq]
    exact hψ_kah.mpullback_diffeomorph Φ_t
  have hMA_tilde (x : M) :
      volumeRatioFun σ₁ (σ₁.perturbedForm φ_tilde) hn x = Real.exp (-t * φ_tilde x) := by
    rw [hpert_eq, volumeRatioFun_mul hσ₁ hσ_pull hn x, volumeRatioFun_mpullback Φ_t hσ₂ hn x]
    have hvr1 : volumeRatioFun σ₁ σ_pull hn x = Real.exp (-φ_pot x) := by
      change volumeRatioFun σ₁ σ_pull hn x = Real.exp (-(-logVolumeRatio hσ₁ hσ_pull hn x))
      rw [neg_neg, logVolumeRatio_apply, Real.exp_log (volumeRatioFun_pos hσ₁ hσ_pull hn x)]
    have hpsi_at : multiFlowPsi hσ₁ hσ₂ hKE₂ hn b c (Φ_t x) = φ_pot x := by
      change compBiholomorph φ_pot Φ_t.symm (Φ_t x) = φ_pot x
      rw [compBiholomorph_apply, Φ_t.symm_apply_apply]
    rw [hvr1, hψ_MA (Φ_t x), ← Real.exp_add]
    congr 1
    have hg_at : g_t (Φ_t x) = (2 * (1 - t)) * φ_pot x := by
      change (2 * (1 - t)) * multiFlowPsi hσ₁ hσ₂ hKE₂ hn b c (Φ_t x) = _
      rw [hpsi_at]
    have hft_at : φ_tilde x = φ_pot x + ψ (Φ_t x) := rfl
    rw [hg_at, hft_at]
    ring
  exact ⟨ψ, hψ_of, eq_zero_of_continuity_mongeAmpere hσ₁ hn hn1 hKE₁ ht0 ht1 hτ_tilde hMA_tilde⟩

private theorem logVolumeRatio_eq_zero_of_ortho_eigenOne
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (hortho : ∀ v ∈ kahlerEigenOneSpace hσ₂,
      ∫ x : KahlerSpace hσ₂, (-logVolumeRatio hσ₁ hσ₂ hn) x.ofWithMetric *
        v x.ofWithMetric ∂kahlerVolume hσ₂ = 0) :
    -logVolumeRatio hσ₁ hσ₂ hn = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := -logVolumeRatio hσ₁ hσ₂ hn
  obtain ⟨A⟩ := exists_precompactAtlas (E := E) (M := M)
  let α : ℝ≥0 := (1 : ℝ≥0) / 2
  have hα0 : (0 : ℝ≥0) < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  obtain ⟨k, b, ε, c, w, hε, hc_cont, hw_cont, hc1, hbw⟩ :=
    exists_bifurcOp_branch_near_one hσ₁ hσ₂ hn hKE₁ hKE₂ hortho A hα0 hα1
  have h0_mem : (0 : ManifoldC2Alpha A α) ∈ kahlerCandidateSet hσ₂ A hα1.le := by
    have h0_kah : (σ₂.perturbedForm 0).IsKahler E := by
      simpa only [SmoothTwoForm.perturbedForm_zero] using hσ₂
    rw [← ofSmooth_c2Alpha_zero A hα1.le]
    exact ofSmooth_mem_kahlerCandidateSet hσ₂ A hα1.le h0_kah
  have hioo1 : Set.Ioo (1 - ε) (1 + ε) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hw_at1 : ContinuousAt w 1 := hw_cont.continuousAt hioo1
  have hsmul_at1 : ContinuousAt (fun t : ℝ ↦ (1 - t) • w t) 1 :=
    (continuousAt_const.sub continuousAt_id).smul hw_at1
  obtain ⟨δ_k, hδ_k, hball_kah⟩ := Metric.mem_nhds_iff.mp <|
    hsmul_at1.preimage_mem_nhds <| (isOpen_kahlerCandidateSet hσ₂ A hα1.le).mem_nhds <| by
      simpa only [sub_self, zero_smul] using h0_mem
  let ε' : ℝ := min (min ε δ_k) 1
  have hε'0 : 0 < ε' := lt_min (lt_min hε hδ_k) zero_lt_one
  have hε'_le_ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε'_le_δ : ε' ≤ δ_k := (min_le_left _ _).trans (min_le_right _ _)
  have hε'_le_1 : ε' ≤ 1 := min_le_right _ _
  let tm (m : ℕ) : ℝ := 1 - ε' / ((m : ℝ) + 2)
  have htm_mem (m : ℕ) : tm m ∈ Set.Ioo (1 - ε') 1 := by
    have hm2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv_pos : 0 < ε' / ((m : ℝ) + 2) := div_pos hε'0 (by linarith)
    have hdiv_lt : ε' / ((m : ℝ) + 2) < ε' := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    exact ⟨by dsimp only [tm]; linarith, by dsimp only [tm]; linarith⟩
  have htm_lim : Tendsto tm atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using h.comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto (fun m : ℕ ↦ ε' / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hc_lim : Tendsto (fun m ↦ c (tm m)) atTop (𝓝 0) := by
    rw [← hc1]
    exact (hc_cont.continuousAt hioo1).tendsto.comp htm_lim
  have hnorm_lim : Tendsto (fun m ↦ ‖(1 - tm m) • w (tm m)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_smul, norm_zero] using
      (hsmul_at1.norm.tendsto).comp htm_lim
  have hpsi_cont : Continuous (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le) :=
    (contDiff_multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le).continuous
  ext x
  have hpsi_lim : Tendsto (fun m ↦ multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m)) x)
      atTop (𝓝 (φ₀ x)) := by
    have h1 : Tendsto (fun m ↦
        ManifoldC0Alpha.evalCLM (A := A) (α := α) x
          (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le (c (tm m))))
        atTop (𝓝 (ManifoldC0Alpha.evalCLM (A := A) (α := α) x
          (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le 0))) :=
      (((ManifoldC0Alpha.evalCLM (A := A) (α := α) x).continuous.comp hpsi_cont).tendsto 0).comp
        hc_lim
    have hfn : (fun m ↦ ManifoldC0Alpha.evalCLM (A := A) (α := α) x
        (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le (c (tm m)))) =
        fun m ↦ multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m)) x :=
      funext fun m ↦ ManifoldC0Alpha.ofSmooth_apply A α hα1.le
        (multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m))) x
    have hval0 : ManifoldC0Alpha.evalCLM (A := A) (α := α) x
        (multiFlowPsiC0Alpha hσ₁ hσ₂ hKE₂ hn b A α hα1.le 0) = φ₀ x := by
      rw [multiFlowPsiC0Alpha_zero]
      exact ManifoldC0Alpha.ofSmooth_apply A α hα1.le φ₀ x
    rwa [hfn, hval0] at h1
  have habs_le (m : ℕ) : |multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m)) x| ≤
      ‖(1 - tm m) • w (tm m)‖ := by
    have ht := htm_mem m
    have ht_eps : tm m ∈ Set.Ioo (1 - ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_ball : tm m ∈ Metric.ball (1 : ℝ) δ_k := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨ψ, hψ_of, hsum0⟩ := stepBC_eq_zero_of_bifurcOp hσ₁ hσ₂ hn hn1 hKE₁ hKE₂ b A hα0 hα1
      (by linarith [ht.1]) ht.2 (c (tm m)) (w (tm m)) (hball_kah ht_ball) (hbw (tm m) ht_eps)
    let Φ_m := multiHalfGradFlow hσ₂ hKE₂ (fun j ↦ (b j).1) (fun j ↦ (b j).2) (c (tm m))
    have hx0 : (multiFlowPot hσ₁ hσ₂ hKE₂ hn b (c (tm m)) + compBiholomorph ψ Φ_m) (Φ_m.symm x) =
        (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (Φ_m.symm x) :=
      congrArg (fun f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ f (Φ_m.symm x)) hsum0
    rw [ContMDiffMap.coe_add, Pi.add_apply, compBiholomorph_apply, Φ_m.apply_symm_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply] at hx0
    have hpsi_eq : multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m)) x =
        multiFlowPot hσ₁ hσ₂ hKE₂ hn b (c (tm m)) (Φ_m.symm x) := rfl
    have hneg : multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m)) x = -ψ x := by linarith
    rw [hneg, abs_neg]
    have hval : ψ x = ((1 - tm m) • w (tm m)) x := by
      rw [← hψ_of, ManifoldC2Alpha.ofSmooth_apply]
    rw [hval]
    exact ManifoldC2Alpha.abs_apply_le_norm _ _
  have habs_zero : Tendsto (fun m ↦ |multiFlowPsi hσ₁ hσ₂ hKE₂ hn b (c (tm m)) x|)
      atTop (𝓝 0) := squeeze_zero (fun _ ↦ abs_nonneg _) habs_le hnorm_lim
  have h0 : |φ₀ x| = 0 := tendsto_nhds_unique hpsi_lim.abs habs_zero
  exact abs_eq_zero.mp h0

/-- **Bando–Mabuchi uniqueness of Kähler–Einstein Fano metrics**:
on a compact connected Hausdorff complex manifold `M`, any two Kähler–Einstein metrics `σ₁, σ₂`
with `Ric(σ₁) = σ₁` and `Ric(σ₂) = σ₂` are related by a biholomorphism `Φ` in the identity
component `Aut₀(M)` (`identityComponent E M`) such that `Φ^* σ₁ = σ₂`. -/
theorem bandoMabuchi_exists_mem_identityComponent_mpullback_eq_main
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (hKE₂ : IsKahlerEinstein hσ₂ 1) :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      Φ ∈ identityComponent E M ∧
        SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁ = σ₂ := by
  set n := Module.finrank ℂ E
  have hn : Module.finrank ℂ E = n := rfl
  by_cases hn0 : n = 0
  · exact bandoMabuchi_of_finrank_eq_zero (hn.trans hn0)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  obtain ⟨g₀, hg₀_mem, hortho⟩ :=
    exists_mem_identityComponent_logVolumeRatio_ortho_eigenOne hσ₁ hσ₂ hn hn1 hKE₁ hKE₂
  let σ₂' : SmoothTwoForm 𝓘(ℝ, E) M :=
    SmoothForm.mpullback g₀ (g₀.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂
  have hσ₂' : σ₂'.IsKahler E := hσ₂.mpullback_diffeomorph g₀
  have hKE₂' : IsKahlerEinstein hσ₂' 1 := hKE₂.mpullback g₀
  have hφ₀_zero : -logVolumeRatio hσ₁ hσ₂' hn = 0 :=
    logVolumeRatio_eq_zero_of_ortho_eigenOne hσ₁ hσ₂' hn hn1 hKE₁ hKE₂' hortho
  have hσ₂'_eq_σ₁ : σ₂' = σ₁ := by
    have hspec := (exists_potential_mongeAmpere_of_isKahlerEinstein_one hσ₁ hσ₂' hn hKE₁ hKE₂').1
    rw [hspec, hφ₀_zero, SmoothTwoForm.perturbedForm_zero]
  refine ⟨g₀⁻¹, Subgroup.inv_mem _ hg₀_mem, ?_⟩
  rw [← hσ₂'_eq_σ₁]
  exact mpullback_inv_mpullback g₀ σ₂

end ContinuityMethod

end BandoMabuchi
end TauCeti

end
