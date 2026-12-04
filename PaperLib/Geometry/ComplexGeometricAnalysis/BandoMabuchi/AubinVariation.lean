/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.TopFormRatio
import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerLichnerowicz
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# First Variation and Continuity-Path Monotonicity of the Aubin Functional

This module establishes the variation theory of the Archimedean Aubin functional `archimedeanAubinJ`
along smooth paths of Kähler potentials, its criticality along the biholomorphic flow
`halfGradFlow` at a minimizer on `Aut₀(M)`, and its monotonicity along Aubin's continuity path.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set
open PaperLib.Geometry.Complex (IsKahlerEinstein)
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti
namespace BandoMabuchi

section PathVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] in
private theorem isBoundedBilinearMap_wedge (k l : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun p : (E [⋀^Fin k]→L[ℝ] ℝ) × (E [⋀^Fin l]→L[ℝ] ℝ) ↦
        ContinuousAlternatingMap.wedge p.1 p.2) where
  add_left := fun _ _ _ ↦ ContinuousAlternatingMap.wedge_add_left _ _ _
  smul_left := fun _ _ _ ↦ ContinuousAlternatingMap.wedge_smul_left _ _ _
  add_right := fun _ _ _ ↦ ContinuousAlternatingMap.wedge_add_right _ _ _
  smul_right := fun _ _ _ ↦ ContinuousAlternatingMap.wedge_smul_right _ _ _
  bound := ⟨((k + l).choose k : ℝ) + 1, by positivity, fun α β ↦ by
    have h := ContinuousAlternatingMap.norm_wedge_le α β
    have hnn : 0 ≤ ‖α‖ * ‖β‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith⟩

private def altEvalCLM {k : ℕ} (v : Fin k → E) : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  have hblm : IsBoundedLinearMap ℝ (fun Ω : E [⋀^Fin k]→L[ℝ] ℝ ↦ Ω v) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      ⟨(∏ i : Fin k, ‖v i‖) + 1, by positivity, fun Ω ↦ by
        calc ‖Ω v‖ ≤ ‖Ω‖ * ∏ i : Fin k, ‖v i‖ := Ω.le_opNorm v
          _ ≤ ((∏ i : Fin k, ‖v i‖) + 1) * ‖Ω‖ := by nlinarith [norm_nonneg Ω]⟩⟩
  ContinuousLinearMap.mk
    { toFun := fun Ω ↦ Ω v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    hblm.continuous

private theorem tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {ι : Type*} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Nonlinear path derivative of `log volumeRatioFun`**: if `s ↦ φ s` passes through
`φ s₀ ∈ σ.kahlerPotentials` and `s ↦ (σ.perturbedForm (φ s)).1 x` has derivative
`(realIDelDelBar E φ').1 x` at `s₀`, then
`d/ds|_{s=s₀} log volRatio(σ, σ_{φ s})(x) = (1/2) Δ_{σ_{φ s₀}} φ'(x)`. -/
theorem hasDerivAt_log_volumeRatioFun_path {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {s₀ : ℝ} (hφ₀ : φ s₀ ∈ σ.kahlerPotentials) (x : M)
    (hderiv : HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ (σ.perturbedForm (φ s)).1 x) ((realIDelDelBar E φ').1 x) s₀) :
    HasDerivAt
      (fun s ↦ Real.log (volumeRatioFun σ (σ.perturbedForm (φ s)) hn x))
      ((2⁻¹ : ℝ) * kahlerLaplacian ((hσ.isKahler_perturbedForm_iff (φ s₀)).mpr hφ₀) φ' x) s₀ := by
  let b : Module.Basis (Fin (2 * n)) ℝ E :=
    unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)
  let P : (E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ := fun A ↦
    ((n.factorial : ℝ)⁻¹ * altWedgeProd (E := E) (fun _ : Fin n ↦ A) b) / (σ.volumeForm n).1 x b
  have hP_cd : ContDiff ℝ ∞ P := by
    have hwedge_cd : ∀ k : ℕ, ContDiff ℝ ∞
        (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ altWedgeProd (E := E) (fun _ : Fin k ↦ A)) := by
      intro k
      induction k with
      | zero => exact contDiff_const
      | succ k ih =>
        have hstep : (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦
              altWedgeProd (E := E) (fun _ : Fin (k + 1) ↦ A)) =
            fun A ↦ ContinuousAlternatingMap.wedge
              (altWedgeProd (E := E) (fun _ : Fin k ↦ A)) A := by
          funext A
          simp only [altWedgeProd_succ, Fin.init_def]
        rw [hstep]
        exact (isBoundedBilinearMap_wedge (E := E) (2 * k) 2).contDiff.comp (ih.prodMk contDiff_id)
    exact (contDiff_const.mul ((altEvalCLM (E := E) b).contDiff.comp (hwedge_cd n))).div_const _
  have hP_eq (τ : SmoothTwoForm 𝓘(ℝ, E) M) : P (τ.1 x) = volumeRatioFun σ τ hn x := by
    have htr := topFormRatio_wedgePow hσ hn (τ := τ) x
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hwp : (τ.wedgePow n).1 x = altWedgeProd (E := E) (fun _ : Fin n ↦ τ.1 x) :=
      formAt_wedgePow τ n x
    dsimp only [P]
    rw [← hwp]
    change ((n.factorial : ℝ)⁻¹ * (τ.wedgePow n).1 x b) / (σ.volumeForm n).1 x b = _
    have htr' : (τ.wedgePow n).1 x b / (σ.volumeForm n).1 x b =
        (n.factorial : ℝ) * volumeRatioFun σ τ hn x := htr
    rw [mul_div_assoc, htr', inv_mul_cancel_left₀ hfac]
  set A₀ : E [⋀^Fin 2]→L[ℝ] ℝ := (σ.perturbedForm (φ s₀)).1 x
  set B : E [⋀^Fin 2]→L[ℝ] ℝ := (realIDelDelBar E φ').1 x
  have hτ₀ : (σ.perturbedForm (φ s₀)).IsKahler E := (hσ.isKahler_perturbedForm_iff (φ s₀)).mpr hφ₀
  have hP₀_pos : 0 < P A₀ := by rw [hP_eq]; exact volumeRatioFun_pos hσ hτ₀ hn x
  have hlogP_fd : HasFDerivAt (fun A ↦ Real.log (P A)) ((P A₀)⁻¹ • fderiv ℝ P A₀) A₀ :=
    (hP_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.log hP₀_pos.ne'
  have hlin_path := ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A₀
  have hlin_path' := hlin_path.congr_deriv (one_smul ℝ B)
  have hlin_chain := hlogP_fd.comp_hasDerivAt_of_eq (0 : ℝ) hlin_path' (by simp)
  have hlin_eq : (fun t : ℝ ↦ Real.log (P (A₀ + t • B))) =
      fun t : ℝ ↦ Real.log (volumeRatioFun σ (σ.perturbedForm (φ s₀ + t • φ')) hn x) := by
    funext t
    have hpert : (σ.perturbedForm (φ s₀ + t • φ')).1 x = A₀ + t • B := by
      have h1 : σ.perturbedForm (φ s₀ + t • φ') =
          σ.perturbedForm (φ s₀) + t • realIDelDelBar E φ' := by
        rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def, map_add, map_smul,
          add_assoc]
      rw [h1]
      rfl
    rw [← hpert, hP_eq]
  change HasDerivAt (fun t : ℝ ↦ Real.log (P (A₀ + t • B))) _ 0 at hlin_chain
  rw [hlin_eq] at hlin_chain
  have hval : ((P A₀)⁻¹ • fderiv ℝ P A₀) B = (2⁻¹ : ℝ) * kahlerLaplacian hτ₀ φ' x :=
    hlin_chain.unique (hasDerivAt_log_volumeRatioFun hσ hn hφ₀ φ' x)
  have hmain := hlogP_fd.comp_hasDerivAt s₀ hderiv
  rw [hval] at hmain
  refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  exact congrArg Real.log (hP_eq (σ.perturbedForm (φ s))).symm

private theorem hasDerivAt_perturbedForm_flowPotential [CompactSpace M] [ConnectedSpace M]
    [T2Space M] {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hv : v ∈ kahlerEigenOneSpace hσ₂) (x : M) (r : ℝ) :
    HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun t ↦ (σ₁.perturbedForm (flowPotential hσ₂ hKE₂ φ₀ v hv t)).1 x)
      ((realIDelDelBar E (compBiholomorph v (halfGradFlow hσ₂ hKE₂ v hv r))).1 x) r := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let Φ := halfGradFlow hσ₂ hKE₂ v hv
  let X := (2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v
  have hX_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := X.contMDiff.of_le (by simp)
  have hX_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX_c2.of_le one_le_two
  let hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) ⇑X :=
    isCompleteVectorField_of_compactSpace hX_c1
  have hΦ_eq (t : ℝ) : (⇑(Φ t) : M → M) = globalFlow ⇑X hX_c1 hc t :=
    funext fun y ↦ holomorphicFlow_apply hσ₂ X _ t y
  have heq_form : (fun t ↦ (σ₁.perturbedForm (flowPotential hσ₂ hKE₂ φ₀ v hv t)).1 x) =
      fun t ↦ mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (globalFlow ⇑X hX_c1 hc t) σ₂.1 x := by
    funext t
    rw [(mpullback_halfGradFlow_eq_perturbedForm hσ₂ hKE₂ hφ₀ v hv t).symm,
      SmoothForm.coe_mpullback, hΦ_eq t]
  rw [heq_form]
  have h1 := hasDerivAt_mpullback_globalFlow (Z := ⇑X) (α := σ₂.1) hc hX_c2 x r
    (σ₂.mdifferentiableAt _)
  have hlie : mlieDerivForm ⇑X σ₂.1 = (realIDelDelBar E v).1 :=
    mlieDerivForm_half_kahlerGradientSection hσ₂ v
  have hdeq : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (globalFlow ⇑X hX_c1 hc r) (mlieDerivForm ⇑X σ₂.1) x =
      (realIDelDelBar E (compBiholomorph v (Φ r))).1 x := by
    rw [← hΦ_eq r, hlie]
    have hpull := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, E) M ↦ α.1 x)
      (mpullback_realIDelDelBar (Φ r) v)
    simpa only [SmoothForm.coe_mpullback] using hpull
  rwa [hdeq] at h1

/-- Along `halfGradFlow`, the flow potential `φ_s` preserves the exact Kähler–Einstein
Monge–Ampère equation `volumeRatioFun σ₁ (σ₁.perturbedForm φ_s) hn x = exp (-φ_s x)`. -/
theorem volumeRatioFun_flowPotential [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ₀ : σ₂ = σ₁.perturbedForm φ₀)
    (hMA₀ : ∀ x, volumeRatioFun σ₁ σ₂ hn x = Real.exp (-φ₀ x))
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (s : ℝ) (x : M) :
    volumeRatioFun σ₁ (σ₁.perturbedForm (flowPotential hσ₂ hKE₂ φ₀ v hv s)) hn x =
      Real.exp (-flowPotential hσ₂ hKE₂ φ₀ v hv s x) := by
  let Φ := halfGradFlow hσ₂ hKE₂ v hv
  let φ := flowPotential hσ₂ hKE₂ φ₀ v hv
  let h : ℝ → ℝ := fun r ↦ Real.log (volumeRatioFun σ₁ (σ₁.perturbedForm (φ r)) hn x) + φ r x
  have hderiv (r : ℝ) : HasDerivAt h 0 r := by
    have hpull_r : σ₁.perturbedForm (φ r) =
        SmoothForm.mpullback (Φ r) ((Φ r).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂ :=
      (mpullback_halfGradFlow_eq_perturbedForm hσ₂ hKE₂ hφ₀ v hv r).symm
    have hmem_r : φ r ∈ σ₁.kahlerPotentials := by
      rw [SmoothTwoForm.mem_kahlerPotentials_iff, hpull_r]
      exact (hσ₂.mpullback_diffeomorph (Φ r)).tames
    let vr : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := compBiholomorph v (Φ r)
    have hform_deriv := hasDerivAt_perturbedForm_flowPotential hσ₂ hKE₂ hφ₀ v hv x r
    have hlog_d := hasDerivAt_log_volumeRatioFun_path hσ₁ hn hmem_r x hform_deriv
    have hφ_d : HasDerivAt (fun t ↦ φ t x) (vr x) r := by
      have hcont : Continuous (fun t ↦ v (Φ t x)) :=
        v.contMDiff.continuous.comp
          ((contMDiff_halfGradFlow_uncurry hσ₂ hKE₂ v hv).comp
            (contMDiff_id.prodMk contMDiff_const)).continuous
      exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (φ₀ x)
    refine (hlog_d.add hφ_d).congr_deriv ?_
    have hlap : kahlerLaplacian ((hσ₁.isKahler_perturbedForm_iff (φ r)).mpr hmem_r) vr x =
        kahlerLaplacian hσ₂ v (Φ r x) := by
      have hlap_eq : ∀ {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E),
          σ₁.perturbedForm (φ r) = τ →
          kahlerLaplacian ((hσ₁.isKahler_perturbedForm_iff (φ r)).mpr hmem_r) vr x =
            kahlerLaplacian hτ vr x := by
        rintro τ hτ rfl; rfl
      rw [hlap_eq (hσ₂.mpullback_diffeomorph (Φ r)) hpull_r, kahlerLaplacian_compBiholomorph]
    rw [hlap]
    have heig := hv (Φ r x)
    change (2⁻¹ : ℝ) * kahlerLaplacian hσ₂ v (Φ r x) + v (Φ r x) = 0
    linarith
  have hconst : h s = h 0 := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) s 0
  have h0 : h 0 = 0 := by
    dsimp only [h, φ]
    rw [flowPotential_zero, ← hφ₀, hMA₀ x, Real.log_exp]; ring
  rw [h0] at hconst
  have hpos : 0 < volumeRatioFun σ₁ (σ₁.perturbedForm (φ s)) hn x := by
    have hpull_s : σ₁.perturbedForm (φ s) =
        SmoothForm.mpullback (Φ s) ((Φ s).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂ :=
      (mpullback_halfGradFlow_eq_perturbedForm hσ₂ hKE₂ hφ₀ v hv s).symm
    rw [hpull_s]; exact volumeRatioFun_pos hσ₁ (hσ₂.mpullback_diffeomorph (Φ s)) hn x
  have hlog : Real.log (volumeRatioFun σ₁ (σ₁.perturbedForm (φ s)) hn x) = -φ s x := by linarith
  rw [← Real.exp_log hpos, hlog]

private theorem exists_perturbedForm_uniform_bound [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {s₀ δ₂ C₂ : ℝ}
    (hC₂ : ∀ s ∈ Metric.ball s₀ δ₂,
      ∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
        |((σ.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ.perturbedForm (φ s₀)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤
          C₂ * |s - s₀| * ‖u‖ * ‖v‖) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      (∀ s ∈ Metric.ball s₀ (min δ₂ 1),
        ∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
          |(σ.perturbedForm (φ s)).1 x.ofWithMetric
            ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ M₁ * ‖u‖ * ‖v‖) ∧
      (∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
        |(σ.perturbedForm (φ s₀)).1 x.ofWithMetric
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ M₁ * ‖u‖ * ‖v‖) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_kahlerNorm_bound_twoForm hσ (σ.perturbedForm (φ s₀))
  refine ⟨M₀ + |C₂| + 1, by positivity, fun s hs x u v ↦ ?_, fun x u v ↦ ?_⟩
  · have hs2 : s ∈ Metric.ball s₀ δ₂ := Metric.ball_subset_ball (min_le_left _ _) hs
    have hs1 : |s - s₀| < 1 := by
      have h := Metric.mem_ball.mp hs
      rw [Real.dist_eq] at h
      exact lt_of_lt_of_le h (min_le_right _ _)
    have hsub := hC₂ s hs2 x u v
    have h0 := hM₀ x u v
    set w : Fin 2 → TangentSpace 𝓘(ℝ, E) x.ofWithMetric :=
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]
    have htri : |(σ.perturbedForm (φ s)).1 x.ofWithMetric w| ≤
        |((σ.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ.perturbedForm (φ s₀)).1 x.ofWithMetric) w| +
        |(σ.perturbedForm (φ s₀)).1 x.ofWithMetric w| := by
      have heq : (σ.perturbedForm (φ s)).1 x.ofWithMetric w =
          ((σ.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ.perturbedForm (φ s₀)).1 x.ofWithMetric) w +
          (σ.perturbedForm (φ s₀)).1 x.ofWithMetric w := by
        simp [ContinuousAlternatingMap.sub_apply]
      rw [heq]; exact abs_add_le _ _
    have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hC2_le : C₂ * |s - s₀| ≤ |C₂| := by
      have h1 : C₂ * |s - s₀| ≤ |C₂| * |s - s₀| :=
        mul_le_mul_of_nonneg_right (le_abs_self C₂) (abs_nonneg _)
      have h2 : |C₂| * |s - s₀| ≤ |C₂| * 1 :=
        mul_le_mul_of_nonneg_left hs1.le (abs_nonneg C₂)
      linarith
    have h1 : C₂ * |s - s₀| * ‖u‖ * ‖v‖ + M₀ * ‖u‖ * ‖v‖ ≤ (M₀ + |C₂| + 1) * ‖u‖ * ‖v‖ := by
      nlinarith
    linarith
  · have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (hM₀ x u v).trans (by nlinarith [abs_nonneg C₂])

private theorem hasDerivAt_archimedeanMongeAmpereEnergy_path [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {s₀ : ℝ} (hφ_deriv : ∀ x, HasDerivAt (fun s ↦ φ s x) (φ' x) s₀)
    (hform_deriv : ∀ x, HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ (σ.perturbedForm (φ s)).1 x) ((realIDelDelBar E φ').1 x) s₀)
    (hφ_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball s₀ δ, ∀ x,
      |φ s x - φ s₀ x| ≤ C * |s - s₀|)
    (hform_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball s₀ δ,
      ∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
        |((σ.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ.perturbedForm (φ s₀)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤
          C * |s - s₀| * ‖u‖ * ‖v‖) :
    HasDerivAt (fun s ↦ σ.archimedeanMongeAmpereEnergy hn (φ s))
      (∫ x : KahlerSpace hσ, φ' x.ofWithMetric *
        volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric ∂kahlerVolume hσ) s₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set o := complexOrientationFin E M hn
  set μ := kahlerVolume hσ
  have : IsFiniteMeasure μ :=
    show IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) (KahlerSpace hσ)) from inferInstance
  let b : Module.Basis (Fin (2 * n)) ℝ E :=
    unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)
  obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := hφ_lip
  obtain ⟨δ₂, hδ₂, C₂, hC₂⟩ := hform_lip
  obtain ⟨M₁, hM₁_nn, hbound_s, hbound_0⟩ := exists_perturbedForm_uniform_bound hσ hC₂
  let δ := min δ₁ (min δ₂ 1)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ one_pos)
  have hj_eq (j : Fin (n + 1)) : 2 * j.val + 2 * (n - j.val) = 2 * n := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)]
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq (s : ℝ) (_hs : s ≠ s₀) :
      slope (fun t ↦ σ.archimedeanMongeAmpereEnergy hn (φ t)) s₀ s =
        ((n + 1).factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
          ∫ x : KahlerSpace hσ,
            slope (fun t ↦ φ t x.ofWithMetric) s₀ s *
              topFormRatio hσ hn
                (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
                  (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
                    ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))
                x.ofWithMetric ∂μ := by
    rw [slope_def_field, SmoothTwoForm.archimedeanMongeAmpereEnergy_sub_eq hσ.isClosed
      hσ.invariant hn (φ s) (φ s₀), SmoothTwoForm.archimedeanMongeAmpereEnergy_def]
    have hpert_sub : (σ.perturbedForm (φ s₀)).perturbedForm (φ s - φ s₀) =
        σ.perturbedForm (φ s) := by
      rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def,
        SmoothTwoForm.perturbedForm_def, map_sub]; abel
    rw [hpert_sub, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let W : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
        (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
          ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val)))
    have hcont_f : Continuous (fun x : M ↦ (φ s x - φ s₀ x) * topFormRatio hσ hn W x) :=
      ((φ s).contMDiff.continuous.sub (φ s₀).contMDiff.continuous).mul
        (continuous_topFormRatio hσ hn W)
    have hfun_eq : (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
        (SmoothForm.funSMulₗ (φ s - φ s₀)
          (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
            ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))).1 =
        fun x ↦ ((φ s x - φ s₀ x) * topFormRatio hσ hn W x) • (σ.volumeForm n).1 x := by
      funext x; ext u
      have hcast : (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
          (SmoothForm.funSMulₗ (φ s - φ s₀)
            (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
              ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))).1 x u =
          (φ s x - φ s₀ x) * W.1 x u := by
        rw [SmoothForm.cast_apply, SmoothForm.coe_funSMulₗ,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        dsimp only [W]; rw [SmoothForm.cast_apply]; rfl
      rw [hcast, topFormRatio_smul_volumeForm hσ hn W x]
      simp [mul_assoc]
    change integralTopForm o _ / (s - s₀) = _
    rw [hfun_eq, integralTopForm_smul_volumeForm_eq_integral_withMetric hσ hn hcont_f,
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [slope_def_field, div_mul_eq_mul_div]
  have hj_lim (j : Fin (n + 1)) : Tendsto (fun s ↦
      ∫ x : KahlerSpace hσ,
        slope (fun t ↦ φ t x.ofWithMetric) s₀ s *
          topFormRatio hσ hn
            (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
              (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
                ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))
            x.ofWithMetric ∂μ)
      (𝓝[≠] s₀)
      (𝓝 (∫ x : KahlerSpace hσ, φ' x.ofWithMetric *
        ((n.factorial : ℝ) *
          volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) ∂μ)) := by
    let K : ℝ := ((2 * n).factorial : ℝ) * M₁ ^ n
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |C₁| * K) ?_ ?_
      (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      have h1 : Continuous (fun x ↦ slope (fun t ↦ φ t x) s₀ s) := by
        simp_rw [slope_def_field]
        exact ((φ s).contMDiff.continuous.sub (φ s₀).contMDiff.continuous).div_const _
      have h2 := continuous_topFormRatio hσ hn
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
          (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
            ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))
      exact ((h1.mul h2).comp WithMetric.continuous_ofWithMetric).aestronglyMeasurable
    · have hnhds : Metric.ball s₀ δ \ {s₀} ∈ 𝓝[≠] s₀ :=
        Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ)) self_mem_nhdsWithin
      filter_upwards [hnhds] with s hs
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hs1 : s ∈ Metric.ball s₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hs.1
      have hs_m : s ∈ Metric.ball s₀ (min δ₂ 1) := Metric.ball_subset_ball (min_le_right _ _) hs.1
      rw [Real.norm_eq_abs, abs_mul, slope_def_field, abs_div]
      have hsp : |φ s x.ofWithMetric - φ s₀ x.ofWithMetric| / |s - s₀| ≤ |C₁| := by
        rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs.2))]
        exact (hC₁ s hs1 _).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (abs_nonneg _))
      have hrat : |topFormRatio hσ hn
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
            (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
              ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))
          x.ofWithMetric| ≤ K := by
        rw [← SmoothTwoForm.wedgeProd_prefix_eq_cast_wedgePow]
        refine abs_topFormRatio_wedgeProd_le hσ hn _ x hM₁_nn fun i u v ↦ ?_
        split_ifs
        · exact hbound_s s hs_m x u v
        · exact hbound_0 x u v
      exact mul_le_mul hsp hrat (abs_nonneg _) (abs_nonneg _)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have h1 : Tendsto (slope (fun t ↦ φ t x.ofWithMetric) s₀)
          (𝓝[≠] s₀) (𝓝 (φ' x.ofWithMetric)) :=
        hasDerivAt_iff_tendsto_slope.mp (hφ_deriv x.ofWithMetric)
      have h2 : Tendsto (fun s ↦ topFormRatio hσ hn
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
            (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
              ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))
          x.ofWithMetric)
          (𝓝[≠] s₀)
          (𝓝 ((n.factorial : ℝ) *
            volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric)) := by
        let A₀ : E [⋀^Fin 2]→L[ℝ] ℝ := formAt (σ.perturbedForm (φ s₀)) x.ofWithMetric
        have hform_cont : Tendsto (fun s ↦ formAt (σ.perturbedForm (φ s)) x.ofWithMetric)
            (𝓝[≠] s₀) (𝓝 A₀) :=
          (hform_deriv x.ofWithMetric).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := {s₀}ᶜ))
        let Q : (E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ := fun A ↦
          altWedgeProd (E := E) (fun i : Fin n ↦ if i.val < j.val then A else A₀) b /
            (σ.volumeForm n).1 x.ofWithMetric b
        have hQ_cont : Continuous Q := by
          have halt : ∀ k : ℕ, Continuous (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦
              altWedgeProd (E := E) (fun i : Fin k ↦ if i.val < j.val then A else A₀)) := by
            intro k
            induction k with
            | zero => exact continuous_const
            | succ k ih =>
              have hstep : (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦
                  altWedgeProd (E := E) (fun i : Fin (k + 1) ↦
                    if i.val < j.val then A else A₀)) =
                  fun A ↦ ContinuousAlternatingMap.wedge
                    (altWedgeProd (E := E) (fun i : Fin k ↦
                      if i.val < j.val then A else A₀))
                    (if k < j.val then A else A₀) := by
                funext A
                simp only [altWedgeProd_succ, Fin.init_def, Fin.val_castSucc, Fin.val_last]
              rw [hstep]
              have hlast : Continuous (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦
                  if k < j.val then A else A₀) := by
                split_ifs
                · exact continuous_id
                · exact continuous_const
              exact (isBoundedBilinearMap_wedge (E := E) (2 * k) 2).continuous.comp
                (ih.prodMk hlast)
          exact ((altEvalCLM (E := E) b).continuous.comp (halt n)).div_const _
        have hQ_eq (s : ℝ) : Q (formAt (σ.perturbedForm (φ s)) x.ofWithMetric) =
            topFormRatio hσ hn
              (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (hj_eq j)
                (SmoothForm.wedge ((σ.perturbedForm (φ s)).wedgePow j.val)
                  ((σ.perturbedForm (φ s₀)).wedgePow (n - j.val))))
              x.ofWithMetric := by
          rw [topFormRatio_def]
          dsimp only [Q]
          congr 1
          rw [← SmoothTwoForm.wedgeProd_prefix_eq_cast_wedgePow]
          have harg : (fun i : Fin n ↦
              if i.val < j.val then formAt (σ.perturbedForm (φ s)) x.ofWithMetric else A₀) =
              fun i : Fin n ↦ formAt
                (if i.val < j.val then σ.perturbedForm (φ s) else σ.perturbedForm (φ s₀))
                x.ofWithMetric := by
            funext i
            by_cases h : i.val < j.val
            · simp only [h, ↓reduceIte]
            · simp only [h, ↓reduceIte]; rfl
          rw [harg]
          exact congrArg (fun Ω : E [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ Ω b)
            (formAt_wedgeProd (fun i : Fin n ↦
              if i.val < j.val then σ.perturbedForm (φ s) else σ.perturbedForm (φ s₀))
              x.ofWithMetric).symm
        have hQ0 : Q A₀ = (n.factorial : ℝ) *
            volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric := by
          rw [← topFormRatio_wedgePow hσ hn (τ := σ.perturbedForm (φ s₀)), topFormRatio_def]
          dsimp only [Q]
          congr 1
          have hite : (fun i : Fin n ↦ if i.val < j.val then A₀ else A₀) = fun _ ↦ A₀ := by
            funext i; split_ifs <;> rfl
          rw [hite]
          exact congrArg (fun Ω : E [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ Ω b)
            (formAt_wedgePow (σ.perturbedForm (φ s₀)) n x.ofWithMetric).symm
        rw [← hQ0]
        simpa only [Function.comp_def, hQ_eq] using (hQ_cont.tendsto A₀).comp hform_cont
      exact h1.mul h2
  have hsum_lim := (tendsto_sum_finset Finset.univ fun j _ ↦ hj_lim j).const_mul
    ((n + 1).factorial : ℝ)⁻¹
  have hval_lim : ((n + 1).factorial : ℝ)⁻¹ * ∑ _j : Fin (n + 1),
      ∫ x : KahlerSpace hσ, φ' x.ofWithMetric *
        ((n.factorial : ℝ) *
          volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) ∂μ =
      ∫ x : KahlerSpace hσ, φ' x.ofWithMetric *
        volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric ∂μ := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ∀ x : KahlerSpace hσ, φ' x.ofWithMetric *
        ((n.factorial : ℝ) * volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) =
        (n.factorial : ℝ) * (φ' x.ofWithMetric *
          volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) from
        fun _ ↦ by ring,
      integral_const_mul, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hval_lim] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hslope_eq s hs).symm

private theorem hasDerivAt_integral_mul_volumeRatioFun_path [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {s₀ : ℝ} (hφ₀ : φ s₀ ∈ σ.kahlerPotentials)
    (hφ_deriv : ∀ x, HasDerivAt (fun s ↦ φ s x) (φ' x) s₀)
    (hform_deriv : ∀ x, HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ (σ.perturbedForm (φ s)).1 x) ((realIDelDelBar E φ').1 x) s₀)
    (hφ_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball s₀ δ, ∀ x,
      |φ s x - φ s₀ x| ≤ C * |s - s₀|)
    (hform_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball s₀ δ,
      ∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
        |((σ.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ.perturbedForm (φ s₀)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤
          C * |s - s₀| * ‖u‖ * ‖v‖) :
    let hτ₀ := (hσ.isKahler_perturbedForm_iff (φ s₀)).mpr hφ₀
    HasDerivAt
      (fun s ↦ (n.factorial : ℝ)⁻¹ *
        integralTopForm (complexOrientationFin E M hn)
          (SmoothForm.funSMulₗ (0 - φ s) ((σ.perturbedForm (φ s)).wedgePow n)).1)
      (-∫ x : KahlerSpace hσ, (φ' x.ofWithMetric *
          volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric +
        φ s₀ x.ofWithMetric *
          ((2⁻¹ : ℝ) * kahlerLaplacian hτ₀ φ' x.ofWithMetric *
            volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric)) ∂kahlerVolume hσ)
      s₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let hτ₀ := (hσ.isKahler_perturbedForm_iff (φ s₀)).mpr hφ₀
  set o := complexOrientationFin E M hn
  set μ := kahlerVolume hσ
  have : IsFiniteMeasure μ :=
    show IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) (KahlerSpace hσ)) from inferInstance
  obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := hφ_lip
  obtain ⟨δ₂, hδ₂, C₂, hC₂⟩ := hform_lip
  obtain ⟨M₁, hM₁_nn, hbound_s, hbound_0⟩ := exists_perturbedForm_uniform_bound hσ hC₂
  let δ := min δ₁ (min δ₂ 1)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ one_pos)
  have hrewrite (s : ℝ) : (n.factorial : ℝ)⁻¹ *
      integralTopForm o (SmoothForm.funSMulₗ (0 - φ s) ((σ.perturbedForm (φ s)).wedgePow n)).1 =
      -∫ x : KahlerSpace hσ, φ s x.ofWithMetric *
        volumeRatioFun σ (σ.perturbedForm (φ s)) hn x.ofWithMetric ∂μ := by
    have hfun : (SmoothForm.funSMulₗ (0 - φ s) ((σ.perturbedForm (φ s)).wedgePow n)).1 =
        fun x ↦ (-(n.factorial : ℝ) * (φ s x *
          volumeRatioFun σ (σ.perturbedForm (φ s)) hn x)) • (σ.volumeForm n).1 x := by
      funext x; ext u
      rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        topFormRatio_smul_volumeForm hσ hn ((σ.perturbedForm (φ s)).wedgePow n) x,
        topFormRatio_wedgePow hσ hn]
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.zero_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
    have hcont_g : Continuous (fun x ↦ -(n.factorial : ℝ) *
        (φ s x * volumeRatioFun σ (σ.perturbedForm (φ s)) hn x)) :=
      continuous_const.mul ((φ s).contMDiff.continuous.mul
        (contMDiff_volumeRatioFun_of_smooth hσ hn).continuous)
    rw [hfun, integralTopForm_smul_volumeForm_eq_integral_withMetric hσ hn hcont_g,
      integral_const_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
    rfl
  simp_rw [hrewrite]
  refine HasDerivAt.neg ?_
  rw [hasDerivAt_iff_tendsto_slope]
  let L_vr : ℝ := (n.factorial : ℝ)⁻¹ * ((n : ℝ) * ((2 * n).factorial : ℝ) * M₁ ^ (n - 1) * |C₂|)
  have hL_vr_nn : 0 ≤ L_vr := by positivity
  have hvr_lip (s : ℝ) (hs : s ∈ Metric.ball s₀ δ) (x : KahlerSpace hσ) :
      |volumeRatioFun σ (σ.perturbedForm (φ s)) hn x.ofWithMetric -
        volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric| ≤ L_vr * |s - s₀| := by
    have hs2 : s ∈ Metric.ball s₀ δ₂ :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hs
    have hs_m : s ∈ Metric.ball s₀ (min δ₂ 1) := Metric.ball_subset_ball (min_le_right _ _) hs
    have h := abs_sub_volumeRatioFun_le_of_kahlerNorm hσ hn x hM₁_nn
      (mul_nonneg (abs_nonneg C₂) (abs_nonneg (s - s₀)))
      (hbound_s s hs_m x) (hbound_0 x) fun u v ↦ (hC₂ s hs2 x u v).trans (by
        have h1 : C₂ * |s - s₀| ≤ |C₂| * |s - s₀| :=
          mul_le_mul_of_nonneg_right (le_abs_self C₂) (abs_nonneg _)
        have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith)
    refine h.trans_eq ?_
    dsimp only [L_vr]; ring
  have hvr_deriv (x : KahlerSpace hσ) : HasDerivAt
      (fun s ↦ volumeRatioFun σ (σ.perturbedForm (φ s)) hn x.ofWithMetric)
      ((2⁻¹ : ℝ) * kahlerLaplacian hτ₀ φ' x.ofWithMetric *
        volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) s₀ := by
    have hlog := hasDerivAt_log_volumeRatioFun_path hσ hn hφ₀ x.ofWithMetric
      (hform_deriv x.ofWithMetric)
    have hexp := hlog.exp
    have hpos₀ : 0 < volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric :=
      volumeRatioFun_pos hσ hτ₀ hn x.ofWithMetric
    rw [Real.exp_log hpos₀] at hexp
    have hcont_vr : ContinuousAt
        (fun s ↦ volumeRatioFun σ (σ.perturbedForm (φ s)) hn x.ofWithMetric) s₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min δ (ε / (L_vr + 1)), lt_min hδ (div_pos hε (by positivity)), fun s hs ↦ ?_⟩
      rw [Real.dist_eq] at hs ⊢
      have hsδ : s ∈ Metric.ball s₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _)
      have hsε : |s - s₀| < ε / (L_vr + 1) := lt_of_lt_of_le hs (min_le_right _ _)
      have h1 := hvr_lip s hsδ x
      have h2 : L_vr * |s - s₀| ≤ L_vr * (ε / (L_vr + 1)) :=
        mul_le_mul_of_nonneg_left hsε.le hL_vr_nn
      have h3 : L_vr * (ε / (L_vr + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    refine (hexp.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq ?_
    filter_upwards [hcont_vr.eventually (lt_mem_nhds hpos₀)] with s hs
    exact (Real.exp_log hs).symm
  have hbd_base : ∃ A_φ A_vr : ℝ, 0 ≤ A_φ ∧ 0 ≤ A_vr ∧
      (∀ x, |φ s₀ x| ≤ A_φ) ∧
      (∀ x, |volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x| ≤ A_vr) := by
    by_cases hM : Nonempty M
    · obtain ⟨x₁, _, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (φ s₀).contMDiff.continuous.abs.continuousOn
      obtain ⟨x₂, _, hx₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (contMDiff_volumeRatioFun hσ hτ₀ hn).continuous.abs.continuousOn
      exact ⟨|φ s₀ x₁|, |volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x₂|, abs_nonneg _,
        abs_nonneg _, fun x ↦ hx₁ (Set.mem_univ x), fun x ↦ hx₂ (Set.mem_univ x)⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun x ↦ (hM ⟨x⟩).elim, fun x ↦ (hM ⟨x⟩).elim⟩
  obtain ⟨A_φ, A_vr, hA_φ, _hA_vr, hbd_φ, hbd_vr⟩ := hbd_base
  have hcont_t (t : ℝ) : Continuous (fun x : KahlerSpace hσ ↦ φ t x.ofWithMetric *
      volumeRatioFun σ (σ.perturbedForm (φ t)) hn x.ofWithMetric) :=
    ((φ t).contMDiff.continuous.mul
      (contMDiff_volumeRatioFun_of_smooth hσ hn).continuous).comp
        WithMetric.continuous_ofWithMetric
  have hslope_int (s : ℝ) :
      slope (fun t ↦ ∫ x : KahlerSpace hσ, φ t x.ofWithMetric *
          volumeRatioFun σ (σ.perturbedForm (φ t)) hn x.ofWithMetric ∂μ) s₀ s =
        ∫ x : KahlerSpace hσ, slope (fun t ↦ φ t x.ofWithMetric *
          volumeRatioFun σ (σ.perturbedForm (φ t)) hn x.ofWithMetric) s₀ s ∂μ := by
    rw [slope_def_field, ← integral_sub
      ((hcont_t s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hcont_t s₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [slope_def_field]
  have htend : Tendsto (fun s ↦ ∫ x : KahlerSpace hσ,
      slope (fun t ↦ φ t x.ofWithMetric *
        volumeRatioFun σ (σ.perturbedForm (φ t)) hn x.ofWithMetric) s₀ s ∂μ)
      (𝓝[≠] s₀)
      (𝓝 (∫ x : KahlerSpace hσ, (φ' x.ofWithMetric *
          volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric +
        φ s₀ x.ofWithMetric *
          ((2⁻¹ : ℝ) * kahlerLaplacian hτ₀ φ' x.ofWithMetric *
            volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ |C₁| * (A_vr + L_vr) + A_φ * L_vr) ?_ ?_ (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      have hcont : Continuous (fun x : KahlerSpace hσ ↦
          slope (fun t ↦ φ t x.ofWithMetric *
            volumeRatioFun σ (σ.perturbedForm (φ t)) hn x.ofWithMetric) s₀ s) := by
        simp_rw [slope_def_field]
        exact ((hcont_t s).sub (hcont_t s₀)).div_const _
      exact hcont.aestronglyMeasurable
    · have hnhds : Metric.ball s₀ δ \ {s₀} ∈ 𝓝[≠] s₀ :=
        Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ)) self_mem_nhdsWithin
      filter_upwards [hnhds] with s hs
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hs1 : s ∈ Metric.ball s₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hs.1
      have hs_lt1 : |s - s₀| < 1 := by
        have h := Metric.mem_ball.mp hs.1
        rw [Real.dist_eq] at h
        exact lt_of_lt_of_le h (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [Real.norm_eq_abs, slope_def_field, abs_div,
        div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs.2))]
      set a₁ := φ s x.ofWithMetric
      set a₀ := φ s₀ x.ofWithMetric
      set b₁ := volumeRatioFun σ (σ.perturbedForm (φ s)) hn x.ofWithMetric
      set b₀ := volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric
      have hsplit : a₁ * b₁ - a₀ * b₀ = (a₁ - a₀) * b₁ + a₀ * (b₁ - b₀) := by ring
      have hb₁ : |b₁| ≤ A_vr + L_vr := by
        have h1 : |b₁| ≤ |b₁ - b₀| + |b₀| := by
          have : b₁ = (b₁ - b₀) + b₀ := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        have h2 : |b₁ - b₀| ≤ L_vr * |s - s₀| := hvr_lip s hs.1 x
        have h3 : L_vr * |s - s₀| ≤ L_vr * 1 := mul_le_mul_of_nonneg_left hs_lt1.le hL_vr_nn
        linarith [hbd_vr x.ofWithMetric]
      have ha : |a₁ - a₀| ≤ |C₁| * |s - s₀| :=
        (hC₁ s hs1 x.ofWithMetric).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₁) (abs_nonneg _))
      calc |a₁ * b₁ - a₀ * b₀|
          ≤ |(a₁ - a₀) * b₁| + |a₀ * (b₁ - b₀)| := by rw [hsplit]; exact abs_add_le _ _
        _ = |a₁ - a₀| * |b₁| + |a₀| * |b₁ - b₀| := by rw [abs_mul, abs_mul]
        _ ≤ (|C₁| * |s - s₀|) * (A_vr + L_vr) + A_φ * (L_vr * |s - s₀|) :=
            add_le_add (mul_le_mul ha hb₁ (abs_nonneg _) (by positivity))
              (mul_le_mul (hbd_φ x.ofWithMetric) (hvr_lip s hs.1 x) (abs_nonneg _) hA_φ)
        _ = (|C₁| * (A_vr + L_vr) + A_φ * L_vr) * |s - s₀| := by ring
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact hasDerivAt_iff_tendsto_slope.mp
        ((hφ_deriv x.ofWithMetric).mul (hvr_deriv x))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  exact (hslope_int s).symm

/-- **First variation of `archimedeanAubinJ` along a differentiable path of Kähler potentials**:
`d/ds|_{s=s₀} J_σ(0, φ s) = -(1/2) ∫ φ s₀ (Δ_{σ_{φ s₀}} φ') dV_{σ_{φ s₀}}`.
The uniform Lipschitz hypothesis on the 2-form variation is stated chart-independently using the
Riemannian metric of `KahlerSpace hσ`. -/
theorem hasDerivAt_archimedeanAubinJ_path [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {s₀ : ℝ} (hφ₀ : φ s₀ ∈ σ.kahlerPotentials)
    (hφ_deriv : ∀ x, HasDerivAt (fun s ↦ φ s x) (φ' x) s₀)
    (hform_deriv : ∀ x, HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ (σ.perturbedForm (φ s)).1 x) ((realIDelDelBar E φ').1 x) s₀)
    (hφ_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball s₀ δ, ∀ x,
      |φ s x - φ s₀ x| ≤ C * |s - s₀|)
    (hform_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball s₀ δ,
      ∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
        |((σ.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ.perturbedForm (φ s₀)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤
          C * |s - s₀| * ‖u‖ * ‖v‖) :
    let hτ₀ := (hσ.isKahler_perturbedForm_iff (φ s₀)).mpr hφ₀
    HasDerivAt (fun s ↦ σ.archimedeanAubinJ hn 0 (φ s))
      (-(2⁻¹ : ℝ) * ∫ x : KahlerSpace hτ₀,
        φ s₀ x.ofWithMetric * kahlerLaplacian hτ₀ φ' x.ofWithMetric ∂kahlerVolume hτ₀) s₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let hτ₀ := (hσ.isKahler_perturbedForm_iff (φ s₀)).mpr hφ₀
  set o := complexOrientationFin E M hn
  set μ := kahlerVolume hσ
  have hE_deriv := hasDerivAt_archimedeanMongeAmpereEnergy_path hσ hn hφ_deriv hform_deriv
    hφ_lip hform_lip
  have hI_deriv := hasDerivAt_integral_mul_volumeRatioFun_path hσ hn hφ₀ hφ_deriv hform_deriv
    hφ_lip hform_lip
  have hsum := hE_deriv.add hI_deriv
  have hJ_eq : (fun s ↦ σ.archimedeanAubinJ hn 0 (φ s)) =
      fun s ↦ σ.archimedeanMongeAmpereEnergy hn (φ s) +
        (n.factorial : ℝ)⁻¹ *
          integralTopForm o
            (SmoothForm.funSMulₗ (0 - φ s) ((σ.perturbedForm (φ s)).wedgePow n)).1 := by
    funext s
    rw [SmoothTwoForm.archimedeanAubinJ_def, SmoothTwoForm.archimedeanMongeAmpereEnergy_zero]
    ring
  rw [hJ_eq]
  refine hsum.congr_deriv ?_
  have hcont_1 : Continuous (fun x : KahlerSpace hσ ↦ φ' x.ofWithMetric *
      volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) :=
    (φ'.contMDiff.continuous.mul (contMDiff_volumeRatioFun hσ hτ₀ hn).continuous).comp
      WithMetric.continuous_ofWithMetric
  have hlap_cont : Continuous (kahlerLaplacian hτ₀ φ') := by
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun y : KahlerSpace hτ₀ ↦ TangentSpace 𝓘(ℝ, E) y) := inferInstance
    have hlap := Manifold.contMDiff_laplaceBeltrami (I := 𝓘(ℝ, E)) (M := KahlerSpace hτ₀)
      (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (φ'.contMDiff.comp WithMetric.contMDiff_ofWithMetric)
    exact hlap.continuous.comp
      (WithMetric.continuous_toWithMetric (g := hτ₀.toContMDiffRiemannianMetric))
  have hcont_2 : Continuous (fun x : KahlerSpace hσ ↦ φ s₀ x.ofWithMetric *
      ((2⁻¹ : ℝ) * kahlerLaplacian hτ₀ φ' x.ofWithMetric *
        volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric)) :=
    ((φ s₀).contMDiff.continuous.mul
      ((continuous_const.mul hlap_cont).mul (contMDiff_volumeRatioFun hσ hτ₀ hn).continuous)).comp
        WithMetric.continuous_ofWithMetric
  rw [integral_add
    (hcont_1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont_2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hchg : ∫ x : KahlerSpace hσ, φ s₀ x.ofWithMetric *
        ((2⁻¹ : ℝ) * kahlerLaplacian hτ₀ φ' x.ofWithMetric *
          volumeRatioFun σ (σ.perturbedForm (φ s₀)) hn x.ofWithMetric) ∂μ =
      (2⁻¹ : ℝ) * ∫ x : KahlerSpace hτ₀,
        φ s₀ x.ofWithMetric * kahlerLaplacian hτ₀ φ' x.ofWithMetric ∂kahlerVolume hτ₀ := by
    have hcont_f : Continuous (fun x : M ↦ φ s₀ x * kahlerLaplacian hτ₀ φ' x) :=
      (φ s₀).contMDiff.continuous.mul hlap_cont
    rw [integral_withMetric_eq_integral_volumeRatioFun_mul hσ hτ₀ hn hcont_f, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hchg]; ring

/-- **Criticality at a minimizer of `J` along `Aut₀(M)`**: if `s ↦ J_{σ₁}(0, φ_s)` has a local
minimum at `s = 0` for `v ∈ Λ₁(σ₂)`, then `∫ φ₀ v dV_{σ₂} = 0`. -/
theorem integral_mul_eq_zero_of_isLocalMin_flowPotential [CompactSpace M] [ConnectedSpace M]
    [T2Space M] {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ₀ : σ₂ = σ₁.perturbedForm φ₀)
    {v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hv : v ∈ kahlerEigenOneSpace hσ₂)
    (hmin : IsLocalMin (fun s ↦ σ₁.archimedeanAubinJ hn 0 (flowPotential hσ₂ hKE₂ φ₀ v hv s)) 0) :
    ∫ x : KahlerSpace hσ₂, φ₀ x.ofWithMetric * v x.ofWithMetric ∂kahlerVolume hσ₂ = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let Φ := halfGradFlow hσ₂ hKE₂ v hv
  let φ := flowPotential hσ₂ hKE₂ φ₀ v hv
  have hmem₀ : φ 0 ∈ σ₁.kahlerPotentials := by
    dsimp only [φ]
    rw [flowPotential_zero, SmoothTwoForm.mem_kahlerPotentials_iff, ← hφ₀]
    exact hσ₂.tames
  have hφ_deriv (x : M) : HasDerivAt (fun s ↦ φ s x) (v x) 0 := by
    have hcont : Continuous (fun t ↦ v (Φ t x)) :=
      v.contMDiff.continuous.comp
        ((contMDiff_halfGradFlow_uncurry hσ₂ hKE₂ v hv).comp
          (contMDiff_id.prodMk contMDiff_const)).continuous
    have h := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (φ₀ x)
    have h0 : v (Φ 0 x) = v x := by simp only [Φ, halfGradFlow_zero, Diffeomorph.one_apply]
    exact h.congr_deriv h0
  have hderiv_all (x : M) (r : ℝ) :=
    hasDerivAt_perturbedForm_flowPotential hσ₂ hKE₂ hφ₀ v hv x r
  have hform_deriv (x : M) : HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ (σ₁.perturbedForm (φ s)).1 x) ((realIDelDelBar E v).1 x) 0 := by
    have h := hderiv_all x 0
    have hcomp0 : compBiholomorph v (Φ 0) = v := by
      ext y; simp only [compBiholomorph_apply, Φ, halfGradFlow_zero, Diffeomorph.one_apply]
    rwa [hcomp0] at h
  have hφ_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ x,
      |φ s x - φ 0 x| ≤ C * |s - 0| := by
    by_cases hM : Nonempty M
    · obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        v.contMDiff.continuous.abs.continuousOn
      refine ⟨1, one_pos, |v x_max|, fun s _ x ↦ ?_⟩
      dsimp only [φ]
      rw [flowPotential_apply, flowPotential_zero, add_sub_cancel_left, sub_zero]
      have hbd : ∀ r ∈ Set.uIoc 0 s, ‖v (Φ r x)‖ ≤ |v x_max| := fun r _ ↦ by
        rw [Real.norm_eq_abs]; exact hx_max (Set.mem_univ _)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      simpa only [Real.norm_eq_abs, sub_zero] using hint
    · exact ⟨1, one_pos, 0, fun _ _ x ↦ (hM ⟨x⟩).elim⟩
  have hform_lip : ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      ∀ (x : KahlerSpace hσ₁) (u w : TangentSpace 𝓘(ℝ, E) x),
        |((σ₁.perturbedForm (φ s)).1 x.ofWithMetric -
            (σ₁.perturbedForm (φ 0)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x w]| ≤
          C * |s - 0| * ‖u‖ * ‖w‖ := by
    let Fflow : ℝ × KahlerSpace hσ₁ → M := fun p ↦ Φ p.1 p.2.ofWithMetric
    have hFflow : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Fflow :=
      (contMDiff_halfGradFlow_uncurry hσ₂ hKE₂ v hv).comp
        (contMDiff_fst.prodMk (WithMetric.contMDiff_ofWithMetric.comp contMDiff_snd))
    let _ : T2Space (KahlerSpace hσ₁) :=
      (WithMetric.homeomorph hσ₁.toContMDiffRiemannianMetric).isEmbedding.t2Space
    have hloc (p₀ : ℝ × KahlerSpace hσ₁) :
        ∃ U : Set (ℝ × KahlerSpace hσ₁), IsOpen U ∧ p₀ ∈ U ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ u w : TangentSpace 𝓘(ℝ, E) p.2,
            |(realIDelDelBar E (compBiholomorph v (Φ p.1))).1 p.2.ofWithMetric
              ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric p.2 u,
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric p.2 w]| ≤ C * ‖u‖ * ‖w‖ := by
      obtain ⟨r, hr, hnorm⟩ :=
        TauCeti.Manifold.exists_isNormalDomain_ball (I := 𝓘(ℝ, E)) (M := KahlerSpace hσ₁) p₀.2
      let W : Set (KahlerSpace hσ₁) :=
        TauCeti.Manifold.riemannianExp 𝓘(ℝ, E) (KahlerSpace hσ₁) p₀.2 '' Metric.ball 0 r
      let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) p₀.2) :=
        stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) p₀.2)
      let Fr : Fin (Module.finrank ℝ E) → (q : KahlerSpace hσ₁) → TangentSpace 𝓘(ℝ, E) q :=
        fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) (KahlerSpace hσ₁) p₀.2
          (Metric.ball 0 r) b₀ i
      let sec (i : Fin (Module.finrank ℝ E)) (p : ℝ × KahlerSpace hσ₁) :
          TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × KahlerSpace hσ₁) :=
        (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, E) (KahlerSpace hσ₁)).symm
          (⟨p.1, (0 : ℝ)⟩, ⟨p.2, Fr i p.2⟩)
      let V : Fin (Module.finrank ℝ E) → ℝ × KahlerSpace hσ₁ → TangentBundle 𝓘(ℝ, E) M :=
        fun i p ↦ tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Fflow (sec i p)
      have hV_eq (i : Fin (Module.finrank ℝ E)) (p : ℝ × KahlerSpace hσ₁) :
          (V i p).2 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ p.1) p.2.ofWithMetric
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric p.2 (Fr i p.2)) := by
        let ι : KahlerSpace hσ₁ → ℝ × KahlerSpace hσ₁ := fun q ↦ (p.1, q)
        have hι_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ι p.2 :=
          mdifferentiableAt_const.prodMk mdifferentiableAt_id
        have hF_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Fflow p :=
          hFflow.mdifferentiable (by simp) p
        have hcomp1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
          (x := p.2) hF_md hι_md
        have hof_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
            (WithMetric.ofWithMetric : KahlerSpace hσ₁ → M) :=
          WithMetric.contMDiff_ofWithMetric
        have hof_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
            (WithMetric.ofWithMetric : KahlerSpace hσ₁ → M) p.2 :=
          hof_cd.mdifferentiable (by simp) p.2
        have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := p.2)
          (((Φ p.1).isLocalDiffeomorph.restrictScalars ℝ).contMDiff.mdifferentiable (by simp) _)
          hof_md
        have hfun : Fflow ∘ ι = (Φ p.1) ∘ WithMetric.ofWithMetric := rfl
        have hmf_ι : mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ι p.2 (Fr i p.2) = (sec i p).2 := by
          have h := mfderiv_prodMk (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, E))
            (x := p.2) (f := fun _ ↦ p.1) (g := id)
            mdifferentiableAt_const mdifferentiableAt_id
          rw [mfderiv_const, mfderiv_id] at h
          exact congrArg (fun T ↦ T (Fr i p.2)) h
        rw [hfun] at hcomp1
        have h1 := congrArg (fun T ↦ T (Fr i p.2)) (hcomp1.symm.trans hcomp2)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hmf_ι] at h1
        exact h1
      have hV_cont (i : Fin (Module.finrank ℝ E)) : ContinuousAt (V i) p₀ := by
        have hFi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (Fr i)) p₀.2 :=
          (hnorm.contMDiffOn_normalOrthonormalFrame b₀ i).contMDiffAt
            (hnorm.isOpen_image.mem_nhds hnorm.self_mem_image)
        have hclock : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
            (fun s : ℝ ↦ (⟨s, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
          contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
        have hsec : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
            (sec i) p₀ :=
          (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ)
            (I' := 𝓘(ℝ, E)) (M' := KahlerSpace hσ₁)).contMDiffAt.comp p₀
            ((hclock.contMDiffAt.comp p₀ contMDiffAt_fst).prodMk
              (hFi.comp p₀ contMDiffAt_snd))
        have htm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent 𝓘(ℝ, E).tangent ∞
            (tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Fflow) :=
          hFflow.contMDiff_tangentMap (m := ∞) (by simp)
        exact (htm.contMDiffAt.comp p₀ hsec).continuousAt
      let g : ℝ × KahlerSpace hσ₁ → ℝ := fun p ↦
        ∑ i, ∑ j, |(realIDelDelBar E v).eval₂ (V i p).proj (V i p).2 (V j p).2|
      have hg_cont : ContinuousAt g p₀ :=
        continuousAt_sum_finset Finset.univ fun i _ ↦
          continuousAt_sum_finset Finset.univ fun j _ ↦
            (continuousAt_eval₂_tangentBundle (realIDelDelBar E v) (hV_cont i) (hV_cont j)
              (fun _ ↦ rfl)).abs
      have hW_nhds : (Set.univ ×ˢ W : Set (ℝ × KahlerSpace hσ₁)) ∈ 𝓝 p₀ :=
        (isOpen_univ.prod hnorm.isOpen_image).mem_nhds ⟨trivial, hnorm.self_mem_image⟩
      have hlt_nhds : {p | g p < g p₀ + 1} ∈ 𝓝 p₀ :=
        hg_cont.eventually (Iio_mem_nhds (lt_add_one (g p₀)))
      obtain ⟨U, hU_sub, hU_open, hp₀_U⟩ := mem_nhds_iff.mp (Filter.inter_mem hW_nhds hlt_nhds)
      refine ⟨U, hU_open, hp₀_U, g p₀ + 1, ?_, fun p hp u w ↦ ?_⟩
      · have h0 : 0 ≤ g p₀ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      · have hpW : p.2 ∈ W := (hU_sub hp).1.2
        have hpg : g p < g p₀ + 1 := (hU_sub hp).2
        have hortho : Orthonormal ℝ (fun i ↦ Fr i p.2) :=
          hnorm.orthonormal_normalOrthonormalFrame b₀ hpW
        have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) p.2) := by
          rw [Fintype.card_fin]
          exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) p.2).symm
        have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (fun i ↦ Fr i p.2)) :=
          (Submodule.eq_top_of_finrank_eq
            ((finrank_span_eq_card hortho.linearIndependent).trans hcard)).ge
        have hortho' : Orthonormal ℝ ⇑(Module.Basis.mk hortho.linearIndependent hspan) := by
          simpa only [Module.Basis.coe_mk] using hortho
        let ob : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) p.2) :=
          (Module.Basis.mk hortho.linearIndependent hspan).toOrthonormalBasis hortho'
        have hu : u = ∑ i, inner ℝ (Fr i p.2) u • Fr i p.2 := by
          have h := ob.sum_repr' u
          simpa only [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk] using h.symm
        have hw : w = ∑ j, inner ℝ (Fr j p.2) w • Fr j p.2 := by
          have h := ob.sum_repr' w
          simpa only [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk] using h.symm
        let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric p.2
        let αp := realIDelDelBar E (compBiholomorph v (Φ p.1))
        have hLu : L u = ∑ i, inner ℝ (Fr i p.2) u • L (Fr i p.2) := by
          conv_lhs => rw [hu]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        have hLw : L w = ∑ j, inner ℝ (Fr j p.2) w • L (Fr j p.2) := by
          conv_lhs => rw [hw]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
        have heval_ij (i j : Fin (Module.finrank ℝ E)) :
            αp.eval₂ p.2.ofWithMetric (L (Fr i p.2)) (L (Fr j p.2)) =
              (realIDelDelBar E v).eval₂ (V i p).proj (V i p).2 (V j p).2 := by
          dsimp only [αp]
          rw [← mpullback_realIDelDelBar (Φ p.1) v, SmoothForm.eval₂_mpullback]
          rw [hV_eq i p, hV_eq j p]; rfl
        have hexp : αp.1 p.2.ofWithMetric ![L u, L w] =
            ∑ i, ∑ j, inner ℝ (Fr i p.2) u * inner ℝ (Fr j p.2) w *
              (realIDelDelBar E v).eval₂ (V i p).proj (V i p).2 (V j p).2 := by
          rw [← SmoothBundleForm.eval₂_apply]
          rw [hLu, hLw]
          have haddL : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
              (f : _ → TangentSpace 𝓘(ℝ, E) p.2.ofWithMetric)
              (z : TangentSpace 𝓘(ℝ, E) p.2.ofWithMetric),
              αp.eval₂ p.2.ofWithMetric (∑ i ∈ s, f i) z =
                ∑ i ∈ s, αp.eval₂ p.2.ofWithMetric (f i) z := by
            intro s f z
            classical
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty, Finset.sum_empty]
              exact SmoothBundleForm.eval₂_zero_left αp p.2.ofWithMetric z
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, SmoothBundleForm.eval₂_add_left, ih]
          have haddR : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
              (z : TangentSpace 𝓘(ℝ, E) p.2.ofWithMetric)
              (f : _ → TangentSpace 𝓘(ℝ, E) p.2.ofWithMetric),
              αp.eval₂ p.2.ofWithMetric z (∑ j ∈ s, f j) =
                ∑ j ∈ s, αp.eval₂ p.2.ofWithMetric z (f j) := by
            intro s z f
            classical
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty, Finset.sum_empty]
              exact SmoothBundleForm.eval₂_zero_right αp p.2.ofWithMetric z
            | insert j s hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, SmoothBundleForm.eval₂_add_right, ih]
          rw [haddL]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [haddR]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right, smul_eq_mul,
            smul_eq_mul, heval_ij i j]
          ring
        rw [hexp]
        calc |∑ i, ∑ j, inner ℝ (Fr i p.2) u * inner ℝ (Fr j p.2) w *
                (realIDelDelBar E v).eval₂ (V i p).proj (V i p).2 (V j p).2|
            ≤ ∑ i, ∑ j, |inner ℝ (Fr i p.2) u| * |inner ℝ (Fr j p.2) w| *
                |(realIDelDelBar E v).eval₂ (V i p).proj (V i p).2 (V j p).2| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [abs_mul, abs_mul]
          _ ≤ ∑ i, ∑ j, ‖u‖ * ‖w‖ *
                |(realIDelDelBar E v).eval₂ (V i p).proj (V i p).2 (V j p).2| := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hiu : |inner ℝ (Fr i p.2) u| ≤ ‖u‖ := by
                have h := abs_real_inner_le_norm (Fr i p.2) u
                rwa [hortho.1 i, one_mul] at h
              have hjw : |inner ℝ (Fr j p.2) w| ≤ ‖w‖ := by
                have h := abs_real_inner_le_norm (Fr j p.2) w
                rwa [hortho.1 j, one_mul] at h
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hiu hjw (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
          _ = g p * ‖u‖ * ‖w‖ := by dsimp only [g]; simp_rw [← Finset.mul_sum]; ring
          _ ≤ (g p₀ + 1) * ‖u‖ * ‖w‖ := by
              have huw : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
              nlinarith
    choose U hU_open hU_mem C hC_nn hC_bd using hloc
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (KahlerSpace hσ₁))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U hU_open
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hU_mem p⟩)
    let Ctot : ℝ := ∑ p ∈ s, C p
    refine ⟨1, one_pos, Ctot, fun t ht x u w ↦ ?_⟩
    set uM : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u
    set wM : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x w
    let ev := altEvalCLM (E := E) ![uM, wM]
    let f : ℝ → ℝ := fun r ↦ ev ((σ₁.perturbedForm (φ r)).1 x.ofWithMetric)
    have hf_deriv (r : ℝ) : HasDerivAt f
        ((realIDelDelBar E (compBiholomorph v (Φ r))).1 x.ofWithMetric ![uM, wM]) r :=
      ev.hasFDerivAt.comp_hasDerivAt r (hderiv_all x.ofWithMetric r)
    have hf_bd (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
        ‖(realIDelDelBar E (compBiholomorph v (Φ r))).1 x.ofWithMetric ![uM, wM]‖ ≤
          Ctot * ‖u‖ * ‖w‖ := by
      rw [Real.norm_eq_abs]
      have hmem : (r, x) ∈ ⋃ q ∈ s, U q := hs ⟨hr, Set.mem_univ x⟩
      obtain ⟨q, hq_s, hrq⟩ := Set.mem_iUnion₂.mp hmem
      have hCq : C q ≤ Ctot := Finset.single_le_sum (fun z _ ↦ hC_nn z) hq_s
      have huw : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact (hC_bd q (r, x) hrq u w).trans (by nlinarith)
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := Metric.mem_ball.mp ht
      rw [Real.dist_eq, sub_zero, abs_lt] at h
      exact ⟨h.1.le, h.2.le⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (s := Set.Icc (-1 : ℝ) 1) (C := Ctot * ‖u‖ * ‖w‖)
      (fun r _ ↦ (hf_deriv r).hasDerivWithinAt) (fun r hr ↦ hf_bd r hr)
      (convex_Icc (-1 : ℝ) 1) h0_mem ht_mem
    have hnorm_eq : ‖f t - f 0‖ = |((σ₁.perturbedForm (φ t)).1 x.ofWithMetric -
        (σ₁.perturbedForm (φ 0)).1 x.ofWithMetric) ![uM, wM]| := by
      rw [Real.norm_eq_abs]; rfl
    rw [hnorm_eq, Real.norm_eq_abs] at hmvt
    linarith
  have hJ_deriv := hasDerivAt_archimedeanAubinJ_path hσ₁ hn hmem₀ hφ_deriv hform_deriv
    hφ_lip hform_lip
  have hzero : -(2⁻¹ : ℝ) * ∫ x : KahlerSpace ((hσ₁.isKahler_perturbedForm_iff (φ 0)).mpr hmem₀),
      φ 0 x.ofWithMetric *
        kahlerLaplacian ((hσ₁.isKahler_perturbedForm_iff (φ 0)).mpr hmem₀) v
          x.ofWithMetric ∂kahlerVolume _ = 0 := by
    rw [← hJ_deriv.deriv]; exact hmin.deriv_eq_zero
  have hcast_eq : ∀ {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E)
      {ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
      σ₁.perturbedForm (φ 0) = τ → φ 0 = ψ →
      ∫ x : KahlerSpace ((hσ₁.isKahler_perturbedForm_iff (φ 0)).mpr hmem₀),
        φ 0 x.ofWithMetric *
          kahlerLaplacian ((hσ₁.isKahler_perturbedForm_iff (φ 0)).mpr hmem₀) v
            x.ofWithMetric ∂kahlerVolume _ =
        ∫ x : KahlerSpace hτ, ψ x.ofWithMetric *
          kahlerLaplacian hτ v x.ofWithMetric ∂kahlerVolume hτ := by
    rintro τ hτ ψ rfl rfl; rfl
  rw [hcast_eq hσ₂ (by dsimp only [φ]; rw [flowPotential_zero, hφ₀])
    (flowPotential_zero _ _ _ _ _)] at hzero
  have heig_int : ∫ x : KahlerSpace hσ₂, φ₀ x.ofWithMetric *
        kahlerLaplacian hσ₂ v x.ofWithMetric ∂kahlerVolume hσ₂ =
      (-2 : ℝ) * ∫ x : KahlerSpace hσ₂, φ₀ x.ofWithMetric * v x.ofWithMetric
        ∂kahlerVolume hσ₂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h := hv x.ofWithMetric
    have h1 : kahlerLaplacian hσ₂ v x.ofWithMetric = -2 * v x.ofWithMetric := by linarith
    rw [h1]; ring
  rw [heig_int] at hzero
  linarith

/-- **Static monotonicity inequality for Aubin's continuity path**: if `σ₁` is Kähler–Einstein
with `Ric(σ₁) = σ₁`, `t₀ ≤ 1`, `φ₀ ∈ σ₁.kahlerPotentials` solves `(σ_{φ₀})^n = exp(-t₀ φ₀) σ₁^n`,
and `φ'` satisfies the linearized equation `(1/2) Δ_{σ_{φ₀}} φ' + t₀ φ' + φ₀ = 0`, then
`-(1/2) ∫ φ₀ (Δ_{σ_{φ₀}} φ') dV_{σ_{φ₀}} ≥ 0`. -/
theorem nonneg_neg_half_integral_mul_kahlerLaplacian_of_continuity_eq [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) {t₀ : ℝ} (ht₀ : t₀ ≤ 1)
    {φ₀ φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ₀ : φ₀ ∈ σ₁.kahlerPotentials)
    (hMA₀ : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x))
    (hlin : ∀ x, (2⁻¹ : ℝ) * kahlerLaplacian ((hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀) φ' x +
      t₀ * φ' x + φ₀ x = 0) :
    let hτ₀ := (hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀
    0 ≤ -(2⁻¹ : ℝ) * ∫ x : KahlerSpace hτ₀,
      φ₀ x.ofWithMetric * kahlerLaplacian hτ₀ φ' x.ofWithMetric ∂kahlerVolume hτ₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let τ₀ := σ₁.perturbedForm φ₀
  let hτ₀ : τ₀.IsKahler E := (hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hτ₀.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hτ₀.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hHerm : J.IsRiemannianHermitian := fun x a b ↦ by
    change hτ₀.toContMDiffRiemannianMetric.inner x _ _ =
      hτ₀.toContMDiffRiemannianMetric.inner x a b
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hτ₀.invariant x a _
  have hJ : J.IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
    have hfund : J.fundamentalTwoForm = τ₀ := SmoothBundleForm.ext_eval₂ fun x a b ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq]
      change hτ₀.toContMDiffRiemannianMetric.inner x _ b = τ₀.eval₂ x a b
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hτ₀.invariant x a b
    rwa [hfund]
  have hric_form := ricciForm_of_continuity_mongeAmpere hσ₁ hn hKE₁ hφ₀ hMA₀
  have hRic_ge (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
      t₀ * ‖u‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u u := by
    have h1 := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, E) M ↦ α.eval₂ x u (J x u)) hric_form
    have h2 : hτ₀.ricciForm.eval₂ x u (J x u) =
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u u := by
      rw [hτ₀.ricciForm_eval₂, hτ₀.ricciTensor_eq_leviCivitaConnection,
        hJ.ricciTensor_apply_apply]
    have h3 : (t₀ • τ₀ + (1 - t₀) • σ₁).eval₂ x u (J x u) =
        t₀ * ‖u‖ ^ 2 + (1 - t₀) * σ₁.eval₂ x u (J x u) := by
      rw [SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
      have hsmul (c : ℝ) (α : SmoothTwoForm 𝓘(ℝ, E) M) :
          (c • α).1 x ![u, J x u] = c * α.eval₂ x u (J x u) := by
        rw [SmoothBundleForm.eval₂_apply]
        rfl
      rw [hsmul, hsmul]
      have hnorm : τ₀.eval₂ x u (J x u) = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact (hτ₀.toContMDiffRiemannianMetric_inner x u u).symm
      rw [hnorm]
    have hσ₁_nn : 0 ≤ σ₁.eval₂ x u (J x u) := by
      by_cases hu : u = 0
      · subst hu; simp
      · exact (SmoothTwoForm.tames_iff.mp hσ₁.tames x u hu).le
    rw [h2, h3] at h1
    nlinarith
  have hLich := two_mul_integral_ricciTensor_mgradient_le_integral_laplaceBeltrami_sq hJ φ'
  have hric_int_ge :
      t₀ * ∫ x : M, ‖Manifold.mgradient 𝓘(ℝ, E) φ' x‖ ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M ≤
      ∫ x : M, (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x
        (Manifold.mgradient 𝓘(ℝ, E) φ' x) (Manifold.mgradient 𝓘(ℝ, E) φ' x)
        ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [← integral_const_mul]
    have hcont_g : Continuous (fun x : M ↦ t₀ * ‖Manifold.mgradient 𝓘(ℝ, E) φ' x‖ ^ 2) := by
      have h1 : Continuous (fun x : M ↦ ‖Manifold.mgradient 𝓘(ℝ, E) φ' x‖ ^ 2) := by
        simpa only [real_inner_self_eq_norm_sq] using
          (Manifold.contMDiff_inner_mgradient (n := ∞) φ'.contMDiff φ'.contMDiff).continuous
      exact continuous_const.mul h1
    have hcont_r : Continuous (fun x : M ↦
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x
          (Manifold.mgradient 𝓘(ℝ, E) φ' x) (Manifold.mgradient 𝓘(ℝ, E) φ' x)) := by
      have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (Manifold.mgradient 𝓘(ℝ, E) φ')) :=
        Manifold.contMDiff_mgradient (I := 𝓘(ℝ, E)) (n := ∞) φ'.contMDiff
      have hcd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 0 (fun x : M ↦
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x
            (Manifold.mgradient 𝓘(ℝ, E) φ' x) (Manifold.mgradient 𝓘(ℝ, E) φ' x)) := fun x ↦
        ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).contMDiffAt_ricciTensor_apply
          hG.contMDiffAt hG.contMDiffAt).of_le (by simp)
      exact hcd.continuous
    exact integral_mono
      (hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x ↦ hRic_ge x (Manifold.mgradient 𝓘(ℝ, E) φ' x))
  have hwm_lap (x : M) : kahlerLaplacian hτ₀ φ' x = Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x := by
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
        (fun y : KahlerSpace hτ₀ ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
        (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    change Manifold.laplaceBeltrami 𝓘(ℝ, E)
      (φ' ∘ WithMetric.ofWithMetric : KahlerSpace hτ₀ → ℝ)
      (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric x) =
      Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x
    let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    let e : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ]
        TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric x) :=
      { toLinearEquiv :=
          LinearEquiv.ofLinearMap
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
              (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric) x).toLinearMap
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric
              (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric x)).toLinearMap
            (LinearMap.ext fun v ↦
              WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric _ v)
            (LinearMap.ext fun v ↦
              WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v)
        norm_map' := fun v ↦ by
          change ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
            (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric) x v‖ = ‖v‖
          have hsq : inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
              (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric) x v)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
                (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric) x v) = inner ℝ v v := by
            rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
            rfl
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
          nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
            (WithMetric.toWithMetric hτ₀.toContMDiffRiemannianMetric) x v), norm_nonneg v] }
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map e),
      TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact WithMetric.hessian_comp_ofWithMetric (g := hτ₀.toContMDiffRiemannianMetric) (by simp)
      (φ'.contMDiff.contMDiffAt.of_le (by simp)) (b i) (b i)
  have hint_eq : ∫ x : KahlerSpace hτ₀,
        φ₀ x.ofWithMetric * kahlerLaplacian hτ₀ φ' x.ofWithMetric ∂kahlerVolume hτ₀ =
      ∫ x : M, φ₀ x * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x ∂riemannianVolume 𝓘(ℝ, E) M := by
    have hfun : (fun x : M ↦ φ₀ x * kahlerLaplacian hτ₀ φ' x) =
        fun x : M ↦ φ₀ x * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x := funext fun x ↦ by
      rw [hwm_lap x]
    rw [← hfun]
    exact WithMetric.integral_comp_ofWithMetric hτ₀.toContMDiffRiemannianMetric
      (fun x : M ↦ φ₀ x * kahlerLaplacian hτ₀ φ' x)
  dsimp only
  rw [hint_eq]
  have hsub_fun : (fun x : M ↦ φ₀ x * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x) =
      fun x : M ↦ -(2⁻¹ : ℝ) * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x ^ 2 +
        (-t₀) * (φ' x * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x) := by
    funext x
    have hl := hlin x
    rw [hwm_lap x] at hl
    have hφ₀_eq : φ₀ x = -(2⁻¹ : ℝ) * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x - t₀ * φ' x := by
      linarith
    rw [hφ₀_eq]; ring
  have hΔ_cont : Continuous (Manifold.laplaceBeltrami 𝓘(ℝ, E) φ') :=
    (Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞)
      (by simp) (by simp) φ'.contMDiff).continuous
  have hint1 : Integrable (fun x : M ↦ -(2⁻¹ : ℝ) * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x ^ 2)
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (continuous_const.mul (hΔ_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : M ↦ (-t₀) * (φ' x * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (continuous_const.mul (φ'.contMDiff.continuous.mul hΔ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgreen := Manifold.integral_mul_laplaceBeltrami (I := 𝓘(ℝ, E)) (M := M)
    (φ'.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
    (φ'.contMDiff.of_le (by simp))
  have hgreen' : ∫ x : M, φ' x * Manifold.laplaceBeltrami 𝓘(ℝ, E) φ' x
        ∂riemannianVolume 𝓘(ℝ, E) M =
      -∫ x : M, ‖Manifold.mgradient 𝓘(ℝ, E) φ' x‖ ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [hgreen]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact real_inner_self_eq_norm_sq _
  rw [hsub_fun, integral_add hint1 hint2, integral_const_mul, integral_const_mul, hgreen']
  linarith

/-- **Monotonicity of `archimedeanAubinJ` along Aubin's continuity path**: if `φ t` solves
`(σ_{φ t})^n = exp(-t φ t) σ₁^n` near `t₀ ≤ 1` (where `Ric(σ₁) = σ₁`) and is differentiable with
Lipschitz control at `t₀`, then `t ↦ J_{σ₁}(0, φ t)` has a nonnegative derivative at `t₀`. -/
theorem hasDerivAt_archimedeanAubinJ_continuity_path_nonneg [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {t₀ : ℝ} (ht₀ : t₀ ≤ 1) (hφ₀ : φ t₀ ∈ σ₁.kahlerPotentials)
    (hMA : ∀ᶠ t in 𝓝 t₀, ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ t)) hn x =
      Real.exp (-t * φ t x))
    (hφ_deriv : ∀ x, HasDerivAt (fun t ↦ φ t x) (φ' x) t₀)
    (hform_deriv : ∀ x, HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun t ↦ (σ₁.perturbedForm (φ t)).1 x) ((realIDelDelBar E φ').1 x) t₀)
    (hφ_lip : ∃ δ > 0, ∃ C : ℝ, ∀ t ∈ Metric.ball t₀ δ, ∀ x,
      |φ t x - φ t₀ x| ≤ C * |t - t₀|)
    (hform_lip : ∃ δ > 0, ∃ C : ℝ, ∀ t ∈ Metric.ball t₀ δ,
      ∀ (x : KahlerSpace hσ₁) (u v : TangentSpace 𝓘(ℝ, E) x),
        |((σ₁.perturbedForm (φ t)).1 x.ofWithMetric -
            (σ₁.perturbedForm (φ t₀)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤
          C * |t - t₀| * ‖u‖ * ‖v‖) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t ↦ σ₁.archimedeanAubinJ hn 0 (φ t)) d t₀ := by
  have hMA₀ : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ t₀)) hn x =
      Real.exp (-t₀ * φ t₀ x) := hMA.self_of_nhds
  have hlin (x : M) : (2⁻¹ : ℝ) *
      kahlerLaplacian ((hσ₁.isKahler_perturbedForm_iff (φ t₀)).mpr hφ₀) φ' x +
      t₀ * φ' x + φ t₀ x = 0 := by
    have hlog := hasDerivAt_log_volumeRatioFun_path hσ₁ hn hφ₀ x (hform_deriv x)
    have hprod : HasDerivAt (fun t ↦ t * φ t x) (1 * φ t₀ x + t₀ * φ' x) t₀ :=
      (hasDerivAt_id t₀).mul (hφ_deriv x)
    have hsum := hlog.add hprod
    have hzero : HasDerivAt (fun t ↦
        Real.log (volumeRatioFun σ₁ (σ₁.perturbedForm (φ t)) hn x) + t * φ t x) 0 t₀ := by
      refine (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hMA] with t ht
      rw [ht x, Real.log_exp]; ring
    have heq := hsum.unique hzero
    linarith
  exact ⟨_, nonneg_neg_half_integral_mul_kahlerLaplacian_of_continuity_eq hσ₁ hn hKE₁ ht₀ hφ₀ hMA₀
    hlin, hasDerivAt_archimedeanAubinJ_path hσ₁ hn hφ₀ hφ_deriv hform_deriv hφ_lip hform_lip⟩

end PathVariation

end BandoMabuchi
end TauCeti

end
