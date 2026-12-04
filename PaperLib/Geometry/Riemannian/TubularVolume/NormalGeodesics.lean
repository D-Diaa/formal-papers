/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import PaperLib.Geometry.Riemannian.TubeComparison
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import TauCeti.Geometry.Manifold.IntegralCurve.Extension
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Parametrization Invariance, Hypersurface Nullity, and Normal Geodesics

Foundational infrastructure for Fermi tubular coordinates around closed hypersurfaces:

1. **Parametrization invariance and hypersurface nullity**:
   `riemannianTotalVolume_eq_of_isIsometricEmbedding_range_eq` and
   `riemannianVolume_range_eq_zero_of_finrank_lt`.
2. **Normal geodesics on focal-free tubes**:
   local signed-distance gradient alignment, radial unit-normal geodesic integral-curve and
   distance identities (`normalGeodesic_infDist_and_curveVelocity`), uniqueness
   (`eq_of_normalGeodesic_eq`), and surjectivity onto the punctured open metric tube
   (`exists_normalGeodesic_of_mem_openMetricTube`).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open PaperLib.Geometry.Riemannian
open TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Parametrization invariance and hypersurface nullity -/

section ParametrizationInvariance

/-- **Parametrization invariance of submanifold Riemannian volume.** Two `C^r` (`1 ≤ r`) isometric
embeddings of compact Riemannian manifolds with the same image in `M` have equal total Riemannian
volume. -/
theorem riemannianTotalVolume_eq_of_isIsometricEmbedding_range_eq
    {E_X : Type*} [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
    {H_X₁ : Type*} [TopologicalSpace H_X₁] {I₁ : ModelWithCorners ℝ E_X H_X₁}
    {X₁ : Type*} [TopologicalSpace X₁] [CompactSpace X₁] [ChartedSpace H_X₁ X₁]
    [IsManifold I₁ 1 X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [RiemannianBundle (fun x : X₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E_X (fun x : X₁ ↦ TangentSpace I₁ x)]
    {H_X₂ : Type*} [TopologicalSpace H_X₂] {I₂ : ModelWithCorners ℝ E_X H_X₂}
    {X₂ : Type*} [TopologicalSpace X₂] [CompactSpace X₂] [ChartedSpace H_X₂ X₂]
    [IsManifold I₂ 1 X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [RiemannianBundle (fun x : X₂ ↦ TangentSpace I₂ x)]
    [IsContinuousRiemannianBundle E_X (fun x : X₂ ↦ TangentSpace I₂ x)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {r : ℕ∞ω} (hr : 1 ≤ r) {f₁ : X₁ → M} {f₂ : X₂ → M}
    (hf₁ : IsIsometricEmbedding I₁ I r f₁) (hf₂ : IsIsometricEmbedding I₂ I r f₂)
    (hrange : Set.range f₁ = Set.range f₂) :
    (riemannianVolume I₁ X₁).real Set.univ = (riemannianVolume I₂ X₂).real Set.univ := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  let Φ : X₁ ≃ₜ X₂ :=
    hf₁.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hrange).trans hf₂.isEmbedding.toHomeomorph.symm)
  have hcomp : f₂ ∘ Φ = f₁ := by
    ext x
    have hx : (hf₂.isEmbedding.toHomeomorph) (Φ x) =
        ⟨f₁ x, hrange ▸ Set.mem_range_self x⟩ := by
      simp only [Φ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rfl
    exact congrArg Subtype.val hx
  have hΦ_cd : ContMDiff I₁ I₂ r Φ :=
    hf₂.isSmoothEmbedding.contMDiff_iff_comp.mpr (hcomp ▸ hf₁.contMDiff)
  have hΦ_md : MDifferentiable I₁ I₂ Φ := hΦ_cd.mdifferentiable hr0
  have hinner : ∀ x (v w : TangentSpace I₁ x),
      ⟪mfderiv I₁ I₂ Φ x v, mfderiv I₁ I₂ Φ x w⟫_ℝ = ⟪v, w⟫_ℝ :=
    fun x v w ↦ by
    calc ⟪mfderiv I₁ I₂ Φ x v, mfderiv I₁ I₂ Φ x w⟫_ℝ
        = ⟪mfderiv I₂ I f₂ (Φ x) (mfderiv I₁ I₂ Φ x v),
            mfderiv I₂ I f₂ (Φ x) (mfderiv I₁ I₂ Φ x w)⟫_ℝ :=
          (hf₂.inner_mfderiv (Φ x) _ _).symm
      _ = ⟪mfderiv I₁ I (f₂ ∘ Φ) x v, mfderiv I₁ I (f₂ ∘ Φ) x w⟫_ℝ := by
          rw [mfderiv_comp x (hf₂.isIsometricImmersion.mdifferentiableAt hr0 (Φ x))
            (hΦ_md x)]
          rfl
      _ = ⟪mfderiv I₁ I f₁ x v, mfderiv I₁ I f₁ x w⟫_ℝ := by rw [hcomp]
      _ = ⟪v, w⟫_ℝ := hf₁.inner_mfderiv x v w
  simpa only [riemannianTotalVolume_def] using Φ.riemannianTotalVolume_eq hinner

/-- The range of a differentiable map from a Lindelöf manifold of strictly smaller dimension has
Riemannian volume zero. -/
theorem riemannianVolume_range_eq_zero_of_finrank_lt
    {E_X : Type*} [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
    {H_X : Type*} [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H_X X] [LindelofSpace X]
    [IsManifold I_X 1 X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    {f : X → M} (hf : MDifferentiable I_X I f)
    (hdim : Module.finrank ℝ E_X < Module.finrank ℝ E) :
    riemannianVolume I M (Set.range f) = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact (hf.isNullSet_range_of_finrank_lt_finrank hdim).riemannianVolume_eq_zero

end ParametrizationInvariance

/-! ### 2. Normal geodesics on focal-free tubes -/

section NormalGeodesics

/-- Two unit vectors in a `1`-dimensional real inner product space agree up to sign. -/
theorem unit_mem_one_dim_eq_or_eq_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 1)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : v = u ∨ v = -u := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have hspan : Submodule.span ℝ {u} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, hdim])
  have hv_mem : v ∈ Submodule.span ℝ {u} := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
  rcases abs_eq zero_le_one |>.mp hv with rfl | rfl
  · exact Or.inl (one_smul ℝ u)
  · exact Or.inr (neg_one_smul ℝ u)

private theorem isGeodesicCurveOn_of_integralCurve_unit_mgradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 2 f U)
    (hnorm : ∀ y ∈ U, ‖mgradient I f y‖ = 1)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ_cont : ContMDiffOn 𝓘(ℝ) I 2 γ s)
    (hγU : ∀ t ∈ s, γ t ∈ U)
    (hvel : ∀ t ∈ s, curveVelocity I γ t = mgradient I f (γ t)) :
    IsGeodesicCurveOn I γ s := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  refine ⟨hs.uniqueDiffOn, hγ_cont, fun t ht ↦ ?_⟩
  have hγt : MDifferentiableAt 𝓘(ℝ) I γ t :=
    (hγ_cont.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hft : ContMDiffAt I 𝓘(ℝ) 2 f (γ t) := hf.contMDiffAt (hU.mem_nhds (hγU t ht))
  have hGt : MDiffAt (T% (mgradient I f)) (γ t) :=
    (contMDiffAt_mgradient (n := (1 : ℕ∞ω)) hft).mdifferentiableAt (by simp)
  have hev_vel : curveVelocity I γ =ᶠ[𝓝 t] fun r ↦ mgradient I f (γ r) :=
    Filter.eventually_of_mem (hs.mem_nhds ht) hvel
  have hev_sq : (fun y ↦ ‖mgradient I f y‖ ^ 2) =ᶠ[𝓝 (γ t)] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds (hγU t ht)) fun y hy ↦ by
      dsimp only; rw [hnorm y hy, one_pow]
  have hacc : acceleration (leviCivitaConnection I M) γ t =
      leviCivitaConnection I M (mgradient I f) (γ t) (mgradient I f (γ t)) := by
    rw [acceleration_def, alongCurve_congr _ γ _ hev_vel,
      alongCurve_pullback (leviCivitaConnection I M) γ _ (hasMFDerivAt_curveVelocity hγt) hGt,
      hvel t ht]
  rw [accelerationWithin_of_mem_nhds _ _ (hs.mem_nhds ht), hacc]
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left, ← hessian_def]
  exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1) hft hev_sq w

/-- The Riemannian gradient of a local smooth signed distance function `ρ` for `S = Set.range f`
at `f x` lies in the normal space `(range (mfderiv f x))ᗮ`. -/
theorem mgradient_signedDist_mem_orthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X]
    {f : X → M} (hf : ContMDiff (𝓡 (n - 1)) I 1 f)
    {S : Set M} (hS : Set.range f = S) {ρ : M → ℝ} {x : X}
    (hρ_cd : ContMDiffAt I 𝓘(ℝ) 1 ρ (f x))
    (hρ_eik : ∀ᶠ y in 𝓝 (f x), ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) :
    mgradient I ρ (f x) ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ := by
  have hcomp : ρ ∘ f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    (hf.continuous.continuousAt.tendsto.eventually hρ_eik).mono fun z ⟨_, hz⟩ ↦ by
      have hzS : f z ∈ S := hS ▸ Set.mem_range_self z
      rw [Metric.infDist_zero_of_mem hzS] at hz
      exact abs_eq_zero.mp hz.symm
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, rfl⟩
  rw [real_inner_comm, inner_mgradient]
  change (mvfderiv I ρ (f x)) ((mfderiv (𝓡 (n - 1)) I f x) w) = 0
  rw [← ContinuousLinearMap.comp_apply,
    ← mvfderiv_comp x (hρ_cd.mdifferentiableAt one_ne_zero) (hf.mdifferentiableAt one_ne_zero),
    hcomp.mvfderiv_eq, mvfderiv_const, zero_apply]

/-- For any unit normal vector `ν` to `S = Set.range f` at `f x`, a focal-free tube provides a
local `C^∞` signed distance function `ρ` near `f x` whose gradient at `f x` equals `ν`. -/
theorem exists_signedDist_eq_mgradient_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    (x : X) {ν : TangentSpace I (f x)}
    (hν_orth : ν ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ρ (f x) ∧
      (∀ᶠ y in 𝓝 (f x), ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) ∧
      mgradient I ρ (f x) = ν := by
  obtain ⟨_, _, _, hloc_ρ, _⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  obtain ⟨ρ₀, hρ₀_cd, hρ₀_eik⟩ := hloc_ρ (f x) (hS ▸ Set.mem_range_self x)
  have hgrad_orth :
      mgradient I ρ₀ (f x) ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ :=
    mgradient_signedDist_mem_orthogonal (hf.contMDiff.of_le (by simp)) hS
      (hρ₀_cd.of_le (by simp)) hρ₀_eik
  have hgrad_norm : ‖mgradient I ρ₀ (f x)‖ = 1 := hρ₀_eik.self_of_nhds.1
  have hfin_orth : Module.finrank ℝ
      (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)
    have hrange : Module.finrank ℝ
        (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap) = n - 1 := by
      rw [LinearMap.finrank_range_of_inj (hf.isIsometricImmersion.mfderiv_injective x),
        TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    rw [TauCeti.finrank_tangentSpace, hn, hrange] at hsum
    omega
  let K := LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap
  have hv₁ : ‖(⟨ν, hν_orth⟩ : Kᗮ)‖ = 1 := hν_norm
  have hv₂ : ‖(⟨mgradient I ρ₀ (f x), hgrad_orth⟩ : Kᗮ)‖ = 1 := hgrad_norm
  rcases unit_mem_one_dim_eq_or_eq_neg hfin_orth hv₁ hv₂ with h | h
  · exact ⟨ρ₀, hρ₀_cd, hρ₀_eik, congrArg Subtype.val h⟩
  · refine ⟨-ρ₀, hρ₀_cd.neg, ?_, ?_⟩
    · exact hρ₀_eik.mono fun y ⟨hn1', hd⟩ ↦ ⟨by simp [hn1'], by simpa using hd⟩
    · rw [mgradient_neg, neg_eq_iff_eq_neg]
      exact congrArg Subtype.val h

/-- Near `s = 0`, the unit-speed geodesic in direction `mgradient I ρ p` for a local signed
distance `ρ` is an integral curve of `mgradient I ρ` and satisfies `infDist (γ s) S = s` on
`[0, ε)`. -/
theorem normalGeodesic_isMIntegralCurveOn_near_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {S : Set M} {p : M} (hpS : p ∈ S) {ρ : M → ℝ} (hρ_cd : ContMDiffAt I 𝓘(ℝ) ∞ ρ p)
    (hρ_eik : ∀ᶠ y in 𝓝 p, ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) :
    ∃ ε > 0,
      IsMIntegralCurveOn (fun s ↦ riemannianExp I M p (s • mgradient I ρ p))
        (mgradient I ρ) (Ioo (-ε) ε) ∧
      ∀ s ∈ Ico 0 ε, Metric.infDist (riemannianExp I M p (s • mgradient I ρ p)) S = s := by
  let ν := mgradient I ρ p
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • ν)
  have hinterval : geodesicInterval I M p ν = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) p),
      Set.preimage_univ]
  have hγ_from : IsGeodesicCurveOnFrom I γ Set.univ p ν := by
    have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p ν
    rw [hinterval] at hfrom
    have hγ_eq : γ = maximalGeodesic I M p ν := funext fun s ↦ riemannianExp_smul p ν s
    exact hγ_eq ▸ hfrom
  have hG_cd : ContMDiffAt I I.tangent (2 : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' E y (mgradient I ρ y)) p := by
    have _ : IsManifold I ((2 : ℕ∞ω) + 1) M :=
      IsManifold.of_le (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
    exact contMDiffAt_mgradient (n := (2 : ℕ∞ω)) (hρ_cd.of_le (by simp))
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := (2 : ℕ∞ω)) (by norm_num)).mp hG_cd)
  obtain ⟨V', hV'_sub, hV'_open, hpV'⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := (2 : ℕ∞ω)) (by norm_num)).mp
      (hρ_cd.of_le (by simp)))
  obtain ⟨V₀, hV₀_sub, hV₀_open, hpV₀⟩ := _root_.mem_nhds_iff.mp hρ_eik
  let W := V ∩ V' ∩ V₀
  have hW_open : IsOpen W := (hV_open.inter hV'_open).inter hV₀_open
  have hpW : p ∈ W := ⟨⟨hpV, hpV'⟩, hpV₀⟩
  obtain ⟨w, hw_nhds, ε₀, hε₀, hloc⟩ :=
    exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo (x₀ := p) (hG_cd.of_le (by norm_num))
  obtain ⟨η, hη0, hη_int⟩ := hloc 0 p (mem_of_mem_nhds hw_nhds)
  have hη_cont0 : ContinuousAt η 0 :=
    hη_int.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (by simp [hε₀]))
  obtain ⟨ε₁, hε₁, hε₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hη_cont0.preimage_mem_nhds (by rw [hη0]; exact hW_open.mem_nhds hpW))
  let ε : ℝ := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  have hIoo_sub : Ioo (-ε) ε ⊆ Ioo (0 - ε₀) (0 + ε₀) := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left ε₀ ε₁], by linarith [hs.2, min_le_left ε₀ ε₁]⟩
  have hη_inW : ∀ s ∈ Ioo (-ε) ε, η s ∈ W := fun s hs ↦
    hε₁_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact abs_lt.mpr ⟨by linarith [hs.1, min_le_right ε₀ ε₁],
        by linarith [hs.2, min_le_right ε₀ ε₁]⟩)
  have hη_int' : IsMIntegralCurveOn η (mgradient I ρ) (Ioo (-ε) ε) := hη_int.mono hIoo_sub
  have hη_cd : ContMDiffOn 𝓘(ℝ) I 2 η (Ioo (-ε) ε) :=
    contMDiffOn_two_of_isMIntegralCurveOn isOpen_Ioo.uniqueDiffOn hη_int'
      fun s hs ↦ (hV_sub (hη_inW s hs).1.1).of_le (by norm_num)
  have hη_vel : ∀ s ∈ Ioo (-ε) ε, curveVelocity I η s = mgradient I ρ (η s) :=
    fun s hs ↦ by
      rw [← curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)]
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt (hη_int' s hs)
        (isOpen_Ioo.uniqueDiffWithinAt hs)
  have hη_geo : IsGeodesicCurveOn I η (Ioo (-ε) ε) :=
    isGeodesicCurveOn_of_integralCurve_unit_mgradient hW_open
      (fun y hy ↦ (hV'_sub hy.1.2).contMDiffWithinAt) (fun y hy ↦ (hV₀_sub hy.2).1)
      isOpen_Ioo hη_cd hη_inW hη_vel
  have heq_γ_η : EqOn η γ (Ioo (-ε) ε) := by
    refine hη_geo.eqOn_of_curveVelocityLiftWithin_eq
      (hγ_from.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn (Set.subset_univ _))
      isPreconnected_Ioo ⟨neg_lt_zero.mpr hε, hε⟩ ?_
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩),
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩),
      hη_vel 0 ⟨neg_lt_zero.mpr hε, hε⟩, hη0]
    have hvel0_eq : TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) = TotalSpace.mk' E p ν :=
      TotalSpace.ext (by simp [γ])
        (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) p ν))
    exact hvel0_eq.symm
  have hρ_η_deriv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (ρ ∘ η) 1 s := fun s hs ↦ by
    have h1 := hasDerivAt_comp_curve
      ((hV'_sub (hη_inW s hs).1.2).mdifferentiableAt two_ne_zero)
      (hasMFDerivAt_curveVelocity ((hη_cd.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
        two_ne_zero))
    rw [hη_vel s hs, ← inner_mgradient, real_inner_self_eq_norm_sq,
      (hV₀_sub (hη_inW s hs).2).1, one_pow] at h1
    exact h1
  have hρ_η_0 : (ρ ∘ η) 0 = 0 := by
    change ρ (η 0) = 0; rw [hη0]
    have hd := (hV₀_sub hpV₀).2
    rw [Metric.infDist_zero_of_mem hpS] at hd
    exact abs_eq_zero.mp hd.symm
  have hρ_η_eq : ∀ s ∈ Ioo (-ε) ε, ρ (η s) = s := fun s hs ↦ by
    let g : ℝ → ℝ := fun r ↦ (ρ ∘ η) r - id r
    have hg : ∀ t ∈ Ioo (-ε) ε, HasDerivAt g 0 t := fun t ht ↦ by
      simpa only [sub_self] using (hρ_η_deriv t ht).fun_sub (hasDerivAt_id t)
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg t ht).deriv) hs ⟨neg_lt_zero.mpr hε, hε⟩
    have hg0 : g 0 = 0 := by simp only [g, Function.comp_apply, id_eq, sub_zero]; exact hρ_η_0
    exact sub_eq_zero.mp (hconst.trans hg0)
  refine ⟨ε, hε, (fun s hs ↦ ?_), fun s hs ↦ ?_⟩
  · have hev : η =ᶠ[𝓝 s] γ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq_γ_η
    have hγ_diff : MDifferentiableAt 𝓘(ℝ) I γ s :=
      ((hη_cd.contMDiffAt (isOpen_Ioo.mem_nhds hs)).congr_of_eventuallyEq
        hev.symm).mdifferentiableAt two_ne_zero
    have hmf := hasMFDerivAt_curveVelocity hγ_diff
    rw [← hev.curveVelocity_eq, hη_vel s hs, heq_γ_η hs] at hmf
    exact hmf.hasMFDerivWithinAt
  · have hs_oo : s ∈ Ioo (-ε) ε := ⟨by linarith [hs.1, hε], hs.2⟩
    change Metric.infDist (γ s) S = s
    rw [← heq_γ_η hs_oo, (hV₀_sub (hη_inW s hs_oo).2).2, hρ_η_eq s hs_oo,
      abs_of_nonneg hs.1]

/-- Along any unit normal `ν` to `S = Set.range f` at `f x`, the radial geodesic
`γ(t) = exp_{f x}(t • ν)` satisfies `infDist (γ t) S = t` on `[0, δ)` and
`γ'(t) = ∇ s_M(γ t)` on `(0, δ)`. -/
theorem normalGeodesic_infDist_and_curveVelocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    (x : X) {ν : TangentSpace I (f x)}
    (hν_orth : ν ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (∀ t ∈ Ico 0 δ, Metric.infDist (riemannianExp I M (f x) (t • ν)) S = t) ∧
    (∀ t ∈ Ioo 0 δ,
      curveVelocity I (fun s ↦ riemannianExp I M (f x) (s • ν)) t =
        mgradient I (fun y ↦ Metric.infDist y S) (riemannianExp I M (f x) (t • ν))) := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M (f x) (t • ν)
  have hinterval : geodesicInterval I M (f x) ν = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) (f x)),
      Set.preimage_univ]
  have hγ_max : γ = maximalGeodesic I M (f x) ν :=
    funext fun t ↦ riemannianExp_smul (f x) ν t
  have hγ_from : IsGeodesicCurveOnFrom I γ Set.univ (f x) ν := by
    have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (f x) ν
    rw [hinterval] at hfrom
    exact hγ_max ▸ hfrom
  have hγ_geo : IsGeodesicCurveOn I γ Set.univ := hγ_from.isGeodesicCurveOn
  have hγ_cd : ContMDiff 𝓘(ℝ) I (∞ : ℕ∞ω) γ := by
    rw [hγ_max]
    exact contMDiffOn_univ.mp <|
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (f x) ν
        |>.isGeodesicCurveOn.contMDiffOn_infty.mono (by rw [hinterval]))
  obtain ⟨hδ₀, hsM_cd, hsM_norm, _, hreach⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  obtain ⟨ρ, hρ_cd, hρ_eik, hρ_grad⟩ :=
    exists_signedDist_eq_mgradient_at hn hn1 hf hS hff x hν_orth hν_norm
  obtain ⟨ε₀, hε₀, -, hγ_small0⟩ := normalGeodesic_isMIntegralCurveOn_near_zero
    (hS ▸ Set.mem_range_self x) hρ_cd hρ_eik
  rw [hρ_grad] at hγ_small0
  let ε : ℝ := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ₀
  have hγ_small : ∀ s ∈ Ico 0 ε, Metric.infDist (γ s) S = s :=
    fun s hs ↦ hγ_small0 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  let t₀ : ℝ := ε / 2
  have ht₀_ε : t₀ ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  have ht₀_δ : t₀ ∈ Ioo 0 δ :=
    ⟨ht₀_ε.1, lt_of_lt_of_le ht₀_ε.2 (min_le_right _ _)⟩
  have hqt₀_mem : γ t₀ ∈ openMetricTube M S δ \ S := by
    have hd : Metric.infDist (γ t₀) S = t₀ := hγ_small t₀ (Ioo_subset_Ico_self ht₀_ε)
    refine ⟨by simpa [mem_openMetricTube, hd] using ht₀_δ.2, fun hm ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hm] at hd
    linarith [ht₀_ε.1]
  obtain ⟨γq, _, _, hγq_x, hγq_cd, hγq_dist, hγq_vel, _, _, _⟩ :=
    hreach (γ t₀) hqt₀_mem
  have hγq_dist_t₀ : Metric.infDist (γ t₀) S = t₀ :=
    hγ_small t₀ (Ioo_subset_Ico_self ht₀_ε)
  rw [hγq_dist_t₀] at hγq_x
  let s_M : M → ℝ := fun y ↦ Metric.infDist y S
  have hS_closed : IsClosed S := hS ▸ hf.isClosedEmbedding.isClosed_range
  have hU_open : IsOpen (openMetricTube M S δ \ S) := (isOpen_openMetricTube S δ).sdiff hS_closed
  have hγ_vel_t₀ : curveVelocity I γ t₀ = mgradient I s_M (γ t₀) := by
    have hsM_at : ContMDiffAt I 𝓘(ℝ) 2 s_M (γ t₀) :=
      (hsM_cd.contMDiffAt (hU_open.mem_nhds hqt₀_mem)).of_le (by simp)
    have hcomp_d : HasDerivAt (s_M ∘ γ) 1 t₀ := by
      refine (hasDerivAt_id t₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₀_ε.1 ht₀_ε.2] with s hs
      exact hγ_small s (Ioo_subset_Ico_self hs)
    have hcomp_chain := hasDerivAt_comp_curve (hsM_at.mdifferentiableAt two_ne_zero)
      (hasMFDerivAt_curveVelocity (hγ_cd.contMDiffAt.mdifferentiableAt (by simp)))
    have hinner1 : ⟪mgradient I s_M (γ t₀), curveVelocity I γ t₀⟫_ℝ = 1 := by
      rw [inner_mgradient]; exact hcomp_chain.unique hcomp_d
    have hnorm_vel : ‖curveVelocity I γ t₀‖ = 1 := by
      have hderiv0 : ∀ s : ℝ, HasDerivAt (fun r ↦ ‖curveVelocity I γ r‖ ^ 2) 0 s :=
        fun s ↦ by
          have h :=
            ((hγ_cd.contMDiffAt (x := s)).of_le (by norm_num)).hasDerivAt_norm_sq_curveVelocity
          have hacc : acceleration (leviCivitaConnection I M) γ s = 0 := by
            have := hγ_geo.accelerationWithin_eq_zero s (Set.mem_univ s)
            rwa [accelerationWithin_univ] at this
          rw [hacc, inner_zero_left, mul_zero] at h
          exact h
      have hconst : ‖curveVelocity I γ t₀‖ ^ 2 = ‖curveVelocity I γ 0‖ ^ 2 :=
        is_const_of_deriv_eq_zero (fun r ↦ (hderiv0 r).differentiableAt)
          (fun r ↦ (hderiv0 r).deriv) t₀ 0
      have hvel0_eq : TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) = TotalSpace.mk' E (f x) ν :=
        TotalSpace.ext (by simp [γ])
          (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) (f x) ν))
      have hnorm0 : ‖curveVelocity I γ 0‖ = ‖ν‖ :=
        congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hvel0_eq
      have hsq : ‖curveVelocity I γ t₀‖ ^ 2 = 1 := by
        rw [hconst, hnorm0, hν_norm, one_pow]
      nlinarith [norm_nonneg (curveVelocity I γ t₀)]
    have hdiff_sq : ‖curveVelocity I γ t₀ - mgradient I s_M (γ t₀)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm_vel, hsM_norm (γ t₀) hqt₀_mem, real_inner_comm, hinner1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hγq_mem : ∀ s ∈ Ioo 0 δ, γq s ∈ openMetricTube M S δ \ S := fun s hs ↦ by
    have hd := hγq_dist s (Ioo_subset_Ico_self hs)
    refine ⟨by simpa [mem_openMetricTube, hd] using hs.2, fun hm ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hm] at hd; linarith [hs.1]
  have hγq_geo : IsGeodesicCurveOn I γq (Ioo 0 δ) :=
    isGeodesicCurveOn_of_integralCurve_unit_mgradient hU_open (hsM_cd.of_le (by simp)) hsM_norm
      isOpen_Ioo ((hγq_cd.mono Ioo_subset_Ico_self).of_le (by simp)) hγq_mem hγq_vel
  have heq_on_Ioo : EqOn γq γ (Ioo 0 δ) := by
    refine hγq_geo.eqOn_of_curveVelocityLiftWithin_eq
      (hγ_geo.mono isOpen_Ioo.uniqueDiffOn (Set.subset_univ _)) isPreconnected_Ioo
      ht₀_δ ?_
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht₀_δ),
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht₀_δ),
      hγq_x, hγq_vel t₀ ht₀_δ, hγq_x, hγ_vel_t₀]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [γ] using Metric.infDist_zero_of_mem (hS ▸ Set.mem_range_self x)
    · change Metric.infDist (γ t) S = t
      rw [← heq_on_Ioo ⟨ht_pos, ht.2⟩]
      exact hγq_dist t ht
  · have hev : γq =ᶠ[𝓝 t] γ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) heq_on_Ioo
    rw [← hev.curveVelocity_eq, hγq_vel t ht, heq_on_Ioo ht]

/-- Injectivity of the normal exponential map on `X × (0, δ)` up to basepoint, distance, and
unit normal vector. -/
theorem eq_of_normalGeodesic_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (n - 1)) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 (n - 1)) I ∞ f)
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    {x₁ x₂ : X} {ν₁ : TangentSpace I (f x₁)} {ν₂ : TangentSpace I (f x₂)}
    (hν₁_orth : ν₁ ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x₁).toLinearMap)ᗮ)
    (hν₁_norm : ‖ν₁‖ = 1)
    (hν₂_orth : ν₂ ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x₂).toLinearMap)ᗮ)
    (hν₂_norm : ‖ν₂‖ = 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo 0 δ) (ht₂ : t₂ ∈ Ioo 0 δ)
    (heq : riemannianExp I M (f x₁) (t₁ • ν₁) =
      riemannianExp I M (f x₂) (t₂ • ν₂)) :
    t₁ = t₂ ∧ x₁ = x₂ ∧
      TotalSpace.mk' E (f x₁) ν₁ = TotalSpace.mk' E (f x₂) ν₂ := by
  let γ₁ : ℝ → M := fun s ↦ riemannianExp I M (f x₁) (s • ν₁)
  let γ₂ : ℝ → M := fun s ↦ riemannianExp I M (f x₂) (s • ν₂)
  obtain ⟨hγ₁_dist, hγ₁_vel⟩ :=
    normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff x₁ hν₁_orth hν₁_norm
  obtain ⟨hγ₂_dist, hγ₂_vel⟩ :=
    normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff x₂ hν₂_orth hν₂_norm
  have ht_eq : t₁ = t₂ := by
    have h1 := hγ₁_dist t₁ (Ioo_subset_Ico_self ht₁)
    have h2 := hγ₂_dist t₂ (Ioo_subset_Ico_self ht₂)
    change Metric.infDist (γ₁ t₁) S = t₁ at h1
    change Metric.infDist (γ₂ t₂) S = t₂ at h2
    exact (h1.symm.trans (congrArg (fun z ↦ Metric.infDist z S) heq)).trans h2
  subst ht_eq
  have hinterval₁ : geodesicInterval I M (f x₁) ν₁ = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) (f x₁)),
      Set.preimage_univ]
  have hinterval₂ : geodesicInterval I M (f x₂) ν₂ = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) (f x₂)),
      Set.preimage_univ]
  have hγ₁_from : IsGeodesicCurveOnFrom I γ₁ Set.univ (f x₁) ν₁ := by
    have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (f x₁) ν₁
    rw [hinterval₁] at hfrom
    have hγ₁_eq : γ₁ = maximalGeodesic I M (f x₁) ν₁ :=
      funext fun s ↦ riemannianExp_smul (f x₁) ν₁ s
    exact hγ₁_eq ▸ hfrom
  have hγ₂_from : IsGeodesicCurveOnFrom I γ₂ Set.univ (f x₂) ν₂ := by
    have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (f x₂) ν₂
    rw [hinterval₂] at hfrom
    have hγ₂_eq : γ₂ = maximalGeodesic I M (f x₂) ν₂ :=
      funext fun s ↦ riemannianExp_smul (f x₂) ν₂ s
    exact hγ₂_eq ▸ hfrom
  have hγ₁_lift : curveVelocityLiftWithin I γ₁ Set.univ t₁ =
      curveVelocityLiftWithin I γ₂ Set.univ t₁ := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_univ, curveVelocityWithin_univ,
      hγ₁_vel t₁ ht₁, hγ₂_vel t₁ ht₁]
    change TotalSpace.mk' E (γ₁ t₁) (mgradient I (fun y ↦ Metric.infDist y S) (γ₁ t₁)) =
      TotalSpace.mk' E (γ₂ t₁) (mgradient I (fun y ↦ Metric.infDist y S) (γ₂ t₁))
    rw [show γ₁ t₁ = γ₂ t₁ from heq]
  have hγ_eqOn : EqOn (curveVelocityLiftWithin I γ₁ Set.univ)
      (curveVelocityLiftWithin I γ₂ Set.univ) Set.univ :=
    hγ₁_from.isGeodesicCurveOn.curveVelocityLiftWithin_eqOn
      hγ₂_from.isGeodesicCurveOn isPreconnected_univ (Set.mem_univ t₁) hγ₁_lift
  have h0_eq := hγ_eqOn (Set.mem_univ 0)
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
    curveVelocityWithin_univ, curveVelocityWithin_univ] at h0_eq
  have h1_0 :
      TotalSpace.mk' E (γ₁ 0) (curveVelocity I γ₁ 0) = TotalSpace.mk' E (f x₁) ν₁ :=
    TotalSpace.ext (by simp [γ₁])
      (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) (f x₁) ν₁))
  have h2_0 :
      TotalSpace.mk' E (γ₂ 0) (curveVelocity I γ₂ 0) = TotalSpace.mk' E (f x₂) ν₂ :=
    TotalSpace.ext (by simp [γ₂])
      (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) (f x₂) ν₂))
  have htot : TotalSpace.mk' E (f x₁) ν₁ = TotalSpace.mk' E (f x₂) ν₂ :=
    h1_0.symm.trans (h0_eq.trans h2_0)
  have hfx : f x₁ = f x₂ := congrArg TotalSpace.proj htot
  exact ⟨rfl, hf.isEmbedding.injective hfx, htot⟩

/-- Every point `y` in the punctured open metric tube `openMetricTube M S δ \ S` is reached by a
normal geodesic from `S` at distance `infDist y S`. -/
theorem exists_normalGeodesic_of_mem_openMetricTube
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
    {S : Set M} (hS : Set.range f = S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    {y : M} (hy : y ∈ openMetricTube M S δ \ S) :
    ∃ (x : X) (ν : TangentSpace I (f x)),
      ν ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ ∧ ‖ν‖ = 1 ∧
      riemannianExp I M (f x) (Metric.infDist y S • ν) = y := by
  let s_M : M → ℝ := fun z ↦ Metric.infDist z S
  have hS_closed : IsClosed S := hS ▸ hf.isClosedEmbedding.isClosed_range
  have hS_ne : S.Nonempty := ⟨f (Classical.arbitrary X), hS ▸ Set.mem_range_self _⟩
  have hU_open : IsOpen (openMetricTube M S δ \ S) := (isOpen_openMetricTube S δ).sdiff hS_closed
  have ht_mem : s_M y ∈ Ioo 0 δ :=
    ⟨(hS_closed.notMem_iff_infDist_pos hS_ne).mp hy.2, mem_openMetricTube.mp hy.1⟩
  obtain ⟨hδ₀, hsM_cd, hsM_norm, _, hreach⟩ := (isFocalFreeTubeRadius_iff I M S δ).mp hff
  obtain ⟨γ, ρ, hγ0, hγy, hγ_cd, hγ_dist, hγ_vel, hρ_cd, hρ_eik, hργ⟩ := hreach y hy
  obtain ⟨x, hfx⟩ := hS ▸ hγ0
  let ν : TangentSpace I (f x) := mgradient I ρ (f x)
  have hν_orth : ν ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x).toLinearMap)ᗮ :=
    mgradient_signedDist_mem_orthogonal (hf.contMDiff.of_le (by simp)) hS
      (hfx ▸ hρ_cd.of_le (by simp)) (hfx ▸ hρ_eik)
  have hν_norm : ‖ν‖ = 1 := (hfx ▸ hρ_eik).self_of_nhds.1
  let η : ℝ → M := fun s ↦ riemannianExp I M (f x) (s • ν)
  obtain ⟨ε₀, hε₀, hη_int, -⟩ := normalGeodesic_isMIntegralCurveOn_near_zero
    (hS ▸ Set.mem_range_self x) (hfx ▸ hρ_cd) (hfx ▸ hρ_eik)
  have hG_cd : ContMDiffAt I I.tangent (2 : ℕ∞ω)
      (fun z ↦ TotalSpace.mk' E z (mgradient I ρ z)) (f x) := by
    have _ : IsManifold I ((2 : ℕ∞ω) + 1) M :=
      IsManifold.of_le (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
    exact contMDiffAt_mgradient (n := (2 : ℕ∞ω)) ((hfx ▸ hρ_cd).of_le (by simp))
  obtain ⟨V, hV_sub, hV_open, hfxV⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := (2 : ℕ∞ω)) (by norm_num)).mp hG_cd)
  obtain ⟨V', hV'_sub, hV'_open, hfxV'⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := (2 : ℕ∞ω)) (by norm_num)).mp
      ((hfx ▸ hρ_cd).of_le (by simp)))
  obtain ⟨V₀, hV₀_sub, hV₀_open, hfxV₀⟩ := _root_.mem_nhds_iff.mp (hfx ▸ hρ_eik)
  let W := V ∩ V' ∩ V₀
  have hW_open : IsOpen W := (hV_open.inter hV'_open).inter hV₀_open
  have hfxW : f x ∈ W := ⟨⟨hfxV, hfxV'⟩, hfxV₀⟩
  have hγ_cont0 : ContinuousWithinAt γ (Ico 0 δ) 0 :=
    hγ_cd.continuousOn.continuousWithinAt ⟨le_rfl, hδ₀⟩
  have hev_nhdsGE : ∀ᶠ s in 𝓝[≥] 0, s < δ ∧ γ s ∈ W ∧ ρ (γ s) = s := by
    have h1 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), s < δ :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ₀)
    have h2 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), γ s ∈ W := by
      rw [← nhdsWithin_Ico_eq_nhdsGE hδ₀]
      exact hγ_cont0.preimage_mem_nhdsWithin (by rw [← hfx]; exact hW_open.mem_nhds hfxW)
    exact h1.and (h2.and hργ)
  obtain ⟨ε₁, hε₁, hε₁_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_nhdsGE
  let ε : ℝ := min (min ε₀ ε₁) δ
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) hδ₀
  have hε_prop : ∀ s ∈ Ico 0 ε, s < δ ∧ γ s ∈ W ∧ ρ (γ s) = s := fun s hs ↦
    hε₁_prop ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _)), hs.1⟩
  have hγ_int_open : ∀ s ∈ Ioo 0 ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mgradient I ρ (γ s))) := by
    intro s hs
    have hs_co : s ∈ Ico 0 ε := Ioo_subset_Ico_self hs
    have ⟨hs_δ, hsW, hsρ⟩ := hε_prop s hs_co
    have hs_M_eq : s_M =ᶠ[𝓝 (γ s)] ρ := by
      have hρ_pos : 0 < ρ (γ s) := by linarith [hs.1, hsρ]
      have hρ_cont : ContinuousAt ρ (γ s) := (hV'_sub hsW.1.2).continuousAt
      filter_upwards [hV₀_open.mem_nhds hsW.2,
        hρ_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hρ_pos)] with z hz₀ hz_pos
      change Metric.infDist z S = ρ z
      rw [(hV₀_sub hz₀).2, abs_of_pos hz_pos]
    have hgrad_eq : mgradient I s_M (γ s) = mgradient I ρ (γ s) :=
      mgradient_eq_of_eventuallyEq hs_M_eq
    have hdiff_s : MDifferentiableAt 𝓘(ℝ) I γ s :=
      ((hγ_cd.mono Ioo_subset_Ico_self).contMDiffAt
        (isOpen_Ioo.mem_nhds ⟨hs.1, hs_δ⟩)).mdifferentiableAt (by simp)
    have hv := hasMFDerivAt_curveVelocity hdiff_s
    rwa [hγ_vel s ⟨hs.1, hs_δ⟩, hgrad_eq] at hv
  have hγ_vel0 : curveVelocityWithin I γ (Ico 0 δ) 0 = mgradient I ρ (γ 0) := by
    have hcont_lift :=
      ContMDiffOn.continuousOn_curveVelocityLiftWithin (hγ_cd.of_le (by simp))
        (uniqueDiffOn_Ico 0 δ).uniqueMDiffOn
    have htend1 : Tendsto (curveVelocityLiftWithin I γ (Ico 0 δ)) (𝓝[Ioo 0 ε] 0)
        (𝓝 (curveVelocityLiftWithin I γ (Ico 0 δ) 0)) :=
      (hcont_lift 0 ⟨le_rfl, hδ₀⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self |>.trans
        (nhdsWithin_mono 0 (Ico_subset_Ico_right (min_le_right _ _))))
    have hG_cont : ContinuousAt (fun z ↦ TotalSpace.mk' E z (mgradient I ρ z)) (γ 0) :=
      by rw [← hfx]; exact hG_cd.continuousAt
    have htend2 : Tendsto (fun s ↦ TotalSpace.mk' E (γ s) (mgradient I ρ (γ s)))
        (𝓝[Ioo 0 ε] 0) (𝓝 (TotalSpace.mk' E (γ 0) (mgradient I ρ (γ 0)))) :=
      hG_cont.tendsto.comp (hγ_cont0.mono_left (nhdsWithin_mono 0 (Ioo_subset_Ico_self.trans
        (Ico_subset_Ico_right (min_le_right _ _)))))
    have heq_on : EqOn (curveVelocityLiftWithin I γ (Ico 0 δ))
        (fun s ↦ TotalSpace.mk' E (γ s) (mgradient I ρ (γ s))) (Ioo 0 ε) := fun s hs ↦ by
      have hs_δ : s ∈ Ioo 0 δ := ⟨hs.1, (hε_prop s (Ioo_subset_Ico_self hs)).1⟩
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_δ) Ioo_subset_Ico_self)]
      have hmf := hγ_int_open s hs
      have hvel : curveVelocity I γ s = mgradient I ρ (γ s) := by
        rw [← curveVelocityWithin_univ]
        exact curveVelocityWithin_eq_of_hasMFDerivWithinAt hmf.hasMFDerivWithinAt
          uniqueDiffWithinAt_univ
      rw [hvel]
    have : (𝓝[Ioo 0 ε] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hε.ne]; exact ⟨le_rfl, hε.le⟩)
    have hlim_eq : curveVelocityLiftWithin I γ (Ico 0 δ) 0 =
        TotalSpace.mk' E (γ 0) (mgradient I ρ (γ 0)) :=
      tendsto_nhds_unique htend1 (htend2.congr' (EventuallyEq.symm (eventually_nhdsWithin_of_forall
        fun s hs ↦ heq_on hs)))
    rw [curveVelocityLiftWithin_apply] at hlim_eq
    exact eq_of_heq (TotalSpace.ext_iff.mp hlim_eq).2
  have hγ_int : IsMIntegralCurveOn γ (mgradient I ρ) (Ico 0 ε) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hdiff0 : MDifferentiableWithinAt 𝓘(ℝ) I γ (Ico 0 δ) 0 :=
        hγ_cd.mdifferentiableOn (by simp) 0 ⟨le_rfl, hδ₀⟩
      have hmf0 := hasMFDerivWithinAt_curveVelocityWithin hdiff0
      rw [hγ_vel0] at hmf0
      exact hmf0.mono (Ico_subset_Ico_right (min_le_right _ _))
    · exact (hγ_int_open s ⟨hs_pos, hs.2⟩).hasMFDerivWithinAt
  have hη_int' : IsMIntegralCurveOn η (mgradient I ρ) (Ico 0 ε) :=
    hη_int.mono fun s hs ↦ ⟨by linarith [hs.1, hε],
      lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have heq_small : EqOn γ η (Ico 0 ε) :=
    hγ_int.eqOn_of_isPreconnected hη_int' isPreconnected_Ico ⟨le_rfl, hε⟩
      (fun s hs ↦ BoundarylessManifold.isInteriorPoint)
      (fun s hs ↦ by
        have hW := (hε_prop s hs).2.1
        exact (hV_sub hW.1.1).of_le one_le_two)
      (by simp [η, hfx])
  have hγ_mem : ∀ s ∈ Ioo 0 δ, γ s ∈ openMetricTube M S δ \ S := fun s hs ↦ by
    have hd := hγ_dist s (Ioo_subset_Ico_self hs)
    refine ⟨by simpa [mem_openMetricTube, hd] using hs.2, fun hm ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hm] at hd; linarith [hs.1]
  have hγ_geo : IsGeodesicCurveOn I γ (Ioo 0 δ) :=
    isGeodesicCurveOn_of_integralCurve_unit_mgradient hU_open (hsM_cd.of_le (by simp)) hsM_norm
      isOpen_Ioo ((hγ_cd.mono Ioo_subset_Ico_self).of_le (by simp)) hγ_mem hγ_vel
  obtain ⟨_, hη_vel⟩ :=
    normalGeodesic_infDist_and_curveVelocity hn hn1 hf hS hff x hν_orth hν_norm
  have hinterval : geodesicInterval I M (f x) ν = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_iff.2 (isGeodesicallyCompleteAt_of_completeSpace (I := I) (f x)),
      Set.preimage_univ]
  have hη_geo : IsGeodesicCurveOn I η (Ioo 0 δ) := by
    have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (f x) ν
    rw [hinterval] at hfrom
    exact ((funext fun s ↦ riemannianExp_smul (f x) ν s) ▸ hfrom).isGeodesicCurveOn.mono
      isOpen_Ioo.uniqueDiffOn (Set.subset_univ _)
  let t₁ : ℝ := ε / 2
  have ht₁_ε : t₁ ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  have ht₁_δ : t₁ ∈ Ioo 0 δ :=
    ⟨ht₁_ε.1, lt_of_lt_of_le ht₁_ε.2 (min_le_right _ _)⟩
  have heq_t₁ : γ t₁ = η t₁ := heq_small (Ioo_subset_Ico_self ht₁_ε)
  have heq_all : EqOn γ η (Ioo 0 δ) := by
    refine hγ_geo.eqOn_of_curveVelocityLiftWithin_eq hη_geo isPreconnected_Ioo ht₁_δ ?_
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht₁_δ),
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht₁_δ),
      hγ_vel t₁ ht₁_δ, hη_vel t₁ ht₁_δ]
    change TotalSpace.mk' E (γ t₁) (mgradient I (fun z ↦ Metric.infDist z S) (γ t₁)) =
      TotalSpace.mk' E (η t₁) (mgradient I (fun z ↦ Metric.infDist z S) (η t₁))
    rw [heq_t₁]
  exact ⟨x, ν, hν_orth, hν_norm, (heq_all ht_mem).symm.trans hγy⟩

end NormalGeodesics

end TauCeti.Manifold

end
