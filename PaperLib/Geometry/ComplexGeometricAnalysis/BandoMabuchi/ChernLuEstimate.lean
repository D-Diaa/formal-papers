/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ChernLuTrace
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Chern–Lu Bochner Identity and `C²` A Priori Estimate

Under standard Lean axioms, coordinate-free derivation of the Chern–Lu Bochner identity and the
resulting `C²`
a priori estimate along the Bando–Mabuchi continuity path, building on `ChernLuTrace`:

1. **Chern–Lu Bochner identity & Kähler Cauchy–Schwarz**:
   - `kahlerLaplacian_kahlerMetricTrace_eq`:
     `Δ_{g_τ} (tr_{g_τ} g_σ) = 2 ‖T‖²_{g_τ, g_σ} + 2 ⟨g_σ, Ric^τ⟩_{g_τ} - 2 tr(R^σ)`.
   - `norm_sq_kahlerGradient_kahlerMetricTrace_le`:
     `‖∇^τ (tr_{g_τ} g_σ)‖²_{g_τ} ≤ 2 (tr_{g_τ} g_σ) ‖T‖²_{g_τ, g_σ}`.
   - `kahlerLaplacian_log_kahlerMetricTrace_ge`:
     `(2 ⟨g_σ, Ric^τ⟩_{g_τ} - 2 tr(R^σ)) / tr_{g_τ} g_σ ≤ Δ_{g_τ} (log (tr_{g_τ} g_σ))`.
2. **Chern–Lu `C²` a priori estimate**:
   - `exists_curvatureTrace_le_mul_sq`: fixed-metric curvature bound `tr(R^σ) ≤ B (tr_{g_τ} g_σ)²`.
   - `chernLu_trace_le_of_curvatureBound`: global upper bound on `tr_{g_τ} g_σ` via the maximum
     principle applied to `Q = log(tr_{g_τ} g_σ) - (2 B + 1) φ`.
   - `volumeRatioFun_eq_inv_prod_eigenvalues` & `metric_bounds_of_trace_and_volumeRatio`:
     pointwise two-sided metric equivalence from upper bounds on `tr_{g_τ} g_σ` and `τ^n / σ^n`.
   - `exists_chernLu_c2_constants`: full uniform `C²` metric equivalence `c₁ g_σ ≤ g_τ ≤ C₂ g_σ`
     and lower bound `2 c₁ ‖T‖²_{g_τ} - C₃ ≤ Δ_{g_τ} (tr_{g_τ} g_σ)`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section LocalHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def estRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem estCMDRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := estRB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := estRB hσ; Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

private theorem estRB_inner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ := estRB hσ; ⟪u, v⟫ = hσ.toContMDiffRiemannianMetric.inner x u v := rfl

private theorem est_inner_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := estRB hσ; rw [← estRB_inner hσ]; exact real_inner_self_nonneg

private def estBilin {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := estRB hσ
  (LinearMap.mk₂ ℝ (fun u v : TangentSpace 𝓘(ℝ, E) x ↦ ⟪u, v⟫)
    (fun _ _ _ ↦ inner_add_left _ _ _) (fun _ _ _ ↦ real_inner_smul_left _ _ _)
    (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun _ _ _ ↦ real_inner_smul_right _ _ _)).toContinuousBilinearMap

private theorem estBilin_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    estBilin hσ x u v = hσ.toContMDiffRiemannianMetric.inner x u v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := estRB hσ
  simp only [estBilin, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]; rfl

private def estToKahlerSpaceLIE {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := estRB hτ
    TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x) :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := estRB hτ
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  { toLinearEquiv :=
      { toFun := fun v : TangentSpace 𝓘(ℝ, E) x ↦ (v : TangentSpace 𝓘(ℝ, E) x')
        invFun := fun v : TangentSpace 𝓘(ℝ, E) x' ↦ (v : TangentSpace 𝓘(ℝ, E) x)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    norm_map' := fun v ↦ by
      let v' : TangentSpace 𝓘(ℝ, E) x' := v
      have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq v', ← real_inner_self_eq_norm_sq v]
        have hw := WithMetric.inner_def (g := hτ.toContMDiffRiemannianMetric) (x := x') v' v'
        rw [WithMetric.mfderiv_ofWithMetric_apply] at hw; exact hw
      have h1 : 0 ≤ ‖v'‖ := norm_nonneg _; have h2 : 0 ≤ ‖v‖ := norm_nonneg _
      change ‖v'‖ = ‖v‖; nlinarith }

private theorem exists_smooth_parallel_orthonormalFrame [T2Space M]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E) (x : M) {d : ℕ}
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      let _ := estRB hτ; OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    ∃ (F : Fin d → Π y : M, TangentSpace 𝓘(ℝ, E) y) (U : Set M), U ∈ 𝓝 x ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i))) ∧
      (have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := estRB hτ
       (∀ y ∈ U, Orthonormal ℝ (fun i ↦ F i y)) ∧ (∀ i, F i x = b i) ∧
       (∀ i, leviCivitaConnection 𝓘(ℝ, E) M (F i) x = 0)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := estRB hτ; let _ := estCMDRB hτ
  obtain ⟨r, -, hnorm⟩ := Manifold.exists_isNormalDomain_ball (I := 𝓘(ℝ, E)) (M := M) x
  set W := Manifold.riemannianExp 𝓘(ℝ, E) M x '' Metric.ball 0 r
  have hW_nhds : W ∈ 𝓝 x := hnorm.isOpen_image.mem_nhds hnorm.self_mem_image
  obtain ⟨ρ, hρ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) hW_nhds).mem_iff.mp hW_nhds
  let Eframe (i : Fin d) := Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M x (Metric.ball 0 r) b i
  let F (i : Fin d) : Π y : M, TangentSpace 𝓘(ℝ, E) y := (ρ : M → ℝ) • Eframe i
  have hF_sm (i : Fin d) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hnorm.isOpen_image hρ_supp
      (hnorm.contMDiffOn_normalOrthonormalFrame b i)
  refine ⟨F, {y | ρ y = 1} ∩ W, Filter.inter_mem ρ.eventuallyEq_one hW_nhds, hF_sm,
    fun y hy ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hEq : (fun i ↦ F i y) = fun i ↦ Eframe i y :=
      funext fun i ↦ by have hρy : ρ y = 1 := hy.1; simp only [F, Pi.smul_apply', hρy, one_smul]
    rw [hEq]; exact hnorm.orthonormal_normalOrthonormalFrame b hy.2
  · have hρx : ρ x = 1 := ρ.eventuallyEq_one.self_of_nhds
    simp only [F, Pi.smul_apply', hρx, one_smul, Eframe]
    exact hnorm.normalOrthonormalFrame_self b i
  · have hEq : F i =ᶠ[𝓝 x] Eframe i := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      simp only [F, Pi.smul_apply', hy, Pi.one_apply, one_smul]; rfl
    rw [(leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hF_sm i).mdifferentiableAt (by simp))
      (((hnorm.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt hW_nhds).mdifferentiableAt
        (by simp)) Filter.univ_mem hEq]
    exact hnorm.leviCivitaConnection_normalOrthonormalFrame_self b i

private theorem estLaplacian_eq_laplaceBeltrami {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := estRB hτ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      let _ := estCMDRB hτ; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    kahlerLaplacian hτ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := estRB hτ; let _ := estCMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hτ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  change Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x) =
    Manifold.laplaceBeltrami 𝓘(ℝ, E) u x
  rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map (estToKahlerSpaceLIE hτ x)),
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := WithMetric.hessian_comp_ofWithMetric (g := hτ.toContMDiffRiemannianMetric)
    (by simp : (1 : ℕ∞ω) ≤ ∞) hu (b i) (b i)
  rw [WithMetric.mfderiv_toWithMetric_apply] at h; exact h

end LocalHelpers

/-! ### Part 1: Chern–Lu Bochner identity and Kähler Cauchy–Schwarz -/

section BochnerIdentity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Chern–Lu Bochner identity**:
`Δ_{g_τ} (tr_{g_τ} g_σ) = 2 ‖T‖²_{g_τ, g_σ} + 2 ⟨g_σ, Ric^τ⟩_{g_τ} - 2 tr(R^σ)`. -/
theorem kahlerLaplacian_kahlerMetricTrace_eq [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) :
    kahlerLaplacian hτ (kahlerMetricTrace hσ hτ) x =
      2 * connDiffNormSq hσ hτ x + 2 * ricciTrace hσ hτ x - 2 * curvatureTrace hσ hτ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hσ
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hτ
  let _ := estRB hτ; let _ := estCMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu_sm := contMDiff_kahlerMetricTrace hσ hτ
  rw [estLaplacian_eq_laplaceBeltrami hτ ((hu_sm.of_le (by simp)).contMDiffAt)]
  set d := Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hsum0 {f : Fin d → ℝ} : ∑ i : Fin d, f i = 0 := by
      have : IsEmpty (Fin d) := ⟨fun i ↦ Nat.not_lt_zero i.1 (hd0 ▸ i.2)⟩
      exact Fintype.sum_empty f
    have hb := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    have hb' := hb.map (estToKahlerSpaceLIE hτ x)
    rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x hb, connDiffNormSq_eq_sum hσ hτ x hb',
      ricciTrace_eq_sum hσ hτ x hb', curvatureTrace_eq_sum hσ hτ x hb', hsum0, hsum0, hsum0, hsum0]
    ring
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    set b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    set b' := b.map (estToKahlerSpaceLIE hτ x)
    obtain ⟨F, U, hU, hF_sm, hF_ortho, hFx, hF_par⟩ :=
      exists_smooth_parallel_orthonormalFrame hτ x b
    rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x b]
    have hpar (i) (v : TangentSpace 𝓘(ℝ, E) x) : leviCivitaConnection 𝓘(ℝ, E) M (F i) x v = 0 := by
      simpa only [zero_apply] using
        congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L v) (hF_par i)
    have hterm_lap (k) : Manifold.hessian 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x (b k) (b k) =
        -2 * ∑ a, mvfderiv 𝓘(ℝ, E) (fun y ↦ estBilin hσ y (connDiff hσ hτ y (F k y) (F a y))
          (F a y)) x (b k) := by
      have hH := Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
        ((hu_sm.of_le (by simp)).contMDiffAt) (F k) (F k) ((hF_sm k).mdifferentiableAt (by simp))
      rw [hFx k, hpar k (b k), map_zero, sub_zero] at hH
      have hEv : (fun y ↦ mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) y (F k y)) =ᶠ[𝓝 x]
          fun y ↦ -2 * ∑ a, estBilin hσ y (connDiff hσ hτ y (F k y) (F a y)) (F a y) := by
        filter_upwards [hU] with y hy
        have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
          rw [Fintype.card_fin]
          exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x).trans
            (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
        let byB := basisOfOrthonormalOfCardEqFinrank (hF_ortho y hy) hcard
        have hbyB_eq : ⇑byB = fun a ↦ F a y := funext fun a ↦ by simp [byB]
        let by' := (byB.toOrthonormalBasis (hbyB_eq.symm ▸ hF_ortho y hy)).map
          (estToKahlerSpaceLIE hτ y)
        have hby' (a) : (by' a : TangentSpace 𝓘(ℝ, E) y) = F a y := by
          change (byB.toOrthonormalBasis (hbyB_eq.symm ▸ hF_ortho y hy)) a = F a y
          rw [Module.Basis.coe_toOrthonormalBasis]; exact congrFun hbyB_eq a
        simpa only [hby', estBilin_apply] using mvfderiv_kahlerMetricTrace_eq hσ hτ y by' (F k y)
      rw [hH, hEv.mvfderiv_eq]
      have hdiff_a (a) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun y ↦ estBilin hσ y (connDiff hσ hτ y (F k y) (F a y)) (F a y)) x := by
        let _ := estRB hσ; let _ := estCMDRB hσ
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        exact MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
          (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)
          ((contMDiff_connDiff_apply hσ hτ (hF_sm k) (hF_sm a)).mdifferentiableAt (by simp))
          ((hF_sm a).mdifferentiableAt (by simp))
      have hHsm :=
        (HasMFDerivAt.sum (t := Finset.univ) fun a _ ↦ (hdiff_a a).hasMFDerivAt).const_smul (-2 : ℝ)
      have hsum_f : (fun y ↦ -2 * ∑ a, estBilin hσ y (connDiff hσ hτ y (F k y) (F a y)) (F a y)) =
          (-2 : ℝ) • ∑ a, fun y ↦ estBilin hσ y (connDiff hσ hτ y (F k y) (F a y)) (F a y) := by
        funext y; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [hsum_f, mvfderiv_apply_eq_mfderiv_apply, hHsm.mfderiv]
      change (-2 : ℝ) • (∑ a, mvfderiv 𝓘(ℝ, E)
        (fun y ↦ estBilin hσ y (connDiff hσ hτ y (F k y) (F a y)) (F a y)) x) (b k) = _
      rw [sum_apply, smul_eq_mul]
    have hdiff_pt (k a) :
        mvfderiv 𝓘(ℝ, E)
            (fun y ↦ estBilin hσ y (connDiff hσ hτ y (F k y) (F a y)) (F a y)) x (b k) =
          estBilin hσ x (derivConnDiff hσ hτ x (b k) (b k) (b a)) (b a) -
          estBilin hσ x (connDiff hσ hτ x (connDiff hσ hτ x (b k) (b a)) (b k)) (b a) -
          estBilin hσ x (connDiff hσ hτ x (b k) (b a)) (connDiff hσ hτ x (b k) (b a)) := by
      let S : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ connDiff hσ hτ y (F k y) (F a y)
      have hS_md := (contMDiff_connDiff_apply hσ hτ (hF_sm k) (hF_sm a)).mdifferentiableAt (x := x)
        (by simp)
      have hFa_md := (hF_sm a).mdifferentiableAt (x := x) (by simp)
      have hinner_d : mvfderiv 𝓘(ℝ, E) (fun y ↦ estBilin hσ y (S y) (F a y)) x (b k) =
          estBilin hσ x (leviCivitaOfKahler hσ S x (b k)) (b a) +
          estBilin hσ x (S x) (leviCivitaOfKahler hσ (F a) x (b k)) := by
        let _ := estRB hσ; let _ := estCMDRB hσ
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        have hm := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).mvfderiv_inner_eq
          (FiberBundle.extend E (b k)) hS_md hFa_md
        simp only [FiberBundle.extend_apply_self, hFx a] at hm
        change mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪S y, F a y⟫) x (b k) =
          ⟪leviCivitaConnection 𝓘(ℝ, E) M S x (b k), b a⟫ +
            ⟪S x, leviCivitaConnection 𝓘(ℝ, E) M (F a) x (b k)⟫
        simpa only [S, hFx a] using hm
      have hSx : S x = connDiff hσ hτ x (b k) (b a) := by simp only [S, hFx k, hFx a]
      have hSσ : leviCivitaOfKahler hσ S x (b k) =
          derivConnDiff hσ hτ x (b k) (b k) (b a) -
            connDiff hσ hτ x (connDiff hσ hτ x (b k) (b a)) (b k) := by
        have h1 := connDiff_apply_section hσ hτ hS_md (b k)
        have h2 := derivConnDiff_apply hσ hτ (hF_sm k) (hF_sm a) x (b k)
        have hpk : leviCivitaOfKahler hτ (F k) x (b k) = 0 := hpar k (b k)
        have hpa : leviCivitaOfKahler hτ (F a) x (b k) = 0 := hpar a (b k)
        rw [hFx k, hFx a, hpk, hpa, map_zero, zero_apply, map_zero, sub_zero, sub_zero] at h2
        rw [hFx k, hFx a] at h1
        calc leviCivitaOfKahler hσ S x (b k)
            = leviCivitaOfKahler hτ S x (b k) -
                (leviCivitaOfKahler hτ S x (b k) - leviCivitaOfKahler hσ S x (b k)) := by abel
          _ = _ := by rw [← h1, ← h2]
      have hFaσ : leviCivitaOfKahler hσ (F a) x (b k) = -connDiff hσ hτ x (b k) (b a) := by
        have h1 := connDiff_apply_section hσ hτ hFa_md (b k)
        have hpa : leviCivitaOfKahler hτ (F a) x (b k) = 0 := hpar a (b k)
        rw [hFx a, hpa, zero_sub] at h1
        rw [connDiff_comm hσ hτ x (b k) (b a), h1, neg_neg]
      rw [hinner_d, hSσ, hFaσ, hSx, map_sub, sub_apply, map_neg]; ring
    simp_rw [hterm_lap, hdiff_pt, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ k, ∑ a, estBilin hσ x (derivConnDiff hσ hτ x (b k) (b k) (b a)) (b a) =
        -ricciTrace hσ hτ x + curvatureTrace hσ hτ x := by
      rw [Finset.sum_comm]
      have hrow (a) : ∑ k, estBilin hσ x (derivConnDiff hσ hτ x (b k) (b k) (b a)) (b a) =
          ∑ k, estBilin hσ x
            ((leviCivitaOfKahler hτ).curvatureTensor x (b k) (b a) (b k)) (b a) -
          ∑ k, estBilin hσ x
            ((leviCivitaOfKahler hσ).curvatureTensor x (b k) (b a) (b k)) (b a) := by
        rw [← sum_apply, ← map_sum]
        have hs := sum_derivConnDiff_eq_sum_curvatureTensor_sub hσ hτ x b' (b a)
        change estBilin hσ x (∑ k, derivConnDiff hσ hτ x (b' k) (b' k) (b a)) (b a) = _
        rw [hs, map_sum, sum_apply]; simp_rw [map_sub, sub_apply]; rw [Finset.sum_sub_distrib]; rfl
      simp_rw [hrow, Finset.sum_sub_distrib, estBilin_apply]
      rw [Finset.sum_comm (f := fun a k ↦ hσ.toContMDiffRiemannianMetric.inner x
            ((leviCivitaOfKahler hτ).curvatureTensor x (b k) (b a) (b k)) (b a)),
        Finset.sum_comm (f := fun a k ↦ hσ.toContMDiffRiemannianMetric.inner x
            ((leviCivitaOfKahler hσ).curvatureTensor x (b k) (b a) (b k)) (b a))]
      have hRτ := ricciTrace_eq_neg_sum_curvature hσ hτ x b'
      have hRσ := curvatureTrace_eq_neg_sum hσ hτ x b'
      change (∑ k, ∑ a, hσ.toContMDiffRiemannianMetric.inner x
          ((leviCivitaOfKahler hτ).curvatureTensor x (b' k) (b' a) (b' k)) (b' a)) -
        (∑ k, ∑ a, hσ.toContMDiffRiemannianMetric.inner x
          ((leviCivitaOfKahler hσ).curvatureTensor x (b' k) (b' a) (b' k)) (b' a)) = _
      linarith
    have h2 : ∑ k, ∑ a, estBilin hσ x
        (connDiff hσ hτ x (connDiff hσ hτ x (b k) (b a)) (b k)) (b a) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← sum_apply, ← map_sum]
      have h0 : ∑ k, connDiff hσ hτ x (connDiff hσ hτ x (b k) (b a)) (b k) = 0 := by
        have heq (k) : connDiff hσ hτ x (connDiff hσ hτ x (b k) (b a)) (b k) =
            connDiff hσ hτ x (b' k) (connDiff hσ hτ x (b' k) (b a)) := connDiff_comm hσ hτ x _ (b k)
        simp_rw [heq]; exact sum_connDiff_connDiff_eq_zero hσ hτ x b' (b a)
      rw [h0, map_zero, zero_apply]
    have h3 : ∑ k, ∑ a, estBilin hσ x (connDiff hσ hτ x (b k) (b a))
        (connDiff hσ hτ x (b k) (b a)) = connDiffNormSq hσ hτ x := by
      simp_rw [estBilin_apply]; exact (connDiffNormSq_eq_sum hσ hτ x b').symm
    rw [h1, h2, h3]; ring

/-- **Kähler Cauchy–Schwarz inequality**:
`‖∇^τ (tr_{g_τ} g_σ)‖²_{g_τ} ≤ 2 (tr_{g_τ} g_σ) ‖T‖²_{g_τ, g_σ}`. -/
theorem norm_sq_kahlerGradient_kahlerMetricTrace_le {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ‖Manifold.mgradient 𝓘(ℝ, E) ((kahlerMetricTrace hσ hτ) ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)‖ ^ 2 ≤
      2 * kahlerMetricTrace hσ hτ x * connDiffNormSq hσ hτ x := by
  intro _
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hτ rfl x
  let n := Module.finrank ℂ E; let T := connDiff hσ hτ x
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  let d : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') := unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d := unitaryRealBasis_orthonormal_kahlerSpace hτ x hc00 hc11 hc01
  let ob := d.toOrthonormalBasis hortho
  have hcoe (p : Fin (2 * n)) : (ob p : TangentSpace 𝓘(ℝ, E) x) = unitaryRealBasis c p :=
    congrFun (d.coe_toOrthonormalBasis hortho) p
  have hJ_r (w : TangentSpace 𝓘(ℝ, E) x) (j : Fin n) :
      T w (Complex.I • c j) = SmoothAlmostComplexStructure.ofComplexManifold E M x (T w (c j)) := by
    let cj : TangentSpace 𝓘(ℝ, E) x := c j
    have h := connDiff_apply_J_right hσ hτ x w cj
    rwa [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  have hJ_l (k j : Fin n) :
      T (Complex.I • c k) (c j) =
        SmoothAlmostComplexStructure.ofComplexManifold E M x (T (c k) (c j)) := by
    let ck : TangentSpace 𝓘(ℝ, E) x := c k; let cj : TangentSpace 𝓘(ℝ, E) x := c j
    have h := connDiff_apply_J_left hσ hτ x ck cj
    rwa [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  have hdf (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x w =
        -4 * ∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (T w (c j)) (c j) := by
    rw [mvfderiv_kahlerMetricTrace_eq hσ hτ x ob w, ← Equiv.sum_comp (complexRealIndexEquiv n),
      Fintype.sum_prod_type]
    have hpair (j : Fin n) :
        ∑ q : Fin 2, hσ.toContMDiffRiemannianMetric.inner x
            (T w (ob (complexRealIndexEquiv n (j, q)))) (ob (complexRealIndexEquiv n (j, q))) =
          2 * hσ.toContMDiffRiemannianMetric.inner x (T w (c j)) (c j) := by
      rw [Fin.sum_univ_two, hcoe, hcoe, unitaryRealBasis_eval_zero, unitaryRealBasis_eval_one,
        hJ_r w j]
      let cj : TangentSpace 𝓘(ℝ, E) x := c j
      have hIcj : (Complex.I • c j : TangentSpace 𝓘(ℝ, E) x) =
          SmoothAlmostComplexStructure.ofComplexManifold E M x cj :=
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x (c j)).symm
      rw [hIcj, kahlerMetric_inner_J_J hσ x (T w cj) cj]; ring
    have hsum : ∑ j : Fin n, ∑ q : Fin 2, hσ.toContMDiffRiemannianMetric.inner x
          (T w (ob (complexRealIndexEquiv n (j, q)))) (ob (complexRealIndexEquiv n (j, q))) =
        2 * ∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (T w (c j)) (c j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hpair j
    rw [hsum]; ring
  have hT4 : connDiffNormSq hσ hτ x =
      4 * ∑ k : Fin n, ∑ j : Fin n,
        hσ.toContMDiffRiemannianMetric.inner x (T (c k) (c j)) (T (c k) (c j)) := by
    rw [connDiffNormSq_eq_sum hσ hτ x ob, ← Equiv.sum_comp (complexRealIndexEquiv n),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two, Finset.mul_sum]
    have hinner_pair (u : TangentSpace 𝓘(ℝ, E) x) :
        ∑ p : Fin (2 * n), hσ.toContMDiffRiemannianMetric.inner x (T u (ob p)) (T u (ob p)) =
          2 * ∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (T u (c j)) (T u (c j)) := by
      rw [← Equiv.sum_comp (complexRealIndexEquiv n), Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_two, hcoe, hcoe, unitaryRealBasis_eval_zero, unitaryRealBasis_eval_one,
        hJ_r u j, kahlerMetric_inner_J_J hσ x]; ring
    rw [hcoe, hcoe, unitaryRealBasis_eval_zero, unitaryRealBasis_eval_one,
      hinner_pair (c k), hinner_pair (Complex.I • c k)]
    have hJl (j : Fin n) :
        hσ.toContMDiffRiemannianMetric.inner x (T (Complex.I • c k) (c j))
            (T (Complex.I • c k) (c j)) =
          hσ.toContMDiffRiemannianMetric.inner x (T (c k) (c j)) (T (c k) (c j)) := by
      rw [hJ_l k j, kahlerMetric_inner_J_J hσ x]
    simp_rw [hJl, ← Finset.mul_sum]; ring
  have hbound_k (k : Fin n) :
      mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x (c k) ^ 2 +
        mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x (Complex.I • c k) ^ 2 ≤
        16 * (∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (T (c k) (c j)) (T (c k) (c j))) *
          (∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (c j) (c j)) := by
    let a (j : Fin n) := hσ.toContMDiffRiemannianMetric.inner x (T (c k) (c j)) (c j)
    let b' (j : Fin n) := hσ.toContMDiffRiemannianMetric.inner x (T (c k) (c j)) (Complex.I • c j)
    have hre : mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x (c k) = -4 * ∑ j, a j := hdf (c k)
    have him : mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x (Complex.I • c k) = 4 * ∑ j, b' j := by
      rw [hdf (Complex.I • c k)]
      have hpt (j : Fin n) :
          hσ.toContMDiffRiemannianMetric.inner x (T (Complex.I • c k) (c j)) (c j) = -b' j := by
        let ck : TangentSpace 𝓘(ℝ, E) x := c k; let cj : TangentSpace 𝓘(ℝ, E) x := c j
        have h1 : T (Complex.I • c k) cj =
            SmoothAlmostComplexStructure.ofComplexManifold E M x (T ck cj) := hJ_l k j
        change hσ.toContMDiffRiemannianMetric.inner x (T (Complex.I • c k) cj) cj = -b' j
        rw [h1, kahlerMetric_inner_J_left hσ x (T ck cj) cj,
          SmoothAlmostComplexStructure.ofComplexManifold_apply]
      simp_rw [hpt, Finset.sum_neg_distrib]; ring
    let z (j : Fin n) : ℂ := ⟨a j, b' j⟩
    have hz_sum : (∑ j, a j) ^ 2 + (∑ j, b' j) ^ 2 = ‖∑ j, z j‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]; simp [z, sq]
    let tnorm (j : Fin n) := Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x
      (T (c k) (c j)) (T (c k) (c j)))
    let cnorm (j : Fin n) := Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x (c j) (c j))
    have hn1 (j : Fin n) : tnorm j ^ 2 =
        hσ.toContMDiffRiemannianMetric.inner x (T (c k) (c j)) (T (c k) (c j)) :=
      Real.sq_sqrt (est_inner_self_nonneg hσ x _)
    have hn2 (j : Fin n) : cnorm j ^ 2 = hσ.toContMDiffRiemannianMetric.inner x (c j) (c j) :=
      Real.sq_sqrt (est_inner_self_nonneg hσ x _)
    have hz_pt (j : Fin n) : ‖z j‖ ≤ tnorm j * cnorm j := by
      have hsq : ‖z j‖ ^ 2 ≤ (tnorm j * cnorm j) ^ 2 := by
        let cj : TangentSpace 𝓘(ℝ, E) x := c j
        have hcs := inner_sq_add_inner_J_sq_le hσ x (T (c k) cj) cj
        rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hcs
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, hn1 j, hn2 j]
        simpa only [z, sq] using hcs
      have h1 : 0 ≤ ‖z j‖ := norm_nonneg _
      have h2 : 0 ≤ tnorm j * cnorm j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hsq_le : ‖∑ j, z j‖ ^ 2 ≤ (∑ j, tnorm j ^ 2) * (∑ j, cnorm j ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hz_pt j)) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    simp_rw [hn1, hn2] at hsq_le; rw [hre, him]; nlinarith [hz_sum, hsq_le]
  rw [norm_sq_kahlerGradient_eq_sum hτ (kahlerMetricTrace hσ hτ) x hc00 hc11 hc01,
    kahlerMetricTrace_eq_two_mul_sum_unitary hσ hτ x hc00 hc11 hc01, hT4]
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hbound_k k
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_le; linarith

/-- **Log-trace differential inequality**:
`(2 * ricciTrace - 2 * curvatureTrace) / tr_{g_τ} g_σ ≤ Δ_{g_τ} (log (tr_{g_τ} g_σ))`. -/
theorem kahlerLaplacian_log_kahlerMetricTrace_ge [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (hpos : 0 < Module.finrank ℂ E) (x : M) :
    (2 * ricciTrace hσ hτ x - 2 * curvatureTrace hσ hτ x) / kahlerMetricTrace hσ hτ x ≤
      kahlerLaplacian hτ (fun y ↦ Real.log (kahlerMetricTrace hσ hτ y)) x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hτ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  have hu_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
      ((kahlerMetricTrace hσ hτ) ∘ WithMetric.ofWithMetric : KahlerSpace hτ → ℝ) :=
    ((contMDiff_kahlerMetricTrace hσ hτ).comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)
  have hu_pos (y : M) : 0 < kahlerMetricTrace hσ hτ y := kahlerMetricTrace_pos hσ hτ hpos y
  have hlog : kahlerLaplacian hτ (fun y ↦ Real.log (kahlerMetricTrace hσ hτ y)) x =
      kahlerLaplacian hτ (kahlerMetricTrace hσ hτ) x / kahlerMetricTrace hσ hτ x -
        ‖Manifold.mgradient 𝓘(ℝ, E) ((kahlerMetricTrace hσ hτ) ∘ WithMetric.ofWithMetric) x'‖ ^ 2 /
          kahlerMetricTrace hσ hτ x ^ 2 :=
    Manifold.laplaceBeltrami_log 𝓘(ℝ, E) hu_sm (fun y ↦ (hu_pos y.ofWithMetric).ne') x'
  have hboch := kahlerLaplacian_kahlerMetricTrace_eq hσ hτ x
  have hcs :
      ‖Manifold.mgradient 𝓘(ℝ, E) ((kahlerMetricTrace hσ hτ) ∘ WithMetric.ofWithMetric) x'‖ ^ 2 ≤
      2 * kahlerMetricTrace hσ hτ x * connDiffNormSq hσ hτ x :=
    norm_sq_kahlerGradient_kahlerMetricTrace_le hσ hτ x
  have hdiv :
      ‖Manifold.mgradient 𝓘(ℝ, E) ((kahlerMetricTrace hσ hτ) ∘ WithMetric.ofWithMetric) x'‖ ^ 2 /
        kahlerMetricTrace hσ hτ x ^ 2 ≤
      (2 * connDiffNormSq hσ hτ x) / kahlerMetricTrace hσ hτ x := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (hu_pos x)) (hu_pos x)]; nlinarith [hcs, hu_pos x]
  rw [hlog, hboch]
  have halg : (2 * connDiffNormSq hσ hτ x + 2 * ricciTrace hσ hτ x - 2 * curvatureTrace hσ hτ x) /
        kahlerMetricTrace hσ hτ x =
      (2 * connDiffNormSq hσ hτ x) / kahlerMetricTrace hσ hτ x +
        (2 * ricciTrace hσ hτ x - 2 * curvatureTrace hσ hτ x) / kahlerMetricTrace hσ hτ x := by ring
  rw [halg]; linarith

end BochnerIdentity

/-! ### Part 2: Curvature bound of fixed metric `σ` and Chern–Lu `C²` a priori estimate -/

section ChernLuEstimate

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Fixed-metric curvature bound**: on compact Hausdorff `M`, there exists `B ≥ 0` depending
only on `(M, σ)` such that `curvatureTrace hσ hτ x ≤ B * (kahlerMetricTrace hσ hτ x)²`. -/
theorem exists_curvatureTrace_le_mul_sq [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : SmoothTwoForm 𝓘(ℝ, E) M) (hτ : τ.IsKahler E) (x : M),
      curvatureTrace hσ hτ x ≤ B * kahlerMetricTrace hσ hτ x ^ 2 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hσ
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd_pos
  · refine ⟨0, le_rfl, fun τ hτ x ↦ ?_⟩
    have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
    have h0 : curvatureTrace hσ hτ x = 0 := by
      rw [curvatureTrace_eq_sum hσ hτ x b]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      let bk : TangentSpace 𝓘(ℝ, E) x := b k
      have hbk : bk = 0 := Subsingleton.elim (α := E) bk 0
      let _ := estRB hσ; change hσ.toContMDiffRiemannianMetric.inner x bk _ = 0
      rw [hbk, ← estRB_inner hσ]; exact inner_zero_left _
    rw [h0, zero_mul]
  · have hloc (x₀ : M) : ∃ (V : Set M) (B₀ : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 ≤ B₀ ∧
        ∀ y ∈ V, ∀ u v : TangentSpace 𝓘(ℝ, E) y,
          hσ.toContMDiffRiemannianMetric.inner y u
              ((leviCivitaOfKahler hσ).curvatureTensor y u v v) ≤
            B₀ * hσ.toContMDiffRiemannianMetric.inner y u u *
              hσ.toContMDiffRiemannianMetric.inner y v v := by
      set d := Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x₀)
      have hd_eq : d = Module.finrank ℝ E := TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x₀
      have : Nonempty (Fin d) := ⟨⟨0, hd_eq.symm ▸ hd_pos⟩⟩
      let b₀ : let _ := estRB hσ; OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
        let _ := estRB hσ; stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x₀)
      obtain ⟨F, U, hU, hF_sm, hF_ortho, -, -⟩ :=
        exists_smooth_parallel_orthonormalFrame hσ x₀ b₀
      let cov := leviCivitaOfKahler hσ
      let gfun (y : M) : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        hσ.toContMDiffRiemannianMetric.inner y (F l y)
          (cov.curvatureOperator (F i) (F j) (F k) y) ^ 2
      have hg_cont : Continuous gfun := by
        let J := SmoothAlmostComplexStructure.ofComplexManifold E M
        have hcurv (i j k : Fin d) := cov.contMDiff_curvatureOperator (hF_sm i) (hF_sm j) (hF_sm k)
        have hg_eq : gfun = fun y ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (σ.eval₂ y (F l y) (J y (cov.curvatureOperator (F i) (F j) (F k) y))) ^ 2 := by
          funext y
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hσ.toContMDiffRiemannianMetric_inner]
        have hg_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ gfun := by
          rw [hg_eq]
          exact ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ContMDiff.sum fun k _ ↦
            ContMDiff.sum fun l _ ↦
              (σ.contMDiff_apply (hF_sm l)
                (J.toEndomorphism.contMDiff.clm_bundle_apply (hcurv i j k))).pow 2
        exact hg_sm.continuous
      let _ := estRB hσ; let _ := estCMDRB hσ
      let V := interior U ∩ {y | gfun y < gfun x₀ + 1}
      have hV_open : IsOpen V := isOpen_interior.inter (isOpen_lt hg_cont continuous_const)
      have hxV : x₀ ∈ V :=
        ⟨mem_interior_iff_mem_nhds.mpr hU, show gfun x₀ < gfun x₀ + 1 by linarith⟩
      have hg_nn : 0 ≤ gfun x₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine ⟨V, Real.sqrt (gfun x₀ + 1), hV_open, hxV, Real.sqrt_nonneg _, fun y hy u v ↦ ?_⟩
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        rw [Fintype.card_fin, hd_eq]; exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
      let byB := basisOfOrthonormalOfCardEqFinrank (hF_ortho y (interior_subset hy.1)) hcard
      have hbyB_eq : ⇑byB = fun i ↦ F i y := funext fun i ↦ by simp [byB]
      let byM := byB.toOrthonormalBasis (hbyB_eq.symm ▸ hF_ortho y (interior_subset hy.1))
      have hby (i : Fin d) : byM i = F i y := by
        rw [Module.Basis.coe_toOrthonormalBasis]; exact congrFun hbyB_eq i
      have hparse (w : TangentSpace 𝓘(ℝ, E) y) : ∑ i : Fin d, ⟪F i y, w⟫ ^ 2 = ⟪w, w⟫ := by
        have hp := byM.sum_sq_norm_inner_right w
        simp only [hby, Real.norm_eq_abs, sq_abs] at hp; rw [hp, real_inner_self_eq_norm_sq]
      have hexp : ⟪u, cov.curvatureTensor y u v v⟫ =
          ∑ p : Fin d × Fin d × Fin d × Fin d,
            (⟪F p.2.2.2 y, u⟫ * ⟪F p.1 y, u⟫ * ⟪F p.2.1 y, v⟫ * ⟪F p.2.2.1 y, v⟫) *
              ⟪F p.2.2.2 y, cov.curvatureOperator (F p.1) (F p.2.1) (F p.2.2.1) y⟫ := by
        have hrepr (w : TangentSpace 𝓘(ℝ, E) y) : ∑ i, ⟪F i y, w⟫ • F i y = w :=
          (Finset.sum_congr rfl fun i _ ↦ by rw [← hby i]).trans (byM.sum_repr' w)
        have h1 : ⟪u, cov.curvatureTensor y u v v⟫ =
            ⟪∑ l, ⟪F l y, u⟫ • F l y,
              cov.curvatureTensor y (∑ i, ⟪F i y, u⟫ • F i y)
                (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, v⟫ • F k y)⟫ := by
          rw [hrepr u, hrepr v]
        rw [h1, sum_inner]
        have hinner (l : Fin d) :
            ⟪⟪F l y, u⟫ • F l y,
              cov.curvatureTensor y (∑ i, ⟪F i y, u⟫ • F i y)
                (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, v⟫ • F k y)⟫ =
              ∑ i, ∑ j, ∑ k, (⟪F l y, u⟫ * ⟪F i y, u⟫ * ⟪F j y, v⟫ * ⟪F k y, v⟫) *
                ⟪F l y, cov.curvatureOperator (F i) (F j) (F k) y⟫ := by
          have hkji : ⟪⟪F l y, u⟫ • F l y,
              cov.curvatureTensor y (∑ i, ⟪F i y, u⟫ • F i y)
                (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, v⟫ • F k y)⟫ =
              ∑ k, ∑ j, ∑ i, (⟪F l y, u⟫ * ⟪F i y, u⟫ * ⟪F j y, v⟫ * ⟪F k y, v⟫) *
                ⟪F l y, cov.curvatureOperator (F i) (F j) (F k) y⟫ := by
            rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, real_inner_smul_right, map_sum, LinearMap.sum_apply, inner_sum,
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, map_sum, LinearMap.sum_apply,
              LinearMap.sum_apply, inner_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_right,
              cov.curvatureTensor_apply y (hF_sm i) (hF_sm j) (hF_sm k)]; ring
          rw [hkji, Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        simp_rw [hinner]; simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin d × Fin d × Fin d × Fin d ↦
          ⟪F p.2.2.2 y, u⟫ * ⟪F p.1 y, u⟫ * ⟪F p.2.1 y, v⟫ * ⟪F p.2.2.1 y, v⟫)
        (fun p : Fin d × Fin d × Fin d × Fin d ↦
          ⟪F p.2.2.2 y, cov.curvatureOperator (F p.1) (F p.2.1) (F p.2.2.1) y⟫)
      rw [← hexp] at hcs
      have hcoeff : ∑ p : Fin d × Fin d × Fin d × Fin d,
            (⟪F p.2.2.2 y, u⟫ * ⟪F p.1 y, u⟫ * ⟪F p.2.1 y, v⟫ * ⟪F p.2.2.1 y, v⟫) ^ 2 =
          ⟪u, u⟫ ^ 2 * ⟪v, v⟫ ^ 2 := by
        simp only [Fintype.sum_prod_type, mul_pow]
        have hs1 (i j k : Fin d) :
            ∑ l : Fin d, ⟪F l y, u⟫ ^ 2 * ⟪F i y, u⟫ ^ 2 * ⟪F j y, v⟫ ^ 2 * ⟪F k y, v⟫ ^ 2 =
              (⟪u, u⟫ * ⟪F i y, u⟫ ^ 2 * ⟪F j y, v⟫ ^ 2) * ⟪F k y, v⟫ ^ 2 := by
          simp_rw [← Finset.sum_mul, hparse]
        have hs2 (i j : Fin d) :
            ∑ k : Fin d, (⟪u, u⟫ * ⟪F i y, u⟫ ^ 2 * ⟪F j y, v⟫ ^ 2) * ⟪F k y, v⟫ ^ 2 =
              (⟪u, u⟫ * ⟪F i y, u⟫ ^ 2) * ⟪F j y, v⟫ ^ 2 * ⟪v, v⟫ := by
          rw [← Finset.mul_sum, hparse]
        have hs3 (i : Fin d) :
            ∑ j : Fin d, (⟪u, u⟫ * ⟪F i y, u⟫ ^ 2) * ⟪F j y, v⟫ ^ 2 * ⟪v, v⟫ =
              (⟪u, u⟫ * ⟪v, v⟫ ^ 2) * ⟪F i y, u⟫ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hparse]; ring
        simp_rw [hs1, hs2, hs3, ← Finset.mul_sum, hparse]; ring
      have hg_eq : ∑ p : Fin d × Fin d × Fin d × Fin d,
            ⟪F p.2.2.2 y, cov.curvatureOperator (F p.1) (F p.2.1) (F p.2.2.1) y⟫ ^ 2 = gfun y := by
        simp only [Fintype.sum_prod_type, gfun, estRB_inner hσ]
      rw [hcoeff, hg_eq] at hcs
      have hle_sq : ⟪u, cov.curvatureTensor y u v v⟫ ^ 2 ≤
          (Real.sqrt (gfun x₀ + 1) * ⟪u, u⟫ * ⟪v, v⟫) ^ 2 := by
        have hsq : Real.sqrt (gfun x₀ + 1) ^ 2 = gfun x₀ + 1 := Real.sq_sqrt (by linarith)
        calc ⟪u, cov.curvatureTensor y u v v⟫ ^ 2
            ≤ (⟪u, u⟫ ^ 2 * ⟪v, v⟫ ^ 2) * gfun y := hcs
          _ ≤ (⟪u, u⟫ ^ 2 * ⟪v, v⟫ ^ 2) * (gfun x₀ + 1) :=
              mul_le_mul_of_nonneg_left (le_of_lt hy.2) (by positivity)
          _ = (Real.sqrt (gfun x₀ + 1) * ⟪u, u⟫ * ⟪v, v⟫) ^ 2 := by rw [mul_pow, mul_pow, hsq]; ring
      have hrhs_nn : 0 ≤ Real.sqrt (gfun x₀ + 1) * ⟪u, u⟫ * ⟪v, v⟫ :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) real_inner_self_nonneg) real_inner_self_nonneg
      rw [← estRB_inner hσ, ← estRB_inner hσ, ← estRB_inner hσ]
      nlinarith [sq_nonneg (⟪u, cov.curvatureTensor y u v v⟫ -
        Real.sqrt (gfun x₀ + 1) * ⟪u, u⟫ * ⟪v, v⟫)]
    choose V B₀ hV_open hxV hB₀_nn hB₀_le using hloc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦
      mem_iUnion.mpr ⟨x, hxV x⟩
    have hB_claim (B : ℝ) (hB_ge_all : ∀ x₀ ∈ s, B₀ x₀ ≤ B) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
        (hτ : τ.IsKahler E) (x : M) :
        curvatureTrace hσ hτ x ≤ B * kahlerMetricTrace hσ hτ x ^ 2 := by
      obtain ⟨x₀, hx₀s, hxV₀⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
      rw [curvatureTrace_eq_sum hσ hτ x b, kahlerMetricTrace_eq_sum hσ hτ x b, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
      exact (hB₀_le x₀ x hxV₀ (b k) (b a)).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hB_ge_all x₀ hx₀s)
          (mul_nonneg (est_inner_self_nonneg hσ x _) (est_inner_self_nonneg hσ x _)))
    exact ⟨∑ x₀ ∈ s, B₀ x₀, Finset.sum_nonneg fun x₀ _ ↦ hB₀_nn x₀,
      hB_claim _ fun x₀ hx₀ ↦ Finset.single_le_sum (fun y₀ _ ↦ hB₀_nn y₀) hx₀⟩

/-- **Chern–Lu trace upper bound** via the maximum principle applied to
`Q = log(tr_{g_τ} g_σ) - (2 B + 1) φ`. -/
theorem chernLu_trace_le_of_curvatureBound [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E)
    {B M_min M_max : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x, curvatureTrace hσ hτ x ≤ B * kahlerMetricTrace hσ hτ x ^ 2)
    (hRic : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), 0 ≤ hτ.ricciTensor x v v)
    (hφ : ∀ x, M_min ≤ φ x ∧ φ x ≤ M_max) :
    ∀ x, kahlerMetricTrace hσ hτ x ≤
      2 * (n : ℝ) * (2 * B + 1) * Real.exp ((2 * B + 1) * (M_max - M_min)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · intro x; obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hτ hn x
    rw [kahlerMetricTrace_eq_two_mul_sum_unitary hσ hτ x hc00 hc11 hc01]; simp
  · have hdim_pos : 0 < Module.finrank ℂ E := hn.symm ▸ hn_pos
    let A : ℝ := 2 * B + 1; have hA_pos : 0 < A := by dsimp only [A]; linarith
    let u : M → ℝ := kahlerMetricTrace hσ hτ
    have hu_sm := contMDiff_kahlerMetricTrace hσ hτ
    have hu_pos (x : M) : 0 < u x := kahlerMetricTrace_pos hσ hτ hdim_pos x
    have hlog2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun z ↦ Real.log (u z)) := fun z ↦
      (Real.contDiffAt_log.mpr (hu_pos z).ne').contMDiffAt.comp z ((hu_sm.of_le (by simp)) z)
    have hneg2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun z ↦ -φ z) := (φ.contMDiff.of_le (by simp)).neg
    let Q : M → ℝ := fun y ↦ Real.log (u y) + A * (-φ y)
    have hQ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 Q := hlog2.add (contMDiff_const.mul hneg2)
    intro y
    obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn ⟨y, mem_univ y⟩
      hQ_sm.continuous.continuousOn
    let _ := estRB hτ; let _ := estCMDRB hτ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hmax : Manifold.laplaceBeltrami 𝓘(ℝ, E) Q x₀ ≤ 0 :=
      Manifold.laplaceBeltrami_nonpos_of_isLocalMax hQ_sm.contMDiffAt
        (hx₀_max.isLocalMax Filter.univ_mem)
    have hQ_lap : Manifold.laplaceBeltrami 𝓘(ℝ, E) Q x₀ =
        kahlerLaplacian hτ (fun z ↦ Real.log (u z)) x₀ +
          A * kahlerLaplacian hτ (fun z ↦ -φ z) x₀ := by
      have hadd := Manifold.laplaceBeltrami_add 𝓘(ℝ, E) hlog2 (hneg2.const_smul A) x₀
      have hsm := Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) A hneg2 x₀
      rw [estLaplacian_eq_laplaceBeltrami hτ hlog2.contMDiffAt,
        estLaplacian_eq_laplaceBeltrami hτ hneg2.contMDiffAt]
      exact hadd.trans (by rw [hsm])
    have hlog_ge : -2 * B * u x₀ ≤ kahlerLaplacian hτ (fun z ↦ Real.log (u z)) x₀ := by
      have h1 := kahlerLaplacian_log_kahlerMetricTrace_ge hσ hτ hdim_pos x₀
      have hR : 0 ≤ ricciTrace hσ hτ x₀ := ricciTrace_nonneg hσ hτ x₀ (hRic x₀)
      have h2 : -2 * B * u x₀ ≤ (2 * ricciTrace hσ hτ x₀ - 2 * curvatureTrace hσ hτ x₀) / u x₀ := by
        rw [le_div_iff₀ (hu_pos x₀)]; have := hB x₀; nlinarith [hu_pos x₀]
      exact h2.trans h1
    have hpot := kahlerLaplacian_neg_potential_eq_kahlerMetricTrace_sub hσ hn φ hτ x₀
    have hu_x0 : u x₀ ≤ 2 * (n : ℝ) * A := by
      have hpos_le : kahlerLaplacian hτ (fun z ↦ Real.log (u z)) x₀ +
          A * kahlerLaplacian hτ (fun z ↦ -φ z) x₀ ≤ 0 := hQ_lap ▸ hmax
      rw [hpot] at hpos_le; dsimp only [A] at hpos_le ⊢; linarith [hlog_ge]
    have hQ_le : Q y ≤ Q x₀ := hx₀_max (mem_univ y)
    have hlog_le : Real.log (u y) ≤ Real.log (2 * (n : ℝ) * A) + A * (M_max - M_min) := by
      have hlog_x0 := Real.log_le_log (hu_pos x₀) hu_x0
      have hAmul := mul_le_mul_of_nonneg_left (show φ y - φ x₀ ≤ M_max - M_min by
        linarith [(hφ y).2, (hφ x₀).1]) hA_pos.le
      dsimp only [Q] at hQ_le; linarith
    have hpos_prod : 0 < 2 * (n : ℝ) * A := by positivity
    calc u y = Real.exp (Real.log (u y)) := (Real.exp_log (hu_pos y)).symm
      _ ≤ Real.exp (Real.log (2 * (n : ℝ) * A) + A * (M_max - M_min)) := Real.exp_le_exp.mpr hlog_le
      _ = 2 * (n : ℝ) * A * Real.exp (A * (M_max - M_min)) := by
          rw [Real.exp_add, Real.exp_log hpos_prod]

/-- Pointwise volume ratio formula in a simultaneous `τ`-unitary / `σ`-orthogonal complex basis:
`volumeRatioFun σ τ hn x = (∏ j, lam j)⁻¹`. -/
theorem volumeRatioFun_eq_inv_prod_eigenvalues {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M)
    {c : Module.Basis (Fin n) ℂ E} {lam : Fin n → ℝ}
    (hc00 : ∀ i j, τ.eval₂ x (c i) (c j) = 0)
    (hc11 : ∀ i j, τ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hc01 : ∀ i j, τ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0)
    (hs00 : ∀ i j, σ.eval₂ x (c i) (c j) = 0)
    (hs11 : ∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hs01 : ∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then lam i else 0) :
    volumeRatioFun σ τ hn x = (∏ j : Fin n, lam j)⁻¹ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b : Module.Basis (Fin (2 * n)) ℝ E := unitaryRealBasis c
  let bT : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := b
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let _ := o.fact_finrank_tangentSpace x
  have horient : bT.orientation = o.orientationAt x := unitaryRealBasis_orientation hn c x
  have hvol_τ : (τ.volumeForm n).1 x bT = 1 := by
    let _ := estRB hτ
    rw [volumeForm_eq_riemannianVolumeForm hτ hn x, riemannianVolumeForm_apply,
      (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram bT horient]
    have hgram : Matrix.gram ℝ bT = 1 := by
      ext p q; rw [Matrix.gram_apply, estRB_inner hτ]
      change hτ.toContMDiffRiemannianMetric.inner x (unitaryRealBasis c p)
        (unitaryRealBasis c q) = _
      simpa only [Matrix.one_apply] using
        simultaneousUnitaryBasis_inner hτ x hc00 hc11 (fun i j ↦ hc01 i j) p q
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  have hvol_σ : (σ.volumeForm n).1 x bT = ∏ j : Fin n, lam j := by
    let _ := estRB hσ
    rw [volumeForm_eq_riemannianVolumeForm hσ hn x, riemannianVolumeForm_apply,
      (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram bT horient]
    have hgram : Matrix.gram ℝ bT =
        Matrix.diagonal (fun p : Fin (2 * n) ↦ lam ⟨p.val / 2, by omega⟩) := by
      ext p q; rw [Matrix.gram_apply, estRB_inner hσ, Matrix.diagonal_apply]
      exact simultaneousUnitaryBasis_inner hσ x hs00 hs11 hs01 p q
    have hdet : (Matrix.gram ℝ bT).det = (∏ j : Fin n, lam j) ^ 2 := by
      rw [hgram, Matrix.det_diagonal, ← Equiv.prod_comp (complexRealIndexEquiv n),
        Fintype.prod_prod_type]
      have hterm (j : Fin n) :
          ∏ q : Fin 2, lam ⟨(complexRealIndexEquiv n (j, q)).val / 2, by omega⟩ = lam j ^ 2 := by
        rw [Fin.prod_univ_two]
        have h0 : (⟨(complexRealIndexEquiv n (j, 0)).val / 2, by omega⟩ : Fin n) = j := by
          ext; change (complexRealIndexEquiv n (j, 0)).val / 2 = j.val
          rw [complexRealIndexEquiv_apply_val]; simp
        have h1 : (⟨(complexRealIndexEquiv n (j, 1)).val / 2, by omega⟩ : Fin n) = j := by
          ext; change (complexRealIndexEquiv n (j, 1)).val / 2 = j.val
          rw [complexRealIndexEquiv_apply_val]; dsimp; omega
        rw [h0, h1, sq]
      simp_rw [hterm, Finset.prod_pow]
    have hlam_nn (j : Fin n) : 0 ≤ lam j := by
      let cj : TangentSpace 𝓘(ℝ, E) x := c j
      have hin : hσ.toContMDiffRiemannianMetric.inner x cj cj = lam j := by
        rw [hσ.toContMDiffRiemannianMetric_inner,
          SmoothAlmostComplexStructure.ofComplexManifold_apply]
        simpa only [↓reduceIte] using hs01 j j
      rw [← hin]; exact est_inner_self_nonneg hσ x cj
    rw [hdet, Real.sqrt_sq (Finset.prod_nonneg fun j _ ↦ hlam_nn j)]
  rw [volumeRatioFun_eq_div_basis hσ hn bT, hvol_τ, hvol_σ, one_div]

/-- Pointwise two-sided metric equivalence from upper bounds on `tr_{g_τ} g_σ` and `τ^n / σ^n`. -/
theorem metric_bounds_of_trace_and_volumeRatio {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (x : M) {K V_max : ℝ} (hK_pos : 0 < K) (hV_pos : 0 < V_max)
    (hK : kahlerMetricTrace hσ hτ x ≤ K) (hV : volumeRatioFun σ τ hn x ≤ V_max)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (2 / K) * hσ.toContMDiffRiemannianMetric.inner x v v ≤
        hτ.toContMDiffRiemannianMetric.inner x v v ∧
      hτ.toContMDiffRiemannianMetric.inner x v v ≤
        (V_max * (K / 2) ^ (n - 1)) * hσ.toContMDiffRiemannianMetric.inner x v v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨c, lam, hc00, hc11, hc01, hs00, hs11, hs01⟩ :=
    exists_simultaneousUnitaryBasis hτ hσ.invariant hn x
  have hlam_inner (j : Fin n) : hσ.toContMDiffRiemannianMetric.inner x (c j) (c j) = lam j := by
    let cj : TangentSpace 𝓘(ℝ, E) x := c j
    change hσ.toContMDiffRiemannianMetric.inner x cj cj = lam j
    rw [hσ.toContMDiffRiemannianMetric_inner, SmoothAlmostComplexStructure.ofComplexManifold_apply]
    simpa only [↓reduceIte] using hs01 j j
  have hlam_pos (j : Fin n) : 0 < lam j := by
    let _ := estRB hσ; let cj : TangentSpace 𝓘(ℝ, E) x := c j
    rw [← hlam_inner j]; change 0 < hσ.toContMDiffRiemannianMetric.inner x cj cj
    rw [← estRB_inner hσ]; exact real_inner_self_pos.mpr (c.ne_zero j)
  have hsum_lam : 2 * ∑ j : Fin n, lam j ≤ K := by
    have htr := kahlerMetricTrace_eq_two_mul_sum_unitary hσ hτ x hc00 hc11 hc01
    simp_rw [hlam_inner] at htr; linarith
  have hlam_le (j : Fin n) : lam j ≤ K / 2 := by
    have := Finset.single_le_sum (fun i _ ↦ (hlam_pos i).le) (Finset.mem_univ j); linarith
  have hprod_ge : V_max⁻¹ ≤ ∏ j : Fin n, lam j := by
    have hvr := volumeRatioFun_eq_inv_prod_eigenvalues hσ hτ hn x hc00 hc11 hc01 hs00 hs11 hs01
    have hprod_pos : 0 < ∏ j : Fin n, lam j := Finset.prod_pos fun j _ ↦ hlam_pos j
    rw [hvr] at hV; exact (inv_le_comm₀ hprod_pos hV_pos).mp hV
  have hlam_ge (j : Fin n) : 1 ≤ (V_max * (K / 2) ^ (n - 1)) * lam j := by
    have herase_le : ∏ i ∈ Finset.univ.erase j, lam i ≤ (K / 2) ^ (n - 1) := by
      have hcard : (Finset.univ.erase j).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      refine Finset.induction_on (Finset.univ.erase j) (by simp) fun i s his ih ↦ ?_
      rw [Finset.prod_insert his, Finset.card_insert_of_notMem his, pow_succ']
      exact mul_le_mul (hlam_le i) ih (Finset.prod_nonneg fun _ _ ↦ (hlam_pos _).le) (by positivity)
    have h1 : V_max⁻¹ ≤ lam j * (K / 2) ^ (n - 1) := by
      calc V_max⁻¹ ≤ ∏ i : Fin n, lam i := hprod_ge
        _ = lam j * ∏ i ∈ Finset.univ.erase j, lam i :=
            (Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ j)).symm
        _ ≤ lam j * (K / 2) ^ (n - 1) := mul_le_mul_of_nonneg_left herase_le (hlam_pos j).le
    have h2 := mul_le_mul_of_nonneg_left h1 hV_pos.le
    rw [mul_inv_cancel₀ hV_pos.ne'] at h2; linarith
  let b : Module.Basis (Fin (2 * n)) ℝ E := unitaryRealBasis c
  let bv (p : Fin (2 * n)) : TangentSpace 𝓘(ℝ, E) x := b p
  let a (p : Fin (2 * n)) : ℝ := b.repr v p
  have hv_exp : v = ∑ p : Fin (2 * n), a p • bv p := (b.sum_repr v).symm
  have hinner_τ (p q : Fin (2 * n)) :
      hτ.toContMDiffRiemannianMetric.inner x (bv p) (bv q) = if p = q then 1 else 0 :=
    simultaneousUnitaryBasis_inner hτ x hc00 hc11 (fun i j ↦ hc01 i j) p q
  have hinner_σ (p q : Fin (2 * n)) :
      hσ.toContMDiffRiemannianMetric.inner x (bv p) (bv q) =
        if p = q then lam ⟨p.val / 2, by omega⟩ else 0 :=
    simultaneousUnitaryBasis_inner hσ x hs00 hs11 hs01 p q
  have hgτ : hτ.toContMDiffRiemannianMetric.inner x v v = ∑ p : Fin (2 * n), a p ^ 2 := by
    let _ := estRB hτ; rw [← estRB_inner hτ]; conv_lhs => rw [hv_exp]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, estRB_inner hτ,
      hinner_τ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp only [hqp.symm, ↓reduceIte, mul_zero])
      (by simp)]; simp [sq]
  have hgσ : hσ.toContMDiffRiemannianMetric.inner x v v =
      ∑ p : Fin (2 * n), lam ⟨p.val / 2, by omega⟩ * a p ^ 2 := by
    let _ := estRB hσ; rw [← estRB_inner hσ]; conv_lhs => rw [hv_exp]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, estRB_inner hσ,
      hinner_σ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp only [hqp.symm, ↓reduceIte, mul_zero])
      (by simp)]; simp [sq]; ring
  rw [hgτ, hgσ, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun p _ ↦ ?_, Finset.sum_le_sum fun p _ ↦ ?_⟩
  · have hmul : (2 / K) * lam ⟨p.val / 2, by omega⟩ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hK_pos]; linarith [hlam_le ⟨p.val / 2, by omega⟩]
    nlinarith [sq_nonneg (a p)]
  · nlinarith [hlam_ge ⟨p.val / 2, by omega⟩, sq_nonneg (a p)]

/-- **Uniform Chern–Lu `C²` a priori estimate**: on compact Hausdorff `(M, σ)` there exist
constants `c₁ > 0`, `C₂ > 0`, `C₃ ≥ 0` depending only on `(M, σ, M_osc, V_max)` such that for
every Kähler potential `φ` with `osc φ ≤ M_osc`, `τ = σ + i∂∂̄ φ` Kähler with `Ric(τ) ≥ 0`, and
`τ^n / σ^n ≤ V_max`, we have `c₁ g_σ ≤ g_τ ≤ C₂ g_σ` and
`2 c₁ ‖T‖²_{g_τ} - C₃ ≤ Δ_{g_τ} (tr_{g_τ} g_σ)`. -/
theorem exists_chernLu_c2_constants [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (M_osc V_max : ℝ) (hV_pos : 0 < V_max) :
    ∃ (c₁ C₂ C₃ : ℝ), 0 < c₁ ∧ 0 < C₂ ∧ 0 ≤ C₃ ∧
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (M_min M_max : ℝ),
        M_max - M_min ≤ M_osc →
        (∀ x, M_min ≤ φ x ∧ φ x ≤ M_max) →
        ∀ (hτ : (σ.perturbedForm φ).IsKahler E),
          (∀ x (v : TangentSpace 𝓘(ℝ, E) x), 0 ≤ hτ.ricciTensor x v v) →
          (∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x ≤ V_max) →
          (∀ x (v : TangentSpace 𝓘(ℝ, E) x),
            c₁ * hσ.toContMDiffRiemannianMetric.inner x v v ≤
                hτ.toContMDiffRiemannianMetric.inner x v v ∧
              hτ.toContMDiffRiemannianMetric.inner x v v ≤
                C₂ * hσ.toContMDiffRiemannianMetric.inner x v v) ∧
          (∀ x, 2 * c₁ * connDiffTauNormSq hσ hτ x - C₃ ≤
            kahlerLaplacian hτ (kahlerMetricTrace hσ hτ) x) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, 1, 0, zero_lt_one, zero_lt_one, le_rfl, fun φ _ _ _ _ hτ _ _ ↦ ?_⟩
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hzero (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : v = 0 := Subsingleton.elim (α := E) v 0
    have htr0 : kahlerMetricTrace hσ hτ = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
      obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hτ hn x
      rw [kahlerMetricTrace_eq_two_mul_sum_unitary hσ hτ x hc00 hc11 hc01]; simp
    refine ⟨fun x v ↦ ?_, fun x ↦ ?_⟩
    · rw [hzero x v]
      have h1 : hσ.toContMDiffRiemannianMetric.inner x 0 0 = 0 := by
        let _ := estRB hσ; rw [← estRB_inner hσ]; exact inner_zero_left _
      have h2 : hτ.toContMDiffRiemannianMetric.inner x 0 0 = 0 := by
        let _ := estRB hτ; rw [← estRB_inner hτ]; exact inner_zero_left _
      rw [h1, h2]; constructor <;> linarith
    · let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
      have hT0 : connDiffTauNormSq hσ hτ x = 0 := by
        rw [connDiffTauNormSq_eq_sum hσ hτ x b]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        let w : TangentSpace 𝓘(ℝ, E) x := connDiff hσ hτ x (b i) (b j)
        change hτ.toContMDiffRiemannianMetric.inner x w w = 0
        rw [hzero x w]; let _ := estRB hτ; rw [← estRB_inner hτ]; exact inner_zero_left _
      have hlap0 : kahlerLaplacian hτ (kahlerMetricTrace hσ hτ) x = 0 := by
        let _ := estRB hτ; let _ := estCMDRB hτ
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        rw [htr0, estLaplacian_eq_laplaceBeltrami hτ contMDiffAt_const]
        exact Manifold.laplaceBeltrami_const 𝓘(ℝ, E) 0 x
      rw [hT0, hlap0]; linarith
  · obtain ⟨B, hB_nn, hB⟩ := exists_curvatureTrace_le_mul_sq hσ
    let A : ℝ := 2 * B + 1; have hA_pos : 0 < A := by dsimp only [A]; linarith
    let K : ℝ := 2 * (n : ℝ) * A * Real.exp (A * max M_osc 0)
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    let C₂ : ℝ := V_max * (K / 2) ^ (n - 1); have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
    let c₁ : ℝ := min (2 / K) C₂⁻¹
    have hc₁_pos : 0 < c₁ := lt_min (by positivity) (inv_pos.mpr hC₂_pos)
    let C₃ : ℝ := 2 * B * K ^ 2; have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
    refine ⟨c₁, C₂, C₃, hc₁_pos, hC₂_pos, hC₃_nn, fun φ M_min M_max hosc hφ hτ hRic hV ↦ ?_⟩
    have htr_le (x : M) : kahlerMetricTrace hσ hτ x ≤ K := by
      have h1 := chernLu_trace_le_of_curvatureBound hσ hn φ hτ hB_nn
        (fun y ↦ hB (σ.perturbedForm φ) hτ y) hRic hφ x
      have hexp : Real.exp (A * (M_max - M_min)) ≤ Real.exp (A * max M_osc 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hosc.trans (le_max_left _ _)) hA_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hmet (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
        (2 / K) * hσ.toContMDiffRiemannianMetric.inner x v v ≤
            hτ.toContMDiffRiemannianMetric.inner x v v ∧
          hτ.toContMDiffRiemannianMetric.inner x v v ≤
            C₂ * hσ.toContMDiffRiemannianMetric.inner x v v :=
      metric_bounds_of_trace_and_volumeRatio hσ hτ hn x hK_pos hV_pos (htr_le x) (hV x) v
    refine ⟨fun x v ↦ ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _)
      (est_inner_self_nonneg hσ x v)).trans (hmet x v).1, (hmet x v).2⟩, fun x ↦ ?_⟩
    have hboch := kahlerLaplacian_kahlerMetricTrace_eq hσ hτ x
    have hR : 0 ≤ ricciTrace hσ hτ x := ricciTrace_nonneg hσ hτ x (hRic x)
    have hcurv : curvatureTrace hσ hτ x ≤ B * K ^ 2 :=
      (hB (σ.perturbedForm φ) hτ x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (kahlerMetricTrace_nonneg hσ hτ x) (htr_le x) 2) hB_nn)
    have hT_le : c₁ * connDiffTauNormSq hσ hτ x ≤ connDiffNormSq hσ hτ x := by
      let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
      rw [connDiffTauNormSq_eq_sum hσ hτ x b, connDiffNormSq_eq_sum hσ hτ x b, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
      let w : TangentSpace 𝓘(ℝ, E) x := connDiff hσ hτ x (b a) (b c)
      have h1 : C₂⁻¹ * hτ.toContMDiffRiemannianMetric.inner x w w ≤
          hσ.toContMDiffRiemannianMetric.inner x w w := by
        rw [inv_mul_le_iff₀ hC₂_pos]; exact (hmet x w).2
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (est_inner_self_nonneg hτ x w)).trans h1
    dsimp only [C₃]; linarith

end ChernLuEstimate

end BandoMabuchi
end TauCeti

end
