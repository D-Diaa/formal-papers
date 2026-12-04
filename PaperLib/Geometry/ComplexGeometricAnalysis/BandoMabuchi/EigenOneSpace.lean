/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.FlowPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerLichnerowicz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# First Eigenspace `Λ₁(σ)` and Bifurcation Operator

This file establishes the finite-dimensional linear algebra and calculus of the first eigenspace
`Λ₁(σ) = {v ∈ C^∞(M, ℝ) | Δ_σ v + 2 v = 0}` on a compact connected Kähler–Einstein Fano manifold
`(M, σ)` with `Ric(σ) = σ`:

1. `eq_zero_of_isKillingField_jet_zero_kahler`: a Killing field on a compact connected Kähler
   manifold whose value and covariant derivative vanish at a single point vanishes identically.
2. `finiteDimensional_kahlerEigenOneSpace`: `Λ₁(σ)` is finite-dimensional over `ℝ`.
3. `integral_mul_mvfderiv_kahlerGradient_eq`: for `v ∈ Λ₁(σ₂)` and `φ₀ ∈ C^∞(M, ℝ)`,
   `∫_M v · (dφ₀)(∇_{σ₂} v) dV_{σ₂} = ∫_M (i∂∂̄ φ₀)(∇_{σ₂} v, J ∇_{σ₂} v) dV_{σ₂}`.
4. `bifurcationForm_self_pos` & `bifurcationMatrixEquiv`: when `σ₂ = σ₁ + i∂∂̄ φ₀` with `σ₁`
   Kähler and `σ₂` Kähler–Einstein (`Ric(σ₂) = σ₂`), the bifurcation bilinear form
   `B(v, w) = ∫_M (v - (1/2) dφ₀(∇_{σ₂} v)) w dV_{σ₂}` on `Λ₁(σ₂)` is strictly positive definite,
   hence its matrix in any basis is invertible.
5. `hasDerivAt_flowPotential_comp_symm_zero`: the derivative at `r = 0` of the pushed-forward
   flow potential `r ↦ (flowPotential φ₀ v r) ((halfGradFlow v r).symm x)` equals
   `v x - (1/2) (dφ₀)_x (∇_{σ₂} v x)`.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set Topology
open PaperLib.Geometry.Complex (IsKahlerEinstein isKahlerEinstein_iff_ricciTensor_eq)
open PaperLib.SmoothAlmostComplexStructure (IsRealHolomorphicField)
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section EigenOneBifurcation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def eigenRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem eigenCMDRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := eigenRB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := eigenRB hσ
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

private theorem eigenContRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := eigenRB hσ
    IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := by
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  exact IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)

private theorem eigenCMDRB1 {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := eigenRB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := by
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private theorem eigen_isKahlerStructure {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := eigenRB hσ; let _ := eigenCMDRB hσ
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hHerm : J.IsRiemannianHermitian := fun x a b ↦ by
    change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x a b
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a _
  rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
  have hfund : J.fundamentalTwoForm = σ := SmoothBundleForm.ext_eval₂ fun x a b ↦ by
    rw [hHerm.fundamentalTwoForm_eval₂_eq]
    change hσ.toContMDiffRiemannianMetric.inner x _ b = σ.eval₂ x a b
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a b
  rwa [hfund]

private theorem eigen_laplaceBeltrami_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := eigenRB hσ; let _ := eigenCMDRB hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    Manifold.laplaceBeltrami 𝓘(ℝ, E) u x = kahlerLaplacian hσ u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  let e : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) :=
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x).toLinearMap
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)).toLinearMap
          (LinearMap.ext fun v ↦ WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric _ v)
          (LinearMap.ext fun v ↦ WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v)
      norm_map' := fun v ↦ by
        change ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v‖ = ‖v‖
        have hsq : inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
              (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v) = inner ℝ v v := by
          rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v), norm_nonneg v] }
  change Manifold.laplaceBeltrami 𝓘(ℝ, E) u x =
    Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
  rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ b,
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map e)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (WithMetric.hessian_comp_ofWithMetric (g := hσ.toContMDiffRiemannianMetric) (by simp)
    (u.contMDiff.contMDiffAt.of_le (by simp)) (b i) (b i)).symm

private theorem eigen_mgradient_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := eigenRB hσ
    Manifold.mgradient 𝓘(ℝ, E) u x = kahlerGradient hσ u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  apply ext_inner_right ℝ; intro w
  rw [Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑u) w]
  have hx' := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let dTo := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x
  let dOf := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x'
  have h1 : inner ℝ (kahlerGradient hσ u x) w =
      inner ℝ (Manifold.mgradient 𝓘(ℝ, E) (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) x')
        (dTo w) := by
    change hσ.toContMDiffRiemannianMetric.inner x
      (dOf (Manifold.mgradient 𝓘(ℝ, E)
        (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) x')) w = _
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  rw [h1, Manifold.inner_mgradient (I := 𝓘(ℝ, E))
    (f := (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)) (dTo w)]
  have hcomp : mvfderiv 𝓘(ℝ, E) (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) x' (dTo w) =
      mvfderiv 𝓘(ℝ, E) u x (dOf (dTo w)) := by
    have hdu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (⇑u) (WithMetric.ofWithMetric x') :=
      u.contMDiff.mdifferentiable (by simp) _
    have hdof : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x' :=
      (WithMetric.contMDiff_ofWithMetric :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ → M)).mdifferentiable
        (by simp) x'
    have hc := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ)) x' hdu hdof
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x' →L[ℝ] ℝ ↦ L (dTo w)) hc
  rw [hcomp, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

private theorem eigen_ricciTensor_eq_inner [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hKE : IsKahlerEinstein hσ 1) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := eigenRB hσ; let _ := eigenCMDRB hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = inner ℝ u v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h1 := (isKahlerEinstein_iff_ricciTensor_eq hσ 1).mp hKE x u v
  rw [one_mul] at h1
  have h2 := hσ.ricciTensor_eq_leviCivitaConnection x u v
  change (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v =
    hσ.toContMDiffRiemannianMetric.inner x u v
  rw [← h1, h2]

private theorem eigen_exists_smooth_orthonormalFrame [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) {d : ℕ}
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      let _ := eigenRB hσ; OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    ∃ (F : Fin d → Π y : M, TangentSpace 𝓘(ℝ, E) y) (U : Set M), U ∈ 𝓝 x ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i))) ∧
      (have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := eigenRB hσ
       ∀ y ∈ U, Orthonormal ℝ (fun i ↦ F i y)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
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
  refine ⟨F, {y | ρ y = 1} ∩ W, Filter.inter_mem ρ.eventuallyEq_one hW_nhds, hF_sm, fun y hy ↦ ?_⟩
  have hEq : (fun i ↦ F i y) = fun i ↦ Eframe i y :=
    funext fun i ↦ by have hρy : ρ y = 1 := hy.1; simp only [F, Pi.smul_apply', hρy, one_smul]
  rw [hEq]; exact hnorm.orthonormal_normalOrthonormalFrame b hy.2

private theorem exists_norm_curvatureTensor_le_kahler [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := eigenRB hσ; let _ := eigenCMDRB hσ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x),
      ‖(leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    refine ⟨0, le_rfl, fun x u v w ↦ ?_⟩
    have h0 : (leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x u v w = 0 :=
      Subsingleton.elim (α := E) _ 0
    rw [h0, norm_zero]; positivity
  · have hloc (x₀ : M) : ∃ (V : Set M) (B₀ : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 ≤ B₀ ∧
        ∀ y ∈ V, ∀ (u v w : TangentSpace 𝓘(ℝ, E) y),
          ‖(leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor y u v w‖ ≤ B₀ * ‖u‖ * ‖v‖ * ‖w‖ := by
      set d := Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x₀)
      have hd_eq : d = Module.finrank ℝ E := TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x₀
      have : Nonempty (Fin d) := ⟨⟨0, hd_eq ▸ hd_pos⟩⟩
      let b₀ := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x₀)
      obtain ⟨F, U, hU, hF_sm, hF_ortho⟩ := eigen_exists_smooth_orthonormalFrame hσ x₀ b₀
      let cov := leviCivitaConnection 𝓘(ℝ, E) M
      let J := SmoothAlmostComplexStructure.ofComplexManifold E M
      let gfun (y : M) : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        hσ.toContMDiffRiemannianMetric.inner y (F l y)
          (cov.curvatureOperator (F i) (F j) (F k) y) ^ 2
      have hg_cont : Continuous gfun := by
        have hcurv (i j k : Fin d) := cov.contMDiff_curvatureOperator (hF_sm i) (hF_sm j) (hF_sm k)
        have hg_eq : gfun = fun y ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (σ.eval₂ y (F l y) (J y (cov.curvatureOperator (F i) (F j) (F k) y))) ^ 2 := by
          funext y
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hσ.toContMDiffRiemannianMetric_inner]
        rw [hg_eq]
        exact (ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ContMDiff.sum fun k _ ↦
          ContMDiff.sum fun l _ ↦
            (σ.contMDiff_apply (hF_sm l)
              (J.toEndomorphism.contMDiff.clm_bundle_apply (hcurv i j k))).pow 2).continuous
      let V := interior U ∩ {y | gfun y < gfun x₀ + 1}
      have hV_open : IsOpen V := isOpen_interior.inter (isOpen_lt hg_cont continuous_const)
      have hxV : x₀ ∈ V := ⟨mem_interior_iff_mem_nhds.mpr hU, lt_add_one (gfun x₀)⟩
      refine ⟨V, Real.sqrt (gfun x₀ + 1), hV_open, hxV, Real.sqrt_nonneg _, fun y hy u v w ↦ ?_⟩
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        rw [Fintype.card_fin, hd_eq]; exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
      let byB := basisOfOrthonormalOfCardEqFinrank (hF_ortho y (interior_subset hy.1)) hcard
      have hbyB_eq : ⇑byB = fun i ↦ F i y := funext fun i ↦ by simp [byB]
      let byM := byB.toOrthonormalBasis (hbyB_eq.symm ▸ hF_ortho y (interior_subset hy.1))
      have hby (i : Fin d) : byM i = F i y := by
        rw [Module.Basis.coe_toOrthonormalBasis]; exact congrFun hbyB_eq i
      have hparse (z : TangentSpace 𝓘(ℝ, E) y) : ∑ i : Fin d, ⟪F i y, z⟫ ^ 2 = ‖z‖ ^ 2 := by
        have hp := byM.sum_sq_norm_inner_right z
        simp only [hby, Real.norm_eq_abs, sq_abs] at hp; exact hp
      let Rz := (leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor y u v w
      have hRz_sq : ‖Rz‖ ^ 2 ≤ (gfun x₀ + 1) * (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
        rw [← hparse Rz]
        have hcomp (l : Fin d) : ⟪F l y, Rz⟫ ^ 2 ≤
            (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              ⟪F l y, cov.curvatureOperator (F i) (F j) (F k) y⟫ ^ 2) *
              (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
          have hexp : ⟪F l y, Rz⟫ =
              ∑ p : Fin d × Fin d × Fin d,
                (⟪F p.1 y, w⟫ * ⟪F p.2.1 y, v⟫ * ⟪F p.2.2 y, u⟫) *
                  ⟪F l y, cov.curvatureOperator (F p.2.2) (F p.2.1) (F p.1) y⟫ := by
            have hu : u = ∑ i : Fin d, ⟪F i y, u⟫ • F i y := by
              simpa only [hby] using (byM.sum_repr' u).symm
            have hv : v = ∑ j : Fin d, ⟪F j y, v⟫ • F j y := by
              simpa only [hby] using (byM.sum_repr' v).symm
            have hw : w = ∑ k : Fin d, ⟪F k y, w⟫ • F k y := by
              simpa only [hby] using (byM.sum_repr' w).symm
            have hR_eq : Rz = cov.curvatureTensor y u v w := rfl
            rw [hR_eq]
            conv_lhs => rw [hu, hv, hw]
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
              inner_sum, real_inner_smul_right, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i _ ↦ ?_
            rw [cov.curvatureTensor_apply y (hF_sm i) (hF_sm j) (hF_sm k)]; ring
          rw [hexp]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d × Fin d))
            (fun p ↦ ⟪F p.1 y, w⟫ * ⟪F p.2.1 y, v⟫ * ⟪F p.2.2 y, u⟫)
            (fun p ↦ ⟪F l y, cov.curvatureOperator (F p.2.2) (F p.2.1) (F p.1) y⟫)
          have hnorm1 : ∑ p : Fin d × Fin d × Fin d,
              (⟪F p.1 y, w⟫ * ⟪F p.2.1 y, v⟫ * ⟪F p.2.2 y, u⟫) ^ 2 =
              ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
            simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
              hparse u, hparse v, hparse w]
            ring
          have hnorm2 : ∑ p : Fin d × Fin d × Fin d,
              ⟪F l y, cov.curvatureOperator (F p.2.2) (F p.2.1) (F p.1) y⟫ ^ 2 =
              ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
                ⟪F l y, cov.curvatureOperator (F i) (F j) (F k) y⟫ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            trans ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
                ⟪F l y, cov.curvatureOperator (F i) (F j) (F k) y⟫ ^ 2
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
          rw [hnorm1, hnorm2, mul_comm] at hcs
          exact hcs
        have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hcomp l
        rw [← Finset.sum_mul] at hsum
        have hreord : (∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            ⟪F l y, cov.curvatureOperator (F i) (F j) (F k) y⟫ ^ 2) = gfun y := by
          dsimp only [gfun]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          rfl
        rw [hreord] at hsum
        exact hsum.trans (mul_le_mul_of_nonneg_right hy.2.le (by positivity))
      have hgn : 0 ≤ gfun x₀ + 1 := by
        have h0 : 0 ≤ gfun x₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      have hsq_eq : (Real.sqrt (gfun x₀ + 1) * ‖u‖ * ‖v‖ * ‖w‖) ^ 2 =
          (gfun x₀ + 1) * (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hgn]; ring
      rw [← hsq_eq] at hRz_sq
      nlinarith [norm_nonneg Rz, mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (gfun x₀ + 1))
        (norm_nonneg u)) (norm_nonneg v)) (norm_nonneg w)]
    choose V B hV_open hxV hB_nn hB using hloc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open
      fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
    refine ⟨∑ x₀ ∈ s, B x₀, Finset.sum_nonneg fun x₀ _ ↦ hB_nn x₀, fun x u v w ↦ ?_⟩
    obtain ⟨x₀, hx₀s, hx₀⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have hle : B x₀ ≤ ∑ y ∈ s, B y := Finset.single_le_sum (fun y _ ↦ hB_nn y) hx₀s
    exact (hB x₀ x hx₀ u v w).trans (by gcongr)

/-- A Killing field on a compact connected Kähler manifold whose value and covariant derivative
vanish at one point `p` vanishes identically. -/
theorem eq_zero_of_isKillingField_jet_zero_kahler [CompactSpace M] [PreconnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    Manifold.IsKillingField 𝓘(ℝ, E) X →
    ∀ (p : M), X p = 0 →
      (∀ u : TangentSpace 𝓘(ℝ, E) p, leviCivitaConnection 𝓘(ℝ, E) M X p u = 0) →
      ∀ x : M, X x = 0 := by
  intro _ _ _ hX p hXp hDXp x
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  obtain ⟨v, hv⟩ := Manifold.surjective_riemannianExp_of_compactSpace (I := 𝓘(ℝ, E)) p x
  let γ : ℝ → M := Manifold.maximalGeodesic 𝓘(ℝ, E) M p v
  have hγFrom := Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace
    (I := 𝓘(ℝ, E)) p v
  have hγ : Manifold.IsGeodesicCurveOn 𝓘(ℝ, E) γ univ := hγFrom.isGeodesicCurveOn
  have hγ0 : γ 0 = p := hγFrom.base_eq
  have hγ1 : γ 1 = x := by
    rw [Manifold.riemannianExp_def] at hv
    exact hv
  have hJ : Manifold.IsJacobiFieldOn 𝓘(ℝ, E) γ (fun r ↦ X (γ r)) univ := hX.isJacobiFieldOn hγ
  let V : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r) := fun r ↦ X (γ r)
  let D : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r) :=
    alongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) M) γ V univ
  have hV0 : V 0 = 0 := by dsimp only [V]; rw [hγ0]; exact hXp
  have hD0 : D 0 = 0 := by
    dsimp only [D, V]
    rw [alongCurveWithin_pullback_curveVelocityWithin _ γ X uniqueDiffWithinAt_univ
      (hγ.mdifferentiableOn 0 (mem_univ 0)) (hX.contMDiff.mdifferentiable (by simp) (γ 0))]
    have hpull : ∀ (q : M) (hq : q = p) (w : TangentSpace 𝓘(ℝ, E) q),
        leviCivitaConnection 𝓘(ℝ, E) M X q w = 0 := by
      rintro q rfl w; exact hDXp w
    exact hpull (γ 0) hγ0 _
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_curvatureTensor_le_kahler hσ
  let c : ℝ := ‖Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ 0‖
  have hspeed (r : ℝ) : ‖Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r‖ = c :=
    hγ.norm_curveVelocityWithin_eq isPreconnected_univ (mem_univ r) (mem_univ 0)
  let K : ℝ := 1 + C * c ^ 2
  let E_fun : ℝ → ℝ := fun r ↦ ‖V r‖ ^ 2 + ‖D r‖ ^ 2
  have hE_deriv (r : ℝ) : HasDerivAt E_fun
      (2 * inner ℝ (D r) (V r) -
        2 * inner ℝ ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (V r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)) (D r)) r := by
    have hm := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E)) (M := M)
    have hV' := hm.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn r (mem_univ r))
      (hJ.differentiableWithinAt_sectionCoord (mem_univ r))
      (hJ.differentiableWithinAt_sectionCoord (mem_univ r))
    have hD' := hm.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn r (mem_univ r))
      (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
      (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
    simp only [real_inner_self_eq_norm_sq, hasDerivWithinAt_univ] at hV' hD'
    refine (hV'.add hD').congr_deriv ?_
    have heq := hJ.alongCurveWithin_alongCurveWithin_eq (mem_univ r)
    change inner ℝ (D r) (V r) + inner ℝ (V r) (D r) +
      (inner ℝ (alongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) M) γ D univ r) (D r) +
        inner ℝ (D r) (alongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) M) γ D univ r)) = _
    rw [heq, inner_neg_left, inner_neg_right, real_inner_comm (V r) (D r),
      real_inner_comm (D r) ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (X (γ r))
        (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
        (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r))]
    ring
  let g : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * E_fun r
  have hg_deriv (r : ℝ) : HasDerivAt g
      (Real.exp (-K * r) *
        ((2 * inner ℝ (D r) (V r) -
          2 * inner ℝ ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (V r)
            (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
            (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)) (D r)) - K * E_fun r)) r := by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-K * t)) (Real.exp (-K * r) * (-K)) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (-K)).exp
    refine (hexp.mul (hE_deriv r)).congr_deriv ?_
    ring
  have hg_nonpos (r : ℝ) : deriv g r ≤ 0 := by
    rw [(hg_deriv r).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1 : 2 * inner ℝ (D r) (V r) ≤ ‖D r‖ ^ 2 + ‖V r‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm (D r) (V r)
      nlinarith [le_abs_self (inner ℝ (D r) (V r)), sq_nonneg (‖D r‖ - ‖V r‖)]
    have hR := hC (γ r) (V r) (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
      (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
    rw [hspeed r] at hR
    have h2 : -2 * inner ℝ ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (V r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)) (D r) ≤
        C * c ^ 2 * (‖V r‖ ^ 2 + ‖D r‖ ^ 2) := by
      have hcs := abs_real_inner_le_norm
        ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (V r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)) (D r)
      have hprod : ‖(leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (V r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)‖ * ‖D r‖ ≤
          C * c ^ 2 * (‖V r‖ * ‖D r‖) := by
        calc _ ≤ (C * ‖V r‖ * c * c) * ‖D r‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
          _ = C * c ^ 2 * (‖V r‖ * ‖D r‖) := by ring
      have hneg := neg_abs_le (inner ℝ
        ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor (γ r) (V r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)
          (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ univ r)) (D r))
      have h2vd : 2 * (‖V r‖ * ‖D r‖) ≤ ‖V r‖ ^ 2 + ‖D r‖ ^ 2 := by
        nlinarith [sq_nonneg (‖V r‖ - ‖D r‖)]
      nlinarith [mul_nonneg hC_nn (sq_nonneg c)]
    dsimp only [K, E_fun]
    linarith
  have hg_anti : Antitone g := antitone_of_deriv_nonpos (fun r ↦ (hg_deriv r).differentiableAt)
    hg_nonpos
  have hg1 : g 1 ≤ g 0 := hg_anti zero_le_one
  have hg0 : g 0 = 0 := by simp [g, E_fun, hV0, hD0]
  rw [hg0] at hg1
  have hE1_le : E_fun 1 ≤ 0 := nonpos_of_mul_nonpos_right hg1 (Real.exp_pos _)
  have hV1 : ‖V 1‖ ^ 2 ≤ 0 := by dsimp only [E_fun] at hE1_le; linarith [sq_nonneg ‖D 1‖]
  have hV1_eq : V 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (V 1)])
  dsimp only [V] at hV1_eq
  rwa [hγ1] at hV1_eq

/-- On a compact connected Hausdorff Kähler–Einstein manifold (`Ric(σ) = σ`), the first eigenspace
`Λ₁(σ)` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_kahlerEigenOneSpace [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hKE : IsKahlerEinstein hσ 1) :
    FiniteDimensional ℝ (kahlerEigenOneSpace hσ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let p : M := Classical.arbitrary M
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := eigenRB hσ; let _ := eigenCMDRB hσ
  let _ := eigenContRB hσ; let _ := eigenCMDRB1 hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ : J.IsKahlerStructure := eigen_isKahlerStructure hσ
  let jet : kahlerEigenOneSpace hσ →ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, E) p × (TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p)) :=
    { toFun := fun v ↦
        (J.rotatedGradient v.1 p,
          (leviCivitaConnection 𝓘(ℝ, E) M (J.rotatedGradient v.1) p).toLinearMap)
      map_add' := fun u v ↦ by
        ext
        · change J.rotatedGradient (u.1 + v.1) p = _
          rw [SmoothAlmostComplexStructure.rotatedGradient_add]; rfl
        · change (leviCivitaConnection 𝓘(ℝ, E) M (J.rotatedGradient (u.1 + v.1)) p) _ = _
          rw [SmoothAlmostComplexStructure.rotatedGradient_add]
          have hadd := (leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOnUniv.add
            ((J.rotatedGradient u.1).contMDiff.mdifferentiable (by simp) p)
            ((J.rotatedGradient v.1).contMDiff.mdifferentiable (by simp) p)
          exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p ↦ L _) hadd
      map_smul' := fun c v ↦ by
        ext
        · change J.rotatedGradient (c • v.1) p = _
          rw [SmoothAlmostComplexStructure.rotatedGradient_smul]; rfl
        · change (leviCivitaConnection 𝓘(ℝ, E) M (J.rotatedGradient (c • v.1)) p) _ = _
          rw [SmoothAlmostComplexStructure.rotatedGradient_smul]
          have hsmul := (leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOnUniv.smul_const c
            ((J.rotatedGradient v.1).contMDiff.mdifferentiable (by simp) p)
          exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p ↦ L _) hsmul }
  have hinj : Function.Injective jet := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hKill : Manifold.IsKillingField 𝓘(ℝ, E) (J.rotatedGradient v.1) := by
      have heig : ∀ x, Manifold.laplaceBeltrami 𝓘(ℝ, E) v.1 x + 2 * v.1 x = 0 := fun x ↦ by
        rw [eigen_laplaceBeltrami_eq hσ v.1 x]; exact v.2 x
      exact ((laplaceBeltrami_add_two_mul_eq_zero_iff_isKillingPotential hJ
        (eigen_ricciTensor_eq_inner hσ hKE) v.1).mp heig).1
    have hXp : J.rotatedGradient v.1 p = 0 := congrArg Prod.fst hv
    have hDXp : ∀ u : TangentSpace 𝓘(ℝ, E) p,
        leviCivitaConnection 𝓘(ℝ, E) M (J.rotatedGradient v.1) p u = 0 := fun u ↦
      congrArg (fun q ↦ q.2 u) hv
    have hK0 : ∀ x, J.rotatedGradient v.1 x = 0 :=
      eq_zero_of_isKillingField_jet_zero_kahler hσ hKill p hXp hDXp
    have hgrad0 : Manifold.mgradient 𝓘(ℝ, E) v.1 = 0 := funext fun x ↦ by
      have h1 : J x (J.rotatedGradient v.1 x) = 0 := by
        change J.toEndomorphism x (J.rotatedGradient v.1 x) = 0
        rw [hK0 x, map_zero]
      rw [SmoothAlmostComplexStructure.rotatedGradient_apply, J.apply_apply] at h1
      exact neg_eq_zero.mp h1
    ext x
    have hΔ0 : Manifold.laplaceBeltrami 𝓘(ℝ, E) v.1 x = 0 := by
      rw [Manifold.laplaceBeltrami_def, hgrad0]; exact Manifold.divergence_zero (I := 𝓘(ℝ, E)) x
    have hx := v.2 x
    rw [← eigen_laplaceBeltrami_eq hσ v.1 x, hΔ0] at hx
    change v.1 x = 0
    linarith
  exact FiniteDimensional.of_injective jet hinj

/-- **Key divergence identity on `Λ₁(σ₂)`**: for `v ∈ Λ₁(σ₂)` on a compact connected
Kähler–Einstein manifold `(M, σ₂)` (`Ric(σ₂) = σ₂`) and any `φ₀ ∈ C^∞(M, ℝ)`,
`∫_M v · (dφ₀)(∇_{σ₂} v) dV_{σ₂} = ∫_M (i∂∂̄ φ₀)(∇_{σ₂} v, J ∇_{σ₂} v) dV_{σ₂}`. -/
theorem integral_mul_mvfderiv_kahlerGradient_eq [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hv : v ∈ kahlerEigenOneSpace hσ₂) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    ∫ x : KahlerSpace hσ₂,
        v x.ofWithMetric *
          mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v x.ofWithMetric)
        ∂kahlerVolume hσ₂ =
      ∫ x : KahlerSpace hσ₂,
        (realIDelDelBar E φ₀).eval₂ x.ofWithMetric
          (kahlerGradient hσ₂ v x.ofWithMetric)
          (J x.ofWithMetric (kahlerGradient hσ₂ v x.ofWithMetric))
        ∂kahlerVolume hσ₂ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; let _ : BorelSpace M := ⟨rfl⟩
  let _ := eigenRB hσ₂; let _ := eigenCMDRB hσ₂
  let _ := eigenContRB hσ₂; let _ := eigenCMDRB1 hσ₂
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ : J.IsKahlerStructure := eigen_isKahlerStructure hσ₂
  have heig (x : M) : Manifold.laplaceBeltrami 𝓘(ℝ, E) v x + 2 * v x = 0 := by
    rw [eigen_laplaceBeltrami_eq hσ₂ v x]; exact hv x
  have hKill : Manifold.IsKillingField 𝓘(ℝ, E) (J.rotatedGradient v) :=
    ((laplaceBeltrami_add_two_mul_eq_zero_iff_isKillingPotential hJ
      (eigen_ricciTensor_eq_inner hσ₂ hKE₂) v).mp heig).1
  have hskew := ((isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).isKillingField_iff
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E))).mp hKill |>.2
  let X : Π x : M, TangentSpace 𝓘(ℝ, E) x := Manifold.mgradient 𝓘(ℝ, E) v
  let Y : Π x : M, TangentSpace 𝓘(ℝ, E) x := J.rotatedGradient v
  have hX_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X) :=
    (SmoothAlmostComplexStructure.smoothGradientSection (I := 𝓘(ℝ, E)) v).contMDiff
  have hY_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Y) := (J.rotatedGradient v).contMDiff
  let fX : M → ℝ := fun y ↦ mvfderiv 𝓘(ℝ, E) φ₀ y (X y)
  let fY : M → ℝ := fun y ↦ mvfderiv 𝓘(ℝ, E) φ₀ y (Y y)
  have hfX_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fX := by
    have heq : fX = fun y ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) φ₀ y) (X y) :=
      funext fun y ↦ (Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑φ₀) (X y)).symm
    rw [heq]
    exact Manifold.contMDiff_inner_mgradient (n := ∞) φ₀.contMDiff v.contMDiff
  have hfY_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fY := by
    have heq : fY = fun y ↦ σ₂.eval₂ y (Manifold.mgradient 𝓘(ℝ, E) φ₀ y) (J y (Y y)) :=
      funext fun y ↦ by
        rw [← hσ₂.toContMDiffRiemannianMetric_inner]
        exact (Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑φ₀) (Y y)).symm
    rw [heq]
    exact σ₂.contMDiff_apply
      (SmoothAlmostComplexStructure.smoothGradientSection (I := 𝓘(ℝ, E)) φ₀).contMDiff
      (J.toEndomorphism.contMDiff.clm_bundle_apply hY_cd)
  have hcancel (x : M) :
      leviCivitaConnection 𝓘(ℝ, E) M X x (X x) + leviCivitaConnection 𝓘(ℝ, E) M Y x (Y x) = 0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_add_left, inner_zero_left]
    have h1 : inner ℝ (leviCivitaConnection 𝓘(ℝ, E) M X x (X x)) w =
        inner ℝ (leviCivitaConnection 𝓘(ℝ, E) M X x w) (X x) := by
      rw [← Manifold.hessian_def,
        Manifold.hessian_symm x (v.contMDiff.contMDiffAt.of_le (by simp)), Manifold.hessian_def]
    have h2 : inner ℝ (leviCivitaConnection 𝓘(ℝ, E) M Y x (Y x)) w =
        -inner ℝ (leviCivitaConnection 𝓘(ℝ, E) M X x w) (X x) := by
      rw [hskew x (Y x) w,
        SmoothAlmostComplexStructure.leviCivitaConnection_rotatedGradient hJ v x w]
      have hYx : Y x = J x (X x) := J.rotatedGradient_apply v x
      rw [hYx, hJ.isRiemannianHermitian x, real_inner_comm]
    linarith
  have hdivY (x : M) : Manifold.divergence 𝓘(ℝ, E) Y x = 0 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    rw [Manifold.divergence_eq_sum_inner 𝓘(ℝ, E) Y x b]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hs := hskew x (b i) (b i)
    have hsym : inner ℝ (leviCivitaConnection 𝓘(ℝ, E) M Y x (b i)) (b i) =
        inner ℝ (b i) (leviCivitaConnection 𝓘(ℝ, E) M Y x (b i)) := real_inner_comm _ _
    linarith
  have hdivX (x : M) : Manifold.divergence 𝓘(ℝ, E) X x = -2 * v x := by
    have h1 := heig x
    rw [Manifold.laplaceBeltrami_def] at h1
    linarith
  let Z : Π x : M, TangentSpace 𝓘(ℝ, E) x := fX • X + fY • Y
  have hfXX_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% (fX • X)) :=
    (hfX_cd.of_le (by simp)).smul_section (hX_cd.of_le (by simp))
  have hfYY_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% (fY • Y)) :=
    (hfY_cd.of_le (by simp)).smul_section (hY_cd.of_le (by simp))
  have hZ_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Z) := hfXX_c1.add_section hfYY_c1
  have hdivZ (x : M) :
      Manifold.divergence 𝓘(ℝ, E) Z x =
        -2 * v x * fX x + 2 * (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)) := by
    have hadd := Manifold.divergence_add (I := 𝓘(ℝ, E)) (fX • X) (fY • Y) x
      (hfXX_c1.mdifferentiable one_ne_zero x) (hfYY_c1.mdifferentiable one_ne_zero x)
    have h1 := Manifold.divergence_smul_function (I := 𝓘(ℝ, E)) fX X x
      (hfX_cd.mdifferentiable (by simp) x) (hX_cd.mdifferentiable (by simp) x)
    have h2 := Manifold.divergence_smul_function (I := 𝓘(ℝ, E)) fY Y x
      (hfY_cd.mdifferentiable (by simp) x) (hY_cd.mdifferentiable (by simp) x)
    have hHX := Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
      (φ₀.contMDiff.contMDiffAt.of_le (by simp)) X X (hX_cd.mdifferentiable (by simp) x)
    have hHY := Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
      (φ₀.contMDiff.contMDiffAt.of_le (by simp)) Y Y (hY_cd.mdifferentiable (by simp) x)
    have hdd := realIDelDelBar_eval₂_apply_J hσ₂ φ₀ x (X x) (X x)
    have hH_eq (a : TangentSpace 𝓘(ℝ, E) x) :
        kahlerHessian hσ₂ φ₀ x a a = Manifold.hessian 𝓘(ℝ, E) φ₀ x a a :=
      WithMetric.hessian_comp_ofWithMetric
        (g := hσ₂.toContMDiffRiemannianMetric) (by simp)
        (φ₀.contMDiff.contMDiffAt.of_le (by simp)) a a
    have hdd' : 2 * (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)) =
        Manifold.hessian 𝓘(ℝ, E) φ₀ x (X x) (X x) +
          Manifold.hessian 𝓘(ℝ, E) φ₀ x (Y x) (Y x) := by
      dsimp only at hdd
      rw [hH_eq (X x), hH_eq (J x (X x))] at hdd
      have hYx : Y x = J x (X x) := J.rotatedGradient_apply v x
      rw [hYx]
      linarith
    have hlin0 : mvfderiv 𝓘(ℝ, E) φ₀ x (leviCivitaConnection 𝓘(ℝ, E) M X x (X x)) +
        mvfderiv 𝓘(ℝ, E) φ₀ x (leviCivitaConnection 𝓘(ℝ, E) M Y x (Y x)) = 0 := by
      rw [← map_add, hcancel x, map_zero]
    rw [hadd, h1, h2, hdivX x, hdivY x]
    change fX x * (-2 * v x) + mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) φ₀ y (X y)) x (X x) +
      (fY x * 0 + mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) φ₀ y (Y y)) x (Y x)) = _
    linarith
  have hint0 : ∫ x : M, Manifold.divergence 𝓘(ℝ, E) Z x ∂riemannianVolume 𝓘(ℝ, E) M = 0 :=
    Manifold.integral_divergence_eq_zero hZ_cd (HasCompactSupport.of_compactSpace _)
  have hint_lhs : Integrable (fun x : M ↦ (-2 : ℝ) * (v x * fX x)) (riemannianVolume 𝓘(ℝ, E) M) :=
    (continuous_const.mul
      (v.contMDiff.continuous.mul hfX_cd.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdd_cont : Continuous (fun x : M ↦
      (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x))) :=
    ((realIDelDelBar E φ₀).contMDiff_apply hX_cd
      (J.toEndomorphism.contMDiff.clm_bundle_apply hX_cd)).continuous
  have hint_rhs : Integrable (fun x : M ↦ (2 : ℝ) * (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (continuous_const.mul hdd_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heqM : ∫ x : M, v x * fX x ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ x : M, (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)) ∂riemannianVolume 𝓘(ℝ, E) M := by
    have hfun : Manifold.divergence 𝓘(ℝ, E) Z = fun x : M ↦
        (-2 : ℝ) * (v x * fX x) + (2 : ℝ) * (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)) := by
      funext x; rw [hdivZ x]; ring
    rw [hfun, integral_add hint_lhs hint_rhs, integral_const_mul (-2 : ℝ),
      integral_const_mul (2 : ℝ)] at hint0
    linarith
  have hpull1 : ∫ x : KahlerSpace hσ₂,
        v x.ofWithMetric * mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v x.ofWithMetric)
        ∂kahlerVolume hσ₂ =
      ∫ x : M, v x * fX x ∂riemannianVolume 𝓘(ℝ, E) M := by
    have hfn : (fun x : M ↦ v x * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) =
        fun x : M ↦ v x * fX x := funext fun x ↦ by rw [← eigen_mgradient_eq hσ₂ v x]
    rw [← hfn]
    exact WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric
      (fun x : M ↦ v x * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x))
  have hpull2 : ∫ x : KahlerSpace hσ₂,
        (realIDelDelBar E φ₀).eval₂ x.ofWithMetric
          (kahlerGradient hσ₂ v x.ofWithMetric)
          (J x.ofWithMetric (kahlerGradient hσ₂ v x.ofWithMetric))
        ∂kahlerVolume hσ₂ =
      ∫ x : M, (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)) ∂riemannianVolume 𝓘(ℝ, E) M := by
    have hfn : (fun x : M ↦ (realIDelDelBar E φ₀).eval₂ x (kahlerGradient hσ₂ v x)
          (J x (kahlerGradient hσ₂ v x))) =
        fun x : M ↦ (realIDelDelBar E φ₀).eval₂ x (X x) (J x (X x)) :=
      funext fun x ↦ by rw [← eigen_mgradient_eq hσ₂ v x]
    rw [← hfn]
    exact WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric
      (fun x : M ↦ (realIDelDelBar E φ₀).eval₂ x (kahlerGradient hσ₂ v x)
        (J x (kahlerGradient hσ₂ v x)))
  dsimp only
  rw [hpull1, hpull2, heqM]

/-- The Bando–Mabuchi bifurcation bilinear form on `Λ₁(σ₂)`:
`B(v, w) = ∫_M (v - (1/2) (dφ₀)(∇_{σ₂} v)) w dV_{σ₂}`. -/
def bifurcationForm [CompactSpace M] {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (v w : kahlerEigenOneSpace hσ₂) : ℝ :=
  ∫ x : KahlerSpace hσ₂,
    (v.1 x.ofWithMetric -
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)) *
      w.1 x.ofWithMetric ∂kahlerVolume hσ₂

/-- Diagonal formula for `bifurcationForm`: when `σ₂ = σ₁.perturbedForm φ₀` and `Ric(σ₂) = σ₂`,
`B(v, v) = (1/2) ∫_M g_{σ₁}(∇_{σ₂} v, ∇_{σ₂} v) dV_{σ₂}`. -/
theorem bifurcationForm_self_eq [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) (v : kahlerEigenOneSpace hσ₂) :
    bifurcationForm hσ₂ φ₀ v v =
      (2⁻¹ : ℝ) * ∫ x : KahlerSpace hσ₂,
        hσ₁.toContMDiffRiemannianMetric.inner x.ofWithMetric
          (kahlerGradient hσ₂ v.1 x.ofWithMetric) (kahlerGradient hσ₂ v.1 x.ofWithMetric)
        ∂kahlerVolume hσ₂ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; let _ : BorelSpace M := ⟨rfl⟩
  let _ := eigenRB hσ₂; let _ := eigenCMDRB hσ₂
  let _ := eigenContRB hσ₂; let _ := eigenCMDRB1 hσ₂
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := integral_mul_mvfderiv_kahlerGradient_eq hσ₂ hKE₂ φ₀ v.2
  have heig (x : M) : Manifold.laplaceBeltrami 𝓘(ℝ, E) v.1 x = -2 * v.1 x := by
    rw [eigen_laplaceBeltrami_eq hσ₂ v.1 x]; linarith [v.2 x]
  have henergy : ∫ x : KahlerSpace hσ₂, v.1 x.ofWithMetric ^ 2 ∂kahlerVolume hσ₂ =
      (2⁻¹ : ℝ) * ∫ x : KahlerSpace hσ₂,
        hσ₂.toContMDiffRiemannianMetric.inner x.ofWithMetric
          (kahlerGradient hσ₂ v.1 x.ofWithMetric) (kahlerGradient hσ₂ v.1 x.ofWithMetric)
        ∂kahlerVolume hσ₂ := by
    have hE := Manifold.integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
      (v.1.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) heig
    have hL : ∫ x : KahlerSpace hσ₂, v.1 x.ofWithMetric ^ 2 ∂kahlerVolume hσ₂ =
        ∫ x : M, v.1 x ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M :=
      WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric (fun x ↦ v.1 x ^ 2)
    have hR : ∫ x : KahlerSpace hσ₂,
          hσ₂.toContMDiffRiemannianMetric.inner x.ofWithMetric
            (kahlerGradient hσ₂ v.1 x.ofWithMetric) (kahlerGradient hσ₂ v.1 x.ofWithMetric)
          ∂kahlerVolume hσ₂ =
        ∫ x : M, ‖Manifold.mgradient 𝓘(ℝ, E) v.1 x‖ ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M := by
      have hfn : (fun x : M ↦ hσ₂.toContMDiffRiemannianMetric.inner x
            (kahlerGradient hσ₂ v.1 x) (kahlerGradient hσ₂ v.1 x)) =
          fun x : M ↦ ‖Manifold.mgradient 𝓘(ℝ, E) v.1 x‖ ^ 2 := funext fun x ↦ by
        rw [← eigen_mgradient_eq hσ₂ v.1 x, ← real_inner_self_eq_norm_sq]; rfl
      rw [← hfn]
      exact WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric
        (fun x : M ↦ hσ₂.toContMDiffRiemannianMetric.inner x
          (kahlerGradient hσ₂ v.1 x) (kahlerGradient hσ₂ v.1 x))
    rw [hL, hR]; linarith
  have hX_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (kahlerGradient hσ₂ v.1)) := by
    have heq : kahlerGradient hσ₂ v.1 = Manifold.mgradient 𝓘(ℝ, E) v.1 :=
      funext fun x ↦ (eigen_mgradient_eq hσ₂ v.1 x).symm
    rw [heq]
    exact (SmoothAlmostComplexStructure.smoothGradientSection (I := 𝓘(ℝ, E)) v.1).contMDiff
  have hf_cont : Continuous (fun x : M ↦ mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v.1 x)) := by
    have heq : (fun x : M ↦ mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v.1 x)) =
        fun x : M ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) φ₀ x) (Manifold.mgradient 𝓘(ℝ, E) v.1 x) :=
      funext fun x ↦ by
        rw [← eigen_mgradient_eq hσ₂ v.1 x, Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑φ₀)]
    rw [heq]
    exact (Manifold.contMDiff_inner_mgradient (n := ∞) φ₀.contMDiff v.1.contMDiff).continuous
  have hof_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) :=
    WithMetric.contMDiff_ofWithMetric
  have hof_cont : Continuous (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) := hof_cd.continuous
  have hsub_int :
      bifurcationForm hσ₂ φ₀ v v =
        ∫ x : KahlerSpace hσ₂, v.1 x.ofWithMetric ^ 2 ∂kahlerVolume hσ₂ -
          (2⁻¹ : ℝ) * ∫ x : KahlerSpace hσ₂,
            v.1 x.ofWithMetric *
              mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)
            ∂kahlerVolume hσ₂ := by
    have hfun : (fun x : KahlerSpace hσ₂ ↦
        (v.1 x.ofWithMetric -
          (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)) *
          v.1 x.ofWithMetric) =
        fun x : KahlerSpace hσ₂ ↦
          v.1 x.ofWithMetric ^ 2 -
            (2⁻¹ : ℝ) * (v.1 x.ofWithMetric *
              mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)) := by
      funext x; ring
    have hi1 : Integrable (fun x : KahlerSpace hσ₂ ↦ v.1 x.ofWithMetric ^ 2) (kahlerVolume hσ₂) :=
      ((v.1.contMDiff.continuous.comp hof_cont).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : KahlerSpace hσ₂ ↦
        (2⁻¹ : ℝ) * (v.1 x.ofWithMetric *
          mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)))
        (kahlerVolume hσ₂) :=
      (continuous_const.mul ((v.1.contMDiff.continuous.comp hof_cont).mul
        (hf_cont.comp hof_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [bifurcationForm, hfun, integral_sub hi1 hi2, integral_const_mul]
  rw [hsub_int, henergy, h1]
  have hg2_cont : Continuous (fun x : M ↦
      hσ₂.toContMDiffRiemannianMetric.inner x (kahlerGradient hσ₂ v.1 x)
        (kahlerGradient hσ₂ v.1 x)) :=
    (σ₂.contMDiff_apply hX_cd (J.toEndomorphism.contMDiff.clm_bundle_apply hX_cd)).continuous.congr
      fun x ↦ (hσ₂.toContMDiffRiemannianMetric_inner x _ _).symm
  have hdd_cont : Continuous (fun x : M ↦
      (realIDelDelBar E φ₀).eval₂ x (kahlerGradient hσ₂ v.1 x)
        (J x (kahlerGradient hσ₂ v.1 x))) :=
    ((realIDelDelBar E φ₀).contMDiff_apply hX_cd
      (J.toEndomorphism.contMDiff.clm_bundle_apply hX_cd)).continuous
  have hi_g2 : Integrable (fun x : KahlerSpace hσ₂ ↦
      hσ₂.toContMDiffRiemannianMetric.inner x.ofWithMetric
        (kahlerGradient hσ₂ v.1 x.ofWithMetric) (kahlerGradient hσ₂ v.1 x.ofWithMetric))
      (kahlerVolume hσ₂) :=
    (hg2_cont.comp hof_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_dd : Integrable (fun x : KahlerSpace hσ₂ ↦
      (realIDelDelBar E φ₀).eval₂ x.ofWithMetric
        (kahlerGradient hσ₂ v.1 x.ofWithMetric)
        (J x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)))
      (kahlerVolume hσ₂) :=
    (hdd_cont.comp hof_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← mul_sub, ← integral_sub hi_g2 hi_dd]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hσ₂.toContMDiffRiemannianMetric_inner, hσ₁.toContMDiffRiemannianMetric_inner]
  have hσ₂_ev := congrArg (fun τ : SmoothTwoForm 𝓘(ℝ, E) M ↦
    τ.eval₂ x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric)
      (J x.ofWithMetric (kahlerGradient hσ₂ v.1 x.ofWithMetric))) hφ₀
  rw [hσ₂_ev, SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_add]
  ring

/-- Strict positivity of `bifurcationForm` on nonzero elements of `Λ₁(σ₂)`. -/
theorem bifurcationForm_self_pos [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) {v : kahlerEigenOneSpace hσ₂} (hv : v ≠ 0) :
    0 < bifurcationForm hσ₂ φ₀ v v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; let _ : BorelSpace M := ⟨rfl⟩
  let _ := eigenRB hσ₂; let _ := eigenCMDRB hσ₂
  let _ := eigenContRB hσ₂; let _ := eigenCMDRB1 hσ₂
  rw [bifurcationForm_self_eq hσ₁ hσ₂ hKE₂ hφ₀ v]
  let g : M → ℝ := fun x ↦ hσ₁.toContMDiffRiemannianMetric.inner x
    (kahlerGradient hσ₂ v.1 x) (kahlerGradient hσ₂ v.1 x)
  have hpull : ∫ x : KahlerSpace hσ₂, g x.ofWithMetric ∂kahlerVolume hσ₂ =
      ∫ x : M, g x ∂riemannianVolume 𝓘(ℝ, E) M :=
    WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric g
  rw [hpull]
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    let _ := eigenRB hσ₁
    exact real_inner_self_nonneg (x := kahlerGradient hσ₂ v.1 x)
  have hg_cont : Continuous g := by
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    have hX_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (kahlerGradient hσ₂ v.1)) := by
      have heq : kahlerGradient hσ₂ v.1 = Manifold.mgradient 𝓘(ℝ, E) v.1 :=
        funext fun x ↦ (eigen_mgradient_eq hσ₂ v.1 x).symm
      rw [heq]
      exact (SmoothAlmostComplexStructure.smoothGradientSection (I := 𝓘(ℝ, E)) v.1).contMDiff
    exact (σ₁.contMDiff_apply hX_cd
      (J.toEndomorphism.contMDiff.clm_bundle_apply hX_cd)).continuous.congr
      fun x ↦ (hσ₁.toContMDiffRiemannianMetric_inner x _ _).symm
  have hint_nn : 0 ≤ ∫ x : M, g x ∂riemannianVolume 𝓘(ℝ, E) M := integral_nonneg hg_nn
  refine mul_pos (by norm_num) (lt_of_le_of_ne hint_nn fun hzero ↦ hv ?_)
  have hg0 : ∀ x, g x = 0 := fun x ↦ by
    by_contra hx
    have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hx)
    have hlint := lintegral_riemannianVolume_pos (I := 𝓘(ℝ, E)) hg_cont ⟨x, hpos⟩
    have hint_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hof := ofReal_integral_eq_lintegral_ofReal hint_int (Eventually.of_forall hg_nn)
    rw [← hzero, ENNReal.ofReal_zero] at hof
    exact hlint.ne' hof.symm
  have hgrad0 : Manifold.mgradient 𝓘(ℝ, E) v.1 = 0 := funext fun x ↦ by
    have h1 := hg0 x
    rw [show g x = hσ₁.toContMDiffRiemannianMetric.inner x
        (Manifold.mgradient 𝓘(ℝ, E) v.1 x) (Manifold.mgradient 𝓘(ℝ, E) v.1 x) by
      simp only [g, eigen_mgradient_eq hσ₂ v.1 x]] at h1
    let _ := eigenRB hσ₁
    exact inner_self_eq_zero.mp h1
  ext x
  have hΔ0 : Manifold.laplaceBeltrami 𝓘(ℝ, E) v.1 x = 0 := by
    rw [Manifold.laplaceBeltrami_def, hgrad0]; exact Manifold.divergence_zero (I := 𝓘(ℝ, E)) x
  have hx := v.2 x
  rw [← eigen_laplaceBeltrami_eq hσ₂ v.1 x, hΔ0] at hx
  change v.1 x = 0
  linarith

/-- Matrix representation of `bifurcationForm` in any basis `b` of `Λ₁(σ₂)` as an endomorphism of
`Fin k → ℝ`. -/
def bifurcationMatrixMap [CompactSpace M] {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {k : ℕ}
    (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun c i := ∑ j : Fin k, bifurcationForm hσ₂ φ₀ (b j) (b i) * c j
  map_add' c₁ c₂ := by
    funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem bifurcationMatrixMap_apply [CompactSpace M] {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ₂ : σ₂.IsKahler E) (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {k : ℕ}
    (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂)) (c : Fin k → ℝ) (i : Fin k) :
    bifurcationMatrixMap hσ₂ φ₀ b c i = ∑ j : Fin k, bifurcationForm hσ₂ φ₀ (b j) (b i) * c j :=
  rfl

private theorem eigen_integrable_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        (f a + fun x ↦ ∑ i ∈ s, f i x) := funext fun x ↦ Finset.sum_cons ha
    rw [hfun]
    exact hfa.add hfs

private theorem eigen_integral_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      eigen_integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons ha
    rw [hfun, integral_add hfa hfs, Finset.sum_cons,
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

private theorem bifurcationForm_sum_left [CompactSpace M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (v : ι → kahlerEigenOneSpace hσ₂) (w : kahlerEigenOneSpace hσ₂) :
    bifurcationForm hσ₂ φ₀ (∑ j ∈ s, c j • v j) w =
      ∑ j ∈ s, c j * bifurcationForm hσ₂ φ₀ (v j) w := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ₂; let _ := eigenCMDRB hσ₂
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hlin (x : M) :
      ((∑ j ∈ s, c j • v j).1 x -
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ (∑ j ∈ s, c j • v j).1 x)) * w.1 x =
      ∑ j ∈ s, c j * (((v j).1 x -
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ (v j).1 x)) * w.1 x) := by
    have hv_sum : (∑ j ∈ s, c j • v j).1 = ∑ j ∈ s, c j • (v j).1 := by
      simp only [Submodule.coe_sum, SetLike.val_smul]
    have hgrad_sum : kahlerGradient hσ₂ (⇑(∑ j ∈ s, c j • (v j).1)) x =
        ∑ j ∈ s, c j • kahlerGradient hσ₂ (v j).1 x := by
      rw [← eigen_mgradient_eq hσ₂ (∑ j ∈ s, c j • (v j).1) x]
      clear hv_sum
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        apply ext_inner_right ℝ; intro u
        rw [Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑(0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) u,
          inner_zero_left]
        change mvfderiv 𝓘(ℝ, E) (fun _ : M ↦ (0 : ℝ)) x u = 0
        rw [mvfderiv_const]; rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hadd : Manifold.mgradient 𝓘(ℝ, E)
            (⇑(c a • (v a).1 + ∑ j ∈ s, c j • (v j).1)) x =
            Manifold.mgradient 𝓘(ℝ, E) (⇑(c a • (v a).1)) x +
              Manifold.mgradient 𝓘(ℝ, E) (⇑(∑ j ∈ s, c j • (v j).1)) x := by
          apply ext_inner_right ℝ; intro u
          rw [inner_add_left, Manifold.inner_mgradient (I := 𝓘(ℝ, E)) u,
            Manifold.inner_mgradient (I := 𝓘(ℝ, E)) u, Manifold.inner_mgradient (I := 𝓘(ℝ, E)) u]
          have hd1 := (c a • (v a).1).contMDiff.mdifferentiable (by simp) x
          have hd2 := (∑ j ∈ s, c j • (v j).1).contMDiff.mdifferentiable (by simp) x
          have hmf := (hd1.hasMFDerivAt.add hd2.hasMFDerivAt).mfderiv
          exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦ L u) hmf
        have hsmul : Manifold.mgradient 𝓘(ℝ, E) (⇑(c a • (v a).1)) x =
            c a • Manifold.mgradient 𝓘(ℝ, E) (⇑(v a).1) x := by
          apply ext_inner_right ℝ; intro u
          rw [real_inner_smul_left, Manifold.inner_mgradient (I := 𝓘(ℝ, E)) u,
            Manifold.inner_mgradient (I := 𝓘(ℝ, E)) u]
          have hd := (v a).1.contMDiff.mdifferentiable (by simp) x
          have hmf := (hd.hasMFDerivAt.const_smul (c a)).mfderiv
          exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦ L u) hmf
        rw [hadd, hsmul, eigen_mgradient_eq hσ₂ (v a).1 x, ih]
    have hev : (∑ j ∈ s, c j • (v j).1) x = ∑ j ∈ s, c j * (v j).1 x := by
      clear hv_sum hgrad_sum
      induction s using Finset.cons_induction with
      | empty => change (0 : ℝ) = 0; rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (c a • (v a).1) x + (∑ j ∈ s, c j • (v j).1) x = _
        rw [ih]; rfl
    rw [hv_sum, hgrad_sum, map_sum, hev]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hof_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) :=
    WithMetric.contMDiff_ofWithMetric
  have hint (j : ι) : Integrable (fun x : KahlerSpace hσ₂ ↦
      c j * (((v j).1 x.ofWithMetric -
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric
          (kahlerGradient hσ₂ (v j).1 x.ofWithMetric)) * w.1 x.ofWithMetric))
      (kahlerVolume hσ₂) := by
    have hf_cont : Continuous (fun x : M ↦
        mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ (v j).1 x)) := by
      have heq : (fun x : M ↦ mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ (v j).1 x)) =
          fun x : M ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) φ₀ x)
            (Manifold.mgradient 𝓘(ℝ, E) (v j).1 x) :=
        funext fun x ↦ by
          rw [← eigen_mgradient_eq hσ₂ (v j).1 x,
            Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑φ₀)]
      rw [heq]
      exact (Manifold.contMDiff_inner_mgradient (n := ∞) φ₀.contMDiff (v j).1.contMDiff).continuous
    exact (continuous_const.mul ((((v j).1.contMDiff.continuous.comp hof_cd.continuous).sub
      (continuous_const.mul (hf_cont.comp hof_cd.continuous))).mul
      (w.1.contMDiff.continuous.comp hof_cd.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [bifurcationForm, hlin]
  rw [eigen_integral_finset_sum s (fun j _ ↦ hint j)]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private theorem bifurcationForm_sum_right [CompactSpace M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (v : kahlerEigenOneSpace hσ₂) (w : ι → kahlerEigenOneSpace hσ₂) :
    bifurcationForm hσ₂ φ₀ v (∑ i ∈ s, c i • w i) =
      ∑ i ∈ s, c i * bifurcationForm hσ₂ φ₀ v (w i) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := eigenRB hσ₂; let _ := eigenCMDRB hσ₂
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hlin (x : M) :
      (v.1 x - (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v.1 x)) *
        (∑ i ∈ s, c i • w i).1 x =
      ∑ i ∈ s, c i * ((v.1 x -
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v.1 x)) * (w i).1 x) := by
    have hw_sum : (∑ i ∈ s, c i • w i).1 = ∑ i ∈ s, c i • (w i).1 := by
      simp only [Submodule.coe_sum, SetLike.val_smul]
    have hev : (∑ i ∈ s, c i • (w i).1) x = ∑ i ∈ s, c i * (w i).1 x := by
      clear hw_sum
      induction s using Finset.cons_induction with
      | empty => change (0 : ℝ) = 0; rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (c a • (w a).1) x + (∑ i ∈ s, c i • (w i).1) x = _
        rw [ih]; rfl
    rw [hw_sum, hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hof_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) :=
    WithMetric.contMDiff_ofWithMetric
  have hint (i : ι) : Integrable (fun x : KahlerSpace hσ₂ ↦
      c i * ((v.1 x.ofWithMetric -
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x.ofWithMetric
          (kahlerGradient hσ₂ v.1 x.ofWithMetric)) * (w i).1 x.ofWithMetric))
      (kahlerVolume hσ₂) := by
    have hf_cont : Continuous (fun x : M ↦ mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v.1 x)) := by
      have heq : (fun x : M ↦ mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v.1 x)) =
          fun x : M ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) φ₀ x)
            (Manifold.mgradient 𝓘(ℝ, E) v.1 x) :=
        funext fun x ↦ by
          rw [← eigen_mgradient_eq hσ₂ v.1 x, Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑φ₀)]
      rw [heq]
      exact (Manifold.contMDiff_inner_mgradient (n := ∞) φ₀.contMDiff v.1.contMDiff).continuous
    exact (continuous_const.mul (((v.1.contMDiff.continuous.comp hof_cd.continuous).sub
      (continuous_const.mul (hf_cont.comp hof_cd.continuous))).mul
      ((w i).1.contMDiff.continuous.comp hof_cd.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [bifurcationForm, hlin]
  rw [eigen_integral_finset_sum s (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- **Invertibility of the bifurcation matrix**: in any basis `b` of `Λ₁(σ₂)`,
`bifurcationMatrixMap` is a linear equivalence `(Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)`. -/
def bifurcationMatrixEquiv [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) {k : ℕ}
    (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂)) :
    (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  LinearEquiv.ofInjectiveEndo (bifurcationMatrixMap hσ₂ φ₀ b) <| by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let v : kahlerEigenOneSpace hσ₂ := ∑ j : Fin k, c j • b j
    have hv0 : bifurcationForm hσ₂ φ₀ v v = 0 := by
      rw [bifurcationForm_sum_right hσ₂ φ₀ Finset.univ c v b]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hci : bifurcationMatrixMap hσ₂ φ₀ b c i = 0 := congrFun hc i
      rw [bifurcationForm_sum_left hσ₂ φ₀ Finset.univ c b (b i)]
      have hcomm : ∑ j : Fin k, c j * bifurcationForm hσ₂ φ₀ (b j) (b i) =
          bifurcationMatrixMap hσ₂ φ₀ b c i := by
        rw [bifurcationMatrixMap_apply]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, hci, mul_zero]
    have hv_eq : v = 0 := by
      by_contra hv_ne
      exact (bifurcationForm_self_pos hσ₁ hσ₂ hKE₂ hφ₀ hv_ne).ne' hv0
    funext i
    have hrep := congrArg (fun u ↦ b.repr u i) hv_eq
    simpa [v, Finset.sum_apply, Finsupp.single_apply] using hrep

@[simp]
theorem bifurcationMatrixEquiv_apply [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) {k : ℕ}
    (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂)) (c : Fin k → ℝ) (i : Fin k) :
    bifurcationMatrixEquiv hσ₁ hσ₂ hKE₂ hφ₀ b c i =
      ∑ j : Fin k, bifurcationForm hσ₂ φ₀ (b j) (b i) * c j := rfl

/-- The inverse of `halfGradFlow ... r` is `halfGradFlow ... (-r)`. -/
theorem halfGradFlow_symm_apply [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (r : ℝ) (x : M) :
    (halfGradFlow hσ₂ hKE₂ v hv r).symm x = halfGradFlow hσ₂ hKE₂ v hv (-r) x := by
  let X := (2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v
  have hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X :=
    isRealHolomorphicField_smul
      (isRealHolomorphicField_kahlerGradientSection_of_mem_kahlerEigenOneSpace hσ₂ hKE₂ hv)
      (2⁻¹ : ℝ)
  apply (halfGradFlow hσ₂ hKE₂ v hv r).injective
  change (halfGradFlow hσ₂ hKE₂ v hv r) ((halfGradFlow hσ₂ hKE₂ v hv r).symm x) =
    (halfGradFlow hσ₂ hKE₂ v hv r) (halfGradFlow hσ₂ hKE₂ v hv (-r) x)
  rw [(halfGradFlow hσ₂ hKE₂ v hv r).apply_symm_apply]
  have hadd : halfGradFlow hσ₂ hKE₂ v hv r (halfGradFlow hσ₂ hKE₂ v hv (-r) x) =
      halfGradFlow hσ₂ hKE₂ v hv (r + -r) x := by
    have h := congrArg (fun Ψ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M ↦ Ψ x)
      (holomorphicFlow_add hσ₂ X hX r (-r))
    exact h.symm
  rw [hadd, add_neg_cancel, halfGradFlow_zero]; rfl

/-- Pointwise derivative at `r = 0` of the pushed-forward flow potential
`r ↦ flowPotential φ₀ v r ((halfGradFlow v r).symm x)`. -/
theorem hasDerivAt_flowPotential_comp_symm_zero [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (x : M) :
    HasDerivAt
      (fun r : ℝ ↦ flowPotential hσ₂ hKE₂ φ₀ v hv r ((halfGradFlow hσ₂ hKE₂ v hv r).symm x))
      (v x - (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let X := (2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v
  have hX_hol : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X :=
    isRealHolomorphicField_smul
      (isRealHolomorphicField_kahlerGradientSection_of_mem_kahlerEigenOneSpace hσ₂ hKE₂ hv)
      (2⁻¹ : ℝ)
  have hX_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := X.contMDiff.of_le (by simp)
  let hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) ⇑X := isCompleteVectorField_of_compactSpace hX_c1
  have hΦ0 : halfGradFlow hσ₂ hKE₂ v hv 0 x = x := by rw [halfGradFlow_zero]; rfl
  have hrew (r : ℝ) :
      flowPotential hσ₂ hKE₂ φ₀ v hv r ((halfGradFlow hσ₂ hKE₂ v hv r).symm x) =
        φ₀ (halfGradFlow hσ₂ hKE₂ v hv (-r) x) -
          ∫ w in (0 : ℝ)..(-r), v (halfGradFlow hσ₂ hKE₂ v hv w x) := by
    rw [flowPotential_apply, halfGradFlow_symm_apply]
    have hcomp (u : ℝ) :
        halfGradFlow hσ₂ hKE₂ v hv u (halfGradFlow hσ₂ hKE₂ v hv (-r) x) =
          halfGradFlow hσ₂ hKE₂ v hv (u - r) x := by
      have h := congrArg (fun Ψ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M ↦ Ψ x)
        (holomorphicFlow_add hσ₂ X hX_hol u (-r))
      have h' : halfGradFlow hσ₂ hKE₂ v hv u (halfGradFlow hσ₂ hKE₂ v hv (-r) x) =
          halfGradFlow hσ₂ hKE₂ v hv (u + -r) x := h.symm
      rwa [← sub_eq_add_neg] at h'
    simp_rw [hcomp]
    rw [intervalIntegral.integral_comp_sub_right (fun w ↦ v (halfGradFlow hσ₂ hKE₂ v hv w x)) r,
      zero_sub, sub_self, intervalIntegral.integral_symm (-r) 0]
    ring
  rw [show (fun r : ℝ ↦ flowPotential hσ₂ hKE₂ φ₀ v hv r ((halfGradFlow hσ₂ hKE₂ v hv r).symm x)) =
      fun r : ℝ ↦ φ₀ (halfGradFlow hσ₂ hKE₂ v hv (-r) x) -
        ∫ w in (0 : ℝ)..(-r), v (halfGradFlow hσ₂ hKE₂ v hv w x) from funext hrew]
  have hflow_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ halfGradFlow hσ₂ hKE₂ v hv t x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X x)) := by
    have hfun : (fun t : ℝ ↦ halfGradFlow hσ₂ hKE₂ v hv t x) =
        fun t : ℝ ↦ globalFlow ⇑X hX_c1 hc t x :=
      funext fun t ↦ holomorphicFlow_apply hσ₂ X hX_hol t x
    rw [hfun]
    have h0 : globalFlow ⇑X hX_c1 hc 0 x = x := by
      rw [← holomorphicFlow_apply hσ₂ X hX_hol 0 x, holomorphicFlow_zero]; rfl
    have hint := isMIntegralCurve_globalFlow hX_c1 hc x 0
    dsimp only at hint
    rw [h0] at hint
    exact hint
  have hφ_flow : HasDerivAt (fun t : ℝ ↦ φ₀ (halfGradFlow hσ₂ hKE₂ v hv t x))
      ((2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) 0 := by
    have hφm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ₀ (halfGradFlow hσ₂ hKE₂ v hv 0 x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ₀ x) := by
      rw [hΦ0]; exact (φ₀.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
    have hcomp := hφm.comp 0 hflow_deriv
    have hfderiv : HasFDerivAt (fun t : ℝ ↦ φ₀ (halfGradFlow hσ₂ hKE₂ v hv t x))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ₀ x).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X x))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    rw [hasDerivAt_iff_hasFDerivAt]
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ
        ((2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ₀ x).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X x)) := by
      ext
      change (1 : ℝ) * ((2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) =
        mvfderiv 𝓘(ℝ, E) φ₀ x ((1 : ℝ) • ((2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v x))
      rw [one_mul, one_smul, map_smul, smul_eq_mul, kahlerGradientSection_apply]
    rwa [hclm]
  have hφ_flow' : HasDerivAt (fun t : ℝ ↦ φ₀ (halfGradFlow hσ₂ hKE₂ v hv t x))
      ((2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) (-0) := by
    rwa [neg_zero]
  have h1 : HasDerivAt (fun r : ℝ ↦ φ₀ (halfGradFlow hσ₂ hKE₂ v hv (-r) x))
      (-((2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x))) 0 := by
    have hcomp := hφ_flow'.comp 0 (hasDerivAt_neg (0 : ℝ))
    refine hcomp.congr_deriv ?_; ring
  have hv_cont : Continuous (fun w : ℝ ↦ v (halfGradFlow hσ₂ hKE₂ v hv w x)) :=
    v.contMDiff.continuous.comp ((contMDiff_halfGradFlow_uncurry hσ₂ hKE₂ v hv).continuous.comp
      (continuous_id.prodMk continuous_const))
  have h2_raw : HasDerivAt (fun t : ℝ ↦ ∫ w in (0 : ℝ)..t, v (halfGradFlow hσ₂ hKE₂ v hv w x))
      (v x) (-0) := by
    rw [neg_zero]
    have h := intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 0)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt
    rwa [hΦ0] at h
  have h2 : HasDerivAt (fun r : ℝ ↦ ∫ w in (0 : ℝ)..(-r), v (halfGradFlow hσ₂ hKE₂ v hv w x))
      (-v x) 0 := by
    have hcomp := h2_raw.comp 0 (hasDerivAt_neg (0 : ℝ))
    refine hcomp.congr_deriv ?_; ring
  have hsub := h1.sub h2
  refine hsub.congr_deriv ?_; ring

end EigenOneBifurcation

end BandoMabuchi
end TauCeti

end
