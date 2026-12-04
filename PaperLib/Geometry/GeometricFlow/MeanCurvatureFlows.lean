/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlow.MinimalCMCSubmanifolds
public import PaperLib.Geometry.Riemannian.SelfShrinker
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth and Rescaled Mean Curvature Flow

Theory under standard Lean axioms of induced mean curvature for smooth immersions into
Riemannian manifolds and Euclidean spaces, parametrized smooth mean curvature flow (MCF),
normal-velocity MCF, parabolic rescaling, Huisken's type-I rescaled MCF, and non-degenerate
positive and negative round-sphere witnesses. Self-similar solitons live in
`PaperLib.Geometry.GeometricFlow.MeanCurvatureSolitons`, and weak formulations (Huisken
Gaussian area, Colding–Minicozzi entropy, Brakke flows, level-set MCF, and smooth/weak IMCF)
live in `PaperLib.Geometry.GeometricFlow.WeakCurvatureFlows`.

## Main declarations

* **Induced mean curvature**: `CurvatureFlows.inducedMeanCurvature`,
  `CurvatureFlows.euclideanMeanCurvature`, `CurvatureFlows.euclideanMeanCurvature_smul_add`,
  `CurvatureFlows.euclideanMeanCurvature_sphere_radius`,
  `CurvatureFlows.euclideanMeanCurvature_curve`.
* **Smooth and rescaled MCF**: `CurvatureFlows.IsSmoothMeanCurvatureFlowOn`,
  `CurvatureFlows.IsNormalMeanCurvatureFlowOn`, `CurvatureFlows.huiskenRescale`,
  `CurvatureFlows.IsRescaledMeanCurvatureFlowOn`,
  `CurvatureFlows.IsNormalRescaledMeanCurvatureFlowOn`,
  `CurvatureFlows.IsSmoothMeanCurvatureFlowOn.parabolicRescale`,
  `CurvatureFlows.IsSmoothMeanCurvatureFlowOn.huiskenRescale_flow`.
* **Witnesses**: `CurvatureFlows.isSmoothMeanCurvatureFlowOn_shrinkingSphere`,
  `CurvatureFlows.isRescaledMeanCurvatureFlowOn_huiskenRescale_shrinkingSphere`,
  `CurvatureFlows.not_isNormalMeanCurvatureFlowOn_static_sphere`,
  `CurvatureFlows.not_isSmoothMeanCurvatureFlowOn_static_sphere`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module Set
open PaperLib.Geometry.MinimalSurface
  TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.CurvatureFlows

private lemma starProjection_orth_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K₁ K₂ : Submodule ℝ E} (h : K₁ = K₂) (v : E) :
    K₁ᗮ.starProjection v = K₂ᗮ.starProjection v := by subst h; rfl

private lemma injective_mfderiv_of_inner {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} {x : M₁}
    (hi : ∀ u v : TangentSpace I₁ x,
      inner ℝ (mfderiv I₁ I₂ f x u) (mfderiv I₁ I₂ f x v) = inner ℝ u v) :
    Function.Injective (mfderiv I₁ I₂ f x) := fun u v huv ↦ by
  have h0 : inner ℝ (u - v) (u - v) = 0 := by rw [← hi, map_sub, huv, sub_self, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

section MvfHelpers
variable {E_N H_N N E : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
  {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma injective_mfderiv_iff_mvfderiv {f : N → E} {x : N} :
    Function.Injective (mfderiv I_N 𝓘(ℝ, E) f x) ↔ Function.Injective (mvfderiv I_N f x) :=
  ⟨fun h ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).injective.comp h,
    fun h _ _ huv ↦ h (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) huv)⟩

private lemma mvfderiv_smul_add {f : N → E} {x : N} (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x)
    (c : ℝ) (b : E) : mvfderiv I_N (fun y ↦ c • f y + b) x = c • mvfderiv I_N f x := by
  have haff : HasFDerivAt (fun z : E ↦ c • z + b) (c • ContinuousLinearMap.id ℝ E) (f x) :=
    ((hasFDerivAt_id (f x)).const_smul c).add_const b
  ext v; exact DFunLike.congr_fun (haff.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv v

private lemma injective_mvfderiv_smul_add {f : N → E} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x) (hinj : Function.Injective (mvfderiv I_N f x))
    {c : ℝ} (hc : c ≠ 0) (b : E) :
    Function.Injective (mvfderiv I_N (fun y ↦ c • f y + b) x) := fun u v huv ↦ by
  rw [mvfderiv_smul_add hf c b] at huv; exact hinj (smul_right_injective E hc huv)

private lemma range_mvfderiv_smul_add {f : N → E} {x : N} (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x)
    {c : ℝ} (hc : c ≠ 0) (b : E) :
    LinearMap.range (mvfderiv I_N (fun y ↦ c • f y + b) x).toLinearMap =
      LinearMap.range (mvfderiv I_N f x).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mvfderiv_smul_add hf c b, smul_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨c • u, by rw [map_smul, hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hu]⟩⟩

end MvfHelpers

private lemma mvfderiv_real_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {y : ℝ} (hγ : DifferentiableAt ℝ γ y) (v : TangentSpace 𝓘(ℝ, ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ) γ y v = NormedSpace.fromTangentSpace y v • deriv γ y := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hγ.hasDerivAt.hasFDerivAt.fderiv]; simp

private lemma injective_mvfderiv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {y : ℝ} (hγ : DifferentiableAt ℝ γ y) (hreg : deriv γ y ≠ 0) :
    Function.Injective (mvfderiv 𝓘(ℝ, ℝ) γ y) := fun a b hab ↦ by
  rw [mvfderiv_real_apply hγ, mvfderiv_real_apply hγ] at hab
  exact (NormedSpace.fromTangentSpace y).injective (smul_left_injective ℝ hreg hab)

private lemma withMetric_t2Space {E_N H_N N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
    [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N]
    [ChartedSpace H_N N] [T2Space N] [IsManifold I_N ∞ N]
    (g : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)) :
    T2Space (WithMetric g) :=
  (WithMetric.diffeomorph g ∞).toHomeomorph.isEmbedding.t2Space

/-! ### 1. Induced Mean Curvature, Smooth MCF, and Huisken Rescaled MCF -/

section AmbientRiemannianMCF

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]

/-- Ambient mean curvature vector `H_f(x) ∈ T_{f(x)} M` of a `C^∞` immersion `f : N → M`,
computed with respect to the induced pullback metric `f^* g_M` on `N` (`0` otherwise). -/
def inducedMeanCurvature (f : N → M) (x : N) : TangentSpace I_M (f x) :=
  @dite (TangentSpace I_M (f x))
    (ContMDiff I_N I_M ∞ f ∧ ∀ y : N, Function.Injective (mfderiv I_N I_M f y))
    (Classical.propDecidable _)
    (fun h ↦
      let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I_M) (n := ∞) (F := E_M) (V := fun y : M ↦ TangentSpace I_M y)
      let gf := gM.pullback f (by simpa using h.1) h.2
      let _ : IsManifold I_M 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      immersionMeanCurvature I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf))
        (WithMetric.toWithMetric gf x))
    (fun _ ↦ 0)

theorem inducedMeanCurvature_def (f : N → M) (x : N) :
    inducedMeanCurvature I_N I_M f x =
      @dite (TangentSpace I_M (f x))
        (ContMDiff I_N I_M ∞ f ∧ ∀ y : N, Function.Injective (mfderiv I_N I_M f y))
        (Classical.propDecidable _)
        (fun h ↦
          let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
            (IB := I_M) (n := ∞) (F := E_M) (V := fun y : M ↦ TangentSpace I_M y)
          let gf := gM.pullback f (by simpa using h.1) h.2
          let _ : IsManifold I_M 2 M := IsManifold.of_le (n := ∞) (by simp)
          let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
            IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
          immersionMeanCurvature I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf))
            (WithMetric.toWithMetric gf x))
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `inducedMeanCurvature` on a `C^∞` immersion via the pullback metric. -/
theorem inducedMeanCurvature_of_immersion [IsManifold I_M 2 M]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]
    {f : N → M} (hf : ContMDiff I_N I_M ∞ f)
    (hinj : ∀ y : N, Function.Injective (mfderiv I_N I_M f y)) (x : N) :
    let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I_M) (n := ∞) (F := E_M) (V := fun y : M ↦ TangentSpace I_M y)
    let gf := gM.pullback f (by simpa using hf) hinj
    inducedMeanCurvature I_N I_M f x =
      immersionMeanCurvature I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf))
        (WithMetric.toWithMetric gf x) := by
  rw [inducedMeanCurvature_def]; exact dite_eq_left ⟨hf, hinj⟩

/-- `inducedMeanCurvature` always lies in the normal space `(df_x(T_x N))ᗮ`. -/
theorem inducedMeanCurvature_mem_orthogonal (f : N → M) (x : N) :
    inducedMeanCurvature I_N I_M f x ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ := by
  by_cases h : ContMDiff I_N I_M ∞ f ∧ ∀ y : N, Function.Injective (mfderiv I_N I_M f y)
  · let _ : IsManifold I_M 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    rw [inducedMeanCurvature_of_immersion I_N I_M h.1 h.2 x]
    let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I_M) (n := ∞) (F := E_M) (V := fun y : M ↦ TangentSpace I_M y)
    let gf := gM.pullback f (by simpa using h.1) h.2
    have hrange : LinearMap.range (mfderiv I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf))
        (WithMetric.toWithMetric gf x)).toLinearMap =
        LinearMap.range (mfderiv I_N I_M f x).toLinearMap := by
      ext w; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        WithMetric.mfderiv_comp_ofWithMetric, WithMetric.mfderiv_ofWithMetric]; rfl
    simpa only [hrange] using immersionMeanCurvature_mem_orthogonal I_N I_M
      (f ∘ WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x)
  · rw [show inducedMeanCurvature I_N I_M f x = 0 by
      rw [inducedMeanCurvature_def]
      exact (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hc ↦ absurd hc h]
    exact Submodule.zero_mem _

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)] in
private lemma immersionMeanCurvature_withMetric_congr [IsManifold I_M 2 M]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]
    {g₁ g₂ : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)}
    (hg : g₁ = g₂) (f : N → M) (x : N) :
    immersionMeanCurvature I_N I_M (f ∘ WithMetric.ofWithMetric (g := g₁))
        (WithMetric.toWithMetric g₁ x) =
      immersionMeanCurvature I_N I_M (f ∘ WithMetric.ofWithMetric (g := g₂))
        (WithMetric.toWithMetric g₂ x) := by subst hg; rfl

/-- Local Riemannian isometry covariance of `inducedMeanCurvature`. -/
theorem inducedMeanCurvature_comp_isometry [I_N.Boundaryless] [T2Space N]
    {E_M' : Type*} [NormedAddCommGroup E_M'] [NormedSpace ℝ E_M'] [FiniteDimensional ℝ E_M']
    {H_M' : Type*} [TopologicalSpace H_M'] (I_M' : ModelWithCorners ℝ E_M' H_M')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I_M' ∞ M']
    [RiemannianBundle (fun z : M' ↦ TangentSpace I_M' z)]
    [IsContMDiffRiemannianBundle I_M' ∞ E_M' (fun z : M' ↦ TangentSpace I_M' z)]
    {Φ : M → M'} (hΦ : IsLocalRiemannianIsometry I_M I_M' Φ) (hΦ_inf : ContMDiff I_M I_M' ∞ Φ)
    {f : N → M} (hf : ContMDiff I_N I_M ∞ f)
    (hinj : ∀ y : N, Function.Injective (mfderiv I_N I_M f y)) (x : N) :
    inducedMeanCurvature I_N I_M' (Φ ∘ f) x =
      mfderiv I_M I_M' Φ (f x) (inducedMeanCurvature I_N I_M f x) := by
  let _ : IsManifold I_M 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I_M' 2 M' := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_M' 1 E_M' (fun z : M' ↦ TangentSpace I_M' z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hΦf : ContMDiff I_N I_M' ∞ (Φ ∘ f) := hΦ_inf.comp hf
  have hΦf_inj : ∀ y : N, Function.Injective (mfderiv I_N I_M' (Φ ∘ f) y) := fun y ↦ by
    rw [((hΦ_inf.mdifferentiable (by simp) (f y)).hasMFDerivAt.comp y
      (hf.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv]
    exact (injective_mfderiv_of_inner (hΦ.inner_mfderiv (f y))).comp (hinj y)
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I_M) (n := ∞) (F := E_M) (V := fun y : M ↦ TangentSpace I_M y)
  let gM' := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I_M') (n := ∞) (F := E_M') (V := fun z : M' ↦ TangentSpace I_M' z)
  let gf := gM.pullback f (by simpa using hf) hinj
  have hgeq : gM'.pullback (Φ ∘ f) (by simpa using hΦf) hΦf_inj = gf :=
    ContMDiffRiemannianMetric.ext fun y u v ↦ by
      rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.pullback_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        ((hΦ_inf.mdifferentiable (by simp) (f y)).hasMFDerivAt.comp y
          (hf.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv]
      exact hΦ.inner_mfderiv (f y) (mfderiv I_N I_M f y u) (mfderiv I_N I_M f y v)
  have : T2Space (WithMetric gf) := withMetric_t2Space gf
  rw [inducedMeanCurvature_of_immersion I_N I_M' hΦf hΦf_inj x,
    inducedMeanCurvature_of_immersion I_N I_M hf hinj x,
    immersionMeanCurvature_withMetric_congr I_N I_M' hgeq (Φ ∘ f) x]
  exact immersionMeanCurvature_comp_isometry I_N I_M I_M' hΦ
    ((hf.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric) (WithMetric.toWithMetric gf x)

private lemma riemannianBundle_ext {B : Type*} {V : B → Type*} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] {r₁ r₂ : RiemannianBundle V}
    (h : ∀ b u v, r₁.g.inner b u v = r₂.g.inner b u v) : r₁ = r₂ := by
  rcases r₁ with ⟨⟨_, _, _, _, _⟩⟩; rcases r₂ with ⟨⟨_, _, _, _, _⟩⟩
  congr 2; funext b; ext u v; exact h b u v

private lemma laplaceBeltrami_congr_rb
    (rb₁ rb₂ : RiemannianBundle (fun x : N ↦ TangentSpace I_N x))
    (h₁ : let _ := rb₁; IsContMDiffRiemannianBundle I_N 1 E_N (fun x : N ↦ TangentSpace I_N x))
    (h₂ : let _ := rb₂; IsContMDiffRiemannianBundle I_N 1 E_N (fun x : N ↦ TangentSpace I_N x))
    (hrb : rb₁ = rb₂) (φ : N → ℝ) (x : N) :
    (let _ := rb₁; let _ := h₁; laplaceBeltrami I_N φ x) =
      (let _ := rb₂; let _ := h₂; laplaceBeltrami I_N φ x) := by subst hrb; rfl

private lemma laplaceBeltrami_withMetric_eq_of_eq
    [rb : RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
    (gf : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    (hgf : gf = ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I_N) (n := ∞) (F := E_N) (V := fun y : N ↦ TangentSpace I_N y))
    {φ : N → ℝ} {x : N} (hφ : ContMDiffAt I_N 𝓘(ℝ, ℝ) 2 φ x) :
    laplaceBeltrami I_N (φ ∘ WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x) =
      laplaceBeltrami I_N φ x := by
  have h1 := WithMetric.laplaceBeltrami_comp_ofWithMetric (I := I_N) gf (by simp) hφ
  subst hgf
  let g0 := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I_N) (n := ∞) (F := E_N) (V := fun y : N ↦ TangentSpace I_N y)
  have hrb : RiemannianBundle.mk g0.toRiemannianMetric = rb :=
    riemannianBundle_ext fun y u v ↦
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner (IB := I_N) (n := ∞)
        (F := E_N) (V := fun z : N ↦ TangentSpace I_N z) y u v
  exact h1.trans (laplaceBeltrami_congr_rb I_N ⟨g0.toRiemannianMetric⟩ rb _ _ hrb φ x)

/-- On a smooth Riemannian manifold `N`, `inducedMeanCurvature` coincides with
`immersionMeanCurvature` for every `C^∞` isometric immersion `f : N → M`. -/
theorem inducedMeanCurvature_eq_immersionMeanCurvature [I_N.Boundaryless] [T2Space N]
    [I_M.Boundaryless] [IsManifold I_M 2 M]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]
    [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
    {f : N → M} (hf : IsIsometricImmersion I_N I_M ∞ f) (x : N) :
    inducedMeanCurvature I_N I_M f x = immersionMeanCurvature I_N I_M f x := by
  have hf_inf : ContMDiff I_N I_M ∞ f := hf.contMDiff
  have hinj : ∀ y : N, Function.Injective (mfderiv I_N I_M f y) := fun y ↦
    injective_mfderiv_of_inner (hf.inner_mfderiv y)
  rw [inducedMeanCurvature_of_immersion I_N I_M hf_inf hinj x]
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I_M) (n := ∞) (F := E_M) (V := fun y : M ↦ TangentSpace I_M y)
  let gf := gM.pullback f (by simpa using hf_inf) hinj
  have : T2Space (WithMetric gf) := withMetric_t2Space gf
  have hiso_wm : IsIsometricImmersion I_N I_M 2 (f ∘ WithMetric.ofWithMetric (g := gf)) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨(hf_inf.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric, fun y v w ↦ ?_⟩
    rw [WithMetric.inner_def, ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      WithMetric.mfderiv_comp_ofWithMetric]; rfl
  let x' : WithMetric gf := WithMetric.toWithMetric gf x
  have hgf_eq : gf = ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I_N) (n := ∞) (F := E_N) (V := fun y : N ↦ TangentSpace I_N y) :=
    ContMDiffRiemannianMetric.ext fun y u v ↦ by
      rw [ContMDiffRiemannianMetric.pullback_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      exact hf.inner_mfderiv y u v
  rw [immersionMeanCurvature_eq_tensionField (I_N := I_N) (I_M := I_M) hiso_wm x',
    immersionMeanCurvature_eq_tensionField (I_N := I_N) (I_M := I_M) (hf.of_le (by simp)) x]
  let bN := stdOrthonormalBasis ℝ (TangentSpace I_N x)
  let eW : TangentSpace I_N x ≃ₗᵢ[ℝ] TangentSpace I_N x' :=
    { toFun := fun v ↦ (v : E_N), invFun := fun v ↦ (v : E_N)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      norm_map' := fun v ↦ by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def,
          WithMetric.mfderiv_ofWithMetric_apply]
        change √(gf.inner x v v) = √⟪v, v⟫_ℝ
        have h1 : gf.inner x v v =
            (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
              (IB := I_N) (n := ∞) (F := E_N) (V := fun y : N ↦ TangentSpace I_N y)).inner x
              v v := by rw [hgf_eq]
        rw [h1, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl }
  rw [eq_tensionField_iff (hf_inf.of_le (by simp)).contMDiffAt bN]
  intro u hu
  have hlap := laplaceBeltrami_comp_manifold (I := I_N) (J := I_M)
    ((hf_inf.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric).contMDiffAt hu (bN.map eW)
  have hlapN := laplaceBeltrami_comp_manifold (I := I_N) (J := I_M)
    (hf_inf.of_le (by simp)).contMDiffAt hu bN
  have hcomp_lap := laplaceBeltrami_withMetric_eq_of_eq I_N gf hgf_eq
    (hu.comp x (hf_inf.of_le (by simp)).contMDiffAt)
  rw [Function.comp_assoc] at hcomp_lap
  have hsum_eq :
      ∑ i, hessian I_M u (f x)
          (mfderiv I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf)) x' (bN.map eW i))
          (mfderiv I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf)) x' (bN.map eW i)) =
      ∑ i, hessian I_M u (f x) (mfderiv I_N I_M f x (bN i)) (mfderiv I_N I_M f x (bN i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show mfderiv I_N I_M (f ∘ WithMetric.ofWithMetric (g := gf)) x' (bN.map eW i) =
          mfderiv I_N I_M f x (bN i) by
        rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
          WithMetric.mfderiv_ofWithMetric_apply]; rfl]
  dsimp only [x', Function.comp_apply, WithMetric.toWithMetric] at hlap hcomp_lap hsum_eq ⊢
  linarith [hlap, hlapN, hcomp_lap, hsum_eq]

/-- **Smooth (parametrized) mean curvature flow** on `s ⊆ ℝ`: a jointly `C^∞` family of immersions
`F : ℝ → N → M` solving `∂_t F(t, x) = H_{F(t)}(x)` for all `t ∈ s` and `x ∈ N`. -/
def IsSmoothMeanCurvatureFlowOn (F : ℝ → N → M) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I_N) I_M ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
    (∀ t ∈ s, ∀ x : N, Function.Injective (mfderiv I_N I_M (F t) x)) ∧
    ∀ t ∈ s, ∀ x : N,
      HasMFDerivAt 𝓘(ℝ, ℝ) I_M (fun τ ↦ F τ x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (inducedMeanCurvature I_N I_M (F t) x))

variable {I_N I_M}

@[grind =]
theorem isSmoothMeanCurvatureFlowOn_iff {F : ℝ → N → M} {s : Set ℝ} :
    IsSmoothMeanCurvatureFlowOn I_N I_M F s ↔
      ContMDiffOn (𝓘(ℝ).prod I_N) I_M ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
        (∀ t ∈ s, ∀ x : N, Function.Injective (mfderiv I_N I_M (F t) x)) ∧
        ∀ t ∈ s, ∀ x : N,
          HasMFDerivAt 𝓘(ℝ, ℝ) I_M (fun τ ↦ F τ x) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (inducedMeanCurvature I_N I_M (F t) x)) := Iff.rfl

/-- Restricting the time domain preserves `IsSmoothMeanCurvatureFlowOn`. -/
theorem IsSmoothMeanCurvatureFlowOn.mono {F : ℝ → N → M} {s s' : Set ℝ}
    (hF : IsSmoothMeanCurvatureFlowOn I_N I_M F s) (hsub : s' ⊆ s) :
    IsSmoothMeanCurvatureFlowOn I_N I_M F s' :=
  ⟨hF.1.mono (Set.prod_mono hsub Subset.rfl), fun t ht ↦ hF.2.1 t (hsub ht),
    fun t ht ↦ hF.2.2 t (hsub ht)⟩

/-- Each time slice `F t` (`t ∈ s`) of a smooth mean curvature flow is `C^∞`. -/
theorem IsSmoothMeanCurvatureFlowOn.contMDiff_slice {F : ℝ → N → M} {s : Set ℝ}
    (hF : IsSmoothMeanCurvatureFlowOn I_N I_M F s) {t : ℝ} (ht : t ∈ s) :
    ContMDiff I_N I_M ∞ (F t) :=
  contMDiffOn_univ.mp <| hF.1.comp
    ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn fun x _ ↦ ⟨ht, Set.mem_univ x⟩

/-- **Static equivalence with minimal immersions**: a `C^∞` isometric immersion `f : N → M` defines
a time-independent smooth MCF on a nonempty time set `s` if and only if `f` is minimal. -/
theorem isSmoothMeanCurvatureFlowOn_const_time_iff [I_N.Boundaryless] [T2Space N]
    [I_M.Boundaryless] [IsManifold I_M 2 M]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]
    [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
    {f : N → M} (hf : IsIsometricImmersion I_N I_M ∞ f) {s : Set ℝ} (hs : s.Nonempty) :
    IsSmoothMeanCurvatureFlowOn I_N I_M (fun _ ↦ f) s ↔
      IsMinimalImmersion (I_N := I_N) (I_M := I_M) f := by
  rw [isMinimalImmersion_iff]
  refine ⟨fun hF ↦ ?_, fun ⟨_, hmin⟩ ↦ ⟨(hf.contMDiff.comp contMDiff_snd).contMDiffOn,
    fun _ _ y ↦ injective_mfderiv_of_inner (hf.inner_mfderiv y), fun t _ x ↦ by
      rw [inducedMeanCurvature_eq_immersionMeanCurvature I_N I_M hf x, hmin x,
        ContinuousLinearMap.smulRight_zero]
      exact hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I_M) (f x) t⟩⟩
  obtain ⟨t₀, ht₀⟩ := hs; refine ⟨hf.of_le (by simp), fun x ↦ ?_⟩
  have h0 := DFunLike.congr_fun ((hF.2.2 t₀ ht₀ x).mfderiv.symm.trans
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I_M) (f x) t₀).mfderiv) (1 : ℝ)
  change (1 : ℝ) • inducedMeanCurvature I_N I_M f x = 0 at h0
  rw [one_smul, inducedMeanCurvature_eq_immersionMeanCurvature I_N I_M hf x] at h0; exact h0

/-- **Ambient isometry invariance of smooth MCF**: post-composing a smooth MCF with a `C^∞` local
Riemannian isometry yields a smooth MCF in the target manifold. -/
theorem IsSmoothMeanCurvatureFlowOn.comp_isometry [I_N.Boundaryless] [T2Space N]
    {E_M' : Type*} [NormedAddCommGroup E_M'] [NormedSpace ℝ E_M'] [FiniteDimensional ℝ E_M']
    {H_M' : Type*} [TopologicalSpace H_M'] {I_M' : ModelWithCorners ℝ E_M' H_M'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I_M' ∞ M']
    [RiemannianBundle (fun z : M' ↦ TangentSpace I_M' z)]
    [IsContMDiffRiemannianBundle I_M' ∞ E_M' (fun z : M' ↦ TangentSpace I_M' z)]
    {Φ : M → M'} (hΦ : IsLocalRiemannianIsometry I_M I_M' Φ) (hΦ_inf : ContMDiff I_M I_M' ∞ Φ)
    {F : ℝ → N → M} {s : Set ℝ} (hF : IsSmoothMeanCurvatureFlowOn I_N I_M F s) :
    IsSmoothMeanCurvatureFlowOn I_N I_M' (fun t x ↦ Φ (F t x)) s := by
  refine ⟨hΦ_inf.comp_contMDiffOn hF.1, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · change Function.Injective (mfderiv I_N I_M' (Φ ∘ F t) x)
    rw [((hΦ_inf.mdifferentiable (by simp) (F t x)).hasMFDerivAt.comp x
      ((hF.contMDiff_slice ht).mdifferentiable (by simp) x).hasMFDerivAt).mfderiv]
    exact (injective_mfderiv_of_inner (hΦ.inner_mfderiv (F t x))).comp (hF.2.1 t ht x)
  · refine ((hΦ_inf.mdifferentiable (by simp) (F t x)).hasMFDerivAt.comp t
      (hF.2.2 t ht x)).congr_mfderiv (ContinuousLinearMap.ext fun v : ℝ ↦ ?_)
    change mfderiv I_M I_M' Φ (F t x) (v • inducedMeanCurvature I_N I_M (F t) x) =
      v • inducedMeanCurvature I_N I_M' (Φ ∘ F t) x
    rw [map_smul, inducedMeanCurvature_comp_isometry I_N I_M I_M' hΦ hΦ_inf
      (hF.contMDiff_slice ht) (hF.2.1 t ht) x]

end AmbientRiemannianMCF

section EuclideanMCFAndSolitons

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euclidean-valued induced mean curvature vector `H_f(x) ∈ E` of a `C^∞` immersion `f : N → E`. -/
def euclideanMeanCurvature (f : N → E) (x : N) : E :=
  NormedSpace.fromTangentSpace (f x) (inducedMeanCurvature I_N 𝓘(ℝ, E) f x)

theorem euclideanMeanCurvature_def (f : N → E) (x : N) :
    euclideanMeanCurvature I_N f x =
      NormedSpace.fromTangentSpace (f x) (inducedMeanCurvature I_N 𝓘(ℝ, E) f x) := by rfl

@[simp, grind =]
theorem euclideanMeanCurvature_apply (f : N → E) (x : N) :
    euclideanMeanCurvature I_N f x =
      NormedSpace.fromTangentSpace (f x) (inducedMeanCurvature I_N 𝓘(ℝ, E) f x) := by rfl

/-- `euclideanMeanCurvature` lies in the orthogonal complement of `mvfderiv I_N f x`. -/
theorem euclideanMeanCurvature_mem_orthogonal (f : N → E) (x : N) :
    euclideanMeanCurvature I_N f x ∈ (LinearMap.range (mvfderiv I_N f x).toLinearMap)ᗮ := by
  have hmem := inducedMeanCurvature_mem_orthogonal I_N 𝓘(ℝ, E) f x
  rw [Submodule.mem_orthogonal] at hmem ⊢; rintro _ ⟨v, rfl⟩; exact hmem _ ⟨v, rfl⟩

/-- In Euclidean space, `euclideanMeanCurvature` equals `CovariantDerivative.manifoldMeanCurvature`
computed with respect to the induced pullback metric. -/
theorem euclideanMeanCurvature_eq_manifoldMeanCurvature [I_N.Boundaryless] [T2Space N]
    {f : N → E} (hf : ContMDiff I_N 𝓘(ℝ, E) ∞ f)
    (hinj : ∀ y : N, Function.Injective (mfderiv I_N 𝓘(ℝ, E) f y)) (x : N) :
    let gE := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)
    let gf := gE.pullback f (by simpa using hf) hinj
    euclideanMeanCurvature I_N f x =
      CovariantDerivative.manifoldMeanCurvature I_N
        (f ∘ WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x) := by
  let gE := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)
  let gf := gE.pullback f (by simpa using hf) hinj
  have : T2Space (WithMetric gf) := withMetric_t2Space gf
  rw [euclideanMeanCurvature_apply, inducedMeanCurvature_of_immersion I_N 𝓘(ℝ, E) hf hinj x]
  have hiso : IsIsometricImmersion I_N 𝓘(ℝ, E) 2 (f ∘ WithMetric.ofWithMetric (g := gf)) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨(hf.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric, fun y v w ↦ ?_⟩
    rw [WithMetric.inner_def, Bundle.ContMDiffRiemannianMetric.pullback_inner,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      WithMetric.mfderiv_comp_ofWithMetric]; rfl
  exact (congrArg (NormedSpace.fromTangentSpace (f x))
      (immersionMeanCurvature_eq_tensionField (I_N := I_N) (I_M := 𝓘(ℝ, E)) hiso
        (WithMetric.toWithMetric gf x))).trans
    (fromTangentSpace_tensionField_eq_manifoldMeanCurvature (I := I_N)
      (f ∘ WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x))

omit [FiniteDimensional ℝ E_N] in
private lemma mdifferentiableAt_withMetric_section
    (g : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    {V : Π y : N, TangentSpace I_N y} {x : N} (hV : MDifferentiableAt I_N I_N.tangent (T% V) x) :
    MDifferentiableAt I_N I_N.tangent
      (T% (fun y : WithMetric g ↦
        mfderiv I_N I_N (WithMetric.toWithMetric g) y.ofWithMetric (V y.ofWithMetric)))
      (WithMetric.toWithMetric g x) := by
  have h1 : ContMDiff I_N.tangent I_N.tangent 1
      (tangentMap I_N I_N (WithMetric.toWithMetric g)) :=
    (WithMetric.contMDiff_toWithMetric (g := g) (k := (2 : ℕ∞))).contMDiff_tangentMap (m := 1)
      (by norm_cast)
  exact ((h1.mdifferentiable one_ne_zero (T% V x)).comp x hV).comp (WithMetric.toWithMetric g x)
    (WithMetric.hasMFDerivAt_ofWithMetric (WithMetric.toWithMetric g x)).mdifferentiableAt

private lemma leviCivitaConnection_withMetric_eq
    (g : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    {V : Π y : N, TangentSpace I_N y} {x : N} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I_N x) :
    mfderiv I_N I_N (WithMetric.ofWithMetric (g := g)) (WithMetric.toWithMetric g x)
      (CovariantDerivative.leviCivitaConnection I_N (WithMetric g)
        (fun y : WithMetric g ↦
          mfderiv I_N I_N (WithMetric.toWithMetric g) y.ofWithMetric (V y.ofWithMetric))
        (WithMetric.toWithMetric g x) (mfderiv I_N I_N (WithMetric.toWithMetric g) x u)) =
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
          ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩;
        CovariantDerivative.leviCivitaConnection I_N N V x u) := by
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
    ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  let Φ : RiemannianIsometry I_N I_N (WithMetric g) N :=
    { toDiffeomorph := WithMetric.diffeomorph g ∞
      inner_mfderiv' := fun y v w ↦ by
        rw [WithMetric.coe_diffeomorph (g := g) ∞, WithMetric.inner_def]; rfl }
  have hΦ_coe : (Φ : WithMetric g → N) = WithMetric.ofWithMetric :=
    WithMetric.coe_diffeomorph (g := g) ∞
  have hmp : VectorField.mpullback I_N I_N Φ V = fun y : WithMetric g ↦
      mfderiv I_N I_N (WithMetric.toWithMetric g) y.ofWithMetric (V y.ofWithMetric) := by
    funext y
    apply Φ.isLocalRiemannianIsometry.mfderiv_injective y
    rw [Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback, hΦ_coe]
    exact (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric
      y.ofWithMetric (V y.ofWithMetric)).symm
  have hV' : MDiffAt (T% V) (Φ (WithMetric.toWithMetric g x)) := by
    simpa [hΦ_coe] using hV
  have h := Φ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
    (x := WithMetric.toWithMetric g x) hV' (mfderiv I_N I_N (WithMetric.toWithMetric g) x u)
  rw [hmp, hΦ_coe, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x u] at h
  exact h

omit [FiniteDimensional ℝ E] in
private lemma manifoldSecondFundamentalForm_smul_add
    {f : N → E} (hf : ContMDiff I_N 𝓘(ℝ, E) ∞ f)
    {c : ℝ} (hc : c ≠ 0) (b : E)
    (gf gf' : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    (hgf' : gf' = gf.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc))
    (x : N) (ux : TangentSpace I_N x) :
    CovariantDerivative.manifoldSecondFundamentalForm I_N
      ((fun y ↦ c • f y + b) ∘ WithMetric.ofWithMetric (g := gf')) (WithMetric.toWithMetric gf' x)
      (mfderiv I_N I_N (WithMetric.toWithMetric gf') x ux)
      (mfderiv I_N I_N (WithMetric.toWithMetric gf') x ux) =
    c • CovariantDerivative.manifoldSecondFundamentalForm I_N
      (f ∘ WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x)
      (mfderiv I_N I_N (WithMetric.toWithMetric gf) x ux)
      (mfderiv I_N I_N (WithMetric.toWithMetric gf) x ux) := by
  let f' : N → E := fun y ↦ c • f y + b
  have hf' : ContMDiff I_N 𝓘(ℝ, E) ∞ f' :=
    ((contDiff_const_smul c).add contDiff_const).contMDiff.comp hf
  have hmf' (y : N) : mvfderiv I_N f' y = c • mvfderiv I_N f y :=
    mvfderiv_smul_add (hf.mdifferentiable (by simp) y) c b
  let V : Π y : N, TangentSpace I_N y := extend E_N ux
  have hVd : MDiffAt (T% V) x := mdifferentiableAt_extend I_N E_N ux
  have hVx : V x = ux := extend_apply_self E_N ux
  have hf'2 : ContMDiffAt I_N 𝓘(ℝ, E) 2 (f' ∘ WithMetric.ofWithMetric (g := gf'))
      (WithMetric.toWithMetric gf' x) :=
    ((hf'.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric).contMDiffAt
  have hf2 : ContMDiffAt I_N 𝓘(ℝ, E) 2 (f ∘ WithMetric.ofWithMetric (g := gf))
      (WithMetric.toWithMetric gf x) :=
    ((hf.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric).contMDiffAt
  have h1 := CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
    hf'2 (mfderiv I_N I_N (WithMetric.toWithMetric gf') x ux)
    (mdifferentiableAt_withMetric_section I_N gf' hVd)
  have h2 := CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
    hf2 (mfderiv I_N I_N (WithMetric.toWithMetric gf) x ux)
    (mdifferentiableAt_withMetric_section I_N gf hVd)
  have hlc : mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf')) (WithMetric.toWithMetric gf' x)
        (CovariantDerivative.leviCivitaConnection I_N (WithMetric gf')
          (fun y : WithMetric gf' ↦
            mfderiv I_N I_N (WithMetric.toWithMetric gf') y.ofWithMetric (V y.ofWithMetric))
          (WithMetric.toWithMetric gf' x) (mfderiv I_N I_N (WithMetric.toWithMetric gf') x ux)) =
      mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x)
        (CovariantDerivative.leviCivitaConnection I_N (WithMetric gf)
          (fun y : WithMetric gf ↦
            mfderiv I_N I_N (WithMetric.toWithMetric gf) y.ofWithMetric (V y.ofWithMetric))
          (WithMetric.toWithMetric gf x) (mfderiv I_N I_N (WithMetric.toWithMetric gf) x ux)) := by
    rw [leviCivitaConnection_withMetric_eq I_N gf' hVd ux,
      leviCivitaConnection_withMetric_eq I_N gf hVd ux, hgf']
    exact DFunLike.congr_fun
      (Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply
        (I := I_N) gf (by simp) (sq_pos_of_ne_zero hc) hVd) ux
  have hmvf_f' (y : WithMetric gf') (w : TangentSpace I_N y) :
      mvfderiv I_N (f' ∘ WithMetric.ofWithMetric (g := gf')) y w =
        c • mvfderiv I_N f y.ofWithMetric (mfderiv I_N I_N WithMetric.ofWithMetric y w) := by
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, hmf', smul_apply]
  have hderiv_scale :
      mvfderiv I_N (fun y : WithMetric gf' ↦
          mvfderiv I_N (f' ∘ WithMetric.ofWithMetric (g := gf')) y
            (mfderiv I_N I_N (WithMetric.toWithMetric gf') y.ofWithMetric (V y.ofWithMetric)))
          (WithMetric.toWithMetric gf' x) (mfderiv I_N I_N (WithMetric.toWithMetric gf') x ux) =
      c • mvfderiv I_N (fun y : WithMetric gf ↦
          mvfderiv I_N (f ∘ WithMetric.ofWithMetric (g := gf)) y
            (mfderiv I_N I_N (WithMetric.toWithMetric gf) y.ofWithMetric (V y.ofWithMetric)))
          (WithMetric.toWithMetric gf x) (mfderiv I_N I_N (WithMetric.toWithMetric gf) x ux) := by
    have hfn1 : (fun y : WithMetric gf' ↦
          mvfderiv I_N (f' ∘ WithMetric.ofWithMetric (g := gf')) y
            (mfderiv I_N I_N (WithMetric.toWithMetric gf') y.ofWithMetric (V y.ofWithMetric))) =
        (fun y : N ↦ c • mvfderiv I_N f y (V y)) ∘ WithMetric.ofWithMetric (g := gf') :=
      funext fun y ↦ by rw [hmvf_f', WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl
    have hfn2 : (fun y : WithMetric gf ↦
          mvfderiv I_N (f ∘ WithMetric.ofWithMetric (g := gf)) y
            (mfderiv I_N I_N (WithMetric.toWithMetric gf) y.ofWithMetric (V y.ofWithMetric))) =
        (fun y : N ↦ mvfderiv I_N f y (V y)) ∘ WithMetric.ofWithMetric (g := gf) :=
      funext fun y ↦ by
        rw [WithMetric.mvfderiv_comp_ofWithMetric_apply,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl
    rw [hfn1, hfn2, WithMetric.mvfderiv_comp_ofWithMetric_apply,
      WithMetric.mvfderiv_comp_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have : IsManifold I_N 1 N := IsManifold.of_le (n := ∞) (by simp)
    have hd0 := TauCeti.mdifferentiableAt_mvfderiv_apply (n := ∞) hf.contMDiffAt (by simp) hVd
    have hsm := mvfderiv_smul_add hd0 c 0
    simp only [add_zero] at hsm
    exact DFunLike.congr_fun hsm ux
  simp only [hVx] at h1 h2
  rw [h1, h2, hderiv_scale, WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mvfderiv_comp_ofWithMetric_apply, hmf', smul_apply, hlc, smul_sub]

private def withMetricRescaleEquiv
    (gf gf' : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    {c : ℝ} (hc : c ≠ 0)
    (hgf' : gf' = gf.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc))
    (x : N) :
    TangentSpace I_N (WithMetric.toWithMetric gf x) ≃ₗᵢ[ℝ]
      TangentSpace I_N (WithMetric.toWithMetric gf' x) where
  toFun v := (|c|⁻¹ : ℝ) •
    mfderiv I_N I_N (WithMetric.toWithMetric gf') x
      (mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x) v)
  invFun v := (|c| : ℝ) •
    mfderiv I_N I_N (WithMetric.toWithMetric gf) x
      (mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf')) (WithMetric.toWithMetric gf' x) v)
  map_add' u v := by simp only [map_add, smul_add]
  map_smul' r v := by simp only [map_smul, RingHom.id_apply, smul_comm r]
  left_inv v := by
    dsimp only
    rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_smul,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]
  right_inv v := by
    dsimp only
    rw [map_smul, map_smul, smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_smul,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def,
      WithMetric.inner_def]
    let vx := mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf)) (WithMetric.toWithMetric gf x) v
    let w := mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf')) (WithMetric.toWithMetric gf' x)
        ((|c|⁻¹ : ℝ) • mfderiv I_N I_N (WithMetric.toWithMetric gf') x vx)
    have hmap : w = (|c|⁻¹ : ℝ) • vx := by
      dsimp only [w]
      rw [map_smul, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    change √(gf'.inner x w w) = √(gf.inner x vx vx)
    rw [hmap]
    have hres : gf'.inner x ((|c|⁻¹ : ℝ) • vx) ((|c|⁻¹ : ℝ) • vx) = gf.inner x vx vx := by
      rw [hgf', Bundle.ContMDiffRiemannianMetric.rescale_inner, ContinuousLinearMap.map_smul,
        ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : |c|⁻¹ * |c|⁻¹ = (c ^ 2)⁻¹ := by rw [← mul_inv, ← sq, sq_abs]
      calc c ^ 2 * (|c|⁻¹ * (|c|⁻¹ * gf.inner x vx vx))
          = c ^ 2 * (|c|⁻¹ * |c|⁻¹) * gf.inner x vx vx := by ring
        _ = gf.inner x vx vx := by rw [hsq, mul_inv_cancel₀ (sq_pos_of_ne_zero hc).ne', one_mul]
    exact congrArg Real.sqrt hres

/-- **Euclidean scaling and translation law for `euclideanMeanCurvature`**: for any `C^∞` immersion
`f : N → E`, nonzero scale `c ≠ 0`, and translation `b : E`, `H_{c • f + b}(x) = c⁻¹ • H_f(x)`. -/
theorem euclideanMeanCurvature_smul_add [I_N.Boundaryless] [T2Space N]
    {f : N → E} (hf : ContMDiff I_N 𝓘(ℝ, E) ∞ f)
    (hinj : ∀ y : N, Function.Injective (mvfderiv I_N f y))
    {c : ℝ} (hc : c ≠ 0) (b : E) (x : N) :
    euclideanMeanCurvature I_N (fun y ↦ c • f y + b) x =
      c⁻¹ • euclideanMeanCurvature I_N f x := by
  let f' : N → E := fun y ↦ c • f y + b
  have hf' : ContMDiff I_N 𝓘(ℝ, E) ∞ f' :=
    ((contDiff_const_smul c).add contDiff_const).contMDiff.comp hf
  have hmf' (y : N) : mvfderiv I_N f' y = c • mvfderiv I_N f y :=
    mvfderiv_smul_add (hf.mdifferentiable (by simp) y) c b
  have hinj_m : ∀ y : N, Function.Injective (mfderiv I_N 𝓘(ℝ, E) f y) := fun y ↦
    injective_mfderiv_iff_mvfderiv.mpr (hinj y)
  have hinj'_m : ∀ y : N, Function.Injective (mfderiv I_N 𝓘(ℝ, E) f' y) := fun y ↦
    injective_mfderiv_iff_mvfderiv.mpr
      (injective_mvfderiv_smul_add (hf.mdifferentiable (by simp) y) (hinj y) hc b)
  rw [euclideanMeanCurvature_eq_manifoldMeanCurvature I_N hf' hinj'_m x,
    euclideanMeanCurvature_eq_manifoldMeanCurvature I_N hf hinj_m x]
  let gE := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)
  let gf := gE.pullback f (by simpa using hf) hinj_m
  let gf' := gE.pullback f' (by simpa using hf') hinj'_m
  have hgf' : gf' = gf.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc) :=
    Bundle.ContMDiffRiemannianMetric.ext fun y u v ↦ by
      rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
        Bundle.ContMDiffRiemannianMetric.rescale_inner,
        Bundle.ContMDiffRiemannianMetric.pullback_inner,
        Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      change inner ℝ (mvfderiv I_N f' y u) (mvfderiv I_N f' y v) =
        c ^ 2 * inner ℝ (mvfderiv I_N f y u) (mvfderiv I_N f y v)
      rw [hmf', smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right]; ring
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I_N (WithMetric.toWithMetric gf x))
  let eIso := withMetricRescaleEquiv I_N gf gf' hc hgf' x
  rw [CovariantDerivative.manifoldMeanCurvature_eq_sum (b := b₀.map eIso),
    CovariantDerivative.manifoldMeanCurvature_eq_sum (b := b₀), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let ux : TangentSpace I_N x := mfderiv I_N I_N (WithMetric.ofWithMetric (g := gf)) _ (b₀ k)
  have hu₀ : mfderiv I_N I_N (WithMetric.toWithMetric gf) x ux = b₀ k :=
    WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric _ _
  have heIso_k : (b₀.map eIso) k =
      (|c|⁻¹ : ℝ) • mfderiv I_N I_N (WithMetric.toWithMetric gf') x ux := by
    rw [OrthonormalBasis.map_apply]; rfl
  rw [heIso_k, LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply,
    manifoldSecondFundamentalForm_smul_add I_N hf hc b gf gf' hgf' x ux, hu₀,
    smul_smul, smul_smul]
  congr 1
  have h1 : |c|⁻¹ * |c|⁻¹ = (c ^ 2)⁻¹ := by rw [← mul_inv, ← sq, sq_abs]
  rw [h1]; field_simp

/-- Scaling law for `euclideanMeanCurvature` without translation (`b = 0`). -/
theorem euclideanMeanCurvature_smul [I_N.Boundaryless] [T2Space N]
    {f : N → E} (hf : ContMDiff I_N 𝓘(ℝ, E) ∞ f)
    (hinj : ∀ y : N, Function.Injective (mvfderiv I_N f y)) {c : ℝ} (hc : c ≠ 0) (x : N) :
    euclideanMeanCurvature I_N (fun y ↦ c • f y) x = c⁻¹ • euclideanMeanCurvature I_N f x := by
  simpa using euclideanMeanCurvature_smul_add I_N hf hinj hc 0 x

/-- **Mean curvature of a round sphere of radius `r > 0`**: for `S^n ↪ E` (`dim E = n + 1`),
`euclideanMeanCurvature (𝓡 n) (fun p ↦ r • (p : E)) p = -(n / r) • (p : E)`. -/
theorem euclideanMeanCurvature_sphere_radius {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {r : ℝ} (hr : 0 < r) (p : Metric.sphere (0 : E) 1) :
    euclideanMeanCurvature (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ r • (q : E)) p =
      -((n : ℝ) / r) • (p : E) := by
  have hiso : IsIsometricImmersion (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : Metric.sphere (0 : E) 1 → E) :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨contMDiff_coe_sphere, fun q v w ↦ (inner_tangentSpace_sphere (E := E) (n := n) q v w).symm⟩
  have hinj : ∀ y, Function.Injective (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y) :=
    fun y ↦ injective_mfderiv_iff_mvfderiv.mp (injective_mfderiv_of_inner (hiso.inner_mfderiv y))
  rw [euclideanMeanCurvature_smul (𝓡 n) hiso.contMDiff hinj hr.ne' p,
    euclideanMeanCurvature_apply,
    inducedMeanCurvature_eq_immersionMeanCurvature (𝓡 n) 𝓘(ℝ, E) hiso p,
    immersionMeanCurvature_eq_tensionField (I_N := 𝓡 n) (I_M := 𝓘(ℝ, E)) (hiso.of_le (by simp)) p,
    fromTangentSpace_tensionField_eq_manifoldMeanCurvature (I := 𝓡 n)
      ((↑) : Metric.sphere (0 : E) 1 → E) p,
    manifoldMeanCurvature_sphere (E := E) (n := n) p, smul_smul]
  congr 1; ring

/-- **Explicit 1D curve mean curvature formula**: for a smooth regular curve `γ : ℝ → E`,
`H_γ(u) = ‖γ'(u)‖⁻² • (γ''(u))^⊥`. -/
theorem euclideanMeanCurvature_curve {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (hreg : ∀ u : ℝ, deriv γ u ≠ 0) (u : ℝ) :
    euclideanMeanCurvature 𝓘(ℝ, ℝ) γ u =
      (‖deriv γ u‖ ^ 2)⁻¹ •
        ((Submodule.span ℝ {deriv γ u})ᗮ.starProjection (deriv (deriv γ) u)) := by
  have hγm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := hγ.contMDiff
  have hdiff : ∀ y : ℝ, DifferentiableAt ℝ γ y := fun y ↦ hγ.differentiable (by simp) y
  have hinj : ∀ y : ℝ, Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ y) := fun y ↦
    injective_mfderiv_iff_mvfderiv.mpr (injective_mvfderiv_real (hdiff y) (hreg y))
  rw [euclideanMeanCurvature_eq_manifoldMeanCurvature 𝓘(ℝ, ℝ) hγm hinj u]
  let gE := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)
  let gγ := gE.pullback γ (by simpa using hγm) hinj
  have hnorm_pos : 0 < ‖deriv γ u‖ := norm_pos_iff.mpr (hreg u)
  let v₁ : TangentSpace 𝓘(ℝ, ℝ) (WithMetric.toWithMetric gγ u) := (1 : ℝ)
  let e₀ : TangentSpace 𝓘(ℝ, ℝ) (WithMetric.toWithMetric gγ u) := (‖deriv γ u‖⁻¹ : ℝ) • v₁
  let e : OrthonormalBasis (Fin 1) ℝ (TangentSpace 𝓘(ℝ, ℝ) (WithMetric.toWithMetric gγ u)) :=
    OrthonormalBasis.mk (v := fun _ : Fin 1 ↦ e₀)
      (by
        rw [orthonormal_iff_ite]; intro i j
        have hij : i = j := Subsingleton.elim i j; subst hij
        simp only [↓reduceIte]
        rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
        have he₀ : (‖deriv γ u‖⁻¹ : ℝ) * 1 = ‖deriv γ u‖⁻¹ := mul_one _
        let ev : TangentSpace 𝓘(ℝ, ℝ) u := (‖deriv γ u‖⁻¹ : ℝ)
        have hch : gγ.inner (WithMetric.toWithMetric gγ u).ofWithMetric
            ((e₀ : ℝ) : TangentSpace 𝓘(ℝ, ℝ) u) ((e₀ : ℝ) : TangentSpace 𝓘(ℝ, ℝ) u) =
            gγ.inner u ev ev := by
          change gγ.inner u ((‖deriv γ u‖⁻¹ * 1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) u)
            ((‖deriv γ u‖⁻¹ * 1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) u) = _
          rw [he₀]
        refine hch.trans ?_
        rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
          Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        change inner ℝ (mvfderiv 𝓘(ℝ, ℝ) γ u ev) (mvfderiv 𝓘(ℝ, ℝ) γ u ev) = 1
        rw [mvfderiv_real_apply (hdiff u) ev]
        change inner ℝ (‖deriv γ u‖⁻¹ • deriv γ u) (‖deriv γ u‖⁻¹ • deriv γ u) = 1
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp)
      (by
        intro v _
        let vr : ℝ := v
        have hv : v = (vr * ‖deriv γ u‖) • e₀ := by
          change vr = (vr * ‖deriv γ u‖) * (‖deriv γ u‖⁻¹ * 1); field_simp
        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  rw [CovariantDerivative.manifoldMeanCurvature_eq_sum (b := e), Fin.sum_univ_one]
  have he0 : e 0 = (‖deriv γ u‖⁻¹ : ℝ) • v₁ := by rw [OrthonormalBasis.coe_mk]
  rw [he0, LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_smul,
    show ‖deriv γ u‖⁻¹ * ‖deriv γ u‖⁻¹ = (‖deriv γ u‖ ^ 2)⁻¹ by rw [← mul_inv, sq]]
  congr 1
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 (γ ∘ WithMetric.ofWithMetric (g := gγ))
      (WithMetric.toWithMetric gγ u) :=
    ((hγm.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric).contMDiffAt
  have hg_iso : ∀ (y : WithMetric gγ) (v w : TangentSpace 𝓘(ℝ, ℝ) y),
      inner ℝ v w = inner ℝ (mvfderiv 𝓘(ℝ, ℝ) (γ ∘ WithMetric.ofWithMetric (g := gγ)) y v)
        (mvfderiv 𝓘(ℝ, ℝ) (γ ∘ WithMetric.ofWithMetric (g := gγ)) y w) := fun y v w ↦ by
    rw [WithMetric.inner_def, Bundle.ContMDiffRiemannianMetric.pullback_inner,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]; rfl
  let K : Submodule ℝ E := (mvfderiv 𝓘(ℝ, ℝ) (γ ∘ WithMetric.ofWithMetric (g := gγ))
    (WithMetric.toWithMetric gγ u)).range
  have hmv_u (a : ℝ) : mvfderiv 𝓘(ℝ, ℝ) (γ ∘ WithMetric.ofWithMetric (g := gγ))
      (WithMetric.toWithMetric gγ u) (a • v₁) = a • deriv γ u := by
    rw [map_smul, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_real_apply (hdiff u),
      WithMetric.mfderiv_ofWithMetric_apply]
    change a • ((1 : ℝ) • deriv γ u) = a • deriv γ u; rw [one_smul]
  have hK : K = Submodule.span ℝ {deriv γ u} := by
    ext z; simp only [K, LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; let ar : ℝ := a
      have ha : a = ar • v₁ := by change ar = ar * 1; ring
      exact ⟨ar, by dsimp only [ContinuousLinearMap.coe_coe]; rw [ha, hmv_u]⟩
    · rintro ⟨a, rfl⟩; exact ⟨a • v₁, hmv_u a⟩
  have horth := CovariantDerivative.manifoldSecondFundamentalForm_mem_orthogonal hγ2 hg_iso v₁ v₁
  let V : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := fun _ ↦ (1 : ℝ)
  have hV : MDiffAt (T% V) u :=
    (mdifferentiableAt_section 𝓘(ℝ, ℝ) V).mpr (by simpa [V] using mdifferentiableAt_const)
  have hsec := CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
    hγ2 v₁ (mdifferentiableAt_withMetric_section 𝓘(ℝ, ℝ) gγ hV)
  have hv₁_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (WithMetric.toWithMetric gγ) u (V u) = v₁ :=
    WithMetric.mfderiv_toWithMetric_apply u (1 : ℝ)
  simp only [hv₁_eq] at hsec
  rw [← starProjection_orth_congr hK, ← Submodule.starProjection_eq_self_iff.mpr horth, hsec,
    map_sub]
  change Kᗮ.starProjection _ - Kᗮ.starProjection _ = _
  have hmem : mvfderiv 𝓘(ℝ, ℝ) (γ ∘ WithMetric.ofWithMetric (g := gγ))
      (WithMetric.toWithMetric gγ u)
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) (WithMetric gγ)
        (fun y : WithMetric gγ ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (WithMetric.toWithMetric gγ)
          y.ofWithMetric (V y.ofWithMetric)) (WithMetric.toWithMetric gγ u) v₁) ∈ K := ⟨_, rfl⟩
  rw [(Submodule.starProjection_apply_eq_zero_iff Kᗮ).mpr
      (Submodule.le_orthogonal_orthogonal K hmem), sub_zero]
  congr 1
  have hfn : (fun y : WithMetric gγ ↦
        mvfderiv 𝓘(ℝ, ℝ) (γ ∘ WithMetric.ofWithMetric (g := gγ)) y
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (WithMetric.toWithMetric gγ) y.ofWithMetric
            (V y.ofWithMetric))) =
      deriv γ ∘ WithMetric.ofWithMetric (g := gγ) :=
    funext fun y ↦ by
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, mvfderiv_real_apply (hdiff _)]
      exact one_smul ℝ _
  have hderiv_diff : DifferentiableAt ℝ (deriv γ) u :=
    ((contDiff_succ_iff_deriv (n := 1)).mp
      (hγ.of_le (by simp : ((1 + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).2.2.differentiable
      one_ne_zero u
  rw [hfn, WithMetric.mvfderiv_comp_ofWithMetric_apply,
    mvfderiv_real_apply hderiv_diff, WithMetric.mfderiv_ofWithMetric_apply]
  exact one_smul ℝ _

/-- Euclidean characterization of `IsSmoothMeanCurvatureFlowOn` via `HasDerivAt`. -/
theorem isSmoothMeanCurvatureFlowOn_euclidean_iff {F : ℝ → N → E} {s : Set ℝ} :
    IsSmoothMeanCurvatureFlowOn I_N 𝓘(ℝ, E) F s ↔
      ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
        (∀ t ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (F t) x)) ∧
        ∀ t ∈ s, ∀ x : N,
          HasDerivAt (fun τ ↦ F τ x) (euclideanMeanCurvature I_N (F t) x) t := by
  rw [isSmoothMeanCurvatureFlowOn_iff]
  refine and_congr Iff.rfl (and_congr
    (forall₂_congr fun t _ ↦ forall_congr' fun x ↦ injective_mfderiv_iff_mvfderiv)
    (forall₂_congr fun t _ ↦ forall_congr' fun x ↦ ?_))
  rw [hasDerivAt_iff_hasFDerivAt, euclideanMeanCurvature_apply]; exact hasMFDerivAt_iff_hasFDerivAt

/-- **Normal-velocity smooth MCF** in Euclidean space: `(∂_t F(t, x))^⊥ = H_{F(t)}(x)`. -/
def IsNormalMeanCurvatureFlowOn (F : ℝ → N → E) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
    (∀ t ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (F t) x)) ∧
    ∀ t ∈ s, ∀ x : N, ∃ v : E, HasDerivAt (fun τ ↦ F τ x) v t ∧
      (LinearMap.range (mvfderiv I_N (F t) x).toLinearMap)ᗮ.starProjection v =
        euclideanMeanCurvature I_N (F t) x

/-- **Huisken's type-I parabolic rescaling**: `F̃(s, x) = e^{s / 2} • F(t₀ - e^{-s}, x)`. -/
def huiskenRescale {N' E' : Type*} [SMul ℝ E'] (t₀ : ℝ) (F : ℝ → N' → E') (s : ℝ) (x : N') : E' :=
  Real.exp (s / 2) • F (t₀ - Real.exp (-s)) x

theorem huiskenRescale_def {N' E' : Type*} [SMul ℝ E'] (t₀ : ℝ) (F : ℝ → N' → E') :
    huiskenRescale t₀ F = fun s x ↦ Real.exp (s / 2) • F (t₀ - Real.exp (-s)) x := by rfl

@[simp, grind =]
theorem huiskenRescale_apply {N' E' : Type*} [SMul ℝ E'] (t₀ : ℝ) (F : ℝ → N' → E') (s : ℝ)
    (x : N') : huiskenRescale t₀ F s x = Real.exp (s / 2) • F (t₀ - Real.exp (-s)) x := by rfl

/-- **Parametrized Huisken rescaled MCF**: `∂_τ G = H_{G(τ)} + (1 / 2) • G`. -/
def IsRescaledMeanCurvatureFlowOn (G : ℝ → N → E) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry G) (s ×ˢ Set.univ) ∧
    (∀ τ ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (G τ) x)) ∧
    ∀ τ ∈ s, ∀ x : N,
      HasDerivAt (fun r ↦ G r x)
        (euclideanMeanCurvature I_N (G τ) x + (1 / 2 : ℝ) • G τ x) τ

/-- **Normal-velocity Huisken rescaled MCF**: `(∂_τ G)^⊥ = H_{G(τ)} + (1 / 2) • G^⊥`. -/
def IsNormalRescaledMeanCurvatureFlowOn (G : ℝ → N → E) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry G) (s ×ˢ Set.univ) ∧
    (∀ τ ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (G τ) x)) ∧
    ∀ τ ∈ s, ∀ x : N, ∃ v : E, HasDerivAt (fun r ↦ G r x) v τ ∧
      (LinearMap.range (mvfderiv I_N (G τ) x).toLinearMap)ᗮ.starProjection v =
        euclideanMeanCurvature I_N (G τ) x + (1 / 2 : ℝ) • positionNormal I_N (G τ) x

variable {I_N}

@[grind =]
theorem isNormalMeanCurvatureFlowOn_iff {F : ℝ → N → E} {s : Set ℝ} :
    IsNormalMeanCurvatureFlowOn I_N F s ↔
      ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
        (∀ t ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (F t) x)) ∧
        ∀ t ∈ s, ∀ x : N, ∃ v : E, HasDerivAt (fun τ ↦ F τ x) v t ∧
          (LinearMap.range (mvfderiv I_N (F t) x).toLinearMap)ᗮ.starProjection v =
            euclideanMeanCurvature I_N (F t) x := Iff.rfl

theorem IsNormalMeanCurvatureFlowOn.mono {F : ℝ → N → E} {s s' : Set ℝ}
    (hF : IsNormalMeanCurvatureFlowOn I_N F s) (hsub : s' ⊆ s) :
    IsNormalMeanCurvatureFlowOn I_N F s' :=
  ⟨hF.1.mono (Set.prod_mono hsub Subset.rfl), fun t ht ↦ hF.2.1 t (hsub ht),
    fun t ht ↦ hF.2.2 t (hsub ht)⟩

theorem IsSmoothMeanCurvatureFlowOn.isNormalMeanCurvatureFlowOn {F : ℝ → N → E} {s : Set ℝ}
    (hF : IsSmoothMeanCurvatureFlowOn I_N 𝓘(ℝ, E) F s) :
    IsNormalMeanCurvatureFlowOn I_N F s := by
  obtain ⟨hs, hi, hfl⟩ := (isSmoothMeanCurvatureFlowOn_euclidean_iff I_N).mp hF
  exact ⟨hs, hi, fun t ht x ↦ ⟨euclideanMeanCurvature I_N (F t) x, hfl t ht x,
    Submodule.starProjection_eq_self_iff.mpr (euclideanMeanCurvature_mem_orthogonal I_N (F t) x)⟩⟩

/-- **Parabolic rescaling invariance of Euclidean smooth MCF**: `F_λ(t, x) = lam • F (t / lam^2) x`
solves smooth MCF on `{t | t / lam^2 ∈ s}`. -/
theorem IsSmoothMeanCurvatureFlowOn.parabolicRescale [I_N.Boundaryless] [T2Space N]
    {F : ℝ → N → E} {s : Set ℝ}
    (hF : IsSmoothMeanCurvatureFlowOn I_N 𝓘(ℝ, E) F s) {lam : ℝ} (hlam : lam ≠ 0) :
    IsSmoothMeanCurvatureFlowOn I_N 𝓘(ℝ, E) (fun t x ↦ lam • F (t / lam ^ 2) x)
      ((fun t ↦ t / lam ^ 2) ⁻¹' s) := by
  rw [isSmoothMeanCurvatureFlowOn_euclidean_iff]
  obtain ⟨hs, hi, hfl⟩ := (isSmoothMeanCurvatureFlowOn_euclidean_iff I_N).mp hF
  have hmap : ContMDiff (𝓘(ℝ).prod I_N) (𝓘(ℝ).prod I_N) ∞
      (fun p : ℝ × N ↦ (p.1 / lam ^ 2, p.2)) :=
    ((contDiff_id.div_const (lam ^ 2)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨(contDiff_const_smul lam).contMDiff.comp_contMDiffOn
      (hs.comp hmap.contMDiffOn fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩),
    fun t ht x ↦ by
      simpa using injective_mvfderiv_smul_add ((hF.contMDiff_slice ht).mdifferentiable (by simp) x)
        (hi (t / lam ^ 2) ht x) hlam 0,
    fun t ht x ↦ ?_⟩
  have hcomp : HasDerivAt (fun τ ↦ lam • F (τ / lam ^ 2) x)
      (lam • ((1 / lam ^ 2) • euclideanMeanCurvature I_N (F (t / lam ^ 2)) x)) t :=
    ((hfl (t / lam ^ 2) ht x).scomp t ((hasDerivAt_id t).div_const (lam ^ 2))).const_smul lam
  rw [euclideanMeanCurvature_smul I_N (hF.contMDiff_slice ht) (hi (t / lam ^ 2) ht) hlam x]
  exact hcomp.congr_deriv (by rw [smul_smul]; congr 1; field_simp)

@[grind =]
theorem isRescaledMeanCurvatureFlowOn_iff {G : ℝ → N → E} {s : Set ℝ} :
    IsRescaledMeanCurvatureFlowOn I_N G s ↔
      ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry G) (s ×ˢ Set.univ) ∧
        (∀ τ ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (G τ) x)) ∧
        ∀ τ ∈ s, ∀ x : N,
          HasDerivAt (fun r ↦ G r x)
            (euclideanMeanCurvature I_N (G τ) x + (1 / 2 : ℝ) • G τ x) τ := Iff.rfl

@[grind =]
theorem isNormalRescaledMeanCurvatureFlowOn_iff {G : ℝ → N → E} {s : Set ℝ} :
    IsNormalRescaledMeanCurvatureFlowOn I_N G s ↔
      ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry G) (s ×ˢ Set.univ) ∧
        (∀ τ ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (G τ) x)) ∧
        ∀ τ ∈ s, ∀ x : N, ∃ v : E, HasDerivAt (fun r ↦ G r x) v τ ∧
          (LinearMap.range (mvfderiv I_N (G τ) x).toLinearMap)ᗮ.starProjection v =
            euclideanMeanCurvature I_N (G τ) x + (1 / 2 : ℝ) • positionNormal I_N (G τ) x := Iff.rfl

theorem IsRescaledMeanCurvatureFlowOn.isNormalRescaledMeanCurvatureFlowOn
    {G : ℝ → N → E} {s : Set ℝ} (hG : IsRescaledMeanCurvatureFlowOn I_N G s) :
    IsNormalRescaledMeanCurvatureFlowOn I_N G s :=
  ⟨hG.1, hG.2.1, fun τ hτ x ↦ ⟨_, hG.2.2 τ hτ x, by
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr
      (euclideanMeanCurvature_mem_orthogonal I_N (G τ) x), positionNormal_def]⟩⟩

/-- **Huisken type-I rescaling theorem**: if `F` solves Euclidean smooth MCF on `I`, then
`huiskenRescale t₀ F` solves `∂_s F̃ = H_{F̃} + (1 / 2) F̃` on `{s | t₀ - e^{-s} ∈ I}`. -/
theorem IsSmoothMeanCurvatureFlowOn.huiskenRescale_flow [I_N.Boundaryless] [T2Space N]
    {F : ℝ → N → E} {I : Set ℝ}
    (hF : IsSmoothMeanCurvatureFlowOn I_N 𝓘(ℝ, E) F I) (t₀ : ℝ) :
    IsRescaledMeanCurvatureFlowOn I_N (huiskenRescale t₀ F)
      {τ : ℝ | t₀ - Real.exp (-τ) ∈ I} := by
  obtain ⟨hs, hi, hfl⟩ := (isSmoothMeanCurvatureFlowOn_euclidean_iff I_N).mp hF
  have hmap : ContMDiff (𝓘(ℝ).prod I_N) (𝓘(ℝ).prod I_N) ∞
      (fun p : ℝ × N ↦ (t₀ - Real.exp (-p.1), p.2)) :=
    ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd
  have hscale : ContMDiff (𝓘(ℝ).prod I_N) 𝓘(ℝ) ∞ (fun p : ℝ × N ↦ Real.exp (p.1 / 2)) :=
    (Real.contDiff_exp.comp (contDiff_id.div_const 2)).contMDiff.comp contMDiff_fst
  refine ⟨hscale.contMDiffOn.smul (hs.comp hmap.contMDiffOn fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩),
    fun τ hτ x ↦ by
      simpa [huiskenRescale_def] using injective_mvfderiv_smul_add
        ((hF.contMDiff_slice hτ).mdifferentiable (by simp) x) (hi _ hτ x) (Real.exp_pos _).ne' 0,
    fun τ hτ x ↦ ?_⟩
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) ((1 / 2 : ℝ) * Real.exp (τ / 2)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).div_const 2).exp
  have ht : HasDerivAt (fun r : ℝ ↦ t₀ - Real.exp (-r)) (Real.exp (-τ)) τ :=
    ((hasDerivAt_neg τ).exp.const_sub t₀).congr_deriv (by ring)
  have hprod := h1.smul ((hfl (t₀ - Real.exp (-τ)) hτ x).scomp τ ht)
  rw [show huiskenRescale t₀ F τ = fun y ↦ Real.exp (τ / 2) • F (t₀ - Real.exp (-τ)) y from rfl,
    euclideanMeanCurvature_smul I_N (hF.contMDiff_slice hτ) (hi _ hτ) (Real.exp_pos _).ne' x]
  refine hprod.congr_deriv ?_
  rw [smul_smul, smul_smul]; congr 1; congr 1
  rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring


end EuclideanMCFAndSolitons

/-! ### 2. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

private lemma isIsometricImmersion_sphere_coe {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : Metric.sphere (0 : E) 1 → E) :=
  (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
    ⟨contMDiff_coe_sphere, fun q v w ↦ (inner_tangentSpace_sphere (E := E) (n := n) q v w).symm⟩

private lemma injective_mvfderiv_sphere_smul {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] {r : ℝ} (hr : r ≠ 0) (p : Metric.sphere (0 : E) 1) :
    Function.Injective (mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ r • (q : E)) p) := by
  have hiso := isIsometricImmersion_sphere_coe (n := n) (E := E)
  simpa using injective_mvfderiv_smul_add (hiso.contMDiff.mdifferentiable (by simp) p)
    (injective_mfderiv_iff_mvfderiv.mp (injective_mfderiv_of_inner (hiso.inner_mfderiv p))) hr 0

/-- **Positive witness 1 (Shrinking round sphere MCF)**: for `n ≥ 1`, `dim E = n + 1`, and `R : ℝ`,
`F(t, p) = √(R² - 2 n t) • p` solves smooth MCF on `(-∞, R² / (2 n))`. -/
theorem isSmoothMeanCurvatureFlowOn_shrinkingSphere {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] (R : ℝ) :
    IsSmoothMeanCurvatureFlowOn (𝓡 n) 𝓘(ℝ, E)
      (fun (t : ℝ) (p : Metric.sphere (0 : E) 1) ↦
        Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) • (p : E))
      (Set.Iio (R ^ 2 / (2 * (n : ℝ)))) := by
  rw [isSmoothMeanCurvatureFlowOn_euclidean_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_pos : ∀ t ∈ Set.Iio (R ^ 2 / (2 * (n : ℝ))),
      0 < R ^ 2 - 2 * (n : ℝ) * t := fun t ht ↦ by
    rw [Set.mem_Iio, lt_div_iff₀ (by positivity)] at ht; linarith
  have hsqrt_sm : ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sqrt (R ^ 2 - 2 * (n : ℝ) * q.1))
      (Set.Iio (R ^ 2 / (2 * (n : ℝ))) ×ˢ Set.univ) := fun q hq ↦
    (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt
      (hrad_pos q.1 hq.1).ne').contMDiffAt.comp q contMDiffAt_fst).contMDiffWithinAt
  refine ⟨hsqrt_sm.smul (contMDiff_coe_sphere.comp contMDiff_snd).contMDiffOn,
    fun t ht p ↦ injective_mvfderiv_sphere_smul (Real.sqrt_pos.mpr (hrad_pos t ht)).ne' p,
    fun t ht p ↦ ?_⟩
  have hpos := hrad_pos t ht
  rw [euclideanMeanCurvature_sphere_radius (Real.sqrt_pos.mpr hpos) p]
  have hlin : HasDerivAt (fun τ : ℝ ↦ R ^ 2 - 2 * (n : ℝ) * τ) (-(2 * (n : ℝ))) t :=
    (((hasDerivAt_id t).const_mul (2 * (n : ℝ))).const_sub (R ^ 2)).congr_deriv (by ring)
  exact ((hlin.sqrt hpos.ne').smul_const (p : E)).congr_deriv (by congr 1; ring)

/-- **Positive witness 2 (Huisken rescaled shrinking sphere)**: for `n ≥ 1`, `dim E = n + 1`, and
`R : ℝ`, the Huisken type-I rescaling of the shrinking round sphere about its extinction time
`t₀ = R² / (2 n)` solves `IsRescaledMeanCurvatureFlowOn` on all of `ℝ`. -/
theorem isRescaledMeanCurvatureFlowOn_huiskenRescale_shrinkingSphere {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] (R : ℝ) :
    IsRescaledMeanCurvatureFlowOn (𝓡 n)
      (huiskenRescale (R ^ 2 / (2 * (n : ℝ)))
        (fun (t : ℝ) (p : Metric.sphere (0 : E) 1) ↦
          Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) • (p : E))) Set.univ := by
  have h := (isSmoothMeanCurvatureFlowOn_shrinkingSphere hn (E := E) R).huiskenRescale_flow
    (R ^ 2 / (2 * (n : ℝ)))
  rwa [show {τ : ℝ | R ^ 2 / (2 * (n : ℝ)) - Real.exp (-τ) ∈ Set.Iio (R ^ 2 / (2 * (n : ℝ)))} =
    Set.univ from Set.eq_univ_iff_forall.mpr fun τ ↦ sub_lt_self _ (Real.exp_pos (-τ))] at h

/-- **Negative witness (Static round sphere fails MCF)**: for `n ≥ 1`, `dim E = n + 1`, `R > 0`,
and nonempty `s`, a static round sphere fails normal-velocity and parametrized smooth MCF. -/
theorem not_isNormalMeanCurvatureFlowOn_static_sphere {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] {R : ℝ} (hR : 0 < R) {s : Set ℝ} (hs : s.Nonempty) :
    ¬ IsNormalMeanCurvatureFlowOn (𝓡 n)
      (fun (_ : ℝ) (p : Metric.sphere (0 : E) 1) ↦ R • (p : E)) s := by
  intro hF; obtain ⟨t₀, ht₀⟩ := hs
  have : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) zero_le_one
  let p : Metric.sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  obtain ⟨v, hv, hproj⟩ := hF.2.2 t₀ ht₀ p
  rw [hv.unique (hasDerivAt_const t₀ (R • (p : E))), map_zero,
    euclideanMeanCurvature_sphere_radius hR p] at hproj
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; exact zero_ne_one he
  exact smul_ne_zero (neg_ne_zero.mpr (div_pos hn_pos hR).ne') he0 hproj.symm

/-- Static round spheres of positive radius fail `IsSmoothMeanCurvatureFlowOn` for `n ≥ 1`. -/
theorem not_isSmoothMeanCurvatureFlowOn_static_sphere {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n + 1)] {R : ℝ} (hR : 0 < R) {s : Set ℝ} (hs : s.Nonempty) :
    ¬ IsSmoothMeanCurvatureFlowOn (𝓡 n) 𝓘(ℝ, E)
      (fun (_ : ℝ) (p : Metric.sphere (0 : E) 1) ↦ R • (p : E)) s :=
  fun hF ↦ not_isNormalMeanCurvatureFlowOn_static_sphere hn hR hs hF.isNormalMeanCurvatureFlowOn

end Witnesses

end PaperLib.CurvatureFlows
