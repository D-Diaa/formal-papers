module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Hyperbolic Flow Derivative Bounds and Splitting Continuity

This module develops the Riemannian metric bridge, $C^r$ flow derivative identities, uniform
Lipschitz bounds, and continuity of the hyperbolic splitting `T_x M = Es x ⊕ Eu x ⊕ ℝ X(x)` on a
uniformly hyperbolic compact invariant set `Λ`.

## Main declarations
- `Dynamics.withContinuousRiemannianBundle`, `Dynamics.withRiemannianManifold`,
  `Dynamics.riemannianNorm_add_le`, `Dynamics.continuous_riemannianNorm`.
- `Dynamics.IsCrFlow.mfderiv_add`, `Dynamics.IsCrFlow.mfderiv_apply_vectorField`,
  `Dynamics.IsCrFlow.continuous_tangentMap_flow`,
  `Dynamics.IsCrFlow.continuous_riemannianNorm_mfderiv`.
- `Dynamics.IsUniformlyHyperbolicFlowSetWith.exists_vectorField_bounds`,
  `Dynamics.IsCrFlow.exists_mfderiv_bound_on_compact`,
  `Dynamics.IsUniformlyHyperbolicFlowSetWith.exists_flow_lipschitzOn`.
- `Dynamics.splitTriple`, `Dynamics.splitProjS`, `Dynamics.splitProjU`,
  `Dynamics.splitTimeForm`, `Dynamics.splitProjH`,
  `Dynamics.IsUniformlyHyperbolicFlowSetWith.exists_splitting_bounds`,
  `Dynamics.IsUniformlyHyperbolicFlowSetWith.continuousOn_splitting`.
-/

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Riemannian Bundle Bridge and Norm Properties -/

private lemma withRiemannianManifold_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    [hR : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [hRM : IsRiemannianManifold 𝓘(ℝ, E) M]
    (hg : hR.g = gRiem.toRiemannianMetric)
    {P : Prop}
    (h : [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      [IsRiemannianManifold 𝓘(ℝ, E) M] →
      [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), ‖v‖ = riemannianNorm gRiem x v) → P) : P :=
  @h hR hRM
    ⟨⟨gRiem.inner, gRiem.contMDiff.continuous, fun x v w ↦ by
      change hR.g.inner x v w = gRiem.inner x v w
      rw [hg]; rfl⟩⟩
    (fun x v ↦ by
      rw [norm_eq_sqrt_real_inner]
      change Real.sqrt (hR.g.inner x v v) = Real.sqrt (gRiem.inner x v v)
      rw [hg]; rfl)

/-- Install a smooth Riemannian metric `gRiem` satisfying `InducesRiemannianDistance` as a full
`IsRiemannianManifold` and `IsContinuousRiemannianBundle` in continuation-passing style. -/
public lemma withRiemannianManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (hgRiem : gRiem.InducesRiemannianDistance)
    {P : Prop}
    (h : [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      [IsRiemannianManifold 𝓘(ℝ, E) M] →
      [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), ‖v‖ = riemannianNorm gRiem x v) → P) : P :=
  @withRiemannianManifold_aux _ _ _ _ _ _ _ gRiem ⟨gRiem.toRiemannianMetric⟩
    hgRiem.toIsRiemannianManifold rfl P h

section RiemannianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private lemma withContinuousRiemannianBundle_aux
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    [hR : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    (hg : hR.g = gRiem.toRiemannianMetric)
    {P : Prop}
    (h : [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), ‖v‖ = riemannianNorm gRiem x v) → P) : P :=
  @h hR
    ⟨⟨gRiem.inner, gRiem.contMDiff.continuous, fun x v w ↦ by
      change hR.g.inner x v w = gRiem.inner x v w
      rw [hg]; rfl⟩⟩
    (fun x v ↦ by
      rw [norm_eq_sqrt_real_inner]
      change Real.sqrt (hR.g.inner x v v) = Real.sqrt (gRiem.inner x v v)
      rw [hg]; rfl)

/-- Install a smooth Riemannian metric `gRiem` as a continuous `RiemannianBundle` instance in
continuation-passing style (avoiding local typeclass overrides). -/
public lemma withContinuousRiemannianBundle
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    {P : Prop}
    (h : [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] →
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), ‖v‖ = riemannianNorm gRiem x v) → P) : P :=
  @withContinuousRiemannianBundle_aux _ _ _ _ _ _ _ gRiem ⟨gRiem.toRiemannianMetric⟩ rfl P h

/-- Triangle inequality for `riemannianNorm`. -/
public theorem riemannianNorm_add_le
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm gRiem x (v + w) ≤ riemannianNorm gRiem x v + riemannianNorm gRiem x w :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    simpa only [← hnorm] using norm_add_le v w

/-- Negation invariance for `riemannianNorm`. -/
@[simp] public theorem riemannianNorm_neg
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm gRiem x (-v) = riemannianNorm gRiem x v :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    simpa only [← hnorm] using norm_neg v

/-- Subtraction triangle inequality for `riemannianNorm`. -/
public theorem riemannianNorm_sub_le
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm gRiem x (v - w) ≤ riemannianNorm gRiem x v + riemannianNorm gRiem x w :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    simpa only [← hnorm] using norm_sub_le v w

/-- Reverse triangle inequality for `riemannianNorm`. -/
public theorem abs_riemannianNorm_sub_le
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    |riemannianNorm gRiem x v - riemannianNorm gRiem x w| ≤ riemannianNorm gRiem x (v - w) :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    simpa only [← hnorm] using abs_norm_sub_norm_le v w

/-- Joint continuity of `riemannianNorm` on the tangent bundle `TM`. -/
public theorem continuous_riemannianNorm
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)) :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E) M ↦ riemannianNorm gRiem z.proj z.2) :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    simpa only [← hnorm] using TauCeti.continuous_norm_bundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)

/-- Continuity of `riemannianNorm` along any continuous section into `TM`. -/
public theorem continuous_riemannianNorm_comp
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    {Y : Type*} [TopologicalSpace Y] {b : Y → M} {v : ∀ y : Y, TangentSpace 𝓘(ℝ, E) (b y)}
    (hv : Continuous (fun y : Y ↦ TotalSpace.mk' E (b y) (v y))) :
    Continuous (fun y : Y ↦ riemannianNorm gRiem (b y) (v y)) :=
  (continuous_riemannianNorm gRiem).comp hv

end RiemannianBridge

/-! ### 2. $C^r$ Flow Derivative Identities and Joint Continuity -/

section FlowDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}

/-- Each time-`t` map `φ t` of a $C^r$ flow is $C^1$. -/
public theorem IsCrFlow.contMDiff_apply_one (hcr : IsCrFlow r φ X) (t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (φ t) :=
  (hcr.contMDiff.of_le hcr.one_le).comp (contMDiff_const.prodMk contMDiff_id)

/-- Each time-`t` map `φ t` of a $C^r$ flow is manifold differentiable everywhere. -/
public theorem IsCrFlow.mdifferentiable_apply (hcr : IsCrFlow r φ X) (t : ℝ) :
    MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) :=
  (hcr.contMDiff_apply_one t).mdifferentiable one_ne_zero

/-- Each orbit `t ↦ φ t x` of a $C^r$ flow is $C^1$. -/
public theorem IsCrFlow.contMDiff_orbit (hcr : IsCrFlow r φ X) (x : M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ φ t x) :=
  (hcr.contMDiff.of_le hcr.one_le).comp (contMDiff_id.prodMk contMDiff_const)

/-- The time-zero differential `mfderiv (φ 0) x` is the identity linear map. -/
public theorem IsCrFlow.mfderiv_zero (hcr : IsCrFlow r φ X) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ 0) x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
  have heq : (⇑(φ 0) : M → M) = id := funext hcr.zero_apply
  rw [heq, mfderiv_id]

/-- Chain rule for flow differentials: `d(φ (s + t))_x = d(φ s)_{φ t x} ∘ d(φ t)_x`. -/
public theorem IsCrFlow.mfderiv_add (hcr : IsCrFlow r φ X) (s t : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (s + t)) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (φ t x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x) := by
  have hcomp : (⇑(φ (s + t)) : M → M) = (⇑(φ s)) ∘ (⇑(φ t)) := funext (hcr.add_apply s t)
  rw [hcomp]
  exact mfderiv_comp x ((hcr.mdifferentiable_apply s) (φ t x)) ((hcr.mdifferentiable_apply t) x)

/-- Pointwise chain rule for flow differentials. -/
public theorem IsCrFlow.mfderiv_add_apply (hcr : IsCrFlow r φ X) (s t : ℝ) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (s + t)) x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) :=
  DFunLike.congr_fun (hcr.mfderiv_add s t x) v

/-- Inverting the flow differential: `d(φ (-t))_{φ t x} (d(φ t)_x v) = v`. -/
public theorem IsCrFlow.mfderiv_neg_comp (hcr : IsCrFlow r φ X) (t : ℝ) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) = v := by
  rw [← hcr.mfderiv_add_apply (-t) t x v, neg_add_cancel, hcr.mfderiv_zero x]
  rfl

/-- Infinitesimal generator derivative at arbitrary time `t`:
`d/ds|_{s=t} φ s x = X (φ t x)`. -/
public theorem IsCrFlow.hasMFDerivAt_orbit (hcr : IsCrFlow r φ X) (x : M) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ φ s x) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (φ t x))) := by
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s - t) t
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u : ℝ ↦ φ u (φ t x)) (t - t)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (φ t x))) := by
    rw [sub_self]
    exact hcr.hasMFDerivAt_zero (φ t x)
  have hcomp := h0.comp (f := fun s : ℝ ↦ s - t) t hshift
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change φ s x = φ (s - t) (φ t x)
  rw [← hcr.add_apply, sub_add_cancel]

/-- Flow-invariance of the generating vector field: `d(φ t)_x (X x) = X (φ t x)`. -/
public theorem IsCrFlow.mfderiv_apply_vectorField (hcr : IsCrFlow r φ X) (t : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (X x) = X (φ t x) := by
  have hft : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) (φ 0 x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) (φ 0 x)) :=
    ((hcr.mdifferentiable_apply t) (φ 0 x)).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ φ t (φ s x)) 0
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) (φ 0 x)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x))) :=
    hft.comp 0 (hcr.hasMFDerivAt_zero x)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ φ t (φ s x)) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (φ t x))) := by
    refine (hcr.hasMFDerivAt_zero (φ t x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← hcr.add_apply, add_comm, hcr.add_apply]
  have heq := h1.mfderiv.symm.trans h2.mfderiv
  have h1eval := DFunLike.congr_fun heq (1 : ℝ)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) (φ 0 x) ((1 : ℝ) • X x) = (1 : ℝ) • X (φ t x) at h1eval
  rw [one_smul, one_smul, hcr.zero_apply x] at h1eval
  exact h1eval

/-- Joint continuity of the flow tangent map `(t, z) ↦ ⟨φ t z.proj, d(φ t)_{z.proj} z.2⟩`
on `ℝ × TangentBundle 𝓘(ℝ, E) M`. -/
public theorem IsCrFlow.continuous_tangentMap_flow (hcr : IsCrFlow r φ X) :
    Continuous (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M ↦
      TotalSpace.mk' E (φ p.1 p.2.proj)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ p.1) p.2.proj p.2.2)) := by
  let F : ℝ × M → M := fun q ↦ φ q.1 q.2
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 F := hcr.contMDiff.of_le hcr.one_le
  let σ : ℝ × TangentBundle 𝓘(ℝ, E) M →
      TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M) :=
    fun p ↦ (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, E) M).symm (⟨p.1, (0 : ℝ)⟩, p.2)
  have hσ : Continuous σ := by
    have hzero : Continuous (fun t : ℝ ↦ TotalSpace.mk' ℝ t (0 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (IB := 𝓘(ℝ, ℝ)) (n := 0)).continuous
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (I' := 𝓘(ℝ, E)) (M' := M) (n := 0)).continuous.comp
      ((hzero.comp continuous_fst).prodMk continuous_snd)
  have hcomp : Continuous (tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) F ∘ σ) :=
    (hF.continuous_tangentMap le_rfl).comp hσ
  refine hcomp.congr fun p ↦ ?_
  rcases p with ⟨t, z⟩
  have hslice : HasMFDerivAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun x : M ↦ (t, x)) z.proj
      (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hasMFDerivAt_const t z.proj).prodMk (hasMFDerivAt_id z.proj)
  have hchain := mfderiv_comp_apply_of_eq z.proj
    ((hF (t, z.proj)).mdifferentiableAt one_ne_zero) hslice.mdifferentiableAt rfl z.2
  rw [hslice.mfderiv] at hchain
  have hfiber : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) F (t, z.proj) ((0 : ℝ), z.2) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) z.proj z.2 := hchain.symm
  simp only [Function.comp_apply, σ, tangentMap, equivTangentBundleProd_symm_apply_snd]
  rw [equivTangentBundleProd_symm_apply_proj]
  exact TotalSpace.ext rfl (heq_of_eq hfiber)

/-- Joint continuity of `(t, z) ↦ ‖d(φ t)_{z.proj} z.2‖_g` on `ℝ × TangentBundle 𝓘(ℝ, E) M`. -/
public theorem IsCrFlow.continuous_riemannianNorm_mfderiv (hcr : IsCrFlow r φ X)
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)) :
    Continuous (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M ↦
      riemannianNorm gRiem (φ p.1 p.2.proj)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ p.1) p.2.proj p.2.2)) :=
  (continuous_riemannianNorm gRiem).comp hcr.continuous_tangentMap_flow

end FlowDerivatives

/-! ### 3. Uniform Flow Bounds and Global Lipschitz Estimate on `Λ` -/

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Flow invariance of `Λ`: `x ∈ Λ → φ t x ∈ Λ`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.mem_of_flow
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) (t : ℝ)
    {x : M} (hx : x ∈ Λ) : φ t x ∈ Λ := by
  rw [← h.2.2.2.1 t]
  exact ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Uniform positive lower and upper bounds on `‖X x‖_g` over compact `Λ`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.exists_vectorField_bounds
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) :
    ∃ mX MX : ℝ, 0 < mX ∧ mX ≤ MX ∧
      ∀ x ∈ Λ, mX ≤ riemannianNorm gRiem x (X x) ∧ riemannianNorm gRiem x (X x) ≤ MX := by
  have hcr : IsCrFlow r φ X := h.1
  have hΛc : IsCompact Λ := h.2.1
  have hΛne : Λ.Nonempty := h.2.2.1
  have hcont : Continuous (fun x : M ↦ riemannianNorm gRiem x (X x)) :=
    continuous_riemannianNorm_comp gRiem hcr.continuous_vectorField
  obtain ⟨xmin, hxminΛ, hmin⟩ := hΛc.exists_isMinOn hΛne hcont.continuousOn
  obtain ⟨xmax, hxmaxΛ, hmax⟩ := hΛc.exists_isMaxOn hΛne hcont.continuousOn
  refine ⟨riemannianNorm gRiem xmin (X xmin), riemannianNorm gRiem xmax (X xmax),
    riemannianNorm_pos_of_ne_zero gRiem xmin (h.2.2.2.2.1 xmin hxminΛ),
    hmin hxmaxΛ, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- Uniform operator-norm bound on `mfderiv (φ t)` over any compact set `K ⊆ M` and compact
time interval `[a, b]`. -/
public theorem IsCrFlow.exists_mfderiv_bound_on_compact
    (hcr : IsCrFlow r φ X)
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    {K : Set M} (hK : IsCompact K) {a b : ℝ} :
    ∃ Kd : ℝ, 0 < Kd ∧ ∀ t ∈ Set.Icc a b, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      riemannianNorm gRiem (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
        Kd * riemannianNorm gRiem x v :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    let B : Set (TangentBundle 𝓘(ℝ, E) M) := {z | z.proj ∈ K ∧ ‖z.2‖ ≤ 1}
    have hBc : IsCompact B := hK.norm_le_bundle 1
    have hPc : IsCompact ((Set.Icc a b) ×ˢ B) := isCompact_Icc.prod hBc
    have hcont : Continuous (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M ↦
        riemannianNorm gRiem (φ p.1 p.2.proj)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ p.1) p.2.proj p.2.2)) :=
      hcr.continuous_riemannianNorm_mfderiv gRiem
    obtain ⟨M0, hM0⟩ := hPc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht x hx v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvpos : 0 < riemannianNorm gRiem x v := riemannianNorm_pos_of_ne_zero gRiem x hv
      let u : TangentSpace 𝓘(ℝ, E) x := (riemannianNorm gRiem x v)⁻¹ • v
      have hu : TotalSpace.mk' E x u ∈ B := by
        refine ⟨hx, ?_⟩
        rw [hnorm x u, riemannianNorm_smul, abs_of_pos (inv_pos.mpr hvpos),
          inv_mul_cancel₀ hvpos.ne']
      have hbd := hM0 (t, TotalSpace.mk' E x u) ⟨ht, hu⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (riemannianNorm_nonneg _ _ _)] at hbd
      have hscale : riemannianNorm gRiem (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
          riemannianNorm gRiem x v *
            riemannianNorm gRiem (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x u) := by
        have hvu : v = riemannianNorm gRiem x v • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
        conv_lhs => rw [hvu, map_smul, riemannianNorm_smul, abs_of_pos hvpos]
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) hvpos.le

/-- Every compact subset `K` of a locally compact metric space `M` has an `ε`-neighborhood
contained in a compact set `W`. -/
public theorem exists_compact_thickening_of_isCompact
    [LocallyCompactSpace M] {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ W : Set M, IsCompact W ∧ ∀ x ∈ K, Metric.ball x δ ⊆ W := by
  obtain ⟨W, hWc, hKW⟩ := exists_compact_superset hK
  obtain ⟨δ, hδpos, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hKW
  refine ⟨δ, hδpos, W, hWc, fun x hx y hy ↦ interior_subset (hthick ?_)⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨x, hx, by rwa [Metric.mem_ball] at hy⟩

/-- Global uniform Lipschitz bound for `φ s` on `Λ` for all `s ∈ [0, T]`, deduced from
`hgRiem : gRiem.InducesRiemannianDistance`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.exists_flow_lipschitzOn
    (hgRiem : gRiem.InducesRiemannianDistance)
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (T : ℝ) :
    ∃ Lf : ℝ, 0 < Lf ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Λ, ∀ y ∈ Λ, dist (φ s x) (φ s y) ≤ Lf * dist x y :=
  withRiemannianManifold gRiem hgRiem fun hnorm ↦ by
    have hcr : IsCrFlow r φ X := h.1
    have hΛc : IsCompact Λ := h.2.1
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    obtain ⟨δ, hδpos, W, hWc, hW⟩ := exists_compact_thickening_of_isCompact hΛc
    obtain ⟨Kd, hKdpos, hKd⟩ := hcr.exists_mfderiv_bound_on_compact gRiem hWc (a := 0) (b := T)
    obtain ⟨D, hD⟩ := hΛc.isBounded.subset_closedBall h.2.2.1.some
    let Lf : ℝ := max Kd (4 * max D 1 / δ) + 1
    have hLfpos : 0 < Lf := by
      have : 0 < max Kd (4 * max D 1 / δ) := lt_of_lt_of_le hKdpos (le_max_left _ _)
      exact add_pos this zero_lt_one
    refine ⟨Lf, hLfpos, fun s hs x hx y hy ↦ ?_⟩
    by_cases hsmall : dist x y < δ / 2
    · suffices hle : dist (φ s x) (φ s y) ≤ Kd * dist x y by
        exact hle.trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ε' : ℝ := min (ε / Kd) (δ / 2 - dist x y)
      have hε'pos : 0 < ε' := lt_min (div_pos hε hKdpos) (sub_pos.mpr hsmall)
      obtain ⟨γ, hγ0, hγ1, hγc, hlen⟩ :=
        TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := 𝓘(ℝ, E))
          (lt_add_of_pos_right (dist x y) hε'pos)
      have hγinW : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ W := fun u hu ↦ by
        refine hW x hx ?_
        rw [Metric.mem_ball, dist_comm]
        have hed : edist (γ 0) (γ u) ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 1 :=
          (TauCeti.IsRiemannianManifold.edist_le_pathELength
            (hγc.mono (Set.Icc_subset_Icc_right hu.2)) hu.1).trans
            (Manifold.pathELength_mono le_rfl hu.2)
        rw [hγ0] at hed
        have hlt : edist x (γ u) < ENNReal.ofReal δ :=
          hed.trans_lt (hlen.trans_le (ENNReal.ofReal_le_ofReal (by
            have : ε' ≤ δ / 2 - dist x y := min_le_right _ _
            linarith only [this, hδpos])))
        rw [edist_dist] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hδpos).mp hlt
      let η : ℝ → M := fun u ↦ φ s (γ u)
      have hηc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Set.Icc 0 1) :=
        (hcr.contMDiff_apply_one s).comp_contMDiffOn hγc
      have hlen_η : Manifold.pathELength 𝓘(ℝ, E) η 0 1 ≤
          ENNReal.ofReal Kd * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
        rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
          Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
          ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun u hu ↦ ?_
        have hmdγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) u :=
          (hγc u hu).mdifferentiableWithinAt one_ne_zero
        have hmdφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (γ u) :=
          (hcr.mdifferentiable_apply s) (γ u)
        have hchain : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Set.Icc 0 1) u 1 =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (γ u)
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) u 1) := by
          have hcomp := mfderivWithin_comp u (hmdφ.mdifferentiableWithinAt (s := Set.univ)) hmdγ
            (fun _ _ ↦ Set.mem_univ _) (uniqueDiffOn_Icc zero_lt_one u hu).uniqueMDiffWithinAt
          have hcomp1 := DFunLike.congr_fun hcomp (1 : TangentSpace 𝓘(ℝ, ℝ) u)
          simpa only [η, Function.comp_def, mfderivWithin_univ,
            ContinuousLinearMap.comp_apply] using hcomp1
        rw [hchain, ← ofReal_norm, ← ofReal_norm, hnorm, hnorm,
          ← ENNReal.ofReal_mul hKdpos.le]
        exact ENNReal.ofReal_le_ofReal (hKd s hs (γ u) (hγinW u hu) _)
      have hedη : edist (φ s x) (φ s y) ≤ ENNReal.ofReal (Kd * (dist x y + ε')) := by
        calc edist (φ s x) (φ s y) = edist (η 0) (η 1) := by simp [η, hγ0, hγ1]
          _ ≤ Manifold.pathELength 𝓘(ℝ, E) η 0 1 :=
            TauCeti.IsRiemannianManifold.edist_le_pathELength hηc zero_le_one
          _ ≤ ENNReal.ofReal Kd * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := hlen_η
          _ ≤ ENNReal.ofReal Kd * ENNReal.ofReal (dist x y + ε') :=
            mul_le_mul_right hlen.le _
          _ = ENNReal.ofReal (Kd * (dist x y + ε')) := (ENNReal.ofReal_mul hKdpos.le).symm
      rw [edist_dist] at hedη
      have hdistη : dist (φ s x) (φ s y) ≤ Kd * (dist x y + ε') :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hedη
      have hKdε' : Kd * ε' ≤ ε := by
        have h1 : ε' ≤ ε / Kd := min_le_left _ _
        calc Kd * ε' ≤ Kd * (ε / Kd) := mul_le_mul_of_nonneg_left h1 hKdpos.le
          _ = ε := mul_div_cancel₀ ε hKdpos.ne'
      rw [mul_add] at hdistη
      linarith only [hdistη, hKdε']
    · have hge : δ / 2 ≤ dist x y := le_of_not_gt hsmall
      have hφx : φ s x ∈ Metric.closedBall h.2.2.1.some D := hD (h.mem_of_flow s hx)
      have hφy : φ s y ∈ Metric.closedBall h.2.2.1.some D := hD (h.mem_of_flow s hy)
      have hdist_le : dist (φ s x) (φ s y) ≤ 2 * max D 1 := by
        calc dist (φ s x) (φ s y)
            ≤ dist (φ s x) h.2.2.1.some + dist h.2.2.1.some (φ s y) := dist_triangle _ _ _
          _ ≤ D + D := add_le_add (Metric.mem_closedBall.mp hφx)
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hφy)
          _ ≤ 2 * max D 1 := by linarith only [le_max_left D 1]
      have hfrac : 2 * max D 1 ≤ (4 * max D 1 / δ) * dist x y := by
        have h1 : 0 ≤ 4 * max D 1 / δ := by positivity [le_max_right D 1]
        calc 2 * max D 1 = (4 * max D 1 / δ) * (δ / 2) := by field_simp; ring
          _ ≤ (4 * max D 1 / δ) * dist x y := mul_le_mul_of_nonneg_left hge h1
      exact hdist_le.trans (hfrac.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg))

end UniformBounds

/-! ### 4. Hyperbolic Splitting Projections, Equivariance, and Continuity -/

section SplittingDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Unique decomposition triple `(v_s, v_u, c)` for `v = v_s + v_u + c • X x` with `v_s ∈ Es x`
and `v_u ∈ Eu x` when `T_x M = Es x ⊕ Eu x ⊕ ℝ X(x)` (defaulting to `(0, 0, 0)` otherwise). -/
@[expose] public noncomputable def splitTriple
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x × TangentSpace 𝓘(ℝ, E) x × ℝ := by
  classical
  exact if h : ∃! t : TangentSpace 𝓘(ℝ, E) x × TangentSpace 𝓘(ℝ, E) x × ℝ,
      t.1 ∈ Es x ∧ t.2.1 ∈ Eu x ∧ t.1 + t.2.1 + t.2.2 • X x = v
    then Classical.choose h.exists else (0, 0, 0)

/-- Stable splitting projection `P_s(x) v ∈ Es x`. -/
@[expose] public noncomputable def splitProjS
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x :=
  (splitTriple Es Eu X x v).1

/-- Unstable splitting projection `P_u(x) v ∈ Eu x`. -/
@[expose] public noncomputable def splitProjU
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x :=
  (splitTriple Es Eu X x v).2.1

/-- Flow-direction time functional `α_x(v) ∈ ℝ` such that `P_c(x) v = α_x(v) • X x`. -/
@[expose] public noncomputable def splitTimeForm
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  (splitTriple Es Eu X x v).2.2

/-- Transverse splitting projection `P_H(x) v = P_s(x) v + P_u(x) v ∈ Es x ⊔ Eu x`. -/
@[expose] public noncomputable def splitProjH
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x :=
  splitProjS Es Eu X x v + splitProjU Es Eu X x v

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
@[simp] public lemma splitProjH_apply
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjH Es Eu X x v = splitProjS Es Eu X x v + splitProjU Es Eu X x v := rfl

end SplittingDefs

section SplittingAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Existence and uniqueness of the direct-sum decomposition `v = v_s + v_u + c • X x` at every
point `x ∈ Λ`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.existsUnique_splitting
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃! t : TangentSpace 𝓘(ℝ, E) x × TangentSpace 𝓘(ℝ, E) x × ℝ,
      t.1 ∈ Es x ∧ t.2.1 ∈ Eu x ∧ t.1 + t.2.1 + t.2.2 • X x = v := by
  have hdisjSU : Es x ⊓ Eu x = ⊥ := h.2.2.2.2.2.2.2.1 x hx
  have hdisjC : (Es x ⊔ Eu x) ⊓ Submodule.span ℝ {X x} = ⊥ := h.2.2.2.2.2.2.2.2.1 x hx
  have hspan : Es x ⊔ Eu x ⊔ Submodule.span ℝ {X x} = ⊤ := h.2.2.2.2.2.2.2.2.2.1 x hx
  have hXne : X x ≠ 0 := h.2.2.2.2.1 x hx
  have hvmem : v ∈ (Es x ⊔ Eu x) ⊔ Submodule.span ℝ {X x} := by rw [hspan]; trivial
  obtain ⟨hvec, hhvec, cvec, hcvec, rfl⟩ := Submodule.mem_sup.mp hvmem
  obtain ⟨vs, hvs, vu, hvu, rfl⟩ := Submodule.mem_sup.mp hhvec
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hcvec
  refine ⟨(vs, vu, c), ⟨hvs, hvu, rfl⟩, ?_⟩
  rintro ⟨vs', vu', c'⟩ ⟨hvs', hvu', heq⟩
  have hdiffH : (vs' - vs) + (vu' - vu) = (c - c') • X x := by
    have h2 : (vs' - vs) + (vu' - vu) + (c' - c) • X x = 0 := by
      rw [sub_smul]
      calc (vs' - vs) + (vu' - vu) + (c' • X x - c • X x)
          = (vs' + vu' + c' • X x) - (vs + vu + c • X x) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have h3 : (vs' - vs) + (vu' - vu) = -((c' - c) • X x) := eq_neg_of_add_eq_zero_left h2
    rw [h3, ← neg_smul, neg_sub]
  have hmemInf : (c - c') • X x ∈ (Es x ⊔ Eu x) ⊓ Submodule.span ℝ {X x} := by
    refine ⟨?_, Submodule.mem_span_singleton.mpr ⟨c - c', rfl⟩⟩
    rw [← hdiffH]
    exact Submodule.add_mem_sup ((Es x).sub_mem hvs' hvs) ((Eu x).sub_mem hvu' hvu)
  rw [hdisjC, Submodule.mem_bot] at hmemInf
  have hceq : c' = c := by
    rcases smul_eq_zero.mp hmemInf with h0 | h0
    · linarith
    · exact (hXne h0).elim
  have hsu : vs' - vs = -(vu' - vu) := by
    rw [hceq, sub_self, zero_smul] at hdiffH
    exact eq_neg_of_add_eq_zero_left hdiffH
  have hmemSU : vs' - vs ∈ Es x ⊓ Eu x :=
    ⟨(Es x).sub_mem hvs' hvs, hsu ▸ ((Eu x).neg_mem ((Eu x).sub_mem hvu' hvu))⟩
  rw [hdisjSU, Submodule.mem_bot] at hmemSU
  have hvseq : vs' = vs := sub_eq_zero.mp hmemSU
  have hvueq : vu' = vu := by
    rw [hvseq, sub_self, eq_comm, neg_eq_zero] at hsu
    exact sub_eq_zero.mp hsu
  exact Prod.ext hvseq (Prod.ext hvueq hceq)

/-- Characterization of `splitTriple` at `x ∈ Λ` by uniqueness. -/
public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_eq_iff
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x)
    (t : TangentSpace 𝓘(ℝ, E) x × TangentSpace 𝓘(ℝ, E) x × ℝ) :
    splitTriple Es Eu X x v = t ↔
      t.1 ∈ Es x ∧ t.2.1 ∈ Eu x ∧ t.1 + t.2.1 + t.2.2 • X x = v := by
  have hu := h.existsUnique_splitting hx v
  have hspec : (splitTriple Es Eu X x v).1 ∈ Es x ∧ (splitTriple Es Eu X x v).2.1 ∈ Eu x ∧
      (splitTriple Es Eu X x v).1 + (splitTriple Es Eu X x v).2.1 +
        (splitTriple Es Eu X x v).2.2 • X x = v := by
    classical
    simpa only [splitTriple, hu, ↓reduceDIte] using Classical.choose_spec hu.exists
  exact ⟨fun heq ↦ heq ▸ hspec, fun ht ↦ hu.unique hspec ht⟩

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjS_mem
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjS Es Eu X x v ∈ Es x :=
  ((h.splitTriple_eq_iff hx v _).mp rfl).1

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjU_mem
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjU Es Eu X x v ∈ Eu x :=
  ((h.splitTriple_eq_iff hx v _).mp rfl).2.1

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjH_mem
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjH Es Eu X x v ∈ Es x ⊔ Eu x :=
  Submodule.add_mem_sup (h.splitProjS_mem hx v) (h.splitProjU_mem hx v)

public theorem IsUniformlyHyperbolicFlowSetWith.split_decomp
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjS Es Eu X x v + splitProjU Es Eu X x v +
      splitTimeForm Es Eu X x v • X x = v :=
  ((h.splitTriple_eq_iff hx v _).mp rfl).2.2

public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_add
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v w : TangentSpace 𝓘(ℝ, E) x) :
    splitTriple Es Eu X x (v + w) =
      (splitProjS Es Eu X x v + splitProjS Es Eu X x w,
        splitProjU Es Eu X x v + splitProjU Es Eu X x w,
        splitTimeForm Es Eu X x v + splitTimeForm Es Eu X x w) :=
  (h.splitTriple_eq_iff hx (v + w) _).mpr
    ⟨(Es x).add_mem (h.splitProjS_mem hx v) (h.splitProjS_mem hx w),
     (Eu x).add_mem (h.splitProjU_mem hx v) (h.splitProjU_mem hx w), by
      rw [add_smul]
      calc splitProjS Es Eu X x v + splitProjS Es Eu X x w +
            (splitProjU Es Eu X x v + splitProjU Es Eu X x w) +
            (splitTimeForm Es Eu X x v • X x + splitTimeForm Es Eu X x w • X x)
          = (splitProjS Es Eu X x v + splitProjU Es Eu X x v + splitTimeForm Es Eu X x v • X x) +
            (splitProjS Es Eu X x w + splitProjU Es Eu X x w +
              splitTimeForm Es Eu X x w • X x) := by abel
        _ = v + w := by rw [h.split_decomp hx v, h.split_decomp hx w]⟩

public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (a : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitTriple Es Eu X x (a • v) =
      (a • splitProjS Es Eu X x v, a • splitProjU Es Eu X x v,
        a * splitTimeForm Es Eu X x v) :=
  (h.splitTriple_eq_iff hx (a • v) _).mpr
    ⟨(Es x).smul_mem a (h.splitProjS_mem hx v),
     (Eu x).smul_mem a (h.splitProjU_mem hx v), by
      rw [mul_smul, ← smul_add, ← smul_add, h.split_decomp hx v]⟩

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjS_add
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v w : TangentSpace 𝓘(ℝ, E) x) :
    splitProjS Es Eu X x (v + w) = splitProjS Es Eu X x v + splitProjS Es Eu X x w :=
  congrArg Prod.fst (h.splitTriple_add hx v w)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjU_add
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v w : TangentSpace 𝓘(ℝ, E) x) :
    splitProjU Es Eu X x (v + w) = splitProjU Es Eu X x v + splitProjU Es Eu X x w :=
  congrArg (fun t ↦ t.2.1) (h.splitTriple_add hx v w)

public theorem IsUniformlyHyperbolicFlowSetWith.splitTimeForm_add
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (v w : TangentSpace 𝓘(ℝ, E) x) :
    splitTimeForm Es Eu X x (v + w) =
      splitTimeForm Es Eu X x v + splitTimeForm Es Eu X x w :=
  congrArg (fun t ↦ t.2.2) (h.splitTriple_add hx v w)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjS_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (a : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjS Es Eu X x (a • v) = a • splitProjS Es Eu X x v :=
  congrArg Prod.fst (h.splitTriple_smul hx a v)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjU_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (a : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjU Es Eu X x (a • v) = a • splitProjU Es Eu X x v :=
  congrArg (fun t ↦ t.2.1) (h.splitTriple_smul hx a v)

public theorem IsUniformlyHyperbolicFlowSetWith.splitTimeForm_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) (a : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitTimeForm Es Eu X x (a • v) = a * splitTimeForm Es Eu X x v :=
  congrArg (fun t ↦ t.2.2) (h.splitTriple_smul hx a v)

public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_of_mem_Es
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x) :
    splitTriple Es Eu X x v = (v, 0, 0) :=
  (h.splitTriple_eq_iff hx v (v, 0, 0)).mpr ⟨hv, (Eu x).zero_mem, by simp⟩

public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_of_mem_Eu
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Eu x) :
    splitTriple Es Eu X x v = (0, v, 0) :=
  (h.splitTriple_eq_iff hx v (0, v, 0)).mpr ⟨(Es x).zero_mem, hv, by simp⟩

public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_vectorField
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) :
    splitTriple Es Eu X x (X x) = (0, 0, 1) :=
  (h.splitTriple_eq_iff hx (X x) (0, 0, 1)).mpr ⟨(Es x).zero_mem, (Eu x).zero_mem, by simp⟩

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjS_of_mem_Es
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x) :
    splitProjS Es Eu X x v = v :=
  congrArg Prod.fst (h.splitTriple_of_mem_Es hx hv)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjU_of_mem_Es
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x) :
    splitProjU Es Eu X x v = 0 :=
  congrArg (fun t ↦ t.2.1) (h.splitTriple_of_mem_Es hx hv)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjS_of_mem_Eu
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Eu x) :
    splitProjS Es Eu X x v = 0 :=
  congrArg Prod.fst (h.splitTriple_of_mem_Eu hx hv)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjU_of_mem_Eu
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Eu x) :
    splitProjU Es Eu X x v = v :=
  congrArg (fun t ↦ t.2.1) (h.splitTriple_of_mem_Eu hx hv)

public theorem IsUniformlyHyperbolicFlowSetWith.splitTimeForm_of_mem_H
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x ⊔ Eu x) :
    splitTimeForm Es Eu X x v = 0 := by
  obtain ⟨vs, hvs, vu, hvu, rfl⟩ := Submodule.mem_sup.mp hv
  have ht := (h.splitTriple_eq_iff hx (vs + vu) (vs, vu, 0)).mpr ⟨hvs, hvu, by simp⟩
  exact congrArg (fun t ↦ t.2.2) ht

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjH_of_mem_H
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x ⊔ Eu x) :
    splitProjH Es Eu X x v = v := by
  have hdec := h.split_decomp hx v
  rw [h.splitTimeForm_of_mem_H hx hv, zero_smul, add_zero] at hdec
  exact hdec

/-- Equivariance of the splitting triple under the flow differential `mfderiv (φ t)`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.splitTriple_mfderiv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (t : ℝ) {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitTriple Es Eu X (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (splitProjS Es Eu X x v),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (splitProjU Es Eu X x v),
        splitTimeForm Es Eu X x v) := by
  have hφx : φ t x ∈ Λ := by
    rw [← h.2.2.2.1 t]; exact ⟨x, hx, rfl⟩
  refine (h.splitTriple_eq_iff hφx _ _).mpr ⟨?_, ?_, ?_⟩
  · rw [← h.2.2.2.2.2.2.2.2.2.2.1 t x hx]
    exact ⟨splitProjS Es Eu X x v, h.splitProjS_mem hx v, rfl⟩
  · rw [← h.2.2.2.2.2.2.2.2.2.2.2.1 t x hx]
    exact ⟨splitProjU Es Eu X x v, h.splitProjU_mem hx v, rfl⟩
  · rw [← h.1.mfderiv_apply_vectorField t x, ← map_smul, ← map_add, ← map_add,
      h.split_decomp hx v]

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjS_mfderiv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (t : ℝ) {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjS Es Eu X (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (splitProjS Es Eu X x v) :=
  congrArg Prod.fst (h.splitTriple_mfderiv t hx v)

public theorem IsUniformlyHyperbolicFlowSetWith.splitProjU_mfderiv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (t : ℝ) {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitProjU Es Eu X (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (splitProjU Es Eu X x v) :=
  congrArg (fun p ↦ p.2.1) (h.splitTriple_mfderiv t hx v)

public theorem IsUniformlyHyperbolicFlowSetWith.splitTimeForm_mfderiv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (t : ℝ) {x : M} (hx : x ∈ Λ) (v : TangentSpace 𝓘(ℝ, E) x) :
    splitTimeForm Es Eu X (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
      splitTimeForm Es Eu X x v :=
  congrArg (fun p ↦ p.2.2) (h.splitTriple_mfderiv t hx v)

end SplittingAPI

section SplittingContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Elementary exponential decay elimination: if `a ≥ 0` satisfies `a ≤ exp (-lam * t) * K` for
all `t ≥ 0` with `lam > 0` and `K ≥ 0`, then `a = 0`. -/
private lemma eq_zero_of_forall_le_exp_neg_mul {a lam K : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam)
    (hK : 0 ≤ K) (hbound : ∀ t : ℝ, 0 ≤ t → a ≤ Real.exp (-lam * t) * K) : a = 0 := by
  by_contra hne
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let t0 : ℝ := (Real.log ((K + 1) / a) + 1) / lam
  have hexp : Real.exp (-lam * max t0 0) ≤ Real.exp (-lam * t0) :=
    Real.exp_le_exp.mpr (by nlinarith [le_max_left t0 0])
  have hmul : -lam * t0 = -(Real.log ((K + 1) / a) + 1) := by
    dsimp only [t0]; field_simp [hlam.ne']
  have hexp_lt : Real.exp (-lam * t0) < a / (K + 1) := by
    rw [hmul, Real.exp_neg, Real.exp_add, Real.exp_log (by positivity)]
    have hdivpos : 0 < (K + 1) / a := by positivity
    have he1 : 1 < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have hinv := inv_strictAnti₀ hdivpos (lt_mul_of_one_lt_right hdivpos he1)
    rwa [inv_div] at hinv
  have hlt : Real.exp (-lam * max t0 0) * K < a := by
    calc Real.exp (-lam * max t0 0) * K
        ≤ Real.exp (-lam * t0) * (K + 1) := by
          have := mul_le_mul_of_nonneg_right hexp hK
          linarith [Real.exp_pos (-lam * t0)]
      _ < (a / (K + 1)) * (K + 1) := mul_lt_mul_of_pos_right hexp_lt (by positivity)
      _ = a := div_mul_cancel₀ _ (by positivity)
  linarith [hbound (max t0 0) (le_max_right _ _)]

/-- Unstable vectors expand exponentially in forward time:
`‖v‖_g ≤ C * exp (-lam * t) * ‖d(φ t)_x v‖_g` for `t ≥ 0` and `v ∈ Eu x`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.norm_le_mfderiv_of_mem_Eu
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {t : ℝ} (ht : 0 ≤ t)
    {w : TangentSpace 𝓘(ℝ, E) x} (hw : w ∈ Eu x) :
    riemannianNorm gRiem x w ≤
      C * Real.exp (-lam * t) * riemannianNorm gRiem (φ t x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x w) := by
  have hφx : φ t x ∈ Λ := h.mem_of_flow t hx
  have hmw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x w ∈ Eu (φ t x) := by
    rw [← h.2.2.2.2.2.2.2.2.2.2.2.1 t x hx]; exact ⟨w, hw, rfl⟩
  have hneg := h.norm_mfderiv_neg_le_of_mem_Eu hφx ht hmw
  have hinv : φ (-t) (φ t x) = x := by rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have hinvv := h.1.mfderiv_neg_comp t x w
  have heq : riemannianNorm gRiem (φ (-t) (φ t x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x w)) =
      riemannianNorm gRiem x w := by
    revert hinvv
    generalize hq : φ (-t) (φ t x) = q at hinv ⊢
    subst hinv
    intro hv; rw [hv]
  rwa [heq] at hneg

/-- Stable vectors expand exponentially in backward time:
`‖v‖_g ≤ C * exp (-lam * t) * ‖d(φ (-t))_x v‖_g` for `t ≥ 0` and `v ∈ Es x`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.norm_le_mfderiv_neg_of_mem_Es
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {t : ℝ} (ht : 0 ≤ t)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x) :
    riemannianNorm gRiem x v ≤
      C * Real.exp (-lam * t) * riemannianNorm gRiem (φ (-t) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) := by
  have hφx : φ (-t) x ∈ Λ := h.mem_of_flow (-t) hx
  have hmv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v ∈ Es (φ (-t) x) := by
    rw [← h.2.2.2.2.2.2.2.2.2.2.1 (-t) x hx]; exact ⟨v, hv, rfl⟩
  have hpos := h.2.2.2.2.2.2.2.2.2.2.2.2.1 (φ (-t) x) hφx t ht _ hmv
  have hinv : φ t (φ (-t) x) = x := by rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
  have hinvv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) (φ (-t) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) = v := by
    rw [← h.1.mfderiv_add_apply t (-t) x v, add_neg_cancel, h.1.mfderiv_zero x]; rfl
  have heq : riemannianNorm gRiem (φ t (φ (-t) x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v)) =
      riemannianNorm gRiem x v := by
    revert hinvv
    generalize hq : φ t (φ (-t) x) = q at hinv ⊢
    subst hinv
    intro hv'; rw [hv']
  rwa [heq] at hpos

/-- Characterization of `Es x` by forward exponential decay. -/
public theorem IsUniformlyHyperbolicFlowSetWith.mem_Es_of_forall_norm_mfderiv_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x}
    (hdec : ∀ t : ℝ, 0 ≤ t →
      riemannianNorm gRiem (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
        C * Real.exp (-lam * t) * riemannianNorm gRiem x v) :
    v ∈ Es x := by
  obtain ⟨mX, MX, hmXpos, hmXle, hXbd⟩ := h.exists_vectorField_bounds
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one h.2.2.2.2.2.1
  have hlam : 0 < lam := h.2.2.2.2.2.2.1
  let vs := splitProjS Es Eu X x v
  let vu := splitProjU Es Eu X x v
  let c := splitTimeForm Es Eu X x v
  have hvs : vs ∈ Es x := h.splitProjS_mem hx v
  have hvu : vu ∈ Eu x := h.splitProjU_mem hx v
  have hv_eq : v = vs + vu + c • X x := (h.split_decomp hx v).symm
  have hvu_zero : vu = 0 := by
    refine (riemannianNorm_eq_zero_iff gRiem x vu).mp ?_
    let B : ℝ := C * (riemannianNorm gRiem x v + riemannianNorm gRiem x vs) + |c| * MX
    have hBnn : 0 ≤ C * B := by
      dsimp only [B]
      have := riemannianNorm_nonneg gRiem x v
      have := riemannianNorm_nonneg gRiem x vs
      have : 0 ≤ MX := by linarith
      positivity
    refine eq_zero_of_forall_le_exp_neg_mul
      (riemannianNorm_nonneg gRiem x vu) hlam hBnn fun t ht ↦ ?_
    have h1 := h.norm_le_mfderiv_of_mem_Eu hx ht hvu
    have hsub : vu = v - vs - c • X x := by rw [hv_eq]; abel
    have hmap : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vu =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v -
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vs - c • X (φ t x) := by
      rw [hsub, map_sub, map_sub, map_smul, h.1.mfderiv_apply_vectorField t x]
    have hnorm_vu : riemannianNorm gRiem (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vu) ≤ B := by
      rw [hmap]
      have htri1 := riemannianNorm_sub_le gRiem (φ t x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v - mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vs)
        (c • X (φ t x))
      have htri2 := riemannianNorm_sub_le gRiem (φ t x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vs)
      have hv_bd := hdec t ht
      have hvs_bd := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ht vs hvs
      have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hXc : riemannianNorm gRiem (φ t x) (c • X (φ t x)) ≤ |c| * MX := by
        rw [riemannianNorm_smul]
        exact mul_le_mul_of_nonneg_left (hXbd (φ t x) (h.mem_of_flow t hx)).2 (abs_nonneg c)
      have h1' : C * Real.exp (-lam * t) * riemannianNorm gRiem x v ≤
          C * riemannianNorm gRiem x v := by
        have := mul_le_mul_of_nonneg_left hexp_le hCpos.le
        nlinarith [riemannianNorm_nonneg gRiem x v]
      have h2' : C * Real.exp (-lam * t) * riemannianNorm gRiem x vs ≤
          C * riemannianNorm gRiem x vs := by
        have := mul_le_mul_of_nonneg_left hexp_le hCpos.le
        nlinarith [riemannianNorm_nonneg gRiem x vs]
      dsimp only [B]; linarith
    calc riemannianNorm gRiem x vu
        ≤ C * Real.exp (-lam * t) * B :=
          h1.trans (mul_le_mul_of_nonneg_left hnorm_vu (by positivity))
      _ = Real.exp (-lam * t) * (C * B) := by ring
  have hc_zero : c = 0 := by
    have hcm : |c| * mX = 0 := by
      let A : ℝ := C * (riemannianNorm gRiem x v + riemannianNorm gRiem x vs)
      have hAnn : 0 ≤ A := by
        dsimp only [A]
        have := riemannianNorm_nonneg gRiem x v
        have := riemannianNorm_nonneg gRiem x vs
        positivity
      refine eq_zero_of_forall_le_exp_neg_mul (mul_nonneg (abs_nonneg c) hmXpos.le)
        hlam hAnn fun t ht ↦ ?_
      have hmap : c • X (φ t x) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v - mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vs := by
        have hv1 : c • X x = v - vs := by rw [hv_eq, hvu_zero]; abel
        rw [← h.1.mfderiv_apply_vectorField t x, ← map_smul, hv1, map_sub]
      have hlow : |c| * mX ≤ riemannianNorm gRiem (φ t x) (c • X (φ t x)) := by
        rw [riemannianNorm_smul]
        exact mul_le_mul_of_nonneg_left (hXbd (φ t x) (h.mem_of_flow t hx)).1 (abs_nonneg c)
      rw [hmap] at hlow
      have htri := riemannianNorm_sub_le gRiem (φ t x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x vs)
      have hv_bd := hdec t ht
      have hvs_bd := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ht vs hvs
      dsimp only [A]; linarith
    exact abs_eq_zero.mp ((mul_eq_zero.mp hcm).resolve_right hmXpos.ne')
  rw [hv_eq, hvu_zero, hc_zero, zero_smul, add_zero, add_zero]
  exact hvs

/-- Characterization of `Eu x` by backward exponential decay. -/
public theorem IsUniformlyHyperbolicFlowSetWith.mem_Eu_of_forall_norm_mfderiv_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace 𝓘(ℝ, E) x}
    (hdec : ∀ t : ℝ, 0 ≤ t →
      riemannianNorm gRiem (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) ≤
        C * Real.exp (-lam * t) * riemannianNorm gRiem x v) :
    v ∈ Eu x := by
  obtain ⟨mX, MX, hmXpos, hmXle, hXbd⟩ := h.exists_vectorField_bounds
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one h.2.2.2.2.2.1
  have hlam : 0 < lam := h.2.2.2.2.2.2.1
  let vs := splitProjS Es Eu X x v
  let vu := splitProjU Es Eu X x v
  let c := splitTimeForm Es Eu X x v
  have hvs : vs ∈ Es x := h.splitProjS_mem hx v
  have hvu : vu ∈ Eu x := h.splitProjU_mem hx v
  have hv_eq : v = vs + vu + c • X x := (h.split_decomp hx v).symm
  have hvs_zero : vs = 0 := by
    refine (riemannianNorm_eq_zero_iff gRiem x vs).mp ?_
    let B : ℝ := C * (riemannianNorm gRiem x v + riemannianNorm gRiem x vu) + |c| * MX
    have hBnn : 0 ≤ C * B := by
      dsimp only [B]
      have := riemannianNorm_nonneg gRiem x v
      have := riemannianNorm_nonneg gRiem x vu
      have : 0 ≤ MX := by linarith
      positivity
    refine eq_zero_of_forall_le_exp_neg_mul
      (riemannianNorm_nonneg gRiem x vs) hlam hBnn fun t ht ↦ ?_
    have h1 := h.norm_le_mfderiv_neg_of_mem_Es hx ht hvs
    have hsub : vs = v - vu - c • X x := by rw [hv_eq]; abel
    have hmap : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vs =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v -
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vu - c • X (φ (-t) x) := by
      rw [hsub, map_sub, map_sub, map_smul, h.1.mfderiv_apply_vectorField (-t) x]
    have hnorm_vs :
        riemannianNorm gRiem (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vs) ≤ B := by
      rw [hmap]
      have htri1 := riemannianNorm_sub_le gRiem (φ (-t) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v - mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vu)
        (c • X (φ (-t) x))
      have htri2 := riemannianNorm_sub_le gRiem (φ (-t) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vu)
      have hv_bd := hdec t ht
      have hvu_bd := h.norm_mfderiv_neg_le_of_mem_Eu hx ht hvu
      have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hXc : riemannianNorm gRiem (φ (-t) x) (c • X (φ (-t) x)) ≤ |c| * MX := by
        rw [riemannianNorm_smul]
        exact mul_le_mul_of_nonneg_left (hXbd (φ (-t) x) (h.mem_of_flow (-t) hx)).2 (abs_nonneg c)
      have h1' : C * Real.exp (-lam * t) * riemannianNorm gRiem x v ≤
          C * riemannianNorm gRiem x v := by
        have := mul_le_mul_of_nonneg_left hexp_le hCpos.le
        nlinarith [riemannianNorm_nonneg gRiem x v]
      have h2' : C * Real.exp (-lam * t) * riemannianNorm gRiem x vu ≤
          C * riemannianNorm gRiem x vu := by
        have := mul_le_mul_of_nonneg_left hexp_le hCpos.le
        nlinarith [riemannianNorm_nonneg gRiem x vu]
      dsimp only [B]; linarith
    calc riemannianNorm gRiem x vs
        ≤ C * Real.exp (-lam * t) * B :=
          h1.trans (mul_le_mul_of_nonneg_left hnorm_vs (by positivity))
      _ = Real.exp (-lam * t) * (C * B) := by ring
  have hc_zero : c = 0 := by
    have hcm : |c| * mX = 0 := by
      let A : ℝ := C * (riemannianNorm gRiem x v + riemannianNorm gRiem x vu)
      have hAnn : 0 ≤ A := by
        dsimp only [A]
        have := riemannianNorm_nonneg gRiem x v
        have := riemannianNorm_nonneg gRiem x vu
        positivity
      refine eq_zero_of_forall_le_exp_neg_mul (mul_nonneg (abs_nonneg c) hmXpos.le)
        hlam hAnn fun t ht ↦ ?_
      have hmap : c • X (φ (-t) x) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v - mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vu := by
        have hv1 : c • X x = v - vu := by rw [hv_eq, hvs_zero]; abel
        rw [← h.1.mfderiv_apply_vectorField (-t) x, ← map_smul, hv1, map_sub]
      have hlow : |c| * mX ≤ riemannianNorm gRiem (φ (-t) x) (c • X (φ (-t) x)) := by
        rw [riemannianNorm_smul]
        exact mul_le_mul_of_nonneg_left (hXbd (φ (-t) x) (h.mem_of_flow (-t) hx)).1 (abs_nonneg c)
      rw [hmap] at hlow
      have htri := riemannianNorm_sub_le gRiem (φ (-t) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x vu)
      have hv_bd := hdec t ht
      have hvu_bd := h.norm_mfderiv_neg_le_of_mem_Eu hx ht hvu
      dsimp only [A]; linarith
    exact abs_eq_zero.mp ((mul_eq_zero.mp hcm).resolve_right hmXpos.ne')
  rw [hv_eq, hvs_zero, hc_zero, zero_smul, zero_add, add_zero]
  exact hvu

/-- The stable subbundle over `Λ` is closed in `TangentBundle 𝓘(ℝ, E) M`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.isClosed_Es_bundle
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) :
    IsClosed {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ ∧ z.2 ∈ Es z.proj} := by
  have hΛclosed : IsClosed Λ := h.2.1.isClosed
  have heq : {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ ∧ z.2 ∈ Es z.proj} =
      (TotalSpace.proj ⁻¹' Λ) ∩
      ⋂ t : {t : ℝ // 0 ≤ t}, {z : TangentBundle 𝓘(ℝ, E) M |
        riemannianNorm gRiem (φ t.1 z.proj) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t.1) z.proj z.2) ≤
          C * Real.exp (-lam * t.1) * riemannianNorm gRiem z.proj z.2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨hzΛ, hzv⟩
      exact ⟨hzΛ, fun t ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.1 z.proj hzΛ t.1 t.2 z.2 hzv⟩
    · rintro ⟨hzΛ, hdec⟩
      exact ⟨hzΛ, h.mem_Es_of_forall_norm_mfderiv_le hzΛ fun t ht ↦ hdec ⟨t, ht⟩⟩
  rw [heq]
  refine (hΛclosed.preimage (FiberBundle.continuous_proj E _)).inter (isClosed_iInter fun t ↦ ?_)
  exact isClosed_le
    ((h.1.continuous_riemannianNorm_mfderiv gRiem).comp (continuous_const.prodMk continuous_id))
    (continuous_const.mul (continuous_riemannianNorm gRiem))

/-- The unstable subbundle over `Λ` is closed in `TangentBundle 𝓘(ℝ, E) M`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.isClosed_Eu_bundle
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) :
    IsClosed {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ ∧ z.2 ∈ Eu z.proj} := by
  have hΛclosed : IsClosed Λ := h.2.1.isClosed
  have heq : {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ ∧ z.2 ∈ Eu z.proj} =
      (TotalSpace.proj ⁻¹' Λ) ∩
      ⋂ t : {t : ℝ // 0 ≤ t}, {z : TangentBundle 𝓘(ℝ, E) M |
        riemannianNorm gRiem (φ (-t.1) z.proj) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t.1)) z.proj z.2) ≤
          C * Real.exp (-lam * t.1) * riemannianNorm gRiem z.proj z.2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨hzΛ, hzv⟩
      exact ⟨hzΛ, fun t ↦ h.norm_mfderiv_neg_le_of_mem_Eu hzΛ t.2 hzv⟩
    · rintro ⟨hzΛ, hdec⟩
      exact ⟨hzΛ, h.mem_Eu_of_forall_norm_mfderiv_le hzΛ fun t ht ↦ hdec ⟨t, ht⟩⟩
  rw [heq]
  refine (hΛclosed.preimage (FiberBundle.continuous_proj E _)).inter (isClosed_iInter fun t ↦ ?_)
  exact isClosed_le
    ((h.1.continuous_riemannianNorm_mfderiv gRiem).comp (continuous_const.prodMk continuous_id))
    (continuous_const.mul (continuous_riemannianNorm gRiem))

/-- Helper: fiberwise addition on pairs of tangent vectors over the same base point preserves
filter limits in `TangentBundle 𝓘(ℝ, E) M`. -/
private lemma tendsto_fiber_add
    {ι : Type*} {F : Filter ι} {x : M}
    {a b : ι → TangentBundle 𝓘(ℝ, E) M}
    {va vb : TangentSpace 𝓘(ℝ, E) x}
    (ha : Tendsto a F (𝓝 (TotalSpace.mk' E x va)))
    (hb : Tendsto b F (𝓝 (TotalSpace.mk' E x vb)))
    (hsame : ∀ i, (a i).proj = (b i).proj) :
    Tendsto (fun i ↦ TotalSpace.mk' E (a i).proj
      ((a i).2 + cast (congrArg (TangentSpace 𝓘(ℝ, E)) (hsame i).symm) (b i).2))
      F (𝓝 (TotalSpace.mk' E x (va + vb))) := by
  let e := trivializationAt E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have ha' := (e.tendsto_nhds_iff (e.mem_source.mpr hxe)).mp ha
  have hb' := (e.tendsto_nhds_iff (e.mem_source.mpr hxe)).mp hb
  rw [e.tendsto_nhds_iff (e.mem_source.mpr hxe)]
  refine ⟨ha'.1, ?_⟩
  have hmem : ∀ᶠ i in F, (a i).proj ∈ e.baseSet := ha'.1 (e.open_baseSet.mem_nhds hxe)
  have hadd := ha'.2.add hb'.2
  have hlim_eq : (e (TotalSpace.mk' E x va)).2 + (e (TotalSpace.mk' E x vb)).2 =
      (e (TotalSpace.mk' E x (va + vb))).2 := ((e.linear ℝ hxe).map_add va vb).symm
  rw [hlim_eq] at hadd
  refine hadd.congr' (hmem.mono fun i hi ↦ ?_)
  change (e (a i)).2 + (e (b i)).2 =
    (e (TotalSpace.mk' E (a i).proj
      ((a i).2 + cast (congrArg (TangentSpace 𝓘(ℝ, E)) (hsame i).symm) (b i).2))).2
  have hba : TotalSpace.mk' E (a i).proj
      (cast (congrArg (TangentSpace 𝓘(ℝ, E)) (hsame i).symm) (b i).2) = b i :=
    TotalSpace.ext (hsame i) (by dsimp only; exact cast_heq _ _)
  rw [(e.linear ℝ hi).map_add]
  exact congrArg (fun z ↦ (e (a i)).2 + (e z).2) hba.symm

/-- Helper: fiberwise scalar multiplication by `c i` along a continuous section `X` preserves
filter limits in `TangentBundle 𝓘(ℝ, E) M`. -/
private lemma tendsto_fiber_smul_section
    {ι : Type*} {F : Filter ι} {x : M} {c0 : ℝ}
    {p : ι → M} {c : ι → ℝ}
    (hX : Continuous (fun y : M ↦ TotalSpace.mk' E y (X y)))
    (hp : Tendsto p F (𝓝 x)) (hc : Tendsto c F (𝓝 c0)) :
    Tendsto (fun i ↦ TotalSpace.mk' E (p i) (c i • X (p i))) F
      (𝓝 (TotalSpace.mk' E x (c0 • X x))) := by
  let e := trivializationAt E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hX' := (e.tendsto_nhds_iff (e.mem_source.mpr hxe)).mp ((hX.tendsto x).comp hp)
  rw [e.tendsto_nhds_iff (e.mem_source.mpr hxe)]
  refine ⟨hp, ?_⟩
  have hsmul := hc.smul hX'.2
  have hlim_eq : c0 • (e (TotalSpace.mk' E x (X x))).2 =
      (e (TotalSpace.mk' E x (c0 • X x))).2 := ((e.linear ℝ hxe).map_smul c0 (X x)).symm
  rw [hlim_eq] at hsmul
  have hmem : ∀ᶠ i in F, p i ∈ e.baseSet := hp (e.open_baseSet.mem_nhds hxe)
  refine hsmul.congr' (hmem.mono fun i hi ↦ ?_)
  change c i • (e (TotalSpace.mk' E (p i) (X (p i)))).2 =
    (e (TotalSpace.mk' E (p i) (c i • X (p i)))).2
  exact ((e.linear ℝ hi).map_smul (c i) (X (p i))).symm

variable [FiniteDimensional ℝ E]

/-- Uniform operator-norm bounds on `splitProjS`, `splitProjU`, and `splitTimeForm` across `Λ`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.exists_splitting_bounds
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Λ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      riemannianNorm gRiem x (splitProjS Es Eu X x v) ≤ B * riemannianNorm gRiem x v ∧
      riemannianNorm gRiem x (splitProjU Es Eu X x v) ≤ B * riemannianNorm gRiem x v ∧
      |splitTimeForm Es Eu X x v| ≤ B * riemannianNorm gRiem x v :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    have hunit : ∃ B0 : ℝ, 0 < B0 ∧ ∀ x ∈ Λ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        riemannianNorm gRiem x v = 1 →
        riemannianNorm gRiem x (splitProjS Es Eu X x v) +
          riemannianNorm gRiem x (splitProjU Es Eu X x v) +
          |splitTimeForm Es Eu X x v| ≤ B0 := by
      by_contra hnot
      push Not at hnot
      choose xseq hxΛ vseq hv1 hbig using fun n : ℕ ↦ hnot ((n : ℝ) + 1) (by positivity)
      let Mseq : ℕ → ℝ := fun n ↦
        riemannianNorm gRiem (xseq n) (splitProjS Es Eu X (xseq n) (vseq n)) +
          riemannianNorm gRiem (xseq n) (splitProjU Es Eu X (xseq n) (vseq n)) +
          |splitTimeForm Es Eu X (xseq n) (vseq n)|
      have hMgt : ∀ n : ℕ, (n : ℝ) + 1 < Mseq n := hbig
      have hMpos : ∀ n : ℕ, 0 < Mseq n := fun n ↦ lt_trans (by positivity) (hMgt n)
      let as : ℕ → TangentBundle 𝓘(ℝ, E) M := fun n ↦
        TotalSpace.mk' E (xseq n) ((Mseq n)⁻¹ • splitProjS Es Eu X (xseq n) (vseq n))
      let au : ℕ → TangentBundle 𝓘(ℝ, E) M := fun n ↦
        TotalSpace.mk' E (xseq n) ((Mseq n)⁻¹ • splitProjU Es Eu X (xseq n) (vseq n))
      let ac : ℕ → ℝ := fun n ↦ (Mseq n)⁻¹ * splitTimeForm Es Eu X (xseq n) (vseq n)
      let K1 : Set (TangentBundle 𝓘(ℝ, E) M) := {z | z.proj ∈ Λ ∧ ‖z.2‖ ≤ 1}
      have hPc : IsCompact (K1 ×ˢ K1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
        (h.2.1.norm_le_bundle 1).prod ((h.2.1.norm_le_bundle 1).prod isCompact_Icc)
      have hmem : ∀ n : ℕ, (as n, au n, ac n) ∈ K1 ×ˢ K1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun n ↦ by
        have hsnn := riemannianNorm_nonneg gRiem (xseq n) (splitProjS Es Eu X (xseq n) (vseq n))
        have hunn := riemannianNorm_nonneg gRiem (xseq n) (splitProjU Es Eu X (xseq n) (vseq n))
        have hcnn := abs_nonneg (splitTimeForm Es Eu X (xseq n) (vseq n))
        have hns : riemannianNorm gRiem (xseq n) (splitProjS Es Eu X (xseq n) (vseq n)) ≤ Mseq n :=
          by dsimp only [Mseq]; linarith
        have hnu : riemannianNorm gRiem (xseq n) (splitProjU Es Eu X (xseq n) (vseq n)) ≤ Mseq n :=
          by dsimp only [Mseq]; linarith
        have hnc : |splitTimeForm Es Eu X (xseq n) (vseq n)| ≤ Mseq n :=
          by dsimp only [Mseq]; linarith
        refine ⟨⟨hxΛ n, ?_⟩, ⟨hxΛ n, ?_⟩, ?_⟩
        · rw [hnorm, riemannianNorm_smul, abs_of_pos (inv_pos.mpr (hMpos n))]
          exact (inv_mul_le_one₀ (hMpos n)).mpr hns
        · rw [hnorm, riemannianNorm_smul, abs_of_pos (inv_pos.mpr (hMpos n))]
          exact (inv_mul_le_one₀ (hMpos n)).mpr hnu
        · rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (inv_pos.mpr (hMpos n))]
          exact (inv_mul_le_one₀ (hMpos n)).mpr hnc
      obtain ⟨𝒰, h𝒰_top⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
      obtain ⟨⟨zs, zu, c0⟩, _, h𝒰_lim0⟩ :=
        hPc.ultrafilter_le_nhds' (𝒰.map (fun n ↦ (as n, au n, ac n)))
          (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall hmem))
      have h𝒰_lim : Tendsto (fun n ↦ (as n, au n, ac n)) 𝒰 (𝓝 (zs, zu, c0)) := h𝒰_lim0
      have hlim_s : Tendsto as 𝒰 (𝓝 zs) := (continuous_fst.tendsto _).comp h𝒰_lim
      have hlim_u : Tendsto au 𝒰 (𝓝 zu) :=
        ((continuous_fst.comp continuous_snd).tendsto _).comp h𝒰_lim
      have hlim_c : Tendsto ac 𝒰 (𝓝 c0) :=
        ((continuous_snd.comp continuous_snd).tendsto _).comp h𝒰_lim
      have hbase_s : Tendsto xseq 𝒰 (𝓝 zs.proj) :=
        ((FiberBundle.continuous_proj E _).tendsto zs).comp hlim_s
      have hbase_u : Tendsto xseq 𝒰 (𝓝 zu.proj) :=
        ((FiberBundle.continuous_proj E _).tendsto zu).comp hlim_u
      have hproj_eq : zs.proj = zu.proj := tendsto_nhds_unique hbase_s hbase_u
      cases zs with
      | mk x0 vs0 =>
        cases zu with
        | mk x0' vu0 =>
          dsimp only at hproj_eq
          have hx0eq : x0' = x0 := hproj_eq.symm
          subst x0'
          have hx0Λ : x0 ∈ Λ := h.2.1.isClosed.mem_of_tendsto hbase_s
            (Filter.Eventually.of_forall hxΛ)
          have hvs0 : vs0 ∈ Es x0 := (h.isClosed_Es_bundle.mem_of_tendsto hlim_s
            (Filter.Eventually.of_forall fun n ↦
              ⟨hxΛ n, (Es (xseq n)).smul_mem _ (h.splitProjS_mem (hxΛ n) (vseq n))⟩)).2
          have hvu0 : vu0 ∈ Eu x0 := (h.isClosed_Eu_bundle.mem_of_tendsto hlim_u
            (Filter.Eventually.of_forall fun n ↦
              ⟨hxΛ n, (Eu (xseq n)).smul_mem _ (h.splitProjU_mem (hxΛ n) (vseq n))⟩)).2
          have hsum_one : riemannianNorm gRiem x0 vs0 + riemannianNorm gRiem x0 vu0 + |c0| = 1 := by
            have htot := (((continuous_riemannianNorm gRiem).tendsto _).comp hlim_s |>.add
              (((continuous_riemannianNorm gRiem).tendsto _).comp hlim_u)).add
              ((continuous_abs.tendsto c0).comp hlim_c)
            have hconst1 : ∀ n : ℕ,
                riemannianNorm gRiem (as n).proj (as n).2 +
                  riemannianNorm gRiem (au n).proj (au n).2 + |ac n| = 1 := fun n ↦ by
              dsimp only [as, au, ac]
              rw [riemannianNorm_smul, riemannianNorm_smul, abs_mul,
                abs_of_pos (inv_pos.mpr (hMpos n))]
              have : (Mseq n)⁻¹ *
                  (riemannianNorm gRiem (xseq n) (splitProjS Es Eu X (xseq n) (vseq n)) +
                    riemannianNorm gRiem (xseq n) (splitProjU Es Eu X (xseq n) (vseq n)) +
                    |splitTimeForm Es Eu X (xseq n) (vseq n)|) = 1 :=
                inv_mul_cancel₀ (hMpos n).ne'
              linarith
            exact tendsto_nhds_unique htot (tendsto_const_nhds.congr fun n ↦ (hconst1 n).symm)
          have hlim_acX := tendsto_fiber_smul_section h.1.continuous_vectorField hbase_s hlim_c
          have hlim_tot := tendsto_fiber_add
            (tendsto_fiber_add hlim_s hlim_u (fun _ ↦ rfl)) hlim_acX (fun _ ↦ rfl)
          have hnorm_lim := ((continuous_riemannianNorm gRiem).tendsto _).comp hlim_tot
          have hnorm_zero : Tendsto (fun n ↦ (Mseq n)⁻¹) 𝒰 (𝓝 0) := by
            have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) (ht.mono_left h𝒰_top)
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hMpos n))]
            exact (inv_le_inv₀ (hMpos n) (by positivity)).mpr (hMgt n).le
          have hnorm_eq_inv : ∀ n : ℕ,
              riemannianNorm gRiem (xseq n)
                (((as n).2 + (au n).2) + ac n • X (xseq n)) = (Mseq n)⁻¹ := fun n ↦ by
            have hvec : ((as n).2 + (au n).2) + ac n • X (xseq n) = (Mseq n)⁻¹ • vseq n := by
              dsimp only [as, au, ac]
              rw [mul_smul, ← smul_add, ← smul_add, h.split_decomp (hxΛ n) (vseq n)]
            rw [hvec, riemannianNorm_smul, hv1 n, mul_one, abs_of_pos (inv_pos.mpr (hMpos n))]
          have htot_zero : riemannianNorm gRiem x0 ((vs0 + vu0) + c0 • X x0) = 0 :=
            tendsto_nhds_unique hnorm_lim (hnorm_zero.congr fun n ↦ (hnorm_eq_inv n).symm)
          have hvec_zero : vs0 + vu0 + c0 • X x0 = 0 :=
            (riemannianNorm_eq_zero_iff gRiem x0 _).mp htot_zero
          have ht0 := (h.splitTriple_eq_iff hx0Λ 0 (vs0, vu0, c0)).mpr ⟨hvs0, hvu0, hvec_zero⟩
          have ht0' := (h.splitTriple_eq_iff hx0Λ 0 (0, 0, 0)).mpr
            ⟨(Es x0).zero_mem, (Eu x0).zero_mem, by simp⟩
          have heq0 : (vs0, vu0, c0) = (0, 0, 0) := ht0.symm.trans ht0'
          have hvs_z : vs0 = 0 := congrArg Prod.fst heq0
          have hvu_z : vu0 = 0 := congrArg (fun p ↦ p.2.1) heq0
          have hc_z : c0 = 0 := congrArg (fun p ↦ p.2.2) heq0
          rw [hvs_z, hvu_z, hc_z, riemannianNorm_zero, abs_zero] at hsum_one
          norm_num at hsum_one
    obtain ⟨B0, hB0pos, hB0⟩ := hunit
    refine ⟨B0, hB0pos, fun x hx v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      have ht0 := (h.splitTriple_eq_iff hx 0 (0, 0, 0)).mpr
        ⟨(Es x).zero_mem, (Eu x).zero_mem, by simp⟩
      have h1 : splitProjS Es Eu X x 0 = 0 := congrArg Prod.fst ht0
      have h2 : splitProjU Es Eu X x 0 = 0 := congrArg (fun p ↦ p.2.1) ht0
      have h3 : splitTimeForm Es Eu X x 0 = 0 := congrArg (fun p ↦ p.2.2) ht0
      simp [h1, h2, h3]
    · have hvpos : 0 < riemannianNorm gRiem x v := riemannianNorm_pos_of_ne_zero gRiem x hv
      let u : TangentSpace 𝓘(ℝ, E) x := (riemannianNorm gRiem x v)⁻¹ • v
      have hu1 : riemannianNorm gRiem x u = 1 := by
        dsimp only [u]; rw [riemannianNorm_smul, abs_of_pos (inv_pos.mpr hvpos),
          inv_mul_cancel₀ hvpos.ne']
      have hbu := hB0 x hx u hu1
      have hS : riemannianNorm gRiem x (splitProjS Es Eu X x u) ≤ B0 := by
        linarith [riemannianNorm_nonneg gRiem x (splitProjU Es Eu X x u),
          abs_nonneg (splitTimeForm Es Eu X x u)]
      have hU : riemannianNorm gRiem x (splitProjU Es Eu X x u) ≤ B0 := by
        linarith [riemannianNorm_nonneg gRiem x (splitProjS Es Eu X x u),
          abs_nonneg (splitTimeForm Es Eu X x u)]
      have hC : |splitTimeForm Es Eu X x u| ≤ B0 := by
        linarith [riemannianNorm_nonneg gRiem x (splitProjS Es Eu X x u),
          riemannianNorm_nonneg gRiem x (splitProjU Es Eu X x u)]
      have hvu : v = riemannianNorm gRiem x v • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [hvu]
        rw [h.splitProjS_smul hx, riemannianNorm_smul, abs_of_pos hvpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hS hvpos.le
      · conv_lhs => rw [hvu]
        rw [h.splitProjU_smul hx, riemannianNorm_smul, abs_of_pos hvpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hU hvpos.le
      · conv_lhs => rw [hvu]
        rw [h.splitTimeForm_smul hx, abs_mul, abs_of_pos hvpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hC hvpos.le

/-- Joint continuity of the splitting projections `(P_s, P_u, α)` on the restricted tangent bundle
`{z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ}`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.continuousOn_splitting
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) :
    ContinuousOn (fun z : TangentBundle 𝓘(ℝ, E) M ↦
      (TotalSpace.mk' E z.proj (splitProjS Es Eu X z.proj z.2),
        TotalSpace.mk' E z.proj (splitProjU Es Eu X z.proj z.2),
        splitTimeForm Es Eu X z.proj z.2))
      {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ} :=
  withContinuousRiemannianBundle gRiem fun hnorm ↦ by
    obtain ⟨B, hBpos, hB⟩ := h.exists_splitting_bounds
    let S : Set (TangentBundle 𝓘(ℝ, E) M) := {z | z.proj ∈ Λ}
    let Φ : TangentBundle 𝓘(ℝ, E) M →
        TangentBundle 𝓘(ℝ, E) M × TangentBundle 𝓘(ℝ, E) M × ℝ :=
      fun z ↦ (TotalSpace.mk' E z.proj (splitProjS Es Eu X z.proj z.2),
        TotalSpace.mk' E z.proj (splitProjU Es Eu X z.proj z.2),
        splitTimeForm Es Eu X z.proj z.2)
    intro z0 hz0
    rw [ContinuousWithinAt, Filter.tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    let R : ℝ := riemannianNorm gRiem z0.proj z0.2 + 1
    have h𝒰_lim : Tendsto id (𝒰 : Filter _) (𝓝 z0) := h𝒰.trans nhdsWithin_le_nhds
    have h𝒰_S : ∀ᶠ z : TangentBundle 𝓘(ℝ, E) M in (𝒰 : Filter (TangentBundle 𝓘(ℝ, E) M)),
        z.proj ∈ Λ := h𝒰 self_mem_nhdsWithin
    have h𝒰_norm : ∀ᶠ z : TangentBundle 𝓘(ℝ, E) M in (𝒰 : Filter (TangentBundle 𝓘(ℝ, E) M)),
        riemannianNorm gRiem z.proj z.2 ≤ R :=
      ((continuous_riemannianNorm gRiem).tendsto z0).comp h𝒰_lim
        (ge_mem_nhds (by dsimp only [R]; linarith))
    let K : Set (TangentBundle 𝓘(ℝ, E) M) := {z | z.proj ∈ Λ ∧ ‖z.2‖ ≤ B * R}
    have hPc : IsCompact (K ×ˢ K ×ˢ Set.Icc (-(B * R)) (B * R)) :=
      (h.2.1.norm_le_bundle (B * R)).prod ((h.2.1.norm_le_bundle (B * R)).prod isCompact_Icc)
    have hmemP : ∀ᶠ z : TangentBundle 𝓘(ℝ, E) M in (𝒰 : Filter (TangentBundle 𝓘(ℝ, E) M)),
        Φ z ∈ K ×ˢ K ×ˢ Set.Icc (-(B * R)) (B * R) :=
      (h𝒰_S.and h𝒰_norm).mono fun z ⟨hzΛ, hzn⟩ ↦ by
        have hbd := hB z.proj hzΛ z.2
        refine ⟨⟨hzΛ, ?_⟩, ⟨hzΛ, ?_⟩, ?_⟩
        · rw [hnorm]; exact hbd.1.trans (mul_le_mul_of_nonneg_left hzn hBpos.le)
        · rw [hnorm]; exact hbd.2.1.trans (mul_le_mul_of_nonneg_left hzn hBpos.le)
        · rw [Set.mem_Icc, ← abs_le]
          exact hbd.2.2.trans (mul_le_mul_of_nonneg_left hzn hBpos.le)
    obtain ⟨⟨zs, zu, c0⟩, _, hlim⟩ := hPc.ultrafilter_le_nhds' (𝒰.map Φ)
      (Ultrafilter.mem_map.mpr hmemP)
    have hlim' : Tendsto Φ (𝒰 : Filter _) (𝓝 (zs, zu, c0)) := hlim
    have hlim_s : Tendsto (fun z ↦ (Φ z).1) (𝒰 : Filter _) (𝓝 zs) :=
      (continuous_fst.tendsto _).comp hlim'
    have hlim_u : Tendsto (fun z ↦ (Φ z).2.1) (𝒰 : Filter _) (𝓝 zu) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hlim'
    have hlim_c : Tendsto (fun z ↦ (Φ z).2.2) (𝒰 : Filter _) (𝓝 c0) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hlim'
    have hbase : Tendsto (fun z : TangentBundle 𝓘(ℝ, E) M ↦ z.proj) (𝒰 : Filter _) (𝓝 z0.proj) :=
      ((FiberBundle.continuous_proj E _).tendsto z0).comp h𝒰_lim
    have hps : zs.proj = z0.proj := tendsto_nhds_unique
      (((FiberBundle.continuous_proj E _).tendsto zs).comp hlim_s) hbase
    have hpu : zu.proj = z0.proj := tendsto_nhds_unique
      (((FiberBundle.continuous_proj E _).tendsto zu).comp hlim_u) hbase
    cases z0 with
    | mk x0 v0 =>
      cases zs with
      | mk xs vs0 =>
        cases zu with
        | mk xu vu0 =>
          dsimp only at hps hpu hz0
          subst xs
          subst xu
          have hvs0 : vs0 ∈ Es x0 := (h.isClosed_Es_bundle.mem_of_tendsto hlim_s
            (h𝒰_S.mono fun z hz ↦ ⟨hz, h.splitProjS_mem hz z.2⟩)).2
          have hvu0 : vu0 ∈ Eu x0 := (h.isClosed_Eu_bundle.mem_of_tendsto hlim_u
            (h𝒰_S.mono fun z hz ↦ ⟨hz, h.splitProjU_mem hz z.2⟩)).2
          have hlim_cX := tendsto_fiber_smul_section h.1.continuous_vectorField hbase hlim_c
          have hlim_tot := tendsto_fiber_add
            (tendsto_fiber_add hlim_s hlim_u (fun _ ↦ rfl)) hlim_cX (fun _ ↦ rfl)
          have hlim_tot' : Tendsto (fun z : TangentBundle 𝓘(ℝ, E) M ↦ z) (𝒰 : Filter _)
              (𝓝 (TotalSpace.mk' E x0 (vs0 + vu0 + c0 • X x0))) :=
            hlim_tot.congr' (h𝒰_S.mono fun z hz ↦ by
              refine TotalSpace.ext ?_ ?_
              · rfl
              · exact heq_of_eq (h.split_decomp hz z.2))
          let e := trivializationAt E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) x0
          have hxe : x0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x0
          have he1 := ((e.tendsto_nhds_iff (e.mem_source.mpr hxe)).mp hlim_tot').2
          have he2 := ((e.tendsto_nhds_iff (e.mem_source.mpr hxe)).mp h𝒰_lim).2
          have heq_pair : e (TotalSpace.mk' E x0 (vs0 + vu0 + c0 • X x0)) =
              e (TotalSpace.mk' E x0 v0) :=
            Prod.ext (by rw [e.coe_fst (e.mem_source.mpr hxe), e.coe_fst (e.mem_source.mpr hxe)])
              (tendsto_nhds_unique he1 he2)
          have heq_z : TotalSpace.mk' E x0 (vs0 + vu0 + c0 • X x0) = TotalSpace.mk' E x0 v0 :=
            e.injOn (e.mem_source.mpr hxe) (e.mem_source.mpr hxe) heq_pair
          have hsum_eq : vs0 + vu0 + c0 • X x0 = v0 := eq_of_heq (TotalSpace.mk.inj heq_z).2
          have ht := (h.splitTriple_eq_iff hz0 v0 (vs0, vu0, c0)).mpr ⟨hvs0, hvu0, hsum_eq⟩
          have hΦeq : (TotalSpace.mk' E x0 vs0, TotalSpace.mk' E x0 vu0, c0) =
              Φ (TotalSpace.mk' E x0 v0) := by
            have h1 : splitProjS Es Eu X x0 v0 = vs0 := congrArg Prod.fst ht
            have h2 : splitProjU Es Eu X x0 v0 = vu0 := congrArg (fun p ↦ p.2.1) ht
            have h3 : splitTimeForm Es Eu X x0 v0 = c0 := congrArg (fun p ↦ p.2.2) ht
            simp only [Φ, h1, h2, h3]
          rwa [hΦeq] at hlim'

end SplittingContinuity

end Dynamics
