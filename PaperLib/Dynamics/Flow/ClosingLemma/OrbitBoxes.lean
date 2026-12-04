/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.FlowboxBump
public import PaperLib.Dynamics.Flow.ClosingLemma.FlowboxPush
public import PaperLib.Dynamics.Flow.ClosingLemma.LinearLift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Orbit Flowbox Infrastructure for Pugh's $C^1$ Closing Lemma

This module builds the manifold-level flowbox infrastructure connecting `LinearLift`,
`FlowboxBump`, and `FlowboxPush` for the proof of Pugh's $C^1$ Closing Lemma:

1. **$C^\infty$ multi-box transfer**: $C^\infty$ regularity, completeness, and `globalFlow`
   evaluation of `Dynamics.multiTransferFlowboxPerturbation`.
2. **Scale-separated $C^1$ chart estimate**: sharp chart-$C^1$ norm bound for
   `Dynamics.transferFlowboxPerturbation` separating $M_0 = \sup \|h - \mathrm{id}\|$ from the
   $M_0$-free transverse derivative term, and disjoint superposition across a finite chart cover.
3. **Orthogonal hyperplane flowboxes & finite orbit covers**: isometric orthogonal complements and
   finite $C^\infty$ chart covers of compact orbit closures with uniform step $\tau_0 > 0$.

## Main declarations

* `Dynamics.ClosingLemma.contMDiff_transferFlowboxPerturbation_infty`,
  `Dynamics.ClosingLemma.contMDiff_multiTransferFlowboxPerturbation_infty`,
  `Dynamics.ClosingLemma.isCompleteVectorField_multiTransferFlowboxPerturbation`,
  `Dynamics.ClosingLemma.globalFlow_multiTransferFlowboxPerturbation_eq`.
* `Dynamics.ClosingLemma.isC1CloseOnChart_transferFlowboxPerturbation_separated`,
  `Dynamics.ClosingLemma.isC1Close_multiTransferFlowboxPerturbation_of_disjoint`.
* `Dynamics.ClosingLemma.exists_linearIsometry_orthogonal_span`,
  `Dynamics.ClosingLemma.exists_finite_flow_chart_cover`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Metric Set Topology VectorField
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

namespace Dynamics.ClosingLemma

/-! ### 1. $C^\infty$ regularity, completeness, and flow evaluation -/

section SmoothMultiTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [CompleteSpace E] [CompleteSpace E'] in
private lemma mdifferentiable_of_contMDiffOn_infty {H₁ : Type*} [TopologicalSpace H₁]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {H₂ : Type*} [TopologicalSpace H₂] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂]
    {Φ : OpenPartialHomeomorph M₁ M₂}
    (hΦ : ContMDiffOn I₁ I₂ ∞ Φ Φ.source)
    (hΦ_inv : ContMDiffOn I₂ I₁ ∞ Φ.symm Φ.target) :
    Φ.MDifferentiable I₁ I₂ :=
  ⟨fun p hp ↦ (hΦ p hp).mdifferentiableWithinAt (by simp),
   fun w hw ↦ (hΦ_inv w hw).mdifferentiableWithinAt (by simp)⟩

/-- $C^\infty$ regularity of `Dynamics.transferFlowboxPerturbation`. -/
theorem contMDiff_transferFlowboxPerturbation_infty [T2Space M] [IsManifold I ∞ M]
    {τ : ℝ} (hτ : 0 < τ) {Φ : OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ Φ Φ.source)
    (hΦ_inv : ContMDiffOn I 𝓘(ℝ, ℝ × E) ∞ Φ.symm Φ.target)
    {h : E → E} {η : ℝ} (hh : ContDiff ℝ ∞ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1)
    {K : Set E} (hK_comp : IsCompact K) (hK_supp : ∀ y ∉ K, h y = y)
    (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Φ.source) {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX : ∀ p ∈ Φ.source, mfderiv 𝓘(ℝ, ℝ × E) I Φ p ((1 : ℝ), (0 : E)) = X (Φ p)) :
    ContMDiff I I.tangent ∞
      (fun x : M ↦ (⟨x, transferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M)) := by
  classical
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have hd : Differentiable ℝ h := (hh.of_le (by simp)).differentiable one_ne_zero
  have hΦd := mdifferentiable_of_contMDiffOn_infty hΦ hΦ_inv
  have hS_closed : IsClosed (Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)) :=
    (isCompact_transferFlowboxSupport τ hK_comp hsub).isClosed
  have hW_cd : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent (⊤ : ℕ∞)
      (fun p : ℝ × E ↦
        (⟨p, flowboxVectorField τ h p⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr
      (contDiff_flowboxVectorField le_top τ (hh.of_le (by simp)) hη hη1)
  intro x₀
  by_cases hx₀ : x₀ ∈ Φ.target
  · have hinv_mfd : (mfderivWithin I 𝓘(ℝ, ℝ × E) Φ.symm Φ.target x₀).IsInvertible := by
      rw [mfderivWithin_eq_mfderiv (Φ.open_target.uniqueMDiffWithinAt hx₀)
        (hΦd.symm.mdifferentiableAt hx₀)]
      exact ContinuousLinearMap.isInvertible_equiv (f := hΦd.symm.mfderiv hx₀)
    have hpb := (ContMDiffWithinAt.mpullbackWithin_vectorField (m := (⊤ : ℕ∞)) (n := ∞)
      (t := Φ.source) (s := Φ.target) (V := flowboxVectorField τ h) (f := Φ.symm)
      (hW_cd (Φ.symm x₀)).contMDiffWithinAt (hΦ_inv x₀ hx₀) hinv_mfd hx₀
      Φ.open_target.uniqueMDiffOn (by simp) (fun _ hy ↦ Φ.map_target hy)).contMDiffAt
      (Φ.open_target.mem_nhds hx₀)
    exact (hpb.of_le (by simp)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Φ.open_target.mem_nhds hx₀) fun x hx ↦ by
        simp [transferFlowboxPerturbation_def, hx]
  · exact (hX_cd x₀).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds fun ⟨p, hpS, hpe⟩ ↦
        hx₀ (hpe ▸ Φ.map_source (hsub hpS))) fun x hx ↦ by
        simp only
          [transferFlowboxPerturbation_eq_of_notMem_support hτ hΦd hd hη hη1 hK_supp hX hx]

omit [CompleteSpace E'] in
private lemma eventuallyEq_multiTransfer_aux [T2Space M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k))
    (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc (τ i / 4) (3 * τ i / 4) ×ˢ K i))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)))
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    (x : M) :
    (∀ k, x ∉ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)) ∧
        multiTransferFlowboxPerturbation τ Φ h X =ᶠ[𝓝 x] X ∨
      ∃ k₀ : ι, x ∈ Φ k₀ '' (Icc (τ k₀ / 4) (3 * τ k₀ / 4) ×ˢ K k₀) ∧
        multiTransferFlowboxPerturbation τ Φ h X =ᶠ[𝓝 x]
          transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X := by
  let S : ι → Set M := fun k ↦ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)
  have hS_closed : ∀ k, IsClosed (S k) := fun k ↦
    (isCompact_transferFlowboxSupport (τ k) (hK_comp k) (hsub k)).isClosed
  by_cases hx : ∃ k₀, x ∈ S k₀
  · obtain ⟨k₀, hk₀⟩ := hx; refine Or.inr ⟨k₀, hk₀, ?_⟩
    filter_upwards [(isOpen_iInter_of_finite fun k : {k : ι // k ≠ k₀} ↦
      (hS_closed k.1).isOpen_compl).mem_nhds (by simpa only [mem_iInter, mem_compl_iff] using
        fun ⟨k, hne⟩ hxk ↦ (hdisj hne.symm).notMem_of_mem_left hk₀ hxk)] with z hz
    simp only [mem_iInter, mem_compl_iff, Subtype.forall] at hz
    rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_single k₀ (fun k _ hne ↦ by
      rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
        (hK_supp k) (hX k) (hz k hne), sub_self]) (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0)]
    abel
  · push Not at hx; refine Or.inl ⟨hx, ?_⟩
    filter_upwards [(isOpen_iInter_of_finite fun k ↦ (hS_closed k).isOpen_compl).mem_nhds
      (by simpa only [mem_iInter, mem_compl_iff] using hx)] with z hz
    simp only [mem_iInter, mem_compl_iff] at hz
    rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_zero fun k _ ↦ by
      rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
        (hK_supp k) (hX k) (hz k), sub_self], add_zero]

/-- $C^\infty$ regularity of `Dynamics.multiTransferFlowboxPerturbation`. -/
theorem contMDiff_multiTransferFlowboxPerturbation_infty [T2Space M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (Φ k) (Φ k).source)
    (hΦ_inv : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ × E) ∞ (Φ k).symm (Φ k).target)
    {h : ι → (E → E)} {η : ι → ℝ} (hh : ∀ k, ContDiff ℝ ∞ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k))
    (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc (τ i / 4) (3 * τ i / 4) ×ˢ K i))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)))
    {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p)) :
    ContMDiff I I.tangent ∞
      (fun x : M ↦
        (⟨x, multiTransferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M)) := by
  intro x
  rcases eventuallyEq_multiTransfer_aux hτ
      (fun k ↦ mdifferentiable_of_contMDiffOn_infty (hΦ k) (hΦ_inv k))
      (fun k ↦ ((hh k).of_le (by simp)).differentiable one_ne_zero)
      hη hη1 hK_comp hK_supp hsub hdisj hX x with ⟨_, hev⟩ | ⟨k₀, _, hev⟩
  · exact (hX_cd x).congr_of_eventuallyEq (hev.mono fun z hz ↦ by simp [hz])
  · exact (contMDiff_transferFlowboxPerturbation_infty (hτ k₀) (hΦ k₀)
      (hΦ_inv k₀) (hh k₀) (hη k₀) (hη1 k₀) (hK_comp k₀) (hK_supp k₀)
      (hsub k₀) hX_cd (hX k₀) x).congr_of_eventuallyEq
      (hev.mono fun z hz ↦ by simp [hz])

/-- Completeness preservation for `Dynamics.multiTransferFlowboxPerturbation`. -/
theorem isCompleteVectorField_multiTransferFlowboxPerturbation
    [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k))
    (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent 1 (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : TauCeti.IsCompleteVectorField X)
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    (hg_cd : ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, multiTransferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M))) :
    TauCeti.IsCompleteVectorField (multiTransferFlowboxPerturbation τ Φ h X) := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  let K_tot : Set M := ⋃ k : ι, Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)
  have hK_tot : IsCompact K_tot :=
    isCompact_iUnion fun k ↦ isCompact_transferFlowboxSupport (τ k) (hK_comp k) (hsub k)
  refine isCompleteVectorField_of_eqOn_of_isCompact hX_cd hg_cd hXc hK_tot fun y hy ↦ ?_
  rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_zero fun k _ ↦ ?_, add_zero]
  have hyk : y ∉ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k) :=
    fun hmem ↦ hy (mem_iUnion.2 ⟨k, hmem⟩)
  rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
    (hK_supp k) (hX k) hyk, sub_self]

/-- Exact `globalFlow` evaluation across box `k₀` for `multiTransferFlowboxPerturbation`. -/
theorem globalFlow_multiTransferFlowboxPerturbation_eq
    [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    {g_cd : ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, multiTransferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M))}
    (hgc : TauCeti.IsCompleteVectorField (multiTransferFlowboxPerturbation τ Φ h X))
    (k₀ : ι) {y : E} (hy : y ∈ K k₀) (hK₀_conv : Convex ℝ (K k₀))
    {δ_t : ℝ} (hδ_t : 0 < δ_t)
    (hsub_open : Ioo (-δ_t) (τ k₀ + δ_t) ×ˢ K k₀ ⊆ (Φ k₀).source)
    (hdisj_ext : ∀ j ≠ k₀, Disjoint (Φ k₀ '' (Ioo (-δ_t) (τ k₀ + δ_t) ×ˢ K k₀))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)))
    {t : ℝ} (ht : t ∈ Icc 0 (τ k₀)) :
    TauCeti.globalFlow (multiTransferFlowboxPerturbation τ Φ h X) g_cd hgc t (Φ k₀ (0, y)) =
      Φ k₀ (t, flowboxHomotopy (τ k₀) (h k₀) t y) := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  let g := multiTransferFlowboxPerturbation τ Φ h X
  let γ : ℝ → M := fun s ↦ Φ k₀ (s, flowboxHomotopy (τ k₀) (h k₀) s y)
  have hhy : h k₀ y ∈ K k₀ := by
    have hh_inj : Function.Injective (h k₀) := by
      simpa only [show flowboxHomotopy (τ k₀) (h k₀) (τ k₀) = h k₀ from
        funext (flowboxHomotopy_self (hτ k₀) (h k₀))] using
        (flowboxHomotopy_bijective (τ k₀) (hd k₀) (hη k₀) (hη1 k₀) (τ k₀)).injective
    by_contra hnot
    have heq : h k₀ y = y := hh_inj (hK_supp k₀ (h k₀ y) hnot)
    rw [heq] at hnot
    exact hnot hy
  have hγ_mem : ∀ s, flowboxHomotopy (τ k₀) (h k₀) s y ∈ K k₀ := fun s ↦ by
    rw [flowboxHomotopy_def]
    exact hK₀_conv hy hhy (sub_nonneg.2 (rescaledTransitionBump_le_one (τ k₀) s))
      (rescaledTransitionBump_nonneg (τ k₀) s) (sub_add_cancel _ _)
  have hγ_int : IsMIntegralCurveOn γ g (Ioo (-δ_t) (τ k₀ + δ_t)) := by
    have hsingle := isMIntegralCurveOn_transferFlowboxPerturbation (τ k₀) (hΦ k₀) (hd k₀)
      (hη k₀) (hη1 k₀) X (y := y) (s := Ioo (-δ_t) (τ k₀ + δ_t))
      (fun s hs ↦ hsub_open ⟨hs, hγ_mem s⟩)
    intro s hs
    have heq : g (γ s) = transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X (γ s) := by
      dsimp only [g, γ]
      rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_single k₀ (fun j _ hjk ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
      · abel
      · have hnot : Φ k₀ (s, flowboxHomotopy (τ k₀) (h k₀) s y) ∉
            Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j) :=
          (hdisj_ext j hjk).notMem_of_mem_left ⟨_, ⟨hs, hγ_mem s⟩, rfl⟩
        rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ j) (hΦ j) (hd j) (hη j) (hη1 j)
          (hK_supp j) (hX j) hnot, sub_self]
    have hs' := hsingle s hs
    rwa [← heq] at hs'
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ_t) (τ k₀ + δ_t) :=
    ⟨neg_lt_zero.2 hδ_t, by linarith [hτ k₀]⟩
  have ht_mem : t ∈ Ioo (-δ_t) (τ k₀ + δ_t) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ0 : γ 0 = Φ k₀ (0, y) := by simp [γ, flowboxHomotopy_zero (hτ k₀)]
  have hmax := hγ_int.eqOn_maximalIntegralCurve g_cd h0_mem hγ0 ht_mem
  rw [TauCeti.globalFlow_apply]
  exact hmax

end SmoothMultiTransfer

/-! ### 2. Scale-separated $C^1$ chart estimate and disjoint superposition -/

section SeparatedC1Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E'] [ChartedSpace H M] in
private lemma isOpen_extend_target_ob (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) : IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact e.open_target.preimage I.continuous_symm

omit [FiniteDimensional ℝ E'] [ChartedSpace H M] in
private lemma extend_target_eq_image_ob (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) : (e.extend I).target = I '' e.target := by
  rw [e.extend_target, I.image_eq, I.range_eq_univ, inter_univ]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma mpullbackWithin_symm_eq_mfderiv_ob
    {Φ : OpenPartialHomeomorph (ℝ × E) M} (hΦ : Φ.MDifferentiable 𝓘(ℝ, ℝ × E) I)
    (V : (x : ℝ × E) → TangentSpace 𝓘(ℝ, ℝ × E) x) {p : ℝ × E}
    (hp : p ∈ Φ.source) :
    VectorField.mpullbackWithin I 𝓘(ℝ, ℝ × E) Φ.symm V Φ.target (Φ p) =
      mfderiv 𝓘(ℝ, ℝ × E) I Φ p (V p) := by
  have hx : Φ p ∈ Φ.target := Φ.map_source hp
  have hmfd : mfderivWithin I 𝓘(ℝ, ℝ × E) Φ.symm Φ.target (Φ p) =
      mfderiv I 𝓘(ℝ, ℝ × E) Φ.symm (Φ p) :=
    mfderivWithin_eq_mfderiv (Φ.open_target.uniqueMDiffWithinAt hx) (hΦ.symm.mdifferentiableAt hx)
  have hinv : (mfderiv I 𝓘(ℝ, ℝ × E) Φ.symm (Φ p)).inverse =
      ((hΦ.symm.mfderiv hx).symm : _ →L[ℝ] _) :=
    ContinuousLinearMap.inverse_equiv (hΦ.symm.mfderiv hx)
  rw [VectorField.mpullbackWithin_apply, hmfd, hinv]
  change mfderiv 𝓘(ℝ, ℝ × E) I Φ (Φ.symm (Φ p)) (V (Φ.symm (Φ p))) =
    mfderiv 𝓘(ℝ, ℝ × E) I Φ p (V p)
  rw [Φ.left_inv hp]

omit [FiniteDimensional ℝ E'] in
/-- **Scale-separated chart-$C^1$ estimate** for `transferFlowboxPerturbation`:
in a chart `e` containing `Φ '' ([τ/4, 3τ/4] × K)`, the derivative of the perturbation in `e`
coordinates decomposes into $M_0$-scaled curvature/time terms plus the $M_0$-free transverse term
`2 * (transitionBumpDerivBound / τ) * B_y * B_inv_y * η`. -/
theorem isC1CloseOnChart_transferFlowboxPerturbation_separated
    [I.Boundaryless] [T2Space M]
    {τ : ℝ} (hτ : 0 < τ) {K : Set E} (hK_comp : IsCompact K)
    {Φ : OpenPartialHomeomorph (ℝ × E) M}
    (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Φ.source)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × E) I 2 Φ Φ.source)
    (hΦ_inv : ContMDiffOn I 𝓘(ℝ, ℝ × E) 2 Φ.symm Φ.target)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
    (he_src : Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K) ⊆ e.source)
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ p ∈ Φ.source, mfderiv 𝓘(ℝ, ℝ × E) I Φ p ((1 : ℝ), (0 : E)) = X (Φ p))
    {B_y B_inv_y B_D B_DD B_inv : ℝ}
    (hB_y_nn : 0 ≤ B_y) (hB_inv_y_nn : 0 ≤ B_inv_y)
    (hB_D_nn : 0 ≤ B_D) (hB_DD_nn : 0 ≤ B_DD) (hB_inv_nn : 0 ≤ B_inv)
    (hB_y : ∀ p ∈ Icc (τ / 4) (3 * τ / 4) ×ˢ K,
      ‖fderiv ℝ (fun y : E ↦ e.extend I (Φ (p.1, y))) p.2‖ ≤ B_y)
    (hB_inv_y : ∀ p ∈ Icc (τ / 4) (3 * τ / 4) ×ˢ K,
      ‖(ContinuousLinearMap.snd ℝ ℝ E).comp
        (fderiv ℝ (fun z : E' ↦ Φ.symm ((e.extend I).symm z))
          (e.extend I (Φ p)))‖ ≤ B_inv_y)
    (hB_D : ∀ p ∈ Icc (τ / 4) (3 * τ / 4) ×ˢ K,
      ‖fderiv ℝ (fun q : ℝ × E ↦ e.extend I (Φ q)) p‖ ≤ B_D)
    (hB_DD : ∀ p ∈ Icc (τ / 4) (3 * τ / 4) ×ˢ K,
      ‖fderiv ℝ (fun z : E' ↦
        fderiv ℝ (fun q : ℝ × E ↦ e.extend I (Φ q)) (Φ.symm ((e.extend I).symm z)))
        (e.extend I (Φ p))‖ ≤ B_DD)
    (hB_inv : ∀ p ∈ Icc (τ / 4) (3 * τ / 4) ×ˢ K,
      ‖fderiv ℝ (fun z : E' ↦ Φ.symm ((e.extend I).symm z)) (e.extend I (Φ p))‖ ≤ B_inv)
    {h : E → E} {η M₀ : ℝ} (hh : ContDiff ℝ 1 h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη_half : η ≤ 1 / 2)
    (hK_supp : ∀ y ∉ K, h y = y) (hM₀ : ∀ y, ‖h y - y‖ ≤ M₀)
    {C_e : Set M} (hC_sub : C_e ⊆ e.source) :
    let C₁ := transitionBumpDerivBound
    let C₂ := transitionBumpSecondDerivBound
    let ε₀ := B_D * (C₁ / τ) * M₀
    let ε₁ := (B_DD * (C₁ / τ) +
      B_y * B_inv * (C₂ / τ ^ 2 + 2 * (C₁ / τ) ^ 2 * η)) * M₀ +
      2 * (C₁ / τ) * B_y * B_inv_y * η
    IsC1CloseOnChart I e C_e (max ε₀ ε₁) X (transferFlowboxPerturbation τ Φ h X) := by
  classical
  intro C₁ C₂ ε₀ ε₁
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hC₁_nn : 0 ≤ C₁ := transitionBumpDerivBound_nonneg
  have hC₂_nn : 0 ≤ C₂ := transitionBumpSecondDerivBound_nonneg
  have hε₀_nn : 0 ≤ ε₀ := by positivity
  have hε₁_nn : 0 ≤ ε₁ := by positivity
  rw [isC1CloseOnChart_def]
  refine ⟨le_max_of_le_left hε₀_nn, fun z hz ↦ ?_⟩
  obtain ⟨x, hxC, rfl⟩ := hz
  have hxes : x ∈ e.source := hC_sub hxC
  set z₀ := e.extend I x
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h12 he
  have hΦd : Φ.MDifferentiable 𝓘(ℝ, ℝ × E) I :=
    ⟨fun p hp ↦ (hΦ p hp).mdifferentiableWithinAt (by positivity),
     fun w hw ↦ (hΦ_inv w hw).mdifferentiableWithinAt (by positivity)⟩
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hη1 : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  set S_M : Set M := Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)
  have hS_M_comp : IsCompact S_M := isCompact_transferFlowboxSupport τ hK_comp hsub
  set Θ : OpenPartialHomeomorph (ℝ × E) E' := Φ.trans (e.transHomeomorph I.toHomeomorph)
  have hΘ_toFun : (Θ : ℝ × E → E') = fun q ↦ e.extend I (Φ q) := by
    ext q; simp [Θ, ModelWithCorners.toHomeomorph_apply]
  have hΘ_symmFun : (Θ.symm : E' → ℝ × E) = fun w ↦ Φ.symm ((e.extend I).symm w) := by
    ext w <;> simp [Θ, ModelWithCorners.toHomeomorph_symm_apply]
  have hsubΘ : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Θ.source :=
    fun p hp ↦ ⟨hsub hp, by simpa [e.extend_source] using he_src ⟨p, hp, rfl⟩⟩
  have hΘ_c2 : ContDiffOn ℝ 2 Θ Θ.source := by
    have h_ext : ContMDiffOn I 𝓘(ℝ, E') 2 (e.extend I) e.source :=
      (e.contMDiffOn_extend (I := I) he).of_le le_rfl
    exact (contMDiffOn_iff_contDiffOn.1 (h_ext.comp (hΦ.mono inter_subset_left)
      fun _ hp ↦ hp.2)).congr fun q _ ↦ by simp [Θ, ModelWithCorners.toHomeomorph_apply]
  have hΘ_inv_c2 : ContDiffOn ℝ 2 Θ.symm Θ.target := by
    have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I 2 (e.extend I).symm (e.extend I).target := by
      rw [extend_target_eq_image_ob I e]
      exact (contMDiffOn_extend_symm he).of_le le_rfl
    have hΘ_tgt_sub : Θ.target = (e.extend I).target ∩ (e.extend I).symm ⁻¹' Φ.target := by
      ext w
      simp [Θ, I.range_eq_univ, ModelWithCorners.toHomeomorph_symm_apply]
    rw [hΘ_tgt_sub]
    exact (contMDiffOn_iff_contDiffOn.1 (hΦ_inv.comp (h_ext_inv.mono inter_subset_left)
      fun w hw ↦ hw.2)).congr fun w _ ↦ by simp [Θ]
  set Δ : E' → E' := fun w ↦
    chartVecField e (transferFlowboxPerturbation τ Φ h X) w - chartVecField e X w
  by_cases hzS : x ∈ S_M
  · obtain ⟨p, hpS, hpx⟩ := hzS
    have hpΘ : p ∈ Θ.source := hsubΘ hpS
    have hz₀_eq : z₀ = Θ p := by
      dsimp only [z₀]; rw [← hpx, hΘ_toFun]
    have hz₀_tgt : z₀ ∈ Θ.target := hz₀_eq ▸ Θ.map_source hpΘ
    have hW_c1 :
        ContDiff ℝ 1 (fun q : ℝ × E ↦ flowboxVectorField τ h q - ((1 : ℝ), (0 : E))) :=
      (contDiff_flowboxVectorField le_rfl τ hh hη hη1).sub
        (contDiff_const (c := ((1 : ℝ), (0 : E))))
    have hcomp_cd : ContDiffOn ℝ 1 (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) Θ.target :=
      (hΘ_c2.fderiv_of_isOpen Θ.open_source le_rfl).comp (hΘ_inv_c2.of_le (by norm_cast))
        fun _ hw ↦ Θ.map_target hw
    have hev_Δ : Δ =ᶠ[𝓝 z₀] fun w : E' ↦
        fderiv ℝ Θ (Θ.symm w) (flowboxVectorField τ h (Θ.symm w) - ((1 : ℝ), (0 : E))) := by
      filter_upwards [Θ.open_target.mem_nhds hz₀_tgt] with w hw
      have hw_etgt : w ∈ (e.extend I).target := by
        simpa [Θ, e.extend_target, I.range_eq_univ] using hw.1
      have hw_esrc : (e.extend I).symm w ∈ e.source := by
        rw [← e.extend_source (I := I)]
        exact (e.extend I).map_target hw_etgt
      set q := Θ.symm w
      have hqΦ : q ∈ Φ.source := (Θ.map_target hw).1
      have hΦq : Φ q = (e.extend I).symm w := by
        change Φ (Φ.symm ((e.extend I).symm w)) = (e.extend I).symm w
        exact Φ.right_inv (by simpa [Θ] using hw.2)
      have hdiff_M : transferFlowboxPerturbation τ Φ h X (Φ q) - X (Φ q) =
          mfderiv 𝓘(ℝ, ℝ × E) I Φ q
            (flowboxVectorField τ h q - ((1 : ℝ), (0 : E))) := by
        rw [transferFlowboxPerturbation_apply_chart τ hΦd h X hqΦ, ← hX q hqΦ]
        exact ((mfderiv 𝓘(ℝ, ℝ × E) I Φ q).map_sub
          (flowboxVectorField τ h q) ((1 : ℝ), (0 : E))).symm
      have hsub_mf : Δ w = mfderiv I 𝓘(ℝ, E') (e.extend I) (Φ q)
            (transferFlowboxPerturbation τ Φ h X (Φ q) - X (Φ q)) := by
        have h1 : chartVecField e (transferFlowboxPerturbation τ Φ h X) w =
            mfderiv I 𝓘(ℝ, E') (e.extend I) (Φ q)
              (transferFlowboxPerturbation τ Φ h X (Φ q)) := by
          rw [chartVecField_eq_mfderiv he1 _ hw_etgt, ← hΦq]
        have h2 : chartVecField e X w =
            mfderiv I 𝓘(ℝ, E') (e.extend I) (Φ q) (X (Φ q)) := by
          rw [chartVecField_eq_mfderiv he1 _ hw_etgt, ← hΦq]
        change chartVecField e (transferFlowboxPerturbation τ Φ h X) w - chartVecField e X w = _
        rw [h1, h2]
        exact ((mfderiv I 𝓘(ℝ, E') (e.extend I) (Φ q)).map_sub _ _).symm
      rw [hsub_mf, hdiff_M]
      have h_e_diff : MDifferentiableAt I 𝓘(ℝ, E') (e.extend I) (Φ q) :=
        ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero _
          (hΦq ▸ hw_esrc)).mdifferentiableAt (e.open_source.mem_nhds (hΦq ▸ hw_esrc))
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp q h_e_diff (hΦd.mdifferentiableAt hqΦ))
        (flowboxVectorField τ h q - ((1 : ℝ), (0 : E)))
      have hΘ_mf : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') (e.extend I ∘ Φ) q =
          mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') Θ q :=
        Filter.EventuallyEq.mfderiv_eq (Filter.Eventually.of_forall fun _ ↦ by
          simp [Θ, ModelWithCorners.toHomeomorph_apply])
      exact hcomp.symm.trans (by rw [hΘ_mf, mfderiv_eq_fderiv]; rfl)
    have hp_symm : Θ.symm z₀ = p := by rw [hz₀_eq, Θ.left_inv hpΘ]
    have hW0_norm : ‖flowboxVectorField τ h p - ((1 : ℝ), (0 : E))‖ ≤ (C₁ / τ) * M₀ :=
      norm_flowboxVectorField_sub_le hτ hM₀ p.1 p.2
    have hb_D : ‖fderiv ℝ Θ p‖ ≤ B_D := by
      simpa only [hΘ_toFun] using hB_D p hpS
    have hnorm0 : ‖Δ z₀‖ ≤ ε₀ := by
      rw [hev_Δ.eq_of_nhds, hp_symm]
      calc ‖fderiv ℝ Θ p (flowboxVectorField τ h p - ((1 : ℝ), (0 : E)))‖
          ≤ ‖fderiv ℝ Θ p‖ * ‖flowboxVectorField τ h p - ((1 : ℝ), (0 : E))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B_D * ((C₁ / τ) * M₀) := by gcongr
        _ = ε₀ := by dsimp only [ε₀]; ring
    have hfd_eq : fderiv ℝ Δ z₀ =
        (fderiv ℝ Θ p).comp ((fderiv ℝ (fun q : ℝ × E ↦ flowboxVectorField τ h q -
          ((1 : ℝ), (0 : E))) p).comp (fderiv ℝ Θ.symm z₀)) +
        (fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀).flip
          (flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) := by
      rw [hev_Δ.fderiv_eq]
      have h1 := ((hcomp_cd.differentiableOn one_ne_zero z₀ hz₀_tgt).differentiableAt
        (Θ.open_target.mem_nhds hz₀_tgt)).hasFDerivAt
      have h2 := ((hW_c1.differentiable one_ne_zero (Θ.symm z₀)).hasFDerivAt.comp z₀
        ((hΘ_inv_c2.differentiableOn (by positivity) z₀ hz₀_tgt).differentiableAt
          (Θ.open_target.mem_nhds hz₀_tgt)).hasFDerivAt)
      have hclm := (h1.clm_apply h2).fderiv
      simpa only [Function.comp_apply, hp_symm] using hclm
    set t := p.1; set z_E := p.2
    set y := flowboxHomotopyInv τ h t z_E
    set g_hom : E → E := fun w ↦ h w - w
    set χ' := deriv (rescaledTransitionBump τ) t
    set χ'' := deriv (deriv (rescaledTransitionBump τ)) t
    set u := χ' • g_hom y
    obtain ⟨_, e_hom, he_hom, hinv_fd⟩ :=
      contDiffAt_and_hasFDerivAt_flowboxHomotopyInv le_rfl τ hh hη hη1 t z_E
    have hinv_norm : ‖(e_hom.symm : E →L[ℝ] E)‖ ≤ 2 := by
      have hsub : ‖(e_hom : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ η := by
        rw [he_hom, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (rescaledTransitionBump_nonneg τ t)]
        exact (mul_le_mul (rescaledTransitionBump_le_one τ t) (hη y) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul η)
      have hlt : 1 * ‖(e_hom : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ < 1 := by
        rw [one_mul]; exact hsub.trans_lt hη1
      have hIdInv := ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
      have hIdNorm : ‖(ContinuousLinearMap.id ℝ E).inverse‖ ≤ 1 := by
        simpa [ContinuousLinearMap.inverse_equiv] using ContinuousLinearMap.norm_id_le
      have h1η : 0 < 1 - η := sub_pos.2 hη1
      have hinv_1η : ‖(e_hom.symm : E →L[ℝ] E)‖ ≤ (1 - η)⁻¹ := by
        have hle := ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt hIdInv
          hIdNorm hlt
        have heq : (e_hom : E →L[ℝ] E).inverse = (e_hom.symm : E →L[ℝ] E) :=
          ContinuousLinearMap.inverse_equiv e_hom
        rw [heq, one_mul, one_div] at hle
        exact hle.trans (inv_anti₀ h1η (sub_le_sub_left hsub 1))
      exact hinv_1η.trans (by rw [inv_le_iff_one_le_mul₀ h1η]; linarith)
    have hg_comp_fd :=
      ((hd y).hasFDerivAt.sub (hasFDerivAt_id y)).comp (t, z_E) hinv_fd
    have hchi'_fd : HasFDerivAt (fun q : ℝ × E ↦ deriv (rescaledTransitionBump τ) q.1)
        (χ'' • ContinuousLinearMap.fst ℝ ℝ E) (t, z_E) :=
      ((((contDiff_rescaledTransitionBump (n := (⊤ : ℕ∞)) τ).iterate_deriv 1).differentiable
        (by simp) t).hasDerivAt.comp_hasFDerivAt (t, z_E)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := (t, z_E)))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [χ'', mul_comm])
    have hsub_eq : (fun q : ℝ × E ↦ flowboxVectorField τ h q - ((1 : ℝ), (0 : E))) =
        fun q : ℝ × E ↦ ((0 : ℝ), deriv (rescaledTransitionBump τ) q.1 •
          g_hom (flowboxHomotopyInv τ h q.1 q.2)) := by
      ext q <;> simp [flowboxVectorField_def, g_hom]
    let L_W : (ℝ × E) →L[ℝ] (ℝ × E) := (ContinuousLinearMap.inr ℝ ℝ E).comp
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (χ'' • g_hom y) +
        χ' • ((fderiv ℝ h y - ContinuousLinearMap.id ℝ E).comp
          ((e_hom.symm : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E -
            (ContinuousLinearMap.fst ℝ ℝ E).smulRight u))))
    have hfull_fd : HasFDerivAt (fun q : ℝ × E ↦ ((0 : ℝ),
        deriv (rescaledTransitionBump τ) q.1 • g_hom (flowboxHomotopyInv τ h q.1 q.2)))
        L_W (t, z_E) :=
      ((hasFDerivAt_const (0 : ℝ) (t, z_E)).prodMk (hchi'_fd.smul hg_comp_fd)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
          ext <;> simp [L_W, y, g_hom, χ', u, smul_smul, mul_comm, add_comm])
    have hDW_eq :
        fderiv ℝ (fun q : ℝ × E ↦ flowboxVectorField τ h q - ((1 : ℝ), (0 : E))) p =
          L_W := by
      change fderiv ℝ _ (t, z_E) = L_W
      rw [hsub_eq, hfull_fd.fderiv]
    have hΘ_y_eq : (fderiv ℝ Θ p).comp (ContinuousLinearMap.inr ℝ ℝ E) =
        fderiv ℝ (fun y' : E ↦ e.extend I (Φ (p.1, y'))) p.2 := by
      have hΘ_diff : DifferentiableAt ℝ Θ p :=
        ((hΘ_c2.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 2) p hpΘ).differentiableWithinAt
          one_ne_zero).differentiableAt (Θ.open_source.mem_nhds hpΘ)
      have hcomp := (hΘ_diff.hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
      change fderiv ℝ (fun y' : E ↦ Θ (p.1, y')) p.2 =
        (fderiv ℝ Θ p).comp (ContinuousLinearMap.inr ℝ ℝ E) at hcomp
      rw [← hcomp, hΘ_toFun]
    have hb_y : ‖(fderiv ℝ Θ p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ B_y := by
      rw [hΘ_y_eq]; exact hB_y p hpS
    have hb_inv : ‖fderiv ℝ Θ.symm z₀‖ ≤ B_inv := by
      rw [hz₀_eq, hΘ_symmFun]; exact hB_inv p hpS
    have hb_inv_y :
        ‖(ContinuousLinearMap.snd ℝ ℝ E).comp (fderiv ℝ Θ.symm z₀)‖ ≤ B_inv_y := by
      rw [hz₀_eq, hΘ_symmFun]; exact hB_inv_y p hpS
    have hb_DD : ‖fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀‖ ≤ B_DD := by
      rw [hz₀_eq]
      simpa only [hΘ_toFun, hΘ_symmFun] using hB_DD p hpS
    have hterm_comp : ‖(fderiv ℝ Θ p).comp (L_W.comp (fderiv ℝ Θ.symm z₀))‖ ≤
        (B_y * B_inv * (C₂ / τ ^ 2 + 2 * (C₁ / τ) ^ 2 * η)) * M₀ +
        2 * (C₁ / τ) * B_y * B_inv_y * η := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      set dq := fderiv ℝ Θ.symm z₀ v
      set dt := dq.1
      set dw := dq.2
      have hdt : |dt| ≤ B_inv * ‖v‖ := by
        have h1 : |dt| ≤ ‖dq‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le dq
        exact h1.trans ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
          hb_inv (norm_nonneg v)))
      have hdw : ‖dw‖ ≤ B_inv_y * ‖v‖ := by
        have h1 : dw = ((ContinuousLinearMap.snd ℝ ℝ E).comp (fderiv ℝ Θ.symm z₀)) v := rfl
        rw [h1]
        exact (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right hb_inv_y (norm_nonneg v))
      have hχ' : |χ'| ≤ C₁ / τ := abs_deriv_rescaledTransitionBump_le hτ t
      have hχ'' : |χ''| ≤ C₂ / τ ^ 2 := abs_deriv_deriv_rescaledTransitionBump_le hτ t
      have hgy : ‖g_hom y‖ ≤ M₀ := hM₀ y
      have hu : ‖u‖ ≤ (C₁ / τ) * M₀ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
      have heval : ((fderiv ℝ Θ p).comp (L_W.comp (fderiv ℝ Θ.symm z₀))) v =
          ((fderiv ℝ Θ p).comp (ContinuousLinearMap.inr ℝ ℝ E))
            ((dt * χ'') • g_hom y +
              χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm dw) -
              χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm (dt • u))) := by
        have hLW_v : L_W dq = ContinuousLinearMap.inr ℝ ℝ E
            ((dt * χ'') • g_hom y +
              χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm dw) -
              χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm (dt • u))) := by
          ext
          · simp [L_W]
          · simp only [L_W, ContinuousLinearMap.comp_apply, add_apply,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', smul_apply, sub_apply, ContinuousLinearMap.inr_apply,
              dt, dw, map_sub, smul_sub, smul_smul, Prod.snd_sub]
            abel
        change fderiv ℝ Θ p (L_W dq) = _
        rw [hLW_v]
        rfl
      rw [heval]
      have h_inner_1 :
          ‖(dt * χ'') • g_hom y‖ ≤ (B_inv * (C₂ / τ ^ 2) * M₀) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |dt| * |χ''| * ‖g_hom y‖
            ≤ (B_inv * ‖v‖) * (C₂ / τ ^ 2) * M₀ := by gcongr
          _ = (B_inv * (C₂ / τ ^ 2) * M₀) * ‖v‖ := by ring
      have h_inner_2 :
          ‖χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm dw)‖ ≤
            (2 * (C₁ / τ) * B_inv_y * η) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |χ'| * ‖(fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm dw)‖
            ≤ |χ'| * (η * (2 * ‖dw‖)) := mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul (hη y)
                ((ContinuousLinearMap.le_opNorm _ _).trans <|
                  mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _))
                (norm_nonneg _) hη0) (abs_nonneg _)
          _ ≤ (C₁ / τ) * (η * (2 * (B_inv_y * ‖v‖))) := by gcongr
          _ = (2 * (C₁ / τ) * B_inv_y * η) * ‖v‖ := by ring
      have h_inner_3 :
          ‖χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm (dt • u))‖ ≤
            (2 * (C₁ / τ) ^ 2 * η * B_inv * M₀) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hdtu : ‖dt • u‖ ≤ (B_inv * (C₁ / τ) * M₀) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |dt| * ‖u‖ ≤ (B_inv * ‖v‖) * ((C₁ / τ) * M₀) := by gcongr
            _ = (B_inv * (C₁ / τ) * M₀) * ‖v‖ := by ring
        calc |χ'| * ‖(fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm (dt • u))‖
            ≤ |χ'| * (η * (2 * ‖dt • u‖)) := mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul (hη y)
                ((ContinuousLinearMap.le_opNorm _ _).trans <|
                  mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _))
                (norm_nonneg _) hη0) (abs_nonneg _)
          _ ≤ (C₁ / τ) * (η * (2 * ((B_inv * (C₁ / τ) * M₀) * ‖v‖))) := by gcongr
          _ = (2 * (C₁ / τ) ^ 2 * η * B_inv * M₀) * ‖v‖ := by ring
      have h_in : ‖(dt * χ'') • g_hom y +
          χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm dw) -
          χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm (dt • u))‖ ≤
          ((B_inv * (C₂ / τ ^ 2) + 2 * (C₁ / τ) ^ 2 * η * B_inv) * M₀ +
            2 * (C₁ / τ) * B_inv_y * η) * ‖v‖ := by
        have h1 := (norm_sub_le
          ((dt * χ'') • g_hom y +
            χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm dw))
          (χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e_hom.symm (dt • u)))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      calc ‖((fderiv ℝ Θ p).comp (ContinuousLinearMap.inr ℝ ℝ E)) _‖
          ≤ ‖(fderiv ℝ Θ p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ * _ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B_y * (((B_inv * (C₂ / τ ^ 2) + 2 * (C₁ / τ) ^ 2 * η * B_inv) * M₀ +
              2 * (C₁ / τ) * B_inv_y * η) * ‖v‖) := by gcongr
        _ = ((B_y * B_inv * (C₂ / τ ^ 2 + 2 * (C₁ / τ) ^ 2 * η)) * M₀ +
              2 * (C₁ / τ) * B_y * B_inv_y * η) * ‖v‖ := by ring
    have hterm_DD : ‖(fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀).flip
        (flowboxVectorField τ h p - ((1 : ℝ), (0 : E)))‖ ≤ B_DD * (C₁ / τ) * M₀ := by
      calc _ ≤ ‖(fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀).flip‖ *
              ‖flowboxVectorField τ h p - ((1 : ℝ), (0 : E))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀‖ *
              ‖flowboxVectorField τ h p - ((1 : ℝ), (0 : E))‖ := by
            rw [ContinuousLinearMap.opNorm_flip]
        _ ≤ B_DD * ((C₁ / τ) * M₀) := by gcongr
        _ = B_DD * (C₁ / τ) * M₀ := by ring
    have hnorm1 : ‖fderiv ℝ Δ z₀‖ ≤ ε₁ := by
      rw [hfd_eq, hDW_eq]
      calc ‖(fderiv ℝ Θ p).comp (L_W.comp (fderiv ℝ Θ.symm z₀)) +
              (fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀).flip _‖
          ≤ ‖(fderiv ℝ Θ p).comp (L_W.comp (fderiv ℝ Θ.symm z₀))‖ +
              ‖(fderiv ℝ (fun w : E' ↦ fderiv ℝ Θ (Θ.symm w)) z₀).flip _‖ :=
            norm_add_le _ _
        _ ≤ _ := add_le_add hterm_comp hterm_DD
        _ = ε₁ := by dsimp only [ε₁]; ring
    exact ⟨hnorm0.trans (le_max_left _ _), hnorm1.trans (le_max_right _ _)⟩
  · have hev0 : Δ =ᶠ[𝓝 z₀] fun _ : E' ↦ 0 := by
      have hopen_e : IsOpen (e.extend I).target := isOpen_extend_target_ob I e
      have hcont_symm : ContinuousOn (e.extend I).symm (e.extend I).target := by
        rw [extend_target_eq_image_ob I e]
        exact (contMDiffOn_extend_symm he1).continuousOn
      have hpre : (e.extend I).target ∩ (e.extend I).symm ⁻¹' (S_Mᶜ) ∈ 𝓝 z₀ := by
        refine (hcont_symm.isOpen_inter_preimage hopen_e hS_M_comp.isClosed.isOpen_compl).mem_nhds
          ⟨(e.extend I).map_source (by rwa [e.extend_source]), ?_⟩
        rw [mem_preimage, (e.extend I).left_inv (by rwa [e.extend_source])]
        exact hzS
      filter_upwards [hpre] with w hw
      have hzero := transferFlowboxPerturbation_eq_of_notMem_support hτ hΦd hd hη hη1
        hK_supp hX hw.2
      dsimp only [Δ]
      rw [chartVecField_eq_mfderiv he1 _ hw.1, chartVecField_eq_mfderiv he1 _ hw.1, hzero]
      exact sub_self _
    change ‖Δ z₀‖ ≤ max ε₀ ε₁ ∧ ‖fderiv ℝ Δ z₀‖ ≤ max ε₀ ε₁
    rw [hev0.eq_of_nhds, hev0.fderiv_eq, fderiv_const_apply, norm_zero, norm_zero]
    exact ⟨le_max_of_le_left hε₀_nn, le_max_of_le_left hε₀_nn⟩

end SeparatedC1Bound

/-! ### 2b. Atlas constant and disjoint multi-box $C^1$-closeness -/

section MultiBoxC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]

omit [CompleteSpace E'] in
/-- **Fixed-atlas $C^1$-change constant**: given a finite family of `C²` cover charts
`(e_cov a, L_cov a)` and a finite target chart family `(Ψ j, K_Ψ j)`, there is a single constant
`C_atlas > 0` (independent of `f, g, ε`) converting `IsC1CloseOnChart I (e_cov a) (L_cov a) ε`
into `IsC1Close I Ψ K_Ψ (C_atlas * ε)` whenever `g = f` outside `L_cov a`. -/
theorem exists_c1Close_atlas_const
    {α : Type*} [Finite α]
    (e_cov : α → OpenPartialHomeomorph M H)
    (he_cov : ∀ a, e_cov a ∈ IsManifold.maximalAtlas I 2 M)
    (L_cov : α → Set M) (hL_comp : ∀ a, IsCompact (L_cov a))
    (hL_sub : ∀ a, L_cov a ⊆ (e_cov a).source)
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source) :
    ∃ C_atlas > (0 : ℝ), ∀ a : α, ∀ (f g : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) →
      (∀ y ∉ L_cov a, g y = f y) →
      ∀ {ε : ℝ}, IsC1CloseOnChart I (e_cov a) (L_cov a) ε f g →
        IsC1Close I Ψ K_Ψ (C_atlas * ε) f g := by
  cases nonempty_fintype α
  choose C_a hC_pos hC_bound using fun a : α ↦
    exists_c1Close_of_isC1CloseOnChart (he_cov a) (hL_comp a) (hL_sub a) Ψ hΨ K_Ψ hK_comp hK_sub
  let C_atlas : ℝ := 1 + ∑ a : α, C_a a
  have hC_atlas_pos : 0 < C_atlas :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ ↦ (hC_pos a).le)
  refine ⟨C_atlas, hC_atlas_pos, fun a f g hf hg hsupp {ε} hclose ↦ ?_⟩
  have hε0 : 0 ≤ ε := ((isC1CloseOnChart_def _ _ _ _ _).1 hclose).1
  have hCa_le : C_a a ≤ C_atlas :=
    (Finset.single_le_sum (fun b _ ↦ (hC_pos b).le) (Finset.mem_univ a)).trans (by
      dsimp [C_atlas]; linarith)
  exact (hC_bound a f g hf hg hsupp hclose).mono (mul_le_mul_of_nonneg_right hCa_le hε0)

omit [FiniteDimensional ℝ E'] in
/-- **Disjoint multi-box $C^1$-closeness on a finite chart family**: if
`multiTransferFlowboxPerturbation` has pairwise disjoint support boxes `S k ⊆ L_cov (a_idx k)` and
each single-box transfer is `(δ / C_atlas)`-close in `e_cov (a_idx k)`-coordinates, then the
multi-box perturbation is `IsC1Close I Ψ K_Ψ δ` to `X`. -/
theorem isC1Close_multiTransferFlowboxPerturbation_of_disjoint
    [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (Φ k) (Φ k).source)
    (hΦ_inv : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ × E) ∞ (Φ k).symm (Φ k).target)
    {h : ι → (E → E)} {η : ι → ℝ} (hh : ∀ k, ContDiff ℝ ∞ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k))
    (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc (τ i / 4) (3 * τ i / 4) ×ˢ K i))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)))
    {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    {α : Type*} (e_cov : α → OpenPartialHomeomorph M H)
    (L_cov : α → Set M) (a_idx : ι → α)
    (hS_cov : ∀ k, Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k) ⊆ L_cov (a_idx k))
    {κ : Type*} (Ψ : κ → OpenPartialHomeomorph M H)
    (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {C_atlas δ : ℝ} (hδ : 0 ≤ δ)
    (hC_atlas : ∀ a : α, ∀ (f g : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) →
      (∀ y ∉ L_cov a, g y = f y) →
      ∀ {ε : ℝ}, IsC1CloseOnChart I (e_cov a) (L_cov a) ε f g →
        IsC1Close I Ψ K_Ψ (C_atlas * ε) f g)
    {ε_k : ι → ℝ} (hε_k : ∀ k, IsC1CloseOnChart I (e_cov (a_idx k)) (L_cov (a_idx k))
      (ε_k k) X (transferFlowboxPerturbation (τ k) (Φ k) (h k) X))
    (hCε_le : ∀ k, C_atlas * ε_k k ≤ δ) :
    IsC1Close I Ψ K_Ψ δ X (multiTransferFlowboxPerturbation τ Φ h X) := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have hΦd : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I := fun k ↦
    mdifferentiable_of_contMDiffOn_infty (hΦ k) (hΦ_inv k)
  have hd : ∀ k, Differentiable ℝ (h k) := fun k ↦
    ((hh k).of_le (by simp)).differentiable one_ne_zero
  have hX1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX_cd.of_le h1inf
  rw [isC1Close_def]
  refine ⟨hδ, fun j ↦ ?_⟩
  rw [isC1CloseOnChart_def]
  refine ⟨hδ, fun z hz ↦ ?_⟩
  obtain ⟨x, hxK, rfl⟩ := hz
  have hx_src : x ∈ (Ψ j).source := hK_Ψ_sub j hxK
  have hΨ1 : Ψ j ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h12 (hΨ j)
  have hz_tgt : (Ψ j).extend I x ∈ ((Ψ j).extend I).target :=
    ((Ψ j).extend I).map_source (by rwa [(Ψ j).extend_source])
  have hsymm_cont : ContinuousAt ((Ψ j).extend I).symm ((Ψ j).extend I x) := by
    have hcont : ContinuousOn ((Ψ j).extend I).symm ((Ψ j).extend I).target := by
      rw [extend_target_eq_image_ob I (Ψ j)]
      exact (contMDiffOn_extend_symm hΨ1).continuousOn
    exact hcont.continuousAt ((isOpen_extend_target_ob I (Ψ j)).mem_nhds hz_tgt)
  have hsymm_x : ((Ψ j).extend I).symm ((Ψ j).extend I x) = x :=
    ((Ψ j).extend I).left_inv (by rwa [(Ψ j).extend_source])
  have hchart_ev : ∀ {V₁ V₂ : (y : M) → TangentSpace I y},
      V₁ =ᶠ[𝓝 x] V₂ →
      chartVecField (Ψ j) V₁ =ᶠ[𝓝 ((Ψ j).extend I x)] chartVecField (Ψ j) V₂ := by
    intro V₁ V₂ hV
    have hpre : ((Ψ j).extend I).target ∩
        ((Ψ j).extend I).symm ⁻¹' {y | V₁ y = V₂ y} ∈ 𝓝 ((Ψ j).extend I x) := by
      refine Filter.inter_mem ((isOpen_extend_target_ob I (Ψ j)).mem_nhds hz_tgt) ?_
      exact hsymm_cont.preimage_mem_nhds (by rwa [hsymm_x])
    filter_upwards [hpre] with w hw
    rw [chartVecField_eq_mfderiv hΨ1 _ hw.1, chartVecField_eq_mfderiv hΨ1 _ hw.1, hw.2]
  rcases eventuallyEq_multiTransfer_aux hτ hΦd hd hη hη1 hK_comp hK_supp hsub hdisj hX x
    with ⟨_, hev⟩ | ⟨k₀, _, hev⟩
  · have hΔ_ev : (fun w ↦ chartVecField (Ψ j) (multiTransferFlowboxPerturbation τ Φ h X) w -
        chartVecField (Ψ j) X w) =ᶠ[𝓝 ((Ψ j).extend I x)] fun _ ↦ (0 : E') := by
      filter_upwards [hchart_ev hev] with w hw
      rw [hw, sub_self]
    rw [hΔ_ev.eq_of_nhds, hΔ_ev.fderiv_eq, fderiv_const_apply, norm_zero, norm_zero]
    exact ⟨hδ, hδ⟩
  · have hΔ_ev : (fun w ↦ chartVecField (Ψ j) (multiTransferFlowboxPerturbation τ Φ h X) w -
        chartVecField (Ψ j) X w) =ᶠ[𝓝 ((Ψ j).extend I x)] fun w ↦
        chartVecField (Ψ j) (transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X) w -
          chartVecField (Ψ j) X w := by
      filter_upwards [hchart_ev hev] with w hw
      rw [hw]
    have hg_cd : ContMDiff I I.tangent 1 (fun y ↦ (⟨y,
        transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X y⟩ : TangentBundle I M)) :=
      (contMDiff_transferFlowboxPerturbation_infty (hτ k₀) (hΦ k₀) (hΦ_inv k₀) (hh k₀)
        (hη k₀) (hη1 k₀) (hK_comp k₀) (hK_supp k₀) (hsub k₀) hX_cd
        (hX k₀)).of_le h1inf
    have hsupp_k₀ : ∀ y ∉ L_cov (a_idx k₀),
        transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X y = X y := fun y hy ↦
      transferFlowboxPerturbation_eq_of_notMem_support (hτ k₀) (hΦd k₀) (hd k₀) (hη k₀)
        (hη1 k₀) (hK_supp k₀) (hX k₀) (fun hyS ↦ hy (hS_cov k₀ hyS))
    have hclose := hC_atlas (a_idx k₀) X
      (transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X) hX1 hg_cd hsupp_k₀ (hε_k k₀)
    have hbd := ((isC1CloseOnChart_def _ _ _ _ _).1
      ((((isC1Close_def _ _ _ _ _).1 hclose).2 j).mono Subset.rfl (hCε_le k₀))).2
      ((Ψ j).extend I x) ⟨x, hxK, rfl⟩
    rwa [hΔ_ev.eq_of_nhds, hΔ_ev.fderiv_eq]

end MultiBoxC1

/-! ### 3. Orthogonal hyperplane complements, finite flow chart covers, and orbit flowboxes -/

section FlowChartCover

/-- Given a nonzero vector `v` in a finite-dimensional real inner product space `E` of
dimension `d`, there exist a linear isometry `Q : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] E`
whose range is orthogonal to `v`, and a continuous linear equivalence
`L : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃L[ℝ] E` sending `(t, y) ↦ t • v + Q y` whose
inverse satisfies `‖(L.symm w).2‖ ≤ ‖w‖` everywhere. -/
theorem exists_linearIsometry_orthogonal_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v : E} (hv : v ≠ 0) :
    let d := Module.finrank ℝ E
    ∃ (Q : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] E)
      (L : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃L[ℝ] E),
      (∀ t y, L (t, y) = t • v + Q y) ∧
      (∀ y, ⟪Q y, v⟫_ℝ = 0) ∧
      (∀ w, ‖(L.symm w).2‖ ≤ ‖w‖) := by
  intro d
  let S : Submodule ℝ E := (Submodule.span ℝ {v})ᗮ
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
    finrank_span_singleton hv
  have hfin_add :
      Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) + Module.finrank ℝ S = d :=
    (Submodule.span ℝ ({v} : Set E)).finrank_add_finrank_orthogonal
  have hfin_S : Module.finrank ℝ S = d - 1 := by omega
  let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hfin_S)
  let Q : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] E :=
    S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hQ_ortho : ∀ y, ⟪Q y, v⟫_ℝ = 0 := fun y ↦ by
    have hmem : Q y ∈ S := (b.repr.symm y).2
    rw [real_inner_comm]
    exact hmem v (Submodule.subset_span (Set.mem_singleton v))
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hproj_mem : ∀ w : E, w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v ∈ S := fun w u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [real_inner_comm, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_sq]; ring
  let L_lin : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →ₗ[ℝ] E :=
    { toFun := fun p ↦ p.1 • v + Q p.2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul, LinearIsometry.map_smul] }
  let L_inv_fun : E → ℝ × EuclideanSpace ℝ (Fin (d - 1)) := fun w ↦
    (⟪w, v⟫_ℝ / ‖v‖ ^ 2,
      b.repr ⟨w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v, hproj_mem w⟩)
  have h_left : ∀ p, L_inv_fun (L_lin p) = p := fun ⟨t, y⟩ ↦ by
    have hcoeff : ⟪t • v + Q y, v⟫_ℝ / ‖v‖ ^ 2 = t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hQ_ortho y,
        add_zero, mul_div_cancel_right₀ _ hv_sq]
    refine Prod.ext hcoeff ?_
    have hsub_eq : (⟨t • v + Q y - (⟪t • v + Q y, v⟫_ℝ / ‖v‖ ^ 2) • v,
        hproj_mem (t • v + Q y)⟩ : S) = b.repr.symm y := by
      ext; dsimp; rw [hcoeff]; abel_nf; rfl
    change b.repr ⟨t • v + Q y - (⟪t • v + Q y, v⟫_ℝ / ‖v‖ ^ 2) • v,
      hproj_mem (t • v + Q y)⟩ = y
    rw [hsub_eq, b.repr.apply_symm_apply]
  have h_right : ∀ w, L_lin (L_inv_fun w) = w := fun w ↦ by
    have hQb : Q (b.repr ⟨w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v, hproj_mem w⟩) =
        w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v := by
      dsimp [Q]; rw [b.repr.symm_apply_apply]
    change (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v +
      Q (b.repr ⟨w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v, hproj_mem w⟩) = w
    rw [hQb]; abel
  let L_equiv : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃ₗ[ℝ] E :=
    { L_lin with
      invFun := L_inv_fun
      left_inv := h_left
      right_inv := h_right }
  let L := L_equiv.toContinuousLinearEquiv
  refine ⟨Q, L, fun t y ↦ rfl, hQ_ortho, fun w ↦ ?_⟩
  have hw_eq : w = (L.symm w).1 • v + Q (L.symm w).2 := by
    simpa [L, L_equiv, L_lin] using (L.apply_symm_apply w).symm
  have hnorm_sq : ‖(L.symm w).2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      ((L.symm w).1 • v) (Q (L.symm w).2) (by
        rw [real_inner_smul_left, real_inner_comm, hQ_ortho, mul_zero])
    rw [← hw_eq, Q.norm_map] at hpyth
    nlinarith [sq_nonneg ‖(L.symm w).1 • v‖]
  nlinarith [norm_nonneg (L.symm w).2, norm_nonneg w]

private lemma flow_chart_deriv_bounds
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLe : L ⊆ e.source)
    {τ₀ : ℝ} (hstep : ∀ t ∈ Icc (-τ₀) τ₀, ∀ y ∈ K, TauCeti.globalFlow f
      (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t y ∈ interior L) :
    let h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
    ∃ B₁ B₂ B₃ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
      (∀ t ∈ Icc (-τ₀) τ₀, ∀ z ∈ e.extend I '' K,
        ‖fderiv ℝ (fun w : E' ↦ e.extend I (φ t (e.extend I |>.symm w))) z‖ ≤ B₁ ∧
        ‖fderiv ℝ (fun w : E' ↦ e.extend I (φ (-t) (e.extend I |>.symm w)))
          (e.extend I (φ t (e.extend I |>.symm z)))‖ ≤ B₂) ∧
      (∀ z ∈ e.extend I '' L, ‖chartVecField e f z‖ ≤ B₃) := by
  intro h1inf φ
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := by simp
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have : IsManifold I 2 M := IsManifold.of_le h2inf
  have hf1 : ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)) := hf.of_le h1inf
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1inf he
  have he2 : e ∈ IsManifold.maximalAtlas I 2 M := IsManifold.maximalAtlas_subset_of_le h2inf he
  have hφ_cont : Continuous (fun p : ℝ × M ↦ φ p.1 p.2) :=
    φ.continuous continuous_fst continuous_snd
  have hcont_ext : ContinuousOn (e.extend I) e.source := by
    simpa only [e.extend_source] using (e.contMDiffOn_extend (I := I) he1).continuousOn
  let K_E : Set E' := e.extend I '' K
  let L_E : Set E' := e.extend I '' L
  have hK_E_comp : IsCompact K_E :=
    hK.image_of_continuousOn (hcont_ext.mono (hKL.trans (interior_subset.trans hLe)))
  have hL_E_comp : IsCompact L_E := hL.image_of_continuousOn (hcont_ext.mono hLe)
  let F_map : ℝ × E' → E' := fun p ↦ e.extend I (φ p.1 ((e.extend I).symm p.2))
  let U_K : Set (ℝ × E') :=
    {p | p.2 ∈ (e.extend I).target ∧ φ p.1 ((e.extend I).symm p.2) ∈ e.source}
  have hU_K_open : IsOpen U_K := by
    have hsymm_cont : ContinuousOn (e.extend I).symm (e.extend I).target := by
      rw [extend_target_eq_image_ob I e]
      exact (contMDiffOn_extend_symm he1).continuousOn
    have h1 : IsOpen ((Set.univ : Set ℝ) ×ˢ (e.extend I).target) :=
      isOpen_univ.prod (isOpen_extend_target_ob I e)
    have h2 : ContinuousOn (fun p : ℝ × E' ↦ φ p.1 ((e.extend I).symm p.2))
        ((Set.univ : Set ℝ) ×ˢ (e.extend I).target) :=
      hφ_cont.comp_continuousOn
        ((continuousOn_fst : ContinuousOn (Prod.fst : ℝ × E' → ℝ) _).prodMk
          (hsymm_cont.comp (continuousOn_snd : ContinuousOn (Prod.snd : ℝ × E' → E') _)
            fun (p : ℝ × E')
              (hp : p ∈ (Set.univ : Set ℝ) ×ˢ (e.extend I).target) ↦ hp.2))
    have hU_eq : U_K = ((Set.univ : Set ℝ) ×ˢ (e.extend I).target) ∩
        (fun p : ℝ × E' ↦ φ p.1 ((e.extend I).symm p.2)) ⁻¹' e.source := by
      ext p; simp [U_K]
    rw [hU_eq]
    exact h2.isOpen_inter_preimage h1 e.open_source
  have hF_c1 : ContDiffOn ℝ 1 F_map U_K := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hφ_cd : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ φ p.1 p.2) :=
      TauCeti.contMDiff_globalFlow_uncurry hfc le_rfl hf1
    have hfst :
        ContMDiffOn 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) 1 (Prod.fst : ℝ × E' → ℝ) U_K :=
      contDiff_fst.contMDiff.contMDiffOn
    have hsnd :
        ContMDiffOn 𝓘(ℝ, ℝ × E') 𝓘(ℝ, E') 1 (Prod.snd : ℝ × E' → E') U_K :=
      contDiff_snd.contMDiff.contMDiffOn
    have hsymm_m : ContMDiffOn 𝓘(ℝ, ℝ × E') (𝓘(ℝ, ℝ).prod I) 1
        (fun p : ℝ × E' ↦ (p.1, (e.extend I).symm p.2)) U_K := by
      refine hfst.prodMk ?_
      have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I 1 (e.extend I).symm (e.extend I).target := by
        rw [extend_target_eq_image_ob I e]
        exact contMDiffOn_extend_symm he1
      exact h_ext_inv.comp hsnd fun _ hp ↦ hp.1
    have h_ext_m : ContMDiffOn I 𝓘(ℝ, E') 1 (e.extend I) e.source :=
      e.contMDiffOn_extend (I := I) he1
    exact h_ext_m.comp (hφ_cd.comp_contMDiffOn hsymm_m) fun _ hp ↦ hp.2
  have hDF_cont :
      ContinuousOn (fun p : ℝ × E' ↦ fderiv ℝ (fun w : E' ↦ F_map (p.1, w)) p.2) U_K := by
    have hfd_full : ContinuousOn (fderiv ℝ F_map) U_K :=
      hF_c1.continuousOn_fderiv_of_isOpen hU_K_open le_rfl
    have heq : ∀ p ∈ U_K, fderiv ℝ (fun w : E' ↦ F_map (p.1, w)) p.2 =
        (fderiv ℝ F_map p).comp (ContinuousLinearMap.inr ℝ ℝ E') := fun p hp ↦ by
      have hdiff : DifferentiableAt ℝ F_map p :=
        ((hF_c1 p hp).differentiableWithinAt one_ne_zero).differentiableAt (hU_K_open.mem_nhds hp)
      exact (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    refine ContinuousOn.congr ?_ heq
    have hpost :
        Continuous fun A : ℝ × E' →L[ℝ] E' ↦ A.comp (ContinuousLinearMap.inr ℝ ℝ E') :=
      (ContinuousLinearMap.compL ℝ E' (ℝ × E') E').flip (ContinuousLinearMap.inr ℝ ℝ E')
        |>.continuous
    exact hpost.comp_continuousOn hfd_full
  let C₁_set : Set (ℝ × E') := Icc (-τ₀) τ₀ ×ˢ K_E
  have hC₁_comp : IsCompact C₁_set := isCompact_Icc.prod hK_E_comp
  have hC₁_sub : C₁_set ⊆ U_K := by
    rintro ⟨t, z⟩ ⟨ht, y, hyK, rfl⟩
    have hy_src : y ∈ (e.extend I).source := by
      rw [e.extend_source]; exact hLe (interior_subset (hKL hyK))
    refine ⟨(e.extend I).map_source hy_src, ?_⟩
    rw [(e.extend I).left_inv hy_src]
    exact hLe (interior_subset (hstep t ht y hyK))
  have hC₂_img : (fun p : ℝ × E' ↦ (-p.1, F_map p)) '' C₁_set ⊆ U_K := by
    rintro _ ⟨⟨t, z⟩, htz, rfl⟩
    obtain ⟨ht, y, hyK, rfl⟩ := htz
    have hy_src : y ∈ (e.extend I).source := by
      rw [e.extend_source]; exact hLe (interior_subset (hKL hyK))
    have hφ_ext_src : φ t y ∈ (e.extend I).source := by
      rw [e.extend_source]; exact hLe (interior_subset (hstep t ht y hyK))
    have hinv_back : (e.extend I).symm (F_map (t, e.extend I y)) = φ t y := by
      change (e.extend I).symm (e.extend I (φ t ((e.extend I).symm (e.extend I y)))) = _
      rw [(e.extend I).left_inv hy_src, (e.extend I).left_inv hφ_ext_src]
    refine ⟨?_, ?_⟩
    · change e.extend I (φ t ((e.extend I).symm (e.extend I y))) ∈ _
      rw [(e.extend I).left_inv hy_src]
      exact (e.extend I).map_source hφ_ext_src
    · rw [hinv_back]
      change φ (-t) (φ t y) ∈ e.source
      rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
      exact hLe (interior_subset (hKL hyK))
  have hC₂_comp : IsCompact ((fun p : ℝ × E' ↦ (-p.1, F_map p)) '' C₁_set) :=
    hC₁_comp.image_of_continuousOn
      (continuousOn_fst.neg.prodMk (hF_c1.continuousOn.mono hC₁_sub))
  obtain ⟨B₁, hB₁⟩ := hC₁_comp.bddAbove_image (hDF_cont.mono hC₁_sub).norm
  obtain ⟨B₂, hB₂⟩ := hC₂_comp.bddAbove_image (hDF_cont.mono hC₂_img).norm
  have hvec_cont : ContinuousOn (fun z : E' ↦ ‖chartVecField e f z‖) L_E := by
    have hcd :=
      contDiffOn_chartVecField (n := 2) le_rfl
        (by norm_cast : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ 2) he2 hf1
    have hL_E_sub : L_E ⊆ (e.extend I).target := by
      rintro _ ⟨y, hyL, rfl⟩
      exact (e.extend I).map_source (by rw [e.extend_source]; exact hLe hyL)
    exact (hcd.continuousOn.mono hL_E_sub).norm
  obtain ⟨B₃, hB₃⟩ := hL_E_comp.bddAbove_image hvec_cont
  refine ⟨max B₁ 0, max B₂ 0, max B₃ 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, fun t ht z hz ↦ ⟨?_, ?_⟩,
    fun z hz ↦ ?_⟩
  · exact (hB₁ ⟨(t, z), ⟨ht, hz⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hB₂ ⟨(-t, F_map (t, z)), ⟨(t, z), ⟨ht, hz⟩, rfl⟩, rfl⟩).trans
      (le_max_left _ _)
  · exact (hB₃ ⟨z, hz, rfl⟩).trans (le_max_left _ _)

/-- **Finite $C^\infty$ flow chart cover of a compact invariant set**:
given a complete $C^\infty$ vector field `f` on `M` with flow `φ`, a compact set `K_p`, and a
finite `C^2` chart family `(Ψ, K_Ψ)`, there exist a finite `C^\infty` chart family
`(e_cov a, K_cov a, L_cov a)` (`a : Fin m`) with `K_cov a ⊆ interior (L_cov a)` and
`L_cov a ⊆ (e_cov a).source`, a uniform step `τ₀ > 0`, an atlas $C^1$-change constant
`C_atlas > 0`, and uniform $N$-independent bounds `B_φ, B_φ_inv, B_f ≥ 0` on flow differentials
and vector field norms over `Icc (-τ₀) τ₀ ×ˢ K_cov a`. -/
theorem exists_finite_flow_chart_cover
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {K_p : Set M} (hK_p : IsCompact K_p)
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source) :
    let h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
    ∃ (m : ℕ) (e_cov : Fin m → OpenPartialHomeomorph M H)
      (K_cov L_cov : Fin m → Set M) (τ₀ C_atlas B_φ B_φ_inv B_f : ℝ),
      (∀ a, e_cov a ∈ IsManifold.maximalAtlas I ∞ M) ∧
      (∀ a, IsCompact (K_cov a)) ∧
      (∀ a, IsCompact (L_cov a)) ∧
      (∀ a, K_cov a ⊆ interior (L_cov a)) ∧
      (∀ a, L_cov a ⊆ (e_cov a).source) ∧
      (0 < τ₀) ∧ (0 < C_atlas) ∧ (0 ≤ B_φ) ∧ (0 ≤ B_φ_inv) ∧ (0 ≤ B_f) ∧
      (∀ x ∈ K_p, ∃ a : Fin m, x ∈ interior (K_cov a)) ∧
      (∀ a, ∀ t ∈ Icc (-τ₀) τ₀, ∀ y ∈ K_cov a, φ t y ∈ interior (L_cov a)) ∧
      (∀ a, ∀ t ∈ Icc (-τ₀) τ₀, ∀ z ∈ (e_cov a).extend I '' K_cov a,
        ‖fderiv ℝ (fun w : E' ↦
          (e_cov a).extend I (φ t ((e_cov a).extend I |>.symm w))) z‖ ≤ B_φ ∧
        ‖fderiv ℝ (fun w : E' ↦ (e_cov a).extend I (φ (-t) ((e_cov a).extend I |>.symm w)))
          ((e_cov a).extend I (φ t ((e_cov a).extend I |>.symm z)))‖ ≤ B_φ_inv) ∧
      (∀ a, ∀ z ∈ (e_cov a).extend I '' L_cov a,
        ‖chartVecField (e_cov a) f z‖ ≤ B_f) ∧
      (∀ a : Fin m, ∀ (g₁ g₂ : (x : M) → TangentSpace I x),
        ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g₁ y⟩ : TangentBundle I M)) →
        ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g₂ y⟩ : TangentBundle I M)) →
        (∀ y ∉ L_cov a, g₂ y = g₁ y) →
        ∀ {ε : ℝ}, IsC1CloseOnChart I (e_cov a) (L_cov a) ε g₁ g₂ →
          IsC1Close I Ψ K_Ψ (C_atlas * ε) g₁ g₂) := by
  classical
  intro h1inf φ
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := by simp
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have : IsManifold I 2 M := IsManifold.of_le h2inf
  have hφ_cont : Continuous (fun p : ℝ × M ↦ φ p.1 p.2) :=
    φ.continuous continuous_fst continuous_snd
  have hloc : ∀ x : M, ∃ (e : OpenPartialHomeomorph M H) (K_x L_x : Set M) (τ_x : ℝ),
      e ∈ IsManifold.maximalAtlas I ∞ M ∧ IsCompact K_x ∧ IsCompact L_x ∧
      K_x ⊆ interior L_x ∧ L_x ⊆ e.source ∧ x ∈ interior K_x ∧ 0 < τ_x ∧
      ∀ t ∈ Icc (-τ_x) τ_x, ∀ y ∈ K_x, φ t y ∈ interior L_x := by
    intro x
    let e := chartAt H x
    have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
    have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1inf he
    have hx_src : x ∈ e.source := mem_chart_source H x
    have hx_tgt : e.extend I x ∈ (e.extend I).target :=
      (e.extend I).map_source (by rwa [e.extend_source])
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 (isOpen_extend_target_ob I e)
      (e.extend I x) hx_tgt
    let L_x : Set M := (e.extend I).symm '' closedBall (e.extend I x) (R / 2)
    let K_x : Set M := (e.extend I).symm '' closedBall (e.extend I x) (R / 4)
    have hcont_symm : ContinuousOn (e.extend I).symm (e.extend I).target := by
      rw [extend_target_eq_image_ob I e]
      exact (contMDiffOn_extend_symm he1).continuousOn
    have hcont_ext : ContinuousOn (e.extend I) e.source := by
      simpa only [e.extend_source] using (e.contMDiffOn_extend (I := I) he1).continuousOn
    have hL_comp : IsCompact L_x := (isCompact_closedBall _ _).image_of_continuousOn
      (hcont_symm.mono ((closedBall_subset_ball (by linarith)).trans hR_sub))
    have hK_comp : IsCompact K_x := (isCompact_closedBall _ _).image_of_continuousOn
      (hcont_symm.mono ((closedBall_subset_ball (by linarith)).trans hR_sub))
    have hL_sub : L_x ⊆ e.source := by
      rintro _ ⟨w, hw, rfl⟩
      rw [← e.extend_source (I := I)]
      exact (e.extend I).map_target (hR_sub (closedBall_subset_ball (by linarith) hw))
    have hopen_ball : ∀ r : ℝ, 0 < r → r < R →
        IsOpen ((e.extend I).symm '' ball (e.extend I x) r) := fun r hr hrR ↦ by
      have h1 : (e.extend I).symm '' ball (e.extend I x) r =
          e.source ∩ e.extend I ⁻¹' ball (e.extend I x) r := by
        ext y; constructor
        · rintro ⟨w, hw, rfl⟩
          have hwt : w ∈ (e.extend I).target := hR_sub (lt_trans hw hrR)
          refine ⟨(e.extend_source (I := I)) ▸ (e.extend I).map_target hwt, ?_⟩
          rwa [mem_preimage, (e.extend I).right_inv hwt]
        · rintro ⟨hys, hyb⟩
          exact ⟨e.extend I y, hyb, (e.extend I).left_inv (by rwa [e.extend_source])⟩
      rw [h1]
      exact hcont_ext.isOpen_inter_preimage e.open_source isOpen_ball
    have hK_int : K_x ⊆ interior L_x :=
      (Set.image_mono (closedBall_subset_ball (by linarith))).trans
        ((hopen_ball (R / 2) (by positivity) (by linarith)).subset_interior_iff.2
          (Set.image_mono ball_subset_closedBall))
    have hx_int : x ∈ interior K_x :=
      (hopen_ball (R / 4) (by positivity) (by linarith)).subset_interior_iff.2
        (Set.image_mono ball_subset_closedBall) ⟨e.extend I x, mem_ball_self (by positivity),
          (e.extend I).left_inv (by rwa [e.extend_source])⟩
    have htube_open : IsOpen ((fun p : ℝ × M ↦ φ p.1 p.2) ⁻¹' interior L_x) :=
      isOpen_interior.preimage hφ_cont
    have h0_sub :
        ({0} : Set ℝ) ×ˢ K_x ⊆ (fun p : ℝ × M ↦ φ p.1 p.2) ⁻¹' interior L_x := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      simp only [mem_singleton_iff] at ht
      change φ t y ∈ interior L_x
      rw [ht]
      simpa [φ] using hK_int hy
    obtain ⟨U_t, V_m, hU_t, _, h0U, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK_comp htube_open h0_sub
    obtain ⟨τ_x, hτ_x, hτ_sub⟩ := Metric.isOpen_iff.1 hU_t 0 (h0U rfl)
    refine ⟨e, K_x, L_x, τ_x / 2, he, hK_comp, hL_comp, hK_int, hL_sub, hx_int,
      half_pos hτ_x, fun t ht y hy ↦ ?_⟩
    have ht_ball : t ∈ ball (0 : ℝ) τ_x := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hUV (mk_mem_prod (hτ_sub ht_ball) (hKV hy))
  choose e_pt K_pt L_pt τ_pt he_pt hK_pt hL_pt hKL_pt hLe_pt hx_pt hτ_pt hstep_pt using hloc
  obtain ⟨F, hF_cov⟩ := hK_p.elim_finite_subcover (fun x ↦ interior (K_pt x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.2 ⟨x, hx_pt x⟩)
  let m := F.card
  let enum := F.equivFin
  let e_cov : Fin m → OpenPartialHomeomorph M H := fun a ↦ e_pt (enum.symm a).1
  let K_cov : Fin m → Set M := fun a ↦ K_pt (enum.symm a).1
  let L_cov : Fin m → Set M := fun a ↦ L_pt (enum.symm a).1
  let τ₀ : ℝ := if hm : 0 < m then
    Finset.univ.inf' (have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm; Finset.univ_nonempty)
      (fun a : Fin m ↦ τ_pt (enum.symm a).1)
    else 1
  have hτ₀_pos : 0 < τ₀ := by
    by_cases hm : 0 < m
    · simp only [τ₀, hm, ↓reduceDIte, Finset.lt_inf'_iff]
      intro a _; exact hτ_pt _
    · simp [τ₀, hm]
  have hτ₀_le : ∀ a : Fin m, τ₀ ≤ τ_pt (enum.symm a).1 := fun a ↦ by
    have hm : 0 < m := a.pos
    simp only [τ₀, hm, ↓reduceDIte]
    exact Finset.inf'_le _ (Finset.mem_univ a)
  obtain ⟨C_atlas, hC_atlas_pos, hC_atlas⟩ := exists_c1Close_atlas_const e_cov
    (fun a ↦ IsManifold.maximalAtlas_subset_of_le h2inf (he_pt _)) L_cov
    (fun a ↦ hL_pt _) (fun a ↦ hLe_pt _) Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub
  have hstep_cov :
      ∀ a : Fin m, ∀ t ∈ Icc (-τ₀) τ₀, ∀ y ∈ K_cov a,
        φ t y ∈ interior (L_cov a) :=
    fun a t ht y hy ↦
      hstep_pt _ t ⟨by linarith [ht.1, hτ₀_le a], by linarith [ht.2, hτ₀_le a]⟩ y hy
  have hB_a : ∀ a : Fin m, ∃ B₁ B₂ B₃ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
      (∀ t ∈ Icc (-τ₀) τ₀, ∀ z ∈ (e_cov a).extend I '' K_cov a,
        ‖fderiv ℝ (fun w : E' ↦
          (e_cov a).extend I (φ t ((e_cov a).extend I |>.symm w))) z‖ ≤ B₁ ∧
        ‖fderiv ℝ (fun w : E' ↦ (e_cov a).extend I (φ (-t) ((e_cov a).extend I |>.symm w)))
          ((e_cov a).extend I (φ t ((e_cov a).extend I |>.symm z)))‖ ≤ B₂) ∧
      (∀ z ∈ (e_cov a).extend I '' L_cov a,
        ‖chartVecField (e_cov a) f z‖ ≤ B₃) := fun a ↦
    flow_chart_deriv_bounds hf hfc (he_pt _) (hK_pt _) (hL_pt _) (hKL_pt _) (hLe_pt _)
      (hstep_cov a)
  choose B₁_a B₂_a B₃_a hB₁_nn hB₂_nn hB₃_nn hB₁₂_a hB₃_a using hB_a
  let B_φ : ℝ := ∑ a : Fin m, B₁_a a
  let B_φ_inv : ℝ := ∑ a : Fin m, B₂_a a
  let B_f : ℝ := ∑ a : Fin m, B₃_a a
  have hB_φ_nn : 0 ≤ B_φ := Finset.sum_nonneg fun a _ ↦ hB₁_nn a
  have hB_φ_inv_nn : 0 ≤ B_φ_inv := Finset.sum_nonneg fun a _ ↦ hB₂_nn a
  have hB_f_nn : 0 ≤ B_f := Finset.sum_nonneg fun a _ ↦ hB₃_nn a
  refine ⟨m, e_cov, K_cov, L_cov, τ₀, C_atlas, B_φ, B_φ_inv, B_f,
    fun a ↦ he_pt _, fun a ↦ hK_pt _, fun a ↦ hL_pt _, fun a ↦ hKL_pt _, fun a ↦ hLe_pt _,
    hτ₀_pos, hC_atlas_pos, hB_φ_nn, hB_φ_inv_nn, hB_f_nn, ?_, hstep_cov, ?_, ?_, hC_atlas⟩
  · intro x hx
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.1 (hF_cov hx)
    refine ⟨enum ⟨y, hyF⟩, ?_⟩
    simpa [K_cov] using hxy
  · intro a t ht z hz
    obtain ⟨h1, h2⟩ := hB₁₂_a a t ht z hz
    refine ⟨h1.trans (Finset.single_le_sum (fun b _ ↦ hB₁_nn b) (Finset.mem_univ a)),
      h2.trans (Finset.single_le_sum (fun b _ ↦ hB₂_nn b) (Finset.mem_univ a))⟩
  · intro a z hz
    exact (hB₃_a a z hz).trans (Finset.single_le_sum (fun b _ ↦ hB₃_nn b) (Finset.mem_univ a))

end FlowChartCover

end Dynamics.ClosingLemma
