/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.Foliation.Basic
public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.WithTopology
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Overlap
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Topology
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.WeakEmbeddedness
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.Foliation.Horizontal
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Topology

/-!
# Frobenius Leaf Manifolds, Weak Embeddedness, and Restricted Leaf Hessians

Maximal connected integral manifolds (Frobenius leaves) of smooth foliations on boundaryless
finite-dimensional manifolds, Hausdorffness and second countability (Poincaré–Volterra), weak
embeddedness and smooth lifts of tangent vector fields, pullback Riemannian leaf metrics,
restricted leaf Hessians at leafwise stationary points, and the Riemannian second-order strict
local maximum criterion.

## Main declarations

- `Riemannian.FoliationLeaf`, `Riemannian.foliationLeafBase`, `Riemannian.foliationLeafIncl`,
  `Riemannian.foliationLeafIncl_mk`, `Riemannian.foliationLeafIncl_base`,
  `Riemannian.foliationLeafIncl_injective`, `Riemannian.range_foliationLeafIncl`,
  `Riemannian.continuous_foliationLeafIncl`, `Riemannian.contMDiff_foliationLeafIncl`,
  `Riemannian.mfderiv_foliationLeafIncl_injective`, `Riemannian.isImmersion_foliationLeafIncl`,
  `Riemannian.isIntegralManifold_foliationLeafIncl`, `Riemannian.range_mfderiv_foliationLeafIncl`,
  `Riemannian.range_subset_foliationLeafIncl_of_horizontal`: smooth manifold structure,
  connectedness, Hausdorffness, second countability (Poincaré–Volterra), integral immersion, and
  maximality of Frobenius leaves.
- `Riemannian.exists_contMDiff_lift_foliationLeaf_of_horizontal`,
  `Riemannian.exists_contMDiff_lift_foliationLeaf`,
  `Riemannian.exists_contMDiff_factor_foliationLeaf`,
  `Riemannian.liftLeafVectorField`, `Riemannian.mfderiv_foliationLeafIncl_liftLeafVectorField`,
  `Riemannian.contMDiff_liftLeafVectorField`: weak embeddedness and smooth lifts of tangent
  vector fields.
- `Riemannian.foliationLeafMetric`, `Riemannian.mvfderiv_comp_foliationLeafIncl_eq_zero_iff`,
  `Riemannian.hessian_foliationLeaf_at_critical`,
  `Riemannian.exists_open_nhds_lt_of_hessian_neg_def`,
  `Riemannian.exists_open_nhds_lt_of_hessian_foliationLeaf_neg_def`: pullback leaf metric,
  restricted leaf Hessian, and Riemannian second-order strict local maximum criterion.
-/

public noncomputable section

open Bundle Function Filter Manifold Metric Module Set TopologicalSpace Topology VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Riemannian

universe u

section FoliationLeaf

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [tM : TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ}

/-- Smooth manifolds of class `C^∞` satisfy the `C^(∞ + 1)` regularity required by
`TauCeti.Foliation I ∞ M k`. -/
scoped instance instIsManifoldInftyAddOneFoliationLeaf : IsManifold I (∞ + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The **Frobenius leaf** (maximal connected integral manifold) of a smooth rank-`k` foliation `F`
passing through `x : M`, realized on the leaf point set `F.leaf x` and equipped with its intrinsic
`k`-dimensional smooth manifold topology and Euclidean chart atlas. -/
@[ext]
structure FoliationLeaf (F : TauCeti.Foliation I ∞ M k) (x : M) : Type u where
  /-- Construct a point of the Frobenius leaf from an ambient point lying in `F.leaf x`. -/
  mk ::
  /-- The underlying point in the ambient manifold `M`. -/
  val : M
  /-- Membership of the underlying point in the leaf `F.leaf x`. -/
  property : val ∈ F.leaf x

/-- The distinguished basepoint of `Riemannian.FoliationLeaf F x` lying over `x : M`. -/
def foliationLeafBase (F : TauCeti.Foliation I ∞ M k) (x : M) : FoliationLeaf F x :=
  ⟨x, F.mem_leaf_self x⟩

/-- The canonical inclusion from `Riemannian.FoliationLeaf F x` into the ambient manifold `M`. -/
def foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M) : FoliationLeaf F x → M :=
  FoliationLeaf.val

/-- Applying `foliationLeafIncl` to a leaf subtype constructor returns the underlying point. -/
theorem foliationLeafIncl_mk (F : TauCeti.Foliation I ∞ M k) (x : M) {y : M}
    (hy : y ∈ F.leaf x) :
    foliationLeafIncl F x ⟨y, hy⟩ = y := by
  rw [foliationLeafIncl]

/-- `foliationLeafIncl` maps `foliationLeafBase` to the basepoint `x`. -/
theorem foliationLeafIncl_base (F : TauCeti.Foliation I ∞ M k) (x : M) :
    foliationLeafIncl F x (foliationLeafBase F x) = x := by
  rw [foliationLeafIncl, foliationLeafBase]

@[simp]
theorem val_foliationLeafBase (F : TauCeti.Foliation I ∞ M k) (x : M) :
    (foliationLeafBase F x).val = x := by
  rw [foliationLeafBase]

@[simp]
theorem foliationLeafIncl_apply (F : TauCeti.Foliation I ∞ M k) (x : M)
    (p : FoliationLeaf F x) :
    foliationLeafIncl F x p = p.val := by
  rw [foliationLeafIncl]

/-- The leaf inclusion `Riemannian.foliationLeafIncl F x` is injective. -/
theorem foliationLeafIncl_injective (F : TauCeti.Foliation I ∞ M k) (x : M) :
    Injective (foliationLeafIncl F x) :=
  fun _ _ h ↦ FoliationLeaf.ext h

@[simp]
theorem range_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M) :
    range (foliationLeafIncl F x) = F.leaf x := by
  ext y
  exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- Maximality of the leaf: any connected `C^1` horizontal map passing through `F.leaf x`
has range contained in `F.leaf x = range (Riemannian.foliationLeafIncl F x)`. -/
theorem range_subset_foliationLeafIncl_of_horizontal (F : TauCeti.Foliation I ∞ M k) (x : M)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [PreconnectedSpace N]
    {g : N → M} (hg : ContMDiff J I 1 g)
    (hhor : TauCeti.IsHorizontalMap J F.distribution g) {y₀ : N} (hy₀ : g y₀ ∈ F.leaf x) :
    range g ⊆ range (foliationLeafIncl F x) := by
  rw [range_foliationLeafIncl, ← TauCeti.Foliation.leaf_eq_of_mem hy₀]
  exact F.range_subset_leaf_of_isHorizontalMap hhor hg y₀

end Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [tM : TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private theorem plaqueExists (F : TauCeti.Foliation I ∞ M k) (z : M) :
    ∃ (W : Submodule ℝ E) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E (⊤ : ℕ∞))
      (U : Opens W) (u : U) (f : U → M),
      finrank ℝ W = k ∧ z ∈ Φ.source ∧
        (∀ y ∈ Φ.source, (F.distribution y).map (mfderiv I 𝓘(ℝ, E) Φ y).toLinearMap = W) ∧
        f u = z ∧ range f ⊆ Φ.source ∧ IsEmbedding f ∧
        TauCeti.IsSliceChart Φ.toOpenPartialHomeomorph (range fun w : W ↦ Φ z + (w : E))
          (range f) ∧
        TauCeti.IsIntegralManifold 𝓘(ℝ, W) (⊤ : ℕ∞) F.distribution f := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact F.isInvolutiveDistribution.exists_isIntegralManifold (m := ⊤) (r := ∞) le_top le_rfl
    F.isContMDiffDistribution z

private def plaqueSubspace (F : TauCeti.Foliation I ∞ M k) (z : M) : Submodule ℝ E :=
  (plaqueExists F z).choose

private def plaqueChart (F : TauCeti.Foliation I ∞ M k) (z : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E (⊤ : ℕ∞) :=
  (plaqueExists F z).choose_spec.choose

private def plaqueSubOpens (F : TauCeti.Foliation I ∞ M k) (z : M) : Opens (plaqueSubspace F z) :=
  (plaqueExists F z).choose_spec.choose_spec.choose

private def plaqueSubBase (F : TauCeti.Foliation I ∞ M k) (z : M) : plaqueSubOpens F z :=
  (plaqueExists F z).choose_spec.choose_spec.choose_spec.choose

private def plaqueSubMap (F : TauCeti.Foliation I ∞ M k) (z : M) : plaqueSubOpens F z → M :=
  (plaqueExists F z).choose_spec.choose_spec.choose_spec.choose_spec.choose

private theorem plaqueSpec (F : TauCeti.Foliation I ∞ M k) (z : M) :
    finrank ℝ (plaqueSubspace F z) = k ∧ z ∈ (plaqueChart F z).source ∧
      (∀ y ∈ (plaqueChart F z).source,
        (F.distribution y).map (mfderiv I 𝓘(ℝ, E) (plaqueChart F z) y).toLinearMap =
          plaqueSubspace F z) ∧
      plaqueSubMap F z (plaqueSubBase F z) = z ∧
      range (plaqueSubMap F z) ⊆ (plaqueChart F z).source ∧
      IsEmbedding (plaqueSubMap F z) ∧
      TauCeti.IsSliceChart (plaqueChart F z).toOpenPartialHomeomorph
        (range fun w : plaqueSubspace F z ↦ plaqueChart F z z + (w : E))
        (range (plaqueSubMap F z)) ∧
      TauCeti.IsIntegralManifold 𝓘(ℝ, plaqueSubspace F z) (⊤ : ℕ∞) F.distribution
        (plaqueSubMap F z) :=
  (plaqueExists F z).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private def plaqueLinearEquiv (F : TauCeti.Foliation I ∞ M k) (z : M) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] plaqueSubspace F z :=
  (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin k)) (plaqueSubspace F z)
    (by simp [(plaqueSpec F z).1])).toContinuousLinearEquiv

private def plaqueOpens (F : TauCeti.Foliation I ∞ M k) (z : M) :
    Opens (EuclideanSpace ℝ (Fin k)) :=
  ⟨plaqueLinearEquiv F z ⁻¹' (plaqueSubOpens F z).1,
    (plaqueSubOpens F z).2.preimage (plaqueLinearEquiv F z).continuous⟩

private def plaqueDiffeomorph (F : TauCeti.Foliation I ∞ M k) (z : M) :
    plaqueOpens F z ≃ₘ^∞⟮𝓡 k, 𝓘(ℝ, plaqueSubspace F z)⟯ plaqueSubOpens F z where
  toFun v := ⟨plaqueLinearEquiv F z v.1, v.2⟩
  invFun u := ⟨(plaqueLinearEquiv F z).symm u.1, by simp [plaqueOpens]⟩
  left_inv v := Subtype.ext ((plaqueLinearEquiv F z).symm_apply_apply v.1)
  right_inv u := Subtype.ext ((plaqueLinearEquiv F z).apply_symm_apply u.1)
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (plaqueLinearEquiv F z).contDiff.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (plaqueLinearEquiv F z).symm.contDiff.contMDiff.comp contMDiff_subtype_val

private def plaqueMap (F : TauCeti.Foliation I ∞ M k) (z : M) : plaqueOpens F z → M :=
  plaqueSubMap F z ∘ plaqueDiffeomorph F z

private def plaqueBase (F : TauCeti.Foliation I ∞ M k) (z : M) : plaqueOpens F z :=
  (plaqueDiffeomorph F z).symm (plaqueSubBase F z)

private theorem plaqueMap_base (F : TauCeti.Foliation I ∞ M k) (z : M) :
    plaqueMap F z (plaqueBase F z) = z := by
  simp [plaqueMap, plaqueBase, (plaqueSpec F z).2.2.2.1]

private theorem isEmbedding_plaqueMap (F : TauCeti.Foliation I ∞ M k) (z : M) :
    IsEmbedding (plaqueMap F z) :=
  (plaqueSpec F z).2.2.2.2.2.1.comp (plaqueDiffeomorph F z).toHomeomorph.isEmbedding

private theorem range_plaqueMap (F : TauCeti.Foliation I ∞ M k) (z : M) :
    range (plaqueMap F z) = range (plaqueSubMap F z) := by
  rw [plaqueMap, range_comp, (EquivLike.surjective (plaqueDiffeomorph F z)).range_eq, image_univ]

private theorem isIntegralManifold_plaqueMap (F : TauCeti.Foliation I ∞ M k) (z : M) :
    TauCeti.IsIntegralManifold (𝓡 k) (⊤ : ℕ∞) F.distribution (plaqueMap F z) := by
  have hf := (plaqueSpec F z).2.2.2.2.2.2.2
  let d := plaqueDiffeomorph F z
  rw [TauCeti.isIntegralManifold_iff]
  refine ⟨⟨plaqueBase F z⟩, (hf.contMDiff.comp d.contMDiff).isImmersion_of_injective_mfderiv
    (by simp) fun v ↦ ?_, fun v ↦ ?_⟩
  · change Injective (mfderiv (𝓡 k) I (plaqueSubMap F z ∘ d) v)
    rw [mfderiv_comp v (hf.contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))]
    exact (hf.isImmersion.mfderiv_injective (by simp) (d v)).comp
      ((d.isLocalDiffeomorph v).isInvertible_mfderiv (by simp)).injective
  · change LinearMap.range (mfderiv (𝓡 k) I (plaqueSubMap F z ∘ d) v).toLinearMap =
      F.distribution (plaqueSubMap F z (d v))
    rw [d.range_mfderiv_comp_diffeomorph (by simp)]
    exact hf.range_mfderiv (d v)

@[instance_reducible]
private def leafTopology (F : TauCeti.Foliation I ∞ M k) : TopologicalSpace M :=
  ⨆ z : M, TopologicalSpace.coinduced (plaqueMap F z) inferInstance

private abbrev LeafSpace (F : TauCeti.Foliation I ∞ M k) : Type u :=
  WithTopology M (leafTopology F)

private theorem plaqueCover (F : TauCeti.Foliation I ∞ M k) (z : M) :
    ∃ i y, plaqueMap F i y = z :=
  ⟨z, plaqueBase F z, plaqueMap_base F z⟩

private theorem isOpenEmbedding_plaqueMap_leafSpace (F : TauCeti.Foliation I ∞ M k) (z : M) :
    IsOpenEmbedding (WithTopology.toTopology (leafTopology F) ∘ plaqueMap F z) := by
  let _ : TopologicalSpace M := tM
  exact TauCeti.isOpenEmbedding_integral_coinduced (isIntegralManifold_plaqueMap F) le_top le_rfl
    F.isInvolutiveDistribution F.isContMDiffDistribution
    (fun w ↦ (isEmbedding_plaqueMap F w).injective) z

@[instance_reducible]
private def instChartedSpaceLeafSpace (F : TauCeti.Foliation I ∞ M k) :
    ChartedSpace (EuclideanSpace ℝ (Fin k)) (LeafSpace F) :=
  let _ : TopologicalSpace M := tM
  TauCeti.chartedSpaceOfIntegralManifolds (isIntegralManifold_plaqueMap F) le_top le_rfl
    F.isInvolutiveDistribution F.isContMDiffDistribution
    (fun z ↦ (isEmbedding_plaqueMap F z).injective) (plaqueCover F)

private theorem isManifold_leafSpace (F : TauCeti.Foliation I ∞ M k) :
    let _ := instChartedSpaceLeafSpace F
    IsManifold (𝓡 k) ∞ (LeafSpace F) := by
  let _ : TopologicalSpace M := tM
  exact TauCeti.isManifold_chartedSpaceOfIntegralManifolds (isIntegralManifold_plaqueMap F)
    le_top le_rfl F.isInvolutiveDistribution F.isContMDiffDistribution
    (fun z ↦ (isEmbedding_plaqueMap F z).injective) (plaqueCover F)

private theorem isIntegralManifold_ofTopology_leafSpace (F : TauCeti.Foliation I ∞ M k)
    [Nonempty M] :
    let _ := instChartedSpaceLeafSpace F
    TauCeti.IsIntegralManifold (𝓡 k) (⊤ : ℕ∞) F.distribution
      (WithTopology.ofTopology : LeafSpace F → M) := by
  let _ : TopologicalSpace M := tM
  exact TauCeti.isIntegralManifold_ofTopology (isIntegralManifold_plaqueMap F) le_top le_rfl
    F.isInvolutiveDistribution F.isContMDiffDistribution
    (fun z ↦ (isEmbedding_plaqueMap F z).injective) (plaqueCover F)

private theorem continuous_ofTopology_leafSpace (F : TauCeti.Foliation I ∞ M k) :
    Continuous (WithTopology.ofTopology : LeafSpace F → M) := by
  let _ : TopologicalSpace M := tM
  rw [continuous_def]
  intro U hU
  rw [WithTopology.isOpen_iff, isOpen_iSup_iff]
  exact fun z ↦ hU.preimage (isEmbedding_plaqueMap F z).continuous

private theorem mem_range_plaqueMap_of_sub_mem (F : TauCeti.Foliation I ∞ M k) {z y : M}
    (hy : y ∈ (plaqueChart F z).source)
    (hsub : plaqueChart F z y - plaqueChart F z z ∈ plaqueSubspace F z) :
    y ∈ range (plaqueMap F z) := by
  rw [range_plaqueMap]
  exact ((plaqueSpec F z).2.2.2.2.2.2.1.mem_iff hy).mpr
    ⟨⟨plaqueChart F z y - plaqueChart F z z, hsub⟩, by simp⟩

private theorem continuousAt_toTopology_of_eventually_sub_mem (F : TauCeti.Foliation I ∞ M k)
    {X : Type*} [TopologicalSpace X] {g : X → M} {x₀ : X} (hg : ContinuousAt g x₀)
    (hev : ∀ᶠ x in 𝓝 x₀, g x ∈ (plaqueChart F (g x₀)).source ∧
      plaqueChart F (g x₀) (g x) - plaqueChart F (g x₀) (g x₀) ∈ plaqueSubspace F (g x₀)) :
    ContinuousAt (WithTopology.toTopology (leafTopology F) ∘ g) x₀ := by
  classical
  let _ : TopologicalSpace M := tM
  set z := g x₀
  have hmem : ∀ᶠ x in 𝓝 x₀, g x ∈ range (plaqueMap F z) :=
    hev.mono fun x hx ↦ mem_range_plaqueMap_of_sub_mem F hx.1 hx.2
  let ℓ : X → plaqueOpens F z := fun x ↦
    if h : g x ∈ range (plaqueMap F z) then h.choose else plaqueBase F z
  have hℓ_eq : plaqueMap F z ∘ ℓ =ᶠ[𝓝 x₀] g := hmem.mono fun x hx ↦ by
    dsimp only [Function.comp_apply, ℓ]; simp [hx, hx.choose_spec]
  have hℓ_cont : ContinuousAt ℓ x₀ :=
    (isEmbedding_plaqueMap F z).isInducing.continuousAt_iff.mpr (hg.congr hℓ_eq.symm)
  exact ((isOpenEmbedding_plaqueMap_leafSpace F z).continuous.continuousAt.comp hℓ_cont).congr
    (hℓ_eq.mono fun x hx ↦ congrArg (WithTopology.toTopology (leafTopology F)) hx)

private theorem connectedComponent_toTopology_eq_of_sameLeaf (F : TauCeti.Foliation I ∞ M k)
    {a b : M} (hab : F.SameLeaf a b) :
    connectedComponent (WithTopology.toTopology (leafTopology F) a) =
      connectedComponent (WithTopology.toTopology (leafTopology F) b) := by
  let _ : TopologicalSpace M := tM
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine TauCeti.Foliation.SameLeaf.induction_on hab (fun a b h ↦ ?_) (fun _ ↦ rfl)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  obtain ⟨γ, hγ, htan, rfl, rfl⟩ := F.joinedByTangentCurve_iff.mp h
  let γI : Icc (0 : ℝ) 1 → M := fun s ↦ γ s.1
  have hγI_cont : Continuous γI :=
    hγ.continuousOn.comp_continuous continuous_subtype_val Subtype.prop
  have hcont : Continuous (WithTopology.toTopology (leafTopology F) ∘ γI) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    set z := γI s₀
    let Φ := plaqueChart F z
    let W := plaqueSubspace F z
    have _ : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
    let q : E →L[ℝ] E ⧸ W := W.mkQL
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hγI_cont.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds (plaqueSpec F z).2.1))
    let aJ := max (0 : ℝ) (s₀.1 - δ / 2)
    let bJ := min (1 : ℝ) (s₀.1 + δ / 2)
    have haJbJ : aJ < bJ := by
      have hs0 := s₀.2.1; have hs1 := s₀.2.2
      simp only [aJ, bJ, lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hJ_sub : Icc aJ bJ ⊆ Icc 0 1 := fun u hu ↦
      ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
    have hJ_Φ : ∀ u ∈ Icc aJ bJ, γ u ∈ Φ.source := fun u hu ↦
      hball (show (⟨u, hJ_sub hu⟩ : Icc (0 : ℝ) 1) ∈ Metric.ball s₀ δ by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right _ _).trans hu.1],
          by linarith [hu.2.trans (min_le_right _ _)]⟩)
    have hderiv0 : ∀ u ∈ Icc aJ bJ, HasDerivWithinAt ((q ∘ Φ) ∘ γ) 0 (Icc aJ bJ) u := by
      intro u hu
      have hvel := (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin
        (hγ.mdifferentiableOn one_ne_zero u (hJ_sub hu))).mono hJ_sub
      have hΦu : MDifferentiableAt I 𝓘(ℝ, E) Φ (γ u) :=
        ((Φ.contMDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).mdifferentiableOn
          one_ne_zero _ (hJ_Φ u hu)).mdifferentiableAt (Φ.open_source.mem_nhds (hJ_Φ u hu))
      have h0 : q (mvfderiv I Φ (γ u)
          (TauCeti.Manifold.curveVelocityWithin I γ (Icc 0 1) u)) = 0 := by
        dsimp only [q]
        rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hmap := (plaqueSpec F z).2.2.1 (γ u) (hJ_Φ u hu)
        rw [← (F.distribution (γ u)).map_mvfderiv_eq_map_mfderiv (I := I) (x := γ u) Φ] at hmap
        dsimp only [W]
        rw [← hmap]
        exact Submodule.mem_map_of_mem (htan u (hJ_sub hu))
      simpa only [Function.comp_def, h0] using
        q.hasFDerivAt.comp_hasDerivWithinAt u
          (TauCeti.Manifold.hasDerivWithinAt_comp_curve hΦu hvel)
    have hconst : ∀ u ∈ Icc aJ bJ, (q ∘ Φ) (γ u) = (q ∘ Φ) (γ s₀.1) := fun u hu ↦
      (convex_Icc aJ bJ).is_const_of_fderivWithin_eq_zero
        (fun v hv ↦ (hderiv0 v hv).hasFDerivWithinAt.differentiableWithinAt)
        (fun v hv ↦ by
          simp [(hderiv0 v hv).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc haJbJ v hv)])
        hu ⟨max_le s₀.2.1 (by linarith), le_min s₀.2.2 (by linarith)⟩
    refine continuousAt_toTopology_of_eventually_sub_mem F hγI_cont.continuousAt ?_
    filter_upwards [Metric.ball_mem_nhds s₀ (half_pos hδ)] with s hs
    have hs_mem : s.1 ∈ Icc aJ bJ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
      exact ⟨max_le s.2.1 (by linarith), le_min s.2.2 (by linarith)⟩
    refine ⟨hJ_Φ s.1 hs_mem, (Submodule.Quotient.mk_eq_zero W).mp ?_⟩
    change q (Φ (γ s.1) - Φ z) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (hconst s.1 hs_mem)
  have _ : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  have hpre : IsPreconnected (range (WithTopology.toTopology (leafTopology F) ∘ γI)) :=
    image_univ ▸ (isPreconnected_univ.image _ hcont.continuousOn)
  exact connectedComponent_eq (hpre.subset_connectedComponent
    ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩ ⟨⟨1, zero_le_one, le_rfl⟩, rfl⟩)

private def leafSet (F : TauCeti.Foliation I ∞ M k) (x : M) : Set (LeafSpace F) :=
  WithTopology.ofTopology ⁻¹' F.leaf x

private theorem isOpen_leafSet (F : TauCeti.Foliation I ∞ M k) (x : M) :
    IsOpen (leafSet F x) := by
  let _ : TopologicalSpace M := tM
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  set z : M := WithTopology.ofTopology p
  have hz : z ∈ F.leaf x := hp
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (plaqueOpens F z).2 (plaqueBase F z) (plaqueBase F z).2
  let B : Opens (EuclideanSpace ℝ (Fin k)) := ⟨Metric.ball (plaqueBase F z).1 r, isOpen_ball⟩
  let inc : B → plaqueOpens F z := fun w ↦ ⟨w.1, hr_sub w.2⟩
  have hinc_cmd : ContMDiff (𝓡 k) (𝓡 k) ∞ inc :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
      (contMDiff_subtype_val : ContMDiff (𝓡 k) (𝓡 k) ∞ (Subtype.val : B → _))
  let g : B → M := plaqueMap F z ∘ inc
  have hg_cont : ContMDiff (𝓡 k) I (⊤ : ℕ∞) g :=
    (isIntegralManifold_plaqueMap F z).contMDiff.comp hinc_cmd
  have hg_hor : TauCeti.IsHorizontalMap (𝓡 k) F.distribution g := by
    rw [TauCeti.isHorizontalMap_iff]
    intro u v
    rw [mfderiv_comp_apply u
      ((isIntegralManifold_plaqueMap F z).contMDiff.mdifferentiableAt (by simp))
      ((hinc_cmd u).mdifferentiableAt (by simp))]
    change _ ∈ F.distribution (plaqueMap F z (inc u))
    rw [← (isIntegralManifold_plaqueMap F z).range_mfderiv (inc u)]
    exact LinearMap.mem_range_self _ _
  have _ : PreconnectedSpace B :=
    Subtype.preconnectedSpace (convex_ball (plaqueBase F z).1 r).isPreconnected
  let u₀ : B := ⟨(plaqueBase F z).1, mem_ball_self hr_pos⟩
  have hg_sub : range g ⊆ F.leaf x := by
    have hsub1 := F.range_subset_leaf_of_isHorizontalMap hg_hor
      (hg_cont.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) u₀
    have hgu₀ : g u₀ = z := plaqueMap_base F z
    rwa [hgu₀, TauCeti.Foliation.leaf_eq_of_mem hz] at hsub1
  let U : Set (LeafSpace F) :=
    (WithTopology.toTopology (leafTopology F) ∘ plaqueMap F z) ''
      (Subtype.val ⁻¹' Metric.ball (plaqueBase F z).1 r)
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hg_sub ⟨⟨w.1, hw⟩, rfl⟩
  · exact (isOpenEmbedding_plaqueMap_leafSpace F z).isOpenMap _
      (isOpen_ball.preimage continuous_subtype_val)
  · refine ⟨plaqueBase F z, mem_ball_self hr_pos, ?_⟩
    change WithTopology.toTopology (leafTopology F) (plaqueMap F z (plaqueBase F z)) = p
    rw [plaqueMap_base F z]

private theorem connectedComponent_leafSpace_eq (F : TauCeti.Foliation I ∞ M k) (x : M) :
    connectedComponent (WithTopology.toTopology (leafTopology F) x) = leafSet F x := by
  apply Subset.antisymm
  · have hclosed : IsClosed (leafSet F x) := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro p hp
      set z : M := WithTopology.ofTopology p
      refine ⟨leafSet F z, fun q hq hqx ↦ ?_, isOpen_leafSet F z, F.mem_leaf_self z⟩
      change WithTopology.ofTopology q ∈ F.leaf z at hq
      change WithTopology.ofTopology q ∈ F.leaf x at hqx
      exact hp (((F.leaf_eq_of_mem hq).symm.trans (F.leaf_eq_of_mem hqx)).subset
        (F.mem_leaf_self z))
    exact IsClopen.connectedComponent_subset ⟨hclosed, isOpen_leafSet F x⟩ (F.mem_leaf_self x)
  · intro p hp
    have hsame : F.SameLeaf x (WithTopology.ofTopology p) := TauCeti.Foliation.mem_leaf.mp hp
    rw [connectedComponent_toTopology_eq_of_sameLeaf F hsame]
    exact mem_connectedComponent

private def leafOpens (F : TauCeti.Foliation I ∞ M k) (x : M) : Opens (LeafSpace F) :=
  ⟨leafSet F x, isOpen_leafSet F x⟩

private def leafEquivOpens (F : TauCeti.Foliation I ∞ M k) (x : M) :
    FoliationLeaf F x ≃ leafOpens F x where
  toFun p := ⟨WithTopology.toTopology (leafTopology F) p.val, p.property⟩
  invFun p := ⟨WithTopology.ofTopology p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Intrinsic `k`-dimensional smooth manifold topology on `Riemannian.FoliationLeaf F x`. -/
@[instance_reducible]
def instTopologicalSpaceFoliationLeaf (F : TauCeti.Foliation I ∞ M k) (x : M) :
    TopologicalSpace (FoliationLeaf F x) :=
  TopologicalSpace.induced (leafEquivOpens F x) inferInstance

attribute [instance] instTopologicalSpaceFoliationLeaf

private def leafHomeomorphOpens (F : TauCeti.Foliation I ∞ M k) (x : M) :
    FoliationLeaf F x ≃ₜ leafOpens F x where
  toEquiv := leafEquivOpens F x
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Intrinsic Euclidean chart atlas on `Riemannian.FoliationLeaf F x`. -/
@[instance_reducible]
def instChartedSpaceFoliationLeaf (F : TauCeti.Foliation I ∞ M k) (x : M) :
    ChartedSpace (EuclideanSpace ℝ (Fin k)) (FoliationLeaf F x) :=
  let _ := instChartedSpaceLeafSpace F
  (leafHomeomorphOpens F x).pullbackChartedSpace

attribute [instance] instChartedSpaceFoliationLeaf

/-- `Riemannian.FoliationLeaf F x` is a smooth `k`-dimensional manifold without boundary. -/
instance instIsManifoldFoliationLeaf (F : TauCeti.Foliation I ∞ M k) (x : M) :
    IsManifold (𝓡 k) ∞ (FoliationLeaf F x) := by
  let := instChartedSpaceLeafSpace F
  have := isManifold_leafSpace F
  exact (leafHomeomorphOpens F x).pullback_isManifold (𝓡 k) ∞

instance instInhabitedFoliationLeaf (F : TauCeti.Foliation I ∞ M k) (x : M) :
    Inhabited (FoliationLeaf F x) :=
  ⟨foliationLeafBase F x⟩

/-- Every Frobenius leaf `Riemannian.FoliationLeaf F x` is connected. -/
instance instConnectedSpaceFoliationLeaf (F : TauCeti.Foliation I ∞ M k) (x : M) :
    ConnectedSpace (FoliationLeaf F x) := by
  have hset : IsPreconnected (leafSet F x) := by
    rw [← connectedComponent_leafSpace_eq F x]
    exact isPreconnected_connectedComponent
  have hpre_opens : IsPreconnected (univ : Set (leafOpens F x)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ]
    simpa [leafOpens] using hset
  have hpre_leaf : IsPreconnected (univ : Set (FoliationLeaf F x)) := by
    simpa using (leafHomeomorphOpens F x).symm.isPreconnected_image.mpr hpre_opens
  exact { toPreconnectedSpace := ⟨hpre_leaf⟩, toNonempty := ⟨foliationLeafBase F x⟩ }

private theorem continuous_foliationLeafIncl_aux (F : TauCeti.Foliation I ∞ M k) (x : M) :
    Continuous (foliationLeafIncl F x) := by
  have heq : foliationLeafIncl F x =
      (WithTopology.ofTopology : LeafSpace F → M) ∘ Subtype.val ∘ leafHomeomorphOpens F x := rfl
  rw [heq]
  exact (continuous_ofTopology_leafSpace F).comp
    (continuous_subtype_val.comp (leafHomeomorphOpens F x).continuous)

/-- The canonical leaf inclusion `Riemannian.foliationLeafIncl F x` is continuous. -/
theorem continuous_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M) :
    Continuous (foliationLeafIncl F x) :=
  continuous_foliationLeafIncl_aux F x

/-- If the ambient manifold `M` is Hausdorff, so is every Frobenius leaf. -/
instance instT2SpaceFoliationLeaf [T2Space M] (F : TauCeti.Foliation I ∞ M k) (x : M) :
    T2Space (FoliationLeaf F x) :=
  T2Space.of_injective_continuous (foliationLeafIncl_injective F x)
    (continuous_foliationLeafIncl F x)

/-- The canonical inclusion `Riemannian.foliationLeafIncl F x` is an integral manifold of `F`. -/
theorem isIntegralManifold_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M) :
    TauCeti.IsIntegralManifold (𝓡 k) (⊤ : ℕ∞) F.distribution (foliationLeafIncl F x) := by
  let _ : TopologicalSpace M := tM
  let := instChartedSpaceLeafSpace F
  have := isManifold_leafSpace F
  have : Nonempty M := ⟨x⟩
  have htop := isIntegralManifold_ofTopology_leafSpace F
  let d : FoliationLeaf F x ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ leafOpens F x :=
    (leafHomeomorphOpens F x).pullbackDiffeomorph (𝓡 k) ∞
  let e : FoliationLeaf F x → LeafSpace F := Subtype.val ∘ d
  have he_loc : IsLocalDiffeomorph (𝓡 k) (𝓡 k) (⊤ : ℕ∞) e := fun p ↦
    (d.isLocalDiffeomorph p).comp (𝓡 k) (LeafSpace F)
      (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓡 k) (n := ∞) (U := leafOpens F x) (d p))
  have hcomp : foliationLeafIncl F x = (WithTopology.ofTopology : LeafSpace F → M) ∘ e := by
    ext p
    dsimp only [e, d, Function.comp_apply, foliationLeafIncl]
    rw [Homeomorph.coe_pullbackDiffeomorph]
    rfl
  rw [TauCeti.isIntegralManifold_iff]
  refine ⟨⟨foliationLeafBase F x⟩, ?_, fun p ↦ ?_⟩
  · rw [hcomp]
    exact TauCeti.isImmersion_comp_isLocalDiffeomorph he_loc htop.isImmersion
  · rw [hcomp, (he_loc p).range_mfderiv_comp (by simp)]
    exact htop.range_mfderiv (e p)

/-- The canonical leaf inclusion `Riemannian.foliationLeafIncl F x` is `C^∞`. -/
theorem contMDiff_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M) :
    ContMDiff (𝓡 k) I ∞ (foliationLeafIncl F x) :=
  (isIntegralManifold_foliationLeafIncl F x).contMDiff

/-- The canonical leaf inclusion `Riemannian.foliationLeafIncl F x` is a `C^∞` immersion. -/
theorem isImmersion_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M) :
    Manifold.IsImmersion (𝓡 k) I ∞ (foliationLeafIncl F x) :=
  (isIntegralManifold_foliationLeafIncl F x).isImmersion

/-- The differential of `Riemannian.foliationLeafIncl F x` is injective at every leaf point. -/
theorem mfderiv_foliationLeafIncl_injective (F : TauCeti.Foliation I ∞ M k) (x : M)
    (p : FoliationLeaf F x) :
    Injective (mfderiv (𝓡 k) I (foliationLeafIncl F x) p) :=
  (isImmersion_foliationLeafIncl F x).mfderiv_injective (by simp) p

/-- The differential of `Riemannian.foliationLeafIncl F x` maps onto `F.distribution p.val`. -/
theorem range_mfderiv_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M)
    (p : FoliationLeaf F x) :
    LinearMap.range (mfderiv (𝓡 k) I (foliationLeafIncl F x) p).toLinearMap =
      F.distribution p.val :=
  (isIntegralManifold_foliationLeafIncl F x).range_mfderiv p

private theorem countable_pairwise_disjoint_isOpen {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] {ι : Type*} {U : ι → Set α}
    (hopen : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hdisj : Pairwise (Disjoint on U)) : Countable ι := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense α
  have hpick : ∀ i : ι, ∃ b : s, b.1 ∈ U i := fun i ↦
    let ⟨b, hbU, hbs⟩ := hs_dense.inter_open_nonempty (U i) (hopen i) (hne i)
    ⟨⟨b, hbs⟩, hbU⟩
  choose f hf using hpick
  have : Countable s := hs_count.to_subtype
  exact Injective.countable fun i j hij ↦ by
    by_contra hne_ij
    exact (hdisj hne_ij).le_bot ⟨(congrArg Subtype.val hij) ▸ hf i, hf j⟩

private theorem secondCountable_connectedComponent_flatPreimage
    (F : TauCeti.Foliation I ∞ M k) (x z : M) (p₀ : FoliationLeaf F x)
    (hp₀ : p₀.val ∈ (plaqueChart F z).source) :
    SecondCountableTopology
      (connectedComponentIn (foliationLeafIncl F x ⁻¹' (plaqueChart F z).source) p₀) := by
  let _ : TopologicalSpace M := tM
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let Φ := plaqueChart F z
  let W := plaqueSubspace F z
  have _ : LocallyPathConnectedSpace (FoliationLeaf F x) :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace (𝓡 k) (FoliationLeaf F x)
  have hC_open : IsOpen (connectedComponentIn (foliationLeafIncl F x ⁻¹' Φ.source) p₀) :=
    (Φ.open_source.preimage (continuous_foliationLeafIncl F x)).connectedComponentIn
  let CO : Opens (FoliationLeaf F x) := ⟨_, hC_open⟩
  have _ : PreconnectedSpace CO := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hC_sub : CO.1 ⊆ foliationLeafIncl F x ⁻¹' Φ.source := connectedComponentIn_subset _ _
  let f_inc : CO → M := foliationLeafIncl F x ∘ Subtype.val
  have hf_inc : ContMDiff (𝓡 k) I ∞ f_inc :=
    (contMDiff_foliationLeafIncl F x).comp contMDiff_subtype_val
  have hf_hor : TauCeti.IsHorizontalMap (𝓡 k) F.distribution f_inc := by
    rw [TauCeti.isHorizontalMap_iff]
    intro p v
    have hcomp : mfderiv (𝓡 k) I f_inc p v = mfderiv (𝓡 k) I (foliationLeafIncl F x) p.1
        (mfderiv (𝓡 k) (𝓡 k) Subtype.val p v) := by
      dsimp only [f_inc]
      exact mfderiv_comp_apply p ((contMDiff_foliationLeafIncl F x p.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)) v
    change mfderiv (𝓡 k) I f_inc p v ∈ F.distribution p.1.val
    rw [hcomp, ← range_mfderiv_foliationLeafIncl F x p.1]
    exact LinearMap.mem_range_self _ _
  have hDp : ∀ y ∈ Φ.source,
      (F.distribution y).map (mvfderiv I Φ y).toLinearMap ≤ W := fun y hy ↦ by
    rw [(F.distribution y).map_mvfderiv_eq_map_mfderiv (I := I) (x := y) Φ]
    exact ((plaqueSpec F z).2.2.1 y hy).le
  have hloc :
      IsLocallyConstant (fun p : CO ↦ (Submodule.Quotient.mk (Φ (f_inc p)) : E ⧸ W)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦
      (hf_hor.eventually_sub_mem (hf_inc.mdifferentiable (by simp)).mdifferentiableOn isOpen_univ
        ((Φ.contMDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).mdifferentiableOn one_ne_zero)
        Φ.open_source W.isClosed_of_finiteDimensional hDp (mem_univ p) (hC_sub p.2)).mono
        fun _ hq ↦ (Submodule.Quotient.eq W).mpr hq
  have hW_mem : ∀ p : CO, Φ (f_inc p) - Φ p₀.val ∈ W := fun p ↦
    (Submodule.Quotient.eq W).mp
      (hloc.apply_eq_of_preconnectedSpace p ⟨p₀, mem_connectedComponentIn hp₀⟩)
  obtain ⟨pW, hpW⟩ := Submodule.ClosedComplemented.of_finiteDimensional W
  let g : CO → W := fun p ↦ pW (Φ (f_inc p) - Φ p₀.val)
  have hg_eq : ∀ p : CO, (g p : E) = Φ (f_inc p) - Φ p₀.val := fun p ↦
    congrArg Subtype.val (hpW ⟨Φ (f_inc p) - Φ p₀.val, hW_mem p⟩)
  have hg_inj : Injective g := fun p₁ p₂ h ↦ Subtype.ext (foliationLeafIncl_injective F x
    (Φ.injOn (hC_sub p₁.2) (hC_sub p₂.2) (sub_left_inj.mp
      ((hg_eq p₁).symm.trans ((congrArg Subtype.val h).trans (hg_eq p₂))))))
  have hΦf : ContMDiff (𝓡 k) 𝓘(ℝ, E) ∞ (Φ ∘ f_inc) := fun p ↦
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hC_sub p.2))).comp p (hf_inc p)
  have hg_cmd : ContMDiff (𝓡 k) 𝓘(ℝ, W) ∞ g :=
    pW.contDiff.contMDiff.comp (hΦf.sub contMDiff_const)
  have hg_loc : IsLocalDiffeomorph (𝓡 k) 𝓘(ℝ, W) ∞ g := fun p ↦ by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hg_cmd.contMDiffOn isOpen_univ
      (mem_univ p) BoundarylessManifold.isInteriorPoint (by simp) (fun u₁ u₂ hu ↦ ?_)
      (by simp [W, (plaqueSpec F z).1])
    have hΦp : MDifferentiableAt I 𝓘(ℝ, E) Φ (f_inc p) :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hC_sub p.2))).mdifferentiableAt
        (by simp)
    have hf_p : MDifferentiableAt (𝓡 k) I f_inc p := (hf_inc p).mdifferentiableAt (by simp)
    have hfun : (fun q ↦ (g q : E)) = (fun z : E ↦ z - Φ p₀.val) ∘ Φ ∘ f_inc := funext hg_eq
    have hd1 (u : TangentSpace (𝓡 k) p) :
        mvfderiv (𝓡 k) (fun q ↦ (g q : E)) p u =
          W.subtypeL (mfderiv (𝓡 k) 𝓘(ℝ, W) g p u) := by
      change mvfderiv (𝓡 k) (W.subtypeL ∘ g) p u = _
      rw [mvfderiv_comp_apply (f := g) p W.subtypeL.differentiableAt.mdifferentiableAt
        ((hg_cmd p).mdifferentiableAt (by simp)) u, TauCeti.mvfderiv_eq_fderiv_apply,
        W.subtypeL.fderiv]
    have hd2 (u : TangentSpace (𝓡 k) p) :
        mvfderiv (𝓡 k) ((fun z : E ↦ z - Φ p₀.val) ∘ Φ ∘ f_inc) p u =
          mfderiv I 𝓘(ℝ, E) Φ (f_inc p) (mfderiv (𝓡 k) I f_inc p u) := by
      have hΦf_has : HasMFDerivAt (𝓡 k) 𝓘(ℝ, E) (Φ ∘ f_inc) p
          ((mfderiv I 𝓘(ℝ, E) Φ (f_inc p)).comp (mfderiv (𝓡 k) I f_inc p)) :=
        hΦp.hasMFDerivAt.comp p hf_p.hasMFDerivAt
      have hf1 : HasFDerivAt (fun z : E ↦ z - Φ p₀.val) (ContinuousLinearMap.id ℝ E)
          ((Φ ∘ f_inc) p) := (hasFDerivAt_id (Φ (f_inc p))).sub_const (Φ p₀.val)
      have hcomp := hf1.hasMFDerivAt.comp p hΦf_has
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact (congrArg (fun L ↦ L u) hcomp.mfderiv).trans rfl
    have hu' : mfderiv I 𝓘(ℝ, E) Φ (f_inc p) (mfderiv (𝓡 k) I f_inc p u₁) =
        mfderiv I 𝓘(ℝ, E) Φ (f_inc p) (mfderiv (𝓡 k) I f_inc p u₂) := by
      rw [← hd2 u₁, ← hd2 u₂, ← hfun, hd1 u₁, hd1 u₂, hu]
    have hΦ_inj :=
      ((Φ.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (hC_sub p.2)).isInvertible_mfderiv (by simp)).injective
    have hinc_inj : Injective (mfderiv (𝓡 k) I f_inc p) := by
      rw [show f_inc = foliationLeafIncl F x ∘ Subtype.val from rfl,
        mfderiv_comp p ((contMDiff_foliationLeafIncl F x p.1).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp))]
      exact (mfderiv_foliationLeafIncl_injective F x p.1).comp
        ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓡 k) (n := ∞) p).isInvertible_mfderiv
          (by simp)).injective
    exact hinc_inj (hΦ_inj hu')
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cmd.continuous hg_inj
    hg_loc.isOpenMap).isEmbedding.secondCountableTopology

/-- **Poincaré–Volterra theorem**: if the ambient manifold `M` is second countable, then every
Frobenius leaf `Riemannian.FoliationLeaf F x` is second countable. -/
instance instSecondCountableTopologyFoliationLeaf [SecondCountableTopology M]
    (F : TauCeti.Foliation I ∞ M k) (x : M) :
    SecondCountableTopology (FoliationLeaf F x) := by
  let _ : TopologicalSpace M := tM
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : M ↦ (plaqueChart F z).source) (fun z ↦ (plaqueChart F z).open_source)
  have hcovM : ⋃ z ∈ T, (plaqueChart F z).source = univ := by
    rw [hT_cov, eq_univ_iff_forall]
    exact fun y ↦ mem_iUnion.mpr ⟨y, (plaqueSpec F y).2.1⟩
  have : Countable T := hT_count.to_subtype
  have : LocallyPathConnectedSpace (FoliationLeaf F x) :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace (𝓡 k) (FoliationLeaf F x)
  let Comp (z : T) := { C : Set (FoliationLeaf F x) //
    ∃ p ∈ foliationLeafIncl F x ⁻¹' (plaqueChart F z.1).source,
      C = connectedComponentIn (foliationLeafIncl F x ⁻¹' (plaqueChart F z.1).source) p }
  let AllComp := Σ z : T, Comp z
  have hComp_open (c : AllComp) : IsOpen c.2.1 :=
    let ⟨_, _, hp⟩ := c.2.2
    hp ▸ ((plaqueChart F c.1.1).open_source.preimage
      (continuous_foliationLeafIncl F x)).connectedComponentIn
  have hComp_sc (c : AllComp) : SecondCountableTopology c.2.1 :=
    let ⟨p, hp, hceq⟩ := c.2.2
    hceq ▸ secondCountable_connectedComponent_flatPreimage F x c.1.1 p hp
  have hAdj_count (c : AllComp) : { d : AllComp | (c.2.1 ∩ d.2.1).Nonempty }.Countable := by
    have := hComp_sc c
    have hlayer (z : T) : { d : Comp z | (c.2.1 ∩ d.1).Nonempty }.Countable := by
      let Dz := { d : Comp z // (c.2.1 ∩ d.1).Nonempty }
      refine Set.countable_coe_iff.mp (countable_pairwise_disjoint_isOpen
        (U := fun d : Dz ↦ Subtype.val ⁻¹' d.1.1)
        (fun d ↦ (hComp_open ⟨z, d.1⟩).preimage continuous_subtype_val)
        (fun d ↦ let ⟨q, hqc, hqd⟩ := d.2; ⟨⟨q, hqc⟩, hqd⟩) fun d₁ d₂ hne ↦ ?_)
      rw [Function.onFun, Set.disjoint_iff]
      rintro ⟨q, _⟩ ⟨hq₁, hq₂⟩
      apply hne
      obtain ⟨p₁, _, h1⟩ := d₁.1.2
      obtain ⟨p₂, _, h2⟩ := d₂.1.2
      exact Subtype.ext (Subtype.ext (h1 ▸ h2 ▸
        (connectedComponentIn_eq (by change q ∈ d₁.1.1 at hq₁; rwa [h1] at hq₁)).trans
          (connectedComponentIn_eq (by change q ∈ d₂.1.1 at hq₂; rwa [h2] at hq₂)).symm))
    have hunion : { d : AllComp | (c.2.1 ∩ d.2.1).Nonempty } =
        ⋃ z : T, Sigma.mk z '' { d : Comp z | (c.2.1 ∩ d.1).Nonempty } := by
      ext ⟨z, d⟩
      refine ⟨fun h ↦ mem_iUnion.mpr ⟨z, ⟨d, h, rfl⟩⟩, fun h ↦ ?_⟩
      obtain ⟨_, ⟨d', hd', h'⟩⟩ := mem_iUnion.mp h
      cases h'
      exact hd'
    exact hunion ▸ countable_iUnion fun z ↦ (hlayer z).image (Sigma.mk z)
  obtain ⟨z₀, hz₀T, _⟩ := mem_iUnion₂.mp (hcovM ▸ mem_univ x : x ∈ _)
  let c₀ : AllComp := ⟨⟨z₀, hz₀T⟩,
    ⟨connectedComponentIn (foliationLeafIncl F x ⁻¹' (plaqueChart F z₀).source)
      (foliationLeafBase F x), ⟨foliationLeafBase F x, by simpa, rfl⟩⟩⟩
  let Reach : ℕ → Set AllComp :=
    Nat.rec {c₀} (fun _ S ↦ S ∪ ⋃ c ∈ S, { d | (c.2.1 ∩ d.2.1).Nonempty })
  have hReach_count (n : ℕ) : (Reach n).Countable := by
    induction n with
    | zero => exact countable_singleton c₀
    | succ n ih => exact ih.union (ih.biUnion fun c _ ↦ hAdj_count c)
  let AllReach : Set AllComp := ⋃ n, Reach n
  let V : Set (FoliationLeaf F x) := ⋃ c ∈ AllReach, c.2.1
  let W_comp : Set (FoliationLeaf F x) := ⋃ c ∈ AllReachᶜ, c.2.1
  have hVW_cov : V ∪ W_comp = univ := eq_univ_iff_forall.mpr fun p ↦ by
    obtain ⟨z, hzT, hpz⟩ := mem_iUnion₂.mp (hcovM ▸ mem_univ p.val : p.val ∈ _)
    let cp : AllComp := ⟨⟨z, hzT⟩,
      ⟨connectedComponentIn (foliationLeafIncl F x ⁻¹' (plaqueChart F z).source) p, ⟨p, hpz, rfl⟩⟩⟩
    by_cases hcp : cp ∈ AllReach
    · exact Or.inl (mem_iUnion₂.mpr ⟨cp, hcp, mem_connectedComponentIn hpz⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨cp, hcp, mem_connectedComponentIn hpz⟩)
  have hVW_disj : Disjoint V W_comp := Set.disjoint_iff.mpr fun p ⟨hpV, hpW⟩ ↦ by
    obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp hpV
    obtain ⟨d, hd, hpd⟩ := mem_iUnion₂.mp hpW
    obtain ⟨n, hn⟩ := mem_iUnion.mp hc
    exact hd (mem_iUnion.mpr ⟨n + 1, Or.inr (mem_iUnion₂.mpr ⟨c, hn, ⟨p, hpc, hpd⟩⟩)⟩)
  have hV_univ : V = univ := by
    rcases (isPreconnected_univ : IsPreconnected (univ : Set (FoliationLeaf F x))).subset_or_subset
      (isOpen_biUnion fun c _ ↦ hComp_open c) (isOpen_biUnion fun c _ ↦ hComp_open c)
      hVW_disj (by rw [hVW_cov]) with h1 | h2
    · exact eq_univ_iff_forall.mpr fun p ↦ h1 (mem_univ p)
    · exact False.elim (hVW_disj.le_bot ⟨mem_iUnion₂.mpr ⟨c₀, mem_iUnion.mpr ⟨0, mem_singleton c₀⟩,
        mem_connectedComponentIn (by simpa)⟩, h2 (mem_univ _)⟩)
  have : Countable AllReach := (countable_iUnion hReach_count).to_subtype
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun c : AllReach ↦ c.1.2.1) (fun c ↦ hComp_open c.1)
    (by simpa [V, iUnion_subtype] using hV_univ)

/-! ### Weak embeddedness and smooth lifts of tangent vector fields -/

/-- Weak embeddedness of `Riemannian.FoliationLeaf F x` for horizontal maps, without requiring
second countability of the ambient manifold `M`. -/
theorem exists_contMDiff_lift_foliationLeaf_of_horizontal (F : TauCeti.Foliation I ∞ M k) (x : M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Type*} [TopologicalSpace A] {K : ModelWithCorners ℝ V A}
    {P : Type*} [TopologicalSpace P] [ChartedSpace A P]
    {m : ℕ∞ω} (hm : 1 ≤ m) (hm_le : m ≤ ∞) [IsManifold K 1 P]
    {g : P → M} (hg : ContMDiff K I m g)
    (hhor : TauCeti.IsHorizontalMap K F.distribution g)
    (hr : range g ⊆ F.leaf x) :
    ∃ h : P → FoliationLeaf F x,
      ContMDiff K (𝓡 k) m h ∧ foliationLeafIncl F x ∘ h = g := by
  let _ : TopologicalSpace M := tM
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hm0 : m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hm)
  let h : P → FoliationLeaf F x := fun y ↦ ⟨g y, hr ⟨y, rfl⟩⟩
  have hcomp : foliationLeafIncl F x ∘ h = g := rfl
  have hc : Continuous h := by
    have htop : Continuous (WithTopology.toTopology (leafTopology F) ∘ g) := by
      rw [continuous_iff_continuousAt]
      intro y₀
      let Φ := plaqueChart F (g y₀)
      let W := plaqueSubspace F (g y₀)
      have hDp : ∀ z ∈ Φ.source,
          (F.distribution z).map (mvfderiv I Φ z).toLinearMap ≤ W := fun z hz ↦ by
        rw [(F.distribution z).map_mvfderiv_eq_map_mfderiv (I := I) (x := z) Φ]
        exact ((plaqueSpec F (g y₀)).2.2.1 z hz).le
      have hsub := hhor.eventually_sub_mem (hg.mdifferentiable hm0).mdifferentiableOn isOpen_univ
        ((Φ.contMDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).mdifferentiableOn one_ne_zero)
        Φ.open_source W.isClosed_of_finiteDimensional hDp (mem_univ y₀)
        (plaqueSpec F (g y₀)).2.1
      have hsrc : ∀ᶠ y in 𝓝 y₀, g y ∈ Φ.source :=
        hg.continuous.continuousAt.preimage_mem_nhds
          (Φ.open_source.mem_nhds (plaqueSpec F (g y₀)).2.1)
      exact continuousAt_toTopology_of_eventually_sub_mem F hg.continuous.continuousAt
        (hsrc.and hsub)
    have heq : (WithTopology.toTopology (leafTopology F) ∘ g) =
        Subtype.val ∘ leafHomeomorphOpens F x ∘ h := rfl
    exact (leafHomeomorphOpens F x).isEmbedding.continuous_iff.mpr
      (Topology.IsEmbedding.subtypeVal.continuous_iff.mpr (heq ▸ htop))
  have : IsManifold (𝓡 k) m (FoliationLeaf F x) := IsManifold.of_le hm_le
  have : IsManifold I m M := IsManifold.of_le hm_le
  have himm : Manifold.IsImmersion (𝓡 k) I m (foliationLeafIncl F x) :=
    ((contMDiff_foliationLeafIncl F x).of_le hm_le).isImmersion_of_injective_mfderiv hm
      (mfderiv_foliationLeafIncl_injective F x)
  exact ⟨h, (ContMDiff.iff_comp_isImmersion himm).mpr ⟨hc, hcomp.symm ▸ hg⟩, hcomp⟩

/-- Weak embeddedness of `Riemannian.FoliationLeaf F x` on second-countable ambient manifolds:
every `C^m` map (`1 ≤ m ≤ ∞`) into `F.leaf x` factors smoothly through `FoliationLeaf F x`. -/
theorem exists_contMDiff_lift_foliationLeaf [SecondCountableTopology M]
    (F : TauCeti.Foliation I ∞ M k) (x : M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Type*} [TopologicalSpace A] {K : ModelWithCorners ℝ V A}
    {P : Type*} [TopologicalSpace P] [ChartedSpace A P]
    {m : ℕ∞ω} (hm : 1 ≤ m) (hm_le : m ≤ ∞)
    {g : P → M} (hg : ContMDiff K I m g) (hr : range g ⊆ F.leaf x) :
    ∃ h : P → FoliationLeaf F x,
      ContMDiff K (𝓡 k) m h ∧ foliationLeafIncl F x ∘ h = g := by
  let _ : TopologicalSpace M := tM
  cases m with
  | top => exact absurd hm_le (by simp)
  | coe m₀ =>
    have hm₀ : 1 ≤ m₀ := by exact_mod_cast hm
    have hm₀_inf : (m₀ : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have : IsManifold (𝓡 k) m₀ (FoliationLeaf F x) := IsManifold.of_le (n := ∞) hm₀_inf
    have : IsManifold I m₀ M := IsManifold.of_le (n := ∞) hm₀_inf
    have him : TauCeti.IsIntegralManifold (𝓡 k) m₀ F.distribution (foliationLeafIncl F x) := by
      rw [TauCeti.isIntegralManifold_iff]
      refine ⟨⟨foliationLeafBase F x⟩, ?_, fun p ↦ range_mfderiv_foliationLeafIncl F x p⟩
      exact ((contMDiff_foliationLeafIncl F x).of_le hm₀_inf).isImmersion_of_injective_mfderiv
        (by exact_mod_cast hm₀) (mfderiv_foliationLeafIncl_injective F x)
    have hmn : (m₀ : ℕ∞ω) + 1 ≤ ∞ := by cases m₀ <;> simp
    exact him.exists_contMDiff_factor hm₀ (foliationLeafIncl_injective F x) hmn
      F.isInvolutiveDistribution (F.isContMDiffDistribution.of_le hm₀_inf) le_rfl hg
      (by rwa [range_foliationLeafIncl])

/-- Any map `h : P → FoliationLeaf F x` whose ambient composition `foliationLeafIncl F x ∘ h`
is `C^m` (`1 ≤ m ≤ ∞`) is itself `C^m` into `FoliationLeaf F x`. -/
theorem exists_contMDiff_factor_foliationLeaf [SecondCountableTopology M]
    (F : TauCeti.Foliation I ∞ M k) (x : M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Type*} [TopologicalSpace A] {K : ModelWithCorners ℝ V A}
    {P : Type*} [TopologicalSpace P] [ChartedSpace A P]
    {m : ℕ∞ω} (hm : 1 ≤ m) (hm_le : m ≤ ∞) {h : P → FoliationLeaf F x}
    (hg : ContMDiff K I m (foliationLeafIncl F x ∘ h)) :
    ContMDiff K (𝓡 k) m h := by
  obtain ⟨h', hh', heq⟩ := exists_contMDiff_lift_foliationLeaf F x hm hm_le hg
    (by rintro _ ⟨p, rfl⟩; exact (h p).property)
  rwa [show h = h' from funext fun p ↦ foliationLeafIncl_injective F x (congrFun heq p).symm]

private theorem mem_range_mfderiv_foliationLeafIncl (F : TauCeti.Foliation I ∞ M k) (x : M)
    (X : Π y : M, TangentSpace I y) (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y)
    (p : FoliationLeaf F x) :
    X p.val ∈ LinearMap.range (mfderiv (𝓡 k) I (foliationLeafIncl F x) p).toLinearMap := by
  rw [range_mfderiv_foliationLeafIncl]
  exact hX_mem p.val p.property

/-- Lift a tangent vector field `X` on `M` that is tangent to `F.distribution` along `F.leaf x`
to the unique tangent vector field on `Riemannian.FoliationLeaf F x` pushing forward to `X`. -/
def liftLeafVectorField (F : TauCeti.Foliation I ∞ M k) (x : M)
    (X : Π y : M, TangentSpace I y) (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y)
    (p : FoliationLeaf F x) : TangentSpace (𝓡 k) p :=
  (mem_range_mfderiv_foliationLeafIncl F x X hX_mem p).choose

@[simp]
theorem mfderiv_foliationLeafIncl_liftLeafVectorField (F : TauCeti.Foliation I ∞ M k) (x : M)
    (X : Π y : M, TangentSpace I y) (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y)
    (p : FoliationLeaf F x) :
    mfderiv (𝓡 k) I (foliationLeafIncl F x) p (liftLeafVectorField F x X hX_mem p) = X p.val :=
  (mem_range_mfderiv_foliationLeafIncl F x X hX_mem p).choose_spec

/-- Uniqueness characterization for `Riemannian.liftLeafVectorField`. -/
theorem liftLeafVectorField_eq_iff (F : TauCeti.Foliation I ∞ M k) (x : M)
    (X : Π y : M, TangentSpace I y) (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y)
    (p : FoliationLeaf F x) (v : TangentSpace (𝓡 k) p) :
    liftLeafVectorField F x X hX_mem p = v ↔
      mfderiv (𝓡 k) I (foliationLeafIncl F x) p v = X p.val :=
  ⟨fun h ↦ h ▸ mfderiv_foliationLeafIncl_liftLeafVectorField F x X hX_mem p,
   fun h ↦ mfderiv_foliationLeafIncl_injective F x p
     ((mfderiv_foliationLeafIncl_liftLeafVectorField F x X hX_mem p).trans h.symm)⟩

/-- Smoothness of `Riemannian.liftLeafVectorField`: a `C^m` ambient vector field (`m ≤ ∞`)
tangent to `F.leaf x` lifts to a `C^m` vector field on `Riemannian.FoliationLeaf F x`. -/
theorem contMDiff_liftLeafVectorField (F : TauCeti.Foliation I ∞ M k) (x : M)
    (X : Π y : M, TangentSpace I y) (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y)
    {m : ℕ∞ω} (hm_le : m ≤ ∞) (hX : ContMDiff I I.tangent m (T% X)) :
    ContMDiff (𝓡 k) (𝓡 k).tangent m (T% (liftLeafVectorField F x X hX_mem)) := by
  let _ : TopologicalSpace M := tM
  intro p₀
  let z := p₀.val
  let Φ := plaqueChart F z
  have hz : z ∈ Φ.source := (plaqueSpec F z).2.1
  let g : FoliationLeaf F x → E := Φ ∘ foliationLeafIncl F x
  have hg : ContMDiffAt (𝓡 k) 𝓘(ℝ, E) ∞ g p₀ :=
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).comp p₀
      (contMDiff_foliationLeafIncl F x p₀)
  have hm1 : m + 1 ≤ ∞ := by
    cases m with
    | top => exact absurd hm_le (by simp)
    | coe m₀ => exact WithTop.coe_le_coe.mpr (by simp)
  let A : FoliationLeaf F x → EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    inTangentCoordinates (𝓡 k) 𝓘(ℝ, E) id g (mfderiv (𝓡 k) 𝓘(ℝ, E) g) p₀
  have hA : ContMDiffAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] E) m A p₀ :=
    hg.mfderiv_const hm1
  have hA₀_eq : A p₀ = mfderiv (𝓡 k) 𝓘(ℝ, E) g p₀ := by ext w; simp [A, inTangentCoordinates]
  have hA₀_inj : Injective (A p₀) := by
    rw [hA₀_eq, show g = Φ ∘ foliationLeafIncl F x from rfl,
      mfderiv_comp p₀
        ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
        ((contMDiff_foliationLeafIncl F x p₀).mdifferentiableAt (by simp))]
    exact ((Φ.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ hz).isInvertible_mfderiv (by simp)).injective.comp
      (mfderiv_foliationLeafIncl_injective F x p₀)
  have hA₀_left : (A p₀).HasLeftInverse := by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (A p₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr hA₀_inj)
    exact ⟨L.toContinuousLinearMap, fun w ↦ by simpa using congrArg (· w) hL⟩
  let eL := trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) p₀
  let v : FoliationLeaf F x → EuclideanSpace ℝ (Fin k) := fun p ↦
    (eL ⟨p, liftLeafVectorField F x X hX_mem p⟩).2
  have hΦX : ContMDiffAt (𝓡 k) 𝓘(ℝ, E) m (fun p ↦ mvfderiv I Φ p.val (X p.val)) p₀ :=
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).mvfderiv (hX z) hm1).comp p₀
      ((contMDiff_foliationLeafIncl F x p₀).of_le hm_le)
  have hev : (fun p ↦ A p (v p)) =ᶠ[𝓝 p₀] (fun p ↦ mvfderiv I Φ p.val (X p.val)) := by
    filter_upwards [(continuous_foliationLeafIncl F x).continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds hz),
      (chartAt (EuclideanSpace ℝ (Fin k)) p₀).open_source.mem_nhds (mem_chart_source _ _)]
      with p hpΦ hpc
    have hp_base : p ∈ eL.baseSet := by
      simpa [eL, TangentBundle.trivializationAt_baseSet] using hpc
    have hsymm : eL.symmL ℝ p (v p) = liftLeafVectorField F x X hX_mem p := by
      dsimp only [v]
      rw [← eL.continuousLinearMapAt_apply_of_mem (R := ℝ) hp_base,
        eL.symmL_continuousLinearMapAt hp_base]
    have hA_p : A p (v p) = mfderiv (𝓡 k) 𝓘(ℝ, E) g p (liftLeafVectorField F x X hX_mem p) := by
      dsimp only [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, id_eq]
      rw [hsymm]
      change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g p₀)).continuousLinearMapAt ℝ (g p)
        (mfderiv (𝓡 k) 𝓘(ℝ, E) g p (liftLeafVectorField F x X hX_mem p)) = _
      have hid : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g p₀)).continuousLinearMapAt ℝ (g p) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (g p)) := by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt
          (by simp : g p ∈ (chartAt E (g p₀)).source)]
        ext w
        simp
      exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) (g p) →L[ℝ] E ↦
        L (mfderiv (𝓡 k) 𝓘(ℝ, E) g p (liftLeafVectorField F x X hX_mem p))) hid
    rw [hA_p, show g = Φ ∘ foliationLeafIncl F x from rfl,
      mfderiv_comp_apply p
        ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hpΦ)).mdifferentiableAt (by simp))
        ((contMDiff_foliationLeafIncl F x p).mdifferentiableAt (by simp)),
      mfderiv_foliationLeafIncl_liftLeafVectorField, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  exact (Bundle.contMDiffAt_section_iff p₀).mpr
    ((hΦX.congr_of_eventuallyEq hev).of_clm_apply hA hA₀_left)

/-! ### Pullback leaf metric, restricted Hessian, and second-order strict maximum -/

/-- The pullback Riemannian metric on `Riemannian.FoliationLeaf F x` induced by an ambient
smooth Riemannian metric `g`. -/
def foliationLeafMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
    (F : TauCeti.Foliation I ∞ M k) (x : M) :
    ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : FoliationLeaf F x ↦ TangentSpace (𝓡 k) p) :=
  g.pullback (foliationLeafIncl F x) (by simpa using contMDiff_foliationLeafIncl F x)
    (mfderiv_foliationLeafIncl_injective F x)

@[simp]
theorem foliationLeafMetric_inner
    (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
    (F : TauCeti.Foliation I ∞ M k) (x : M) (p : FoliationLeaf F x)
    (v w : TangentSpace (𝓡 k) p) :
    (foliationLeafMetric g F x).inner p v w =
      g.inner p.val (mfderiv (𝓡 k) I (foliationLeafIncl F x) p v)
        (mfderiv (𝓡 k) I (foliationLeafIncl F x) p w) :=
  g.pullback_inner (foliationLeafIncl F x) _ _ p v w

/-- A differentiable ambient function `J` is critical for `J ∘ foliationLeafIncl F x` at `p`
if and only if `mvfderiv I J p.val` vanishes on `F.distribution p.val`. -/
theorem mvfderiv_comp_foliationLeafIncl_eq_zero_iff (F : TauCeti.Foliation I ∞ M k) (x : M)
    {J : M → ℝ} {p : FoliationLeaf F x} (hJ : MDifferentiableAt I 𝓘(ℝ) J p.val) :
    mvfderiv (𝓡 k) (J ∘ foliationLeafIncl F x) p = 0 ↔
      ∀ v ∈ F.distribution p.val, mvfderiv I J p.val v = 0 := by
  have hcomp (w : TangentSpace (𝓡 k) p) :
      mvfderiv (𝓡 k) (J ∘ foliationLeafIncl F x) p w =
        mvfderiv I J p.val (mfderiv (𝓡 k) I (foliationLeafIncl F x) p w) :=
    mvfderiv_comp_apply p hJ ((contMDiff_foliationLeafIncl F x p).mdifferentiableAt (by simp)) w
  rw [ContinuousLinearMap.ext_iff]
  simp only [zero_apply, hcomp]
  refine ⟨fun h v hv ↦ ?_, fun h w ↦ ?_⟩
  · rw [← range_mfderiv_foliationLeafIncl F x p] at hv
    obtain ⟨w, rfl⟩ := hv
    exact h w
  · have hw := LinearMap.mem_range_self (mfderiv (𝓡 k) I (foliationLeafIncl F x) p).toLinearMap w
    rw [range_mfderiv_foliationLeafIncl F x p] at hw
    exact h _ hw

/-- **Restricted leaf Hessian at a leafwise critical point**: at a point `p` where `J` is
stationary along `F.distribution p.val`, the Riemannian Hessian of `J ∘ foliationLeafIncl F x` for
the pullback leaf metric on smooth leafwise vector fields `X, Y` equals `X(Y(J))(p)`. -/
theorem hessian_foliationLeaf_at_critical
    (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
    (F : TauCeti.Foliation I ∞ M k) (x : M) {J : M → ℝ} (hJ : ContMDiff I 𝓘(ℝ) 2 J)
    {p : FoliationLeaf F x} (hcrit : ∀ v ∈ F.distribution p.val, mvfderiv I J p.val v = 0)
    {X Y : Π y : M, TangentSpace I y}
    (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y)
    (hY_mem : ∀ y ∈ F.leaf x, Y y ∈ F.distribution y)
    (hY : ContMDiff I I.tangent 1 (T% Y)) :
    let gL := foliationLeafMetric g F x
    have _ : IsManifold (𝓡 k) 2 (TauCeti.WithMetric gL) := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle (𝓡 k) 1 (EuclideanSpace ℝ (Fin k))
        (fun q : TauCeti.WithMetric gL ↦ TangentSpace (𝓡 k) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    TauCeti.Manifold.hessian (𝓡 k)
      (J ∘ foliationLeafIncl F x ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric gL p)
      (mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p
        (liftLeafVectorField F x X hX_mem p))
      (mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p
        (liftLeafVectorField F x Y hY_mem p)) =
      mvfderiv I (fun y ↦ mvfderiv I J y (Y y)) p.val (X p.val) := by
  intro gL _ _
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 k) 2 (FoliationLeaf F x) := IsManifold.of_le (n := ∞) (by simp)
  let X_L := liftLeafVectorField F x X hX_mem
  let Y_L := liftLeafVectorField F x Y hY_mem
  let V_wm : Π q : TauCeti.WithMetric gL, TangentSpace (𝓡 k) q := fun q ↦
    mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) q.ofWithMetric (X_L q.ofWithMetric)
  let W_wm : Π q : TauCeti.WithMetric gL, TangentSpace (𝓡 k) q := fun q ↦
    mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) q.ofWithMetric (Y_L q.ofWithMetric)
  have hY_L : ContMDiff (𝓡 k) (𝓡 k).tangent 1 (T% Y_L) :=
    contMDiff_liftLeafVectorField F x Y hY_mem (by simp) hY
  have hW_wm : MDifferentiableAt (𝓡 k) (𝓡 k).tangent (T% W_wm)
      (TauCeti.WithMetric.toWithMetric gL p) := by
    have hsec : (fun q : TauCeti.WithMetric gL ↦ (⟨q, W_wm q⟩ : TangentBundle (𝓡 k) _)) =
        tangentMap (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) ∘
          (fun r ↦ (⟨r, Y_L r⟩ : TangentBundle (𝓡 k) _)) ∘ TauCeti.WithMetric.ofWithMetric := by
      ext q <;> rfl
    rw [hsec]
    have htm : ContMDiff (𝓡 k).tangent (𝓡 k).tangent 1
        (tangentMap (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL)) := fun z ↦
      (TauCeti.WithMetric.contMDiff_toWithMetric (g := gL) (k := ∞) z.1).contMDiffAt_tangentMap
        (m := 1) (by simp)
    exact ((htm _).mdifferentiableAt one_ne_zero).comp _
      (((hY_L _).mdifferentiableAt one_ne_zero).comp _
        ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := gL) (k := ∞) _).mdifferentiableAt
          (by simp)))
  have hfL : ContMDiffAt (𝓡 k) 𝓘(ℝ) 2
      (J ∘ foliationLeafIncl F x ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric gL p) :=
    ((hJ (TauCeti.WithMetric.toWithMetric gL p).ofWithMetric.val).comp _
      ((contMDiff_foliationLeafIncl F x _).of_le (by simp))).comp _
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := gL) (k := ∞) _).of_le (by simp))
  have hsub := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub
    (TauCeti.WithMetric.toWithMetric gL p) hfL V_wm W_wm hW_wm
  have hcrit_L : mvfderiv (𝓡 k) (J ∘ foliationLeafIncl F x ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric gL p) = 0 := by
    rw [← Function.comp_assoc J (foliationLeafIncl F x),
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      (mvfderiv_comp_foliationLeafIncl_eq_zero_iff F x
        ((hJ p.val).mdifferentiableAt (by simp))).mpr hcrit,
      ContinuousLinearMap.zero_comp]
  have hfun_eq : (fun q : TauCeti.WithMetric gL ↦
      mvfderiv (𝓡 k) (J ∘ foliationLeafIncl F x ∘ TauCeti.WithMetric.ofWithMetric) q (W_wm q)) =
      (fun y ↦ mvfderiv I J y (Y y)) ∘ foliationLeafIncl F x ∘
        TauCeti.WithMetric.ofWithMetric := by
    ext q
    rw [← Function.comp_assoc J (foliationLeafIncl F x),
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    dsimp only [W_wm]
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hcomp : mvfderiv (𝓡 k) (J ∘ foliationLeafIncl F x) q.ofWithMetric (Y_L q.ofWithMetric) =
        mvfderiv I J q.ofWithMetric.val
          (mfderiv (𝓡 k) I (foliationLeafIncl F x) q.ofWithMetric (Y_L q.ofWithMetric)) :=
      mvfderiv_comp_apply (f := foliationLeafIncl F x) q.ofWithMetric
        ((hJ q.ofWithMetric.val).mdifferentiableAt (by simp))
        ((contMDiff_foliationLeafIncl F x q.ofWithMetric).mdifferentiableAt (by simp))
        (Y_L q.ofWithMetric)
    rw [hcomp]
    dsimp only [Y_L]
    rw [mfderiv_foliationLeafIncl_liftLeafVectorField]
    rfl
  have hJY : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ mvfderiv I J y (Y y)) p.val :=
    (hJ p.val).mvfderiv (hY p.val) (by norm_num)
  have hcomp_chain :
      mvfderiv (𝓡 k) ((fun y ↦ mvfderiv I J y (Y y)) ∘ foliationLeafIncl F x ∘
        TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric gL p)
        (V_wm (TauCeti.WithMetric.toWithMetric gL p)) =
      mvfderiv I (fun y ↦ mvfderiv I J y (Y y)) p.val (X p.val) := by
    rw [← Function.comp_assoc _ (foliationLeafIncl F x),
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric]
    dsimp only [V_wm]
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hcomp : mvfderiv (𝓡 k) ((fun y ↦ mvfderiv I J y (Y y)) ∘ foliationLeafIncl F x) p
          (X_L p) =
        mvfderiv I (fun y ↦ mvfderiv I J y (Y y)) p.val
          (mfderiv (𝓡 k) I (foliationLeafIncl F x) p (X_L p)) :=
      mvfderiv_comp_apply (f := foliationLeafIncl F x) p (hJY.mdifferentiableAt one_ne_zero)
        ((contMDiff_foliationLeafIncl F x p).mdifferentiableAt (by simp)) (X_L p)
    rw [hcomp]
    dsimp only [X_L]
    rw [mfderiv_foliationLeafIncl_liftLeafVectorField]
  change TauCeti.Manifold.hessian (𝓡 k)
      (J ∘ foliationLeafIncl F x ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric gL p) (V_wm (TauCeti.WithMetric.toWithMetric gL p))
      (W_wm (TauCeti.WithMetric.toWithMetric gL p)) = _
  rw [hsub, hcrit_L, zero_apply, sub_zero, hfun_eq, hcomp_chain]

/-- **Riemannian second-order strict local maximum criterion**: on a finite-dimensional
boundaryless `C^2` Riemannian manifold, if `f` is `C^2` at a critical point `p₀` with strictly
negative-definite Riemannian Hessian, then `p₀` is a strict local maximum of `f`. -/
theorem exists_open_nhds_lt_of_hessian_neg_def
    {E_L : Type*} [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L]
    {H_L : Type*} [TopologicalSpace H_L] {I_L : ModelWithCorners ℝ E_L H_L} [I_L.Boundaryless]
    {L : Type*} [TopologicalSpace L] [ChartedSpace H_L L] [IsManifold I_L 2 L]
    [RiemannianBundle (fun p : L ↦ TangentSpace I_L p)]
    [IsContMDiffRiemannianBundle I_L 1 E_L (fun p : L ↦ TangentSpace I_L p)]
    {f : L → ℝ} {p₀ : L} (hf : ContMDiffAt I_L 𝓘(ℝ) 2 f p₀)
    (hcrit : mvfderiv I_L f p₀ = 0)
    (hneg : ∀ v : TangentSpace I_L p₀, v ≠ 0 → TauCeti.Manifold.hessian I_L f p₀ v v < 0) :
    ∃ O : Set L, IsOpen O ∧ p₀ ∈ O ∧ ∀ p ∈ O, p ≠ p₀ → f p < f p₀ := by
  by_cases hsub : Subsingleton E_L
  · refine ⟨(extChartAt I_L p₀).source, isOpen_extChartAt_source p₀, mem_extChartAt_source p₀,
      fun p hp hne ↦ False.elim (hne ((extChartAt I_L p₀).injOn hp (mem_extChartAt_source p₀)
        (Subsingleton.elim _ _)))⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  let ψ := extChartAt I_L p₀
  let z₀ := ψ p₀
  let h : E_L → ℝ := f ∘ ψ.symm
  have hh : ContDiffAt ℝ 2 h z₀ := TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hf
  have hcrit_h : fderiv ℝ h z₀ = 0 :=
    TauCeti.fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints
      (TauCeti.mem_criticalPoints.mpr hcrit)
  let Q : E_L → ℝ := fun v ↦ -(fderiv ℝ (fderiv ℝ h) z₀ v v)
  have hQ_pos : ∀ v : E_L, v ≠ 0 → 0 < Q v := fun v hv ↦ by
    have hhes : fderiv ℝ (fderiv ℝ h) z₀ v v = TauCeti.Manifold.hessian I_L f p₀ v v := by
      rw [TauCeti.Manifold.hessian_eq_criticalHessian hf hcrit v v, TauCeti.criticalHessian_def]
      rfl
    exact neg_pos.mpr (hhes ▸ hneg v hv)
  have hQ_cont : Continuous Q :=
    (((continuous_const : Continuous fun _ : E_L ↦ fderiv ℝ (fderiv ℝ h) z₀).clm_apply
      continuous_id).clm_apply continuous_id).neg
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := (isCompact_sphere (0 : E_L) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hQ_cont.continuousOn
  let c := Q v₀ / 2
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp hv₀S; rw [h0, norm_zero] at this; norm_num at this
  have hc_pos : 0 < c := half_pos (hQ_pos v₀ hv₀_ne)
  have hQ_bound : ∀ u : E_L, fderiv ℝ (fderiv ℝ h) z₀ u u ≤ -(2 * c) * ‖u‖ ^ 2 := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      let w : E_L := ‖u‖⁻¹ • u
      have hwS : w ∈ Metric.sphere (0 : E_L) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu]
      have hQw : 2 * c ≤ Q w := by
        have hmin : Q v₀ ≤ Q w := hv₀_min hwS
        dsimp only [c]; linarith
      have hscale : fderiv ℝ (fderiv ℝ h) z₀ u u = ‖u‖ ^ 2 * (-(Q w)) := by
        have hw_eq : u = ‖u‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnu]
        conv_lhs => rw [hw_eq]
        simp only [Q, map_smul, smul_apply, smul_eq_mul, neg_neg]
        ring
      rw [hscale]
      nlinarith [sq_nonneg ‖u‖]
  have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ h)) z₀ :=
    ((hh.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).fderiv_right
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
  have hev_nhds : ∀ᶠ z in 𝓝 z₀, z ∈ ψ.target ∧ ContDiffAt ℝ 2 h z ∧
      ‖fderiv ℝ (fderiv ℝ h) z - fderiv ℝ (fderiv ℝ h) z₀‖ < c :=
    Filter.Eventually.and
      ((isOpen_extChartAt_target (I := I_L) p₀).mem_nhds (mem_extChartAt_target (I := I_L) p₀))
      ((hh.eventually (by simp)).and (hD2_cont.tendsto.eventually
        (Filter.Eventually.mono (Metric.ball_mem_nhds _ hc_pos)
          fun _ hz ↦ by simpa [dist_eq_norm] using hz)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev_nhds
  refine ⟨ψ.source ∩ ψ ⁻¹' Metric.ball z₀ r,
    (continuousOn_extChartAt (I := I_L) p₀).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I_L) p₀) Metric.isOpen_ball,
    ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩, fun p hp hp_ne ↦ ?_⟩
  let z := ψ p
  have hz_ball : z ∈ Metric.ball z₀ r := hp.2
  have hz_ne : z ≠ z₀ := fun hz_eq ↦ hp_ne (ψ.injOn hp.1 (mem_extChartAt_source p₀) hz_eq)
  let u := z - z₀
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hz_ne
  let φ : ℝ → ℝ := fun t ↦ h (z₀ + t • u)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ h (z₀ + t • u) u
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₀ + t • u ∈ Metric.ball z₀ r := by
    simpa [u] using (convex_ball z₀ r).add_smul_sub_mem (Metric.mem_ball_self hr_pos) hz_ball ht
  have hline_der (t : ℝ) : HasDerivAt (fun s : ℝ ↦ z₀ + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add z₀
  have hφ_der (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt φ (φ' t) t :=
    ((hr_sub (hline t ht)).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hline_der t)
  have hφ'_der (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt φ' (fderiv ℝ (fderiv ℝ h) (z₀ + t • u) u u) t := by
    have hD_t : DifferentiableAt ℝ (fderiv ℝ h) (z₀ + t • u) :=
      ((hr_sub (hline t ht)).2.1.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        one_ne_zero
    simpa using (hD_t.hasFDerivAt.comp_hasDerivAt t (hline_der t)).clm_apply (hasDerivAt_const t u)
  have hφ'_neg : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv φ' t < 0 := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hD2_t := (hr_sub (hline t ht_icc)).2.2
    have h1 : (fderiv ℝ (fderiv ℝ h) (z₀ + t • u) - fderiv ℝ (fderiv ℝ h) z₀) u u ≤
        c * ‖u‖ ^ 2 := by
      have hb := ((fderiv ℝ (fderiv ℝ h) (z₀ + t • u) - fderiv ℝ (fderiv ℝ h) z₀)).le_opNorm₂ u u
      calc (fderiv ℝ (fderiv ℝ h) (z₀ + t • u) - fderiv ℝ (fderiv ℝ h) z₀) u u
          ≤ ‖(fderiv ℝ (fderiv ℝ h) (z₀ + t • u) - fderiv ℝ (fderiv ℝ h) z₀) u u‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ h) (z₀ + t • u) - fderiv ℝ (fderiv ℝ h) z₀‖ * ‖u‖ * ‖u‖ := hb
        _ ≤ c * ‖u‖ * ‖u‖ := by gcongr
        _ = c * ‖u‖ ^ 2 := by ring
    have hbound : fderiv ℝ (fderiv ℝ h) (z₀ + t • u) u u ≤ -(c * ‖u‖ ^ 2) := by
      have hdiff : fderiv ℝ (fderiv ℝ h) (z₀ + t • u) u u = fderiv ℝ (fderiv ℝ h) z₀ u u +
          (fderiv ℝ (fderiv ℝ h) (z₀ + t • u) - fderiv ℝ (fderiv ℝ h) z₀) u u := by
        simp only [sub_apply, add_sub_cancel]
      linarith [hQ_bound u]
    rw [(hφ'_der t ht_icc).deriv]
    exact lt_of_le_of_lt hbound
      (neg_lt_zero.mpr (mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))))
  have hφ'_anti : StrictAntiOn φ' (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht ↦ (hφ'_der t ht).continuousAt.continuousWithinAt) hφ'_neg
  have hφ_neg : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv φ t < 0 := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hφ_der t ht_icc).deriv]
    have h0 : φ' 0 = 0 := by simp [φ', hcrit_h]
    rw [interior_Icc] at ht
    exact lt_of_lt_of_eq (hφ'_anti ⟨le_rfl, zero_le_one⟩ ht_icc ht.1) h0
  have hφ_anti : StrictAntiOn φ (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht ↦ (hφ_der t ht).continuousAt.continuousWithinAt) hφ_neg
  have hlt := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  simpa [φ, u, h, z, z₀, ψ.left_inv hp.1, ψ.left_inv (mem_extChartAt_source p₀)] using hlt

/-- **Frobenius-leaf second-order strict local maximum criterion**: if `J` is `C^2` at `p₀.val`,
stationary along `F.distribution p₀.val`, and has strictly negative-definite leaf Hessian for
`foliationLeafMetric g F x`, then `p₀` is a strict local maximum of `J ∘ foliationLeafIncl F x`. -/
theorem exists_open_nhds_lt_of_hessian_foliationLeaf_neg_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
    (F : TauCeti.Foliation I ∞ M k) (x : M) {J : M → ℝ} {p₀ : FoliationLeaf F x}
    (hJ : ContMDiffAt I 𝓘(ℝ) 2 J p₀.val)
    (hcrit : ∀ v ∈ F.distribution p₀.val, mvfderiv I J p₀.val v = 0)
    (hneg :
      let gL := foliationLeafMetric g F x
      have _ : IsManifold (𝓡 k) 2 (TauCeti.WithMetric gL) := IsManifold.of_le (n := ∞) (by simp)
      have _ : IsContMDiffRiemannianBundle (𝓡 k) 1 (EuclideanSpace ℝ (Fin k))
          (fun q : TauCeti.WithMetric gL ↦ TangentSpace (𝓡 k) q) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ v : TangentSpace (𝓡 k) p₀, v ≠ 0 →
        TauCeti.Manifold.hessian (𝓡 k)
          (J ∘ foliationLeafIncl F x ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric gL p₀)
          (mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p₀ v)
          (mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p₀ v) < 0) :
    ∃ O : Set (FoliationLeaf F x),
      IsOpen O ∧ p₀ ∈ O ∧ ∀ p ∈ O, p ≠ p₀ → J p.val < J p₀.val := by
  let gL := foliationLeafMetric g F x
  have _ : IsManifold (𝓡 k) 2 (TauCeti.WithMetric gL) := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle (𝓡 k) 1 (EuclideanSpace ℝ (Fin k))
      (fun q : TauCeti.WithMetric gL ↦ TangentSpace (𝓡 k) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let f_wm := J ∘ foliationLeafIncl F x ∘ (TauCeti.WithMetric.ofWithMetric (g := gL))
  let p_wm := TauCeti.WithMetric.toWithMetric gL p₀
  have h_inc : ContMDiffAt (𝓡 k) I 2
      (foliationLeafIncl F x ∘ (TauCeti.WithMetric.ofWithMetric (g := gL))) p_wm :=
    ((contMDiff_foliationLeafIncl F x p₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp p_wm
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := gL) (k := ∞) p_wm).of_le
        (by simp : (2 : ℕ∞ω) ≤ ∞))
  have hf_wm : ContMDiffAt (𝓡 k) 𝓘(ℝ) 2 f_wm p_wm := hJ.comp p_wm h_inc
  have hcrit_wm : mvfderiv (𝓡 k) f_wm (TauCeti.WithMetric.toWithMetric gL p₀) = 0 := by
    dsimp only [f_wm]
    rw [← Function.comp_assoc J (foliationLeafIncl F x),
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      (mvfderiv_comp_foliationLeafIncl_eq_zero_iff F x
        (hJ.mdifferentiableAt (by simp))).mpr hcrit,
      ContinuousLinearMap.zero_comp]
  have hneg_wm : ∀ w : TangentSpace (𝓡 k) (TauCeti.WithMetric.toWithMetric gL p₀),
      w ≠ 0 → TauCeti.Manifold.hessian (𝓡 k) f_wm (TauCeti.WithMetric.toWithMetric gL p₀) w w < 0 :=
    fun w hw ↦ by
      let w₀ : TangentSpace (𝓡 k) p₀ := w
      have hw₀ : w₀ ≠ 0 := hw
      have hw' := hneg w₀ hw₀
      have hmf : mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p₀ w₀ = w :=
        TauCeti.WithMetric.mfderiv_toWithMetric_apply p₀ w₀
      change TauCeti.Manifold.hessian (𝓡 k) f_wm (TauCeti.WithMetric.toWithMetric gL p₀)
        (mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p₀ w₀)
        (mfderiv (𝓡 k) (𝓡 k) (TauCeti.WithMetric.toWithMetric gL) p₀ w₀) < 0 at hw'
      rwa [hmf] at hw'
  obtain ⟨O_wm, hO_open, hp₀_mem, hlt⟩ :=
    exists_open_nhds_lt_of_hessian_neg_def hf_wm hcrit_wm hneg_wm
  exact ⟨TauCeti.WithMetric.toWithMetric gL ⁻¹' O_wm,
    hO_open.preimage (TauCeti.WithMetric.continuous_toWithMetric (g := gL)), hp₀_mem,
    fun p hp hne ↦ hlt (TauCeti.WithMetric.toWithMetric gL p) hp
      (fun heq ↦ hne ((TauCeti.WithMetric.toWithMetric_injective gL) heq))⟩

end FoliationLeaf

end Riemannian
