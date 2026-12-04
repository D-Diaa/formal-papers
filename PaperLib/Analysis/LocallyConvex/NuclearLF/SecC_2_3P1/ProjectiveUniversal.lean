/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.LocallyConvex.Multilinear

/-!
# Universal Property and Fundamental 0-Neighborhood System of the Projective Tensor Product

This module establishes the universal property of the locally convex projective tensor product
`LocallyConvex.ProjectiveTensor 𝕜 E F` and its separated uniform completion
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F`, uniqueness of the projective locally convex
topology, identification of their continuous duals with jointly continuous bilinear forms,
Hausdorffness of `ProjectiveTensor 𝕜 E F`, and the fundamental 0-neighborhood basis formed by
absolutely convex hulls of tensor products of 0-neighborhoods.

## Main declarations

- `LocallyConvex.continuousBilinMaps`: the `𝕜`-submodule of jointly continuous bilinear maps
  `E →ₗ[𝕜] F →ₗ[𝕜] G`, with `mem_continuousBilinMaps_iff`.
- `LocallyConvex.ProjectiveTensor.liftCLM`, `liftCLM_apply`, `liftCLM_tmul`, `liftCLM_unique`,
  `continuous_comp_tmul_iff`: universal property of `ProjectiveTensor 𝕜 E F` for jointly
  continuous bilinear maps into any polynormable space.
- `LocallyConvex.ProjectiveTensor.unique_topology`: uniqueness of the projective locally convex
  topology characterized by the universal property.
- `LocallyConvex.ProjectiveTensor.clmEquivContinuousBilin`,
  `LocallyConvex.ProjectiveTensor.dualEquivContinuousBilin`: linear equivalences identifying
  continuous linear maps and the continuous dual `StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)` with
  jointly continuous bilinear maps and forms.
- `LocallyConvex.ProjectiveTensor.instSeparatingDual`,
  `LocallyConvex.ProjectiveTensor.instT2Space`: dual separation and Hausdorffness of
  `ProjectiveTensor 𝕜 E F` for Hausdorff polynormable factors over `[RCLike 𝕜]`.
- `LocallyConvex.CompletedProjectiveTensor.liftCLM`, `liftCLM_coe`, `liftCLM_tmul`,
  `liftCLM_unique`, `clmEquivContinuousBilin`, `dualEquivContinuousBilin`: universal property
  and continuous dual identification for `CompletedProjectiveTensor 𝕜 E F`.
- `LocallyConvex.ProjectiveTensor.tmulSet`, `seminorm_ball_eq_absConvexHull`,
  `hasBasis_nhds_zero_absConvexHull`, `hasBasis_nhds_zero_absConvexHull_nhds`: fundamental
  system of 0-neighborhoods via `absConvexHull 𝕜 (tmulSet 𝕜 U V)`.
- `LocallyConvex.ProjectiveTensor.t2_nontrivial_liftCLM_euclideanSpace_fin_two`: concrete
  non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- Locally convex projective tensor product universal property, uniqueness of the projective
  topology, continuous dual identification, Hausdorffness, and absolutely convex hull basis of
  0-neighborhoods.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct

namespace LocallyConvex

/-! ### Jointly continuous bilinear maps -/

section ContinuousBilinMaps

variable (𝕜 E F G : Type*) [CommSemiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]
  [ContinuousAdd G] [ContinuousConstSMul 𝕜 G]

/-- The `𝕜`-submodule of jointly continuous bilinear maps `E →ₗ[𝕜] F →ₗ[𝕜] G`. -/
def continuousBilinMaps : Submodule 𝕜 (E →ₗ[𝕜] F →ₗ[𝕜] G) where
  carrier := {B | Continuous (fun p : E × F ↦ B p.1 p.2)}
  zero_mem' := continuous_const
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.const_smul c

variable {𝕜 E F G}

/-- Membership in `continuousBilinMaps` is joint continuity on `E × F`. -/
@[simp, grind =]
theorem mem_continuousBilinMaps_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B ∈ continuousBilinMaps 𝕜 E F G ↔ Continuous (fun p : E × F ↦ B p.1 p.2) :=
  Iff.rfl

end ContinuousBilinMaps

/-! ### Universal property of `ProjectiveTensor` -/

namespace ProjectiveTensor

section Universal

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]

/-- Universal continuous linear lift of a jointly continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
to `ProjectiveTensor 𝕜 E F →L[𝕜] G`. -/
noncomputable def liftCLM (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2)) :
    ProjectiveTensor 𝕜 E F →L[𝕜] G where
  toLinearMap := (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap
  cont := by
    let pE := fun p : {p : Seminorm 𝕜 E // Continuous p} ↦ p.1
    let pF := fun q : {q : Seminorm 𝕜 F // Continuous q} ↦ q.1
    refine WithSeminorms.continuous_of_isBounded
      (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)) (PolynormableSpace.withSeminorms 𝕜 G) _
      fun ⟨r, hr⟩ ↦ ?_
    obtain ⟨s₁, s₂, C, hbound⟩ := TauCeti.exists_bilinearMap_seminorm_bound
      pE pF (PolynormableSpace.withSeminorms 𝕜 E) (PolynormableSpace.withSeminorms 𝕜 F) r hr B hB
    have hp_cont := (PolynormableSpace.withSeminorms 𝕜 E).continuous_finsetSup_seminorm s₁
    have hq_cont := (PolynormableSpace.withSeminorms 𝕜 F).continuous_finsetSup_seminorm s₂
    refine ⟨{(⟨s₁.sup pE, hp_cont⟩, ⟨s₂.sup pF, hq_cont⟩)}, C, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    change r (TensorProduct.lift B u.toTensorProduct) ≤
      (C : ℝ) * ((s₁.sup pE).projectiveTensor (s₂.sup pF)) u.toTensorProduct
    exact Seminorm.apply_lift_le_mul_projectiveTensor (s₁.sup pE) (s₂.sup pF) r B hbound
      u.toTensorProduct

/-- Definitional evaluation of `ProjectiveTensor.liftCLM` via `TensorProduct.lift`. -/
@[simp]
theorem liftCLM_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2)) (u : ProjectiveTensor 𝕜 E F) :
    liftCLM B hB u = TensorProduct.lift B u.toTensorProduct :=
  rfl

/-- `ProjectiveTensor.liftCLM B hB` evaluates to `B x y` on a pure tensor `tmul 𝕜 E F x y`. -/
@[simp, grind =]
theorem liftCLM_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2)) (x : E) (y : F) :
    liftCLM B hB (tmul 𝕜 E F x y) = B x y := by
  simp

/-- Uniqueness of the continuous linear lift of a jointly continuous bilinear map. -/
theorem liftCLM_unique (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2))
    {f : ProjectiveTensor 𝕜 E F →L[𝕜] G}
    (hf : ∀ x y, f (tmul 𝕜 E F x y) = B x y) :
    f = liftCLM B hB :=
  continuousLinearMap_ext fun x y ↦ by rw [hf, liftCLM_tmul]

/-- Universal property of `ProjectiveTensor 𝕜 E F`: a linear map into a polynormable space is
continuous if and only if its composition with `tmul 𝕜 E F` is jointly continuous on `E × F`. -/
theorem continuous_comp_tmul_iff (f : ProjectiveTensor 𝕜 E F →ₗ[𝕜] G) :
    Continuous f ↔ Continuous (fun p : E × F ↦ f (tmul 𝕜 E F p.1 p.2)) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  refine ⟨fun hf ↦ hf.comp continuous_tmul, fun hB ↦ ?_⟩
  let B : E →ₗ[𝕜] F →ₗ[𝕜] G := (tmul 𝕜 E F).compr₂ f
  have hB' : Continuous (fun p : E × F ↦ B p.1 p.2) := hB
  have heq : (liftCLM B hB').toLinearMap = f :=
    linearMap_ext fun x y ↦ liftCLM_tmul B hB' x y
  rw [← heq]
  exact (liftCLM B hB').continuous

end Universal

section Uniqueness

universe u₁ u₂ u₃

/-- **Uniqueness of the projective locally convex topology**: any polynormable topology `t` on
`ProjectiveTensor 𝕜 E F` satisfying the universal property with respect to jointly continuous
bilinear maps coincides with `ProjectiveTensor.instTopologicalSpace`. -/
theorem unique_topology {𝕜 : Type u₁} {E : Type u₂} {F : Type u₃}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    (t : TopologicalSpace (ProjectiveTensor 𝕜 E F))
    (ht : @PolynormableSpace 𝕜 (ProjectiveTensor 𝕜 E F) _ _ _ t)
    (huniv : ∀ (G : Type (max u₂ u₃)) [AddCommGroup G] [Module 𝕜 G]
      [tG : TopologicalSpace G] [PolynormableSpace 𝕜 G]
      (f : ProjectiveTensor 𝕜 E F →ₗ[𝕜] G),
      Continuous[t, tG] f ↔
        Continuous[inferInstance, tG] (fun p : E × F ↦ f (tmul 𝕜 E F p.1 p.2))) :
    t = ProjectiveTensor.instTopologicalSpace := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  refine le_antisymm ?_ ?_
  · rw [← continuous_id_iff_le]
    exact (huniv (ProjectiveTensor 𝕜 E F) (tG := ProjectiveTensor.instTopologicalSpace)
      LinearMap.id).mpr ProjectiveTensor.continuous_tmul
  · rw [← continuous_id_iff_le]
    have htmul : Continuous[inferInstance, t] (fun p : E × F ↦ tmul 𝕜 E F p.1 p.2) :=
      (huniv (ProjectiveTensor 𝕜 E F) (tG := t) LinearMap.id).mp continuous_id
    exact (@continuous_comp_tmul_iff 𝕜 E F (ProjectiveTensor 𝕜 E F) _ _ _ _ _ _ _ _ _ _ _ t ht
      LinearMap.id).mpr htmul

end Uniqueness

section DualEquiv

variable (𝕜 E F G : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]
  [ContinuousAdd G]

/-- Linear equivalence identifying continuous linear maps `ProjectiveTensor 𝕜 E F →L[𝕜] G` with
jointly continuous bilinear maps `continuousBilinMaps 𝕜 E F G`. -/
noncomputable def clmEquivContinuousBilin :
    (ProjectiveTensor 𝕜 E F →L[𝕜] G) ≃ₗ[𝕜] continuousBilinMaps 𝕜 E F G where
  toFun f := ⟨(tmul 𝕜 E F).compr₂ f.toLinearMap, by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
    exact f.continuous.comp continuous_tmul⟩
  invFun B := liftCLM B.1 B.2
  map_add' f₁ f₂ := by ext x y; rfl
  map_smul' c f := by ext x y; rfl
  left_inv f := (liftCLM_unique _ _ fun _ _ ↦ rfl).symm
  right_inv B := by ext x y; exact liftCLM_tmul B.1 B.2 x y

variable {𝕜 E F G}

@[simp]
theorem clmEquivContinuousBilin_apply_apply (f : ProjectiveTensor 𝕜 E F →L[𝕜] G) (x : E) (y : F) :
    ((clmEquivContinuousBilin 𝕜 E F G f : E →ₗ[𝕜] F →ₗ[𝕜] G) x y) = f (tmul 𝕜 E F x y) :=
  rfl

@[simp]
theorem clmEquivContinuousBilin_symm_apply (B : continuousBilinMaps 𝕜 E F G) :
    (clmEquivContinuousBilin 𝕜 E F G).symm B = liftCLM B.1 B.2 :=
  rfl

variable (𝕜 E F)

/-- Linear equivalence identifying the continuous dual `StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)`
with jointly continuous bilinear forms `continuousBilinMaps 𝕜 E F 𝕜`. -/
noncomputable def dualEquivContinuousBilin :
    StrongDual 𝕜 (ProjectiveTensor 𝕜 E F) ≃ₗ[𝕜] continuousBilinMaps 𝕜 E F 𝕜 :=
  clmEquivContinuousBilin 𝕜 E F 𝕜

variable {𝕜 E F}

@[simp]
theorem dualEquivContinuousBilin_apply_apply
    (φ : StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    ((dualEquivContinuousBilin 𝕜 E F φ : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) x y) = φ (tmul 𝕜 E F x y) :=
  rfl

@[simp]
theorem dualEquivContinuousBilin_symm_apply (B : continuousBilinMaps 𝕜 E F 𝕜) :
    (dualEquivContinuousBilin 𝕜 E F).symm B = liftCLM B.1 B.2 :=
  rfl

end DualEquiv

/-! ### Dual separation and Hausdorffness of `ProjectiveTensor` -/

section Hausdorff

private lemma separatingDual_of_polynormableSpace_t2 {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E] :
    SeparatingDual 𝕜 E := by
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
  exact ⟨f, fun h0 ↦ by simp [h0] at hf⟩

/-- If `E` and `F` have separating continuous duals over a normed field `𝕜`, then
`ProjectiveTensor 𝕜 E F` also has a separating continuous dual. -/
instance instSeparatingDual {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [SeparatingDual 𝕜 F] :
    SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) := by
  refine ⟨fun u hu ↦ ?_⟩
  have hu' : u.toTensorProduct ≠ 0 := fun h ↦ hu (ext h)
  obtain ⟨E₀, _, hE₀⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {u.toTensorProduct} (Set.finite_singleton u.toTensorProduct)
  obtain ⟨u₀, hu₀⟩ := hE₀ rfl
  let b := Module.finBasis 𝕜 E₀
  have hu₀_ne : TensorProduct.equivFinsuppOfBasisLeft b u₀ ≠ 0 := fun h ↦ by
    apply hu'
    have h0 : u₀ = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by simpa using h)
    rw [← hu₀, h0, map_zero]
  obtain ⟨i, hi⟩ : ∃ i, TensorProduct.equivFinsuppOfBasisLeft b u₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu₀_ne (Finsupp.ext h)
  have hsurj := (SeparatingDual.dualMap_surjective_iff (R := 𝕜) (V := E) (f := E₀.subtype)).mpr
    Subtype.val_injective
  obtain ⟨φ, hφ⟩ := hsurj (b.coord i)
  have hcoord : b.coord i = φ.toLinearMap ∘ₗ E₀.subtype := hφ.symm
  let y : F := TensorProduct.lid 𝕜 F (φ.toLinearMap.rTensor F u.toTensorProduct)
  have hy : y ≠ 0 := by
    have hy_eq : y = TensorProduct.equivFinsuppOfBasisLeft b u₀ i := by
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply, hcoord, LinearMap.rTensor_comp_apply, hu₀]
    rwa [hy_eq]
  obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hy
  let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 := φ.toLinearMap.smulRight ψ.toLinearMap
  let L : ProjectiveTensor 𝕜 E F →ₗ[𝕜] 𝕜 := (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap
  let p : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
  let q : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp ψ.toLinearMap
  have hp : Continuous p := continuous_norm.comp φ.continuous
  have hq : Continuous q := continuous_norm.comp ψ.continuous
  have hL_cont : Continuous L := by
    refine WithSeminorms.continuous_normedSpace_rng 𝕜
      (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)) L ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun v ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change (normSeminorm 𝕜 𝕜) (TensorProduct.lift B v.toTensorProduct) ≤
      (p.projectiveTensor q) v.toTensorProduct
    simpa only [one_mul] using
      Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm 𝕜 𝕜) B (C := 1)
        (fun x y ↦ by simp [B, p, q, norm_mul]) v.toTensorProduct
  let Φ : StrongDual 𝕜 (ProjectiveTensor 𝕜 E F) := ⟨L, hL_cont⟩
  have hΦ_eq : ∀ w : E ⊗[𝕜] F, Φ ⟨w⟩ = ψ (TensorProduct.lid 𝕜 F (φ.toLinearMap.rTensor F w)) :=
    fun w ↦ by
      induction w with
      | tmul x y => simp [Φ, L, B, smul_eq_mul]
      | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
  refine ⟨Φ, ?_⟩
  have hΦu : Φ u = ψ y := hΦ_eq u.toTensorProduct
  rwa [hΦu]

/-- Over `[RCLike 𝕜]`, the projective tensor product of two Hausdorff polynormable spaces is
Hausdorff (`T2Space`). -/
instance instT2Space {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (ProjectiveTensor 𝕜 E F) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_polynormableSpace_t2
  have : SeparatingDual 𝕜 F := separatingDual_of_polynormableSpace_t2
  exact SeparatingDual.t2Space (R := 𝕜)

end Hausdorff

/-! ### Fundamental system of 0-neighborhoods via absolutely convex hulls -/

section NhdsZeroBasis

section TmulSet

variable (𝕜 : Type*) {E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The set `U ⊗ V` of pure tensors `tmul 𝕜 E F x y` with `x ∈ U` and `y ∈ V`. -/
def tmulSet (U : Set E) (V : Set F) : Set (ProjectiveTensor 𝕜 E F) :=
  Set.image2 (fun x y ↦ tmul 𝕜 E F x y) U V

/-- Definitional unfolding of `ProjectiveTensor.tmulSet`. -/
theorem tmulSet_def (U : Set E) (V : Set F) :
    tmulSet 𝕜 U V = Set.image2 (fun x y ↦ tmul 𝕜 E F x y) U V :=
  rfl

@[simp]
theorem mem_tmulSet {U : Set E} {V : Set F} {u : ProjectiveTensor 𝕜 E F} :
    u ∈ tmulSet 𝕜 U V ↔ ∃ x ∈ U, ∃ y ∈ V, tmul 𝕜 E F x y = u :=
  Set.mem_image2

/-- Pure tensor membership in `tmulSet`. -/
theorem tmul_mem_tmulSet {U : Set E} {V : Set F} {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ V) :
    tmul 𝕜 E F x y ∈ tmulSet 𝕜 U V :=
  Set.mem_image2_of_mem hx hy

/-- Monotonicity of `tmulSet` in both set arguments. -/
@[mono, gcongr]
theorem tmulSet_mono {U₁ U₂ : Set E} {V₁ V₂ : Set F} (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    tmulSet 𝕜 U₁ V₁ ⊆ tmulSet 𝕜 U₂ V₂ :=
  Set.image2_subset hU hV

end TmulSet

section AbsConvexBasis

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

private lemma absConvex_preimage_linearMap {A B : Type*}
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
    (f : A →ₗ[𝕜] B) {t : Set B} (ht : AbsConvex 𝕜 t) : AbsConvex 𝕜 (f ⁻¹' t) :=
  ⟨balanced_iff_smul_mem.mpr fun c hc a ha ↦ by
      change f (c • a) ∈ t; rw [map_smul]; exact ht.1.smul_mem hc ha,
    ht.2.linear_preimage f⟩

private lemma preimage_absConvexHull_linearEquiv {X Y : Type*}
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (e : X ≃ₗ[𝕜] Y) (s : Set Y) :
    e ⁻¹' absConvexHull 𝕜 s = absConvexHull 𝕜 (e ⁻¹' s) := by
  refine subset_antisymm ?_ (absConvexHull_min (preimage_mono subset_absConvexHull)
    (absConvex_preimage_linearMap e.toLinearMap absConvex_absConvexHull))
  intro x hx
  have hsub : absConvexHull 𝕜 s ⊆ e.symm ⁻¹' absConvexHull 𝕜 (e ⁻¹' s) :=
    absConvexHull_min (fun y hy ↦ subset_absConvexHull (by simpa using hy))
      (absConvex_preimage_linearMap e.symm.toLinearMap absConvex_absConvexHull)
  have hmem := hsub hx
  simpa using hmem

/-- For `0 < r₁` and `0 < r₂`, the open ball `(seminorm p q).ball 0 (r₁ * r₂)` in
`ProjectiveTensor 𝕜 E F` equals the absolutely convex hull of
`tmulSet 𝕜 (p.ball 0 r₁) (q.ball 0 r₂)`. -/
theorem seminorm_ball_eq_absConvexHull (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (seminorm p q).ball 0 (r₁ * r₂) =
      absConvexHull 𝕜 (tmulSet 𝕜 (p.ball 0 r₁) (q.ball 0 r₂)) := by
  have hball : (seminorm p q).ball 0 (r₁ * r₂) =
      equiv 𝕜 E F ⁻¹' ((p.projectiveTensor q).ball 0 (r₁ * r₂)) := by
    ext u; simp
  have htmul : equiv 𝕜 E F ⁻¹' Set.image2 (· ⊗ₜ[𝕜] ·) (p.ball 0 r₁) (q.ball 0 r₂) =
      tmulSet 𝕜 (p.ball 0 r₁) (q.ball 0 r₂) := by
    ext u
    simp only [mem_preimage, Set.mem_image2, mem_tmulSet, equiv_apply, ProjectiveTensor.ext_iff,
      tmul_apply]
  rw [hball, Seminorm.projectiveTensor_ball_eq_absConvexHull p q hr₁ hr₂,
    preimage_absConvexHull_linearEquiv (equiv 𝕜 E F), htmul]

variable [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [TopologicalSpace F] [PolynormableSpace 𝕜 F]

/-- **Fundamental system of 0-neighborhoods in `ProjectiveTensor 𝕜 E F`**: given 0-neighborhood
bases `bE` of `E` and `bF` of `F`, the absolutely convex hulls `absConvexHull 𝕜 (tmulSet 𝕜 U V)`
for `U` in `bE` and `V` in `bF` form a neighborhood basis of `0` in `ProjectiveTensor 𝕜 E F`. -/
theorem hasBasis_nhds_zero_absConvexHull {ι κ : Type*} {pE : ι → Prop} {bE : ι → Set E}
    {pF : κ → Prop} {bF : κ → Set F}
    (hbE : (𝓝 (0 : E)).HasBasis pE bE) (hbF : (𝓝 (0 : F)).HasBasis pF bF) :
    (𝓝 (0 : ProjectiveTensor 𝕜 E F)).HasBasis
      (fun ij : ι × κ ↦ pE ij.1 ∧ pF ij.2)
      (fun ij ↦ absConvexHull 𝕜 (tmulSet 𝕜 (bE ij.1) (bF ij.2))) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  refine (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).hasBasis_zero_ball.to_hasBasis ?_ ?_
  · intro ⟨s, r⟩ hr
    let fE : ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) →
        Seminorm 𝕜 E := fun pq ↦ pq.1.1
    let fF : ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) →
        Seminorm 𝕜 F := fun pq ↦ pq.2.1
    let P : Seminorm 𝕜 E := s.sup fE
    let Q : Seminorm 𝕜 F := s.sup fF
    have hP : Continuous P := Seminorm.continuous_finsetSup fun pq _ ↦ pq.1.2
    have hQ : Continuous Q := Seminorm.continuous_finsetSup fun pq _ ↦ pq.2.2
    have hP_mem : P.ball 0 r ∈ 𝓝 (0 : E) := by
      rw [P.ball_zero_eq_preimage_ball]
      exact hP.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : ℝ) hr)
    have hQ_mem : Q.ball 0 1 ∈ 𝓝 (0 : F) := by
      rw [Q.ball_zero_eq_preimage_ball]
      exact hQ.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) one_pos)
    obtain ⟨i, hi, hbi⟩ := hbE.mem_iff.mp hP_mem
    obtain ⟨j, hj, hbj⟩ := hbF.mem_iff.mp hQ_mem
    refine ⟨(i, j), ⟨hi, hj⟩, ?_⟩
    calc absConvexHull 𝕜 (tmulSet 𝕜 (bE i) (bF j))
        ⊆ absConvexHull 𝕜 (tmulSet 𝕜 (P.ball 0 r) (Q.ball 0 1)) :=
          absConvexHull_mono (tmulSet_mono 𝕜 hbi hbj)
      _ = (seminorm P Q).ball 0 (r * 1) := (seminorm_ball_eq_absConvexHull P Q hr one_pos).symm
      _ = (seminorm P Q).ball 0 r := by rw [mul_one]
      _ ⊆ (s.sup (seminormFamily 𝕜 E F)).ball 0 r := by
          intro u hu
          rw [Seminorm.mem_ball_zero] at hu ⊢
          have hle : s.sup (seminormFamily 𝕜 E F) ≤ seminorm P Q :=
            Finset.sup_le fun pq hpq v ↦
              Seminorm.projectiveTensor_mono
                (Finset.le_sup (f := fE) hpq)
                (Finset.le_sup (f := fF) hpq) v.toTensorProduct
          exact (hle u).trans_lt hu
  · intro ⟨i, j⟩ ⟨hi, hj⟩
    obtain ⟨p, hp, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp
      (hbE.mem_of_mem hi)
    obtain ⟨q, hq, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp
      (hbF.mem_of_mem hj)
    refine ⟨({(⟨p, hp⟩, ⟨q, hq⟩)}, 1), one_pos, ?_⟩
    rw [Finset.sup_singleton]
    change (seminorm p q).ball 0 1 ⊆ absConvexHull 𝕜 (tmulSet 𝕜 (bE i) (bF j))
    calc (seminorm p q).ball 0 1
        = (seminorm p q).ball 0 (1 * 1) := by rw [mul_one]
      _ = absConvexHull 𝕜 (tmulSet 𝕜 (p.ball 0 1) (q.ball 0 1)) :=
          seminorm_ball_eq_absConvexHull p q one_pos one_pos
      _ ⊆ absConvexHull 𝕜 (tmulSet 𝕜 (bE i) (bF j)) :=
          absConvexHull_mono (tmulSet_mono 𝕜 hp_sub hq_sub)

/-- The absolutely convex hulls `absConvexHull 𝕜 (tmulSet 𝕜 U V)` for `U ∈ 𝓝 (0 : E)` and
`V ∈ 𝓝 (0 : F)` form a basis of the 0-neighborhood filter of `ProjectiveTensor 𝕜 E F`. -/
theorem hasBasis_nhds_zero_absConvexHull_nhds :
    (𝓝 (0 : ProjectiveTensor 𝕜 E F)).HasBasis
      (fun UV : Set E × Set F ↦ UV.1 ∈ 𝓝 (0 : E) ∧ UV.2 ∈ 𝓝 (0 : F))
      (fun UV ↦ absConvexHull 𝕜 (tmulSet 𝕜 UV.1 UV.2)) :=
  hasBasis_nhds_zero_absConvexHull (𝓝 (0 : E)).basis_sets (𝓝 (0 : F)).basis_sets

end AbsConvexBasis

end NhdsZeroBasis

end ProjectiveTensor

/-! ### Universal property of `CompletedProjectiveTensor` -/

namespace CompletedProjectiveTensor

section Universal

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
  [CompleteSpace G] [T2Space G] [PolynormableSpace 𝕜 G]

/-- Universal continuous linear lift of a jointly continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
into a complete Hausdorff polynormable space `G`, yielding
`CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`. -/
noncomputable def liftCLM (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2)) :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] G := by
  have : UniformContinuousConstSMul 𝕜 G :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  exact (ProjectiveTensor.liftCLM B hB).fromCompletion

/-- `CompletedProjectiveTensor.liftCLM` extends `ProjectiveTensor.liftCLM` on the canonical image
of `ProjectiveTensor 𝕜 E F`. -/
@[simp]
theorem liftCLM_coe (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2)) (u : ProjectiveTensor 𝕜 E F) :
    liftCLM B hB (u : CompletedProjectiveTensor 𝕜 E F) = ProjectiveTensor.liftCLM B hB u := by
  have : UniformContinuousConstSMul 𝕜 G :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  exact ContinuousLinearMap.fromCompletion_apply_coe (ProjectiveTensor.liftCLM B hB) u

/-- `CompletedProjectiveTensor.liftCLM B hB` evaluates to `B x y` on a pure tensor
`CompletedProjectiveTensor.tmul 𝕜 E F x y`. -/
@[simp, grind =, nolint simpNF]
theorem liftCLM_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2)) (x : E) (y : F) :
    liftCLM B hB (tmul 𝕜 E F x y) = B x y := by
  rw [tmul_apply, liftCLM_coe, ProjectiveTensor.liftCLM_tmul]

/-- Uniqueness of the continuous linear lift on `CompletedProjectiveTensor 𝕜 E F`. -/
theorem liftCLM_unique (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun p : E × F ↦ B p.1 p.2))
    {f : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G}
    (hf : ∀ x y, f (tmul 𝕜 E F x y) = B x y) :
    f = liftCLM B hB :=
  continuousLinearMap_ext fun x y ↦ by rw [hf, liftCLM_tmul]

variable (𝕜 E F G)

/-- Linear equivalence identifying continuous linear maps `CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`
into a complete Hausdorff polynormable space `G` with jointly continuous bilinear maps
`continuousBilinMaps 𝕜 E F G`. -/
noncomputable def clmEquivContinuousBilin :
    (CompletedProjectiveTensor 𝕜 E F →L[𝕜] G) ≃ₗ[𝕜] continuousBilinMaps 𝕜 E F G where
  toFun f := ⟨(tmul 𝕜 E F).compr₂ f.toLinearMap, by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
    exact f.continuous.comp continuous_tmul⟩
  invFun B := liftCLM B.1 B.2
  map_add' f₁ f₂ := by ext x y; rfl
  map_smul' c f := by ext x y; rfl
  left_inv f := (liftCLM_unique _ _ fun _ _ ↦ rfl).symm
  right_inv B := by ext x y; exact liftCLM_tmul B.1 B.2 x y

variable {𝕜 E F G}

@[simp]
theorem clmEquivContinuousBilin_apply_apply
    (f : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G) (x : E) (y : F) :
    ((clmEquivContinuousBilin 𝕜 E F G f : E →ₗ[𝕜] F →ₗ[𝕜] G) x y) = f (tmul 𝕜 E F x y) :=
  rfl

@[simp]
theorem clmEquivContinuousBilin_symm_apply (B : continuousBilinMaps 𝕜 E F G) :
    (clmEquivContinuousBilin 𝕜 E F G).symm B = liftCLM B.1 B.2 :=
  rfl

end Universal

section DualEquiv

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]

/-- Linear equivalence identifying the continuous dual
`StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)` with jointly continuous bilinear forms
`continuousBilinMaps 𝕜 E F 𝕜`. -/
noncomputable def dualEquivContinuousBilin :
    StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F) ≃ₗ[𝕜] continuousBilinMaps 𝕜 E F 𝕜 :=
  clmEquivContinuousBilin 𝕜 E F 𝕜

variable {𝕜 E F}

@[simp]
theorem dualEquivContinuousBilin_apply_apply
    (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    ((dualEquivContinuousBilin 𝕜 E F φ : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) x y) = φ (tmul 𝕜 E F x y) :=
  rfl

@[simp]
theorem dualEquivContinuousBilin_symm_apply (B : continuousBilinMaps 𝕜 E F 𝕜) :
    (dualEquivContinuousBilin 𝕜 E F).symm B = liftCLM B.1 B.2 :=
  rfl

end DualEquiv

end CompletedProjectiveTensor

/-! ### Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the projective tensor product
is Hausdorff and nontrivial, and admits a nontrivial lifted continuous bilinear form. -/
theorem ProjectiveTensor.t2_nontrivial_liftCLM_euclideanSpace_fin_two :
    T2Space (ProjectiveTensor ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))) ∧
    Nontrivial (ProjectiveTensor ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))) ∧
    ∃ (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ)
      (hB : Continuous
        (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦ B p.1 p.2)),
      ProjectiveTensor.liftCLM B hB ≠ 0 := by
  let π₀ : StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) := EuclideanSpace.proj (0 : Fin 2)
  let B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ :=
    π₀.toLinearMap.smulRight π₀.toLinearMap
  have hB : Continuous
      (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦ B p.1 p.2) := by
    have hmul : Continuous
        (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦ π₀ p.1 * π₀ p.2) :=
      (π₀.continuous.comp continuous_fst).mul (π₀.continuous.comp continuous_snd)
    simpa only [B, LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul] using hmul
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hval : ProjectiveTensor.liftCLM B hB
      (ProjectiveTensor.tmul ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2)) e₀ e₀) = 1 := by
    rw [ProjectiveTensor.liftCLM_tmul]
    simp [B, π₀, e₀]
  have htmul_ne : ProjectiveTensor.tmul ℂ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) e₀ e₀ ≠ 0 := by
    intro h0
    have := congr_arg (ProjectiveTensor.liftCLM B hB) h0
    rw [hval, map_zero] at this
    exact one_ne_zero this
  have hlift_ne : ProjectiveTensor.liftCLM B hB ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0
      (ProjectiveTensor.tmul ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) e₀ e₀)
    rw [hval, zero_apply] at this
    exact one_ne_zero this
  exact ⟨inferInstance, ⟨_, 0, htmul_ne⟩, B, hB, hlift_ne⟩

end Witness

end LocallyConvex
