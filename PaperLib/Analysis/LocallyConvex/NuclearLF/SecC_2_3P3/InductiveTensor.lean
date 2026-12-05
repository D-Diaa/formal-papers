/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.Multilinear

/-!
# Locally Convex Inductive Tensor Products and Fréchet Coincidence

This module develops the locally convex inductive tensor product
`LocallyConvex.InductiveTensorProduct` and its separated uniform completion
`LocallyConvex.CompletedInductiveTensorProduct` on algebraic tensor products `E ⊗[𝕜] F`, together
with the universal properties of both the projective and inductive tensor products, Hausdorff
separation, quotient-map permanence, and coincidence with the projective tensor product on Fréchet
spaces.

## Main declarations

- `LinearMap.continuous_uncurry_of_frechet_polynormable`: separately continuous bilinear maps on
  Fréchet spaces into a polynormable space are jointly continuous.
- `LocallyConvex.ProjectiveTensor.liftContinuousBilin`,
  `LocallyConvex.CompletedProjectiveTensor.liftContinuousBilin`: universal continuous linear lifts
  of jointly continuous bilinear maps out of the projective and completed projective tensor
  products.
- `LocallyConvex.ProjectiveTensor.separatingDual_of_factors`,
  `LocallyConvex.ProjectiveTensor.t2Space_of_factors`: Hausdorff separation and separating dual for
  projective tensor products of spaces with separating duals (in particular Hausdorff locally
  convex spaces over `[RCLike 𝕜]`).
- `LocallyConvex.InductiveTensorProduct`: algebraic tensor product `E ⊗[𝕜] F` equipped with the
  finest locally convex vector topology making the canonical bilinear map `tmul` separately
  continuous (`withSeminorms`, `continuous_tmul_left`, `continuous_tmul_right`,
  `continuous_seminorm_iff`, `continuous_iff_separatelyContinuous`, `lift`,
  `topology_eq_finalLocallyConvexTopology`, `le_topology_iff`, `toProjective`, `separatingDual`,
  `t2Space`, `map`, `commCLE`, `isQuotientMap_map_id_right`).
- `LocallyConvex.CompletedInductiveTensorProduct`: separated uniform completion
  `UniformSpace.Completion (InductiveTensorProduct 𝕜 E F)` (`tmul`, `lift`, `map`, `commCLE`,
  `toProjective`, `isEmbedding_toCompl`).
- `LocallyConvex.InductiveTensorProduct.toProjectiveCLE`,
  `LocallyConvex.CompletedInductiveTensorProduct.toProjectiveCLE`,
  `IsFrechetSpace.completedInductiveTensorProduct`: for Fréchet spaces `E, F`, the canonical maps
  `E ⊗_ι F → E ⊗_π F` and `E ⊗̂_ι F → E ⊗̂_π F` are linear topological isomorphisms.

## Source correspondence

- Coordinated GRH prerequisite Section C.2.3 (part 3/3, Subsection C.2.3.4):
  - Fréchet separate-to-joint continuity of bilinear maps:
    `LinearMap.continuous_uncurry_of_frechet_polynormable`.
  - Inductive tensor product topology, Hausdorff property, and completion:
    `LocallyConvex.InductiveTensorProduct`, `LocallyConvex.InductiveTensorProduct.t2Space`,
    `LocallyConvex.CompletedInductiveTensorProduct`.
  - Coincidence of inductive and projective tensor products for Fréchet spaces:
    `LocallyConvex.InductiveTensorProduct.toProjectiveCLE`,
    `LocallyConvex.CompletedInductiveTensorProduct.toProjectiveCLE`.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Separately continuous bilinear maps on Fréchet spaces -/

section FrechetBilinear

/-- Every separately continuous bilinear map from a pair of Fréchet spaces into a polynormable
space is jointly continuous. -/
theorem LinearMap.continuous_uncurry_of_frechet_polynormable
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
    [PolynormableSpace 𝕜 G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h₁ : ∀ y : F, Continuous fun x : E ↦ B x y)
    (h₂ : ∀ x : E, Continuous (B x)) :
    Continuous fun z : E × F ↦ B z.1 z.2 := by
  have := hE.isUniformAddGroup
  have := hE.firstCountableTopology
  have := hE.barrelledSpace
  have := PolynormableSpace.continuousSMul 𝕜 E
  have := hF.isUniformAddGroup
  have := hF.firstCountableTopology
  exact LinearMap.continuous_uncurry_of_barrelledSpace B h₁ h₂

end FrechetBilinear

/-! ### Universal property and Hausdorff separation for `ProjectiveTensor` -/

namespace LocallyConvex

section ProjectiveUniversal

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]

/-- Universal continuous linear lift of a jointly continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
through `ProjectiveTensor 𝕜 E F`. -/
noncomputable def ProjectiveTensor.liftContinuousBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    ProjectiveTensor 𝕜 E F →L[𝕜] G where
  toLinearMap := (TensorProduct.lift B).comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  cont := by
    have hp := PolynormableSpace.withSeminorms 𝕜 E
    have hq := PolynormableSpace.withSeminorms 𝕜 F
    have hr := PolynormableSpace.withSeminorms 𝕜 G
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms hr _
      fun ⟨r, hr_cont⟩ ↦ ?_
    obtain ⟨s₁, s₂, C, hbound⟩ := TauCeti.exists_bilinearMap_seminorm_bound
      (fun p : {p : Seminorm 𝕜 E // Continuous p} ↦ p.1)
      (fun q : {q : Seminorm 𝕜 F // Continuous q} ↦ q.1)
      hp hq r hr_cont B hB
    let p₁ : Seminorm 𝕜 E := s₁.sup fun p ↦ p.1
    let q₁ : Seminorm 𝕜 F := s₂.sup fun q ↦ q.1
    have hp₁ : Continuous p₁ := hp.continuous_finsetSup_seminorm s₁
    have hq₁ : Continuous q₁ := hq.continuous_finsetSup_seminorm s₂
    refine ⟨{(⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩)}, C, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    change r (TensorProduct.lift B u.toTensorProduct) ≤
      (C : ℝ) * (p₁.projectiveTensor q₁) u.toTensorProduct
    exact Seminorm.apply_lift_le_mul_projectiveTensor p₁ q₁ r B hbound u.toTensorProduct

@[grind =]
theorem ProjectiveTensor.liftContinuousBilin_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) (x : E) (y : F) :
    ProjectiveTensor.liftContinuousBilin B hB (ProjectiveTensor.tmul 𝕜 E F x y) = B x y := by
  simp [ProjectiveTensor.liftContinuousBilin]

end ProjectiveUniversal

section CompletedProjectiveUniversal

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
  [PolynormableSpace 𝕜 G] [CompleteSpace G] [T2Space G]

/-- Universal continuous linear lift of a jointly continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
into a complete Hausdorff polynormable space `G` through `CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def CompletedProjectiveTensor.liftContinuousBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] G :=
  have := PolynormableSpace.continuousSMul 𝕜 G
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  (ProjectiveTensor.liftContinuousBilin B hB).fromCompletion

@[grind =]
theorem CompletedProjectiveTensor.liftContinuousBilin_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) (x : E) (y : F) :
    CompletedProjectiveTensor.liftContinuousBilin B hB
      (CompletedProjectiveTensor.tmul 𝕜 E F x y) = B x y := by
  have := PolynormableSpace.continuousSMul 𝕜 G
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  simpa [CompletedProjectiveTensor.liftContinuousBilin, CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe] using
    ProjectiveTensor.liftContinuousBilin_tmul B hB x y

end CompletedProjectiveUniversal

section ProjectiveSeparation

/-- Every Hausdorff locally convex space over `[RCLike 𝕜]` has a separating dual. -/
theorem separatingDual_of_locallyConvex_t2 {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] :
    SeparatingDual 𝕜 E := by
  refine ⟨fun {x} hx ↦ ?_⟩
  obtain ⟨f, hlt⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
  refine ⟨f, fun h0 ↦ ?_⟩
  simp [h0] at hlt

/-- If `E` and `F` have separating continuous duals over a nontrivially normed field `𝕜`, then
`ProjectiveTensor 𝕜 E F` has a separating continuous dual. -/
theorem ProjectiveTensor.separatingDual_of_factors {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [SeparatingDual 𝕜 F] :
    SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) := by
  classical
  refine ⟨fun {z} hz ↦ ?_⟩
  have hu : z.toTensorProduct ≠ 0 := fun h0 ↦ hz (ProjectiveTensor.ext h0)
  obtain ⟨N', hfin, hmem⟩ :=
    TensorProduct.exists_finite_submodule_right_of_setFinite {z.toTensorProduct}
      (Set.finite_singleton z.toTensorProduct)
  obtain ⟨u₀, hu₀⟩ := hmem rfl
  let b := Module.finBasis 𝕜 N'
  let coeff : Fin (Module.finrank 𝕜 N') → E ⊗[𝕜] N' →ₗ[𝕜] E := fun i ↦
    (TensorProduct.rid 𝕜 E).toLinearMap.comp ((b.coord i).lTensor E)
  have hexpand : ∀ w : E ⊗[𝕜] N', w = ∑ i, coeff i w ⊗ₜ[𝕜] b i := fun w ↦ by
    induction w with
    | tmul x y =>
      have hy : y = ∑ i, b.coord i y • b i := (b.sum_repr y).symm
      conv_lhs => rw [hy]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [coeff, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [← hw₁, ← hw₂]
  have hz_eq : z.toTensorProduct = ∑ i, coeff i u₀ ⊗ₜ[𝕜] (b i : F) := by
    rw [← hu₀]
    conv_lhs => rw [hexpand u₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hex_ne : ∃ i, coeff i u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    rw [hz_eq]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, TensorProduct.zero_tmul]
  obtain ⟨i₀, hi₀⟩ := hex_ne
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hi₀
  let vN : N' := ∑ i, φ (coeff i u₀) • b i
  have hvN : vN ≠ 0 := by
    intro h0
    have hcoord := congr_arg (b.coord i₀) h0
    simp only [vN, map_sum, map_smul, map_zero, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    exact hφ hcoord
  have hv : (vN : F) ≠ 0 := fun h0 ↦ hvN (Subtype.ext h0)
  obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hv
  let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
    LinearMap.mk₂ 𝕜 (fun x y ↦ φ x * ψ y)
      (fun x₁ x₂ y ↦ by rw [map_add, add_mul])
      (fun c x y ↦ by rw [map_smul, smul_eq_mul, mul_assoc]; rfl)
      (fun x y₁ y₂ ↦ by rw [map_add, mul_add])
      (fun c x y ↦ by rw [map_smul, smul_eq_mul, mul_left_comm]; rfl)
  let p : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
  let q : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp ψ.toLinearMap
  have hp : Continuous p := continuous_norm.comp φ.continuous
  have hq : Continuous q := continuous_norm.comp ψ.continuous
  let L₀ : ProjectiveTensor 𝕜 E F →ₗ[𝕜] 𝕜 :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  have hL₀_cont : Continuous L₀ := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      (norm_withSeminorms 𝕜 𝕜) L₀ fun _ ↦ ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change ‖TensorProduct.lift B u.toTensorProduct‖ ≤
      (p.projectiveTensor q) u.toTensorProduct
    have hbound : ∀ x y, (normSeminorm 𝕜 𝕜) (B x y) ≤ (1 : ℝ) * p x * q y := by
      intro x y
      simp [B, p, q, norm_mul]
    have hle := Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm 𝕜 𝕜) B
      hbound u.toTensorProduct
    simpa only [one_mul, coe_normSeminorm] using hle
  refine ⟨⟨L₀, hL₀_cont⟩, ?_⟩
  change TensorProduct.lift B z.toTensorProduct ≠ 0
  rw [hz_eq, map_sum]
  have hval : ∑ i, TensorProduct.lift B (coeff i u₀ ⊗ₜ[𝕜] (b i : F)) = ψ (vN : F) := by
    simp only [TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, vN, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul]
  rw [hval]
  exact hψ

/-- `ProjectiveTensor 𝕜 E F` is Hausdorff whenever `E` and `F` have separating continuous duals. -/
theorem ProjectiveTensor.t2Space_of_factors {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [SeparatingDual 𝕜 F] :
    T2Space (ProjectiveTensor 𝕜 E F) :=
  let _ : SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) := ProjectiveTensor.separatingDual_of_factors
  SeparatingDual.t2Space (R := 𝕜) (V := ProjectiveTensor 𝕜 E F)

/-- `ProjectiveTensor 𝕜 E F` is Hausdorff for Hausdorff locally convex spaces over `[RCLike 𝕜]`. -/
theorem ProjectiveTensor.t2Space_of_locallyConvex {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] [T2Space F] :
    T2Space (ProjectiveTensor 𝕜 E F) :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex_t2
  let _ : SeparatingDual 𝕜 F := separatingDual_of_locallyConvex_t2
  ProjectiveTensor.t2Space_of_factors

end ProjectiveSeparation

/-! ### Locally convex inductive tensor product -/

section InductiveTensorAlgebra

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex inductive tensor
product topology, i.e., the finest locally convex vector topology making the canonical bilinear
map `E × F → E ⊗[𝕜] F` separately continuous. -/
structure InductiveTensorProduct where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace InductiveTensorProduct

/-- Forget the inductive tensor topology wrapper. -/
def toEquiv : InductiveTensorProduct 𝕜 E F ≃ E ⊗[𝕜] F :=
  ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `InductiveTensorProduct 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (InductiveTensorProduct 𝕜 E F) :=
  (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the inductive tensor topology wrapper. -/
def toAddEquiv : InductiveTensorProduct 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `InductiveTensorProduct 𝕜 E F`. -/
instance instModule : Module 𝕜 (InductiveTensorProduct 𝕜 E F) :=
  (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence `InductiveTensorProduct 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : InductiveTensorProduct 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `InductiveTensorProduct 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (InductiveTensorProduct 𝕜 E F) :=
  Module.compHom (InductiveTensorProduct 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → InductiveTensorProduct 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (InductiveTensorProduct 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `InductiveTensorProduct 𝕜 E F` are equal when their underlying tensors
coincide. -/
@[ext]
theorem ext {u v : InductiveTensorProduct 𝕜 E F} (h : u.toTensorProduct = v.toTensorProduct) :
    u = v :=
  (toEquiv 𝕜 E F).injective h

@[simp] theorem equiv_apply (u : InductiveTensorProduct 𝕜 E F) :
    equiv 𝕜 E F u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl

@[simp] theorem toTensorProduct_zero : (0 : InductiveTensorProduct 𝕜 E F).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (u v : InductiveTensorProduct 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_neg (u : InductiveTensorProduct 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl

@[simp] theorem toTensorProduct_sub (u v : InductiveTensorProduct 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : InductiveTensorProduct 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl

@[simp] theorem mk_zero : (mk 0 : InductiveTensorProduct 𝕜 E F) = 0 := rfl

@[simp] theorem mk_add (u v : E ⊗[𝕜] F) :
    (mk (u + v) : InductiveTensorProduct 𝕜 E F) = mk u + mk v := rfl

@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : InductiveTensorProduct 𝕜 E F) = -mk u := rfl

@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) :
    (mk (u - v) : InductiveTensorProduct 𝕜 E F) = mk u - mk v := rfl

@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : InductiveTensorProduct 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] InductiveTensorProduct 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] InductiveTensorProduct 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Two linear maps out of `InductiveTensorProduct 𝕜 E F` agree when they agree on pure tensors. -/
@[ext]
theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : InductiveTensorProduct 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with
  | tmul x y => exact h x y
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

section Topology

variable [TopologicalSpace E] [TopologicalSpace F]

/-- A seminorm `r` on `InductiveTensorProduct 𝕜 E F` is separately continuous if `x ↦ r (x ⊗ₜ y)` is
continuous for every `y : F` and `y ↦ r (x ⊗ₜ y)` is continuous for every `x : E`. -/
def IsSeparatelyContinuousSeminorm (r : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F)) : Prop :=
  (∀ y : F, Continuous (r.comp ((tmul 𝕜 E F).flip y))) ∧
    (∀ x : E, Continuous (r.comp (tmul 𝕜 E F x)))

/-- Definitional characterization of `IsSeparatelyContinuousSeminorm`. -/
theorem isSeparatelyContinuousSeminorm_def (r : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F)) :
    IsSeparatelyContinuousSeminorm r =
      ((∀ y : F, Continuous (r.comp ((tmul 𝕜 E F).flip y))) ∧
        (∀ x : E, Continuous (r.comp (tmul 𝕜 E F x)))) := rfl

@[simp, grind =]
theorem isSeparatelyContinuousSeminorm_iff {r : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F)} :
    IsSeparatelyContinuousSeminorm r ↔
      (∀ y : F, Continuous (r.comp ((tmul 𝕜 E F).flip y))) ∧
        (∀ x : E, Continuous (r.comp (tmul 𝕜 E F x))) := Iff.rfl

variable (𝕜 E F) in
/-- The family of all separately continuous `𝕜`-seminorms on `InductiveTensorProduct 𝕜 E F`. -/
def seminormFamily :
    SeminormFamily 𝕜 (InductiveTensorProduct 𝕜 E F)
      {r : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F) // IsSeparatelyContinuousSeminorm r} :=
  fun r ↦ r.1

@[simp] theorem seminormFamily_apply
    (r : {r : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F) // IsSeparatelyContinuousSeminorm r})
    (u : InductiveTensorProduct 𝕜 E F) :
    seminormFamily 𝕜 E F r u = r.1 u := rfl

/-- The locally convex inductive tensor product topology on `InductiveTensorProduct 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InductiveTensorProduct 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `InductiveTensorProduct 𝕜 E F` carries the `WithSeminorms` topology of
`seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

/-- `InductiveTensorProduct 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (InductiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

/-- Translation-invariant uniformity on `InductiveTensorProduct 𝕜 E F`. -/
noncomputable instance instUniformSpace : UniformSpace (InductiveTensorProduct 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (InductiveTensorProduct 𝕜 E F)

/-- `InductiveTensorProduct 𝕜 E F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (InductiveTensorProduct 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication on `InductiveTensorProduct 𝕜 E F` is jointly continuous. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (InductiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- Constant scalar multiplication on `InductiveTensorProduct 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (InductiveTensorProduct 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (InductiveTensorProduct 𝕜 E F)

/-- Constant real scalar multiplication on `InductiveTensorProduct 𝕜 E F` is uniformly
continuous. -/
noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (InductiveTensorProduct 𝕜 E F) :=
  ⟨fun r ↦ by
    simpa only [← algebraMap_smul 𝕜 r] using
      uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := InductiveTensorProduct 𝕜 E F)⟩

/-- `InductiveTensorProduct 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (InductiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- `InductiveTensorProduct 𝕜 E F` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (InductiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

/-- Two continuous linear maps out of `InductiveTensorProduct 𝕜 E F` agree when they agree on pure
tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {f g : InductiveTensorProduct 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

/-- Separate continuity of `x ↦ tmul 𝕜 E F x y` for fixed `y : F`. -/
@[fun_prop]
theorem continuous_tmul_left [IsTopologicalAddGroup E] (y : F) :
    Continuous (fun x ↦ tmul 𝕜 E F x y) := by
  refine continuous_of_continuousAt_zero ((tmul 𝕜 E F).flip y) ?_
  rw [ContinuousAt, map_zero,
    (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).hasBasis_zero_ball.tendsto_right_iff]
  rintro ⟨s, ε⟩ (hε : 0 < ε)
  have hcont : Continuous ((s.sup (seminormFamily 𝕜 E F)).comp ((tmul 𝕜 E F).flip y)) := by
    change Continuous (fun x ↦ (s.sup (seminormFamily 𝕜 E F)) (tmul 𝕜 E F x y))
    have hsup : (fun x ↦ (s.sup (seminormFamily 𝕜 E F)) (tmul 𝕜 E F x y)) =
        (s.sup fun r ↦ r.1.comp ((tmul 𝕜 E F).flip y)) := by
      ext x; simp [Seminorm.finset_sup_apply]
    rw [hsup]
    exact Seminorm.continuous_finsetSup fun r _ ↦ r.2.1 y
  refine Filter.mem_of_superset (Seminorm.ball_mem_nhds hcont hε) fun x hx ↦ ?_
  simpa [Seminorm.mem_ball_zero] using hx

/-- Separate continuity of `y ↦ tmul 𝕜 E F x y` for fixed `x : E`. -/
@[fun_prop]
theorem continuous_tmul_right [IsTopologicalAddGroup F] (x : E) :
    Continuous (tmul 𝕜 E F x) := by
  refine continuous_of_continuousAt_zero (tmul 𝕜 E F x) ?_
  rw [ContinuousAt, map_zero,
    (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).hasBasis_zero_ball.tendsto_right_iff]
  rintro ⟨s, ε⟩ (hε : 0 < ε)
  have hcont : Continuous ((s.sup (seminormFamily 𝕜 E F)).comp (tmul 𝕜 E F x)) := by
    have hsup : (s.sup (seminormFamily 𝕜 E F)).comp (tmul 𝕜 E F x) =
        s.sup fun r ↦ r.1.comp (tmul 𝕜 E F x) := by
      ext y; simp [Seminorm.finset_sup_apply]
    rw [hsup]
    exact Seminorm.continuous_finsetSup fun r _ ↦ r.2.2 x
  refine Filter.mem_of_superset (Seminorm.ball_mem_nhds hcont hε) fun y hy ↦ ?_
  simpa [Seminorm.mem_ball_zero] using hy

/-- A seminorm on `InductiveTensorProduct 𝕜 E F` is continuous if and only if it is separately
continuous on pure tensors. -/
theorem continuous_seminorm_iff [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (r : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F)) :
    Continuous r ↔ IsSeparatelyContinuousSeminorm r := by
  refine ⟨fun hr ↦ ⟨fun y ↦ hr.comp (continuous_tmul_left y),
      fun x ↦ hr.comp (continuous_tmul_right x)⟩,
    fun hr ↦ (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm ⟨r, hr⟩⟩

/-- **Universal mapping property of `InductiveTensorProduct`**: a linear map `f : E ⊗_ι F → G`
into a polynormable space `G` is continuous if and only if `(x, y) ↦ f (x ⊗ₜ y)` is separately
continuous. -/
theorem continuous_iff_separatelyContinuous {G : Type*} [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [PolynormableSpace 𝕜 G] (f : InductiveTensorProduct 𝕜 E F →ₗ[𝕜] G) :
    Continuous f ↔
      (∀ y : F, Continuous fun x : E ↦ f (tmul 𝕜 E F x y)) ∧
      (∀ x : E, Continuous fun y : F ↦ f (tmul 𝕜 E F x y)) := by
  refine ⟨fun hf ↦ ⟨fun y ↦ hf.comp (continuous_tmul_left y),
      fun x ↦ hf.comp (continuous_tmul_right x)⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine WithSeminorms.continuous_of_isBounded (withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
    (PolynormableSpace.withSeminorms 𝕜 G) f fun ⟨q, hq⟩ ↦ ?_
  have hr : IsSeparatelyContinuousSeminorm (q.comp f) :=
    ⟨fun y ↦ hq.comp (h₁ y), fun x ↦ hq.comp (h₂ x)⟩
  exact ⟨{⟨q.comp f, hr⟩}, 1, fun u ↦ by simp⟩

/-- Universal continuous linear lift of a separately continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
into a polynormable space `G` through `InductiveTensorProduct 𝕜 E F`. -/
noncomputable def lift {G : Type*} [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h₁ : ∀ y : F, Continuous fun x : E ↦ B x y)
    (h₂ : ∀ x : E, Continuous (B x)) :
    InductiveTensorProduct 𝕜 E F →L[𝕜] G where
  toLinearMap := (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap
  cont := (continuous_iff_separatelyContinuous _).mpr ⟨h₁, h₂⟩

@[grind =]
theorem lift_tmul {G : Type*} [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h₁ : ∀ y : F, Continuous fun x : E ↦ B x y)
    (h₂ : ∀ x : E, Continuous (B x)) (x : E) (y : F) :
    lift B h₁ h₂ (tmul 𝕜 E F x y) = B x y := by
  simp [lift]

/-- Canonical continuous bijection `E ⊗_ι F →L[𝕜] E ⊗_π F` from the inductive to the projective
tensor product. -/
noncomputable def toProjective [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    InductiveTensorProduct 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F :=
  lift (ProjectiveTensor.tmul 𝕜 E F)
    (fun y ↦ ProjectiveTensor.continuous_tmul_left y)
    (fun x ↦ ProjectiveTensor.continuous_tmul_right x)

@[simp]
theorem toProjective_apply [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (u : InductiveTensorProduct 𝕜 E F) :
    toProjective u = ⟨u.toTensorProduct⟩ := by
  rcases u with ⟨z⟩
  induction z with
  | tmul x y => simp [toProjective, lift]
  | add z₁ z₂ hz₁ hz₂ =>
    change toProjective (mk z₁ + mk z₂) = ⟨z₁ + z₂⟩
    rw [map_add, hz₁, hz₂]; rfl

@[grind =]
theorem toProjective_tmul [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] (x : E) (y : F) :
    toProjective (tmul 𝕜 E F x y) = ProjectiveTensor.tmul 𝕜 E F x y := by
  rw [toProjective_apply]; rfl

/-- `InductiveTensorProduct.toProjective` is bijective. -/
theorem toProjective_bijective [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Function.Bijective (toProjective (𝕜 := 𝕜) (E := E) (F := F)) :=
  ⟨fun u v h ↦ ext (by simpa using congr_arg ProjectiveTensor.toTensorProduct h),
    fun ⟨z⟩ ↦ ⟨⟨z⟩, by simp⟩⟩

end Topology

end InductiveTensorProduct

end InductiveTensorAlgebra

namespace InductiveTensorProduct

section FinalTopologyIdentification

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

/-- Over `[RCLike 𝕜]`, the inductive tensor topology on `InductiveTensorProduct 𝕜 E F` equals the
final locally convex topology generated by the family of partial maps `(x, y) ↦ x ⊗ₜ y₀ + x₀ ⊗ₜ y`
indexed by `(x₀, y₀) : E × F`. -/
theorem topology_eq_finalLocallyConvexTopology :
    (InductiveTensorProduct.instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F)) =
      TauCeti.finalLocallyConvexTopology
        (fun p : E × F ↦
          ((((tmul 𝕜 E F).flip p.2).comp (LinearMap.fst 𝕜 E F)) +
            ((tmul 𝕜 E F p.1).comp (LinearMap.snd 𝕜 E F))).restrictScalars ℝ) := by
  let g : E × F → (E × F →ₗ[𝕜] InductiveTensorProduct 𝕜 E F) := fun p ↦
    (((tmul 𝕜 E F).flip p.2).comp (LinearMap.fst 𝕜 E F)) +
      ((tmul 𝕜 E F p.1).comp (LinearMap.snd 𝕜 E F))
  have hle₁ : TauCeti.finalLocallyConvexTopology (fun p ↦ (g p).restrictScalars ℝ) ≤
      InductiveTensorProduct.instTopologicalSpace := by
    have : ContinuousSMul ℝ (InductiveTensorProduct 𝕜 E F) := IsScalarTower.continuousSMul 𝕜
    rw [TauCeti.FinalLocallyConvexTopology.le_iff]
    intro p
    exact ((continuous_tmul_left p.2).comp continuous_fst).add
      ((continuous_tmul_right p.1).comp continuous_snd)
  have hle₂ : InductiveTensorProduct.instTopologicalSpace ≤
      TauCeti.finalLocallyConvexTopology (fun p ↦ (g p).restrictScalars ℝ) := by
    let tFin : TopologicalSpace (InductiveTensorProduct 𝕜 E F) :=
      TauCeti.finalLocallyConvexTopology fun p ↦ (g p).restrictScalars ℝ
    have hpoly : @PolynormableSpace 𝕜 (InductiveTensorProduct 𝕜 E F) _ _ _ tFin :=
      TauCeti.FinalLocallyConvexTopology.polynormableSpace g
    rw [← continuous_id_iff_le]
    have hws_tFin : @WithSeminorms 𝕜 (InductiveTensorProduct 𝕜 E F) _ _ _ _
        (fun q : {q : Seminorm 𝕜 (InductiveTensorProduct 𝕜 E F) // @Continuous _ _ tFin _ q} ↦ q.1)
        tFin :=
      @PolynormableSpace.withSeminorms 𝕜 (InductiveTensorProduct 𝕜 E F) _ _ _ tFin hpoly
    refine WithSeminorms.continuous_of_isBounded
      (hp := withSeminorms (𝕜 := 𝕜) (E := E) (F := F)) (hq := hws_tFin) LinearMap.id
      fun ⟨q, hq⟩ ↦ ?_
    have hq_sep : IsSeparatelyContinuousSeminorm q := by
      have hq' := (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff g q).mp hq
      refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
      · have hc := (hq' (0, y)).comp (continuous_id.prodMk continuous_const :
          Continuous fun x : E ↦ (x, (0 : F)))
        convert hc using 1
        ext x
        simp [g]
      · have hc := (hq' (x, 0)).comp (continuous_const.prodMk continuous_id :
          Continuous fun y : F ↦ ((0 : E), y))
        convert hc using 1
        ext y
        simp [g]
    exact ⟨{⟨q, hq_sep⟩}, 1, fun u ↦ by simp⟩
  exact le_antisymm hle₂ hle₁

/-- **Finest locally convex topology property**: over `[RCLike 𝕜]`, a locally convex vector
topology `t` on `InductiveTensorProduct 𝕜 E F` makes `tmul` separately continuous if and only if
the inductive tensor topology is finer than `t`. -/
theorem le_topology_iff (t : TopologicalSpace (InductiveTensorProduct 𝕜 E F))
    [@IsTopologicalAddGroup (InductiveTensorProduct 𝕜 E F) t _]
    [@ContinuousSMul ℝ (InductiveTensorProduct 𝕜 E F) _ _ t]
    [@LocallyConvexSpace ℝ (InductiveTensorProduct 𝕜 E F) _ _ _ _ t] :
    (InductiveTensorProduct.instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F)) ≤ t ↔
      (∀ y : F, @Continuous E (InductiveTensorProduct 𝕜 E F) _ t (fun x ↦ tmul 𝕜 E F x y)) ∧
      (∀ x : E, @Continuous F (InductiveTensorProduct 𝕜 E F) _ t (tmul 𝕜 E F x)) := by
  rw [InductiveTensorProduct.topology_eq_finalLocallyConvexTopology,
    TauCeti.FinalLocallyConvexTopology.le_iff]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun x ↦ ?_⟩, fun ⟨h₁, h₂⟩ p ↦ ?_⟩
  · have hc := (h (0, y)).comp (continuous_id.prodMk continuous_const :
      Continuous fun x : E ↦ (x, (0 : F)))
    convert hc using 1
    ext x; simp
  · have hc := (h (x, 0)).comp (continuous_const.prodMk continuous_id :
      Continuous fun y : F ↦ ((0 : E), y))
    convert hc using 1
    ext y; simp
  · let _ : TopologicalSpace (InductiveTensorProduct 𝕜 E F) := t
    exact ((h₁ p.2).comp continuous_fst).add ((h₂ p.1).comp continuous_snd)

end FinalTopologyIdentification

section Separation

/-- `InductiveTensorProduct 𝕜 E F` has a separating continuous dual whenever `E` and `F` do. -/
theorem separatingDual {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [SeparatingDual 𝕜 F] :
    SeparatingDual 𝕜 (InductiveTensorProduct 𝕜 E F) := by
  have _ : SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) := ProjectiveTensor.separatingDual_of_factors
  refine ⟨fun {u} hu ↦ ?_⟩
  have hne : toProjective u ≠ 0 := fun h0 ↦ hu (toProjective_bijective.1 (by simpa using h0))
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  exact ⟨φ.comp toProjective, hφ⟩

/-- `InductiveTensorProduct 𝕜 E F` is Hausdorff whenever `E` and `F` have separating continuous
duals: the identity bijection `E ⊗_ι F → E ⊗_π F` is continuous into the Hausdorff space
`E ⊗_π F`. -/
theorem t2Space {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [SeparatingDual 𝕜 F] :
    T2Space (InductiveTensorProduct 𝕜 E F) :=
  let _ : T2Space (ProjectiveTensor 𝕜 E F) := ProjectiveTensor.t2Space_of_factors
  T2Space.of_injective_continuous toProjective_bijective.1 toProjective.continuous

/-- `InductiveTensorProduct 𝕜 E F` is Hausdorff for Hausdorff locally convex spaces over
`[RCLike 𝕜]`. -/
theorem t2Space_of_locallyConvex {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] [T2Space F] :
    T2Space (InductiveTensorProduct 𝕜 E F) :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex_t2
  let _ : SeparatingDual 𝕜 F := separatingDual_of_locallyConvex_t2
  t2Space

end Separation

section MapAndComm

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃] [IsTopologicalAddGroup E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [IsTopologicalAddGroup F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]

/-- Functorial continuous linear map `f ⊗_ι g` between locally convex inductive tensor products. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    InductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] InductiveTensorProduct 𝕜 E₂ F₂ :=
  lift ((LinearMap.lcomp 𝕜 (InductiveTensorProduct 𝕜 E₂ F₂) g.toLinearMap).comp
      ((tmul 𝕜 E₂ F₂).comp f.toLinearMap))
    (fun y ↦ (continuous_tmul_left (g y)).comp f.continuous)
    (fun x ↦ (continuous_tmul_right (f x)).comp g.continuous)

@[grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := rfl

@[simp] theorem map_apply (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InductiveTensorProduct 𝕜 E₁ F₁) :
    map f g u = ⟨TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := by
  rcases u with ⟨z⟩
  induction z with
  | tmul x y => exact map_tmul f g x y
  | add z₁ z₂ hz₁ hz₂ =>
    change map f g (mk z₁ + mk z₂) = ⟨TensorProduct.map f.toLinearMap g.toLinearMap (z₁ + z₂)⟩
    rw [map_add, hz₁, hz₂, map_add]; rfl

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (InductiveTensorProduct 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_left (g : F₁ →L[𝕜] F₂) : map (0 : E₁ →L[𝕜] E₂) g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_right (f : E₁ →L[𝕜] E₂) : map f (0 : F₁ →L[𝕜] F₂) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_add_left (f₁ f₂ : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.add_tmul]

@[simp] theorem map_add_right (f : E₁ →L[𝕜] E₂) (g₁ g₂ : F₁ →L[𝕜] F₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.tmul_add]

@[simp] theorem map_smul_left [ContinuousConstSMul 𝕜 E₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map (c • f) g = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.smul_tmul']

@[simp] theorem map_smul_right [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map f (c • g) = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp

/-- Naturality of `InductiveTensorProduct.toProjective` with respect to `map`. -/
theorem toProjective_comp_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    toProjective.comp (map f g) = (ProjectiveTensor.map f g).comp toProjective :=
  continuousLinearMap_ext fun _ _ ↦ by simp

variable (𝕜 E₁ F₁) in
/-- Symmetric continuous linear isomorphism
`InductiveTensorProduct 𝕜 E₁ F₁ ≃L[𝕜] InductiveTensorProduct 𝕜 F₁ E₁`. -/
noncomputable def commCLE :
    InductiveTensorProduct 𝕜 E₁ F₁ ≃L[𝕜] InductiveTensorProduct 𝕜 F₁ E₁ :=
  let fwd : InductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] InductiveTensorProduct 𝕜 F₁ E₁ :=
    lift (tmul 𝕜 F₁ E₁).flip (fun y ↦ continuous_tmul_right y) (fun x ↦ continuous_tmul_left x)
  let bwd : InductiveTensorProduct 𝕜 F₁ E₁ →L[𝕜] InductiveTensorProduct 𝕜 E₁ F₁ :=
    lift (tmul 𝕜 E₁ F₁).flip (fun x ↦ continuous_tmul_right x) (fun y ↦ continuous_tmul_left y)
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (continuousLinearMap_ext (f := bwd.comp fwd) (g := ContinuousLinearMap.id 𝕜 _)
        fun _ _ ↦ rfl) u
    right_inv := fun v ↦ DFunLike.congr_fun
      (continuousLinearMap_ext (f := fwd.comp bwd) (g := ContinuousLinearMap.id 𝕜 _)
        fun _ _ ↦ rfl) v
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[grind =] theorem commCLE_tmul (x : E₁) (y : F₁) :
    commCLE 𝕜 E₁ F₁ (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 F₁ E₁ y x := rfl

@[simp] theorem commCLE_symm_eq : (commCLE 𝕜 E₁ F₁).symm = commCLE 𝕜 F₁ E₁ := by
  apply ContinuousLinearEquiv.ext
  funext u
  exact DFunLike.congr_fun
    (continuousLinearMap_ext
      (f := ((commCLE 𝕜 E₁ F₁).symm :
        InductiveTensorProduct 𝕜 F₁ E₁ →L[𝕜] InductiveTensorProduct 𝕜 E₁ F₁))
      (g := (commCLE 𝕜 F₁ E₁ :
        InductiveTensorProduct 𝕜 F₁ E₁ →L[𝕜] InductiveTensorProduct 𝕜 E₁ F₁))
      fun _ _ ↦ rfl) u

theorem commCLE_comp_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    (commCLE 𝕜 E₂ F₂ :
        InductiveTensorProduct 𝕜 E₂ F₂ →L[𝕜] InductiveTensorProduct 𝕜 F₂ E₂).comp (map f g) =
      (map g f).comp (commCLE 𝕜 E₁ F₁ :
        InductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] InductiveTensorProduct 𝕜 F₁ E₁) :=
  continuousLinearMap_ext fun x y ↦ by
    change commCLE 𝕜 E₂ F₂ (map f g (tmul 𝕜 E₁ F₁ x y)) =
      map g f (commCLE 𝕜 E₁ F₁ (tmul 𝕜 E₁ F₁ x y))
    rw [map_tmul, commCLE_tmul, commCLE_tmul, map_tmul]

end MapAndComm

section QuotientMapPermanence

/-- Permanence of quotient maps under the uncompleted inductive tensor product: if `q : E₁ →L[𝕜] E₂`
is a topological quotient map, then `map q (id 𝕜 F) : E₁ ⊗_ι F →L[𝕜] E₂ ⊗_ι F` is an open
surjective quotient map. -/
theorem isQuotientMap_map_id_right {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {q : E₁ →L[𝕜] E₂} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (map q (ContinuousLinearMap.id 𝕜 F)) ∧
      IsOpenMap (map q (ContinuousLinearMap.id 𝕜 F)) := by
  let T := map q (ContinuousLinearMap.id 𝕜 F)
  have hsurj : Function.Surjective T := by
    rintro ⟨z⟩
    induction z with
    | tmul x₂ y =>
      obtain ⟨x₁, rfl⟩ := hq.surjective x₂
      exact ⟨tmul 𝕜 E₁ F x₁ y, by simp [T]⟩
    | add z₁ z₂ hz₁ hz₂ =>
      obtain ⟨u₁, hu₁⟩ := hz₁
      obtain ⟨u₂, hu₂⟩ := hz₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]; rfl⟩
  let N := LinearMap.ker T.toLinearMap
  let e : (InductiveTensorProduct 𝕜 E₁ F ⧸ N) ≃ₗ[𝕜] InductiveTensorProduct 𝕜 E₂ F :=
    LinearEquiv.ofBijective (N.liftQ T.toLinearMap le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N T.toLinearMap le_rfl le_rfl),
       fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨N.mkQ x, hx⟩⟩
  have he_cont : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr T.continuous
  have _ : PolynormableSpace 𝕜 (InductiveTensorProduct 𝕜 E₁ F ⧸ N) :=
    _root_.PolynormableSpace.quotient N
  have he_symm_cont : Continuous e.symm := by
    change Continuous e.symm.toLinearMap
    rw [continuous_iff_separatelyContinuous e.symm.toLinearMap]
    refine ⟨fun y ↦ ?_, fun x₂ ↦ ?_⟩
    · rw [hq.continuous_iff]
      have hcomp : ((fun x₂ ↦ e.symm.toLinearMap (tmul 𝕜 E₂ F x₂ y)) ∘ q) =
          fun x₁ ↦ N.mkQ (tmul 𝕜 E₁ F x₁ y) := by
        ext x₁
        apply e.injective
        change e (e.symm (tmul 𝕜 E₂ F (q x₁) y)) = e (N.mkQ (tmul 𝕜 E₁ F x₁ y))
        rw [e.apply_symm_apply]
        change tmul 𝕜 E₂ F (q x₁) y = T (tmul 𝕜 E₁ F x₁ y)
        simp [T]
      rw [hcomp]
      exact N.continuous_mkQ.comp (continuous_tmul_left y)
    · obtain ⟨x₁, rfl⟩ := hq.surjective x₂
      have hcomp : (fun y ↦ e.symm.toLinearMap (tmul 𝕜 E₂ F (q x₁) y)) =
          fun y ↦ N.mkQ (tmul 𝕜 E₁ F x₁ y) := by
        ext y
        apply e.injective
        change e (e.symm (tmul 𝕜 E₂ F (q x₁) y)) = e (N.mkQ (tmul 𝕜 E₁ F x₁ y))
        rw [e.apply_symm_apply]
        change tmul 𝕜 E₂ F (q x₁) y = T (tmul 𝕜 E₁ F x₁ y)
        simp [T]
      rw [hcomp]
      exact N.continuous_mkQ.comp (continuous_tmul_right x₁)
  let homeo : (InductiveTensorProduct 𝕜 E₁ F ⧸ N) ≃ₜ InductiveTensorProduct 𝕜 E₂ F :=
    ⟨e.toEquiv, he_cont, he_symm_cont⟩
  have hT_eq : (T : InductiveTensorProduct 𝕜 E₁ F → InductiveTensorProduct 𝕜 E₂ F) =
      homeo ∘ N.mkQ := rfl
  rw [hT_eq]
  exact ⟨homeo.isQuotientMap.comp N.isQuotientMap_mkQ, homeo.isOpenMap.comp N.isOpenMap_mkQ⟩

end QuotientMapPermanence

end InductiveTensorProduct

/-! ### Completed locally convex inductive tensor product -/

section CompletedInductiveTensorSection

/-- The separated uniform completion `E ⊗̂_ι F` of `LocallyConvex.InductiveTensorProduct 𝕜 E F`. -/
abbrev CompletedInductiveTensorProduct (𝕜 E F : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformSpace.Completion (InductiveTensorProduct 𝕜 E F)

namespace CompletedInductiveTensorProduct

section Basic

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] CompletedInductiveTensorProduct 𝕜 E F`. -/
noncomputable def tmul : E →ₗ[𝕜] F →ₗ[𝕜] CompletedInductiveTensorProduct 𝕜 E F :=
  (InductiveTensorProduct.tmul 𝕜 E F).compr₂
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := InductiveTensorProduct 𝕜 E F)).toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) :
    tmul 𝕜 E F x y = ((InductiveTensorProduct.tmul 𝕜 E F x y : InductiveTensorProduct 𝕜 E F) :
      CompletedInductiveTensorProduct 𝕜 E F) := rfl

/-- Separate continuity of `x ↦ CompletedInductiveTensorProduct.tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul_left [IsTopologicalAddGroup E] (y : F) :
    Continuous (fun x ↦ tmul 𝕜 E F x y) :=
  (UniformSpace.Completion.continuous_coe _).comp (InductiveTensorProduct.continuous_tmul_left y)

/-- Separate continuity of `y ↦ CompletedInductiveTensorProduct.tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul_right [IsTopologicalAddGroup F] (x : E) :
    Continuous (tmul 𝕜 E F x) :=
  (UniformSpace.Completion.continuous_coe _).comp (InductiveTensorProduct.continuous_tmul_right x)

/-- Two continuous linear maps from `CompletedInductiveTensorProduct 𝕜 E F` into a Hausdorff space
agree when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [T2Space G] {f g : CompletedInductiveTensorProduct 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  have hz : f.comp (UniformSpace.Completion.toComplL (S := 𝕜)) =
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) :=
    InductiveTensorProduct.continuousLinearMap_ext fun x y ↦ by simpa using h x y
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using
      DFunLike.congr_fun hz a

/-- `CompletedInductiveTensorProduct 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (CompletedInductiveTensorProduct 𝕜 E F) :=
  InductiveTensorProduct.withSeminorms.polynormableSpace_completion

/-- `CompletedInductiveTensorProduct 𝕜 E F` is locally convex over `ℝ` for a normed `ℝ`-algebra
`𝕜`. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (CompletedInductiveTensorProduct 𝕜 E F) :=
  (InductiveTensorProduct.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion.toLocallyConvexSpace

/-- Universal continuous linear lift of a separately continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
into a complete Hausdorff polynormable space `G` through `CompletedInductiveTensorProduct 𝕜 E F`. -/
noncomputable def lift {G : Type*} [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
    [PolynormableSpace 𝕜 G] [CompleteSpace G] [T2Space G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h₁ : ∀ y : F, Continuous fun x : E ↦ B x y)
    (h₂ : ∀ x : E, Continuous (B x)) :
    CompletedInductiveTensorProduct 𝕜 E F →L[𝕜] G :=
  have := PolynormableSpace.continuousSMul 𝕜 G
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  (InductiveTensorProduct.lift B h₁ h₂).fromCompletion

@[grind =]
theorem lift_tmul {G : Type*} [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
    [PolynormableSpace 𝕜 G] [CompleteSpace G] [T2Space G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h₁ : ∀ y : F, Continuous fun x : E ↦ B x y)
    (h₂ : ∀ x : E, Continuous (B x)) (x : E) (y : F) :
    lift B h₁ h₂ (tmul 𝕜 E F x y) = B x y := by
  have := PolynormableSpace.continuousSMul 𝕜 G
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  simpa [lift, tmul_apply, ContinuousLinearMap.fromCompletion_apply_coe] using
    InductiveTensorProduct.lift_tmul B h₁ h₂ x y

/-- Canonical continuous linear map `E ⊗̂_ι F →L[𝕜] E ⊗̂_π F` between completions. -/
noncomputable def toProjective [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    CompletedInductiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  (InductiveTensorProduct.toProjective (𝕜 := 𝕜) (E := E) (F := F)).completion

@[simp]
theorem toProjective_coe [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (u : InductiveTensorProduct 𝕜 E F) :
    toProjective (u : CompletedInductiveTensorProduct 𝕜 E F) =
      ((InductiveTensorProduct.toProjective u : ProjectiveTensor 𝕜 E F) :
        CompletedProjectiveTensor 𝕜 E F) :=
  ContinuousLinearMap.completion_apply_coe _ u

@[grind =]
theorem toProjective_tmul [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] (x : E) (y : F) :
    toProjective (tmul 𝕜 E F x y) = CompletedProjectiveTensor.tmul 𝕜 E F x y := by
  simp [tmul_apply, CompletedProjectiveTensor.tmul_apply]

end Basic

section CompletionEmbedding

/-- When `E` and `F` have separating continuous duals, the canonical map into the completion
`InductiveTensorProduct 𝕜 E F → CompletedInductiveTensorProduct 𝕜 E F` is a dense topological
embedding. -/
theorem isEmbedding_toCompl {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [SeparatingDual 𝕜 F] :
    Topology.IsEmbedding
        ((↑) : InductiveTensorProduct 𝕜 E F → CompletedInductiveTensorProduct 𝕜 E F) ∧
      DenseRange ((↑) : InductiveTensorProduct 𝕜 E F → CompletedInductiveTensorProduct 𝕜 E F) := by
  have _ : T2Space (InductiveTensorProduct 𝕜 E F) := InductiveTensorProduct.t2Space
  exact ⟨UniformSpace.Completion.isDenseInducing_coe.isInducing.isEmbedding,
    UniformSpace.Completion.denseRange_coe⟩

end CompletionEmbedding

section MapAndComm

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃] [IsTopologicalAddGroup E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [IsTopologicalAddGroup F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]

/-- Functorial continuous linear extension
`f ⊗̂_ι g : CompletedInductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜]`
`CompletedInductiveTensorProduct 𝕜 E₂ F₂`. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    CompletedInductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] CompletedInductiveTensorProduct 𝕜 E₂ F₂ :=
  (InductiveTensorProduct.map f g).completion

@[simp] theorem map_coe (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InductiveTensorProduct 𝕜 E₁ F₁) :
    map f g (u : CompletedInductiveTensorProduct 𝕜 E₁ F₁) =
      ((InductiveTensorProduct.map f g u : InductiveTensorProduct 𝕜 E₂ F₂) :
        CompletedInductiveTensorProduct 𝕜 E₂ F₂) :=
  ContinuousLinearMap.completion_apply_coe _ u

@[grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by
  simp [tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (CompletedInductiveTensorProduct 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_left (g : F₁ →L[𝕜] F₂) : map (0 : E₁ →L[𝕜] E₂) g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_right (f : E₁ →L[𝕜] E₂) : map f (0 : F₁ →L[𝕜] F₂) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Naturality of `CompletedInductiveTensorProduct.toProjective` with respect to `map`. -/
theorem toProjective_comp_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    toProjective.comp (map f g) = (CompletedProjectiveTensor.map f g).comp toProjective :=
  continuousLinearMap_ext fun _ _ ↦ by simp

variable (𝕜 E₁ F₁) in
/-- Symmetric continuous linear isomorphism
`CompletedInductiveTensorProduct 𝕜 E₁ F₁ ≃L[𝕜] CompletedInductiveTensorProduct 𝕜 F₁ E₁`. -/
noncomputable def commCLE :
    CompletedInductiveTensorProduct 𝕜 E₁ F₁ ≃L[𝕜] CompletedInductiveTensorProduct 𝕜 F₁ E₁ :=
  let fwd := (InductiveTensorProduct.commCLE 𝕜 E₁ F₁ :
    InductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] InductiveTensorProduct 𝕜 F₁ E₁).completion
  let bwd := (InductiveTensorProduct.commCLE 𝕜 F₁ E₁ :
    InductiveTensorProduct 𝕜 F₁ E₁ →L[𝕜] InductiveTensorProduct 𝕜 E₁ F₁).completion
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (continuousLinearMap_ext (f := bwd.comp fwd) (g := ContinuousLinearMap.id 𝕜 _)
        fun x y ↦ by
          change bwd (fwd (tmul 𝕜 E₁ F₁ x y)) = tmul 𝕜 E₁ F₁ x y
          rw [tmul_apply, ContinuousLinearMap.completion_apply_coe,
            ContinuousLinearMap.completion_apply_coe]
          change ((InductiveTensorProduct.commCLE 𝕜 F₁ E₁
              (InductiveTensorProduct.commCLE 𝕜 E₁ F₁ (InductiveTensorProduct.tmul 𝕜 E₁ F₁ x y)) :
            InductiveTensorProduct 𝕜 E₁ F₁) : CompletedInductiveTensorProduct 𝕜 E₁ F₁) = _
          rw [InductiveTensorProduct.commCLE_tmul, InductiveTensorProduct.commCLE_tmul]) u
    right_inv := fun v ↦ DFunLike.congr_fun
      (continuousLinearMap_ext (f := fwd.comp bwd) (g := ContinuousLinearMap.id 𝕜 _)
        fun y x ↦ by
          change fwd (bwd (tmul 𝕜 F₁ E₁ y x)) = tmul 𝕜 F₁ E₁ y x
          rw [tmul_apply, ContinuousLinearMap.completion_apply_coe,
            ContinuousLinearMap.completion_apply_coe]
          change ((InductiveTensorProduct.commCLE 𝕜 E₁ F₁
              (InductiveTensorProduct.commCLE 𝕜 F₁ E₁ (InductiveTensorProduct.tmul 𝕜 F₁ E₁ y x)) :
            InductiveTensorProduct 𝕜 F₁ E₁) : CompletedInductiveTensorProduct 𝕜 F₁ E₁) = _
          rw [InductiveTensorProduct.commCLE_tmul, InductiveTensorProduct.commCLE_tmul]) v
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[grind =] theorem commCLE_tmul (x : E₁) (y : F₁) :
    commCLE 𝕜 E₁ F₁ (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 F₁ E₁ y x := by
  change (InductiveTensorProduct.commCLE 𝕜 E₁ F₁ :
      InductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] InductiveTensorProduct 𝕜 F₁ E₁).completion
      (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 F₁ E₁ y x
  rw [tmul_apply, ContinuousLinearMap.completion_apply_coe]
  change ((InductiveTensorProduct.commCLE 𝕜 E₁ F₁ (InductiveTensorProduct.tmul 𝕜 E₁ F₁ x y) :
    InductiveTensorProduct 𝕜 F₁ E₁) : CompletedInductiveTensorProduct 𝕜 F₁ E₁) = _
  rw [InductiveTensorProduct.commCLE_tmul]; rfl

@[simp] theorem commCLE_symm_eq : (commCLE 𝕜 E₁ F₁).symm = commCLE 𝕜 F₁ E₁ := by
  ext v
  exact DFunLike.congr_fun
    (continuousLinearMap_ext
      (f := ((commCLE 𝕜 E₁ F₁).symm :
        CompletedInductiveTensorProduct 𝕜 F₁ E₁ →L[𝕜] CompletedInductiveTensorProduct 𝕜 E₁ F₁))
      (g := (commCLE 𝕜 F₁ E₁ :
        CompletedInductiveTensorProduct 𝕜 F₁ E₁ →L[𝕜] CompletedInductiveTensorProduct 𝕜 E₁ F₁))
      fun _ _ ↦ rfl) v

theorem commCLE_comp_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    (commCLE 𝕜 E₂ F₂ :
        CompletedInductiveTensorProduct 𝕜 E₂ F₂ →L[𝕜]
          CompletedInductiveTensorProduct 𝕜 F₂ E₂).comp
        (map f g) =
      (map g f).comp (commCLE 𝕜 E₁ F₁ :
        CompletedInductiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] CompletedInductiveTensorProduct 𝕜 F₁ E₁) :=
  continuousLinearMap_ext fun x y ↦ by
    change commCLE 𝕜 E₂ F₂ (map f g (tmul 𝕜 E₁ F₁ x y)) =
      map g f (commCLE 𝕜 E₁ F₁ (tmul 𝕜 E₁ F₁ x y))
    rw [map_tmul, commCLE_tmul, commCLE_tmul, map_tmul]

end MapAndComm

end CompletedInductiveTensorProduct

end CompletedInductiveTensorSection

/-! ### Coincidence of inductive and projective tensor products for Fréchet spaces -/

section FrechetCoincidence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]

/-- **Fréchet coincidence (uncompleted)**: for Fréchet spaces `E` and `F`, the canonical map
`E ⊗_ι F → E ⊗_π F` is a linear topological isomorphism. -/
noncomputable def InductiveTensorProduct.toProjectiveCLE :
    InductiveTensorProduct 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F :=
  have := hE.isUniformAddGroup
  have := hF.isUniformAddGroup
  let fwd := InductiveTensorProduct.toProjective (𝕜 := 𝕜) (E := E) (F := F)
  let hjoint : Continuous fun z : E × F ↦ InductiveTensorProduct.tmul 𝕜 E F z.1 z.2 :=
    LinearMap.continuous_uncurry_of_frechet_polynormable (InductiveTensorProduct.tmul 𝕜 E F)
      (fun y ↦ InductiveTensorProduct.continuous_tmul_left y)
      (fun x ↦ InductiveTensorProduct.continuous_tmul_right x)
  let bwd : ProjectiveTensor 𝕜 E F →L[𝕜] InductiveTensorProduct 𝕜 E F :=
    ProjectiveTensor.liftContinuousBilin (InductiveTensorProduct.tmul 𝕜 E F) hjoint
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (InductiveTensorProduct.continuousLinearMap_ext (f := bwd.comp fwd)
        (g := ContinuousLinearMap.id 𝕜 _)
        fun x y ↦ by
          change bwd (fwd (InductiveTensorProduct.tmul 𝕜 E F x y)) =
            InductiveTensorProduct.tmul 𝕜 E F x y
          rw [InductiveTensorProduct.toProjective_tmul]
          exact ProjectiveTensor.liftContinuousBilin_tmul _ _ x y) u
    right_inv := fun v ↦ DFunLike.congr_fun
      (ProjectiveTensor.continuousLinearMap_ext (f := fwd.comp bwd)
        (g := ContinuousLinearMap.id 𝕜 _)
        fun x y ↦ by
          change fwd (bwd (ProjectiveTensor.tmul 𝕜 E F x y)) = ProjectiveTensor.tmul 𝕜 E F x y
          rw [ProjectiveTensor.liftContinuousBilin_tmul]
          exact InductiveTensorProduct.toProjective_tmul x y) v
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[grind =]
theorem InductiveTensorProduct.toProjectiveCLE_tmul (x : E) (y : F) :
    InductiveTensorProduct.toProjectiveCLE (InductiveTensorProduct.tmul 𝕜 E F x y) =
      ProjectiveTensor.tmul 𝕜 E F x y := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  exact InductiveTensorProduct.toProjective_tmul x y

@[grind =]
theorem InductiveTensorProduct.toProjectiveCLE_symm_tmul (x : E) (y : F) :
    (InductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm
        (ProjectiveTensor.tmul 𝕜 E F x y) =
      InductiveTensorProduct.tmul 𝕜 E F x y := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  exact (InductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm_apply_eq.mpr
    (InductiveTensorProduct.toProjectiveCLE_tmul x y).symm

/-- **Fréchet coincidence (completed)**: for Fréchet spaces `E` and `F`, the canonical map
`E ⊗̂_ι F → E ⊗̂_π F` between completions is a linear topological isomorphism. -/
noncomputable def CompletedInductiveTensorProduct.toProjectiveCLE :
    CompletedInductiveTensorProduct 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  have := hE.isUniformAddGroup
  have := hF.isUniformAddGroup
  let e := InductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)
  let fwd := (e : InductiveTensorProduct 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F).completion
  let bwd := (e.symm : ProjectiveTensor 𝕜 E F →L[𝕜] InductiveTensorProduct 𝕜 E F).completion
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (CompletedInductiveTensorProduct.continuousLinearMap_ext (f := bwd.comp fwd)
        (g := ContinuousLinearMap.id 𝕜 _) fun x y ↦ by
          change bwd (fwd (CompletedInductiveTensorProduct.tmul 𝕜 E F x y)) =
            CompletedInductiveTensorProduct.tmul 𝕜 E F x y
          rw [CompletedInductiveTensorProduct.tmul_apply, ContinuousLinearMap.completion_apply_coe,
            ContinuousLinearMap.completion_apply_coe]
          change ((e.symm (e (InductiveTensorProduct.tmul 𝕜 E F x y)) :
            InductiveTensorProduct 𝕜 E F) : CompletedInductiveTensorProduct 𝕜 E F) = _
          rw [e.symm_apply_apply]) u
    right_inv := fun v ↦ DFunLike.congr_fun
      (CompletedProjectiveTensor.continuousLinearMap_ext (f := fwd.comp bwd)
        (g := ContinuousLinearMap.id 𝕜 _) fun x y ↦ by
          change fwd (bwd (CompletedProjectiveTensor.tmul 𝕜 E F x y)) =
            CompletedProjectiveTensor.tmul 𝕜 E F x y
          rw [CompletedProjectiveTensor.tmul_apply, ContinuousLinearMap.completion_apply_coe,
            ContinuousLinearMap.completion_apply_coe]
          change ((e (e.symm (ProjectiveTensor.tmul 𝕜 E F x y)) :
            ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) = _
          rw [e.apply_symm_apply]) v
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[grind =]
theorem CompletedInductiveTensorProduct.toProjectiveCLE_tmul (x : E) (y : F) :
    CompletedInductiveTensorProduct.toProjectiveCLE
        (CompletedInductiveTensorProduct.tmul 𝕜 E F x y) =
      CompletedProjectiveTensor.tmul 𝕜 E F x y := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  change (InductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F) :
      InductiveTensorProduct 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F).completion
      (CompletedInductiveTensorProduct.tmul 𝕜 E F x y) =
    CompletedProjectiveTensor.tmul 𝕜 E F x y
  rw [CompletedInductiveTensorProduct.tmul_apply, ContinuousLinearMap.completion_apply_coe]
  change ((InductiveTensorProduct.toProjectiveCLE (InductiveTensorProduct.tmul 𝕜 E F x y) :
    ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) = _
  rw [InductiveTensorProduct.toProjectiveCLE_tmul]; rfl

@[grind =]
theorem CompletedInductiveTensorProduct.toProjectiveCLE_symm_tmul (x : E) (y : F) :
    (CompletedInductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm
        (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      CompletedInductiveTensorProduct.tmul 𝕜 E F x y := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  change ((InductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm :
      ProjectiveTensor 𝕜 E F →L[𝕜] InductiveTensorProduct 𝕜 E F).completion
      (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
    CompletedInductiveTensorProduct.tmul 𝕜 E F x y
  rw [CompletedProjectiveTensor.tmul_apply, ContinuousLinearMap.completion_apply_coe]
  change (((InductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm
      (ProjectiveTensor.tmul 𝕜 E F x y) :
    InductiveTensorProduct 𝕜 E F) : CompletedInductiveTensorProduct 𝕜 E F) = _
  rw [InductiveTensorProduct.toProjectiveCLE_symm_tmul]; rfl

@[simp]
theorem CompletedInductiveTensorProduct.toProjectiveCLE_apply
    (u : CompletedInductiveTensorProduct 𝕜 E F) :
    CompletedInductiveTensorProduct.toProjectiveCLE u =
      have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
      CompletedInductiveTensorProduct.toProjective u := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  exact DFunLike.congr_fun
    (CompletedInductiveTensorProduct.continuousLinearMap_ext
      (f := (CompletedInductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F) :
        CompletedInductiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 E F))
      (g := CompletedInductiveTensorProduct.toProjective)
      fun x y ↦ by
        change CompletedInductiveTensorProduct.toProjectiveCLE
            (CompletedInductiveTensorProduct.tmul 𝕜 E F x y) =
          CompletedInductiveTensorProduct.toProjective
            (CompletedInductiveTensorProduct.tmul 𝕜 E F x y)
        rw [CompletedInductiveTensorProduct.toProjectiveCLE_tmul,
          CompletedInductiveTensorProduct.toProjective_tmul]) u

/-- Naturality of `CompletedInductiveTensorProduct.toProjectiveCLE` with respect to `map`. -/
theorem CompletedInductiveTensorProduct.toProjectiveCLE_comp_map
    {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [UniformSpace E'] [hE' : IsFrechetSpace 𝕜 E']
    [AddCommGroup F'] [Module 𝕜 F'] [UniformSpace F'] [hF' : IsFrechetSpace 𝕜 F']
    (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
    have := hE'.isUniformAddGroup; have := hF'.isUniformAddGroup
    (CompletedInductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E') (F := F') :
      CompletedInductiveTensorProduct 𝕜 E' F' →L[𝕜] CompletedProjectiveTensor 𝕜 E' F').comp
        (CompletedInductiveTensorProduct.map f g) =
      (CompletedProjectiveTensor.map f g).comp
        (CompletedInductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F) :
          CompletedInductiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 E F) := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  have := hE'.isUniformAddGroup; have := hF'.isUniformAddGroup
  exact CompletedInductiveTensorProduct.continuousLinearMap_ext fun x y ↦ by simp

end FrechetCoincidence

end LocallyConvex

/-- The completed inductive tensor product of two Fréchet spaces is a Fréchet space. -/
theorem IsFrechetSpace.completedInductiveTensorProduct {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F] :
    IsFrechetSpace 𝕜 (LocallyConvex.CompletedInductiveTensorProduct 𝕜 E F) := by
  have hP : IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    IsFrechetSpace.completedProjectiveTensor
  let e := LocallyConvex.CompletedInductiveTensorProduct.toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)
  obtain ⟨p, -, hp⟩ := hP.exists_monotone_nat
  have hw : WithSeminorms (fun n ↦ (p n).comp e.toLinearMap) :=
    e.toHomeomorph.isInducing.withSeminorms hp
  exact IsFrechetSpace.of_withSeminorms hw
