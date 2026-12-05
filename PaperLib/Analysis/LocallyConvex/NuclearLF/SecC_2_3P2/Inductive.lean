/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Injective
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Universal
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import TauCeti.Analysis.LocallyConvex.Barrelled

/-!
# Separately Continuous & Hypocontinuous Bilinear Maps and Inductive Tensor Products

Separately continuous and hypocontinuous bilinear maps, the locally convex inductive tensor
product `LocallyConvex.InductiveTensor 𝕜 E F` ($E \otimes_\iota F$), its universal property, its
characterization as a final locally convex topology, Hausdorffness, its coincidence with
`LocallyConvex.ProjectiveTensor 𝕜 E F` on barrelled first-countable and Fréchet spaces, and its
separated uniform completion `LocallyConvex.CompletedInductiveTensor 𝕜 E F`.

## Main declarations

- **Separately continuous and hypocontinuous bilinear maps**:
  `LinearMap.IsSeparatelyContinuous`, `LinearMap.separatelyContinuousBilinearSubmodule`,
  `LinearMap.IsHypocontinuousLeft`, `LinearMap.IsHypocontinuousRight`,
  `LinearMap.IsHypocontinuous`, `LinearMap.isHypocontinuousRight_of_barrelledSpace`,
  `LinearMap.isHypocontinuous_of_barrelledSpace`,
  `LinearMap.tendsto_zero_of_isSeparatelyContinuous_of_barrelledSpace`, and
  `LinearMap.continuous_uncurry_of_isFrechetSpace`.
- **Locally convex inductive tensor product**: `LocallyConvex.InductiveTensor` (`equiv`, `tmul`,
  `IsSeparatelyContinuousSeminorm`, `seminormFamily`, `withSeminorms`,
  `isSeparatelyContinuous_tmul`, `continuous_seminorm_iff`), universal property (`lift`,
  `continuous_lift_iff`, `continuousLinearMapEquivBilinear`, `strongDualEquivBilinear`,
  `topology_unique`, `topology_eq_finalLocallyConvexTopology`, `topology_le_iff`), functoriality
  and symmetry (`map`, `commCLE`), comparison with the projective tensor product and Hausdorffness
  (`toProjectiveTensor`, `bijective_toProjectiveTensor`, `t2Space`), and barrelled/Fréchet
  coincidence (`continuous_tmul_of_barrelledSpace`, `equivProjectiveTensorOfBarrelled`,
  `equivProjectiveTensorOfFrechet`).
- **Completed inductive tensor product**: `LocallyConvex.CompletedInductiveTensor` (`tmul`,
  `lift`, `map`, `commCLE`, `toCompletedProjectiveTensor`,
  `equivCompletedProjectiveTensorOfBarrelled`, `equivCompletedProjectiveTensorOfFrechet`).

## Source correspondence

- Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Ch. I, §3, No. 1,
  Prop. 13 & Def. 3, and Schaefer, *Topological Vector Spaces*, Ch. III, pp. 96–98:
  separately continuous and hypocontinuous bilinear maps, locally convex inductive tensor product
  $E \otimes_\iota F$, Hausdorffness via $E \otimes_\iota F \to E \otimes_\pi F$, and coincidence
  $E \otimes_\iota F \cong E \otimes_\pi F$ for Fréchet spaces.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped NNReal TensorProduct Uniformity

/-! ### Separately continuous and hypocontinuous bilinear maps -/

namespace LinearMap

section SeparatelyContinuous

variable {𝕜 E F G : Type*} [CommSemiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]

/-- A bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` is **separately continuous** if both partial maps
`x ↦ B x y` (for each `y : F`) and `y ↦ B x y` (for each `x : E`) are continuous. -/
def IsSeparatelyContinuous (B : E →ₗ[𝕜] F →ₗ[𝕜] G) : Prop :=
  (∀ y : F, Continuous fun x : E ↦ B x y) ∧ (∀ x : E, Continuous (B x))

/-- Definitional unfolding of `LinearMap.IsSeparatelyContinuous`. -/
theorem isSeparatelyContinuous_def (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    B.IsSeparatelyContinuous =
      ((∀ y : F, Continuous fun x : E ↦ B x y) ∧ (∀ x : E, Continuous (B x))) := rfl

@[simp, grind =] theorem isSeparatelyContinuous_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B.IsSeparatelyContinuous ↔
      (∀ y : F, Continuous fun x : E ↦ B x y) ∧ (∀ x : E, Continuous (B x)) := Iff.rfl

/-- Continuity in the first argument of a separately continuous bilinear map. -/
@[fun_prop] theorem IsSeparatelyContinuous.continuous_left {B : E →ₗ[𝕜] F →ₗ[𝕜] G}
    (hB : B.IsSeparatelyContinuous) (y : F) : Continuous fun x : E ↦ B x y := hB.1 y

/-- Continuity in the second argument of a separately continuous bilinear map. -/
@[fun_prop] theorem IsSeparatelyContinuous.continuous_right {B : E →ₗ[𝕜] F →ₗ[𝕜] G}
    (hB : B.IsSeparatelyContinuous) (x : E) : Continuous (B x) := hB.2 x

/-- Flipping arguments preserves separate continuity. -/
theorem IsSeparatelyContinuous.flip {B : E →ₗ[𝕜] F →ₗ[𝕜] G} (hB : B.IsSeparatelyContinuous) :
    B.flip.IsSeparatelyContinuous := ⟨hB.2, hB.1⟩

/-- Every jointly continuous bilinear map is separately continuous. -/
theorem IsSeparatelyContinuous.of_continuous_uncurry {B : E →ₗ[𝕜] F →ₗ[𝕜] G}
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) : B.IsSeparatelyContinuous :=
  ⟨fun _ ↦ hB.comp (continuous_id.prodMk continuous_const),
    fun _ ↦ hB.comp (continuous_const.prodMk continuous_id)⟩

variable (𝕜 E F G) in
/-- The `𝕜`-submodule of separately continuous bilinear maps `E →ₗ[𝕜] F →ₗ[𝕜] G`. -/
def separatelyContinuousBilinearSubmodule [ContinuousAdd G] [ContinuousConstSMul 𝕜 G] :
    Submodule 𝕜 (E →ₗ[𝕜] F →ₗ[𝕜] G) where
  carrier := {B | B.IsSeparatelyContinuous}
  add_mem' {_ _} h₁ h₂ := ⟨fun y ↦ (h₁.1 y).add (h₂.1 y), fun x ↦ (h₁.2 x).add (h₂.2 x)⟩
  zero_mem' := ⟨fun _ ↦ continuous_const, fun _ ↦ continuous_const⟩
  smul_mem' c {_} hB := ⟨fun y ↦ (hB.1 y).const_smul c, fun x ↦ (hB.2 x).const_smul c⟩

@[simp, grind =] theorem mem_separatelyContinuousBilinearSubmodule_iff
    [ContinuousAdd G] [ContinuousConstSMul 𝕜 G] {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B ∈ separatelyContinuousBilinearSubmodule 𝕜 E F G ↔ B.IsSeparatelyContinuous := Iff.rfl

end SeparatelyContinuous

section HypocontinuousDefs

variable {𝕜 E F G : Type*} [SeminormedCommRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
  [AddCommMonoid G] [Module 𝕜 G] [UniformSpace G]

/-- A bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` is **left-hypocontinuous** if for every von Neumann
bounded subset `A ⊆ E`, the family `{B x | x ∈ A}` is uniformly equicontinuous on `F`. -/
def IsHypocontinuousLeft [TopologicalSpace E] [UniformSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) : Prop :=
  ∀ A : Set E, IsVonNBounded 𝕜 A → UniformEquicontinuous fun (x : A) (y : F) ↦ B x.1 y

/-- Definitional unfolding of `LinearMap.IsHypocontinuousLeft`. -/
theorem isHypocontinuousLeft_def [TopologicalSpace E] [UniformSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    B.IsHypocontinuousLeft =
      (∀ A : Set E, IsVonNBounded 𝕜 A →
        UniformEquicontinuous fun (x : A) (y : F) ↦ B x.1 y) := rfl

@[simp, grind =] theorem isHypocontinuousLeft_iff [TopologicalSpace E] [UniformSpace F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B.IsHypocontinuousLeft ↔
      ∀ A : Set E, IsVonNBounded 𝕜 A → UniformEquicontinuous fun (x : A) (y : F) ↦ B x.1 y :=
  Iff.rfl

/-- A bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` is **right-hypocontinuous** if for every von Neumann
bounded subset `C ⊆ F`, the family `{B · y | y ∈ C}` is uniformly equicontinuous on `E`. -/
def IsHypocontinuousRight [UniformSpace E] [TopologicalSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) : Prop :=
  ∀ C : Set F, IsVonNBounded 𝕜 C → UniformEquicontinuous fun (y : C) (x : E) ↦ B x y.1

/-- Definitional unfolding of `LinearMap.IsHypocontinuousRight`. -/
theorem isHypocontinuousRight_def [UniformSpace E] [TopologicalSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    B.IsHypocontinuousRight =
      (∀ C : Set F, IsVonNBounded 𝕜 C →
        UniformEquicontinuous fun (y : C) (x : E) ↦ B x y.1) := rfl

@[simp, grind =] theorem isHypocontinuousRight_iff [UniformSpace E] [TopologicalSpace F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B.IsHypocontinuousRight ↔
      ∀ C : Set F, IsVonNBounded 𝕜 C → UniformEquicontinuous fun (y : C) (x : E) ↦ B x y.1 :=
  Iff.rfl

/-- A bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` is **hypocontinuous** if it is both left-hypocontinuous
and right-hypocontinuous. -/
def IsHypocontinuous [UniformSpace E] [UniformSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) : Prop :=
  B.IsHypocontinuousLeft ∧ B.IsHypocontinuousRight

/-- Definitional unfolding of `LinearMap.IsHypocontinuous`. -/
theorem isHypocontinuous_def [UniformSpace E] [UniformSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    B.IsHypocontinuous = (B.IsHypocontinuousLeft ∧ B.IsHypocontinuousRight) := rfl

@[simp, grind =] theorem isHypocontinuous_iff [UniformSpace E] [UniformSpace F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B.IsHypocontinuous ↔ B.IsHypocontinuousLeft ∧ B.IsHypocontinuousRight := Iff.rfl

end HypocontinuousDefs

section BarrelledAndFrechet

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]

/-- **Right-hypocontinuity on barrelled spaces**: every separately continuous bilinear map from
`E × F` into a polynormable space `G`, with `E` barrelled, is right-hypocontinuous. -/
theorem isHypocontinuousRight_of_barrelledSpace
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    [TopologicalSpace F] [UniformSpace G] [IsUniformAddGroup G] [PolynormableSpace 𝕜 G]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} (hB : B.IsSeparatelyContinuous) : B.IsHypocontinuousRight := by
  intro C hC
  let 𝓕 : C → E →L[𝕜] G := fun y ↦ ⟨B.flip y.1, hB.1 y.1⟩
  have hbdd : ∀ x : E, IsVonNBounded 𝕜 (Set.range fun y : C ↦ 𝓕 y x) := fun x ↦ by
    let Bx : F →L[𝕜] G := ⟨B x, hB.2 x⟩
    have hrange : Set.range (fun y : C ↦ 𝓕 y x) = Bx '' C :=
      Set.ext fun z ↦ ⟨by rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
        by rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩⟩
    rw [hrange]; exact hC.image Bx
  exact PolynormableSpace.banach_steinhaus hbdd

/-- **Hypocontinuity on barrelled spaces**: every separately continuous bilinear map from the
product of two barrelled spaces into a polynormable space is hypocontinuous. -/
theorem isHypocontinuous_of_barrelledSpace
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F] [BarrelledSpace 𝕜 F]
    [UniformSpace G] [IsUniformAddGroup G] [PolynormableSpace 𝕜 G]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} (hB : B.IsSeparatelyContinuous) : B.IsHypocontinuous :=
  ⟨isHypocontinuousRight_of_barrelledSpace hB.flip, isHypocontinuousRight_of_barrelledSpace hB⟩

/-- **Joint null-sequence convergence for separately continuous bilinear maps**: if `E` is
barrelled, `G` is polynormable, `B : E →ₗ[𝕜] F →ₗ[𝕜] G` is separately continuous, and `u → 0`,
`v → 0`, then `B (u m) (v m) → 0`. -/
theorem tendsto_zero_of_isSeparatelyContinuous_of_barrelledSpace
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    [TopologicalSpace F] [TopologicalSpace G] [PolynormableSpace 𝕜 G]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} (hB : B.IsSeparatelyContinuous) {u : ℕ → E} {v : ℕ → F}
    (hu : Tendsto u atTop (𝓝 (0 : E))) (hv : Tendsto v atTop (𝓝 (0 : F))) :
    Tendsto (fun m ↦ B (u m) (v m)) atTop (𝓝 (0 : G)) := by
  have : IsTopologicalAddGroup G := PolynormableSpace.isTopologicalAddGroup 𝕜 G
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  let T : ℕ → E →L[𝕜] G := fun m ↦ ⟨B.flip (v m), hB.1 (v m)⟩
  have hT_apply (m : ℕ) (x : E) : T m x = B x (v m) := rfl
  have hT : UniformEquicontinuous ((↑) ∘ T) := PolynormableSpace.banach_steinhaus fun x ↦ by
    have hxv : Tendsto (fun m ↦ B x (v m)) atTop (𝓝 (0 : G)) := by
      simpa only [Function.comp_def, map_zero] using ((hB.2 x).tendsto 0).comp hv
    exact hxv.isVonNBounded_range 𝕜
  rw [nhds_eq_comap_uniformity, tendsto_comap_iff]
  intro V hV
  refine (hu.eventually (hT.equicontinuous 0 V hV)).mono fun m hm ↦ ?_
  simpa only [Function.comp_apply, hT_apply, map_zero, LinearMap.zero_apply] using hm m

/-- **Joint continuity on Fréchet spaces**: every separately continuous bilinear map from the
product of two Fréchet spaces into a polynormable space is jointly continuous. -/
theorem continuous_uncurry_of_isFrechetSpace
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    [TopologicalSpace G] [PolynormableSpace 𝕜 G]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] G} (hB : B.IsSeparatelyContinuous) :
    Continuous fun z : E × F ↦ B z.1 z.2 := by
  have : IsUniformAddGroup E := hE.isUniformAddGroup
  have : BarrelledSpace 𝕜 E := hE.barrelledSpace
  have : FirstCountableTopology E := hE.firstCountableTopology
  have : IsUniformAddGroup F := hF.isUniformAddGroup
  have : FirstCountableTopology F := hF.firstCountableTopology
  have : IsTopologicalAddGroup G := PolynormableSpace.isTopologicalAddGroup 𝕜 G
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  exact continuous_uncurry_of_barrelledSpace B hB.1 hB.2

end BarrelledAndFrechet

end LinearMap

/-! ### Locally convex inductive tensor product `E ⊗_ι F` -/

namespace LocallyConvex

section InductiveTensorAlgebra

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex inductive tensor
topology generated by all separately continuous `𝕜`-seminorms. -/
structure InductiveTensor where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace InductiveTensor

/-- Forget the inductive tensor topology wrapper. -/
def toEquiv : InductiveTensor 𝕜 E F ≃ E ⊗[𝕜] F := ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `InductiveTensor 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (InductiveTensor 𝕜 E F) := (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the inductive tensor topology wrapper. -/
def toAddEquiv : InductiveTensor 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `InductiveTensor 𝕜 E F`. -/
instance instModule : Module 𝕜 (InductiveTensor 𝕜 E F) := (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence `InductiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : InductiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `InductiveTensor 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (InductiveTensor 𝕜 E F) :=
  Module.compHom (InductiveTensor 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → InductiveTensor 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (InductiveTensor 𝕜 E F) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `InductiveTensor 𝕜 E F` are equal when their underlying tensors coincide. -/
@[ext] theorem ext {u v : InductiveTensor 𝕜 E F}
    (h : u.toTensorProduct = v.toTensorProduct) : u = v := (toEquiv 𝕜 E F).injective h

@[simp] theorem equiv_apply (u : InductiveTensor 𝕜 E F) : equiv 𝕜 E F u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl

@[simp] theorem toTensorProduct_zero : (0 : InductiveTensor 𝕜 E F).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (u v : InductiveTensor 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_neg (u : InductiveTensor 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl

@[simp] theorem toTensorProduct_sub (u v : InductiveTensor 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : InductiveTensor 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl

@[simp] theorem mk_zero : (mk 0 : InductiveTensor 𝕜 E F) = 0 := rfl

@[simp] theorem mk_add (u v : E ⊗[𝕜] F) : (mk (u + v) : InductiveTensor 𝕜 E F) = mk u + mk v := rfl

@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : InductiveTensor 𝕜 E F) = -mk u := rfl

@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) : (mk (u - v) : InductiveTensor 𝕜 E F) = mk u - mk v := rfl

@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : InductiveTensor 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] InductiveTensor 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] InductiveTensor 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap

/-- Evaluation of `InductiveTensor.tmul` on a pair of vectors. -/
theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Two linear maps out of `InductiveTensor 𝕜 E F` agree when they agree on pure tensors. -/
@[ext] theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : InductiveTensor 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with | tmul x y => exact h x y | add u v hu hv => simp only [mk_add, map_add, hu, hv]

/-! ### Separately continuous seminorms, inductive topology, universal property & comparison -/

section Topology

variable [TopologicalSpace E] [TopologicalSpace F]

/-- A `𝕜`-seminorm `r` on `InductiveTensor 𝕜 E F` is **separately continuous** if both partial
maps `x ↦ r (tmul 𝕜 E F x y)` and `y ↦ r (tmul 𝕜 E F x y)` are continuous. -/
def IsSeparatelyContinuousSeminorm (r : Seminorm 𝕜 (InductiveTensor 𝕜 E F)) : Prop :=
  (∀ y : F, Continuous fun x : E ↦ r (tmul 𝕜 E F x y)) ∧
    (∀ x : E, Continuous fun y : F ↦ r (tmul 𝕜 E F x y))

/-- Definitional unfolding of `InductiveTensor.IsSeparatelyContinuousSeminorm`. -/
theorem isSeparatelyContinuousSeminorm_def (r : Seminorm 𝕜 (InductiveTensor 𝕜 E F)) :
    IsSeparatelyContinuousSeminorm r =
      ((∀ y : F, Continuous fun x : E ↦ r (tmul 𝕜 E F x y)) ∧
        (∀ x : E, Continuous fun y : F ↦ r (tmul 𝕜 E F x y))) := rfl

@[simp, grind =] theorem isSeparatelyContinuousSeminorm_iff
    {r : Seminorm 𝕜 (InductiveTensor 𝕜 E F)} :
    IsSeparatelyContinuousSeminorm r ↔
      (∀ y : F, Continuous fun x : E ↦ r (tmul 𝕜 E F x y)) ∧
        (∀ x : E, Continuous fun y : F ↦ r (tmul 𝕜 E F x y)) := Iff.rfl

variable (𝕜 E F) in
/-- The family of all separately continuous `𝕜`-seminorms on `InductiveTensor 𝕜 E F`. -/
def seminormFamily :
    SeminormFamily 𝕜 (InductiveTensor 𝕜 E F)
      {r : Seminorm 𝕜 (InductiveTensor 𝕜 E F) // IsSeparatelyContinuousSeminorm r} := fun r ↦ r.1

@[simp] theorem seminormFamily_apply
    (r : {r : Seminorm 𝕜 (InductiveTensor 𝕜 E F) // IsSeparatelyContinuousSeminorm r})
    (u : InductiveTensor 𝕜 E F) : seminormFamily 𝕜 E F r u = r.1 u := rfl

/-- The locally convex inductive tensor topology on `InductiveTensor 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InductiveTensor 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `InductiveTensor 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

/-- `InductiveTensor 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (InductiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

/-- Translation-invariant uniformity on `InductiveTensor 𝕜 E F`. -/
noncomputable instance instUniformSpace : UniformSpace (InductiveTensor 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (InductiveTensor 𝕜 E F)

/-- `InductiveTensor 𝕜 E F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (InductiveTensor 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication on `InductiveTensor 𝕜 E F` is jointly continuous. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (InductiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- Constant scalar multiplication on `InductiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (InductiveTensor 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (InductiveTensor 𝕜 E F)

/-- Constant real scalar multiplication on `InductiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (InductiveTensor 𝕜 E F) :=
  ⟨fun r ↦ by
    simpa only [← algebraMap_smul 𝕜 r] using
      uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := InductiveTensor 𝕜 E F)⟩

/-- `InductiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (InductiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- `InductiveTensor 𝕜 E F` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (InductiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

/-- Two continuous linear maps out of `InductiveTensor 𝕜 E F` agree on pure tensors iff equal. -/
@[ext] theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] {f g : InductiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

/-- Separate continuity of `x ↦ tmul 𝕜 E F x y` for fixed `y`. -/
@[fun_prop] theorem continuous_tmul_left [ContinuousSub E] (y : F) :
    Continuous fun x : E ↦ tmul 𝕜 E F x y := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).tendsto_nhds]
  intro ⟨r, hr⟩ ε hε
  have hcont : Continuous fun x : E ↦ r (tmul 𝕜 E F (x - x₀) y) :=
    (hr.1 y).comp (continuous_id.sub continuous_const)
  filter_upwards [(hcont.tendsto x₀).eventually_lt_const (by simpa using hε)] with x hx
  have hsub : tmul 𝕜 E F x y - tmul 𝕜 E F x₀ y = tmul 𝕜 E F (x - x₀) y := by
    apply ext; simp [tmul_apply]
  simpa only [seminormFamily_apply, hsub] using hx

/-- Separate continuity of `y ↦ tmul 𝕜 E F x y` for fixed `x`. -/
@[fun_prop] theorem continuous_tmul_right [ContinuousSub F] (x : E) :
    Continuous (tmul 𝕜 E F x) := by
  rw [continuous_iff_continuousAt]; intro y₀
  rw [ContinuousAt, (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).tendsto_nhds]
  intro ⟨r, hr⟩ ε hε
  have hcont : Continuous fun y : F ↦ r (tmul 𝕜 E F x (y - y₀)) :=
    (hr.2 x).comp (continuous_id.sub continuous_const)
  filter_upwards [(hcont.tendsto y₀).eventually_lt_const (by simpa using hε)] with y hy
  have hsub : tmul 𝕜 E F x y - tmul 𝕜 E F x y₀ = tmul 𝕜 E F x (y - y₀) := by rw [← map_sub]
  simpa only [seminormFamily_apply, hsub] using hy

/-- The canonical pure-tensor bilinear map `InductiveTensor.tmul` is separately continuous. -/
theorem isSeparatelyContinuous_tmul [ContinuousSub E] [ContinuousSub F] :
    (tmul 𝕜 E F).IsSeparatelyContinuous := ⟨continuous_tmul_left, continuous_tmul_right⟩

/-- A `𝕜`-seminorm on `InductiveTensor 𝕜 E F` is continuous iff it is separately continuous. -/
theorem continuous_seminorm_iff [ContinuousSub E] [ContinuousSub F]
    (r : Seminorm 𝕜 (InductiveTensor 𝕜 E F)) :
    Continuous r ↔ IsSeparatelyContinuousSeminorm r :=
  ⟨fun hr ↦ ⟨fun y ↦ hr.comp (continuous_tmul_left y), fun x ↦ hr.comp (continuous_tmul_right x)⟩,
    fun hr ↦ (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm ⟨r, hr⟩⟩

section UniversalProperty

variable {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]

/-- Universal continuous linear lift `InductiveTensor 𝕜 E F →L[𝕜] G` of a separately continuous
bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` into a polynormable space `G`. -/
noncomputable def lift (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : B.IsSeparatelyContinuous) :
    InductiveTensor 𝕜 E F →L[𝕜] G where
  toLinearMap := (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms
      (PolynormableSpace.withSeminorms 𝕜 G) _ fun ⟨q, hq⟩ ↦ ?_
    let r : Seminorm 𝕜 (InductiveTensor 𝕜 E F) :=
      q.comp ((TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap)
    have hr : IsSeparatelyContinuousSeminorm r :=
      ⟨fun y ↦ by
          simpa only [r, Function.comp_def, Seminorm.comp_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, equiv_apply, tmul_apply, TensorProduct.lift.tmul] using
            hq.comp (hB.1 y),
        fun x ↦ by
          simpa only [r, Function.comp_def, Seminorm.comp_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, equiv_apply, tmul_apply, TensorProduct.lift.tmul] using
            hq.comp (hB.2 x)⟩
    exact ⟨{⟨r, hr⟩}, 1, fun u ↦ by simp [r]⟩

@[simp, grind =] theorem lift_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : B.IsSeparatelyContinuous)
    (x : E) (y : F) : lift B hB (tmul 𝕜 E F x y) = B x y := TensorProduct.lift.tmul x y

/-- A linear map out of `InductiveTensor 𝕜 E F` into a polynormable space `G` is continuous iff
the corresponding bilinear map on `E × F` is separately continuous. -/
theorem continuous_lift_iff [ContinuousSub E] [ContinuousSub F] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    Continuous ((TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap) ↔
      B.IsSeparatelyContinuous := by
  refine ⟨fun hf ↦ ⟨fun y ↦ ?_, fun x ↦ ?_⟩, fun hB ↦ (lift B hB).continuous⟩
  · have heq : (fun x : E ↦ B x y) =
        ((TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap) ∘
          fun x : E ↦ tmul 𝕜 E F x y := by ext x; simp [tmul_apply]
    rw [heq]; exact hf.comp (continuous_tmul_left y)
  · have heq : ⇑(B x) =
        ((TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap) ∘
          fun y : F ↦ tmul 𝕜 E F x y := by ext y; simp [tmul_apply]
    rw [heq]; exact hf.comp (continuous_tmul_right x)

variable (𝕜 E F G) in
/-- Universal linear equivalence identifying `InductiveTensor 𝕜 E F →L[𝕜] G` with separately
continuous bilinear maps `E × F → G`. -/
noncomputable def continuousLinearMapEquivBilinear [ContinuousSub E] [ContinuousSub F]
    [ContinuousAdd G] :
    (InductiveTensor 𝕜 E F →L[𝕜] G) ≃ₗ[𝕜]
      LinearMap.separatelyContinuousBilinearSubmodule 𝕜 E F G where
  toFun f := ⟨(tmul 𝕜 E F).compr₂ f.toLinearMap,
    ⟨fun y ↦ f.continuous.comp (continuous_tmul_left y),
      fun x ↦ f.continuous.comp (continuous_tmul_right x)⟩⟩
  invFun B := lift B.1 B.2
  left_inv _ := continuousLinearMap_ext fun x y ↦ lift_tmul _ _ x y
  right_inv B := Subtype.ext (LinearMap.ext₂ fun x y ↦ lift_tmul B.1 B.2 x y)
  map_add' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ rfl)

@[simp, grind =] theorem continuousLinearMapEquivBilinear_apply [ContinuousSub E] [ContinuousSub F]
    [ContinuousAdd G] (f : InductiveTensor 𝕜 E F →L[𝕜] G) (x : E) (y : F) :
    (continuousLinearMapEquivBilinear 𝕜 E F G f).1 x y = f (tmul 𝕜 E F x y) := rfl

@[simp, grind =] theorem continuousLinearMapEquivBilinear_symm_apply [ContinuousSub E]
    [ContinuousSub F] [ContinuousAdd G]
    (B : LinearMap.separatelyContinuousBilinearSubmodule 𝕜 E F G) (x : E) (y : F) :
    (continuousLinearMapEquivBilinear 𝕜 E F G).symm B (tmul 𝕜 E F x y) = B.1 x y :=
  lift_tmul B.1 B.2 x y

variable (𝕜 E F) in
/-- Identification of `StrongDual 𝕜 (InductiveTensor 𝕜 E F)` with separately continuous bilinear
forms `E × F → 𝕜`. -/
noncomputable def strongDualEquivBilinear [ContinuousSub E] [ContinuousSub F] :
    StrongDual 𝕜 (InductiveTensor 𝕜 E F) ≃ₗ[𝕜]
      LinearMap.separatelyContinuousBilinearSubmodule 𝕜 E F 𝕜 :=
  continuousLinearMapEquivBilinear 𝕜 E F 𝕜

@[simp, grind =] theorem strongDualEquivBilinear_apply [ContinuousSub E] [ContinuousSub F]
    (φ : StrongDual 𝕜 (InductiveTensor 𝕜 E F)) (x : E) (y : F) :
    (strongDualEquivBilinear 𝕜 E F φ).1 x y = φ (tmul 𝕜 E F x y) := rfl

@[simp, grind =] theorem strongDualEquivBilinear_symm_apply [ContinuousSub E] [ContinuousSub F]
    (B : LinearMap.separatelyContinuousBilinearSubmodule 𝕜 E F 𝕜) (x : E) (y : F) :
    (strongDualEquivBilinear 𝕜 E F).symm B (tmul 𝕜 E F x y) = B.1 x y := lift_tmul B.1 B.2 x y

end UniversalProperty

/-- Continuity of the canonical swap map `InductiveTensor 𝕜 E F → InductiveTensor 𝕜 F E`. -/
theorem continuous_comm :
    Continuous
      ((equiv 𝕜 F E).symm.toLinearMap.comp
        ((TensorProduct.comm 𝕜 E F).toLinearMap.comp (equiv 𝕜 E F).toLinearMap)) := by
  refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _ fun ⟨r, hr⟩ ↦ ?_
  let L := (equiv 𝕜 F E).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 E F).toLinearMap.comp (equiv 𝕜 E F).toLinearMap)
  have hr' : IsSeparatelyContinuousSeminorm (r.comp L) :=
    ⟨fun y ↦ by
        simpa only [L, Seminorm.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          equiv_apply, equiv_symm_apply, tmul_apply, TensorProduct.comm_tmul] using hr.2 y,
      fun x ↦ by
        simpa only [L, Seminorm.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          equiv_apply, equiv_symm_apply, tmul_apply, TensorProduct.comm_tmul] using hr.1 x⟩
  exact ⟨{⟨r.comp L, hr'⟩}, 1, fun u ↦ by simp [L]⟩

variable (𝕜 E F) in
/-- Canonical symmetric swap isomorphism `InductiveTensor 𝕜 E F ≃L[𝕜] InductiveTensor 𝕜 F E`. -/
noncomputable def commCLE : InductiveTensor 𝕜 E F ≃L[𝕜] InductiveTensor 𝕜 F E where
  toLinearMap := (equiv 𝕜 F E).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 E F).toLinearMap.comp (equiv 𝕜 E F).toLinearMap)
  invFun := (equiv 𝕜 E F).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 F E).toLinearMap.comp (equiv 𝕜 F E).toLinearMap)
  left_inv u := ext ((TensorProduct.comm 𝕜 E F).symm_apply_apply u.toTensorProduct)
  right_inv v := ext ((TensorProduct.comm 𝕜 E F).apply_symm_apply v.toTensorProduct)
  continuous_toFun := continuous_comm
  continuous_invFun := continuous_comm

@[simp, grind =] theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by apply ext; simp [commCLE, tmul_apply]

@[simp, grind =] theorem commCLE_symm_eq : (commCLE 𝕜 E F).symm = commCLE 𝕜 F E := rfl

/-- Canonical continuous linear identity map `InductiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F`
showing that the inductive tensor topology is finer than the projective tensor topology. -/
noncomputable def toProjectiveTensor [ContinuousSub E] [ContinuousSub F] :
    InductiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F :=
  lift (ProjectiveTensor.tmul 𝕜 E F)
    ⟨ProjectiveTensor.continuous_tmul_left, ProjectiveTensor.continuous_tmul_right⟩

@[simp, grind =] theorem toProjectiveTensor_tmul [ContinuousSub E] [ContinuousSub F]
    (x : E) (y : F) :
    toProjectiveTensor (tmul 𝕜 E F x y) = ProjectiveTensor.tmul 𝕜 E F x y := lift_tmul _ _ x y

/-- Pointwise evaluation of `InductiveTensor.toProjectiveTensor`. -/
theorem toProjectiveTensor_apply [ContinuousSub E] [ContinuousSub F] (u : InductiveTensor 𝕜 E F) :
    toProjectiveTensor u = ⟨u.toTensorProduct⟩ :=
  LinearMap.congr_fun
    (linearMap_ext (f := toProjectiveTensor.toLinearMap)
      (g := (ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp (equiv 𝕜 E F).toLinearMap)
      fun x y ↦ by rw [ContinuousLinearMap.coe_coe, toProjectiveTensor_tmul]; rfl) u

/-- The canonical comparison map `InductiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F` is
bijective. -/
theorem bijective_toProjectiveTensor [ContinuousSub E] [ContinuousSub F] :
    Bijective (toProjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)) := by
  have h : (toProjectiveTensor (𝕜 := 𝕜) (E := E) (F := F) : _ → _) =
      (ProjectiveTensor.equiv 𝕜 E F).symm ∘ equiv 𝕜 E F := funext toProjectiveTensor_apply
  rw [h]; exact (ProjectiveTensor.equiv 𝕜 E F).symm.bijective.comp (equiv 𝕜 E F).bijective

end Topology

end InductiveTensor

end InductiveTensorAlgebra

namespace InductiveTensor

/-! ### Uniqueness, final locally convex topology characterization, functoriality & Hausdorffness -/

/-- **Uniqueness of the inductive tensor topology**: if `t` is a polynormable topology on
`E ⊗[𝕜] F` satisfying the universal property for separately continuous bilinear maps into every
polynormable `G` in `Type (max u v)`, then `t` coincides with the topology induced by
`InductiveTensor 𝕜 E F`. -/
theorem topology_unique.{u, v} {𝕜 : Type*} {E : Type u} {F : Type v} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSub F]
    (t : TopologicalSpace (E ⊗[𝕜] F)) [@PolynormableSpace 𝕜 (E ⊗[𝕜] F) _ _ _ t]
    (huniv : ∀ (G : Type (max u v)) [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
      [PolynormableSpace 𝕜 G] (f : E ⊗[𝕜] F →ₗ[𝕜] G),
      @Continuous _ _ t _ f ↔
        (∀ y : F, Continuous fun x : E ↦ f (x ⊗ₜ[𝕜] y)) ∧
          (∀ x : E, Continuous fun y : F ↦ f (x ⊗ₜ[𝕜] y))) :
    t = TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance := by
  have h1 : @Continuous (E ⊗[𝕜] F) (InductiveTensor 𝕜 E F) t inferInstance
      (equiv 𝕜 E F).symm.toLinearMap := by
    rw [huniv (InductiveTensor 𝕜 E F) (equiv 𝕜 E F).symm.toLinearMap]
    exact isSeparatelyContinuous_tmul
  have hle₁ : t ≤ TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance :=
    continuous_iff_le_induced.mp h1
  have hB : @LinearMap.IsSeparatelyContinuous 𝕜 E F (E ⊗[𝕜] F) _ _ _ _ _ _ _ _ _ t
      (TensorProduct.mk 𝕜 E F) :=
    (@huniv (E ⊗[𝕜] F) _ _ t _ (LinearMap.id : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)).mp
      (@continuous_id (E ⊗[𝕜] F) t)
  have h2 : @Continuous (InductiveTensor 𝕜 E F) (E ⊗[𝕜] F) inferInstance t
      (equiv 𝕜 E F).toLinearMap := by
    let _ : TopologicalSpace (E ⊗[𝕜] F) := t
    let B : E →ₗ[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F := TensorProduct.mk 𝕜 E F
    have hl : (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap =
        (equiv 𝕜 E F).toLinearMap := by ext x y; simp [B, tmul_apply]
    rw [← hl]; exact (continuous_lift_iff B).mpr hB
  have hle₂ : TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance ≤ t :=
    (@continuous_id_iff_le (E ⊗[𝕜] F)
      (TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance) t).mp <|
      @Continuous.comp (E ⊗[𝕜] F) (InductiveTensor 𝕜 E F) (E ⊗[𝕜] F)
        (TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance) inferInstance t _ _
        h2 (@continuous_induced_dom _ _ (equiv 𝕜 E F).symm inferInstance)
  exact le_antisymm hle₁ hle₂

/-- **Final locally convex topology characterization** (`[Gro-b, Ch. I, §3, No. 1, Prop. 13 &
Def. 3]`): over `[RCLike 𝕜]`, the inductive tensor topology on `InductiveTensor 𝕜 E F` equals the
finest locally convex topology making all partial pure-tensor maps continuous. -/
theorem topology_eq_finalLocallyConvexTopology {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [ContinuousSub E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [ContinuousSub F] [ContinuousSMul 𝕜 F] :
    instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F) =
      TauCeti.finalLocallyConvexTopology
        (Sum.elim
          (fun x : E ↦ ((tmul 𝕜 E F x).comp (LinearMap.snd 𝕜 E F)).restrictScalars ℝ)
          (fun y : F ↦ (((tmul 𝕜 E F).flip y).comp (LinearMap.fst 𝕜 E F)).restrictScalars ℝ)) := by
  let gen : E ⊕ F → (E × F →ₗ[𝕜] InductiveTensor 𝕜 E F) :=
    Sum.elim
      (fun x : E ↦ (tmul 𝕜 E F x).comp (LinearMap.snd 𝕜 E F))
      (fun y : F ↦ ((tmul 𝕜 E F).flip y).comp (LinearMap.fst 𝕜 E F))
  have hgen_eq :
      (fun i : E ⊕ F ↦ (gen i).restrictScalars ℝ) =
        Sum.elim
          (fun x : E ↦ ((tmul 𝕜 E F x).comp (LinearMap.snd 𝕜 E F)).restrictScalars ℝ)
          (fun y : F ↦ (((tmul 𝕜 E F).flip y).comp (LinearMap.fst 𝕜 E F)).restrictScalars ℝ) := by
    funext i; cases i <;> rfl
  rw [← hgen_eq]
  have hle₁ : TauCeti.finalLocallyConvexTopology (fun i ↦ (gen i).restrictScalars ℝ) ≤
      instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F) := by
    have : ContinuousSMul ℝ (InductiveTensor 𝕜 E F) := IsScalarTower.continuousSMul 𝕜
    rw [TauCeti.FinalLocallyConvexTopology.le_iff]
    rintro (x | y)
    · exact (continuous_tmul_right x).comp continuous_snd
    · exact (continuous_tmul_left y).comp continuous_fst
  have hle₂ : instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F) ≤
      TauCeti.finalLocallyConvexTopology (fun i ↦ (gen i).restrictScalars ℝ) := by
    let tFin := TauCeti.finalLocallyConvexTopology fun i ↦ (gen i).restrictScalars ℝ
    have hpoly : @PolynormableSpace 𝕜 (InductiveTensor 𝕜 E F) _ _ _ tFin :=
      TauCeti.FinalLocallyConvexTopology.polynormableSpace gen
    have hsepL : ∀ y : F, @Continuous E (InductiveTensor 𝕜 E F) _ tFin
        fun x ↦ tmul 𝕜 E F x y := fun y ↦
      @Continuous.comp E (E × F) (InductiveTensor 𝕜 E F) _ _ tFin _ _
        (TauCeti.FinalLocallyConvexTopology.continuous
          (fun i ↦ (gen i).restrictScalars ℝ) (Sum.inr y))
        (continuous_id.prodMk (continuous_const (y := y)))
    have hsepR : ∀ x : E, @Continuous F (InductiveTensor 𝕜 E F) _ tFin
        (tmul 𝕜 E F x) := fun x ↦
      @Continuous.comp F (E × F) (InductiveTensor 𝕜 E F) _ _ tFin _ _
        (TauCeti.FinalLocallyConvexTopology.continuous
          (fun i ↦ (gen i).restrictScalars ℝ) (Sum.inl x))
        ((continuous_const (y := x)).prodMk continuous_id)
    have hcont : @Continuous (InductiveTensor 𝕜 E F) (InductiveTensor 𝕜 E F)
        (instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F)) tFin
        (LinearMap.id : InductiveTensor 𝕜 E F →ₗ[𝕜] InductiveTensor 𝕜 E F) := by
      have hwFin := @PolynormableSpace.withSeminorms 𝕜 (InductiveTensor 𝕜 E F) _ _ _ tFin hpoly
      exact WithSeminorms.continuous_of_isBounded (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)) hwFin
        LinearMap.id fun ⟨q, hq⟩ ↦
          ⟨{⟨q, ⟨fun y ↦ @Continuous.comp E (InductiveTensor 𝕜 E F) ℝ _ tFin _ _ _ hq (hsepL y),
            fun x ↦ @Continuous.comp F (InductiveTensor 𝕜 E F) ℝ _ tFin _ _ _ hq (hsepR x)⟩⟩},
            1, fun u ↦ by simp⟩
    exact (@continuous_id_iff_le (InductiveTensor 𝕜 E F)
      (instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F)) tFin).mp hcont
  exact le_antisymm hle₂ hle₁

/-- Order-theoretic characterization of `InductiveTensor`: over `[RCLike 𝕜]`, a locally convex
vector topology `t` on `InductiveTensor 𝕜 E F` is coarser than the inductive tensor topology iff
both partial pure-tensor maps are continuous into `t`. -/
theorem topology_le_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSub F] [ContinuousSMul 𝕜 F]
    (t : TopologicalSpace (InductiveTensor 𝕜 E F))
    [@IsTopologicalAddGroup (InductiveTensor 𝕜 E F) t _]
    [@ContinuousSMul ℝ (InductiveTensor 𝕜 E F) _ _ t]
    [@LocallyConvexSpace ℝ (InductiveTensor 𝕜 E F) _ _ _ _ t] :
    instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F) ≤ t ↔
      (∀ y : F, @Continuous E (InductiveTensor 𝕜 E F) _ t fun x ↦ tmul 𝕜 E F x y) ∧
        (∀ x : E, @Continuous F (InductiveTensor 𝕜 E F) _ t (tmul 𝕜 E F x)) := by
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module ℝ F := Module.compHom F (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 F := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [topology_eq_finalLocallyConvexTopology, TauCeti.FinalLocallyConvexTopology.le_iff]
  refine ⟨fun h ↦ ⟨fun y ↦ (h (Sum.inr y)).comp (continuous_id.prodMk (continuous_const (y := y))),
      fun x ↦ (h (Sum.inl x)).comp ((continuous_const (y := x)).prodMk continuous_id)⟩, ?_⟩
  rintro ⟨h1, h2⟩ (x | y)
  · exact (h2 x).comp continuous_snd
  · exact (h1 y).comp continuous_fst

section Map

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

/-- Functorial continuous linear map `f ⊗_ι g` between locally convex inductive tensor products. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    InductiveTensor 𝕜 E₁ F₁ →L[𝕜] InductiveTensor 𝕜 E₂ F₂ where
  toLinearMap := (equiv 𝕜 E₂ F₂).symm.toLinearMap.comp
    ((TensorProduct.map f.toLinearMap g.toLinearMap).comp (equiv 𝕜 E₁ F₁).toLinearMap)
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _ fun ⟨r₂, hr₂⟩ ↦ ?_
    let L := (equiv 𝕜 E₂ F₂).symm.toLinearMap.comp
      ((TensorProduct.map f.toLinearMap g.toLinearMap).comp (equiv 𝕜 E₁ F₁).toLinearMap)
    have hr₁ : IsSeparatelyContinuousSeminorm (r₂.comp L) :=
      ⟨fun y ↦ by
          simpa only [L, Function.comp_def, Seminorm.comp_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, equiv_apply, equiv_symm_apply,
            tmul_apply, TensorProduct.map_tmul] using (hr₂.1 (g y)).comp f.continuous,
        fun x ↦ by
          simpa only [L, Function.comp_def, Seminorm.comp_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, equiv_apply, equiv_symm_apply,
            tmul_apply, TensorProduct.map_tmul] using (hr₂.2 (f x)).comp g.continuous⟩
    exact ⟨{⟨r₂.comp L, hr₁⟩}, 1, fun u ↦ by simp [L]⟩

/-- Pointwise evaluation of `InductiveTensor.map`. -/
theorem map_apply (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InductiveTensor 𝕜 E₁ F₁) :
    map f g u = ⟨TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := rfl

@[simp, grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by
  apply ext; simp [map_apply, tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (InductiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Composition functoriality of `InductiveTensor.map`. -/
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end Map

/-- **Hausdorffness of inductive tensor products**: over `[RCLike 𝕜]`, the inductive tensor product
of two Hausdorff polynormable spaces is Hausdorff. -/
theorem t2Space {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (InductiveTensor 𝕜 E F) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have : T2Space (ProjectiveTensor 𝕜 E F) := ProjectiveTensor.t2Space
  exact T2Space.of_injective_continuous
    (bijective_toProjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)).injective
    toProjectiveTensor.continuous

/-! ### Coincidence with `ProjectiveTensor` on barrelled first-countable and Fréchet spaces -/

section Coincidence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- When `E` is barrelled and `E, F` are first-countable polynormable spaces, the canonical
pure-tensor map `(x, y) ↦ InductiveTensor.tmul 𝕜 E F x y` is jointly continuous. -/
theorem continuous_tmul_of_barrelledSpace
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] :
    Continuous fun z : E × F ↦ tmul 𝕜 E F z.1 z.2 := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact LinearMap.continuous_uncurry_of_barrelledSpace (tmul 𝕜 E F)
    continuous_tmul_left continuous_tmul_right

/-- **Coincidence of inductive and projective tensor topologies (barrelled case)**: if `E` is
barrelled and `E, F` are first-countable polynormable spaces, then
`InductiveTensor 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F`. -/
noncomputable def equivProjectiveTensorOfBarrelled
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] :
    InductiveTensor 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  exact
    { toLinearMap := (toProjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)).toLinearMap
      invFun := (equiv 𝕜 E F).symm.toLinearMap.comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
      left_inv := fun u ↦ by apply ext; simp [toProjectiveTensor_apply]
      right_inv := fun v ↦ by apply ProjectiveTensor.ext; simp [toProjectiveTensor_apply]
      continuous_toFun := toProjectiveTensor.continuous
      continuous_invFun := by
        have heq :
            (equiv 𝕜 E F).symm.toLinearMap.comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap =
              (ProjectiveTensor.lift (tmul 𝕜 E F) continuous_tmul_of_barrelledSpace).toLinearMap :=
          ProjectiveTensor.linearMap_ext fun x y ↦ by
            rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ProjectiveTensor.lift_tmul]; rfl
        rw [heq]
        exact (ProjectiveTensor.lift (tmul 𝕜 E F) continuous_tmul_of_barrelledSpace).continuous }

@[simp, grind =] theorem equivProjectiveTensorOfBarrelled_tmul
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] (x : E) (y : F) :
    equivProjectiveTensorOfBarrelled (tmul 𝕜 E F x y) = ProjectiveTensor.tmul 𝕜 E F x y := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  exact toProjectiveTensor_tmul x y

@[simp↓, grind =] theorem equivProjectiveTensorOfBarrelled_symm_tmul
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] (x : E) (y : F) :
    equivProjectiveTensorOfBarrelled.symm (ProjectiveTensor.tmul 𝕜 E F x y) =
      tmul 𝕜 E F x y := rfl

/-- **Coincidence of inductive and projective tensor topologies (Fréchet case)**: for Fréchet
spaces `E` and `F`, `InductiveTensor 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F`. -/
noncomputable def equivProjectiveTensorOfFrechet
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F] :
    InductiveTensor 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F :=
  have : BarrelledSpace 𝕜 E := hE.barrelledSpace
  have : FirstCountableTopology E := hE.firstCountableTopology
  have : FirstCountableTopology F := hF.firstCountableTopology
  equivProjectiveTensorOfBarrelled

@[simp, grind =] theorem equivProjectiveTensorOfFrechet_tmul
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (x : E) (y : F) :
    equivProjectiveTensorOfFrechet (tmul 𝕜 E F x y) = ProjectiveTensor.tmul 𝕜 E F x y :=
  have : BarrelledSpace 𝕜 E := hE.barrelledSpace
  have : FirstCountableTopology E := hE.firstCountableTopology
  have : FirstCountableTopology F := hF.firstCountableTopology
  equivProjectiveTensorOfBarrelled_tmul x y

@[simp↓, grind =] theorem equivProjectiveTensorOfFrechet_symm_tmul
    [UniformSpace E] [IsFrechetSpace 𝕜 E] [UniformSpace F] [IsFrechetSpace 𝕜 F] (x : E) (y : F) :
    equivProjectiveTensorOfFrechet.symm (ProjectiveTensor.tmul 𝕜 E F x y) = tmul 𝕜 E F x y := rfl

end Coincidence

end InductiveTensor

/-! ### Completed locally convex inductive tensor product -/

/-- The separated uniform completion `E ⊗̂_ι F` of `LocallyConvex.InductiveTensor 𝕜 E F`. -/
abbrev CompletedInductiveTensor (𝕜 E F : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformSpace.Completion (InductiveTensor 𝕜 E F)

namespace CompletedInductiveTensor

section Basic

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] CompletedInductiveTensor 𝕜 E F`. -/
noncomputable def tmul : E →ₗ[𝕜] F →ₗ[𝕜] CompletedInductiveTensor 𝕜 E F :=
  (InductiveTensor.tmul 𝕜 E F).compr₂
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := InductiveTensor 𝕜 E F)).toLinearMap

/-- Evaluation of `CompletedInductiveTensor.tmul` on a pair of vectors. -/
theorem tmul_apply (x : E) (y : F) :
    tmul 𝕜 E F x y = ((InductiveTensor.tmul 𝕜 E F x y : InductiveTensor 𝕜 E F) :
      CompletedInductiveTensor 𝕜 E F) := rfl

/-- Separate continuity of `x ↦ CompletedInductiveTensor.tmul 𝕜 E F x y` for fixed `y`. -/
@[fun_prop] theorem continuous_tmul_left [ContinuousSub E] (y : F) :
    Continuous fun x : E ↦ tmul 𝕜 E F x y :=
  (UniformSpace.Completion.continuous_coe _).comp (InductiveTensor.continuous_tmul_left y)

/-- Separate continuity of `y ↦ CompletedInductiveTensor.tmul 𝕜 E F x y` for fixed `x`. -/
@[fun_prop] theorem continuous_tmul_right [ContinuousSub F] (x : E) : Continuous (tmul 𝕜 E F x) :=
  (UniformSpace.Completion.continuous_coe _).comp (InductiveTensor.continuous_tmul_right x)

/-- Separate continuity of `CompletedInductiveTensor.tmul`. -/
theorem isSeparatelyContinuous_tmul [ContinuousSub E] [ContinuousSub F] :
    (tmul 𝕜 E F).IsSeparatelyContinuous := ⟨continuous_tmul_left, continuous_tmul_right⟩

/-- Two continuous linear maps from `CompletedInductiveTensor 𝕜 E F` into a Hausdorff space agree
when they agree on pure tensors. -/
@[ext] theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] [T2Space G] {f g : CompletedInductiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  have hz : f.comp (UniformSpace.Completion.toComplL (S := 𝕜)) =
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) :=
    InductiveTensor.continuousLinearMap_ext fun x y ↦ by simpa [tmul_apply] using h x y
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using
      DFunLike.congr_fun hz a

/-- `CompletedInductiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (CompletedInductiveTensor 𝕜 E F) :=
  InductiveTensor.withSeminorms.polynormableSpace_completion

/-- `CompletedInductiveTensor 𝕜 E F` is locally convex over `ℝ` for a normed `ℝ`-algebra `𝕜`. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (CompletedInductiveTensor 𝕜 E F) :=
  (InductiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion.toLocallyConvexSpace

/-- Universal continuous linear lift `CompletedInductiveTensor 𝕜 E F →L[𝕜] G` of a separately
continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` into a complete Hausdorff polynormable space
`G`. -/
noncomputable def lift {G : Type*} [AddCommGroup G] [Module 𝕜 G] [UniformSpace G]
    [IsUniformAddGroup G] [PolynormableSpace 𝕜 G] [T2Space G] [CompleteSpace G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : B.IsSeparatelyContinuous) :
    CompletedInductiveTensor 𝕜 E F →L[𝕜] G :=
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  (InductiveTensor.lift B hB).fromCompletion

@[simp, grind =] theorem lift_tmul {G : Type*} [AddCommGroup G] [Module 𝕜 G] [UniformSpace G]
    [IsUniformAddGroup G] [PolynormableSpace 𝕜 G] [T2Space G] [CompleteSpace G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : B.IsSeparatelyContinuous) (x : E) (y : F) :
    lift B hB (tmul 𝕜 E F x y) = B x y := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  change (InductiveTensor.lift B hB).fromCompletion
    ((InductiveTensor.tmul 𝕜 E F x y : InductiveTensor 𝕜 E F) :
      CompletedInductiveTensor 𝕜 E F) = B x y
  rw [ContinuousLinearMap.fromCompletion_apply_coe, InductiveTensor.lift_tmul]

variable (𝕜 E F) in
/-- Canonical symmetric swap isomorphism
`CompletedInductiveTensor 𝕜 E F ≃L[𝕜] CompletedInductiveTensor 𝕜 F E`. -/
noncomputable def commCLE :
    CompletedInductiveTensor 𝕜 E F ≃L[𝕜] CompletedInductiveTensor 𝕜 F E :=
  cleCompletion (InductiveTensor.commCLE 𝕜 E F)

@[simp, grind =] theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by
  change (InductiveTensor.commCLE 𝕜 E F).toContinuousLinearMap.completion (tmul 𝕜 E F x y) = _
  rw [tmul_apply, ContinuousLinearMap.completion_apply_coe, ContinuousLinearEquiv.coe_coe,
    InductiveTensor.commCLE_tmul, ← tmul_apply]

@[simp, grind =] theorem commCLE_symm_eq : (commCLE 𝕜 E F).symm = commCLE 𝕜 F E := rfl

/-- Canonical continuous extension of `InductiveTensor.toProjectiveTensor` to completions. -/
noncomputable def toCompletedProjectiveTensor [ContinuousSub E] [ContinuousSub F] :
    CompletedInductiveTensor 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  (InductiveTensor.toProjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)).completion

@[simp] theorem toCompletedProjectiveTensor_coe [ContinuousSub E] [ContinuousSub F]
    (u : InductiveTensor 𝕜 E F) :
    toCompletedProjectiveTensor (u : CompletedInductiveTensor 𝕜 E F) =
      ((InductiveTensor.toProjectiveTensor u : ProjectiveTensor 𝕜 E F) :
        CompletedProjectiveTensor 𝕜 E F) := ContinuousLinearMap.completion_apply_coe _ u

@[simp, grind =] theorem toCompletedProjectiveTensor_tmul [ContinuousSub E] [ContinuousSub F]
    (x : E) (y : F) :
    toCompletedProjectiveTensor (tmul 𝕜 E F x y) = CompletedProjectiveTensor.tmul 𝕜 E F x y := by
  rw [tmul_apply, toCompletedProjectiveTensor_coe, InductiveTensor.toProjectiveTensor_tmul,
    CompletedProjectiveTensor.tmul_apply]

end Basic

section Map

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

/-- Functorial continuous linear extension
`f ⊗̂_ι g : CompletedInductiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedInductiveTensor 𝕜 E₂ F₂`. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    CompletedInductiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedInductiveTensor 𝕜 E₂ F₂ :=
  (InductiveTensor.map f g).completion

@[simp] theorem map_coe (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InductiveTensor 𝕜 E₁ F₁) :
    map f g (u : CompletedInductiveTensor 𝕜 E₁ F₁) =
      ((InductiveTensor.map f g u : InductiveTensor 𝕜 E₂ F₂) :
        CompletedInductiveTensor 𝕜 E₂ F₂) := ContinuousLinearMap.completion_apply_coe _ u

@[simp, grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by
  rw [tmul_apply, map_coe, InductiveTensor.map_tmul, ← tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (CompletedInductiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Composition functoriality of `CompletedInductiveTensor.map`. -/
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end Map

section Coincidence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- **Completed $\iota = \pi$ topological isomorphism (barrelled case)**: if `E` is barrelled and
`E, F` are first-countable polynormable spaces, then
`CompletedInductiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def equivCompletedProjectiveTensorOfBarrelled
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] :
    CompletedInductiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  cleCompletion (InductiveTensor.equivProjectiveTensorOfBarrelled (𝕜 := 𝕜) (E := E) (F := F))

@[simp, grind =] theorem equivCompletedProjectiveTensorOfBarrelled_tmul
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] (x : E) (y : F) :
    equivCompletedProjectiveTensorOfBarrelled (tmul 𝕜 E F x y) =
      CompletedProjectiveTensor.tmul 𝕜 E F x y := by
  change (InductiveTensor.equivProjectiveTensorOfBarrelled (𝕜 := 𝕜) (E := E)
    (F := F)).toContinuousLinearMap.completion (tmul 𝕜 E F x y) = _
  rw [tmul_apply, ContinuousLinearMap.completion_apply_coe, ContinuousLinearEquiv.coe_coe,
    InductiveTensor.equivProjectiveTensorOfBarrelled_tmul, CompletedProjectiveTensor.tmul_apply]

@[simp↓, grind =] theorem equivCompletedProjectiveTensorOfBarrelled_symm_tmul
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
    [TopologicalSpace F] [PolynormableSpace 𝕜 F] [FirstCountableTopology F] (x : E) (y : F) :
    equivCompletedProjectiveTensorOfBarrelled.symm (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      tmul 𝕜 E F x y := by
  change (InductiveTensor.equivProjectiveTensorOfBarrelled (𝕜 := 𝕜) (E := E)
    (F := F)).symm.toContinuousLinearMap.completion (CompletedProjectiveTensor.tmul 𝕜 E F x y) = _
  rw [CompletedProjectiveTensor.tmul_apply, ContinuousLinearMap.completion_apply_coe,
    ContinuousLinearEquiv.coe_coe, InductiveTensor.equivProjectiveTensorOfBarrelled_symm_tmul,
    ← tmul_apply]

/-- **Completed $\iota = \pi$ topological isomorphism (Fréchet case)**: for Fréchet spaces `E`
and `F`, `CompletedInductiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def equivCompletedProjectiveTensorOfFrechet
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F] :
    CompletedInductiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  have : BarrelledSpace 𝕜 E := hE.barrelledSpace
  have : FirstCountableTopology E := hE.firstCountableTopology
  have : FirstCountableTopology F := hF.firstCountableTopology
  equivCompletedProjectiveTensorOfBarrelled

@[simp, grind =] theorem equivCompletedProjectiveTensorOfFrechet_tmul
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (x : E) (y : F) :
    equivCompletedProjectiveTensorOfFrechet (tmul 𝕜 E F x y) =
      CompletedProjectiveTensor.tmul 𝕜 E F x y :=
  have : BarrelledSpace 𝕜 E := hE.barrelledSpace
  have : FirstCountableTopology E := hE.firstCountableTopology
  have : FirstCountableTopology F := hF.firstCountableTopology
  equivCompletedProjectiveTensorOfBarrelled_tmul x y

@[simp↓, grind =] theorem equivCompletedProjectiveTensorOfFrechet_symm_tmul
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (x : E) (y : F) :
    equivCompletedProjectiveTensorOfFrechet.symm (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      tmul 𝕜 E F x y :=
  have : BarrelledSpace 𝕜 E := hE.barrelledSpace
  have : FirstCountableTopology E := hE.firstCountableTopology
  have : FirstCountableTopology F := hF.firstCountableTopology
  equivCompletedProjectiveTensorOfBarrelled_symm_tmul x y

end Coincidence

end CompletedInductiveTensor

end LocallyConvex
