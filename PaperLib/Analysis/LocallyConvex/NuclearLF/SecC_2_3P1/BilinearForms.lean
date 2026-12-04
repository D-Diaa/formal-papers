/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Ptak
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.LocallyConvex.Multilinear
import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

/-!
# Continuous and Separately Continuous Bilinear Forms, Dual Topologies, and Bi-Equicontinuity

This module develops the locally convex duality infrastructure for bilinear forms on weak duals:

1. Jointly continuous bilinear forms `LocallyConvex.ContinuousBilinForm 𝕜 E₁ E₂` and separately
   continuous bilinear forms `LocallyConvex.SepContinuousBilinForm 𝕜 E₁ E₂`, with their vector
   space structures and canonical inclusion `ContinuousBilinForm.toSepContinuous`.
2. Canonical linear isomorphism `LocallyConvex.tensorEquivWeakDualBilin` identifying `E ⊗[𝕜] F`
   with `ContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)` for spaces with separating duals.
3. Dual Mackey topology `LocallyConvex.DualMackey 𝕜 E := MackeySpace (topDualPairing 𝕜 E)`:
   boundedness and closedness of Mackey disks, coincidence of the dual Mackey, compact-convergence,
   and strong dual topologies on Montel spaces (`DualMackey.equivCompactConvergenceCLE`,
   `DualMackey.equivStrongDualCLE`), and the Montel property for complete polynormable Schwartz and
   nuclear spaces (`IsSchwartzSpace.montelSpace`, `IsNuclearSpace.montelSpace`).
4. Canonical linear isomorphisms identifying separately continuous bilinear forms on
   `WeakDual 𝕜 E × WeakDual 𝕜 F` with `DualMackey 𝕜 E →L[𝕜] F` and
   `WeakDual 𝕜 E →L[𝕜] WeakSpace 𝕜 F` (`clmDualMackeyEquivSepBilin`, `clmWeakDualEquivSepBilin`).
5. The bi-equicontinuous convergence topology `LocallyConvex.BiEquicontBilin 𝕜 E F`, its generating
   seminorms `biEquicontSeminorm` and `biEquicontPolarSeminorm`, Hausdorff locally convex structure,
   and the isometric bridge `biEquicontPolarSeminorm_tensorToWeakDualBilin_eq_injectiveTensor`.

## Main declarations

- `LocallyConvex.ContinuousBilinForm`, `LocallyConvex.SepContinuousBilinForm`,
  `LocallyConvex.ContinuousBilinForm.toSepContinuous`, `LocallyConvex.tensorToWeakDualBilin`,
  `LocallyConvex.tensorToWeakDualBilin_tmul`, `LocallyConvex.tensorToWeakDualBilin_injective`,
  `LocallyConvex.tensorToWeakDualBilin_surjective`, `LocallyConvex.tensorEquivWeakDualBilin`,
  `LocallyConvex.DualMackey`, `IsMackeyDisk.isVonNBounded_of_polynormable`,
  `IsMackeyDisk.isClosed_of_t2`, `LocallyConvex.DualMackey.equivCompactConvergenceCLE`,
  `LocallyConvex.DualMackey.equivStrongDualCLE`, `IsSchwartzSpace.montelSpace`,
  `IsNuclearSpace.montelSpace`, `LocallyConvex.clmDualMackeyEquivSepBilin`,
  `LocallyConvex.clmWeakDualEquivSepBilin`, `LocallyConvex.IsDualEquicontinuous`,
  `LocallyConvex.isDualEquicontinuous_iff_subset_polar`,
  `LocallyConvex.isDualEquicontinuous_polar_seminorm`, `LocallyConvex.biEquicontSeminorm`,
  `LocallyConvex.biEquicontPolarSeminorm`, `LocallyConvex.BiEquicontBilin`,
  `LocallyConvex.BiEquicontBilin.withSeminorms`,
  `LocallyConvex.BiEquicontBilin.withSeminorms_polar`,
  `LocallyConvex.biEquicontPolarSeminorm_tensorToWeakDualBilin_eq_injectiveTensor`.

## Source correspondence

- Weak-dual bilinear representation, Mackey/compact-convergence dual comparison on Montel
  spaces, separately continuous bilinear forms vs. continuous linear maps on the dual Mackey
  space, and the bi-equicontinuous convergence topology.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped CompactConvergenceCLM ComplexOrder NNReal Pointwise TensorProduct

/-! ### Continuous and separately continuous bilinear forms -/

namespace LocallyConvex

section BilinFormsDef
variable (𝕜 E₁ E₂ : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommMonoid E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]

/-- A jointly continuous `𝕜`-bilinear form `E₁ × E₂ → 𝕜`. -/
structure ContinuousBilinForm where
  /-- The underlying `𝕜`-bilinear map `E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] 𝕜`. -/
  toBilin : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] 𝕜
  /-- Joint continuity of `(x, y) ↦ toBilin x y` on `E₁ × E₂`. -/
  continuous : Continuous (fun p : E₁ × E₂ ↦ toBilin p.1 p.2)

/-- A separately continuous `𝕜`-bilinear form `E₁ × E₂ → 𝕜`. -/
structure SepContinuousBilinForm where
  /-- The underlying `𝕜`-bilinear map `E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] 𝕜`. -/
  toBilin : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] 𝕜
  /-- Continuity in the second variable `y ↦ toBilin x y` for each fixed `x`. -/
  continuous_right : ∀ x : E₁, Continuous (toBilin x)
  /-- Continuity in the first variable `x ↦ toBilin x y` for each fixed `y`. -/
  continuous_left : ∀ y : E₂, Continuous (fun x : E₁ ↦ toBilin x y)
end BilinFormsDef

namespace ContinuousBilinForm

section Basic
variable {𝕜 E₁ E₂ : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommMonoid E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]

/-- Coercion of a `ContinuousBilinForm` to a two-argument function `E₁ → E₂ → 𝕜`. -/
instance instCoeFun : CoeFun (ContinuousBilinForm 𝕜 E₁ E₂) (fun _ ↦ E₁ → E₂ → 𝕜) :=
  ⟨fun B x y ↦ B.toBilin x y⟩

/-- Two jointly continuous bilinear forms are equal iff they agree pointwise. -/
@[ext] theorem ext {B₁ B₂ : ContinuousBilinForm 𝕜 E₁ E₂} (h : ∀ x y, B₁ x y = B₂ x y) :
    B₁ = B₂ := by cases B₁; cases B₂; congr 1; ext x y; exact h x y

theorem coe_toBilin (B : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    B.toBilin x y = B x y := rfl
@[simp] theorem apply_mk (f : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] 𝕜)
    (hf : Continuous (fun p : E₁ × E₂ ↦ f p.1 p.2)) (x : E₁) (y : E₂) :
    (⟨f, hf⟩ : ContinuousBilinForm 𝕜 E₁ E₂) x y = f x y := rfl
theorem map_zero_left (B : ContinuousBilinForm 𝕜 E₁ E₂) (y : E₂) : B 0 y = 0 := by
  change (B.toBilin 0) y = 0; rw [map_zero, LinearMap.zero_apply]
@[simp] theorem map_zero_right (B : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) : B x 0 = 0 :=
  (B.toBilin x).map_zero
theorem map_add_left (B : ContinuousBilinForm 𝕜 E₁ E₂) (x₁ x₂ : E₁) (y : E₂) :
    B (x₁ + x₂) y = B x₁ y + B x₂ y := by
  change (B.toBilin (x₁ + x₂)) y = B.toBilin x₁ y + B.toBilin x₂ y
  rw [map_add, LinearMap.add_apply]
@[simp] theorem map_add_right (B : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y₁ y₂ : E₂) :
    B x (y₁ + y₂) = B x y₁ + B x y₂ := (B.toBilin x).map_add y₁ y₂
theorem map_smul_left (B : ContinuousBilinForm 𝕜 E₁ E₂) (c : 𝕜) (x : E₁) (y : E₂) :
    B (c • x) y = c * B x y := by
  change (B.toBilin (c • x)) y = c * B.toBilin x y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
theorem map_smul_right (B : ContinuousBilinForm 𝕜 E₁ E₂) (c : 𝕜) (x : E₁) (y : E₂) :
    B x (c • y) = c * B x y := by
  change (B.toBilin x) (c • y) = c * B.toBilin x y; rw [map_smul, smul_eq_mul]

/-- Separate continuity in the second variable for a jointly continuous bilinear form. -/
@[fun_prop] theorem continuous_right (B : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) :
    Continuous (B.toBilin x) := B.continuous.comp (continuous_const.prodMk continuous_id)

/-- Separate continuity in the first variable for a jointly continuous bilinear form. -/
@[fun_prop] theorem continuous_left (B : ContinuousBilinForm 𝕜 E₁ E₂) (y : E₂) :
    Continuous (fun x : E₁ ↦ B.toBilin x y) :=
  B.continuous.comp (continuous_id.prodMk continuous_const)
end Basic

section ZeroStructure
variable {𝕜 E₁ E₂ : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
/-- Zero continuous bilinear form. -/
instance instZero : Zero (ContinuousBilinForm 𝕜 E₁ E₂) := ⟨⟨0, continuous_const⟩⟩
@[simp] theorem zero_apply (x : E₁) (y : E₂) : (0 : ContinuousBilinForm 𝕜 E₁ E₂) x y = 0 := rfl
@[simp] theorem toBilin_zero : (0 : ContinuousBilinForm 𝕜 E₁ E₂).toBilin = 0 := rfl
end ZeroStructure

section ModuleStructure
variable {𝕜 E₁ E₂ : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
/-- Pointwise sum of continuous bilinear forms. -/
instance instAdd : Add (ContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.toBilin + B₂.toBilin, B₁.continuous.add B₂.continuous⟩⟩
/-- Pointwise negation of a continuous bilinear form. -/
instance instNeg : Neg (ContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun B ↦ ⟨-B.toBilin, B.continuous.neg⟩⟩
/-- Pointwise difference of continuous bilinear forms. -/
instance instSub : Sub (ContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.toBilin - B₂.toBilin, B₁.continuous.sub B₂.continuous⟩⟩
/-- Pointwise scalar multiplication of a continuous bilinear form by `c : 𝕜`. -/
instance instSMul : SMul 𝕜 (ContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun c B ↦ ⟨c • B.toBilin, continuous_const.mul B.continuous⟩⟩
/-- Pointwise `ℕ`-scalar multiplication on `ContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instNSMul : SMul ℕ (ContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun n B ↦ ⟨n • B.toBilin, by
    have h : (fun p : E₁ × E₂ ↦ (n • B.toBilin) p.1 p.2) = fun p ↦ (n : 𝕜) * B.toBilin p.1 p.2 :=
      funext fun p ↦ nsmul_eq_mul n (B.toBilin p.1 p.2)
    rw [h]; exact continuous_const.mul B.continuous⟩⟩
/-- Pointwise `ℤ`-scalar multiplication on `ContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instZSMul : SMul ℤ (ContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun z B ↦ ⟨z • B.toBilin, by
    have h : (fun p : E₁ × E₂ ↦ (z • B.toBilin) p.1 p.2) = fun p ↦ (z : 𝕜) * B.toBilin p.1 p.2 :=
      funext fun p ↦ zsmul_eq_mul (B.toBilin p.1 p.2) z
    rw [h]; exact continuous_const.mul B.continuous⟩⟩
@[simp] theorem add_apply (B₁ B₂ : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (B₁ + B₂) x y = B₁ x y + B₂ x y := rfl
@[simp] theorem neg_apply (B : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (-B) x y = -B x y := rfl
@[simp] theorem sub_apply (B₁ B₂ : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (B₁ - B₂) x y = B₁ x y - B₂ x y := rfl
@[simp] theorem smul_apply (c : 𝕜) (B : ContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (c • B) x y = c * B x y := rfl
@[simp] theorem toBilin_add (B₁ B₂ : ContinuousBilinForm 𝕜 E₁ E₂) :
    (B₁ + B₂).toBilin = B₁.toBilin + B₂.toBilin := rfl
@[simp] theorem toBilin_neg (B : ContinuousBilinForm 𝕜 E₁ E₂) : (-B).toBilin = -B.toBilin := rfl
@[simp] theorem toBilin_sub (B₁ B₂ : ContinuousBilinForm 𝕜 E₁ E₂) :
    (B₁ - B₂).toBilin = B₁.toBilin - B₂.toBilin := rfl
@[simp] theorem toBilin_smul (c : 𝕜) (B : ContinuousBilinForm 𝕜 E₁ E₂) :
    (c • B).toBilin = c • B.toBilin := rfl
/-- Additive commutative group structure on `ContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instAddCommGroup : AddCommGroup (ContinuousBilinForm 𝕜 E₁ E₂) :=
  Function.Injective.addCommGroup toBilin
    (fun _ _ h ↦ ext fun x y ↦ by rw [← coe_toBilin, ← coe_toBilin, h])
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `𝕜`-module structure on `ContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instModule : Module 𝕜 (ContinuousBilinForm 𝕜 E₁ E₂) where
  one_smul B := ext fun x y ↦ one_mul (B x y)
  mul_smul c₁ c₂ B := ext fun x y ↦ mul_assoc c₁ c₂ (B x y)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c B₁ B₂ := ext fun x y ↦ mul_add c (B₁ x y) (B₂ x y)
  add_smul c₁ c₂ B := ext fun x y ↦ add_mul c₁ c₂ (B x y)
  zero_smul B := ext fun x y ↦ zero_mul (B x y)

@[simp] theorem finset_sum_apply {ι : Type*} (u : Finset ι) (g : ι → ContinuousBilinForm 𝕜 E₁ E₂)
    (x : E₁) (y : E₂) : (∑ i ∈ u, g i) x y = ∑ i ∈ u, g i x y := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => simp [Finset.sum_insert ha, ih]
end ModuleStructure
end ContinuousBilinForm

namespace SepContinuousBilinForm

section Basic
variable {𝕜 E₁ E₂ : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommMonoid E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]

/-- Coercion of a `SepContinuousBilinForm` to a two-argument function `E₁ → E₂ → 𝕜`. -/
instance instCoeFun : CoeFun (SepContinuousBilinForm 𝕜 E₁ E₂) (fun _ ↦ E₁ → E₂ → 𝕜) :=
  ⟨fun B x y ↦ B.toBilin x y⟩
/-- Two separately continuous bilinear forms are equal iff they agree pointwise. -/
@[ext] theorem ext {B₁ B₂ : SepContinuousBilinForm 𝕜 E₁ E₂} (h : ∀ x y, B₁ x y = B₂ x y) :
    B₁ = B₂ := by cases B₁; cases B₂; congr 1; ext x y; exact h x y
theorem coe_toBilin (B : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    B.toBilin x y = B x y := rfl
@[simp] theorem apply_mk (f : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] 𝕜) (hr : ∀ x, Continuous (f x))
    (hl : ∀ y, Continuous (fun x ↦ f x y)) (x : E₁) (y : E₂) :
    (⟨f, hr, hl⟩ : SepContinuousBilinForm 𝕜 E₁ E₂) x y = f x y := rfl
theorem map_zero_left (B : SepContinuousBilinForm 𝕜 E₁ E₂) (y : E₂) : B 0 y = 0 := by
  change (B.toBilin 0) y = 0; rw [map_zero, LinearMap.zero_apply]
@[simp] theorem map_zero_right (B : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) : B x 0 = 0 :=
  (B.toBilin x).map_zero
theorem map_add_left (B : SepContinuousBilinForm 𝕜 E₁ E₂) (x₁ x₂ : E₁) (y : E₂) :
    B (x₁ + x₂) y = B x₁ y + B x₂ y := by
  change (B.toBilin (x₁ + x₂)) y = B.toBilin x₁ y + B.toBilin x₂ y
  rw [map_add, LinearMap.add_apply]
@[simp] theorem map_add_right (B : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y₁ y₂ : E₂) :
    B x (y₁ + y₂) = B x y₁ + B x y₂ := (B.toBilin x).map_add y₁ y₂
theorem map_smul_left (B : SepContinuousBilinForm 𝕜 E₁ E₂) (c : 𝕜) (x : E₁) (y : E₂) :
    B (c • x) y = c * B x y := by
  change (B.toBilin (c • x)) y = c * B.toBilin x y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
theorem map_smul_right (B : SepContinuousBilinForm 𝕜 E₁ E₂) (c : 𝕜) (x : E₁) (y : E₂) :
    B x (c • y) = c * B x y := by
  change (B.toBilin x) (c • y) = c * B.toBilin x y; rw [map_smul, smul_eq_mul]
end Basic

section ZeroStructure
variable {𝕜 E₁ E₂ : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
/-- Zero separately continuous bilinear form. -/
instance instZero : Zero (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨⟨0, fun _ ↦ continuous_const, fun _ ↦ continuous_const⟩⟩
@[simp] theorem zero_apply (x : E₁) (y : E₂) : (0 : SepContinuousBilinForm 𝕜 E₁ E₂) x y = 0 := rfl
@[simp] theorem toBilin_zero : (0 : SepContinuousBilinForm 𝕜 E₁ E₂).toBilin = 0 := rfl
end ZeroStructure

section ModuleStructure
variable {𝕜 E₁ E₂ : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
/-- Pointwise sum of separately continuous bilinear forms. -/
instance instAdd : Add (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.toBilin + B₂.toBilin,
    fun x ↦ (B₁.continuous_right x).add (B₂.continuous_right x),
    fun y ↦ (B₁.continuous_left y).add (B₂.continuous_left y)⟩⟩
/-- Pointwise negation of a separately continuous bilinear form. -/
instance instNeg : Neg (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun B ↦ ⟨-B.toBilin, fun x ↦ (B.continuous_right x).neg, fun y ↦ (B.continuous_left y).neg⟩⟩
/-- Pointwise difference of separately continuous bilinear forms. -/
instance instSub : Sub (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.toBilin - B₂.toBilin,
    fun x ↦ (B₁.continuous_right x).sub (B₂.continuous_right x),
    fun y ↦ (B₁.continuous_left y).sub (B₂.continuous_left y)⟩⟩
/-- Pointwise scalar multiplication of a separately continuous bilinear form by `c : 𝕜`. -/
instance instSMul : SMul 𝕜 (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun c B ↦ ⟨c • B.toBilin,
    fun x ↦ continuous_const.mul (B.continuous_right x),
    fun y ↦ continuous_const.mul (B.continuous_left y)⟩⟩
/-- Pointwise `ℕ`-scalar multiplication on `SepContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instNSMul : SMul ℕ (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun n B ↦ ⟨n • B.toBilin,
    fun x ↦ by
      have h : (fun y : E₂ ↦ (n • B.toBilin) x y) = fun y ↦ (n : 𝕜) * B.toBilin x y :=
        funext fun y ↦ nsmul_eq_mul n (B.toBilin x y)
      change Continuous (fun y : E₂ ↦ (n • B.toBilin) x y)
      rw [h]; exact continuous_const.mul (B.continuous_right x),
    fun y ↦ by
      have h : (fun x : E₁ ↦ (n • B.toBilin) x y) = fun x ↦ (n : 𝕜) * B.toBilin x y :=
        funext fun x ↦ nsmul_eq_mul n (B.toBilin x y)
      rw [h]; exact continuous_const.mul (B.continuous_left y)⟩⟩
/-- Pointwise `ℤ`-scalar multiplication on `SepContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instZSMul : SMul ℤ (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  ⟨fun z B ↦ ⟨z • B.toBilin,
    fun x ↦ by
      have h : (fun y : E₂ ↦ (z • B.toBilin) x y) = fun y ↦ (z : 𝕜) * B.toBilin x y :=
        funext fun y ↦ zsmul_eq_mul (B.toBilin x y) z
      change Continuous (fun y : E₂ ↦ (z • B.toBilin) x y)
      rw [h]; exact continuous_const.mul (B.continuous_right x),
    fun y ↦ by
      have h : (fun x : E₁ ↦ (z • B.toBilin) x y) = fun x ↦ (z : 𝕜) * B.toBilin x y :=
        funext fun x ↦ zsmul_eq_mul (B.toBilin x y) z
      rw [h]; exact continuous_const.mul (B.continuous_left y)⟩⟩
@[simp] theorem add_apply (B₁ B₂ : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (B₁ + B₂) x y = B₁ x y + B₂ x y := rfl
@[simp] theorem neg_apply (B : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (-B) x y = -B x y := rfl
@[simp] theorem sub_apply (B₁ B₂ : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (B₁ - B₂) x y = B₁ x y - B₂ x y := rfl
@[simp] theorem smul_apply (c : 𝕜) (B : SepContinuousBilinForm 𝕜 E₁ E₂) (x : E₁) (y : E₂) :
    (c • B) x y = c * B x y := rfl
@[simp] theorem toBilin_add (B₁ B₂ : SepContinuousBilinForm 𝕜 E₁ E₂) :
    (B₁ + B₂).toBilin = B₁.toBilin + B₂.toBilin := rfl
@[simp] theorem toBilin_neg (B : SepContinuousBilinForm 𝕜 E₁ E₂) : (-B).toBilin = -B.toBilin := rfl
@[simp] theorem toBilin_sub (B₁ B₂ : SepContinuousBilinForm 𝕜 E₁ E₂) :
    (B₁ - B₂).toBilin = B₁.toBilin - B₂.toBilin := rfl
@[simp] theorem toBilin_smul (c : 𝕜) (B : SepContinuousBilinForm 𝕜 E₁ E₂) :
    (c • B).toBilin = c • B.toBilin := rfl
/-- Additive commutative group structure on `SepContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instAddCommGroup : AddCommGroup (SepContinuousBilinForm 𝕜 E₁ E₂) :=
  Function.Injective.addCommGroup toBilin
    (fun _ _ h ↦ ext fun x y ↦ by rw [← coe_toBilin, ← coe_toBilin, h])
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `𝕜`-module structure on `SepContinuousBilinForm 𝕜 E₁ E₂`. -/
instance instModule : Module 𝕜 (SepContinuousBilinForm 𝕜 E₁ E₂) where
  one_smul B := ext fun x y ↦ one_mul (B x y)
  mul_smul c₁ c₂ B := ext fun x y ↦ mul_assoc c₁ c₂ (B x y)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c B₁ B₂ := ext fun x y ↦ mul_add c (B₁ x y) (B₂ x y)
  add_smul c₁ c₂ B := ext fun x y ↦ add_mul c₁ c₂ (B x y)
  zero_smul B := ext fun x y ↦ zero_mul (B x y)
end ModuleStructure
end SepContinuousBilinForm

section ToSepContinuous
variable {𝕜 E₁ E₂ : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]

/-- Canonical `𝕜`-linear inclusion from jointly continuous to separately continuous bilinear
forms. -/
def ContinuousBilinForm.toSepContinuous :
    ContinuousBilinForm 𝕜 E₁ E₂ →ₗ[𝕜] SepContinuousBilinForm 𝕜 E₁ E₂ where
  toFun B := ⟨B.toBilin, B.continuous_right, B.continuous_left⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ContinuousBilinForm.toSepContinuous_apply (B : ContinuousBilinForm 𝕜 E₁ E₂)
    (x : E₁) (y : E₂) : B.toSepContinuous x y = B x y := rfl

theorem ContinuousBilinForm.toSepContinuous_injective :
    Function.Injective (ContinuousBilinForm.toSepContinuous (𝕜 := 𝕜) (E₁ := E₁) (E₂ := E₂)) :=
  fun _ _ h ↦ ContinuousBilinForm.ext fun x y ↦
    congr_fun (congr_fun (congr_arg (fun T : SepContinuousBilinForm 𝕜 E₁ E₂ ↦ (T : E₁ → E₂ → 𝕜)) h)
      x) y
end ToSepContinuous

/-! ### Weak-dual canonical isomorphism (equations (C.2.3.1)–(C.2.3.2)) -/

section WeakDualTensorIsomorphism
variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Bilinear map sending `(x, y) : E × F` to the jointly continuous bilinear form
`(φ, ψ) ↦ φ x * ψ y` on `WeakDual 𝕜 E × WeakDual 𝕜 F`. -/
noncomputable def pureWeakDualBilin :
    E →ₗ[𝕜] F →ₗ[𝕜] ContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) where
  toFun x :=
    { toFun := fun y ↦
        { toBilin :=
            { toFun := fun φ ↦
                { toFun := fun ψ ↦ φ x * ψ y
                  map_add' := fun ψ₁ ψ₂ ↦ mul_add (φ x) (ψ₁ y) (ψ₂ y)
                  map_smul' := fun c ψ ↦ mul_left_comm (φ x) c (ψ y) }
              map_add' := fun φ₁ φ₂ ↦ by ext ψ; exact add_mul (φ₁ x) (φ₂ x) (ψ y)
              map_smul' := fun c φ ↦ by ext ψ; exact mul_assoc c (φ x) (ψ y) }
          continuous := ((WeakDual.eval_continuous x).comp continuous_fst).mul
            ((WeakDual.eval_continuous y).comp continuous_snd) }
      map_add' := fun y₁ y₂ ↦ ContinuousBilinForm.ext fun φ ψ ↦ by
        change φ x * ψ (y₁ + y₂) = φ x * ψ y₁ + φ x * ψ y₂; rw [map_add, mul_add]
      map_smul' := fun c y ↦ ContinuousBilinForm.ext fun φ ψ ↦ by
        change φ x * ψ (c • y) = c * (φ x * ψ y); rw [map_smul, smul_eq_mul, mul_left_comm] }
  map_add' x₁ x₂ := by
    ext y φ ψ; change φ (x₁ + x₂) * ψ y = φ x₁ * ψ y + φ x₂ * ψ y; rw [map_add, add_mul]
  map_smul' c x := by
    ext y φ ψ; change φ (c • x) * ψ y = c * (φ x * ψ y); rw [map_smul, smul_eq_mul, mul_assoc]

/-- Canonical `𝕜`-linear map `E ⊗[𝕜] F →ₗ[𝕜] ContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)`
sending a pure tensor `x ⊗ₜ y` to `(φ, ψ) ↦ φ x * ψ y`. -/
noncomputable def tensorToWeakDualBilin :
    (E ⊗[𝕜] F) →ₗ[𝕜] ContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  TensorProduct.lift (pureWeakDualBilin 𝕜 E F)

variable {𝕜 E F}

@[simp] theorem tensorToWeakDualBilin_tmul (x : E) (y : F) (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) :
    tensorToWeakDualBilin 𝕜 E F (x ⊗ₜ[𝕜] y) φ ψ = φ x * ψ y := rfl

/-- Evaluating `tensorToWeakDualBilin 𝕜 E F z φ ψ` coincides with applying `ψ` to the contraction
of `z` with `φ`. -/
theorem tensorToWeakDualBilin_apply_eq_lid (z : E ⊗[𝕜] F) (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) :
    tensorToWeakDualBilin 𝕜 E F z φ ψ =
      ψ (TensorProduct.lid 𝕜 F ((φ.toStrongDual.toLinearMap).rTensor F z)) := by
  induction z with
  | tmul x y =>
    rw [tensorToWeakDualBilin_tmul]
    simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, WeakDual.toStrongDual_apply,
      TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  | add u v hu hv => rw [map_add, ContinuousBilinForm.add_apply, hu, hv, map_add, map_add, map_add]

/-- When `E` and `F` have separating duals over `𝕜`, `tensorToWeakDualBilin 𝕜 E F` is injective. -/
theorem tensorToWeakDualBilin_injective [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    Function.Injective (tensorToWeakDualBilin 𝕜 E F) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨E₀, _, hE₀⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {z} (Set.finite_singleton z)
  obtain ⟨z₀, rfl⟩ := hE₀ rfl
  let b := Module.finBasis 𝕜 E₀
  suffices z₀ = 0 by simp [this]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨φ, hφ⟩ := (SeparatingDual.dualMap_surjective_iff (R := 𝕜) (V := E)
    (f := E₀.subtype)).mpr Subtype.val_injective (b.coord i)
  have hcoord : b.coord i = φ.toLinearMap.comp E₀.subtype := by
    ext x; exact (congr_fun (congr_arg DFunLike.coe hφ) x).symm
  rw [hcoord, LinearMap.rTensor_comp_apply]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun ψ ↦ ?_
  have h0 : tensorToWeakDualBilin 𝕜 E F (E₀.subtype.rTensor F z₀)
      (StrongDual.toWeakDual φ) (StrongDual.toWeakDual ψ) = 0 := by
    rw [hz, ContinuousBilinForm.zero_apply]
  rwa [tensorToWeakDualBilin_apply_eq_lid] at h0

/-- Every jointly continuous bilinear form on `WeakDual 𝕜 E × WeakDual 𝕜 F` comes from a tensor in
`E ⊗[𝕜] F`. -/
theorem tensorToWeakDualBilin_surjective :
    Function.Surjective (tensorToWeakDualBilin 𝕜 E F) := by
  classical
  intro B
  let pE : SeminormFamily 𝕜 (WeakDual 𝕜 E) E := (topDualPairing 𝕜 E).toSeminormFamily
  let pF : SeminormFamily 𝕜 (WeakDual 𝕜 F) F := (topDualPairing 𝕜 F).toSeminormFamily
  obtain ⟨s, t, C, hC⟩ := TauCeti.exists_bilinearMap_seminorm_bound pE pF
    (topDualPairing 𝕜 E).weakBilin_withSeminorms (topDualPairing 𝕜 F).weakBilin_withSeminorms
    (normSeminorm 𝕜 𝕜) continuous_norm B.toBilin B.continuous
  let evE : WeakDual 𝕜 E →ₗ[𝕜] (s → 𝕜) :=
    { toFun := fun φ x ↦ φ x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let evF : WeakDual 𝕜 F →ₗ[𝕜] (t → 𝕜) :=
    { toFun := fun ψ y ↦ ψ y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hkerE : ∀ φ : WeakDual 𝕜 E, evE φ = 0 → ∀ ψ : WeakDual 𝕜 F, B φ ψ = 0 := fun φ hφ ψ ↦ by
    have hsup : (s.sup pE) φ = 0 := le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun x hx ↦ by
      have hx0 : φ x = 0 := congr_fun hφ ⟨x, hx⟩; change ‖φ x‖ ≤ 0; rw [hx0, norm_zero])
      (apply_nonneg _ _)
    have hle := hC φ ψ; simp only [coe_normSeminorm, hsup, mul_zero, zero_mul] at hle
    exact norm_le_zero_iff.mp hle
  have hkerF : ∀ ψ : WeakDual 𝕜 F, evF ψ = 0 → ∀ φ : WeakDual 𝕜 E, B φ ψ = 0 := fun ψ hψ φ ↦ by
    have hsup : (t.sup pF) ψ = 0 := le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun y hy ↦ by
      have hy0 : ψ y = 0 := congr_fun hψ ⟨y, hy⟩; change ‖ψ y‖ ≤ 0; rw [hy0, norm_zero])
      (apply_nonneg _ _)
    have hle := hC φ ψ; simp only [coe_normSeminorm, hsup, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  obtain ⟨rE, hrE⟩ := (LinearMap.range evE).subtype.exists_leftInverse_of_injective
    (LinearMap.range evE).ker_subtype
  obtain ⟨rF, hrF⟩ := (LinearMap.range evF).subtype.exists_leftInverse_of_injective
    (LinearMap.range evF).ker_subtype
  obtain ⟨secE, hsecE⟩ :=
    evE.rangeRestrict.exists_rightInverse_of_surjective evE.range_rangeRestrict
  obtain ⟨secF, hsecF⟩ :=
    evF.rangeRestrict.exists_rightInverse_of_surjective evF.range_rangeRestrict
  let lE : (s → 𝕜) →ₗ[𝕜] WeakDual 𝕜 E := secE.comp rE
  let lF : (t → 𝕜) →ₗ[𝕜] WeakDual 𝕜 F := secF.comp rF
  have hlE : ∀ φ : WeakDual 𝕜 E, evE (lE (evE φ)) = evE φ := fun φ ↦ by
    have hr : rE (evE φ) = evE.rangeRestrict φ := by
      change (rE.comp (LinearMap.range evE).subtype) (evE.rangeRestrict φ) = _
      rw [hrE, LinearMap.id_apply]
    have hsec : evE.rangeRestrict (secE (evE.rangeRestrict φ)) = evE.rangeRestrict φ := by
      change (evE.rangeRestrict.comp secE) (evE.rangeRestrict φ) = _; rw [hsecE, LinearMap.id_apply]
    change (evE.rangeRestrict (secE (rE (evE φ))) : s → 𝕜) = (evE.rangeRestrict φ : s → 𝕜)
    rw [hr, hsec]
  have hlF : ∀ ψ : WeakDual 𝕜 F, evF (lF (evF ψ)) = evF ψ := fun ψ ↦ by
    have hr : rF (evF ψ) = evF.rangeRestrict ψ := by
      change (rF.comp (LinearMap.range evF).subtype) (evF.rangeRestrict ψ) = _
      rw [hrF, LinearMap.id_apply]
    have hsec : evF.rangeRestrict (secF (evF.rangeRestrict ψ)) = evF.rangeRestrict ψ := by
      change (evF.rangeRestrict.comp secF) (evF.rangeRestrict ψ) = _; rw [hsecF, LinearMap.id_apply]
    change (evF.rangeRestrict (secF (rF (evF ψ))) : t → 𝕜) = (evF.rangeRestrict ψ : t → 𝕜)
    rw [hr, hsec]
  let c : s → t → 𝕜 := fun x y ↦ B (lE (Pi.single x 1)) (lF (Pi.single y 1))
  refine ⟨∑ x : s, ∑ y : t, c x y • (x.1 ⊗ₜ[𝕜] y.1), ?_⟩
  ext φ ψ
  have hB_factor : B φ ψ = B (lE (evE φ)) (lF (evF ψ)) := by
    have h1 : B (φ - lE (evE φ)) ψ = 0 := hkerE _ (by simp [hlE]) ψ
    have h2 : B (lE (evE φ)) (ψ - lF (evF ψ)) = 0 := hkerF _ (by simp [hlF]) _
    have h1' : B φ ψ - B (lE (evE φ)) ψ = 0 := by
      change (B.toBilin φ) ψ - (B.toBilin (lE (evE φ))) ψ = 0
      rw [← LinearMap.sub_apply, ← map_sub]; exact h1
    have h2' : B (lE (evE φ)) ψ - B (lE (evE φ)) (lF (evF ψ)) = 0 := by
      change (B.toBilin (lE (evE φ))) ψ - (B.toBilin (lE (evE φ))) (lF (evF ψ)) = 0
      rw [← map_sub]; exact h2
    exact (sub_eq_zero.mp h1').trans (sub_eq_zero.mp h2')
  have hsumE : evE φ = ∑ x : s, φ x.1 • Pi.single x (1 : 𝕜) := by
    ext x; change φ x.1 = (∑ x' : s, φ x'.1 • Pi.single x' (1 : 𝕜)) x
    simp [Finset.sum_apply, Pi.single_apply]
  have hsumF : evF ψ = ∑ y : t, ψ y.1 • Pi.single y (1 : 𝕜) := by
    ext y; change ψ y.1 = (∑ y' : t, ψ y'.1 • Pi.single y' (1 : 𝕜)) y
    simp [Finset.sum_apply, Pi.single_apply]
  have hB_expand : B (lE (evE φ)) (lF (evF ψ)) =
      ∑ x : s, ∑ y : t, c x y * (φ x.1 * ψ y.1) := by
    rw [hsumE, hsumF, map_sum, map_sum]
    change B.toBilin (∑ x : s, lE (φ x.1 • Pi.single x 1))
      (∑ y : t, lF (ψ y.1 • Pi.single y 1)) = _
    have hleft : B.toBilin (∑ x : s, lE (φ x.1 • Pi.single x 1)) =
        ∑ x : s, B.toBilin (lE (φ x.1 • Pi.single x 1)) := map_sum B.toBilin _ _
    rw [hleft, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
    change φ x.1 * (ψ y.1 * c x y) = c x y * (φ x.1 * ψ y.1)
    ring
  rw [hB_factor, hB_expand, map_sum, ContinuousBilinForm.finset_sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sum, ContinuousBilinForm.finset_sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, ContinuousBilinForm.smul_apply, tensorToWeakDualBilin_tmul]

variable (𝕜 E F) in
/-- **Canonical isomorphism (C.2.3.1)–(C.2.3.2)**: for topological vector spaces `E, F` with
separating duals over a nontrivially normed field `𝕜`, the algebraic tensor product `E ⊗[𝕜] F` is
linearly isomorphic to `ContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)`. -/
noncomputable def tensorEquivWeakDualBilin [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    (E ⊗[𝕜] F) ≃ₗ[𝕜] ContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  LinearEquiv.ofBijective (tensorToWeakDualBilin 𝕜 E F)
    ⟨tensorToWeakDualBilin_injective, tensorToWeakDualBilin_surjective⟩

@[simp] theorem tensorEquivWeakDualBilin_apply [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F]
    (z : E ⊗[𝕜] F) : tensorEquivWeakDualBilin 𝕜 E F z = tensorToWeakDualBilin 𝕜 E F z := rfl
end WeakDualTensorIsomorphism

end LocallyConvex

/-! ### Dual Mackey topology, Montel dual comparison, and Schwartz/nuclear Montel spaces -/

section DualMackeyAndMontel

/-- The continuous dual `E'` equipped with the Mackey topology `τ(E', E)` induced by the canonical
pairing `topDualPairing 𝕜 E`. -/
abbrev LocallyConvex.DualMackey (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] :=
  MackeySpace (topDualPairing 𝕜 E)

section MackeyDiskBounded
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E]

/-- Every Mackey disk `K ⊆ E` for `topDualPairing 𝕜 E` in a polynormable space `E` is
von Neumann bounded (`Bornology.IsVonNBounded 𝕜 K`). -/
theorem IsMackeyDisk.isVonNBounded_of_polynormable [PolynormableSpace 𝕜 E] {K : Set E}
    (hK : (topDualPairing 𝕜 E).IsMackeyDisk K) : Bornology.IsVonNBounded 𝕜 K := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  rw [(PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded]
  intro ⟨p, hp⟩
  let piP : E →L[𝕜] p.LocalCompletion :=
    { toLinearMap := p.toLocalCompletion, cont := p.continuous_toLocalCompletion hp }
  let ev : K → StrongDual 𝕜 p.LocalCompletion →L[𝕜] 𝕜 :=
    fun x ↦ NormedSpace.inclusionInDoubleDual 𝕜 p.LocalCompletion (piP x.1)
  have hpt : ∀ ψ : StrongDual 𝕜 p.LocalCompletion, ∃ C : ℝ, ∀ x : K, ‖ev x ψ‖ ≤ C := fun ψ ↦
    ⟨(topDualPairing 𝕜 E).mackeySeminorm K hK (ψ.comp piP), fun x ↦ by
      simpa [ev, piP, NormedSpace.dual_def] using
        (topDualPairing 𝕜 E).norm_apply_le_mackeySeminorm hK (ψ.comp piP) x.2⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  refine ⟨max M 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hnorm : p x = ‖ev ⟨x, hx⟩‖ := by
    have hisom := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := p.LocalCompletion)).norm_map (piP x)
    calc p x = ‖piP x‖ := (Seminorm.norm_toLocalCompletion p x).symm
      _ = ‖NormedSpace.inclusionInDoubleDualLi 𝕜 (piP x)‖ := hisom.symm
      _ = ‖ev ⟨x, hx⟩‖ := rfl
  have hle : ‖ev ⟨x, hx⟩‖ ≤ M := hM ⟨x, hx⟩
  change p x < max M 0 + 1
  linarith [le_max_left M 0]
end MackeyDiskBounded

section MackeyDiskClosed
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

/-- In a Hausdorff polynormable space `E`, every Mackey disk `K ⊆ E` for `topDualPairing 𝕜 E` is
closed in `E`. -/
theorem IsMackeyDisk.isClosed_of_t2 [PolynormableSpace 𝕜 E] [T2Space E] {K : Set E}
    (hK : (topDualPairing 𝕜 E).IsMackeyDisk K) : IsClosed K := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.continuousSMul 𝕜 E
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  have : SeparatingDual 𝕜 E := ⟨fun x hx ↦ by
    obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
    exact ⟨f, fun h ↦ by simp [h] at hf⟩⟩
  have : T2Space (WeakBilin (topDualPairing 𝕜 E).flip) :=
    inferInstanceAs (T2Space (WeakSpace 𝕜 E))
  have hwk_closed : IsClosed (toWeakBilin (topDualPairing 𝕜 E).flip '' K) := hK.isCompact.isClosed
  have hpre : (toWeakSpaceCLM 𝕜 E) ⁻¹' (toWeakBilin (topDualPairing 𝕜 E).flip '' K) = K := by
    ext x
    exact ⟨by rintro ⟨y, hy, hyx⟩; have hxy : y = x := hyx; exact hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  exact hpre ▸ hwk_closed.preimage (toWeakSpaceCLM 𝕜 E).continuous
end MackeyDiskClosed

namespace LocallyConvex.DualMackey

section MontelDualComparison
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
  [MontelSpace 𝕜 E]

/-- **Remark C.2.3.1**: on the continuous dual of a Hausdorff polynormable Montel space `E`, the
Mackey topology `τ(E', E)` coincides with the topology of compact convergence `E →L_c[𝕜] 𝕜`. -/
noncomputable def equivCompactConvergenceCLE : DualMackey 𝕜 E ≃L[𝕜] (E →L_c[𝕜] 𝕜) :=
  { toLinearEquiv := (toMackeySpace (topDualPairing 𝕜 E)).symm
    continuous_toFun := by
      have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
      have := PolynormableSpace.continuousSMul 𝕜 E
      have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
      have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
      let e : DualMackey 𝕜 E ≃ₗ[𝕜] (E →L_c[𝕜] 𝕜) := (toMackeySpace (topDualPairing 𝕜 E)).symm
      refine continuous_of_continuousAt_zero e.toLinearMap ?_
      rw [ContinuousAt, map_zero,
        (MackeySpace.withSeminorms (topDualPairing 𝕜 E)).hasBasis_zero_ball.tendsto_iff
          (CompactConvergenceCLM.hasBasis_nhds_zero_of_basis
            (Metric.nhds_basis_ball (x := (0 : 𝕜))))]
      rintro ⟨K, ε⟩ ⟨hK_cpt, hε_pos⟩
      let D : Set E := closedAbsConvexHull 𝕜 (insert (0 : E) K)
      have hD_bdd : IsVonNBounded 𝕜 D :=
        Bornology.IsVonNBounded.closedAbsConvexHull ((hK_cpt.isVonNBounded 𝕜).insert 0)
      have hD_cpt : IsCompact D :=
        MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closedAbsConvexHull hD_bdd
      have hD_mackey : (topDualPairing 𝕜 E).IsMackeyDisk D :=
        ⟨subset_closedAbsConvexHull (mem_insert 0 K), absConvex_convexClosedHull.1,
          absConvex_convexClosedHull.2.lift ℝ, hD_cpt.image (toWeakSpaceCLM 𝕜 E).continuous⟩
      refine ⟨({⟨D, hD_mackey⟩}, ε), hε_pos, fun φ hφ x hxK ↦ ?_⟩
      rw [Seminorm.mem_ball_zero, Finset.sup_singleton, MackeySpace.seminormFamily_apply] at hφ
      rw [Metric.mem_ball, dist_zero_right]
      exact ((topDualPairing 𝕜 E).norm_apply_le_mackeySeminorm hD_mackey (e φ)
        (subset_closedAbsConvexHull (mem_insert_of_mem 0 hxK))).trans_lt hφ
    continuous_invFun := by
      have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
      have := PolynormableSpace.continuousSMul 𝕜 E
      let e : DualMackey 𝕜 E ≃ₗ[𝕜] (E →L_c[𝕜] 𝕜) := (toMackeySpace (topDualPairing 𝕜 E)).symm
      refine continuous_of_continuousAt_zero e.symm.toLinearMap ?_
      rw [ContinuousAt, map_zero,
        (CompactConvergenceCLM.hasBasis_nhds_zero_of_basis
          (Metric.nhds_basis_ball (x := (0 : 𝕜)))).tendsto_iff
          (MackeySpace.withSeminorms (topDualPairing 𝕜 E)).hasBasis_zero_ball]
      rintro ⟨s, ε⟩ hε_pos
      obtain ⟨K₀, hK₀, hsub⟩ := (topDualPairing 𝕜 E).exists_isMackeyDisk_superset_finset s
      have hK₀_cpt : IsCompact K₀ :=
        MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜
          (IsMackeyDisk.isClosed_of_t2 hK₀) (IsMackeyDisk.isVonNBounded_of_polynormable hK₀)
      refine ⟨(K₀, ε / 2), ⟨hK₀_cpt, half_pos hε_pos⟩, fun φ hφ ↦ ?_⟩
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hε_pos fun J hJ ↦ ?_
      rw [MackeySpace.seminormFamily_apply]
      have hle : (topDualPairing 𝕜 E).mackeySeminorm J.1 J.2 ((toMackeySpace _).symm (e.symm φ)) ≤
          ε / 2 := (LinearMap.mackeySeminorm_le_iff _ _).mpr fun x hxJ ↦ by
        have hmem := hφ x (hsub J hJ hxJ); rw [Metric.mem_ball, dist_zero_right] at hmem
        exact hmem.le
      exact hle.trans_lt (half_lt_self hε_pos) }

@[simp] theorem equivCompactConvergenceCLE_apply (φ : DualMackey 𝕜 E) (x : E) :
    equivCompactConvergenceCLE φ x = ((toMackeySpace (topDualPairing 𝕜 E)).symm φ) x := rfl
@[simp] theorem equivCompactConvergenceCLE_symm_apply (φ : E →L_c[𝕜] 𝕜) (x : E) :
    ((toMackeySpace (topDualPairing 𝕜 E)).symm (equivCompactConvergenceCLE.symm φ)) x = φ x := rfl

/-- **Remark C.2.3.1**: on the continuous dual of a Hausdorff polynormable Montel space `E`, the
Mackey topology `τ(E', E)` coincides with the strong dual topology `StrongDual 𝕜 E`. -/
noncomputable def equivStrongDualCLE : DualMackey 𝕜 E ≃L[𝕜] StrongDual 𝕜 E :=
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.continuousSMul 𝕜 E
  equivCompactConvergenceCLE.trans
    (ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id 𝕜) E 𝕜).symm

@[simp] theorem equivStrongDualCLE_apply (φ : DualMackey 𝕜 E) (x : E) :
    equivStrongDualCLE φ x = ((toMackeySpace (topDualPairing 𝕜 E)).symm φ) x := rfl
@[simp] theorem equivStrongDualCLE_symm_apply (φ : StrongDual 𝕜 E) (x : E) :
    ((toMackeySpace (topDualPairing 𝕜 E)).symm (equivStrongDualCLE.symm φ)) x = φ x := rfl
end MontelDualComparison

end LocallyConvex.DualMackey

section SchwartzNuclearMontel
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace 𝕜 E] [CompleteSpace E]

/-- Every complete polynormable Schwartz space over `[RCLike 𝕜]` is a Montel space. -/
theorem IsSchwartzSpace.montelSpace [IsSchwartzSpace 𝕜 E] : MontelSpace 𝕜 E :=
  ⟨fun _ hcl hbdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hcl hbdd⟩

/-- Every complete polynormable nuclear space over `[RCLike 𝕜]` is a Montel space. -/
theorem IsNuclearSpace.montelSpace [IsNuclearSpace 𝕜 E] : MontelSpace 𝕜 E :=
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  IsSchwartzSpace.montelSpace
end SchwartzNuclearMontel

end DualMackeyAndMontel

/-! ### Linear isomorphisms `L(E'_τ, F) ≃ B_sep(E'_σ, F'_σ)` and `L(E'_σ, F_σ) ≃ B_sep` -/

namespace LocallyConvex

section SepBilinHelpers
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Every Hausdorff polynormable space over `[RCLike 𝕜]` has separating dual. -/
theorem separatingDual_of_polynormable_t2 {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X] :
    SeparatingDual 𝕜 X := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  have := PolynormableSpace.continuousSMul 𝕜 X
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace ℝ X := (PolynormableSpace.withSeminorms 𝕜 X).toLocallyConvexSpace
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
  exact ⟨f, fun h ↦ by simp [h] at hf⟩

/-- For a separately continuous bilinear form `B` on `WeakDual 𝕜 E × WeakDual 𝕜 F` and
`φ : WeakDual 𝕜 E`, there exists a unique `y : F` such that `∀ ψ, ψ y = B φ ψ`. -/
theorem sepBilin_existsUnique_right [SeparatingDual 𝕜 F]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) (φ : WeakDual 𝕜 E) :
    ∃! y : F, ∀ ψ : WeakDual 𝕜 F, ψ y = B φ ψ := by
  let l : StrongDual 𝕜 (WeakDual 𝕜 F) :=
    { toLinearMap := B.toBilin φ, cont := B.continuous_right φ }
  obtain ⟨y, hy⟩ := WeakDual.exists_forall_apply_eq_apply l
  refine ⟨y, fun ψ ↦ (hy ψ).symm, fun y' hy' ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun ψ ↦
      (hy' (StrongDual.toWeakDual ψ)).trans (hy (StrongDual.toWeakDual ψ))⟩

/-- Linear map `WeakDual 𝕜 E →ₗ[𝕜] F` induced by a separately continuous bilinear form on
`WeakDual 𝕜 E × WeakDual 𝕜 F`. -/
noncomputable def sepBilinToLinearMap [SeparatingDual 𝕜 F]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) : WeakDual 𝕜 E →ₗ[𝕜] F where
  toFun φ := (sepBilin_existsUnique_right B φ).choose
  map_add' φ₁ φ₂ := (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun ψ ↦ by
    have h12 := (sepBilin_existsUnique_right B (φ₁ + φ₂)).choose_spec.1 (StrongDual.toWeakDual ψ)
    have h1 := (sepBilin_existsUnique_right B φ₁).choose_spec.1 (StrongDual.toWeakDual ψ)
    have h2 := (sepBilin_existsUnique_right B φ₂).choose_spec.1 (StrongDual.toWeakDual ψ)
    change StrongDual.toWeakDual ψ _ = _; rw [h12, B.map_add_left, ← h1, ← h2]
    exact (map_add ψ _ _).symm
  map_smul' c φ := (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun ψ ↦ by
    have hc := (sepBilin_existsUnique_right B (c • φ)).choose_spec.1 (StrongDual.toWeakDual ψ)
    have h1 := (sepBilin_existsUnique_right B φ).choose_spec.1 (StrongDual.toWeakDual ψ)
    change StrongDual.toWeakDual ψ _ = _; rw [hc, B.map_smul_left, ← h1]
    exact (map_smul ψ c _).symm

/-- Pointwise evaluation characterization of `sepBilinToLinearMap`. -/
theorem dual_apply_sepBilinToLinearMap [SeparatingDual 𝕜 F]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F))
    (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) : ψ (sepBilinToLinearMap B φ) = B φ ψ :=
  (sepBilin_existsUnique_right B φ).choose_spec.1 ψ

/-- For a separately continuous bilinear form `B` on `WeakDual 𝕜 E × WeakDual 𝕜 F` and
`ψ : WeakDual 𝕜 F`, there exists a unique `x : E` such that `∀ φ, φ x = B φ ψ`. -/
theorem sepBilin_existsUnique_left [SeparatingDual 𝕜 E]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) (ψ : WeakDual 𝕜 F) :
    ∃! x : E, ∀ φ : WeakDual 𝕜 E, φ x = B φ ψ := by
  let l : StrongDual 𝕜 (WeakDual 𝕜 E) :=
    { toLinearMap := B.toBilin.flip ψ, cont := B.continuous_left ψ }
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply l
  refine ⟨x, fun φ ↦ (hx φ).symm, fun x' hx' ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦
      (hx' (StrongDual.toWeakDual φ)).trans (hx (StrongDual.toWeakDual φ))⟩

/-- Transpose of a separately continuous bilinear form `B` on `WeakDual 𝕜 E × WeakDual 𝕜 F` as a
linear map `WeakDual 𝕜 F →ₗ[𝕜] E`. -/
noncomputable def sepBilinTransposeLinear [SeparatingDual 𝕜 E]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) : WeakDual 𝕜 F →ₗ[𝕜] E where
  toFun ψ := (sepBilin_existsUnique_left B ψ).choose
  map_add' ψ₁ ψ₂ := (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦ by
    have h12 := (sepBilin_existsUnique_left B (ψ₁ + ψ₂)).choose_spec.1 (StrongDual.toWeakDual φ)
    have h1 := (sepBilin_existsUnique_left B ψ₁).choose_spec.1 (StrongDual.toWeakDual φ)
    have h2 := (sepBilin_existsUnique_left B ψ₂).choose_spec.1 (StrongDual.toWeakDual φ)
    change StrongDual.toWeakDual φ _ = _; rw [h12, B.map_add_right, ← h1, ← h2]
    exact (map_add φ _ _).symm
  map_smul' c ψ := (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦ by
    have hc := (sepBilin_existsUnique_left B (c • ψ)).choose_spec.1 (StrongDual.toWeakDual φ)
    have h1 := (sepBilin_existsUnique_left B ψ).choose_spec.1 (StrongDual.toWeakDual φ)
    change StrongDual.toWeakDual φ _ = _; rw [hc, B.map_smul_right, ← h1]
    exact (map_smul φ c _).symm

/-- Pointwise evaluation characterization of `sepBilinTransposeLinear`. -/
theorem dual_apply_sepBilinTransposeLinear [SeparatingDual 𝕜 E]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F))
    (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) : φ (sepBilinTransposeLinear B ψ) = B φ ψ :=
  (sepBilin_existsUnique_left B ψ).choose_spec.1 φ

/-- For any continuous seminorm `p` on a topological additive group `F` and any `y : F`, there
exists `ψ : WeakDual 𝕜 F` with `∀ z, ‖ψ z‖ ≤ p z` and `‖ψ y‖ = p y`. -/
theorem exists_weakDual_le_seminorm_norm_eq [IsTopologicalAddGroup F]
    {p : Seminorm 𝕜 F} (hp : Continuous p) (y : F) :
    ∃ ψ : WeakDual 𝕜 F, (∀ z : F, ‖ψ z‖ ≤ p z) ∧ ‖ψ y‖ = p y := by
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' 𝕜 (p.toLocalCompletion y)
  let piP : F →L[𝕜] p.LocalCompletion :=
    { toLinearMap := p.toLocalCompletion, cont := p.continuous_toLocalCompletion hp }
  refine ⟨StrongDual.toWeakDual (g.comp piP), fun z ↦ ?_, ?_⟩
  · calc ‖g (p.toLocalCompletion z)‖ ≤ ‖g‖ * ‖p.toLocalCompletion z‖ := g.le_opNorm _
      _ ≤ 1 * p z := by
        rw [Seminorm.norm_toLocalCompletion]
        exact mul_le_mul_of_nonneg_right hg_norm (apply_nonneg p z)
      _ = p z := one_mul _
  · change ‖g (p.toLocalCompletion y)‖ = p y
    rw [hg_eq, RCLike.norm_ofReal, abs_norm, Seminorm.norm_toLocalCompletion]
end SepBilinHelpers

section SepBilinCLMIsomorphisms
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- **Equation (C.2.3.3) (Mackey form)**: for Hausdorff polynormable spaces `E` and `F` over
`[RCLike 𝕜]`, there is a canonical `𝕜`-linear isomorphism
`(DualMackey 𝕜 E →L[𝕜] F) ≃ₗ[𝕜] SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)`
sending `f` to `(φ, ψ) ↦ ψ (f φ)`. -/
noncomputable def clmDualMackeyEquivSepBilin [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    (DualMackey 𝕜 E →L[𝕜] F) ≃ₗ[𝕜]
      SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  let _ : SeparatingDual 𝕜 E := separatingDual_of_polynormable_t2
  let _ : SeparatingDual 𝕜 F := separatingDual_of_polynormable_t2
  let evalF : F →ₗ[𝕜] WeakDual 𝕜 F →ₗ[𝕜] 𝕜 :=
    { toFun := fun y ↦
        { toFun := fun ψ ↦ ψ y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_add' := fun y₁ y₂ ↦ by ext ψ; exact map_add ψ y₁ y₂
      map_smul' := fun c y ↦ by ext ψ; exact map_smul ψ c y }
  let toM : WeakDual 𝕜 E →ₗ[𝕜] DualMackey 𝕜 E :=
    (toMackeySpace (topDualPairing 𝕜 E)).toLinearMap.comp WeakDual.toStrongDual.toLinearMap
  let fromM : DualMackey 𝕜 E →ₗ[𝕜] WeakDual 𝕜 E :=
    StrongDual.toWeakDual.toLinearMap.comp (toMackeySpace (topDualPairing 𝕜 E)).symm.toLinearMap
  { toFun := fun f ↦
      { toBilin := evalF.comp (f.toLinearMap.comp toM)
        continuous_right := fun φ ↦ WeakDual.eval_continuous (f (toM φ))
        continuous_left := fun ψ ↦ by
          obtain ⟨x, hx⟩ := mackeyEval_surjective (topDualPairing 𝕜 E) (ψ.toStrongDual.comp f)
          have hfun : (fun φ : WeakDual 𝕜 E ↦ (evalF.comp (f.toLinearMap.comp toM)) φ ψ) =
              fun φ : WeakDual 𝕜 E ↦ φ x := funext fun φ ↦
            (DFunLike.congr_fun hx (toM φ)).symm
          rw [hfun]; exact WeakDual.eval_continuous x }
    invFun := fun B ↦
      let L : DualMackey 𝕜 E →ₗ[𝕜] F := (sepBilinToLinearMap B).comp fromM
      { toLinearMap := L
        cont := by
          have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
          have := PolynormableSpace.continuousSMul 𝕜 E
          have := PolynormableSpace.continuousSMul 𝕜 F
          refine WithSeminorms.continuous_of_isBounded
            (MackeySpace.withSeminorms (topDualPairing 𝕜 E))
            (PolynormableSpace.withSeminorms 𝕜 F) L fun ⟨p, hp⟩ ↦ ?_
          let V : Set F := p.closedBall 0 1
          have hV_nhds : V ∈ 𝓝 (0 : F) :=
            Filter.mem_of_superset (p.ball_mem_nhds hp zero_lt_one) (p.ball_subset_closedBall 0 1)
          let P : Set (WeakDual 𝕜 F) := WeakDual.polar 𝕜 V
          have hP_cpt : IsCompact P := WeakDual.isCompact_polar_of_mem_nhds hV_nhds
          let T : WeakDual 𝕜 F →ₗ[𝕜] E := sepBilinTransposeLinear B
          let K : Set E := T '' P
          have hK_mackey : (topDualPairing 𝕜 E).IsMackeyDisk K := by
            have hP_bal : Balanced 𝕜 P := by
              rintro c hc _ ⟨ψ, hψ, rfl⟩ x hx
              change ‖(c • ψ) x‖ ≤ 1; change ‖c * ψ x‖ ≤ 1; rw [norm_mul]
              exact (mul_le_mul hc (hψ x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hP_conv : Convex ℝ P := by
              intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab x hx
              change ‖(a • ψ₁ + b • ψ₂) x‖ ≤ 1
              have hval : (a • ψ₁ + b • ψ₂) x = (a : 𝕜) * ψ₁ x + (b : 𝕜) * ψ₂ x := by
                change (a • ψ₁) x + (b • ψ₂) x = _
                rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply]
              rw [hval]
              calc ‖(a : 𝕜) * ψ₁ x + (b : 𝕜) * ψ₂ x‖
                  ≤ ‖(a : 𝕜) * ψ₁ x‖ + ‖(b : 𝕜) * ψ₂ x‖ := norm_add_le _ _
                _ = a * ‖ψ₁ x‖ + b * ‖ψ₂ x‖ := by
                  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                    abs_of_nonneg ha, abs_of_nonneg hb]
                _ ≤ a * 1 + b * 1 := add_le_add
                  (mul_le_mul_of_nonneg_left (hψ₁ x hx) ha)
                  (mul_le_mul_of_nonneg_left (hψ₂ x hx) hb)
                _ = 1 := by linarith
            refine ⟨⟨0, StrongDual.zero_mem_polar 𝕜 V, T.map_zero⟩, ?_,
              hP_conv.linear_image (T.restrictScalars ℝ), ?_⟩
            · rintro c hc _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
              exact ⟨c • ψ, hP_bal c hc (smul_mem_smul_set hψ), T.map_smul c ψ⟩
            · have hTw : Continuous (fun ψ : WeakDual 𝕜 F ↦
                  toWeakBilin (topDualPairing 𝕜 E).flip (T ψ)) :=
                WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 E).flip fun φ ↦ by
                  have heq : (fun ψ : WeakDual 𝕜 F ↦
                      (topDualPairing 𝕜 E).flip (toWeakBilin (topDualPairing 𝕜 E).flip (T ψ)) φ) =
                      fun ψ : WeakDual 𝕜 F ↦ B (StrongDual.toWeakDual φ) ψ := funext fun ψ ↦
                    dual_apply_sepBilinTransposeLinear B (StrongDual.toWeakDual φ) ψ
                  rw [heq]; exact B.continuous_right (StrongDual.toWeakDual φ)
              simpa [K, Set.image_image] using hP_cpt.image hTw
          refine ⟨{⟨K, hK_mackey⟩}, 1, fun φ ↦ ?_⟩
          rw [Finset.sup_singleton, one_smul]
          change p (L φ) ≤ (topDualPairing 𝕜 E).mackeySeminorm K hK_mackey
            ((toMackeySpace (topDualPairing 𝕜 E)).symm φ)
          obtain ⟨ψ, hψ_le, hψ_eq⟩ := exists_weakDual_le_seminorm_norm_eq hp (L φ)
          have hψP : ψ ∈ P := fun z hz ↦
            (hψ_le z).trans (by simpa [V, Seminorm.mem_closedBall_zero] using hz)
          have hval : ψ (L φ) = ((toMackeySpace (topDualPairing 𝕜 E)).symm φ) (T ψ) := by
            change ψ (sepBilinToLinearMap B (fromM φ)) = _
            rw [dual_apply_sepBilinToLinearMap, ← dual_apply_sepBilinTransposeLinear]; rfl
          rw [← hψ_eq, hval]
          exact (topDualPairing 𝕜 E).norm_apply_le_mackeySeminorm hK_mackey _ ⟨ψ, hψP, rfl⟩ }
    map_add' := fun f₁ f₂ ↦ SepContinuousBilinForm.ext fun φ ψ ↦ by
      change ψ ((f₁ + f₂) (toM φ)) = ψ (f₁ (toM φ)) + ψ (f₂ (toM φ))
      exact map_add ψ (f₁ (toM φ)) (f₂ (toM φ))
    map_smul' := fun c f ↦ SepContinuousBilinForm.ext fun φ ψ ↦ by
      change ψ ((c • f) (toM φ)) = c * ψ (f (toM φ))
      exact (map_smul ψ c (f (toM φ))).trans (smul_eq_mul c _)
    left_inv := fun f ↦ by
      ext φ
      refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun ψ ↦ ?_
      change StrongDual.toWeakDual ψ (sepBilinToLinearMap _ (fromM φ)) = ψ (f φ)
      rw [dual_apply_sepBilinToLinearMap]; rfl
    right_inv := fun B ↦ SepContinuousBilinForm.ext fun φ ψ ↦ by
      change ψ (sepBilinToLinearMap B φ) = B φ ψ
      exact dual_apply_sepBilinToLinearMap B φ ψ }

@[simp] theorem clmDualMackeyEquivSepBilin_apply [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    (f : DualMackey 𝕜 E →L[𝕜] F) (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) :
    clmDualMackeyEquivSepBilin 𝕜 E F f φ ψ =
      ψ (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) := rfl

@[simp] theorem dual_apply_clmDualMackeyEquivSepBilin_symm [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F))
    (φ : DualMackey 𝕜 E) (ψ : WeakDual 𝕜 F) :
    ψ ((clmDualMackeyEquivSepBilin 𝕜 E F).symm B φ) =
      B (StrongDual.toWeakDual ((toMackeySpace (topDualPairing 𝕜 E)).symm φ)) ψ := by
  let _ : SeparatingDual 𝕜 F := separatingDual_of_polynormable_t2
  exact dual_apply_sepBilinToLinearMap B
    (StrongDual.toWeakDual ((toMackeySpace (topDualPairing 𝕜 E)).symm φ)) ψ
end SepBilinCLMIsomorphisms

section WeakDualCLMIsomorphism
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- **Equation (C.2.3.3) (weak form)**: for topological vector spaces `E, F` with
`[SeparatingDual 𝕜 F]`, there is a canonical `𝕜`-linear isomorphism
`(WeakDual 𝕜 E →L[𝕜] WeakSpace 𝕜 F) ≃ₗ[𝕜] SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)`
sending `f` to `(φ, ψ) ↦ ψ ((toWeakSpace 𝕜 F).symm (f φ))`. -/
noncomputable def clmWeakDualEquivSepBilin [SeparatingDual 𝕜 F] :
    (WeakDual 𝕜 E →L[𝕜] WeakSpace 𝕜 F) ≃ₗ[𝕜]
      SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  let evalF : WeakSpace 𝕜 F →ₗ[𝕜] WeakDual 𝕜 F →ₗ[𝕜] 𝕜 :=
    { toFun := fun y ↦
        { toFun := fun ψ ↦ ψ ((toWeakSpace 𝕜 F).symm y)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_add' := fun y₁ y₂ ↦ by ext ψ; exact map_add ψ _ _
      map_smul' := fun c y ↦ by ext ψ; exact map_smul ψ c _ }
  { toFun := fun f ↦
      { toBilin := evalF.comp f.toLinearMap
        continuous_right := fun φ ↦ WeakDual.eval_continuous ((toWeakSpace 𝕜 F).symm (f φ))
        continuous_left := fun ψ ↦
          (WeakBilin.eval_continuous (topDualPairing 𝕜 F).flip ψ.toStrongDual).comp f.continuous }
    invFun := fun B ↦
      { toLinearMap := (toWeakSpace 𝕜 F).toLinearMap.comp (sepBilinToLinearMap B)
        cont := WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 F).flip fun ψ ↦ by
          have hfun : (fun φ : WeakDual 𝕜 E ↦
              (topDualPairing 𝕜 F).flip (((toWeakSpace 𝕜 F).toLinearMap.comp
                (sepBilinToLinearMap B)) φ) ψ) =
              fun φ : WeakDual 𝕜 E ↦ B φ (StrongDual.toWeakDual ψ) := funext fun φ ↦
            dual_apply_sepBilinToLinearMap B φ (StrongDual.toWeakDual ψ)
          change Continuous (fun φ : WeakDual 𝕜 E ↦
            (topDualPairing 𝕜 F).flip (((toWeakSpace 𝕜 F).toLinearMap.comp
              (sepBilinToLinearMap B)) φ) ψ)
          rw [hfun]; exact B.continuous_left (StrongDual.toWeakDual ψ) }
    map_add' := fun f₁ f₂ ↦ SepContinuousBilinForm.ext fun φ ψ ↦ by
      change ψ ((toWeakSpace 𝕜 F).symm (f₁ φ) + (toWeakSpace 𝕜 F).symm (f₂ φ)) =
        ψ ((toWeakSpace 𝕜 F).symm (f₁ φ)) + ψ ((toWeakSpace 𝕜 F).symm (f₂ φ))
      exact map_add ψ _ _
    map_smul' := fun c f ↦ SepContinuousBilinForm.ext fun φ ψ ↦ by
      change ψ (c • (toWeakSpace 𝕜 F).symm (f φ)) = c * ψ ((toWeakSpace 𝕜 F).symm (f φ))
      exact (map_smul ψ c _).trans (smul_eq_mul c _)
    left_inv := fun f ↦ by
      ext φ
      refine (toWeakSpace 𝕜 F).symm.injective <|
        (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun ψ ↦ ?_
      change StrongDual.toWeakDual ψ (sepBilinToLinearMap _ φ) = _
      rw [dual_apply_sepBilinToLinearMap]; rfl
    right_inv := fun B ↦ SepContinuousBilinForm.ext fun φ ψ ↦ by
      change ψ (sepBilinToLinearMap B φ) = B φ ψ
      exact dual_apply_sepBilinToLinearMap B φ ψ }

@[simp] theorem clmWeakDualEquivSepBilin_apply [SeparatingDual 𝕜 F]
    (f : WeakDual 𝕜 E →L[𝕜] WeakSpace 𝕜 F) (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) :
    clmWeakDualEquivSepBilin 𝕜 E F f φ ψ = ψ ((toWeakSpace 𝕜 F).symm (f φ)) := rfl

@[simp] theorem dual_apply_clmWeakDualEquivSepBilin_symm [SeparatingDual 𝕜 F]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F))
    (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) :
    ψ ((toWeakSpace 𝕜 F).symm ((clmWeakDualEquivSepBilin 𝕜 E F).symm B φ)) = B φ ψ :=
  dual_apply_sepBilinToLinearMap B φ ψ
end WeakDualCLMIsomorphism

/-! ### Bi-equicontinuous convergence topology `B_ε(E'_σ, F'_σ)` -/

section DualEquicontinuous
variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A subset `A ⊆ WeakDual 𝕜 E` is **equicontinuous** if it is dominated by a single continuous
`𝕜`-seminorm `p` on `E`: `∀ φ ∈ A, ∀ x : E, ‖φ x‖ ≤ p x`. -/
def IsDualEquicontinuous (A : Set (WeakDual 𝕜 E)) : Prop :=
  ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ φ ∈ A, ∀ x : E, ‖φ x‖ ≤ p x

/-- Definitional unfolding of `LocallyConvex.IsDualEquicontinuous`. -/
theorem isDualEquicontinuous_def (A : Set (WeakDual 𝕜 E)) :
    IsDualEquicontinuous 𝕜 E A =
      (∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ φ ∈ A, ∀ x : E, ‖φ x‖ ≤ p x) := rfl

variable {𝕜 E}

@[simp] theorem isDualEquicontinuous_iff {A : Set (WeakDual 𝕜 E)} :
    IsDualEquicontinuous 𝕜 E A ↔
      ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ φ ∈ A, ∀ x : E, ‖φ x‖ ≤ p x := Iff.rfl

/-- The polar set `{φ : WeakDual 𝕜 E | ∀ x, ‖φ x‖ ≤ p x}` of a continuous seminorm `p` is
equicontinuous. -/
theorem isDualEquicontinuous_polar_seminorm {p : Seminorm 𝕜 E} (hp : Continuous p) :
    IsDualEquicontinuous 𝕜 E {φ : WeakDual 𝕜 E | ∀ x : E, ‖φ x‖ ≤ p x} :=
  ⟨p, hp, fun _ hφ x ↦ hφ x⟩

/-- Every singleton `{φ}` in `WeakDual 𝕜 E` is equicontinuous. -/
theorem isDualEquicontinuous_singleton (φ : WeakDual 𝕜 E) :
    IsDualEquicontinuous 𝕜 E ({φ} : Set (WeakDual 𝕜 E)) :=
  ⟨φ.toStrongDual.toLinearMap.toSeminorm, φ.toStrongDual.continuous.norm, by
    rintro _ rfl x; exact le_rfl⟩

/-- Every subset of an equicontinuous dual set is equicontinuous. -/
theorem IsDualEquicontinuous.subset {A B : Set (WeakDual 𝕜 E)}
    (hB : IsDualEquicontinuous 𝕜 E B) (hAB : A ⊆ B) : IsDualEquicontinuous 𝕜 E A :=
  let ⟨p, hp, hle⟩ := hB; ⟨p, hp, fun φ hφ x ↦ hle φ (hAB hφ) x⟩

/-- The union of two equicontinuous dual sets is equicontinuous. -/
theorem IsDualEquicontinuous.union {A B : Set (WeakDual 𝕜 E)}
    (hA : IsDualEquicontinuous 𝕜 E A) (hB : IsDualEquicontinuous 𝕜 E B) :
    IsDualEquicontinuous 𝕜 E (A ∪ B) := by
  obtain ⟨p, hp, hAp⟩ := hA; obtain ⟨q, hq, hBq⟩ := hB
  refine ⟨p ⊔ q, hp.max hq, fun φ hφ x ↦ hφ.elim
    (fun h ↦ (hAp φ h x).trans (le_max_left _ _))
    (fun h ↦ (hBq φ h x).trans (le_max_right _ _))⟩

/-- In a polynormable space over `[NontriviallyNormedField 𝕜]`, a set `A ⊆ WeakDual 𝕜 E` is
equicontinuous if and only if it is contained in `WeakDual.polar 𝕜 U` for some neighborhood
`U ∈ 𝓝 (0 : E)`. -/
theorem isDualEquicontinuous_iff_subset_polar [PolynormableSpace 𝕜 E]
    {A : Set (WeakDual 𝕜 E)} :
    IsDualEquicontinuous 𝕜 E A ↔ ∃ U ∈ 𝓝 (0 : E), A ⊆ WeakDual.polar 𝕜 U := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  constructor
  · rintro ⟨p, hp, hAp⟩
    refine ⟨p.closedBall 0 1,
      Filter.mem_of_superset (p.ball_mem_nhds hp zero_lt_one) (p.ball_subset_closedBall 0 1),
      fun φ hφ x hx ↦ (hAp φ hφ x).trans ((Seminorm.mem_closedBall_zero p).mp hx)⟩
  · rintro ⟨U, hU, hAU⟩
    obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    refine ⟨‖c‖₊ • p, hp.const_smul (‖c‖₊ : ℝ), fun φ hφ x ↦ ?_⟩
    change ‖φ x‖ ≤ ‖c‖ * p x
    by_cases hpx : p x = 0
    · have h0 : φ x = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 (‖φ x‖⁻¹)
        have hax : a • x ∈ U := hpU <| by
          rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hpx, mul_zero]; exact one_pos
        have hbd : ‖φ (a • x)‖ ≤ 1 := hAU hφ (a • x) hax
        rw [map_smul, smul_eq_mul, norm_mul] at hbd
        have hpos : 0 < ‖φ x‖ := norm_pos_iff.mpr hne
        have hlt : 1 < ‖a‖ * ‖φ x‖ :=
          (inv_mul_cancel₀ hpos.ne').symm.trans_lt (mul_lt_mul_of_pos_right ha hpos)
        linarith
      simp [h0, hpx]
    · obtain ⟨a, ha_ne, ha_lt, ha_le, _⟩ := p.rescale_to_shell hc one_pos hpx
      have hbd : ‖φ (a • x)‖ ≤ 1 := hAU hφ (a • x) (hpU ((Seminorm.mem_ball_zero p).mpr ha_lt))
      rw [map_smul, smul_eq_mul, norm_mul] at hbd
      have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      have hinv_le : ‖a‖⁻¹ ≤ ‖c‖ * p x := by
        have h1 : 1 ≤ ‖a‖ * p x * ‖c‖ := by
          have h := (div_le_iff₀ (zero_lt_one.trans hc)).mp ha_le; rwa [map_smul_eq_mul] at h
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith
      calc ‖φ x‖ = ‖a‖⁻¹ * (‖a‖ * ‖φ x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ ‖a‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)
        _ = ‖a‖⁻¹ := mul_one _
        _ ≤ ‖c‖ * p x := hinv_le

/-- Over `[RCLike 𝕜]`, the polar `{φ | ∀ x, ‖φ x‖ ≤ p x}` of a seminorm `p` coincides with
`WeakDual.polar 𝕜 (p.closedBall 0 1)`. -/
theorem polar_closedBall_eq_setOf_norm_le {𝕜' E' : Type*} [RCLike 𝕜'] [AddCommGroup E']
    [Module 𝕜' E'] [TopologicalSpace E'] (p : Seminorm 𝕜' E') :
    WeakDual.polar 𝕜' (p.closedBall 0 1) = {φ : WeakDual 𝕜' E' | ∀ x : E', ‖φ x‖ ≤ p x} := by
  ext φ; refine ⟨fun hφ x ↦ ?_, fun hφ x hx ↦ (hφ x).trans ((Seminorm.mem_closedBall_zero p).mp hx)⟩
  by_cases hpx : p x = 0
  · have h0 : φ x = 0 := by
      by_contra hne
      have hpos : 0 < ‖φ x‖ := norm_pos_iff.mpr hne
      have hbd : ‖φ (((‖φ x‖⁻¹ + 1 : ℝ) : 𝕜') • x)‖ ≤ 1 :=
        hφ (((‖φ x‖⁻¹ + 1 : ℝ) : 𝕜') • x) (by simp [map_smul_eq_mul, hpx])
      rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (by positivity : (0 : ℝ) < ‖φ x‖⁻¹ + 1), add_mul,
        inv_mul_cancel₀ hpos.ne', one_mul] at hbd
      linarith
    simp [h0, hpx]
  · have hpos : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hpx)
    have hbd : ‖φ ((((p x)⁻¹ : ℝ) : 𝕜') • x)‖ ≤ 1 := hφ ((((p x)⁻¹ : ℝ) : 𝕜') • x) (by
      rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
    rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hpos)] at hbd
    calc ‖φ x‖ = p x * ((p x)⁻¹ * ‖φ x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ p x * 1 := mul_le_mul_of_nonneg_left hbd hpos.le
      _ = p x := mul_one _
end DualEquicontinuous

section BiEquicontinuousSeminorms
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]

/-- Boundedness of a separately continuous bilinear form on `WeakDual 𝕜 E × WeakDual 𝕜 F` over any
pair of equicontinuous dual sets `A ⊆ WeakDual 𝕜 E` and `C ⊆ WeakDual 𝕜 F`. -/
theorem SepContinuousBilinForm.bddAbove_biEquicont [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F))
    {A : Set (WeakDual 𝕜 E)} {C : Set (WeakDual 𝕜 F)}
    (hA : IsDualEquicontinuous 𝕜 E A) (hC : IsDualEquicontinuous 𝕜 F C) :
    BddAbove ((fun p : WeakDual 𝕜 E × WeakDual 𝕜 F ↦ ‖B p.1 p.2‖) '' (A ×ˢ C)) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.continuousSMul 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have := PolynormableSpace.continuousSMul 𝕜 F
  obtain ⟨p, hp, hAp⟩ := hA; obtain ⟨q, hq, hCq⟩ := hC
  let f : DualMackey 𝕜 E →L[𝕜] F := (clmDualMackeyEquivSepBilin 𝕜 E F).symm B
  obtain ⟨s, M, -, hMf⟩ := Seminorm.bound_of_continuous
    (MackeySpace.withSeminorms (topDualPairing 𝕜 E))
    (q.comp f.toLinearMap) (hq.comp f.continuous)
  obtain ⟨K₀, hK₀, hsub⟩ := (topDualPairing 𝕜 E).exists_isMackeyDisk_superset_finset s
  obtain ⟨R, hR_pos, hR⟩ :=
    ((PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded.mp
      (IsMackeyDisk.isVonNBounded_of_polynormable hK₀)) ⟨p, hp⟩
  refine ⟨(M : ℝ) * R, ?_⟩
  rintro _ ⟨⟨φ, ψ⟩, ⟨hφA, hψC⟩, rfl⟩
  change ‖B φ ψ‖ ≤ (M : ℝ) * R
  have hB_eq : B φ ψ = ψ (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) :=
    (dual_apply_clmDualMackeyEquivSepBilin_symm B
      (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual) ψ).symm
  rw [hB_eq]
  have h1 : ‖ψ (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))‖ ≤
      q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) := hCq ψ hψC _
  have h2 : q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) ≤
      (M : ℝ) * (s.sup (MackeySpace.seminormFamily (topDualPairing 𝕜 E)))
        (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual) := hMf _
  have h3 : (s.sup (MackeySpace.seminormFamily (topDualPairing 𝕜 E)))
      (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual) ≤ R :=
    Seminorm.finset_sup_apply_le hR_pos.le fun J hJ ↦ by
      rw [MackeySpace.seminormFamily_apply, LinearMap.mackeySeminorm_le_iff]
      intro x hxJ; exact (hAp φ hφA x).trans (hR x (hsub J hJ hxJ)).le
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 M.coe_nonneg))

/-- The bi-equicontinuous convergence seminorm
`p_{A, C}(B) = sup {‖B φ ψ‖ | φ ∈ A, ψ ∈ C}` on
`SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)`. -/
noncomputable def biEquicontSeminorm [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    {A : Set (WeakDual 𝕜 E)} {C : Set (WeakDual 𝕜 F)}
    (hA : IsDualEquicontinuous 𝕜 E A) (hC : IsDualEquicontinuous 𝕜 F C) :
    Seminorm 𝕜 (SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) :=
  Seminorm.ofSMulLE
    (fun B ↦ sSup (insert (0 : ℝ)
      ((fun p : WeakDual 𝕜 E × WeakDual 𝕜 F ↦ ‖B p.1 p.2‖) '' (A ×ˢ C))))
    (by
      have hsub : insert (0 : ℝ)
          ((fun p : WeakDual 𝕜 E × WeakDual 𝕜 F ↦
            ‖(0 : SepContinuousBilinForm 𝕜 _ _) p.1 p.2‖) '' (A ×ˢ C)) = {0} := by
        ext r; simp only [mem_insert_iff, mem_image, mem_prod, Prod.exists,
          SepContinuousBilinForm.zero_apply, norm_zero, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim id fun ⟨_, _, _, hr⟩ ↦ hr.symm, Or.inl⟩
      rw [hsub, csSup_singleton])
    (fun B₁ B₂ ↦ by
      have hb₁ := (B₁.bddAbove_biEquicont hA hC).insert 0
      have hb₂ := (B₂.bddAbove_biEquicont hA hC).insert 0
      refine csSup_le ⟨0, mem_insert 0 _⟩ ?_
      rintro r (rfl | ⟨⟨φ, ψ⟩, hφψ, rfl⟩)
      · exact add_nonneg (le_csSup hb₁ (mem_insert 0 _)) (le_csSup hb₂ (mem_insert 0 _))
      · change ‖(B₁ + B₂) φ ψ‖ ≤ _
        exact (norm_add_le (B₁ φ ψ) (B₂ φ ψ)).trans
          (add_le_add (le_csSup hb₁ (mem_insert_of_mem 0 ⟨(φ, ψ), hφψ, rfl⟩))
            (le_csSup hb₂ (mem_insert_of_mem 0 ⟨(φ, ψ), hφψ, rfl⟩))))
    (fun c B ↦ by
      have hb := (B.bddAbove_biEquicont hA hC).insert 0
      refine csSup_le ⟨0, mem_insert 0 _⟩ ?_
      rintro r (rfl | ⟨⟨φ, ψ⟩, hφψ, rfl⟩)
      · exact mul_nonneg (norm_nonneg c) (le_csSup hb (mem_insert 0 _))
      · change ‖(c • B) φ ψ‖ ≤ _; rw [SepContinuousBilinForm.smul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup hb (mem_insert_of_mem 0 ⟨(φ, ψ), hφψ, rfl⟩)) (norm_nonneg c))

/-- Pointwise evaluation bound for `biEquicontSeminorm`. -/
theorem norm_apply_le_biEquicontSeminorm [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    {A : Set (WeakDual 𝕜 E)} {C : Set (WeakDual 𝕜 F)}
    (hA : IsDualEquicontinuous 𝕜 E A) (hC : IsDualEquicontinuous 𝕜 F C)
    (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F))
    {φ : WeakDual 𝕜 E} {ψ : WeakDual 𝕜 F} (hφ : φ ∈ A) (hψ : ψ ∈ C) :
    ‖B φ ψ‖ ≤ biEquicontSeminorm hA hC B :=
  le_csSup ((B.bddAbove_biEquicont hA hC).insert 0) (mem_insert_of_mem 0 ⟨(φ, ψ), ⟨hφ, hψ⟩, rfl⟩)

/-- Upper-bound characterization of `biEquicontSeminorm`. -/
theorem biEquicontSeminorm_le_iff [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    {A : Set (WeakDual 𝕜 E)} {C : Set (WeakDual 𝕜 F)}
    (hA : IsDualEquicontinuous 𝕜 E A) (hC : IsDualEquicontinuous 𝕜 F C)
    {B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)}
    {M : ℝ} (hM : 0 ≤ M) :
    biEquicontSeminorm hA hC B ≤ M ↔ ∀ φ ∈ A, ∀ ψ ∈ C, ‖B φ ψ‖ ≤ M :=
  ⟨fun h _ hφ _ hψ ↦ (norm_apply_le_biEquicontSeminorm hA hC B hφ hψ).trans h, fun h ↦
    csSup_le ⟨0, mem_insert 0 _⟩ fun _ hr ↦
      hr.elim (fun h0 ↦ h0 ▸ hM) (fun ⟨⟨φ, ψ⟩, ⟨hφ, hψ⟩, heq⟩ ↦ heq ▸ h φ hφ ψ hψ)⟩

/-- Monotonicity of `biEquicontSeminorm` in the equicontinuous dual sets `A` and `C`. -/
theorem biEquicontSeminorm_mono [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    {A₁ A₂ : Set (WeakDual 𝕜 E)} {C₁ C₂ : Set (WeakDual 𝕜 F)}
    (hA₁ : IsDualEquicontinuous 𝕜 E A₁) (hC₁ : IsDualEquicontinuous 𝕜 F C₁)
    (hA₂ : IsDualEquicontinuous 𝕜 E A₂) (hC₂ : IsDualEquicontinuous 𝕜 F C₂)
    (hA : A₁ ⊆ A₂) (hC : C₁ ⊆ C₂) :
    biEquicontSeminorm hA₁ hC₁ ≤ biEquicontSeminorm hA₂ hC₂ := fun B ↦
  (biEquicontSeminorm_le_iff hA₁ hC₁ (apply_nonneg _ B)).mpr fun _ hφ _ hψ ↦
    norm_apply_le_biEquicontSeminorm hA₂ hC₂ B (hA hφ) (hC hψ)

/-- The polar bi-equicontinuous seminorm associated to continuous seminorms `p` on `E` and `q` on
`F`, taking the supremum over `{φ | ∀ x, ‖φ x‖ ≤ p x} × {ψ | ∀ y, ‖ψ y‖ ≤ q y}`. -/
noncomputable def biEquicontPolarSeminorm [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q) :
    Seminorm 𝕜 (SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) :=
  biEquicontSeminorm (isDualEquicontinuous_polar_seminorm hp)
    (isDualEquicontinuous_polar_seminorm hq)

/-- Upper-bound characterization of `biEquicontPolarSeminorm`. -/
theorem biEquicontPolarSeminorm_le_iff [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F]
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q)
    {B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)}
    {M : ℝ} (hM : 0 ≤ M) :
    biEquicontPolarSeminorm hp hq B ≤ M ↔
      ∀ (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F),
        (∀ x, ‖φ x‖ ≤ p x) → (∀ y, ‖ψ y‖ ≤ q y) → ‖B φ ψ‖ ≤ M := by
  rw [biEquicontPolarSeminorm, biEquicontSeminorm_le_iff _ _ hM]
  exact ⟨fun h φ ψ hφ hψ ↦ h φ hφ ψ hψ, fun h φ hφ ψ hψ ↦ h φ ψ hφ hψ⟩

/-- **Bridge to `Seminorm.injectiveTensor`**: for continuous seminorms `p` on `E` and `q` on `F`
and every algebraic tensor `z : E ⊗[𝕜] F`, the polar bi-equicontinuous seminorm of
`tensorToWeakDualBilin 𝕜 E F z` equals the injective cross-seminorm `(p.injectiveTensor q) z`. -/
theorem biEquicontPolarSeminorm_tensorToWeakDualBilin_eq_injectiveTensor
    [PolynormableSpace 𝕜 E] [T2Space E] [PolynormableSpace 𝕜 F] [T2Space F]
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q)
    (z : E ⊗[𝕜] F) :
    biEquicontPolarSeminorm hp hq (tensorToWeakDualBilin 𝕜 E F z).toSepContinuous =
      (p.injectiveTensor q) z := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  let toPreE : E →L[𝕜] p.Pre := ⟨p.toPre.toLinearMap, p.continuous_toPre hp⟩
  let toPreF : F →L[𝕜] q.Pre := ⟨q.toPre.toLinearMap, q.continuous_toPre hq⟩
  have heval : ∀ (z' : E ⊗[𝕜] F) (f : StrongDual 𝕜 p.Pre) (g : StrongDual 𝕜 q.Pre),
      g (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
          (TensorProduct.congr p.toPre q.toPre z') f) =
        (tensorToWeakDualBilin 𝕜 E F z')
          (StrongDual.toWeakDual (f.comp toPreE))
          (StrongDual.toWeakDual (g.comp toPreF)) := by
    intro z' f g
    induction z' with
    | tmul x y =>
      rw [TensorProduct.congr_tmul, TensorProduct.contractStrongDual_tmul, map_smul, smul_eq_mul,
        tensorToWeakDualBilin_tmul]; rfl
    | add u v hu hv =>
      rw [map_add, map_add, add_apply, map_add, hu, hv, map_add, ContinuousBilinForm.add_apply]
  let zPre : p.Pre ⊗[𝕜] q.Pre := TensorProduct.congr p.toPre q.toPre z
  refine le_antisymm ?_ ?_
  · rw [biEquicontPolarSeminorm_le_iff hp hq (apply_nonneg (p.injectiveTensor q) z)]
    intro φ ψ hφ hψ
    let f : StrongDual 𝕜 p.Pre :=
      (φ.toStrongDual.toLinearMap.comp p.ofPre.toLinearMap).mkContinuous 1 fun u ↦ by
        simpa [Seminorm.Pre.norm_def] using hφ u.toCarrier
    let g : StrongDual 𝕜 q.Pre :=
      (ψ.toStrongDual.toLinearMap.comp q.ofPre.toLinearMap).mkContinuous 1 fun v ↦ by
        simpa [Seminorm.Pre.norm_def] using hψ v.toCarrier
    have hf_eq : StrongDual.toWeakDual (f.comp toPreE) = φ := DFunLike.ext _ _ fun _ ↦ rfl
    have hg_eq : StrongDual.toWeakDual (g.comp toPreF) = ψ := DFunLike.ext _ _ fun _ ↦ rfl
    have hval := heval z f g; rw [hf_eq, hg_eq] at hval
    change ‖(tensorToWeakDualBilin 𝕜 E F z) φ ψ‖ ≤ _
    rw [← hval, Seminorm.injectiveTensor_def]
    exact (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one
      (apply_nonneg _ zPre)).mp le_rfl f g
      (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  · rw [Seminorm.injectiveTensor_def,
      TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one
        (apply_nonneg (biEquicontPolarSeminorm hp hq) _)]
    intro f g hf hg
    let φ : WeakDual 𝕜 E := StrongDual.toWeakDual (f.comp toPreE)
    let ψ : WeakDual 𝕜 F := StrongDual.toWeakDual (g.comp toPreF)
    have hφ : ∀ x : E, ‖φ x‖ ≤ p x := fun x ↦ by
      calc ‖φ x‖ = ‖f (p.toPre x)‖ := rfl
        _ ≤ ‖f‖ * ‖p.toPre x‖ := f.le_opNorm _
        _ ≤ 1 * p x := by
          rw [Seminorm.norm_toPre]; exact mul_le_mul_of_nonneg_right hf (apply_nonneg p x)
        _ = p x := one_mul _
    have hψ : ∀ y : F, ‖ψ y‖ ≤ q y := fun y ↦ by
      calc ‖ψ y‖ = ‖g (q.toPre y)‖ := rfl
        _ ≤ ‖g‖ * ‖q.toPre y‖ := g.le_opNorm _
        _ ≤ 1 * q y := by
          rw [Seminorm.norm_toPre]; exact mul_le_mul_of_nonneg_right hg (apply_nonneg q y)
        _ = q y := one_mul _
    rw [heval z f g]
    exact norm_apply_le_biEquicontSeminorm (isDualEquicontinuous_polar_seminorm hp)
      (isDualEquicontinuous_polar_seminorm hq)
      (tensorToWeakDualBilin 𝕜 E F z).toSepContinuous hφ hψ
end BiEquicontinuousSeminorms

section BiEquicontBilinAlgebra
variable (𝕜 E F : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Type synonym for `SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)` equipped with the
bi-equicontinuous convergence topology `B_ε(E'_σ, F'_σ)`. -/
structure BiEquicontBilin where
  /-- The underlying separately continuous bilinear form on `WeakDual 𝕜 E × WeakDual 𝕜 F`. -/
  toSepBilin : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)

namespace BiEquicontBilin

/-- Forget the bi-equicontinuous topology wrapper. -/
def toEquiv : BiEquicontBilin 𝕜 E F ≃ SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  ⟨toSepBilin, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Additive commutative group structure on `BiEquicontBilin 𝕜 E F`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BiEquicontBilin 𝕜 E F) :=
  (toEquiv 𝕜 E F).addCommGroup
/-- Additive equivalence forgetting the bi-equicontinuous topology wrapper. -/
noncomputable def toAddEquiv :
    BiEquicontBilin 𝕜 E F ≃+ SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }
/-- `𝕜`-module structure on `BiEquicontBilin 𝕜 E F`. -/
noncomputable instance instModule : Module 𝕜 (BiEquicontBilin 𝕜 E F) :=
  (toAddEquiv 𝕜 E F).module 𝕜
/-- Linear equivalence forgetting the bi-equicontinuous topology on `BiEquicontBilin 𝕜 E F`. -/
noncomputable def equiv :
    BiEquicontBilin 𝕜 E F ≃ₗ[𝕜] SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F) :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }
/-- `ℝ`-module structure on `BiEquicontBilin 𝕜 E F`. -/
noncomputable instance instModuleReal : Module ℝ (BiEquicontBilin 𝕜 E F) :=
  Module.compHom (BiEquicontBilin 𝕜 E F) (algebraMap ℝ 𝕜)
/-- Scalar tower `ℝ → 𝕜 → BiEquicontBilin 𝕜 E F`. -/
noncomputable instance instIsScalarTowerReal : IsScalarTower ℝ 𝕜 (BiEquicontBilin 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `BiEquicontBilin 𝕜 E F` are equal iff their underlying bilinear forms agree. -/
@[ext] theorem ext {B₁ B₂ : BiEquicontBilin 𝕜 E F} (h : B₁.toSepBilin = B₂.toSepBilin) :
    B₁ = B₂ := (toEquiv 𝕜 E F).injective h
@[simp] theorem equiv_apply (B : BiEquicontBilin 𝕜 E F) : equiv 𝕜 E F B = B.toSepBilin := rfl
@[simp] theorem equiv_symm_apply (B : SepContinuousBilinForm 𝕜 (WeakDual 𝕜 E) (WeakDual 𝕜 F)) :
    (equiv 𝕜 E F).symm B = ⟨B⟩ := rfl
@[simp] theorem toSepBilin_zero : (0 : BiEquicontBilin 𝕜 E F).toSepBilin = 0 := rfl
@[simp] theorem toSepBilin_add (B₁ B₂ : BiEquicontBilin 𝕜 E F) :
    (B₁ + B₂).toSepBilin = B₁.toSepBilin + B₂.toSepBilin := rfl
@[simp] theorem toSepBilin_neg (B : BiEquicontBilin 𝕜 E F) :
    (-B).toSepBilin = -B.toSepBilin := rfl
@[simp] theorem toSepBilin_sub (B₁ B₂ : BiEquicontBilin 𝕜 E F) :
    (B₁ - B₂).toSepBilin = B₁.toSepBilin - B₂.toSepBilin := rfl
@[simp] theorem toSepBilin_smul (c : 𝕜) (B : BiEquicontBilin 𝕜 E F) :
    (c • B).toSepBilin = c • B.toSepBilin := rfl
end BiEquicontBilin
end BiEquicontBilinAlgebra

section BiEquicontBilinTopology
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
  [PolynormableSpace 𝕜 F] [T2Space F]

namespace BiEquicontBilin

variable (𝕜 E F) in
/-- Full family of bi-equicontinuous convergence seminorms indexed by pairs of equicontinuous dual
sets `(A, C)`. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (BiEquicontBilin 𝕜 E F)
      ({A : Set (WeakDual 𝕜 E) // IsDualEquicontinuous 𝕜 E A} ×
        {C : Set (WeakDual 𝕜 F) // IsDualEquicontinuous 𝕜 F C}) :=
  fun AC ↦ (biEquicontSeminorm AC.1.2 AC.2.2).comp (equiv 𝕜 E F).toLinearMap

@[simp] theorem seminormFamily_apply
    (AC : {A : Set (WeakDual 𝕜 E) // IsDualEquicontinuous 𝕜 E A} ×
      {C : Set (WeakDual 𝕜 F) // IsDualEquicontinuous 𝕜 F C}) (B : BiEquicontBilin 𝕜 E F) :
    seminormFamily 𝕜 E F AC B = biEquicontSeminorm AC.1.2 AC.2.2 B.toSepBilin := rfl

variable (𝕜 E F) in
/-- Polar family of bi-equicontinuous convergence seminorms indexed by pairs of continuous
seminorms `(p, q)` on `E` and `F`. -/
noncomputable def polarSeminormFamily :
    SeminormFamily 𝕜 (BiEquicontBilin 𝕜 E F)
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun pq ↦ (biEquicontPolarSeminorm pq.1.2 pq.2.2).comp (equiv 𝕜 E F).toLinearMap

@[simp] theorem polarSeminormFamily_apply
    (pq : {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q})
    (B : BiEquicontBilin 𝕜 E F) :
    polarSeminormFamily 𝕜 E F pq B = biEquicontPolarSeminorm pq.1.2 pq.2.2 B.toSepBilin := rfl

/-- The bi-equicontinuous convergence topology on `BiEquicontBilin 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (BiEquicontBilin 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology
/-- `BiEquicontBilin 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩
/-- `BiEquicontBilin 𝕜 E F` also carries the `WithSeminorms` topology of
`polarSeminormFamily 𝕜 E F`. -/
theorem withSeminorms_polar : WithSeminorms (polarSeminormFamily 𝕜 E F) := by
  refine (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).congr ?_ ?_
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    exact ⟨{(⟨_, isDualEquicontinuous_polar_seminorm hp⟩,
      ⟨_, isDualEquicontinuous_polar_seminorm hq⟩)}, 1, fun _ ↦ by
      rw [Finset.sup_singleton, one_smul]; exact le_rfl⟩
  · rintro ⟨⟨A, ⟨p, hp, hAp⟩⟩, ⟨C, ⟨q, hq, hCq⟩⟩⟩
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun B ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact biEquicontSeminorm_mono ⟨p, hp, hAp⟩ ⟨q, hq, hCq⟩
      (isDualEquicontinuous_polar_seminorm hp) (isDualEquicontinuous_polar_seminorm hq)
      hAp hCq B.toSepBilin
/-- `BiEquicontBilin 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (BiEquicontBilin 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup
/-- Scalar multiplication by `𝕜` is continuous on `BiEquicontBilin 𝕜 E F`. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (BiEquicontBilin 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul
/-- `BiEquicontBilin 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (BiEquicontBilin 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace
/-- `BiEquicontBilin 𝕜 E F` is locally convex over `ℝ`. -/
noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ (BiEquicontBilin 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace
/-- `BiEquicontBilin 𝕜 E F` is Hausdorff (`T2Space`). -/
noncomputable instance instT2Space : T2Space (BiEquicontBilin 𝕜 E F) := by
  have _ : T1Space (BiEquicontBilin 𝕜 E F) :=
    (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).T1_of_separating fun B hB ↦ by
      have hex : ∃ φ ψ, B.toSepBilin φ ψ ≠ 0 := by
        by_contra h; push Not at h; exact hB (ext (SepContinuousBilinForm.ext h))
      obtain ⟨φ, ψ, hφψ⟩ := hex
      refine ⟨(⟨{φ}, isDualEquicontinuous_singleton φ⟩,
        ⟨{ψ}, isDualEquicontinuous_singleton ψ⟩), ?_⟩
      exact ((norm_pos_iff.mpr hφψ).trans_le (norm_apply_le_biEquicontSeminorm
        (isDualEquicontinuous_singleton φ) (isDualEquicontinuous_singleton ψ)
        B.toSepBilin (mem_singleton φ) (mem_singleton ψ))).ne'
  infer_instance
end BiEquicontBilin
end BiEquicontBilinTopology
end LocallyConvex
