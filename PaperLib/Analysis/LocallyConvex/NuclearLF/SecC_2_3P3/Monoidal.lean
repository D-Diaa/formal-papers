/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.InductiveTensor

/-!
# Quotient Permanence and Monoidal Structure of Inductive Tensor Products

This module establishes two-sided quotient map permanence and symmetric monoidal isomorphisms
(associativity and left/right unitors) for `LocallyConvex.InductiveTensorProduct` and its completion
`LocallyConvex.CompletedInductiveTensorProduct`.

## Main declarations

- `LocallyConvex.InductiveTensorProduct.isQuotientMap_map_id_left`,
  `LocallyConvex.InductiveTensorProduct.isQuotientMap_map`
- `LocallyConvex.InductiveTensorProduct.assocCLE`,
  `LocallyConvex.InductiveTensorProduct.lidCLE`, `LocallyConvex.InductiveTensorProduct.ridCLE`
- `LocallyConvex.CompletedInductiveTensorProduct.lidCLE`,
  `LocallyConvex.CompletedInductiveTensorProduct.ridCLE`

## Source correspondence

- Coordinated GRH prerequisite Section C.2.3 (part 3/3, Subsection C.2.3.4):
  - Quotient map permanence and monoidal structure for inductive tensor products.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

namespace LocallyConvex

section QuotientPermanenceTwoSided

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [IsTopologicalAddGroup F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂]

/-- Left-factor quotient map permanence: if `q : F₁ →L[𝕜] F₂` is a topological quotient map, then
`InductiveTensorProduct.map (id 𝕜 E₁) q` is an open surjective quotient map. -/
theorem InductiveTensorProduct.isQuotientMap_map_id_left {q : F₁ →L[𝕜] F₂}
    (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (InductiveTensorProduct.map (ContinuousLinearMap.id 𝕜 E₁) q) ∧
      IsOpenMap (InductiveTensorProduct.map (ContinuousLinearMap.id 𝕜 E₁) q) := by
  have hright :=
    InductiveTensorProduct.isQuotientMap_map_id_right (E₁ := F₁) (E₂ := F₂) (F := E₁) hq
  have hfac : (InductiveTensorProduct.map (ContinuousLinearMap.id 𝕜 E₁) q :
        InductiveTensorProduct 𝕜 E₁ F₁ → InductiveTensorProduct 𝕜 E₁ F₂) =
      (InductiveTensorProduct.commCLE 𝕜 F₂ E₁) ∘
        (InductiveTensorProduct.map q (ContinuousLinearMap.id 𝕜 E₁)) ∘
        (InductiveTensorProduct.commCLE 𝕜 E₁ F₁) := by
    funext u
    have h := DFunLike.congr_fun
      (InductiveTensorProduct.commCLE_comp_map (ContinuousLinearMap.id 𝕜 E₁) q) u
    have h2 := congr_arg (InductiveTensorProduct.commCLE 𝕜 F₂ E₁) h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h2
    have hinv : InductiveTensorProduct.commCLE 𝕜 F₂ E₁ (InductiveTensorProduct.commCLE 𝕜 E₁ F₂
        (InductiveTensorProduct.map (ContinuousLinearMap.id 𝕜 E₁) q u)) =
        InductiveTensorProduct.map (ContinuousLinearMap.id 𝕜 E₁) q u := by
      rw [← InductiveTensorProduct.commCLE_symm_eq]
      exact (InductiveTensorProduct.commCLE 𝕜 E₁ F₂).symm_apply_apply _
    rw [hinv] at h2; exact h2
  rw [hfac]
  exact ⟨(InductiveTensorProduct.commCLE 𝕜 F₂ E₁).toHomeomorph.isQuotientMap.comp
      (hright.1.comp (InductiveTensorProduct.commCLE 𝕜 E₁ F₁).toHomeomorph.isQuotientMap),
    (InductiveTensorProduct.commCLE 𝕜 F₂ E₁).toHomeomorph.isOpenMap.comp
      (hright.2.comp (InductiveTensorProduct.commCLE 𝕜 E₁ F₁).toHomeomorph.isOpenMap)⟩

/-- Two-sided quotient map permanence: if `p : E₁ →L[𝕜] E₂` and `q : F₁ →L[𝕜] F₂` are topological
quotient maps, then `InductiveTensorProduct.map p q` is an open surjective quotient map. -/
theorem InductiveTensorProduct.isQuotientMap_map {p : E₁ →L[𝕜] E₂} {q : F₁ →L[𝕜] F₂}
    (hp : Topology.IsQuotientMap p) (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (InductiveTensorProduct.map p q) ∧
      IsOpenMap (InductiveTensorProduct.map p q) := by
  have h1 := InductiveTensorProduct.isQuotientMap_map_id_right (F := F₁) hp
  have h2 := InductiveTensorProduct.isQuotientMap_map_id_left (E₁ := E₂) hq
  have hcomp : InductiveTensorProduct.map p q =
      (InductiveTensorProduct.map (ContinuousLinearMap.id 𝕜 E₂) q).comp
        (InductiveTensorProduct.map p (ContinuousLinearMap.id 𝕜 F₁)) := by
    rw [← InductiveTensorProduct.map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [hcomp]; exact ⟨h2.1.comp h1.1, h2.2.comp h1.2⟩

end QuotientPermanenceTwoSided

section MonoidalIsomorphisms

section Associativity

variable (𝕜 E F G : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- Associativity continuous linear isomorphism
`InductiveTensorProduct 𝕜 (InductiveTensorProduct 𝕜 E F) G ≃L[𝕜]`
`InductiveTensorProduct 𝕜 E (InductiveTensorProduct 𝕜 F G)`. -/
noncomputable def InductiveTensorProduct.assocCLE :
    InductiveTensorProduct 𝕜 (InductiveTensorProduct 𝕜 E F) G ≃L[𝕜]
      InductiveTensorProduct 𝕜 E (InductiveTensorProduct 𝕜 F G) :=
  let e : InductiveTensorProduct 𝕜 (InductiveTensorProduct 𝕜 E F) G ≃ₗ[𝕜]
      InductiveTensorProduct 𝕜 E (InductiveTensorProduct 𝕜 F G) :=
    (InductiveTensorProduct.equiv 𝕜 (InductiveTensorProduct 𝕜 E F) G).trans <|
      (TensorProduct.congr (InductiveTensorProduct.equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G)).trans <|
        (TensorProduct.assoc 𝕜 E F G).trans <|
          (TensorProduct.congr (LinearEquiv.refl 𝕜 E)
              (InductiveTensorProduct.equiv 𝕜 F G).symm).trans
            (InductiveTensorProduct.equiv 𝕜 E (InductiveTensorProduct 𝕜 F G)).symm
  { e with
    continuous_toFun := by
      change Continuous e.toLinearMap
      rw [InductiveTensorProduct.continuous_iff_separatelyContinuous]
      refine ⟨fun z ↦ ?_, fun uv ↦ ?_⟩
      · let fz : InductiveTensorProduct 𝕜 E F →ₗ[𝕜]
            InductiveTensorProduct 𝕜 E (InductiveTensorProduct 𝕜 F G) :=
          e.toLinearMap.comp
            ((InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G).flip z)
        change Continuous fz
        rw [InductiveTensorProduct.continuous_iff_separatelyContinuous fz]
        exact ⟨fun y ↦ InductiveTensorProduct.continuous_tmul_left
            (InductiveTensorProduct.tmul 𝕜 F G y z),
          fun x ↦ (InductiveTensorProduct.continuous_tmul_right x).comp
            (InductiveTensorProduct.continuous_tmul_left z)⟩
      · rcases uv with ⟨w⟩
        induction w with
        | tmul x y =>
          exact (InductiveTensorProduct.continuous_tmul_right x).comp
            (InductiveTensorProduct.continuous_tmul_right y)
        | add w₁ w₂ hw₁ hw₂ =>
          have heq : (fun z : G ↦ e (InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G
                (InductiveTensorProduct.mk w₁ + InductiveTensorProduct.mk w₂) z)) =
              fun z ↦ e (InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G
                  (InductiveTensorProduct.mk w₁) z) +
                e (InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G
                  (InductiveTensorProduct.mk w₂) z) :=
            funext fun z ↦ by rw [← LinearMap.flip_apply, map_add, map_add]; rfl
          change Continuous (fun z : G ↦
            e (InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G
              (InductiveTensorProduct.mk w₁ + InductiveTensorProduct.mk w₂) z))
          rw [heq]; exact hw₁.add hw₂
    continuous_invFun := by
      change Continuous e.symm.toLinearMap
      rw [InductiveTensorProduct.continuous_iff_separatelyContinuous]
      refine ⟨fun yz ↦ ?_, fun x ↦ ?_⟩
      · rcases yz with ⟨w⟩
        induction w with
        | tmul y z =>
          exact (InductiveTensorProduct.continuous_tmul_left z).comp
            (InductiveTensorProduct.continuous_tmul_left y)
        | add w₁ w₂ hw₁ hw₂ =>
          have heq : (fun x : E ↦
                e.symm (InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x
                  (InductiveTensorProduct.mk w₁ + InductiveTensorProduct.mk w₂))) =
              fun x ↦ e.symm (InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x
                  (InductiveTensorProduct.mk w₁)) +
                e.symm (InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x
                  (InductiveTensorProduct.mk w₂)) :=
            funext fun x ↦ by rw [map_add, map_add]
          change Continuous (fun x : E ↦
            e.symm (InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x
              (InductiveTensorProduct.mk w₁ + InductiveTensorProduct.mk w₂)))
          rw [heq]; exact hw₁.add hw₂
      · let fx : InductiveTensorProduct 𝕜 F G →ₗ[𝕜]
            InductiveTensorProduct 𝕜 (InductiveTensorProduct 𝕜 E F) G :=
          e.symm.toLinearMap.comp (InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x)
        change Continuous fx
        rw [InductiveTensorProduct.continuous_iff_separatelyContinuous fx]
        exact ⟨fun z ↦ (InductiveTensorProduct.continuous_tmul_left z).comp
            (InductiveTensorProduct.continuous_tmul_right x),
          fun y ↦ InductiveTensorProduct.continuous_tmul_right
            (InductiveTensorProduct.tmul 𝕜 E F x y)⟩ }

@[grind =]
theorem InductiveTensorProduct.assocCLE_tmul (x : E) (y : F) (z : G) :
    InductiveTensorProduct.assocCLE 𝕜 E F G
        (InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G
          (InductiveTensorProduct.tmul 𝕜 E F x y) z) =
      InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x
        (InductiveTensorProduct.tmul 𝕜 F G y z) := rfl

@[grind =]
theorem InductiveTensorProduct.assocCLE_symm_tmul (x : E) (y : F) (z : G) :
    (InductiveTensorProduct.assocCLE 𝕜 E F G).symm
        (InductiveTensorProduct.tmul 𝕜 E (InductiveTensorProduct 𝕜 F G) x
          (InductiveTensorProduct.tmul 𝕜 F G y z)) =
      InductiveTensorProduct.tmul 𝕜 (InductiveTensorProduct 𝕜 E F) G
        (InductiveTensorProduct.tmul 𝕜 E F x y) z := rfl

end Associativity

section Unitors

variable (𝕜 E : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]

/-- Left unitor `InductiveTensorProduct 𝕜 𝕜 E ≃L[𝕜] E` for any polynormable space `E`. -/
noncomputable def InductiveTensorProduct.lidCLE : InductiveTensorProduct 𝕜 𝕜 E ≃L[𝕜] E :=
  have _ : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have _ : ContinuousSMul 𝕜 E := PolynormableSpace.continuousSMul 𝕜 E
  let fwd : InductiveTensorProduct 𝕜 𝕜 E →L[𝕜] E :=
    InductiveTensorProduct.lift (LinearMap.lsmul 𝕜 E)
      (fun _ ↦ continuous_id.smul continuous_const) (fun c ↦ continuous_const_smul c)
  let bwd : E →L[𝕜] InductiveTensorProduct 𝕜 𝕜 E :=
    ⟨InductiveTensorProduct.tmul 𝕜 𝕜 E (1 : 𝕜),
      InductiveTensorProduct.continuous_tmul_right (1 : 𝕜)⟩
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (InductiveTensorProduct.continuousLinearMap_ext (f := bwd.comp fwd)
        (g := ContinuousLinearMap.id 𝕜 _) fun c x ↦ by
          change InductiveTensorProduct.tmul 𝕜 𝕜 E 1 (c • x) = InductiveTensorProduct.tmul 𝕜 𝕜 E c x
          exact InductiveTensorProduct.ext (by simp [TensorProduct.smul_tmul'])) u
    right_inv := fun x ↦ one_smul 𝕜 x
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[grind =]
theorem InductiveTensorProduct.lidCLE_tmul (c : 𝕜) (x : E) :
    InductiveTensorProduct.lidCLE 𝕜 E (InductiveTensorProduct.tmul 𝕜 𝕜 E c x) = c • x := rfl

@[simp]
theorem InductiveTensorProduct.lidCLE_symm_apply (x : E) :
    (InductiveTensorProduct.lidCLE 𝕜 E).symm x = InductiveTensorProduct.tmul 𝕜 𝕜 E 1 x := rfl

/-- Right unitor `InductiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E` for any polynormable space `E`. -/
noncomputable def InductiveTensorProduct.ridCLE : InductiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E :=
  have _ : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  (InductiveTensorProduct.commCLE 𝕜 E 𝕜).trans (InductiveTensorProduct.lidCLE 𝕜 E)

@[grind =]
theorem InductiveTensorProduct.ridCLE_tmul (x : E) (c : 𝕜) :
    InductiveTensorProduct.ridCLE 𝕜 E (InductiveTensorProduct.tmul 𝕜 E 𝕜 x c) = c • x := rfl

@[simp]
theorem InductiveTensorProduct.ridCLE_symm_apply (x : E) :
    (InductiveTensorProduct.ridCLE 𝕜 E).symm x = InductiveTensorProduct.tmul 𝕜 E 𝕜 x 1 := rfl

end Unitors

section CompletedUnitors

variable (𝕜 E : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace 𝕜 E] [CompleteSpace E] [T2Space E]

/-- Left unitor `CompletedInductiveTensorProduct 𝕜 𝕜 E ≃L[𝕜] E` for any complete Hausdorff
polynormable space `E`. -/
noncomputable def CompletedInductiveTensorProduct.lidCLE :
    CompletedInductiveTensorProduct 𝕜 𝕜 E ≃L[𝕜] E :=
  have _ : ContinuousSMul 𝕜 E := PolynormableSpace.continuousSMul 𝕜 E
  have _ : UniformContinuousConstSMul 𝕜 E := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  let fwd : CompletedInductiveTensorProduct 𝕜 𝕜 E →L[𝕜] E :=
    (InductiveTensorProduct.lidCLE 𝕜 E : InductiveTensorProduct 𝕜 𝕜 E →L[𝕜] E).fromCompletion
  let bwd : E →L[𝕜] CompletedInductiveTensorProduct 𝕜 𝕜 E :=
    (UniformSpace.Completion.toComplL (S := 𝕜)).comp
      ((InductiveTensorProduct.lidCLE 𝕜 E).symm : E →L[𝕜] InductiveTensorProduct 𝕜 𝕜 E)
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (CompletedInductiveTensorProduct.continuousLinearMap_ext (f := bwd.comp fwd)
        (g := ContinuousLinearMap.id 𝕜 _) fun c x ↦ by
          change bwd
              ((InductiveTensorProduct.lidCLE 𝕜 E :
                  InductiveTensorProduct 𝕜 𝕜 E →L[𝕜] E).fromCompletion
                (InductiveTensorProduct.tmul 𝕜 𝕜 E c x : CompletedInductiveTensorProduct 𝕜 𝕜 E)) =
            CompletedInductiveTensorProduct.tmul 𝕜 𝕜 E c x
          rw [ContinuousLinearMap.fromCompletion_apply_coe]
          change (((InductiveTensorProduct.lidCLE 𝕜 E).symm
              (InductiveTensorProduct.lidCLE 𝕜 E (InductiveTensorProduct.tmul 𝕜 𝕜 E c x)) :
            InductiveTensorProduct 𝕜 𝕜 E) : CompletedInductiveTensorProduct 𝕜 𝕜 E) = _
          rw [(InductiveTensorProduct.lidCLE 𝕜 E).symm_apply_apply]; rfl) u
    right_inv := fun x ↦ by
      change (InductiveTensorProduct.lidCLE 𝕜 E :
          InductiveTensorProduct 𝕜 𝕜 E →L[𝕜] E).fromCompletion
          (((InductiveTensorProduct.lidCLE 𝕜 E).symm x : InductiveTensorProduct 𝕜 𝕜 E) :
            CompletedInductiveTensorProduct 𝕜 𝕜 E) = x
      rw [ContinuousLinearMap.fromCompletion_apply_coe]
      exact (InductiveTensorProduct.lidCLE 𝕜 E).apply_symm_apply x
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[grind =]
theorem CompletedInductiveTensorProduct.lidCLE_tmul (c : 𝕜) (x : E) :
    CompletedInductiveTensorProduct.lidCLE 𝕜 E
      (CompletedInductiveTensorProduct.tmul 𝕜 𝕜 E c x) = c • x := by
  have _ : ContinuousSMul 𝕜 E := PolynormableSpace.continuousSMul 𝕜 E
  have _ : UniformContinuousConstSMul 𝕜 E := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  change (InductiveTensorProduct.lidCLE 𝕜 E : InductiveTensorProduct 𝕜 𝕜 E →L[𝕜] E).fromCompletion
      (InductiveTensorProduct.tmul 𝕜 𝕜 E c x : CompletedInductiveTensorProduct 𝕜 𝕜 E) = c • x
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact InductiveTensorProduct.lidCLE_tmul 𝕜 E c x

@[simp]
theorem CompletedInductiveTensorProduct.lidCLE_symm_apply (x : E) :
    (CompletedInductiveTensorProduct.lidCLE 𝕜 E).symm x =
      CompletedInductiveTensorProduct.tmul 𝕜 𝕜 E 1 x := rfl

/-- Right unitor `CompletedInductiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E` for any complete Hausdorff
polynormable space `E`. -/
noncomputable def CompletedInductiveTensorProduct.ridCLE :
    CompletedInductiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E :=
  (CompletedInductiveTensorProduct.commCLE 𝕜 E 𝕜).trans (CompletedInductiveTensorProduct.lidCLE 𝕜 E)

@[grind =]
theorem CompletedInductiveTensorProduct.ridCLE_tmul (x : E) (c : 𝕜) :
    CompletedInductiveTensorProduct.ridCLE 𝕜 E
      (CompletedInductiveTensorProduct.tmul 𝕜 E 𝕜 x c) = c • x := by
  change CompletedInductiveTensorProduct.lidCLE 𝕜 E
      (CompletedInductiveTensorProduct.commCLE 𝕜 E 𝕜
        (CompletedInductiveTensorProduct.tmul 𝕜 E 𝕜 x c)) = c • x
  rw [CompletedInductiveTensorProduct.commCLE_tmul, CompletedInductiveTensorProduct.lidCLE_tmul]

@[simp]
theorem CompletedInductiveTensorProduct.ridCLE_symm_apply (x : E) :
    (CompletedInductiveTensorProduct.ridCLE 𝕜 E).symm x =
      CompletedInductiveTensorProduct.tmul 𝕜 E 𝕜 x 1 := by
  change CompletedInductiveTensorProduct.commCLE 𝕜 𝕜 E
      ((CompletedInductiveTensorProduct.lidCLE 𝕜 E).symm x) = _
  rw [CompletedInductiveTensorProduct.lidCLE_symm_apply,
    CompletedInductiveTensorProduct.commCLE_tmul]

end CompletedUnitors

end MonoidalIsomorphisms

end LocallyConvex
