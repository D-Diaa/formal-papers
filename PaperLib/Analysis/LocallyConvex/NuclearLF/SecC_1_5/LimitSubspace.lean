/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.LFFactorization

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Limit Subspaces of Strict Inductive Limits and LF-Spaces

This module establishes Schwartz subspace permanence, the definition and characterizations of limit
subspaces of strict inductive limits, completeness/regularity/Montel compactness on closed limit
subspaces, and the LF-space, bornological, closed-embedding, retraction, projection, and
finite-codimension detection criteria for limit subspaces over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$.

## Main declarations

- `IsSchwartzSpace.submodule`
- `limitSubspaceTransition`, `limitSubspaceInclusion`, `IsLimitSubspace`, `isLimitSubspace_def`,
  `isLimitSubspace_iff`, `finalLocallyConvexTopology_limitSubspace_le`,
  `isLimitSubspace_iff_isStrictInductiveLimit`, `isLimitSubspace_iff_continuous_seminorm`,
  `isLimitSubspace_iff_continuous_linearMap`, `isLimitSubspace_top`, `isLimitSubspace_bot`,
  `isLimitSubspace_of_le_range`, `IsLimitSubspace.isVonNBounded_iff`,
  `IsLimitSubspace.completeSpace`, `IsLimitSubspace.isCompact_of_isClosed_isVonNBounded`
- `isLimitSubspace_iff_isStrictLFSpace`, `isLimitSubspace_iff_isLFSpace`,
  `isLimitSubspace_of_bornologicalSpace`, `isLimitSubspace_iff_bornologicalSpace`,
  `isLimitSubspace_tfae`, `isLimitSubspace_range_of_isClosedEmbedding_of_isLFSpace`
- `isLimitSubspace_of_exists_retraction`, `isLimitSubspace_range_of_isIdempotent`,
  `isLimitSubspace_ker_of_isIdempotent`, `isLimitSubspace_of_finiteDimensional_quotient`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity

universe u v

/-! ### Schwartz subspace permanence -/

section SchwartzSubmodule

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- **Subspace permanence of Schwartz spaces**: every linear subspace `S` of a polynormable
Schwartz space `E` over `[RCLike 𝕜]` (equipped with the subspace topology) is again Schwartz. -/
theorem IsSchwartzSpace.submodule [PolynormableSpace 𝕜 E] [h : IsSchwartzSpace 𝕜 E]
    (S : Submodule 𝕜 E) : IsSchwartzSpace 𝕜 S := by
  have _ := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨pE, hpE_cont, hp_le⟩ :=
    Seminorm.exists_le_comp_of_isInducing hp (f := S.subtype) Topology.IsInducing.subtypeVal
  obtain ⟨rE, hrE_cont, hpE_le_rE, hcompE⟩ := h.exists_le_isCompactOperator pE hpE_cont
  let pS : Seminorm 𝕜 S := pE.comp S.subtype
  let r : Seminorm 𝕜 S := rE.comp S.subtype
  have hr_cont : Continuous r := hrE_cont.comp continuous_subtype_val
  have hpS_le_r : pS ≤ r := fun x ↦ hpE_le_rE (x : E)
  have hp_le_r : p ≤ r := hp_le.trans hpS_le_r
  refine ⟨r, hr_cont, hp_le_r, ?_⟩
  let ιR : r.LocalCompletion →L[𝕜] rE.LocalCompletion :=
    r.localCompletionLift (rE.toLocalCompletion.comp S.subtype) 1 fun x ↦ by simp [r]
  let ιP_clm : pS.LocalCompletion →L[𝕜] pE.LocalCompletion :=
    pS.localCompletionLift (pE.toLocalCompletion.comp S.subtype) 1 fun x ↦ by simp [pS]
  let ιP : pS.LocalCompletion →ₗᵢ[𝕜] pE.LocalCompletion :=
    { toLinearMap := ιP_clm.toLinearMap
      norm_map' := fun z ↦ by
        induction z using pS.localCompletionInduction with
        | hclosed => exact isClosed_eq (continuous_norm.comp ιP_clm.continuous) continuous_norm
        | ih a => simp [ιP_clm, pS] }
  let L_E : rE.LocalCompletion →L[𝕜] pE.LocalCompletion := Seminorm.localLinkingOfLe hpE_le_rE
  let L_S : r.LocalCompletion →L[𝕜] pS.LocalCompletion := Seminorm.localLinkingOfLe hpS_le_r
  have hcomm : ιP.toContinuousLinearMap.comp L_S = L_E.comp ιR := by
    ext z
    induction z using r.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => simp [ιP, ιP_clm, ιR, L_E, L_S]
  have hL_S_comp : IsCompactOperator L_S := by
    let K_E : Set pE.LocalCompletion := closure (L_E '' Metric.closedBall 0 1)
    have hK_E : IsCompact K_E := hcompE.isCompact_closure_image_closedBall 1
    let K_S : Set pS.LocalCompletion := ιP ⁻¹' K_E
    have hK_S : IsCompact K_S := ιP.isometry.isClosedEmbedding.isCompact_preimage hK_E
    refine (isCompactOperator_iff_image_ball_subset_compact L_S.toLinearMap zero_lt_one).mpr
      ⟨K_S, hK_S, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ιP (L_S z) ∈ K_E
    have hcomm_z : ιP (L_S z) = L_E (ιR z) := DFunLike.congr_fun hcomm z
    rw [hcomm_z]
    refine subset_closure ⟨ιR z, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_ιR : ‖ιR‖ ≤ 1 :=
      r.norm_localCompletionLift_le (rE.toLocalCompletion.comp S.subtype) 1 zero_le_one _
    have hle : ‖ιR z‖ ≤ ‖ιR‖ * ‖z‖ := ιR.le_opNorm z
    nlinarith [norm_nonneg z]
  rw [← Seminorm.localLinkingOfLe_comp hp_le hpS_le_r]
  exact hL_S_comp.clm_comp (Seminorm.localLinkingOfLe hp_le)

end SchwartzSubmodule

/-! ### Limit subspaces: definitions, canonical maps, and characterizations -/

section LimitSubspaceDefs

section BasicMaps

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]

/-- The restricted transition map `F.comap (ι k) →L[𝕜] F.comap (ι (k + 1))` induced by
`f k : E k →L[𝕜] E (k + 1)` on the preimage steps of a submodule `F ≤ L`. -/
def limitSubspaceTransition (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L)
    (hcompat : ∀ k, (ι (k + 1)).comp (f k) = ι k) (F : Submodule 𝕜 L) (k : ℕ) :
    (F.comap (ι k).toLinearMap) →L[𝕜] (F.comap (ι (k + 1)).toLinearMap) where
  toFun x :=
    ⟨f k x.1, (Submodule.mem_comap (f := (ι (k + 1)).toLinearMap)).mpr
      ((DFunLike.congr_fun (hcompat k) x.1).symm ▸ (x.2 : ι k x.1 ∈ F))⟩
  map_add' x y := Subtype.ext (map_add (f k) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (f k) c x.1)
  cont := ((f k).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_limitSubspaceTransition (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L)
    (hcompat : ∀ k, (ι (k + 1)).comp (f k) = ι k) (F : Submodule 𝕜 L) (k : ℕ)
    (x : F.comap (ι k).toLinearMap) :
    ((limitSubspaceTransition f ι hcompat F k x : F.comap (ι (k + 1)).toLinearMap) : E (k + 1)) =
      f k x.1 := rfl

/-- If `f k` is a topological embedding, then `limitSubspaceTransition f ι hcompat F k` is a
topological embedding. -/
theorem isEmbedding_limitSubspaceTransition {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hcompat : ∀ k, (ι (k + 1)).comp (f k) = ι k) (hf : ∀ k, Topology.IsEmbedding (f k))
    (F : Submodule 𝕜 L) (k : ℕ) :
    Topology.IsEmbedding (limitSubspaceTransition f ι hcompat F k) :=
  Topology.IsEmbedding.of_comp (limitSubspaceTransition f ι hcompat F k).continuous
    continuous_subtype_val ((hf k).comp Topology.IsEmbedding.subtypeVal)

/-- The restricted continuous linear map `F.comap (ι k) →L[𝕜] F` induced by `ι k : E k →L[𝕜] L`. -/
def limitSubspaceInclusion (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) (k : ℕ) :
    (F.comap (ι k).toLinearMap) →L[𝕜] F where
  toFun x := ⟨ι k x.1, x.2⟩
  map_add' x y := Subtype.ext (map_add (ι k) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (ι k) c x.1)
  cont := ((ι k).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_limitSubspaceInclusion (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) (k : ℕ)
    (x : F.comap (ι k).toLinearMap) :
    ((limitSubspaceInclusion ι F k x : F) : L) = ι k x.1 := rfl

/-- Compatibility of `limitSubspaceInclusion` with `limitSubspaceTransition`. -/
theorem limitSubspaceInclusion_comp_transition (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L)
    (hcompat : ∀ k, (ι (k + 1)).comp (f k) = ι k) (F : Submodule 𝕜 L) (k : ℕ) :
    (limitSubspaceInclusion ι F (k + 1)).comp (limitSubspaceTransition f ι hcompat F k) =
      limitSubspaceInclusion ι F k := by
  ext x
  exact DFunLike.congr_fun (hcompat k) x.1

/-- Each `limitSubspaceInclusion ι F k` is injective when `ι k` is injective. -/
theorem injective_limitSubspaceInclusion {ι : ∀ k, E k →L[𝕜] L} (hinj : ∀ k, Injective (ι k))
    (F : Submodule 𝕜 L) (k : ℕ) : Injective (limitSubspaceInclusion ι F k) :=
  fun _ _ hxy ↦ Subtype.ext (hinj k (congr_arg Subtype.val hxy))

/-- The ranges of `limitSubspaceInclusion ι F k` cover `F` whenever the ranges of `ι k` cover
`L`. -/
theorem iUnion_range_limitSubspaceInclusion {ι : ∀ k, E k →L[𝕜] L}
    (hcov : (⋃ k, Set.range (ι k)) = univ) (F : Submodule 𝕜 L) :
    (⋃ k, Set.range (limitSubspaceInclusion ι F k)) = univ := by
  ext ⟨x, hx⟩
  simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  obtain ⟨k, y, hy⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  exact ⟨k, ⟨y, by change ι k y ∈ F; rw [hy]; exact hx⟩, Subtype.ext hy⟩

end BasicMaps

section IsLimitSubspaceDef

variable (𝕜 : Type*) {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- A submodule `F ≤ L` is a **limit subspace** with respect to a sequential family
`ι k : E k →L[𝕜] L` if the subspace topology on `F` coincides with the inductive limit topology
generated by the restricted step inclusions `limitSubspaceInclusion ι F k : F.comap (ι k) → F`. -/
def IsLimitSubspace (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) : Prop :=
  IsInductiveLimitTopology 𝕜 (fun k ↦ (limitSubspaceInclusion ι F k).toLinearMap)

/-- Definitional unfolding of `IsLimitSubspace`. -/
theorem isLimitSubspace_def (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) :
    IsLimitSubspace 𝕜 ι F =
      IsInductiveLimitTopology 𝕜 (fun k ↦ (limitSubspaceInclusion ι F k).toLinearMap) := rfl

/-- Equivalence unfolding `IsLimitSubspace`. -/
@[simp, grind =] theorem isLimitSubspace_iff {ι : ∀ k, E k →L[𝕜] L} {F : Submodule 𝕜 L} :
    IsLimitSubspace 𝕜 ι F ↔
      IsInductiveLimitTopology 𝕜 (fun k ↦ (limitSubspaceInclusion ι F k).toLinearMap) := Iff.rfl

end IsLimitSubspaceDef

/-! ### Private inductive-topology copy of a submodule to avoid topology-instance diamonds -/

section IndSubHelper

/-- Private type wrapper carrying the final locally convex inductive topology from `F.comap (ι k)`
on a submodule `F ≤ L`, avoiding instance diamonds with the subtype topology on `F`. -/
@[ext] private structure IndSub {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
    [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
    [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) where
  val : F

section IndSubInsts

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]
  (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L)

private instance : AddCommGroup (IndSub ι F) :=
  Equiv.addCommGroup ⟨IndSub.val, IndSub.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : Module 𝕜 (IndSub ι F) where
  smul c x := ⟨c • x.val⟩
  one_smul x := IndSub.ext (one_smul 𝕜 x.val)
  mul_smul c₁ c₂ x := IndSub.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := IndSub.ext (smul_zero c)
  smul_add c x y := IndSub.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := IndSub.ext (add_smul c₁ c₂ x.val)
  zero_smul x := IndSub.ext (zero_smul 𝕜 x.val)

private instance : Module ℝ (IndSub ι F) where
  smul r x := ⟨r • x.val⟩
  one_smul x := IndSub.ext (one_smul ℝ x.val)
  mul_smul r₁ r₂ x := IndSub.ext (mul_smul r₁ r₂ x.val)
  smul_zero r := IndSub.ext (smul_zero r)
  smul_add r x y := IndSub.ext (smul_add r x.val y.val)
  add_smul r₁ r₂ x := IndSub.ext (add_smul r₁ r₂ x.val)
  zero_smul x := IndSub.ext (zero_smul ℝ x.val)

private instance : IsScalarTower ℝ 𝕜 (IndSub ι F) :=
  ⟨fun r c x ↦ IndSub.ext (smul_assoc r c x.val)⟩

private def indSubEquiv : IndSub ι F ≃ₗ[𝕜] F where
  toFun := IndSub.val
  invFun := IndSub.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def indSubStepLM (k : ℕ) : (F.comap (ι k).toLinearMap) →ₗ[𝕜] IndSub ι F :=
  (indSubEquiv ι F).symm.toLinearMap.comp (limitSubspaceInclusion ι F k).toLinearMap

private noncomputable instance : TopologicalSpace (IndSub ι F) :=
  TauCeti.finalLocallyConvexTopology (fun k ↦ (indSubStepLM ι F k).restrictScalars ℝ)

private instance : IsTopologicalAddGroup (IndSub ι F) := by
  change @IsTopologicalAddGroup (IndSub ι F)
    (TauCeti.finalLocallyConvexTopology (fun k ↦ (indSubStepLM ι F k).restrictScalars ℝ)) _
  infer_instance

private instance : ContinuousSMul ℝ (IndSub ι F) := by
  change @ContinuousSMul ℝ (IndSub ι F) _ _
    (TauCeti.finalLocallyConvexTopology (fun k ↦ (indSubStepLM ι F k).restrictScalars ℝ))
  infer_instance

private instance : LocallyConvexSpace ℝ (IndSub ι F) := by
  change @LocallyConvexSpace ℝ (IndSub ι F) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (fun k ↦ (indSubStepLM ι F k).restrictScalars ℝ))
  infer_instance

private instance [∀ k, ContinuousSMul 𝕜 (E k)] : ContinuousSMul 𝕜 (IndSub ι F) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (indSubStepLM ι F)

private instance [∀ k, ContinuousSMul 𝕜 (E k)] : PolynormableSpace 𝕜 (IndSub ι F) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (indSubStepLM ι F)

private def indSubStepCLM (k : ℕ) : (F.comap (ι k).toLinearMap) →L[𝕜] IndSub ι F :=
  ⟨indSubStepLM ι F k, TauCeti.FinalLocallyConvexTopology.continuous
    (fun j ↦ (indSubStepLM ι F j).restrictScalars ℝ) k⟩

private lemma indSub_continuous_val [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [LocallyConvexSpace ℝ L] : Continuous (IndSub.val : IndSub ι F → F) := by
  have _ : IsTopologicalAddGroup F := Submodule.isTopologicalAddGroup F
  have _ : ContinuousSMul ℝ F := continuousSMul_induced (F.subtype.restrictScalars ℝ)
  have _ : LocallyConvexSpace ℝ F := LocallyConvexSpace.induced (F.subtype.restrictScalars ℝ)
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun k ↦ (indSubStepLM ι F k).restrictScalars ℝ) (indSubEquiv ι F).toLinearMap).mpr
    fun k ↦ (limitSubspaceInclusion ι F k).continuous

private lemma isOpen_preimage_finalLocallyConvexTopology {ι : Type*} {A : ι → Type*}
    {X Y : Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, TopologicalSpace (A i)]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : ∀ i, A i →ₗ[ℝ] X) (e : X ≃ₗ[ℝ] Y) {U : Set Y}
    (hU : (TauCeti.finalLocallyConvexTopology (fun i ↦ e.toLinearMap.comp (f i))).IsOpen U) :
    (TauCeti.finalLocallyConvexTopology f).IsOpen (e ⁻¹' U) := by
  let _ : TopologicalSpace X := TauCeti.finalLocallyConvexTopology f
  let _ : TopologicalSpace Y :=
    TauCeti.finalLocallyConvexTopology (fun i ↦ e.toLinearMap.comp (f i))
  have hcont : Continuous e :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp f e.toLinearMap).mpr
      fun i ↦ TauCeti.FinalLocallyConvexTopology.continuous
        (fun j ↦ e.toLinearMap.comp (f j)) i
  exact hcont.isOpen_preimage U hU

private lemma isLimitSubspace_of_continuous_mk [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [LocallyConvexSpace ℝ L] (hmk : Continuous (IndSub.mk : F → IndSub ι F)) :
    IsLimitSubspace 𝕜 ι F := by
  have _ : IsTopologicalAddGroup F := Submodule.isTopologicalAddGroup F
  have _ : ContinuousSMul ℝ F := continuousSMul_induced (F.subtype.restrictScalars ℝ)
  have _ : LocallyConvexSpace ℝ F := LocallyConvexSpace.induced (F.subtype.restrictScalars ℝ)
  refine le_antisymm (fun U hU ↦ ?_)
    ((TauCeti.FinalLocallyConvexTopology.le_iff _ inferInstance).mpr
      fun k ↦ (limitSubspaceInclusion ι F k).continuous)
  exact hmk.isOpen_preimage (IndSub.val ⁻¹' U) (isOpen_preimage_finalLocallyConvexTopology
    (fun k ↦ (indSubStepLM ι F k).restrictScalars ℝ)
    ((indSubEquiv ι F).restrictScalars ℝ) hU)

end IndSubInsts

end IndSubHelper

section LimitSubspaceCharacterizations

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- The inductive limit topology on `F` from `F.comap (ι k)` is always finer than or equal to the
subspace topology on `F` whenever `L` is a locally convex topological vector space. -/
theorem finalLocallyConvexTopology_limitSubspace_le [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [LocallyConvexSpace ℝ L] (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) :
    TauCeti.finalLocallyConvexTopology
        (fun k ↦ (limitSubspaceInclusion ι F k).toLinearMap.restrictScalars ℝ) ≤
      (inferInstance : TopologicalSpace F) := by
  have _ : IsTopologicalAddGroup F := Submodule.isTopologicalAddGroup F
  have _ : ContinuousSMul ℝ F := continuousSMul_induced (F.subtype.restrictScalars ℝ)
  have _ : LocallyConvexSpace ℝ F := LocallyConvexSpace.induced (F.subtype.restrictScalars ℝ)
  exact (TauCeti.FinalLocallyConvexTopology.le_iff _ inferInstance).mpr
    fun k ↦ (limitSubspaceInclusion ι F k).continuous

/-- For a strict inductive limit `(f, ι)` of `L`, a submodule `F ≤ L` is a limit subspace if and
only if `(limitSubspaceTransition f ι h.1.comp_transition F, limitSubspaceInclusion ι F)` is a
strict inductive limit presentation of `F` (with its subspace topology). -/
theorem isLimitSubspace_iff_isStrictInductiveLimit {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} (h : IsStrictInductiveLimit 𝕜 f ι) (F : Submodule 𝕜 L) :
    IsLimitSubspace 𝕜 ι F ↔
      IsStrictInductiveLimit 𝕜 (limitSubspaceTransition f ι h.1.comp_transition F)
        (limitSubspaceInclusion ι F) := by
  constructor
  · intro hF
    exact ⟨⟨limitSubspaceInclusion_comp_transition f ι h.1.comp_transition F,
      injective_limitSubspaceInclusion h.1.injective F,
      iUnion_range_limitSubspaceInclusion h.1.iUnion_range F, hF⟩,
      isEmbedding_limitSubspaceTransition h.1.comp_transition h.2 F⟩
  · intro hF
    exact hF.1.isInductiveLimitTopology

/-- **Seminorm characterization of limit subspaces**: `F ≤ L` is a limit subspace of a locally
convex space `L` if and only if every `𝕜`-seminorm on `F` whose pullbacks to all `F.comap (ι k)`
are continuous is continuous on `F`. -/
theorem isLimitSubspace_iff_continuous_seminorm [∀ k, IsTopologicalAddGroup (E k)]
    [∀ k, ContinuousSMul 𝕜 (E k)] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
    [LocallyConvexSpace ℝ L] (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) :
    IsLimitSubspace 𝕜 ι F ↔
      ∀ q : Seminorm 𝕜 F,
        (∀ k, Continuous (q.comp (limitSubspaceInclusion ι F k).toLinearMap)) → Continuous q := by
  have _ : ContinuousSMul ℝ L := IsScalarTower.continuousSMul 𝕜
  constructor
  · intro hF q hq
    exact (hF.continuous_seminorm_iff q).mpr hq
  · intro hq
    refine isLimitSubspace_of_continuous_mk ι F ?_
    change Continuous (indSubEquiv ι F).symm.toLinearMap
    rw [(PolynormableSpace.withSeminorms 𝕜 (IndSub ι F)).continuous_iff_continuous_comp]
    rintro ⟨p, hp_cont⟩
    refine hq (p.comp (indSubEquiv ι F).symm.toLinearMap) fun k ↦ ?_
    exact (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
      (indSubStepLM ι F) p).mp hp_cont k

end LimitSubspaceCharacterizations

section LimitSubspaceUniversal

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type u} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- **Universal mapping characterization of limit subspaces**: `F ≤ L` is a limit subspace of a
locally convex space `L` if and only if for every locally convex space `G` (in the same universe),
a linear map `g : F →ₗ[𝕜] G` is continuous whenever each `g ∘ limitSubspaceInclusion ι F k` is
continuous. -/
theorem isLimitSubspace_iff_continuous_linearMap [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L] (ι : ∀ k, E k →L[𝕜] L) (F : Submodule 𝕜 L) :
    IsLimitSubspace 𝕜 ι F ↔
      ∀ (G : Type u) [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
        [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
        (g : F →ₗ[𝕜] G),
        (∀ k, Continuous (g ∘ limitSubspaceInclusion ι F k)) → Continuous g := by
  constructor
  · intro hF G _ _ _ _ _ _ _ _ g hg
    exact (hF.continuous_iff_continuous_comp g).mpr hg
  · intro hG
    refine isLimitSubspace_of_continuous_mk ι F ?_
    exact hG (IndSub ι F) (indSubEquiv ι F).symm.toLinearMap
      fun k ↦ (indSubStepCLM ι F k).continuous

end LimitSubspaceUniversal

section LimitSubspaceBasicExamples

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- The top submodule `⊤` is always a limit subspace of any sequential inductive limit. -/
theorem isLimitSubspace_top {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsSequentialInductiveLimit 𝕜 f ι) : IsLimitSubspace 𝕜 ι (⊤ : Submodule 𝕜 L) := by
  have _ : IsTopologicalAddGroup L := h.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ L := by rw [h.isInductiveLimitTopology]; infer_instance
  have _ : LocallyConvexSpace ℝ L := h.isInductiveLimitTopology.locallyConvexSpace_real
  refine isLimitSubspace_of_continuous_mk ι (⊤ : Submodule 𝕜 L) ?_
  let toInd : L →ₗ[𝕜] IndSub ι (⊤ : Submodule 𝕜 L) :=
    { toFun := fun x ↦ ⟨⟨x, trivial⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have htoInd : Continuous toInd :=
    (h.isInductiveLimitTopology.continuous_iff_continuous_comp toInd).mpr fun k ↦
      (indSubStepCLM ι (⊤ : Submodule 𝕜 L) k).continuous.comp
        (continuous_id.subtype_mk (fun _ ↦ trivial))
  exact htoInd.comp continuous_subtype_val

/-- The zero submodule `⊥` is always a limit subspace. -/
theorem isLimitSubspace_bot (ι : ∀ k, E k →L[𝕜] L) : IsLimitSubspace 𝕜 ι (⊥ : Submodule 𝕜 L) :=
  Subsingleton.elim _ _

/-- Any submodule contained in a single step `LinearMap.range (ι k₀)` of a strict inductive limit
is a limit subspace. -/
theorem isLimitSubspace_of_le_range [∀ k, IsTopologicalAddGroup (E k)] [∀ k, ContinuousSMul 𝕜 (E k)]
    [∀ k, LocallyConvexSpace ℝ (E k)] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictInductiveLimit 𝕜 f ι) {F : Submodule 𝕜 L} {k₀ : ℕ}
    (hF : F ≤ LinearMap.range (ι k₀).toLinearMap) : IsLimitSubspace 𝕜 ι F := by
  have _ : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L := h.1.isInductiveLimitTopology.continuousSMul
  have _ : ContinuousSMul ℝ L := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ L := h.1.isInductiveLimitTopology.locallyConvexSpace_real
  refine isLimitSubspace_of_continuous_mk ι F ?_
  have hEmb : Topology.IsEmbedding (limitSubspaceInclusion ι F k₀) :=
    Topology.IsEmbedding.of_comp (limitSubspaceInclusion ι F k₀).continuous continuous_subtype_val
      ((h.isEmbedding k₀).comp Topology.IsEmbedding.subtypeVal)
  have hSurj : Surjective (limitSubspaceInclusion ι F k₀) := fun ⟨x, hxF⟩ ↦ by
    obtain ⟨y, hy⟩ := hF hxF
    exact ⟨⟨y, by change (ι k₀).toLinearMap y ∈ F; rw [hy]; exact hxF⟩, Subtype.ext hy⟩
  let e : (F.comap (ι k₀).toLinearMap) ≃ₜ F := hEmb.toHomeomorphOfSurjective hSurj
  exact ((indSubStepCLM ι F k₀).continuous.comp e.continuous_invFun).congr fun x ↦
    IndSub.ext (e.apply_symm_apply x)

end LimitSubspaceBasicExamples

section LimitSubspaceProperties

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

private lemma limitSubspace_step_frechet_data {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L)) :
    (∀ k, IsFrechetSpace 𝕜 (F.comap (ι k).toLinearMap)) ∧
      (∀ k, IsUniformAddGroup (F.comap (ι k).toLinearMap)) ∧
      (∀ k, T2Space (F.comap (ι k).toLinearMap)) ∧
      (∀ k, CompleteSpace (F.comap (ι k).toLinearMap)) ∧
      (∀ k, ContinuousSMul 𝕜 (F.comap (ι k).toLinearMap)) ∧
      (∀ k, LocallyConvexSpace ℝ (F.comap (ι k).toLinearMap)) := by
  have hFrF : ∀ k, IsFrechetSpace 𝕜 (F.comap (ι k).toLinearMap) := fun k ↦
    (h.1 k).submodule_of_isClosed (hF_closed.preimage (ι k).continuous)
  exact ⟨hFrF, fun k ↦ (hFrF k).isUniformAddGroup, fun k ↦ (hFrF k).t2Space,
    fun k ↦ (hFrF k).completeSpace, fun k ↦ (PolynormableSpace.withSeminorms 𝕜 _).continuousSMul,
    fun k ↦ (hFrF k).locallyConvexSpace⟩

/-- **Regularity on a closed limit subspace**: every von Neumann bounded subset of a closed limit
subspace `F` of a strict LF-space `(L, f, ι)` lies in and is bounded in some step `F.comap (ι k)`.
-/
theorem IsLimitSubspace.isVonNBounded_iff {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L))
    (hF : IsLimitSubspace 𝕜 ι F) {B : Set F} :
    IsVonNBounded 𝕜 B ↔
      ∃ k : ℕ, B ⊆ Set.range (limitSubspaceInclusion ι F k) ∧
        IsVonNBounded 𝕜 (limitSubspaceInclusion ι F k ⁻¹' B) := by
  obtain ⟨_, _, _, _, _, _⟩ := limitSubspace_step_frechet_data h hF_closed
  have hstrict : IsStrictInductiveLimit 𝕜
      (limitSubspaceTransition f ι h.2.2.1.comp_transition F) (limitSubspaceInclusion ι F) :=
    (isLimitSubspace_iff_isStrictInductiveLimit h.2.2 F).mp hF
  exact hstrict.isVonNBounded_iff fun k ↦
    LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
      (A := (limitSubspaceTransition f ι h.2.2.1.comp_transition F k).toLinearMap)
      ⟨(limitSubspaceTransition f ι h.2.2.1.comp_transition F k).continuous,
       isEmbedding_limitSubspaceTransition h.2.2.1.comp_transition h.2.2.2 F k⟩

/-- **Completeness of closed limit subspaces**: every closed limit subspace `F` of a strict
LF-space is complete in its canonical topological-group uniformity. -/
theorem IsLimitSubspace.completeSpace {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L))
    (hF : IsLimitSubspace 𝕜 ι F) :
    @CompleteSpace F (@IsTopologicalAddGroup.rightUniformSpace F _ _
      (hF.isTopologicalAddGroup)) := by
  obtain ⟨_, _, _, _, _, _⟩ := limitSubspace_step_frechet_data h hF_closed
  exact ((isLimitSubspace_iff_isStrictInductiveLimit h.2.2 F).mp hF).completeSpace

/-- **Montel compactness on closed limit subspaces**: every closed von Neumann bounded subset of a
closed limit subspace of a strict Schwartz (in particular nuclear) LF-space is compact. -/
theorem IsLimitSubspace.isCompact_of_isClosed_isVonNBounded [∀ k, IsSchwartzSpace 𝕜 (E k)]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L))
    (hF : IsLimitSubspace 𝕜 ι F) {K : Set F} (hK_closed : IsClosed K) (hK_bdd : IsVonNBounded 𝕜 K) :
    IsCompact K := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : ∀ k, IsSchwartzSpace 𝕜 (F.comap (ι k).toLinearMap) := fun k ↦
    IsSchwartzSpace.submodule (F.comap (ι k).toLinearMap)
  obtain ⟨_, _, _, _, _, _⟩ := limitSubspace_step_frechet_data h hF_closed
  exact ((isLimitSubspace_iff_isStrictInductiveLimit h.2.2 F).mp
    hF).isCompact_of_isClosed_isVonNBounded hK_closed hK_bdd

end LimitSubspaceProperties

end LimitSubspaceDefs

/-! ### Detection of limit subspaces: LF, bornological, complemented, and finite-codimension -/

section DetectionCore

section BornologicalDetection

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)] [∀ k, IsTopologicalAddGroup (E k)]
  [∀ k, ContinuousSMul 𝕜 (E k)] [∀ k, LocallyConvexSpace ℝ (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- **Bornological detection of limit subspaces**: in any strict inductive limit `(L, f, ι)` with
closed transition ranges, every submodule `F ≤ L` whose subspace topology is bornological is
automatically a limit subspace. -/
theorem isLimitSubspace_of_bornologicalSpace {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictInductiveLimit 𝕜 f ι) (hclosed : ∀ k, IsClosed (Set.range (f k)))
    (F : Submodule 𝕜 L) [BornologicalSpace 𝕜 F] : IsLimitSubspace 𝕜 ι F := by
  have _ : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L := h.1.isInductiveLimitTopology.continuousSMul
  have _ : ContinuousSMul ℝ L := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ L := h.1.isInductiveLimitTopology.locallyConvexSpace_real
  have _ : IsTopologicalAddGroup F := Submodule.isTopologicalAddGroup F
  refine isLimitSubspace_of_continuous_mk ι F ?_
  change Continuous (indSubEquiv ι F).symm.toLinearMap
  refine BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex
    (indSubEquiv ι F).symm.toLinearMap fun B hB ↦ ?_
  have hBL : IsVonNBounded 𝕜 (F.subtypeL '' B) := hB.image F.subtypeL
  obtain ⟨k, hsub, hpre⟩ := (h.isVonNBounded_iff hclosed).mp hBL
  let B_k : Set (F.comap (ι k).toLinearMap) := limitSubspaceInclusion ι F k ⁻¹' B
  have hBk_bdd : IsVonNBounded 𝕜 B_k := by
    have himg : (F.comap (ι k).toLinearMap).subtype '' B_k ⊆ ι k ⁻¹' (F.subtypeL '' B) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨limitSubspaceInclusion ι F k x, hx, rfl⟩
    have hsub_bdd : IsVonNBounded 𝕜 ((F.comap (ι k).toLinearMap).subtype '' B_k) :=
      hpre.subset himg
    intro V hV
    obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp
      (Topology.IsInducing.subtypeVal.nhds_eq_comap (x := (0 : F.comap (ι k).toLinearMap)) ▸ hV)
    refine Filter.Eventually.mono (hsub_bdd hW_nhds) fun c hc x hx ↦ ?_
    obtain ⟨y, hyW, hcy⟩ := hc ⟨x, hx, rfl⟩
    change c • y = (x : E k) at hcy
    rcases ne_or_eq c 0 with hc0 | rfl
    · have hy_mem : y ∈ F.comap (ι k).toLinearMap := by
        have hy_eq : y = c⁻¹ • (x : E k) := by rw [← hcy, inv_smul_smul₀ hc0]
        rw [hy_eq]
        exact (F.comap (ι k).toLinearMap).smul_mem c⁻¹ x.2
      exact ⟨⟨y, hy_mem⟩, hW_sub hyW, Subtype.ext hcy⟩
    · rw [zero_smul] at hcy
      have h0W : (0 : E k) ∈ W := mem_of_mem_nhds hW_nhds
      exact ⟨0, hW_sub h0W, Subtype.ext (by simp [hcy])⟩
  have himg_eq : (indSubEquiv ι F).symm.toLinearMap '' B = indSubStepCLM ι F k '' B_k := by
    ext ⟨x⟩
    constructor
    · rintro ⟨x', hx', hxEq⟩
      obtain rfl : x = x' := (congr_arg IndSub.val hxEq).symm
      obtain ⟨y, hy⟩ := hsub ⟨x, hx', rfl⟩
      have hyF : y ∈ F.comap (ι k).toLinearMap := by change ι k y ∈ F; rw [hy]; exact x.2
      exact ⟨⟨y, hyF⟩, by
        change limitSubspaceInclusion ι F k ⟨y, hyF⟩ ∈ B
        have heq : limitSubspaceInclusion ι F k ⟨y, hyF⟩ = x := Subtype.ext hy
        rwa [heq], IndSub.ext (Subtype.ext hy)⟩
    · rintro ⟨y, hyBk, hyEq⟩
      exact ⟨limitSubspaceInclusion ι F k y, hyBk, hyEq⟩
  rw [himg_eq]
  exact hBk_bdd.image (indSubStepCLM ι F k)

end BornologicalDetection

section LFAndTFAEDetection

variable {𝕜 : Type*} {E : ℕ → Type v} {L : Type u} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

private lemma isLimitSubspace_of_isLFSpace_aux {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} (h : IsStrictLFSpacePresentation 𝕜 f ι)
    {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L)) [IsLFSpace 𝕜 F] :
    IsLimitSubspace 𝕜 ι F := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : T2Space L := h.2.1
  have hFrF : ∀ k, IsFrechetSpace 𝕜 (F.comap (ι k).toLinearMap) := fun k ↦
    (h.1 k).submodule_of_isClosed (hF_closed.preimage (ι k).continuous)
  have _ : IsTopologicalAddGroup L := h.2.2.1.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ L := by rw [h.2.2.1.isInductiveLimitTopology]; infer_instance
  have _ : LocallyConvexSpace ℝ L := h.2.2.1.isInductiveLimitTopology.locallyConvexSpace_real
  have _ : T2Space (IndSub ι F) :=
    T2Space.of_injective_continuous (fun _ _ hxy ↦ IndSub.ext hxy) (indSub_continuous_val ι F)
  have hIndLF : IsLFSpace 𝕜 (IndSub ι F) :=
    IsLFSpace.of_presentation (f := limitSubspaceTransition f ι h.2.2.1.comp_transition F)
      (ι := indSubStepCLM ι F)
      ⟨hFrF, inferInstance, fun k ↦ by
        ext x
        exact congr_arg Subtype.val
          (DFunLike.congr_fun (limitSubspaceInclusion_comp_transition f ι
            h.2.2.1.comp_transition F k) x),
       fun k _ _ hxy ↦ injective_limitSubspaceInclusion h.2.2.1.injective F k
         (congr_arg IndSub.val hxy),
       by ext ⟨x⟩
          simp only [mem_iUnion, mem_range, mem_univ, iff_true]
          obtain ⟨k, y, hy⟩ := mem_iUnion.mp
            ((iUnion_range_limitSubspaceInclusion h.2.2.1.iUnion_range F).symm ▸ mem_univ x)
          exact ⟨k, y, IndSub.ext hy⟩, rfl⟩
  let toF : IndSub ι F →L[𝕜] F := ⟨(indSubEquiv ι F).toLinearMap, indSub_continuous_val ι F⟩
  have hbij : Bijective toF := ⟨fun _ _ hxy ↦ IndSub.ext hxy, fun y ↦ ⟨⟨y⟩, rfl⟩⟩
  let e : IndSub ι F ≃L[𝕜] F := ContinuousLinearEquiv.ofBijectiveLF toF hbij
  refine isLimitSubspace_of_continuous_mk ι F ?_
  exact e.symm.continuous.congr fun y ↦ by
    apply e.injective
    exact e.apply_symm_apply y

/-- **Strict LF-space detection of limit subspaces**: a closed submodule `F` of a strict LF-space
`(L, f, ι)` is a limit subspace if and only if `F` (with its subspace topology) is a strict
LF-space. -/
theorem isLimitSubspace_iff_isStrictLFSpace {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L)) :
    IsLimitSubspace 𝕜 ι F ↔ IsStrictLFSpace 𝕜 F := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : T2Space L := h.2.1
  have hFrF : ∀ k, IsFrechetSpace 𝕜 (F.comap (ι k).toLinearMap) := fun k ↦
    (h.1 k).submodule_of_isClosed (hF_closed.preimage (ι k).continuous)
  refine ⟨fun hF ↦ IsStrictLFSpace.of_presentation
    ⟨hFrF, inferInstance, (isLimitSubspace_iff_isStrictInductiveLimit h.2.2 F).mp hF⟩,
    fun hLF ↦ ?_⟩
  have _ : IsLFSpace 𝕜 F := hLF.toIsLFSpace
  exact isLimitSubspace_of_isLFSpace_aux h hF_closed

/-- **LF-space detection of limit subspaces**: a closed submodule `F` of a strict LF-space
`(L, f, ι)` is a limit subspace if and only if `F` (with its subspace topology) is an LF-space. -/
theorem isLimitSubspace_iff_isLFSpace {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L)) :
    IsLimitSubspace 𝕜 ι F ↔ IsLFSpace 𝕜 F :=
  ⟨fun hF ↦ ((isLimitSubspace_iff_isStrictLFSpace h hF_closed).mp hF).toIsLFSpace,
   fun _ ↦ isLimitSubspace_of_isLFSpace_aux h hF_closed⟩

/-- **Bornological characterization of closed limit subspaces in strict LF-spaces**: a closed
submodule `F` of a strict LF-space `(L, f, ι)` is a limit subspace if and only if `F` (with its
subspace topology) is bornological. -/
theorem isLimitSubspace_iff_bornologicalSpace {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L)) :
    IsLimitSubspace 𝕜 ι F ↔ BornologicalSpace 𝕜 F := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (h.1 k).isUniformAddGroup
  have _ : ∀ k, T2Space (E k) := fun k ↦ (h.1 k).t2Space
  have _ : ∀ k, CompleteSpace (E k) := fun k ↦ (h.1 k).completeSpace
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : ∀ k, LocallyConvexSpace ℝ (E k) := fun k ↦ (h.1 k).locallyConvexSpace
  constructor
  · intro hF
    have _ : IsLFSpace 𝕜 F := (isLimitSubspace_iff_isLFSpace h hF_closed).mp hF
    exact IsLFSpace.bornologicalSpace
  · intro _
    exact isLimitSubspace_of_bornologicalSpace h.2.2 (fun k ↦
      LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
        (A := (f k).toLinearMap) ⟨(f k).continuous, h.2.2.2 k⟩) F

/-- **Equivalence of limit-subspace criteria (`List.TFAE`)**: for a closed submodule `F` of a
strict LF-space `(L, f, ι)`, the following are equivalent:
1. `F` is a limit subspace of `(L, f, ι)`;
2. `F` (with its subspace topology) is a strict LF-space;
3. `F` (with its subspace topology) is an LF-space;
4. `F` (with its subspace topology) is bornological. -/
theorem isLimitSubspace_tfae {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L)) :
    List.TFAE
      [ IsLimitSubspace 𝕜 ι F,
        IsStrictLFSpace 𝕜 F,
        IsLFSpace 𝕜 F,
        BornologicalSpace 𝕜 F ] := by
  tfae_have 1 ↔ 2 := isLimitSubspace_iff_isStrictLFSpace h hF_closed
  tfae_have 1 ↔ 3 := isLimitSubspace_iff_isLFSpace h hF_closed
  tfae_have 1 ↔ 4 := isLimitSubspace_iff_bornologicalSpace h hF_closed
  tfae_finish

/-- **Closed LF-embedding detection**: if `j : G →L[𝕜] L` is a closed topological embedding from an
LF-space `G` into a strict LF-space `(L, f, ι)`, then `LinearMap.range j.toLinearMap` is a limit
subspace of `(L, f, ι)`. -/
theorem isLimitSubspace_range_of_isClosedEmbedding_of_isLFSpace {G : Type*} [AddCommGroup G]
    [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G] [IsLFSpace 𝕜 G]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {j : G →L[𝕜] L} (hj : Topology.IsClosedEmbedding j) :
    IsLimitSubspace 𝕜 ι (LinearMap.range j.toLinearMap) := by
  let R : Submodule 𝕜 L := LinearMap.range j.toLinearMap
  have hR_closed : IsClosed (R : Set L) := hj.isClosed_range
  let jR : G →L[𝕜] R := j.codRestrict R fun x ↦ LinearMap.mem_range_self j.toLinearMap x
  have hjR_emb : Topology.IsEmbedding jR :=
    Topology.IsEmbedding.of_comp jR.continuous continuous_subtype_val hj.isEmbedding
  have hjR_surj : Surjective jR := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let eHom : G ≃ₜ R := hjR_emb.toHomeomorphOfSurjective hjR_surj
  let e : G ≃L[𝕜] R :=
    { eHom with
      map_add' := fun x y ↦ jR.map_add x y
      map_smul' := fun c x ↦ jR.map_smul c x }
  have _ : IsLFSpace 𝕜 R := IsLFSpace.of_continuousLinearEquiv e
  exact (isLimitSubspace_iff_isLFSpace h hR_closed).mpr inferInstance

/-- **Retraction detection**: if a submodule `F` of a strict LF-space `(L, f, ι)` admits a
continuous linear retraction `r : L →L[𝕜] F` (`∀ x : F, r x = x`), then `F` is closed in `L` and is
a limit subspace of `(L, f, ι)`. -/
theorem isLimitSubspace_of_exists_retraction {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L}
    (r : L →L[𝕜] F) (hr : ∀ x : F, r x.1 = x) :
    IsClosed (F : Set L) ∧ IsLimitSubspace 𝕜 ι F := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : T2Space L := h.2.1
  have _ : IsLFSpace 𝕜 L := (IsStrictLFSpace.of_presentation h).toIsLFSpace
  have hF_closed : IsClosed (F : Set L) := by
    have hEq : (F : Set L) = { x : L | (r x : L) = x } := by
      ext x
      constructor
      · intro hx; exact congr_arg Subtype.val (hr ⟨x, hx⟩)
      · intro hx; rw [← hx]; exact (r x).2
    rw [hEq]
    exact isClosed_eq (continuous_subtype_val.comp r.continuous) continuous_id
  have hker_closed : IsClosed (LinearMap.ker r.toLinearMap : Set L) :=
    isClosed_singleton.preimage r.continuous
  have hq_cont : Continuous ((LinearMap.ker r.toLinearMap).liftQ r.toLinearMap le_rfl) :=
    (LinearMap.ker r.toLinearMap).isQuotientMap_mkQ.continuous_iff.mpr r.continuous
  let eLin : (L ⧸ LinearMap.ker r.toLinearMap) ≃ₗ[𝕜] F :=
    LinearEquiv.ofBijective ((LinearMap.ker r.toLinearMap).liftQ r.toLinearMap le_rfl)
      ⟨LinearMap.ker_eq_bot.mp
        (Submodule.ker_liftQ_eq_bot (LinearMap.ker r.toLinearMap) r.toLinearMap le_rfl le_rfl),
       fun y ↦ ⟨(LinearMap.ker r.toLinearMap).mkQ y.1, hr y⟩⟩
  have he_symm_cont : Continuous eLin.symm := by
    have hcomp : (eLin.symm : F → L ⧸ LinearMap.ker r.toLinearMap) =
        (LinearMap.ker r.toLinearMap).mkQ ∘ F.subtype := by
      ext y
      apply eLin.injective
      rw [eLin.apply_symm_apply]
      exact (hr y).symm
    rw [hcomp]
    exact (LinearMap.ker r.toLinearMap).continuous_mkQ.comp continuous_subtype_val
  let e : (L ⧸ LinearMap.ker r.toLinearMap) ≃L[𝕜] F :=
    { eLin with continuous_toFun := hq_cont, continuous_invFun := he_symm_cont }
  have _ : IsLFSpace 𝕜 (L ⧸ LinearMap.ker r.toLinearMap) :=
    IsLFSpace.quotient (LinearMap.ker r.toLinearMap) hker_closed
  have _ : IsLFSpace 𝕜 F := IsLFSpace.of_continuousLinearEquiv e
  exact ⟨hF_closed, (isLimitSubspace_iff_isLFSpace h hF_closed).mpr inferInstance⟩

/-- **Continuous projection detection (range)**: the range of any continuous linear projection
`P : L →L[𝕜] L` (`P.comp P = P`) on a strict LF-space `(L, f, ι)` is a closed limit subspace. -/
theorem isLimitSubspace_range_of_isIdempotent {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {P : L →L[𝕜] L} (hP : P.comp P = P) :
    IsClosed (LinearMap.range P.toLinearMap : Set L) ∧
      IsLimitSubspace 𝕜 ι (LinearMap.range P.toLinearMap) := by
  let r : L →L[𝕜] LinearMap.range P.toLinearMap :=
    P.codRestrict (LinearMap.range P.toLinearMap) fun x ↦ LinearMap.mem_range_self P.toLinearMap x
  refine isLimitSubspace_of_exists_retraction h r fun ⟨y, x, hx⟩ ↦ Subtype.ext ?_
  change P y = y
  rw [← hx]
  exact DFunLike.congr_fun hP x

/-- **Continuous projection detection (kernel)**: the kernel of any continuous linear projection
`P : L →L[𝕜] L` (`P.comp P = P`) on a strict LF-space `(L, f, ι)` is a closed limit subspace. -/
theorem isLimitSubspace_ker_of_isIdempotent {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {P : L →L[𝕜] L} (hP : P.comp P = P) :
    IsClosed (LinearMap.ker P.toLinearMap : Set L) ∧
      IsLimitSubspace 𝕜 ι (LinearMap.ker P.toLinearMap) := by
  have _ : IsTopologicalAddGroup L := h.2.2.1.isInductiveLimitTopology.isTopologicalAddGroup
  let Q : L →L[𝕜] L := ContinuousLinearMap.id 𝕜 L - P
  have hQ : Q.comp Q = Q := by
    ext x
    have hPx : P (P x) = P x := DFunLike.congr_fun hP x
    change (x - P x) - P (x - P x) = x - P x
    rw [map_sub, hPx, sub_self, sub_zero]
  have hker_eq : LinearMap.ker P.toLinearMap = LinearMap.range Q.toLinearMap := by
    ext x
    constructor
    · intro hx
      refine ⟨x, ?_⟩
      change x - P x = x
      rw [show P x = 0 from hx, sub_zero]
    · rintro ⟨y, rfl⟩
      change P (y - P y) = 0
      have hPy : P (P y) = P y := DFunLike.congr_fun hP y
      rw [map_sub, hPy, sub_self]
  rw [hker_eq]
  exact isLimitSubspace_range_of_isIdempotent h hQ

/-- **Finite-codimension detection**: every closed submodule `F` of finite codimension in a strict
LF-space `(L, f, ι)` is complemented and is a limit subspace. -/
theorem isLimitSubspace_of_finiteDimensional_quotient {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L}
    (hF_closed : IsClosed (F : Set L)) [FiniteDimensional 𝕜 (L ⧸ F)] :
    IsLimitSubspace 𝕜 ι F := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : IsTopologicalAddGroup L := h.2.2.1.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L := h.2.2.1.isInductiveLimitTopology.continuousSMul
  have _ : IsTopologicalAddGroup (L ⧸ F) := Submodule.isTopologicalAddGroup_quotient F
  have _ : ContinuousSMul 𝕜 (L ⧸ F) := ⟨by
    rw [← (IsOpenQuotientMap.id.prodMap F.isOpenQuotientMap_mkQ).continuous_comp_iff]
    exact continuous_quot_mk.comp continuous_smul⟩
  have _ : T3Space (L ⧸ F) := Submodule.t3_quotient_of_isClosed F
  obtain ⟨s, hs⟩ :=
    F.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr F.mkQ_surjective)
  let sCLM : (L ⧸ F) →L[𝕜] L := ⟨s, s.continuous_of_finiteDimensional⟩
  let qCLM : L →L[𝕜] (L ⧸ F) := ⟨F.mkQ, F.continuous_mkQ⟩
  let P : L →L[𝕜] L := ContinuousLinearMap.id 𝕜 L - sCLM.comp qCLM
  have hP_mem : ∀ x : L, P x ∈ F := fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change F.mkQ (x - s (F.mkQ x)) = 0
    rw [map_sub, show F.mkQ (s (F.mkQ x)) = F.mkQ x from DFunLike.congr_fun hs (F.mkQ x), sub_self]
  let r : L →L[𝕜] F := P.codRestrict F hP_mem
  refine (isLimitSubspace_of_exists_retraction h r fun ⟨x, hxF⟩ ↦ Subtype.ext ?_).2
  change x - s (F.mkQ x) = x
  have hx0 : F.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero F).mpr hxF
  rw [hx0, map_zero, sub_zero]

end LFAndTFAEDetection

end DetectionCore
