/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Strict LF-Spaces, Nuclearity of Scalar Products, and Countable-Dimensional Finest Spaces

This module develops strict inductive limits of Fréchet spaces (`LocallyConvex.IsStrictLFSpace`),
topological equivalence transfer of `IsFrechetSpace`, nuclearity of arbitrary Cartesian
products `ι → 𝕜`, nuclearity and strict LF structure of countable-dimensional vector spaces
equipped with `TauCeti.finestLocallyConvexTopology` (including `LocallyConvex.FinestSpace`), and
countable linear generation of locally constant compactly supported scalar functions on
second-countable Hausdorff spaces.

## Main declarations

- `LocallyConvex.IsStrictLFSpace`, `LocallyConvex.isStrictLFSpace_iff`: strict countable inductive
  limits of Fréchet spaces.
- `LocallyConvex.IsStrictLFSpace.locallyConvexSpace`,
  `LocallyConvex.IsStrictLFSpace.locallyConvexSpace_real`,
  `LocallyConvex.IsStrictLFSpace.polynormableSpace`,
  `LocallyConvex.IsStrictLFSpace.barrelledSpace`,
  `LocallyConvex.IsStrictLFSpace.bornologicalSpace`: structural topological vector space properties
  of strict LF-spaces.
- `LocallyConvex.IsStrictLFSpace.isClosed_step`: closedness of each defining step in the ambient
  space and closed embedding of consecutive step inclusions.
- `LocallyConvex.IsStrictLFSpace.of_isFrechetSpace`,
  `LocallyConvex.IsStrictLFSpace.of_continuousLinearEquiv`: every Fréchet space is a strict
  LF-space, and `LocallyConvex.IsStrictLFSpace` transfers along continuous linear equivalences.
- `IsFrechetSpace.of_continuousLinearEquiv`: continuous linear equivalence invariance of
  `IsFrechetSpace`.
- `IsNuclearSpace.pi_field`: nuclearity of arbitrary Cartesian products `ι → 𝕜` over `[RCLike 𝕜]`.
- `LocallyConvex.FinestLocallyConvexTopology.isNuclearSpace_of_countable_basis`,
  `LocallyConvex.FinestLocallyConvexTopology.isNuclearSpace_of_countable_span`,
  `LocallyConvex.FinestLocallyConvexTopology.isNuclearSpace_of_rank_le_aleph0`,
  `LocallyConvex.FinestLocallyConvexTopology.isStrictLFSpace_of_countable_span`,
  `LocallyConvex.FinestLocallyConvexTopology.isStrictLFSpace_of_rank_le_aleph0`: nuclearity and
  strict LF structure for countable-dimensional spaces with `TauCeti.finestLocallyConvexTopology`.
- `LocallyConvex.FinestSpace.isNuclearSpace_of_countable_span`,
  `LocallyConvex.FinestSpace.isStrictLFSpace_of_countable_span`: bundled helpers on
  `LocallyConvex.FinestSpace`.
- `LocallyConvex.locallyConstantCompactSupportSubmodule`,
  `LocallyConvex.mem_locallyConstantCompactSupportSubmodule_iff`,
  `TopologicalSpace.countable_setOf_isCompact_isOpen`,
  `LocallyConvex.exists_countable_span_locallyConstantCompactSupport`: locally constant compactly
  supported functions and their countable linear generation on second-countable Hausdorff spaces.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped BigOperators Cardinal ComplexOrder NNReal Pointwise

/-! ### Strict LF-spaces -/

namespace LocallyConvex

section StrictLFSpace

/-- A **strict LF-space** over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a Hausdorff uniform
topological vector space whose topology is the final locally convex topology of an increasing
sequence of Fréchet subspaces covering the space. -/
@[mk_iff]
class IsStrictLFSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [u : UniformSpace E] : Prop where
  /-- The uniformity on `E` is compatible with addition. -/
  isUniformAddGroup : IsUniformAddGroup E
  /-- Scalar multiplication by `𝕜` is jointly continuous. -/
  continuousSMul : ContinuousSMul 𝕜 E
  /-- `E` is Hausdorff. -/
  t2Space : T2Space E
  /-- There exists an increasing sequence of Fréchet subspaces covering `E` and inducing the
  topology as their final locally convex topology. -/
  exists_defining_sequence :
    ∃ S : ℕ → Submodule 𝕜 E,
      Monotone S ∧
      ⨆ n, S n = ⊤ ∧
      (∀ n, IsFrechetSpace 𝕜 (S n)) ∧
      u.toTopologicalSpace =
        TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ)

namespace IsStrictLFSpace

section Properties

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [u : UniformSpace E]

/-- Every strict LF-space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally convex over
$\mathbb{R}$. -/
theorem locallyConvexSpace_real (h : IsStrictLFSpace 𝕜 E) : LocallyConvexSpace ℝ E := by
  obtain ⟨S, -, -, -, ht⟩ := h.exists_defining_sequence
  have hloc : @LocallyConvexSpace ℝ E _ _ _ _
      (TauCeti.finalLocallyConvexTopology fun n ↦ (S n).subtype.restrictScalars ℝ) :=
    inferInstance
  change @LocallyConvexSpace ℝ E _ _ _ _ u.toTopologicalSpace
  rw [ht]
  exact hloc

/-- Every strict LF-space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally convex over
$\mathbb{K}$. -/
theorem locallyConvexSpace (h : IsStrictLFSpace 𝕜 E) : LocallyConvexSpace 𝕜 E := by
  have : ContinuousSMul 𝕜 E := h.continuousSMul
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace ℝ E := h.locallyConvexSpace_real
  exact LocallyConvexSpace.of_real

/-- Every strict LF-space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is polynormable over
$\mathbb{K}$. -/
theorem polynormableSpace (h : IsStrictLFSpace 𝕜 E) : PolynormableSpace 𝕜 E := by
  have : IsUniformAddGroup E := h.isUniformAddGroup
  have : IsTopologicalAddGroup E := inferInstance
  have : ContinuousSMul 𝕜 E := h.continuousSMul
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := h.locallyConvexSpace
  exact LocallyConvexSpace.toPolynormableSpace

/-- Every strict LF-space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is barrelled over
$\mathbb{K}$. -/
theorem barrelledSpace (h : IsStrictLFSpace 𝕜 E) : BarrelledSpace 𝕜 E := by
  obtain ⟨S, -, -, hF, ht⟩ := h.exists_defining_sequence
  have hbarS : ∀ n, @BarrelledSpace ℝ (S n) _ _ _
      (instUniformSpaceSubtype (p := fun x : E ↦ x ∈ S n)).toTopologicalSpace := fun n ↦ by
    have : IsFrechetSpace 𝕜 (S n) := hF n
    have : IsUniformAddGroup (S n) := (hF n).isUniformAddGroup
    have : IsTopologicalAddGroup (S n) := inferInstance
    have : ContinuousSMul 𝕜 (S n) := (hF n).polynormableSpace.continuousSMul
    have : ContinuousSMul ℝ (S n) := IsScalarTower.continuousSMul 𝕜
    have : BaireSpace (S n) := (hF n).baireSpace
    exact BaireSpace.instBarrelledSpace
  have htopS : ∀ n, @IsTopologicalAddGroup (S n)
      (instUniformSpaceSubtype (p := fun x : E ↦ x ∈ S n)).toTopologicalSpace _ := fun n ↦ by
    have : IsUniformAddGroup (S n) := (hF n).isUniformAddGroup
    exact inferInstance
  have hbarR : @BarrelledSpace ℝ E _ _ _ u.toTopologicalSpace := by
    have hfin := @TauCeti.FinalLocallyConvexTopology.barrelledSpace ℕ (fun n ↦ S n) E
      _ _ _ htopS hbarS _ _ (fun n ↦ (S n).subtype.restrictScalars ℝ)
    change @BarrelledSpace ℝ E _ _ _ u.toTopologicalSpace
    rw [ht]
    exact hfin
  refine ⟨fun p hp ↦ ?_⟩
  exact @Seminorm.continuous_of_lowerSemicontinuous ℝ E _ _ _ _ hbarR (p.restrictScalars ℝ) hp

/-- Every strict LF-space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is bornological over
$\mathbb{K}$. -/
theorem bornologicalSpace (h : IsStrictLFSpace 𝕜 E) : BornologicalSpace 𝕜 E := by
  obtain ⟨S, -, -, hF, ht⟩ := h.exists_defining_sequence
  have hbornS : ∀ n, @BornologicalSpace ℝ (S n) _ _ _
      (instUniformSpaceSubtype (p := fun x : E ↦ x ∈ S n)).toTopologicalSpace := fun n ↦ by
    have : IsFrechetSpace 𝕜 (S n) := hF n
    have : IsUniformAddGroup (S n) := (hF n).isUniformAddGroup
    have : IsTopologicalAddGroup (S n) := inferInstance
    have : ContinuousSMul 𝕜 (S n) := (hF n).polynormableSpace.continuousSMul
    have : ContinuousSMul ℝ (S n) := IsScalarTower.continuousSMul 𝕜
    have : FirstCountableTopology (S n) := (hF n).firstCountableTopology
    exact FirstCountableTopology.instBornologicalSpace
  have htopS : ∀ n, @IsTopologicalAddGroup (S n)
      (instUniformSpaceSubtype (p := fun x : E ↦ x ∈ S n)).toTopologicalSpace _ := fun n ↦ by
    have : IsUniformAddGroup (S n) := (hF n).isUniformAddGroup
    exact inferInstance
  have hbornR : @BornologicalSpace ℝ E _ _ _ u.toTopologicalSpace := by
    have hfin := @TauCeti.FinalLocallyConvexTopology.bornologicalSpace ℕ (fun n ↦ S n) E
      _ _ _ htopS hbornS _ _ (fun n ↦ (S n).subtype.restrictScalars ℝ)
    change @BornologicalSpace ℝ E _ _ _ u.toTopologicalSpace
    rw [ht]
    exact hfin
  have : ContinuousSMul 𝕜 E := h.continuousSMul
  refine ⟨fun p hp ↦ ?_⟩
  have hpR : (p.restrictScalars ℝ).IsBornivorous := fun B hB ↦
    hp B (hB.extend_scalars 𝕜)
  exact @Seminorm.continuous_of_isBornivorous ℝ E _ _ _ _ hbornR (p.restrictScalars ℝ) hpR

end Properties

section ClosedSteps

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [T2Space E]

/-- In a Hausdorff uniform space, every defining sequence `S : ℕ → Submodule 𝕜 E` of Fréchet
subspaces consists of closed subspaces, and every step inclusion `Submodule.inclusion (hS hmn)` is
a closed embedding. -/
theorem isClosed_step {S : ℕ → Submodule 𝕜 E} (hS : Monotone S)
    (hF : ∀ n, IsFrechetSpace 𝕜 (S n)) :
    (∀ n, IsClosed (S n : Set E)) ∧
      ∀ {m n : ℕ} (hmn : m ≤ n), Topology.IsClosedEmbedding (Submodule.inclusion (hS hmn)) := by
  have hclosed : ∀ n, IsClosed (S n : Set E) := fun n ↦ by
    have : CompleteSpace (S n) := (hF n).completeSpace
    have hcl := isUniformEmbedding_subtype_val (p := fun x : E ↦ x ∈ S n)
      |>.isClosedEmbedding.isClosed_range
    simpa [Subtype.range_coe] using hcl
  refine ⟨hclosed, fun {m n} hmn ↦ ?_⟩
  have hcl_pre : IsClosed (((S n).subtype : S n → E) ⁻¹' (S m : Set E)) :=
    (hclosed m).preimage continuous_subtype_val
  refine Topology.IsClosedEmbedding.inclusion (hS hmn) ?_
  simpa [Set.preimage] using hcl_pre

end ClosedSteps

end IsStrictLFSpace

end StrictLFSpace

end LocallyConvex

/-! ### Fréchet transfer and nuclearity of arbitrary scalar products -/

section FrechetAndPiNuclear

/-- Continuous linear equivalence invariance of `IsFrechetSpace`. -/
theorem IsFrechetSpace.of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] (hF : IsFrechetSpace 𝕜 F)
    (e : E ≃L[𝕜] F) : IsFrechetSpace 𝕜 E := by
  have : PolynormableSpace 𝕜 F := hF.polynormableSpace
  have : IsUniformAddGroup F := hF.isUniformAddGroup
  have : FirstCountableTopology F := hF.firstCountableTopology
  have : T2Space F := hF.t2Space
  have : CompleteSpace F := hF.completeSpace
  refine ⟨e.PolynormableSpace, inferInstance, e.toHomeomorph.isEmbedding.firstCountableTopology,
    T2Space.of_injective_continuous e.injective e.continuous, ?_⟩
  exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mpr
    ‹CompleteSpace F›

namespace LocallyConvex

/-- Every Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with compatible real
scalar action is a strict LF-space (with the constant defining sequence `n ↦ ⊤`). -/
theorem IsStrictLFSpace.of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [u : UniformSpace E] (hF : IsFrechetSpace 𝕜 E) :
    IsStrictLFSpace 𝕜 E where
  isUniformAddGroup := hF.isUniformAddGroup
  continuousSMul := hF.polynormableSpace.continuousSMul
  t2Space := hF.t2Space
  exists_defining_sequence := by
    let S : ℕ → Submodule 𝕜 E := fun _ ↦ ⊤
    have hS_frechet : ∀ n, IsFrechetSpace 𝕜 (S n) := fun _ ↦
      hF.submodule_of_isClosed isClosed_univ
    refine ⟨S, monotone_const, iSup_const, hS_frechet, ?_⟩
    have : IsUniformAddGroup E := hF.isUniformAddGroup
    have : IsTopologicalAddGroup E := inferInstance
    have : ContinuousSMul 𝕜 E := hF.polynormableSpace.continuousSMul
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace ℝ E := hF.locallyConvexSpace
    let s : E →L[ℝ] S 0 :=
      { toFun x := ⟨x, Submodule.mem_top⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_id.subtype_mk _ }
    exact (TauCeti.FinalLocallyConvexTopology.eq_of_rightInverse
      (fun n ↦ (S n).subtype.restrictScalars ℝ)
      (fun _ ↦ continuous_subtype_val) 0 s fun _ ↦ rfl).symm

/-- Transfer of `LocallyConvex.IsStrictLFSpace` along a continuous linear equivalence. -/
theorem IsStrictLFSpace.of_continuousLinearEquiv {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [uE : UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [uF : UniformSpace F] (hF : IsStrictLFSpace 𝕜 F) (e : E ≃L[𝕜] F) :
    IsStrictLFSpace 𝕜 E where
  isUniformAddGroup := inferInstance
  continuousSMul := inferInstance
  t2Space := by
    have : T2Space F := hF.t2Space
    exact T2Space.of_injective_continuous e.injective e.continuous
  exists_defining_sequence := by
    obtain ⟨SF, hSF_mono, hSF_sup, hSF_frechet, hSF_top⟩ := hF.exists_defining_sequence
    let SE : ℕ → Submodule 𝕜 E := fun n ↦ (SF n).comap e.toLinearMap
    have hSE_mono : Monotone SE := fun m n hmn ↦ Submodule.comap_mono (hSF_mono hmn)
    have hSE_sup : ⨆ n, SE n = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hxF : e x ∈ ⨆ n, SF n := hSF_sup ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed SF hSF_mono.directed_le).mp hxF
      exact Submodule.mem_iSup_of_mem n hn
    have hSE_frechet : ∀ n, IsFrechetSpace 𝕜 (SE n) := fun n ↦ by
      let en : SE n ≃L[𝕜] SF n :=
        { toFun x := ⟨e x.1, x.2⟩
          invFun y := ⟨e.symm y.1, by simp [SE]⟩
          left_inv x := by ext; simp
          right_inv y := by ext; simp
          map_add' x y := by ext; simp
          map_smul' c x := by ext; simp
          continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by simp [SE] }
      have : IsUniformAddGroup (SE n) :=
        IsUniformAddGroup.comap (SE n).subtype.toAddMonoidHom
      exact (hSF_frechet n).of_continuousLinearEquiv en
    refine ⟨SE, hSE_mono, hSE_sup, hSE_frechet, ?_⟩
    have ht_le : TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ) ≤
        uE.toTopologicalSpace := by
      have : IsTopologicalAddGroup E := inferInstance
      have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
      have : LocallyConvexSpace ℝ E := by
        have : ContinuousSMul ℝ F := by
          have : ContinuousSMul 𝕜 F := hF.continuousSMul
          exact IsScalarTower.continuousSMul 𝕜
        have : LocallyConvexSpace ℝ F := hF.locallyConvexSpace_real
        exact Topology.IsInducing.locallyConvexSpace (f := e.toLinearMap.restrictScalars ℝ)
          e.toHomeomorph.isInducing
      exact (TauCeti.FinalLocallyConvexTopology.le_iff
        (fun n ↦ (SE n).subtype.restrictScalars ℝ) uE.toTopologicalSpace).mpr fun _ ↦
        continuous_subtype_val
    have he_symm_cont : @Continuous F E uF.toTopologicalSpace
        (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ))
        (e.symm : F → E) := by
      have hcomp : @Continuous F E
          (TauCeti.finalLocallyConvexTopology (fun n ↦ (SF n).subtype.restrictScalars ℝ))
          (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ))
          (e.symm.toLinearMap.restrictScalars ℝ) := by
        rw [@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ (fun n ↦ SF n) F
          _ _ _ _ _ (fun n ↦ (SF n).subtype.restrictScalars ℝ) E _ _
          (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ))
          inferInstance inferInstance inferInstance
          ℝ _ _ _ _ _ _ (e.symm.toLinearMap.restrictScalars ℝ)]
        intro n
        have heq : ((e.symm.toLinearMap.restrictScalars ℝ) ∘
            ((SF n).subtype.restrictScalars ℝ)) =
            (fun x : SE n ↦ (x : E)) ∘
              (fun y : SF n ↦ (⟨e.symm y.1, by simp [SE]⟩ : SE n)) := rfl
        rw [heq]
        refine @Continuous.comp (SF n) (SE n) E _ _
          (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ)) _ _
          (TauCeti.FinalLocallyConvexTopology.continuous
            (fun m ↦ (SE m).subtype.restrictScalars ℝ) n)
          ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _)
      exact (congrArg (fun t ↦ @Continuous F E t
        (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ))
        (e.symm : F → E)) hSF_top).mpr hcomp
    have hle_t : uE.toTopologicalSpace ≤
        TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ) := by
      have hid : @Continuous E E uE.toTopologicalSpace
          (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ))
          (fun x ↦ e.symm (e x)) :=
        @Continuous.comp E F E uE.toTopologicalSpace uF.toTopologicalSpace
          (TauCeti.finalLocallyConvexTopology (fun n ↦ (SE n).subtype.restrictScalars ℝ)) _ _
          he_symm_cont e.continuous
      have hid' : (fun x : E ↦ e.symm (e x)) = id := funext e.symm_apply_apply
      rw [hid'] at hid
      exact (@continuous_id_iff_le E uE.toTopologicalSpace _).mp hid
    exact le_antisymm hle_t ht_le

end LocallyConvex

/-- Every arbitrary Cartesian product `ι → 𝕜` over `[RCLike 𝕜]` is a nuclear space. -/
theorem IsNuclearSpace.pi_field {𝕜 ι : Type*} [RCLike 𝕜] : IsNuclearSpace 𝕜 (ι → 𝕜) := by
  classical
  rw [isNuclearSpace_iff_exists_smul]
  intro p hp
  have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : ι ↦ 𝕜) fun _ ↦ norm_withSeminorms 𝕜 𝕜
  obtain ⟨s, C, -, hp_le⟩ := Seminorm.bound_of_continuous hpi p hp
  let qFam : ι → Seminorm 𝕜 (ι → 𝕜) := fun i ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj i)
  let sι : Finset ι := s.image Sigma.fst
  let q : Seminorm 𝕜 (ι → 𝕜) := sι.sup qFam
  have hsup_le : (s.sup (SeminormFamily.sigma fun i (_ : Unit) ↦ qFam i)) ≤ q := by
    refine Finset.sup_le fun k hk ↦ ?_
    exact Finset.le_sup (f := qFam) (Finset.mem_image_of_mem Sigma.fst hk)
  have hpq : p ≤ C • q :=
    hp_le.trans fun x ↦ mul_le_mul_of_nonneg_left (hsup_le x) C.coe_nonneg
  have hq_cont : Continuous q := by
    refine Seminorm.continuous_finsetSup fun i _ ↦ ?_
    exact continuous_norm.comp (continuous_apply i)
  refine ⟨q, hq_cont, C, hpq, ?_⟩
  let extMap : (sι → 𝕜) →ₗ[𝕜] (ι → 𝕜) :=
    { toFun y i := if hi : i ∈ sι then y ⟨i, hi⟩ else 0
      map_add' y₁ y₂ := by
        ext i
        by_cases hi : i ∈ sι
        · simp [hi]
        · simp [hi]
      map_smul' c y := by
        ext i
        by_cases hi : i ∈ sι
        · simp [hi]
        · simp [hi] }
  have hrange_eq : LinearMap.range (q.toLocalCompletion.comp extMap) =
      LinearMap.range q.toLocalCompletion := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨fun i ↦ x i.1, ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Seminorm.toLocalCompletion_eq_zero_iff]
    refine le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun i hi ↦ ?_) (apply_nonneg q _)
    simp [qFam, extMap, hi]
  have hrange_top : LinearMap.range q.toLocalCompletion = ⊤ := by
    rw [← hrange_eq]
    have hfin : FiniteDimensional 𝕜 (LinearMap.range (q.toLocalCompletion.comp extMap)) :=
      Module.Finite.range _
    have hclosed : IsClosed
        (LinearMap.range (q.toLocalCompletion.comp extMap) : Set q.LocalCompletion) :=
      Submodule.isClosed_of_finiteDimensional _
    have hdense : Dense
        (LinearMap.range (q.toLocalCompletion.comp extMap) : Set q.LocalCompletion) := by
      rw [hrange_eq]
      exact q.denseRange_toLocalCompletion
    have hset : (LinearMap.range (q.toLocalCompletion.comp extMap) : Set q.LocalCompletion) =
        Set.univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    exact Submodule.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      change z ∈ (LinearMap.range (q.toLocalCompletion.comp extMap) : Set q.LocalCompletion)
      rw [hset]
      trivial⟩
  have : FiniteDimensional 𝕜 q.LocalCompletion :=
    Module.Finite.of_surjective (q.toLocalCompletion.comp extMap)
      (LinearMap.range_eq_top.mp (hrange_eq.trans hrange_top))
  have hid : ContinuousLinearMap.id 𝕜 q.LocalCompletion ∈
      TauCeti.nuclearOperators 𝕜 q.LocalCompletion q.LocalCompletion :=
    TauCeti.id_mem_nuclearOperators_of_finiteDimensional
  have hfac : Seminorm.localLinking hpq =
      (Seminorm.localLinking hpq).comp (ContinuousLinearMap.id 𝕜 q.LocalCompletion) := by
    ext z; rfl
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _ hid

end FrechetAndPiNuclear

/-! ### Nuclearity and strict LF structure of countable-dimensional finest spaces -/

namespace LocallyConvex.FinestLocallyConvexTopology

section CountableFinest

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- Every vector space of countable algebraic dimension equipped with
`TauCeti.finestLocallyConvexTopology` is nuclear. -/
theorem isNuclearSpace_of_countable_basis [t : TopologicalSpace E]
    (ht : t = TauCeti.finestLocallyConvexTopology E) {ι : Type*} [Countable ι]
    (b : Module.Basis ι 𝕜 E) : IsNuclearSpace 𝕜 E := by
  classical
  rw [isNuclearSpace_iff]
  intro p _
  obtain ⟨φ, hφ_inj⟩ := Countable.exists_injective_nat ι
  let w : ι → ℝ≥0 := fun i ↦ ⟨p (b i), apply_nonneg p (b i)⟩
  let w' : ι → ℝ≥0 := fun i ↦ (2 : ℝ≥0) ^ (φ i + 1) * (w i + 1)
  let q : Seminorm 𝕜 E := Seminorm.weightedL1 b w'
  have hq_cont : Continuous q := by
    rw [ht]
    exact continuous_seminorm q
  have hw_le : w ≤ w' := fun i ↦ by
    have hpow : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (φ i + 1) := one_le_pow₀ (by norm_num)
    calc w i ≤ w i + 1 := le_self_add
      _ = 1 * (w i + 1) := (one_mul _).symm
      _ ≤ (2 : ℝ≥0) ^ (φ i + 1) * (w i + 1) := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hpq : p ≤ q := (Seminorm.le_weightedL1 b p).trans (Seminorm.weightedL1_mono b hw_le)
  refine ⟨q, hq_cont, hpq, ?_⟩
  let f : ℕ → StrongDual 𝕜 q.LocalCompletion := fun n ↦
    if h : ∃ i : ι, φ i = n then
      let i := h.choose
      q.localCompletionLift (((w' i : ℝ) : 𝕜) • b.coord i) 1 fun x ↦ by
        rw [one_mul, LinearMap.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (w' i).coe_nonneg]
        exact Seminorm.mul_norm_repr_le_weightedL1 b w' x i
    else 0
  let y : ℕ → p.LocalCompletion := fun n ↦
    if h : ∃ i : ι, φ i = n then
      let i := h.choose
      ((w' i : ℝ)⁻¹ : 𝕜) • p.toLocalCompletion (b i)
    else 0
  have hf_norm : ∀ n, ‖f n‖ ≤ 1 := fun n ↦ by
    by_cases h : ∃ i : ι, φ i = n
    · simp only [f, h, ↓reduceDIte]
      exact q.norm_localCompletionLift_le _ 1 zero_le_one _
    · simp [f, h]
  have hy_norm : ∀ n, ‖y n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    by_cases h : ∃ i : ι, φ i = n
    · simp only [y, h, ↓reduceDIte]
      let i := h.choose
      have hi_eq : φ i = n := h.choose_spec
      have hw'_pos : (0 : ℝ) < w' i := by
        change (0 : ℝ) < (2 : ℝ) ^ (φ i + 1) * (p (b i) + 1)
        have : 0 ≤ p (b i) := apply_nonneg p (b i)
        positivity
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (w' i).coe_nonneg,
        Seminorm.norm_toLocalCompletion]
      change (w' i : ℝ)⁻¹ * p (b i) ≤ (1 / 2 : ℝ) ^ (n + 1)
      have hden : (w' i : ℝ) = (2 : ℝ) ^ (n + 1) * (p (b i) + 1) := by
        simp only [w', w, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, hi_eq]
        rfl
      rw [hden, mul_inv, ← inv_pow, one_div]
      calc ((2 : ℝ)⁻¹ ^ (n + 1) * (p (b i) + 1)⁻¹) * p (b i)
          = (2 : ℝ)⁻¹ ^ (n + 1) * (p (b i) / (p (b i) + 1)) := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 := by
            gcongr
            rw [div_le_one (by linarith [apply_nonneg p (b i)])]
            linarith
        _ = (2 : ℝ)⁻¹ ^ (n + 1) := mul_one _
    · simp only [y, h, ↓reduceDIte, norm_zero]
      positivity
  have hfy_sum : Summable (fun n ↦ ‖f n‖ * ‖y n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ ?_) (summable_geometric_two' (1 : ℝ))
    calc ‖f n‖ * ‖y n‖ ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul (hf_norm n) (hy_norm n) (norm_nonneg _) zero_le_one
      _ = 1 / 2 / 2 ^ n := by rw [one_mul, one_div, inv_pow, pow_succ']; ring
  let u : ℕ → q.LocalCompletion →L[𝕜] p.LocalCompletion := fun n ↦ (f n).smulRight (y n)
  have hu_sum : Summable u := by
    refine Summable.of_norm_bounded hfy_sum fun n ↦ ?_
    exact ((f n).norm_smulRight_apply (y n)).le
  let T : q.LocalCompletion →L[𝕜] p.LocalCompletion := ∑' n, u n
  have hT_hasSum : ∀ z, HasSum (fun n ↦ f n z • y n) (T z) := fun z ↦ by
    simpa [u, T] using (ContinuousLinearMap.apply 𝕜 p.LocalCompletion z).hasSum hu_sum.hasSum
  have hT_eq : T = Seminorm.localLinkingOfLe hpq := by
    ext z
    induction z using q.localCompletionInduction with
    | hclosed => exact isClosed_eq T.continuous (Seminorm.localLinkingOfLe hpq).continuous
    | ih x =>
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      have hterm : ∀ n, f n (q.toLocalCompletion x) • y n =
          if h : ∃ i : ι, φ i = n then b.repr x h.choose • p.toLocalCompletion (b h.choose)
          else 0 := fun n ↦ by
        by_cases h : ∃ i : ι, φ i = n
        · simp only [f, y, h, ↓reduceDIte, Seminorm.localCompletionLift_apply_toLocalCompletion,
            LinearMap.smul_apply, smul_eq_mul, b.coord_apply]
          have hpos : (0 : ℝ) < w' h.choose := by
            change (0 : ℝ) < (2 : ℝ) ^ (φ h.choose + 1) * (p (b h.choose) + 1)
            have : 0 ≤ p (b h.choose) := apply_nonneg p (b h.choose)
            positivity
          rw [smul_smul, mul_assoc, mul_comm (b.repr x h.choose), ← mul_assoc,
            mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hpos.ne'), one_mul]
        · simp [f, y, h]
      let N : ℕ := (b.repr x).support.sup φ + 1
      have hvanish : ∀ n ≥ N, f n (q.toLocalCompletion x) • y n = 0 := fun n hn ↦ by
        rw [hterm n]
        split_ifs with h
        · have hnot : h.choose ∉ (b.repr x).support := fun hmem ↦ by
            have hle : φ h.choose ≤ (b.repr x).support.sup φ := Finset.le_sup hmem
            omega
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
        · rfl
      have hfin_sum : ∑ n ∈ Finset.range N, f n (q.toLocalCompletion x) • y n =
          p.toLocalCompletion x := by
        have hpart : ∑ n ∈ Finset.range N, f n (q.toLocalCompletion x) • y n =
            ∑ i ∈ (b.repr x).support, b.repr x i • p.toLocalCompletion (b i) := by
          simp_rw [hterm]
          let g : ι → p.LocalCompletion := fun i ↦ b.repr x i • p.toLocalCompletion (b i)
          have hchoose : ∀ i : ι, ∀ h : ∃ j : ι, φ j = φ i, h.choose = i := fun i h ↦
            hφ_inj h.choose_spec
          have hsum_img : ∑ n ∈ (b.repr x).support.image φ,
              (if h : ∃ i : ι, φ i = n then g h.choose else 0) =
              ∑ i ∈ (b.repr x).support, g i := by
            rw [Finset.sum_image (fun a _ c _ h ↦ hφ_inj h)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hex : ∃ j : ι, φ j = φ i := ⟨i, rfl⟩
            simp [hex, hchoose i hex]
          rw [← hsum_img]
          refine (Finset.sum_subset ?_ ?_).symm
          · intro n hn
            rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
          · intro n _ hn_not
            split_ifs with h
            · have hnot : h.choose ∉ (b.repr x).support := fun hmem ↦
                hn_not (Finset.mem_image.mpr ⟨h.choose, hmem, h.choose_spec⟩)
              simp [Finsupp.notMem_support_iff.mp hnot]
            · rfl
        rw [hpart]
        conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
          map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      have hx_hasSum : HasSum (fun n ↦ f n (q.toLocalCompletion x) • y n)
          (p.toLocalCompletion x) := by
        have hnorm_sum : Summable (fun n ↦ ‖f n (q.toLocalCompletion x) • y n‖) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (hfy_sum.mul_right ‖q.toLocalCompletion x‖)
          calc ‖f n (q.toLocalCompletion x) • y n‖
              = ‖f n (q.toLocalCompletion x)‖ * ‖y n‖ := norm_smul _ _
            _ ≤ (‖f n‖ * ‖q.toLocalCompletion x‖) * ‖y n‖ :=
                mul_le_mul_of_nonneg_right ((f n).le_opNorm _) (norm_nonneg _)
            _ = (‖f n‖ * ‖y n‖) * ‖q.toLocalCompletion x‖ := by ring
        rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with K hK
        rw [← hfin_sum, ← Finset.sum_subset (Finset.range_mono hK) fun n _ hn ↦
          hvanish n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))]
      exact (hT_hasSum (q.toLocalCompletion x)).unique hx_hasSum
  rw [← hT_eq]
  exact TauCeti.mem_nuclearOperators_iff_exists_hasSum.mpr ⟨f, y, hfy_sum, hT_hasSum⟩

/-- Every countably linearly generated vector space equipped with
`TauCeti.finestLocallyConvexTopology` is nuclear. -/
theorem isNuclearSpace_of_countable_span [t : TopologicalSpace E]
    (ht : t = TauCeti.finestLocallyConvexTopology E)
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) : IsNuclearSpace 𝕜 E := by
  have : Countable (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
    (Submodule.exists_countable_span_iff_countable_basisIndex (𝕜 := 𝕜)).mp hcnt
  exact isNuclearSpace_of_countable_basis ht (Module.Basis.ofVectorSpace 𝕜 E)

/-- Every vector space of rank at most $\aleph_0$ equipped with
`TauCeti.finestLocallyConvexTopology` is nuclear. -/
theorem isNuclearSpace_of_rank_le_aleph0 [t : TopologicalSpace E]
    (ht : t = TauCeti.finestLocallyConvexTopology E) (hrank : Module.rank 𝕜 E ≤ ℵ₀) :
    IsNuclearSpace 𝕜 E :=
  isNuclearSpace_of_countable_span ht (Submodule.exists_countable_span_iff_rank_le_aleph0.mpr hrank)

/-- Every countably linearly generated vector space equipped with a compatible group uniformity
inducing `TauCeti.finestLocallyConvexTopology` is a strict LF-space. -/
theorem isStrictLFSpace_of_countable_span [u : UniformSpace E] [IsUniformAddGroup E]
    (ht : u.toTopologicalSpace = TauCeti.finestLocallyConvexTopology E)
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    LocallyConvex.IsStrictLFSpace 𝕜 E := by
  have hsmul : ContinuousSMul 𝕜 E := by
    rw [ht]
    exact continuousSMul
  have ht2 : T2Space E := t2Space ht
  refine ⟨inferInstance, hsmul, ht2, ?_⟩
  obtain ⟨S, hS_mono, hS_fin, hS_sup⟩ :=
    (Submodule.exists_countable_span_iff_exists_monotone_finiteDimensional
      (𝕜 := 𝕜) (E := E)).mp hcnt
  have hS_frechet : ∀ n, IsFrechetSpace 𝕜 (S n) := fun n ↦ by
    have : FiniteDimensional 𝕜 (S n) := hS_fin n
    have : IsUniformAddGroup (S n) := IsUniformAddGroup.comap (S n).subtype.toAddMonoidHom
    have : ContinuousSMul 𝕜 (S n) := inferInstance
    have : T2Space (S n) := inferInstance
    let b := Module.finBasis 𝕜 (S n)
    let e : S n ≃L[𝕜] (Fin (Module.finrank 𝕜 (S n)) → 𝕜) :=
      b.equivFun.toContinuousLinearEquiv
    have hF_pi : IsFrechetSpace 𝕜 (Fin (Module.finrank 𝕜 (S n)) → 𝕜) :=
      IsFrechetSpace.pi (𝕜 := 𝕜) (E := fun _ : Fin (Module.finrank 𝕜 (S n)) ↦ 𝕜)
        (hE := fun _ ↦ IsFrechetSpace.of_normed)
    exact hF_pi.of_continuousLinearEquiv e
  refine ⟨S, hS_mono, hS_sup, hS_frechet, ?_⟩
  have hle_finest : u.toTopologicalSpace ≤
      TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ) := by
    rw [ht]
    exact TauCeti.FinestLocallyConvexTopology.le _
  have hfinest_le :
      TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ) ≤
        u.toTopologicalSpace := by
    have : IsTopologicalAddGroup E := inferInstance
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace ℝ E := by
      rw [ht]
      exact locallyConvexSpace
    exact (TauCeti.FinalLocallyConvexTopology.le_iff
      (fun n ↦ (S n).subtype.restrictScalars ℝ) u.toTopologicalSpace).mpr fun _ ↦
      continuous_subtype_val
  exact le_antisymm hle_finest hfinest_le

/-- Every vector space of rank at most $\aleph_0$ equipped with a compatible group uniformity
inducing `TauCeti.finestLocallyConvexTopology` is a strict LF-space. -/
theorem isStrictLFSpace_of_rank_le_aleph0 [u : UniformSpace E] [IsUniformAddGroup E]
    (ht : u.toTopologicalSpace = TauCeti.finestLocallyConvexTopology E)
    (hrank : Module.rank 𝕜 E ≤ ℵ₀) : LocallyConvex.IsStrictLFSpace 𝕜 E :=
  isStrictLFSpace_of_countable_span ht
    (Submodule.exists_countable_span_iff_rank_le_aleph0.mpr hrank)

end CountableFinest

end LocallyConvex.FinestLocallyConvexTopology

namespace LocallyConvex.FinestSpace

section CountableFinestSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- If `E` is countably $\mathbb{K}$-linearly generated, then `LocallyConvex.FinestSpace E` is a
nuclear space. -/
theorem isNuclearSpace_of_countable_span
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    IsNuclearSpace 𝕜 (FinestSpace E) := by
  obtain ⟨s, hs_cnt, hs_span⟩ := hcnt
  refine LocallyConvex.FinestLocallyConvexTopology.isNuclearSpace_of_countable_span rfl
    ⟨(FinestSpace.equiv E 𝕜).symm '' s, hs_cnt.image _, ?_⟩
  change Submodule.span 𝕜 ((FinestSpace.equiv E 𝕜).symm.toLinearMap '' s) = ⊤
  rw [← Submodule.map_span, hs_span, Submodule.map_top, LinearEquiv.range]

/-- If `E` is countably $\mathbb{K}$-linearly generated, then `LocallyConvex.FinestSpace E` is a
strict LF-space. -/
theorem isStrictLFSpace_of_countable_span
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    IsStrictLFSpace 𝕜 (FinestSpace E) := by
  obtain ⟨s, hs_cnt, hs_span⟩ := hcnt
  refine LocallyConvex.FinestLocallyConvexTopology.isStrictLFSpace_of_countable_span rfl
    ⟨(FinestSpace.equiv E 𝕜).symm '' s, hs_cnt.image _, ?_⟩
  change Submodule.span 𝕜 ((FinestSpace.equiv E 𝕜).symm.toLinearMap '' s) = ⊤
  rw [← Submodule.map_span, hs_span, Submodule.map_top, LinearEquiv.range]

end CountableFinestSpace

end LocallyConvex.FinestSpace

/-! ### Locally constant compactly supported function spaces -/

section LocallyConstantCompactSupport

namespace TopologicalSpace

/-- In a second-countable topological space, the collection of compact open subsets is countable. -/
theorem countable_setOf_isCompact_isOpen {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] :
    {K : Set X | IsCompact K ∧ IsOpen K}.Countable := by
  let b := TopologicalSpace.countableBasis X
  have hb_basis : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isBasis_countableBasis X
  have : Countable b := (TopologicalSpace.countable_countableBasis X).to_subtype
  have hrange : {K : Set X | IsCompact K ∧ IsOpen K} ⊆
      Set.range (fun s : Finset b ↦ (s : Set b).sUnion) := by
    intro K ⟨hKc, hKo⟩
    obtain ⟨s, hs⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open b hb_basis K hKc hKo
    exact ⟨s, hs.symm⟩
  exact (Set.countable_range _).mono hrange

end TopologicalSpace

namespace LocallyConvex

/-- The $\mathbb{K}$-submodule of functions `f : X → 𝕜` that are locally constant and have compact
support. -/
def locallyConstantCompactSupportSubmodule (𝕜 X : Type*) [Semiring 𝕜] [TopologicalSpace X] :
    Submodule 𝕜 (X → 𝕜) where
  carrier := {f : X → 𝕜 | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.comp₂ hg.1 (· + ·), hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

@[simp, grind =]
theorem mem_locallyConstantCompactSupportSubmodule_iff {𝕜 X : Type*} [Semiring 𝕜]
    [TopologicalSpace X] {f : X → 𝕜} :
    f ∈ locallyConstantCompactSupportSubmodule 𝕜 X ↔
      IsLocallyConstant f ∧ HasCompactSupport f :=
  Iff.rfl

/-- On a second-countable Hausdorff space `X`, the $\mathbb{K}$-vector space of locally constant
compactly supported functions `X → 𝕜` is countably linearly generated. -/
theorem exists_countable_span_locallyConstantCompactSupport {𝕜 X : Type*} [DivisionRing 𝕜]
    [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] :
    ∃ s : Set (locallyConstantCompactSupportSubmodule 𝕜 X),
      s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  classical
  let Kset : Set (Set X) := {K : Set X | IsCompact K ∧ IsOpen K}
  have hKset_cnt : Kset.Countable := TopologicalSpace.countable_setOf_isCompact_isOpen
  let ind : Kset → locallyConstantCompactSupportSubmodule 𝕜 X := fun K ↦
    ⟨Set.indicator K.1 (1 : X → 𝕜), by
      have hK_closed : IsClosed K.1 := K.2.1.isClosed
      have hK_clopen : IsClopen K.1 := ⟨hK_closed, K.2.2⟩
      refine ⟨?_, HasCompactSupport.intro' K.2.1 hK_closed fun _ hx ↦
        Set.indicator_of_notMem hx _⟩
      exact (LocallyConstant.charFn 𝕜 hK_clopen).isLocallyConstant⟩
  refine ⟨Set.range ind, ?_, ?_⟩
  · have : Countable Kset := hKset_cnt.to_subtype
    exact Set.countable_range ind
  · rw [eq_top_iff]
    rintro ⟨f, hf_loc, hf_supp⟩ _
    have htsupp_comp : IsCompact (tsupport f) := hf_supp
    have hvals_fin : (f '' tsupport f).Finite := by
      have : CompactSpace (tsupport f) := isCompact_iff_compactSpace.mp htsupp_comp
      have hloc_sub : IsLocallyConstant (fun x : tsupport f ↦ f x.1) :=
        hf_loc.comp_continuous (continuous_subtype_val)
      have hrange_fin : (Set.range (fun x : tsupport f ↦ f x.1)).Finite :=
        hloc_sub.range_finite
      simpa [Set.image_eq_range] using hrange_fin
    let vals : Finset 𝕜 := (hvals_fin.toFinset).filter (· ≠ 0)
    have hfiber_mem : ∀ c : 𝕜, c ≠ 0 → f ⁻¹' {c} ∈ Kset := fun c hc ↦ by
      have hclopen : IsClopen (f ⁻¹' {c}) := hf_loc.isClopen_fiber c
      have hsub : f ⁻¹' {c} ⊆ tsupport f := fun x hx ↦
        subset_tsupport f (by
          change f x ≠ 0
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
          rwa [hx])
      exact ⟨htsupp_comp.of_isClosed_subset hclopen.1 hsub, hclopen.2⟩
    have hf_eq : (⟨f, hf_loc, hf_supp⟩ : locallyConstantCompactSupportSubmodule 𝕜 X) =
        ∑ c ∈ vals.attach,
          c.1 • ind ⟨f ⁻¹' {c.1}, hfiber_mem c.1 (Finset.mem_filter.mp c.2).2⟩ := by
      ext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ind, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
      by_cases hx0 : f x = 0
      · rw [hx0]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hc0 : c.1 ≠ 0 := (Finset.mem_filter.mp c.2).2
        simp [Set.mem_preimage, Set.mem_singleton_iff, hx0, hc0.symm]
      · have hx_mem : f x ∈ vals := by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨⟨x, subset_tsupport f hx0, rfl⟩, hx0⟩
        rw [Finset.sum_eq_single ⟨f x, hx_mem⟩]
        · simp
        · intro c _ hne
          have hcne : c.1 ≠ f x := fun h ↦ hne (Subtype.ext h)
          simp [Set.mem_preimage, Set.mem_singleton_iff, hcne.symm]
        · intro hnot; exact absurd (Finset.mem_attach vals ⟨f x, hx_mem⟩) hnot
    rw [hf_eq]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ c.1 (Submodule.subset_span ?_)
    exact ⟨⟨f ⁻¹' {c.1}, hfiber_mem c.1 (Finset.mem_filter.mp c.2).2⟩, rfl⟩

end LocallyConvex

end LocallyConstantCompactSupport
