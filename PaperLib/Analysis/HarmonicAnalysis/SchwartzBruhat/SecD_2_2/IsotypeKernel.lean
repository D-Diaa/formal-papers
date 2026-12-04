/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.KernelTheorem
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.SchwartzBruhatModulated

import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Coarsening, Twisted Completions, and Kernel Theorems for Modulated Isotypes

Specialized coarsening theorems for `SchwartzBruhatSpace M τ hτ` (Lemma D.2.2.1(1)–(4), Lemma
D.2.2.2, and Corollary D.2.2.3(1)–(2)), including twisted subspace-topology embeddings and uniform
completion identifications under dense equivariant continuous linear injections, together with
nuclearity, Schwartz structure, completed projective tensor products, and the bilinear kernel
theorem on `G^1`-isotype coinvariants and covariant bilinear forms for `ℝ_{>0}`-modulated groups.

## Main declarations

* `SchwartzBruhat.twistedInvariantsToCoinvariants`,
  `SchwartzBruhat.isUniformInducing_twistedInvariantsToCoinvariants`,
  `SchwartzBruhat.isEmbedding_twistedInvariantsToCoinvariants`,
  `SchwartzBruhat.isDenseEmbedding_twistedInvariantsToCoinvariants`,
  `SchwartzBruhat.twistedCompletionEquivCoinvariants`,
  `SchwartzBruhat.subspaceEquivToCoinvariants`,
  `SchwartzBruhat.isEmbedding_subspaceEquivToCoinvariants`,
  `SchwartzBruhat.completionEquivCoinvariantsOfSubspaceEquiv`: `Mχ`-twisted subspace-topology
  embeddings and uniform completion identifications with `isotypeCoinvariants`.
* `SchwartzBruhat.schwartzBruhat_comap_ker_isotypeAverageOp`,
  `SchwartzBruhat.schwartzBruhat_inducedCoinvariantsMap_injective`,
  `SchwartzBruhat.schwartzBruhat_inducedInvariantsMap_injective`,
  `SchwartzBruhat.schwartzBruhat_comap_isotypeInvariants`,
  `SchwartzBruhat.schwartzBruhat_denseRange_inducedCoinvariantsMap`,
  `SchwartzBruhat.schwartzBruhat_autExtend_diagram_S`,
  `SchwartzBruhat.schwartzBruhat_autExtend_diagram_E`: Lemma D.2.2.1(1)–(4) specialized to
  `SchwartzBruhatSpace M τ hτ`.
* `SchwartzBruhat.schwartzModuleRangeSubspaceToCoinvariants`,
  `SchwartzBruhat.isEmbedding_schwartzModuleRangeSubspaceToCoinvariants`,
  `SchwartzBruhat.schwartzModuleRangeCompletionEquivCoinvariants`,
  `SchwartzBruhat.schwartzPosRealSubspaceToCoinvariants`,
  `SchwartzBruhat.isEmbedding_schwartzPosRealSubspaceToCoinvariants`,
  `SchwartzBruhat.schwartzPosRealCompletionEquivCoinvariants`: Lemma D.2.2.2 and Corollary
  D.2.2.3(1)–(2) topological embeddings and completion identifications under `Mχ`-coarsening.
* `SchwartzBruhat.isotypeInvariants_isNuclearSpace`,
  `SchwartzBruhat.isotypeCoinvariants_isNuclearSpace`,
  `SchwartzBruhat.isotypeCoinvariants_isSchwartzSpace`,
  `SchwartzBruhat.completedProjectiveTensorEquivCoinvariants`,
  `SchwartzBruhat.existsUnique_kernel_of_continuous_bilinear_coinvariants`,
  `SchwartzBruhat.existsUnique_kernel_of_continuous_bilinear_schwartzBruhat_isotype`: nuclearity,
  Schwartz structure, completed projective tensor products, and the bilinear kernel theorem for
  `ℝ_{>0}`-modulated `G^1`-isotypes.

## Source correspondence

* Section D.2.2 (Lemma D.2.2.1, Lemma D.2.2.2, Corollary D.2.2.3, and Section D.2.2.1 Kernel
  Theorem on `G^1`-isotypes).
-/

@[expose] public section

open Filter LocallyConvex MeasureTheory Set Topology
open scoped NNReal TensorProduct Uniformity

namespace SchwartzBruhat

/-! ### Section 1: Twisted completion identification for equivariant coarsenings -/

section TwistedCompletionIdentificationBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [ContinuousConstSMul ℂ S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (ρE : ContLinAction G E)
  (hρEs : ρE.IsStronglyContinuous) (hρEu : ρE.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
  (i : S →L[ℂ] E) (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x))
  (ω : PontryaginDual M.unitSubgroup) (Mχ : S ≃L[ℂ] S)
  (hmap : (isotypeInvariants M ρS 1).map Mχ.toLinearMap = isotypeInvariants M ρS ω)
  (hM_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) Mχ)
  (hM_inv_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) Mχ.symm)

include hi_eq hmap hM_cont hM_inv_cont in
/-- `Mχ`-twisted map
`InducedSubspace i (isotypeInvariants M ρS 1) →L[ℂ] isotypeCoinvariants M ρE hρEs hρEu ω`. -/
noncomputable def twistedInvariantsToCoinvariants :
    InducedSubspace i (isotypeInvariants M ρS 1) →L[ℂ] isotypeCoinvariants M ρE hρEs hρEu ω :=
  (inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω).comp
    (InducedSubspace.twistEquiv i (isotypeInvariants M ρS 1) (isotypeInvariants M ρS ω) Mχ hmap
      hM_cont hM_inv_cont).toContinuousLinearMap

/-- Explicit quotient formula for `twistedInvariantsToCoinvariants`. -/
@[simp] theorem twistedInvariantsToCoinvariants_apply
    (x : InducedSubspace i (isotypeInvariants M ρS 1)) :
    twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont hM_inv_cont x =
      Submodule.Quotient.mk (i (Mχ x.toSubtype.1)) := by
  change inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω _ = _
  rw [inducedInvariantsToCoinvariants_apply]; rfl

/-- `twistedInvariantsToCoinvariants` is uniformly inducing with respect to
`IsTopologicalAddGroup.rightUniformSpace` on `isotypeCoinvariants`. -/
theorem isUniformInducing_twistedInvariantsToCoinvariants :
    @IsUniformInducing _ _ inferInstance (IsTopologicalAddGroup.rightUniformSpace _)
      (twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
        hM_inv_cont) := by
  let _ : UniformSpace (isotypeCoinvariants M ρE hρEs hρEu ω) :=
    IsTopologicalAddGroup.rightUniformSpace _
  exact (isUniformInducing_inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω).comp
    (InducedSubspace.twistEquiv i _ _ Mχ hmap hM_cont
      hM_inv_cont).isUniformEmbedding.isUniformInducing

/-- When `i` is injective, `twistedInvariantsToCoinvariants` is a topological embedding. -/
theorem isEmbedding_twistedInvariantsToCoinvariants (hi_inj : Function.Injective i) :
    Topology.IsEmbedding
      (twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont hM_inv_cont) :=
  (isEmbedding_inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω hi_inj).comp
    (InducedSubspace.twistEquiv i _ _ Mχ hmap hM_cont hM_inv_cont).toHomeomorph.isEmbedding

include hi_eq hmap hM_cont hM_inv_cont in
/-- Pulled-back `Mχ`-twisted map into `isotypeCoinvariants ... ω` from an equivalence
`e : A ≃L[ℂ] isotypeInvariants M ρS 1` equipped with the `E`-subspace topology. -/
noncomputable def subspaceEquivToCoinvariants
    {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (e : A ≃L[ℂ] isotypeInvariants M ρS 1) :
    InducedSubspace (i.comp ((isotypeInvariants M ρS 1).subtypeL.comp e.toContinuousLinearMap))
        (⊤ : Submodule ℂ A) →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω :=
  (twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont hM_inv_cont).comp
    (InducedSubspace.congrCLM i (isotypeInvariants M ρS 1) e).toContinuousLinearMap

/-- Evaluation formula for `subspaceEquivToCoinvariants`. -/
@[simp] theorem subspaceEquivToCoinvariants_apply
    {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (e : A ≃L[ℂ] isotypeInvariants M ρS 1)
    (a : InducedSubspace
      (i.comp ((isotypeInvariants M ρS 1).subtypeL.comp e.toContinuousLinearMap))
      (⊤ : Submodule ℂ A)) :
    subspaceEquivToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont hM_inv_cont e a =
      Submodule.Quotient.mk (i (Mχ (e a.toSubtype.1).1)) := by
  unfold subspaceEquivToCoinvariants
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    twistedInvariantsToCoinvariants_apply]
  rfl

/-- When `i` is injective, `subspaceEquivToCoinvariants` is a topological embedding (without
requiring `DenseRange i`). -/
theorem isEmbedding_subspaceEquivToCoinvariants
    {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (e : A ≃L[ℂ] isotypeInvariants M ρS 1) (hi_inj : Function.Injective i) :
    Topology.IsEmbedding
      (subspaceEquivToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont hM_inv_cont e) :=
  (isEmbedding_twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
    hM_inv_cont hi_inj).comp
    (InducedSubspace.congrCLM i (isotypeInvariants M ρS 1) e).toHomeomorph.isEmbedding

end TwistedCompletionIdentificationBasic

section TwistedCompletionIdentificationDense

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
  [UniformSpace S] [IsUniformAddGroup S] [ContinuousSMul ℂ S] [LocallyConvexSpace ℝ S]
  [T2Space S] [CompleteSpace S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (hρSs : ρS.IsStronglyContinuous)
  (hρSu : ρS.IsUniformlyContinuousOn (M.unitSubgroup : Set G)) (ρE : ContLinAction G E)
  (hρEs : ρE.IsStronglyContinuous) (hρEu : ρE.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
  (i : S →L[ℂ] E) (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x))
  (ω : PontryaginDual M.unitSubgroup) (Mχ : S ≃L[ℂ] S)
  (hmap : (isotypeInvariants M ρS 1).map Mχ.toLinearMap = isotypeInvariants M ρS ω)
  (hM_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) Mχ)
  (hM_inv_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) Mχ.symm)

include hρSs hρSu in
/-- When `i` has dense range, `twistedInvariantsToCoinvariants` is dense inducing. -/
theorem isDenseInducing_twistedInvariantsToCoinvariants (hi_dense : DenseRange i) :
    IsDenseInducing
      (twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
        hM_inv_cont) := by
  let e := InducedSubspace.twistEquiv i (isotypeInvariants M ρS 1)
    (isotypeInvariants M ρS ω) Mχ hmap hM_cont hM_inv_cont
  have hj := isDenseInducing_inducedInvariantsToCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω
    hi_dense
  exact ⟨hj.toIsInducing.comp e.toHomeomorph.isInducing,
    hj.dense.comp e.surjective.denseRange hj.toIsInducing.continuous⟩

include hρSs hρSu in
/-- When `i` is injective with dense range, `twistedInvariantsToCoinvariants` is a dense
topological embedding. -/
theorem isDenseEmbedding_twistedInvariantsToCoinvariants (hi_inj : Function.Injective i)
    (hi_dense : DenseRange i) :
    IsDenseEmbedding
      (twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont hM_inv_cont) :=
  ⟨isDenseInducing_twistedInvariantsToCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap
      hM_cont hM_inv_cont hi_dense,
    (isEmbedding_twistedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
      hM_inv_cont hi_inj).injective⟩

include hρSs hρSu hi_eq hmap hM_cont hM_inv_cont in
/-- `Mχ`-twisted completion identification
`Completion (InducedSubspace i (isotypeInvariants M ρS 1)) ≃L[ℂ] isotypeCoinvariants ... ω`. -/
noncomputable def twistedCompletionEquivCoinvariants (hi_dense : DenseRange i) :
    UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS 1)) ≃L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω :=
  (completionCongr (InducedSubspace.twistEquiv i (isotypeInvariants M ρS 1)
    (isotypeInvariants M ρS ω) Mχ hmap hM_cont hM_inv_cont)).trans
    (completionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense)

/-- `twistedCompletionEquivCoinvariants` extends
`x ↦ Submodule.Quotient.mk (i (Mχ x.toSubtype.1))`. -/
@[simp] theorem twistedCompletionEquivCoinvariants_coe (hi_dense : DenseRange i)
    (x : InducedSubspace i (isotypeInvariants M ρS 1)) :
    twistedCompletionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
        hM_inv_cont hi_dense x = Submodule.Quotient.mk (i (Mχ x.toSubtype.1)) := by
  unfold twistedCompletionEquivCoinvariants
  rw [ContinuousLinearEquiv.trans_apply, completionCongr_coe, completionEquivCoinvariants_coe]
  rfl

/-- Applying `(twistedCompletionEquivCoinvariants ...).symm` to `mk (i (Mχ x.toSubtype.1))`
recovers the canonical image of `x` in the completion. -/
@[simp] theorem twistedCompletionEquivCoinvariants_symm_mk (hi_dense : DenseRange i)
    (x : InducedSubspace i (isotypeInvariants M ρS 1)) :
    (twistedCompletionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
        hM_inv_cont hi_dense).symm (Submodule.Quotient.mk (i (Mχ x.toSubtype.1))) =
      (x : UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS 1))) := by
  rw [← twistedCompletionEquivCoinvariants_coe M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap
    hM_cont hM_inv_cont hi_dense x, ContinuousLinearEquiv.symm_apply_apply]

/-- Uniqueness of `twistedCompletionEquivCoinvariants` as a continuous `ℂ`-linear extension of
`x ↦ Submodule.Quotient.mk (i (Mχ x.toSubtype.1))`. -/
theorem twistedCompletionEquivCoinvariants_unique (hi_dense : DenseRange i)
    (F : UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS 1)) →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω)
    (hF : ∀ x : InducedSubspace i (isotypeInvariants M ρS 1),
      F x = Submodule.Quotient.mk (i (Mχ x.toSubtype.1))) :
    F = (twistedCompletionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
      hM_inv_cont hi_dense).toContinuousLinearMap := by
  have _ : T2Space (isotypeCoinvariants M ρE hρEs hρEu ω) :=
    t2Space_isotypeCoinvariants M ρE hρEs hρEu ω
  ext z
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq F.continuous
      (twistedCompletionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
        hM_inv_cont hi_dense).continuous
  | ih x =>
    rw [hF x]
    exact (twistedCompletionEquivCoinvariants_coe M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap
      hM_cont hM_inv_cont hi_dense x).symm

include hρSs hρSu hi_eq hmap hM_cont hM_inv_cont in
/-- Pulled-back `Mχ`-twisted completion identification along
`e : A ≃L[ℂ] isotypeInvariants M ρS 1`. -/
noncomputable def completionEquivCoinvariantsOfSubspaceEquiv
    {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (e : A ≃L[ℂ] isotypeInvariants M ρS 1) (hi_dense : DenseRange i) :
    UniformSpace.Completion
        (InducedSubspace (i.comp ((isotypeInvariants M ρS 1).subtypeL.comp e.toContinuousLinearMap))
          (⊤ : Submodule ℂ A)) ≃L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω :=
  (completionCongr (InducedSubspace.congrCLM i (isotypeInvariants M ρS 1) e)).trans
    (twistedCompletionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap hM_cont
      hM_inv_cont hi_dense)

/-- Evaluation of `completionEquivCoinvariantsOfSubspaceEquiv` on the canonical image of `a`. -/
@[simp] theorem completionEquivCoinvariantsOfSubspaceEquiv_coe
    {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (e : A ≃L[ℂ] isotypeInvariants M ρS 1) (hi_dense : DenseRange i)
    (a : InducedSubspace
      (i.comp ((isotypeInvariants M ρS 1).subtypeL.comp e.toContinuousLinearMap))
      (⊤ : Submodule ℂ A)) :
    completionEquivCoinvariantsOfSubspaceEquiv M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap
        hM_cont hM_inv_cont e hi_dense a =
      Submodule.Quotient.mk (i (Mχ (e a.toSubtype.1).1)) := by
  unfold completionEquivCoinvariantsOfSubspaceEquiv
  rw [ContinuousLinearEquiv.trans_apply, completionCongr_coe,
    twistedCompletionEquivCoinvariants_coe]
  rfl

/-- Uniqueness of `completionEquivCoinvariantsOfSubspaceEquiv` as a continuous `ℂ`-linear
extension of `a ↦ Submodule.Quotient.mk (i (Mχ (e a.toSubtype.1).1))`. -/
theorem completionEquivCoinvariantsOfSubspaceEquiv_unique
    {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (e : A ≃L[ℂ] isotypeInvariants M ρS 1) (hi_dense : DenseRange i)
    (F : UniformSpace.Completion
        (InducedSubspace (i.comp ((isotypeInvariants M ρS 1).subtypeL.comp e.toContinuousLinearMap))
          (⊤ : Submodule ℂ A)) →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω)
    (hF : ∀ a : InducedSubspace
      (i.comp ((isotypeInvariants M ρS 1).subtypeL.comp e.toContinuousLinearMap))
      (⊤ : Submodule ℂ A),
      F a = Submodule.Quotient.mk (i (Mχ (e a.toSubtype.1).1))) :
    F = (completionEquivCoinvariantsOfSubspaceEquiv M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap
      hM_cont hM_inv_cont e hi_dense).toContinuousLinearMap := by
  have _ : T2Space (isotypeCoinvariants M ρE hρEs hρEu ω) :=
    t2Space_isotypeCoinvariants M ρE hρEs hρEu ω
  ext z
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq F.continuous
      (completionEquivCoinvariantsOfSubspaceEquiv M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ hmap
        hM_cont hM_inv_cont e hi_dense).continuous
  | ih a =>
    rw [hF a]
    exact (completionEquivCoinvariantsOfSubspaceEquiv_coe M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω Mχ
      hmap hM_cont hM_inv_cont e hi_dense a).symm

end TwistedCompletionIdentificationDense

/-! ### Section 2: Lemma D.2.2.1 on `SchwartzBruhatSpace M τ hτ` -/

section LemmaD221SchwartzBruhat

section InvariantsBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
variable (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)
variable (ρE : ContLinAction G E)
  (i : SchwartzBruhatSpace M τ hτ →L[ℂ] E) (hi_inj : Function.Injective i)
  (hi_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
    i (schwartzBruhatLeftAction M τ hτ g f) = ρE g (i f))
  (ω : PontryaginDual M.unitSubgroup)

include hi_inj in
/-- Lemma D.2.2.1(1) invariants injection: `H^0(ω, S(G)) → H^0(ω, E)` is continuous and
injective. -/
theorem schwartzBruhat_inducedInvariantsMap_injective :
    Function.Injective
      (inducedInvariantsMap M (schwartzBruhatLeftAction M τ hτ) ρE i
        (fun g f ↦ hi_eq g.1 f) ω) :=
  injective_inducedInvariantsMap M (schwartzBruhatLeftAction M τ hτ) ρE i
    (fun g f ↦ hi_eq g.1 f) ω hi_inj

include hi_inj hi_eq in
/-- Lemma D.2.2.1(2) preimage identity: `i⁻¹(H^0(ω, E)) = H^0(ω, S(G))` as closed submodules of
`SchwartzBruhatSpace M τ hτ`. -/
theorem schwartzBruhat_comap_isotypeInvariants :
    (isotypeInvariants M ρE ω).comap i.toLinearMap =
      isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω :=
  comap_isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ρE i
    (fun g f ↦ hi_eq g.1 f) ω hi_inj

end InvariantsBasic

section ExtendEquiv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousConstSMul ℂ E] [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)
variable (ρE : ContLinAction G E) (i : SchwartzBruhatSpace M τ hτ →L[ℂ] E)
  (hi_dense : DenseRange i)
  (hi_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
    i (schwartzBruhatLeftAction M τ hτ g f) = ρE g (i f))
  (T : SchwartzBruhatSpace M τ hτ →L[ℂ] SchwartzBruhatSpace M τ hτ)
  (hT_ind : @Continuous (SchwartzBruhatSpace M τ hτ) (SchwartzBruhatSpace M τ hτ)
    (TopologicalSpace.induced i inferInstance) (TopologicalSpace.induced i inferInstance) T)
  (α : G ≃ₜ* G)
  (hT_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
    T (schwartzBruhatLeftAction M τ hτ g f) = schwartzBruhatLeftAction M τ hτ (α g) (T f))

include hi_eq hT_eq in
/-- Lemma D.2.2.1(4): global twisted `G`-equivariance of `extendOfInduced i hi_dense T hT_ind`
along a module-preserving automorphism `α`. -/
theorem schwartzBruhat_extendOfInduced_equivariant (g : G) (u : E) :
    extendOfInduced i hi_dense T hT_ind (ρE g u) =
      ρE (α g) (extendOfInduced i hi_dense T hT_ind u) :=
  extendOfInduced_equivariant_all (schwartzBruhatLeftAction M τ hτ) ρE i hi_dense hi_eq T hT_ind
    α hT_eq g u

end ExtendEquiv

section AutDiagramS

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)
  (ω : PontryaginDual M.unitSubgroup)
  (T : SchwartzBruhatSpace M τ hτ →L[ℂ] SchwartzBruhatSpace M τ hτ)
  (α : G ≃ₜ* G) (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g)
  (hT_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
    T (schwartzBruhatLeftAction M τ hτ g f) = schwartzBruhatLeftAction M τ hτ (α g) (T f))

/-- Lemma D.2.2.1(4) first commutative diagram (D.2.2.9) on `S(G)`: averaging, coinvariants
`S(G)(ω) → S(G)(α_* ω)`, and invariants `H^0(ω, S(G)) → H^0(α_* ω, S(G))`. -/
theorem schwartzBruhat_autExtend_diagram_S (f : SchwartzBruhatSpace M τ hτ) :
    inducedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) α hα T
        (fun g x ↦ hT_eq g.1 x) ω (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (T f) ∧
    ∀ q : isotypeCoinvariants M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω,
      isotypeAverageEquiv M (schwartzBruhatLeftAction M τ hτ)
          (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
          (M.autPushChar α hα ω)
          (inducedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ)
            (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
            (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) α hα T
            (fun g x ↦ hT_eq g.1 x) ω q) =
        inducedAutInvariantsOp M (schwartzBruhatLeftAction M τ hτ) α hα T
          (fun g x ↦ hT_eq g.1 x) ω
          (isotypeAverageEquiv M (schwartzBruhatLeftAction M τ hτ)
            (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
            (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω q) :=
  ⟨rfl, fun q ↦ isotypeAverageEquiv_inducedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) α hα T
    (fun g x ↦ hT_eq g.1 x) ω q⟩

end AutDiagramS

section CompleteE

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)
variable (ρE : ContLinAction G E) (hρEs : ρE.IsStronglyContinuous)
  (hρEu : ρE.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
  (i : SchwartzBruhatSpace M τ hτ →L[ℂ] E) (hi_inj : Function.Injective i)
  (hi_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
    i (schwartzBruhatLeftAction M τ hτ g f) = ρE g (i f))
  (ω : PontryaginDual M.unitSubgroup)

include hi_inj hi_eq in
/-- Lemma D.2.2.1(1) preimage identity: `i⁻¹(ker Φ^E_{G,ω}) = ker Φ_{G,ω}` as closed submodules
of `SchwartzBruhatSpace M τ hτ`. -/
theorem schwartzBruhat_comap_ker_isotypeAverageOp :
    (isotypeAverageOp M ρE hρEs hρEu ω).ker.comap i.toLinearMap =
      (isotypeAverageOp M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω).ker :=
  comap_ker_isotypeAverageOp M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
    ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω hi_inj

include hi_inj in
/-- Lemma D.2.2.1(1) coinvariants injection: `S(G)(ω) → E(ω)` is continuous and injective. -/
theorem schwartzBruhat_inducedCoinvariantsMap_injective :
    Function.Injective
      (inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
        ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω) :=
  injective_inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
    ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω hi_inj

include hρEs hρEu in
/-- Lemma D.2.2.1(3) dense range on invariants `H^0(ω, S(G)) → H^0(ω, E)`. -/
theorem schwartzBruhat_denseRange_inducedInvariantsMap (hi_dense : DenseRange i) :
    DenseRange
      (inducedInvariantsMap M (schwartzBruhatLeftAction M τ hτ) ρE i
        (fun g f ↦ hi_eq g.1 f) ω) :=
  denseRange_inducedInvariantsMap M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
    ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω hi_dense

/-- Lemma D.2.2.1(3) dense range on coinvariants `S(G)(ω) → E(ω)`. -/
theorem schwartzBruhat_denseRange_inducedCoinvariantsMap (hi_dense : DenseRange i) :
    DenseRange
      (inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
        ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω) :=
  denseRange_inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
    ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω hi_dense

/-- Lemma D.2.2.1(4) second commutative diagram (D.2.2.9) on `E`, together with extension along
`inducedCoinvariantsMap`: `extendedAutCoinvariantsOp` intertwines quotient averaging and
`isotypeAverageEquiv`, and extends `inducedAutCoinvariantsOp`. -/
theorem schwartzBruhat_autExtend_diagram_E (hi_dense : DenseRange i)
    (T : SchwartzBruhatSpace M τ hτ →L[ℂ] SchwartzBruhatSpace M τ hτ)
    (hT_ind : @Continuous (SchwartzBruhatSpace M τ hτ) (SchwartzBruhatSpace M τ hτ)
      (TopologicalSpace.induced i inferInstance) (TopologicalSpace.induced i inferInstance) T)
    (α : G ≃ₜ* G) (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g)
    (hT_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
      T (schwartzBruhatLeftAction M τ hτ g f) = schwartzBruhatLeftAction M τ hτ (α g) (T f))
    (u : E) :
    extendedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ) ρE hρEs hρEu i hi_dense
        (fun g f ↦ hi_eq g.1 f) T hT_ind α hα (fun g f ↦ hT_eq g.1 f) ω
        (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (extendOfInduced i hi_dense T hT_ind u) ∧
    (∀ q : isotypeCoinvariants M ρE hρEs hρEu ω,
      isotypeAverageEquiv M ρE hρEs hρEu (M.autPushChar α hα ω)
          (extendedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ) ρE hρEs hρEu i hi_dense
            (fun g f ↦ hi_eq g.1 f) T hT_ind α hα (fun g f ↦ hT_eq g.1 f) ω q) =
        extendedAutInvariantsOp M (schwartzBruhatLeftAction M τ hτ) ρE i hi_dense
          (fun g f ↦ hi_eq g.1 f) T hT_ind α hα (fun g f ↦ hT_eq g.1 f) ω
          (isotypeAverageEquiv M ρE hρEs hρEu ω q)) ∧
    (∀ q : isotypeCoinvariants M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω,
      extendedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ) ρE hρEs hρEu i hi_dense
          (fun g f ↦ hi_eq g.1 f) T hT_ind α hα (fun g f ↦ hT_eq g.1 f) ω
          (inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
            (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
            (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
            ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) ω q) =
        inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
          (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
          ρE hρEs hρEu i (fun g f ↦ hi_eq g.1 f) (M.autPushChar α hα ω)
          (inducedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ)
            (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
            (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) α hα T
            (fun g f ↦ hT_eq g.1 f) ω q)) :=
  ⟨rfl,
   fun q ↦ isotypeAverageEquiv_extendedAutCoinvariantsOp M (schwartzBruhatLeftAction M τ hτ) ρE
     hρEs hρEu i hi_dense (fun g f ↦ hi_eq g.1 f) T hT_ind α hα (fun g f ↦ hT_eq g.1 f) ω q,
   fun q ↦ extendedAutCoinvariantsOp_inducedCoinvariantsMap M (schwartzBruhatLeftAction M τ hτ)
     (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
     (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ρE hρEs hρEu i
     hi_dense (fun g f ↦ hi_eq g.1 f) T hT_ind α hα (fun g f ↦ hT_eq g.1 f) ω q⟩

end CompleteE

end LemmaD221SchwartzBruhat

/-! ### Section 3: Lemma D.2.2.2 and Corollary D.2.2.3 coarsening identifications -/

section LemmaD222AndCorollaryD223

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]

section GeneralModuleRange

variable (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)
variable (ρE : ContLinAction G E) (hρE_cont : Continuous (fun p : G × E ↦ ρE p.1 p.2))
  (i : SchwartzBruhatSpace M τ hτ →L[ℂ] E)
  (hi_eq : ∀ (g : G) (f : SchwartzBruhatSpace M τ hτ),
    i (schwartzBruhatLeftAction M τ hτ g f) = ρE g (i f))
  (ω : PontryaginDual M.unitSubgroup)
  (hM_cont : @Continuous (SchwartzBruhatSpace M τ hτ) (SchwartzBruhatSpace M τ hτ)
    (TopologicalSpace.induced i inferInstance) (TopologicalSpace.induced i inferInstance)
    (schwartzBruhatMulChar M τ hτ ω))
  (hM_inv_cont : @Continuous (SchwartzBruhatSpace M τ hτ) (SchwartzBruhatSpace M τ hτ)
    (TopologicalSpace.induced i inferInstance) (TopologicalSpace.induced i inferInstance)
    (schwartzBruhatMulChar M τ hτ ω).symm)

include hi_eq hM_cont hM_inv_cont in
/-- Lemma D.2.2.2(2) map `M_χ(S(|G|_G)) → E(ω)` from `SchwartzModuleRange M.moduleRange` equipped
with the subspace topology induced from `E` along `φ ↦ i (singleCLM M τ hτ 1 φ)`. -/
noncomputable def schwartzModuleRangeSubspaceToCoinvariants :
    InducedSubspace
        (i.comp ((isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).subtypeL.comp
          (schwartzModuleRangeEquivInvariants M τ hτ 1).toContinuousLinearMap))
        (⊤ : Submodule ℂ (SchwartzModuleRange M.moduleRange)) →L[ℂ]
      isotypeCoinvariants M ρE
        (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
        (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
        ω :=
  subspaceEquivToCoinvariants M (schwartzBruhatLeftAction M τ hτ) ρE
    (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
    (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
    i (fun g f ↦ hi_eq g.1 f) ω (schwartzBruhatMulChar M τ hτ ω)
    (map_isotypeInvariants_one_mulChar M τ hτ ω) hM_cont hM_inv_cont
    (schwartzModuleRangeEquivInvariants M τ hτ 1)

/-- Explicit evaluation of `schwartzModuleRangeSubspaceToCoinvariants`. -/
@[simp] theorem schwartzModuleRangeSubspaceToCoinvariants_apply
    (a : InducedSubspace
      (i.comp ((isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).subtypeL.comp
        (schwartzModuleRangeEquivInvariants M τ hτ 1).toContinuousLinearMap))
      (⊤ : Submodule ℂ (SchwartzModuleRange M.moduleRange))) :
    schwartzModuleRangeSubspaceToCoinvariants M τ hτ ρE hρE_cont i hi_eq ω hM_cont hM_inv_cont a =
      Submodule.Quotient.mk (i (SchwartzBruhatSpace.singleCLM M τ hτ ω a.toSubtype.1)) := by
  unfold schwartzModuleRangeSubspaceToCoinvariants
  rw [subspaceEquivToCoinvariants_apply]
  change Submodule.Quotient.mk (i (schwartzBruhatMulChar M τ hτ ω
    (SchwartzBruhatSpace.singleCLM M τ hτ 1 a.toSubtype.1))) = _
  rw [schwartzBruhatMulChar_singleCLM, mul_one]

/-- When `i` is injective, `schwartzModuleRangeSubspaceToCoinvariants` is a topological
embedding. -/
theorem isEmbedding_schwartzModuleRangeSubspaceToCoinvariants (hi_inj : Function.Injective i) :
    Topology.IsEmbedding (schwartzModuleRangeSubspaceToCoinvariants M τ hτ ρE hρE_cont i hi_eq ω
      hM_cont hM_inv_cont) :=
  isEmbedding_subspaceEquivToCoinvariants M (schwartzBruhatLeftAction M τ hτ) ρE
    (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
    (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
    i (fun g f ↦ hi_eq g.1 f) ω (schwartzBruhatMulChar M τ hτ ω)
    (map_isotypeInvariants_one_mulChar M τ hτ ω) hM_cont hM_inv_cont
    (schwartzModuleRangeEquivInvariants M τ hτ 1) hi_inj

include hi_eq hM_cont hM_inv_cont in
/-- Lemma D.2.2.2(2) completion identification: when `i` has dense range and `M_χ` is a
topological automorphism for the `E`-subspace topology, `isotypeCoinvariants M ρE ... ω` is
canonically isomorphic to the uniform completion of `SchwartzModuleRange M.moduleRange` in the
`E`-subspace topology. -/
noncomputable def schwartzModuleRangeCompletionEquivCoinvariants (hi_dense : DenseRange i) :
    UniformSpace.Completion
        (InducedSubspace
          (i.comp ((isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).subtypeL.comp
            (schwartzModuleRangeEquivInvariants M τ hτ 1).toContinuousLinearMap))
          (⊤ : Submodule ℂ (SchwartzModuleRange M.moduleRange))) ≃L[ℂ]
      isotypeCoinvariants M ρE
        (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
        (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
        ω :=
  completionEquivCoinvariantsOfSubspaceEquiv M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ)
    ρE (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
    (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
    i (fun g f ↦ hi_eq g.1 f) ω (schwartzBruhatMulChar M τ hτ ω)
    (map_isotypeInvariants_one_mulChar M τ hτ ω) hM_cont hM_inv_cont
    (schwartzModuleRangeEquivInvariants M τ hτ 1) hi_dense

/-- Evaluation of `schwartzModuleRangeCompletionEquivCoinvariants` on the canonical image of
`a`. -/
@[simp] theorem schwartzModuleRangeCompletionEquivCoinvariants_coe (hi_dense : DenseRange i)
    (a : InducedSubspace
      (i.comp ((isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).subtypeL.comp
        (schwartzModuleRangeEquivInvariants M τ hτ 1).toContinuousLinearMap))
      (⊤ : Submodule ℂ (SchwartzModuleRange M.moduleRange))) :
    schwartzModuleRangeCompletionEquivCoinvariants M τ hτ ρE hρE_cont i hi_eq ω hM_cont
        hM_inv_cont hi_dense a =
      Submodule.Quotient.mk (i (SchwartzBruhatSpace.singleCLM M τ hτ ω a.toSubtype.1)) := by
  unfold schwartzModuleRangeCompletionEquivCoinvariants
  rw [completionEquivCoinvariantsOfSubspaceEquiv_coe]
  change Submodule.Quotient.mk (i (schwartzBruhatMulChar M τ hτ ω
    (SchwartzBruhatSpace.singleCLM M τ hτ 1 a.toSubtype.1))) = _
  rw [schwartzBruhatMulChar_singleCLM, mul_one]

end GeneralModuleRange

section RPosCoarsening

variable (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ M.moduleHom)
variable (ρE : ContLinAction G E) (hρE_cont : Continuous (fun p : G × E ↦ ρE p.1 p.2))
  (i : SchwartzBruhatSpace M (sectionRangeOfSection M τ)
    (sectionRangeOfSection_rightInverse M τ hτ) →L[ℂ] E)
  (hi_eq : ∀ (g : G) (f : SchwartzBruhatSpace M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ)),
    i (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) g f) = ρE g (i f))
  (ω : PontryaginDual M.unitSubgroup)
  (hM_cont : @Continuous
    (SchwartzBruhatSpace M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    (SchwartzBruhatSpace M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    (TopologicalSpace.induced i inferInstance) (TopologicalSpace.induced i inferInstance)
    (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω))
  (hM_inv_cont : @Continuous
    (SchwartzBruhatSpace M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    (SchwartzBruhatSpace M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    (TopologicalSpace.induced i inferInstance) (TopologicalSpace.induced i inferInstance)
    (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω).symm)

include hi_eq hM_cont hM_inv_cont in
/-- Corollary D.2.2.3(2) map `M_χ(S(ℝ_{>0})) → E(ω)` from `SchwartzPosReal` equipped with the
`E`-subspace topology along `φ ↦ i ((schwartzPosRealEquivInvariants M τ hτ 1 φ).1)`. -/
noncomputable def schwartzPosRealSubspaceToCoinvariants :
    InducedSubspace
        (i.comp ((isotypeInvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ)) 1).subtypeL.comp
          (schwartzPosRealEquivInvariants M τ hτ 1).toContinuousLinearMap))
        (⊤ : Submodule ℂ SchwartzPosReal) →L[ℂ]
      isotypeCoinvariants M ρE
        (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
        (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
        ω :=
  subspaceEquivToCoinvariants M
    (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    ρE (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
    (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
    i (fun g f ↦ hi_eq g.1 f) ω
    (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)
    (map_isotypeInvariants_one_mulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)
    hM_cont hM_inv_cont (schwartzPosRealEquivInvariants M τ hτ 1)

/-- Explicit evaluation formula for `schwartzPosRealSubspaceToCoinvariants`. -/
@[simp] theorem schwartzPosRealSubspaceToCoinvariants_apply
    (a : InducedSubspace
      (i.comp ((isotypeInvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ)) 1).subtypeL.comp
        (schwartzPosRealEquivInvariants M τ hτ 1).toContinuousLinearMap))
      (⊤ : Submodule ℂ SchwartzPosReal)) :
    schwartzPosRealSubspaceToCoinvariants M τ hτ ρE hρE_cont i hi_eq ω hM_cont hM_inv_cont a =
      Submodule.Quotient.mk (i ((schwartzPosRealEquivInvariants M τ hτ ω a.toSubtype.1).1)) := by
  unfold schwartzPosRealSubspaceToCoinvariants
  rw [subspaceEquivToCoinvariants_apply]
  change Submodule.Quotient.mk (i (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
    (sectionRangeOfSection_rightInverse M τ hτ) ω
    (SchwartzBruhatSpace.singleCLM M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) 1
      ((SchwartzModuleRange.equivPosReal
        (moduleRange_eq_top_of_section M τ hτ)).symm a.toSubtype.1)))) = _
  rw [schwartzBruhatMulChar_singleCLM, mul_one]; rfl

/-- Corollary D.2.2.3(2) embedding: when `i` is injective, `schwartzPosRealSubspaceToCoinvariants`
is a topological embedding. -/
theorem isEmbedding_schwartzPosRealSubspaceToCoinvariants (hi_inj : Function.Injective i) :
    Topology.IsEmbedding
      (schwartzPosRealSubspaceToCoinvariants M τ hτ ρE hρE_cont i hi_eq ω hM_cont hM_inv_cont) :=
  isEmbedding_subspaceEquivToCoinvariants M
    (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    ρE (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
    (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
    i (fun g f ↦ hi_eq g.1 f) ω
    (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)
    (map_isotypeInvariants_one_mulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)
    hM_cont hM_inv_cont (schwartzPosRealEquivInvariants M τ hτ 1) hi_inj

include hi_eq hM_cont hM_inv_cont in
/-- Corollary D.2.2.3(2) completion identification: when `i` has dense range and `M_χ` is a
topological automorphism for the `E`-subspace topology, `isotypeCoinvariants M ρE ... ω` is
canonically identified with the uniform completion of `SchwartzPosReal` equipped with the
`E`-subspace topology. -/
noncomputable def schwartzPosRealCompletionEquivCoinvariants (hi_dense : DenseRange i) :
    UniformSpace.Completion
        (InducedSubspace
          (i.comp ((isotypeInvariants M
            (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
              (sectionRangeOfSection_rightInverse M τ hτ)) 1).subtypeL.comp
            (schwartzPosRealEquivInvariants M τ hτ 1).toContinuousLinearMap))
          (⊤ : Submodule ℂ SchwartzPosReal)) ≃L[ℂ]
      isotypeCoinvariants M ρE
        (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
        (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
        ω :=
  completionEquivCoinvariantsOfSubspaceEquiv M
    (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ))
    ρE (ρE.isStronglyContinuous_of_continuous_uncurry hρE_cont)
    (ρE.isUniformlyContinuousOn_of_continuous_of_isCompact hρE_cont M.isCompact_unitSubgroup)
    i (fun g f ↦ hi_eq g.1 f) ω
    (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)
    (map_isotypeInvariants_one_mulChar M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)
    hM_cont hM_inv_cont (schwartzPosRealEquivInvariants M τ hτ 1) hi_dense

/-- Evaluation of `schwartzPosRealCompletionEquivCoinvariants` on the canonical image of `a`. -/
@[simp] theorem schwartzPosRealCompletionEquivCoinvariants_coe (hi_dense : DenseRange i)
    (a : InducedSubspace
      (i.comp ((isotypeInvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ)) 1).subtypeL.comp
        (schwartzPosRealEquivInvariants M τ hτ 1).toContinuousLinearMap))
      (⊤ : Submodule ℂ SchwartzPosReal)) :
    schwartzPosRealCompletionEquivCoinvariants M τ hτ ρE hρE_cont i hi_eq ω hM_cont hM_inv_cont
        hi_dense a =
      Submodule.Quotient.mk (i ((schwartzPosRealEquivInvariants M τ hτ ω a.toSubtype.1).1)) := by
  unfold schwartzPosRealCompletionEquivCoinvariants
  rw [completionEquivCoinvariantsOfSubspaceEquiv_coe]
  change Submodule.Quotient.mk (i (schwartzBruhatMulChar M (sectionRangeOfSection M τ)
    (sectionRangeOfSection_rightInverse M τ hτ) ω
    (SchwartzBruhatSpace.singleCLM M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) 1
      ((SchwartzModuleRange.equivPosReal
        (moduleRange_eq_top_of_section M τ hτ)).symm a.toSubtype.1)))) = _
  rw [schwartzBruhatMulChar_singleCLM, mul_one]; rfl

end RPosCoarsening

end LemmaD222AndCorollaryD223

/-! ### Section 4: Section D.2.2.1 — Nuclearity and Kernel Theorem for `ℝ_{>0}`-modulated
isotypes -/

section IsotypeKernelTheorem

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ M.moduleHom)

/-- Every `G^1`-isotype invariant subspace `H^0(ω, S(G))` of a second-countable `ℝ_{>0}`-modulated
group is a nuclear locally convex `ℂ`-vector space. -/
theorem isotypeInvariants_isNuclearSpace (ω : PontryaginDual M.unitSubgroup) :
    IsNuclearSpace ℂ
      (isotypeInvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ)) ω) :=
  isNuclearSpace_of_continuousLinearEquiv_schwartzPosReal
    (schwartzPosRealEquivInvariants M τ hτ ω)

/-- Every `G^1`-isotype invariant subspace `H^0(ω, S(G))` of a second-countable `ℝ_{>0}`-modulated
group is a Schwartz locally convex `ℂ`-vector space. -/
theorem isotypeInvariants_isSchwartzSpace (ω : PontryaginDual M.unitSubgroup) :
    IsSchwartzSpace ℂ
      (isotypeInvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ)) ω) :=
  let _ := isotypeInvariants_isNuclearSpace M τ hτ ω
  IsNuclearSpace.toIsSchwartzSpace

/-- Every `G^1`-isotype coinvariant space `S(G)(ω)` of a second-countable `ℝ_{>0}`-modulated group
is a nuclear locally convex `ℂ`-vector space. -/
theorem isotypeCoinvariants_isNuclearSpace (ω : PontryaginDual M.unitSubgroup) :
    IsNuclearSpace ℂ
      (isotypeCoinvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
          (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω) :=
  isNuclearSpace_of_continuousLinearEquiv_schwartzPosReal
    (schwartzPosRealEquivCoinvariants M τ hτ ω)

/-- Every `G^1`-isotype coinvariant space `S(G)(ω)` of a second-countable `ℝ_{>0}`-modulated group
is a Schwartz locally convex `ℂ`-vector space. -/
theorem isotypeCoinvariants_isSchwartzSpace (ω : PontryaginDual M.unitSubgroup) :
    IsSchwartzSpace ℂ
      (isotypeCoinvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
          (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω) :=
  let _ := isotypeCoinvariants_isNuclearSpace M τ hτ ω
  IsNuclearSpace.toIsSchwartzSpace

/-- Completed projective tensor product identification
`CompletedProjectiveTensor ℂ (S(G)(ω₁)) (S(G)(ω₂)) ≃L[ℂ] SchwartzPosRealProd` for any two unitary
characters `ω₁, ω₂ : PontryaginDual M.unitSubgroup`. -/
noncomputable def completedProjectiveTensorEquivCoinvariants
    (ω₁ ω₂ : PontryaginDual M.unitSubgroup) :
    CompletedProjectiveTensor ℂ
        (isotypeCoinvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
            (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω₁)
        (isotypeCoinvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
            (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω₂) ≃L[ℂ]
      SchwartzPosRealProd :=
  completedProjectiveTensorEquivOfSchwartzPosReal
    (schwartzPosRealEquivCoinvariants M τ hτ ω₁)
    (schwartzPosRealEquivCoinvariants M τ hτ ω₂)

/-- Action of `completedProjectiveTensorEquivCoinvariants` on pure tensors. -/
theorem completedProjectiveTensorEquivCoinvariants_tmul
    (ω₁ ω₂ : PontryaginDual M.unitSubgroup) (φ ψ : SchwartzPosReal) :
    completedProjectiveTensorEquivCoinvariants M τ hτ ω₁ ω₂
        (CompletedProjectiveTensor.tmul ℂ _ _
          (schwartzPosRealEquivCoinvariants M τ hτ ω₁ φ)
          (schwartzPosRealEquivCoinvariants M τ hτ ω₂ ψ)) =
      SchwartzPosRealProd.prodMul φ ψ :=
  completedProjectiveTensorEquivOfSchwartzPosReal_tmul
    (schwartzPosRealEquivCoinvariants M τ hτ ω₁)
    (schwartzPosRealEquivCoinvariants M τ hτ ω₂) φ ψ

/-- **Kernel Theorem for `G^1`-isotype coinvariants** (Section D.2.2.1): every jointly continuous
`ℂ`-bilinear form on `S(G)(ω₁) × S(G)(ω₂)` corresponds uniquely to
`K : SchwartzPosRealProd →L[ℂ] ℂ`. -/
theorem existsUnique_kernel_of_continuous_bilinear_coinvariants
    (ω₁ ω₂ : PontryaginDual M.unitSubgroup)
    (B :
      isotypeCoinvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
            (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω₁ →ₗ[ℂ]
        isotypeCoinvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
            (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω₂ →ₗ[ℂ]
        ℂ)
    (hB : Continuous (fun p :
      isotypeCoinvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
            (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω₁ ×
      isotypeCoinvariants M
          (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
            (sectionRangeOfSection_rightInverse M τ hτ))
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
            (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω₂ ↦
      B p.1 p.2)) :
    ∃! K : SchwartzPosRealProd →L[ℂ] ℂ,
      ∀ φ ψ : SchwartzPosReal,
        K (SchwartzPosRealProd.prodMul φ ψ) =
          B (schwartzPosRealEquivCoinvariants M τ hτ ω₁ φ)
            (schwartzPosRealEquivCoinvariants M τ hτ ω₂ ψ) :=
  existsUnique_kernel_of_continuous_bilinear_of_equiv
    (schwartzPosRealEquivCoinvariants M τ hτ ω₁)
    (schwartzPosRealEquivCoinvariants M τ hτ ω₂) B hB

private lemma map_isotypeAverageOp_eq_of_unitInvariant {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [CompleteSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    {G' : Type*} [CommGroup G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [MeasurableSpace G'] [BorelSpace G']
    (M' : ModulatedGroup G') (ρ : ContLinAction G' E) (hρs : ρ.IsStronglyContinuous)
    (hρu : ρ.IsUniformlyContinuousOn (M'.unitSubgroup : Set G'))
    (ω : PontryaginDual M'.unitSubgroup) (L : E →L[ℂ] F)
    (hL : ∀ (g : M'.unitSubgroup) (u : E), L ((ω g : ℂ) • ρ g u) = L u) (u : E) :
    L (isotypeAverageOp M' ρ hρs hρu ω u) = L u := by
  have hker : (isotypeAverageOp M' ρ hρs hρu ω).ker ≤ L.ker := by
    rw [ker_isotypeAverageOp_eq_topologicalClosure]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage L.continuous)
    rw [coinvariantDiffSubmodule_def, Submodule.span_le]
    rintro _ ⟨v, g, rfl⟩
    change L (v - (ω g : ℂ) • ρ g v) = 0
    rw [map_sub, hL g v, sub_self]
  have hmem : isotypeAverageOp M' ρ hρs hρu ω u - u ∈ (isotypeAverageOp M' ρ hρs hρu ω).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hid := DFunLike.congr_fun (isotypeAverageOp_idempotent M' ρ hρs hρu ω) u
    change isotypeAverageOp M' ρ hρs hρu ω (isotypeAverageOp M' ρ hρs hρu ω u) =
      isotypeAverageOp M' ρ hρs hρu ω u at hid
    rw [hid, sub_self]
  have h0 : L (isotypeAverageOp M' ρ hρs hρu ω u - u) = 0 := hker hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **Kernel Theorem for `(G^1, ω₁)/(G^1, ω₂)`-covariant bilinear forms on `S(G) × S(G)`**:
every jointly continuous `ℂ`-bilinear form `B` on `SchwartzBruhatSpace × SchwartzBruhatSpace`
satisfying `(ω₁ g₁ : ℂ) • L_{g₁}` invariance in the first argument and `(ω₂ g₂ : ℂ) • L_{g₂}`
invariance in the second argument is represented by a unique kernel
`K : SchwartzPosRealProd →L[ℂ] ℂ`. -/
theorem existsUnique_kernel_of_continuous_bilinear_schwartzBruhat_isotype
    (ω₁ ω₂ : PontryaginDual M.unitSubgroup)
    (B : SchwartzBruhatSpace M (sectionRangeOfSection M τ)
        (sectionRangeOfSection_rightInverse M τ hτ) →ₗ[ℂ]
      SchwartzBruhatSpace M (sectionRangeOfSection M τ)
        (sectionRangeOfSection_rightInverse M τ hτ) →ₗ[ℂ] ℂ)
    (hB : Continuous (fun p :
      SchwartzBruhatSpace M (sectionRangeOfSection M τ)
        (sectionRangeOfSection_rightInverse M τ hτ) ×
      SchwartzBruhatSpace M (sectionRangeOfSection M τ)
        (sectionRangeOfSection_rightInverse M τ hτ) ↦ B p.1 p.2))
    (hB₁ : ∀ (g₁ : M.unitSubgroup) (f₁ f₂),
      B ((ω₁ g₁ : ℂ) • schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ) g₁ f₁) f₂ = B f₁ f₂)
    (hB₂ : ∀ (g₂ : M.unitSubgroup) (f₁ f₂),
      B f₁ ((ω₂ g₂ : ℂ) • schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ) g₂ f₂) = B f₁ f₂) :
    ∃! K : SchwartzPosRealProd →L[ℂ] ℂ,
      ∀ f₁ f₂ : SchwartzBruhatSpace M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ),
        B f₁ f₂ = K (SchwartzPosRealProd.prodMul
          ((schwartzPosRealEquivCoinvariants M τ hτ ω₁).symm (Submodule.Quotient.mk f₁))
          ((schwartzPosRealEquivCoinvariants M τ hτ ω₂).symm (Submodule.Quotient.mk f₂))) := by
  let τR := sectionRangeOfSection M τ
  let hτR := sectionRangeOfSection_rightInverse M τ hτ
  let ρS := schwartzBruhatLeftAction M τR hτR
  let hρSs := schwartzBruhatLeftAction_isStronglyContinuous M τR hτR
  let hρSu := schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τR hτR
  let I₁ := isotypeAverageEquiv M ρS hρSs hρSu ω₁
  let I₂ := isotypeAverageEquiv M ρS hρSs hρSu ω₂
  let Bbar : isotypeCoinvariants M ρS hρSs hρSu ω₁ →ₗ[ℂ]
      isotypeCoinvariants M ρS hρSs hρSu ω₂ →ₗ[ℂ] ℂ :=
    { toFun := fun q₁ ↦
        { toFun := fun q₂ ↦ B (I₁ q₁).1 (I₂ q₂).1
          map_add' := fun q₂ q₂' ↦ by
            change B (I₁ q₁).1 (I₂ (q₂ + q₂')).1 = B (I₁ q₁).1 (I₂ q₂).1 + B (I₁ q₁).1 (I₂ q₂').1
            rw [map_add, Submodule.coe_add, map_add]
          map_smul' := fun c q₂ ↦ by
            change B (I₁ q₁).1 (I₂ (c • q₂)).1 = c • B (I₁ q₁).1 (I₂ q₂).1
            rw [map_smul, SetLike.val_smul, map_smul] }
      map_add' := fun q₁ q₁' ↦ LinearMap.ext fun q₂ ↦ by
        change B (I₁ (q₁ + q₁')).1 (I₂ q₂).1 = B (I₁ q₁).1 (I₂ q₂).1 + B (I₁ q₁').1 (I₂ q₂).1
        rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c q₁ ↦ LinearMap.ext fun q₂ ↦ by
        change B (I₁ (c • q₁)).1 (I₂ q₂).1 = c • B (I₁ q₁).1 (I₂ q₂).1
        rw [map_smul, SetLike.val_smul, map_smul, LinearMap.smul_apply] }
  have hBbar_cont : Continuous (fun p : isotypeCoinvariants M ρS hρSs hρSu ω₁ ×
      isotypeCoinvariants M ρS hρSs hρSu ω₂ ↦ Bbar p.1 p.2) :=
    hB.comp ((continuous_subtype_val.comp I₁.continuous).prodMap
      (continuous_subtype_val.comp I₂.continuous))
  have hB_eq : ∀ f₁ f₂ : SchwartzBruhatSpace M τR hτR,
      Bbar (Submodule.Quotient.mk f₁) (Submodule.Quotient.mk f₂) = B f₁ f₂ := by
    intro f₁ f₂
    change B (I₁ (Submodule.Quotient.mk f₁)).1 (I₂ (Submodule.Quotient.mk f₂)).1 = B f₁ f₂
    dsimp only [I₁, I₂]
    rw [isotypeAverageEquiv_mk, isotypeAverageEquiv_mk]
    let L₁ : SchwartzBruhatSpace M τR hτR →L[ℂ] ℂ :=
      { toLinearMap := B.flip (isotypeAverageOp M ρS hρSs hρSu ω₂ f₂)
        cont := hB.comp (continuous_id.prodMk
          (continuous_const (y := isotypeAverageOp M ρS hρSs hρSu ω₂ f₂))) }
    have h1 := map_isotypeAverageOp_eq_of_unitInvariant M ρS hρSs hρSu ω₁ L₁
      (fun g u ↦ hB₁ g u _) f₁
    let L₂ : SchwartzBruhatSpace M τR hτR →L[ℂ] ℂ :=
      { toLinearMap := B f₁
        cont := hB.comp ((continuous_const (y := f₁)).prodMk continuous_id) }
    have h2 := map_isotypeAverageOp_eq_of_unitInvariant M ρS hρSs hρSu ω₂ L₂
      (fun g u ↦ hB₂ g f₁ u) f₂
    exact h1.trans h2
  obtain ⟨K, hK, hK_uniq⟩ :=
    existsUnique_kernel_of_continuous_bilinear_coinvariants M τ hτ ω₁ ω₂ Bbar hBbar_cont
  refine ⟨K, fun f₁ f₂ ↦ ?_, fun K' hK' ↦ hK_uniq K' fun φ ψ ↦ ?_⟩
  · rw [← hB_eq f₁ f₂, hK, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  · let f₁ := (schwartzPosRealEquivInvariants M τ hτ ω₁ φ).1
    let f₂ := (schwartzPosRealEquivInvariants M τ hτ ω₂ ψ).1
    have hmk₁ : Submodule.Quotient.mk f₁ = schwartzPosRealEquivCoinvariants M τ hτ ω₁ φ := by
      change Submodule.Quotient.mk (schwartzModuleRangeEquivInvariants M τR hτR ω₁ _).1 =
        schwartzModuleRangeEquivCoinvariants M τR hτR ω₁ _
      rw [schwartzModuleRangeEquivCoinvariants_apply]; rfl
    have hmk₂ : Submodule.Quotient.mk f₂ = schwartzPosRealEquivCoinvariants M τ hτ ω₂ ψ := by
      change Submodule.Quotient.mk (schwartzModuleRangeEquivInvariants M τR hτR ω₂ _).1 =
        schwartzModuleRangeEquivCoinvariants M τR hτR ω₂ _
      rw [schwartzModuleRangeEquivCoinvariants_apply]; rfl
    have hsymm₁ : (schwartzPosRealEquivCoinvariants M τ hτ ω₁).symm
        (Submodule.Quotient.mk f₁) = φ := by
      rw [hmk₁, ContinuousLinearEquiv.symm_apply_apply]
    have hsymm₂ : (schwartzPosRealEquivCoinvariants M τ hτ ω₂).symm
        (Submodule.Quotient.mk f₂) = ψ := by
      rw [hmk₂, ContinuousLinearEquiv.symm_apply_apply]
    have h1 := hK' f₁ f₂
    rw [hsymm₁, hsymm₂, ← hB_eq f₁ f₂, hmk₁, hmk₂] at h1
    exact h1.symm

end IsotypeKernelTheorem

end SchwartzBruhat
