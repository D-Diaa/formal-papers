/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.CompactAveraging
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.ModulatedAction
public import Mathlib.Topology.Algebra.LinearMapCompletion

import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Isotype Averaging, Coarsening, Operator Extension, and Completions

`G^1`-isotype invariant and maximal Hausdorff coinvariant subspaces for continuous linear actions of
a modulated commutative topological group `(G, M)` on complete Hausdorff locally convex `ℂ`-vector
spaces, functoriality and density preservation under equivariant continuous linear injections,
extension of induced-continuous operators equivariant up to a module-preserving automorphism, and
identification of the uniform completion of the invariant subspace with the coinvariant space.

## Main declarations

* `SchwartzBruhat.twistedUnitAction`, `SchwartzBruhat.isotypeInvariants`,
  `SchwartzBruhat.mem_isotypeInvariants_iff`, `SchwartzBruhat.mem_isotypeInvariants_iff_inv`,
  `SchwartzBruhat.mem_isotypeInvariants_iff_star`, `SchwartzBruhat.isClosed_isotypeInvariants`,
  `SchwartzBruhat.completeSpace_isotypeInvariants`: twisted `G^1`-action and invariant subspace.
* `SchwartzBruhat.isotypeAverageOp`, `SchwartzBruhat.isotypeAverageOp_apply`,
  `SchwartzBruhat.isotypeAverageOp_eq_bochner`,
  `SchwartzBruhat.isotypeAverageOp_eq_normalized_bochner`,
  `SchwartzBruhat.toLocalCompletion_isotypeAverageOp_eq_normalized_bochner`,
  `SchwartzBruhat.dual_complex_isotypeAverageOp_eq_normalized_bochner`,
  `SchwartzBruhat.isotypeAverageOp_idempotent`, `SchwartzBruhat.isotypeAverageOp_mem_invariants`,
  `SchwartzBruhat.isotypeAverageOp_of_mem_invariants`, `SchwartzBruhat.range_isotypeAverageOp`,
  `SchwartzBruhat.isClosed_ker_isotypeAverageOp`, `SchwartzBruhat.isotypeCoinvariants`,
  `SchwartzBruhat.isotypeAverageEquiv`, `SchwartzBruhat.isotypeAverageEquiv_mk`,
  `SchwartzBruhat.isotypeAverageEquiv_mkQ`, `SchwartzBruhat.isotypeAverageEquiv_symm_apply`,
  `SchwartzBruhat.t2Space_isotypeCoinvariants`, `SchwartzBruhat.completeSpace_isotypeCoinvariants`,
  `SchwartzBruhat.ker_isotypeAverageOp_eq_topologicalClosure`,
  `SchwartzBruhat.isotypeCoinvariants_universal_factorization`: `G^1`-isotype averaging
  projection, maximal Hausdorff coinvariants, splitting, completeness, kernel closure, and
  universal factorization.
* `SchwartzBruhat.isotypeAverageOp_comp_eq`, `SchwartzBruhat.comap_ker_isotypeAverageOp`,
  `SchwartzBruhat.inducedInvariantsMap`, `SchwartzBruhat.injective_inducedInvariantsMap`,
  `SchwartzBruhat.inducedCoinvariantsMap`, `SchwartzBruhat.injective_inducedCoinvariantsMap`,
  `SchwartzBruhat.isotypeAverageEquiv_inducedCoinvariantsMap`,
  `SchwartzBruhat.comap_isotypeInvariants`, `SchwartzBruhat.denseRange_inducedInvariantsMap`,
  `SchwartzBruhat.denseRange_inducedCoinvariantsMap`: functoriality, preimages, injectivity, and
  density preservation along `G^1`-equivariant continuous linear injections.
* `SchwartzBruhat.extendOfInduced`, `SchwartzBruhat.extendOfInduced_apply`,
  `SchwartzBruhat.extendOfInduced_unique`, `SchwartzBruhat.extendOfInduced_equivariant`,
  `SchwartzBruhat.extendOfInduced_equivariant_all`,
  `SchwartzBruhat.map_isotypeInvariants_autPushChar`,
  `SchwartzBruhat.map_isotypeAverageOp_autPushChar`, `SchwartzBruhat.inducedAutInvariantsOp`,
  `SchwartzBruhat.inducedAutCoinvariantsOp`, `SchwartzBruhat.extendedAutInvariantsOp`,
  `SchwartzBruhat.extendedAutCoinvariantsOp`,
  `SchwartzBruhat.inducedAutInvariantsOp_continuous_induced`,
  `SchwartzBruhat.inducedAutCoinvariantsOp_continuous_induced`: extension of induced-continuous
  operators, twisted equivariance, character-pushforward intertwining, diagrams, and uniqueness.
* `SchwartzBruhat.InducedSubspace`, `SchwartzBruhat.InducedSubspace.congrCLM`,
  `SchwartzBruhat.InducedSubspace.twistEquiv`, `SchwartzBruhat.completionCongr`,
  `SchwartzBruhat.inducedInvariantsToInvariants`, `SchwartzBruhat.inducedInvariantsToCoinvariants`,
  `SchwartzBruhat.isUniformInducing_inducedInvariantsToCoinvariants`,
  `SchwartzBruhat.isEmbedding_inducedInvariantsToCoinvariants`,
  `SchwartzBruhat.isDenseInducing_inducedInvariantsToCoinvariants`,
  `SchwartzBruhat.isDenseEmbedding_inducedInvariantsToCoinvariants`,
  `SchwartzBruhat.completionEquivInvariants`, `SchwartzBruhat.completionEquivCoinvariants`:
  subspace-topology embedding, twisting/pullback equivalences, and canonical completion
  identification with coinvariants.

## Source correspondence

* Coarsening of `G^1`-isotype invariants and maximal Hausdorff coinvariants under dense equivariant
  continuous linear injections, automorphism-twisted operator extensions, and completion
  identification of coinvariants.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Uniformity

namespace SchwartzBruhat

/-! ### Section 1: `G^1`-isotypes of a modulated group action on a complete Hausdorff LCS -/

section TwistedUnitAction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
variable (M : ModulatedGroup G) (ρ : ContLinAction G E) (ω : PontryaginDual M.unitSubgroup)

/-- Action of `M.unitSubgroup` on `E` obtained by restricting `ρ` and twisting by `ω`. -/
noncomputable def twistedUnitAction : ContLinAction M.unitSubgroup E :=
  (ρ.restrict M.unitSubgroup).twist ω

/-- Pointwise evaluation of `twistedUnitAction`. -/
@[simp] theorem twistedUnitAction_apply (g : M.unitSubgroup) (u : E) :
    twistedUnitAction M ρ ω g u = (ω g : ℂ) • ρ g u := rfl

/-- The `ℂ`-submodule of `ω`-isotype invariants in `E`, fixed by `g ↦ (ω g : ℂ) • ρ g`. -/
noncomputable def isotypeInvariants : Submodule ℂ E :=
  actionInvariants (twistedUnitAction M ρ ω).toMonoidHom

/-- Membership characterization of `isotypeInvariants M ρ ω`. -/
@[simp] theorem mem_isotypeInvariants_iff {u : E} :
    u ∈ isotypeInvariants M ρ ω ↔ ∀ g : M.unitSubgroup, (ω g : ℂ) • ρ g u = u :=
  mem_actionInvariants_iff (twistedUnitAction M ρ ω).toMonoidHom

/-- Characterization of `isotypeInvariants M ρ ω` via `(ω g)⁻¹`. -/
theorem mem_isotypeInvariants_iff_inv {u : E} :
    u ∈ isotypeInvariants M ρ ω ↔ ∀ g : M.unitSubgroup, ρ g u = (((ω g)⁻¹ : Circle) : ℂ) • u := by
  rw [mem_isotypeInvariants_iff]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · have hg := congrArg (fun v : E ↦ (((ω g)⁻¹ : Circle) : ℂ) • v) (h g)
    simpa only [smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul] using hg
  · rw [h g, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]

/-- Characterization of `isotypeInvariants M ρ ω` via `star (ω g : ℂ)`. -/
theorem mem_isotypeInvariants_iff_star {u : E} :
    u ∈ isotypeInvariants M ρ ω ↔ ∀ g : M.unitSubgroup, ρ g u = (star (ω g : ℂ)) • u := by
  rw [mem_isotypeInvariants_iff_inv]
  simp only [Circle.coe_inv_eq_conj, RCLike.star_def]

/-- `isotypeInvariants M ρ ω` is closed when `E` is Hausdorff. -/
theorem isClosed_isotypeInvariants [T2Space E] : IsClosed (isotypeInvariants M ρ ω : Set E) :=
  isClosed_actionInvariants (twistedUnitAction M ρ ω).toMonoidHom

end TwistedUnitAction

section TwistedUnitActionReg

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]

/-- Strong continuity of `ρ` implies strong continuity of `twistedUnitAction M ρ ω`. -/
theorem twistedUnitAction_isStronglyContinuous (M : ModulatedGroup G) (ρ : ContLinAction G E)
    (hρs : ρ.IsStronglyContinuous) (ω : PontryaginDual M.unitSubgroup) :
    ∀ u : E, Continuous (fun g : M.unitSubgroup ↦ (twistedUnitAction M ρ ω).toMonoidHom g u) :=
  (ContLinAction.isStronglyContinuous_iff _).mp ((hρs.restrict M.unitSubgroup).twist ω)

/-- Uniform continuity of `ρ` on `M.unitSubgroup` implies equicontinuity of
`twistedUnitAction M ρ ω`. -/
theorem twistedUnitAction_equicontinuous (M : ModulatedGroup G) (ρ : ContLinAction G E)
    (hρu : ρ.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
    (ω : PontryaginDual M.unitSubgroup) :
    ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ g : M.unitSubgroup, ∀ u ∈ V,
      (twistedUnitAction M ρ ω).toMonoidHom g u ∈ U := by
  intro U hU
  obtain ⟨V, hV, hVsub⟩ := (ContLinAction.isUniformlyContinuousOn_iff _ _).mp
    ((ContLinAction.restrict_isUniformlyContinuousOn_univ hρu).twist ω) U hU
  exact ⟨V, hV, fun g u hu ↦ hVsub g (Set.mem_univ g) u hu⟩

end TwistedUnitActionReg

section IsotypeInvariantsComplete

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [ContinuousConstSMul ℂ E]
  [T2Space E] [CompleteSpace E]

/-- `isotypeInvariants M ρ ω` is complete when `E` is complete and Hausdorff. -/
instance completeSpace_isotypeInvariants (M : ModulatedGroup G) (ρ : ContLinAction G E)
    (ω : PontryaginDual M.unitSubgroup) : CompleteSpace (isotypeInvariants M ρ ω) :=
  completeSpace_actionInvariants (twistedUnitAction M ρ ω).toMonoidHom

end IsotypeInvariantsComplete

section IsotypeAveraging

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρ : ContLinAction G E) (hρs : ρ.IsStronglyContinuous)
  (hρu : ρ.IsUniformlyContinuousOn (M.unitSubgroup : Set G)) (ω : PontryaginDual M.unitSubgroup)

/-- Continuous `ℂ`-linear `G^1`-isotype averaging projection `u ↦ ∫_{G^1} ω(g) • ρ(g) u dg`. -/
noncomputable def isotypeAverageOp : E →L[ℂ] E :=
  compactAverageOp (twistedUnitAction M ρ ω).toMonoidHom
    (twistedUnitAction_isStronglyContinuous M ρ hρs ω)
    (twistedUnitAction_equicontinuous M ρ hρu ω)

/-- Explicit locally convex Haar integral formula for `isotypeAverageOp`. -/
theorem isotypeAverageOp_apply [ContinuousSMul ℝ E] (u : E) :
    isotypeAverageOp M ρ hρs hρu ω u = lcsHaarIntegral M.unitSubgroup
      ⟨fun g : M.unitSubgroup ↦ (ω g : ℂ) • ρ g u,
        twistedUnitAction_isStronglyContinuous M ρ hρs ω u⟩ :=
  compactAverageOp_apply _ _ _ u

/-- Right invariance of `isotypeAverageOp` under the twisted unit-subgroup action. -/
theorem isotypeAverageOp_apply_act (g : M.unitSubgroup) (u : E) :
    isotypeAverageOp M ρ hρs hρu ω ((ω g : ℂ) • ρ g u) = isotypeAverageOp M ρ hρs hρu ω u :=
  compactAverageOp_apply_act _ _ _ g u

/-- Covariance of `isotypeAverageOp` under the action of `M.unitSubgroup`. -/
theorem isotypeAverageOp_apply_unit (g : M.unitSubgroup) (u : E) :
    isotypeAverageOp M ρ hρs hρu ω (ρ g u) =
      (((ω g)⁻¹ : Circle) : ℂ) • isotypeAverageOp M ρ hρs hρu ω u := by
  have h := isotypeAverageOp_apply_act M ρ hρs hρu ω g u
  rw [map_smul] at h
  have h' := congrArg (fun v : E ↦ (((ω g)⁻¹ : Circle) : ℂ) • v) h
  simpa only [smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul] using h'

/-- Left invariance of `isotypeAverageOp` under the twisted unit-subgroup action. -/
@[simp] theorem act_isotypeAverageOp_apply (g : M.unitSubgroup) (u : E) :
    (ω g : ℂ) • ρ g (isotypeAverageOp M ρ hρs hρu ω u) = isotypeAverageOp M ρ hρs hρu ω u :=
  act_compactAverageOp_apply (twistedUnitAction M ρ ω).toMonoidHom
    (twistedUnitAction_isStronglyContinuous M ρ hρs ω)
    (twistedUnitAction_equicontinuous M ρ hρu ω) g u

/-- Every value of `isotypeAverageOp` lies in `isotypeInvariants M ρ ω`. -/
theorem isotypeAverageOp_mem_invariants (u : E) :
    isotypeAverageOp M ρ hρs hρu ω u ∈ isotypeInvariants M ρ ω :=
  compactAverageOp_mem_invariants _ _ _ u

/-- `isotypeAverageOp` fixes every vector in `isotypeInvariants M ρ ω`. -/
@[simp] theorem isotypeAverageOp_of_mem_invariants {u : E} (hu : u ∈ isotypeInvariants M ρ ω) :
    isotypeAverageOp M ρ hρs hρu ω u = u :=
  compactAverageOp_apply_of_mem_invariants _ _ _ hu

/-- `isotypeAverageOp` is an idempotent continuous projection. -/
theorem isotypeAverageOp_idempotent : IsIdempotentElem (isotypeAverageOp M ρ hρs hρu ω) :=
  isIdempotentElem_compactAverageOp _ _ _

/-- The range of `isotypeAverageOp` equals `isotypeInvariants M ρ ω`. -/
@[simp] theorem range_isotypeAverageOp :
    (isotypeAverageOp M ρ hρs hρu ω).range = isotypeInvariants M ρ ω :=
  range_compactAverageOp _ _ _

/-- The kernel of `isotypeAverageOp` is closed in `E`. -/
theorem isClosed_ker_isotypeAverageOp : IsClosed ((isotypeAverageOp M ρ hρs hρu ω).ker : Set E) :=
  isClosed_ker_compactAverageOp _ _ _

/-- The maximal Hausdorff `ω`-isotype coinvariant space `E ⧸ (isotypeAverageOp ...).ker`. -/
noncomputable abbrev isotypeCoinvariants : Type _ :=
  E ⧸ (isotypeAverageOp M ρ hρs hρu ω).ker

/-- Canonical `ℂ`-linear topological isomorphism `isotypeCoinvariants ≃L[ℂ] isotypeInvariants`. -/
noncomputable def isotypeAverageEquiv :
    isotypeCoinvariants M ρ hρs hρu ω ≃L[ℂ] isotypeInvariants M ρ ω :=
  compactAverageEquiv (twistedUnitAction M ρ ω).toMonoidHom
    (twistedUnitAction_isStronglyContinuous M ρ hρs ω)
    (twistedUnitAction_equicontinuous M ρ hρu ω)

/-- Evaluating `isotypeAverageEquiv` on `Submodule.Quotient.mk u` yields `isotypeAverageOp`. -/
@[simp] theorem isotypeAverageEquiv_mk (u : E) :
    (isotypeAverageEquiv M ρ hρs hρu ω (Submodule.Quotient.mk u) : E) =
      isotypeAverageOp M ρ hρs hρu ω u :=
  compactAverageEquiv_mk _ _ _ u

/-- Evaluating `isotypeAverageEquiv` on a coset `mkQ u` recovers `isotypeAverageOp ... u`. -/
theorem isotypeAverageEquiv_mkQ (u : E) :
    (isotypeAverageEquiv M ρ hρs hρu ω ((isotypeAverageOp M ρ hρs hρu ω).ker.mkQ u) : E) =
      isotypeAverageOp M ρ hρs hρu ω u :=
  compactAverageEquiv_mkQ _ _ _ u

/-- The inverse of `isotypeAverageEquiv` sends an invariant vector to its quotient coset. -/
@[simp] theorem isotypeAverageEquiv_symm_apply (y : isotypeInvariants M ρ ω) :
    (isotypeAverageEquiv M ρ hρs hρu ω).symm y = (isotypeAverageOp M ρ hρs hρu ω).ker.mkQ y.1 :=
  compactAverageEquiv_symm_apply _ _ _ y

/-- The maximal Hausdorff `ω`-isotype coinvariant space is Hausdorff. -/
theorem t2Space_isotypeCoinvariants : T2Space (isotypeCoinvariants M ρ hρs hρu ω) :=
  (isotypeAverageEquiv M ρ hρs hρu ω).toHomeomorph.isEmbedding.t2Space

/-- Completeness of `isotypeCoinvariants` for `IsTopologicalAddGroup.rightUniformSpace`. -/
theorem completeSpace_isotypeCoinvariants :
    @CompleteSpace (isotypeCoinvariants M ρ hρs hρu ω)
      (IsTopologicalAddGroup.rightUniformSpace _) :=
  completeSpace_quotient_ker_compactAverageOp _ _ _

/-- The kernel of `isotypeAverageOp` equals the closure of the coboundary difference submodule. -/
theorem ker_isotypeAverageOp_eq_topologicalClosure :
    (isotypeAverageOp M ρ hρs hρu ω).ker =
      (coinvariantDiffSubmodule (twistedUnitAction M ρ ω).toMonoidHom).topologicalClosure :=
  ker_compactAverageOp_eq_topologicalClosure _ _ _

/-- Universal property of `isotypeCoinvariants M ρ hρs hρu ω` as the maximal Hausdorff quotient
of the `G^1`-coinvariants under `u ↦ (ω g : ℂ) • ρ g u`. -/
theorem isotypeCoinvariants_universal_factorization
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    (f : E →L[ℂ] F) (hf : ∀ (g : M.unitSubgroup) (u : E), f ((ω g : ℂ) • ρ g u) = f u) :
    ∃! g : isotypeCoinvariants M ρ hρs hρu ω →L[ℂ] F,
      g.comp (isotypeAverageOp M ρ hρs hρu ω).ker.mkQL = f :=
  coinvariant_universal_factorization (twistedUnitAction M ρ ω).toMonoidHom
    (twistedUnitAction_isStronglyContinuous M ρ hρs ω)
    (twistedUnitAction_equicontinuous M ρ hρu ω) f hf

/-- In every local Banach completion `p.LocalCompletion` of a complete Hausdorff locally convex
space `E`, `isotypeAverageOp` equals the normalized Bochner integral against any Haar measure `μ₁`
on `M.unitSubgroup`. -/
theorem toLocalCompletion_isotypeAverageOp_eq_normalized_bochner [ContinuousSMul ℝ E]
    (p : Seminorm ℝ E) (hp : Continuous p) (μ₁ : Measure M.unitSubgroup) [μ₁.IsHaarMeasure]
    (u : E) :
    p.toLocalCompletion (isotypeAverageOp M ρ hρs hρu ω u) =
      ((μ₁ Set.univ).toReal)⁻¹ •
        ∫ g : M.unitSubgroup, p.toLocalCompletion ((ω g : ℂ) • ρ g u) ∂μ₁ := by
  rw [isotypeAverageOp_apply]
  exact toLocalCompletion_lcsHaarIntegral_eq_normalized p hp μ₁ _

/-- Every continuous `ℂ`-linear functional on `E` evaluates `isotypeAverageOp` as the normalized
Bochner integral against any Haar measure `μ₁` on `M.unitSubgroup`. -/
theorem dual_complex_isotypeAverageOp_eq_normalized_bochner [ContinuousSMul ℝ E]
    (φ : StrongDual ℂ E) (μ₁ : Measure M.unitSubgroup) [μ₁.IsHaarMeasure] (u : E) :
    φ (isotypeAverageOp M ρ hρs hρu ω u) =
      ((μ₁ Set.univ).toReal)⁻¹ • ∫ g : M.unitSubgroup, φ ((ω g : ℂ) • ρ g u) ∂μ₁ := by
  rw [isotypeAverageOp_apply]
  exact dual_complex_lcsHaarIntegral_eq_normalized φ μ₁ _

end IsotypeAveraging

section IsotypeAveragingBanach

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- On a complex Banach space `B`, `isotypeAverageOp` agrees with the Bochner integral against
`TauCeti.haarProb M.unitSubgroup`. -/
theorem isotypeAverageOp_eq_bochner (M : ModulatedGroup G) (ρ : ContLinAction G B)
    (hρs : ρ.IsStronglyContinuous) (hρu : ρ.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
    (ω : PontryaginDual M.unitSubgroup) (u : B) :
    isotypeAverageOp M ρ hρs hρu ω u =
      ∫ g : M.unitSubgroup, (ω g : ℂ) • ρ g u ∂(TauCeti.haarProb M.unitSubgroup) := by
  rw [isotypeAverageOp_apply, lcsHaarIntegral_eq_bochner]
  rfl

/-- On a complex Banach space `B`, `isotypeAverageOp` equals the normalized Bochner integral
against any Haar measure `μ` on `M.unitSubgroup`. -/
theorem isotypeAverageOp_eq_normalized_bochner (M : ModulatedGroup G) (ρ : ContLinAction G B)
    (hρs : ρ.IsStronglyContinuous) (hρu : ρ.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
    (ω : PontryaginDual M.unitSubgroup) (μ : Measure M.unitSubgroup) [μ.IsHaarMeasure] (u : B) :
    isotypeAverageOp M ρ hρs hρu ω u =
      ((μ Set.univ).toReal)⁻¹ • ∫ g : M.unitSubgroup, (ω g : ℂ) • ρ g u ∂μ := by
  rw [isotypeAverageOp_eq_bochner, ← normalized_haar_eq_haarProb μ, integral_smul_measure,
    ENNReal.toReal_inv]

end IsotypeAveragingBanach

/-! ### Section 2: Functoriality, density, and operator extension along equivariant injections -/

section InducedInvariants

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [ContinuousConstSMul ℂ S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (ρE : ContLinAction G E)
  (i : S →L[ℂ] E) (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x))
  (ω : PontryaginDual M.unitSubgroup)

include hi_eq in
/-- Continuous `ℂ`-linear map on `ω`-isotype invariants induced by `i : S →L[ℂ] E`. -/
noncomputable def inducedInvariantsMap :
    isotypeInvariants M ρS ω →L[ℂ] isotypeInvariants M ρE ω where
  toLinearMap :=
    { toFun := fun x ↦ ⟨i x.1, (mem_isotypeInvariants_iff M ρE ω).mpr fun g ↦ by
        rw [← hi_eq g x.1, ← map_smul, (mem_isotypeInvariants_iff M ρS ω).mp x.2 g]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add i x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul i c x.1) }
  cont := (i.continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying value of `inducedInvariantsMap` in `E`. -/
@[simp] theorem coe_inducedInvariantsMap_apply (x : isotypeInvariants M ρS ω) :
    (inducedInvariantsMap M ρS ρE i hi_eq ω x : E) = i x.1 := rfl

/-- Injectivity of `i` implies injectivity of `inducedInvariantsMap`. -/
theorem injective_inducedInvariantsMap (hi_inj : Function.Injective i) :
    Function.Injective (inducedInvariantsMap M ρS ρE i hi_eq ω) :=
  fun _ _ h ↦ Subtype.ext (hi_inj (congrArg Subtype.val h))

include hi_eq in
/-- Preimage of `isotypeInvariants M ρE ω` under an injective `G^1`-equivariant `i : S →L[ℂ] E`. -/
theorem comap_isotypeInvariants (hi_inj : Function.Injective i) :
    (isotypeInvariants M ρE ω).comap i.toLinearMap = isotypeInvariants M ρS ω := by
  ext x
  simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe, mem_isotypeInvariants_iff]
  refine ⟨fun h g ↦ hi_inj ?_, fun h g ↦ ?_⟩
  · rw [map_smul, hi_eq g x]; exact h g
  · rw [← hi_eq g x, ← map_smul, h g]

end InducedInvariants

section InducedCoinvariants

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
  (ω : PontryaginDual M.unitSubgroup)

include hi_eq in
/-- A `G^1`-equivariant continuous `ℂ`-linear map intertwines `isotypeAverageOp`. -/
theorem isotypeAverageOp_comp_eq (x : S) :
    i (isotypeAverageOp M ρS hρSs hρSu ω x) = isotypeAverageOp M ρE hρEs hρEu ω (i x) :=
  DFunLike.congr_fun
    (compactAverageOp_intertwine (twistedUnitAction M ρS ω).toMonoidHom
      (twistedUnitAction_isStronglyContinuous M ρS hρSs ω)
      (twistedUnitAction_equicontinuous M ρS hρSu ω) (twistedUnitAction M ρE ω).toMonoidHom
      (twistedUnitAction_isStronglyContinuous M ρE hρEs ω)
      (twistedUnitAction_equicontinuous M ρE hρEu ω) i fun g y ↦ by
        change i ((ω g : ℂ) • ρS g y) = (ω g : ℂ) • ρE g (i y)
        rw [map_smul, hi_eq g y]) x

include hi_eq in
/-- Preimage of the averaging kernel under an injective `G^1`-equivariant `i : S →L[ℂ] E`. -/
theorem comap_ker_isotypeAverageOp (hi_inj : Function.Injective i) :
    (isotypeAverageOp M ρE hρEs hρEu ω).ker.comap i.toLinearMap =
      (isotypeAverageOp M ρS hρSs hρSu ω).ker := by
  ext x
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [← isotypeAverageOp_comp_eq M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω x, ← map_zero i,
    hi_inj.eq_iff]

include hi_eq in
/-- Continuous `ℂ`-linear map on `ω`-isotype coinvariants induced by `i : S →L[ℂ] E`. -/
noncomputable def inducedCoinvariantsMap :
    isotypeCoinvariants M ρS hρSs hρSu ω →L[ℂ] isotypeCoinvariants M ρE hρEs hρEu ω :=
  (isotypeAverageOp M ρS hρSs hρSu ω).ker.liftQL
    (((isotypeAverageOp M ρE hρEs hρEu ω).ker.mkQL).comp i)
    (fun x hx ↦ by
      change (isotypeAverageOp M ρE hρEs hρEu ω).ker.mkQ (i x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe,
        ← isotypeAverageOp_comp_eq M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω x]
      have hx0 : isotypeAverageOp M ρS hρSs hρSu ω x = 0 := hx
      rw [hx0, map_zero])

/-- Evaluating `inducedCoinvariantsMap` on `Submodule.Quotient.mk x`. -/
@[simp] theorem inducedCoinvariantsMap_mk (x : S) :
    inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (i x) := rfl

/-- Evaluating `inducedCoinvariantsMap` on a coset `mkQ x`. -/
theorem inducedCoinvariantsMap_mkQ (x : S) :
    inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω
        ((isotypeAverageOp M ρS hρSs hρSu ω).ker.mkQ x) =
      (isotypeAverageOp M ρE hρEs hρEu ω).ker.mkQ (i x) := rfl

/-- Naturality of `isotypeAverageEquiv` for `inducedCoinvariantsMap` and `inducedInvariantsMap`. -/
theorem isotypeAverageEquiv_inducedCoinvariantsMap (q : isotypeCoinvariants M ρS hρSs hρSu ω) :
    isotypeAverageEquiv M ρE hρEs hρEu ω
        (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω q) =
      inducedInvariantsMap M ρS ρE i hi_eq ω (isotypeAverageEquiv M ρS hρSs hρSu ω q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply Subtype.ext
  rw [inducedCoinvariantsMap_mk, isotypeAverageEquiv_mk, coe_inducedInvariantsMap_apply,
    isotypeAverageEquiv_mk, isotypeAverageOp_comp_eq M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω x]

/-- Injectivity of `i` implies injectivity of `inducedCoinvariantsMap`. -/
theorem injective_inducedCoinvariantsMap (hi_inj : Function.Injective i) :
    Function.Injective (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω) := by
  intro q₁ q₂ hq
  apply (isotypeAverageEquiv M ρS hρSs hρSu ω).injective
  apply injective_inducedInvariantsMap M ρS ρE i hi_eq ω hi_inj
  rw [← isotypeAverageEquiv_inducedCoinvariantsMap, ← isotypeAverageEquiv_inducedCoinvariantsMap,
    hq]

include hρSs hρSu hρEs hρEu in
/-- Dense range of `i` implies dense range of `inducedInvariantsMap`. -/
theorem denseRange_inducedInvariantsMap (hi_dense : DenseRange i) :
    DenseRange (inducedInvariantsMap M ρS ρE i hi_eq ω) := by
  let πE : E → isotypeInvariants M ρE ω :=
    fun u ↦ ⟨isotypeAverageOp M ρE hρEs hρEu ω u, isotypeAverageOp_mem_invariants _ _ _ _ _ u⟩
  have hπE_surj : Function.Surjective πE :=
    fun y ↦ ⟨y.1, Subtype.ext (isotypeAverageOp_of_mem_invariants _ _ _ _ _ y.2)⟩
  have hcomp : DenseRange (πE ∘ i) :=
    hπE_surj.denseRange.comp hi_dense ((isotypeAverageOp M ρE hρEs hρEu ω).continuous.subtype_mk _)
  refine hcomp.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨isotypeAverageOp M ρS hρSs hρSu ω x, isotypeAverageOp_mem_invariants _ _ _ _ _ x⟩,
    Subtype.ext (isotypeAverageOp_comp_eq M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω x)⟩

/-- Dense range of `i` implies dense range of `inducedCoinvariantsMap`. -/
theorem denseRange_inducedCoinvariantsMap (hi_dense : DenseRange i) :
    DenseRange (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω) := by
  have hcomp : DenseRange (((isotypeAverageOp M ρE hρEs hρEu ω).ker.mkQL : E → _) ∘ i) :=
    (Submodule.Quotient.mk_surjective _).denseRange.comp hi_dense
      (isotypeAverageOp M ρE hρEs hρEu ω).ker.mkQL.continuous
  refine hcomp.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨Submodule.Quotient.mk x, rfl⟩

end InducedCoinvariants

section InducedSubspaceDef

variable {S E : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
  [AddCommGroup E] [Module ℂ E]

/-- Type synonym for `P ≤ S` with the uniformity and topology induced from `E` along `i ∘ val`. -/
def InducedSubspace [TopologicalSpace E] (_i : S →L[ℂ] E) (P : Submodule ℂ S) : Type _ := P

namespace InducedSubspace

/-- View an element of `P` as an element of `InducedSubspace i P`. -/
def ofSubtype [TopologicalSpace E] {i : S →L[ℂ] E} {P : Submodule ℂ S} (x : P) :
    InducedSubspace i P := x

/-- Recover the underlying element of `P` from `InducedSubspace i P`. -/
def toSubtype [TopologicalSpace E] {i : S →L[ℂ] E} {P : Submodule ℂ S}
    (x : InducedSubspace i P) : P := x

/-- Round-trip `toSubtype (ofSubtype x) = x`. -/
@[simp] theorem toSubtype_ofSubtype [TopologicalSpace E] {i : S →L[ℂ] E} {P : Submodule ℂ S}
    (x : P) : (ofSubtype (i := i) x).toSubtype = x := rfl

/-- Round-trip `ofSubtype (toSubtype x) = x`. -/
@[simp] theorem ofSubtype_toSubtype [TopologicalSpace E] {i : S →L[ℂ] E} {P : Submodule ℂ S}
    (x : InducedSubspace i P) : ofSubtype (i := i) x.toSubtype = x := rfl

/-- Extensionality for elements of `InducedSubspace i P`. -/
@[ext] theorem ext [TopologicalSpace E] {i : S →L[ℂ] E} {P : Submodule ℂ S}
    {x y : InducedSubspace i P} (h : x.toSubtype.1 = y.toSubtype.1) : x = y := Subtype.ext h

/-- Additive commutative group structure on `InducedSubspace i P`. -/
instance instAddCommGroup [TopologicalSpace E] (i : S →L[ℂ] E) (P : Submodule ℂ S) :
    AddCommGroup (InducedSubspace i P) := inferInstanceAs (AddCommGroup P)

/-- `ℂ`-module structure on `InducedSubspace i P`. -/
instance instModule [TopologicalSpace E] (i : S →L[ℂ] E) (P : Submodule ℂ S) :
    Module ℂ (InducedSubspace i P) := inferInstanceAs (Module ℂ P)

/-- Pullback uniformity on `InducedSubspace i P` from `E` along `x ↦ i x.toSubtype.1`. -/
instance instUniformSpace [UniformSpace E] (i : S →L[ℂ] E) (P : Submodule ℂ S) :
    UniformSpace (InducedSubspace i P) :=
  UniformSpace.comap (fun x : InducedSubspace i P ↦ i x.toSubtype.1) inferInstance

/-- Compatibility of addition with the induced uniformity on `InducedSubspace i P`. -/
instance instIsUniformAddGroup [UniformSpace E] [IsUniformAddGroup E]
    (i : S →L[ℂ] E) (P : Submodule ℂ S) : IsUniformAddGroup (InducedSubspace i P) :=
  IsUniformAddGroup.comap
    (i.toLinearMap.toAddMonoidHom.comp P.subtype.toAddMonoidHom : InducedSubspace i P →+ E)

/-- Joint continuity of complex scalar multiplication on `InducedSubspace i P`. -/
instance instContinuousSMul [UniformSpace E] [ContinuousSMul ℂ E]
    (i : S →L[ℂ] E) (P : Submodule ℂ S) : ContinuousSMul ℂ (InducedSubspace i P) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ?_
    have hEq : ((fun x : InducedSubspace i P ↦ i x.toSubtype.1) ∘
        fun p : ℂ × InducedSubspace i P ↦ p.1 • p.2) = fun p ↦ p.1 • i p.2.toSubtype.1 := by
      ext ⟨c, x⟩; exact map_smul i c x.toSubtype.1
    have hval : Continuous (fun x : InducedSubspace i P ↦ i x.toSubtype.1) :=
      continuous_induced_dom
    rw [hEq]
    exact continuous_fst.smul (hval.comp continuous_snd)

/-- Uniform continuity of constant complex scalar multiplication on `InducedSubspace i P`. -/
instance instUniformContinuousConstSMul [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousConstSMul ℂ E] (i : S →L[ℂ] E) (P : Submodule ℂ S) :
    UniformContinuousConstSMul ℂ (InducedSubspace i P) := by
  have _ : UniformContinuousConstSMul ℂ E := uniformContinuousConstSMul_of_continuousConstSMul ℂ E
  exact IsUniformInducing.uniformContinuousConstSMul
    (f := fun x : InducedSubspace i P ↦ i x.toSubtype.1) ⟨rfl⟩ fun c x ↦ map_smul i c x.toSubtype.1

/-- Hausdorffness of `InducedSubspace i P` when `i` is injective and `E` is Hausdorff. -/
theorem t2Space [UniformSpace E] [T2Space E] (i : S →L[ℂ] E) (hi_inj : Function.Injective i)
    (P : Submodule ℂ S) : T2Space (InducedSubspace i P) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h ↦ ext (hi_inj h)⟩

/-- Pulling back `InducedSubspace i P` along a continuous `ℂ`-linear equivalence `e : A ≃L[ℂ] P`. -/
def congrCLM {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [UniformSpace E] (i : S →L[ℂ] E) (P : Submodule ℂ S) (e : A ≃L[ℂ] P) :
    InducedSubspace (i.comp (P.subtypeL.comp e.toContinuousLinearMap)) (⊤ : Submodule ℂ A) ≃L[ℂ]
      InducedSubspace i P where
  toLinearEquiv :=
    { toFun := fun z ↦ ofSubtype (e z.toSubtype.1)
      invFun := fun x ↦ ofSubtype ⟨e.symm x.toSubtype, Submodule.mem_top⟩
      left_inv := fun z ↦ ext (e.symm_apply_apply z.toSubtype.1)
      right_inv := fun x ↦ ext (congrArg Subtype.val (e.apply_symm_apply x.toSubtype))
      map_add' := fun z₁ z₂ ↦ ext (congrArg Subtype.val (map_add e z₁.toSubtype.1 z₂.toSubtype.1))
      map_smul' := fun c z ↦ ext (congrArg Subtype.val (map_smul e c z.toSubtype.1)) }
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    change Continuous (fun x : InducedSubspace i P ↦
      (i.comp (P.subtypeL.comp e.toContinuousLinearMap)) (e.symm x.toSubtype))
    have hEq : (fun x : InducedSubspace i P ↦
        (i.comp (P.subtypeL.comp e.toContinuousLinearMap)) (e.symm x.toSubtype)) =
        fun x ↦ i x.toSubtype.1 := by
      ext x
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, Submodule.coe_subtypeL, Submodule.coe_subtype,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hEq]
    exact continuous_induced_dom

/-- Forward evaluation of `InducedSubspace.congrCLM`. -/
@[simp] theorem congrCLM_apply {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [UniformSpace E] (i : S →L[ℂ] E) (P : Submodule ℂ S) (e : A ≃L[ℂ] P)
    (z : InducedSubspace (i.comp (P.subtypeL.comp e.toContinuousLinearMap))
      (⊤ : Submodule ℂ A)) :
    (congrCLM i P e z).toSubtype = e z.toSubtype.1 := rfl

/-- Inverse evaluation of `InducedSubspace.congrCLM`. -/
@[simp] theorem congrCLM_symm_apply {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [UniformSpace E] (i : S →L[ℂ] E) (P : Submodule ℂ S) (e : A ≃L[ℂ] P)
    (x : InducedSubspace i P) :
    ((congrCLM i P e).symm x).toSubtype.1 = e.symm x.toSubtype := rfl

/-- Restrict an automorphism `Mχ : S ≃L[ℂ] S` mapping `P` onto `Q` and continuous in both
directions for the `E`-subspace topology to `InducedSubspace i P ≃L[ℂ] InducedSubspace i Q`. -/
def twistEquiv [UniformSpace E] (i : S →L[ℂ] E) (P Q : Submodule ℂ S) (Mχ : S ≃L[ℂ] S)
    (hmap : P.map Mχ.toLinearMap = Q)
    (hM_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) Mχ)
    (hM_inv_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) Mχ.symm) :
    InducedSubspace i P ≃L[ℂ] InducedSubspace i Q where
  toLinearEquiv :=
    { toFun := fun x ↦ ofSubtype ⟨Mχ x.toSubtype.1, hmap ▸ Submodule.mem_map_of_mem x.toSubtype.2⟩
      invFun := fun y ↦ ofSubtype ⟨Mχ.symm y.toSubtype.1, by
        have hy : y.toSubtype.1 ∈ P.map Mχ.toLinearMap := hmap.symm ▸ y.toSubtype.2
        rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
        have hx' : Mχ.symm y.toSubtype.1 = x := by
          rw [← hxy]
          exact Mχ.symm_apply_apply x
        exact hx' ▸ hx⟩
      left_inv := fun x ↦ ext (Mχ.symm_apply_apply x.toSubtype.1)
      right_inv := fun y ↦ ext (Mχ.apply_symm_apply y.toSubtype.1)
      map_add' := fun x₁ x₂ ↦ ext (map_add Mχ x₁.toSubtype.1 x₂.toSubtype.1)
      map_smul' := fun c x ↦ ext (map_smul Mχ c x.toSubtype.1) }
  continuous_toFun := by
    have hsub : @Continuous (InducedSubspace i P) S inferInstance
        (TopologicalSpace.induced i inferInstance) (fun x ↦ x.toSubtype.1) :=
      continuous_induced_rng.mpr continuous_induced_dom
    have hi_ind : @Continuous S E (TopologicalSpace.induced i inferInstance) inferInstance i :=
      continuous_induced_dom
    exact continuous_induced_rng.mpr <|
      @Continuous.comp _ S E _ (TopologicalSpace.induced i inferInstance) _ _ _ hi_ind
        (@Continuous.comp _ S S _ (TopologicalSpace.induced i inferInstance)
          (TopologicalSpace.induced i inferInstance) _ _ hM_cont hsub)
  continuous_invFun := by
    have hsub : @Continuous (InducedSubspace i Q) S inferInstance
        (TopologicalSpace.induced i inferInstance) (fun y ↦ y.toSubtype.1) :=
      continuous_induced_rng.mpr continuous_induced_dom
    have hi_ind : @Continuous S E (TopologicalSpace.induced i inferInstance) inferInstance i :=
      continuous_induced_dom
    exact continuous_induced_rng.mpr <|
      @Continuous.comp _ S E _ (TopologicalSpace.induced i inferInstance) _ _ _ hi_ind
        (@Continuous.comp _ S S _ (TopologicalSpace.induced i inferInstance)
          (TopologicalSpace.induced i inferInstance) _ _ hM_inv_cont hsub)

/-- Underlying vector of `InducedSubspace.twistEquiv`. -/
@[simp] theorem twistEquiv_coe [UniformSpace E] (i : S →L[ℂ] E) (P Q : Submodule ℂ S)
    (Mχ : S ≃L[ℂ] S) (hmap : P.map Mχ.toLinearMap = Q)
    (hM_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) Mχ)
    (hM_inv_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) Mχ.symm)
    (x : InducedSubspace i P) :
    (twistEquiv i P Q Mχ hmap hM_cont hM_inv_cont x).toSubtype.1 = Mχ x.toSubtype.1 := rfl

/-- Underlying vector of `(InducedSubspace.twistEquiv ...).symm`. -/
@[simp] theorem twistEquiv_symm_coe [UniformSpace E] (i : S →L[ℂ] E) (P Q : Submodule ℂ S)
    (Mχ : S ≃L[ℂ] S) (hmap : P.map Mχ.toLinearMap = Q)
    (hM_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) Mχ)
    (hM_inv_cont : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) Mχ.symm)
    (y : InducedSubspace i Q) :
    ((twistEquiv i P Q Mχ hmap hM_cont hM_inv_cont).symm y).toSubtype.1 =
      Mχ.symm y.toSubtype.1 := rfl

end InducedSubspace

end InducedSubspaceDef

section ExtendOfInduced

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousConstSMul ℂ E] [T2Space E] [CompleteSpace E]

/-- Canonical continuous `ℂ`-linear map from `InducedSubspace i ⊤` to `E`. -/
def inducedTopToAmbient (i : S →L[ℂ] E) : InducedSubspace i (⊤ : Submodule ℂ S) →L[ℂ] E where
  toLinearMap := i.toLinearMap.comp (⊤ : Submodule ℂ S).subtype
  cont := continuous_induced_dom

/-- Unique continuous `ℂ`-linear extension to `E` of an induced-continuous operator `T : S →L[ℂ] S`
along a dense continuous `ℂ`-linear map `i : S →L[ℂ] E`. -/
noncomputable def extendOfInduced (i : S →L[ℂ] E) (_hi_dense : DenseRange i) (T : S →L[ℂ] S)
    (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) T) : E →L[ℂ] E :=
  let f : InducedSubspace i (⊤ : Submodule ℂ S) →L[ℂ] E :=
    { toLinearMap := (i.toLinearMap.comp T.toLinearMap).comp (⊤ : Submodule ℂ S).subtype
      cont := by
        have hsub : @Continuous (InducedSubspace i (⊤ : Submodule ℂ S)) S inferInstance
            (TopologicalSpace.induced i inferInstance) (fun x ↦ x.toSubtype.1) :=
          continuous_induced_rng.mpr continuous_induced_dom
        have hi_ind : @Continuous S E (TopologicalSpace.induced i inferInstance) inferInstance i :=
          continuous_induced_dom
        exact @Continuous.comp _ S E _ (TopologicalSpace.induced i inferInstance) _ _ _ hi_ind
          (@Continuous.comp _ S S _ (TopologicalSpace.induced i inferInstance)
            (TopologicalSpace.induced i inferInstance) _ _ hT_ind hsub) }
  ContinuousLinearMap.extend f (inducedTopToAmbient i)

/-- On the image of `i`, `extendOfInduced` agrees with `i ∘ T`. -/
@[simp] theorem extendOfInduced_apply (i : S →L[ℂ] E) (hi_dense : DenseRange i) (T : S →L[ℂ] S)
    (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) T) (x : S) :
    extendOfInduced i hi_dense T hT_ind (i x) = i (T x) := by
  have hdense : DenseRange (inducedTopToAmbient i) := by
    refine hi_dense.mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨InducedSubspace.ofSubtype ⟨y, Submodule.mem_top⟩, rfl⟩
  exact ContinuousLinearMap.extend_eq _ hdense ⟨rfl⟩
    (InducedSubspace.ofSubtype ⟨x, Submodule.mem_top⟩)

/-- Uniqueness of `extendOfInduced` among continuous `ℂ`-linear extensions along `i`. -/
theorem extendOfInduced_unique (i : S →L[ℂ] E) (hi_dense : DenseRange i) (T : S →L[ℂ] S)
    (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) T)
    (F : E →L[ℂ] E) (hF : ∀ x : S, F (i x) = i (T x)) :
    F = extendOfInduced i hi_dense T hT_ind := by
  ext u
  refine hi_dense.induction_on u
    (isClosed_eq F.continuous (extendOfInduced i hi_dense T hT_ind).continuous) fun x ↦ ?_
  rw [hF x, extendOfInduced_apply]

/-- Twisted `M.unitSubgroup`-equivariance of `extendOfInduced` along a module-preserving
automorphism `α : G ≃ₜ* G`. -/
theorem extendOfInduced_equivariant {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : ModulatedGroup G) (ρS : ContLinAction G S)
    (ρE : ContLinAction G E) (i : S →L[ℂ] E) (hi_dense : DenseRange i)
    (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x)) (T : S →L[ℂ] S)
    (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) T)
    (α : G ≃ₜ* G) (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g)
    (hT_eq : ∀ (g : M.unitSubgroup) (x : S), T (ρS g x) = ρS (α g) (T x))
    (g : M.unitSubgroup) (u : E) :
    extendOfInduced i hi_dense T hT_ind (ρE g u) =
      ρE (α g) (extendOfInduced i hi_dense T hT_ind u) := by
  let Tbar := extendOfInduced i hi_dense T hT_ind
  refine hi_dense.induction_on u (isClosed_eq (Tbar.continuous.comp (ρE g).continuous)
    ((ρE (α g)).continuous.comp Tbar.continuous)) fun x ↦ ?_
  let g' : M.unitSubgroup := M.autRestrictUnit α hα g
  have hg' : (g' : G) = α g := M.coe_autRestrictUnit_apply α hα g
  change Tbar (ρE g (i x)) = ρE (α g) (Tbar (i x))
  rw [← hi_eq g x, extendOfInduced_apply, extendOfInduced_apply, hT_eq g x, ← hg', hi_eq g' (T x)]

/-- Twisted `G`-equivariance of `extendOfInduced` along `α : G ≃ₜ* G` on all of `G`. -/
theorem extendOfInduced_equivariant_all {G : Type*} [Group G] [TopologicalSpace G]
    (ρS : ContLinAction G S) (ρE : ContLinAction G E) (i : S →L[ℂ] E) (hi_dense : DenseRange i)
    (hi_eq : ∀ (g : G) (x : S), i (ρS g x) = ρE g (i x)) (T : S →L[ℂ] S)
    (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
      (TopologicalSpace.induced i inferInstance) T)
    (α : G ≃ₜ* G) (hT_eq : ∀ (g : G) (x : S), T (ρS g x) = ρS (α g) (T x)) (g : G) (u : E) :
    extendOfInduced i hi_dense T hT_ind (ρE g u) =
      ρE (α g) (extendOfInduced i hi_dense T hT_ind u) := by
  let Tbar := extendOfInduced i hi_dense T hT_ind
  refine hi_dense.induction_on u (isClosed_eq (Tbar.continuous.comp (ρE g).continuous)
    ((ρE (α g)).continuous.comp Tbar.continuous)) fun x ↦ ?_
  change Tbar (ρE g (i x)) = ρE (α g) (Tbar (i x))
  rw [← hi_eq g x, extendOfInduced_apply, extendOfInduced_apply, hT_eq g x, hi_eq (α g) (T x)]

end ExtendOfInduced

section AutPushOperators

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

section AutInvariants

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
variable (M : ModulatedGroup G) (ρ : ContLinAction G E) (α : G ≃ₜ* G)
  (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) (F : E →L[ℂ] E)
  (hF : ∀ (g : M.unitSubgroup) (u : E), F (ρ g u) = ρ (α g) (F u))
  (ω : PontryaginDual M.unitSubgroup)

include hF in
/-- A twisted-equivariant operator `F : E →L[ℂ] E` maps `ω`-invariants into `α_* ω`-invariants. -/
theorem map_isotypeInvariants_autPushChar {u : E} (hu : u ∈ isotypeInvariants M ρ ω) :
    F u ∈ isotypeInvariants M ρ (M.autPushChar α hα ω) := by
  rw [mem_isotypeInvariants_iff]
  intro h
  let g : M.unitSubgroup := (M.autRestrictUnit α hα).symm h
  have hhg : α g = (h : G) := congrArg Subtype.val ((M.autRestrictUnit α hα).apply_symm_apply h)
  rw [M.autPushChar_apply α hα ω h, ← hhg, ← hF g u, ← map_smul,
    (mem_isotypeInvariants_iff M ρ ω).mp hu g]

include F hF in
/-- Continuous `ℂ`-linear map on `G^1`-isotype invariants induced by `F : E →L[ℂ] E`. -/
noncomputable def inducedAutInvariantsOp :
    isotypeInvariants M ρ ω →L[ℂ] isotypeInvariants M ρ (M.autPushChar α hα ω) where
  toLinearMap :=
    { toFun := fun u ↦ ⟨F u.1, map_isotypeInvariants_autPushChar M ρ α hα F hF ω u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add F u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul F c u.1) }
  cont := (F.continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying value of `inducedAutInvariantsOp` in `E`. -/
@[simp] theorem coe_inducedAutInvariantsOp_apply (u : isotypeInvariants M ρ ω) :
    (inducedAutInvariantsOp M ρ α hα F hF ω u : E) = F u.1 := rfl

end AutInvariants

section AutCoinvariants

variable [MeasurableSpace G] [BorelSpace G]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρ : ContLinAction G E) (hρs : ρ.IsStronglyContinuous)
  (hρu : ρ.IsUniformlyContinuousOn (M.unitSubgroup : Set G)) (α : G ≃ₜ* G)
  (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) (F : E →L[ℂ] E)
  (hF : ∀ (g : M.unitSubgroup) (u : E), F (ρ g u) = ρ (α g) (F u))
  (ω : PontryaginDual M.unitSubgroup)

include hF in
/-- A twisted-equivariant `F : E →L[ℂ] E` intertwines the `ω`- and `α_* ω`-averaging operators. -/
theorem map_isotypeAverageOp_autPushChar (u : E) :
    F (isotypeAverageOp M ρ hρs hρu ω u) =
      isotypeAverageOp M ρ hρs hρu (M.autPushChar α hα ω) (F u) :=
  DFunLike.congr_fun
    (compactAverageOp_intertwine_mulEquiv (twistedUnitAction M ρ ω).toMonoidHom
      (twistedUnitAction_isStronglyContinuous M ρ hρs ω)
      (twistedUnitAction_equicontinuous M ρ hρu ω)
      (twistedUnitAction M ρ (M.autPushChar α hα ω)).toMonoidHom
      (twistedUnitAction_isStronglyContinuous M ρ hρs (M.autPushChar α hα ω))
      (twistedUnitAction_equicontinuous M ρ hρu (M.autPushChar α hα ω))
      (M.autRestrictUnit α hα) F fun g v ↦ by
        change F ((ω g : ℂ) • ρ g v) =
          (M.autPushChar α hα ω (M.autRestrictUnit α hα g) : ℂ) •
            ρ (M.autRestrictUnit α hα g) (F v)
        rw [M.autPushChar_apply, (M.autRestrictUnit α hα).symm_apply_apply,
          M.coe_autRestrictUnit_apply, map_smul, hF g v]) u

include F hF in
/-- Continuous `ℂ`-linear map on `G^1`-isotype coinvariants induced by `F : E →L[ℂ] E`. -/
noncomputable def inducedAutCoinvariantsOp :
    isotypeCoinvariants M ρ hρs hρu ω →L[ℂ]
      isotypeCoinvariants M ρ hρs hρu (M.autPushChar α hα ω) :=
  (isotypeAverageOp M ρ hρs hρu ω).ker.liftQL
    (((isotypeAverageOp M ρ hρs hρu (M.autPushChar α hα ω)).ker.mkQL).comp F)
    (fun u hu ↦ by
      change (isotypeAverageOp M ρ hρs hρu (M.autPushChar α hα ω)).ker.mkQ (F u) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, ← map_isotypeAverageOp_autPushChar M ρ hρs hρu α hα F hF ω u]
      have hu0 : isotypeAverageOp M ρ hρs hρu ω u = 0 := hu
      rw [hu0, map_zero])

/-- Evaluating `inducedAutCoinvariantsOp` on `Submodule.Quotient.mk u`. -/
@[simp] theorem inducedAutCoinvariantsOp_mk (u : E) :
    inducedAutCoinvariantsOp M ρ hρs hρu α hα F hF ω (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (F u) := rfl

/-- Evaluating `inducedAutCoinvariantsOp` on a coset `mkQ u`. -/
theorem inducedAutCoinvariantsOp_mkQ (u : E) :
    inducedAutCoinvariantsOp M ρ hρs hρu α hα F hF ω ((isotypeAverageOp M ρ hρs hρu ω).ker.mkQ u) =
      (isotypeAverageOp M ρ hρs hρu (M.autPushChar α hα ω)).ker.mkQ (F u) := rfl

/-- Commutativity of `inducedAutCoinvariantsOp` and `inducedAutInvariantsOp` via
`isotypeAverageEquiv`. -/
theorem isotypeAverageEquiv_inducedAutCoinvariantsOp (q : isotypeCoinvariants M ρ hρs hρu ω) :
    isotypeAverageEquiv M ρ hρs hρu (M.autPushChar α hα ω)
        (inducedAutCoinvariantsOp M ρ hρs hρu α hα F hF ω q) =
      inducedAutInvariantsOp M ρ α hα F hF ω (isotypeAverageEquiv M ρ hρs hρu ω q) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply Subtype.ext
  rw [inducedAutCoinvariantsOp_mk, isotypeAverageEquiv_mk, coe_inducedAutInvariantsOp_apply,
    isotypeAverageEquiv_mk, map_isotypeAverageOp_autPushChar M ρ hρs hρu α hα F hF ω u]

/-- Uniqueness of `inducedAutCoinvariantsOp` from commutation with quotient projections. -/
theorem inducedAutCoinvariantsOp_unique_mk
    (L : isotypeCoinvariants M ρ hρs hρu ω →L[ℂ]
      isotypeCoinvariants M ρ hρs hρu (M.autPushChar α hα ω))
    (hL : ∀ u : E, L (Submodule.Quotient.mk u) = Submodule.Quotient.mk (F u)) :
    L = inducedAutCoinvariantsOp M ρ hρs hρu α hα F hF ω := by
  ext q
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hL u

/-- Uniqueness of `inducedAutCoinvariantsOp` from commutation with `isotypeAverageEquiv`. -/
theorem inducedAutCoinvariantsOp_unique_equiv
    (L : isotypeCoinvariants M ρ hρs hρu ω →L[ℂ]
      isotypeCoinvariants M ρ hρs hρu (M.autPushChar α hα ω))
    (hL : ∀ q : isotypeCoinvariants M ρ hρs hρu ω,
      isotypeAverageEquiv M ρ hρs hρu (M.autPushChar α hα ω) (L q) =
        inducedAutInvariantsOp M ρ α hα F hF ω (isotypeAverageEquiv M ρ hρs hρu ω q)) :
    L = inducedAutCoinvariantsOp M ρ hρs hρu α hα F hF ω := by
  ext q
  apply (isotypeAverageEquiv M ρ hρs hρu (M.autPushChar α hα ω)).injective
  rw [hL q, isotypeAverageEquiv_inducedAutCoinvariantsOp]

end AutCoinvariants

section ExtendedAutOperators

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousConstSMul ℂ E] [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (ρE : ContLinAction G E)
  (i : S →L[ℂ] E) (hi_dense : DenseRange i)
  (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x)) (T : S →L[ℂ] S)
  (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) T)
  (α : G ≃ₜ* G) (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g)
  (hT_eq : ∀ (g : M.unitSubgroup) (x : S), T (ρS g x) = ρS (α g) (T x))
  (ω : PontryaginDual M.unitSubgroup)

include ρS i hi_dense hi_eq T hT_ind hT_eq in
/-- Continuous `ℂ`-linear map on `G^1`-isotype invariants of `E` induced by `extendOfInduced`. -/
noncomputable def extendedAutInvariantsOp :
    isotypeInvariants M ρE ω →L[ℂ] isotypeInvariants M ρE (M.autPushChar α hα ω) :=
  inducedAutInvariantsOp M ρE α hα (extendOfInduced i hi_dense T hT_ind)
    (extendOfInduced_equivariant M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq) ω

/-- Underlying value of `extendedAutInvariantsOp` in `E`. -/
@[simp] theorem coe_extendedAutInvariantsOp_apply (u : isotypeInvariants M ρE ω) :
    (extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω u : E) =
      extendOfInduced i hi_dense T hT_ind u.1 := rfl

/-- `extendedAutInvariantsOp` extends `inducedAutInvariantsOp` along `inducedInvariantsMap`. -/
theorem extendedAutInvariantsOp_inducedInvariantsMap [ContinuousConstSMul ℂ S]
    (x : isotypeInvariants M ρS ω) :
    extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω
        (inducedInvariantsMap M ρS ρE i hi_eq ω x) =
      inducedInvariantsMap M ρS ρE i hi_eq (M.autPushChar α hα ω)
        (inducedAutInvariantsOp M ρS α hα T hT_eq ω x) :=
  Subtype.ext (extendOfInduced_apply i hi_dense T hT_ind x.1)

include hi_dense hT_ind in
/-- Continuity of `inducedAutInvariantsOp` with respect to the subspace topologies induced from
`isotypeInvariants M ρE ω` and `isotypeInvariants M ρE (M.autPushChar α hα ω)` along
`inducedInvariantsMap` (Lemma D.2.2.1(4)). -/
theorem inducedAutInvariantsOp_continuous_induced [ContinuousConstSMul ℂ S] :
    @Continuous (isotypeInvariants M ρS ω) (isotypeInvariants M ρS (M.autPushChar α hα ω))
      (TopologicalSpace.induced (inducedInvariantsMap M ρS ρE i hi_eq ω) inferInstance)
      (TopologicalSpace.induced (inducedInvariantsMap M ρS ρE i hi_eq (M.autPushChar α hα ω))
        inferInstance)
      (inducedAutInvariantsOp M ρS α hα T hT_eq ω) := by
  let _ : TopologicalSpace (isotypeInvariants M ρS ω) :=
    TopologicalSpace.induced (inducedInvariantsMap M ρS ρE i hi_eq ω) inferInstance
  let _ : TopologicalSpace (isotypeInvariants M ρS (M.autPushChar α hα ω)) :=
    TopologicalSpace.induced (inducedInvariantsMap M ρS ρE i hi_eq (M.autPushChar α hα ω))
      inferInstance
  refine continuous_induced_rng.mpr ?_
  have hfun : ((inducedInvariantsMap M ρS ρE i hi_eq (M.autPushChar α hα ω)) ∘
      (inducedAutInvariantsOp M ρS α hα T hT_eq ω)) =
      (extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω) ∘
        (inducedInvariantsMap M ρS ρE i hi_eq ω) :=
    funext fun x ↦
      (extendedAutInvariantsOp_inducedInvariantsMap M ρS ρE i hi_dense hi_eq T hT_ind α hα
        hT_eq ω x).symm
  rw [hfun]
  exact (extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω).continuous.comp
    continuous_induced_dom

end ExtendedAutOperators

section ExtendedAutCoinvariantsBasic

variable [MeasurableSpace G] [BorelSpace G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (ρE : ContLinAction G E)
  (hρEs : ρE.IsStronglyContinuous) (hρEu : ρE.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
  (i : S →L[ℂ] E) (hi_dense : DenseRange i)
  (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x)) (T : S →L[ℂ] S)
  (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) T)
  (α : G ≃ₜ* G) (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g)
  (hT_eq : ∀ (g : M.unitSubgroup) (x : S), T (ρS g x) = ρS (α g) (T x))
  (ω : PontryaginDual M.unitSubgroup)

include ρS i hi_dense hi_eq T hT_ind hT_eq in
/-- Continuous `ℂ`-linear map on `G^1`-isotype coinvariants of `E` induced by `extendOfInduced`. -/
noncomputable def extendedAutCoinvariantsOp :
    isotypeCoinvariants M ρE hρEs hρEu ω →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu (M.autPushChar α hα ω) :=
  inducedAutCoinvariantsOp M ρE hρEs hρEu α hα (extendOfInduced i hi_dense T hT_ind)
    (extendOfInduced_equivariant M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq) ω

/-- Evaluating `extendedAutCoinvariantsOp` on `Submodule.Quotient.mk u`. -/
@[simp] theorem extendedAutCoinvariantsOp_mk (u : E) :
    extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω
        (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (extendOfInduced i hi_dense T hT_ind u) := rfl

/-- Evaluating `extendedAutCoinvariantsOp` on a coset `mkQ u`. -/
theorem extendedAutCoinvariantsOp_mkQ (u : E) :
    extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω
        ((isotypeAverageOp M ρE hρEs hρEu ω).ker.mkQ u) =
      (isotypeAverageOp M ρE hρEs hρEu (M.autPushChar α hα ω)).ker.mkQ
        (extendOfInduced i hi_dense T hT_ind u) := rfl

/-- Commutativity of `extendedAutCoinvariantsOp` and `extendedAutInvariantsOp` via
`isotypeAverageEquiv`. -/
theorem isotypeAverageEquiv_extendedAutCoinvariantsOp (q : isotypeCoinvariants M ρE hρEs hρEu ω) :
    isotypeAverageEquiv M ρE hρEs hρEu (M.autPushChar α hα ω)
        (extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω q) =
      extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω
        (isotypeAverageEquiv M ρE hρEs hρEu ω q) :=
  isotypeAverageEquiv_inducedAutCoinvariantsOp M ρE hρEs hρEu α hα
    (extendOfInduced i hi_dense T hT_ind)
    (extendOfInduced_equivariant M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq) ω q

/-- Uniqueness of `extendedAutCoinvariantsOp` from commutation with quotient projections. -/
theorem extendedAutCoinvariantsOp_unique_mk
    (L : isotypeCoinvariants M ρE hρEs hρEu ω →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu (M.autPushChar α hα ω))
    (hL : ∀ u : E, L (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (extendOfInduced i hi_dense T hT_ind u)) :
    L = extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω :=
  inducedAutCoinvariantsOp_unique_mk M ρE hρEs hρEu α hα (extendOfInduced i hi_dense T hT_ind)
    (extendOfInduced_equivariant M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq) ω L hL

/-- Uniqueness of `extendedAutCoinvariantsOp` from commutation with `isotypeAverageEquiv`. -/
theorem extendedAutCoinvariantsOp_unique_equiv
    (L : isotypeCoinvariants M ρE hρEs hρEu ω →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu (M.autPushChar α hα ω))
    (hL : ∀ q : isotypeCoinvariants M ρE hρEs hρEu ω,
      isotypeAverageEquiv M ρE hρEs hρEu (M.autPushChar α hα ω) (L q) =
        extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω
          (isotypeAverageEquiv M ρE hρEs hρEu ω q)) :
    L = extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω :=
  inducedAutCoinvariantsOp_unique_equiv M ρE hρEs hρEu α hα (extendOfInduced i hi_dense T hT_ind)
    (extendOfInduced_equivariant M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq) ω L hL

end ExtendedAutCoinvariantsBasic

section ExtendedAutCoinvariantsDense

variable [MeasurableSpace G] [BorelSpace G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
  [UniformSpace S] [IsUniformAddGroup S] [ContinuousSMul ℂ S] [LocallyConvexSpace ℝ S]
  [T2Space S] [CompleteSpace S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (hρSs : ρS.IsStronglyContinuous)
  (hρSu : ρS.IsUniformlyContinuousOn (M.unitSubgroup : Set G)) (ρE : ContLinAction G E)
  (hρEs : ρE.IsStronglyContinuous) (hρEu : ρE.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
  (i : S →L[ℂ] E) (hi_dense : DenseRange i)
  (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x)) (T : S →L[ℂ] S)
  (hT_ind : @Continuous S S (TopologicalSpace.induced i inferInstance)
    (TopologicalSpace.induced i inferInstance) T)
  (α : G ≃ₜ* G) (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g)
  (hT_eq : ∀ (g : M.unitSubgroup) (x : S), T (ρS g x) = ρS (α g) (T x))
  (ω : PontryaginDual M.unitSubgroup)

/-- `extendedAutCoinvariantsOp` extends `inducedAutCoinvariantsOp` along
`inducedCoinvariantsMap`. -/
theorem extendedAutCoinvariantsOp_inducedCoinvariantsMap
    (q : isotypeCoinvariants M ρS hρSs hρSu ω) :
    extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω
        (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω q) =
      inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq (M.autPushChar α hα ω)
        (inducedAutCoinvariantsOp M ρS hρSs hρSu α hα T hT_eq ω q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [inducedCoinvariantsMap_mk, extendedAutCoinvariantsOp_mk, extendOfInduced_apply,
    inducedAutCoinvariantsOp_mk, inducedCoinvariantsMap_mk]

/-- Uniqueness of `extendedAutCoinvariantsOp` as a continuous extension of
`inducedAutCoinvariantsOp` along `inducedCoinvariantsMap`. -/
theorem extendedAutCoinvariantsOp_unique_of_inducedCoinvariantsMap
    (F : isotypeCoinvariants M ρE hρEs hρEu ω →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu (M.autPushChar α hα ω))
    (hF : ∀ q : isotypeCoinvariants M ρS hρSs hρSu ω,
      F (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω q) =
        inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq (M.autPushChar α hα ω)
          (inducedAutCoinvariantsOp M ρS hρSs hρSu α hα T hT_eq ω q)) :
    F = extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω := by
  have _ : T2Space (isotypeCoinvariants M ρE hρEs hρEu (M.autPushChar α hα ω)) :=
    t2Space_isotypeCoinvariants M ρE hρEs hρEu (M.autPushChar α hα ω)
  have hdense := denseRange_inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense
  ext q
  refine hdense.induction_on q (isClosed_eq F.continuous
    (extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω).continuous)
    fun x ↦ ?_
  rw [hF x, extendedAutCoinvariantsOp_inducedCoinvariantsMap]

include hρSs hρSu hρEs hρEu in
/-- Uniqueness of `extendedAutInvariantsOp` as a continuous extension of
`inducedAutInvariantsOp` along `inducedInvariantsMap`. -/
theorem extendedAutInvariantsOp_unique_of_inducedInvariantsMap
    (F : isotypeInvariants M ρE ω →L[ℂ] isotypeInvariants M ρE (M.autPushChar α hα ω))
    (hF : ∀ x : isotypeInvariants M ρS ω,
      F (inducedInvariantsMap M ρS ρE i hi_eq ω x) =
        inducedInvariantsMap M ρS ρE i hi_eq (M.autPushChar α hα ω)
          (inducedAutInvariantsOp M ρS α hα T hT_eq ω x)) :
    F = extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω := by
  have hdense := denseRange_inducedInvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense
  ext y
  refine congrArg Subtype.val (hdense.induction_on y (isClosed_eq F.continuous
    (extendedAutInvariantsOp M ρS ρE i hi_dense hi_eq T hT_ind α hα hT_eq ω).continuous)
    fun x ↦ ?_)
  rw [hF x, extendedAutInvariantsOp_inducedInvariantsMap]

include hi_dense hT_ind in
/-- Continuity of `inducedAutCoinvariantsOp` with respect to the subspace topologies induced from
`isotypeCoinvariants M ρE ... ω` and `isotypeCoinvariants M ρE ... (M.autPushChar α hα ω)` along
`inducedCoinvariantsMap` (Lemma D.2.2.1(4)). -/
theorem inducedAutCoinvariantsOp_continuous_induced :
    @Continuous
      (isotypeCoinvariants M ρS hρSs hρSu ω)
      (isotypeCoinvariants M ρS hρSs hρSu (M.autPushChar α hα ω))
      (TopologicalSpace.induced
        (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω) inferInstance)
      (TopologicalSpace.induced
        (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq (M.autPushChar α hα ω))
        inferInstance)
      (inducedAutCoinvariantsOp M ρS hρSs hρSu α hα T hT_eq ω) := by
  let _ : TopologicalSpace (isotypeCoinvariants M ρS hρSs hρSu ω) :=
    TopologicalSpace.induced
      (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω) inferInstance
  let _ : TopologicalSpace (isotypeCoinvariants M ρS hρSs hρSu (M.autPushChar α hα ω)) :=
    TopologicalSpace.induced
      (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq (M.autPushChar α hα ω))
      inferInstance
  refine continuous_induced_rng.mpr ?_
  have hfun : ((inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq
        (M.autPushChar α hα ω)) ∘
      (inducedAutCoinvariantsOp M ρS hρSs hρSu α hα T hT_eq ω)) =
      (extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα hT_eq ω) ∘
        (inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω) :=
    funext fun q ↦
      (extendedAutCoinvariantsOp_inducedCoinvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_dense
        hi_eq T hT_ind α hα hT_eq ω q).symm
  rw [hfun]
  exact (extendedAutCoinvariantsOp M ρS ρE hρEs hρEu i hi_dense hi_eq T hT_ind α hα
    hT_eq ω).continuous.comp continuous_induced_dom

end ExtendedAutCoinvariantsDense

end AutPushOperators

/-! ### Section 3: Subspace-topology embedding and completion identification -/

section InducedInvariantsSubspace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [ContinuousConstSMul ℂ S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [ContinuousConstSMul ℂ E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (ρE : ContLinAction G E)
  (i : S →L[ℂ] E) (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x))
  (ω : PontryaginDual M.unitSubgroup)

include hi_eq in
/-- Canonical map `InducedSubspace i (isotypeInvariants M ρS ω) →L[ℂ] isotypeInvariants M ρE ω`. -/
noncomputable def inducedInvariantsToInvariants :
    InducedSubspace i (isotypeInvariants M ρS ω) →L[ℂ] isotypeInvariants M ρE ω where
  toLinearMap := (inducedInvariantsMap M ρS ρE i hi_eq ω).toLinearMap
  cont := continuous_induced_dom.subtype_mk _

/-- Underlying value of `inducedInvariantsToInvariants` in `E`. -/
@[simp] theorem coe_inducedInvariantsToInvariants_apply
    (x : InducedSubspace i (isotypeInvariants M ρS ω)) :
    (inducedInvariantsToInvariants M ρS ρE i hi_eq ω x : E) = i x.toSubtype.1 := rfl

/-- `inducedInvariantsToInvariants` is uniformly inducing onto `isotypeInvariants M ρE ω`. -/
theorem isUniformInducing_inducedInvariantsToInvariants :
    IsUniformInducing (inducedInvariantsToInvariants M ρS ρE i hi_eq ω) := by
  refine ⟨?_⟩; rw [uniformity_subtype, Filter.comap_comap]; rfl

/-- When `i` is injective, `inducedInvariantsToInvariants` is a topological embedding. -/
theorem isEmbedding_inducedInvariantsToInvariants (hi_inj : Function.Injective i) :
    Topology.IsEmbedding (inducedInvariantsToInvariants M ρS ρE i hi_eq ω) where
  toIsInducing := (isUniformInducing_inducedInvariantsToInvariants M ρS ρE i hi_eq ω).isInducing
  injective := fun _ _ h ↦ InducedSubspace.ext (hi_inj (congrArg Subtype.val h))

end InducedInvariantsSubspace

section InducedInvariantsToCoinvariantsBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [ContinuousConstSMul ℂ S]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]
variable (M : ModulatedGroup G) (ρS : ContLinAction G S) (ρE : ContLinAction G E)
  (hρEs : ρE.IsStronglyContinuous) (hρEu : ρE.IsUniformlyContinuousOn (M.unitSubgroup : Set G))
  (i : S →L[ℂ] E) (hi_eq : ∀ (g : M.unitSubgroup) (x : S), i (ρS g x) = ρE g (i x))
  (ω : PontryaginDual M.unitSubgroup)

include hi_eq in
/-- Canonical map `InducedSubspace i (isotypeInvariants M ρS ω) →L[ℂ] isotypeCoinvariants ...`. -/
noncomputable def inducedInvariantsToCoinvariants :
    InducedSubspace i (isotypeInvariants M ρS ω) →L[ℂ] isotypeCoinvariants M ρE hρEs hρEu ω :=
  (isotypeAverageEquiv M ρE hρEs hρEu ω).symm.toContinuousLinearMap.comp
    (inducedInvariantsToInvariants M ρS ρE i hi_eq ω)

/-- Explicit quotient formula for `inducedInvariantsToCoinvariants`. -/
@[simp] theorem inducedInvariantsToCoinvariants_apply
    (x : InducedSubspace i (isotypeInvariants M ρS ω)) :
    inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω x =
      Submodule.Quotient.mk (i x.toSubtype.1) := by
  change (isotypeAverageEquiv M ρE hρEs hρEu ω).symm
      (inducedInvariantsToInvariants M ρS ρE i hi_eq ω x) = Submodule.Quotient.mk (i x.toSubtype.1)
  rw [isotypeAverageEquiv_symm_apply]; rfl

/-- `inducedInvariantsToCoinvariants` is uniformly inducing with respect to
`IsTopologicalAddGroup.rightUniformSpace` on `isotypeCoinvariants`. -/
theorem isUniformInducing_inducedInvariantsToCoinvariants :
    @IsUniformInducing _ _ inferInstance (IsTopologicalAddGroup.rightUniformSpace _)
      (inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω) := by
  let _ : UniformSpace (isotypeCoinvariants M ρE hρEs hρEu ω) :=
    IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (isotypeCoinvariants M ρE hρEs hρEu ω) :=
    isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup (isotypeInvariants M ρE ω) :=
    IsUniformAddGroup.comap (isotypeInvariants M ρE ω).subtype.toAddMonoidHom
  let e := isotypeAverageEquiv M ρE hρEs hρEu ω
  let ue : isotypeInvariants M ρE ω ≃ᵤ isotypeCoinvariants M ρE hρEs hρEu ω :=
    { toEquiv := e.symm.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        e.symm.toLinearMap.toAddMonoidHom e.symm.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        e.toLinearMap.toAddMonoidHom e.continuous.continuousAt }
  exact ue.isUniformInducing.comp
    (isUniformInducing_inducedInvariantsToInvariants M ρS ρE i hi_eq ω)

/-- When `i` is injective, `inducedInvariantsToCoinvariants` is a topological embedding. -/
theorem isEmbedding_inducedInvariantsToCoinvariants (hi_inj : Function.Injective i) :
    Topology.IsEmbedding (inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω) :=
  (isotypeAverageEquiv M ρE hρEs hρEu ω).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_inducedInvariantsToInvariants M ρS ρE i hi_eq ω hi_inj)

end InducedInvariantsToCoinvariantsBasic

section CompletionIdentification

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
  (ω : PontryaginDual M.unitSubgroup)

include hρSs hρSu hρEs hρEu in
/-- Dense range of `i` implies dense range of `inducedInvariantsToInvariants`. -/
theorem denseRange_inducedInvariantsToInvariants (hi_dense : DenseRange i) :
    DenseRange (inducedInvariantsToInvariants M ρS ρE i hi_eq ω) :=
  denseRange_inducedInvariantsMap M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense

include hρSs hρSu in
/-- Dense range of `i` implies `inducedInvariantsToCoinvariants` is dense inducing. -/
theorem isDenseInducing_inducedInvariantsToCoinvariants (hi_dense : DenseRange i) :
    IsDenseInducing (inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω) :=
  ⟨(isotypeAverageEquiv M ρE hρEs hρEu ω).symm.toHomeomorph.isInducing.comp
      (isUniformInducing_inducedInvariantsToInvariants M ρS ρE i hi_eq ω).isInducing,
    (isotypeAverageEquiv M ρE hρEs hρEu ω).symm.surjective.denseRange.comp
      (denseRange_inducedInvariantsToInvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense)
      (isotypeAverageEquiv M ρE hρEs hρEu ω).symm.continuous⟩

include hρSs hρSu in
/-- When `i` is injective with dense range, `inducedInvariantsToCoinvariants` is a dense
topological embedding. -/
theorem isDenseEmbedding_inducedInvariantsToCoinvariants
    (hi_inj : Function.Injective i) (hi_dense : DenseRange i) :
    IsDenseEmbedding (inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω) where
  toIsDenseInducing :=
    isDenseInducing_inducedInvariantsToCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense
  injective :=
    (isEmbedding_inducedInvariantsToCoinvariants M ρS ρE hρEs hρEu i hi_eq ω hi_inj).injective

include hρSs hρSu hρEs hρEu hi_eq in
/-- Canonical `ℂ`-linear topological isomorphism identifying the uniform completion of
`InducedSubspace i (isotypeInvariants M ρS ω)` with `isotypeInvariants M ρE ω`. -/
noncomputable def completionEquivInvariants (hi_dense : DenseRange i) :
    UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS ω)) ≃L[ℂ]
      isotypeInvariants M ρE ω := by
  have _ : IsUniformAddGroup (isotypeInvariants M ρE ω) :=
    IsUniformAddGroup.comap (isotypeInvariants M ρE ω).subtype.toAddMonoidHom
  have _ : UniformContinuousConstSMul ℂ (isotypeInvariants M ρE ω) :=
    uniformContinuousConstSMul_of_continuousConstSMul ℂ (isotypeInvariants M ρE ω)
  let j := inducedInvariantsToInvariants M ρS ρE i hi_eq ω
  have hj_ui := isUniformInducing_inducedInvariantsToInvariants M ρS ρE i hi_eq ω
  have hj_dense :=
    denseRange_inducedInvariantsToInvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense
  let fwd := j.fromCompletion
  let bwd := ContinuousLinearMap.extend
    (UniformSpace.Completion.toComplL :
      InducedSubspace i (isotypeInvariants M ρS ω) →L[ℂ]
        UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS ω))) j
  exact
    { toLinearEquiv :=
        { toLinearMap := fwd.toLinearMap
          invFun := bwd
          left_inv := fun z ↦ by
            induction z using UniformSpace.Completion.induction_on with
            | hp => exact isClosed_eq (bwd.continuous.comp fwd.continuous) continuous_id
            | ih x =>
              change bwd (fwd (x : UniformSpace.Completion _)) = x
              rw [ContinuousLinearMap.fromCompletion_apply_coe]
              exact ContinuousLinearMap.extend_eq _ hj_dense hj_ui x
          right_inv := fun y ↦ by
            refine hj_dense.induction_on y
              (isClosed_eq (fwd.continuous.comp bwd.continuous) continuous_id) fun x ↦ ?_
            change fwd (bwd (j x)) = j x
            rw [ContinuousLinearMap.extend_eq _ hj_dense hj_ui x]
            exact ContinuousLinearMap.fromCompletion_apply_coe j x }
      continuous_toFun := fwd.continuous
      continuous_invFun := bwd.continuous }

/-- Evaluating `completionEquivInvariants` on a canonical image in the completion. -/
@[simp] theorem completionEquivInvariants_coe (hi_dense : DenseRange i)
    (x : InducedSubspace i (isotypeInvariants M ρS ω)) :
    completionEquivInvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense x =
      inducedInvariantsToInvariants M ρS ρE i hi_eq ω x := by
  have _ : IsUniformAddGroup (isotypeInvariants M ρE ω) :=
    IsUniformAddGroup.comap (isotypeInvariants M ρE ω).subtype.toAddMonoidHom
  have _ : UniformContinuousConstSMul ℂ (isotypeInvariants M ρE ω) :=
    uniformContinuousConstSMul_of_continuousConstSMul ℂ (isotypeInvariants M ρE ω)
  exact ContinuousLinearMap.fromCompletion_apply_coe
    (inducedInvariantsToInvariants M ρS ρE i hi_eq ω) x

include hρSs hρSu hi_eq in
/-- Canonical `ℂ`-linear topological isomorphism identifying the uniform completion of
`InducedSubspace i (isotypeInvariants M ρS ω)` with `isotypeCoinvariants M ρE hρEs hρEu ω`. -/
noncomputable def completionEquivCoinvariants (hi_dense : DenseRange i) :
    UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS ω)) ≃L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω :=
  (completionEquivInvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense).trans
    (isotypeAverageEquiv M ρE hρEs hρEu ω).symm

/-- `completionEquivCoinvariants` extends `x ↦ Submodule.Quotient.mk (i x.toSubtype.1)`. -/
@[simp] theorem completionEquivCoinvariants_coe (hi_dense : DenseRange i)
    (x : InducedSubspace i (isotypeInvariants M ρS ω)) :
    completionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense x =
      Submodule.Quotient.mk (i x.toSubtype.1) := by
  change (isotypeAverageEquiv M ρE hρEs hρEu ω).symm
      (completionEquivInvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense x) =
    Submodule.Quotient.mk (i x.toSubtype.1)
  rw [completionEquivInvariants_coe, isotypeAverageEquiv_symm_apply]; rfl

/-- Applying `(completionEquivCoinvariants ...).symm` to `Submodule.Quotient.mk (i x.toSubtype.1)`
recovers the canonical image of `x` in the completion. -/
@[simp] theorem completionEquivCoinvariants_symm_mk (hi_dense : DenseRange i)
    (x : InducedSubspace i (isotypeInvariants M ρS ω)) :
    (completionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense).symm
        (Submodule.Quotient.mk (i x.toSubtype.1)) =
      (x : UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS ω))) := by
  rw [← completionEquivCoinvariants_coe M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense x,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Uniqueness of `completionEquivCoinvariants` as a continuous `ℂ`-linear extension of
`x ↦ Submodule.Quotient.mk (i x.toSubtype.1)`. -/
theorem completionEquivCoinvariants_unique (hi_dense : DenseRange i)
    (F : UniformSpace.Completion (InducedSubspace i (isotypeInvariants M ρS ω)) →L[ℂ]
      isotypeCoinvariants M ρE hρEs hρEu ω)
    (hF : ∀ x : InducedSubspace i (isotypeInvariants M ρS ω),
      F x = Submodule.Quotient.mk (i x.toSubtype.1)) :
    F = (completionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω
      hi_dense).toContinuousLinearMap := by
  have _ : T2Space (isotypeCoinvariants M ρE hρEs hρEu ω) :=
    t2Space_isotypeCoinvariants M ρE hρEs hρEu ω
  ext z
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq F.continuous
      (completionEquivCoinvariants M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense).continuous
  | ih x =>
    rw [hF x]
    exact (completionEquivCoinvariants_coe M ρS hρSs hρSu ρE hρEs hρEu i hi_eq ω hi_dense x).symm

end CompletionIdentification

section CompletionCongr

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [UniformContinuousConstSMul ℂ A] [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  [IsUniformAddGroup B] [UniformContinuousConstSMul ℂ B]

/-- Functorial `ℂ`-linear topological isomorphism on uniform completions from `e : A ≃L[ℂ] B`. -/
noncomputable def completionCongr (e : A ≃L[ℂ] B) :
    UniformSpace.Completion A ≃L[ℂ] UniformSpace.Completion B where
  toLinearMap := e.toContinuousLinearMap.completion.toLinearMap
  invFun := e.symm.toContinuousLinearMap.completion
  left_inv z := by
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (e.symm.toContinuousLinearMap.completion.continuous.comp
          e.toContinuousLinearMap.completion.continuous)
        continuous_id
    | ih x =>
      change e.symm.toContinuousLinearMap.completion (e.toContinuousLinearMap.completion x) = x
      simp [ContinuousLinearMap.completion_apply_coe]
  right_inv w := by
    induction w using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (e.toContinuousLinearMap.completion.continuous.comp
          e.symm.toContinuousLinearMap.completion.continuous)
        continuous_id
    | ih y =>
      change e.toContinuousLinearMap.completion (e.symm.toContinuousLinearMap.completion y) = y
      simp [ContinuousLinearMap.completion_apply_coe]
  continuous_toFun := e.toContinuousLinearMap.completion.continuous
  continuous_invFun := e.symm.toContinuousLinearMap.completion.continuous

/-- Evaluation of `completionCongr` on the canonical image of `a : A`. -/
@[simp] theorem completionCongr_coe (e : A ≃L[ℂ] B) (a : A) :
    completionCongr e a = (e a : UniformSpace.Completion B) :=
  ContinuousLinearMap.completion_apply_coe e.toContinuousLinearMap a

end CompletionCongr

end SchwartzBruhat
