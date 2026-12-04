/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.FunctionSpaces

/-!
# Inductive Structure of the Adelic Schwartz--Bruhat Space $\mathcal{S}(\mathbb{A}_F)$

This module establishes the locally convex inductive-limit structure of the $S$-adelic and global
adelic Schwartz--Bruhat spaces of a number field $F$, working on the genuine function-space
carriers `SAdelicSchwartz F S` on `SAdele F S = F_∞ × F_{S_f}` and `GlobalAdelicSchwartz F` on
`𝔸[F] = F_∞ × 𝔸_F^f` (under standard Lean axioms):

1. **Tensor-product identification (`sAdelicTensorEquiv`, `sAdelicTensorEquiv_compat_extension`)**:
   canonical linear topological isomorphism
   $\mathcal{S}(F_\infty) \otimes_\iota \bigotimes_{v \in S_f} \mathcal{S}(F_v)
   \simeq_L \mathcal{S}(\mathbb{A}_{F,S})$, intertwining $S \subseteq S'$ transition maps.
2. **Strict nuclear LF-space and strong-dual permanence**:
   strict nuclear LF-space structure, Hausdorff separation, completeness, nuclearity, Montel, and
   barrelledness for both `SAdelicSchwartz F S` and `GlobalAdelicSchwartz F`, together with
   Hausdorff separation, completeness, nuclearity, Montel, and barrelledness for their strong duals
   `StrongDual ℂ (SAdelicSchwartz F S)` and `StrongDual ℂ (GlobalAdelicSchwartz F)`.
3. **Closed transition embeddings (`adelicTransitionCLM`, `isClosedEmbedding_adelicTransitionCLM`,
   `sAdelicSchwartz_topology_eq_induced`, `isInjectiveTopologicalHomomorphism_adelicTransition`)**:
   for $S \subseteq S'$, multiplication by $\mathbf{1}_{\mathcal{O}_v}$ at $v \in S' \setminus S$
   is a closed topological embedding with continuous zero-evaluation retraction
   `adelicRetractSS'CLM`.
4. **Locally convex colimit and strong-operator projection convergence (`AdelicSchwartzColimit`,
   `adelicColimitCLE`, `adelicProjCLM`, `tendsto_adelicProjCLM_id`)**:
   $\varinjlim_S \mathcal{S}(\mathbb{A}_{F,S}) \simeq_L \mathcal{S}(\mathbb{A}_F)$, and the
   finite-place projections $\Pi_S = \pi_S \circ \mathrm{res}_S$ converge to the identity in the
   strong operator topology $\mathcal{L}_\beta(\mathcal{S}(\mathbb{A}_F))$.

## Main declarations

* `NumberField.AdelicSchwartz.sAdelicTensorEquiv`,
  `NumberField.AdelicSchwartz.adelicTransitionCLM`,
  `NumberField.AdelicSchwartz.sAdelicTensorEquiv_compat_extension`.
* `NumberField.AdelicSchwartz.sAdelicEquivDirectSumCLE`,
  `NumberField.AdelicSchwartz.adelicEquivDirectSumCLE`,
  `NumberField.AdelicSchwartz.isStrictNuclearLFSpace_sAdelicSchwartz`,
  `NumberField.AdelicSchwartz.isNuclearSpace_sAdelicSchwartz`,
  `NumberField.AdelicSchwartz.montelSpace_sAdelicSchwartz`,
  `NumberField.AdelicSchwartz.barrelledSpace_sAdelicSchwartz`,
  `NumberField.AdelicSchwartz.strongDualSAdelicEquivPiCLE`,
  `NumberField.AdelicSchwartz.isStrictNuclearLFSpace_adelicSchwartz`,
  `NumberField.AdelicSchwartz.isNuclearSpace_adelicSchwartz`,
  `NumberField.AdelicSchwartz.montelSpace_adelicSchwartz`,
  `NumberField.AdelicSchwartz.barrelledSpace_adelicSchwartz`,
  `NumberField.AdelicSchwartz.strongDualAdelicEquivPiCLE`, and the corresponding `StrongDual`
  permanence theorems.
* `NumberField.AdelicSchwartz.adelicRetractSS'CLM`,
  `NumberField.AdelicSchwartz.injective_adelicTransitionCLM`,
  `NumberField.AdelicSchwartz.isEmbedding_adelicTransitionCLM`,
  `NumberField.AdelicSchwartz.isClosedEmbedding_adelicTransitionCLM`,
  `NumberField.AdelicSchwartz.sAdelicSchwartz_topology_eq_induced`,
  `NumberField.AdelicSchwartz.isInjectiveTopologicalHomomorphism_adelicTransition`.
* `NumberField.AdelicSchwartz.adelicInclusionCLM`,
  `NumberField.AdelicSchwartz.adelicRetractSCLM`,
  `NumberField.AdelicSchwartz.isClosedEmbedding_adelicInclusionCLM`,
  `NumberField.AdelicSchwartz.AdelicSchwartzColimit`,
  `NumberField.AdelicSchwartz.adelicColimitCLE`,
  `NumberField.AdelicSchwartz.adelicProjCLM`,
  `NumberField.AdelicSchwartz.tendsto_adelicProjCLM_id`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NumberField NumberField.AdeleRing TensorProduct Uniformity

namespace NumberField.AdelicSchwartz

/-! ### 1. Tensor-Product Identification and Extension Compatibility -/

section Part1

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [NumberField F]

@[elab_as_elim]
private lemma sAdelicSchwartz_induction
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {P : SAdelicSchwartz F S → Prop}
    (hpure : ∀ (f : ArchSchwartz F) (g : LocalBruhatSpace (FiniteSAdele F S)),
      P (SAdelicSchwartz.pure f g))
    (hadd : ∀ x y : SAdelicSchwartz F S, P x → P y → P (x + y))
    (φ : SAdelicSchwartz F S) : P φ := by
  have hrec : ∀ t : InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace (FiniteSAdele F S)),
      P (sAdelicFromTensorCLE F S t) := fun ⟨t⟩ ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul f g => exact hpure f g
    | add a b iha ihb =>
      change P (sAdelicFromTensorCLE F S (InductiveTensor.mk a + InductiveTensor.mk b))
      rw [map_add]
      exact hadd _ _ iha ihb
  exact ((sAdelicFromTensorCLE F S).apply_symm_apply φ) ▸ hrec ((sAdelicFromTensorCLE F S).symm φ)

/-- Canonical linear topological isomorphism
`S(F_∞) ⊗_ι ⨂_{v ∈ S_f} S(F_v) ≃L[ℂ] S(𝔸_{F,S})` sending `f ⊗ₜ (⨂ f_v)` to the function
`(x_∞, x_f) ↦ f(x_∞) * ∏_{v ∈ S_f} f_v(x_{f,v})`. -/
noncomputable def sAdelicTensorEquiv
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    InductiveTensor ℂ (ArchSchwartz F) (FinPlaceBruhatTensor F S) ≃L[ℂ] SAdelicSchwartz F S :=
  (InductiveTensor.congrCLE (ContinuousLinearEquiv.refl ℂ (ArchSchwartz F))
    (finPlaceBruhatTensorCLE F S)).trans (sAdelicFromTensorCLE F S)

@[simp]
theorem sAdelicTensorEquiv_tmul
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ArchSchwartz F) (g : ∀ v : S, LocalBruhatSpace (v.1.adicCompletion F)) :
    sAdelicTensorEquiv F S (InductiveTensor.tmul f (FinPlaceBruhatTensor.tprod g)) =
      SAdelicSchwartz.pure f (finPlaceProd F S g) := by
  change sAdelicFromTensorCLE F S
    (InductiveTensor.congrCLE (ContinuousLinearEquiv.refl ℂ (ArchSchwartz F))
      (finPlaceBruhatTensorCLE F S) (InductiveTensor.tmul f (FinPlaceBruhatTensor.tprod g))) = _
  rw [InductiveTensor.congrCLE_tmul, sAdelicFromTensorCLE_tmul, ContinuousLinearEquiv.refl_apply]
  congr 1
  ext y
  exact finPlaceBruhatTensorCLE_tprod F S g y

/-- Transition map $\pi_{S, S'} : \mathcal{S}(\mathbb{A}_{F, S}) \to_L
\mathcal{S}(\mathbb{A}_{F, S'})$ for $S \subseteq S'$, multiplying by $\mathbf{1}_{\mathcal{O}_v}$
at finite places $v \in S' \setminus S$. -/
noncomputable def adelicTransitionCLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    SAdelicSchwartz F S →L[ℂ] SAdelicSchwartz F S' :=
  (sAdelicFromTensorCLE F S').toContinuousLinearMap.comp
    ((InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatExtendSS' F hSS')).comp
      (sAdelicFromTensorCLE F S).symm.toContinuousLinearMap)

@[simp]
theorem adelicTransitionCLM_pure
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (f : ArchSchwartz F) (g : LocalBruhatSpace (FiniteSAdele F S)) :
    adelicTransitionCLM F hSS' (SAdelicSchwartz.pure f g) =
      SAdelicSchwartz.pure f (finBruhatExtendSS' F hSS' g) := by
  change sAdelicFromTensorCLE F S'
    (InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatExtendSS' F hSS')
      ((sAdelicFromTensorCLE F S).symm (SAdelicSchwartz.pure f g))) = _
  rw [sAdelicFromTensorCLE_symm_pure, InductiveTensor.mapCLM_tmul, sAdelicFromTensorCLE_tmul,
    ContinuousLinearMap.id_apply]

@[simp]
theorem adelicTransitionCLM_apply
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (φ : SAdelicSchwartz F S) (y : SAdele F S') :
    adelicTransitionCLM F hSS' φ y =
      if ∀ v : S', v.1 ∉ S → y.2 v ∈ v.1.adicCompletionIntegers F
      then φ (y.1, fun v ↦ y.2 ⟨v.1, hSS' v.2⟩) else 0 := by
  induction φ using sAdelicSchwartz_induction F with
  | hpure f g =>
    rw [adelicTransitionCLM_pure, SAdelicSchwartz.pure_apply, finBruhatExtendSS'_apply,
      SAdelicSchwartz.pure_apply]
    split_ifs <;> simp
  | hadd a b iha ihb =>
    rw [map_add, SAdelicSchwartz.add_apply, iha, ihb, SAdelicSchwartz.add_apply]
    split_ifs <;> simp

/-- Compatibility of `sAdelicTensorEquiv` with finite-place extensions $S \subseteq S'$:
`sAdelicTensorEquiv` intertwines `finPlaceTensorExtendSS'` and `adelicTransitionCLM`. -/
theorem sAdelicTensorEquiv_compat_extension
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (u : InductiveTensor ℂ (ArchSchwartz F) (FinPlaceBruhatTensor F S)) :
    adelicTransitionCLM F hSS' (sAdelicTensorEquiv F S u) =
      sAdelicTensorEquiv F S'
        (InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
          (finPlaceTensorExtendSS' F hSS') u) := by
  rcases u with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul f v =>
    change adelicTransitionCLM F hSS'
      (sAdelicFromTensorCLE F S (InductiveTensor.tmul f (finPlaceBruhatTensorCLE F S v))) =
      sAdelicFromTensorCLE F S'
        (InductiveTensor.tmul f (finPlaceBruhatTensorCLE F S' (finPlaceTensorExtendSS' F hSS' v)))
    rw [sAdelicFromTensorCLE_tmul, adelicTransitionCLM_pure, sAdelicFromTensorCLE_tmul,
      finPlaceBruhatTensorCLE_finPlaceTensorExtendSS']
  | add a b iha ihb =>
    change adelicTransitionCLM F hSS'
      (sAdelicTensorEquiv F S (InductiveTensor.mk a + InductiveTensor.mk b)) =
      sAdelicTensorEquiv F S'
        (InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
          (finPlaceTensorExtendSS' F hSS') (InductiveTensor.mk a + InductiveTensor.mk b))
    rw [map_add, map_add, map_add, map_add, iha, ihb]

end Part1

/-! ### 2. Locally Convex Properties of Spaces and Strong Duals -/

section Part2

variable (F : Type*) [Field F] [NumberField F]

/-- Canonical continuous linear equivalence
`SAdelicSchwartz F S ≃L[ℂ] DirectSumLC ℂ (BruhatBasisIdx (FiniteSAdele F S)) (ArchSchwartz F)`. -/
noncomputable def sAdelicEquivDirectSumCLE
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    SAdelicSchwartz F S ≃L[ℂ]
      DirectSumLC ℂ (BruhatBasisIdx (FiniteSAdele F S)) (ArchSchwartz F) :=
  (sAdelicFromTensorCLE F S).symm.trans
    (inductiveTensorEquivDirectSumCLE (𝕜 := ℂ) (E := ArchSchwartz F)
      (bruhatBasis (FiniteSAdele F S)) LocalBruhatSpace.topologicalSpace_def)

/-- Canonical continuous linear equivalence
`GlobalAdelicSchwartz F ≃L[ℂ]
DirectSumLC ℂ (BruhatBasisIdx (FiniteAdeleRing (𝓞 F) F)) (ArchSchwartz F)`. -/
noncomputable def adelicEquivDirectSumCLE :
    GlobalAdelicSchwartz F ≃L[ℂ]
      DirectSumLC ℂ (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) (ArchSchwartz F) :=
  (adelicFromTensorCLE F).symm.trans
    (inductiveTensorEquivDirectSumCLE (𝕜 := ℂ) (E := ArchSchwartz F)
      (bruhatBasis (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
      LocalBruhatSpace.topologicalSpace_def)

private lemma polynormableSpace_strongDual_archSchwartz :
    PolynormableSpace ℂ (StrongDual ℂ (ArchSchwartz F)) := by
  let e1 := strongDualEquivRapidDecaySeqDualCLE (Module.finrank ℚ F)
  let e2 := strongDualArchSchwartzEquivEuclideanCLE F
  let e := e2.trans e1
  exact (e.toHomeomorph.isInducing.withSeminorms
    (withSeminorms_strongDual_rapidDecaySeq (Module.finrank ℚ F))).toPolynormableSpace

section SAdelicProperties

variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- `SAdelicSchwartz F S` is a strict nuclear LF-space over `ℂ`. -/
theorem isStrictNuclearLFSpace_sAdelicSchwartz :
    IsStrictNuclearLFSpace ℂ (SAdelicSchwartz F S) := by
  have : IsNuclearSpace ℂ (ArchSchwartz F) := isNuclearSpace_archSchwartz F
  exact (IsStrictNuclearLFSpace.of_directSumLC (𝕜 := ℂ)
    (κ := BruhatBasisIdx (FiniteSAdele F S))
    (isFrechetSpace_archSchwartz F)).of_continuousLinearEquiv
    (sAdelicEquivDirectSumCLE F S)

/-- `SAdelicSchwartz F S` is Hausdorff. -/
instance instT2SpaceSAdelicSchwartz : T2Space (SAdelicSchwartz F S) :=
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  T2Space.of_injective_continuous (sAdelicEquivDirectSumCLE F S).injective
    (sAdelicEquivDirectSumCLE F S).continuous

/-- `SAdelicSchwartz F S` is complete. -/
instance instCompleteSpaceSAdelicSchwartz : CompleteSpace (SAdelicSchwartz F S) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  have : CompleteSpace (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).completeSpace
  let e := sAdelicEquivDirectSumCLE F S
  let ue : SAdelicSchwartz F S ≃ᵤ
      DirectSumLC ℂ (BruhatBasisIdx (FiniteSAdele F S)) (ArchSchwartz F) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        e.symm.toLinearMap.toAddMonoidHom e.symm.continuous.continuousAt }
  exact ue.completeSpace_iff.mpr inferInstance

/-- `SAdelicSchwartz F S` is nuclear over `ℂ`. -/
theorem isNuclearSpace_sAdelicSchwartz : IsNuclearSpace ℂ (SAdelicSchwartz F S) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : IsNuclearSpace ℂ (ArchSchwartz F) := isNuclearSpace_archSchwartz F
  exact IsNuclearSpace.of_continuousLinearEquiv (sAdelicEquivDirectSumCLE F S)

/-- `SAdelicSchwartz F S` is a Montel space over `ℂ`. -/
theorem montelSpace_sAdelicSchwartz : MontelSpace ℂ (SAdelicSchwartz F S) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  have : MontelSpace ℂ (ArchSchwartz F) := montelSpace_archSchwartz F
  exact montelSpace_of_continuousLinearEquiv (sAdelicEquivDirectSumCLE F S)

/-- `SAdelicSchwartz F S` is barrelled over `ℂ`. -/
theorem barrelledSpace_sAdelicSchwartz : BarrelledSpace ℂ (SAdelicSchwartz F S) := by
  have : BarrelledSpace ℂ (ArchSchwartz F) := barrelledSpace_archSchwartz F
  exact barrelledSpace_of_continuousLinearEquiv (sAdelicEquivDirectSumCLE F S)

/-- Strong dual identification
`StrongDual ℂ (SAdelicSchwartz F S) ≃L[ℂ]
(BruhatBasisIdx (FiniteSAdele F S) → StrongDual ℂ (ArchSchwartz F))`. -/
noncomputable def strongDualSAdelicEquivPiCLE :
    StrongDual ℂ (SAdelicSchwartz F S) ≃L[ℂ]
      (BruhatBasisIdx (FiniteSAdele F S) → StrongDual ℂ (ArchSchwartz F)) :=
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  (strongDualCongrCLE (sAdelicEquivDirectSumCLE F S)).trans DirectSumLC.strongDualDirectSumCLE

/-- `StrongDual ℂ (SAdelicSchwartz F S)` is Hausdorff. -/
theorem t2Space_strongDual_sAdelicSchwartz :
    T2Space (StrongDual ℂ (SAdelicSchwartz F S)) :=
  T2Space.of_injective_continuous (strongDualSAdelicEquivPiCLE F S).injective
    (strongDualSAdelicEquivPiCLE F S).continuous

/-- `StrongDual ℂ (SAdelicSchwartz F S)` is complete. -/
theorem completeSpace_strongDual_sAdelicSchwartz :
    CompleteSpace (StrongDual ℂ (SAdelicSchwartz F S)) := by
  let e := strongDualSAdelicEquivPiCLE F S
  let ue : StrongDual ℂ (SAdelicSchwartz F S) ≃ᵤ
      (BruhatBasisIdx (FiniteSAdele F S) → StrongDual ℂ (ArchSchwartz F)) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        e.symm.toLinearMap.toAddMonoidHom e.symm.continuous.continuousAt }
  have : CompleteSpace (StrongDual ℂ (ArchSchwartz F)) :=
    completeSpace_strongDual_archSchwartz F
  exact ue.completeSpace_iff.mpr inferInstance

/-- `StrongDual ℂ (SAdelicSchwartz F S)` is nuclear over `ℂ`. -/
theorem isNuclearSpace_strongDual_sAdelicSchwartz :
    IsNuclearSpace ℂ (StrongDual ℂ (SAdelicSchwartz F S)) := by
  have : PolynormableSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    polynormableSpace_strongDual_archSchwartz F
  have : IsNuclearSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    isNuclearSpace_strongDual_archSchwartz F
  have : IsNuclearSpace ℂ
      (BruhatBasisIdx (FiniteSAdele F S) → StrongDual ℂ (ArchSchwartz F)) :=
    isNuclearSpace_pi
  exact IsNuclearSpace.of_continuousLinearEquiv (strongDualSAdelicEquivPiCLE F S)

/-- `StrongDual ℂ (SAdelicSchwartz F S)` is a Montel space over `ℂ`. -/
theorem montelSpace_strongDual_sAdelicSchwartz :
    MontelSpace ℂ (StrongDual ℂ (SAdelicSchwartz F S)) := by
  have : T2Space (StrongDual ℂ (ArchSchwartz F)) := t2Space_strongDual_archSchwartz F
  have : MontelSpace ℂ (StrongDual ℂ (ArchSchwartz F)) := montelSpace_strongDual_archSchwartz F
  have : MontelSpace ℂ
      (BruhatBasisIdx (FiniteSAdele F S) → StrongDual ℂ (ArchSchwartz F)) :=
    montelSpace_pi
  exact montelSpace_of_continuousLinearEquiv (strongDualSAdelicEquivPiCLE F S)

/-- `StrongDual ℂ (SAdelicSchwartz F S)` is barrelled over `ℂ`. -/
theorem barrelledSpace_strongDual_sAdelicSchwartz :
    BarrelledSpace ℂ (StrongDual ℂ (SAdelicSchwartz F S)) := by
  have : BarrelledSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    barrelledSpace_strongDual_archSchwartz F
  have : BarrelledSpace ℂ
      (BruhatBasisIdx (FiniteSAdele F S) → StrongDual ℂ (ArchSchwartz F)) :=
    barrelledSpace_pi
  exact barrelledSpace_of_continuousLinearEquiv (strongDualSAdelicEquivPiCLE F S)

end SAdelicProperties

section GlobalProperties

/-- `GlobalAdelicSchwartz F` is a strict nuclear LF-space over `ℂ`. -/
theorem isStrictNuclearLFSpace_adelicSchwartz :
    IsStrictNuclearLFSpace ℂ (GlobalAdelicSchwartz F) := by
  have : IsNuclearSpace ℂ (ArchSchwartz F) := isNuclearSpace_archSchwartz F
  exact (IsStrictNuclearLFSpace.of_directSumLC (𝕜 := ℂ)
    (κ := BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
    (isFrechetSpace_archSchwartz F)).of_continuousLinearEquiv (adelicEquivDirectSumCLE F)

/-- `GlobalAdelicSchwartz F` is Hausdorff. -/
instance instT2SpaceAdelicSchwartz : T2Space (GlobalAdelicSchwartz F) :=
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  T2Space.of_injective_continuous (adelicEquivDirectSumCLE F).injective
    (adelicEquivDirectSumCLE F).continuous

/-- `GlobalAdelicSchwartz F` is complete. -/
instance instCompleteSpaceAdelicSchwartz : CompleteSpace (GlobalAdelicSchwartz F) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  have : CompleteSpace (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).completeSpace
  let e := adelicEquivDirectSumCLE F
  let ue : GlobalAdelicSchwartz F ≃ᵤ
      DirectSumLC ℂ (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
        (ArchSchwartz F) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        e.symm.toLinearMap.toAddMonoidHom e.symm.continuous.continuousAt }
  exact ue.completeSpace_iff.mpr inferInstance

/-- `GlobalAdelicSchwartz F` is nuclear over `ℂ`. -/
theorem isNuclearSpace_adelicSchwartz : IsNuclearSpace ℂ (GlobalAdelicSchwartz F) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : IsNuclearSpace ℂ (ArchSchwartz F) := isNuclearSpace_archSchwartz F
  exact IsNuclearSpace.of_continuousLinearEquiv (adelicEquivDirectSumCLE F)

/-- `GlobalAdelicSchwartz F` is a Montel space over `ℂ`. -/
theorem montelSpace_adelicSchwartz : MontelSpace ℂ (GlobalAdelicSchwartz F) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  have : MontelSpace ℂ (ArchSchwartz F) := montelSpace_archSchwartz F
  exact montelSpace_of_continuousLinearEquiv (adelicEquivDirectSumCLE F)

/-- `GlobalAdelicSchwartz F` is barrelled over `ℂ`. -/
theorem barrelledSpace_adelicSchwartz : BarrelledSpace ℂ (GlobalAdelicSchwartz F) := by
  have : BarrelledSpace ℂ (ArchSchwartz F) := barrelledSpace_archSchwartz F
  exact barrelledSpace_of_continuousLinearEquiv (adelicEquivDirectSumCLE F)

/-- Strong dual identification
`StrongDual ℂ (GlobalAdelicSchwartz F) ≃L[ℂ]
(BruhatBasisIdx (FiniteAdeleRing (𝓞 F) F) → StrongDual ℂ (ArchSchwartz F))`. -/
noncomputable def strongDualAdelicEquivPiCLE :
    StrongDual ℂ (GlobalAdelicSchwartz F) ≃L[ℂ]
      (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →
        StrongDual ℂ (ArchSchwartz F)) :=
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  (strongDualCongrCLE (adelicEquivDirectSumCLE F)).trans DirectSumLC.strongDualDirectSumCLE

/-- `StrongDual ℂ (GlobalAdelicSchwartz F)` is Hausdorff. -/
theorem t2Space_strongDual_adelicSchwartz :
    T2Space (StrongDual ℂ (GlobalAdelicSchwartz F)) :=
  T2Space.of_injective_continuous (strongDualAdelicEquivPiCLE F).injective
    (strongDualAdelicEquivPiCLE F).continuous

/-- `StrongDual ℂ (GlobalAdelicSchwartz F)` is complete. -/
theorem completeSpace_strongDual_adelicSchwartz :
    CompleteSpace (StrongDual ℂ (GlobalAdelicSchwartz F)) := by
  let e := strongDualAdelicEquivPiCLE F
  let ue : StrongDual ℂ (GlobalAdelicSchwartz F) ≃ᵤ
      (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →
        StrongDual ℂ (ArchSchwartz F)) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        e.symm.toLinearMap.toAddMonoidHom e.symm.continuous.continuousAt }
  have : CompleteSpace (StrongDual ℂ (ArchSchwartz F)) :=
    completeSpace_strongDual_archSchwartz F
  exact ue.completeSpace_iff.mpr inferInstance

/-- `StrongDual ℂ (GlobalAdelicSchwartz F)` is nuclear over `ℂ`. -/
theorem isNuclearSpace_strongDual_adelicSchwartz :
    IsNuclearSpace ℂ (StrongDual ℂ (GlobalAdelicSchwartz F)) := by
  have : PolynormableSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    polynormableSpace_strongDual_archSchwartz F
  have : IsNuclearSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    isNuclearSpace_strongDual_archSchwartz F
  have : IsNuclearSpace ℂ
      (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →
        StrongDual ℂ (ArchSchwartz F)) :=
    isNuclearSpace_pi
  exact IsNuclearSpace.of_continuousLinearEquiv (strongDualAdelicEquivPiCLE F)

/-- `StrongDual ℂ (GlobalAdelicSchwartz F)` is a Montel space over `ℂ`. -/
theorem montelSpace_strongDual_adelicSchwartz :
    MontelSpace ℂ (StrongDual ℂ (GlobalAdelicSchwartz F)) := by
  have : T2Space (StrongDual ℂ (ArchSchwartz F)) := t2Space_strongDual_archSchwartz F
  have : MontelSpace ℂ (StrongDual ℂ (ArchSchwartz F)) := montelSpace_strongDual_archSchwartz F
  have : MontelSpace ℂ
      (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →
        StrongDual ℂ (ArchSchwartz F)) :=
    montelSpace_pi
  exact montelSpace_of_continuousLinearEquiv (strongDualAdelicEquivPiCLE F)

/-- `StrongDual ℂ (GlobalAdelicSchwartz F)` is barrelled over `ℂ`. -/
theorem barrelledSpace_strongDual_adelicSchwartz :
    BarrelledSpace ℂ (StrongDual ℂ (GlobalAdelicSchwartz F)) := by
  have : BarrelledSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    barrelledSpace_strongDual_archSchwartz F
  have : BarrelledSpace ℂ
      (BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →
        StrongDual ℂ (ArchSchwartz F)) :=
    barrelledSpace_pi
  exact barrelledSpace_of_continuousLinearEquiv (strongDualAdelicEquivPiCLE F)

end GlobalProperties

end Part2

/-! ### 3. Closed Transition Embeddings and Retractions -/

section Part3And4

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [NumberField F]

/-- Continuous retraction $\mathcal{S}(\mathbb{A}_{F, S'}) \to_L \mathcal{S}(\mathbb{A}_{F, S})$
for $S \subseteq S'$, evaluating coordinates in $S' \setminus S$ at $0$. -/
noncomputable def adelicRetractSS'CLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    SAdelicSchwartz F S' →L[ℂ] SAdelicSchwartz F S :=
  (sAdelicFromTensorCLE F S).toContinuousLinearMap.comp
    ((InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatRetractS'S F hSS')).comp
      (sAdelicFromTensorCLE F S').symm.toContinuousLinearMap)

@[simp]
theorem adelicRetractSS'CLM_pure
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (f : ArchSchwartz F) (g : LocalBruhatSpace (FiniteSAdele F S')) :
    adelicRetractSS'CLM F hSS' (SAdelicSchwartz.pure f g) =
      SAdelicSchwartz.pure f (finBruhatRetractS'S F hSS' g) := by
  change sAdelicFromTensorCLE F S
    (InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatRetractS'S F hSS')
      ((sAdelicFromTensorCLE F S').symm (SAdelicSchwartz.pure f g))) = _
  rw [sAdelicFromTensorCLE_symm_pure, InductiveTensor.mapCLM_tmul, sAdelicFromTensorCLE_tmul,
    ContinuousLinearMap.id_apply]

@[simp]
theorem adelicRetractSS'CLM_adelicTransitionCLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (φ : SAdelicSchwartz F S) :
    adelicRetractSS'CLM F hSS' (adelicTransitionCLM F hSS' φ) = φ := by
  induction φ using sAdelicSchwartz_induction F with
  | hpure f g => simp
  | hadd a b iha ihb => rw [map_add, map_add, iha, ihb]

/-- The transition map `adelicTransitionCLM F hSS'` is injective. -/
theorem injective_adelicTransitionCLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    Injective (adelicTransitionCLM F hSS') :=
  Function.LeftInverse.injective (adelicRetractSS'CLM_adelicTransitionCLM F hSS')

/-- The transition map `adelicTransitionCLM F hSS'` is a topological embedding. -/
theorem isEmbedding_adelicTransitionCLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    Topology.IsEmbedding (adelicTransitionCLM F hSS') :=
  Function.LeftInverse.isEmbedding (adelicRetractSS'CLM_adelicTransitionCLM F hSS')
    (adelicRetractSS'CLM F hSS').continuous (adelicTransitionCLM F hSS').continuous

/-- The transition map `adelicTransitionCLM F hSS'` is a closed topological embedding. -/
theorem isClosedEmbedding_adelicTransitionCLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    Topology.IsClosedEmbedding (adelicTransitionCLM F hSS') := by
  refine ⟨isEmbedding_adelicTransitionCLM F hSS', ?_⟩
  have hrange : Set.range (adelicTransitionCLM F hSS') =
      {ψ : SAdelicSchwartz F S' |
        adelicTransitionCLM F hSS' (adelicRetractSS'CLM F hSS' ψ) = ψ} := by
    ext ψ; constructor
    · rintro ⟨φ, rfl⟩
      exact congrArg (adelicTransitionCLM F hSS') (adelicRetractSS'CLM_adelicTransitionCLM F hSS' φ)
    · intro hψ; exact ⟨adelicRetractSS'CLM F hSS' ψ, hψ⟩
  rw [hrange]
  exact isClosed_eq ((adelicTransitionCLM F hSS').continuous.comp
    (adelicRetractSS'CLM F hSS').continuous) continuous_id

/-- `adelicTransitionCLM F hSS'` induces on `SAdelicSchwartz F S` its intrinsic Hausdorff locally
convex topology. -/
theorem sAdelicSchwartz_topology_eq_induced
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    (inferInstance : TopologicalSpace (SAdelicSchwartz F S)) =
      TopologicalSpace.induced (adelicTransitionCLM F hSS') inferInstance :=
  (isEmbedding_adelicTransitionCLM F hSS').isInducing.eq_induced

/-- `adelicTransitionCLM F hSS'` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_adelicTransition
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') :
    (adelicTransitionCLM F hSS').toLinearMap.IsInjectiveTopologicalHomomorphism :=
  ⟨(adelicTransitionCLM F hSS').continuous, isEmbedding_adelicTransitionCLM F hSS'⟩

end Part3And4

/-! ### 4. Locally Convex Colimit and Strong-Topology Projection Convergence -/

section Part5AndProjections

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [NumberField F]

/-- Canonical inclusion $\pi_S : \mathcal{S}(\mathbb{A}_{F, S}) \to_L \mathcal{S}(\mathbb{A}_F)$
multiplying by $\mathbf{1}_{\mathcal{O}_v}$ at all finite places $v \notin S$. -/
noncomputable def adelicInclusionCLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    SAdelicSchwartz F S →L[ℂ] GlobalAdelicSchwartz F :=
  (adelicFromTensorCLE F).toContinuousLinearMap.comp
    ((InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatExtendS F S)).comp
      (sAdelicFromTensorCLE F S).symm.toContinuousLinearMap)

@[simp]
theorem adelicInclusionCLM_pure
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ArchSchwartz F) (g : LocalBruhatSpace (FiniteSAdele F S)) :
    adelicInclusionCLM F S (SAdelicSchwartz.pure f g) =
      GlobalAdelicSchwartz.pure f (finBruhatExtendS F S g) := by
  change adelicFromTensorCLE F
    (InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatExtendS F S)
      ((sAdelicFromTensorCLE F S).symm (SAdelicSchwartz.pure f g))) = _
  rw [sAdelicFromTensorCLE_symm_pure, InductiveTensor.mapCLM_tmul, adelicFromTensorCLE_tmul,
    ContinuousLinearMap.id_apply]

@[simp]
theorem adelicInclusionCLM_apply
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (φ : SAdelicSchwartz F S) (x : 𝔸[F]) :
    adelicInclusionCLM F S φ x =
      if ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers F
      then φ (x.1, fun v ↦ x.2 v.1) else 0 := by
  induction φ using sAdelicSchwartz_induction F with
  | hpure f g =>
    rw [adelicInclusionCLM_pure, GlobalAdelicSchwartz.pure_apply, finBruhatExtendS_apply,
      SAdelicSchwartz.pure_apply]
    split_ifs <;> simp
  | hadd a b iha ihb =>
    rw [map_add, GlobalAdelicSchwartz.add_apply, iha, ihb, SAdelicSchwartz.add_apply]
    split_ifs <;> simp

/-- Continuous retraction
$\mathrm{res}_S : \mathcal{S}(\mathbb{A}_F) \to_L \mathcal{S}(\mathbb{A}_{F, S})$
evaluating coordinates $v \notin S$ at $0$. -/
noncomputable def adelicRetractSCLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    GlobalAdelicSchwartz F →L[ℂ] SAdelicSchwartz F S :=
  (sAdelicFromTensorCLE F S).toContinuousLinearMap.comp
    ((InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatRetractS F S)).comp
      (adelicFromTensorCLE F).symm.toContinuousLinearMap)

@[simp]
theorem adelicRetractSCLM_pure
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    adelicRetractSCLM F S (GlobalAdelicSchwartz.pure f g) =
      SAdelicSchwartz.pure f (finBruhatRetractS F S g) := by
  change sAdelicFromTensorCLE F S
    (InductiveTensor.mapCLM (ContinuousLinearMap.id ℂ (ArchSchwartz F))
      (finBruhatRetractS F S)
      ((adelicFromTensorCLE F).symm (GlobalAdelicSchwartz.pure f g))) = _
  rw [adelicFromTensorCLE_symm_pure, InductiveTensor.mapCLM_tmul, sAdelicFromTensorCLE_tmul,
    ContinuousLinearMap.id_apply]

@[simp]
theorem adelicRetractSCLM_adelicInclusionCLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (φ : SAdelicSchwartz F S) :
    adelicRetractSCLM F S (adelicInclusionCLM F S φ) = φ := by
  induction φ using sAdelicSchwartz_induction F with
  | hpure f g => simp
  | hadd a b iha ihb => rw [map_add, map_add, iha, ihb]

/-- Each stage inclusion `adelicInclusionCLM F S` is a closed topological embedding into
`GlobalAdelicSchwartz F`. -/
theorem isClosedEmbedding_adelicInclusionCLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Topology.IsClosedEmbedding (adelicInclusionCLM F S) := by
  refine ⟨Function.LeftInverse.isEmbedding (adelicRetractSCLM_adelicInclusionCLM F S)
    (adelicRetractSCLM F S).continuous (adelicInclusionCLM F S).continuous, ?_⟩
  have hrange : Set.range (adelicInclusionCLM F S) =
      {ψ : GlobalAdelicSchwartz F | adelicInclusionCLM F S (adelicRetractSCLM F S ψ) = ψ} := by
    ext ψ; constructor
    · rintro ⟨φ, rfl⟩
      exact congrArg (adelicInclusionCLM F S) (adelicRetractSCLM_adelicInclusionCLM F S φ)
    · intro hψ; exact ⟨adelicRetractSCLM F S ψ, hψ⟩
  rw [hrange]
  exact isClosed_eq ((adelicInclusionCLM F S).continuous.comp
    (adelicRetractSCLM F S).continuous) continuous_id

/-- Compatibility $\pi_{S'} \circ \pi_{S, S'} = \pi_S$. -/
theorem adelicInclusionCLM_comp_adelicTransitionCLM
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    (φ : SAdelicSchwartz F S) :
    adelicInclusionCLM F S' (adelicTransitionCLM F hSS' φ) = adelicInclusionCLM F S φ := by
  induction φ using sAdelicSchwartz_induction F with
  | hpure f g =>
    rw [adelicTransitionCLM_pure, adelicInclusionCLM_pure, adelicInclusionCLM_pure,
      finBruhatExtendS_comp_finBruhatExtendSS' F hSS' g]
  | hadd a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]

/-- Compatibility $\pi_{S, S''} = \pi_{S', S''} \circ \pi_{S, S'}$ for
$S \subseteq S' \subseteq S''$. -/
theorem adelicTransitionCLM_comp
    {S S' S'' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    (hSS' : S ⊆ S') (hS'S'' : S' ⊆ S'') (φ : SAdelicSchwartz F S) :
    adelicTransitionCLM F hS'S'' (adelicTransitionCLM F hSS' φ) =
      adelicTransitionCLM F (hSS'.trans hS'S'') φ := by
  apply Function.LeftInverse.injective (adelicRetractSCLM_adelicInclusionCLM F S'')
  have h1 := adelicInclusionCLM_comp_adelicTransitionCLM F hS'S'' (adelicTransitionCLM F hSS' φ)
  have h2 := adelicInclusionCLM_comp_adelicTransitionCLM F hSS' φ
  have h3 := adelicInclusionCLM_comp_adelicTransitionCLM F (hSS'.trans hS'S'') φ
  exact h1.trans (h2.trans h3.symm)

@[simp]
theorem adelicTransitionCLM_self
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (φ : SAdelicSchwartz F S) :
    adelicTransitionCLM F (Finset.Subset.rfl : S ⊆ S) φ = φ := by
  refine SAdelicSchwartz.ext_apply fun y ↦ ?_
  rw [adelicTransitionCLM_apply]
  have hy : ∀ v : S, v.1 ∉ S → y.2 v ∈ v.1.adicCompletionIntegers F :=
    fun v hv ↦ absurd v.2 hv
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Directed system structure on `SAdelicSchwartz F` along `adelicTransitionCLM`. -/
noncomputable instance instDirectedSystemSAdelicSchwartz :
    DirectedSystem (SAdelicSchwartz F)
      (fun S S' (h : S ≤ S') ↦ (adelicTransitionCLM F h).toLinearMap) where
  map_self S φ := adelicTransitionCLM_self F S φ
  map_map _ _ _ h1 h2 φ := adelicTransitionCLM_comp F h1 h2 φ

/-- Algebraic colimit $\varinjlim_{S} \mathcal{S}(\mathbb{A}_{F, S})$ endowed with the locally
convex inductive limit topology generated by the canonical inclusions. -/
noncomputable abbrev AdelicSchwartzColimit : Type _ :=
  Module.DirectLimit (SAdelicSchwartz F)
    (fun S S' (h : S ≤ S') ↦ (adelicTransitionCLM F h).toLinearMap)

/-- Real module structure on `AdelicSchwartzColimit F` obtained by restriction of scalars. -/
noncomputable instance AdelicSchwartzColimit.instModuleReal :
    Module ℝ (AdelicSchwartzColimit F) :=
  RestrictScalars.module ℝ ℂ (AdelicSchwartzColimit F)

/-- Scalar tower `IsScalarTower ℝ ℂ (AdelicSchwartzColimit F)`. -/
noncomputable instance AdelicSchwartzColimit.instIsScalarTowerColimit :
    IsScalarTower ℝ ℂ (AdelicSchwartzColimit F) :=
  RestrictScalars.isScalarTower ℝ ℂ (AdelicSchwartzColimit F)

/-- Canonical `ℂ`-linear inclusion from stage `S` into `AdelicSchwartzColimit F`. -/
noncomputable def adelicColimitOf
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    SAdelicSchwartz F S →ₗ[ℂ] AdelicSchwartzColimit F :=
  Module.DirectLimit.of ℂ (Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (SAdelicSchwartz F) (fun S S' (h : S ≤ S') ↦ (adelicTransitionCLM F h).toLinearMap) S

/-- Locally convex inductive limit topology on `AdelicSchwartzColimit F`. -/
@[instance_reducible]
noncomputable instance AdelicSchwartzColimit.instTopologicalSpace :
    TopologicalSpace (AdelicSchwartzColimit F) :=
  TauCeti.finalLocallyConvexTopology
    (fun S ↦ (adelicColimitOf F S).restrictScalars ℝ)

/-- Definitional formula for the topology of `AdelicSchwartzColimit F`. -/
theorem AdelicSchwartzColimit.topologicalSpace_def :
    (AdelicSchwartzColimit.instTopologicalSpace (F := F)) =
      TauCeti.finalLocallyConvexTopology (fun S ↦ (adelicColimitOf F S).restrictScalars ℝ) := rfl

/-- Additive topological group structure on `AdelicSchwartzColimit F`. -/
noncomputable instance AdelicSchwartzColimit.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (AdelicSchwartzColimit F) :=
  inferInstanceAs <| @IsTopologicalAddGroup (AdelicSchwartzColimit F)
    (TauCeti.finalLocallyConvexTopology (fun S ↦ (adelicColimitOf F S).restrictScalars ℝ)) _

/-- Continuous real scalar multiplication on `AdelicSchwartzColimit F`. -/
noncomputable instance AdelicSchwartzColimit.instContinuousSMulReal :
    ContinuousSMul ℝ (AdelicSchwartzColimit F) :=
  inferInstanceAs <| @ContinuousSMul ℝ (AdelicSchwartzColimit F) _ _
    (TauCeti.finalLocallyConvexTopology (fun S ↦ (adelicColimitOf F S).restrictScalars ℝ))

/-- Real locally convex space structure on `AdelicSchwartzColimit F`. -/
noncomputable instance AdelicSchwartzColimit.instLocallyConvexSpaceReal :
    LocallyConvexSpace ℝ (AdelicSchwartzColimit F) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ (AdelicSchwartzColimit F) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (fun S ↦ (adelicColimitOf F S).restrictScalars ℝ))

/-- Complex locally convex space structure on `AdelicSchwartzColimit F`. -/
noncomputable instance AdelicSchwartzColimit.instLocallyConvexSpaceComplex :
    LocallyConvexSpace ℂ (AdelicSchwartzColimit F) :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (adelicColimitOf F)

/-- Continuous complex scalar multiplication on `AdelicSchwartzColimit F`. -/
noncomputable instance AdelicSchwartzColimit.instContinuousSMulComplex :
    ContinuousSMul ℂ (AdelicSchwartzColimit F) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (adelicColimitOf F)

/-- Complex polynormable space structure on `AdelicSchwartzColimit F`. -/
noncomputable instance AdelicSchwartzColimit.instPolynormableSpaceComplex :
    PolynormableSpace ℂ (AdelicSchwartzColimit F) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (adelicColimitOf F)

/-- Continuous canonical map from stage `S` into `AdelicSchwartzColimit F`. -/
noncomputable def adelicColimitOfCLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    SAdelicSchwartz F S →L[ℂ] AdelicSchwartzColimit F where
  toLinearMap := adelicColimitOf F S
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun S' ↦ (adelicColimitOf F S').restrictScalars ℝ) S

@[simp]
theorem adelicColimitOfCLM_apply
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (φ : SAdelicSchwartz F S) :
    adelicColimitOfCLM F S φ = adelicColimitOf F S φ := rfl

private lemma finiteAdeleBoxAddSubgroup_subset_nhds
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
    (b : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :
    ∃ (I : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (n : ℕ),
      ∀ u ∈ (finiteAdeleBoxAddSubgroup F I (n : ℤ) :
        Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)),
        g (b + u) = g b := by
  let A := IsDedekindDomain.FiniteAdeleRing (𝓞 F) F
  have hfib : g ⁻¹' {g b} ∈ 𝓝 b :=
    (g.isLocallyConstant.isOpen_fiber (g b)).mem_nhds (Set.mem_singleton (g b))
  have hpre : (b + ·) ⁻¹' (g ⁻¹' {g b}) ∈ 𝓝 (0 : A) :=
    (continuous_const_add b).continuousAt.preimage_mem_nhds (by simpa using hfib)
  obtain ⟨I, m, hIm⟩ :=
    IsDedekindDomain.FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hpre
  refine ⟨I, I.sup m, fun u hu ↦ hIm u ?_ fun v hv ↦ ?_⟩
  · rw [IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles]
    intro v
    by_cases hvI : v ∈ I
    · have h0 : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
          TauCeti.valuationBall (v.adicCompletion F) 0 := by
        rw [TauCeti.valuationBall_zero,
          IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers]
        rfl
      change u v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
      rw [h0]
      exact valuationBallAddSubgroup_antitone (by omega) (hu.1 v hvI)
    · exact hu.2 v hvI
  · have hmem := TauCeti.mem_valuationBall_iff_inv_normalizedValuationWithZero_le
      (K := v.adicCompletion F) (n := (m v : ℤ)) (x := u v)
    rw [IsDedekindDomain.HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, inv_inv]
      at hmem
    exact hmem.mp <| valuationBallAddSubgroup_antitone
      (by exact Int.ofNat_le.mpr (Finset.le_sup hv) : (m v : ℤ) ≤ ((I.sup m : ℕ) : ℤ))
      (hu.1 v hv)

/-- Key finite-support realization lemma: every `g : LocalBruhatSpace (FiniteAdeleRing (𝓞 F) F)`
is invariant outside some finite set of places `S` and vanishes outside `S`-integral adeles, so
`g = finBruhatExtendS F S (finBruhatRetractS F S g)`. -/
theorem exists_finBruhatExtendS_eq
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)),
      finBruhatExtendS F S (finBruhatRetractS F S g) = g := by
  let A := IsDedekindDomain.FiniteAdeleRing (𝓞 F) F
  choose Ib nb hnb using fun b : A ↦ finiteAdeleBoxAddSubgroup_subset_nhds F g b
  choose Sb hSb using fun b : A ↦
    IsDedekindDomain.FiniteAdeleRing.exists_finset_mem_sIntegralAdeles b
  have hcomp : IsCompact (tsupport (g : A → ℂ)) := g.hasCompactSupport
  let boxSet : A → Set A := fun b ↦
    (fun u : A ↦ b + u) '' (finiteAdeleBoxAddSubgroup F (Ib b) (nb b : ℤ) : Set A)
  have hbox_open : ∀ b : A, IsOpen (boxSet b) := fun b ↦
    (Homeomorph.addLeft b).isOpenMap _ (isOpen_finiteAdeleBoxAddSubgroup F (Ib b) (nb b : ℤ))
  have hcov : tsupport (g : A → ℂ) ⊆ ⋃ b : A, boxSet b := fun a _ ↦
    mem_iUnion.mpr ⟨a, 0, zero_mem _, add_zero a⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover boxSet hbox_open hcov
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    t.biUnion (fun b ↦ Sb b ∪ Ib b)
  let N : ℕ := t.sup nb
  let small : AddSubgroup A := finiteAdeleBoxAddSubgroup F S (N : ℤ)
  have hsmall_le : ∀ b ∈ t, small ≤ finiteAdeleBoxAddSubgroup F (Ib b) (nb b : ℤ) := by
    intro b hbt u hu
    have hIbS : Ib b ⊆ S :=
      (Finset.subset_union_right (s₁ := Sb b) (s₂ := Ib b)).trans
        (Finset.subset_biUnion_of_mem (fun c ↦ Sb c ∪ Ib c) hbt)
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have hle : nb b ≤ N := Finset.le_sup hbt
      exact valuationBallAddSubgroup_antitone (by omega) (hu.1 v (hIbS hv))
    · by_cases hvS : v ∈ S
      · have h0 : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
            TauCeti.valuationBall (v.adicCompletion F) 0 := by
          rw [TauCeti.valuationBall_zero,
            IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers]
          rfl
        change u v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
        rw [h0]
        exact valuationBallAddSubgroup_antitone (by omega) (hu.1 v hvS)
      · exact hu.2 v hvS
  have hsupp_S : ∀ a ∈ tsupport (g : A → ℂ), ∀ v ∉ S, a v ∈ v.adicCompletionIntegers F := by
    intro a ha v hvS
    obtain ⟨b, hbt, hab⟩ := mem_iUnion₂.mp (ht ha)
    rcases hab with ⟨u, hu, rfl⟩
    have hvSb : v ∉ Sb b := fun hmem ↦
      hvS (Finset.mem_biUnion.mpr ⟨b, hbt, Finset.mem_union_left _ hmem⟩)
    have hvIb : v ∉ Ib b := fun hmem ↦
      hvS (Finset.mem_biUnion.mpr ⟨b, hbt, Finset.mem_union_right _ hmem⟩)
    exact add_mem
      (IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mp (hSb b) v hvSb)
      (hu.2 v hvIb)
  have hinv : ∀ (x u : A), u ∈ small → g (x + u) = g x := by
    intro x u hu
    by_cases hcov' : x ∈ ⋃ b ∈ t, boxSet b
    · obtain ⟨b, hbt, hxb⟩ := mem_iUnion₂.mp hcov'
      rcases hxb with ⟨w, hw, rfl⟩
      have hwu : w + u ∈ finiteAdeleBoxAddSubgroup F (Ib b) (nb b : ℤ) :=
        (finiteAdeleBoxAddSubgroup F (Ib b) (nb b : ℤ)).add_mem hw (hsmall_le b hbt hu)
      have h1 : g (b + (w + u)) = g b := hnb b (w + u) hwu
      have h2 : g (b + w) = g b := hnb b w hw
      simpa [add_assoc] using h1.trans h2.symm
    · have hxu_cov : x + u ∉ ⋃ b ∈ t, boxSet b := by
        intro hxu
        apply hcov'
        obtain ⟨b, hbt, hbxu⟩ := mem_iUnion₂.mp hxu
        rcases hbxu with ⟨w, hw, hEq⟩
        refine mem_iUnion₂.mpr ⟨b, hbt, w - u, ?_, ?_⟩
        · exact (finiteAdeleBoxAddSubgroup F (Ib b) (nb b : ℤ)).sub_mem hw (hsmall_le b hbt hu)
        · dsimp only at hEq
          calc b + (w - u) = (b + w) - u := by abel
            _ = (x + u) - u := by rw [hEq]
            _ = x := by abel
      have hgx : g x = 0 := by_contra fun h0 ↦ hcov' (ht (subset_tsupport _ h0))
      have hgxu : g (x + u) = 0 := by_contra fun h0 ↦ hxu_cov (ht (subset_tsupport _ h0))
      rw [hgxu, hgx]
  refine ⟨S, ?_⟩
  ext x
  rw [finBruhatExtendS_apply]
  by_cases hx : ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), finBruhatRetractS_apply]
    let u : A := zeroExtendS F S (fun v ↦ x v.1) - x
    have hu : u ∈ small := by
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have huv : u v = 0 := by
          change (zeroExtendS F S (fun w ↦ x w.1) v) - x v = 0
          change (if h : v ∈ S then x v else (0 : v.adicCompletion F)) - x v = 0
          simp [hv]
        rw [huv]
        exact TauCeti.zero_mem_valuationBall (N : ℤ)
      · have huv : u v = -x v := by
          change (zeroExtendS F S (fun w ↦ x w.1) v) - x v = -x v
          change (if h : v ∈ S then x v else (0 : v.adicCompletion F)) - x v = -x v
          simp [hv]
        rw [huv]
        exact neg_mem (hx v hv)
    have hsum : x + u = zeroExtendS F S (fun v ↦ x v.1) := by
      dsimp only [u]; abel
    rw [← hsum]
    exact hinv x u hu
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    symm
    exact by_contra fun h0 ↦ hx (hsupp_S x (subset_tsupport _ h0))

/-- Canonical continuous `ℂ`-linear map $\varinjlim_S \mathcal{S}(\mathbb{A}_{F, S}) \to_L
\mathcal{S}(\mathbb{A}_F)$ induced by the inclusions `adelicInclusionCLM F S`. -/
noncomputable def adelicColimitFwdCLM : AdelicSchwartzColimit F →L[ℂ] GlobalAdelicSchwartz F where
  toLinearMap :=
    Module.DirectLimit.lift ℂ (Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (SAdelicSchwartz F) (fun S S' (h : S ≤ S') ↦ (adelicTransitionCLM F h).toLinearMap)
      (fun S ↦ (adelicInclusionCLM F S).toLinearMap)
      (fun _ _ hSS' φ ↦ adelicInclusionCLM_comp_adelicTransitionCLM F hSS' φ)
  cont := by
    let fwdLM : AdelicSchwartzColimit F →ₗ[ℂ] GlobalAdelicSchwartz F :=
      Module.DirectLimit.lift ℂ (Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
        (SAdelicSchwartz F) (fun S S' (h : S ≤ S') ↦ (adelicTransitionCLM F h).toLinearMap)
        (fun S ↦ (adelicInclusionCLM F S).toLinearMap)
        (fun _ _ hSS' φ ↦ adelicInclusionCLM_comp_adelicTransitionCLM F hSS' φ)
    change @Continuous (AdelicSchwartzColimit F) (GlobalAdelicSchwartz F)
      (TauCeti.finalLocallyConvexTopology
        (fun S ↦ (adelicColimitOf F S).restrictScalars ℝ)) inferInstance fwdLM
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro S
    have hEq : (fwdLM ∘ (adelicColimitOf F S).restrictScalars ℝ) = adelicInclusionCLM F S := by
      ext φ x
      change fwdLM (adelicColimitOf F S φ) x = adelicInclusionCLM F S φ x
      have hof : fwdLM (adelicColimitOf F S φ) = adelicInclusionCLM F S φ :=
        Module.DirectLimit.lift_of _ _ _
      rw [hof]
    rw [hEq]
    exact (adelicInclusionCLM F S).continuous

@[simp]
theorem adelicColimitFwdCLM_of
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (φ : SAdelicSchwartz F S) :
    adelicColimitFwdCLM F (adelicColimitOf F S φ) = adelicInclusionCLM F S φ :=
  Module.DirectLimit.lift_of (fun S' ↦ (adelicInclusionCLM F S').toLinearMap)
    (fun _ _ hSS' ψ ↦ adelicInclusionCLM_comp_adelicTransitionCLM F hSS' ψ) φ

/-- The canonical inductive-limit map `adelicColimitFwdCLM F` is injective. -/
theorem injective_adelicColimitFwdCLM : Injective (adelicColimitFwdCLM F) :=
  Module.DirectLimit.lift_injective
    (fun S' ↦ (adelicInclusionCLM F S').toLinearMap)
    (fun _ _ hSS' ψ ↦ adelicInclusionCLM_comp_adelicTransitionCLM F hSS' ψ)
    fun S ↦ Function.LeftInverse.injective (adelicRetractSCLM_adelicInclusionCLM F S)

/-- Continuous `ℂ`-linear inverse $\mathcal{S}(\mathbb{A}_F) \to_L
\varinjlim_S \mathcal{S}(\mathbb{A}_{F, S})$ constructed on the direct-sum basis. -/
noncomputable def adelicColimitInvCLM : GlobalAdelicSchwartz F →L[ℂ] AdelicSchwartzColimit F := by
  let κ := BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
  let b := bruhatBasis (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
  let S_k : κ → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun k ↦
    (exists_finBruhatExtendS_eq F (b k)).choose
  let coordInner : ∀ k : κ, ArchSchwartz F →L[ℂ] SAdelicSchwartz F (S_k k) := fun k ↦
    { toFun := fun f ↦ SAdelicSchwartz.pure f (finBruhatRetractS F (S_k k) (b k))
      map_add' := fun f₁ f₂ ↦ SAdelicSchwartz.pure_add_left f₁ f₂ _
      map_smul' := fun c f ↦ SAdelicSchwartz.pure_smul_left c f _
      cont := by
        have hEq : (fun f : ArchSchwartz F ↦
            SAdelicSchwartz.pure f (finBruhatRetractS F (S_k k) (b k))) =
            (sAdelicFromTensorCLE F (S_k k)) ∘
              (InductiveTensor.tmulLeft (𝕜 := ℂ) (finBruhatRetractS F (S_k k) (b k))) :=
          funext fun f ↦ rfl
        rw [hEq]
        exact (sAdelicFromTensorCLE F (S_k k)).continuous.comp
          (InductiveTensor.continuous_tmulLeft _) }
  let coordMap : κ → ArchSchwartz F →L[ℂ] AdelicSchwartzColimit F := fun k ↦
    (adelicColimitOfCLM F (S_k k)).comp (coordInner k)
  let dsumInvLM : DirectSumLC ℂ κ (ArchSchwartz F) →ₗ[ℂ] AdelicSchwartzColimit F :=
    (Finsupp.lsum ℂ fun k ↦ (coordMap k).toLinearMap).comp DirectSumLC.equiv.toLinearMap
  have hdsum_cont : Continuous dsumInvLM := by
    change @Continuous (DirectSumLC ℂ κ (ArchSchwartz F)) (AdelicSchwartzColimit F)
      (TauCeti.finalLocallyConvexTopology
        (fun k : κ ↦ (DirectSumLC.single (𝕜 := ℂ) (E := ArchSchwartz F) k).restrictScalars ℝ))
      inferInstance dsumInvLM
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro k
    have hEq : (dsumInvLM ∘
        (DirectSumLC.single (𝕜 := ℂ) (E := ArchSchwartz F) k).restrictScalars ℝ) =
        coordMap k := funext fun f ↦ by
      change (Finsupp.lsum ℂ fun j ↦ (coordMap j).toLinearMap) (Finsupp.single k f) = coordMap k f
      rw [Finsupp.lsum_single]; rfl
    rw [hEq]
    exact (coordMap k).continuous
  let dsumInv : DirectSumLC ℂ κ (ArchSchwartz F) →L[ℂ] AdelicSchwartzColimit F :=
    { toLinearMap := dsumInvLM, cont := hdsum_cont }
  exact dsumInv.comp (adelicEquivDirectSumCLE F).toContinuousLinearMap

/-- Right-inverse identity `adelicColimitFwdCLM F (adelicColimitInvCLM F ψ) = ψ`. -/
theorem adelicColimitFwdCLM_inv (ψ : GlobalAdelicSchwartz F) :
    adelicColimitFwdCLM F (adelicColimitInvCLM F ψ) = ψ := by
  let κ := BruhatBasisIdx (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
  let b := bruhatBasis (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
  let S_k : κ → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun k ↦
    (exists_finBruhatExtendS_eq F (b k)).choose
  have hS_k : ∀ k : κ, finBruhatExtendS F (S_k k) (finBruhatRetractS F (S_k k) (b k)) = b k :=
    fun k ↦ (exists_finBruhatExtendS_eq F (b k)).choose_spec
  have hrec : ψ = (adelicEquivDirectSumCLE F).symm ((adelicEquivDirectSumCLE F) ψ) :=
    ((adelicEquivDirectSumCLE F).symm_apply_apply ψ).symm
  let z := (adelicEquivDirectSumCLE F) ψ
  have hz : z = ∑ k ∈ z.toFinsupp.support,
      DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k) :=
    (DirectSumLC.sum_single_eval (𝕜 := ℂ) z).symm
  have hψ : ψ = ∑ k ∈ z.toFinsupp.support,
      GlobalAdelicSchwartz.pure (z.toFinsupp k) (b k) := by
    conv_lhs => rw [hrec]
    change (adelicEquivDirectSumCLE F).symm z = _
    conv_lhs => arg 2; rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change adelicFromTensorCLE F
      ((inductiveTensorEquivDirectSumCLE b LocalBruhatSpace.topologicalSpace_def).symm
        (DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k))) = _
    rw [inductiveTensorEquivDirectSumCLE_symm_single, adelicFromTensorCLE_tmul]
  rw [hψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (adelicEquivDirectSumCLE F)
      (GlobalAdelicSchwartz.pure (z.toFinsupp k) (b k)) =
      DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k) := by
    change (inductiveTensorEquivDirectSumCLE b LocalBruhatSpace.topologicalSpace_def)
      ((adelicFromTensorCLE F).symm (GlobalAdelicSchwartz.pure (z.toFinsupp k) (b k))) = _
    rw [adelicFromTensorCLE_symm_pure, inductiveTensorEquivDirectSumCLE_tmul]
  have hinv_single : adelicColimitInvCLM F (GlobalAdelicSchwartz.pure (z.toFinsupp k) (b k)) =
      adelicColimitOf F (S_k k)
        (SAdelicSchwartz.pure (z.toFinsupp k) (finBruhatRetractS F (S_k k) (b k))) := by
    change ((Finsupp.lsum ℂ fun j ↦ _)
      (((adelicEquivDirectSumCLE F)
        (GlobalAdelicSchwartz.pure (z.toFinsupp k) (b k))).toFinsupp)) = _
    rw [h1, DirectSumLC.toFinsupp_single, Finsupp.lsum_single]
    rfl
  rw [hinv_single, adelicColimitFwdCLM_of, adelicInclusionCLM_pure, hS_k k]

/-- Canonical linear topological isomorphism
$\pi : \varinjlim_{S} \mathcal{S}(\mathbb{A}_{F, S}) \simeq_L \mathcal{S}(\mathbb{A}_F)$
identifying $\mathcal{S}(\mathbb{A}_F)$ with the locally convex inductive limit of the
$S$-adelic Schwartz--Bruhat spaces. -/
noncomputable def adelicColimitCLE : AdelicSchwartzColimit F ≃L[ℂ] GlobalAdelicSchwartz F :=
  ContinuousLinearEquiv.equivOfInverse (adelicColimitFwdCLM F) (adelicColimitInvCLM F)
    (fun z ↦ injective_adelicColimitFwdCLM F (adelicColimitFwdCLM_inv F (adelicColimitFwdCLM F z)))
    (adelicColimitFwdCLM_inv F)

@[simp]
theorem adelicColimitCLE_of
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (φ : SAdelicSchwartz F S) :
    adelicColimitCLE F (adelicColimitOf F S φ) = adelicInclusionCLM F S φ :=
  adelicColimitFwdCLM_of F S φ

/-- The finite-place projection operator
$\Pi_S = \pi_S \circ \mathrm{res}_S \in \mathcal{L}_\beta(\mathcal{S}(\mathbb{A}_F))$. -/
noncomputable def adelicProjCLM
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    GlobalAdelicSchwartz F →L[ℂ] GlobalAdelicSchwartz F :=
  (adelicInclusionCLM F S).comp (adelicRetractSCLM F S)

@[simp]
theorem adelicProjCLM_pure
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    adelicProjCLM F S (GlobalAdelicSchwartz.pure f g) =
      GlobalAdelicSchwartz.pure f (finBruhatExtendS F S (finBruhatRetractS F S g)) := by
  change adelicInclusionCLM F S (adelicRetractSCLM F S (GlobalAdelicSchwartz.pure f g)) = _
  rw [adelicRetractSCLM_pure, adelicInclusionCLM_pure]

private lemma finBruhatExtendS_finBruhatRetractS_of_subset
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    {g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)}
    (hg : finBruhatExtendS F S (finBruhatRetractS F S g) = g) :
    finBruhatExtendS F S' (finBruhatRetractS F S' g) = g := by
  have hg' : finBruhatExtendS F S'
      (finBruhatExtendSS' F hSS' (finBruhatRetractS F S g)) = g := by
    rw [finBruhatExtendS_comp_finBruhatExtendSS' F hSS', hg]
  conv_lhs => rw [← hg']
  rw [finBruhatRetractS_finBruhatExtendS, hg']

/-- Strong-operator-topology convergence $\Pi_S \to \mathrm{id}$:
as $S$ ranges over all finite sets of finite places of $F$ ordered by inclusion, the continuous
projections `adelicProjCLM F S` converge to `ContinuousLinearMap.id ℂ (GlobalAdelicSchwartz F)`
in the strong topology of uniform convergence on bounded subsets of $\mathcal{S}(\mathbb{A}_F)$. -/
theorem tendsto_adelicProjCLM_id :
    Tendsto (adelicProjCLM F) Filter.atTop
      (𝓝 (ContinuousLinearMap.id ℂ (GlobalAdelicSchwartz F))) := by
  have : PolynormableSpace ℂ (ArchSchwartz F) :=
    (isFrechetSpace_archSchwartz F).toPolynormableSpace
  have : T2Space (ArchSchwartz F) := (isFrechetSpace_archSchwartz F).t2Space
  have hsub : Tendsto
      (fun S ↦ adelicProjCLM F S - ContinuousLinearMap.id ℂ (GlobalAdelicSchwartz F))
      Filter.atTop (𝓝 0) := by
    rw [ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨B, U⟩ ⟨hB, hU⟩
    let e := adelicEquivDirectSumCLE F
    have heB : IsVonNBounded ℂ (e '' B) := hB.image e.toContinuousLinearMap
    obtain ⟨F₀, hsupp, _⟩ := DirectSumLC.isVonNBounded_directSumLC_iff.mp heB
    let b := bruhatBasis (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    choose S_k hS_k using fun k ↦ exists_finBruhatExtendS_eq F (b k)
    let S₀ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := F₀.biUnion S_k
    refine Filter.eventually_atTop.mpr ⟨S₀, fun S hS ψ hψB ↦ ?_⟩
    have hz_supp : (e ψ).toFinsupp.support ⊆ F₀ := hsupp (e ψ) ⟨ψ, hψB, rfl⟩
    have hproj_eq : adelicProjCLM F S ψ = ψ := by
      let z := e ψ
      have hz : z = ∑ k ∈ z.toFinsupp.support,
          DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k) :=
        (DirectSumLC.sum_single_eval (𝕜 := ℂ) z).symm
      have hψ_sum : ψ = ∑ k ∈ z.toFinsupp.support,
          GlobalAdelicSchwartz.pure (z.toFinsupp k) (b k) := by
        conv_lhs => rw [← e.symm_apply_apply ψ]
        change e.symm z = _
        conv_lhs => arg 2; rw [hz]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change adelicFromTensorCLE F
          ((inductiveTensorEquivDirectSumCLE b LocalBruhatSpace.topologicalSpace_def).symm
            (DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k))) = _
        rw [inductiveTensorEquivDirectSumCLE_symm_single, adelicFromTensorCLE_tmul]
      rw [hψ_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkF₀ : k ∈ F₀ := hz_supp hk
      have hSkS : S_k k ⊆ S := (Finset.subset_biUnion_of_mem S_k hkF₀).trans hS
      rw [adelicProjCLM_pure, finBruhatExtendS_finBruhatRetractS_of_subset F hSkS (hS_k k)]
    change adelicProjCLM F S ψ - ψ ∈ U
    rw [hproj_eq, sub_self]
    exact mem_of_mem_nhds hU
  have hid := hsub.add (tendsto_const_nhds (x := ContinuousLinearMap.id ℂ (GlobalAdelicSchwartz F)))
  simpa using hid

end Part5AndProjections

section ConcreteWitnesses

/-- Explicit nonzero global Schwartz--Bruhat function on $\mathbb{A}_F$ for any number field $F$. -/
noncomputable def adelicSchwartzNonzero (F : Type*) [Field F] [NumberField F] :
    GlobalAdelicSchwartz F :=
  GlobalAdelicSchwartz.pure (archSchwartzNonzero F) (finiteIntIndicator F)

/-- Definitional formula for `adelicSchwartzNonzero F`. -/
theorem adelicSchwartzNonzero_def (F : Type*) [Field F] [NumberField F] :
    adelicSchwartzNonzero F =
      GlobalAdelicSchwartz.pure (archSchwartzNonzero F) (finiteIntIndicator F) := rfl

/-- `adelicSchwartzNonzero F` is nonzero at `0 : 𝔸[F]`. -/
theorem adelicSchwartzNonzero_apply_zero (F : Type*) [Field F] [NumberField F] :
    adelicSchwartzNonzero F 0 ≠ 0 := by
  rw [adelicSchwartzNonzero_def, GlobalAdelicSchwartz.pure_apply, Prod.fst_zero, Prod.snd_zero,
    finiteIntIndicator_apply_zero, mul_one]
  exact archSchwartzEval_archSchwartzNonzero_zero_ne_zero F

/-- `adelicSchwartzNonzero F` is a nonzero element of `GlobalAdelicSchwartz F`. -/
theorem adelicSchwartzNonzero_ne_zero (F : Type*) [Field F] [NumberField F] :
    adelicSchwartzNonzero F ≠ 0 := fun h ↦
  adelicSchwartzNonzero_apply_zero F (by rw [h, GlobalAdelicSchwartz.zero_apply])

/-- `GlobalAdelicSchwartz F` is nontrivial for every number field `F`. -/
theorem nontrivial_adelicSchwartz (F : Type*) [Field F] [NumberField F] :
    Nontrivial (GlobalAdelicSchwartz F) :=
  ⟨⟨adelicSchwartzNonzero F, 0, adelicSchwartzNonzero_ne_zero F⟩⟩

/-- `SAdelicSchwartz F S` is nontrivial for every number field `F` and finite set `S` of finite
places. -/
theorem nontrivial_sAdelicSchwartz (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Nontrivial (SAdelicSchwartz F S) :=
  ⟨⟨SAdelicSchwartz.pure (archSchwartzNonzero F) (sIntIndicator F S), 0, fun h ↦ by
    have h0 := congrArg (fun φ : SAdelicSchwartz F S ↦ φ 0) h
    rw [SAdelicSchwartz.pure_apply, Prod.fst_zero, Prod.snd_zero, sIntIndicator_apply_zero,
      mul_one, SAdelicSchwartz.zero_apply] at h0
    exact archSchwartzEval_archSchwartzNonzero_zero_ne_zero F h0⟩⟩

/-- Explicit nonzero global Schwartz--Bruhat function on $\mathbb{A}_\mathbb{Q}$. -/
noncomputable def adelicSchwartzNonzeroRat : GlobalAdelicSchwartz ℚ :=
  adelicSchwartzNonzero ℚ

/-- Definitional formula for `adelicSchwartzNonzeroRat`. -/
theorem adelicSchwartzNonzeroRat_def :
    adelicSchwartzNonzeroRat =
      GlobalAdelicSchwartz.pure (archSchwartzNonzero ℚ) (finiteIntIndicator ℚ) := rfl

/-- `adelicSchwartzNonzeroRat` is nonzero at `0 : 𝔸[ℚ]`. -/
theorem adelicSchwartzNonzeroRat_apply_zero : adelicSchwartzNonzeroRat 0 ≠ 0 :=
  adelicSchwartzNonzero_apply_zero ℚ

/-- `adelicSchwartzNonzeroRat` is nonzero in `GlobalAdelicSchwartz ℚ`. -/
theorem adelicSchwartzNonzeroRat_ne_zero : adelicSchwartzNonzeroRat ≠ 0 :=
  adelicSchwartzNonzero_ne_zero ℚ

/-- Concrete non-vacuity witness: `GlobalAdelicSchwartz ℚ` is nontrivial. -/
theorem nontrivial_adelicSchwartz_rat : Nontrivial (GlobalAdelicSchwartz ℚ) :=
  nontrivial_adelicSchwartz ℚ

/-- Concrete non-vacuity witness: `SAdelicSchwartz ℚ S` is nontrivial for every finite set `S` of
finite places of `ℚ`. -/
theorem nontrivial_sAdelicSchwartz_rat
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) :
    Nontrivial (SAdelicSchwartz ℚ S) :=
  nontrivial_sAdelicSchwartz ℚ S

end ConcreteWitnesses

end NumberField.AdelicSchwartz
