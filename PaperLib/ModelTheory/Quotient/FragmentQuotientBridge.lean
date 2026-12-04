module

public import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
public import PaperLib.ModelTheory.MultiSorted.FragmentBridge
public import PaperLib.ModelTheory.Quotient.TwoSortQuotient
public import PaperLib.ModelTheory.Quotient.TwoSortElimination

import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation
import PaperLib.ModelTheory.Interpretation.InterpretationBridges
import PaperLib.ModelTheory.Interpretation.InterpretationComposition
import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation
import PaperLib.ModelTheory.MultiSorted.Basic
import PaperLib.ModelTheory.MultiSorted.Defs
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
import PaperLib.ModelTheory.MultiSorted.Syntax
import PaperLib.ModelTheory.MultiSorted.SyntacticFragment
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Sorted Fragment Bridges, Two-Sorted Quotient Compatibility, and Fraction-Pair Witness

This module develops the identity, composition, conservative-reduct, and language-morphism
calculus for multi-sorted fragment bridges (`FirstOrder.MSLanguage.MSBridge`), bridges
`SyntacticInterpretationD` and `Interpretation.toCoordinateInterpretation` imaginary-sort quotients
`M^d / E` with `MSBridge` via `syntacticQuotientHomeBridge` and
`syntacticQuotient_toMSBridge_twoSort_compat`, and establishes concrete positive and sharpness
witnesses via the 2-dimensional fraction-pair interpretation of `ℚ` inside `ℤ`.
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ModelTheory.Quotient.msBridgeId`,
  `PaperLib.ModelTheory.Quotient.msBridgeComp`,
  `PaperLib.ModelTheory.Quotient.msBridge_comp_preserves_isInterpretation`,
  `PaperLib.ModelTheory.Quotient.msBridge_comp_preserves_isElimination`,
  `PaperLib.ModelTheory.Quotient.msBridge_comp_preserves_isSurjective`,
  `PaperLib.ModelTheory.Quotient.msBridge_comp_preserves_isMonotone`,
  `PaperLib.ModelTheory.Quotient.msBridge_comp_preserves_extends`,
  `PaperLib.ModelTheory.Quotient.msBridge_comp_isBitranslation`: identity and composition
  closure laws for `MSBridge`.
- `PaperLib.ModelTheory.Quotient.msBridge_ofSubset_isInterpretation_id_iff`,
  `PaperLib.ModelTheory.Quotient.msBridge_ofSubset_isElimination_id_iff`,
  `PaperLib.ModelTheory.Quotient.msBridge_ofSubset_modelsNonempty_iff`,
  `PaperLib.ModelTheory.Quotient.msBridge_ofSubset_reductConservative_simp`,
  `PaperLib.ModelTheory.Quotient.msBridge_ofSubset_isBitranslation`,
  `PaperLib.ModelTheory.Quotient.msBridgeOfLHom`: conservative-reduct characterizations and
  reduct bridges induced by `MSLanguage.LHom`.
- `PaperLib.ModelTheory.Quotient.syntacticQuotientHomeBridge`,
  `PaperLib.ModelTheory.Quotient.twoSortCoordMSStruct_models_twoSortQuotTheory`,
  `PaperLib.ModelTheory.Quotient.syntacticInterpretationD_coordQuot_compat`,
  `PaperLib.ModelTheory.Quotient.`
  `syntacticQuotientHomeBridge_isSurjective_of_interprets`,
  `PaperLib.ModelTheory.Quotient.syntacticQuotient_toMSBridge_twoSort_compat`,
  `PaperLib.ModelTheory.Quotient.toCoordinateInterpretation_id_domain_simp`,
  `PaperLib.ModelTheory.Quotient.toCoordinateInterpretation_id_interpFun_simp`,
  `PaperLib.ModelTheory.Quotient.isSurjectiveOnDomain_toCoordinateInterpretation_id`: canonical
  two-sorted quotient bridge, coordinate-quotient compatibility, and conservative sort elimination.
- `PaperLib.ModelTheory.Quotient.fractionPairInterp`,
  `PaperLib.ModelTheory.Quotient.fractionPairProj`,
  `PaperLib.ModelTheory.Quotient.fractionPairInterp_interprets_rat`:
  2D fraction-pair interpretation of `ℚ` inside `ℤ` (`ℤ² / ~ ≃ ℚ`) (accompanied by internal
  positive quotient-bridge and empty-domain sharpness witnesses).
-/

public section

namespace PaperLib.ModelTheory.Quotient

/-! ### 1. `MSBridge` Identity, Composition, and Conservative Reducts -/




section BridgeCalculus

open Set FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ u₄ v₄ w₄

variable {S₁ : Type w₁} {S₂ : Type w₂} {S₃ : Type w₃} {S₄ : Type w₄}
  {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
  {L₃ : MSLanguage.{u₃, v₃, w₃} S₃} {L₄ : MSLanguage.{u₄, v₄, w₄} S₄}

/-- Identity bridge on a multi-sorted context `C : MSFragTheory L₁`. -/
def msBridgeId (C : MSFragTheory L₁) : MSBridge C C where
  sigma := _root_.id

/-- Definitional unfolding of `msBridgeId`. -/
theorem msBridgeId_def (C : MSFragTheory L₁) : msBridgeId C = ⟨_root_.id⟩ := by rfl

/-- Evaluating `msBridgeId C` on a model returns that model unchanged. -/
@[simp, grind =] theorem msBridgeId_onModel (C : MSFragTheory L₁)
    (M : MSStruct L₁) (hM : M.Models C.theory) :
    (msBridgeId C).onModel M hM = M := by rfl

/-- `_root_.id` is an interpretation for `msBridgeId C`. -/
theorem msBridgeId_isInterpretation (C : MSFragTheory L₁) :
    (msBridgeId C).IsInterpretation _root_.id :=
  ⟨mapsTo_id _, fun _ _ M hM ↦ by rw [msBridgeId_onModel]; rfl⟩

/-- `_root_.id` is an elimination for `msBridgeId C`. -/
theorem msBridgeId_isElimination (C : MSFragTheory L₁) :
    (msBridgeId C).IsElimination _root_.id :=
  ⟨mapsTo_id _, fun _ _ M hM ↦ by rw [msBridgeId_onModel]; rfl⟩

/-- `msBridgeId C` satisfies `(sur)`. -/
theorem msBridgeId_isSurjective (C : MSFragTheory L₁) :
    (msBridgeId C).IsSurjective :=
  fun N hN ↦ ⟨N, hN, by rw [msBridgeId_onModel]⟩

/-- `msBridgeId C` satisfies `(mon)`. -/
theorem msBridgeId_isMonotone (C : MSFragTheory L₁) :
    (msBridgeId C).IsMonotone :=
  MSBridge.isMonotone_of_isElimination (msBridgeId_isElimination C)

/-- Composition of two multi-sorted bridges `B₁₂ : MSBridge C₁ C₂` and
`B₂₃ : MSBridge C₂ C₃`. -/
def msBridgeComp {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    (B₁₂ : MSBridge C₁ C₂) (B₂₃ : MSBridge C₂ C₃) : MSBridge C₁ C₃ where
  sigma M := B₁₂.sigma (B₂₃.sigma M)

/-- Definitional unfolding of `msBridgeComp`. -/
theorem msBridgeComp_def {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    (B₁₂ : MSBridge C₁ C₂) (B₂₃ : MSBridge C₂ C₃) :
    msBridgeComp B₁₂ B₂₃ = ⟨fun M ↦ B₁₂.sigma (B₂₃.sigma M)⟩ := by rfl

/-- Evaluating `msBridgeComp B₁₂ B₂₃` on `M` applies `B₂₃` then `B₁₂`. -/
@[simp, grind =] theorem msBridgeComp_onModel {C₁ : MSFragTheory L₁}
    {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    (B₁₂ : MSBridge C₁ C₂) (B₂₃ : MSBridge C₂ C₃)
    (M : MSStruct L₃) (hM : M.Models C₃.theory) :
    (msBridgeComp B₁₂ B₂₃).onModel M hM =
      B₁₂.onModel (B₂₃.onModel M hM) (B₂₃.onModel_models M hM) := by rfl

/-- Left identity law for bridge composition. -/
@[simp] theorem msBridgeComp_id_left {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂}
    (B : MSBridge C₁ C₂) : msBridgeComp (msBridgeId C₁) B = B := by
  cases B; rfl

/-- Right identity law for bridge composition. -/
@[simp] theorem msBridgeComp_id_right {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂}
    (B : MSBridge C₁ C₂) : msBridgeComp B (msBridgeId C₂) = B := by
  cases B; rfl

/-- Associativity of bridge composition. -/
theorem msBridgeComp_assoc {C₁ : MSFragTheory L₁} {C₂ : MSFragTheory L₂}
    {C₃ : MSFragTheory L₃} {C₄ : MSFragTheory L₄}
    (B₁₂ : MSBridge C₁ C₂) (B₂₃ : MSBridge C₂ C₃) (B₃₄ : MSBridge C₃ C₄) :
    msBridgeComp (msBridgeComp B₁₂ B₂₃) B₃₄ =
      msBridgeComp B₁₂ (msBridgeComp B₂₃ B₃₄) := by rfl

/-- Bridge composition preserves interpretations: if `B₁₂` has interpretation `ι₁` and
`B₂₃` has interpretation `ι₂`, then `msBridgeComp B₁₂ B₂₃` has interpretation `ι₂ ∘ ι₁`. -/
theorem msBridge_comp_preserves_isInterpretation {C₁ : MSFragTheory L₁}
    {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    {B₁₂ : MSBridge C₁ C₂} {B₂₃ : MSBridge C₂ C₃}
    {ι₁ : L₁.MSSentence → L₂.MSSentence} {ι₂ : L₂.MSSentence → L₃.MSSentence}
    (hι₁ : B₁₂.IsInterpretation ι₁) (hι₂ : B₂₃.IsInterpretation ι₂) :
    (msBridgeComp B₁₂ B₂₃).IsInterpretation (ι₂ ∘ ι₁) := by
  refine ⟨hι₂.1.comp hι₁.1, fun φ hφ M hM ↦ ?_⟩
  rw [msBridgeComp_onModel, hι₁.2 hφ, hι₂.2 (hι₁.1 hφ)]
  rfl

/-- Bridge composition preserves eliminations: if `B₁₂` has elimination `ε₁` and `B₂₃`
has elimination `ε₂`, then `msBridgeComp B₁₂ B₂₃` has elimination `ε₁ ∘ ε₂`. -/
theorem msBridge_comp_preserves_isElimination {C₁ : MSFragTheory L₁}
    {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    {B₁₂ : MSBridge C₁ C₂} {B₂₃ : MSBridge C₂ C₃}
    {ε₁ : L₂.MSSentence → L₁.MSSentence} {ε₂ : L₃.MSSentence → L₂.MSSentence}
    (hε₁ : B₁₂.IsElimination ε₁) (hε₂ : B₂₃.IsElimination ε₂) :
    (msBridgeComp B₁₂ B₂₃).IsElimination (ε₁ ∘ ε₂) := by
  refine ⟨hε₁.1.comp hε₂.1, fun ψ hψ M hM ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [msBridgeComp_onModel, hε₁.2 (hε₂.1 hψ), hε₂.2 hψ]

/-- Bridge composition preserves surjectivity `(sur)` when `B₁₂` carries an
interpretation `ι₁`. -/
theorem msBridge_comp_preserves_isSurjective {C₁ : MSFragTheory L₁}
    {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    {B₁₂ : MSBridge C₁ C₂} {B₂₃ : MSBridge C₂ C₃}
    {ι₁ : L₁.MSSentence → L₂.MSSentence}
    (hι₁ : B₁₂.IsInterpretation ι₁) (hsur₁ : B₁₂.IsSurjective)
    (hsur₂ : B₂₃.IsSurjective) :
    (msBridgeComp B₁₂ B₂₃).IsSurjective := by
  intro N₁ hN₁
  obtain ⟨N₂, hN₂, hEq₁⟩ := hsur₁ N₁ hN₁
  obtain ⟨M, hM, hEq₂⟩ := hsur₂ N₂ hN₂
  refine ⟨M, hM, hEq₁.trans ?_⟩
  ext φ
  simp only [MSStruct.mem_fragmentTheory, msBridgeComp_onModel]
  refine ⟨fun ⟨h1, hφ⟩ ↦ ⟨?_, hφ⟩, fun ⟨h1, hφ⟩ ↦ ⟨?_, hφ⟩⟩
  · have hmem : ι₁ φ ∈ (B₂₃.onModel M hM).fragmentTheory C₂.fragment := by
      rw [← hEq₂]; exact ⟨(hι₁.2 hφ N₂ hN₂).mp h1, hι₁.1 hφ⟩
    exact (hι₁.2 hφ (B₂₃.onModel M hM) (B₂₃.onModel_models M hM)).mpr hmem.1
  · have hmem : ι₁ φ ∈ N₂.fragmentTheory C₂.fragment := by
      rw [hEq₂]
      exact ⟨(hι₁.2 hφ (B₂₃.onModel M hM) (B₂₃.onModel_models M hM)).mp h1, hι₁.1 hφ⟩
    exact (hι₁.2 hφ N₂ hN₂).mpr hmem.1

/-- Bridge composition preserves monotonicity `(mon)`. -/
theorem msBridge_comp_preserves_isMonotone {C₁ : MSFragTheory L₁}
    {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    {B₁₂ : MSBridge C₁ C₂} {B₂₃ : MSBridge C₂ C₃}
    (hmon₁ : B₁₂.IsMonotone) (hmon₂ : B₂₃.IsMonotone) :
    (msBridgeComp B₁₂ B₂₃).IsMonotone :=
  fun M M' hM hM' hsub ↦ hmon₂ M M' hM hM'
    (hmon₁ (B₂₃.onModel M hM) (B₂₃.onModel M' hM')
      (B₂₃.onModel_models M hM) (B₂₃.onModel_models M' hM') hsub)

/-- Bridge composition preserves the bridge extension relation `Extends`. -/
theorem msBridge_comp_preserves_extends {C₁ C₁' : MSFragTheory L₁}
    {C₂ C₂' : MSFragTheory L₂} {C₃ C₃' : MSFragTheory L₃}
    {B₁₂ : MSBridge C₁ C₂} {B₁₂' : MSBridge C₁' C₂'}
    {B₂₃ : MSBridge C₂ C₃} {B₂₃' : MSBridge C₂' C₃'}
    (hext₁ : B₁₂.Extends B₁₂') (hext₂ : B₂₃.Extends B₂₃') :
    (msBridgeComp B₁₂ B₂₃).Extends (msBridgeComp B₁₂' B₂₃') := by
  rcases hext₁ with ⟨h₁, _, hsig₁⟩
  rcases hext₂ with ⟨_, h₃, hsig₂⟩
  refine ⟨h₁, h₃, fun M hM' ↦ ?_⟩
  simp only [msBridgeComp_onModel]
  have hB₂₃ : B₂₃'.onModel M hM' = B₂₃.onModel M (hM'.mono (MSFragTheory.theory_subset h₃)) :=
    hsig₂ M hM'
  have hsig_eq : B₁₂'.onModel (B₂₃'.onModel M hM') (B₂₃'.onModel_models M hM') =
      B₁₂'.onModel (B₂₃.onModel M (hM'.mono (MSFragTheory.theory_subset h₃)))
        (hB₂₃ ▸ B₂₃'.onModel_models M hM') :=
    congrArg (fun p ↦ (B₁₂'.sigma p).1) (Subtype.ext hB₂₃)
  rw [hsig_eq, hsig₁]

/-- Composite bridges with interpretations, eliminations, and `(sur)` induce a bitranslation
between the outer contexts. -/
theorem msBridge_comp_isBitranslation {C₁ : MSFragTheory L₁}
    {C₂ : MSFragTheory L₂} {C₃ : MSFragTheory L₃}
    {B₁₂ : MSBridge C₁ C₂} {B₂₃ : MSBridge C₂ C₃}
    {ι₁ : L₁.MSSentence → L₂.MSSentence} {ι₂ : L₂.MSSentence → L₃.MSSentence}
    {ε₁ : L₂.MSSentence → L₁.MSSentence} {ε₂ : L₃.MSSentence → L₂.MSSentence}
    (hι₁ : B₁₂.IsInterpretation ι₁) (hι₂ : B₂₃.IsInterpretation ι₂)
    (hε₁ : B₁₂.IsElimination ε₁) (hε₂ : B₂₃.IsElimination ε₂)
    (hsur₁ : B₁₂.IsSurjective) (hsur₂ : B₂₃.IsSurjective) :
    C₁.IsBitranslation C₃ (ι₂ ∘ ι₁) (ε₁ ∘ ε₂) :=
  MSBridge.isBitranslation_of_isSurjective
    (msBridge_comp_preserves_isInterpretation hι₁ hι₂)
    (msBridge_comp_preserves_isElimination hε₁ hε₂)
    (msBridge_comp_preserves_isSurjective hι₁ hsur₁ hsur₂)

/-- `_root_.id` is an interpretation for `MSBridge.ofSubset hT` iff
`C₁.fragment ≤ C₂.fragment`. -/
theorem msBridge_ofSubset_isInterpretation_id_iff {C₁ C₂ : MSFragTheory L₁}
    (hT : C₁.theory ⊆ C₂.theory) :
    (MSBridge.ofSubset hT).IsInterpretation _root_.id ↔ C₁.fragment ≤ C₂.fragment :=
  ⟨fun h _ hφ ↦ h.1 hφ, fun hF ↦ ⟨fun _ hφ ↦ hF hφ, fun _ _ M hM ↦ by simp⟩⟩

/-- `_root_.id` is an elimination for `MSBridge.ofSubset hT` iff
`C₂.fragment ≤ C₁.fragment`. -/
theorem msBridge_ofSubset_isElimination_id_iff {C₁ C₂ : MSFragTheory L₁}
    (hT : C₁.theory ⊆ C₂.theory) :
    (MSBridge.ofSubset hT).IsElimination _root_.id ↔ C₂.fragment ≤ C₁.fragment :=
  ⟨fun h _ hψ ↦ h.1 hψ, fun hF ↦ ⟨fun _ hψ ↦ hF hψ, fun _ _ M hM ↦ by simp⟩⟩

/-- When `MSBridge.ofSubset hT` satisfies `(sur)`, `C₂.theory` is conservative over `C₁.theory`
for sentences in `C₁.fragment`. -/
theorem msBridge_ofSubset_modelsNonempty_iff {C₁ C₂ : MSFragTheory L₁}
    (hT : C₁.theory ⊆ C₂.theory) (hsur : (MSBridge.ofSubset hT).IsSurjective)
    {φ : L₁.MSSentence} (hφ : φ ∈ C₁.fragment) :
    C₂.theory.ModelsNonempty φ ↔ C₁.theory.ModelsNonempty φ := by
  refine ⟨fun hm ↦ ?_, fun hm M₀ inst hne hM₂ ↦ hm M₀ (fun ψ hψ ↦ hM₂ ψ (hT hψ))⟩
  rw [MSTheory.modelsNonempty_iff_forall_msStruct] at hm ⊢
  intro N hN
  obtain ⟨M, hM, hEq⟩ := hsur N hN
  have hmem : φ ∈ N.fragmentTheory C₁.fragment := by
    rw [hEq, MSBridge.ofSubset_onModel]; exact ⟨hm M hM, hφ⟩
  exact hmem.1

/-- Simplification form of conservative reduct equivalence for surjective inclusion bridges
`MSBridge.ofSubset hT`. -/
@[simp] theorem msBridge_ofSubset_reductConservative_simp {C₁ C₂ : MSFragTheory L₁}
    (hT : C₁.theory ⊆ C₂.theory) (hsur : (MSBridge.ofSubset hT).IsSurjective) :
    C₂.theory.fragmentConsequences C₁.fragment =
      C₁.theory.fragmentConsequences C₁.fragment := by
  ext φ
  simp only [MSTheory.mem_fragmentConsequences]
  exact and_congr_left (fun hφ ↦ msBridge_ofSubset_modelsNonempty_iff hT hsur hφ)

/-- A surjective inclusion bridge `MSBridge.ofSubset hT` with equal fragments induces a
bitranslation via `(_root_.id, _root_.id)`. -/
theorem msBridge_ofSubset_isBitranslation {C₁ C₂ : MSFragTheory L₁}
    (hT : C₁.theory ⊆ C₂.theory) (hF : C₁.fragment = C₂.fragment)
    (hsur : (MSBridge.ofSubset hT).IsSurjective) :
    C₁.IsBitranslation C₂ _root_.id _root_.id :=
  MSBridge.isBitranslation_of_isSurjective
    ((msBridge_ofSubset_isInterpretation_id_iff hT).mpr (le_of_eq hF))
    ((msBridge_ofSubset_isElimination_id_iff hT).mpr (le_of_eq hF.symm))
    hsur

/-- Bridge induced by a language morphism `ϕ : L₁ →ᴸ L₂` between languages of matching symbol
universes, taking `ϕ.reduct` of each model of `T₂` when `ϕ.onTheory T₁ ⊆ T₂`. -/
def msBridgeOfLHom {S : Type w₁} {L₁ L₂ : MSLanguage.{u₁, v₁, w₁} S}
    (ϕ : L₁ →ᴸ L₂) {F₁ : MSFragment L₁} {F₂ : MSFragment L₂}
    {T₁ : L₁.MSTheory} {T₂ : L₂.MSTheory} (hT : ϕ.onTheory T₁ ⊆ T₂) :
    MSBridge ⟨F₁, T₁⟩ ⟨F₂, T₂⟩ where
  sigma M :=
    let _ : L₂.MSStructure M.1.carrier := M.1.struc
    let str₁ : L₁.MSStructure M.1.carrier := ϕ.reduct M.1.carrier
    have _ : ϕ.IsExpansionOn M.1.carrier := ϕ.isExpansionOn_reduct M.1.carrier
    ⟨{ carrier := M.1.carrier, struc := str₁, nonempty := M.1.nonempty }, fun φ hφ ↦
      (@LHom.realize_onSentence S L₁ L₂ M.1.carrier str₁ M.1.struc ϕ _ φ).mp
        (M.2 (ϕ.onSentence φ) (hT ⟨φ, hφ, rfl⟩))⟩

/-- Definitional unfolding of `msBridgeOfLHom`. -/
theorem msBridgeOfLHom_def {S : Type w₁} {L₁ L₂ : MSLanguage.{u₁, v₁, w₁} S}
    (ϕ : L₁ →ᴸ L₂) {F₁ : MSFragment L₁} {F₂ : MSFragment L₂}
    {T₁ : L₁.MSTheory} {T₂ : L₂.MSTheory} (hT : ϕ.onTheory T₁ ⊆ T₂) :
    msBridgeOfLHom (F₁ := F₁) (F₂ := F₂) ϕ hT =
      ⟨fun M ↦
        let _ : L₂.MSStructure M.1.carrier := M.1.struc
        let _ : L₁.MSStructure M.1.carrier := ϕ.reduct M.1.carrier
        ⟨{ carrier := M.1.carrier, struc := ϕ.reduct M.1.carrier, nonempty := M.1.nonempty },
          fun φ hφ ↦ by
          have _ : ϕ.IsExpansionOn M.1.carrier := ϕ.isExpansionOn_reduct M.1.carrier
          exact (ϕ.realize_onSentence φ).mp (M.2 (ϕ.onSentence φ) (hT ⟨φ, hφ, rfl⟩))⟩⟩ := by rfl

/-- Evaluating `msBridgeOfLHom` on a model `M` yields the `ϕ.reduct` structure on
`M.carrier`. -/
@[simp, grind =] theorem msBridgeOfLHom_onModel {S : Type w₁}
    {L₁ L₂ : MSLanguage.{u₁, v₁, w₁} S} (ϕ : L₁ →ᴸ L₂)
    {F₁ : MSFragment L₁} {F₂ : MSFragment L₂} {T₁ : L₁.MSTheory} {T₂ : L₂.MSTheory}
    (hT : ϕ.onTheory T₁ ⊆ T₂) (M : MSStruct L₂) (hM : M.Models T₂) :
    (msBridgeOfLHom (F₁ := F₁) (F₂ := F₂) ϕ hT).onModel M hM =
      { carrier := M.carrier, struc := ϕ.reduct M.carrier, nonempty := M.nonempty } := by rfl

/-- `ϕ.onSentence` is an interpretation for `msBridgeOfLHom ϕ hT` whenever
`MapsTo ϕ.onSentence F₁ F₂`. -/
theorem msBridgeOfLHom_isInterpretation {S : Type w₁}
    {L₁ L₂ : MSLanguage.{u₁, v₁, w₁} S} (ϕ : L₁ →ᴸ L₂)
    {F₁ : MSFragment L₁} {F₂ : MSFragment L₂} {T₁ : L₁.MSTheory} {T₂ : L₂.MSTheory}
    (hT : ϕ.onTheory T₁ ⊆ T₂) (hmap : MapsTo ϕ.onSentence F₁ F₂) :
    (msBridgeOfLHom (F₁ := F₁) (F₂ := F₂) ϕ hT).IsInterpretation ϕ.onSentence := by
  refine ⟨hmap, fun φ _ M hM ↦ ?_⟩
  rw [msBridgeOfLHom_onModel]
  let _ : L₂.MSStructure M.carrier := M.struc
  let str₁ : L₁.MSStructure M.carrier := ϕ.reduct M.carrier
  have _ : ϕ.IsExpansionOn M.carrier := ϕ.isExpansionOn_reduct M.carrier
  exact (@LHom.realize_onSentence S L₁ L₂ M.carrier str₁ M.struc ϕ _ φ).symm

end BridgeCalculus

/-! ### 2. Two-Sorted Quotient Bridge Compatibility -/

section TwoSortBridgeCompatibility

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

universe u₁ v₁ u₂ v₂ u v w w₁ w₂

/-- Canonical bridge taking the sort-`false` base reduct of any model of
`twoSortQuotTheory S T₂`. -/
def syntacticQuotientHomeBridge {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory) :
    MSBridge ⟨⊤, MSTheory.equivSingleSorted.symm T₂⟩ ⟨⊤, twoSortQuotTheory S T₂⟩ where
  sigma M :=
    let _ := twoSortBaseStructure L₂ L₁ d M.1.carrier
    let str₀ := MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M.1.carrier)
    have hM₀ : @MSTheory.Models Unit (MSLanguage.ofSingleSorted L₂)
        (fun _ ↦ M.1.carrier false) str₀ (MSTheory.equivSingleSorted.symm T₂) := by
      rw [← MSTheory.models_equivSingleSorted, Equiv.apply_symm_apply]
      exact ((models_twoSortQuotTheory_iff S T₂ M.1).mp M.2).1
    ⟨{ carrier := fun _ ↦ M.1.carrier false, struc := str₀,
       nonempty := fun _ ↦ M.1.nonempty false }, hM₀⟩

/-- Definitional unfolding of `syntacticQuotientHomeBridge`. -/
theorem syntacticQuotientHomeBridge_def {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory) :
    syntacticQuotientHomeBridge S T₂ =
      ⟨fun M ↦
        ⟨{ carrier := fun _ ↦ M.1.carrier false,
           struc := MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M.1.carrier),
           nonempty := fun _ ↦ M.1.nonempty false }, by
          let _ := twoSortBaseStructure L₂ L₁ d M.1.carrier
          let _ := MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M.1.carrier)
          change (fun _ : Unit ↦ M.1.carrier false) ⊨ MSTheory.equivSingleSorted.symm T₂
          rw [← MSTheory.models_equivSingleSorted, Equiv.apply_symm_apply]
          exact ((models_twoSortQuotTheory_iff S T₂ M.1).mp M.2).1⟩⟩ := by rfl

/-- Evaluating `syntacticQuotientHomeBridge S T₂` on `M` returns the single-sorted base
reduct on `fun _ ↦ M.carrier false`. -/
@[simp, grind =] theorem syntacticQuotientHomeBridge_onModel {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory)
    (M : MSStruct (twoSortQuotLang L₂ L₁ d)) (hM : M.Models (twoSortQuotTheory S T₂)) :
    (syntacticQuotientHomeBridge S T₂).onModel M hM =
      { carrier := fun _ ↦ M.carrier false,
        struc := MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M.carrier),
        nonempty := fun _ ↦ M.nonempty false } := by rfl

/-- `embedBaseMSSentence` is an interpretation for `syntacticQuotientHomeBridge S T₂`. -/
theorem syntacticQuotientHomeBridge_isInterpretation {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory) :
    (syntacticQuotientHomeBridge S T₂).IsInterpretation embedBaseMSSentence := by
  refine ⟨fun _ _ ↦ MSFragment.mem_top _, fun φ _ M hM ↦ ?_⟩
  rw [syntacticQuotientHomeBridge_onModel]
  exact (realize_embedBaseMSSentence (L₂ := L₂) (L₁ := L₁) (d := d) M.carrier φ).symm

/-- `elimTwoSortSentence S` is an elimination for `syntacticQuotientHomeBridge S T₂`. -/
theorem syntacticQuotientHomeBridge_isElimination {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory) :
    (syntacticQuotientHomeBridge S T₂).IsElimination (elimTwoSortSentence S) := by
  refine ⟨fun _ _ ↦ MSFragment.mem_top _, fun ψ _ M hM ↦ ?_⟩
  rw [syntacticQuotientHomeBridge_onModel]
  exact realize_elimTwoSortSentence_iff S T₂ M hM ψ

/-- Whenever `hS : S.Interprets M N π` and `M ⊨ T₂`, the canonical two-sorted quotient
structure `twoSortCoordMSStruct hS.toEmptyInterpretation` models `twoSortQuotTheory S T₂`. -/
theorem twoSortCoordMSStruct_models_twoSortQuotTheory
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {T₂ : L₂.Theory}
    {N : Type w₁} {M : Type (max u₁ u₂ v₁ v₂)} [FirstOrder.Language.Structure L₂ M]
    [FirstOrder.Language.Structure L₁ N] [Nonempty M] [Nonempty N]
    {π : (Fin d → M) → N} (hS : S.Interprets M N π)
    (hT₂ : FirstOrder.Language.Theory.Model M T₂) :
    (twoSortCoordMSStruct hS.toEmptyInterpretation).Models (twoSortQuotTheory S T₂) := by
  let I := hS.toEmptyInterpretation
  let _ := coordQuotStructure I
  let _ : (twoSortQuotLang L₂ L₁ d).MSStructure (twoSortCoordMSStruct I).carrier :=
    (twoSortCoordMSStruct I).struc
  let _ : FirstOrder.Language.Structure L₂ ((twoSortCoordMSStruct I).carrier false) :=
    twoSortBaseStructure L₂ L₁ d (twoSortCoordMSStruct I).carrier
  refine (models_twoSortQuotTheory_iff S T₂ (twoSortCoordMSStruct I)).mpr ?_
  have hdom_iff : ∀ xv : Fin d → M,
      xv ∈ I.toCoordinateInterpretation.domain ↔ S.domFormula.Realize xv default := fun xv ↦
    (I.toCoordinateInterpretation_domain ▸ hS.mem_toEmptyInterpretation_domain_iff xv).trans
      (S.mem_domSet_iff xv)
  have hpi : ∀ (xv : Fin d → M) (hx : xv ∈ I.toCoordinateInterpretation.domain),
      coordQuotIso I (Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨xv, hx⟩) = π xv :=
    fun xv hx ↦ by
      rw [coordQuotIso_mk, I.toCoordinateInterpretation_interpFun_of_mem
        ((I.mem_domain_iff xv).mp (I.toCoordinateInterpretation_domain ▸ hx))]
      rfl
  refine ⟨hT₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xv q hproj
    obtain ⟨hx, _⟩ := (twoSortCoordStruct_proj_iff I xv q).mp hproj
    exact (hdom_iff xv).mp hx
  · intro xv hx
    have hx' := (hdom_iff xv).mpr hx
    exact ⟨Quotient.mk _ ⟨xv, hx'⟩, (twoSortCoordStruct_proj_iff I xv _).mpr ⟨hx', rfl⟩⟩
  · intro q
    obtain ⟨⟨xv, hx⟩, hqx⟩ := Quotient.exists_rep q
    exact ⟨xv, (hdom_iff xv).mp hx, (twoSortCoordStruct_proj_iff I xv q).mpr ⟨hx, hqx⟩⟩
  · intro xv yv q₁ q₂ hp₁ hp₂
    obtain ⟨hx, rfl⟩ := (twoSortCoordStruct_proj_iff I xv q₁).mp hp₁
    obtain ⟨hy, rfl⟩ := (twoSortCoordStruct_proj_iff I yv q₂).mp hp₂
    have heq₁ : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨xv, hx⟩ =
        Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨yv, hy⟩ ↔ π xv = π yv := by
      rw [← (coordQuotIso I).injective.eq_iff, hpi xv hx, hpi yv hy]
    exact heq₁.trans (hS.eqFormula_iff ((S.mem_domSet_iff xv).mpr ((hdom_iff xv).mp hx))
      ((S.mem_domSet_iff yv).mpr ((hdom_iff yv).mp hy))).symm
  · intro m f zv yv q qy hqz hqy
    choose hz hqeq using fun i ↦ (twoSortCoordStruct_proj_iff I (zv i) (q i)).mp (hqz i)
    obtain ⟨hy, hqyeq⟩ := (twoSortCoordStruct_proj_iff I yv qy).mp hqy
    let q' : Fin m → Quotient I.toCoordinateInterpretation.kernelSetoid := q
    let qy' : Quotient I.toCoordinateInterpretation.kernelSetoid := qy
    let zv' : Fin m → Fin d → M := zv
    let yv' : Fin d → M := yv
    have hfunL : (@FirstOrder.Language.Structure.funMap L₁ _
        (twoSortQuotStructure L₂ L₁ d (twoSortCoordMSStruct I).carrier) m f q = qy) ↔
        FirstOrder.Language.Structure.funMap f (π ∘ zv') = π yv' := by
      change (coordQuotStructure I).funMap f q' = qy' ↔ _
      rw [← (coordQuotIso I).injective.eq_iff, (coordQuotIso I).map_fun]
      have hzq : (⇑(coordQuotIso I) ∘ q') = π ∘ zv' :=
        funext fun i ↦ by
          change coordQuotIso I (q' i) = π (zv' i)
          have hqi : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨zv' i, hz i⟩ = q' i :=
            hqeq i
          rw [← hqi, hpi (zv' i) (hz i)]
      have hqy_eq : coordQuotIso I qy' = π yv' := by
        have hqy' : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨yv', hy⟩ = qy' := hqyeq
        rw [← hqy', hpi yv' hy]
      rw [hzq, hqy_eq]
    exact hfunL.trans (hS.funFormula_iff f zv yv
      (fun i ↦ (S.mem_domSet_iff (zv i)).mpr ((hdom_iff (zv i)).mp (hz i)))
      ((S.mem_domSet_iff yv).mpr ((hdom_iff yv).mp hy))).symm
  · intro m R zv q hqz
    choose hz hqeq using fun i ↦ (twoSortCoordStruct_proj_iff I (zv i) (q i)).mp (hqz i)
    let q' : Fin m → Quotient I.toCoordinateInterpretation.kernelSetoid := q
    let zv' : Fin m → Fin d → M := zv
    have hrelL : (@FirstOrder.Language.Structure.RelMap L₁ _
        (twoSortQuotStructure L₂ L₁ d (twoSortCoordMSStruct I).carrier) m R q) ↔
        FirstOrder.Language.Structure.RelMap R (π ∘ zv') := by
      change (coordQuotStructure I).RelMap R q' ↔ _
      rw [← (coordQuotIso I).map_rel R q']
      have hzq : (⇑(coordQuotIso I) ∘ q') = π ∘ zv' :=
        funext fun i ↦ by
          change coordQuotIso I (q' i) = π (zv' i)
          have hqi : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨zv' i, hz i⟩ = q' i :=
            hqeq i
          rw [← hqi, hpi (zv' i) (hz i)]
      exact Eq.to_iff (congrArg (FirstOrder.Language.Structure.RelMap R) hzq)
    exact hrelL.trans (hS.relFormula_iff R zv
      (fun i ↦ (S.mem_domSet_iff (zv i)).mpr ((hdom_iff (zv i)).mp (hz i)))).symm

/-- Compatibility between `SyntacticInterpretationD.toCoordinateInterpretation` and
`Interpretation.toCoordinateInterpretation` via `hS.toEmptyInterpretation`. -/
theorem syntacticInterpretationD_coordQuot_compat
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {M : Type w₁} {N : Type w₂}
    [FirstOrder.Language.Structure L₂ M] [FirstOrder.Language.Structure L₁ N] [Nonempty N]
    {π : (Fin d → M) → N} (hS : S.Interprets M N π) :
    hS.toEmptyInterpretation.toCoordinateInterpretation.domain =
      (S.toCoordinateInterpretation M π).domain ∧
    (∀ x ∈ (S.toCoordinateInterpretation M π).domain,
      hS.toEmptyInterpretation.toCoordinateInterpretation.interpFun x =
        (S.toCoordinateInterpretation M π).interpFun x) ∧
    Nonempty (Quotient hS.toEmptyInterpretation.toCoordinateInterpretation.kernelSetoid ≃
      Quotient (S.toCoordinateInterpretation M π).kernelSetoid) := by
  let I := hS.toEmptyInterpretation
  have hdom : I.toCoordinateInterpretation.domain = (S.toCoordinateInterpretation M π).domain :=
    I.toCoordinateInterpretation_domain.trans
      (Set.ext fun x ↦ hS.mem_toEmptyInterpretation_domain_iff x)
  have hfun : ∀ x ∈ (S.toCoordinateInterpretation M π).domain,
      I.toCoordinateInterpretation.interpFun x = (S.toCoordinateInterpretation M π).interpFun x :=
    fun x hx ↦ by
      have hxI : x ∈ I.toCoordinateInterpretation.domain := hdom.symm ▸ hx
      rw [I.toCoordinateInterpretation_interpFun_of_mem
        ((I.mem_domain_iff x).mp (I.toCoordinateInterpretation_domain ▸ hxI))]
      rfl
  have heq : Quotient I.toCoordinateInterpretation.kernelSetoid ≃
      Quotient (S.toCoordinateInterpretation M π).kernelSetoid :=
    (I.toCoordinateInterpretation.quotientEquiv
      I.isSurjectiveOnDomain_toCoordinateInterpretation).trans
      ((S.toCoordinateInterpretation M π).quotientEquiv hS.isSurjectiveOnDomain).symm
  exact ⟨hdom, hfun, ⟨heq⟩⟩

/-- If every nonempty `L₂`-model `M : Type (max u v)` of `T₂` interprets some nonempty
`L₁`-structure `N : Type (max u v)` via `S`, then `syntacticQuotientHomeBridge S T₂` satisfies
`(sur)`. -/
theorem syntacticQuotientHomeBridge_isSurjective_of_interprets
    {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory)
    (hinterp : ∀ (M : Type (max u v)) [FirstOrder.Language.Structure L₂ M] [Nonempty M],
      FirstOrder.Language.Theory.Model M T₂ →
      ∃ (N : Type (max u v)) (_ : FirstOrder.Language.Structure L₁ N) (_ : Nonempty N)
        (π : (Fin d → M) → N), S.Interprets M N π) :
    (syntacticQuotientHomeBridge S T₂).IsSurjective := by
  intro N₀ hN₀
  let M : Type (max u v) := N₀.carrier ()
  let _ : FirstOrder.Language.Structure L₂ M := MSStructure.toSingleSorted N₀.struc
  let _ : Nonempty M := N₀.nonempty ()
  have hMT₂ : FirstOrder.Language.Theory.Model M T₂ := by
    let _ : (MSLanguage.ofSingleSorted L₂).MSStructure (fun _ : Unit ↦ M) :=
      MSStructure.ofSingleSorted (MSStructure.toSingleSorted N₀.struc)
    let e0 : N₀.carrier ≃[MSLanguage.ofSingleSorted L₂] (fun _ : Unit ↦ M) :=
      { toEquiv := fun s ↦ match s with | () => _root_.Equiv.refl _
        map_fun' := fun {_ σ s} _ _ ↦ by
          cases Subsingleton.elim σ (fun _ ↦ ()); cases s; rfl
        map_rel' := fun {_ σ} _ _ ↦ by
          cases Subsingleton.elim σ (fun _ ↦ ()); rfl }
    have h := (MSTheory.models_equivSingleSorted (M := M)
      (MSTheory.equivSingleSorted.symm T₂)).mpr
    rw [Equiv.apply_symm_apply] at h
    exact h (fun φ hφ ↦ (e0.realize_sentence φ).mpr (hN₀ φ hφ))
  obtain ⟨N, _, _, π, hS⟩ := hinterp M hMT₂
  let I := hS.toEmptyInterpretation
  let M₂ := twoSortCoordMSStruct I
  have hM₂ : M₂.Models (twoSortQuotTheory S T₂) :=
    twoSortCoordMSStruct_models_twoSortQuotTheory hS hMT₂
  refine ⟨M₂, hM₂, ?_⟩
  let B := (syntacticQuotientHomeBridge S T₂).onModel M₂ hM₂
  let e : N₀.carrier ≃[MSLanguage.ofSingleSorted L₂] B.carrier :=
    { toEquiv := fun s ↦ match s with | () => _root_.Equiv.refl _
      map_fun' := fun {n σ s} f x ↦ by
        cases Subsingleton.elim σ (fun _ ↦ ()); cases s; rfl
      map_rel' := fun {n σ} r x ↦ by
        cases Subsingleton.elim σ (fun _ ↦ ()); rfl }
  ext φ
  change (N₀.Realize φ ∧ φ ∈ (⊤ : MSFragment _)) ↔ (B.Realize φ ∧ φ ∈ (⊤ : MSFragment _))
  exact and_congr_left' (e.realize_sentence φ).symm

/-- Main compatibility theorem for `syntacticQuotientHomeBridge`:
`(syntacticQuotientHomeBridge S T₂)` admits interpretation `embedBaseMSSentence` and
elimination `elimTwoSortSentence S`, and whenever every nonempty model of `T₂` interprets a
nonempty `L₁`-structure via `S`, it satisfies `(sur)`, `(mon)`, yields a bitranslation, and
establishes conservative elimination over `T₂`. -/
theorem syntacticQuotient_toMSBridge_twoSort_compat
    {L₂ L₁ : Language.{u, v}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory) :
    (syntacticQuotientHomeBridge S T₂).IsInterpretation embedBaseMSSentence ∧
    (syntacticQuotientHomeBridge S T₂).IsElimination (elimTwoSortSentence S) ∧
    (syntacticQuotientHomeBridge S T₂).IsMonotone ∧
    ((∀ (M : Type (max u v)) [FirstOrder.Language.Structure L₂ M] [Nonempty M],
        FirstOrder.Language.Theory.Model M T₂ →
        ∃ (N : Type (max u v)) (_ : FirstOrder.Language.Structure L₁ N) (_ : Nonempty N)
          (π : (Fin d → M) → N), S.Interprets M N π) →
      (syntacticQuotientHomeBridge S T₂).IsSurjective ∧
      MSFragTheory.IsBitranslation ⟨⊤, MSTheory.equivSingleSorted.symm T₂⟩
        ⟨⊤, twoSortQuotTheory S T₂⟩ embedBaseMSSentence (elimTwoSortSentence S) ∧
      (∀ φ : (MSLanguage.ofSingleSorted L₂).MSSentence,
        (twoSortQuotTheory S T₂).ModelsNonempty (embedBaseMSSentence φ) ↔
          (MSTheory.equivSingleSorted.symm T₂).ModelsNonempty φ)) := by
  have hι := syntacticQuotientHomeBridge_isInterpretation S T₂
  have hε := syntacticQuotientHomeBridge_isElimination S T₂
  have hmon := MSBridge.isMonotone_of_isElimination hε
  refine ⟨hι, hε, hmon, fun hinterp ↦ ?_⟩
  have hsur := syntacticQuotientHomeBridge_isSurjective_of_interprets S T₂ hinterp
  have hbi := MSBridge.isBitranslation_of_isSurjective hι hε hsur
  exact ⟨hsur, hbi, fun φ ↦ (hbi.1.2 φ (MSFragment.mem_top _)).symm⟩



/-- The domain of the coordinate projection of the identity `Interpretation.id L M` is
`Set.univ`. -/
@[grind =]
theorem toCoordinateInterpretation_id_domain_simp (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    (FirstOrder.Language.Interpretation.id L M).toCoordinateInterpretation.domain = Set.univ := by
  ext x
  simp only [FirstOrder.Language.Interpretation.toCoordinateInterpretation_domain,
    FirstOrder.Language.Interpretation.mem_domain_iff,
    FirstOrder.Language.Interpretation.id_domainFormula,
    FirstOrder.Language.Formula.realize_top, Set.mem_univ]

/-- The coordinate projection of the identity `Interpretation.id L M` evaluates `x` at `x 0`. -/
@[simp, grind =]
theorem toCoordinateInterpretation_id_interpFun_simp (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] (x : Fin 1 → M) :
    (FirstOrder.Language.Interpretation.id L M).toCoordinateInterpretation.interpFun x = x 0 := by
  have hx : (FirstOrder.Language.Interpretation.id L M).domainFormula.Realize x :=
    FirstOrder.Language.Formula.realize_top.mpr trivial
  rw [FirstOrder.Language.Interpretation.toCoordinateInterpretation_interpFun_of_mem _ hx]
  exact FirstOrder.Language.Interpretation.id_coord (L₁ := L) ⟨x, hx⟩

/-- The coordinate projection of the identity `Interpretation.id L M` is surjective on its
domain. -/
theorem isSurjectiveOnDomain_toCoordinateInterpretation_id (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    (FirstOrder.Language.Interpretation.id L M).toCoordinateInterpretation.IsSurjectiveOnDomain :=
  (FirstOrder.Language.Interpretation.id L M).isSurjectiveOnDomain_toCoordinateInterpretation

end TwoSortBridgeCompatibility

/-! ### 3. Rational Fraction-Pair Quotient Witness and Sharpness -/

section FractionPairWitness

open FirstOrder FirstOrder.Language FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Helper term `var x` in `Language.ring`. -/
private abbrev ringVar {α : Type*} (x : α) : Language.ring.Term α :=
  FirstOrder.Language.Term.var x

/-- 2-dimensional syntactic interpretation of the ring of rationals `ℚ` as fraction pairs
`(a, b) ∈ ℤ × ℤ` with `b ≠ 0` modulo the cross-multiplication equivalence `a₁ * b₂ = a₂ * b₁`. -/
def fractionPairInterp : Language.ring.SyntacticInterpretationD Language.ring 2 where
  domFormula := ∼((ringVar (1 : Fin 2)).equal (0 : Language.ring.Term (Fin 2)))
  eqFormula :=
    (ringVar ((0 : Fin 2), (0 : Fin 2)) * ringVar ((1 : Fin 2), (1 : Fin 2))).equal
      (ringVar ((1 : Fin 2), (0 : Fin 2)) * ringVar ((0 : Fin 2), (1 : Fin 2)))
  funFormula {_} f :=
    match f with
    | .zero =>
      (ringVar (Sum.inr (0 : Fin 1), (0 : Fin 2))).equal
        (0 : Language.ring.Term ((Fin 0 ⊕ Fin 1) × Fin 2))
    | .one =>
      (ringVar (Sum.inr (0 : Fin 1), (0 : Fin 2))).equal
        (ringVar (Sum.inr (0 : Fin 1), (1 : Fin 2)))
    | .neg =>
      (ringVar (Sum.inr (0 : Fin 1), (0 : Fin 2)) *
          ringVar (Sum.inl (0 : Fin 1), (1 : Fin 2))).equal
        (-(ringVar (Sum.inl (0 : Fin 1), (0 : Fin 2)) *
          ringVar (Sum.inr (0 : Fin 1), (1 : Fin 2))))
    | .add =>
      (ringVar (Sum.inr (0 : Fin 1), (0 : Fin 2)) *
          (ringVar (Sum.inl (0 : Fin 2), (1 : Fin 2)) *
            ringVar (Sum.inl (1 : Fin 2), (1 : Fin 2)))).equal
        ((ringVar (Sum.inl (0 : Fin 2), (0 : Fin 2)) *
            ringVar (Sum.inl (1 : Fin 2), (1 : Fin 2)) +
          ringVar (Sum.inl (1 : Fin 2), (0 : Fin 2)) *
            ringVar (Sum.inl (0 : Fin 2), (1 : Fin 2))) *
          ringVar (Sum.inr (0 : Fin 1), (1 : Fin 2)))
    | .mul =>
      (ringVar (Sum.inr (0 : Fin 1), (0 : Fin 2)) *
          (ringVar (Sum.inl (0 : Fin 2), (1 : Fin 2)) *
            ringVar (Sum.inl (1 : Fin 2), (1 : Fin 2)))).equal
        ((ringVar (Sum.inl (0 : Fin 2), (0 : Fin 2)) *
            ringVar (Sum.inl (1 : Fin 2), (0 : Fin 2))) *
          ringVar (Sum.inr (0 : Fin 1), (1 : Fin 2)))
  relFormula {_} R := Empty.elim R

/-- Canonical fraction projection `(a, b) ↦ (a : ℚ) / (b : ℚ)` from `Fin 2 → ℤ` to `ℚ`. -/
def fractionPairProj (x : Fin 2 → ℤ) : ℚ :=
  (x 0 : ℚ) / (x 1 : ℚ)

/-- Definitional unfolding of `fractionPairProj`. -/
@[simp] theorem fractionPairProj_apply (x : Fin 2 → ℤ) :
    fractionPairProj x = (x 0 : ℚ) / (x 1 : ℚ) := by rfl

private lemma mem_domSet_fractionPairInterp_iff (x : Fin 2 → ℤ) :
    x ∈ fractionPairInterp.domSet ℤ ↔ x 1 ≠ 0 := by
  rw [SyntacticInterpretationD.mem_domSet_iff, fractionPairInterp]
  simp only [FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.Term.equal, FirstOrder.Language.BoundedFormula.realize_bdEqual,
    FirstOrder.Language.Term.realize_relabel, ringVar]
  rfl

/-- `fractionPairInterp` semantically interprets `ℚ` inside `ℤ` along `fractionPairProj`. -/
theorem fractionPairInterp_interprets_rat :
    fractionPairInterp.Interprets ℤ ℚ fractionPairProj := by
  refine ⟨fun q ↦ ?_, fun {x y} hx hy ↦ ?_, fun {m} f zs y hzs hy ↦ ?_, fun {m} R _ _ ↦ R.elim⟩
  · refine ⟨![q.num, (q.den : ℤ)], ?_, ?_⟩
    · rw [mem_domSet_fractionPairInterp_iff]
      exact Int.natCast_ne_zero.mpr q.den_nz
    · simp [fractionPairProj, Rat.num_div_den]
  · have hx1 : (x 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff x).mp hx)
    have hy1 : (y 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff y).mp hy)
    simp only [fractionPairInterp, fractionPairProj, FirstOrder.Language.Term.equal,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, FirstOrder.Language.Term.realize_relabel,
      ringVar]
    change x 0 * y 1 = y 0 * x 1 ↔ (x 0 : ℚ) / (x 1 : ℚ) = (y 0 : ℚ) / (y 1 : ℚ)
    rw [div_eq_div_iff hx1 hy1]
    exact_mod_cast Iff.rfl
  · have hy1 : (y 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff y).mp hy)
    cases f with
    | zero =>
      simp only [fractionPairInterp, fractionPairProj, FirstOrder.Language.Term.equal,
        FirstOrder.Language.BoundedFormula.realize_bdEqual,
        FirstOrder.Language.Term.realize_relabel,
        ringVar]
      change y 0 = 0 ↔ (0 : ℚ) = (y 0 : ℚ) / (y 1 : ℚ)
      constructor
      · intro h; simp [h]
      · intro h
        have h' : (y 0 : ℚ) / (y 1 : ℚ) = 0 := h.symm
        rw [div_eq_zero_iff] at h'
        exact Int.cast_eq_zero.mp (h'.resolve_right hy1)
    | one =>
      simp only [fractionPairInterp, fractionPairProj, FirstOrder.Language.Term.equal,
        FirstOrder.Language.BoundedFormula.realize_bdEqual,
        FirstOrder.Language.Term.realize_relabel,
        ringVar]
      change y 0 = y 1 ↔ (1 : ℚ) = (y 0 : ℚ) / (y 1 : ℚ)
      rw [show ((1 : ℚ) = (y 0 : ℚ) / (y 1 : ℚ)) ↔ (y 0 : ℚ) / (y 1 : ℚ) = 1 from eq_comm,
        div_eq_one_iff_eq hy1]
      exact Int.cast_inj.symm
    | neg =>
      have hz0 : (zs 0 1 : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff (zs 0)).mp (hzs 0))
      simp only [fractionPairInterp, fractionPairProj, FirstOrder.Language.Term.equal,
        FirstOrder.Language.BoundedFormula.realize_bdEqual,
        FirstOrder.Language.Term.realize_relabel,
        ringVar]
      change y 0 * zs 0 1 = -(zs 0 0 * y 1) ↔
        -((zs 0 0 : ℚ) / (zs 0 1 : ℚ)) = (y 0 : ℚ) / (y 1 : ℚ)
      rw [← neg_div, div_eq_div_iff hz0 hy1]
      constructor
      · intro h
        have hc : ((y 0 * zs 0 1 : ℤ) : ℚ) = ((-(zs 0 0 * y 1) : ℤ) : ℚ) := by exact_mod_cast h
        push_cast at hc; linarith
      · intro h
        have hc : ((y 0 * zs 0 1 : ℤ) : ℚ) = ((-(zs 0 0 * y 1) : ℤ) : ℚ) := by
          push_cast; linarith
        exact Int.cast_inj.mp hc
    | add =>
      have hz0 : (zs 0 1 : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff (zs 0)).mp (hzs 0))
      have hz1 : (zs 1 1 : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff (zs 1)).mp (hzs 1))
      simp only [fractionPairInterp, fractionPairProj, FirstOrder.Language.Term.equal,
        FirstOrder.Language.BoundedFormula.realize_bdEqual,
        FirstOrder.Language.Term.realize_relabel,
        ringVar]
      change y 0 * (zs 0 1 * zs 1 1) = (zs 0 0 * zs 1 1 + zs 1 0 * zs 0 1) * y 1 ↔
        (zs 0 0 : ℚ) / (zs 0 1 : ℚ) + (zs 1 0 : ℚ) / (zs 1 1 : ℚ) = (y 0 : ℚ) / (y 1 : ℚ)
      rw [div_add_div _ _ hz0 hz1, div_eq_div_iff (mul_ne_zero hz0 hz1) hy1]
      constructor
      · intro h
        have hc : ((y 0 * (zs 0 1 * zs 1 1) : ℤ) : ℚ) =
            (((zs 0 0 * zs 1 1 + zs 1 0 * zs 0 1) * y 1 : ℤ) : ℚ) := by exact_mod_cast h
        push_cast at hc; linarith
      · intro h
        have hc : ((y 0 * (zs 0 1 * zs 1 1) : ℤ) : ℚ) =
            (((zs 0 0 * zs 1 1 + zs 1 0 * zs 0 1) * y 1 : ℤ) : ℚ) := by push_cast; linarith
        exact Int.cast_inj.mp hc
    | mul =>
      have hz0 : (zs 0 1 : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff (zs 0)).mp (hzs 0))
      have hz1 : (zs 1 1 : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr ((mem_domSet_fractionPairInterp_iff (zs 1)).mp (hzs 1))
      simp only [fractionPairInterp, fractionPairProj, FirstOrder.Language.Term.equal,
        FirstOrder.Language.BoundedFormula.realize_bdEqual,
        FirstOrder.Language.Term.realize_relabel,
        ringVar]
      change y 0 * (zs 0 1 * zs 1 1) = (zs 0 0 * zs 1 0) * y 1 ↔
        (zs 0 0 : ℚ) / (zs 0 1 : ℚ) * ((zs 1 0 : ℚ) / (zs 1 1 : ℚ)) = (y 0 : ℚ) / (y 1 : ℚ)
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hz0 hz1) hy1]
      constructor
      · intro h
        have hc : ((y 0 * (zs 0 1 * zs 1 1) : ℤ) : ℚ) =
            (((zs 0 0 * zs 1 0) * y 1 : ℤ) : ℚ) := by exact_mod_cast h
        push_cast at hc; linarith
      · intro h
        have hc : ((y 0 * (zs 0 1 * zs 1 1) : ℤ) : ℚ) =
            (((zs 0 0 * zs 1 0) * y 1 : ℤ) : ℚ) := by push_cast; linarith
        exact Int.cast_inj.mp hc

/-- Concrete positive non-vacuity witness for `syntacticQuotient_toMSBridge_twoSort_compat`:
the 2-dimensional fraction-pair interpretation of `ℚ` inside `ℤ` has non-injective projection
(`(1, 2)` and `(2, 4)` both project to `1/2`), yields a canonical two-sorted coordinate quotient
model of `twoSortQuotTheory fractionPairInterp (Language.ring.completeTheory ℤ)`, and induces a
surjective `MSBridge` bitranslation with conservative elimination of the rational quotient sort
over `Language.ring.completeTheory ℤ`. -/
private theorem fractionPairQuotient_interp_witness :
    let Tℤ := Language.ring.completeTheory ℤ
    let B := syntacticQuotientHomeBridge fractionPairInterp Tℤ
    fractionPairInterp.Interprets ℤ ℚ fractionPairProj ∧
    (∃ x y : Fin 2 → ℤ,
      x ∈ fractionPairInterp.domSet ℤ ∧ y ∈ fractionPairInterp.domSet ℤ ∧
      x ≠ y ∧ fractionPairProj x = fractionPairProj y) ∧
    (twoSortCoordMSStruct fractionPairInterp_interprets_rat.toEmptyInterpretation).Models
      (twoSortQuotTheory fractionPairInterp Tℤ) ∧
    B.IsSurjective ∧
    MSFragTheory.IsBitranslation
      ⟨⊤, MSTheory.equivSingleSorted.symm Tℤ⟩
      ⟨⊤, twoSortQuotTheory fractionPairInterp Tℤ⟩
      embedBaseMSSentence (elimTwoSortSentence fractionPairInterp) ∧
    (∀ φ : (MSLanguage.ofSingleSorted Language.ring).MSSentence,
      (twoSortQuotTheory fractionPairInterp Tℤ).ModelsNonempty (embedBaseMSSentence φ) ↔
        (MSTheory.equivSingleSorted.symm Tℤ).ModelsNonempty φ) := by
  let Tℤ := Language.ring.completeTheory ℤ
  have hS := fractionPairInterp_interprets_rat
  have hmod : FirstOrder.Language.Theory.Model ℤ Tℤ :=
    (FirstOrder.Language.Theory.model_iff _).mpr fun _ h ↦ h
  have hcompat := syntacticQuotient_toMSBridge_twoSort_compat fractionPairInterp Tℤ
  have hinterp : ∀ (M : Type) [FirstOrder.Language.Structure Language.ring M] [Nonempty M],
      FirstOrder.Language.Theory.Model M Tℤ →
      ∃ (N : Type) (_ : FirstOrder.Language.Structure Language.ring N) (_ : Nonempty N)
        (π : (Fin 2 → M) → N), fractionPairInterp.Interprets M N π := fun M _ _ hM ↦
    syntacticInterpretationD_interprets_quotient_of_models_completeTheory
      fractionPairInterp hS hM
  obtain ⟨hsur, hbi, hcons⟩ := hcompat.2.2.2 hinterp
  refine ⟨hS, ⟨![1, 2], ![2, 4], ?_, ?_, ?_, ?_⟩,
    twoSortCoordMSStruct_models_twoSortQuotTheory hS hmod, hsur, hbi, hcons⟩
  · rw [mem_domSet_fractionPairInterp_iff]; decide
  · rw [mem_domSet_fractionPairInterp_iff]; decide
  · intro h; have := congrFun h 0; norm_num at this
  · norm_num [fractionPairProj]

/-- Sharpness counterexample showing that the semantic-interpretability hypothesis in
`syntacticQuotient_toMSBridge_twoSort_compat` cannot be dropped: for an empty-domain
2-dimensional syntactic interpretation `S_bot`, `syntacticQuotientHomeBridge S_bot Tℤ` fails
to be surjective `(sur)` because `twoSortQuotTheory S_bot Tℤ` has no models with nonempty
quotient sort. -/
private theorem witness_emptyDomain_quotientBridge_not_surjective :
    let S_bot : Language.ring.SyntacticInterpretationD Language.ring 2 :=
      ⟨⊥, ⊥, fun _ ↦ ⊥, fun R ↦ R.elim⟩
    ¬ (syntacticQuotientHomeBridge S_bot (Language.ring.completeTheory ℤ)).IsSurjective := by
  intro S_bot hsur
  let N₀ : MSStruct (MSLanguage.ofSingleSorted Language.ring) :=
    { carrier := fun _ ↦ ℤ
      struc := MSStructure.ofSingleSorted (inferInstance : Language.ring.Structure ℤ)
      nonempty := fun _ ↦ ⟨0⟩ }
  have hN₀ : N₀.Models (MSTheory.equivSingleSorted.symm (Language.ring.completeTheory ℤ)) := by
    change (fun _ : Unit ↦ ℤ) ⊨ MSTheory.equivSingleSorted.symm (Language.ring.completeTheory ℤ)
    rw [← MSTheory.models_equivSingleSorted, Equiv.apply_symm_apply]
    exact (FirstOrder.Language.Theory.model_iff _).mpr fun _ hφ ↦ hφ
  obtain ⟨M₂, hM₂, _⟩ := hsur N₀ hN₀
  obtain ⟨_, _, _, hsurj, _, _, _⟩ :=
    (models_twoSortQuotTheory_iff S_bot (Language.ring.completeTheory ℤ) M₂).mp hM₂
  obtain ⟨q⟩ := M₂.nonempty true
  obtain ⟨_, hdom, _⟩ := hsurj q
  exact hdom

end FractionPairWitness

end PaperLib.ModelTheory.Quotient
